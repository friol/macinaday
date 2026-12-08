// NCR 53C96 SCSI controller of the Quadra 700 (the 53C9x "ESP" family), with the hard disks of
// js/scsi.js as targets (SCSI.command runs their commands). The bus moves instantly: a
// sequence ends as soon as it has its bytes; its interrupt (the INT status bit, the interrupt
// register and the line) shows up hooks.delay clocks later, all together, as after a real bus
// transfer: SCSI Manager 4.3 (System 7.5) starts a request and must return before it
// completes, or it loses track of it. Registers
// (at $5000F000 + reg << 4):
//   0/1 transfer counter (low/middle)   2 FIFO   3 command   4 status (read) / destination ID
//   5 interrupt (read: clears it, the status flags and the sequence step) / select timeout
//   6 sequence step / sync period   7 FIFO flags / sync offset   8 configuration 1 (own ID,
//   bit 6 = no interrupt on SCSI reset)   9 clock factor   B/C configuration 2/3
// Status: bit 7 interrupt, 4 transfer count zero, 2-0 the bus phase (MSG, C/D, I/O).
// Interrupt: $80 SCSI reset, $40 illegal command, $20 disconnect, $10 bus service, $08
// function complete. Commands (bit 7 = DMA): $00 NOP, $01 flush FIFO, $02 reset chip, $03
// reset bus, $10 transfer information, $11 initiator command complete (status and message
// bytes to the FIFO), $12 message accepted, $18 transfer pad, $1A/$1B set/reset ATN,
// $41/$42/$43 select without ATN / with ATN / with ATN and stop, $44/$45 enable/disable
// selection. DMA goes through the pseudo-DMA port ($5000F100): the Quadra's driver starts a
// DMA selection and then writes the identify message and the command block there.
'use strict';

const ESP = (() => {
  const DATA_OUT = 0, DATA_IN = 1, COMMAND = 2, STATUS = 3, MSG_OUT = 6, MSG_IN = 7;

  function create(hooks) {
    // hooks: irq(on), now(), delay (clocks), schedule(), activity(id, kind), trace(id, cdb)
    const disks = new Array(8).fill(null);
    const fifo = [];
    let tcount = 0, tc = 0, status = 0, istatus = 0, seq = 0, irq = false;
    let config1 = 7, config2 = 0, config3 = 0, dest = 0;
    let dma = false, cmd = 0, waiting = 0;   // waiting: a DMA select waiting for its bytes
    // Target side: the selected disk, its phase and the bytes of that phase.
    let target = -1, phase = DATA_OUT, atn = false, cdb = [], buf = null, pos = 0, done = null, stat = 0;

    function setIrq() {
      const on = istatus !== 0;
      if (on !== irq) { irq = on; hooks.irq(on); }
    }
    let pendingBits = 0, visibleAt = 0;
    function interrupt(bits) {
      if (!pendingBits) { visibleAt = hooks.now() + (hooks.delay || 0); if (hooks.schedule) hooks.schedule(); }
      pendingBits |= bits;
      advance(hooks.now());
    }
    function advance(now) {
      if (pendingBits && now >= visibleAt) { istatus |= pendingBits; pendingBits = 0; setIrq(); }
    }

    /* ---- target ---- */
    function busFree() { target = -1; phase = DATA_OUT; buf = null; cdb = []; atn = false; }
    function toStatus() { buf = Uint8Array.of(stat); pos = 0; phase = STATUS; }
    function execute() {
      const r = SCSI.command(disks[target], Uint8Array.from(cdb), target, hooks);
      stat = r.status;
      if (r.data && r.data.length) { buf = r.data; pos = 0; phase = DATA_IN; }
      else if (r.out) { buf = new Uint8Array(r.out); pos = 0; done = r.done; phase = DATA_OUT; }
      else { if (r.done) r.done(new Uint8Array(0)); toStatus(); }
    }
    // One byte from the initiator in the current phase.
    function put(b) {
      if (target < 0) return;
      switch (phase) {
        case MSG_OUT:
          if (!atn) phase = COMMAND;            // identify (and any more messages): ignored
          break;
        case COMMAND:
          cdb.push(b);
          if (cdb.length >= SCSI.cdbLength(cdb[0])) execute();
          break;
        case DATA_OUT:
          if (!buf) break;
          buf[pos++] = b;
          if (pos >= buf.length) { done(buf); done = null; toStatus(); }
          break;
      }
    }
    // One byte to the initiator (data in, status, message in).
    function get() {
      if (target < 0) return 0;
      switch (phase) {
        case DATA_IN: { const b = buf[pos++]; if (pos >= buf.length) toStatus(); return b; }
        case STATUS: phase = MSG_IN; return stat;
        case MSG_IN: return 0;                  // COMMAND COMPLETE (the target leaves when it is accepted)
      }
      return 0;
    }
    const inbound = () => phase === DATA_IN || phase === STATUS || phase === MSG_IN;

    /* ---- selection ---- */
    // The target answers at once (or never: timeout, disconnect); then the message and
    // command bytes go out as they come: from the FIFO, or by DMA when the CPU writes them
    // (sequence step 1 meanwhile, with the target in its first phase).
    function select() {
      const c = cmd & 0x7f;
      if (!disks[dest] || dest === (config1 & 7)) {           // nobody answers: timeout
        fifo.length = 0; seq = 0; busFree(); waiting = 0;
        interrupt(0x20);
        return;
      }
      target = dest; cdb = [];
      phase = c === 0x41 ? COMMAND : MSG_OUT; atn = c !== 0x41;
      seq = 1; waiting = c;
      feed();
    }
    function feed() {
      const c = waiting;
      while (fifo.length) {
        if (phase === MSG_OUT) {
          fifo.shift();                                       // identify message
          seq = 2;
          if (c === 0x43) { waiting = 0; interrupt(0x18); return; }   // stop, still in message out
          phase = COMMAND; atn = false;
        } else if (phase === COMMAND) {
          put(fifo.shift()); seq = 3;
        } else break;
      }
      if (phase !== COMMAND && phase !== MSG_OUT) { seq = 4; waiting = 0; interrupt(0x18); return; }
      if (!dma || (status & 0x10)) { waiting = 0; interrupt(0x18); }   // ran out of bytes
    }

    /* ---- commands ---- */
    let xfer = false, xferPhase = 0, ack = false;
    function command(v) {
      cmd = v; dma = (v & 0x80) !== 0;
      if (dma) { tc = tcount || 0x10000; status &= ~0x10; }
      const c = v & 0x7f;
      switch (c) {
        case 0x00: return;
        case 0x01: fifo.length = 0; return;
        case 0x02: reset(); return;
        case 0x03: busFree(); xfer = false; if (!(config1 & 0x40)) interrupt(0x80); return;
        case 0x41: case 0x42: case 0x43: case 0x46:
          if (target >= 0) { interrupt(0x40); return; }
          seq = 0; select(); return;
        case 0x44: return;
        case 0x45: interrupt(0x08); return;
        case 0x10: case 0x18:                                 // transfer information / pad
          if (target < 0) { interrupt(0x40); return; }
          xfer = true; xferPhase = phase;
          if (c === 0x18) { pad(); return; }
          if (!dma) transferFifo();
          else if (inbound()) fillIn();
          else { while (fifo.length && target >= 0 && phase === xferPhase) put(fifo.shift()); xferDone(); }   // bytes the CPU put in the FIFO go first
          return;
        case 0x11:                                            // initiator command complete
          if (target < 0) { interrupt(0x40); return; }
          if (phase === STATUS) fifo.push(get());
          if (phase === MSG_IN) { fifo.push(get()); ack = true; interrupt(0x08); }
          else interrupt(0x10);
          return;
        case 0x12:                                            // message accepted
          ack = false;
          if (target >= 0 && phase === MSG_IN) { busFree(); seq = 2; interrupt(0x20); }
          else interrupt(0x10);
          return;
        case 0x1a: atn = true; return;
        case 0x1b: atn = false; return;
      }
      interrupt(0x40);
    }
    // Non-DMA transfer information: out phases send the FIFO, in phases take one byte (a
    // message byte is left with ACK asserted: function complete, then message accepted).
    function transferFifo() {
      if (inbound()) {
        const ph = phase;
        fifo.push(get());
        xfer = false;
        interrupt(ph === MSG_IN ? 0x08 : 0x10);
        return;
      }
      while (fifo.length && phase === xferPhase) put(fifo.shift());
      xfer = false; interrupt(0x10);
    }
    function pad() {
      while (tc > 0 && target >= 0 && phase === xferPhase) { if (inbound()) get(); else put(0); tc--; }
      xfer = false; status |= 0x10; interrupt(0x08);
    }
    // DMA transfers. In: bytes come from the target into the FIFO (up to 16), counting down
    // as they arrive, and the CPU takes them through the pseudo-DMA port; out: each byte
    // the CPU writes goes to the target. The transfer ends (bus service) when the count runs
    // out or the target changes phase, and the FIFO has been emptied.
    function fillIn() {
      while (xfer && dma && target >= 0 && phase === xferPhase && inbound() && !(status & 0x10) && fifo.length < 16) {
        fifo.push(get());
        if (--tc <= 0) { tc = 0; status |= 0x10; }
      }
      xferDone();
    }
    // An odd byte left in the FIFO with 16-bit DMA (config 3 bit 2) cannot go by DMA: the
    // transfer ends with it there and the driver reads it from the FIFO register (the
    // Quadra 840AV's driver reads unaligned buffers this way).
    function xferDone() {
      const left = inbound() || phase !== xferPhase ? (config3 & 4 ? 1 : 0) : 0;
      if (xfer && fifo.length <= left && ((status & 0x10) || phase !== xferPhase || target < 0)) { xfer = false; interrupt(0x10); }
    }

    return {
      read(r) {
        advance(hooks.now());
        switch (r & 15) {
          case 0: return tc & 0xff;
          case 1: return (tc >> 8) & 0xff;
          case 2: return fifo.length ? fifo.shift() : 0;
          case 3: return cmd;
          case 4: return status | (irq ? 0x80 : 0) | (target >= 0 ? (phase & 7) : 0);
          case 5: {
            const v = istatus;
            if (irq) { status &= ~0x60; istatus = 0; seq = 0; setIrq(); }
            return v;
          }
          case 6: return seq;
          case 7: return fifo.length & 0x1f;
          case 8: return config1;
          case 11: return config2;
          case 12: return config3;
        }
        return 0;
      },
      write(r, v) {
        switch (r & 15) {
          case 0: tcount = (tcount & 0xff00) | v; break;
          case 1: tcount = (tcount & 0xff) | (v << 8); break;
          case 2: if (fifo.length < 16) fifo.push(v); if (waiting) feed(); break;
          case 3: command(v); break;
          case 4: dest = v & 7; break;
          case 8: config1 = v; break;
          case 11: config2 = v; break;
          case 12: config3 = v; break;
        }
      },
      // Pseudo-DMA: a DMA selection takes its bytes into the FIFO; a transfer moves them
      // between the CPU and the target directly.
      dmaRead() {
        const b = fifo.length ? fifo.shift() : 0;
        fillIn();
        return b;
      },
      dmaWrite(v) {
        if (waiting) {
          fifo.push(v);
          if (--tc <= 0) { tc = 0; status |= 0x10; }
          feed();
          return;
        }
        if (!xfer || !dma || target < 0 || inbound()) return;
        put(v);
        if (--tc <= 0) { tc = 0; status |= 0x10; }
        xferDone();
      },
      // DMA request (DAFB shows it at $F9800024 bit 9): in, two bytes waiting (one when the
      // count is done and 16-bit transfers are off); out, room in the FIFO.
      drq() {
        if (waiting) return !(status & 0x10);
        if (!xfer || !dma) return false;
        if (inbound()) return fifo.length > (((config3 & 4) || !(status & 0x10)) ? 1 : 0);
        return !(status & 0x10);
      },
      reset, advance,
      nextEvent: () => pendingBits ? visibleAt : Infinity,
      attach(id, disk) { disks[id] = disk; },
      detach(id) { const d = disks[id]; disks[id] = null; if (target === id) busFree(); return d; },
      disks
    };

    function reset() {
      fifo.length = 0; tcount = tc = 0; status = 0; istatus = 0; pendingBits = 0; seq = 0; cmd = 0; dma = false; waiting = 0;
      config1 = 7; config2 = config3 = 0; xfer = false; ack = false;
      busFree(); setIrq();
    }
  }

  return { create };
})();

if (typeof module !== 'undefined') module.exports = ESP;
