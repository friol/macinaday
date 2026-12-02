// Zilog Z8530 SCC of the Macintosh Plus: the modem port (channel A) and the printer port
// (channel B). Only transmission is emulated, with real timing and interrupts, so that
// programs and drivers that send to the serial ports (MIDI interfaces, above all) work;
// every byte sent goes to hooks.tx(channel, byte, clock). Nothing is ever received, and the
// DCD lines never change (the mouse is fed through low memory instead).
// Read at $9FFFF8 + (A1 = channel A) + (A2 = data), write at $BFFFF9 + the same offsets.
'use strict';

const SCC = (() => {
  const PCLK = 3672000;          // RTxC on the Mac Plus: 3.672 MHz
  const EXT_CLK = 1000000;       // TRxC from the port: a MIDI interface gives 1 MHz (31250 baud at x32)

  function create(hooks) {
    // hooks: now(), irq(on), tx(ch, byte, clk), schedule()
    const chans = [0, 1].map(() => ({
      wr: new Uint8Array(16), ptr: 0,
      shiftEnd: 0, buffer: -1, txIP: false
    }));
    let irqOn = false;

    // Clocks of one character (start + 8 data + stop bits) on a channel.
    function charClocks(c) {
      const mode = [1, 16, 32, 64][c.wr[4] >> 6];
      const src = (c.wr[11] >> 3) & 3;                       // transmit clock source
      let bitRate;
      if (src === 2) {                                       // baud rate generator
        const tc = c.wr[12] | (c.wr[13] << 8);
        bitRate = PCLK / (2 * (tc + 2)) / mode;
      } else if (src === 0) bitRate = PCLK / mode;           // RTxC pin
      else bitRate = EXT_CLK / mode;                         // TRxC pin: external clock
      return Math.max(8, Math.round(hooks.cpuClock * 10 / bitRate));
    }

    function update() {
      const mie = (chans[0].wr[9] & 0x08) !== 0;
      const on = mie && ((chans[0].txIP && (chans[0].wr[1] & 2)) || (chans[1].txIP && (chans[1].wr[1] & 2)));
      if (on !== irqOn) { irqOn = on; hooks.irq(on); }
    }

    // Bring the transmitters up to the current clock: the buffered byte moves into the
    // shift register when the previous one has gone, and the buffer is empty again.
    function advance(now) {
      for (let n = 0; n < 2; n++) {
        const c = chans[n];
        if (c.buffer >= 0 && now >= c.shiftEnd) {
          const b = c.buffer;
          c.buffer = -1;
          hooks.tx(n, b, c.shiftEnd);
          c.shiftEnd += charClocks(c);
          c.txIP = true;
        }
      }
      update();
    }

    function send(n, v) {
      const c = chans[n], now = hooks.now();
      advance(now);
      c.txIP = false;
      if (!(c.wr[5] & 0x08)) { update(); return; }           // transmitter disabled
      if (now >= c.shiftEnd && c.buffer < 0) {                // idle: straight into the shifter
        hooks.tx(n, v, now);
        c.shiftEnd = now + charClocks(c);
        c.txIP = true;                                       // the buffer is empty again at once
      } else {
        c.buffer = v;
        hooks.schedule();
      }
      update();
    }

    function resetChannel(c) {
      c.ptr = 0; c.buffer = -1; c.txIP = false; c.shiftEnd = 0;
      c.wr[1] = 0; c.wr[5] = 0; c.wr[15] = 0xf8;
    }

    function read(a) {
      const n = (a & 2) ? 0 : 1, c = chans[n];
      advance(hooks.now());
      if (a & 4) return 0;                                     // receive data: nothing arrives
      const r = c.ptr; c.ptr = 0;
      const now = hooks.now();
      switch (r) {
        // Tx empty, DCD, Sync/Hunt, CTS, underrun. Sync/Hunt stays set: nothing is ever
        // received, so in SDLC mode the receiver keeps hunting for a flag. LocalTalk (AppleTalk
        // on the printer port, active by default) reads a clear bit as a busy line and waits.
        case 0: return (c.buffer < 0 ? 0x04 : 0) | 0x08 | 0x10 | 0x20 | (now >= c.shiftEnd ? 0x40 : 0);
        case 1: return (c.buffer < 0 && now >= c.shiftEnd ? 0x01 : 0) | 0x06;                     // all sent
        case 2: {
          const v = chans[0].wr[2];
          // Channel A gives the vector as written; channel B always gives it modified by the
          // status of the highest pending interrupt (VIS only concerns the vector on the bus).
          // The Mac's level 2 handler dispatches on these bits.
          if (n === 0) return v;
          let code = 3;                                           // no interrupt pending
          if (chans[0].txIP && (chans[0].wr[1] & 2)) code = 4;
          else if (chans[1].txIP && (chans[1].wr[1] & 2)) code = 0;
          return (chans[0].wr[9] & 0x10) ? (v & 0x8f) | (code << 4) : (v & 0xf1) | (code << 1);
        }
        case 3:
          if (n === 1) return 0;
          return ((chans[1].txIP && (chans[1].wr[1] & 2)) ? 0x02 : 0) | ((chans[0].txIP && (chans[0].wr[1] & 2)) ? 0x10 : 0);
        case 8: return 0;
        case 10: return 0;
        case 12: return c.wr[12];
        case 13: return c.wr[13];
        case 15: return c.wr[15];
        default: return c.wr[r & 15];
      }
    }

    function write(a, v) {
      const n = (a & 2) ? 0 : 1, c = chans[n];
      if (a & 4) { send(n, v); return; }
      if (c.ptr === 0) {                                       // WR0: register pointer and commands
        c.ptr = v & 7;
        switch ((v >> 3) & 7) {
          case 1: c.ptr |= 8; break;                           // point high
          case 5: advance(hooks.now()); c.txIP = false; update(); break;   // reset Tx interrupt pending
        }
        return;
      }
      const r = c.ptr; c.ptr = 0;
      if (r === 9 || r === 2) {                                // shared registers
        chans[0].wr[r] = chans[1].wr[r] = v;
        if (r === 9) {
          const cmd = v >> 6;
          if (cmd === 3) { resetChannel(chans[0]); resetChannel(chans[1]); }
          else if (cmd === 2) resetChannel(chans[0]);
          else if (cmd === 1) resetChannel(chans[1]);
        }
        update();
        return;
      }
      c.wr[r] = v;
      if (r === 1 || r === 5) update();
    }

    return {
      read, write, advance,
      nextEvent() {
        let t = Infinity;
        for (const c of chans) if (c.buffer >= 0) t = Math.min(t, c.shiftEnd);
        return t;
      },
      reset() { resetChannel(chans[0]); resetChannel(chans[1]); chans[0].wr[9] = chans[1].wr[9] = 0; update(); },
      get irq() { return irqOn; }
    };
  }

  return { create };
})();

if (typeof module !== 'undefined') module.exports = SCC;
