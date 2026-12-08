// Cuda, the microcontroller of the Quadra 840AV (and of later Macs) that runs the Apple Desktop
// Bus, the real-time clock, the parameter RAM and the power switch. The real one is a 68HC05
// with its own firmware; this is a simulation of what the Mac sees (the handshake as in QEMU's
// hw/misc/macio/cuda.c, the commands as Apple documents them for Egret and Cuda):
//   VIA 1 port B: PB3 TREQ (from Cuda, low = Cuda has data or acknowledges), PB4 BYTEACK and
//   PB5 TIP (from the Mac, TIP low = transaction in progress); the bytes go through the VIA
//   shift register (clocked by Cuda on CB1).
//   The Mac sends a packet by putting the shift register in output mode, writing the first
//   byte and lowering TIP, then a byte for each BYTEACK toggle; raising TIP ends it. Cuda
//   answers with a packet: TREQ low, and a byte in the shift register for each change of
//   TIP/BYTEACK; TREQ goes high with the last byte. Every byte ends with a shift register
//   interrupt, a little later.
// Packets: [0 = ADB, command, data...], [1 = pseudo command, command, data...]. Answers:
// [0, flags, ADB command, data...] (flags: 2 = no answer from the device, $40 = auto-poll
// data), [1, 0, command, data...], [2, error, 1, command], [3] = one-second tick. In one-second
// mode 3 the tick is the answer to "get time" ([1, 0, 3, time]): the ROM sets Time from it
// (it never asks for the time itself).
// The parameter RAM (256 bytes) is reached with the PRAM commands ($07/$0C, address 0-$FF)
// and as Cuda memory ($02/$08, address $100-$1FF); reads answer from the address on, until
// the Mac stops reading.
'use strict';

const CUDA = (() => {
  const TREQ = 0x08, TACK = 0x10, TIP = 0x20;

  function create(hooks) {
    // hooks: via, now(), clock, rtc, powerOff(), restart(), trace(dir, bytes)
    const via = hooks.via, rtc = hooks.rtc;
    const DELAY = Math.round(hooks.clock * 0.0001);   // 100 us from a byte to its interrupt
    const adb = ADB.devices();
    let lastB = TIP | TACK, treq = false;              // treq: TREQ asserted (low)
    let out = [], inData = [], inIdx = 0, srAt = 0;
    let autopoll = false, pollMs = 11, pollMask = 0xffff, pollAt = 0, pollNext = 0;
    let oneSec = 0;

    function srLater() { srAt = hooks.now() + DELAY; }
    function timeBytes() { const t = rtc.seconds; return [t >>> 24, (t >> 16) & 255, (t >> 8) & 255, t & 255]; }

    function send(bytes) {
      if (hooks.trace) hooks.trace('<', bytes);
      inData = bytes; inIdx = 0;
      update(lastB);
      srLater();
    }

    // A change of port B (the Mac's outputs).
    function update(b) {
      let received = false;
      if (!(b & TIP)) {
        if (via.state.acr & 0x10) {                    // shift register out: Mac to Cuda
          if ((b ^ lastB) & (TACK | TIP)) { out.push(via.state.sr); srLater(); }
        } else if (inIdx < inData.length) {            // shift register in: Cuda to Mac
          if ((b ^ lastB) & (TACK | TIP)) {
            via.state.sr = inData[inIdx++];
            if (inIdx >= inData.length) treq = false;
            srLater();
          }
        }
      } else {
        if ((lastB & TIP) && ((b ^ lastB) & TACK)) {
          // idle handshake: TREQ follows BYTEACK
          treq = !(b & TACK);
          srLater();
        } else {
          if (!(lastB & TIP)) {                        // end of a transaction
            received = out.length > 0;
            if (inIdx < inData.length && inIdx > 0) { inData = []; inIdx = 0; treq = false; }   // the Mac stopped reading
            srLater();
          }
          if (inIdx < inData.length) treq = true;
        }
      }
      lastB = b;
      if (received) { const p = out; out = []; packet(p); }
    }

    function adbCommand(p) {
      const cmd = p[1] & 0xff, addr = cmd >> 4, reg = cmd & 3;
      const d = adb.find(addr);
      switch ((cmd >> 2) & 3) {
        case 0:
          if ((cmd & 15) === 0) adb.reset();           // SendReset (Flush: nothing to do)
          return send([0, 0, cmd]);
        case 2:
          adb.listen(d, reg, p.slice(2));
          return send([0, d ? 0 : 2, cmd]);
        case 3: {
          const data = adb.talk(d, reg);
          return send(data ? [0, 0, cmd].concat(data) : [0, 2, cmd]);
        }
      }
      send([0, 0, cmd]);
    }

    function pseudo(p) {
      const cmd = p[1], a = p.slice(2), ok = (data) => send([1, 0, cmd].concat(data || []));
      switch (cmd) {
        case 0x01: autopoll = a[0] !== 0; pollAt = autopoll ? hooks.now() : 0; return ok();
        case 0x02: {                                                        // read Cuda memory: PRAM at $100-$1FF
          const at = (a[0] << 8) | a[1], data = [];
          for (let i = at; i < 0x200; i++) data.push(i >= 0x100 ? rtc.pram[i - 0x100] : 0);
          return ok(data.length ? data : [0]);
        }
        case 0x03: return ok(timeBytes());
        case 0x07: {                                                        // read PRAM: from the address on
          const at = ((a[0] << 8) | a[1]) & 0xff, data = [];
          for (let i = at; i < 256; i++) data.push(rtc.pram[i]);
          return ok(data);
        }
        case 0x08: {                                                        // write Cuda memory
          const at = (a[0] << 8) | a[1];
          for (let i = 2; i < a.length; i++) if (at + i - 2 >= 0x100 && at + i - 2 < 0x200) rtc.pram[at + i - 2 - 0x100] = a[i];
          rtc.changed();
          return ok();
        }
        case 0x09: rtc.set(((a[0] << 24) | (a[1] << 16) | (a[2] << 8) | a[3]) >>> 0); return ok();
        case 0x0a: ok(); hooks.powerOff && hooks.powerOff(); return;
        case 0x0c: {                                                        // write PRAM
          const at = ((a[0] << 8) | a[1]) & 0xff;
          for (let i = 2; i < a.length && at + i - 2 < 256; i++) rtc.pram[at + i - 2] = a[i];
          rtc.changed();
          return ok();
        }
        case 0x11: ok(); hooks.restart && hooks.restart(); return;
        case 0x14: if (a[0]) pollMs = a[0]; return ok();
        case 0x16: return ok([pollMs]);
        case 0x19: pollMask = (a[0] << 8) | a[1]; return ok();
        case 0x1a: return ok([pollMask >> 8, pollMask & 255]);
        case 0x1b: oneSec = a[0]; return ok();
      }
      ok();                                                                 // anything else: accepted
    }

    function packet(p) {
      if (hooks.trace) hooks.trace('>', p);
      if (p[0] === 0 && p.length >= 2) adbCommand(p);
      else if (p[0] === 1 && p.length >= 2) pseudo(p);
      else send([2, 2, p[0], p[1] || 0]);
    }

    const idle = () => (lastB & TIP) && inIdx >= inData.length && !out.length;
    // A packet Cuda starts by itself waits until the Mac has taken the interrupt of the last
    // transaction: one interrupt for both, and the Mac would wait forever for the second.
    const ready = () => idle() && !srAt && !(via.state.ifr & via.IFR_SR);
    let tickDue = false;

    function poll(now) {
      pollAt = now + Math.round(hooks.clock * pollMs / 1000);
      if (!ready()) return;
      const devs = adb.devs;
      for (let k = 0; k < devs.length; k++) {
        const d = devs[(pollNext + k) % devs.length];
        if (!((pollMask >> d.addr) & 1) || !adb.hasData(d)) continue;
        pollNext = (pollNext + k) % devs.length;
        const data = adb.talk(d, 0);
        if (data) { send([0, 0x40, (d.addr << 4) | 0x0c].concat(data)); return; }
      }
    }

    return {
      portB(v) { if ((v ^ lastB) & (TIP | TACK)) update(v & (TIP | TACK)); },
      // Bit for VIA 1 port B: PB3 is TREQ (active low).
      treqBit: () => (treq ? 0 : TREQ),
      run(now) {
        if (srAt && now >= srAt) { srAt = 0; via.flag(via.IFR_SR); }
        if (tickDue && ready()) { tickDue = false; send(oneSec === 3 ? [1, 0, 3].concat(timeBytes()) : [3]); }
        if (pollAt && now >= pollAt) poll(now);
      },
      nextEvent() { return Math.min(srAt || Infinity, pollAt || Infinity); },
      // Once a second: the tick packet, when the Mac asked for it.
      second() { if (oneSec) tickDue = true; },
      key: adb.key, button: adb.button,
      reset() {
        lastB = TIP | TACK; treq = false; out = []; inData = []; inIdx = 0; srAt = 0;
        autopoll = false; pollAt = 0; pollMs = 11; pollMask = 0xffff; oneSec = 0; tickDue = false; adb.reset();
      }
    };
  }

  return { create };
})();

if (typeof module !== 'undefined') module.exports = CUDA;
