// Rockwell/Synertek 6522 VIA as used in the Macintosh Plus.
// The timers run at the E clock (CPU clock / hooks.div: 10 on the Plus, 20 on the Mac II)
// and are brought up to date lazily
// from the CPU clock on every access and when the scheduler calls advance().
'use strict';

const VIA = (() => {
  const IFR_CA2 = 1, IFR_CA1 = 2, IFR_SR = 4, IFR_CB2 = 8, IFR_CB1 = 16, IFR_T2 = 32, IFR_T1 = 64;

  function create(hooks) {
    // hooks: now(), portA(value), portB(value), inA(), inB(), irq(on), srOut(byte), srRead(), div
    const D = hooks.div || 10;
    const v = {
      ora: 0, orb: 0, ddra: 0, ddrb: 0, t1c: 0xffff, t1l: 0xffff, t2c: 0xffff, t2l: 0xff,
      sr: 0, acr: 0, pcr: 0, ifr: 0, ier: 0, t1on: false, t2on: false, base: 0, irqOn: false
    };

    const outA = () => (v.ora & v.ddra) | (~v.ddra & 0xff);   // inputs are pulled up
    const outB = () => (v.orb & v.ddrb) | (~v.ddrb & 0xff);

    function update() {
      const on = (v.ifr & v.ier & 0x7f) !== 0;
      if (on !== v.irqOn) { v.irqOn = on; hooks.irq(on); }
    }
    function flag(f) { v.ifr |= f; update(); }
    function clear(f) { v.ifr &= ~f; update(); }

    // Run the timers up to the current CPU clock.
    function advance(now) {
      const ticks = Math.floor((now - v.base) / D);
      if (ticks <= 0) return;
      v.base += ticks * D;
      // Timer 1
      if (ticks <= v.t1c) v.t1c -= ticks;
      else {
        let rest = ticks - v.t1c - 1;
        if (v.t1on) v.ifr |= IFR_T1;
        if (v.acr & 0x40) {            // free running: reload from the latch
          const period = v.t1l + 2;
          rest %= period;
          v.t1c = rest <= v.t1l ? v.t1l - rest : 0xffff;
        } else {
          v.t1on = false;
          v.t1c = 0xffff - (rest % 0x10000);
        }
      }
      // Timer 2 (one shot)
      if (ticks <= v.t2c) v.t2c -= ticks;
      else {
        const rest = ticks - v.t2c - 1;
        if (v.t2on) { v.ifr |= IFR_T2; v.t2on = false; }
        v.t2c = 0xffff - (rest % 0x10000);
      }
      update();
    }

    // CPU clock of the next timer interrupt, or Infinity.
    function nextEvent() {
      let t = Infinity;
      if (v.t1on || (v.acr & 0x40)) t = v.base + (v.t1c + 1) * D;
      if (v.t2on) t = Math.min(t, v.base + (v.t2c + 1) * D);
      return t;
    }

    const ca2Independent = () => (v.pcr & 0x0a) === 0x02;
    const cb2Independent = () => (v.pcr & 0xa0) === 0x20;

    function read(r) {
      advance(hooks.now());
      switch (r) {
        case 0: clear(IFR_CB1 | (cb2Independent() ? 0 : IFR_CB2)); return (v.orb & v.ddrb) | (hooks.inB() & ~v.ddrb & 0xff);
        case 1: clear(IFR_CA1 | (ca2Independent() ? 0 : IFR_CA2)); return (v.ora & v.ddra) | (hooks.inA() & ~v.ddra & 0xff);
        case 15: return (v.ora & v.ddra) | (hooks.inA() & ~v.ddra & 0xff);
        case 2: return v.ddrb;
        case 3: return v.ddra;
        case 4: clear(IFR_T1); return v.t1c & 0xff;
        case 5: return v.t1c >> 8;
        case 6: return v.t1l & 0xff;
        case 7: return v.t1l >> 8;
        case 8: clear(IFR_T2); return v.t2c & 0xff;
        case 9: return v.t2c >> 8;
        case 10: { clear(IFR_SR); const s = v.sr; hooks.srRead(); return s; }
        case 11: return v.acr;
        case 12: return v.pcr;
        case 13: return (v.ifr & 0x7f) | ((v.ifr & v.ier & 0x7f) ? 0x80 : 0);
        case 14: return v.ier | 0x80;
      }
      return 0;
    }

    function write(r, x) {
      advance(hooks.now());
      switch (r) {
        case 0: v.orb = x; clear(IFR_CB1 | (cb2Independent() ? 0 : IFR_CB2)); hooks.portB(outB()); break;
        case 1: v.ora = x; clear(IFR_CA1 | (ca2Independent() ? 0 : IFR_CA2)); hooks.portA(outA()); break;
        case 15: v.ora = x; hooks.portA(outA()); break;
        case 2: v.ddrb = x; hooks.portB(outB()); break;
        case 3: v.ddra = x; hooks.portA(outA()); break;
        case 4: case 6: v.t1l = (v.t1l & 0xff00) | x; break;
        case 5: v.t1l = (v.t1l & 0xff) | (x << 8); v.t1c = v.t1l; v.t1on = true; clear(IFR_T1); break;
        case 7: v.t1l = (v.t1l & 0xff) | (x << 8); clear(IFR_T1); break;
        case 8: v.t2l = x; break;
        case 9: v.t2c = (x << 8) | v.t2l; v.t2on = true; clear(IFR_T2); break;
        case 10: v.sr = x; clear(IFR_SR); if (v.acr & 0x10) hooks.srOut(x); break;
        case 11: v.acr = x; break;
        case 12: v.pcr = x; break;
        case 13: clear(x & 0x7f); break;
        case 14: if (x & 0x80) v.ier |= x & 0x7f; else v.ier &= ~x & 0x7f; update(); break;
      }
    }

    // The keyboard shifts a byte in (shift register in "shift in under external clock" mode).
    function shiftIn(b) { v.sr = b & 0xff; flag(IFR_SR); }
    const shiftMode = () => (v.acr >> 2) & 7;

    function reset(now) {
      v.ora = v.orb = v.ddra = v.ddrb = 0; v.acr = v.pcr = 0; v.ifr = v.ier = 0;
      v.t1on = v.t2on = false; v.base = now;
      update();
      hooks.portA(outA()); hooks.portB(outB());
    }

    return { read, write, advance, nextEvent, flag, clear, shiftIn, shiftMode, reset, outA, outB, state: v,
      IFR_CA1, IFR_CA2, IFR_SR, IFR_CB1, IFR_CB2, IFR_T1, IFR_T2 };
  }

  return { create };
})();

if (typeof module !== 'undefined') module.exports = VIA;
