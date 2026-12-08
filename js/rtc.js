// Macintosh Plus real-time clock: seconds counter, 20 bytes of classic PRAM inside
// 256 bytes of extended PRAM, serial protocol on VIA port B (PB0 data, PB1 clock, PB2 enable).
// The RTC presents read bits on the falling clock edge and samples/counts on the rising edge.
'use strict';

const RTC = (() => {
  // Seconds since 1 January 1904, local time (what the Mac expects).
  function macNow() {
    const now = new Date();
    return Math.floor(now.getTime() / 1000) - now.getTimezoneOffset() * 60 + 2082844800;
  }

  function create(hooks) {
    // hooks: changed(pram) when PRAM is written
    const pram = new Uint8Array(256);
    let seconds = macNow() >>> 0;
    let wp = 0, enabled = false, clock = 0, dataOut = 1;
    let state = 'cmd', shift = 0, count = 0, cmd = 0, addr = 0;

    function readByte(a) {
      if (a < 8) return (seconds >>> ((a & 3) * 8)) & 0xff;
      if (a < 12) return pram[a];          // classic PRAM $08-$0B
      if (a >= 16) return pram[a];         // classic PRAM $10-$1F
      return 0;
    }
    function writeByte(a, b) {
      if (a === 13) { wp = b; return; }    // write-protect register
      if (wp & 0x80) return;
      if (a < 8) {
        const sh = (a & 3) * 8;
        seconds = ((seconds & ~(0xff << sh)) | (b << sh)) >>> 0;
      } else if (a < 12 || a >= 16) { pram[a] = b; hooks.changed(pram); }
    }

    function gotByte(b) {
      if (state === 'cmd') {
        cmd = b;
        if ((b & 0x78) === 0x38) { state = 'xaddr'; return; }    // extended PRAM command
        addr = (b >> 2) & 0x1f;
        if (b & 0x80) { state = 'read'; shift = readByte(addr); }
        else state = 'write';
      } else if (state === 'xaddr') {
        addr = ((cmd & 7) << 5) | ((b >> 2) & 0x1f);
        if (cmd & 0x80) { state = 'xread'; shift = pram[addr]; }
        else state = 'xwrite';
      } else if (state === 'write') { writeByte(addr, b); state = 'done'; }
      else if (state === 'xwrite') { if (!(wp & 0x80)) { pram[addr] = b; hooks.changed(pram); } state = 'done'; }
    }

    // New value of VIA port B (outputs only matter).
    function port(b) {
      const en = (b & 4) === 0;
      if (!en) { enabled = false; state = 'cmd'; count = 0; clock = b & 2; dataOut = 1; return; }
      if (!enabled) { enabled = true; state = 'cmd'; count = 0; shift = 0; }
      const c = b & 2;
      const reading = state === 'read' || state === 'xread';
      if (!c && clock && reading) { dataOut = (shift >> 7) & 1; shift = (shift << 1) & 0xff; }
      if (c && !clock) {
        if (reading) { if (++count === 8) { count = 0; state = 'done'; } }
        else if (state !== 'done') {
          shift = ((shift << 1) | (b & 1)) & 0xff;
          if (++count === 8) { count = 0; const x = shift; shift = 0; gotByte(x); }
        }
      }
      clock = c;
    }

    return {
      port,
      data: () => dataOut,
      tick() { seconds = (seconds + 1) >>> 0; },
      // Once a second (emulated): follow the computer's clock, not the emulated one, which runs
      // fast at Max speed and slow when the computer cannot keep up. The Mac reads the RTC only
      // at start-up and then counts seconds in the low-memory global Time ($20C), which the
      // Finder and the Alarm Clock show: it is set too, once the system has set it up (within
      // two days of the real time, so a start-up memory test is left alone).
      follow(ram) {
        seconds = macNow() >>> 0;
        const t = ((ram[0x20c] << 24) | (ram[0x20d] << 16) | (ram[0x20e] << 8) | ram[0x20f]) >>> 0;
        const v = (seconds - 1) >>> 0;                    // the one-second interrupt adds 1
        if (t !== v && Math.abs(t - v) < 2 * 86400) {
          ram[0x20c] = v >>> 24; ram[0x20d] = (v >> 16) & 255; ram[0x20e] = (v >> 8) & 255; ram[0x20f] = v & 255;
        }
      },
      pram,
      load(bytes) { if (bytes && bytes.length === 256) pram.set(bytes); },
      sync() { seconds = macNow() >>> 0; },
      set(t) { seconds = t >>> 0; },                     // the Cuda sets the clock this way
      changed() { hooks.changed(pram); },
      get seconds() { return seconds; }
    };
  }

  return { create, macNow };
})();

if (typeof module !== 'undefined') module.exports = RTC;
