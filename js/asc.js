// Apple Sound Chip (ASC, version $00) of the Macintosh II, at $F14000 (as MAME's asc.cpp).
//   $000-$3FF FIFO A, $400-$7FF FIFO B (FIFO mode: every write queues a sample; in
//             wavetable mode the same 2 KB hold four 512-byte waves)
//   $800 version, $801 mode (0 off, 1 FIFO, 2 wavetable), $802 control (bit 1 stereo),
//   $803 FIFO control (bit 7 clears the FIFOs), $804 FIFO status (read clears, writable; bit 0 FIFO A
//   half empty, bit 1 FIFO A full, bits 2/3 the same for B: the Sound Manager fills a FIFO
//   until it reads "full", then waits for the half-empty interrupt), $805 wavetable control,
//   $806 volume (bits 7-5), $807 sample rate (0 = 22257 Hz), $810+8v phase, $814+8v increment.
// Samples are unsigned 8 bits; the chip plays 370 per frame here (22.25 kHz) and raises its
// interrupt (VIA 2 CB1 on the Mac II) when a FIFO falls to half full.
// hooks.easc: the Enhanced ASC of the Quadra 700 (version $B0, as MAME): FIFO mode only, the
// status bits are not cleared by reading $804 (bit 0/2 FIFO A/B less than half full, bit 1/3
// empty or full), $807 reads 3, $F09/$F29 = FIFO A/B interrupt disable (bit 0), $F04-$F05 and
// $F24-$F25 = sample rate step - 1 (16.16, $10000 = 44.1 kHz) used when bit 7 of the FIFO
// control ($F08/$F28) is set; otherwise the chip plays 44.1 kHz.
'use strict';

const ASC = (() => {
  function create(hooks) {
    // hooks: irq() — a FIFO became half empty or empty
    const easc = !!hooks.easc;
    const mem = new Uint8Array(0x800);
    const regs = new Uint8Array(easc ? 0x800 : 0x40);
    const accum = [0, 0];
    let line = false;                                          // EASC interrupt line
    const setLine = on => { if (on && !line) hooks.irq(); line = on; };
    const fifo = [{ rd: 0, wr: 0, n: 0 }, { rd: 0, wr: 0, n: 0 }];
    const phase = new Uint32Array(4), incr = new Uint32Array(4);

    function clearFifos() { for (const f of fifo) f.rd = f.wr = f.n = 0; }

    function read(a) {
      a &= 0xfff;
      if (a < 0x800) return mem[a];
      const r = a - 0x800;
      if (r === 0) return easc ? 0xb0 : 0x00;                  // version
      if (easc) {
        if (r === 4) { if (!(regs[4] & 4)) line = false; return regs[4]; }
        if (r === 7) return 3;
        if (r >= 0x40) return regs[r];
      }
      if (r === 4) { const v = regs[4]; regs[4] = 0; return v; }
      if (r >= 0x10 && r < 0x30) {
        const v = (r - 0x10) >> 3, w = (r & 4) ? incr[v] : phase[v], k = r & 3;
        return (w >>> (24 - 8 * k)) & 0xff;
      }
      return r < 0x40 ? regs[r] : 0;
    }

    function write(a, v) {
      a &= 0xfff;
      if (easc) { if (eascWrite(a, v)) return; }
      if (a < 0x800) {
        if (regs[1] === 1) {                                   // FIFO mode: queue the sample
          const n = a >> 10, f = fifo[n];
          if (f.n < 0x400) { mem[n * 0x400 + f.wr] = v; f.wr = (f.wr + 1) & 0x3ff; f.n++; }
          if (f.n > 0x200) regs[4] &= n ? ~0x04 : ~0x01;
          if (f.n >= 0x400) regs[4] |= n ? 0x08 : 0x02;                 // full
        } else mem[a] = v;
        return;
      }
      const r = a - 0x800;
      if (r >= 0x40) return;
      if (r >= 0x10 && r < 0x30) {
        const vo = (r - 0x10) >> 3, k = r & 3, sh = 24 - 8 * k;
        const arr = (r & 4) ? incr : phase;
        arr[vo] = ((arr[vo] & ~(0xff << sh)) | (v << sh)) >>> 0;
        return;
      }
      if (r === 3 && (v & 0x80)) clearFifos();
      if (r === 1 && v !== regs[1]) clearFifos();
      // $804 is writable too: code that hooks the sound interrupt (Prince of Persia) reads the
      // status, which clears it, and writes it back for the Sound Manager's handler; if the
      // write were lost that handler would see nothing to do and the sound would stop.
      // The interrupt line follows the status bits, so a non-zero write raises it again.
      if (r === 4) { regs[4] = v; if (v & 0x0f) hooks.irq(); return; }
      if (r !== 0) regs[r] = v;
    }

    // EASC registers and FIFO writes (true = done).
    function eascWrite(a, v) {
      if (a < 0x800) {
        const n = a >> 10, f = fifo[n], half = n ? 4 : 1, full = n ? 8 : 2;
        if (f.n < 0x400) { mem[n * 0x400 + f.wr] = v; f.wr = (f.wr + 1) & 0x3ff; f.n++; }
        if (f.n >= 0x200) { regs[4] &= ~half; if (f.n >= 0x3ff) regs[4] |= full; }
        else if (f.n > 0) regs[4] &= ~full;
        return true;
      }
      const r = a - 0x800;
      if (r === 1) { v &= 1; if (v !== regs[1]) clearFifos(); regs[1] = v; regs[4] |= 8; return true; }
      if (r === 2) return true;
      if (r === 4) { regs[4] = v; return true; }
      if (r === 0x709 || r === 0x729) {
        const half = r === 0x709 ? 1 : 4;
        if (!(v & 1) && (regs[r] & 1) && (regs[4] & half)) setLine(true);
        else if (v & 1) setLine(false);
        regs[r] = v & 1;
        return true;
      }
      if (r >= 0x40 && r < 0x800) { regs[r] = v; return true; }
      return false;
    }
    function eascPop(n) {
      const f = fifo[n], half = n ? 4 : 1, empty = n ? 8 : 2, cap = f.n;
      const s = mem[n * 0x400 + f.rd];
      if (f.n) { f.rd = (f.rd + 1) & 0x3ff; f.n--; }
      if (cap <= 0x1ff) { regs[4] |= half; if (!(regs[n ? 0x729 : 0x709] & 1)) setLine(true); }
      else regs[4] &= ~half;
      if (cap === 0) regs[4] |= empty; else regs[4] &= ~empty;
      return s;
    }
    // FIFO control bits 1-0 select CD-XA ADPCM (1 = 8, 2 = 4, 3 = 2 bits a sample; the start
    // chime is 4-bit): blocks of 28 samples after a byte with the filter (bits 5-4) and the
    // shift (bits 3-0); the two filter coefficients of each of the four filters are at
    // $F10-$F17 ($F30-$F37 for B). Decoded as in MAME's asc.cpp. An empty FIFO plays silence.
    const last = [0, 0];
    const xa = [0, 1].map(() => ({ pos: 0, param: 0, sub: 0, byte: 0, s0: 0, s1: 0 }));
    const s8 = v => (v << 24) >> 24;
    function decodeXA(n, mode) {
      const x = xa[n], base = n ? 0x730 : 0x710;
      if (x.pos === 0) { x.param = eascPop(n); x.sub = 0; }
      const f = (x.param >> 4) & 3, shift = Math.min(x.param & 15, 12);
      const k0 = s8(regs[base + f * 2 + 1]), k1 = s8(regs[base + f * 2]);
      let raw;
      if (mode === 1) raw = (eascPop(n) << 24) >> 16;
      else if (mode === 2) {
        if (x.sub === 0) { x.byte = eascPop(n); raw = ((x.byte & 15) << 28) >> 16; x.sub = 1; }
        else { raw = ((x.byte >> 4) << 28) >> 16; x.sub = 0; }
      } else {
        if (x.sub === 0) x.byte = eascPop(n);
        raw = (((x.byte >> (x.sub * 2)) & 3) << 30) >> 16;
        x.sub = (x.sub + 1) & 3;
      }
      let v = (raw >> shift) + ((k0 * x.s0 + k1 * x.s1 + 32) >> 6);
      v = Math.max(-32768, Math.min(32767, v));
      x.s1 = x.s0; x.s0 = v;
      if (++x.pos >= 28) x.pos = 0;
      return v;
    }
    function eascSample() {
      if (!(regs[1] & 1)) { regs[4] |= 4; return 0; }
      for (let n = 0; n < 2; n++) {
        const ctl = regs[n ? 0x728 : 0x708];
        const step = (ctl & 0x80) ? ((regs[n ? 0x724 : 0x704] << 8) | regs[n ? 0x725 : 0x705]) + 1 : 0x10000;
        accum[n] += step * (44100 / 22254.5);
        const k = Math.floor(accum[n] / 0x10000);
        accum[n] -= k * 0x10000;
        for (let i = 0; i < k; i++) {
          if (!fifo[n].n) { eascPop(n); last[n] = 0; xa[n].pos = 0; continue; }
          last[n] = (ctl & 3) ? decodeXA(n, ctl & 3) : (eascPop(n) - 128) << 8;
        }
      }
      return (last[0] + last[1]) / 65536;
    }

    // One output sample (-1..1).
    function sample() {
      if (easc) return eascSample();
      const mode = regs[1];
      let s = 0;
      if (mode === 1) {
        let a = 0, b = 0;
        const fa = fifo[0], fb = fifo[1];
        if (fa.n) { a = mem[fa.rd] - 128; fa.rd = (fa.rd + 1) & 0x3ff; fa.n--; check(0, fa); }
        if (fb.n) { b = mem[0x400 + fb.rd] - 128; fb.rd = (fb.rd + 1) & 0x3ff; fb.n--; check(1, fb); }
        s = (regs[2] & 2) ? (a + b) / 2 : a;
      } else if (mode === 2) {
        for (let v = 0; v < 4; v++) {
          phase[v] = (phase[v] + incr[v]) >>> 0;
          s += mem[v * 0x200 + ((phase[v] >>> 15) & 0x1ff)] - 128;
        }
        s /= 4;
      }
      const vol = regs[6] >> 5;
      return s / 128 * (vol / 7);
    }

    function check(n, f) {
      if (f.n === 0x1ff) { regs[4] |= n ? 4 : 1; hooks.irq(); }        // half empty
    }

    return {
      read, write, sample,
      reset() {
        mem.fill(0); regs.fill(0); clearFifos(); phase.fill(0); incr.fill(0);
        if (easc) { regs[0x709] = regs[0x729] = 1; regs[4] = 0x0f; line = false; accum[0] = accum[1] = 0; last[0] = last[1] = 0; for (const x of xa) Object.assign(x, { pos: 0, param: 0, sub: 0, byte: 0, s0: 0, s1: 0 }); }
      }
    };
  }

  return { create };
})();

if (typeof module !== 'undefined') module.exports = ASC;
