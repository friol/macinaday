// Motorola 68881 floating-point coprocessor (the Macintosh II always has one), emulated for
// the SAE core: js/cpu-glue.js hands over every F-line opcode of coprocessor 1 before the
// core runs it. Values are kept as JavaScript doubles (64 bits instead of the 68881's 80):
// enough for SANE and applications, with the last digits of some results slightly off.
// Covers the general instructions (FMOVE in every format, arithmetic, transcendental,
// FMOVECR constants), FMOVE/FMOVEM of data and control registers, FBcc, FScc, FDBcc,
// FTRAPcc, FSAVE and FRESTORE. Exceptions are not raised (the status bits are not kept).
'use strict';

const FPU = (() => {
  const SIZE = [4, 4, 12, 12, 2, 8, 1, 12];                 // L S X P W D B (P with k)
  const CONST = {
    0x00: Math.PI, 0x0b: Math.LOG10E * Math.LN2, 0x0c: Math.E, 0x0d: Math.LOG2E, 0x0e: Math.LOG10E,
    0x0f: 0, 0x30: Math.LN2, 0x31: Math.LN10
  };
  for (let i = 0; i <= 13; i++) CONST[0x32 + i] = Math.pow(10, i === 0 ? 0 : Math.pow(2, i - 1));

  // opts.m040: the 68040's built-in FPU (its FSAVE idle frame is $41000000, 4 bytes).
  // opts.cpu: the CPU whose registers and memory it uses (CPUWASM); default SAE (CPUGLUE).
  function create(opts) {
    const m040 = !!(opts && opts.m040);
    const fp = new Float64Array(8).fill(NaN);
    let fpcr = 0, fpsr = 0, fpiar = 0, used = false;
    const c = opts && opts.cpu && opts.cpu.wasm ? opts.cpu : null;
    const g = c || CPUGLUE;
    let pc = 0;

    const rd8 = c ? c.rd8 : a => SAER_Memory_get8(a >>> 0);
    const rd16 = c ? c.rd16 : a => SAER_Memory_get16(a >>> 0);
    const rd32 = c ? c.rd32 : a => SAER_Memory_get32(a >>> 0);
    const wr8 = c ? c.wr8 : (a, v) => SAER_Memory_put8(a >>> 0, v & 0xff);
    const wr16 = c ? c.wr16 : (a, v) => SAER_Memory_put16(a >>> 0, v & 0xffff);
    const wr32 = c ? c.wr32 : (a, v) => SAER_Memory_put32(a >>> 0, v >>> 0);
    const next16 = () => { const v = rd16(pc); pc = (pc + 2) >>> 0; return v; };
    const next32 = () => { const v = rd32(pc); pc = (pc + 4) >>> 0; return v; };
    const sx16 = v => (v << 16) >> 16, sx8 = v => (v << 24) >> 24;
    const R = c ? c.regs : () => SAER_CPU_regs;

    /* ---------- effective addresses ---------- */
    // Returns { kind: 'd'|'a'|'m', n, addr }. size is the operand size, for (An)+ / -(An)
    // and immediates.
    function ea(mode, reg, size) {
      const r = R();
      switch (mode) {
        case 0: return { kind: 'd', n: reg };
        case 1: return { kind: 'a', n: reg };
        case 2: return { kind: 'm', addr: r.a[reg] >>> 0 };
        case 3: {
          const a = r.a[reg] >>> 0, step = (reg === 7 && size === 1) ? 2 : size;
          r.a[reg] = (a + step) >>> 0;
          return { kind: 'm', addr: a };
        }
        case 4: {
          const step = (reg === 7 && size === 1) ? 2 : size;
          r.a[reg] = (r.a[reg] - step) >>> 0;
          return { kind: 'm', addr: r.a[reg] >>> 0 };
        }
        case 5: return { kind: 'm', addr: (r.a[reg] + sx16(next16())) >>> 0 };
        case 6: return { kind: 'm', addr: indexed(r.a[reg] >>> 0) };
        case 7:
          switch (reg) {
            case 0: return { kind: 'm', addr: sx16(next16()) >>> 0 };
            case 1: return { kind: 'm', addr: next32() };
            case 2: { const base = pc; return { kind: 'm', addr: (base + sx16(next16())) >>> 0 }; }
            case 3: return { kind: 'm', addr: indexed(pc) };
            case 4: {                                         // immediate
              const a = size === 1 ? pc + 1 : pc;
              pc = (pc + (size === 1 ? 2 : size)) >>> 0;
              return { kind: 'm', addr: a >>> 0 };
            }
          }
      }
      return null;
    }

    // (d8,An,Xn) and the 68020 full extension formats (memory indirect included).
    function indexed(base) {
      const r = R(), ext = next16();
      const xr = (ext >> 12) & 15;
      let idx = xr < 8 ? r.d[xr] | 0 : r.a[xr - 8] | 0;
      if (!(ext & 0x800)) idx = sx16(idx & 0xffff);
      idx = Math.imul(idx, 1 << ((ext >> 9) & 3));
      if (!(ext & 0x100)) return (base + sx8(ext & 0xff) + idx) >>> 0;
      const bdSize = (ext >> 4) & 3, iis = ext & 7;
      let bd = 0;
      if (bdSize === 2) bd = sx16(next16()); else if (bdSize === 3) bd = next32() | 0;
      if (ext & 0x80) base = 0;
      if (ext & 0x40) idx = 0;
      if (!iis) return (base + bd + idx) >>> 0;
      let od = 0;
      if ((iis & 3) === 2) od = sx16(next16()); else if ((iis & 3) === 3) od = next32() | 0;
      if (iis & 4) return (rd32((base + bd) >>> 0) + idx + od) >>> 0;            // post-indexed
      return (rd32((base + bd + idx) >>> 0) + od) >>> 0;                         // pre-indexed
    }

    /* ---------- number formats ---------- */
    const f32 = new Float32Array(1), u32of32 = new Uint32Array(f32.buffer);
    const f64 = new Float64Array(1), u32of64 = new Uint32Array(f64.buffer);   // little endian: [lo, hi]

    function extToNum(se, hi, lo) {
      const s = se & 0x8000 ? -1 : 1, e = se & 0x7fff;
      if (e === 0x7fff) return ((hi & 0x7fffffff) || lo) ? NaN : s * Infinity;
      const m = hi * 4294967296 + lo;
      if (m === 0) return s * 0;
      let x = m, k = e - 16383 - 63;
      while (k > 1000) { x *= Math.pow(2, 1000); k -= 1000; }
      while (k < -1000) { x *= Math.pow(2, -1000); k += 1000; }
      return s * x * Math.pow(2, k);
    }
    function numToExt(v) {
      const s = (v < 0 || (v === 0 && 1 / v < 0)) ? 0x8000 : 0;
      if (isNaN(v)) return [0x7fff, 0xffffffff, 0xffffffff];
      if (v === 0) return [s, 0, 0];
      if (!isFinite(v)) return [s | 0x7fff, 0, 0];
      let a = Math.abs(v), e = Math.floor(Math.log2(a));
      let m = a / Math.pow(2, e);
      if (!isFinite(m) || m === 0) { m = a * Math.pow(2, -e + 100) / Math.pow(2, 100); }
      while (m >= 2) { m /= 2; e++; }
      while (m < 1) { m *= 2; e--; }
      const hi = Math.floor(m * 2147483648), lo = Math.floor((m * 2147483648 - hi) * 4294967296);
      return [s | (e + 16383), hi >>> 0, lo >>> 0];
    }

    function packedToNum(a) {
      const b = []; for (let i = 0; i < 12; i++) b.push(rd8(a + i));
      const exp = ((b[0] & 15) * 100) + ((b[1] >> 4) * 10) + (b[1] & 15);
      let digits = String(b[3] & 15) + '.';
      for (let i = 4; i < 12; i++) digits += (b[i] >> 4) + '' + (b[i] & 15);
      if ((b[0] & 0x30) === 0x30) return (b[0] & 0x80) ? -Infinity : Infinity;
      const v = parseFloat(digits + 'e' + ((b[0] & 0x40) ? '-' : '') + exp);
      return (b[0] & 0x80) ? -v : v;
    }
    function numToPacked(a, v, k) {
      const b = new Array(12).fill(0);
      if (v < 0 || (v === 0 && 1 / v < 0)) b[0] |= 0x80;
      if (!isFinite(v)) { b[0] |= 0x7f; b[1] = 0xff; }
      else {
        let digits = k > 0 ? Math.min(17, k) : 17;
        let s = Math.abs(v).toExponential(digits - 1);
        if (k <= 0) {                                         // -k digits right of the point
          const e10 = v === 0 ? 0 : Math.floor(Math.log10(Math.abs(v)));
          digits = Math.max(1, Math.min(17, e10 + 1 - k));
          s = Math.abs(v).toExponential(digits - 1);
        }
        const [mant, ex] = s.split('e');
        let e = parseInt(ex, 10);
        if (e < 0) { b[0] |= 0x40; e = -e; }
        b[0] |= Math.floor(e / 100) % 10; b[1] = ((Math.floor(e / 10) % 10) << 4) | (e % 10);
        const ds = mant.replace('.', '').padEnd(17, '0');
        b[3] = +ds[0];
        for (let i = 0; i < 8; i++) b[4 + i] = (+ds[1 + 2 * i] << 4) | +ds[2 + 2 * i];
      }
      for (let i = 0; i < 12; i++) wr8(a + i, b[i]);
    }

    function roundInt(x) {
      switch ((fpcr >> 4) & 3) {
        case 1: return Math.trunc(x);
        case 2: return Math.floor(x);
        case 3: return Math.ceil(x);
      }
      const f = Math.floor(x), d = x - f;
      if (d > 0.5) return f + 1;
      if (d < 0.5) return f;
      return (f % 2 === 0) ? f : f + 1;
    }
    const clampInt = (x, lo, hi) => isNaN(x) ? hi : Math.max(lo, Math.min(hi, roundInt(x)));

    // Read an operand of a format from an effective address.
    function load(fmt, loc) {
      const r = R();
      if (loc.kind === 'd') {
        const v = r.d[loc.n] >>> 0;
        switch (fmt) {
          case 0: return v | 0;
          case 1: u32of32[0] = v; return f32[0];
          case 4: return sx16(v & 0xffff);
          case 6: return sx8(v & 0xff);
        }
        return NaN;
      }
      const a = loc.addr;
      switch (fmt) {
        case 0: return rd32(a) | 0;
        case 1: u32of32[0] = rd32(a); return f32[0];
        case 2: return extToNum(rd16(a), rd32(a + 4), rd32(a + 8));
        case 3: return packedToNum(a);
        case 4: return sx16(rd16(a));
        case 5: u32of64[1] = rd32(a); u32of64[0] = rd32(a + 4); return f64[0];
        case 6: return sx8(rd8(a));
      }
      return NaN;
    }
    function store(fmt, loc, v, k) {
      const r = R();
      let bits;
      switch (fmt) {
        case 0: bits = clampInt(v, -2147483648, 2147483647) >>> 0; break;
        case 1: f32[0] = v; bits = u32of32[0]; break;
        case 4: bits = clampInt(v, -32768, 32767) & 0xffff; break;
        case 6: bits = clampInt(v, -128, 127) & 0xff; break;
      }
      if (loc.kind === 'd') {
        const old = r.d[loc.n] >>> 0;
        r.d[loc.n] = fmt === 4 ? ((old & 0xffff0000) | bits) >>> 0 : fmt === 6 ? ((old & 0xffffff00) | bits) >>> 0 : bits;
        return;
      }
      const a = loc.addr;
      switch (fmt) {
        case 0: case 1: wr32(a, bits); break;
        case 4: wr16(a, bits); break;
        case 6: wr8(a, bits); break;
        case 2: { const [se, hi, lo] = numToExt(v); wr16(a, se); wr16(a + 2, 0); wr32(a + 4, hi); wr32(a + 8, lo); break; }
        case 3: case 7: numToPacked(a, v, k); break;
        case 5: f64[0] = v; wr32(a, u32of64[1]); wr32(a + 4, u32of64[0]); break;
      }
    }

    /* ---------- condition codes and predicates ---------- */
    function setCC(v) {
      let cc = 0;
      if (isNaN(v)) cc = 0x01;
      else {
        if (v < 0 || (v === 0 && 1 / v < 0)) cc |= 0x08;
        if (v === 0) cc |= 0x04;
        if (!isFinite(v)) cc |= 0x02;
      }
      fpsr = ((fpsr & 0x00ffffff) | (cc << 24)) >>> 0;
    }
    function test(pred) {
      const cc = fpsr >>> 24, N = !!(cc & 8), Z = !!(cc & 4), NAN = !!(cc & 1);
      switch (pred & 15) {
        case 0: return false;
        case 1: return Z;
        case 2: return !(NAN || Z || N);
        case 3: return Z || !(NAN || N);
        case 4: return N && !(NAN || Z);
        case 5: return Z || (N && !NAN);
        case 6: return !(NAN || Z);
        case 7: return !NAN;
        case 8: return NAN;
        case 9: return NAN || Z;
        case 10: return NAN || !(N || Z);
        case 11: return NAN || Z || !N;
        case 12: return NAN || (N && !Z);
        case 13: return NAN || Z || N;
        case 14: return !Z;
        case 15: return true;
      }
    }

    /* ---------- arithmetic ---------- */
    function precision(v) { return ((fpcr >> 6) & 3) === 1 ? Math.fround(v) : v; }
    function quotient(q) {
      const s = q < 0 ? 0x80 : 0;
      fpsr = ((fpsr & 0xff00ffff) | ((s | (Math.abs(q) & 0x7f)) << 16)) >>> 0;
    }
    function remIEEE(x, y) {
      const q = x / y, f = Math.floor(q), d = q - f;
      let n = d > 0.5 ? f + 1 : d < 0.5 ? f : (f % 2 === 0 ? f : f + 1);
      quotient(n);
      return x - n * y;
    }

    // Returns the result for FPn, or undefined for an unknown operation.
    function operate(op, src, dst, n) {
      switch (op) {
        case 0x00: return src;                                          // FMOVE
        case 0x01: return roundInt(src);                                // FINT
        case 0x02: return Math.sinh(src);
        case 0x03: return Math.trunc(src);                              // FINTRZ
        case 0x04: return Math.sqrt(src);
        case 0x06: return Math.log1p(src);
        case 0x08: return Math.expm1(src);
        case 0x09: return Math.tanh(src);
        case 0x0a: return Math.atan(src);
        case 0x0c: return Math.asin(src);
        case 0x0d: return Math.atanh(src);
        case 0x0e: return Math.sin(src);
        case 0x0f: return Math.tan(src);
        case 0x10: return Math.exp(src);
        case 0x11: return Math.pow(2, src);
        case 0x12: return Math.pow(10, src);
        case 0x14: return Math.log(src);
        case 0x15: return Math.log10(src);
        case 0x16: return Math.log2(src);
        case 0x18: return Math.abs(src);
        case 0x19: return Math.cosh(src);
        case 0x1a: return -src;
        case 0x1c: return Math.acos(src);
        case 0x1d: return Math.cos(src);
        case 0x1e: return src === 0 ? src : (!isFinite(src) ? NaN : Math.floor(Math.log2(Math.abs(src))));   // FGETEXP
        case 0x1f: {                                                    // FGETMAN
          if (src === 0 || !isFinite(src)) return isFinite(src) ? src : NaN;
          let m = Math.abs(src) / Math.pow(2, Math.floor(Math.log2(Math.abs(src))));
          if (m >= 2) m /= 2; else if (m < 1) m *= 2;
          return src < 0 ? -m : m;
        }
        case 0x20: return dst / src;                                    // FDIV
        case 0x21: { const q = Math.trunc(dst / src); quotient(q); return dst % src; }   // FMOD
        case 0x22: return dst + src;
        case 0x23: return dst * src;
        case 0x24: return Math.fround(dst / src);                       // FSGLDIV
        case 0x25: return remIEEE(dst, src);                            // FREM
        case 0x26: return dst * Math.pow(2, Math.trunc(src));           // FSCALE
        case 0x27: return Math.fround(dst * src);                       // FSGLMUL
        case 0x28: return dst - src;
      }
      if (op >= 0x30 && op <= 0x37) { fp[op & 7] = Math.cos(src); return Math.sin(src); }   // FSINCOS
      return undefined;
    }

    /* ---------- instructions ---------- */
    function general(opcode) {
      const cmd = next16();
      const cls = cmd >> 13, mode = (opcode >> 3) & 7, reg = opcode & 7;
      const r = R();
      switch (cls) {
        case 0: case 2: {                                              // to FPn
          const dn = (cmd >> 7) & 7, op = cmd & 0x7f;
          let src;
          if (cls === 0) src = fp[(cmd >> 10) & 7];
          else {
            const fmt = (cmd >> 10) & 7;
            if (fmt === 7) {                                           // FMOVECR
              const c = CONST[cmd & 0x7f];
              fp[dn] = c === undefined ? 0 : c; setCC(fp[dn]); return true;
            }
            const loc = ea(mode, reg, SIZE[fmt]);
            if (!loc || (loc.kind !== 'm' && loc.kind !== 'd')) return false;
            src = load(fmt, loc);
          }
          fpiar = r.instruction_pc >>> 0;
          if (op === 0x38) {                                                                    // FCMP
            const x = fp[dn];
            setCC(isNaN(x) || isNaN(src) ? NaN : x === src ? 0 : x < src ? -1 : 1);
            return true;
          }
          if (op === 0x3a) { setCC(src); return true; }                                         // FTST
          const v = operate(op, src, fp[dn], dn);
          if (v === undefined) return false;
          fp[dn] = op === 0x24 || op === 0x27 ? v : precision(v);
          setCC(fp[dn]);
          return true;
        }
        case 3: {                                                      // FMOVE FPn,<ea>
          const fmt = (cmd >> 10) & 7, v = fp[(cmd >> 7) & 7];
          let k = cmd & 0x7f;
          if (fmt === 7) k = sx8(r.d[(k >> 4) & 7] & 0x7f);           // dynamic k-factor
          else if (fmt === 3) k = (k << 25) >> 25;
          const loc = ea(mode, reg, SIZE[fmt]);
          if (!loc || loc.kind === 'a') return false;
          store(fmt, loc, v, k);
          fpiar = r.instruction_pc >>> 0;
          return true;
        }
        case 4: case 5: {                                              // FMOVE(M) control registers
          const list = (cmd >> 10) & 7, regs = [];
          if (list & 4) regs.push('cr'); if (list & 2) regs.push('sr'); if (list & 1) regs.push('iar');
          if (!regs.length) regs.push('iar');
          const toCpu = cls === 5;
          if (mode <= 1) {                                             // Dn / An: one register
            const arr = mode === 0 ? r.d : r.a;
            const which = regs[0];
            if (toCpu) arr[reg] = (which === 'cr' ? fpcr : which === 'sr' ? fpsr : fpiar) >>> 0;
            else { const v = arr[reg] >>> 0; if (which === 'cr') fpcr = v & 0xfff0; else if (which === 'sr') fpsr = v; else fpiar = v; }
            return true;
          }
          const loc = ea(mode, reg, 4 * regs.length);
          if (!loc) return false;
          let a = loc.addr;
          for (const which of regs) {
            if (toCpu) wr32(a, which === 'cr' ? fpcr : which === 'sr' ? fpsr : fpiar);
            else { const v = rd32(a); if (which === 'cr') fpcr = v & 0xfff0; else if (which === 'sr') fpsr = v; else fpiar = v; }
            a += 4;
          }
          return true;
        }
        case 6: case 7: {                                              // FMOVEM data registers
          const m = (cmd >> 11) & 3, toMem = cls === 7;
          let list = (m & 1) ? r.d[(cmd >> 4) & 7] & 0xff : cmd & 0xff;
          const pre = mode === 4;
          const order = [];
          for (let i = 0; i < 8; i++) if (list & (pre ? (1 << i) : (0x80 >> i))) order.push(i);   // FP0 first
          const bytes = 12 * order.length;
          let a;
          if (pre) { r.a[reg] = (r.a[reg] - bytes) >>> 0; a = r.a[reg] >>> 0; }
          else if (mode === 3) { a = r.a[reg] >>> 0; r.a[reg] = (a + bytes) >>> 0; }
          else { const loc = ea(mode, reg, bytes); if (!loc || loc.kind !== 'm') return false; a = loc.addr; }
          for (const i of order) {
            if (toMem) store(2, { kind: 'm', addr: a }, fp[i]);
            else fp[i] = load(2, { kind: 'm', addr: a });
            a += 12;
          }
          return true;
        }
      }
      return false;
    }

    function execute(opcode, ipc) {
      if (((opcode >> 9) & 7) !== 1) return false;                     // only coprocessor 1
      const r = R();
      pc = (ipc + 2) >>> 0;
      const type = (opcode >> 6) & 7, mode = (opcode >> 3) & 7, reg = opcode & 7;
      let ok = true;
      switch (type) {
        case 0: used = true; ok = general(opcode); break;
        case 1: {                                                      // FScc / FDBcc / FTRAPcc
          const pred = next16() & 0x3f, t = test(pred);
          if (mode === 1) {                                            // FDBcc
            const at = pc, disp = sx16(next16());
            if (!t) {
              const c = ((r.d[reg] & 0xffff) - 1) & 0xffff;
              r.d[reg] = ((r.d[reg] & 0xffff0000) | c) >>> 0;
              if (c !== 0xffff) pc = (at + disp) >>> 0;
            }
          } else if (mode === 7 && reg >= 2) {                         // FTRAPcc
            if (reg === 2) next16(); else if (reg === 3) next32();
            if (t) return false;                                       // (rare) let the core trap
          } else {
            const loc = ea(mode, reg, 1);
            if (!loc) return false;
            if (loc.kind === 'd') r.d[loc.n] = ((r.d[loc.n] & 0xffffff00) | (t ? 0xff : 0)) >>> 0;
            else wr8(loc.addr, t ? 0xff : 0);
          }
          break;
        }
        case 2: case 3: {                                              // FBcc (FNOP is FBF.W 0)
          const at = pc;
          const disp = type === 2 ? sx16(next16()) : next32() | 0;
          if (test(opcode & 0x3f)) pc = (at + disp) >>> 0;
          break;
        }
        case 4: {                                                      // FSAVE: idle frame, or null
          const size = used && !m040 ? 28 : 4;
          const loc = ea(mode, reg, size);
          if (!loc || loc.kind !== 'm') return false;
          const a = loc.addr;
          if (used && m040) wr32(a, 0x41000000);
          else if (used) { wr32(a, 0x1f180000); for (let i = 4; i < 28; i += 4) wr32(a + i, 0); }
          else wr32(a, 0);
          break;
        }
        case 5: {                                                      // FRESTORE
          if (mode === 3) {
            const a = r.a[reg] >>> 0, h = rd32(a), size = h >>> 24 ? 4 + ((h >>> 16) & 0xff) : 4;
            r.a[reg] = (a + size) >>> 0;
            restore(h);
          } else {
            const loc = ea(mode, reg, 4);
            if (!loc || loc.kind !== 'm') return false;
            restore(rd32(loc.addr));
          }
          break;
        }
        default: return false;
      }
      if (!ok) return false;
      g.setPC(pc);
      return true;
    }

    function restore(h) {
      if (h >>> 24) { used = true; return; }
      fp.fill(NaN); fpcr = 0; fpsr = 0; fpiar = 0; used = false;         // null frame: reset
    }

    return {
      execute,
      reset() { restore(0); },
      get regs() { return { fp: Array.from(fp), fpcr, fpsr, fpiar }; }
    };
  }

  return { create };
})();

if (typeof module !== 'undefined') module.exports = FPU;
