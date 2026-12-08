// CIVIC, the built-in video of the Quadra 840AV (registers as described by MAME's civic.cpp;
// the code is our own). The ROM has the driver and the declaration data; here only the
// hardware, in the I/O space at $50000000:
//   $50036000-$500366FF  registers, one bit per long word (bit 0): a register of n bits takes n
//                        consecutive longs, least significant bit first
//   $50100000-$502FFFFF  2 MB of video RAM
//   $50F2E000            pixel clock generator (ignored: the refresh rate does not matter here)
//   $50F30800            "Sebastian" DAC: +$00 color table address, +$10 color data (R, G, B in
//                        turn, then the next entry), +$20 pixel bus control (bits 2-0: 1/2/4/8/16/32 bits per pixel);
//                        all on the most significant byte of the long
// The frame starts at BaseAddr * 32 in video RAM, rows are RowWords * 32 bytes; the active
// area is (HFP - HAL) * 2 pixels by (VFP - VAL) / 2 lines. The VBL interrupt goes to the PSC
// (pseudo-VIA 2, slot bit 6).
'use strict';

const CIVIC = (() => {
  const VRAM = 0x200000;
  // [byte offset, bits] for each register, in register order.
  const LAYOUT = [
    0x000, 1, 0x004, 1, 0x008, 1, 0x00C, 1, 0x010, 1, 0x014, 1, 0x018, 1, 0x01C, 1,
    0x020, 3, 0x02C, 1, 0x040, 1, 0x044, 2, 0x04C, 1, 0x050, 1, 0x054, 1, 0x058, 1,
    0x05C, 1, 0x060, 1, 0x064, 1, 0x068, 1, 0x06C, 1, 0x080, 3, 0x08C, 8, 0x0C0, 9,
    0x100, 1, 0x104, 1, 0x108, 1, 0x10C, 1, 0x110, 1, 0x114, 1, 0x118, 1, 0x11C, 1,
    0x120, 1, 0x124, 1, 0x128, 1, 0x12C, 1, 0x140, 12, 0x180, 12, 0x1C0, 12, 0x200, 2,
    0x240, 12, 0x280, 12, 0x2C0, 8, 0x300, 12, 0x340, 12, 0x380, 12, 0x3C0, 12, 0x400, 12,
    0x440, 10, 0x480, 12, 0x4C0, 12, 0x500, 12, 0x540, 12, 0x580, 12, 0x5C0, 12, 0x600, 12,
    0x640, 12, 0x680, 12, 0x6C0, 12, 0x208, 1
  ];
  // Register numbers (positions in LAYOUT).
  const R = {
    VBLInt: 0, Enable: 1, Sense0: 16, Sense1: 17, Sense2: 18, ReadSense: 21, RowWords: 22, BaseAddr: 23,
    VBLEnb: 28, VBLClr: 32, HlfLn: 41, HAL: 45, HFP: 46, VHLine: 49, VAL: 53, VFP: 56, CurLine: 58
  };
  const NREGS = LAYOUT.length / 2;
  const regOf = new Int16Array(0x700 >> 2).fill(-1), bitOf = new Int8Array(0x700 >> 2);
  for (let r = 0; r < NREGS; r++) {
    for (let b = 0; b < LAYOUT[r * 2 + 1]; b++) { regOf[(LAYOUT[r * 2] >> 2) + b] = r; bitOf[(LAYOUT[r * 2] >> 2) + b] = b; }
  }

  // Monitors: sense code (as MAME's monitor setting: 0-7 plain, $40 | lines = extended) and
  // the largest screen the ROM programs for it.
  const ext = (bc, ac, ab) => 0x40 | (bc << 4) | (ac << 2) | ab;
  const MONITORS = {
    '640x480': { sense: 6, W: 640, H: 480 },                 // 13" Hi-Res RGB
    '512x384': { sense: 2, W: 512, H: 384 },                 // 12" RGB
    '832x624': { sense: ext(2, 3, 1), W: 832, H: 624 },      // 16" RGB
    '1024x768': { sense: ext(3, 2, 2), W: 1024, H: 768 },    // 19" RGB
    '1152x870': { sense: 0, W: 1152, H: 870 }                // 21" RGB
  };

  function create(hooks) {
    // hooks: monitor ('640x480'...), irq(on), line() = current scan line
    const mon = MONITORS[hooks.monitor] || MONITORS['640x480'];
    const W = mon.W, H = mon.H;
    const vram = new Uint8Array(VRAM);
    const CHUNK = 10, dirty = new Uint8Array(VRAM >> CHUNK);
    let allDirty = true;
    const regs = new Uint32Array(NREGS);
    let intStatus = 0, pending = false;
    let base = 0, stride = 1024, hres = 0, vres = 0;
    let palAddr = 0, palIdx = 0, dacCtrl = 0;
    const clut = new Uint32Array(256).fill(0xff000000);
    const rgbCur = [0, 0, 0];

    function setIrq() {
      const on = intStatus !== 0;
      if (on !== pending) { pending = on; hooks.irq(on); }
    }

    function readSense() {
      const m = mon.sense;
      if (!(m & 0x40)) return m;
      const id = (regs[R.Sense2] << 2) | (regs[R.Sense1] << 1) | regs[R.Sense0];
      if (id === 5) return (m >> 4) & 3;
      if (id === 3) return (((m >> 3) & 1) << 2) | ((m >> 2) & 1);
      if (id === 0) return (m & 3) << 1;
      return 7;
    }

    function recalc() {
      vres = Math.max(0, Math.min(H, (regs[R.VFP] - regs[R.VAL]) >> 1));
      hres = Math.max(0, Math.min(W, (regs[R.HFP] - regs[R.HAL]) * 2));
      stride = regs[R.RowWords] * 32;
      base = regs[R.BaseAddr] * 32;
      allDirty = true;
    }

    // One register bit: the long word at offset o (o < $700).
    function regRead(o) {
      const i = o >> 2, r = regOf[i];
      if (r < 0) return 0;
      if (r === R.VBLInt) return intStatus & 1;
      if (r === R.ReadSense) regs[r] = readSense();
      else if (r === R.CurLine) regs[r] = hooks.line ? hooks.line() : 0;
      return (regs[r] >> bitOf[i]) & 1;
    }
    function regWrite(o, v) {
      const i = o >> 2, r = regOf[i];
      if (r < 0) return;
      const b = bitOf[i];
      regs[r] = (regs[r] & ~(1 << b)) | ((v & 1) << b);
      if (r === R.Enable) { if (v & 1) recalc(); allDirty = true; }
      else if (r === R.VBLEnb) { if (!(v & 1)) { intStatus &= ~1; setIrq(); } }
      else if (r === R.VBLClr) { if (!(v & 1)) { intStatus &= ~1; setIrq(); } }
      else if (r === R.RowWords || r === R.BaseAddr) recalc();
    }

    // The DAC: registers on the most significant byte of each long.
    function dacRead(o) {
      switch (o & 0x30) {
        case 0x00: palIdx = 0; return palAddr;
        case 0x10: { const c = clut[palAddr], k = palIdx++; return k === 0 ? c & 0xff : k === 1 ? (c >> 8) & 0xff : k === 2 ? (c >> 16) & 0xff : 0; }
        case 0x20: return dacCtrl;
      }
      return 0;
    }
    function dacWrite(o, v) {
      switch (o & 0x30) {
        case 0x00: palAddr = v; palIdx = 0; break;
        case 0x10:
          if (dacCtrl & 0x40) break;
          rgbCur[palIdx] = v;
          if (++palIdx === 3) {
            // monochrome monitors take only the blue channel
            const [r, g, b] = mon.sense === 1 || mon.sense === 3 ? [rgbCur[2], rgbCur[2], rgbCur[2]] : rgbCur;
            clut[palAddr] = (0xff000000 | (b << 16) | (g << 8) | r) >>> 0;
            palIdx = 0; palAddr = (palAddr + 1) & 0xff; allDirty = true;
          }
          break;
        case 0x20: dacCtrl = v; recalc(); break;
      }
    }

    return {
      W, H,
      vramRead: o => o < VRAM ? vram[o] : 0,
      vramWrite(o, v) { if (o < VRAM && vram[o] !== v) { vram[o] = v; dirty[o >> CHUNK] = 1; } },
      // 32-bit accesses at offsets from $50036000 (registers) and $50F30800 (DAC); a write
      // carries the bytes it changes in mask.
      regRead32: o => regRead(o & 0x7fc),
      regWrite32(o, v, mask) { if (mask & 1) regWrite(o & 0x7fc, v); },
      dacRead32: o => (dacRead(o) << 24) >>> 0,
      dacWrite32(o, v, mask) { if (mask & 0xff000000) dacWrite(o, v >>> 24); },
      // Once a frame: the VBL, when enabled.
      vbl() { if (regs[R.VBLEnb] & 1) { intStatus |= 1; setIrq(); } },
      reset() {
        regs.fill(0); intStatus = 0; setIrq(); dacCtrl = 0; palIdx = 0;
        base = 0; stride = 1024; hres = vres = 0; allDirty = true;
      },
      get pending() { return pending; },
      // Pixels for a W x H canvas (0xAABBGGRR), only the rows whose video RAM changed (all of
      // them with full). Returns the redrawn runs of rows as [first, end) pairs.
      render(px, full) {
        const on = (regs[R.Enable] & 1) && hres > 0 && vres > 0;
        const mode = dacCtrl & 7;
        const rows = new Uint8Array(H);
        if (full || allDirty || !on) rows.fill(1);
        else {
          const first = base >> CHUNK, last = Math.min(dirty.length - 1, (base + stride * vres - 1) >> CHUNK);
          for (let c = first; c <= last; c++) {
            if (!dirty[c]) continue;
            const y0 = Math.max(0, Math.floor(((c << CHUNK) - base) / stride));
            const y1 = Math.min(vres - 1, Math.floor((((c + 1) << CHUNK) - 1 - base) / stride));
            rows.fill(1, y0, y1 + 1);
          }
        }
        dirty.fill(0); allDirty = false;
        const runs = [];
        for (let y = 0; y < H; y++) {
          if (!rows[y]) continue;
          if (runs.length && runs[runs.length - 1][1] === y) runs[runs.length - 1][1] = y + 1;
          else runs.push([y, y + 1]);
          let i = y * W;
          if (!on || y >= vres) { px.fill(0xff000000, i, i + W); continue; }
          const o = base + y * stride;
          if (mode === 5) {
            for (let x = 0, a = o; x < hres; x++, a += 4) px[i++] = (0xff000000 | (vram[a + 3] << 16) | (vram[a + 2] << 8) | vram[a + 1]) >>> 0;
          } else if (mode === 4) {
            for (let x = 0, a = o; x < hres; x++, a += 2) {
              const p = (vram[a] << 8) | vram[a + 1];
              const r = (p >> 10) & 31, g = (p >> 5) & 31, b = p & 31;
              px[i++] = (0xff000000 | (((b << 3) | (b >> 2)) << 16) | (((g << 3) | (g >> 2)) << 8) | ((r << 3) | (r >> 2))) >>> 0;
            }
          } else if (mode === 3) {
            for (let x = 0; x < hres; x++) px[i++] = clut[vram[o + x]];
          } else {
            // 1, 2 and 4 bits: the pixel is the top of the color table index, the rest ones
            const bpp = 1 << mode, per = 8 / bpp, mask = (1 << bpp) - 1, fill = (1 << (8 - bpp)) - 1;
            for (let xb = 0; xb < hres / per; xb++) {
              const b = vram[o + xb];
              for (let k = per - 1; k >= 0; k--) px[i++] = clut[(((b >> (k * bpp)) & mask) << (8 - bpp)) | fill];
            }
          }
          if (hres < W) px.fill(0xff000000, y * W + hres, y * W + W);
        }
        return runs;
      },
      get state() { return { regs: Array.from(regs), clut: Array.from(clut, c => (c & 0xffffff).toString(16)).join(" "), dacCtrl, hres, vres, base, stride, intStatus }; },
      get depth() { return [1, 2, 4, 8, 16, 32, 8, 8][dacCtrl & 7]; },
      vram
    };
  }

  return { create, MONITORS };
})();

if (typeof module !== 'undefined') module.exports = CIVIC;
