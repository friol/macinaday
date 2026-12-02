// DAFB, the built-in video of the Quadra 700 (registers as described by MAME's dafb.cpp; the
// code is our own). The ROM has the driver and the declaration data for it; here only the
// hardware: 2 MB of video RAM at $F9000000, registers at $F9800000 (32 bits each, 12 bits
// used):
//   $000/$004 frame base (bits 20-9 / 8-5)   $008 row bytes / 4   $00C timing control
//   $010 configuration (bit 2 interlace, bit 3 convolution)   $01C monitor sense (write: lines
//   driven, read: inverted sense)   $024 SCSI timing (Turbo SCSI, bit 9 = DRQ)   $02C test/version
//   $100+ "Swatch" timing generator: $100 mode (bit 0 = display off), $104 interrupt enables
//   (bit 0 VBL, bit 2 cursor line), $108 interrupt status, $10C/$114 clear cursor/VBL
//   interrupt (read or write), $118 cursor line, $120 scratch, $124-$148 horizontal and
//   $14C-$164 vertical timing (the active area: HAL..HFP pixels, VAL..VFP half-lines)
//   $200 color table address, $210 color data (R, G, B in turn), $220 pixel bus control of the
//   AC842 DAC (bits 4-2: depth 1/2/4/8/24 bits; bits 6-5: pixel clock divider)
//   $300+ DP8531 clock generator (ignored: the refresh rate does not matter here)
// The monitor is chosen at creation (opts.monitor): its sense code tells the ROM which
// resolutions to offer. The interrupt goes out as NuBus slot $F (VIA 2 CA1).
'use strict';

const DAFB = (() => {
  const VRAM = 0x200000;
  // Monitors: sense code (as MAME's monitor setting: 0-7 plain, $40 | lines = extended) and
  // the size of the screen the ROM programs for it.
  const MONITORS = {
    '640x480': { sense: 6, W: 640, H: 480 },                                   // 13" Hi-Res RGB
    '832x624': { sense: 0x40 | (2 << 4) | (3 << 2) | 1, W: 832, H: 624 },      // 16" RGB
    '1152x870': { sense: 0, W: 1152, H: 870 },                                  // 21" RGB
    '512x384': { sense: 2, W: 512, H: 384 }                                     // 12" RGB
  };

  function create(hooks) {
    // hooks: monitor ('640x480'...), irq(on)
    const mon = MONITORS[hooks.monitor] || MONITORS['640x480'];
    const W = mon.W, H = mon.H;
    const vram = new Uint8Array(VRAM);
    const CHUNK = 10, dirty = new Uint8Array(VRAM >> CHUNK);
    let allDirty = true;
    let base = 0, stride = 1024, timing = 0, config = 0, senseDrive = 0, test = 0, scsiCtrl = 0;
    let swMode = 1, intEnable = 0, intStatus = 0, cursorLine = 0, scratch = 0;
    const hp = new Uint16Array(10), vp = new Uint16Array(7);
    let palAddr = 0, palIdx = 0, pbctrl = 0, depthCode = 0;
    let hres = 0, vres = 0;
    const clut = new Uint32Array(256).fill(0xff000000);
    const rgbCur = [0, 0, 0];
    let pending = false;

    function setIrq() {
      const on = (intStatus & intEnable & 5) !== 0;
      if (on !== pending) { pending = on; hooks.irq(on); }
    }

    function sense() {
      const m = mon.sense;
      let res;
      if (m & 0x40) {
        res = 7;
        if (senseDrive === 4) res &= 4 | (((m >> 5) & 1) << 1) | ((m >> 4) & 1);
        if (senseDrive === 2) res &= (((m >> 3) & 1) << 2) | 2 | ((m >> 2) & 1);
        if (senseDrive === 1) res &= (((m >> 1) & 1) << 2) | ((m & 1) << 1) | 1;
      } else res = m;
      return res ^ 7;
    }

    function recalc() {
      const htotal = hp[9], vtotal = vp[6] >> 1;
      if (!htotal || !vtotal) { hres = vres = 0; return; }
      hres = hp[8] - hp[7];
      vres = (vp[5] >> 1) - (vp[4] >> 1);
      const div = 1 << ((pbctrl & 0x60) >> 5);
      if (config & 8) hres = hres / div - 23; else hres *= div;
      if (config & 4) vres <<= 1;
      if (hres === 512) { base = 0x1000; vres = 384; }          // the ROM's 512x384 base is off
      hres = Math.max(0, Math.min(hres, W)); vres = Math.max(0, Math.min(vres, H));
      allDirty = true;
    }

    // 32-bit registers, read and written through their low half (12 bits used).
    function regRead(o) {
      const r = o & 0x3fc;
      if (r < 0x100) {
        switch (r) {
          case 0x00: return (base >> 9) & 0xfff;
          case 0x04: return (base >> 5) & 0xf;
          case 0x08: return stride >> 2;
          case 0x0c: return timing;
          case 0x10: return config;
          case 0x1c: return sense();
          case 0x24: return scsiCtrl | ((hooks.scsiDrq && hooks.scsiDrq()) ? 0x200 : 0);
          case 0x2c: return (test & 0x1ff) | (1 << 9);
        }
        return 0;
      }
      if (r < 0x200) {
        const s = r - 0x100;
        if (s === 0x08) return intStatus;
        if (s === 0x0c) { intStatus &= ~4; setIrq(); return 0; }
        if (s === 0x14) { intStatus &= ~1; setIrq(); return 0; }
        if (s === 0x20) return scratch;
        if (s >= 0x24 && s <= 0x48) return hp[(s - 0x24) >> 2];
        if (s >= 0x4c && s <= 0x64) return vp[(s - 0x4c) >> 2];
        return 0;
      }
      if (r < 0x300) {
        const s = r - 0x200;
        if (s === 0x00) { palIdx = 0; return palAddr; }
        if (s === 0x10) { const c = clut[palAddr], k = palIdx++; return k === 0 ? c & 0xff : k === 1 ? (c >> 8) & 0xff : (c >> 16) & 0xff; }
        if (s === 0x20) return pbctrl;
      }
      return 0;
    }
    function regWrite(o, v) {
      const r = o & 0x3fc;
      v &= 0xfff;
      if (r < 0x100) {
        switch (r) {
          case 0x00: base = (base & 0x1e0) | (v << 9); allDirty = true; break;
          case 0x04: base = (base & ~0x1e0) | ((v & 0xf) << 5); allDirty = true; break;
          case 0x08: stride = v << 2; allDirty = true; break;
          case 0x0c: timing = v; break;
          case 0x10: config = v; break;
          case 0x1c: senseDrive = (v & 7) ^ 7; break;
          case 0x24: scsiCtrl = v; break;
          case 0x2c: test = v; break;
        }
        return;
      }
      if (r < 0x200) {
        const s = r - 0x100;
        if (s === 0x00) { swMode = v; allDirty = true; }
        else if (s === 0x04) { intEnable = v; if (!(v & 1)) intStatus &= ~1; if (!(v & 4)) intStatus &= ~4; setIrq(); }
        else if (s === 0x0c) { intStatus &= ~4; setIrq(); }
        else if (s === 0x14) { intStatus &= ~1; setIrq(); }
        else if (s === 0x18) cursorLine = v;
        else if (s === 0x20) scratch = v;
        else if (s >= 0x24 && s <= 0x48) hp[(s - 0x24) >> 2] = v;
        else if (s >= 0x4c && s <= 0x64) vp[(s - 0x4c) >> 2] = v;
        return;
      }
      if (r < 0x300) {
        const s = r - 0x200;
        v &= 0xff;
        if (s === 0x00) { palAddr = v; palIdx = 0; }
        else if (s === 0x10) {
          rgbCur[palIdx++] = v;
          if (palIdx === 3) {
            const [R, G, B] = mon.sense === 1 || mon.sense === 3 ? [rgbCur[2], rgbCur[2], rgbCur[2]] : rgbCur;
            clut[palAddr] = (0xff000000 | (B << 16) | (G << 8) | R) >>> 0;
            palIdx = 0; palAddr = (palAddr + 1) & 0xff; allDirty = true;
          }
        } else if (s === 0x20) {
          pbctrl = v;
          const d = v & 0x1c;
          depthCode = d === 0x00 ? 0 : d === 0x08 ? 1 : d === 0x10 ? 2 : d === 0x18 ? 3 : d === 0x1c ? 4 : depthCode;
          recalc();
        }
      }
    }

    return {
      W, H,
      // Video RAM ($F9000000-$F91FFFFF) and registers ($F9800000-$F98003FF), byte offsets.
      vramRead: o => o < VRAM ? vram[o] : 0,
      vramWrite(o, v) { if (o < VRAM && vram[o] !== v) { vram[o] = v; dirty[o >> CHUNK] = 1; } },
      // Registers: the high half of a long reads 0 and writes nothing; side effects come with
      // the low half (offset 2-3), which is where 32-bit accesses end.
      read8(o) { if ((o & 3) < 2) return 0; const v = regRead(o); return (o & 1) ? v & 0xff : (v >> 8) & 0xff; },
      read16(o) { return (o & 2) ? regRead(o) & 0xffff : 0; },
      write8(o, v) { if ((o & 3) === 3) regWrite(o, v); },
      write16(o, v) { if (o & 2) regWrite(o, v); },
      // Once a frame: the VBL and the cursor line (the driver waits for that one before it
      // changes the color table) when enabled.
      vbl() { intStatus |= intEnable & 5; setIrq(); },
      reset() {
        base = 0; stride = 1024; swMode = 1; intEnable = 0; intStatus = 0; config = 0; pbctrl = 0; depthCode = 0;
        hp.fill(0); vp.fill(0); hres = vres = 0; setIrq(); allDirty = true;
      },
      get pending() { return pending; },
      // Pixels for a W x H canvas (0xAABBGGRR), only the rows whose video RAM changed (all of
      // them with full). Returns the redrawn runs of rows as [first, end) pairs.
      render(px, full) {
        const on = !(swMode & 1) && hres > 0 && vres > 0;
        const bpp = [1, 2, 4, 8, 32][depthCode];
        const row = (config & 8) ? 1024 : stride;
        const rows = new Uint8Array(H);
        if (full || allDirty || !on) rows.fill(1);
        else {
          const first = base >> CHUNK, last = Math.min(dirty.length - 1, (base + row * vres - 1) >> CHUNK);
          for (let c = first; c <= last; c++) {
            if (!dirty[c]) continue;
            const y0 = Math.max(0, Math.floor(((c << CHUNK) - base) / row));
            const y1 = Math.min(vres - 1, Math.floor((((c + 1) << CHUNK) - 1 - base) / row));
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
          const o = base + y * row;
          if (bpp === 32) {
            for (let x = 0, a = o; x < hres; x++, a += 4) px[i++] = (0xff000000 | (vram[a + 3] << 16) | (vram[a + 2] << 8) | vram[a + 1]) >>> 0;
          } else if (bpp === 8) {
            for (let x = 0; x < hres; x++) px[i++] = clut[vram[o + x]];
          } else {
            const per = 8 / bpp, mask = (1 << bpp) - 1;
            for (let xb = 0; xb < hres / per; xb++) {
              const b = vram[o + xb];
              for (let k = per - 1; k >= 0; k--) px[i++] = clut[(b >> (k * bpp)) & mask];
            }
          }
          if (hres < W) px.fill(0xff000000, y * W + hres, y * W + W);
        }
        return runs;
      },
      get depth() { return [1, 2, 4, 8, 32][depthCode]; },
      vram
    };
  }

  return { create, MONITORS };
})();

if (typeof module !== 'undefined') module.exports = DAFB;
