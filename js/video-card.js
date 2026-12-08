// A NuBus video card for the emulated Macintosh II: one screen size chosen when the machine
// is built (640x480 up to 1152x870, like plugging in another monitor), in 1, 2, 4 or 8 bits
// per pixel with a color table, or 16 and 32 bits per pixel direct color (thousands and
// millions of colors, through System 7's 32-Bit QuickDraw). Not a copy of any Apple card: its
// declaration ROM is built here, and its driver is a few hand-assembled 68000 instructions
// that hand every call (Open, Control, Status...) to this file through card registers, like
// Mini vMac's video.
// Standard slot space ($Fs000000, 16 MB; in 24-bit mode only its first MB, at $s00000):
//   $000000-$4FFFFF video RAM; a mode whose frame fits below $F0000 starts at 0 (reachable
//            in 24-bit mode too, for the ROM at start-up), a bigger one at $100000 (32-bit
//            only: the sResource has f32BitMode, so the Slot Manager and QuickDraw use the
//            32-bit address)
//   $xF0000 long  parameter block of the call (A0)     $xF0004 long  DCE (A1)
//   $xF0008 word  write: run the call (0 Open, 1 Prime, 2 Control, 3 Status, 4 Close,
//                 5 enable the VBL interrupt)         $xF000A word  read: its result
//   $xF0010 word  write: acknowledge the VBL interrupt
//           (x = 0 in 24-bit mode, the slot number in 32-bit mode)
//   top of the space: the declaration ROM (all four byte lanes)
// The super slot space ($s0000000) shows the video RAM as well.
'use strict';

const VIDEOCARD = (() => {
  const SIZES = { '512x342': [512, 342], '640x480': [640, 480], '800x600': [800, 600], '832x624': [832, 624], '1024x768': [1024, 768], '1152x870': [1152, 870] };
  const VRAM = 0x500000, REGS = 0xf0000, LOW = 0xf0000, HIGH_BASE = 0x100000;
  const ALL_MODES = [1, 2, 4, 8, 16, 32];                 // sResource ids 128..133
  const rowBytes = (w, d) => w * d / 8;
  const modeBase = (w, h, d) => rowBytes(w, d) * h <= LOW ? 0 : HIGH_BASE;

  /* ---------- the driver (68000 code, position independent) ---------- */
  function driver(slot) {
    // Card registers at $Fs s F0000: in 24-bit mode the top byte is ignored ($sF0000), in
    // 32-bit mode it is the same place in the slot's 16 MB.
    const R = (((0xf0 | slot) << 24) | (slot << 20) | REGS) >>> 0;
    const hi = R >>> 16, lo = R & 0xffff;
    const w = [];
    const call = k => w.push(0x23c8, hi, lo, 0x23c9, hi, lo + 4,    // move.l a0,R / a1,R+4
      0x33fc, k, hi, lo + 8,                                        // move.w #k,R+8
      0x3039, hi, lo + 10, 0x48c0);                                 // move.w R+10,d0 / ext.l d0
    const ioDone = () => w.push(0x3228, 0x0006, 0x0801, 0x0009,    // move.w ioTrap(a0),d1 / btst #9,d1
      0x6606, 0x2f38, 0x08fc, 0x4e75, 0x4e75);                      // bne.s rts / move.l JIODone,-(sp) / rts / rts
    const name = '.Display_Video_Apple_Emu';
    const head = 18 + ((1 + name.length + 1) & ~1);
    const offs = {};
    const mark = k => { offs[k] = head + w.length * 2; };

    mark('open');
    call(0);
    w.push(0x4a40, 0x662c);                                  // tst.w d0 / bne.s done
    w.push(0x7010, 0xa51e);                                  // moveq #16,d0 / _NewPtrSys
    w.push(0x4a40, 0x6624);                                  // tst.w d0 / bne.s done
    w.push(0x317c, 0x0006, 0x0004);                          // move.w #sIQType,sqType(a0)
    w.push(0x4268, 0x0006);                                  // clr.w sqPrio(a0)
    w.push(0x487a, 0x001a);                                  // pea isr(pc)
    w.push(0x215f, 0x0008);                                  // move.l (sp)+,sqAddr(a0)
    w.push(0x42a8, 0x000c);                                  // clr.l sqParm(a0)
    w.push(0x7000 | slot, 0xa075);                           // moveq #slot,d0 / _SIntInstall
    w.push(0x33fc, 5, hi, lo + 8);                           // move.w #5,R+8: VBL on
    w.push(0x7000);                                          // moveq #0,d0
    w.push(0x4e75);                                          // done: rts
    mark('isr');                                             // slot interrupt: A1 = sqParm
    w.push(0x33fc, 1, hi, lo + 16);                          // move.w #1,R+16: acknowledge
    w.push(0x7000 | slot, 0x2078, 0x0d28, 0x4e90);           // moveq #slot,d0 / movea.l JVBLTask,a0 / jsr (a0)
    w.push(0x7001, 0x4e75);                                  // moveq #1,d0 / rts
    mark('prime'); call(1); ioDone();
    mark('control'); call(2); ioDone();
    mark('status'); call(3); ioDone();
    mark('close'); call(4); w.push(0x4e75);

    const b = [];
    const p16 = v => b.push((v >> 8) & 0xff, v & 0xff);
    p16(0x4c00); p16(0); p16(0); p16(0);                     // dNeedLock, dStatEnable, dCtlEnable
    for (const k of ['open', 'prime', 'control', 'status', 'close']) p16(offs[k]);
    b.push(name.length); for (const c of name) b.push(c.charCodeAt(0));
    while (b.length < head) b.push(0);
    for (const x of w) p16(x);
    return { bytes: b, offs };
  }

  /* ---------- the declaration ROM ---------- */
  function declRom(slot, W, H, MODES) {
    const out = [], labels = {}, fix = [];
    const L = n => { labels[n] = out.length; };
    const ent = (id, target) => { fix.push({ at: out.length, target }); out.push(id, 0, 0, 0); };
    const dat = (id, v) => out.push(id, (v >> 16) & 0xff, (v >> 8) & 0xff, v & 0xff);
    const end = () => out.push(0xff, 0, 0, 0);
    const u16 = v => out.push((v >> 8) & 0xff, v & 0xff);
    const u32 = v => { u16((v >>> 16) & 0xffff); u16(v & 0xffff); };
    const str = s => { for (const c of s) out.push(c.charCodeAt(0)); out.push(0); if (out.length & 1) out.push(0); };

    L('dir'); ent(1, 'board'); ent(128, 'video'); end();
    L('board'); ent(1, 'boardType'); ent(2, 'boardName'); dat(32, 0x7a7a); end();   // sRsrcType, name, BoardId
    L('boardType'); u16(1); u16(0); u16(0); u16(0);          // catBoard
    L('boardName'); str('Mac in a Day Video');
    L('video');
    ent(1, 'vidType'); ent(2, 'vidName'); ent(4, 'drvrDir'); dat(8, 1);           // HWDevId
    ent(10, 'minorBase'); ent(11, 'minorLen');
    MODES.forEach((d, i) => ent(128 + i, 'mode' + d));
    end();
    L('vidType'); u16(3); u16(1); u16(1); u16(0x7a7a);      // catDisplay, typVideo, drSwApple, own hardware id
    L('vidName'); str('Display_Video_Apple_Emu');
    L('drvrDir'); ent(1, 'drvr'); ent(2, 'drvr'); end();     // sMacOS68000, sMacOS68020
    const drv = driver(slot).bytes;
    L('drvr'); u32(drv.length + 4); for (const x of drv) out.push(x); if (out.length & 1) out.push(0);
    L('minorBase'); u32(0);
    L('minorLen'); u32(LOW);
    for (const d of MODES) {
      const direct = d > 8;
      L('mode' + d); ent(1, 'vp' + d); dat(3, 1); dat(4, direct ? 2 : 0); end();   // params, 1 page, CLUT or direct device
      L('vp' + d);
      u32(46);                                               // sBlock length
      u32(modeBase(W, H, d)); u16(rowBytes(W, d));           // base offset, row bytes
      u16(0); u16(0); u16(H); u16(W);                        // bounds
      u16(0); u16(0); u32(0);                                // version, pack type and size
      u32(0x480000); u32(0x480000);                          // 72 dpi
      if (direct) { u16(16); u16(d); u16(3); u16(d === 16 ? 5 : 8); }   // RGBDirect, 3 components
      else { u16(0); u16(d); u16(1); u16(d); }               // chunky, 1 component
      u32(0);                                                // plane bytes
    }
    // Format block: it ends at the very top of the slot space.
    const fmt = out.length + 0;
    L('format');
    ent(0, 'dir');                                            // fhDirOffset (id byte 0)
    const lenAt = out.length; u32(0);
    const crcAt = out.length; u32(0);
    out.push(1, 1);                                           // ROM revision, Apple format
    u32(0x5a932bc7); out.push(0, 0x0f);                       // test pattern, reserved, all byte lanes
    for (const f of fix) {
      const off = labels[f.target] - f.at;
      out[f.at + 1] = (off >> 16) & 0xff; out[f.at + 2] = (off >> 8) & 0xff; out[f.at + 3] = off & 0xff;
    }
    const len = out.length;
    out[lenAt] = len >>> 24; out[lenAt + 1] = (len >> 16) & 0xff; out[lenAt + 2] = (len >> 8) & 0xff; out[lenAt + 3] = len & 0xff;
    let crc = 0;
    for (let i = 0; i < len; i++) {
      crc = ((crc << 1) | (crc >>> 31)) >>> 0;
      if (i < crcAt || i >= crcAt + 4) crc = (crc + out[i]) >>> 0;
    }
    out[crcAt] = crc >>> 24; out[crcAt + 1] = (crc >> 16) & 0xff; out[crcAt + 2] = (crc >> 8) & 0xff; out[crcAt + 3] = crc & 0xff;
    void fmt;
    return Uint8Array.from(out);
  }

  function create(hooks) {
    // hooks: slot, size ('640x480'...), depths (default all: [1, 2, 4, 8, 16, 32]; the SE/30's
    // built-in screen: [1]), r8(a), w8(a, v) (CPU memory), irq(on), mode32()
    const slot = hooks.slot, MODES = hooks.depths || ALL_MODES;
    const [W, H] = SIZES[hooks.size] || SIZES['640x480'];
    const vram = new Uint8Array(VRAM);
    // Dirty tracking for render: one flag per KB of video RAM written since the last frame,
    // or everything (mode, color table, gray page).
    const CHUNK = 10, dirty = new Uint8Array(VRAM >> CHUNK);
    let allDirty = true;
    const rom = declRom(slot, W, H, MODES);
    const romStart = 0x100000 - rom.length;
    let depth = 1, mode = 128, vblOn = false, pending = false;
    // The frame's address for the driver: 24-bit while the Mac runs in 24-bit mode and the
    // frame is reachable there, else the 32-bit one.
    const frameOff = () => modeBase(W, H, depth);
    const base = () => {
      const off = frameOff();
      return (off ? ((0xf0 | slot) << 24) + (slot << 20) + off : (slot << 20) + off) >>> 0;
    };
    let pb = 0, dce = 0, result = 0;
    const clut = new Uint32Array(256);                       // 0xAABBGGRR for the canvas
    const rgb = (r, g, b) => (0xff000000 | (b << 16) | (g << 8) | r) >>> 0;
    function defaultClut() {
      const n = 1 << depth;
      for (let i = 0; i < 256; i++) { const g = n > 1 ? 255 - Math.round(255 * Math.min(i, n - 1) / (n - 1)) : 255; clut[i] = rgb(g, g, g); }
    }
    defaultClut();

    const r16 = a => (hooks.r8(a) << 8) | hooks.r8(a + 1);
    const r32 = a => ((r16(a) << 16) | r16(a + 2)) >>> 0;
    const w16 = (a, v) => { hooks.w8(a, (v >> 8) & 0xff); hooks.w8(a + 1, v & 0xff); };
    const w32 = (a, v) => { w16(a, (v >>> 16) & 0xffff); w16(a + 2, v & 0xffff); };

    // A 50% gray dither: black and white pixels alternating (in the default color tables
    // index 0 is white and the last index black; in direct color all ones is white).
    function gray() {
      const row = rowBytes(W, depth), o0 = frameOff();
      const pat = { 1: 0xaa, 2: 0xcc, 4: 0xf0 }[depth];
      for (let y = 0; y < H; y++) {
        const o = o0 + y * row;
        if (depth === 8) for (let x = 0; x < W; x++) vram[o + x] = ((x + y) & 1) ? 0xff : 0x00;
        else if (depth > 8) {
          const bpp = depth / 8;
          for (let x = 0; x < W; x++) vram.fill(((x + y) & 1) ? 0xff : 0x00, o + x * bpp, o + x * bpp + bpp);
        } else vram.fill((y & 1) ? (~pat & 0xff) : pat, o, o + row);
      }
    }

    // 32-Bit QuickDraw is installed: its _QDExtensions trap ($AB1D) is no longer the
    // unimplemented one ($A89F) in the toolbox trap table at $E00.
    const qd32 = () => r32(0xe00 + 0x31d * 4) !== r32(0xe00 + 0x09f * 4);

    function setMode(m) {
      if (m < 128 || m >= 128 + MODES.length) return false;
      if (MODES[m - 128] > 8 && !qd32()) return false;      // see hideDirectMode
      mode = m; depth = MODES[m - 128]; allDirty = true;
      return true;
    }

    function control(code, p) {
      switch (code) {
        case 0: setMode(128); w16(p, mode); w16(p + 6, 0); w32(p + 8, base()); return 0; // Reset
        case 1: return 0;                                                                // KillIO
        case 2: if (!setMode(r16(p))) return -17; w32(p + 8, base()); return 0;        // SetMode
        case 3: {                                                                        // SetEntries
          if (depth > 8) return -17;                                                     // no table in direct color
          const tbl = r32(p), start = (r16(p + 4) << 16) >> 16, count = r16(p + 6);
          for (let i = 0; i <= count; i++) {
            const e = tbl + i * 8, idx = start === -1 ? r16(e) & 0xff : (start + i) & 0xff;
            clut[idx] = rgb(hooks.r8(e + 2), hooks.r8(e + 4), hooks.r8(e + 6));
          }
          allDirty = true;
          return 0;
        }
        case 4: return 0;                                                                // SetGamma
        case 5: gray(); allDirty = true; return 0;                                       // GrayPage
        case 6: return 0;                                                                // SetGray
        case 7: vblOn = hooks.r8(p) === 0; return 0;                                     // SetInterrupt
        case 9: return 0;                                                                // SetDefaultMode
        default: return -17;                                                             // controlErr
      }
    }

    function status(code, p) {
      switch (code) {
        case 2: w16(p, mode); w16(p + 6, 0); w32(p + 8, base()); return 0;               // GetMode
        case 3: {                                                                        // GetEntries
          if (depth > 8) return -18;
          const tbl = r32(p), start = (r16(p + 4) << 16) >> 16, count = r16(p + 6);
          for (let i = 0; i <= count; i++) {
            const e = tbl + i * 8, idx = start === -1 ? r16(e) & 0xff : (start + i) & 0xff, c = clut[idx];
            if (start !== -1) w16(e, idx);
            w16(e + 2, (c & 0xff) * 0x101); w16(e + 4, ((c >> 8) & 0xff) * 0x101); w16(e + 6, ((c >> 16) & 0xff) * 0x101);
          }
          return 0;
        }
        case 4: w16(p + 6, 1); return 0;                                                 // GetPages
        case 5: w32(p + 8, base()); return 0;                                            // GetBaseAddr
        case 6: hooks.w8(p, 0); return 0;                                                // GetGray
        case 7: hooks.w8(p, vblOn ? 0 : 1); return 0;                                    // GetInterrupt
        case 9: hooks.w8(p, 128); return 0;                                              // GetDefaultMode
        default: return -18;                                                             // statusErr
      }
    }

    // The ROM's Color QuickDraw cannot draw in direct color: with thousands or millions of
    // colors saved in the slot's PRAM (sPRAM byte 2 = the mode) it crashed at start-up (white
    // screen, test manager loop), and it ignores a refused SetMode. So at reset the saved mode
    // is swapped for 256 colors, and put back once 32-Bit QuickDraw is in: the System reads
    // it again when it sets up the screens.
    let hidden = 0;
    function hideDirectMode() {
      const m = hooks.pramMode && MODES.includes(16) && hooks.pramMode();
      if (m >= 128 + MODES.indexOf(16) && m < 128 + MODES.length) { hidden = m; hooks.pramMode(128 + MODES.indexOf(8)); }
    }
    function restoreMode() {
      if (hidden && qd32()) { hooks.pramMode(hidden); hidden = 0; }
    }

    function run(k) {
      restoreMode();
      const code = r16(pb + 0x1a), param = r32(pb + 0x1c);
      switch (k) {
        case 0: result = 0; break;                                                       // Open
        case 1: result = -17; break;                                                     // Prime
        case 2: result = control(code, param); break;
        case 3: result = status(code, param); break;
        case 4: vblOn = false; result = 0; break;                                        // Close
        case 5: vblOn = true; break;
      }
      if (hooks.trace) hooks.trace(k, code, result);
    }

    // Card offsets: 24-bit mode sees the 1 MB window at $s00000, which the address map unit
    // puts at offset 0 of the slot space; 32-Bit QuickDraw turns a 24-bit address $sxxxxx
    // into $Fs000000 + $sxxxxx, so the same window shows at offset $s00000 too and goes on
    // above it with the frames of the big modes (from window + $100000). The declaration ROM
    // also answers at the top of the 16 MB, where the Slot Manager looks in 32-bit mode.
    const win = slot << 20;
    function index(off) {
      if (off < 0x100000) return off;
      if (off >= 0xf00000) return off - 0xf00000 >= romStart ? off - 0xf00000 : -1;
      return off >= win ? off - win : -1;
    }

    function setIrq(on) { if (on !== pending) { pending = on; hooks.irq(on); } }

    return {
      slot, W, H,
      // off: offset in the standard slot space (24 bits), or in the super slot space (sup).
      read(off, sup) {
        const i = sup ? off : index(off);
        if (i < 0 || i >= VRAM) return 0;
        if (sup || i < REGS || i >= 0x100000) return vram[i];
        if (i >= romStart) return rom[i - romStart];
        if (i === REGS + 10) return (result >> 8) & 0xff;
        if (i === REGS + 11) return result & 0xff;
        return 0;
      },
      write(off, v, sup) {
        const i = sup ? off : index(off);
        if (i < 0 || i >= VRAM) return;
        if (sup || i < REGS || i >= 0x100000) { if (vram[i] !== v) { vram[i] = v; dirty[i >> CHUNK] = 1; } return; }
        off = i;
        if (off >= REGS && off < REGS + 8) {
          const sh = 24 - 8 * (off & 3);
          if (off < REGS + 4) pb = ((pb & ~(0xff << sh)) | (v << sh)) >>> 0;
          else dce = ((dce & ~(0xff << sh)) | (v << sh)) >>> 0;
        } else if (off === REGS + 9) run(v);
        else if (off === REGS + 17) setIrq(false);
      },
      // Start of a frame: the vertical blanking interrupt, when the driver has enabled it.
      vbl() { if (vblOn) setIrq(true); },
      hideDirectMode,
      reset() { vblOn = false; setIrq(false); mode = 128; depth = 1; defaultClut(); vram.fill(0); allDirty = true; hideDirectMode(); },
      // Pixels for a W x H canvas (Uint32 0xAABBGGRR), only for the rows whose video RAM
      // changed since the last call (all of them with full). Returns the runs of rows redrawn,
      // as [first, end) pairs, for the caller to copy to the screen; empty when nothing changed.
      render(px, full) {
        const row = rowBytes(W, depth), per = 8 / depth, mask = (1 << depth) - 1, o0 = frameOff();
        const rows = new Uint8Array(H);
        if (full || allDirty) rows.fill(1);
        else {
          const first = o0 >> CHUNK, last = (o0 + row * H - 1) >> CHUNK;
          for (let c = first; c <= last; c++) {
            if (!dirty[c]) continue;
            const y0 = Math.max(0, Math.floor(((c << CHUNK) - o0) / row));
            const y1 = Math.min(H - 1, Math.floor((((c + 1) << CHUNK) - 1 - o0) / row));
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
          const o = o0 + y * row;
          if (depth === 32) {                                // x R G B
            for (let x = 0, a = o; x < W; x++, a += 4) px[i++] = (0xff000000 | (vram[a + 3] << 16) | (vram[a + 2] << 8) | vram[a + 1]) >>> 0;
            continue;
          }
          if (depth === 16) {                                // x RRRRR GGGGG BBBBB
            for (let x = 0, a = o; x < W; x++, a += 2) {
              const v = (vram[a] << 8) | vram[a + 1];
              const r = (v >> 10) & 31, g = (v >> 5) & 31, b = v & 31;
              px[i++] = (0xff000000 | (((b << 3) | (b >> 2)) << 16) | (((g << 3) | (g >> 2)) << 8) | ((r << 3) | (r >> 2))) >>> 0;
            }
            continue;
          }
          if (depth === 8) { for (let x = 0; x < W; x++) px[i++] = clut[vram[o + x]]; continue; }
          for (let xb = 0; xb < row; xb++) {
            const b = vram[o + xb];
            for (let k = per - 1; k >= 0; k--) px[i++] = clut[(b >> (k * depth)) & mask];
          }
        }
        return runs;
      },
      get depth() { return depth; },
      vram, rom
    };
  }

  return { create, declRom, driver, SIZES };
})();

if (typeof module !== 'undefined') module.exports = VIDEOCARD;
