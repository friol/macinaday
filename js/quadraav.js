// Macintosh Quadra 840AV: 68040 at 40 MHz, 2 MB ROM (checksum 5BF10FD1, shared with the
// Centris/Quadra 660AV), "YMCA" memory controller, "PSC" peripheral controller (VIA 1, a
// pseudo-VIA 2, interrupt registers, DMA, sound), Cuda for ADB/clock/PRAM, CIVIC built-in
// video, NCR 53C94 SCSI with PSC DMA, Z85C30 SCC. Hardware as described by MAME's
// macquadraav.cpp, psc.cpp, ymca.cpp and civic.cpp (BSD-3); the code is our own. Not
// emulated: the DSP3210, MACE Ethernet, the NewAge floppy controller, NuBus slots, video in.
// Memory map:
//   $00000000 RAM (the ROM shows at 0 until code reads it at $40000000)
//   $40000000 ROM (2 MB, repeated up to $4FFFFFFF)
//   $50036000 CIVIC registers         $50100000 video RAM (2 MB)
//   $50F00000 VIA 1                   $50F02000 pseudo-VIA 2
//   $50F04000 SCC                     $50F08000 Ethernet address PROM
//   $50F18000 SCSI (registers every 16 bytes)   $50F1C000 MACE Ethernet (absent: reads 0)
//   $50F2A101 floppy controller       $50F2E000 pixel clock (ignored)
//   $50F30400 YMCA registers (CPU ID)  $50F30800 Sebastian DAC
//   $50F31000 PSC registers: interrupts ($130-$167), sound ($200-$21F), DMA ($C00, $2000)
//   $5FFF0000 PSC ID ($A55A2830)
// Interrupts: VIA 1 = 1, pseudo-VIA 2 (video VBL as slot bit 6, SCSI, sound frame) = 2,
// Ethernet = 3, DMA/SCC = 4, DSP = 5, 60.15 Hz tick = 6 (when enabled), Cuda NMI = 7.
'use strict';

const QUADRAAV = (() => {
  const CLOCK = 15667200;              // time base for the devices (C15M); the VIA runs at /20
  const LINE = 704;                    // one sound sample: 22.25 kHz
  const FRAME = LINE * 370;            // 60.15 Hz
  const SAMPLES = 370;
  const CPU_ID = 0xf;                  // YMCA CPU ID: Quadra 840AV ($B: Centris/Quadra 660AV)

  // PSC DMA channels and bits (MAME's psc.cpp).
  const DMA_SCSI = 0, NCHAN = 7;
  const CMD_IE = 0x1000, CMD_ENABLED = 0x0800, CMD_TERMCNT = 0x0400, CMD_DIR = 0x0200, CMD_IF = 0x0100;
  const CTRL_FROZEN = 0x4000, CTRL_CIE = 0x1000, CTRL_SWRESET = 0x0800, CTRL_PAUSE = 0x0400, CTRL_CIRQ = 0x0100;
  const SNDCOM_FRMIE = 0x40, SNDCOM_OUTEN = 0x100;
  const SINGER_MUTE = 0x400000;
  const ATTEN = [65536, 55142, 46396, 39037, 32846, 27636, 23253, 19565, 16462, 13851, 11654, 9806, 8250, 6942, 5841, 4915];

  function create(opts) {
    opts = opts || {};
    const hooks = opts.hooks || {};
    const ramSize = opts.ramSize || 8 * 1024 * 1024;
    // The CPU: the WebAssembly core (js/cpu-wasm.js) when there is one, else SAE (opts.core =
    // 'sae' forces it). RAM and ROM come from the CPU when it reaches them directly.
    const cpu = opts.core !== 'sae' && typeof CPUWASM !== 'undefined' && CPUWASM.available() ? CPUWASM : CPUGLUE;
    if (cpu.newMachine) cpu.newMachine();
    const alloc = n => cpu.alloc ? cpu.alloc(n) : new Uint8Array(n);
    const ram = alloc(ramSize);
    const rom = alloc(0x200000), romMask = 0x1fffff;

    let clk = 0, frac = 0;
    let sliceEnd = 0, nextEvt = 0, tickAt = 0, secAt = 0, sndAt = 0, frameAt = 0, resetAt = 0;
    let overlay = true;
    let via1Irq = false, sccIrq = false, nmi = false;
    let mouseX = 320, mouseY = 240, mouseMoved = false;
    let halted = 0, frames = 0;

    /* ---- PSC state ---- */
    let slotIrqs = 0xff, ifr2 = 0, ier2 = 0, via2Irq = false, scsiIrq = false;
    let l3if = 0, l3ier = 0, l4if = 0, l4ier = 0, l5if = 0, l5ier = 0, l6if = 0, l6ier = 0;
    const dmaCtrl = new Uint16Array(NCHAN), dmaAddr = new Uint32Array(NCHAN * 2), dmaCnt = new Uint32Array(NCHAN * 2), dmaCmd = new Uint16Array(NCHAN * 2);
    let dmaIrqStat = 0;
    let sndCom = 0, singerCtl = SINGER_MUTE, sndInBase = 0, sndOutBase = 0, sndSize = 240, dspOverrun = 0;

    /* ---- devices ---- */
    const rtc = RTC.create({ changed: p => hooks.pram && hooks.pram(p) });
    if (opts.pram) rtc.load(opts.pram);
    const via1 = VIA.create({
      now: () => clk, div: 20,
      portA() { },
      portB(v) { cuda.portB(v); },
      inA: () => 0x80,
      inB: () => cuda.treqBit() | 0x80,
      irq(on) { via1Irq = on; cpu.irqChanged(); },
      srOut() { }, srRead() { }
    });
    const cuda = CUDA.create({
      via: via1, now: () => clk, clock: CLOCK, rtc,
      powerOff() { halted = -1; hooks.powerOff && hooks.powerOff(); cpu.stop(); },
      restart() { pendingReset = true; cpu.stop(); },
      trace: hooks.cudaTrace
    });
    let pendingReset = false;
    const scsi = ESP.create({
      irq(on) { scsiIrq = on; ifr2 = on ? ifr2 | 8 : ifr2 & ~8; via2Update(); },
      now: () => clk, delay: 20000, schedule: () => schedule(),
      activity: (id, kind) => hooks.scsiActivity && hooks.scsiActivity(id, kind), trace: hooks.scsiTrace
    });
    const scc = SCC.create({
      now: () => clk, cpuClock: CLOCK,
      irq(on) { sccIrq = on; cpu.irqChanged(); },
      tx: (ch, b, at) => hooks.serial && hooks.serial(ch, b, at),
      schedule: () => schedule()
    });
    const video = CIVIC.create({
      monitor: opts.screen,
      irq(on) { slotIrqs = on ? slotIrqs & ~0x40 : slotIrqs | 0x40; via2Update(); },
      line: () => Math.floor(((clk - (tickAt - FRAME)) / FRAME) * 525) % 525
    });

    // Ethernet address PROM: Apple's 00:05:02 and three more bytes, then a check byte (the
    // inverted XOR of the six), each bit-reversed, 16 bytes apart.
    const enet = [0x00, 0x05, 0x02, 0x12, 0x34, 0x56, 0x00, 0xff];
    for (let i = 0; i < 6; i++) enet[7] ^= enet[i];
    const rev = b => { let r = 0; for (let i = 0; i < 8; i++) r |= ((b >> i) & 1) << (7 - i); return r; };

    /* ---- PSC interrupts ---- */
    function via2Update() {
      if ((slotIrqs & 0x7f) !== 0x7f) ifr2 |= 2; else ifr2 &= ~2;
      const on = (ifr2 & ier2 & 0x7f) !== 0;
      if (on !== via2Irq) { via2Irq = on; cpu.irqChanged(); }
    }
    function levels() {
      l3if = (l3if & l3ier & 0x01) ? l3if | 0x80 : l3if & ~0x80;
      l4if = (l4if & l4ier & 0x0f) ? l4if | 0x80 : l4if & ~0x80;
      l5if = (l5if & l5ier & 0x03) ? l5if | 0x80 : l5if & ~0x80;
      l6if = (l6if & l6ier & 0x07) ? l6if | 0x80 : l6if & ~0x80;
      cpu.irqChanged();
    }
    function dmaIrqs() {
      dmaIrqStat = 0;
      for (let c = 0; c < NCHAN; c++) {
        dmaCtrl[c] &= ~CTRL_CIRQ;
        for (let s = 0; s < 2; s++) {
          if ((dmaCmd[c * 2 + s] & (CMD_IE | CMD_IF)) === (CMD_IE | CMD_IF)) {
            dmaCtrl[c] |= CTRL_CIRQ;
            if (dmaCtrl[c] & CTRL_CIE) dmaIrqStat |= 0x80000000 >>> c;
          }
        }
      }
      dmaIrqStat >>>= 0;
      l4if = dmaIrqStat ? l4if | 0x08 : l4if & ~0x08;
      levels();
    }

    // SCSI DMA: while the 53C94 asks and the active set is enabled, move words (a byte at
    // the end) between memory and the chip.
    function scsiDma() {
      const s = DMA_SCSI * 2 + (dmaCtrl[DMA_SCSI] & 1);
      let moved = false;
      while ((dmaCmd[s] & CMD_ENABLED) && dmaCnt[s] && scsi.drq()) {
        const n = dmaCnt[s] === 1 ? 1 : 2, a = dmaAddr[s];
        if (dmaCmd[s] & CMD_DIR) {                    // from the disk to memory
          bus.w8(a, scsi.dmaRead());
          if (n === 2) bus.w8(a + 1, scsi.dmaRead());
        } else {
          scsi.dmaWrite(bus.r8(a));
          if (n === 2) scsi.dmaWrite(bus.r8(a + 1));
        }
        dmaCnt[s] -= n; dmaAddr[s] = (a + n) >>> 0; moved = true;
        if (!dmaCnt[s]) { dmaCmd[s] = (dmaCmd[s] & ~CMD_ENABLED) | CMD_IF; dmaIrqs(); }
      }
      return moved;
    }

    /* ---- PSC sound: 16-bit stereo double buffer in memory ---- */
    // Played at the hardware position (sndPos, in the 2 x size ring at sndOutBase), as the
    // ROM expects: the startup chime plays straight from the ROM and moves the base by a whole
    // ring each time the position wraps to 0; read a frame behind, the two halves came out
    // swapped, with a tear at every joint. Each output sample (22254 Hz) is the mean of the
    // samples played since the previous one (24, 32 or 48 kHz), not just one of them.
    const sndRate = () => 16384000 * 3 / [2048, 1536, 1024, 1024][(sndCom >> 9) & 3];
    const sndSz = () => Math.max(sndSize, 4);
    const sndPos = () => Math.floor(clk * sndRate() / CLOCK);
    function armFrame() {
      const r = sndRate(), size = sndSz(), f = Math.floor(sndPos() / size);
      frameAt = Math.ceil((f + 1) * size * CLOCK / r);
      if (frameAt <= clk) frameAt = clk + 1;
    }
    let sndLast = -1;
    function sndSample() {
      const pos = sndPos(), from = pos - sndLast > 0 && pos - sndLast <= 8 ? sndLast + 1 : pos;
      sndLast = pos;
      if (!(sndCom & SNDCOM_OUTEN) || (singerCtl & SINGER_MUTE)) return 0;
      const ring = 2 * sndSz(), gl = ATTEN[(singerCtl >> 8) & 15], gr = ATTEN[(singerCtl >> 4) & 15];
      let sum = 0;
      for (let p = from; p <= pos; p++) {
        const a = (sndOutBase + (p % ring) * 4) >>> 0;
        sum += ((bus.r16(a) << 16) >> 16) * gl + ((bus.r16(a + 2) << 16) >> 16) * gr;
      }
      return sum / (pos - from + 1) / (65536 * 65536);
    }

    /* ---- PSC registers ($50F31000-$50F32FFF), 32 bits ---- */
    function pscRead(o) {
      if (o >= 0xc00 && o < 0xc70) return 0;                  // (16-bit, see dmaCtrlRead)
      if (o >= 0x1000 && o < 0x10e0) {
        const i = o - 0x1000, c = i >> 5, s = c * 2 + ((i >> 4) & 1);
        switch ((i >> 2) & 3) {
          case 0: return dmaAddr[s];
          case 1: return dmaCnt[s];
          case 2: return ((dmaCmd[s] | (dmaCnt[s] ? 0 : CMD_TERMCNT) | (c === 3 ? 0x8000 : 0)) << 16) >>> 0;
        }
        return 0;
      }
      switch (o) {
        case 0x130: return (l3if << 24) >>> 0;
        case 0x134: return (l3ier << 24) >>> 0;
        case 0x140: return (l4if << 24) >>> 0;
        case 0x144: return (l4ier << 24) >>> 0;
        case 0x150: return (l5if << 24) >>> 0;
        case 0x154: return (l5ier << 24) >>> 0;
        case 0x160: return (l6if << 24) >>> 0;
        case 0x164: return (l6ier << 24) >>> 0;
        case 0x200: return (sndCom << 16) >>> 0;
        case 0x204: return singerCtl >>> 0;
        case 0x20c: {
          const r = sndRate(), size = sndSz(), t = clk * r * 64 / CLOCK, p = Math.floor(t / 64) % (2 * size);
          return (((p & 0xfff) << 6) | (Math.floor(t) & 63)) >>> 0;
        }
        case 0x210: return sndInBase;
        case 0x214: return sndOutBase;
        case 0x218: return (sndSize << 16) >>> 0;
        case 0x21c: return (dspOverrun << 24) >>> 0;
        case 0x804: return dmaIrqStat;
      }
      return 0;
    }
    const setClr = (reg, d, bits) => (d & 0x80) ? reg | (d & bits) : reg & ~(d & bits);
    function pscWrite(o, v, mask) {
      if (o >= 0x1000 && o < 0x10e0) {
        const i = o - 0x1000, c = i >> 5, s = c * 2 + ((i >> 4) & 1);
        switch ((i >> 2) & 3) {
          case 0: dmaAddr[s] = ((dmaAddr[s] & ~mask) | (v & mask)) >>> 0; break;
          case 1: dmaCnt[s] = ((dmaCnt[s] & ~mask) | (v & mask)) >>> 0; break;
          case 2:
            if (mask & 0xffff0000) {
              const b = v >>> 16, w = b & (CMD_IE | CMD_DIR | CMD_ENABLED | CMD_IF);
              dmaCmd[s] = (b & 0x8000) ? dmaCmd[s] | w : dmaCmd[s] & ~w;
            }
            break;
        }
        dmaIrqs();
        if (c === DMA_SCSI) scsiDma();
        return;
      }
      if (o >= 0x130 && o <= 0x167) {
        if (!(mask & 0xff000000)) return;
        const d = v >>> 24;
        switch (o & ~3) {
          case 0x134: l3ier = setClr(l3ier, d, 1); break;
          case 0x140: l4if &= ~(d & 1); break;
          case 0x144: l4ier = setClr(l4ier, d, 0xf); break;
          case 0x150: l5if &= ~(d & 1); break;
          case 0x154: l5ier = setClr(l5ier, d, 3); break;
          case 0x160: l6if &= ~(d & 1); break;
          case 0x164: l6ier = setClr(l6ier, d, 7); break;
        }
        levels();
        return;
      }
      switch (o & ~3) {
        case 0x200: if (mask & 0xffff0000) { sndCom = v >>> 16; armFrame(); schedule(); } break;
        case 0x204: singerCtl = ((singerCtl & ~mask) | (v & mask)) >>> 0; break;
        case 0x210: sndInBase = (((sndInBase & ~mask) | (v & mask)) & ~0xf) >>> 0; break;
        case 0x214: sndOutBase = (((sndOutBase & ~mask) | (v & mask)) & ~0xf) >>> 0; break;
        case 0x218: if (mask & 0xffff0000) { sndSize = (v >>> 16) & 0x7fc; armFrame(); schedule(); } break;
        case 0x21c:
          if (mask & 0xff000000) {
            const d = v >>> 24;
            dspOverrun = setClr(dspOverrun, d, 7);
            l5if = (dspOverrun & 4) ? l5if | 2 : l5if & ~2;
            levels();
          }
          break;
      }
    }
    // DMA channel control ($50F31C00 + channel * 16), 16 bits.
    function dmaCtrlWrite(c, d) {
      if (c >= NCHAN) return;
      if (d & 0x8000) {
        dmaCtrl[c] |= d & (CTRL_CIE | CTRL_PAUSE);
        if (d & CTRL_SWRESET) {
          dmaCtrl[c] = (dmaCtrl[c] & CTRL_CIE) | CTRL_FROZEN | CTRL_PAUSE;
          for (let s = 0; s < 2; s++) dmaCmd[c * 2 + s] &= ~CMD_ENABLED;
        }
        if (d & CTRL_PAUSE) dmaCtrl[c] |= CTRL_FROZEN;
      } else {
        dmaCtrl[c] &= ~(d & (CTRL_CIE | CTRL_PAUSE | 0x2000));
        if (d & CTRL_PAUSE) dmaCtrl[c] &= ~CTRL_FROZEN;
      }
      dmaIrqs();
      if (c === DMA_SCSI) scsiDma();
    }

    // Pseudo-VIA 2: only the interrupt registers and port A (slot interrupts) are real.
    function via2Read(r) {
      switch (r) {
        case 0: return 0xff;
        case 11: return 0xc0;
        case 12: return 0x26;
        case 13: return ifr2 | (scsi.drq() ? 1 : 0);
        case 14: return ier2;
        case 15: return slotIrqs & 0x7f;
      }
      return 0xff;
    }
    function via2Write(r, v) {
      if (r === 13) { if (v & 0x40) ifr2 &= ~0x40; }
      else if (r === 14) ier2 = setClr(ier2, v, 0x7f);
      via2Update();
    }

    /* ---- address decoding ---- */
    // Registers that the hardware answers as 32-bit long words.
    function long32(o) {
      if (o >= 0x36000 && o < 0x36700) return video.regRead32(o - 0x36000);
      if (o >= 0xf2a090 && o < 0xf2a094) return 0x40000000;
      if (o >= 0xf30400 && o < 0xf30800) {
        const r = o & 0x3fc;
        return r >= 0x38 && r <= 0x44 ? (((CPU_ID >> ((r - 0x38) >> 2)) & 1) << 31) >>> 0 : 0;
      }
      if (o >= 0xf30800 && o < 0xf30840) return video.dacRead32(o - 0xf30800);
      if (o >= 0xf31000 && o < 0xf33000) return pscRead((o - 0xf31000) & ~3);
      if (o >= 0xfff0000) return 0xa55a2830;
      return -1;
    }
    function longW32(o, v, mask) {
      if (o >= 0x36000 && o < 0x36700) { video.regWrite32(o - 0x36000, v, mask); return true; }
      if (o >= 0xf30400 && o < 0xf30800) return true;
      if (o >= 0xf30800 && o < 0xf30840) { video.dacWrite32(o - 0xf30800, v, mask); return true; }
      if (o >= 0xf31000 && o < 0xf33000) { pscWrite((o - 0xf31000) & ~3, v, mask); schedule(); return true; }
      return o >= 0xfff0000;
    }
    const isLong = o => (o >= 0x36000 && o < 0x36700) || (o >= 0xf2a090 && o < 0xf2a094) || (o >= 0xf30400 && o < 0xf30840) ||
      (o >= 0xf31000 && o < 0xf33000 && !(o >= 0xf31c00 && o < 0xf31c70)) || o >= 0xfff0000;

    // Byte and word devices.
    function io8(o) {
      if (o >= 0x100000 && o < 0x300000) return video.vramRead(o - 0x100000);
      if (o >= 0xf00000 && o < 0xf02000) return via1.read((o >> 9) & 15);
      if (o >= 0xf02000 && o < 0xf04000) return (o & 1) ? 0 : via2Read((o >> 9) & 15);
      if (o >= 0xf04000 && o < 0xf06000) return scc.read(o);
      if (o >= 0xf08000 && o < 0xf08080) return rev(enet[(o >> 4) & 7]);
      if (o >= 0xf18000 && o < 0xf18100) return scsi.read((o >> 4) & 15);
      if (o === 0xf2a101) return 0x80;                         // floppy controller: ready, idle
      if (o >= 0xf31c00 && o < 0xf31c70) { const v = dmaCtrl[(o - 0xf31c00) >> 4] | 0x8000; return (o & 1) ? v & 0xff : v >> 8; }
      if (isLong(o)) { const v = long32(o & ~3); return (v >>> ((3 - (o & 3)) * 8)) & 0xff; }
      return 0;
    }
    function io16(o) {
      if (o >= 0x100000 && o < 0x300000) { const a = o - 0x100000; return (video.vramRead(a) << 8) | video.vramRead(a + 1); }
      if (o >= 0xf00000 && o < 0xf02000) { const v = via1.read((o >> 9) & 15); return (v << 8) | v; }
      if (o >= 0xf02000 && o < 0xf04000) return via2Read((o >> 9) & 15) << 8;
      if (o >= 0xf04000 && o < 0xf06000) { const v = scc.read(o); return (v << 8) | v; }
      if (o >= 0xf31c00 && o < 0xf31c70) return dmaCtrl[(o - 0xf31c00) >> 4] | 0x8000;
      if (isLong(o)) { const v = long32(o & ~3); return (o & 2) ? v & 0xffff : v >>> 16; }
      return (io8(o) << 8) | io8(o + 1);
    }
    function ioW8(o, v) {
      if (o >= 0x100000 && o < 0x300000) { video.vramWrite(o - 0x100000, v); return; }
      if (o >= 0xf00000 && o < 0xf02000) { via1.write((o >> 9) & 15, v); schedule(); return; }
      if (o >= 0xf02000 && o < 0xf04000) { via2Write((o >> 9) & 15, v); return; }
      if (o >= 0xf04000 && o < 0xf06000) { scc.write(o, v); return; }
      if (o >= 0xf18000 && o < 0xf18100) { scsi.write((o >> 4) & 15, v); scsiDma(); schedule(); return; }
      if (o >= 0xf31c00 && o < 0xf31c70) { dmaCtrlWrite((o - 0xf31c00) >> 4, (o & 1) ? v : v << 8); return; }
      if (isLong(o)) { const sh = (3 - (o & 3)) * 8; longW32(o & ~3, (v << sh) >>> 0, (0xff << sh) >>> 0); }
    }
    function ioW16(o, v) {
      if (o >= 0x100000 && o < 0x300000) { const a = o - 0x100000; video.vramWrite(a, v >> 8); video.vramWrite(a + 1, v & 0xff); return; }
      if (o >= 0xf31c00 && o < 0xf31c70) { dmaCtrlWrite((o - 0xf31c00) >> 4, v); return; }
      if (isLong(o)) { const sh = (o & 2) ? 0 : 16; longW32(o & ~3, (v << sh) >>> 0, (0xffff << sh) >>> 0); return; }
      ioW8(o, v >> 8);
    }

    // The WebAssembly core reaches RAM and ROM itself through its page map. While the overlay
    // is on, the ROM's own space goes through the bus, whose first read there turns it off.
    function fastRam() {
      cpu.setRam(overlay ? null : ram, ramSize);
      if (!cpu.map) return;
      cpu.map(0, 0x40000000, overlay ? rom : null, null);
      if (!overlay) cpu.map(0, ramSize, ram, ram);
      cpu.map(0x40000000, 0x50000000, overlay ? null : rom, null);
    }
    function romOn() { if (overlay) { overlay = false; fastRam(); } }

    const bus = {
      r8(p) {
        if (p < 0x40000000) { if (overlay) return rom[p & romMask]; return p < ramSize ? ram[p] : 0; }
        if (p < 0x50000000) { romOn(); return rom[p & romMask]; }
        if (p < 0x60000000) return io8(p - 0x50000000);
        return 0;
      },
      r16(p) {
        if (p < 0x40000000) {
          if (overlay) { const o = p & romMask; return (rom[o] << 8) | rom[o + 1]; }
          return p + 1 < ramSize ? (ram[p] << 8) | ram[p + 1] : 0;
        }
        if (p < 0x50000000) { romOn(); const o = p & romMask; return (rom[o] << 8) | rom[o + 1]; }
        if (p < 0x60000000) return io16(p - 0x50000000);
        return 0;
      },
      r32(p) {
        if (p >= 0x50000000 && p < 0x60000000 && !(p & 3) && isLong(p - 0x50000000)) return long32(p - 0x50000000) >>> 0;
        return ((bus.r16(p) << 16) | bus.r16((p + 2) >>> 0)) >>> 0;
      },
      w8(p, v) {
        if (p < 0x40000000) { if (!overlay && p < ramSize) ram[p] = v; return; }
        if (p >= 0x50000000 && p < 0x60000000) ioW8(p - 0x50000000, v);
      },
      w16(p, v) {
        if (p < 0x40000000) { if (!overlay && p + 1 < ramSize) { ram[p] = v >> 8; ram[p + 1] = v & 0xff; } return; }
        if (p >= 0x50000000 && p < 0x60000000) ioW16(p - 0x50000000, v);
      },
      w32(p, v) {
        if (p >= 0x50000000 && p < 0x60000000 && !(p & 3) && isLong(p - 0x50000000)) { longW32(p - 0x50000000, v >>> 0, 0xffffffff); return; }
        bus.w16(p, (v >>> 16) & 0xffff); bus.w16((p + 2) >>> 0, v & 0xffff);
      },
      // The core counts 68000 clocks; a 68040 at 40 MHz does the same work in far fewer
      // (time base 15.67 MHz: about 5/32).
      cycles(c) { frac += c * 5; clk += frac >> 5; frac &= 31; if (clk >= nextEvt) events(); },
      untilEvent: () => Math.ceil(((nextEvt - clk) * 32 - frac) / 5),
      idle() { clk = Math.max(clk + 4, Math.min(nextEvt, sliceEnd)); if (clk >= nextEvt) events(); },
      intLevel() {
        if (nmi) return 7;
        if (l6if & 0x80) return 6;
        if (l5if & 0x80) return 5;
        if ((l4if & 0x80) || sccIrq) return 4;
        if (l3if & 0x80) return 3;
        return via2Irq ? 2 : via1Irq ? 1 : 0;
      },
      resetInstruction() { via1.reset(clk); scc.reset(); scsi.reset(); },
      halted(id) { halted = id; hooks.halted && hooks.halted(id); }
    };

    /* ---- scheduler ---- */
    function schedule() {
      nextEvt = Math.min(tickAt, secAt, sliceEnd, sndAt, frameAt, scsi.nextEvent(), via1.nextEvent(), cuda.nextEvent(), scc.nextEvent());
    }
    let sndOut = new Float32Array(SAMPLES), sndN = 0;
    function events() {
      via1.advance(clk);
      scc.advance(clk);
      while (clk >= sndAt) { if (sndN < SAMPLES) sndOut[sndN++] = sndSample(); sndAt += LINE; }
      if (clk >= frameAt) {
        if (sndCom & SNDCOM_FRMIE) { ifr2 |= 0x40; via2Update(); }
        armFrame();
      }
      if (clk >= tickAt) { tickAt += FRAME; tick(); }
      if (clk >= secAt) { secAt += CLOCK; rtc.follow(ram); cuda.second(); }
      scsi.advance(clk);
      cuda.run(clk);
      if (clk >= sliceEnd) cpu.stop();
      schedule();
    }

    function tick() {
      frames++;
      if (mouseMoved && clk - resetAt > 2 * CLOCK && ram[0x8cf] === 0xff) {
        const put16 = (o, v) => { ram[o] = (v >> 8) & 0xff; ram[o + 1] = v & 0xff; };
        put16(0x828, mouseY); put16(0x82a, mouseX);
        put16(0x82c, mouseY); put16(0x82e, mouseX);
        ram[0x8ce] = ram[0x8cf];
        mouseMoved = false;
      }
      via1.flag(via1.IFR_CA1);
      l6if |= 1; levels();
      video.vbl();
      if (hooks.sound) hooks.sound(sndOut);
      sndOut = new Float32Array(SAMPLES); sndN = 0;
    }

    /* ---- public ---- */
    function reset() {
      clk = Math.ceil(clk / FRAME) * FRAME;
      resetAt = clk;
      tickAt = clk + FRAME; secAt = clk + CLOCK; sndAt = clk + LINE;
      halted = 0; pendingReset = false;
      slotIrqs = 0xff; ifr2 = ier2 = 0; via2Irq = false; scsiIrq = false;
      l3if = l3ier = l4if = l4ier = l5if = l5ier = l6if = l6ier = 0;
      dmaCtrl.fill(0); dmaAddr.fill(0); dmaCnt.fill(0); dmaCmd.fill(0); dmaIrqStat = 0;
      sndCom = 0; singerCtl = SINGER_MUTE; sndSize = 240; dspOverrun = 0;
      armFrame();
      via1.reset(clk); scc.reset(); scsi.reset(); cuda.reset(); video.reset();
      overlay = true; fastRam();
      if (cpu.fpu) cpu.fpu.reset();
      cpu.reset();
      schedule();
    }

    function run(cycles) {
      if (halted) return;
      sliceEnd = clk + cycles;
      schedule();
      cpu.run();
      if (pendingReset) reset();
    }

    cpu.init(bus, 68040);
    if (typeof FPU !== 'undefined') cpu.fpu = FPU.create({ m040: true, cpu });

    return {
      model: 'Q840AV', CLOCK, FRAME, W: video.W, H: video.H,
      loadRom(bytes) { rom.fill(0); rom.set(bytes.subarray(0, 0x200000)); },
      reset, run,
      runFrame() { run(FRAME); },
      render(px, full) { return video.render(px, full); },
      mouse(x, y, down) {
        x = Math.max(0, Math.min(video.W - 1, Math.round(x))); y = Math.max(0, Math.min(video.H - 1, Math.round(y)));
        if (x !== mouseX || y !== mouseY) { mouseX = x; mouseY = y; mouseMoved = true; }
        if (down !== undefined) cuda.button(down);
      },
      key(code, down) { cuda.key(code, down); },
      keyMap: ADB.MAP,
      interrupt(on) { nmi = on; cpu.irqChanged(); },
      insert() { return false; },
      eject() { return null; },
      drives: [],
      scsi,
      flushDisks() { },
      syncClock() { rtc.sync(); },
      get clock() { return clk; },
      get frames() { return frames; },
      get halted() { return halted; },
      ram, rtc, via: via1, video, cuda, cpu,
      psc: { get ifr2() { return ifr2; }, get ier2() { return ier2; }, get l4() { return [l4if, l4ier]; }, get l6() { return [l6if, l6ier]; }, dmaCmd, dmaCnt, dmaAddr, dmaCtrl }
    };
  }

  return { create, CLOCK, FRAME };
})();

if (typeof module !== 'undefined') module.exports = QUADRAAV;
