// Macintosh II: 68020 at 15.67 MHz, 256 KB ROM ($0178), two VIAs, Apple Sound Chip, ADB,
// IWM (800K drives: the first ROM version has no SuperDrive), NCR 5380 SCSI, Z8530 SCC and
// a NuBus video card in slot 9 (screen size in opts.screen). The address map unit gives the
// 24-bit map below and, with VIA 2 PB3 high, the 32-bit one (see phys). No DOM here: the same
// machine runs in the browser (js/app.js) and in Node (tools/boot.js).
// 24-bit map:
//   $000000-$7FFFFF RAM (at power on the ROM shows at 0 until code reaches $800000)
//   $800000-$8FFFFF ROM          $900000-$EFFFFF NuBus slots 9-E (empty ones: bus error)
//   $F00000 VIA 1   $F02000 VIA 2   $F04000 SCC   $F06000 SCSI pseudo-DMA   $F10000 SCSI
//   $F12000 SCSI pseudo-DMA   $F14000 ASC   $F16000 IWM   (the I/O repeats every 128 KB)
// Interrupts: VIA 1 = 1, VIA 2 (slots, ASC, SCSI) = 2, SCC = 4, interrupt switch = 7.
'use strict';

const MACII = (() => {
  const CLOCK = 15667200;
  const LINE = 704;                    // one sound sample: 22.25 kHz
  const FRAME = LINE * 370;            // 60.15 Hz: VIA 1 CA1 tick and the video card's VBL
  const SAMPLES = 370;
  const SLOT = 9;

  function create(opts) {
    opts = opts || {};
    const hooks = opts.hooks || {};
    const ramSize = opts.ramSize || 4 * 1024 * 1024;
    // The CPU: the WebAssembly core (js/cpu-wasm.js) when there is one, else SAE (opts.core =
    // 'sae' forces it). RAM and ROM come from the CPU when it reaches them directly.
    const cpu = opts.core !== 'sae' && typeof CPUWASM !== 'undefined' && CPUWASM.available() ? CPUWASM : CPUGLUE;
    if (cpu.newMachine) cpu.newMachine();
    const alloc = n => cpu.alloc ? cpu.alloc(n) : new Uint8Array(n);
    const ram = alloc(ramSize);
    // Two banks: bank A at 0, bank B (same size, or absent) right after it, and the pair
    // repeats every 2 x bank A up to $3FFFFFFF. 1 MB = A only (256K SIMMs), 2 MB = A + B,
    // 4 MB = A only (1 MB SIMMs), 8 MB = A + B. Bank B absent reads as 0.
    const bankA = ramSize <= 0x200000 ? 0x100000 : 0x400000;
    const ramMask = 2 * bankA - 1;
    const ramBits = bankA === 0x100000 ? 0x00 : 0x40;               // VIA 2 PA7-6
    const rom = alloc(0x40000), romMask = 0x3ffff;

    let clk = 0, frac = 0;
    let sliceEnd = 0, nextEvt = 0, tickAt = 0, secAt = 0, sndAt = 0, resetAt = 0;
    let overlay = true;
    let portA1 = 0xff;
    let via1Irq = false, via2Irq = false, sccIrq = false, nmi = false;
    let mouseX = 320, mouseY = 240, mouseMoved = false;
    let halted = 0, frames = 0;

    /* ---- devices ---- */
    const rtc = RTC.create({ changed: p => hooks.pram && hooks.pram(p) });
    if (opts.pram) rtc.load(opts.pram);
    const via1 = VIA.create({
      now: () => clk, div: 20,
      portA(v) { portA1 = v; },
      portB(v) { rtc.port(v); adb.portB(v); },
      inA: () => 0x81,                                        // PA7 SCC idle, PA0 (no AppleTalk boot)
      inB: () => (rtc.data() ? 1 : 0) | adb.intBit() | 0xf6,
      irq(on) { via1Irq = on; cpu.irqChanged(); },
      srOut() { }, srRead() { }
    });
    const via2 = VIA.create({
      now: () => clk, div: 20,
      portA() { },
      portB(v) {
        setMode32((v & 0x08) !== 0);                          // PB3: 32-bit addressing
        // PB2 low turns the power off (Shut Down).
        if (!(v & 0x04) && (via2.state.ddrb & 0x04)) { halted = -1; hooks.powerOff && hooks.powerOff(); cpu.stop(); }
      },
      // PA7-6: the SIMM size, i.e. the size of RAM bank A (0 = 1 MB with 256K SIMMs, 1 = 4 MB
      // with 1 MB SIMMs, 2 = 16 MB, 3 = 64 MB; bank B follows it). The ROM sizes memory from it:
      // a wrong value made 8 MB fail the start-up test (white screen, test manager loop).
      // PA5-0: slot interrupts, active low.
      inA: () => ramBits | (0x3f & ~(card.pending ? 1 << (SLOT - 9) : 0)),
      inB: () => 0xff,
      irq(on) { via2Irq = on; cpu.irqChanged(); },
      srOut() { }, srRead() { }
    });
    const adb = ADB.create({ via: via1, now: () => clk, clock: CLOCK });
    const iwm = IWM.create({
      now: () => clk,
      headSel: () => (portA1 & 0x20) !== 0,
      ejected: (n, disk) => hooks.ejected && hooks.ejected(n, disk),
      activity: (n, kind) => hooks.activity && hooks.activity(n, kind)
    });
    const scsi = SCSI.create({ blockGap: true, activity: (id, kind) => hooks.scsiActivity && hooks.scsiActivity(id, kind), trace: hooks.scsiTrace });
    const scc = SCC.create({
      now: () => clk, cpuClock: CLOCK,
      irq(on) { sccIrq = on; cpu.irqChanged(); },
      tx: (ch, b, at) => hooks.serial && hooks.serial(ch, b, at),
      schedule: () => schedule()
    });
    const asc = ASC.create({ irq() { via2.flag(via2.IFR_CB1); } });
    const card = VIDEOCARD.create({
      slot: SLOT, size: opts.screen,
      mode32: () => mode32,
      // The video mode in the card's slot PRAM (XPRAM $46 + 8 x (slot - 9), byte 2).
      pramMode(v) { const a = 0x46 + 8 * (SLOT - 9) + 2; if (v === undefined) return rtc.pram[a]; rtc.pram[a] = v; },
      r8: a => bus.r8(a >>> 0), w8: (a, v) => bus.w8(a >>> 0, v),
      irq(on) { card.pending = on; if (on) via2.flag(via2.IFR_CA1); },
      trace: hooks.videoTrace
    });
    card.pending = false;

    /* ---- address decoding ---- */
    function io8(a) {
      const o = a & 0x1ffff;
      if (o < 0x02000) return via1.read((o >> 9) & 15);
      if (o < 0x04000) return via2.read((o >> 9) & 15);
      if (o < 0x06000) return scc.read(o);
      if (o < 0x08000) return scsi.read(0x200);
      if (o < 0x10000) return 0;
      if (o < 0x12000) return scsi.read(o & 0x70);
      if (o < 0x14000) return scsi.read(0x200);
      if (o < 0x16000) return asc.read(o);
      if (o < 0x18000) return iwm.access(o, false, 0);
      return 0;
    }
    function ioW8(a, v) {
      const o = a & 0x1ffff;
      if (o < 0x02000) { via1.write((o >> 9) & 15, v); schedule(); return; }
      if (o < 0x04000) { via2.write((o >> 9) & 15, v); schedule(); return; }
      if (o < 0x06000) { scc.write(o, v); return; }
      if (o < 0x08000) { scsi.write(0x200, v); return; }
      if (o < 0x10000) return;
      if (o < 0x12000) { scsi.write(o & 0x70, v); return; }
      if (o < 0x14000) { scsi.write(0x200, v); return; }
      if (o < 0x16000) { asc.write(o, v); return; }
      if (o < 0x18000) iwm.access(o, true, v);
    }
    // Registers with side effects answer a word access once (their byte lane repeated);
    // the ASC FIFO and the SCSI pseudo-DMA take every byte, as dynamic bus sizing does.
    const byteWise = o => (o >= 0x06000 && o < 0x08000) || (o >= 0x12000 && o < 0x16000);

    // The address map unit: in 24-bit mode (VIA 2 PB3 low) the top byte is ignored and the
    // 16 MB are spread over the 32-bit map; in 32-bit mode addresses go through as they are.
    //   32-bit: $00000000 RAM, $40000000 ROM, $50000000 I/O, $Fs000000 slot s (16 MB),
    //           $s0000000 super slot space of slot s (256 MB)
    let mode32 = true;
    function setMode32(on) { if (on !== mode32) { mode32 = on; if (cpu.mode24) cpu.mode24(!on); } }
    function phys(a) {
      if (mode32) return a;
      a &= 0xffffff;
      if (a < 0x800000) return a;
      if (a < 0x900000) return 0x40000000 | (a & 0xfffff);
      if (a < 0xf00000) return (0xf0000000 | ((a & 0xf00000) << 4) | (a & 0xfffff)) >>> 0;
      return 0x50000000 | (a & 0xfffff);
    }
    // Slot space: the card answers in its slot (standard and super space); other slots are
    // empty (bus error).
    function slotOf(p) {
      if (p >= 0xf0000000) return { s: (p >>> 24) & 15, off: p & 0xffffff };
      return { s: p >>> 28, off: p & 0xfffffff };
    }
    function slotRead(p, size) {
      const { s, off } = slotOf(p);
      if (s === SLOT) return card.read(off, p < 0xf0000000);
      cpu.busError(p, true, size);
      return 0xff;
    }
    function slotWrite(p, v, size) {
      const { s, off } = slotOf(p);
      if (s === SLOT) { card.write(off, v, p < 0xf0000000); return; }
      cpu.busError(p, false, size);
    }

    // RAM at 0 for the CPU's fast path (the same bytes in 24- and 32-bit mode below ramSize),
    // unless the ROM overlay is there.
    // The WebAssembly core reaches RAM and ROM itself through its page maps (32-bit and 24-bit
    // addresses). While the overlay is on, the ROM's own space goes through the bus, whose first
    // read there turns the overlay off.
    function fastRam() {
      cpu.setRam(overlay ? null : ram, ramSize);
      if (!cpu.map) return;
      const low = overlay ? [rom, null, {}] : [ram, ram, { period: 2 * bankA }];
      cpu.map(0, 0x40000000, ...low);
      cpu.map(0x40000000, 0x50000000, overlay ? null : rom, null);
      cpu.map(0, 0x800000, low[0], low[1], { ...low[2], mode24: true });
      cpu.map(0x800000, 0x900000, overlay ? null : rom, null, { mode24: true });
    }

    const bus = {
      // RAM mirrors (see bankA): with two banks the ROM writes at the end of RAM and expects
      // the value at 0; with one bank it expects nothing right after bank A.
      r8(a) {
        const p = phys(a);
        if (p < 0x40000000) { if (overlay) return rom[p & romMask]; const o = p & ramMask; return o < ramSize ? ram[o] : 0; }
        if (p < 0x50000000) { if (overlay) { overlay = false; fastRam(); } return rom[p & romMask]; }
        if (p < 0x60000000) return io8(p);
        if (p >= 0x90000000) return slotRead(p, 1);
        return 0;
      },
      r16(a) {
        const p = phys(a);
        if (p < 0x40000000) {
          if (overlay) { const o = p & romMask; return (rom[o] << 8) | rom[o + 1]; }
          const o = p & ramMask; return o < ramSize ? (ram[o] << 8) | ram[o + 1] : 0;
        }
        if (p < 0x50000000) { if (overlay) { overlay = false; fastRam(); } const o = p & romMask; return (rom[o] << 8) | rom[o + 1]; }
        if (p < 0x60000000) {
          if (byteWise(p & 0x1ffff)) return (io8(p) << 8) | io8(p + 1);
          const v = io8(p); return (v << 8) | v;
        }
        if (p >= 0x90000000) return (slotRead(p, 2) << 8) | slotRead(p + 1, 2);
        return 0;
      },
      w8(a, v) {
        const p = phys(a);
        if (p < 0x40000000) { if (!overlay) { const o = p & ramMask; if (o < ramSize) ram[o] = v; } return; }
        if (p < 0x50000000) return;
        if (p < 0x60000000) { ioW8(p, v); return; }
        if (p >= 0x90000000) slotWrite(p, v, 1);
      },
      w16(a, v) {
        const p = phys(a);
        if (p < 0x40000000) { if (!overlay) { const o = p & ramMask; if (o < ramSize) { ram[o] = v >> 8; ram[o + 1] = v & 0xff; } } return; }
        if (p < 0x50000000) return;
        if (p < 0x60000000) {
          if (byteWise(p & 0x1ffff)) { ioW8(p, v >> 8); ioW8(p + 1, v & 0xff); return; }
          ioW8(p, v >> 8); return;
        }
        if (p >= 0x90000000) { slotWrite(p, v >> 8, 2); slotWrite(p + 1, v & 0xff, 2); }
      },
      // The core counts 68000 clocks; a 68020 needs about a quarter fewer.
      cycles(c) { frac += c * 3; clk += frac >> 2; frac &= 3; if (clk >= nextEvt) events(); },
      untilEvent: () => Math.ceil((nextEvt - clk) * 4 / 3),
      idle() { clk = Math.max(clk + 4, Math.min(nextEvt, sliceEnd)); if (clk >= nextEvt) events(); },
      intLevel: () => nmi ? 7 : sccIrq ? 4 : via2Irq ? 2 : via1Irq ? 1 : 0,
      resetInstruction() {
        via1.reset(clk); via2.reset(clk); scc.reset(); iwm.reset(); scsi.reset(); asc.reset();
        card.hideDirectMode();                               // Restart: the ROM starts the screen again
      },
      halted(id) { halted = id; hooks.halted && hooks.halted(id); }
    };

    /* ---- scheduler ---- */
    function schedule() {
      nextEvt = Math.min(tickAt, secAt, sliceEnd, sndAt, via1.nextEvent(), via2.nextEvent(), adb.nextEvent(), scc.nextEvent());
    }
    let sndOut = new Float32Array(SAMPLES), sndN = 0;
    function events() {
      via1.advance(clk); via2.advance(clk);
      scc.advance(clk);
      while (clk >= sndAt) { if (sndN < SAMPLES) sndOut[sndN++] = asc.sample(); sndAt += LINE; }
      if (clk >= tickAt) { tickAt += FRAME; tick(); }
      if (clk >= secAt) { secAt += CLOCK; rtc.follow(ram); via1.flag(via1.IFR_CA2); }
      adb.run(clk);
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
      card.vbl();
      if (hooks.sound) hooks.sound(sndOut);
      sndOut = new Float32Array(SAMPLES); sndN = 0;
    }

    /* ---- public ---- */
    function reset() {
      clk = Math.ceil(clk / FRAME) * FRAME;
      resetAt = clk;
      tickAt = clk + FRAME; secAt = clk + CLOCK; sndAt = clk + LINE;
      halted = 0;
      via1.reset(clk); via2.reset(clk); scc.reset(); iwm.reset(); scsi.reset(); asc.reset(); adb.reset(); card.reset();
      overlay = true; setMode32(true); fastRam();
      if (cpu.fpu) cpu.fpu.reset();
      cpu.reset();
      schedule();
    }

    function run(cycles) {
      if (halted) return;
      sliceEnd = clk + cycles;
      schedule();
      cpu.run();
    }

    cpu.init(bus, 68020);
    if (typeof FPU !== 'undefined') cpu.fpu = FPU.create({ cpu });

    return {
      model: 'II', CLOCK, FRAME, W: card.W, H: card.H,
      loadRom(bytes) { rom.fill(0); rom.set(bytes.subarray(0, 0x40000)); },
      reset, run,
      runFrame() { run(FRAME); },
      render(px, full) { return card.render(px, full); },
      mouse(x, y, down) {
        x = Math.max(0, Math.min(card.W - 1, Math.round(x))); y = Math.max(0, Math.min(card.H - 1, Math.round(y)));
        if (x !== mouseX || y !== mouseY) { mouseX = x; mouseY = y; mouseMoved = true; }
        if (down !== undefined) adb.button(down);
      },
      key(code, down) { adb.key(code, down); },
      keyMap: ADB.MAP,
      interrupt(on) { nmi = on; cpu.irqChanged(); },
      insert(n, disk) { iwm.insert(n, disk); },
      eject(n) { return iwm.eject(n); },
      drives: iwm.drives,
      scsi,
      flushDisks() { iwm.flushAll(); },
      syncClock() { rtc.sync(); },
      get clock() { return clk; },
      get frames() { return frames; },
      get halted() { return halted; },
      ram, rtc, via: via1, via2, asc, card, adb, cpu
    };
  }

  return { create, CLOCK, FRAME };
})();

if (typeof module !== 'undefined') module.exports = MACII;
