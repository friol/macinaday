// Macintosh Plus: address decoding, scheduler (VBL, one-second tick, VIA timers, keyboard),
// video and sound buffers, mouse, and the glue to the 68000 core. No DOM here: the same
// machine runs in the browser (js/app.js) and in Node (tools/boot.js).
'use strict';

const MAC = (() => {
  const CLOCK = 7833600;               // CPU clock (Hz)
  const LINE = 352;                    // CPU clocks per scan line (704 pixel clocks)
  const FRAME = LINE * 370;            // 130240 clocks per frame: 60.15 Hz
  const W = 512, H = 342;
  const SOUND_SAMPLES = 370;           // one sample per scan line: 22.25 kHz

  function create(opts) {
    opts = opts || {};
    const hooks = opts.hooks || {};    // sound(Float32Array), ejected(drive, disk), activity(drive, kind), pram(bytes), halted(id)
    const ramSize = opts.ramSize || 4 * 1024 * 1024;
    // The CPU: the WebAssembly core (Musashi, js/cpu-wasm.js) when there is one, else SAE
    // (opts.core = 'sae' forces it). RAM and ROM come from the CPU when it reaches them directly.
    const cpu = opts.core !== 'sae' && typeof CPUWASM !== 'undefined' && CPUWASM.available() ? CPUWASM : CPUGLUE;
    if (cpu.newMachine) cpu.newMachine();
    const alloc = n => cpu.alloc ? cpu.alloc(n) : new Uint8Array(n);
    const ram = alloc(ramSize);
    const ramMask = ramSize - 1;
    const rom = alloc(0x20000), romMask = 0x1ffff;

    let clk = 0;                       // CPU clock count since power on
    let sliceEnd = 0, nextEvt = 0, vblAt = 0, secAt = 0, resetAt = 0;
    let overlay = true;
    let portA = 0xff, portB = 0xff;
    let viaIrq = false, nmi = false;
    let mouseX = 256, mouseY = 171, mouseDown = false, mouseMoved = false;
    let halted = 0, frames = 0;

    /* ---- devices ---- */
    const via = VIA.create({
      now: () => clk,
      portA(v) {
        const was = overlay;
        portA = v;
        overlay = (v & 0x10) !== 0;
        if (was !== overlay) fastRam();
      },
      portB(v) { portB = v; rtc.port(v); },
      inA: () => 0x80,                                 // PA7: SCC wait/request idle
      inB: () => (rtc.data() ? 1 : 0) | (mouseDown ? 0 : 0x08) | (((clk % LINE) >= 256) ? 0x40 : 0) | 0x30,
      irq(on) { viaIrq = on; cpu.irqChanged(); },
      srOut(b) { kbd.srOut(b); schedule(); },
      srRead() { }
    });
    const rtc = RTC.create({ changed: p => hooks.pram && hooks.pram(p) });
    if (opts.pram) rtc.load(opts.pram);
    const kbd = KEYBOARD.create({ via, now: () => clk });
    const iwm = IWM.create({
      now: () => clk,
      headSel: () => (portA & 0x20) !== 0,
      ejected: (n, disk) => hooks.ejected && hooks.ejected(n, disk),
      activity: (n, kind) => hooks.activity && hooks.activity(n, kind)
    });

    const scsi = SCSI.create({ activity: (id, kind) => hooks.scsiActivity && hooks.scsiActivity(id, kind), trace: hooks.scsiTrace });

    // Z8530 SCC: serial transmission with interrupts (js/scc.js); bytes go to hooks.serial.
    let sccIrq = false;
    const scc = SCC.create({
      now: () => clk, cpuClock: CLOCK,
      irq(on) { sccIrq = on; cpu.irqChanged(); },
      tx: (ch, b, at) => hooks.serial && hooks.serial(ch, b, at),
      schedule: () => schedule()
    });

    /* ---- address decoding ---- */
    function io8(a) {
      // The 128K ROM shows twice, at $400000 and $420000, and not above: at startup the ROM
      // compares $420000 with $440000, and only on a difference (a Plus, not a 512Ke) does
      // it look for SCSI disks.
      if (a < 0x440000) return rom[a & romMask];
      if (a < 0x580000) return 0;
      if (a < 0x600000) return scsi.read(a);                      // NCR 5380 SCSI
      if (a < 0x800000) return overlay ? ram[(a - 0x600000) & ramMask] : 0;
      if (a < 0xa00000) return scc.read(a);
      if (a < 0xc00000) return 0;
      if (a < 0xe00000) return iwm.access(a, false, 0);
      if (a < 0xe80000) return 0;
      if (a < 0xf00000) return via.read((a >> 9) & 15);
      if (a >= 0xfffff0) return 0x18 + ((a >> 1) & 7);             // interrupt autovectors
      return 0;
    }
    function ioW8(a, v) {
      if (a < 0x580000) return;
      if (a < 0x600000) { scsi.write(a, v); return; }
      if (a < 0x800000) { if (overlay) ram[(a - 0x600000) & ramMask] = v; return; }
      if (a < 0xa00000) return;
      if (a < 0xc00000) { scc.write(a, v); return; }
      if (a < 0xe00000) { iwm.access(a, true, v); return; }
      if (a < 0xe80000) return;
      if (a < 0xf00000) { via.write((a >> 9) & 15, v); schedule(); }
    }
    const isIO = a => a >= 0x580000 && !(a >= 0x600000 && a < 0x800000);

    const bus = {
      r8(a) {
        if (a < 0x400000) return overlay ? rom[a & romMask] : ram[a & ramMask];
        return io8(a);
      },
      r16(a) {
        if (a < 0x400000) {
          if (overlay) { a &= romMask; return (rom[a] << 8) | rom[a + 1]; }
          a &= ramMask; return (ram[a] << 8) | ram[(a + 1) & ramMask];
        }
        if (a < 0x440000) { a &= romMask; return (rom[a] << 8) | rom[a + 1]; }
        if (a < 0x580000) return 0;
        if (isIO(a)) { const v = io8(a); return (v << 8) | v; }
        return (io8(a) << 8) | io8(a + 1);
      },
      w8(a, v) {
        if (a < 0x400000) { if (!overlay) ram[a & ramMask] = v; return; }
        ioW8(a, v);
      },
      w16(a, v) {
        if (a < 0x400000) { if (!overlay) { a &= ramMask; ram[a] = v >> 8; ram[(a + 1) & ramMask] = v & 0xff; } return; }
        if (isIO(a)) { ioW8((a & 0xe00000) === 0xc00000 ? a | 1 : a, (a & 0xe00000) === 0xc00000 ? v & 0xff : v >> 8); return; }
        ioW8(a, v >> 8); ioW8(a + 1, v & 0xff);
      },
      cycles(c) { clk += c; if (clk >= nextEvt) events(); },
      untilEvent: () => nextEvt - clk,
      idle() { clk = Math.max(clk + 4, Math.min(nextEvt, sliceEnd)); if (clk >= nextEvt) events(); },
      // Levels 1 (VIA), 2 (SCC, which masks the VIA: there is never a level 3, whose
      // vector is a bare RTE on the Mac) and 4 (interrupt switch).
      intLevel: () => nmi ? 4 : sccIrq ? 2 : viaIrq ? 1 : 0,
      resetInstruction() {
        // RESET reaches the peripherals, but the ROM overlay does not come back: System 7.5's
        // Restart runs RESET on 68000 Macs and goes on running from RAM. (Earlier systems
        // jump to the ROM right after RESET, which works either way.)
        const keep = overlay;
        via.reset(clk); scc.reset(); iwm.reset(); scsi.reset();
        overlay = keep; fastRam();
      },
      halted(id) { halted = id; hooks.halted && hooks.halted(id); }
    };

    /* ---- scheduler ---- */
    function schedule() {
      nextEvt = Math.min(vblAt, secAt, sliceEnd, via.nextEvent(), kbd.nextEvent(), scc.nextEvent(), sndLine < SOUND_SAMPLES ? sndAt : Infinity);
    }
    function events() {
      via.advance(clk);
      scc.advance(clk);
      if (clk >= sndAt) soundLines(Math.min(clk, vblAt - 1));
      if (clk >= vblAt) { soundLines(vblAt - 1); vblAt += FRAME; vbl(); }
      if (clk >= secAt) { secAt += CLOCK; rtc.follow(ram); via.flag(via.IFR_CA2); }
      kbd.run(clk);
      if (clk >= sliceEnd) cpu.stop();
      schedule();
    }

    const screenBase = () => ramSize - ((portA & 0x40) ? 0x5900 : 0xd900);
    const soundBase = () => ramSize - ((portA & 0x08) ? 0x300 : 0x5f00);

    // Sound: like the real hardware, one word of the sound buffer is read per scan line,
    // word k during the k-th line after the start of the vertical blanking (the VBL interrupt).
    // Drivers write just ahead of that read position: the Sound Manager (System 6/7) starts
    // at word 50 right after the VBL, the old Sound Driver chases it all through the frame.
    // A snapshot of the whole buffer at one instant, or a wrong alignment, tears the sound.
    let sndOut = new Float32Array(SOUND_SAMPLES), sndLine = 0, sndAt = 0;
    function soundLines(upTo) {
      while (sndLine < SOUND_SAMPLES && sndAt <= upTo) {
        sndOut[sndLine] = (portB & 0x80) ? 0 : (ram[(soundBase() + sndLine * 2) & ramMask] - 128) / 128 * ((portA & 7) / 7);
        sndLine++;
        sndAt += LINE;
      }
    }

    function vbl() {
      frames++;
      // Absolute mouse: write the position into the low-memory globals the ROM's cursor
      // task reads (MTemp, RawMouse), then flag the change (CrsrNew = CrsrCouple).
      if (mouseMoved && clk - resetAt > 2 * CLOCK && ram[0x8cf] === 0xff) {
        const put16 = (o, v) => { ram[o] = (v >> 8) & 0xff; ram[o + 1] = v & 0xff; };
        put16(0x828, mouseY); put16(0x82a, mouseX);
        put16(0x82c, mouseY); put16(0x82e, mouseX);
        ram[0x8ce] = ram[0x8cf];
        mouseMoved = false;
      }
      via.flag(via.IFR_CA1);
      // Hand over the samples of the frame that just ended, then start the next one.
      if (hooks.sound) hooks.sound(sndOut);
      sndOut = new Float32Array(SOUND_SAMPLES);
      sndLine = 0;
      sndAt = vblAt - FRAME + LINE - 96;      // during the horizontal blanking of each line
    }

    // RAM at 0 for the CPU's fast path, unless the ROM overlay is there.
    function fastRam() {
      cpu.setRam(overlay ? null : ram, ramSize);
      if (cpu.map) {                     // the WebAssembly core's page map
        const m24 = { mode24: true };    // 68000: 24 address lines
        cpu.map(0, 0x400000, overlay ? rom : ram, overlay ? null : ram, m24);
        cpu.map(0x400000, 0x440000, rom, null, m24);
        cpu.map(0x600000, 0x800000, overlay ? ram : null, overlay ? ram : null, m24);
      }
    }

    /* ---- public ---- */
    function reset() {
      clk = Math.ceil(clk / FRAME) * FRAME;
      resetAt = clk;
      vblAt = clk + FRAME; secAt = clk + CLOCK;
      sndLine = 0; sndAt = clk + LINE - 96;
      halted = 0;
      via.reset(clk); scc.reset(); iwm.reset(); kbd.reset(); scsi.reset();
      overlay = true; fastRam();
      cpu.reset();
      schedule();
    }

    // Run the CPU for a number of clocks.
    function run(cycles) {
      if (halted) return;
      sliceEnd = clk + cycles;
      schedule();
      cpu.run();
    }

    cpu.init(bus);

    return {
      CLOCK, FRAME, W, H,
      loadRom(bytes) {
        rom.fill(0);
        rom.set(bytes.subarray(0, 0x20000));
      },
      reset, run,
      runFrame() { run(FRAME); },
      // Screen as 1 bit per pixel (64 bytes per line), straight from RAM.
      screen() { const b = screenBase(); return ram.subarray(b, b + W * H / 8); },
      mouse(x, y, down) {
        x = Math.max(0, Math.min(W - 1, Math.round(x))); y = Math.max(0, Math.min(H - 1, Math.round(y)));
        if (x !== mouseX || y !== mouseY) { mouseX = x; mouseY = y; mouseMoved = true; }
        if (down !== undefined) mouseDown = down;
      },
      key(code, down) { kbd.key(code, down); },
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
      ram, rtc, via, cpu
    };
  }

  return { create, CLOCK, FRAME, W, H };
})();

if (typeof module !== 'undefined') module.exports = MAC;
