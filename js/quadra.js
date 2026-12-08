// Macintosh Quadra 700: 68040 at 25 MHz, 1 MB ROM ($067C, checksum 420DBFF3, shared with the
// Quadra 900 and the PowerBook 140/170), two VIAs, Enhanced Apple Sound Chip, ADB through VIA 1
// (as on the Mac II), SWIM floppy controller (used in IWM mode: 800K drives), NCR 53C96 SCSI,
// Z8530 SCC, DAFB built-in video and two NuBus slots (empty here). Memory map (as MAME's
// macquadra700.cpp; there is no 24-bit mode in hardware: the ROM does it with the MMU):
//   $00000000 RAM (the ROM shows at 0 until code reads it at $40000000), in one block: its
//             size must be a power of two (4, 8, 16, 32 MB...), because the ROM takes the
//             log2 of each bank it finds (the real 4 MB + SIMM banks of 20 or 36 MB are not
//             modelled, and with them the ROM loops forever)
//   $40000000 ROM (1 MB, repeated)
//   $50000000 I/O, repeated every 256 KB: +$0000 VIA 1, +$2000 VIA 2, +$8000 Ethernet address
//             PROM, +$A000 SONIC Ethernet, +$C000 SCC, +$F000 SCSI (registers every 16 bytes),
//             +$F100 SCSI pseudo-DMA, +$14000 EASC, +$1E000 SWIM
//   $F9000000 DAFB video RAM, $F9800000 DAFB registers; the other slot spaces are empty
//             (bus error)
// Interrupts: VIA 1 = 1, VIA 2 (slots on CA1 with PA0-6, EASC on CB1, SCSI on CB2) = 2,
// SCC = 4, interrupt switch = 7. VIA 1 CA1 gets the 60.15 Hz tick, CA2 the 1 Hz one.
'use strict';

const QUADRA = (() => {
  const CLOCK = 15667200;              // time base for the devices (C15M); the VIAs run at /20
  const LINE = 704;                    // one sound sample: 22.25 kHz
  const FRAME = LINE * 370;            // 60.15 Hz
  const SAMPLES = 370;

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
    const rom = alloc(0x100000), romMask = 0xfffff;

    let clk = 0, frac = 0;
    let sliceEnd = 0, nextEvt = 0, tickAt = 0, secAt = 0, sndAt = 0, resetAt = 0;
    let overlay = true;
    let portA1 = 0xff;
    let via1Irq = false, via2Irq = false, sccIrq = false, nmi = false;
    let mouseX = 320, mouseY = 240, mouseMoved = false;
    let halted = 0, frames = 0;
    let slotIrq = 0;                   // NuBus slot interrupts, bit (slot - 9), active high here
    const SCSI_IRQ_DELAY = 20000;      // about 1.3 ms: the time a real disk takes (see esp.js)

    /* ---- devices ---- */
    const rtc = RTC.create({ changed: p => hooks.pram && hooks.pram(p) });
    if (opts.pram) rtc.load(opts.pram);
    const via1 = VIA.create({
      now: () => clk, div: 20,
      portA(v) { portA1 = v; },
      portB(v) { rtc.port(v); adb.portB(v); },
      inA: () => 0xc1,                                        // machine ID bits, PA0 = no diagnostics
      inB: () => (rtc.data() ? 1 : 0) | adb.intBit() | 0xf6,
      irq(on) { via1Irq = on; cpu.irqChanged(); },
      srOut() { }, srRead() { }
    });
    const via2 = VIA.create({
      now: () => clk, div: 20,
      portA() { },
      portB(v) {
        // PB2 low turns the power off (Shut Down).
        if (!(v & 0x04) && (via2.state.ddrb & 0x04)) { halted = -1; hooks.powerOff && hooks.powerOff(); cpu.stop(); }
      },
      inA: () => 0x80 | (0x7f & ~slotIrq),                    // PA0-6: slots 9-$F, active low
      inB: () => 0xcf,                                        // no NuBus transaction error
      irq(on) { via2Irq = on; cpu.irqChanged(); },
      srOut() { }, srRead() { }
    });
    function setSlotIrq(slot, on) {
      const bit = 1 << (slot - 9), was = slotIrq;
      slotIrq = on ? slotIrq | bit : slotIrq & ~bit;
      if (!was && slotIrq) via2.flag(via2.IFR_CA1);
    }
    const adb = ADB.create({ via: via1, now: () => clk, clock: CLOCK });
    const iwm = IWM.create({
      now: () => clk, superDrive: true, clock: CLOCK,
      headSel: () => (portA1 & 0x20) !== 0,
      ejected: (n, disk) => hooks.ejected && hooks.ejected(n, disk),
      activity: (n, kind) => hooks.activity && hooks.activity(n, kind)
    });
    const scsi = ESP.create({
      irq(on) { if (on) via2.flag(via2.IFR_CB2); },
      now: () => clk, delay: SCSI_IRQ_DELAY, schedule: () => schedule(),
      activity: (id, kind) => hooks.scsiActivity && hooks.scsiActivity(id, kind), trace: hooks.scsiTrace
    });
    const scc = SCC.create({
      now: () => clk, cpuClock: CLOCK,
      irq(on) { sccIrq = on; cpu.irqChanged(); },
      tx: (ch, b, at) => hooks.serial && hooks.serial(ch, b, at),
      schedule: () => schedule()
    });
    const asc = ASC.create({ easc: true, irq() { via2.flag(via2.IFR_CB1); } });
    const video = DAFB.create({ monitor: opts.screen, irq: on => setSlotIrq(15, on), scsiDrq: () => scsi.drq() });

    // Ethernet address PROM: Apple's 00:05:02 and three more bytes, bit-reversed, then a
    // check byte (the inverted XOR of the six).
    const mac = [0x00, 0x05, 0x02, 0x12, 0x34, 0x56];
    const rev = b => { let r = 0; for (let i = 0; i < 8; i++) r |= ((b >> i) & 1) << (7 - i); return r; };
    function macProm(i) {
      if (i < 6) return rev(mac[i]);
      if (i === 7) { let x = 0; for (let k = 0; k < 6; k++) x ^= rev(mac[k]); return x ^ 0xff; }
      return 0;
    }

    /* ---- address decoding ---- */
    function io8(p) {
      const o = p & 0x3ffff;
      if (o < 0x02000) return via1.read((o >> 9) & 15);
      if (o < 0x04000) return via2.read((o >> 9) & 15);
      if (o >= 0x08000 && o < 0x08008) return macProm(o & 7);
      if (o >= 0x0c000 && o < 0x0e000) return scc.read(o);
      if (o >= 0x0f000 && o < 0x0f100) return scsi.read((o >> 4) & 15);
      if (o >= 0x0f100 && o < 0x0f102) return scsi.dmaRead();
      if (o >= 0x14000 && o < 0x16000) return asc.read(o);
      if (o >= 0x1e000) return iwm.access(o, false, 0);
      return 0;
    }
    function ioW8(p, v) {
      const o = p & 0x3ffff;
      if (o < 0x02000) { via1.write((o >> 9) & 15, v); schedule(); return; }
      if (o < 0x04000) { via2.write((o >> 9) & 15, v); schedule(); return; }
      if (o >= 0x0c000 && o < 0x0e000) { scc.write(o, v); return; }
      if (o >= 0x0f000 && o < 0x0f100) { scsi.write((o >> 4) & 15, v); return; }
      if (o >= 0x0f100 && o < 0x0f102) { scsi.dmaWrite(v); return; }
      if (o >= 0x14000 && o < 0x16000) { asc.write(o, v); return; }
      if (o >= 0x1e000) iwm.access(o, true, v);
    }
    // Word accesses: the VIAs, SCC and SWIM answer on one byte lane (repeated); the EASC FIFO
    // and SCSI pseudo-DMA take both bytes.
    const byteWise = o => (o >= 0x14000 && o < 0x16000) || (o >= 0x0f100 && o < 0x0f102);

    // Slot space: DAFB at $F9000000 (video RAM) and $F9800000 (registers); empty slots give a
    // bus error.
    function slotRead8(p) {
      if (p >= 0xf9000000 && p < 0xf9200000) return video.vramRead(p - 0xf9000000);
      if (p >= 0xf9800000 && p < 0xf9800400) return video.read8(p & 0x3ff);
      cpu.busError(p, true, 1);
      return 0xff;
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

    const bus = {
      r8(p) {
        if (p < 0x40000000) { if (overlay) return rom[p & romMask]; return p < ramSize ? ram[p] : 0; }
        if (p < 0x50000000) { if (overlay) { overlay = false; fastRam(); } return rom[p & romMask]; }
        if (p < 0x60000000) return io8(p);
        if (p >= 0x90000000) return slotRead8(p);
        return 0;
      },
      r16(p) {
        if (p < 0x40000000) {
          if (overlay) { const o = p & romMask; return (rom[o] << 8) | rom[o + 1]; }
          return p + 1 < ramSize ? (ram[p] << 8) | ram[p + 1] : 0;
        }
        if (p < 0x50000000) { if (overlay) { overlay = false; fastRam(); } const o = p & romMask; return (rom[o] << 8) | rom[o + 1]; }
        if (p < 0x60000000) {
          if (byteWise(p & 0x3ffff)) return (io8(p) << 8) | io8(p + 1);
          const v = io8(p); return (v << 8) | v;
        }
        if (p >= 0xf9000000 && p < 0xf9200000) { const o = p - 0xf9000000; return (video.vramRead(o) << 8) | video.vramRead(o + 1); }
        if (p >= 0xf9800000 && p < 0xf9800400) return video.read16(p & 0x3ff);
        if (p >= 0x90000000) return (slotRead8(p) << 8) | slotRead8(p + 1);
        return 0;
      },
      w8(p, v) {
        if (p < 0x40000000) { if (!overlay && p < ramSize) ram[p] = v; return; }
        if (p < 0x50000000) return;
        if (p < 0x60000000) { ioW8(p, v); return; }
        if (p >= 0xf9000000 && p < 0xf9200000) { video.vramWrite(p - 0xf9000000, v); return; }
        if (p >= 0xf9800000 && p < 0xf9800400) { video.write8(p & 0x3ff, v); return; }
        if (p >= 0x90000000) cpu.busError(p, false, 1);
      },
      w16(p, v) {
        if (p < 0x40000000) { if (!overlay && p + 1 < ramSize) { ram[p] = v >> 8; ram[p + 1] = v & 0xff; } return; }
        if (p < 0x50000000) return;
        if (p < 0x60000000) {
          if (byteWise(p & 0x3ffff)) { ioW8(p, v >> 8); ioW8(p + 1, v & 0xff); return; }
          ioW8(p, v >> 8); return;
        }
        if (p >= 0xf9000000 && p < 0xf9200000) { const o = p - 0xf9000000; video.vramWrite(o, v >> 8); video.vramWrite(o + 1, v & 0xff); return; }
        if (p >= 0xf9800000 && p < 0xf9800400) { video.write16(p & 0x3ff, v); return; }
        if (p >= 0x90000000) cpu.busError(p, false, 2);
      },
      // The core counts 68000 clocks; a 68040 at 25 MHz does the same work in far fewer
      // (time base 15.67 MHz: about a quarter).
      cycles(c) { frac += c; clk += frac >> 2; frac &= 3; if (clk >= nextEvt) events(); },
      untilEvent: () => (nextEvt - clk) * 4 - frac,
      idle() { clk = Math.max(clk + 4, Math.min(nextEvt, sliceEnd)); if (clk >= nextEvt) events(); },
      intLevel: () => nmi ? 7 : sccIrq ? 4 : via2Irq ? 2 : via1Irq ? 1 : 0,
      resetInstruction() {
        via1.reset(clk); via2.reset(clk); scc.reset(); iwm.reset(); scsi.reset(); asc.reset();
      },
      halted(id) { halted = id; hooks.halted && hooks.halted(id); }
    };

    /* ---- scheduler ---- */
    function schedule() {
      nextEvt = Math.min(tickAt, secAt, sliceEnd, sndAt, scsi.nextEvent(), via1.nextEvent(), via2.nextEvent(), adb.nextEvent(), scc.nextEvent());
    }
    let sndOut = new Float32Array(SAMPLES), sndN = 0;
    function events() {
      via1.advance(clk); via2.advance(clk);
      scc.advance(clk);
      while (clk >= sndAt) { if (sndN < SAMPLES) sndOut[sndN++] = asc.sample(); sndAt += LINE; }
      if (clk >= tickAt) { tickAt += FRAME; tick(); }
      if (clk >= secAt) { secAt += CLOCK; rtc.follow(ram); via1.flag(via1.IFR_CA2); }
      scsi.advance(clk);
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
      video.vbl();
      if (hooks.sound) hooks.sound(sndOut);
      sndOut = new Float32Array(SAMPLES); sndN = 0;
    }

    /* ---- public ---- */
    function reset() {
      clk = Math.ceil(clk / FRAME) * FRAME;
      resetAt = clk;
      tickAt = clk + FRAME; secAt = clk + CLOCK; sndAt = clk + LINE;
      halted = 0; slotIrq = 0;
      via1.reset(clk); via2.reset(clk); scc.reset(); iwm.reset(); scsi.reset(); asc.reset(); adb.reset(); video.reset();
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
    }

    cpu.init(bus, 68040);
    if (typeof FPU !== 'undefined') cpu.fpu = FPU.create({ m040: true, cpu });

    return {
      model: 'Q700', CLOCK, FRAME, W: video.W, H: video.H,
      loadRom(bytes) { rom.fill(0); rom.set(bytes.subarray(0, 0x100000)); },
      reset, run,
      runFrame() { run(FRAME); },
      render(px, full) { return video.render(px, full); },
      mouse(x, y, down) {
        x = Math.max(0, Math.min(video.W - 1, Math.round(x))); y = Math.max(0, Math.min(video.H - 1, Math.round(y)));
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
      ram, rtc, via: via1, via2, asc, video, adb, cpu
    };
  }

  return { create, CLOCK, FRAME };
})();

if (typeof module !== 'undefined') module.exports = QUADRA;
