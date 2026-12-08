// Glue between the SAE 68000 core (js/vendor/sae-cpu.js, from the Scripted Amiga Emulator)
// and this Macintosh Plus emulator. The core expects a set of SAE globals: configuration,
// memory accessors, an event/cycle hook and a small "m68k" object that handles interrupts,
// STOP and RESET. Everything Amiga-specific is replaced here by calls into CPUGLUE.bus.
'use strict';

/* ---- constants the core reads ---- */
var SAEE_None = 0, SAEE_CPU_Internal = 20, SAEE_CPU_Requires68020 = 21;
var SAEC_Config_CPU_Model_68000 = 68000, SAEC_Config_CPU_Model_68010 = 68010;
var SAEC_Config_CPU_Model_68020 = 68020, SAEC_Config_CPU_Model_68030 = 68030;
var SAEC_Config_CPU_Model_68040 = 68040, SAEC_Config_CPU_Model_68060 = 68060;
var SAEC_Config_CPU_Speed_Maximum = -1, SAEC_Config_CPU_Speed_Original = 0;
var SAEC_Events_CYCLE_UNIT = 512;           // the core counts 256 units per CPU clock
var SAEC_Memory_banktype_FAST32 = 0;
var SAEC_Playfield_CLOCK_PAL = 3546895, SAEC_Playfield_CLOCK_NTSC = 3579545;
var SAEC_CPU_halt_BUS_ERROR_DOUBLE_FAULT = 1, SAEC_CPU_halt_DOUBLE_FAULT = 2;

var SAEC_spcflag_STOP = 2, SAEC_spcflag_COPPER = 4, SAEC_spcflag_INT = 8, SAEC_spcflag_BRK = 16;
var SAEC_spcflag_TRACE = 64, SAEC_spcflag_DOTRACE = 128, SAEC_spcflag_DOINT = 256;
var SAEC_spcflag_MODE_CHANGE = 8192, SAEC_spcflag_CHECK = 32768;

var SAEV_spcflags = 0;
var SAEV_AutoConf_boot_rom_type = 0, SAEV_AutoConf_base = 0xe80000;
var SAEV_Memory_cloantoRom = false;

var SAEV_config = {
  cpu: {
    model: SAEC_Config_CPU_Model_68000,
    compatible: false,        // fast core (no prefetch emulation): the Mac ROM does not need it
    addressSpace24: true,
    speed: SAEC_Config_CPU_Speed_Original,
    speedThrottle: 0,
    clock: { multiplier: 0, frequency: 0 },
    resetDelay: false
  },
  chipset: { ntsc: true, mbdmac: 0 },
  memory: { ramsey: { lowSize: 0 } }
};

function SAEF_setSpcFlags(x) { SAEV_spcflags |= x; }
function SAEF_clrSpcFlags(x) { SAEV_spcflags &= ~x; }
function SAEF_log() { }
function SAEF_warn() { if (CPUGLUE.debug) console.warn(sprintf.apply(null, arguments)); }
function SAEF_error() { console.error(sprintf.apply(null, arguments)); }
function SAEF_fatal(code, msg) { throw new Error(msg); }
function SAEF_assert(c) { if (!c) throw new Error('assertion failed'); }

// Tiny printf, only for the core's debug strings (%d %x %s %c with width and zero padding).
function sprintf(fmt) {
  let i = 1; const args = arguments;
  return String(fmt).replace(/%(0?)(\d*)(?:\.\d+)?([dxXsfc%])/g, (m, z, w, t) => {
    if (t === '%') return '%';
    let v = args[i++], s;
    if (t === 'd') s = String(v | 0);
    else if (t === 'x') s = (v >>> 0).toString(16);
    else if (t === 'X') s = (v >>> 0).toString(16).toUpperCase();
    else if (t === 'f') s = Number(v).toFixed(3);
    else if (t === 'c') s = String.fromCharCode(v);
    else s = String(v);
    w = parseInt(w || '0');
    while (s.length < w) s = (z ? '0' : ' ') + s;
    return s;
  });
}

/* ---- memory: everything goes to CPUGLUE.bus (the Mac address decoder) ---- */
// The 68000 has 24 address lines; the Mac II's 68020 has 32 (its bus maps them itself).
// Fast path: below glueRamTop the address is plain RAM (glueRam[a]), as the machine says
// through CPUGLUE.setRam whenever its ROM overlay changes; most accesses, instruction
// fetches included, are there and skip the address decoder. glueRamTop = 0 turns it off.
// With the 68040's MMU on (glueMmu), logical addresses go through MMU040.xlate first; an
// access that crosses a page is split into bytes, each translated on its own.
// A bus may answer long words itself (r32/w32: registers that see the whole 32 bits at once).
var glueRam = new Uint8Array(4), glueRamTop = 0, glueMask = 0xffffff, glueBus = null, glueMmu = false;
var glueStartA = new Uint32Array(8);   // A0-A7 at the start of the instruction (68040 with the MMU on)
function physGet8(a) {
  a = (a & glueMask) >>> 0;
  return a < glueRamTop ? glueRam[a] : glueBus.r8(a);
}
function physGet16(a) {
  a = (a & glueMask) >>> 0;
  return a + 1 < glueRamTop ? (glueRam[a] << 8) | glueRam[a + 1] : glueBus.r16(a);
}
function physGet32(a) {
  a = (a & glueMask) >>> 0;
  if (a + 3 < glueRamTop) return ((glueRam[a] << 24) | (glueRam[a + 1] << 16) | (glueRam[a + 2] << 8) | glueRam[a + 3]) >>> 0;
  if (glueBus.r32) return glueBus.r32(a);
  return ((glueBus.r16(a) << 16) | glueBus.r16(((a + 2) & glueMask) >>> 0)) >>> 0;
}
function physPut8(a, v) {
  a = (a & glueMask) >>> 0;
  if (a < glueRamTop) glueRam[a] = v; else glueBus.w8(a, v & 0xff);
}
function physPut16(a, v) {
  a = (a & glueMask) >>> 0;
  if (a + 1 < glueRamTop) { glueRam[a] = v >> 8; glueRam[a + 1] = v; } else glueBus.w16(a, v & 0xffff);
}
function physPut32(a, v) {
  a = (a & glueMask) >>> 0;
  if (a + 3 < glueRamTop) { const r = glueRam; r[a] = v >>> 24; r[a + 1] = v >> 16; r[a + 2] = v >> 8; r[a + 3] = v; return; }
  if (glueBus.w32) { glueBus.w32(a, v >>> 0); return; }
  glueBus.w16(a, (v >>> 16) & 0xffff); glueBus.w16(((a + 2) & glueMask) >>> 0, v & 0xffff);
}
function SAER_Memory_get8(a) { return physGet8(glueMmu ? MMU040.xlate(a, 0, 1) : a); }
function SAER_Memory_get16(a) {
  if (!glueMmu) return physGet16(a);
  if ((a & 0xfff) === 0xfff) return (SAER_Memory_get8(a) << 8) | SAER_Memory_get8(a + 1);
  return physGet16(MMU040.xlate(a, 0, 2));
}
function SAER_Memory_get32(a) {
  if (!glueMmu) return physGet32(a);
  if ((a & 0xfff) > 0xffc) return ((SAER_Memory_get16(a) << 16) | SAER_Memory_get16(a + 2)) >>> 0;
  return physGet32(MMU040.xlate(a, 0, 4));
}
function SAER_Memory_put8(a, v) { physPut8(glueMmu ? MMU040.xlate(a, 1, 1) : a, v); }
function SAER_Memory_put16(a, v) {
  if (!glueMmu) { physPut16(a, v); return; }
  if ((a & 0xfff) === 0xfff) { SAER_Memory_put8(a, v >> 8); SAER_Memory_put8(a + 1, v); return; }
  physPut16(MMU040.xlate(a, 1, 2), v);
}
function SAER_Memory_put32(a, v) {
  if (!glueMmu) { physPut32(a, v); return; }
  if ((a & 0xfff) > 0xffc) { SAER_Memory_put16(a, v >>> 16); SAER_Memory_put16(a + 2, v & 0xffff); return; }
  physPut32(MMU040.xlate(a, 1, 4), v);
}
// Instruction fetches (the MMU uses the instruction transparent translation registers).
function glueInst16(a) {
  if (!glueMmu) return physGet16(a);
  if ((a & 0xfff) === 0xfff) return (physGet8(MMU040.xlate(a, 2, 2)) << 8) | physGet8(MMU040.xlate(a + 1, 2, 2));
  return physGet16(MMU040.xlate(a, 2, 2));
}
function glueInst32(a) {
  if (!glueMmu) return physGet32(a);
  if ((a & 0xfff) > 0xffc) return ((glueInst16(a) << 16) | glueInst16(a + 2)) >>> 0;
  return physGet32(MMU040.xlate(a, 2, 4));
}
var SAER_Memory_getInst16 = glueInst16;
var SAER_Memory_getInst32 = glueInst32;

// The core fetches instructions through 64K "banks"; all of them point to the same decoder.
var SAER_Memory_banks = (() => {
  const bank = { getInst16: glueInst16, getInst32: glueInst32, name: 'mac', start: 0, check: () => true };
  const a = new Array(65536);
  for (let i = 0; i < 65536; i++) a[i] = bank;
  return a;
})();
var SAER_Memory_banktype = new Uint8Array(65536).fill(1);
var SAER_Memory_cachable = new Uint8Array(65536);
function SAER_Memory_getBank() { return SAER_Memory_banks[0]; }

/* ---- the SAER object: events (cycle counting) and m68k (interrupts, STOP, RESET) ---- */
var SAER_CPU_regs = null, SAER_CPU_setPC = null, SAER_CPU_getPC = null;
var SAER_CPU_exception = null, SAER_CPU_run_func = null, SAER_CPU_fill_prefetch = null;
var SAEV_CPU_cycles = 0;

// _CursorDeviceDispatch ($AADB) where the system has no Cursor Device Manager: it came with
// the 1992 ROMs (CrsrDev.a), System 7.5 adds it only for some of them, and the Mac II and
// Quadra 700 ROMs lack it. Doom II calls it without checking (error 12, unimplemented trap,
// on starting a game). While the trap table entry is still _Unimplemented's, the call runs
// here as a manager with no cursor devices: NextDevice gives NIL, NewDevice fails, the
// others do nothing. Pascal calling: the selector in D0, the arguments on the stack above
// the OSErr result.
const CDM_ARGS = [12, 12, 4, 6, 4, 4, 12, 6, 8, 8, 8, 4, 4, 4];   // bytes of arguments per selector
function glueCursorDevices(r) {
  const entry = n => SAER_Memory_get32(0xe00 + n * 4) >>> 0;
  if (entry(0x2db) !== entry(0x09f)) return false;     // a real one is installed
  const sel = r.d[0] & 0xffff;
  if (sel >= CDM_ARGS.length) return false;
  let err = 0;
  if (sel === 11 || sel === 12) {                       // NextDevice / NewDevice (VAR device)
    SAER_Memory_put32(SAER_Memory_get32(r.a[7] >>> 0), 0);
    if (sel === 12) err = -108;                          // memFullErr
  }
  r.a[7] = (r.a[7] + CDM_ARGS[sel]) >>> 0;
  SAER_Memory_put16(r.a[7] >>> 0, err & 0xffff);
  r.d[0] = err;
  SAER_CPU_setPC((r.instruction_pc + 2) >>> 0);
  r.opcode = 0x4e71;
  return true;
}

var SAER = {
  memory: { a3000_fakekick() { } },
  autoconf: { m68k_handle_trap() { } },
  gui: { data: {}, led() { } },
  // Called by the core with the cycles of the previous instruction (256 units per CPU clock).
  // In the run loop it comes after the opcode fetch and before the opcode runs: the place
  // where coprocessor (F-line) instructions are handed to an FPU emulator, if the machine
  // has one. A handled instruction becomes a NOP, with the PC already past it.
  events: {
    do_cycles(c) {
      CPUGLUE.bus.cycles(c >> 8);
      const r = SAER_CPU_regs;
      if (glueMmu) glueStartA.set(r.a);                    // see CPUGLUE.busError
      if (CPUGLUE.pendingFault) CPUGLUE.fixFaultFrame();
      // RTD #d (68010+): the core adds d to the PC instead of the stack pointer.
      if (r.opcode === 0x4e74 && SAEV_config.cpu.model >= SAEC_Config_CPU_Model_68010) {
        const pc = SAER_CPU_getPC(), sp = r.a[7] >>> 0;
        const d = (SAER_Memory_get16(pc) << 16) >> 16;
        r.a[7] = (sp + 4 + d) >>> 0;
        SAER_CPU_setPC(SAER_Memory_get32(sp));
        r.opcode = 0x4e71;
        return;
      }
      if (r.opcode === 0xaadb && SAEV_config.cpu.model >= SAEC_Config_CPU_Model_68020 && glueCursorDevices(r)) return;
      if (CPUGLUE.m040) {
        const op = r.opcode;
        if (op === 0x4e73) glueRte040(r);
        else if ((op >= 0xf400 && op < 0xf700) || op === 0x4e7a || op === 0x4e7b) { if (CPUGLUE.op040(r)) return; }
      }
      if (CPUGLUE.fpu && (r.opcode & 0xf000) === 0xf000) {
        if (CPUGLUE.declined === r.instruction_pc) { CPUGLUE.declined = -1; return; }   // its line-F exception
        if (CPUGLUE.fpu.execute(r.opcode, r.instruction_pc)) r.opcode = 0x4e71;
        else CPUGLUE.declined = r.instruction_pc;
      }
    }
  },
  m68k: {
    halted: 0, haltedBeforeReset: 0, stopped: false,
    // RESET reaches the peripherals; on the Mac that brings back the ROM overlay at 0, so
    // RAM code that runs RESET (Restart) vanishes under the PC. A real 68000 has already
    // prefetched the next instruction, normally JMP (An) to the ROM: run that jump (as UAE).
    cpureset() {
      const bus = CPUGLUE.bus, pc = SAER_CPU_getPC();
      const ins = bus.r16((pc & CPUGLUE.mask) >>> 0);
      bus.resetInstruction();
      if (bus.r16((pc & CPUGLUE.mask) >>> 0) === ins) return;
      if ((ins & 0xfff8) === 0x4ed0) SAER_CPU_setPC(SAER_CPU_regs.a[ins & 7]);
      else if (CPUGLUE.debug) console.warn('RESET: code vanished, next opcode ' + ins.toString(16));
    },
    cpu_halt(id) {
      if (this.halted) return;
      this.halted = id;
      SAER_CPU_regs.intmask = 7;
      SAEF_setSpcFlags(SAEC_spcflag_BRK);
      CPUGLUE.bus.halted(id);
    },
    m68k_setstopped() { this.stopped = true; SAEF_setSpcFlags(SAEC_spcflag_STOP); },
    m68k_resumestopped() { this.stopped = false; SAEF_clrSpcFlags(SAEC_spcflag_STOP); },
    doint() { SAEF_setSpcFlags(SAEC_spcflag_INT); },
    doint_trace(t) {
      SAEF_setSpcFlags(SAEC_spcflag_INT);
      if (t) SAEF_setSpcFlags(SAEC_spcflag_TRACE); else SAEF_clrSpcFlags(SAEC_spcflag_TRACE);
    },
    // Returns true to leave the run loop (end of a time slice).
    do_specialties() {
      if (this.halted) return true;
      if (SAEV_spcflags & SAEC_spcflag_DOTRACE) SAER_CPU_exception(9);
      // STOP: burn time until an interrupt arrives or the slice ends.
      while ((SAEV_spcflags & SAEC_spcflag_STOP) && !(SAEV_spcflags & SAEC_spcflag_BRK)) {
        CPUGLUE.bus.idle();
        if (SAEV_spcflags & (SAEC_spcflag_INT | SAEC_spcflag_DOINT)) {
          SAEF_clrSpcFlags(SAEC_spcflag_INT | SAEC_spcflag_DOINT);
          const lev = CPUGLUE.bus.intLevel();
          if (lev > SAER_CPU_regs.intmask || lev === 7) this.interrupt(lev);
        }
      }
      if (SAEV_spcflags & SAEC_spcflag_TRACE) {
        if (SAER_CPU_regs.t1) { SAEF_clrSpcFlags(SAEC_spcflag_TRACE); SAEF_setSpcFlags(SAEC_spcflag_DOTRACE); }
      }
      if (SAEV_spcflags & (SAEC_spcflag_INT | SAEC_spcflag_DOINT)) {
        SAEF_clrSpcFlags(SAEC_spcflag_INT | SAEC_spcflag_DOINT);
        const lev = CPUGLUE.bus.intLevel();
        if (lev > 0 && (lev > SAER_CPU_regs.intmask || lev === 7)) this.interrupt(lev);
      }
      if (SAEV_spcflags & SAEC_spcflag_BRK) { SAEF_clrSpcFlags(SAEC_spcflag_BRK); return true; }
      return false;
    },
    interrupt(lev) {
      this.stopped = false;
      SAEF_clrSpcFlags(SAEC_spcflag_STOP);
      SAER_CPU_exception(lev + 24);    // autovector: the bus returns 24 + level at $FFFFFx
      SAER_CPU_regs.intmask = lev;
      SAEF_setSpcFlags(SAEC_spcflag_INT);
    }
  }
};

// Public face of the CPU for the rest of the emulator.
var CPUGLUE = {
  debug: false,
  bus: null,          // set by the machine: { r8, r16, w8, w16, cycles, idle, intLevel, resetInstruction, halted }
  fpu: null,          // optional 68881: { execute(opcode, pc) -> true if handled }
  mask: 0xffffff,     // address lines
  declined: -1,
  // model: 68000 (Mac Plus, 24-bit addresses), 68020 (Mac II: full 32-bit addresses, which
  // its bus maps as the address map unit does in 24- or 32-bit mode) or 68040 (Quadra: the
  // core runs as a 68040 and the glue adds what it lacks, see op040 and MMU040).
  m040: false,
  init(bus, model) {
    this.bus = bus; glueBus = bus; glueRamTop = 0;
    this.fpu = null;
    SAEV_config.cpu.model = model || SAEC_Config_CPU_Model_68000;
    SAEV_config.cpu.addressSpace24 = SAEV_config.cpu.model < SAEC_Config_CPU_Model_68020;
    this.mask = SAEV_config.cpu.addressSpace24 ? 0xffffff : 0xffffffff;
    this.m040 = SAEV_config.cpu.model === SAEC_Config_CPU_Model_68040;
    glueMask = this.mask;
    MMU040.reset();
    SAER.cpu = new SAEO_CPU();
    const err = SAER.cpu.setup();
    if (err !== SAEE_None) throw new Error('68000 core setup failed: ' + err);
  },
  reset() {
    SAEV_spcflags = 0;
    SAER.m68k.halted = 0;
    SAER.m68k.stopped = false;
    this.pendingFault = null;
    MMU040.reset();
    SAER.cpu.reset(true);
  },
  // Run until the bus asks for a break (CPUGLUE.stop()).
  run() { SAER_CPU_run_func(); },
  stop() { SAEF_setSpcFlags(SAEC_spcflag_BRK); },
  irqChanged() { SAEF_setSpcFlags(SAEC_spcflag_INT); },
  regs() { return SAER_CPU_regs; },
  // The machine's RAM that the CPU reaches directly at addresses below top (top = 0: none,
  // e.g. while the ROM overlay covers address 0).
  setRam(ram, top) { glueRam = ram || glueRam; glueRamTop = ram ? Math.min(top, ram.length) : 0; },
  setPC(pc) { SAER_CPU_setPC(pc >>> 0); },
  // A bus error on the access in progress (empty NuBus slots): the core unwinds and takes
  // exception 2.
  // The 68040 restarts the faulted instruction from the start, with the address registers as
  // they were: the core has already done the (An)+ / -(An) updates of the accesses before the
  // fault, so put them back (with the MMU on, the glue keeps them at each instruction). Else
  // a page fault of virtual memory on "move.l (a0)+,(a1)+" copied the page shifted by 4.
  // Not for a fault on the opcode fetch itself: that comes before the glue has seen the new
  // instruction, and the registers are already right (restoring undid the previous one, e.g.
  // the push of a BSR into a page not in memory).
  busError(addr, read, size, atc, inst) {
    if (this.m040 && glueMmu && !(inst && (addr >>> 0) === (SAER_CPU_regs.instruction_pc >>> 0))) SAER_CPU_regs.a.set(glueStartA);
    if (SAEV_config.cpu.model >= SAEC_Config_CPU_Model_68020) this.pendingFault = { addr: addr >>> 0, read, size, atc, inst };
    SAER.cpu.exception2(addr, read ? 1 : 0, size, inst ? 6 : 5);
  },
  pendingFault: null,
  // The core stacks the 68020 long bus fault frame (format $B) with its special status word
  // one word too early and without DF. Handlers look at it (System 7's slot probing wants
  // DF and RW set, the fault address at +16, to resume at its own address), so put it right
  // when the handler starts: SSW at +10 = DF, RW for a read, size, function code.
  // A 68040 stacks its access error frame (format $7, 30 words) instead.
  fixFaultFrame() {
    const f = this.pendingFault, sp = SAER_CPU_regs.a[7] >>> 0;
    this.pendingFault = null;
    if ((SAER_Memory_get16(sp + 6) >> 12) !== 0xb) return;
    if (this.m040) { this.accessErrorFrame(f, sp); return; }
    const sr = SAER_Memory_get16(sp);
    const ssw = 0x100 | (f.read ? 0x40 : 0) | (f.size === 1 ? 0x10 : f.size === 2 ? 0x20 : 0) | ((sr & 0x2000) ? 5 : 1);
    SAER_Memory_put16(sp + 8, 0); SAER_Memory_put16(sp + 10, ssw);
    SAER_Memory_put16(sp + 12, 0); SAER_Memory_put16(sp + 14, 0);
    SAER_Memory_put32(sp + 16, f.addr);
  },
  // 68040 access error frame (format $7): replaces the core's 92-byte format $B frame with
  // the 60-byte one: SR, PC (of the faulting instruction: it restarts), $7008, effective
  // address, SSW, three write-back status words (none pending), fault address, then the
  // write-back and push data (zero). SSW: ATC for an MMU fault, RW for a read, size (01 byte,
  // 10 word, 00 long), transfer modifier (1/5 user/supervisor data, 2/6 program).
  accessErrorFrame(f, sp) {
    const sr = SAER_Memory_get16(sp), pc = SAER_Memory_get32(sp + 2), n = sp + 32;
    const ssw = (f.atc ? 0x400 : 0) | (f.read ? 0x100 : 0) | (f.size === 1 ? 0x20 : f.size === 2 ? 0x40 : 0) |
      ((sr & 0x2000) ? 4 : 0) | (f.inst ? 2 : 1);
    for (let i = 8; i < 60; i += 4) SAER_Memory_put32(n + i, 0);
    SAER_Memory_put16(n, sr); SAER_Memory_put32(n + 2, pc); SAER_Memory_put16(n + 6, 0x7008);
    SAER_Memory_put32(n + 8, f.addr); SAER_Memory_put16(n + 12, ssw); SAER_Memory_put32(n + 20, f.addr);
    SAER_CPU_regs.a[7] = n >>> 0;
  },
  // 68040 instructions the core does not know, run before the opcode (true = handled: the
  // opcode becomes a NOP with the PC past the instruction). Privileged ones in user mode take
  // the privilege violation exception (MOVEC is left to the core, which does the same).
  op040(r) {
    const op = r.opcode, pc = SAER_CPU_getPC();
    const reg = n => n < 8 ? r.d[n] >>> 0 : r.a[n - 8] >>> 0;
    const done = next => { SAER_CPU_setPC(next >>> 0); r.opcode = 0x4e71; return true; };
    // MOVEC with the 68040's cache and MMU registers.
    if ((op === 0x4e7a || op === 0x4e7b) && r.s) {
      const ext = SAER_Memory_get16(pc), cr = ext & 0xfff, n = ext >>> 12;
      if (!MMU040.hasReg(cr)) return false;
      if (op === 0x4e7b) MMU040.setReg(cr, reg(n));
      else { const v = MMU040.getReg(cr); if (n < 8) r.d[n] = v; else r.a[n - 8] = v; }
      return done(pc + 2);
    }
    if ((op & 0xf000) !== 0xf000) return false;
    // CINV, CPUSH, PFLUSH, PTEST are privileged: in user mode, privilege violation (not line F).
    // System 7.5 runs code in user mode when virtual memory is on, and its handler performs
    // them (FlushCache in the ROM does CPUSHA); a line F exception was "error type 10".
    if (!r.s && op < 0xf600) { SAER_CPU_exception(8); r.opcode = 0x4e71; return true; }
    if ((op & 0xff00) === 0xf400 && r.s) return done(pc);                // CINV, CPUSH: no caches here
    if ((op & 0xffe0) === 0xf500 && r.s) { MMU040.flush(); return done(pc); }   // PFLUSH
    if (((op & 0xfff8) === 0xf548 || (op & 0xfff8) === 0xf568) && r.s) {        // PTESTW, PTESTR (An)
      MMU040.ptest(r.a[op & 7] >>> 0, r.dfc, (op & 0x20) === 0);
      return done(pc);
    }
    // MOVE16: 16 aligned bytes. (Ax)+,(Ay)+ or between (Ay) and an absolute address.
    if ((op & 0xffe0) === 0xf600 || (op & 0xfff8) === 0xf620) {
      let src, dst, next;
      const ay = op & 7;
      if ((op & 0xfff8) === 0xf620) {
        const ext = SAER_Memory_get16(pc), by = (ext >> 12) & 7;
        src = r.a[ay] >>> 0; dst = r.a[by] >>> 0; next = pc + 2;
        r.a[ay] = (src + 16) >>> 0; if (by !== ay) r.a[by] = (dst + 16) >>> 0;
      } else {
        const abs = SAER_Memory_get32(pc), mode = (op >> 3) & 3, an = r.a[ay] >>> 0;
        next = pc + 4;
        if (mode & 1) { src = abs; dst = an; } else { src = an; dst = abs; }
        if (!(mode & 2)) r.a[ay] = (an + 16) >>> 0;
      }
      src &= ~15; dst &= ~15;
      const buf = [];
      for (let i = 0; i < 16; i += 4) buf.push(SAER_Memory_get32(src + i));
      for (let i = 0; i < 4; i++) SAER_Memory_put32(dst + i * 4, buf[i]);
      return done(next);
    }
    return false;
  },
  pc() { return SAER_CPU_getPC(); }
};

// RTE of the 68040's own frames: the core knows formats $0-$2, so a format $3 (floating point
// post-instruction), $4 (unimplemented floating point) or $7 (access error) frame becomes a
// format $0 frame at its end before the RTE runs. Pending write-backs of an access error are
// the handler's business, as on the real chip.
function glueRte040(r) {
  if (!r.s) return;
  const sp = r.a[7] >>> 0, fmt = SAER_Memory_get16(sp + 6) >>> 12;
  const extra = fmt === 3 ? 4 : fmt === 4 ? 8 : fmt === 7 ? 52 : 0;
  if (!extra) return;
  const sr = SAER_Memory_get16(sp), pc = SAER_Memory_get32(sp + 2), n = sp + extra;
  SAER_Memory_put16(n, sr); SAER_Memory_put32(n + 2, pc); SAER_Memory_put16(n + 6, SAER_Memory_get16(sp + 6) & 0xfff);
  r.a[7] = n >>> 0;
}

/* ---- 68040 MMU ---- */
// Translation control (TC: E = enable, P = 8K pages), root pointers (URP for user, SRP for
// supervisor accesses), transparent translation registers (ITT0/1 for instruction fetches,
// DTT0/1 for data: base and mask of address bits 31-24, S field, write protect) and MMUSR.
// Tables: root (7 bits of address) -> pointer (7 bits) -> page (6 bits for 4K pages, 5 for
// 8K); descriptors resident when bit 1 is set (page: bits 1-0 = 01/11, 10 = indirect), W
// (bit 2) write protects, S (bit 7) supervisor only; the walk sets U (bit 3) and, on a
// write, M (bit 4). Translations are cached per 4K page in six contexts (user/supervisor x
// read/write/fetch) until PFLUSH or a write to an MMU register; a fault is an access error.
var MMU040 = (() => {
  const R = { tc: 0, itt0: 0, itt1: 0, dtt0: 0, dtt1: 0, mmusr: 0, urp: 0, srp: 0, cacr: 0 };
  const REGS = { 0x002: 'cacr', 0x003: 'tc', 0x004: 'itt0', 0x005: 'itt1', 0x006: 'dtt0', 0x007: 'dtt1', 0x805: 'mmusr', 0x806: 'urp', 0x807: 'srp' };
  const N = 4096, tag = new Int32Array(6 * N).fill(-1), val = new Int32Array(6 * N);
  let walkFault = 0;                   // 0 ok, 1 invalid, 2 write protected, 3 supervisor only

  function flush() { tag.fill(-1); }
  function update() { glueMmu = CPUGLUE.m040 && (R.tc & 0x8000) !== 0; flush(); }

  function ttMatch(tt, a, sup) {
    if (!(tt & 0x8000)) return false;
    const s = (tt >> 13) & 3;
    if (s === 0 && sup) return false;
    if (s === 1 && !sup) return false;
    return (((a >>> 24) ^ (tt >>> 24)) & ~(tt >>> 16) & 0xff) === 0;
  }
  // Physical address for a, or -1 with walkFault set. Also fills MMUSR's fields in `sr`.
  const sr = { v: 0 };
  function walk(a, sup, write, inst, touch) {
    walkFault = 0;
    const t0 = inst ? R.itt0 : R.dtt0, t1 = inst ? R.itt1 : R.dtt1;
    const tt = ttMatch(t0, a, sup) ? t0 : ttMatch(t1, a, sup) ? t1 : 0;
    if (tt) {
      sr.v = 3 | (tt & 4);
      if (write && (tt & 4)) { walkFault = 2; return -1; }
      return a >>> 0;
    }
    if (!(R.tc & 0x8000)) { sr.v = 0; return a >>> 0; }
    const big = (R.tc & 0x4000) !== 0;
    let wp = 0;
    const rAddr = ((sup ? R.srp : R.urp) & 0xfffffe00) + (a >>> 25) * 4;
    const rd = physGet32(rAddr);
    if (!(rd & 2)) { walkFault = 1; sr.v = 0; return -1; }
    if (touch && !(rd & 8)) physPut32(rAddr, rd | 8);
    wp |= rd & 4;
    const pAddr = ((rd & 0xfffffe00) >>> 0) + ((a >>> 18) & 0x7f) * 4;
    const pd = physGet32(pAddr);
    if (!(pd & 2)) { walkFault = 1; sr.v = 0; return -1; }
    if (touch && !(pd & 8)) physPut32(pAddr, pd | 8);
    wp |= pd & 4;
    let gAddr = big ? ((pd & 0xffffff80) >>> 0) + ((a >>> 13) & 0x1f) * 4 : ((pd & 0xffffff00) >>> 0) + ((a >>> 12) & 0x3f) * 4;
    let pg = physGet32(gAddr);
    if ((pg & 3) === 2) { gAddr = (pg & 0xfffffffc) >>> 0; pg = physGet32(gAddr); if ((pg & 3) === 2) pg = 0; }
    if (!(pg & 3)) { walkFault = 1; sr.v = 0; return -1; }
    wp |= pg & 4;
    if ((pg & 0x80) && !sup) { walkFault = 3; sr.v = 0; return -1; }
    if (write && wp) { walkFault = 2; }
    if (touch && !walkFault) {
      const upd = pg | 8 | (write ? 0x10 : 0);
      if (upd !== pg) { physPut32(gAddr, upd); pg = upd; }
    }
    const pmask = big ? 0x1fff : 0xfff;
    const phys = ((pg & ~pmask) | (a & pmask)) >>> 0;
    sr.v = ((phys & 0xfffff000) | (pg & 0x7f0) | wp | 1) >>> 0;
    return walkFault ? -1 : phys;
  }

  // kind: 0 read, 1 write, 2 instruction fetch; size in bytes (for the fault frame).
  function xlate(a, kind, size) {
    a >>>= 0;
    const sup = SAER_CPU_regs.s, page = a >>> 12, i = ((sup ? 3 : 0) + kind) * N + (page & (N - 1));
    if (tag[i] === page) return (val[i] | (a & 0xfff)) >>> 0;
    const p = walk(a, sup, kind === 1, kind === 2, true);
    if (p < 0) {
      CPUGLUE.busError(a, kind !== 1, size, true, kind === 2);
      return 0;
    }
    tag[i] = page; val[i] = p & ~0xfff;
    return p;
  }

  return {
    xlate, flush,
    hasReg: cr => REGS[cr] !== undefined,
    getReg: cr => R[REGS[cr]] >>> 0,
    setReg(cr, v) {
      const k = REGS[cr];
      if (k === 'cacr') v &= 0x80008000;
      else if (k === 'tc') v &= 0xc000;
      else if (k === 'urp' || k === 'srp') v &= 0xfffffe00;
      else if (k !== 'mmusr') v &= 0xffffe364;
      R[k] = v >>> 0;
      if (k !== 'cacr' && k !== 'mmusr') update();
    },
    // PTEST: the translation of a for function code fc (bit 2 = supervisor, 2 = program).
    ptest(a, fc, write) {
      walk(a, (fc & 4) !== 0, write, (fc & 3) === 2, false);
      R.mmusr = walkFault === 1 || walkFault === 3 ? 0 : sr.v;
    },
    reset() { for (const k in R) R[k] = 0; glueMmu = false; flush(); },
    regs: R
  };
})();

if (typeof module !== 'undefined') module.exports = CPUGLUE;
