// The 68k CPU as WebAssembly: Musashi (wasm/musashi, MIT) with a page map, bus errors, the
// 68030's and 68040's MMUs and the other additions in wasm/cpu.c, built by tools/build-wasm.js
// into js/cpu-wasm-bin.js. 68000 (Mac Plus), 68020 (Mac II), 68030 (SE/30), 68040 (Quadras).
// Same face as CPUGLUE for the machines, plus:
//   available()        false if WebAssembly is missing or the module does not load (then: SAE)
//   newMachine()       there is one core, so one machine: frees the arrays of the previous one
//                      (call it before the first alloc of a new machine)
//   alloc(size)        a Uint8Array in the WebAssembly memory (RAM, ROM: what the core reaches directly)
//   map(start, end, r, w, opts)   addresses [start, end) read from r and written to w (arrays
//                      from alloc, at least 64 KB), or through the bus if null. opts.period: the
//                      array repeats every period bytes (default its length; past the length:
//                      the bus); opts.mode24: the map of 24-bit addresses (see mode24)
//   mode24(on)         addresses go through the 24-bit map, top byte ignored (68000; the Mac
//                      II's address map unit in 24-bit mode), or the 32-bit one
//   rd8/16/32, wr8/16/32   memory as the program sees it (through the 68030/68040 MMU)
//   dsp                the AT&T DSP3210 of the Quadra AVs (wasm/dsp3210.c): init(ram, hooks)
//                      with the RAM array (DRAM at 0) and { read(a, size), write(a, v, size)
//                      for the host I/O, bio(v), iack(pin, state) }; reset(), ir(pin, on),
//                      run(clocks) -> clocks left (0 or less), get(i) (0 PC, 1 halted, 2 waiti)
// The core runs until the machine's next event (bus.untilEvent()); before each bus access it
// hands over the cycles run so far, so the machine's clock is exact at every I/O access.
// A machine reports a bus error with busError() during an access (empty slots).
'use strict';

var CPUWASM = (() => {
  const TYPES = { 68000: 1, 68010: 2, 68020: 4, 68030: 6, 68040: 9 };
  let ex = null, bus = null, regsView = null;
  let brk = false, running = false, irqDirty = true, level = -1, synced = 0;
  let owned = [], failed = false;
  const nop = () => 0;
  let dspHooks = { read: nop, write: nop, bio: nop, iack: nop };

  const sync = ran => { if (ran > synced) { const c = ran - synced; synced = ran; bus.cycles(c); } };
  const imports = {
    env: {
      r8(a, ran) { sync(ran); return bus.r8(a >>> 0); },
      r16(a, ran) { sync(ran); return bus.r16(a >>> 0); },
      r32(a, ran) {
        sync(ran); a >>>= 0;
        return bus.r32 ? bus.r32(a) : (bus.r16(a) << 16) | bus.r16(((a + 2) & self.mask) >>> 0);
      },
      w8(a, v, ran) { sync(ran); bus.w8(a >>> 0, v); },
      w16(a, v, ran) { sync(ran); bus.w16(a >>> 0, v); },
      w32(a, v, ran) {
        sync(ran); a >>>= 0; v >>>= 0;
        if (bus.w32) bus.w32(a, v); else { bus.w16(a, v >>> 16); bus.w16(((a + 2) & self.mask) >>> 0, v & 0xffff); }
      },
      reset(ran) { sync(ran); bus.resetInstruction(); },
      // Coprocessor 1 (FPU) instructions: 1 = done (the FPU has set the PC), 0 = line F exception.
      fline(op, pc, ran) { sync(ran); return self.fpu && self.fpu.execute(op, pc >>> 0) ? 1 : 0; },
      // The DSP3210 (Quadra AVs): host I/O through its alias, BIO output, IACK pins.
      dsp_rd(a, size) { return dspHooks.read(a >>> 0, size) >>> 0; },
      dsp_wr(a, v, size) { dspHooks.write(a >>> 0, v >>> 0, size); },
      dsp_bio(v) { dspHooks.bio(v); },
      dsp_iack(pin, state) { dspHooks.iack(pin, state); }
    },
    wasi_snapshot_preview1: {
      proc_exit(c) { throw new Error('68k core exit ' + c); },
      fd_close: () => 0, fd_seek: () => 0,
      fd_write: () => 0
    }
  };

  function load() {
    if (ex || failed) return;
    const bin = typeof Buffer !== 'undefined' ? Buffer.from(CPU_WASM_BIN, 'base64')
      : Uint8Array.from(atob(CPU_WASM_BIN), c => c.charCodeAt(0));
    try {
      ex = new WebAssembly.Instance(new WebAssembly.Module(bin), imports).exports;
      ex._initialize();
      // D0-D7 and A0-A7 as the core keeps them (the memory never grows: the views stay valid).
      const p = ex.cpu_regs();
      regsView = {
        d: new Uint32Array(ex.memory.buffer, p, 8),
        a: new Uint32Array(ex.memory.buffer, p + 32, 8),
        get sr() { return ex.cpu_get(17); },
        get intmask() { return (ex.cpu_get(17) >> 8) & 7; },
        get s() { return (ex.cpu_get(17) >> 13) & 1; },
        get dfc() { return ex.cpu_get(23); }
      };
    } catch (e) { failed = true; ex = null; console.warn('WebAssembly 68k core unavailable, using SAE:', e); }
  }

  const self = {
    debug: false,
    bus: null,
    fpu: null,
    mask: 0xffffff,
    m040: false,
    wasm: true,
    available() { if (typeof WebAssembly === 'undefined' || typeof CPU_WASM_BIN === 'undefined') return false; load(); return !!ex; },
    init(b, model) {
      load();
      bus = self.bus = b;
      model = model || 68000;
      self.fpu = null;
      ex.cpu_init(TYPES[model], model >= 68020 ? 1 : 0);
      self.mask = model < 68020 ? 0xffffff : 0xffffffff;
      self.m040 = model === 68040;
      ex.cpu_map(0, 0xffff, 0, 0, 1, 3);
      ex.cpu_map(0, 0xff, 0, 0, 1, 7);
    },
    newMachine() { load(); owned.forEach(p => ex.cpu_free(p)); owned = []; },
    alloc(size) {
      load();
      const p = ex.cpu_alloc(size);
      if (!p) throw new Error('68k core: out of memory');
      owned.push(p);
      return new Uint8Array(ex.memory.buffer, p, size);
    },
    map(start, end, r, w, opts) {
      const m24 = !!(opts && opts.mode24);
      const first = (m24 ? start & 0xffffff : start) >>> 16, last = (((m24 ? (end - 1) & 0xffffff : end - 1)) >>> 0) >>> 16;
      const put = (arr, flags) => {
        if (arr && (arr.buffer !== ex.memory.buffer || arr.length < 0x10000)) throw new Error('map: not WebAssembly memory');
        const size = arr ? arr.length : 0;
        ex.cpu_map(first, last, arr ? arr.byteOffset : 0, size, (opts && opts.period) || size || 1, flags | (m24 ? 4 : 0));
      };
      if (r === w) put(r, 3); else { put(r, 1); put(w, 2); }
    },
    mode24(on) { ex.cpu_mode24(on ? 1 : 0); },
    reset() { level = -1; irqDirty = true; brk = false; ex.cpu_reset(); },
    // Run until the bus asks for a break (stop()).
    run() {
      brk = false;
      while (!brk) {
        if (irqDirty) {
          irqDirty = false;
          const l = bus.intLevel();
          if (l !== level) { level = l; ex.cpu_irq(l); }
        }
        let n = bus.untilEvent();
        if (!(n >= 1)) n = 1;
        if (n > 1e8) n = 1e8;
        synced = 0; running = true;
        const used = ex.cpu_execute(n);
        running = false;
        sync(used);
        if (ex.cpu_halted()) { bus.halted(1); break; }      // double bus fault
      }
    },
    stop() { brk = true; if (running) ex.cpu_end(); },
    irqChanged() { irqDirty = true; if (running) ex.cpu_end(); },
    busError(addr, read, size) { ex.cpu_fault(addr >>> 0, read ? 1 : 0, size || 1); },
    regs() { return regsView; },
    setRam() { },
    setPC(pc) { ex.cpu_set(16, pc >>> 0); },
    pc() { return ex.cpu_get(16) >>> 0; },
    rd8: a => ex.cpu_rd8(a >>> 0), rd16: a => ex.cpu_rd16(a >>> 0), rd32: a => ex.cpu_rd32(a >>> 0) >>> 0,
    dsp: {
      init(ram, hooks) { dspHooks = hooks; ex.dsp_ram(ram.byteOffset, ram.length); },
      reset() { ex.dsp_reset(); },
      ir(pin, on) { ex.dsp_ir(pin, on ? 1 : 0); },
      run: cki => ex.dsp_run(cki),
      get: i => ex.dsp_get(i) >>> 0,
      // debugging: record the address and word of the next max instructions into a Uint32Array
      trace(max) { const p = ex.cpu_alloc(max * 8); ex.dsp_trace(p, max); return () => new Uint32Array(ex.memory.buffer, p, ex.dsp_traced() * 2); }
    },
    wr8: (a, v) => ex.cpu_wr8(a >>> 0, v & 0xff), wr16: (a, v) => ex.cpu_wr16(a >>> 0, v & 0xffff), wr32: (a, v) => ex.cpu_wr32(a >>> 0, v >>> 0)
  };
  return self;
})();

if (typeof module !== 'undefined') module.exports = CPUWASM;
