// Musashi 68k core in WebAssembly, with a page map for fast memory and what the Macs need
// beyond Musashi (the same additions as js/cpu-glue.js makes to SAE):
// - Page map: memory is split into 64 KB pages. A page that is plain memory (RAM, ROM) points
//   at its bytes in the WebAssembly memory and the core reaches it directly; any other page
//   (I/O, slots, empty) goes to the machine in JavaScript through the imported functions.
//   Reads and writes have separate maps. Two sets of maps: 32-bit addresses, and 24-bit ones
//   (68000, and the Mac II's address map unit in 24-bit mode: the top byte is ignored).
//   Before each call to JavaScript the core passes the cycles run so far in this time slice,
//   so the machine's clock is exact at every I/O access.
// - Bus errors: JavaScript reports one with cpu_fault() during an access; when the access
//   returns the core takes it: 68020 long bus fault frame (format $B, SSW with DF, RW, size,
//   function code), 68040 access error frame (format $7). The instruction restarts with the
//   registers it started with (Musashi keeps them).
// - RTE of the frames Musashi does not know ($3, $4, $7, $A, $B): they become a format $0
//   frame at their end.
// - 68040 MMU (transparent translation registers, 3-level tables, 4K/8K pages, U/M bits,
//   a translation cache per 4K page), MOVEC with its registers and CACR, CINV/CPUSH (no
//   caches: nothing), PFLUSH, PTEST, MOVE16; privileged ones in user mode: privilege violation.
// - 68030 MMU (Macs with a 68030 use it for 24-bit mode): TC, CRP, SRP, TT0/TT1, MMUSR;
//   tables of up to four levels with short and long descriptors, early termination, indirect
//   descriptors, limits, WP/S, U and M bits; PMOVE, PFLUSH, PLOAD, PTEST (coprocessor 0).
//   Musashi's own PMMU is left off (it has no faults, transparent registers or PTEST).
// - Line F instructions of coprocessor 1 go to the FPU in JavaScript (js/fpu.js).
// - _CursorDeviceDispatch ($AADB) where the system has none (see js/cpu-glue.js).
// - Cycles: the 68000 table for every model (as SAE counts), which the machines scale.
#include <stdlib.h>
#include <string.h>
#include "musashi/m68kcpu.c"
#include "musashi/m68kops.c"
#include "musashi/softfloat/softfloat.c"

#define IMPORT(name) __attribute__((import_module("env"), import_name(#name)))
IMPORT(r8)  unsigned js_r8(unsigned a, int ran);
IMPORT(r16) unsigned js_r16(unsigned a, int ran);
IMPORT(r32) unsigned js_r32(unsigned a, int ran);
IMPORT(w8)  void js_w8(unsigned a, unsigned v, int ran);
IMPORT(w16) void js_w16(unsigned a, unsigned v, int ran);
IMPORT(w32) void js_w32(unsigned a, unsigned v, int ran);
IMPORT(reset) void js_reset_instr(int ran);
IMPORT(fline) int js_fline(unsigned op, unsigned pc, int ran);

#define EXPORT __attribute__((used, visibility("default")))
#define RAN() (m68ki_initial_cycles - GET_CYCLES())

static void bus_error(uint32_t addr, int read, int size, int atc, int inst);

/* ---- physical memory: page maps ---- */
static uint32_t rmap[65536], wmap[65536], rmap24[256], wmap24[256];   // page base, 0 = JavaScript
static uint32_t *rcur = rmap, *wcur = wmap, amask = 0xffffffff;
static int fault, faultRead, faultSize;
static uint32_t faultAddr;

static inline uint32_t be16(const uint8_t *p) { return (p[0] << 8) | p[1]; }
static inline uint32_t be32(const uint8_t *p) { return ((uint32_t)p[0] << 24) | (p[1] << 16) | (p[2] << 8) | p[3]; }
static inline void faulted(void) { if (fault) { fault = 0; bus_error(faultAddr, faultRead, faultSize, 0, 0); } }

static uint32_t p_r8(uint32_t a) {
  a &= amask;
  uint32_t b = rcur[a >> 16];
  if (b) return ((uint8_t *)b)[a & 0xffff];
  uint32_t v = js_r8(a, RAN()); faulted(); return v;
}
static uint32_t p_r16(uint32_t a) {
  a &= amask;
  uint32_t b = rcur[a >> 16];
  if (b && (a & 0xffff) != 0xffff) return be16((uint8_t *)b + (a & 0xffff));
  if (b) return (p_r8(a) << 8) | p_r8(a + 1);
  uint32_t v = js_r16(a, RAN()); faulted(); return v;
}
static uint32_t p_r32(uint32_t a) {
  a &= amask;
  uint32_t b = rcur[a >> 16];
  if (b && (a & 0xffff) <= 0xfffc) return be32((uint8_t *)b + (a & 0xffff));
  if (b) return (p_r16(a) << 16) | p_r16(a + 2);
  uint32_t v = js_r32(a, RAN()); faulted(); return v;
}
static void p_w8(uint32_t a, uint32_t v) {
  a &= amask;
  uint32_t b = wcur[a >> 16];
  if (b) { ((uint8_t *)b)[a & 0xffff] = v; return; }
  js_w8(a, v & 0xff, RAN()); faulted();
}
static void p_w16(uint32_t a, uint32_t v) {
  a &= amask;
  uint32_t b = wcur[a >> 16];
  if (b && (a & 0xffff) != 0xffff) { uint8_t *p = (uint8_t *)b + (a & 0xffff); p[0] = v >> 8; p[1] = v; return; }
  if (b) { p_w8(a, v >> 8); p_w8(a + 1, v); return; }
  js_w16(a, v & 0xffff, RAN()); faulted();
}
static void p_w32(uint32_t a, uint32_t v) {
  a &= amask;
  uint32_t b = wcur[a >> 16];
  if (b && (a & 0xffff) <= 0xfffc) { uint8_t *p = (uint8_t *)b + (a & 0xffff); p[0] = v >> 24; p[1] = v >> 16; p[2] = v >> 8; p[3] = v; return; }
  if (b) { p_w16(a, v >> 16); p_w16(a + 2, v & 0xffff); return; }
  js_w32(a, v, RAN()); faulted();
}

/* ---- 68040 MMU ---- */
// Same as MMU040 in js/cpu-glue.js: see there.
static struct { uint32_t tc, itt0, itt1, dtt0, dtt1, mmusr, urp, srp, cacr; } M;
static int is040, is030, mmuOn, walkFault, mmuCache = 1;
static int64_t mmu_walk030(uint32_t a, int sup, int write, int inst, int touch);
static struct { uint32_t tc, crph, crpl, srph, srpl, tt0, tt1, mmusr; } M3;
#define NTC 4096
static int32_t tag[6 * NTC];
static uint32_t val[6 * NTC];
static uint32_t walkSr;

static void mmu_flush(void) { for (int i = 0; i < 6 * NTC; i++) tag[i] = -1; }
static void mmu_update(void) {
  if (is030) {
    mmuOn = ((M3.tc | M3.tt0 << 16 | M3.tt1 << 16) & 0x80000000) != 0;
    mmuCache = ((M3.tc >> 20) & 15) >= 12;                // pages of 4K or more
  } else { mmuOn = is040 && (M.tc & 0x8000) != 0; mmuCache = 1; }
  mmu_flush();
}

static int tt_match(uint32_t tt, uint32_t a, int sup) {
  if (!(tt & 0x8000)) return 0;
  uint32_t s = (tt >> 13) & 3;
  if (s == 0 && sup) return 0;
  if (s == 1 && !sup) return 0;
  return (((a >> 24) ^ (tt >> 24)) & ~(tt >> 16) & 0xff) == 0;
}
// Physical address of a, or -1 with walkFault set (1 invalid, 2 write protected, 3 supervisor
// only); walkSr gets MMUSR's fields.
static int64_t mmu_walk(uint32_t a, int sup, int write, int inst, int touch) {
  walkFault = 0;
  uint32_t t0 = inst ? M.itt0 : M.dtt0, t1 = inst ? M.itt1 : M.dtt1;
  uint32_t tt = tt_match(t0, a, sup) ? t0 : tt_match(t1, a, sup) ? t1 : 0;
  if (tt) {
    walkSr = 3 | (tt & 4);
    if (write && (tt & 4)) { walkFault = 2; return -1; }
    return a;
  }
  if (!(M.tc & 0x8000)) { walkSr = 0; return a; }
  int big = (M.tc & 0x4000) != 0;
  uint32_t wp = 0;
  uint32_t rAddr = ((sup ? M.srp : M.urp) & 0xfffffe00) + (a >> 25) * 4;
  uint32_t rd = p_r32(rAddr);
  if (!(rd & 2)) { walkFault = 1; walkSr = 0; return -1; }
  if (touch && !(rd & 8)) p_w32(rAddr, rd | 8);
  wp |= rd & 4;
  uint32_t pAddr = (rd & 0xfffffe00) + ((a >> 18) & 0x7f) * 4;
  uint32_t pd = p_r32(pAddr);
  if (!(pd & 2)) { walkFault = 1; walkSr = 0; return -1; }
  if (touch && !(pd & 8)) p_w32(pAddr, pd | 8);
  wp |= pd & 4;
  uint32_t gAddr = big ? (pd & 0xffffff80) + ((a >> 13) & 0x1f) * 4 : (pd & 0xffffff00) + ((a >> 12) & 0x3f) * 4;
  uint32_t pg = p_r32(gAddr);
  if ((pg & 3) == 2) { gAddr = pg & 0xfffffffc; pg = p_r32(gAddr); if ((pg & 3) == 2) pg = 0; }
  if (!(pg & 3)) { walkFault = 1; walkSr = 0; return -1; }
  wp |= pg & 4;
  if ((pg & 0x80) && !sup) { walkFault = 3; walkSr = 0; return -1; }
  if (write && wp) walkFault = 2;
  if (touch && !walkFault) {
    uint32_t upd = pg | 8 | (write ? 0x10 : 0);
    if (upd != pg) { p_w32(gAddr, upd); pg = upd; }
  }
  uint32_t pmask = big ? 0x1fff : 0xfff;
  uint32_t phys = (pg & ~pmask) | (a & pmask);
  walkSr = (phys & 0xfffff000) | (pg & 0x7f0) | wp | 1;
  return walkFault ? -1 : phys;
}
// kind: 0 read, 1 write, 2 instruction fetch; size in bytes (for the fault frame).
// The table walk is kept out of line, the cache lookup in line (it is in every memory access
// of the core while the MMU is on).
__attribute__((noinline)) static uint32_t mmu_miss(uint32_t a, int kind, int size, int sup, uint32_t page, int i);
static inline uint32_t mmu_xlate(uint32_t a, int kind, int size) {
  int sup = FLAG_S != 0;
  uint32_t page = a >> 12;
  int i = ((sup ? 3 : 0) + kind) * NTC + (page & (NTC - 1));
  if (tag[i] == (int32_t)page) return val[i] | (a & 0xfff);
  return mmu_miss(a, kind, size, sup, page, i);
}
static uint32_t mmu_miss(uint32_t a, int kind, int size, int sup, uint32_t page, int i) {
  int64_t p = is030 ? mmu_walk030(a, sup, kind == 1, kind == 2, 1) : mmu_walk(a, sup, kind == 1, kind == 2, 1);
  if (p < 0) { bus_error(a, kind != 1, size, 1, kind == 2); return 0; }
  if (mmuCache) { tag[i] = page; val[i] = (uint32_t)p & ~0xfff; }
  return (uint32_t)p;
}
static int mmu_reg(unsigned cr) { return cr == 2 || (cr >= 3 && cr <= 7) || (cr >= 0x805 && cr <= 0x807); }
static uint32_t *mmu_regp(unsigned cr) {
  switch (cr) {
    case 2: return &M.cacr; case 3: return &M.tc; case 4: return &M.itt0; case 5: return &M.itt1;
    case 6: return &M.dtt0; case 7: return &M.dtt1; case 0x805: return &M.mmusr; case 0x806: return &M.urp;
    default: return &M.srp;
  }
}
static void mmu_set(unsigned cr, uint32_t v) {
  if (cr == 2) v &= 0x80008000;
  else if (cr == 3) v &= 0xc000;
  else if (cr == 0x806 || cr == 0x807) v &= 0xfffffe00;
  else if (cr != 0x805) v &= 0xffffe364;
  *mmu_regp(cr) = v;
  if (cr != 2 && cr != 0x805) mmu_update();
}

/* ---- 68030 MMU ---- */
// TC: E (31), SRE (25), FCL (24, not done), PS (23-20), IS (19-16), TIA-TID (15-0).
// MMUSR after a walk: B 15, L 14, S 13, W 11, I 10, M 9, T 6, N (levels) 2-0.
static uint32_t lastDesc;
static int tt030(uint32_t tt, uint32_t a, int fc, int write) {
  if (!(tt & 0x8000)) return 0;
  if ((((a >> 24) ^ (tt >> 24)) & ~(tt >> 16) & 0xff) != 0) return 0;
  if ((((uint32_t)fc ^ (tt >> 4)) & ~tt & 7) != 0) return 0;
  return (tt & 0x100) || ((tt >> 9) & 1) == (uint32_t)!write;         // RWM, or R/W matches
}
static int64_t mmu_walk030(uint32_t a, int sup, int write, int inst, int touch) {
  walkFault = 0; M3.mmusr = 0;
  int fc = (sup ? 4 : 0) | (inst ? 2 : 1);
  if (tt030(M3.tt0, a, fc, write) || tt030(M3.tt1, a, fc, write)) { M3.mmusr = 0x40; return a; }
  uint32_t tc = M3.tc;
  if (!(tc & 0x80000000)) return a;
  int srp = sup && (tc & 0x02000000);
  uint32_t hi = srp ? M3.srph : M3.crph, lo = srp ? M3.srpl : M3.crpl;
  if ((hi & 3) == 1) return a;                                         // root: no tables
  if ((hi & 3) == 0) { walkFault = 1; M3.mmusr = 0x400; return -1; }
  int ti[5] = { (tc >> 12) & 15, (tc >> 8) & 15, (tc >> 4) & 15, tc & 15, 0 };
  int shift = (tc >> 16) & 15, size = (hi & 3) == 3 ? 8 : 4, lim = 1, wp = 0, sv = 0;
  uint32_t lu = hi >> 31, limit = (hi >> 16) & 0x7fff, table = lo & 0xfffffff0;
  for (int level = 0; level < 4 && ti[level]; level++) {
    uint32_t idx = (uint32_t)(a << shift) >> (32 - ti[level]);
    shift += ti[level];
    if (lim && (lu ? idx < limit : idx > limit)) { walkFault = 1; M3.mmusr = 0x4400 | level; return -1; }
    uint32_t da = table + idx * size, d0 = p_r32(da), d1 = size == 8 ? p_r32(da + 4) : 0;
    lastDesc = da;
    int last = level == 3 || !ti[level + 1];
    if ((d0 & 3) >= 2 && last) {                                       // indirect: DT = the page descriptor's size
      da = (size == 8 ? d1 : d0) & 0xfffffffc;
      size = (d0 & 3) == 3 ? 8 : 4;
      d0 = p_r32(da); d1 = size == 8 ? p_r32(da + 4) : 0;
      lastDesc = da;
      if ((d0 & 3) != 1) { walkFault = 1; M3.mmusr = 0x400 | (level + 1); return -1; }
    }
    if ((d0 & 3) == 0) { walkFault = 1; M3.mmusr = 0x400 | (level + 1); return -1; }
    wp |= d0 & 4;
    if (size == 8) sv |= d0 & 0x100;
    if ((d0 & 3) == 1) {                                               // page (or early termination)
      int fault = sv && !sup ? 3 : write && wp ? 2 : 0;
      if (touch && !fault) {
        uint32_t upd = d0 | 8 | (write ? 0x10 : 0);
        if (upd != d0) { p_w32(da, upd); d0 = upd; }
      }
      uint32_t mask = shift >= 32 ? 0 : 0xffffffffu >> shift;
      uint32_t phys = (((size == 8 ? d1 : d0) & 0xffffff00) & ~mask) | (a & mask);
      M3.mmusr = (sv && !sup ? 0x2000 : 0) | (wp ? 0x800 : 0) | ((d0 & 0x10) ? 0x200 : 0) | (level + 1);
      if (fault) { walkFault = fault; return -1; }
      return phys;
    }
    if (touch && !(d0 & 8)) p_w32(da, d0 | 8);                        // table: used
    table = (size == 8 ? d1 : d0) & 0xfffffff0;
    lim = size == 8; lu = d0 >> 31; limit = (d0 >> 16) & 0x7fff;
    size = (d0 & 3) == 3 ? 8 : 4;
  }
  walkFault = 1; M3.mmusr = 0x400;                                     // tables end without a page
  return -1;
}

/* ---- the core's memory interface ---- */
// Data accesses that cross a 4K page are split (each part translated on its own).
unsigned m68k_read_memory_8(unsigned a) { return p_r8(mmuOn ? mmu_xlate(a, 0, 1) : a); }
unsigned m68k_read_memory_16(unsigned a) {
  if (!mmuOn) return p_r16(a);
  if ((a & 0xfff) == 0xfff) return (m68k_read_memory_8(a) << 8) | m68k_read_memory_8(a + 1);
  return p_r16(mmu_xlate(a, 0, 2));
}
unsigned m68k_read_memory_32(unsigned a) {
  if (!mmuOn) return p_r32(a);
  if ((a & 0xfff) > 0xffc) return (m68k_read_memory_16(a) << 16) | m68k_read_memory_16(a + 2);
  return p_r32(mmu_xlate(a, 0, 4));
}
void m68k_write_memory_8(unsigned a, unsigned v) { p_w8(mmuOn ? mmu_xlate(a, 1, 1) : a, v); }
void m68k_write_memory_16(unsigned a, unsigned v) {
  if (!mmuOn) { p_w16(a, v); return; }
  if ((a & 0xfff) == 0xfff) { m68k_write_memory_8(a, v >> 8); m68k_write_memory_8(a + 1, v); return; }
  p_w16(mmu_xlate(a, 1, 2), v);
}
void m68k_write_memory_32(unsigned a, unsigned v) {
  if (!mmuOn) { p_w32(a, v); return; }
  if ((a & 0xfff) > 0xffc) { m68k_write_memory_16(a, v >> 16); m68k_write_memory_16(a + 2, v & 0xffff); return; }
  p_w32(mmu_xlate(a, 1, 4), v);
}
// Instruction fetches (the MMU uses the instruction transparent translation registers).
unsigned m68k_read_immediate_16(unsigned a) {
  if (!mmuOn) return p_r16(a);
  if ((a & 0xfff) == 0xfff) return (p_r8(mmu_xlate(a, 2, 2)) << 8) | p_r8(mmu_xlate(a + 1, 2, 2));
  return p_r16(mmu_xlate(a, 2, 2));
}
unsigned m68k_read_immediate_32(unsigned a) {
  if (!mmuOn) return p_r32(a);
  if ((a & 0xfff) > 0xffc) return (m68k_read_immediate_16(a) << 16) | m68k_read_immediate_16(a + 2);
  return p_r32(mmu_xlate(a, 2, 4));
}
// PC-relative operands are data reads here, as SAE (and js/cpu-glue.js) does them.
unsigned m68k_read_pcrelative_8(unsigned a) { return m68k_read_memory_8(a); }
unsigned m68k_read_pcrelative_16(unsigned a) { return m68k_read_memory_16(a); }
unsigned m68k_read_pcrelative_32(unsigned a) { return m68k_read_memory_32(a); }
unsigned m68k_read_disassembler_8(unsigned a) { return m68k_read_memory_8(a); }
unsigned m68k_read_disassembler_16(unsigned a) { return m68k_read_memory_16(a); }
unsigned m68k_read_disassembler_32(unsigned a) { return m68k_read_memory_32(a); }

void js_reset(void) { js_reset_instr(RAN()); }

/* ---- bus errors ---- */
static void bus_error(uint32_t addr, int read, int size, int atc, int inst) {
  if (CPU_RUN_MODE == RUN_MODE_BERR_AERR_RESET_WSF) {      // while stacking a fault: double fault
    CPU_STOPPED = STOP_LEVEL_HALT;
    SET_CYCLES(0);
    longjmp(m68ki_bus_error_jmp_buf, 1);
  }
  CPU_RUN_MODE = RUN_MODE_BERR_AERR_RESET_WSF;
  USE_CYCLES(CYC_EXCEPTION[EXCEPTION_BUS_ERROR]);
  for (int i = 15; i >= 0; i--) REG_DA[i] = REG_DA_SAVE[i];
  uint32_t sr = m68ki_init_exception();
  if (is040) {
    // Access error, format $7 (60 bytes): SR, PC (of the instruction: it restarts), $7008,
    // effective address, SSW, three write-back status words (none), fault address, zeros.
    uint32_t ssw = (atc ? 0x400 : 0) | (read ? 0x100 : 0) | (size == 1 ? 0x20 : size == 2 ? 0x40 : 0) |
      ((sr & 0x2000) ? 4 : 0) | (inst ? 2 : 1);
    uint32_t n = REG_A[7] - 60;
    REG_A[7] = n;
    for (int i = 8; i < 60; i += 4) m68ki_write_32(n + i, 0);
    m68ki_write_16(n, sr); m68ki_write_32(n + 2, REG_PPC); m68ki_write_16(n + 6, 0x7008);
    m68ki_write_32(n + 8, addr); m68ki_write_16(n + 12, ssw); m68ki_write_32(n + 20, addr);
  } else if (CPU_TYPE_IS_EC020_PLUS(CPU_TYPE)) {
    // Long bus fault, format $B (92 bytes): SSW at +10 (DF, RW, size, function code), the
    // fault address at +16.
    // An instruction fetch: a fault on stage B (FB, RB) with its address at +36.
    uint32_t ssw = inst ? 0x5000 | ((sr & 0x2000) ? 6 : 2)
      : 0x100 | (read ? 0x40 : 0) | (size == 1 ? 0x10 : size == 2 ? 0x20 : 0) | ((sr & 0x2000) ? 5 : 1);
    uint32_t n = REG_A[7] - 92;
    REG_A[7] = n;
    for (int i = 8; i < 92; i += 4) m68ki_write_32(n + i, 0);
    m68ki_write_16(n, sr); m68ki_write_32(n + 2, REG_PPC); m68ki_write_16(n + 6, 0xb008);
    m68ki_write_16(n + 10, ssw); m68ki_write_32(n + 16, addr);
    if (inst) m68ki_write_32(n + 36, addr);
  } else {
    m68ki_stack_frame_1000(REG_PPC, sr, EXCEPTION_BUS_ERROR);
  }
  m68ki_jump_vector(EXCEPTION_BUS_ERROR);
  CPU_RUN_MODE = RUN_MODE_BERR_AERR_RESET;
  longjmp(m68ki_bus_error_jmp_buf, 1);
}

/* ---- instructions handled here ---- */
static void (*orig_rte)(void), (*orig_movec_cr)(void), (*orig_movec_rc)(void), (*orig_aadb)(void);
static int fpuPresent;

static void op_rte(void) {
  if (FLAG_S && CPU_TYPE_IS_EC020_PLUS(CPU_TYPE)) {
    uint32_t sp = REG_A[7], fv = m68ki_read_16(sp + 6), f = fv >> 12;
    uint32_t extra = f == 3 ? 4 : f == 4 ? 8 : f == 7 ? 52 : f == 0xa ? 24 : f == 0xb ? 84 : 0;
    if (extra) {
      uint32_t sr = m68ki_read_16(sp), pc = m68ki_read_32(sp + 2), n = sp + extra;
      m68ki_write_16(n, sr); m68ki_write_32(n + 2, pc); m68ki_write_16(n + 6, fv & 0xfff);
      REG_A[7] = n;
    }
  }
  orig_rte();
}
// MOVEC with the 68040's MMU registers and CACR; the others are Musashi's.
static void op_movec(int toCtrl) {
  if (is040 && FLAG_S) {
    uint32_t ext = m68k_read_immediate_16(REG_PC);
    if (mmu_reg(ext & 0xfff)) {
      REG_PC += 2;
      uint32_t *r = &REG_DA[ext >> 12];
      if (toCtrl) mmu_set(ext & 0xfff, *r); else *r = *mmu_regp(ext & 0xfff);
      return;
    }
  }
  if (toCtrl) orig_movec_cr(); else orig_movec_rc();
}
static void op_movec_cr(void) { op_movec(1); }
static void op_movec_rc(void) { op_movec(0); }

// 68040 line F instructions other than the FPU's; 1 = done.
static int op040(uint32_t op) {
  if (!FLAG_S && op < 0xf600) { m68ki_exception_privilege_violation(); return 1; }
  if ((op & 0xff00) == 0xf400) return 1;                                   // CINV, CPUSH
  if ((op & 0xffe0) == 0xf500) { mmu_flush(); return 1; }                 // PFLUSH
  if ((op & 0xfff8) == 0xf548 || (op & 0xfff8) == 0xf568) {               // PTESTW, PTESTR (An)
    uint32_t fc = REG_DFC;
    mmu_walk(REG_A[op & 7], (fc & 4) != 0, (op & 0x20) == 0, (fc & 3) == 2, 0);
    M.mmusr = walkFault == 1 || walkFault == 3 ? 0 : walkSr;
    return 1;
  }
  if ((op & 0xffe0) == 0xf600 || (op & 0xfff8) == 0xf620) {               // MOVE16
    uint32_t src, dst, ay = op & 7;
    if ((op & 0xfff8) == 0xf620) {
      uint32_t by = (m68ki_read_imm_16() >> 12) & 7;
      src = REG_A[ay]; dst = REG_A[by];
      REG_A[ay] = src + 16; if (by != ay) REG_A[by] = dst + 16;
    } else {
      uint32_t abs = m68ki_read_imm_32(), mode = (op >> 3) & 3, an = REG_A[ay];
      if (mode & 1) { src = abs; dst = an; } else { src = an; dst = abs; }
      if (!(mode & 2)) REG_A[ay] = an + 16;
    }
    src &= ~15u; dst &= ~15u;
    uint32_t buf[4];
    for (int i = 0; i < 4; i++) buf[i] = m68k_read_memory_32(src + i * 4);
    for (int i = 0; i < 4; i++) m68k_write_memory_32(dst + i * 4, buf[i]);
    return 1;
  }
  return 0;
}
// 68030 MMU instructions: $F000-$F03F with an extension word.
// The operand's address for a memory mode (bytes: its size, for (An)+ and -(An)). Not
// Musashi's READ_EA_xx of its FPU: they would bring printf into the module.
static uint32_t ea_addr_n(uint32_t ea, int bytes) {
  uint32_t r = ea & 7, a;
  switch (ea >> 3) {
    case 2: return REG_A[r];
    case 3: a = REG_A[r]; REG_A[r] += bytes; return a;
    case 4: REG_A[r] -= bytes; return REG_A[r];
    case 5: return REG_A[r] + (int16_t)m68ki_read_imm_16();
    case 6: return m68ki_get_ea_ix(REG_A[r]);
    case 7:
      switch (r) {
        case 0: return (uint32_t)(int16_t)m68ki_read_imm_16();
        case 1: return m68ki_read_imm_32();
        case 2: a = REG_PC; return a + (int16_t)m68ki_read_imm_16();
        case 3: return m68ki_get_ea_ix(REG_PC);
      }
  }
  return 0;
}
static uint32_t ea_addr(uint32_t ea) { return ea_addr_n(ea, 0); }   // control modes
static uint64_t ea_read(uint32_t ea, int bytes) {
  if ((ea >> 3) == 0) return bytes == 2 ? REG_D[ea & 7] & 0xffff : REG_D[ea & 7];
  if ((ea >> 3) == 1) return REG_A[ea & 7];
  if (ea == 0x3c) {                                 // #immediate
    if (bytes == 2) return m68ki_read_imm_16();
    uint64_t v = m68ki_read_imm_32();
    return bytes == 8 ? v << 32 | m68ki_read_imm_32() : v;
  }
  uint32_t a = ea_addr_n(ea, bytes);
  if (bytes == 2) return m68ki_read_16(a);
  if (bytes == 4) return m68ki_read_32(a);
  return (uint64_t)m68ki_read_32(a) << 32 | m68ki_read_32(a + 4);
}
static void ea_write(uint32_t ea, int bytes, uint64_t v) {
  if ((ea >> 3) == 0) { uint32_t *d = &REG_D[ea & 7]; *d = bytes == 2 ? (*d & 0xffff0000) | (v & 0xffff) : (uint32_t)v; return; }
  if ((ea >> 3) == 1) { REG_A[ea & 7] = (uint32_t)v; return; }
  uint32_t a = ea_addr_n(ea, bytes);
  if (bytes == 2) m68ki_write_16(a, (uint32_t)v);
  else if (bytes == 4) m68ki_write_32(a, (uint32_t)v);
  else { m68ki_write_32(a, (uint32_t)(v >> 32)); m68ki_write_32(a + 4, (uint32_t)v); }
}
static uint32_t fc_of(uint32_t f) {
  if (f & 0x10) return f & 7;                     // immediate
  if (f & 8) return REG_D[f & 7] & 7;             // Dn
  return f & 1 ? REG_DFC : REG_SFC;
}
static void op030(uint32_t op) {
  if (!FLAG_S) { m68ki_exception_privilege_violation(); return; }
  uint32_t ext = m68ki_read_imm_16(), ea = op & 0x3f, type = ext >> 13;
  if (type == 1) {                                // PFLUSH, PLOAD
    if (((ext >> 10) & 7) == 0) {                 // PLOAD: walk now (sets U and M)
      uint32_t fc = fc_of(ext & 0x1f);
      mmu_walk030(ea_addr(ea), (fc & 4) != 0, !(ext & 0x200), (fc & 3) == 2, 1);
    } else if (((ext >> 10) & 7) == 6) ea_addr(ea);       // (with an address: all the same)
    mmu_flush();
    return;
  }
  if (type == 4) {                                // PTEST
    uint32_t fc = fc_of(ext & 0x1f), a = ea_addr(ea);
    mmu_walk030(a, (fc & 4) != 0, !(ext & 0x200), (fc & 3) == 2, 0);
    if (ext & 0x100) REG_A[(ext >> 5) & 7] = lastDesc;
    return;
  }
  int rd = (ext & 0x200) != 0, reg = (ext >> 10) & 7;  // rd: from the MMU register to <ea>
  if (type == 3) {                                // PMOVE MMUSR
    if (rd) ea_write(ea, 2, M3.mmusr); else M3.mmusr = (uint32_t)ea_read(ea, 2);
    return;
  }
  if (type == 0 && (reg == 2 || reg == 3)) {      // PMOVE TT0/TT1
    uint32_t *t = reg == 2 ? &M3.tt0 : &M3.tt1;
    if (rd) ea_write(ea, 4, *t); else { *t = (uint32_t)ea_read(ea, 4) & 0xffff8777; mmu_update(); }
    return;
  }
  if (type == 2) {                                // PMOVE TC, SRP, CRP
    if (reg == 0) {
      if (rd) ea_write(ea, 4, M3.tc); else { M3.tc = (uint32_t)ea_read(ea, 4) & 0x83ffffff; mmu_update(); }
      return;
    }
    if (reg == 2 || reg == 3) {
      uint32_t *h = reg == 2 ? &M3.srph : &M3.crph, *l = reg == 2 ? &M3.srpl : &M3.crpl;
      if (rd) ea_write(ea, 8, (uint64_t)*h << 32 | *l);
      else { uint64_t v = ea_read(ea, 8); *h = (uint32_t)(v >> 32) & 0xffff0003; *l = (uint32_t)v & 0xfffffff0; mmu_update(); }
      return;
    }
  }
  m68ki_exception_1111();
}
static void op_fline(void) {
  uint32_t op = REG_IR;
  if (is030 && (op & 0xffc0) == 0xf000) { op030(op); return; }
  if (is040 && op >= 0xf400 && op < 0xf700 && op040(op)) return;
  if (fpuPresent && ((op >> 9) & 7) == 1) {
    int done = js_fline(op, REG_PPC, RAN());
    faulted();
    if (done) return;
  }
  m68ki_exception_1111();
}

// _CursorDeviceDispatch with no Cursor Device Manager installed (see js/cpu-glue.js).
static const uint8_t CDM_ARGS[] = { 12, 12, 4, 6, 4, 4, 12, 6, 8, 8, 8, 4, 4, 4 };
static void op_aadb(void) {
  uint32_t sel = REG_D[0] & 0xffff;
  if (m68ki_read_32(0xe00 + 0x2db * 4) != m68ki_read_32(0xe00 + 0x09f * 4) || sel >= sizeof(CDM_ARGS)) { orig_aadb(); return; }
  uint32_t err = 0;
  if (sel == 11 || sel == 12) {                     // NextDevice / NewDevice (VAR device)
    m68ki_write_32(m68ki_read_32(REG_A[7]), 0);
    if (sel == 12) err = (uint32_t)-108;            // memFullErr
  }
  REG_A[7] += CDM_ARGS[sel];
  m68ki_write_16(REG_A[7], err & 0xffff);
  REG_D[0] = err;
}

/* ---- exports ---- */
static unsigned char cycles[0x10000];

EXPORT void *cpu_alloc(unsigned size) { return calloc(1, size); }
EXPORT void cpu_free(void *p) { free(p); }

// Map pages [first, last] (of the 32-bit or the 24-bit map) to `size` bytes at `base`: page p
// at offset ((p - first) * 64K) % period, JavaScript past size; base = 0: all JavaScript.
// flags: 1 = read, 2 = write, 4 = the 24-bit map.
EXPORT void cpu_map(unsigned first, unsigned last, uint32_t base, unsigned size, unsigned period, unsigned flags) {
  uint32_t *r = flags & 4 ? rmap24 : rmap, *w = flags & 4 ? wmap24 : wmap;
  unsigned n = flags & 4 ? 256 : 65536;
  for (unsigned p = first; p <= last && p < n; p++) {
    uint32_t off = ((p - first) << 16) & (period - 1);
    uint32_t at = base && off < size ? base + off : 0;
    if (flags & 1) r[p] = at;
    if (flags & 2) w[p] = at;
  }
}
// Addresses through the 24-bit map (top byte ignored) or the 32-bit one.
EXPORT void cpu_mode24(int on) {
  rcur = on ? rmap24 : rmap; wcur = on ? wmap24 : wmap; amask = on ? 0xffffff : 0xffffffff;
}

EXPORT void cpu_init(unsigned type, int fpu) {
  m68k_init();
  m68k_set_cpu_type(type);
  is040 = type == M68K_CPU_TYPE_68040;
  is030 = type == M68K_CPU_TYPE_68030;
  fpuPresent = fpu;
  cpu_mode24(type == M68K_CPU_TYPE_68000 || type == M68K_CPU_TYPE_68010);
  // 68000 cycle counts for every model; an instruction the 68000 lacks counts its 68020 cycles.
  for (int i = 0; i < 0x10000; i++) cycles[i] = m68ki_cycles[0][i] ? m68ki_cycles[0][i] : m68ki_cycles[2][i];
  CYC_INSTRUCTION = cycles;
  CYC_EXCEPTION = m68ki_exception_cycle_table[0];
  static int patched;
  if (!patched) {
    patched = 1;
    orig_rte = m68ki_instruction_jump_table[0x4e73];
    orig_movec_rc = m68ki_instruction_jump_table[0x4e7a];
    orig_movec_cr = m68ki_instruction_jump_table[0x4e7b];
    orig_aadb = m68ki_instruction_jump_table[0xaadb];
  }
  m68ki_instruction_jump_table[0x4e73] = type == M68K_CPU_TYPE_68000 ? orig_rte : op_rte;
  m68ki_instruction_jump_table[0x4e7a] = op_movec_rc;
  m68ki_instruction_jump_table[0x4e7b] = op_movec_cr;
  m68ki_instruction_jump_table[0xaadb] = type == M68K_CPU_TYPE_68000 ? orig_aadb : op_aadb;
  for (int i = 0xf000; i <= 0xffff; i++) m68ki_instruction_jump_table[i] = op_fline;
  memset(&M, 0, sizeof M); memset(&M3, 0, sizeof M3); mmu_update();
}
EXPORT void cpu_reset(void) { memset(&M, 0, sizeof M); memset(&M3, 0, sizeof M3); mmu_update(); fault = 0; m68k_pulse_reset(); }
EXPORT int cpu_execute(int cycles) { return m68k_execute(cycles); }
EXPORT void cpu_end(void) { m68k_end_timeslice(); }
EXPORT void cpu_irq(unsigned level) { m68k_set_irq(level); }
EXPORT unsigned cpu_get(unsigned reg) { return m68k_get_reg(NULL, (m68k_register_t)reg); }
EXPORT void cpu_set(unsigned reg, unsigned v) { m68k_set_reg((m68k_register_t)reg, v); }
EXPORT uint32_t *cpu_regs(void) { return REG_DA; }
EXPORT int cpu_halted(void) { return (CPU_STOPPED & STOP_LEVEL_HALT) != 0; }
// A bus error on the access in progress (JavaScript, during r8/w8...): taken when it returns.
EXPORT void cpu_fault(uint32_t addr, int read, int size) { fault = 1; faultAddr = addr; faultRead = read; faultSize = size; }
// Memory as the program sees it (through the MMU), for the FPU in JavaScript.
EXPORT unsigned cpu_rd8(unsigned a) { return m68k_read_memory_8(a); }
EXPORT unsigned cpu_rd16(unsigned a) { return m68k_read_memory_16(a); }
EXPORT unsigned cpu_rd32(unsigned a) { return m68k_read_memory_32(a); }
EXPORT void cpu_wr8(unsigned a, unsigned v) { m68k_write_memory_8(a, v); }
EXPORT void cpu_wr16(unsigned a, unsigned v) { m68k_write_memory_16(a, v); }
EXPORT void cpu_wr32(unsigned a, unsigned v) { m68k_write_memory_32(a, v); }

// The Quadra AVs' DSP3210, in the same module (it shares the Mac's RAM).
#include "dsp3210.c"
