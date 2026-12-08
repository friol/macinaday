// AT&T DSP3210 (Quadra 660AV/840AV), included by cpu.c so that it shares the WebAssembly
// memory: it reads and writes the Mac's RAM directly. Written from MAME's DSP3210 core
// (src/devices/cpu/dsp32/dsp3210*.{cpp,hxx}, R. Belmont, BSD-3-Clause), whose behaviour was
// established from the AT&T manual and from the 840AV's own DSP code; used as documentation.
// Model: 4 clocks (CKI) per instruction, delayed branches (pc/npc, the next word is fetched
// before the current instruction's effects), one 64 KB on-chip window (RAM and I/O),
// big-endian only, exact 40-bit accumulators in the DSP32 floating-point format, data
// arithmetic unit latencies (the multiplier sees the accumulators of three instructions ago,
// the conditions the flags of four), DA memory stores landing four instructions later.
// The board (as MAME's macquadraav.cpp): DRAM at 0, $F0000000-$F07FFFFF = the host's I/O at
// $50800000 (JavaScript), everything else a bus error. Processor mode: the on-chip window at
// $50030000, execution from DRAM at 0 (the boot ROM is never used).
#include <setjmp.h>
#include <stdint.h>

IMPORT(dsp_rd)   unsigned js_dsp_rd(unsigned a, int size);
IMPORT(dsp_wr)   void js_dsp_wr(unsigned a, unsigned v, int size);
IMPORT(dsp_bio)  void js_dsp_bio(unsigned v);
IMPORT(dsp_iack) void js_dsp_iack(int pin, int state);

/* ---- data arithmetic unit: DSP32 floating point, exactly in integers ---- */
// A memory word is mantissa[31:8] | exponent[7:0], the 24-bit mantissa one 2's-complement
// quantity s(!s).fff (M in [1,2) or [-2,-1)). An accumulator keeps mantissa + 8 guard bits
// including the implicit bit as a fixed-point integer with 31 fraction bits, and the biased
// exponent; exponent 0 is zero, whatever the mantissa says.
typedef struct { int64_t m; int e; } acc_t;
#define ACC_FRAC 31
#define PROD_FRAC 46
#define ACC_ONE ((int64_t)1 << ACC_FRAC)
#define WORD_ONE 0x80u

static const acc_t ZERO = { 0, 0 };
static inline int64_t shl(int64_t v, int k) { return (int64_t)((uint64_t)v << k); }

static void normalize(int64_t *m, int *e, int frac) {
  if (*m == 0) { *e = 0; return; }
  const int64_t lo = (int64_t)1 << frac, hi = lo << 1;
  while (*m >= hi || *m < -hi) { *m >>= 1; (*e)++; }
  while ((*m > 0 && *m < lo) || (*m < 0 && *m >= -lo)) { *m = shl(*m, 1); (*e)--; }
}
static inline int64_t mant24(uint32_t w) {
  const int32_t raw = (int32_t)(w & 0xffffff00) >> 8;
  return (int64_t)raw + (raw < 0 ? -((int64_t)1 << 23) : ((int64_t)1 << 23));
}
static inline acc_t unpack(uint32_t w) {
  if (!(w & 0xff)) return ZERO;
  acc_t a = { shl(mant24(w), 8), (int)(w & 0xff) }; return a;
}
static inline uint32_t pack(acc_t a) {
  if (a.e == 0 || a.m == 0) return 0;
  const int64_t m24 = a.m >> 8;
  const uint32_t raw = (uint32_t)(m24 - (m24 < 0 ? -((int64_t)1 << 23) : ((int64_t)1 << 23)));
  return ((raw & 0xffffff) << 8) | ((uint32_t)a.e & 0xff);
}
// the stored mantissa + guard field (accumulator bits 39:8, implicit bit removed): where the
// integer conversions deposit their result
static inline uint32_t lane(acc_t a) {
  if (a.e == 0) return 0;
  return (uint32_t)(a.m - (a.m < 0 ? -ACC_ONE : ACC_ONE));
}
static inline acc_t from_lane(int32_t v, int e) {
  acc_t a = { v >= 0 ? (int64_t)v + ACC_ONE : (int64_t)v - ACC_ONE, e }; return a;
}
static inline void multiply(uint32_t x, uint32_t y, int64_t *pm, int *pe) {
  const int ex = x & 0xff, ey = y & 0xff;
  if (!ex || !ey) { *pm = 0; *pe = 0; return; }
  *pm = mant24(x) * mant24(y);
  *pe = ex + ey - 128;
}
// S + P: exponents aligned by arithmetic shift (truncating), normalised, truncated to 31
// fraction bits
static acc_t accumulate(acc_t s, int64_t pm, int pe) {
  const int64_t sm = s.m == 0 ? 0 : shl(s.m, PROD_FRAC - ACC_FRAC);
  int64_t rm; int re;
  if (sm == 0 && pm == 0) return ZERO;
  if (sm == 0) { rm = pm; re = pe; }
  else if (pm == 0) { rm = sm; re = s.e; }
  else if (s.e >= pe) { const int d = s.e - pe; rm = sm + (d > 62 ? 0 : pm >> d); re = s.e; }
  else { const int d = pe - s.e; rm = pm + (d > 62 ? 0 : sm >> d); re = pe; }
  normalize(&rm, &re, PROD_FRAC);
  if (rm == 0) return ZERO;
  int64_t m = rm >> (PROD_FRAC - ACC_FRAC);
  normalize(&m, &re, ACC_FRAC);
  acc_t r = { m, re }; return r;
}
static acc_t negate(acc_t a) {
  if (a.e == 0) return a;
  int64_t m = -a.m; int e = a.e;
  normalize(&m, &e, ACC_FRAC);
  acc_t r = { m, e }; return r;
}
static acc_t dround(acc_t a) {
  if (a.e == 0) return ZERO;
  int64_t m = shl((a.m + 128) >> 8, 8); int e = a.e;
  normalize(&m, &e, ACC_FRAC);
  acc_t r = { m, e }; return r;
}
static acc_t from_int(int64_t v) {
  if (v == 0) return ZERO;
  int64_t m = v; int e = 128 + ACC_FRAC;
  normalize(&m, &e, ACC_FRAC);
  acc_t r = { m, e }; return r;
}
// float -> integer, dauc[5:4]: x0 nearest (ties up), 01 floor, 11 towards zero; saturating
// (8 bits unsigned, 16 and 32 signed)
static int64_t to_int(acc_t a, int mode, int bits) {
  const int64_t lo = bits == 8 ? 0 : bits == 16 ? -32768 : INT32_MIN;
  const int64_t hi = bits == 8 ? 255 : bits == 16 ? 32767 : INT32_MAX;
  if (a.e == 0) return 0;
  const int shift = a.e - 128 - ACC_FRAC;
  int64_t i;
  if (shift >= 0) {
    if (shift > 24) return a.m < 0 ? lo : hi;
    i = shl(a.m, shift);
  } else {
    const int sh = -shift;
    if (sh > 63) i = (mode == 1 && a.m < 0) ? -1 : 0;
    else {
      const int64_t fmask = (int64_t)(((uint64_t)1 << sh) - 1);
      i = a.m >> sh;
      if (!(mode & 1)) { if ((a.m >> (sh - 1)) & 1) i += 1; }
      else if (mode == 3) { if (a.m < 0 && (a.m & fmask)) i += 1; }
    }
  }
  return i < lo ? lo : i > hi ? hi : i;
}
static uint32_t to_ieee(acc_t a) {
  if (a.e == 0 || a.m == 0) return 0;
  int64_t m = a.m; int e = a.e - 128; uint32_t sign = 0;
  if (m < 0) {
    sign = 0x80000000; m = -m;
    if (m == ((int64_t)1 << 32)) { m >>= 1; e += 1; }
  }
  const uint32_t fr = (uint32_t)((m - ACC_ONE) >> 8);
  e += 127;
  if (e >= 255) return sign | 0x7f800000;
  if (e <= 0) return sign;
  return sign | ((uint32_t)e << 23) | (fr & 0x7fffff);
}
static acc_t from_ieee(uint32_t w) {
  const int sign = w >> 31, ex = (w >> 23) & 0xff;
  if (!ex) return ZERO;
  int64_t m = ACC_ONE | ((int64_t)(w & 0x7fffff) << 8);
  int e = ex - 127 + 128;
  if (sign) { m = -m; normalize(&m, &e, ACC_FRAC); }
  if (e > 255) { acc_t r = { sign ? -((int64_t)1 << 32) : ((int64_t)1 << 32) - 1, 255 }; return r; }
  if (e < 1) return ZERO;
  acc_t r = { m, e }; return r;
}
// companded bytes: twice the decoded value (mu-law decodes to a half-integer)
static int64_t mulaw2(uint8_t b) {
  const unsigned u = ~b & 0xff; const int64_t mm = u & 15; const int nn = (u >> 4) & 7;
  const int64_t y = ((33 + 2 * mm) << nn) - 33;
  return (u & 0x80) ? -y : y;
}
static int64_t alaw2(uint8_t b) {
  const unsigned u = (b ^ 0xd5) & 0xff; const int64_t mm = u & 15; const int nn = (u >> 4) & 7;
  const int64_t y = nn ? ((33 + 2 * mm) << nn) : (1 + 2 * mm) * 2;
  return (u & 0x80) ? -y : y;
}
static uint8_t compand(acc_t v, int alaw) {
  acc_t t = v;
  if (t.e) t.e++;
  const int64_t v2 = to_int(t, 0, 32);
  int best = 0; int64_t bestd = INT64_MAX;
  for (int b = 0; b < 256; b++) {
    int64_t d = (alaw ? alaw2(b) : mulaw2(b)) - v2;
    if (d < 0) d = -d;
    if (d < bestd) { bestd = d; best = b; }
  }
  return (uint8_t)best;
}
static acc_t check_range(acc_t r, int *ov, int *un) {
  *ov = *un = 0;
  if (r.e > 255) { *ov = 1; acc_t s = { r.m < 0 ? -((int64_t)1 << 32) : ((int64_t)1 << 32) - 1, 255 }; return s; }
  if (r.m != 0 && r.e < 1) { *un = 1; return ZERO; }
  return r;
}

/* ---- state ---- */
#define RC_R0 0
#define RC_PC 15
#define RC_MINUS 22
#define RC_PLUS 23
#define RC_R20 24
#define RC_SP 25
#define RC_EVTP 26
#define RC_PCSH 30
#define WRITEABLE_REGS 0x473efffeu
enum { F_ADD, F_SHL, F_RSUB, F_CRADD, F_SUB, F_RES5, F_ANDC, F_CMP, F_XOR, F_ROR, F_OR, F_ROL, F_SHR, F_ASR, F_AND, F_BTST };
#define DAU_N 1
#define DAU_Z 2
#define DAU_U 4
#define DAU_V 8
#define MMIO_TCON 0x410
#define MMIO_TIMER 0x414
#define MMIO_BIOC 0x418
#define MMIO_BIO 0x41c
#define IOR_PS 0
#define IOR_EMR 8
#define IOR_SPC 10
#define IOR_PCW 12
#define IOR_DAUC 14
#define IOR_CTR 15
#define BIT(x, n) (((x) >> (n)) & 1)

typedef struct { uint32_t addr, data; int width; } mbuf_t;
typedef struct { int from_acc, is_mem, acc, preg; uint32_t ea, raw; acc_t val; } operand_t;

static uint8_t *dram; static uint32_t dramSize;
static uint8_t onchip[65536];
static uint32_t R[32], pc, npc, ppc, prefetch; static int prefetchValid;
static uint64_t nzc, vfl;                      // CAU flags: result in 31:0, carry in 32; overflow in bit 31
static acc_t acc[4];
static int dauflags;
static int64_t apm[4][4]; static int ape[4][4]; static int fpipe[4]; static uint32_t slot;
static uint32_t emr, pcw, dauc, ctr, psPins = 3, onchipBase = 0x50030000;
static uint32_t timer, timerReload, tcon; static int timerLoaded, timerOut;
static uint32_t bio, bioc;
static uint32_t pending; static int level, errNm, waiting, asleep, halted, intDefer;
static uint32_t irsh, irshAddr; static int irshPending, servicing, berr, fetchBerr, iackPin[2];
// interrupt shadow set
static uint64_t sh_nzc, sh_vfl; static int sh_dauflags; static uint32_t sh_dauc, sh_ctr, sh_slot;
static acc_t sh_acc[4]; static int64_t sh_apm[4][4]; static int sh_ape[4][4]; static int sh_fpipe[4];
static int sh_doActive, sh_doLock; static uint32_t sh_doStart, sh_doEnd, sh_doCount;
static int doActive, doLock; static uint32_t doStart, doEnd, doCount;
static mbuf_t mbuf[4];
static int icount, phase;
static jmp_buf djmp;
static uint8_t kind[2048], kparam[2048];

static int take_error(int vn);
static void update_iack(void);
#define ABORT() longjmp(djmp, 1)

/* ---- memory ---- */
static inline int is_onchip(uint32_t a) { return (a & 0xffff0000) == onchipBase; }
static inline int is_io(uint32_t a) { return (a & 0xff800000) == 0xf0000000; }
static inline uint32_t io_addr(uint32_t a) { return 0x50800000 + (a & 0x7fffff); }

static uint32_t timer_output(void) { return BIT(tcon, 2) ? timerOut : !BIT(tcon, 3); }
static uint32_t mmio_read(uint32_t word) {
  switch (word) {
    case MMIO_TCON: return tcon;
    case MMIO_TIMER: return timer;
    case MMIO_BIOC: return bioc;
    case MMIO_BIO: {
      uint32_t pins = bio & bioc, v = 0;
      if (BIT(bioc, 1) && BIT(tcon, 4)) pins = (pins & ~2u) | (timer_output() << 1);
      for (int i = 0; i < 8; i++) v |= (BIT(pins, i) << (2 * i)) | (BIT(bio, i) << (2 * i + 1));
      return v;
    }
  }
  return 0;
}
static void mmio_write(uint32_t word, uint32_t data, uint32_t mask) {
  switch (word) {
    case MMIO_TCON: if (mask & 0xff) tcon = data & 0xff; break;
    case MMIO_TIMER: timer = timerReload = (timer & ~mask) | (data & mask); timerLoaded = 1; break;
    case MMIO_BIOC: if (mask & 0xff) bioc = data & 0xff; break;
    case MMIO_BIO: {
      // eight 2-bit fields: 00 keep, 01 clear, 10 set, 11 toggle. The output register is seen
      // whatever bioc says: the AV kernel rings the host by toggling BIO0 as an input.
      const uint32_t f = data & mask & 0xffff; uint32_t b = bio;
      for (int i = 0; i < 8; i++)
        switch ((f >> (2 * i)) & 3) { case 1: b &= ~(1u << i); break; case 2: b |= 1u << i; break; case 3: b ^= 1u << i; break; }
      if (b != bio) { bio = b; js_dsp_bio(bio); }
      break;
    }
  }
}
static inline int mmio_live(uint32_t w) { return w >= MMIO_TCON && w <= MMIO_BIO; }
static inline uint32_t lane_mask(uint32_t off, int width) {
  const uint32_t bits = width == 4 ? 0xffffffff : width == 2 ? 0xffff : 0xff;
  return bits << (8 * (4 - (off & 3) - width));
}
static uint32_t onchip_read(uint32_t off, int width) {
  const uint32_t w = off & ~3u;
  if (mmio_live(w)) return (mmio_read(w) & lane_mask(off, width)) >> (8 * (4 - (off & 3) - width));
  const uint8_t *p = onchip + off;
  return width == 1 ? p[0] : width == 2 ? be16(p) : be32(p);
}
static void onchip_write(uint32_t off, int width, uint32_t data) {
  if (off < 0x400) return;                     // the boot ROM
  const uint32_t w = off & ~3u;
  if (mmio_live(w)) { mmio_write(w, data << (8 * (4 - (off & 3) - width)), lane_mask(off, width)); return; }
  uint8_t *p = onchip + off;
  if (width == 1) p[0] = data;
  else if (width == 2) { p[0] = data >> 8; p[1] = data; }
  else { p[0] = data >> 24; p[1] = data >> 16; p[2] = data >> 8; p[3] = data; }
}
static uint32_t ext_read(uint32_t a, int size) {
  if (a < dramSize && dramSize - a >= (uint32_t)size) {
    const uint8_t *p = dram + a;
    return size == 1 ? p[0] : size == 2 ? be16(p) : be32(p);
  }
  if (is_io(a)) return js_dsp_rd(io_addr(a), size);
  berr = 1; return 0;
}
static void ext_write(uint32_t a, int size, uint32_t v) {
  if (a < dramSize && dramSize - a >= (uint32_t)size) {
    uint8_t *p = dram + a;
    if (size == 1) p[0] = v;
    else if (size == 2) { p[0] = v >> 8; p[1] = v; }
    else { p[0] = v >> 24; p[1] = v >> 16; p[2] = v >> 8; p[3] = v; }
    return;
  }
  if (is_io(a)) { js_dsp_wr(io_addr(a), v, size); return; }
  berr = 1;
}
static inline uint32_t check_align(uint32_t a, int size) {
  if (a & (size - 1)) {
    if (take_error(4)) ABORT();
    a &= ~(uint32_t)(size - 1);
  }
  return a;
}
static inline void check_berr(void) { if (berr) { berr = 0; if (take_error(1)) ABORT(); } }
// an instruction fetch: a bus error is taken at the next instruction boundary
static uint32_t fetch(uint32_t a) {
  a &= ~3u;
  if (is_onchip(a)) return onchip_read(a & 0xffff, 4);
  const uint32_t v = ext_read(a, 4);
  if (berr) { berr = 0; fetchBerr = 1; }
  return v;
}
static uint32_t mem_read(uint32_t a, int size) {
  if (size > 1) a = check_align(a, size);
  if (is_onchip(a)) return onchip_read(a & 0xffff, size);
  const uint32_t v = ext_read(a, size);
  check_berr();
  return v;
}
static void mem_write(uint32_t a, int size, uint32_t v) {
  if (size > 1) a = check_align(a, size);
  if (is_onchip(a)) { onchip_write(a & 0xffff, size, v); return; }
  ext_write(a, size, v);
  check_berr();
}

/* ---- registers, flags ---- */
static inline uint32_t reg_r(int code) {
  switch (code) { case RC_PC: return ppc + 8; case RC_MINUS: return 0xffffffff; case RC_PLUS: return 1; }
  return R[code];
}
static inline void reg_w(int code, uint32_t v) {
  if (code == RC_PC) npc = v;
  else if (BIT(WRITEABLE_REGS, code)) R[code] = v;
}
static inline int n_flag(void) { return BIT(nzc, 31); }
static inline int z_flag(void) { return (nzc & 0xffffffff) == 0; }
static inline int c_flag(void) { return BIT(nzc, 32); }
static inline int v_flag(void) { return BIT(vfl, 31); }
static inline void set_flags(int n, int z, int v, int c) {
  nzc = ((uint64_t)c << 32) | (n ? 0x80000000 : (z ? 0 : 1));
  vfl = v ? 0x80000000 : 0;
}
static inline void set_flags_nz(uint32_t res, int w16) {
  if (w16) set_flags(BIT(res, 15), (res & 0xffff) == 0, 0, 0);
  else set_flags(BIT(res, 31), res == 0, 0, 0);
}
static uint32_t alu_add(uint32_t a, uint32_t b, uint32_t cin, int w16) {
  if (w16) {
    const uint32_t ua = a & 0xffff, ub = b & 0xffff, sum = ua + ub + cin;
    set_flags(BIT(sum, 15), (sum & 0xffff) == 0, BIT(~(ua ^ ub) & (ua ^ sum), 15), BIT(sum, 16));
    return (uint32_t)(int32_t)(int16_t)sum;
  }
  const uint64_t sum = (uint64_t)a + b + cin; const uint32_t res = (uint32_t)sum;
  set_flags(BIT(res, 31), res == 0, BIT(~(a ^ b) & (a ^ res), 31), (int)BIT(sum, 32));
  return res;
}
static uint32_t alu_sub(uint32_t a, uint32_t b, int w16) {
  if (w16) {
    const uint32_t ua = a & 0xffff, ub = b & 0xffff, d = ua - ub;
    set_flags(BIT(d, 15), (d & 0xffff) == 0, BIT((ua ^ ub) & (ua ^ d), 15), ua < ub);
    return (uint32_t)(int32_t)(int16_t)d;
  }
  const uint32_t res = a - b;
  set_flags(BIT(res, 31), res == 0, BIT((a ^ b) & (a ^ res), 31), a < b);
  return res;
}
static uint32_t bitrev(uint32_t x, int nb) { uint32_t r = 0; for (int i = 0; i < nb; i++) r |= BIT(x, i) << (nb - 1 - i); return r; }
static uint32_t alu_op(int f, int w16, uint32_t a, uint32_t b, int *store) {
  const uint32_t mask = w16 ? 0xffff : 0xffffffff;
  uint32_t res = 0;
  *store = 1;
  switch (f) {
    case F_ADD: return alu_add(a, b, 0, w16);
    case F_SUB: return alu_sub(a, b, w16);
    case F_RSUB: return alu_sub(b, a, w16);
    case F_CRADD: {
      const int nb = w16 ? 16 : 32;
      const uint64_t sum = (uint64_t)bitrev(a & mask, nb) + bitrev(b & mask, nb);
      res = bitrev((uint32_t)sum & mask, nb);
      if (w16) res = (uint32_t)(int32_t)(int16_t)res;
      set_flags(BIT(res, 31), (res & mask) == 0, 0, (int)((sum >> nb) & 1));
      return res;
    }
    case F_ANDC: res = a & ~b; break;
    case F_XOR: res = a ^ b; break;
    case F_OR: res = a | b; break;
    case F_AND: res = a & b; break;
    case F_BTST: set_flags_nz(a & b, w16); *store = 0; return 0;
    case F_CMP: alu_sub(a, b, w16); *store = 0; return 0;
    case F_SHL: res = (a << (b & 31)) & mask; set_flags_nz(res, w16); return res;
    case F_SHR: res = (a & mask) >> (b & 31); set_flags_nz(res, w16); return res;
    case F_ASR: {
      const int32_t sa = w16 ? (int32_t)(int16_t)a : (int32_t)a;
      res = (uint32_t)(sa >> (b & 31));
      if (w16) res = (uint32_t)(int32_t)(int16_t)res;
      set_flags_nz(res, w16); return res;
    }
    case F_ROL: return alu_add(a, a, c_flag(), w16);
    case F_ROR: {
      const int nc = a & 1;
      res = ((a & mask) >> 1) | ((uint32_t)c_flag() << (w16 ? 15 : 31));
      if (w16) res = (uint32_t)(int32_t)(int16_t)res;
      set_flags(BIT(res, 31), (res & mask) == 0, 0, nc); return res;
    }
    default: *store = 0; return 0;
  }
  if (w16) res = (uint32_t)(int32_t)(int16_t)res;
  set_flags_nz(res, w16);
  return res;
}
// condition codes; the DAU ones see the flags of four instructions back
static int condition(int c) {
  const int d = fpipe[slot & 3];
  switch (c & 63) {
    case 0: return 0;                  case 1: return 1;
    case 2: return !n_flag();          case 3: return n_flag();
    case 4: return !z_flag();          case 5: return z_flag();
    case 6: return !v_flag();          case 7: return v_flag();
    case 8: return !c_flag();          case 9: return c_flag();
    case 10: return !(n_flag() ^ v_flag());   case 11: return n_flag() ^ v_flag();
    case 12: return !(z_flag() || (n_flag() ^ v_flag()));  case 13: return z_flag() || (n_flag() ^ v_flag());
    case 14: return !(c_flag() || z_flag());  case 15: return c_flag() || z_flag();
    case 16: return !(d & DAU_U);      case 17: return (d & DAU_U) != 0;
    case 18: return !(d & DAU_N);      case 19: return (d & DAU_N) != 0;
    case 20: return !(d & DAU_Z);      case 21: return (d & DAU_Z) != 0;
    case 22: return !(d & DAU_V);      case 23: return (d & DAU_V) != 0;
    case 24: return !(d & (DAU_N | DAU_Z));   case 25: return (d & (DAU_N | DAU_Z)) != 0;
    case 32: return 1; case 33: return 0; case 34: return 0; case 35: return 1;     // no serial I/O
    case 40: return 1; case 41: return 0; case 42: return 1; case 43: return 0;
    case 44: return !BIT(psPins, 0);   case 45: return BIT(psPins, 0);
    case 46: return !BIT(psPins, 1);   case 47: return BIT(psPins, 1);
  }
  return 0;
}

/* ---- I/O registers ---- */
static uint32_t ps_r(void) {
  uint32_t ps = 0;
  if (n_flag()) ps |= 1;
  if (z_flag()) ps |= 2;
  if (v_flag()) ps |= 4;
  if (c_flag()) ps |= 8;
  ps |= (dauflags & 15) << 4;
  ps |= 0x200;                                 // no serial I/O: the output buffer is empty
  ps |= (psPins & 3) << 12;
  return ps;
}
static void update_onchip_base(void) { onchipBase = BIT(pcw, 10) ? 0 : 0x50030000; }
static uint32_t ior_read(int r) {
  switch (r) { case IOR_PS: return ps_r(); case IOR_EMR: return emr; case IOR_PCW: return pcw; case IOR_DAUC: return dauc; case IOR_CTR: return ctr; }
  return 0;
}
static int pending_vector(void) {
  const uint32_t p = pending & emr & 0xff00;
  if (!p) return 0;
  for (int vn = 8; vn <= 15; vn++) if (BIT(p, vn)) return vn;
  return 0;
}
static void ior_write(int r, int width, uint32_t data) {
  const uint32_t mask = width == 1 ? 0xff : width == 2 ? 0xffff : 0xffffffff;
  switch (r) {
    case IOR_PS:
      nzc = ((uint64_t)BIT(data, 3) << 32) | (BIT(data, 0) ? 0x80000000 : (BIT(data, 1) ? 0 : 1));
      vfl = BIT(data, 2) ? 0x80000000 : 0;
      break;
    case IOR_EMR: emr = (emr & ~mask) | (data & mask & 0xffff); update_iack(); break;
    case IOR_SPC:
      if (width == 4) { if (!pending_vector()) { waiting = 1; asleep = 0; } }        // waiti
      else if (width == 2) {                                                         // bkpt
        halted = 1;
        for (int k = 1; k <= 4; k++) { mbuf_t *e = &mbuf[(slot + k) & 3]; if (e->width) { int w = e->width; e->width = 0; mem_write(e->addr, w, e->data); } }
      } else { level = 0; errNm = 0; update_iack(); }                                // sftrst
      break;
    case IOR_PCW:
      if (!BIT(pcw, 13)) { pcw = (pcw & ~mask) | (data & mask & 0xffff); update_onchip_base(); }
      break;
    case IOR_DAUC: dauc = data & 0x7f; break;
    case IOR_CTR: ctr = data & 0x3f; break;
  }
}

/* ---- interrupts, errors, timer ---- */
// IACK pins: with emr[0] clear they acknowledge the external interrupt being serviced, with
// it set they show the processing level
static void update_iack(void) {
  int ia[2];
  if (level == 3) ia[0] = ia[1] = 1;
  else if (BIT(emr, 0)) { ia[0] = level & 1; ia[1] = (level >> 1) & 1; }
  else { ia[0] = servicing == 8; ia[1] = servicing == 15; }
  for (int p = 0; p < 2; p++) if (ia[p] != iackPin[p]) { iackPin[p] = ia[p]; js_dsp_iack(p, ia[p]); }
}
static int take_error(int vn) {
  if (vn >= 4 && !BIT(emr, vn)) return 0;
  if (level == 3) return 1;
  if (level == 2) {
    if (vn >= 4) return 0;
    if (errNm) { level = 3; halted = 1; update_iack(); return 1; }
  }
  doActive = 0; waiting = 0;
  errNm = vn < 4; level = 2;
  pcw &= ~(1u << 13); tcon &= ~1u;
  for (int k = 0; k < 4; k++) mbuf[k].width = 0;
  R[RC_R20] = ppc + 8;
  pc = R[RC_EVTP] + vn * 8; npc = pc + 4;
  prefetch = fetch(pc);
  icount -= 11;
  update_iack();
  return 1;
}
static void take_interrupt(int vn) {
  pending &= ~(1u << vn);
  sh_nzc = nzc; sh_vfl = vfl; sh_dauflags = dauflags; sh_dauc = dauc; sh_ctr = ctr;
  memcpy(sh_acc, acc, sizeof acc); memcpy(sh_apm, apm, sizeof apm); memcpy(sh_ape, ape, sizeof ape);
  memcpy(sh_fpipe, fpipe, sizeof fpipe); sh_slot = slot;
  sh_doActive = doActive; sh_doLock = doLock; sh_doStart = doStart; sh_doEnd = doEnd; sh_doCount = doCount;
  doActive = 0;
  irsh = prefetch; irshAddr = pc;
  R[RC_PCSH] = pc + 4;
  level = 1; servicing = vn;
  pc = R[RC_EVTP] + vn * 8; npc = pc + 4;
  prefetch = fetch(pc);
  icount -= 8;
  update_iack();
}
static uint32_t timer_ticks(void) {
  if (!BIT(tcon, 0)) return 0;
  switch ((tcon >> 5) & 7) { case 0: return 2; case 1: return 1; }
  return 0;
}
static void tick_timer(void) {
  if (timerLoaded) { timerLoaded = 0; return; }
  uint32_t t = timer_ticks();
  while (t--) {
    if (timer == 0) {
      if (!BIT(tcon, 1)) return;
      timer = timerReload;
      if (timer != 0) continue;
    } else if (--timer != 0) continue;
    pending |= 1u << 9; timerOut = !timerOut;
  }
}
static uint32_t sleep_slots(void) {
  uint32_t n = icount / 4 > 1 ? icount / 4 : 1;
  const uint32_t tps = timer_ticks();
  if (tps) {
    if (timerLoaded || (timer == 0 && BIT(tcon, 1))) n = 1;
    else if (timer != 0 && (timer - 1) / tps < n) n = (timer - 1) / tps;
  }
  return n;
}
static inline void advance_pipes(void) {
  const int k = slot & 3;
  for (int i = 0; i < 4; i++) { apm[k][i] = acc[i].m; ape[k][i] = acc[i].e; }
  fpipe[k] = dauflags;
  slot++;
}
static inline void end_slot(void) { advance_pipes(); tick_timer(); }

/* ---- control unit instructions ---- */
static void do_ireturn(void) {
  if (level == 1) {
    nzc = sh_nzc; vfl = sh_vfl; dauflags = sh_dauflags; dauc = sh_dauc; ctr = sh_ctr;
    memcpy(acc, sh_acc, sizeof acc); memcpy(apm, sh_apm, sizeof apm); memcpy(ape, sh_ape, sizeof ape);
    memcpy(fpipe, sh_fpipe, sizeof fpipe); slot = sh_slot;
    doActive = sh_doActive; doLock = sh_doLock; doStart = sh_doStart; doEnd = sh_doEnd; doCount = sh_doCount;
    level = 0; servicing = 0;
    update_iack();
  }
  pc = R[RC_PCSH]; npc = pc + 4;
  irshPending = 1;
}
static void goto_c(uint32_t op, int c) {
  if (c == 0) return;
  if (c == 1) { if ((op & 0x1fffff) == 0x1e0000) { do_ireturn(); return; } }
  else if (!condition(c)) return;
  npc = reg_r((op >> 16) & 31) + (uint32_t)(int16_t)op;
}
static void dec_goto(uint32_t op) {
  const int rm = (op >> 21) & 31; const uint32_t v = reg_r(rm);
  if ((int32_t)v >= 0) npc = reg_r((op >> 16) & 31) + (uint32_t)(int16_t)op;
  reg_w(rm, v - 1);
}
static void call(uint32_t op) {
  const uint32_t t = reg_r((op >> 16) & 31) + (uint32_t)(int16_t)op;
  reg_w((op >> 21) & 31, ppc + 8);
  npc = t;
}
static void do_loop(uint32_t op, uint32_t count) {
  const int b = BIT(op, 24), m = BIT(op, 23);
  if (b && m) return;
  doActive = 1; doLock = b;
  doStart = pc;
  doEnd = pc + (m ? 0 : 4 * ((op >> 11) & 0x7f));
  doCount = count + 1;
}
static void alu_rr(uint32_t op, int f, int w16) {
  const int c = (op >> 5) & 63;
  if (c != 1 && !condition(c)) return;
  const int rd = (op >> 16) & 31, rs1 = (op >> 11) & 31, rs2 = op & 31;
  const uint32_t a = reg_r(rs1);
  uint32_t b;
  if (f == F_ADD && rd == RC_SP && rs1 == RC_SP && (rs2 == RC_PLUS || rs2 == RC_MINUS)) b = rs2 == RC_PLUS ? 4 : (uint32_t)-4;
  else b = reg_r(rs2);
  int st; const uint32_t res = alu_op(f, w16, a, b, &st);
  if (st) reg_w(rd, res);
}
static void alu_ri(uint32_t op, int f, int w16) {
  const int rd = (op >> 16) & 31; const uint32_t a = reg_r(rd);
  const uint32_t n = (f == F_ROL || f == F_ROR) ? a : (uint32_t)(int16_t)op;
  int st; const uint32_t res = alu_op(f, w16, a, n, &st);
  if (st) reg_w(rd, res);
}
static inline int w_size(int w) { w &= 7; return (w == 2 || w == 3) ? 2 : w == 7 ? 4 : 1; }
static uint32_t w_extend(int w, uint32_t raw) {
  switch (w & 7) {
    case 0: return raw & 0xff; case 1: return (uint32_t)(int32_t)(int8_t)raw;
    case 2: return raw & 0xffff; case 3: return (uint32_t)(int32_t)(int16_t)raw;
    case 4: return (raw & 0xff) << 8;
  }
  return raw;
}
static uint32_t w_select(int w, uint32_t r) {
  switch (w & 7) { case 0: case 1: return r & 0xff; case 2: case 3: return r & 0xffff; case 4: return (r >> 8) & 0xff; }
  return r;
}
static void ca_postmod(int rp, int ri, int size) {
  uint32_t d;
  switch (ri) { case RC_R0: return; case RC_PLUS: d = size; break; case RC_MINUS: d = (uint32_t)-size; break; default: d = reg_r(ri); }
  reg_w(rp, reg_r(rp) + d);
}
static void move_direct(uint32_t op, int store, int w) {
  const uint32_t a = onchipBase | (op & 0xffff); const int rh = (op >> 16) & 31, size = w_size(w);
  if (!store) { const uint32_t v = w_extend(w, mem_read(a, size)); reg_w(rh, v); set_flags_nz(v, 0); }
  else mem_write(a, size, w_select(w, reg_r(rh)));
}
static void move_ind(uint32_t op, int store, int w) {
  const int rh = (op >> 16) & 31, size = w_size(w);
  if (BIT(op, 10)) {
    const int r = op & 31;
    if (!store) { const uint32_t v = w_extend(w, ior_read(r)); reg_w(rh, v); set_flags_nz(v, 0); }
    else ior_write(r, size, w_select(w, reg_r(rh)));
    return;
  }
  const int rp = (op >> 11) & 31, ri = op & 31; const uint32_t a = reg_r(rp);
  if (!store) { const uint32_t v = w_extend(w, mem_read(a, size)); ca_postmod(rp, ri, size); reg_w(rh, v); set_flags_nz(v, 0); }
  else { mem_write(a, size, w_select(w, reg_r(rh))); ca_postmod(rp, ri, size); }
}
static void move_ior_mem(uint32_t op, int store, int w) {
  const int r = (op >> 16) & 31, rp = (op >> 11) & 31, ri = op & 31, size = w_size(w);
  const uint32_t a = reg_r(rp);
  if (!store) { const uint32_t v = mem_read(a, size); ca_postmod(rp, ri, size); ior_write(r, size, v); }
  else { mem_write(a, size, w_select(w, ior_read(r))); ca_postmod(rp, ri, size); }
}

/* ---- data arithmetic unit instructions ---- */
static inline acc_t mult_acc(int n) { const int k = (slot + 1) & 3; acc_t a = { apm[k][n], ape[k][n] }; return a; }
static inline void da_postmod(int p, int i, int size) {
  switch (i & 7) { case 0: break; case 6: R[p] -= size; break; case 7: R[p] += size; break; default: R[p] += R[16 + (i & 7)]; }
}
static void da_read(int field, int size, operand_t *o) {
  const int p = (field >> 3) & 15, i = field & 7;
  if (p == 0 || p == 15) {
    o->from_acc = 1; o->is_mem = 0; o->acc = i & 3; o->preg = 0; o->ea = 0;
    o->val = acc[o->acc]; o->raw = pack(mult_acc(o->acc));
    return;
  }
  o->from_acc = 0; o->is_mem = 1; o->acc = 0; o->preg = p;
  o->ea = R[p];
  o->raw = mem_read(o->ea, size);
  da_postmod(p, i, size);
}
// Z: p = 0 no store; 1-14 through its own pointer; 15 (what Apple's assembler emits for
// in-place operations) through the Y operand's address, Z's I bits post-modifying Y's pointer
static inline int z_writes(int z, const operand_t *y) {
  const int p = (z >> 3) & 15;
  return p == 0 ? 0 : p != 15 ? 1 : y->is_mem;
}
static void store_z(int z, const operand_t *y, int size, uint32_t data) {
  const int p = (z >> 3) & 15, i = z & 7;
  if (p == 0) return;
  mbuf_t *e = &mbuf[slot & 3];
  if (p == 15) {
    if (!y->is_mem) return;
    const uint32_t a = check_align(y->ea, size);
    e->addr = a; e->data = data; e->width = size;
    da_postmod(y->preg, i, size);
  } else {
    const uint32_t a = check_align(R[p], size);
    e->addr = a; e->data = data; e->width = size;
    da_postmod(p, i, size);
  }
}
static void postmod_only(int z, const operand_t *y, int size) {
  const int p = (z >> 3) & 15;
  if (p == 0) return;
  if (p == 15) { if (y->is_mem) da_postmod(y->preg, z & 7, size); return; }
  da_postmod(p, z & 7, size);
}
static inline acc_t da_adder(const operand_t *o) {
  if (o->from_acc) return o->val.e == 0 ? ZERO : o->val;
  return unpack(o->raw);
}
static acc_t da_flags(acc_t res, int vu) {
  int v = 0, u = 0;
  if (vu) res = check_range(res, &v, &u);
  const int n = res.e != 0 && res.m < 0, z = res.e == 0;
  dauflags = (n ? DAU_N : 0) | (z ? DAU_Z : 0) | (u ? DAU_U : 0) | (v ? DAU_V : 0);
  ctr = ((ctr << 1) | n) & 0x3f;
  if (v || u) take_error(5);
  return res;
}
static void da_flags_raw(int f) { dauflags = f; ctr = ((ctr << 1) | (f & DAU_N)) & 0x3f; }
static void da_mac(acc_t adder, int64_t pm, int pe, int nega, int negp, int tap, const operand_t *y, int n, int zf) {
  if (nega) adder = negate(adder);
  if (negp) pm = -pm;
  const acc_t res = da_flags(accumulate(adder, pm, pe), 1);
  acc[n] = res;
  if (z_writes(zf, y)) {
    const uint32_t data = tap ? (y->from_acc ? pack(acc[y->acc]) : y->raw) : pack(res);
    store_z(zf, y, 4, data);
  }
}
// formats 1 and 4: [Z =] aN = [-]Y +- {aM, 0.0, 1.0} * X
static void da14(uint32_t op, int m, int nega, int negp, int tap) {
  operand_t x, y;
  da_read((op >> 14) & 127, 4, &x);
  da_read((op >> 7) & 127, 4, &y);
  int64_t pm = 0; int pe = 0;
  if (m == 5) multiply(WORD_ONE, x.raw, &pm, &pe);
  else if (m < 4) multiply(pack(mult_acc(m)), x.raw, &pm, &pe);
  da_mac(da_adder(&y), pm, pe, nega, negp, tap, &y, (op >> 21) & 3, op & 0x7f);
}
// formats 2 and 3: [Z =] aN = [-]{aM, 0.0, 1.0} +- Y * X
static void da23(uint32_t op, int m, int nega, int negp, int tap) {
  operand_t x, y;
  da_read((op >> 14) & 127, 4, &x);
  da_read((op >> 7) & 127, 4, &y);
  acc_t adder;
  if (m == 4) adder = ZERO;
  else if (m == 5) adder = unpack(WORD_ONE);
  else adder = acc[m].e == 0 ? ZERO : acc[m];
  int64_t pm; int pe;
  multiply(y.raw, x.raw, &pm, &pe);
  da_mac(adder, pm, pe, nega, negp, tap, &y, (op >> 21) & 3, op & 0x7f);
}
// format 5: [Z =] aN = g(Y)
static void da5(uint32_t op, int g) {
  const int ysize = g == 0 ? 1 : g == 2 ? 2 : 4, zsize = g == 1 ? 1 : g == 3 ? 2 : 4;
  const int n = (op >> 21) & 3, zf = op & 0x7f, mode = (dauc >> 4) & 3;
  operand_t y;
  da_read((op >> 7) & 127, ysize, &y);
  int zw = z_writes(zf, &y);
  acc_t res = acc[n];
  uint32_t zbits = 0;
  switch (g) {
    case 0: {                                  // ic: companded or unsigned byte -> float
      const uint8_t code = y.from_acc ? (uint8_t)(lane(y.val) >> 24) : (uint8_t)y.raw;
      if (BIT(dauc, 2)) res = from_int(code);
      else { res = from_int(BIT(dauc, 0) ? alaw2(code) : mulaw2(code)); if (res.e) res.e--; }
      res = da_flags(res, 0); zbits = pack(res);
      break;
    }
    case 1: {                                  // oc: float -> companded or unsigned byte
      const acc_t yv = da_adder(&y);
      const uint8_t code = BIT(dauc, 3) ? (uint8_t)to_int(yv, mode, 8) : compand(yv, BIT(dauc, 1));
      res = from_lane((int32_t)((uint32_t)code << 24), yv.e); zbits = code;
      break;
    }
    case 2: {                                  // float16
      const int16_t iv = y.from_acc ? (int16_t)(lane(y.val) >> 16) : (int16_t)y.raw;
      res = da_flags(from_int(iv), 0); zbits = pack(res);
      break;
    }
    case 8: {                                  // float32
      const int32_t iv = y.from_acc ? (int32_t)lane(y.val) : (int32_t)y.raw;
      res = da_flags(from_int(iv), 0); zbits = pack(res);
      break;
    }
    case 3: {                                  // int16
      const acc_t yv = da_adder(&y); const int64_t iv = to_int(yv, mode, 16);
      res = from_lane((int32_t)((uint32_t)iv << 16), yv.e); zbits = (uint32_t)iv & 0xffff;
      break;
    }
    case 9: {                                  // int32
      const acc_t yv = da_adder(&y); const int64_t iv = to_int(yv, mode, 32);
      res = from_lane((int32_t)(uint32_t)iv, yv.e); zbits = (uint32_t)iv;
      break;
    }
    case 4: res = da_flags(dround(da_adder(&y)), 1); zbits = pack(res); break;     // round
    case 5: case 6: case 7: {                  // ifalt/ifaeq/ifagt, on the live flags
      const int an = (dauflags & DAU_N) != 0, az = (dauflags & DAU_Z) != 0;
      const int cond = g == 5 ? an : g == 6 ? az : !(an || az);
      if (cond) res = da_adder(&y);
      zbits = pack(res);
      if (zw && BIT(dauc, 6) && !cond) { postmod_only(zf, &y, zsize); zw = 0; }
      break;
    }
    case 12: { const acc_t yv = da_adder(&y); zbits = to_ieee(yv); res = yv; break; }  // ieee
    case 13: {                                 // dsp: IEEE single -> DSP32
      const uint32_t iw = y.from_acc ? pack(y.val) : y.raw;
      const int sg = iw >> 31, ex = (iw >> 23) & 0xff; const uint32_t mt = iw & 0x7fffff;
      if (ex == 255) {
        zbits = sg ? 0x800000ff : 0x7fffffff; res = unpack(zbits);
        da_flags_raw((sg ? DAU_N : 0) | ((!sg || mt) ? DAU_V : 0));
        if (mt) take_error(6);
      } else if (ex == 0) { res = ZERO; da_flags_raw(DAU_Z | (mt ? DAU_U : 0)); zbits = 0; }
      else { res = da_flags(from_ieee(iw), 1); zbits = pack(res); }
      break;
    }
    case 14: {                                 // seed
      const uint32_t yb = y.from_acc ? pack(y.val) : y.raw, sb = yb ^ 0x7fffffff;
      res = da_flags(unpack(sb), 0);
      if ((yb & 0xff) == 0xff) dauflags |= DAU_U;
      zbits = sb;
      break;
    }
  }
  acc[n] = res;
  if (zw) store_z(zf, &y, zsize, zbits);
}

/* ---- decoding: op >> 21 ---- */
enum { K_RES, K_ILL, K_DECGOTO, K_CALL, K_ADDSI, K_ALURR, K_ALURI, K_MOVDIR, K_MOVIND, K_MOVIOR, K_GOTOC,
  K_DOIMM, K_DOREG, K_SHIFTOR, K_GOTO24, K_LOAD24, K_CALL24, K_DA14, K_DA23, K_DA5 };
// params: ALU = F | long << 4; moves = W | store << 3; DA14/DA23 = M | nega << 3 | negp << 4 | tap << 5; DA5 = G
static void build_decode(void) {
  for (int i = 0; i < 2048; i++) {
    int k = K_RES, p = 0;
    const int t6 = i >> 5;
    if (t6 == 0 || t6 == 1 || t6 == 2 || t6 == 0x0f || t6 == 0x16 || t6 == 0x17 || t6 == 0x22) k = K_ILL;
    else if (i >= 0x060 && i < 0x080) k = K_DECGOTO;
    else if (i >= 0x080 && i < 0x0a0) k = K_CALL;
    else if (i >= 0x0a0 && i < 0x0c0) { k = K_ADDSI; p = 0; }
    else if (i >= 0x4a0 && i < 0x4c0) { k = K_ADDSI; p = 1; }
    else if ((i & ~0x40f) == 0x0c0 || (i & ~0x40f) == 0x0d0) {
      const int f = i & 15;
      if (f != 5) { k = (i & 0x10) ? K_ALURI : K_ALURR; p = f | ((i & 0x400) ? 16 : 0); }
    }
    else if ((i >= 0x0e0 && i < 0x0f0) || (i >= 0x4e0 && i < 0x500)) {
      const int w = i & 7;
      if (w != 5 && w != 6) { k = i < 0x100 ? K_MOVDIR : i < 0x4f0 ? K_MOVIND : K_MOVIOR; p = w | (i & 8); }
    }
    else if (i >= 0x100 && i < 0x1c0) {
      if (!(i & 0x10)) { const int fs = (i >> 2) & 3; k = K_DA14; p = ((i - 0x100) >> 5) | ((fs & 2) << 2) | ((fs & 1) << 4); }
    }
    else if (i >= 0x1c0 && i < 0x1d0) { const int fs = (i >> 2) & 3; k = K_DA14; p = 5 | ((fs & 2) << 2) | ((fs & 1) << 4) | 32; }
    else if ((i >= 0x200 && i < 0x2c0) || (i >= 0x300 && i < 0x3c0)) {
      if (!(i & 0x10)) { const int fs = (i >> 2) & 3; k = K_DA23; p = (((i & 0xff) >> 5)) | ((fs & 2) << 2) | ((fs & 1) << 4) | (i < 0x300 ? 32 : 0); }
    }
    else if (i >= 0x3c0 && i < 0x400) { const int g = (i >> 2) & 15; if (g != 10 && g != 11 && g != 15) { k = K_DA5; p = g; } }
    else if (i >= 0x400 && i < 0x440) { k = K_GOTOC; p = i & 63; }
    else if (i >= 0x460 && i < 0x470) k = K_DOIMM;
    else if (i >= 0x470 && i < 0x480) k = K_DOREG;
    else if (i >= 0x480 && i < 0x4a0) k = K_SHIFTOR;
    else if (i >= 0x500 && i < 0x600) k = K_GOTO24;
    else if (i >= 0x600 && i < 0x700) k = K_LOAD24;
    else if (i >= 0x700) k = K_CALL24;
    kind[i] = k; kparam[i] = p;
  }
}
// debugging: the address and word of each instruction executed, until the buffer is full
static uint32_t *traceBuf; static int traceLen, traceMax;
EXPORT void dsp_trace(uint32_t ptr, int max) { traceBuf = (uint32_t *)ptr; traceMax = max; traceLen = 0; }
EXPORT int dsp_traced(void) { return traceLen; }
static void execute(uint32_t op) {
  const int i = op >> 21, p = kparam[i];
  if (traceLen < traceMax) { traceBuf[traceLen * 2] = ppc; traceBuf[traceLen * 2 + 1] = op; traceLen++; }
  switch (kind[i]) {
    case K_ILL: take_error(2); break;
    case K_DECGOTO: dec_goto(op); break;
    case K_CALL: call(op); break;
    case K_ADDSI: reg_w((op >> 21) & 31, alu_add(reg_r((op >> 16) & 31), (uint32_t)(int16_t)op, 0, !p)); break;
    case K_ALURR: alu_rr(op, p & 15, !(p & 16)); break;
    case K_ALURI: alu_ri(op, p & 15, !(p & 16)); break;
    case K_MOVDIR: move_direct(op, p >> 3, p & 7); break;
    case K_MOVIND: move_ind(op, p >> 3, p & 7); break;
    case K_MOVIOR: move_ior_mem(op, p >> 3, p & 7); break;
    case K_GOTOC: goto_c(op, p); break;
    case K_DOIMM: do_loop(op, op & 0x7ff); break;
    case K_DOREG: do_loop(op, reg_r(op & 31) & 0x7ff); break;
    case K_SHIFTOR: { const uint32_t r = reg_r((op >> 16) & 31) | ((op & 0xffff) << 16); set_flags_nz(r, 0); reg_w((op >> 21) & 31, r); break; }
    case K_GOTO24: npc = reg_r((op >> 16) & 31) + ((((op >> 21) & 0xff) << 16) | (op & 0xffff)); break;
    case K_LOAD24: reg_w((op >> 16) & 31, (((op >> 21) & 0xff) << 16) | (op & 0xffff)); break;
    case K_CALL24: reg_w((op >> 16) & 31, ppc + 8); npc = (((op >> 21) & 0xff) << 16) | (op & 0xffff); break;
    case K_DA14: da14(op, p & 7, (p >> 3) & 1, (p >> 4) & 1, (p >> 5) & 1); break;
    case K_DA23: da23(op, p & 7, (p >> 3) & 1, (p >> 4) & 1, (p >> 5) & 1); break;
    case K_DA5: da5(op, p); break;
    default: break;                            // reserved encodings: no-ops
  }
}

/* ---- exported ---- */
EXPORT void dsp_ram(uint32_t ptr, uint32_t size) { dram = (uint8_t *)ptr; dramSize = size; }
EXPORT void dsp_reset(void) {
  static int built;
  if (!built) { build_decode(); built = 1; }
  pc = 0; npc = 4; prefetchValid = 0;
  R[RC_EVTP] = 0; nzc = 1; vfl = 0;
  emr = 0; pcw = 0x038f; update_onchip_base(); dauc = 0;
  tcon = 0; timerLoaded = 0;
  if (bio) { bio = 0; js_dsp_bio(0); }
  bioc = 0;
  pending = 0; level = 0; errNm = 0; waiting = 0; asleep = 0; halted = 0;
  intDefer = 0; irsh = 0x80000000; irshAddr = 0; irshPending = 0; servicing = 0;
  berr = fetchBerr = 0; doActive = doLock = 0;
  dauflags = 0; memset(apm, 0, sizeof apm); memset(ape, 0, sizeof ape); memset(fpipe, 0, sizeof fpipe);
  memset(mbuf, 0, sizeof mbuf);
  update_iack();
}
// IR0/IR1 (state 1 = asserted): latched on the asserting edge
EXPORT void dsp_ir(int pin, int state) {
  const uint32_t m = 1u << pin; const int was = !(psPins & m);
  if (state && !was) pending |= 1u << (pin ? 15 : 8);
  if (state) psPins &= ~m; else psPins |= m;
}
// state for debugging: 0 PC of the last instruction, 1 halted, 2 in waiti, 3 level, 4 BIO,
// 5 emr, 6 pending, 7 pcw, 8 pc, 9 tcon, 10 timer, 32 + n: register code n
EXPORT uint32_t dsp_get(int what) {
  if (what >= 32) return R[what & 31];
  switch (what) {
    case 0: return ppc; case 1: return halted; case 2: return waiting; case 3: return level; case 4: return bio;
    case 5: return emr; case 6: return pending; case 7: return pcw; case 8: return pc; case 9: return tcon; case 10: return timer;
  }
  return 0;
}
// Run for `cki` clocks (4 per instruction); returns the clocks left (0 or less: run past the end)
EXPORT int dsp_run(int cki) {
  if (halted) return 0;
  icount = cki;
  if (!prefetchValid) { prefetch = fetch(pc); prefetchValid = 1; }
  if (setjmp(djmp)) {                          // an error exception aborted an access
    if (phase == 0) goto after_drain;
    goto after_instr;
  }
  while (icount > 0 && !halted) {
    phase = 0;
    {                                          // a DA store queued four slots ago lands now
      mbuf_t *e = &mbuf[slot & 3];
      if (e->width) { const int w = e->width; e->width = 0; mem_write(e->addr, w, e->data); }
    }
  after_drain:
    phase = 2;
    if (berr || fetchBerr) { berr = fetchBerr = 0; take_error(1); }
    if (waiting) {
      if (pending_vector()) { waiting = 0; intDefer = 1; }
      else {
        if (asleep < 4) { asleep++; end_slot(); icount -= 4; continue; }
        const uint32_t n = sleep_slots();
        if (n <= 1) { end_slot(); icount -= 4; continue; }
        const uint32_t tps = timer_ticks();
        if (tps && timer) timer -= n * tps;
        slot += n; icount -= 4 * n;
        continue;
      }
    }
    if (!intDefer && !irshPending && level == 0 && npc == pc + 4 && !(doActive && doLock)) {
      const int vn = pending_vector();
      if (vn) take_interrupt(vn);
    }
    intDefer = 0;
    phase = 1;
    if (irshPending) {
      irshPending = 0;
      ppc = irshAddr;
      prefetch = fetch(pc);
      execute(irsh);
    } else {
      ppc = pc;
      const uint32_t op = prefetch;
      pc = npc; npc = pc + 4;
      prefetch = fetch(pc);
      execute(op);
    }
  after_instr:
    phase = 2;
    if (doActive && ppc == doEnd) {
      if (--doCount == 0) doActive = 0;
      else { pc = doStart; npc = pc + 4; prefetch = fetch(pc); }
    }
    end_slot();
    icount -= 4;
  }
  return icount;
}
