// Headless boot test in Node: runs the emulator without a browser and saves the Mac screen.
// Usage: node tools/boot.js <rom> [disk] [seconds] [out.png] [script.js] (a disk that is not a floppy image goes on SCSI ID 0)
// CORE=sae: the Mac Plus on SAE instead of the WebAssembly core.
// The optional script runs after loading: it gets `mac` and `at(seconds, fn)` to schedule input.
const fs = require('fs'), path = require('path'), vm = require('vm'), zlib = require('zlib');
const dir = path.resolve(__dirname, '../js');
for (const f of ['vendor/sae-cpu.js', 'cpu-glue.js', 'cpu-wasm-bin.js', 'cpu-wasm.js', 'floppy.js', 'iwm.js', 'via.js', 'rtc.js', 'keyboard.js', 'adb.js', 'cuda.js', 'scsi.js', 'esp.js', 'scc.js', 'asc.js', 'video-card.js', 'dafb.js', 'civic.js', 'newage.js', 'fpu.js', 'mac.js', 'macii.js', 'quadra.js', 'quadraav.js'].filter(f => fs.existsSync(path.join(dir, f))))
  vm.runInThisContext(fs.readFileSync(path.join(dir, f), 'utf8'), { filename: f });


const [romPath, diskPath, secs = '20', out = 'boot.png', script] = process.argv.slice(2);
if (!romPath) { console.log('usage: node tools/boot.js <rom> [disk] [seconds] [out.png] [script.js]'); process.exit(1); }

const soundFrames = [];
const romBytes = new Uint8Array(fs.readFileSync(romPath));
const Machine = romBytes.length >= 0x200000 ? QUADRAAV : romBytes.length >= 0x100000 ? QUADRA : romBytes.length >= 0x40000 ? MACII : MAC;   // 2 MB: Quadra 840AV, 1 MB: Quadra 700, 256 KB: Mac II
// ROM 97221136 (II FDHD, IIx, IIcx, SE/30): the SE/30.
const se30 = romBytes.length === 0x40000 && ((romBytes[0] << 24 | romBytes[1] << 16 | romBytes[2] << 8 | romBytes[3]) >>> 0) === 0x97221136;
const mac = Machine.create({ core: process.env.CORE, model: se30 ? 'se30' : undefined, ramSize: (parseInt(process.env.RAM_MB || (Machine === QUADRA || Machine === QUADRAAV ? '8' : '4')) * 1048576), screen: process.env.SCREEN,
  hooks: {
    ejected: (n, d) => { global.ej = d; console.log('[eject] drive', n, d && d.name); },
    halted: id => console.log('[halt]', id),
    powerOff: () => console.log('[power off]'),
    videoTrace(k, code, res) { if (global.videoTrace) global.videoTrace(k, code, res); },
    serial(ch, b, at) { if (global.serialTap) global.serialTap(ch, b, at); },
    scsiTrace(id, c) { if (global.scsiTrace) global.scsiTrace(id, c); },
    cudaTrace(dir, b) { if (global.cudaTrace) global.cudaTrace(dir, b); },
    sound(s) { if (global.soundTap) global.soundTap(s); let m = 0; for (const v of s) m = Math.max(m, Math.abs(v)); if (m > 0.05) soundFrames.push(Math.round(mac ? mac.frames : 0)); }
  }
});
mac.loadRom(romBytes);
if (diskPath && diskPath !== '-') {
  // A floppy image goes in the internal drive, anything else on SCSI ID 0.
  const bytes = new Uint8Array(fs.readFileSync(diskPath)), floppy = FLOPPY.parse(bytes, path.basename(diskPath));
  if (floppy) mac.insert(0, floppy); else mac.scsi.attach(0, { name: path.basename(diskPath), data: bytes });
}
mac.reset();

const timers = [];
const at = (s, fn) => timers.push({ f: Math.round(s * 60.15), fn });
if (script) new Function('mac', 'at', 'FLOPPY', 'require', fs.readFileSync(script, 'utf8'))(mac, at, FLOPPY, require);

function savePng(file) {
  if (mac.render) return savePngColor(file);
  const scr = mac.screen(), W = 512, H = 342;
  const raw = Buffer.alloc((W / 8 + 1) * H);
  for (let y = 0; y < H; y++) {
    raw[y * (W / 8 + 1)] = 0;
    for (let x = 0; x < W / 8; x++) raw[y * (W / 8 + 1) + 1 + x] = ~scr[y * 64 + x] & 0xff;
  }
  const crcTab = [];
  for (let n = 0; n < 256; n++) { let c = n; for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1; crcTab[n] = c >>> 0; }
  const crc = b => { let c = 0xffffffff; for (const x of b) c = crcTab[(c ^ x) & 255] ^ (c >>> 8); return (c ^ 0xffffffff) >>> 0; };
  const chunk = (t, d) => { const l = Buffer.alloc(4); l.writeUInt32BE(d.length); const td = Buffer.concat([Buffer.from(t), d]); const c = Buffer.alloc(4); c.writeUInt32BE(crc(td)); return Buffer.concat([l, td, c]); };
  const ihdr = Buffer.alloc(13); ihdr.writeUInt32BE(W, 0); ihdr.writeUInt32BE(H, 4); ihdr[8] = 1; ihdr[9] = 0;
  fs.writeFileSync(file, Buffer.concat([Buffer.from([137, 80, 78, 71, 13, 10, 26, 10]), chunk('IHDR', ihdr), chunk('IDAT', zlib.deflateSync(raw)), chunk('IEND', Buffer.alloc(0))]));
}
// Mac II: the video card's pixels, as an RGB PNG.
function savePngColor(file) {
  const W = mac.W, H = mac.H, px = new Uint32Array(W * H);
  mac.render(px, true);
  const raw = Buffer.alloc((W * 3 + 1) * H);
  for (let y = 0; y < H; y++) {
    raw[y * (W * 3 + 1)] = 0;
    for (let x = 0; x < W; x++) { const c = px[y * W + x], o = y * (W * 3 + 1) + 1 + x * 3; raw[o] = c & 255; raw[o + 1] = (c >> 8) & 255; raw[o + 2] = (c >> 16) & 255; }
  }
  const crcTab = [];
  for (let n = 0; n < 256; n++) { let c = n; for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1; crcTab[n] = c >>> 0; }
  const crc = b => { let c = 0xffffffff; for (const x of b) c = crcTab[(c ^ x) & 255] ^ (c >>> 8); return (c ^ 0xffffffff) >>> 0; };
  const chunk = (t, d) => { const l = Buffer.alloc(4); l.writeUInt32BE(d.length); const td = Buffer.concat([Buffer.from(t), d]); const c = Buffer.alloc(4); c.writeUInt32BE(crc(td)); return Buffer.concat([l, td, c]); };
  const ihdr = Buffer.alloc(13); ihdr.writeUInt32BE(W, 0); ihdr.writeUInt32BE(H, 4); ihdr[8] = 8; ihdr[9] = 2;
  fs.writeFileSync(file, Buffer.concat([Buffer.from([137, 80, 78, 71, 13, 10, 26, 10]), chunk('IHDR', ihdr), chunk('IDAT', zlib.deflateSync(raw)), chunk('IEND', Buffer.alloc(0))]));
}
global.savePng = savePng;

// Debug helpers for scripts: disassemble n instructions at addr, dump the registers.
global.dis = (addr, n) => {
  const start = Math.max(0, addr - 0x10), snap = new Uint8Array(0x400);
  for (let i = 0; i < snap.length; i++) snap[i] = mac.cpu.bus.r8((start + i) & mac.cpu.mask);
  if (!SAER.cpu) { SAER.cpu = new SAEO_CPU(); SAER.cpu.setup(); }   // the disassembler of SAE, also with the WebAssembly core
  const keep = SAER_Memory_getBank, keepLog = SAEF_log;
  SAER_Memory_getBank = () => ({ baseaddr: snap, start });
  SAEF_log = function () { console.log(sprintf.apply(null, arguments)); };
  try { SAER.cpu.diss(addr, n || 8); } finally { SAER_Memory_getBank = keep; SAEF_log = keepLog; }
};
global.regs = () => {
  const r = mac.cpu.regs(), h = v => (v >>> 0).toString(16).padStart(8, '0');
  console.log('PC', h(mac.cpu.pc()), 'SR mask', r.intmask, 's', r.s, '\nD', Array.from(r.d).map(h).join(' '), '\nA', Array.from(r.a).map(h).join(' '));
};

const total = Math.round(parseFloat(secs) * 60.15);
const t0 = Date.now();
for (let f = 0; f < total && !mac.halted; f++) {
  for (const t of timers) if (t.f === f) t.fn();
  mac.runFrame();
  if (f % 300 === 299) console.log('[t]', ((f + 1) / 60.15).toFixed(1) + 's', 'pc', mac.cpu.pc().toString(16));
}
const el = (Date.now() - t0) / 1000;
console.log('[done]', total, 'frames in', el.toFixed(2), 's =', (total / 60.15 / el).toFixed(2) + 'x real time; pc', mac.cpu.pc().toString(16));
savePng(out);
console.log('[sound] frames with sound:', soundFrames.length, soundFrames.slice(0, 5).join(','), '...', soundFrames.slice(-3).join(','));
