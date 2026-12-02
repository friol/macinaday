// Grow a partitioned SCSI disk image (Apple partition map + one HFS volume, e.g. hd1.img) to
// a new size. HFS has at most 65535 allocation blocks, so a volume made with 512-byte blocks
// cannot pass 32 MB: the volume is rebuilt with the smallest block size that fits, every
// fork is copied into one contiguous extent, and the extents overflow tree starts empty.
// The catalog B-tree is copied as it is (only the extents in file records change).
// Usage: node tools/hfs-grow.js <in.img> <out.img> <megabytes>
'use strict';
const fs = require('fs');

const [inPath, outPath, mbArg] = process.argv.slice(2);
if (!inPath || !outPath || !mbArg) { console.log('usage: node tools/hfs-grow.js <in.img> <out.img> <megabytes>'); process.exit(1); }
if (inPath === outPath) { console.log('the output must be a different file'); process.exit(1); }

const src = new Uint8Array(fs.readFileSync(inPath));
const r16 = (b, o) => (b[o] << 8) | b[o + 1];
const r32 = (b, o) => ((b[o] << 24) | (b[o + 1] << 16) | (b[o + 2] << 8) | b[o + 3]) >>> 0;
const w16 = (b, o, v) => { b[o] = (v >> 8) & 0xff; b[o + 1] = v & 0xff; };
const w32 = (b, o, v) => { w16(b, o, (v >>> 16) & 0xffff); w16(b, o + 2, v & 0xffff); };
const str = (b, o, n) => String.fromCharCode(...b.subarray(o, o + n)).replace(/\0.*$/, '');
const fail = m => { console.log('error: ' + m); process.exit(1); };

/* ---------- the old disk ---------- */
if (str(src, 0, 2) !== 'ER') fail('no driver descriptor map (not a partitioned disk image)');
const parts = [];
for (let b = 1; b < 64 && str(src, b * 512, 2) === 'PM'; b++)
  parts.push({ blk: b, start: r32(src, b * 512 + 8), count: r32(src, b * 512 + 12), type: str(src, b * 512 + 48, 32) });
const hfsParts = parts.filter(p => p.type === 'Apple_HFS');
if (hfsParts.length !== 1) fail('expected exactly one Apple_HFS partition');
const hp = hfsParts[0];
const vol = src.subarray(hp.start * 512, (hp.start + hp.count) * 512);
const mdb = vol.subarray(1024, 1536);
if (str(mdb, 0, 2) !== 'BD') fail('the partition is not an HFS volume');
const oldAl = r32(mdb, 0x14), oldSt = r16(mdb, 0x1c);
const extRec = o => [0, 1, 2].map(i => [r16(mdb, o + i * 4), r16(mdb, o + i * 4 + 2)]);
const oldBlock = n => vol.subarray((oldSt * 512) + n * oldAl, (oldSt * 512) + (n + 1) * oldAl);

// Read a fork from its extents (first three + overflow records), physical length py.
function readFork(first, overflow, py) {
  const out = new Uint8Array(py);
  let at = 0;
  for (const [s, c] of first.concat(overflow)) for (let k = 0; k < c && at < py; k++, at += oldAl) out.set(oldBlock(s + k).subarray(0, Math.min(oldAl, py - at)), at);
  if (at < py) fail('fork shorter than its physical length');
  return out;
}

// Leaf records of a B-tree file.
function leaves(file, cb) {
  const ns = r16(file, 14 + 18);
  let n = r32(file, 14 + 10);
  while (n) {
    const nd = file.subarray(n * ns, (n + 1) * ns), cnt = r16(nd, 10);
    for (let i = 0; i < cnt; i++) cb(nd, r16(nd, ns - 2 - 2 * i));
    n = r32(nd, 0);
  }
}

// Extents overflow: key = keyLen, forkType, fileID, startBlock; then three extents.
const xtFirst = extRec(0x86), xtPy = r32(mdb, 0x82);
const xtFile = readFork(xtFirst, [], xtPy);
const overflow = new Map();                    // 'fork:fileID' -> extents, in order of startBlock
leaves(xtFile, (nd, o) => {
  const key = (nd[o + 1] ? 'r' : 'd') + ':' + r32(nd, o + 2);
  const recs = [0, 1, 2].map(i => [r16(nd, o + 8 + i * 4), r16(nd, o + 10 + i * 4)]).filter(e => e[1]);
  overflow.set(key, (overflow.get(key) || []).concat(recs));
});
const ctFirst = extRec(0x96), ctPy = r32(mdb, 0x92);
const ctFile = readFork(ctFirst, overflow.get('d:4') || [], ctPy);

/* ---------- the new layout ---------- */
const newTotal = Math.floor(parseFloat(mbArg) * 1048576 / 512);
const DRIVER_END = Math.max(...parts.filter(p => p.type !== 'Apple_HFS' && p.type !== 'Apple_Free').map(p => p.start + p.count));
if (hp.start < DRIVER_END) fail('unexpected partition order');
const newCount = newTotal - hp.start;
if (newCount * 512 < vol.length) fail('the new size is smaller than the old volume');
let al = 512;
while (Math.floor(newCount * 512 / al) > 65535) al *= 2;
let nBlks = 0, alSt = 0;
for (let vbm = 1; ; vbm++) {                    // volume bitmap blocks after the MDB (block 3)
  alSt = 3 + vbm;
  nBlks = Math.min(65535, Math.floor((newCount - alSt - 2) * 512 / al));
  if (vbm * 4096 >= nBlks) break;
}
const dst = new Uint8Array(newTotal * 512);
const nv = dst.subarray(hp.start * 512, (hp.start + newCount) * 512);
let next = 0;
const used = [];
// Store a fork contiguously; returns [startBlock, blockCount, physicalLength].
function store(bytes) {
  if (!bytes.length) return [0, 0, 0];
  const n = Math.ceil(bytes.length / al), s = next;
  if (s + n > nBlks) fail('the files do not fit');
  nv.set(bytes, alSt * 512 + s * al);
  for (let k = 0; k < n; k++) used.push(s + k);
  next += n;
  return [s, n, n * al];
}
const putExt = (b, o, s, n) => { b.fill(0, o, o + 12); w16(b, o, s); w16(b, o + 2, n); };

// Extents overflow tree: a fresh empty one (header node only) of the old size.
const xtNodes = Math.max(4, Math.ceil(xtPy / al) * al / 512);
const xt = new Uint8Array(xtNodes * 512);
xt[8] = 1;                                     // header node
w16(xt, 10, 3);
w16(xt, 14 + 18, 512); w16(xt, 14 + 20, 7); w32(xt, 14 + 22, xtNodes); w32(xt, 14 + 26, xtNodes - 1);
xt[248] = 0x80;                                // node 0 in use
w16(xt, 510, 14); w16(xt, 508, 120); w16(xt, 506, 248); w16(xt, 504, 504);
const xtNew = store(xt);

// Catalog: room for whole allocation blocks, the extra nodes free; then every fork.
const ctNew = new Uint8Array(Math.ceil(ctPy / al) * al);
ctNew.set(ctFile);
const ns = r16(ctNew, 14 + 18), oldNodes = r32(ctNew, 14 + 22), newNodes = ctNew.length / ns;
if (newNodes > 2048) fail('catalog too big for one map record');
w32(ctNew, 14 + 22, newNodes); w32(ctNew, 14 + 26, r32(ctNew, 14 + 26) + newNodes - oldNodes);
const ctAt = store(ctNew);
let files = 0;
leaves(ctNew, (nd, o) => {
  let r = o + 1 + nd[o]; r += r & 1;
  if (nd[r] !== 2) return;                     // file records only
  const id = r32(nd, r + 20);
  for (const [fork, lg, py, st, ext] of [['d', 26, 30, 24, 74], ['r', 36, 40, 34, 86]]) {
    const py0 = r32(nd, r + py);
    const first = [0, 1, 2].map(i => [r16(nd, r + ext + i * 4), r16(nd, r + ext + 2 + i * 4)]).filter(e => e[1]);
    const data = readFork(first, overflow.get(fork + ':' + id) || [], py0);
    const [s, n, p] = store(data);
    w16(nd, r + st, 0); w32(nd, r + py, p);
    putExt(nd, r + ext, s, n);
  }
  files++;
});
// The forks were copied into a buffer of the catalog before being rewritten: store it again
// at the same place, now that the file records point to the new extents.
nv.set(ctNew, alSt * 512 + ctAt[0] * al);

/* ---------- MDB, bitmap, partition map ---------- */
nv.set(vol.subarray(0, 1024), 0);              // boot blocks
const m = nv.subarray(1024, 1536);
m.set(mdb);
w16(m, 0x0e, 3); w16(m, 0x10, 0);              // bitmap start, next allocation search
w16(m, 0x12, nBlks); w32(m, 0x14, al);
w32(m, 0x18, Math.max(al, Math.ceil(r32(mdb, 0x18) / al) * al));       // default clump
w16(m, 0x1c, alSt); w16(m, 0x22, nBlks - next);
for (const o of [0x4a, 0x4e]) w32(m, o, Math.max(al, Math.ceil(r32(mdb, o) / al) * al));   // B-tree clumps
w32(m, 0x82, xtNew[2]); putExt(m, 0x86, xtNew[0], xtNew[1]);
w32(m, 0x92, ctAt[2]); putExt(m, 0x96, ctAt[0], ctAt[1]);
for (const b of used) nv[3 * 512 + (b >> 3)] |= 0x80 >> (b & 7);
nv.set(m, newCount * 512 - 1024);              // alternate MDB

dst.set(src.subarray(0, hp.start * 512), 0);   // DDM, map, driver
w32(dst, 4, newTotal);
let free = parts.find(p => p.type === 'Apple_Free');
w32(dst, hp.blk * 512 + 12, newCount); w32(dst, hp.blk * 512 + 0x54, newCount);
if (free) {                                    // the free space at the end is now in the volume
  const keep = parts.filter(p => p !== free);
  const entries = keep.map(p => src.slice(p.blk * 512, p.blk * 512 + 512));
  dst.fill(0, 512, 64 * 512);
  entries.forEach((e, i) => { w32(e, 4, keep.length); dst.set(e, 512 * (1 + i)); });
  // the HFS entry was patched above in the old position: patch it again in the new one
  const i = keep.indexOf(hp);
  w32(dst, 512 * (1 + i) + 12, newCount); w32(dst, 512 * (1 + i) + 0x54, newCount);
}
fs.writeFileSync(outPath, dst);
console.log(`${inPath}: ${files} files, ${oldAl}-byte blocks -> ${outPath}: ${(newTotal * 512 / 1048576).toFixed(1)} MB, ` +
  `${al}-byte blocks, ${nBlks} blocks, ${nBlks - next} free (${((nBlks - next) * al / 1048576).toFixed(1)} MB)`);
