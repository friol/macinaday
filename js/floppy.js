// 400K / 800K Macintosh floppy disks: image parsing (DiskCopy 4.2 or raw), GCR track
// encoding for the IWM, decoding of what the Mac writes back, and export.
// Layout and checksums follow the Sony GCR format (see MAME's ap_dsk35.cpp / flopimg.cpp).
// 1.44 MB disks (disk.hd, SuperDrive only): IBM MFM format, 80 tracks x 2 sides x 18 sectors
// of 512 bytes; mfmTrack gives a side as a ring of 12500 bytes (500 kbit/s, 300 rpm), each
// a byte | MARK for the A1/C2 sync marks, and mfmCommit reads back what the Mac wrote.
'use strict';

const FLOPPY = (() => {
  const TRACKS = 80;
  const HD_SIZE = 1474560, MFM_LEN = 12500, MARK = 0x100;
  const sectorsOn = t => 12 - Math.min(4, t >> 4);    // 12, 11, 10, 9, 8 sectors per zone

  // 6-and-2 GCR: 64 disk bytes for the 6-bit values, and the reverse table.
  const GCR = [
    0x96, 0x97, 0x9A, 0x9B, 0x9D, 0x9E, 0x9F, 0xA6, 0xA7, 0xAB, 0xAC, 0xAD, 0xAE, 0xAF, 0xB2, 0xB3,
    0xB4, 0xB5, 0xB6, 0xB7, 0xB9, 0xBA, 0xBB, 0xBC, 0xBD, 0xBE, 0xBF, 0xCB, 0xCD, 0xCE, 0xCF, 0xD3,
    0xD6, 0xD7, 0xD9, 0xDA, 0xDB, 0xDC, 0xDD, 0xDE, 0xDF, 0xE5, 0xE6, 0xE7, 0xE9, 0xEA, 0xEB, 0xEC,
    0xED, 0xEE, 0xEF, 0xF2, 0xF3, 0xF4, 0xF5, 0xF6, 0xF7, 0xF9, 0xFA, 0xFB, 0xFC, 0xFD, 0xFE, 0xFF];
  const UNGCR = new Int16Array(256).fill(-1);
  GCR.forEach((v, i) => UNGCR[v] = i);

  // Number of the first block of a track / side.
  function blockOf(disk, track, side) {
    let b = 0;
    for (let t = 0; t < track; t++) b += sectorsOn(t) * disk.sides;
    return b + side * sectorsOn(track);
  }

  // Build a disk object from file bytes. Returns null if the size is not a known format.
  function parse(bytes, name) {
    let data = null, tags = null, kind = 'raw', format = 0;
    const n = bytes.length;
    if (n === 409600 || n === 819200 || n === HD_SIZE) data = bytes;
    else if (n >= 84 && bytes[0x52] === 0x01 && bytes[0x53] === 0x00 && bytes[0] < 64) {
      // DiskCopy 4.2: 84-byte header, then data, then 12-byte tags per sector.
      const dsize = ((bytes[0x40] << 24) | (bytes[0x41] << 16) | (bytes[0x42] << 8) | bytes[0x43]) >>> 0;
      const tsize = ((bytes[0x44] << 24) | (bytes[0x45] << 16) | (bytes[0x46] << 8) | bytes[0x47]) >>> 0;
      if ((dsize === 409600 || dsize === 819200 || dsize === HD_SIZE) && 84 + dsize <= n) {
        data = bytes.subarray(84, 84 + dsize);
        if (tsize && 84 + dsize + tsize <= n) tags = bytes.subarray(84 + dsize, 84 + dsize + tsize);
        kind = 'dc42';
        format = bytes[0x51];
      }
    }
    if (!data) return null;
    if (data.length === HD_SIZE) {
      const disk = { name: name || 'Disk', kind, hd: true, sides: 2, blocks: 2880, format: 0x22,
        data: new Uint8Array(data), tags: new Uint8Array(0), dirty: false, locked: false, cache: new Map(), mcache: new Map() };
      if (kind === 'dc42') disk.label = String.fromCharCode.apply(null, bytes.subarray(1, 1 + bytes[0]));
      return disk;
    }
    const sides = data.length === 819200 ? 2 : 1;
    const blocks = data.length / 512;
    const disk = {
      name: name || 'Disk', kind, sides, blocks,
      format: format || (sides === 2 ? 0x22 : 0x02),
      data: new Uint8Array(819200), tags: new Uint8Array(1600 * 12),
      dirty: false, locked: false, cache: new Map()
    };
    disk.data.set(data);
    if (tags) disk.tags.set(tags.subarray(0, blocks * 12));
    if (kind === 'dc42') disk.label = String.fromCharCode.apply(null, bytes.subarray(1, 1 + bytes[0]));
    return disk;
  }

  // A blank 800K disk, or 1.44 MB with hd (the Finder offers to initialize it).
  function blank(name, hd) {
    if (hd) return { name: name || 'Blank disk', kind: 'dc42', hd: true, sides: 2, blocks: 2880, format: 0x22,
      data: new Uint8Array(HD_SIZE), tags: new Uint8Array(0), dirty: true, locked: false, cache: new Map(), mcache: new Map(), blank: true };
    return {
      name: name || 'Blank disk', kind: 'dc42', sides: 2, blocks: 1600, format: 0x22,
      data: new Uint8Array(819200), tags: new Uint8Array(1600 * 12), dirty: true, locked: false, cache: new Map(), blank: true
    };
  }

  // Encode one sector (12 tag bytes + 512 data bytes) into 703 GCR bytes (699 data + 4 checksum).
  function encodeSector(src, out, o) {
    let ca = 0, cb = 0, cc = 0;
    for (let i = 0; i < 175; i++) {
      let va = src[3 * i], vb = src[3 * i + 1], vc = i !== 174 ? src[3 * i + 2] : 0;
      cc = ((cc << 1) | (cc >> 7)) & 0xff;
      const suma = ca + va + (cc & 1);
      ca = suma & 0xff;
      va ^= cc;
      const sumb = cb + vb + (suma >> 8);
      cb = sumb & 0xff;
      vb ^= ca;
      if (i !== 174) cc = (cc + vc + (sumb >> 8)) & 0xff;
      vc ^= cb;
      out[o++] = GCR[((va >> 2) & 0x30) | ((vb >> 4) & 0x0c) | ((vc >> 6) & 0x03)];
      out[o++] = GCR[va & 0x3f];
      out[o++] = GCR[vb & 0x3f];
      if (i !== 174) out[o++] = GCR[vc & 0x3f];
    }
    out[o++] = GCR[((ca >> 2) & 0x30) | ((cb >> 4) & 0x0c) | ((cc >> 6) & 0x03)];
    out[o++] = GCR[ca & 0x3f];
    out[o++] = GCR[cb & 0x3f];
    out[o++] = GCR[cc & 0x3f];
    return o;
  }

  // Decode 703 GCR bytes at buf[o] into 524 bytes. Returns null on a bad byte or checksum.
  function decodeSector(buf, o) {
    const out = new Uint8Array(524);
    let ca = 0, cb = 0, cc = 0;
    const g = () => { const v = o < buf.length ? UNGCR[buf[o++]] : -1; if (v < 0) throw 0; return v; };
    try {
      for (let i = 0; i < 175; i++) {
        const e0 = g(), e1 = g(), e2 = g(), e3 = i < 174 ? g() : 0;
        let va = ((e0 << 2) & 0xc0) | e1, vb = ((e0 << 4) & 0xc0) | e2, vc = ((e0 << 6) & 0xc0) | e3;
        cc = ((cc << 1) | (cc >> 7)) & 0xff;
        va ^= cc;
        const suma = ca + va + (cc & 1);
        ca = suma & 0xff;
        vb ^= ca;
        const sumb = cb + vb + (suma >> 8);
        cb = sumb & 0xff;
        vc ^= cb;
        out[3 * i] = va;
        out[3 * i + 1] = vb;
        if (i !== 174) { cc = (cc + vc + (sumb >> 8)) & 0xff; out[3 * i + 2] = vc; }
      }
      const e0 = g(), e1 = g(), e2 = g(), e3 = g();
      const va = ((e0 << 2) & 0xc0) | e1, vb = ((e0 << 4) & 0xc0) | e2, vc = ((e0 << 6) & 0xc0) | e3;
      if (va !== ca || vb !== cb || vc !== cc) return null;
    } catch (e) { return null; }
    return out;
  }

  // The GCR byte stream of one track side, as the IWM sees it (cached until written).
  // The track is a ring as long as one revolution: 2 us bit cells, so 60 / rpm / 16 us bytes.
  // Writes that run past the end wrap over the start, as on a real disk (the Sony driver
  // relies on this when it formats: it shrinks the gaps until the track fits).
  const CAPACITY = [394, 429, 472, 525, 590].map(rpm => Math.floor(60 / rpm / 16e-6));

  function track(disk, t, side) {
    const key = t * 2 + side;
    let tr = disk.cache.get(key);
    if (tr) return tr;
    const ns = sectorsOn(t);
    const buf = new Uint8Array(CAPACITY[Math.min(4, t >> 4)]).fill(0xff);
    disk.cache.set(key, buf);
    if (side >= disk.sides || disk.hd) return buf;   // unused side of a 400K disk, or an MFM disk: no marks
    // 2:1 interleave: logical sector s sits in physical slot order[s].
    const slot = new Array(ns);
    let si = 0;
    for (let s = 0; s < ns; s++) { slot[si] = s; si = (si + 2) % ns; if (si === 0) si++; }
    let o = 100;
    const first = blockOf(disk, t, side);
    const sec = new Uint8Array(524);
    const sideByte = ((t >> 6) & 1) | (side ? 0x20 : 0);
    for (let p = 0; p < ns; p++) {
      const s = slot[p];
      for (let i = 0; i < 20; i++) buf[o++] = 0xff;
      buf[o++] = 0xd5; buf[o++] = 0xaa; buf[o++] = 0x96;
      buf[o++] = GCR[t & 0x3f]; buf[o++] = GCR[s]; buf[o++] = GCR[sideByte]; buf[o++] = GCR[disk.format & 0x3f];
      buf[o++] = GCR[(t ^ s ^ sideByte ^ disk.format) & 0x3f];
      buf[o++] = 0xde; buf[o++] = 0xaa; buf[o++] = 0xff;
      for (let i = 0; i < 6; i++) buf[o++] = 0xff;
      buf[o++] = 0xd5; buf[o++] = 0xaa; buf[o++] = 0xad; buf[o++] = GCR[s];
      const b = first + s;
      sec.set(disk.tags.subarray(b * 12, b * 12 + 12), 0);
      sec.set(disk.data.subarray(b * 512, b * 512 + 512), 12);
      o = encodeSector(sec, buf, o);
      buf[o++] = 0xde; buf[o++] = 0xaa; buf[o++] = 0xff;
    }
    return buf;
  }

  // The Mac wrote on a track ring: read back every sector that has a valid address field
  // followed by a valid data field, and store it in the image. Returns the sectors stored.
  function commit(disk, t, side) {
    const ring = disk.cache.get(t * 2 + side);
    if (!ring || disk.hd) return 0;
    const n = ring.length, buf = new Uint8Array(n * 2);
    buf.set(ring); buf.set(ring, n);                 // two turns, so fields across the seam read whole
    const ns = sectorsOn(t);
    let stored = 0;
    for (let i = 0; i < n; i++) {
      if (buf[i] !== 0xd5 || buf[i + 1] !== 0xaa || buf[i + 2] !== 0x96) continue;
      const tr = UNGCR[buf[i + 3]], s = UNGCR[buf[i + 4]], sb = UNGCR[buf[i + 5]], f = UNGCR[buf[i + 6]], ck = UNGCR[buf[i + 7]];
      if (tr < 0 || s < 0 || sb < 0 || f < 0 || ck !== ((tr ^ s ^ sb ^ f) & 0x3f)) continue;
      if ((tr | ((sb & 1) << 6)) !== t || ((sb >> 5) & 1) !== side || s >= ns) continue;
      // The data field follows within a few sync bytes.
      for (let j = i + 8; j < i + 80; j++) {
        if (buf[j] === 0xd5 && buf[j + 1] === 0xaa && buf[j + 2] === 0xad) {
          const sec = decodeSector(buf, j + 4);
          if (sec) {
            if (f !== disk.format) { disk.format = f; disk.sides = f & 0x20 ? 2 : 1; }
            if (side < disk.sides) {
              const b = blockOf(disk, t, side) + s;
              disk.tags.set(sec.subarray(0, 12), b * 12);
              disk.data.set(sec.subarray(12), b * 512);
              stored++;
            }
          }
          break;
        }
        if (buf[j] === 0xd5 && buf[j + 1] === 0xaa && buf[j + 2] === 0x96) break;
      }
    }
    disk.dirty = true;
    disk.rev = (disk.rev || 0) + 1;
    disk.blocks = disk.sides === 2 ? 1600 : 800;
    return stored;
  }

  // Bytes of the disk in its original kind (DiskCopy 4.2 with fresh checksums, or raw).
  function save(disk) {
    if (disk.hd) {
      const data = disk.data.subarray(0, HD_SIZE);
      return disk.kind === 'raw' ? data.slice() : dc42(disk, data, new Uint8Array(0), 3, 0x22);
    }
    const size = disk.blocks * 512, tsize = disk.blocks * 12;
    const data = disk.data.subarray(0, size), tags = disk.tags.subarray(0, tsize);
    if (disk.kind === 'raw') return data.slice();
    return dc42(disk, data, tags, disk.sides === 2 ? 1 : 0, disk.sides === 2 ? 0x22 : 0x02);
  }
  // A DiskCopy 4.2 file: header (name, sizes, checksums, disk and format bytes), data, tags.
  function dc42(disk, data, tags, diskByte, formatByte) {
    const size = data.length, tsize = tags.length;
    const out = new Uint8Array(84 + size + tsize);
    const name = (disk.label || (disk.name || 'Disk').replace(/\.[^.]*$/, '')).slice(0, 63);
    out[0] = name.length;
    for (let i = 0; i < name.length; i++) out[1 + i] = name.charCodeAt(i) & 0x7f;
    const put32 = (o, v) => { out[o] = v >>> 24; out[o + 1] = (v >> 16) & 255; out[o + 2] = (v >> 8) & 255; out[o + 3] = v & 255; };
    const sum = (b, skip) => {
      let c = 0;
      for (let i = skip; i + 1 < b.length; i += 2) { c = (c + ((b[i] << 8) | b[i + 1])) >>> 0; c = ((c >>> 1) | ((c & 1) << 31)) >>> 0; }
      return c;
    };
    put32(0x40, size); put32(0x44, tsize);
    put32(0x48, sum(data, 0)); put32(0x4c, sum(tags, 12));   // the tag checksum skips the first sector
    out[0x50] = diskByte;
    out[0x51] = formatByte;
    out[0x52] = 0x01; out[0x53] = 0x00;
    out.set(data, 84); out.set(tags, 84 + size);
    return out;
  }

  /* ---- 1.44 MB MFM ---- */
  // CRC-CCITT (polynomial $1021, from $FFFF), as the disk controller computes it: after the
  // three A1 marks it is $CDB4.
  function crc16(c, b) {
    c ^= b << 8;
    for (let i = 0; i < 8; i++) c = c & 0x8000 ? ((c << 1) ^ 0x1021) & 0xffff : (c << 1) & 0xffff;
    return c;
  }
  // One side of a track: gap, index mark (C2 C2 C2 FC), then for each sector an ID field
  // (A1 A1 A1 FE, cylinder, head, sector 1-18, size 2, CRC) and a data field (A1 A1 A1 FB,
  // 512 bytes, CRC), with 4E gaps and 00 sync bytes in between.
  function mfmTrack(disk, t, side) {
    const key = t * 2 + side;
    if (!disk.mcache) disk.mcache = new Map();
    let tr = disk.mcache.get(key);
    if (tr) return tr;
    const buf = new Uint16Array(MFM_LEN).fill(0x4e);
    disk.mcache.set(key, buf);
    if (!disk.hd) return buf;                      // an 800K disk has no MFM marks
    let o = 0;
    const put = (v, n) => { for (let i = 0; i < (n || 1); i++) buf[o++] = v; };
    put(0x4e, 80); put(0, 12); put(MARK | 0xc2, 3); put(0xfc); put(0x4e, 50);
    for (let s = 1; s <= 18; s++) {
      put(0, 12); put(MARK | 0xa1, 3);
      let c = 0xcdb4;
      for (const b of [0xfe, t, side, s, 2]) { put(b); c = crc16(c, b); }
      put(c >> 8); put(c & 0xff);
      put(0x4e, 22); put(0, 12); put(MARK | 0xa1, 3);
      put(0xfb); c = crc16(0xcdb4, 0xfb);
      const base = ((t * 2 + side) * 18 + s - 1) * 512;
      for (let i = 0; i < 512; i++) { const b = disk.data[base + i]; put(b); c = crc16(c, b); }
      put(c >> 8); put(c & 0xff);
      put(0x4e, 84);
    }
    return buf;
  }
  // Store every sector of a written MFM ring that has a valid ID field and data field.
  function mfmCommit(disk, t, side) {
    const ring = disk.mcache && disk.mcache.get(t * 2 + side);
    if (!ring || !disk.hd) return 0;
    const n = ring.length, buf = new Uint16Array(n * 2 + 600);
    buf.set(ring); buf.set(ring, n); buf.set(ring.subarray(0, 600), 2 * n);
    let stored = 0;
    const field = (i, kind) => buf[i] === (MARK | 0xa1) && buf[i + 1] === kind;
    for (let i = 0; i < n; i++) {
      if (!field(i, 0xfe)) continue;
      let c = 0xcdb4;
      for (let k = 1; k <= 7; k++) c = crc16(c, buf[i + k] & 0xff);
      if (c) continue;
      const cyl = buf[i + 2], head = buf[i + 3], sec = buf[i + 4];
      if (cyl !== t || head !== side || sec < 1 || sec > 18) continue;
      for (let j = i + 8; j < i + 80; j++) {
        if (field(j, 0xfe)) break;
        if (!field(j, 0xfb)) continue;
        let d = 0xcdb4;
        for (let k = 1; k <= 515; k++) d = crc16(d, buf[j + k] & 0xff);
        if (!d) {
          const base = ((t * 2 + side) * 18 + sec - 1) * 512;
          for (let k = 0; k < 512; k++) disk.data[base + k] = buf[j + 2 + k] & 0xff;
          stored++;
        }
        break;
      }
    }
    disk.dirty = true;
    disk.rev = (disk.rev || 0) + 1;
    return stored;
  }

  return { TRACKS, CAPACITY, HD_SIZE, MFM_LEN, MARK, sectorsOn, parse, blank, track, commit, mfmTrack, mfmCommit, crc16, save, encodeSector, decodeSector, GCR, UNGCR };
})();

if (typeof module !== 'undefined') module.exports = FLOPPY;
