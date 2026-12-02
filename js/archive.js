// Archives: ZIP (with AppleDouble "._" companions), classic StuffIt ("SIT!", StuffIt 1.5-4:
// methods 0 none, 1 RLE, 2 LZW, 3 Huffman, 13 LZ+Huffman), MacBinary and BinHex 4.0.
// ARCHIVE.expand() unpacks them (recursively) into Mac files with data and resource forks;
// ARCHIVE.toDisks() turns the result into floppies: disk images found inside are used as they
// are, other files are copied onto new 800K HFS disks (or one HFS hard disk for big files).
// The StuffIt formats follow XADMaster (The Unarchiver, LGPL 2.1).
'use strict';

const ARCHIVE = (() => {
  const u16 = (b, o) => (b[o] << 8) | b[o + 1];
  const u32 = (b, o) => ((b[o] << 24) | (b[o + 1] << 16) | (b[o + 2] << 8) | b[o + 3]) >>> 0;
  const le16 = (b, o) => b[o] | (b[o + 1] << 8);
  const le32 = (b, o) => (b[o] | (b[o + 1] << 8) | (b[o + 2] << 16) | (b[o + 3] << 24)) >>> 0;
  const str = (b, o, n) => String.fromCharCode.apply(null, b.subarray(o, o + n));
  // Mac OS Roman <-> Unicode, for file names (StuffIt 5 stores them in UTF-8).
  const MAC_HIGH = 'ÄÅÇÉÑÖÜáàâäãåçéèêëíìîïñóòôöõúùûü†°¢£§•¶ß®©™´¨≠ÆØ∞±≤≥¥µ∂∑∏π∫ªºΩæø¿¡¬√ƒ≈∆«»…\u00a0ÀÃÕŒœ–—“”‘’÷◊ÿŸ⁄€‹›ﬁﬂ‡·‚„‰ÂÊÁËÈÍÎÏÌÓÔ\uf8ffÒÚÛÙıˆ˜¯˘˙˚¸˝˛ˇ';
  function macDecode(b) { let r = ''; for (const c of b) r += c < 128 ? String.fromCharCode(c) : MAC_HIGH[c - 128]; return r; }
  function macEncode(text) {
    const out = [];
    for (const ch of text) { const c = ch.charCodeAt(0); if (c < 128) out.push(c); else { const k = MAC_HIGH.indexOf(ch); out.push(k >= 0 ? 128 + k : 0x3f); } }
    return Uint8Array.from(out);
  }
  const macStr = (b, o, n) => macDecode(b.subarray(o, o + n));
  function nameUtf8(b, o, n) {
    try { return new TextDecoder('utf-8', { fatal: true }).decode(b.subarray(o, o + n)); } catch (e) { return macStr(b, o, n); }
  }
  const fourcc = (b, o) => str(b, o, 4);

  // CRC-16 (polynomial $A001, as StuffIt) and CRC-16/XMODEM (BinHex).
  const CRC_A001 = new Uint16Array(256), CRC_1021 = new Uint16Array(256);
  for (let i = 0; i < 256; i++) {
    let c = i;
    for (let k = 0; k < 8; k++) c = c & 1 ? (c >>> 1) ^ 0xa001 : c >>> 1;
    CRC_A001[i] = c;
    let x = i << 8;
    for (let k = 0; k < 8; k++) x = x & 0x8000 ? ((x << 1) ^ 0x1021) & 0xffff : (x << 1) & 0xffff;
    CRC_1021[i] = x;
  }
  function crc16(b) { let c = 0; for (let i = 0; i < b.length; i++) c = CRC_A001[(c ^ b[i]) & 0xff] ^ (c >>> 8); return c; }
  function crcXmodem(b, c) { c = c || 0; for (let i = 0; i < b.length; i++) c = (CRC_1021[((c >> 8) ^ b[i]) & 0xff] ^ (c << 8)) & 0xffff; return c; }

  /* ---------- bit readers ---------- */
  // Least significant bit first (StuffIt 13, LZW).
  function bitsLE(b, pos) {
    let bit = 0;
    return {
      bit() { if (pos >= b.length) throw new Error('unexpected end of data'); const v = (b[pos] >> bit) & 1; if (++bit === 8) { bit = 0; pos++; } return v; },
      bits(n) { let v = 0; for (let i = 0; i < n; i++) v |= this.bit() << i; return v >>> 0; },
      skip(n) { for (let i = 0; i < n; i++) this.bit(); },
      get atEnd() { return pos >= b.length; }
    };
  }
  // Most significant bit first (StuffIt 3).
  function bitsBE(b, pos) {
    let bit = 7;
    return {
      bit() { if (pos >= b.length) throw new Error('unexpected end of data'); const v = (b[pos] >> bit) & 1; if (--bit < 0) { bit = 7; pos++; } return v; },
      bits(n) { let v = 0; for (let i = 0; i < n; i++) v = (v << 1) | this.bit(); return v; }
    };
  }

  // A prefix code as a binary tree: node n has children kids[2n], kids[2n+1]; leaves < 0.
  function makeTree() {
    const t = { kids: [-1, -1], add(bitsList, value) {
      let n = 0;
      for (let i = 0; i < bitsList.length; i++) {
        const k = 2 * n + bitsList[i];
        if (i === bitsList.length - 1) { t.kids[k] = -2 - value; return; }
        if (t.kids[k] === -1) { t.kids[k] = t.kids.length / 2; t.kids.push(-1, -1); }
        else if (t.kids[k] < -1) throw new Error('bad prefix code');
        n = t.kids[k];
      }
    } };
    return t;
  }
  function decode(t, br) {
    let n = 0;
    for (;;) {
      const k = t.kids[2 * n + br.bit()];
      if (k < -1) return -2 - k;
      if (k === -1) throw new Error('invalid prefix code');
      n = k;
    }
  }
  // Canonical code from lengths, shortest codes made of zeros, high bit read first.
  function canonical(lengths) {
    const t = makeTree();
    let code = 0;
    for (let len = 1; len <= 32; len++) {
      for (let i = 0; i < lengths.length; i++) {
        if (lengths[i] !== len) continue;
        const bl = [];
        for (let k = len - 1; k >= 0; k--) bl.push((code >>> k) & 1);
        t.add(bl, i);
        code++;
      }
      code <<= 1;
    }
    return t;
  }

  /* ---------- StuffIt decompressors ---------- */
  function rle90(src, outLen) {
    const out = new Uint8Array(outLen);
    let o = 0, i = 0, last = 0;
    while (o < outLen && i < src.length) {
      const b = src[i++];
      if (b !== 0x90) { out[o++] = last = b; continue; }
      const c = src[i++];
      if (c === 0) { out[o++] = last = 0x90; continue; }
      for (let k = 0; k < c - 1 && o < outLen; k++) out[o++] = last;
    }
    return out;
  }

  // Unix "compress" LZW, 14 bits, block mode (StuffIt method 2).
  function lzw(src, outLen) {
    const out = new Uint8Array(outLen);
    const MAX = 1 << 14;
    const parent = new Int32Array(MAX), chr = new Uint8Array(MAX);
    for (let i = 0; i < 256; i++) { parent[i] = -1; chr[i] = i; }
    let num, prev, size, count = 0, o = 0;
    const clear = () => { num = 257; prev = -1; size = 9; };
    clear();
    const first = s => { while (parent[s] >= 0) s = parent[s]; return chr[s]; };
    const br = bitsLE(src, 0);
    const stack = new Uint8Array(MAX);
    while (o < outLen && !br.atEnd) {
      let s = br.bits(size);
      count++;
      if (s === 256) {                         // clear: skip the rest of the group of 8 codes
        if (count % 8) br.skip(size * (8 - count % 8));
        clear(); count = 0;
        continue;
      }
      if (prev < 0) { if (s >= num) throw new Error('bad LZW code'); prev = s; }
      else {
        let post;
        if (s < num) post = first(s);
        else if (s === num) post = first(prev);
        else throw new Error('bad LZW code');
        if (num < MAX) {
          parent[num] = prev; chr[num] = post; num++;
          if (num < MAX && (num & (num - 1)) === 0) size++;
        }
        prev = s;
      }
      let n = 0;
      for (let x = prev; x >= 0; x = parent[x]) stack[n++] = chr[x];
      while (n > 0 && o < outLen) out[o++] = stack[--n];
    }
    return out;
  }

  // Static Huffman tree stored in front of the data (StuffIt method 3).
  function huffman(src, outLen) {
    const br = bitsBE(src, 0);
    const t = makeTree();
    const out = new Uint8Array(outLen);
    if (br.bit() === 1) return out.fill(br.bits(8));     // a one-symbol tree takes no bits per byte
    const walk = path => {
      if (br.bit() === 1) t.add(path, br.bits(8));
      else { walk(path.concat(0)); walk(path.concat(1)); }
    };
    walk([0]); walk([1]);
    for (let o = 0; o < outLen; o++) out[o] = decode(t, br);
    return out;
  }

  // StuffIt 3 "LZ+Huffman" (method 13): LZSS with a 64K window and three prefix codes.
  const META_CODES = [0x5d8, 0x058, 0x040, 0x0c0, 0x000, 0x078, 0x02b, 0x014, 0x00c, 0x01c, 0x01b, 0x00b, 0x010, 0x020,
    0x038, 0x018, 0x0d8, 0xbd8, 0x180, 0x680, 0x380, 0xf80, 0x780, 0x480, 0x080, 0x280, 0x3d8, 0xfd8, 0x7d8, 0x9d8,
    0x1d8, 0x004, 0x001, 0x002, 0x007, 0x003, 0x008];
  const META_LENGTHS = [11, 8, 8, 8, 8, 7, 6, 5, 5, 5, 5, 6, 5, 6, 7, 7, 9, 12, 10, 11, 11, 12, 12, 11, 11, 11, 12, 12, 12, 12, 12, 5, 2, 2, 3, 4, 5];
  let metaTree = null;
  function sit13(src, outLen) {
    const val = src[0], kind = val >> 4;
    const br = bitsLE(src, 1);
    let first, second, offs;
    if (kind === 0) {
      if (!metaTree) {
        metaTree = makeTree();
        META_CODES.forEach((c, i) => { const bl = []; for (let k = 0; k < META_LENGTHS[i]; k++) bl.push((c >> k) & 1); metaTree.add(bl, i); });
      }
      const parse = n => {
        const lengths = new Int32Array(n + 80);
        let length = 0;
        for (let i = 0; i < n; i++) {
          const v = decode(metaTree, br);
          switch (v) {
            case 31: length = -1; break;
            case 32: length++; break;
            case 33: length--; break;
            case 34: if (br.bit()) lengths[i++] = length; break;
            case 35: { let r = br.bits(3) + 2; while (r--) lengths[i++] = length; break; }
            case 36: { let r = br.bits(6) + 10; while (r--) lengths[i++] = length; break; }
            default: length = v + 1;
          }
          lengths[i] = length;
        }
        return canonical(Array.from(lengths.subarray(0, n)));
      };
      first = parse(321);
      second = (val & 8) ? first : parse(321);
      offs = parse((val & 7) + 10);
    } else if (kind < 6) {
      const T = SIT13_TABLES[kind - 1];
      first = canonical(T[0]); second = canonical(T[1]); offs = canonical(T[2]);
    } else throw new Error('bad StuffIt 13 header');

    const out = new Uint8Array(outLen);
    let o = 0, cur = first;
    while (o < outLen) {
      const v = decode(cur, br);
      if (v < 0x100) { out[o++] = v; cur = first; continue; }
      cur = second;
      let len;
      if (v < 0x13e) len = v - 0x100 + 3;
      else if (v === 0x13e) len = br.bits(10) + 65;
      else if (v === 0x13f) len = br.bits(15) + 65;
      else break;                                         // 0x140: end of stream
      const bl = decode(offs, br);
      const dist = bl === 0 ? 1 : bl === 1 ? 2 : (1 << (bl - 1)) + br.bits(bl - 1) + 1;
      for (let k = 0; k < len && o < outLen; k++, o++) out[o] = o - dist >= 0 ? out[o - dist] : 0;
    }
    return out;
  }

  // CRC-32 (Arsenic checks its output with it).
  const CRC32 = new Int32Array(256);
  for (let i = 0; i < 256; i++) { let c = i; for (let k = 0; k < 8; k++) c = c & 1 ? (c >>> 1) ^ 0xedb88320 : c >>> 1; CRC32[i] = c; }

  // StuffIt 5 "Arsenic" (method 15): adaptive arithmetic coding of a move-to-front stream
  // with zero-run codes, blocks undone by an inverse Burrows-Wheeler transform, then a
  // run-length stage (four equal bytes and a count).
  function arsenic(src, outLen) {
    const br = bitsBE(src, 0);
    const HALF = 1 << 24;
    let range = 1 << 25, code = br.bits(26);
    const model = (first, last, inc, limit) => {
      const n = last - first + 1;
      return { first, n, inc, limit, freq: new Int32Array(n).fill(inc), tot: inc * n };
    };
    const reset = m => { m.freq.fill(m.inc); m.tot = m.inc * m.n; };
    const symbol = m => {
      const r = Math.floor(range / m.tot), f = Math.floor(code / r);
      let cum = 0, n;
      for (n = 0; n < m.n - 1; n++) { if (cum + m.freq[n] > f) break; cum += m.freq[n]; }
      const low = r * cum;
      code -= low;
      if (cum + m.freq[n] === m.tot) range -= low; else range = m.freq[n] * r;
      while (range <= HALF) { range *= 2; code = code * 2 + br.bit(); }
      m.freq[n] += m.inc; m.tot += m.inc;
      if (m.tot > m.limit) { m.tot = 0; for (let i = 0; i < m.n; i++) { m.freq[i] = (m.freq[i] + 1) >> 1; m.tot += m.freq[i]; } }
      return n + m.first;
    };
    const bitString = (m, bits) => { let v = 0; for (let i = 0; i < bits; i++) if (symbol(m)) v |= 1 << i; return v >>> 0; };

    const initial = model(0, 1, 1, 256), selector = model(0, 10, 8, 1024);
    const mtfModels = [model(2, 3, 8, 1024), model(4, 7, 4, 1024), model(8, 15, 4, 1024), model(16, 31, 4, 1024),
      model(32, 63, 2, 1024), model(64, 127, 2, 1024), model(128, 255, 1, 1024)];
    if (bitString(initial, 8) !== 0x41 || bitString(initial, 8) !== 0x73) throw new Error('bad Arsenic stream');
    const blockBits = bitString(initial, 4) + 9, blockSize = 1 << blockBits;
    const block = new Uint8Array(blockSize), transform = new Uint32Array(blockSize);
    const mtf = new Uint8Array(256);
    let endOfBlocks = symbol(initial), compCrc = 0;
    let numBytes = 0, byteCount = 0, ti = 0, randomized = 0, randIndex = 0, randCount = 0;

    function readBlock() {
      for (let i = 0; i < 256; i++) mtf[i] = i;
      const fromMtf = s => { const v = mtf[s]; mtf.copyWithin(1, 0, s); mtf[0] = v; return v; };
      randomized = symbol(initial);
      ti = bitString(initial, blockBits);
      numBytes = 0;
      for (;;) {
        let sel = symbol(selector);
        if (sel === 0 || sel === 1) {                      // run of zeros, counted in base 2
          let state = 1, zeros = 0;
          while (sel < 2) { zeros += sel === 0 ? state : 2 * state; state *= 2; sel = symbol(selector); }
          if (numBytes + zeros > blockSize) throw new Error('bad Arsenic block');
          block.fill(fromMtf(0), numBytes, numBytes + zeros);
          numBytes += zeros;
        }
        if (sel === 10) break;
        const s = sel === 2 ? 1 : symbol(mtfModels[sel - 3]);
        if (numBytes >= blockSize) throw new Error('bad Arsenic block');
        block[numBytes++] = fromMtf(s);
      }
      if (ti >= numBytes) throw new Error('bad Arsenic block');
      reset(selector); mtfModels.forEach(reset);
      if (symbol(initial)) { compCrc = bitString(initial, 32); endOfBlocks = 1; }
      // Inverse Burrows-Wheeler transform.
      const counts = new Int32Array(256), cum = new Int32Array(256);
      for (let i = 0; i < numBytes; i++) counts[block[i]]++;
      for (let i = 0, t = 0; i < 256; i++) { cum[i] = t; t += counts[i]; counts[i] = 0; }
      for (let i = 0; i < numBytes; i++) transform[cum[block[i]] + counts[block[i]]++] = i;
    }

    const out = new Uint8Array(outLen);
    let o = 0, repeat = 0, count = 0, last = 0, crc = -1;
    while (o < outLen) {
      let b;
      if (repeat) { repeat--; b = last; }
      else {
        if (byteCount >= numBytes) {
          if (endOfBlocks) break;
          readBlock();
          byteCount = 0; count = 0; last = 0; randIndex = 0; randCount = ARSENIC_RANDOM[0];
        }
        ti = transform[ti];
        let v = block[ti];
        if (randomized && randCount === byteCount) { v ^= 1; randIndex = (randIndex + 1) & 255; randCount += ARSENIC_RANDOM[randIndex]; }
        byteCount++;
        if (count === 4) {
          count = 0;
          if (v === 0) continue;
          repeat = v - 1; b = last;
        } else {
          if (v === last) count++; else { count = 1; last = v; }
          b = v;
        }
      }
      out[o++] = b;
      crc = CRC32[(crc ^ b) & 0xff] ^ (crc >>> 8);
    }
    if (o !== outLen || ((~crc) >>> 0) !== compCrc) throw new Error('Arsenic checksum error (the archive is damaged)');
    return out;
  }

  const METHOD_NAMES = { 5: 'LZAH', 8: 'MW', 14: 'Installer' };
  function unstuff(method, src, outLen) {
    if (method & 0x80) throw new Error('password-protected StuffIt archives are not supported');
    switch (method & 0x0f) {
      case 0: return src.slice(0, outLen);
      case 1: return rle90(src, outLen);
      case 2: return lzw(src, outLen);
      case 3: return huffman(src, outLen);
      case 13: return sit13(src, outLen);
      case 15: return arsenic(src, outLen);
    }
    throw new Error('StuffIt compression method ' + (method & 0x0f) + (METHOD_NAMES[method & 0x0f] ? ' (' + METHOD_NAMES[method & 0x0f] + ')' : '') + ' is not supported');
  }

  /* ---------- container formats ---------- */
  function isStuffIt(b) { return b.length >= 22 + 112 && str(b, 0, 4) === 'SIT!'; }
  function isStuffIt5(b) { return b.length > 100 && str(b, 0, 16) === 'StuffIt (c)1997-'; }

  // StuffIt 5 archive: entry headers ($A5A5A5A5) with folders that announce their children.
  function stuffIt5(b) {
    if (b[82] !== 5) throw new Error('unknown StuffIt 5 archive version');
    if (b[83] & 0x80) throw new Error('password-protected StuffIt archives are not supported');
    let remaining = u16(b, 92), p = u32(b, 94);
    const dirs = new Map(), files = [];
    for (let i = 0; i < remaining; i++) {
      const offs = p;
      if (u32(b, p) !== 0xa5a5a5a5) throw new Error('damaged StuffIt 5 archive');
      const version = b[p + 4], hsize = u16(b, p + 6), flags = b[p + 9];
      const created = u32(b, p + 10), modified = u32(b, p + 14), parent = u32(b, p + 26);
      const nameLen = u16(b, p + 30), dl = u32(b, p + 34), dc = u32(b, p + 38), dcrc = u16(b, p + 42);
      let q = p + 46, dm = 0, children = 0;
      if (flags & 0x40) {
        children = u16(b, q); q += 2;
        if (dl === 0xffffffff) { remaining++; p = q; continue; }   // filler entry after folders
      } else {
        dm = b[q]; const pass = b[q + 1]; q += 2;
        if (pass || (flags & 0x20)) throw new Error('password-protected StuffIt archives are not supported');
      }
      const name = nameUtf8(b, q, nameLen); q += nameLen;
      if (q < offs + hsize) { const cl = u16(b, q); q += 4 + cl; }                 // comment
      const extra = u16(b, q); q += 4;
      const type = fourcc(b, q), creator = fourcc(b, q + 4), fflags = u16(b, q + 8);
      q += 10 + (version === 1 ? 22 : 18);
      let rl = 0, rc = 0, rcrc = 0, rm = 0;
      if (extra & 1) {
        rl = u32(b, q); rc = u32(b, q + 4); rcrc = u16(b, q + 8); rm = b[q + 12];
        if (b[q + 13]) throw new Error('password-protected StuffIt archives are not supported');
        q += 14;
      }
      const path = (dirs.has(parent) ? dirs.get(parent) + ':' : '') + name;
      if (flags & 0x40) { dirs.set(offs, path); remaining += children; p = q; continue; }
      const rsrc = rl ? unstuff(rm, b.subarray(q, q + rc), rl) : new Uint8Array(0);
      const data = dl ? unstuff(dm, b.subarray(q + rc, q + rc + dc), dl) : new Uint8Array(0);
      if (rl && rm !== 15 && crc16(rsrc) !== rcrc) throw new Error('"' + name + '": resource fork checksum error (the archive is damaged)');
      if (dl && dm !== 15 && crc16(data) !== dcrc) throw new Error('"' + name + '": data fork checksum error (the archive is damaged)');
      files.push({ name, path, type, creator, flags: fflags, created, modified, data, rsrc });
      p = q + rc + dc;
    }
    return files;
  }

  // Classic StuffIt archive: 22-byte header, then 112-byte entry headers.
  function stuffIt(b) {
    const total = Math.min(b.length, u32(b, 6));
    const files = [];
    const dirs = [];
    let p = 22;
    while (p + 112 <= total) {
      const h = b.subarray(p, p + 112);
      if (u16(h, 110) !== crc16(h.subarray(0, 110))) throw new Error('damaged StuffIt archive (header checksum)');
      const rm = h[0], dm = h[1];
      const name = macStr(h, 3, Math.min(31, h[2]));
      const rl = u32(h, 84), dl = u32(h, 88), rc = u32(h, 92), dc = u32(h, 96);
      const start = p + 112;
      if ((dm & 0x6f) === 0x20 || (rm & 0x6f) === 0x20) { dirs.push(name); p = start; continue; }   // folder start
      if ((dm & 0x6f) === 0x21 || (rm & 0x6f) === 0x21) { dirs.pop(); p = start; continue; }        // folder end
      const rsrc = rl ? unstuff(rm, b.subarray(start, start + rc), rl) : new Uint8Array(0);
      const data = dl ? unstuff(dm, b.subarray(start + rc, start + rc + dc), dl) : new Uint8Array(0);
      if (rl && (rm & 0x0f) !== 15 && crc16(rsrc) !== u16(h, 100)) throw new Error('"' + name + '": resource fork checksum error (the archive is damaged)');
      if (dl && (dm & 0x0f) !== 15 && crc16(data) !== u16(h, 102)) throw new Error('"' + name + '": data fork checksum error (the archive is damaged)');
      files.push({
        name, path: dirs.concat(name).join(':'), type: fourcc(h, 66), creator: fourcc(h, 70),
        flags: u16(h, 74), created: u32(h, 76), modified: u32(h, 80), data, rsrc
      });
      p = start + rc + dc;
    }
    return files;
  }

  // MacBinary I/II/III: 128-byte header, data fork, resource fork (each padded to 128).
  function isMacBinary(b) {
    if (b.length < 128 || b[0] !== 0 || b[74] !== 0 || b[82] !== 0 || b[1] < 1 || b[1] > 63) return false;
    const dl = u32(b, 83), rl = u32(b, 87);
    if (dl > 0x7fffff || rl > 0x7fffff) return false;
    const need = 128 + Math.ceil(dl / 128) * 128 + rl;
    return b.length >= need && b.length <= need + 128 + 4096;
  }
  function macBinary(b) {
    const dl = u32(b, 83), rl = u32(b, 87), d0 = 128 + (u16(b, 120) ? Math.ceil(u16(b, 120) / 128) * 128 : 0);
    const r0 = d0 + Math.ceil(dl / 128) * 128;
    return [{
      name: macStr(b, 2, b[1]), type: fourcc(b, 65), creator: fourcc(b, 69), flags: (b[73] << 8) | b[101],
      created: u32(b, 91), modified: u32(b, 95), data: b.slice(d0, d0 + dl), rsrc: b.slice(r0, r0 + rl)
    }];
  }

  // BinHex 4.0: 6-bit text encoding, RLE ($90), header and two forks with CRCs.
  const HQX = '!"#$%&\'()*+,-012345689@ABCDEFGHIJKLMNPQRSTUVXYZ[`abcdefhijklmpqr';
  function findBinHex(b) {
    const head = str(b, 0, Math.min(b.length, 4096));
    const k = head.indexOf('(This file must be converted with BinHex');
    return k < 0 ? -1 : k;
  }
  function binHex(b) {
    let i = findBinHex(b);
    i = b.indexOf(0x3a, b.indexOf(0x29, i) + 1) + 1;     // the ':' after the comment line
    const raw = [];
    let acc = 0, n = 0;
    for (; i < b.length; i++) {
      const c = b[i];
      if (c === 0x3a) break;
      const v = HQX.indexOf(String.fromCharCode(c));
      if (v < 0) continue;                                // line breaks and spaces
      acc = (acc << 6) | v; n += 6;
      if (n >= 8) { n -= 8; raw.push((acc >> n) & 0xff); }
    }
    const out = [];
    for (let k = 0; k < raw.length; k++) {
      if (raw[k] !== 0x90) { out.push(raw[k]); continue; }
      const cnt = raw[++k];
      if (cnt === 0) out.push(0x90);
      else { const last = out[out.length - 1]; for (let r = 1; r < cnt; r++) out.push(last); }
    }
    const d = Uint8Array.from(out);
    const nl = d[0], h = 1 + nl + 1;
    const dl = u32(d, h + 10), rl = u32(d, h + 14);
    if (crcXmodem(d.subarray(0, h + 18)) !== u16(d, h + 18)) throw new Error('damaged BinHex file (header checksum)');
    const d0 = h + 20, r0 = d0 + dl + 2;
    return [{
      name: macStr(d, 1, nl), type: fourcc(d, h), creator: fourcc(d, h + 4), flags: u16(d, h + 8),
      created: 0, modified: 0, data: d.slice(d0, d0 + dl), rsrc: d.slice(r0, r0 + rl)
    }];
  }

  function isZip(b) { return b.length > 30 && le32(b, 0) === 0x04034b50; }

  // ZIP through the central directory; "._name" AppleDouble files add type, creator and
  // resource fork to their partner (macOS keeps them in __MACOSX/).
  async function zip(b, inflate) {
    let e = -1;
    for (let i = b.length - 22; i >= Math.max(0, b.length - 65557); i--) if (le32(b, i) === 0x06054b50) { e = i; break; }
    if (e < 0) throw new Error('damaged ZIP file');
    const count = le16(b, e + 10);
    let p = le32(b, e + 16);
    const entries = [];
    for (let k = 0; k < count; k++) {
      if (le32(b, p) !== 0x02014b50) throw new Error('damaged ZIP directory');
      const method = le16(b, p + 10), csize = le32(b, p + 20), size = le32(b, p + 24);
      const nl = le16(b, p + 28), xl = le16(b, p + 30), cl = le16(b, p + 32), off = le32(b, p + 42);
      const name = new TextDecoder().decode(b.subarray(p + 46, p + 46 + nl));
      p += 46 + nl + xl + cl;
      if (name.endsWith('/')) continue;
      const lp = off + 30 + le16(b, off + 26) + le16(b, off + 28);
      const comp = b.subarray(lp, lp + csize);
      let data;
      if (method === 0) data = comp.slice();
      else if (method === 8) data = await inflate(comp);
      else throw new Error('ZIP method ' + method + ' is not supported');
      if (data.length !== size) throw new Error('ZIP entry "' + name + '" did not unpack correctly');
      entries.push({ name, data });
    }
    const files = [], doubles = new Map();
    for (const en of entries) {
      const parts = en.name.split('/'), base = parts[parts.length - 1];
      if (base.startsWith('._')) { doubles.set(parts.filter(x => x !== '__MACOSX').slice(0, -1).concat(base.slice(2)).join('/'), en.data); continue; }
      if (parts[0] === '__MACOSX' || base === '.DS_Store') continue;
      files.push({ name: base, path: en.name, type: '', creator: '', flags: 0, created: 0, modified: 0, data: en.data, rsrc: new Uint8Array(0) });
    }
    for (const f of files) {
      const ad = doubles.get(f.path);
      if (!ad || ad.length < 26 || u32(ad, 0) !== 0x00051607) continue;
      const n = u16(ad, 24);
      for (let k = 0; k < n; k++) {
        const id = u32(ad, 26 + k * 12), off = u32(ad, 30 + k * 12), len = u32(ad, 34 + k * 12);
        if (id === 9 && len >= 10) { f.type = fourcc(ad, off); f.creator = fourcc(ad, off + 4); f.flags = u16(ad, off + 8); }
        if (id === 2) f.rsrc = ad.slice(off, off + len);
      }
    }
    return files;
  }

  // Default inflate: the browser's DecompressionStream (Node tests pass zlib instead).
  async function browserInflate(comp) {
    const stream = new Blob([comp]).stream().pipeThrough(new DecompressionStream('deflate-raw'));
    return new Uint8Array(await new Response(stream).arrayBuffer());
  }

  function kindOf(b) {
    if (isStuffIt(b)) return 'sit';
    if (isStuffIt5(b)) return 'sit5';
    if (isZip(b)) return 'zip';
    if (findBinHex(b) >= 0) return 'hqx';
    if (isMacBinary(b)) return 'bin';
    return null;
  }

  // Unpack an archive (and archives inside it) into Mac files.
  async function expand(bytes, name, inflate, depth) {
    depth = depth || 0;
    const kind = kindOf(bytes);
    if (!kind) return null;
    let files;
    if (kind === 'sit') files = stuffIt(bytes);
    else if (kind === 'sit5') files = stuffIt5(bytes);
    else if (kind === 'zip') files = await zip(bytes, inflate || browserInflate);
    else if (kind === 'hqx') files = binHex(bytes);
    else files = macBinary(bytes);
    const out = [];
    for (const f of files) {
      // A MacBinary file wrapping something else stays a file unless the content is an archive.
      const inner = depth < 4 && f.data.length ? kindOf(f.data) : null;
      if (inner && !(inner === 'bin' && kind === 'bin')) out.push(...(await expand(f.data, f.name, inflate, depth + 1)));
      else out.push(f);
    }
    return out;
  }

  /* ---------- HFS volumes: floppies and, for files too big for them, hard disks ---------- */
  // Every file goes in the root folder. HFS is read by every System this emulator runs (the
  // Plus ROM has it); MFS is not: System 7.5 on the Quadra refuses MFS volumes ("400K disks
  // cannot be used", and a hard disk was retried forever without showing up).
  // Layout: boot blocks 0-1, MDB at 2, volume bitmap from 3, then the allocation blocks:
  // extents file (empty B-tree), catalog file, the forks (each in one contiguous extent);
  // alternate MDB in the second-to-last sector.
  const NODE = 512;
  function hfsName(n) { return (n || 'Untitled').replace(/:/g, '-').slice(0, 31); }
  // Sort order of catalog names: case-insensitive, accented letters right after their base
  // letter (as the HFS collation, close enough for names the File Manager looks up).
  const ORDER = new Uint16Array(256);
  for (let c = 0; c < 256; c++) {
    let v = c;
    if (c >= 97 && c <= 122) v = c - 32;
    if (c >= 128) {
      const ch = MAC_HIGH[c - 128], base = ch.normalize('NFD')[0].toUpperCase();
      v = base !== ch && /[A-Z]/.test(base) ? base.charCodeAt(0) : c;
    }
    ORDER[c] = v * 4 + (c >= 128 && v < 128 ? 1 : 0);
  }
  function compareNames(a, b) {
    for (let i = 0; i < a.length && i < b.length; i++) if (ORDER[a[i]] !== ORDER[b[i]]) return ORDER[a[i]] - ORDER[b[i]];
    return a.length - b.length;
  }
  // Names on one volume must differ (case-insensitively): "name 2", "name 3"... for repeats.
  function uniqueNames(files) {
    const seen = [];
    return files.map(f => {
      const base = hfsName(f.name);
      let name = base, k = 2;
      const taken = n => seen.some(s => !compareNames(s, macEncode(n)));
      while (taken(name)) { const tail = ' ' + k++; name = base.slice(0, 31 - tail.length) + tail; }
      seen.push(macEncode(name));
      return macEncode(name);
    });
  }
  // Catalog key: length, reserved, parent ID, name; padded to an even length.
  function catKey(parent, name) {
    const k = new Uint8Array((1 + 6 + name.length + 1) & ~1);
    k[0] = 6 + name.length;
    k[2] = parent >>> 24; k[3] = (parent >> 16) & 255; k[4] = (parent >> 8) & 255; k[5] = parent & 255;
    k[6] = name.length; k.set(name, 7);
    return k;
  }
  // Leaf records per node assumed when sizing: three files with the longest names fit.
  const RECS_PER_LEAF = 3, INDEX_PER_NODE = 11;
  function catalogNodes(nFiles) {
    let n = Math.ceil((nFiles + 2) / RECS_PER_LEAF), total = 1 + n;
    while (n > 1) { n = Math.ceil(n / INDEX_PER_NODE); total += n; }
    return total + 8;                                     // room for the files the Finder adds
  }
  const bytesToBlocks = (bytes, al) => Math.ceil(bytes / al);
  const forkBlocks = (f, al) => bytesToBlocks(f.data.length, al) + bytesToBlocks(f.rsrc.length, al);
  const XT_NODES = 4;
  // Allocation blocks the files need with their catalog and extents files.
  const volumeBlocks = (files, al) => bytesToBlocks(XT_NODES * NODE, al) + bytesToBlocks(catalogNodes(files.length) * NODE, al) +
    files.reduce((t, f) => t + forkBlocks(f, al), 0);

  // A B-tree file of `nodes` nodes of 512 bytes holding the sorted records [{ key, data }]:
  // header node 0, leaves from node 1, then the index levels up to the root. Index keys are
  // padded to keyMax (37 for the catalog, 7 for the extents).
  function bTree(records, keyMax, nodes) {
    const out = new Uint8Array(nodes * NODE);
    const p16 = (o, v) => { out[o] = (v >> 8) & 255; out[o + 1] = v & 255; };
    const p32 = (o, v) => { p16(o, v >>> 16); p16(o + 2, v & 0xffff); };
    let next = 1;
    // Pack records into the nodes of one level; returns [{ node, firstKey }].
    function level(recs, type, height) {
      const made = [];
      let i = 0;
      while (i < recs.length) {
        const node = next++, base = node * NODE;
        if (next > nodes) throw new Error('too many files for one volume');
        let o = 14, n = 0;
        while (i < recs.length) {
          const r = recs[i], len = r.key.length + r.data.length;
          if (o + len + 2 * (n + 2) > NODE) break;
          out.set(r.key, base + o); out.set(r.data, base + o + r.key.length);
          p16(base + NODE - 2 * (n + 1), o);
          o += len; n++; i++;
        }
        p16(base + NODE - 2 * (n + 1), o);                  // free space
        out[base + 8] = type; out[base + 9] = height; p16(base + 10, n);
        made.push({ node, firstKey: recs[i - n].key });
      }
      for (let k = 0; k < made.length; k++) {               // siblings
        if (k + 1 < made.length) p32(made[k].node * NODE, made[k + 1].node);
        if (k > 0) p32(made[k].node * NODE + 4, made[k - 1].node);
      }
      return made;
    }
    let depth = 0, root = 0, first = 0, last = 0;
    if (records.length) {
      let made = level(records, 0xff, 1);
      first = made[0].node; last = made[made.length - 1].node; depth = 1;
      while (made.length > 1) {
        const index = made.map(m => {
          const key = new Uint8Array(keyMax + 1);
          key.set(m.firstKey.subarray(0, Math.min(m.firstKey.length, keyMax + 1)));
          key[0] = keyMax;
          const ptr = Uint8Array.of(m.node >>> 24, (m.node >> 16) & 255, (m.node >> 8) & 255, m.node & 255);
          return { key, data: ptr };
        });
        made = level(index, 0, ++depth);
      }
      root = made[0].node;
    }
    if (nodes > 2048) throw new Error('too many files for one volume');
    // Header node: header record, 128 bytes of user data, map of the nodes in use.
    out[8] = 1; p16(10, 3);
    p16(14, depth); p32(16, root); p32(20, records.length); p32(24, first); p32(28, last);
    p16(32, NODE); p16(34, keyMax); p32(36, nodes); p32(40, nodes - next);
    for (let k = 0; k < next; k++) out[248 + (k >> 3)] |= 0x80 >> (k & 7);
    p16(NODE - 2, 14); p16(NODE - 4, 120); p16(NODE - 6, 248); p16(NODE - 8, 504);
    return out;
  }

  // The bytes of an HFS volume of `sectors` 512-byte sectors holding the files.
  function hfsVolume(files, volName, sectors, alSize) {
    const al = alSize / 512;
    const img = new Uint8Array(sectors * 512);
    const now = RTC.macNow() >>> 0;
    const be = (b, o, v, n) => { for (let k = n - 1; k >= 0; k--) { b[o + k] = v & 255; v = Math.floor(v / 256); } };
    const vbmLen = Math.ceil(Math.floor((sectors - 5) / al) / 4096);
    const alBlSt = 3 + vbmLen, alBlks = Math.floor((sectors - alBlSt - 2) / al);
    let next = 0;
    const alloc = (bytes, count) => {                       // contiguous blocks: [start, count]
      if (count === undefined) count = bytesToBlocks(bytes.length, alSize);
      if (!count) return [0, 0];
      if (next + count > alBlks) throw new Error('the files do not fit on the volume');
      const start = next;
      if (bytes) img.set(bytes, (alBlSt + start * al) * 512);
      next += count;
      return [start, count];
    };
    const ext = (b, o, e) => { be(b, o, e[0], 2); be(b, o + 2, e[1], 2); };
    const vname = macEncode(hfsName(volName).slice(0, 27));
    const names = uniqueNames(files);

    const catNodes = catalogNodes(files.length);
    const xtExt = alloc(bTree([], 7, XT_NODES));
    const catExt = alloc(null, bytesToBlocks(catNodes * NODE, alSize));   // written once the files are placed
    // Catalog records: the root folder (parent 1), its thread, the files (parent 2).
    const recs = [];
    const folder = new Uint8Array(70);
    folder[0] = 1; be(folder, 4, files.length, 2); be(folder, 6, 2, 4);
    be(folder, 10, now, 4); be(folder, 14, now, 4);
    be(folder, 22, 50, 2); be(folder, 24, 50, 2); be(folder, 26, 300, 2); be(folder, 28, 480, 2);   // window rectangle
    recs.push({ key: catKey(1, vname), data: folder });
    const thread = new Uint8Array(46);
    thread[0] = 3; be(thread, 10, 1, 4); thread[14] = vname.length; thread.set(vname, 15);
    recs.push({ key: catKey(2, new Uint8Array(0)), data: thread });
    let cnid = 16;
    const fileRecs = files.map((f, i) => {
      const d = new Uint8Array(102);
      d[0] = 2; d[2] = 0x80;                                // file record in use
      d.set(macEncode((f.type || '????').padEnd(4).slice(0, 4)), 4);
      d.set(macEncode((f.creator || '????').padEnd(4).slice(0, 4)), 8);
      be(d, 12, f.flags & ~0x0100, 2);                     // not "inited": the Finder places the icon
      be(d, 20, cnid++, 4);
      const de = alloc(f.data), re = alloc(f.rsrc);
      be(d, 24, de[0], 2); be(d, 26, f.data.length, 4); be(d, 30, de[1] * alSize, 4);
      be(d, 34, re[0], 2); be(d, 36, f.rsrc.length, 4); be(d, 40, re[1] * alSize, 4);
      be(d, 44, f.created || now, 4); be(d, 48, f.modified || now, 4);
      ext(d, 74, de); ext(d, 86, re);
      return { key: catKey(2, names[i]), data: d, name: names[i] };
    });
    fileRecs.sort((a, b) => compareNames(a.name, b.name));
    recs.push(...fileRecs);
    img.set(bTree(recs, 37, catNodes), (alBlSt + catExt[0] * al) * 512);

    // Volume bitmap and master directory block (and its copy near the end).
    for (let k = 0; k < next; k++) img[3 * 512 + (k >> 3)] |= 0x80 >> (k & 7);
    const m = new Uint8Array(512);
    m[0] = 0x42; m[1] = 0x44;
    be(m, 2, now, 4); be(m, 6, now, 4); be(m, 10, 0x0100, 2);   // cleanly unmounted
    be(m, 12, files.length, 2); be(m, 14, 3, 2); be(m, 16, next, 2);
    be(m, 18, alBlks, 2); be(m, 20, alSize, 4); be(m, 24, alSize * 4, 4); be(m, 28, alBlSt, 2);
    be(m, 30, cnid, 4); be(m, 34, alBlks - next, 2);
    m[36] = vname.length; m.set(vname, 37);
    be(m, 74, xtExt[1] * alSize, 4); be(m, 78, catExt[1] * alSize, 4);
    be(m, 84, files.length, 4);
    be(m, 130, xtExt[1] * alSize, 4); ext(m, 134, xtExt);
    be(m, 146, catExt[1] * alSize, 4); ext(m, 150, catExt);
    img.set(m, 2 * 512); img.set(m, (sectors - 2) * 512);
    return img;
  }

  // An 800K floppy: 1600 sectors, 1594 allocation blocks of 512 bytes.
  const FLOPPY_SECTORS = 1600, FLOPPY_BLOCKS = 1594;
  function hfsDisk(files, volName, fileName) {
    const disk = FLOPPY.blank(fileName);
    disk.data.set(hfsVolume(files, volName, FLOPPY_SECTORS, 512));
    disk.label = hfsName(volName).slice(0, 27);
    disk.cache.clear();
    return disk;
  }
  // A hard disk volume for the files plus room to work (at least 2 MB); the allocation block
  // grows so that there are fewer than 65000 of them.
  function hdVolume(files, volName) {
    const raw = files.reduce((t, f) => t + f.data.length + f.rsrc.length, 0);
    for (let alSize = 512; ; alSize *= 2) {
      const bytes = Math.max(2 * 1048576, volumeBlocks(files, alSize) * alSize + Math.ceil(raw * 0.3) + 512 * 1024);
      const sectors = Math.ceil(bytes / 512) + 40;
      if (sectors / (alSize / 512) < 65000) return hfsVolume(files, volName, sectors, alSize);
    }
  }

  // Split the files over as few floppies as needed; files too big for one are returned apart.
  function plan(files) {
    const disks = [], big = [];
    for (const f of files) {
      if (volumeBlocks([f], 512) > FLOPPY_BLOCKS) { big.push(f); continue; }
      let d = disks.find(x => volumeBlocks([...x.files, f], 512) <= FLOPPY_BLOCKS);
      if (!d) { d = { files: [] }; disks.push(d); }
      d.files.push(f);
    }
    return { disks, big };
  }

  // Disks for an expanded archive: disk images inside it are used as they are, the other
  // files go on HFS floppies. If some file is bigger than a floppy and a SCSI driver is at
  // hand (opts.driver), all the files go on one HFS hard disk instead (returned as hd).
  function toDisks(files, baseName, opts) {
    opts = opts || {};
    const disks = [], rest = [];
    for (const f of files) {
      const d = f.data.length ? FLOPPY.parse(f.data, f.name) : null;
      if (d) disks.push(d); else rest.push(f);
    }
    const base = (baseName || 'Archive').replace(/\.(sit|zip|hqx|bin|sea|cpt)$/i, '').replace(/\.(sit|zip|hqx|bin)$/i, '');
    const { disks: groups, big } = plan(rest);
    if (big.length && opts.driver) {
      const vol = hdVolume(rest, base);
      return { disks, hd: { name: base + '.hda', data: SCSI.wrapVolume(vol, opts.driver) }, skipped: [] };
    }
    groups.forEach((g, i) => {
      const suffix = groups.length > 1 ? ' ' + (i + 1) : '';
      disks.push(hfsDisk(g.files, base + suffix, base + suffix + '.dsk'));
    });
    return { disks, skipped: big, needsDriver: big.length > 0 };
  }

  return { expand, toDisks, kindOf, stuffIt, stuffIt5, macBinary, binHex, zip, hfsDisk, hfsVolume, crc16, macDecode, macEncode };
})();

// Fixed tables of methods 13 and 15, filled in by js/stuffit-tables.js.
var SIT13_TABLES, ARSENIC_RANDOM;

if (typeof module !== 'undefined') module.exports = ARCHIVE;
