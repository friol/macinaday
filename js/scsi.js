// NCR 5380 SCSI controller of the Macintosh Plus and hard disks on its bus.
// Registers: read at $580000 + reg << 4, write at $580001 + reg << 4; an access with A9 set
// ($580200 and up) is a pseudo-DMA data transfer with automatic handshake (MAME, mac.cpp).
// Targets are plain block devices (512-byte blocks). The Mac ROM boots from them by itself:
// it reads the driver descriptor map in block 0, loads the driver partition and runs it,
// so a disk image needs an Apple partition map with a driver (e.g. from Apple HD SC Setup).
'use strict';

const SCSI = (() => {
  // Current SCSI bus status bits (register 4) and phases (MSG, C/D, I/O).
  const RST = 0x80, BSY = 0x40, REQ = 0x20, MSG = 0x10, CD = 0x08, IO = 0x04, SEL = 0x02;
  const PH_DATA_OUT = 0, PH_DATA_IN = IO, PH_COMMAND = CD, PH_STATUS = CD | IO, PH_MSG_IN = MSG | CD | IO;

  function create(hooks) {
    // hooks: activity(id, kind)
    const disks = new Array(8).fill(null);
    let odr = 0, icr = 0, mode = 0, tcr = 0;
    let target = -1, phase = 0, req = false, bsy = false;
    let cmd = [], cmdLen = 0;
    let buf = null, bufPos = 0, outLen = 0, after = null;
    let status = 0;
    let dmaActive = false, sendDrained = false;   // last DMA send byte handed over: DRQ comes back
    // hooks.blockGap (Mac II): after each 512-byte block of a transfer REQ stays low for a
    // couple of status reads, like a real disk between blocks; the Mac II driver waits for
    // that gap after every block it moves by pseudo-DMA.
    let gapPolls = 0;
    const gap = () => { if (hooks.blockGap && bufPos % 512 === 0) { gapPolls = 2; return true; } return false; };

    const busFree = () => { target = -1; bsy = false; req = false; phase = 0; buf = null; dmaActive = false; sendDrained = false; };

    function enterPhase(p) { phase = p; req = true; gapPolls = 0; }
    function sendData(bytes) { buf = bytes; bufPos = 0; if (buf.length) enterPhase(PH_DATA_IN); else toStatus(); }
    function receiveData(n, done) { buf = new Uint8Array(n); bufPos = 0; outLen = n; after = done; if (n) enterPhase(PH_DATA_OUT); else { done(buf); toStatus(); } }
    function toStatus() { buf = Uint8Array.of(status); bufPos = 0; enterPhase(PH_STATUS); }

    // A complete command block arrived from the initiator.
    function execute() {
      const r = command(disks[target], cmd, target, hooks);
      status = r.status;
      if (r.data) sendData(r.data);
      else if (r.out !== undefined) receiveData(r.out, r.done);
      else toStatus();
    }

    // The initiator acknowledged the byte of the current phase.
    function ack() {
      if (target < 0 || !req) return;
      req = false;
      switch (phase) {
        case PH_COMMAND:
          cmd.push(odr);
          if (cmd.length === 1) cmdLen = cdbLength(cmd[0]);
          if (cmd.length >= cmdLen) execute(); else req = true;
          break;
        case PH_DATA_OUT:
          buf[bufPos++] = odr;
          if (bufPos >= outLen) { after(buf); toStatus(); } else req = !gap();
          break;
        case PH_DATA_IN:
          if (++bufPos >= buf.length) toStatus(); else req = !gap();
          break;
        case PH_STATUS:
          buf = Uint8Array.of(0); bufPos = 0; enterPhase(PH_MSG_IN);    // COMMAND COMPLETE
          break;
        case PH_MSG_IN:
          busFree();
          break;
      }
    }

    // Bus lines as the Mac sees them.
    function busStatus() {
      let v = 0;
      if (icr & 0x80) v |= RST;
      if (bsy || (icr & 0x08)) v |= BSY;
      if (icr & 0x04) v |= SEL;
      // REQ waits for the initiator to drop ACK before it shows the next byte.
      if (target >= 0) { v |= phase; if (req && !(icr & 0x10)) v |= REQ; }
      return v;
    }
    const phaseMatch = () => target >= 0 && ((busStatus() >> 2) & 7) === (tcr & 7);
    const currentData = () => {
      if (target >= 0 && buf && (phase & IO) && bufPos < buf.length) return buf[bufPos];
      return (icr & 0x01) ? odr : 0;
    };

    // Selection: the initiator puts its ID and the target's on the bus and raises SEL.
    function trySelect() {
      if (target >= 0 || !(icr & 0x04) || (icr & 0x08)) return;
      const ids = odr & 0x7f;
      for (let id = 0; id < 7; id++) {
        if ((ids & (1 << id)) && disks[id]) {
          target = id; bsy = true; cmd = []; phase = PH_COMMAND; req = false;
          return;
        }
      }
    }

    function read(a) {
      if (a & 0x200) {                                                    // pseudo-DMA read
        const v = currentData();
        if (target >= 0 && req && (phase & IO)) ack();
        return v;
      }
      const r = (a >> 4) & 7;
      if (gapPolls && (r === 4 || r === 5) && --gapPolls === 0) req = true;
      switch (r) {
        case 0: return currentData();
        case 1: {
          let v = icr & 0x9f;
          if ((mode & 1) && target < 0) v |= 0x40;                         // arbitration in progress, never lost
          return v;
        }
        case 2: return mode;
        case 3: return tcr;
        case 4: return busStatus();
        case 5: {
          let v = 0;
          if (icr & 0x10) v |= 0x01;
          if (icr & 0x02) v |= 0x02;
          if (phaseMatch()) v |= 0x08;
          if ((mode & 2) && ((req && !(icr & 0x10) && phaseMatch()) || sendDrained)) v |= 0x40;   // DMA request
          if ((mode & 2) && !req && target >= 0 && phase !== PH_DATA_IN && phase !== PH_DATA_OUT) v |= 0x80;   // end of DMA
          return v;
        }
        case 6: return currentData();
        case 7: return 0;
      }
      return 0;
    }

    function write(a, v) {
      if (a & 0x200) {                                                    // pseudo-DMA write
        odr = v;
        if (target >= 0 && req && !(phase & IO)) { ack(); if (phase !== PH_DATA_OUT) sendDrained = true; }
        return;
      }
      switch ((a >> 4) & 7) {
        case 0: odr = v; break;
        case 1: {
          const was = icr;
          icr = v & 0x9f;
          if (icr & 0x80) { busFree(); break; }                            // bus reset
          // SEL dropped after the target answered: the command phase starts.
          if ((was & 0x04) && !(icr & 0x04) && target >= 0 && phase === PH_COMMAND && !req) req = true;
          trySelect();
          if (!(was & 0x10) && (icr & 0x10)) ack();                        // ACK raised
          break;
        }
        case 2: mode = v; if (!(v & 2)) { dmaActive = false; sendDrained = false; } if (!(v & 1)) trySelect(); break;
        case 3: tcr = v; break;
        case 4: break;                                                    // select enable
        case 5: case 6: case 7: dmaActive = true; sendDrained = false; break;   // start DMA
      }
    }

    return {
      read, write,
      reset() { odr = icr = mode = tcr = 0; busFree(); },
      attach(id, disk) { disks[id] = disk; },
      detach(id) { const d = disks[id]; disks[id] = null; if (target === id) busFree(); return d; },
      disks
    };
  }

  // Runs one command (c = the command block) on disk d, target id: returns { status } alone,
  // { status, data } for a data-in phase, or { status, out, done } for a data-out phase of
  // `out` bytes (done gets them). The sense data of the last error stays on the disk.
  function command(d, c, id, hooks) {
    const ok = () => ({ status: 0 });
    const check = (key, asc) => { d.sense = key; d.asc = asc; return { status: 2 }; };
    const sendData = data => ({ status: 0, data });
    const op = c[0];
    const blocks = d.data ? d.data.length >> 9 : 0;
    const lba6 = ((c[1] & 0x1f) << 16) | (c[2] << 8) | c[3], len6 = c[4] || 256;
    const lba10 = ((c[2] << 24) | (c[3] << 16) | (c[4] << 8) | c[5]) >>> 0, len10 = (c[7] << 8) | c[8];
    const read = (lba, n) => {
      if (lba + n > blocks) return check(5, 0x21);
      hooks.activity && hooks.activity(id, 'read');
      return sendData(d.data.subarray(lba * 512, (lba + n) * 512));
    };
    const write = (lba, n) => {
      if (lba + n > blocks) return check(5, 0x21);
      if (d.locked) return check(7, 0x27);
      return { status: 0, out: n * 512, done: data => {
        d.data.set(data, lba * 512);
        d.dirty = true; d.rev = (d.rev || 0) + 1;
        hooks.activity && hooks.activity(id, 'write');
      } };
    };
    if (hooks.trace) hooks.trace(id, Array.from(c));
    if (d.cd) return cdCommand(d, c, id, hooks);
    if (op !== 0x03) d.sense = d.asc = 0;
    switch (op) {
      case 0x00: return ok();                                          // TEST UNIT READY
      case 0x03: {                                                     // REQUEST SENSE
        const r = new Uint8Array(18);
        r[0] = 0x70; r[2] = d.sense || 0; r[7] = 10; r[12] = d.asc || 0;
        d.sense = d.asc = 0;
        return sendData(r.subarray(0, Math.min(18, c[4] || 4)));
      }
      case 0x08: return read(lba6, len6);                              // READ(6)
      case 0x0a: return write(lba6, len6);                             // WRITE(6)
      case 0x28: return read(lba10, len10);                            // READ(10)
      case 0x2a: return write(lba10, len10);                           // WRITE(10)
      case 0x12: {                                                     // INQUIRY
        const r = new Uint8Array(36);
        r[2] = 1; r[3] = 1; r[4] = 31;
        const name = 'SEAGATE ST225N          1.0 ';
        for (let i = 0; i < name.length; i++) r[8 + i] = name.charCodeAt(i);
        return sendData(r.subarray(0, Math.min(36, c[4] || 36)));
      }
      case 0x25: {                                                     // READ CAPACITY
        const r = new Uint8Array(8), last = blocks - 1;
        r[0] = last >>> 24; r[1] = (last >> 16) & 255; r[2] = (last >> 8) & 255; r[3] = last & 255; r[6] = 2;
        return sendData(r);
      }
      case 0x1a: {                                                     // MODE SENSE(6)
        const r = new Uint8Array(12);
        r[0] = 11; r[3] = 8;
        r[5] = (blocks >> 16) & 255; r[6] = (blocks >> 8) & 255; r[7] = blocks & 255; r[10] = 2;
        return sendData(r.subarray(0, Math.min(12, c[4] || 12)));
      }
      case 0x15: return { status: 0, out: c[4], done() { } };          // MODE SELECT(6)
      case 0x04: case 0x07: case 0x0b: case 0x1b: case 0x1e: case 0x2f: case 0x2b: case 0x35:
        return ok();                                                   // format, seek, verify...: nothing to do
      default: return check(5, 0x20);                                  // illegal request
    }
  }
  /* ---- CD-ROM ---- */
  // A CD-ROM drive (d.cd): read-only, removable, the disc a whole image of 2048-byte sectors
  // (d.data, null when there is no disc). It answers as MAME's Apple CD-ROM (a Sony CDU-8002
  // with Apple's firmware, the AppleCD 150): SCSI-2 commands plus Apple's own $C0-$CE
  // (10-byte blocks). The block size is 2048 bytes until the host picks 512 (or another
  // divisor of 2048) with MODE SELECT. A new disc reports UNIT ATTENTION once; with no disc
  // the drive is not ready with sense $B0 (the Mac takes the usual $3A as an unreadable disc).
  // Eject (START STOP UNIT with LoEj, or Apple's $C0): the disc goes, hooks.activity(id, 'eject').
  // No CD audio: play commands succeed and the drive reports no audio.
  function cdCommand(d, c, id, hooks) {
    const op = c[0], ok = () => ({ status: 0 });
    const check = (key, asc) => { d.sense = key; d.asc = asc; return { status: 2 }; };
    const send = (data, n) => ({ status: 0, data: n === undefined ? data : data.subarray(0, Math.min(data.length, n)) });
    if (op !== 0x03) d.sense = d.asc = 0;
    const bs = d.blockSize || 2048, sectors = d.data ? d.data.length / 2048 : 0, blocks = bs > 2048 ? sectors : sectors * 2048 / bs;
    if (op === 0x03) {                                               // REQUEST SENSE
      const r = new Uint8Array(18);
      r[0] = 0x70; r[2] = d.sense || 0; r[7] = 10; r[12] = d.asc || 0;
      d.sense = d.asc = 0;
      return send(r, c[4] || 4);
    }
    if (op === 0x12) {                                               // INQUIRY (an AppleCD 150)
      const r = new Uint8Array(51);
      r[0] = 5; r[1] = 0x80; r[2] = 1; r[3] = 1; r[4] = 0x31;
      putStr(r, 8, 'SONY    CD-ROM CDU-8002 1.8g');
      r.set([0xd0, 0x90, 0x27, 0x3e, 0x01, 0x04, 0x91, 0, 0x18, 0x06, 0xf0, 0xfe], 39);
      return send(r, c[4]);
    }
    const noDisc = () => check(2, 0xb0);
    if (d.data && d.changed) { d.changed = false; return check(6, 0x28); }     // a new disc
    const msf = lba => { lba += 150; return [Math.floor(lba / 4500), Math.floor(lba / 75) % 60, lba % 75]; };
    const bcd = v => ((v / 10) << 4) | (v % 10);
    const eject = () => { d.data = null; d.blockSize = 2048; hooks.activity && hooks.activity(id, 'eject'); return ok(); };
    const read = (lba, n) => {
      if (!d.data) return noDisc();
      if (lba + n > blocks) return check(5, 0x21);
      hooks.activity && hooks.activity(id, 'read');
      if (bs <= 2048) return send(d.data.subarray(lba * bs, (lba + n) * bs));
      // Longer blocks (the driver tries 2336 to look for a CD-XA disc): each sector's 2048
      // bytes after its header (2352: sync and header too), then EDC/ECC (here zeroes).
      if (bs !== 2336 && bs !== 2352) return check(5, 0x64);
      const out = new Uint8Array(n * bs), skip = bs - 2336;
      for (let i = 0; i < n; i++) {
        const o = i * bs;
        if (bs === 2352) {
          out.fill(0xff, o + 1, o + 11);
          const m = msf(lba + i);
          out[o + 12] = bcd(m[0]); out[o + 13] = bcd(m[1]); out[o + 14] = bcd(m[2]); out[o + 15] = 1;
        }
        out.set(d.data.subarray((lba + i) * 2048, (lba + i + 1) * 2048), o + skip);
      }
      return send(out);
    };
    const lba6 = ((c[1] & 0x1f) << 16) | (c[2] << 8) | c[3], len6 = c[4] || 256;
    const lba10 = ((c[2] << 24) | (c[3] << 16) | (c[4] << 8) | c[5]) >>> 0, len10 = (c[7] << 8) | c[8];
    switch (op) {
      case 0x00: return d.data ? ok() : noDisc();                    // TEST UNIT READY
      case 0x08: return read(lba6, len6);                            // READ(6)
      case 0x28: return read(lba10, len10);                          // READ(10)
      case 0x0a: case 0x2a: return check(7, 0x27);                   // writes: write protected
      case 0x25: {                                                   // READ CAPACITY
        if (!d.data) return noDisc();
        const r = new Uint8Array(8);
        put32(r, 0, blocks - 1); put32(r, 4, bs);
        return send(r);
      }
      case 0x1a: {                                                   // MODE SENSE(6)
        const page = c[2] & 0x3f, r = new Uint8Array(256);
        let p = 1;
        r[p++] = 0; r[p++] = 0x80;                                   // medium type, write protected
        if (!(c[1] & 8)) {                                           // a block descriptor
          r[p++] = 8; p++;
          const last = d.data ? blocks - 1 : 0;
          r[p++] = (last >> 16) & 255; r[p++] = (last >> 8) & 255; r[p++] = last & 255;
          p++; r[p++] = 0; r[p++] = bs >> 8; r[p++] = bs & 255;
        } else r[p++] = 0;
        const pages = {
          0x00: [0x80, 2, 0, 0],
          0x01: [0x01, 0x0a, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
          0x02: [0x82, 0x0e, 0xe6, 0x1a, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
          0x0e: [0x8e, 0x0e, 4, 0, 0, 0, 0, 0, 1, 0xff, 2, 0xff, 4, 0xff, 8, 0xff],
          0x30: [0x30, 0x00, 0x41, 0x50, 0x50, 0x4c, 0x45, 0x20, 0x43, 0x4f, 0x4d, 0x50, 0x55,  // "APPLE COMPUTER, INC"
            0x54, 0x45, 0x52, 0x2c, 0x20, 0x49, 0x4e, 0x43, 0x20, 0x20, 0x20]
        };
        if (page === 0x3f) for (const k of [0x30, 0x0e, 0x02, 0x01, 0x00]) { r.set(pages[k], p); p += pages[k].length; }
        else if (pages[page]) { r.set(pages[page], p); p += pages[page].length; }
        else return check(5, 0x24);
        r[0] = p - 1;
        return send(r.subarray(0, p), c[4]);
      }
      case 0x15:                                                     // MODE SELECT(6): the block size
        return { status: 0, out: c[4], done(v) {
          if (v.length >= 12 && v[3] === 8) {
            const size = (v[9] << 16) | (v[10] << 8) | v[11];
            if (size) d.blockSize = size;           // (2336 and the like: Mode 2 sectors, see read)
          }
        } };
      case 0x1b: return (c[4] & 3) === 2 ? eject() : ok();           // START STOP UNIT (LoEj: eject)
      case 0xc0: return eject();                                     // Apple: EJECT
      case 0x43: {                                                   // READ TOC: one data track
        if (!d.data) return noDisc();
        const tm = (c[1] & 2) !== 0, start = c[6], r = new Uint8Array(20);
        let p = 4;
        const entry = (track, lba) => {
          r[p + 1] = 0x14; r[p + 2] = track;
          if (tm) { const m = msf(lba); r[p + 5] = m[0]; r[p + 6] = m[1]; r[p + 7] = m[2]; } else put32(r, p + 4, lba);
          p += 8;
        };
        if (start <= 1) entry(1, 0);
        if (start <= 1 || start === 0xaa) entry(0xaa, sectors);
        r[0] = 0; r[1] = p - 2; r[2] = 1; r[3] = 1;
        return send(r.subarray(0, p), (c[7] << 8) | c[8]);
      }
      case 0xc1: {                                                   // Apple: READ TOC
        if (!d.data) return noDisc();
        const kind = c[9] & 0xc0, r = new Uint8Array(4);
        // (type 3, session information, is not there: answered as an older drive would, else
        // the driver took the disc for a CD-XA one and switched to 2336-byte blocks)
        if (kind === 0xc0) return check(5, 0x24);
        if (kind === 0x00) { r[0] = 1; r[1] = 1; return send(r); }  // first and last track (BCD)
        const m = msf(kind === 0x40 ? sectors : 0);                  // lead-out, or the tracks from c[5]
        r[0] = kind === 0x40 ? bcd(m[0]) : 0x14; r[1] = kind === 0x40 ? bcd(m[1]) : bcd(m[0]);
        r[2] = kind === 0x40 ? bcd(m[2]) : bcd(m[1]); r[3] = kind === 0x40 ? 0 : bcd(m[2]);
        if (kind === 0x80) {
          const n = Math.max(4, ((c[7] << 8) | c[8]) & ~3), out = new Uint8Array(n);
          for (let i = 0; i < n; i += 4) out.set(r, i);
          return send(out);
        }
        return send(r);
      }
      case 0xcc: {                                                   // Apple: AUDIO STATUS (idle)
        const r = new Uint8Array(Math.max(6, c[8] || 6));
        r[0] = 5; r[2] = 0x14;
        return send(r, c[8] || 6);
      }
      case 0x42: {                                                   // READ SUB-CHANNEL: no audio
        const n = (c[7] << 8) | c[8], r = new Uint8Array(Math.max(n, 16));
        r[1] = 0x15;
        if ((c[2] & 0x40) && c[3] === 1) { r[3] = 12; r[4] = 1; r[5] = 0x14; r[6] = 1; }
        return send(r, n);
      }
      case 0x51: {                                                   // READ DISC INFORMATION
        if (!d.data) return noDisc();
        const r = new Uint8Array(34);
        r[1] = 32; r[2] = 2; r[3] = 1; r[4] = 1; r[5] = 1; r[6] = 1;
        return send(r, (c[7] << 8) | c[8]);
      }
      case 0x1e: case 0x2b: case 0x2f: case 0x4b: case 0x45: case 0x47: case 0x48: case 0x4e:
      case 0xc2: case 0xc3: case 0xc8: case 0xc9: case 0xca: case 0xcb: case 0xcd: case 0xce:
      case 0x04: case 0x07: case 0x0b: case 0x35:
        return ok();                                                 // seek, verify, audio...: nothing to do
      default: return check(5, 0x20);
    }
  }

  // A CD-ROM image as a disc (whole 2048-byte sectors), or null: raw 2352-byte Mode 1 sectors
  // (.bin) are cut down to their data; an ISO 9660 image, an Apple partition map with
  // 2048-byte blocks, or a name ending in .iso, .toast, .cdr or .cdrom makes a disc.
  function cdImage(b, name) {
    const sync = o => b[o] === 0 && b[o + 11] === 0 && b.subarray(o + 1, o + 11).every(v => v === 0xff);
    if (b.length >= 2352 * 16 && b.length % 2352 === 0 && sync(0) && sync(2352)) {
      const n = b.length / 2352, out = new Uint8Array(n * 2048);
      for (let i = 0; i < n; i++) out.set(b.subarray(i * 2352 + 16, i * 2352 + 16 + 2048), i * 2048);
      return out;
    }
    const iso = b.length > 0x8006 && String.fromCharCode(b[0x8001], b[0x8002], b[0x8003], b[0x8004], b[0x8005]) === 'CD001';
    const apple = b.length > 4096 && b[0] === 0x45 && b[1] === 0x52 && b[2] === 0x08 && b[3] === 0;
    if (!iso && !apple && !/\.(iso|toast|cdr|cdrom)$/i.test(name || '')) return null;
    if (b.length < 4096) return null;
    if (b.length % 2048 === 0) return b;
    const out = new Uint8Array(Math.ceil(b.length / 2048) * 2048);
    out.set(b);
    return out;
  }

  // Length of a command block from its operation code (group; group 6, $C0-$DF, is the
  // CD-ROM's vendor commands, 10 bytes).
  const cdbLength = op => [6, 10, 10, 6, 6, 12, 10, 6][op >> 5];

  // What kind of hard disk image this is: 'scsi' (Apple partition map with a driver),
  // 'volume' (a bare HFS or MFS volume, no driver) or null.
  function kindOf(b) {
    if (b.length < 4096 || b.length % 512) return null;
    if (b[0] === 0x45 && b[1] === 0x52 && b[512] === 0x50 && b[513] === 0x4d) return 'scsi';
    const sig = (b[1024] << 8) | b[1025];
    if (sig === 0x4244 || sig === 0xd2d7) return 'volume';
    return null;
  }

  const be32 = (b, o) => ((b[o] << 24) | (b[o + 1] << 16) | (b[o + 2] << 8) | b[o + 3]) >>> 0;
  const put32 = (b, o, v) => { b[o] = v >>> 24; b[o + 1] = (v >> 16) & 255; b[o + 2] = (v >> 8) & 255; b[o + 3] = v & 255; };
  const putStr = (b, o, s) => { for (let i = 0; i < s.length; i++) b[o + i] = s.charCodeAt(i); };

  // The first driver of a partitioned image: its partition map entry, its blocks and the
  // descriptor fields, to give bare volumes a way to boot and mount.
  function extractDriver(img) {
    if (kindOf(img) !== 'scsi' || !((img[16] << 8) | img[17])) return null;
    const start = be32(img, 18), size = (img[22] << 8) | img[23], type = (img[24] << 8) | img[25];
    const entries = be32(img, 512 + 4);
    for (let i = 0; i < entries; i++) {
      const o = 512 * (1 + i);
      if (img[o] !== 0x50 || img[o + 1] !== 0x4d) break;
      if (be32(img, o + 8) !== start) continue;
      const count = be32(img, o + 12);
      if ((start + count) * 512 > img.length) return null;
      return { pm: img.slice(o, o + 512), data: img.slice(start * 512, (start + count) * 512), count, size, type };
    }
    return null;
  }

  // A bare HFS/MFS volume made into a SCSI disk: driver descriptor map, a partition map with
  // the map itself, the driver and the volume (Apple_HFS), like Apple HD SC Setup lays it out.
  function wrapVolume(vol, drv) {
    const volBlocks = Math.ceil(vol.length / 512), drvStart = 64, volStart = drvStart + drv.count;
    const total = volStart + volBlocks;
    const img = new Uint8Array(total * 512);
    img[0] = 0x45; img[1] = 0x52; img[2] = 2; img[3] = 0;          // 'ER', 512-byte blocks
    put32(img, 4, total);
    img[17] = 1;                                                     // one driver
    put32(img, 18, drvStart); img[22] = drv.size >> 8; img[23] = drv.size & 255; img[24] = drv.type >> 8; img[25] = drv.type & 255;
    const entry = (n, start, count, name, type, status) => {
      const o = 512 * n;
      img[o] = 0x50; img[o + 1] = 0x4d;
      put32(img, o + 4, 3); put32(img, o + 8, start); put32(img, o + 12, count);
      putStr(img, o + 16, name); putStr(img, o + 48, type);
      put32(img, o + 84, count); put32(img, o + 88, status);
    };
    entry(1, 1, 63, 'Apple', 'Apple_partition_map', 0x37);
    img.set(drv.pm, 512 * 2);                                        // the driver's own entry, moved
    put32(img, 512 * 2 + 4, 3); put32(img, 512 * 2 + 8, drvStart);
    entry(3, volStart, volBlocks, 'MacOS', 'Apple_HFS', 0xb7);
    img.set(drv.data, drvStart * 512);
    img.set(vol, volStart * 512);
    return img;
  }

  return { create, command, cdbLength, kindOf, extractDriver, wrapVolume, cdImage };
})();

if (typeof module !== 'undefined') module.exports = SCSI;
