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
    const blocks = d.data.length >> 9;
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
  // Length of a command block from its operation code (group).
  const cdbLength = op => [6, 10, 10, 6, 6, 12, 6, 6][op >> 5];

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

  return { create, command, cdbLength, kindOf, extractDriver, wrapVolume };
})();

if (typeof module !== 'undefined') module.exports = SCSI;
