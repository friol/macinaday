// IWM floppy controller and two Sony 800K drives (internal and external); with
// hooks.superDrive, the SWIM of the Quadra and two SuperDrives (800K GCR and 1.44 MB MFM).
// The drive registers follow MAME's mac_floppy_device: the register number is
// CA0 | CA1 << 1 | CA2 << 2 | SEL << 3, where SEL is the head select line from VIA port A.
// IWM mode: each track side is a ring of GCR bytes one revolution long (js/floppy.js).
// Reading the data register returns the next byte right away; writes overwrite the ring in
// place and are decoded back into sectors when the Mac leaves write mode.
// SWIM: writing the IWM mode register with bit 6 = 1, 0, 1, 1 switches to the ISM, whose
// registers (A9-A11; A12 set for reads) are: 0 data, 1 mark (a byte with its sync mark), 2
// CRC (write: send the CRC; read: error, cleared by reading), 3 parameters, 4 phases (CA0-2,
// LSTRB), 5 setup (bit 2 = GCR), 6 mode (write: clear bits, read: mode), 7 mode (write: set
// bits) / handshake (read). Mode: bit 7 drive enable, bits 2-1 drive (1 internal, 2 external),
// bit 6 ISM, bit 4 write, bit 3 action (read or write running), bit 0 clear the FIFO.
// Handshake: bit 7 FIFO ready (data to read / room to write), bit 6 FIFO full / empty, bit 5
// error, bits 3-2 the drive's sense line, bit 1 CRC not zero, bit 0 mark (bits 1 and 0 of
// the last byte in the FIFO). The MFM ring holds bytes | MARK (FLOPPY.mfmTrack); a read hunts
// for the next sync mark, and each byte carries "CRC zero", as on the chip (CRC $CDB4 after
// the A1s). Timing: see BYTE. The phases register keeps all 8 bits (the ROM writes $F5 and
// reads it back to find the SWIM).
'use strict';

const IWM = (() => {
  function makeDrive(index) {
    return {
      index, disk: null, track: 0, dir: 0, motorOn: false, pos: 0,
      written: new Set(), activity: 0, mfm: false, dskchg: false,
      offset: 0               // ISM: the byte under the head is the real rotation + offset
    };
  }

  function create(hooks) {
    // hooks: now() (CPU clock), headSel() (VIA PA5), ejected(drive), activity(drive, kind),
    // superDrive (SWIM + SuperDrives), clock (clocks per second, for the ISM's disk timing)
    const SD = !!hooks.superDrive;
    // The ISM's disk: one byte every 16 us (500 kbit/s MFM, and GCR) under the head, whose
    // position is the real rotation plus drive.offset; the index pulse comes from that same
    // position, so its period is real (the driver checks it before formatting) and it lines
    // up with the data. A transfer (and the hunt for a sync mark) may run AHEAD bytes ahead
    // of the real rate (a whole field): the ROM driver's waits are counted
    // in instructions (30 polls for the byte after an ID mark, one counter for a sector's 512
    // bytes and its polls) and the emulated 68040 is about a third as fast as a real one.
    // The head (offset) moves on by the bytes really transferred, and the index pulse with
    // it, so a whole-track write (formatting) still ends at the index. The FIFO is filled one
    // byte at a time: the driver checks "CRC zero" with the CRC's second byte waiting there.
    const BYTE = (hooks.clock || 15667200) * 16e-6, AHEAD = 600;
    const MARK = FLOPPY.MARK;
    const drives = [makeDrive(0), makeDrive(1)];
    let lines = 0;        // bit n = latch n: CA0, CA1, CA2, LSTRB, ENABLE, SELECT, Q6, Q7
    let mode = 0;
    let writing = false, lastWrite = 0;

    // ISM state
    let ism = false, toIsm = 0;
    let ismMode = 0, setup = 0, ismErr = 0, paramIdx = 0, phases = 0;   // phases: all 8 bits read back
    const params = new Uint8Array(16);
    let fifo = [];
    let rdAbs = -1, synced = false, crc = 0xffff;      // reading: next byte, sync, CRC
    let wrAbs = -1, wrCrc = 0xffff;                      // writing: next byte, CRC
    let startAbs = 0, startTime = 0;                     // where and when the transfer began

    function ismSel() { return ismMode & 0x80 ? (ismMode >> 1) & 3 : 0; }
    const cur = () => ism ? drives[ismSel() === 2 ? 1 : 0] : drives[(lines >> 5) & 1];
    const enabled = () => ism ? ismSel() !== 0 : (lines & 0x10) !== 0;

    function regNum() { return (lines & 7) | (hooks.headSel() ? 8 : 0); }
    const absByte = () => Math.floor(hooks.now() / BYTE);
    // The byte under the head: the real rotation, plus how far transfers ran ahead of it.
    const headPos = d => absByte() + d.offset;
    const ringLen = d => d.mfm ? FLOPPY.MFM_LEN : FLOPPY.CAPACITY[Math.min(4, d.track >> 4)];

    // Sense line of the selected drive register (MAME semantics; 1 = pulled up).
    function sense() {
      const d = cur();
      if (!enabled()) return 1;
      if (d.index === 1 && !d.present) return 1;       // no external drive: pull-up
      const has = !!d.disk;
      switch (regNum()) {
        case 0x0: return d.dir;
        case 0x1: return 1;                       // not stepping
        case 0x2: return d.motorOn ? 0 : 1;
        case 0x3: return SD && d.dskchg ? 1 : 0;  // disk changed (SuperDrive; cleared by command $C)
        case 0x4: case 0xc:                       // index pulse (SuperDrive): low for 1% of a turn
          if (!SD) return 0;
          if (!has || !d.motorOn) return 1;
          return headPos(d) % ringLen(d) < ringLen(d) / 100 ? 0 : 1;
        case 0x5: return SD ? 1 : 0;              // a SuperDrive?
        case 0x6: return 1;                       // double-sided drive
        case 0x7: return 0;                       // drive installed
        case 0x8: return has ? 0 : 1;             // 0 = disk in place
        case 0x9: return has && !d.disk.locked ? 1 : 0;   // 1 = not write protected
        case 0xa: return d.track !== 0 ? 1 : 0;
        case 0xb: {                               // tachometer: 120 edges per revolution
          if (!has || !d.motorOn) return 0;
          const rpm = d.mfm ? 300 : [394, 429, 472, 525, 590][Math.min(4, d.track >> 4)];
          const period = 7833600 * 60 / rpm / 120;
          return Math.floor(hooks.now() / period) & 1;
        }
        case 0xd: return SD ? (d.mfm ? 1 : 0) : 1;   // MFM mode
        case 0xe: return has && d.motorOn ? 0 : 1;   // 0 = ready
        case 0xf: return SD ? (has && !d.disk.hd ? 1 : 0) : 1;   // SuperDrive: 1 = double density disk
      }
      return 1;
    }

    // A rising edge on LSTRB runs the drive command picked by CA0, CA1, CA2 and SEL.
    function strobe() {
      const d = cur();
      if (!enabled() || (d.index === 1 && !d.present)) return;
      flush(d);
      switch (regNum()) {
        case 0x0: d.dir = 0; break;                                  // step towards higher tracks
        case 0x4: d.dir = 1; break;                                  // step towards track 0
        case 0x1:
          d.track = Math.max(0, Math.min(79, d.track + (d.dir ? -1 : 1)));
          break;
        case 0x2: d.motorOn = true; break;
        case 0x6: d.motorOn = false; break;
        case 0x7:                                                    // eject
          if (d.disk) { const disk = d.disk; d.disk = null; d.motorOn = false; d.dskchg = true; hooks.ejected(d.index, disk); }
          break;
        case 0x9: if (SD) d.mfm = true; break;                       // MFM mode
        case 0xc: d.dskchg = false; break;                           // clear disk changed
        case 0xd: if (SD) d.mfm = false; break;                      // GCR mode
      }
    }

    // Decode the track rings written since the last flush back into sectors.
    function flush(d) {
      if (!d.written.size) return;
      if (d.disk) {
        for (const key of d.written) {
          if (key >= 1000) FLOPPY.mfmCommit(d.disk, (key - 1000) >> 1, key & 1);
          else FLOPPY.commit(d.disk, key >> 1, key & 1);
        }
        hooks.activity(d.index, 'write');
      }
      d.written.clear();
    }

    // The track under the head is a ring of GCR bytes; each read takes the next one.
    function readData() {
      const d = cur();
      if (!d.disk || !d.motorOn) return 0xff;
      const ring = FLOPPY.track(d.disk, d.track, hooks.headSel() ? 1 : 0);
      d.activity = hooks.now();
      if (d.pos >= ring.length) d.pos %= ring.length;
      const v = ring[d.pos];
      d.pos = (d.pos + 1) % ring.length;
      return v;
    }

    function writeData(v) {
      const d = cur();
      if (!d.disk || d.disk.locked) return;
      const side = hooks.headSel() ? 1 : 0;
      const ring = FLOPPY.track(d.disk, d.track, side);
      if (d.pos >= ring.length) d.pos %= ring.length;
      ring[d.pos] = v;
      d.pos = (d.pos + 1) % ring.length;
      d.written.add(d.track * 2 + side);
      lastWrite = hooks.now();
      d.activity = lastWrite;
    }

    /* ---- ISM ---- */
    // The ring under the head for the ISM: MFM (bytes | MARK) or GCR, as the setup says.
    function ismRing(d) {
      const side = hooks.headSel() ? 1 : 0;
      return (setup & 0x04) ? FLOPPY.track(d.disk, d.track, side) : FLOPPY.mfmTrack(d.disk, d.track, side);
    }
    const reading = () => (ismMode & 0x18) === 0x08;
    const writingIsm = () => (ismMode & 0x18) === 0x18;

    // Bring the FIFO up to date with the time: bytes passing under the head while reading,
    // bytes leaving for the disk while writing.
    function ismSync() {
      const d = cur();
      if (!enabled() || !d.disk || !d.motorOn) return;
      // The bytes a transfer may have moved so far: the real rate since it began (or since a
      // read found its sync mark), plus AHEAD.
      const elapsed = absByte() - startTime;
      let now = startAbs + elapsed + AHEAD;
      if (reading() && rdAbs >= 0) {
        const ring = ismRing(d), gcr = (setup & 0x04) !== 0;
        // Before the first sync mark the ISM only hunts (it may run AHEAD too: the driver
        // gives up after 20000 polls, too few for the emulated CPU over the longest gap).
        if (!synced && !gcr) {
          while (rdAbs < now && !(ring[rdAbs % ring.length] & MARK)) rdAbs++;
          if (!(ring[rdAbs % ring.length] & MARK) || rdAbs >= now) {
            d.offset = Math.max(d.offset, rdAbs - absByte());
            return;
          }
          synced = true; startAbs = rdAbs; startTime = absByte();
        }
        now = startAbs + (absByte() - startTime) + AHEAD;
        // One byte at a time: the handshake's "CRC not zero" and "mark" bits describe the last
        // byte in the FIFO, and the driver checks them with the CRC's second byte waiting
        // there (a byte of the gap behind it read as a CRC error).
        while (fifo.length < 1 && rdAbs < now) {
          const v = ring[rdAbs % ring.length];
          rdAbs++;
          if (gcr) { fifo.push(v & 0xff); continue; }
          const mark = (v & MARK) !== 0;
          crc = mark ? 0xcdb4 : FLOPPY.crc16(crc, v & 0xff);
          fifo.push((v & 0x1ff) | (crc === 0 ? 0x400 : 0));
        }
        d.offset = Math.max(d.offset, rdAbs - absByte());
        d.activity = hooks.now();
      } else if (writingIsm() && wrAbs >= 0 && !d.disk.locked) {
        const ring = ismRing(d), gcr = (setup & 0x04) !== 0;
        const side = hooks.headSel() ? 1 : 0;
        while (fifo.length && wrAbs < now) {
          const v = fifo.shift();
          const out = [];
          if (v & 0x200) out.push(wrCrc >> 8, wrCrc & 0xff);
          else out.push(v & 0x1ff);
          for (const b of out) {
            if (gcr) ring[wrAbs % ring.length] = b & 0xff;
            else {
              ring[wrAbs % ring.length] = b;
              wrCrc = (b & MARK) ? 0xcdb4 : FLOPPY.crc16(wrCrc, b & 0xff);
            }
            wrAbs++;
          }
          d.written.add((gcr ? 0 : 1000) + d.track * 2 + side);
        }
        if (!fifo.length && wrAbs < now - AHEAD) wrAbs = now - AHEAD;   // nothing to write: the gap goes by
        d.offset = Math.max(d.offset, wrAbs - absByte());
        d.activity = hooks.now();
      }
    }

    function ismRead(r) {
      ismSync();
      switch (r & 7) {
        case 0: {                                        // data
          if (!fifo.length) { ismErr |= 0x04; return 0xff; }
          const v = fifo.shift();
          if ((v & MARK) && !ismErr) ismErr |= 0x02;
          ismSync();
          return v & 0xff;
        }
        case 1: {                                        // mark
          if (!fifo.length) { ismErr |= 0x04; return 0xff; }
          const v = fifo.shift();
          ismSync();
          return v & 0xff;
        }
        case 2: { const e = ismErr; ismErr = 0; return e; }
        case 3: { const v = params[paramIdx]; paramIdx = (paramIdx + 1) & 15; return v; }
        case 4: return phases;
        case 5: return setup;
        case 6: return ismMode;
        case 7: {                                        // handshake
          let h = 0;
          const last = fifo.length ? fifo[fifo.length - 1] : 0;
          if (fifo.length && (last & MARK)) h |= 0x01;
          if (fifo.length && !(last & 0x400)) h |= 0x02;
          if (sense()) h |= 0x0c;
          if (ismErr) h |= 0x20;
          if (ismMode & 0x10) h |= fifo.length === 0 ? 0xc0 : fifo.length === 1 ? 0x80 : 0;
          else h |= fifo.length === 2 ? 0xc0 : fifo.length === 1 ? 0x80 : 0;
          return h;
        }
      }
      return 0xff;
    }

    function ismWrite(r, v) {
      if (r >= 8) return;
      ismSync();
      const prev = ismMode, d = cur();
      switch (r) {
        case 0: if (fifo.length < 2) fifo.push(v); else ismErr |= 0x04; break;
        case 1: if (fifo.length < 2) fifo.push(MARK | v); else ismErr |= 0x04; break;
        case 2: if (fifo.length < 2) fifo.push(0x200); else ismErr |= 0x04; break;
        case 3: params[paramIdx] = v; paramIdx = (paramIdx + 1) & 15; break;
        case 4: {                                        // phases: drive register and strobe
          const before = lines;
          phases = v;
          lines = (lines & ~0x0f) | (v & 0x0f);
          if ((lines & 8) && !(before & 8)) strobe();
          break;
        }
        case 5: setup = v; break;
        case 6: ismMode &= ~v; paramIdx = 0; break;
        case 7: ismMode |= v; break;
      }
      if (ismMode & 0x01) { fifo = []; crc = 0xffff; }
      if (!(ismMode & 0x40)) { ism = false; toIsm = 0; }   // back to the IWM
      // Entering or leaving read and write.
      // A new read or write starts at the byte under the head.
      const at = d ? headPos(d) : absByte();
      if (reading() && (prev & 0x18) !== 0x08) { rdAbs = startAbs = at; startTime = absByte(); synced = (setup & 0x04) !== 0; fifo = []; crc = 0xffff; }
      if (!reading() && (prev & 0x18) === 0x08) rdAbs = -1;
      if (writingIsm() && (prev & 0x18) !== 0x18) { wrAbs = startAbs = at; startTime = absByte(); wrCrc = 0xffff; }
      if (!writingIsm() && (prev & 0x18) === 0x18) {
        ismSync(); wrAbs = -1;
        // A write that stops leaves what is still in the FIFO unwritten (an underrun).
        if (d) flush(d);
      }
      if (((prev ^ ismMode) & 0x86) && d) flush(d);
    }

    // One access to the IWM/SWIM space: A9-A12 pick a latch and its new state (IWM), or an
    // ISM register.
    function access(addr, isWrite, value) {
      const line = (addr >> 9) & 15;
      if (ism) return isWrite ? (ismWrite(line, value), 0xff) : ismRead(line);
      const bit = 1 << (line >> 1);
      const before = lines;
      if (line & 1) lines |= bit; else lines &= ~bit;
      if ((lines & 8) && !(before & 8)) strobe();
      if ((before & 0x80) && !(lines & 0x80) && writing) { writing = false; flush(cur()); }
      if ((lines & 0x80) && !(before & 0x80) && enabled()) { writing = true; lastWrite = hooks.now(); }
      if ((before & 0x10) && !(lines & 0x10)) { flush(cur()); }
      const q6 = (lines & 0x40) !== 0, q7 = (lines & 0x80) !== 0;
      if (isWrite) {
        if (q6 && q7) {
          if (enabled()) writeData(value);
          else {
            mode = value & 0x1f;
            // SWIM: the mode register written with bit 6 = 1, 0, 1, 1 switches to the ISM.
            if (SD && line === 15) {
              const want = toIsm === 1 ? 0 : 0x40;
              if ((value & 0x40) === want) toIsm++; else toIsm = (value & 0x40) ? 1 : 0;
              if (toIsm === 4) { ism = true; toIsm = 0; ismMode |= 0x40; }
            }
          }
        }
        return 0xff;
      }
      if (!q7 && !q6) return enabled() ? readData() : 0xff;
      if (!q7 && q6) return (sense() << 7) | (enabled() ? 0x20 : 0) | mode;
      if (q7 && !q6) {
        // Handshake: bit 7 = ready for a byte, bit 6 = 0 after an underrun.
        const under = writing && hooks.now() - lastWrite > 300;
        return under ? 0xbf : 0xff;
      }
      return 0xff;
    }

    function insert(n, disk) {
      const d = drives[n];
      if (d.disk) flush(d);
      d.disk = disk; d.pos = 0; d.dskchg = true;
    }
    function eject(n) {
      const d = drives[n];
      flush(d);
      const disk = d.disk;
      d.disk = null; d.motorOn = false; d.dskchg = true;
      return disk;
    }
    function reset() {
      lines = 0; mode = 0; writing = false;
      ism = false; toIsm = 0; ismMode = 0; setup = 0; ismErr = 0; paramIdx = 0; phases = 0; fifo = []; rdAbs = wrAbs = -1;
      for (const d of drives) { flush(d); d.motorOn = false; d.mfm = SD; }
    }

    drives[0].present = true;
    drives[1].present = true;
    reset();
    return { access, insert, eject, reset, drives, flushAll() { drives.forEach(flush); } };
  }

  return { create };
})();

if (typeof module !== 'undefined') module.exports = IWM;
