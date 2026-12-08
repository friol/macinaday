// NEC uPD72070 ("NewAge") floppy controller of the Quadra 660AV/840AV, with one SuperDrive
// (800K GCR and 1.44 MB MFM disks). A uPD765-style controller (command, execution and result
// phases through a data port, a main status register) that also speaks Apple GCR and drives
// a Sony drive through its register lines. Behaviour after MAME's upd72070.cpp (R. Belmont,
// BSD-3), used as documentation; the code is our own and works on sectors, not on flux:
// a read takes the sector's bytes from the image when it passes under the head (the real
// rotation: 2:1 interleave in GCR), a write stores them there.
// Registers: 4 = main status (read) / data rate (write), 5 = data. Status: bit 7 request for
// master, 6 direction (to the host), 5 non-DMA execution, 4 busy, 3-2 drive 1/0 connected,
// 1-0 drive seeking. A media command is GCR unless bit 6 of its opcode is set (MFM).
// Commands (Apple mode): 01 format/write, 02 read track, 03 specify, 04 sense drive status,
// 05 write, 06 read, 07 recalibrate, 08 sense interrupt, 0A read ID, 0B/8B DPLL, 0D format,
// 0F seek, 12 perpendicular, 13 configure, 1A/9A motor off/on, 1B/9B drive disable/enable,
// 1C/5C GCR/MFM drive mode, 20 revision, 32 drive type, 52 eject. Drive register n (sense or
// strobe) = CA0-CA2 in bits 0-2, SEL in bit 3, as in js/iwm.js. Data moves through DMA (DRQ,
// the PSC's channel 3) or, after Specify with the non-DMA bit, through the data port.
// The 100 ms poll of the idle drives reports a disk inserted or removed with an interrupt.
'use strict';

const NEWAGE = (() => {
  const COMMANDS = [
    [0x01, 0x9f, 5], [0x02, 0x9f, 9], [0x03, 0xff, 3], [0x04, 0xff, 2], [0x05, 0x1f, 9], [0x06, 0x1f, 9],
    [0x07, 0xff, 2], [0x08, 0xff, 1], [0x0a, 0xbf, 2], [0x0b, 0x7f, 2], [0x0d, 0x9f, 6], [0x0f, 0xff, 3],
    [0x12, 0xff, 2], [0x13, 0xff, 4], [0x1a, 0x7f, 2], [0x1b, 0x7f, 2], [0x1c, 0xbf, 2], [0x1e, 0xbf, 8],
    [0x20, 0xff, 1], [0x32, 0xff, 2], [0x52, 0xff, 2]
  ];
  const IDLE = 0, COMMAND = 1, EXEC = 2, RESULT = 3, DRIVE = 4;
  const NONE = 0, SEEK = 1, CONTROL = 2, ENABLE = 3;
  const RPM = [394, 429, 472, 525, 590];
  const gcrFormat = f => f === 0x02 || f === 0x12 || f === 0x22 || f === 0x24;

  function create(hooks) {
    // hooks: now(), clock (ticks per second), irq(on), drq() (DRQ may have changed: the PSC
    // pulls or pushes bytes), schedule(), ejected(drive, disk)
    const CLOCK = hooks.clock;
    const us = n => Math.round(n * CLOCK / 1e6);
    const trace = (...a) => { if (typeof newageTrace === 'function') newageTrace(...a); };
    const drive = i => ({ index: i, present: i === 0, disk: null, track: 0, dir: 0, motorOn: false, mfm: false, dskchg: false, activity: 0 });
    const drives = [drive(0), drive(1)];

    let phase = IDLE, cmd = new Uint8Array(9), cmdPos = 0, cmdSize = 0;
    const result = new Uint8Array(7);
    let resPos = 0, resSize = 0;
    let drr = 2, config = 0x20, specify = 0, driveType = 0, busy = 0;
    const pending = [NONE, NONE], pendStatus = [0, 0], pendPcn = [0, 0];
    const mediaPending = [false, false], mediaOut = [true, true], statusRead = [false, false], pcn = [0, 0];
    let senseDrive = -1, senseSeek = false, resultIrq = false, asyncIrq = false, irqOut = false;
    let enabled = -1, pollDrive = 0, pollAt = Infinity;
    // The drive sequencer (seek, recalibrate, motor, mode): op, drive, deadline, next check.
    let dop = null, driveAt = Infinity;
    // The media command: see startMedia. Its next step at mediaAt.
    let med = null, mediaAt = Infinity;
    // Execution-phase data: xfer holds the whole transfer; xAvail = bytes the disk has read
    // (or the host has written), xPos = bytes the host has taken.
    let xfer = new Uint8Array(0), xTotal = 0, xAvail = 0, xPos = 0, toHost = false;

    const nonDma = () => (specify & 1) !== 0;
    const now = () => hooks.now();

    /* ---- the drive ---- */
    // Sense line of drive register r (1 = pulled up), as js/iwm.js for a SuperDrive.
    function sense(n, r) {
      const d = drives[n];
      if (!d.present) return 1;
      const has = !!d.disk;
      switch (r) {
        case 0x0: return d.dir;
        case 0x1: return 1;                       // not stepping
        case 0x2: return d.motorOn ? 0 : 1;
        case 0x3: return d.dskchg ? 1 : 0;
        case 0x4: case 0xc: {                     // index pulse
          if (!has || !d.motorOn) return 1;
          const t = rev(d);
          return now() % t < t / 100 ? 0 : 1;
        }
        case 0x5: return 1;                       // a SuperDrive
        case 0x6: return 1;                       // double-sided
        case 0x7: return 0;                       // installed
        case 0x8: return has ? 0 : 1;             // 0 = disk in place
        case 0x9: return has && !d.disk.locked ? 1 : 0;
        case 0xa: return d.track !== 0 ? 1 : 0;
        case 0xb: {                               // tachometer: 120 edges per revolution
          if (!has || !d.motorOn) return 0;
          return Math.floor(now() / (rev(d) / 120)) & 1;
        }
        case 0xd: return d.mfm ? 1 : 0;
        case 0xe: return has && d.motorOn ? 0 : 1;   // 0 = ready
        case 0xf: return has && !d.disk.hd ? 1 : 0;  // 1 = double density disk
      }
      return 1;
    }
    // Strobe drive register r (a command).
    function strobe(n, r) {
      const d = drives[n];
      if (!d.present) return;
      switch (r) {
        case 0x0: d.dir = 0; break;
        case 0x4: d.dir = 1; break;
        case 0x1: d.track = Math.max(0, Math.min(79, d.track + (d.dir ? -1 : 1))); break;
        case 0x2: d.motorOn = true; break;
        case 0x6: d.motorOn = false; break;
        case 0x7:
          if (d.disk) { const disk = d.disk; d.disk = null; d.motorOn = false; d.dskchg = true; hooks.ejected(d.index, disk); }
          break;
        case 0x9: d.mfm = true; break;
        case 0xc: d.dskchg = false; break;
        case 0xd: d.mfm = false; break;
      }
    }
    // One revolution, in clock ticks: 300 rpm in MFM, by zone in GCR.
    const rev = d => CLOCK * 60 / (d.mfm || (d.disk && d.disk.hd) ? 300 : RPM[Math.min(4, d.track >> 4)]);

    /* ---- outputs ---- */
    function transferRequest() {
      if (phase !== EXEC || !med || med.ended) return false;
      return toHost ? xPos < xAvail : xAvail < xTotal;
    }
    function update() {
      const active = !(drr & 0x40);
      const irq = active && (resultIrq || asyncIrq || (nonDma() && transferRequest()));
      if (irq !== irqOut) { irqOut = irq; hooks.irq(irq); }
      if (!nonDma() && transferRequest()) hooks.drq();
    }
    const drq = () => !(drr & 0x40) && !nonDma() && transferRequest();

    /* ---- phases ---- */
    function commandEnd() {
      phase = IDLE; cmdPos = cmdSize = 0; resPos = resSize = 0;
      senseDrive = -1; senseSeek = false; resultIrq = false;
      update();
    }
    function beginResult(n, irq) {
      phase = RESULT; resPos = 0; resSize = n; resultIrq = !!irq;
      trace('result', Array.from(result.subarray(0, n)));
      update();
    }
    function invalid() { result[0] = 0x80; beginResult(1); }

    function queueIrq(n, cause, status, cyl) {
      pending[n] = cause; pendStatus[n] = status; pendPcn[n] = cyl;
      if (cause === SEEK) busy |= 1 << n;
      asyncIrq = true;
      update();
    }
    function queueMedia(n) { mediaPending[n] = true; asyncIrq = true; update(); }
    const intStatus = (n, flags) => (flags & 0xf0) | (sense(n, 0xe) ? 8 : 0) | (sense(n, 8) ? 2 : 0) | n;
    const anyPending = () => pending[0] !== NONE || pending[1] !== NONE || mediaPending[0] || mediaPending[1];

    function senseInterrupt() {
      for (let n = 0; n < 2; n++) {
        if (pending[n] !== NONE) {
          const seek = pending[n] === SEEK;
          result[0] = pending[n] === ENABLE ? n : intStatus(n, pendStatus[n]);
          result[1] = pendPcn[n];
          pending[n] = NONE;
          senseDrive = n; senseSeek = seek;
          beginResult(seek ? 2 : 1);
          return;
        }
      }
      for (let n = 0; n < 2; n++) {
        if (mediaPending[n]) {
          result[0] = intStatus(n, 0xc0);
          mediaPending[n] = false;
          senseDrive = n; senseSeek = false;
          beginResult(1);
          return;
        }
      }
      invalid();
    }

    function enableDrive(n) {
      enabled = n;
      if (n >= 0) statusRead[n] = false;
    }
    function driveStatus(n) {
      if (enabled !== n) return 0xff;
      let st = 0;
      for (const r of [0xf, 0x9, 0xe, 0xa, 0x5, 0x6]) st = (st << 1) | sense(n, r);
      // the Mode ID shares the Motor Off address: a repeated status read stops the motor
      if (statusRead[n]) strobe(n, 6);
      statusRead[n] = true;
      st = (st << 1) | sense(n, 6);
      return ((st << 1) | sense(n, 0xd)) & 0xff;
    }

    /* ---- commands ---- */
    function execute() {
      trace('cmd', Array.from(cmd.subarray(0, cmdSize)));
      switch (cmd[0]) {
        case 0x03: specify = cmd[2] & 1; commandEnd(); break;
        case 0x08: senseInterrupt(); break;
        case 0x04: case 0x07: case 0x0f: case 0x0b: case 0x8b: case 0x1a: case 0x9a:
        case 0x1b: case 0x9b: case 0x1c: case 0x5c: case 0x52:
          driveCommand(); break;
        case 0x12: commandEnd(); break;
        case 0x13: config = cmd[2] & 0x2f; commandEnd(); break;
        case 0x20: result[0] = 0; result[1] = 0; beginResult(2, true); break;
        case 0x32: driveType = cmd[1] & 3; commandEnd(); break;
        default: startMedia(); break;
      }
    }

    function driveCommand() {
      const op = cmd[0], n = cmd[1] & 1;
      if (dop || (busy >> n) & 1) { invalid(); return; }
      if (op === 0x1b || op === 0x9b) {
        enableDrive(op & 0x80 ? n : -1);
        commandEnd();
        queueIrq(n, ENABLE, 0, 0);
        return;
      }
      if (op === 0x04) { result[0] = driveStatus(n); beginResult(1); return; }
      const seek = op === 0x07 || op === 0x0f;
      phase = seek ? IDLE : DRIVE;
      if (seek) busy |= 1 << n;
      dop = { op, n, seek, deadline: 0 };
      if (driveType !== 3) { driveDone(true); return; }
      const t = now();
      if (op === 0x0b || op === 0x8b) driveDone(false);
      else if (op === 0x52) { strobe(n, 7); strobe(n, 3); driveDone(false); }
      else if (op === 0x1a) { strobe(n, 6); dop.ready = false; driveAt = t + us(5); }
      else if (op === 0x9a) { strobe(n, 2); dop.ready = true; dop.deadline = t + us(1e6); driveAt = t + us(150); }
      else if (op === 0x1c || op === 0x5c) {
        strobe(n, op & 0x40 ? 9 : 0xd);
        dop.ready = true; dop.deadline = t + us(800000); driveAt = t + us(20000);
      } else if (op === 0x07) {
        // out to track 0 (80 steps, 72 us apart), then wait for the drive to be ready
        strobe(n, 4);
        const steps = drives[n].track;
        for (let i = 0; i < 80; i++) strobe(n, 1);
        pcn[n] = 0;
        dop.ready = true; dop.deadline = t + us(80 * 72 + 800000); driveAt = t + us(80 * 72 + 150);
        trace('recal', n, steps);
      } else {                                   // seek
        const target = cmd[2], steps = Math.abs(target - pcn[n]), out = target < pcn[n];
        const zones = Math.abs((target >> 4) - (pcn[n] >> 4));
        const timeout = steps > 1 ? 800 : (!sense(n, 0xd) && zones) ? 250 : 18;
        dop.ready = true; dop.deadline = t + us(timeout * 1000);
        if (sense(n, 8) || !steps) driveAt = t + us(150);      // an empty drive does not step
        else {
          strobe(n, out ? 4 : 0);
          for (let i = 0; i < steps; i++) strobe(n, 1);
          pcn[n] = target;
          driveAt = t + us(steps * 72 + 150);
        }
      }
      hooks.schedule();
    }
    function driveDone(error) {
      const { n, seek } = dop;
      dop = null; driveAt = Infinity;
      if (phase === DRIVE) commandEnd();
      queueIrq(n, seek ? SEEK : CONTROL, (seek ? 0x20 : 0) | (error ? 0x50 : 0), pcn[n]);
    }
    function driveTick() {
      driveAt = Infinity;
      if (!dop) return;
      const n = dop.n;
      if (!dop.ready) { driveDone(!drives[n].present); return; }       // motor off
      if (sense(n, 0xe) || sense(n, 8)) {                               // not ready yet
        if (now() >= dop.deadline) driveDone(true);
        else driveAt = Math.min(now() + us(150), dop.deadline);
        return;
      }
      driveDone(dop.op === 0x07 && sense(n, 0xa) === 1);
    }

    function pollTick() {
      pollAt = now() + us(100000);
      if (enabled < 0 && phase === IDLE && !dop) {
        const out = !!sense(pollDrive, 8);
        if (mediaOut[pollDrive] !== out) { mediaOut[pollDrive] = out; trace('media', pollDrive, out); queueMedia(pollDrive); }
        pollDrive ^= 1;
      }
    }

    /* ---- media commands ---- */
    // GCR: logical sector s of a track sits in physical slot slotOf[s] (2:1 interleave, as
    // js/floppy.js lays it out); MFM: sectors 1-18 in order.
    function slotOf(ns, s) {
      let si = 0;
      for (let k = 0; k < ns; k++) { if (k === s) return si; si = (si + 2) % ns; if (si === 0) si++; }
      return 0;
    }
    // When the end of sector (head, s) next passes the head, at or after t; -1 if the track
    // has no such sector. Also the sector's ID: [cylinder, head, sector, format].
    function sectorInfo(m, head, s) {
      const d = drives[m.n], disk = d.disk;
      if (!disk) return null;
      if (m.gcr) {
        if (disk.hd || head >= disk.sides) return null;
        const ns = FLOPPY.sectorsOn(d.track);
        if (s >= ns) return null;
        return { slot: slotOf(ns, s), ns, id: [d.track, head, s, disk.format] };
      }
      if (!disk.hd || s < 1 || s > 18) return null;
      return { slot: s - 1, ns: 18, id: [d.track, head, s, 2] };
    }
    function passTime(m, info, t) {
      const T = rev(drives[m.n]), end = (info.slot + 1) / info.ns;
      const phaseNow = (t % T) / T;
      let dt = end - phaseNow;
      if (dt <= 0.002) dt += 1;
      return t + Math.round(dt * T);
    }
    // Byte offset of a sector in the image (GCR also its tags).
    function blockOf(d, head, s, gcr) {
      if (!gcr) return ((d.track * 2 + head) * 18 + s - 1) * 512;
      let b = 0;
      for (let t = 0; t < d.track; t++) b += FLOPPY.sectorsOn(t) * d.disk.sides;
      return (b + head * FLOPPY.sectorsOn(d.track) + s) * 512;
    }
    function touched(d, head) {
      const disk = d.disk, key = d.track * 2 + head;
      if (disk.cache) disk.cache.delete(key);
      if (disk.mcache) disk.mcache.delete(key);
      disk.dirty = true;
      disk.rev = (disk.rev || 0) + 1;
    }

    function startMedia() {
      if (driveType !== 3 || dop || busy) { invalid(); return; }
      const op = cmd[0] & 0x1f, n = cmd[1] & 1, head = (cmd[1] >> 2) & 1, gcr = !(cmd[0] & 0x40);
      const format = op === 0x0d || op === 0x01, readId = op === 0x0a;
      const m = med = { op, n, head, gcr, format, readId, mt: !!(cmd[0] & 0x80), tags: !!(cmd[0] & 0x20),
        st0: 0, st1: 0, st2: 0, chrn: [0, 0, 0, 0], ended: false };
      toHost = op === 6 || op === 2 || op === 0x1e;
      xTotal = xAvail = xPos = 0;
      m.size = readId ? 0 : gcr ? (m.tags ? 524 : 512) : 128 << Math.min(cmd[format ? 2 : 5], 7);
      if (!format && !readId) m.chrn = [cmd[2], cmd[3], cmd[4], cmd[5]];
      if (format) m.chrn[3] = cmd[2];
      phase = EXEC;
      const d = drives[n];
      if (enabled !== n) m.st0 = 0x0a;
      if (m.st0 || !d.present || sense(n, 8) || sense(n, 0xe)) { finish(); return; }
      if ((op === 5 || format) && !sense(n, 9)) { finish(0x02); return; }
      const size = cmd[format ? 2 : 5];
      if ((!readId && (gcr ? !gcrFormat(size) : size < 1 || size > 6)) || (format && !cmd[3])) { finish(0x04); return; }
      if (op === 2 || op === 0x1e) { trace('unsupported', op); finish(0x04); return; }      // read track, raw dump
      d.activity = now();
      const t = now();
      if (format) {
        // the host sends each sector's ID (and tags, or the whole sector with format/write)
        const per = 4 + (op === 1 ? m.size : gcr && m.tags ? 12 : 0);
        startTransfer(per * cmd[3], false);
        let len;
        if (gcr) len = cmd[3] * (6 * cmd[4] + 728) * 32 * 8 / 15667200 * CLOCK;   // GCR does not wait for the index
        else { const T = rev(d); len = (T - t % T) + T; }                         // MFM: index to index
        m.step = 'format'; mediaAt = t + Math.round(len);
      } else if (readId) {
        m.step = 'id'; m.s = nextId(m, t);
      } else {
        let sectors = m.chrn[2] <= cmd[6] ? cmd[6] - m.chrn[2] + 1 : 1;
        if (m.mt && !head) sectors += cmd[6] + (gcr ? 1 : 0);
        startTransfer(sectors * m.size, op === 6);
        m.step = 'sector'; m.head = head;
        scheduleSector(m, t);
      }
      hooks.schedule();
    }
    function startTransfer(n, host) {
      xTotal = n; xAvail = xPos = 0; toHost = host;
      if (xfer.length < n) xfer = new Uint8Array(n);
      update();
    }
    // Read ID: the next sector of the track to pass the head.
    function nextId(m, t) {
      const d = drives[m.n];
      const ns = m.gcr ? FLOPPY.sectorsOn(d.track) : 18;
      const probe = sectorInfo(m, m.head, m.gcr ? 0 : 1);
      if (!probe) { mediaAt = t + us(400000); m.fail = [0x01, 0]; return 0; }
      const T = rev(d), slot = Math.floor(((t % T) / T) * ns + 1) % ns;
      let s = 0;
      for (let k = 0; k < ns; k++) if ((m.gcr ? slotOf(ns, k) : k) === slot) s = m.gcr ? k : k + 1;
      mediaAt = passTime(m, sectorInfo(m, m.head, s), t);
      return s;
    }
    function scheduleSector(m, t) {
      const info = sectorInfo(m, m.head, m.chrn[2]);
      if (!info || info.id[3] !== m.chrn[3] || m.head !== m.chrn[1]) {
        // not on this track: the search gives up after 400 ms
        m.fail = [sectorInfo(m, m.head, m.gcr ? 0 : 1) ? 0x04 : 0x01, 0];
        mediaAt = t + us(400000);
        return;
      }
      if (info.id[0] !== m.chrn[0]) {
        m.fail = [0x04, m.chrn[0] === 0xff ? 0x02 : 0x10];
        mediaAt = t + us(2000);
        return;
      }
      m.fail = null;
      mediaAt = passTime(m, info, t);
    }
    function mediaTick() {
      const m = med, t = now();
      mediaAt = Infinity;
      if (!m || m.ended) {
        if (m && m.drain) { m.st1 |= 0x10; result7(); }
        return;
      }
      const d = drives[m.n];
      if (!d.disk || !d.motorOn) { finish(); return; }
      d.activity = t;
      if (m.fail) { finish(m.fail[0], m.fail[1]); return; }
      if (m.step === 'id') {
        const info = sectorInfo(m, m.head, m.s);
        m.chrn = info.id.slice();
        finish();
        return;
      }
      if (m.step === 'format') { formatTrack(m); return; }
      // a sector passes under the head
      const b = blockOf(d, m.head, m.chrn[2], m.gcr), done = xAvail;
      if (toHost) {
        if (m.gcr && m.tags) {
          const ti = b / 512 * 12;
          xfer.set(d.disk.tags.subarray(ti, ti + 12), done);
          xfer.set(d.disk.data.subarray(b, b + 512), done + 12);
        } else xfer.set(d.disk.data.subarray(b, b + m.size), done);
        xAvail += m.size;
        update();
      } else {
        if (xAvail < xPos + m.size && !m.waited) {
          // the host is late: wait a little for its bytes
          m.waited = true; mediaAt = t + us(20000); return;
        }
        if (xAvail < xPos + m.size) { finish(0x10); return; }
        const src = xfer.subarray(xPos, xPos + m.size);
        if (m.gcr) {
          const ti = b / 512 * 12;
          if (m.tags) { d.disk.tags.set(src.subarray(0, 12), ti); d.disk.data.set(src.subarray(12, 524), b); }
          else { d.disk.tags.fill(0, ti, ti + 12); d.disk.data.set(src, b); }
        } else d.disk.data.set(src, b);
        touched(d, m.head);
        xPos += m.size; m.waited = false;
        trace('write', d.track, m.head, m.chrn[2]);
      }
      const sizeDone = toHost ? xAvail : xPos;
      // last sector: end of cylinder (the terminal count line is not connected on the AV Macs)
      if (m.chrn[2] === cmd[6] && (!m.mt || m.head)) { finish(0x80); return; }
      if (sizeDone >= xTotal) { finish(0x80); return; }
      advance(m);
      scheduleSector(m, t);
    }
    function advance(m) {
      if (m.chrn[2] === cmd[6]) {
        m.chrn[2] = m.gcr ? 0 : 1;
        if (m.mt) { m.chrn[1] ^= 1; if (!m.chrn[1]) m.chrn[0]++; }
        else m.chrn[0]++;
        m.head = m.chrn[1] & 1;
      } else m.chrn[2]++;
    }
    // Format: the host gave each sector's C, H, R, N (and tags or data); the data is the
    // fill byte (format) or the host's (format/write).
    function formatTrack(m) {
      const d = drives[m.n], disk = d.disk, sc = cmd[3];
      const per = 4 + (m.op === 1 ? m.size : m.gcr && m.tags ? 12 : 0);
      if (xAvail < per * sc) { finish(0x10); return; }
      if (m.gcr ? disk.hd : !disk.hd) { finish(0x02); return; }       // the image cannot hold that encoding
      if (m.gcr && cmd[2] !== disk.format) {
        disk.format = cmd[2]; disk.sides = cmd[2] & 0x20 ? 2 : 1; disk.blocks = disk.sides === 2 ? 1600 : 800;
        if (disk.cache) disk.cache.clear();
      }
      for (let i = 0; i < sc; i++) {
        const o = i * per, c = xfer[o], h = xfer[o + 1] & 1, r = xfer[o + 2];
        if (m.gcr ? r >= FLOPPY.sectorsOn(d.track) || h >= disk.sides : r < 1 || r > 18) continue;
        if (c !== d.track) continue;
        const b = blockOf(d, h, r, m.gcr);
        if (m.op === 1) {
          const src = xfer.subarray(o + 4, o + per);
          if (m.gcr && m.tags) { disk.tags.set(src.subarray(0, 12), b / 512 * 12); disk.data.set(src.subarray(12), b); }
          else { disk.data.set(src.subarray(0, 512), b); if (m.gcr) disk.tags.fill(0, b / 512 * 12, b / 512 * 12 + 12); }
        } else {
          disk.data.fill(cmd[5], b, b + 512);
          if (m.gcr) {
            const ti = b / 512 * 12;
            if (m.tags) disk.tags.set(xfer.subarray(o + 4, o + 16), ti); else disk.tags.fill(0, ti, ti + 12);
          }
        }
        m.chrn = [c, h, r, xfer[o + 3]];
      }
      touched(d, m.head);
      trace('format', d.track, m.head, sc);
      finish();
    }
    function finish(st1, st2) {
      const m = med;
      m.st1 |= st1 || 0; m.st2 |= st2 || 0;
      m.ended = true;
      mediaAt = Infinity;
      if (toHost && xPos < xAvail && !(m.st1 & 0x10)) {
        m.drain = true;                          // the host still has bytes to take
        mediaAt = now() + us(50000);
        update();
        return;
      }
      result7();
    }
    function result7() {
      const m = med;
      med.drain = false;
      mediaAt = Infinity;
      const sensed = intStatus(m.n, 0) | (m.head << 2);
      result[0] = sensed | m.st0 | ((m.st0 || m.st1 || (m.st2 & ~0x40) || (sensed & 0x0a)) ? 0x40 : 0);
      result[1] = m.st1; result[2] = m.st2;
      result.set(m.chrn, 3);
      xTotal = xAvail = xPos = 0;
      beginResult(7, true);
    }

    /* ---- host side ---- */
    function take() {                            // a byte to the host
      if (!toHost || xPos >= xAvail) return 0xff;
      const v = xfer[xPos++];
      if (med && med.drain && xPos >= xAvail) result7();
      else if (xPos >= xAvail) update();
      return v;
    }
    function give(v) {                           // a byte from the host
      if (toHost || xAvail >= xTotal) return;
      xfer[xAvail++] = v;
      if (xAvail >= xTotal) update();
    }

    function wake() { if (drr & 0x40) { drr &= ~0x40; update(); } }

    function status() {
      wake();
      let st = busy | (drives[0].present ? 4 : 0) | (drives[1].present ? 8 : 0);
      switch (phase) {
        case IDLE: st |= 0x80; break;
        case COMMAND: st |= 0x90; break;
        case RESULT: st |= 0xd0; break;
        case DRIVE: st |= 0x10; break;
        case EXEC:
          st |= 0x10;
          if (nonDma()) st |= 0x20 | (toHost ? 0x40 : 0) | (transferRequest() ? 0x80 : 0);
          break;
      }
      return st;
    }
    function rate(v) {
      wake();
      trace('rate', v);
      if (v & 0x80) softReset();
      drr = v & 0x5f;
      update();
    }
    function dataRead() {
      wake();
      if (phase === EXEC && nonDma()) return take();
      if (phase !== RESULT) return 0xff;
      const v = result[resPos];
      resultIrq = false;
      if (!resPos && senseSeek) busy &= ~(1 << senseDrive);
      if (++resPos === resSize) {
        if (senseDrive >= 0) asyncIrq = anyPending();
        commandEnd();
      } else update();
      return v;
    }
    function dataWrite(v) {
      wake();
      if (phase === EXEC && nonDma()) { give(v); return; }
      if (phase !== IDLE && phase !== COMMAND) return;
      if (phase === IDLE) {
        asyncIrq = resultIrq = false;
        cmdSize = 0;
        for (const [o, mask, size] of COMMANDS) if ((v & mask) === o) { cmdSize = size; break; }
        cmdPos = 0;
        phase = COMMAND;
        update();
      }
      cmd[cmdPos++] = v;
      if (!cmdSize) { trace('invalid', v); invalid(); }
      else if (cmdPos === cmdSize) execute();
    }

    function softReset() {
      med = null; mediaAt = Infinity; dop = null; driveAt = Infinity;
      phase = IDLE; cmdPos = cmdSize = resPos = resSize = 0;
      xTotal = xAvail = xPos = 0; toHost = false;
      drr = 2; config = 0x20; specify = driveType = 0; busy = 0;
      pending.fill(NONE); pendStatus.fill(0); pendPcn.fill(0); pcn.fill(0);
      mediaPending.fill(false); mediaOut.fill(true); statusRead.fill(false);
      senseDrive = -1; senseSeek = false; resultIrq = asyncIrq = false; pollDrive = 0;
      pollAt = now() + us(100000);
      enableDrive(-1);
      irqOut = true; update();
    }

    return {
      drives,
      read(r) { return r === 4 ? status() : r === 5 ? dataRead() : 0xff; },
      write(r, v) { if (r === 4) rate(v); else if (r === 5) dataWrite(v); hooks.schedule(); },
      drq,
      dmaRead() { return phase === EXEC && !nonDma() ? take() : 0xff; },
      dmaWrite(v) { if (phase === EXEC && !nonDma()) give(v); },
      nextEvent: () => Math.min(pollAt, driveAt, mediaAt),
      advance(t) {
        if (t >= driveAt) driveTick();
        if (t >= mediaAt) mediaTick();
        if (t >= pollAt) pollTick();
      },
      insert(n, disk) { const d = drives[n]; if (!d.present) return false; d.disk = disk; d.dskchg = true; return true; },
      eject(n) { const d = drives[n], disk = d.disk; d.disk = null; d.motorOn = false; d.dskchg = true; return disk; },
      reset() { for (const d of drives) { d.motorOn = false; d.mfm = false; } softReset(); }
    };
  }

  return { create };
})();

if (typeof module !== 'undefined') module.exports = NEWAGE;
