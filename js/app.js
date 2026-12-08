// User interface: main loop, screen, mouse and keyboard, sound, ROM and disk handling.
'use strict';

(() => {
  const $ = id => document.getElementById(id);
  const canvas = $('screen'), ctx = canvas.getContext('2d');
  let W = 512, H = 342, image = null, pixels = null;
  const BLACK = 0xff000000, WHITE = 0xffffffff;
  // The canvas follows the machine: 512x342 (Plus) or the monitor's size (Mac II, Quadra).
  function setScreenSize(w, h) {
    if (image && w === W && h === H) return;
    W = w; H = h;
    canvas.width = w; canvas.height = h;
    image = ctx.createImageData(w, h);
    pixels = new Uint32Array(image.data.buffer);
    layout();
  }

  // Five machines: the ROM decides which one runs (128 KB: Plus, 256 KB: Mac II, or the SE/30
  // with ROM 97221136, 1 MB: Quadra 700, 2 MB: Quadra 840AV). Each keeps its ROM (IndexedDB
  // files/romKey) and its PRAM (localStorage). superDrive: 1.44 MB floppies; oneDrive: no external drive.
  const MODELS = {
    plus: { name: 'Mac Plus', romSize: 0x20000, romKey: 'rom', pram: 'pram', Machine: () => MAC, rams: ['1', '2', '4'],
      rom: 'Macintosh Plus ROM (128 KB)' },
    ii: { name: 'Mac II', romSize: 0x40000, romKey: 'romII', pram: 'pramII', Machine: () => MACII, rams: ['1', '2', '4', '8'],
      screens: ['640x480', '800x600', '832x624', '1024x768', '1152x870'], rom: 'Macintosh II ROM (256 KB)' },
    se30: { name: 'SE/30', romSize: 0x40000, romKey: 'romSE30', pram: 'pramSE30', Machine: () => MACII, opts: { model: 'se30' },
      rams: ['2', '4', '8', '16', '32'], rom: 'SE/30 ROM (256 KB, checksum 97221136)', superDrive: true },
    q700: { name: 'Quadra 700', romSize: 0x100000, romKey: 'romQ700', pram: 'pramQ700', Machine: () => QUADRA, rams: ['4', '8', '16', '32'],
      screens: ['512x384', '640x480', '832x624', '1152x870'], rom: 'Quadra 700 ROM (1 MB)', superDrive: true },
    q840av: { name: 'Quadra 840AV', romSize: 0x200000, romKey: 'romQ840AV', pram: 'pramQ840AV', Machine: () => QUADRAAV, rams: ['8', '16', '32', '64'],
      screens: ['512x384', '640x480', '832x624', '1024x768', '1152x870'], rom: 'Quadra 840AV ROM (2 MB)', superDrive: true, oneDrive: true }
  };
  const modelOfRom = b => b.length === 0x20000 ? 'plus' : b.length === 0x40000 ? (romChecksum(b) === 0x97221136 ? 'se30' : 'ii') :
    b.length === 0x100000 ? 'q700' : b.length === 0x200000 ? 'q840av' : null;
  const KNOWN_ROMS = {
    0x4d1eeee1: 'Macintosh Plus ROM v1',
    0x4d1eeae1: 'Macintosh Plus ROM v2',
    0x4d1f8172: 'Macintosh Plus ROM v3',
    0x97851db6: 'Macintosh II ROM (800K, v1)',
    0x97221136: 'SE/30 ROM (also II FDHD, IIx, IIcx)',
    0x420dbff3: 'Quadra 700/900 ROM',
    0x5bf10fd1: 'Quadra 660AV/840AV ROM'
  };

  const S = {
    mac: null, rom: null, romName: '', running: false,
    model: STORE.load('model', 'plus'),
    disks: [null, null],                 // disk objects in the drives (also kept by the IWM)
    hds: [null, null],                   // hard disks on SCSI IDs 0 and 1: { name, data, rev, savedRev }
    hdAct: [0, 0],
    // The CD-ROM drive on SCSI ID 3, always there (js/scsi.js, cdCommand); data = null: no disc.
    cd: { cd: true, name: '', data: null, blockSize: 2048, changed: false },
    cdAct: 0,
    speed: STORE.load('speed', '1'),
    ram: STORE.load('ram', '4'),
    screen: STORE.load('screen', '640x480'),           // monitor size (Mac II, Quadra)
    zoom: STORE.load('zoom', 'fit'),
    fastBoot: STORE.load('fastBoot', true),
    sound: STORE.load('sound', true),
    midi: STORE.load('midi', 'synth'),
    midiMap: { clk: 0, t: 0 },
    captured: false, boosting: false,
    lastTime: 0, acc: 0, statClock: 0, statTime: 0
  };

  /* ---------- toast ---------- */
  let toastTimer = 0;
  function toast(text) {
    const t = $('toast');
    t.textContent = text;
    t.classList.add('on');
    clearTimeout(toastTimer);
    toastTimer = setTimeout(() => t.classList.remove('on'), Math.max(3500, text.length * 70));
  }

  /* ---------- MIDI out of the serial ports ---------- */
  const midi = MIDI.create(() => SOUND.context());
  let midiSeen = false;
  // Emulated clock -> audio time: fixed at the start of each batch of frames, plus latency.
  function midiByte(ch, b, at) {
    if (S.midi === 'off') return;
    if (!midiSeen && b >= 0x80 && b < 0xf0) {
      midiSeen = true;
      toast(S.midi === 'synth' ? 'MIDI from the serial port: playing it with the built-in synth.' : 'MIDI from the serial port.');
    }
    midi.byte(ch, b, S.midiMap.t + (at - S.midiMap.clk) / S.mac.CLOCK);
  }

  async function setMidi(value) {
    if (value === 'find') {
      let outs = [];
      try { outs = await midi.devices(); } catch (e) { }
      const sel = $('midi');
      sel.querySelectorAll('option[data-dev]').forEach(o => o.remove());
      if (!outs.length) { toast('No MIDI devices found (or the browser did not allow access).'); sel.value = S.midi.startsWith('dev') ? 'synth' : S.midi; return; }
      outs.forEach(o => { const op = document.createElement('option'); op.value = 'dev:' + o.id; op.dataset.dev = '1'; op.textContent = o.name; sel.insertBefore(op, sel.lastElementChild); });
      sel.value = 'dev:' + outs[0].id;
      value = sel.value;
    }
    S.midi = value;
    if (value.startsWith('dev:')) {
      const outs = await midi.devices();
      midi.setMode('device', outs.find(o => 'dev:' + o.id === value));
    } else {
      midi.setMode(value === 'off' ? 'off' : 'synth');
      STORE.save('midi', value);
    }
  }

  /* ---------- machine ---------- */
  const pramKey = () => MODELS[S.model].pram;
  function createMachine() {
    const pram = STORE.load(pramKey(), null);
    const M = MODELS[S.model];
    if (!M.rams.includes(S.ram)) S.ram = M.rams.includes('4') ? '4' : M.rams[0];
    if (M.oneDrive && S.disks[1]) { keepDisk(S.disks[1]); S.disks[1] = null; updateDrives(); }   // no external drive
    const mac = M.Machine().create({
      ...(M.opts || {}),
      ramSize: parseInt(S.ram) * 1024 * 1024,
      screen: S.screen,
      pram: pram ? Uint8Array.from(pram) : null,
      hooks: {
        sound: s => SOUND.push(s),
        ejected: (n, disk) => onEjected(n, disk),
        activity: () => { },
        serial: (ch, b, at) => midiByte(ch, b, at),
        scsiActivity: (id, kind) => {
          if (id === CD_ID) { S.cdAct = performance.now(); if (kind === 'eject') onCdEjected(); return; }
          S.hdAct[id] = performance.now(); if (S.hds[id]) S.hds[id].lastIo = performance.now();
        },
        pram: savePramSoon,
        halted: id => { toast('The CPU halted (double bus fault). Press Restart.'); updateStats(); },
        powerOff: () => { toast('The Mac turned itself off. Restart starts it again.'); updateStats(); }
      }
    });
    setScreenSize(mac.W, mac.H);
    if (S.rom) mac.loadRom(S.rom);
    S.disks.forEach((d, i) => { if (d) mac.insert(i, d); });
    S.hds.forEach((d, i) => { if (d) mac.scsi.attach(i, d); });
    mac.scsi.attach(CD_ID, S.cd);
    S.mac = mac;
    window.APP.mac = mac;
    return mac;
  }

  let pramTimer = 0;
  function savePramSoon(p) {
    clearTimeout(pramTimer);
    const key = pramKey();
    pramTimer = setTimeout(() => STORE.save(key, Array.from(p)), 500);
  }

  function powerOn() {
    if (!S.rom) return;
    if (!S.mac) createMachine();
    S.cd.changed = !!S.cd.data;            // a drive just powered on reports its disc once
    S.mac.reset();
    S.bootClock = S.mac.clock;
    S.bootPerf = performance.now();
    S.running = true;
    S.boosting = S.fastBoot;
    S.acc = 0;
    $('msg').hidden = true;
    $('resetBtn').disabled = false;
    canvas.classList.add('live');
  }

  function romChecksum(b) { return ((b[0] << 24) | (b[1] << 16) | (b[2] << 8) | b[3]) >>> 0; }

  // The ROM's size picks the model; each model keeps its own ROM.
  function setRom(bytes, name, remember) {
    const model = modelOfRom(bytes);
    if (!model) {
      if (bytes.length === 0x10000) toast('This is a 64 KB ROM (Mac 128K/512K): load a Mac Plus (128 KB), Mac II or SE/30 (256 KB), Quadra 700 (1 MB) or Quadra 840AV (2 MB) ROM.');
      else toast('This file is not a Mac Plus (128 KB), Mac II or SE/30 (256 KB), Quadra 700 (1 MB) or Quadra 840AV (2 MB) ROM.');
      return false;
    }
    const sum = romChecksum(bytes);
    if (!KNOWN_ROMS[sum]) toast(model === 'ii' ? 'Unknown 256 KB ROM: only the first Mac II ROM (800K drives) and the SE/30 ROM (97221136) are supported.' :
      model === 'q700' ? 'Unknown 1 MB ROM: only the Quadra 700/900 ROM (checksum 420DBFF3) is supported.' :
      model === 'q840av' ? 'Unknown 2 MB ROM: only the Quadra 660AV/840AV ROM (checksum 5BF10FD1) is supported.' : 'Unknown ROM: it may not work (expected a Macintosh Plus ROM).');
    if (remember) STORE.put('files', MODELS[model].romKey, { name, bytes });
    if (S.mac && model !== S.model) switchModel(model, bytes, name);
    else { S.model = model; useRom(bytes, name); if (S.mac) S.mac.loadRom(S.rom); }
    STORE.save('model', model);
    updateModel();
    powerOn();
    return true;
  }
  function useRom(bytes, name) {
    S.rom = bytes.slice(0, MODELS[S.model].romSize);
    S.romName = name;
    const sum = romChecksum(S.rom);
    $('romInfo').textContent = (KNOWN_ROMS[sum] || 'Unknown ROM') + ' · checksum ' + sum.toString(16).toUpperCase().padStart(8, '0');
  }
  // Another model: a new machine with the same disks.
  function switchModel(model, bytes, name) {
    if (S.mac) S.disks.forEach((d, i) => { if (d) S.mac.eject(i); });
    S.mac = null;
    S.model = model;
    useRom(bytes, name);
    createMachine();
  }
  function updateModel() {
    $('model').value = S.model;
    const sel = $('ram');
    const M = MODELS[S.model];
    sel.querySelectorAll('option').forEach(o => { o.hidden = !M.rams.includes(o.value); });
    if (!M.rams.includes(S.ram)) { S.ram = S.model === 'q700' || S.model === 'q840av' || S.model === 'se30' ? '8' : '4'; STORE.save('ram', S.ram); }
    sel.value = S.ram;
    document.querySelectorAll('.color-only').forEach(e => { e.hidden = !M.screens; });
    $('blankBtn').title = 'Insert a new blank ' + (M.superDrive ? '1.44 MB' : '800K') + ' disk';
    $('drive1').style.display = M.oneDrive ? 'none' : '';     // (.unit is display: flex)
    if (M.screens) {
      $('screenSize').querySelectorAll('option').forEach(o => { o.hidden = !M.screens.includes(o.value); });
      if (!M.screens.includes(S.screen)) { S.screen = '640x480'; STORE.save('screen', S.screen); }
    }
    $('screenSize').value = S.screen;
  }

  /* ---------- disks ---------- */
  function diskName(i) { const d = S.disks[i]; return d ? d.name : 'Empty'; }

  function updateDrives() {
    for (let i = 0; i < 2; i++) {
      const d = S.disks[i];
      $('dname' + i).textContent = d ? d.name : 'Empty';
      $('dname' + i).title = d ? d.name + (d.hd ? ' (1.44 MB)' : d.sides === 2 ? ' (800K)' : ' (400K)') : '';
      document.querySelector('[data-eject="' + i + '"]').disabled = !d;
      document.querySelector('[data-save="' + i + '"]').disabled = !d;
    }
  }

  function insertDisk(n, disk) {
    if (MODELS[S.model].oneDrive) n = 0;
    if (S.disks[n]) ejectDisk(n);
    S.disks[n] = disk;
    disk.savedRev = disk.rev || 0;
    if (S.mac) S.mac.insert(n, disk);
    updateDrives();
  updateHds();
    toast('Inserted "' + disk.name + '" in the ' + (n ? 'external' : 'internal') + ' drive.' +
      (disk.hd && !MODELS[S.model].superDrive ? ' 1.44 MB disks need a SuperDrive (SE/30, Quadra 700, Quadra 840AV): this Mac cannot read it.' : ''));
  }

  function ejectDisk(n) {
    const disk = S.mac ? S.mac.eject(n) : S.disks[n];
    S.disks[n] = null;
    if (disk) keepDisk(disk);
    updateDrives();
  }

  // The Mac ejected a disk by itself (Eject in the Finder, shut down...).
  function onEjected(n, disk) {
    S.disks[n] = null;
    if (disk) { keepDisk(disk); toast('"' + disk.name + '" ejected' + (disk.dirty ? ' (changes kept in the disk library).' : '.')); }
    updateDrives();
  }

  function freeDrive() { return !S.disks[0] || MODELS[S.model].oneDrive ? 0 : !S.disks[1] ? 1 : 0; }

  async function openDisk(bytes, name, drive, handle) {
    const disk = FLOPPY.parse(bytes, name);
    if (disk) {
      insertDisk(drive === undefined ? freeDrive() : drive, disk);
      keepDisk(disk);
      return;
    }
    if (ARCHIVE.kindOf(bytes)) return openArchive(bytes, name, drive);
    const cd = SCSI.cdImage(bytes, name);
    if (cd) { insertCd(cd, name); return; }
    if (await openHd(bytes, name, undefined, handle)) return;
    toast('"' + name + '" is not a 400K/800K/1.44 MB disk image (DiskCopy 4.2 or raw) or a StuffIt, ZIP, BinHex or MacBinary archive.');
  }

  // Archives: disk images inside them are inserted as they are; other files are copied onto
  // new 800K HFS floppies. The first disk goes in the chosen (or a free) drive, a second one
  // in the other drive if it is empty, and all of them into the disk library.
  async function openArchive(bytes, name, drive) {
    let files;
    try { files = await ARCHIVE.expand(bytes, name); }
    catch (e) { toast('Cannot open "' + name + '": ' + e.message); return; }
    if (!files || !files.length) { toast('"' + name + '" is empty.'); return; }
    // Files bigger than a floppy go on a hard disk volume, which needs the SCSI driver
    // taken from a partitioned hard disk image seen before.
    const driver = await STORE.get('files', 'scsiDriver');
    const { disks, hd, skipped } = ARCHIVE.toDisks(files, name, { driver });
    disks.forEach((d, i) => {
      if (i === 0) insertDisk(drive === undefined ? freeDrive() : drive, d);
      else if (i === 1 && !MODELS[S.model].oneDrive && !S.disks[0] !== !S.disks[1]) insertDisk(freeDrive(), d);
      keepDisk(d);
    });
    const parts = [];
    if (disks.length) parts.push(disks.length === 1 ? '"' + disks[0].name + '"' : disks.length + ' floppies (in the disk library)');
    if (hd && S.hds[0] && S.hds[1]) {
      toast('Both SCSI IDs are in use: detach one hard disk, then open "' + name + '" again.');
      return;
    }
    if (hd) {
      const slot = freeHdSlot();
      attachHd(slot, hd, true);
      keepHd(slot);
      parts.push('hard disk "' + hd.name + '" on SCSI ID ' + slot + (S.running ? ' (restart the Mac to see it)' : ''));
    }
    let msg = 'Unpacked "' + name + '": ' + files.length + ' file' + (files.length > 1 ? 's' : '') + ' → ' + parts.join(' and ') + '.';
    if (skipped.length) msg += ' ' + skipped.length + ' file' + (skipped.length > 1 ? 's are' : ' is') + ' too big for a floppy: attach a partitioned hard disk image once (its SCSI driver is needed), then open the archive again.';
    toast(msg);
  }

  function download(bytes, name) {
    const a = document.createElement('a');
    a.href = URL.createObjectURL(new Blob([bytes], { type: 'application/octet-stream' }));
    a.download = name;
    document.body.appendChild(a);
    a.click();
    setTimeout(() => { URL.revokeObjectURL(a.href); a.remove(); }, 1000);
  }
  const fileName = disk => /\.[a-z0-9]{2,8}$/i.test(disk.name) ? disk.name : disk.name + '.dsk';

  /* ---------- disk library (IndexedDB) ---------- */
  async function keepDisk(disk) {
    disk.savedRev = disk.rev || 0;
    await STORE.put('disks', disk.name, { name: disk.name, bytes: FLOPPY.save(disk), time: Date.now() });
    renderLibrary();
  }

  async function renderLibrary() {
    const list = (await STORE.all('disks')) || [];
    list.sort((a, b) => b.time - a.time);
    const ul = $('library');
    ul.innerHTML = '';
    if (!list.length) { ul.innerHTML = '<li class="empty">No disks yet.</li>'; return; }
    for (const e of list) {
      const li = document.createElement('li');
      const inUse = S.disks.some(d => d && d.name === e.name);
      li.innerHTML = '<span class="lname"></span><span class="lbtns">' +
        '<button class="btn small" data-a="1" title="Insert in the internal drive">Int</button>' +
        '<button class="btn small" data-a="2" title="Insert in the external drive">Ext</button>' +
        '<button class="btn small" data-a="d" title="Download the image">⤓</button>' +
        '<button class="btn small" data-a="x" title="Remove from the library">✕</button></span>';
      li.querySelector('.lname').textContent = e.name + (inUse ? ' (in a drive)' : '');
      li.querySelector('.lname').title = e.name;
      li.querySelectorAll('button').forEach(b => b.onclick = async () => {
        const a = b.dataset.a;
        if (a === 'd') download(e.bytes, e.name);
        else if (a === 'x') { if (inUse) { toast('Eject the disk first.'); return; } await STORE.del('disks', e.name); renderLibrary(); }
        else {
          if (inUse) { toast('That disk is already in a drive.'); return; }
          const disk = FLOPPY.parse(new Uint8Array(e.bytes), e.name);
          if (disk) { insertDisk(a === '1' ? 0 : 1, disk); renderLibrary(); }
        }
      });
      ul.appendChild(li);
    }
  }

  // Store disks the Mac has written to, a few seconds after the last write.
  setInterval(() => {
    for (const d of S.disks) if (d && (d.rev || 0) !== d.savedRev) keepDisk(d);
    // Hard disks are big: store them once the Mac has left them alone for two seconds.
    S.hds.forEach((d, i) => {
      if (d && (d.rev || 0) !== d.savedRev && performance.now() - (d.lastIo || 0) > 2000) keepHd(i);
    });
  }, 3000);

  /* ---------- hard disks (SCSI) ---------- */
  function keepHd(slot) {
    const d = S.hds[slot];
    if (!d) return;
    d.savedRev = d.rev || 0;
    STORE.put('files', 'scsi' + slot, { name: d.name, bytes: d.data, time: Date.now(),
      file: d.file ? { handle: d.file.handle, offset: d.file.offset, length: d.file.length } : null });
    writeBack(d);
  }

  // Hard disks opened through the File System Access API (Chrome, Edge) are also written back
  // to their own file on the computer. Writing needs the user's permission, which the browser
  // only asks for after a click or a key: until then the changes wait (they are in IndexedDB).
  async function writeBack(d) {
    const f = d.file;
    if (!f || !f.handle.createWritable) return;
    if (f.busy) { f.again = true; return; }
    f.busy = true;
    try {
      let perm = await f.handle.queryPermission({ mode: 'readwrite' });
      if (perm !== 'granted') {
        if (!f.askPending) { f.askPending = true; toast('Click the page to let the browser save "' + d.name + '" to its file.'); }
        return;
      }
      const w = await f.handle.createWritable();
      await w.write(d.data.subarray(f.offset, f.offset + f.length));
      await w.close();
      f.saved = true;
    } catch (e) {
      if (!f.failed) { f.failed = true; toast('Cannot write "' + d.name + '" to its file (' + e.message + '): the changes stay in the browser, use ⤓ to download.'); }
    } finally {
      f.busy = false;
      if (f.again) { f.again = false; writeBack(d); }
    }
  }

  // The permission prompt needs a user gesture.
  async function askWritePermission() {
    for (const d of S.hds) {
      const f = d && d.file;
      if (!f || !f.askPending) continue;
      f.askPending = false;
      try {
        const perm = await f.handle.requestPermission({ mode: 'readwrite' });
        if (perm === 'granted') writeBack(d);
        else toast('"' + d.name + '": no permission to write the file, the changes stay in the browser (⤓ downloads the image).');
      } catch (e) { f.askPending = true; }
    }
  }
  window.addEventListener('pointerdown', askWritePermission, true);
  window.addEventListener('keydown', askWritePermission, true);

  function updateHds() {
    for (let i = 0; i < 2; i++) {
      const d = S.hds[i];
      $('hname' + i).textContent = d ? d.name + ' · ' + (d.data.length / 1048576).toFixed(1) + ' MB' : 'None';
      $('hname' + i).title = d ? d.name : '';
      document.querySelector('[data-hdetach="' + i + '"]').disabled = !d;
      document.querySelector('[data-hsave="' + i + '"]').disabled = !d;
    }
  }

  function attachHd(slot, disk, quiet) {
    if (S.hds[slot] && S.mac) S.mac.scsi.detach(slot);
    disk.savedRev = disk.rev || 0;
    S.hds[slot] = disk;
    if (S.mac) S.mac.scsi.attach(slot, disk);
    updateHds();
    if (!quiet) {
      keepHd(slot);
      toast('"' + disk.name + '" is on SCSI ID ' + slot + (S.running ? '. Restart the Mac to use it.' : '.') +
        (disk.file ? ' Changes are saved to the file itself.' : ' Changes are kept in the browser: ⤓ downloads the image.'));
    }
  }

  function detachHd(slot) {
    const d = S.hds[slot];
    if (!d) return;
    if (S.mac) S.mac.scsi.detach(slot);
    if ((d.rev || 0) !== d.savedRev) keepHd(slot);
    S.hds[slot] = null;
    STORE.del('files', 'scsi' + slot);
    updateHds();
    toast('"' + d.name + '" detached' + (S.running ? ': restart the Mac, it does not expect disks to vanish.' : '.'));
  }

  const freeHdSlot = () => (!S.hds[0] ? 0 : !S.hds[1] ? 1 : 0);

  /* ---------- CD-ROM (SCSI ID 3) ---------- */
  // The disc stays in the browser (IndexedDB files/cdrom) until it is ejected; a disc put in
  // while the Mac runs is seen by the Apple CD-ROM extension, which checks the drive.
  const CD_ID = 3;
  function updateCd() {
    $('cdname').textContent = S.cd.data ? S.cd.name + ' · ' + (S.cd.data.length / 1048576).toFixed(0) + ' MB' : 'No disc';
    $('cdname').title = S.cd.data ? S.cd.name : '';
    $('cdEject').disabled = !S.cd.data;
  }
  function insertCd(data, name, quiet) {
    Object.assign(S.cd, { data, name, changed: true });
    updateCd();
    if (!quiet) {
      STORE.put('files', 'cdrom', { name, bytes: data, time: Date.now() });
      toast('"' + name + '" is in the CD-ROM drive (SCSI ID 3). The Mac needs the Apple CD-ROM extension to see it' +
        (S.model === 'plus' ? ' (System 6.0.x or 7 on the Mac Plus).' : '.'));
    }
  }
  function ejectCd() {
    if (!S.cd.data) return;
    const name = S.cd.name;
    Object.assign(S.cd, { data: null, name: '', changed: false });
    STORE.del('files', 'cdrom');
    updateCd();
    toast('"' + name + '" taken out of the CD-ROM drive' + (S.running ? ' (better to eject it from the Mac first: drag it to the Trash).' : '.'));
  }
  function onCdEjected() {                // the Mac ejected the disc (the drive has emptied itself)
    const name = S.cd.name;
    S.cd.name = '';
    STORE.del('files', 'cdrom');
    updateCd();
    toast('"' + name + '" ejected.');
  }

  // A hard disk image: partitioned with a driver as it is; a bare HFS volume gets a partition
  // map and the driver of a partitioned image seen before (kept in the browser).
  // With a file handle the disk is written back to that file (only the volume part of a bare
  // volume, which keeps its own format).
  async function openHd(bytes, name, slot, handle) {
    if (slot === undefined) slot = freeHdSlot();
    const kind = SCSI.kindOf(bytes);
    if (kind === 'scsi') {
      const drv = SCSI.extractDriver(bytes);
      if (drv) STORE.put('files', 'scsiDriver', drv);
      attachHd(slot, { name, data: bytes, file: handle ? { handle, offset: 0, length: bytes.length } : null });
      return true;
    }
    if (kind === 'volume') {
      const drv = await STORE.get('files', 'scsiDriver');
      if (!drv) {
        toast('"' + name + '" is a volume without a SCSI driver: attach a partitioned hard disk image first (its driver is then reused).');
        return true;
      }
      const data = SCSI.wrapVolume(bytes, drv), offset = data.length - Math.ceil(bytes.length / 512) * 512;
      attachHd(slot, { name, data, file: handle ? { handle, offset, length: bytes.length } : null });
      return true;
    }
    return false;
  }

  /* ---------- screen ---------- */
  // Only the rows that changed since the last frame are converted and copied to the canvas
  // (the Mac II's card tracks its video RAM writes; for the Plus the frame buffer is compared
  // with a copy of the last one). After a new canvas or machine everything is drawn.
  let drawnMac = null, drawnImage = null, lastScreen = null;
  function draw() {
    if (!S.mac) return;
    const full = drawnMac !== S.mac || drawnImage !== image;
    drawnMac = S.mac; drawnImage = image;
    const runs = S.mac.render ? S.mac.render(pixels, full) : drawPlus(full);
    for (const [y0, y1] of runs) ctx.putImageData(image, 0, 0, 0, y0, W, y1 - y0);
  }
  function drawPlus(full) {
    const scr = S.mac.screen(), rb = W / 8, runs = [];
    if (full || !lastScreen || lastScreen.length !== scr.length) { lastScreen = new Uint8Array(scr.length); full = true; }
    for (let y = 0; y < H; y++) {
      const o = y * rb;
      if (!full) {
        let same = true;
        for (let x = 0; x < rb; x++) if (scr[o + x] !== lastScreen[o + x]) { same = false; break; }
        if (same) continue;
      }
      let p = y * W;
      for (let x = 0; x < rb; x++) {
        const b = scr[o + x];
        lastScreen[o + x] = b;
        pixels[p] = b & 0x80 ? BLACK : WHITE; pixels[p + 1] = b & 0x40 ? BLACK : WHITE;
        pixels[p + 2] = b & 0x20 ? BLACK : WHITE; pixels[p + 3] = b & 0x10 ? BLACK : WHITE;
        pixels[p + 4] = b & 0x08 ? BLACK : WHITE; pixels[p + 5] = b & 0x04 ? BLACK : WHITE;
        pixels[p + 6] = b & 0x02 ? BLACK : WHITE; pixels[p + 7] = b & 0x01 ? BLACK : WHITE;
        p += 8;
      }
      if (runs.length && runs[runs.length - 1][1] === y) runs[runs.length - 1][1] = y + 1;
      else runs.push([y, y + 1]);
    }
    return runs;
  }

  // "Fit" fills the room the window leaves around the case, the panel and the hint, measured
  // from the page itself. The scale snaps to whole device pixels when that costs little.
  function layout() {
    let z;
    const dpr = window.devicePixelRatio || 1;
    if (document.fullscreenElement) {
      // Full screen: as large as the display allows, sharp when that costs little.
      z = Math.min(window.innerWidth / W, window.innerHeight / H);
      const sharp = Math.floor(z * dpr) / dpr;
      if (sharp >= z * 0.9) z = sharp;
    } else if (S.zoom === 'fit') {
      const w = document.documentElement.clientWidth, narrow = w < 1000;
      const desk = document.querySelector('.desk'), ds = getComputedStyle(desk);
      const padX = parseFloat(ds.paddingLeft) + parseFloat(ds.paddingRight);
      const padY = parseFloat(ds.paddingTop) + parseFloat(ds.paddingBottom);
      const caseW = $('case').offsetWidth - canvas.offsetWidth;
      const machineH = document.querySelector('.machine').offsetHeight - canvas.offsetHeight;
      const gap = parseFloat(ds.columnGap || 0);
      const panel = narrow ? 0 : Array.from(document.querySelectorAll('.panel')).reduce((w, p) => w + p.offsetWidth + gap, 0);
      const availW = w - padX - caseW - panel - 2;
      const availH = narrow ? window.innerHeight * 0.75 : window.innerHeight - document.querySelector('.top').offsetHeight - padY - machineH - 2;
      z = Math.max(0.4, Math.min(availW / W, availH / H));
      const sharp = Math.floor(z * dpr) / dpr;
      if (sharp >= 1 / dpr && sharp >= z * 0.9) z = sharp;
    } else z = parseInt(S.zoom);
    canvas.style.width = W * z + 'px';
    canvas.style.height = H * z + 'px';
    document.documentElement.style.setProperty('--z', z);
  }
  window.addEventListener('resize', layout);

  // Full screen shows only the bezel with the Mac screen; the browser leaves it on Esc.
  function toggleFullscreen() {
    if (document.fullscreenElement) { document.exitFullscreen(); return; }
    const el = document.querySelector('.bezel');
    if (!el.requestFullscreen) { toast('Full screen is not available in this browser.'); return; }
    el.requestFullscreen().then(() => canvas.focus()).catch(() => toast('The browser refused full screen.'));
  }
  document.addEventListener('fullscreenchange', () => {
    layout();
    $('fullBtn').textContent = document.fullscreenElement ? '⛶ Exit full screen' : '⛶ Full screen';
    if (document.fullscreenElement) canvas.focus();
  });
  $('fullBtn').onclick = toggleFullscreen;

  /* ---------- main loop ---------- */
  function updateStats() {
    const el = $('stats');
    if (!S.running) { el.textContent = S.rom ? 'Ready' : 'Powered off'; return; }
    if (S.mac.halted) { el.textContent = S.mac.halted === -1 ? 'Turned off' : 'CPU halted'; return; }
    const now = performance.now();
    if (now - S.statTime >= 1000) {
      const pct = S.statTime ? (S.mac.clock - S.statClock) / S.mac.CLOCK / ((now - S.statTime) / 1000) * 100 : 0;
      S.statClock = S.mac.clock; S.statTime = now;
      // Say why there is no sound, when there is a reason.
      const st = SOUND.state();
      const mute = !S.sound ? ' · sound off' : S.speed !== '1' ? ' · sound only at 1×' :
        st.context !== 'running' ? ' · click the screen to enable sound' : '';
      el.textContent = (S.boosting ? 'Fast memory test · ' : '') + Math.round(pct) + '% of a real ' + MODELS[S.model].name + ' · ' + S.ram + ' MB' + mute;
    }
  }

  function updateLeds() {
    for (let i = 0; i < 2; i++) {
      const d = S.mac && S.mac.drives[i];
      const on = !!(d && d.disk && d.motorOn && S.mac.clock - d.activity < S.mac.CLOCK / 4);
      $('dled' + i).classList.toggle('on', on);
      if (i === 0) $('led0').classList.toggle('on', on);
      $('hled' + i).classList.toggle('on', performance.now() - S.hdAct[i] < 150);
    }
    $('hled3').classList.toggle('on', performance.now() - S.cdAct < 150);
  }

  // Two clocks drive the loop: animation frames while the page is visible, and a worker's
  // timer while it is hidden (browsers stop animation frames in background tabs and slow
  // down page timers, but not the timers of a worker), so the Mac keeps running.
  function loop(now) {
    requestAnimationFrame(loop);
    if (!document.hidden) step(now);
  }
  let ticker = null;
  try {
    // A data: URL also works from file:// (a blob: URL does not there).
    ticker = new Worker('data:text/javascript,' + encodeURIComponent('setInterval(() => postMessage(0), 16);'));
    ticker.onmessage = () => { if (document.hidden) step(performance.now()); };
  } catch (e) { ticker = null; }

  function step(now) {
    const dt = S.lastTime ? Math.min(0.1, (now - S.lastTime) / 1000) : 0;
    S.lastTime = now;
    if (!S.running || !S.mac || S.mac.halted) { updateStats(); return; }

    // The fast start ends when the ROM first touches a floppy or a hard disk, or after 40 emulated seconds.
    if (S.boosting) {
      const busy = S.mac.drives.some(d => d.activity > S.bootClock) || S.hdAct.some(t => t > S.bootPerf);
      if (busy || S.mac.clock - S.bootClock > 40 * S.mac.CLOCK) S.boosting = false;
    }
    // (The boost starts after the startup chime, so the chime plays at the real speed.)
    const max = S.speed === 'max' || (S.boosting && S.mac.clock - S.bootClock > 1.2 * S.mac.CLOCK);
    const ac = SOUND.context();
    S.midiMap = { clk: S.mac.clock, t: ac ? ac.currentTime + 0.1 : 0 };
    const t0 = performance.now();
    if (max) {
      do S.mac.runFrame(); while (performance.now() - t0 < 14 && !S.mac.halted);
      S.acc = 0;
    } else {
      S.acc += dt * 60.15 * parseInt(S.speed);
      let n = Math.min(Math.floor(S.acc), 8);
      S.acc -= Math.floor(S.acc);
      while (n-- > 0 && !S.mac.halted) {
        S.mac.runFrame();
        if (performance.now() - t0 > 30) { S.acc = 0; break; }   // too slow: drop the rest
      }
    }
    SOUND.flush(S.sound && !max && S.speed === '1');
    if (document.hidden) return;              // nobody sees the screen: skip drawing
    draw();
    updateLeds();
    updateStats();
  }

  /* ---------- mouse and keyboard ---------- */
  function macPoint(e) {
    const r = canvas.getBoundingClientRect();
    return [(e.clientX - r.left) * W / r.width, (e.clientY - r.top) * H / r.height];
  }
  canvas.addEventListener('mousemove', e => { if (S.mac) { const [x, y] = macPoint(e); S.mac.mouse(x, y); } });
  canvas.addEventListener('mousedown', e => {
    if (e.button !== 0) return;
    SOUND.unlock();
    canvas.focus();
    if (S.mac) { const [x, y] = macPoint(e); S.mac.mouse(x, y, true); }
    e.preventDefault();
  });
  window.addEventListener('mouseup', e => { if (e.button === 0 && S.mac) S.mac.mouse(...macPoint(e), false); });
  canvas.addEventListener('focus', () => { S.captured = true; document.body.classList.add('captured'); });
  canvas.addEventListener('blur', () => { S.captured = false; document.body.classList.remove('captured'); releaseKeys(); });

  const held = new Set();
  function releaseKeys() { for (const c of held) if (S.mac) S.mac.key(c, false); held.clear(); }
  const keyMap = () => (S.mac && S.mac.keyMap) || KEYBOARD.MAP;    // M0110A (Plus) or ADB (Mac II)
  canvas.addEventListener('keydown', e => {
    if (e.code === 'Escape') { canvas.blur(); return; }
    const k = keyMap()[e.code];
    if (k === undefined) return;
    e.preventDefault();
    if (e.repeat || !S.mac) return;          // the Mac makes its own auto-repeat
    held.add(k);
    S.mac.key(k, true);
  });
  canvas.addEventListener('keyup', e => {
    const k = keyMap()[e.code];
    if (k === undefined || !S.mac) return;
    e.preventDefault();
    held.delete(k);
    S.mac.key(k, false);
  });

  /* ---------- files ---------- */
  async function readFile(f) { return new Uint8Array(await f.arrayBuffer()); }
  const isRomSize = n => n === 0x20000 || n === 0x10000 || n === 0x40000 || n === 0x100000 || n === 0x200000;

  let diskTarget = 0;
  $('romBtn').onclick = $('msgRom').onclick = () => { SOUND.unlock(); $('romFile').click(); };
  $('romFile').onchange = async e => { const f = e.target.files[0]; e.target.value = ''; if (f) setRom(await readFile(f), f.name, true); };
  document.querySelectorAll('[data-insert]').forEach(b => b.onclick = () => { diskTarget = +b.dataset.insert; $('diskFile').click(); });
  $('diskFile').onchange = async e => { const f = e.target.files[0]; e.target.value = ''; if (f) openDisk(await readFile(f), f.name, diskTarget); };
  let hdTarget = 0;
  // Attach…: with the File System Access API the image can be written back to its file.
  document.querySelectorAll('[data-hattach]').forEach(b => b.onclick = async () => {
    hdTarget = +b.dataset.hattach;
    if (!window.showOpenFilePicker) { $('hdFile').click(); return; }
    let handle;
    try { [handle] = await window.showOpenFilePicker({ id: 'hd' }); }
    catch (e) { if (e.name !== 'AbortError') $('hdFile').click(); return; }
    // Ask for write access now, while the click still counts as a user gesture.
    try { await handle.requestPermission({ mode: 'readwrite' }); } catch (e) { }
    const f = await handle.getFile();
    if (!(await openHd(await readFile(f), f.name, hdTarget, handle))) toast('"' + f.name + '" is not a hard disk image (Apple partition map, or an HFS/MFS volume).');
  });
  $('hdFile').onchange = async e => {
    const f = e.target.files[0]; e.target.value = '';
    if (!f) return;
    const b = await readFile(f);
    if (!(await openHd(b, f.name, hdTarget))) toast('"' + f.name + '" is not a hard disk image (Apple partition map, or an HFS/MFS volume).');
  };
  $('cdInsert').onclick = () => $('cdFile').click();
  $('cdFile').onchange = async e => {
    const f = e.target.files[0]; e.target.value = '';
    if (!f) return;
    const b = await readFile(f), cd = SCSI.cdImage(b, f.name);
    if (cd) insertCd(cd, f.name);
    else toast('"' + f.name + '" is not a CD-ROM image (an ISO 9660 or HFS disc of 2048-byte sectors, or a raw .bin).');
  };
  $('cdEject').onclick = ejectCd;
  document.querySelectorAll('[data-hdetach]').forEach(b => b.onclick = () => detachHd(+b.dataset.hdetach));
  document.querySelectorAll('[data-hsave]').forEach(b => b.onclick = () => { const d = S.hds[+b.dataset.hsave]; if (d) download(d.data, d.name); });
  document.querySelectorAll('[data-eject]').forEach(b => b.onclick = () => ejectDisk(+b.dataset.eject));
  document.querySelectorAll('[data-save]').forEach(b => b.onclick = () => {
    const d = S.disks[+b.dataset.save];
    if (d) { if (S.mac) S.mac.flushDisks(); download(FLOPPY.save(d), fileName(d)); }
  });
  let blankCount = 0;
  $('blankBtn').onclick = async () => {
    const names = new Set(((await STORE.all('disks')) || []).map(e => e.name));
    let name;
    do name = 'Blank disk ' + (++blankCount) + '.dsk'; while (names.has(name));
    insertDisk(freeDrive(), FLOPPY.blank(name, !!MODELS[S.model].superDrive));   // a SuperDrive: 1.44 MB
  };
  $('resetBtn').onclick = () => { SOUND.unlock(); powerOn(); canvas.focus(); };

  // Drag and drop: a 128 KB file is a ROM, anything else is tried as a disk.
  let dragDepth = 0;
  window.addEventListener('dragenter', e => { e.preventDefault(); dragDepth++; $('drop').classList.add('on'); });
  window.addEventListener('dragleave', e => { e.preventDefault(); if (--dragDepth <= 0) { dragDepth = 0; $('drop').classList.remove('on'); } });
  window.addEventListener('dragover', e => e.preventDefault());
  window.addEventListener('drop', async e => {
    e.preventDefault(); dragDepth = 0; $('drop').classList.remove('on');
    SOUND.unlock();
    // File handles (to write hard disks back) must be asked for before the first await.
    const files = [...e.dataTransfer.files];
    const handles = [...e.dataTransfer.items].filter(i => i.kind === 'file')
      .map(i => i.getAsFileSystemHandle ? i.getAsFileSystemHandle().catch(() => null) : null);
    for (let k = 0; k < files.length; k++) {
      const f = files[k], b = await readFile(f);
      if (isRomSize(b.length) && !FLOPPY.parse(b, f.name) && !ARCHIVE.kindOf(b)) setRom(b, f.name, true);
      else {
        const h = handles.length === files.length ? await handles[k] : null;
        openDisk(b, f.name, undefined, h && h.kind === 'file' ? h : null);
      }
    }
  });

  /* ---------- settings ---------- */
  function bindSelect(id, key, after) {
    const el = $(id);
    el.value = S[key];
    el.onchange = () => { S[key] = el.value; STORE.save(key, el.value); after && after(); };
  }
  bindSelect('speed', 'speed');
  bindSelect('zoom', 'zoom', layout);
  $('model').onchange = async e => {
    const model = e.target.value;
    const r = await STORE.get('files', MODELS[model].romKey);
    if (!r || !r.bytes) {
      e.target.value = S.model;
      toast('Load the ' + MODELS[model].rom + ' first: Load ROM…');
      return;
    }
    SOUND.unlock();
    setRom(new Uint8Array(r.bytes), r.name, false);
    toast('Now running the ' + MODELS[model].name + '.');
  };
  // A different memory size or monitor needs a new machine: keep the disks, then start again.
  function rebuild(msg) {
    if (!S.mac) return;
    S.disks.forEach((d, i) => { if (d) S.mac.eject(i); });
    S.mac = null;
    createMachine();
    if (S.running) powerOn();
    toast(msg);
  }
  bindSelect('ram', 'ram', () => rebuild('Memory set to ' + S.ram + ' MB: the Mac restarted.'));
  bindSelect('screenSize', 'screen', () => rebuild('Screen set to ' + S.screen.replace('x', ' × ') + ': the Mac restarted.'));
  $('midi').value = S.midi === 'off' ? 'off' : 'synth';
  if (S.midi.startsWith('dev')) S.midi = 'synth';
  midi.setMode(S.midi);
  $('midi').onchange = e => { SOUND.unlock(); setMidi(e.target.value); };
  $('fastBoot').checked = S.fastBoot;
  $('fastBoot').onchange = e => { S.fastBoot = e.target.checked; STORE.save('fastBoot', S.fastBoot); if (!S.fastBoot) S.boosting = false; };
  $('sound').checked = S.sound;
  $('sound').onchange = e => { S.sound = e.target.checked; STORE.save('sound', S.sound); if (S.sound) SOUND.unlock(); };
  window.addEventListener('pointerdown', () => SOUND.unlock(), { once: true });

  // Hooks for tests and the console.
  window.APP = {
    S, mac: null,
    loadRom: (bytes, name) => setRom(bytes, name || 'ROM', false),
    insert: (n, bytes, name) => openDisk(bytes, name || 'Disk', n),
    attachHd: (n, bytes, name) => openHd(bytes, name || 'Hard disk', n),
    insertCd: (bytes, name) => { const cd = SCSI.cdImage(bytes, name || 'disc.iso'); if (cd) insertCd(cd, name || 'disc.iso'); return !!cd; },
    ejectCd,
    eject: ejectDisk, powerOn, draw,
    mouse: (x, y, down) => S.mac && S.mac.mouse(x, y, down),
    key: (code, down) => S.mac && S.mac.key(code, down),
    midi
  };

  /* ---------- start ---------- */
  if (!MODELS[S.model]) S.model = 'plus';
  { const [w, h] = MODELS[S.model].screens ? S.screen.split('x').map(Number) : [512, 342]; setScreenSize(w, h); }
  updateModel();
  updateDrives();
  updateCd();
  renderLibrary();
  draw();
  requestAnimationFrame(loop);
  // A ROM loaded on an earlier visit starts the Mac right away.
  // Hard disks and the ROM of an earlier visit come back, and the Mac starts right away.
  (async () => {
    for (let i = 0; i < 2; i++) {
      const h = await STORE.get('files', 'scsi' + i);
      if (h && h.bytes && !S.hds[i]) {
        const data = new Uint8Array(h.bytes);
        const file = h.file && h.file.handle ? { handle: h.file.handle, offset: h.file.offset, length: h.file.length } : null;
        attachHd(i, { name: h.name, data, file }, true);
      }
    }
    const c = await STORE.get('files', 'cdrom');
    if (c && c.bytes && !S.cd.data) insertCd(new Uint8Array(c.bytes), c.name, true);
    let r = await STORE.get('files', MODELS[S.model].romKey);
    for (const k in MODELS) if (!r || !r.bytes) r = await STORE.get('files', MODELS[k].romKey);
    if (r && r.bytes && !S.rom) setRom(new Uint8Array(r.bytes), r.name, false);
  })();
})();
