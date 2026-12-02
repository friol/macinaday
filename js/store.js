// Browser storage: the ROM and the disk library live in IndexedDB (they are binary and
// large), the parameter RAM and the settings in localStorage. Everything fails quietly:
// the emulator still works when storage is not available.
'use strict';

const STORE = (() => {
  const DB = 'day29', VERSION = 1;
  let dbp = null;

  function open() {
    if (dbp) return dbp;
    dbp = new Promise((resolve) => {
      try {
        const req = indexedDB.open(DB, VERSION);
        req.onupgradeneeded = () => {
          const db = req.result;
          if (!db.objectStoreNames.contains('files')) db.createObjectStore('files');
          if (!db.objectStoreNames.contains('disks')) db.createObjectStore('disks');
        };
        req.onsuccess = () => resolve(req.result);
        req.onerror = () => resolve(null);
      } catch (e) { resolve(null); }
    });
    return dbp;
  }

  async function tx(store, mode, fn) {
    const db = await open();
    if (!db) return undefined;
    return new Promise((resolve) => {
      try {
        const t = db.transaction(store, mode);
        const req = fn(t.objectStore(store));
        t.oncomplete = () => resolve(req ? req.result : undefined);
        t.onerror = t.onabort = () => resolve(undefined);
      } catch (e) { resolve(undefined); }
    });
  }

  return {
    get: (store, key) => tx(store, 'readonly', s => s.get(key)),
    put: (store, key, value) => tx(store, 'readwrite', s => s.put(value, key)),
    del: (store, key) => tx(store, 'readwrite', s => s.delete(key)),
    all: (store) => tx(store, 'readonly', s => s.getAll()),
    // Small values in localStorage.
    load(key, fallback) { try { const v = localStorage.getItem('day29.' + key); return v === null ? fallback : JSON.parse(v); } catch (e) { return fallback; } },
    save(key, value) { try { localStorage.setItem('day29.' + key, JSON.stringify(value)); } catch (e) { } }
  };
})();
