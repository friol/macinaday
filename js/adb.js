// Apple Desktop Bus of the Macintosh II: the ADB transceiver on VIA 1 (state lines ST0/ST1 on
// PB4/PB5, interrupt line /INT on PB3, data through the shift register) with an Apple
// Extended Keyboard at address 2 and a mouse at address 3. Byte level, as MAME's macadb:
// every change of state shifts one byte (about 0.8 ms), then the VIA flags the shift register.
//   state 0  new command: the byte the Mac shifted out is the command (talk, listen, reset)
//   state 1/2 data, even and odd: a talk sends the device's bytes, then $FF with /INT low
//            (no more data or no answer); a listen takes the Mac's bytes
//   state 3  idle: the transceiver polls the last device talked to and, when it has data,
//            shifts a byte with /INT high; data from another device asserts /INT (service
//            request), and the Mac goes looking for it.
// The mouse only reports its button: the position goes to the low-memory globals (as on the
// Plus), so the cursor follows the host pointer exactly.
'use strict';

const ADB = (() => {
  // Browser KeyboardEvent.code -> ADB key code (Apple Extended Keyboard).
  const MAP = {
    KeyA: 0x00, KeyS: 0x01, KeyD: 0x02, KeyF: 0x03, KeyH: 0x04, KeyG: 0x05, KeyZ: 0x06, KeyX: 0x07,
    KeyC: 0x08, KeyV: 0x09, IntlBackslash: 0x0a, KeyB: 0x0b, KeyQ: 0x0c, KeyW: 0x0d, KeyE: 0x0e, KeyR: 0x0f,
    KeyY: 0x10, KeyT: 0x11, Digit1: 0x12, Digit2: 0x13, Digit3: 0x14, Digit4: 0x15, Digit6: 0x16, Digit5: 0x17,
    Equal: 0x18, Digit9: 0x19, Digit7: 0x1a, Minus: 0x1b, Digit8: 0x1c, Digit0: 0x1d, BracketRight: 0x1e, KeyO: 0x1f,
    KeyU: 0x20, BracketLeft: 0x21, KeyI: 0x22, KeyP: 0x23, Enter: 0x24, KeyL: 0x25, KeyJ: 0x26, Quote: 0x27,
    KeyK: 0x28, Semicolon: 0x29, Backslash: 0x2a, Comma: 0x2b, Slash: 0x2c, KeyN: 0x2d, KeyM: 0x2e, Period: 0x2f,
    Tab: 0x30, Space: 0x31, Backquote: 0x32, Backspace: 0x33, Escape: 0x35,
    MetaLeft: 0x37, MetaRight: 0x37, ControlLeft: 0x37, ControlRight: 0x37,   // Ctrl also acts as Command
    ShiftLeft: 0x38, ShiftRight: 0x38, CapsLock: 0x39, AltLeft: 0x3a, AltRight: 0x3a,
    ArrowLeft: 0x3b, ArrowRight: 0x3c, ArrowDown: 0x3d, ArrowUp: 0x3e,
    NumpadDecimal: 0x41, NumpadMultiply: 0x43, NumpadAdd: 0x45, NumLock: 0x47, NumpadDivide: 0x4b,
    NumpadEnter: 0x4c, NumpadSubtract: 0x4e, NumpadEqual: 0x51, Numpad0: 0x52, Numpad1: 0x53, Numpad2: 0x54,
    Numpad3: 0x55, Numpad4: 0x56, Numpad5: 0x57, Numpad6: 0x58, Numpad7: 0x59, Numpad8: 0x5b, Numpad9: 0x5c,
    F5: 0x60, F6: 0x61, F7: 0x62, F3: 0x63, F8: 0x64, F9: 0x65, F11: 0x67, F13: 0x69, F14: 0x6b, F10: 0x6d,
    F12: 0x6f, F15: 0x71, Insert: 0x72, Home: 0x73, PageUp: 0x74, Delete: 0x75, F4: 0x76, End: 0x77,
    F2: 0x78, PageDown: 0x79, F1: 0x7a
  };

  // The devices on the bus: keyboard at 2, mouse at 3 (also used by the Cuda of the AV Macs).
  function devices() {
    const kbd = { def: 2, defHandler: 2, handlers: [1, 2, 3], queue: [] };
    const mouse = { def: 3, defHandler: 1, handlers: [1, 2], down: false, sent: false };
    const devs = [kbd, mouse];

    function reset() {
      for (const d of devs) { d.addr = d.def; d.handler = d.defHandler; d.srq = true; }
      kbd.queue.length = 0;
      mouse.sent = mouse.down;
    }
    reset();

    const find = a => devs.find(d => d.addr === a);
    const hasData = d => d === kbd ? kbd.queue.length > 0 : mouse.down !== mouse.sent;

    // The bytes a device answers to a talk, or null (no answer: a time-out).
    function talk(d, reg) {
      if (!d) return null;
      if (reg === 3) return [0x60 | d.addr, d.handler];
      if (d === kbd) {
        if (reg === 2) return [0xff, 0xff];               // modifier keys: none held
        if (reg !== 0 || !kbd.queue.length) return null;
        const a = kbd.queue.shift();
        return [a, kbd.queue.length ? kbd.queue.shift() : 0xff];
      }
      if (reg !== 0 || !hasData(mouse)) return null;
      mouse.sent = mouse.down;
      return [mouse.down ? 0x00 : 0x80, 0x80];            // button, no movement
    }

    function listen(d, reg, b) {
      if (!d || reg !== 3 || b.length < 2) return;
      const addr = b[0] & 15, h = b[1];
      if (h === 0xfe) d.addr = addr;                       // move (no collisions here)
      else if (h === 0) { d.addr = addr; d.srq = (b[0] & 0x20) !== 0; }
      else if (d.handlers.includes(h)) d.handler = h;
    }

    return {
      devs, reset, find, hasData, talk, listen,
      key(code, down) {
        kbd.queue.push(code | (down ? 0 : 0x80));
        if (kbd.queue.length > 64) kbd.queue.splice(0, kbd.queue.length - 64);
      },
      button(down) { mouse.down = down; }
    };
  }

  function create(hooks) {
    // hooks: via, now(), clock (CPU Hz)
    const BYTE = Math.round(hooks.clock * 0.0008);
    const POLL = Math.round(hooks.clock * 0.011);
    const bus = devices(), devs = bus.devs, find = bus.find, hasData = bus.hasData, talk = bus.talk, listen = bus.listen;
    const resetDevices = bus.reset;
    let state = 3, doneAt = 0, pollAt = 0, intLow = false;
    let listening = false, lAddr = 0, lReg = 0, lBytes = [], out = [], send = 0xff, lastTalk = -1;

    function begin(s) {
      const now = hooks.now();
      if (s === 3) { intLow = false; doneAt = 0; pollAt = now + POLL; return; }
      if (s === 0) { intLow = false; doneAt = now + BYTE; return; }
      if (!listening) {
        if (out.length) send = out.shift();
        else { send = 0xff; intLow = true; }               // no (more) data
      }
      doneAt = now + BYTE;
    }

    function done(s) {
      const via = hooks.via;
      if (s === 0) {
        const cmd = via.state.sr, addr = cmd >> 4, reg = cmd & 3;
        listening = false; out = [];
        switch ((cmd >> 2) & 3) {
          case 0: if (reg === 0) resetDevices(); break;   // SendReset (Flush: nothing to do)
          case 2: listening = true; lAddr = addr; lReg = reg; lBytes = []; break;
          case 3: lastTalk = addr; out = talk(find(addr), reg) || []; break;
        }
        // Another device with data asks for service during the command.
        if (devs.some(d => d.addr !== addr && hasData(d))) intLow = true;
        via.flag(via.IFR_SR);
        return;
      }
      if (s === 1 || s === 2) {
        if (listening) {
          lBytes.push(via.state.sr);
          if (lBytes.length === 2) listen(find(lAddr), lReg, lBytes);
          via.flag(via.IFR_SR);
        } else via.shiftIn(send);
      }
    }

    // Idle: auto-poll the last device talked to; any other device with data raises /INT.
    // The answer to a talk the Mac sent just before going idle comes first: it was already
    // taken from the device (polling again would replace it, and the first key typed after a
    // service request was lost).
    function poll(now) {
      pollAt = now + POLL;
      const last = find(lastTalk);
      if (out.length || (last && hasData(last))) {
        if (!out.length) out = talk(last, 0) || [];
        intLow = false;
        hooks.via.shiftIn(0xff);
      } else if (devs.some(hasData)) {
        intLow = true;
        hooks.via.shiftIn(0xff);
      }
    }

    return {
      MAP,
      // VIA 1 port B changed: the state lines.
      portB(v) {
        const s = (v >> 4) & 3;
        if (s !== state) { state = s; begin(s); }
      },
      // Bit for VIA 1 port B: PB3 is /INT.
      intBit: () => (intLow ? 0 : 0x08),
      key: bus.key,
      button: bus.button,
      run(now) {
        if (doneAt && now >= doneAt) { doneAt = 0; done(state); }
        if (state === 3 && pollAt && now >= pollAt) poll(now);
      },
      nextEvent() {
        let t = doneAt || Infinity;
        if (state === 3 && pollAt) t = Math.min(t, pollAt);
        return t;
      },
      reset() { resetDevices(); state = 3; doneAt = 0; pollAt = 0; intLow = false; listening = false; out = []; lastTalk = -1; }
    };
  }

  return { create, devices, MAP };
})();

if (typeof module !== 'undefined') module.exports = ADB;
