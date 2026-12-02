// Macintosh Plus keyboard (M0110A) on the VIA shift register.
// The Mac shifts a command out (Inquiry, Instant, Model, Test); the keyboard answers with
// one byte: a key transition ((code << 1) | 1, bit 7 set on release) or $7B (nothing).
// Keypad and arrow keys answer $79 first; the Mac then asks for the code with Instant.
'use strict';

const KEYBOARD = (() => {
  const CLOCK = 7833600;
  const NULL_KEY = 0x7b;

  // Browser KeyboardEvent.code -> Mac Plus key code. Codes >= 0x40 are keypad/arrow keys.
  const MAP = {
    KeyA: 0x00, KeyS: 0x01, KeyD: 0x02, KeyF: 0x03, KeyH: 0x04, KeyG: 0x05, KeyZ: 0x06, KeyX: 0x07,
    KeyC: 0x08, KeyV: 0x09, IntlBackslash: 0x0a, KeyB: 0x0b, KeyQ: 0x0c, KeyW: 0x0d, KeyE: 0x0e, KeyR: 0x0f,
    KeyY: 0x10, KeyT: 0x11, Digit1: 0x12, Digit2: 0x13, Digit3: 0x14, Digit4: 0x15, Digit6: 0x16, Digit5: 0x17,
    Equal: 0x18, Digit9: 0x19, Digit7: 0x1a, Minus: 0x1b, Digit8: 0x1c, Digit0: 0x1d, BracketRight: 0x1e, KeyO: 0x1f,
    KeyU: 0x20, BracketLeft: 0x21, KeyI: 0x22, KeyP: 0x23, Enter: 0x24, KeyL: 0x25, KeyJ: 0x26, Quote: 0x27,
    KeyK: 0x28, Semicolon: 0x29, Backslash: 0x2a, Comma: 0x2b, Slash: 0x2c, KeyN: 0x2d, KeyM: 0x2e, Period: 0x2f,
    Tab: 0x30, Space: 0x31, Backquote: 0x32, Backspace: 0x33, Delete: 0x33,
    MetaLeft: 0x37, MetaRight: 0x37, ControlLeft: 0x37, ControlRight: 0x37,   // Ctrl also acts as Command
    ShiftLeft: 0x38, ShiftRight: 0x38, CapsLock: 0x39, AltLeft: 0x3a, AltRight: 0x3a,
    NumpadDecimal: 0x41, ArrowRight: 0x42, NumpadMultiply: 0x43, NumpadAdd: 0x45, ArrowLeft: 0x46,
    NumLock: 0x47, ArrowDown: 0x48, NumpadDivide: 0x4b, NumpadEnter: 0x4c, ArrowUp: 0x4d, NumpadSubtract: 0x4e,
    NumpadEqual: 0x51, Numpad0: 0x52, Numpad1: 0x53, Numpad2: 0x54, Numpad3: 0x55, Numpad4: 0x56,
    Numpad5: 0x57, Numpad6: 0x58, Numpad7: 0x59, Numpad8: 0x5b, Numpad9: 0x5c
  };

  function create(hooks) {
    // hooks: via, now()
    const queue = [];             // pending transitions, each a list of bytes
    let sendAt = 0, sentCmd = 0;  // the Mac's command finishes shifting out at sendAt
    let respAt = 0, resp = 0;     // our answer is ready at respAt
    let waitUntil = 0;            // an Inquiry waiting for a key

    function respond(b, at) { resp = b; respAt = at; waitUntil = 0; }

    function command(c) {
      const now = hooks.now();
      switch (c) {
        case 0x10:                                     // Inquiry: wait up to 1/4 s for a key
          if (queue.length) respond(queue.shift(), now + 2000);
          else waitUntil = now + CLOCK / 4;
          break;
        case 0x14: respond(queue.length ? queue.shift() : NULL_KEY, now + 2000); break;   // Instant
        case 0x16: queue.length = 0; respond(0x0b, now + 2000); break;                    // Model
        case 0x36: respond(0x7d, now + 2000); break;                                      // Test: ACK
        default: respond(NULL_KEY, now + 2000);
      }
    }

    return {
      MAP,
      // The Mac wrote the shift register in shift-out mode.
      srOut(b) { sentCmd = b; sendAt = hooks.now() + 1600; respAt = 0; waitUntil = 0; },
      pending: () => queue.length,
      key(code, down) {
        if (code >= 0x40) {
          queue.push(0x79);
          queue.push((((code & 0x3f) << 1) | 1) | (down ? 0 : 0x80));
        } else queue.push(((code << 1) | 1) | (down ? 0 : 0x80));
        if (queue.length > 64) queue.splice(0, queue.length - 64);
      },
      // Called by the scheduler; returns nothing. nextEvent() says when to call again.
      run(now) {
        if (sendAt && now >= sendAt) {
          sendAt = 0;
          // "Shifted out" only matters if the Mac still waits for it; the Plus ROM switches
          // to shift-in right away, and a late flag would read as a bogus answer.
          if (hooks.via.shiftMode() >= 4) hooks.via.flag(hooks.via.IFR_SR);
          command(sentCmd);
        }
        if (waitUntil) {
          if (queue.length) respond(queue.shift(), now + 2000);
          else if (now >= waitUntil) respond(NULL_KEY, now);
        }
        if (respAt && now >= respAt) {
          if (hooks.via.shiftMode() === 3) { respAt = 0; hooks.via.shiftIn(resp); }
          else respAt = now + 2000;                 // not listening yet: try again shortly
        }
      },
      nextEvent() {
        let t = Infinity;
        if (sendAt) t = sendAt;
        if (respAt) t = Math.min(t, respAt);
        if (waitUntil) t = Math.min(t, queue.length ? 0 : waitUntil);
        return t;
      },
      reset() { queue.length = 0; sendAt = respAt = waitUntil = 0; }
    };
  }

  return { create, MAP };
})();

if (typeof module !== 'undefined') module.exports = KEYBOARD;
