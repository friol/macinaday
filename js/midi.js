// MIDI out of the serial ports. Mac music programs send MIDI through a MIDI interface on
// the modem or printer port; the bytes the emulated SCC sends are parsed here and played by
// a small General MIDI-ish synthesizer (WebAudio), or forwarded to a real MIDI device of the
// computer through Web MIDI.
'use strict';

const MIDI = (() => {
  // Message length by status (data bytes).
  const dataLen = s => (s >= 0xf0 ? [0, 1, 2, 1, 0, 0, 0, 0][s & 7] : [2, 2, 2, 2, 1, 1, 2][(s >> 4) - 8]);

  /* ---------- parser: bytes in, complete messages out ---------- */
  function parser(onMessage) {
    let status = 0, need = 0, data = [], sysex = false;
    return b => {
      if (b >= 0xf8) { onMessage([b]); return; }                 // real time: any moment
      if (sysex) {                                               // system exclusive: skipped
        if (!(b & 0x80)) return;
        sysex = false;
        if (b === 0xf7) return;
      }
      if (b === 0xf0) { sysex = true; status = 0; return; }
      if (b & 0x80) {
        status = b; need = dataLen(b); data = [];
        if (!need) { onMessage([b]); if (b >= 0xf0) status = 0; }
        return;
      }
      if (!status) return;                                       // data without a status
      data.push(b);
      if (data.length === need) {
        onMessage([status].concat(data));
        data = [];
        if (status >= 0xf0) status = 0;                          // system messages have no running status
      }
    };
  }

  /* ---------- built-in synthesizer ---------- */
  function synth(ac) {
    const master = ac.createGain();
    master.gain.value = 0.25;
    const comp = ac.createDynamicsCompressor();
    master.connect(comp); comp.connect(ac.destination);
    const chans = Array.from({ length: 16 }, () => ({ program: 0, volume: 100 / 127, expr: 1, bend: 0, sustain: false, held: new Set() }));
    const voices = new Map();                                    // key ch*128+note -> voice
    let noise = null;

    const freq = (note, bend) => 440 * Math.pow(2, (note - 69 + bend) / 12);

    // Timbre by General MIDI family: waveform, filter, envelope (attack, decay, sustain level, release).
    function patch(p) {
      const f = p >> 3;
      if (f === 0) return { wave: 'triangle', cut: 4000, a: 0.005, d: 1.6, s: 0, r: 0.3 };        // piano
      if (f === 1) return { wave: 'sine', cut: 8000, a: 0.002, d: 0.8, s: 0, r: 0.3 };            // chromatic percussion
      if (f === 2) return { wave: 'square', cut: 2500, a: 0.01, d: 0.1, s: 0.8, r: 0.08 };        // organ
      if (f === 3) return { wave: 'sawtooth', cut: 2200, a: 0.004, d: 1.0, s: 0.15, r: 0.2 };    // guitar
      if (f === 4) return { wave: 'triangle', cut: 1200, a: 0.005, d: 0.6, s: 0.4, r: 0.12 };    // bass
      if (f === 5 || f === 6) return { wave: 'sawtooth', cut: 2400, a: 0.08, d: 0.3, s: 0.8, r: 0.35 };   // strings, ensemble
      if (f === 7) return { wave: 'sawtooth', cut: 3000, a: 0.03, d: 0.2, s: 0.8, r: 0.15 };     // brass
      if (f === 8 || f === 9) return { wave: 'square', cut: 3000, a: 0.03, d: 0.2, s: 0.7, r: 0.12 };     // reed, pipe
      if (f === 10) return { wave: 'sawtooth', cut: 5000, a: 0.01, d: 0.3, s: 0.7, r: 0.15 };    // synth lead
      if (f === 11) return { wave: 'sawtooth', cut: 1800, a: 0.2, d: 0.5, s: 0.8, r: 0.6 };      // synth pad
      return { wave: 'triangle', cut: 3000, a: 0.01, d: 0.5, s: 0.5, r: 0.2 };
    }

    function noiseBuffer() {
      if (noise) return noise;
      noise = ac.createBuffer(1, ac.sampleRate, ac.sampleRate);
      const d = noise.getChannelData(0);
      for (let i = 0; i < d.length; i++) d[i] = Math.random() * 2 - 1;
      return noise;
    }

    // Channel 10: drums from noise and a falling sine.
    function drum(note, vel, t) {
      const g = ac.createGain();
      g.connect(master);
      const amp = vel / 127 * chans[9].volume * 1.2;
      if (note === 35 || note === 36) {                          // bass drum
        const o = ac.createOscillator();
        o.frequency.setValueAtTime(140, t); o.frequency.exponentialRampToValueAtTime(45, t + 0.12);
        g.gain.setValueAtTime(amp, t); g.gain.exponentialRampToValueAtTime(0.001, t + 0.3);
        o.connect(g); o.start(t); o.stop(t + 0.32);
        return;
      }
      const src = ac.createBufferSource();
      src.buffer = noiseBuffer();
      const f = ac.createBiquadFilter();
      let len = 0.15;
      if (note === 42 || note === 44) { f.type = 'highpass'; f.frequency.value = 7000; len = 0.05; }
      else if (note === 46 || note === 49 || note === 51 || note === 57) { f.type = 'highpass'; f.frequency.value = 5000; len = 0.4; }
      else if (note === 38 || note === 40) { f.type = 'bandpass'; f.frequency.value = 1800; len = 0.18; }
      else { f.type = 'bandpass'; f.frequency.value = 300 + (note - 35) * 40; len = 0.2; }
      g.gain.setValueAtTime(amp, t); g.gain.exponentialRampToValueAtTime(0.001, t + len);
      src.connect(f); f.connect(g); src.start(t, Math.random() * 0.5); src.stop(t + len + 0.02);
    }

    function release(v, t) {
      if (v.released) return;
      v.released = true;
      v.env.gain.cancelScheduledValues(t);
      v.env.gain.setTargetAtTime(0, t, v.p.r / 3);
      v.osc.stop(t + v.p.r * 2 + 0.05);
    }

    function noteOn(ch, note, vel, t) {
      if (ch === 9) { drum(note, vel, t); return; }
      const key = ch * 128 + note;
      if (voices.has(key)) release(voices.get(key), t);
      if (voices.size >= 32) { const [k, v] = voices.entries().next().value; release(v, t); voices.delete(k); }
      const c = chans[ch], p = patch(c.program);
      const osc = ac.createOscillator();
      osc.type = p.wave;
      osc.frequency.setValueAtTime(freq(note, c.bend), t);
      const filt = ac.createBiquadFilter();
      filt.type = 'lowpass';
      filt.frequency.value = Math.min(p.cut + vel * 20, 12000);
      const env = ac.createGain();
      const peak = (vel / 127) * c.volume * c.expr * 0.5;
      env.gain.setValueAtTime(0, t);
      env.gain.linearRampToValueAtTime(peak, t + p.a);
      env.gain.setTargetAtTime(peak * p.s, t + p.a, p.d / 3);
      osc.connect(filt); filt.connect(env); env.connect(master);
      osc.start(t);
      if (p.s === 0) osc.stop(t + p.a + p.d * 2.5);
      voices.set(key, { osc, env, p, note, ch, released: false });
      osc.onended = () => { if (voices.get(key) && voices.get(key).osc === osc) voices.delete(key); };
    }

    function noteOff(ch, note, t) {
      const key = ch * 128 + note, v = voices.get(key);
      if (!v) return;
      if (chans[ch].sustain) { chans[ch].held.add(key); return; }
      release(v, t);
      voices.delete(key);
    }

    return {
      message(m, t) {
        t = Math.max(t, ac.currentTime);
        const s = m[0], ch = s & 15, type = s & 0xf0;
        if (type === 0x90 && m[2] > 0) noteOn(ch, m[1], m[2], t);
        else if (type === 0x80 || type === 0x90) noteOff(ch, m[1], t);
        else if (type === 0xc0) chans[ch].program = m[1];
        else if (type === 0xe0) {
          const c = chans[ch];
          c.bend = ((m[2] << 7 | m[1]) - 8192) / 8192 * 2;
          for (const v of voices.values()) if (v.ch === ch) v.osc.frequency.setValueAtTime(freq(v.note, c.bend), t);
        } else if (type === 0xb0) {
          const c = chans[ch];
          if (m[1] === 7) c.volume = m[2] / 127;
          else if (m[1] === 11) c.expr = m[2] / 127;
          else if (m[1] === 64) {
            c.sustain = m[2] >= 64;
            if (!c.sustain) { for (const k of c.held) { const v = voices.get(k); if (v) { release(v, t); voices.delete(k); } } c.held.clear(); }
          } else if (m[1] === 120 || m[1] === 123) {                // all sound / notes off
            for (const [k, v] of voices) if (v.ch === ch) { release(v, t); voices.delete(k); }
          } else if (m[1] === 121) { c.volume = 100 / 127; c.expr = 1; c.bend = 0; c.sustain = false; }
        } else if (s === 0xff) this.reset(t);
      },
      reset(t) { for (const v of voices.values()) release(v, t || ac.currentTime); voices.clear(); chans.forEach(c => { c.sustain = false; c.held.clear(); c.bend = 0; }); }
    };
  }

  /* ---------- the MIDI out: parsers for both ports, built-in synth or Web MIDI ---------- */
  function create(getContext) {
    let mode = 'synth', device = null, syn = null, access = null;
    let count = 0;
    const deliver = (m, t) => {
      count++;
      if (mode === 'synth') {
        const ac = getContext();
        if (!ac) return;
        if (!syn) syn = synth(ac);
        syn.message(m, t);
      } else if (mode === 'device' && device) {
        const ac = getContext();
        const ms = ac ? performance.now() + Math.max(0, (t - ac.currentTime) * 1000) : performance.now();
        try { device.send(m, ms); } catch (e) { }
      }
    };
    const parsers = [0, 1].map(() => parser(m => deliver(m, parsers.time)));
    return {
      // A byte sent on serial channel ch (0 = modem, 1 = printer), to be heard at audio time t.
      byte(ch, b, t) { parsers.time = t; parsers[ch](b); },
      setMode(m, dev) {
        if (syn) syn.reset();
        if (device && mode === 'device') try { device.send([0xb0, 123, 0]); } catch (e) { }
        mode = m; device = dev || null;
      },
      // Ask the browser for the MIDI outputs of the computer (needs permission).
      async devices() {
        if (!navigator.requestMIDIAccess) return [];
        if (!access) access = await navigator.requestMIDIAccess({ sysex: false });
        return Array.from(access.outputs.values());
      },
      get mode() { return mode; },
      get count() { return count; }
    };
  }

  return { create, parser };
})();

if (typeof module !== 'undefined') module.exports = MIDI;
