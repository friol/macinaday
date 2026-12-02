// Sound output: the Mac makes 370 samples per frame (22254.5 Hz). They go into one
// continuous ring buffer that an AudioWorklet (or, as a fallback, a ScriptProcessor) plays
// at the device rate with linear interpolation and a gentle low-pass filter, like the
// Mac's own analog output stage. One stream instead of one AudioBuffer per frame: separate
// small buffers are resampled one by one and click at every seam, which sounds distorted.
'use strict';

const SOUND = (() => {
  const RATE = 370 * 60.15;

  // The player runs in the audio thread; the same source is used by both back ends.
  const PLAYER_SRC = `
    class MacPlayer {
      constructor(outRate) {
        this.size = 32768; this.buf = new Float32Array(this.size);
        this.r = 0; this.w = 0; this.frac = 0;
        this.step = ${RATE} / outRate;
        this.playing = false; this.last = 0; this.lp = 0;
        this.alpha = 1 - Math.exp(-2 * Math.PI * 7000 / outRate);   // ~7 kHz low-pass
        this.avg = ${Math.round(RATE * 0.08)}; this.avgK = 2 / outRate;
      }
      fill() { return (this.w - this.r + this.size) % this.size; }
      push(s) {
        for (let i = 0; i < s.length; i++) { this.buf[this.w] = s[i]; this.w = (this.w + 1) % this.size; }
        // Too far behind (the tab was busy): keep only the newest 0.15 s.
        if (this.fill() > ${Math.round(RATE * 0.3)}) this.r = (this.w - ${Math.round(RATE * 0.15)} + this.size) % this.size;
      }
      render(out) {
        for (let i = 0; i < out.length; i++) {
          // Start after a small cushion, so that frame jitter does not starve the output.
          if (!this.playing && this.fill() > ${Math.round(RATE * 0.06)}) this.playing = true;
          let v;
          if (this.playing && this.fill() >= 2) {
            const a = this.buf[this.r], b = this.buf[(this.r + 1) % this.size];
            v = a + (b - a) * this.frac;
            // Read a hair faster or slower to keep about 0.08 s queued (at most 0.5% off pitch),
            // so drift between the page clock and the audio clock never empties the buffer.
            // Use the fill level averaged over about half a second: the raw level steps up at
            // every frame pushed, and following it would wobble the pitch 60 times a second.
            this.avg += (this.fill() - this.avg) * this.avgK;
            const err = (this.avg - ${Math.round(RATE * 0.08)}) / ${Math.round(RATE * 0.08)};
            this.frac += this.step * (1 + Math.max(-0.005, Math.min(0.005, err * 0.01)));
            while (this.frac >= 1) { this.frac -= 1; this.r = (this.r + 1) % this.size; }
            this.last = v;
          } else {
            this.playing = false;
            this.last *= 0.995;            // underrun: fade out instead of a hard click
            v = this.last;
          }
          this.lp += (v - this.lp) * this.alpha;
          out[i] = this.lp * 0.5;
        }
      }
    }`;

  const WORKLET_SRC = PLAYER_SRC + `
    class MacSoundProcessor extends AudioWorkletProcessor {
      constructor() {
        super();
        this.p = new MacPlayer(sampleRate);
        this.port.onmessage = e => this.p.push(e.data);
      }
      process(inputs, outputs) {
        const o = outputs[0];
        this.p.render(o[0]);
        for (let c = 1; c < o.length; c++) o[c].set(o[0]);
        return true;
      }
    }
    registerProcessor('mac-sound', MacSoundProcessor);`;

  let ac = null, send = null, starting = false, mode = 'off';
  let pending = [];
  const stats = { frames: 0, sent: 0, audible: 0, dropped: 0 };   // for the console and tests

  async function start() {
    if (ac || starting) return;
    starting = true;
    try { ac = new (window.AudioContext || window.webkitAudioContext)(); } catch (e) { starting = false; return; }
    try {
      // A data: URL also loads from file:// (a blob: URL does not there).
      await ac.audioWorklet.addModule('data:text/javascript;charset=utf-8,' + encodeURIComponent(WORKLET_SRC));
      const node = new AudioWorkletNode(ac, 'mac-sound', { outputChannelCount: [1] });
      node.connect(ac.destination);
      send = s => node.port.postMessage(s, [s.buffer]);
      mode = 'worklet';
    } catch (e) {
      // No AudioWorklet (old browser or no secure context): ScriptProcessor on the main thread.
      const Player = new Function(PLAYER_SRC + '; return MacPlayer;')();
      const p = new Player(ac.sampleRate);
      const node = ac.createScriptProcessor(1024, 0, 1);
      node.onaudioprocess = ev => p.render(ev.outputBuffer.getChannelData(0));
      node.connect(ac.destination);
      send = s => p.push(s);
      mode = 'script';
    }
    starting = false;
  }

  return {
    RATE,
    context: () => ac,
    state: () => ({ mode, context: ac ? ac.state : 'none', rate: ac ? ac.sampleRate : 0, ...stats }),
    unlock() { start(); if (ac && ac.state === 'suspended') ac.resume(); },
    push(samples) { pending.push(samples); },
    // Send the frames just emulated; dropped when not running at real speed or muted.
    flush(play) {
      const list = pending; pending = [];
      stats.frames += list.length;
      for (const f of list) { let lo = 1, hi = -1; for (let i = 0; i < f.length; i += 4) { if (f[i] < lo) lo = f[i]; if (f[i] > hi) hi = f[i]; } if (hi - lo > 0.02) stats.audible++; }
      if (!play || !send || !list.length) { stats.dropped += list.length; return; }
      stats.sent += list.length;
      if (ac.state === 'suspended') ac.resume();
      const out = new Float32Array(list.length * 370);
      list.forEach((s, i) => out.set(s, i * 370));
      send(out);
    }
  };
})();
