// The three interactive demos. All numbers come from flows.js and are computed in the browser.
'use strict';
(() => {
const $ = id => document.getElementById(id), stage = $('stage'), plot = $('plot'), clock = $('clock');
const YELLOW = '#ffdf6b', ORANGE = '#f0743a', PURPLE = '#b48cf2', BLUE = '#4f8ff7', GREEN = '#3fae6a', INK = '#f3f6f6', SOFT = '#a9b5b8', GRID = '#20363a';
const SERIF = 'KaTeX_Main, "Latin Modern Roman", Georgia, serif', SANS = 'system-ui, -apple-system, "Segoe UI", sans-serif';
const lerp = (a, b, u) => a + (b - a) * u;
const at = (run, x) => {                            // state at a fractional index
  const i = Math.min(run.length - 2, Math.floor(x)), u = Math.min(1, x - i), a = run[i], b = run[i + 1];
  return { m: a.m.map((v, k) => lerp(v, b.m[k], u)), C: a.C.map((v, k) => lerp(v, b.C[k], u)) };
};
const mean = a => a.reduce((x, y) => x + y, 0) / a.length;
const median = a => { const s = a.slice().sort((x, y) => x - y), n = s.length; return (s[(n - 1) >> 1] + s[n >> 1]) / 2; };
const superscript = n => String(n).replace(/./g, c => '⁻⁰¹²³⁴⁵⁶⁷⁸⁹'['-0123456789'.indexOf(c)]);
const comma = x => Number(x.toPrecision(3)).toLocaleString('en-US');
const number = x => {
  if (!Number.isFinite(x)) return '–';
  if (x < 0) return '−' + number(-x);
  if (x !== 0 && (Math.abs(x) >= 1e4 || Math.abs(x) < 1e-3)) {
    const [a, e] = x.toExponential(1).split('e');
    return `${a} × 10${superscript(+e)}`;
  }
  return x >= 100 ? x.toFixed(0) : String(+(+x.toPrecision(10)).toPrecision(2));   // a tie must not flip with rounding errors
};

// ---------- drawing ----------
function surface(canvas) {
  const w = canvas.clientWidth, h = canvas.clientHeight, d = window.devicePixelRatio || 1;
  if (canvas.width !== Math.round(w * d) || canvas.height !== Math.round(h * d)) { canvas.width = Math.round(w * d); canvas.height = Math.round(h * d); }
  const g = canvas.getContext('2d');
  g.setTransform(d, 0, 0, d, 0, 0); g.clearRect(0, 0, w, h); g.lineJoin = 'round';
  return { g, w, h };
}
const line = (g, points, color, width = 2, dash = []) => {
  g.beginPath(); points.forEach(([x, y], i) => i ? g.lineTo(x, y) : g.moveTo(x, y));
  g.strokeStyle = color; g.lineWidth = width; g.setLineDash(dash); g.stroke(); g.setLineDash([]);
};
const text = (g, s, x, y, { color = SOFT, font = `13px ${SANS}`, align = 'left' } = {}) => {
  g.fillStyle = color; g.font = font; g.textAlign = align; g.fillText(s, x, y);
};
const note = (g, s, x, y) => {                        // centred label with a dark outline
  g.font = `15px ${SANS}`; g.lineWidth = 4; g.strokeStyle = '#000c'; g.textAlign = 'center'; g.strokeText(s, x, y); text(g, s, x, y, { color: INK, font: g.font, align: 'center' });
};

// Level sets of a planar target, as rays from its mode. V is convex, so each ray meets each level once.
const LEVELS = Array.from({ length: 40 }, (_, i) => 7 * ((40 - i) / 40) ** 2);
function levelSets(T) {
  let mode = [0, 0], V0 = potential(T, mode);
  for (let i = 0; i < 100; i++) {                   // damped Newton
    const D = derivatives(T, mode), v = mv(inv(D.H), D.g);
    let step = 1, next, V;
    do { next = [mode[0] - step * v[0], mode[1] - step * v[1]]; V = potential(T, next); step /= 2; } while (V > V0 && step > 1e-9);
    if (V0 - V < 1e-13) break;
    mode = next; V0 = V;
  }
  return LEVELS.map(level => Array.from({ length: 241 }, (_, i) => {
    const a = i * Math.PI / 120, ray = r => [mode[0] + r * Math.cos(a), mode[1] + r * Math.sin(a)];
    let lo = 0, hi = 8;
    for (let k = 0; k < 30; k++) { const r = (lo + hi) / 2; if (potential(T, ray(r)) - V0 < level) lo = r; else hi = r; }
    return ray(lo);
  }));
}
const RINGS = levelSets(TARGET);
const shade = p => {                                // black, teal, white with increasing density p
  const u = Math.min(1, p / 0.75), v = Math.max(0, (p - 0.75) / 0.25);
  return `rgb(${[[79, 255], [161, 255], [173, 255]].map(([a, b]) => Math.round(lerp(a * u, b, v * 0.8))).join()})`;
};
const BOX = [-2.7, 4.1, -2.5, 2.7];                   // the part of the plane in view, before stretching

function camera(A, x, y, w, h) {
  const P = [[0, 2], [0, 3], [1, 2], [1, 3]].map(([i, j]) => mv(A, [BOX[i], BOX[j]])), X = P.map(p => p[0]), Y = P.map(p => p[1]);
  const [l, r, b, t] = [Math.min(...X), Math.max(...X), Math.min(...Y), Math.max(...Y)], k = Math.min(w / (r - l), h / (t - b));
  const cx = (l + r) / 2, cy = (b + t) / 2;
  return { to: ([p, q]) => [x + w / 2 + k * (p - cx), y + h / 2 - k * (q - cy)], from: ([p, q]) => [cx + (p - x - w / 2) / k, cy - (q - y - h / 2) / k] };
}
const ellipse = (a, r, to) => {
  const R = spectral(a.C, Math.sqrt);
  return Array.from({ length: 73 }, (_, i) => { const v = mv(R, [r * Math.cos(i * Math.PI / 36), r * Math.sin(i * Math.PI / 36)]); return to([a.m[0] + v[0], a.m[1] + v[1]]); });
};
function drawMap(g, y, w, h, { A, title, color, run, index, best, dash, label }) {
  const cam = camera(A, 0, y, w, h), to = p => cam.to(mv(A, p));
  g.save(); g.beginPath(); g.rect(0, y, w, h); g.clip();
  RINGS.forEach((ring, i) => {
    g.beginPath(); ring.forEach((p, k) => { const [a, b] = to(p); k ? g.lineTo(a, b) : g.moveTo(a, b); });
    g.fillStyle = shade(Math.exp(-LEVELS[i])); g.fill();
  });
  const n = Math.ceil(Math.max(...[[0, y], [w, y], [0, y + h], [w, y + h]].flatMap(p => mv(inv(A), cam.from(p)).map(Math.abs))));   // the grid covers the view
  for (let i = -n; i <= n; i++) { line(g, [to([i, -n]), to([i, n])], '#4fa1ad38', 1); line(g, [to([-n, i]), to([n, i])], '#4fa1ad38', 1); }
  RINGS.forEach((ring, i) => { if (i % 8 === 0) line(g, ring.map(to), '#dfeaec66', 1); });
  line(g, ellipse(best, 1, cam.to), '#ffffff', 1.5, [3, 4]);
  const now = at(run, index), trail = run.slice(0, Math.floor(index) + 1).map(a => cam.to(a.m));
  line(g, [...trail, cam.to(now.m)], '#000000aa', 4); line(g, [...trail, cam.to(now.m)], color, 1.75);
  line(g, ellipse(now, 2, cam.to), color + '88', 1.5);
  line(g, ellipse(now, 1, cam.to), '#000000aa', 5); line(g, ellipse(now, 1, cam.to), color, 3, dash);
  const [sx, sy] = trail[0], [mx, my] = cam.to(now.m);
  g.beginPath(); g.arc(sx, sy, 7, 0, 7); g.fillStyle = '#000'; g.fill(); g.strokeStyle = INK; g.lineWidth = 2; g.stroke();
  g.beginPath(); g.arc(mx, my, 4, 0, 7); g.fillStyle = INK; g.fill();
  if (label === 'best') { const low = ellipse(best, 1, cam.to).reduce((p, q) => q[1] > p[1] ? q : p); note(g, 'best Gaussian', low[0], low[1] + 22); }
  else note(g, 'start (drag me)', Math.max(60, sx), sy < 60 ? sy + 27 : sy - 16);
  g.font = `19px ${SERIF}`; const tw = g.measureText(title).width;
  g.fillStyle = '#000000b0'; g.fillRect(0, y, tw + 34, 34);
  line(g, [[8, y + 17], [24, y + 17]], color, 3, dash); text(g, title, 30, y + 23, { color: INK, font: `19px ${SERIF}` });
  g.restore();
}

// One log-scale plot. xs and ys are arrays; refs are horizontal reference lines.
let plotArea = null;
function drawPlot({ xmax, lo, hi, xlabel, ylabel, series, refs = [], cursor }) {
  const { g, w, h } = surface(plot), l = 48, r = 8, t = 30, b = 42;
  const X = x => l + (w - l - r) * x / xmax, Y = y => t + (h - t - b) * (hi - Math.log10(y)) / (hi - lo);
  plotArea = { l, r, w };
  const step = hi - lo > 6 ? 2 : 1;
  for (let e = lo; e <= hi; e += step) { line(g, [[l, Y(10 ** e)], [w - r, Y(10 ** e)]], GRID, 1); text(g, e === 0 ? '1' : '10' + superscript(e), l - 8, Y(10 ** e) + 4, { align: 'right' }); }
  for (let i = 0; i <= 4; i++) text(g, String(xmax * i / 4), X(xmax * i / 4), h - b + 18, { align: i === 4 ? 'right' : 'center' });
  text(g, xlabel, X(xmax / 2), h - 6, { align: 'center' }); text(g, ylabel, 0, 14);
  g.save(); g.beginPath(); g.rect(l, t - 4, w - l - r + 2, h - t - b + 4); g.clip();
  for (const { y } of refs) line(g, [[l, Y(y)], [w - r, Y(y)]], SOFT, 1.25, [6, 4]);
  line(g, [[X(cursor), t], [X(cursor), h - b]], '#6d7b7f', 1);
  for (const { xs, ys, color, width, dash, dot } of series) {
    line(g, xs.map((x, i) => [X(x), Y(Math.max(ys[i], 1e-30))]), color, width, dash);
    if (dot !== undefined) { g.beginPath(); g.arc(X(cursor), Y(Math.max(dot, 1e-30)), 5, 0, 7); g.fillStyle = color; g.fill(); g.strokeStyle = '#000'; g.lineWidth = 2; g.stroke(); }
  }
  for (const { y, label, above = true } of refs) {   // on top of the curves, with a black edge
    const o = [w - r - 4, Y(y) + (above ? -7 : 17)];
    g.font = `13px ${SANS}`; g.textAlign = 'right'; g.strokeStyle = '#000'; g.lineWidth = 5; g.strokeText(label, ...o); text(g, label, ...o, { align: 'right', color: INK });
  }
  g.restore();
}

// ---------- shared state ----------
const BEST = bestFit(TARGET), FLOOR = energy(TARGET, BEST.m, BEST.C), IDENTITY = [1, 0, 1];
let held = null, start = { m: START.m.slice(), C: START.C.slice() }, seed = 1, time = 0, playing = false, current = 0;
const value = id => +$(id).value;
const set = (id, s) => { $(id).textContent = s; };
const crossing = (xs, ys, level) => {
  const i = ys.findIndex(y => y <= level);
  return i < 1 ? NaN : lerp(xs[i - 1], xs[i], Math.log(ys[i - 1] / level) / Math.log(ys[i - 1] / ys[i]));
};

// Time at which the gap reaches a level: continue the run past the last grid point if needed
function reach(flow, ts, states, gap, level) {
  const xs = ts.slice(), ys = states.map(gap);
  for (let s = states.at(-1); ys.at(-1) > level && xs.at(-1) < 1e4;) {
    const t = xs.at(-1); s = run(flow, s.m, s.C, [0, 0.05 * t])[1]; xs.push(1.05 * t); ys.push(gap(s));
  }
  return ys[0] <= level ? 0 : crossing(xs, ys, level);
}

// Two maps, one above the other, that share the starting point
const twoMaps = {
  grab(p) {
    const H = (stage.clientHeight - 10) / 2, cam = camera(this.A, 0, p[1] > stage.clientHeight / 2 ? H + 10 : 0, stage.clientWidth, H);
    return { at: cam.to(mv(this.A, start.m)), move: q => this.place(mv(inv(this.A), cam.from(q))) };
  },
  place([x, y]) { start.m = [Math.min(BOX[1], Math.max(BOX[0], x)), Math.min(BOX[3], Math.max(BOX[2], y))]; restart(); },
  nudge([x, y]) { this.place([start.m[0] + x, start.m[1] + y]); },
};

// ---------- 1. stretch ----------
const stretchDemo = {
  ...twoMaps, end: 12, seconds: 9,
  compute() {
    const A = this.A = stretchMatrix(value('stretch'), value('angle') * Math.PI / 180), T = stretchTarget(TARGET, A), a = stretchGaussian(start, A);
    this.best = stretchGaussian(BEST, A);
    const F = energy(T, this.best.m, this.best.C), fine = this.fine = Array.from({ length: 121 }, (_, i) => i / 10);
    const flow = (f, target, a0, F0) => {
      const states = run(f(target), a0.m, a0.C, fine), gap = s => Math.max(energy(target, s.m, s.C) - F0, 1e-16), g = states.map(gap);
      return { run: states, gap: g.map(x => x / g[0]), hit: reach(f(target), fine, states, gap, 0.01 * g[0]) };
    };
    this.fr = flow(fisherRao, T, a, F); this.bw = flow(transport, T, a, F); this.plain = flow(transport, TARGET, start, FLOOR);
    set('stretchOut', value('stretch').toFixed(1) + '×'); set('angleOut', value('angle') + '°');
    set('frTime', number(this.fr.hit)); set('bwTime', number(this.bw.hit));
    const k = conditionNumbers(T); set('kUsual', comma(k.usual)); set('kAffine', comma(k.affine));
  },
  draw() {
    const { g, w, h } = surface(stage), H = (h - 10) / 2, index = time * 10, i = Math.min(119, Math.floor(index)), now = ys => ys[i] * (ys[i + 1] / ys[i]) ** Math.min(1, index - i);
    drawMap(g, 0, w, H, { A: this.A, title: 'Fisher–Rao (natural gradient)', color: YELLOW, run: this.fr.run, index, best: this.best });
    drawMap(g, H + 10, w, H, { A: this.A, title: 'Optimal transport flow', color: ORANGE, run: this.bw.run, index, best: this.best, dash: [9, 5], label: 'best' });
    drawPlot({ xmax: 12, lo: -6, hi: 0, xlabel: 'Time t', ylabel: 'Gap (KL minus its minimum), relative to start', cursor: time, refs: [{ y: 0.01, label: '1%', above: false }], series: [
      { xs: this.fine, ys: this.plain.gap, color: ORANGE + '77', width: 1.25 },
      { xs: this.fine, ys: this.bw.gap, color: ORANGE, width: 2.5, dash: [9, 5], dot: now(this.bw.gap) },
      { xs: this.fine, ys: this.fr.gap, color: YELLOW, width: 2.5, dot: now(this.fr.gap) }] });
    const percent = x => x >= 0.0995 ? (100 * x).toFixed(0) + '%' : x >= 1e-5 ? +(100 * x).toPrecision(1) + '%' : '< 0.001%';
    set('frNow', percent(now(this.fr.gap))); set('bwNow', percent(now(this.bw.gap)));
  },
};

// ---------- 2. global and local phase, for the curvature bump of Section 7.2 ----------
const BUMPS = Array.from({ length: 34 }, (_, k) => bump(1.2 + k / 10)), QUARTERS = Array.from({ length: 401 }, (_, i) => i / 4), HEIGHT = Math.log10(BUMPS[33].beta);
const phaseDemo = {
  seconds: 10, u: -1,                                // start at u times 3 b sqrt(kappa); the paper takes u = -1
  compute() {
    const B = this.B = BUMPS[value('sharp')], tenfold = Math.log(10) / (2 * B.gamma); this.far = 3 * B.b * Math.sqrt(B.kappa);
    this.states = B.flow(this.u * this.far, QUARTERS); this.gap = this.states.map(q => Math.max(q.gap, 1e-16));
    let i = this.gap.findIndex(x => x < 1e-7); if (i < 0) i = 400;
    while (i > 0 && Math.abs(this.states[i - 1].rate / (2 * B.gamma) - 1) < 0.1) i--;
    this.split = QUARTERS[i]; this.end = Math.min(100, 4 * Math.ceil((this.split + 3 * tenfold) / 4)); time = Math.min(time, this.end);
    set('kSharp', comma(B.kappa)); set('gRate', '≥ ' + number(2 / B.kappa)); set('gTime', '≤ ' + comma(B.kappa / 2 * Math.log(10)));
    set('lRate', number(2 * B.gamma)); set('lTime', number(tenfold));
  },
  layout() { const w = stage.clientWidth, h = stage.clientHeight, W = (w - 14) / 2, H = Math.min(0.75 * W, 0.5 * h); return { w, h, W, H, base: H - 28, top: H + 16 }; },
  now(f) { const i = Math.min(399, Math.floor(4 * time)), u = 4 * time - i, [a, b] = [f(this.states[i]), f(this.states[i + 1])]; return a > 0 && b > 0 ? a * (b / a) ** u : lerp(a, b, u); },
  draw() {
    const { g } = surface(stage), { w, h, W, H, base, top } = this.layout(), B = this.B, small = w < 500, local = time >= this.split, m = this.now(q => q.m), sd = Math.sqrt(this.now(q => q.c)), rate = this.now(q => q.rate);
    const peak = base - 0.62 * (base - 34), bell = (X, c, r, from = -4) => Array.from({ length: 81 }, (_, i) => { const z = from + i / 10; return [X(c) + r * z, base - (base - peak) * Math.exp(-z * z / 2)]; });
    const frame = (x0, title, color, on, X, ticks, paint) => {
      g.save(); g.beginPath(); g.rect(x0, 0, W, H); g.clip(); paint();
      line(g, [[x0, base], [x0 + W, base]], SOFT, 1);
      for (const x of ticks) { line(g, [[X(x), base], [X(x), base + 5]], SOFT, 1); text(g, x.toLocaleString('en-US').replace('-', '−'), X(x), base + 20, { align: 'center' }); }
      line(g, [[x0 + 8, 17], [x0 + 24, 17]], color, 3); text(g, title, x0 + 30, 23, { color: INK, font: `19px ${SERIF}` });
      g.restore(); g.strokeStyle = on ? color : GRID; g.lineWidth = on ? 3 : 1; g.strokeRect(x0 + 1.5, 1.5, W - 3, H - 3);
    };
    const xs = Array.from({ length: 241 }, (_, i) => -5 + i / 20), floor = Math.min(...xs.map(B.V)), R = 1.35 * this.far, far = x => W / 2 * (1 + x / R), x0 = W + 14, near = x => x0 + W * (x + 5) / 12;
    const area = (X, color) => { const p = xs.map(x => [X(x), base - (base - peak) * Math.exp(floor - B.V(x))]); g.beginPath(); g.moveTo(X(-5), base); p.forEach(q => g.lineTo(...q)); g.lineTo(X(7), base); g.fillStyle = color; g.fill(); return p; };
    const step = 10 ** Math.floor(Math.log10(R / 1.2)), tick = [5, 2, 1].map(k => k * step).find(k => k < R / 1.2);
    // far view: the current Gaussian is drawn wider than it is, and the target is a thin spike
    const hole = [Math.min(far(-5), W / 2 - 5), Math.max(far(7), W / 2 + 5)];
    frame(0, small ? 'Far view' : 'Global phase: far view', BLUE, !local, far, [-tick, 0, tick], () => {
      line(g, area(far, '#4fa1ad'), '#7cc3cd', 1.5);
      const r = Math.max(1, sd * Math.max(9, W / 2 / R)); line(g, bell(far, m, r), YELLOW, 2.5);
      const s = far(this.u * this.far); g.beginPath(); g.arc(s, base, 7, 0, 7); g.fillStyle = '#000'; g.fill(); g.strokeStyle = INK; g.lineWidth = 2; g.stroke();
      note(g, small ? 'drag me' : 'start (drag me)', Math.min(W - 58, Math.max(58, s)), peak - 12);
    });
    g.strokeStyle = GREEN; g.lineWidth = 1.5; g.strokeRect(hole[0], peak - 6, hole[1] - hole[0], base - peak + 6);
    line(g, [[hole[1], peak - 6], [x0, 0]], GREEN + '99', 1); line(g, [[hole[1], base], [x0, H]], GREEN + '99', 1);
    // close view: target, best Gaussian, current Gaussian, and the curvature V'' on a log scale
    frame(x0, small ? 'Close view' : 'Local phase: close view', GREEN, local, near, [-4, 0, 4], () => {
      line(g, area(near, '#4fa1ad66'), '#7cc3cd', 1.5);
      const width = 8 / B.b, y = v => base - (base - 58) * Math.max(0, Math.log10(v / B.alpha)) / (HEIGHT + 1.3);
      const c = [-5, ...Array.from({ length: 161 }, (_, i) => B.b + width * (i / 80 - 1)), 7].sort((p, q) => p - q);
      line(g, c.map(x => [near(x), y(B.curvature(x))]), PURPLE, 2);
      line(g, bell(near, 0, W / 12), '#fff', 1.75, [3, 4]);
      if (m + 4 * sd > -5 && m - 4 * sd < 7) line(g, bell(near, m, sd * W / 12), YELLOW, 2.5); else note(g, 'not here yet', Math.max(x0 + 50, near(-2.9)), 50);
      if (!small) note(g, 'curvature V″', Math.min(x0 + W - 52, near(B.b)), y(B.beta) - 8);
    });
    this.timeline(g, top, w, h);
    this.chart(B);
    set('nowRate', number(rate)); set('nowTime', comma(Math.log(10) / rate));
    $('gRow').classList.toggle('on', !local); $('lRow').classList.toggle('on', local);
  },
  timeline(g, top, w, h) {                           // gap against time, with the two phases shaded
    const B = this.B, rate = 2 * B.gamma, l = 48, r = w - 8, t = top + 44, b = h - 40, X = x => l + (r - l) * x / this.end, Y = y => t + (b - t) * (7 - Math.log10(y)) / 13, split = X(this.split);
    this.area = { l, r };
    g.fillStyle = BLUE + '2e'; g.fillRect(l, t, split - l, b - t); g.fillStyle = GREEN + '2e'; g.fillRect(split, t, r - split, b - t);
    g.fillStyle = BLUE + '99'; g.fillRect(l, t - 22, split - l, 22); g.fillStyle = GREEN + '99'; g.fillRect(split, t - 22, r - split, 22);
    for (let e = -6; e <= 6; e += 3) { line(g, [[l, Y(10 ** e)], [r, Y(10 ** e)]], GRID, 1); text(g, e ? '10' + superscript(e) : '1', l - 8, Y(10 ** e) + 4, { align: 'right' }); }
    for (let i = 0; i <= 4; i++) text(g, String(this.end * i / 4), X(this.end * i / 4), b + 18, { align: i === 4 ? 'right' : 'center' });
    text(g, 'Gap (KL minus its minimum), log scale', 0, top + 12); text(g, 'Time t', (l + r) / 2, h - 5, { align: 'center' });
    const font = `600 15px ${SANS}`, fits = (label, room) => { g.font = font; return g.measureText(label).width < room - 8; };
    if (fits('Global phase', split - l)) text(g, 'Global phase', (l + split) / 2, t - 6, { color: INK, font, align: 'center' });
    if (fits('Local phase', r - split)) text(g, 'Local phase', (split + r) / 2, t - 6, { color: INK, font, align: 'center' });
    g.save(); g.beginPath(); g.rect(l, t, r - l, b - t); g.clip();
    const local = this.gap[Math.round(4 * this.split)], bound = x => this.gap[0] * Math.exp(-2 * x / B.kappa), slope = x => local * Math.exp(rate * (this.split - x));
    line(g, [0, this.end].map(x => [X(x), Y(bound(x))]), '#9cc0ff', 2, [3, 4]); line(g, [0, this.end].map(x => [X(x), Y(slope(x))]), '#7ddc9c', 2, [3, 4]);
    text(g, 'guaranteed', r - 6, Y(bound(this.end)) + 17, { align: 'right', color: '#9cc0ff' });
    if (Math.log10(this.gap[0] / slope(0)) > 1.4) text(g, 'local rate', l + 8, Y(slope(0)) - 6, { color: '#7ddc9c' });
    line(g, this.gap.map((y, i) => [X(QUARTERS[i]), Y(y)]), YELLOW, 3);
    line(g, [[X(time), t], [X(time), b]], '#6d7b7f', 1);
    g.beginPath(); g.arc(X(time), Y(Math.max(1e-16, this.now(q => q.gap))), 6, 0, 7); g.fillStyle = YELLOW; g.fill(); g.strokeStyle = '#000'; g.lineWidth = 2; g.stroke();
    g.restore();
  },
  x: (k, w) => 76 + (w - 92) * Math.log10(k) / 6.3,
  chart(B) {                                         // time for a tenfold smaller gap against kappa_aff, both on log scales
    const { g, w, h } = surface(plot), t = 34, b = h - 44, X = k => this.x(k, w), Y = v => b - (b - t) * (Math.log10(v) + 0.7) / 7.2, all = f => BUMPS.map(q => [X(q.kappa), Y(f(q))]), global = q => q.kappa / 2 * Math.log(10), local = q => Math.log(10) / (2 * q.gamma);
    for (let e = 0; e <= 6; e += 2) { line(g, [[X(1), Y(10 ** e)], [w - 16, Y(10 ** e)]], GRID, 1); text(g, e ? '10' + superscript(e) : '1', X(1) - 8, Y(10 ** e) + 4, { align: 'right' }); text(g, e ? '10' + superscript(e) : '1', X(10 ** e), b + 18, { align: 'center' }); }
    text(g, 'Time to cut the gap tenfold (log scale)', 0, 14); text(g, 'Condition number', X(10 ** 3), h - 6, { align: 'center' });
    line(g, all(global), BLUE, 3, [3, 4]); line(g, all(local), GREEN, 3);
    line(g, [[X(B.kappa), t], [X(B.kappa), b]], '#6d7b7f', 1);
    const put = (v, color, label, dy) => {
      const x = X(B.kappa), font = `600 16px ${SANS}`; g.font = font; const tw = g.measureText(label).width, left = Math.min(Math.max(x - tw / 2, X(1) + 4), w - 16 - tw);
      g.fillStyle = '#000c'; g.fillRect(left - 4, Y(v) + dy - 15, tw + 8, 20); text(g, label, left, Y(v) + dy, { color: INK, font });
      g.beginPath(); g.arc(x, Y(v), 6, 0, 7); g.fillStyle = color; g.fill(); g.strokeStyle = '#000'; g.lineWidth = 2; g.stroke();
    };
    put(global(B), BLUE, 'global: at most ' + comma(global(B)), -16); put(local(B), GREEN, 'local: ' + number(local(B)), 27);
  },
  pick(x) {                                          // dragging in the chart sets the sharpness
    const d = BUMPS.map(q => Math.abs(this.x(q.kappa, plot.clientWidth) - x));
    $('sharp').value = d.indexOf(Math.min(...d)); stale = true; show();
  },
  grab([x, y]) {
    const { W, H, base, top } = this.layout(), scale = W / 2.7;      // pixels per unit of u
    if (x < W && y < H) return { at: [W / 2 + scale * this.u, base], move: ([q]) => this.place((q - W / 2) / scale) };
    if (y > top) return { move: ([q]) => { playing = false; time = this.end * Math.min(1, Math.max(0, (q - this.area.l) / (this.area.r - this.area.l))); show(); } };
  },
  place(u) { this.u = Math.min(1.25, Math.max(-1.25, u)); restart(); },
  nudge([x]) { this.place(this.u + x / 2); },
};

// ---------- 3. sampled expectations ----------
const STEPS = 400;
const sampleDemo = {
  ...twoMaps, end: STEPS, seconds: 14, A: IDENTITY, best: BEST,
  compute() {
    const batch = 2 ** value('batch'), dt = 2 ** value('step'), bregman = $('bregman').checked;
    const gap = a => Math.max(energy(TARGET, a.m, a.C) - FLOOR, 1e-16);
    for (const stl of [false, true]) {
      const runs = Array.from({ length: held ? 1 : 20 }, (_, k) => sampledRun(TARGET, start, { batch, dt, steps: STEPS, stl, bregman, seed: 1000 * seed + k }));
      const gaps = runs.map(q => q.filter((_, n) => n % 4 === 0).map(gap));
      this[stl ? 'stl' : 'plain'] = { run: runs[0], one: runs[0].map(gap), mid: gaps[0].map((_, i) => median(gaps.map(q => q[i]))), rest: median(gaps.map(q => mean(q.slice(50)))) };
    }
    set('batchOut', batch); set('stepOut', '1/' + 1 / dt); set('plainRest', number(this.plain.rest)); set('stlRest', number(this.stl.rest));
  },
  draw() {
    const { g, w, h } = surface(stage), H = (h - 10) / 2, xs = Array.from({ length: STEPS + 1 }, (_, i) => i), n = Math.round(time), coarse = xs.filter(i => i % 4 === 0);
    drawMap(g, 0, w, H, { A: IDENTITY, title: 'Plain sampling', color: PURPLE, run: this.plain.run, index: time, best: BEST, dash: [9, 5] });
    drawMap(g, H + 10, w, H, { A: IDENTITY, title: 'Sticking the landing (STL)', color: YELLOW, run: this.stl.run, index: time, best: BEST, label: 'best' });
    drawPlot({ xmax: STEPS, lo: -6, hi: 2, xlabel: 'Iteration n', ylabel: 'Gap (KL minus its minimum)', cursor: time, series: [
      { xs, ys: this.plain.one, color: PURPLE + '66', width: 1 }, { xs, ys: this.stl.one, color: YELLOW + '66', width: 1 },
      { xs: coarse, ys: this.plain.mid, color: PURPLE, width: 2.5, dash: [9, 5], dot: this.plain.one[n] }, { xs: coarse, ys: this.stl.mid, color: YELLOW, width: 2.5, dot: this.stl.one[n] }] });
    set('plainNow', number(this.plain.one[n])); set('stlNow', number(this.stl.one[n]));
  },
};

// ---------- controls ----------
const demos = [stretchDemo, phaseDemo, sampleDemo], demo = () => demos[current];
let frame = 0, last = 0, stale = true;
const show = () => { frame ||= requestAnimationFrame(tick); };
function tick(now) {
  frame = 0;
  if (stale) {
    demo().compute(); stale = false; last = now;
    document.querySelectorAll('#demo .controls output').forEach(o => $(o.parentNode.htmlFor).setAttribute('aria-valuetext', o.textContent));
  }
  if (playing) {
    time = Math.min(demo().end, time + Math.min(0.1, Math.max(0, now - last) / 1000) * demo().end / demo().seconds);
    if (time >= demo().end) playing = false;
  }
  last = now; demo().draw();
  clock.value = 1000 * time / demo().end; set('now', (current === 2 ? 'n = ' + Math.round(time) : 't = ' + time.toFixed(1)));
  clock.setAttribute('aria-valuetext', $('now').textContent); $('play').textContent = playing ? 'Pause' : time >= demo().end ? 'Replay' : 'Play';
  if (playing) show();
}
const play = on => { if (on && time >= demo().end) time = 0; playing = on; last = performance.now(); show(); };
const choose = i => {
  current = i; time = 0; stale = true; $('demo').dataset.tab = i;
  document.querySelectorAll('[data-demo]').forEach(e => { e.hidden = +e.dataset.demo !== i; });
  play(!matchMedia('(prefers-reduced-motion: reduce)').matches);
};
document.querySelectorAll('[name=demo]').forEach((e, i) => { e.onchange = () => choose(i); });
document.querySelectorAll('#demo .controls input').forEach(e => { e.oninput = () => { stale = true; show(); }; });
$('play').onclick = () => play(!playing);
clock.oninput = () => { playing = false; time = clock.value / 1000 * demo().end; show(); };
$('resample').onclick = () => { seed++; stale = true; time = 0; play(true); };
$('full').onclick = () => document.fullscreenElement ? document.exitFullscreen() : $('demo').requestFullscreen();
if (!document.fullscreenEnabled) $('full').style.display = 'none';
document.onfullscreenchange = () => { const s = document.fullscreenElement ? 'Leave full screen' : 'Full screen'; $('full').title = s; $('full').setAttribute('aria-label', s); };

const restart = () => { time = 0; playing = false; stale = true; show(); };
stage.onpointerdown = e => {
  const p = [e.offsetX, e.offsetY], h = demo().grab(p);
  if (!h || e.button || e.ctrlKey || (e.pointerType === 'touch' && !(h.at && Math.hypot(h.at[0] - p[0], h.at[1] - p[1]) < 36))) return;   // a finger scrolls the page unless it lands on the start
  held = h; stage.setPointerCapture(e.pointerId); held.move(p);
};
stage.addEventListener('touchstart', e => { if (held) e.preventDefault(); }, { passive: false });
stage.onpointermove = e => held?.move([e.offsetX, e.offsetY]);
stage.onpointerup = stage.onpointercancel = () => { const start = held?.at; held = null; if (start) { stale = true; play(true); } };
stage.onkeydown = e => {
  const d = { ArrowLeft: [-0.1, 0], ArrowRight: [0.1, 0], ArrowUp: [0, 0.1], ArrowDown: [0, -0.1] }[e.key];
  if (d) { e.preventDefault(); demo().nudge(d); }
};
const scrub = e => {
  if (demo().pick) { if (e.buttons) demo().pick(e.offsetX); return; }
  playing = false; time = demo().end * Math.min(1, Math.max(0, (e.offsetX - plotArea.l) / (plotArea.w - plotArea.l - plotArea.r))); show();
};
let downX = 0;                                        // a finger that scrolls past the plot must not change anything
plot.onpointerdown = e => { if (e.button) return; plot.setPointerCapture(e.pointerId); downX = e.offsetX; if (e.pointerType === 'mouse') scrub(e); };
plot.onpointermove = e => { if (e.pointerType === 'mouse' ? e.buttons || !playing : e.buttons && Math.abs(e.offsetX - downX) > 8) scrub(e); };
new ResizeObserver(show).observe(stage);
document.fonts?.ready.then(show);

// Play once when the section first comes into view.
document.querySelectorAll('#demo input').forEach(e => { e.autocomplete = 'off'; });
choose([...document.querySelectorAll('[name=demo]')].findIndex(e => e.checked)); playing = false;   // the browser may have restored another tab
new IntersectionObserver((entries, o) => { if (entries.some(e => e.isIntersecting)) { o.disconnect(); if (!matchMedia('(prefers-reduced-motion: reduce)').matches && time === 0) play(true); } }, { threshold: 0.35 }).observe(stage);
})();
