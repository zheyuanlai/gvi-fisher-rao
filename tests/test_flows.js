// Checks docs/flows.js against the paper's data. Run from the repository root: node tests/test_flows.js
'use strict';
const fs = require('fs'), path = require('path'), assert = require('assert');
const root = path.join(__dirname, '..'), f = require(path.join(root, 'docs/flows.js'));
const csv = name => {
  const [head, ...rows] = fs.readFileSync(path.join(root, 'figures', name), 'utf8').trim().split('\n').map(l => l.split(','));
  return Object.fromEntries(head.map((h, j) => [h, rows.map(r => +r[j])]));
};
const near = (a, b, rel, abs, what) => assert(Math.abs(a - b) <= rel * Math.abs(b) + abs, `${what}: ${a} vs ${b}`);
const report = (name, x) => console.log(name.padEnd(64), x);

// Normal distribution function: reference values from SciPy (ndtr)
for (const [x, p] of [[-30, 4.906713927147908e-198], [-5, 2.8665157187919333e-07], [-3.880570000581328, 5.210597257904434e-05], [-2.0001, 0.022744733391410532], [-2, 0.022750131948179195], [-1, 0.15865525393145707], [0, 0.5], [1.5, 0.9331927987311419], [6, 0.9999999990134123]])
  near(f.Phi(x), p, 1e-13, 0, `Phi(${x})`);

// Figure 1(a): Gaussian target, both flows integrated numerically
{
  const d = csv('affine_invariance_a.csv'); let worst = 0;
  for (const kappa of [1, 10, 100]) {
    const T = { Q: [1 / kappa, 0, 1], W: [], y: [] }, best = f.energy(T, [0, 0], [kappa, 0, 1]);
    for (const [flow, column] of [[f.fisherRao, 'fr'], [f.transport, 'bw_kappa' + kappa]]) {
      const gap = f.run(flow(T), [0, 0], [kappa / 2, 0, 1], d.t).map(a => f.energy(T, a.m, a.C) - best);
      gap.forEach((g, i) => { near(g / gap[0], d[column][i], 1e-5, 1e-9, `${column} t=${d.t[i]}`); worst = Math.max(worst, Math.abs(g / gap[0] - d[column][i])); });
    }
  }
  report('Figure 1(a), all columns: largest difference', worst.toExponential(1));
}

// Figure 2: the curvature bump, both starts, gap and decay exponent
{
  const d = csv('global_local_rates.csv'), B = f.bump(4); let worst = 0;
  near(2 / B.kappa, d.global_exponent[0], 1e-6, 0, 'global exponent'); near(2 * B.gamma, d.local_exponent[0], 1e-6, 0, 'local exponent');
  for (const [m0, name] of [[4, 'near'], [-12 * Math.sqrt(B.kappa), 'far']])
    B.flow(m0, d.t).forEach((s, i) => {
      near(s.gap, d['gap_' + name][i], 1e-4, 1e-13, `gap_${name} t=${d.t[i]}`); near(s.rate, d['rate_' + name][i], 1e-3, 0, `rate_${name} t=${d.t[i]}`);
      worst = Math.max(worst, Math.abs(s.gap / d['gap_' + name][i] - 1));
    });
  report('Figure 2, both starts: largest relative difference in the gap', worst.toExponential(1));
}

// The planar target used on the page
const T = f.TARGET, start = f.START, best = f.bestFit(T), ts = Array.from({ length: 121 }, (_, i) => i / 10);
{
  const { g, H } = f.expected(T, best.m, best.C), R = f.sandwich(f.spectral(best.C, Math.sqrt), H);
  assert(Math.hypot(...g) < 1e-8 && Math.hypot(R[0] - 1, R[1], R[2] - 1) < 1e-8, 'best fit is stationary');
  // expectations against a plain two-dimensional sum
  const S = f.spectral(start.C, Math.sqrt), e = f.expected(T, start.m, start.C), sum = [0, 0, 0, 0, 0];
  for (let i = -80; i <= 80; i++) for (let j = -80; j <= 80; j++) {
    const z = [i / 10, j / 10], w = f.phi(z[0]) * f.phi(z[1]) / 100, x = f.mv(S, z), D = f.derivatives(T, [start.m[0] + x[0], start.m[1] + x[1]]);
    [...D.g, ...D.H].forEach((v, k) => sum[k] += w * v);
  }
  [...e.g, ...e.H].forEach((v, k) => near(v, sum[k], 1e-9, 1e-9, 'expectation ' + k));
}
// Affine invariance: stretching, then running = running, then stretching. Checked at both ends of every slider.
{
  const plain = f.run(f.fisherRao(T), start.m, start.C, ts), c0 = f.conditionNumbers(T); let worst = 0, usual = 0;
  for (const s of [1, 2, 4, 10]) for (const angle of [0, 0.7, Math.PI / 2, 3]) {
    const A = f.stretchMatrix(s, angle), TA = f.stretchTarget(T, A), a = f.stretchGaussian(start, A), b = f.stretchGaussian(best, A);
    const moved = f.run(f.fisherRao(TA), a.m, a.C, ts), other = f.run(f.transport(TA), a.m, a.C, ts), F = f.energy(TA, b.m, b.C);
    moved.forEach((x, i) => {
      const y = f.stretchGaussian(plain[i], A);
      [...x.m, ...x.C].forEach((v, k) => { const w = [...y.m, ...y.C][k]; near(v, w, 0, 1e-6 * s * s, 'invariance'); worst = Math.max(worst, Math.abs(v - w) / (s * s)); });
    });
    let last = Infinity;
    for (const x of other) { const g = f.energy(TA, x.m, x.C) - F; assert(Number.isFinite(g) && g <= last + 1e-9 && g > -1e-9 && f.det(x.C) > 0, 'transport gap decreases'); last = g; }
    const c = f.conditionNumbers(TA); near(c.affine, c0.affine, 1e-9, 0, 'affine condition number'); usual = Math.max(usual, c.usual);
  }
  report('Stretched run against mapped run: largest difference', worst.toExponential(1));
  report('kappa_aff, unchanged; largest usual condition number', c0.affine.toFixed(2) + ', ' + usual.toFixed(0));
}
// Sampled updates
{
  const F = f.energy(T, best.m, best.C), level = o => {
    const g = []; for (let seed = 1; seed <= 20; seed++) f.sampledRun(T, start, { dt: 1 / 16, steps: 400, seed, ...o }).slice(200).forEach(a => g.push(f.energy(T, a.m, a.C) - F));
    return g.reduce((x, y) => x + y) / g.length;
  };
  for (const bregman of [false, true]) {
    const plain = level({ batch: 16, stl: false, bregman }), stl = level({ batch: 16, stl: true, bregman }), more = level({ batch: 64, stl: false, bregman });
    assert(stl < plain && more < plain, 'STL and larger batches lower the residual gap');
    report(`${bregman ? 'Bregman' : 'Riemannian'}: residual gap plain, STL, plain with 4x batch`, [plain, stl, more].map(x => x.toExponential(2)).join(', '));
  }
  // Section 5: for a Gaussian target with C = Q^-1, STL has no variance
  const G = { Q: [2, 0.5, 1], W: [], y: [] }, a0 = { m: [3, -1], C: f.inv([2, 0.5, 1]) };
  for (const bregman of [false, true]) f.sampledRun(G, a0, { batch: 1, dt: 0.25, steps: 20, stl: true, bregman, seed: 5 })
    .forEach((a, n) => near(a.m[0], 3 * 0.75 ** n, 1e-9, 1e-12, 'STL without variance'));
  for (const batch of [1, 64]) for (const dt of [1 / 4, 1 / 32]) for (const stl of [false, true]) for (const bregman of [false, true])
    for (const a of f.sampledRun(T, start, { batch, dt, steps: 400, stl, bregman, seed: 3 })) assert([...a.m, ...a.C].every(Number.isFinite) && f.det(a.C) > 0, 'finite');
}
// Bump target at both ends of the sliders
for (const b of [1.5, 2, 3, 4, 5]) {
  const B = f.bump(b);
  for (const m0 of [b, 0.5, -1, -3 * b * Math.sqrt(B.kappa)]) for (const s of B.flow(m0, Array.from({ length: 1001 }, (_, i) => i / 10)))
    assert(Number.isFinite(s.gap) && s.c > 0 && (s.gap < 1e-9 || s.rate >= 2 / B.kappa * (1 - 1e-6)), `bump b=${b} m0=${m0}: rate ${s.rate}, gap ${s.gap}`);
  report(`bump b=${b}`, `kappa ${B.kappa.toExponential(2)}, global exponent ${(2 / B.kappa).toExponential(2)}, local ${(2 * B.gamma).toFixed(3)}`);
}
// A trial step that makes C indefinite must be retried with a smaller step (this used to loop forever)
{
  const S = { ...T, W: T.W.map(w => w.map(x => 64 * x)) }, y = f.integrate(f.fisherRao(S), [249.4, 432, ...f.inv(f.derivatives(S, [0, 0]).H)], [0, 12], 1e-6)[1];
  assert(Number.isFinite(y[0]) && y[2] * y[4] > y[3] ** 2, 'indefinite trial step');
}
console.log('all checks passed');
