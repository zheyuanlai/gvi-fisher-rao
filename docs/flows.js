// Gaussian variational inference in the browser: targets, flows and sampled updates.
// No drawing here. tests/test_flows.js checks this file against the data in figures/.
'use strict';

// ---------- 2x2 symmetric matrices, stored as [a, b, c] = [[a, b], [b, c]] ----------
const det = ([a, b, c]) => a * c - b * b;
const inv = S => { const d = det(S); return [S[2] / d, -S[1] / d, S[0] / d]; };
const mv = ([a, b, c], [x, y]) => [a * x + b * y, b * x + c * y];
const eig = ([a, b, c]) => {
  const mean = (a + c) / 2, r = Math.hypot((a - c) / 2, b);
  return { hi: mean + r, lo: mean - r, angle: Math.atan2(2 * b, a - c) / 2 };
};
const spectral = (S, f) => {
  const { hi, lo, angle } = eig(S), c = Math.cos(angle), s = Math.sin(angle), p = f(hi), q = f(lo);
  return [p * c * c + q * s * s, (p - q) * c * s, p * s * s + q * c * c];
};
const sandwich = (R, S) => {                       // R S R for symmetric R, S
  const [a, b, c] = R, [p, q, r] = S;
  const u = a * p + b * q, v = a * q + b * r, w = b * p + c * q, z = b * q + c * r;
  return [u * a + v * b, u * b + v * c, w * b + z * c];
};

// ---------- standard normal ----------
const phi = x => Math.exp(-x * x / 2) / Math.sqrt(2 * Math.PI);
function Phi(x) {                                  // distribution function, accurate in both tails
  if (x > 2) return 1 - Phi(-x);
  if (x < -38) return 0;
  if (x < -2) {                                    // continued fraction, relative accuracy in the tail
    let f = 0;
    for (let k = 200; k > 0; k--) f = k / (f - x);
    return phi(x) / (f - x);
  }
  let term = x, sum = x;
  for (let k = 3; Math.abs(term) > 1e-17; k += 2) sum += term *= x * x / k;
  return 0.5 + phi(x) * sum;
}
const NODES = Array.from({ length: 129 }, (_, i) => (i - 64) / 8);   // trapezoid rule on [-8, 8]
const WEIGHTS = NODES.map(z => phi(z) / 8);

// ---------- adaptive Dormand-Prince integrator; returns the states at the times ts ----------
const DP = [[1 / 5], [3 / 40, 9 / 40], [44 / 45, -56 / 15, 32 / 9],
  [19372 / 6561, -25360 / 2187, 64448 / 6561, -212 / 729],
  [9017 / 3168, -355 / 33, 46732 / 5247, 49 / 176, -5103 / 18656],
  [35 / 384, 0, 500 / 1113, 125 / 192, -2187 / 6784, 11 / 84]];
const DE = [71 / 57600, 0, -71 / 16695, 71 / 1920, -17253 / 339200, 22 / 525, -1 / 40];
function integrate(rhs, y0, ts, tol = 1e-9) {
  let y = y0.slice(), t = ts[0], h = 1e-4, k1 = rhs(y);
  const out = [y.slice()];
  for (let i = 1; i < ts.length; i++) {
    while (ts[i] - t > 1e-12 * ts[i]) {
      const s = Math.min(h, ts[i] - t), k = [k1];
      let z;
      for (const row of DP) {
        z = y.map((v, j) => v + s * row.reduce((a, c, l) => a + c * k[l][j], 0));
        k.push(rhs(z));
      }
      let err = 0;
      for (let j = 0; j < y.length; j++) {
        const e = s * DE.reduce((a, c, l) => a + c * k[l][j], 0);
        err = Math.max(err, Math.abs(e) / (tol * (1e-3 + Math.max(Math.abs(y[j]), Math.abs(z[j])))));
      }
      if (err <= 1) { t += s; y = z; k1 = k[6]; }
      if (!(err <= 1) || s === h) h = s * (err >= 0 ? Math.min(5, Math.max(0.2, 0.9 * (err || 1e-9) ** -0.2)) : 0.2);   // err is NaN if C lost positivity
      if (!(h > 1e-14)) throw Error('step size underflow');
    }
    t = ts[i]; out.push(y.slice());
  }
  return out;
}

// ---------- target in the plane: V(x) = x'Qx/2 + sum_i [log(1 + exp(w_i'x)) - y_i w_i'x] ----------
// This is the posterior of a small Bayesian logistic regression (Section 7.3 with d = 2).
const softplus = u => u > 0 ? u + Math.log1p(Math.exp(-u)) : Math.log1p(Math.exp(u));
const sigmoid = u => 1 / (1 + Math.exp(-u));
const potential = (T, [x, y]) => T.W.reduce((s, w, i) => {
  const u = w[0] * x + w[1] * y;
  return s + softplus(u) - T.y[i] * u;
}, (T.Q[0] * x * x + 2 * T.Q[1] * x * y + T.Q[2] * y * y) / 2);
function derivatives(T, [x, y]) {
  const g = mv(T.Q, [x, y]), H = T.Q.slice();
  T.W.forEach(([p, q], i) => {
    const s = sigmoid(p * x + q * y), r = s - T.y[i], h = s * (1 - s);
    g[0] += r * p; g[1] += r * q;
    H[0] += h * p * p; H[1] += h * p * q; H[2] += h * q * q;
  });
  return { g, H };
}
// Each w_i'x is a scalar Gaussian, so the expectations are one-dimensional integrals.
function expected(T, m, C) {
  const g = mv(T.Q, m), H = T.Q.slice();
  T.W.forEach(([p, q], i) => {
    const mean = p * m[0] + q * m[1], sd = Math.sqrt(p * p * C[0] + 2 * p * q * C[1] + q * q * C[2]);
    let r = -T.y[i], h = 0;
    for (let k = 0; k < NODES.length; k++) {
      const s = sigmoid(mean + sd * NODES[k]);
      r += WEIGHTS[k] * s; h += WEIGHTS[k] * s * (1 - s);
    }
    g[0] += r * p; g[1] += r * q;
    H[0] += h * p * p; H[1] += h * p * q; H[2] += h * q * q;
  });
  return { g, H };
}
// KL(N(m, C) || target) up to a constant that does not depend on (m, C)
function energy(T, m, C) {
  const Qm = mv(T.Q, m);
  let e = (m[0] * Qm[0] + m[1] * Qm[1] + T.Q[0] * C[0] + 2 * T.Q[1] * C[1] + T.Q[2] * C[2] - Math.log(det(C))) / 2;
  T.W.forEach(([p, q], i) => {
    const mean = p * m[0] + q * m[1], sd = Math.sqrt(p * p * C[0] + 2 * p * q * C[1] + q * q * C[2]);
    for (let k = 0; k < NODES.length; k++) e += WEIGHTS[k] * softplus(mean + sd * NODES[k]);
    e -= T.y[i] * mean;
  });
  return e;
}

// Fisher-Rao flow: m' = -C E[grad V], C' = C - C E[hess V] C
const fisherRao = T => ([a, b, p, q, r]) => {
  const C = [p, q, r], { g, H } = expected(T, [a, b], C), v = mv(C, g), S = sandwich(C, H);
  return [-v[0], -v[1], p - S[0], q - S[1], r - S[2]];
};
// Bures-Wasserstein flow: m' = -E[grad V], C' = 2I - HC - CH
const transport = T => ([a, b, p, q, r]) => {
  const { g, H } = expected(T, [a, b], [p, q, r]);
  return [-g[0], -g[1], 2 - 2 * (H[0] * p + H[1] * q),
    -(H[0] * q + H[1] * r + p * H[1] + q * H[2]), 2 - 2 * (H[1] * q + H[2] * r)];
};
const run = (flow, m, C, ts) => integrate(flow, [...m, ...C], ts).map(([a, b, p, q, r]) => ({ m: [a, b], C: [p, q, r] }));
const bestFit = T => run(fisherRao(T), [0, 0], inv(derivatives(T, [0, 0]).H), [0, 80])[1];

// The target and the starting Gaussian shown on the page: three observations, standard normal prior
const TARGET = { Q: [1, 0, 1], W: [[4, 3], [3, -4], [1, 1]], y: [1, 1, 1] };
const START = { m: [-1.9, 1.3], C: [0.08, 0, 0.08] };

// The map x -> Ax for symmetric A, applied to a target and to a Gaussian
const stretchMatrix = (s, angle) => {
  const c = Math.cos(angle), d = Math.sin(angle);
  return [s * c * c + d * d, (s - 1) * c * d, s * d * d + c * c];
};
const stretchTarget = (T, A) => { const B = inv(A); return { Q: sandwich(B, T.Q), W: T.W.map(w => mv(B, w)), y: T.y }; };
const stretchGaussian = (a, A) => ({ m: mv(A, a.m), C: sandwich(A, a.C) });

// The Hessian is largest at x = 0 and approaches Q far away, so both condition numbers are exact.
function conditionNumbers(T) {
  const top = derivatives(T, [0, 0]).H, R = spectral(inv(T.Q), Math.sqrt);
  return { usual: eig(top).hi / eig(T.Q).lo, affine: eig(sandwich(R, top)).hi };
}

// ---------- sampled updates (Section 5) ----------
function random(seed) {                            // mulberry32 with Box-Muller
  const uniform = () => {
    seed = seed + 0x6D2B79F5 | 0;
    let t = Math.imul(seed ^ seed >>> 15, 1 | seed);
    t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t;
    return ((t ^ t >>> 14) >>> 0) / 4294967296;
  };
  return () => Math.sqrt(-2 * Math.log(1 - uniform())) * Math.cos(2 * Math.PI * uniform());
}
function update(m, C, g, H, dt, bregman) {
  const v = mv(C, g), next = [m[0] - dt * v[0], m[1] - dt * v[1]];
  if (bregman) {
    const P = inv(C);
    return { m: next, C: inv(P.map((p, i) => (p + dt * H[i]) / (1 + dt))) };
  }
  const R = spectral(C, Math.sqrt);
  return { m: next, C: sandwich(R, spectral(sandwich(R, H), l => Math.exp(dt * (1 - l)))) };
}
function sampledRun(T, start, { batch, dt, steps, stl, bregman, seed }) {
  const normal = random(seed), path = [start];
  let { m, C } = start;
  for (let n = 0; n < steps; n++) {
    const R = spectral(C, Math.sqrt), Ri = inv(R), g = [0, 0], H = [0, 0, 0];
    for (let j = 0; j < batch; j++) {
      const z = [normal(), normal()], d = mv(R, z), D = derivatives(T, [m[0] + d[0], m[1] + d[1]]);
      const s = stl ? mv(Ri, z) : [0, 0];
      g[0] += (D.g[0] - s[0]) / batch; g[1] += (D.g[1] - s[1]) / batch;
      for (let k = 0; k < 3; k++) H[k] += D.H[k] / batch;
    }
    ({ m, C } = update(m, C, g, H, dt, bregman));
    path.push({ m, C });
  }
  return path;
}

// ---------- the curvature bump on the line (Section 7.2) ----------
function bump(b) {
  const alpha = b ** -2, A = (1 - alpha) * Math.sqrt(1 + b * b) * Math.exp(b ** 4 / (2 * (1 + b * b)));
  const beta = alpha + A, J = A * Math.sqrt(2 * Math.PI) / b, p0 = Phi(-b / Math.sqrt(1 + alpha));
  const moments = (m, c) => {
    const W = Math.sqrt(c + alpha), q = (m - b) / W, p = Phi(q), f = phi(q);
    return { F: alpha * (m * m + c) / 2 + J * (W * (q * p + f) - p0 * m) - Math.log(c) / 2,
      G: alpha * m + J * (p - p0), H: alpha + J * f / W };
  };
  const mu = b ** 3 / (1 + b * b), M1 = (1 - alpha) * mu, M2 = alpha + (1 - alpha) * (mu * mu + 1 / (1 + b * b));
  const gamma = eig([1, M1 / Math.SQRT2, (1 + M2) / 2]).lo, best = moments(0, 1).F;
  const flow = (m0, ts) => integrate(([m, l]) => {
    const c = Math.exp(l), { G, H } = moments(m, c);
    return [-c * G, 1 - c * H];
  }, [m0, -Math.log(beta)], ts, 1e-11).map(([m, l]) => {
    const c = Math.exp(l), { F, G, H } = moments(m, c), gap = F - best;
    return { m, c, gap, rate: (c * G * G + (1 - c * H) ** 2 / 2) / gap };
  });
  // V up to a constant: integrate V'' twice in closed form
  const V = x => alpha * x * x / 2 + J * ((x - b) * Phi(b * (x - b)) + phi(b * (x - b)) / b - p0 * x);
  return { b, alpha, beta, kappa: beta / alpha, gamma, flow, V, curvature: x => alpha + A * Math.exp(-((b * (x - b)) ** 2) / 2) };
}

if (typeof module !== 'undefined') module.exports = { Phi, phi, det, inv, mv, eig, spectral, sandwich, integrate, potential, derivatives,
  expected, energy, fisherRao, transport, run, bestFit, stretchMatrix, stretchTarget, stretchGaussian, conditionNumbers, random, update, sampledRun, bump, TARGET, START };
