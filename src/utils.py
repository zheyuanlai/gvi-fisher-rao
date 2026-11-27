"""Gaussian quadrature, symmetric matrix operations and iteration diagnostics."""
from functools import lru_cache
from time import perf_counter
import numpy as np
from scipy.special import roots_hermitenorm, roots_legendre


def sym(A):
    return (A + A.T) / 2


def sqrt_spd(C):
    lam, U = np.linalg.eigh(sym(C))
    if np.any(lam <= 0):
        raise np.linalg.LinAlgError('Covariance is not positive definite')
    return (U * np.sqrt(lam)) @ U.T


def logdet_spd(C):
    return 2 * np.log(np.diag(np.linalg.cholesky(C))).sum()


@lru_cache(None)
def normal_rule(order):
    """Gauss--Hermite rule for a standard normal, not exp(-x^2)."""
    z, w = roots_hermitenorm(order)
    return z, w / np.sqrt(2 * np.pi)


@lru_cache(None)
def legendre_rule(order):
    return roots_legendre(order)


def panelled_normal_rule(mean, variance, order=48):
    """Integrate each scalar Gaussian on three panels, split at +/-20.

    Matches the benchmark quadrature convention: 12 standard deviations
    on either side of the mean, orders 2q, 6q, 2q on the three panels.
    """
    mean = np.asarray(mean)
    sd = np.sqrt(np.maximum(variance, np.finfo(float).eps))
    left, right = mean - 12 * sd, mean + 12 * sd
    a, b = np.clip(-20., left, right), np.clip(20., left, right)
    nodes, weights = [], []
    for lo, hi, q in [(left, a, 2*order), (a, b, 6*order), (b, right, 2*order)]:
        z, w = legendre_rule(q)
        half = (hi-lo)[:, None]/2
        x = (hi+lo)[:, None]/2 + half*z
        density = np.exp(-0.5*((x-mean[:,None])/sd[:,None])**2)/(np.sqrt(2*np.pi)*sd[:,None])
        nodes.append(x)
        weights.append(w*half*density)
    return np.concatenate(nodes, axis=1), np.concatenate(weights, axis=1)


def iterate(step, oracle, objective, m0, C0, dt, iterations, record_every=1):
    """Run fixed steps and record objective values and cumulative update time.

    Evaluation of the objective is excluded from the clock. A failed SPD
    factorization is an error, rather than an unreported covariance repair.
    """
    m, C = m0.copy(), C0.copy()
    records = [(0, 0., objective(m, C))]
    elapsed = 0.
    for n in range(1, iterations+1):
        start = perf_counter()
        g, H = oracle(m, C)
        m, C = step(m, C, g, H, dt)
        np.linalg.cholesky(C)
        if not (np.isfinite(m).all() and np.isfinite(C).all()):
            raise FloatingPointError('Nonfinite iterate')
        elapsed += perf_counter() - start
        if n % record_every == 0 or n == iterations:
            records.append((n, elapsed, objective(m, C)))
    return np.asarray(records), (m, C)
