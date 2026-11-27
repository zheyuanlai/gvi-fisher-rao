"""Fisher--Rao updates in Section 2.3 and Monte Carlo estimators in Section 5.

Throughout, g = -E[grad V] is the expected target score, as in the paper,
and H = E[hess V]. All step functions return (mean, covariance).
"""
import numpy as np
from scipy.linalg import cho_factor, cho_solve
from .utils import sym, sqrt_spd


def riemannian(m, C, g, H, dt):
    """Riemannian retraction: C+ = C^(1/2) exp(dt*(I-M)) C^(1/2)."""
    R = sqrt_spd(C)
    lam, U = np.linalg.eigh(sym(R @ H @ R))
    E = (U * np.exp(dt * (1 - lam))) @ U.T
    return m + dt * (C @ g), sym(R @ E @ R)


def bregman(m, C, g, H, dt):
    """KL/Bregman step: C+ = (1+dt) (C^(-1)+dt*H)^(-1)."""
    I = np.eye(len(m))
    precision = cho_solve(cho_factor(C), I)
    C_new = (1 + dt) * cho_solve(cho_factor(sym(precision + dt * H)), I)
    return m + dt * (C @ g), sym(C_new)


def monte_carlo(m, C, grad, mean_hessian, rng, batch_size, stl=False):
    """Draw one batch. grad takes samples of shape (B,d), mean_hessian
    returns their average Hessian. STL subtracts the Gaussian score.
    """
    R = sqrt_spd(C)
    Z = rng.standard_normal((batch_size, len(m)))
    X = m + Z @ R.T
    scores = -grad(X)
    if stl:
        scores = scores + np.linalg.solve(R, Z.T).T
    return scores.mean(axis=0), mean_hessian(X)
