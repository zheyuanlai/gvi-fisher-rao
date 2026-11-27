"""Bures--Wasserstein forward--backward update (Diao et al., ICML 2023)."""
import numpy as np
from .utils import sym


def forward_backward(m, C, g, H, dt):
    """Potential forward step followed by the closed-form entropy prox.

    g is the expected score, i.e. minus the expected potential gradient.
    The same update is used with sampled estimates in the stochastic case.
    """
    F = np.eye(len(m)) - dt * H
    D = sym(F @ C @ F.T)
    lam, U = np.linalg.eigh(D)
    if lam[0] < -1e-10 * max(1., lam[-1]):
        raise np.linalg.LinAlgError('Forward covariance is not PSD')
    # D is positive semidefinite; zero eigenvalues are permitted by the prox.
    lam = np.maximum(lam, 0.)
    prox = (lam + 2 * dt + np.sqrt(lam * (lam + 4 * dt))) / 2
    return m + dt * g, sym((U * prox) @ U.T)
