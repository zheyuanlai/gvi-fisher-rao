"""Square-root variational Newton (Kumar et al., 2025), gamma=1."""
import numpy as np
from .utils import sym


def square_root_newton(m, C, g, H, dt):
    """Euler update of the Cholesky factor, with half-diagonal projection."""
    L = np.linalg.cholesky(C)
    M = sym(L.T @ H @ L) - np.eye(len(m))
    P = np.tril(M, -1) + 0.5 * np.diag(np.diag(M))
    L_new = L - dt * L @ P
    if np.any(np.diag(L_new) <= 0):
        raise np.linalg.LinAlgError('Nonpositive Cholesky diagonal')
    return m + dt * (C @ g), sym(L_new @ L_new.T)
