"""Single-axis divisibility tests on Z/nZ. All scores are dimensionless."""

from math import gcd, sqrt
from operator import index

import numpy as np
from sympy import factorint


def _check(n: int, *divisors: int) -> None:
    if index(n) < 2 or any(index(d) < 1 or n % d for d in divisors):
        raise ValueError("expected n >= 2 and positive divisors of n")


def reflections(n: int, d: int, e: int) -> tuple[np.ndarray, np.ndarray]:
    """2P_d-I and 2Q_e-I; Q_e averages over cosets of the order-e subgroup."""
    _check(n, d, e)
    j = np.arange(n)
    p = np.diag(j % d == 0)
    q = (np.subtract.outer(j, j) % (n // e) == 0) / e
    identity = np.eye(n)
    return 2 * p - identity, 2 * q - identity


def _s(t: int) -> float:
    return 2 * sqrt(t - 1) / t


def incompatibility(n: int, d: int, e: int) -> float:
    """Half the operator norm of the commutator of the two reflections."""
    _check(n, d, e)
    return _s(d * e // gcd(n, d * e))


def chsh_norm(n: int, d: int, e: int, f: int, g: int) -> float:
    """Maximum absolute score for (P_d,Q_e) versus (P_f,Q_g), over states."""
    left = incompatibility(n, d, e)
    right = incompatibility(n, f, g)
    if n % (d * g) or n % (f * e):
        raise ValueError("each cross pair must commute")
    return 2 * sqrt(1 + left * right)


def optimal_witness(n: int) -> tuple[tuple[int, int, int, int], np.ndarray]:
    """Optimal divisors and a normalized site vector, without diagonalization."""
    _check(n)
    powers = factorint(index(n))
    if len(powers) < 2:
        raise ValueError("no violating witness at a prime power")
    p, q = sorted(powers)[:2]
    settings = (p**powers[p], p, q**powers[q], q)
    # Sites i*n/p + j*n/q give the two active CRT subgroups; all others
    # are spectators at zero. The two logical labels are zero vs nonzero.
    i, j = np.arange(p)[:, None], np.arange(q)
    sites = (i * (n // p) + j * (n // q)) % n
    c, k = 2 / p - 1, 2 / q - 1
    s, t = _s(p), _s(q)
    x = 1 + c + k - c * k + s * t
    y = s * (1 - k) + t * (1 - c)
    u = 2 * sqrt(1 + s * t) + x
    psi = np.zeros(n)
    psi[0] = u
    psi[sites[1:, 1:]] = -u / sqrt((p - 1) * (q - 1))
    psi[sites[1:, 0]] = y / sqrt(p - 1)
    psi[sites[0, 1:]] = y / sqrt(q - 1)
    return settings, psi / np.linalg.norm(psi)


def cyclic_wigner(rho: np.ndarray) -> np.ndarray:
    """Real Wigner weights W[position, frequency] for an odd cyclic register."""
    rho = np.asarray(rho, dtype=complex)
    if rho.ndim != 2 or rho.shape[0] != rho.shape[1] or len(rho) % 2 == 0:
        raise ValueError("expected a square matrix of odd dimension")
    if not np.allclose(rho, rho.conj().T, rtol=0, atol=1e-12):
        raise ValueError("expected a Hermitian matrix")
    n = len(rho)
    x = np.arange(n)[:, None]
    half = pow(2, -1, n) * np.arange(n)
    kernel = rho[(x + half) % n, (x - half) % n]
    return np.fft.fft(kernel, axis=1).real / n
