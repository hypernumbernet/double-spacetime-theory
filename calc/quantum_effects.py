"""Small finite-dimensional state and effect calculations (dimensionless).

Kraus matrices have shape (output, input). Keep the geometry fixed while
mixing states; the signed bit-flip example is a choice, not a DST prediction.
"""

from collections.abc import Sequence

import numpy as np

from calc.core import omega

_TOL = 1e-12


def _positive(matrix: np.ndarray, *, state: bool) -> np.ndarray:
    a = np.asarray(matrix, dtype=complex)
    if (a.ndim != 2 or not a.size or a.shape[0] != a.shape[1]
            or not np.isfinite(a).all()
            or not np.allclose(a, a.conj().T, rtol=0, atol=_TOL)):
        raise ValueError("expected a finite Hermitian matrix")
    spectrum = np.linalg.eigvalsh(a)
    if spectrum[0] < -_TOL or spectrum[-1] > 1 + _TOL:
        raise ValueError("expected spectrum in [0, 1]")
    if state and abs(np.trace(a) - 1) > _TOL:
        raise ValueError("a density matrix must have unit trace")
    return a


def mixture(weights: Sequence[float], states: Sequence[np.ndarray]) -> np.ndarray:
    """Convex mixture without implicit renormalization or postselection."""
    w = np.asarray(weights, dtype=float)
    if (w.shape != (len(states),) or not np.isfinite(w).all()
            or np.any(w < 0) or abs(w.sum() - 1) > _TOL):
        raise ValueError("expected one nonnegative weight per state, summing to one")
    return np.tensordot(w, np.stack([_positive(r, state=True) for r in states]), axes=1)


def probability(rho: np.ndarray, effect: np.ndarray) -> float:
    """Born probability for a fixed binary effect."""
    r = _positive(rho, state=True)
    f = _positive(effect, state=False)
    return float(np.trace(r @ f).real)


def spin_coordinates(rho: np.ndarray) -> np.ndarray:
    """Linear extension of m(u) to Hermitian 2×2 matrices, including unnormalized uu†."""
    a = np.asarray(rho, dtype=complex)
    if a.shape != (2, 2) or not np.allclose(a, a.conj().T, rtol=0, atol=_TOL):
        raise ValueError("expected a Hermitian spin matrix")
    return np.array([np.trace(a).real, 2 * a[1, 0].real, 2 * a[1, 0].imag,
                     (a[0, 0] - a[1, 1]).real])


def signed_flip_kraus(beta: float) -> tuple[np.ndarray, np.ndarray]:
    """Illustrative channel taking Z to Ω Z in the Heisenberg picture."""
    s = omega(beta)
    return np.sqrt((1 + s) / 2) * np.eye(2), np.sqrt((1 - s) / 2) * np.eye(2)[::-1]


def _channel(kraus: Sequence[np.ndarray]) -> np.ndarray:
    k = np.asarray(kraus, dtype=complex)
    if k.ndim != 3 or not k.size or not np.isfinite(k).all():
        raise ValueError("expected a nonempty family of equal-sized Kraus matrices")
    total = (k.conj().transpose(0, 2, 1) @ k).sum(axis=0)
    if not np.allclose(total, np.eye(k.shape[2]), rtol=0, atol=_TOL):
        raise ValueError("Kraus family is not trace preserving")
    return k


def apply_channel(kraus: Sequence[np.ndarray], rho: np.ndarray) -> np.ndarray:
    """Apply all Kraus branches without conditioning on the environment."""
    k = _channel(kraus)
    r = _positive(rho, state=True)
    if len(r) != k.shape[2]:
        raise ValueError("state dimension does not match the channel input")
    return (k @ r @ k.conj().transpose(0, 2, 1)).sum(axis=0)


def pullback(kraus: Sequence[np.ndarray], effect: np.ndarray) -> np.ndarray:
    """Pull an output effect back to the input of a trace-preserving channel."""
    k = _channel(kraus)
    e = _positive(effect, state=False)
    return (k.conj().transpose(0, 2, 1) @ e @ k).sum(axis=0)


def remote_marginal(rho_ab: np.ndarray, kraus_a: Sequence[np.ndarray]) -> np.ndarray:
    """Apply all local branches on A, then trace out A in A ⊗ B order."""
    rho = _positive(rho_ab, state=True)
    k = _channel(kraus_a)
    _, out, inp = k.shape
    b, remainder = divmod(len(rho), inp)
    if remainder:
        raise ValueError("joint dimension is not a multiple of the local input dimension")
    result = np.zeros((b, b), dtype=complex)
    for op in k:
        local = np.kron(op, np.eye(b))
        branch = local @ rho @ local.conj().T
        result += np.trace(branch.reshape(out, b, out, b), axis1=0, axis2=2)
    return result
