"""Finite spin interferometer, in spin ⊗ lattice order (dimensionless)."""

from operator import index

import numpy as np

from calc.quantum_effects import apply_channel, spin_coordinates


def weyl(n: int, r: int, s: int) -> np.ndarray:
    """M_r S_s with the negative character of Discrete/Weyl.lean: M_r = Z^(-r)."""
    n, r, s = index(n), index(r), index(s)
    if n < 1:
        raise ValueError("expected a positive resolution")
    j = np.arange(n)
    phase = np.exp(-2j * np.pi * ((r % n * j) % n) / n)
    return np.roll(np.diag(phase), -(s % n), axis=1)


def controlled_kraus(w: np.ndarray) -> np.ndarray:
    """K_j = diag(⟨j|, ⟨j|W), discarding the lattice after coherent control."""
    w = np.asarray(w, dtype=complex)
    if (w.ndim != 2 or not w.size or w.shape[0] != w.shape[1]
            or not np.isfinite(w).all()
            or not np.allclose(w.conj().T @ w, np.eye(len(w)), rtol=0, atol=1e-12)):
        raise ValueError("expected a unitary lattice operator")
    n = len(w)
    k = np.zeros((n, 2, 2*n), dtype=complex)
    k[:, 0, :n] = np.eye(n)
    k[:, 1, n:] = w
    return k


def fringe(w: np.ndarray, rho: np.ndarray) -> complex:
    """X + iY for a fresh |+⟩ spin and a lattice density matrix rho."""
    k = controlled_kraus(w)
    if np.shape(rho) != (len(k), len(k)):
        raise ValueError("expected a lattice state matching the control")
    joint = np.kron(np.full((2, 2), 0.5), rho)
    spin = apply_channel(k, joint)
    _, x, y, _ = spin_coordinates(spin)
    return complex(x, y)
