"""Numerical quantum-gravity checks that sit beside the Lean algebra.

Positive sources: ``Quantum/DiracGravity.lean``, ``Quantum/Entanglement.lean``.

Dirac matrices stay in Lean. This module holds the scalar formulas the
papers quote as numbers: the barrier slope, the geodetic factor, the
singlet correlation, and the probability-speed ceiling ``c Ω²``.
"""

from __future__ import annotations

import math
from collections.abc import Sequence

import numpy as np

SQRT2 = math.sqrt(2.0)

Vector = Sequence[float]


def barrier_slope_coeff() -> float:
    """Point-mass barrier slope ``r_s κ_Ω`` at ``β = π/2``.

    ``√2 sinh³(π / (2√2)) / cosh(π / (2√2))``. Lean: ``barrierSlopeCoeff``.
    """
    x = math.pi / (2.0 * SQRT2)
    return SQRT2 * math.sinh(x) ** 3 / math.cosh(x)


def g_so_plus(omega_value: float, energy: float, mass: float) -> float:
    """Positive-time spin–orbit factor ``g_SO⁺(Ω, E)``.

    ``Ω³ (2E + m Ω) / (E + m Ω)²``. Lean: ``geodetic_spin_orbit_three_halves``.
    """
    denom = energy + mass * omega_value
    if denom == 0.0:
        raise ValueError("g_so_plus requires E + m Ω ≠ 0")
    return omega_value**3 * (2.0 * energy + mass * omega_value) / denom**2


def g_so_minus(omega_value: float, energy: float, mass: float) -> float:
    """Negative-time spin–orbit factor ``g_SO⁻(Ω, E)``.

    ``Ω³ (2E - m Ω) / (E - m Ω)²``.
    """
    denom = energy - mass * omega_value
    if denom == 0.0:
        raise ValueError("g_so_minus requires E - m Ω ≠ 0")
    return omega_value**3 * (2.0 * energy - mass * omega_value) / denom**2


def singlet_correlation(a_hat: Vector, b_hat: Vector) -> float:
    """Singlet correlation ``E(â, b̂) = -â · b̂``.

    Lean: the scalar factor in ``singlet_correlation_and_chsh``. Vectors are
    not re-checked for unit length; the CHSH setting below is already unit.
    """
    return -float(np.dot(np.asarray(a_hat, dtype=float), np.asarray(b_hat, dtype=float)))


def chsh_standard() -> float:
    """CHSH sum on the standard angles, equal to ``2√2``.

    Settings match ``singlet_correlation_and_chsh``:
    ``a = (1,0,0)``, ``a' = (0,1,0)``,
    ``b = (-s,-s,0)``, ``b' = (-s,s,0)`` with ``s = 1/√2``.
    """
    s = 1.0 / math.sqrt(2.0)
    a = (1.0, 0.0, 0.0)
    a_prime = (0.0, 1.0, 0.0)
    b = (-s, -s, 0.0)
    b_prime = (-s, s, 0.0)
    return (
        singlet_correlation(a, b)
        + singlet_correlation(a, b_prime)
        + singlet_correlation(a_prime, b)
        - singlet_correlation(a_prime, b_prime)
    )


def probability_speed_ceiling(c: float, omega_value: float) -> float:
    """Coordinate light-speed ceiling ``c Ω²``.

    Lean: ``signedDirac_probability_speed_bound``. The factor is ``Ω²``, so
    the ceiling stays non-negative when ``Ω < 0``.
    """
    return c * omega_value**2
