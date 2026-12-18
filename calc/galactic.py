"""Galactic ``x coth x`` rotation law and ``S³`` chord moment.

Positive sources: ``Gravity/Galactic.lean``, ``Gravity/GalacticInstability.lean``.

* ``coth x = cosh x / sinh x``
* ``E(x) = x coth x``
* ``κ_ep² / Ω² = 2 - 2x / sinh(2x)``
* ``h(χ) = χ (χ - sin χ cos χ)``
* angular factor ``((1 - cos α) sin α)²``, peak ``27/16`` at ``α = 2π/3``
"""

from __future__ import annotations

import math
from collections.abc import Sequence

import numpy as np

Number = float | np.ndarray


def _as_float_array(value: Number | Sequence[float]) -> np.ndarray:
    return np.asarray(value, dtype=float)


def _scalar_or_array(value: np.ndarray) -> Number:
    if value.ndim == 0:
        return float(value)
    return value


def dual_coth(x: Number | Sequence[float]) -> Number:
    """``coth x = cosh x / sinh x`` for ``x > 0``.

    Lean: ``dualCoth``. Undefined at ``x = 0``.
    """
    x_arr = _as_float_array(x)
    if np.any(x_arr <= 0.0):
        raise ValueError("dual_coth requires x > 0")
    return _scalar_or_array(np.cosh(x_arr) / np.sinh(x_arr))


def dual_enhancement(x: Number | Sequence[float]) -> Number:
    """Enhancement ``E(x) = x coth x``. Lean: ``dualEnhancement``."""
    x_arr = _as_float_array(x)
    return _scalar_or_array(x_arr * _as_float_array(dual_coth(x_arr)))


def nu_dst(y: float) -> float:
    """DST radial-acceleration factor ``ν_DST(y) = y^{-1/2} coth(y^{-1/2})``.

    ``y = g_N / a_gal > 0``.
    """
    if y <= 0.0:
        raise ValueError("nu_dst requires y > 0")
    return float(dual_enhancement(y ** -0.5))


def nu_mls(y: float) -> float:
    """McGaugh–Lelli–Schombert fit ``ν_MLS(y) = 1 / (1 - exp(-√y))``.

    Empirical comparison function, not a DST derivation.
    """
    if y <= 0.0:
        raise ValueError("nu_mls requires y > 0")
    return 1.0 / (1.0 - math.exp(-math.sqrt(y)))


def nu_simp(y: float) -> float:
    """Simple MOND interpolation ``ν_simp(y) = (1/2) (1 + √(1 + 4/y))``."""
    if y <= 0.0:
        raise ValueError("nu_simp requires y > 0")
    return 0.5 * (1.0 + math.sqrt(1.0 + 4.0 / y))


def nu_std(y: float) -> float:
    """Standard MOND interpolation ``ν_std(y) = √((1/2) (1 + √(1 + 4/y²)))``."""
    if y <= 0.0:
        raise ValueError("nu_std requires y > 0")
    return math.sqrt(0.5 * (1.0 + math.sqrt(1.0 + 4.0 / y**2)))


def anomalous_acceleration(a_gal: float, x: float) -> float:
    """Excess ``g - g_N = g_N (x coth x - 1)`` with ``g_N = a_gal / x²``.

    Units of ``a_gal`` (m s⁻² when ``a_gal`` is the galactic scale).
    """
    if a_gal <= 0.0:
        raise ValueError("anomalous_acceleration requires a_gal > 0")
    if x <= 0.0:
        raise ValueError("anomalous_acceleration requires x > 0")
    g_n = a_gal / x**2
    return g_n * (float(dual_enhancement(x)) - 1.0)


def epicyclic_ratio(x: float) -> float:
    """``κ_ep² / Ω² = 2 - 2x / sinh(2x)`` for ``x > 0``.

    Lean: ``dstEpicyclicRatio``.
    """
    if x <= 0.0:
        raise ValueError("epicyclic_ratio requires x > 0")
    return 2.0 - (2.0 * x) / math.sinh(2.0 * x)


def chord_radial(chi: float) -> float:
    """Radial chord-moment factor ``h(χ) = χ (χ - sin χ cos χ)``.

    Lean: ``chordRadial``.
    """
    return chi * (chi - math.sin(chi) * math.cos(chi))


def chord_angle_sq(alpha: float) -> float:
    """Squared angular chord factor ``((1 - cos α) sin α)²``.

    Lean: the quantity bounded by ``chordAngle_max_at_120deg``.
    """
    return ((1.0 - math.cos(alpha)) * math.sin(alpha)) ** 2


def radial_image_sine(r: float, radius: float) -> float:
    """Denominator ``sin(r / R)`` of the rejected usual-radius image sum.

    Lean: ``radial_image_antipode_singular`` vanishes at ``r = π R``.
    """
    if radius == 0.0:
        raise ValueError("radial_image_sine requires R ≠ 0")
    return math.sin(r / radius)
