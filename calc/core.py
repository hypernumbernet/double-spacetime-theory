"""Canonical DST core formulas.

Positive source: ``DoubleSpacetimeTheory/Gravity/Constitutive.lean``.

* ``U(β) = sinh(β / √2)²`` (not ``β/2``)
* ``β(U) = √2 arsinh(√U)`` for ``U ≥ 0``
* ``Ω = cos β`` (signed; no absolute value)
* ``κ(β) = cos²β · sin(2β) / (√2 · sinh(√2 · β))``
* ``a = -Ω³ c² ∂Ω``
"""

from __future__ import annotations

import math
from collections.abc import Sequence

import numpy as np

SQRT2 = math.sqrt(2.0)

Number = float | np.ndarray


def _as_float_array(value: Number | Sequence[float]) -> np.ndarray:
    return np.asarray(value, dtype=float)


def _scalar_or_array(value: np.ndarray) -> Number:
    if value.ndim == 0:
        return float(value)
    return value


def field_potential(beta: Number | Sequence[float]) -> Number:
    """Dimensionless potential ``U(β) = sinh(β / √2)²``.

    Lean: ``fieldPotential``.
    """
    b = _as_float_array(beta)
    return _scalar_or_array(np.sinh(b / SQRT2) ** 2)


def field_angle(u: Number | Sequence[float]) -> Number:
    """Unwrapped field angle ``β(U) = √2 arsinh(√U)`` for ``U ≥ 0``.

    Lean: ``fieldAngle``.
    """
    u_arr = _as_float_array(u)
    if np.any(u_arr < 0):
        raise ValueError("field_angle requires U ≥ 0")
    return _scalar_or_array(SQRT2 * np.arcsinh(np.sqrt(u_arr)))


def omega(beta: Number | Sequence[float]) -> Number:
    """Signed time factor ``Ω = cos β``. Absolute value is not taken.

    Lean: ``cos β``.
    """
    return _scalar_or_array(np.cos(_as_float_array(beta)))


def field_omega(u: Number | Sequence[float]) -> Number:
    """``Ω(U) = cos(β(U))``. Lean: ``fieldOmega``."""
    return omega(field_angle(u))


def kappa(beta: Number | Sequence[float]) -> Number:
    """Charge/gravity modulation ``κ(β)``.

    ``κ(β) = cos²β · sin(2β) / (√2 · sinh(√2 · β))``.

    Undefined at ``β = 0``, where ``sinh(√2 β) = 0``. The Newtonian limit
    is ``κ → 1`` and is not returned by this function.

    Lean: ``releaseFactor``.
    """
    b = _as_float_array(beta)
    if np.any(np.isclose(b, 0.0)):
        raise ValueError("kappa is undefined at β = 0; the limit is 1")
    numer = np.cos(b) ** 2 * np.sin(2.0 * b)
    denom = SQRT2 * np.sinh(SQRT2 * b)
    return _scalar_or_array(numer / denom)


def release_factor(beta: Number | Sequence[float]) -> Number:
    """Alias of :func:`kappa`. Lean name: ``releaseFactor``."""
    return kappa(beta)


def release_acceleration(
    omega_value: Number | Sequence[float],
    d_omega: Number | Sequence[float],
    c: Number | Sequence[float],
) -> Number:
    """Universal release law ``a = -Ω³ c² ∂Ω``.

    ``omega_value`` is the signed factor ``Ω`` (not ``|Ω|``).
    ``d_omega`` is the corresponding differential ``∂Ω``.
    """
    o = _as_float_array(omega_value)
    d = _as_float_array(d_omega)
    c_arr = _as_float_array(c)
    return _scalar_or_array(-(o**3) * (c_arr**2) * d)
