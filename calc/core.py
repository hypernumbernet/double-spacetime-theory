"""Canonical DST core formulas.

Positive sources: ``Gravity/Constitutive.lean``, ``Gravity/Channels.lean``.

* ``U(β) = sinh(β / √2)²`` (not ``β/2``)
* ``β(U) = √2 arsinh(√U)`` for ``U ≥ 0``
* ``Ω = cos β`` (signed; no absolute value)
* ``κ(β) = cos²β · sin(2β) / (√2 · sinh(√2 · β))``
* ``a = -Ω³ c² ∂Ω``
* central channel: ``β(r)``, ``r_n^null``, ``r_n^eq``, ``V(r)``, ``F(r)``
"""

from __future__ import annotations

import math
from collections.abc import Sequence

import numpy as np

SQRT2 = math.sqrt(2.0)
INV_SQRT2 = 1.0 / SQRT2

Number = float | np.ndarray
_SCALAR_TYPES = (int, float, np.floating, np.integer)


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
    if isinstance(beta, _SCALAR_TYPES):
        s = math.sinh(float(beta) * INV_SQRT2)
        return s * s
    b = _as_float_array(beta)
    return _scalar_or_array(np.sinh(b * INV_SQRT2) ** 2)


def field_angle(u: Number | Sequence[float]) -> Number:
    """Unwrapped field angle ``β(U) = √2 arsinh(√U)`` for ``U ≥ 0``.

    Lean: ``fieldAngle``.
    """
    if isinstance(u, _SCALAR_TYPES):
        uf = float(u)
        if uf < 0.0:
            raise ValueError("field_angle requires U ≥ 0")
        return SQRT2 * math.asinh(math.sqrt(uf))
    u_arr = _as_float_array(u)
    if np.any(u_arr < 0):
        raise ValueError("field_angle requires U ≥ 0")
    return _scalar_or_array(SQRT2 * np.arcsinh(np.sqrt(u_arr)))


def omega(beta: Number | Sequence[float]) -> Number:
    """Signed time factor ``Ω = cos β``. Absolute value is not taken.

    Lean: ``cos β``.
    """
    if isinstance(beta, _SCALAR_TYPES):
        return math.cos(float(beta))
    return _scalar_or_array(np.cos(_as_float_array(beta)))


def field_omega(u: Number | Sequence[float]) -> Number:
    """``Ω(U) = cos(β(U))``. Lean: ``fieldOmega``."""
    if isinstance(u, _SCALAR_TYPES):
        uf = float(u)
        if uf < 0.0:
            raise ValueError("field_angle requires U ≥ 0")
        return math.cos(SQRT2 * math.asinh(math.sqrt(uf)))
    return omega(field_angle(u))


def kappa(beta: Number | Sequence[float]) -> Number:
    """Charge/gravity modulation ``κ(β)``.

    ``κ(β) = cos²β · sin(2β) / (√2 · sinh(√2 · β))``.

    Undefined at ``β = 0``, where ``sinh(√2 β) = 0``. The Newtonian limit
    is ``κ → 1`` and is not returned by this function.

    Lean: ``releaseFactor``.
    """
    if isinstance(beta, _SCALAR_TYPES):
        bf = float(beta)
        if abs(bf) <= 1e-8:
            raise ValueError("kappa is undefined at β = 0; the limit is 1")
        cb = math.cos(bf)
        return (cb * cb * math.sin(2.0 * bf)) / (SQRT2 * math.sinh(SQRT2 * bf))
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
    if (
        isinstance(omega_value, _SCALAR_TYPES)
        and isinstance(d_omega, _SCALAR_TYPES)
        and isinstance(c, _SCALAR_TYPES)
    ):
        of = float(omega_value)
        cf = float(c)
        return -(of * of * of) * (cf * cf) * float(d_omega)
    o = _as_float_array(omega_value)
    d = _as_float_array(d_omega)
    c_arr = _as_float_array(c)
    return _scalar_or_array(-(o**3) * (c_arr**2) * d)


def channel_beta(ell: float, r: float) -> float:
    """Central-channel angle ``β(r) = √2 arsinh(√(ℓ / r))``.

    Lean: ``channelBeta``.
    """
    if ell <= 0.0 or r <= 0.0:
        raise ValueError("channel_beta requires ℓ > 0 and r > 0")
    return SQRT2 * math.asinh(math.sqrt(ell / r))


def channel_omega(ell: float, r: float) -> float:
    """``Ω(r) = cos(β(r))`` on a central channel. Lean: ``channelOmega``."""
    return math.cos(channel_beta(ell, r))


def channel_null_radius(ell: float, n: int) -> float:
    """Time-reversal barrier ``r_n^null = ℓ / sinh²((n + 1/2) π / √2)``.

    Lean: ``channelNullRadius``.
    """
    if ell <= 0.0:
        raise ValueError("channel_null_radius requires ℓ > 0")
    if n < 0:
        raise ValueError("channel_null_radius requires n ≥ 0")
    s = math.sinh((n + 0.5) * math.pi * INV_SQRT2)
    return ell / (s * s)


def channel_eq_radius(ell: float, n: int) -> float:
    """Equilibrium shell ``r_n^eq = ℓ / sinh²((n + 1) π / √2)``.

    Lean: ``channelEqRadius``.
    """
    if ell <= 0.0:
        raise ValueError("channel_eq_radius requires ℓ > 0")
    if n < 0:
        raise ValueError("channel_eq_radius requires n ≥ 0")
    s = math.sinh((n + 1.0) * math.pi * INV_SQRT2)
    return ell / (s * s)


def channel_potential(k_pair: float, ell: float, r: float) -> float:
    """Signed-cosine pair potential ``V = (k_pair/(4ℓ)) (1 - cos⁴β)``.

    Lean: ``channelPotential``.
    """
    if ell <= 0.0 or r <= 0.0:
        raise ValueError("channel_potential requires ℓ > 0 and r > 0")
    om = channel_omega(ell, r)
    om2 = om * om
    return (k_pair / (4.0 * ell)) * (1.0 - om2 * om2)


def channel_force(k_pair: float, ell: float, r: float) -> float:
    """Radial force ``F = κ(β) · k_pair / r²``. Lean: ``channelForce``."""
    if r == 0.0:
        raise ValueError("channel_force requires r ≠ 0")
    return float(kappa(channel_beta(ell, r))) * (k_pair / (r * r))
