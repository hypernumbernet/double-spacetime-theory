"""Cosmological positive-time repulsion and UV–IR groove duality.

Positive source: ``Gravity/CosmologicalRepulsion.lean``.

* Variant I profile ``p(χ) = cos³ χ sin χ``, ``χ = r / L_U``
* Variant II ``U = r² / (2 L_U²)``, ``β = √2 arsinh(√U)``, ``Ω = cos β``
* ``r_n^{null} = √(2 U((n+1/2)π)) L_U``
* torsion-star ``r_n^{null,TS} = r_s / (2 U((n+1/2)π))``
* net acceleration and asymptotic zero-gravity radius
"""

from __future__ import annotations

import math

from calc.core import field_angle, field_potential
from calc.galactic import dual_coth

SQRT2 = math.sqrt(2.0)


def effective_potential(c: float, beta: float) -> float:
    """``Φ_eff(β) = -(c²/4) (1 - cos⁴ β)``. Lean: ``effectivePotential``."""
    return -(c**2 / 4.0) * (1.0 - math.cos(beta) ** 4)


def geodesic_profile(chi: float) -> float:
    """Variant I profile ``p(χ) = cos³ χ sin χ``. Lean: ``geodesicProfile``."""
    return math.cos(chi) ** 3 * math.sin(chi)


def geodesic_repulsion(c: float, l_u: float, r: float) -> float:
    """``a_(I)^r = (c² / L_U) cos³(r/L_U) sin(r/L_U)``.

    Lean: ``geodesicRepulsion``. Metres and seconds when ``c`` and ``L_U`` are.
    """
    if l_u == 0.0:
        raise ValueError("geodesic_repulsion requires L_U ≠ 0")
    return (c**2 / l_u) * geodesic_profile(r / l_u)


def geodesic_laplacian(l_u: float, r: float) -> float:
    """Spherical Laplacian of ``U = sinh²(r / (√2 L_U))``, in m⁻² if ``L_U`` is.

    Lean: the expression inside ``geodesic_laplacian_limit``.
    Tends to ``3 / L_U²`` as ``r → 0⁺``.
    """
    if l_u == 0.0:
        raise ValueError("geodesic_laplacian requires L_U ≠ 0")
    if r == 0.0:
        raise ValueError("geodesic_laplacian is the r → 0 limit at r = 0; pass r > 0")
    z = SQRT2 * (r / l_u)
    return (math.cosh(z) + 2.0 * math.sinh(z) / z) / l_u**2


def quad_global_u(l_u: float, r: float) -> float:
    """Variant II potential ``U = r² / (2 L_U²)``. Lean: ``quadGlobalU``."""
    if l_u == 0.0:
        raise ValueError("quad_global_u requires L_U ≠ 0")
    return r**2 / (2.0 * l_u**2)


def quad_global_beta(l_u: float, r: float) -> float:
    """``β = √2 arsinh(√U)`` on the quadratic background. Lean: ``quadGlobalBeta``."""
    return float(field_angle(quad_global_u(l_u, r)))


def quad_null_radius(l_u: float, n: int) -> float:
    """Variant II groove ``r_n^{null} = √(2 U((n+1/2)π)) L_U``.

    Lean: ``quadNullRadius``.
    """
    if l_u <= 0.0:
        raise ValueError("quad_null_radius requires L_U > 0")
    if n < 0:
        raise ValueError("quad_null_radius requires n ≥ 0")
    u = float(field_potential((n + 0.5) * math.pi))
    return math.sqrt(2.0 * u) * l_u


def quad_eq_radius(l_u: float, n: int) -> float:
    """Variant II shell ``r_n^{eq} = √(2 U((n+1)π)) L_U``. Lean: ``quadEqRadius``."""
    if l_u <= 0.0:
        raise ValueError("quad_eq_radius requires L_U > 0")
    if n < 0:
        raise ValueError("quad_eq_radius requires n ≥ 0")
    u = float(field_potential((n + 1.0) * math.pi))
    return math.sqrt(2.0 * u) * l_u


def torsion_null_radius(r_s: float, n: int) -> float:
    """Torsion-star barrier ``r_n^{null,TS} = r_s / (2 U((n+1/2)π))``.

    Lean: ``Continuation.nullRadius``.
    """
    if n < 0:
        raise ValueError("torsion_null_radius requires n ≥ 0")
    u = float(field_potential((n + 0.5) * math.pi))
    return r_s / (2.0 * u)


def net_accel_dst(gm: float, a_gal: float, c: float, l_u: float, r: float) -> float:
    """Exterior net acceleration: ``x coth x`` attraction plus linear repulsion.

    Lean: ``netAccelDST``. ``GM``, ``a_gal``, ``c``, ``L_U``, ``r`` share one unit system.
    """
    if gm <= 0.0 or a_gal <= 0.0 or r <= 0.0:
        raise ValueError("net_accel_dst requires GM > 0, a_gal > 0, r > 0")
    if l_u == 0.0:
        raise ValueError("net_accel_dst requires L_U ≠ 0")
    patch = math.sqrt(gm / a_gal)
    return -(gm / (r * patch)) * float(dual_coth(r / patch)) + (c**2 / l_u**2) * r


def rzg_dst_asym(gm: float, a_gal: float, c: float, l_u: float) -> float:
    """Asymptotic zero-gravity radius ``(GM a_gal)^{1/4} / (c / L_U)``.

    Lean: ``rzgDSTAsym``.
    """
    if gm <= 0.0 or a_gal <= 0.0 or c == 0.0 or l_u == 0.0:
        raise ValueError("rzg_dst_asym requires GM > 0, a_gal > 0, c ≠ 0, L_U ≠ 0")
    return (gm * a_gal) ** 0.25 / (c / l_u)


def rzg_newt(gm: float, c: float, l_u: float) -> float:
    """Newtonian zero-gravity radius ``(GM L_U² / c²)^{1/3}``. Lean: ``rzgNewt``."""
    if gm <= 0.0 or c == 0.0:
        raise ValueError("rzg_newt requires GM > 0 and c ≠ 0")
    return (gm * l_u**2 / c**2) ** (1.0 / 3.0)
