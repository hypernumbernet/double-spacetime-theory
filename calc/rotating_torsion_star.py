"""Rotating multilayer torsion star calculations in Double Spacetime Theory.

Positive algebraic sources:
``DoubleSpacetimeTheory/Gravity/RotatingTorsionStar.lean`` and
``DoubleSpacetimeTheory/Gravity/TorsionStar.lean``.

Provides dimensionless equatorial and 3D oblate spheroidal potentials,
time-reversal barrier radii, polar-axis barrier opening threshold,
equatorial ergoradii and spin windows, critical photon impact parameters
``b_±`` (prograde and retrograde) for coupling exponents ``k ∈ {0, 2, 3, 4}``,
and the exact Kerr black hole equatorial benchmark.
"""

from __future__ import annotations

import math
from dataclasses import dataclass

import numpy as np

from calc.core import SQRT2, field_angle, field_omega, field_potential

U_NULL: float = float(field_potential(math.pi / 2.0))
X_NULL_0: float = 1.0 / U_NULL
B_SCHWARZSCHILD: float = 3.0 * math.sqrt(3.0)


def bisect_root(
    fn,
    a: float,
    b: float,
    tol: float = 1e-14,
    maxiter: int = 200,
) -> float:
    """Find a root of ``fn`` on ``[a, b]`` via bisection."""
    fa = fn(a)
    fb = fn(b)
    if fa * fb > 0.0:
        raise ValueError(f"Root not bracketed: f({a})={fa}, f({b})={fb}")
    for _ in range(maxiter):
        mid = 0.5 * (a + b)
        fmid = fn(mid)
        if abs(b - a) < tol or fmid == 0.0:
            return mid
        if fa * fmid <= 0.0:
            b, fb = mid, fmid
        else:
            a, fa = mid, fmid
    return 0.5 * (a + b)


def minimize_bounded(
    fn,
    a: float,
    b: float,
    tol: float = 1e-13,
    maxiter: int = 200,
) -> tuple[float, float]:
    """Golden-section search for a unimodal minimum on ``[a, b]``."""
    gr = (math.sqrt(5.0) - 1.0) / 2.0
    c = b - gr * (b - a)
    d = a + gr * (b - a)
    fc = fn(c)
    fd = fn(d)
    for _ in range(maxiter):
        if abs(b - a) < tol:
            break
        if fc < fd:
            b, d, fd = d, c, fc
            c = b - gr * (b - a)
            fc = fn(c)
        else:
            a, c, fc = c, d, fd
            d = a + gr * (b - a)
            fd = fn(d)
    xm = 0.5 * (a + b)
    return xm, fn(xm)


def oblate_potential_3d(rho: float, z: float, chi: float) -> float:
    """Dimensionless 3D oblate spheroidal potential ``Re(1 / √(ρ² + (z - iχ)²))``.

    Evaluated via the principal branch (``Re ≥ 0``) using the oblate spheroidal
    coordinate ``r ≥ 0`` satisfying ``ρ²/(r² + χ²) + z²/r² = 1``.
    """
    if rho < 0.0 or chi < 0.0:
        raise ValueError("oblate_potential_3d requires rho >= 0 and chi >= 0")
    s = rho**2 + z**2 - chi**2
    r_sq = 0.5 * (s + math.sqrt(s**2 + 4.0 * chi**2 * z**2))
    r = math.sqrt(max(0.0, r_sq))
    if r == 0.0:
        return 0.0
    return r / (r**2 + chi**2 * (z**2 / r**2))


def oblate_equatorial_potential(x: float, chi: float) -> float:
    """Equatorial oblate spheroidal potential ``U(x, 0)``.

    Equals ``(x² - χ²)⁻¹/²`` for ``x > χ`` and ``0`` on the interior disk ``x ≤ χ``.
    Lean: ``oblateEqU``.
    """
    if chi < 0.0:
        raise ValueError("chi must be nonnegative")
    if x > chi:
        return 1.0 / math.sqrt(x**2 - chi**2)
    return 0.0


def oblate_polar_potential(z: float, chi: float) -> float:
    """Polar-axis oblate spheroidal potential ``U(0, z) = |z| / (z² + χ²)``.

    Lean: ``oblatePolarU``.
    """
    if chi < 0.0:
        raise ValueError("chi must be nonnegative")
    denom = z**2 + chi**2
    if denom == 0.0:
        return 0.0
    return abs(z) / denom


def equatorial_omega(x: float, chi: float) -> float:
    """Signed time factor ``Ω(x, 0) = cos(β(U(x, 0)))`` on the equatorial plane."""
    return float(field_omega(oblate_equatorial_potential(x, chi)))


def rotating_null_radius(chi: float) -> float:
    """Outermost equatorial time-reversal barrier ``x_null(χ) = √(χ² + x_null(0)²)``.

    Lean: ``rotatingNullRadius``.
    """
    if chi < 0.0:
        raise ValueError("chi must be nonnegative")
    return math.sqrt(chi**2 + X_NULL_0**2)


def polar_opening_spin() -> float:
    """Critical spin ``χ_open = x_null(0) / 2`` above which ``Ω(0, z) > 0`` everywhere
    along the polar axis."""
    return 0.5 * X_NULL_0


def k2_ergoregion_spin_window() -> tuple[float, float]:
    """Exact spin interval ``(χ_min, χ_max) = 1 ∓ √(1 - x_null(0)²)`` where the
    ``k = 2`` ergoradius ``√(2χ)`` lies outside ``x_null(χ)``.

    Lean: ``ergoregion_k2_spin_window``.
    """
    rad = math.sqrt(1.0 - X_NULL_0**2)
    return (1.0 - rad, 1.0 + rad)


@dataclass(frozen=True)
class StaticPhotonSphere:
    beta0: float
    omega0: float
    x0: float
    b0: float


def static_photon_sphere() -> StaticPhotonSphere:
    """Solve ``tan β₀ · tanh(β₀ / √2) = 1 / √2`` for the static DST photon sphere."""
    beta0 = bisect_root(
        lambda b: math.tan(b) * math.tanh(b / SQRT2) - 1.0 / SQRT2,
        0.1,
        1.5,
    )
    omega0 = math.cos(beta0)
    u0 = float(field_potential(beta0))
    x0 = 1.0 / u0
    b0 = x0 / (omega0**2)
    return StaticPhotonSphere(beta0=beta0, omega0=omega0, x0=x0, b0=b0)


def first_order_shadow_slope(k: int) -> float:
    """Exact first-order equatorial shadow shift coefficient ``2 Ω₀^(k - 4) / x₀``.

    Lean: ``first_order_equatorial_shadow_shift``.
    """
    s = static_photon_sphere()
    return 2.0 * (s.omega0 ** (k - 4)) / s.x0


def equatorial_ergoradius(chi: float, k: int) -> float | None:
    """Exterior positive-time equatorial ergoradius ``x_ergo > x_null(χ)``, or ``None``."""
    if chi <= 0.0:
        return None
    x_null = rotating_null_radius(chi)
    if k == 2:
        xe = math.sqrt(2.0 * chi)
        return xe if xe > x_null else None
    if k >= 3:
        return None

    def f_ergo(x: float) -> float:
        om = equatorial_omega(x, chi)
        return (2.0 * chi / x**2) - (om ** (2 - k))

    xs = np.geomspace(x_null + 1e-9, max(50.0, 20.0 * chi + 10.0), 30000)
    vals = [f_ergo(float(xv)) for xv in xs]
    pos_idx = [i for i, v in enumerate(vals) if v > 0.0]
    if not pos_idx:
        return None
    i0 = pos_idx[-1]
    return bisect_root(f_ergo, float(xs[i0]), float(xs[i0 + 1]))


def k_ge_3_max_ergoregion_indicator(chi: float, k: int = 3) -> float:
    """Maximum of ``(2χ / x²) Ω(x)^(k - 2)`` over ``x > x_null(χ)``."""
    if k < 3:
        raise ValueError("Expected k >= 3")
    if chi <= 0.0:
        return 0.0
    x_null = rotating_null_radius(chi)
    x_hi = max(25.0, 12.0 * chi + 5.0)
    xs = np.geomspace(x_null + 1e-9, x_hi, 12000)
    vals = [
        (2.0 * chi / float(xv) ** 2) * (equatorial_omega(float(xv), chi) ** (k - 2))
        for xv in xs
    ]
    i_max = int(np.argmax(vals))
    a_br = float(xs[max(0, i_max - 2)])
    b_br = float(xs[min(len(xs) - 1, i_max + 2)])
    _, neg_max = minimize_bounded(
        lambda x: -((2.0 * chi / x**2) * (equatorial_omega(x, chi) ** (k - 2))),
        a_br,
        b_br,
    )
    return -neg_max


def global_sup_k3_indicator() -> tuple[float, float, float]:
    """Exact global supremum ``sup_{β ∈ [0, π/2]} sinh²(β / √2) cos β`` for ``k = 3``.

    Returns ``(beta_star, chi_star, sup_value)`` where ``tan β* tanh(β*/√2) = √2``.
    """
    beta_star = bisect_root(
        lambda b: math.tan(b) * math.tanh(b / SQRT2) - SQRT2,
        0.5,
        1.5,
    )
    u_star = float(field_potential(beta_star))
    val_star = u_star * math.cos(beta_star)
    return (beta_star, 1.0 / u_star, val_star)


def impact_parameter_profile(x: float, chi: float, k: int, sign: int) -> float:
    """Equatorial circular-orbit impact parameter ``b_±(x)`` (``sign = +1`` prograde, ``-1`` retrograde)."""
    if sign not in (1, -1):
        raise ValueError("sign must be +1 or -1")
    om = equatorial_omega(x, chi)
    denom = om**2 + sign * (2.0 * chi / x**2) * (om**k)
    if denom <= 0.0:
        return math.inf
    return x / denom


@dataclass(frozen=True)
class EquatorialShadowResult:
    chi: float
    k: int
    x_null: float
    x_ergo: float | None
    x_pro: float
    b_pro: float
    prograde_collapsed: bool
    x_retro: float
    b_retro: float
    b_mean: float
    delta_b: float
    delta_schw: float


def solve_equatorial_shadow(chi: float, k: int) -> EquatorialShadowResult:
    """Compute non-perturbative equatorial ergoradius and critical photon orbits."""
    x_null = rotating_null_radius(chi)
    x_ergo = equatorial_ergoradius(chi, k)

    def _find_min(sign: int, x_lo: float) -> tuple[float, float, bool]:
        x_hi = max(50.0, 20.0 * chi + 20.0)
        xs = np.geomspace(x_lo, x_hi, 12000)
        bs = [impact_parameter_profile(float(xv), chi, k, sign) for xv in xs]
        # Locate outermost interior local minimum (exterior unstable photon sphere).
        local_mins = [
            i for i in range(1, len(bs) - 1) if bs[i] < bs[i - 1] and bs[i] < bs[i + 1]
        ]
        if not local_mins:
            # No exterior circular photon orbit exists; falls back to barrier x_lo.
            return x_lo, bs[0], True
        idx = local_mins[-1]
        a_br = float(xs[max(0, idx - 2)])
        b_br = float(xs[min(len(xs) - 1, idx + 2)])
        xm, bm = minimize_bounded(
            lambda x: impact_parameter_profile(x, chi, k, sign),
            a_br,
            b_br,
        )
        return xm, bm, False

    x_pro, b_pro, collapsed = _find_min(+1, x_null + 1e-11)
    x_lo_retro = (x_ergo + 1e-11) if x_ergo is not None else (x_null + 1e-11)
    x_retro, b_retro, _ = _find_min(-1, x_lo_retro)

    b_mean = 0.5 * (b_pro + b_retro)
    delta_b = b_retro - b_pro
    delta_schw = (b_mean - B_SCHWARZSCHILD) / B_SCHWARZSCHILD
    return EquatorialShadowResult(
        chi=chi,
        k=k,
        x_null=x_null,
        x_ergo=x_ergo,
        x_pro=x_pro,
        b_pro=b_pro,
        prograde_collapsed=collapsed,
        x_retro=x_retro,
        b_retro=b_retro,
        b_mean=b_mean,
        delta_b=delta_b,
        delta_schw=delta_schw,
    )


def kerr_equatorial_shadow(chi: float) -> tuple[float, float, float, float, float, float]:
    """Exact Kerr equatorial benchmark ``(x_+, b_+, x_-, b_-, b_mean, delta_schw)`` for ``0 ≤ χ ≤ 1``."""
    if chi < 0.0 or chi > 1.0:
        raise ValueError("Kerr black hole requires 0 <= chi <= 1")
    if chi == 0.0:
        rp, bp, rm, bm = 3.0, B_SCHWARZSCHILD, 3.0, B_SCHWARZSCHILD
    elif chi == 1.0:
        rp, bp, rm, bm = 1.0, 2.0, 4.0, 7.0
    else:
        rp = 2.0 * (1.0 + math.cos((2.0 / 3.0) * math.acos(-chi)))
        rm = 2.0 * (1.0 + math.cos((2.0 / 3.0) * math.acos(chi)))
        bp = -(rp**3 - 3.0 * rp**2 + chi**2 * rp + chi**2) / (chi * (rp - 1.0))
        bm = (rm**3 - 3.0 * rm**2 + chi**2 * rm + chi**2) / (chi * (rm - 1.0))
    b_mean = 0.5 * (bp + bm)
    delta_schw = (b_mean - B_SCHWARZSCHILD) / B_SCHWARZSCHILD
    return (rp, bp, rm, bm, b_mean, delta_schw)
