"""Cosmological repulsion: calibration, grooves, and the zero-gravity radius.

Lean: ``Gravity/CosmologicalRepulsion.lean``.
Paper: ``papers/dst-cosmological-repulsion.tex``.

``H_0``, ``Ω_Λ``, and ``a_gal`` are the paper's calibration inputs in
``data/cosmology.toml``. ``L_U = c / (√Ω_Λ H_0)`` is derived. ``c`` is CODATA.
Printed gigaparsec figures use the paper's rounding (relative tolerance ``1e-3``).
"""

from __future__ import annotations

import math

import sympy as sp

from calc.constants import gpc_m, load_codata, load_cosmology
from calc.core import field_omega
from calc.cosmology import (
    effective_potential,
    geodesic_laplacian,
    geodesic_profile,
    geodesic_repulsion,
    net_accel_dst,
    quad_eq_radius,
    quad_global_u,
    quad_null_radius,
    rzg_dst_asym,
    rzg_newt,
    torsion_null_radius,
)
from verify.tolerances import assert_abs_close, assert_rel_close

SQRT2 = math.sqrt(2.0)
# Paper prints ``L_U``, ``Λ_eff``, and ``c²/L_U`` to about four figures.
PAPER_ROUNDING = 1e-3


def test_l_u_and_lambda_eff_match_paper_calibration() -> None:
    """``L_U ≈ 5.119 Gpc``, ``Λ_eff ≈ 1.203×10^{-52} m^{-2}``,
    ``c²/L_U ≈ 5.690×10^{-10} m s^{-2}``.
    """
    c = load_codata().c_light
    cosmo = load_cosmology()
    l_u = cosmo.l_u(c)
    assert_rel_close(l_u / gpc_m(), 5.119, rel_tol=PAPER_ROUNDING)
    assert_rel_close(cosmo.lambda_eff(c), 1.203e-52, rel_tol=PAPER_ROUNDING)
    assert_rel_close(c**2 / l_u, 5.690e-10, rel_tol=PAPER_ROUNDING)


def test_variant_clocks_match_de_sitter_through_chi_squared() -> None:
    """Both variants match ``1 - χ²/2`` through ``O(χ²)``.

    Quartic excess over ``√(1 - χ²)`` is ``+χ⁴/6`` (Variant I, ``cos χ``)
    and ``+χ⁴/8`` (Variant II). Lean: ``deSitter_quartic_excess``.
    ``χ`` is dimensionless.
    """
    chi = sp.symbols("chi", real=True, nonnegative=True)
    series_i = sp.series(sp.cos(chi), chi, 0, 6).removeO()
    u = chi**2 / 2
    beta = sp.sqrt(2) * sp.asinh(sp.sqrt(u))
    series_ii = sp.series(sp.cos(beta), chi, 0, 6).removeO()
    de_sitter = sp.series(sp.sqrt(1 - chi**2), chi, 0, 6).removeO()
    assert sp.expand(series_i - (1 - chi**2 / 2 + chi**4 / 24)) == 0
    assert sp.expand(series_ii - (1 - chi**2 / 2 + chi**4 / 8)) == 0
    assert sp.expand(series_i - de_sitter - chi**4 / 6) == 0
    assert sp.expand(series_ii - de_sitter - chi**4 / 4) == 0

    chi_val = 1e-3
    omega_ii = float(field_omega(quad_global_u(1.0, chi_val)))
    assert abs(omega_ii - (1.0 - chi_val**2 / 2.0)) < 10.0 * chi_val**4


def test_variant_i_peaks_at_pi_over_6_and_reverses_past_the_groove() -> None:
    """``|cos³ χ sin χ| ≤ 3√3/16``, equality at ``χ = π/6``.

    The groove ``χ = π/2`` has zero acceleration and ``Φ_eff = -c²/4``.
    On ``(π/2, π)`` the acceleration is inward. Lengths are in metres.
    """
    peak = 3.0 * math.sqrt(3.0) / 16.0
    assert_abs_close(geodesic_profile(math.pi / 6.0), peak)
    for chi in (-1.0, 0.3, 1.0, 2.0, 4.0):
        assert abs(geodesic_profile(chi)) <= peak + 1e-15

    c = load_codata().c_light
    l_u = load_cosmology().l_u(c)
    assert_rel_close((math.pi / 6.0) * l_u / gpc_m(), 2.680, rel_tol=PAPER_ROUNDING)

    scale = c**2 / l_u
    groove = geodesic_repulsion(c, l_u, (math.pi / 2.0) * l_u)
    assert_abs_close(groove / scale, 0.0, abs_tol=1e-12)
    assert_rel_close(effective_potential(c, math.pi / 2.0), -(c**2) / 4.0)
    assert geodesic_repulsion(c, l_u, 2.0 * l_u) < 0.0
    assert_abs_close(geodesic_profile(math.pi), 0.0, abs_tol=1e-15)
    assert_abs_close(effective_potential(c, math.pi), 0.0, abs_tol=1e-8)


def test_variant_ii_null_radius_and_layer_order() -> None:
    """``n = 0`` groove ``r_0^{null}/L_U = √2 sinh(π/(2√2)) ≈ 1.914``,
    about ``9.80 Gpc``. The next null sits outside the equilibrium shell.
    """
    written = SQRT2 * math.sinh(math.pi / (2.0 * SQRT2))
    chi_null = quad_null_radius(1.0, 0)
    assert_rel_close(chi_null, written)
    assert_rel_close(chi_null, 1.91430, rel_tol=1e-5)

    c = load_codata().c_light
    l_u = load_cosmology().l_u(c)
    assert_rel_close(quad_null_radius(l_u, 0) / gpc_m(), 9.799, rel_tol=PAPER_ROUNDING)
    assert quad_null_radius(1.0, 0) < quad_eq_radius(1.0, 0) < quad_null_radius(1.0, 1)


def test_uv_ir_product_cancels_the_hyperbolic_factor() -> None:
    """``(r_n^{null,cosmo})² r_n^{null,TS} = r_s L_U²``.

    Lean: ``uv_ir_torsion_star_duality_invariant``. ``r_s`` and ``L_U`` are
    in the same length unit.
    """
    r_s = 2.5
    l_u = 4.0
    for n in (0, 1):
        product = quad_null_radius(l_u, n) ** 2 * torsion_null_radius(r_s, n)
        assert_rel_close(product, r_s * l_u**2)


def test_geodesic_laplacian_approaches_three_over_l_u_squared() -> None:
    """As ``r → 0⁺``, the Variant I Laplacian tends to ``3 / L_U²`` (m⁻²)."""
    l_u = 3.0
    lap = geodesic_laplacian(l_u, 1e-5 * l_u)
    assert_rel_close(lap, 3.0 / l_u**2, rel_tol=1e-8)


def test_zero_gravity_radius_scales_shallower_than_newtonian() -> None:
    """``r_ZG^{asym} ∝ M^{1/4}`` and ``r_ZG^{Newt} ∝ M^{1/3}``.

    At the asymptotic radius, ``coth > 1`` so the net acceleration is still
    attractive. ``GM``, ``a_gal``, ``c``, and ``L_U`` are set to 1 in one
    unit system (dimensionless ratios).
    """
    k = 8.0
    base = rzg_dst_asym(1.0, 1.0, 1.0, 1.0)
    scaled = rzg_dst_asym(k, 1.0, 1.0, 1.0)
    assert_rel_close(scaled / base, k**0.25)

    base_newt = rzg_newt(1.0, 1.0, 1.0)
    scaled_newt = rzg_newt(k, 1.0, 1.0)
    assert_rel_close(scaled_newt / base_newt, k ** (1.0 / 3.0))

    assert net_accel_dst(1.0, 1.0, 1.0, 1.0, base) < 0.0
