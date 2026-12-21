"""Verification suite for ``papers/dst-rotating-torsion-stars.tex``.

Cross-checks the algebraic identities, weak-field 2PN expansions, first-order
envelope shadow shift, ergoregion bifurcation, polar-axis barrier opening,
Dirac gravitomagnetic couplings, and non-perturbative high-spin numerical
table against the Lean positive source
``DoubleSpacetimeTheory/Gravity/RotatingTorsionStar.lean``.
"""

from __future__ import annotations

import math

import numpy as np
import pytest
import sympy as sp

from calc.core import SQRT2, field_omega, field_potential
from calc.rotating_torsion_star import (
    B_SCHWARZSCHILD,
    U_NULL,
    X_NULL_0,
    equatorial_ergoradius,
    equatorial_omega,
    first_order_shadow_slope,
    global_sup_k3_indicator,
    k2_ergoregion_spin_window,
    k_ge_3_max_ergoregion_indicator,
    kerr_equatorial_shadow,
    oblate_equatorial_potential,
    oblate_polar_potential,
    oblate_potential_3d,
    polar_opening_spin,
    rotating_null_radius,
    solve_equatorial_shadow,
    static_photon_sphere,
)
from verify.tolerances import assert_abs_close, assert_rel_close


def test_oblate_potential_laplace_and_polar_axis() -> None:
    """``1 / √(ρ² + (z - i a)²)`` is harmonic and its real part on ``ρ = 0`` is ``|z|/(z² + a²)``."""
    rho, z, a = sp.symbols("rho z a", real=True, positive=True)
    f = 1 / sp.sqrt(rho**2 + (z - sp.I * a) ** 2)
    lap = sp.simplify(sp.diff(f, rho, 2) + (1 / rho) * sp.diff(f, rho) + sp.diff(f, z, 2))
    assert lap == 0

    # Complex real part matches oblate_potential_3d and polar/equatorial slices.
    for rho_v, z_v, chi_v in [
        (2.0, 0.0, 1.0),
        (0.5, 0.0, 1.0),
        (0.0, 0.5, 1.0),
        (0.0, 1.0, 1.0),
        (0.0, 2.0, 1.0),
        (1.5, 1.2, 0.9),
    ]:
        w = complex(rho_v**2 + (z_v - 1j * chi_v) ** 2)
        sq = np.sqrt(w)
        if sq.real < 0:
            sq = -sq
        re_val = (1.0 / sq).real if abs(sq) > 0 else 0.0
        assert_abs_close(oblate_potential_3d(rho_v, z_v, chi_v), re_val, abs_tol=1e-13)

    # Polar axis ceiling 1 / (2 chi) attained at |z| = chi, and continuity at origin.
    assert oblate_polar_potential(0.0, 1.0) == 0.0
    for chi_v in (0.5, 0.9, 1.0, 1.2):
        assert_abs_close(oblate_polar_potential(chi_v, chi_v), 1.0 / (2.0 * chi_v), abs_tol=1e-14)
        for z_v in (0.0, 0.2, 0.7, 1.5, 4.0):
            assert oblate_polar_potential(z_v, chi_v) <= 1.0 / (2.0 * chi_v) + 1e-15


def test_polar_axis_barrier_opening_threshold() -> None:
    """For ``χ > x_null(0) / 2 ≈ 0.27289``, the entire polar axis remains strictly positive-time."""
    chi_open = polar_opening_spin()
    assert_abs_close(chi_open, 0.2728860980, abs_tol=1e-7)
    # Below threshold: polar axis reaches negative-time layers near |z| = chi.
    assert float(field_omega(oblate_polar_potential(0.20, 0.20))) < 0.0
    # Above threshold: polar axis stays strictly in Ω > 0 everywhere.
    for chi_v in (0.28, 0.5, 0.9, 1.0, 1.2):
        for z_v in (0.0, 0.1 * chi_v, chi_v, 3.0 * chi_v):
            u = oblate_polar_potential(z_v, chi_v)
            assert u < U_NULL
            assert float(field_omega(u)) > 0.0


def test_static_benchmark_and_first_order_envelope_shift() -> None:
    """Static DST photon sphere and exact first-order shadow slopes ``2 Ω₀^(k-4) / x₀``."""
    s = static_photon_sphere()
    assert_abs_close(U_NULL, 1.8322662960, abs_tol=1e-7)
    assert_abs_close(X_NULL_0, 0.5457721960, abs_tol=1e-7)
    assert_abs_close(s.beta0, 0.8991963657, abs_tol=1e-7)
    assert_abs_close(s.omega0, 0.6222392758, abs_tol=1e-7)
    assert_abs_close(s.x0, 2.1655331731, abs_tol=1e-7)
    assert_abs_close(s.b0, 5.5930667216, abs_tol=1e-7)

    expected_slopes = {0: 6.160777, 2: 2.385340, 3: 1.484252, 4: 0.923560}
    chi_eps = 1e-5
    for k, exp_slope in expected_slopes.items():
        slope = first_order_shadow_slope(k)
        assert_abs_close(slope, exp_slope, abs_tol=1e-5)
        res = solve_equatorial_shadow(chi_eps, k)
        assert_rel_close((s.b0 - res.b_pro) / chi_eps, slope, rel_tol=1e-3)
        assert_rel_close((res.b_retro - s.b0) / chi_eps, slope, rel_tol=1e-3)


def test_k2_ergoregion_bounded_spin_window() -> None:
    """``k = 2`` positive-time ergoregion exists iff ``0.16207 < χ < 1.83793``."""
    chi_lo, chi_hi = k2_ergoregion_spin_window()
    assert_abs_close(chi_lo, 0.162066, abs_tol=1e-5)
    assert_abs_close(chi_hi, 1.837934, abs_tol=1e-5)
    assert equatorial_ergoradius(0.15, 2) is None
    assert equatorial_ergoradius(0.5, 2) == pytest.approx(1.0)
    assert equatorial_ergoradius(1.0, 2) == pytest.approx(math.sqrt(2.0))
    assert equatorial_ergoradius(1.2, 2) == pytest.approx(math.sqrt(2.4))
    assert equatorial_ergoradius(1.85, 2) is None


def test_k3_and_k4_universal_absence_of_positive_time_ergoregion() -> None:
    """Global AM–GM bound ``(2χ/x²) Ω^(k-2) ≤ U Ω ≤ 0.33554 < 1`` for all ``χ > 0``, ``k ≥ 3``."""
    beta_star, chi_star, sup_val = global_sup_k3_indicator()
    assert_abs_close(beta_star, 1.131727, abs_tol=1e-5)
    assert_abs_close(chi_star, 1.266897, abs_tol=1e-5)
    assert_abs_close(sup_val, 0.335542, abs_tol=1e-5)
    assert sup_val < 1.0

    expected_k3 = {0.5: 0.255405, 0.9: 0.323577, 1.0: 0.329812, 1.2: 0.335244}
    for chi_v, exp_max in expected_k3.items():
        val = k_ge_3_max_ergoregion_indicator(chi_v, k=3)
        assert_abs_close(val, exp_max, abs_tol=1e-5)
        assert val <= sup_val + 1e-12
        assert equatorial_ergoradius(chi_v, 3) is None

    for chi_v in (0.5, 1.0, 1.2, 2.0, 5.0):
        assert k_ge_3_max_ergoregion_indicator(chi_v, k=4) < 0.18
        assert equatorial_ergoradius(chi_v, 4) is None


def test_k0_prograde_collapse_threshold() -> None:
    """For ``k = 0``, the exterior prograde minimum annihilates near ``χ ≈ 0.05285``."""
    assert not solve_equatorial_shadow(0.05, 0).prograde_collapsed
    assert solve_equatorial_shadow(0.06, 0).prograde_collapsed
    for chi_v in (0.5, 0.9, 1.0, 1.2):
        res = solve_equatorial_shadow(chi_v, 0)
        assert res.prograde_collapsed
        # At the barrier Ω = 0, b_+(x_null) = x_null^3 / (2 chi).
        assert_rel_close(res.b_pro, res.x_null**3 / (2.0 * chi_v), rel_tol=1e-4)


def test_high_spin_table_matches_paper_benchmarks() -> None:
    """Verify every row of the high-spin equatorial shadow table (Kerr and DST k=0, 2, 3, 4)."""
    # Kerr benchmarks
    kerr_expected = [
        (0.0, 3.000, 5.196, 3.000, 5.196, 5.196, 0.00),
        (0.5, 2.347, 4.096, 3.532, 6.138, 5.117, -1.52),
        (0.9, 1.558, 2.844, 3.910, 6.832, 4.838, -6.89),
        (1.0, 1.000, 2.000, 4.000, 7.000, 4.500, -13.40),
    ]
    for chi_v, xp, bp, xm, bm, bbar, d_pct in kerr_expected:
        rp, bp_c, rm, bm_c, bmean_c, d_c = kerr_equatorial_shadow(chi_v)
        assert_abs_close(rp, xp, abs_tol=1e-3)
        assert_abs_close(bp_c, bp, abs_tol=1e-3)
        assert_abs_close(rm, xm, abs_tol=1e-3)
        assert_abs_close(bm_c, bm, abs_tol=1e-3)
        assert_abs_close(bmean_c, bbar, abs_tol=1e-3)
        assert_abs_close(100.0 * d_c, d_pct, abs_tol=0.02)

    # DST benchmarks
    dst_expected = [
        # (k, chi, x_null, x_ergo, x+, b+, x-, b-, bbar, delta_pct)
        (0, 0.5, 0.740, 1.817, 0.740, 0.406, 3.594, 7.343, 3.874, -25.44),
        (0, 0.9, 1.053, 2.226, 1.053, 0.648, 4.252, 8.237, 4.442, -14.51),
        (0, 1.0, 1.139, 2.315, 1.139, 0.739, 4.396, 8.434, 4.587, -11.73),
        (0, 1.2, 1.318, 2.484, 1.318, 0.955, 4.668, 8.809, 4.882, -6.05),
        (2, 0.5, 0.740, 1.000, 1.740, 4.594, 2.950, 6.701, 5.647, 8.68),
        (2, 0.9, 1.053, 1.342, 1.966, 4.421, 3.498, 7.461, 5.941, 14.33),
        (2, 1.0, 1.139, 1.414, 2.052, 4.443, 3.625, 7.637, 6.040, 16.24),
        (2, 1.2, 1.318, 1.549, 2.239, 4.532, 3.870, 7.978, 6.255, 20.37),
        (3, 0.5, 0.740, None, 2.050, 5.074, 2.672, 6.416, 5.745, 10.57),
        (3, 0.9, 1.053, None, 2.268, 5.026, 3.136, 7.086, 6.056, 16.55),
        (3, 1.0, 1.139, None, 2.346, 5.053, 3.251, 7.248, 6.151, 18.37),
        (3, 1.2, 1.318, None, 2.516, 5.140, 3.477, 7.567, 6.353, 22.27),
        (4, 0.5, 0.740, None, 2.199, 5.323, 2.472, 6.185, 5.754, 10.74),
        (4, 0.9, 1.053, None, 2.439, 5.367, 2.844, 6.754, 6.061, 16.64),
        (4, 1.0, 1.139, None, 2.516, 5.406, 2.943, 6.900, 6.153, 18.41),
        (4, 1.2, 1.318, None, 2.684, 5.507, 3.147, 7.191, 6.349, 22.19),
    ]
    for k, chi_v, xn, xe, xp, bp, xm, bm, bbar, d_pct in dst_expected:
        res = solve_equatorial_shadow(chi_v, k)
        assert_abs_close(res.x_null, xn, abs_tol=1e-3)
        if xe is None:
            assert res.x_ergo is None
        else:
            assert res.x_ergo is not None
            assert_abs_close(res.x_ergo, xe, abs_tol=1e-3)
        assert_abs_close(res.x_pro, xp, abs_tol=1e-3)
        assert_abs_close(res.b_pro, bp, abs_tol=1e-3)
        assert_abs_close(res.x_retro, xm, abs_tol=1e-3)
        assert_abs_close(res.b_retro, bm, abs_tol=1e-3)
        assert_abs_close(res.b_mean, bbar, abs_tol=1e-3)
        assert_abs_close(100.0 * res.delta_schw, d_pct, abs_tol=0.02)


def test_k2_small_spin_dip_vs_k3_k4_strict_monotonicity() -> None:
    """``k = 2`` exhibits a tiny ``-0.05%`` dip around ``χ ≈ 0.20`` before expanding,
    whereas ``k = 3`` and ``k = 4`` expand strictly monotonically for all ``χ ≥ 0``."""
    s = static_photon_sphere()
    b_k2_020 = solve_equatorial_shadow(0.20, 2).b_mean
    b_k2_030 = solve_equatorial_shadow(0.30, 2).b_mean
    assert b_k2_020 < s.b0
    assert (s.b0 - b_k2_020) / s.b0 < 6e-4
    assert b_k2_030 > s.b0

    for k in (3, 4):
        vals = [solve_equatorial_shadow(float(c), k).b_mean for c in np.linspace(0.0, 1.2, 25)]
        assert all(vals[i + 1] > vals[i] for i in range(len(vals) - 1))


def test_dirac_minimal_gauge_dispersion_powers() -> None:
    """Symbolic verification: coordinate-energy substitution yields ``k = 4``,
    local-energy substitution yields ``k = 3``."""
    E, Om, c, p, m, Ag = sp.symbols("E Omega c p m A_g", real=True, positive=True)
    e0 = Om * sp.sqrt(Om**2 * c**2 * p**2 + m**2 * c**4)
    # Coordinate-energy substitution: E^2 = Om^4 (c p - E A_g)^2 + m^2 c^4 Om^2
    sol4 = sp.solve(sp.Eq(E**2, Om**4 * (c * p - E * Ag) ** 2 + m**2 * c**4 * Om**2), E)
    pos4 = [s for s in sol4 if sp.simplify(s.subs(Ag, 0) - e0) == 0]
    assert len(pos4) == 1
    assert sp.simplify(sp.diff(pos4[0], Ag).subs(Ag, 0)) == -(Om**4) * c * p

    # Local-energy substitution: E^2 = Om^4 (c p - (E/Om) A_g)^2 + m^2 c^4 Om^2
    sol3 = sp.solve(sp.Eq(E**2, Om**4 * (c * p - (E / Om) * Ag) ** 2 + m**2 * c**4 * Om**2), E)
    pos3 = [s for s in sol3 if sp.simplify(s.subs(Ag, 0) - e0) == 0]
    assert len(pos3) == 1
    assert sp.simplify(sp.diff(pos3[0], Ag).subs(Ag, 0)) == -(Om**3) * c * p


def test_2pn_optical_index_and_clock_coefficients() -> None:
    """Exact 2PN coefficients: DST ``n(U)`` has ``U²`` coeff ``2`` (vs ``7/4`` in GR),
    and DST clock factor ``Ω(U)`` has ``U³`` coeff ``-3/10`` (vs ``-1/4`` in GR)."""
    U = sp.symbols("U", real=True, positive=True)
    om_ser = sp.series(sp.cos(sp.sqrt(2) * sp.asinh(sp.sqrt(U))), U, 0, 4).removeO()
    n_dst = sp.series(1 / sp.cos(sp.sqrt(2) * sp.asinh(sp.sqrt(U))) ** 2, U, 0, 4).removeO()
    clock_gr = sp.series((1 - U / 2) / (1 + U / 2), U, 0, 4).removeO()
    n_gr = sp.series((1 + U / 2) ** 3 / (1 - U / 2), U, 0, 4).removeO()

    assert om_ser.coeff(U, 3) == sp.Rational(-3, 10)
    assert clock_gr.coeff(U, 3) == sp.Rational(-1, 4)
    assert n_dst.coeff(U, 2) == 2
    assert n_gr.coeff(U, 2) == sp.Rational(7, 4)
