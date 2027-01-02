"""Verification suite for ``papers/dst-finite-layer-torsion-stars.tex``.

Cross-checks every theorem, symbolic identity, numerical table row, and
dynamical simulation in ``papers/dst-finite-layer-torsion-stars.tex`` against
the Lean positive source ``DoubleSpacetimeTheory/Gravity/FiniteLayerTorsionStar.lean``:

1. Section 2: Exponential layer-boundary scaling, strict per-layer potential and
   uniform-sphere density lower bounds, layer force-vs-time sign classification,
   even-odd cubic-flattening modulation peak alternation, and Table 1.
2. Section 3: Exact mass-shell Hamiltonian equations (including negative-time
   ``Omega < 0`` layers), Bound-State Layer-2 Confinement Theorem, exact rest-infall
   turning point ``beta_turn = pi - beta_0``, canonical ``sigma_E = +1`` velocity
   reversal, and 1D cold self-gravitating shell collapse on both ``sigma_E`` and
   ``sigma_H`` branches (Table 2).
3. Section 4: Shape-independent bathtub rearrangement upper bound verified
   against non-uniform density profiles, exact nuclear-saturation static table
   (Table 3), and fixed-density layer threshold masses (28x per layer).
4. Section 5: Exact point-mass boundary radii and shell thicknesses, strict
   core-resolution and shell-thickness logarithmic ceilings (Table 4).
"""

from __future__ import annotations

import math

import numpy as np
import sympy as sp

from calc.constants import load_codata
from calc.core import SQRT2, field_omega, field_potential, kappa
from calc.finite_layer_torsion_star import (
    DENSITY_LAYER_RATIO_ASYMP,
    KAPPA_TWO_LAYER_DECAY_ASYMP,
    LOG_LAYER_SLOPE,
    MASS_LAYER_RATIO_ASYMP,
    POTENTIAL_LAYER_RATIO_ASYMP,
    U_BOUNDARY_1,
    U_BOUNDARY_2,
    bound_state_turning_point,
    layer_boundary_u,
    layer_force_kind,
    layer_kappa_peak,
    layer_of_u,
    layer_scaling_table,
    layer_threshold_mass_solar,
    layer_time_sign,
    point_layer_radius,
    point_layer_thickness,
    run_cold_dst_collapse,
    run_cold_dst_collapse_batch,
    static_saturation_table,
    turbulence_mixing_table,
    uniform_center_potential,
)
from calc.mhd_pulsar import R0_OVER_LG, reference_star
from calc.supernova import RHO_NUC_SAT, nuclear_gravitational_crossing_masses
from verify.tolerances import assert_abs_close, assert_rel_close


def test_section2_layer_scaling_ratios_and_sign_classification() -> None:
    """Verify exact asymptotic constants, strict finite-k bounds, sign parity, and Table 1."""
    assert_abs_close(POTENTIAL_LAYER_RATIO_ASYMP, 9.22061271, abs_tol=1e-6)
    assert_abs_close(DENSITY_LAYER_RATIO_ASYMP, 783.93361, abs_tol=1e-4)
    assert_abs_close(MASS_LAYER_RATIO_ASYMP, 27.998814, abs_tol=1e-5)
    assert_abs_close(KAPPA_TWO_LAYER_DECAY_ASYMP, 0.01176197, abs_tol=1e-6)
    assert_abs_close(LOG_LAYER_SLOPE, 0.45015816, abs_tol=1e-6)

    # First-step exact identity: U_2 / U_1 = 4 cosh^2(pi / (2 sqrt(2)))
    assert_abs_close(
        U_BOUNDARY_2 / U_BOUNDARY_1,
        4.0 * math.cosh(math.pi / (2.0 * SQRT2)) ** 2,
        abs_tol=1e-12,
    )
    assert_abs_close(U_BOUNDARY_2 / U_BOUNDARY_1, 11.32906518, abs_tol=1e-6)

    rows = layer_scaling_table(max_layer=10)
    assert len(rows) == 10

    # Check strict exponential lower bounds for every k >= 1 (Lean: layerBoundaryU_ratio_gt_exp)
    for k in range(1, 12):
        ratio = layer_boundary_u(k + 1) / layer_boundary_u(k)
        assert ratio > POTENTIAL_LAYER_RATIO_ASYMP
        assert ratio**3 > DENSITY_LAYER_RATIO_ASYMP

    # Check complete force parity vs signed-time parity across Layers 1..10
    expected_time_signs = [1, -1, -1, 1, 1, -1, -1, 1, 1, -1]
    for row, exp_sgn in zip(rows, expected_time_signs):
        k = row.layer
        mid_beta = (k - 0.5) * 0.5 * math.pi
        kap_mid = float(kappa(mid_beta))
        om_mid = math.cos(mid_beta)
        if k % 2 == 1:
            assert row.force_kind == "attractive"
            assert kap_mid > 0.0
        else:
            assert row.force_kind == "repulsive"
            assert kap_mid < 0.0
        assert row.time_sign == exp_sgn
        assert om_mid * exp_sgn > 0.0

    # Check Table 1 benchmarks (Layers 1..10)
    expected_table1 = [
        # (layer, u_min, abs_kappa_max, r_over_lg, rho_over_rho2)
        (1, 0.0, 1.000, None, None),
        (2, 1.8323, 2.5841e-2, 0.8187, 1.000),
        (3, 20.758, 5.7776e-3, 7.226e-2, 1.454e3),
        (4, 195.48, 3.0363e-4, 7.673e-3, 1.214e6),
        (5, 1.8066e3, 6.7953e-5, 8.303e-4, 9.585e8),
        (6, 1.6662e4, 3.5713e-6, 9.003e-5, 7.520e11),
        (7, 1.5364e5, 7.9926e-7, 9.763e-6, 5.896e14),
        (8, 1.4166e6, 4.2005e-8, 1.059e-6, 4.622e17),
        (9, 1.3062e7, 9.4009e-9, 1.148e-7, 3.623e20),
        (10, 1.2044e8, 4.9407e-10, 1.245e-8, 2.840e23),
    ]
    for row, (k, u_exp, k_exp, r_exp, rho_exp) in zip(rows, expected_table1):
        assert row.layer == k
        if u_exp == 0.0:
            assert row.u_min == 0.0
        else:
            assert_rel_close(row.u_min, u_exp, rel_tol=1e-3)
        assert_rel_close(row.abs_kappa_max, k_exp, rel_tol=1e-3)
        if r_exp is None:
            assert row.r_over_lg is None and row.rho_over_rho2 is None
        else:
            assert row.r_over_lg is not None and row.rho_over_rho2 is not None
            assert_rel_close(row.r_over_lg, r_exp, rel_tol=1e-3)
            assert_rel_close(row.rho_over_rho2, rho_exp, rel_tol=1e-3)

    # Even-odd cubic-flattening alternation:
    # repulsive -> attractive drop ~0.2238, attractive -> repulsive drop ~0.05255;
    # two-layer product strictly < exp(-sqrt(2) pi) ≈ 0.011762
    for idx in range(2, len(rows) - 1):
        r_curr = rows[idx]
        r_next = rows[idx + 1]
        assert r_curr.kappa_step_ratio is not None
        assert r_next.kappa_step_ratio is not None
        two_step = r_curr.kappa_step_ratio * r_next.kappa_step_ratio
        assert two_step < KAPPA_TWO_LAYER_DECAY_ASYMP
        assert_rel_close(two_step, KAPPA_TWO_LAYER_DECAY_ASYMP, rel_tol=2e-3)
    assert_rel_close(rows[2].kappa_step_ratio, 0.2236, rel_tol=2e-3)
    assert_rel_close(rows[3].kappa_step_ratio, 0.05255, rel_tol=2e-3)


def test_section3_symbolic_hamiltonian_and_bound_state_confinement() -> None:
    """Symbolic verification of Hamilton's equations (including Omega < 0) and Layer-2 confinement."""
    Om, p, m, c, dOm = sp.symbols("Omega p m c dOmega", real=True)
    m_pos, c_pos = sp.symbols("m_pos c_pos", real=True, positive=True)

    # Canonical sigma_E = +1 Hamiltonian: H = Omega * sqrt(Omega^2 c^2 p^2 + m^2 c^4)
    H = Om * sp.sqrt(Om**2 * c_pos**2 * p**2 + m_pos**2 * c_pos**4)
    v_expr = sp.simplify(sp.diff(H, p))
    dp_expr = sp.simplify(-sp.diff(H, Om) * dOm)

    expected_v = Om**3 * c_pos**2 * p / sp.sqrt(Om**2 * c_pos**2 * p**2 + m_pos**2 * c_pos**4)
    expected_dp = -(2 * Om**2 * c_pos**2 * p**2 + m_pos**2 * c_pos**4) / sp.sqrt(
        Om**2 * c_pos**2 * p**2 + m_pos**2 * c_pos**4
    ) * dOm
    assert sp.simplify(v_expr - expected_v) == 0
    assert sp.simplify(dp_expr - expected_dp) == 0

    # At rest (p = 0), dv/dt = (dv/dp)|_{p=0} * (dp/dt)|_{p=0} = -Omega^3 c^2 dOmega/dr
    # Valid for BOTH Omega > 0 and Omega < 0!
    dv_dp_0 = sp.simplify(sp.diff(v_expr, p).subs(p, 0))
    dp_dt_0 = sp.simplify(dp_expr.subs(p, 0))
    assert sp.simplify(dv_dp_0 * dp_dt_0 - (-(Om**3) * c_pos**2 * dOm)) == 0

    # Negative-time evaluation (Omega = -0.3 < 0, inward momentum p = -2 < 0 -> v > 0 outward)
    v_neg = float(v_expr.subs({Om: -0.3, p: -2.0, m_pos: 1.0, c_pos: 1.0}))
    assert v_neg > 0.0
    assert abs(v_neg) < 0.3**2

    # Exact rest-infall turning point on conserved-H branch: beta_turn = pi - beta_0 < pi
    for beta0 in (0.05, 0.25, 0.5, 1.0, 1.5):
        b_turn, u_turn = bound_state_turning_point(beta0)
        assert 0.5 * math.pi < b_turn < math.pi
        assert_abs_close(abs(math.cos(b_turn)), math.cos(beta0), abs_tol=1e-14)
        assert U_BOUNDARY_1 < u_turn < U_BOUNDARY_2
        assert layer_of_u(u_turn) == 2


def test_section3_cold_collapse_both_branches_table2() -> None:
    """Verify 1D zero-turbulence, pressureless DST collapse on both sigma_E and sigma_H branches."""
    # Canonical sigma_E = +1 branch at t_max = 40, dt = 0.002 (Table 2A short-time benchmark)
    cases_short = [
        ("uniform", 0.0, 1.48, 1, 1.48, 1, 5399),
        ("plummer", 0.0, 2.11, 2, 2.08, 2, 340),
        ("isothermal", 0.0, 2.18, 2, 2.05, 2, 0),
        ("plummer", -2.0, 2.15, 2, 2.01, 2, 5300),
        ("plummer", -5.0, 2.17, 2, 1.98, 2, 6188),
    ]
    short_results = run_cold_dst_collapse_batch(
        [(prof, p0) for prof, p0, *_ in cases_short],
        t_max=40.0,
        dt=0.002,
        branch="sigma_E",
    )
    for res, (_, _, exp_pk, exp_pkl, exp_end, exp_endl, exp_cr) in zip(short_results, cases_short):
        assert_abs_close(res.peak_u, exp_pk, abs_tol=0.02)
        assert res.peak_layer == exp_pkl
        assert_abs_close(res.end_u, exp_end, abs_tol=0.02)
        assert res.end_layer == exp_endl
        assert res.cross_steps == exp_cr
        assert res.peak_u < U_BOUNDARY_2

    # Long-time (t_max = 150, dt = 0.005) verification on BOTH branches in one combined batch:
    # sigma_E: even the uniform sphere finishes molasses-braked infall into Layer 2,
    # and ALL five profiles stay strictly in Layer 2 with >20,000 shell crossings.
    # sigma_H: bulk 10% mass potential stays strictly in Layer 2 (U_10% < U_2 = 20.76),
    # late-time state settles in Layer 2 (U_end ~ 1.87--2.21), and thousands of shell crossings emerge.
    long_profiles = [("uniform", 0.0), ("plummer", 0.0), ("isothermal", 0.0), ("plummer", -2.0), ("plummer", -5.0)]
    long_results = run_cold_dst_collapse_batch(
        [(prof, p0, "sigma_E") for prof, p0 in long_profiles]
        + [(prof, p0, "sigma_H") for prof, p0 in long_profiles],
        t_max=150.0,
        dt=0.005,
    )
    for res_e in long_results[: len(long_profiles)]:
        assert res_e.peak_layer == 2
        assert res_e.peak_u < 2.3
        assert res_e.cross_steps > 20000

    for res_h in long_results[len(long_profiles) :]:
        assert res_h.peak_layer_10pct == 2
        assert res_h.peak_u_10pct < U_BOUNDARY_2
        assert res_h.end_layer == 2
        assert 1.83 < res_h.end_u < 2.30
        assert res_h.cross_steps > 5000


def test_section4_bathtub_rearrangement_and_static_saturation_table3() -> None:
    """Verify shape-independent bathtub upper bound, Table 3, and fixed-density threshold masses."""
    # Numerical verification of the bathtub rearrangement bound:
    # For unit mass M = 1 and density cap rho_max = 1, the uniform ball has radius
    # R_unif = (3 / (4 pi))^(1/3) and central potential U_unif = 3 / (2 R_unif).
    # Every non-uniform profile with 0 <= rho(r) <= 1 and total mass 1 MUST have U(0) < U_unif.
    r_unif = (3.0 / (4.0 * math.pi)) ** (1.0 / 3.0)
    u_unif = 1.5 / r_unif

    # 1. Plummer sphere with central density rho(0) = 3 M / (4 pi a^3) = 1 => a = r_unif
    #    U_Plummer(0) = 1 / a = 1 / r_unif = (2/3) U_unif < U_unif
    u_plummer = 1.0 / r_unif
    assert_rel_close(u_plummer / u_unif, 2.0 / 3.0, rel_tol=1e-14)
    assert u_plummer < u_unif

    # 2. Exponential sphere rho(r) = rho_max exp(-r / r_s), M = 8 pi r_s^3 rho_max = 1
    #    U(0) = 4 pi r_s^2 rho_max = (1 / (2 r_s))
    r_exp_s = (1.0 / (8.0 * math.pi)) ** (1.0 / 3.0)
    u_exp = 4.0 * math.pi * (r_exp_s**2)
    assert u_exp < u_unif

    # 3. Gaussian sphere rho(r) = exp(-r^2 / (2 sigma^2)), M = (2 pi)^(3/2) sigma^3 = 1
    #    U(0) = 4 pi sigma^2
    sigma_g = (2.0 * math.pi) ** (-0.5)
    u_gauss = 4.0 * math.pi * (sigma_g**2)
    assert u_gauss < u_unif

    # 4. Parabolic core rho(r) = 1 - (r/R)^2 for r <= R, M = (8/15) pi R^3 = 1
    #    U(0) = 4 pi integral_0^R r (1 - r^2/R^2) dr = pi R^2
    r_para = (15.0 / (8.0 * math.pi)) ** (1.0 / 3.0)
    u_para = math.pi * (r_para**2)
    assert u_para < u_unif

    # Consistency with calc.supernova.nuclear_gravitational_crossing_masses:
    _, m_cross_center = nuclear_gravitational_crossing_masses(RHO_NUC_SAT)
    assert_rel_close(layer_threshold_mass_solar(2, RHO_NUC_SAT), m_cross_center, rel_tol=1e-12)
    assert_rel_close(layer_threshold_mass_solar(2, RHO_NUC_SAT), 31.548, rel_tol=1e-3)

    # Fixed-density threshold mass scaling: M_{k+1}/M_k > exp(3 pi / (2 sqrt(2))) ≈ 28.00
    for k in range(2, 10):
        m_ratio = layer_threshold_mass_solar(k + 1, RHO_NUC_SAT) / layer_threshold_mass_solar(k, RHO_NUC_SAT)
        assert m_ratio > MASS_LAYER_RATIO_ASYMP
    # Layer 10 requires > 1.6e13 M_sun at rho_0 and > 5.3e12 M_sun even at 10 rho_0
    assert_rel_close(layer_threshold_mass_solar(10, RHO_NUC_SAT), 1.681e13, rel_tol=2e-3)
    assert_rel_close(layer_threshold_mass_solar(10, 10.0 * RHO_NUC_SAT), 5.317e12, rel_tol=2e-3)

    # Table 3 benchmarks (rho_0 = 2.7e17 kg m^-3 and 10 rho_0)
    rows = static_saturation_table()
    expected_table3 = [
        (1.4, 2.2967e-1, 1, 4.9480e-1, 1),
        (3.0, 3.8173e-1, 1, 8.2242e-1, 1),
        (10.0, 8.5181e-1, 1, 1.8352e0, 2),
        (30.0, 1.7718e0, 1, 3.8173e0, 2),
        (100.0, 3.9538e0, 2, 8.5181e0, 2),
        (1.0e3, 1.8352e1, 2, 3.9538e1, 3),
        (1.0e6, 1.8352e3, 5, 3.9538e3, 5),
        (1.0e9, 1.8352e5, 7, 3.9538e5, 7),
        (1.0e10, 8.5181e5, 7, 1.8352e6, 8),
    ]
    for row, (m_sol, u1_exp, l1_exp, u10_exp, l10_exp) in zip(rows, expected_table3):
        assert row.mass_solar == m_sol
        assert_rel_close(row.u_at_rho0, u1_exp, rel_tol=1e-3)
        assert row.layer_at_rho0 == l1_exp
        assert_rel_close(row.u_at_10rho0, u10_exp, rel_tol=1e-3)
        assert row.layer_at_10rho0 == l10_exp
        # Even at 10^10 M_sun and 10 rho_0, strictly fewer than 10 layers
        assert row.layer_at_10rho0 < 10

    # Logarithmic decade scaling: 10x mass adds (2 sqrt(2) / (3 pi)) ln(10) ≈ 0.6910 layers;
    # 10x density adds (sqrt(2) / (3 pi)) ln(10) ≈ 0.3455 layers.
    assert_abs_close((2.0 / 3.0) * LOG_LAYER_SLOPE * math.log(10.0), 0.69101, abs_tol=1e-4)
    assert_abs_close((1.0 / 3.0) * LOG_LAYER_SLOPE * math.log(10.0), 0.34551, abs_tol=1e-4)


def test_section5_turbulence_mixing_bounds_table4() -> None:
    """Verify exact point-mass layer thicknesses and strict logarithmic ceilings (Table 4)."""
    star = reference_star(1.0)
    r_null = R0_OVER_LG * star.ell_g
    assert_abs_close(star.ell_g, 1476.625, abs_tol=0.01)
    assert_abs_close(r_null, 805.901, abs_tol=0.01)

    # Check strict exponential decay r_k < r_null exp(-(k-1) pi / sqrt(2)) (Lean: pointLayerRadius_lt_exp)
    for k in range(2, 12):
        rk = point_layer_radius(star.ell_g, k)
        assert rk < r_null * math.exp(-(k - 1) * math.pi / SQRT2)
        drk = point_layer_thickness(star.ell_g, k)
        assert drk > 0.0
        assert drk < point_layer_radius(star.ell_g, k - 1)

    rows = turbulence_mixing_table(mass_solar=1.0)
    expected_table4 = [
        (100.0, 1.2408e-1, 1, 2, 1.94),
        (10.0, 1.2408e-2, 2, 3, 2.98),
        (1.0, 1.2408e-3, 3, 4, 4.01),
        (1.0e-2, 1.2408e-5, 5, 6, 6.09),
        (1.0e-5, 1.2408e-8, 9, 10, 9.20),
        (1.0e-6, 1.2408e-9, 10, 11, 10.23),
    ]
    for row, (l_m, eta_exp, kc_exp, ks_exp, kcb_exp) in zip(rows, expected_table4):
        assert row.l_turb_m == l_m
        assert_rel_close(row.eta, eta_exp, rel_tol=1e-3)
        assert row.k_core_exact == kc_exp
        assert row.k_shell_exact == ks_exp
        assert_abs_close(row.k_core_bound, kcb_exp, abs_tol=0.02)
        # Strict Lean bounds: k_core < k_core_bound and k_shell < k_shell_bound
        assert row.k_core_exact < row.k_core_bound
        assert row.k_shell_exact < row.k_shell_bound
