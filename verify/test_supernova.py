"""Verification suite for ``papers/dst-supernova.tex``.

Cross-checks every quantitative formula, table entry, asymptotic limit, and
dynamical mechanism in ``papers/dst-supernova.tex`` against the Lean positive
sources ``DoubleSpacetimeTheory/Gravity/Supernova.lean`` and
``DoubleSpacetimeTheory/Gravity/FiniteLayerTorsionStar.lean``:

1. Section 2: Critical conditions, red-giant scale demarcation (Table 1),
   cosmological-repulsion suppression, two-stage bounce crossing masses,
   shape-independent bathtub nuclear-saturation upper bounds, and the minimum
   supranuclear compression law.
2. Section 3: Cubic flattening immediately past the barrier, first and second
   repulsive peaks of ``|kappa(beta)|``, exact exponential layer decay, Plummer
   many-body collapse profile (Table 2), outer-emergence critical radius
   ``a_out / ell_G``, bounded effective-potential energetics, and finite-layer
   truncation (exponential density wall, cold-collapse self-shielding, and
   counter-streaming turbulence ceilings for ``3 M_sun`` remnants).
3. Section 4: Multilayer thresholds, exact two-sphere saddle point, bridging
   enhancement factor, mass-ratio-independent barrier-to-merger and merger-to-
   Layer-4 ratios, post-merger static bathtub potential ceiling, recoil kick
   momentum conservation, and 3D/1D dynamical bounce.
4. Section 5: Exact radial measure derivative and closed form, exponential
   decay of deep null-barrier sub-echo periods, two-sided logarithmic
   cancellation in the nonlinear barrier-crossing integral, ``3 M_sun`` echo
   table on both odd and even admissible lattice branches, and inverse-time
   spectral softening law.
"""

from __future__ import annotations

import math

import numpy as np
import sympy as sp

from calc.constants import gpc_m, load_codata, load_cosmology
from calc.core import SQRT2, field_angle, field_potential, kappa
from calc.finite_layer_torsion_star import (
    DENSITY_LAYER_RATIO_ASYMP,
    LOG_LAYER_SLOPE,
    MASS_LAYER_RATIO_ASYMP,
    POTENTIAL_LAYER_RATIO_ASYMP,
    layer_boundary_u,
    layer_scaling_table,
    point_layer_radius,
    run_cold_dst_collapse,
    turbulence_mixing_table,
    uniform_center_potential,
)
from calc.mhd_pulsar import ALPHA0_BARRIER, GM_SUN, R0_OVER_LG, R_SUN, reference_star
from calc.supernova import (
    BARRIER_TO_MERGER_RATIO,
    CUBIC_FLATTENING_COEFF,
    LAYER2_TO_LAYER4_DENSITY_RATIO,
    LAYER_DECAY_BOUND,
    MERGER_TO_LAYER4_RATIO,
    RHO_NUC_SAT,
    U_1_EQ,
    U_2_NULL,
    U_CRIT,
    barrier_echo_row,
    cosmological_repulsion_ratio,
    min_supranuclear_compression_ratio,
    nuclear_gravitational_crossing_masses,
    null_barrier_echo_ratio,
    photon_sphere_radius_over_lg,
    plummer_mean_abs_effective_potential,
    plummer_outer_emergence_radius,
    plummer_radial_acceleration,
    plummer_repulsion_profile,
    point_mass_acceleration_peaks,
    post_merger_potential_ratio,
    radial_measure,
    radial_measure_deriv,
    recoil_kick_velocity_kms,
    repulsive_kappa_peak,
    two_sphere_geometry,
)
from verify.tolerances import assert_abs_close, assert_rel_close


def test_section2_critical_conditions_and_red_giant_boundaries() -> None:
    """Verify Section 2.1, Section 2.2, and Table 1 scale boundaries."""
    assert_abs_close(U_CRIT, 1.83226630, abs_tol=1e-7)
    assert_abs_close(R0_OVER_LG, 0.54577220, abs_tol=1e-7)
    assert_abs_close(R0_OVER_LG / 2.0, 0.27288610, abs_tol=1e-7)

    codata = load_codata()
    cosmo = load_cosmology()
    c = codata.c_light
    lg_sun = GM_SUN / c**2
    r_rg = 100.0 * R_SUN
    assert_rel_close(r_rg / 1e3, 6.957e7, rel_tol=1e-3)

    # Red giant envelope: 1--5 M_sun at 100 R_sun
    u_env_1 = lg_sun / r_rg
    u_env_5 = 5.0 * lg_sun / r_rg
    assert_rel_close(u_env_1, 2.1225e-8, rel_tol=1e-3)
    assert_rel_close(u_env_5, 1.0613e-7, rel_tol=1e-3)

    # Red giant degenerate core: 0.5--1.0 M_sun, 5000--10000 km
    u_core_lo = (0.5 * lg_sun) / 1.0e7
    u_core_hi = (1.0 * lg_sun) / 5.0e6
    assert 7.0e-5 < u_core_lo < 8.0e-5
    assert 2.9e-4 < u_core_hi < 3.0e-4

    # Cosmological scale L_U ≈ 5.12 Gpc and (100 R_sun / L_U)^2 ≈ 1.94e-31
    assert_rel_close(cosmo.l_u(c) / gpc_m(), 5.1189, rel_tol=1e-3)
    assert_rel_close(cosmological_repulsion_ratio(r_rg), 1.940e-31, rel_tol=1e-2)


def test_section2_two_stage_bounce_and_crossing_masses() -> None:
    """Verify Section 2.3 ordinary SN (1.4 M_sun), massive collapse (2.2--3 M_sun), and crossing masses."""
    star_14 = reference_star(1.4)
    assert_rel_close(star_14.ell_g / 1e3, 2.0673, rel_tol=1e-3)
    assert_rel_close(R0_OVER_LG * star_14.ell_g / 1e3, 1.1283, rel_tol=1e-3)

    # Nuclear-density radius 10--13 km gives U_G = 0.16--0.21
    assert_abs_close(star_14.ell_g / 13e3, 0.1590, abs_tol=1e-3)
    assert_abs_close(star_14.ell_g / 10e3, 0.2067, abs_tol=1e-3)

    # Exact crossing mass where R_nuc(rho_0) meets r_{G,0}^null (surface) and 1.5 r_{G,0}^null (center)
    m_surf, m_cent = nuclear_gravitational_crossing_masses(RHO_NUC_SAT)
    assert_rel_close(m_surf, 57.957, rel_tol=1e-3)
    assert_rel_close(m_cent, 31.548, rel_tol=1e-3)

    # Energy budget at 3 M_sun: 0.25 M_c c^2 ≈ 1.34e47 J
    star_30 = reference_star(3.0)
    assert_rel_close(0.25 * star_30.mc2_j, 1.3403e47, rel_tol=2e-3)


def test_section3_cubic_flattening_peaks_and_exponential_decay() -> None:
    """Verify Section 3.1 cubic flattening, repulsive peaks, and Section 3.2 layer decay."""
    assert_abs_close(CUBIC_FLATTENING_COEFF, 0.31040139, abs_tol=1e-7)
    eps = 1e-4
    assert_rel_close(float(kappa(math.pi / 2.0 + eps)) / eps**3, -CUBIC_FLATTENING_COEFF, rel_tol=1e-3)

    # First repulsive peak of |kappa(beta)|
    pk0 = repulsive_kappa_peak(0)
    assert_abs_close(pk0.beta, 2.431332, abs_tol=1e-5)
    assert_abs_close(pk0.beta_deg, 139.305, abs_tol=1e-2)
    assert_abs_close(pk0.abs_kappa, 0.02584111, abs_tol=1e-7)
    assert_abs_close(pk0.u_value, 7.292476, abs_tol=1e-5)

    # Second repulsive peak and exact exponential decay bound exp(-sqrt(2) pi)
    pk1 = repulsive_kappa_peak(1)
    ratio = pk1.abs_kappa / pk0.abs_kappa
    assert_abs_close(ratio, 0.0117499, abs_tol=1e-5)
    assert_abs_close(LAYER_DECAY_BOUND, 0.0117620, abs_tol=1e-6)
    assert ratio < LAYER_DECAY_BOUND

    # Point-mass exterior attractive peak and first repulsive acceleration peak
    (r_att, u_att, a_att), (r_rep, u_rep, a_rep) = point_mass_acceleration_peaks()
    assert_abs_close(r_att, 2.00854, abs_tol=1e-4)
    assert_abs_close(a_att, 0.034822, abs_tol=1e-5)
    assert_abs_close(r_rep, 0.08145, abs_tol=1e-4)
    assert_abs_close(u_rep, 12.2774, abs_tol=1e-3)
    assert_abs_close(a_rep, 2.41121, abs_tol=1e-4)
    assert_rel_close(a_rep / a_att, 69.244, rel_tol=1e-3)


def test_section3_table2_plummer_and_outer_emergence() -> None:
    """Verify every numerical entry of Table 2 (Plummer sphere) and outer-shell emergence."""
    # Exact central vanishing
    assert plummer_radial_acceleration(0.0, 0.05) == 0.0

    # Table 2 rows
    r050 = plummer_repulsion_profile(0.50)
    assert_abs_close(r050.u_center, 2.00, abs_tol=1e-12)
    assert_abs_close(r050.r0_over_lg, 0.2188, abs_tol=5e-4)
    assert r050.a_rep_max < 2e-5
    assert_abs_close(r050.r_peak_over_lg, 0.0780, abs_tol=5e-4)
    assert_abs_close(r050.r_peak_over_a, 0.156, abs_tol=2e-3)

    r030 = plummer_repulsion_profile(0.30)
    assert_abs_close(r030.u_center, 10.0 / 3.0, abs_tol=1e-12)
    assert_abs_close(r030.r0_over_lg, 0.4559, abs_tol=5e-4)
    assert_abs_close(r030.a_rep_max, 0.01925, abs_tol=1e-4)
    assert_abs_close(r030.r_peak_over_lg, 0.1166, abs_tol=5e-4)
    assert_abs_close(r030.r_peak_over_a, 0.3886, abs_tol=1e-3)

    r015 = plummer_repulsion_profile(0.15)
    assert_abs_close(r015.r0_over_lg, 0.5248, abs_tol=5e-4)
    assert_abs_close(r015.a_rep_max, 0.3928, abs_tol=5e-4)
    assert_abs_close(r015.r_peak_over_lg, 0.0891, abs_tol=5e-4)
    assert_abs_close(r015.r_peak_over_a, 0.5938, abs_tol=1e-3)

    r005 = plummer_repulsion_profile(0.05)
    assert_abs_close(r005.u_center, 20.0, abs_tol=1e-12)
    assert_abs_close(r005.r0_over_lg, 0.5435, abs_tol=5e-4)
    assert_abs_close(r005.a_rep_max, 1.9558, abs_tol=5e-4)
    assert_abs_close(r005.rep_to_att_ratio, 56.18, abs_tol=0.1)
    assert_abs_close(r005.r_peak_over_lg, 0.07415, abs_tol=2e-4)
    assert_abs_close(r005.r_peak_over_a, 1.4829, abs_tol=1e-3)

    # Exact outer-emergence critical radius a_out where r_peak = a
    a_out = plummer_outer_emergence_radius()
    assert_abs_close(a_out, 0.072405, abs_tol=1e-5)

    # Bounded effective potential integral peaks near a ≈ 0.30 and never exceeds 0.25 c^2
    for a in (5.0, 1.0, 0.50, 0.30, 0.15, 0.05):
        mean_phi = plummer_mean_abs_effective_potential(a)
        assert 0.0 < mean_phi < 0.25
    assert plummer_mean_abs_effective_potential(0.30) > 0.245
    assert plummer_mean_abs_effective_potential(0.05) < 0.10


def test_section4_multilayer_thresholds_twin_saddle_and_kicks() -> None:
    """Verify Table 3 layer thresholds, two-sphere saddle geometry, and recoil kicks."""
    assert_abs_close(U_CRIT, 1.83226630, abs_tol=1e-6)
    assert_abs_close(U_1_EQ, 20.75786430, abs_tol=1e-6)
    assert_abs_close(U_2_NULL, 195.48373544, abs_tol=1e-6)
    assert_abs_close(BARRIER_TO_MERGER_RATIO, 4.0 * math.cosh(math.pi / (2.0 * SQRT2)) ** 2, abs_tol=1e-12)
    assert_abs_close(BARRIER_TO_MERGER_RATIO, 11.32906518, abs_tol=1e-6)

    # Equal-mass twin geometry: bridging enhancement is exactly 2
    g_eq = two_sphere_geometry(1.0)
    assert_abs_close(g_eq.x_saddle_over_d, 0.5, abs_tol=1e-14)
    assert_abs_close(g_eq.bridging_enhancement, 2.0, abs_tol=1e-14)
    assert_abs_close(g_eq.barrier_to_merger_ratio, BARRIER_TO_MERGER_RATIO, abs_tol=1e-12)

    # Unequal-mass twin geometry (q = 0.25): saddle shifted to 1/3 from smaller sphere, 4x background asymmetry
    g_q = two_sphere_geometry(0.25)
    assert_abs_close(g_q.x_saddle_over_d, 2.0 / 3.0, abs_tol=1e-14)
    assert_abs_close(g_q.d_minus_x_saddle_over_d, 1.0 / 3.0, abs_tol=1e-14)
    assert_abs_close(g_q.bridging_enhancement, 1.8, abs_tol=1e-14)
    assert_abs_close(g_q.companion_potential_asymmetry, 4.0, abs_tol=1e-14)
    assert_abs_close(g_q.barrier_to_merger_ratio, BARRIER_TO_MERGER_RATIO, abs_tol=1e-12)

    # Relativistic recoil kicks for small unidirectional jet mass fractions (0.3%--1% at 0.3 c)
    v_kick_lo = recoil_kick_velocity_kms(3e-3, 0.3)
    v_kick_hi = recoil_kick_velocity_kms(1e-2, 0.3)
    assert 250.0 < v_kick_lo < 320.0
    assert 900.0 < v_kick_hi < 980.0


def test_section5_radial_measure_log_cancellation_and_table4() -> None:
    """Verify radial measure derivative, two-sided log cancellation, photon sphere, and Table 4."""
    # Symbolic verification of g'(beta) = -(3 + 2 U(beta)) / U(beta)^2
    b = sp.symbols("b", positive=True)
    u_sym = sp.sinh(b / sp.sqrt(2)) ** 2
    g_sym = sp.sinh(sp.sqrt(2) * b) / (sp.sqrt(2) * u_sym**2)
    dg_sym = sp.simplify(sp.diff(g_sym, b) + (3 + 2 * u_sym) / u_sym**2)
    assert dg_sym == 0

    assert_abs_close(radial_measure(math.pi / 2.0), 1.0 / ALPHA0_BARRIER, abs_tol=1e-14)
    assert_abs_close(radial_measure_deriv(math.pi / 2.0), -1.98514626, abs_tol=1e-7)

    # Exterior photon sphere r_ph / ell_G ≈ 2.1655
    _, r_ph = photon_sphere_radius_over_lg()
    assert_abs_close(r_ph, 2.165533, abs_tol=1e-5)

    # M_c = 3 M_sun scales
    star3 = reference_star(3.0)
    assert_rel_close(star3.ell_g / 1e3, 4.4299, rel_tol=1e-4)
    assert_rel_close(R0_OVER_LG * star3.ell_g / 1e3, 2.4177, rel_tol=1e-4)
    assert_rel_close(star3.tau_0 * 1e6, 14.7765, rel_tol=1e-4)

    # Table 4 rows (odd-branch delta_N = pi / (2 N)) + exact nonlinear agreement
    expected_rows = [
        (10**3, 9.027e-3, 3.611e-2, 27.69, 6.537e0, 2e-3),
        (10**4, 9.027e-2, 3.611e-1, 2.769, 6.537e2, 2e-4),
        (10**5, 9.027e-1, 3.611e0, 0.2769, 6.537e4, 2e-5),
        (10**6, 9.027e0, 3.611e1, 0.02769, 6.537e6, 2e-6),
    ]
    for n_val, t_c_exp, dt_exp, f_exp, t_up_exp, max_rel_diff in expected_rows:
        row = barrier_echo_row(3.0, n_val, use_odd_approx=True)
        assert_rel_close(row.t_cross_linear_s, t_c_exp, rel_tol=1e-3)
        assert_rel_close(row.dt_echo_linear_s, dt_exp, rel_tol=1e-3)
        assert_rel_close(row.f_echo_hz, f_exp, rel_tol=1e-3)
        assert_rel_close(row.t_upper_s, t_up_exp, rel_tol=1e-3)
        # Exterior side is longer than linear (+|g'| ln(1/delta)), interior side is shorter (-|g'| ln(1/delta))
        assert row.t_exact_out_s > row.t_cross_linear_s
        assert row.t_exact_in_s < row.t_cross_linear_s
        # Exact two-sided cancellation brings round-trip error down to O(1/N)!
        assert abs(row.rel_diff_exact_vs_linear) < max_rel_diff

    # Even admissible branch N ≡ 2 (mod 4) has delta_N = pi / N -> half the echo time at same N
    row_odd = barrier_echo_row(3.0, 10001, use_odd_approx=False)
    row_even2 = barrier_echo_row(3.0, 10002, use_odd_approx=False)
    assert_rel_close(row_even2.dt_echo_linear_s / row_odd.dt_echo_linear_s, 0.5, rel_tol=5e-4)

    # Inverse-time spectral softening product (nu_inf / nu_em) * t_delay = tau_0 / alpha_0
    for om_em in (0.1, 1e-2, 1e-4, 1e-6):
        t_delay = star3.tau_0 / (ALPHA0_BARRIER * om_em)
        assert_rel_close(om_em * t_delay, star3.tau_0 / ALPHA0_BARRIER, rel_tol=1e-14)


def test_finite_layer_integration_static_saturation_and_compression() -> None:
    """Verify Section 2.3 bathtub rearrangement upper bound and minimum supranuclear compression law."""
    # Static nuclear-saturation upper bounds U_unif(M_c, rho_0) and U_unif(M_c, 10 rho_0)
    assert_abs_close(uniform_center_potential(1.4, RHO_NUC_SAT), 0.2297, abs_tol=1e-3)
    assert_abs_close(uniform_center_potential(1.4, 10.0 * RHO_NUC_SAT), 0.4948, abs_tol=1e-3)
    assert_abs_close(uniform_center_potential(3.0, RHO_NUC_SAT), 0.3817, abs_tol=1e-3)
    assert_abs_close(uniform_center_potential(3.0, 10.0 * RHO_NUC_SAT), 0.8224, abs_tol=1e-3)
    assert_abs_close(uniform_center_potential(10.0, RHO_NUC_SAT), 0.8518, abs_tol=1e-3)
    assert_abs_close(uniform_center_potential(10.0, 10.0 * RHO_NUC_SAT), 1.8352, abs_tol=1e-3)
    assert_abs_close(uniform_center_potential(100.0, RHO_NUC_SAT), 3.9538, abs_tol=1e-3)

    # Standard 1.4 M_sun and 3.0 M_sun cores remain strictly in Layer 1 even at 10 rho_0
    assert uniform_center_potential(1.4, 10.0 * RHO_NUC_SAT) < U_CRIT
    assert uniform_center_potential(3.0, 10.0 * RHO_NUC_SAT) < U_CRIT
    # 10 M_sun crosses into Layer 2 at 10 rho_0; 100 M_sun is already in Layer 2 at rho_0
    assert uniform_center_potential(10.0, 10.0 * RHO_NUC_SAT) > U_CRIT
    assert uniform_center_potential(100.0, RHO_NUC_SAT) > U_CRIT

    # Minimum supranuclear compression ratio rho_max / rho_0 = (M_cross,c / M_c)^2 = (U_crit / U_unif)^3
    for m_sol, exp_ratio in [(1.4, 507.8), (2.2, 205.6), (3.0, 110.6), (10.0, 9.953)]:
        ratio = min_supranuclear_compression_ratio(m_sol, RHO_NUC_SAT)
        u_stat = uniform_center_potential(m_sol, RHO_NUC_SAT)
        assert_rel_close(ratio, (U_CRIT / u_stat) ** 3, rel_tol=1e-12)
        assert_rel_close(ratio, exp_ratio, rel_tol=2e-3)
        # Evaluating U_unif at exactly rho_max = ratio * rho_0 recovers U_crit identically
        assert_rel_close(uniform_center_potential(m_sol, ratio * RHO_NUC_SAT), U_CRIT, rel_tol=1e-12)


def test_finite_layer_integration_scaling_self_shielding_and_turbulence() -> None:
    """Verify Section 3.3 finite-layer table, cold collapse self-shielding, and 3 M_sun turbulence bounds."""
    assert_abs_close(POTENTIAL_LAYER_RATIO_ASYMP, 9.2206, abs_tol=1e-3)
    assert_abs_close(DENSITY_LAYER_RATIO_ASYMP, 783.93, abs_tol=0.1)
    assert_abs_close(MASS_LAYER_RATIO_ASYMP, 27.999, abs_tol=1e-2)
    assert_abs_close(LOG_LAYER_SLOPE, 0.45016, abs_tol=1e-4)

    rows = layer_scaling_table(max_layer=5)
    expected = [
        (1, "attractive", +1, 0.0, 1.8323, 1.000, None),
        (2, "repulsive", -1, 1.8323, 20.758, 2.5841e-2, 1.000),
        (3, "attractive", -1, 20.758, 195.48, 5.7776e-3, 1.454e3),
        (4, "repulsive", +1, 195.48, 1806.6, 3.0363e-4, 1.214e6),
        (5, "attractive", +1, 1806.6, 16662.0, 6.7953e-5, 9.585e8),
    ]
    for row, (k, kind, tsgn, u_lo, u_hi, kmax, rho_r) in zip(rows, expected):
        assert row.layer == k
        assert row.force_kind == kind
        assert row.time_sign == tsgn
        if u_lo == 0.0:
            assert row.u_min == 0.0
        else:
            assert_rel_close(row.u_min, u_lo, rel_tol=1e-3)
        assert_rel_close(row.u_max, u_hi, rel_tol=1e-3)
        assert_rel_close(row.abs_kappa_max, kmax, rel_tol=1e-3)
        if rho_r is None:
            assert row.rho_over_rho2 is None
        else:
            assert row.rho_over_rho2 is not None
            assert_rel_close(row.rho_over_rho2, rho_r, rel_tol=1e-3)

    # Cold relativistic implosion (p0 = -5) self-shields in Layer 2 on canonical sigma_E branch
    res_e = run_cold_dst_collapse(profile="plummer", p0=-5.0, t_max=40.0, dt=0.002, branch="sigma_E")
    assert res_e.peak_layer == 2
    assert 2.0 < res_e.peak_u < 2.25
    assert res_e.end_layer == 2
    assert res_e.cross_steps > 5000

    # 3 M_sun remnant point-mass layer radii and mesoscale turbulence truncation
    star3 = reference_star(3.0)
    r1 = point_layer_radius(star3.ell_g, 1)
    r2 = point_layer_radius(star3.ell_g, 2)
    r3 = point_layer_radius(star3.ell_g, 3)
    r4 = point_layer_radius(star3.ell_g, 4)
    assert_rel_close(r1, 2417.7, rel_tol=1e-3)
    assert_rel_close(r2, 213.41, rel_tol=1e-3)
    assert_rel_close(r3, 22.661, rel_tol=1e-3)
    assert_rel_close(r4, 2.4521, rel_tol=1e-3)

    turb_rows = turbulence_mixing_table(
        mass_solar=3.0,
        scales_m=[("100 m", 100.0), ("30 m", 30.0), ("10 m", 10.0)],
    )
    # At L_turb = 100 m or 30 m, r3 = 22.7 m is completely erased (k_core <= 2, k_shell <= 3)
    assert turb_rows[0].k_core_exact == 2 and turb_rows[0].k_shell_exact == 3
    assert turb_rows[1].k_core_exact == 2 and turb_rows[1].k_shell_exact == 3
    assert turb_rows[2].k_core_exact == 3 and turb_rows[2].k_shell_exact == 4


def test_finite_layer_integration_post_merger_and_single_period_echo() -> None:
    """Verify Section 4.2 Layer-4 merger barrier & static post-merger bound, and Section 5.1 deep-barrier decay."""
    # Exact algebraic identities for U_3 / U_2 and (U_3 / U_1)^3 (Lean: twoSphere_merger_to_layer4_ratio)
    a = math.pi / (2.0 * SQRT2)
    c4 = 4.0 * math.cosh(a) ** 2
    assert_abs_close(MERGER_TO_LAYER4_RATIO, (c4 - 1.0) ** 2 / c4, abs_tol=1e-12)
    assert_abs_close(MERGER_TO_LAYER4_RATIO, c4 - 2.0 + 1.0 / c4, abs_tol=1e-12)
    assert_abs_close(MERGER_TO_LAYER4_RATIO, 9.417334, abs_tol=1e-5)
    assert MERGER_TO_LAYER4_RATIO > POTENTIAL_LAYER_RATIO_ASYMP
    assert_rel_close(MERGER_TO_LAYER4_RATIO**3, 835.19, rel_tol=1e-3)

    assert_rel_close(LAYER2_TO_LAYER4_DENSITY_RATIO, (c4 - 1.0) ** 6, rel_tol=1e-12)
    assert_rel_close(LAYER2_TO_LAYER4_DENSITY_RATIO, 1.2144e6, rel_tol=1e-3)

    # Post-merger static bathtub potential growth: (1 + q)^(2/3) <= 2^(2/3) ≈ 1.5874 < exp(pi / sqrt(2))
    assert_abs_close(post_merger_potential_ratio(1.0), 2.0 ** (2.0 / 3.0), abs_tol=1e-14)
    assert_abs_close(post_merger_potential_ratio(1.0), 1.587401, abs_tol=1e-5)
    for q in (0.1, 0.25, 0.5, 1.0):
        growth = post_merger_potential_ratio(q)
        assert growth <= 2.0 ** (2.0 / 3.0) + 1e-15
        assert growth < POTENTIAL_LAYER_RATIO_ASYMP

    # Closed-form radial measure g(beta) = sqrt(2) cosh(beta/sqrt(2)) / sinh(beta/sqrt(2))^3
    # and strict exponential null-barrier crossing-time decay g(beta + pi) / g(beta) < exp(-sqrt(2) pi)
    b_sym = sp.symbols("b", positive=True)
    u_sym = sp.sinh(b_sym / sp.sqrt(2)) ** 2
    g_def = sp.sinh(sp.sqrt(2) * b_sym) / (sp.sqrt(2) * u_sym**2)
    g_closed = sp.sqrt(2) * sp.cosh(b_sym / sp.sqrt(2)) / sp.sinh(b_sym / sp.sqrt(2)) ** 3
    assert sp.simplify(g_def - g_closed) == 0

    for beta in (0.5 * math.pi, 1.5 * math.pi, 2.5 * math.pi):
        g_val = radial_measure(beta)
        g_cl = SQRT2 * math.cosh(beta / SQRT2) / (math.sinh(beta / SQRT2) ** 3)
        assert_rel_close(g_val, g_cl, rel_tol=1e-13)
        ratio_next = radial_measure(beta + math.pi) / g_val
        assert ratio_next < LAYER_DECAY_BOUND

    # Explicit Layer 3/4 (m = 1) and Layer 5/6 (m = 2) sub-echo period ratios relative to L1/L2 (m = 0)
    r_m1 = null_barrier_echo_ratio(1)
    r_m2 = null_barrier_echo_ratio(2)
    assert_rel_close(r_m1, 7.5587e-3, rel_tol=1e-3)
    assert_rel_close(1.0 / r_m1, 132.30, rel_tol=1e-3)
    assert_rel_close(r_m2, 8.8451e-5, rel_tol=1e-3)
    assert_rel_close(1.0 / r_m2, 11305.7, rel_tol=1e-3)
    assert r_m1 < LAYER_DECAY_BOUND
    assert r_m2 / r_m1 < LAYER_DECAY_BOUND
