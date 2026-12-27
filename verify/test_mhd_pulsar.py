"""Verification suite for ``papers/dst-mhd-pulser.tex``.

Cross-checks the strong-field DST vs isotropic Schwarzschild GR table,
quartic spherical groove oscillation period (exact beta-function formula and
full nonlinear potential quadrature), mass-shell barrier transit integral,
discrete dual-lattice modulo-4 branch invariance of minimum glitches,
first-principles Jackiw–Rebbi and BEC shell thicknesses, non-rotational
``Cl(3,1)`` polarization sweep, finite-layer compactness-regime thresholds,
and neutrino-cooling / lever-amplification waiting-time scaling against the Lean positive source
``DoubleSpacetimeTheory/Gravity/MhdPulsar.lean``.
"""

from __future__ import annotations

import math

import pytest
import sympy as sp

from calc.constants import load_codata
from calc.core import SQRT2, field_angle, field_potential, kappa
from calc.finite_layer_torsion_star import (
    DENSITY_LAYER_RATIO_ASYMP,
    POTENTIAL_LAYER_RATIO_ASYMP,
    U_BOUNDARY_1,
    U_BOUNDARY_2,
    layer_kappa_peak,
    uniform_center_potential,
)
from calc.mhd_pulsar import (
    ALPHA0_BARRIER,
    BETA_QUARTIC_CONST,
    GM_SUN,
    QUARTIC_PERIOD_COEFF,
    R0_OVER_LG,
    R_SUN,
    U0_BARRIER,
    branch_invariant_min_glitch,
    delta_n,
    echo_period,
    full_nonlinear_groove_period,
    glitch_waiting_time,
    mass_shell_linearized_period,
    min_branch_preserving_jump,
    polarization_sweep_angle,
    quartic_groove_period,
    reference_star,
    required_resolution_odd,
    shell_thickness_hierarchy,
    strong_field_comparison_row,
)
from calc.supernova import RHO_NUC_SAT
from verify.tolerances import assert_abs_close, assert_rel_close


def test_weak_field_solar_and_reference_star() -> None:
    """Solar surface potential ``U_☉ ≈ 2.12e-6`` and ``1.4 M_☉`` reference scales."""
    codata = load_codata()
    u_sun = GM_SUN / (codata.c_light**2 * R_SUN)
    assert_rel_close(u_sun, 2.1225e-6, rel_tol=1e-3)

    star = reference_star(1.4)
    assert_rel_close(star.ell_g, 2067.275, rel_tol=1e-4)
    assert_rel_close(star.tau_0, 6.895687e-6, rel_tol=1e-4)
    assert_rel_close(star.mc2_j, 2.50193e47, rel_tol=1e-3)


def test_table1_strong_field_dst_vs_isotropic_gr() -> None:
    """Verify every numerical entry of Table 1 (DST vs isotropic Schwarzschild GR)."""
    assert_abs_close(U0_BARRIER, 1.83226630, abs_tol=1e-7)
    assert_abs_close(R0_OVER_LG, 0.54577220, abs_tol=1e-7)

    # r / l_G = 2.0 (U = 0.50)
    r2 = strong_field_comparison_row(2.0)
    assert_abs_close(r2.beta, 0.9312, abs_tol=5e-4)
    assert_abs_close(r2.omega, 0.5968, abs_tol=5e-4)
    assert_abs_close(r2.v_dst, 0.3562, abs_tol=5e-4)
    assert r2.v_gr is not None and r2.kappa_gr is not None
    assert_abs_close(r2.v_gr, 0.3840, abs_tol=5e-4)
    assert_abs_close(r2.kappa_dst, 0.1393, abs_tol=5e-4)
    assert_abs_close(r2.kappa_gr, 0.1573, abs_tol=5e-4)

    # r / l_G = 1.0 (U = 1.00) and magnetic-support reduction sqrt(kappa) ~ 12.4%
    r1 = strong_field_comparison_row(1.0)
    assert_abs_close(r1.beta, 1.2465, abs_tol=5e-4)
    assert_abs_close(r1.omega, 0.3187, abs_tol=5e-4)
    assert_abs_close(r1.v_dst, 0.1016, abs_tol=5e-4)
    assert r1.v_gr is not None and r1.kappa_gr is not None
    assert_abs_close(r1.v_gr, 0.1481, abs_tol=5e-4)
    assert_abs_close(r1.kappa_dst, 0.01534, abs_tol=5e-5)
    assert_abs_close(r1.kappa_gr, 0.02926, abs_tol=5e-5)
    assert_abs_close(math.sqrt(r1.kappa_dst), 0.1239, abs_tol=5e-4)

    # Outermost barrier r0 / l_G = 0.54577... (beta = pi/2)
    rb = strong_field_comparison_row(R0_OVER_LG)
    assert_abs_close(rb.beta, math.pi / 2.0, abs_tol=1e-12)
    assert_abs_close(rb.omega, 0.0, abs_tol=1e-12)
    assert_abs_close(rb.kappa_dst, 0.0, abs_tol=1e-12)
    assert rb.v_gr is not None and rb.kappa_gr is not None
    assert_abs_close(rb.v_gr, 0.01192, abs_tol=5e-5)
    assert_abs_close(rb.kappa_gr, 0.000884, abs_tol=5e-6)

    # Isotropic GR horizon r / l_G = 0.50 (U = 2.00): DST already repulsive
    r05 = strong_field_comparison_row(0.50)
    assert_abs_close(r05.beta, 1.6210, abs_tol=5e-4)
    assert_abs_close(r05.omega, -0.0502, abs_tol=5e-4)
    assert_abs_close(r05.v_dst, 0.00252, abs_tol=5e-5)
    assert r05.v_gr == 0.0 and r05.kappa_gr == 0.0
    assert_rel_close(r05.kappa_dst, -3.642e-5, rel_tol=1e-3)

    # Interior r / l_G = 0.40 (U = 2.50): DST outward repulsion
    r04 = strong_field_comparison_row(0.40)
    assert_abs_close(r04.beta, 1.7521, abs_tol=5e-4)
    assert_abs_close(r04.omega, -0.1803, abs_tol=5e-4)
    assert_abs_close(r04.v_dst, 0.03252, abs_tol=5e-5)
    assert r04.v_gr is None and r04.kappa_gr is None
    assert_rel_close(r04.kappa_dst, -1.379e-3, rel_tol=1e-3)


def test_table2_echo_period_band() -> None:
    """Verify Table 2 round-trip echo periods across the full pulsar band."""
    star = reference_star(1.4)
    expected = [
        (1.0e-1, 1.38e-3),
        (3.0e-2, 1.53e-2),
        (1.0e-2, 1.38e-1),
        (3.7e-3, 1.01),
        (1.2e-3, 9.58),
    ]
    for om_min, p_exp in expected:
        assert_rel_close(echo_period(1.0, star.tau_0, om_min), p_exp, rel_tol=5e-3)


def test_quartic_groove_period_and_full_nonlinear_agreement() -> None:
    """Verify Section 4.2 exact barrier slope, beta-function period, and full-potential quadrature."""
    assert_abs_close(ALPHA0_BARRIER, 1.04207949, abs_tol=1e-7)
    assert_abs_close(ALPHA0_BARRIER**4, 1.17924325, abs_tol=1e-7)
    assert_abs_close(BETA_QUARTIC_CONST, 5.24411511, abs_tol=1e-7)
    assert_abs_close(QUARTIC_PERIOD_COEFF, 5.03235612, abs_tol=1e-7)

    star = reference_star(1.4)
    p_8 = quartic_groove_period(star.tau_0, 1e-8)
    p_12 = quartic_groove_period(star.tau_0, 1e-12)
    assert_rel_close(p_8, 3.470e-3, rel_tol=1e-3)
    assert_rel_close(p_12, 34.70e-3, rel_tol=1e-3)

    # Compare quartic approximation against exact full nonlinear Phi_eff(r) quadrature.
    p_exact_8 = full_nonlinear_groove_period(star.tau_0, 1e-8)
    p_exact_12 = full_nonlinear_groove_period(star.tau_0, 1e-12)
    assert_rel_close(p_exact_8, p_8, rel_tol=5e-4)
    assert_rel_close(p_exact_12, p_12, rel_tol=5e-6)
    # Full potential is slightly softer than pure quartic (sin^4 <= delta_beta^4), so P_exact > P_q.
    assert p_exact_8 > p_8
    assert p_exact_12 > p_12

    # Verify exact mass-shell crossing antiderivative symbolically and finite period on lattice.
    u = sp.symbols("u", positive=True)
    assert sp.simplify(sp.diff(-sp.sqrt(1 - u**2) / u, u) - 1 / (u**2 * sp.sqrt(1 - u**2))) == 0
    p_ms = mass_shell_linearized_period(star.tau_0, 1e-2, 0.5)
    assert_rel_close(p_ms, 8.0 * star.tau_0 / (ALPHA0_BARRIER * 1e-2), rel_tol=1e-3)


def test_discrete_lattice_branch_invariance_and_table3() -> None:
    """Verify modulo-4 branch rules, exact branch invariance of ``|ΔP/P|_min``, and Table 3."""
    for n in (15, 17, 157, 1000001, 1000003):
        assert n % 4 in (1, 3)
        dn = min_branch_preserving_jump(n)
        assert dn == 2
        assert (n - dn) % 4 in (1, 3)
        assert_rel_close(2.0 * dn / n, 8.0 * delta_n(n) / math.pi, rel_tol=1e-14)

    for n in (18, 22, 266, 2000002, 2000006):
        assert n % 4 == 2
        # Jumping by -2 hits a multiple of 4 (forbidden)!
        assert (n - 2) % 4 == 0
        dn = min_branch_preserving_jump(n)
        assert dn == 4
        assert (n - dn) % 4 == 2
        assert_rel_close(2.0 * dn / n, 8.0 * delta_n(n) / math.pi, rel_tol=1e-14)

    star = reference_star(1.4)
    p_ref = 0.1
    # Table 3 self-consistent numbers at P = 0.1 s
    n_whole = required_resolution_odd(1.0, star.tau_0, p_ref)
    g_whole = branch_invariant_min_glitch(1.0, star.tau_0, p_ref)
    assert_rel_close(n_whole, 133.8, rel_tol=2e-3)
    assert_rel_close(g_whole, 2.99e-2, rel_tol=2e-3)

    n_bec = required_resolution_odd(1e-9, star.tau_0, p_ref)
    g_bec = branch_invariant_min_glitch(1e-9, star.tau_0, p_ref)
    assert_rel_close(n_bec, 4.23e6, rel_tol=2e-3)
    assert_rel_close(g_bec, 9.46e-7, rel_tol=2e-3)

    n_comp = required_resolution_odd(1e-15, star.tau_0, p_ref)
    g_comp = branch_invariant_min_glitch(1e-15, star.tau_0, p_ref)
    assert_rel_close(n_comp, 4.23e9, rel_tol=2e-3)
    assert_rel_close(g_comp, 9.46e-10, rel_tol=2e-3)


def test_shell_thickness_hierarchy_and_glitch_matching() -> None:
    """Verify Table 5 barrier thicknesses and their direct Vela/Crab glitch amplitudes."""
    star = reference_star(1.4)
    elec = shell_thickness_hierarchy(star.ell_g, "electron")
    nucl = shell_thickness_hierarchy(star.ell_g, "nucleon")

    assert_rel_close(elec.lambda_c, 3.8616e-13, rel_tol=1e-3)
    assert_rel_close(nucl.lambda_c, 2.1031e-16, rel_tol=1e-3)

    # Proper-time JR Gaussian: nucleon 0.646 um to electron 27.7 um
    assert_rel_close(nucl.jr_gaussian, 6.459e-7, rel_tol=1e-3)
    assert_rel_close(elec.jr_gaussian, 2.768e-5, rel_tol=1e-3)
    assert_rel_close(nucl.eta_jr_gaussian, 3.124e-10, rel_tol=1e-3)
    assert_rel_close(elec.eta_jr_gaussian, 1.339e-8, rel_tol=1e-3)

    # Quartic zero-point width: nucleon 0.939 mm to electron 1.15 cm
    assert_rel_close(nucl.quartic_zpw, 9.389e-4, rel_tol=1e-3)
    assert_rel_close(elec.quartic_zpw, 1.150e-2, rel_tol=1e-3)

    # Direct Vela (P = 0.0893 s) and Crab (P = 0.0334 s) minimum glitch amplitudes
    g_vela_e = branch_invariant_min_glitch(elec.eta_jr_gaussian, star.tau_0, 0.0893)
    g_vela_n = branch_invariant_min_glitch(nucl.eta_jr_gaussian, star.tau_0, 0.0893)
    assert 5e-7 < g_vela_n < 6e-7
    assert 3.5e-6 < g_vela_e < 3.8e-6

    g_crab_bare = branch_invariant_min_glitch(elec.eta_compton, star.tau_0, 0.0334)
    assert 6.5e-10 < g_crab_bare < 7.5e-10

    # Verify the compressed zero-mode width lambda_C * sin(delta_N) gives P proportional to N^1
    codata = load_codata()
    sin_d_crab = 2.0 * elec.lambda_c / (codata.c_light * 0.0334)
    n_compressed = math.pi / (2.0 * sin_d_crab)
    assert n_compressed > 1e19


def test_polarization_sweep_and_opm_correlation() -> None:
    """Verify exact ``arctan`` polarization sweep, Lorentzian derivative, and peak-rate relation."""
    t, t0, om_min, gam, kpol = sp.symbols("t t_0 Omega_min gamma kappa_pol", positive=True)
    tau_w = om_min / gam
    dpsi_half = sp.pi * kpol / (2 * gam * om_min)
    psi = dpsi_half * (2 / sp.pi) * sp.atan((t - t0) / tau_w)
    dpsi_dt = sp.simplify(sp.diff(psi, t))
    assert sp.simplify(dpsi_dt - kpol / (om_min**2 + gam**2 * (t - t0) ** 2)) == 0

    peak = sp.simplify(dpsi_dt.subs(t, t0))
    assert sp.simplify(peak - (2 / sp.pi) * dpsi_half / tau_w) == 0

    # Numerical check of symmetry around t0
    val_p = polarization_sweep_angle(1.5, 1.0, 0.2, 0.01, 2.0, 0.05)
    val_m = polarization_sweep_angle(0.5, 1.0, 0.2, 0.01, 2.0, 0.05)
    assert_abs_close(0.5 * (val_p + val_m), 0.2, abs_tol=1e-15)


def test_neutrino_advance_payment_and_vela_waiting_time() -> None:
    """Verify electromagnetic advance payment and Vela-class waiting-time scaling."""
    star = reference_star(1.4)
    l_rad = 7.0e29
    dt_ref = 1.0e8
    dm_rad_over_m = l_rad * dt_ref / star.mc2_j
    assert_rel_close(dm_rad_over_m, 2.80e-10, rel_tol=1e-2)

    # Vela electron JR Gaussian glitch amplitude ~ 3.66e-6
    elec = shell_thickness_hierarchy(star.ell_g, "electron")
    g_vela = branch_invariant_min_glitch(elec.eta_jr_gaussian, star.tau_0, 0.0893)

    # Correlated pairs (M_shell/M = 1e-2, L_nu = 1e32 W) and (M_shell/M = 1e-3, L_nu = 1e31 W)
    # both reproduce Vela's ~2.9 yr waiting time!
    yr_s = 365.25 * 86400.0
    dt_hi = glitch_waiting_time(1e-2, star.mc2_j, l_rad, 1e32, g_vela)
    dt_lo = glitch_waiting_time(1e-3, star.mc2_j, l_rad, 1e31, g_vela)
    assert 2.5 < dt_hi / yr_s < 3.2
    assert 2.5 < dt_lo / yr_s < 3.2

    # Cooled pulsar (L_nu = 0) waits orders of magnitude longer.
    dt_cool = glitch_waiting_time(1e-2, star.mc2_j, l_rad, 0.0, g_vela)
    assert dt_cool > 100.0 * dt_hi


def test_finite_layer_compactness_regimes_cited_in_mhd_paper() -> None:
    """Finite-layer thresholds and 1.4 M_sun saturation potentials cited in the MHD paper.

    Units: dimensionless U; density rho_0 in kg m^-3.
    """
    assert_abs_close(POTENTIAL_LAYER_RATIO_ASYMP, 9.22, abs_tol=5e-3)
    assert_abs_close(DENSITY_LAYER_RATIO_ASYMP, 784.0, abs_tol=0.1)
    assert_abs_close(U_BOUNDARY_1, 1.832, abs_tol=5e-4)
    assert_abs_close(U_BOUNDARY_2, 20.76, abs_tol=5e-3)
    assert U_BOUNDARY_1 == U0_BARRIER

    u_ns = uniform_center_potential(1.4, RHO_NUC_SAT)
    u_ns_10 = uniform_center_potential(1.4, 10.0 * RHO_NUC_SAT)
    assert_abs_close(u_ns, 0.230, abs_tol=5e-4)
    assert_abs_close(u_ns_10, 0.495, abs_tol=5e-4)
    assert u_ns < U_BOUNDARY_1
    assert u_ns_10 < U_BOUNDARY_1

    # Geometric-mean peak-|kappa| decay per layer is about one order of magnitude.
    k2 = layer_kappa_peak(2)[2]
    k4 = layer_kappa_peak(4)[2]
    assert_rel_close(math.sqrt(k4 / k2), math.exp(-math.pi / SQRT2), rel_tol=5e-2)
