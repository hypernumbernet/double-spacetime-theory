"""Verification suite for ``papers/dst-antigravity.tex``.

Cross-checks the algebraic theorems, symbolic identities (including ``Ω < 0``
branches), CODATA 2018 numerical benchmarks, 32D ``Cl(3,1) ⊗ R^2`` exact
diagonalization, and Phase-1 experimental protocol simulation against:

- Lean 4 positive source: ``DoubleSpacetimeTheory/Algebra/ChiralMod2Coupling.lean``
- Shared calculation module: ``calc/antigravity.py``
- CODATA 2018 SSOT: ``calc/constants.py`` (``data/codata2018.toml``)
"""

from __future__ import annotations

import math

import numpy as np
import pytest
import sympy as sp

from calc.antigravity import (
    G_SURF,
    V_EW_EV,
    ab_initio_dhf_chiral_ion_series,
    annual_orbital_modulation,
    astrophysical_two_photon_bounds,
    bouchiat_relativistic_enhancement,
    build_coupled_mod2_ops,
    build_hamiltonians_32d,
    channel_b1_standing_accel,
    channel_b1_static_slab_accel,
    channel_b2_local_1g_delta_omega,
    cohelicity_cp_fields,
    compute_systematic_budget,
    default_clock_configs,
    default_platforms,
    energy_density_from_eV,
    eps0_codata,
    evaluate_platform_reach,
    eV_from_energy_density,
    faraday_bivector,
    floquet_32d_cohelicity_check,
    floquet_bloch_siegert_resonance,
    flux_quantum_wb,
    gravitational_potential_hierarchy,
    heavy_metal_chiral_table,
    hg199_edm_cell_benchmarks,
    hybrid_3d_eigenvalues_analytic,
    hybrid_ehrenfest_shielding_factor,
    many_body_bulk_stiffening,
    many_body_domain_wall_ac_depinning,
    many_body_domain_wall_vs_bulk,
    many_body_tunnel_splitting,
    mercury_null_baseline,
    mod2_rotation_32d,
    omega_from_potential,
    opposite_helicity_cp_fields,
    physical_scale_benchmarks,
    quartic_backreaction_benchmarks,
    quartic_backreaction_energy,
    quartic_equilibrium_angle,
    resonant_channel_ii_benchmarks,
    resonant_earth_electron_frequency,
    route_a_benchmarks,
    run_monte_carlo_campaign,
    solve_non_rwa_lindblad_steady_state,
    standing_cp_fields,
    standing_lp_fields,
    standing_wave_spatial_form_factor,
    superconducting_collective_scaling,
    total_systematic_floor,
    two_photon_spontaneous_gamma1,
    two_photon_thermal_gamma1,
    u_earth,
    vortex_lattice_density,
)
from calc.constants import load_codata
from calc.weak_interaction import acomm, cl31_basis, comm
from verify.tolerances import assert_abs_close, assert_rel_close


def test_section1_nogo_scales_and_symbolic_release_acceleration() -> None:
    """Verify DST release acceleration, Ω -> -Ω invariance, and ℓ_Q = √α ℓ_P."""
    cd = load_codata()
    assert_rel_close(cd.ell_q, 1.381e-36, rel_tol=1e-3)

    # Symbolic release acceleration and half-turn invariance across Ω > 0 and Ω < 0
    z, c = sp.symbols("z c", real=True, positive=True)
    beta = sp.Function("beta", real=True)(z)
    om = sp.cos(beta)
    a_from_om3 = -(om ** 3) * c ** 2 * sp.diff(om, z)
    a_from_om4 = -(c ** 2 / 4) * sp.diff(om ** 4, z)
    a_from_beta = c ** 2 * sp.cos(beta) ** 3 * sp.sin(beta) * sp.diff(beta, z)
    assert sp.simplify(a_from_om3 - a_from_om4) == 0
    assert sp.simplify(a_from_om3 - a_from_beta) == 0

    # Uniform half-turn inversion Ω -> -Ω leaves Ω^4 and release acceleration invariant
    a_flipped = -((-om) ** 3) * c ** 2 * sp.diff(-om, z)
    assert sp.simplify(a_flipped - a_from_om3) == 0


def test_section2_route_a_cptp_bound_and_table1_benchmarks() -> None:
    """Verify Route A symbolic Cauchy--Schwarz saturation and Table 1 CODATA 2018 values."""
    cd = load_codata()

    # Symbolic saturation by g(x) = sqrt(Gamma) * exp(i k x)
    x, k = sp.symbols("x k", real=True)
    gamma, hbar = sp.symbols("gamma hbar", real=True, positive=True)
    g = sp.sqrt(gamma) * sp.exp(sp.I * k * x)
    g_prime = sp.diff(g, x)
    f_diss = sp.simplify(hbar * sp.im(sp.conjugate(g) * g_prime))
    d_p = sp.simplify(hbar ** 2 * sp.Abs(g_prime) ** 2)
    gamma_tot = sp.simplify(sp.Abs(g) ** 2)
    assert sp.simplify(f_diss - hbar * gamma * k) == 0
    assert sp.simplify(f_diss ** 2 - gamma_tot * d_p) == 0

    # Vacuum photon-rocket wall P_EM = c * F_diss ~ 2.94 GW/kg at 1g
    p_em_1kg = cd.c_light * G_SURF
    assert_rel_close(p_em_1kg, 2.94e9, rel_tol=2e-3)

    rows = route_a_benchmarks()
    assert len(rows) == 6
    rb, np_opt, np_1ms, si_nir, si_mw, dst_nat = rows

    # Every row saturates F_diss^2 = Gamma_tot * D_p
    for row in rows:
        f_g = row.mass_kg * G_SURF
        assert_rel_close(f_g ** 2, row.gamma_tot_inv_s * row.dp_min_n2_s, rel_tol=1e-12)

    # Table 1 quantitative checks (SI units)
    assert_rel_close(rb.k_eff_inv_m, 8.055e6, rel_tol=1e-3)
    assert_rel_close(rb.gamma_tot_inv_s, 1.666e3, rel_tol=2e-3)
    assert_rel_close(rb.dp_min_n2_s, 1.202e-51, rel_tol=2e-3)
    assert_rel_close(rb.p_heat_min_w, 4.165e-27, rel_tol=2e-3)
    assert rb.p_em_w is not None
    assert_rel_close(rb.p_em_w, 4.243e-16, rel_tol=2e-3)

    assert_rel_close(np_opt.k_eff_inv_m, 5.905e6, rel_tol=1e-3)
    assert_rel_close(np_opt.gamma_tot_inv_s, 1.575e11, rel_tol=2e-3)
    assert_rel_close(np_opt.dp_min_n2_s, 6.106e-44, rel_tol=2e-3)
    assert_rel_close(np_opt.p_heat_min_w, 3.053e-27, rel_tol=2e-3)
    assert np_opt.p_em_w is not None
    assert_rel_close(np_opt.p_em_w, 2.940e-8, rel_tol=2e-3)

    # Phase-2 falsification benchmark: 1 ms coherence nanoparticle heating ~ 6.97e4 K/s
    assert_rel_close(np_1ms.k_eff_inv_m, 9.299e14, rel_tol=2e-3)
    assert_rel_close(np_1ms.dp_min_n2_s, 9.617e-36, rel_tol=2e-3)
    assert_rel_close(np_1ms.p_heat_min_w, 4.809e-19, rel_tol=2e-3)
    assert_rel_close(np_1ms.t_dot_cm_k_s, 6.966e4, rel_tol=2e-3)

    # 1 kg 28Si incoherent constituent recoil heating (NIR & 10 GHz MW)
    assert_rel_close(si_nir.gamma_tot_inv_s, 1.480e28, rel_tol=2e-3)
    assert_rel_close(si_nir.dp_min_n2_s, 6.498e-27, rel_tol=2e-3)
    assert_rel_close(si_nir.p_heat_min_w, 69.93e-3, rel_tol=2e-3)

    assert_rel_close(si_mw.k_eff_inv_m, 209.58, rel_tol=1e-3)
    assert_rel_close(si_mw.gamma_tot_inv_s, 4.437e32, rel_tol=2e-3)
    assert_rel_close(si_mw.dp_min_n2_s, 2.167e-31, rel_tol=2e-3)
    assert_rel_close(si_mw.p_heat_min_w, 2.332e-6, rel_tol=2e-3)

    # DST natural Compton-rate gravity baseline
    assert_rel_close(dst_nat.k_eff_inv_m, G_SURF / (cd.c_light ** 2), rel_tol=1e-12)
    assert_rel_close(dst_nat.dp_min_n2_s, 1.128e-49, rel_tol=2e-3)
    assert_rel_close(dst_nat.p_heat_min_w, 3.373e-23, rel_tol=2e-3)


def test_section3_faraday_cp_rotor_sweet_spots_and_channels_b1_b2() -> None:
    """Verify Cl(3,1) Faraday square, traveling CP No-Go, standing CP rotor, sweet spots, and B1/B2."""
    cd = load_codata()
    eps0 = eps0_codata()
    b = cl31_basis()
    i4 = np.eye(4)

    # (a) Random fields satisfy F^2 = (|E|^2/c^2 - |B|^2) 1 - (2/c)(E·B) I
    rng = np.random.default_rng(20261230)
    for _ in range(10):
        e_vec = rng.normal(scale=1.0e7, size=3)
        b_vec = rng.normal(scale=10.0, size=3)
        f_mat = faraday_bivector(e_vec, b_vec)
        s_inv = float(np.dot(e_vec, e_vec) / (cd.c_light ** 2) - np.dot(b_vec, b_vec))
        p_inv = float(2.0 * np.dot(e_vec, b_vec) / cd.c_light)
        rhs = s_inv * i4 - p_inv * b.i_vol
        scale = max(1.0, abs(s_inv) + abs(p_inv))
        assert_abs_close((f_mat @ f_mat - rhs) / scale, np.zeros((4, 4)), abs_tol=1e-12)

    # (b) Traveling circularly polarized wave No-Go: F^2 = 0
    e0 = 3.0e7
    for sgn in (+1.0, -1.0):
        for phase in np.linspace(0.0, 2.0 * math.pi, 13):
            e_tr = np.array([e0 * math.cos(phase), sgn * e0 * math.sin(phase), 0.0])
            b_tr = np.array([-sgn * e0 * math.sin(phase), e0 * math.cos(phase), 0.0]) / cd.c_light
            f_tr = faraday_bivector(e_tr, b_tr)
            assert_abs_close(
                (f_tr @ f_tr) / ((e0 / cd.c_light) ** 2), np.zeros((4, 4)), abs_tol=1e-12
            )

    # (c) Mirror-reflected standing CP wave collapses to static spatial rotor
    for sgn in (+1.0, -1.0):
        for kz in np.linspace(0.0, math.pi, 9):
            for wt in np.linspace(0.0, 2.0 * math.pi, 7):
                e_st, b_st = standing_cp_fields(e0, kz, wt, sgn)
                f_st = faraday_bivector(e_st, b_st)
                expected = -(4.0 * (e0 / cd.c_light) ** 2) * (
                    math.cos(2.0 * kz) * i4 - sgn * math.sin(2.0 * kz) * b.i_vol
                )
                assert_abs_close(
                    (f_st @ f_st - expected) / ((e0 / cd.c_light) ** 2),
                    np.zeros((4, 4)),
                    abs_tol=1e-12,
                )

    # (d) Uniform energy density u_E + u_B = 4 I_cav / c, sweet spots kz = pi/4, 3pi/4, and LP control
    e0_cav = 1.0e7
    inv_amp = 2.0 * eps0 * (e0_cav ** 2)
    kz_grid = np.linspace(0.0, 2.0 * math.pi, 181)
    for sigma in (+1.0, -1.0):
        for wt in np.linspace(0.0, 2.0 * math.pi, 17):
            e_cp, b_cp = standing_cp_fields(e0_cav, kz_grid, wt, sigma)
            u_e = 0.5 * eps0 * np.sum(e_cp ** 2, axis=-1)
            u_b = 0.5 * np.sum(b_cp ** 2, axis=-1) / cd.mu_0
            i_s = u_e - u_b
            i_p = eps0 * cd.c_light * np.sum(e_cp * b_cp, axis=-1)
            assert_rel_close(u_e + u_b, np.full_like(kz_grid, inv_amp), rel_tol=1e-12)
            assert_abs_close((i_s + inv_amp * np.cos(2.0 * kz_grid)) / inv_amp, 0.0, abs_tol=1e-12)
            assert_abs_close(
                (i_p + sigma * inv_amp * np.sin(2.0 * kz_grid)) / inv_amp, 0.0, abs_tol=1e-12
            )

            e_lp, b_lp = standing_lp_fields(e0_cav, kz_grid, wt)
            i_p_lp = eps0 * cd.c_light * np.sum(e_lp * b_lp, axis=-1)
            assert_abs_close(i_p_lp, np.zeros_like(kz_grid), abs_tol=1e-12)

    # Sweet spot A (pi/4) and B (3pi/4): identical |E|^2, I_S = 0, opposite-sign I_P
    for sigma in (+1.0, -1.0):
        e_a, b_a = standing_cp_fields(e0_cav, 0.25 * math.pi, 0.7, sigma)
        e_b, b_b = standing_cp_fields(e0_cav, 0.75 * math.pi, 0.7, sigma)
        assert_rel_close(float(np.dot(e_a, e_a)), float(np.dot(e_b, e_b)), rel_tol=1e-13)
        ip_a = eps0 * cd.c_light * float(np.dot(e_a, b_a))
        ip_b = eps0 * cd.c_light * float(np.dot(e_b, b_b))
        assert_rel_close(ip_a, -sigma * inv_amp, rel_tol=1e-13)
        assert_rel_close(ip_b, +sigma * inv_amp, rel_tol=1e-13)

    # (e) Channel B1 & B2 quantitative checks
    assert_rel_close(channel_b1_standing_accel(0.1, 3.0e7), 1.184e-24, rel_tol=2e-3)
    assert_rel_close(channel_b1_static_slab_accel(1.0e8, 30.0, 1.0), 3.720e-20, rel_tol=2e-3)
    assert_rel_close(channel_b2_local_1g_delta_omega(1.0e-6), 8.681e-24, rel_tol=2e-3)


def test_section4_route_c_symbolic_fractional_rotation() -> None:
    """Verify Route C Eq. (eq:routeC-accel) symbolically across Ω_G > 0 and Ω_G < 0."""
    cd = load_codata()
    z, c = sp.symbols("z c", real=True, positive=True)
    theta = sp.Function("theta", real=True)(z)
    om_g = sp.Function("Omega_G", real=True)(z)
    a_z = -(c ** 2 / 4) * sp.diff((sp.cos(theta) ** 4) * (om_g ** 4), z)
    a_bg = -(c ** 2 / 4) * sp.diff(om_g ** 4, z)
    expected = (
        c ** 2 * (sp.cos(theta) ** 3) * sp.sin(theta) * sp.diff(theta, z) * (om_g ** 4)
        + (sp.cos(theta) ** 4) * a_bg
    )
    assert sp.simplify(a_z - expected) == 0

    # Gradient thrust at theta = pi/4 requires dtheta/dz = 4g/c^2
    dtheta_1g = 4.0 * G_SURF / (cd.c_light ** 2)
    assert_rel_close(dtheta_1g, 4.365e-16, rel_tol=2e-3)


@pytest.mark.parametrize("delta0_sign", [+1.0, -1.0])
def test_section5_coupled_32d_hamiltonian_and_gap_bypass(delta0_sign: float) -> None:
    """Verify 32D Cl(3,1) ⊗ R^2 Clifford algebra, Channel I/II exact spectra (Ω_G > 0 & < 0)."""
    ops = build_coupled_mod2_ops()
    i16 = np.eye(16)
    i32 = np.eye(32)

    # Real symmetric involutions and Clifford / charge relations
    for op in (ops.gamma5, ops.beta_d, ops.j3, *ops.alpha):
        assert_abs_close(op - op.T, np.zeros((16, 16)), abs_tol=1e-13)
    assert_abs_close(ops.gamma5 @ ops.gamma5 - i16, np.zeros((16, 16)), abs_tol=1e-13)
    assert_abs_close(ops.beta_d @ ops.beta_d - i16, np.zeros((16, 16)), abs_tol=1e-13)
    assert_abs_close(acomm(ops.gamma5, ops.beta_d), np.zeros((16, 16)), abs_tol=1e-13)
    assert_abs_close(comm(ops.beta_d, ops.j3), np.zeros((16, 16)), abs_tol=1e-13)
    assert_abs_close(comm(ops.gamma5, ops.j3), np.zeros((16, 16)), abs_tol=1e-13)
    for k in range(3):
        assert_abs_close(ops.alpha[k] @ ops.alpha[k] - i16, np.zeros((16, 16)), abs_tol=1e-13)
        assert_abs_close(acomm(ops.beta_d, ops.alpha[k]), np.zeros((16, 16)), abs_tol=1e-13)
        assert_abs_close(comm(ops.gamma5, ops.alpha[k]), np.zeros((16, 16)), abs_tol=1e-13)
        assert_abs_close(comm(ops.alpha[k], ops.j3), np.zeros((16, 16)), abs_tol=1e-13)
        for j in range(k + 1, 3):
            assert_abs_close(acomm(ops.alpha[k], ops.alpha[j]), np.zeros((16, 16)), abs_tol=1e-13)

    c_om2 = 0.87
    p_vec = np.array([0.41, -0.29, 0.53])
    delta0 = delta0_sign * 1.75
    g_s = 0.62
    delta_vac = 0.035
    g_p = 0.048

    hams = build_hamiltonians_32d(c_om2, p_vec, delta0, g_s, delta_vac, g_p)
    e_p = math.sqrt((c_om2 ** 2) * float(np.dot(p_vec, p_vec)) + delta0 ** 2)

    # Exact 3D dispersion H0^2 = Ep^2 I_32
    assert_abs_close(hams["H0"] @ hams["H0"] - (e_p ** 2) * i32, np.zeros((32, 32)), abs_tol=1e-12)

    # Channel I: anticommutation & U(theta_I) diagonalization
    assert_abs_close(acomm(hams["H_mass"], hams["H_int_I"]), np.zeros((32, 32)), abs_tol=1e-12)
    assert_abs_close(
        hams["H_I"] @ hams["H_I"] - (delta0 ** 2 + g_s ** 2) * i32,
        np.zeros((32, 32)),
        abs_tol=1e-12,
    )
    theta_i = math.atan2(g_s, delta0)
    u_i = mod2_rotation_32d(theta_i)
    e_i = math.sqrt(delta0 ** 2 + g_s ** 2)
    assert_abs_close(
        u_i.T @ hams["H_I"] @ u_i - e_i * np.kron(ops.beta_d, ops.z2),
        np.zeros((32, 32)),
        abs_tol=1e-12,
    )
    z2_rot = u_i.T @ np.kron(i16, ops.z2) @ u_i
    assert_abs_close(float(z2_rot[0, 0]), math.cos(theta_i), abs_tol=1e-12)

    # Channel II: double-anticommutation commutativity, charge conservation, 2mc^2 gap bypass
    assert_abs_close(comm(hams["H0"], hams["H_int_II"]), np.zeros((32, 32)), abs_tol=1e-12)
    assert_abs_close(comm(ops.j3_32, hams["H_int_II"]), np.zeros((32, 32)), abs_tol=1e-12)

    evals_ii = np.sort(np.linalg.eigvalsh(hams["H_II"]))
    split_ii = math.sqrt(delta_vac ** 2 + g_p ** 2)
    expected_branches = np.sort(
        np.repeat([-e_p - split_ii, -e_p + split_ii, +e_p - split_ii, +e_p + split_ii], 8)
    )
    assert_abs_close(evals_ii, expected_branches, abs_tol=1e-12)

    # R/L circular polarization differential shift with background offset delta_P
    delta_p = 0.005
    h_r = hams["H0"] + hams["H_vac"] + (delta_p + g_p) * np.kron(ops.gamma5, ops.x2)
    h_l = hams["H0"] + hams["H_vac"] + (delta_p - g_p) * np.kron(ops.gamma5, ops.x2)
    de_num = float(np.max(np.linalg.eigvalsh(h_r)) - np.max(np.linalg.eigvalsh(h_l)))
    de_ana = math.sqrt(delta_vac ** 2 + (delta_p + g_p) ** 2) - math.sqrt(
        delta_vac ** 2 + (delta_p - g_p) ** 2
    )
    assert_abs_close(de_num, de_ana, abs_tol=1e-12)


def test_section5_physical_scale_benchmarks_table3() -> None:
    """Verify the five physical energy-scale benchmarks under CW (10^12) and PW (10^22 W/m^2)."""
    assert_rel_close(u_earth(), 6.9613e-10, rel_tol=1e-3)
    assert_rel_close(eV_from_energy_density(energy_density_from_eV(V_EW_EV)), V_EW_EV, rel_tol=1e-12)

    rows = physical_scale_benchmarks()
    assert len(rows) == 5
    ch1_e, ch1_p, ew, ch2_e, jr = rows

    assert_rel_close(ch1_e.rho_ref_j_m3, 1.422e24, rel_tol=2e-3)
    assert_rel_close(ch1_e.theta_cw_rad, 9.38e-21, rel_tol=5e-3)
    assert_rel_close(ch1_e.d_omega_cw, 4.40e-41, rel_tol=5e-3)
    assert_rel_close(ch1_e.theta_pw_rad, 9.38e-11, rel_tol=5e-3)
    assert_rel_close(ch1_e.d_omega_pw, 4.40e-21, rel_tol=5e-3)

    assert_rel_close(ch1_p.rho_ref_j_m3, 1.616e37, rel_tol=2e-3)
    assert_rel_close(ch1_p.theta_cw_rad, 8.26e-34, rel_tol=5e-3)
    assert_rel_close(ch1_p.theta_pw_rad, 8.26e-24, rel_tol=5e-3)

    assert_rel_close(ew.rho_ref_j_m3, 7.664e46, rel_tol=2e-3)
    assert_rel_close(ew.theta_cw_rad, 1.74e-43, rel_tol=5e-3)
    assert_rel_close(ew.theta_pw_rad, 1.74e-33, rel_tol=5e-3)

    assert_rel_close(ch2_e.theta_cw_rad, 1.35e-11, rel_tol=5e-3)
    assert_rel_close(ch2_e.d_omega_cw, 9.09e-23, rel_tol=5e-3)
    assert_rel_close(ch2_e.theta_pw_rad, 0.134, rel_tol=5e-3)
    assert_rel_close(ch2_e.d_omega_pw, 8.96e-3, rel_tol=5e-3)

    assert_rel_close(jr.rho_ref_j_m3, 2.09e-7, rel_tol=5e-3)
    assert_rel_close(jr.theta_cw_rad, 0.5 * math.pi, rel_tol=1e-6)


def test_section6_phase1_clock_systematics_reach_and_monte_carlo() -> None:
    """Verify 4-fold systematic cancellation, 95% CL reach, and Monte Carlo null/5-sigma runs."""
    cfgs = default_clock_configs()
    sys_sr_base = total_systematic_floor(cfgs["sr_base"])
    sys_sr_upg = total_systematic_floor(cfgs["sr_upg"])
    sys_th = total_systematic_floor(cfgs["th229"])

    assert sys_sr_base < 1.0e-19
    assert sys_sr_upg < 5.0e-20
    assert sys_th < 1.0e-19
    assert_rel_close(sys_sr_base, 1.29e-20, rel_tol=1e-2)
    assert_rel_close(sys_sr_upg, 3.98e-20, rel_tol=1e-2)
    assert_rel_close(sys_th, 2.06e-20, rel_tol=1e-2)

    # Vector AC Stark raw shift suppressed by > 10^4 under +/-m_F + A-B cancellation
    b_upg = compute_systematic_budget(cfgs["sr_upg"])
    raw_vec, res_vec = b_upg["Vector AC Stark (+/-mF + A-B sign flip)"]
    assert raw_vec / res_vec > 1.0e6

    # 95% CL exclusion bounds across Platforms A1, A2, B, C at T_int = 10^5 s
    reach = evaluate_platform_reach(default_platforms(), T_int_s=1.0e5)
    assert len(reach) == 4
    a1, a2, b_nuc, c_srf = reach

    assert_rel_close(a1.bound_rl_95, 2.49e-19, rel_tol=1e-2)
    assert_rel_close(a1.lambda_dual_min_ev, 7.12e4, rel_tol=1e-2)
    assert_rel_close(a1.delta_vac_min_ev, 6.43e-8, rel_tol=1e-2)

    assert_rel_close(a2.bound_rl_95, 1.46e-19, rel_tol=1e-2)
    assert_rel_close(a2.lambda_dual_min_ev, 2.57e5, rel_tol=1e-2)
    assert_rel_close(a2.delta_vac_min_ev, 5.30e-6, rel_tol=1e-2)
    assert_rel_close(a2.ratio_to_earth_bias, 1.49e-2, rel_tol=2e-2)

    assert_rel_close(b_nuc.bound_rl_95, 3.13e-19, rel_tol=1e-2)
    assert_rel_close(b_nuc.lambda_dual_min_ev, 2.13e5, rel_tol=1e-2)
    assert_rel_close(b_nuc.delta_vac_min_ev, 9.68e-16, rel_tol=2e-2)

    assert_rel_close(c_srf.bound_rl_95, 4.64e-19, rel_tol=1e-2)
    assert_rel_close(c_srf.lambda_dual_min_ev, 2.01e5, rel_tol=1e-2)
    assert_rel_close(c_srf.delta_vac_min_ev, 4.03e-6, rel_tol=1e-2)

    # Monte Carlo null test & 5-sigma injection recovery
    mc_null = run_monte_carlo_campaign(n_cycles=2500, cycle_duration_s=40.0, injected_dOmega_RL=0.0, seed=101)
    assert abs(mc_null["naive_mean"]) > 3.0 * mc_null["naive_se"]
    assert abs(mc_null["z_score"]) < 3.0

    target = 5.0 * mc_null["dd_se"]
    mc_inj = run_monte_carlo_campaign(n_cycles=2500, cycle_duration_s=40.0, injected_dOmega_RL=target, seed=202)
    assert abs(mc_inj["z_score"]) < 3.0
    assert mc_inj["snr"] > 3.5


def test_section7_mercury_null_baseline_and_relativistic_chiral_enhancement() -> None:
    """Verify classical ambient Hg null baseline and Bouchiat Z^3 K_rel(Z alpha) table."""
    base = mercury_null_baseline()
    assert_rel_close(base["ell_q_m"], 1.381e-36, rel_tol=1e-3)
    assert base["u_e_at_1_angstrom"] < 1.0e-25
    assert base["z_herbst_salpeter_max"] == 87.0
    assert 80.0 <= base["z_herbst_salpeter_max"]
    assert_rel_close(base["hg_density_ratio_to_fe"], 1.719, rel_tol=2e-3)
    assert_rel_close(base["hg_z_alpha"], 0.5838, rel_tol=1e-3)

    rows = heavy_metal_chiral_table()
    assert [r.symbol for r in rows] == ["Si", "Sr", "Hg", "Th"]
    si, sr, hg, th = rows

    # Monotonic increase of Z*alpha, K_rel, and Z^3*K_rel with Z
    assert si.z_alpha < sr.z_alpha < hg.z_alpha < th.z_alpha < 1.0
    assert si.k_rel_bouchiat < sr.k_rel_bouchiat < hg.k_rel_bouchiat < th.k_rel_bouchiat

    assert_rel_close(hg.gamma_dirac, 0.8119, rel_tol=1e-3)
    assert_rel_close(hg.k_rel_bouchiat, 8.05, rel_tol=5e-3)
    assert_rel_close(hg.z3_k_rel / si.z3_k_rel, 1379.8, rel_tol=2e-3)
    assert_rel_close(hg.z3_k_rel / sr.z3_k_rel, 44.4, rel_tol=5e-3)
    assert_rel_close(th.z3_k_rel / si.z3_k_rel, 3353.2, rel_tol=2e-3)


def test_section7_hg199_edm_cell_and_superconducting_collective_scaling() -> None:
    """Verify Theme 1 (199Hg cell reach) and Theme 2 (SC Cooper-pair scaling + spatial form factor)."""
    # Theme 1: 199Hg EDM cell vs 10 GHz SRF CP standing wave
    hg = hg199_edm_cell_benchmarks()
    assert_rel_close(hg.larmor_freq_hz, 11.385, rel_tol=1e-3)
    assert_rel_close(hg.delta_nu_min_hz, 3.579e-11, rel_tol=2e-3)
    assert_rel_close(hg.delta_e_min_ev, 1.480e-25, rel_tol=2e-3)
    assert_rel_close(hg.frac_larmor_min, 3.143e-12, rel_tol=2e-3)
    assert_rel_close(hg.ip_static_edm_j_m3, 3.982e-3, rel_tol=2e-3)
    assert_rel_close(hg.ip_srf_cp_j_m3, 1.594e4, rel_tol=2e-3)
    assert_rel_close(hg.ip_boost_factor, 4.002e6, rel_tol=2e-3)
    assert_rel_close(hg.delta_vac_nucleon_direct_ev, 5.79e-24, rel_tol=5e-3)
    assert_rel_close(hg.delta_vac_transfer_lo_ev, 2.22e-12, rel_tol=5e-3)
    assert_rel_close(hg.delta_vac_transfer_hi_ev, 2.22e-8, rel_tol=5e-3)

    # Theme 2: Symbolic spatial form factor (1/L) ∫_{z0}^{z0+L} sin(2kz) dz
    z, z0, L, k = sp.symbols("z z0 L k", real=True, positive=True)
    exact_avg = sp.simplify(sp.integrate(sp.sin(2 * k * z), (z, z0, z0 + L)) / L)
    closed_form = sp.sin(k * L) * sp.sin(k * (2 * z0 + L)) / (k * L)
    assert sp.simplify(sp.trigsimp(exact_avg - closed_form)) == 0

    # Bulk 1 cm crystal in 1 um optical standing wave suffers >= 1/(kL) ~ 1.59e-5 suppression
    k_opt = 2.0 * math.pi / 1.0e-6
    for z0_val in (0.0, 1.25e-7, 3.7e-7):
        f_bulk = abs(standing_wave_spatial_form_factor(1.0e-6, z0_val, 1.0e-2))
        assert f_bulk <= 1.0 / (k_opt * 1.0e-2) + 1e-12

    # Thin film at sweet spot kz = pi/4 achieves F_geo -> 1; 7.5 mm lobe at 10 GHz achieves 2/pi
    lam_10ghz = load_codata().c_light / 10.0e9
    f_thin = standing_wave_spatial_form_factor(1.0e-6, 1.0e-6 / 8.0, 1.0e-8)
    assert f_thin > 0.99
    f_lobe = standing_wave_spatial_form_factor(lam_10ghz, 0.0, lam_10ghz / 4.0)
    assert_rel_close(f_lobe, 2.0 / math.pi, rel_tol=1e-12)

    # Superconducting flux quantum and vortex density at 10 T
    assert_rel_close(flux_quantum_wb(), 2.067833848e-15, rel_tol=1e-6)
    assert_rel_close(vortex_lattice_density(10.0), 4.835978e15, rel_tol=1e-5)

    # Collective N-body dichotomy: alpha=1 gives unit theta boost; alpha<1 gives N^(1-alpha)
    rows = superconducting_collective_scaling(n_pairs=1.0e15, f_geo=1.0)
    ext_row, bnd_row, mode_row = rows
    assert_rel_close(ext_row.theta_enhancement, 1.0, rel_tol=1e-12)
    assert_rel_close(ext_row.collective_gap_enhancement, 1.0e15, rel_tol=1e-12)
    assert_rel_close(bnd_row.theta_enhancement, 1.0e5, rel_tol=1e-12)
    assert_rel_close(mode_row.theta_enhancement, 1.0e15, rel_tol=1e-12)


@pytest.mark.parametrize("delta0_sign", [+1.0, -1.0])
def test_section8_hybrid_3d_anticommutation_and_ehrenfest_no_free_lunch(delta0_sign: float) -> None:
    """Verify full-3D Hybrid I+II anticommutation, exact spectrum, and Ehrenfest decoupling."""
    c_om2 = 0.87
    p_vec = np.array([0.41, -0.29, 0.53])
    delta0 = delta0_sign * 1.75
    g_s = 0.12
    delta_vac = 0.035
    g_p = 0.08

    hams = build_hamiltonians_32d(c_om2, p_vec, delta0, g_s, delta_vac, g_p)
    h_ii = hams["H_II"]
    h_int1 = hams["H_int_I"]
    h_hyb = h_ii + h_int1

    # Exact anticommutation {H_II, H_int_I} = 0 and H_hyb^2 = H_II^2 + g_S^2 I for arbitrary 3D p
    assert_abs_close(acomm(h_ii, h_int1), np.zeros((32, 32)), abs_tol=1e-12)
    assert_abs_close(
        h_hyb @ h_hyb - (h_ii @ h_ii + (g_s ** 2) * np.eye(32)),
        np.zeros((32, 32)),
        abs_tol=1e-12,
    )

    # Full 32D numerical spectrum matches closed-form ±√((E_p ± √(Δ_vac^2 + g_P^2))^2 + g_S^2)
    evals_num = np.sort(np.linalg.eigvalsh(h_hyb))
    evals_ana = hybrid_3d_eigenvalues_analytic(c_om2, p_vec, delta0, delta_vac, g_s, g_p)
    assert_abs_close(evals_num, evals_ana, abs_tol=1e-12)

    # Pure Channel II (g_S = 0): zero linear gravitational shielding (∂E/∂Δ_0 = ±1 independent of g_P)
    assert_abs_close(hybrid_ehrenfest_shielding_factor(abs(delta0), delta_vac, 0.0, g_p, branch_sign=-1), 1.0, abs_tol=1e-15)
    assert_abs_close(hybrid_ehrenfest_shielding_factor(abs(delta0), delta_vac, 0.0, g_p, branch_sign=+1), 1.0, abs_tol=1e-15)

    # Hybrid I+II rest-frame finite-difference check of ∂E/∂Δ_0
    eps = 1.0e-6
    hp = build_hamiltonians_32d(0.0, np.zeros(3), abs(delta0) + eps, g_s, delta_vac, g_p)
    hm = build_hamiltonians_32d(0.0, np.zeros(3), abs(delta0) - eps, g_s, delta_vac, g_p)
    ep_vals = np.unique(np.round(np.linalg.eigvalsh(hp["H_II"] + hp["H_int_I"]), 12))
    em_vals = np.unique(np.round(np.linalg.eigvalsh(hm["H_II"] + hm["H_int_I"]), 12))
    de_num_minus = float((ep_vals[2] - em_vals[2]) / (2.0 * eps))
    de_num_plus = float((ep_vals[3] - em_vals[3]) / (2.0 * eps))
    assert_abs_close(
        de_num_minus,
        hybrid_ehrenfest_shielding_factor(abs(delta0), delta_vac, g_s, g_p, branch_sign=-1),
        abs_tol=1e-6,
    )
    assert_abs_close(
        de_num_plus,
        hybrid_ehrenfest_shielding_factor(abs(delta0), delta_vac, g_s, g_p, branch_sign=+1),
        abs_tol=1e-6,
    )


def test_section9_cohelicity_bichromatic_rotors_and_resonant_lindblad() -> None:
    """Verify co-helicity spatial uniformity (F_geo=1), W-band 86.0 GHz resonance, and Lindblad."""
    cd = load_codata()
    b = cl31_basis()
    i4 = np.eye(4)

    # (a) General bichromatic co-helicity & opposite-helicity F^2 identities
    e1, e2 = 2.0e7, 1.5e7
    scale = 4.0 * e1 * e2 / (cd.c_light ** 2)
    for sigma in (+1.0, -1.0):
        for phi1 in (0.3, 1.7, 4.1):
            for phi2 in (0.8, 2.5, 5.2):
                e_co, b_co = cohelicity_cp_fields(e1, e2, phi1, phi2, sigma)
                f_co = faraday_bivector(e_co, b_co)
                exp_co = scale * (math.cos(phi1 + phi2) * i4 + sigma * math.sin(phi1 + phi2) * b.i_vol)
                assert_abs_close((f_co @ f_co - exp_co) / scale, np.zeros((4, 4)), abs_tol=1e-12)

                e_op, b_op = opposite_helicity_cp_fields(e1, e2, phi1, phi2, sigma)
                f_op = faraday_bivector(e_op, b_op)
                exp_op = scale * (math.cos(phi1 - phi2) * i4 + sigma * math.sin(phi1 - phi2) * b.i_vol)
                assert_abs_close((f_op @ f_op - exp_op) / scale, np.zeros((4, 4)), abs_tol=1e-12)

        # Equal-frequency co-helicity: strictly z-independent (F_geo = 1 for arbitrary bulk)
        wt = 1.13
        f_ref = None
        for kz in (0.0, 0.7, 2.1, 5.4):
            e_u, b_u = cohelicity_cp_fields(e1, e1, wt - kz, wt + kz, sigma)
            f_sq = faraday_bivector(e_u, b_u) @ faraday_bivector(e_u, b_u)
            if f_ref is None:
                f_ref = f_sq
            assert_abs_close((f_sq - f_ref) / (4.0 * (e1 / cd.c_light) ** 2), np.zeros((4, 4)), abs_tol=1e-12)

    # (b) Electron Earth bias resonant frequency: 86.013 GHz (W-band, 3.485 mm)
    dvac_ev, nu_hz, lam_m = resonant_earth_electron_frequency()
    assert_rel_close(dvac_ev, 3.5572e-4, rel_tol=2e-3)
    assert_rel_close(nu_hz, 86.013e9, rel_tol=2e-3)
    assert_rel_close(lam_m, 3.485e-3, rel_tol=2e-3)

    # (c) Full non-RWA time-dependent Lindblad steady state matches RWA 1/(1+S)
    w_num, w_rwa = solve_non_rwa_lindblad_steady_state(
        delta_vac=1.0, g_p=0.01, gamma1=0.005, gamma_phi=0.0025
    )
    assert_rel_close(w_rwa, 0.2, rel_tol=1e-12)
    assert_abs_close(w_num, w_rwa, abs_tol=2.0e-3)

    # (d) Resonant drive benchmarks (10^17x gain at 1 ms coherence, sub-GW dissipation)
    rows = resonant_channel_ii_benchmarks()
    assert len(rows) == 4
    w_1ms, _, cav_1ms, _ = rows
    assert_rel_close(w_1ms.delta_omega_res, 5.31e-11, rel_tol=1e-2)
    assert_rel_close(w_1ms.resonant_gain, 5.84e17, rel_tol=1e-2)
    assert_rel_close(cav_1ms.delta_omega_res, 5.31e-5, rel_tol=1e-2)


def test_section10_many_body_stiffening_vs_domain_wall_alpha0() -> None:
    """Verify bulk ferromagnetic stiffening, exponential tunnel suppression, and domain-wall α=0."""
    # Bulk periodic chain stiffening: δΩ ≈ 0.5 * (g_P / (Δ_vac + 2J))^2
    d0, p0, _ = many_body_bulk_stiffening(6, delta_vac=1.0, g_p=0.05, j_lock=0.0)
    d1, p1, _ = many_body_bulk_stiffening(6, delta_vac=1.0, g_p=0.05, j_lock=1.0)
    d5, p5, _ = many_body_bulk_stiffening(6, delta_vac=1.0, g_p=0.05, j_lock=5.0)
    assert_rel_close(d0, p0, rel_tol=5e-3)
    assert_rel_close(d1, p1, rel_tol=5e-3)
    assert_rel_close(d5, p5, rel_tol=5e-3)
    assert d5 < d1 < d0

    # Exponential collective tunneling suppression at Δ_vac = 0
    splits = [many_body_tunnel_splitting(n, g_p=0.2, j_lock=1.0) for n in (2, 4, 6, 8)]
    for i in range(len(splits) - 1):
        assert splits[i + 1] < 0.05 * splits[i]

    # Pinned 1D domain wall escapes J stiffening (α = 0) with > 2000x enhancement over bulk
    dz_dw, dz_bk, ratio = many_body_domain_wall_vs_bulk(8, delta_vac=0.1, g_p=0.2, j_lock=10.0)
    assert dz_dw > 0.8
    assert dz_bk < 1.0e-3
    assert ratio > 2000.0


def test_section11_ab_initio_4c_dhf_chiral_overlaps_and_hg199_transfer() -> None:
    """Verify 4c-DHF (+ Breit, Gaussian nucleus) chiral overlaps and closed-shell Hg suppression."""
    rows, tr = ab_initio_dhf_chiral_ion_series(n_basis=30, n_panels=40)
    assert [r.symbol for r in rows] == ["Zn+", "Sr+", "Cd+", "Hg+"]
    zn, sr, cd_ion, hg = rows

    # Bound np1/2 virtual orbitals for all four ions
    for r in rows:
        assert r.e_ns_ha < r.e_np12_ha < 0.0

    # Nuclear-overlap chiral ratio confirms massive heavy-metal enhancement (64.7x vs Sr+)
    assert_rel_close(hg.w_chiral_nuc_au / sr.w_chiral_nuc_au, 64.7, rel_tol=2e-2)
    assert_rel_close(hg.w_chiral_nuc_au / zn.w_chiral_nuc_au, 61.3, rel_tol=2e-2)
    assert cd_ion.w_chiral_nuc_au < hg.w_chiral_nuc_au

    # Global valence <ns|gamma_5|np> remains O(10^-3) and nearly Z-independent
    assert 1.0 < hg.gamma5_global / sr.gamma5_global < 2.0
    assert_rel_close(hg.gamma5_global, 4.12e-3, rel_tol=2e-2)

    # Ab-initio 199Hg+ hyperfine constant benchmarks within 10% of 40.507 GHz clock transition
    assert_rel_close(tr.a_hf_hgp_ghz, 36.94, rel_tol=2e-2)
    assert_rel_close(tr.eps_hf_open_ratio, 1.18e-5, rel_tol=3e-2)
    assert_rel_close(tr.eps_hf_closed_est, 3.04e-8, rel_tol=5e-2)
    assert tr.eps_hf_closed_est < 1.0e-7
    assert tr.delta_vac_closed_srf_ev < 1.0e-18


def test_section12_variational_backreaction_quartic_bifurcation_and_energy_cycle() -> None:
    """Verify variational Omega_eff backreaction, saddle-node bifurcation, and energy conservation."""
    # Symbolic verification of flat-space-renormalized quartic DST potential & Hellmann-Feynman
    th, omG, m_s, c_s, gP = sp.symbols("theta Omega_G m c g_P", real=True, positive=True)
    phi_eff = lambda om: -(c_s ** 2 / 4) * (1 - om ** 4)
    e_ren4 = sp.simplify(m_s * (phi_eff(omG * sp.cos(th)) - phi_eff(sp.cos(th))) - gP * sp.sin(th))
    expected_e = -(m_s * c_s ** 2 / 4) * (1 - omG ** 4) * sp.cos(th) ** 4 - gP * sp.sin(th)
    assert sp.simplify(e_ren4 - expected_e) == 0

    # Curvature at theta = 0 is strictly K4 = m c^2 (1 - Omega_G^4) > 0 for |Omega_G| < 1
    d2_at_0 = sp.simplify(sp.diff(e_ren4, th, 2).subs(th, 0))
    assert sp.simplify(d2_at_0 - m_s * c_s ** 2 * (1 - omG ** 4)) == 0

    # Exact Hellmann-Feynman shielding factor equals cos^4(theta)
    f_grav_ratio = sp.simplify((-sp.diff(e_ren4, omG)) / (-sp.diff(m_s * phi_eff(omG), omG)))
    assert sp.simplify(f_grav_ratio - sp.cos(th) ** 4) == 0

    # Saddle-node critical point: theta_c = arctan(1/sqrt(2)), kappa_c = 2/(3 sqrt(3)), cos^4(theta_c) = 4/9
    b = quartic_backreaction_benchmarks()
    assert_rel_close(b.theta_crit_rad, math.atan(1.0 / math.sqrt(2.0)), rel_tol=1e-12)
    assert_rel_close(b.kappa_crit, 2.0 / (3.0 * math.sqrt(3.0)), rel_tol=1e-12)
    assert_rel_close(b.cos4_crit, 4.0 / 9.0, rel_tol=1e-12)
    assert_rel_close(b.max_continuous_shielding, 5.0 / 9.0, rel_tol=1e-12)

    # Below critical drive, equilibrium satisfies cos^2(theta) sin(theta) = kappa; above, None (jump to pi/2)
    for kappa in (0.05, 0.20, 0.35):
        th_eq = quartic_equilibrium_angle(kappa)
        assert th_eq is not None
        assert 0.0 < th_eq < b.theta_crit_rad
        assert_abs_close((math.cos(th_eq) ** 2) * math.sin(th_eq), kappa, abs_tol=1e-12)
    assert quartic_equilibrium_angle(b.kappa_crit + 1.0e-3) is None

    # Closed shield-raise-unshield thermodynamic cycle: 1 kg shielding energy = M |Phi_eff| ~ 6.257e7 J/kg
    assert_rel_close(b.shield_energy_1kg_earth_j, 6.2565e7, rel_tol=1e-3)
    assert_rel_close(b.shield_energy_1kg_earth_j, b.newton_escape_1kg_earth_j, rel_tol=1e-6)
    om1 = omega_from_potential(u_earth())
    om2 = omega_from_potential(u_earth() * 0.999)
    # Net cycle work = [E(pi/2, om1) - E(0, om1)] - [E(pi/2, om2) - E(0, om2)] = m (Phi_eff(om2) - Phi_eff(om1))
    cd = load_codata()
    e_cycle = (
        (quartic_backreaction_energy(0.5 * math.pi, om1, 1.0, 0.0) - quartic_backreaction_energy(0.0, om1, 1.0, 0.0))
        - (quartic_backreaction_energy(0.5 * math.pi, om2, 1.0, 0.0) - quartic_backreaction_energy(0.0, om2, 1.0, 0.0))
    )
    delta_phi = (-0.25 * (cd.c_light ** 2) * (1.0 - om2 ** 4)) - (-0.25 * (cd.c_light ** 2) * (1.0 - om1 ** 4))
    assert_rel_close(e_cycle, delta_phi, rel_tol=1e-12)

    # Electron Earth-surface critical drive benchmarks
    assert_rel_close(b.k4_electron_earth_ev, 1.4229e-3, rel_tol=2e-3)
    assert_rel_close(b.g_p_crit_electron_earth_ev, 5.4767e-4, rel_tol=2e-3)
    assert_rel_close(b.i_las_crit_electron_earth_w_m2, 1.1421e23, rel_tol=2e-3)


def test_section13_potential_hierarchy_and_annual_orbital_modulation() -> None:
    """Verify Earth/Sun/Milky Way resonant frequency bands and annual eccentricity modulation."""
    rows = gravitational_potential_hierarchy()
    assert len(rows) == 4
    earth_r, sun_r, comb_r, mw_r = rows

    assert_rel_close(earth_r.nu_lin_hz, 86.013e9, rel_tol=2e-3)
    assert_rel_close(earth_r.nu_quartic_hz, 344.05e9, rel_tol=2e-3)
    assert_rel_close(sun_r.u_dimless, 9.8706e-9, rel_tol=2e-3)
    assert_rel_close(sun_r.nu_lin_hz, 1.2196e12, rel_tol=2e-3)
    assert_rel_close(comb_r.nu_lin_hz, 1.3056e12, rel_tol=2e-3)
    assert_rel_close(mw_r.delta_lin_ev, 0.85995, rel_tol=2e-3)
    assert_rel_close(mw_r.lambda_lin_m, 1.442e-6, rel_tol=2e-3)

    mod = annual_orbital_modulation()
    assert_rel_close(mod["frac_mod_u_sun"], 0.033427, rel_tol=2e-3)
    assert_rel_close(mod["frac_mod_dc_sun"], 0.066834, rel_tol=2e-3)
    assert_rel_close(mod["frac_mod_dc_combined"], 0.062430, rel_tol=2e-3)
    assert_rel_close(mod["annual_freq_swing_hz"], 40.77e9, rel_tol=2e-3)


def test_section14_two_photon_relaxation_astrophysical_bounds_and_32d_floquet() -> None:
    """Verify two-photon Gamma_1(T), 300 K hyper-isolation, astrophysical T^7 bounds, and 32D Floquet."""
    dvac_e, _, _ = resonant_earth_electron_frequency()

    # Exact spontaneous decay at T = 0 and room-temperature hyper-isolation (T_1 >> t_Universe)
    g1_0 = two_photon_spontaneous_gamma1(dvac_e, eta_ch=1.0)
    assert_rel_close(g1_0, 3.0225e-46, rel_tol=2e-3)

    g1_20mk = two_photon_thermal_gamma1(0.02, dvac_e, eta_ch=1.0)
    assert_rel_close(g1_20mk, g1_0, rel_tol=1e-2)

    g1_300k = two_photon_thermal_gamma1(300.0, dvac_e, eta_ch=1.0)
    assert_rel_close(g1_300k, 1.037e-29, rel_tol=5e-3)
    assert 1.0 / g1_300k > 1.0e28  # 10^11 x age of the universe

    # Astrophysical T^7 thermalization bounds (Solar core, Red Giant core, BBN)
    bounds = astrophysical_two_photon_bounds()
    assert len(bounds) == 3
    solar_b, rg_b, bbn_b = bounds
    assert_rel_close(solar_b.gamma1_unit_inv_s, 1.115e4, rel_tol=5e-3)
    assert_rel_close(solar_b.eta_ch_max, 2.486e-11, rel_tol=5e-3)
    assert_rel_close(solar_b.lambda_ch_min_gev, 1.75, rel_tol=1e-2)

    assert_rel_close(rg_b.eta_ch_max, 2.585e-13, rel_tol=5e-3)
    assert_rel_close(rg_b.lambda_ch_min_gev, 8.02, rel_tol=1e-2)

    assert_rel_close(bbn_b.eta_ch_max, 4.016e-12, rel_tol=5e-3)
    assert_rel_close(bbn_b.lambda_ch_min_gev, 3.21, rel_tol=1e-2)

    # Full 32D co-helicity Floquet stability: P_{V_+} (beta_D x X2) P_{V_+} = 0
    fl32 = floquet_32d_cohelicity_check(n_steps=1600)
    assert fl32["vplus_scalar_matrix_elem"] < 1.0e-12
    assert_abs_close(fl32["vplus_chiral_matrix_elem"], 1.0, abs_tol=1.0e-12)
    assert fl32["scalar_perturbation_diff"] < 1.0e-4

    # Exact Bloch-Siegert fundamental quasienergy resonance shift: wd_res = 2 Delta_vac (1 + g_P^2/(16 Delta_vac^2))
    wd_num, wd_bs = floquet_bloch_siegert_resonance(delta_vac=1.0, g_p=0.2)
    assert_rel_close(wd_num, wd_bs, rel_tol=5e-4)
    assert wd_num > 2.0


def test_section15_many_body_wannier_stark_vs_resonant_ac_ballistic_depinning() -> None:
    """Verify exact 2^N unitary Wannier-Stark depinning under resonant co-helicity driving."""
    res6 = many_body_domain_wall_ac_depinning(n_sites=6, delta_vac=0.2, g_p=0.02, j_lock=10.0)
    assert res6.unitarity_error < 1.0e-10
    assert_abs_close(res6.ws_level_spacing, 0.4, abs_tol=1.0e-12)
    # Static DC shift matches analytic Wannier-Stark perturbative value 2 * (g_P / (2 Delta_vac))^2 = 5e-3
    assert_rel_close(res6.dz_dw_dc, 5.0e-3, rel_tol=1e-2)
    # Full 2^6 resonant AC response matches analytic ballistic tight-binding chain to < 0.1%
    assert_rel_close(res6.dz_dw_ac_full, res6.dz_dw_ac_ballistic_tb, rel_tol=1e-3)
    assert res6.dz_dw_ac_full > 7.5
    assert res6.ac_over_dc_dw_gain > 1500.0
    assert res6.ac_dw_over_bulk_gain > 1.0e5

    # Scaling with N: N = 8 grows linearly in O(N) while static DC stays N-independent!
    res8 = many_body_domain_wall_ac_depinning(n_sites=8, delta_vac=0.2, g_p=0.02, j_lock=10.0)
    assert res8.unitarity_error < 1.0e-10
    assert_rel_close(res8.dz_dw_dc, res6.dz_dw_dc, rel_tol=1e-3)
    assert_rel_close(res8.dz_dw_ac_full, res8.dz_dw_ac_ballistic_tb, rel_tol=1e-3)
    assert res8.dz_dw_ac_full > 11.0
    assert res8.ac_over_dc_dw_gain > 2200.0
    assert res8.ac_dw_over_bulk_gain > 1.5e5



