"""Verification suite for ``papers/dst-weak-interaction.tex``.

Cross-checks the algebraic theorems, discrete-lattice separation, symbolic
limits, and astrophysical benchmarks in ``papers/dst-weak-interaction.tex``
against the Lean 4 positive source
``DoubleSpacetimeTheory/Algebra/WeakAlgebra.lean`` and the shared module
``calc/weak_interaction.py``:

1. Section 2: Cl(3,1) real 4x4 representation, left-action Lorentz centralizer
   No-Go (dim = 2), real idempotent chirality Gamma_5 = L_I R_B and V-A
   coupling, exact R-*-algebra isomorphism Phi: M_2(C) -> Z_{Cl(3,1)}(B),
   spin-commuting u(2) = su(2) + u(1), nilpotent ladder operators J_±,
   four-sector orthogonal decomposition and V-A selection rules, and discrete
   symmetries P, T_arrow, C_dual, CP.
2. Section 3: Discrete dual lattice (4 ∤ N) null exclusion, mod 2 non-commuting
   pair s(2) = 1, half-turn involution T_{1/2} flipping Omega_k -> -Omega_k,
   and step-like causal-polarity chiral switch P_weak(Omega) across Omega > 0
   and Omega < 0.
3. Section 4: Symbolic 1PN weak-field expansion and barrier slope alpha_0;
   Benchmark 1 (SN 1987A, 1.4 M_sun, Table 2); Benchmark 2 (massive core
   collapse 3 and 10 M_sun, Table 3, analytic vs log-grid quadrature, Layer 2
   Omega < 0 spectral split); Benchmark 3 (Vela-class pulsar cooling Table 4,
   branch-invariant glitch waiting time, and residual-heat evacuation).
"""

from __future__ import annotations

import math

import numpy as np
import pytest
import sympy as sp

from calc.mhd_pulsar import R0_OVER_LG, reference_star
from calc.weak_interaction import (
    ALPHA_0,
    U_CRIT,
    a0_complex_yukawa_op,
    acomm,
    admissible_delta_n,
    anticentralizer_b_basis,
    barrier_crossing_metrics,
    barrier_matter_locking_max_mixing,
    barrier_neutrino_oscillation_metrics,
    bimodule_dirac_ops,
    centralizer_dimension,
    ckm_matrix,
    cl31_basis,
    comm,
    conj_lr,
    electric_charge_op,
    electroweak_mass_matrix,
    electroweak_ops,
    generation_anomaly_summary,
    h_omega_chiral_msw_barrier,
    h_omega_oblique_barrier_scattering,
    h_omega_oblique_flux_averages,
    h_omega_oblique_slab_scattering,
    h_omega_seesaw_barrier_scattering,
    h_omega_seesaw_bogoliubov,
    h_omega_smooth_tanh_reflection,
    h_omega_spin_orbit_adiabatic_flip,
    h_omega_varying_omega_spin_polarization,
    h_omega_weyl_msw_oblique,
    hyper_k_branch_a2_yields,
    hypercharge_op,
    jarlskog_from_yukawa,
    lattice_half_turn_omega,
    layer2_spectral_split,
    left_op,
    mod2_noncommuting_pair,
    neutral_current_op,
    one_loop_ew_rg_running,
    p_weak_operator,
    pauli_matrices,
    phi_m2c,
    psi_cl31,
    right_op,
    signed_time_msw_gradient_profile,
    sn1987a_chirality_benchmark,
    two_pathway_cp_asymmetry,
    type_i_seesaw_masses,
    vela_cooling_zones,
    vela_glitch_budget,
    weak_bimodule_ops,
    weak_kraus_ops,
)
from verify.tolerances import assert_abs_close, assert_rel_close


def _assert_complex_close(actual: np.ndarray, expected: np.ndarray, *, abs_tol: float = 1e-12) -> None:
    """Compare complex arrays elementwise on both real and imaginary parts."""
    assert_abs_close(np.real(actual), np.real(expected), abs_tol=abs_tol)
    assert_abs_close(np.imag(actual), np.imag(expected), abs_tol=abs_tol)


def test_section2_cl31_metric_and_centralizers() -> None:
    """Verify Cl(3,1) metric, pseudoscalar/dual bivector, and centralizer dimensions."""
    b = cl31_basis()
    i4 = np.eye(4)
    eta = np.diag([-1.0, 1.0, 1.0, 1.0])

    for mu in range(4):
        for nu in range(4):
            assert_abs_close(acomm(b.vectors[mu], b.vectors[nu]), 2.0 * eta[mu, nu] * i4)

    assert_abs_close(b.i_vol @ b.i_vol, -i4)
    assert_abs_close(b.b_dual @ b.b_dual, -i4)
    assert_abs_close(comm(b.i_vol, b.b_dual), np.zeros((4, 4)))

    # Theorem 2.1 (Left-Action No-Go): dim_R Z_{Cl(3,1)}(so(3,1)) = 2
    assert centralizer_dimension(b.bivectors) == 2
    assert centralizer_dimension([b.e0 @ b.e1, b.e1 @ b.e2, b.e2 @ b.e3]) == 2
    # Right centralizer of B = e1 e2 has real dimension 8 (≅ M_2(C))
    assert centralizer_dimension([b.b_dual]) == 8


def test_section2_chirality_va_and_discrete_symmetries() -> None:
    """Verify Gamma_5 = L_I R_B, V-A expansion, and P/T_arrow/C_dual/CP laws."""
    b = cl31_basis()
    ops = weak_bimodule_ops(b)
    i4 = np.eye(4)
    i16 = np.eye(16)
    z16 = np.zeros((16, 16))

    assert_abs_close(ops.gamma5 @ ops.gamma5, i16)
    assert_abs_close(ops.p_l @ ops.p_l, ops.p_l)
    assert_abs_close(ops.p_r @ ops.p_r, ops.p_r)
    assert_abs_close(ops.p_l @ ops.p_r, z16)
    assert_abs_close(ops.p_r @ ops.p_l, z16)
    assert_abs_close(ops.p_l + ops.p_r, i16)

    for bv in b.bivectors:
        assert_abs_close(comm(ops.gamma5, left_op(bv)), z16)
    for e_mu in b.vectors:
        assert_abs_close(acomm(ops.gamma5, left_op(e_mu)), z16)
        va_rhs = 0.5 * (left_op(e_mu) + left_op(b.i_vol @ e_mu) @ right_op(b.b_dual))
        assert_abs_close(left_op(e_mu) @ ops.p_l, va_rhs)

    # Discrete symmetries on Gamma_5 and P_L
    assert_abs_close(b.u_p @ b.u_p_inv, i4)
    assert_abs_close(b.u_t @ b.u_t_inv, i4)
    assert_abs_close(b.u_c @ b.u_c_inv, i4)

    g5_p = conj_lr(ops.gamma5, b.u_p, b.u_p_inv, b.u_p, b.u_p_inv)
    g5_t = conj_lr(ops.gamma5, b.u_t, b.u_t_inv, b.u_t, b.u_t_inv)
    g5_c = conj_lr(ops.gamma5, i4, i4, b.u_c, b.u_c_inv)
    g5_cp = conj_lr(g5_p, i4, i4, b.u_c, b.u_c_inv)

    assert_abs_close(g5_p, -ops.gamma5)
    assert_abs_close(g5_t, -ops.gamma5)
    assert_abs_close(g5_c, -ops.gamma5)
    assert_abs_close(g5_cp, ops.gamma5)
    assert_abs_close(conj_lr(ops.p_l, b.u_p, b.u_p_inv, b.u_p, b.u_p_inv), ops.p_r)


def test_section2_m2c_star_isomorphism_and_basis() -> None:
    """Verify Phi: M_2(C) -> Z_{Cl(3,1)}(B) R-*-isomorphism, traces, and Pauli images."""
    b = cl31_basis()
    s0, s1, s2, s3 = pauli_matrices()

    assert_abs_close(phi_m2c(s0), np.eye(4))
    assert_abs_close(phi_m2c(s0), b.h0)
    assert_abs_close(phi_m2c(s1), b.h1)
    assert_abs_close(phi_m2c(s2), b.h2)
    assert_abs_close(phi_m2c(s3), b.h3)
    assert_abs_close(phi_m2c(1.0j * s0), b.t0)
    assert_abs_close(phi_m2c(1.0j * s1), b.t3)
    assert_abs_close(phi_m2c(1.0j * s2), b.i_vol)
    assert_abs_close(phi_m2c(1.0j * s3), b.t1)

    # Symmetric (Hermitian) vs skew-symmetric (u(2)) and traceless (su(2))
    for h_mat in (b.h0, b.h1, b.h2, b.h3):
        assert_abs_close(h_mat.T, h_mat)
    for t_mat in (b.t0, b.t3, b.i_vol, b.t1):
        assert_abs_close(t_mat.T, -t_mat)
    for su2_mat in (b.t3, b.i_vol, b.t1):
        assert_abs_close(float(np.trace(b.b_dual @ su2_mat)), 0.0)
    assert_abs_close(float(np.trace(b.b_dual @ b.t0)), -4.0)

    # Multiplicative, *-preserving, trace-preserving, and invertible on random M_2(C) matrices
    rng = np.random.default_rng(42)
    for _ in range(10):
        m = rng.normal(size=(2, 2)) + 1.0j * rng.normal(size=(2, 2))
        n = rng.normal(size=(2, 2)) + 1.0j * rng.normal(size=(2, 2))
        pm = phi_m2c(m)
        pn = phi_m2c(n)
        assert_abs_close(phi_m2c(m @ n), pm @ pn)
        assert_abs_close(phi_m2c(m.conj().T), pm.T)
        assert_abs_close(comm(pm, b.b_dual), np.zeros((4, 4)))
        _assert_complex_close(psi_cl31(pm), m)
        assert_abs_close(float(np.trace(pm)), 2.0 * float(np.real(np.trace(m))))
        assert_abs_close(float(np.trace(b.b_dual @ pm)), -2.0 * float(np.imag(np.trace(m))))


def test_section2_u2_ladder_and_four_sector_selection_rules() -> None:
    """Verify spin-commuting u(2), nilpotent J_±, vector charge, and 4-sector V-A rules."""
    b = cl31_basis()
    ops = weak_bimodule_ops(b)
    i4 = np.eye(4)
    i16 = np.eye(16)
    z16 = np.zeros((16, 16))

    # Compact right-action u(2) = su(2) + u(1)
    assert_abs_close(b.t2, -b.i_vol)
    for t_mat in (b.t0, b.t1, b.t2, b.t3):
        assert_abs_close(t_mat @ t_mat, -i4)
        assert_abs_close(comm(b.b_dual, t_mat), np.zeros((4, 4)))

    assert_abs_close(comm(ops.r1, ops.r2), ops.r3)
    assert_abs_close(comm(ops.r2, ops.r3), ops.r1)
    assert_abs_close(comm(ops.r3, ops.r1), ops.r2)
    for r_a in (ops.r1, ops.r2, ops.r3):
        assert_abs_close(comm(ops.r0, r_a), z16)
    for bv in b.bivectors:
        for r_alpha in (ops.r0, ops.r1, ops.r2, ops.r3):
            assert_abs_close(comm(r_alpha, left_op(bv)), z16)

    # Hermitian weak isospin and nilpotent ladder operators J_±
    assert_abs_close(ops.i_eff @ ops.i_eff, -i16)
    assert_abs_close(ops.j1, -0.5 * right_op(b.e3))
    assert_abs_close(ops.j2, 0.5 * right_op(b.e0 @ b.e3))
    assert_abs_close(ops.j3, 0.5 * right_op(b.e0 @ b.e1 @ b.e2))
    assert_abs_close(ops.j3 @ ops.j3, 0.25 * i16)

    assert_abs_close(ops.j_plus, -0.5 * right_op(b.e3 - b.i_vol))
    assert_abs_close(ops.j_minus, -0.5 * right_op(b.e3 + b.i_vol))
    assert_abs_close(ops.j_plus @ ops.j_plus, z16)
    assert_abs_close(ops.j_minus @ ops.j_minus, z16)
    assert_abs_close(comm(ops.j3, ops.j_plus), ops.j_plus)
    assert_abs_close(comm(ops.j3, ops.j_minus), -ops.j_minus)
    assert_abs_close(comm(ops.j_plus, ops.j_minus), 2.0 * ops.j3)
    assert_abs_close(acomm(ops.j_plus, ops.j_minus), i16)
    assert_abs_close(comm(ops.gamma5, ops.j_plus), z16)
    assert_abs_close(comm(ops.gamma5, ops.j_minus), z16)

    # Parity-preserving vector charge backbone
    assert_abs_close(ops.p_l @ ops.j3 + ops.p_r @ ops.j3, ops.j3)
    assert_abs_close(comm(ops.j3, ops.gamma5), z16)

    # Four-sector orthogonal decomposition and V-A selection rules
    assert_abs_close(ops.j_plus @ ops.j_minus, ops.p_up)
    assert_abs_close(ops.j_minus @ ops.j_plus, ops.p_dn)
    sectors = (ops.p_lu, ops.p_ld, ops.p_ru, ops.p_rd)
    assert_abs_close(sum(sectors), i16)
    for idx_i, pi in enumerate(sectors):
        for idx_j, pj in enumerate(sectors):
            assert_abs_close(pi @ pj, pi if idx_i == idx_j else z16)
        assert_abs_close(float(np.trace(pi)), 4.0)

    assert_abs_close(ops.p_l @ ops.j_plus @ ops.p_r, z16)
    assert_abs_close(ops.p_l @ ops.j_plus @ ops.p_up, z16)
    for e_mu in b.vectors:
        va_cc = left_op(e_mu) @ ops.p_l @ ops.j_plus
        assert_abs_close(ops.p_ru @ va_cc, va_cc)


def test_section3_discrete_lattice_and_causal_polarity_switch() -> None:
    """Verify 4 ∤ N null exclusion, mod 2 s(2) = 1, half-turn flip, and P_weak(Omega)."""
    # Reject 4 | N and N <= 4
    for bad_n in (0, 2, 4, 8, 12, 1000, 10000):
        with pytest.raises(ValueError):
            admissible_delta_n(bad_n)

    # Odd branch and even-odd branch angular margins
    assert_abs_close(admissible_delta_n(1001), math.pi / 2002.0)
    assert_abs_close(admissible_delta_n(6), math.pi / 6.0)
    assert_abs_close(admissible_delta_n(2_000_002), math.pi / 2_000_002)

    # Surviving mod 2 non-commuting pair on ell^2(Z/2Z)
    _, _, c2, s2 = mod2_noncommuting_pair()
    _, _, sy, _ = pauli_matrices()
    _assert_complex_close(c2, 0.5j * sy)
    assert_abs_close(s2, 1.0)

    # Half-turn involution flips Omega_k -> -Omega_k on every site (N ≡ 2 mod 4)
    for n_val in (6, 10, 14):
        om_orig, om_flip, z_mat, _, z_flip = lattice_half_turn_omega(n_val)
        _assert_complex_close(z_flip, -z_mat)
        assert_abs_close(om_flip, -om_orig)
        assert np.all(np.abs(om_orig) >= math.sin(admissible_delta_n(n_val)) - 1e-12)

    # Causal-polarity chiral switch P_weak(Omega) across positive and negative time
    ops = weak_bimodule_ops()
    i16 = np.eye(16)
    for om_val in (0.858, 0.01, -0.05, -0.758):
        pw = p_weak_operator(om_val, ops)
        pw_neg = p_weak_operator(-om_val, ops)
        assert_abs_close(pw @ pw, pw)
        assert_abs_close(pw + pw_neg, i16)
        assert_abs_close(pw, ops.p_l if om_val > 0 else ops.p_r)


def test_section4_symbolic_weak_field_and_barrier_slope() -> None:
    """Verify 1PN expansion Omega^2 = 1 - 2U + 2U^2 + O(U^3) and exact alpha_0."""
    u = sp.Symbol("U", real=True, nonnegative=True)
    beta_expr = sp.sqrt(2) * sp.asinh(sp.sqrt(u))
    om_sq_series = sp.series(sp.cos(beta_expr) ** 2, u, 0, 4).removeO()
    assert sp.simplify(om_sq_series - (1 - 2 * u + 2 * u**2 - sp.Rational(8, 5) * u**3)) == 0

    # Exact barrier slope alpha_0 = dOmega / d(r / ell_G) at r = r_0
    r_hat = sp.Symbol("r_hat", real=True, positive=True)
    om_r = sp.cos(sp.sqrt(2) * sp.asinh(sp.sqrt(1 / r_hat)))
    u_crit_sym = sp.sinh(sp.pi / (2 * sp.sqrt(2))) ** 2
    d_om_dr = sp.diff(om_r, r_hat).subs(r_hat, 1 / u_crit_sym)
    alpha0_sym = float(sp.N(d_om_dr, 20))
    assert_abs_close(ALPHA_0, alpha0_sym, abs_tol=1e-12)
    assert_abs_close(U_CRIT, 1.832266, abs_tol=1e-6)
    assert_abs_close(R0_OVER_LG, 0.545772, abs_tol=1e-6)
    assert_abs_close(ALPHA_0, 1.042079, abs_tol=1e-6)


def test_section4_benchmark1_sn1987a() -> None:
    """Verify Benchmark 1 (SN 1987A, 1.4 M_sun, Table 2) and continuous-mixing exclusion."""
    bm = sn1987a_chirality_benchmark(mass_solar=1.4)
    assert_rel_close(bm.ell_g_m / 1e3, 2.067, rel_tol=1e-3)
    assert_rel_close(bm.r_sat_m / 1e3, 13.50, rel_tol=1e-3)

    expected_table2 = (
        # (U, beta, Omega, Omega^2, (1 - Omega)/2)
        (0.153, 0.540, 0.858, 0.736, 0.071),
        (0.230, 0.654, 0.794, 0.630, 0.103),
        (0.495, 0.927, 0.600, 0.360, 0.200),
    )
    for row, (u_e, b_e, om_e, om2_e, gr_e) in zip(bm.rows, expected_table2):
        assert row.u < U_CRIT
        assert row.omega > 0.0
        assert_abs_close(row.u, u_e, abs_tol=1e-3)
        assert_abs_close(row.beta, b_e, abs_tol=1e-3)
        assert_abs_close(row.omega, om_e, abs_tol=1e-3)
        assert_abs_close(row.omega_sq, om2_e, abs_tol=1e-3)
        assert_abs_close(row.g_r_continuous, gr_e, abs_tol=1e-3)

    assert_abs_close(bm.tan2_center, 0.115, abs_tol=1e-3)
    assert_abs_close(bm.tan4_center, 0.013, abs_tol=1e-3)
    assert 70.0 < bm.tau_r_weight < 85.0
    assert 680.0 < bm.tau_r_amp < 705.0


def test_section4_benchmark2_massive_collapse() -> None:
    """Verify Benchmark 2 (3 M_sun, 10 M_sun, Table 3) and Layer-2 spectral split."""
    s3 = reference_star(3.0)
    s10 = reference_star(10.0)
    assert_rel_close(s3.ell_g / 1e3, 4.430, rel_tol=1e-3)
    assert_rel_close(s3.tau_0 * 1e6, 14.78, rel_tol=1e-3)
    assert_rel_close(s10.ell_g / 1e3, 14.77, rel_tol=1e-3)
    assert_rel_close(s10.tau_0 * 1e6, 49.26, rel_tol=1e-3)

    de2 = 3.0e46  # Representative secondary energy release [J]
    assert_rel_close(de2 / (0.25 * s3.mc2_j), 0.224, rel_tol=1e-2)

    expected_table3 = (
        # (N_odd, 3Ms t_cross, 3Ms t_echo, 3Ms L_peak, 10Ms t_cross, 10Ms t_echo, ln(1/sin d))
        (1_001, 9.04e-3, 3.61e-2, 8.30e47, 3.01e-2, 0.120, 6.46),
        (10_001, 9.03e-2, 0.361, 8.31e46, 0.301, 1.204, 8.76),
        (100_001, 0.903, 3.61, 8.31e45, 3.01, 12.04, 11.06),
        (1_000_001, 9.03, 36.1, 8.31e44, 30.1, 120.4, 13.36),
    )
    for n_val, tc3, te3, lp3, tc10, te10, lnf in expected_table3:
        m3 = barrier_crossing_metrics(3.0, n_val)
        m10 = barrier_crossing_metrics(10.0, n_val)
        assert_rel_close(m3.t_cross_analytic_s, tc3, rel_tol=1e-2)
        assert_rel_close(m3.t_echo_analytic_s, te3, rel_tol=1e-2)
        assert_rel_close(de2 / m3.t_echo_analytic_s, lp3, rel_tol=1e-2)
        assert_rel_close(m10.t_cross_analytic_s, tc10, rel_tol=1e-2)
        assert_rel_close(m10.t_echo_analytic_s, te10, rel_tol=1e-2)
        assert_abs_close(m3.tau_log_factor, lnf, abs_tol=0.02)
        # Analytic leading term agrees with exact constitutive numerical quadrature within 3%
        assert_rel_close(m3.t_cross_numeric_s, m3.t_cross_analytic_s, rel_tol=0.03)
        assert m3.t_cross_analytic_s < m3.t_upper_s

    # Layer-2 (Omega < 0) recovery and direct-escape spectral split
    l2_rows = layer2_spectral_split()
    expected_om = (-0.050, -0.180, -0.576, -0.758)
    for row, om_e in zip(l2_rows, expected_om):
        assert row.omega < 0.0
        assert_abs_close(row.omega, om_e, abs_tol=1e-3)
    assert_abs_close(l2_rows[2].e_inf_min_mev, 17.3, abs_tol=0.2)
    assert_abs_close(l2_rows[3].e_inf_max_mev, 37.9, abs_tol=0.2)


def test_section4_benchmark3_vela_cooling_and_branch_invariant_glitches() -> None:
    """Verify Benchmark 3 (Vela pulsar cooling Table 4, branch invariance, burst cooling)."""
    jr, l1, l2 = vela_cooling_zones(mass_solar=1.4)

    # Barrier JR shell weak freezing: Omega^2 ~ 2.54e-17, V ~ 1.60e2 m^3
    assert_rel_close(jr.volume_m3, 1.60e2, rel_tol=1e-2)
    assert_rel_close(jr.omega_sq, 2.54e-17, rel_tol=1e-2)
    assert_rel_close(jr.luminosities_w[0.2], 1.04e8, rel_tol=2e-2)
    assert_rel_close(jr.luminosities_w[0.3], 1.19e9, rel_tol=2e-2)
    assert_rel_close(jr.luminosities_w[0.5], 2.54e10, rel_tol=2e-2)
    assert_rel_close(jr.luminosities_w[1.0], 1.63e12, rel_tol=2e-2)

    # Layer 1 bulk (mURCA)
    assert_rel_close(l1.volume_m3, 4.19e12, rel_tol=1e-2)
    assert_rel_close(l1.luminosities_w[0.2], 6.43e26, rel_tol=2e-2)
    assert_rel_close(l1.luminosities_w[0.3], 1.65e28, rel_tol=2e-2)
    assert_rel_close(l1.luminosities_w[0.5], 9.82e29, rel_tol=2e-2)
    assert_rel_close(l1.luminosities_w[1.0], 2.51e32, rel_tol=2e-2)

    # Layer 2 chaotic sea (dURCA)
    assert_rel_close(l2.volume_m3, 6.02e9, rel_tol=1e-2)
    assert_rel_close(l2.luminosities_w[0.2], 2.63e31, rel_tol=2e-2)
    assert_rel_close(l2.luminosities_w[0.3], 3.00e32, rel_tol=2e-2)
    assert_rel_close(l2.luminosities_w[0.5], 6.43e33, rel_tol=2e-2)
    assert_rel_close(l2.luminosities_w[1.0], 4.12e35, rel_tol=2e-2)

    # Exact branch invariance for |Delta P / P|_min ≈ 2.0e-6:
    # Odd branch N = 2,000,001 (Delta N = -2) vs Even-odd branch N = 4,000,002 (Delta N = -4)
    b_odd_2e6 = vela_glitch_budget(n_lattice=2_000_001, m_shell_over_m=1e-2, l_nu_target_w=5.0e31)
    b_even_4e6 = vela_glitch_budget(n_lattice=4_000_002, m_shell_over_m=1e-2, l_nu_target_w=5.0e31)
    assert b_odd_2e6.abs_delta_n_min == 2
    assert b_even_4e6.abs_delta_n_min == 4
    assert_rel_close(b_odd_2e6.delta_n_rad, b_even_4e6.delta_n_rad, rel_tol=1e-6)
    assert_rel_close(b_odd_2e6.min_glitch_amp, b_even_4e6.min_glitch_amp, rel_tol=1e-6)
    assert_rel_close(b_odd_2e6.min_glitch_amp, 2.0e-6, rel_tol=1e-5)
    assert_rel_close(b_odd_2e6.dt_glitch_yr, 3.13, rel_tol=1e-2)
    assert_rel_close(b_odd_2e6.dt_glitch_yr, b_even_4e6.dt_glitch_yr, rel_tol=1e-6)
    assert_rel_close(b_odd_2e6.t9_l2, 0.2225, rel_tol=1e-2)
    assert_rel_close(b_odd_2e6.t_cool_burst_s, 2.43, rel_tol=1e-2)
    assert_rel_close(b_odd_2e6.t_cross_s, 8.42, rel_tol=1e-2)
    assert_rel_close(b_odd_2e6.t_cross_s, b_even_4e6.t_cross_s, rel_tol=1e-6)

    # Matching Vela proper-time JR shell threshold (dst-mhd-pulser.tex, |Delta P/P|_min ≈ 4.0e-6):
    # Odd branch N = 1,000,001 (Delta N = -2) vs Even-odd branch N = 2,000,002 (Delta N = -4)
    b_odd_1e6 = vela_glitch_budget(n_lattice=1_000_001, m_shell_over_m=1e-2, l_nu_target_w=1.0e32)
    b_even_2e6 = vela_glitch_budget(n_lattice=2_000_002, m_shell_over_m=1e-2, l_nu_target_w=1.0e32)
    assert_rel_close(b_odd_1e6.min_glitch_amp, 4.0e-6, rel_tol=1e-5)
    assert_rel_close(b_even_2e6.min_glitch_amp, 4.0e-6, rel_tol=1e-5)
    assert_rel_close(b_even_2e6.t_cross_s, 4.21, rel_tol=1e-2)
    assert_rel_close(b_even_2e6.dt_glitch_yr, 3.15, rel_tol=1e-2)
    assert_rel_close(b_even_2e6.t9_l2, 0.250, rel_tol=1e-2)


def test_chiral_electroweak_algebra_sterile_nu_r_and_anomalies() -> None:
    """Verify su(2)_L + u(1)_Y, neutral current Q_Z, sterile nu_R, and anomaly cancellation."""
    ops = weak_bimodule_ops()
    ew = electroweak_ops(ops)
    z16 = np.zeros((16, 16))

    # Left-handed su(2)_L algebra and decoupling from V_R
    assert_abs_close(comm(ew.t_l1, ew.t_l2), ops.i_eff @ ew.t_l3)
    assert_abs_close(comm(ew.t_l2, ew.t_l3), ops.i_eff @ ew.t_l1)
    assert_abs_close(comm(ew.t_l3, ew.t_l1), ops.i_eff @ ew.t_l2)
    for tl in (ew.t_l1, ew.t_l2, ew.t_l3):
        assert_abs_close(tl @ ops.p_r, z16)
        assert_abs_close(comm(tl, ew.y_r), z16)

    # Gell-Mann-Nishijima Q = T_L^3 + Y and neutral current Q_Z decomposition
    for y0 in (-0.5, 1.0 / 6.0):
        y_op = hypercharge_op(y0, ops)
        q_op = electric_charge_op(y0, ops)
        assert_abs_close(ew.t_l3 + y_op, q_op)
        assert_abs_close(comm(q_op, ops.gamma5), z16)
        sw2 = 0.23122
        qz_op = neutral_current_op(sw2, y0, ops)
        q_vec = (0.5 - sw2) * ops.j3 - sw2 * y0 * np.eye(16)
        q_ax = -0.5 * ops.gamma5 @ ops.j3
        assert_abs_close(qz_op, q_vec + q_ax)
        assert_abs_close(comm(q_vec, ops.gamma5), z16)

    # Exact sterility of the right-handed neutrino V_{R,up} in the lepton sector (y_0 = -1/2)
    y_lep = hypercharge_op(-0.5, ops)
    q_lep = electric_charge_op(-0.5, ops)
    qz_lep = neutral_current_op(0.23122, -0.5, ops)
    for op in (ew.t_l1, ew.t_l2, ew.t_l3, y_lep, q_lep, qz_lep):
        assert_abs_close(op @ ops.p_ru, z16)

    # Generation anomaly cancellation & algebraic sin^2(theta_W) = 3/8 at N_c = 3, y_q = 1/6
    anom3 = generation_anomaly_summary(n_colors=3, y_q=1.0 / 6.0)
    assert_abs_close(anom3.su2_sq_u1, 0.0)
    assert_abs_close(anom3.grav_sq_u1, 0.0)
    assert_abs_close(anom3.color_sq_u1, 0.0)
    assert_abs_close(anom3.u1_cubed, 0.0)
    assert_abs_close(anom3.sin2_theta_w_alg, 3.0 / 8.0)

    # Non-3 color count breaks [SU(2)_L]^2 U(1)_Y and [U(1)_Y]^3 when y_q = 1/6
    anom2 = generation_anomaly_summary(n_colors=2, y_q=1.0 / 6.0)
    assert abs(anom2.su2_sq_u1) > 0.1
    assert abs(anom2.u1_cubed) > 0.1
    assert_abs_close(anom2.grav_sq_u1, 0.0)
    assert_abs_close(anom2.color_sq_u1, 0.0)


def test_anticentralizer_higgs_breaking_and_exact_rho_one() -> None:
    """Verify Cl(3,1) = Z(B) + A(B), Z(B) mixing No-Go, A_0(B) mass matrix, and exact rho = 1."""
    b = cl31_basis()
    ops = weak_bimodule_ops(b)
    ew = electroweak_ops(ops)
    neutral, charged = anticentralizer_b_basis(b)
    z4 = np.zeros((4, 4))
    z16 = np.zeros((16, 16))

    # All 8 anticentralizer basis elements anticommute with B and yield Lorentz-scalar chiral flippers
    for mat in neutral + charged:
        assert_abs_close(acomm(mat, b.b_dual), z4)
        rx = right_op(mat)
        assert_abs_close(acomm(ops.gamma5, rx), z16)
        for e_mu in b.vectors:
            assert_abs_close(comm(left_op(e_mu), rx), z16)

    # Neutral A_0(B) commutes with J_3 (preserving Q), charged A_pm(B) anticommutes with J_3
    for mat in neutral:
        assert_abs_close(comm(ops.j3, right_op(mat)), z16)
    for mat in charged:
        assert_abs_close(acomm(ops.j3, right_op(mat)), z16)

    # Full 16D completeness: 8 basis matrices of Z(B) + 8 basis matrices of A(B) have rank 16
    z_basis = (b.h0, b.h1, b.h2, b.h3, b.t0, b.t3, b.i_vol, b.t1)
    all_vecs = np.column_stack([m.ravel() for m in (*z_basis, *neutral, *charged)])
    assert np.linalg.matrix_rank(all_vecs) == 16

    # Mixing No-Go inside Z(B): Tr([T_L^3, R_Z]^T [Y_R, R_Z]) = 0 for arbitrary Z in Z(B)
    rng = np.random.default_rng(2026)
    for _ in range(8):
        z_rand = sum(float(c) * zm for c, zm in zip(rng.normal(size=8), z_basis))
        c_tl3 = comm(ew.t_l3, right_op(z_rand))
        c_yr = comm(ew.y_r, right_op(z_rand))
        assert_abs_close(float(np.trace(c_tl3.T @ c_yr)), 0.0)

    # Exact mass-squared matrix and tree-level rho = 1 for arbitrary neutral vacuum A_0 in A_0(B)
    g_val, gp_val = 0.652, 0.357
    for _ in range(8):
        coeffs = rng.normal(size=4)
        v0_sq = float(np.sum(coeffs**2))
        a0 = sum(float(c) * nm for c, nm in zip(coeffs, neutral))
        spec = electroweak_mass_matrix(a0, g_val, gp_val, ops)
        assert_abs_close(spec.m_gamma_sq, 0.0)
        assert_abs_close(spec.m_w_sq, 4.0 * (g_val**2) * v0_sq)
        assert_abs_close(spec.m_z_sq, 4.0 * (g_val**2 + gp_val**2) * v0_sq)
        assert_abs_close(spec.rho_param, 1.0)
        # Photon eigenvector (0, 0, g', g) is in the exact kernel
        photon_vec = np.array([0.0, 0.0, gp_val, g_val])
        assert_abs_close(spec.mass_sq_matrix @ photon_vec, np.zeros(4))

    # Generic mixed neutral + charged condensate breaks U(1)_em (photon becomes massive)
    a_mix = 1.1 * neutral[0] - 0.6 * neutral[2] + 0.5 * charged[0] + 0.4 * charged[3]
    spec_mix = electroweak_mass_matrix(a_mix, g_val, gp_val, ops)
    assert spec_mix.m_gamma_sq > 0.1
    assert np.linalg.det(spec_mix.mass_sq_matrix) > 0.0


def test_extended_discrete_symmetries_on_weak_multiplet() -> None:
    """Verify full action of P, T_arrow, C_dual, C_weak, C_weak P, and C_dual T_arrow."""
    b = cl31_basis()
    ops = weak_bimodule_ops(b)
    ew = electroweak_ops(ops)
    i4 = np.eye(4)

    u_cw = b.e1 @ b.e3
    u_cw_inv = -u_cw
    assert_abs_close(u_cw @ u_cw_inv, i4)

    # C_dual (e1): flips Gamma5 and i_eff, fixes J_3
    assert_abs_close(conj_lr(ops.gamma5, i4, i4, b.u_c, b.u_c_inv), -ops.gamma5)
    assert_abs_close(conj_lr(ops.i_eff, i4, i4, b.u_c, b.u_c_inv), -ops.i_eff)
    assert_abs_close(conj_lr(ops.j3, i4, i4, b.u_c, b.u_c_inv), ops.j3)

    # C_weak (e1 e3): flips Gamma5, i_eff, AND J_3, and swaps J_+ <-> -J_-
    assert_abs_close(conj_lr(ops.gamma5, i4, i4, u_cw, u_cw_inv), -ops.gamma5)
    assert_abs_close(conj_lr(ops.i_eff, i4, i4, u_cw, u_cw_inv), -ops.i_eff)
    assert_abs_close(conj_lr(ops.j3, i4, i4, u_cw, u_cw_inv), -ops.j3)
    assert_abs_close(conj_lr(ops.j_plus, i4, i4, u_cw, u_cw_inv), -ops.j_minus)
    assert_abs_close(conj_lr(ew.t_l3, i4, i4, u_cw, u_cw_inv), -ew.y_r)

    # C_weak P: preserves Gamma5 (P_L -> P_L), conjugates i_eff, flips J_3, swaps P_L J_+ <-> P_L J_-
    u_cp_r = b.u_p @ u_cw
    u_cp_r_inv = u_cw_inv @ b.u_p_inv
    assert_abs_close(conj_lr(ops.gamma5, b.u_p, b.u_p_inv, u_cp_r, u_cp_r_inv), ops.gamma5)
    assert_abs_close(conj_lr(ops.i_eff, b.u_p, b.u_p_inv, u_cp_r, u_cp_r_inv), -ops.i_eff)
    assert_abs_close(conj_lr(ops.j3, b.u_p, b.u_p_inv, u_cp_r, u_cp_r_inv), -ops.j3)
    assert_abs_close(
        conj_lr(ops.p_l @ ops.j_plus, b.u_p, b.u_p_inv, u_cp_r, u_cp_r_inv),
        ops.p_l @ ops.j_minus,
    )

    # C_dual T_arrow (Branch A2 algebraic realization): reverses L_e0, preserves Gamma5,
    # conjugates i_eff, flips J_3 -> -J_3, and swaps J_+ <-> -J_-
    u_ct_r = b.u_t @ b.u_c
    u_ct_r_inv = b.u_c_inv @ b.u_t_inv
    assert_abs_close(conj_lr(left_op(b.e0), b.u_t, b.u_t_inv, u_ct_r, u_ct_r_inv), -left_op(b.e0))
    assert_abs_close(conj_lr(ops.gamma5, b.u_t, b.u_t_inv, u_ct_r, u_ct_r_inv), ops.gamma5)
    assert_abs_close(conj_lr(ops.i_eff, b.u_t, b.u_t_inv, u_ct_r, u_ct_r_inv), -ops.i_eff)
    assert_abs_close(conj_lr(ops.j3, b.u_t, b.u_t_inv, u_ct_r, u_ct_r_inv), -ops.j3)
    assert_abs_close(conj_lr(ops.j_plus, b.u_t, b.u_t_inv, u_ct_r, u_ct_r_inv), -ops.j_minus)


def test_exact_weak_kraus_channel_no_signaling_and_cp_asymmetry() -> None:
    """Verify exact closed-form Kraus evolution, chiral invariance, no-signaling, and CP asymmetry."""
    ops = weak_bimodule_ops()
    i16 = np.eye(16)
    rng = np.random.default_rng(99)
    a_mat = rng.normal(size=(16, 16)) + 1.0j * rng.normal(size=(16, 16))
    rho0 = a_mat @ a_mat.conj().T
    rho0 /= np.trace(rho0)

    for om_val in (0.794, -0.576):
        gamma_eff = abs(om_val) * 1.8
        t_val = 0.65
        k0, k1 = weak_kraus_ops(gamma_eff, t_val, om_val, ops)
        # Exact CPTP completeness K0^T K0 + K1^T K1 = I_16
        assert_abs_close(k0.T @ k0 + k1.T @ k1, i16)

        # Exact GKSL master-equation satisfaction
        p_w = p_weak_operator(om_val, ops)
        p_comp = p_weak_operator(-om_val, ops)
        l_op = math.sqrt(gamma_eff) * (p_w @ ops.j_plus)
        rho_t = k0 @ rho0 @ k0.T + k1 @ rho0 @ k1.T
        dt = 1.0e-7
        k0_p, k1_p = weak_kraus_ops(gamma_eff, t_val + dt, om_val, ops)
        k0_m, k1_m = weak_kraus_ops(gamma_eff, t_val - dt, om_val, ops)
        drho_dt = ((k0_p @ rho0 @ k0_p.T + k1_p @ rho0 @ k1_p.T) - (k0_m @ rho0 @ k0_m.T + k1_m @ rho0 @ k1_m.T)) / (2.0 * dt)
        lindblad_rhs = l_op @ rho_t @ l_op.T - 0.5 * (l_op.T @ l_op @ rho_t + rho_t @ l_op.T @ l_op)
        _assert_complex_close(drho_dt, lindblad_rhs, abs_tol=1e-7)

        # Strict invariance of the complementary chiral sector
        _assert_complex_close(p_comp @ rho_t @ p_comp, p_comp @ rho0 @ p_comp)

        # Exact bipartite no-signaling on an entangled 16 x 2 state
        psi_ab = rng.normal(size=(16, 2)) + 1.0j * rng.normal(size=(16, 2))
        psi_ab /= np.linalg.norm(psi_ab)
        rho_b_before = psi_ab.conj().T @ psi_ab
        rho_b_after = (k0 @ psi_ab).conj().T @ (k0 @ psi_ab) + (k1 @ psi_ab).conj().T @ (k1 @ psi_ab)
        _assert_complex_close(rho_b_after, rho_b_before)

    # Two-pathway CP asymmetry formula vs direct amplitude evaluation
    r_p, r_cp, diff = two_pathway_cp_asymmetry(
        omega_val=0.8, gamma1=1.2, gamma2=0.7, a1=0.9, a2=0.4, phi1=0.3, phi2=1.1, delta1=0.2, delta2=0.85
    )
    expected_diff = -4.0 * 0.8 * math.sqrt(1.2 * 0.7) * 0.9 * 0.4 * math.sin(0.3 - 1.1) * math.sin(0.2 - 0.85)
    assert_abs_close(diff, expected_diff)
    assert r_p > 0.0 and r_cp > 0.0
    # Single-pathway (a2 = 0) or real-mixing (phi1 = phi2) gives identically zero CP asymmetry
    assert_abs_close(two_pathway_cp_asymmetry(0.8, 1.2, 0.7, 0.9, 0.0, 0.3, 1.1, 0.2, 0.85)[2], 0.0)
    assert_abs_close(two_pathway_cp_asymmetry(0.8, 1.2, 0.7, 0.9, 0.4, 0.5, 0.5, 0.2, 0.85)[2], 0.0)


def test_signed_time_neutrino_dispersion_and_barrier_oscillations() -> None:
    """Verify exact Omega-cancellation in vacuum oscillations and 1/|Omega| MSW scaling."""
    # Symbolic wave-packet derivation: (dH/dm^2) / v_g = c^3 / (2 E), (dH/dV_CC) / v_g = 1 / (c Omega)
    e_s, p_s, m2_s, om_s, c_s, v_s = sp.symbols("E p m2 Omega c V_CC", positive=True)
    h_s = om_s * sp.sqrt(om_s**2 * c_s**2 * p_s**2 + m2_s * c_s**4) + om_s * v_s
    v_g = sp.diff(h_s, p_s)
    vac_rate = sp.simplify((sp.diff(h_s, m2_s) / v_g).subs({m2_s: 0, v_s: 0, p_s: e_s / (c_s * om_s**2)}))
    msw_rate = sp.simplify((sp.diff(h_s, v_s) / v_g).subs({m2_s: 0, v_s: 0, p_s: e_s / (c_s * om_s**2)}))
    assert sp.simplify(vac_rate - c_s**3 / (2 * e_s)) == 0
    assert sp.simplify(msw_rate - 1 / (c_s * om_s)) == 0

    # Numerical quadrature across 3 M_sun barrier for N = 10^3+1 through 10^6+1:
    # vacuum phase remains strictly O(1) and N-independent while naive c*t_cross grows linearly with N
    m_1e3 = barrier_neutrino_oscillation_metrics(3.0, 1_001, energy_mev=15.0, delta_m2_ev2=2.5e-3)
    m_1e6 = barrier_neutrino_oscillation_metrics(3.0, 1_000_001, energy_mev=15.0, delta_m2_ev2=2.5e-3)
    assert_rel_close(m_1e3.dphi_vac_numeric_rad, m_1e3.dphi_vac_analytic_rad, rel_tol=1e-6)
    assert_rel_close(m_1e6.dphi_vac_numeric_rad, m_1e6.dphi_vac_analytic_rad, rel_tol=1e-6)
    assert_rel_close(m_1e6.dphi_vac_numeric_rad, 0.9354, rel_tol=1e-3)
    assert_rel_close(m_1e3.dphi_vac_numeric_rad, m_1e6.dphi_vac_numeric_rad, rel_tol=5e-3)
    assert m_1e6.dphi_vac_naive_time_rad > 1.0e6
    assert_rel_close(m_1e6.rho_msw_flat_kgm3, 2.088e6, rel_tol=1e-2)
    assert_rel_close(m_1e6.rho_msw_barrier_floor_kgm3 / m_1e6.rho_msw_flat_kgm3, math.sin(admissible_delta_n(1_000_001)), rel_tol=1e-12)

    # Solar channel at 15 MeV across 3 M_sun barrier
    m_sol = barrier_neutrino_oscillation_metrics(3.0, 1_000_001, energy_mev=15.0, delta_m2_ev2=7.5e-5, cos_2theta=0.39)
    assert_rel_close(m_sol.dphi_vac_numeric_rad, 0.02806, rel_tol=1e-3)
    assert_rel_close(m_sol.rho_msw_flat_kgm3, 2.555e4, rel_tol=1e-2)


def test_three_generation_yukawa_gim_and_jarlskog_invariant() -> None:
    """Verify A_0(B) complex up/down splitting, GIM zero-FCNC, N_g=2 real det, and Jarlskog identity."""
    b = cl31_basis()
    ops = weak_bimodule_ops(b)
    e1, e2, e01, e02 = anticentralizer_b_basis(b)[0]

    # Exact complex up/down Yukawa basis inside A_0(B)
    re1 = right_op(e1)
    assert_abs_close(ops.p_up @ re1, 0.5 * right_op(e1 - e02))
    assert_abs_close(ops.i_eff @ (ops.p_up @ re1), 0.5 * right_op(e2 + e01))
    assert_abs_close(ops.p_dn @ re1, 0.5 * right_op(e1 + e02))
    assert_abs_close(ops.i_eff @ (ops.p_dn @ re1), 0.5 * right_op(e2 - e01))

    y_u_s = 1.3 - 0.7j
    y_d_s = -0.5 + 0.9j
    a0 = a0_complex_yukawa_op(y_u_s, y_d_s, b)
    expected_op = (
        (y_u_s.real * ops.p_up + y_u_s.imag * (ops.i_eff @ ops.p_up))
        + (y_d_s.real * ops.p_dn + y_d_s.imag * (ops.i_eff @ ops.p_dn))
    ) @ re1
    assert_abs_close(right_op(a0), expected_op)
    # Exact norm identity: v_0^2 = (1/4) Tr(A_0^T A_0) = (|y_u|^2 + |y_d|^2) / 2
    assert_abs_close(0.25 * float(np.trace(a0.T @ a0)), 0.5 * (abs(y_u_s) ** 2 + abs(y_d_s) ** 2))

    # Three-generation CKM, GIM neutrality, and exact Jarlskog determinant det([H_u, H_d]) = 2 i J_CP Delta_u Delta_d
    th12, th23, th13, delta_km = 0.22736, 0.04182, 0.00369, 1.144
    v_ckm = ckm_matrix(th12, th23, th13, delta_km)
    _assert_complex_close(v_ckm.conj().T @ v_ckm, np.eye(3))
    j_expected = (
        math.cos(th12)
        * math.cos(th23)
        * (math.cos(th13) ** 2)
        * math.sin(th12)
        * math.sin(th23)
        * math.sin(th13)
        * math.sin(delta_km)
    )
    assert_rel_close(j_expected, 3.081e-5, rel_tol=1e-3)

    rng = np.random.default_rng(2027)

    def _rand_u(n: int) -> np.ndarray:
        z = rng.normal(size=(n, n)) + 1.0j * rng.normal(size=(n, n))
        q, r = np.linalg.qr(z)
        d = np.diag(r)
        return q * (d / np.abs(d))

    u_ul = _rand_u(3)
    u_dl = u_ul @ v_ckm
    m_u = np.array([0.00216, 1.27, 172.69])
    m_d = np.array([0.00467, 0.0934, 4.18])
    y_u = u_ul @ np.diag(m_u) @ _rand_u(3).conj().T
    y_d = u_dl @ np.diag(m_d) @ _rand_u(3).conj().T
    det_c, du, dd, j_cp = jarlskog_from_yukawa(y_u, y_d)
    assert_abs_close(float(np.real(det_c)) / (2.0 * du * dd), 0.0, abs_tol=1e-10)
    assert_rel_close(j_cp, j_expected, rel_tol=1e-6)

    # N_g = 2 symbolic check: det([H_u, H_d]) is strictly real (zero CP-odd imaginary part)
    a1, a2, b1, b2, th, phi = sp.symbols("a1 a2 b1 b2 th phi", real=True)
    v2 = sp.Matrix([[sp.cos(th), sp.sin(th) * sp.exp(sp.I * phi)], [-sp.sin(th) * sp.exp(-sp.I * phi), sp.cos(th)]])
    c2 = sp.diag(a1, a2) * (v2 * sp.diag(b1, b2) * v2.H) - (v2 * sp.diag(b1, b2) * v2.H) * sp.diag(a1, a2)
    assert sp.simplify(c2.det() - sp.Rational(1, 4) * (a1 - a2) ** 2 * (b1 - b2) ** 2 * sp.sin(2 * th) ** 2) == 0


def test_one_loop_rg_running_and_seesaw_singlet_protection() -> None:
    """Verify 1-loop sin^2(theta_W) running from 3/8 and Type-I seesaw singlet protection on V_{R,up}."""
    rg1 = one_loop_ew_rg_running(n_higgs=1)
    rg2 = one_loop_ew_rg_running(n_higgs=2)

    assert_abs_close(rg1.b1 - rg1.b2, 109.0 / 15.0)
    assert_abs_close(rg2.b1 - rg2.b2, 36.0 / 5.0)
    # Direct desert running from Planck or DST charge scale ell_Q overshoots observed 0.23122
    assert_rel_close(rg1.sw2_from_planck, 0.1522, rel_tol=2e-3)
    assert_rel_close(rg1.sw2_from_charge_scale, 0.1383, rel_tol=2e-3)
    assert_rel_close(rg2.sw2_from_planck, 0.1543, rel_tol=2e-3)
    assert_rel_close(rg2.sw2_from_charge_scale, 0.1405, rel_tol=2e-3)
    # Exact alpha_1 = alpha_2 meeting scale lies in the 10^13 GeV Type-I seesaw band
    assert_rel_close(rg1.lambda_12_gev, 1.031e13, rel_tol=5e-3)
    assert_rel_close(rg2.lambda_12_gev, 1.305e13, rel_tol=5e-3)
    # Full 8D bidoublet (N_H = 2) shifts 3-coupling unification closer to observation
    assert_rel_close(rg1.sw2_three_unif, 0.2076, rel_tol=2e-3)
    assert_rel_close(rg2.sw2_three_unif, 0.2115, rel_tol=2e-3)
    assert rg2.sw2_three_unif > rg1.sw2_three_unif

    # Type-I seesaw gauge-singlet protection on V_{R,up} in lepton sector (y_0 = -1/2)
    ops = weak_bimodule_ops()
    ew = electroweak_ops(ops)
    y_lep = hypercharge_op(-0.5, ops)
    q_lep = electric_charge_op(-0.5, ops)
    qz_lep = neutral_current_op(0.23122, -0.5, ops)
    rng = np.random.default_rng(314)
    m_maj = ops.p_ru @ rng.normal(size=(16, 16)) @ ops.p_ru
    z16 = np.zeros((16, 16))
    for gen in (ew.t_l1, ew.t_l2, ew.t_l3, y_lep, q_lep, qz_lep):
        assert_abs_close(comm(gen, m_maj), z16)

    # Seesaw eigenvalue product |m_light * m_heavy| = m_D^2 and sub-eV light neutrino at M_R = Lambda_12
    m_light, m_heavy = type_i_seesaw_masses(m_d=25.0, m_r=rg2.lambda_12_gev)
    assert_rel_close(m_light * m_heavy, 25.0**2, rel_tol=1e-12)
    assert 0.03e-9 < m_light < 0.07e-9  # ~0.048 eV in GeV


def test_signed_time_msw_adiabaticity_barrier_locking_and_hk_yields() -> None:
    """Verify signed-time MSW gradient profile, dense barrier locking, and HK Branch A2 yields."""
    rows = signed_time_msw_gradient_profile(mass_solar=3.0)
    # Near barrier (r = 2.42, 2.50, 3.0 km), geometric |dln|Omega|/dr| dominates over 3/r
    assert_rel_close(rows[0].geom_over_density_ratio, 351.0, rel_tol=2e-2)
    assert_rel_close(rows[1].geom_over_density_ratio, 9.93, rel_tol=2e-2)
    assert_rel_close(rows[2].geom_over_density_ratio, 1.505, rel_tol=2e-2)
    # In the outer MSW envelope (r = 500, 5000 km), geometric correction is <= 3e-3
    assert_rel_close(rows[6].geom_over_density_ratio, 2.95e-3, rel_tol=2e-2)
    assert_rel_close(rows[7].geom_over_density_ratio, 2.95e-4, rel_tol=2e-2)

    # Dense barrier matter locking: max sin^2(2 theta_m) < 1e-10
    max_mix, phi_msw = barrier_matter_locking_max_mixing(mass_solar=3.0, n_lattice=1_000_001)
    assert max_mix < 1.0e-10
    assert phi_msw > 1.0e9

    # Hyper-Kamiokande 187 kton Galactic (10 kpc) Branch A2 IBD event yields
    yields = hyper_k_branch_a2_yields(distance_kpc=10.0, delta_e2_j=3.0e46)
    assert_rel_close(yields[0].events_equipartition, 3.89e4, rel_tol=2e-2)
    assert_rel_close(yields[1].events_equipartition, 6.98e4, rel_tol=2e-2)
    assert_rel_close(yields[2].events_equipartition, 1.01e5, rel_tol=2e-2)
    assert_rel_close(yields[2].events_barnue_dominated, 3.02e5, rel_tol=2e-2)


def _weyl_dirac_matrices() -> tuple[list[np.ndarray], np.ndarray, np.ndarray, list[np.ndarray]]:
    """Standard 4x4 Weyl representation matrices matching H_Omega in DST."""
    s1 = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
    s2 = np.array([[0.0, -1.0j], [1.0j, 0.0]], dtype=complex)
    s3 = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)
    i2 = np.eye(2, dtype=complex)
    z2 = np.zeros((2, 2), dtype=complex)
    alpha = [
        np.block([[s1, z2], [z2, -s1]]),
        np.block([[s2, z2], [z2, -s2]]),
        np.block([[s3, z2], [z2, -s3]]),
    ]
    beta_d = np.block([[z2, -1.0j * i2], [1.0j * i2, z2]])
    gamma5 = np.block([[i2, z2], [z2, -i2]])
    sigma = [
        np.block([[s1, z2], [z2, s1]]),
        np.block([[s2, z2], [z2, s2]]),
        np.block([[s3, z2], [z2, s3]]),
    ]
    return alpha, beta_d, gamma5, sigma


def _helicity_plane_modes_4d(
    energy: float,
    m_signed: float,
    k_x: float,
) -> tuple[list[np.ndarray], list[np.ndarray]]:
    """Flux-normalized right-moving and left-moving helicity eigenstates [h=-1, h=+1] of H_Omega."""
    alpha, beta_d, _, sigma = _weyl_dirac_matrices()
    i4 = np.eye(4, dtype=complex)
    k_mat = alpha[2] @ (energy * i4 - alpha[0] * k_x - m_signed * beta_d)
    evals, evecs = np.linalg.eig(k_mat)
    r_raw, l_raw = [], []
    for idx in range(4):
        v = evecs[:, idx]
        jz = float(np.real(v.conj() @ alpha[2] @ v))
        if jz > 0.0:
            r_raw.append((float(evals[idx].real), v / math.sqrt(jz)))
        else:
            l_raw.append((float(evals[idx].real), v / math.sqrt(-jz)))

    def _diag_helicity(modes: list[tuple[float, np.ndarray]], sgn: float) -> list[np.ndarray]:
        kz_val = modes[0][0]
        u_mat = np.column_stack([modes[0][1], modes[1][1]])
        gram = sgn * (u_mat.conj().T @ alpha[2] @ u_mat)
        w_vals, w_vecs = np.linalg.eigh(gram)
        u_orth = u_mat @ w_vecs @ np.diag(1.0 / np.sqrt(w_vals))
        h_op = (k_x * sigma[0] + kz_val * sigma[2]) / math.sqrt(k_x**2 + kz_val**2)
        c_mat = sgn * (u_orth.conj().T @ alpha[2] @ (h_op @ u_orth))
        h_vals, h_vecs = np.linalg.eig(c_mat)
        order = np.argsort(np.real(h_vals))
        out = []
        for j in order:
            vec = u_orth @ h_vecs[:, j]
            jz_v = float(np.real(vec.conj() @ alpha[2] @ vec))
            out.append(vec / math.sqrt(abs(jz_v)))
        return out

    return _diag_helicity(r_raw, +1.0), _diag_helicity(l_raw, -1.0)


def test_cl31_bimodule_h_omega_realization_and_intertwining() -> None:
    """Verify real 16D Cl(3,1) realization of H_Omega and left-pseudoscalar omega_bim = -L_I."""
    b = cl31_basis()
    ops = weak_bimodule_ops(b)
    ew = electroweak_ops(ops)
    d = bimodule_dirac_ops(b)
    i16 = np.eye(16)
    z16 = np.zeros((16, 16))

    # Real symmetry, Clifford involution, and chirality commutation / anticommutation
    for a_k in d.alphas:
        assert_abs_close(a_k.T, a_k)
        assert_abs_close(a_k @ a_k, i16)
        assert_abs_close(acomm(a_k, d.beta_d), z16)
        assert_abs_close(comm(a_k, ops.gamma5), z16)
        assert_abs_close(comm(a_k, ops.i_eff), z16)
    for j in range(3):
        for k in range(j + 1, 3):
            assert_abs_close(acomm(d.alphas[j], d.alphas[k]), z16)

    assert_abs_close(d.beta_d.T, d.beta_d)
    assert_abs_close(d.beta_d @ d.beta_d, i16)
    assert_abs_close(acomm(d.beta_d, ops.gamma5), z16)
    assert_abs_close(comm(d.beta_d, ops.i_eff), z16)

    # Flavor-split mass operator beta_bim (m_u P_up + m_d P_dn) preserves charge Q and flips Gamma_5
    m_split = d.beta_d @ (1.7 * ops.p_up + 0.4 * ops.p_dn)
    assert_abs_close(m_split.T, m_split)
    assert_abs_close(acomm(m_split, ops.gamma5), z16)
    assert_abs_close(comm(m_split, electric_charge_op(1.0 / 6.0, ops)), z16)

    # Exact dual time-inversion intertwiner omega_bim = i_eff Gamma_5 = -L_I
    assert_abs_close(d.omega_dual, -left_op(b.i_vol))
    assert_abs_close(d.omega_dual.T, -d.omega_dual)
    assert_abs_close(d.omega_dual @ d.omega_dual, -i16)
    for a_k in d.alphas:
        assert_abs_close(d.omega_dual @ a_k @ (-d.omega_dual), a_k)
    assert_abs_close(d.omega_dual @ m_split @ (-d.omega_dual), -m_split)

    # omega_bim = -L_I commutes identically with the entire electroweak and chiral operator algebra
    for gen in (
        ops.gamma5,
        ops.p_l,
        ops.p_r,
        ops.i_eff,
        ew.t_l1,
        ew.t_l2,
        ew.t_l3,
        hypercharge_op(-0.5, ops),
        electric_charge_op(-0.5, ops),
        neutral_current_op(0.23122, -0.5, ops),
        ops.j_plus,
        ops.j_minus,
    ):
        assert_abs_close(comm(d.omega_dual, gen), z16)


def test_h_omega_3d_oblique_barrier_slab_and_flux_averages() -> None:
    """Cross-check exact 3+1D H_Omega oblique barrier, slab, and flux averages against 4x4 matching and SymPy."""
    alpha, beta_d, gamma5, sigma = _weyl_dirac_matrices()
    i4 = np.eye(4, dtype=complex)
    # Conserved transverse spin operator S_T = beta_D Sigma_y commutes with {alpha_x, alpha_z, beta_D}
    s_t = beta_d @ sigma[1]
    _assert_complex_close(s_t @ s_t, i4)
    _assert_complex_close(comm(s_t, alpha[0]), np.zeros((4, 4), dtype=complex))
    _assert_complex_close(comm(s_t, alpha[2]), np.zeros((4, 4), dtype=complex))
    _assert_complex_close(comm(s_t, beta_d), np.zeros((4, 4), dtype=complex))

    # Direct 4x4 single-barrier matching vs closed-form formulas across angles
    for energy, m0 in ((2.5, 1.0), (5.0, 0.7)):
        k_tot = math.sqrt(energy**2 - m0**2)
        for deg in (0.0, 15.0, 30.0, 45.0, 60.0, 75.0):
            th = math.radians(deg)
            kx = k_tot * math.sin(th)
            res = h_omega_oblique_barrier_scattering(energy, m0, th)

            r_in, l_in = _helicity_plane_modes_4d(energy, +m0, kx)
            r_out, _ = _helicity_plane_modes_4d(energy, -m0, kx)
            m_match = np.column_stack([r_out[0], r_out[1], -l_in[0], -l_in[1]])
            t_l, t_r, r_l, r_r = np.linalg.solve(m_match, r_in[0])

            assert_abs_close(abs(r_r) ** 2, res.r_flip, abs_tol=1e-12)
            assert_abs_close(abs(r_l) ** 2, res.r_pres, abs_tol=1e-12)
            assert_abs_close(abs(t_r) ** 2, res.t_flip, abs_tol=1e-12)
            assert_abs_close(abs(t_l) ** 2, res.t_pres, abs_tol=1e-12)
            assert_abs_close(res.r_tot + res.t_tot, 1.0, abs_tol=1e-14)

            # Verify exact chirality expectation values <gamma5> = u^dag gamma5 u / (u^dag u)
            g5_in = float(np.real(r_in[0].conj() @ gamma5 @ r_in[0]) / np.real(r_in[0].conj() @ r_in[0]))
            g5_ref_flip = float(np.real(l_in[1].conj() @ gamma5 @ l_in[1]) / np.real(l_in[1].conj() @ l_in[1]))
            g5_tr_pres = float(np.real(r_out[0].conj() @ gamma5 @ r_out[0]) / np.real(r_out[0].conj() @ r_out[0]))
            assert_abs_close(g5_in, res.gamma5_incident, abs_tol=1e-12)
            assert_abs_close(g5_ref_flip, res.gamma5_reflected_flip, abs_tol=1e-12)
            assert_abs_close(g5_tr_pres, res.gamma5_transmitted_pres, abs_tol=1e-12)

    # Critical grazing angle cos(theta_*) = M0 / K attains P_flip = 1/2 even for E >> M0
    e_ur, m0_ur = 100.0, 1.0
    k_ur = math.sqrt(e_ur**2 - m0_ur**2)
    res_crit = h_omega_oblique_barrier_scattering(e_ur, m0_ur, math.acos(m0_ur / k_ur))
    assert_abs_close(res_crit.r_tot, 0.5, abs_tol=1e-14)
    assert_abs_close(res_crit.t_tot, 0.5, abs_tol=1e-14)
    assert_abs_close(res_crit.p_flip_tot, 0.5, abs_tol=1e-14)
    assert_rel_close(res_crit.t_flip, 0.25, rel_tol=2e-4)

    # Direct 4x4 negative-time slab transfer matrix vs exact oblique Fabry-Perot formulas
    e_sl, m0_sl, th_sl = 2.5, 1.0, math.radians(60.0)
    k_sl = math.sqrt(e_sl**2 - m0_sl**2)
    kx_sl, kz_sl = k_sl * math.sin(th_sl), k_sl * math.cos(th_sl)
    r_pos, l_pos = _helicity_plane_modes_4d(e_sl, +m0_sl, kx_sl)
    a_neg = 1.0j * alpha[2] @ (e_sl * i4 - alpha[0] * kx_sl + m0_sl * beta_d)
    b_pos = np.column_stack([r_pos[0], r_pos[1], l_pos[0], l_pos[1]])
    for frac in (0.0, 0.25, 0.5, 0.75, 1.0):
        width = frac * math.pi / kz_sl
        slab = h_omega_oblique_slab_scattering(e_sl, m0_sl, th_sl, width)
        t_mat = math.cos(kz_sl * width) * i4 + (math.sin(kz_sl * width) / kz_sl) * a_neg
        t_inv = np.linalg.inv(t_mat)
        c0 = np.linalg.solve(b_pos, t_inv @ r_pos[0])
        c1 = np.linalg.solve(b_pos, t_inv @ r_pos[1])
        t_l, t_r = np.linalg.solve(np.column_stack([c0[:2], c1[:2]]), np.array([1.0, 0.0]))
        r_l, r_r = t_l * c0[2:] + t_r * c1[2:]
        # Transmitted helicity flip vanishes identically across a negative-time slab for all (theta, L_*)
        assert_abs_close(abs(t_r) ** 2, 0.0, abs_tol=1e-13)
        assert_abs_close(abs(t_l) ** 2, slab.t_pres, abs_tol=1e-12)
        assert_abs_close(abs(r_r) ** 2, slab.r_flip, abs_tol=1e-12)
        assert_abs_close(abs(r_l) ** 2, slab.r_pres, abs_tol=1e-12)

    # Symbolic & numerical verification of isotropic hemisphere flux averages
    mu_s, x_s = sp.symbols("mu x", positive=True)
    r_tot_s = x_s**2 / (x_s**2 + mu_s**2)
    eta_s = r_tot_s * (1 - mu_s**2)
    r_flip_avg = sp.simplify(sp.integrate(2 * mu_s * r_tot_s * (1 - eta_s), (mu_s, 0, 1)))
    t_flip_avg = sp.simplify(sp.integrate(2 * mu_s * (1 - r_tot_s) * eta_s, (mu_s, 0, 1)))
    flux = h_omega_oblique_flux_averages(energy=5.0, m0=0.4)
    xv = flux.x_ratio
    assert_rel_close(flux.r_flip_flux, float(r_flip_avg.subs(x_s, xv)), rel_tol=1e-12)
    assert_rel_close(flux.t_flip_flux, float(t_flip_avg.subs(x_s, xv)), rel_tol=1e-12)
    assert_abs_close(flux.r_tot_flux + flux.t_tot_flux, 1.0, abs_tol=1e-14)


def test_h_omega_smooth_tanh_msw_and_seesaw_barriers() -> None:
    """Verify smooth Poschl-Teller RK4 reflection, chiral MSW gap, seesaw transition, and SN scales."""
    alpha, beta_d, _, _ = _weyl_dirac_matrices()
    i4 = np.eye(4, dtype=complex)

    # 1. Direct 4D RK4 integration of smooth oblique tanh(z_*/w) barrier vs Poschl-Teller formula
    #    and verification of profile-independent T_flip / T_tot = eta(theta) at constant K_perp
    e_s, m0_s, th_s = 2.5, 1.0, math.radians(60.0)
    k_s = math.sqrt(e_s**2 - m0_s**2)
    kx_s, kz_s = k_s * math.sin(th_s), k_s * math.cos(th_s)
    eta_geo = (m0_s**2 / (m0_s**2 + kz_s**2)) * (math.sin(th_s) ** 2)
    r_in, l_in = _helicity_plane_modes_4d(e_s, +m0_s, kx_s)
    r_out, _ = _helicity_plane_modes_4d(e_s, -m0_s, kx_s)
    b_in = np.column_stack([r_in[0], r_in[1], l_in[0], l_in[1]])

    for w_val in (0.3, 1.0):
        z_lim = 12.0 * w_val
        zs = np.linspace(z_lim, -z_lim, 2401)
        h_step = float(zs[1] - zs[0])

        def _rk4(y0: np.ndarray) -> np.ndarray:
            y = y0.astype(complex).copy()
            for idx in range(len(zs) - 1):
                z = float(zs[idx])

                def _rhs(zv: float, yv: np.ndarray) -> np.ndarray:
                    mz = -m0_s * math.tanh(zv / w_val)
                    return (1.0j * alpha[2] @ (e_s * i4 - alpha[0] * kx_s - mz * beta_d)) @ yv

                k1 = _rhs(z, y)
                k2 = _rhs(z + 0.5 * h_step, y + 0.5 * h_step * k1)
                k3 = _rhs(z + 0.5 * h_step, y + 0.5 * h_step * k2)
                k4 = _rhs(z + h_step, y + h_step * k3)
                y = y + (h_step / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
            return y

        c_l = np.linalg.solve(b_in, _rk4(r_out[0]))
        c_r = np.linalg.solve(b_in, _rk4(r_out[1]))
        t_l, t_r = np.linalg.solve(np.column_stack([c_l[:2], c_r[:2]]), np.array([1.0, 0.0]))
        r_l, r_r = t_l * c_l[2:] + t_r * c_r[2:]
        r_tot_rk4 = abs(r_l) ** 2 + abs(r_r) ** 2
        t_tot_rk4 = abs(t_l) ** 2 + abs(t_r) ** 2
        r_exact = h_omega_smooth_tanh_reflection(e_s, m0_s, w_val, th_s)
        assert_abs_close(r_tot_rk4, r_exact, abs_tol=1e-9)
        assert_abs_close(abs(t_r) ** 2 / t_tot_rk4, eta_geo, abs_tol=1e-9)
    # Integer soliton width M_0 w = 1 is strictly reflectionless
    assert_abs_close(h_omega_smooth_tanh_reflection(e_s, m0_s, 1.0, th_s), 0.0, abs_tol=1e-15)

    # 2. Chiral MSW barrier scattering: total-reflection MSW gap, Branch A1 vs A2, & massless transparency
    #    Incident region propagating (V_L1 = 2 -> E_eff,1 = 4 > M_1 = 1), target region inside MSW gap
    #    (V_R2 = 10 -> E_eff,2 = 0, |E_eff,2| <= M_2 = 1) => exact 100% chirality-flipping total reflection
    msw_gap = h_omega_chiral_msw_barrier(energy=5.0, m_1=+1.0, m_2=-1.0, v_l1=2.0, v_r1=0.0, v_l2=0.0, v_r2=10.0)
    assert_abs_close(msw_gap.r_flip, 1.0)
    assert_abs_close(msw_gap.t_pres, 0.0)
    assert not msw_gap.propagating_2
    #    Branch A2 escape (Layer 2 with V_L = -10 -> E_eff,1 = 10 > 1 into Layer 1 with V_L = +10 -> E_eff,2 = 0)
    msw_a2_gap = h_omega_chiral_msw_barrier(energy=5.0, m_1=-1.0, m_2=+1.0, v_l1=-10.0, v_r1=0.0, v_l2=10.0, v_r2=0.0)
    assert_abs_close(msw_a2_gap.r_flip, 1.0)
    assert not msw_a2_gap.propagating_2
    #    Symmetric Branch A1 (V_L1 = V_R2 = V_0): R_A1 = M_0^2 / (E - V_0/2)^2 -> 1 at gap edge |E - V_0/2| -> M_0^+
    msw_a1 = h_omega_chiral_msw_barrier(energy=10.0, m_1=+1.0, m_2=-1.0, v_l1=15.0, v_r1=0.0, v_l2=0.0, v_r2=15.0)
    assert_abs_close(msw_a1.r_flip, (1.0 / (10.0 - 7.5)) ** 2, abs_tol=1e-14)
    #    Exact check of relativistic expansion R_A2 ~ E^2 M_0^2 / (E^2 - V_0^2/4)^2 for small M_0
    msw_a2_ur = h_omega_chiral_msw_barrier(energy=100.0, m_1=+0.1, m_2=-0.1, v_l1=20.0, v_r1=0.0, v_l2=-20.0, v_r2=0.0)
    assert_rel_close(msw_a2_ur.r_flip, (100.0 * 0.1 / (100.0**2 - 10.0**2)) ** 2, rel_tol=1e-5)
    #    Massless Weyl fermions (M_1 = M_2 = 0) are 100% transparent in 1D under both branches
    msw_m0 = h_omega_chiral_msw_barrier(energy=10.0, m_1=0.0, m_2=0.0, v_l1=6.0, v_r1=0.0, v_l2=0.0, v_r2=6.0)
    assert_abs_close(msw_m0.r_flip, 0.0, abs_tol=1e-15)
    assert_abs_close(msw_m0.t_pres, 1.0, abs_tol=1e-15)

    # 3. Type-I seesaw barrier transition: open sterile regime vs closed heavy-seesaw Delta L = 2 regime
    ss_dirac = h_omega_seesaw_barrier_scattering(energy=5.0, m_d=0.5, m_r=0.0, omega_0=1.0)
    assert ss_dirac.heavy_channel_open
    assert_abs_close(ss_dirac.r_to_antinu_at_barrier, 0.0)
    assert_abs_close(ss_dirac.r_to_antinu_asymp, 0.0)
    assert_abs_close(ss_dirac.r_to_sterile_at_barrier, (0.5 / 5.0) ** 2)

    ss_open = h_omega_seesaw_barrier_scattering(energy=5.0, m_d=0.5, m_r=2.0, omega_0=1.0)
    assert ss_open.heavy_channel_open
    assert_abs_close(ss_open.r_to_antinu_at_barrier, 0.0)
    assert_abs_close(ss_open.r_to_sterile_at_barrier, (0.5 / 5.0) ** 2)

    ss_heavy = h_omega_seesaw_barrier_scattering(energy=5.0, m_d=0.5, m_r=100.0, omega_0=1.0)
    assert not ss_heavy.heavy_channel_open
    # Heavy state closed: Delta L = 2 active antineutrino dominates by (M_R / m_D)^2 = 40000
    assert_rel_close(ss_heavy.r_to_antinu_asymp / ss_heavy.r_to_sterile_asymp, 4.0e4, rel_tol=1e-3)
    assert_rel_close(ss_heavy.r_to_antinu_asymp, (ss_heavy.m_light / 5.0) ** 2, rel_tol=1e-4)

    # 4. Quantitative supernova neutrino robustness vs bulk electron/nucleon chirality flip
    om_1e6 = math.sin(admissible_delta_n(1_000_001))
    nu_floor = h_omega_oblique_flux_averages(energy=15.0e6, m0=0.05 * om_1e6)
    nu_bulk = h_omega_oblique_flux_averages(energy=15.0e6, m0=0.05 * 0.5)
    assert nu_floor.p_flip_flux < 1.0e-26
    assert nu_bulk.p_flip_flux < 1.0e-15
    e_bulk = h_omega_oblique_barrier_scattering(energy=1.0, m0=0.511 * 0.5, theta_rad=0.0)
    n_bulk = h_omega_oblique_barrier_scattering(energy=950.0, m0=939.0 * 0.5, theta_rad=0.0)
    assert_rel_close(e_bulk.r_flip, 0.06528, rel_tol=1e-3)
    assert_rel_close(n_bulk.r_flip, 0.2442, rel_tol=1e-3)


def test_h_omega_spin_orbit_filtering_oblique_weyl_msw_and_seesaw_bogoliubov() -> None:
    """Verify exact spin-orbit gauge reduction, polarization filtering, oblique Weyl MSW, and seesaw Bogoliubov."""
    # 1. Exact 2x2 spin-orbit gauge reduction identity:
    #    U_s^dag (p_perp Om^2 s1 + s m Om s2) U_s = s R_signed s2 with U_s = exp(+i s psi s3 / 2)
    s1 = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
    s2 = np.array([[0.0, -1.0j], [1.0j, 0.0]], dtype=complex)
    s3 = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)
    for om in (0.9, 0.2, 0.0, -0.4, -1.0):
        m_val, p_perp = 1.0, 1.8
        psi = math.atan(p_perp * om / m_val)
        r_sig = om * math.sqrt(m_val**2 + (p_perp * om) ** 2)
        for s_v in (+1.0, -1.0):
            u_s = np.diag([np.exp(+0.5j * s_v * psi), np.exp(-0.5j * s_v * psi)])
            h_orig = (p_perp * om * om) * s1 + s_v * (m_val * om) * s2
            _assert_complex_close(u_s.conj().T @ h_orig @ u_s, s_v * r_sig * s2)

    # Strong transverse spin-orbit polarization filtering at w = 0.20, vanishing in adiabatic limit w = 3.0
    pol_sharp = h_omega_varying_omega_spin_polarization(energy=2.5, m0=1.0, theta_rad=math.radians(60.0), width_tortoise=0.20)
    assert_rel_close(pol_sharp.t_plus, 0.67219, rel_tol=1e-3)
    assert_rel_close(pol_sharp.t_minus, 0.24242, rel_tol=1e-3)
    assert_rel_close(pol_sharp.polarization, 0.46989, rel_tol=1e-3)

    pol_adiab = h_omega_varying_omega_spin_polarization(energy=2.5, m0=1.0, theta_rad=math.radians(60.0), width_tortoise=3.0)
    assert_abs_close(pol_adiab.t_plus, 1.0, abs_tol=1e-5)
    assert_abs_close(pol_adiab.t_minus, 1.0, abs_tol=1e-5)
    assert_abs_close(pol_adiab.polarization, 0.0, abs_tol=1e-5)

    # Adiabatic Berry/WKB transmitted helicity flip matches exact formula across parameters
    ad1 = h_omega_spin_orbit_adiabatic_flip(energy=2.5, m0=1.0, theta_rad=math.radians(60.0))
    ad2 = h_omega_spin_orbit_adiabatic_flip(energy=3.0, m0=0.8, theta_rad=math.radians(45.0))
    assert_rel_close(ad1.t_flip_adiabatic, 0.024839, rel_tol=1e-3)
    assert_rel_close(ad2.t_flip_adiabatic, 0.005485, rel_tol=1e-3)
    # Normal incidence (theta = 0) gives strictly zero adiabatic flip
    ad0 = h_omega_spin_orbit_adiabatic_flip(energy=2.5, m0=1.0, theta_rad=0.0)
    assert_abs_close(ad0.t_flip_adiabatic, 0.0, abs_tol=1e-15)

    # 2. 3+1D oblique massless Weyl scattering across chiral MSW potential step (Branch A1 vs A2 asymmetry)
    #    Cross-check directly against 2x2 Weyl boundary matching
    e_w, v0 = 10.0, 4.0
    # Entry (L1 -> L2): no critical angle under either A1 or A2
    a1_in = h_omega_weyl_msw_oblique(e_w, v_1=v0, v_2=0.0, theta1_rad=math.radians(45.0))
    a2_in = h_omega_weyl_msw_oblique(e_w, v_1=v0, v_2=-v0, theta1_rad=math.radians(45.0))
    assert a1_in.critical_angle_rad is None and not a1_in.total_reflection
    assert a2_in.critical_angle_rad is None and not a2_in.total_reflection
    assert a2_in.r_pres > a1_in.r_pres > 0.0

    # Escape (L2 -> L1): critical total-reflection angles sin(th_c^A1) = (E-V0)/E = 0.6, sin(th_c^A2) = (E-V0)/(E+V0) = 6/14
    a1_out = h_omega_weyl_msw_oblique(e_w, v_1=0.0, v_2=v0, theta1_rad=math.radians(30.0))
    a2_out = h_omega_weyl_msw_oblique(e_w, v_1=-v0, v_2=v0, theta1_rad=math.radians(30.0))
    assert a1_out.critical_angle_rad is not None and a2_out.critical_angle_rad is not None
    assert_abs_close(math.sin(a1_out.critical_angle_rad), (e_w - v0) / e_w, abs_tol=1e-14)
    assert_abs_close(math.sin(a2_out.critical_angle_rad), (e_w - v0) / (e_w + v0), abs_tol=1e-14)
    assert not a1_out.total_reflection
    assert a2_out.total_reflection and a2_out.r_pres == 1.0 and a2_out.t_pres == 0.0

    # Direct 2x2 Weyl boundary matching check for a1_out at theta1 = 30 deg
    kx_w = a1_out.k_1 * math.sin(a1_out.theta1_rad)
    kz1 = math.sqrt(a1_out.k_1**2 - kx_w**2)
    kz2 = math.sqrt(a1_out.k_2**2 - kx_w**2)
    ur1 = np.array([-kx_w, a1_out.k_1 + kz1], dtype=complex)
    ul1 = np.array([a1_out.k_1 + kz1, -kx_w], dtype=complex)
    ur2 = np.array([-kx_w, a1_out.k_2 + kz2], dtype=complex)
    ur1 /= math.sqrt(float(np.real(ur1.conj() @ (-s3) @ ur1)))
    ul1 /= math.sqrt(-float(np.real(ul1.conj() @ (-s3) @ ul1)))
    ur2 /= math.sqrt(float(np.real(ur2.conj() @ (-s3) @ ur2)))
    _, r_w_num = np.linalg.solve(np.column_stack([ur2, -ul1]), ur1)
    assert_abs_close(abs(r_w_num) ** 2, a1_out.r_pres, abs_tol=1e-13)

    # 3. Dynamical collapse Bogoliubov pair creation in Type-I seesaw sector
    bg_dirac = h_omega_seesaw_bogoliubov(momentum=2.0, m_d=0.5, m_r=0.0, omega_0=1.0)
    # Pure Dirac limit: exact lepton-number conservation (zero Delta L = 2 anomalous correlation)
    assert_abs_close(bg_dirac.p_anom_active_active, 0.0, abs_tol=1e-15)
    assert_abs_close(bg_dirac.n_active, bg_dirac.n_sterile, abs_tol=1e-15)
    assert_abs_close(bg_dirac.beta_light_sq, (0.5**2) / (2.0**2 + 0.5**2), abs_tol=1e-15)

    # Peak entanglement entropy S_EE = ln 2 at Om0 * p = m_light
    bg_res = h_omega_seesaw_bogoliubov(momentum=0.5, m_d=0.5, m_r=0.0, omega_0=1.0)
    assert_abs_close(bg_res.s_ee_light, math.log(2.0), abs_tol=1e-14)

    # Heavy seesaw (M_R = 100 >> m_D = 0.5): Delta L = 2 active-active pair correlation dominates over active-sterile
    bg_heavy = h_omega_seesaw_bogoliubov(momentum=2.0, m_d=0.5, m_r=100.0, omega_0=1.0)
    assert bg_heavy.p_anom_active_active > 10.0 * bg_heavy.p_anom_active_sterile
    # Exact resonance of light Majorana eigenstate at Om0 * p = m_light yields S_EE,light = ln 2
    bg_light_res = h_omega_seesaw_bogoliubov(momentum=bg_heavy.m_light, m_d=0.5, m_r=100.0, omega_0=1.0)
    assert_abs_close(bg_light_res.s_ee_light, math.log(2.0), abs_tol=1e-14)


