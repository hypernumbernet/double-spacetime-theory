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
    acomm,
    admissible_delta_n,
    barrier_crossing_metrics,
    centralizer_dimension,
    cl31_basis,
    comm,
    conj_lr,
    lattice_half_turn_omega,
    layer2_spectral_split,
    left_op,
    mod2_noncommuting_pair,
    p_weak_operator,
    pauli_matrices,
    phi_m2c,
    psi_cl31,
    right_op,
    sn1987a_chirality_benchmark,
    vela_cooling_zones,
    vela_glitch_budget,
    weak_bimodule_ops,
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
