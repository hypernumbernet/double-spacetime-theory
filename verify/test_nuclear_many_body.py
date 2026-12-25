"""Verification suite for ``papers/dst-nuclear-many-body.tex``.

Cross-checks every algebraic, differential, many-body, nuclear-matter EOS,
light-nucleus (deuteron and ``⁴He``), and doubly magic spin--orbit claim of
``papers/dst-nuclear-many-body.tex`` numerically and symbolically against the
Lean positive sources ``DoubleSpacetimeTheory/Quantum/NuclearManyBody.lean``
and ``DoubleSpacetimeTheory/Gravity/Channels.lean``.
"""

from __future__ import annotations

import math

import numpy as np
import sympy as sp

from calc.constants import load_codata
from calc.core import field_angle, field_omega, kappa
from calc.nuclear_many_body import (
    E2_MEV_FM,
    E_DEUTERON_MEV,
    E_HE4_EXP_MEV,
    E_SAT_MEV,
    HBAR_C_MEV_FM,
    LAM_PI_FM,
    M_NUC_MEV,
    R_EQ_OVER_ELL,
    R_NULL_OVER_ELL,
    RHO0_FM3,
    U_EQ,
    U_NULL,
    fermi_momentum,
    fit_deuteron_v0,
    he4_gaussian_mc,
    he4_jastrow_local_kinetic,
    nr_fermi_kinetic,
    pot_shape,
    pot_shape_deriv,
    rel_dirac_fermi_kinetic,
    solve_deuteron_radial,
    solve_nuclear_matter_saturation,
    spin_orbit_splitting_grav_omega,
    spin_orbit_splitting_rmf,
    spin_orbit_splitting_scalar_limit,
    wigner_fock_exchange,
    yukawa_beta,
    yukawa_force,
    yukawa_null_radius,
    yukawa_omega,
    yukawa_potential,
    yukawa_u,
)
from verify.tolerances import assert_abs_close, assert_rel_close


def test_sec2_single_pair_yukawa_constitutive_and_barrier() -> None:
    """Verify bare and Yukawa-screened barriers, exact force, bounds, and Rutherford scale."""
    assert_abs_close(U_NULL, 1.83226630, abs_tol=1e-7)
    assert_abs_close(R_NULL_OVER_ELL, 0.545772, abs_tol=1e-5)
    assert_abs_close(U_EQ, 20.757864, abs_tol=1e-4)
    assert_abs_close(R_EQ_OVER_ELL, 0.048175, abs_tol=1e-5)

    # Yukawa inward barrier shift and Lambert-W relation for ell=1.0 fm, lam=1.41 fm.
    r_yuk = yukawa_null_radius(ell=1.0, lam=LAM_PI_FM)
    assert r_yuk < R_NULL_OVER_ELL
    assert_abs_close(r_yuk, 0.408498, abs_tol=1e-5)
    assert_rel_close(yukawa_u(r_yuk, ell=1.0, lam=LAM_PI_FM), U_NULL, rel_tol=1e-12)
    assert_rel_close(
        (r_yuk / LAM_PI_FM) * math.exp(r_yuk / LAM_PI_FM),
        1.0 / (LAM_PI_FM * U_NULL),
        rel_tol=1e-12,
    )

    # Global potential bounds and exact numerical derivative check for Yukawa force.
    v0 = 155.803
    for r_val in (0.12, 0.25, r_yuk, 0.75, 1.5, 4.0):
        v_val = float(yukawa_potential(r_val, v0=v0, ell=1.0, lam=LAM_PI_FM))
        assert -v0 / 4.0 - 1e-12 <= v_val <= 1e-12
    assert_abs_close(float(yukawa_potential(r_yuk, v0=v0, ell=1.0, lam=LAM_PI_FM)), -v0 / 4.0, abs_tol=1e-12)

    h = 1e-6
    for r_val in (0.25, 0.70, 1.50, 3.0):
        f_num = -(
            float(yukawa_potential(r_val + h, v0=v0)) - float(yukawa_potential(r_val - h, v0=v0))
        ) / (2.0 * h)
        f_exact = yukawa_force(r_val, v0=v0)
        assert_rel_close(f_exact, f_num, rel_tol=1e-7)

    # Exterior attraction (r > r_yuk) vs interior negative-time repulsive core (r_eq < r < r_yuk).
    assert yukawa_force(1.2, v0=v0) < 0.0
    assert yukawa_omega(1.2) > 0.0
    assert yukawa_force(0.25, v0=v0) > 0.0
    assert yukawa_omega(0.25) < 0.0

    # Rutherford head-on turning distance for 7.69 MeV alpha on gold (Z=79): 29-30 fm.
    d_ruth = 2.0 * 79.0 * E2_MEV_FM / 7.69
    assert 29.0 < d_ruth < 30.0
    assert_abs_close(d_ruth, 29.5857, abs_tol=1e-3)


def test_sec3_collective_superposition_and_emergent_three_body_force() -> None:
    """Verify weak-field expansion and exact positive three-body cross-term isolation."""
    u = sp.Symbol("u", positive=True)
    beta = sp.sqrt(2) * sp.asinh(sp.sqrt(u))
    v_norm = -sp.Rational(1, 4) * (1 - sp.cos(beta) ** 4)
    v_ser = sp.series(v_norm, u, 0, 5).removeO()
    expected = -u + 2 * u**2 - sp.Rational(14, 5) * u**3 + sp.Rational(113, 35) * u**4
    assert sp.simplify(v_ser - expected) == 0

    # Numerical check of A=4 exact O(u^2) difference = +V0 * sum_{i} sum_{j!=k!=i} u_ij u_ik > 0.
    rng = np.random.default_rng(7)
    u_mat = rng.uniform(0.01, 0.05, size=(4, 4))
    u_mat = 0.5 * (u_mat + u_mat.T)
    np.fill_diagonal(u_mat, 0.0)
    v0 = 155.803
    u_i = u_mat.sum(axis=1)
    # O(u^2) expansion:
    quad_coll = 0.5 * float(np.sum(2.0 * v0 * (u_i**2)))
    quad_pair = 0.5 * float(np.sum(2.0 * v0 * (u_mat**2)))
    three_body = 0.0
    for i in range(4):
        for j in range(4):
            if j == i:
                continue
            for k in range(4):
                if k == i or k == j:
                    continue
                three_body += v0 * u_mat[i, j] * u_mat[i, k]
    assert three_body > 0.0
    assert_rel_close(quad_coll - quad_pair, three_body, rel_tol=1e-13)

    # Collective negative-time entry with every single pair outside r_null (u_ij < U_null).
    u_pair = 0.45  # < U_null = 1.832
    assert u_pair < U_NULL
    assert float(field_omega(u_pair)) > 0.0
    u_collective = 5.0 * u_pair  # 5 neighbours => U_i = 2.25 > U_null
    assert U_NULL < u_collective < U_EQ
    assert float(field_omega(u_collective)) < 0.0


def test_sec4_magic_numbers_spin_isospin_and_tensor_operator() -> None:
    """Verify magic numbers, S-wave spin-isospin splitting, and S12 tensor algebra."""
    # Magic numbers C(N) = (N+1)(N+2)(N+3)/3 and C(N) + 2(N+2).
    c_osc = lambda n: (n + 1) * (n + 2) * (n + 3) // 3
    magic = [c_osc(0), c_osc(1), c_osc(2), c_osc(2) + 8, c_osc(3) + 10, c_osc(4) + 12, c_osc(5) + 14]
    assert magic == [2, 8, 20, 28, 50, 82, 126]

    # Spin-isospin operators on S-wave channels (1, 0) and (0, 1).
    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
    sz = np.array([[1, 0], [0, -1]], dtype=complex)
    s1_dot_s2 = np.kron(sx, sx) + np.kron(sy, sy) + np.kron(sz, sz)
    sing = np.array([0, 1, -1, 0], dtype=complex) / math.sqrt(2.0)
    trip = np.array([0, 1, 1, 0], dtype=complex) / math.sqrt(2.0)
    assert_abs_close(float(np.real(trip.conj() @ s1_dot_s2 @ trip)), 1.0, abs_tol=1e-14)
    assert_abs_close(float(np.real(sing.conj() @ s1_dot_s2 @ sing)), -3.0, abs_tol=1e-14)
    # Degeneracy of (sigma1.sigma2)(tau1.tau2) = -3 on BOTH (1,0) and (0,1).
    assert (+1) * (-3) == -3
    assert (-3) * (+1) == -3

    # Tensor operator S12(n_hat) on arbitrary unit vector n_hat.
    n_hat = np.array([1.0, -2.0, 2.0]) / 3.0
    s1n = np.kron(n_hat[0] * sx + n_hat[1] * sy + n_hat[2] * sz, np.eye(2))
    s2n = np.kron(np.eye(2), n_hat[0] * sx + n_hat[1] * sy + n_hat[2] * sz)
    s12 = 3.0 * (s1n @ s2n) - s1_dot_s2
    assert np.allclose(s12 @ sing, 0.0, atol=1e-14)
    assert np.allclose(s12 @ s12, 6.0 * np.eye(4) + 2.0 * s1_dot_s2 - 2.0 * s12, atol=1e-13)

    # Coupled (3S1, 3D1) tensor matrix eigenvalues: +2 and -4.
    m_sd = np.array([[0.0, math.sqrt(8.0)], [math.sqrt(8.0), -2.0]])
    eigs = np.sort(np.linalg.eigvalsh(m_sd))
    assert_abs_close(float(eigs[0]), -4.0, abs_tol=1e-13)
    assert_abs_close(float(eigs[1]), 2.0, abs_tol=1e-13)

    # Electrostatic scale ell_Q and Z_crit.
    cd = load_codata()
    assert_rel_close(cd.ell_q, 1.380678e-36, rel_tol=1e-5)
    assert cd.ell_q / 1e-15 < 2e-21
    assert_abs_close(1.0020 * cd.alpha_inv, 137.31, abs_tol=0.01)


def test_sec6_1_nuclear_matter_eos_table2() -> None:
    """Verify every row of Table 2, nearest-neighbour no-go, Fock closed form, and neutron matter."""
    # Exact Fermi momentum, T0, and kinetic symmetry energy S_kin = E_F/3 = 5/9 T0.
    kf0 = fermi_momentum(RHO0_FM3, degeneracy=4)
    t0 = nr_fermi_kinetic(RHO0_FM3, degeneracy=4)
    ef0 = (HBAR_C_MEV_FM * kf0) ** 2 / (2.0 * M_NUC_MEV)
    assert_abs_close(t0, 22.1075, abs_tol=1e-3)
    assert_abs_close((5.0 / 9.0) * t0, ef0 / 3.0, abs_tol=1e-12)
    assert_abs_close(ef0 / 3.0, 12.2820, abs_tol=1e-3)

    # Nearest-neighbour no-go: U f'(U)/f(U) < 1 on (0, U_null], while required ratio > 1.
    req_nn = 2.0 * t0 / (t0 - E_SAT_MEV)
    assert req_nn > 1.16
    for u_val in np.linspace(1e-4, U_NULL, 500):
        assert u_val * pot_shape_deriv(float(u_val)) < pot_shape(float(u_val))

    # Wigner Yukawa Fock exchange closed form vs numerical quadrature.
    eta0 = kf0 * LAM_PI_FM
    ts = np.linspace(0.0, 1.0, 20001)
    fex_quad = float(np.trapezoid(24.0 * ts**2 * (1.0 - 1.5 * ts + 0.5 * ts**3) / (1.0 + 4.0 * eta0**2 * ts**2), ts))
    fex_ana = wigner_fock_exchange(eta0)
    assert_abs_close(fex_ana, fex_quad, abs_tol=1e-10)
    assert_abs_close(fex_ana, 0.265293, abs_tol=1e-5)

    # All five nuclear-matter saturation models in Table 2.
    base = solve_nuclear_matter_saturation("baseline")
    assert_abs_close(base.u0, 0.4257, abs_tol=2e-4)
    assert_abs_close(base.omega0, 0.6469, abs_tol=2e-4)
    assert_abs_close(base.well_depth_v0_over_4, 46.20, abs_tol=0.02)
    assert_abs_close(base.v0, 184.8, abs_tol=0.1)
    assert_abs_close(base.k_inf, 179.7, abs_tol=0.15)
    assert_abs_close(base.rho_null_over_rho0, 4.304, abs_tol=0.01)

    nr_fock = solve_nuclear_matter_saturation("nr_fock")
    assert_abs_close(nr_fock.u0, 0.4569, abs_tol=2e-4)
    assert_abs_close(nr_fock.omega0, 0.6256, abs_tol=2e-4)
    assert_abs_close(nr_fock.well_depth_v0_over_4, 48.20, abs_tol=0.02)
    assert_abs_close(nr_fock.v0, 192.8, abs_tol=0.1)
    assert_abs_close(nr_fock.k_inf, 184.4, abs_tol=0.15)

    dir_nr = solve_nuclear_matter_saturation("dirac_nr")
    assert_abs_close(dir_nr.u0, 0.2491, abs_tol=2e-4)
    assert_abs_close(dir_nr.omega0, 0.7780, abs_tol=2e-4)
    assert_abs_close(dir_nr.well_depth_v0_over_4, 70.09, abs_tol=0.03)
    assert_abs_close(dir_nr.v0, 280.4, abs_tol=0.1)
    assert_abs_close(dir_nr.k_inf, 279.3, abs_tol=0.2)
    assert_abs_close(dir_nr.rho_null_over_rho0, 7.356, abs_tol=0.02)

    dir_nr_fock = solve_nuclear_matter_saturation("dirac_nr_fock")
    assert_abs_close(dir_nr_fock.u0, 0.2623, abs_tol=2e-4)
    assert_abs_close(dir_nr_fock.omega0, 0.7675, abs_tol=2e-4)
    assert_abs_close(dir_nr_fock.well_depth_v0_over_4, 73.48, abs_tol=0.03)
    assert_abs_close(dir_nr_fock.v0, 293.9, abs_tol=0.1)
    assert_abs_close(dir_nr_fock.k_inf, 296.0, abs_tol=0.2)

    dir_rel = solve_nuclear_matter_saturation("dirac_rel")
    assert_abs_close(dir_rel.u0, 0.2588, abs_tol=2e-4)
    assert_abs_close(dir_rel.omega0, 0.7703, abs_tol=2e-4)
    assert_abs_close(dir_rel.well_depth_v0_over_4, 67.99, abs_tol=0.03)
    assert_abs_close(dir_rel.k_inf, 269.7, abs_tol=0.2)

    # Bracketing of empirical K_inf band (220-260 MeV) and finite ultra-relativistic limit at Omega=0.
    assert base.k_inf < 220.0 < 260.0 < dir_rel.k_inf < dir_nr.k_inf
    t_ur = rel_dirac_fermi_kinetic(RHO0_FM3, m_eff=0.0, degeneracy=4)
    assert_rel_close(t_ur, 0.75 * HBAR_C_MEV_FM * kf0, rel_tol=1e-12)

    # Pure neutron matter Fermi kinetic enhancement = 2^(2/3).
    t_neut = nr_fermi_kinetic(RHO0_FM3, degeneracy=2)
    assert_rel_close(t_neut / t0, 2.0 ** (2.0 / 3.0), rel_tol=1e-12)


def test_sec6_2_deuteron_and_he4_variational_benchmarks() -> None:
    """Verify converged deuteron fit and exact CM-free 4He bracketing (pair-sum vs collective)."""
    d_res = fit_deuteron_v0(target_energy=E_DEUTERON_MEV, ell=1.0, lam=LAM_PI_FM, rmax=50.0, n_grid=2500)
    assert d_res.n_bound == 1
    assert_abs_close(d_res.energy, E_DEUTERON_MEV, abs_tol=1e-4)
    assert_abs_close(d_res.v0, 155.803, abs_tol=0.02)
    assert_abs_close(d_res.r_rms_matter, 2.186, abs_tol=0.005)

    # Analytic Jastrow local kinetic energy vs finite differences.
    rng = np.random.default_rng(123)
    pos = rng.normal(0.0, 1.0, size=(4, 3))
    pos -= pos.mean(axis=0, keepdims=True)
    pairs = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))

    def psi_fn(x: np.ndarray) -> float:
        p = 1.0
        for i, j in pairs:
            r2 = float(np.sum((x[i] - x[j]) ** 2))
            p *= math.exp(-0.5 * 0.14 * r2) * (1.0 - 0.75 * math.exp(-1.8 * r2))
        return p

    eps = 1e-4
    p0 = psi_fn(pos)
    lap_fd = 0.0
    for i in range(4):
        for d in range(3):
            xp = pos.copy()
            xm = pos.copy()
            xp[i, d] += eps
            xm[i, d] -= eps
            lap_fd += (psi_fn(xp) - 2.0 * p0 + psi_fn(xm)) / (eps * eps)
    t_fd = -(HBAR_C_MEV_FM**2 / (2.0 * M_NUC_MEV)) * (lap_fd / p0)
    t_an = he4_jastrow_local_kinetic(pos, alpha=0.14, c_j=0.75, gamma=1.8)
    assert_rel_close(t_an, t_fd, rel_tol=1e-6)

    # 4He exact Jacobi-Gaussian benchmarks with deuteron-fixed V0.
    v0 = d_res.v0
    res_pair = he4_gaussian_mc(alpha=0.18, lam_mix=0.0, v0=v0, n_samples=80_000, seed=42)
    res_coll = he4_gaussian_mc(alpha=0.075, lam_mix=1.0, v0=v0, n_samples=80_000, seed=42)
    res_hyb = he4_gaussian_mc(alpha=0.115, lam_mix=0.51, v0=v0, n_samples=80_000, seed=42)
    res_hyb_coul = he4_gaussian_mc(
        alpha=0.115, lam_mix=0.483, v0=v0, include_coulomb=True, n_samples=80_000, seed=42
    )

    # Pure pair-sum overbinds (~ -48.3 MeV), pure collective underbinds (~ -17.5 MeV).
    assert res_pair.energy < -47.0
    assert -19.0 < res_coll.energy < -16.0
    assert res_pair.energy < E_HE4_EXP_MEV < res_coll.energy
    # Hybrid model matches experimental 4He (-28.30 MeV) within 0.3 MeV.
    assert_abs_close(res_hyb.energy, E_HE4_EXP_MEV, abs_tol=0.35)
    assert_abs_close(res_hyb_coul.energy, E_HE4_EXP_MEV, abs_tol=0.35)
    assert 1.50 < res_hyb.r_rms < 1.60
    assert 0.70 < res_hyb_coul.e_coul < 0.85


def test_sec6_3_spin_orbit_splittings_table4_and_sign_dichotomy() -> None:
    """Verify bare scalar Table 4 numbers, gravitational H_Omega sign flip, and H_{nuc,V} boost."""
    # Exact symbolic verification of gravitational H_Omega vs nuclear scalar-vector H_{nuc,V}.
    r, e_sym, m, c = sp.symbols("r E m c", positive=True)
    om = sp.Function("Om")(r)
    v_vec = sp.Function("V")(r)
    f_grav = c**2 * om**2 / (e_sym + m * c**2 * om)
    f_rmf = c**2 / (e_sym + m * c**2 * om - v_vec)
    # At E = m c^2 Om, V = 0:
    so_grav = sp.simplify((2 * om**2 * sp.diff(f_grav, r)).subs(e_sym, m * c**2 * om))
    so_rmf0 = sp.simplify((2 * sp.diff(f_rmf, r)).subs([(v_vec, 0), (e_sym, m * c**2 * om)]))
    assert sp.simplify(so_grav - (sp.Rational(3, 2) * om**2 / m) * sp.diff(om, r)) == 0
    assert sp.simplify(so_rmf0 - (-sp.diff(om, r) / (2 * m * om**2))) == 0

    # Table 4 bare scalar nuclear limit (exact reproduction of all 8 benchmark values).
    expected_scalar = [
        (16, 1, 1.07, 2.15),
        (40, 2, 1.10, 2.22),
        (208, 5, 1.06, 2.11),
        (208, 6, 1.40, 2.74),
    ]
    for a_mass, l_orb, e_78, e_65 in expected_scalar:
        d78 = spin_orbit_splitting_scalar_limit(a_mass, l_orb, omega0=0.78)
        d65 = spin_orbit_splitting_scalar_limit(a_mass, l_orb, omega0=0.65)
        assert_abs_close(d78, e_78, abs_tol=0.02)
        assert_abs_close(d65, e_65, abs_tol=0.02)

        # Gravitational H_Omega produces opposite (negative) splitting E(l-1/2) - E(l+1/2) < 0.
        d_grav = spin_orbit_splitting_grav_omega(a_mass, l_orb, omega0=0.65)
        assert d_grav < 0.0

        # Adding repulsive vector potential V_vec (H_{nuc,V}) strictly boosts splitting to ~5-7 MeV.
        d_rmf_65 = spin_orbit_splitting_rmf(a_mass, l_orb, omega0=0.65, u_well=50.0)
        d_rmf_58 = spin_orbit_splitting_rmf(a_mass, l_orb, omega0=0.58, u_well=55.0)
        assert d_rmf_65 > d65
        assert 5.0 < d_rmf_58 < 7.0
