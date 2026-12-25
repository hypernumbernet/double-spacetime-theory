"""Verification suite for ``papers/dst-bec.tex``.

Cross-checks every algebraic, differential, thermodynamic, scattering,
gravitational, and laboratory claim of ``papers/dst-bec.tex`` numerically
and symbolically against the Lean positive source
``DoubleSpacetimeTheory/Quantum/Bec.lean``.
"""

from __future__ import annotations

import math

import numpy as np
import pytest
import sympy as sp

from calc.bec import (
    A_HE4_U,
    A_RB87_U,
    BARRIER_SLOPE_RS,
    R0_NULL_OVER_LG,
    R0_NULL_OVER_RS,
    U0_NULL,
    ZETA_3_2,
    barrier_adjacent_omegas,
    bogoliubov_branches,
    boson_step_scattering,
    collapse_gravity_bec_bounds,
    delta_n,
    dirac_even_step_reflection,
    dual_torus_mode_sum,
    kaup_mass_solar,
    odd_step_ratio,
    omega_floor,
    photon_sphere_metrics,
    relativistic_sound_speed,
    solve_radial_dst_kg_ground_state,
    spinor_step_infidelity_ferro,
    weak_field_effective_potential,
    weak_field_kappa,
)
from calc.constants import load_codata
from verify.tolerances import assert_abs_close, assert_rel_close


def test_sec1_constitutive_and_barrier_scales() -> None:
    """Verify ``U_0^null``, outermost barrier radii, and weak-field expansions."""
    assert_abs_close(U0_NULL, 1.83226630, abs_tol=1e-7)
    assert_abs_close(R0_NULL_OVER_LG, 0.545772, abs_tol=1e-5)
    assert_abs_close(R0_NULL_OVER_RS, 0.272886, abs_tol=1e-5)
    assert_abs_close(BARRIER_SLOPE_RS, 2.084159, abs_tol=1e-5)

    # Weak-field Taylor series for Omega(U), Phi_eff(U)/c^2, kappa(U).
    u = sp.Symbol("u", positive=True)
    beta = sp.sqrt(2) * sp.asinh(sp.sqrt(u))
    om = sp.cos(beta)
    phi_eff = -(1 - om**4) / 4
    kap = sp.cos(beta) ** 2 * sp.sin(2 * beta) / (sp.sqrt(2) * sp.sinh(sp.sqrt(2) * beta))

    om_ser = sp.series(om, u, 0, 4).removeO()
    phi_ser = sp.series(phi_eff, u, 0, 4).removeO()
    kap_ser = sp.series(kap, u, 0, 3).removeO()

    assert sp.simplify(om_ser - (1 - u + u**2 / 2 - sp.Rational(3, 10) * u**3)) == 0
    assert sp.simplify(phi_ser - (-u + 2 * u**2 - sp.Rational(14, 5) * u**3)) == 0
    assert sp.simplify(kap_ser - (1 - 4 * u + sp.Rational(42, 5) * u**2)) == 0

    # Numerical check of repulsive post-Newtonian softening (+2 c^2 U^2 > 0) at small U.
    for u_val in (1e-4, 1e-3, 1e-2):
        phi_exact = weak_field_effective_potential(u_val)
        assert phi_exact > -u_val  # strictly shallower than Newtonian -U
        assert_rel_close(phi_exact - (-u_val), 2.0 * u_val**2, rel_tol=3e-2)
        assert weak_field_kappa(u_val) < 1.0


def test_sec2_kg_gp_madelung_and_operator_ordering() -> None:
    """Verify DST-KG-GP coupling, operator ordering, and Madelung-Bohm decomposition."""
    hbar, c, m, a_s, e_val, x = sp.symbols("hbar c m a_s E x", positive=True)
    g = 4 * sp.pi * hbar**2 * a_s / m
    lam = 4 * m**2 * g / hbar**4
    assert sp.simplify(lam - 16 * sp.pi * m * a_s / hbar**2) == 0
    assert sp.simplify(lam * hbar**4 * c**4 / (2 * e_val) - 2 * m**2 * c**4 * g / e_val) == 0

    # Exact ordering difference between |Omega|^{3/2} d^2(|Omega|^{3/2} psi) and d(|Omega|^3 d psi).
    om = sp.Function("Om")(x)
    psi = sp.Function("psi")(x)
    op_sym = om ** sp.Rational(3, 2) * sp.diff(om ** sp.Rational(3, 2) * psi, x, 2)
    op_div = sp.diff(om**3 * sp.diff(psi, x), x)
    v_ord = om ** sp.Rational(3, 2) * sp.diff(om ** sp.Rational(3, 2), x, 2)
    assert sp.simplify((op_sym - op_div) - v_ord * psi) == 0

    # 1D Madelung-Bohm decomposition of Eq. (14) -> Eq. (19) and continuity equation.
    s = sp.Function("s")(x)
    phi = sp.Function("phi")(x)
    w = om**3
    kin_re = -(hbar**2 / (2 * m * s)) * (sp.diff(w * sp.diff(s, x), x) - w * s * sp.diff(phi, x) ** 2)
    kin_im = -(hbar**2 / (2 * m * s)) * (
        sp.diff(w * s * sp.diff(phi, x), x) + w * sp.diff(s, x) * sp.diff(phi, x)
    )
    v_s = (hbar / m) * w * sp.diff(phi, x)
    q_om = -(hbar**2 / (2 * m * s)) * sp.diff(w * sp.diff(s, x), x)
    assert sp.simplify(kin_re - (q_om + (m / (2 * w)) * v_s**2)) == 0
    assert sp.simplify((2 * s**2 / hbar) * kin_im + sp.diff(s**2 * v_s, x)) == 0


def test_sec3_relativistic_bogoliubov_causality_and_landau_velocity() -> None:
    """Verify exact relativistic Bogoliubov branches, causality, and Landau critical velocity."""
    for om in (1.0, 0.4, -0.4, -0.05):
        for g_int in (1e-4, 0.2, 5.0, 1e3):
            cs = relativistic_sound_speed(om, m=1.0, g_int=g_int, c=1.0)
            c_light = om * om
            # Universal subluminal ceiling: 0 < c_s < c Omega^2 / sqrt(3) < c Omega^2
            assert 0.0 < cs < c_light / math.sqrt(3.0) < c_light

            # Acoustic branch: omega_-(k)/k -> c_s as k -> 0 and strictly > c_s for all k > 0
            w_small, _ = bogoliubov_branches(1e-5, om, m=1.0, g_int=g_int)
            assert_rel_close(w_small / 1e-5, cs, rel_tol=1e-6)
            for k in (0.01, 0.1, 1.0, 5.0, 50.0):
                w_ac, w_op = bogoliubov_branches(k, om, m=1.0, g_int=g_int)
                assert w_ac / k > cs
                assert w_op > w_ac

            # Gapped optical branch at k = 0: hbar omega_+(0) = |Omega| sqrt(4 m^2 c^4 + 6 g_int)
            _, w_op0 = bogoliubov_branches(0.0, om, m=1.0, g_int=g_int)
            expected_gap = abs(om) * math.sqrt(4.0 + 6.0 * g_int)
            assert_rel_close(w_op0, expected_gap, rel_tol=1e-12)

    # Stiff ultra-relativistic limit approaches c Omega^2 / sqrt(3).
    cs_stiff = relativistic_sound_speed(-0.5, m=1.0, g_int=1e9, c=1.0)
    assert_rel_close(cs_stiff, (0.25) / math.sqrt(3.0), rel_tol=1e-6)


def test_sec4_thermodynamics_tolman_and_barrier_shell_nucleation() -> None:
    """Verify Tolman ceiling and numerical barrier-shell vs core condensate nucleation."""
    for n_lat in (5, 6, 7, 8, 101, 102, 104):
        floor = omega_floor(n_lat)
        assert 0.0 < floor < 1.0
        t_inf = 1.0
        mid = 0.5 * (1.0 + floor)
        for om in (1.0, mid, -mid, floor, -floor):
            t_loc = t_inf / abs(om)
            assert t_inf <= t_loc <= t_inf / floor + 1e-12

    # Weak-field star (U(0) < U_0^null): ground state peaks inside the core (r < R/2).
    weak = solve_radial_dst_kg_ground_state(u_center=0.6, r_star=1.0, mass_scale=15.0, n_grid=300)
    assert weak.r_barrier is None
    assert weak.energy >= weak.energy_floor
    assert weak.r_peak < 0.5

    # Strong-field multilayer torsion star (U(0) > U_0^null): ground state nucleates as
    # a spherical shell localized at the time-reversal barrier r = r_0^null rather than r = 0!
    strong = solve_radial_dst_kg_ground_state(
        u_center=3.0, r_star=1.0, mass_scale=20.0, r_max=2.5, n_grid=400, omega_min=0.05
    )
    assert strong.r_barrier is not None
    assert strong.energy >= strong.energy_floor
    assert abs(strong.r_peak - strong.r_barrier) < 0.05
    # Verify non-condensed suppression at the origin relative to the barrier shell peak.
    assert strong.density_flat[0] < 1e-4 * np.max(strong.density_flat)


def test_sec5_tortoise_vgeom_and_even_odd_lattice_scattering() -> None:
    """Verify V_geom vanishing, even-N transparency, odd-N bandgap, and 16/25 reflection floor."""
    # Symbolic verification of V_geom = Omega (1/Omega)'' = (2 (Omega')^2 - Omega Omega'') / Omega^2.
    rs = sp.Symbol("rs", real=True)
    om_fn = sp.Function("Om")(rs)
    u_fn = sp.Function("u")(rs)
    d_dr = lambda expr: sp.diff(expr, rs) / om_fn**2
    v_geom = om_fn * sp.diff(1 / om_fn, rs, 2)
    assert sp.simplify(d_dr(d_dr(om_fn * u_fn)) - (sp.diff(u_fn, rs, 2) - v_geom * u_fn) / om_fn**3) == 0

    # Near linear barrier Omega(r_*) = -1/(kappa r_*), V_geom == 0 identically.
    kap = sp.Symbol("kap", positive=True)
    assert sp.simplify((-1 / (kap * rs)) * sp.diff(-kap * rs, rs, 2)) == 0

    # Even-N lattices (both 4 | N and N == 2 mod 4): exact symmetric sign flip & unit transmission.
    for n_even in (6, 8, 10, 12, 102, 104):
        om_p, om_m = barrier_adjacent_omegas(n_even)
        assert_abs_close(om_m / om_p, -1.0, abs_tol=1e-12)
        for energy in (1.1 * om_p, 2.0 * om_p, 10.0 * om_p):
            r_b, t_b = boson_step_scattering(energy, om_p, om_m, m=1.0)
            r_f = dirac_even_step_reflection(energy, om_p, m=1.0)
            assert_abs_close(r_b, 0.0, abs_tol=1e-14)
            assert_abs_close(t_b, 1.0, abs_tol=1e-14)
            assert r_f > 0.0  # Dirac fermion still suffers partial reflection

    # Odd-N lattices (N == 1 mod 4 and N == 3 mod 4): asymmetric ratio r_N = 3 - 4 sin^2 delta_N,
    # total-reflection bandgap, monotonic decay above bandgap to floor < 16/25 -> 16/25.
    prev_floor = 0.0
    for n_odd in (5, 7, 9, 11, 21, 101, 1001):
        om_p, om_m = barrier_adjacent_omegas(n_odd)
        r_n = odd_step_ratio(n_odd)
        expected_ratio = -r_n if (n_odd % 4 == 1) else -(1.0 / r_n)
        assert_abs_close(om_m / om_p, expected_ratio, abs_tol=1e-12)

        # Total-reflection bandgap when incident from the smaller-|Omega| side.
        om_lo, om_hi = (om_p, om_m) if abs(om_p) < abs(om_m) else (om_m, om_p)
        e_mid = 0.5 * (abs(om_lo) + abs(om_hi))
        r_gap, t_gap = boson_step_scattering(e_mid, om_lo, om_hi, m=1.0)
        assert r_gap == 1.0 and t_gap == 0.0

        # Above the bandgap, R_B(E) decreases monotonically toward the finite-N floor < 16/25.
        r_floor = ((r_n**2 - 1.0) / (r_n**2 + 1.0)) ** 2
        assert prev_floor < r_floor < 16.0 / 25.0
        prev_floor = r_floor

        energies = [1.05 * abs(om_hi), 2.0 * abs(om_hi), 10.0 * abs(om_hi), 1e3 * abs(om_hi)]
        refs = [boson_step_scattering(e, om_lo, om_hi, m=1.0)[0] for e in energies]
        for r_cur, r_next in zip(refs, refs[1:]):
            assert r_cur > r_next > r_floor
        assert_rel_close(refs[-1], r_floor, rel_tol=1e-4)

    # Large odd N approaches 16/25 = 0.64 with leading correction -(96/125) delta_N^2.
    d_big = delta_n(1001)
    r_big = odd_step_ratio(1001)
    r_floor_big = ((r_big**2 - 1.0) / (r_big**2 + 1.0)) ** 2
    assert_rel_close(16.0 / 25.0 - r_floor_big, (96.0 / 125.0) * d_big**2, rel_tol=1e-3)


def test_sec6_kaup_photon_sphere_and_galactic() -> None:
    """Verify Kaup boson-star mass, DST photon sphere, shadow excess, and coth(1)."""
    assert_rel_close(kaup_mass_solar(1e-10), 0.846, rel_tol=1e-3)

    ph = photon_sphere_metrics()
    assert_abs_close(ph["r_ph_over_rs"], 1.082767, abs_tol=1e-5)
    assert_abs_close(ph["b_crit_over_lg"], 5.593067, abs_tol=1e-5)
    assert_abs_close(ph["shadow_excess_frac"], 0.07638, abs_tol=1e-4)

    coth_1 = 1.0 / math.tanh(1.0)
    assert 1.31 < coth_1 < 1.32


def test_sec7_dual_coherence_torus_and_lab_bounds() -> None:
    """Verify spinor fidelity (ferro vs polar), dual 3-torus freeze-out, l_Q, and collapse bounds."""
    # Ferromagnetic spin-1 condensate: F=1, N_bos=1e7, N=1e19 -> ~1.97e-30 (< 2.0e-30).
    infid = spinor_step_infidelity_ferro(f_spin=1.0, n_bos=1e7, n_lat=1e19)
    assert_rel_close(infid, 1.9739e-30, rel_tol=1e-3)
    assert infid < 2.0e-30

    # Spin-1 polar vs ferromagnetic single-atom survival on Sym^2(C^2).
    for n_lat in (10, 50, 500):
        theta = 2.0 * math.pi / n_lat
        f_ferro = math.cos(theta / 2.0) ** 4
        f_polar = math.cos(theta) ** 2
        assert f_polar < f_ferro
        ratio = (1.0 - f_polar) / (1.0 - f_ferro)
        if n_lat >= 500:
            assert_rel_close(ratio, 2.0, rel_tol=1e-4)

    # Dual 3-torus (Z/NZ)^3: low-T freeze-out -> zeta(3/2), high-T -> N^3 zeta(3/2).
    n_torus = 5
    low_t_sum = dual_torus_mode_sum(n_torus, beta_e_dual=40.0)
    high_t_sum = dual_torus_mode_sum(n_torus, beta_e_dual=1e-6)
    assert_rel_close(low_t_sum, ZETA_3_2, rel_tol=1e-10)
    assert_rel_close(high_t_sum, (n_torus**3) * ZETA_3_2, rel_tol=1e-2)

    # Electrostatic length l_Q and lambda_Q = l_Q / a_0.
    codata = load_codata()
    assert_rel_close(codata.ell_q, 1.3807e-36, rel_tol=1e-3)
    assert_rel_close(codata.lambda_q, 2.6091e-26, rel_tol=1e-3)

    # Collapse-gravity heating and decoherence bounds for Rb-87 at dz = 0.5 m.
    b1 = collapse_gravity_bec_bounds(mass_amu=A_RB87_U, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_rel_close(b1["e_dot_heat_w"], 5.642e-50, rel_tol=1e-3)
    assert_rel_close(b1["t_dot_k_per_s"], 2.724e-27, rel_tol=1e-3)
    assert_rel_close(b1["gamma_decoh_single_s_inv"], 1.830e-7, rel_tol=1e-3)
    assert_rel_close(b1["gamma_decoh_noon_s_inv"], 0.1830, rel_tol=1e-3)

    b19 = collapse_gravity_bec_bounds(mass_amu=A_RB87_U, delta_z=0.5, lam=1e19, n_bos_noon=10**6)
    assert_rel_close(b19["gamma_decoh_single_s_inv"], 1.830e-26, rel_tol=1e-3)
    assert_rel_close(b19["gamma_decoh_noon_s_inv"], 1.830e-20, rel_tol=1e-3)

    # Liquid He-4 ideal T_BEC scale at saturation density (145.0 kg/m^3 -> 3.134 K).
    m_he4 = A_HE4_U * codata.u_amu
    n_he4 = 145.0 / m_he4
    t_bec_he4 = (2.0 * math.pi * codata.hbar**2 / (m_he4 * codata.k_b)) * (n_he4 / ZETA_3_2) ** (
        2.0 / 3.0
    )
    assert_abs_close(t_bec_he4, 3.134, abs_tol=5e-3)
