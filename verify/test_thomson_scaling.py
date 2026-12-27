"""Verification suite for papers/dst-thomson-scaling.tex and calc/thomson_scaling.py.

All radii and energies are in dimensionless charge-length units ``x = R / ℓ_E``
and ``V = ℓ_E V_E / (k e²)`` unless stated otherwise. Tests cross-check every
machine-checked identity of ``DoubleSpacetimeTheory.ElectronShell.ThomsonScaling``
(inverse-distance strict concavity and Jensen chord-dispersion drop, exact UV
ring-kernel factorization and ``3√3/(16√2)`` bound, zero-integral 2D continuum
energy and breathing curvature, metastable escape barrier beyond ``C_far > Z``,
Caspar--Klug topology, and cubic ``κ ∝ -η³`` near-barrier onset) together with
cross-element periodic-table milestones from ``Z = 4`` through ``Z = 122+``.
"""

from __future__ import annotations

import math
import numpy as np

from calc.core import channel_beta, channel_omega, kappa
from calc.thomson_scaling import (
    R0_EQ,
    R0_NULL,
    R1_NULL,
    U0_NULL,
    UV_RING_BOUND,
    antiprism_optimal,
    bipyramid_chord_groups,
    bipyramid_coulomb_unbinding_n,
    bipyramid_shell_thresholds,
    breathing_equilibrium_chords,
    breathing_equilibrium_groups,
    caspar_klug_vertices,
    chiral_octahedral_orbit,
    continuum_1d_equilibrium,
    continuum_2d_equilibrium,
    continuum_phase_boundaries,
    dkappa_dx,
    fibonacci_sphere,
    inv_potential,
    kernel_landmarks,
    pair_distances_array,
    pair_v,
    pair_vp,
    pair_vpp,
    platonic_vertices,
    thomson_optimize,
)
from verify.tolerances import assert_abs_close, assert_rel_close


def test_lean_concavity_jensen_and_sublinearity() -> None:
    """Verify Lean theorems: g'(u)=κ(β(u)), strict concavity on [0, U0_null], g(u)<u, Jensen drop."""
    us = np.linspace(0.02, U0_NULL - 0.02, 50)
    kappas = []
    for u in us:
        g = inv_potential(float(u))
        assert 0.0 <= g <= 0.25
        assert g < float(u)
        h = 1e-6
        dg_num = (inv_potential(float(u) + h) - inv_potential(float(u) - h)) / (2.0 * h)
        k_val = float(kappa(math.sqrt(2.0) * math.asinh(math.sqrt(float(u)))))
        assert_abs_close(dg_num, k_val, abs_tol=1e-8)
        kappas.append(k_val)
    # Strictly decreasing derivative on (0, U0_null) => strict concavity
    assert all(kappas[i] > kappas[i + 1] for i in range(len(kappas) - 1))

    # Jensen chord-dispersion drop on N=12 icosahedron vs N=12 bipyramid D_10h at common x=1.5
    x = 1.5
    ico_d = pair_distances_array(platonic_vertices(12))
    bip_g = bipyramid_chord_groups(10)
    assert float(np.min(ico_d)) * x > R0_NULL
    assert min(d for _, d in bip_g) * x > R0_NULL

    # Weighted average vs invPotential(mean_u) strictly satisfies Jensen bound
    for weights, dists in [
        (np.ones_like(ico_d), ico_d),
        (np.array([m for m, _ in bip_g], dtype=float), np.array([d for _, d in bip_g])),
    ]:
        u_arr = 1.0 / (dists * x)
        w_sum = float(np.sum(weights))
        lhs = float(np.sum(weights * np.array([inv_potential(float(u)) for u in u_arr])))
        rhs = w_sum * inv_potential(float(np.sum(weights * u_arr)) / w_sum)
        assert lhs < rhs


def test_lean_uv_ring_kernel_bound_and_near_barrier_cubic_onset() -> None:
    """Verify κ(β(r))/r = cos³β sinβ / (√2 √(1+r)) ≤ 3√3/(16√2) and cubic κ ∝ -η³ onset."""
    # Check across both positive-time (Ω > 0) and deep negative-time (Ω < 0) radii
    for r in [1e-4, 1e-3, 0.01, R0_EQ * 0.7, 0.1, 0.25, R0_NULL * 0.9, 1.0, 5.0]:
        b = channel_beta(1.0, r)
        lhs = float(kappa(b)) / r
        rhs = (math.cos(b) ** 3) * math.sin(b) / (math.sqrt(2.0) * math.sqrt(1.0 + r))
        assert_abs_close(lhs, rhs, abs_tol=1e-12)
        assert abs(lhs) <= UV_RING_BOUND / math.sqrt(1.0 + r) + 1e-15
        assert abs(lhs) < UV_RING_BOUND

    # Near-barrier scaling limits at r = r0_null (entering Ω < 0 side: r = r0_null * (1 - η))
    b_prime_0 = -math.sqrt(2.0) / (R0_NULL**2 * math.sinh(math.pi / math.sqrt(2.0)))
    c_omega = -b_prime_0
    c_kappa = 2.0 * ((-b_prime_0) ** 3) / (math.sqrt(2.0) * math.sinh(math.pi / math.sqrt(2.0)))
    c_v = (b_prime_0**4) / 4.0
    eps = 1e-4
    r_neg = R0_NULL - eps  # strictly inside negative-time layer (Ω < 0)
    assert channel_omega(1.0, r_neg) < 0.0
    assert float(kappa(channel_beta(1.0, r_neg))) < 0.0
    assert_rel_close(channel_omega(1.0, r_neg) / (-eps), c_omega, rel_tol=1e-3)
    assert_rel_close(float(kappa(channel_beta(1.0, r_neg))) / ((-eps) ** 3), c_kappa, rel_tol=2e-3)
    # Use exact algebraic form -(cos^4 β)/4 = v(r) - 1/4 to avoid float64 subtraction at 1e-16
    assert_rel_close(-(channel_omega(1.0, r_neg) ** 4) / (4.0 * eps**4), -c_v, rel_tol=2e-3)
    # Also test direct v(r) - 1/4 at eps = 1e-3 (above float64 cancellation floor)
    eps_v = 1e-3
    assert_rel_close((pair_v(R0_NULL - eps_v) - 0.25) / (eps_v**4), -c_v, rel_tol=1.5e-2)


def test_kernel_vpp_landmarks_and_sign_zones() -> None:
    """Verify exact sign-change anatomy of v''(r) governing the universal curvature dip-rebound."""
    lm = kernel_landmarks()
    assert_abs_close(lm.r0_null, 0.54577220, abs_tol=1e-7)
    assert_abs_close(lm.r0_eq, 0.04817451, abs_tol=1e-7)
    assert_abs_close(lm.r1_null, 0.00511552, abs_tol=1e-7)
    assert_abs_close(lm.r_infl_inner, 0.08145069, abs_tol=1e-6)
    assert_abs_close(lm.r_soft_min, 0.115121, abs_tol=1e-4)
    assert_abs_close(lm.vpp_soft_min, -22.7804, abs_tol=2e-3)
    assert_abs_close(lm.r_kappa_min, 0.137128, abs_tol=1e-4)
    assert_abs_close(lm.kappa_min, -0.0258411, abs_tol=1e-6)
    assert_abs_close(lm.r_outer_soft_min, 0.909355, abs_tol=2e-4)
    assert_abs_close(lm.vpp_outer_soft_min, -0.048714, abs_tol=1e-5)
    assert_abs_close(lm.r_infl_outer, 2.00853664, abs_tol=1e-6)

    # Check sign zones of v''(r): positive inside r_infl_inner, negative on (r_infl_inner, r_infl_outer), positive outside
    assert pair_vpp(0.06) > 0.0
    assert pair_vpp(0.115) < -20.0
    assert pair_vpp(0.30) < 0.0
    assert pair_vpp(1.00) < 0.0
    assert pair_vpp(2.50) > 0.0
    # Cross-check analytic pair_vpp against finite difference of pair_vp
    for r in [0.07, 0.15, 0.80, 2.20]:
        h = 1e-6
        vpp_fd = (pair_vp(r + h) - pair_vp(r - h)) / (2.0 * h)
        assert_rel_close(pair_vpp(r), vpp_fd, rel_tol=1e-6)
        dk_fd = (
            float(kappa(channel_beta(1.0, r + h))) - float(kappa(channel_beta(1.0, r - h)))
        ) / (2.0 * h)
        assert_rel_close(dkappa_dx(r), dk_fd, rel_tol=1e-6)


def test_exact_2d_and_1d_continuum_limits_and_dimensional_inversion() -> None:
    """Verify zero-integral 2D continuum laws, 1D UV-finite ring limit, and U_1D < U_2D inversion."""
    c2 = continuum_2d_equilibrium(1.0)
    c1 = continuum_1d_equilibrium(1.0)

    # Exact Lean zero-integral identities for 2D sphere match direct quadrature
    assert_abs_close(c2.u_direct, c2.u_zero_integral, abs_tol=1e-9)
    assert_abs_close(c2.k_direct, c2.k_zero_integral, abs_tol=1e-7)

    assert_abs_close(c2.x_star, 1.07082501, abs_tol=1e-6)
    assert_abs_close(c2.u_zero_integral, -0.12962530, abs_tol=1e-6)
    assert_abs_close(c2.k_zero_integral, 0.03031748, abs_tol=1e-6)
    assert_abs_close(c2.f_breach_null, 0.064942, abs_tol=1e-5)

    assert_abs_close(c1.x_star, 0.948738, abs_tol=2e-5)
    assert_abs_close(c1.u_inf, -0.133504, abs_tol=2e-5)
    assert_abs_close(c1.k_inf, 0.025881, abs_tol=2e-5)
    assert_abs_close(c1.f_breach_null, 0.185735, abs_tol=5e-5)
    assert_abs_close(c1.f_breach_eq, 0.016165, abs_tol=2e-5)
    assert_abs_close(c1.x_escape, 946.21, abs_tol=0.5)

    # Dimensional energy inversion: 1D ring strictly undercuts 2D sphere in DST outer well!
    assert c1.u_inf < c2.u_zero_integral
    assert_abs_close(c1.u_inf - c2.u_zero_integral, -0.003879, abs_tol=2e-5)
    # Asymptotic curvature softening ratio K_1D / K_2D ≈ 0.8537 (-14.63%)
    assert_abs_close(c1.k_inf / c2.k_zero_integral, 0.85368, abs_tol=5e-4)


def test_metastable_phase_diagram_and_coulomb_unbinding_breakdown() -> None:
    """Verify saddle-node confinement below Coulomb γ=1/2, cation collapse, and N=491 unbinding."""
    pb = continuum_phase_boundaries()
    # 2D sphere super-anion confinement down to γ_min = 0.426480 < 0.500000 (N/Z = 2.3448)
    assert_abs_close(pb.x0_2d, 0.563508, abs_tol=2e-5)
    assert_abs_close(pb.gamma_min_2d, 0.426480, abs_tol=2e-5)
    assert_abs_close(pb.x_c_2d, 7.4361, abs_tol=5e-3)
    assert_abs_close(pb.gamma_max_2d, 33.591, abs_tol=0.05)
    assert pb.gamma_min_2d < 0.5

    # 1D ring metastability window (0.383996, 1.885195) encompasses neutral γ = 1
    assert_abs_close(pb.x0_1d, 0.638072, abs_tol=2e-5)
    assert_abs_close(pb.gamma_min_1d, 0.383996, abs_tol=2e-5)
    assert_abs_close(pb.x_c_1d, 4.7723, abs_tol=5e-3)
    assert_abs_close(pb.gamma_max_1d, 1.885195, abs_tol=5e-5)
    assert pb.gamma_min_1d < 1.0 < pb.gamma_max_1d

    # Exact finite-N Coulomb far-field unbinding for D_{(N-2)h} at N = 491, yet DST stays bound!
    n_unbind = bipyramid_coulomb_unbinding_n()
    assert n_unbind == 491
    res_490 = breathing_equilibrium_groups(bipyramid_chord_groups(488), 490)
    res_491 = breathing_equilibrium_groups(bipyramid_chord_groups(489), 491)
    res_600 = breathing_equilibrium_groups(bipyramid_chord_groups(598), 600)
    assert res_490.c_far < 490.0
    assert res_491.c_far > 491.0
    assert res_600.c_far > 600.0
    assert res_491.k_per_n2 > 0.025 and res_600.k_per_n2 > 0.025


def test_bipyramid_shell_ladder_trough_and_antiprism_trough() -> None:
    """Verify exact D_{(N-2)h} shell-breach ladder, N=57 trough, N=124 β>π breach, and N=84 D_md trough."""
    shells, first_eq = bipyramid_shell_thresholds(135)
    assert shells[1] == 15   # P  (matches test_silicon/test_phosphorus)
    assert shells[2] == 27   # Co (matches test_cobalt)
    assert shells[3] == 36   # Kr (matches test_krypton)
    assert shells[4] == 45   # Rh
    assert shells[5] == 54   # Xe (closes Period 5)
    assert shells[6] == 64   # Gd
    assert shells[7] == 74   # W
    assert shells[8] == 85   # At
    assert shells[9] == 96   # Cm
    assert shells[10] == 107 # Bh
    assert shells[11] == 119 # Uue
    assert shells[12] == 130
    assert first_eq == 124

    # Cross-check N=32 (Ge) and N=36 (Kr) against element tests
    r32 = breathing_equilibrium_groups(bipyramid_chord_groups(30), 32)
    r36 = breathing_equilibrium_groups(bipyramid_chord_groups(34), 36)
    assert_abs_close(r32.x_star, 1.01565, abs_tol=5e-5)
    assert_abs_close(r32.curvature, 26.567, abs_tol=3e-3)
    assert_abs_close(r36.x_star, 0.98898, abs_tol=5e-5)
    assert_abs_close(r36.curvature, 30.807, abs_tol=3e-3)
    assert r36.m_breach_null == 102

    # Curvature dip-rebound trough at N = 57 (K_min = 0.017721) and radius trough at N = 66
    r56 = breathing_equilibrium_groups(bipyramid_chord_groups(54), 56)
    r57 = breathing_equilibrium_groups(bipyramid_chord_groups(55), 57)
    r58 = breathing_equilibrium_groups(bipyramid_chord_groups(56), 58)
    assert r57.k_per_n2 < r56.k_per_n2 and r57.k_per_n2 < r58.k_per_n2
    assert_abs_close(r57.k_per_n2, 0.017721, abs_tol=5e-6)

    r65 = breathing_equilibrium_groups(bipyramid_chord_groups(63), 65)
    r66 = breathing_equilibrium_groups(bipyramid_chord_groups(64), 66)
    r67 = breathing_equilibrium_groups(bipyramid_chord_groups(65), 67)
    assert r66.x_star < r65.x_star and r66.x_star < r67.x_star
    assert_abs_close(r66.x_star, 0.898861, abs_tol=5e-6)

    # First β > π breach at N = 124
    r123 = breathing_equilibrium_groups(bipyramid_chord_groups(121), 123)
    r124 = breathing_equilibrium_groups(bipyramid_chord_groups(122), 124)
    assert r123.m_breach_eq == 0 and r124.m_breach_eq == 122
    assert channel_beta(1.0, r124.d_min_x) > math.pi

    # Class II antiprism D_{md} trough at N = 84 (m = 42)
    _, ch41 = antiprism_optimal(41)
    _, ch42 = antiprism_optimal(42)
    _, ch43 = antiprism_optimal(43)
    a82 = breathing_equilibrium_groups(ch41, 82)
    a84 = breathing_equilibrium_groups(ch42, 84)
    a86 = breathing_equilibrium_groups(ch43, 86)
    assert a84.k_per_n2 < a82.k_per_n2 and a84.k_per_n2 < a86.k_per_n2
    assert_abs_close(a84.k_per_n2, 0.026687, abs_tol=5e-6)


def test_thomson_magic_sequence_cd48_shield_in49_breach_and_euler_lockin() -> None:
    """Verify Platonic/Caspar-Klug magic spikes, Cd(48) shield -> In(49) breach, and Hf(72) 3N-6 lock-in."""
    # Exact Platonic & pentakis dodecahedron (N=32) cross-checks
    r12 = breathing_equilibrium_chords(pair_distances_array(platonic_vertices(12)), 12)
    assert_abs_close(r12.d_min * math.sqrt(12), 3.64237, abs_tol=5e-5)
    assert r12.m_breach_null == 0

    pts32 = np.vstack([platonic_vertices(12), platonic_vertices(20)])
    r32 = breathing_equilibrium_chords(pair_distances_array(pts32), 32)
    assert_abs_close(r32.c_far * 32, 412.261275, abs_tol=2e-5)
    assert_abs_close(r32.d_min_x, 0.70369, abs_tol=5e-5)
    assert_abs_close(r32.curvature, 33.499, abs_tol=3e-3)
    assert_abs_close(r32.d_min * math.sqrt(32), 3.62521, abs_tol=5e-5)
    assert r32.m_breach_null == 0

    # Chiral octahedral N = 24 (Cr)
    _, pts24 = thomson_optimize(chiral_octahedral_orbit((1.0, 0.45, 0.22)), max_iter=600)
    r24 = breathing_equilibrium_chords(pair_distances_array(pts24), 24)
    assert_abs_close(r24.c_far * 24, 223.347074, abs_tol=5e-5)
    assert_abs_close(r24.d_min * math.sqrt(24), 3.5165, abs_tol=5e-4)

    # Periodic-table global Thomson breach threshold:
    # N=47 (Ag) outside (-0.18%), N=48 (Cd, chiral O) shields back out (-3.26%), N=49 (In) breaches (+1.17%, 9 pairs)!
    def best_thomson(n: int, seeds: int = 4) -> tuple[float, np.ndarray]:
        be, bx = 1e30, None
        for s in range(seeds):
            e, x = thomson_optimize(fibonacci_sphere(n, s), max_iter=800)
            if e < be:
                be, bx = e, x
        return be, bx

    e47, x47 = best_thomson(47, seeds=6)
    e48, x48 = best_thomson(48, seeds=4)
    e49, x49 = best_thomson(49, seeds=6)
    r47 = breathing_equilibrium_chords(pair_distances_array(x47), 47)
    r48 = breathing_equilibrium_chords(pair_distances_array(x48), 48)
    r49 = breathing_equilibrium_chords(pair_distances_array(x49), 49)

    assert_abs_close(e47, 927.059271, abs_tol=2e-4)
    assert_abs_close(e48, 968.713455, abs_tol=2e-4)
    assert_abs_close(e49, 1011.557183, abs_tol=2e-4)
    assert r47.m_breach_null == 0 and r47.d_min_x > R0_NULL
    assert r48.m_breach_null == 0 and r48.d_min_x > r47.d_min_x  # Magic O shielding spike!
    assert r48.d_min * math.sqrt(48) > 3.54
    assert r49.m_breach_null == 9 and r49.d_min_x < R0_NULL and r49.omega_min < 0.0

    # Caspar-Klug icosahedral Euler triangulation lock-in M_br = 3N - 6 at N = 72 (Hf, T=7) and N = 122 (T=12)
    for (h, k), n_exp, e_coul_max in [((2, 1), 72, 2255.9), ((2, 2), 122, 6700.5)]:
        pts = caspar_klug_vertices(h, k)
        assert pts.shape[0] == n_exp
        e_opt, pts_opt = thomson_optimize(pts, max_iter=350)
        assert e_opt < e_coul_max
        res = breathing_equilibrium_chords(pair_distances_array(pts_opt), n_exp)
        assert res.m_breach_null == 3 * n_exp - 6
        assert res.omega_min < 0.0 and res.kappa_min < 0.0
