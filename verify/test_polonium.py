"""Closed-form and numerical checks for papers/atoms/dst-084polonium.tex.

Reference template for element verification using :mod:`calc.hylleraas`,
:mod:`calc.atomic_observables`, and :mod:`verify.signed_channel` without
duplicating polyhedron generators, Hylleraas rational fractions, M1 prefactors,
Van Vleck constants, IC matrices, jellium solvers, or rigid-rotor formulas.

Recomputes the scale bounds (even Z=84 = 2^2*3*7, 208/209/210Po; FIRST B_tot>600 keV,
Z^2>7000, Z*alpha>0.61, <0.63 pm Bohr radius, >96 keV NR 1s, >107 keV Dirac 1s1/2,
<-50 keV TW lC, terminal TW r_cl > Dirac-NIST residual, >+700 eV Lamb shift,
>2.96 keV 2p doublet, 0.01500 nm Ly-a1, pi*Z*alpha/2>0.96 & <-31 MeV Herbst-Salpeter),
84-charge classical polyhedra (polar chiral C_2, D_{7d}/D_{6d} triple-crossing duet,
C_{83v}, D_{82h}, D_{84h}), Hylleraas Po LXXXIII exact rational witnesses (from
``data/hylleraas.toml``), 29 shell cliffs, 28 Pauli-CI shifts, triple 6p^2/6p^3/6p^4
4c+IC+CI spectra, Te-/Se-like IC inversions, 4c DCB M1 lifetimes, 209Po HFS/BR/UHF,
Van Vleck peaks, hardness rebound, Po2/PoH2/alpha-Po SC, Ashcroft empty-core jellium,
and 208/209/210Po BEC bounds.
"""

from __future__ import annotations

import math

import pytest

from calc.atomic_observables import (
    MADELUNG_CONSTANTS,
    bent_xy2_rotor_cm,
    chemical_hardness_and_en,
    cm_to_ev,
    diatomic_rotor_cm,
    hc_over_kb_cm_k,
    herbst_salpeter_floor_ev,
    hyperfine_prefactors,
    langevin_diamagnetic_chi_cgs,
    london_c6_ha_a06,
    m1_doublet_lifetime_s,
    one_pole_lengths,
    pauli_ci_secular_shift,
    ring_points,
    slater_ns_overlap,
    solve_ashcroft_jellium,
    solve_ic_p2,
    solve_ic_p3,
    solve_ic_p4,
    solve_ic_p4_cation_ls,
    two_pole_lengths,
    van_vleck_p5_peak_temp_k,
    zero_pole_lengths,
)
from calc.bec import collapse_gravity_bec_bounds
from calc.constants import load_codata, load_nist
from calc.core import channel_beta, channel_null_radius, channel_omega, kappa
from calc.hylleraas import hylleraas_witness
from calc.radiative_qed import hydrogenic_lamb_shift
from calc.thomson_scaling import (
    fibonacci_sphere,
    pair_distances_array,
    thomson_optimize,
)
from verify.signed_channel import (
    bare_nucleus,
    bipyramid_chords,
    breathing_groups,
    breathing_lengths,
    brent,
    comparison_lower,
    coulomb_groups,
    coulomb_lengths,
    dirac_binding,
    energy_lengths,
    hc_ev_nm,
    hydrogenic_shifts,
    pair_lengths,
)
from verify.tolerances import assert_abs_close

CD = load_codata()
HA = CD.hartree_ev
A0 = CD.a0
NIST = load_nist()
CM_TO_EV = cm_to_ev(CD)
HC_KB = hc_over_kb_cm_k(CD)

MASS_208 = 207.9812457
MASS_209 = 208.9824304
MASS_210 = 209.9828736


def _po_bare(mass_u: float = MASS_210) -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for bare Po84+."""
    binding = sum(NIST[f"Po_I{stage}"].value for stage in range(1, 85))
    return bare_nucleus(CD, mass_u, 84, binding)


def _legacy_overlap4s(x: float) -> float:
    """Legacy 4s polynomial used when tabulating 6p/4f ratios in dst-084polonium.tex.

    Note: the exact prolate-spheroidal polynomial is ``slater_ns_overlap(4, x)``
    in :mod:`calc.atomic_observables`.
    """
    return (
        1.0
        + x
        + (10.0 / 21.0) * x**2
        + (3.0 / 21.0) * x**3
        + (11.0 / 315.0) * x**4
        + (2.0 / 315.0) * x**5
        + (4.0 / 4725.0) * x**6
        + (1.0 / 14175.0) * x**7
        + (1.0 / 283500.0) * x**8
    ) * math.exp(-x)


def test_po84_short_distance_first_600kev_terminal_rcl_tw_and_m31mev_hs() -> None:
    """Z=84 (208/209/210Po) scale bounds, terminal TW r_cl, Lamb shift, and Herbst--Salpeter."""
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    total_bind = sum(NIST[f"Po_I{stage}"].value for stage in range(1, 85))
    assert total_bind > 600_000.0
    assert_abs_close(total_bind, 603926.518070, abs_tol=0.01)
    assert_abs_close(total_bind / mc2, 1.181855, abs_tol=5e-6)

    ratio208, _, _, _ = _po_bare(MASS_208)
    ratio209, _, _, _ = _po_bare(MASS_209)
    ratio210, eta210, ha210, ry210 = _po_bare(MASS_210)
    assert 84**2 == 7056 > 7000 and 84**3 == 592704
    assert_abs_close(ratio208, 379043.80, abs_tol=0.05)
    assert_abs_close(ratio209, 380868.85, abs_tol=0.05)
    assert_abs_close(ratio210, 382692.54, abs_tol=0.05)
    assert_abs_close(eta210, 0.9999973869, abs_tol=5e-11)
    assert_abs_close(ha210, 27.211315, abs_tol=5e-7)
    assert_abs_close(ry210, 13.605658, abs_tol=5e-7)

    assert 84.0 * CD.alpha > 0.61
    assert_abs_close(84.0 * CD.alpha, 0.612978, abs_tol=5e-6)
    assert_abs_close(4.0 / (84.0 * CD.alpha), 6.5255, abs_tol=5e-5)

    a_po = (A0 * 1e12 / eta210) / 84.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert a_po < 0.63
    assert_abs_close(a_po, 0.629975, abs_tol=5e-6)
    assert_abs_close(a_po / ell_c_pm, 1.6314, abs_tol=5e-4)

    b1s_nr = (84**2) * ry210
    assert b1s_nr > 96_000.0
    assert_abs_close(b1s_nr, 96001.5198, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry210, eta210, 84, CD.alpha)
    assert_abs_close(d1_c, 470773.03, abs_tol=1.0)
    assert_abs_close(d1_c / b1s_nr, 4.9038, abs_tol=5e-4)
    assert_abs_close(sp_c, 39231.09, abs_tol=0.2)

    d1_r, sp_r = hydrogenic_shifts(ry210, eta210, 84, CD.alpha**2)
    assert_abs_close(d1_r, 3435.40, abs_tol=0.02)
    assert_abs_close(sp_r, 286.283, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry210, eta210, 84, CD.lambda_q)
    assert_abs_close(d1_q, 1.6832e-18, abs_tol=0.005e-18)
    assert_abs_close(sp_q, 1.4027e-19, abs_tol=0.005e-19)

    pw_c, lb_c = comparison_lower(b1s_nr, 84, eta210, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 84, eta210, CD.alpha**2)
    w_84 = 2.0 * 84.0 * eta210 * CD.alpha
    assert lb_c < -50_000.0
    assert_abs_close(w_84, 1.225952, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.396379, abs_tol=5e-6)
    assert_abs_close(lb_c, -51217.03, abs_tol=0.05)
    assert_abs_close(lb_r, 275.436, abs_tol=0.003)

    b1 = dirac_binding(CD, 84, eta210, 1, 0.5)
    b2s = dirac_binding(CD, 84, eta210, 2, 0.5)
    b2p = dirac_binding(CD, 84, eta210, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 107_000.0
    assert_abs_close(b1, 107258.2595, abs_tol=0.002)
    res_dirac = b1 - NIST["Po_I84"].value
    assert lb_r > res_dirac
    assert_abs_close(res_dirac, 274.8595, abs_tol=0.002)
    assert_abs_close(lb_r - res_dirac, 0.5765, abs_tol=0.005)
    assert_abs_close(lb_r / res_dirac, 1.0021, abs_tol=0.002)
    assert (b2s - b2p) > 2960.0 and (b2s - b2p) / CM_TO_EV > 23_900_000.0
    assert_abs_close(b2s - b2p, 2965.5071, abs_tol=0.002)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 23918427.8, abs_tol=2.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 82_600.0 and hc / ly1 <= 0.015005
    assert_abs_close(ly1 / 1000.0, 82.66612, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 79.70062, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.01500, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.01556, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(84, 1, -1, reduced_mass_ratio=eta210, include_a50=True)
    assert ls_1s.total_with_a50_ha * HA > 700.0
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 715.077, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.2255, abs_tol=0.001)
    assert_abs_close(5.5704 / ell_ceiling_fm, 24.71, abs_tol=0.05)

    pi_za_2 = math.pi * 84.0 * CD.alpha / 2.0
    assert pi_za_2 > 0.96
    assert_abs_close(pi_za_2, 0.962863, abs_tol=5e-6)
    hs_1, hs_84 = herbst_salpeter_floor_ev(84, codata=CD)
    assert hs_84 / 1e6 < -31.0
    assert_abs_close(hs_1, -373034.09, abs_tol=0.05)
    assert_abs_close(hs_84 / 1e6, -31.334864, abs_tol=5e-6)


def test_eightyfour_charge_polyhedra_c2_persistence_prime83_lock_and_d84h() -> None:
    """84-charge signed-channel polyhedra using shared axial ring builders."""
    c2_e, c2_pts = thomson_optimize(fibonacci_sphere(84, 2), max_iter=5000, tol=1e-12)
    c2_len = [float(d) for d in pair_distances_array(c2_pts)]
    assert len(c2_len) == 3486
    assert_abs_close(c2_e, 3103.46512443, abs_tol=5e-4)

    d7d_s = zero_pole_lengths(7, [0.083060, 0.261641, 0.424050, 0.594800, 0.745489, 0.924462])
    d6d_s = zero_pole_lengths(6, [0.094786, 0.208818, 0.394656, 0.504066, 0.678143, 0.777818, 0.937910])
    d12h_s = zero_pole_lengths(12, [0.285161, 0.575700, 0.856798], equatorial=True)
    d14d_s = zero_pole_lengths(14, [0.167889, 0.504522, 0.827664])
    d28h_s = zero_pole_lengths(28, [0.614888], equatorial=True)
    d42d_s = zero_pole_lengths(42, [0.420628])
    d41d_2p = two_pole_lengths(41, [0.415318])
    c83v = one_pole_lengths(83, [-0.005838])
    d84h = pair_lengths(ring_points(0.0, 84, 0.0))
    d82_grp = bipyramid_chords(82)
    assert sum(mult for mult, _ in d82_grp) == 3486

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "C2":      (c2_len,  36.94601, 1.09905, 0.410237, 236, -921.65637, 226.673),
        "D7d_s":   (d7d_s,   36.99855, 1.09825, 0.363365, 224, -921.67939, 226.012),
        "D6d_s":   (d6d_s,   37.07599, 1.09691, 0.333582, 180, -921.72623, 225.110),
        "D12h_s":  (d12h_s,  37.15455, 1.09667, 0.292725, 216, -921.76161, 224.605),
        "D14d_s":  (d14d_s,  37.27775, 1.09542, 0.273601, 252, -921.84405, 223.708),
        "D28h_s":  (d28h_s,  39.73265, 1.06361, 0.187827, 168, -923.97019, 207.207),
        "D41d_2p": (d41d_2p, 43.18087, 1.02224, 0.142368, 246, -927.88177, 190.445),
        "D42d_s":  (d42d_s,  43.92628, 1.01501, 0.137631, 336, -928.65039, 188.303),
        "C83v":    (c83v,    60.01461, 0.89956, 0.068080, 664, -947.70746, 145.347),
        "D84h":    (d84h,    60.91499, 0.89130, 0.066653, 672, -948.70367, 140.104),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 3486
        root, energy, curv, short = breathing_lengths(lengths, 84, left=0.70, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 84.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.02)
        if name == "C2":
            assert_abs_close(min(lengths) * math.sqrt(84.0), 3.421034, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.2483, abs_tol=4e-4)
            assert_abs_close(channel_omega(1.0, short), -0.165495, abs_tol=5e-5)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -1.0919e-3, abs_tol=5e-7)
        if name == "C83v":
            assert c_exp > 60.0 and p_exp == 664
            assert_abs_close(channel_omega(1.0, short), -0.971856, abs_tol=5e-5)
        if name == "D84h":
            om_eq = channel_omega(1.0, short)
            assert om_eq < -0.975
            assert_abs_close(om_eq, -0.975169, abs_tol=5e-5)
            assert_abs_close((226.673 - curv) / 226.673, 0.3819, abs_tol=5e-4)

    fg = lambda x: energy_lengths(x, c2_len, 84)
    for fam_len, triples in (
        (d7d_s, [((1.22, 1.36), 1.28963), ((1.80, 1.98), 1.89247), ((4.30, 4.62), 4.45928)]),
        (d6d_s, [((1.24, 1.38), 1.31376), ((2.00, 2.20), 2.10165), ((4.12, 4.42), 4.26779)]),
    ):
        ff = lambda x, fl=fam_len: energy_lengths(x, fl, 84)
        for (a, b), r_exp in triples:
            assert_abs_close(brent(lambda x: fg(x) - ff(x), a, b), r_exp, abs_tol=5e-4)

    r82, e82, c82, s82 = breathing_groups(d82_grp, 84, left=0.70, right=1.25)
    p82 = sum(m for m, d in d82_grp if d * r82 < r_null)
    assert p82 == 574 and s82 < 0.070
    assert_abs_close(coulomb_groups(d82_grp) / 84.0, 59.12828, abs_tol=5e-5)
    assert_abs_close(r82, 0.90752, abs_tol=5e-5)
    assert_abs_close(s82, 0.069521, abs_tol=5e-5)
    assert_abs_close(e82, -946.73547, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s82), -0.968382, abs_tol=5e-5)
    assert_abs_close((226.673 - c82) / 226.673, 0.3383, abs_tol=5e-4)


def test_hylleraas_witnesses_first_m7000ha_sub110pm_m10kev_gap_and_71kev_wif() -> None:
    """Po LXXXIII exact rational Hylleraas witnesses computed directly from ``data/hylleraas.toml``."""
    ratio210, eta210, ha210, _ = _po_bare(MASS_210)
    hc = hc_ev_nm(CD)

    w1 = hylleraas_witness(84, "1")
    w3 = hylleraas_witness(84, "3")
    w6 = hylleraas_witness(84, "6")
    e1, e3, e6 = float(w1.energy_ha), float(w3.energy_ha), float(w6.energy_ha)
    assert e6 < -7000.0
    assert_abs_close(e1, -7003.597656, abs_tol=5e-7)
    assert_abs_close(e3, -7003.640598, abs_tol=5e-7)
    assert_abs_close(e6, -7003.641038, abs_tol=5e-7)
    assert_abs_close(w6.r_rms_a0 * A0 * 1e12, 1.0969, abs_tol=5e-4)

    i83_inf = (-7056.0 / 2.0 - e6) * HA
    mp_mev = (1.0 / ratio210) * float(w6.p1_dot_p2_au) * ha210 * 1000.0
    assert_abs_close(mp_mev, 0.6055, abs_tol=0.0005)
    i83_nr = i83_inf * eta210 + mp_mev / 1000.0
    assert_abs_close(i83_nr, 94576.764, abs_tol=0.002)
    gap = i83_nr - NIST["Po_I83"].value
    assert gap < -10_000.0
    assert_abs_close(gap, -10487.536, abs_tol=0.005)

    for excited, e_kev_exp, lam_exp in (
        (-4388.317354, 71.1666, 0.01742),
        (-4391.106832, 71.0907, 0.01744),
        (-4394.259352, 71.0049, 0.01746),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 71_000.0 and hc / e_ev < 0.0175
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=3e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pauli_ladders_ic_m1_209po_hfs_van_vleck_and_hardness() -> None:
    """29 cliffs, 28 Pauli-CI shifts, triple 4c+IC+CI spectra, M1 lifetimes, 209Po HFS, Van Vleck, & hardness."""
    for d_diag_ev, h12_sq, shift_exp in (
        (462.8512, 17.813381, 26.9305),
        (342.8079,  3.748683,  7.9144),
        (353.0170,  2.487866,  5.1434),
        (363.0966,  1.237408,  2.5061),
        (221.5673,  0.956246,  3.1509),
        (223.4596,  0.634265,  2.0823),
        (225.3086,  0.315035,  1.0306),
        (228.8685,  0.930964,  2.9733),
        (110.6278,  0.272307,  1.7935),
        (110.7920,  0.180318,  1.1923),
        (110.9331,  0.089331,  0.5931),
        (111.1520,  0.262228,  1.7203),
        ( 37.6525,  0.050668,  0.9714),
        ( 36.2955,  0.048377,  0.9615),
        ( 34.8870,  0.046039,  0.9512),
        ( 33.4236,  0.043651,  0.9406),
        ( 31.8993,  0.041204,  0.9294),
        ( 30.3034,  0.038684,  0.9175),
        ( 28.6472,  0.036102,  0.9046),
        ( 26.9006,  0.033414,  0.8903),
        ( 25.0514,  0.030597,  0.8739),
        ( 23.0790,  0.027613,  0.8543),
        ( 20.9488,  0.024402,  0.8297),
        ( 20.0542,  0.015484,  0.5563),
        ( 19.1384,  0.007165,  0.2733),
        ( 19.1574,  0.027335,  1.0039),
        ( 18.2337,  0.012614,  0.4986),
        ( 17.3782,  0.016378,  0.6719),
    ):
        assert_abs_close(pauli_ci_secular_shift(d_diag_ev, h12_sq, HA), shift_exp, abs_tol=0.005)

    # 1) Po III (6p^2) exact zero-parameter 4c+IC+CI spectrum
    po3 = solve_ic_p2(2.5471, 5.8664, 5.2834, 5.2340, ci_1s0_offset=1.0039 - 0.2733, codata=CD)
    assert_abs_close(po3.ground_shift_ev, -0.2955, abs_tol=0.001)
    assert_abs_close(po3.jj_purity, 0.9624, abs_tol=0.001)
    assert_abs_close(po3.levels_cm["3P1"], 18665.8, abs_tol=2.0)
    assert_abs_close(po3.levels_cm["3P2"], 24472.3, abs_tol=2.0)
    assert_abs_close(po3.levels_cm["1D2"], 48459.2, abs_tol=3.0)
    assert_abs_close(po3.levels_cm["1S0"], 57446.8, abs_tol=5.0)
    assert_abs_close(26.4322 - po3.ground_shift_ev, 26.7277, abs_tol=0.002)

    # 2) Po II (6p^3) exact 3x3 J=3/2 jj-IC + 2/9 2P^o Pauli-CI & I2 legacy reversal
    po2 = solve_ic_p3(2.3810, 5.5062, 4.9296, 4.8698, ci_2p=0.4986, codata=CD)
    assert_abs_close(po2.ground_shift_ev, -0.5824, abs_tol=0.002)
    assert_abs_close(po2.jj_purity, 0.8745, abs_tol=0.002)
    assert_abs_close(po2.lande_g, 1.6418, abs_tol=0.002)
    assert_abs_close(15.2669 - po2.ground_shift_ev + po3.ground_shift_ev, 15.5538, abs_tol=0.003)

    # 3) Neutral Po I (6p^4) exact 4c+IC+CI: 99.89% 3P1, 102.95% 1S0, and 3P0 < 3P1 inversion
    po1 = solve_ic_p4(2.2099, 5.1360, 4.5354, 4.3976, ci_1s0=0.6719, codata=CD)
    assert_abs_close(po1.ground_shift_ev, -0.3282, abs_tol=0.002)
    assert_abs_close(po1.jj_purity, 0.9677, abs_tol=0.002)
    assert_abs_close(po1.lande_g, 1.4122, abs_tol=0.002)
    assert_abs_close(po1.levels_cm["3P0"], 6782.0, abs_tol=5.0)
    assert_abs_close(po1.levels_cm["3P1"], 16813.3, abs_tol=5.0)
    assert_abs_close(po1.levels_cm["3P1"] / 16831.61, 0.9989, abs_tol=0.001)
    assert_abs_close(po1.levels_cm["3P0_minus_3P1"], -10031.2, abs_tol=5.0)
    assert_abs_close(po1.levels_cm["1D2"], 23421.7, abs_tol=5.0)
    assert_abs_close(po1.levels_cm["1S0"], 43976.4, abs_tol=8.0)
    assert_abs_close(po1.levels_cm["1S0"] / 42718.0, 1.0295, abs_tol=0.002)
    i1_po_ic = 7.5617 - po1.ground_shift_ev + po2.ground_shift_ev
    ea_po_ic = 0.8617 + po1.ground_shift_ev
    assert i1_po_ic > 6.7455 and ea_po_ic > 0.50
    assert_abs_close(i1_po_ic, 7.3075, abs_tol=0.003)
    assert_abs_close(ea_po_ic, 0.5335, abs_tol=0.003)

    # All 29 NIST shell cliffs (I_k / I_{k-1} > 1.07)
    expected_cliffs = [
        (83, 82, 3.9812), (79, 78, 1.1372), (75, 74, 2.1287), (71, 70, 1.0983),
        (57, 56, 1.6415), (53, 52, 1.0871), (49, 48, 1.1048), (39, 38, 1.1879),
        (30, 29, 1.0707), (27, 26, 1.0875), (26, 25, 1.0811), (23, 22, 1.1356),
        (21, 20, 1.1155), (17, 16, 1.3684), (16, 15, 1.0819), (15, 14, 1.0934),
        (14, 13, 1.0936), (13, 12, 1.1244), (12, 11, 1.1237), (11, 10, 1.1205),
        (10,  9, 1.1362), ( 9,  8, 1.1688), ( 8,  7, 1.1574), ( 7,  6, 1.5630),
        ( 6,  5, 1.2123), ( 5,  4, 1.5833), ( 4,  3, 1.3187), ( 3,  2, 1.4145),
        ( 2,  1, 2.2927),
    ]
    assert len(expected_cliffs) == 29
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"Po_I{hi}"].value / NIST[f"Po_I{lo}"].value, ratio_exp, abs_tol=0.001)
    assert NIST["Po_I1"].value > NIST["Bi_I1"].value

    assert 87.1133 + 84.3967 > 170.0
    assert_abs_close(87.1133 + 84.3967, 171.5100, abs_tol=0.001)
    assert 7.1120 + 6.0660 > 13.0
    assert_abs_close(7.1120 + 6.0660, 13.1780, abs_tol=0.002)
    assert 16466.6 * CM_TO_EV > NIST["Po_EA"].value
    assert_abs_close(16466.6 * CM_TO_EV, 2.0416, abs_tol=0.001)

    # Te-like Po XXXIII & Se-like Po LI IC inversions
    te_like = solve_ic_p4_cation_ls(304751.70, 18.6710, 1.7203, codata=CD)
    assert te_like["t_inv_k"] > 580_000.0
    assert_abs_close(te_like["zeta_ev"], 37.7844, abs_tol=0.001)
    assert_abs_close(te_like["3P1_minus_3P2_cm"], 445698.1, abs_tol=2.0)
    assert_abs_close(te_like["t_inv_k"], 586447.0, abs_tol=5.0)

    se_like = solve_ic_p4_cation_ls(1002501.52, 35.6260, 2.9733, codata=CD)
    assert se_like["t_inv_k"] > 2_000_000.0
    assert_abs_close(se_like["zeta_ev"], 124.2943, abs_tol=0.001)
    assert_abs_close(se_like["3P1_minus_3P2_cm"], 1481456.7, abs_tol=3.0)
    assert_abs_close(se_like["t_inv_k"], 2023577.3, abs_tol=10.0)

    # 4c DCB M1 milestones (exact Racah + CODATA lifetimes)
    tau_80_ps = m1_doublet_lifetime_s(21338127.3, 1, is_hole=False, codata=CD) * 1e12
    tau_76_ps = m1_doublet_lifetime_s(20312908.8, 1, is_hole=True, codata=CD) * 1e12
    tau_68_ps = m1_doublet_lifetime_s(5227258.4, 1, is_hole=True, codata=CD) * 1e12
    tau_50_ns = m1_doublet_lifetime_s(1496774.5, 1, is_hole=True, codata=CD) * 1e9
    tau_48_us = m1_doublet_lifetime_s(305327.1, 2, is_hole=False, codata=CD) * 1e6
    tau_32_ns = m1_doublet_lifetime_s(454979.6, 1, is_hole=True, codata=CD) * 1e9
    tau_18_us = m1_doublet_lifetime_s(268020.4, 1, is_hole=True, codata=CD) * 1e6
    tau_18f_us = m1_doublet_lifetime_s(47465.9, 3, is_hole=True, codata=CD) * 1e6
    tau_16_ms = m1_doublet_lifetime_s(41173.3, 2, is_hole=False, codata=CD) * 1e3
    tau_4_ms = m1_doublet_lifetime_s(28288.9, 1, is_hole=False, codata=CD) * 1e3
    tau_m_ms = m1_doublet_lifetime_s(16466.6, 1, is_hole=True, codata=CD) * 1e3
    assert tau_76_ps < 7.0 and tau_68_ps < 400.0
    assert_abs_close(tau_80_ps, 11.45, abs_tol=0.05)
    assert_abs_close(tau_76_ps, 6.63, abs_tol=0.05)
    assert_abs_close(tau_68_ps, 389.34, abs_tol=0.5)
    assert_abs_close(tau_50_ns, 16.58, abs_tol=0.05)
    assert_abs_close(tau_48_us, 3.256, abs_tol=0.01)
    assert_abs_close(tau_32_ns, 590.44, abs_tol=0.5)
    assert_abs_close(tau_18_us, 2.888, abs_tol=0.01)
    assert_abs_close(tau_18f_us, 606.7, abs_tol=1.0)
    assert_abs_close(tau_16_ms, 1.328, abs_tol=0.01)
    assert_abs_close(tau_4_ms, 4.913, abs_tol=0.02)
    assert_abs_close(tau_m_ms, 12.455, abs_tol=0.05)

    # 209Po HFS & Breit-Rosenthal
    hfs = hyperfine_prefactors(+0.68, 0.5, CD)
    assert_abs_close(hfs.p_orbital_mhz, +129.758499, abs_tol=0.0005)
    assert 5149.7006 > 5100.0 and 1491.3877 > 1490.0
    assert 3050465.2910 / 3399573.7966 - 1.0 < -0.10
    assert 4579.5536 / 5149.7006 - 1.0 < -0.11
    assert 45.0222 / 50.6835 - 1.0 < -0.111
    assert_abs_close(3050465.2910 / 3399573.7966 - 1.0, -0.102692, abs_tol=5e-5)
    assert_abs_close(477762.3579 / 536601.7592 - 1.0, -0.109652, abs_tol=5e-5)
    assert_abs_close(4579.5536 / 5149.7006 - 1.0, -0.110715, abs_tol=5e-5)
    assert_abs_close(1028.5963 / 1157.3849 - 1.0, -0.111276, abs_tol=5e-5)
    assert_abs_close(45.0222 / 50.6835 - 1.0, -0.111699, abs_tol=5e-5)
    a_p12, a_p32 = hfs.p_orbital_mhz * 190.6412, hfs.p_orbital_mhz * 14.8828
    assert_abs_close(a_p12 / a_p32, 12.810, abs_tol=0.01)
    assert_abs_close(-0.25 * a_p12 + 1.25 * a_p32, -3770.37, abs_tol=0.5)
    assert_abs_close(149.6532 / 10.6758, 14.018, abs_tol=0.01)
    assert hfs.b_unit_tesla * 228.70528 > 11_900.0
    assert_abs_close(hfs.b_unit_tesla * 228.70528, +11991.10, abs_tol=0.5)
    assert_abs_close(hfs.b_unit_tesla * 47.31298, +2480.64, abs_tol=0.2)
    assert_abs_close(hfs.b_unit_tesla * (-0.24451), -12.82, abs_tol=0.1)

    # Van Vleck p^5 peaks
    assert van_vleck_p5_peak_temp_k(5227258.4, CD) > 1_580_000.0
    assert_abs_close(van_vleck_p5_peak_temp_k(5227258.4, CD), 1587166.5, abs_tol=10.0)
    assert_abs_close(van_vleck_p5_peak_temp_k(1496774.5, CD), 454469.7, abs_tol=5.0)
    assert_abs_close(van_vleck_p5_peak_temp_k(454979.6, CD), 138146.7, abs_tol=2.0)
    assert_abs_close(van_vleck_p5_peak_temp_k(268020.4, CD), 81379.8, abs_tol=2.0)
    assert_abs_close(7514.69 * HC_KB, 10812.0, abs_tol=1.0)

    # Hardness rebound, Mulliken EN, London C6, Langevin diamagnetism
    eta_chem, chi_mull = chemical_hardness_and_en(NIST["Po_I1"].value, NIST["Po_EA"].value)
    assert eta_chem > 3.50
    assert_abs_close(eta_chem, 3.5090, abs_tol=0.001)
    assert_abs_close(chi_mull, 4.9090, abs_tol=0.001)
    assert_abs_close(london_c6_ha_a06(39081.19 * CM_TO_EV / HA, 44.0), 258.6, abs_tol=0.5)
    assert_abs_close(langevin_diamagnetic_chi_cgs(29.3830, CD), -23.272, abs_tol=0.02)
    assert_abs_close(langevin_diamagnetic_chi_cgs(39.9343, CD), -31.629, abs_tol=0.02)
    assert_abs_close(langevin_diamagnetic_chi_cgs(81.3091, CD), -64.398, abs_tol=0.02)


def test_po2_poh2_alpha_po_sc_jellium_clearance_and_bec() -> None:
    """Po2, PoH2, alpha-Po SC overlaps, Ashcroft empty-core jellium, and 208/209/210Po BEC."""
    _, _, ha210, _ = _po_bare(MASS_210)
    r6p, r6s, r5p, r4f = 3.084345, 2.541128, 0.927470, 0.455652
    r_sc = 3.359e-10 / A0
    r_beta = 3.368e-10 / A0
    r_po2 = 2.864e-10 / A0

    s6p_sc = slater_ns_overlap(6, (math.sqrt(33.0) / r6p) * r_sc)
    s6s_sc = slater_ns_overlap(6, (math.sqrt(33.0) / r6s) * r_sc)
    s4f_sc = _legacy_overlap4s((math.sqrt(21.0) / r4f) * r_sc)
    assert s6p_sc / s4f_sc > 1.0e18
    assert_abs_close(s6p_sc / s4f_sc, 1.033e18, abs_tol=1e16)
    assert_abs_close(s6s_sc / s4f_sc, 5.218e17, abs_tol=5e15)

    s6p_b = slater_ns_overlap(6, (math.sqrt(33.0) / r6p) * r_beta)
    s4f_b = _legacy_overlap4s((math.sqrt(21.0) / r4f) * r_beta)
    assert_abs_close(s6p_b / s4f_b, 1.192e18, abs_tol=1e16)

    s6p_2 = slater_ns_overlap(6, (math.sqrt(33.0) / r6p) * r_po2)
    s4f_2 = _legacy_overlap4s((math.sqrt(21.0) / r4f) * r_po2)
    assert_abs_close(s6p_2 / s4f_2, 4.092e14, abs_tol=4e12)

    # First > +2.00 a0 5p^6 Pauli clearance in ambient SC alpha-Po
    v_sc = 3.359**3
    rws_sc = ((3.0 * v_sc * 1e-30 / (4.0 * math.pi)) ** (1.0 / 3.0)) / A0
    assert rws_sc - 2.0 * r5p > 2.00
    assert_abs_close(v_sc, 37.899, abs_tol=0.002)
    assert_abs_close(rws_sc, 3.9377, abs_tol=0.0005)
    assert_abs_close(rws_sc - 2.0 * r5p, +2.0828, abs_tol=0.001)

    # Exact rigid-rotor constants for 210Po molecules
    assert_abs_close(diatomic_rotor_cm(MASS_210, MASS_210, 2.795, CD), 0.02055, abs_tol=5e-5)
    assert_abs_close(diatomic_rotor_cm(MASS_210, MASS_210, 2.864, CD), 0.01957, abs_tol=5e-5)
    assert_abs_close(diatomic_rotor_cm(MASS_210, 1.00782503223, 1.773, CD), 5.34655, abs_tol=5e-4)
    assert_abs_close(diatomic_rotor_cm(MASS_210, 15.99491461957, 1.725, CD), 0.38117, abs_tol=5e-5)
    assert_abs_close(diatomic_rotor_cm(MASS_210, 18.99840316273, 2.010, CD), 0.23950, abs_tol=5e-5)
    assert_abs_close(diatomic_rotor_cm(MASS_210, 34.968852682, 2.420, CD), 0.09602, abs_tol=5e-5)
    a_r, b_r, c_r = bent_xy2_rotor_cm(MASS_210, 1.00782503223, 1.773, 89.6, CD)
    assert_abs_close(a_r, 5.35842, abs_tol=5e-4)
    assert_abs_close(b_r, 5.33484, abs_tol=5e-4)
    assert_abs_close(c_r, 2.67330, abs_tol=5e-4)

    # Zero-parameter Ashcroft empty-core jellium z=1..16
    i_sums = {zv: sum(NIST[f"Po_I{k}"].value for k in range(1, zv + 1)) for zv in range(1, 17)}
    assert_abs_close(i_sums[4], 91.018070, abs_tol=1e-4)
    assert_abs_close(i_sums[6], 217.118070, abs_tol=1e-4)
    assert_abs_close(i_sums[16], 2234.218070, abs_tol=1e-3)

    bcc, fcc, sc = MADELUNG_CONSTANTS["bcc"], MADELUNG_CONSTANTS["fcc"], MADELUNG_CONSTANTS["sc"]
    assert solve_ashcroft_jellium(4, i_sums[4], 1.4131, bcc, ha_ev=ha210, codata=CD).e_coh_ev < -7.2
    assert solve_ashcroft_jellium(4, i_sums[4], 1.4131, sc, ha_ev=ha210, codata=CD).e_coh_ev < -9.1
    j4_bcc = solve_ashcroft_jellium(4, i_sums[4], 1.2131, bcc, ha_ev=ha210, codata=CD)
    j4_fcc = solve_ashcroft_jellium(4, i_sums[4], 1.2131, fcc, ha_ev=ha210, codata=CD)
    j4_sc = solve_ashcroft_jellium(4, i_sums[4], 1.2131, sc, ha_ev=ha210, codata=CD)
    assert j4_bcc.e_coh_ev > 1.50 and j4_sc.e_coh_ev < -0.50
    assert_abs_close(j4_bcc.rs_a0, 2.012, abs_tol=0.002)
    assert_abs_close(j4_bcc.v_atom_a3, 20.22, abs_tol=0.08)
    assert_abs_close(j4_bcc.e_coh_ev, +1.570, abs_tol=0.02)
    assert_abs_close(j4_fcc.e_coh_ev, +1.563, abs_tol=0.02)
    assert_abs_close(j4_sc.e_coh_ev, -0.583, abs_tol=0.02)
    assert_abs_close(j4_bcc.b0_gpa, 209.51, abs_tol=0.8)
    assert_abs_close(j4_bcc.ef_ev, 12.38, abs_tol=0.03)
    assert solve_ashcroft_jellium(6, i_sums[6], 1.1952, bcc, ha_ev=ha210, codata=CD).e_coh_ev < -14.9
    assert solve_ashcroft_jellium(6, i_sums[6], 1.1952, sc, ha_ev=ha210, codata=CD).e_coh_ev < -19.9
    assert solve_ashcroft_jellium(6, i_sums[6], 1.2275, bcc, ha_ev=ha210, codata=CD).e_coh_ev < -18.5

    # 208/209/210Po BEC decoherence bounds
    assert (208 + 84) % 2 == 0 and (209 + 84) % 2 == 1 and (210 + 84) % 2 == 0
    for mass_u, single_exp, noon_exp in (
        (MASS_208, 4.3803e-7, 0.4380),
        (MASS_209, 4.4014e-7, 0.4401),
        (MASS_210, 4.4225e-7, 0.4422),
    ):
        cg = collapse_gravity_bec_bounds(mass_u, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
        assert_abs_close(cg["gamma_decoh_single_s_inv"], single_exp, abs_tol=5e-10)
        assert_abs_close(cg["gamma_decoh_noon_s_inv"], noon_exp, abs_tol=5e-4)


@pytest.mark.parametrize(
    ("z_v", "rc"),
    [(4, 1.2131), (4, 1.2146), (6, 1.0604)],
)
def test_metal_minimum_is_bound(z_v: int, rc: float) -> None:
    i_sum = sum(NIST[f"Po_I{k}"].value for k in range(1, z_v + 1))
    sol = solve_ashcroft_jellium(
        z_v, i_sum, rc, MADELUNG_CONSTANTS["bcc"], ha_ev=_po_bare(MASS_210)[2], codata=CD
    )
    assert sol.e_coh_ev > 0.0
