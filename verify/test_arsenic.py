"""Closed-form and numerical checks for papers/atoms/dst-033arsenic.tex.

Recomputes the scale bounds (odd Z=33=3*11, Z^2=1089, Z^3=35937, 100%
monoisotopic bare 75As M/m_e = 136540.83, FIRST >15 keV Dirac 1s_1/2 binding
[15037.760 eV], FIRST >11 keV Lyman-alpha doublet [11.320/11.264 keV],
FIRST >200 eV r_cl shift [208.294 eV] and >1e-19 eV ell_Q shift [1.021e-19 eV],
FIRST >1 keV nonperturbative Temple--Weinstein comparison floor at ell_C
[1041.95 eV] and 16.783 eV at r_cl, FIRST sub-17 relativistic kinetic ceiling
4/(33 alpha) = 16.6104, and -1.252981 MeV Herbst--Salpeter floor),
33-charge spherical polyhedra (symmetry collapse after Ih magic N=32, six
canonical families C_4v, D_3h, C_8v, D_11h, C_16v [+31.26% non-bipyramid
penetration], and D_31h 62-pair double-shell negative-time breach crossing
+62.60% first-neighbor penetration, FIRST >25% second-neighbor penetration
[+25.58%] and FIRST |kappa_2| > 1e-3 [-1.2005e-3], and -22.41% global
breathing-curvature drop), Hylleraas As XXXII rational witnesses
(-1068.530566 Ha, +4.524 eV 2^3P < 2^1S crossing, 10.785/10.756/10.723 keV
X-ray w/i/f triplet), complete cationic and neutral 3:2:1:0 Pauli ladders
(closing inside NEUTRAL arsenic), quintuple shell cliffs (I16/I15 = 1.2774),
FIRST >300,000 cm^-1 F-like [As XXV], 18-element Cl-like [As XVII]
(55621.85 cm^-1, tau_M1 = 0.32 ms), As XV quantum defects, 75As (I=3/2^-,
mu_I=+1.43949 mu_N, Q=+0.311 b) seven-regime hyperfine structure (including
four-shell 1s-2s-3s-4s UHF negative 4s^2 core polarization driving the Group-15
sign reversal A_UHF = -146.42 MHz vs obs -66.204 MHz and FIRST >1000 T pure
Fermi-contact field [+1060.89 T] in As4+), six-stage cationic + zero-closure
neutral Pauli--Stark, 16-element N=18, N=28 (As5+), and N=30 (As3+) Langevin
diamagnetism, three Van Vleck regimes (>16,000 K in As16+, normal As+, inverted
As-), dispersion and hardness surge (+34.8% to 4.492 eV), As2 / As4 / AsH /
AsH3 (92.083 deg lone-pair narrowing) / AsH4+ rotors, and zero-parameter z=15
Ar-core breakdown vs z=5 closed-3d^10 global metallic unbinding + exact
positive sum-of-squares proof deriving ambient rhombohedral gray arsenic
(R-3m) and foreshadowing the 25 GPa simple-cubic metallic phase (sc-As).
NIST ionization energies are read from data/.
"""

from __future__ import annotations

import math

from calc.constants import load_codata, load_nist
from calc.core import channel_beta, channel_null_radius, channel_omega, kappa
from verify.signed_channel import (
    bare_nucleus,
    bipyramid_chords,
    breathing_groups,
    breathing_lengths,
    brent,
    bulk_modulus_gpa,
    comparison_lower,
    coulomb_groups,
    coulomb_lengths,
    dirac_binding,
    empty_core,
    empty_core_prime,
    empty_core_second,
    energy_groups,
    energy_lengths,
    hc_ev_nm,
    hydrogenic_shifts,
    pair_lengths,
    rotor_cm,
    secular_lower,
)
from verify.tolerances import assert_abs_close

CD = load_codata()
HA = CD.hartree_ev
A0 = CD.a0
NIST = load_nist()
MADELUNG_FCC = 1.79174723
MADELUNG_SC = 1.76011888


def _as75() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for the bare monoisotopic ``⁷⁵As`` nucleus."""
    binding = sum(NIST[f"As_I{stage}"].value for stage in range(1, 34))
    return bare_nucleus(CD, 74.921594562, 33, binding)


def _ring(height: float, n: int, phase: float = 0.0) -> list[tuple[float, float, float]]:
    rho = math.sqrt(max(0.0, 1.0 - height * height))
    return [
        (
            rho * math.cos(phase + 2 * math.pi * k / n),
            rho * math.sin(phase + 2 * math.pi * k / n),
            height,
        )
        for k in range(n)
    ]


def _c4v_33() -> list[float]:
    """Monocapped 4-8-8-8-4 stack C_4v (1 + 4 + 8 + 8 + 8 + 4 = 33)."""
    pts = (
        [(0.0, 0.0, 1.0)]
        + _ring(0.84376874, 4, 0.0)
        + _ring(0.46216254, 8, math.pi / 8.0)
        + _ring(-0.03102708, 8, 0.0)
        + _ring(-0.52675304, 8, math.pi / 8.0)
        + _ring(-0.90610215, 4, 0.0)
    )
    assert len(pts) == 33
    return pair_lengths(pts)


def _d3h_33() -> list[float]:
    """Tri-capped triple enneagon D_3h (3 + 9 + 9 + 9 + 3 = 33)."""
    pts = (
        _ring(0.0, 9, 0.0)
        + _ring(0.55811234, 9, math.pi / 9.0)
        + _ring(-0.55811234, 9, math.pi / 9.0)
        + _ring(0.93591094, 3, 0.0)
        + _ring(-0.93591094, 3, 0.0)
    )
    assert len(pts) == 33
    return pair_lengths(pts)


def _c8v_33() -> list[float]:
    """Monocapped four-octagon stack C_8v (1 + 8 + 8 + 8 + 8 = 33)."""
    pts = (
        [(0.0, 0.0, 1.0)]
        + _ring(0.71350436, 8, 0.0)
        + _ring(0.21473303, 8, math.pi / 8.0)
        + _ring(-0.27537675, 8, 0.0)
        + _ring(-0.77098088, 8, math.pi / 8.0)
    )
    assert len(pts) == 33
    return pair_lengths(pts)


def _d11h_33() -> list[float]:
    """Triple hendecagon stack D_11h (11 + 11 + 11 = 33)."""
    pts = (
        _ring(0.66245599, 11, 0.0)
        + _ring(0.0, 11, math.pi / 11.0)
        + _ring(-0.66245599, 11, 0.0)
    )
    assert len(pts) == 33
    return pair_lengths(pts)


def _c16v_33() -> list[float]:
    """Monocapped hexadecagonal antiprism C_16v (1 + 16 + 16 = 33)."""
    pts = (
        [(0.0, 0.0, 1.0)]
        + _ring(0.42916635, 16, 0.0)
        + _ring(-0.47989906, 16, math.pi / 16.0)
    )
    assert len(pts) == 33
    return pair_lengths(pts)


def test_as75_mass_scale_bounds_15kev_dirac_11kev_lyman_1kev_temple_and_hs() -> None:
    """Bare 75As, Z^3=35937, >15 keV Dirac, >11 keV Lyman-alpha, >1 keV Temple floor, sub-17 ceiling, -1.253 MeV HS."""
    ratio, eta, ha, ry = _as75()
    assert 33**2 == 1089 and 33**3 == 35937
    assert_abs_close(ratio, 136540.83, abs_tol=0.05)
    assert_abs_close(eta, 0.9999926762, abs_tol=5e-11)
    assert_abs_close(ha, 27.211187, abs_tol=5e-7)
    assert_abs_close(ry, 13.605593, abs_tol=5e-7)
    bohr_pm = (A0 * 1e12 / eta) / 33
    assert_abs_close(bohr_pm, 1.60358, abs_tol=5e-6)
    b1s_nr = 1089 * ry
    assert_abs_close(-b1s_nr, -14816.49130, abs_tol=5e-5)

    # First sub-17 relativistic kinetic ceiling: 4/(33 alpha) = 16.6104
    rel_ceil = 4 / (33 * CD.alpha)
    assert rel_ceil < 17.0
    assert_abs_close(rel_ceil, 16.6104, abs_tol=5e-5)

    # First >200 eV r_cl shift, >1e-19 eV ell_Q shift, and 192.65% ell_C breakdown
    d1, split = hydrogenic_shifts(ry, eta, 33, CD.alpha)
    assert d1 / b1s_nr > 1.92
    assert_abs_close(d1 / b1s_nr, 1.9265, abs_tol=5e-5)
    assert_abs_close(d1, 28543.8, abs_tol=0.2)
    assert_abs_close(split, 2378.65, abs_tol=0.05)

    d1, split = hydrogenic_shifts(ry, eta, 33, CD.alpha**2)
    assert d1 > 200.0
    assert_abs_close(d1, 208.294, abs_tol=0.002)
    assert_abs_close(split, 17.3578, abs_tol=2e-4)

    d1, split = hydrogenic_shifts(ry, eta, 33, CD.lambda_q)
    assert d1 > 1.0e-19
    assert_abs_close(d1, 1.021e-19, abs_tol=0.002e-19)
    assert_abs_close(split, 8.50e-21, abs_tol=0.02e-21)

    # FIRST >1 keV nonperturbative Temple--Weinstein comparison floor at ell_C!
    pw_c, lb_c = comparison_lower(b1s_nr, 33, eta, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 33, eta, CD.alpha**2)
    assert pw_c < 0.75 and lb_c > 1000.0
    assert_abs_close(pw_c, 0.155720, abs_tol=5e-6)
    assert_abs_close(lb_c, 1041.95, abs_tol=0.02)
    assert_abs_close(pw_r, 1.136341e-3, abs_tol=5e-7)
    assert_abs_close(lb_r, 16.7831, abs_tol=2e-4)

    # FIRST >15 keV Dirac 1s_1/2 binding and FIRST >11 keV Lyman-alpha doublet!
    b1 = dirac_binding(CD, 33, eta, 1, 0.5)
    b2s = dirac_binding(CD, 33, eta, 2, 0.5)
    b2p = dirac_binding(CD, 33, eta, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 15000.0
    assert (b1 - b2p) > 11000.0 and (b1 - b2s) > 11000.0
    assert_abs_close(b1, 15037.759731, abs_tol=5e-6)
    assert_abs_close(b1 - NIST["As_I33"].value, 8.8346, abs_tol=5e-4)
    assert lb_r > (b1 - NIST["As_I33"].value)
    assert_abs_close(b2s, 3773.37190, abs_tol=5e-5)
    assert_abs_close(b2p, 3717.64633, abs_tol=5e-5)
    assert_abs_close(b2s - b2p, 55.72557, abs_tol=5e-5)
    assert_abs_close(hc / (b1 - b2p), 0.10953, abs_tol=5e-6)
    assert_abs_close(hc / (b1 - b2s), 0.11007, abs_tol=5e-6)

    # Herbst--Salpeter multi-electron floor: -1.252981 MeV
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1 - math.sqrt(1 - (math.pi * 33 * CD.alpha / 2) ** 2))
    assert_abs_close(hs_1, -37969.12, abs_tol=0.02)
    assert_abs_close(33 * hs_1 / 1000, -1252.981, abs_tol=0.002)


def test_thirty_three_charge_polyhedra_c16v_31pct_and_d31h_25pct_2nd_neighbor() -> None:
    """33-charge polyhedra: C_16v >31% non-bipyramid breach, D_31h 62-pair >25% 2nd-neighbor and |kappa_2|>1e-3."""
    c4v_len = _c4v_33()
    d3h_len = _d3h_33()
    c8v_len = _c8v_33()
    d11h_len = _d11h_33()
    c16v_len = _c16v_33()
    d31_grp = bipyramid_chords(31)

    assert sum(mult for mult, _ in d31_grp) == 528

    len_specs = {
        "C4v": (c4v_len, 13.35303, 1.09853, 0.61406, -144.74722, 35.611),
        "D3h": (d3h_len, 13.35625, 1.09858, 0.62354, -144.74765, 35.612),
        "C8v": (c8v_len, 13.39750, 1.09905, 0.53571, -144.74883, 35.550),
        "D11h": (d11h_len, 13.64528, 1.10010, 0.46434, -144.76047, 35.237),
        "C16v": (c16v_len, 14.31225, 1.09589, 0.37514, -144.79290, 34.113),
    }
    curvs: dict[str, float] = {}
    r_null = channel_null_radius(1.0, 0)
    for name, (lengths, c_exp, x_exp, d_exp, v_exp, c2_exp) in len_specs.items():
        assert len(lengths) == 528
        root, energy, curv, short = breathing_lengths(lengths, 33, left=0.80, right=1.30)
        assert_abs_close(coulomb_lengths(lengths) / 33, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.003)
        curvs[name] = curv
        if name == "C16v":
            pen_16 = (r_null - short) / r_null
            om_16 = channel_omega(1.0, short)
            kap_16 = float(kappa(channel_beta(1.0, short)))
            assert pen_16 > 0.31 and kap_16 < -2.2e-3
            assert_abs_close(pen_16, 0.3126, abs_tol=3e-4)
            assert_abs_close(om_16, -0.218089, abs_tol=5e-6)
            assert_abs_close(kap_16, -2.2899e-3, abs_tol=5e-7)

    # Hentriacontagonal bipyramid D_31h: 62 pairs, +62.60% 1st, FIRST >25% 2nd-neighbor, FIRST |kappa_2| > 1e-3, -22.41% drop!
    root_31, e_31, curv_31, short_31 = breathing_groups(d31_grp, 33, left=0.80, right=1.30)
    assert_abs_close(coulomb_groups(d31_grp) / 33, 17.84107, abs_tol=5e-5)
    assert_abs_close(root_31, 1.00887, abs_tol=5e-5)
    assert_abs_close(short_31, 0.20413, abs_tol=5e-5)
    assert_abs_close(e_31, -145.66236, abs_tol=5e-5)
    assert_abs_close(curv_31, 27.648, abs_tol=0.003)
    assert (curvs["C4v"] - curv_31) / curvs["C4v"] > 0.22
    assert_abs_close((r_null - short_31) / r_null, 0.6260, abs_tol=5e-4)
    beta_1 = channel_beta(1.0, short_31)
    om_1 = channel_omega(1.0, short_31)
    assert_abs_close(beta_1, 2.171047, abs_tol=5e-6)
    assert_abs_close(om_1, -0.564849, abs_tol=5e-6)
    assert_abs_close(float(kappa(beta_1)), -1.9562e-2, abs_tol=5e-6)

    d2_31 = 2.0 * math.sin(2.0 * math.pi / 31.0) * root_31
    assert (r_null - d2_31) / r_null > 0.25
    assert_abs_close(d2_31, 0.406167, abs_tol=5e-6)
    assert_abs_close((r_null - d2_31) / r_null, 0.2558, abs_tol=2e-4)
    beta_2 = channel_beta(1.0, d2_31)
    kap_2 = float(kappa(beta_2))
    assert kap_2 < -1.0e-3
    assert_abs_close(channel_omega(1.0, d2_31), -0.171353, abs_tol=5e-6)
    assert_abs_close(kap_2, -1.2005e-3, abs_tol=5e-7)

    # Signed-well crossings across symmetric 33-charge families
    f_c4 = lambda x: energy_lengths(x, c4v_len, 33)
    f_d3 = lambda x: energy_lengths(x, d3h_len, 33)
    f_c8 = lambda x: energy_lengths(x, c8v_len, 33)
    f_d11 = lambda x: energy_lengths(x, d11h_len, 33)
    f_c16 = lambda x: energy_lengths(x, c16v_len, 33)
    f_d31 = lambda x: energy_groups(x, d31_grp, 33)

    crossings = [
        (f_c4, f_d3, 2.0, 2.4, 2.20294),
        (f_c4, f_c8, 2.3, 2.8, 2.55942),
        (f_c4, f_d11, 2.1, 2.5, 2.26526),
        (f_c4, f_c16, 1.8, 2.1, 1.94200),
        (f_c4, f_d31, 1.3, 1.7, 1.50291),
        (f_d3, f_c8, 2.4, 2.8, 2.59736),
        (f_c8, f_d11, 2.0, 2.4, 2.20664),
        (f_d11, f_c16, 1.5, 1.9, 1.70491),
        (f_c16, f_d31, 1.3, 1.6, 1.47283),
    ]
    for f1, f2, lo, hi, x_exp in crossings:
        assert_abs_close(brent(lambda x: f1(x) - f2(x), lo, hi), x_exp, abs_tol=2e-4)


def test_hylleraas_witnesses_and_hard_xray_triplet() -> None:
    """As XXXII rational Hylleraas witnesses (-1068.530566 Ha), +4.524 eV 2^3P < 2^1S, >10.7 keV w/i/f triplet."""
    ratio, eta, _, _ = _as75()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4 * kinetic * overlap)

    e1 = scaled(1, 1, -523 / 8)
    e3 = scaled(103847 / 100000, 128543 / 125000, -1080958889 / 16000000)
    e6 = scaled(298663 / 250000, 1128907 / 1000000, -607383861 / 8000000)
    assert_abs_close(e1, -1068.472656, abs_tol=5e-7)
    assert_abs_close(e3, -1068.528289, abs_tol=5e-7)
    assert_abs_close(e6, -1068.530566, abs_tol=5e-7)
    i32 = (-1089.0 / 2.0 - e6) * HA
    assert_abs_close(i32, 14259.598, abs_tol=0.002)
    mp_mev = (1 / ratio) * 4.3814 * HA * 1000
    assert_abs_close(mp_mev, 0.8732, abs_tol=0.0005)
    assert_abs_close(i32 * eta - mp_mev / 1000, 14259.493, abs_tol=0.002)
    crossing_ev = (-673.07497 - (-673.24121)) * HA
    assert_abs_close(crossing_ev, 4.524, abs_tol=0.002)
    for excited, printed in ((-672.19573, 0.1150), (-673.24121, 0.1153), (-674.46542, 0.1156)):
        assert (excited - e6) * HA > 10700.0
        assert_abs_close(hc / ((excited - e6) * HA), printed, abs_tol=1e-4)


def test_secular_cliffs_coronal_stark_hyperfine_and_dispersion() -> None:
    """Cationic & neutral 3:2:1:0 Pauli ladders, cliffs, 18-el [As XVII], Stark, 75As HFS (sign flip & >1 kT), C6."""
    _, _, ha, _ = _as75()
    # Cationic 3:2:1:0 Pauli ladder and As17+ 0:0:1 selective 1S0 CI
    assert_abs_close((-67.59931 - secular_lower(-67.59931, -63.61845, 0.46723)) * ha, 3.1048, abs_tol=5e-4)
    assert_abs_close((-97.28484 - secular_lower(-97.28484, -93.21645, 0.31149)) * ha, 2.0456, abs_tol=5e-4)
    assert_abs_close((-125.30853 - secular_lower(-125.30853, -121.15261, 0.15574)) * ha, 1.0107, abs_tol=5e-4)
    assert_abs_close((-175.24419 - secular_lower(-175.24419, -170.91321, 0.46723)) * ha, 2.8659, abs_tol=5e-4)

    # Complete neutral 3:2:1:0 Pauli ladder closing INSIDE neutral As (As3+ -> As2+ -> As+ -> As 4S^o)
    assert_abs_close((-2232.220931 - secular_lower(-2232.220931, -2231.338315, 0.03245)) * ha, 0.9620, abs_tol=0.001)
    assert_abs_close((-2233.225362 - secular_lower(-2233.225362, -2232.387189, 0.01985)) * ha, 0.6272, abs_tol=0.001)
    assert_abs_close((-2233.886010 - secular_lower(-2233.886010, -2233.093711, 0.00873)) * ha, 0.2958, abs_tol=0.001)

    # Quintuple shell cliffs
    assert_abs_close(NIST["As_I32"].value / NIST["As_I31"].value, 4.2348, abs_tol=0.001)
    assert_abs_close(NIST["As_I24"].value / NIST["As_I23"].value, 2.4633, abs_tol=0.001)
    assert_abs_close(NIST["As_I16"].value / NIST["As_I15"].value, 1.2774, abs_tol=0.001)
    assert_abs_close(NIST["As_I6"].value / NIST["As_I5"].value, 1.9307, abs_tol=0.001)
    assert_abs_close(NIST["As_I4"].value / NIST["As_I3"].value, 1.7690, abs_tol=0.001)

    # FIRST >300,000 cm^-1 F-like [As XXV] and 18th-element Cl-like [As XVII] (tau_M1 = 0.32 ms)
    sp_as25 = 1.5 * (204567.59 - 6 * 336.025)
    assert sp_as25 > 300000.0
    assert_abs_close(sp_as25, 303827.16, abs_tol=0.2)
    sp_as17 = 1.5 * (37168.67 - 6 * 14.574)
    assert sp_as17 > 55000.0
    assert_abs_close(sp_as17, 55621.84, abs_tol=0.05)

    # Six-stage cationic Pauli--Stark (+, -, 0, +, -, 0) + As+ (-0.82) -> neutral As (0)
    a2_as20 = (0.0895 - 0.0584) / 3
    a2_as19 = (0.0747 - 0.1070) / 3
    a2_as17 = (0.1122 - 0.0770) / 3
    a2_as16 = (0.0971 - 0.1340) / 3
    assert a2_as20 > 0 > a2_as19
    assert a2_as17 > 0 > a2_as16
    assert_abs_close(a2_as20, +0.0104, abs_tol=5e-4)
    assert_abs_close(a2_as19, -0.0108, abs_tol=5e-4)
    assert_abs_close(a2_as17, +0.0117, abs_tol=5e-4)
    assert_abs_close(a2_as16, -0.0123, abs_tol=5e-4)
    a2_as1 = (24.70 - 27.16) / 3
    assert a2_as1 < 0
    assert_abs_close(a2_as1, -0.82, abs_tol=0.02)

    # As XV quantum defects (Z_c = 15)
    for (n_q, t_ha), qd_exp in (
        ((3, 16.88356), 0.419),
        ((4, 10.22201), 0.683),
        ((4, 9.48354), 0.556),
        ((4, 8.31505), 0.322),
        ((5, 5.98887), 0.666),
        ((5, 5.64419), 0.535),
    ):
        assert_abs_close(n_q - 15 / math.sqrt(2 * t_ha), qd_exp, abs_tol=5e-4)

    # Monoisotopic 75As (I=3/2^-, mu_I=+1.43949 mu_N, Q=+0.311 b) HFS
    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2 * CD.mp)
    pref_c75 = (2 * CD.mu_0 / (3 * CD.h_planck)) * 2 * mu_b * (+1.43949 * mu_n / 1.5) / (A0**3) / 1e6
    pref_o75 = (CD.mu_0 / (4 * math.pi * CD.h_planck)) * 2 * mu_b * (+1.43949 * mu_n / 1.5) / (A0**3) / 1e6
    pref_b75 = (CD.hartree_j / CD.h_planck) * (+0.311e-28 / (A0**2)) / 1e6

    # Neutral 75As I (4p^3 ^4S_3/2): negative 4s^2 UHF core polarization drives Group-15 sign flip A_UHF < 0!
    assert_abs_close((1.0 / 3.0) * pref_c75 * (-0.57264), -146.42, abs_tol=0.05)
    assert_abs_close((2 * CD.mu_0 / 3) * mu_b * (-0.57264) / (A0**3), -30.02, abs_tol=0.05)
    # FIRST >1000 T pure Fermi-contact field in 75As4+ (4s ^2S_1/2)!
    b_hf_4 = (2 * CD.mu_0 / 3) * mu_b * 20.23418 / (A0**3)
    assert b_hf_4 > 1000.0
    assert_abs_close(b_hf_4, +1060.89, abs_tol=0.1)
    assert_abs_close(pref_c75 * 20.23418, +15520.96, abs_tol=0.5)
    # As+ (4p^2 ^3P_1, ^3P_2): exact RHF A(^3P_1)=0 lifted to -54.98 MHz, +1:-2 quadrupole ratio
    assert_abs_close(0.25 * pref_c75 * (-0.28668), -54.98, abs_tol=0.05)
    assert_abs_close(+(1.0 / 5.0) * pref_b75 * 8.4065, +122.86, abs_tol=0.05)
    assert_abs_close(-(2.0 / 5.0) * pref_b75 * 8.4065, -245.72, abs_tol=0.1)
    # Negative quadrupole B < 0 in 3d^9 75As6+ despite Q > 0
    assert_abs_close(-(4.0 / 7.0) * pref_b75 * 18.2249, -761.01, abs_tol=0.2)

    # London dispersion, chemical hardness surge (+34.8% above Ge), Van Vleck (>16000 K), Langevin diamagnetism
    assert_abs_close(0.75 * (NIST["As_I1"].value / HA) * 30.0**2, 242.8, abs_tol=0.5)
    assert_abs_close((NIST["As_I1"].value - NIST["As_EA"].value) / 2, 4.492, abs_tol=0.001)
    hc_kb = CD.h_planck * CD.c_light * 100.0 / CD.k_b
    assert sp_as17 * hc_kb / 4.7385 > 16000.0
    assert_abs_close(sp_as17 * hc_kb / 4.7385, 16888.8, abs_tol=1.0)
    assert_abs_close(1063.49 * hc_kb, 1530.12, abs_tol=0.05)
    assert_abs_close(2541.35 * hc_kb, 3656.44, abs_tol=0.05)
    assert_abs_close(1029.94 * hc_kb, 1481.85, abs_tol=0.05)
    assert_abs_close(1343.04 * hc_kb, 1932.33, abs_tol=0.05)

    for sr2, chi_cgs in (
        (0.32413, -0.26),
        (0.90828, -0.72),
        (2.94160, -2.33),
        (9.15278, -7.25),
        (16.73550, -13.25),
    ):
        chi_si = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6 * CD.me) * sr2 * A0**2
        assert_abs_close(chi_si / (4 * math.pi) * 1e12, chi_cgs, abs_tol=0.01)


def test_dimers_arsine_empty_core_unbinding_sos_proof_and_gray_arsenic() -> None:
    """As2 / As4 / AsH / AsH3 / AsH4+ rotors, z=15 breakdown, z=5 global unbinding + exact SoS proof, gray As & sc-As."""
    _, _, ha75, _ = _as75()
    m75 = 74.921594562 * CD.u_amu
    m1h = 1.007825032 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m75 / 2) * (2.103e-10) ** 2), 0.10175, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, m75 * (2.435e-10) ** 2), 0.03795, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m75 * m1h / (m75 + m1h)) * (1.523e-10) ** 2), 7.30827, abs_tol=5e-5)
    # Oblate symmetric top 75AsH3 (Re = 1.511 A, theta = 92.083 deg)
    r_ash3 = 1.511e-10
    sin_b = (2.0 / math.sqrt(3.0)) * math.sin(math.radians(92.083) / 2.0)
    cos_b = math.sqrt(1.0 - sin_b * sin_b)
    i_c = 3.0 * m1h * r_ash3**2 * sin_b**2
    i_b = 1.5 * m1h * r_ash3**2 * sin_b**2 + (3.0 * m1h * m75 / (m75 + 3.0 * m1h)) * r_ash3**2 * cos_b**2
    assert_abs_close(rotor_cm(CD, i_b), 3.8006, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, i_c), 3.5347, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (8.0 / 3.0) * m1h * (1.48e-10) ** 2), 2.8636, abs_tol=5e-4)

    # (A) z=15 Argon-core breakdown (I1..I15 = 2959.83675 eV)
    i_sum_15 = sum(NIST[f"As_I{k}"].value for k in range(1, 16))
    assert_abs_close(i_sum_15, 2959.83675, abs_tol=0.001)
    for rc, rs_p, ecoh_p, b_p, ef_p in (
        (0.8085, 0.917, -1365.308, 10415.39, 59.64),
        (1.1402, 1.199, -1704.469, 3779.65, 34.87),
    ):
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 15, MADELUNG_FCC), 0.4, 4.0)
        energy = empty_core(rs, rc, 15, MADELUNG_FCC)
        ecoh = -i_sum_15 - 15.0 * energy * ha75
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 15, MADELUNG_FCC))
        fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * ha75
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.2)
        assert_abs_close(modulus, b_p, abs_tol=2.0)
        assert_abs_close(fermi, ef_p, abs_tol=0.05)

    # (B) z=5 Closed-3d^10 core (As5+ core vs I1..I5 = 169.64675 eV) -> global unbinding at r_c^(28) = 1.1435!
    i_sum_5 = sum(NIST[f"As_I{k}"].value for k in range(1, 6))
    assert_abs_close(i_sum_5, 169.64675, abs_tol=1e-4)
    for rc, mad, rs_p, a_p, ecoh_p, b_p, ef_p in (
        (0.7270, MADELUNG_FCC, 1.306, 3.024, +20.996, 1206.63, 29.38),
        (1.1435, MADELUNG_FCC, 1.782, 4.126, -22.913, 384.65, 15.78),
        (1.1435, MADELUNG_SC, 1.799, 4.165, -26.427, 364.52, 15.49),
        (1.3994, MADELUNG_FCC, 2.081, 4.818, -41.430, 214.92, 11.57),
        (1.4540, MADELUNG_FCC, 2.145, 4.966, -44.799, 191.68, 10.89),
    ):
        rs = brent(lambda radius, rc=rc, mad=mad: empty_core_prime(radius, rc, 5, mad), 0.6, 6.0)
        energy = empty_core(rs, rc, 5, mad)
        ecoh = -i_sum_5 - 5.0 * energy * ha75
        v_at = (4.0 * math.pi / 3.0) * 5.0 * ((rs * A0 * 1e10) ** 3)
        a_fcc = (4.0 * v_at) ** (1.0 / 3.0)
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 5, mad))
        fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * ha75
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(a_fcc, a_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.05)
        assert_abs_close(modulus, b_p, abs_tol=0.5)
        assert_abs_close(fermi, ef_p, abs_tol=0.02)

    # Exact algebraic positive sum-of-squares (SoS) proof of global z=5 metallic unbinding at r_c^(28) = 1.1435 a0!
    for rs in (0.1, 0.5, 1.0, 1.55, 1.782, 5.0, 10.0):
        p_exact = 1.190479 * rs**3 - 3.077716 * rs**2 + 1.104951 * rs + 1.961310
        p_sos = (
            1.190479 * rs * (rs - 1.55) ** 2
            + 0.612769 * (rs - 1.55) ** 2
            + 0.144409 * rs
            + 0.489132
        )
        assert_abs_close(p_exact, p_sos, abs_tol=2e-5)
        assert p_sos > 0.48

    # Ambient rhombohedral gray arsenic (R-3m, hexagonal a = 3.7598 A, c = 10.5475 A, 6 atoms/cell)
    a_hex, c_hex = 3.7598e-10, 10.5475e-10
    v_at_as = (math.sqrt(3.0) / 2.0) * (a_hex**2) * c_hex / 6.0
    rho_as = m75 / v_at_as
    rs_as = (3.0 / (4.0 * math.pi * (5.0 / v_at_as))) ** (1.0 / 3.0) / A0
    ef_as = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs_as**2 * HA
    assert_abs_close(v_at_as * 1e30, 21.521, abs_tol=0.005)
    assert_abs_close(rho_as, 5780.9, abs_tol=1.0)
    assert_abs_close(rs_as, 1.907, abs_tol=0.001)
    assert_abs_close(ef_as, 13.78, abs_tol=0.02)

    # High-pressure simple-cubic sc-As (Pm-3m, ~25 GPa, a_sc = 2.55 A, 1 atom/cell)
    v_sc = (2.55e-10) ** 3
    rs_sc = (3.0 / (4.0 * math.pi * (5.0 / v_sc))) ** (1.0 / 3.0) / A0
    ef_sc = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs_sc**2 * HA
    assert_abs_close(v_sc * 1e30, 16.581, abs_tol=0.005)
    assert_abs_close(rs_sc, 1.748, abs_tol=0.001)
    assert_abs_close(ef_sc, 16.40, abs_tol=0.02)
