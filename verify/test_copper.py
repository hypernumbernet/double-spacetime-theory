"""Closed-form and numerical checks for papers/atoms/dst-029copper.tex.

Recomputes the scale bounds (prime Z=29, Z^3 = 24389, bare 63Cu M/m_e = 114684.73,
>169% (>19 keV) first-order breakdown at ell_C, first >800 eV (ell_C) and >11 eV
(r_cl) nonperturbative Temple--Weinstein comparison floors, first sub-19
relativistic kinetic ceiling 4/(29 alpha) = 18.9015, and first <-800 keV
Herbst--Salpeter multi-electron floor -842.718 keV), 29-charge spherical polyhedra
(exact chiral dihedral D_3 global Thomson minimizer 2+3+6+6+6+6, complete five-way
inversion across all ten pairs, asymmetric two-ring >21% non-bipyramid negative-time
penetration in C_14v, and D_27h fifty-four-pair double-shell negative-time breach
with first second-neighbor |kappa| > 1e-4 and first >4.0 / >15% global curvature
drop), Hylleraas Cu XXVIII witnesses and +3.860 eV 2^3P < 2^1S crossing + >8.2 keV
X-ray w/i/f triplet, secular Pauli 3:2:1:0 ladder and Cu- {3d^10 4s^2, 3d^10 4p^2}
static CI, first sub-1.40 M -> 3d shell cliff (I12/I11 = 1.3832), fourteen-element
[Cu XIII] coronal fine structure, Cu XI quantum defects, 63Cu/65Cu pure-contact
(3d^10 4s ^2S_1/2) vs four-term magnetic-quadrupole (3d^9 4s^2 ^2D_5/2) hyperfine
structure, six-stage cationic Pauli--Stark sign law, twelve-element N=18 and first
closed-3d^10 N=28 Langevin diamagnetism, dispersion and hardness, Cu2/CuH/CuO
rotors and 4s overlap, and the dual empty-core crossover in diamagnetic FCC Cu
(z=11 argon-core -547.04 eV breakdown vs z=1 closed-3d^10 +0.389 eV restoration).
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
MADELUNG_FCC = 1.791747


def _cu63() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for the bare ``⁶³Cu`` nucleus."""
    binding = sum(NIST[f"Cu_I{stage}"].value for stage in range(1, 30))
    return bare_nucleus(CD, 62.92959772, 29, binding)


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


def _d3_thomson_29() -> list[float]:
    """Global chiral dihedral D_3 Coulomb Thomson minimizer (2+3+6+6+6+6 = 29)."""
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
    for k in range(3):
        a = 2.0 * math.pi * k / 3.0
        pts.append((math.cos(a), math.sin(a), 0.0))
    orbits = (
        (0.80498358, 1.08044383),
        (0.66775767, 0.04697707),
        (0.32083504, 1.45895701),
        (0.30155131, 0.70732082),
    )
    for z, phi in orbits:
        r = math.sqrt(1.0 - z * z)
        for k in range(3):
            a1 = phi + 2.0 * math.pi * k / 3.0
            a2 = -phi + 2.0 * math.pi * k / 3.0
            pts.append((r * math.cos(a1), r * math.sin(a1), z))
            pts.append((r * math.cos(a2), r * math.sin(a2), -z))
    assert len(pts) == 29
    return pair_lengths(pts)


def _d9h_29() -> list[float]:
    """Bicapped triple nonagon D_9h (1+9+9+9+1 = 29)."""
    h = 0.63284452
    pts = (
        [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
        + _ring(h, 9, 0.0)
        + _ring(0.0, 9, math.pi / 9.0)
        + _ring(-h, 9, 0.0)
    )
    assert len(pts) == 29
    return pair_lengths(pts)


def _d3h_29() -> list[float]:
    """Bicapped threefold stack D_3h (1+3+6+9+6+3+1 = 29)."""
    h1 = 0.85097444
    h2 = 0.54137678
    pts = (
        [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
        + _ring(h1, 3, 0.0)
        + _ring(h2, 6, math.pi / 6.0)
        + _ring(0.0, 9, 0.0)
        + _ring(-h2, 6, math.pi / 6.0)
        + _ring(-h1, 3, 0.0)
    )
    assert len(pts) == 29
    return pair_lengths(pts)


def _c14v_29() -> list[float]:
    """Monocapped tetradecagonal antiprism C_14v (1+14+14 = 29)."""
    h1 = 0.43024957
    h2 = -0.48958967
    pts = [(0.0, 0.0, 1.0)] + _ring(h1, 14, 0.0) + _ring(h2, 14, math.pi / 14.0)
    assert len(pts) == 29
    return pair_lengths(pts)


def _overlap4s(x: float) -> float:
    return (
        1
        + x
        + (10 / 21) * x**2
        + (1 / 7) * x**3
        + (16 / 525) * x**4
        + (8 / 1575) * x**5
        + (8 / 11025) * x**6
        + (1 / 11025) * x**7
        + (1 / 99225) * x**8
    ) * math.exp(-x)


def test_cu63_mass_scale_bounds_sub19_ceiling_and_800kev_hs() -> None:
    """Bare 63Cu, Z^3=24389, >19 keV ell_C breakdown, >800/>11 eV TW, <19 ceiling, <-800 keV HS."""
    ratio, eta, ha, ry = _cu63()
    assert 29**3 == 24389
    assert_abs_close(ratio, 114684.73, abs_tol=0.02)
    assert_abs_close(eta, 0.9999912805, abs_tol=5e-11)
    assert_abs_close(ha, 27.211149, abs_tol=5e-7)
    assert_abs_close(ry, 13.605574, abs_tol=5e-7)
    bohr_pm = (A0 * 1e12 / eta) / 29
    assert_abs_close(bohr_pm, 1.82476, abs_tol=5e-6)
    b1s_nr = 841 * ry
    assert_abs_close(-b1s_nr, -11442.28815, abs_tol=5e-5)

    # First sub-19 relativistic kinetic ceiling
    rel_ceil = 4 / (29 * CD.alpha)
    assert rel_ceil < 19.0
    assert_abs_close(rel_ceil, 18.9015, abs_tol=5e-5)

    # First >19 keV breakdown and >1.6 keV 2s-2p shift at ell_C
    d1, split = hydrogenic_shifts(ry, eta, 29, CD.alpha)
    assert d1 > 19000.0 and split > 1600.0
    assert_abs_close(d1 / b1s_nr, 1.6930, abs_tol=5e-5)
    assert_abs_close(d1, 19371.5, abs_tol=0.2)
    assert_abs_close(split, 1614.3, abs_tol=0.2)

    d1, split = hydrogenic_shifts(ry, eta, 29, CD.alpha**2)
    assert_abs_close(d1, 141.360, abs_tol=0.002)
    assert_abs_close(split, 11.7800, abs_tol=2e-4)

    d1, split = hydrogenic_shifts(ry, eta, 29, CD.lambda_q)
    assert_abs_close(d1, 6.93e-20, abs_tol=0.01e-20)
    assert_abs_close(split, 5.77e-21, abs_tol=0.01e-21)

    # First >800 eV (ell_C) and >11 eV (r_cl) nonperturbative Temple--Weinstein comparison floors
    pw_c, lb_c = comparison_lower(b1s_nr, 29, eta, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 29, eta, CD.alpha**2)
    assert pw_c < 0.75
    assert lb_c > 800.0 and lb_r > 11.0
    assert_abs_close(pw_c, 0.136844, abs_tol=5e-6)
    assert_abs_close(lb_c, 834.44, abs_tol=0.02)
    assert_abs_close(pw_r, 9.9860e-4, abs_tol=5e-7)
    assert_abs_close(lb_r, 11.3944, abs_tol=2e-4)

    # Dirac 1s_1/2 binding threshold and Lyman-alpha doublet
    b1 = dirac_binding(CD, 29, eta, 1, 0.5)
    b2s = dirac_binding(CD, 29, eta, 2, 0.5)
    b2p = dirac_binding(CD, 29, eta, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert_abs_close(b1, 11573.348656, abs_tol=5e-6)
    assert_abs_close(b1 - NIST["Cu_I29"].value, 5.7250, abs_tol=5e-4)
    assert lb_r > (b1 - NIST["Cu_I29"].value)
    assert_abs_close(b2s, 2901.57516, abs_tol=5e-5)
    assert_abs_close(b2p, 2868.62399, abs_tol=5e-5)
    assert_abs_close(b2s - b2p, 32.95117, abs_tol=5e-5)
    assert_abs_close(hc / (b1 - b2p), 0.14243, abs_tol=5e-6)
    assert_abs_close(hc / (b1 - b2s), 0.14297, abs_tol=5e-6)

    # First <-800 keV relativistic Herbst--Salpeter multi-electron floor
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1 - math.sqrt(1 - (math.pi * 29 * CD.alpha / 2) ** 2))
    assert 29 * hs_1 / 1000 < -800.0
    assert_abs_close(hs_1, -29059.22, abs_tol=0.02)
    assert_abs_close(29 * hs_1 / 1000, -842.718, abs_tol=0.002)


def test_twenty_nine_charge_polyhedra_and_negative_time_milestones() -> None:
    """Chiral D_3 global minimizer, five-way inversion, C_14v >21% breach, D_27h 54-pair & >4.0 drop."""
    d3_len = _d3_thomson_29()
    d9h_len = _d9h_29()
    d3h_len = _d3h_29()
    c14v_len = _c14v_29()
    d27_grp = bipyramid_chords(27)

    assert sum(mult for mult, _ in d27_grp) == 406
    assert_abs_close(coulomb_lengths(d3_len), 334.63443992, abs_tol=2e-6)

    len_specs = {
        "D3": (d3_len, 11.53912, 1.09778, 0.68559, -112.21958, 27.439),
        "D9h": (d9h_len, 11.60604, 1.09880, 0.58197, -112.22073, 27.367),
        "D3h": (d3h_len, 11.61040, 1.09931, 0.60016, -112.22076, 27.369),
        "C14v": (c14v_len, 12.23708, 1.10008, 0.42689, -112.24786, 26.833),
    }
    curvs: dict[str, float] = {}
    r_null = channel_null_radius(1.0, 0)
    for name, (lengths, c_exp, x_exp, d_exp, v_exp, c2_exp) in len_specs.items():
        assert len(lengths) == 406
        root, energy, curv, short = breathing_lengths(lengths, 29, left=0.90, right=1.30)
        assert_abs_close(coulomb_lengths(lengths) / 29, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.002)
        curvs[name] = curv
        if name == "C14v":
            # Asymmetric two-ring negative-time penetration: lower ring +21.78%, |kappa| > 7e-4
            pen_14 = (r_null - short) / r_null
            om_14 = channel_omega(1.0, short)
            kap_14 = float(kappa(channel_beta(1.0, short)))
            assert pen_14 > 0.21 and kap_14 < -7e-4 and curv < curvs["D3"]
            assert_abs_close(pen_14, 0.2178, abs_tol=3e-4)
            assert_abs_close(om_14, -0.142150, abs_tol=5e-6)
            assert_abs_close(kap_14, -7.1848e-4, abs_tol=5e-8)

    # Heptacosagonal bipyramid D_27h: 54 double-shell pairs, first |kappa_2| > 1e-4, first >4.0 (>15%) drop!
    root_27, e_27, curv_27, short_27 = breathing_groups(d27_grp, 29, left=0.90, right=1.30)
    assert_abs_close(coulomb_groups(d27_grp) / 29, 15.02188, abs_tol=5e-5)
    assert_abs_close(root_27, 1.03600, abs_tol=5e-5)
    assert_abs_close(short_27, 0.24055, abs_tol=5e-5)
    assert_abs_close(e_27, -112.70557, abs_tol=5e-5)
    assert_abs_close(curv_27, 23.249, abs_tol=0.002)
    assert curvs["D3"] - curv_27 > 4.0
    assert_abs_close(curv_27 - curvs["D3"], -4.190, abs_tol=0.005)
    assert_abs_close((r_null - short_27) / r_null, 0.5593, abs_tol=5e-4)
    beta_1 = channel_beta(1.0, short_27)
    assert_abs_close(beta_1, 2.066039, abs_tol=5e-6)
    assert_abs_close(channel_omega(1.0, short_27), -0.475245, abs_tol=5e-6)
    assert_abs_close(float(kappa(beta_1)), -1.4422e-2, abs_tol=5e-6)

    # Second-neighbor chords cross |kappa| > 1e-4 for the first time!
    d2_27 = 2.0 * math.sin(2.0 * math.pi / 27.0) * root_27
    assert_abs_close(d2_27, 0.477837, abs_tol=5e-6)
    assert_abs_close((r_null - d2_27) / r_null, 0.12447, abs_tol=2e-4)
    beta_2 = channel_beta(1.0, d2_27)
    om_2 = channel_omega(1.0, d2_27)
    kap_2 = float(kappa(beta_2))
    assert kap_2 < -1e-4
    assert_abs_close(beta_2, 1.647268, abs_tol=5e-6)
    assert_abs_close(om_2, -0.076397, abs_tol=5e-6)
    assert_abs_close(kap_2, -1.2357e-4, abs_tol=5e-8)

    # Complete five-way signed-well inversion across all ten pairs
    f_d3 = lambda x: energy_lengths(x, d3_len, 29)
    f_d9h = lambda x: energy_lengths(x, d9h_len, 29)
    f_d3h = lambda x: energy_lengths(x, d3h_len, 29)
    f_c14v = lambda x: energy_lengths(x, c14v_len, 29)
    f_d27h = lambda x: energy_groups(x, d27_grp, 29)

    crossings = [
        (f_d3, f_d9h, 2.2, 2.8, 2.48669),
        (f_d3, f_d3h, 2.3, 3.0, 2.65137),
        (f_d9h, f_d3h, 3.5, 4.5, 4.10946),
        (f_d3, f_c14v, 1.7, 2.3, 1.99167),
        (f_d9h, f_c14v, 1.7, 2.2, 1.93116),
        (f_d3h, f_c14v, 1.6, 2.2, 1.89610),
        (f_d3, f_d27h, 1.2, 1.7, 1.47711),
        (f_d9h, f_d27h, 1.2, 1.7, 1.46711),
        (f_d3h, f_d27h, 1.2, 1.7, 1.46339),
        (f_c14v, f_d27h, 1.2, 1.7, 1.42804),
    ]
    for f1, f2, lo, hi, x_exp in crossings:
        assert_abs_close(brent(lambda x: f1(x) - f2(x), lo, hi), x_exp, abs_tol=2e-4)


def test_hylleraas_witnesses_and_soft_xray() -> None:
    """Cu XXVIII rational Hylleraas witnesses, +3.860 eV 2^3P < 2^1S crossing, and >8.2 keV w/i/f."""
    ratio, eta, _, _ = _cu63()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4 * kinetic * overlap)

    e1 = scaled(1, 1, -459 / 8)
    e3 = scaled(8343653 / 8000000, 8252369 / 8000000, -476107191 / 8000000)
    e6 = scaled(18663071 / 16000000, 17771153 / 16000000, -1044930011 / 16000000)
    assert_abs_close(e1, -822.972656, abs_tol=5e-7)
    assert_abs_close(e3, -823.028013, abs_tol=5e-7)
    assert_abs_close(e6, -823.030064, abs_tol=5e-7)
    i28 = (-841.0 / 2.0 - e6) * HA
    assert_abs_close(i28, 10953.401, abs_tol=0.002)
    mp_mev = (1 / ratio) * 3.8909 * HA * 1000
    assert_abs_close(mp_mev, 0.9232, abs_tol=0.0005)
    assert_abs_close(i28 * eta - mp_mev / 1000, 10953.305, abs_tol=0.002)
    crossing_ev = (-519.00238 - (-519.14424)) * HA
    assert_abs_close(crossing_ev, 3.860, abs_tol=0.002)
    for excited, printed in ((-518.23521, 0.1495), (-519.14424, 0.1499), (-520.21717, 0.1505)):
        assert_abs_close(hc / ((excited - e6) * HA), printed, abs_tol=1e-4)


def test_secular_cliffs_coronal_stark_hyperfine_and_dispersion() -> None:
    """Pauli 3:2:1:0, Cu- CI, sub-1.40 cliff, 14-el [Cu XIII], 6-stage Stark, 63/65Cu HFS, C6."""
    _, _, ha, _ = _cu63()
    # 3:2:1:0 cationic Pauli ladder and Cu13+ 0:0:1 selective 1S0 CI
    assert_abs_close((-47.24748 - secular_lower(-47.24748, -43.94196, 0.33816)) * ha, 2.7026, abs_tol=5e-4)
    assert_abs_close((-67.41937 - secular_lower(-67.41937, -64.05088, 0.22544)) * ha, 1.7863, abs_tol=5e-4)
    assert_abs_close((-86.19190 - secular_lower(-86.19190, -82.76042, 0.11272)) * ha, 0.8855, abs_tol=5e-4)
    assert_abs_close((-118.59091 - secular_lower(-118.59091, -115.03348, 0.33816)) * ha, 2.5210, abs_tol=5e-4)

    # Cu- alkali-like 2x2 {3d^10 4s^2, 3d^10 4p^2} ^1S_0 static CI (relaxed & frozen-Cu+ core)
    gain_cm_rel = (-1638.951280 - secular_lower(-1638.951280, -1638.803626, 0.00124)) * ha
    assert_abs_close(gain_cm_rel, 0.217, abs_tol=0.002)
    gain_cm_froz = (-0.19749 - secular_lower(-0.19749, -0.03648, 0.00450)) * ha
    assert_abs_close(gain_cm_froz, 0.6603, abs_tol=0.001)

    # Triple shell cliffs (first sub-1.40 M -> 3d cliff!) + pseudo-alkali I2/I1 jump
    assert_abs_close(NIST["Cu_I28"].value / NIST["Cu_I27"].value, 4.2762, abs_tol=0.001)
    assert_abs_close(NIST["Cu_I20"].value / NIST["Cu_I19"].value, 2.5208, abs_tol=0.001)
    assert NIST["Cu_I12"].value / NIST["Cu_I11"].value < 1.40
    assert_abs_close(NIST["Cu_I12"].value / NIST["Cu_I11"].value, 1.3832, abs_tol=0.001)
    assert_abs_close(NIST["Cu_I2"].value / NIST["Cu_I1"].value, 2.6264, abs_tol=0.001)

    # Fourteen-element parameter-free [Cu XIII] 3p^5 coronal line (+0.468% vs 28560 cm^-1)
    assert_abs_close(1.5 * (19171.15 - 6 * 7.011), 28693.63, abs_tol=0.05)

    # Complete SIX-STAGE cationic Pauli--Stark tensor sign law: (+, -, 0, +, -, 0)
    a2_cu16 = (0.1711 - 0.1077) / 3
    a2_cu15 = (0.1409 - 0.2034) / 3
    a2_cu13 = (0.2225 - 0.1668) / 3
    a2_cu12 = (0.2128 - 0.2716) / 3
    assert a2_cu16 > 0 > a2_cu15
    assert a2_cu13 > 0 > a2_cu12
    assert_abs_close(a2_cu16, 0.0211, abs_tol=5e-4)
    assert_abs_close(a2_cu15, -0.0208, abs_tol=5e-4)
    assert_abs_close(a2_cu13, 0.0186, abs_tol=5e-4)
    assert_abs_close(a2_cu12, -0.0196, abs_tol=5e-4)

    # Cu XI quantum defects (Z_c = 11)
    for (n_q, t_ha), qd_exp in (
        ((3, 9.68847), 0.501),
        ((4, 6.03482), 0.834),
        ((4, 5.48739), 0.680),
        ((4, 4.61149), 0.378),
        ((5, 3.44522), 0.809),
        ((5, 3.20174), 0.653),
    ):
        assert_abs_close(n_q - 11 / math.sqrt(2 * t_ha), qd_exp, abs_tol=5e-4)

    # 63Cu / 65Cu magnetic-dipole and electric-quadrupole hyperfine structure
    # (I = 3/2^-, mu_63 = +2.227329 mu_N, Q_63 = -0.222 b; mu_65 = +2.38173 mu_N, Q_65 = -0.203 b)
    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2 * CD.mp)
    pref_63 = (2 * CD.mu_0 / (3 * CD.h_planck)) * 2 * mu_b * (2.227329 * mu_n / 1.5) / (A0**3) / 1e6
    pref_65 = (2 * CD.mu_0 / (3 * CD.h_planck)) * 2 * mu_b * (2.38173 * mu_n / 1.5) / (A0**3) / 1e6
    pref_63_orb = (CD.mu_0 / (4 * math.pi * CD.h_planck)) * 2 * mu_b * (2.227329 * mu_n / 1.5) / (A0**3) / 1e6
    b_pref_63 = (CD.hartree_j / CD.h_planck) * (-0.222e-28 / (A0**2)) / 1e6
    b_pref_65 = (CD.hartree_j / CD.h_planck) * (-0.203e-28 / (A0**2)) / 1e6

    # Neutral 63Cu / 65Cu (3d^10 4s ^2S_1/2): pure Fermi contact (L=0 -> a_L=a_sd=B=0)
    assert_abs_close(pref_63 * 2.95837, +3511.25, abs_tol=0.05)
    assert_abs_close(pref_63 * 3.34827, +3974.02, abs_tol=0.05)
    assert_abs_close(pref_65 * 3.34827, +4249.50, abs_tol=0.05)
    assert_abs_close((2 * CD.mu_0 / 3) * mu_b * 3.34827 / (A0**3), +175.55, abs_tol=0.05)

    # Metastable 63Cu* (3d^9 4s^2 ^2D_5/2): four-term magnetic + positive quadrupole B > 0
    a_d0 = pref_63_orb * 8.1453
    a_2d_tot = (4.0 / 5.0) * a_d0 - (4.0 / 35.0) * a_d0 + pref_63 * (-0.11731)
    b_2d_63 = -(4.0 / 7.0) * b_pref_63 * 8.1453
    b_2d_65 = -(4.0 / 7.0) * b_pref_65 * 8.1453
    assert b_2d_63 > 0 and b_2d_65 > 0
    assert_abs_close(a_2d_tot, +652.07, abs_tol=0.05)
    assert_abs_close(b_2d_63, +242.79, abs_tol=0.05)
    assert_abs_close(b_2d_65, +222.01, abs_tol=0.05)

    # Opposite-sign pure core-polarization Cu6+ (3d^5 ^6S_5/2)
    assert_abs_close(pref_63 * (-1.44298 / 5.0), -342.53, abs_tol=0.05)
    assert_abs_close((2 * CD.mu_0 / 3) * mu_b * (-1.44298) / (A0**3), -75.66, abs_tol=0.05)

    # London dispersion, chemical hardness, twelve-element N=18 and first closed-3d^10 N=28 diamagnetism
    assert_abs_close(0.75 * 0.14026 * 46.5**2, 227.5, abs_tol=0.5)
    assert NIST["Cu_EA"].value > NIST["Ni_EA"].value
    assert_abs_close((NIST["Cu_I1"].value - NIST["Cu_EA"].value) / 2, 3.245, abs_tol=0.001)

    for sr2, chi_cgs in ((0.43722, -0.35), (1.25140, -0.99), (4.26254, -3.38), (18.53233, -14.68)):
        chi_si = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6 * CD.me) * sr2 * A0**2
        assert_abs_close(chi_si / (4 * math.pi) * 1e12, chi_cgs, abs_tol=0.01)


def test_dimers_rotors_and_dual_empty_core_crossover() -> None:
    """Cu2/CuH/CuO rotors, 4s overlap, and z=11 breakdown vs z=1 closed-3d^10 restoration in FCC Cu."""
    _, _, ha63, _ = _cu63()
    r_cu2 = 2.2197e-10 / A0
    assert_abs_close(r_cu2, 4.1946, abs_tol=5e-4)
    assert_abs_close(_overlap4s(1.3101 * r_cu2), 0.5745, abs_tol=5e-4)

    m63 = 62.92959772 * CD.u_amu
    m1h = 1.007825032 * CD.u_amu
    m16 = 15.994914619 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m63 / 2) * (2.2197e-10) ** 2), 0.10874, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m63 * m1h / (m63 + m1h)) * (1.4626e-10) ** 2), 7.94439, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m63 * m16 / (m63 + m16)) * (1.7244e-10) ** 2), 0.44452, abs_tol=5e-5)

    # (A) z=11 Argon-core breakdown (I1+...+I11 = 1305.57 eV -> E_coh* = -547.04 eV)
    i_sum_11 = sum(NIST[f"Cu_I{k}"].value for k in range(1, 12))
    assert_abs_close(i_sum_11, 1305.56977, abs_tol=0.001)
    rows_z11 = {
        0.9733: (1.186, 3.570, -547.038, 3137.73, 35.65),
        1.3805: (1.567, 4.720, -714.666, 1088.27, 20.40),
        1.3838: (1.570, 4.729, -715.704, 1080.23, 20.32),
    }
    for rc, (rs_p, a_p, ecoh_p, b_p, ef_p) in rows_z11.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 11, MADELUNG_FCC), 0.7, 5.0)
        energy = empty_core(rs, rc, 11, MADELUNG_FCC)
        ecoh = -i_sum_11 - 11.0 * energy * ha63
        v_at = (4.0 * math.pi / 3.0) * 11.0 * ((rs * A0 * 1e10) ** 3)
        a_fcc = (4.0 * v_at) ** (1.0 / 3.0)
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 11, MADELUNG_FCC))
        fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * ha63
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(a_fcc, a_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.05)
        assert_abs_close(modulus, b_p, abs_tol=0.2)
        assert_abs_close(fermi, ef_p, abs_tol=0.01)
        assert empty_core_second(rs, rc, 11, MADELUNG_FCC) > 0

    # (B) z=1 Closed-3d^10 core restoration (Cu+ core vs I1 = 7.726380 eV!)
    i1 = NIST["Cu_I1"].value
    rows_z1 = {
        1.1311: (2.983, 4.039, +0.389, 20.53, 5.63),
        1.6271: (3.809, 5.158, -1.050, 8.48, 3.45),
        2.0042: (4.445, 6.019, -1.848, 4.80, 2.54),
        2.2622: (4.881, 6.610, -2.292, 3.39, 2.10),
    }
    for rc, (rs_p, a_p, ecoh_p, b_p, ef_p) in rows_z1.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 1, MADELUNG_FCC), 1.0, 8.0)
        energy = empty_core(rs, rc, 1, MADELUNG_FCC)
        ecoh = -i1 - 1.0 * energy * ha63
        v_at = (4.0 * math.pi / 3.0) * 1.0 * ((rs * A0 * 1e10) ** 3)
        a_fcc = (4.0 * v_at) ** (1.0 / 3.0)
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 1, MADELUNG_FCC))
        fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * ha63
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(a_fcc, a_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.005)
        assert_abs_close(modulus, b_p, abs_tol=0.05)
        assert_abs_close(fermi, ef_p, abs_tol=0.01)
        assert empty_core_second(rs, rc, 1, MADELUNG_FCC) > 0

    # Observed room-temperature diamagnetic FCC Cu monovalent Fermi sea (z = 1)
    a_m = 3.6149e-10
    v_atom = (a_m**3) / 4.0
    n_e = 1.0 / v_atom
    rho_nat = 63.546 * CD.u_amu / v_atom
    rs = (3 / (4 * math.pi * n_e)) ** (1 / 3) / A0
    fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * HA
    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    chi_p = CD.mu_0 * mu_b**2 * 1.5 * n_e / (fermi * CD.e_charge)
    assert_abs_close(n_e, 8.468e28, abs_tol=0.005e28)
    assert_abs_close(rho_nat, 8935.3, abs_tol=1.0)
    assert_abs_close(rs, 2.670, abs_tol=0.001)
    assert_abs_close(fermi, 7.032, abs_tol=0.002)
    assert_abs_close(chi_p, 1.219e-5, abs_tol=0.02e-5)
