"""Closed-form and numerical checks for papers/atoms/dst-027cobalt.tex.

Recomputes the scale bounds (Z^3 = 19683, bare 59Co M/m_e = 107401.72,
first <2 pm Bohr radius, first >10 keV Dirac 1s threshold, first >15 keV
first-order breakdown at ell_C, 722.47 eV nonperturbative Temple--Weinstein
comparison floor, and -677.402 keV Herbst--Salpeter multi-electron floor),
27-charge spherical polyhedra (return of exact high-symmetry D_5h global
Thomson minimizer, complete five-way inversion across all ten pairs,
non-bipyramid |Omega_E| > 0.10 record in C_13v, and D_25h first >50% /
|kappa| > 10^-2 / >10% curvature drop + first second-neighbor negative-time
breach in the periodic table), Hylleraas Co XXVI witnesses and +3.528 eV
2^3P < 2^1S crossing + 7.17 keV soft X-ray w/i/f triplet, secular Pauli
3:2:1:0 ladder and Co I {4s^2, 4p^2} static CI, first sub-1.5 I10/I9 = 1.4796
M -> 3d shell cliff, [Co XV] and twelve-element [Co XI] coronal fine structure,
Co IX quantum defects, 59Co four-term magnetic + electric-quadrupole hyperfine
structure and 3d^7 -> 3d^8 quadrupole parity inversion, six-stage cationic
Pauli--Stark sign law, ten-element N=18 Langevin diamagnetism, dispersion and
hardness, Co2/CoO rotors and 4s overlap, and the zero-parameter z=9 HCP
empty-core breakdown isolating the +293.29 eV d-band cohesion surplus of
ferromagnetic HCP epsilon-Co from the expressions printed in the paper.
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
MADELUNG_HCP = 1.791676


def _co59() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for the bare ``⁵⁹Co`` nucleus."""
    binding = sum(NIST[f"Co_I{stage}"].value for stage in range(1, 28))
    return bare_nucleus(CD, 58.93319429, 27, binding)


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


def _d5h_thomson_27() -> list[float]:
    """Global high-symmetry D_5h Coulomb Thomson minimizer (1+5+5+5+5+5+1 = 27)."""
    h1 = 0.75385645
    h2 = 0.35892428
    pts = (
        [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
        + _ring(h1, 5, 0.0)
        + _ring(h2, 5, math.pi / 5.0)
        + _ring(0.0, 5, 0.0)
        + _ring(-h2, 5, math.pi / 5.0)
        + _ring(-h1, 5, 0.0)
    )
    assert len(pts) == 27
    return pair_lengths(pts)


def _d3h_27() -> list[float]:
    """Five-layer threefold stack D_3h (3+6+9+6+3 = 27)."""
    h1 = 0.92364512
    h2 = 0.57970246
    pts = (
        _ring(h1, 3, 0.0)
        + _ring(h2, 6, math.pi / 6.0)
        + _ring(0.0, 9, 0.0)
        + _ring(-h2, 6, math.pi / 6.0)
        + _ring(-h1, 3, 0.0)
    )
    assert len(pts) == 27
    return pair_lengths(pts)


def _d9h_27() -> list[float]:
    """Triple nonagon D_9h (9+9+9 = 27)."""
    h = 0.67400645
    pts = _ring(h, 9, 0.0) + _ring(0.0, 9, math.pi / 9.0) + _ring(-h, 9, 0.0)
    assert len(pts) == 27
    return pair_lengths(pts)


def _c13v_27() -> list[float]:
    """Capped tridecagonal antiprism C_13v (1+13+13 = 27)."""
    h1 = 0.43054416
    h2 = -0.49527157
    pts = [(0.0, 0.0, 1.0)] + _ring(h1, 13, 0.0) + _ring(h2, 13, math.pi / 13.0)
    assert len(pts) == 27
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


def test_co59_mass_scale_bounds_10kev_dirac_and_700ev_comparison() -> None:
    """Bare 59Co, <2 pm Bohr radius, >10 keV Dirac, >15 keV ell_C breakdown, >700 eV TW floor."""
    ratio, eta, ha, ry = _co59()
    assert 27**3 == 19683
    assert_abs_close(ratio, 107401.72, abs_tol=0.02)
    assert_abs_close(eta, 0.9999906892, abs_tol=5e-11)
    assert_abs_close(ha, 27.211133, abs_tol=5e-7)
    assert_abs_close(ry, 13.605566, abs_tol=5e-7)
    bohr_pm = (A0 * 1e12 / eta) / 27
    assert bohr_pm < 2.0
    assert_abs_close(bohr_pm, 1.95993, abs_tol=5e-6)
    b1s_nr = 729 * ry
    assert_abs_close(-b1s_nr, -9918.45794, abs_tol=5e-5)
    assert_abs_close(4 / (27 * CD.alpha), 20.3016, abs_tol=5e-5)

    # First >15 keV breakdown at ell_C
    d1, split = hydrogenic_shifts(ry, eta, 27, CD.alpha)
    assert d1 > 15000.0
    assert_abs_close(d1 / b1s_nr, 1.5762, abs_tol=5e-5)
    assert_abs_close(d1, 15633.6, abs_tol=0.2)
    assert_abs_close(split, 1302.8, abs_tol=0.2)

    d1, split = hydrogenic_shifts(ry, eta, 27, CD.alpha**2)
    assert_abs_close(d1, 114.084, abs_tol=0.002)
    assert_abs_close(split, 9.5070, abs_tol=2e-4)

    d1, split = hydrogenic_shifts(ry, eta, 27, CD.lambda_q)
    assert_abs_close(d1, 5.59e-20, abs_tol=0.01e-20)
    assert_abs_close(split, 4.66e-21, abs_tol=0.01e-21)

    # First >700 eV nonperturbative Temple--Weinstein comparison floor
    pw_c, lb_c = comparison_lower(b1s_nr, 27, eta, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 27, eta, CD.alpha**2)
    assert pw_c < 0.75
    assert lb_c > 700.0
    assert_abs_close(pw_c, 0.12741, abs_tol=5e-6)
    assert_abs_close(lb_c, 722.47, abs_tol=0.02)
    assert_abs_close(pw_r, 9.2973e-4, abs_tol=5e-7)
    assert_abs_close(lb_r, 9.1976, abs_tol=2e-4)

    # First >10 keV Dirac 1s_1/2 binding threshold
    b1 = dirac_binding(CD, 27, eta, 1, 0.5)
    b2s = dirac_binding(CD, 27, eta, 2, 0.5)
    b2p = dirac_binding(CD, 27, eta, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 10000.0 and NIST["Co_I27"].value > 10000.0
    assert_abs_close(b1, 10016.632165, abs_tol=5e-6)
    assert_abs_close(b1 - NIST["Co_I27"].value, 4.5025, abs_tol=5e-4)
    assert lb_r > (b1 - NIST["Co_I27"].value)
    assert_abs_close(b2s, 2510.32419, abs_tol=5e-5)
    assert_abs_close(b2p, 2485.66006, abs_tol=5e-5)
    assert_abs_close(b2s - b2p, 24.66413, abs_tol=5e-5)
    assert_abs_close(hc / (b1 - b2p), 0.16463, abs_tol=5e-6)
    assert_abs_close(hc / (b1 - b2s), 0.16517, abs_tol=5e-6)

    # Relativistic Herbst--Salpeter multi-electron floor
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1 - math.sqrt(1 - (math.pi * 27 * CD.alpha / 2) ** 2))
    assert_abs_close(hs_1, -25088.95, abs_tol=0.02)
    assert_abs_close(27 * hs_1 / 1000, -677.402, abs_tol=0.002)


def test_twenty_seven_charge_polyhedra_and_second_neighbor_breach() -> None:
    """D_5h global minimizer, five-way inversion, C_13v record, D_25h second-neighbor breach."""
    d5h_len = _d5h_thomson_27()
    d3h_len = _d3h_27()
    d9h_len = _d9h_27()
    c13v_len = _c13v_27()
    d25_grp = bipyramid_chords(25)

    assert sum(mult for mult, _ in d25_grp) == 351
    assert_abs_close(coulomb_lengths(d5h_len), 287.30261503, abs_tol=2e-6)

    len_specs = {
        "D5h": (d5h_len, 10.64084, 1.09751, 0.74967, -97.50516, 23.733),
        "D3h": (d3h_len, 10.67064, 1.09832, 0.68435, -97.50615, 23.718),
        "D9h": (d9h_len, 10.80886, 1.10032, 0.55601, -97.51736, 23.712),
        "C13v": (c13v_len, 11.21820, 1.10148, 0.45800, -97.53060, 23.441),
    }
    curvs: dict[str, float] = {}
    r_null = channel_null_radius(1.0, 0)
    for name, (lengths, c_exp, x_exp, d_exp, v_exp, c2_exp) in len_specs.items():
        assert len(lengths) == 351
        root, energy, curv, short = breathing_lengths(lengths, 27, left=0.95, right=1.30)
        assert_abs_close(coulomb_lengths(lengths) / 27, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.002)
        curvs[name] = curv
        if name == "C13v":
            # First non-bipyramid |Omega_E| > 0.10 and deepest non-bipyramid softening
            assert short < r_null and curv < curvs["D5h"]
            assert_abs_close((r_null - short) / r_null, 0.1608, abs_tol=3e-4)
            om_13 = channel_omega(1.0, short)
            kap_13 = float(kappa(channel_beta(1.0, short)))
            assert om_13 < -0.10 and kap_13 < -2.7e-4
            assert_abs_close(om_13, -0.101045, abs_tol=5e-6)
            assert_abs_close(kap_13, -2.7529e-4, abs_tol=5e-8)

    # Pentacosagonal bipyramid D_25h: first >50%, beta > 2, |kappa| > 10^-2, >10% drop, AND 2nd-neighbor breach!
    root_25, e_25, curv_25, short_25 = breathing_groups(d25_grp, 27, left=0.95, right=1.30)
    assert_abs_close(coulomb_groups(d25_grp) / 27, 13.64881, abs_tol=5e-5)
    assert_abs_close(root_25, 1.04918, abs_tol=5e-5)
    assert_abs_close(short_25, 0.26300, abs_tol=5e-5)
    assert_abs_close(e_25, -97.84636, abs_tol=5e-5)
    assert_abs_close(curv_25, 20.983, abs_tol=0.002)
    assert (curvs["D5h"] - curv_25) / curvs["D5h"] > 0.10
    assert_abs_close(curv_25 - curvs["D5h"], -2.750, abs_tol=0.005)
    pen_1 = (r_null - short_25) / r_null
    assert pen_1 > 0.50
    assert_abs_close(pen_1, 0.5181, abs_tol=5e-4)
    beta_1 = channel_beta(1.0, short_25)
    assert beta_1 > 2.0
    assert_abs_close(beta_1, 2.009641, abs_tol=5e-6)
    assert_abs_close(channel_omega(1.0, short_25), -0.424894, abs_tol=5e-6)
    kap_1 = float(kappa(beta_1))
    assert kap_1 < -1e-2
    assert_abs_close(kap_1, -1.1491e-2, abs_tol=5e-6)

    # LANDMARK: First second-neighbor negative-time breach in the periodic table!
    d2_25 = 2.0 * math.sin(2.0 * math.pi / 25.0) * root_25
    assert d2_25 < r_null
    assert_abs_close(d2_25, 0.521843, abs_tol=5e-6)
    assert_abs_close((r_null - d2_25) / r_null, 0.04385, abs_tol=2e-4)
    beta_2 = channel_beta(1.0, d2_25)
    om_2 = channel_omega(1.0, d2_25)
    kap_2 = float(kappa(beta_2))
    assert beta_2 > math.pi / 2 and om_2 < 0.0 and kap_2 < 0.0
    assert_abs_close(beta_2, 1.596396, abs_tol=5e-6)
    assert_abs_close(om_2, -0.025597, abs_tol=5e-6)
    assert_abs_close(kap_2, -5.0149e-6, abs_tol=5e-9)

    # Complete five-way signed-well inversion across all ten pairs
    f_d5h = lambda x: energy_lengths(x, d5h_len, 27)
    f_d3h = lambda x: energy_lengths(x, d3h_len, 27)
    f_d9h = lambda x: energy_lengths(x, d9h_len, 27)
    f_c13v = lambda x: energy_lengths(x, c13v_len, 27)
    f_d25h = lambda x: energy_groups(x, d25_grp, 27)

    crossings = [
        (f_d5h, f_d3h, 2.2, 3.0, 2.58811),
        (f_d5h, f_d9h, 1.9, 2.6, 2.22864),
        (f_d3h, f_d9h, 1.9, 2.5, 2.15266),
        (f_d5h, f_c13v, 1.7, 2.3, 1.99601),
        (f_d3h, f_c13v, 1.7, 2.3, 1.95649),
        (f_d9h, f_c13v, 1.6, 2.2, 1.86085),
        (f_d5h, f_d25h, 1.2, 1.8, 1.47048),
        (f_d3h, f_d25h, 1.2, 1.8, 1.46254),
        (f_d9h, f_d25h, 1.2, 1.8, 1.43626),
        (f_c13v, f_d25h, 1.2, 1.7, 1.40979),
    ]
    for f1, f2, lo, hi, x_exp in crossings:
        assert_abs_close(brent(lambda x: f1(x) - f2(x), lo, hi), x_exp, abs_tol=2e-4)


def test_hylleraas_witnesses_and_soft_xray() -> None:
    """Co XXVI rational Hylleraas witnesses, +3.528 eV 2^3P < 2^1S crossing, and 7.17 keV w/i/f."""
    ratio, eta, _, _ = _co59()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4 * kinetic * overlap)

    e1 = scaled(1, 1, -427 / 8)
    e3 = scaled(4189821 / 4000000, 165561 / 160000, -889122157 / 16000000)
    e6 = scaled(19353831 / 16000000, 18240349 / 16000000, -200579067 / 3200000)
    assert_abs_close(e1, -712.222656, abs_tol=5e-7)
    assert_abs_close(e3, -712.277742, abs_tol=5e-7)
    assert_abs_close(e6, -712.280645, abs_tol=5e-7)
    i26 = (-729.0 / 2.0 - e6) * HA
    assert_abs_close(i26, 9463.593, abs_tol=0.002)
    mp_mev = (1 / ratio) * 3.3008 * HA * 1000
    assert_abs_close(mp_mev, 0.8363, abs_tol=0.0005)
    assert_abs_close(i26 * eta - mp_mev / 1000, 9463.504, abs_tol=0.002)
    crossing_ev = (-449.46611 - (-449.59576)) * HA
    assert crossing_ev > 3.5
    assert_abs_close(crossing_ev, 3.528, abs_tol=0.002)
    for excited, printed in ((-448.75495, 0.1729), (-449.59576, 0.1735), (-450.59305, 0.1741)):
        assert_abs_close(hc / ((excited - e6) * HA), printed, abs_tol=1e-4)


def test_secular_cliffs_coronal_stark_hyperfine_and_dispersion() -> None:
    """Pauli 3:2:1:0 ladder, I10/I9<1.5 cliff, [Co XI], 6-stage Stark, 59Co HFS+B, C6."""
    _, _, ha, _ = _co59()
    # 3:2:1:0 cationic Pauli ladder and Co11+ 0:0:1 selective 1S0 CI
    assert_abs_close((-38.41309 - secular_lower(-38.41309, -35.46097, 0.28357)) * ha, 2.5339, abs_tol=5e-4)
    assert_abs_close((-54.50783 - secular_lower(-54.50783, -51.50568, 0.18905)) * ha, 1.6790, abs_tol=5e-4)
    assert_abs_close((-69.33453 - secular_lower(-69.33453, -66.28234, 0.09452)) * ha, 0.8343, abs_tol=5e-4)
    assert_abs_close((-94.31858 - secular_lower(-94.31858, -91.16631, 0.28357)) * ha, 2.3817, abs_tol=5e-4)

    # Co I 2x2 {3d^7 4s^2, 3d^7 4p^2} ^4F static CI + Pauli-blocked p-wave unbinding of Co-
    gain_co = (-0.78956 - secular_lower(-0.78956, -0.46355, 0.01098)) * ha
    assert_abs_close(gain_co, 0.837, abs_tol=0.002)
    assert -0.271 - gain_co / 3.0 < -0.54

    # Triple shell cliffs: first sub-1.5 M -> 3d cliff!
    assert_abs_close(NIST["Co_I26"].value / NIST["Co_I25"].value, 4.3014, abs_tol=0.001)
    assert_abs_close(NIST["Co_I18"].value / NIST["Co_I17"].value, 2.5563, abs_tol=0.001)
    m_to_3d = NIST["Co_I10"].value / NIST["Co_I9"].value
    assert m_to_3d < 1.50
    assert_abs_close(m_to_3d, 1.4796, abs_tol=0.001)

    # Twelve-element parameter-free [Co XI] 3p^5 coronal line (-0.280% vs 19345 cm^-1)
    assert_abs_close(1.5 * (12895.64 - 6 * 5.839), 19290.91, abs_tol=0.05)

    # Complete SIX-STAGE cationic Pauli--Stark tensor sign law: (+, -, 0, +, -, 0)
    a2_co14 = (0.2512 - 0.1580) / 3
    a2_co13 = (0.2071 - 0.3000) / 3
    a2_co11 = (0.3327 - 0.2478) / 3
    a2_co10 = (0.3216 - 0.4114) / 3
    assert a2_co14 > 0 > a2_co13
    assert a2_co11 > 0 > a2_co10
    assert_abs_close(a2_co14, 0.0311, abs_tol=5e-4)
    assert_abs_close(a2_co13, -0.0310, abs_tol=5e-4)
    assert_abs_close(a2_co11, 0.0283, abs_tol=5e-4)
    assert_abs_close(a2_co10, -0.0299, abs_tol=5e-4)

    # Co IX quantum defects (Z_c = 9)
    for (n_q, t_ha), qd_exp in (
        ((3, 6.76671), 0.554),
        ((4, 4.32376), 0.939),
        ((4, 3.87188), 0.766),
        ((4, 3.15307), 0.416),
        ((5, 2.42586), 0.914),
        ((5, 2.23199), 0.740),
    ):
        assert_abs_close(n_q - 9 / math.sqrt(2 * t_ha), qd_exp, abs_tol=5e-4)

    # 59Co magnetic-dipole and electric-quadrupole hyperfine structure (I = 7/2^-, mu_I = +4.62689 mu_N, Q = +0.42 b)
    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2 * CD.mp)
    mu_59 = 4.62689 * mu_n
    q_59 = 0.42e-28
    pref_59 = (2 * CD.mu_0 / (3 * CD.h_planck)) * 2 * mu_b * (mu_59 / 3.5) / (A0**3) / 1e6
    pref_59_orb = (CD.mu_0 / (4 * math.pi * CD.h_planck)) * 2 * mu_b * (mu_59 / 3.5) / (A0**3) / 1e6
    b_pref = (CD.hartree_j / CD.h_planck) * (q_59 / (A0**2)) / 1e6

    a_co4_uhf = pref_59 * (-1.35850 / 5.0)
    b_hf_co4 = (2 * CD.mu_0 / 3) * mu_b * (-1.35850) / (A0**3)
    assert_abs_close(a_co4_uhf, -287.10, abs_tol=0.05)
    assert_abs_close(b_hf_co4, -71.23, abs_tol=0.05)

    # Neutral 59Co (3d^7 4s^2 4F_9/2)
    a_d0 = pref_59_orb * 5.9100
    a_co0_orb = (2.0 / 3.0) * a_d0
    a_co0_sd = (2.0 / 63.0) * a_d0
    a_co0_c = pref_59 * (-0.17422 / 9.0)
    b_co0 = (2.0 / 7.0) * b_pref * 5.9100
    assert_abs_close(a_co0_orb, +496.95, abs_tol=0.05)
    assert_abs_close(a_co0_sd, +23.66, abs_tol=0.05)
    assert_abs_close(a_co0_c, -20.45, abs_tol=0.05)
    assert_abs_close(a_co0_orb + a_co0_sd + a_co0_c, +500.16, abs_tol=0.05)
    assert_abs_close(b_co0, +166.64, abs_tol=0.05)

    # Quadrupole & spin-dipole parity flip at correlation-collapsed 59Co+ (3d^8 3F_4)
    a_d1 = pref_59_orb * 5.3875
    a_co1_sd = -(1.0 / 28.0) * a_d1
    b_co1 = -(2.0 / 7.0) * b_pref * 5.3875
    assert a_co1_sd < 0 < a_co0_sd
    assert b_co1 < 0 < b_co0
    assert_abs_close(a_co1_sd, -24.27, abs_tol=0.05)
    assert_abs_close(b_co1, -151.91, abs_tol=0.05)

    # London dispersion, chemical hardness, and ten-element N=18 Langevin diamagnetism
    assert_abs_close(0.75 * 0.12915 * 55.0**2, 293.0, abs_tol=1.0)
    assert_abs_close((NIST["Co_I1"].value - NIST["Co_EA"].value) / 2, 3.609, abs_tol=0.001)

    for sr2, chi_cgs in ((0.51736, -0.41), (1.49894, -1.19), (5.26874, -4.17)):
        chi_si = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6 * CD.me) * sr2 * A0**2
        assert_abs_close(chi_si / (4 * math.pi) * 1e12, chi_cgs, abs_tol=0.01)


def test_dimers_rotors_and_empty_core_d_band_surplus() -> None:
    """Co2/CoO rotors, 4s overlap, z=9 HCP empty-core -288.90 eV breakdown, and HCP epsilon-Co."""
    _, _, ha59, _ = _co59()
    r_co2 = 2.00e-10 / A0
    assert_abs_close(r_co2, 3.7795, abs_tol=5e-4)
    assert_abs_close(_overlap4s(1.3886 * r_co2), 0.6007, abs_tol=5e-4)

    m59 = 58.93319429 * CD.u_amu
    m16 = 15.994914619 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m59 / 2) * (2.00e-10) ** 2), 0.14302, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m59 * m16 / (m59 + m16)) * (1.6286e-10) ** 2), 0.50521, abs_tol=5e-5)

    # Zero-parameter nonavalent (z = 9) HCP empty-core breakdown isolating +293.29 eV d-band surplus
    i_sum_9 = sum(NIST[f"Co_I{k}"].value for k in range(1, 10))
    assert_abs_close(i_sum_9, 764.06541, abs_tol=0.001)
    c_over_a = 1.6232
    rows = {
        1.0820: (1.385, 2.763, -288.902, 1509.53, 26.14),
        1.5386: (1.839, 3.671, -395.539, 513.06, 14.81),
        1.5450: (1.846, 3.683, -396.690, 506.32, 14.71),
    }
    for rc, (rs_p, a_p, ecoh_p, b_p, ef_p) in rows.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 9, MADELUNG_HCP), 0.7, 5.0)
        energy = empty_core(rs, rc, 9, MADELUNG_HCP)
        ecoh = -i_sum_9 - 9.0 * energy * ha59
        v_at = (4.0 * math.pi / 3.0) * 9.0 * ((rs * A0 * 1e10) ** 3)
        a_hcp = (v_at / ((math.sqrt(3.0) / 4.0) * c_over_a)) ** (1.0 / 3.0)
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 9, MADELUNG_HCP))
        fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * ha59
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(a_hcp, a_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.05)
        assert_abs_close(modulus, b_p, abs_tol=0.2)
        assert_abs_close(fermi, ef_p, abs_tol=0.01)
        assert 4.39 - ecoh > 290.0  # +293.29 eV d-band surplus binds HCP epsilon-Co
        assert empty_core_second(rs, rc, 9, MADELUNG_HCP) > 0

    # Observed room-temperature HCP epsilon-Co reference Fermi sea
    a_m = 2.5071e-10
    c_m = 4.0695e-10
    v_atom = (math.sqrt(3.0) / 4.0) * a_m**2 * c_m
    n_e = 9.0 / v_atom
    rho_nat = 58.93319429 * CD.u_amu / v_atom
    rs = (3 / (4 * math.pi * n_e)) ** (1 / 3) / A0
    fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * HA
    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    chi_p = CD.mu_0 * mu_b**2 * 1.5 * n_e / (fermi * CD.e_charge)
    assert_abs_close(n_e, 8.126e29, abs_tol=0.005e29)
    assert_abs_close(rho_nat, 8835.4, abs_tol=1.0)
    assert_abs_close(rs, 1.256, abs_tol=0.001)
    assert_abs_close(fermi, 31.752, abs_tol=0.002)
    assert_abs_close(chi_p, 2.59e-5, abs_tol=0.02e-5)
