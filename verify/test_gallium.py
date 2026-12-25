"""Closed-form and numerical checks for papers/atoms/dst-031gallium.tex.

Recomputes the scale bounds (Z=31, Z^3 = 29791, bare 69Ga M/m_e = 125612.74,
first >180% first-order breakdown at ell_C [23662.2 eV], first >170 eV at r_cl
[172.671 eV], first >13 keV Dirac 1s_1/2 binding [13246.666 eV], >942 eV (ell_C)
and >13.9 eV (r_cl) nonperturbative Temple--Weinstein comparison floors, first
sub-18 relativistic kinetic ceiling 4/(31 alpha) = 17.6821, and the periodic
table's FIRST <-1 MeV Herbst--Salpeter multi-electron floor [-1033.841 keV =
-1.033841 MeV]), prime 31-charge spherical polyhedra (exact C_3v global Thomson
minimizer 1+6x3+2x6, re-entrant double-crossing inversion against C_5v 1+6x5,
C_10v triple decagon + pole, C_15v >26.8% non-bipyramid breach with |kappa| =
1.3949e-3, and D_29h fifty-eight-pair double-shell negative-time breach crossing
|Omega_E| > 1/2 [-0.521823] and |kappa_2| > 5e-4 [-5.0184e-4] and >18% global
curvature drop [-5.938 = -18.90%] for the first time), Hylleraas Ga XXX
witnesses and +4.192 eV 2^3P < 2^1S crossing + >9.4 keV X-ray w/i/f triplet,
secular Pauli 3:2:1:0 cationic and 3:2:1 neutral ladders, quintuple shell cliffs
(first sub-1.33 M -> 3d cliff I14/I13 = 1.3236, I4/I3 = 2.0582, I2/I1 = 3.4196),
16-element [Ga XV] (>40000 cm^-1, sub-millisecond M1 lifetime), Ga XIII quantum
defects, 69Ga/71Ga (I=3/2^-, Q>0) six-regime hyperfine structure (including UHF
negative 4s^2 core polarization explaining A_1/2 / A_3/2 > 5 and giant +557.75 T
pure contact in Ga2+), six-stage cationic + negative-alpha_2 neutral Pauli--Stark,
fourteen-element N=18, N=28 (Ga3+), and N=30 (Ga+) Langevin diamagnetism, dual
Van Vleck regimes (>12000 K in Ga14+ and 1188.8 K in neutral Ga), dispersion and
hardness, triplet Ga2 vs GaH/alpha-Ga dimer rotors, and z=13 breakdown vs z=3
closed-3d^10 empty-core metal framing of covalent-metallic alpha-Ga (Cmca).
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


def _ga69() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for the bare ``⁶⁹Ga`` nucleus."""
    binding = sum(NIST[f"Ga_I{stage}"].value for stage in range(1, 32))
    return bare_nucleus(CD, 68.925573528, 31, binding)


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


def _c3v_thomson_31() -> list[float]:
    """Global C_3v Coulomb Thomson minimizer for prime N=31 (1 + 6x3 + 2x6 = 31)."""
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0)]
    for z in (0.73507666, 0.13800428, -0.90833949):
        pts.extend(_ring(z, 3, 0.0))
    for z in (0.78709982, -0.16779882, -0.72878023):
        pts.extend(_ring(z, 3, math.pi / 3.0))
    for z, dp in ((0.31790168, 0.63769673), (-0.41166533, 0.36650089)):
        r = math.sqrt(1.0 - z * z)
        for k in range(3):
            for sgn in (-1.0, 1.0):
                a = 2.0 * math.pi * k / 3.0 + sgn * dp
                pts.append((r * math.cos(a), r * math.sin(a), z))
    assert len(pts) == 31
    return pair_lengths(pts)


def _c5v_31() -> list[float]:
    """Six-pentagon monocapped C_5v stack (1 + 6x5 = 31)."""
    zs = (0.78788443, 0.42860836, 0.16037686, -0.22715313, -0.48915706, -0.85854862)
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0)]
    for k, z in enumerate(zs):
        pts.extend(_ring(z, 5, (k % 2) * math.pi / 5.0))
    assert len(pts) == 31
    return pair_lengths(pts)


def _c10v_31() -> list[float]:
    """Monocapped triple decagon C_10v (1 + 10 + 10 + 10 = 31)."""
    pts = (
        [(0.0, 0.0, 1.0)]
        + _ring(0.61988130, 10, 0.0)
        + _ring(-0.03186953, 10, math.pi / 10.0)
        + _ring(-0.67877511, 10, 0.0)
    )
    assert len(pts) == 31
    return pair_lengths(pts)


def _c15v_31() -> list[float]:
    """Monocapped pentadecagonal antiprism C_15v (1 + 15 + 15 = 31)."""
    pts = (
        [(0.0, 0.0, 1.0)]
        + _ring(0.42977228, 15, 0.0)
        + _ring(-0.48449778, 15, math.pi / 15.0)
    )
    assert len(pts) == 31
    return pair_lengths(pts)


def test_ga69_mass_scale_bounds_180pct_breakdown_and_1mev_hs() -> None:
    """Bare 69Ga, Z^3=29791, >180% ell_C breakdown, >13 keV Dirac, sub-18 ceiling, first <-1 MeV HS."""
    ratio, eta, ha, ry = _ga69()
    assert 31**3 == 29791
    assert_abs_close(ratio, 125612.74, abs_tol=0.02)
    assert_abs_close(eta, 0.9999920391, abs_tol=5e-11)
    assert_abs_close(ha, 27.211170, abs_tol=5e-7)
    assert_abs_close(ry, 13.605585, abs_tol=5e-7)
    bohr_pm = (A0 * 1e12 / eta) / 31
    assert_abs_close(bohr_pm, 1.70704, abs_tol=5e-6)
    b1s_nr = 961 * ry
    assert_abs_close(-b1s_nr, -13074.96700, abs_tol=5e-5)

    # First sub-18 relativistic kinetic ceiling
    rel_ceil = 4 / (31 * CD.alpha)
    assert rel_ceil < 18.0
    assert_abs_close(rel_ceil, 17.6821, abs_tol=5e-5)

    # First >180% breakdown at ell_C and first >170 eV at r_cl
    d1, split = hydrogenic_shifts(ry, eta, 31, CD.alpha)
    assert d1 / b1s_nr > 1.80
    assert_abs_close(d1 / b1s_nr, 1.8097, abs_tol=5e-5)
    assert_abs_close(d1, 23662.2, abs_tol=0.2)
    assert_abs_close(split, 1971.8, abs_tol=0.2)

    d1, split = hydrogenic_shifts(ry, eta, 31, CD.alpha**2)
    assert d1 > 170.0
    assert_abs_close(d1, 172.671, abs_tol=0.002)
    assert_abs_close(split, 14.3893, abs_tol=2e-4)

    d1, split = hydrogenic_shifts(ry, eta, 31, CD.lambda_q)
    assert_abs_close(d1, 8.46e-20, abs_tol=0.01e-20)
    assert_abs_close(split, 7.05e-21, abs_tol=0.01e-21)

    # Nonperturbative Temple--Weinstein comparison floors: >942 eV (ell_C) and >13.9 eV (r_cl)
    pw_c, lb_c = comparison_lower(b1s_nr, 31, eta, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 31, eta, CD.alpha**2)
    assert pw_c < 0.75
    assert lb_c > 940.0 and lb_r > 13.9
    assert_abs_close(pw_c, 0.146282, abs_tol=5e-6)
    assert_abs_close(lb_c, 942.72, abs_tol=0.02)
    assert_abs_close(pw_r, 1.06747e-3, abs_tol=5e-7)
    assert_abs_close(lb_r, 13.9155, abs_tol=2e-4)

    # First >13 keV Dirac 1s_1/2 binding threshold and ~9.97 keV Lyman-alpha doublet
    b1 = dirac_binding(CD, 31, eta, 1, 0.5)
    b2s = dirac_binding(CD, 31, eta, 2, 0.5)
    b2p = dirac_binding(CD, 31, eta, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 13000.0
    assert_abs_close(b1, 13246.665539, abs_tol=5e-6)
    assert_abs_close(b1 - NIST["Ga_I31"].value, 7.1626, abs_tol=5e-4)
    assert lb_r > (b1 - NIST["Ga_I31"].value)
    assert_abs_close(b2s, 3322.46766, abs_tol=5e-5)
    assert_abs_close(b2p, 3279.26394, abs_tol=5e-5)
    assert_abs_close(b2s - b2p, 43.20372, abs_tol=5e-5)
    assert_abs_close(hc / (b1 - b2p), 0.12439, abs_tol=5e-6)
    assert_abs_close(hc / (b1 - b2s), 0.12493, abs_tol=5e-6)

    # Periodic table's FIRST <-1 MeV relativistic Herbst--Salpeter multi-electron floor!
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1 - math.sqrt(1 - (math.pi * 31 * CD.alpha / 2) ** 2))
    assert 31 * hs_1 / 1000 < -1000.0
    assert_abs_close(hs_1, -33349.71, abs_tol=0.02)
    assert_abs_close(31 * hs_1 / 1000, -1033.841, abs_tol=0.002)


def test_thirty_one_charge_polyhedra_and_half_omega_breach() -> None:
    """C_3v minimizer, C_3v/C_5v re-entrant crossing, C_15v >26.8%, D_29h first |Omega_E|>1/2 & >18% drop."""
    c3v_len = _c3v_thomson_31()
    c5v_len = _c5v_31()
    c10v_len = _c10v_31()
    c15v_len = _c15v_31()
    d29_grp = bipyramid_chords(29)

    assert sum(mult for mult, _ in d29_grp) == 465
    assert_abs_close(coulomb_lengths(c3v_len), 385.53083806, abs_tol=2e-6)
    assert_abs_close(coulomb_lengths(c5v_len), 385.59084488, abs_tol=2e-6)

    len_specs = {
        "C3v": (c3v_len, 12.43648, 1.09801, 0.68540, -127.96721, 31.411),
        "C5v": (c5v_len, 12.43841, 1.09805, 0.66185, -127.96714, 31.409),
        "C10v": (c10v_len, 12.60862, 1.09973, 0.49912, -127.97274, 31.216),
        "C15v": (c15v_len, 13.26872, 1.09820, 0.39948, -128.00140, 30.393),
    }
    curvs: dict[str, float] = {}
    r_null = channel_null_radius(1.0, 0)
    for name, (lengths, c_exp, x_exp, d_exp, v_exp, c2_exp) in len_specs.items():
        assert len(lengths) == 465
        root, energy, curv, short = breathing_lengths(lengths, 31, left=0.80, right=1.30)
        assert_abs_close(coulomb_lengths(lengths) / 31, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.002)
        curvs[name] = curv
        if name == "C10v":
            assert_abs_close((r_null - short) / r_null, 0.0855, abs_tol=3e-4)
            assert_abs_close(channel_omega(1.0, short), -0.051198, abs_tol=5e-6)
        if name == "C15v":
            pen_15 = (r_null - short) / r_null
            om_15 = channel_omega(1.0, short)
            kap_15 = float(kappa(channel_beta(1.0, short)))
            assert pen_15 > 0.26 and kap_15 < -1.3e-3
            assert_abs_close(pen_15, 0.2680, abs_tol=3e-4)
            assert_abs_close(om_15, -0.181106, abs_tol=5e-6)
            assert_abs_close(kap_15, -1.3949e-3, abs_tol=5e-7)

    # Enneacosagonal bipyramid D_29h: 58 double-shell pairs, FIRST |Omega_1| > 0.5, FIRST |kappa_2| > 5e-4, FIRST >18% drop!
    root_29, e_29, curv_29, short_29 = breathing_groups(d29_grp, 31, left=0.80, right=1.30)
    assert_abs_close(coulomb_groups(d29_grp) / 31, 16.41989, abs_tol=5e-5)
    assert_abs_close(root_29, 1.02246, abs_tol=5e-5)
    assert_abs_close(short_29, 0.22109, abs_tol=5e-5)
    assert_abs_close(e_29, -128.64265, abs_tol=5e-5)
    assert_abs_close(curv_29, 25.474, abs_tol=0.002)
    assert (curvs["C3v"] - curv_29) / curvs["C3v"] > 0.18
    assert_abs_close(curv_29 - curvs["C3v"], -5.938, abs_tol=0.005)
    assert_abs_close((r_null - short_29) / r_null, 0.5949, abs_tol=5e-4)
    beta_1 = channel_beta(1.0, short_29)
    om_1 = channel_omega(1.0, short_29)
    assert om_1 < -0.50
    assert_abs_close(beta_1, 2.119783, abs_tol=5e-6)
    assert_abs_close(om_1, -0.521823, abs_tol=5e-6)
    assert_abs_close(float(kappa(beta_1)), -1.7149e-2, abs_tol=5e-6)

    # Second-neighbor chords cross |kappa_2| > 5e-4 for the first time
    d2_29 = 2.0 * math.sin(2.0 * math.pi / 29.0) * root_29
    assert_abs_close(d2_29, 0.439597, abs_tol=5e-6)
    assert_abs_close((r_null - d2_29) / r_null, 0.1945, abs_tol=2e-4)
    beta_2 = channel_beta(1.0, d2_29)
    om_2 = channel_omega(1.0, d2_29)
    kap_2 = float(kappa(beta_2))
    assert kap_2 < -5.0e-4
    assert_abs_close(beta_2, 1.696108, abs_tol=5e-6)
    assert_abs_close(om_2, -0.124984, abs_tol=5e-6)
    assert_abs_close(kap_2, -5.0184e-4, abs_tol=5e-8)

    # Signed-well crossings including C_3v vs C_5v re-entrant double crossing!
    f_c3 = lambda x: energy_lengths(x, c3v_len, 31)
    f_c5 = lambda x: energy_lengths(x, c5v_len, 31)
    f_c10 = lambda x: energy_lengths(x, c10v_len, 31)
    f_c15 = lambda x: energy_lengths(x, c15v_len, 31)
    f_d29 = lambda x: energy_groups(x, d29_grp, 31)

    crossings = [
        (f_c3, f_c5, 2.5, 3.2, 2.87257),
        (f_c3, f_c5, 1.05, 1.25, 1.14124),
        (f_c3, f_c10, 2.1, 2.7, 2.37146),
        (f_c3, f_c15, 1.7, 2.3, 1.98282),
        (f_c3, f_d29, 1.3, 1.7, 1.48946),
        (f_c5, f_c10, 2.1, 2.7, 2.36520),
        (f_c5, f_c15, 1.7, 2.3, 1.98000),
        (f_c5, f_d29, 1.3, 1.7, 1.48913),
        (f_c10, f_c15, 1.6, 2.1, 1.84599),
        (f_c10, f_d29, 1.3, 1.7, 1.47089),
        (f_c15, f_d29, 1.3, 1.7, 1.44958),
    ]
    for f1, f2, lo, hi, x_exp in crossings:
        assert_abs_close(brent(lambda x: f1(x) - f2(x), lo, hi), x_exp, abs_tol=2e-4)


def test_hylleraas_witnesses_and_soft_xray() -> None:
    """Ga XXX rational Hylleraas witnesses, +4.192 eV 2^3P < 2^1S crossing, >9.4 keV w/i/f triplet."""
    ratio, eta, _, _ = _ga69()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4 * kinetic * overlap)

    e1 = scaled(1, 1, -491 / 8)
    e3 = scaled(103847 / 100000, 128543 / 125000, -1014823401 / 16000000)
    e6 = scaled(18663071 / 16000000, 17771153 / 16000000, -1117774403 / 16000000)
    assert_abs_close(e1, -941.722656, abs_tol=5e-7)
    assert_abs_close(e3, -941.778163, abs_tol=5e-7)
    assert_abs_close(e6, -941.780328, abs_tol=5e-7)
    i30 = (-961.0 / 2.0 - e6) * HA
    assert_abs_close(i30, 12552.077, abs_tol=0.002)
    mp_mev = (1 / ratio) * 4.4523 * HA * 1000
    assert_abs_close(mp_mev, 0.9645, abs_tol=0.0005)
    assert_abs_close(i30 * eta - mp_mev / 1000, 12551.976, abs_tol=0.002)
    crossing_ev = (-593.53867 - (-593.69272)) * HA
    assert_abs_close(crossing_ev, 4.192, abs_tol=0.002)
    for excited, printed in ((-592.71547, 0.1305), (-593.69272, 0.1309), (-594.84129, 0.1313)):
        assert_abs_close(hc / ((excited - e6) * HA), printed, abs_tol=1e-4)


def test_secular_cliffs_coronal_stark_hyperfine_and_dispersion() -> None:
    """Pauli 3:2:1:0 & 3:2:1 ladders, quintuple cliffs, 16-el [Ga XV], Stark, 69/71Ga HFS, C6."""
    _, _, ha, _ = _ga69()
    # 3:2:1:0 cationic Pauli ladder and Ga15+ 0:0:1 selective 1S0 CI
    assert_abs_close((-56.97986 - secular_lower(-56.97986, -53.34267, 0.40162)) * ha, 2.9186, abs_tol=5e-4)
    assert_abs_close((-81.69056 - secular_lower(-81.69056, -77.98000, 0.26775)) * ha, 1.9268, abs_tol=5e-4)
    assert_abs_close((-104.87188 - secular_lower(-104.87188, -101.08796, 0.13387)) * ha, 0.9539, abs_tol=5e-4)
    assert_abs_close((-145.60622 - secular_lower(-145.60622, -141.67558, 0.40162)) * ha, 2.7116, abs_tol=5e-4)

    # Neutral 3:2:1 Pauli ladder (Ga+ -> Ga -> Ga-)
    assert_abs_close((-1923.049075 - secular_lower(-1923.049075, -1922.495824, 0.01593)) * ha, 0.7465, abs_tol=0.001)
    assert_abs_close((-1923.250178 - secular_lower(-1923.250178, -1922.750479, 0.00858)) * ha, 0.4522, abs_tol=0.001)

    # Quintuple shell cliffs (first sub-1.33 M -> 3d cliff + 3d^10 wall + 4s^2->4p subshell cliff!)
    assert_abs_close(NIST["Ga_I30"].value / NIST["Ga_I29"].value, 4.2543, abs_tol=0.001)
    assert_abs_close(NIST["Ga_I22"].value / NIST["Ga_I21"].value, 2.4898, abs_tol=0.001)
    assert NIST["Ga_I14"].value / NIST["Ga_I13"].value < 1.33
    assert_abs_close(NIST["Ga_I14"].value / NIST["Ga_I13"].value, 1.3236, abs_tol=0.001)
    assert_abs_close(NIST["Ga_I4"].value / NIST["Ga_I3"].value, 2.0582, abs_tol=0.001)
    assert_abs_close(NIST["Ga_I2"].value / NIST["Ga_I1"].value, 3.4196, abs_tol=0.001)

    # Sixteen-element parameter-free [Ga XV] 3p^5 coronal line (>40000 cm^-1, sub-millisecond tau_M1!)
    sp_ga15 = 1.5 * (26775.87 - 6 * 11.088)
    assert sp_ga15 > 40000.0
    assert_abs_close(sp_ga15, 40064.01, abs_tol=0.05)

    # Six-stage cationic Pauli--Stark (+, -, 0, +, -, 0) + negative neutral alpha_2(Ga I ^2P_3/2)
    a2_ga18 = (0.1198 - 0.0751) / 3
    a2_ga17 = (0.0966 - 0.1406) / 3
    a2_ga15 = (0.1493 - 0.1100) / 3
    a2_ga14 = (0.1398 - 0.1810) / 3
    assert a2_ga18 > 0 > a2_ga17
    assert a2_ga15 > 0 > a2_ga14
    assert_abs_close(a2_ga18, 0.0149, abs_tol=5e-4)
    assert_abs_close(a2_ga17, -0.0147, abs_tol=5e-4)
    assert_abs_close(a2_ga15, 0.0131, abs_tol=5e-4)
    assert_abs_close(a2_ga14, -0.0137, abs_tol=5e-4)
    a2_ga0 = (78.23 - 102.30) / 3
    assert a2_ga0 < 0
    assert_abs_close(a2_ga0, -8.02, abs_tol=0.02)

    # Ga XIII quantum defects (Z_c = 13)
    for (n_q, t_ha), qd_exp in (
        ((3, 13.05647), 0.456),
        ((4, 8.00090), 0.750),
        ((4, 7.35615), 0.611),
        ((4, 6.33530), 0.348),
        ((5, 4.63795), 0.732),
        ((5, 4.32508), 0.580),
    ):
        assert_abs_close(n_q - 13 / math.sqrt(2 * t_ha), qd_exp, abs_tol=5e-4)

    # 69Ga (I=3/2^-, mu=+2.01659 mu_N, Q=+0.171 b) & 71Ga (mu=+2.56227 mu_N, Q=+0.107 b) HFS
    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2 * CD.mp)
    pref_c69 = (2 * CD.mu_0 / (3 * CD.h_planck)) * 2 * mu_b * (2.01659 * mu_n / 1.5) / (A0**3) / 1e6
    pref_o69 = (CD.mu_0 / (4 * math.pi * CD.h_planck)) * 2 * mu_b * (2.01659 * mu_n / 1.5) / (A0**3) / 1e6
    pref_b69 = (CD.hartree_j / CD.h_planck) * (0.171e-28 / (A0**2)) / 1e6

    # Neutral 69Ga I (4p ^2P_1/2, ^2P_3/2): negative 4s^2 UHF core polarization pushes A_1/2 up & A_3/2 down!
    assert_abs_close((8.0 / 3.0) * pref_o69 * 2.8674, +980.80, abs_tol=0.1)
    assert_abs_close((8.0 / 3.0) * pref_o69 * 2.8674 - (1.0 / 3.0) * pref_c69 * (-0.34902), +1105.82, abs_tol=0.1)
    assert_abs_close((8.0 / 15.0) * pref_o69 * 2.8674, +196.16, abs_tol=0.1)
    assert_abs_close((2.0 / 5.0) * pref_b69 * 2.8674, +46.08, abs_tol=0.1)
    # Giant +557.75 T pure Fermi contact in 69Ga2+ (3d^10 4s ^2S_1/2)
    assert_abs_close(pref_c69 * 10.63789, +11431.35, abs_tol=0.2)
    assert_abs_close((2 * CD.mu_0 / 3) * mu_b * 10.63789 / (A0**3), +557.75, abs_tol=0.05)
    # Opposite-sign negative quadrupole B < 0 in 3d^9 69Ga4+
    assert_abs_close(-(4.0 / 7.0) * pref_b69 * 12.6824, -291.18, abs_tol=0.1)

    # London dispersion, chemical hardness drop (-39.3% below Zn), dual Van Vleck, Langevin diamagnetism
    assert_abs_close(0.75 * (NIST["Ga_I1"].value / HA) * 50.4**2, 420.0, abs_tol=0.5)
    assert_abs_close((NIST["Ga_I1"].value - NIST["Ga_EA"].value) / 2, 2.849, abs_tol=0.001)
    hc_kb = CD.h_planck * CD.c_light * 100.0 / CD.k_b
    assert sp_ga15 * hc_kb / 4.7385 > 12000.0
    assert_abs_close(sp_ga15 * hc_kb / 4.7385, 12164.9, abs_tol=1.0)
    assert_abs_close(826.24 * hc_kb, 1188.78, abs_tol=0.05)

    for sr2, chi_cgs in (
        (0.37441, -0.30),
        (1.05862, -0.84),
        (3.50021, -2.77),
        (12.27814, -9.72),
        (25.24211, -19.99),
    ):
        chi_si = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6 * CD.me) * sr2 * A0**2
        assert_abs_close(chi_si / (4 * math.pi) * 1e12, chi_cgs, abs_tol=0.01)


def test_dimers_rotors_and_alpha_ga_empty_core_framing() -> None:
    """Triplet Ga2 / GaH / alpha-Ga dimer rotors and z=13 breakdown vs z=3 empty-core framing of alpha-Ga."""
    _, _, ha69, _ = _ga69()
    m69 = 68.925573528 * CD.u_amu
    m1h = 1.007825032 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m69 / 2) * (2.75e-10) ** 2), 0.06468, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m69 / 2) * (2.44e-10) ** 2), 0.08216, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m69 * m1h / (m69 + m1h)) * (1.662e-10) ** 2), 6.14403, abs_tol=5e-5)

    # (A) z=13 Argon-core breakdown (I1..I13 = 2039.89 eV -> E_coh* = -909.90 eV)
    i_sum_13 = sum(NIST[f"Ga_I{k}"].value for k in range(1, 14))
    assert_abs_close(i_sum_13, 2039.89120, abs_tol=0.001)
    for rc, rs_p, ecoh_p, b_p, ef_p in (
        (0.8819, 1.033, -909.900, 5961.95, 46.94),
        (1.2476, 1.359, -1155.057, 2114.33, 27.15),
    ):
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 13, MADELUNG_FCC), 0.5, 4.0)
        energy = empty_core(rs, rc, 13, MADELUNG_FCC)
        ecoh = -i_sum_13 - 13.0 * energy * ha69
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 13, MADELUNG_FCC))
        fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * ha69
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.05)
        assert_abs_close(modulus, b_p, abs_tol=0.5)
        assert_abs_close(fermi, ef_p, abs_tol=0.02)

    # (B) z=3 Closed-3d^10 core (Ga3+ core vs I1+I2+I3 = 57.240202 eV) bracketing alpha-Ga (+2.81 eV, rs=2.191)
    i_sum_3 = NIST["Ga_I1"].value + NIST["Ga_I2"].value + NIST["Ga_I3"].value
    assert_abs_close(i_sum_3, 57.240202, abs_tol=1e-4)
    for rc, rs_p, a_p, ecoh_p, b_p, ef_p in (
        (0.8709, 1.771, 3.458, +8.049, 273.91, 15.98),
        (1.3244, 2.365, 4.619, -5.933, 94.61, 8.96),
        (1.6252, 2.766, 5.403, -12.394, 52.62, 6.55),
        (1.7419, 2.923, 5.708, -14.486, 42.77, 5.87),
    ):
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 3, MADELUNG_FCC), 0.8, 8.0)
        energy = empty_core(rs, rc, 3, MADELUNG_FCC)
        ecoh = -i_sum_3 - 3.0 * energy * ha69
        v_at = (4.0 * math.pi / 3.0) * 3.0 * ((rs * A0 * 1e10) ** 3)
        a_fcc = (4.0 * v_at) ** (1.0 / 3.0)
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 3, MADELUNG_FCC))
        fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * ha69
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(a_fcc, a_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.01)
        assert_abs_close(modulus, b_p, abs_tol=0.1)
        assert_abs_close(fermi, ef_p, abs_tol=0.02)

    # Observed ambient orthorhombic alpha-Ga (Cmca, 8 atoms/cell, a=4.5197, b=7.6633, c=4.5260 A)
    v_atom = (4.5197e-10 * 7.6633e-10 * 4.5260e-10) / 8.0
    n_e = 3.0 / v_atom
    rho_nat = 69.723 * CD.u_amu / v_atom
    rs = (3 / (4 * math.pi * n_e)) ** (1 / 3) / A0
    fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * HA
    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    chi_p = CD.mu_0 * mu_b**2 * 1.5 * n_e / (fermi * CD.e_charge)
    assert_abs_close(v_atom * 1e30, 19.595, abs_tol=0.005)
    assert_abs_close(n_e, 1.5310e29, abs_tol=0.005e29)
    assert_abs_close(rho_nat, 5908.5, abs_tol=1.0)
    assert_abs_close(rs, 2.191, abs_tol=0.001)
    assert_abs_close(fermi, 10.436, abs_tol=0.002)
    assert_abs_close(chi_p, 1.484e-5, abs_tol=0.02e-5)
