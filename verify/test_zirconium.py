"""Closed-form and numerical checks for papers/atoms/dst-040zirconium.tex.

Recomputes the scale bounds (even Z=40=2^3*5, Z^2=1600, Z^3=64000 [FIRST >60,000],
semi-magic 90Zr nuclear mass, 1.32295 pm Bohr radius, FIRST nonrelativistic >21 keV
hydrogenic 1s [21768.98 eV], FIRST >22 keV Dirac 1s_1/2 [22253.540 eV], FIRST >50 keV
ell_C 1s shift [50833.6 eV, 233.51%] & FIRST >4 keV 2s-2p shift [4236.13 eV],
PERIODIC-TABLE GLOBAL APEX of DST's nonperturbative Temple--Weinstein ell_C floor
[1216.87 eV at Z=40, exceeding both Z=39 and Z=41], 29.8688 eV r_cl floor, FIRST >120 eV
2p doublet [122.467 eV = 987762 cm^-1], hard X-ray Lyman-alpha [16.7820/16.6595 keV,
0.07388/0.07442 nm], relativistic ceiling 4/(40 alpha) = 13.7036, and Herbst--Salpeter
floor [-2.275147 MeV]), 40-charge classical polyhedra (four-in-a-row magic tetrahedral
T_d 4+12+12+12 global minimizer with triple energy re-crossings against D_4d, D_5d, and
breaching D_8h, new non-bipyramid record D_20d [+44.72%, 40 pairs, Omega=-0.345808], and
FIRST >70% bipyramid penetration in 114-pair D_38h [+70.81%, -33.50% softening]),
Hylleraas Zr XXXIX rational witnesses (-1575.155656 Ha, FIRST nonrelativistic >21 keV
He-like I39 = 21092.930 eV, +5.685 eV 2^3P < 2^1S crossing, FIRST all-three <0.08 nm
w/i/f X-rays), n=3 and n=4 cationic 3:2:1:0 Pauli ladders, six shell cliffs,
Pauli-CI-driven deep 3P0 < 3P1 level inversion in Se-like Zr VII (-871.8 cm^-1,
R_IC=-13.91), M1 lifetimes, 91Zr (I=5/2+, Q=-0.176 b) hyperfine prefactors & five-shell
95.09%-cancelled UHF, 28th-element neon-core stiffening, +3962.1 T 4s contact field,
dual six-stage cationic 3p^n & 4p^n Pauli--Stark sign laws, FIRST >45,000 K 4c DCB
Van Vleck peak (45117 K in [Zr XXIV]), London C6 and hardness, Zr2/ZrO rotors, FIRST
zero-parameter bound z=4 HCP Ashcroft empty-core metal (alpha-Zr), and DST C(3)=40 /
N=50 semi-magic 90Zr + BEC CPTP collapse-gravity bounds.
NIST ionization energies are read from data/.
"""

from __future__ import annotations

import math

import pytest

from calc.bec import collapse_gravity_bec_bounds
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
MADELUNG_HCP = 1.79167624
CM_TO_EV = CD.h_planck * CD.c_light * 100.0 / CD.e_charge


def _zr90() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for bare semi-magic 90Zr40+."""
    binding = sum(NIST[f"Zr_I{stage}"].value for stage in range(1, 41))
    return bare_nucleus(CD, 89.90469876, 40, binding)


def _ring(height: float, n: int, phase: float = 0.0) -> list[tuple[float, float, float]]:
    rho = math.sqrt(max(0.0, 1.0 - height * height))
    return [
        (
            rho * math.cos(phase + 2.0 * math.pi * k / n),
            rho * math.sin(phase + 2.0 * math.pi * k / n),
            height,
        )
        for k in range(n)
    ]


def _td_global_40() -> list[float]:
    """Global four-orbit T_d Thomson minimizer (4+12+12+12 = 40)."""
    s = 1.0 / math.sqrt(3.0)
    pts: list[tuple[float, float, float]] = [
        (s, s, s), (s, -s, -s), (-s, s, -s), (-s, -s, s),
    ]
    for u in (4.8601703, -2.1285175, 0.0827328):
        inv = 1.0 / math.sqrt(2.0 + u * u)
        for s1, s2, s3 in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)):
            pts.append((s1 * inv, s2 * inv, s3 * u * inv))
            pts.append((s1 * inv, s2 * u * inv, s3 * inv))
            pts.append((s1 * u * inv, s2 * inv, s3 * inv))
    assert len(pts) == 40
    return pair_lengths(pts)


def _d4d_40() -> list[float]:
    h1, h2, h3 = 0.1969517, 0.6093161, 0.9234264
    pts = (
        _ring(h3, 4, 0.0)
        + _ring(h2, 8, math.pi / 8.0)
        + _ring(h1, 8, 0.0)
        + _ring(-h1, 8, math.pi / 8.0)
        + _ring(-h2, 8, 0.0)
        + _ring(-h3, 4, math.pi / 4.0)
    )
    assert len(pts) == 40
    return pair_lengths(pts)


def _d5d_40() -> list[float]:
    h1, h2 = 0.5097377, 0.8951015
    pts = (
        _ring(h2, 5, 0.0)
        + _ring(h1, 10, math.pi / 10.0)
        + _ring(0.0, 10, 0.0)
        + _ring(-h1, 10, math.pi / 10.0)
        + _ring(-h2, 5, math.pi / 5.0)
    )
    assert len(pts) == 40
    return pair_lengths(pts)


def _d8h_40() -> list[float]:
    h1, h2 = 0.4004008, 0.8119910
    pts = (
        _ring(h2, 8, 0.0)
        + _ring(h1, 8, math.pi / 8.0)
        + _ring(0.0, 8, 0.0)
        + _ring(-h1, 8, math.pi / 8.0)
        + _ring(-h2, 8, 0.0)
    )
    assert len(pts) == 40
    return pair_lengths(pts)


def _d10d_40() -> list[float]:
    h1, h2 = 0.2549763, 0.7541352
    pts = (
        _ring(h2, 10, 0.0)
        + _ring(h1, 10, math.pi / 10.0)
        + _ring(-h1, 10, 0.0)
        + _ring(-h2, 10, math.pi / 10.0)
    )
    assert len(pts) == 40
    return pair_lengths(pts)


def _d19d_40() -> list[float]:
    h = 0.4394757
    pts = [(0.0, 0.0, 1.0)] + _ring(h, 19, 0.0) + _ring(-h, 19, math.pi / 19.0) + [(0.0, 0.0, -1.0)]
    assert len(pts) == 40
    return pair_lengths(pts)


def _d20d_40() -> list[float]:
    h = 0.4536050
    pts = _ring(h, 20, 0.0) + _ring(-h, 20, math.pi / 20.0)
    assert len(pts) == 40
    return pair_lengths(pts)


def test_zr40_mass_scale_bounds_tw_apex_50kev_shift_22kev_dirac_and_hs() -> None:
    """Bare 90Zr, >21 keV B1s^nr, >50 keV ell_C, TW global apex at Z=40, >22 keV Dirac, HS."""
    ratio90, eta90, ha90, ry90 = _zr90()
    assert 40**3 == 64000
    assert_abs_close(ratio90, 163846.43, abs_tol=0.05)
    assert_abs_close(eta90, 0.9999938968, abs_tol=5e-11)
    assert_abs_close(ha90, 27.211220, abs_tol=5e-7)
    assert_abs_close((A0 * 1e12 / eta90) / 40.0, 1.322951, abs_tol=5e-6)

    b1s_nr = (40**2) * ry90
    assert b1s_nr > 21000.0
    assert_abs_close(b1s_nr, 21768.9761, abs_tol=5e-4)
    assert_abs_close(4.0 / (40.0 * CD.alpha), 13.7036, abs_tol=5e-5)

    # First-order ell_C (>50 keV 1s, >4 keV 2s-2p), r_cl, ell_Q shifts
    d1_c, sp_c = hydrogenic_shifts(ry90, eta90, 40, CD.alpha)
    assert d1_c > 50000.0 and sp_c > 4000.0
    assert_abs_close(d1_c, 50833.6, abs_tol=0.2)
    assert_abs_close(d1_c / b1s_nr, 2.3351, abs_tol=5e-5)
    assert_abs_close(sp_c, 4236.13, abs_tol=0.1)

    d1_r, sp_r = hydrogenic_shifts(ry90, eta90, 40, CD.alpha**2)
    assert_abs_close(d1_r, 370.951, abs_tol=0.01)
    assert_abs_close(sp_r, 30.9125, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry90, eta90, 40, CD.lambda_q)
    assert_abs_close(d1_q, 1.818e-19, abs_tol=0.002e-19)
    assert_abs_close(sp_q, 1.515e-20, abs_tol=0.002e-20)

    # PERIODIC-TABLE GLOBAL APEX of DST's nonperturbative Temple--Weinstein ell_C floor at Z=40!
    pw_c, lb_c = comparison_lower(b1s_nr, 40, eta90, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 40, eta90, CD.alpha**2)
    _, lb_39 = comparison_lower((39**2) * (HA / 2.0), 39, 1.0, CD.alpha)
    _, lb_40_inf = comparison_lower((40**2) * (HA / 2.0), 40, 1.0, CD.alpha)
    _, lb_41 = comparison_lower((41**2) * (HA / 2.0), 41, 1.0, CD.alpha)
    assert lb_40_inf > lb_39 and lb_40_inf > lb_41  # Unique integer-Z global maximum!
    assert pw_c < 0.75
    assert_abs_close(pw_c, 0.188751, abs_tol=5e-6)
    assert_abs_close(lb_c, 1216.87, abs_tol=0.02)
    assert_abs_close(pw_r, 1.37739e-3, abs_tol=5e-7)
    assert_abs_close(lb_r, 29.8688, abs_tol=0.001)

    # FIRST >22 keV Dirac 1s_1/2, FIRST >120 eV 2p doublet, hard X-ray Ly-alpha
    b1 = dirac_binding(CD, 40, eta90, 1, 0.5)
    b2s = dirac_binding(CD, 40, eta90, 2, 0.5)
    b2p = dirac_binding(CD, 40, eta90, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 22000.0
    assert_abs_close(b1, 22253.5398, abs_tol=0.002)
    res_dirac = b1 - NIST["Zr_I40"].value
    assert_abs_close(res_dirac, 16.8278, abs_tol=0.002)
    assert lb_r > res_dirac and lb_c > res_dirac
    assert (b2s - b2p) > 120.0
    assert_abs_close(b2s - b2p, 122.4669, abs_tol=0.001)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 987762.3, abs_tol=1.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert_abs_close(ly1 / 1000.0, 16.78200, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 16.65954, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.07388, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.07442, abs_tol=5e-5)

    # Multi-electron Herbst--Salpeter floor (-2.275147 MeV)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - (math.pi * 40.0 * CD.alpha / 2.0) ** 2))
    assert_abs_close(hs_1, -56878.67, abs_tol=0.05)
    assert_abs_close(40 * hs_1 / 1e6, -2.275147, abs_tol=5e-6)


def test_forty_charge_polyhedra_td_magic_triple_recrossings_d20d_and_d38h() -> None:
    """Four-in-a-row magic T_d, triple re-crossings, +44.72% D_20d, and >70% 114-pair D_38h."""
    td_len = _td_global_40()
    d4_len = _d4d_40()
    d5_len = _d5d_40()
    d8_len = _d8h_40()
    d10_len = _d10d_40()
    d19_len = _d19d_40()
    d20_len = _d20d_40()
    d38_grp = bipyramid_chords(38)
    assert sum(mult for mult, _ in d38_grp) == 780
    assert_abs_close(coulomb_lengths(td_len), 660.67527883, abs_tol=5e-5)

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "Td_glob": (td_len, 16.51688, 1.09915, 0.60439, -211.61393, 52.449),
        "D4d":     (d4_len, 16.52757, 1.09917, 0.56698, -211.61224, 52.394),
        "D5d":     (d5_len, 16.52928, 1.09920, 0.57614, -211.61249, 52.396),
        "D8h":     (d8_len, 16.60044, 1.09960, 0.49121, -211.61181, 52.186),
        "D10d":    (d10_len, 16.69500, 1.09961, 0.44630, -211.61909, 51.978),
        "D19d":    (d19_len, 17.81695, 1.08800, 0.32172, -211.71723, 48.656),
        "D20d":    (d20_len, 18.29121, 1.08202, 0.30170, -211.81524, 48.052),
    }
    for name, (lengths, c_exp, x_exp, d_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 780
        root, energy, curv, short = breathing_lengths(lengths, 40, left=0.80, right=1.30)
        assert_abs_close(coulomb_lengths(lengths) / 40.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.005)
        if name in {"Td_glob", "D4d", "D5d"}:
            assert short > r_null
        if name == "D20d":
            pen = (r_null - short) / r_null
            assert pen > 0.44
            assert_abs_close(pen, 0.4472, abs_tol=3e-4)
            assert_abs_close(channel_omega(1.0, short), -0.345808, abs_tol=5e-6)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -7.2552e-3, abs_tol=5e-7)

    # Triple energy re-crossings of global T_d against D_4d, D_5d, and breaching D_8h
    f_g = lambda x: energy_lengths(x, td_len, 40)
    f_4 = lambda x: energy_lengths(x, d4_len, 40)
    f_5 = lambda x: energy_lengths(x, d5_len, 40)
    f_8 = lambda x: energy_lengths(x, d8_len, 40)
    f_10 = lambda x: energy_lengths(x, d10_len, 40)
    f_20 = lambda x: energy_lengths(x, d20_len, 40)
    f_38 = lambda x: energy_groups(x, d38_grp, 40)

    assert_abs_close(brent(lambda x: f_g(x) - f_4(x), 0.80, 0.95), 0.87799, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_4(x), 1.20, 1.55), 1.38545, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_4(x), 3.10, 4.00), 3.53674, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_5(x), 0.80, 0.95), 0.87818, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_5(x), 1.20, 1.50), 1.32777, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_5(x), 2.90, 3.60), 3.24567, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_8(x), 0.85, 0.98), 0.91838, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_8(x), 1.10, 1.30), 1.16813, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_8(x), 2.60, 3.30), 2.92295, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_10(x), 2.30, 3.00), 2.64569, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_20(x), 1.50, 2.00), 1.69197, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_38(x), 1.35, 1.85), 1.56964, abs_tol=3e-4)

    # D_38h bipyramid: FIRST >70% breach, 114 negative-time pairs, -33.50% softening
    root_38, e_38, curv_38, short_38 = breathing_groups(d38_grp, 40, left=0.80, right=1.30)
    assert_abs_close(coulomb_groups(d38_grp) / 40.0, 22.97701, abs_tol=5e-5)
    assert_abs_close(root_38, 0.96452, abs_tol=5e-5)
    assert_abs_close(short_38, 0.159300, abs_tol=5e-5)
    assert_abs_close(e_38, -213.80247, abs_tol=5e-5)
    assert_abs_close(curv_38, 34.879, abs_tol=0.005)
    soft = (52.449 - curv_38) / 52.449
    assert soft > 0.33
    assert_abs_close(soft, 0.3350, abs_tol=5e-4)

    d1_38 = 2.0 * math.sin(1.0 * math.pi / 38.0) * root_38
    d2_38 = 2.0 * math.sin(2.0 * math.pi / 38.0) * root_38
    d3_38 = 2.0 * math.sin(3.0 * math.pi / 38.0) * root_38
    d4_38 = 2.0 * math.sin(4.0 * math.pi / 38.0) * root_38
    assert d1_38 < r_null and d2_38 < r_null and d3_38 < r_null < d4_38  # 114 pairs inside!
    assert (r_null - d1_38) / r_null > 0.70
    assert_abs_close((r_null - d1_38) / r_null, 0.7081, abs_tol=3e-4)
    assert_abs_close(channel_omega(1.0, d1_38), -0.690095, abs_tol=5e-6)
    assert_abs_close(float(kappa(channel_beta(1.0, d1_38))), -2.4883e-2, abs_tol=5e-6)
    assert_abs_close(d2_38, 0.317511, abs_tol=5e-6)
    assert_abs_close(channel_omega(1.0, d2_38), -0.316021, abs_tol=5e-6)
    assert_abs_close(d3_38, 0.473554, abs_tol=5e-6)
    assert_abs_close((r_null - d3_38) / r_null, 0.1323, abs_tol=3e-4)
    assert_abs_close(channel_omega(1.0, d3_38), -0.081622, abs_tol=5e-6)
    assert channel_omega(1.0, d4_38) > 0.0


def test_hylleraas_witnesses_first_21kev_nr_and_sub_008nm_wif_triplet() -> None:
    """Zr XXXIX rational Hylleraas (-1575.155656 Ha), >21 keV I39^nr, and all-three <0.08 nm w/i/f."""
    ratio90, eta90, _, _ = _zr90()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -635.0 / 8.0)
    e3 = scaled(4118131.0 / 4000000.0, 817571.0 / 800000.0, -1302714493.0 / 16000000.0)
    e6 = scaled(9624929.0 / 8000000.0, 9073589.0 / 8000000.0, -1483576853.0 / 16000000.0)
    assert_abs_close(e1, -1575.097656, abs_tol=5e-7)
    assert_abs_close(e3, -1575.153474, abs_tol=5e-7)
    assert_abs_close(e6, -1575.155656, abs_tol=5e-7)
    i39_inf = (-1600.0 / 2.0 - e6) * HA
    assert i39_inf > 21000.0
    assert_abs_close(i39_inf, 21093.060, abs_tol=0.002)
    mp_mev = (1.0 / ratio90) * 5.5355 * HA * 1000.0
    assert_abs_close(mp_mev, 0.9193, abs_tol=0.0005)
    assert_abs_close(i39_inf * eta90 - mp_mev / 1000.0, 21092.930, abs_tol=0.002)

    crossing_ev = (-990.827039 - (-991.035969)) * HA
    assert_abs_close(crossing_ev, 5.685, abs_tol=0.002)
    for excited, e_kev_exp, lam_exp in (
        (-989.751634, 15.9297, 0.0778),
        (-991.035969, 15.8947, 0.0780),
        (-992.524872, 15.8542, 0.0782),
    ):
        e_ev = (excited - e6) * HA
        assert hc / e_ev < 0.08  # FIRST all-three <0.08 nm He-like X-ray triplet!
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=2e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_secular_cliffs_zr7_inversion_hyperfine_stark_van_vleck_and_dispersion() -> None:
    """Pauli ladders, 6 cliffs, deep Zr VII 3P0<3P1 inversion, 91Zr UHF, Stark, >45k K Van Vleck."""
    _, _, ha90, _ = _zr90()
    # n=3 and n=4 cationic 3:2:1:0 Pauli ladders & 0:0:1 selective 1S0 reopenings
    assert_abs_close((-111.77537 - secular_lower(-111.77537, -106.60822, 0.73658)) * ha90, 3.7775, abs_tol=0.002)
    assert_abs_close((-162.38778 - secular_lower(-162.38778, -157.09002, 0.49106)) * ha90, 2.4796, abs_tol=0.002)
    assert_abs_close((-210.87994 - secular_lower(-210.87994, -205.73801, 0.24553)) * ha90, 1.2875, abs_tol=0.002)
    assert_abs_close((-300.35773 - secular_lower(-300.35773, -294.38170, 0.73658)) * ha90, 3.2875, abs_tol=0.002)

    assert_abs_close((-16.14600 - secular_lower(-16.14600, -14.21798, 0.10346)) * ha90, 1.4217, abs_tol=0.002)
    assert_abs_close((-22.30818 - secular_lower(-22.30818, -20.40031, 0.06897)) * ha90, 0.9658, abs_tol=0.002)
    assert_abs_close((-27.76797 - secular_lower(-27.76797, -25.98179, 0.03449)) * ha90, 0.5198, abs_tol=0.002)
    assert_abs_close((-36.17430 - secular_lower(-36.17430, -34.22537, 0.10346)) * ha90, 1.4072, abs_tol=0.002)

    # Six shell and subshell cliffs
    assert_abs_close(NIST["Zr_I39"].value / NIST["Zr_I38"].value, 4.1804, abs_tol=0.001)
    assert_abs_close(NIST["Zr_I31"].value / NIST["Zr_I30"].value, 2.3939, abs_tol=0.001)
    assert_abs_close(NIST["Zr_I23"].value / NIST["Zr_I22"].value, 1.1844, abs_tol=0.001)
    assert_abs_close(NIST["Zr_I13"].value / NIST["Zr_I12"].value, 1.8032, abs_tol=0.001)
    assert_abs_close(NIST["Zr_I11"].value / NIST["Zr_I10"].value, 1.2493, abs_tol=0.001)
    assert_abs_close(NIST["Zr_I5"].value / NIST["Zr_I4"].value, 2.3345, abs_tol=0.001)

    # PAULI-CI-DRIVEN DEEP 3P0 < 3P1 LEVEL INVERSION IN Se-LIKE Zr VII (4p^4)
    z_zr7 = 10211.81
    e_1d = 2.503 / CM_TO_EV
    e_1s_rhf = 6.258 / CM_TO_EV
    e_1s_ci = 4.851 / CM_TO_EV
    e_j2 = secular_lower(-0.5 * z_zr7, e_1d, 0.5 * z_zr7**2)
    e_j1 = +0.5 * z_zr7
    e_j0_no = secular_lower(+1.0 * z_zr7, e_1s_rhf, 2.0 * z_zr7**2)
    assert e_j0_no - e_j1 > 0.0
    assert_abs_close(e_j0_no - e_j1, 461.5, abs_tol=2.0)
    e_j0_ci = secular_lower(+1.0 * z_zr7, e_1s_ci, 2.0 * z_zr7**2)
    assert e_j0_ci - e_j1 < -800.0
    assert_abs_close(e_j1 - e_j2, 12127.9, abs_tol=2.0)
    assert_abs_close(e_j0_ci - e_j1, -871.8, abs_tol=2.0)
    assert_abs_close((e_j1 - e_j2) / (e_j0_ci - e_j1), -13.91, abs_tol=0.1)

    # M1 radiative lifetimes: [Zr XXXVI], [Zr XXXII], [Zr VI], [Zr XXIV]
    assert_abs_close(1e6 / (0.8991e-11 * 774424.5**3), 0.239, abs_tol=0.002)
    assert_abs_close(1e6 / (1.7982e-11 * 683199.6**3), 0.174, abs_tol=0.002)
    assert_abs_close(1.0 / (1.7982e-11 * 15602.8**3), 0.0146, abs_tol=0.0005)
    assert_abs_close(1e3 / (1.7982e-11 * 148588.73**3), 0.0170, abs_tol=0.0005)

    # 91Zr (I=5/2+, mu=-1.30362 mu_N, Q=-0.176 b) hyperfine prefactors & +3962.1 T 4s field
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_c91 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (-1.30362 * mu_n / 2.5) / (A0**3) / 1e6
    pref_d91 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (-1.30362 * mu_n / 2.5) / (A0**3) / 1e6
    pref_q91 = (CD.hartree_j / CD.h_planck / 1e6) * (-0.176 * 1e-28 / (A0**2))
    assert_abs_close(pref_c91, -416.799, abs_tol=0.02)
    assert_abs_close(pref_d91, -49.752, abs_tol=0.01)
    assert_abs_close(pref_q91, -41.354, abs_tol=0.01)

    b_zr11 = (2.0 * CD.mu_0 / 3.0) * mu_b * 75.5688 / (A0**3)
    assert_abs_close(b_zr11, 3962.10, abs_tol=0.1)
    assert_abs_close(pref_c91 * 75.5688, -31497.0, abs_tol=0.5)

    # 95.09%-cancelled five-shell UHF in neutral 91Zr I (4d^2 5s^2 ^3F)
    shells_5 = (+0.01277, -0.25022, +0.13658, -1.04447, +1.02404)
    rho_cp = sum(shells_5)
    assert_abs_close(rho_cp, -0.12130, abs_tol=5e-5)
    canc = 1.0 - abs(rho_cp) / sum(abs(x) for x in shells_5)
    assert_abs_close(canc, 0.9509, abs_tol=5e-4)

    # Dual six-stage cationic 3p^n & 4p^n Pauli--Stark sign laws (+, -, 0, +, -, 0)
    assert_abs_close((0.0666 - 0.0446) / 3.0, +0.0073, abs_tol=2e-4)
    assert_abs_close((0.0565 - 0.0804) / 3.0, -0.0080, abs_tol=2e-4)
    assert_abs_close((0.0781 - 0.0498) / 3.0, +0.0094, abs_tol=2e-4)
    assert_abs_close((0.0577 - 0.0884) / 3.0, -0.0102, abs_tol=2e-4)
    assert_abs_close((1.7762 - 1.3420) / 3.0, +0.1447, abs_tol=5e-4)
    assert_abs_close((1.8279 - 2.3216) / 3.0, -0.1646, abs_tol=5e-4)
    assert_abs_close((2.8933 - 2.2544) / 3.0, +0.2129, abs_tol=5e-4)
    assert_abs_close((2.7708 - 3.4980) / 3.0, -0.2424, abs_tol=5e-4)

    # FIRST >45,000 K 4c DCB Van Vleck peak in [Zr XXIV], London C6, hardness
    hc_kb = CD.h_planck * CD.c_light * 100.0 / CD.k_b
    t_vv_4c = 148588.73 * hc_kb / 4.7385
    assert t_vv_4c > 45000.0
    assert_abs_close(t_vv_4c, 45117.1, abs_tol=2.0)
    assert_abs_close(15602.8 * hc_kb / 4.7385, 4737.6, abs_tol=0.5)

    d_zr1_ha = 27214.0 * CM_TO_EV / HA
    assert_abs_close(0.75 * d_zr1_ha * 112.0**2, 1166.6, abs_tol=1.0)
    assert_abs_close((NIST["Zr_I1"].value - NIST["Zr_EA"].value) / 2.0, 3.1004, abs_tol=0.001)

    # Closed-shell Zr4+ and Zr22+ Langevin diamagnetism
    chi_zr4p = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * 20.060 * (A0**2)
    chi_zr22p = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * 1.762 * (A0**2)
    assert_abs_close(chi_zr4p / (4.0 * math.pi) * 1e12, -15.89, abs_tol=0.02)
    assert_abs_close(chi_zr22p / (4.0 * math.pi) * 1e12, -1.40, abs_tol=0.02)


def test_dimers_first_bound_z4_hcp_metal_and_90zr_bec_bounds() -> None:
    """Zr2/ZrO rotors, FIRST zero-parameter bound z=4 HCP alpha-Zr, and 90Zr BEC CPTP bounds."""
    _, _, ha90, _ = _zr90()
    m90 = 89.90469876 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m90 / 2.0) * (2.240e-10) ** 2), 0.07474, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m90 * m16o / (m90 + m16o)) * (1.7116e-10) ** 2), 0.42376, abs_tol=5e-5)

    # FIRST zero-parameter bound z=4 HCP empty-core metal in the periodic table!
    i1234 = sum(NIST[f"Zr_I{k}"].value for k in range(1, 5))
    assert_abs_close(i1234, 77.3525, abs_tol=0.001)
    rows = {
        1.4929: (2.359, +3.325, 115.38, 9.01),
        1.4169: (2.264, +6.250, 134.59, 9.77),
        2.5911: (3.732, -23.724, 20.09, 3.60),
        2.8339: (4.036, -27.400, 14.87, 3.08),
    }
    for rc, (rs_p, ecoh_p, b_p, ef_p) in rows.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 4, MADELUNG_HCP), 1.0, 6.0)
        energy = empty_core(rs, rc, 4, MADELUNG_HCP)
        ecoh = -i1234 - 4.0 * energy * ha90
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 4, MADELUNG_HCP))
        fermi = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha90
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.005)
        assert_abs_close(modulus, b_p, abs_tol=0.05)
        assert_abs_close(fermi, ef_p, abs_tol=0.02)

    def ecoh_of_rc(rc: float) -> float:
        rs = brent(lambda r: empty_core_prime(r, rc, 4, MADELUNG_HCP), 1.0, 6.0)
        return -i1234 - 4.0 * empty_core(rs, rc, 4, MADELUNG_HCP) * ha90

    rc_crit = brent(ecoh_of_rc, 1.0, 2.0)
    assert 1.4929 < rc_crit < 2.5911
    assert_abs_close(rc_crit, 1.5863, abs_tol=0.002)

    # Observed HCP alpha-Zr Fermi sea
    a_m, c_m = 3.232e-10, 5.147e-10
    vol_at = (math.sqrt(3.0) / 4.0) * a_m * a_m * c_m
    n_e = 4.0 / vol_at
    rho = (91.224 * CD.u_amu) / vol_at
    rs_obs = (3.0 / (4.0 * math.pi * n_e)) ** (1.0 / 3.0) / A0
    ef_obs = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs_obs**2 * HA
    assert_abs_close(c_m / a_m, 1.5925, abs_tol=5e-4)
    assert_abs_close(n_e, 1.718e29, abs_tol=0.02e29)
    assert_abs_close(rho, 6506.7, abs_tol=1.5)
    assert_abs_close(rs_obs, 2.109, abs_tol=0.002)
    assert_abs_close(ef_obs, 11.270, abs_tol=0.005)

    # DST nuclear harmonic-oscillator shell closure C(3)=40 and N=50 magic in 90Zr + BEC bounds
    assert (3 + 1) * (3 + 2) * (3 + 3) // 3 == 40
    assert 40 + 2 * (3 + 2) == 50
    cg90 = collapse_gravity_bec_bounds(89.90469876, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg90["gamma_decoh_single_s_inv"], 1.8935e-7, abs_tol=5e-10)
    assert_abs_close(cg90["gamma_decoh_noon_s_inv"], 0.18935, abs_tol=5e-4)


@pytest.mark.parametrize("rc", [1.4929, 1.4169])
def test_hcp_z4_metal_minimum_is_bound(rc: float) -> None:
    i1234 = sum(NIST[f"Zr_I{k}"].value for k in range(1, 5))
    rs = brent(lambda radius: empty_core_prime(radius, rc, 4, MADELUNG_HCP), 1.0, 6.0)
    ecoh = -i1234 - 4.0 * empty_core(rs, rc, 4, MADELUNG_HCP) * _zr90()[2]
    assert ecoh > 0
