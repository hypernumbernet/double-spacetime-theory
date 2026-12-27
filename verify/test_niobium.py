"""Closed-form and numerical checks for papers/atoms/dst-041niobium.tex.

Recomputes the scale bounds (prime Z=41, Z^2=1681, Z^3=68921, monoisotopic 93Nb nuclear
mass, FIRST sub-1.30 pm Bohr radius [1.290684 pm], FIRST nonrelativistic >22 keV hydrogenic
1s [22871.04 eV], FIRST >23 keV exact Dirac 1s_1/2 [23407.139 eV], FIRST >1,000,000 cm^-1
hydrogenic 2p doublet [135.570 eV = 1,093,442 cm^-1], hard X-ray Lyman-alpha
[17.6570/17.5215 keV, 0.07022/0.07076 nm], FIRST >30 eV Temple--Weinstein r_cl floor
[32.1623 eV], FIRST POST-APEX DESCENT of DST's unimodal Temple--Weinstein ell_C floor
[1205.51 eV below Zr's global maximum 1216.87 eV], relativistic ceiling 4/(41 alpha)=13.3694,
and Herbst--Salpeter floor [-2.457903 MeV]), prime-41 classical polyhedra (five-in-a-row
magic seven-orbit D_3h global minimizer [2+3+6+6+6+6+12, C=695.91674434] executing
four-rival triple energy re-crossings against C_5v, C_4v, 16-pair breaching C_8v, and
39-pair breaching D_13h, FIRST >45% non-bipyramid breach in C_20v [+45.02%, 40 pairs,
Omega=-0.348942], and FIRST |Omega_E|>0.70 breach in 117-pair D_39h [+71.72%, -34.86%
softening]), Hylleraas Nb XL rational witnesses (-1655.530545 Ha, FIRST nonrelativistic
>22 keV He-like I40=22177.979 eV, +6.962 eV 2^3P<2^1S crossing, FIRST all-three <0.075 nm
w/i/f X-rays), n=3 and n=4 cationic 3:2:1:0 Pauli ladders, six shell cliffs, FIRST bare-to-deep
Pauli-CI 3P0<3P1 level inversion in Se-like Nb VIII (-363.6 -> -1893.8 cm^-1, R_IC=-8.00),
M1 lifetimes, monoisotopic 93Nb (I=9/2+, mu=+6.1705 mu_N, Q=-0.32 b) hyperfine prefactors &
five-shell UHF Madelung sign contrast, 29th-element neon-core stiffening, FIRST >4500 T
4s contact field (+4519.42 T), dual six-stage cationic 3p^n & 4p^n Pauli--Stark sign laws,
FIRST >50,000 K 4c DCB Van Vleck peak (50923 K in [Nb XXV]), London C6 and hardness,
Nb2/NbO rotors, z=5 BCC Ashcroft empty-core re-unbinding (-6.428 eV isolating +14.00 eV
4d-band cohesion surplus behind 9.25 K superconductivity), and DST's first Z=C(3)+1=41
1g_{9/2} proton intruder 100% composite boson 93Nb + BEC CPTP collapse-gravity bounds.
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
MADELUNG_BCC = 1.79185851
CM_TO_EV = CD.h_planck * CD.c_light * 100.0 / CD.e_charge


def _nb93() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for bare monoisotopic 93Nb41+."""
    binding = sum(NIST[f"Nb_I{stage}"].value for stage in range(1, 42))
    return bare_nucleus(CD, 92.9063781, 41, binding)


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


def _d3h_global_41() -> list[float]:
    """Global seven-orbit D_3h Thomson minimizer (2+3+6+6+6+6+12 = 41)."""
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
    for sgn in (1.0, -1.0):
        pts += _ring(sgn * 0.8523863, 3, 0.0)
        pts += _ring(sgn * 0.7889333, 3, math.pi / 3.0)
        pts += _ring(sgn * 0.3453086, 3, math.pi / 3.0)
        a_mid = math.radians(20.6703)
        pts += _ring(sgn * 0.4921991, 3, a_mid)
        pts += _ring(sgn * 0.4921991, 3, -a_mid)
    pts += _ring(0.0, 3, 0.0)
    a_eq = math.radians(34.0807)
    pts += _ring(0.0, 3, a_eq)
    pts += _ring(0.0, 3, -a_eq)
    assert len(pts) == 41
    return pair_lengths(pts)


def _c5v_41() -> list[float]:
    h1, h2, h3, h4, h5 = 0.8498100, 0.4716676, -0.0251809, -0.5221587, -0.8978160
    pts = (
        [(0.0, 0.0, 1.0)]
        + _ring(h1, 5, 0.0)
        + _ring(h2, 10, math.pi / 10.0)
        + _ring(h3, 10, 0.0)
        + _ring(h4, 10, math.pi / 10.0)
        + _ring(h5, 5, 0.0)
    )
    assert len(pts) == 41
    return pair_lengths(pts)


def _c4v_41() -> list[float]:
    h1, h2, h3, h4, h5, h6 = 0.8748600, 0.5668030, 0.1669267, -0.2162141, -0.6187070, -0.9257789
    pts = (
        [(0.0, 0.0, 1.0)]
        + _ring(h1, 4, 0.0)
        + _ring(h2, 8, math.pi / 8.0)
        + _ring(h3, 8, 0.0)
        + _ring(h4, 8, math.pi / 8.0)
        + _ring(h5, 8, 0.0)
        + _ring(h6, 4, math.pi / 4.0)
    )
    assert len(pts) == 41
    return pair_lengths(pts)


def _c8v_41() -> list[float]:
    h1, h2, h3, h4, h5 = 0.7702850, 0.3650293, -0.0233237, -0.4144514, -0.8165638
    pts = (
        [(0.0, 0.0, 1.0)]
        + _ring(h1, 8, 0.0)
        + _ring(h2, 8, math.pi / 8.0)
        + _ring(h3, 8, 0.0)
        + _ring(h4, 8, math.pi / 8.0)
        + _ring(h5, 8, 0.0)
    )
    assert len(pts) == 41
    return pair_lengths(pts)


def _c10v_41() -> list[float]:
    h1, h2, h3, h4 = 0.7160591, 0.2246845, -0.2728511, -0.7601818
    pts = (
        [(0.0, 0.0, 1.0)]
        + _ring(h1, 10, 0.0)
        + _ring(h2, 10, math.pi / 10.0)
        + _ring(h3, 10, 0.0)
        + _ring(h4, 10, math.pi / 10.0)
    )
    assert len(pts) == 41
    return pair_lengths(pts)


def _d13h_41() -> list[float]:
    h = 0.6270689
    pts = (
        [(0.0, 0.0, 1.0)]
        + _ring(h, 13, 0.0)
        + _ring(0.0, 13, math.pi / 13.0)
        + _ring(-h, 13, 0.0)
        + [(0.0, 0.0, -1.0)]
    )
    assert len(pts) == 41
    return pair_lengths(pts)


def _c20v_41() -> list[float]:
    h1, h2 = 0.4260813, -0.4651211
    pts = [(0.0, 0.0, 1.0)] + _ring(h1, 20, 0.0) + _ring(h2, 20, math.pi / 20.0)
    assert len(pts) == 41
    return pair_lengths(pts)


def test_nb41_five_firsts_post_apex_tw_descent_and_hs() -> None:
    """Bare 93Nb, five short-distance firsts, TW ell_C post-apex descent, >30 eV r_cl, HS."""
    ratio93, eta93, ha93, ry93 = _nb93()
    assert 41**3 == 68921
    assert_abs_close(ratio93, 169317.17, abs_tol=0.05)
    assert_abs_close(eta93, 0.9999940940, abs_tol=5e-11)
    assert_abs_close(ha93, 27.211226, abs_tol=5e-7)

    # First sub-1.30 pm Bohr radius and first >22 keV nonrelativistic 1s
    a_nb = (A0 * 1e12 / eta93) / 41.0
    assert a_nb < 1.30
    assert_abs_close(a_nb, 1.290684, abs_tol=5e-6)
    b1s_nr = (41**2) * ry93
    assert b1s_nr > 22000.0
    assert_abs_close(b1s_nr, 22871.0351, abs_tol=5e-4)
    assert_abs_close(4.0 / (41.0 * CD.alpha), 13.3694, abs_tol=5e-5)

    # First-order shifts
    d1_c, sp_c = hydrogenic_shifts(ry93, eta93, 41, CD.alpha)
    assert_abs_close(d1_c, 54742.2, abs_tol=0.2)
    assert_abs_close(d1_c / b1s_nr, 2.3935, abs_tol=5e-5)
    assert_abs_close(sp_c, 4561.85, abs_tol=0.1)

    d1_r, sp_r = hydrogenic_shifts(ry93, eta93, 41, CD.alpha**2)
    assert_abs_close(d1_r, 399.473, abs_tol=0.01)
    assert_abs_close(sp_r, 33.2894, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry93, eta93, 41, CD.lambda_q)
    assert_abs_close(d1_q, 1.957e-19, abs_tol=0.002e-19)
    assert_abs_close(sp_q, 1.631e-20, abs_tol=0.002e-20)

    # First post-apex descent of TW ell_C floor (below Z=40 apex) & first >30 eV r_cl floor
    pw_c, lb_c = comparison_lower(b1s_nr, 41, eta93, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 41, eta93, CD.alpha**2)
    _, lb_40 = comparison_lower((40**2) * (HA / 2.0), 40, 1.0, CD.alpha)
    _, lb_41_inf = comparison_lower((41**2) * (HA / 2.0), 41, 1.0, CD.alpha)
    assert lb_41_inf < lb_40  # First post-apex descent!
    assert pw_c < 0.75
    assert_abs_close(pw_c, 0.193470, abs_tol=5e-6)
    assert_abs_close(lb_c, 1205.51, abs_tol=0.02)
    assert lb_r > 30.0
    assert_abs_close(pw_r, 1.4118e-3, abs_tol=5e-7)
    assert_abs_close(lb_r, 32.1623, abs_tol=0.001)

    # First >23 keV Dirac 1s_1/2 and first >1,000,000 cm^-1 2p doublet
    b1 = dirac_binding(CD, 41, eta93, 1, 0.5)
    b2s = dirac_binding(CD, 41, eta93, 2, 0.5)
    b2p = dirac_binding(CD, 41, eta93, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 23000.0
    assert_abs_close(b1, 23407.1393, abs_tol=0.002)
    res_dirac = b1 - NIST["Nb_I41"].value
    assert_abs_close(res_dirac, 18.2893, abs_tol=0.002)
    assert lb_r > res_dirac and lb_c > res_dirac
    assert (b2s - b2p) / CM_TO_EV > 1_000_000.0
    assert_abs_close(b2s - b2p, 135.5696, abs_tol=0.001)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 1093442.4, abs_tol=1.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert_abs_close(ly1 / 1000.0, 17.65703, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 17.52146, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.07022, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.07076, abs_tol=5e-5)

    # Multi-electron Herbst--Salpeter floor (-2.457903 MeV)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - (math.pi * 41.0 * CD.alpha / 2.0) ** 2))
    assert_abs_close(hs_1, -59948.86, abs_tol=0.05)
    assert_abs_close(41 * hs_1 / 1e6, -2.457903, abs_tol=5e-6)


def test_forty_one_charge_polyhedra_d3h_magic_four_rival_recrossings_c20v_and_d39h() -> None:
    """Five-in-a-row magic D_3h, four-rival triple re-crossings, >45% C_20v, |Omega|>0.70 D_39h."""
    d3h_len = _d3h_global_41()
    c5_len = _c5v_41()
    c4_len = _c4v_41()
    c8_len = _c8v_41()
    c10_len = _c10v_41()
    d13_len = _d13h_41()
    c20_len = _c20v_41()
    d39_grp = bipyramid_chords(39)
    assert sum(mult for mult, _ in d39_grp) == 820
    assert_abs_close(coulomb_lengths(d3h_len), 695.91674434, abs_tol=5e-4)

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "D3h_glob": (d3h_len, 16.97358, 1.09926, 0.59728, -222.19905, 55.102),
        "C5v":      (c5_len,  16.98353, 1.09932, 0.56911, -222.19804, 55.063),
        "C4v":      (c4_len,  16.99343, 1.09932, 0.54997, -222.19664, 55.009),
        "C8v":      (c8_len,  17.02900, 1.09947, 0.48576, -222.19657, 54.901),
        "C10v":     (c10_len, 17.10419, 1.09942, 0.44146, -222.20068, 54.694),
        "D13h":     (d13_len, 17.29929, 1.09810, 0.40941, -222.19994, 53.947),
        "C20v":     (c20_len, 18.59145, 1.08344, 0.30008, -222.37518, 50.549),
    }
    for name, (lengths, c_exp, x_exp, d_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 820
        root, energy, curv, short = breathing_lengths(lengths, 41, left=0.80, right=1.30)
        assert_abs_close(coulomb_lengths(lengths) / 41.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.005)
        if name in {"D3h_glob", "C5v", "C4v"}:
            assert short > r_null
        if name == "C20v":
            pen = (r_null - short) / r_null
            assert pen > 0.45  # First >45% non-bipyramid breach!
            assert_abs_close(pen, 0.4502, abs_tol=3e-4)
            assert_abs_close(channel_omega(1.0, short), -0.348942, abs_tol=5e-6)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -7.4097e-3, abs_tol=5e-7)

    # Four-rival triple energy re-crossings of global D_3h against C_5v, C_4v, C_8v, and D_13h
    f_g = lambda x: energy_lengths(x, d3h_len, 41)
    f_5 = lambda x: energy_lengths(x, c5_len, 41)
    f_4 = lambda x: energy_lengths(x, c4_len, 41)
    f_8 = lambda x: energy_lengths(x, c8_len, 41)
    f_10 = lambda x: energy_lengths(x, c10_len, 41)
    f_13 = lambda x: energy_lengths(x, d13_len, 41)
    f_20 = lambda x: energy_lengths(x, c20_len, 41)
    f_39 = lambda x: energy_groups(x, d39_grp, 41)

    assert_abs_close(brent(lambda x: f_g(x) - f_5(x), 0.78, 0.92), 0.85908, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_5(x), 1.15, 1.40), 1.27410, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_5(x), 2.80, 3.60), 3.17961, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_4(x), 0.80, 0.95), 0.88741, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_4(x), 1.20, 1.50), 1.33661, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_4(x), 2.90, 3.80), 3.36179, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_8(x), 0.85, 0.98), 0.92229, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_8(x), 1.15, 1.35), 1.21887, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_8(x), 2.70, 3.40), 3.02212, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_13(x), 1.05, 1.16), 1.11524, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_13(x), 1.16, 1.35), 1.21451, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_13(x), 2.20, 3.00), 2.62367, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_10(x), 2.40, 3.10), 2.74681, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_20(x), 1.50, 2.05), 1.77605, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_39(x), 1.35, 1.85), 1.57935, abs_tol=3e-4)

    # D_39h bipyramid: FIRST |Omega_E| > 0.70 breach, 117 pairs, -34.86% softening
    root_39, e_39, curv_39, short_39 = breathing_groups(d39_grp, 41, left=0.80, right=1.30)
    assert_abs_close(coulomb_groups(d39_grp) / 41.0, 23.72928, abs_tol=5e-5)
    assert_abs_close(root_39, 0.95892, abs_tol=5e-5)
    assert_abs_close(short_39, 0.154322, abs_tol=5e-5)
    assert_abs_close(e_39, -224.62808, abs_tol=5e-5)
    assert_abs_close(curv_39, 35.892, abs_tol=0.005)
    soft = (55.102 - curv_39) / 55.102
    assert soft > 0.34
    assert_abs_close(soft, 0.3486, abs_tol=5e-4)

    d1_39 = 2.0 * math.sin(1.0 * math.pi / 39.0) * root_39
    d2_39 = 2.0 * math.sin(2.0 * math.pi / 39.0) * root_39
    d3_39 = 2.0 * math.sin(3.0 * math.pi / 39.0) * root_39
    d4_39 = 2.0 * math.sin(4.0 * math.pi / 39.0) * root_39
    assert d1_39 < r_null and d2_39 < r_null and d3_39 < r_null < d4_39  # 117 pairs inside!
    assert abs(channel_omega(1.0, d1_39)) > 0.70  # First |Omega_E| > 0.70!
    assert_abs_close((r_null - d1_39) / r_null, 0.7172, abs_tol=3e-4)
    assert_abs_close(channel_omega(1.0, d1_39), -0.705049, abs_tol=5e-6)
    assert_abs_close(float(kappa(channel_beta(1.0, d1_39))), -2.5244e-2, abs_tol=5e-6)
    assert_abs_close(d2_39, 0.307643, abs_tol=5e-6)
    assert_abs_close(channel_omega(1.0, d2_39), -0.334449, abs_tol=5e-6)
    assert_abs_close(d3_39, 0.458968, abs_tol=5e-6)
    assert_abs_close((r_null - d3_39) / r_null, 0.1590, abs_tol=3e-4)
    assert_abs_close(channel_omega(1.0, d3_39), -0.099816, abs_tol=5e-6)
    assert channel_omega(1.0, d4_39) > 0.0


def test_hylleraas_witnesses_first_22kev_nr_and_sub_0075nm_wif_triplet() -> None:
    """Nb XL rational Hylleraas (-1655.530545 Ha), >22 keV I40^nr, and all-three <0.075 nm w/i/f."""
    ratio93, eta93, _, _ = _nb93()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -651.0 / 8.0)
    e3 = scaled(4118131.0 / 4000000.0, 817571.0 / 800000.0, -267107529.0 / 3200000.0)
    e6 = scaled(4792987.0 / 4000000.0, 4523167.0 / 4000000.0, -378898627.0 / 4000000.0)
    assert_abs_close(e1, -1655.472656, abs_tol=5e-7)
    assert_abs_close(e3, -1655.528471, abs_tol=5e-7)
    assert_abs_close(e6, -1655.530545, abs_tol=5e-7)
    i40_inf = (-1681.0 / 2.0 - e6) * HA
    assert i40_inf > 22000.0
    assert_abs_close(i40_inf, 22178.111, abs_tol=0.002)
    mp_mev = (1.0 / ratio93) * 4.8800 * HA * 1000.0
    assert_abs_close(mp_mev, 0.7843, abs_tol=0.0005)
    assert_abs_close(i40_inf * eta93 - mp_mev / 1000.0, 22177.979, abs_tol=0.002)

    crossing_ev = (-1041.182405 - (-1041.438252)) * HA
    assert_abs_close(crossing_ev, 6.962, abs_tol=0.002)
    for excited, e_kev_exp, lam_exp in (
        (-1040.116533, 16.7463, 0.0740),
        (-1041.438252, 16.7103, 0.0742),
        (-1042.965312, 16.6687, 0.0744),
    ):
        e_ev = (excited - e6) * HA
        assert hc / e_ev < 0.075  # FIRST all-three <0.075 nm He-like X-ray triplet!
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=2e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_secular_cliffs_nb8_inversion_hyperfine_stark_van_vleck_and_dispersion() -> None:
    """Pauli ladders, 6 cliffs, bare-to-deep Nb VIII inversion, 93Nb UHF, Stark, >50k K Van Vleck."""
    _, _, ha93, _ = _nb93()
    # n=3 and n=4 cationic 3:2:1:0 Pauli ladders & 0:0:1 selective 1S0 reopenings
    assert_abs_close((-118.99375 - secular_lower(-118.99375, -113.67103, 0.76119)) * ha93, 3.7921, abs_tol=0.002)
    assert_abs_close((-173.09855 - secular_lower(-173.09855, -167.65438, 0.50746)) * ha93, 2.4944, abs_tol=0.002)
    assert_abs_close((-225.08778 - secular_lower(-225.08778, -219.52687, 0.25043)) * ha93, 1.2157, abs_tol=0.002)
    assert_abs_close((-321.41824 - secular_lower(-321.41824, -315.63938, 0.72919)) * ha93, 3.3617, abs_tol=0.002)

    assert_abs_close((-18.44340 - secular_lower(-18.44340, -16.37283, 0.10764)) * ha93, 1.3807, abs_tol=0.002)
    assert_abs_close((-25.66924 - secular_lower(-25.66924, -23.61982, 0.07176)) * ha93, 0.9370, abs_tol=0.002)
    assert_abs_close((-32.20121 - secular_lower(-32.20121, -30.17458, 0.03476)) * ha93, 0.4629, abs_tol=0.002)
    assert_abs_close((-42.76925 - secular_lower(-42.76925, -40.79215, 0.09609)) * ha93, 1.2915, abs_tol=0.002)

    # Six shell and subshell cliffs
    assert_abs_close(NIST["Nb_I40"].value / NIST["Nb_I39"].value, 4.1739, abs_tol=0.001)
    assert_abs_close(NIST["Nb_I32"].value / NIST["Nb_I31"].value, 2.3859, abs_tol=0.001)
    assert_abs_close(NIST["Nb_I24"].value / NIST["Nb_I23"].value, 1.1760, abs_tol=0.001)
    assert_abs_close(NIST["Nb_I14"].value / NIST["Nb_I13"].value, 1.7964, abs_tol=0.001)
    assert_abs_close(NIST["Nb_I12"].value / NIST["Nb_I11"].value, 1.2288, abs_tol=0.001)
    assert_abs_close(NIST["Nb_I6"].value / NIST["Nb_I5"].value, 2.0183, abs_tol=0.001)

    # FIRST BARE-TO-DEEP PAULI-CI 3P0 < 3P1 LEVEL INVERSION IN Se-LIKE Nb VIII (4p^4)
    z_nb8 = 12542.09
    e_1d = 2.6502 / CM_TO_EV
    e_1s_rhf = 6.6116 / CM_TO_EV
    e_1s_ci = 5.3201 / CM_TO_EV
    e_j2 = secular_lower(-0.5 * z_nb8, e_1d, 0.5 * z_nb8**2)
    e_j1 = +0.5 * z_nb8
    e_j0_no = secular_lower(+1.0 * z_nb8, e_1s_rhf, 2.0 * z_nb8**2)
    assert e_j0_no - e_j1 < 0.0  # First bare inversion in Se-like sequence!
    assert_abs_close(e_j0_no - e_j1, -363.6, abs_tol=2.0)
    e_j0_ci = secular_lower(+1.0 * z_nb8, e_1s_ci, 2.0 * z_nb8**2)
    assert e_j0_ci - e_j1 < -1800.0
    assert_abs_close(e_j1 - e_j2, 15142.4, abs_tol=2.0)
    assert_abs_close(e_j0_ci - e_j1, -1893.8, abs_tol=2.0)
    assert_abs_close((e_j1 - e_j2) / (e_j0_ci - e_j1), -8.00, abs_tol=0.05)

    # M1 radiative lifetimes: [Nb XXXVII], [Nb XXXIII], [Nb VII], [Nb XXV]
    assert_abs_close(1e6 / (0.8991e-11 * 859456.83**3), 0.175, abs_tol=0.002)
    assert_abs_close(1e6 / (1.7982e-11 * 772293.95**3), 0.121, abs_tol=0.002)
    assert_abs_close(1e3 / (1.7982e-11 * 19288.30**3), 7.75, abs_tol=0.05)
    assert_abs_close(1e3 / (1.7982e-11 * 167711.80**3), 0.0118, abs_tol=0.0005)

    # 93Nb (I=9/2+, mu=+6.1705 mu_N, Q=-0.32 b) hyperfine prefactors & FIRST >4500 T 4s field
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_c93 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (6.1705 * mu_n / 4.5) / (A0**3) / 1e6
    pref_d93 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (6.1705 * mu_n / 4.5) / (A0**3) / 1e6
    pref_q93 = (CD.hartree_j / CD.h_planck / 1e6) * (-0.32 * 1e-28 / (A0**2))
    assert_abs_close(pref_c93, +1096.032, abs_tol=0.05)
    assert_abs_close(pref_d93, +130.829, abs_tol=0.02)
    assert_abs_close(pref_q93, -75.189, abs_tol=0.02)

    b_nb12 = (2.0 * CD.mu_0 / 3.0) * mu_b * 86.19847 / (A0**3)
    assert b_nb12 > 4500.0  # First >4500 T valence-4s contact field!
    assert_abs_close(b_nb12, 4519.42, abs_tol=0.1)
    assert_abs_close(pref_c93 * 86.19847, +94476.3, abs_tol=1.0)

    # Five-shell UHF sign contrast in neutral 93Nb I: 4d^4 5s ^6D vs 4d^3 5s^2 ^4F
    shells_6d = (+0.05818, -0.48103, +0.31626, -1.90364, +4.02880)
    shells_4f = (+0.00898, -0.45629, +0.22158, -1.57111, +1.61006)
    rho_6d = sum(shells_6d)
    rho_4f = sum(shells_4f)
    assert rho_6d > 0.0 and rho_4f < 0.0
    assert_abs_close(rho_6d, +2.01856, abs_tol=5e-5)
    assert_abs_close(rho_4f, -0.18678, abs_tol=5e-5)
    canc_4f = 1.0 - abs(rho_4f) / sum(abs(x) for x in shells_4f)
    assert_abs_close(canc_4f, 0.9517, abs_tol=5e-4)

    # Madelung exception balance & threshold-crossing Nb-
    assert_abs_close(1.2431 - 0.5129 - 0.5025, +0.2277, abs_tol=1e-4)
    assert_abs_close(-0.5311 + 0.4563 + 0.0764, +0.0016, abs_tol=1e-4)
    assert -0.5311 + 0.4563 + 0.0764 > 0.0

    # Dual six-stage cationic 3p^n & 4p^n Pauli--Stark sign laws (+, -, 0, +, -, 0)
    assert_abs_close((0.0988 - 0.0569) / 3.0, +0.0140, abs_tol=2e-4)
    assert_abs_close((0.0639 - 0.1053) / 3.0, -0.0138, abs_tol=2e-4)
    assert_abs_close((0.0743 - 0.0396) / 3.0, +0.0116, abs_tol=2e-4)
    assert_abs_close((0.0491 - 0.0809) / 3.0, -0.0106, abs_tol=2e-4)
    assert_abs_close((2.1112 - 1.2982) / 3.0, +0.2710, abs_tol=5e-4)
    assert_abs_close((1.5990 - 2.4426) / 3.0, -0.2812, abs_tol=5e-4)
    assert_abs_close((2.2508 - 1.4853) / 3.0, +0.2552, abs_tol=5e-4)
    assert_abs_close((1.9730 - 2.6927) / 3.0, -0.2399, abs_tol=5e-4)

    # FIRST >50,000 K 4c DCB Van Vleck peak in [Nb XXV], London C6, hardness
    hc_kb = CD.h_planck * CD.c_light * 100.0 / CD.k_b
    t_vv_4c = 167711.80 * hc_kb / 4.7385
    assert t_vv_4c > 50000.0
    assert_abs_close(t_vv_4c, 50923.3, abs_tol=2.0)
    assert_abs_close(19288.30 * hc_kb / 4.7385, 5856.6, abs_tol=0.5)

    d_nb1_ha = 24630.10 * CM_TO_EV / HA
    assert_abs_close(0.75 * d_nb1_ha * 98.0**2, 808.3, abs_tol=1.0)
    assert_abs_close((NIST["Nb_I1"].value - NIST["Nb_EA"].value) / 2.0, 2.9207, abs_tol=0.001)

    # Closed-shell Nb5+ and Nb23+ Langevin diamagnetism
    chi_nb5p = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * 17.766 * (A0**2)
    chi_nb23p = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * 1.655 * (A0**2)
    assert_abs_close(chi_nb5p / (4.0 * math.pi) * 1e12, -14.07, abs_tol=0.02)
    assert_abs_close(chi_nb23p / (4.0 * math.pi) * 1e12, -1.31, abs_tol=0.02)


def test_dimers_z5_bcc_metal_reunbinding_and_93nb_intruder_bec_bounds() -> None:
    """Nb2/NbO rotors, z=5 BCC empty-core re-unbinding, and 93Nb Z=C(3)+1 BEC CPTP bounds."""
    _, _, ha93, _ = _nb93()
    m93 = 92.9063781 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m93 / 2.0) * (2.078e-10) ** 2), 0.08404, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m93 * m16o / (m93 + m16o)) * (1.6909e-10) ** 2), 0.43208, abs_tol=5e-5)

    # Re-unbinding of zero-parameter z=5 BCC empty-core metal!
    i12345 = sum(NIST[f"Nb_I{k}"].value for k in range(1, 6))
    assert_abs_close(i12345, 134.3026, abs_tol=0.001)
    rows = {
        1.2045: (1.853, +7.570, 332.42, 14.59),
        1.4050: (2.087, -6.428, 212.43, 11.50),
        2.4441: (3.313, -49.739, 36.44, 4.57),
        2.6438: (3.548, -54.880, 27.95, 3.98),
    }
    for rc, (rs_p, ecoh_p, b_p, ef_p) in rows.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 5, MADELUNG_BCC), 0.8, 6.0)
        energy = empty_core(rs, rc, 5, MADELUNG_BCC)
        ecoh = -i12345 - 5.0 * energy * ha93
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 5, MADELUNG_BCC))
        fermi = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha93
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.01)
        assert_abs_close(modulus, b_p, abs_tol=0.1)
        assert_abs_close(fermi, ef_p, abs_tol=0.02)

    def ecoh_of_rc(rc: float) -> float:
        rs = brent(lambda r: empty_core_prime(r, rc, 5, MADELUNG_BCC), 0.8, 6.0)
        return -i12345 - 5.0 * empty_core(rs, rc, 5, MADELUNG_BCC) * ha93

    rc_crit = brent(ecoh_of_rc, 0.8, 2.0)
    assert rc_crit < 1.4050  # Full core r_c^(36) sits outside r_c^crit -> unbound!
    assert_abs_close(rc_crit, 1.3078, abs_tol=0.002)

    # Observed BCC Nb Fermi sea
    a_m = 3.3004e-10
    vol_at = (a_m**3) / 2.0
    n_e = 5.0 / vol_at
    rho = m93 / vol_at
    rs_obs = (3.0 / (4.0 * math.pi * n_e)) ** (1.0 / 3.0) / A0
    ef_obs = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs_obs**2 * HA
    assert_abs_close(n_e, 2.782e29, abs_tol=0.02e29)
    assert_abs_close(rho, 8582.7, abs_tol=1.5)
    assert_abs_close(rs_obs, 1.796, abs_tol=0.002)
    assert_abs_close(ef_obs, 15.538, abs_tol=0.005)

    # DST nuclear 1g_{9/2} proton intruder Z=C(3)+1=41, 100% boson A+Z=134, and BEC bounds
    assert (3 + 1) * (3 + 2) * (3 + 3) // 3 + 1 == 41
    assert (93 + 41) % 2 == 0
    cg93 = collapse_gravity_bec_bounds(92.9063781, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg93["gamma_decoh_single_s_inv"], 1.9567e-7, abs_tol=5e-10)
    assert_abs_close(cg93["gamma_decoh_noon_s_inv"], 0.19567, abs_tol=5e-4)


@pytest.mark.parametrize("rc", [1.4050, 2.4441, 2.6438])
def test_bcc_z5_zero_param_cores_are_unbound(rc: float) -> None:
    i12345 = sum(NIST[f"Nb_I{k}"].value for k in range(1, 6))
    rs = brent(lambda radius: empty_core_prime(radius, rc, 5, MADELUNG_BCC), 0.8, 6.0)
    ecoh = -i12345 - 5.0 * empty_core(rs, rc, 5, MADELUNG_BCC) * _nb93()[2]
    assert ecoh < 0.0
