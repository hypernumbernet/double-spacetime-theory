"""Closed-form and numerical checks for papers/atoms/dst-039yttrium.tex.

Recomputes the scale bounds (odd Z=39=3*13, Z^2=1521, Z^3=59319, monoisotopic
neutron-magic 89Y nuclear mass, 1.35687 pm Bohr radius, FIRST nonrelativistic
>20 keV hydrogenic 1s [20694.13 eV], FIRST >21 keV Dirac 1s_1/2 [21131.044 eV],
FIRST both <0.08 nm hard X-ray Lyman-alpha [15.93105/15.82069 keV,
0.07783/0.07837 nm], FIRST >110 eV 2p doublet [110.3631 eV = 890139 cm^-1],
47116.4 eV [227.68%] ell_C 1s shift, nonperturbative Temple--Weinstein floors
[1216.670 eV at ell_C, 27.6869 eV at r_cl], relativistic ceiling 4/(39 alpha) = 14.0550,
and FIRST <-2.0 MeV Herbst--Salpeter floor [-2.102262 MeV]), 39-charge classical
polyhedra (three-in-a-row magic D_3h 9-layer global minimizer with FIRST zero-breach
triple energy re-crossing against D_3h(6+9+9+9+6) at x=0.86810, 1.26734, 3.19612,
odd-N non-bipyramid record C_19v [+42.08%, Omega=-0.318572], and 111-pair prime-37
D_37h breach with FIRST >10% third-shell penetration and -32.07% softening),
Hylleraas Y XXXVIII rational witnesses (-1496.780759 Ha, FIRST nonrelativistic >20 keV
He-like I38 = 20035.096 eV, +5.519 eV 2^3P < 2^1S crossing, FIRST all-three >15 keV
w/i/f X-rays), n=3 and n=4 cationic 3:2:1:0 Pauli ladders, six shell cliffs,
Pauli-CI-driven FIRST 3P0 < 3P1 level inversion in Se-like Y VI (-134.8 cm^-1,
R_IC=-71.2 vs obs -125.9 cm^-1), M1 lifetimes, 89Y (I=1/2-, Q=0) hyperfine prefactors,
FIRST >3 kT valence-4s contact field (+3405.99 T in Y10+), 99.33%-cancelled five-shell
89Y I UHF, dual six-stage cationic 3p^n & 4p^n Pauli--Stark sign laws, FIRST >40,000 K
4c DCB Van Vleck peak (41837 K in [Y XXIII]), London C6 and chemical hardness, Y2/YO
rotors, zero-parameter z=3 HCP Ashcroft empty-core metallic alpha-Y, and monoisotopic
composite boson 89Y BEC CPTP collapse-gravity bounds.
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


def _y89() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for bare monoisotopic 89Y39+."""
    binding = sum(NIST[f"Y_I{stage}"].value for stage in range(1, 40))
    return bare_nucleus(CD, 88.9058382, 39, binding)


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


def _d3h_global_39() -> list[float]:
    """Global 9-layer D_3h Thomson minimizer (3+3+6+3+9+3+6+3+3 = 39)."""
    z1, z2, z3, z4 = 0.9303112, 0.7777780, 0.5405636, 0.3231919
    a3 = math.radians(19.6778)
    a0 = math.radians(32.0529)
    pts: list[tuple[float, float, float]] = []
    for sgn in (+1.0, -1.0):
        pts += _ring(sgn * z1, 3, 0.0)
        pts += _ring(sgn * z2, 3, math.pi / 3.0)
        pts += _ring(sgn * z3, 3, +a3) + _ring(sgn * z3, 3, -a3)
        pts += _ring(sgn * z4, 3, math.pi / 3.0)
    pts += _ring(0.0, 3, 0.0) + _ring(0.0, 3, +a0) + _ring(0.0, 3, -a0)
    assert len(pts) == 39
    return pair_lengths(pts)


def _d3h_69996_39() -> list[float]:
    h1, h2 = 0.4699984, 0.8660342
    pts = (
        _ring(0.0, 9, 0.0)
        + _ring(h1, 9, math.pi / 9.0)
        + _ring(-h1, 9, math.pi / 9.0)
        + _ring(h2, 6, 0.0)
        + _ring(-h2, 6, 0.0)
    )
    assert len(pts) == 39
    return pair_lengths(pts)


def _d3h_121512_39() -> list[float]:
    h1 = 0.6804188
    pts = _ring(0.0, 15, 0.0) + _ring(h1, 12, math.pi / 12.0) + _ring(-h1, 12, math.pi / 12.0)
    assert len(pts) == 39
    return pair_lengths(pts)


def _d13h_39() -> list[float]:
    h1 = 0.6530867
    pts = _ring(h1, 13, 0.0) + _ring(0.0, 13, math.pi / 13.0) + _ring(-h1, 13, 0.0)
    assert len(pts) == 39
    return pair_lengths(pts)


def _c19v_39() -> list[float]:
    hp, hm = 0.4269101, -0.4683729
    pts = [(0.0, 0.0, 1.0)] + _ring(hp, 19, 0.0) + _ring(hm, 19, math.pi / 19.0)
    assert len(pts) == 39
    return pair_lengths(pts)


def test_y39_mass_scale_bounds_first_20kev_nr_21kev_dirac_and_2mev_hs() -> None:
    """Bare 89Y, >20 keV B1s^nr, >21 keV Dirac 1s_1/2, <0.08 nm Ly-alpha, TW, <-2.0 MeV HS."""
    ratio89, eta89, ha89, ry89 = _y89()
    assert 39**3 == 59319
    assert_abs_close(ratio89, 162026.61, abs_tol=0.05)
    assert_abs_close(eta89, 0.9999938282, abs_tol=5e-11)
    assert_abs_close(ha89, 27.211218, abs_tol=5e-7)
    assert_abs_close((A0 * 1e12 / eta89) / 39.0, 1.356873, abs_tol=5e-6)

    b1s_nr = (39**2) * ry89
    assert b1s_nr > 20000.0
    assert_abs_close(b1s_nr, 20694.1315, abs_tol=5e-4)
    assert_abs_close(4.0 / (39.0 * CD.alpha), 14.0550, abs_tol=5e-5)

    # First-order ell_C, r_cl, ell_Q shifts
    d1_c, sp_c = hydrogenic_shifts(ry89, eta89, 39, CD.alpha)
    assert_abs_close(d1_c, 47115.6, abs_tol=0.2)
    assert_abs_close(d1_c / b1s_nr, 2.2768, abs_tol=5e-5)
    assert_abs_close(sp_c, 3926.30, abs_tol=0.1)

    d1_r, sp_r = hydrogenic_shifts(ry89, eta89, 39, CD.alpha**2)
    assert_abs_close(d1_r, 343.82, abs_tol=0.01)
    assert_abs_close(sp_r, 28.652, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry89, eta89, 39, CD.lambda_q)
    assert_abs_close(d1_q, 1.685e-19, abs_tol=0.002e-19)
    assert_abs_close(sp_q, 1.404e-20, abs_tol=0.002e-20)

    # Nonperturbative Temple--Weinstein comparison floors strictly exceed Dirac--NIST residual
    pw_c, lb_c = comparison_lower(b1s_nr, 39, eta89, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 39, eta89, CD.alpha**2)
    assert pw_c < 0.75
    assert_abs_close(pw_c, 0.184033, abs_tol=5e-6)
    assert_abs_close(lb_c, 1216.670, abs_tol=0.01)
    assert_abs_close(pw_r, 1.34295e-3, abs_tol=5e-7)
    assert_abs_close(lb_r, 27.6869, abs_tol=0.001)

    # FIRST >21 keV Dirac 1s_1/2, FIRST BOTH <0.08 nm Ly-alpha, FIRST >110 eV 2p doublet
    b1 = dirac_binding(CD, 39, eta89, 1, 0.5)
    b2s = dirac_binding(CD, 39, eta89, 2, 0.5)
    b2p = dirac_binding(CD, 39, eta89, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 21000.0
    assert_abs_close(b1, 21131.0441, abs_tol=0.002)
    res_dirac = b1 - NIST["Y_I39"].value
    assert_abs_close(res_dirac, 15.4561, abs_tol=0.002)
    assert lb_r > res_dirac and lb_c > res_dirac
    assert (b2s - b2p) > 110.0
    assert_abs_close(b2s - b2p, 110.3631, abs_tol=0.001)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 890138.8, abs_tol=1.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert hc / ly1 < 0.08 and hc / ly2 < 0.08
    assert_abs_close(ly1 / 1000.0, 15.93105, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 15.82069, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.07783, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.07837, abs_tol=5e-5)

    # FIRST <-2.0 MeV multi-electron Herbst--Salpeter floor (-2.102262 MeV)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - (math.pi * 39.0 * CD.alpha / 2.0) ** 2))
    assert_abs_close(hs_1, -53904.15, abs_tol=0.05)
    assert 39 * hs_1 / 1e6 < -2.0
    assert_abs_close(39 * hs_1 / 1e6, -2.102262, abs_tol=5e-6)


def test_thirty_nine_charge_polyhedra_d3h_zero_breach_triple_recrossing_c19v_and_d37h() -> None:
    """Magic D_3h zero-breach triple re-crossing, +42.08% C_19v, and -32.07% 111-pair D_37h."""
    d3g_len = _d3h_global_39()
    d69_len = _d3h_69996_39()
    d12_len = _d3h_121512_39()
    d13_len = _d13h_39()
    c19_len = _c19v_39()
    d37_grp = bipyramid_chords(37)
    assert sum(mult for mult, _ in d37_grp) == 741
    assert_abs_close(coulomb_lengths(d3g_len), 626.38900902, abs_tol=5e-5)

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "D3h_glob": (d3g_len, 16.06126, 1.09903, 0.60684, -201.28693, 49.858),
        "D3h_69996": (d69_len, 16.08112, 1.09916, 0.54956, -201.28516, 49.781),
        "D3h_121512": (d12_len, 16.50530, 1.09856, 0.41672, -201.29099, 48.623),
        "D13h": (d13_len, 16.54852, 1.09833, 0.39810, -201.30800, 48.670),
        "C19v": (c19_len, 17.50709, 1.08691, 0.31613, -201.41341, 46.211),
    }
    for name, (lengths, c_exp, x_exp, d_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 741
        root, energy, curv, short = breathing_lengths(lengths, 39, left=0.85, right=1.30)
        assert_abs_close(coulomb_lengths(lengths) / 39.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.005)
        if name in {"D3h_glob", "D3h_69996"}:
            assert short > r_null  # zero negative-time pairs in BOTH!
        if name == "C19v":
            pen = (r_null - short) / r_null
            assert pen > 0.42
            assert_abs_close(pen, 0.4208, abs_tol=3e-4)
            assert_abs_close(channel_omega(1.0, short), -0.318572, abs_tol=5e-6)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -5.9715e-3, abs_tol=5e-7)

    # FIRST ZERO-BREACH TRIPLE ENERGY RE-CROSSING (Global D_3h vs D_3h 6+9+9+9+6)
    f_g = lambda x: energy_lengths(x, d3g_len, 39)
    f_69 = lambda x: energy_lengths(x, d69_len, 39)
    f_12 = lambda x: energy_lengths(x, d12_len, 39)
    f_13 = lambda x: energy_lengths(x, d13_len, 39)
    f_19 = lambda x: energy_lengths(x, c19_len, 39)
    f_37 = lambda x: energy_groups(x, d37_grp, 39)

    assert_abs_close(brent(lambda x: f_g(x) - f_69(x), 0.80, 0.95), 0.86810, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_69(x), 1.15, 1.40), 1.26734, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_69(x), 2.80, 3.60), 3.19612, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_12(x), 2.10, 2.80), 2.42940, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_13(x), 2.00, 2.70), 2.32062, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_19(x), 1.50, 2.20), 1.83664, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_37(x), 1.35, 1.85), 1.55995, abs_tol=3e-4)

    # Prime-37 bipyramid D_37h: 111-pair breach, FIRST >10% j=3 breach, -32.07% softening
    root_37, e_37, curv_37, short_37 = breathing_groups(d37_grp, 39, left=0.80, right=1.30)
    assert_abs_close(coulomb_groups(d37_grp) / 39.0, 22.22911, abs_tol=5e-5)
    assert_abs_close(root_37, 0.97035, abs_tol=5e-5)
    assert_abs_close(short_37, 0.164583, abs_tol=5e-5)
    assert_abs_close(e_37, -203.24991, abs_tol=5e-5)
    assert_abs_close(curv_37, 33.869, abs_tol=0.005)
    soft = (49.858 - curv_37) / 49.858
    assert soft > 0.32
    assert_abs_close(soft, 0.3207, abs_tol=5e-4)

    d1_37 = 2.0 * math.sin(1.0 * math.pi / 37.0) * root_37
    d2_37 = 2.0 * math.sin(2.0 * math.pi / 37.0) * root_37
    d3_37 = 2.0 * math.sin(3.0 * math.pi / 37.0) * root_37
    d4_37 = 2.0 * math.sin(4.0 * math.pi / 37.0) * root_37
    assert d1_37 < r_null and d2_37 < r_null and d3_37 < r_null < d4_37  # 111 pairs inside!
    assert_abs_close(channel_omega(1.0, d1_37), -0.674448, abs_tol=5e-6)
    assert_abs_close(float(kappa(channel_beta(1.0, d1_37))), -2.4427e-2, abs_tol=5e-6)
    assert_abs_close(d2_37, 0.327981, abs_tol=5e-6)
    assert_abs_close(channel_omega(1.0, d2_37), -0.297036, abs_tol=5e-6)
    assert_abs_close(d3_37, 0.489015, abs_tol=5e-6)
    assert (r_null - d3_37) / r_null > 0.10
    assert_abs_close((r_null - d3_37) / r_null, 0.1040, abs_tol=3e-4)
    assert_abs_close(channel_omega(1.0, d3_37), -0.063006, abs_tol=5e-6)
    assert channel_omega(1.0, d4_37) > 0.0


def test_hylleraas_witnesses_first_20kev_nr_and_15kev_xray_triplet() -> None:
    """Y XXXVIII rational Hylleraas (-1496.780759 Ha), >20 keV I38^nr, and >15 keV w/i/f."""
    ratio89, eta89, _, _ = _y89()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -619.0 / 8.0)
    e3 = scaled(4118131.0 / 4000000.0, 817571.0 / 800000.0, -1269891341.0 / 16000000.0)
    e6 = scaled(9624929.0 / 8000000.0, 9073589.0 / 8000000.0, -1446196833.0 / 16000000.0)
    assert_abs_close(e1, -1496.722656, abs_tol=5e-7)
    assert_abs_close(e3, -1496.778408, abs_tol=5e-7)
    assert_abs_close(e6, -1496.780759, abs_tol=5e-7)
    i38_inf = (-1521.0 / 2.0 - e6) * HA
    assert i38_inf > 20000.0
    assert_abs_close(i38_inf, 20035.220, abs_tol=0.002)
    mp_mev = (1.0 / ratio89) * 5.2601 * HA * 1000.0
    assert_abs_close(mp_mev, 0.8834, abs_tol=0.0005)
    assert_abs_close(i38_inf * eta89 - mp_mev / 1000.0, 20035.096, abs_tol=0.002)

    crossing_ev = (-941.683882 - (-941.886715)) * HA
    assert_abs_close(crossing_ev, 5.519, abs_tol=0.002)
    for excited, e_kev_exp, lam_exp in (
        (-940.636504, 15.1335, 0.0819),
        (-941.886715, 15.0994, 0.0821),
        (-943.337807, 15.0599, 0.0823),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 15000.0 and hc / e_ev < 0.083
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=2e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_secular_cliffs_y6_inversion_hyperfine_stark_van_vleck_and_dispersion() -> None:
    """Pauli ladders, 6 cliffs, FIRST 3P0<3P1 Y VI inversion, >3 kT 4s, Stark, >40k K Van Vleck."""
    _, _, ha89, _ = _y89()
    # n=3 and n=4 cationic 3:2:1:0 Pauli ladders & 0:0:1 selective 1S0 reopenings
    assert_abs_close((-104.82246 - secular_lower(-104.82246, -99.81793, 0.68272)) * ha89, 3.6161, abs_tol=0.001)
    assert_abs_close((-152.15112 - secular_lower(-152.15112, -147.04655, 0.45515)) * ha89, 2.3853, abs_tol=0.001)
    assert_abs_close((-197.46558 - secular_lower(-197.46558, -192.26098, 0.22757)) * ha89, 1.1800, abs_tol=0.001)
    assert_abs_close((-280.68814 - secular_lower(-280.68814, -275.28347, 0.68272)) * ha89, 3.3606, abs_tol=0.001)

    assert_abs_close((-14.04030 - secular_lower(-14.04030, -12.25435, 0.08668)) * ha89, 1.2867, abs_tol=0.001)
    assert_abs_close((-19.29223 - secular_lower(-19.29223, -17.54204, 0.05779)) * ha89, 0.8821, abs_tol=0.001)
    assert_abs_close((-23.90759 - secular_lower(-23.90759, -22.19315, 0.02889)) * ha89, 0.4542, abs_tol=0.001)
    assert_abs_close((-30.76703 - secular_lower(-30.76703, -29.12409, 0.08668)) * ha89, 1.3923, abs_tol=0.001)

    # Six shell and subshell cliffs
    assert_abs_close(NIST["Y_I38"].value / NIST["Y_I37"].value, 4.1872, abs_tol=0.001)
    assert_abs_close(NIST["Y_I30"].value / NIST["Y_I29"].value, 2.4023, abs_tol=0.001)
    assert_abs_close(NIST["Y_I22"].value / NIST["Y_I21"].value, 1.1924, abs_tol=0.001)
    assert_abs_close(NIST["Y_I12"].value / NIST["Y_I11"].value, 1.8174, abs_tol=0.001)
    assert_abs_close(NIST["Y_I10"].value / NIST["Y_I9"].value, 1.2751, abs_tol=0.001)
    assert_abs_close(NIST["Y_I4"].value / NIST["Y_I3"].value, 2.9529, abs_tol=0.001)

    # PAULI-CI-DRIVEN FIRST 3P0 < 3P1 LEVEL INVERSION IN Se-LIKE Y VI (4p^4)
    z_y6 = 8205.63
    e_1d = 2.330 / CM_TO_EV
    e_1s_rhf = 5.824 / CM_TO_EV
    e_1s_ci = 4.432 / CM_TO_EV
    e_j2 = secular_lower(-0.5 * z_y6, e_1d, 0.5 * z_y6**2)
    e_j1 = +0.5 * z_y6
    # Without Pauli-CI: NO inversion (+894.7 cm^-1)
    e_j0_no = secular_lower(+1.0 * z_y6, e_1s_rhf, 2.0 * z_y6**2)
    assert e_j0_no - e_j1 > 0.0
    assert_abs_close(e_j0_no - e_j1, 894.7, abs_tol=2.0)
    # With DST 0:0:1 Pauli-CI reopening: INVERTED (-134.8 cm^-1 vs obs -125.9 cm^-1)!
    e_j0_ci = secular_lower(+1.0 * z_y6, e_1s_ci, 2.0 * z_y6**2)
    assert e_j0_ci - e_j1 < 0.0
    assert_abs_close(e_j1 - e_j2, 9592.1, abs_tol=2.0)
    assert_abs_close(e_j0_ci - e_j1, -134.8, abs_tol=2.0)
    assert_abs_close((e_j1 - e_j2) / (e_j0_ci - e_j1), -71.16, abs_tol=0.5)

    # M1 radiative lifetimes: [Y XXXV], [Y XXXI], [Y V], [Y XXIII]
    assert_abs_close(1e6 / (0.8991e-11 * 694890.5**3), 0.331, abs_tol=0.002)
    assert_abs_close(1e6 / (1.7982e-11 * 625899.2**3), 0.227, abs_tol=0.002)
    assert_abs_close(1.0 / (1.7982e-11 * 12468.0**3), 0.0287, abs_tol=0.0005)
    assert_abs_close(1e3 / (1.7982e-11 * 137786.23**3), 0.0213, abs_tol=0.0005)

    # 4c DCB 4d softening ratio (Y I / Y III): 0.7354 vs obs 0.7324 (+0.4%)
    assert_abs_close(440.05 / 598.39, 0.7354, abs_tol=5e-4)
    assert_abs_close(530.35 / 724.15, 0.7324, abs_tol=5e-4)

    # 89Y (I=1/2-, mu=-0.1374154 mu_N, Q=0) hyperfine prefactors & FIRST >3 kT 4s field
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_c89 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (-0.1374154 * mu_n / 0.5) / (A0**3) / 1e6
    pref_d89 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (-0.1374154 * mu_n / 0.5) / (A0**3) / 1e6
    assert_abs_close(pref_c89, -219.675, abs_tol=0.02)
    assert_abs_close(pref_d89, -26.222, abs_tol=0.01)

    b_y10 = (2.0 * CD.mu_0 / 3.0) * mu_b * 64.9622 / (A0**3)
    assert b_y10 > 3000.0
    assert_abs_close(b_y10, 3405.99, abs_tol=0.1)
    assert_abs_close(pref_c89 * 64.9622, -14270.6, abs_tol=0.2)

    # 99.33%-cancelled five-shell UHF in neutral 89Y I
    shells_5 = (+0.01096, -0.09327, +0.05616, -0.48912, +0.50749)
    rho_cp = sum(shells_5)
    assert_abs_close(rho_cp, -0.00778, abs_tol=5e-5)
    canc = 1.0 - abs(rho_cp) / sum(abs(x) for x in shells_5)
    assert_abs_close(canc, 0.9933, abs_tol=5e-4)

    # Dual six-stage cationic 3p^n & 4p^n Pauli--Stark sign laws (+, -, 0, +, -, 0)
    assert_abs_close((0.1195 - 0.0689) / 3.0, +0.0168, abs_tol=2e-4)
    assert_abs_close((0.0777 - 0.1277) / 3.0, -0.0167, abs_tol=2e-4)
    assert_abs_close((0.0911 - 0.0490) / 3.0, +0.0140, abs_tol=2e-4)
    assert_abs_close((0.0609 - 0.0996) / 3.0, -0.0129, abs_tol=2e-4)
    assert_abs_close((3.093 - 1.921) / 3.0, +0.391, abs_tol=2e-3)
    assert_abs_close((2.402 - 3.627) / 3.0, -0.409, abs_tol=2e-3)
    assert_abs_close((3.519 - 2.408) / 3.0, +0.370, abs_tol=2e-3)
    assert_abs_close((3.294 - 4.328) / 3.0, -0.345, abs_tol=2e-3)

    # FIRST >40,000 K 4c DCB Van Vleck peak in [Y XXIII], London C6, hardness
    hc_kb = CD.h_planck * CD.c_light * 100.0 / CD.k_b
    t_vv_4c = 137786.23 * hc_kb / 4.7385
    assert t_vv_4c > 40000.0
    assert_abs_close(t_vv_4c, 41836.8, abs_tol=2.0)
    assert_abs_close(12468.0 * hc_kb / 4.7385, 3785.7, abs_tol=0.5)

    d_y1_ha = 24131.0 * CM_TO_EV / HA
    assert_abs_close(0.75 * d_y1_ha * 162.0**2, 2164.1, abs_tol=1.0)
    assert_abs_close((NIST["Y_I1"].value - NIST["Y_EA"].value) / 2.0, 2.9530, abs_tol=0.001)

    # Closed-shell Y3+ and Y+ (5s^2) Langevin diamagnetism
    chi_y3p = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * 22.935 * (A0**2)
    chi_yp = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * 53.580 * (A0**2)
    assert_abs_close(chi_y3p / (4.0 * math.pi) * 1e12, -18.16, abs_tol=0.02)
    assert_abs_close(chi_yp / (4.0 * math.pi) * 1e12, -42.44, abs_tol=0.02)


def test_dimers_hcp_metal_and_89y_bec_bounds() -> None:
    """Y2/YO rotors, z=3 HCP Ashcroft empty-core alpha-Y, and 89Y BEC CPTP bounds."""
    _, _, ha89, _ = _y89()
    m89 = 88.9058382 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m89 / 2.0) * (2.80e-10) ** 2), 0.04837, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m89 * m16o / (m89 + m16o)) * (1.790e-10) ** 2), 0.38811, abs_tol=5e-5)

    # Zero-parameter z=3 HCP metallic yttrium
    i123 = NIST["Y_I1"].value + NIST["Y_I2"].value + NIST["Y_I3"].value
    rows = {
        1.5963: (2.728, +6.427, 55.47, 6.73),
        1.7082: (2.878, +4.370, 45.35, 6.05),
        2.7609: (4.292, -8.541, 9.91, 2.72),
        3.0611: (4.695, -10.903, 7.03, 2.27),
    }
    for rc, (rs_p, ecoh_p, b_p, ef_p) in rows.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 3, MADELUNG_HCP), 1.5, 6.0)
        energy = empty_core(rs, rc, 3, MADELUNG_HCP)
        ecoh = -i123 - 3.0 * energy * ha89
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 3, MADELUNG_HCP))
        fermi = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha89
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.003)
        assert_abs_close(modulus, b_p, abs_tol=0.03)
        assert_abs_close(fermi, ef_p, abs_tol=0.01)

    # Critical unbinding core radius r_c^crit = 1.9853 a0 lies between r_c^(36) and r_c^(4s)
    def ecoh_of_rc(rc: float) -> float:
        rs = brent(lambda r: empty_core_prime(r, rc, 3, MADELUNG_HCP), 1.5, 6.0)
        return -i123 - 3.0 * empty_core(rs, rc, 3, MADELUNG_HCP) * ha89

    rc_crit = brent(ecoh_of_rc, 1.5, 2.5)
    assert 1.5963 < rc_crit < 2.7609
    assert_abs_close(rc_crit, 1.9853, abs_tol=0.002)

    # Observed HCP alpha-Y Fermi sea
    a_m, c_m = 3.6482e-10, 5.7318e-10
    vol_at = (math.sqrt(3.0) / 4.0) * a_m * a_m * c_m
    n_e = 3.0 / vol_at
    rho = m89 / vol_at
    rs_obs = (3.0 / (4.0 * math.pi * n_e)) ** (1.0 / 3.0) / A0
    ef_obs = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs_obs**2 * HA
    assert_abs_close(c_m / a_m, 1.5711, abs_tol=5e-4)
    assert_abs_close(n_e, 9.082e28, abs_tol=0.01e28)
    assert_abs_close(rho, 4469.2, abs_tol=1.0)
    assert_abs_close(rs_obs, 2.608, abs_tol=0.002)
    assert_abs_close(ef_obs, 7.367, abs_tol=0.005)

    # 89Y monoisotopic composite-boson BEC CPTP collapse-gravity DST bounds
    cg89 = collapse_gravity_bec_bounds(88.9058382, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg89["gamma_decoh_single_s_inv"], 1.8725e-7, abs_tol=5e-10)
    assert_abs_close(cg89["gamma_decoh_noon_s_inv"], 0.18725, abs_tol=5e-4)


@pytest.mark.parametrize("rc", [1.5963, 1.7082])
def test_hcp_metal_minimum_is_bound(rc: float) -> None:
    i123 = NIST["Y_I1"].value + NIST["Y_I2"].value + NIST["Y_I3"].value
    rs = brent(lambda radius: empty_core_prime(radius, rc, 3, MADELUNG_HCP), 1.5, 6.0)
    ecoh = -i123 - 3.0 * empty_core(rs, rc, 3, MADELUNG_HCP) * _y89()[2]
    assert ecoh > 0
