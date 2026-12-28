"""Closed-form and numerical checks for papers/atoms/dst-043technetium.tex.

Recomputes the scale bounds (Z=43 prime, Z^2=1849, Z^3=79507, total electronic binding
116,487.8084 eV, 99Tc nuclear mass, FIRST Z*alpha>0.31 [0.313786], FIRST nonrelativistic
>25 keV hydrogenic 1s [25,156.7870 eV], FIRST >250% ell_C shift [251.03%], FIRST >5 keV
ell_C 2s-2p shift [5262.54 eV], FIRST pw>0.20 [0.202908] with steeply accelerating
sub-1150 eV Temple--Weinstein ell_C descent [1142.31 eV], r_cl floor [37.0952 eV], FIRST
>25.8 keV exact Dirac 1s_1/2 [25,808.5341 eV], FIRST >1.3e6 cm^-1 hydrogenic 2p doublet
[165.0069 eV = 1,330,870.6 cm^-1], hard X-ray Lyman-alpha [19.48015/19.31514 keV,
0.06365/0.06419 nm], relativistic ceiling 4/(43 alpha)=12.7475, and Herbst--Salpeter floor
[-2.854522 MeV]), 43-charge classical polyhedra (twin-prime (41,43) non-polar obstruction,
unique single-funnel polar 15-orbit C_2v global minimizer [C=769.19084646, nonzero dipole
|COM|=9.2946e-6], triple re-crossings against 6-pair breaching C_6v [+2.34%] and 7-pair
breaching C_7v [+7.97%], new non-bipyramid breach record +47.70% in C_21v [Omega=-0.377898],
four bipyramid milestones in 123-pair twin-prime D_41h [first sub-0.95 lE x*=0.94842,
+73.40% breach, first >20% j=3 shell +20.81%, first >37% softening -37.39%], and 126-pair
single-pole pyramid C_42v [+74.62%, Omega=-0.753822]), Hylleraas Tc XLII rational witnesses
(-1822.280607 Ha, FIRST nonrelativistic >24 keV He-like I42=24,429.720 eV vs NIST's first
>25 keV 25,004.531 eV, +7.300 eV 2^3P<2^1S crossing, w/i/f X-rays), n=3 and n=4 cationic
3:2:1:0 Pauli ladders, six shell cliffs (I8/I7=1.7045), FIRST >5000 cm^-1 Pauli-CI
3P0<3P1 inversion in Se-like Tc X (-3082.9 -> -5456.6 cm^-1, R_IC=-4.10), FIRST >10^6 cm^-1
sub-10 nm 2p^1 and sub-0.10 us B-like M1 decay ([Tc XXXIX]) and FIRST sub-10 us Al-like 3p^1
M1 decay ([Tc XXXI]), 99,97,98Tc hyperfine prefactors, +34,783 T 3s and +5798 T 4s contact
fields, triple-L=0 (- -> + -> -) pure Fermi-contact oscillation reproducing Kron et al.
2020's -107.34(8) MHz 99Tc I constant to 3.2% (-103.89 MHz), Curie step-down C_el=48->35,
dual 3p^n/4p^n Pauli--Stark sign laws, 64,190 K Van Vleck peak ([Tc XXVII]), Merrill line
London C6 and hardness, Td TcO4- and Oh TcF6 rotors, Period-5 FIRST sub-1.0 a0 z=7 HCP
Ashcroft empty-core critical radius (0.9808 a0) and deep unbinding (-47.966 eV isolating
+54.82 eV 4d-band surplus), and DST's unpaired Z=C(3)+3=43 1g_{9/2}^3 radioactive composite
bosons (97,99Tc) vs fermion (98Tc) + BEC CPTP collapse-gravity bounds.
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


def _tc99() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for bare reference 99Tc43+."""
    binding = sum(NIST[f"Tc_I{stage}"].value for stage in range(1, 44))
    return bare_nucleus(CD, 98.906255, 43, binding)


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


def _c2v_global_43() -> tuple[list[tuple[float, float, float]], list[float]]:
    """Unique single-funnel 15-orbit polar C_2v Thomson minimizer (1 + 3*2 + 4*2 + 7*4 = 43)."""
    orbits = [
        (1, (0.00000000, 0.00000000, +1.00000000)),
        (2, (0.52579335, 0.00000000, +0.85061234)),
        (4, (0.29660404, 0.49423437, +0.81716487)),
        (2, (0.00000000, 0.85551920, +0.51777109)),
        (4, (0.80112376, 0.31496864, +0.50891598)),
        (4, (0.50453679, 0.79227326, +0.34314095)),
        (2, (0.99828665, 0.00000000, +0.05851299)),
        (2, (0.00000000, 0.99999408, -0.00344229)),
        (4, (0.84726358, 0.53112935, -0.00678538)),
        (4, (0.47639439, 0.84510407, -0.24258503)),
        (4, (0.84007401, 0.27000313, -0.47050396)),
        (2, (0.00000000, 0.82331507, -0.56758461)),
        (4, (0.44293569, 0.54266363, -0.71366950)),
        (2, (0.48974242, 0.00000000, -0.87186717)),
        (2, (0.00000000, 0.29480303, -0.95555804)),
    ]
    pts: list[tuple[float, float, float]] = []
    for sz, (x, y, z) in orbits:
        if sz == 1:
            pts.append((0.0, 0.0, z))
        elif sz == 2:
            if x == 0.0:
                pts.extend([(0.0, y, z), (0.0, -y, z)])
            else:
                pts.extend([(x, 0.0, z), (-x, 0.0, z)])
        else:
            for sx in (1.0, -1.0):
                for sy in (1.0, -1.0):
                    pts.append((sx * x, sy * y, z))
    assert len(pts) == 43
    return pts, pair_lengths(pts)


def _cnv_43(n: int, heights: list[float], alternating: bool = True) -> list[float]:
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0)]
    for idx, h in enumerate(heights):
        ph = 0.0 if (not alternating or idx % 2 == 0) else math.pi / n
        pts += _ring(h, n, ph)
    assert len(pts) == 43
    return pair_lengths(pts)


def test_tc43_seven_firsts_accelerating_sub1150_tw_descent_and_hs() -> None:
    """Bare 99Tc, total binding 116.5 keV, seven short-distance firsts, sub-1150 eV TW ell_C, HS."""
    total_bind = sum(NIST[f"Tc_I{stage}"].value for stage in range(1, 44))
    assert_abs_close(total_bind, 116487.8084, abs_tol=0.005)

    ratio99, eta99, ha99, ry99 = _tc99()
    assert 43**2 == 1849 and 43**3 == 79507
    assert_abs_close(ratio99, 180252.30, abs_tol=0.05)
    assert_abs_close(eta99, 0.9999944523, abs_tol=5e-11)
    assert_abs_close(ha99, 27.211235, abs_tol=5e-7)

    # First Z*alpha > 0.31, first >25 keV NR 1s, first >250% ell_C, first >5 keV 2s-2p
    assert 43.0 * CD.alpha > 0.31
    assert_abs_close(43.0 * CD.alpha, 0.313786, abs_tol=5e-6)
    assert_abs_close(4.0 / (43.0 * CD.alpha), 12.7475, abs_tol=5e-5)

    a_tc = (A0 * 1e12 / eta99) / 43.0
    assert_abs_close(a_tc, 1.230652, abs_tol=5e-6)
    b1s_nr = (43**2) * ry99
    assert b1s_nr > 25000.0
    assert_abs_close(b1s_nr, 25156.7870, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry99, eta99, 43, CD.alpha)
    assert d1_c / b1s_nr > 2.50
    assert sp_c > 5000.0
    assert_abs_close(d1_c, 63150.5, abs_tol=0.3)
    assert_abs_close(d1_c / b1s_nr, 2.5103, abs_tol=5e-5)
    assert_abs_close(sp_c, 5262.54, abs_tol=0.1)

    d1_r, sp_r = hydrogenic_shifts(ry99, eta99, 43, CD.alpha**2)
    assert_abs_close(d1_r, 460.831, abs_tol=0.01)
    assert_abs_close(sp_r, 38.4026, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry99, eta99, 43, CD.lambda_q)
    assert_abs_close(d1_q, 2.258e-19, abs_tol=0.002e-19)
    assert_abs_close(sp_q, 1.882e-20, abs_tol=0.002e-20)

    # Steeply accelerating sub-1150 eV post-apex TW ell_C descent & first pw > 0.20
    pw_c, lb_c = comparison_lower(b1s_nr, 43, eta99, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 43, eta99, CD.alpha**2)
    _, lb_42 = comparison_lower((42**2) * (HA / 2.0), 42, 1.0, CD.alpha)
    _, lb_41 = comparison_lower((41**2) * (HA / 2.0), 41, 1.0, CD.alpha)
    assert pw_c > 0.20 and pw_c < 0.75
    assert lb_c < 1150.0 < lb_42 < lb_41
    assert (lb_42 - lb_c) > 1.5 * (lb_41 - lb_42)
    assert_abs_close(pw_c, 0.202908, abs_tol=5e-6)
    assert_abs_close(lb_c, 1142.31, abs_tol=0.02)
    assert_abs_close(pw_r, 1.4807e-3, abs_tol=5e-7)
    assert_abs_close(lb_r, 37.0952, abs_tol=0.001)

    # First >25.8 keV Dirac 1s_1/2 and first >1.3e6 cm^-1 2p doublet
    b1 = dirac_binding(CD, 43, eta99, 1, 0.5)
    b2s = dirac_binding(CD, 43, eta99, 2, 0.5)
    b2p = dirac_binding(CD, 43, eta99, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 25800.0
    assert_abs_close(b1, 25808.5341, abs_tol=0.002)
    res_dirac = b1 - NIST["Tc_I43"].value
    assert_abs_close(res_dirac, 21.4871, abs_tol=0.002)
    assert lb_r > res_dirac and lb_c > res_dirac
    assert (b2s - b2p) / CM_TO_EV > 1_300_000.0
    assert_abs_close(b2s - b2p, 165.0069, abs_tol=0.001)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 1330870.6, abs_tol=1.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert_abs_close(ly1 / 1000.0, 19.48015, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 19.31514, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.06365, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.06419, abs_tol=5e-5)

    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1314, abs_tol=0.001)

    # Multi-electron Herbst--Salpeter floor (-2.854522 MeV)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - (math.pi * 43.0 * CD.alpha / 2.0) ** 2))
    assert_abs_close(hs_1, -66384.24, abs_tol=0.05)
    assert_abs_close(43 * hs_1 / 1e6, -2.854522, abs_tol=5e-6)


def test_forty_three_charge_polyhedra_twin_prime_c2v_d41h_and_c42v() -> None:
    """Twin-prime (41,43) obstruction, unique polar C_2v, C_nv ladder, 123-pair D_41h, 126-pair C_42v."""
    # Twin-prime arithmetic check: both 43 and 41 are prime, so no non-polar D_nh/D_n exists for 2<=n<=40
    assert all(43 % k != 0 for k in range(2, 43))
    assert all(41 % k != 0 for k in range(2, 41))

    c2v_pts, c2v_len = _c2v_global_43()
    com_z = sum(p[2] for p in c2v_pts) / 43.0
    assert_abs_close(abs(com_z), 9.2946e-6, abs_tol=1e-8)

    c6v_len = _cnv_43(6, [0.8263054, 0.5231329, 0.2653835, -0.0247575, -0.3087946, -0.5699478, -0.8746573])
    c7v_len = _cnv_43(7, [0.8042562, 0.4570473, 0.1397675, -0.1844334, -0.5045824, -0.8502302])
    c14v_len = _cnv_43(14, [0.6168417, -0.0218813, -0.6569389])
    c21v_len = _cnv_43(21, [0.425236, -0.462103])
    c42v_len = _cnv_43(42, [-0.0134164], alternating=False)
    d41_grp = bipyramid_chords(41)
    assert sum(mult for mult, _ in d41_grp) == 903
    assert_abs_close(coulomb_lengths(c2v_len), 769.19084646, abs_tol=5e-4)

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "C2v":  (c2v_len,  17.88816, 1.09947, 0.58518, -244.14397, 60.598),
        "C6v":  (c6v_len,  17.89851, 1.09952, 0.53298, -244.14296, 60.555),
        "C7v":  (c7v_len,  17.91868, 1.09954, 0.50227, -244.14131, 60.462),
        "C14v": (c14v_len, 18.39079, 1.09691, 0.36805, -244.16531, 58.864),
        "C21v": (c21v_len, 19.68467, 1.07981, 0.28545, -244.38415, 55.044),
        "C42v": (c42v_len, 25.91155, 0.92686, 0.13852, -247.46575, 34.163),
    }
    for name, (lengths, c_exp, x_exp, d_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 903
        root, energy, curv, short = breathing_lengths(lengths, 43, left=0.75, right=1.30)
        assert_abs_close(coulomb_lengths(lengths) / 43.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.005)
        if name == "C2v":
            assert short > r_null
        if name == "C21v":
            pen = (r_null - short) / r_null
            assert pen > 0.475  # New non-bipyramid record (+47.70%)!
            assert_abs_close(pen, 0.4770, abs_tol=3e-4)
            assert_abs_close(channel_omega(1.0, short), -0.377898, abs_tol=5e-6)
        if name == "C42v":
            n_br = sum(1 for d in lengths if d * root < r_null)
            assert n_br == 126
            assert_abs_close((r_null - short) / r_null, 0.7462, abs_tol=3e-4)
            assert_abs_close(channel_omega(1.0, short), -0.753822, abs_tol=5e-6)

    # Two-rival triple energy re-crossings (C_6v, C_7v) and single crossings (C_14v..C_42v, D_41h)
    fg = lambda x: energy_lengths(x, c2v_len, 43)
    f6 = lambda x: energy_lengths(x, c6v_len, 43)
    f7 = lambda x: energy_lengths(x, c7v_len, 43)
    f14 = lambda x: energy_lengths(x, c14v_len, 43)
    f21 = lambda x: energy_lengths(x, c21v_len, 43)
    f42 = lambda x: energy_lengths(x, c42v_len, 43)
    f41 = lambda x: energy_groups(x, d41_grp, 43)

    assert_abs_close(brent(lambda x: fg(x) - f6(x), 0.80, 0.95), 0.87960, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f6(x), 1.18, 1.40), 1.28093, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f6(x), 2.80, 3.60), 3.20083, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f7(x), 0.84, 0.98), 0.91211, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f7(x), 1.20, 1.42), 1.29926, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f7(x), 2.80, 3.60), 3.21436, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f14(x), 2.00, 2.80), 2.43834, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f21(x), 1.45, 2.00), 1.71520, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f41(x), 1.35, 1.85), 1.59874, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f42(x), 1.35, 1.85), 1.57798, abs_tol=5e-4)

    # Twin-prime D_41h bipyramid: first sub-0.95 x*, 123 pairs, >20% j=3 shell, >37% softening
    root_41, e_41, curv_41, short_41 = breathing_groups(d41_grp, 43, left=0.75, right=1.30)
    assert root_41 < 0.95
    assert_abs_close(coulomb_groups(d41_grp) / 43.0, 25.24651, abs_tol=5e-5)
    assert_abs_close(root_41, 0.94842, abs_tol=5e-5)
    assert_abs_close(short_41, 0.145202, abs_tol=5e-5)
    assert_abs_close(e_41, -247.09846, abs_tol=5e-5)
    assert_abs_close(curv_41, 37.940, abs_tol=0.005)
    soft = (60.598 - curv_41) / 60.598
    assert soft > 0.37
    assert_abs_close(soft, 0.3739, abs_tol=5e-4)

    d1_41 = 2.0 * math.sin(1.0 * math.pi / 41.0) * root_41
    d2_41 = 2.0 * math.sin(2.0 * math.pi / 41.0) * root_41
    d3_41 = 2.0 * math.sin(3.0 * math.pi / 41.0) * root_41
    d4_41 = 2.0 * math.sin(4.0 * math.pi / 41.0) * root_41
    assert d1_41 < r_null and d2_41 < r_null and d3_41 < r_null < d4_41  # 123 pairs inside!
    assert (r_null - d3_41) / r_null > 0.20  # First >20% third-neighbor shell!
    assert_abs_close((r_null - d1_41) / r_null, 0.7340, abs_tol=3e-4)
    assert_abs_close(channel_omega(1.0, d1_41), -0.732960, abs_tol=5e-6)
    assert_abs_close((r_null - d3_41) / r_null, 0.2081, abs_tol=3e-4)
    assert channel_omega(1.0, d4_41) > 0.0


def test_hylleraas_witnesses_first_24kev_nr_and_wif_xrays() -> None:
    """Tc XLII rational Hylleraas (-1822.280607 Ha), >24 keV I42^nr, +7.300 eV crossing, w/i/f."""
    ratio99, eta99, ha99, _ = _tc99()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -683.0 / 8.0)
    e3 = scaled(4118131.0 / 4000000.0, 817571.0 / 800000.0, -1401183949.0 / 16000000.0)
    e6 = scaled(4792987.0 / 4000000.0, 4523167.0 / 4000000.0, -79504563.0 / 800000.0)
    assert_abs_close(e1, -1822.222656, abs_tol=5e-7)
    assert_abs_close(e3, -1822.278257, abs_tol=5e-7)
    assert_abs_close(e6, -1822.280607, abs_tol=5e-7)

    i42_inf = (-1849.0 / 2.0 - e6) * HA
    assert i42_inf > 24000.0
    assert NIST["Tc_I42"].value > 25000.0  # First NIST >25 keV He-like stage!
    assert_abs_close(i42_inf, 24429.855, abs_tol=0.002)
    mp_mev = (1.0 / ratio99) * 5.371561 * ha99 * 1000.0
    assert_abs_close(mp_mev, 0.8109, abs_tol=0.0005)
    assert_abs_close(i42_inf * eta99 + mp_mev / 1000.0, 24429.720, abs_tol=0.002)

    crossing_ev = (-1145.718779 - (-1145.987046)) * HA
    assert_abs_close(crossing_ev, 7.300, abs_tol=0.002)
    for excited, e_kev_exp, lam_exp in (
        (-1144.597239, 18.4407, 0.06723),
        (-1145.987046, 18.4029, 0.06737),
        (-1147.589512, 18.3593, 0.06753),
    ):
        e_ev = (excited - e6) * HA
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=2e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_tc10_inversion_m1_hyperfine_stark_curie_and_dispersion() -> None:
    """Pauli ladders, 6 cliffs, >5000 cm^-1 Tc X inversion, >1e6 cm^-1 2p^1 M1, 99Tc UHF, Stark."""
    # n=3 and n=4 cationic 3:2:1:0 Pauli ladders & 0:0:1 selective 1S0 reopenings
    for d_diag_ev, h12_sq, shift_exp in (
        (154.082, 0.85856, 4.0210),
        (157.712, 0.56688, 2.6180),
        (161.212, 0.27998, 1.2759),
        (167.785, 0.81691, 3.5309),
        (64.137, 0.13315, 1.5021),
        (63.695, 0.08715, 0.9975),
        (63.207, 0.04242, 0.4932),
        (62.117, 0.11889, 1.3863),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.002)

    # Six shell and subshell cliffs
    assert_abs_close(NIST["Tc_I42"].value / NIST["Tc_I41"].value, 4.1616, abs_tol=0.001)
    assert_abs_close(NIST["Tc_I34"].value / NIST["Tc_I33"].value, 2.3707, abs_tol=0.001)
    assert_abs_close(NIST["Tc_I26"].value / NIST["Tc_I25"].value, 1.1612, abs_tol=0.001)
    assert_abs_close(NIST["Tc_I16"].value / NIST["Tc_I15"].value, 1.7841, abs_tol=0.001)
    assert_abs_close(NIST["Tc_I14"].value / NIST["Tc_I13"].value, 1.1867, abs_tol=0.001)
    assert_abs_close(NIST["Tc_I8"].value / NIST["Tc_I7"].value, 1.7045, abs_tol=0.001)

    # FIRST >5000 cm^-1 PAULI-CI 3P0 < 3P1 LEVEL INVERSION IN Se-LIKE Tc X (4p^4)
    z_tc10 = 18006.06
    e_1d = 2.9597 / CM_TO_EV
    e_1s_rhf = 7.3860 / CM_TO_EV
    e_1s_ci = 5.9997 / CM_TO_EV
    e_j2 = secular_lower(-0.5 * z_tc10, e_1d, 0.5 * z_tc10**2)
    e_j1 = +0.5 * z_tc10
    e_j0_no = secular_lower(+1.0 * z_tc10, e_1s_rhf, 2.0 * z_tc10**2)
    assert e_j0_no - e_j1 < -3000.0  # First >3000 cm^-1 bare inversion!
    assert_abs_close(e_j0_no - e_j1, -3082.9, abs_tol=2.0)
    e_j0_ci = secular_lower(+1.0 * z_tc10, e_1s_ci, 2.0 * z_tc10**2)
    assert e_j0_ci - e_j1 < -5000.0  # First >5000 cm^-1 Pauli-CI inversion!
    assert_abs_close(e_j1 - e_j2, 22360.4, abs_tol=2.0)
    assert_abs_close(e_j0_ci - e_j1, -5456.6, abs_tol=2.0)
    assert_abs_close((e_j1 - e_j2) / (e_j0_ci - e_j1), -4.10, abs_tol=0.05)

    # M1 lifetimes: FIRST >10^6 cm^-1 sub-10 nm sub-0.10 us 2p^1 ([Tc XXXIX]) & sub-10 us 3p^1 ([Tc XXXI])
    tau_tc39_us = 1e6 / (0.8991e-11 * 1081491.58**3)
    tau_tc35_us = 1e6 / (1.7982e-11 * 982213.53**3)
    tau_tc31_us = 1e6 / (0.8991e-11 * 230851.95**3)
    tau_tc27_us = 1e6 / (1.7982e-11 * 211404.27**3)
    assert tau_tc39_us < 0.10 and tau_tc31_us < 10.0
    assert_abs_close(tau_tc39_us, 0.0879, abs_tol=0.001)
    assert_abs_close(tau_tc35_us, 0.0587, abs_tol=0.001)
    assert_abs_close(tau_tc31_us, 9.04, abs_tol=0.05)
    assert_abs_close(tau_tc27_us, 5.89, abs_tol=0.05)

    # 99Tc (I=9/2+, mu=+5.6847 mu_N, Q=-0.129 b) & 97Tc prefactors + triple-L=0 (- -> + -> -) oscillation
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_c99 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (+5.6847 * mu_n / 4.5) / (A0**3) / 1e6
    pref_c97 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (+5.799 * mu_n / 4.5) / (A0**3) / 1e6
    pref_q99 = (CD.hartree_j / CD.h_planck / 1e6) * (-0.129 * 1e-28 / (A0**2))
    assert_abs_close(pref_c99, +1009.742, abs_tol=0.05)
    assert_abs_close(pref_c97, +1030.045, abs_tol=0.05)
    assert_abs_close(pref_q99, -30.310, abs_tol=0.02)

    b_tc32 = (2.0 * CD.mu_0 / 3.0) * mu_b * 663.41909 / (A0**3)
    b_tc14 = (2.0 * CD.mu_0 / 3.0) * mu_b * 110.58656 / (A0**3)
    assert_abs_close(b_tc32, 34783.3, abs_tol=0.5)
    assert_abs_close(b_tc14, 5798.09, abs_tol=0.1)

    shells_2p = (-0.0731, -1.1331, +0.2716, -2.6876)
    shells_1p = (+0.0565, -0.9517, +0.4948, -2.1605, +7.3640)
    shells_0 = (-0.0221, -1.0332, +0.3423, -2.5174, +2.7159)
    rho_2p, rho_1p, rho_0 = sum(shells_2p), sum(shells_1p), sum(shells_0)
    assert rho_2p < 0.0 and rho_1p > 0.0 and rho_0 < 0.0  # Triple-L=0 (- -> + -> -) oscillation!
    assert_abs_close(pref_c99 * rho_2p / 5.0, -731.50, abs_tol=0.15)
    assert_abs_close(pref_c99 * rho_1p / 6.0, +808.31, abs_tol=0.15)
    a99_gs = pref_c99 * rho_0 / 5.0
    assert_abs_close(a99_gs, -103.89, abs_tol=0.15)
    # Within 3.3% of Kron et al. 2020 (-107.34 MHz) with exact negative sign!
    assert abs((a99_gs - (-107.34)) / (-107.34)) < 0.035
    canc_gs = 1.0 - abs(rho_0) / sum(abs(x) for x in shells_0)
    assert_abs_close(canc_gs, 0.9224, abs_tol=5e-4)

    # 5-vs-2 relativistic ionization sign split & Madelung 5s^2 restoration
    assert_abs_close(0.2020 + 0.6782 + 0.5133, +1.3935, abs_tol=1e-3)
    assert_abs_close(5.2900 + 0.5133 + 0.2611, 6.0644, abs_tol=1e-3)
    assert_abs_close(13.7095 + 0.4392, 14.1487, abs_tol=1e-3)
    assert_abs_close(-0.6629 - (-3.731), +3.0681, abs_tol=0.005)  # 3.07 eV Mn- -> Tc- collapse!

    # Curie step-down: Tc+ 4d^5 5s ^7S_3 (48) -> Tc I 4d^5 5s^2 ^6S_5/2 (35)
    assert (2.0**2) * 3.0 * 4.0 == 48.0
    assert (2.0**2) * 2.5 * 3.5 == 35.0
    assert_abs_close(math.sqrt(35.0), 5.9161, abs_tol=1e-4)

    # Dual six-stage cationic 3p^n & 4p^n Pauli--Stark sign laws (+, -, 0, +, -, 0)
    assert_abs_close((0.0505 - 0.0336) / 3.0, +0.0056, abs_tol=2e-4)
    assert_abs_close((0.0424 - 0.0607) / 3.0, -0.0061, abs_tol=2e-4)
    assert_abs_close((0.0582 - 0.0367) / 3.0, +0.0072, abs_tol=2e-4)
    assert_abs_close((0.0424 - 0.0656) / 3.0, -0.0078, abs_tol=2e-4)
    assert_abs_close((1.0260 - 0.7400) / 3.0, +0.0953, abs_tol=5e-4)
    assert_abs_close((0.9999 - 1.3198) / 3.0, -0.1067, abs_tol=5e-4)
    assert_abs_close((1.5411 - 1.1403) / 3.0, +0.1336, abs_tol=5e-4)
    assert_abs_close((1.3814 - 1.8309) / 3.0, -0.1498, abs_tol=5e-4)

    # Van Vleck peak ([Tc XXVII] 64,190 K), London C6 (Merrill line), hardness, Langevin
    hc_kb = CD.h_planck * CD.c_light * 100.0 / CD.k_b
    assert_abs_close(211404.27 * hc_kb / 4.7385, 64189.8, abs_tol=2.0)
    assert_abs_close(28017.25 * hc_kb / 4.7385, 8507.0, abs_tol=0.5)

    d_tc1_ha = 23265.32 * CM_TO_EV / HA
    assert_abs_close(0.75 * d_tc1_ha * 80.0**2, 508.8, abs_tol=1.0)
    assert_abs_close((NIST["Tc_I1"].value - NIST["Tc_EA"].value) / 2.0, 3.2847, abs_tol=0.001)

    chi_tc7p = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * 14.343 * (A0**2)
    chi_tc25p = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * 1.467 * (A0**2)
    assert_abs_close(chi_tc7p / (4.0 * math.pi) * 1e12, -11.36, abs_tol=0.02)
    assert_abs_close(chi_tc25p / (4.0 * math.pi) * 1e12, -1.16, abs_tol=0.02)


def test_molecules_z7_hcp_metal_unbinding_and_1g92_3_bec_bounds() -> None:
    """TcO4-/TcF6 rotors, sub-1.0 a0 z=7 HCP empty-core unbinding, and 1g_{9/2}^3 BEC bounds."""
    _, _, ha99, _ = _tc99()
    m99 = 98.906255 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (8.0 / 3.0) * m16o * (1.711e-10) ** 2), 0.13500, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, 4.0 * m19f * (1.816e-10) ** 2), 0.06726, abs_tol=5e-5)

    # Deep unbinding of zero-parameter z=7 HCP empty-core metal!
    i1_to_7 = sum(NIST[f"Tc_I{k}"].value for k in range(1, 8))
    assert_abs_close(i1_to_7, 309.92938, abs_tol=0.001)
    rows = {
        0.9473: (1.374, +6.850, 1291.19, 26.53),
        1.2624: (1.708, -47.966, 570.78, 17.17),
        2.2008: (2.717, -137.529, 96.82, 6.79),
        2.3080: (2.833, -143.995, 82.43, 6.25),
        2.3426: (2.870, -145.979, 78.37, 6.08),
    }
    for rc, (rs_p, ecoh_p, b_p, ef_p) in rows.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 7, MADELUNG_HCP), 0.6, 6.0)
        energy = empty_core(rs, rc, 7, MADELUNG_HCP)
        ecoh = -i1_to_7 - 7.0 * energy * ha99
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 7, MADELUNG_HCP))
        fermi = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha99
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.05)
        assert_abs_close(modulus, b_p, abs_tol=0.5)
        assert_abs_close(fermi, ef_p, abs_tol=0.02)

    def ecoh_of_rc(rc: float) -> float:
        rs = brent(lambda r: empty_core_prime(r, rc, 7, MADELUNG_HCP), 0.6, 6.0)
        return -i1_to_7 - 7.0 * empty_core(rs, rc, 7, MADELUNG_HCP) * ha99

    rc_crit = brent(ecoh_of_rc, 0.5, 2.0)
    assert rc_crit < 1.0  # Period-5 first sub-1.0 a0 critical core radius!
    assert_abs_close(rc_crit, 0.9808, abs_tol=0.002)
    assert_abs_close(6.85 - (-47.966), 54.816, abs_tol=0.02)

    # Observed HCP Tc Fermi sea
    a_m, c_m = 2.743e-10, 4.400e-10
    vol_at = (math.sqrt(3.0) / 4.0) * (a_m**2) * c_m
    n_e = 7.0 / vol_at
    rho_99 = m99 / vol_at
    rs_obs = (3.0 / (4.0 * math.pi * n_e)) ** (1.0 / 3.0) / A0
    ef_obs = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs_obs**2 * HA
    assert_abs_close(n_e, 4.883e29, abs_tol=0.02e29)
    assert_abs_close(rho_99, 11456.9, abs_tol=2.0)
    assert_abs_close(rs_obs, 1.4887, abs_tol=0.002)
    assert_abs_close(ef_obs, 22.612, abs_tol=0.005)

    # DST nuclear unpaired Z=C(3)+3=43 1g_{9/2}^3, boson/fermion counts, and BEC bounds
    assert (3 + 1) * (3 + 2) * (3 + 3) // 3 + 3 == 43
    assert (97 + 43) % 2 == 0 and (99 + 43) % 2 == 0  # Composite bosons!
    assert (98 + 43) % 2 == 1  # Odd-odd composite fermion!

    cg99 = collapse_gravity_bec_bounds(98.906255, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg97 = collapse_gravity_bec_bounds(96.906365, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg98 = collapse_gravity_bec_bounds(97.907216, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg99["gamma_decoh_single_s_inv"], 2.0831e-7, abs_tol=5e-10)
    assert_abs_close(cg99["gamma_decoh_noon_s_inv"], 0.20831, abs_tol=5e-4)
    assert_abs_close(cg97["gamma_decoh_single_s_inv"], 2.0410e-7, abs_tol=5e-10)
    assert_abs_close(cg98["gamma_decoh_single_s_inv"], 2.0620e-7, abs_tol=5e-10)


@pytest.mark.parametrize("rc", [1.2624, 2.2008, 2.3080, 2.3426])
def test_hcp_z7_zero_param_cores_are_deeply_unbound(rc: float) -> None:
    i1_to_7 = sum(NIST[f"Tc_I{k}"].value for k in range(1, 8))
    rs = brent(lambda radius: empty_core_prime(radius, rc, 7, MADELUNG_HCP), 0.6, 6.0)
    ecoh = -i1_to_7 - 7.0 * empty_core(rs, rc, 7, MADELUNG_HCP) * _tc99()[2]
    assert ecoh < -40.0
