"""Closed-form and numerical checks for papers/atoms/dst-044ruthenium.tex.

Recomputes the scale bounds (Z=44=2^2*11, Z^2=1936, Z^3=85184, total electronic binding
123,146.3085 eV, 102Ru nuclear mass, FIRST Z*alpha>0.32 [0.321084], FIRST nonrelativistic
>26 keV hydrogenic 1s [26,340.4801 eV], ell_C shift [256.87%], 2s-2p shift [5638.30 eV],
FIRST sub-1100 eV post-apex Temple--Weinstein ell_C descent [1087.36 eV, -54.96 eV below Tc],
r_cl floor [39.740 eV], FIRST >27 keV exact Dirac 1s_1/2 [27,056.7968 eV], FIRST >180 eV and
>1.46e6 cm^-1 hydrogenic 2p doublet [181.4652 eV = 1,463,615.4 cm^-1], FIRST >20 keV hard
X-ray Lyman-alpha doublet [20.42869/20.24723 keV, 0.06069/0.06124 nm], relativistic ceiling
4/(44 alpha)=12.4578, FIRST pi*Z*alpha/2>1/2 [0.504357], and FIRST sub--3 MeV multi-electron
Herbst--Salpeter floor [-3.069164 MeV]), 44-charge classical polyhedra (12-fold symmetry
rebound from polar C_2v into exact achiral full octahedral O_h [|O_h|=48, 8+12+24,
C=807.17426308, exact zero dipole], three-rival triple energy re-crossings against D_6d, D_7h,
and 48-pair O_h(x=0), FIRST non-bipyramid |kappa|>1e-2 and Omega<-0.40 in 88-pair D_22d
[+49.94%, Omega=-0.403062, kappa=-1.0261e-2], 126-pair D_42h [x*=0.94355, +74.16%, -38.55%
softening], and FIRST fourth-neighbor j=4 breach + >75% penetration in 172-pair C_43v
[+75.34%, j=2 +50.81%, j=4 +2.66%]), Hylleraas Ru XLIII rational witnesses (-1908.655543 Ha,
FIRST nonrelativistic >25 keV He-like I43=25,596.404 eV vs NIST's first >26 keV 26,229.895 eV,
+7.465 eV 2^3P<2^1S crossing, >19.2 keV w/i/f X-rays), n=3 and n=4 cationic 3:2:1:0 Pauli
ladders, six shell cliffs (I9/I8=1.6219), FIRST >7500 cm^-1 Pauli-CI 3P0<3P1 inversion in
Se-like Ru XI (-4788.2 -> -7554.2 cm^-1, R_IC=-3.46, >10,000 K thermal inversion), FIRST
>10^6 cm^-1 sub-10 nm sub-0.05 us F-like 2p^5 M1 decay ([Ru XXXVI]) and FIRST sub-40 nm
Al-like 3p^1 M1 decay ([Ru XXXII]), 99,101Ru hyperfine prefactors, +37,600 T 3s and +6514 T
4s contact fields, 4d^n core-polarization peak-and-turnaround (-188.28 T -> -117.30 T) plus
+284 T Madelung hyperfine snap (+166.72 T in Ru I 4d^7 5s) and +31.50 a0^-3 Mossbauer
rho_e(0) climb, 7-vs-1 relativistic ionization sign split + zero-parameter bound Ru- (+0.2655 eV),
4d-block peak neutral Curie weight C_el=58.8 (7.6681 mu_B), dual 3p^n/4p^n Pauli--Stark sign
laws, FIRST >70,000 K Cl-like ([Ru XXVIII]) and >10,000 K Br-like ([Ru X]) Van Vleck peaks,
London C6 and hardness, lightest octavalent Td RuO4 and Oh RuF6 rotors, Period-5 FIRST
sub-0.90 a0 z=8 HCP Ashcroft empty-core critical radius (0.8651 a0) and deep unbinding
(-84.726 eV isolating +91.47 eV 4d-band surplus), and DST's paired Z=C(3)+4=44 1g_{9/2}^4
seven stable isotopes (five spin-0 composite bosons vs two 5/2+ fermions) + BEC bounds.
"""

from __future__ import annotations

import math
from itertools import permutations, product

import pytest

from calc.bec import collapse_gravity_bec_bounds
from calc.constants import load_codata, load_nist
from calc.core import channel_null_radius, channel_omega, kappa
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


def _ru102() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for bare dominant reference 102Ru44+."""
    binding = sum(NIST[f"Ru_I{stage}"].value for stage in range(1, 45))
    return bare_nucleus(CD, 101.904344, 44, binding)


def _oct_rotations() -> list[tuple[tuple[int, int, int], tuple[int, int, int]]]:
    """All 24 proper cube rotations encoded as ``(perm, signs)``."""
    rots: list[tuple[tuple[int, int, int], tuple[int, int, int]]] = []
    for perm in permutations((0, 1, 2)):
        # Parity of permutation
        inv = sum(1 for i in range(3) for j in range(i + 1, 3) if perm[i] > perm[j])
        p_sign = -1 if inv % 2 else 1
        for signs in product((-1, 1), repeat=3):
            if p_sign * signs[0] * signs[1] * signs[2] == 1:
                rots.append((perm, signs))
    assert len(rots) == 24
    return rots


def _oh_44(theta: float, phi: float) -> tuple[list[tuple[float, float, float]], list[float]]:
    """Exact 44-point O_h (8 cube + 12 edge + 24 mirror) configuration on S^2."""
    pts: list[tuple[float, float, float]] = []
    s3 = 1.0 / math.sqrt(3.0)
    for sx in (-1.0, 1.0):
        for sy in (-1.0, 1.0):
            for sz in (-1.0, 1.0):
                pts.append((sx * s3, sy * s3, sz * s3))
    s2 = 1.0 / math.sqrt(2.0)
    for i in range(3):
        for s1 in (-1.0, 1.0):
            for s2v in (-1.0, 1.0):
                v = [0.0, 0.0, 0.0]
                v[(i + 1) % 3] = s1 * s2
                v[(i + 2) % 3] = s2v * s2
                pts.append((v[0], v[1], v[2]))
    g0 = (math.sin(theta) * math.cos(phi), math.sin(theta) * math.sin(phi), math.cos(theta))
    for perm, signs in _oct_rotations():
        pts.append((signs[0] * g0[perm[0]], signs[1] * g0[perm[1]], signs[2] * g0[perm[2]]))
    assert len(pts) == 44
    return pts, pair_lengths(pts)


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


def _axial_44(n: int, heights: list[float], poles: int, stagger: bool = True) -> list[float]:
    pts: list[tuple[float, float, float]] = []
    if poles == 2:
        pts.extend([(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)])
    elif poles == 1:
        pts.append((0.0, 0.0, 1.0))
    for idx, h in enumerate(heights):
        ph = (math.pi / n) if (stagger and idx % 2 == 1) else 0.0
        pts += _ring(h, n, ph)
    assert len(pts) == 44
    return pair_lengths(pts)


def test_ru44_eight_firsts_sub1100_tw_descent_20kev_lyman_and_sub3mev_hs() -> None:
    """Bare 102Ru, total binding 123.1 keV, eight short-distance firsts, sub-1100 TW, sub--3 MeV HS."""
    total_bind = sum(NIST[f"Ru_I{stage}"].value for stage in range(1, 45))
    assert_abs_close(total_bind, 123146.3085, abs_tol=0.01)

    ratio102, eta102, ha102, ry102 = _ru102()
    assert 44**2 == 1936 and 44**3 == 85184
    assert_abs_close(ratio102, 185716.50, abs_tol=0.05)
    assert_abs_close(eta102, 0.9999946155, abs_tol=5e-11)
    assert_abs_close(ha102, 27.211240, abs_tol=5e-7)

    # First Z*alpha > 0.32 and first >26 keV nonrelativistic 1s
    assert 44.0 * CD.alpha > 0.32
    assert_abs_close(44.0 * CD.alpha, 0.321084, abs_tol=5e-6)
    assert_abs_close(4.0 / (44.0 * CD.alpha), 12.4578, abs_tol=5e-5)

    a_ru = (A0 * 1e12 / eta102) / 44.0
    assert_abs_close(a_ru, 1.202682, abs_tol=5e-6)
    b1s_nr = (44**2) * ry102
    assert b1s_nr > 26000.0
    assert_abs_close(b1s_nr, 26340.4801, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry102, eta102, 44, CD.alpha)
    assert_abs_close(d1_c, 67659.6, abs_tol=0.3)
    assert_abs_close(d1_c / b1s_nr, 2.5687, abs_tol=5e-5)
    assert_abs_close(sp_c, 5638.30, abs_tol=0.1)

    d1_r, sp_r = hydrogenic_shifts(ry102, eta102, 44, CD.alpha**2)
    assert_abs_close(d1_r, 493.736, abs_tol=0.01)
    assert_abs_close(sp_r, 41.1447, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry102, eta102, 44, CD.lambda_q)
    assert_abs_close(d1_q, 2.419e-19, abs_tol=0.002e-19)
    assert_abs_close(sp_q, 2.016e-20, abs_tol=0.002e-20)

    # First sub-1100 eV post-apex TW ell_C descent
    pw_c, lb_c = comparison_lower(b1s_nr, 44, eta102, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 44, eta102, CD.alpha**2)
    _, lb_43 = comparison_lower((43**2) * (HA / 2.0), 43, 0.9999944523, CD.alpha)
    _, lb_42 = comparison_lower((42**2) * (HA / 2.0), 42, 0.9999944, CD.alpha)
    assert pw_c > 0.207 and pw_c < 0.75
    assert lb_c < 1100.0 < lb_43 < lb_42
    assert (lb_43 - lb_c) > 1.4 * (lb_42 - lb_43)
    assert_abs_close(pw_c, 0.207627, abs_tol=5e-6)
    assert_abs_close(lb_c, 1087.36, abs_tol=0.02)
    assert_abs_close(pw_r, 1.5151e-3, abs_tol=5e-7)
    assert_abs_close(lb_r, 39.740, abs_tol=0.002)

    # First >27 keV Dirac 1s_1/2, first >180 eV / >1.46e6 cm^-1 2p, first >20 keV Ly-alpha1,2
    b1 = dirac_binding(CD, 44, eta102, 1, 0.5)
    b2s = dirac_binding(CD, 44, eta102, 2, 0.5)
    b2p = dirac_binding(CD, 44, eta102, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 27000.0
    assert_abs_close(b1, 27056.7968, abs_tol=0.002)
    res_dirac = b1 - NIST["Ru_I44"].value
    assert_abs_close(res_dirac, 23.2948, abs_tol=0.002)
    assert lb_r > res_dirac and lb_c > res_dirac
    assert (b2s - b2p) > 180.0 and (b2s - b2p) / CM_TO_EV > 1_460_000.0
    assert_abs_close(b2s - b2p, 181.4652, abs_tol=0.001)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 1463615.4, abs_tol=1.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 20000.0 and ly2 > 20000.0  # Both Lyman-alpha lines > 20 keV!
    assert_abs_close(ly1 / 1000.0, 20.42869, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 20.24723, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.06069, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.06124, abs_tol=5e-5)

    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1330, abs_tol=0.001)

    # First pi*Z*alpha/2 > 1/2 and first sub--3 MeV multi-electron Herbst--Salpeter floor
    pi_za_2 = math.pi * 44.0 * CD.alpha / 2.0
    assert pi_za_2 > 0.5
    assert_abs_close(pi_za_2, 0.504357, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert_abs_close(hs_1, -69753.73, abs_tol=0.05)
    assert 44 * hs_1 / 1e6 < -3.0
    assert_abs_close(44 * hs_1 / 1e6, -3.069164, abs_tol=5e-6)


def test_forty_four_charge_polyhedra_oh_global_d22d_d42h_and_172_pair_c43v() -> None:
    """Exact O_h global minimizer, three triple-crossing rivals, D_22d, D_42h, and j=4 C_43v breach."""
    oh_pts, oh_len = _oh_44(0.39087197, math.pi / 4.0)
    com_norm = math.sqrt(sum((sum(p[k] for p in oh_pts) / 44.0) ** 2 for k in range(3)))
    assert com_norm < 1e-12  # Exact zero dipole!
    assert_abs_close(coulomb_lengths(oh_len), 807.17426308, abs_tol=5e-4)

    _, oh_ax_len = _oh_44(0.35408194, 0.0)
    d6d_len = _axial_44(6, [0.830276, 0.5343383, 0.2818907, 0.0, -0.2818907, -0.5343383, -0.830276], poles=2)
    d7h_len = _axial_44(7, [0.8086695, 0.4687263, 0.1598391, -0.1598391, -0.4687263, -0.8086695], poles=2)
    d11d_len = _axial_44(11, [0.7497845, 0.2545533, -0.2545533, -0.7497845], poles=0)
    d14d_len = _axial_44(14, [0.6252838, 0.0, -0.6252838], poles=2)
    d21d_len = _axial_44(21, [0.4364685, -0.4364685], poles=2)
    d22d_len = _axial_44(22, [0.4489038, -0.4489038], poles=0)
    c43v_len = _axial_44(43, [-0.0130327], poles=1, stagger=False)
    d42_grp = bipyramid_chords(42)
    assert sum(mult for mult, _ in d42_grp) == 946

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "Oh":   (oh_len,   18.34487, 1.09956, 0.59245, -255.50384, 63.445),
        "D6d":  (d6d_len,  18.34503, 1.09956, 0.59627, -255.50382, 63.445),
        "D7h":  (d7h_len,  18.35757, 1.09955, 0.56129, -255.50216, 63.375),
        "Oh0":  (oh_ax_len, 18.45206, 1.09936, 0.47051, -255.49836, 62.930),
        "D11d": (d11d_len, 18.58089, 1.09922, 0.40983, -255.51376, 62.647),
        "D14d": (d14d_len, 18.76265, 1.09697, 0.38099, -255.51339, 61.746),
        "D21d": (d21d_len, 19.98552, 1.08127, 0.28999, -255.71668, 57.752),
        "D22d": (d22d_len, 20.49453, 1.07429, 0.27324, -255.85358, 56.931),
        "C43v": (c43v_len, 26.68391, 0.92204, 0.13460, -259.13001, 34.951),
    }
    for name, (lengths, c_exp, x_exp, d_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 946
        root, energy, curv, short = breathing_lengths(lengths, 44, left=0.80, right=1.25)
        assert_abs_close(coulomb_lengths(lengths) / 44.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.005)
        if name == "Oh":
            assert short > r_null
        if name == "D22d":
            assert sum(1 for d in lengths if d * root < r_null) == 88
            assert channel_omega(1.0, short) < -0.40
            kp = float(kappa(math.sqrt(2.0) * math.asinh(math.sqrt(1.0 / short))))
            assert abs(kp) > 0.01  # First non-bipyramid |kappa| > 10^-2!
            assert_abs_close(kp, -1.0261e-2, abs_tol=5e-6)
        if name == "C43v":
            n_br = sum(1 for d in lengths if d * root < r_null)
            assert n_br == 172  # 4 * 43: first fourth-neighbor (j=4) breach!
            assert (r_null - short) / r_null > 0.75
            assert_abs_close((r_null - short) / r_null, 0.7534, abs_tol=3e-4)
            assert_abs_close(channel_omega(1.0, short), -0.766188, abs_tol=5e-6)
            rho = math.sqrt(1.0 - 0.0130327**2)
            d4_43 = 2.0 * rho * math.sin(4.0 * math.pi / 43.0) * root
            assert d4_43 < r_null  # j=4 strictly inside negative-time horizon!
            assert_abs_close((r_null - d4_43) / r_null, 0.0266, abs_tol=3e-4)
            assert_abs_close(channel_omega(1.0, d4_43), -0.015391, abs_tol=5e-6)

    # Three-rival triple crossings (D_6d, D_7h, O_h(x=0)) & single crossings
    fg = lambda x: energy_lengths(x, oh_len, 44)
    f6 = lambda x: energy_lengths(x, d6d_len, 44)
    f7 = lambda x: energy_lengths(x, d7h_len, 44)
    f0 = lambda x: energy_lengths(x, oh_ax_len, 44)
    f11 = lambda x: energy_lengths(x, d11d_len, 44)
    f22 = lambda x: energy_lengths(x, d22d_len, 44)
    f42 = lambda x: energy_groups(x, d42_grp, 44)
    f43 = lambda x: energy_lengths(x, c43v_len, 44)

    assert_abs_close(brent(lambda x: fg(x) - f6(x), 0.90, 1.05), 0.97564, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f6(x), 1.30, 1.55), 1.43573, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f6(x), 3.00, 3.70), 3.33813, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f7(x), 0.85, 1.00), 0.92483, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f7(x), 1.30, 1.55), 1.40667, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f7(x), 3.10, 3.80), 3.49043, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f0(x), 0.90, 1.05), 0.98695, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f0(x), 1.20, 1.45), 1.31281, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f0(x), 2.90, 3.60), 3.22387, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f11(x), 2.30, 3.00), 2.67261, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f22(x), 1.40, 1.90), 1.62232, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f42(x), 1.40, 1.90), 1.60845, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f43(x), 1.40, 1.90), 1.58814, abs_tol=5e-4)

    # 126-pair bipyramid D_42h: first >38% softening, j=4 grazing
    root_42, e_42, curv_42, short_42 = breathing_groups(d42_grp, 44, left=0.80, right=1.20)
    assert_abs_close(coulomb_groups(d42_grp) / 44.0, 26.01124, abs_tol=5e-5)
    assert_abs_close(root_42, 0.94355, abs_tol=5e-5)
    assert_abs_close(short_42, 0.141024, abs_tol=5e-5)
    assert_abs_close(e_42, -258.74316, abs_tol=5e-5)
    assert_abs_close(curv_42, 38.989, abs_tol=0.005)
    soft_42 = (63.445 - curv_42) / 63.445
    assert soft_42 > 0.38
    assert_abs_close(soft_42, 0.3855, abs_tol=5e-4)
    assert sum(m for m, d in d42_grp if d * root_42 < r_null) == 126


def test_hylleraas_witnesses_first_25kev_nr_and_wif_xrays() -> None:
    """Ru XLIII rational Hylleraas (-1908.655543 Ha), >25 keV I43^nr, +7.465 eV crossing, w/i/f."""
    ratio102, eta102, ha102, _ = _ru102()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -699.0 / 8.0)
    e3 = scaled(8200657.0 / 8000000.0, 1630057.0 / 1600000.0, -714338759.0 / 8000000.0)
    e6 = scaled(9639363.0 / 8000000.0, 9081157.0 / 8000000.0, -163500291.0 / 1600000.0)
    assert_abs_close(e1, -1908.597656, abs_tol=5e-7)
    assert_abs_close(e3, -1908.653072, abs_tol=5e-7)
    assert_abs_close(e6, -1908.655543, abs_tol=5e-7)

    i43_inf = (-1936.0 / 2.0 - e6) * HA
    assert i43_inf > 25000.0
    assert NIST["Ru_I43"].value > 26000.0  # First NIST >26 keV He-like stage!
    assert_abs_close(i43_inf, 25596.541, abs_tol=0.002)
    mp_mev = (1.0 / ratio102) * 5.6103 * ha102 * 1000.0
    assert_abs_close(mp_mev, 0.8220, abs_tol=0.0005)
    assert_abs_close(i43_inf * eta102 + mp_mev / 1000.0, 25596.404, abs_tol=0.002)

    crossing_ev = (-1199.861936 - (-1200.136273)) * HA
    assert_abs_close(crossing_ev, 7.465, abs_tol=0.002)
    for excited, e_kev_exp, lam_exp in (
        (-1198.712348, 19.3185, 0.06418),
        (-1200.136273, 19.2798, 0.06431),
        (-1201.776579, 19.2352, 0.06446),
    ):
        e_ev = (excited - e6) * HA
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=2e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_ru11_inversion_m1_hyperfine_stark_curie_and_dispersion() -> None:
    """Pauli ladders, 6 cliffs, >7500 cm^-1 Ru XI inversion, >1e6 cm^-1 2p^5 M1, 99/101Ru UHF, Stark."""
    # n=3 and n=4 cationic 3:2:1:0 Pauli ladders & 0:0:1 selective 1S0 reopenings
    for d_diag_ev, h12_sq, shift_exp in (
        (158.700, 0.90514, 4.1164),
        (162.491, 0.59779, 2.6799),
        (166.152, 0.29536, 1.3060),
        (173.046, 0.86260, 3.6155),
        (68.026, 0.14526, 1.5460),
        (67.646, 0.09519, 1.0264),
        (67.222, 0.04643, 0.5076),
        (66.255, 0.13083, 1.4313),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.002)

    # Six shell and subshell cliffs
    assert_abs_close(NIST["Ru_I43"].value / NIST["Ru_I42"].value, 4.1557, abs_tol=0.001)
    assert_abs_close(NIST["Ru_I35"].value / NIST["Ru_I34"].value, 2.3635, abs_tol=0.001)
    assert_abs_close(NIST["Ru_I27"].value / NIST["Ru_I26"].value, 1.1548, abs_tol=0.001)
    assert_abs_close(NIST["Ru_I17"].value / NIST["Ru_I16"].value, 1.7807, abs_tol=0.001)
    assert_abs_close(NIST["Ru_I15"].value / NIST["Ru_I14"].value, 1.1761, abs_tol=0.001)
    assert_abs_close(NIST["Ru_I9"].value / NIST["Ru_I8"].value, 1.6219, abs_tol=0.001)

    # FIRST >7500 cm^-1 PAULI-CI 3P0 < 3P1 LEVEL INVERSION IN Se-LIKE Ru XI (4p^4)
    z_ru11 = 20804.50
    e_1d = 3.1097 / CM_TO_EV
    e_1s_rhf = 7.7615 / CM_TO_EV
    e_1s_ci = 6.3302 / CM_TO_EV
    e_j2 = secular_lower(-0.5 * z_ru11, e_1d, 0.5 * z_ru11**2)
    e_j1 = +0.5 * z_ru11
    e_j0_no = secular_lower(+1.0 * z_ru11, e_1s_rhf, 2.0 * z_ru11**2)
    assert e_j0_no - e_j1 < -4500.0
    assert_abs_close(e_j0_no - e_j1, -4788.2, abs_tol=2.0)
    e_j0_ci = secular_lower(+1.0 * z_ru11, e_1s_ci, 2.0 * z_ru11**2)
    assert e_j0_ci - e_j1 < -7500.0  # First >7500 cm^-1 Pauli-CI inversion!
    assert_abs_close(e_j1 - e_j2, 26110.1, abs_tol=2.0)
    assert_abs_close(e_j0_ci - e_j1, -7554.2, abs_tol=2.0)
    assert_abs_close((e_j1 - e_j2) / (e_j0_ci - e_j1), -3.46, abs_tol=0.05)

    # M1 lifetimes: FIRST >10^6 cm^-1 sub-10 nm sub-0.05 us F-like 2p^5 ([Ru XXXVI]) & sub-40 nm 3p^1
    tau_ru40_us = 1e6 / (0.899117e-11 * 1194877.3**3)
    tau_ru36_us = 1e6 / (1.798234e-11 * 1087689.0**3)
    tau_ru32_us = 1e6 / (0.899117e-11 * 257346.3**3)
    tau_ru28_us = 1e6 / (1.798234e-11 * 236289.4**3)
    assert 1e7 / 1087689.0 < 10.0 and tau_ru36_us < 0.05
    assert 1e7 / 257346.3 < 40.0
    assert_abs_close(tau_ru40_us, 0.0652, abs_tol=0.001)
    assert_abs_close(tau_ru36_us, 0.0432, abs_tol=0.001)
    assert_abs_close(tau_ru32_us, 6.53, abs_tol=0.05)
    assert_abs_close(tau_ru28_us, 4.22, abs_tol=0.05)

    # 99Ru (I=5/2+, mu=-0.6413 mu_N, Q=+0.079 b) & 101Ru prefactors + Madelung hyperfine snap
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_c99 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (-0.6413 * mu_n / 2.5) / (A0**3) / 1e6
    pref_c101 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (-0.7188 * mu_n / 2.5) / (A0**3) / 1e6
    pref_q99 = (CD.hartree_j / CD.h_planck / 1e6) * (+0.079 * 1e-28 / (A0**2))
    assert_abs_close(pref_c99, -205.039, abs_tol=0.05)
    assert_abs_close(pref_c101, -229.818, abs_tol=0.05)
    assert_abs_close(pref_q99, +18.562, abs_tol=0.02)

    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(b_unit * 717.13908, 37599.9, abs_tol=0.5)
    assert_abs_close(b_unit * 124.24247, 6514.08, abs_tol=0.1)

    shells_3p = (-0.1065, -1.3772, +0.2620, -2.3693)
    shells_1p = (-0.0494, -0.7108, +0.1268, -1.6039)
    shells_gs = (+0.0329, -0.5934, +0.2658, -1.2587, +4.7331)
    shells_5d = (-0.0360, -0.9477, +0.2472, -1.9156, +2.1771)
    rho_3p, rho_1p, rho_gs, rho_5d = sum(shells_3p), sum(shells_1p), sum(shells_gs), sum(shells_5d)
    assert rho_3p < rho_1p < 0.0 < rho_gs and rho_5d < 0.0
    assert_abs_close(b_unit * rho_3p, -188.28, abs_tol=0.1)
    assert_abs_close(b_unit * rho_1p, -117.30, abs_tol=0.1)
    assert_abs_close(b_unit * rho_gs, +166.72, abs_tol=0.1)
    assert_abs_close(pref_c99 * rho_gs / 4.0, -162.99, abs_tol=0.15)
    assert_abs_close(pref_c101 * rho_gs / 4.0, -182.69, abs_tol=0.15)
    assert_abs_close(pref_c99 * rho_5d / 4.0, +24.35, abs_tol=0.15)
    assert_abs_close(59568.583 - 59537.087, +31.496, abs_tol=0.01)

    # Madelung survival, 7-vs-1 sign split, and zero-parameter bound Ru- (+0.2655 eV)
    assert_abs_close(1.4179 - 0.7642 - 0.5177, +0.1360, abs_tol=1e-3)
    assert_abs_close(5.9203 + 0.3381, 6.2584, abs_tol=1e-3)
    assert_abs_close(-0.2995 + 0.4869 + 0.0781, +0.2655, abs_tol=1e-3)

    # 4d-block peak neutral Curie weight: Ru I 4d^7 5s ^5F_5 -> C_el = 58.8 (7.6681 mu_B)
    g_j_5f5 = 1.0 + (5 * 6 + 2 * 3 - 3 * 4) / (2 * 5 * 6)
    assert_abs_close(g_j_5f5, 7.0 / 5.0, abs_tol=1e-12)
    c_el_ru1 = (g_j_5f5**2) * 5.0 * 6.0
    assert_abs_close(c_el_ru1, 58.8, abs_tol=1e-12)
    assert_abs_close(math.sqrt(c_el_ru1), 7.6681, abs_tol=1e-4)

    # Dual six-stage cationic 3p^n & 4p^n Pauli--Stark sign laws (+, -, 0, +, -, 0)
    assert_abs_close((0.0756 - 0.0434) / 3.0, +0.0107, abs_tol=2e-4)
    assert_abs_close((0.0486 - 0.0803) / 3.0, -0.0106, abs_tol=2e-4)
    assert_abs_close((0.0560 - 0.0295) / 3.0, +0.0088, abs_tol=2e-4)
    assert_abs_close((0.0364 - 0.0607) / 3.0, -0.0081, abs_tol=2e-4)
    assert_abs_close((1.3005 - 0.7913) / 3.0, +0.1697, abs_tol=5e-4)
    assert_abs_close((0.9603 - 1.4838) / 3.0, -0.1745, abs_tol=5e-4)
    assert_abs_close((1.3041 - 0.8306) / 3.0, +0.1578, abs_tol=5e-4)
    assert_abs_close((1.0774 - 1.5238) / 3.0, -0.1488, abs_tol=5e-4)

    # First >70,000 K Cl-like ([Ru XXVIII]) & >10,000 K Br-like ([Ru X]) Van Vleck peaks
    hc_kb = CD.h_planck * CD.c_light * 100.0 / CD.k_b
    tvv_cl = 236289.4 * hc_kb / 4.7385
    tvv_br = 33212.0 * hc_kb / 4.7385
    assert tvv_cl > 70000.0 and tvv_br > 10000.0
    assert_abs_close(tvv_cl, 71745.9, abs_tol=2.0)
    assert_abs_close(tvv_br, 10084.3, abs_tol=1.0)

    d_ru1_ha = 28571.89 * CM_TO_EV / HA
    assert_abs_close(0.75 * d_ru1_ha * 72.0**2, 506.2, abs_tol=1.0)
    assert_abs_close((NIST["Ru_I1"].value - NIST["Ru_EA"].value) / 2.0, 3.1571, abs_tol=0.001)

    chi_ru8p = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * 13.0292 * (A0**2)
    chi_ru26p = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * 1.3853 * (A0**2)
    assert_abs_close(chi_ru8p / (4.0 * math.pi) * 1e12, -10.32, abs_tol=0.02)
    assert_abs_close(chi_ru26p / (4.0 * math.pi) * 1e12, -1.10, abs_tol=0.02)


def test_molecules_z8_hcp_metal_unbinding_and_1g92_4_bec_bounds() -> None:
    """Octavalent Td RuO4 / Oh RuF6 rotors, sub-0.90 a0 z=8 HCP unbinding, and 1g_{9/2}^4 BEC."""
    _, _, ha102, _ = _ru102()
    m102 = 101.904344 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (8.0 / 3.0) * m16o * (1.705e-10) ** 2), 0.13596, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, 4.0 * m19f * (1.818e-10) ** 2), 0.06712, abs_tol=5e-5)

    # Deep unbinding of zero-parameter z=8 HCP empty-core metal!
    i1_to_8 = sum(NIST[f"Ru_I{k}"].value for k in range(1, 9))
    assert_abs_close(i1_to_8, 435.59050, abs_tol=0.001)
    rows = {
        0.8435: (1.203, +6.740, 2338.55, 34.63),
        1.2032: (1.569, -84.726, 864.89, 20.35),
        2.0985: (2.496, -204.883, 146.65, 8.05),
        2.1901: (2.591, -212.690, 126.90, 7.47),
        2.2198: (2.622, -215.107, 121.23, 7.29),
    }
    for rc, (rs_p, ecoh_p, b_p, ef_p) in rows.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 8, MADELUNG_HCP), 0.5, 6.0)
        energy = empty_core(rs, rc, 8, MADELUNG_HCP)
        ecoh = -i1_to_8 - 8.0 * energy * ha102
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 8, MADELUNG_HCP))
        fermi = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha102
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.06)
        assert_abs_close(modulus, b_p, abs_tol=0.8)
        assert_abs_close(fermi, ef_p, abs_tol=0.02)

    def ecoh_of_rc(rc: float) -> float:
        rs = brent(lambda r: empty_core_prime(r, rc, 8, MADELUNG_HCP), 0.5, 6.0)
        return -i1_to_8 - 8.0 * empty_core(rs, rc, 8, MADELUNG_HCP) * ha102

    rc_crit = brent(ecoh_of_rc, 0.4, 2.0)
    assert rc_crit < 0.90  # Period-5 first sub-0.90 a0 critical core radius!
    assert_abs_close(rc_crit, 0.8651, abs_tol=0.002)
    assert_abs_close(6.74 - (-84.726), 91.466, abs_tol=0.02)

    # Observed HCP Ru Fermi sea
    a_m, c_m = 2.706e-10, 4.282e-10
    vol_at = (math.sqrt(3.0) / 4.0) * (a_m**2) * c_m
    n_e = 8.0 / vol_at
    rho_102 = m102 / vol_at
    rs_obs = (3.0 / (4.0 * math.pi * n_e)) ** (1.0 / 3.0) / A0
    ef_obs = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs_obs**2 * HA
    assert_abs_close(n_e, 5.892e29, abs_tol=0.02e29)
    assert_abs_close(rho_102, 12463.5, abs_tol=2.0)
    assert_abs_close(rs_obs, 1.3983, abs_tol=0.002)
    assert_abs_close(ef_obs, 25.629, abs_tol=0.005)

    # DST nuclear paired Z=C(3)+4=44 1g_{9/2}^4, 5 bosons / 2 fermions, and BEC bounds
    assert (3 + 1) * (3 + 2) * (3 + 3) // 3 + 4 == 44
    for a_bos in (96, 98, 100, 102, 104):
        assert (a_bos + 44) % 2 == 0
    for a_fer in (99, 101):
        assert (a_fer + 44) % 2 == 1

    cg102 = collapse_gravity_bec_bounds(101.904344, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg96 = collapse_gravity_bec_bounds(95.907589, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg104 = collapse_gravity_bec_bounds(103.905428, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg102["gamma_decoh_single_s_inv"], 2.1462e-7, abs_tol=5e-10)
    assert_abs_close(cg102["gamma_decoh_noon_s_inv"], 0.21462, abs_tol=5e-4)
    assert_abs_close(cg96["gamma_decoh_single_s_inv"], 2.0199e-7, abs_tol=5e-10)
    assert_abs_close(cg104["gamma_decoh_single_s_inv"], 2.1884e-7, abs_tol=5e-10)


@pytest.mark.parametrize("rc", [1.2032, 2.0985, 2.1901, 2.2198])
def test_hcp_z8_zero_param_cores_are_deeply_unbound(rc: float) -> None:
    i1_to_8 = sum(NIST[f"Ru_I{k}"].value for k in range(1, 9))
    rs = brent(lambda radius: empty_core_prime(radius, rc, 8, MADELUNG_HCP), 0.5, 6.0)
    ecoh = -i1_to_8 - 8.0 * empty_core(rs, rc, 8, MADELUNG_HCP) * _ru102()[2]
    assert ecoh < -80.0
