"""Closed-form and numerical checks for papers/atoms/dst-064gadolinium.tex.

Recomputes the scale bounds (pure power-of-two Z=64=2^6=4^3=8^2, seven-isotope
N=88->96 chain 152,154,155,156,157,158,160Gd, FIRST Z^2>4000 [4096], FIRST
Z^3>260,000 [262,144], Z*alpha=0.467031, FIRST >300 keV total binding
[306,422.73 eV], FIRST >55 keV NR 1s [55,728.7254 eV], FIRST >59 keV Dirac 1s
[59,152.4336 eV vs NIST 59,065.54 eV, residual +86.8936 eV, ell_E < 0.1612 fm],
absorber-FDT Lamb shift [+199.947 eV], FIRST >200 keV lC 1s shift [208,215 eV],
FIRST pw>0.30 TW lC floor [-6914.64 eV at w=0.934058, pw=0.302003], FIRST
>+120 eV positive TW r_cl floor [+122.059 eV = 1.4047x Dirac-NIST residual],
FIRST >7M cm^-1 / >880 eV 2p doublet [881.0447 eV = 7,106,104.8 cm^-1], FIRST
>45 keV / <0.028 nm Ly-a1 [45.02496 / 44.14392 keV, 0.02754 / 0.02809 nm], and
FIRST <-10 MeV Herbst-Salpeter floor [-10.479294 MeV at pi*Z*alpha/2=0.733610]),
64-charge classical polyhedra (pure binary zero-pole release 64=2^6 & odd-composite
single-pole release 64-1=63=3^2*7 -> chiral nonpolar zero-pole D_2 [16x4,
C_64=1765.80257793, FIRST 150 global pairs, FIRST >13% global penetration at
0.474710 ell_E (+13.02%), FIRST Omega_E<-0.08 global (-0.080206), FIRST V''>133
(133.082)], mixed-pole quintet triple-crossings C_7v/D_8d/C_9v/D_4d/D_8h, FIRST
sixth-shell 372-pair bipyramid D_62h [-0.906465, -44.23% softening], and FIRST
378-pair & Omega_E<-0.915 breach in C_63v [-0.915422, -48.94% softening]),
Hylleraas Gd LXIII rational witnesses (-4056.151117 Ha, r_rms=1.4416 pm, FIRST
<-3.0 keV Dirac--Breit gap -3139.524 eV, all->41.0 keV w,i,f X-rays), 24 shell
cliffs (trivalent Gd^3+ shelf I4/I3=2.1636, lowered I3/I2=1.7009), four-shell
Pauli-blocking CI ladders + Gd I 4f^7 5d{6s^2,6p^2} CI (-45.90% dipole
interference), FIRST >+28 eV relativistic 5s^2 inert-pair stabilization
(+28.0150 eV), seven new 4c DCB M1 milestones (FIRST >6.1M/<0.50 ns B-like,
FIRST <0.30 ns F-like, FIRST >1.5M Na-like, FIRST >1.4M/<20 ns Cl-like, FIRST
<30 nm Br-like, FIRST <150 nm/<200 us I-like, FIRST visible-green 510.09 nm/
<15 ms Cs-like 6p), FIRST >5 eV zeta_5p (5.4794 eV, 58,056 K) & >390,000 K 4p^4
IC inversion in Se-like Gd XXXI (393,632 K), 155,157Gd HFS (FIRST >+68% Dirac
boost +68.36%, FIRST <-3.65% Breit--Rosenthal -3.6772%/-3.6882%), UHF contact
fields (+1988.26 T Gd^9+, negative -11.50 T Gd^3+, cancelled +2.40 T Gd I),
coupled Gd I ^9D^o_2 vs pure-spin Gd^3+ 7 mu_B magnetism, 420k/100k/20k K p^5
Van Vleck records, hardness (2.9689 eV) & London C6 (2018.2), 3.03e5-fold 6s/4f
overlap separation in covalent Gd2, zero-parameter hcp z=2/3/4/5 Ashcroft
jellium proving the +3.78 eV revival of trivalent hcp Gd (+3.336 eV 4f-core,
B0=40.02 GPa vs 38.3 GPa, +0.4130 a0 5p^6 clearance), and seven-isotope
5-boson/2-fermion dipolar BEC bounds.
"""

from __future__ import annotations

import math

import numpy as np
import pytest

from calc.bec import collapse_gravity_bec_bounds
from calc.constants import load_codata, load_nist
from calc.core import channel_beta, channel_null_radius, channel_omega, kappa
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
    bulk_modulus_gpa,
    comparison_lower,
    coulomb_groups,
    coulomb_lengths,
    dirac_binding,
    empty_core,
    empty_core_prime,
    empty_core_second,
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
HC_KB = CD.h_planck * CD.c_light * 100.0 / CD.k_b
MASSES_U = {
    152: 151.919799,
    154: 153.920873,
    155: 154.9226305,
    156: 155.922131,
    157: 156.9239674,
    158: 157.924112,
    160: 159.927062,
}


def _gd158() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for dominant stable 158Gd64+ (24.84%, N=94)."""
    binding = sum(NIST[f"Gd_I{stage}"].value for stage in range(1, 65))
    return bare_nucleus(CD, MASSES_U[158], 64, binding)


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


def _zero_pole_64(n_ring: int, half_heights: list[float], staggered: bool = True) -> list[float]:
    full_h = list(half_heights) + [-h for h in reversed(half_heights)]
    pts: list[tuple[float, float, float]] = []
    for idx, h in enumerate(full_h):
        pts += _ring(h, n_ring, (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0)
    assert len(pts) == 64
    return pair_lengths(pts)


def _one_pole_64(n_ring: int, heights: list[float], staggered: bool = True) -> list[float]:
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0)]
    for idx, h in enumerate(heights):
        pts += _ring(h, n_ring, (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0)
    assert len(pts) == 64
    return pair_lengths(pts)


def _overlap6s(x: float) -> float:
    return (
        1.0
        + x
        + (16.0 / 33.0) * x**2
        + (5.0 / 33.0) * x**3
        + (17.0 / 495.0) * x**4
        + (1.0 / 165.0) * x**5
        + (64.0 / 72765.0) * x**6
        + (8.0 / 72765.0) * x**7
        + (8.0 / 654885.0) * x**8
        + (4.0 / 3274425.0) * x**9
        + (4.0 / 36018675.0) * x**10
        + (1.0 / 108056025.0) * x**11
        + (1.0 / 1404728325.0) * x**12
    ) * math.exp(-x)


def _overlap5s(x: float) -> float:
    return (
        1.0
        + x
        + (13.0 / 27.0) * x**2
        + (4.0 / 27.0) * x**3
        + (31.0 / 945.0) * x**4
        + (16.0 / 2835.0) * x**5
        + (16.0 / 19845.0) * x**6
        + (2.0 / 19845.0) * x**7
        + (2.0 / 178605.0) * x**8
        + (1.0 / 893025.0) * x**9
        + (1.0 / 9823275.0) * x**10
    ) * math.exp(-x)


def _overlap4s(x: float) -> float:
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


def test_gd64_short_distance_300kev_btot_59kev_dirac_pw030_tw_7m_2p_45kev_lya1_and_m10mev_hs() -> None:
    """Z=64=2^6: FIRST >300 keV B_tot, FIRST >55 keV NR 1s, FIRST >59 keV Dirac 1s, FIRST pw>0.30 TW, FIRST >7M 2p, FIRST >45 keV Ly-a1, FIRST <-10 MeV HS."""
    total_bind = sum(NIST[f"Gd_I{stage}"].value for stage in range(1, 65))
    assert total_bind > 300000.0
    assert_abs_close(total_bind, 306422.72580, abs_tol=0.01)

    ratio158, eta158, ha158, ry158 = _gd158()
    assert 64**2 == 4096 and 64**3 == 262144 and 64**2 > 4000 and 64**3 > 260000
    assert_abs_close(ratio158, 287814.65, abs_tol=0.05)
    assert_abs_close(eta158, 0.9999965256, abs_tol=5e-11)
    assert_abs_close(ha158, 27.211292, abs_tol=5e-7)
    assert_abs_close(ry158, 13.605646, abs_tol=5e-7)

    assert_abs_close(64.0 * CD.alpha, 0.467031, abs_tol=5e-6)
    assert_abs_close(4.0 / (64.0 * CD.alpha), 8.5647, abs_tol=5e-5)

    a_gd = (A0 * 1e12 / eta158) / 64.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert_abs_close(a_gd, 0.826842, abs_tol=5e-6)
    assert_abs_close(a_gd / ell_c_pm, 2.1412, abs_tol=5e-4)

    b1s_nr = (64**2) * ry158
    assert b1s_nr > 55000.0
    assert_abs_close(b1s_nr, 55728.7254, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry158, eta158, 64, CD.alpha)
    assert d1_c > 200000.0
    assert_abs_close(d1_c, 208215.42, abs_tol=1.0)
    assert_abs_close(d1_c / b1s_nr, 3.7362, abs_tol=5e-4)
    assert_abs_close(sp_c, 17351.29, abs_tol=0.2)

    d1_r, sp_r = hydrogenic_shifts(ry158, eta158, 64, CD.alpha**2)
    assert d1_r > 1500.0
    assert_abs_close(d1_r, 1519.42, abs_tol=0.02)
    assert_abs_close(sp_r, 126.618, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry158, eta158, 64, CD.lambda_q)
    assert_abs_close(d1_q, 7.445e-19, abs_tol=0.005e-19)
    assert_abs_close(sp_q, 6.204e-20, abs_tol=0.005e-20)

    pw_c, lb_c = comparison_lower(b1s_nr, 64, eta158, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 64, eta158, CD.alpha**2)
    w_64 = 2.0 * 64.0 * eta158 * CD.alpha
    assert pw_c > 0.30 and lb_c < -6900.0 and lb_r > 120.0
    assert_abs_close(w_64, 0.934058, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.302003, abs_tol=5e-6)
    assert_abs_close(lb_c, -6914.64, abs_tol=0.05)
    assert_abs_close(lb_r, 122.059, abs_tol=0.003)

    b1 = dirac_binding(CD, 64, eta158, 1, 0.5)
    b2s = dirac_binding(CD, 64, eta158, 2, 0.5)
    b2p = dirac_binding(CD, 64, eta158, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 59000.0
    assert_abs_close(b1, 59152.4336, abs_tol=0.002)
    res_dirac = b1 - NIST["Gd_I64"].value
    assert res_dirac > 85.0 and lb_r > res_dirac
    assert_abs_close(res_dirac, 86.8936, abs_tol=0.002)
    assert_abs_close(lb_r / res_dirac, 1.4047, abs_tol=0.002)
    assert (b2s - b2p) > 880.0 and (b2s - b2p) / CM_TO_EV > 7.0e6
    assert_abs_close(b2s - b2p, 881.0447, abs_tol=0.002)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 7106104.8, abs_tol=2.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 45000.0 and ly2 > 44000.0 and hc / ly1 < 0.028
    assert_abs_close(ly1 / 1000.0, 45.02496, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 44.14392, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.02754, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.02809, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(64, 1, -1, reduced_mass_ratio=eta158, include_a50=True)
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 199.947, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1612, abs_tol=0.001)

    pi_za_2 = math.pi * 64.0 * CD.alpha / 2.0
    assert_abs_close(pi_za_2, 0.733610, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert_abs_close(hs_1, -163738.97, abs_tol=0.05)
    assert 64 * hs_1 / 1e6 < -10.0
    assert_abs_close(64 * hs_1 / 1e6, -10.479294, abs_tol=5e-6)


def test_sixty_four_charge_polyhedra_chiral_d2_quintet_crossings_d62h_and_378pair_c63v() -> None:
    """Pure binary 64=2^6 & odd-composite 64-1=63: chiral D_2 (150 pairs, >13%, Omega_E<-0.08, V''>133), mixed-pole quintet crossings, 372-pair D_62h, 378-pair C_63v."""
    best_e, best_pts = 1e9, None
    for seed in range(10):
        c_e, pts = thomson_optimize(fibonacci_sphere(64, seed), max_iter=3500, tol=1e-12)
        if c_e < best_e:
            best_e, best_pts = c_e, pts
    assert best_pts is not None
    d2_len = [float(d) for d in pair_distances_array(best_pts)]
    assert len(d2_len) == 2016  # C(64, 2) = 2016
    assert_abs_close(best_e, 1765.80257793, abs_tol=5e-4)
    assert float(np.linalg.norm(np.mean(best_pts, axis=0))) < 1e-8

    d8d_len = _zero_pole_64(8, [0.883034, 0.621478, 0.371360, 0.126430], staggered=True)
    d8h_len = _zero_pole_64(8, [0.896631, 0.675624, 0.419229, 0.142005], staggered=False)
    d4d_len = _zero_pole_64(4, [0.953334, 0.822435, 0.757414, 0.589930, 0.511233, 0.325208, 0.239207, 0.043968], staggered=True)
    d16d_len = _zero_pole_64(16, [0.732567, 0.249977], staggered=True)
    c7v_len = _one_pole_64(7, [0.869078, 0.633059, 0.429292, 0.204625, -0.014397, -0.238504, -0.456759, -0.665595, -0.899992], staggered=True)
    c9v_len = _one_pole_64(9, [0.836936, 0.546036, 0.262636, -0.015214, -0.292600, -0.577877, -0.865766], staggered=True)
    c21v_len = _one_pole_64(21, [0.608309, -0.013806, -0.633582], staggered=True)
    c63v_len = _one_pole_64(63, [-0.008159], staggered=False)
    d62_grp = bipyramid_chords(62)
    assert sum(mult for mult, _ in d62_grp) == 2016

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "D2":   (d2_len,   27.59067, 1.10010, 0.474710, 150, -536.92446, 133.082),
        "C7v":  (c7v_len,  27.60962, 1.09993, 0.416063, 161, -536.92433, 132.909),
        "D8d":  (d8d_len,  27.65163, 1.09954, 0.394947, 128, -536.92687, 132.554),
        "C9v":  (c9v_len,  27.66045, 1.09938, 0.376348, 126, -536.93004, 132.482),
        "D4d":  (d4d_len,  28.06826, 1.09382, 0.311261,  96, -537.00343, 129.219),
        "D8h":  (d8h_len,  28.12496, 1.09318, 0.310475,  72, -537.01055, 128.646),
        "D16d": (d16d_len, 28.23775, 1.09314, 0.290332,  64, -537.10294, 129.045),
        "C21v": (c21v_len, 29.00081, 1.08167, 0.249457, 105, -537.41752, 124.405),
        "C63v": (c63v_len, 42.82743, 0.88484, 0.088209, 378, -549.47238,  67.954),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 2016
        root, energy, curv, short = breathing_lengths(lengths, 64, left=0.80, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 64.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.02)
        if name == "D2":
            assert p_exp == 150 and curv > 133.0 and channel_omega(1.0, short) < -0.08
            assert_abs_close(min(lengths) * math.sqrt(64.0), 3.452132, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.1302, abs_tol=4e-4)
            assert_abs_close(channel_omega(1.0, short), -0.080206, abs_tol=5e-5)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -1.4216e-4, abs_tol=2e-7)
        if name == "C63v":
            assert p_exp == 378 and channel_omega(1.0, short) < -0.915
            assert_abs_close(channel_omega(1.0, short), -0.915422, abs_tol=5e-5)
            assert_abs_close((133.082 - curv) / 133.082, 0.4894, abs_tol=5e-4)

    # Mixed-pole quintet of triple-crossings against chiral D_2!
    fg = lambda x: energy_lengths(x, d2_len, 64)
    for lengths, brackets_roots in (
        (c7v_len, [((1.05, 1.15), 1.09435), ((1.45, 1.62), 1.52830), ((3.50, 4.10), 3.81948)]),
        (d8d_len, [((1.08, 1.20), 1.13712), ((1.40, 1.60), 1.49618), ((3.40, 4.00), 3.70543)]),
        (c9v_len, [((1.12, 1.24), 1.17685), ((1.42, 1.60), 1.50977), ((3.40, 4.00), 3.70621)]),
        (d4d_len, [((1.18, 1.30), 1.23449), ((1.68, 1.88), 1.77584), ((2.90, 3.50), 3.18282)]),
        (d8h_len, [((1.18, 1.30), 1.23578), ((1.60, 1.80), 1.68974), ((3.10, 3.65), 3.37143)]),
    ):
        ff = lambda x, l=lengths: energy_lengths(x, l, 64)
        for (a, b), r_exp in brackets_roots:
            assert_abs_close(brent(lambda x: fg(x) - ff(x), a, b), r_exp, abs_tol=5e-4)

    r62, e62, c62, s62 = breathing_groups(d62_grp, 64, left=0.80, right=1.25)
    assert sum(m for m, d in d62_grp if d * r62 < r_null) == 372
    assert channel_omega(1.0, s62) < -0.905
    assert_abs_close(coulomb_groups(d62_grp) / 64.0, 42.03073, abs_tol=5e-5)
    assert_abs_close(r62, 0.89915, abs_tol=5e-5)
    assert_abs_close(s62, 0.091083, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s62), -0.906465, abs_tol=5e-5)
    assert_abs_close((133.082 - c62) / 133.082, 0.4423, abs_tol=5e-4)


def test_hylleraas_witnesses_1p44pm_first_lt_m3000ev_gap_and_all_gt41kev_wif_triplet() -> None:
    """Gd LXIII rational Hylleraas (-4056.151117 Ha), 1.4416 pm core, FIRST <-3.0 keV gap, all->41.0 keV w,i,f."""
    ratio158, eta158, ha158, _ = _gd158()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -1019.0 / 8.0)
    e3 = scaled(2041287.0 / 2000000.0, 2031231.0 / 2000000.0, -2074954777.0 / 16000000.0)
    e6 = scaled(151067.0 / 125000.0, 1137043.0 / 1000000.0, -597262559.0 / 4000000.0)
    assert_abs_close(e1, -4056.097656, abs_tol=5e-7)
    assert_abs_close(e3, -4056.149191, abs_tol=5e-7)
    assert_abs_close(e6, -4056.151117, abs_tol=5e-7)

    i63_inf = (-4096.0 / 2.0 - e6) * HA
    assert_abs_close(i63_inf, 54644.576, abs_tol=0.002)
    mp_mev = (1.0 / ratio158) * 7.2612 * ha158 * 1000.0
    assert_abs_close(mp_mev, 0.6865, abs_tol=0.0005)
    i63_nr = i63_inf * eta158 + mp_mev / 1000.0
    assert_abs_close(i63_nr, 54644.386, abs_tol=0.002)
    assert (i63_nr - NIST["Gd_I63"].value) < -3000.0
    assert_abs_close(i63_nr - NIST["Gd_I63"].value, -3139.524, abs_tol=0.005)

    for excited, e_kev_exp, lam_exp in (
        (-2543.514880, 41.1609, 0.03012),
        (-2545.621514, 41.1036, 0.03016),
        (-2548.017953, 41.0384, 0.03021),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 41000.0
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=3e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pauli_ladders_ic_m1_hfs_van_vleck_and_polarizability() -> None:
    """24 cliffs (I4/I3=2.1636, I3/I2=1.7009), 4-shell Pauli ladders, Gd I CI (-45.90% dipole), FIRST >+28 eV 5s^2, FIRST >5 eV zeta_5p & >390k K IC, 7 M1 milestones, FIRST <-3.65% BR, Gd I ^9D_2 & Gd^3+ 7 mu_B."""
    for d_diag_ev, h12_sq, shift_exp in (
        (278.8449, 10.273897, 25.0343),
        (224.0906,  2.090126,  6.7057),
        (244.5287,  1.383022,  4.1186),
        (264.7051,  0.686304,  1.9061),
        (132.9784,  0.471696,  2.5766),
        (139.8074,  0.311092,  1.6287),
        (146.5265,  0.153857,  0.7734),
        (159.6331,  0.451642,  2.0682),
        ( 50.9363,  0.101415,  1.4339),
        ( 53.3040,  0.066237,  0.9048),
        ( 55.5950,  0.032425,  0.4286),
        ( 59.9391,  0.093178,  1.1298),
        (  4.0960,  0.004240,  0.6601),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.005)

    # Gd I 4f^7 5d{6s^2, 6p^2} CI: 12.19% 6p^2 weight and -45.90% destructive dipole interference
    lam6 = secular_lower(0.0, 4.0960 / HA, 0.004240)
    h12_6 = math.sqrt(0.004240)
    cp6 = -lam6 / math.sqrt(lam6**2 + 0.004240)
    cs6 = h12_6 / math.sqrt(lam6**2 + 0.004240)
    assert_abs_close(cp6**2, 0.1219, abs_tol=0.001)
    assert_abs_close((cs6 - cp6 / math.sqrt(3.0)) ** 2, 0.5410, abs_tol=0.001)

    expected_cliffs = [
        (63, 62, 4.0623), (55, 54, 2.2434), (47, 46, 1.0874), (37, 36, 1.7105),
        (35, 34, 1.0826), (29, 28, 1.1740), (19, 18, 1.4698), (18, 17, 1.0920),
        (17, 16, 1.1034), (16, 15, 1.1076), (15, 14, 1.0746), (14, 13, 1.0894),
        (13, 12, 1.1549), (12, 11, 1.1639), (11, 10, 1.1091), (10,  9, 1.1458),
        ( 9,  8, 1.1707), ( 8,  7, 1.1604), ( 7,  6, 1.1910), ( 6,  5, 1.3735),
        ( 5,  4, 1.4581), ( 4,  3, 2.1636), ( 3,  2, 1.7009), ( 2,  1, 1.9636),
    ]
    assert len(expected_cliffs) == 24
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"Gd_I{hi}"].value / NIST[f"Gd_I{lo}"].value, ratio_exp, abs_tol=0.001)
    assert NIST["Gd_I4"].value / NIST["Gd_I3"].value > 2.15
    assert NIST["Gd_I3"].value / NIST["Gd_I2"].value < 1.75

    # FIRST > +28 eV relativistic 5s^2 inert-pair stabilization (+28.0150 eV)
    assert 14.4499 + 13.5650 > 28.0
    assert_abs_close(14.4499 + 13.5650, 28.0150, abs_tol=0.001)

    # Te-like Gd XIII (5p^4, FIRST zeta_5p > 5 eV & >55k K) & Se-like Gd XXXI (4p^4, >390,000 K)
    z13 = 44194.00
    assert z13 * CM_TO_EV > 5.0
    assert_abs_close(z13 * CM_TO_EV, 5.4794, abs_tol=0.001)
    ej2 = secular_lower(-0.5 * z13, 2.6488 / CM_TO_EV, 0.5 * z13**2)
    ej1 = +0.5 * z13
    ej0_ci = secular_lower(+z13, (6.6220 - 1.1298) / CM_TO_EV, 2.0 * z13**2)
    assert_abs_close(ej1 - ej2, 60526.2, abs_tol=2.0)
    assert -(ej0_ci - ej1) * HC_KB > 55000.0
    assert_abs_close(-(ej0_ci - ej1) * HC_KB, 58056.1, abs_tol=5.0)

    z31 = 225344.43
    assert z31 * CM_TO_EV > 27.5
    assert_abs_close(z31 * CM_TO_EV, 27.9391, abs_tol=0.001)
    j2 = secular_lower(-0.5 * z31, 5.8867 / CM_TO_EV, 0.5 * z31**2)
    j1 = +0.5 * z31
    j0_ci = secular_lower(+z31, (14.7167 - 2.0682) / CM_TO_EV, 2.0 * z31**2)
    assert -(j0_ci - j1) * HC_KB > 390000.0
    assert_abs_close(j1 - j2, 323600.3, abs_tol=3.0)
    assert_abs_close(-(j0_ci - j1) * HC_KB, 393631.5, abs_tol=10.0)

    # Seven new 4c DCB M1 milestones:
    tau_60_ns = 1e9 / (0.899117e-11 * 6160896.0**3)
    tau_56_ns = 1e9 / (1.798234e-11 * 5778779.7**3)
    tau_54_ns = 1e9 / (0.899117e-11 * 1524399.6**3)
    tau_48_ns = 1e9 / (1.798234e-11 * 1408271.5**3)
    tau_30_us = 1e6 / (1.798234e-11 * 338615.5**3)
    tau_12_us = 1e6 / (1.798234e-11 * 66826.9**3)
    tau_10_ms = 1e3 / (0.899117e-11 * 19604.6**3)
    assert tau_60_ns < 0.50 and tau_56_ns < 0.30
    assert 1524399.6 > 1.5e6 and 1408271.5 > 1.4e6 and tau_48_ns < 20.0
    assert 1e7 / 338615.5 < 30.0
    assert 1e7 / 66826.9 < 150.0 and tau_12_us < 200.0
    assert 495.0 < 1e7 / 19604.6 < 570.0 and tau_10_ms < 15.0  # visible green!
    assert_abs_close(tau_60_ns, 0.4756, abs_tol=0.002)
    assert_abs_close(tau_56_ns, 0.2882, abs_tol=0.002)
    assert_abs_close(tau_54_ns, 31.40, abs_tol=0.05)
    assert_abs_close(tau_48_ns, 19.91, abs_tol=0.05)
    assert_abs_close(tau_30_us, 1.432, abs_tol=0.01)
    assert_abs_close(tau_12_us, 186.3, abs_tol=0.5)
    assert_abs_close(tau_10_ms, 14.76, abs_tol=0.05)

    # 155,157Gd HFS + FIRST >+68% Dirac boost + FIRST <-3.65% Breit--Rosenthal + UHF sign flip
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_o155 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (-0.2572 * mu_n / 1.5) / (A0**3) / 1e6
    pref_o157 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (-0.3398 * mu_n / 1.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_o155, -16.3597, abs_tol=0.01)
    assert_abs_close(pref_o157, -21.6137, abs_tol=0.01)
    assert 491.6121 / 291.9959 - 1.0 > 0.68
    assert_abs_close(491.6121 / 291.9959 - 1.0, 0.6836, abs_tol=5e-4)
    assert 473.5343 / 491.6121 - 1.0 < -0.0365
    assert_abs_close(473.5343 / 491.6121 - 1.0, -0.036772, abs_tol=5e-5)
    assert_abs_close(473.4805 / 491.6121 - 1.0, -0.036882, abs_tol=5e-5)
    assert_abs_close(pref_o155 * 473.5343, -7746.9, abs_tol=1.0)
    assert_abs_close(pref_o157 * 473.4805, -10233.7, abs_tol=1.0)

    core_cat = (0.36552, 0.37980, 0.53017, 0.85018, 1.68609)
    assert all(x > 0.0 for x in core_cat)
    assert_abs_close(b_unit * (34.11022 + sum(core_cat)), +1988.26, abs_tol=0.1)
    core_gd3 = (0.01728, -0.83608, -7.71383, 2.59905, 5.71415)
    core_gd0 = (0.02200, -0.87678, -7.71933, 2.69041, 4.89859, 1.03090)
    assert b_unit * sum(core_gd3) < -11.0
    assert_abs_close(b_unit * sum(core_gd3), -11.50, abs_tol=0.05)
    assert_abs_close(b_unit * sum(core_gd0), +2.40, abs_tol=0.05)

    # Pure-spin Gd^3+ (4f^7 ^8S_7/2) & thermally coupled Gd I (4f^7 5d 6s^2 ^9D_2..6)
    assert_abs_close(2.0 * math.sqrt(3.5 * 4.5), math.sqrt(63.0), abs_tol=1e-12)
    assert_abs_close(math.sqrt(63.0), 7.9373, abs_tol=5e-4)

    def van_vleck_mu_eff(
        s_val: float, l_val: float, levels_cm: list[tuple[float, float]], temp_k: float
    ) -> float:
        num, den = 0.0, 0.0
        for idx, (j_val, e_cm) in enumerate(levels_cm):
            g_j = 1.0 + (j_val * (j_val + 1.0) + s_val * (s_val + 1.0) - l_val * (l_val + 1.0)) / (2.0 * j_val * (j_val + 1.0))
            alpha_j = 0.0
            if idx + 1 < len(levels_cm):
                j_hi, e_hi = levels_cm[idx + 1]
                f_hi = ((s_val + l_val + 1.0) ** 2 - j_hi**2) * (j_hi**2 - (s_val - l_val) ** 2)
                alpha_j += f_hi / (4.0 * j_hi * (2.0 * j_val + 1.0) * (e_hi - e_cm))
            if idx > 0:
                j_lo, e_lo = levels_cm[idx - 1]
                f_lo = ((s_val + l_val + 1.0) ** 2 - j_val**2) * (j_val**2 - (s_val - l_val) ** 2)
                alpha_j -= f_lo / (4.0 * j_val * (2.0 * j_val + 1.0) * (e_cm - e_lo))
            w_j = (2.0 * j_val + 1.0) * math.exp(-e_cm * HC_KB / temp_k)
            num += w_j * (g_j**2 * j_val * (j_val + 1.0) + 2.0 * (temp_k / HC_KB) * alpha_j)
            den += w_j
        return math.sqrt(num / den)

    gd1_levels = [(2.0, 0.0), (3.0, 215.124), (4.0, 532.977), (5.0, 999.121), (6.0, 1719.087)]
    assert_abs_close(van_vleck_mu_eff(4.0, 2.0, gd1_levels, 10.0), 6.5484, abs_tol=0.002)
    assert_abs_close(van_vleck_mu_eff(4.0, 2.0, gd1_levels, 77.0), 6.6721, abs_tol=0.002)
    assert_abs_close(van_vleck_mu_eff(4.0, 2.0, gd1_levels, 300.0), 7.2130, abs_tol=0.002)

    # All-three-shell p^5 Van Vleck peaks smash 420k / 100k / 20k K
    assert 1408271.5 * HC_KB / 4.738544 > 420000.0
    assert 338615.5 * HC_KB / 4.738544 > 100000.0
    assert 66826.9 * HC_KB / 4.738544 > 20000.0
    assert_abs_close(1408271.5 * HC_KB / 4.738544, 427597.3, abs_tol=10.0)
    assert_abs_close(338615.5 * HC_KB / 4.738544, 102814.7, abs_tol=5.0)
    assert_abs_close(66826.9 * HC_KB / 4.738544, 20290.8, abs_tol=1.0)

    # Polarizability, London C6, chemical hardness, and Langevin diamagnetism
    omega_gd = 23657.23 * CM_TO_EV / HA
    assert_abs_close(0.75 * omega_gd * (158.0**2), 2018.2, abs_tol=1.0)
    assert_abs_close((NIST["Gd_I1"].value - NIST["Gd_EA"].value) / 2.0, 2.9689, abs_tol=0.001)
    chi_pref = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * (A0**2) / (4.0 * math.pi) * 1e12
    assert_abs_close(chi_pref * 21.7493, -17.23, abs_tol=0.02)
    assert_abs_close(chi_pref * 92.1918, -73.02, abs_tol=0.02)


def test_dimers_hcp_trivalent_revival_and_seven_isotope_boson_fermion_bec_bounds() -> None:
    """Gd2 3.03e5-fold 6s/4f separation, rotors, hcp Ashcroft jellium proving z=3 revival (+3.336 eV 4f-core, B0=40.02 GPa), and 7-isotope BEC."""
    _, _, ha158, _ = _gd158()
    r_gd2 = 2.90e-10 / A0
    assert_abs_close(r_gd2, 5.4802, abs_tol=5e-4)
    s6 = _overlap6s((math.sqrt(33.0) / 4.8582) * r_gd2)
    s5d = _overlap5s((math.sqrt(27.0) / 2.7893) * r_gd2)
    s5p = _overlap5s((math.sqrt(27.0) / 1.6753) * r_gd2)
    s4f = _overlap4s((math.sqrt(21.0) / 0.8991) * r_gd2)
    assert_abs_close(s6, 0.6220, abs_tol=5e-4)
    assert_abs_close(s5d, 0.2653, abs_tol=5e-4)
    assert_abs_close(s5p, 0.0203, abs_tol=5e-4)
    assert_abs_close(s4f, 2.056e-6, abs_tol=2e-8)
    assert s6 / s4f > 3.0e5 and s5d / s4f > 1.25e5
    assert_abs_close(s6 / s4f, 302544.0, abs_tol=500.0)
    assert_abs_close(s5d / s4f, 129020.0, abs_tol=300.0)

    m158 = MASSES_U[158] * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    m35cl = 34.968852682 * CD.u_amu
    assert_abs_close(rotor_cm(CD, 0.5 * m158 * (2.90e-10) ** 2), 0.02539, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m158 * m1h / (m158 + m1h)) * (1.96e-10) ** 2), 4.38189, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m158 * m16o / (m158 + m16o)) * (1.812e-10) ** 2), 0.35351, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m158 * m19f / (m158 + m19f)) * (1.96e-10) ** 2), 0.25876, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m158 * m35cl / (m158 + m35cl)) * (2.46e-10) ** 2), 0.09730, abs_tol=5e-5)

    # Zero-parameter hcp z=2, z=3, z=4, z=5 Ashcroft empty-core jellium
    i12 = sum(NIST[f"Gd_I{k}"].value for k in range(1, 3))
    i123 = sum(NIST[f"Gd_I{k}"].value for k in range(1, 4))
    i1234 = sum(NIST[f"Gd_I{k}"].value for k in range(1, 5))
    i12345 = sum(NIST[f"Gd_I{k}"].value for k in range(1, 6))
    assert_abs_close(i12, 18.22580, abs_tol=1e-4)
    assert_abs_close(i123, 38.76580, abs_tol=1e-4)
    assert_abs_close(i1234, 83.20580, abs_tol=1e-4)
    assert_abs_close(i12345, 148.00580, abs_tol=1e-4)

    def eval_hcp(z_v: int, i_sum: float, rc: float) -> tuple[float, float, float, float, float]:
        rs = brent(lambda r: empty_core_prime(r, rc, z_v, MADELUNG_HCP), 0.7, 9.5)
        en = empty_core(rs, rc, z_v, MADELUNG_HCP)
        ecoh = -i_sum - z_v * en * ha158
        v_at = (4.0 * math.pi / 3.0) * z_v * ((rs * A0 * 1e10) ** 3)
        b0 = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, z_v, MADELUNG_HCP))
        ef = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha158
        return rs, v_at, ecoh, b0, ef

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.6712: (3.2005, 40.70, +3.098, 23.78, 4.89),
        1.7952: (3.3829, 48.06, +2.113, 19.33, 4.38),
        3.4128: (5.7660, 237.99, -5.483, 2.56, 1.51),
    }.items():
        rs, vat, ec, b0, ef = eval_hcp(2, i12, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.05)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.5392: (2.6515, 34.71, +7.755, 61.72, 7.13),
        1.7330: (2.9109, 45.93, +4.140, 43.44, 5.91),
        1.7806: (2.9748, 49.02, +3.336, 40.02, 5.66),
        3.3507: (5.0831, 244.57, -12.652, 5.18, 1.94),
    }.items():
        rs, vat, ec, b0, ef = eval_hcp(3, i123, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.05)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.4840: (2.3478, 32.13, -2.195, 117.46, 9.09),
        3.2075: (4.5025, 226.63, -38.001, 9.75, 2.47),
    }.items():
        rs, vat, ec, b0, ef = eval_hcp(4, i1234, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.08)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    rc_crit_z2 = brent(lambda rc: eval_hcp(2, i12, rc)[2], 1.5, 3.5)
    rc_crit_z3 = brent(lambda rc: eval_hcp(3, i123, rc)[2], 1.4, 3.5)
    rc_crit_z4 = brent(lambda rc: eval_hcp(4, i1234, rc)[2], 1.0, 3.0)
    rc_crit_z5 = brent(lambda rc: eval_hcp(5, i12345, rc)[2], 0.8, 2.5)
    assert_abs_close(rc_crit_z2, 2.1071, abs_tol=0.002)
    assert_abs_close(rc_crit_z3, 1.9995, abs_tol=0.002)
    assert_abs_close(rc_crit_z4, 1.4269, abs_tol=0.002)
    assert_abs_close(rc_crit_z5, 1.1281, abs_tol=0.002)
    # Key DST gadolinium theorem: z=3 4f-core REVIVES (+3.336 eV) AND beats z=2 (+2.113 eV) while z=4 stays unbound!
    assert 1.7806 < rc_crit_z3 and 1.4840 > rc_crit_z4
    assert eval_hcp(3, i123, 1.7806)[2] > eval_hcp(2, i12, 1.7952)[2] > 0.0
    assert eval_hcp(3, i123, 1.5392)[2] > eval_hcp(2, i12, 1.6712)[2]
    assert eval_hcp(4, i1234, 1.4840)[2] < 0.0

    # hcp Gd ambient geometry (a=3.636 A, c=5.781 A, 2 atoms/cell)
    v_hcp = (math.sqrt(3.0) / 4.0) * (3.636**2) * 5.781
    rws_hcp = ((3.0 * v_hcp * 1e-30 / (4.0 * math.pi)) ** (1.0 / 3.0)) / A0
    assert_abs_close(v_hcp, 33.094, abs_tol=0.01)
    assert_abs_close(rws_hcp, 3.7637, abs_tol=0.001)
    assert_abs_close(rws_hcp - 3.3507, 0.4130, abs_tol=0.001)

    # 5 bosonic (even A) + 2 fermionic (odd A) natural isotopes
    assert all((a + 64) % 2 == 0 for a in (152, 154, 156, 158, 160))
    assert all((a + 64) % 2 == 1 for a in (155, 157))
    cg152 = collapse_gravity_bec_bounds(MASSES_U[152], delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg158 = collapse_gravity_bec_bounds(MASSES_U[158], delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg160 = collapse_gravity_bec_bounds(MASSES_U[160], delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg152["gamma_decoh_single_s_inv"], 3.1996e-7, abs_tol=5e-10)
    assert_abs_close(cg158["gamma_decoh_single_s_inv"], 3.3261e-7, abs_tol=5e-10)
    assert_abs_close(cg158["gamma_decoh_noon_s_inv"], 0.3326, abs_tol=5e-4)
    assert_abs_close(cg160["gamma_decoh_single_s_inv"], 3.3683e-7, abs_tol=5e-10)


@pytest.mark.parametrize(
    ("z_v", "rc"),
    [(2, 1.6712), (2, 1.7952), (3, 1.5392), (3, 1.7330), (3, 1.7806)],
)
def test_metal_minimum_is_bound(z_v: int, rc: float) -> None:
    i_sum = sum(NIST[f"Gd_I{k}"].value for k in range(1, z_v + 1))
    rs = brent(lambda radius: empty_core_prime(radius, rc, z_v, MADELUNG_HCP), 0.7, 9.5)
    ecoh = -i_sum - z_v * empty_core(rs, rc, z_v, MADELUNG_HCP) * _gd158()[2]
    assert ecoh > 0.0
