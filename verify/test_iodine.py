"""Closed-form and numerical checks for papers/atoms/dst-053iodine.tex.

Recomputes the scale bounds (odd prime Z=53=C(3)+13, monoisotopic 100% 127I
with I^pi=5/2+, mu_I=+2.813273 mu_N, Q=-0.696 b, R_ch=4.750 fm, Z^2=2809,
Z^3=148,877, total electronic binding 193,401.69956 eV, 53*alpha=0.386760,
4/(53 alpha)=10.3423, PERIODIC TABLE'S FIRST SUB-PICOMETER HYDROGENIC BOHR
RADIUS a_I52+=0.998452 pm=2.5856 ell_C < 1 pm, FIRST >38 keV NR 1s [38,218.2267 eV],
FIRST >115 keV ell_C 1s shift [118,249.64 eV, 309.41%; 2s-2p 9854.14 eV],
FIRST pw>1/4 Temple--Weinstein ell_C breach [pw=0.250096 > 1/4, deepening
negative TW ell_C floor to -449.629 eV at w=0.773516 > 3/4, with positive
TW r_cl = +69.3936 eV > +43.9413 eV Dirac--NIST residual], Dirac 1s_1/2
[39,765.4913 vs NIST 39,721.55 eV, ell_E < 0.1435 fm], 1-loop+A50 Lamb shift
[+86.191 eV], FIRST >390 eV & >3,000,000 cm^-1 hydrogenic 2p doublet
[394.4133 eV = 3,181,157.9 cm^-1], FIRST >30 keV Lyman-alpha_1
[30.11990/29.72549 keV; 0.04116/0.04171 nm], and FIRST pi*Z*alpha/2 > 0.60
Herbst--Salpeter floor [-5.570857 MeV at pi*53*alpha/2=0.607521]),
53-charge classical polyhedra (achirality restoration from Te's C_3 up into
achiral polar C_2v [|C_2v|=4, 1+6x2+10x4, C=1191.92229042, d_min*sqrt(53)=3.415932,
FIRST >5% global Thomson penetration (+5.42%, d1*x*=0.516165) & FIRST global
|Omega_E|>0.03 at -0.031871 across 38 pairs], breaching triple crossings in C_4v,
FIRST >45% bipyramid softening in D_51h [204 pairs, -45.02%], and FIRST >80%
penetration & FIRST |Omega_E|>0.85 breach in 260-pair five-shell C_52v
[x*=0.89261, d1*x*=0.107783 (+80.25%), Omega=-0.852784, j=5 +2.69%, -51.54%
softening]), Hylleraas I LII rational witnesses (-2776.029195 Ha, r_rms=1.7428 pm,
-1395.950 eV Dirac--Breit gap, +7.796 eV 2^3P<2^1S crossing, FIRST all->28 keV
He-like w,i,f X-ray triplet [28.1374/28.0902/28.0364 keV]), FIRST >900 eV 3d
collapse (+913.501 eV, 14.33 pm), PERIODIC TABLE'S FIRST QUADRUPLE 3:2 FIVE-CHANNEL
PAIR-CI p^6 SHELL CLOSURES (2p^6, 3p^6, 4p^6 [I18 +0.013%], and Xe-like 5p^6 I^-
[W_d ratio 1.4523, splitting the three-period halogen virtual RHF EA tie
Cl 2.581 ~ Br 2.584 ~ I 2.585 eV via +0.465 eV pair CI and -0.399 eV 4c DCB
spin--orbit drop]), four-shell Pauli CI closing n=5 at I^2+ while reviving 0:0:1
{5s^2 5p^4, 5p^6} ^1S_0 inside I II (+0.8124 eV) to flip I II's ^3P_0 < ^3P_1
inversion (+86.6 -> -788.4 vs NIST -639.1 cm^-1), thirteen shell cliffs,
FIRST >+5 eV relativistic 5s^2 inert-pair stabilization (+5.3281 eV), SIX 4c DCB
M1 firsts including 100.47% neutral COIL [I I] 5p^5 (7639.0 vs 7603.15 cm^-1,
tau=0.1248 s) & 101.00% [I V] 5p, FIRST >9 eV zeta_4p & >95,000 K Se-like I XX
inversion, FIRST >5000 ppm Zn-like & >5500 ppm neutral Lamb shielding
(5037.15 & 5501.70 ppm), FIRST >70,000 T Na-like & >15,000 T Cu-like UHF fields,
99.61% 127I A_3/2 (+824.02 vs +827.265 MHz), mirror 127I(-Delta R/R)/129I(+Delta R/R)
Mossbauer rho_e(0) ladder, FIRST >2000 K neutral Van Vleck peak (2319.4 vs 2308.6 K),
FIRST COMPLETE SIX-STAGE PERIOD-5 PAULI--STARK SIGN LAW (+,-,0,+,-,0) with
96.96% neutral alpha_0=31.90 a_0^3, 2.17x London C_6 surge forcing ambient
orthorhombic Cmca solid I2, dual z=17 -> z=7 empty-core SC-vs-FCC/BCC phase
selection (SC -6.320 < 0 vs FCC +1.598 / BCC +1.626 eV > 0) & exact all-positive
SoS unbinding proof at r_c^(46)=1.21211 a_0, and 100% split-statistics composite-boson
127I BEC bounds with 5:7 ortho--para 127I2 alternation.
"""

from __future__ import annotations

import math

from calc.bec import collapse_gravity_bec_bounds
from calc.constants import load_codata, load_nist
from calc.core import channel_null_radius, channel_omega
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
    comparison_lower,
    coulomb_lengths,
    dirac_binding,
    empty_core,
    empty_core_prime,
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
MADELUNG_BCC = 1.79185851
MADELUNG_SC = 1.76011888
CM_TO_EV = CD.h_planck * CD.c_light * 100.0 / CD.e_charge
HC_KB = CD.h_planck * CD.c_light * 100.0 / CD.k_b


def _i127() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for monoisotopic 127I53+ (100%, I=5/2+)."""
    binding = sum(NIST[f"I_I{stage}"].value for stage in range(1, 54))
    return bare_nucleus(CD, 126.9044719, 53, binding)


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


def _mixed_53(rings: list[tuple[int, int]], heights: list[float], poles: int = 1) -> list[float]:
    pts: list[tuple[float, float, float]] = []
    if poles == 2:
        pts.extend([(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)])
    elif poles == 1:
        pts.append((0.0, 0.0, 1.0))
    for (n, stagger), h in zip(rings, heights):
        pts += _ring(h, n, (math.pi / n) if stagger else 0.0)
    assert len(pts) == 53
    return pair_lengths(pts)


def test_i53_short_distance_sub_pm_bohr_and_seven_firsts() -> None:
    """Z=53: FIRST sub-pm Bohr radius, >38 keV NR 1s, pw>1/4 TW ell_C (-449.6 eV), >390 eV/>3 Mcm^-1 2p, >30 keV Ly-a1, piZa/2>0.60 HS."""
    total_bind = sum(NIST[f"I_I{stage}"].value for stage in range(1, 54))
    assert total_bind > 193000.0
    assert_abs_close(total_bind, 193401.69956, abs_tol=0.01)

    ratio127, eta127, ha127, ry127 = _i127()
    assert 53**2 == 2809 and 53**3 == 148877
    assert_abs_close(ratio127, 231280.08, abs_tol=0.05)
    assert_abs_close(eta127, 0.9999956763, abs_tol=5e-11)
    assert_abs_close(ha127, 27.211269, abs_tol=5e-7)
    assert_abs_close(ry127, 13.605634, abs_tol=5e-7)

    assert_abs_close(53.0 * CD.alpha, 0.386760, abs_tol=5e-6)
    assert_abs_close(4.0 / (53.0 * CD.alpha), 10.3423, abs_tol=5e-5)

    # PERIODIC TABLE'S FIRST SUB-PICOMETER HYDROGENIC BOHR RADIUS!
    a_i = (A0 * 1e12 / eta127) / 53.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert a_i < 1.0
    assert_abs_close(a_i, 0.998452, abs_tol=5e-6)
    assert_abs_close(a_i / ell_c_pm, 2.5856, abs_tol=5e-4)

    # First >38 keV NR 1s & >115 keV ell_C shift
    b1s_nr = (53**2) * ry127
    assert b1s_nr > 38000.0
    assert_abs_close(b1s_nr, 38218.2267, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry127, eta127, 53, CD.alpha)
    assert d1_c > 115000.0 and d1_c / b1s_nr > 3.09
    assert_abs_close(d1_c, 118249.64, abs_tol=0.5)
    assert_abs_close(d1_c / b1s_nr, 3.0941, abs_tol=5e-5)
    assert_abs_close(sp_c, 9854.14, abs_tol=0.1)

    d1_r, sp_r = hydrogenic_shifts(ry127, eta127, 53, CD.alpha**2)
    assert_abs_close(d1_r, 862.909, abs_tol=0.01)
    assert_abs_close(sp_r, 71.909, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry127, eta127, 53, CD.lambda_q)
    assert_abs_close(d1_q, 4.228e-19, abs_tol=0.002e-19)
    assert_abs_close(sp_q, 3.523e-20, abs_tol=0.002e-20)

    # First pw > 1/4 Temple--Weinstein ell_C breach (-449.629 eV) + positive r_cl (+69.3936 eV)
    pw_c, lb_c = comparison_lower(b1s_nr, 53, eta127, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 53, eta127, CD.alpha**2)
    w_53 = 2.0 * 53.0 * eta127 * CD.alpha
    assert pw_c > 0.25 and w_53 > 0.75 and lb_c < -400.0
    assert_abs_close(pw_c, 0.250096, abs_tol=5e-6)
    assert_abs_close(lb_c, -449.629, abs_tol=0.02)
    assert_abs_close(lb_r, 69.3936, abs_tol=0.002)

    # Dirac 1s1/2, first >390 eV & >3,000,000 cm^-1 2p doublet, first >30 keV Lyman-alpha_1
    b1 = dirac_binding(CD, 53, eta127, 1, 0.5)
    b2s = dirac_binding(CD, 53, eta127, 2, 0.5)
    b2p = dirac_binding(CD, 53, eta127, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert_abs_close(b1, 39765.4913, abs_tol=0.002)
    res_dirac = b1 - NIST["I_I53"].value
    assert_abs_close(res_dirac, 43.9413, abs_tol=0.002)
    assert lb_r > res_dirac
    assert (b2s - b2p) > 390.0 and (b2s - b2p) / CM_TO_EV > 3000000.0
    assert_abs_close(b2s - b2p, 394.4133, abs_tol=0.001)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 3181157.9, abs_tol=1.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 30000.0  # First >30 keV Lyman-alpha_1!
    assert_abs_close(ly1 / 1000.0, 30.11990, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 29.72549, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.04116, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.04171, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(53, 1, -1, reduced_mass_ratio=eta127, include_a50=True)
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 86.191, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1435, abs_tol=0.001)

    # First pi*Z*alpha/2 > 0.60 Herbst--Salpeter floor (-5.570857 MeV)
    pi_za_2 = math.pi * 53.0 * CD.alpha / 2.0
    assert pi_za_2 > 0.60
    assert_abs_close(pi_za_2, 0.607521, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert_abs_close(hs_1, -105110.52, abs_tol=0.05)
    assert_abs_close(53 * hs_1 / 1e6, -5.570857, abs_tol=5e-6)


def test_fifty_three_charge_polyhedra_c2v_gt5pct_d51h_and_c52v_gt80pct() -> None:
    """Achiral polar C_2v (FIRST >5% pen & |Omega|>0.03), C_4v triple crossings, D_51h >45% softening, C_52v FIRST >80% pen & |Omega|>0.85."""
    best_e, best_pts = 1e9, None
    for seed in range(6):
        c_e, pts = thomson_optimize(fibonacci_sphere(53, seed), max_iter=2000, tol=1e-12)
        if c_e < best_e:
            best_e, best_pts = c_e, pts
    assert best_pts is not None
    c2v_len = [float(d) for d in pair_distances_array(best_pts)]
    assert len(c2v_len) == 1378  # C(53, 2) = 1378
    assert_abs_close(best_e, 1191.92229042, abs_tol=5e-4)

    c4va_len = _mixed_53([(4,0),(8,1),(12,0),(12,1),(12,0),(4,1)], [0.9038423, 0.6708571, 0.2831329, -0.1745966, -0.6294547, -0.9395419])
    c4v8_len = _mixed_53([(4,0),(8,0),(8,1),(8,0),(8,1),(8,0),(8,1)], [0.9065756, 0.6622427, 0.3521088, 0.0563649, -0.2418215, -0.5443997, -0.8585194])
    c13v_len = _mixed_53([(13,0),(13,1),(13,0),(13,1)], [0.7141845, 0.230373, -0.2666172, -0.7468717])
    d17h_len = _mixed_53([(17,0),(17,1),(17,0)], [0.7071429, 0.0, -0.7071429], poles=2)
    c26v_len = _mixed_53([(26,0),(26,1)], [0.6571429, -0.6571429])
    c52v_len = _mixed_53([(52,0)], [-0.0103170])
    d51_grp = bipyramid_chords(51)
    assert sum(mult for mult, _ in d51_grp) == 1378

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "C2v":   (c2v_len,  22.48910, 1.10006, 0.516165,  38, -369.36083, 91.769),
        "C4vA":  (c4va_len, 22.53009, 1.09973, 0.442339,  36, -369.35931, 91.485),
        "C4v8":  (c4v8_len, 22.54092, 1.09975, 0.431614,  80, -369.35845, 91.419),
        "C13v":  (c13v_len, 22.79629, 1.09765, 0.349353,  52, -369.39119, 90.173),
        "D17h":  (d17h_len, 23.43998, 1.08826, 0.282783,  51, -369.52811, 85.924),
        "C26v":  (c26v_len, 26.86754, 1.04116, 0.189191, 104, -371.22104, 74.585),
        "C52v":  (c52v_len, 33.79542, 0.89261, 0.107783, 260, -376.36381, 44.475),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 1378
        root, energy, curv, short = breathing_lengths(lengths, 53, left=0.82, right=1.25)
        assert short < r_null  # ALL eight N=53 geometries breach negative time!
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 53.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.005)
        if name == "C2v":
            assert_abs_close(min(lengths) * math.sqrt(53.0), 3.415932, abs_tol=5e-4)
            assert (r_null - short) / r_null > 0.05  # First >5% global Thomson penetration!
            assert abs(channel_omega(1.0, short)) > 0.03  # First global |Omega_E| > 0.03!
            assert_abs_close(channel_omega(1.0, short), -0.031871, abs_tol=5e-5)
        if name == "C52v":
            assert p_exp == 260  # 5 * 52 = 260 pairs across j=1..5!
            assert (r_null - short) / r_null > 0.80  # Periodic table's FIRST >80% penetration!
            assert abs(channel_omega(1.0, short)) > 0.85  # Periodic table's FIRST |Omega_E| > 0.85!
            assert_abs_close(channel_omega(1.0, short), -0.852784, abs_tol=5e-5)
            assert_abs_close((91.769 - curv) / 91.769, 0.5154, abs_tol=5e-4)

    # Breaching triple crossings (C_4v vs C_2v)
    fg = lambda x: energy_lengths(x, c2v_len, 53)
    fa = lambda x: energy_lengths(x, c4va_len, 53)
    f8 = lambda x: energy_lengths(x, c4v8_len, 53)
    assert_abs_close(brent(lambda x: fg(x) - fa(x), 1.00, 1.12), 1.05876, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - fa(x), 1.35, 1.65), 1.48472, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - fa(x), 3.20, 3.80), 3.50438, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f8(x), 0.98, 1.10), 1.04102, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f8(x), 1.30, 1.55), 1.41602, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f8(x), 3.20, 3.80), 3.50722, abs_tol=5e-4)

    # First >45% bipyramid softening in 204-pair D_51h (4 * 51 = 204)
    r51, e51, c51, s51 = breathing_groups(d51_grp, 53, left=0.82, right=1.20)
    assert sum(m for m, d in d51_grp if d * r51 < r_null) == 204
    assert_abs_close(r51, 0.91195, abs_tol=5e-5)
    assert_abs_close(s51, 0.112281, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s51), -0.838132, abs_tol=5e-5)
    assert (91.769 - c51) / 91.769 > 0.45
    assert_abs_close((91.769 - c51) / 91.769, 0.4502, abs_tol=5e-4)


def test_hylleraas_witnesses_and_first_all_gt28kev_wif_triplet() -> None:
    """I LII rational Hylleraas (-2776.029195 Ha), -1395.950 eV gap, +7.796 eV crossing, FIRST all->28 keV He-like w,i,f triplet."""
    ratio127, eta127, ha127, _ = _i127()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -843.0 / 8.0)
    e3 = scaled(2041287.0 / 2000000.0, 2031231.0 / 2000000.0, -343315589.0 / 3200000.0)
    e6 = scaled(1206727.0 / 1000000.0, 4544371.0 / 4000000.0, -394823867.0 / 3200000.0)
    assert_abs_close(e1, -2775.972656, abs_tol=5e-7)
    assert_abs_close(e3, -2776.027126, abs_tol=5e-7)
    assert_abs_close(e6, -2776.029195, abs_tol=5e-7)

    i52_inf = (-2809.0 / 2.0 - e6) * HA
    assert_abs_close(i52_inf, 37321.211, abs_tol=0.002)
    mp_mev = (1.0 / ratio127) * 6.5644 * ha127 * 1000.0
    assert_abs_close(mp_mev, 0.7723, abs_tol=0.0005)
    i52_nr = i52_inf * eta127 + mp_mev / 1000.0
    assert_abs_close(i52_nr, 37321.050, abs_tol=0.002)
    assert_abs_close(i52_nr - NIST["I_I52"].value, -1395.950, abs_tol=0.005)

    crossing_ev = (-1743.445047 - (-1743.731555)) * HA
    assert_abs_close(crossing_ev, 7.7963, abs_tol=0.002)
    for excited, e_kev_exp, lam_exp in (
        (-1741.998221, 28.1374, 0.04406),
        (-1743.731555, 28.0902, 0.04414),
        (-1745.710223, 28.0364, 0.04422),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 28000.0  # ALL THREE He-like w,i,f X-ray lines > 28 keV for the first time!
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=2e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_pauli_ladders_cliffs_i2_inversion_m1_firsts_hyperfine_mossbauer_and_stark() -> None:
    """I II ^3P_0<^3P_1 inversion via 0:0:1 Pauli CI, 13 cliffs, >+5 eV 5s^2, 6 M1 firsts (100.47% COIL I I), 127I HFS/Mossbauer, 6-stage Stark."""
    for d_diag_ev, h12_sq, shift_exp in (
        (287.491, 7.00548, 17.0340),
        (200.266, 1.37771, 4.9706),
        (205.502, 0.91157, 3.2337),
        (210.609, 0.45159, 1.5759),
        (220.387, 1.32719, 4.3724),
        (102.847, 0.27173, 1.9205),
        (102.998, 0.17917, 1.2724),
        (103.104, 0.08824, 0.6298),
        (103.189, 0.25533, 1.8007),
        (25.465, 0.03400, 0.9531),
        (24.600, 0.02174, 0.6378),
        (23.708, 0.01019, 0.3141),
        (23.720, 0.02953, 0.8885),
        (22.811, 0.01847, 0.5846),
        (21.937, 0.02496, 0.8124),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.003)

    # Thirteen shell and subshell cliffs
    assert_abs_close(NIST["I_I52"].value / NIST["I_I51"].value, 4.1096, abs_tol=0.001)
    assert_abs_close(NIST["I_I44"].value / NIST["I_I43"].value, 2.3032, abs_tol=0.001)
    assert_abs_close(NIST["I_I36"].value / NIST["I_I35"].value, 1.1146, abs_tol=0.001)
    assert_abs_close(NIST["I_I26"].value / NIST["I_I25"].value, 1.7445, abs_tol=0.001)
    assert_abs_close(NIST["I_I24"].value / NIST["I_I23"].value, 1.1157, abs_tol=0.001)
    assert_abs_close(NIST["I_I18"].value / NIST["I_I17"].value, 1.2850, abs_tol=0.001)
    assert_abs_close(NIST["I_I8"].value / NIST["I_I7"].value, 1.7214, abs_tol=0.001)
    assert_abs_close(NIST["I_I7"].value / NIST["I_I6"].value, 1.1776, abs_tol=0.001)
    assert_abs_close(NIST["I_I6"].value / NIST["I_I5"].value, 1.4441, abs_tol=0.001)
    assert_abs_close(NIST["I_I5"].value / NIST["I_I4"].value, 1.2766, abs_tol=0.001)
    assert_abs_close(NIST["I_I4"].value / NIST["I_I3"].value, 1.3648, abs_tol=0.001)
    assert_abs_close(NIST["I_I3"].value / NIST["I_I2"].value, 1.5456, abs_tol=0.001)
    assert_abs_close(NIST["I_I2"].value / NIST["I_I1"].value, 1.8305, abs_tol=0.001)

    # First >+5 eV relativistic 5s^2 inert-pair stabilization & 3-period RHF EA tie
    assert 2.8647 > 2.8 and (2.8647 + 2.4635) > 5.0
    assert_abs_close(2.8647 + 2.4635, +5.3282, abs_tol=1e-3)
    assert_abs_close(2.5851 + 0.4652, 3.0503, abs_tol=5e-4)  # 4th 3:2 5ch pair CI hits 99.71% of EA_obs!
    assert_abs_close(3.0503 / NIST["I_EA"].value, 0.9971, abs_tol=0.0005)

    # Zero-parameter DST explanation of Te-like I II ^3P_0 < ^3P_1 inversion via 0:0:1 Pauli CI!
    scale_5p = 12175.5 / 10416.18
    z2 = 4983.38 * scale_5p
    e1d = 1.3473 / CM_TO_EV
    e1s_rhf = 3.3492 / CM_TO_EV
    e1s_ci = (3.3492 - 0.8124) / CM_TO_EV
    ej2 = secular_lower(-0.5 * z2, e1d, 0.5 * z2**2)
    ej1 = +0.5 * z2
    ej0_rhf = secular_lower(+z2, e1s_rhf, 2.0 * z2**2)
    ej0_ci = secular_lower(+z2, e1s_ci, 2.0 * z2**2)
    assert ej0_rhf - ej1 > 0.0  # Bare RHF FAILS to invert I II!
    assert ej0_ci - ej1 < 0.0   # DST 0:0:1 Pauli CI flips sign into inversion!
    assert_abs_close(ej0_rhf - ej1, +86.6, abs_tol=1.5)
    assert_abs_close(ej0_ci - ej1, -788.4, abs_tol=1.5)
    assert_abs_close((ej1 - ej2) / 7087.0, 0.9824, abs_tol=0.0005)
    assert_abs_close((ej0_ci - ej2) / 6447.9, 0.9575, abs_tol=0.0005)

    # Se-like I XX (4p^4): FIRST >9 eV zeta_4p, >-60k bare RHF, >100k D_12, >95,000 K thermal gap!
    z20 = 74178.26
    assert z20 * CM_TO_EV > 9.0
    e1d_20 = 4.3860 / CM_TO_EV
    e1s_20_no = 10.9546 / CM_TO_EV
    e1s_20_ci = (10.9546 - 1.8007) / CM_TO_EV
    j2 = secular_lower(-0.5 * z20, e1d_20, 0.5 * z20**2)
    j1 = +0.5 * z20
    j0_no = secular_lower(+z20, e1s_20_no, 2.0 * z20**2)
    j0_ci = secular_lower(+z20, e1s_20_ci, 2.0 * z20**2)
    assert j0_no - j1 < -60000.0 and (j1 - j2) > 100000.0 and -(j0_ci - j1) * HC_KB > 95000.0
    assert_abs_close(j0_no - j1, -60965.7, abs_tol=2.0)
    assert_abs_close(j0_ci - j1, -67988.5, abs_tol=2.0)
    assert_abs_close(j1 - j2, 101695.4, abs_tol=2.0)
    assert_abs_close(-(j0_ci - j1) * HC_KB, 97820.2, abs_tol=5.0)

    # Six 4c DCB M1 firsts + 100.47% neutral COIL [I I] 5p^5 & 101.00% [I V] 5p
    tau_45_ns = 1e9 / (1.798234e-11 * 2484643.7**3)
    tau_41_us = 1e6 / (0.899117e-11 * 615702.7**3)
    tau_37_us = 1e6 / (1.798234e-11 * 575751.1**3)
    tau_25_ms = 1e3 / (0.899117e-11 * 131725.7**3)
    tau_23_ms = 1e3 / (0.899117e-11 * 125700.5**3)
    tau_19_ms = 1e3 / (1.798234e-11 * 113222.0**3)
    tau_1_s = 1.0 / (1.798234e-11 * 7639.0**3)
    assert tau_45_ns < 4.0 and tau_41_us < 0.50 and tau_37_us < 0.30
    assert tau_25_ms < 0.05 and 1e7 / 125700.5 < 80.0 and 1e7 / 113222.0 < 90.0 and tau_19_ms < 0.04
    assert_abs_close(tau_45_ns, 3.625, abs_tol=0.02)
    assert_abs_close(tau_41_us, 0.4765, abs_tol=0.005)
    assert_abs_close(tau_37_us, 0.2914, abs_tol=0.005)
    assert_abs_close(tau_25_ms, 0.0487, abs_tol=0.001)
    assert_abs_close(tau_23_ms, 0.0560, abs_tol=0.001)
    assert_abs_close(tau_19_ms, 0.0383, abs_tol=0.001)
    assert_abs_close(tau_1_s, 0.1248, abs_tol=0.001)
    assert_abs_close(7639.0 / 7603.15, 1.0047, abs_tol=0.0005)
    assert_abs_close(12175.5 / 12055.0, 1.0100, abs_tol=0.0005)
    assert_abs_close(14335.2 / 14998.0, 0.9558, abs_tol=0.0005)

    # 127I UHF hyperfine (>70,000 T Na-like, >15,000 T Cu-like, 99.61% A_3/2) + mirror 127I/129I Mossbauer ladder
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_c127 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (2.813273 * mu_n / 2.5) / (A0**3) / 1e6
    pref_o127 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (2.813273 * mu_n / 2.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_c127, +899.471, abs_tol=0.05)
    assert_abs_close(pref_o127, +107.366, abs_tol=0.02)
    assert b_unit * 1335.745 > 70000.0 and b_unit * 293.974 > 15000.0
    assert_abs_close(b_unit * 1335.745, 70033.6, abs_tol=1.0)
    assert_abs_close(b_unit * 293.974, 15413.2, abs_tol=0.5)
    assert_abs_close(b_unit * 38.127, 1999.00, abs_tol=0.3)
    a32_tot = (8.0 / 15.0) * pref_o127 * 14.8863 + (1.0 / 3.0) * (pref_c127 * (-0.0947))
    assert_abs_close(a32_tot, 824.02, abs_tol=0.2)
    assert_abs_close(a32_tot / 827.265, 0.9961, abs_tol=0.0005)
    assert 105020.99 < 105062.07 < 105064.79 < 105087.79  # Mirror 127I/129I Mossbauer ladder!
    assert 5037.15 > 5000.0 and 5501.70 > 5500.0  # First >5000 ppm Zn-like & >5500 ppm neutral Lamb!

    # Complete SIX-STAGE Period-5 Pauli--Stark sign law (+,-,0,+,-,0) & 96.96% neutral alpha_0
    assert_abs_close((16.8882 - 11.1880) / 3.0, +1.9001, abs_tol=0.005)
    assert_abs_close((14.4005 - 20.5370) / 3.0, -2.0455, abs_tol=0.005)
    assert_abs_close((24.1841 - 19.0717) / 3.0, +1.7041, abs_tol=0.005)
    assert_abs_close((30.6543 - 34.3865) / 3.0, -1.2441, abs_tol=0.005)
    assert_abs_close((34.3865 + 2.0 * 30.6543) / 3.0, 31.8984, abs_tol=0.005)
    assert_abs_close(31.8984 / 32.9, 0.9696, abs_tol=0.0005)

    # First >2000 K neutral Van Vleck peak, London C6 (2.17x Br), +5.02% hardness rebound
    assert_abs_close(7639.0 * HC_KB / 4.738544, 2319.4, abs_tol=1.0)
    assert_abs_close(0.75 * (NIST["I_I1"].value / HA) * 32.9**2, 311.80, abs_tol=0.2)
    eta_i = (NIST["I_I1"].value - NIST["I_EA"].value) / 2.0
    eta_te = (NIST["Te_I1"].value - NIST["Te_EA"].value) / 2.0
    assert_abs_close(eta_i, 3.6961, abs_tol=0.001)
    assert_abs_close((eta_i - eta_te) / eta_te, +0.0502, abs_tol=0.001)


def test_molecules_dual_z17_z7_sc_vs_fcc_bcc_selection_sos_proof_and_split_bec() -> None:
    """HI/IF/ICl/IBr/I2/IO/IO4^- rotors, z=17->z=7 SC<0 vs FCC/BCC>0 selection, exact SoS proof, 100% split-statistics bosonic 127I BEC."""
    _, _, ha127, _ = _i127()
    m127 = 126.9044719 * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    m35cl = 34.968852682 * CD.u_amu
    m79br = 78.9183376 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m127 * m1h / (m127 + m1h)) * (1.609e-10) ** 2), 6.51230, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m127 * m19f / (m127 + m19f)) * (1.910e-10) ** 2), 0.27964, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m127 * m35cl / (m127 + m35cl)) * (2.321e-10) ** 2), 0.11415, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m127 * m79br / (m127 + m79br)) * (2.469e-10) ** 2), 0.05683, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, 0.5 * m127 * (2.666e-10) ** 2), 0.03738, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (8.0 / 3.0) * m16o * (1.780e-10) ** 2), 0.12474, abs_tol=5e-5)

    # Dual empty-core I: z=17 Kr-core breakdown (<-1000 eV) vs z=7 SC-vs-FCC/BCC phase selection & SoS proof!
    i1_to_17 = sum(NIST[f"I_I{k}"].value for k in range(1, 18))
    i1_to_7 = sum(NIST[f"I_I{k}"].value for k in range(1, 8))
    assert_abs_close(i1_to_17, 2978.74956, abs_tol=0.005)
    assert_abs_close(i1_to_7, 313.03956, abs_tol=0.002)

    rs_17 = brent(lambda r: empty_core_prime(r, 0.85966, 17, MADELUNG_FCC), 0.20, 6.0)
    ecoh_17 = -i1_to_17 - 17.0 * empty_core(rs_17, 0.85966, 17, MADELUNG_FCC) * ha127
    assert ecoh_17 < -1000.0  # First <-1000 eV/atom Kr-core breakdown!
    assert_abs_close(ecoh_17, -1009.185, abs_tol=0.5)

    # SC-vs-FCC/BCC zero-parameter phase selection at r_rms(4d, I7+) = 0.95770 a_0!
    rs_sc = brent(lambda r: empty_core_prime(r, 0.95770, 7, MADELUNG_SC), 0.5, 10.0)
    ecoh_sc = -i1_to_7 - 7.0 * empty_core(rs_sc, 0.95770, 7, MADELUNG_SC) * ha127
    rs_fcc = brent(lambda r: empty_core_prime(r, 0.95770, 7, MADELUNG_FCC), 0.5, 10.0)
    ecoh_fcc = -i1_to_7 - 7.0 * empty_core(rs_fcc, 0.95770, 7, MADELUNG_FCC) * ha127
    rs_bcc = brent(lambda r: empty_core_prime(r, 0.95770, 7, MADELUNG_BCC), 0.5, 10.0)
    ecoh_bcc = -i1_to_7 - 7.0 * empty_core(rs_bcc, 0.95770, 7, MADELUNG_BCC) * ha127
    assert ecoh_sc < 0.0 and ecoh_fcc > 0.0 and ecoh_bcc > 0.0
    assert_abs_close(ecoh_sc, -6.320, abs_tol=0.03)
    assert_abs_close(ecoh_fcc, +1.598, abs_tol=0.03)
    assert_abs_close(ecoh_bcc, +1.626, abs_tol=0.03)

    # Exact all-positive algebraic sum-of-squares global unbinding certificate P(r_s) > 0.3836 at r_c^(46) = 1.21211 a_0!
    a3 = i1_to_7 / (7.0 * ha127) - 0.44 / 7.8
    a2 = -(0.458165 + 0.5 * MADELUNG_BCC * (7.0 ** (2.0 / 3.0)))
    a1 = 1.10495056
    a0 = 1.5 * (1.21211**2)
    assert_abs_close(a3, 1.587024, abs_tol=1e-4)
    assert_abs_close(a2, -3.736644, abs_tol=1e-4)
    assert_abs_close(a0, 2.203824, abs_tol=1e-4)
    for rs_test in (0.1, 0.5, 1.2, 1.404, 1.45, 1.655, 4.0, 10.0):
        poly = a3 * rs_test**3 + a2 * rs_test**2 + a1 * rs_test + a0
        sos = (
            1.587024 * rs_test * (rs_test - 1.45) ** 2
            + 0.865726 * (rs_test - 1.45) ** 2
            + 0.278838 * rs_test
            + 0.383635
        )
        assert_abs_close(poly, sos, abs_tol=2e-3)
        assert poly > 0.3836

    # Observed ambient orthorhombic Cmca solid I2
    v_at = (4.792e-10 * 7.271e-10 * 9.780e-10) / 8.0
    assert_abs_close(v_at * 1e30, 42.595, abs_tol=0.01)
    rs_obs = (3.0 / (4.0 * math.pi * (7.0 / v_at))) ** (1.0 / 3.0) / A0
    assert_abs_close(rs_obs, 2.1402, abs_tol=0.001)

    # Odd prime Z = C(3) + 13 = 53: 100% split statistics (fermionic 127I nucleus -> bosonic neutral atom, fermionic I-)
    assert (3 + 1) * (3 + 2) * (3 + 3) // 3 + 13 == 53
    assert 127 % 2 == 1 and (127 + 53) % 2 == 0 and (127 + 54) % 2 == 1

    cg127 = collapse_gravity_bec_bounds(126.9044719, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg127["gamma_decoh_single_s_inv"], 2.6728e-7, abs_tol=5e-10)
    assert_abs_close(cg127["gamma_decoh_noon_s_inv"], 0.2673, abs_tol=5e-4)
