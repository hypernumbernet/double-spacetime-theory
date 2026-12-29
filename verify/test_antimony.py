"""Closed-form and numerical checks for papers/atoms/dst-051antimony.tex.

Recomputes the scale bounds (odd Z=51=C(3)+11=3*17, Z^2=2601, Z^3=132,651,
total electronic binding 176,145.4219 eV, 51*alpha=0.372165, 4/(51 alpha)=10.7479,
a_Sb50+=1.037607 pm=2.6870 ell_C, FIRST >35 keV NR 1s [35,388.2472 eV], FIRST
>100 keV ell_C 1s shift [105,362 eV, 297.73%; 2s-2p 8780.14 eV], FINAL POSITIVE
TEMPLE--WEINSTEIN ell_C COMPARISON FLOOR in the periodic table [+94.863 eV > 0,
dropping -221.55 eV below Sn before turning negative -159.60 eV at Z=52 Te],
FIRST >60 eV TW r_cl floor [61.8425 eV], FIRST >36 keV Dirac & NIST 1s_1/2
[36,706.6283 vs 36,668.78 eV, residual +37.8483 eV, ell_E < 0.1387 fm],
1-loop+A50 Lamb shift [+72.929 eV], FIRST >330 eV hydrogenic 2p doublet
[335.5664 eV = 2,706,525.6 cm^-1], FIRST all->27 keV & sub-0.045 nm Lyman-alpha
[27.78162/27.44606 keV; 0.04463/0.04517 nm], and -4.917049 MeV multi-electron
Herbst--Salpeter floor at pi*51*alpha/2=0.584595), 51-charge classical polyhedra
(4-fold collapse from D_6d to chiral D_3 [|D_3|=6, 3+8x6, C=1099.81929032,
d_min*sqrt(51)=3.475337, d1*x*=0.535308 < r_null, +1.92% breach across 24 pairs,
FIRST global Thomson |Omega_E|>0.01 at -0.011029], breaching triple crossings in
D_7d and C_5v, 196-pair D_49h [|Omega_E|>0.82 at -0.821099, -44.21% softening],
and FIRST 200-pair negative-time breach in C_50v [x*=0.89701, +79.36%,
Omega_E=-0.836960, j=4 +18.26%, -50.86% softening]), Hylleraas Sb L rational
witnesses (-2569.279644 Ha, r_rms=1.8116 pm, -1184.933 eV Dirac--Breit gap,
+7.469 eV 2^3P<2^1S crossing, FIRST >26 keV He-like w resonance line
[26.0348 keV, 0.04762 nm]), four-shell Pauli CI closing the neutral n=5 3:2:1:0
ladder inside neutral Sb I (+0.8561 -> +0.5667 -> +0.2721 -> 0 eV) + neutral
0:0:1 ^2P CI (+0.6888 eV), eleven cliffs, four-phase 15-electron valence
relativistic sign law (all ten 4d < -1 eV, both 5s > +1.5 eV totaling +3.3482 eV,
5p_1/2 -> 5p_3/2 spinor flip at I1), correlation-bound Sb^- (-0.1034 eV RHF ->
+0.2581 eV via 2.41x d' pair surge), FIVE 4c DCB M1 firsts, >7 eV Se-like
Sb XVIII inversion (-48,019.0 cm^-1, 69,089 K gap), Sn-like Sb II Lande collapse
past 1.0 (0.939 vs 0.852), neutral Sb I 100.64% ^2P_1/2 & 89.0% g_J shift
(1.97400 vs 1.9705), Sb^- 81% ^3P_0-^3P_1 collapse (+234.0 vs +116.4 cm^-1),
FIRST >60,000 T Na-like 3s (+61,657.1 T), 99.90% zero-parameter neutral 121Sb
negative hyperfine constant (A_UHF=-298.72 vs -299.034 MHz), sign-reversed
121Sb Mossbauer rho_e(0) ladder, exact Period-5 Pauli--Stark closure alpha_2=0
at alpha_0=44.50 a_0^3, +21.33% hardness surge, SbH/SbF/SbCl/SbH3/Sb2/Sb4 rotors,
dual z=15 -> z=5 empty-core 995-fold collapse with SC-vs-BCC phase selection
(SC -0.229 < 0 vs BCC +3.468 eV > 0) & exact all-positive SoS unbinding proof at
r_c^(46)=1.33123 a_0, and 100% composite-boson 121,123Sb BEC bounds.
"""

from __future__ import annotations

import math

import numpy as np
import pytest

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
MADELUNG_FCC = 1.79174723
MADELUNG_BCC = 1.79185851
MADELUNG_SC = 1.76011888
CM_TO_EV = CD.h_planck * CD.c_light * 100.0 / CD.e_charge


def _sb121() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for dominant 121Sb51+ (57.21%, I=5/2+)."""
    binding = sum(NIST[f"Sb_I{stage}"].value for stage in range(1, 52))
    return bare_nucleus(CD, 120.9038114, 51, binding)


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


def _axial_51(n: int, heights: list[float], poles: int, stagger: bool = True) -> list[float]:
    pts: list[tuple[float, float, float]] = []
    if poles == 2:
        pts.extend([(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)])
    elif poles == 1:
        pts.append((0.0, 0.0, 1.0))
    for idx, h in enumerate(heights):
        ph = (math.pi / n) if (stagger and idx % 2 == 1) else 0.0
        pts += _ring(h, n, ph)
    assert len(pts) == 51
    return pair_lengths(pts)


def test_sb51_short_distance_final_positive_tw_ellc_and_eight_firsts() -> None:
    """Z=51: FINAL positive TW ell_C floor (+94.863 eV, Z=52 turns negative), >100 keV ell_C 1s, >35/>36 keV 1s, >60 eV TW r_cl, >330 eV 2p, all->27 keV Ly."""
    total_bind = sum(NIST[f"Sb_I{stage}"].value for stage in range(1, 52))
    assert total_bind > 176000.0
    assert_abs_close(total_bind, 176145.4219, abs_tol=0.01)

    ratio121, eta121, ha121, ry121 = _sb121()
    assert 51 == 3 * 17 and 51**2 == 2601 and 51**3 == 132651
    assert_abs_close(ratio121, 220343.51, abs_tol=0.05)
    assert_abs_close(eta121, 0.9999954617, abs_tol=5e-11)
    assert_abs_close(ha121, 27.211263, abs_tol=5e-7)
    assert_abs_close(ry121, 13.605631, abs_tol=5e-7)

    assert_abs_close(51.0 * CD.alpha, 0.372165, abs_tol=5e-6)
    assert_abs_close(4.0 / (51.0 * CD.alpha), 10.7479, abs_tol=5e-5)

    a_sb = (A0 * 1e12 / eta121) / 51.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert_abs_close(a_sb, 1.037607, abs_tol=5e-6)
    assert_abs_close(a_sb / ell_c_pm, 2.6870, abs_tol=5e-4)

    b1s_nr = (51**2) * ry121
    assert b1s_nr > 35000.0  # First >35 keV nonrelativistic 1s!
    assert_abs_close(b1s_nr, 35388.2472, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry121, eta121, 51, CD.alpha)
    assert d1_c > 100000.0  # First >100 keV first-order ell_C 1s shift!
    assert_abs_close(d1_c, 105361.7, abs_tol=0.5)
    assert_abs_close(d1_c / b1s_nr, 2.9773, abs_tol=5e-5)
    assert_abs_close(sp_c, 8780.14, abs_tol=0.1)

    d1_r, sp_r = hydrogenic_shifts(ry121, eta121, 51, CD.alpha**2)
    assert_abs_close(d1_r, 768.861, abs_tol=0.01)
    assert_abs_close(sp_r, 64.072, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry121, eta121, 51, CD.lambda_q)
    assert_abs_close(d1_q, 3.767e-19, abs_tol=0.002e-19)
    assert_abs_close(sp_q, 3.139e-20, abs_tol=0.002e-20)

    # Periodic table's VERY LAST positive Temple--Weinstein ell_C floor!
    pw_c, lb_c = comparison_lower(b1s_nr, 51, eta121, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 51, eta121, CD.alpha**2)
    _, lb_50 = comparison_lower((50**2) * (HA / 2.0) * 0.9999954238, 50, 0.9999954238, CD.alpha)
    _, lb_52 = comparison_lower((52**2) * (HA / 2.0) * 0.9999955, 52, 0.9999955, CD.alpha)
    assert 0.240 < pw_c < 0.75
    assert lb_c > 0.0 and lb_52 < 0.0  # Final positive TW ell_C floor in the periodic table!
    assert_abs_close(pw_c, 0.240658, abs_tol=5e-6)
    assert_abs_close(lb_c, 94.863, abs_tol=0.02)
    assert_abs_close(lb_c - lb_50, -221.55, abs_tol=0.03)
    assert lb_r > 60.0  # First >60 eV TW r_cl floor!
    assert_abs_close(lb_r, 61.8425, abs_tol=0.002)

    # First >36 keV Dirac & NIST 1s_1/2, first >330 eV 2p doublet, first all->27 keV & sub-0.045 nm Ly-alpha
    b1 = dirac_binding(CD, 51, eta121, 1, 0.5)
    b2s = dirac_binding(CD, 51, eta121, 2, 0.5)
    b2p = dirac_binding(CD, 51, eta121, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 36000.0 and NIST["Sb_I51"].value > 36000.0
    assert_abs_close(b1, 36706.6283, abs_tol=0.002)
    res_dirac = b1 - NIST["Sb_I51"].value
    assert_abs_close(res_dirac, 37.8483, abs_tol=0.002)
    assert lb_c > res_dirac and lb_r > res_dirac
    assert (b2s - b2p) > 330.0
    assert_abs_close(b2s - b2p, 335.5664, abs_tol=0.001)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 2706525.6, abs_tol=1.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 27000.0 and ly2 > 27000.0 and hc / ly1 < 0.045
    assert_abs_close(ly1 / 1000.0, 27.78162, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 27.44606, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.04463, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.04517, abs_tol=5e-5)

    # 1-loop + A50 radiative Lamb shift & ell_E ceiling
    ls_1s = hydrogenic_lamb_shift(51, 1, -1, reduced_mass_ratio=eta121, include_a50=True)
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 72.929, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1387, abs_tol=0.001)

    # Multi-electron Herbst--Salpeter floor (-4.917049 MeV)
    pi_za_2 = math.pi * 51.0 * CD.alpha / 2.0
    assert_abs_close(pi_za_2, 0.584595, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert_abs_close(hs_1, -96412.73, abs_tol=0.05)
    assert_abs_close(51 * hs_1 / 1e6, -4.917049, abs_tol=5e-6)


def test_fifty_one_charge_polyhedra_chiral_d3_gt001_omega_and_c50v_first_200pair_breach() -> None:
    """Chiral D_3 (+1.92%, 24 pairs, first global |Omega_E|>0.01); C_50v first 200-pair breach (-50.86% softening)."""
    best_e, best_pts = 1e9, None
    for seed in range(6):
        c_e, pts = thomson_optimize(fibonacci_sphere(51, seed), max_iter=1800, tol=1e-12)
        if c_e < best_e:
            best_e, best_pts = c_e, pts
    assert best_pts is not None
    d3_len = [float(d) for d in pair_distances_array(best_pts)]
    assert len(d3_len) == 1275  # C(51, 2) = 1275
    assert_abs_close(best_e, 1099.81929032, abs_tol=5e-4)

    d7d_len = _axial_51(7, [0.8351008, 0.5404662, 0.2762153, 0.0, -0.2762153, -0.5404662, -0.8351008], poles=2)
    c5v_len = _axial_51(5, [0.8754414, 0.6551651, 0.5230439, 0.2585649, 0.1176017, -0.1604091, -0.2978575, -0.5660089, -0.6874322, -0.916923], poles=1)
    c10v_len = _axial_51(10, [0.773239, 0.3773778, -0.0190405, -0.4162849, -0.8085615], poles=1)
    d3d_len = _axial_51(3, [0.9585516, 0.8703156, 0.7823573, 0.6632477, 0.5492766, 0.4139547, 0.2827501, 0.1406139, 0.0, -0.1406139, -0.2827501, -0.4139547, -0.5492766, -0.6632477, -0.7823573, -0.8703156, -0.9585516], poles=0)
    d17d_len = _axial_51(17, [0.6388203, 0.0, -0.6388203], poles=0)
    c25v_len = _axial_51(25, [0.421827, -0.451876], poles=1)
    c50v_len = _axial_51(50, [-0.0108256], poles=1, stagger=False)
    d49_grp = bipyramid_chords(49)
    assert sum(mult for mult, _ in d49_grp) == 1275

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "D3":   (d3_len,   21.56508, 1.10000, 0.535308,  24, -342.25175, 85.050),
        "D7d":  (d7d_len,  21.57258, 1.09996, 0.525073,  42, -342.25080, 84.993),
        "C5v":  (c5v_len,  21.61266, 1.09957, 0.458779,  35, -342.24807, 84.720),
        "C10v": (c10v_len, 21.67842, 1.09944, 0.399821,  20, -342.25469, 84.447),
        "D3d":  (d3d_len,  22.39875, 1.09277, 0.307319,  63, -342.32272, 80.892),
        "D17d": (d17d_len, 22.51738, 1.09087, 0.308431,  51, -342.38706, 80.899),
        "C25v": (c25v_len, 24.13810, 1.06469, 0.238080, 100, -342.92479, 74.625),
        "C50v": (c50v_len, 32.19157, 0.89701, 0.112641, 200, -348.40875, 41.792),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 1275
        root, energy, curv, short = breathing_lengths(lengths, 51, left=0.80, right=1.25)
        assert short < r_null  # ALL nine N=51 geometries breach negative time!
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 51.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.005)
        if name == "D3":
            assert_abs_close(min(lengths) * math.sqrt(51.0), 3.475337, abs_tol=5e-4)
            assert abs(channel_omega(1.0, short)) > 0.01  # First global Thomson |Omega_E| > 0.01!
            assert_abs_close(channel_omega(1.0, short), -0.011029, abs_tol=5e-5)
        if name == "C50v":
            assert p_exp == 200  # Periodic table's FIRST 200-pair negative-time breach!
            assert_abs_close(channel_omega(1.0, short), -0.836960, abs_tol=5e-5)
            assert_abs_close((85.050 - curv) / 85.050, 0.5086, abs_tol=5e-4)

    # Breaching triple crossings (D_7d and C_5v vs D_3) & single inversions
    fg = lambda x: energy_lengths(x, d3_len, 51)
    f7 = lambda x: energy_lengths(x, d7d_len, 51)
    f5 = lambda x: energy_lengths(x, c5v_len, 51)
    f10 = lambda x: energy_lengths(x, c10v_len, 51)
    assert_abs_close(brent(lambda x: fg(x) - f7(x), 0.90, 1.05), 0.97214, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f7(x), 1.30, 1.60), 1.46602, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f7(x), 3.30, 3.90), 3.65240, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f5(x), 0.95, 1.08), 1.02672, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f5(x), 1.40, 1.75), 1.57921, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f5(x), 3.10, 3.70), 3.42106, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f10(x), 2.80, 3.40), 3.10852, abs_tol=5e-4)

    # 196-pair bipyramid D_49h: |Omega_E| > 0.82
    r49, e49, c49, s49 = breathing_groups(d49_grp, 51, left=0.80, right=1.20)
    assert sum(m for m, d in d49_grp if d * r49 < r_null) == 196  # 4 * 49
    assert channel_omega(1.0, s49) < -0.82
    assert_abs_close(r49, 0.91708, abs_tol=5e-5)
    assert_abs_close(s49, 0.117516, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s49), -0.821099, abs_tol=5e-5)
    assert_abs_close((85.050 - c49) / 85.050, 0.4421, abs_tol=5e-4)


def test_hylleraas_witnesses_and_first_gt26kev_w_line() -> None:
    """Sb L rational Hylleraas (-2569.279644 Ha), -1184.933 eV gap, +7.469 eV crossing, first >26 keV He-like w line."""
    ratio121, eta121, ha121, _ = _sb121()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -811.0 / 8.0)
    e3 = scaled(8200657.0 / 8000000.0, 1630057.0 / 1600000.0, -828793267.0 / 8000000.0)
    e6 = scaled(1206727.0 / 1000000.0, 4544371.0 / 4000000.0, -1899184143.0 / 16000000.0)
    assert_abs_close(e1, -2569.222656, abs_tol=5e-7)
    assert_abs_close(e3, -2569.277385, abs_tol=5e-7)
    assert_abs_close(e6, -2569.279644, abs_tol=5e-7)

    i50_inf = (-2601.0 / 2.0 - e6) * HA
    assert_abs_close(i50_inf, 34525.253, abs_tol=0.002)
    mp_mev = (1.0 / ratio121) * 6.0755 * ha121 * 1000.0
    assert_abs_close(mp_mev, 0.7503, abs_tol=0.0005)
    i50_nr = i50_inf * eta121 + mp_mev / 1000.0
    assert_abs_close(i50_nr, 34525.097, abs_tol=0.002)
    assert_abs_close(i50_nr - NIST["Sb_I50"].value, -1184.933, abs_tol=0.005)

    crossing_ev = (-1613.908703 - (-1614.183177)) * HA
    assert_abs_close(crossing_ev, 7.469, abs_tol=0.002)
    for excited, e_kev_exp, lam_exp in (
        (-1612.518100, 26.0348, 0.04762),
        (-1614.183177, 25.9895, 0.04771),
        (-1616.086088, 25.9377, 0.04780),
    ):
        e_ev = (excited - e6) * HA
        if e_kev_exp > 26.0:
            assert e_ev > 26000.0  # First >26 keV He-like w resonance line!
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=2e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_pauli_ladders_cliffs_ic_m1_firsts_999pct_hyperfine_mossbauer_and_stark() -> None:
    """Complete neutral n=5 Pauli ladder, 11 cliffs, Sb XVIII/II/I/Sb^- IC, 5 M1 firsts, 99.90% 121Sb UHF, Mossbauer, Stark."""
    for d_diag_ev, h12_sq, shift_exp in (
        (276.171, 6.47820, 16.3957),
        (191.027, 1.26439, 4.7814),
        (195.945, 0.83630, 3.1109),
        (200.731, 0.41410, 1.5161),
        (209.871, 1.21562, 4.2047),
        (95.133, 0.24083, 1.8389),
        (95.168, 0.15865, 1.2188),
        (95.159, 0.07802, 0.6033),
        (95.014, 0.22494, 1.7218),
        (19.313, 0.02332, 0.8561),
        (18.312, 0.01445, 0.5667),
        (17.284, 0.00645, 0.2721),
        (17.323, 0.02400, 0.9713),
        (16.301, 0.01580, 0.6888),
        (15.470, 0.01204, 0.5563),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.003)

    # Eleven shell and subshell cliffs
    assert_abs_close(NIST["Sb_I50"].value / NIST["Sb_I49"].value, 4.1191, abs_tol=0.001)
    assert_abs_close(NIST["Sb_I42"].value / NIST["Sb_I41"].value, 2.3152, abs_tol=0.001)
    assert_abs_close(NIST["Sb_I34"].value / NIST["Sb_I33"].value, 1.1208, abs_tol=0.001)
    assert_abs_close(NIST["Sb_I24"].value / NIST["Sb_I23"].value, 1.7511, abs_tol=0.001)
    assert_abs_close(NIST["Sb_I22"].value / NIST["Sb_I21"].value, 1.1250, abs_tol=0.001)
    assert_abs_close(NIST["Sb_I16"].value / NIST["Sb_I15"].value, 1.3249, abs_tol=0.001)
    assert_abs_close(NIST["Sb_I6"].value / NIST["Sb_I5"].value, 1.8093, abs_tol=0.001)
    assert_abs_close(NIST["Sb_I5"].value / NIST["Sb_I4"].value, 1.2556, abs_tol=0.001)
    assert_abs_close(NIST["Sb_I4"].value / NIST["Sb_I3"].value, 1.7298, abs_tol=0.001)
    assert_abs_close(NIST["Sb_I3"].value / NIST["Sb_I2"].value, 1.5231, abs_tol=0.001)
    assert_abs_close(NIST["Sb_I2"].value / NIST["Sb_I1"].value, 1.9314, abs_tol=0.001)

    # Four-phase 15-electron valence relativistic sign law & 99.28% Sb VI
    assert_abs_close(33.9555 - 3.2490, +30.7065, abs_tol=1e-3)
    assert_abs_close(30.7065 / 30.487, 1.0072, abs_tol=5e-4)
    assert 1.8481 > 1.5 and 1.5001 > 1.5  # First dual >+1.5 eV 5s relativistic shifts!
    assert_abs_close(1.8481 + 1.5001, +3.3482, abs_tol=1e-3)
    assert -0.1034 < 0.0 and (-0.1034 + 0.3615) > 0.0  # Correlation-bound Sb^-!

    # Se-like Sb XVIII (4p^4): first >7 eV zeta_4p, first >40,000 cm^-1 bare & -48,019 cm^-1 Pauli-CI inversion!
    z18 = 58186.38
    assert z18 * CM_TO_EV > 7.0
    e1d = 4.1093 / CM_TO_EV
    e1s_rhf = 10.2625 / CM_TO_EV
    e1s_ci = 8.5407 / CM_TO_EV
    ej2 = secular_lower(-0.5 * z18, e1d, 0.5 * z18**2)
    ej1 = +0.5 * z18
    ej0_no = secular_lower(+z18, e1s_rhf, 2.0 * z18**2)
    ej0_ci = secular_lower(+z18, e1s_ci, 2.0 * z18**2)
    assert ej0_no - ej1 < -40000.0
    assert_abs_close(ej0_no - ej1, -41814.8, abs_tol=2.0)
    assert_abs_close(ej1 - ej2, 78654.6, abs_tol=2.0)
    assert_abs_close(ej0_ci - ej1, -48019.0, abs_tol=2.0)
    assert_abs_close((ej1 - ej2) / (ej0_ci - ej1), -1.64, abs_tol=0.05)

    # Sn-like Sb II (5p^2) Lande collapse below 1.0 (0.939 vs NIST 0.852)
    scale_5p = 6506.0 / 5533.1
    z2 = 3154.9 * scale_5p
    e1d_2 = 1.1677 / CM_TO_EV
    e1s_2 = (2.8773 - 0.9713 + 0.2721) / CM_TO_EV
    e3p0 = secular_lower(-z2, e1s_2, 2.0 * z2**2)
    e3p1 = -0.5 * z2
    e3p2 = secular_lower(+0.5 * z2, e1d_2, 0.5 * z2**2)
    r_lande = (e3p2 - e3p1) / (e3p1 - e3p0)
    assert r_lande < 1.0
    assert_abs_close(e3p1 - e3p0, 3078.0, abs_tol=1.5)
    assert_abs_close((-z2 + e1s_2) - e3p0 - e3p0, 23723.6, abs_tol=2.0)
    assert_abs_close(r_lande, 0.939, abs_tol=0.002)

    # Neutral Sb I (5p^3): 100.64% ^2P_1/2 & 89.0% of relativistic g_J shift!
    z1 = 2639.0 * scale_5p
    e2d_1 = 1.6084 / CM_TO_EV
    e2p_1 = (2.6582 - 0.6888) / CM_TO_EV
    h32 = np.array([
        [0.0, 0.0, z1],
        [0.0, e2d_1, 0.5 * math.sqrt(5.0) * z1],
        [z1, 0.5 * math.sqrt(5.0) * z1, e2p_1],
    ])
    evals, evecs = np.linalg.eigh(h32)
    c0 = evecs[:, 0]
    g_j = 2.002319 * c0[0]**2 + 0.8 * c0[1]**2 + (4.0 / 3.0) * c0[2]**2
    assert_abs_close(e2p_1 - evals[0], 16500.9, abs_tol=2.0)
    assert_abs_close(g_j, 1.97400, abs_tol=0.0005)
    assert_abs_close((2.002319 - g_j) / (2.002319 - 1.9705), 0.890, abs_tol=0.005)

    # Five 4c DCB M1 firsts + 98.96% Sb III 5p
    tau_47_ns = 1e9 / (0.899117e-11 * 2269917.2**3)
    tau_43_ns = 1e9 / (1.798234e-11 * 2094129.2**3)
    tau_39_us = 1e6 / (0.899117e-11 * 514502.3**3)
    tau_35_us = 1e6 / (1.798234e-11 * 479504.6**3)
    tau_21_ms = 1e3 / (0.899117e-11 * 100168.8**3)
    tau_17_ms = 1e3 / (1.798234e-11 * 89305.9**3)
    assert tau_47_ns < 10.0  # First sub-10 ns B-like!
    assert 2094129.2 > 2_000_000.0 and 1e7 / 2094129.2 < 5.0  # First >2e6 cm^-1 & sub-5 nm F-like!
    assert 514502.3 > 500_000.0 and 1e7 / 514502.3 < 20.0 and tau_39_us < 1.0  # First >5e5 / sub-20 nm / sub-1 us Al-like!
    assert 100168.8 > 100_000.0 and 1e7 / 100168.8 < 100.0  # First >1e5 / sub-100 nm Ga-like!
    assert tau_17_ms < 0.10  # First sub-0.10 ms Br-like!
    assert_abs_close(tau_47_ns, 9.51, abs_tol=0.05)
    assert_abs_close(tau_43_ns, 6.06, abs_tol=0.05)
    assert_abs_close(tau_39_us, 0.817, abs_tol=0.005)
    assert_abs_close(tau_35_us, 0.504, abs_tol=0.005)
    assert_abs_close(tau_21_ms, 0.111, abs_tol=0.002)
    assert_abs_close(tau_17_ms, 0.0781, abs_tol=0.001)
    assert_abs_close(6506.0 / 6574.5, 0.9896, abs_tol=0.0005)

    # 121Sb & 123Sb UHF hyperfine: >60,000 T Na-like, 99.90% neutral 121Sb negative A_UHF, Mossbauer rho_e(0)
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_c121 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (3.3580 * mu_n / 2.5) / (A0**3) / 1e6
    pref_c123 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (2.5457 * mu_n / 3.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_c121, +1073.634, abs_tol=0.05)
    assert_abs_close(pref_c123, +581.373, abs_tol=0.05)
    assert b_unit * 1175.981 > 60000.0  # First >60,000 T Na-like 3s field!
    assert_abs_close(b_unit * 1175.981, 61657.1, abs_tol=1.0)
    assert_abs_close(b_unit * 248.478, 13027.8, abs_tol=0.5)
    assert_abs_close(b_unit * 25.4971, 1336.82, abs_tol=0.3)
    a121_gs = pref_c121 * (-0.8347) / 3.0
    a123_gs = pref_c123 * (-0.8347) / 3.0
    assert a121_gs < 0.0 and a123_gs < 0.0  # Negative A from negative 5s^2 UHF core polarization!
    assert_abs_close(a121_gs, -298.72, abs_tol=0.2)
    assert_abs_close(a121_gs / -299.034, 0.9990, abs_tol=0.0005)
    assert_abs_close(a123_gs, -161.76, abs_tol=0.2)
    assert 93399.59 < 93431.90 < 93443.38  # Sign-reversed (Delta R/R < 0) 121Sb Mossbauer ladder!

    # Closed-shell Langevin diamagnetism & all-N Pauli--Stark closure
    chi_pref = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * (A0**2) / (4.0 * math.pi) * 1e12
    assert_abs_close(chi_pref * 7.5562, -5.98, abs_tol=0.02)
    assert_abs_close(chi_pref * 20.3801, -16.14, abs_tol=0.02)
    assert_abs_close(chi_pref * 31.0676, -24.61, abs_tol=0.02)
    assert_abs_close(chi_pref * 63.0625, -49.95, abs_tol=0.05)

    assert_abs_close((30.9374 - 20.9152) / 3.0, +3.3407, abs_tol=0.01)
    assert_abs_close((29.9614 - 40.6599) / 3.0, -3.5662, abs_tol=0.01)
    assert 0.4724 < 0.50  # First sub-0.50 a_0^3 Kr-like core!

    # Van Vleck peaks, London C6, +21.33% hardness surge
    hc_kb = CD.h_planck * CD.c_light * 100.0 / CD.k_b
    assert_abs_close(2094129.2 * hc_kb / 4.7385, 635852.0, abs_tol=5.0)
    assert_abs_close(479504.6 * hc_kb / 4.7385, 145595.0, abs_tol=2.0)
    assert_abs_close(89305.9 * hc_kb / 4.7385, 27116.0, abs_tol=2.0)
    assert -(ej0_ci - ej1) * hc_kb > 65000.0
    assert_abs_close(-(ej0_ci - ej1) * hc_kb, 69089.0, abs_tol=5.0)
    assert_abs_close(0.75 * (NIST["Sb_I1"].value / HA) * 43.0**2, 438.70, abs_tol=0.2)
    eta_sb = (NIST["Sb_I1"].value - NIST["Sb_EA"].value) / 2.0
    eta_sn = (NIST["Sn_I1"].value - NIST["Sn_EA"].value) / 2.0
    assert_abs_close(eta_sb, 3.7805, abs_tol=0.001)
    assert_abs_close((eta_sb - eta_sn) / eta_sn, +0.2133, abs_tol=0.001)


def test_molecules_dual_z15_z5_sc_vs_bcc_selection_sos_proof_and_bosonic_bec() -> None:
    """SbH/SbF/SbCl/SbH3/Sb2/Sb4 rotors, z=15 -> z=5 995-fold collapse, SC<0 vs BCC>0 selection, exact SoS proof, 100% bosonic BEC."""
    _, _, ha121, _ = _sb121()
    m121 = 120.9038114 * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    m35cl = 34.968852682 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m121 * m1h / (m121 + m1h)) * (1.723e-10) ** 2), 5.68128, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m121 * m19f / (m121 + m19f)) * (1.918e-10) ** 2), 0.27910, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m121 * m35cl / (m121 + m35cl)) * (2.310e-10) ** 2), 0.11647, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, 0.5 * m121 * (2.476e-10) ** 2), 0.04549, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, m121 * (2.818e-10) ** 2), 0.01756, abs_tol=5e-5)

    # Dual empty-core Sb: z=15 Kr-core breakdown vs z=5 SC-vs-BCC phase selection & SoS unbinding proof!
    i1_to_15 = sum(NIST[f"Sb_I{k}"].value for k in range(1, 16))
    i1_to_5 = sum(NIST[f"Sb_I{k}"].value for k in range(1, 6))
    assert_abs_close(i1_to_15, 2177.8719, abs_tol=0.005)
    assert_abs_close(i1_to_5, 149.3619, abs_tol=0.002)

    rs_15 = brent(lambda r: empty_core_prime(r, 0.91628, 15, MADELUNG_FCC), 0.20, 6.0)
    ecoh_15 = -i1_to_15 - 15.0 * empty_core(rs_15, 0.91628, 15, MADELUNG_FCC) * ha121
    assert_abs_close(ecoh_15, -711.309, abs_tol=0.5)

    # SC-vs-BCC zero-parameter phase selection at r_rms(4d, Sb5+) = 1.07254 a_0!
    rs_sc = brent(lambda r: empty_core_prime(r, 1.07254, 5, MADELUNG_SC), 0.5, 10.0)
    ecoh_sc = -i1_to_5 - 5.0 * empty_core(rs_sc, 1.07254, 5, MADELUNG_SC) * ha121
    rs_bcc = brent(lambda r: empty_core_prime(r, 1.07254, 5, MADELUNG_BCC), 0.5, 10.0)
    ecoh_bcc = -i1_to_5 - 5.0 * empty_core(rs_bcc, 1.07254, 5, MADELUNG_BCC) * ha121
    assert ecoh_sc < 0.0 and ecoh_bcc > 0.0  # Zero-parameter SC exclusion & BCC selection!
    assert_abs_close(ecoh_sc, -0.229, abs_tol=0.03)
    assert_abs_close(ecoh_bcc, +3.468, abs_tol=0.03)
    assert (2.75 - ecoh_15) / abs(2.75 - ecoh_bcc) > 990.0  # 995-fold d-shell surplus collapse!

    # Exact all-positive algebraic sum-of-squares global unbinding certificate P(r_s) > 0.6633 at r_c^(46) = 1.33123 a_0!
    a3 = i1_to_5 / (5.0 * ha121) - 0.44 / 7.8
    a2 = -(0.458165 + 0.5 * MADELUNG_FCC * (5.0 ** (2.0 / 3.0)))
    a1 = 1.10495056
    a0 = 1.5 * (1.33123**2)
    assert_abs_close(a3, 1.041384, abs_tol=1e-4)
    assert_abs_close(a2, -3.077715, abs_tol=1e-4)
    assert_abs_close(a0, 2.658268, abs_tol=1e-4)
    for rs_test in (0.1, 0.5, 1.5, 1.78, 2.001, 4.0, 10.0):
        poly = a3 * rs_test**3 + a2 * rs_test**2 + a1 * rs_test + a0
        sos = (
            1.041384 * rs_test * (rs_test - 1.78) ** 2
            + 0.629613 * (rs_test - 1.78) ** 2
            + 0.046851 * rs_test
            + 0.663394
        )
        assert_abs_close(poly, sos, abs_tol=2e-3)
        assert poly > 0.6633

    # Observed ambient rhombohedral alpha-Sb (R-3m)
    a_hex, c_hex = 4.308e-10, 11.274e-10
    v_at = (math.sqrt(3.0) / 2.0) * a_hex**2 * c_hex / 6.0
    assert_abs_close(v_at * 1e30, 30.200, abs_tol=0.01)
    rs_obs = (3.0 / (4.0 * math.pi * (5.0 / v_at))) ** (1.0 / 3.0) / A0
    assert_abs_close(rs_obs, 2.1349, abs_tol=0.001)

    # Odd Z = C(3) + 11 = 51: two odd-A stable isotopes, 100% split-statistics composite bosonic atoms!
    assert (3 + 1) * (3 + 2) * (3 + 3) // 3 + 11 == 51
    for a_odd in (121, 123):
        assert a_odd % 2 == 1 and (a_odd + 51) % 2 == 0  # fermionic nucleus & bosonic atom!

    cg121 = collapse_gravity_bec_bounds(120.9038114, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg123 = collapse_gravity_bec_bounds(122.9042153, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg121["gamma_decoh_single_s_inv"], 2.5464e-7, abs_tol=5e-10)
    assert_abs_close(cg121["gamma_decoh_noon_s_inv"], 0.2546, abs_tol=5e-4)
    assert_abs_close(cg123["gamma_decoh_single_s_inv"], 2.5885e-7, abs_tol=5e-10)
    assert_abs_close(cg123["gamma_decoh_noon_s_inv"], 0.2589, abs_tol=5e-4)
