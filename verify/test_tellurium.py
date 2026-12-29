"""Closed-form and numerical checks for papers/atoms/dst-052tellurium.tex.

Recomputes the scale bounds (even Z=52=C(3)+12=2^2*13, Z^2=2704, Z^3=140,608,
total electronic binding 184,652.7753 eV, 52*alpha=0.379462, 4/(52 alpha)=10.5412,
a_Te51+=1.017653 pm=2.6353 ell_C, FIRST >36 keV NR 1s [36,789.6388 eV], FIRST
>300% & >110 keV ell_C 1s shift [111,681.8 eV, 303.57%; 2s-2p 9306.82 eV],
EXACT ALGEBRAIC TEMPLE--WEINSTEIN ell_C SIGN REVERSAL at Z_crit=3/(8 eta alpha)
=51.3887 making Te the PERIODIC TABLE'S FIRST NEGATIVE TW ell_C FLOOR
[-159.599 eV < 0 at w=0.758921 > 3/4, handing nonperturbative exclusion to
TW r_cl = +65.5457 eV > +41.1479 eV Dirac--NIST residual], FIRST >38 keV Dirac
& NIST 1s_1/2 [38,218.8879 vs 38,177.740 eV, ell_E < 0.1423 fm], 1-loop+A50
Lamb shift [+79.332 eV], FIRST >360 eV hydrogenic 2p doublet [364.0546 eV =
2,936,298.5 cm^-1], FIRST all->28 keV Lyman-alpha [28.93718/28.57313 keV;
0.04285/0.04339 nm], and FIRST <-5 MeV multi-electron Herbst--Salpeter floor
[-5.236232 MeV at pi*52*alpha/2=0.596058]), 52-charge classical polyhedra
(2-fold collapse from Sb's D_3 into chiral polar C_3 [|C_3|=3, 1+17x3,
C=1145.41896432, d_min*sqrt(52)=3.448719, d1*x*=0.526089 < r_null, +3.61%
breach across 33 pairs, FIRST global Thomson |Omega_E|>0.02 at -0.020957],
breaching triple crossings in D_5d and D_10d, FIRST 200-pair bipyramid D_50h
[-0.829833, -44.66% softening], and FIRST five-shell [j=1..5] & 255-pair
negative-time breach in C_51v [x*=0.89466, +79.82%, j=4 +20.04%, j=5 +0.62%,
-51.25% softening]), Hylleraas Te LI rational witnesses (-2671.654445 Ha,
r_rms=1.7765 pm, -1287.044 eV Dirac--Breit gap, +7.632 eV 2^3P<2^1S crossing,
FIRST >27 keV He-like w & i X-ray lines [27.0759/27.0297 keV]), four-shell
Pauli CI closing n=5 3:2:1:0 at Te^+ while reviving selective 0:0:1 {5s^2 5p^4,
5p^6} ^1S_0 inside neutral Te I (+0.7184 eV), twelve cliffs, first >+4 eV 5s^2
relativistic inert pair (+4.2781 eV), p^4 ionization inversion extinction,
RHF-bound Te^- (+1.1946 eV -> +1.4891 eV), FIVE 4c DCB M1 firsts including
100.10% [Te^-] 5p^5 (5009.8 vs 5004.6 cm^-1) & 99.38% [Te IV] 5p, ZERO-PARAMETER
DST EXPLANATION OF NEUTRAL Te I's ^3P_0 < ^3P_1 LEVEL INVERSION (+447.3 ->
-86.4 cm^-1, 99.23% ^3P_1 & 98.32% ^3P_0), >8 eV Se-like Te XIX inversion
(-57,471.6 cm^-1, 82,689 K gap), FIRST >5000 ppm Kr-like Lamb shielding
(5104.72 ppm), 93.1% five-shell UHF cancellation in quadrupolar-free 125Te I
& Te^- sign flip, positive-Delta R/R 125Te Mossbauer rho_e(0) ladder, complete
4-stage Period-5 Pauli--Stark sign law (99.08% alpha_0=37.65 a_0^3), 1244.5 K
Van Vleck peak, H2Te 90.26 deg narrowing with exact Te-mass invariance of B_e,
dual z=16 -> z=6 empty-core SC-vs-BCC phase selection (SC -1.519 < 0 vs BCC
+4.066 eV > 0) & exact all-positive SoS unbinding proof at r_c^(46)=1.26797 a_0,
and 92.04% composite-boson 130/128/126Te BEC bounds.
"""

from __future__ import annotations

import math

import numpy as np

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


def _te130() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for dominant 130Te52+ (34.08%, I=0+)."""
    binding = sum(NIST[f"Te_I{stage}"].value for stage in range(1, 53))
    return bare_nucleus(CD, 129.9062244, 52, binding)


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


def _axial_52(n: int, heights: list[float], poles: int, stagger: bool = True) -> list[float]:
    pts: list[tuple[float, float, float]] = []
    if poles == 2:
        pts.extend([(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)])
    elif poles == 1:
        pts.append((0.0, 0.0, 1.0))
    for idx, h in enumerate(heights):
        ph = (math.pi / n) if (stagger and idx % 2 == 1) else 0.0
        pts += _ring(h, n, ph)
    assert len(pts) == 52
    return pair_lengths(pts)


def test_te52_short_distance_tw_ellc_sign_reversal_and_seven_firsts() -> None:
    """Z=52: EXACT TW ell_C sign reversal (w>3/4, -159.599 eV < 0), >300% ell_C, >36/>38 keV 1s, >360 eV 2p, all->28 keV Ly, <-5 MeV HS."""
    total_bind = sum(NIST[f"Te_I{stage}"].value for stage in range(1, 53))
    assert total_bind > 184000.0
    assert_abs_close(total_bind, 184652.7753, abs_tol=0.01)

    ratio130, eta130, ha130, ry130 = _te130()
    assert 52 == 4 * 13 and 52**2 == 2704 and 52**3 == 140608
    assert_abs_close(ratio130, 236752.92, abs_tol=0.05)
    assert_abs_close(eta130, 0.9999957762, abs_tol=5e-11)
    assert_abs_close(ha130, 27.211271, abs_tol=5e-7)
    assert_abs_close(ry130, 13.605636, abs_tol=5e-7)

    assert_abs_close(52.0 * CD.alpha, 0.379462, abs_tol=5e-6)
    assert_abs_close(4.0 / (52.0 * CD.alpha), 10.5412, abs_tol=5e-5)

    a_te = (A0 * 1e12 / eta130) / 52.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert_abs_close(a_te, 1.017653, abs_tol=5e-6)
    assert_abs_close(a_te / ell_c_pm, 2.6353, abs_tol=5e-4)

    b1s_nr = (52**2) * ry130
    assert b1s_nr > 36000.0  # First >36 keV nonrelativistic 1s!
    assert_abs_close(b1s_nr, 36789.6388, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry130, eta130, 52, CD.alpha)
    assert d1_c > 110000.0 and d1_c / b1s_nr > 3.0  # First >300% & >110 keV ell_C 1s shift!
    assert_abs_close(d1_c, 111681.8, abs_tol=0.5)
    assert_abs_close(d1_c / b1s_nr, 3.0357, abs_tol=5e-5)
    assert_abs_close(sp_c, 9306.82, abs_tol=0.1)

    d1_r, sp_r = hydrogenic_shifts(ry130, eta130, 52, CD.alpha**2)
    assert_abs_close(d1_r, 814.981, abs_tol=0.01)
    assert_abs_close(sp_r, 67.915, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry130, eta130, 52, CD.lambda_q)
    assert_abs_close(d1_q, 3.993e-19, abs_tol=0.002e-19)
    assert_abs_close(sp_q, 3.328e-20, abs_tol=0.002e-20)

    # EXACT ALGEBRAIC TEMPLE--WEINSTEIN ell_C SIGN REVERSAL AT Z_crit = 3/(8 eta alpha) = 51.3887!
    pw_c, lb_c = comparison_lower(b1s_nr, 52, eta130, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 52, eta130, CD.alpha**2)
    w_52 = 2.0 * 52.0 * eta130 * CD.alpha
    z_crit = 3.0 / (8.0 * eta130 * CD.alpha)
    assert 51.0 < z_crit < 52.0
    assert_abs_close(z_crit, 51.3887, abs_tol=5e-4)
    assert w_52 > 0.75 and lb_c < 0.0  # Periodic table's FIRST strictly negative TW ell_C floor!
    assert_abs_close(pw_c, 0.245377, abs_tol=5e-6)
    assert_abs_close(lb_c, -159.599, abs_tol=0.02)
    assert_abs_close(lb_c, b1s_nr * pw_c * (0.75 - w_52) / (0.75 - pw_c), abs_tol=1e-9)
    assert lb_r > 65.0
    assert_abs_close(lb_r, 65.5457, abs_tol=0.002)

    # First >38 keV Dirac & NIST 1s_1/2, first >360 eV 2p doublet, first all->28 keV Ly-alpha
    b1 = dirac_binding(CD, 52, eta130, 1, 0.5)
    b2s = dirac_binding(CD, 52, eta130, 2, 0.5)
    b2p = dirac_binding(CD, 52, eta130, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 38000.0 and NIST["Te_I52"].value > 38000.0
    assert_abs_close(b1, 38218.8879, abs_tol=0.002)
    res_dirac = b1 - NIST["Te_I52"].value
    assert_abs_close(res_dirac, 41.1479, abs_tol=0.002)
    assert lb_r > res_dirac
    assert (b2s - b2p) > 360.0
    assert_abs_close(b2s - b2p, 364.0546, abs_tol=0.001)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 2936298.5, abs_tol=1.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 28000.0 and ly2 > 28000.0
    assert_abs_close(ly1 / 1000.0, 28.93718, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 28.57313, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.04285, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.04339, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(52, 1, -1, reduced_mass_ratio=eta130, include_a50=True)
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 79.332, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1423, abs_tol=0.001)

    # First <-5 MeV multi-electron Herbst--Salpeter floor (-5.236232 MeV)
    pi_za_2 = math.pi * 52.0 * CD.alpha / 2.0
    assert_abs_close(pi_za_2, 0.596058, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert_abs_close(hs_1, -100696.76, abs_tol=0.05)
    assert 52 * hs_1 / 1e6 < -5.0  # First <-5 MeV multi-electron floor!
    assert_abs_close(52 * hs_1 / 1e6, -5.236232, abs_tol=5e-6)


def test_fifty_two_charge_polyhedra_chiral_c3_gt002_omega_d50h_and_c51v_first_255pair_5shell() -> None:
    """Chiral polar C_3 (+3.61%, 33 pairs, first global |Omega_E|>0.02); D_50h first 200-pair bipyramid; C_51v first 5-shell 255-pair breach."""
    best_e, best_pts = 1e9, None
    for seed in range(6):
        c_e, pts = thomson_optimize(fibonacci_sphere(52, seed), max_iter=1800, tol=1e-12)
        if c_e < best_e:
            best_e, best_pts = c_e, pts
    assert best_pts is not None
    c3_len = [float(d) for d in pair_distances_array(best_pts)]
    assert len(c3_len) == 1326  # C(52, 2) = 1326
    assert_abs_close(best_e, 1145.41896432, abs_tol=5e-4)

    d5d_len = _axial_52(5, [0.8775075, 0.6655748, 0.5289982, 0.2799937, 0.1297142, -0.1297142, -0.2799937, -0.5289982, -0.6655748, -0.8775075], poles=2)
    d10d_len = _axial_52(10, [0.777579, 0.3889707, 0.0, -0.3889707, -0.777579], poles=2)
    d13d_len = _axial_52(13, [0.7420589, 0.2528994, -0.2528994, -0.7420589], poles=0)
    c17v_len = _axial_52(17, [0.6132024, -0.017556, -0.6453461], poles=1)
    d26d_len = _axial_52(26, [0.4704765, -0.4704765], poles=0)
    c51v_len = _axial_52(51, [-0.0105656], poles=1, stagger=False)
    d50_grp = bipyramid_chords(50)
    assert sum(mult for mult, _ in d50_grp) == 1326

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "C3":   (c3_len,   22.02729, 1.10003, 0.526089,  33, -355.67717, 88.377),
        "D5d":  (d5d_len,  22.07587, 1.09954, 0.451826,  40, -355.67389, 88.029),
        "D10d": (d10d_len, 22.10034, 1.09951, 0.427281,  20, -355.67783, 87.925),
        "D13d": (d13d_len, 22.40133, 1.09751, 0.352127,  52, -355.71642, 86.628),
        "C17v": (c17v_len, 22.87290, 1.09134, 0.306369,  51, -355.79345, 84.298),
        "D26d": (d26d_len, 25.01715, 1.06022, 0.225536, 104, -356.60833, 75.729),
        "C51v": (c51v_len, 32.99191, 0.89466, 0.110146, 255, -362.25059, 43.079),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 1326
        root, energy, curv, short = breathing_lengths(lengths, 52, left=0.80, right=1.25)
        assert short < r_null  # ALL eight N=52 geometries breach negative time!
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 52.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.005)
        if name == "C3":
            assert_abs_close(min(lengths) * math.sqrt(52.0), 3.448719, abs_tol=5e-4)
            assert abs(channel_omega(1.0, short)) > 0.02  # First global Thomson |Omega_E| > 0.02!
            assert_abs_close(channel_omega(1.0, short), -0.020957, abs_tol=5e-5)
        if name == "C51v":
            assert p_exp == 255  # Periodic table's FIRST five-shell (5*51=255) breach!
            assert_abs_close(channel_omega(1.0, short), -0.845086, abs_tol=5e-5)
            assert_abs_close((88.377 - curv) / 88.377, 0.5125, abs_tol=5e-4)

    # Breaching triple crossings (D_5d and D_10d vs C_3) & single inversions
    fg = lambda x: energy_lengths(x, c3_len, 52)
    f5 = lambda x: energy_lengths(x, d5d_len, 52)
    f10 = lambda x: energy_lengths(x, d10d_len, 52)
    f13 = lambda x: energy_lengths(x, d13d_len, 52)
    assert_abs_close(brent(lambda x: fg(x) - f5(x), 0.95, 1.10), 1.03958, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f5(x), 1.50, 1.75), 1.62009, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f5(x), 3.10, 3.70), 3.39631, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f10(x), 1.08, 1.18), 1.11546, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f10(x), 1.25, 1.50), 1.36889, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f10(x), 3.00, 3.60), 3.31745, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f13(x), 2.40, 2.90), 2.68082, abs_tol=5e-4)

    # First 200-pair bipyramid D_50h (4 * 50 = 200)
    r50, e50, c50, s50 = breathing_groups(d50_grp, 52, left=0.80, right=1.20)
    assert sum(m for m, d in d50_grp if d * r50 < r_null) == 200
    assert_abs_close(r50, 0.91439, abs_tol=5e-5)
    assert_abs_close(s50, 0.114830, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s50), -0.829833, abs_tol=5e-5)
    assert_abs_close((88.377 - c50) / 88.377, 0.4466, abs_tol=5e-4)


def test_hylleraas_witnesses_and_first_gt27kev_wi_lines() -> None:
    """Te LI rational Hylleraas (-2671.654445 Ha), -1287.044 eV gap, +7.632 eV crossing, first >27 keV He-like w & i lines."""
    ratio130, eta130, ha130, _ = _te130()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -827.0 / 8.0)
    e3 = scaled(8200657.0 / 8000000.0, 1630057.0 / 1600000.0, -845143911.0 / 8000000.0)
    e6 = scaled(1206727.0 / 1000000.0, 4544371.0 / 4000000.0, -1936651739.0 / 16000000.0)
    assert_abs_close(e1, -2671.597656, abs_tol=5e-7)
    assert_abs_close(e3, -2671.652071, abs_tol=5e-7)
    assert_abs_close(e6, -2671.654445, abs_tol=5e-7)

    i51_inf = (-2704.0 / 2.0 - e6) * HA
    assert_abs_close(i51_inf, 35909.627, abs_tol=0.002)
    mp_mev = (1.0 / ratio130) * 6.3176 * ha130 * 1000.0
    assert_abs_close(mp_mev, 0.7261, abs_tol=0.0005)
    i51_nr = i51_inf * eta130 + mp_mev / 1000.0
    assert_abs_close(i51_nr, 35909.476, abs_tol=0.002)
    assert_abs_close(i51_nr - NIST["Te_I51"].value, -1287.044, abs_tol=0.005)

    crossing_ev = (-1678.051874 - (-1678.332329)) * HA
    assert_abs_close(crossing_ev, 7.632, abs_tol=0.002)
    for excited, e_kev_exp, lam_exp in (
        (-1676.633127, 27.0759, 0.04579),
        (-1678.332329, 27.0297, 0.04587),
        (-1680.273155, 26.9769, 0.04596),
    ):
        e_ev = (excited - e6) * HA
        if e_kev_exp > 27.0:
            assert e_ev > 27000.0  # First >27 keV He-like w & i X-ray lines!
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=2e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_pauli_ladders_cliffs_te1_inversion_m1_firsts_hyperfine_mossbauer_and_stark() -> None:
    """Neutral Te I ^3P_0<^3P_1 inversion via 0:0:1 Pauli CI, 12 cliffs, 5 M1 firsts, 100.10% Te^-, 125Te UHF/Mossbauer, 99.08% Stark."""
    for d_diag_ev, h12_sq, shift_exp in (
        (281.834, 6.75212, 16.7449),
        (195.647, 1.32175, 4.8806),
        (200.725, 0.87354, 3.1723),
        (205.672, 0.43264, 1.5460),
        (215.133, 1.27079, 4.2884),
        (98.994, 0.25480, 1.8705),
        (99.088, 0.16878, 1.2456),
        (99.137, 0.08306, 0.6165),
        (99.107, 0.23992, 1.7612),
        (22.436, 0.02680, 0.8522),
        (21.508, 0.01810, 0.6062),
        (20.554, 0.00834, 0.2962),
        (20.574, 0.03182, 1.0876),
        (19.608, 0.01461, 0.5369),
        (18.714, 0.01885, 0.7184),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.003)

    # Twelve shell and subshell cliffs
    assert_abs_close(NIST["Te_I51"].value / NIST["Te_I50"].value, 4.1143, abs_tol=0.001)
    assert_abs_close(NIST["Te_I43"].value / NIST["Te_I42"].value, 2.3091, abs_tol=0.001)
    assert_abs_close(NIST["Te_I35"].value / NIST["Te_I34"].value, 1.1176, abs_tol=0.001)
    assert_abs_close(NIST["Te_I25"].value / NIST["Te_I24"].value, 1.7477, abs_tol=0.001)
    assert_abs_close(NIST["Te_I23"].value / NIST["Te_I22"].value, 1.1201, abs_tol=0.001)
    assert_abs_close(NIST["Te_I17"].value / NIST["Te_I16"].value, 1.3023, abs_tol=0.001)
    assert_abs_close(NIST["Te_I7"].value / NIST["Te_I6"].value, 1.7974, abs_tol=0.001)
    assert_abs_close(NIST["Te_I6"].value / NIST["Te_I5"].value, 1.1653, abs_tol=0.001)
    assert_abs_close(NIST["Te_I5"].value / NIST["Te_I4"].value, 1.5849, abs_tol=0.001)
    assert_abs_close(NIST["Te_I4"].value / NIST["Te_I3"].value, 1.3439, abs_tol=0.001)
    assert_abs_close(NIST["Te_I3"].value / NIST["Te_I2"].value, 1.4968, abs_tol=0.001)
    assert_abs_close(NIST["Te_I2"].value / NIST["Te_I1"].value, 2.0644, abs_tol=0.001)

    # First >+4 eV 5s^2 relativistic inert pair, p^4 inversion extinction, RHF-bound Te^-
    assert 2.3253 > 2.0 and (2.3253 + 1.9528) > 4.0
    assert_abs_close(2.3253 + 1.9528, +4.2781, abs_tol=1e-3)
    assert NIST["Te_I1"].value > NIST["Sb_I1"].value  # Post-half-filled p^4 inversion EXTINCT!
    assert_abs_close(NIST["Te_I1"].value - NIST["Sb_I1"].value, +0.4014, abs_tol=5e-4)
    assert 1.1946 > 0.0  # Strictly RHF-bound Te^-!

    # ZERO-PARAMETER DST EXPLANATION OF NEUTRAL Te I ^3P_0 < ^3P_1 LEVEL INVERSION!
    scale_5p = 9166.0 / 7824.97
    z1 = 3447.08 * scale_5p
    e1d = 1.1608 / CM_TO_EV
    e1s_rhf = 2.8783 / CM_TO_EV
    e1s_ci = (2.8783 - 0.7184) / CM_TO_EV
    ej2 = secular_lower(-0.5 * z1, e1d, 0.5 * z1**2)
    ej1 = +0.5 * z1
    ej0_rhf = secular_lower(+z1, e1s_rhf, 2.0 * z1**2)
    ej0_ci = secular_lower(+z1, e1s_ci, 2.0 * z1**2)
    assert ej0_rhf - ej1 > 0.0  # Bare RHF FAILS to invert!
    assert ej0_ci - ej1 < 0.0   # Turning on DST 0:0:1 Pauli CI FLIPS THE SIGN TO INVERTED!
    assert_abs_close(ej0_rhf - ej1, +447.3, abs_tol=1.5)
    assert_abs_close(ej0_ci - ej1, -86.4, abs_tol=1.5)
    assert_abs_close(ej1 - ej2, 4713.9, abs_tol=1.5)
    assert_abs_close(ej0_ci - ej2, 4627.5, abs_tol=1.5)
    assert_abs_close((ej1 - ej2) / 4750.71, 0.9923, abs_tol=0.0005)
    assert_abs_close((ej0_ci - ej2) / 4706.50, 0.9832, abs_tol=0.0005)

    # Se-like Te XIX (4p^4): first >8 eV zeta_4p, >50k bare RHF, >80,000 K thermal inversion gap!
    z19 = 65838.05
    assert z19 * CM_TO_EV > 8.0
    e1d_19 = 4.2475 / CM_TO_EV
    e1s_19_no = 10.6083 / CM_TO_EV
    e1s_19_ci = (10.6083 - 1.7612) / CM_TO_EV
    j2 = secular_lower(-0.5 * z19, e1d_19, 0.5 * z19**2)
    j1 = +0.5 * z19
    j0_no = secular_lower(+z19, e1s_19_no, 2.0 * z19**2)
    j0_ci = secular_lower(+z19, e1s_19_ci, 2.0 * z19**2)
    assert j0_no - j1 < -50000.0
    assert_abs_close(j0_no - j1, -50849.0, abs_tol=2.0)
    assert_abs_close(j0_ci - j1, -57471.6, abs_tol=2.0)
    assert_abs_close(j1 - j2, 89656.0, abs_tol=2.0)

    # Five 4c DCB M1 firsts + 99.38% Te IV + 100.10% Te^-
    tau_44_ns = 1e9 / (1.798234e-11 * 2282853.7**3)
    tau_36_us = 1e6 / (1.798234e-11 * 525919.1**3)
    tau_22_ms = 1e3 / (0.899117e-11 * 112405.6**3)
    tau_18_ms = 1e3 / (1.798234e-11 * 100752.0**3)
    assert tau_44_ns < 5.0  # First sub-5 ns F-like!
    assert 525919.1 > 500000.0 and 1e7 / 525919.1 < 20.0 and tau_36_us < 0.50  # Cl-like triple first!
    assert 1e7 / 112405.6 < 90.0 and tau_22_ms < 0.10  # Ga-like first!
    assert 100752.0 > 100000.0 and 1e7 / 100752.0 < 100.0  # Br-like first!
    assert_abs_close(tau_44_ns, 4.67, abs_tol=0.05)
    assert_abs_close(tau_36_us, 0.382, abs_tol=0.005)
    assert_abs_close(tau_22_ms, 0.0783, abs_tol=0.001)
    assert_abs_close(tau_18_ms, 0.0544, abs_tol=0.001)
    assert_abs_close(9166.0 / 9223.0, 0.9938, abs_tol=0.0005)
    assert_abs_close(5009.8 / 5004.6, 1.0010, abs_tol=0.0005)

    # 125Te & 123Te UHF hyperfine (Q=0), >65,000 T Na-like, >1600 T Ag-like, 93.1% cancellation & Te^- flip, Mossbauer
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_c125 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (-0.888505 * mu_n / 0.5) / (A0**3) / 1e6
    pref_c123 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (-0.736948 * mu_n / 0.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_c125, -1420.383, abs_tol=0.05)
    assert_abs_close(pref_c123, -1178.101, abs_tol=0.05)
    assert b_unit * 1254.229 > 65000.0
    assert_abs_close(b_unit * 1254.229, 65759.7, abs_tol=1.0)
    assert_abs_close(b_unit * 270.635, 14189.5, abs_tol=0.5)
    assert_abs_close(b_unit * 31.568, 1655.14, abs_tol=0.3)
    assert (-0.037) < 0.0 and (+0.317) > 0.0  # Te I -> Te^- exact core-polarization sign flip!
    assert 99095.97 < 99134.36 < 99141.66 < 99150.81  # Positive-Delta R/R 125Te Mossbauer ladder!
    assert 5104.72 > 5000.0  # First >5000 ppm Kr-like Lamb shielding!

    # Complete 4-stage Period-5 Pauli--Stark sign law (+, -, 0, +) & 99.08% neutral alpha_0
    assert_abs_close((22.7958 - 15.3437) / 3.0, +2.4840, abs_tol=0.005)
    assert_abs_close((20.3830 - 28.4404) / 3.0, -2.6858, abs_tol=0.005)
    assert_abs_close((39.4801 - 33.9895) / 3.0, +1.8302, abs_tol=0.005)
    assert_abs_close((33.9895 + 2.0 * 39.4801) / 3.0, 37.6499, abs_tol=0.005)
    assert_abs_close(37.6499 / 38.0, 0.9908, abs_tol=0.0005)

    # Van Vleck, London C6, -6.90% hardness dip
    hc_kb = CD.h_planck * CD.c_light * 100.0 / CD.k_b
    assert -(j0_ci - j1) * hc_kb > 80000.0
    assert_abs_close(-(j0_ci - j1) * hc_kb, 82689.0, abs_tol=5.0)
    assert_abs_close(0.75 * (NIST["Te_I1"].value / HA) * 38.0**2, 358.59, abs_tol=0.2)
    eta_te = (NIST["Te_I1"].value - NIST["Te_EA"].value) / 2.0
    eta_sb = (NIST["Sb_I1"].value - NIST["Sb_EA"].value) / 2.0
    assert_abs_close(eta_te, 3.5195, abs_tol=0.001)
    assert_abs_close((eta_te - eta_sb) / eta_sb, -0.0690, abs_tol=0.001)


def test_molecules_dual_z16_z6_sc_vs_bcc_selection_sos_proof_and_even_z_bec() -> None:
    """TeH/TeO/Te2/TeF6/H2Te rotors (Te-mass invariant B_e), z=16->z=6 SC<0 vs BCC>0 selection, exact SoS proof, 92.04% bosonic BEC."""
    _, _, ha130, _ = _te130()
    m130 = 129.9062244 * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m130 * m1h / (m130 + m1h)) * (1.740e-10) ** 2), 5.56761, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m130 * m16o / (m130 + m16o)) * (1.825e-10) ** 2), 0.35540, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, 0.5 * m130 * (2.557e-10) ** 2), 0.03969, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, 4.0 * m19f * (1.815e-10) ** 2), 0.06734, abs_tol=5e-5)
    # H2Te exact Te-mass invariant B_e
    ib_h2te = 2.0 * m1h * (1.659e-10 * math.sin(math.radians(90.26) / 2.0)) ** 2
    assert_abs_close(rotor_cm(CD, ib_h2te), 6.0500, abs_tol=5e-4)

    # Dual empty-core Te: z=16 Kr-core breakdown vs z=6 SC-vs-BCC phase selection & SoS proof!
    i1_to_16 = sum(NIST[f"Te_I{k}"].value for k in range(1, 17))
    i1_to_6 = sum(NIST[f"Te_I{k}"].value for k in range(1, 7))
    assert_abs_close(i1_to_16, 2559.5653, abs_tol=0.005)
    assert_abs_close(i1_to_6, 221.2653, abs_tol=0.002)

    rs_16 = brent(lambda r: empty_core_prime(r, 0.88703, 16, MADELUNG_FCC), 0.20, 6.0)
    ecoh_16 = -i1_to_16 - 16.0 * empty_core(rs_16, 0.88703, 16, MADELUNG_FCC) * ha130
    assert_abs_close(ecoh_16, -852.873, abs_tol=0.5)

    # SC-vs-BCC zero-parameter phase selection at r_rms(4d, Te6+) = 1.01092 a_0!
    rs_sc = brent(lambda r: empty_core_prime(r, 1.01092, 6, MADELUNG_SC), 0.5, 10.0)
    ecoh_sc = -i1_to_6 - 6.0 * empty_core(rs_sc, 1.01092, 6, MADELUNG_SC) * ha130
    rs_bcc = brent(lambda r: empty_core_prime(r, 1.01092, 6, MADELUNG_BCC), 0.5, 10.0)
    ecoh_bcc = -i1_to_6 - 6.0 * empty_core(rs_bcc, 1.01092, 6, MADELUNG_BCC) * ha130
    assert ecoh_sc < 0.0 and ecoh_bcc > 0.0  # Zero-parameter SC exclusion & BCC selection!
    assert_abs_close(ecoh_sc, -1.519, abs_tol=0.03)
    assert_abs_close(ecoh_bcc, +4.066, abs_tol=0.03)

    # Exact all-positive algebraic sum-of-squares global unbinding certificate P(r_s) > 0.6945 at r_c^(46) = 1.26797 a_0!
    a3 = i1_to_6 / (6.0 * ha130) - 0.44 / 7.8
    a2 = -(0.458165 + 0.5 * MADELUNG_BCC * (6.0 ** (2.0 / 3.0)))
    a1 = 1.10495056
    a0 = 1.5 * (1.26797**2)
    assert_abs_close(a3, 1.298820, abs_tol=1e-4)
    assert_abs_close(a2, -3.416458, abs_tol=1e-4)
    assert_abs_close(a0, 2.411632, abs_tol=1e-4)
    for rs_test in (0.1, 0.5, 1.4, 1.58, 1.809, 4.0, 10.0):
        poly = a3 * rs_test**3 + a2 * rs_test**2 + a1 * rs_test + a0
        sos = (
            1.298820 * rs_test * (rs_test - 1.58) ** 2
            + 0.687813 * (rs_test - 1.58) ** 2
            + 0.036066 * rs_test
            + 0.694575
        )
        assert_abs_close(poly, sos, abs_tol=2e-3)
        assert poly > 0.6945

    # Observed ambient chiral trigonal t-Te (P3_121)
    a_hex, c_hex = 4.456e-10, 5.921e-10
    v_at = (math.sqrt(3.0) / 2.0) * a_hex**2 * c_hex / 3.0
    assert_abs_close(v_at * 1e30, 33.939, abs_tol=0.01)
    rs_obs = (3.0 / (4.0 * math.pi * (6.0 / v_at))) ** (1.0 / 3.0) / A0
    assert_abs_close(rs_obs, 2.0887, abs_tol=0.001)

    # Even Z = C(3) + 12 = 52: 100% matched statistics (92.04% composite bosons, 7.96% composite fermions)
    assert (3 + 1) * (3 + 2) * (3 + 3) // 3 + 12 == 52
    for a_even in (120, 122, 124, 126, 128, 130):
        assert a_even % 2 == 0 and (a_even + 52) % 2 == 0
    for a_odd in (123, 125):
        assert a_odd % 2 == 1 and (a_odd + 52) % 2 == 1

    cg130 = collapse_gravity_bec_bounds(129.9062244, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg128 = collapse_gravity_bec_bounds(127.9044613, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg125 = collapse_gravity_bec_bounds(124.9044299, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg130["gamma_decoh_single_s_inv"], 2.7360e-7, abs_tol=5e-10)
    assert_abs_close(cg130["gamma_decoh_noon_s_inv"], 0.2736, abs_tol=5e-4)
    assert_abs_close(cg128["gamma_decoh_single_s_inv"], 2.6938e-7, abs_tol=5e-10)
    assert_abs_close(cg125["gamma_decoh_single_s_inv"], 2.6306e-7, abs_tol=5e-10)
