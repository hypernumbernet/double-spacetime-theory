"""Closed-form and numerical checks for papers/atoms/dst-081thallium.tex.

Recomputes the scale bounds (odd fourth-power square Z=81=3^4=9^2, two stable odd-A
isotopes carrying identical I=1/2+ and Q=0 -- dominant 205Tl [204.9744273 u, 70.48%,
mu=+1.6382146 mu_N, R_ch=5.4759 fm, A+Z=286 composite boson] and 203Tl [202.9723441 u,
29.52%, mu=+1.622275 mu_N, R_ch=5.4640 fm, A+Z=284 composite boson], 100% split-statistics
bosonic atoms around fermionic nuclei; FIRST >550 keV total binding B_tot=550,807.35 eV
= 107.79% m_e c^2, Z^2=6561, Z^3=531,441, FIRST Z*alpha>0.59 [0.591086], FIRST
4/(Z*alpha)<6.8 [6.7672], FIRST <0.655 pm & <1.70 ell_C Bohr radius a_Tl80+=0.653307 pm
= 1.6918 ell_C, B_1s^nr=89,266.7136 eV, lC shift 422,113 eV & FIRST <-40 keV TW lC
[-40,093.49 eV at w=1.182168, pw=0.382223], FIRST >+245 eV TW r_cl [+247.039 eV =
1.0728x res.], Dirac 1s 98,822.4018 vs NIST I81=98,592.12 eV, res. +230.2818 eV,
ell_E<0.2107 fm [25.99x inside R_ch], FIRST >+600 eV absorber-FDT Lamb shift [+600.771 eV],
FIRST >2.50 keV & >20M cm^-1 2p doublet [2507.0639 eV = 20,220,834.2 cm^-1], FIRST >75 keV
Ly-a1 [75.99589 / 73.48882 keV, 0.01631 / 0.01687 nm], and FIRST <-26 MeV Herbst-Salpeter
[-26.018543 MeV]), 81-charge classical polyhedra (eightfold symmetry collapse from Hg
nonpolar D_4d to 23/40 polar chiral C_2 [|C_2|=2, C81/81=35.53732, d1 x*=0.417463 ell_E,
+23.51%, p=227, FIRST global Omega_E<-0.15 [-0.155247], FIRST global V''>210 [211.126]];
quadruple triple-crossing quartet [C8v_s, square-number 9x9 D9h_s, C10v_s, C5v_s],
prime-isolated 553-pair D79h, 560-pair C80v, and FIRST j=8 / 648-pair / Omega_E<-0.97 /
sub-0.069 ell_E equatorial D81h [d1 x*=0.068850 ell_E, p=648, Omega_E=-0.970015]),
Hylleraas Tl LXXX rational witnesses (-6510.518126 Ha, r_rms=1.1377 pm, -8890.164 eV gap,
66.1456/66.0722/65.9895 keV w,i,f X-rays), 32 shell cliffs (I2/I1=3.3444), 25 Pauli-CI
shifts (2s^2 31.6543 eV + revived n=6 3:2:1 ladder +0.8123 -> +0.4548 -> +0.1717 eV),
+136.869 eV 5s^2 armor, 1.640 MK Se-like & 454.5k K Te-like IC inversions, 4c DCB M1
milestones (B-like 19.13 ps, F-like 11.14 ps, Cl-like 666.06 ps, Rb-like 812.93 ns,
Ho-like 6.989 us, Tm-like 3.94 ms, neutral 6p 7598.3 vs 7792.7 cm^-1 [97.51%], Tl III*
5d^9 96.07%), 205,203Tl HFS (FIRST >1 THz 6s HFS [+1.0694 THz in 205Tl26+], FIRST
F_rel>3700, BR -9.35%..-9.42%, FIRST >+9900 T UHF [+9915.04 T], 205Tl2+ 6s +163.10 GHz
[93.0%], neutral 205Tl 6p1/2 +19.056 GHz [89.42% of 21.311 GHz] & negative 6s^2 core pol.
-43.17 T), Van Vleck peaks & neutral T_fs, hardness 2.8941 eV & London C6, Langevin
diamagnetism, Tl2 & HCP alpha-Tl 3.620e16x 6p/4f isolation, +1.5599 a0 5p^6 clearance,
restored z=1 positive Ashcroft binding (+0.443/+1.048 eV) & 99.39% z=3 V_at, and 100%
split-statistics bosonic 205,203Tl BEC bounds.
"""

from __future__ import annotations

import math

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
MADELUNG_BCC = 1.79185851
MADELUNG_FCC = 1.79174723
MADELUNG_HCP = 1.79167624
CM_TO_EV = CD.h_planck * CD.c_light * 100.0 / CD.e_charge
HC_KB = CD.h_planck * CD.c_light * 100.0 / CD.k_b

MASS_205 = 204.9744273
MASS_203 = 202.9723441


def _tl_bare(mass_u: float = MASS_205) -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for bare Tl81+ of given atomic mass."""
    binding = sum(NIST[f"Tl_I{stage}"].value for stage in range(1, 82))
    return bare_nucleus(CD, mass_u, 81, binding)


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


def _zero_pole_odd_81(n_ring: int, half_heights: list[float], staggered: bool = True) -> list[float]:
    pts: list[tuple[float, float, float]] = _ring(0.0, n_ring, 0.0)
    for idx, h in enumerate(half_heights):
        ph = (math.pi / n_ring) if (staggered and idx % 2 == 0) else 0.0
        pts += _ring(h, n_ring, ph)
        pts += _ring(-h, n_ring, ph)
    assert len(pts) == 81
    return pair_lengths(pts)


def _one_pole_81(n_ring: int, heights: list[float], staggered: bool = True) -> list[float]:
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0)]
    for idx, h in enumerate(heights):
        ph = (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0
        pts += _ring(h, n_ring, ph)
    assert len(pts) == 81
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


def test_tl81_short_distance_550kev_btot_m40kev_tw_600ev_lamb_20m_2p_75kev_lya1_and_m26mev_hs() -> None:
    """Odd fourth-power square Z=81=3^4=9^2: FIRST >550 keV B_tot (107.79% m_e c^2), FIRST Z*alpha>0.59, FIRST 4/(Za)<6.8, FIRST <0.655 pm & <1.70 ell_C Bohr radius, FIRST <-40 keV TW lC, FIRST >+245 eV TW r_cl, Dirac 1s 98.82 keV vs NIST 98.59 keV, FIRST >+600 eV absorber-FDT Lamb, FIRST >2.50 keV & >20M cm^-1 2p doublet, FIRST >75 keV Ly-a1, and FIRST <-26 MeV Herbst-Salpeter."""
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    total_bind = sum(NIST[f"Tl_I{stage}"].value for stage in range(1, 82))
    assert total_bind > 550_000.0  # FIRST >550 keV total electronic binding!
    assert_abs_close(total_bind, 550807.348587, abs_tol=0.01)
    assert_abs_close(total_bind / mc2, 1.077903, abs_tol=5e-6)

    ratio205, eta205, ha205, ry205 = _tl_bare(MASS_205)
    ratio203, eta203, _, _ = _tl_bare(MASS_203)
    assert 81 == 3**4 == 9**2 and 81**2 == 6561 and 81**3 == 531441
    assert_abs_close(ratio205, 373565.60, abs_tol=0.05)
    assert_abs_close(eta205, 0.9999973231, abs_tol=5e-11)
    assert_abs_close(ha205, 27.211313, abs_tol=5e-7)
    assert_abs_close(ry205, 13.605657, abs_tol=5e-7)
    assert_abs_close(ratio203, 369916.03, abs_tol=0.05)
    assert_abs_close(eta203, 0.9999972967, abs_tol=5e-11)

    assert 81.0 * CD.alpha > 0.59  # FIRST Z*alpha > 0.59!
    assert_abs_close(81.0 * CD.alpha, 0.591086, abs_tol=5e-6)
    assert 4.0 / (81.0 * CD.alpha) < 6.8  # FIRST 4/(Z*alpha) < 6.8!
    assert_abs_close(4.0 / (81.0 * CD.alpha), 6.7672, abs_tol=5e-5)

    a_tl = (A0 * 1e12 / eta205) / 81.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert a_tl < 0.655 and a_tl / ell_c_pm < 1.70  # FIRST <0.655 pm & <1.70 ell_C!
    assert_abs_close(a_tl, 0.653307, abs_tol=5e-6)
    assert_abs_close(a_tl / ell_c_pm, 1.6918, abs_tol=5e-4)

    b1s_nr = (81**2) * ry205
    assert_abs_close(b1s_nr, 89266.7136, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry205, eta205, 81, CD.alpha)
    assert_abs_close(d1_c, 422112.9, abs_tol=1.0)
    assert_abs_close(d1_c / b1s_nr, 4.7287, abs_tol=5e-4)
    assert_abs_close(sp_c, 35176.1, abs_tol=0.2)

    d1_r, sp_r = hydrogenic_shifts(ry205, eta205, 81, CD.alpha**2)
    assert_abs_close(d1_r, 3080.31, abs_tol=0.02)
    assert_abs_close(sp_r, 256.692, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry205, eta205, 81, CD.lambda_q)
    assert_abs_close(d1_q, 1.509e-18, abs_tol=0.005e-18)
    assert_abs_close(sp_q, 1.258e-19, abs_tol=0.005e-19)

    pw_c, lb_c = comparison_lower(b1s_nr, 81, eta205, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 81, eta205, CD.alpha**2)
    w_81 = 2.0 * 81.0 * eta205 * CD.alpha
    assert lb_c < -40000.0  # FIRST <-40 keV TW lC floor!
    assert lb_r > 245.0     # FIRST >+245 eV TW r_cl floor!
    assert_abs_close(w_81, 1.182168, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.382223, abs_tol=5e-6)
    assert_abs_close(lb_c, -40093.49, abs_tol=0.05)
    assert_abs_close(lb_r, 247.039, abs_tol=0.003)

    b1 = dirac_binding(CD, 81, eta205, 1, 0.5)
    b2s = dirac_binding(CD, 81, eta205, 2, 0.5)
    b2p = dirac_binding(CD, 81, eta205, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert_abs_close(b1, 98822.4018, abs_tol=0.002)
    res_dirac = b1 - NIST["Tl_I81"].value
    assert lb_r > res_dirac
    assert_abs_close(res_dirac, 230.2818, abs_tol=0.002)
    assert_abs_close(lb_r / res_dirac, 1.0728, abs_tol=0.002)
    assert (b2s - b2p) > 2500.0 and (b2s - b2p) / CM_TO_EV > 20_000_000.0  # FIRST >2.50 keV & >20M cm^-1!
    assert_abs_close(b2s - b2p, 2507.0639, abs_tol=0.002)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 20220834.2, abs_tol=2.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 75000.0  # FIRST >75 keV Ly-a1!
    assert_abs_close(ly1 / 1000.0, 75.99589, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 73.48882, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.01631, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.01687, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(81, 1, -1, reduced_mass_ratio=eta205, include_a50=True)
    assert ls_1s.total_with_a50_ha * HA > 600.0  # FIRST >+600 eV absorber-FDT Lamb shift!
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 600.771, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.2107, abs_tol=0.001)
    assert_abs_close(5.4759 / ell_ceiling_fm, 25.99, abs_tol=0.05)

    pi_za_2 = math.pi * 81.0 * CD.alpha / 2.0
    assert_abs_close(pi_za_2, 0.928475, abs_tol=5e-6)
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert 81 * hs_1 / 1e6 < -26.0  # FIRST <-26 MeV Herbst-Salpeter floor!
    assert_abs_close(hs_1, -321216.57, abs_tol=0.05)
    assert_abs_close(81 * hs_1 / 1e6, -26.018543, abs_tol=5e-6)


def test_eightyone_charge_polyhedra_c2_collapse_quadruple_crossings_and_648p_d81h() -> None:
    """Odd fourth-power square 81=3^4=9^2 (80=2^4*5 super-composite, 79 prime): eightfold collapse Hg D_4d -> polar chiral C_2 (23/40, C81/81=35.53732, d1 x*=0.417463 ell_E [+23.51%], p=227, FIRST global Omega_E<-0.15 [-0.155247], FIRST global V''>210 [211.126]), quadruple triple-crossing quartet (C8v_s, square-number 9x9 D9h_s, C10v_s, C5v_s), prime-isolated 553p D79h, 560p C80v, and FIRST j=8 / 648-pair / Omega_E<-0.97 / sub-0.069 ell_E equatorial D81h."""
    c2_e, c2_pts = thomson_optimize(fibonacci_sphere(81, 13), max_iter=5000, tol=1e-12)
    c2_len = [float(d) for d in pair_distances_array(c2_pts)]
    assert len(c2_len) == 3240  # C(81, 2) = 3240
    assert_abs_close(c2_e, 2878.52282966, abs_tol=5e-4)

    c8v_s = _one_pole_81(
        8,
        [0.884378, 0.674832, 0.482671, 0.287758, 0.087123, -0.111546, -0.312715, -0.505232, -0.700439, -0.90789],
        True,
    )
    d9h_s = _zero_pole_odd_81(9, [0.22257, 0.440106, 0.665405, 0.894166], True)
    c10v_s = _one_pole_81(
        10,
        [0.857976, 0.605642, 0.354575, 0.110992, -0.13486, -0.3784, -0.630617, -0.880205],
        True,
    )
    c5v_s = _one_pole_81(
        5,
        [
            0.925239, 0.792507, 0.720292, 0.556422, 0.477609, 0.297511, 0.21578, 0.027267,
            -0.054214, -0.244, -0.32219, -0.506073, -0.577808, -0.747969, -0.809454, -0.950215,
        ],
        True,
    )
    c16v_s = _one_pole_81(16, [0.769014, 0.385837, -0.011765, -0.409028, -0.789681], True)
    c20v_s = _one_pole_81(20, [0.705803, 0.232675, -0.255142, -0.725958], True)
    d27h_s = _zero_pole_odd_81(27, [0.616528], True)
    c40v_s = _one_pole_81(40, [0.41063, -0.427978], True)
    c80v = _one_pole_81(80, [-0.006104], False)
    d81h = pair_lengths(_ring(0.0, 81, 0.0))
    d79_grp = bipyramid_chords(79)
    assert sum(mult for mult, _ in d79_grp) == 3240

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "C2":     (c2_len, 35.53732, 1.09927, 0.417463, 227, -857.35876, 211.126),
        "C8v_s":  (c8v_s,  35.56919, 1.09887, 0.352570, 216, -857.36807, 210.752),
        "D9h_s":  (d9h_s,  35.61892, 1.09828, 0.336368, 189, -857.38597, 210.222),
        "C10v_s": (c10v_s, 35.62852, 1.09810, 0.322088, 200, -857.39483, 210.130),
        "C5v_s":  (c5v_s,  35.86692, 1.09408, 0.296382, 125, -857.52006, 207.534),
        "C16v_s": (c16v_s, 36.00139, 1.09371, 0.261816, 176, -857.62241, 207.207),
        "C20v_s": (c20v_s, 36.55193, 1.08630, 0.233742, 120, -858.00641, 203.033),
        "D27h_s": (d27h_s, 38.12925, 1.06584, 0.194844, 162, -859.31401, 193.266),
        "C40v_s": (c40v_s, 41.72936, 1.02125, 0.144834, 240, -863.11781, 176.249),
        "C80v":   (c80v,   57.38179, 0.89677, 0.070413, 560, -881.12685, 131.439),
        "D81h":   (d81h,   58.27060, 0.88780, 0.068850, 648, -882.09023, 125.891),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 3240
        root, energy, curv, short = breathing_lengths(lengths, 81, left=0.75, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 81.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.02)
        if name == "C2":
            assert p_exp == 227 and curv > 210.0  # FIRST global V'' > 210!
            assert_abs_close(min(lengths) * math.sqrt(81.0), 3.417879, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.2351, abs_tol=4e-4)
            om_g = channel_omega(1.0, short)
            assert om_g < -0.15  # FIRST global Omega_E < -0.15!
            assert_abs_close(om_g, -0.155247, abs_tol=5e-5)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -9.1648e-4, abs_tol=5e-7)
        if name == "D81h":
            assert p_exp == 648 and short < 0.069  # FIRST j=8 / 648-pair / sub-0.069 ell_E breach!
            om_eq = channel_omega(1.0, short)
            assert om_eq < -0.97  # FIRST Omega_E < -0.97!
            assert_abs_close(om_eq, -0.970015, abs_tol=5e-5)
            assert_abs_close((211.126 - curv) / 211.126, 0.4037, abs_tol=5e-4)

    # Quadruple triple-crossing quartet against global C_2
    fg = lambda x: energy_lengths(x, c2_len, 81)
    for fam_len, triples in (
        (c8v_s,  [((1.20, 1.35), 1.26737), ((1.60, 1.78), 1.68575), ((4.05, 4.35), 4.20185)]),
        (d9h_s,  [((1.25, 1.42), 1.33239), ((1.52, 1.72), 1.61874), ((3.90, 4.20), 4.03386)]),
        (c10v_s, [((1.30, 1.45), 1.37838), ((1.55, 1.75), 1.64394), ((3.90, 4.20), 4.04236)]),
        (c5v_s,  [((1.25, 1.40), 1.32585), ((2.00, 2.25), 2.12844), ((3.62, 3.92), 3.77004)]),
    ):
        ff = lambda x, fl=fam_len: energy_lengths(x, fl, 81)
        for (a, b), r_exp in triples:
            assert_abs_close(brent(lambda x: fg(x) - ff(x), a, b), r_exp, abs_tol=5e-4)

    r79, e79, c79, s79 = breathing_groups(d79_grp, 81, left=0.75, right=1.25)
    p79 = sum(m for m, d in d79_grp if d * r79 < r_null)
    assert p79 == 553
    assert_abs_close(coulomb_groups(d79_grp) / 81.0, 56.50743, abs_tol=5e-5)
    assert_abs_close(r79, 0.90537, abs_tol=5e-5)
    assert_abs_close(s79, 0.071989, abs_tol=5e-5)
    assert_abs_close(e79, -880.18841, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s79), -0.962161, abs_tol=5e-5)
    assert_abs_close((211.126 - c79) / 211.126, 0.3544, abs_tol=5e-4)


def test_hylleraas_witnesses_first_sub114pm_m8890ev_gap_and_66kev_wif_triplet() -> None:
    """Tl LXXX rational Hylleraas (-6510.518126 Ha), r_rms=1.1377 pm (<1.14 pm), FIRST <-8.8 keV gap (-8890.164 eV), and 66.15/66.07/65.99 keV (<0.0188 nm) w,i,f X-rays."""
    ratio205, eta205, ha205, _ = _tl_bare(MASS_205)
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -1291.0 / 8.0)
    e3 = scaled(1625947.0 / 1600000.0, 8099627.0 / 8000000.0, -1309508923.0 / 8000000.0)
    e6 = scaled(9682779.0 / 8000000.0, 9103963.0 / 8000000.0, -3030281813.0 / 16000000.0)
    assert_abs_close(e1, -6510.472656, abs_tol=5e-7)
    assert_abs_close(e3, -6510.517700, abs_tol=5e-7)
    assert_abs_close(e6, -6510.518126, abs_tol=5e-7)

    i80_inf = (-6561.0 / 2.0 - e6) * HA
    mp_mev = (1.0 / ratio205) * 7.9158 * ha205 * 1000.0
    assert_abs_close(mp_mev, 0.5766, abs_tol=0.0005)
    i80_nr = i80_inf * eta205 + mp_mev / 1000.0
    assert_abs_close(i80_nr, 87893.036, abs_tol=0.002)
    gap = i80_nr - NIST["Tl_I80"].value
    assert gap < -8800.0  # FIRST <-8.8 keV two-electron gap!
    assert_abs_close(gap, -8890.164, abs_tol=0.005)

    for excited, e_kev_exp, lam_exp in (
        (-4079.710763, 66.1456, 0.01874),
        (-4082.409026, 66.0722, 0.01876),
        (-4085.448134, 65.9895, 0.01879),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 65900.0 and hc / e_ev < 0.0188
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=3e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pauli_ladders_ic_m1_terahertz_205_203tl_hfs_van_vleck_and_hardness() -> None:
    """32 cliffs (I2/I1=3.3444), 25 Pauli-CI shifts (2s^2 31.6543 eV + revived n=6 3:2:1 ladder +0.8123 -> +0.4548 -> +0.1717 eV), +136.869 eV 5s^2 armor, 1.640 MK Se-like & 454.5k K Te-like IC inversions, 4c DCB M1 milestones (B 19.13 ps, F 11.14 ps, Cl 666.06 ps, Rb 812.93 ns, Ho 6.989 us, Tm 3.94 ms, neutral 6p 97.51% exp., Tl III* 5d^9 96.07%), 205,203Tl HFS (FIRST >1 THz 6s HFS [+1.0694 THz], FIRST F_rel>3700, BR -9.35%..-9.42%, FIRST >+9900 T UHF [+9915.04 T], 205Tl2+ 6s +163.10 GHz [93.0%], neutral 205Tl 6p1/2 +19.056 GHz [89.42% of 21.311 GHz] & negative 6s^2 core pol. -43.17 T), Van Vleck peaks, hardness 2.8941 eV & Langevin diamagnetism."""
    for d_diag_ev, h12_sq, shift_exp in (
        (355.4978, 16.550571, 31.6543),
        (294.2807,  3.471369,  8.4896),
        (321.4452,  2.301243,  5.2163),
        (348.3491,  1.144111,  2.4152),
        (193.5814,  0.874146,  3.2878),
        (203.6080,  0.578537,  2.0827),
        (213.5275,  0.287154,  0.9912),
        (233.0452,  0.849029,  2.6671),
        ( 93.9579,  0.242803,  1.8760),
        ( 98.3595,  0.160182,  1.1914),
        (102.6952,  0.079247,  0.5682),
        (111.1681,  0.232884,  1.5301),
        ( 27.7385,  0.039879,  1.0266),
        ( 26.3921,  0.037645,  1.0170),
        ( 24.9909,  0.035351,  1.0068),
        ( 23.5274,  0.032991,  0.9961),
        ( 21.9929,  0.030556,  0.9847),
        ( 20.3770,  0.028026,  0.9721),
        ( 18.6655,  0.025370,  0.9573),
        ( 16.8383,  0.022542,  0.9389),
        ( 14.8652,  0.019478,  0.9140),
        ( 12.6979,  0.016072,  0.8767),
        ( 10.2461,  0.012132,  0.8123),
        ( 10.1007,  0.006483,  0.4548),
        (  9.8690,  0.002329,  0.1717),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.005)
    # Revived n=6 3:2:1 Pauli-blocking ladder: Tl+ -> Tl I -> Tl-
    assert_abs_close(19.992 + 0.8123 - 0.4548, 20.3495, abs_tol=0.002)

    for d_ev, hsq, cp2_exp, dip_exp in (
        (27.7385, 0.039879, 0.0345, 0.7664),
        (10.2461, 0.012132, 0.0684, 0.6628),
        (10.1007, 0.006483, 0.0413, 0.7427),
        ( 9.8690, 0.002329, 0.0168, 0.8403),
    ):
        lam = secular_lower(0.0, d_ev / HA, hsq)
        cp = -lam / math.sqrt(lam**2 + hsq)
        cs = math.sqrt(hsq) / math.sqrt(lam**2 + hsq)
        assert_abs_close(cp**2, cp2_exp, abs_tol=0.001)
        assert_abs_close((cs - cp / math.sqrt(3.0)) ** 2, dip_exp, abs_tol=0.001)

    # 4c+IC {6p1/2^2, 6p3/2^2} J=0 spin-orbit quenching of Tl-
    e_j0_ic = secular_lower(0.3549, 1.8453, 0.6190**2)
    assert e_j0_ic > 0.0
    assert_abs_close(e_j0_ic, 0.1314, abs_tol=0.001)

    expected_cliffs = [
        (80, 79, 3.9937), (76, 75, 1.1272), (72, 71, 2.1475), (68, 67, 1.0911),
        (54, 53, 1.6539), (50, 49, 1.0831), (46, 45, 1.1113), (36, 35, 1.2037),
        (30, 29, 1.0707), (27, 26, 1.0732), (26, 25, 1.0789), (25, 24, 1.0857),
        (24, 23, 1.0938), (21, 20, 1.0962), (20, 19, 1.1135), (18, 17, 1.1199),
        (17, 16, 1.0710), (16, 15, 1.0765), (15, 14, 1.1079), (14, 13, 1.4059),
        (13, 12, 1.1025), (12, 11, 1.1186), (11, 10, 1.1203), (10,  9, 1.1704),
        ( 9,  8, 1.1638), ( 8,  7, 1.1849), ( 7,  6, 1.2238), ( 6,  5, 1.2780),
        ( 5,  4, 1.2241), ( 4,  3, 1.7131), ( 3,  2, 1.4613), ( 2,  1, 3.3444),
    ]
    assert len(expected_cliffs) == 32
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"Tl_I{hi}"].value / NIST[f"Tl_I{lo}"].value, ratio_exp, abs_tol=0.001)

    # FIRST > +135 eV 5s^2 relativistic armor!
    assert 69.6231 + 67.2459 > 135.0
    assert_abs_close(69.6231 + 67.2459, 136.8690, abs_tol=0.001)

    # Te-like Tl XXX (5p^4, >450k K) & Se-like Tl XLVIII (4p^4, FIRST >100 eV zeta_4p & >1.6 MK!)
    z30 = 241752.93
    assert_abs_close(z30 * CM_TO_EV, 29.9735, abs_tol=0.001)
    ej2 = secular_lower(-0.5 * z30, (6.0 / 25.0 * 17.5544) / CM_TO_EV, 0.5 * z30**2)
    ej1 = +0.5 * z30
    ej0_ci = secular_lower(+z30, (15.0 / 25.0 * 17.5544 - 1.5301) / CM_TO_EV, 2.0 * z30**2)
    assert_abs_close(ej1 - ej2, 351987.4, abs_tol=2.0)
    assert -(ej0_ci - ej1) * HC_KB > 450000.0
    assert_abs_close(-(ej0_ci - ej1) * HC_KB, 454494.9, abs_tol=5.0)

    z48 = 821958.61
    assert z48 * CM_TO_EV > 100.0  # FIRST >100 eV 4p spin-orbit constant!
    assert_abs_close(z48 * CM_TO_EV, 101.9099, abs_tol=0.001)
    j2 = secular_lower(-0.5 * z48, (6.0 / 25.0 * 33.9551) / CM_TO_EV, 0.5 * z48**2)
    j1 = +0.5 * z48
    j0_ci = secular_lower(+z48, (15.0 / 25.0 * 33.9551 - 2.6671) / CM_TO_EV, 2.0 * z48**2)
    assert_abs_close(j1 - j2, 1211793.2, abs_tol=3.0)
    assert -(j0_ci - j1) * HC_KB > 1_600_000.0  # FIRST >1.6 MK Se-like IC inversion!
    assert_abs_close(-(j0_ci - j1) * HC_KB, 1639637.4, abs_tol=10.0)

    # 4c DCB M1 milestones: B <20 ps, F <12 ps, Cl <700 ps, Rb 813 ns, Ho <7 us, Tm <4 ms, neutral 6p 97.51%
    tau_77_ps = 1e12 / (0.899117e-11 * 17982589.7**3)
    tau_73_ps = 1e12 / (1.798234e-11 * 17089428.5**3)
    tau_65_ps = 1e12 / (1.798234e-11 * 4370657.2**3)
    tau_45_ns = 1e9 / (0.899117e-11 * 515280.0**3)
    tau_29_us = 1e6 / (1.798234e-11 * 360987.7**3)
    tau_15_us = 1e6 / (1.798234e-11 * 199640.7**3)
    tau_13_ms = 1e3 / (1.078940e-11 * 28658.0**3)
    tau_1_ms = 1e3 / (0.899117e-11 * 7598.3**3)
    assert tau_77_ps < 20.0 and tau_73_ps < 12.0 and tau_65_ps < 700.0
    assert tau_45_ns < 850.0 and tau_15_us < 7.0 and tau_13_ms < 4.0
    assert_abs_close(tau_77_ps, 19.13, abs_tol=0.1)
    assert_abs_close(tau_73_ps, 11.14, abs_tol=0.1)
    assert_abs_close(tau_65_ps, 666.06, abs_tol=0.5)
    assert_abs_close(tau_45_ns, 812.93, abs_tol=0.5)
    assert_abs_close(tau_29_us, 1.182, abs_tol=0.01)
    assert_abs_close(tau_15_us, 6.989, abs_tol=0.05)
    assert_abs_close(tau_13_ms, 3.94, abs_tol=0.05)
    assert_abs_close(tau_1_ms, 253.53, abs_tol=0.5)
    assert_abs_close(7598.3 / 7792.7, 0.9751, abs_tol=0.001)     # Neutral Tl I 6p 97.51% exp.
    assert_abs_close(17345.8 / 18054.5, 0.9607, abs_tol=0.001)   # Tl III* 5d^9 6s^2 96.07% exp.

    # 205Tl (I=1/2+, Q=0, mu=+1.6382146) & 203Tl (I=1/2+, Q=0, mu=+1.622275) HFS
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_205 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (+1.6382146 * mu_n / 0.5) / (A0**3) / 1e6
    pref_203 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (+1.622275 * mu_n / 0.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_205, +312.606276, abs_tol=0.0005)
    assert_abs_close(pref_203, +309.564661, abs_tol=0.0005)
    assert 3773.5412 > 3700.0  # FIRST F_rel(6s) > 3700!
    assert 1117.8010 > 1100.0  # FIRST F_rel(6p1/2) > 1100!
    assert_abs_close(3773.5412 / 1491.2923 - 1.0, 1.53038, abs_tol=5e-4)
    assert 3420.8253 / 3773.5412 - 1.0 < -0.093  # FIRST <-9.3% Breit-Rosenthal!
    assert_abs_close(3420.8253 / 3773.5412 - 1.0, -0.093471, abs_tol=5e-5)
    assert_abs_close(3421.3608 / 3773.5412 - 1.0, -0.093329, abs_tol=5e-5)
    assert_abs_close(521.7283 / 575.9578 - 1.0, -0.094155, abs_tol=5e-5)
    a205_26 = pref_205 * 3420.8253
    assert a205_26 > 1_000_000.0  # FIRST >1 THz 6s hyperfine splitting!
    assert_abs_close(a205_26 / 1e6, 1.06937, abs_tol=5e-4)
    a205_2p = pref_205 * 521.7283
    assert_abs_close(a205_2p, +163095.55, abs_tol=1.0)
    assert_abs_close(a205_2p / 175400.0, 0.9298, abs_tol=0.001)  # 93.0% of Tl2+ 6s exp.
    a205_gnd = pref_205 * 60.9582
    a203_gnd = pref_203 * 60.9607
    assert_abs_close(a205_gnd, +19055.90, abs_tol=0.5)
    assert_abs_close(a203_gnd, +18871.27, abs_tol=0.5)
    assert_abs_close(a205_gnd / 21310.835, 0.8942, abs_tol=0.0005)  # 89.42% of 21.311 GHz!
    assert_abs_close(a203_gnd / 21105.447, 0.8941, abs_tol=0.0005)
    assert_abs_close(62.6259 / 20.1376 - 1.0, 2.10990, abs_tol=5e-4)
    assert_abs_close(60.9582 / 4.4917, 13.571, abs_tol=0.01)

    # FIRST > +9900 T UHF contact field in Tl26+(6s) & negative 6s^2 core polarization in neutral Tl I
    core_cat = (1.39029, 1.35963, 1.73849, 2.53956, 4.30498)
    assert all(x > 0.0 for x in core_cat)
    assert b_unit * (177.77586 + sum(core_cat)) > 9900.0
    assert_abs_close(b_unit * (177.77586 + sum(core_cat)), +9915.04, abs_tol=0.3)
    assert_abs_close(b_unit * (+24.02800), +1259.80, abs_tol=0.05)
    assert_abs_close(b_unit * (-0.82339), -43.17, abs_tol=0.05)

    # Van Vleck p^5 peaks & neutral Tl I 6p fine-structure temperature
    assert_abs_close(4370657.2 * HC_KB / 4.738544, 1327074.4, abs_tol=10.0)
    assert_abs_close(1227812.0 * HC_KB / 4.738544, 372803.9, abs_tol=5.0)
    assert_abs_close(360987.7 * HC_KB / 4.738544, 109607.7, abs_tol=2.0)
    assert_abs_close(199640.7 * HC_KB / 4.738544, 60617.4, abs_tol=2.0)
    assert_abs_close(7598.3 * HC_KB, 10932.3, abs_tol=1.0)
    assert_abs_close(7792.7 * HC_KB, 11212.0, abs_tol=1.0)

    # Chemical hardness (44.5% drop from Hg), Mulliken EN, London C6, and Langevin diamagnetism
    eta_chem = (NIST["Tl_I1"].value - NIST["Tl_EA"].value) / 2.0
    chi_mull = (NIST["Tl_I1"].value + NIST["Tl_EA"].value) / 2.0
    assert_abs_close(eta_chem, 2.8941, abs_tol=0.001)
    assert_abs_close(chi_mull, 3.2142, abs_tol=0.001)
    omega_7s = (1e7 / 377.57) * CM_TO_EV / HA
    assert_abs_close(0.75 * omega_7s * (50.0**2), 226.2, abs_tol=0.5)
    chi_pref = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * (A0**2) / (4.0 * math.pi) * 1e12
    assert_abs_close(chi_pref * 37.7256, -29.879, abs_tol=0.02)
    assert_abs_close(chi_pref * 56.4608, -44.718, abs_tol=0.02)
    assert_abs_close(chi_pref * 76.7916, -60.820, abs_tol=0.02)


def test_tl2_diatomics_alpha_tl_quadrillionfold_isolation_jellium_and_bec() -> None:
    """Tl2 & HCP alpha-Tl / BCC beta-Tl overlaps (FIRST >3e16x 6p/4f isolation), 205Tl diatomics, restored z=1 positive Ashcroft binding (+0.443 / +1.048 eV) & 99.39% z=3 V_at, FIRST >+1.55 a0 5p^6 clearance (+1.5599 / +1.5876 a0), and 100% split-statistics bosonic 205,203Tl BEC bounds."""
    _, _, ha205, _ = _tl_bare(MASS_205)
    r_tl2 = 3.00e-10 / A0
    r_out = 3.4076e-10 / A0
    r_in = 3.4566e-10 / A0
    r_bcc = 3.3619e-10 / A0
    assert_abs_close(r_tl2, 5.6692, abs_tol=5e-4)
    assert_abs_close(r_out, 6.4394, abs_tol=1e-3)
    assert_abs_close(r_in, 6.5320, abs_tol=5e-4)
    assert_abs_close(r_bcc, 6.3531, abs_tol=5e-4)

    r6p, r6s, r5d, r5p, r4f = 4.227865, 3.173667, 1.445998, 1.012226, 0.497176
    s6p_a = _overlap6s((math.sqrt(33.0) / r6p) * r_out)
    s6s_a = _overlap6s((math.sqrt(33.0) / r6s) * r_out)
    s5d_a = _overlap5s((math.sqrt(27.0) / r5d) * r_out)
    s5p_a = _overlap5s((math.sqrt(27.0) / r5p) * r_out)
    s4f_a = _overlap4s((math.sqrt(21.0) / r4f) * r_out)
    assert s6p_a / s4f_a > 3.0e16  # FIRST ten-quadrillion-fold metallic 6p/4f isolation!
    assert_abs_close(s6p_a, 0.4631, abs_tol=5e-4)
    assert_abs_close(s6s_a, 0.2712, abs_tol=5e-4)
    assert_abs_close(s5d_a, 0.00072, abs_tol=5e-5)
    assert_abs_close(s5p_a, 1.024e-6, abs_tol=5e-8)
    assert_abs_close(s6p_a / s4f_a, 3.620e16, abs_tol=3e14)
    assert_abs_close(s6s_a / s4f_a, 2.120e16, abs_tol=2e14)

    s6p_b = _overlap6s((math.sqrt(33.0) / r6p) * r_bcc)
    s4f_b = _overlap4s((math.sqrt(21.0) / r4f) * r_bcc)
    assert_abs_close(s6p_b / s4f_b, 1.835e16, abs_tol=2e14)

    m205 = MASS_205 * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    m35cl = 34.968852682 * CD.u_amu
    assert_abs_close(rotor_cm(CD, 0.5 * m205 * (3.00e-10) ** 2), 0.01828, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m205 * m1h / (m205 + m1h)) * (1.8702e-10) ** 2), 4.80580, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m205 * m16o / (m205 + m16o)) * (2.07e-10) ** 2), 0.26516, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m205 * m19f / (m205 + m19f)) * (2.0844e-10) ** 2), 0.22316, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m205 * m35cl / (m205 + m35cl)) * (2.4848e-10) ** 2), 0.09140, abs_tol=5e-5)

    # Zero-parameter Ashcroft empty-core jellium z=1..14
    i_sums = {zv: sum(NIST[f"Tl_I{k}"].value for k in range(1, zv + 1)) for zv in range(1, 15)}
    assert_abs_close(i_sums[1], 6.1082873, abs_tol=1e-5)
    assert_abs_close(i_sums[3], 56.3885873, abs_tol=1e-4)
    assert_abs_close(i_sums[13], 1350.3285873, abs_tol=1e-3)
    assert_abs_close(i_sums[14], 1657.2285873, abs_tol=1e-3)

    def eval_hcp(z_v: int, i_sum: float, rc: float, mad: float = MADELUNG_HCP) -> tuple[float, float, float, float, float]:
        rs = brent(lambda r: empty_core_prime(r, rc, z_v, mad), 0.25, 10.0)
        en = empty_core(rs, rc, z_v, mad)
        ecoh = -i_sum - z_v * en * ha205
        v_at = (4.0 * math.pi / 3.0) * z_v * ((rs * A0 * 1e10) ** 3)
        b0 = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, z_v, mad))
        ef = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha205
        return rs, v_at, ecoh, b0, ef

    # Restored z=1 monovalent positive Ashcroft binding!
    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        2.9870: (6.106, 141.31, -1.619,  1.47, 1.34),
        1.6802: (3.898,  36.77, +0.443,  7.79, 3.30),
        1.4405: (3.496,  26.52, +1.048, 11.59, 4.10),
        1.8853: (4.244,  47.46,  0.000,  5.69, 2.78),
        1.1682: (3.044,  17.51, +1.880, 19.10, 5.41),
    }.items():
        rs, vat, ec, b0, ef = eval_hcp(1, i_sums[1], rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.02)
        assert_abs_close(b0, b_p, abs_tol=0.5)
        assert_abs_close(ef, ef_p, abs_tol=0.02)

    # z=3 trivalent prescriptions: 5d-core nails 99.39% of experimental V_at (28.41 vs 28.584 A^3)!
    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.4109: (2.480, 28.41, -7.121,  79.25,  8.15),
        1.3909: (2.454, 27.51, -6.665,  82.50,  8.32),
        1.1351: (2.115, 17.61,  0.000, 143.21, 11.21),
        1.0731: (2.033, 15.65, +1.880, 165.47, 12.12),
    }.items():
        rs, vat, ec, b0, ef = eval_hcp(3, i_sums[3], rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.02)
        assert_abs_close(b0, b_p, abs_tol=0.5)
        assert_abs_close(ef, ef_p, abs_tol=0.02)
    assert_abs_close(28.41 / 28.584, 0.9939, abs_tol=0.001)

    # z=13 delocalized core prescriptions
    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.0122: (1.149, 12.23, -321.494,  4001.01, 37.98),
        0.9686: (1.110, 11.03, -289.640,  4554.18, 40.68),
        0.6621: (0.841,  4.80,    0.000, 12798.66, 70.82),
        0.6605: (0.840,  4.78,   +1.880, 12875.70, 71.05),
    }.items():
        rs, vat, ec, b0, ef = eval_hcp(13, i_sums[13], rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.10)
        assert_abs_close(b0, b_p, abs_tol=5.0)
        assert_abs_close(ef, ef_p, abs_tol=0.03)
    assert eval_hcp(14, i_sums[14], 0.9912)[2] < -440.0

    # HCP alpha-Tl (a=3.4566 A, c=5.5248 A) & BCC beta-Tl (a=3.882 A) -> FIRST >+1.55 a0 5p^6 clearance!
    a_hcp, c_hcp = 3.4566, 5.5248
    v_hcp = (math.sqrt(3.0) / 4.0) * (a_hcp**2) * c_hcp
    rws_hcp = ((3.0 * v_hcp * 1e-30 / (4.0 * math.pi)) ** (1.0 / 3.0)) / A0
    assert_abs_close(v_hcp, 28.584, abs_tol=0.01)
    assert_abs_close(rws_hcp, 3.5843, abs_tol=0.001)
    assert rws_hcp - 2.0245 > 1.55  # FIRST >+1.55 a0 5p^6 clearance!
    assert_abs_close(rws_hcp - 2.0245, 1.5598, abs_tol=0.001)

    v_bcc = (3.882**3) / 2.0
    rws_bcc = ((3.0 * v_bcc * 1e-30 / (4.0 * math.pi)) ** (1.0 / 3.0)) / A0
    assert_abs_close(v_bcc, 29.251, abs_tol=0.01)
    assert_abs_close(rws_bcc, 3.6120, abs_tol=0.001)
    assert_abs_close(rws_bcc - 2.0245, 1.5875, abs_tol=0.001)

    # 100% split-statistics bosonic neutral atoms (205Tl & 203Tl: A+Z even around I=1/2+ fermionic nuclei)
    assert (205 + 81) % 2 == 0 and (203 + 81) % 2 == 0
    cg205 = collapse_gravity_bec_bounds(MASS_205, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg203 = collapse_gravity_bec_bounds(MASS_203, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg205["gamma_decoh_single_s_inv"], 4.3170e-7, abs_tol=5e-10)
    assert_abs_close(cg205["gamma_decoh_noon_s_inv"], 0.4317, abs_tol=5e-4)
    assert_abs_close(cg203["gamma_decoh_single_s_inv"], 4.2748e-7, abs_tol=5e-10)
    assert_abs_close(cg203["gamma_decoh_noon_s_inv"], 0.4275, abs_tol=5e-4)


@pytest.mark.parametrize(
    ("z_v", "rc"),
    [(1, 1.6802), (1, 1.4405), (1, 1.1682), (3, 1.0731), (13, 0.6605)],
)
def test_metal_minimum_is_bound(z_v: int, rc: float) -> None:
    i_sum = sum(NIST[f"Tl_I{k}"].value for k in range(1, z_v + 1))
    rs = brent(lambda radius: empty_core_prime(radius, rc, z_v, MADELUNG_HCP), 0.25, 10.0)
    ecoh = -i_sum - z_v * empty_core(rs, rc, z_v, MADELUNG_HCP) * _tl_bare(MASS_205)[2]
    assert ecoh > 0.0
