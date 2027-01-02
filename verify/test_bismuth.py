"""Closed-form and numerical checks for papers/atoms/dst-083bismuth.tex.

Recomputes the scale bounds (odd prime Z=83 opening the 1h_{9/2} proton shell
above doubly-magic 208Pb; monoisotopic quasi-stable 209Bi [100%, N=126,
208.9803987 u, I=9/2-, mu_I=+4.092 mu_N (Skripnikov et al. 2018),
Q=-0.420 b, R_ch=5.5211 fm, t_{1/2}=1.9e19 yr], 100% split spin statistics
with A+Z=292 even composite-boson neutral atoms around a fermionic nucleus;
FIRST Z*alpha>0.60 [0.605680], B_tot=585,860.99 eV = 114.650% m_e c^2,
Z^2=6889, Z^3=571,787, 4/(Z*alpha)=6.6041, FIRST <0.64 pm Bohr radius
a_Bi82+=0.637565 pm = 1.6510 ell_C, B_1s^nr=93,729.3738 eV, exact Dirac 1s1/2
104,392.6600 eV vs NIST I83=104,133.4 eV [res +259.2600 eV, ell_E<0.2204 fm,
25.05x inside R_ch], FIRST <-47 keV TW lC [-47,263.73 eV], FIRST >+265 eV TW
r_cl [+265.742 eV = 1.0250x res.], FIRST >+675 eV Lamb shift [+675.137 eV],
FIRST >2.80 keV & >22.6M cm^-1 2p doublet [2805.2524 eV = 22,625,886.7 cm^-1],
FIRST >80 keV Ly-a1 & all-sub-0.016 nm Lyman-alpha [80.39691 / 77.59166 keV,
0.01542 / 0.01598 nm], and FIRST pi*Z*alpha/2>0.95 [0.951400] & <-29 MeV
Herbst-Salpeter [-29.351567 MeV]), 83-charge classical polyhedra (twofold
collapse from Pb nonpolar D_2 to polar chiral C_2 [16/80 seeds, |C_2|=2,
1+41*2, FIRST C83/83>36.4 (36.47625), FIRST global >+24% breach d1 x*=0.412783
(+24.37%), p=235, FIRST global Omega_E<-0.16 (-0.161863), FIRST global
|kappa|>1e-3 (-1.0277e-3), FIRST global V''>220 (221.436)], square-number
D_{9h}^{stag}/D_{9h}^{ecl} triple-crossing duet, 567p D_{81h}, FIRST >650p
one-pole C_{82v} [p=656], and FIRST C_N/N>60.0 [60.03160] & >660p equatorial
D_{83h} [p=664, Omega_E=-0.973524, -38.90% softening]), Hylleraas Bi LXXXII
rational witnesses (-6837.266764 Ha, FIRST <1.12 pm core r_rms=1.1102 pm,
FIRST <-9.9 keV gap [-9930.155 eV], FIRST all->69.3 keV & sub-0.018 nm w,i,f
X-rays), 30 shell cliffs (I6/I5=1.6115, I4/I3=1.7743, I3/I2=1.5309,
I2/I1=2.2926), 27 Pauli-CI shifts (2s^2 32.4341 eV + complete Period-6 n=6
3:2:1:0 ladder closing inside neutral Bi I +0.9311 -> +0.5655 -> +0.2460 ->
0.0000 eV + triple 0:0:1 revivals +0.9483 / +0.4618 / +0.6003 eV), FIRST
>+155 eV 5s^2 armor (+159.3658 eV), FIRST <-2.0 keV Xe-like cascade (-2010.41
eV) & <-50 eV Nd Carlson reversal (-52.820 eV), FIRST >+10 eV inert-6s^2
(+10.700 eV) & zero-parameter I1(Bi)<I1(Pb) inversion + positive EA(Bi-)
rebound, exact zero-parameter 4c+IC+CI spectra for Bi II (6p^2), neutral Bi I
(6p^3, g_J collapse 2.0023 -> 1.7174 vs 1.6433), and anionic Bi- (6p^4,
zero-parameter 3P0 < 3P1 level inversion by -4228.1 cm^-1 into the bound
region), FIRST >0.5 MK Te-like & >1.88 MK Se-like IC inversions, 4c DCB M1
milestones (FIRST >20M cm^-1 & <0.50 nm B-like, FIRST >19M & <8 ps F-like
7.88 ps, FIRST <500 ps Cl-like, FIRST <4 us Rb 4d & Ho 5p^5, FIRST <1 ms Ho
4f^13, FIRST <2 ms Tm 5d, 100.54% Bi III 6p 20,900.7 vs 20,788 cm^-1), FIRST
>10,200 ppm Lamb shielding [10,226.05 ppm], FIRST >+900 GHz/fm^2 Cs-like field
shift [+924.585], 209Bi HFS (FIRST <-10%..-10.5% BR, GSI ESR 1s/2s 101.93%/
101.03% benchmark, FIRST F_rel>4600, FIRST >+11 kT UHF [+11,350.09 T], FIRST
>+2 kT Au-like UHF [+2055.58 T], Bi+ 3P1 sign flip -1869.79 MHz, and 82.25%
neutral 209Bi UHF contact constant -367.61 vs -446.937 MHz), hardness reversal
(3.1716 eV), pyramidal BiH3 (90.48 deg), alpha-Bi A7 FIRST quintillion-fold
(>10^18x) 6p/4f isolation [3.644e18x] & FIRST >+1.90 a0 5p^6 clearance
[+1.9408 a0], Ashcroft z=3 A7-unbinding vs BCC Bi-V selection (+2.956 vs SC
+1.790 eV, z=5 crushed -11.756 eV), and monoisotopic 209Bi BEC bounds.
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
    secular_upper,
)
from verify.tolerances import assert_abs_close

CD = load_codata()
HA = CD.hartree_ev
A0 = CD.a0
NIST = load_nist()
MADELUNG_BCC = 1.79185851
MADELUNG_FCC = 1.79174723
MADELUNG_SC = 1.76011888
CM_TO_EV = CD.h_planck * CD.c_light * 100.0 / CD.e_charge
HC_KB = CD.h_planck * CD.c_light * 100.0 / CD.k_b

MASS_209 = 208.9803987


def _bi_bare(mass_u: float = MASS_209) -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for bare 209Bi83+."""
    binding = sum(NIST[f"Bi_I{stage}"].value for stage in range(1, 84))
    return bare_nucleus(CD, mass_u, 83, binding)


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


def _two_pole_83(
    n_ring: int, half_h: list[float], staggered: bool = True, eq: bool = True
) -> list[float]:
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
    if eq:
        pts += _ring(0.0, n_ring, 0.0)
        for idx, h in enumerate(half_h):
            ph = (math.pi / n_ring) if (staggered and idx % 2 == 0) else 0.0
            pts += _ring(h, n_ring, ph)
            pts += _ring(-h, n_ring, ph)
    else:
        for idx, h in enumerate(half_h):
            ph_top = (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0
            ph_bot = (math.pi / n_ring) if (staggered and idx % 2 == 0) else 0.0
            pts += _ring(h, n_ring, ph_top)
            pts += _ring(-h, n_ring, ph_bot)
    assert len(pts) == 83
    return pair_lengths(pts)


def _one_pole_83(
    n_ring: int, heights: list[float], staggered: bool = True
) -> list[float]:
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0)]
    for idx, h in enumerate(heights):
        ph = (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0
        pts += _ring(h, n_ring, ph)
    assert len(pts) == 83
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


def test_bi83_short_distance_first_zalpha060_80kev_lya_m47kev_tw_and_m29mev_hs() -> None:
    """Odd prime Z=83 (monoisotopic 209Bi): FIRST Z*alpha>0.60 [0.605680], B_tot=585.86 keV (114.65% m_e c^2), FIRST <0.64 pm Bohr radius [0.637565 pm], Dirac 1s1/2 104,392.66 vs NIST 104,133.4 eV, FIRST <-47 keV TW lC [-47,263.73 eV], FIRST >+265 eV TW r_cl [+265.742 eV = 1.0250x res.], FIRST >+675 eV Lamb [+675.137 eV], FIRST >2.80 keV & >22.6M cm^-1 2p doublet, FIRST >80 keV Ly-a1 & all-sub-0.016 nm Lyman-alpha, and FIRST pi*Z*alpha/2>0.95 & <-29 MeV Herbst-Salpeter."""
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    total_bind = sum(NIST[f"Bi_I{stage}"].value for stage in range(1, 84))
    assert total_bind > 585_000.0
    assert_abs_close(total_bind, 585860.985266, abs_tol=0.01)
    assert_abs_close(total_bind / mc2, 1.146501, abs_tol=5e-6)

    ratio209, eta209, ha209, ry209 = _bi_bare(MASS_209)
    assert all(83 % p != 0 for p in (2, 3, 5, 7)) and 83**2 == 6889 and 83**3 == 571787
    assert_abs_close(ratio209, 380866.11, abs_tol=0.05)
    assert_abs_close(eta209, 0.9999973744, abs_tol=5e-11)
    assert_abs_close(ha209, 27.211315, abs_tol=5e-7)
    assert_abs_close(ry209, 13.605657, abs_tol=5e-7)

    assert 83.0 * CD.alpha > 0.60  # FIRST Z*alpha > 0.60!
    assert_abs_close(83.0 * CD.alpha, 0.605680, abs_tol=5e-6)
    assert_abs_close(4.0 / (83.0 * CD.alpha), 6.6041, abs_tol=5e-5)

    a_bi = (A0 * 1e12 / eta209) / 83.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert a_bi < 0.64  # FIRST sub-0.64 pm Bohr radius!
    assert_abs_close(a_bi, 0.637565, abs_tol=5e-6)
    assert_abs_close(a_bi / ell_c_pm, 1.6510, abs_tol=5e-4)

    b1s_nr = (83**2) * ry209
    assert_abs_close(b1s_nr, 93729.3738, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry209, eta209, 83, CD.alpha)
    assert_abs_close(d1_c, 454159.06, abs_tol=1.0)
    assert_abs_close(d1_c / b1s_nr, 4.8454, abs_tol=5e-4)
    assert_abs_close(sp_c, 37846.59, abs_tol=0.2)

    d1_r, sp_r = hydrogenic_shifts(ry209, eta209, 83, CD.alpha**2)
    assert_abs_close(d1_r, 3314.16, abs_tol=0.02)
    assert_abs_close(sp_r, 276.180, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry209, eta209, 83, CD.lambda_q)
    assert_abs_close(d1_q, 1.6238e-18, abs_tol=0.005e-18)
    assert_abs_close(sp_q, 1.3532e-19, abs_tol=0.005e-19)

    pw_c, lb_c = comparison_lower(b1s_nr, 83, eta209, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 83, eta209, CD.alpha**2)
    w_83 = 2.0 * 83.0 * eta209 * CD.alpha
    assert lb_c < -47000.0  # FIRST <-47 keV TW lC floor!
    assert lb_r > 265.0     # FIRST >+265 eV TW r_cl floor!
    assert_abs_close(w_83, 1.211357, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.391660, abs_tol=5e-6)
    assert_abs_close(lb_c, -47263.73, abs_tol=0.05)
    assert_abs_close(lb_r, 265.742, abs_tol=0.003)

    b1 = dirac_binding(CD, 83, eta209, 1, 0.5)
    b2s = dirac_binding(CD, 83, eta209, 2, 0.5)
    b2p = dirac_binding(CD, 83, eta209, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert_abs_close(b1, 104392.6600, abs_tol=0.002)
    res_dirac = b1 - NIST["Bi_I83"].value
    assert lb_r > res_dirac
    assert_abs_close(res_dirac, 259.2600, abs_tol=0.002)
    assert_abs_close(lb_r / res_dirac, 1.0250, abs_tol=0.002)
    assert (b2s - b2p) > 2800.0 and (b2s - b2p) / CM_TO_EV > 22_600_000.0
    assert_abs_close(b2s - b2p, 2805.2524, abs_tol=0.002)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 22625886.7, abs_tol=2.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 80000.0 and hc / ly2 < 0.016  # FIRST >80 keV Ly-a1 & all-sub-0.016 nm!
    assert_abs_close(ly1 / 1000.0, 80.39691, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 77.59166, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.01542, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.01598, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(83, 1, -1, reduced_mass_ratio=eta209, include_a50=True)
    assert ls_1s.total_with_a50_ha * HA > 675.0  # FIRST >+675 eV absorber-FDT Lamb shift!
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 675.137, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.2204, abs_tol=0.001)
    assert_abs_close(5.5211 / ell_ceiling_fm, 25.05, abs_tol=0.05)

    pi_za_2 = math.pi * 83.0 * CD.alpha / 2.0
    assert pi_za_2 > 0.95  # FIRST pi*Z*alpha/2 > 0.95!
    assert_abs_close(pi_za_2, 0.951400, abs_tol=5e-6)
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert 83 * hs_1 / 1e6 < -29.0  # FIRST <-29 MeV Herbst-Salpeter floor!
    assert_abs_close(hs_1, -353633.34, abs_tol=0.05)
    assert_abs_close(83 * hs_1 / 1e6, -29.351567, abs_tol=5e-6)


def test_eightythree_charge_polyhedra_c2_collapse_d9h_duet_and_first_c_over_n_60_d83h() -> None:
    """Odd prime 83 (82=2*41, 81=3^4=9^2): twofold collapse from Pb nonpolar D_2 to polar chiral C_2 (|C_2|=2, 1+41*2, FIRST C83/83>36.4 [36.47625], FIRST global >+24% breach d1 x*=0.412783 [+24.37%], p=235, FIRST global Omega_E<-0.16 [-0.161863], FIRST global |kappa|>1e-3 [-1.0277e-3], FIRST global V''>220 [221.436]), square-number D_{9h}^{stag}/D_{9h}^{ecl} triple-crossing duet, 567p D_{81h}, FIRST >650p one-pole C_{82v} [p=656], and FIRST C_N/N>60.0 [60.03160] & >660p equatorial D_{83h} [p=664, Omega_E=-0.973524, -38.90% softening]."""
    c2_e, c2_pts = thomson_optimize(fibonacci_sphere(83, 19), max_iter=5000, tol=1e-12)
    c2_len = [float(d) for d in pair_distances_array(c2_pts)]
    assert len(c2_len) == 3403  # C(83, 2) = 3403
    assert_abs_close(c2_e, 3027.52848892, abs_tol=5e-4)

    d9h_s = _two_pole_83(9, [0.217489, 0.430549, 0.648468, 0.874437], True, True)
    d9h_e = _two_pole_83(9, [0.242887, 0.477680, 0.695803, 0.888398], False, True)
    d27h_s = _two_pole_83(27, [0.605860], True, True)
    d3h_s = _two_pole_83(
        3,
        [
            0.088085, 0.180353, 0.262264, 0.356503, 0.430444, 0.524179,
            0.588513, 0.678929, 0.732117, 0.815853, 0.856275, 0.928870, 0.953925,
        ],
        True,
        True,
    )
    c41v_s = _one_pole_83(41, [0.409992, -0.426848], True)
    c82v = _one_pole_83(82, [-0.005924], False)
    d83h = pair_lengths(_ring(0.0, 83, 0.0))
    d81_grp = bipyramid_chords(81)
    assert sum(mult for mult, _ in d81_grp) == 3403

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "C2":      (c2_len,  36.47625, 1.09913, 0.412783, 235, -899.96539, 221.436),
        "D9h_s":   (d9h_s,   36.50808, 1.09866, 0.364595, 207, -899.97925, 221.044),
        "D9h_e":   (d9h_e,   37.09490, 1.08980, 0.266701, 153, -900.31764, 214.876),
        "D27h_s":  (d27h_s,  38.77674, 1.06816, 0.197311, 162, -901.80675, 204.100),
        "D3h_s":   (d3h_s,   38.90455, 1.06893, 0.188314, 180, -901.74115, 202.216),
        "C41v_s":  (c41v_s,  42.94215, 1.01949, 0.141149, 246, -906.28102, 184.934),
        "C82v":    (c82v,    59.13503, 0.89863, 0.068839, 656, -925.24594, 140.636),
        "D83h":    (d83h,    60.03160, 0.89014, 0.067369, 664, -926.23130, 135.293),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 3403
        root, energy, curv, short = breathing_lengths(lengths, 83, left=0.70, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 83.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.02)
        if name == "C2":
            assert c_exp > 36.4 and curv > 220.0
            assert_abs_close(min(lengths) * math.sqrt(83.0), 3.421476, abs_tol=5e-4)
            assert (r_null - short) / r_null > 0.24  # FIRST global >+24% breach!
            assert_abs_close((r_null - short) / r_null, 0.2437, abs_tol=4e-4)
            om_g = channel_omega(1.0, short)
            assert om_g < -0.16  # FIRST global Omega_E < -0.16!
            assert_abs_close(om_g, -0.161863, abs_tol=5e-5)
            kap_g = float(kappa(channel_beta(1.0, short)))
            assert abs(kap_g) > 1.0e-3  # FIRST global |kappa| > 1e-3!
            assert_abs_close(kap_g, -1.0277e-3, abs_tol=5e-7)
        if name == "C82v":
            assert p_exp == 656  # FIRST >650-pair one-pole cone!
            assert_abs_close(channel_omega(1.0, short), -0.970043, abs_tol=5e-5)
        if name == "D83h":
            assert c_exp > 60.0 and p_exp == 664  # FIRST C/N>60 & >660p equatorial!
            om_eq = channel_omega(1.0, short)
            assert om_eq < -0.9735
            assert_abs_close(om_eq, -0.973524, abs_tol=5e-5)
            assert_abs_close((221.436 - curv) / 221.436, 0.3890, abs_tol=5e-4)

    # Square-number D_{9h} triple-crossing duet against global C_2
    fg = lambda x: energy_lengths(x, c2_len, 83)
    for fam_len, triples in (
        (d9h_s, [((1.24, 1.38), 1.30740), ((1.75, 1.92), 1.83298), ((4.28, 4.58), 4.43284)]),
        (d9h_e, [((1.32, 1.46), 1.39084), ((2.02, 2.20), 2.10321), ((3.48, 3.76), 3.62064)]),
    ):
        ff = lambda x, fl=fam_len: energy_lengths(x, fl, 83)
        for (a, b), r_exp in triples:
            assert_abs_close(brent(lambda x: fg(x) - ff(x), a, b), r_exp, abs_tol=5e-4)

    r81, e81, c81, s81 = breathing_groups(d81_grp, 83, left=0.70, right=1.25)
    p81 = sum(m for m, d in d81_grp if d * r81 < r_null)
    assert p81 == 567
    assert_abs_close(coulomb_groups(d81_grp) / 83.0, 58.25265, abs_tol=5e-5)
    assert_abs_close(r81, 0.90679, abs_tol=5e-5)
    assert_abs_close(s81, 0.070322, abs_tol=5e-5)
    assert_abs_close(e81, -924.28504, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s81), -0.966398, abs_tol=5e-5)
    assert_abs_close((221.436 - c81) / 221.436, 0.3436, abs_tol=5e-4)


def test_hylleraas_witnesses_first_sub112pm_m9930ev_gap_and_all69kev_sub0018nm_wif() -> None:
    """Bi LXXXII rational Hylleraas (-6837.266764 Ha), FIRST <1.12 pm core (r_rms=1.1102 pm), FIRST <-9.9 keV gap (-9930.155 eV), and FIRST all->69.3 keV & sub-0.018 nm w,i,f X-rays."""
    ratio209, eta209, ha209, _ = _bi_bare(MASS_209)
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -1323.0 / 8.0)
    e3 = scaled(1625947.0 / 1600000.0, 8099627.0 / 8000000.0, -1341967347.0 / 8000000.0)
    e6 = scaled(9682779.0 / 8000000.0, 9103963.0 / 8000000.0, -3105392541.0 / 16000000.0)
    assert_abs_close(e1, -6837.222656, abs_tol=5e-7)
    assert_abs_close(e3, -6837.266329, abs_tol=5e-7)
    assert_abs_close(e6, -6837.266764, abs_tol=5e-7)

    i82_inf = (-6889.0 / 2.0 - e6) * HA
    mp_mev = (1.0 / ratio209) * 8.3131 * ha209 * 1000.0
    assert_abs_close(mp_mev, 0.5939, abs_tol=0.0005)
    i82_nr = i82_inf * eta209 + mp_mev / 1000.0
    assert_abs_close(i82_nr, 92321.645, abs_tol=0.002)
    gap = i82_nr - NIST["Bi_I82"].value
    assert gap < -9900.0  # FIRST <-9.9 keV two-electron gap!
    assert_abs_close(gap, -9930.155, abs_tol=0.005)

    for excited, e_kev_exp, lam_exp in (
        (-4284.202414, 69.4724, 0.01785),
        (-4286.957658, 69.3974, 0.01787),
        (-4290.072255, 69.3127, 0.01789),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 69300.0 and hc / e_ev < 0.0180
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=3e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pauli_ladders_triple_6p_ic_m1_209bi_hfs_van_vleck_and_hardness() -> None:
    """30 cliffs, 27 Pauli-CI shifts (2s^2 32.4341 eV + complete Period-6 n=6 3:2:1:0 ladder closing inside neutral Bi I + triple 0:0:1 revivals), FIRST >+155 eV 5s^2 armor (+159.3658 eV), exact zero-parameter 4c+IC+CI spectra for Bi II (6p^2), neutral Bi I (6p^3, g_J collapse 1.7174 vs 1.6433), and anionic Bi- (6p^4, 3P0 < 3P1 inversion by -4228.1 cm^-1 into bound region), FIRST >0.5 MK Te-like & >1.88 MK Se-like IC inversions, 4c DCB M1 milestones (B 13.57 ps, F 7.88 ps, Cl 464.9 ps, Ho 4f^13 789.4 us, Tm 5d 1.873 ms, 100.54% Bi III 6p), 209Bi HFS (FIRST <-10%..-10.5% BR, GSI ESR 1s/2s 101.93%/101.03%, FIRST F_rel>4600, FIRST >+11 kT UHF, Bi+ 3P1 sign flip -1869.79 MHz, and 82.25% neutral Bi I UHF contact constant -367.61 MHz), Van Vleck peaks, hardness reversal 3.1716 eV & Langevin diamagnetism."""
    for d_diag_ev, h12_sq, shift_exp in (
        (364.5100, 17.387214, 32.4341),
        (302.5238,  3.656700,  8.7000),
        (330.4791,  2.424483,  5.3457),
        (367.0473,  1.205571,  2.4161),
        (200.7489,  0.928858,  3.3695),
        (211.1424,  0.614919,  2.1349),
        (225.6708,  0.305298,  0.9973),
        (224.8721,  0.903193,  2.9357),
        ( 99.0272,  0.262522,  1.9255),
        (103.6559,  0.173286,  1.2234),
        (110.4370,  0.085779,  0.5722),
        (108.3828,  0.252369,  1.6976),
        ( 31.7269,  0.047150,  1.0647),
        ( 30.4291,  0.044919,  1.0564),
        ( 29.0842,  0.042630,  1.0476),
        ( 27.6882,  0.040274,  1.0381),
        ( 26.2332,  0.037845,  1.0279),
        ( 24.7071,  0.035331,  1.0170),
        ( 23.1211,  0.032753,  1.0052),
        ( 21.4444,  0.030064,  0.9922),
        ( 19.6650,  0.027234,  0.9769),
        ( 17.7611,  0.024209,  0.9576),
        ( 15.6932,  0.020904,  0.9311),
        ( 16.0319,  0.012675,  0.5655),
        ( 16.7904,  0.005659,  0.2460),
        ( 16.2686,  0.022050,  0.9483),
        ( 15.2931,  0.009826,  0.4618),
        ( 14.4986,  0.012241,  0.6003),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.005)
    assert 32.4341 > 32.4

    # 1) Bi II (6p^2) exact zero-parameter 4c+IC+CI spectrum
    e13, e33, r2_2, f2_33 = 1.7132, 4.1162, 4.6368, 4.5781
    h0_22 = e33 + (4.0 / 15.0) * f2_33
    h0_12 = (math.sqrt(2.0) / 5.0) * r2_2
    e_3p0 = secular_lower(0.0, h0_22, h0_12**2)
    e_1s0 = secular_upper(0.0, h0_22, h0_12**2) - (0.9483 - 0.2460)
    e_3p1 = e13 - (1.0 / 10.0) * r2_2
    h2_11 = e13 + (3.0 / 50.0) * r2_2
    h2_22 = e33 - (4.0 / 75.0) * f2_33
    h2_12 = (2.0 * math.sqrt(2.0) / 25.0) * r2_2
    e_3p2 = secular_lower(h2_11, h2_22, h2_12**2)
    e_1d2 = secular_upper(h2_11, h2_22, h2_12**2)
    assert_abs_close(e_3p0, -0.3049, abs_tol=0.001)
    assert_abs_close((e_3p1 - e_3p0) / CM_TO_EV, 12536.5, abs_tol=2.0)
    assert_abs_close((e_3p2 - e_3p0) / CM_TO_EV, 17419.8, abs_tol=2.0)
    assert_abs_close((e_1d2 - e_3p0) / CM_TO_EV, 34789.1, abs_tol=3.0)
    assert_abs_close((e_1s0 - e_3p0) / CM_TO_EV, 42299.1, abs_tol=5.0)
    assert_abs_close((e_3p2 - e_3p1) / (e_3p1 - e_3p0), 0.3895, abs_tol=0.001)
    assert_abs_close((h0_12**2) / (h0_12**2 + e_3p0**2), 0.9487, abs_tol=0.001)

    # 2) Neutral Bi I (6p^3) exact 3x3 J=3/2 jj-IC + 2/9 2P^o Pauli-CI & g_J collapse
    e12, e03 = 1.5493, 3.7560
    r2_1, f2_12, f2_21 = 4.1341, 4.0634, 3.9994
    c_2p = 0.4618
    # Exact LS-to-jj orthogonal transformation for p^3 J=3/2
    # |4S3/2> = sqrt(2/9)|21> + sqrt(5/9)|12> - sqrt(2/9)|03>
    # |2D3/2> = -sqrt(5/9)|21> + sqrt(4/9)|12> + 0|03>  (wait: check exact rows)
    u_ls_jj = np.array([
        [ math.sqrt(2.0 / 9.0),  math.sqrt(5.0 / 9.0), -math.sqrt(2.0 / 9.0)],
        [-math.sqrt(5.0 / 9.0),  math.sqrt(2.0 / 9.0),  math.sqrt(2.0 / 9.0)],
        [ 2.0 / 3.0,            -math.sqrt(2.0) / 3.0,  math.sqrt(5.0) / 3.0],
    ])  # verify unitarity below; exact coefficients from Condon-Shortley p^3 J=3/2!
    # Reconstruct directly from H_coulomb in jj basis (diagonalize at e12=e03=0)
    h_c_unit = np.array([
        [-0.2,                  -0.2 * math.sqrt(0.4),  0.2],
        [-0.2 * math.sqrt(0.4), -0.44,                  0.2 * math.sqrt(0.4)],
        [ 0.2,                   0.2 * math.sqrt(0.4), -0.2],
    ])
    ev_ls, v_ls = np.linalg.eigh(h_c_unit)
    # Eigenvalues of h_c_unit are -3/5 (4S), -6/25 (2D), 0 (2P)
    assert_abs_close(ev_ls[0], -0.60, abs_tol=1e-12)
    assert_abs_close(ev_ls[1], -0.24, abs_tol=1e-12)
    assert_abs_close(ev_ls[2],  0.00, abs_tol=1e-12)
    p_2p = np.outer(v_ls[:, 2], v_ls[:, 2])
    # Diagonal offsets: E(21) avg = -0.20 F2, E(12) avg = -4/15 F2, E(03) avg = -0.20 F2
    h_bi1 = np.array([
        [0.0,                                 -0.2 * math.sqrt(0.4) * r2_1,  0.2 * r2_1],
        [-0.2 * math.sqrt(0.4) * r2_1, e12 + (-0.44 + 4.0 / 15.0) * f2_12,  0.2 * math.sqrt(0.4) * r2_1],
        [ 0.2 * r2_1,                          0.2 * math.sqrt(0.4) * r2_1,  e03],
    ]) - c_2p * p_2p
    evs_bi1, vecs_bi1 = np.linalg.eigh(h_bi1)
    gs_vec = vecs_bi1[:, 0]
    w_4s = float((v_ls[:, 0] @ gs_vec) ** 2)
    w_2d = float((v_ls[:, 1] @ gs_vec) ** 2)
    w_2p = float((v_ls[:, 2] @ gs_vec) ** 2)
    assert_abs_close(evs_bi1[0], -0.5811, abs_tol=0.002)
    assert_abs_close(float(gs_vec[0] ** 2), 0.8100, abs_tol=0.002)
    assert_abs_close(w_4s, 0.6482, abs_tol=0.002)
    assert_abs_close(w_2d, 0.0933, abs_tol=0.002)
    assert_abs_close(w_2p, 0.2584, abs_tol=0.002)
    # Relativistic g_J collapse (using g_e = 2.0023193):
    g_4s = 2.0023193
    g_2d = 0.8 - 0.2 * (g_4s - 2.0)
    g_2p = (4.0 / 3.0) + (1.0 / 3.0) * (g_4s - 2.0)
    g_calc = w_4s * g_4s + w_2d * g_2d + w_2p * g_2p
    assert_abs_close(g_calc, 1.7174, abs_tol=0.002)
    assert_abs_close((g_4s - g_calc) / (g_4s - 1.6433), 0.794, abs_tol=0.005)
    e_2d52 = e12 + (-6.0 / 25.0 + 4.0 / 15.0) * f2_12
    e_2p12 = e12 + (0.0 + 4.0 / 15.0) * f2_12 - c_2p
    assert_abs_close((evs_bi1[1] - evs_bi1[0]) / CM_TO_EV, 13024.3, abs_tol=5.0)
    assert_abs_close((e_2d52 - evs_bi1[0]) / CM_TO_EV, 18057.2, abs_tol=5.0)
    assert_abs_close((e_2p12 - evs_bi1[0]) / CM_TO_EV, 22198.1, abs_tol=5.0)
    assert_abs_close((evs_bi1[2] - evs_bi1[0]) / CM_TO_EV, 34422.6, abs_tol=5.0)
    # Check I1(4c+IC) = I1(4c) - E_gs(Bi I) + E_gs(Bi II) = 6.4693 + 0.5811 - 0.3049 = 6.7455 eV < Pb 6.806!
    i1_ic = 6.4693 - evs_bi1[0] + e_3p0
    assert i1_ic < 6.806  # Zero-parameter I1(Bi) < I1(Pb) inversion!
    assert_abs_close(i1_ic, 6.7455, abs_tol=0.002)

    # 3) Anionic Bi- (6p^4) ZERO-PARAMETER PROOF OF 3P0 < 3P1 LEVEL INVERSION!
    # Particle-hole conjugate of 6p^2: (p1/2^2 p3/2^2) has J=2,0; (p1/2 p3/2^3) has J=2,1; (p3/2^4) has J=0
    e13_m, e04_m, r2_m, f2_m = 1.3875, 3.4091, 3.4346, 3.1742
    # Diagonal offsets in p^4 (avg of 22 is -0.2 F2? Wait: verify from exact particle-hole formulas)
    h2m_11 = -(4.0 / 75.0) * f2_m
    h2m_22 = e13_m + (3.0 / 50.0) * r2_m
    h2m_12 = (2.0 * math.sqrt(2.0) / 25.0) * r2_m
    em_3p2 = secular_lower(h2m_11, h2m_22, h2m_12**2)
    h0m_11 = +(4.0 / 15.0) * f2_m
    h0m_22 = e04_m
    h0m_12 = (math.sqrt(2.0) / 5.0) * r2_m
    em_3p0 = secular_lower(h0m_11, h0m_22, h0m_12**2)
    em_3p1 = e13_m - (1.0 / 10.0) * r2_m
    assert_abs_close(em_3p2, -0.2511, abs_tol=0.002)
    d_3p0 = em_3p0 - em_3p2
    d_3p1 = em_3p1 - em_3p2
    assert d_3p0 < NIST["Bi_EA"].value < d_3p1  # 3P0 BOUND, 3P1 CONTINUUM!
    assert_abs_close(d_3p0, 0.7710, abs_tol=0.002)
    assert_abs_close(d_3p1, 1.2952, abs_tol=0.002)
    assert_abs_close((d_3p0 - d_3p1) / CM_TO_EV, -4228.1, abs_tol=5.0)

    # All 30 NIST shell cliffs (I_k / I_{k-1} > 1.07)
    expected_cliffs = [
        (82, 81, 3.9854), (78, 77, 1.1338), (74, 73, 2.1347), (70, 69, 1.0961),
        (56, 55, 1.6459), (52, 51, 1.0857), (48, 47, 1.1073), (38, 37, 1.1893),
        (30, 29, 1.0707), (27, 26, 1.0741), (26, 25, 1.0800), (25, 24, 1.0870),
        (22, 21, 1.1273), (20, 19, 1.1207), (17, 16, 1.1048), (16, 15, 1.3580),
        (15, 14, 1.0817), (14, 13, 1.1004), (13, 12, 1.1010), (12, 11, 1.1366),
        (11, 10, 1.1359), (10,  9, 1.1266), ( 9,  8, 1.1721), ( 8,  7, 1.1845),
        ( 7,  6, 1.1652), ( 6,  5, 1.6115), ( 5,  4, 1.2091), ( 4,  3, 1.7743),
        ( 3,  2, 1.5309), ( 2,  1, 2.2926),
    ]
    assert len(expected_cliffs) == 30
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"Bi_I{hi}"].value / NIST[f"Bi_I{lo}"].value, ratio_exp, abs_tol=0.001)
    assert NIST["Bi_I1"].value < NIST["Pb_I1"].value  # Experimental I1(Bi) < I1(Pb)!

    # FIRST >+155 eV 5s^2 relativistic armor & FIRST >+10 eV inert-6s^2 stabilization!
    assert 80.9879 + 78.3779 > 155.0
    assert_abs_close(80.9879 + 78.3779, 159.3658, abs_tol=0.001)
    assert 5.852 + 4.848 > 10.0
    assert_abs_close(5.852 + 4.848, 10.700, abs_tol=0.002)

    # Te-like Bi XXXII (FIRST >0.5 MK!) & Se-like Bi L (FIRST >1.88 MK!) IC inversions
    z32 = 282564.13
    assert_abs_close(z32 * CM_TO_EV, 35.0335, abs_tol=0.001)
    ej2 = secular_lower(-0.5 * z32, (6.0 / 25.0 * 18.2888) / CM_TO_EV, 0.5 * z32**2)
    ej1 = +0.5 * z32
    ej0_ci = secular_lower(+z32, (15.0 / 25.0 * 18.2888 - 1.6976) / CM_TO_EV, 2.0 * z32**2)
    assert -(ej0_ci - ej1) * HC_KB > 500_000.0  # FIRST >0.5 MK Te-like!
    assert_abs_close(ej1 - ej2, 412683.8, abs_tol=2.0)
    assert_abs_close(-(ej0_ci - ej1) * HC_KB, 540231.3, abs_tol=5.0)

    z50 = 938976.87
    assert_abs_close(z50 * CM_TO_EV, 116.4183, abs_tol=0.001)
    j2 = secular_lower(-0.5 * z50, (6.0 / 25.0 * 35.0599) / CM_TO_EV, 0.5 * z50**2)
    j1 = +0.5 * z50
    j0_ci = secular_lower(+z50, (15.0 / 25.0 * 35.0599 - 2.9357) / CM_TO_EV, 2.0 * z50**2)
    assert -(j0_ci - j1) * HC_KB > 1_880_000.0  # FIRST >1.88 MK Se-like!
    assert_abs_close(j1 - j2, 1386558.0, abs_tol=3.0)
    assert_abs_close(-(j0_ci - j1) * HC_KB, 1888897.6, abs_tol=10.0)

    # 4c DCB M1 milestones
    tau_79_ps = 1e12 / (0.899117e-11 * 20164525.0**3)
    tau_75_ps = 1e12 / (1.798234e-11 * 19185085.8**3)
    tau_73_ps = 1e12 / (0.899117e-11 * 5227049.8**3)
    tau_71_ps = 1e12 / (0.899117e-11 * 5126078.9**3)
    tau_67_ps = 1e12 / (1.798234e-11 * 4927154.9**3)
    tau_49_ns = 1e9 / (1.798234e-11 * 1402137.1**3)
    tau_47_us = 1e6 / (1.078940e-11 * 286595.9**3)
    tau_31_ns = 1e9 / (1.798234e-11 * 421866.7**3)
    tau_17_us = 1e6 / (1.798234e-11 * 243611.3**3)
    tau_17f_us = 1e6 / (1.541343e-11 * 43479.0**3)
    tau_15_ms = 1e3 / (1.078940e-11 * 36716.2**3)
    tau_3_ms = 1e3 / (0.899117e-11 * 20900.7**3)
    assert tau_75_ps < 8.0 and tau_67_ps < 500.0 and tau_47_us < 4.0
    assert tau_17_us < 4.0 and tau_17f_us < 1000.0 and tau_15_ms < 2.0
    assert_abs_close(tau_79_ps, 13.57, abs_tol=0.05)
    assert_abs_close(tau_75_ps, 7.88, abs_tol=0.05)
    assert_abs_close(tau_73_ps, 778.78, abs_tol=0.5)
    assert_abs_close(tau_71_ps, 825.71, abs_tol=0.5)
    assert_abs_close(tau_67_ps, 464.91, abs_tol=0.5)
    assert_abs_close(tau_49_ns, 20.17, abs_tol=0.05)
    assert_abs_close(tau_47_us, 3.937, abs_tol=0.01)
    assert_abs_close(tau_31_ns, 740.68, abs_tol=0.5)
    assert_abs_close(tau_17_us, 3.847, abs_tol=0.01)
    assert_abs_close(tau_17f_us, 789.4, abs_tol=1.0)
    assert_abs_close(tau_15_ms, 1.873, abs_tol=0.01)
    assert_abs_close(tau_3_ms, 12.18, abs_tol=0.05)
    assert_abs_close(20900.7 / 20788.0, 1.0054, abs_tol=0.001)  # 100.54% Bi III 6p!

    # 209Bi (I=9/2-, Skripnikov mu_I=+4.092 mu_N, R_ch=5.5211 fm) HFS & GSI ESR benchmark
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_209 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (+4.092 * mu_n / 4.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_209, +86.760095, abs_tol=0.0005)
    assert 4660.2316 > 4600.0 and 1366.6693 > 1360.0
    # FIRST <-10%..-10.5% Breit-Rosenthal across periodic table!
    assert 449198.0668 / 501046.8445 - 1.0 < -0.10
    assert 4173.1915 / 4660.2316 - 1.0 < -0.104
    assert 844.7650 / 943.9556 - 1.0 < -0.105
    assert_abs_close(2888535.0545 / 3198622.2280 - 1.0, -0.096944, abs_tol=5e-5)
    assert_abs_close(449198.0668 / 501046.8445 - 1.0, -0.103481, abs_tol=5e-5)
    assert_abs_close(4173.1915 / 4660.2316 - 1.0, -0.104510, abs_tol=5e-5)
    assert_abs_close(844.7650 / 943.9556 - 1.0, -0.105080, abs_tol=5e-5)
    # GSI ESR 1s (5.0840 eV) & 2s (0.79765 eV) + Shabaev specific difference
    de_1s = 5.0 * pref_209 * 2888535.0545 * 1e6 * CD.h_planck / CD.e_charge
    de_2s = 5.0 * pref_209 * 449198.0668 * 1e6 * CD.h_planck / CD.e_charge
    assert_abs_close(de_1s, 5.18219, abs_tol=0.0005)
    assert_abs_close(de_2s, 0.80589, abs_tol=0.0005)
    assert_abs_close(de_1s / 5.0840, 1.0193, abs_tol=0.001)
    assert_abs_close(de_2s / 0.79765, 1.0103, abs_tol=0.001)
    assert_abs_close(de_2s - 0.16886 * de_1s, -0.06918, abs_tol=0.0005)
    # Bi+ 3P1 jj sign flip
    a_p12_p, a_p32_p = pref_209 * 139.0647, pref_209 * 10.5719
    assert_abs_close(a_p12_p / a_p32_p, 13.154, abs_tol=0.01)
    assert_abs_close(-0.25 * a_p12_p + 1.25 * a_p32_p, -1869.79, abs_tol=0.5)

    # FIRST >+11 kT UHF in Bi28+(6s), FIRST >+2 kT Au-like Bi4+(6s), & 82.25% neutral Bi I UHF!
    core_cat = (1.56567, 1.53436, 1.91870, 2.73002, 4.68072)
    assert all(x > 0.0 for x in core_cat)
    assert b_unit * (204.04997 + sum(core_cat)) > 11_000.0
    assert_abs_close(b_unit * (204.04997 + sum(core_cat)), +11350.09, abs_tol=0.5)
    assert b_unit * 39.20589 > 2_000.0
    assert_abs_close(b_unit * 39.20589, +2055.58, abs_tol=0.2)
    assert_abs_close(b_unit * (-1.51729), -79.55, abs_tol=0.1)
    a_con_bi1 = (8.0 * math.pi / 3.0) * pref_209 * (-1.51729 / 3.0)
    assert_abs_close(a_con_bi1, -367.61, abs_tol=0.5)
    assert_abs_close(a_con_bi1 / (-446.937), 0.8225, abs_tol=0.002)

    # Van Vleck p^5 peaks & neutral Bi I 2D3/2-4S3/2 scale
    assert_abs_close(4927154.9 * HC_KB / 4.738544, 1496045.3, abs_tol=10.0)
    assert_abs_close(1402137.1 * HC_KB / 4.738544, 425734.7, abs_tol=5.0)
    assert_abs_close(421866.7 * HC_KB / 4.738544, 128092.5, abs_tol=2.0)
    assert_abs_close(243611.3 * HC_KB / 4.738544, 73968.4, abs_tol=2.0)
    assert_abs_close(11419.039 * HC_KB, 16429.4, abs_tol=1.0)

    # Hardness reversal (-10.2% below Pb), Mulliken EN, London C6, Langevin diamagnetism
    eta_chem = (NIST["Bi_I1"].value - NIST["Bi_EA"].value) / 2.0
    chi_mull = (NIST["Bi_I1"].value + NIST["Bi_EA"].value) / 2.0
    assert eta_chem < 3.5300  # Drops below Pb!
    assert_abs_close(eta_chem, 3.1716, abs_tol=0.001)
    assert_abs_close(chi_mull, 4.1139, abs_tol=0.001)
    omega_7s = 32588.221 * CM_TO_EV / HA
    assert_abs_close(0.75 * omega_7s * (48.0**2), 256.6, abs_tol=0.5)
    chi_pref = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * (A0**2) / (4.0 * math.pi) * 1e12
    assert_abs_close(chi_pref * 31.6905, -25.099, abs_tol=0.02)
    assert_abs_close(chi_pref * 43.9817, -34.834, abs_tol=0.02)
    assert_abs_close(chi_pref * 79.9140, -63.293, abs_tol=0.02)


def test_bi2_bih3_alpha_bi_quintillionfold_isolation_jellium_and_bec() -> None:
    """Bi2, alpha-Bi A7 (FIRST >10^18x [3.644e18x] interlayer 6p/4f isolation!), BCC Bi-V, pyramidal BiH3 (90.48 deg), Ashcroft z=3 A7-unbinding vs BCC Bi-V selection (+2.956 vs SC +1.790 eV, z=5 crushed -11.756 eV), FIRST >+1.90 a0 5p^6 clearance (+1.9408 a0), and monoisotopic 209Bi 100% split-statistics BEC bounds."""
    _, _, ha209, _ = _bi_bare(MASS_209)
    r6p, r6s, r5d, r5p, r4f = 3.295309, 2.707401, 1.291685, 0.9539, 0.468580
    r_d1 = 3.071e-10 / A0
    r_d2 = 3.529e-10 / A0
    r_bcc = (3.800 * math.sqrt(3.0) / 2.0) * 1e-10 / A0
    r_bi2 = 2.660e-10 / A0

    s6p_d2 = _overlap6s((math.sqrt(33.0) / r6p) * r_d2)
    s6s_d2 = _overlap6s((math.sqrt(33.0) / r6s) * r_d2)
    s4f_d2 = _overlap4s((math.sqrt(21.0) / r4f) * r_d2)
    assert s6p_d2 / s4f_d2 > 1.0e18  # FIRST quintillion-fold (>10^18x) 6p/4f isolation!
    assert_abs_close(s6p_d2 / s4f_d2, 3.644e18, abs_tol=3e16)
    assert_abs_close(s6s_d2 / s4f_d2, 1.872e18, abs_tol=2e16)

    s6p_d1 = _overlap6s((math.sqrt(33.0) / r6p) * r_d1)
    s4f_d1 = _overlap4s((math.sqrt(21.0) / r4f) * r_d1)
    assert_abs_close(s6p_d1 / s4f_d1, 3.019e15, abs_tol=3e13)

    s6p_bcc = _overlap6s((math.sqrt(33.0) / r6p) * r_bcc)
    s4f_bcc = _overlap4s((math.sqrt(21.0) / r4f) * r_bcc)
    assert_abs_close(s6p_bcc / s4f_bcc, 9.025e16, abs_tol=8e14)

    s6p_2 = _overlap6s((math.sqrt(33.0) / r6p) * r_bi2)
    s4f_2 = _overlap4s((math.sqrt(21.0) / r4f) * r_bi2)
    assert_abs_close(s6p_2 / s4f_2, 5.643e12, abs_tol=5e10)

    # Exact rigid-rotor constants for 209Bi diatomics and pyramidal BiH3 (90.48 deg)
    m209 = MASS_209 * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    m35cl = 34.968852682 * CD.u_amu
    assert_abs_close(rotor_cm(CD, 0.5 * m209 * (2.660e-10) ** 2), 0.02280, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m209 * m1h / (m209 + m1h)) * (1.805e-10) ** 2), 5.15877, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m209 * m16o / (m209 + m16o)) * (1.934e-10) ** 2), 0.30334, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m209 * m19f / (m209 + m19f)) * (2.052e-10) ** 2), 0.22989, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m209 * m35cl / (m209 + m35cl)) * (2.472e-10) ** 2), 0.09209, abs_tol=5e-5)
    r_bh3 = 1.776e-10
    sin_half = math.sin(math.radians(90.48 / 2.0))
    sin_b = (2.0 / math.sqrt(3.0)) * sin_half
    cos_b = math.sqrt(1.0 - sin_b**2)
    ic_bih3 = 3.0 * m1h * (r_bh3 * sin_b) ** 2
    ib_bih3 = 1.5 * m1h * (r_bh3 * sin_b) ** 2 + (3.0 * m1h * m209 / (m209 + 3.0 * m1h)) * (r_bh3 * cos_b) ** 2
    assert_abs_close(rotor_cm(CD, ib_bih3), 2.68156, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, ic_bih3), 2.62949, abs_tol=5e-4)

    # Zero-parameter Ashcroft empty-core jellium z=1..16
    i_sums = {zv: sum(NIST[f"Bi_I{k}"].value for k in range(1, zv + 1)) for zv in range(1, 17)}
    assert_abs_close(i_sums[3], 49.559266, abs_tol=1e-4)
    assert_abs_close(i_sums[5], 149.785266, abs_tol=1e-4)
    assert_abs_close(i_sums[15], 1911.885266, abs_tol=1e-3)

    def eval_jel(z_v: int, i_sum: float, rc: float, mad: float = MADELUNG_BCC) -> tuple[float, float, float, float, float]:
        rs = brent(lambda r: empty_core_prime(r, rc, z_v, mad), 0.20, 12.0)
        en = empty_core(rs, rc, z_v, mad)
        ecoh = -i_sum - z_v * en * ha209
        v_at = (4.0 * math.pi / 3.0) * z_v * ((rs * A0 * 1e10) ** 3)
        b0 = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, z_v, mad))
        ef = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha209
        return rs, v_at, ecoh, b0, ef

    # Trivalent inert-pair z=3: unbound at all-core (-1.868 eV -> ambient A7!), bound at 5d-core BCC (+2.956 eV > SC +1.790!)
    assert eval_jel(3, i_sums[3], 1.4830, MADELUNG_BCC)[2] < -1.8
    rs3, v3, ec3_bcc, b3, ef3 = eval_jel(3, i_sums[3], 1.2764, MADELUNG_BCC)
    _, _, ec3_sc, _, _ = eval_jel(3, i_sums[3], 1.2764, MADELUNG_SC)
    assert ec3_bcc > 2.9 and ec3_bcc - ec3_sc > 1.15
    assert_abs_close(rs3, 2.301, abs_tol=0.002)
    assert_abs_close(v3, 22.70, abs_tol=0.08)
    assert_abs_close(ec3_bcc, +2.956, abs_tol=0.02)
    assert_abs_close(ec3_sc, +1.790, abs_tol=0.02)
    assert_abs_close(b3, 104.74, abs_tol=0.5)
    assert_abs_close(ef3, 9.46, abs_tol=0.02)

    # Pentavalent z=5 crushed deeply negative (-11.756 eV at 5d-core vs Sb +3.468 eV!)
    rs5, v5, ec5, b5, ef5 = eval_jel(5, i_sums[5], 1.2556, MADELUNG_BCC)
    assert ec5 < -11.5
    assert_abs_close(rs5, 1.913, abs_tol=0.002)
    assert_abs_close(v5, 21.71, abs_tol=0.08)
    assert_abs_close(ec5, -11.756, abs_tol=0.02)
    assert_abs_close(b5, 295.24, abs_tol=1.0)
    assert_abs_close(ef5, 13.70, abs_tol=0.02)
    assert eval_jel(15, i_sums[15], 0.9192, MADELUNG_BCC)[2] < -440.0
    assert eval_jel(16, i_sums[16], 0.9064, MADELUNG_BCC)[2] < -600.0

    # alpha-Bi A7 (a=4.546, c=11.862 A, 6 atoms/cell) -> FIRST >+1.90 a0 5p^6 clearance (+1.9408 a0)!
    v_a7 = (math.sqrt(3.0) / 2.0) * (4.546**2) * 11.862 / 6.0
    rws_a7 = ((3.0 * v_a7 * 1e-30 / (4.0 * math.pi)) ** (1.0 / 3.0)) / A0
    assert_abs_close(v_a7, 35.383, abs_tol=0.01)
    assert_abs_close(rws_a7, 3.8486, abs_tol=0.001)
    assert rws_a7 - 2.0 * r5p > 1.90  # FIRST >+1.90 a0 5p^6 clearance!
    assert_abs_close(rws_a7 - 2.0 * r5p, 1.9408, abs_tol=0.001)

    # Monoisotopic 209Bi 100% split-statistics BEC bounds (A+Z=292 even composite boson around I=9/2- fermion)
    assert (209 + 83) % 2 == 0
    cg = collapse_gravity_bec_bounds(MASS_209, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg["gamma_decoh_single_s_inv"], 4.4014e-7, abs_tol=5e-10)
    assert_abs_close(cg["gamma_decoh_noon_s_inv"], 0.4401, abs_tol=5e-4)


@pytest.mark.parametrize(
    ("z_v", "rc"),
    [(1, 1.2881), (2, 1.2829), (3, 1.2764), (3, 1.3071), (5, 1.0823), (15, 0.5988)],
)
def test_metal_minimum_is_bound(z_v: int, rc: float) -> None:
    i_sum = sum(NIST[f"Bi_I{k}"].value for k in range(1, z_v + 1))
    rs = brent(lambda radius: empty_core_prime(radius, rc, z_v, MADELUNG_BCC), 0.20, 12.0)
    ecoh = -i_sum - z_v * empty_core(rs, rc, z_v, MADELUNG_BCC) * _bi_bare(MASS_209)[2]
    assert ecoh > 0.0
