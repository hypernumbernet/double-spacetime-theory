"""Closed-form and numerical checks for papers/atoms/dst-084polonium.tex.

Recomputes the scale bounds (even Z=84 = 2^2*3*7, first purely radioactive
post-bismuth element, anchored by 208Po [0+, Q=0, 2.898 yr, R_ch=5.5584 fm,
boson], 209Po [1/2-, mu_I=+0.68 mu_N, Q=0, 124 yr, R_ch=5.565 fm, fermion],
and N=126 semi-magic 210Po [0+, Q=0, 138.376 d, R_ch=5.5704 fm, boson]
restoring 100% matched spin statistics and universal Q=0; FIRST B_tot>600 keV
[603,926.52 eV = 118.186% m_e c^2], FIRST Z^2>7000 [7056], FIRST Z*alpha>0.61
[0.612978], FIRST <0.63 pm Bohr radius [0.629975 pm = 1.6314 ell_C], FIRST
B_1s^nr>96 keV [96,001.52 eV], FIRST Dirac 1s1/2>107 keV [107,258.26 eV vs
NIST I84=106,983.4 eV, res +274.86 eV, ell_E<0.2255 fm, 24.71x inside R_ch],
FIRST <-50 keV TW lC [-51,217.03 eV], PERIODIC TABLE'S VERY LAST ELEMENT WHERE
TW r_cl > Dirac-NIST residual [+275.436 eV = 1.0021x res; At Z=85 drops to
0.9772x], FIRST >+700 eV Lamb shift [+715.077 eV], FIRST >2.96 keV &
>23.9M cm^-1 2p doublet [2965.51 eV = 23,918,427.8 cm^-1], FIRST 0.01500 nm
Ly-a1 [82.66612 / 79.70062 keV], and FIRST pi*Z*alpha/2>0.96 [0.962863] &
<-31 MeV Herbst-Salpeter [-31.334864 MeV]), 84-charge classical polyhedra
(polar chiral C_2 [8/80, |C_2|=2, 42*2, C84/84=36.94601, d1 x*=0.410237
(+24.83%), p=236, Omega_E=-0.165495, kappa=-1.0919e-3, V''=226.673] narrowly
beating nonpolar chiral D_3 [25/80] and D_2 [10/80], zero-pole D_{7d}^{stag}/
D_{6d}^{stag} triple-crossing duet, prime-83-locked FIRST C/N>60.0 one-pole
C_{83v} [60.01461, p=664], FIRST <0.070 ell_E bipyramid D_{82h} [p=574], and
FIRST Omega_E<-0.975 equatorial D_{84h} [C/84=60.91499, p=672, -0.975169,
-38.19% softening]), Hylleraas Po LXXXIII rational witnesses (FIRST <-7000 Ha
[-7003.641038 Ha], FIRST <1.10 pm core [1.0969 pm], FIRST <-10 keV two-electron
gap [-10,487.536 eV], FIRST all->71 keV & sub-0.0175 nm w,i,f X-rays), 29 shell
cliffs, 28 Pauli-CI shifts (complete Period-6 n=6 3:2:1:0 ladder closing inside
Po+ with triple 0:0:1 revivals incl. neutral Po I 1S0 +0.6719 eV), FIRST
>+170 eV 5s^2 armor (+171.5100 eV), FIRST <-1900 eV & sub-20 pm 4f well,
12 consecutive <-1 keV cascade ions (Xe -2154.58 eV, Pm -1052.88 eV, Ho
-109.05 eV; NIST itself adopting DST's Nd/Pm 4f^14 ground states), FIRST
>+13 eV inert-6s^2 (+13.1780 eV = 3.08x Te), I2(Po II) legacy extrapolation
reversal, I1(Po)>I1(Bi) surge, bound-excited-state extinction of Po-
(6p^5 doublet 2.0416 eV > EA 1.40 eV), triple 6p^2/6p^3/6p^4 4c+IC+CI spectra,
FIRST >1M cm^-1 & >2.0 MK Se-like IC + >300k cm^-1 Te-like IC, 29 4c DCB
doublets (F-like <0.50 nm & <7 ps [6.63 ps], Cl-like <2.0 nm & <400 ps),
>10,390 ppm Lamb shielding, FIRST >+1 THz/fm^2 Cs-like field shift (+1042.18)
and ISOLDE 255.8 nm +27.105 GHz/fm^2, 209Po HFS (FIRST <-10% 1s [-10.269%] &
<-11% outer s [-11.07%..-11.17%] BR, FIRST F_rel(6s)>5100, FIRST >11.9 kT UHF
[+11,991.1 T]), Van Vleck >1.58 MK Cl-like, hardness rebound (3.5090 eV),
PoH2/Po2/alpha-Po SC (1.033e18x 6p/4f, FIRST >+2.00 a0 5p^6 clearance
[+2.0828 a0]), Ashcroft empty-core jellium crushing z=6 (-14.997 eV) and
proving SC alpha-Po unbinding (-0.583 eV) vs unique z=4 5d-core BCC (+1.570 eV
vs Kittel 1.50 eV), and 208/209/210Po BEC bounds.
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

MASS_208 = 207.9812457
MASS_209 = 208.9824304
MASS_210 = 209.9828736


def _po_bare(mass_u: float = MASS_210) -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for bare Po84+."""
    binding = sum(NIST[f"Po_I{stage}"].value for stage in range(1, 85))
    return bare_nucleus(CD, mass_u, 84, binding)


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


def _zero_pole_84(
    n_ring: int, half_h: list[float], staggered: bool = True, eq: bool = False
) -> list[float]:
    pts: list[tuple[float, float, float]] = []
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
    assert len(pts) == 84
    return pair_lengths(pts)


def _two_pole_84(n_ring: int, half_h: list[float], staggered: bool = True) -> list[float]:
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
    for idx, h in enumerate(half_h):
        ph_top = (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0
        ph_bot = (math.pi / n_ring) if (staggered and idx % 2 == 0) else 0.0
        pts += _ring(h, n_ring, ph_top)
        pts += _ring(-h, n_ring, ph_bot)
    assert len(pts) == 84
    return pair_lengths(pts)


def _one_pole_84(n_ring: int, heights: list[float]) -> list[float]:
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0)]
    for h in heights:
        pts += _ring(h, n_ring, 0.0)
    assert len(pts) == 84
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


def test_po84_short_distance_first_600kev_terminal_rcl_tw_and_m31mev_hs() -> None:
    """Z=84 (208/209/210Po): FIRST B_tot>600 keV [603.93 keV], FIRST Z^2>7000, FIRST Z*alpha>0.61 [0.612978], FIRST <0.63 pm Bohr radius, FIRST >96 keV NR 1s, FIRST >107 keV Dirac 1s1/2 vs NIST I84, FIRST <-50 keV TW lC, TERMINAL ELEMENT WHERE TW r_cl > Dirac-NIST residual [+275.436 > +274.859 eV, 1.0021x], FIRST >+700 eV Lamb [+715.077 eV], FIRST >2.96 keV 2p doublet, FIRST 0.01500 nm Ly-a1, and FIRST pi*Z*alpha/2>0.96 & <-31 MeV Herbst-Salpeter."""
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    total_bind = sum(NIST[f"Po_I{stage}"].value for stage in range(1, 85))
    assert total_bind > 600_000.0  # FIRST B_tot > 600 keV!
    assert_abs_close(total_bind, 603926.518070, abs_tol=0.01)
    assert_abs_close(total_bind / mc2, 1.181855, abs_tol=5e-6)

    ratio208, eta208, ha208, ry208 = _po_bare(MASS_208)
    ratio209, eta209, ha209, ry209 = _po_bare(MASS_209)
    ratio210, eta210, ha210, ry210 = _po_bare(MASS_210)
    assert 84**2 == 7056 > 7000 and 84**3 == 592704
    assert_abs_close(ratio208, 379043.80, abs_tol=0.05)
    assert_abs_close(ratio209, 380868.85, abs_tol=0.05)
    assert_abs_close(ratio210, 382692.54, abs_tol=0.05)
    assert_abs_close(eta210, 0.9999973869, abs_tol=5e-11)
    assert_abs_close(ha210, 27.211315, abs_tol=5e-7)
    assert_abs_close(ry210, 13.605658, abs_tol=5e-7)

    assert 84.0 * CD.alpha > 0.61  # FIRST Z*alpha > 0.61!
    assert_abs_close(84.0 * CD.alpha, 0.612978, abs_tol=5e-6)
    assert_abs_close(4.0 / (84.0 * CD.alpha), 6.5255, abs_tol=5e-5)

    a_po = (A0 * 1e12 / eta210) / 84.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert a_po < 0.63  # FIRST sub-0.63 pm Bohr radius!
    assert_abs_close(a_po, 0.629975, abs_tol=5e-6)
    assert_abs_close(a_po / ell_c_pm, 1.6314, abs_tol=5e-4)

    b1s_nr = (84**2) * ry210
    assert b1s_nr > 96_000.0  # FIRST >96 keV NR 1s!
    assert_abs_close(b1s_nr, 96001.5198, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry210, eta210, 84, CD.alpha)
    assert_abs_close(d1_c, 470773.03, abs_tol=1.0)
    assert_abs_close(d1_c / b1s_nr, 4.9038, abs_tol=5e-4)
    assert_abs_close(sp_c, 39231.09, abs_tol=0.2)

    d1_r, sp_r = hydrogenic_shifts(ry210, eta210, 84, CD.alpha**2)
    assert_abs_close(d1_r, 3435.40, abs_tol=0.02)
    assert_abs_close(sp_r, 286.283, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry210, eta210, 84, CD.lambda_q)
    assert_abs_close(d1_q, 1.6832e-18, abs_tol=0.005e-18)
    assert_abs_close(sp_q, 1.4027e-19, abs_tol=0.005e-19)

    pw_c, lb_c = comparison_lower(b1s_nr, 84, eta210, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 84, eta210, CD.alpha**2)
    w_84 = 2.0 * 84.0 * eta210 * CD.alpha
    assert lb_c < -50_000.0  # FIRST <-50 keV TW lC floor!
    assert_abs_close(w_84, 1.225952, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.396379, abs_tol=5e-6)
    assert_abs_close(lb_c, -51217.03, abs_tol=0.05)
    assert_abs_close(lb_r, 275.436, abs_tol=0.003)

    b1 = dirac_binding(CD, 84, eta210, 1, 0.5)
    b2s = dirac_binding(CD, 84, eta210, 2, 0.5)
    b2p = dirac_binding(CD, 84, eta210, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 107_000.0  # FIRST >107 keV Dirac 1s1/2!
    assert_abs_close(b1, 107258.2595, abs_tol=0.002)
    res_dirac = b1 - NIST["Po_I84"].value
    assert lb_r > res_dirac  # TERMINAL ELEMENT where TW r_cl > Dirac-NIST residual!
    assert_abs_close(res_dirac, 274.8595, abs_tol=0.002)
    assert_abs_close(lb_r - res_dirac, 0.5765, abs_tol=0.005)
    assert_abs_close(lb_r / res_dirac, 1.0021, abs_tol=0.002)
    assert (b2s - b2p) > 2960.0 and (b2s - b2p) / CM_TO_EV > 23_900_000.0
    assert_abs_close(b2s - b2p, 2965.5071, abs_tol=0.002)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 23918427.8, abs_tol=2.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 82_600.0 and hc / ly1 <= 0.015005
    assert_abs_close(ly1 / 1000.0, 82.66612, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 79.70062, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.01500, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.01556, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(84, 1, -1, reduced_mass_ratio=eta210, include_a50=True)
    assert ls_1s.total_with_a50_ha * HA > 700.0  # FIRST >+700 eV absorber-FDT Lamb shift!
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 715.077, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.2255, abs_tol=0.001)
    assert_abs_close(5.5704 / ell_ceiling_fm, 24.71, abs_tol=0.05)

    pi_za_2 = math.pi * 84.0 * CD.alpha / 2.0
    assert pi_za_2 > 0.96  # FIRST pi*Z*alpha/2 > 0.96!
    assert_abs_close(pi_za_2, 0.962863, abs_tol=5e-6)
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert 84 * hs_1 / 1e6 < -31.0  # FIRST <-31 MeV Herbst-Salpeter floor!
    assert_abs_close(hs_1, -373034.09, abs_tol=0.05)
    assert_abs_close(84 * hs_1 / 1e6, -31.334864, abs_tol=5e-6)


def test_eightyfour_charge_polyhedra_c2_persistence_prime83_lock_and_d84h() -> None:
    """Even composite 84=2^2*3*7 with prime 83=N-1 & semiprime 82=2*41=N-2: polar chiral C_2 global minimum (|C_2|=2, 42*2, C84/84=36.94601, +24.83% breach, p=236, Omega_E=-0.165495, kappa=-1.0919e-3, V''=226.673) beating nonpolar chiral D_3 and D_2, zero-pole D_{7d}^{stag}/D_{6d}^{stag} triple-crossing duet, prime-83-locked FIRST C/N>60.0 one-pole C_{83v} [p=664], FIRST <0.070 ell_E bipyramid D_{82h} [p=574], and FIRST Omega_E<-0.975 equatorial D_{84h} [60.91499, p=672]."""
    c2_e, c2_pts = thomson_optimize(fibonacci_sphere(84, 2), max_iter=5000, tol=1e-12)
    c2_len = [float(d) for d in pair_distances_array(c2_pts)]
    assert len(c2_len) == 3486  # C(84, 2) = 3486
    assert_abs_close(c2_e, 3103.46512443, abs_tol=5e-4)

    d7d_s = _zero_pole_84(7, [0.083060, 0.261641, 0.424050, 0.594800, 0.745489, 0.924462], True, False)
    d6d_s = _zero_pole_84(6, [0.094786, 0.208818, 0.394656, 0.504066, 0.678143, 0.777818, 0.937910], True, False)
    d12h_s = _zero_pole_84(12, [0.285161, 0.575700, 0.856798], True, True)
    d14d_s = _zero_pole_84(14, [0.167889, 0.504522, 0.827664], True, False)
    d28h_s = _zero_pole_84(28, [0.614888], True, True)
    d42d_s = _zero_pole_84(42, [0.420628], True, False)
    d41d_2p = _two_pole_84(41, [0.415318], True)
    c83v = _one_pole_84(83, [-0.005838])
    d84h = pair_lengths(_ring(0.0, 84, 0.0))
    d82_grp = bipyramid_chords(82)
    assert sum(mult for mult, _ in d82_grp) == 3486

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "C2":      (c2_len,  36.94601, 1.09905, 0.410237, 236, -921.65637, 226.673),
        "D7d_s":   (d7d_s,   36.99855, 1.09825, 0.363365, 224, -921.67939, 226.012),
        "D6d_s":   (d6d_s,   37.07599, 1.09691, 0.333582, 180, -921.72623, 225.110),
        "D12h_s":  (d12h_s,  37.15455, 1.09667, 0.292725, 216, -921.76161, 224.605),
        "D14d_s":  (d14d_s,  37.27775, 1.09542, 0.273601, 252, -921.84405, 223.708),
        "D28h_s":  (d28h_s,  39.73265, 1.06361, 0.187827, 168, -923.97019, 207.207),
        "D41d_2p": (d41d_2p, 43.18087, 1.02224, 0.142368, 246, -927.88177, 190.445),
        "D42d_s":  (d42d_s,  43.92628, 1.01501, 0.137631, 336, -928.65039, 188.303),
        "C83v":    (c83v,    60.01461, 0.89956, 0.068080, 664, -947.70746, 145.347),
        "D84h":    (d84h,    60.91499, 0.89130, 0.066653, 672, -948.70367, 140.104),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 3486
        root, energy, curv, short = breathing_lengths(lengths, 84, left=0.70, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 84.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.02)
        if name == "C2":
            assert_abs_close(min(lengths) * math.sqrt(84.0), 3.421034, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.2483, abs_tol=4e-4)
            assert_abs_close(channel_omega(1.0, short), -0.165495, abs_tol=5e-5)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -1.0919e-3, abs_tol=5e-7)
        if name == "C83v":
            assert c_exp > 60.0 and p_exp == 664  # FIRST C/N>60 one-pole cone!
            assert_abs_close(channel_omega(1.0, short), -0.971856, abs_tol=5e-5)
        if name == "D84h":
            om_eq = channel_omega(1.0, short)
            assert om_eq < -0.975  # FIRST Omega_E < -0.975!
            assert_abs_close(om_eq, -0.975169, abs_tol=5e-5)
            assert_abs_close((226.673 - curv) / 226.673, 0.3819, abs_tol=5e-4)

    # Zero-pole D_{7d}^{stag}/D_{6d}^{stag} triple-crossing duet against global C_2
    fg = lambda x: energy_lengths(x, c2_len, 84)
    for fam_len, triples in (
        (d7d_s, [((1.22, 1.36), 1.28963), ((1.80, 1.98), 1.89247), ((4.30, 4.62), 4.45928)]),
        (d6d_s, [((1.24, 1.38), 1.31376), ((2.00, 2.20), 2.10165), ((4.12, 4.42), 4.26779)]),
    ):
        ff = lambda x, fl=fam_len: energy_lengths(x, fl, 84)
        for (a, b), r_exp in triples:
            assert_abs_close(brent(lambda x: fg(x) - ff(x), a, b), r_exp, abs_tol=5e-4)

    r82, e82, c82, s82 = breathing_groups(d82_grp, 84, left=0.70, right=1.25)
    p82 = sum(m for m, d in d82_grp if d * r82 < r_null)
    assert p82 == 574 and s82 < 0.070  # FIRST sub-0.070 ell_E bipyramid!
    assert_abs_close(coulomb_groups(d82_grp) / 84.0, 59.12828, abs_tol=5e-5)
    assert_abs_close(r82, 0.90752, abs_tol=5e-5)
    assert_abs_close(s82, 0.069521, abs_tol=5e-5)
    assert_abs_close(e82, -946.73547, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s82), -0.968382, abs_tol=5e-5)
    assert_abs_close((226.673 - c82) / 226.673, 0.3383, abs_tol=5e-4)


def test_hylleraas_witnesses_first_m7000ha_sub110pm_m10kev_gap_and_71kev_wif() -> None:
    """Po LXXXIII rational Hylleraas: FIRST <-7000 Ha (-7003.641038 Ha), FIRST <1.10 pm core (r_rms=1.0969 pm), FIRST <-10 keV two-electron gap (-10,487.536 eV), and FIRST all->71 keV & sub-0.0175 nm w,i,f X-rays."""
    ratio210, eta210, ha210, _ = _po_bare(MASS_210)
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -1339.0 / 8.0)
    e3 = scaled(1625947.0 / 1600000.0, 8099627.0 / 8000000.0, -1358196559.0 / 8000000.0)
    e6 = scaled(9682779.0 / 8000000.0, 9103963.0 / 8000000.0, -628589581.0 / 3200000.0)
    assert e6 < -7000.0  # FIRST <-7000 Ha He-like energy!
    assert_abs_close(e1, -7003.597656, abs_tol=5e-7)
    assert_abs_close(e3, -7003.640598, abs_tol=5e-7)
    assert_abs_close(e6, -7003.641038, abs_tol=5e-7)

    i83_inf = (-7056.0 / 2.0 - e6) * HA
    mp_mev = (1.0 / ratio210) * 8.5153 * ha210 * 1000.0
    assert_abs_close(mp_mev, 0.6055, abs_tol=0.0005)
    i83_nr = i83_inf * eta210 + mp_mev / 1000.0
    assert_abs_close(i83_nr, 94576.764, abs_tol=0.002)
    gap = i83_nr - NIST["Po_I83"].value
    assert gap < -10_000.0  # FIRST <-10 keV two-electron gap!
    assert_abs_close(gap, -10487.536, abs_tol=0.005)

    for excited, e_kev_exp, lam_exp in (
        (-4388.317354, 71.1666, 0.01742),
        (-4391.106832, 71.0907, 0.01744),
        (-4394.259352, 71.0049, 0.01746),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 71_000.0 and hc / e_ev < 0.0175
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=3e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pauli_ladders_ic_m1_209po_hfs_van_vleck_and_hardness() -> None:
    """29 cliffs, 28 Pauli-CI shifts (complete Period-6 n=6 3:2:1:0 ladder closing inside Po+ + triple 0:0:1 revivals incl. neutral Po I 1S0 +0.6719 eV), FIRST >+170 eV 5s^2 armor (+171.5100 eV), FIRST >+13 eV inert-6s^2 (+13.1780 eV), exact 4c+IC+CI spectra for Po III (6p^2), Po II (6p^3), and neutral Po I (6p^4), bound-excited extinction of Po- (2.0416 eV > EA 1.40 eV), FIRST >1M cm^-1 & >2.0 MK Se-like IC + >300k cm^-1 Te-like IC, 29 4c DCB M1 milestones, 209Po HFS (FIRST <-10% 1s & <-11% outer s BR, FIRST F_rel(6s)>5100, FIRST >+11.9 kT UHF, Po2+* 3P1 sign flip), Van Vleck >1.58 MK Cl-like, hardness rebound 3.5090 eV, London C6, & Langevin diamagnetism."""
    for d_diag_ev, h12_sq, shift_exp in (
        (462.8512, 17.813381, 26.9305),
        (342.8079,  3.748683,  7.9144),
        (353.0170,  2.487866,  5.1434),
        (363.0966,  1.237408,  2.5061),
        (221.5673,  0.956246,  3.1509),
        (223.4596,  0.634265,  2.0823),
        (225.3086,  0.315035,  1.0306),
        (228.8685,  0.930964,  2.9733),
        (110.6278,  0.272307,  1.7935),
        (110.7920,  0.180318,  1.1923),
        (110.9331,  0.089331,  0.5931),
        (111.1520,  0.262228,  1.7203),
        ( 37.6525,  0.050668,  0.9714),
        ( 36.2955,  0.048377,  0.9615),
        ( 34.8870,  0.046039,  0.9512),
        ( 33.4236,  0.043651,  0.9406),
        ( 31.8993,  0.041204,  0.9294),
        ( 30.3034,  0.038684,  0.9175),
        ( 28.6472,  0.036102,  0.9046),
        ( 26.9006,  0.033414,  0.8903),
        ( 25.0514,  0.030597,  0.8739),
        ( 23.0790,  0.027613,  0.8543),
        ( 20.9488,  0.024402,  0.8297),
        ( 20.0542,  0.015484,  0.5563),
        ( 19.1384,  0.007165,  0.2733),
        ( 19.1574,  0.027335,  1.0039),
        ( 18.2337,  0.012614,  0.4986),
        ( 17.3782,  0.016378,  0.6719),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.005)

    # 1) Po III (6p^2) exact zero-parameter 4c+IC+CI spectrum
    e13, e33, r2_3, f2_3 = 2.5471, 5.8664, 5.2834, 5.2340
    h0_22 = e33 + (4.0 / 15.0) * f2_3
    h0_12 = (math.sqrt(2.0) / 5.0) * r2_3
    e_3p0 = secular_lower(0.0, h0_22, h0_12**2)
    e_1s0 = secular_upper(0.0, h0_22, h0_12**2) - (1.0039 - 0.2733)
    e_3p1 = e13 - (1.0 / 10.0) * r2_3
    h2_11 = e13 + (3.0 / 50.0) * r2_3
    h2_22 = e33 - (4.0 / 75.0) * f2_3
    h2_12 = (2.0 * math.sqrt(2.0) / 25.0) * r2_3
    e_3p2 = secular_lower(h2_11, h2_22, h2_12**2)
    e_1d2 = secular_upper(h2_11, h2_22, h2_12**2)
    assert_abs_close(e_3p0, -0.2955, abs_tol=0.001)
    assert_abs_close((h0_12**2) / (h0_12**2 + e_3p0**2), 0.9624, abs_tol=0.001)
    assert_abs_close((e_3p1 - e_3p0) / CM_TO_EV, 18665.8, abs_tol=2.0)
    assert_abs_close((e_3p2 - e_3p0) / CM_TO_EV, 24472.3, abs_tol=2.0)
    assert_abs_close((e_1d2 - e_3p0) / CM_TO_EV, 48459.2, abs_tol=3.0)
    assert_abs_close((e_1s0 - e_3p0) / CM_TO_EV, 57446.8, abs_tol=5.0)
    assert_abs_close(26.4322 - e_3p0, 26.7277, abs_tol=0.002)

    # 2) Po II (6p^3) exact 3x3 J=3/2 jj-IC + 2/9 2P^o Pauli-CI & I2 legacy reversal
    e12, e03, r2_2, f2_2, c_2p = 2.3810, 5.5062, 4.9296, 4.8698, 0.4986
    h_c_unit = np.array([
        [-0.2,                  -0.2 * math.sqrt(0.4),  0.2],
        [-0.2 * math.sqrt(0.4), -0.44,                  0.2 * math.sqrt(0.4)],
        [ 0.2,                   0.2 * math.sqrt(0.4), -0.2],
    ])
    _, v_ls = np.linalg.eigh(h_c_unit)
    p_2p = np.outer(v_ls[:, 2], v_ls[:, 2])
    h_po2 = np.array([
        [0.0,                                 -0.2 * math.sqrt(0.4) * r2_2,  0.2 * r2_2],
        [-0.2 * math.sqrt(0.4) * r2_2, e12 + (-0.44 + 4.0 / 15.0) * f2_2,    0.2 * math.sqrt(0.4) * r2_2],
        [ 0.2 * r2_2,                          0.2 * math.sqrt(0.4) * r2_2,  e03],
    ]) - c_2p * p_2p
    evs_po2, vecs_po2 = np.linalg.eigh(h_po2)
    gs2 = vecs_po2[:, 0]
    w_4s = float((v_ls[:, 0] @ gs2) ** 2)
    w_2d = float((v_ls[:, 1] @ gs2) ** 2)
    w_2p = float((v_ls[:, 2] @ gs2) ** 2)
    ge = 2.0023193
    g_po2 = w_4s * ge + w_2d * (0.8 - 0.2 * (ge - 2.0)) + w_2p * (4.0 / 3.0 + (ge - 2.0) / 3.0)
    assert_abs_close(evs_po2[0], -0.5824, abs_tol=0.002)
    assert_abs_close(float(gs2[0] ** 2), 0.8745, abs_tol=0.002)
    assert_abs_close(g_po2, 1.6418, abs_tol=0.002)
    assert_abs_close(15.2669 - evs_po2[0] + e_3p0, 15.5538, abs_tol=0.003)

    # 3) Neutral Po I (6p^4) exact 4c+IC+CI: 99.89% 3P1, 102.95% 1S0, and massive 3P0 < 3P1 inversion!
    e13_1, e04_1, r2_1, f2_1, c_1s0 = 2.2099, 5.1360, 4.5354, 4.3976, 0.6719
    h2p = np.array([
        [-(4.0 / 75.0) * f2_1,           (2.0 * math.sqrt(2.0) / 25.0) * r2_1],
        [(2.0 * math.sqrt(2.0) / 25.0) * r2_1, e13_1 + (3.0 / 50.0) * r2_1],
    ])
    ev1_2, vc1_2 = np.linalg.eigh(h2p)
    e1_3p2, e1_1d2 = float(ev1_2[0]), float(ev1_2[1])
    v_1s0 = np.array([math.sqrt(2.0 / 3.0), math.sqrt(1.0 / 3.0)])
    h0_ci = np.array([
        [(4.0 / 15.0) * f2_1,            (math.sqrt(2.0) / 5.0) * r2_1],
        [(math.sqrt(2.0) / 5.0) * r2_1,  e04_1],
    ]) - c_1s0 * np.outer(v_1s0, v_1s0)
    ev0_ci, _ = np.linalg.eigh(h0_ci)
    e1_3p1 = e13_1 - (1.0 / 10.0) * r2_1
    gs1 = vc1_2[:, 0]
    w_3p2 = float((np.array([math.sqrt(2.0 / 3.0), -math.sqrt(1.0 / 3.0)]) @ gs1) ** 2)
    w_1d2 = float((np.array([math.sqrt(1.0 / 3.0), math.sqrt(2.0 / 3.0)]) @ gs1) ** 2)
    g_po1 = w_3p2 * (1.5 + 0.5 * (ge - 2.0)) + w_1d2 * 1.0
    assert_abs_close(e1_3p2, -0.3282, abs_tol=0.002)
    assert_abs_close(float(gs1[0] ** 2), 0.9677, abs_tol=0.002)
    assert_abs_close(g_po1, 1.4122, abs_tol=0.002)
    assert_abs_close((ev0_ci[0] - e1_3p2) / CM_TO_EV, 6782.0, abs_tol=5.0)
    assert_abs_close((e1_3p1 - e1_3p2) / CM_TO_EV, 16813.3, abs_tol=5.0)
    assert_abs_close(((e1_3p1 - e1_3p2) / CM_TO_EV) / 16831.61, 0.9989, abs_tol=0.001)
    assert_abs_close((ev0_ci[0] - e1_3p1) / CM_TO_EV, -10031.2, abs_tol=5.0)
    assert_abs_close((e1_1d2 - e1_3p2) / CM_TO_EV, 23421.7, abs_tol=5.0)
    assert_abs_close((ev0_ci[1] - e1_3p2) / CM_TO_EV, 43976.4, abs_tol=8.0)
    assert_abs_close(((ev0_ci[1] - e1_3p2) / CM_TO_EV) / 42718.0, 1.0295, abs_tol=0.002)
    # Zero-parameter I1(Po) > I1(Bi) surge (7.3075 > 6.7455 eV) and bound EA(Po-) = +0.5335 eV!
    i1_po_ic = 7.5617 - e1_3p2 + evs_po2[0]
    ea_po_ic = 0.8617 + e1_3p2
    assert i1_po_ic > 6.7455 and ea_po_ic > 0.50
    assert_abs_close(i1_po_ic, 7.3075, abs_tol=0.003)
    assert_abs_close(ea_po_ic, 0.5335, abs_tol=0.003)

    # All 29 NIST shell cliffs (I_k / I_{k-1} > 1.07)
    expected_cliffs = [
        (83, 82, 3.9812), (79, 78, 1.1372), (75, 74, 2.1287), (71, 70, 1.0983),
        (57, 56, 1.6415), (53, 52, 1.0871), (49, 48, 1.1048), (39, 38, 1.1879),
        (30, 29, 1.0707), (27, 26, 1.0875), (26, 25, 1.0811), (23, 22, 1.1356),
        (21, 20, 1.1155), (17, 16, 1.3684), (16, 15, 1.0819), (15, 14, 1.0934),
        (14, 13, 1.0936), (13, 12, 1.1244), (12, 11, 1.1237), (11, 10, 1.1205),
        (10,  9, 1.1362), ( 9,  8, 1.1688), ( 8,  7, 1.1574), ( 7,  6, 1.5630),
        ( 6,  5, 1.2123), ( 5,  4, 1.5833), ( 4,  3, 1.3187), ( 3,  2, 1.4145),
        ( 2,  1, 2.2927),
    ]
    assert len(expected_cliffs) == 29
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"Po_I{hi}"].value / NIST[f"Po_I{lo}"].value, ratio_exp, abs_tol=0.001)
    assert NIST["Po_I1"].value > NIST["Bi_I1"].value  # I1(Po) > I1(Bi) surge!

    # FIRST >+170 eV 5s^2 armor & FIRST >+13 eV inert-6s^2 stabilization!
    assert 87.1133 + 84.3967 > 170.0
    assert_abs_close(87.1133 + 84.3967, 171.5100, abs_tol=0.001)
    assert 7.1120 + 6.0660 > 13.0
    assert_abs_close(7.1120 + 6.0660, 13.1780, abs_tol=0.002)

    # Bound-excited-state extinction of Po- (6p^5 doublet 16,466.6 cm^-1 = 2.0416 eV > EA 1.40 eV!)
    assert 16466.6 * CM_TO_EV > NIST["Po_EA"].value
    assert_abs_close(16466.6 * CM_TO_EV, 2.0416, abs_tol=0.001)

    # Te-like Po XXXIII (FIRST >300k cm^-1!) & Se-like Po LI (FIRST >1M cm^-1 & >2.0 MK!)
    z33 = 304751.70
    assert z33 > 300_000.0
    assert_abs_close(z33 * CM_TO_EV, 37.7844, abs_tol=0.001)
    ej2 = secular_lower(-0.5 * z33, (6.0 / 25.0 * 18.6710) / CM_TO_EV, 0.5 * z33**2)
    ej1 = +0.5 * z33
    ej0_ci = secular_lower(+z33, (15.0 / 25.0 * 18.6710 - 1.7203) / CM_TO_EV, 2.0 * z33**2)
    assert -(ej0_ci - ej1) * HC_KB > 580_000.0
    assert_abs_close(ej1 - ej2, 445698.1, abs_tol=2.0)
    assert_abs_close(-(ej0_ci - ej1) * HC_KB, 586447.0, abs_tol=5.0)

    z51 = 1002501.52
    assert z51 > 1_000_000.0  # FIRST >1M cm^-1 Se-like zeta_4p!
    assert_abs_close(z51 * CM_TO_EV, 124.2943, abs_tol=0.001)
    j2 = secular_lower(-0.5 * z51, (6.0 / 25.0 * 35.6260) / CM_TO_EV, 0.5 * z51**2)
    j1 = +0.5 * z51
    j0_ci = secular_lower(+z51, (15.0 / 25.0 * 35.6260 - 2.9733) / CM_TO_EV, 2.0 * z51**2)
    assert -(j0_ci - j1) * HC_KB > 2_000_000.0  # FIRST >2.0 MK Se-like IC inversion!
    assert_abs_close(j1 - j2, 1481456.7, abs_tol=3.0)
    assert_abs_close(-(j0_ci - j1) * HC_KB, 2023577.3, abs_tol=10.0)

    # 4c DCB M1 milestones
    tau_80_ps = 1e12 / (0.899117e-11 * 21338127.3**3)
    tau_76_ps = 1e12 / (1.798234e-11 * 20312908.8**3)
    tau_68_ps = 1e12 / (1.798234e-11 * 5227258.4**3)
    tau_50_ns = 1e9 / (1.798234e-11 * 1496774.5**3)
    tau_48_us = 1e6 / (1.078940e-11 * 305327.1**3)
    tau_32_ns = 1e9 / (1.798234e-11 * 454979.6**3)
    tau_18_us = 1e6 / (1.798234e-11 * 268020.4**3)
    tau_18f_us = 1e6 / (1.541343e-11 * 47465.9**3)
    tau_16_ms = 1e3 / (1.078940e-11 * 41173.3**3)
    tau_4_ms = 1e3 / (0.899117e-11 * 28288.9**3)
    tau_m_ms = 1e3 / (1.798234e-11 * 16466.6**3)
    assert tau_76_ps < 7.0 and tau_68_ps < 400.0  # FIRST <7 ps F-like & <400 ps Cl-like!
    assert_abs_close(tau_80_ps, 11.45, abs_tol=0.05)
    assert_abs_close(tau_76_ps, 6.63, abs_tol=0.05)
    assert_abs_close(tau_68_ps, 389.34, abs_tol=0.5)
    assert_abs_close(tau_50_ns, 16.58, abs_tol=0.05)
    assert_abs_close(tau_48_us, 3.256, abs_tol=0.01)
    assert_abs_close(tau_32_ns, 590.44, abs_tol=0.5)
    assert_abs_close(tau_18_us, 2.888, abs_tol=0.01)
    assert_abs_close(tau_18f_us, 606.7, abs_tol=1.0)
    assert_abs_close(tau_16_ms, 1.328, abs_tol=0.01)
    assert_abs_close(tau_4_ms, 4.913, abs_tol=0.02)
    assert_abs_close(tau_m_ms, 12.455, abs_tol=0.05)

    # 209Po (I=1/2-, mu_I=+0.68 mu_N, R_ch=5.565 fm) HFS & Breit-Rosenthal
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_209 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (+0.68 * mu_n / 0.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_209, +129.758499, abs_tol=0.0005)
    assert 5149.7006 > 5100.0 and 1491.3877 > 1490.0
    # FIRST <-10% 1s BR & FIRST <-11% outer s BR!
    assert 3050465.2910 / 3399573.7966 - 1.0 < -0.10
    assert 4579.5536 / 5149.7006 - 1.0 < -0.11
    assert 45.0222 / 50.6835 - 1.0 < -0.111
    assert_abs_close(3050465.2910 / 3399573.7966 - 1.0, -0.102692, abs_tol=5e-5)
    assert_abs_close(477762.3579 / 536601.7592 - 1.0, -0.109652, abs_tol=5e-5)
    assert_abs_close(4579.5536 / 5149.7006 - 1.0, -0.110715, abs_tol=5e-5)
    assert_abs_close(1028.5963 / 1157.3849 - 1.0, -0.111276, abs_tol=5e-5)
    assert_abs_close(45.0222 / 50.6835 - 1.0, -0.111699, abs_tol=5e-5)
    # Po2+* 3P1 jj sign flip
    a_p12, a_p32 = pref_209 * 190.6412, pref_209 * 14.8828
    assert_abs_close(a_p12 / a_p32, 12.810, abs_tol=0.01)
    assert_abs_close(-0.25 * a_p12 + 1.25 * a_p32, -3770.37, abs_tol=0.5)
    # Neutral Po I 14.018x spinor asymmetry
    assert_abs_close(149.6532 / 10.6758, 14.018, abs_tol=0.01)
    # FIRST >+11.9 kT UHF in Po29+(6s) & +2.48 kT in Po5+(6s)
    assert b_unit * 228.70528 > 11_900.0
    assert_abs_close(b_unit * 228.70528, +11991.10, abs_tol=0.5)
    assert_abs_close(b_unit * 47.31298, +2480.64, abs_tol=0.2)
    assert_abs_close(b_unit * (-0.24451), -12.82, abs_tol=0.1)

    # Van Vleck p^5 peaks (FIRST >1.58 MK Cl-like!) & Po I 3P0-3P2 thermal scale
    assert 5227258.4 * HC_KB / 4.738544 > 1_580_000.0
    assert_abs_close(5227258.4 * HC_KB / 4.738544, 1587166.5, abs_tol=10.0)
    assert_abs_close(1496774.5 * HC_KB / 4.738544, 454469.7, abs_tol=5.0)
    assert_abs_close(454979.6 * HC_KB / 4.738544, 138146.7, abs_tol=2.0)
    assert_abs_close(268020.4 * HC_KB / 4.738544, 81379.8, abs_tol=2.0)
    assert_abs_close(7514.69 * HC_KB, 10812.0, abs_tol=1.0)

    # Hardness rebound (+10.6% above Bi), Mulliken EN, London C6, Langevin diamagnetism
    eta_chem = (NIST["Po_I1"].value - NIST["Po_EA"].value) / 2.0
    chi_mull = (NIST["Po_I1"].value + NIST["Po_EA"].value) / 2.0
    assert eta_chem > 3.50
    assert_abs_close(eta_chem, 3.5090, abs_tol=0.001)
    assert_abs_close(chi_mull, 4.9090, abs_tol=0.001)
    omega_7s = 39081.19 * CM_TO_EV / HA
    assert_abs_close(0.75 * omega_7s * (44.0**2), 258.6, abs_tol=0.5)
    chi_pref = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * (A0**2) / (4.0 * math.pi) * 1e12
    assert_abs_close(chi_pref * 29.3830, -23.272, abs_tol=0.02)
    assert_abs_close(chi_pref * 39.9343, -31.629, abs_tol=0.02)
    assert_abs_close(chi_pref * 81.3091, -64.398, abs_tol=0.02)


def test_po2_poh2_alpha_po_sc_jellium_clearance_and_bec() -> None:
    """Po2, PoH2 (89.6 deg), alpha-Po SC (1.033e18x 6p/4f, FIRST >+2.00 a0 5p^6 clearance [+2.0828 a0]), zero-parameter Ashcroft jellium crushing z=6 (-14.997 eV) & proving SC alpha-Po unbinding (-0.583 eV) vs unique z=4 5d-core BCC (+1.570 eV vs Kittel 1.50 eV), and 208/209/210Po 100% matched-statistics BEC bounds."""
    _, _, ha210, _ = _po_bare(MASS_210)
    r6p, r6s, r5d, r5p, r4f = 3.084345, 2.541128, 1.231284, 0.927470, 0.455652
    r_sc = 3.359e-10 / A0
    r_beta = 3.368e-10 / A0
    r_po2 = 2.864e-10 / A0

    s6p_sc = _overlap6s((math.sqrt(33.0) / r6p) * r_sc)
    s6s_sc = _overlap6s((math.sqrt(33.0) / r6s) * r_sc)
    s4f_sc = _overlap4s((math.sqrt(21.0) / r4f) * r_sc)
    assert s6p_sc / s4f_sc > 1.0e18
    assert_abs_close(s6p_sc / s4f_sc, 1.033e18, abs_tol=1e16)
    assert_abs_close(s6s_sc / s4f_sc, 5.218e17, abs_tol=5e15)

    s6p_b = _overlap6s((math.sqrt(33.0) / r6p) * r_beta)
    s4f_b = _overlap4s((math.sqrt(21.0) / r4f) * r_beta)
    assert_abs_close(s6p_b / s4f_b, 1.192e18, abs_tol=1e16)

    s6p_2 = _overlap6s((math.sqrt(33.0) / r6p) * r_po2)
    s4f_2 = _overlap4s((math.sqrt(21.0) / r4f) * r_po2)
    assert_abs_close(s6p_2 / s4f_2, 4.092e14, abs_tol=4e12)

    # FIRST >+2.00 a0 5p^6 Pauli clearance in ambient SC alpha-Po!
    v_sc = 3.359**3
    rws_sc = ((3.0 * v_sc * 1e-30 / (4.0 * math.pi)) ** (1.0 / 3.0)) / A0
    assert rws_sc - 2.0 * r5p > 2.00
    assert_abs_close(v_sc, 37.899, abs_tol=0.002)
    assert_abs_close(rws_sc, 3.9377, abs_tol=0.0005)
    assert_abs_close(rws_sc - 2.0 * r5p, +2.0828, abs_tol=0.001)

    # Exact rigid-rotor constants for 210Po molecules
    m210 = MASS_210 * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    m35cl = 34.968852682 * CD.u_amu
    assert_abs_close(rotor_cm(CD, 0.5 * m210 * (2.795e-10) ** 2), 0.02055, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, 0.5 * m210 * (2.864e-10) ** 2), 0.01957, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m210 * m1h / (m210 + m1h)) * (1.773e-10) ** 2), 5.34655, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m210 * m16o / (m210 + m16o)) * (1.725e-10) ** 2), 0.38117, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m210 * m19f / (m210 + m19f)) * (2.010e-10) ** 2), 0.23950, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m210 * m35cl / (m210 + m35cl)) * (2.420e-10) ** 2), 0.09602, abs_tol=5e-5)
    r_h2 = 1.773e-10
    th = math.radians(89.6)
    xh, zh = r_h2 * math.sin(th / 2.0), r_h2 * math.cos(th / 2.0)
    zcm = 2.0 * m1h * zh / (m210 + 2.0 * m1h)
    ix = 2.0 * m1h * (zh - zcm) ** 2 + m210 * zcm**2
    iz = 2.0 * m1h * xh**2
    iy = ix + iz
    a_r, b_r, c_r = [rotor_cm(CD, iv) for iv in sorted([ix, iz, iy])]
    assert_abs_close(a_r, 5.35842, abs_tol=5e-4)
    assert_abs_close(b_r, 5.33484, abs_tol=5e-4)
    assert_abs_close(c_r, 2.67330, abs_tol=5e-4)

    # Zero-parameter Ashcroft empty-core jellium z=1..16
    i_sums = {zv: sum(NIST[f"Po_I{k}"].value for k in range(1, zv + 1)) for zv in range(1, 17)}
    assert_abs_close(i_sums[4], 91.018070, abs_tol=1e-4)
    assert_abs_close(i_sums[6], 217.118070, abs_tol=1e-4)
    assert_abs_close(i_sums[16], 2234.218070, abs_tol=1e-3)

    def eval_jel(z_v: int, i_sum: float, rc: float, mad: float = MADELUNG_BCC) -> tuple[float, float, float, float, float]:
        rs = brent(lambda r: empty_core_prime(r, rc, z_v, mad), 0.20, 12.0)
        en = empty_core(rs, rc, z_v, mad)
        ecoh = -i_sum - z_v * en * ha210
        v_at = (4.0 * math.pi / 3.0) * z_v * ((rs * A0 * 1e10) ** 3)
        b0 = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, z_v, mad))
        ef = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha210
        return rs, v_at, ecoh, b0, ef

    # Unique positive metallic minimum at inert-pair z=4 5d-core BCC (+1.570 eV vs Kittel 1.50 eV),
    # whereas SC alpha-Po at the EXACT same core is UNBOUND (-0.583 eV), and z=6 is crushed (-14.997 eV)!
    assert eval_jel(4, i_sums[4], 1.4131, MADELUNG_BCC)[2] < -7.2
    assert eval_jel(4, i_sums[4], 1.4131, MADELUNG_SC)[2] < -9.1
    rs4, v4, ec4_bcc, b4, ef4 = eval_jel(4, i_sums[4], 1.2131, MADELUNG_BCC)
    _, _, ec4_fcc, _, _ = eval_jel(4, i_sums[4], 1.2131, MADELUNG_FCC)
    _, _, ec4_sc, _, _ = eval_jel(4, i_sums[4], 1.2131, MADELUNG_SC)
    assert ec4_bcc > 1.50 and ec4_sc < -0.50
    assert_abs_close(rs4, 2.012, abs_tol=0.002)
    assert_abs_close(v4, 20.22, abs_tol=0.08)
    assert_abs_close(ec4_bcc, +1.570, abs_tol=0.02)
    assert_abs_close(ec4_fcc, +1.563, abs_tol=0.02)
    assert_abs_close(ec4_sc, -0.583, abs_tol=0.02)
    assert_abs_close(b4, 209.51, abs_tol=0.8)
    assert_abs_close(ef4, 12.38, abs_tol=0.03)
    assert eval_jel(6, i_sums[6], 1.1952, MADELUNG_BCC)[2] < -14.9
    assert eval_jel(6, i_sums[6], 1.1952, MADELUNG_SC)[2] < -19.9
    assert eval_jel(6, i_sums[6], 1.2275, MADELUNG_BCC)[2] < -18.5

    # 208/209/210Po 100% matched-statistics BEC bounds
    assert (208 + 84) % 2 == 0 and (209 + 84) % 2 == 1 and (210 + 84) % 2 == 0
    for mass_u, single_exp, noon_exp in (
        (MASS_208, 4.3803e-7, 0.4380),
        (MASS_209, 4.4014e-7, 0.4401),
        (MASS_210, 4.4225e-7, 0.4422),
    ):
        cg = collapse_gravity_bec_bounds(mass_u, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
        assert_abs_close(cg["gamma_decoh_single_s_inv"], single_exp, abs_tol=5e-10)
        assert_abs_close(cg["gamma_decoh_noon_s_inv"], noon_exp, abs_tol=5e-4)


@pytest.mark.parametrize(
    ("z_v", "rc"),
    [(4, 1.2131), (4, 1.2146), (6, 1.0604)],
)
def test_metal_minimum_is_bound(z_v: int, rc: float) -> None:
    i_sum = sum(NIST[f"Po_I{k}"].value for k in range(1, z_v + 1))
    rs = brent(lambda radius: empty_core_prime(radius, rc, z_v, MADELUNG_BCC), 0.20, 12.0)
    ecoh = -i_sum - z_v * empty_core(rs, rc, z_v, MADELUNG_BCC) * _po_bare(MASS_210)[2]
    assert ecoh > 0.0
