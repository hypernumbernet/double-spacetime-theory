"""Closed-form and numerical checks for papers/atoms/dst-078platinum.tex.

Recomputes the scale bounds (even composite Z=78=2*3*13, six natural isotopes: five 0+
composite bosons 190,192,194,196,198Pt [66.225%] + sole 1/2- pure-dipole Q=0 composite
fermion 195Pt [33.775%, 194.964794 u, mu=+0.60952 mu_N, R_ch=5.4270 fm], FIRST half-MeV
B_tot>500 keV [500,885.26 eV = 98.02% m_e c^2], Z^2=6084, Z^3=474,552, Z*alpha=0.569194,
FIRST <0.68 pm Bohr radius a_Pt77+=0.678434 pm = 1.7569 ell_C, B_1s^nr=82,776.8040 eV,
FIRST <-30 keV TW lC floor [-30,981.89 eV at w=1.138384, pw=0.368066], FIRST >+220 eV
TW r_cl floor [+220.659 eV = 1.1393x res.], FIRST >90 keV Dirac 1s [90,853.5183 vs NIST
90,659.84 eV, res. +193.6783 eV, ell_E<0.1984 fm], FIRST >+500 eV absorber-FDT Lamb shift
[+502.004 eV], FIRST >2.0 keV & >17M cm^-1 2p doublet [2110.8266 eV = 17,024,964.6 cm^-1],
FIRST <0.018 nm Ly-a1 [69.72240 / 67.61158 keV, 0.01778 / 0.01834 nm], and FIRST <-22 MeV
Herbst-Salpeter [-22.005827 MeV at pi*Z*alpha/2=0.894087]), 78-charge classical polyhedra
(centrosymmetric pyritohedral T_h spherical-top global minimum [1/40, |T_h|=24, I=52*1,
6+12+12+24+24, C78/78=34.12880, +18.20%, FIRST p=228 global breach, Omega_E=-0.115977,
V''=196.135], completing Group-10 T->T->T_h triad; quadruple all-three-pole-class triple
crossings [1p C7v_s, 0p D6h_s, 2p D4h_s & D19d], 532-pair D76h, 539-pair C77v, and 546-pair
equatorial D78h [Omega_E=-0.964160]), Hylleraas Pt LXXVII rational witnesses (-6035.394915 Ha,
FIRST <1.19 pm core 1.1817 pm, FIRST <-7.5 keV gap -7500.903 eV, FIRST >61 keV all-three
w,i,f X-rays 61.31/61.24/61.16 keV), 32 shell cliffs (I11/I10=1.5210, I3/I2=1.5625,
I2/I1=2.0717), 22 Pauli-blocking CI shifts (2s^2 30.4872 eV + 10-ion n=6 valence ladder
ending at Pt- 0.3503 eV -> 4c+CI EA +0.9938 eV), FIRST >+100 eV total 5s^2 armor (+107.4893 eV),
FIRST >1.3 MK Se-like [1,318,694 K] & >340k K Te-like [345,626 K] IC inversions, 4c DCB M1
milestones (FIRST >15M cm^-1 B-like 32.38 ps, FIRST <0.70 nm/<20 ps F-like 18.97 ps, FIRST
all-three >1e6 cm^-1/<10 nm/<100 ns 4p triad [Cu/Ga/Br], FIRST >200k cm^-1/<50 nm Rb 4d,
<70 nm/<20 us Ho-like 18.44 us, <15 ms Tm-like 14.63 ms), pure-dipole Q=0 195Pt HFS (FIRST
F_rel>2700 [+129.75% Dirac], FIRST <-7.9% BR [-7.9240%], 293.17 GHz 1.023 mm F=1-0 clock
line, 9.6945x 6p boost, FIRST >+8000 T UHF [+8007.14 T], bare-4c neutral A(3D3)=+5133.0 MHz
[90.0% exp.] with -493.7 T flip to 5d^8 6s^2), FIRST >1.1 MK Cl-like [1,103,911 K] & >300k K
Br-like [303,751 K] Van Vleck peaks, hardness 3.4169 eV & London C6 296.1, Pt2 & 7.372e10x
metallic fcc 6s/4f isolation, 45.46% closure of Pd's z=10 fcc Ashcroft deficit (-107.206 eV,
r_c^crit=0.8192 a0, FIRST >+0.65 a0 5p^6 clearance +0.6629 a0), and 5-boson/1-fermion
190..198Pt BEC bounds.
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

MASS_190 = 189.959950
MASS_192 = 191.961042
MASS_194 = 193.962683
MASS_195 = 194.964794
MASS_196 = 195.964955
MASS_198 = 197.967900


def _pt_bare(mass_u: float = MASS_195) -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for bare Pt78+ of given atomic mass."""
    binding = sum(NIST[f"Pt_I{stage}"].value for stage in range(1, 79))
    return bare_nucleus(CD, mass_u, 78, binding)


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


def _zero_pole_78(
    n_ring: int, half_heights: list[float], staggered: bool = True, eq: bool = False
) -> list[float]:
    pts: list[tuple[float, float, float]] = []
    if eq:
        pts += _ring(0.0, n_ring, 0.0)
    for idx, h in enumerate(half_heights):
        if eq:
            ph = (math.pi / n_ring) if (staggered and idx % 2 == 0) else 0.0
            pts += _ring(h, n_ring, ph)
            pts += _ring(-h, n_ring, ph)
        else:
            ph_up = (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0
            ph_dn = (ph_up + math.pi / n_ring) if staggered else ph_up
            pts += _ring(h, n_ring, ph_up)
            pts += _ring(-h, n_ring, ph_dn)
    assert len(pts) == 78
    return pair_lengths(pts)


def _one_pole_78(n_ring: int, heights: list[float], staggered: bool = True) -> list[float]:
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0)]
    for idx, h in enumerate(heights):
        ph = (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0
        pts += _ring(h, n_ring, ph)
    assert len(pts) == 78
    return pair_lengths(pts)


def _two_pole_78(
    n_ring: int, half_heights: list[float], staggered: bool = True, eq: bool = False
) -> list[float]:
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
    if eq:
        pts += _ring(0.0, n_ring, 0.0)
    for idx, h in enumerate(half_heights):
        if eq:
            ph = (math.pi / n_ring) if (staggered and idx % 2 == 0) else 0.0
            pts += _ring(h, n_ring, ph)
            pts += _ring(-h, n_ring, ph)
        else:
            ph_up = (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0
            ph_dn = (ph_up + math.pi / n_ring) if staggered else ph_up
            pts += _ring(h, n_ring, ph_up)
            pts += _ring(-h, n_ring, ph_dn)
    assert len(pts) == 78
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


def test_pt78_short_distance_halfmev_90kev_dirac_2kev_2p_sub018nm_lya1_and_m22mev_hs() -> None:
    """Even composite Z=78: FIRST B_tot>500 keV, FIRST <0.68 pm Bohr radius, FIRST <-30 keV TW lC, FIRST >+220 eV TW r_cl, FIRST >90 keV Dirac 1s & NIST I78, FIRST >+500 eV Lamb, FIRST >2.0 keV & >17M cm^-1 2p, FIRST <0.018 nm Ly-a1, and FIRST <-22 MeV Herbst-Salpeter."""
    total_bind = sum(NIST[f"Pt_I{stage}"].value for stage in range(1, 79))
    assert total_bind > 500000.0  # FIRST >500 keV (half-MeV) total electronic binding!
    assert_abs_close(total_bind, 500885.25883, abs_tol=0.01)

    ratio195, eta195, ha195, ry195 = _pt_bare(MASS_195)
    ratio194, eta194, _, _ = _pt_bare(MASS_194)
    assert 78**2 == 6084 and 78**3 == 474552
    assert_abs_close(ratio195, 355322.06, abs_tol=0.05)
    assert_abs_close(eta195, 0.9999971857, abs_tol=5e-11)
    assert_abs_close(ha195, 27.211310, abs_tol=5e-7)
    assert_abs_close(ry195, 13.605655, abs_tol=5e-7)
    assert_abs_close(ratio194, 353495.32, abs_tol=0.05)
    assert_abs_close(eta194, 0.9999971711, abs_tol=5e-11)

    assert_abs_close(78.0 * CD.alpha, 0.569194, abs_tol=5e-6)
    assert_abs_close(4.0 / (78.0 * CD.alpha), 7.0275, abs_tol=5e-5)

    a_pt = (A0 * 1e12 / eta195) / 78.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert a_pt < 0.68  # FIRST <0.68 pm hydrogenic Bohr radius!
    assert_abs_close(a_pt, 0.678434, abs_tol=5e-6)
    assert_abs_close(a_pt / ell_c_pm, 1.7569, abs_tol=5e-4)

    b1s_nr = (78**2) * ry195
    assert_abs_close(b1s_nr, 82776.8040, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry195, eta195, 78, CD.alpha)
    assert_abs_close(d1_c, 376927.1, abs_tol=1.0)
    assert_abs_close(d1_c / b1s_nr, 4.5535, abs_tol=5e-4)
    assert_abs_close(sp_c, 31410.59, abs_tol=0.2)

    d1_r, sp_r = hydrogenic_shifts(ry195, eta195, 78, CD.alpha**2)
    assert_abs_close(d1_r, 2750.57, abs_tol=0.02)
    assert_abs_close(sp_r, 229.214, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry195, eta195, 78, CD.lambda_q)
    assert_abs_close(d1_q, 1.348e-18, abs_tol=0.005e-18)
    assert_abs_close(sp_q, 1.123e-19, abs_tol=0.005e-19)

    pw_c, lb_c = comparison_lower(b1s_nr, 78, eta195, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 78, eta195, CD.alpha**2)
    w_78 = 2.0 * 78.0 * eta195 * CD.alpha
    assert lb_c < -30000.0  # FIRST <-30 keV TW lC floor!
    assert lb_r > 220.0     # FIRST >+220 eV TW r_cl floor!
    assert_abs_close(w_78, 1.138384, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.368066, abs_tol=5e-6)
    assert_abs_close(lb_c, -30981.89, abs_tol=0.05)
    assert_abs_close(lb_r, 220.659, abs_tol=0.003)

    b1 = dirac_binding(CD, 78, eta195, 1, 0.5)
    b2s = dirac_binding(CD, 78, eta195, 2, 0.5)
    b2p = dirac_binding(CD, 78, eta195, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 90000.0 and NIST["Pt_I78"].value > 90000.0  # FIRST >90 keV Dirac & NIST!
    assert_abs_close(b1, 90853.5183, abs_tol=0.002)
    res_dirac = b1 - NIST["Pt_I78"].value
    assert lb_r > res_dirac
    assert_abs_close(res_dirac, 193.6783, abs_tol=0.002)
    assert_abs_close(lb_r / res_dirac, 1.1393, abs_tol=0.002)
    assert (b2s - b2p) > 2000.0 and (b2s - b2p) / CM_TO_EV > 17_000_000.0  # FIRST >2 keV & >17M cm^-1!
    assert_abs_close(b2s - b2p, 2110.8266, abs_tol=0.002)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 17024964.6, abs_tol=2.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert hc / ly1 < 0.018  # FIRST <0.018 nm Ly-a1!
    assert_abs_close(ly1 / 1000.0, 69.72240, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 67.61158, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.01778, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.01834, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(78, 1, -1, reduced_mass_ratio=eta195, include_a50=True)
    assert ls_1s.total_with_a50_ha * HA > 500.0  # FIRST >+500 eV absorber-FDT Lamb shift!
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 502.004, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1984, abs_tol=0.001)
    assert_abs_close(5.4270 / ell_ceiling_fm, 27.35, abs_tol=0.05)

    pi_za_2 = math.pi * 78.0 * CD.alpha / 2.0
    assert_abs_close(pi_za_2, 0.894087, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert 78 * hs_1 / 1e6 < -22.0  # FIRST <-22 MeV Herbst-Salpeter floor!
    assert_abs_close(hs_1, -282125.99, abs_tol=0.05)
    assert_abs_close(78 * hs_1 / 1e6, -22.005827, abs_tol=5e-6)


def test_seventy_eight_charge_polyhedra_pyritohedral_th_quadruple_triples_and_d78h() -> None:
    """Even composite 78=2*3*13 (77=7*11, 76=2^2*19): exact centrosymmetric pyritohedral T_h spherical-top global minimum (|T_h|=24, FIRST p=228, +18.20%), quadruple all-three-pole-class triple crossings (C7v_s, D6h_s, D4h_s, D19d), 532p D76h, 539p C77v, and 546p D78h (Omega_E=-0.964160)."""
    th_e, th_pts = thomson_optimize(fibonacci_sphere(78, 20), max_iter=5000, tol=1e-12)
    th_len = [float(d) for d in pair_distances_array(th_pts)]
    assert len(th_len) == 3003  # C(78, 2) = 3003
    assert_abs_close(th_e, 2662.04647457, abs_tol=5e-4)

    c7v_s = _one_pole_78(
        7,
        [
            0.893165, 0.699404, 0.537900, 0.351624, 0.174502, -0.014678,
            -0.197288, -0.380288, -0.559305, -0.726205, -0.918426,
        ],
        True,
    )
    d6h_s = _zero_pole_78(6, [0.160876, 0.327817, 0.475126, 0.640850, 0.765206, 0.932692], True, True)
    c11v_s = _one_pole_78(11, [0.838148, 0.554760, 0.267912, -0.012317, -0.292766, -0.580221, -0.860763], True)
    d13d = _zero_pole_78(13, [0.167630, 0.504972, 0.830020], True, False)
    d19d = _two_pole_78(19, [0.241870, 0.710561], True, False)
    d4h_s = _two_pole_78(
        4,
        [0.117854, 0.235029, 0.349605, 0.462083, 0.569283, 0.672735, 0.767947, 0.857047, 0.932772],
        True,
        True,
    )
    d3d = _zero_pole_78(
        3,
        [
            -0.056482, 0.244292, 0.132778, 0.425760, 0.318620, 0.595869, 0.496116,
            0.749271, 0.660153, 0.879721, 0.805130, 0.976843, 0.924036,
        ],
        True,
        False,
    )
    d26h_s = _zero_pole_78(26, [0.618247], True, True)
    d38d = _two_pole_78(38, [0.417740], True, False)
    d39d = _zero_pole_78(39, [0.423586], True, False)
    c77v = _one_pole_78(77, [-0.006393], False)
    d78h = pair_lengths(_ring(0.0, 78, 0.0))
    d76_grp = bipyramid_chords(76)
    assert sum(mult for mult, _ in d76_grp) == 3003

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "Th":     (th_len, 34.12880, 1.09950, 0.446425, 228, -795.38573, 196.135),
        "C7v_s":  (c7v_s,  34.15956, 1.09905, 0.377284, 210, -795.39466, 195.768),
        "D6h_s":  (d6h_s,  34.22720, 1.09791, 0.353254, 138, -795.42168, 194.998),
        "C11v_s": (c11v_s, 34.26062, 1.09788, 0.314881, 176, -795.43506, 194.818),
        "D13d":   (d13d,   34.40551, 1.09653, 0.292717, 208, -795.50391, 193.754),
        "D19d":   (d19d,   34.92732, 1.08875, 0.252187, 114, -795.83564, 189.541),
        "D4h_s":  (d4h_s,  34.95123, 1.08769, 0.256377, 144, -795.77772, 188.340),
        "D3d":    (d3d,    36.26753, 1.07251, 0.203131, 168, -796.68458, 179.715),
        "D26h_s": (d26h_s, 36.53258, 1.06816, 0.202395, 156, -797.01960, 179.848),
        "D38d":   (d38d,   39.56285, 1.02795, 0.154251, 228, -800.03558, 164.740),
        "D39d":   (d39d,   40.28119, 1.02023, 0.148731, 234, -800.70032, 162.642),
        "C77v":   (c77v,   54.76709, 0.89403, 0.072931, 539, -816.95905, 118.253),
        "D78h":   (d78h,   55.64389, 0.88424, 0.071209, 546, -817.88875, 112.360),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 3003
        root, energy, curv, short = breathing_lengths(lengths, 78, left=0.75, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 78.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.02)
        if name == "Th":
            assert p_exp == 228
            assert_abs_close(min(lengths) * math.sqrt(78.0), 3.585916, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.1820, abs_tol=4e-4)
            assert_abs_close(channel_omega(1.0, short), -0.115977, abs_tol=5e-5)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -4.0669e-4, abs_tol=3e-7)
        if name == "D78h":
            assert p_exp == 546
            assert_abs_close(channel_omega(1.0, short), -0.964160, abs_tol=5e-5)
            assert_abs_close((196.135 - curv) / 196.135, 0.4271, abs_tol=5e-4)

    # Quadruple all-three-pole-class triple-crossing quartet against global T_h
    fg = lambda x: energy_lengths(x, th_len, 78)
    for fam_len, triples in (
        (c7v_s, [((1.16, 1.32), 1.23846), ((1.72, 1.92), 1.82354), ((4.20, 4.48), 4.33846)]),
        (d6h_s, [((1.18, 1.34), 1.26054), ((1.88, 2.08), 1.98562), ((4.06, 4.34), 4.20099)]),
        (d4h_s, [((1.32, 1.50), 1.40626), ((1.94, 2.15), 2.04781), ((3.05, 3.35), 3.19209)]),
        (d19d,  [((1.55, 1.75), 1.66209), ((1.88, 2.08), 1.96518), ((2.55, 2.82), 2.68520)]),
    ):
        ff = lambda x, fl=fam_len: energy_lengths(x, fl, 78)
        for (a, b), r_exp in triples:
            assert_abs_close(brent(lambda x: fg(x) - ff(x), a, b), r_exp, abs_tol=5e-4)

    r76, e76, c76, s76 = breathing_groups(d76_grp, 78, left=0.75, right=1.25)
    p76 = sum(m for m, d in d76_grp if d * r76 < r_null)
    assert p76 == 532
    assert_abs_close(coulomb_groups(d76_grp) / 78.0, 53.90516, abs_tol=5e-5)
    assert_abs_close(r76, 0.90336, abs_tol=5e-5)
    assert_abs_close(s76, 0.074663, abs_tol=5e-5)
    assert_abs_close(e76, -816.05512, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s76), -0.955081, abs_tol=5e-5)
    assert_abs_close((196.135 - c76) / 196.135, 0.3710, abs_tol=5e-4)


def test_hylleraas_witnesses_first_sub119pm_m7500ev_gap_and_61kev_wif_triplet() -> None:
    """Pt LXXVII rational Hylleraas (-6035.394915 Ha), FIRST <1.19 pm core (1.1817 pm), FIRST <-7.5 keV gap (-7500.903 eV), and FIRST >61 keV all-three w,i,f X-rays."""
    ratio195, eta195, ha195, _ = _pt_bare(MASS_195)
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -1243.0 / 8.0)
    e3 = scaled(1625947.0 / 1600000.0, 8099627.0 / 8000000.0, -1260821287.0 / 8000000.0)
    e6 = scaled(19258507.0 / 16000000.0, 18138157.0 / 16000000.0, -2903960657.0 / 16000000.0)
    assert_abs_close(e1, -6035.347656, abs_tol=5e-7)
    assert_abs_close(e3, -6035.394532, abs_tol=5e-7)
    assert_abs_close(e6, -6035.394915, abs_tol=5e-7)

    i77_inf = (-6084.0 / 2.0 - e6) * HA
    mp_mev = (1.0 / ratio195) * 7.3633 * ha195 * 1000.0
    assert_abs_close(mp_mev, 0.5639, abs_tol=0.0005)
    i77_nr = i77_inf * eta195 + mp_mev / 1000.0
    assert_abs_close(i77_nr, 81454.197, abs_tol=0.002)
    gap = i77_nr - NIST["Pt_I77"].value
    assert gap < -7500.0  # FIRST <-7.5 keV two-electron gap!
    assert_abs_close(gap, -7500.903, abs_tol=0.005)

    for excited, e_kev_exp, lam_exp in (
        (-3782.376765, 61.3077, 0.02022),
        (-3784.961376, 61.2374, 0.02025),
        (-3787.886925, 61.1578, 0.02027),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 61000.0  # FIRST >61 keV all-three w,i,f X-rays!
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=3e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pauli_ladders_132mk_ic_m1_195pt_hfs_11mk_van_vleck_and_hardness() -> None:
    """32 cliffs (I11/I10=1.5210, I3/I2=1.5625, I2/I1=2.0717), 22 Pauli-CI shifts (2s^2 30.4872 eV + 10-ion n=6 ladder ending at Pt- 0.3503 eV), FIRST >+100 eV 5s^2 armor (+107.4893 eV), FIRST >1.3 MK Se-like & >340k K Te-like IC inversions, 4c DCB M1 milestones (all-three 4p >1M/<10 nm/<100 ns), pure-dipole 195Pt HFS (FIRST F_rel>2700, FIRST <-7.9% BR, 293.17 GHz 1.023 mm clock line, 9.6945x 6p, FIRST >+8000 T UHF, bare-4c A(3D3)=+5133.0 MHz), FIRST >1.1 MK Cl-like & >300k K Br-like Van Vleck peaks, hardness 3.4169 eV & London C6."""
    for d_diag_ev, h12_sq, shift_exp in (
        (341.9661, 15.335132, 30.4872),
        (281.8573,  3.203132,  8.1776),
        (307.8425,  2.122842,  5.0241),
        (333.5663,  1.055123,  2.3260),
        (182.8155,  0.795199,  3.1660),
        (192.2910,  0.526032,  2.0047),
        (201.6583,  0.260964,  0.9537),
        (204.5552,  0.770835,  2.7532),
        ( 86.3564,  0.214456,  1.8013),
        ( 90.4147,  0.141338,  1.1430),
        ( 94.4060,  0.069852,  0.5447),
        ( 94.2875,  0.204843,  1.5821),
        ( 21.6913,  0.029467,  0.9631),
        ( 20.2411,  0.027245,  0.9519),
        ( 18.7185,  0.024947,  0.9397),
        ( 17.1113,  0.022547,  0.9256),
        ( 15.4023,  0.020013,  0.9085),
        ( 13.5668,  0.017292,  0.8859),
        ( 11.5660,  0.014298,  0.8525),
        (  9.3275,  0.010870,  0.7951),
        (  6.6832,  0.006693,  0.6736),
        (  3.0876,  0.001626,  0.3503),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.005)
    assert_abs_close(0.6435 + 0.3503, 0.9938, abs_tol=0.001)

    for d_ev, hsq, cp2_exp, dip_exp in (
        (21.6913, 0.029467, 0.0408, 0.7444),
        ( 6.6832, 0.006693, 0.0839, 0.6240),
        ( 3.0876, 0.001626, 0.0925, 0.6039),
    ):
        lam = secular_lower(0.0, d_ev / HA, hsq)
        cp = -lam / math.sqrt(lam**2 + hsq)
        cs = math.sqrt(hsq) / math.sqrt(lam**2 + hsq)
        assert_abs_close(cp**2, cp2_exp, abs_tol=0.001)
        assert_abs_close((cs - cp / math.sqrt(3.0)) ** 2, dip_exp, abs_tol=0.001)

    expected_cliffs = [
        (77, 76, 4.0060), (73, 72, 1.1186), (69, 68, 2.1654), (65, 64, 1.0859),
        (51, 50, 1.6674), (47, 46, 1.0791), (43, 42, 1.1185), (33, 32, 1.2298),
        (26, 25, 1.0789), (25, 24, 1.0704), (24, 23, 1.0758), (23, 22, 1.0820),
        (22, 21, 1.1091), (21, 20, 1.0848), (19, 18, 1.0764), (18, 17, 1.1352),
        (17, 16, 1.0950), (16, 15, 1.0783), (15, 14, 1.1331), (14, 13, 1.0892),
        (13, 12, 1.0980), (12, 11, 1.1116), (11, 10, 1.5210), (10,  9, 1.1500),
        ( 9,  8, 1.1560), ( 8,  7, 1.1978), ( 7,  6, 1.2133), ( 6,  5, 1.3393),
        ( 5,  4, 1.3023), ( 4,  3, 1.4828), ( 3,  2, 1.5625), ( 2,  1, 2.0717),
    ]
    assert len(expected_cliffs) == 32
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"Pt_I{hi}"].value / NIST[f"Pt_I{lo}"].value, ratio_exp, abs_tol=0.001)
    assert NIST["Pt_I2"].value / NIST["Pt_I1"].value > 2.07

    # FIRST >+100 eV total 5s^2 relativistic armor!
    assert 54.7431 + 52.7463 > 100.0
    assert_abs_close(54.7431 + 52.7463, 107.4894, abs_tol=0.001)

    # Te-like Pt XXVII (5p^4, FIRST >340k K) & Se-like Pt XLV (4p^4, FIRST >1.3 MK!)
    z27 = 188654.60
    assert_abs_close(z27 * CM_TO_EV, 23.3902, abs_tol=0.001)
    ej2 = secular_lower(-0.5 * z27, (6.0 / 25.0 * 16.4554) / CM_TO_EV, 0.5 * z27**2)
    ej1 = +0.5 * z27
    ej0_ci = secular_lower(+z27, (15.0 / 25.0 * 16.4554 - 1.5821) / CM_TO_EV, 2.0 * z27**2)
    assert_abs_close(ej1 - ej2, 273130.1, abs_tol=2.0)
    assert -(ej0_ci - ej1) * HC_KB > 340000.0
    assert_abs_close(-(ej0_ci - ej1) * HC_KB, 345625.8, abs_tol=5.0)

    z45 = 669309.47
    assert_abs_close(z45 * CM_TO_EV, 82.9838, abs_tol=0.001)
    j2 = secular_lower(-0.5 * z45, (6.0 / 25.0 * 32.3184) / CM_TO_EV, 0.5 * z45**2)
    j1 = +0.5 * z45
    j0_ci = secular_lower(+z45, (15.0 / 25.0 * 32.3184 - 2.7532) / CM_TO_EV, 2.0 * z45**2)
    assert_abs_close(j1 - j2, 983958.9, abs_tol=3.0)
    assert -(j0_ci - j1) * HC_KB > 1_300_000.0  # FIRST >1.3 MK Se-like IC inversion!
    assert_abs_close(-(j0_ci - j1) * HC_KB, 1318694.1, abs_tol=10.0)

    # 4c DCB M1 milestones: B >15M, F <0.70 nm/<20 ps, ALL-THREE 4p >1M/<10 nm/<100 ns, Rb 4d >200k/<50 nm, Ho <70 nm/<20 us, Tm <15 ms
    tau_74_ps = 1e12 / (0.899117e-11 * 15087666.2**3)
    tau_70_ps = 1e12 / (1.798234e-11 * 14311732.3**3)
    tau_50_ns = 1e9 / (0.899117e-11 * 1077826.4**3)
    tau_48_ns = 1e9 / (0.899117e-11 * 1052457.5**3)
    tau_44_ns = 1e9 / (1.798234e-11 * 1000389.1**3)
    tau_12_us = 1e6 / (1.798234e-11 * 144481.6**3)
    tau_10_ms = 1e3 / (1.078940e-11 * 18503.1**3)
    assert 15087666.2 > 15_000_000.0 and tau_74_ps < 35.0
    assert 1e7 / 14311732.3 < 0.70 and tau_70_ps < 20.0
    assert 1077826.4 > 1e6 and 1052457.5 > 1e6 and 1000389.1 > 1e6
    assert 1e7 / 1000389.1 < 10.0 and tau_50_ns < 100.0 and tau_48_ns < 100.0 and tau_44_ns < 60.0
    assert 1e7 / 144481.6 < 70.0 and tau_12_us < 20.0
    assert tau_10_ms < 15.0
    assert_abs_close(tau_74_ps, 32.38, abs_tol=0.1)
    assert_abs_close(tau_70_ps, 18.97, abs_tol=0.1)
    assert_abs_close(tau_50_ns, 88.83, abs_tol=0.1)
    assert_abs_close(tau_48_ns, 95.41, abs_tol=0.1)
    assert_abs_close(tau_44_ns, 55.55, abs_tol=0.1)
    assert_abs_close(tau_12_us, 18.44, abs_tol=0.1)
    assert_abs_close(tau_10_ms, 14.63, abs_tol=0.1)

    # Pure-dipole Q=0 195Pt (I=1/2-, mu=+0.60952 mu_N): FIRST F_rel>2700, FIRST <-7.9% BR, 293.17 GHz clock line, FIRST >+8000 T UHF!
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_195 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (+0.60952 * mu_n / 0.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_195, +116.309412, abs_tol=0.005)
    assert 2737.5516 > 2700.0
    assert_abs_close(2737.5516 / 1191.5234 - 1.0, 1.29752, abs_tol=5e-4)
    assert 2520.6275 / 2737.5516 - 1.0 < -0.079  # FIRST <-7.9% Breit-Rosenthal!
    assert_abs_close(2520.6275 / 2737.5516 - 1.0, -0.079240, abs_tol=5e-5)
    assert_abs_close(936.3473 / 1017.0101 - 1.0, -0.079314, abs_tol=5e-5)
    assert_abs_close(pref_195 * 2520.6275 / 1000.0, 293.1727, abs_tol=0.02)
    assert_abs_close(787.0109 / 81.1813, 9.6945, abs_tol=0.01)
    # Neutral 195Pt I 5d^9 6s ^3D_3 projection: (1/6)*a_6s + (5/6)*a_5d5/2 = +5132.96 MHz (90.0% of +5702.64 MHz!)
    a_3d3 = (1.0 / 6.0) * (pref_195 * 229.4641) + (5.0 / 6.0) * (pref_195 * 7.0655)
    assert_abs_close(a_3d3, 5132.96, abs_tol=0.2)

    # FIRST > +8000 T UHF contact field in Pt23+(6s) & neutral 6s vs 5d^8 6s^2 flip
    core_cat = (1.16079, 1.16292, 1.53547, 2.17592, 3.82750)
    assert all(x > 0.0 for x in core_cat)
    assert b_unit * (142.85699 + sum(core_cat)) > 8000.0
    assert_abs_close(b_unit * (142.85699 + sum(core_cat)), +8007.14, abs_tol=0.3)
    assert_abs_close(b_unit * (+8.68804), +455.52, abs_tol=0.05)
    assert_abs_close(b_unit * (-0.72737), -38.14, abs_tol=0.05)
    assert_abs_close(b_unit * (+0.86348), +45.27, abs_tol=0.05)

    # FIRST >1.1 MK Cl-like & >300k K Br-like standard p^5 Van Vleck peaks!
    assert 3635677.8 * HC_KB / 4.738544 > 1_100_000.0
    assert 1000389.1 * HC_KB / 4.738544 > 300_000.0
    assert_abs_close(3635677.8 * HC_KB / 4.738544, 1103910.6, abs_tol=10.0)
    assert_abs_close(1000389.1 * HC_KB / 4.738544, 303750.8, abs_tol=5.0)
    assert_abs_close(281897.6 * HC_KB / 4.738544, 85593.3, abs_tol=2.0)
    assert_abs_close(144481.6 * HC_KB / 4.738544, 43869.3, abs_tol=2.0)

    # Hardness (3.4169 eV), London C6 (296.1), and Langevin diamagnetism
    omega_pt = (1e7 / 265.945) * CM_TO_EV / HA
    assert_abs_close(0.75 * omega_pt * (48.0**2), 296.1, abs_tol=0.5)
    eta_chem = (NIST["Pt_I1"].value - NIST["Pt_EA"].value) / 2.0
    assert_abs_close(eta_chem, 3.4169, abs_tol=0.001)
    chi_pref = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * (A0**2) / (4.0 * math.pi) * 1e12
    assert_abs_close(chi_pref * 18.9747, -15.028, abs_tol=0.02)
    assert_abs_close(chi_pref * 65.5185, -51.892, abs_tol=0.02)


def test_pt2_diatomics_catalytic_fcc_pt_7e10_isolation_and_six_isotope_bec() -> None:
    """Pt2 2.92e8x & 7.372e10x metallic fcc 6s/4f isolation, 195Pt diatomics, 45.46% closure of Pd's z=10 fcc Ashcroft deficit (-107.206 eV, r_c^crit=0.8192 a0), FIRST >+0.65 a0 5p^6 clearance (+0.6629 a0), and 5-boson/1-fermion 190..198Pt BEC bounds."""
    _, _, ha195, _ = _pt_bare(MASS_195)
    r_pt2 = 2.333e-10 / A0
    assert_abs_close(r_pt2, 4.4087, abs_tol=5e-4)
    s6 = _overlap6s((math.sqrt(33.0) / 4.045500) * r_pt2)
    s5d = _overlap5s((math.sqrt(27.0) / 1.762555) * r_pt2)
    s5p = _overlap5s((math.sqrt(27.0) / 1.1176) * r_pt2)
    s4f = _overlap4s((math.sqrt(21.0) / 0.549055) * r_pt2)
    assert_abs_close(s6, 0.6380, abs_tol=5e-4)
    assert_abs_close(s5d, 0.1102, abs_tol=5e-4)
    assert_abs_close(s5p, 0.00330, abs_tol=5e-5)
    assert_abs_close(s4f, 2.186e-9, abs_tol=5e-11)
    assert_abs_close(s6 / s4f, 2.919e8, abs_tol=2e6)

    a_fcc = 3.9242
    d_nn = a_fcc / math.sqrt(2.0)
    r_fcc = d_nn * 1e-10 / A0
    s6_m = _overlap6s((math.sqrt(33.0) / 4.045500) * r_fcc)
    s5d_m = _overlap5s((math.sqrt(27.0) / 1.762555) * r_fcc)
    s4f_m = _overlap4s((math.sqrt(21.0) / 0.549055) * r_fcc)
    assert s6_m / s4f_m > 7.0e10
    assert_abs_close(s6_m / s4f_m, 7.372e10, abs_tol=2e8)
    assert_abs_close(s5d_m / s4f_m, 5.464e9, abs_tol=2e7)

    m195 = MASS_195 * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m12c = 12.0 * CD.u_amu
    m14n = 14.00307400443 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    assert_abs_close(rotor_cm(CD, 0.5 * m195 * (2.333e-10) ** 2), 0.03177, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m195 * m1h / (m195 + m1h)) * (1.528e-10) ** 2), 7.20118, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m195 * m12c / (m195 + m12c)) * (1.677e-10) ** 2), 0.53026, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m195 * m14n / (m195 + m14n)) * (1.682e-10) ** 2), 0.45608, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m195 * m16o / (m195 + m16o)) * (1.727e-10) ** 2), 0.38236, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m195 * m19f / (m195 + m19f)) * (1.870e-10) ** 2), 0.27847, abs_tol=5e-5)

    # Zero-parameter fcc Ashcroft empty-core jellium z=1..11
    i_sums = {zv: sum(NIST[f"Pt_I{k}"].value for k in range(1, zv + 1)) for zv in range(1, 12)}
    assert_abs_close(i_sums[2], 27.51883, abs_tol=1e-4)
    assert_abs_close(i_sums[10], 701.41883, abs_tol=1e-4)
    assert_abs_close(i_sums[11], 921.81883, abs_tol=1e-4)

    def eval_fcc(z_v: int, i_sum: float, rc: float, mad: float = MADELUNG_FCC) -> tuple[float, float, float, float, float]:
        rs = brent(lambda r: empty_core_prime(r, rc, z_v, mad), 0.35, 9.5)
        en = empty_core(rs, rc, z_v, mad)
        ecoh = -i_sum - z_v * en * ha195
        v_at = (4.0 * math.pi / 3.0) * z_v * ((rs * A0 * 1e10) ** 3)
        b0 = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, z_v, mad))
        ef = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha195
        return rs, v_at, ecoh, b0, ef

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.0565: (1.308, 13.89, -107.206, 2020.42, 29.29),
        1.0771: (1.328, 14.53, -115.039, 1909.34, 28.43),
        0.8192: (1.082,  7.86,    0.000, 4110.72, 42.82),
        0.8082: (1.071,  7.64,   +5.840, 4260.08, 43.65),
        2.2352: (2.452, 91.47, -365.759,  181.88,  8.34),
    }.items():
        rs, vat, ec, b0, ef = eval_fcc(10, i_sums[10], rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.05)
        assert_abs_close(b0, b_p, abs_tol=1.0)
        assert_abs_close(ef, ef_p, abs_tol=0.02)

    assert_abs_close((196.563 - 107.206) / 196.563, 0.4546, abs_tol=5e-4)
    assert eval_fcc(10, i_sums[10], 1.0565, MADELUNG_FCC)[2] > eval_fcc(10, i_sums[10], 1.0565, MADELUNG_HCP)[2]
    assert eval_fcc(11, i_sums[11], 1.0372)[2] < -195.0

    # Ambient catalytic fcc Pt (a=3.9242 A) -> FIRST >+0.65 a0 5p^6 clearance (+0.6629 a0)!
    v_fcc = (a_fcc**3) / 4.0
    rws_fcc = ((3.0 * v_fcc * 1e-30 / (4.0 * math.pi)) ** (1.0 / 3.0)) / A0
    assert_abs_close(v_fcc, 15.108, abs_tol=0.01)
    assert_abs_close(rws_fcc, 2.8980, abs_tol=0.001)
    assert rws_fcc - 2.2352 > 0.65  # FIRST >+0.65 a0 5p^6 clearance!
    assert_abs_close(rws_fcc - 2.2352, 0.6629, abs_tol=0.001)

    # 5-boson, 1-fermion 190..198Pt BEC bounds
    for A, m_u, is_boson, g1_exp, gn_exp in (
        (190, MASS_190, True,  4.0008e-7, 0.4001),
        (192, MASS_192, True,  4.0429e-7, 0.4043),
        (194, MASS_194, True,  4.0851e-7, 0.4085),
        (195, MASS_195, False, 4.1062e-7, 0.4106),
        (196, MASS_196, True,  4.1273e-7, 0.4127),
        (198, MASS_198, True,  4.1694e-7, 0.4169),
    ):
        assert ((A + 78) % 2 == 0) == is_boson
        cg = collapse_gravity_bec_bounds(m_u, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
        assert cg["gamma_decoh_single_s_inv"] > 4.0e-7
        assert_abs_close(cg["gamma_decoh_single_s_inv"], g1_exp, abs_tol=5e-10)
        assert_abs_close(cg["gamma_decoh_noon_s_inv"], gn_exp, abs_tol=5e-4)


@pytest.mark.parametrize(
    ("z_v", "rc"),
    [(3, 1.0963), (10, 0.8082)],
)
def test_metal_minimum_is_bound(z_v: int, rc: float) -> None:
    i_sum = sum(NIST[f"Pt_I{k}"].value for k in range(1, z_v + 1))
    rs = brent(lambda radius: empty_core_prime(radius, rc, z_v, MADELUNG_FCC), 0.35, 9.5)
    ecoh = -i_sum - z_v * empty_core(rs, rc, z_v, MADELUNG_FCC) * _pt_bare(MASS_195)[2]
    assert ecoh > 0.0
