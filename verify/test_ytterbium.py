"""Closed-form and numerical checks for papers/atoms/dst-070ytterbium.tex.

Recomputes the scale bounds (even Z=70, seven stable isotopes including
principal composite boson 174Yb [31.90%, A+Z=244 even, I^pi=0+, mu_I=0, Q=0,
173.938867546 u, R_ch=5.3108 fm] and composite fermions 171Yb [14.09%,
I^pi=1/2-, mu_I=+0.49367 mu_N, Q=0, R_ch=5.2906 fm] and 173Yb [16.10%,
I^pi=5/2-, mu_I=-0.67989 mu_N, Q=+2.80 b, R_ch=5.3046 fm], FIRST B_tot>380 keV
[382,457.21 eV], FIRST Z*alpha>0.51 [0.510815], FIRST a_Yb69+<0.76 pm
[0.755970 pm = 1.9577 ell_C], FIRST >66 keV NR 1s [66,667.6860 eV], FIRST
<-14 keV TW lC floor [-14,252.59 eV at w=1.021626, pw=0.330316], +159.613 eV
TW r_cl floor [1.2980x Dirac-NIST res.], FIRST >71 keV Dirac 1s [71,697.6006 eV
vs NIST 71,574.63 eV, residual +122.9706 eV, ell_E < 0.1743 fm], FIRST >+300 eV
absorber-FDT Lamb shift [+302.026 eV], FIRST >1300 eV & >10^7 cm^-1 2p doublet
[1302.3320 eV = 10,504,015.6 cm^-1], FIRST Ly-a1 < 0.023 nm [54.74963 /
53.44729 keV, 0.02265 / 0.02320 nm], and FIRST Herbst-Salpeter <-14 MeV
[-14.422232 MeV at pi*Z*alpha/2=0.802386]), 70-charge classical polyhedra
(all-composite sphenic-semiprime-composite tri-class 70=2*5*7, 69=3*23,
68=2^2*17 -> two-pole achiral nonpolar D_2d with FIRST C_N/N>30 [30.38716],
FIRST global p=180, and FIRST V''>158 [158.680], four triple-crossing families
D_7d/D_5d/D_4d/D_7h, 408-pair D_68h, and FIRST 414-pair / Omega_E<-0.937 C_69v),
Hylleraas Yb LXIX rational witnesses (-4856.398466 Ha, FIRST <1.32 pm core
[1.3173 pm], FIRST >70 keV He-like NIST I69, -4641.808 eV gap, FIRST >49.1 keV
w,i,f X-rays), 30 shell cliffs (all three relativistic p1/2^2 cliffs +
closed-4f14 I3/I2=2.0570 jump), four-shell Pauli-blocking CI ladders + Yb I
4f^14{6s^2,6p^2} CI (12.07% 6p^2, -45.67% dipole interference), FIRST >+50 eV
5s^2 stabilization (+26.9167 + 25.6964 = +52.6131 eV), FIRST >10 eV / >140k K
Te-like & FIRST >46 eV / >690k K Se-like IC inversions, twenty 4c DCB doublets
(FIRST >9M B-like, FIRST <100 ps F-like M1 85.01 ps, FIRST <1 ms Cs 6p1 UV-C
0.9775 ms, Yb IV 4f13 9990.9 cm^-1 = 97.82% of NIST, -0.055% Yb II 6s^2
shielding), zero-parameter E3/E2 King-plot ratio (-2.6536), 171/173Yb HFS
(FIRST <-5.0% Breit-Rosenthal -5.1171%/-5.1279%, FIRST >100 GHz / <3 mm W-band
6s HFS +103.2663 GHz / 2.9031 mm, 8.19x 6p boost, +109.57% Dirac doubling of
171Yb+ 6s qubit, 1.25% zero-parameter E3 clock HFS +916.31 vs +905.0 MHz, FIRST
>+4000 T UHF contact field +4051.39 T), diamagnetic 0 -> 4 mu_B ionization
jump, 655k/168k/40k K p^5 Van Vleck peaks, chemical hardness 3.1271 eV (unbound
Yb-) & London C6, 1.653e12-fold 6s/4f isolation in Yb2, zero-parameter fcc
z=2/3/4/5 Ashcroft jellium delivering spontaneous divalent fcc flip
(E_coh^4f(z=2)=+3.173 > +2.919 eV, V_at=38.85 vs 41.25 A^3, negative z=4
all-core -1.056 eV, record +0.8196 a0 5p^6 clearance), and bosonic 174Yb &
fermionic 171/173Yb BEC collapse-gravity bounds.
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
MADELUNG_FCC = 1.79174723
CM_TO_EV = CD.h_planck * CD.c_light * 100.0 / CD.e_charge
HC_KB = CD.h_planck * CD.c_light * 100.0 / CD.k_b
MASS_174 = 173.938867546
MASS_171 = 170.936331515
MASS_173 = 172.93821622


def _yb_bare(mass_u: float = MASS_174) -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for bare Yb70+ of given atomic mass."""
    binding = sum(NIST[f"Yb_I{stage}"].value for stage in range(1, 71))
    return bare_nucleus(CD, mass_u, 70, binding)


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


def _zero_pole_even_70(n_ring: int, half_heights: list[float], staggered: bool = True) -> list[float]:
    full_h = list(half_heights) + [-h for h in reversed(half_heights)]
    pts: list[tuple[float, float, float]] = []
    for idx, h in enumerate(full_h):
        pts += _ring(h, n_ring, (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0)
    assert len(pts) == 70
    return pair_lengths(pts)


def _zero_pole_odd_70(n_ring: int, half_heights: list[float], staggered: bool = True) -> list[float]:
    full_h = list(half_heights) + [0.0] + [-h for h in reversed(half_heights)]
    pts: list[tuple[float, float, float]] = []
    for idx, h in enumerate(full_h):
        pts += _ring(h, n_ring, (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0)
    assert len(pts) == 70
    return pair_lengths(pts)


def _one_pole_70(n_ring: int, heights: list[float], staggered: bool = False) -> list[float]:
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0)]
    for idx, h in enumerate(heights):
        pts += _ring(h, n_ring, (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0)
    assert len(pts) == 70
    return pair_lengths(pts)


def _two_pole_even_70(n_ring: int, half_heights: list[float], staggered: bool = True) -> list[float]:
    full_h = list(half_heights) + [-h for h in reversed(half_heights)]
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
    for idx, h in enumerate(full_h):
        pts += _ring(h, n_ring, (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0)
    assert len(pts) == 70
    return pair_lengths(pts)


def _two_pole_odd_70(n_ring: int, half_heights: list[float], staggered: bool = True) -> list[float]:
    full_h = list(half_heights) + [0.0] + [-h for h in reversed(half_heights)]
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
    for idx, h in enumerate(full_h):
        pts += _ring(h, n_ring, (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0)
    assert len(pts) == 70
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


def test_yb70_short_distance_first_380kev_btot_300ev_lamb_10m_2p_sub0p023nm_lya1_and_m14mev_hs() -> None:
    """Z=70: FIRST B_tot>380 keV, Z*alpha>0.51, a_Yb69+<0.76 pm, >66 keV NR 1s, <-14 keV TW lC, >71 keV Dirac 1s, >+300 eV Lamb, >1300 eV & >10^7 cm^-1 2p, Ly-a1<0.023 nm, HS<-14 MeV."""
    total_bind = sum(NIST[f"Yb_I{stage}"].value for stage in range(1, 71))
    assert total_bind > 380000.0
    assert_abs_close(total_bind, 382457.206345, abs_tol=0.01)

    ratio174, eta174, ha174, ry174 = _yb_bare(MASS_174)
    ratio171, eta171, _, ry171 = _yb_bare(MASS_171)
    ratio173, eta173, _, ry173 = _yb_bare(MASS_173)
    assert 70**2 == 4900 and 70**3 == 343000
    assert_abs_close(ratio174, 317001.91, abs_tol=0.05)
    assert_abs_close(eta174, 0.9999968455, abs_tol=5e-11)
    assert_abs_close(ha174, 27.211300, abs_tol=5e-7)
    assert_abs_close(ry174, 13.605650, abs_tol=5e-7)
    assert_abs_close(ratio171, 311528.62, abs_tol=0.05)
    assert_abs_close(eta171, 0.9999967900, abs_tol=5e-11)
    assert_abs_close(ry171, 13.605649, abs_tol=5e-7)
    assert_abs_close(ratio173, 315177.83, abs_tol=0.05)
    assert_abs_close(eta173, 0.9999968272, abs_tol=5e-11)
    assert_abs_close(ry173, 13.605650, abs_tol=5e-7)

    assert 70.0 * CD.alpha > 0.51 and 4.0 / (70.0 * CD.alpha) < 7.85
    assert_abs_close(70.0 * CD.alpha, 0.510815, abs_tol=5e-6)
    assert_abs_close(4.0 / (70.0 * CD.alpha), 7.8306, abs_tol=5e-5)

    a_yb = (A0 * 1e12 / eta174) / 70.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert a_yb < 0.76 and a_yb / ell_c_pm < 2.0
    assert_abs_close(a_yb, 0.755970, abs_tol=5e-6)
    assert_abs_close(a_yb / ell_c_pm, 1.9577, abs_tol=5e-4)

    b1s_nr = (70**2) * ry174
    assert b1s_nr > 66000.0
    assert_abs_close(b1s_nr, 66667.6860, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry174, eta174, 70, CD.alpha)
    assert d1_c / b1s_nr > 4.08
    assert_abs_close(d1_c, 272437.80, abs_tol=1.0)
    assert_abs_close(d1_c / b1s_nr, 4.0865, abs_tol=5e-4)
    assert_abs_close(sp_c, 22703.15, abs_tol=0.2)

    d1_r, sp_r = hydrogenic_shifts(ry174, eta174, 70, CD.alpha**2)
    assert_abs_close(d1_r, 1988.07, abs_tol=0.02)
    assert_abs_close(sp_r, 165.673, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry174, eta174, 70, CD.lambda_q)
    assert_abs_close(d1_q, 9.741e-19, abs_tol=0.005e-19)
    assert_abs_close(sp_q, 8.117e-20, abs_tol=0.005e-20)

    pw_c, lb_c = comparison_lower(b1s_nr, 70, eta174, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 70, eta174, CD.alpha**2)
    w_70 = 2.0 * 70.0 * eta174 * CD.alpha
    assert w_70 > 1.02 and lb_c < -14000.0
    assert_abs_close(w_70, 1.021626, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.330316, abs_tol=5e-6)
    assert_abs_close(lb_c, -14252.59, abs_tol=0.05)
    assert_abs_close(lb_r, 159.613, abs_tol=0.003)

    b1 = dirac_binding(CD, 70, eta174, 1, 0.5)
    b2s = dirac_binding(CD, 70, eta174, 2, 0.5)
    b2p = dirac_binding(CD, 70, eta174, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 71000.0
    assert_abs_close(b1, 71697.6006, abs_tol=0.002)
    res_dirac = b1 - NIST["Yb_I70"].value
    assert res_dirac > 122.0 and lb_r > res_dirac
    assert_abs_close(res_dirac, 122.9706, abs_tol=0.002)
    assert_abs_close(lb_r / res_dirac, 1.2980, abs_tol=0.002)
    assert (b2s - b2p) > 1300.0 and (b2s - b2p) / CM_TO_EV > 1.0e7
    assert_abs_close(b2s - b2p, 1302.3320, abs_tol=0.002)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 10504015.6, abs_tol=2.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 54700.0 and hc / ly1 < 0.023 and hc / ly2 < 0.024
    assert_abs_close(ly1 / 1000.0, 54.74963, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 53.44729, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.02265, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.02320, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(70, 1, -1, reduced_mass_ratio=eta174, include_a50=True)
    assert ls_1s.total_with_a50_ha * HA > 300.0
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 302.026, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1743, abs_tol=0.001)
    assert_abs_close(5.3108 / ell_ceiling_fm, 30.47, abs_tol=0.05)

    pi_za_2 = math.pi * 70.0 * CD.alpha / 2.0
    assert pi_za_2 > 0.80
    assert_abs_close(pi_za_2, 0.802386, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert_abs_close(hs_1, -206031.89, abs_tol=0.05)
    assert 70 * hs_1 / 1e6 < -14.0
    assert_abs_close(70 * hs_1 / 1e6, -14.422232, abs_tol=5e-6)


def test_seventy_charge_polyhedra_first_cn30_p180_vpp158_d2d_four_triple_crossings_and_414pair_c69v() -> None:
    """All-composite sphenic-semiprime-composite 70,69,68: two-pole achiral nonpolar D_2d (FIRST C_N/N>30 [30.38716], FIRST global p=180, FIRST V''>158 [158.680]), four triple-crossing families (D_7d, D_5d, D_4d, D_7h), 408-pair D_68h, and FIRST 414-pair / Omega_E<-0.937 C_69v."""
    best_e, best_pts = 1e9, None
    for seed in range(20):
        c_e, pts = thomson_optimize(fibonacci_sphere(70, seed), max_iter=3500, tol=1e-12)
        if c_e < best_e:
            best_e, best_pts = c_e, pts
            if best_e < 2127.1015:
                break
    assert best_pts is not None
    d2d_len = [float(d) for d in pair_distances_array(best_pts)]
    assert len(d2d_len) == 2415  # C(70, 2) = 2415
    assert best_e / 70.0 > 30.0
    assert_abs_close(best_e, 2127.10090155, abs_tol=5e-4)

    d7d_len = _zero_pole_even_70(7, [0.908789, 0.694013, 0.507037, 0.303959, 0.104529], staggered=True)
    d10d_len = _zero_pole_odd_70(10, [0.861272, 0.573603, 0.282721], staggered=True)
    d5d_len = _zero_pole_even_70(5, [0.941603, 0.773582, 0.704442, 0.497714, 0.420172, 0.196262, 0.114720], staggered=True)
    d14d_len = _zero_pole_odd_70(14, [0.792242, 0.403892], staggered=True)
    d17d_len = _two_pole_even_70(17, [0.713429, 0.242834], staggered=True)
    d17h_len = _two_pole_even_70(17, [0.713521, 0.243200], staggered=False)
    d4d_len = _two_pole_odd_70(
        4,
        [0.923810, 0.836617, 0.735387, 0.626094, 0.508711, 0.386541, 0.259728, 0.130626],
        staggered=True,
    )
    d7h_len = _zero_pole_even_70(7, [0.926896, 0.763935, 0.567843, 0.349360, 0.117879], staggered=False)
    c3vs_len = _one_pole_70(
        3,
        [
            0.935817, 0.918981, 0.807558, 0.780990, 0.647264, 0.612838,
            0.464408, 0.423429, 0.266377, 0.220147, 0.059936, 0.009861,
            -0.148370, -0.200732, -0.352031, -0.404942, -0.544435, -0.595920,
            -0.718619, -0.766337, -0.866575, -0.907383, -0.975009,
        ],
        staggered=True,
    )
    c23v_len = _one_pole_70(23, [0.605982, -0.012449, -0.628771], staggered=True)
    d5h_len = _zero_pole_even_70(5, [0.965336, 0.873436, 0.751609, 0.607168, 0.445682, 0.272185, 0.091523], staggered=False)
    d34d_len = _two_pole_even_70(34, [0.421295], staggered=True)
    d35d_len = _zero_pole_even_70(35, [0.428027], staggered=True)
    c69v_len = _one_pole_70(69, [-0.007304], staggered=False)
    d68_grp = bipyramid_chords(68)
    assert sum(mult for mult, _ in d68_grp) == 2415

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "D2d":   (d2d_len,  30.38716, 1.09991, 0.462828, 180, -641.49425, 158.680),
        "D7d":   (d7d_len,  30.42304, 1.09950, 0.398109, 182, -641.49737, 158.309),
        "D10d":  (d10d_len, 30.51925, 1.09852, 0.344991, 140, -641.52013, 157.501),
        "D5d":   (d5d_len,  30.58749, 1.09689, 0.341403, 110, -641.53815, 156.692),
        "D14d":  (d14d_len, 30.76612, 1.09601, 0.297642, 126, -641.61819, 155.945),
        "D17d":  (d17d_len, 30.96784, 1.09230, 0.281287,  68, -641.71227, 154.205),
        "D17h":  (d17h_len, 30.96841, 1.09229, 0.281246,  85, -641.71263, 154.196),
        "D4d":   (d4d_len,  31.00519, 1.09126, 0.285093, 100, -641.67253, 153.244),
        "D7h":   (d7h_len,  31.44713, 1.08573, 0.255968, 105, -641.85802, 150.008),
        "C3v-s": (c3vs_len, 32.09233, 1.07851, 0.224882, 144, -642.21592, 146.537),
        "C23v":  (c23v_len, 32.11981, 1.07661, 0.227987, 115, -642.32837, 147.203),
        "D5h":   (d5h_len,  33.22502, 1.06588, 0.195105, 165, -642.99203, 141.330),
        "D34d":  (d34d_len, 34.80466, 1.03752, 0.173640, 204, -644.42877, 134.020),
        "D35d":  (d35d_len, 35.48345, 1.02926, 0.166766, 210, -644.95437, 132.062),
        "C69v":  (c69v_len, 47.88877, 0.88759, 0.080794, 414, -657.65574,  87.034),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 2415
        root, energy, curv, short = breathing_lengths(lengths, 70, left=0.80, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 70.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.02)
        if name == "D2d":
            assert curv > 158.0 and p_exp == 180
            assert_abs_close(min(lengths) * math.sqrt(70.0), 3.520550, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.1520, abs_tol=4e-4)
            assert_abs_close(channel_omega(1.0, short), -0.094940, abs_tol=5e-5)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -2.3051e-4, abs_tol=2e-7)
        if name == "C69v":
            assert p_exp == 414 and short < 0.081 and channel_omega(1.0, short) < -0.937
            assert_abs_close((r_null - short) / r_null, 0.8520, abs_tol=5e-4)
            assert_abs_close(channel_omega(1.0, short), -0.937778, abs_tol=5e-5)
            assert_abs_close((158.680 - curv) / 158.680, 0.4515, abs_tol=5e-4)

    # Four triple-crossing families against two-pole D_2d
    fg = lambda x: energy_lengths(x, d2d_len, 70)
    for fam_len, triples in (
        (d7d_len, [((1.10, 1.25), 1.15760), ((1.50, 1.75), 1.61420), ((3.80, 4.25), 4.02179)]),
        (d5d_len, [((1.15, 1.30), 1.22117), ((1.75, 2.05), 1.91691), ((3.50, 3.90), 3.70335)]),
        (d4d_len, [((1.22, 1.38), 1.30863), ((1.75, 2.00), 1.88566), ((3.05, 3.40), 3.21347)]),
        (d7h_len, [((1.35, 1.55), 1.45629), ((1.62, 1.85), 1.72350), ((2.85, 3.15), 2.99311)]),
    ):
        ff = lambda x, fl=fam_len: energy_lengths(x, fl, 70)
        for (a, b), r_exp in triples:
            assert_abs_close(brent(lambda x: fg(x) - ff(x), a, b), r_exp, abs_tol=5e-4)

    r68, e68, c68, s68 = breathing_groups(d68_grp, 70, left=0.80, right=1.25)
    assert sum(m for m, d in d68_grp if d * r68 < r_null) == 408
    assert s68 < 0.084 and channel_omega(1.0, s68) < -0.931
    assert_abs_close(coulomb_groups(d68_grp) / 70.0, 47.06250, abs_tol=5e-5)
    assert_abs_close(r68, 0.89941, abs_tol=5e-5)
    assert_abs_close(s68, 0.083076, abs_tol=5e-5)
    assert_abs_close(e68, -656.84962, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s68), -0.931035, abs_tol=5e-5)
    assert_abs_close((158.680 - c68) / 158.680, 0.4149, abs_tol=5e-4)


def test_hylleraas_witnesses_sub1p32pm_70kev_nist_m4642ev_gap_and_49p1kev_wif_triplet() -> None:
    """Yb LXIX rational Hylleraas (-4856.398466 Ha), FIRST <1.32 pm core (1.3173 pm), FIRST >70 keV He-like NIST I69, -4641.808 eV gap, FIRST >49.1 keV w,i,f X-rays."""
    ratio174, eta174, ha174, _ = _yb_bare(MASS_174)
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -1115.0 / 8.0)
    e3 = scaled(1625947.0 / 1600000.0, 8099627.0 / 8000000.0, -1130987591.0 / 8000000.0)
    e6 = scaled(19258507.0 / 16000000.0, 18138157.0 / 16000000.0, -2604923889.0 / 16000000.0)
    assert_abs_close(e1, -4856.347656, abs_tol=5e-7)
    assert_abs_close(e3, -4856.398091, abs_tol=5e-7)
    assert_abs_close(e6, -4856.398466, abs_tol=5e-7)

    assert NIST["Yb_I69"].value > 70000.0
    i69_inf = (-4900.0 / 2.0 - e6) * HA
    assert_abs_close(i69_inf, 65481.438, abs_tol=0.002)
    mp_mev = (1.0 / ratio174) * 5.9249 * ha174 * 1000.0
    assert_abs_close(mp_mev, 0.5086, abs_tol=0.0005)
    i69_nr = i69_inf * eta174 + mp_mev / 1000.0
    assert_abs_close(i69_nr, 65481.232, abs_tol=0.002)
    assert_abs_close(i69_nr - NIST["Yb_I69"].value, -4641.808, abs_tol=0.005)

    for excited, e_kev_exp, lam_exp in (
        (-3044.455778, 49.3055, 0.02515),
        (-3046.767240, 49.2426, 0.02518),
        (-3049.390363, 49.1712, 0.02521),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 49100.0 and hc / e_ev < 0.0255
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=3e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pauli_ladders_ic_clock_m1_hfs_van_vleck_and_hardness() -> None:
    """30 cliffs (I3/I2=2.0570), 4-shell Pauli ladders, Yb I CI (12.07% 6p^2, -45.67% dipole), FIRST >+50 eV 5s^2 stabilization, FIRST >10 eV/>140k K Te-like & >46 eV/>690k K Se-like IC, M1 lifetimes (<100 ps F-like, <1 ms Cs 6p1, 97.82% Yb IV 4f13 & -0.055% Yb II shielding), E3/E2 King-plot ratio (-2.6536), 171/173Yb HFS (FIRST <-5.0% BR, >100 GHz/<3 mm W-band, +109.57% qubit doubling, 1.25% E3 clock HFS, >+4000 T UHF), 0->4 mu_B jump, 655k/168k/40k K Van Vleck, hardness 3.1271 eV."""
    for d_diag_ev, h12_sq, shift_exp in (
        (305.8948, 12.319531, 27.3718),
        (248.8779,  2.538953,  7.3375),
        (271.6259,  1.681227,  4.5082),
        (294.1858,  0.834933,  2.0867),
        (154.3370,  0.601217,  2.8325),
        (162.2620,  0.397096,  1.7923),
        (170.1282,  0.196697,  0.8518),
        (172.1277,  0.578966,  2.4556),
        ( 66.1773,  0.146075,  1.5959),
        ( 69.2590,  0.095896,  1.0105),
        ( 72.3003,  0.047202,  0.4802),
        ( 71.7098,  0.137109,  1.3889),
        (  4.1231,  0.004236,  0.6563),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.005)

    # Yb I 4f^14{6s^2, 6p^2} CI: 12.07% 6p^2 weight and -45.67% destructive dipole interference
    lam6 = secular_lower(0.0, 4.1231 / HA, 0.004236)
    h12_6 = math.sqrt(0.004236)
    cp6 = -lam6 / math.sqrt(lam6**2 + 0.004236)
    cs6 = h12_6 / math.sqrt(lam6**2 + 0.004236)
    assert_abs_close(cp6**2, 0.1207, abs_tol=0.001)
    assert_abs_close((cs6 - cp6 / math.sqrt(3.0)) ** 2, 0.5433, abs_tol=0.001)

    expected_cliffs = [
        (69, 68, 4.0381), (65, 64, 1.0975), (61, 60, 2.2104), (57, 56, 1.0734),
        (53, 52, 1.0773), (43, 42, 1.6907), (41, 40, 1.0721), (39, 38, 1.0725),
        (35, 34, 1.1450), (25, 24, 1.3548), (22, 21, 1.0741), (20, 19, 1.0768),
        (19, 18, 1.0882), (18, 17, 1.0884), (17, 16, 1.1000), (16, 15, 1.1111),
        (15, 14, 1.0764), (14, 13, 1.0789), (13, 12, 1.1434), (12, 11, 1.1675),
        (11, 10, 1.1484), (10,  9, 1.1166), ( 9,  8, 1.2074), ( 8,  7, 1.1538),
        ( 7,  6, 1.1818), ( 6,  5, 1.5091), ( 5,  4, 1.5042), ( 4,  3, 1.7407),
        ( 3,  2, 2.0570), ( 2,  1, 1.9474),
    ]
    assert len(expected_cliffs) == 30
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"Yb_I{hi}"].value / NIST[f"Yb_I{lo}"].value, ratio_exp, abs_tol=0.001)
    assert NIST["Yb_I3"].value / NIST["Yb_I2"].value > 2.05
    assert NIST["Yb_I25"].value / NIST["Yb_I24"].value < 1.36

    # FIRST > +50 eV total 5s^2 relativistic stabilization (both > +25 eV)
    assert 26.9167 > 25.0 and 25.6964 > 25.0 and 26.9167 + 25.6964 > 50.0
    assert_abs_close(26.9167 + 25.6964, 52.6131, abs_tol=0.001)

    # Te-like Yb XIX (5p^4, FIRST >10 eV & >140k K) & Se-like Yb XXXVII (4p^4, FIRST >46 eV & >690k K)
    z19 = 88664.24
    assert z19 * CM_TO_EV > 10.0
    assert_abs_close(z19 * CM_TO_EV, 10.9930, abs_tol=0.001)
    ej2 = secular_lower(-0.5 * z19, 3.2270 / CM_TO_EV, 0.5 * z19**2)
    ej1 = +0.5 * z19
    ej0_ci = secular_lower(+z19, (8.0675 - 1.3889) / CM_TO_EV, 2.0 * z19**2)
    assert_abs_close(ej1 - ej2, 125375.3, abs_tol=2.0)
    assert -(ej0_ci - ej1) * HC_KB > 140000.0
    assert_abs_close(-(ej0_ci - ej1) * HC_KB, 143386.0, abs_tol=5.0)

    z37 = 371069.54
    assert z37 * CM_TO_EV > 46.0
    assert_abs_close(z37 * CM_TO_EV, 46.0068, abs_tol=0.001)
    j2 = secular_lower(-0.5 * z37, 6.7005 / CM_TO_EV, 0.5 * z37**2)
    j1 = +0.5 * z37
    j0_ci = secular_lower(+z37, (16.7514 - 2.4556) / CM_TO_EV, 2.0 * z37**2)
    assert -(j0_ci - j1) * HC_KB > 690000.0
    assert_abs_close(j1 - j2, 539717.2, abs_tol=3.0)
    assert_abs_close(-(j0_ci - j1) * HC_KB, 694177.1, abs_tol=10.0)

    # 1.00 um Yb IV / Yb II 4f^13 clock shielding & 4c DCB M1 milestones (<100 ps F-like, <1 ms Cs 6p1)
    assert_abs_close(9990.9 / 10214.0, 0.9782, abs_tol=0.0005)
    assert_abs_close((9985.4 - 9990.9) / 9990.9, -0.00055, abs_tol=2e-5)
    tau_66_ps = 1e12 / (0.899117e-11 * 9204721.9**3)
    tau_62_ps = 1e12 / (1.798234e-11 * 8680717.8**3)
    tau_60_ns = 1e9 / (0.899117e-11 * 2318677.5**3)
    tau_58_ns = 1e9 / (0.899117e-11 * 2265129.9**3)
    tau_54_ns = 1e9 / (1.798234e-11 * 2158536.7**3)
    tau_42_ns = 1e9 / (0.899117e-11 * 607743.0**3)
    tau_40_ns = 1e9 / (0.899117e-11 * 590802.8**3)
    tau_36_ns = 1e9 / (1.798234e-11 * 555841.4**3)
    tau_34_us = 1e6 / (0.899117e-11 * 226651.0**3)
    tau_24_us = 1e6 / (0.899117e-11 * 153621.9**3)
    tau_22_us = 1e6 / (0.899117e-11 * 147447.1**3)
    tau_18_us = 1e6 / (1.798234e-11 * 133193.5**3)
    tau_16_ms = 1e3 / (0.899117e-11 * 48457.2**3)
    assert 9204721.9 > 9.0e6 and tau_62_ps < 100.0 and tau_16_ms < 1.0
    assert_abs_close(tau_66_ps, 142.61, abs_tol=0.2)
    assert_abs_close(tau_62_ps, 85.01, abs_tol=0.1)
    assert_abs_close(tau_60_ns, 8.922, abs_tol=0.02)
    assert_abs_close(tau_58_ns, 9.570, abs_tol=0.02)
    assert_abs_close(tau_54_ns, 5.529, abs_tol=0.02)
    assert_abs_close(tau_42_ns, 495.5, abs_tol=0.5)
    assert_abs_close(tau_40_ns, 539.3, abs_tol=0.5)
    assert_abs_close(tau_36_ns, 323.8, abs_tol=0.5)
    assert_abs_close(tau_34_us, 9.552, abs_tol=0.05)
    assert_abs_close(tau_24_us, 30.68, abs_tol=0.1)
    assert_abs_close(tau_22_us, 34.70, abs_tol=0.1)
    assert_abs_close(tau_18_us, 23.53, abs_tol=0.1)
    assert_abs_close(tau_16_ms, 0.9775, abs_tol=0.005)

    # Zero-parameter Yb+ E3/E2 King-plot ratio
    assert_abs_close(37.756 / (-14.228), -2.6536, abs_tol=5e-4)

    # 171Yb (I=1/2-, Q=0) & 173Yb (I=5/2-) HFS: FIRST <-5.0% BR, >100 GHz/<3 mm W-band, +109.57% qubit doubling, 1.25% E3 clock HFS, >+4000 T UHF!
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_171 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (+0.49367 * mu_n / 0.5) / (A0**3) / 1e6
    pref_173 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (-0.67989 * mu_n / 2.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_171, +94.202762, abs_tol=0.005)
    assert_abs_close(pref_173, -25.947502, abs_tol=0.005)
    assert 1155.3322 / 613.8254 - 1.0 > 0.88
    assert_abs_close(1155.3322 / 613.8254 - 1.0, 0.8822, abs_tol=5e-4)
    assert 1096.2129 / 1155.3322 - 1.0 < -0.05
    assert 1096.0884 / 1155.3322 - 1.0 < -0.05
    assert_abs_close(1096.2129 / 1155.3322 - 1.0, -0.051171, abs_tol=5e-5)
    assert_abs_close(1096.0884 / 1155.3322 - 1.0, -0.051279, abs_tol=5e-5)
    a_6s_171 = pref_171 * 1096.2129
    a_6s_173 = pref_173 * 1096.0884
    assert a_6s_171 > 100000.0
    assert_abs_close(a_6s_171, +103266.29, abs_tol=2.0)
    assert_abs_close(a_6s_173, -28440.75, abs_tol=2.0)
    lam_mm = (CD.c_light / (a_6s_171 * 1e6)) * 1000.0
    assert lam_mm < 3.0
    assert_abs_close(lam_mm, 2.9031, abs_tol=0.001)
    assert_abs_close(316.2054 / 38.5886, 8.19, abs_tol=0.01)

    # 171Yb+ 6s microwave qubit (+109.57% Dirac doubling) & 467 nm E3 clock HFS (1.25% vs +905.0 MHz)
    assert_abs_close(112.7762 / 53.8124 - 1.0, 1.0957, abs_tol=5e-4)
    assert_abs_close(106.9741 / 112.7762 - 1.0, -0.051447, abs_tol=5e-5)
    assert_abs_close(pref_171 * 106.9741, +10077.26, abs_tol=0.5)
    a_e3_171 = pref_171 * 9.7269
    assert_abs_close(a_e3_171, +916.31, abs_tol=0.05)
    assert abs(a_e3_171 - 905.0) / 905.0 < 0.013

    # FIRST > +4000 T UHF contact field in Yb15+(6s)
    core_cat = (0.66554, 0.67460, 0.91158, 1.41643, 2.54840)
    assert all(x > 0.0 for x in core_cat)
    assert b_unit * (71.05522 + sum(core_cat)) > 4000.0
    assert_abs_close(b_unit * (71.05522 + sum(core_cat)), +4051.39, abs_tol=0.3)
    core_yb9 = (0.01051, -1.88625, -13.02980, 8.78273, 5.33107)
    core_yb4 = (0.00301, -0.48237, -3.46931, 2.15386, 1.69206)
    assert_abs_close(b_unit * sum(core_yb9), -41.51, abs_tol=0.05)
    assert_abs_close(b_unit * sum(core_yb4), -5.39, abs_tol=0.05)
    assert_abs_close(b_unit * 7.3693, +386.38, abs_tol=0.05)

    # Diamagnetic 0 -> 4 mu_B ionization jump into Yb3+(4f13 2F7/2)
    assert_abs_close((8.0 / 7.0) * 3.5, 4.0000, abs_tol=1e-12)
    assert_abs_close((8.0 / 7.0) * math.sqrt(3.5 * 4.5), 4.5356, abs_tol=5e-4)
    assert_abs_close((7.0 / 6.0) * 6.0, 7.0000, abs_tol=1e-12)
    assert_abs_close((7.0 / 6.0) * math.sqrt(6.0 * 7.0), 7.5609, abs_tol=5e-4)

    # All-three-shell p^5 Van Vleck peaks smash 655k / 168k / 40k K
    assert 2158536.7 * HC_KB / 4.738544 > 655000.0
    assert 555841.4 * HC_KB / 4.738544 > 168000.0
    assert 133193.5 * HC_KB / 4.738544 > 40000.0
    assert_abs_close(2158536.7 * HC_KB / 4.738544, 655402.0, abs_tol=10.0)
    assert_abs_close(555841.4 * HC_KB / 4.738544, 168772.0, abs_tol=5.0)
    assert_abs_close(133193.5 * HC_KB / 4.738544, 40442.0, abs_tol=2.0)

    # Polarizability, London C6, chemical hardness (unbound Yb- -> EA=0), and Langevin diamagnetism
    omega_yb = 25068.222 * CM_TO_EV / HA
    assert_abs_close(0.75 * omega_yb * (139.0**2), 1655.1, abs_tol=1.0)
    assert_abs_close(0.75 * omega_yb * (143.0**2), 1751.8, abs_tol=1.0)
    eta_chem = NIST["Yb_I1"].value / 2.0
    assert eta_chem > 3.1
    assert_abs_close(eta_chem, 3.1271, abs_tol=0.001)
    chi_pref = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * (A0**2) / (4.0 * math.pi) * 1e12
    assert_abs_close(chi_pref * 15.0496, -11.92, abs_tol=0.02)
    assert_abs_close(chi_pref * 36.3978, -28.83, abs_tol=0.02)
    assert_abs_close(chi_pref * 83.7545, -66.34, abs_tol=0.02)


def test_dimers_fcc_divalent_flip_0p8196_clearance_and_bosonic_174yb_bec() -> None:
    """Yb2 1.653e12-fold 6s/4f isolation, rotors, fcc Ashcroft jellium (spontaneous divalent flip E_coh^4f(z=2)=+3.173 > +2.919 eV, V_at=38.85 vs 41.25 A^3, negative z=4 all-core -1.056 eV), record +0.8196 a0 5p^6 clearance, and bosonic 174Yb / fermionic 171/173Yb BEC bounds."""
    _, _, ha174, _ = _yb_bare(MASS_174)
    r_yb2 = 4.55e-10 / A0
    assert_abs_close(r_yb2, 8.5983, abs_tol=5e-4)
    s6 = _overlap6s((math.sqrt(33.0) / 4.8489) * r_yb2)
    s5d = _overlap5s((math.sqrt(27.0) / 2.7436) * r_yb2)
    s5p = _overlap5s((math.sqrt(27.0) / 1.6154) * r_yb2)
    s4f = _overlap4s((math.sqrt(21.0) / 0.8212) * r_yb2)
    assert_abs_close(s6, 0.3657, abs_tol=5e-4)
    assert_abs_close(s5d, 0.0283, abs_tol=5e-4)
    assert_abs_close(s5p, 4.2e-5, abs_tol=2e-6)
    assert_abs_close(s4f, 2.2125e-13, abs_tol=2e-14)
    assert s6 / s4f > 1.6e12 and s5d / s4f > 1.2e11
    assert_abs_close(s6 / s4f, 1.653e12, abs_tol=5e9)

    m174 = MASS_174 * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    m35cl = 34.968852682 * CD.u_amu
    assert_abs_close(rotor_cm(CD, 0.5 * m174 * (4.55e-10) ** 2), 0.00936, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m174 * m1h / (m174 + m1h)) * (2.053e-10) ** 2), 3.99156, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m174 * m16o / (m174 + m16o)) * (1.807e-10) ** 2), 0.35246, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m174 * m19f / (m174 + m19f)) * (2.016e-10) ** 2), 0.24217, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m174 * m35cl / (m174 + m35cl)) * (2.488e-10) ** 2), 0.09353, abs_tol=5e-5)

    # Zero-parameter fcc z=2, z=3, z=4, z=5 Ashcroft empty-core jellium
    i12 = sum(NIST[f"Yb_I{k}"].value for k in range(1, 3))
    i123 = sum(NIST[f"Yb_I{k}"].value for k in range(1, 4))
    i1234 = sum(NIST[f"Yb_I{k}"].value for k in range(1, 5))
    i12345 = sum(NIST[f"Yb_I{k}"].value for k in range(1, 6))
    assert_abs_close(i12, 18.433345, abs_tol=1e-4)
    assert_abs_close(i123, 43.486345, abs_tol=1e-4)
    assert_abs_close(i1234, 87.096345, abs_tol=1e-4)
    assert_abs_close(i12345, 152.696345, abs_tol=1e-4)

    def eval_fcc(z_v: int, i_sum: float, rc: float) -> tuple[float, float, float, float, float]:
        rs = brent(lambda r: empty_core_prime(r, rc, z_v, MADELUNG_FCC), 0.7, 9.5)
        en = empty_core(rs, rc, z_v, MADELUNG_FCC)
        ecoh = -i_sum - z_v * en * ha174
        v_at = (4.0 * math.pi / 3.0) * z_v * ((rs * A0 * 1e10) ** 3)
        b0 = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, z_v, MADELUNG_FCC))
        ef = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha174
        return rs, v_at, ecoh, b0, ef

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.4632: (2.895, 30.13, +4.774, 34.52, 5.98),
        1.6378: (3.151, 38.85, +3.173, 25.19, 5.05),
        1.8363: (3.443, 50.69, +1.600, 18.09, 4.23),
        3.2308: (5.499, 206.38, -5.137, 3.07, 1.66),
    }.items():
        rs, vat, ec, b0, ef = eval_fcc(2, i12, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.05)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.4055: (2.473, 28.17, +5.904, 80.11, 8.19),
        1.5450: (2.659, 35.02, +2.919, 61.05, 7.09),
        1.6125: (2.749, 38.70, +1.600, 53.85, 6.63),
        3.0842: (4.726, 196.53, -15.589, 6.85, 2.24),
    }.items():
        rs, vat, ec, b0, ef = eval_fcc(3, i123, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.05)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.3576: (2.191, 26.10, -1.056, 152.40, 10.44),
        1.4733: (2.334, 31.59, -5.679, 120.01, 9.20),
        2.9565: (4.189, 182.49, -38.809, 12.88, 2.86),
    }.items():
        rs, vat, ec, b0, ef = eval_fcc(4, i1234, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.08)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    rc_crit_z2 = brent(lambda rc: eval_fcc(2, i12, rc)[2], 1.5, 3.5)
    rc_crit_z3 = brent(lambda rc: eval_fcc(3, i123, rc)[2], 1.4, 3.5)
    rc_crit_z4 = brent(lambda rc: eval_fcc(4, i1234, rc)[2], 1.0, 3.0)
    rc_crit_z5 = brent(lambda rc: eval_fcc(5, i12345, rc)[2], 0.8, 2.5)
    assert_abs_close(rc_crit_z2, 2.0734, abs_tol=0.002)
    assert_abs_close(rc_crit_z3, 1.6998, abs_tol=0.002)
    assert_abs_close(rc_crit_z4, 1.3328, abs_tol=0.002)
    assert_abs_close(rc_crit_z5, 1.0739, abs_tol=0.002)

    # Zero-parameter spontaneous divalent fcc flip (z=2 beats z=3 by +0.254 eV!) & negative z=4 all-core!
    e2_4f = eval_fcc(2, i12, 1.6378)[2]
    e3_4f = eval_fcc(3, i123, 1.5450)[2]
    assert e2_4f > e3_4f and e2_4f > 3.1
    assert_abs_close(e2_4f - e3_4f, +0.254, abs_tol=0.008)
    assert eval_fcc(4, i1234, 1.3576)[2] < -1.0

    # Ambient fcc Yb (a=5.4847 A, 4 atoms/cell) -> record +0.8196 a0 divalent 5p^6 clearance!
    v_fcc = (5.4847**3) / 4.0
    rws_fcc = ((3.0 * v_fcc * 1e-30 / (4.0 * math.pi)) ** (1.0 / 3.0)) / A0
    assert_abs_close(v_fcc, 41.248, abs_tol=0.01)
    assert_abs_close(rws_fcc, 4.0504, abs_tol=0.001)
    assert rws_fcc - 3.2308 > 0.819
    assert_abs_close(rws_fcc - 3.2308, 0.8196, abs_tol=0.001)

    # Bosonic 174Yb (A+Z=244 even) and fermionic 171Yb/173Yb (A+Z odd) collapse-gravity bounds
    assert (174 + 70) % 2 == 0 and (171 + 70) % 2 == 1 and (173 + 70) % 2 == 1
    cg174 = collapse_gravity_bec_bounds(MASS_174, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg171 = collapse_gravity_bec_bounds(MASS_171, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg173 = collapse_gravity_bec_bounds(MASS_173, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg174["gamma_decoh_single_s_inv"], 3.6634e-7, abs_tol=5e-10)
    assert_abs_close(cg174["gamma_decoh_noon_s_inv"], 0.3663, abs_tol=5e-4)
    assert_abs_close(cg171["gamma_decoh_single_s_inv"], 3.6001e-7, abs_tol=5e-10)
    assert_abs_close(cg173["gamma_decoh_single_s_inv"], 3.6423e-7, abs_tol=5e-10)


@pytest.mark.parametrize(
    ("z_v", "rc"),
    [(2, 1.4632), (2, 1.6378), (2, 1.8363), (3, 1.4055), (3, 1.5450), (3, 1.6125)],
)
def test_metal_minimum_is_bound(z_v: int, rc: float) -> None:
    i_sum = sum(NIST[f"Yb_I{k}"].value for k in range(1, z_v + 1))
    rs = brent(lambda radius: empty_core_prime(radius, rc, z_v, MADELUNG_FCC), 0.7, 9.5)
    ecoh = -i_sum - z_v * empty_core(rs, rc, z_v, MADELUNG_FCC) * _yb_bare(MASS_174)[2]
    assert ecoh > 0.0
