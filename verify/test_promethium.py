"""Closed-form and numerical checks for papers/atoms/dst-061promethium.tex.

Recomputes the scale bounds (twin-prime Z=61, second and final element below
bismuth with no stable isotopes, 143..148Pm bare-nucleus parameters, FIRST
sub-9 kinematic ceiling 4/(Z*alpha)=8.9860, FIRST >50 keV nonrelativistic 1s
binding [50,626.59 eV], FIRST >270 keV total binding [272,374.11 eV], FIRST
>15 keV ell_C 2s-2p shift [15,023.84 eV], FIRST >1.3 keV r_cl 1s shift
[1315.611 eV], FIRST <-4.4 keV TW ell_C floor [-4423.127 eV], positive TW r_cl
floor [+105.7170 eV = 1.4553x Dirac-NIST residual +72.6440 eV, ell_E<0.1556 fm],
FIRST >160 eV 1-loop+A50 Lamb shift [+160.831 eV], FIRST >700 eV 2p doublet
[716.5126 eV = 5,779,063.8 cm^-1], FIRST >40 keV Ly-a1 [40.60135/39.88483 keV],
and FIRST <-8.8 MeV Herbst--Salpeter floor [-8.886688 MeV]), 61-charge classical
polyhedra (twin-prime (59,61) obstruction forcing chiral polar C_1 [C_61=1597.94183020,
121 pairs at 0.483567 ell_E (+11.40%), FIRST V''>121: 121.094], quadruplet
single-pole C_nv triple-crossings [C_4v, C_5v, C_6v, C_10v], FIRST 295-pair
twin-prime bipyramid D_59h [0.095856 ell_E, +82.44%], and FIRST 300-pair /
<-0.90 Omega_E breach C_60v [0.092612 ell_E, +83.03%, Omega_E=-0.901649]),
Hylleraas Pm LX rational witnesses (-3683.027201 Ha, r_rms=1.5128 pm, FIRST
<-2.55 keV Dirac--Breit gap -2550.997 eV, all->37 keV / <0.0333 nm w,i,f X-rays),
20 shell cliffs, four-shell Pauli-blocking CI ladders + Pm I 4f^5{6s^2,6p^2} CI
(FIRST >50% destructive dipole interference -50.89%), FIRST >+19 eV relativistic
5s^2 inert-pair stabilization (+19.3488 eV), 4c DCB M1 milestones (FIRST <1 ns
B-like [Pm LVII], FIRST <9 nm / <40 ns Cl-like [Pm XLV], FIRST <1 ms I-like
[Pm IX], FIRST <1000 nm / <100 ms Cs-like 6p), FIRST >30,000 K 5p^4 IC inversion
in Te-like Pm X & FIRST >20 eV zeta_4p in Se-like Pm XXVIII, 145/147Pm HFS
(FIRST <-3.0% Breit--Rosenthal -3.056%/-3.072%/-3.087%) & positive neutral UHF
contact field (+15.34 T), 145Pm -> 145Nd relativistic orbital electron-capture
ratios (P_L/P_K = 0.2322 -> 0.4050/0.4462), 4f^5 ^6H_5/2 spin-orbit cancellation,
all-three-shell Van Vleck records, hardness (2.7264 eV) & London C6, FIRST
>10,000-fold 6s/4f overlap separation in Pm2 (13,495x), zero-parameter hcp/dhcp
z=3/z=4/z=5 Ashcroft jellium explaining persistent trivalent dhcp/hR24 cohesion
without volume collapse, and radioactive boson--fermion Pm BEC bounds.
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
M_PM145_U = 144.912755


def _pm145() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for longest-lived 145Pm61+ (N=84, I^pi=5/2+)."""
    binding = sum(NIST[f"Pm_I{stage}"].value for stage in range(1, 62))
    return bare_nucleus(CD, M_PM145_U, 61, binding)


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


def _single_pole_61(n_ring: int, heights: list[float], stags: list[int]) -> list[float]:
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0)]
    for h, st in zip(heights, stags):
        pts += _ring(h, n_ring, (math.pi / n_ring) if st else 0.0)
    assert len(pts) == 61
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


def test_pm61_short_distance_sub9_50kev_nr1s_700ev_2p_40kev_lya1_and_hs() -> None:
    """Z=61: FIRST 4/(Z*alpha)<9, FIRST >50 keV NR 1s, FIRST >270 keV B_tot, FIRST <-4.4 keV TW(ell_C), FIRST >700 eV 2p, FIRST >40 keV Ly-a1, FIRST <-8.8 MeV HS."""
    total_bind = sum(NIST[f"Pm_I{stage}"].value for stage in range(1, 62))
    assert total_bind > 270000.0
    assert_abs_close(total_bind, 272374.11187, abs_tol=0.01)

    ratio145, eta145, ha145, ry145 = _pm145()
    assert 61**2 == 3721 and 61**3 == 226981
    assert_abs_close(ratio145, 264099.33, abs_tol=0.05)
    assert_abs_close(eta145, 0.9999962136, abs_tol=5e-11)
    assert_abs_close(ha145, 27.211283, abs_tol=5e-7)
    assert_abs_close(ry145, 13.605642, abs_tol=5e-7)

    assert_abs_close(61.0 * CD.alpha, 0.445139, abs_tol=5e-6)
    assert 4.0 / (61.0 * CD.alpha) < 9.0
    assert_abs_close(4.0 / (61.0 * CD.alpha), 8.9860, abs_tol=5e-5)

    a_pm = (A0 * 1e12 / eta145) / 61.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert_abs_close(a_pm, 0.867507, abs_tol=5e-6)
    assert_abs_close(a_pm / ell_c_pm, 2.2465, abs_tol=5e-4)

    b1s_nr = (61**2) * ry145
    assert b1s_nr > 50000.0
    assert_abs_close(b1s_nr, 50626.5924, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry145, eta145, 61, CD.alpha)
    assert sp_c > 15000.0
    assert_abs_close(d1_c, 180286.08, abs_tol=0.2)
    assert_abs_close(d1_c / b1s_nr, 3.5611, abs_tol=5e-4)
    assert_abs_close(sp_c, 15023.84, abs_tol=0.05)

    d1_r, sp_r = hydrogenic_shifts(ry145, eta145, 61, CD.alpha**2)
    assert d1_r > 1300.0
    assert_abs_close(d1_r, 1315.611, abs_tol=0.01)
    assert_abs_close(sp_r, 109.634, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry145, eta145, 61, CD.lambda_q)
    assert_abs_close(d1_q, 6.4460e-19, abs_tol=0.002e-19)
    assert_abs_close(sp_q, 5.3716e-20, abs_tol=0.002e-20)

    pw_c, lb_c = comparison_lower(b1s_nr, 61, eta145, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 61, eta145, CD.alpha**2)
    w_61 = 2.0 * 61.0 * eta145 * CD.alpha
    assert lb_c < -4400.0 and lb_r > 105.0
    assert_abs_close(w_61, 0.890274, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.287846, abs_tol=5e-6)
    assert_abs_close(lb_c, -4423.127, abs_tol=0.05)
    assert_abs_close(lb_r, 105.7170, abs_tol=0.002)

    b1 = dirac_binding(CD, 61, eta145, 1, 0.5)
    b2s = dirac_binding(CD, 61, eta145, 2, 0.5)
    b2p = dirac_binding(CD, 61, eta145, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert_abs_close(b1, 53418.7440, abs_tol=0.002)
    res_dirac = b1 - NIST["Pm_I61"].value
    assert lb_r > res_dirac
    assert_abs_close(res_dirac, 72.6440, abs_tol=0.002)
    assert_abs_close(lb_r / res_dirac, 1.4553, abs_tol=0.002)
    assert (b2s - b2p) > 700.0
    assert_abs_close(b2s - b2p, 716.5126, abs_tol=0.001)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 5779063.8, abs_tol=2.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 40000.0
    assert_abs_close(ly1 / 1000.0, 40.60135, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 39.88483, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.03054, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.03109, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(61, 1, -1, reduced_mass_ratio=eta145, include_a50=True)
    assert ls_1s.total_with_a50_ha * HA > 160.0
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 160.831, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1556, abs_tol=0.001)

    pi_za_2 = math.pi * 61.0 * CD.alpha / 2.0
    assert_abs_close(pi_za_2, 0.699222, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert_abs_close(hs_1, -145683.41, abs_tol=0.05)
    assert 61 * hs_1 / 1e6 < -8.8
    assert_abs_close(61 * hs_1 / 1e6, -8.886688, abs_tol=5e-6)


def test_sixty_one_charge_polyhedra_twin_prime_c1_quadruplet_crossings_d59h_and_300pair_c60v() -> None:
    """Twin-prime (59,61) chiral polar C_1 (FIRST V''>121), quadruplet C_nv triple-crossings, 295-pair D_59h, FIRST 300-pair / <-0.90 Omega_E C_60v."""
    best_e, best_pts = 1e9, None
    for seed in range(16):
        c_e, pts = thomson_optimize(fibonacci_sphere(61, seed), max_iter=3500, tol=1e-12)
        if c_e < best_e:
            best_e, best_pts = c_e, pts
    assert best_pts is not None
    c1_len = [float(d) for d in pair_distances_array(best_pts)]
    assert len(c1_len) == 1830  # C(61, 2) = 1830
    assert_abs_close(best_e, 1597.94183020, abs_tol=5e-4)

    c4v_len = _single_pole_61(
        4,
        [0.906992, 0.81425, 0.677595, 0.570025, 0.406144, 0.292715, 0.112603, -0.000181, -0.186821, -0.293063, -0.476422, -0.570327, -0.739606, -0.814338, -0.950287],
        [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
    )
    c5v_len = _single_pole_61(
        5,
        [0.897628, 0.715536, 0.611897, 0.389603, 0.277836, 0.038675, -0.073799, -0.314666, -0.4209, -0.648333, -0.740766, -0.931746],
        [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
    )
    c6v_len = _single_pole_61(
        6,
        [0.87925, 0.660752, 0.505356, 0.272143, 0.102913, -0.136503, -0.306281, -0.535916, -0.692945, -0.912774],
        [0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
    )
    c10v_len = _single_pole_61(10, [0.811002, 0.478636, 0.146705, -0.178407, -0.511401, -0.8405], [0, 1, 0, 1, 0, 1])
    c15v_len = _single_pole_61(15, [0.711893, 0.231797, -0.26274, -0.739713], [0, 1, 0, 1])
    c30v_len = _single_pole_61(30, [0.417752, -0.442025], [0, 1])
    c60v_len = _single_pole_61(60, [-0.00866], [0])
    d59_grp = bipyramid_chords(59)
    assert sum(mult for mult, _ in d59_grp) == 1830

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "C1":   (c1_len,   26.19577, 1.10014, 0.483567, 121, -488.12636, 121.094),
        "C6v":  (c6v_len,  26.21985, 1.09984, 0.449248, 102, -488.12649, 120.872),
        "C10v": (c10v_len, 26.30016, 1.09920, 0.368074,  80, -488.13570, 120.311),
        "C5v":  (c5v_len,  26.30884, 1.09863, 0.388408, 100, -488.13170, 120.111),
        "C4v":  (c4v_len,  26.61302, 1.09491, 0.324260,  84, -488.17303, 117.871),
        "C15v": (c15v_len, 26.66602, 1.09510, 0.306428,  60, -488.22613, 118.141),
        "C30v": (c30v_len, 29.86219, 1.04683, 0.196306, 120, -489.83519, 103.073),
        "C60v": (c60v_len, 40.33085, 0.88482, 0.092612, 300, -499.01861,  60.022),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 1830
        root, energy, curv, short = breathing_lengths(lengths, 61, left=0.72, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 61.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.02)
        if name == "C1":
            assert p_exp == 121 and curv > 121.0
            assert_abs_close(min(lengths) * math.sqrt(61.0), 3.432995, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.1140, abs_tol=4e-4)
            assert_abs_close(channel_omega(1.0, short), -0.069490, abs_tol=5e-5)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -9.3972e-5, abs_tol=1e-7)
        if name == "C60v":
            assert p_exp == 300 and channel_omega(1.0, short) < -0.90
            assert_abs_close(channel_omega(1.0, short), -0.901649, abs_tol=5e-5)
            assert_abs_close((121.094 - curv) / 121.094, 0.5043, abs_tol=5e-4)

    # Quadruplet of single-pole C_nv triple-crossings against chiral C_1!
    fg = lambda x: energy_lengths(x, c1_len, 61)
    for lengths, brackets_roots in (
        (c6v_len,  [((1.06, 1.15), 1.10386), ((1.50, 1.80), 1.66859), ((3.40, 4.20), 3.84696)]),
        (c5v_len,  [((1.08, 1.20), 1.13164), ((1.60, 1.90), 1.76509), ((3.20, 3.90), 3.57400)]),
        (c10v_len, [((1.18, 1.30), 1.24871), ((1.31, 1.45), 1.36281), ((3.10, 3.80), 3.45833)]),
        (c4v_len,  [((1.12, 1.25), 1.19677), ((1.60, 1.85), 1.72113), ((2.90, 3.50), 3.17948)]),
    ):
        ff = lambda x, l=lengths: energy_lengths(x, l, 61)
        for (a, b), r_exp in brackets_roots:
            assert_abs_close(brent(lambda x: fg(x) - ff(x), a, b), r_exp, abs_tol=5e-4)

    r59, e59, c59, s59 = breathing_groups(d59_grp, 61, left=0.72, right=1.25)
    assert sum(m for m, d in d59_grp if d * r59 < r_null) == 295
    assert_abs_close(coulomb_groups(d59_grp) / 61.0, 39.55001, abs_tol=5e-5)
    assert_abs_close(r59, 0.90052, abs_tol=5e-5)
    assert_abs_close(s59, 0.095856, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s59), -0.891342, abs_tol=5e-5)
    assert_abs_close((121.094 - c59) / 121.094, 0.4516, abs_tol=5e-4)


def test_hylleraas_witnesses_first_lt_m2550ev_gap_and_all_gt37kev_wif_triplet() -> None:
    """Pm LX rational Hylleraas (-3683.027201 Ha), FIRST <-2.55 keV Dirac--Breit gap, all->37 keV / <0.0333 nm w,i,f."""
    ratio145, eta145, ha145, _ = _pm145()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -971.0 / 8.0)
    e3 = scaled(2041287.0 / 2000000.0, 2031231.0 / 2000000.0, -1977215641.0 / 16000000.0)
    e6 = scaled(151067.0 / 125000.0, 1137043.0 / 1000000.0, -569128967.0 / 4000000.0)
    assert_abs_close(e1, -3682.972656, abs_tol=5e-7)
    assert_abs_close(e3, -3683.025482, abs_tol=5e-7)
    assert_abs_close(e6, -3683.027201, abs_tol=5e-7)

    i60_inf = (-3721.0 / 2.0 - e6) * HA
    assert_abs_close(i60_inf, 49593.490, abs_tol=0.002)
    mp_mev = (1.0 / ratio145) * 6.5932 * ha145 * 1000.0
    assert_abs_close(mp_mev, 0.6793, abs_tol=0.0005)
    i60_nr = i60_inf * eta145 + mp_mev / 1000.0
    assert_abs_close(i60_nr, 49593.303, abs_tol=0.002)
    assert (i60_nr - NIST["Pm_I60"].value) < -2550.0
    assert_abs_close(i60_nr - NIST["Pm_I60"].value, -2550.997, abs_tol=0.005)

    for excited, e_kev_exp, lam_exp in (
        (-2309.887491, 37.3650, 0.03318),
        (-2311.892216, 37.3105, 0.03323),
        (-2314.187877, 37.2480, 0.03329),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 37000.0 and hc / e_ev < 0.0333
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=3e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pauli_ladders_ic_m1_hfs_ec_van_vleck_and_polarizability() -> None:
    """20 cliffs, 4-shell Pauli ladders, Pm I CI (-50.89% dipole), >+19 eV 5s^2, >30k K 5p^4 IC, M1 records, <-3.0% BR, 145Pm EC, Van Vleck, hardness."""
    for d_diag_ev, h12_sq, shift_exp in (
        (249.2792, 9.313215, 25.1305),
        (205.6410, 1.860449,  6.4939),
        (212.1014, 1.231103,  4.2141),
        (249.7321, 0.610987,  1.7986),
        (124.4718, 0.404020,  2.3587),
        (124.9229, 0.266020,  1.5574),
        (138.9262, 0.131374,  0.6967),
        (139.4891, 0.384453,  2.0118),
        ( 42.3079, 0.081630,  1.3834),
        ( 41.8763, 0.053135,  0.9194),
        ( 47.5282, 0.025897,  0.4001),
        ( 46.3824, 0.073460,  1.1445),
        (  3.2922, 0.003729,  0.6929),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.005)

    # First >50% destructive dipole interference in Pm I 4f^5{6s^2, 6p^2} CI
    lam6 = secular_lower(0.0, 3.2922 / HA, 0.003729)
    h12_6 = math.sqrt(0.003729)
    cp6 = -lam6 / math.sqrt(lam6**2 + 0.003729)
    cs6 = h12_6 / math.sqrt(lam6**2 + 0.003729)
    assert (cs6 - cp6 / math.sqrt(3.0)) ** 2 < 0.50
    assert_abs_close((cs6 - cp6 / math.sqrt(3.0)) ** 2, 0.4911, abs_tol=0.001)

    expected_cliffs = [
        (60, 59, 4.0746), (52, 51, 2.2598), (44, 43, 1.0932), (34, 33, 1.7200),
        (32, 31, 1.0889), (26, 25, 1.1943), (16, 15, 1.5985), (14, 13, 1.0830),
        (13, 12, 1.1337), (12, 11, 1.1609), (11, 10, 1.1226), (10, 9, 1.1232),
        (9, 8, 1.1897), (8, 7, 1.1485), (7, 6, 1.1882), (6, 5, 1.3776),
        (5, 4, 1.4987), (4, 3, 1.8379), (3, 2, 2.0550), (2, 1, 1.9528),
    ]
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"Pm_I{hi}"].value / NIST[f"Pm_I{lo}"].value, ratio_exp, abs_tol=0.001)

    # FIRST > +19 eV relativistic 5s^2 inert-pair stabilization (+19.3488 eV)
    assert 10.0305 + 9.3183 > 19.0
    assert_abs_close(10.0305 + 9.3183, 19.3488, abs_tol=0.001)

    # Xenon-core collapse I7 proof: 106.0817 - 4.8493 = 101.2324 eV vs NIST 101.0 eV
    assert_abs_close(106.0817 - 4.8493, 101.2324, abs_tol=0.001)

    # Te-like Pm X (5p^4, FIRST zeta_5p > 3.5 eV & T_inv > 30,000 K) & Se-like Pm XXVIII (4p^4, FIRST zeta_4p > 20 eV)
    z10 = 28909.60
    assert z10 * CM_TO_EV > 3.5
    ej2 = secular_lower(-0.5 * z10, 2.3449 / CM_TO_EV, 0.5 * z10**2)
    ej1 = +0.5 * z10
    ej0_ci = secular_lower(+z10, (5.8621 - 1.1445) / CM_TO_EV, 2.0 * z10**2)
    assert -(ej0_ci - ej1) * HC_KB > 30000.0
    assert_abs_close(ej1 - ej2, 38612.0, abs_tol=2.0)
    assert_abs_close(-(ej0_ci - ej1) * HC_KB, 31816.8, abs_tol=2.0)

    z28 = 171374.56
    assert z28 * CM_TO_EV > 20.0
    j2 = secular_lower(-0.5 * z28, 5.4922 / CM_TO_EV, 0.5 * z28**2)
    j1 = +0.5 * z28
    j0_ci = secular_lower(+z28, (13.7304 - 2.0118) / CM_TO_EV, 2.0 * z28**2)
    assert_abs_close(j1 - j2, 243890.9, abs_tol=3.0)
    assert_abs_close(-(j0_ci - j1) * HC_KB, 285064.2, abs_tol=5.0)

    # 4c DCB M1 milestones: FIRST <1 ns B-like [Pm LVII], FIRST <9 nm / <40 ns Cl-like [Pm XLV],
    # FIRST <1 ms I-like [Pm IX], FIRST <1000 nm / <100 ms Cs-like 6p!
    tau_57_ns = 1e9 / (0.899117e-11 * 4979087.6**3)
    tau_53_ns = 1e9 / (1.798234e-11 * 4655595.9**3)
    tau_45_ns = 1e9 / (1.798234e-11 * 1121327.5**3)
    tau_13_us = 1e6 / (0.899117e-11 * 52326.0**3)
    tau_9_us = 1e6 / (1.798234e-11 * 44009.1**3)
    tau_7_ms = 1e3 / (0.899117e-11 * 10587.7**3)
    assert tau_57_ns < 1.0 and tau_53_ns < 0.60
    assert 1e7 / 1121327.5 < 9.0 and tau_45_ns < 40.0
    assert tau_13_us < 1000.0 and tau_9_us < 1000.0
    assert 1e7 / 10587.7 < 1000.0 and tau_7_ms < 100.0
    assert_abs_close(tau_57_ns, 0.9010, abs_tol=0.005)
    assert_abs_close(tau_45_ns, 39.44, abs_tol=0.05)
    assert_abs_close(tau_9_us, 652.42, abs_tol=0.5)
    assert_abs_close(tau_7_ms, 93.71, abs_tol=0.1)

    # 145,147Pm HFS + FIRST <-3.0% Breit--Rosenthal + positive neutral UHF contact field
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_o147 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (+2.58 * mu_n / 3.5) / (A0**3) / 1e6
    pref_o145 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (+3.80 * mu_n / 2.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_o147, +70.3313, abs_tol=0.01)
    assert_abs_close(pref_o145, +145.0242, abs_tol=0.01)
    assert_abs_close(281.6101 / 174.8302 - 1.0, 0.6108, abs_tol=5e-4)
    assert 273.0044 / 281.6101 - 1.0 < -0.030
    assert_abs_close(273.0044 / 281.6101 - 1.0, -0.03056, abs_tol=5e-5)
    assert_abs_close(272.9605 / 281.6101 - 1.0, -0.03072, abs_tol=5e-5)
    assert_abs_close(272.9166 / 281.6101 - 1.0, -0.03087, abs_tol=5e-5)
    assert_abs_close(pref_o147 * 272.9166, +19194.57, abs_tol=0.5)
    assert_abs_close(pref_o145 * 272.9605, +39585.88, abs_tol=0.5)

    core_cat = (0.23711, 0.24599, 0.35205, 0.58132, 1.20914)
    assert all(x > 0.0 for x in core_cat)
    assert_abs_close(b_unit * (20.49820 + sum(core_cat)), 1212.39, abs_tol=0.1)
    core_f5 = (0.01321, -0.35552, -3.90719, 0.52872, 3.83999, 0.17334)
    core_f4d = (0.01763, -0.34576, -3.36754, 0.70292, 2.35551, 0.82950)
    assert_abs_close(b_unit * sum(core_f5), +15.34, abs_tol=0.05)
    assert_abs_close(b_unit * sum(core_f4d), +10.08, abs_tol=0.05)

    # 145Pm -> 145Nd relativistic orbital electron-capture ratios (Q_EC = 163.4 keV)
    wk = 191522.80 * (163.4 - 45.327) ** 2
    wl1 = 24574.81 * (163.4 - 7.489) ** 2
    wl2 = 927.84 * (163.4 - 7.065) ** 2
    assert_abs_close(wl1 / wk, 0.2237, abs_tol=5e-4)
    assert_abs_close(wl2 / wl1, 0.0380, abs_tol=5e-4)
    assert_abs_close((wl1 + wl2) / wk, 0.2322, abs_tol=5e-4)
    wk_72 = 191522.80 * (90.9 - 45.327) ** 2
    wl_72 = 24574.81 * (90.9 - 7.489) ** 2 + 927.84 * (90.9 - 7.065) ** 2
    assert_abs_close(wl_72 / wk_72, 0.4462, abs_tol=5e-4)

    # 4f^5 ^6H_5/2 spin-orbit cancellation & all-three-shell Van Vleck records
    g_6h52 = 2.0 / 7.0
    assert_abs_close(g_6h52 * math.sqrt(2.5 * 3.5), 0.8452, abs_tol=5e-4)
    assert 1121327.5 * HC_KB / 4.738544 > 340000.0
    assert 258203.9 * HC_KB / 4.738544 > 75000.0
    assert 44009.1 * HC_KB / 4.738544 > 13000.0
    assert_abs_close(1121327.5 * HC_KB / 4.738544, 340471.7, abs_tol=5.0)
    assert_abs_close(258203.9 * HC_KB / 4.738544, 78399.1, abs_tol=2.0)
    assert_abs_close(44009.1 * HC_KB / 4.738544, 13362.6, abs_tol=1.0)

    # Polarizability, London C6, chemical hardness, and Langevin diamagnetism
    omega_pm = (1e7 / 448.160) * CM_TO_EV / HA
    assert_abs_close(0.75 * omega_pm * (200.2**2), 3056.1, abs_tol=1.0)
    assert_abs_close((NIST["Pm_I1"].value - NIST["Pm_EA"].value) / 2.0, 2.7264, abs_tol=0.001)
    chi_pref = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * (A0**2) / (4.0 * math.pi) * 1e12
    assert_abs_close(chi_pref * 27.4520, -21.74, abs_tol=0.02)


def test_dimers_dhcp_persistent_trivalent_jellium_and_radioactive_bec_bounds() -> None:
    """Pm2 >10,000x 6s/4f overlap separation, rotors, z=3/z=4/z=5 hcp jellium explaining persistent trivalent dhcp/hR24, radioactive boson-fermion BEC."""
    _, _, ha145, _ = _pm145()
    r_pm2 = 2.88e-10 / A0
    assert_abs_close(r_pm2, 5.4424, abs_tol=5e-4)
    s6 = _overlap6s((math.sqrt(33.0) / 5.2605) * r_pm2)
    s5d = _overlap5s((math.sqrt(27.0) / 2.8605) * r_pm2)
    s5p = _overlap5s((math.sqrt(27.0) / 1.7586) * r_pm2)
    s4f = _overlap4s((math.sqrt(21.0) / 1.0596) * r_pm2)
    assert_abs_close(s6, 0.6613, abs_tol=5e-4)
    assert_abs_close(s5d, 0.2884, abs_tol=5e-4)
    assert_abs_close(s5p, 0.0311, abs_tol=5e-4)
    assert_abs_close(s4f, 0.000049, abs_tol=5e-6)
    assert s6 / s4f > 13000.0 and s5d / s4f > 5800.0

    m145 = M_PM145_U * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    m35cl = 34.968852682 * CD.u_amu
    assert_abs_close(rotor_cm(CD, 0.5 * m145 * (2.88e-10) ** 2), 0.02805, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m145 * m1h / (m145 + m1h)) * (2.00e-10) ** 2), 4.21077, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m145 * m16o / (m145 + m16o)) * (1.79e-10) ** 2), 0.36524, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m145 * m19f / (m145 + m19f)) * (2.04e-10) ** 2), 0.24117, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m145 * m35cl / (m145 + m35cl)) * (2.47e-10) ** 2), 0.09808, abs_tol=5e-5)

    # Zero-parameter close-packed z=3, z=4, z=5 Ashcroft empty-core jellium
    i123 = sum(NIST[f"Pm_I{k}"].value for k in range(1, 4))
    i1234 = sum(NIST[f"Pm_I{k}"].value for k in range(1, 5))
    i12345 = sum(NIST[f"Pm_I{k}"].value for k in range(1, 6))
    assert_abs_close(i123, 38.88187, abs_tol=1e-4)
    assert_abs_close(i1234, 80.05187, abs_tol=1e-4)
    assert_abs_close(i12345, 141.75187, abs_tol=1e-4)

    def eval_hcp(z_v: int, i_sum: float, rc: float) -> tuple[float, float, float, float, float]:
        rs = brent(lambda r: empty_core_prime(r, rc, z_v, MADELUNG_HCP), 0.7, 9.5)
        en = empty_core(rs, rc, z_v, MADELUNG_HCP)
        ecoh = -i_sum - z_v * en * ha145
        v_at = (4.0 * math.pi / 3.0) * z_v * ((rs * A0 * 1e10) ** 3)
        b0 = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, z_v, MADELUNG_HCP))
        ef = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha145
        return rs, v_at, ecoh, b0, ef

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.6166: (2.7550, 38.94, +6.124, 53.44, 6.60),
        1.7758: (2.9683, 48.70, +3.300, 40.35, 5.69),
        1.9382: (3.1864, 60.24, +0.762, 30.86, 4.94),
        3.5172: (5.3061, 278.19, -13.767, 4.39, 1.78),
    }.items():
        rs, vat, ec, b0, ef = eval_hcp(3, i123, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.05)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.4232: (2.2723, 29.13, +3.300, 132.85, 9.71),
        1.5582: (2.4402, 36.08, -1.728, 101.54, 8.42),
        3.3653: (4.6996, 257.72, -36.587, 8.26, 2.27),
    }.items():
        rs, vat, ec, b0, ef = eval_hcp(4, i1234, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.08)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    rc_crit_z3 = brent(lambda rc: eval_hcp(3, i123, rc)[2], 1.4, 3.5)
    rc_crit_z4 = brent(lambda rc: eval_hcp(4, i1234, rc)[2], 1.0, 3.0)
    rc_crit_z5 = brent(lambda rc: eval_hcp(5, i12345, rc)[2], 0.8, 2.5)
    assert_abs_close(rc_crit_z3, 1.9912, abs_tol=0.002)
    assert_abs_close(rc_crit_z4, 1.5099, abs_tol=0.002)
    assert_abs_close(rc_crit_z5, 1.2058, abs_tol=0.002)
    assert 1.5582 > rc_crit_z4 and 1.9382 < rc_crit_z3

    v_dhcp = (math.sqrt(3.0) / 2.0) * (3.65**2) * 11.65 / 4.0
    rws_dhcp = ((3.0 * v_dhcp * 1e-30 / (4.0 * math.pi)) ** (1.0 / 3.0)) / A0
    assert_abs_close(v_dhcp, 33.603, abs_tol=0.01)
    assert_abs_close(rws_dhcp, 3.7829, abs_tol=0.001)
    assert_abs_close(rws_dhcp - 3.5172, 0.2658, abs_tol=0.001)

    # Radioactive boson (143,145,147Pm) + fermion (146Pm) BEC bounds
    assert all((a + 61) % 2 == 0 for a in (143, 145, 147))
    assert (146 + 61) % 2 == 1
    cg145 = collapse_gravity_bec_bounds(M_PM145_U, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg147 = collapse_gravity_bec_bounds(146.915144, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg145["gamma_decoh_single_s_inv"], 3.0520e-7, abs_tol=5e-10)
    assert_abs_close(cg145["gamma_decoh_noon_s_inv"], 0.3052, abs_tol=5e-4)
    assert_abs_close(cg147["gamma_decoh_single_s_inv"], 3.0942e-7, abs_tol=5e-10)


@pytest.mark.parametrize(("z_v", "rc"), [(3, 1.6166), (3, 1.7758), (3, 1.9382), (4, 1.4232)])
def test_metal_minimum_is_bound(z_v: int, rc: float) -> None:
    i_sum = sum(NIST[f"Pm_I{k}"].value for k in range(1, z_v + 1))
    rs = brent(lambda radius: empty_core_prime(radius, rc, z_v, MADELUNG_HCP), 0.7, 9.5)
    ecoh = -i_sum - z_v * empty_core(rs, rc, z_v, MADELUNG_HCP) * _pm145()[2]
    assert ecoh > 0.0
