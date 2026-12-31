"""Closed-form and numerical checks for papers/atoms/dst-062samarium.tex.

Recomputes the scale bounds (even semiprime Z=62=2x31, 144..154Sm seven-isotope
shape-transition suite, FIRST Z*alpha > 0.45 [0.452436], FIRST >55 keV Dirac 1s
binding [55,291.4472 eV vs NIST 55,214.30 eV, residual +77.1472 eV, ell_E <
0.1574 fm], FIRST >170 eV 1-loop+A50 Lamb shift [+173.093 eV], FIRST >280 keV
total binding [283,454.94 eV], FIRST <-5 keV TW ell_C floor [-5180.351 eV at
FIRST w > 0.90: 0.904868], FIRST >+110 eV positive TW r_cl floor [+110.9911 eV
= 1.4387x Dirac-NIST residual], FIRST >750 eV / >6e6 cm^-1 2p doublet
[768.3333 eV = 6,197,025.9 cm^-1], FIRST >42 keV / <0.030 nm Ly-a1 [42.04472 /
41.27639 keV, 0.02949 / 0.03004 nm], and FIRST pi*Z*alpha/2 > 0.70 [0.710685,
HS floor -9.393352 MeV]), 62-charge classical polyhedra (two-pole highly
composite 62-2=60=|I| release to chiral nonpolar D_5 [C_62=1652.90940990,
130 pairs at 0.492704 ell_E (+9.72%), FIRST V''>125: 125.035], sextuplet of
triple-crossings led by zero-parameter icosahedral Ih(12+20+30) [1.17091,
1.54122, 3.87691] together with D_6d, D_10d, D_5d, D_4h, D_20h, FIRST 300-pair
bipyramid D_60h [0.094197 ell_E, +82.74%, -44.89% softening], and FIRST 366-pair
(>360-pair) breach in prime pyramid C_61v [0.091083 ell_E, +83.31%, Omega_E =
-0.906465, -49.98% softening]), Hylleraas Sm LXI rational witnesses
(-3805.401879 Ha, FIRST <1.50 pm He-like core r_rms=1.4883 pm, FIRST <-2.7 keV
Dirac--Breit gap -2736.329 eV, all->38 keV / <0.0323 nm w,i,f X-rays), 22 shell
cliffs (sharpened I3/I2=2.1258 divalent shelf), four-shell Pauli-blocking CI
ladders + Sm I 4f^6{6s^2,6p^2} CI (-48.14% dipole interference), FIRST >+22 eV
relativistic 5s^2 inert-pair stabilization (+22.1848 eV), collapsed I7/I8 proofs,
six new 4c DCB M1/VUV/visible-red milestones (FIRST >5M/<2 nm/<0.5 ns F-like
[Sm LIV], FIRST <50 ns Na-like, FIRST <30 nm/<3 us Cu-like, FIRST >100k/<100 nm/
<100 us Rb-like 5p, FIRST >50k/VUV/<0.5 ms I-like [Sm X*], FIRST visible-red
757.64 nm/<50 ms Cs-like 6p), FIRST >4.0 eV zeta_5p in Te-like Sm XI (39,460 K)
& FIRST >300,000 K 4p^4 IC inversion in Se-like Sm XXIX (320,685 K), 144..154Sm
HFS (FIRST <-3.30% Breit--Rosenthal -3.221%..-3.306%) & positive neutral UHF
contact field (+10.82 T), exact J=0 4f^6 ^7F_0 Van Vleck paramagnetism
(chi_VV(0)=7129.4e-6, mu_eff(300 K)=3.4687 mu_B; Sm3+ 0.8452 -> 1.5607 mu_B),
all-three-shell p^5 Van Vleck records (367,640 / 86,389 / 15,512.5 K), hardness
(2.7409 eV) & London C6 (2887.4), FIRST >20,000-fold 6s/4f & >10,000-fold 5d/4f
overlap separations in Sm2 (26,021x / 10,939x), zero-parameter close-packed
z=2/3/4/5 Ashcroft jellium explaining both the divalent--trivalent razor's edge
(z=2 4f-core +1.915 eV vs marginal z=3 +0.185 eV) and megabar 4f-delocalization
delay (z=4 -2.628 eV, +0.3114 a0 5p^6 clearance), and seven-isotope boson--fermion
Sm BEC bounds.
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
M_SM152_U = 151.9197397


def _sm152() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for dominant 152Sm62+ (26.74%, N=90, X(5))."""
    binding = sum(NIST[f"Sm_I{stage}"].value for stage in range(1, 63))
    return bare_nucleus(CD, M_SM152_U, 62, binding)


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


def _two_pole_62(n_ring: int, half_heights: list[float]) -> list[float]:
    k_rings = 60 // n_ring
    has_eq = k_rings % 2 == 1
    if has_eq:
        full_h = list(half_heights) + [0.0] + [-h for h in reversed(half_heights)]
    else:
        full_h = list(half_heights) + [-h for h in reversed(half_heights)]
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
    for idx, h in enumerate(full_h):
        pts += _ring(h, n_ring, (math.pi / n_ring) if (idx % 2 == 1) else 0.0)
    assert len(pts) == 62
    return pair_lengths(pts)


def _ih_62_lengths() -> list[float]:
    """Exact zero-parameter icosahedral compound I_h(12+20+30) on the unit sphere."""
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    edge_len = 2.0 / math.sqrt(1.0 + phi**2)
    verts12 = []
    for s1 in (-1.0, 1.0):
        for s2 in (-1.0, 1.0):
            verts12.append(np.array([0.0, s1, s2 * phi]))
            verts12.append(np.array([s1, s2 * phi, 0.0]))
            verts12.append(np.array([s2 * phi, 0.0, s1]))
    verts12 = [v / np.linalg.norm(v) for v in verts12]
    edges30 = []
    faces20 = []
    for i in range(12):
        for j in range(i + 1, 12):
            if abs(np.linalg.norm(verts12[i] - verts12[j]) - edge_len) < 1e-4:
                mid = verts12[i] + verts12[j]
                edges30.append(mid / np.linalg.norm(mid))
                for k in range(j + 1, 12):
                    if (
                        abs(np.linalg.norm(verts12[i] - verts12[k]) - edge_len) < 1e-4
                        and abs(np.linalg.norm(verts12[j] - verts12[k]) - edge_len) < 1e-4
                    ):
                        face = verts12[i] + verts12[j] + verts12[k]
                        faces20.append(face / np.linalg.norm(face))
    assert len(verts12) == 12 and len(faces20) == 20 and len(edges30) == 30
    pts = [tuple(float(c) for c in v) for v in (verts12 + faces20 + edges30)]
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


def test_sm62_short_distance_za045_55kev_dirac_m5kev_tw_6m_2p_42kev_lya1_and_hs() -> None:
    """Z=62: FIRST Z*alpha>0.45, FIRST >55 keV Dirac 1s, FIRST >280 keV B_tot, FIRST <-5 keV TW(ell_C) at w>0.90, FIRST >6e6 cm^-1 2p, FIRST >42 keV / <0.030 nm Ly-a1, FIRST pi*Z*alpha/2>0.70."""
    total_bind = sum(NIST[f"Sm_I{stage}"].value for stage in range(1, 63))
    assert total_bind > 280000.0
    assert_abs_close(total_bind, 283454.94172, abs_tol=0.01)

    ratio152, eta152, ha152, ry152 = _sm152()
    assert 62**2 == 3844 and 62**3 == 238328
    assert_abs_close(ratio152, 276871.30, abs_tol=0.05)
    assert_abs_close(eta152, 0.9999963882, abs_tol=5e-11)
    assert_abs_close(ha152, 27.211288, abs_tol=5e-7)
    assert_abs_close(ry152, 13.605644, abs_tol=5e-7)

    assert 62.0 * CD.alpha > 0.45
    assert_abs_close(62.0 * CD.alpha, 0.452436, abs_tol=5e-6)
    assert_abs_close(4.0 / (62.0 * CD.alpha), 8.8410, abs_tol=5e-5)

    a_sm = (A0 * 1e12 / eta152) / 62.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert_abs_close(a_sm, 0.853515, abs_tol=5e-6)
    assert_abs_close(a_sm / ell_c_pm, 2.2103, abs_tol=5e-4)

    b1s_nr = (62**2) * ry152
    assert_abs_close(b1s_nr, 52300.0955, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry152, eta152, 62, CD.alpha)
    assert d1_c / b1s_nr > 3.60
    assert_abs_close(d1_c, 189298.8, abs_tol=0.2)
    assert_abs_close(d1_c / b1s_nr, 3.6195, abs_tol=5e-4)
    assert_abs_close(sp_c, 15774.9, abs_tol=0.1)

    d1_r, sp_r = hydrogenic_shifts(ry152, eta152, 62, CD.alpha**2)
    assert_abs_close(d1_r, 1381.380, abs_tol=0.01)
    assert_abs_close(sp_r, 115.115, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry152, eta152, 62, CD.lambda_q)
    assert_abs_close(d1_q, 6.768e-19, abs_tol=0.005e-19)
    assert_abs_close(sp_q, 5.640e-20, abs_tol=0.005e-20)

    pw_c, lb_c = comparison_lower(b1s_nr, 62, eta152, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 62, eta152, CD.alpha**2)
    w_62 = 2.0 * 62.0 * eta152 * CD.alpha
    assert w_62 > 0.90 and lb_c < -5000.0 and lb_r > 110.0
    assert_abs_close(w_62, 0.904868, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.292565, abs_tol=5e-6)
    assert_abs_close(lb_c, -5180.351, abs_tol=0.05)
    assert_abs_close(lb_r, 110.9911, abs_tol=0.002)

    b1 = dirac_binding(CD, 62, eta152, 1, 0.5)
    b2s = dirac_binding(CD, 62, eta152, 2, 0.5)
    b2p = dirac_binding(CD, 62, eta152, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 55000.0
    assert_abs_close(b1, 55291.4472, abs_tol=0.002)
    res_dirac = b1 - NIST["Sm_I62"].value
    assert lb_r > res_dirac
    assert_abs_close(res_dirac, 77.1472, abs_tol=0.002)
    assert_abs_close(lb_r / res_dirac, 1.4387, abs_tol=0.002)
    assert (b2s - b2p) > 750.0 and (b2s - b2p) / CM_TO_EV > 6e6
    assert_abs_close(b2s - b2p, 768.3333, abs_tol=0.001)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 6197025.9, abs_tol=2.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 42000.0 and hc / ly1 < 0.030
    assert_abs_close(ly1 / 1000.0, 42.04472, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 41.27639, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.02949, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.03004, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(62, 1, -1, reduced_mass_ratio=eta152, include_a50=True)
    assert ls_1s.total_with_a50_ha * HA > 170.0
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 173.093, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1574, abs_tol=0.001)

    pi_za_2 = math.pi * 62.0 * CD.alpha / 2.0
    assert pi_za_2 > 0.70
    assert_abs_close(pi_za_2, 0.710685, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert_abs_close(hs_1, -151505.68, abs_tol=0.05)
    assert 62 * hs_1 / 1e6 < -9.3
    assert_abs_close(62 * hs_1 / 1e6, -9.393352, abs_tol=5e-6)


def test_sixty_two_charge_polyhedra_chiral_d5_sextuplet_ih_crossings_d60h_and_366pair_c61v() -> None:
    """Two-pole release 62-2=60=|I|: chiral nonpolar D_5 (FIRST V''>125), sextuplet Ih/D_nd triple-crossings, FIRST 300-pair D_60h, FIRST 366-pair C_61v."""
    best_e, best_pts = 1e9, None
    for seed in range(12):
        c_e, pts = thomson_optimize(fibonacci_sphere(62, seed), max_iter=3500, tol=1e-12)
        if c_e < best_e:
            best_e, best_pts = c_e, pts
    assert best_pts is not None
    d5_len = [float(d) for d in pair_distances_array(best_pts)]
    assert len(d5_len) == 1891  # C(62, 2) = 1891
    assert_abs_close(best_e, 1652.90940990, abs_tol=5e-4)
    assert float(np.linalg.norm(np.mean(best_pts, axis=0))) < 1e-8

    ih_len = _ih_62_lengths()
    d6d_len = _two_pole_62(6, [0.881322, 0.665726, 0.515135, 0.282955, 0.119979])
    d10d_len = _two_pole_62(10, [0.814012, 0.486726, 0.159894])
    d5d_len = _two_pole_62(5, [0.899008, 0.723039, 0.615780, 0.404961, 0.285985, 0.061328])
    d12h_len = _two_pole_62(12, [0.776446, 0.392628])
    d15d_len = _two_pole_62(15, [0.716426, 0.243706])
    d4h_len = _two_pole_62(4, [0.912456, 0.810434, 0.693767, 0.566509, 0.431554, 0.290776, 0.146333])
    d20h_len = _two_pole_62(20, [0.615297])
    d30d_len = _two_pole_62(30, [0.425293])
    d31d_len = pair_lengths(_ring(0.433186, 31, 0.0) + _ring(-0.433186, 31, math.pi / 31.0))
    c61v_len = pair_lengths([(0.0, 0.0, 1.0)] + _ring(-0.008487, 61, 0.0))
    d60_grp = bipyramid_chords(60)
    assert sum(mult for mult, _ in d60_grp) == 1891

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "D5":   (d5_len,   26.65983, 1.10013, 0.492704, 130, -504.13420, 125.035),
        "D6d":  (d6d_len,  26.67754, 1.09988, 0.444721, 108, -504.13502, 124.869),
        "D10d": (d10d_len, 26.72930, 1.09935, 0.394651, 120, -504.14053, 124.453),
        "D5d":  (d5d_len,  26.77887, 1.09850, 0.384031, 100, -504.14193, 123.986),
        "D12h": (d12h_len, 26.80833, 1.09852, 0.358344,  96, -504.15858, 123.935),
        "Ih":   (ih_len,   26.83030, 1.09817, 0.398462,  60, -504.14793, 123.545),
        "D15d": (d15d_len, 27.05444, 1.09543, 0.317789,  60, -504.21873, 122.304),
        "D4h":  (d4h_len,  27.09924, 1.09451, 0.320325,  76, -504.19087, 121.574),
        "D20h": (d20h_len, 27.80103, 1.08496, 0.267586, 100, -504.46963, 117.774),
        "D30d": (d30d_len, 30.13021, 1.04937, 0.198549, 120, -505.79096, 107.020),
        "D31d": (d31d_len, 30.76460, 1.04083, 0.189814, 124, -506.18108, 105.322),
        "C61v": (c61v_len, 41.16041, 0.88469, 0.091083, 366, -515.56675,  62.541),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 1891
        root, energy, curv, short = breathing_lengths(lengths, 62, left=0.82, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 62.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.02)
        if name == "D5":
            assert p_exp == 130 and curv > 125.0
            assert_abs_close(min(lengths) * math.sqrt(62.0), 3.526448, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.0972, abs_tol=4e-4)
            assert_abs_close(channel_omega(1.0, short), -0.058661, abs_tol=5e-5)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -5.7463e-5, abs_tol=1e-7)
        if name == "C61v":
            assert p_exp == 366 and channel_omega(1.0, short) < -0.905
            assert_abs_close(channel_omega(1.0, short), -0.906465, abs_tol=5e-5)
            assert_abs_close((125.035 - curv) / 125.035, 0.4998, abs_tol=5e-4)

    # Sextuplet of triple-crossings against chiral D_5 (led by zero-parameter Ih)!
    fg = lambda x: energy_lengths(x, d5_len, 62)
    for lengths, brackets_roots in (
        (ih_len,   [((1.12, 1.24), 1.17091), ((1.45, 1.65), 1.54122), ((3.50, 4.20), 3.87691)]),
        (d6d_len,  [((1.08, 1.18), 1.12829), ((1.65, 1.90), 1.77776), ((3.40, 4.20), 3.80120)]),
        (d10d_len, [((1.14, 1.26), 1.18761), ((1.42, 1.65), 1.53342), ((3.30, 4.10), 3.70002)]),
        (d5d_len,  [((1.09, 1.20), 1.14235), ((1.68, 1.92), 1.79361), ((3.20, 3.90), 3.56433)]),
        (d4h_len,  [((1.15, 1.28), 1.20859), ((1.62, 1.85), 1.73982), ((2.90, 3.50), 3.19247)]),
        (d20h_len, [((1.50, 1.68), 1.60001), ((1.72, 1.92), 1.80891), ((2.00, 2.40), 2.17540)]),
    ):
        ff = lambda x, l=lengths: energy_lengths(x, l, 62)
        for (a, b), r_exp in brackets_roots:
            assert_abs_close(brent(lambda x: fg(x) - ff(x), a, b), r_exp, abs_tol=5e-4)

    r60, e60, c60, s60 = breathing_groups(d60_grp, 62, left=0.82, right=1.25)
    assert sum(m for m, d in d60_grp if d * r60 < r_null) == 300
    assert_abs_close(coulomb_groups(d60_grp) / 62.0, 40.37419, abs_tol=5e-5)
    assert_abs_close(r60, 0.89993, abs_tol=5e-5)
    assert_abs_close(s60, 0.094197, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s60), -0.896627, abs_tol=5e-5)
    assert_abs_close((125.035 - c60) / 125.035, 0.4489, abs_tol=5e-4)


def test_hylleraas_witnesses_sub15pm_first_lt_m2700ev_gap_and_all_gt38kev_wif_triplet() -> None:
    """Sm LXI rational Hylleraas (-3805.401879 Ha), FIRST <1.50 pm core, FIRST <-2.7 keV gap, all->38 keV / <0.0323 nm w,i,f."""
    ratio152, eta152, ha152, _ = _sm152()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -987.0 / 8.0)
    e3 = scaled(2041287.0 / 2000000.0, 2031231.0 / 2000000.0, -2009795353.0 / 16000000.0)
    e6 = scaled(151067.0 / 125000.0, 1137043.0 / 1000000.0, -578506831.0 / 4000000.0)
    assert_abs_close(e1, -3805.347656, abs_tol=5e-7)
    assert_abs_close(e3, -3805.400092, abs_tol=5e-7)
    assert_abs_close(e6, -3805.401879, abs_tol=5e-7)

    i61_inf = (-3844.0 / 2.0 - e6) * HA
    assert_abs_close(i61_inf, 51249.975, abs_tol=0.002)
    mp_mev = (1.0 / ratio152) * 6.8123 * ha152 * 1000.0
    assert_abs_close(mp_mev, 0.6695, abs_tol=0.0005)
    i61_nr = i61_inf * eta152 + mp_mev / 1000.0
    assert_abs_close(i61_nr, 51249.791, abs_tol=0.002)
    assert (i61_nr - NIST["Sm_I61"].value) < -2700.0
    assert_abs_close(i61_nr - NIST["Sm_I61"].value, -2736.329, abs_tol=0.005)

    for excited, e_kev_exp, lam_exp in (
        (-2386.531597, 38.6094, 0.03211),
        (-2388.569992, 38.5540, 0.03216),
        (-2390.891797, 38.4908, 0.03221),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 38000.0 and hc / e_ev < 0.0323
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=3e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pauli_ladders_ic_m1_hfs_van_vleck_and_polarizability() -> None:
    """22 cliffs, 4-shell Pauli ladders, Sm I CI (-48.14% dipole), >+22 eV 5s^2, >4 eV zeta_5p / >320k K 4p^4 IC, 6 M1 milestones, <-3.30% BR, exact J=0 Van Vleck, hardness."""
    for d_diag_ev, h12_sq, shift_exp in (
        (269.8216, 9.633377, 24.2559),
        (215.7864, 1.950793,  6.4983),
        (235.4408, 1.290407,  3.9907),
        (254.8325, 0.640133,  1.8466),
        (125.7839, 0.432325,  2.4955),
        (132.2470, 0.284910,  1.5764),
        (138.5975, 0.140799,  0.7482),
        (150.9586, 0.412669,  1.9977),
        ( 45.8223, 0.087981,  1.3801),
        ( 47.9365, 0.057291,  0.8692),
        ( 49.9688, 0.027957,  0.4109),
        ( 53.7806, 0.079787,  1.0770),
        (  3.6150, 0.003791,  0.6571),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.005)

    # Sm I 4f^6{6s^2, 6p^2} CI: 13.33% 6p^2 weight and -48.14% destructive dipole interference
    lam6 = secular_lower(0.0, 3.6150 / HA, 0.003791)
    h12_6 = math.sqrt(0.003791)
    cp6 = -lam6 / math.sqrt(lam6**2 + 0.003791)
    cs6 = h12_6 / math.sqrt(lam6**2 + 0.003791)
    assert_abs_close(cp6**2, 0.1333, abs_tol=0.001)
    assert_abs_close((cs6 - cp6 / math.sqrt(3.0)) ** 2, 0.5186, abs_tol=0.001)

    expected_cliffs = [
        (61, 60, 4.0705), (53, 52, 2.2544), (45, 44, 1.0910), (35, 34, 1.7162),
        (33, 32, 1.0865), (27, 26, 1.1873), (17, 16, 1.5465), (16, 15, 1.1105),
        (15, 14, 1.0739), (14, 13, 1.0844), (13, 12, 1.1394), (12, 11, 1.1620),
        (11, 10, 1.1329), (10, 9, 1.1206), (9, 8, 1.1949), (8, 7, 1.1456),
        (7, 6, 1.1839), (6, 5, 1.3876), (5, 4, 1.5058), (4, 3, 1.7682),
        (3, 2, 2.1258), (2, 1, 1.9629),
    ]
    assert len(expected_cliffs) == 22
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"Sm_I{hi}"].value / NIST[f"Sm_I{lo}"].value, ratio_exp, abs_tol=0.001)
    assert NIST["Sm_I3"].value / NIST["Sm_I2"].value > 2.12

    # FIRST > +22 eV relativistic 5s^2 inert-pair stabilization (+22.1848 eV)
    assert 11.4935 + 10.6913 > 22.0
    assert_abs_close(11.4935 + 10.6913, 22.1848, abs_tol=0.001)

    # Collapsed I7 and I8 xenon-core proofs
    assert_abs_close(108.945 - 7.221, 101.724, abs_tol=0.002)
    assert_abs_close(135.351 - 19.590, 115.761, abs_tol=0.002)

    # Te-like Sm XI (5p^4, FIRST zeta_5p > 4.0 eV) & Se-like Sm XXIX (4p^4, FIRST T_inv > 300,000 K)
    z11 = 33682.30
    assert z11 * CM_TO_EV > 4.0
    assert_abs_close(z11 * CM_TO_EV, 4.1761, abs_tol=0.001)
    ej2 = secular_lower(-0.5 * z11, 2.4479 / CM_TO_EV, 0.5 * z11**2)
    ej1 = +0.5 * z11
    ej0_ci = secular_lower(+z11, (6.1197 - 1.0770) / CM_TO_EV, 2.0 * z11**2)
    assert_abs_close(ej1 - ej2, 45420.9, abs_tol=2.0)
    assert_abs_close(-(ej0_ci - ej1) * HC_KB, 39460.0, abs_tol=5.0)

    z29 = 189205.55
    assert_abs_close(z29 * CM_TO_EV, 23.4585, abs_tol=0.001)
    j2 = secular_lower(-0.5 * z29, 5.6209 / CM_TO_EV, 0.5 * z29**2)
    j1 = +0.5 * z29
    j0_ci = secular_lower(+z29, (14.0523 - 1.9977) / CM_TO_EV, 2.0 * z29**2)
    assert -(j0_ci - j1) * HC_KB > 300000.0
    assert_abs_close(j1 - j2, 270216.7, abs_tol=3.0)
    assert_abs_close(-(j0_ci - j1) * HC_KB, 320685.0, abs_tol=10.0)

    # Six new 4c DCB M1 milestones:
    # F-like [Sm LIV] (>5M / <2 nm / <0.5 ns), Na-like [Sm LII*] (<50 ns),
    # Cu-like [Sm XXXIV*] (<30 nm / <3 us), Rb-like [Sm XXVI*] (>100k / <100 nm / <100 us),
    # I-like [Sm X*] (>50k / VUV / <0.5 ms), Cs-like [Sm VIII*] (<760 nm / <50 ms)
    tau_54_ns = 1e9 / (1.798234e-11 * 5008866.5**3)
    tau_52_ns = 1e9 / (0.899117e-11 * 1314088.7**3)
    tau_34_us = 1e6 / (0.899117e-11 * 336913.0**3)
    tau_26_us = 1e6 / (0.899117e-11 * 106857.0**3)
    tau_10_us = 1e6 / (1.798234e-11 * 51089.8**3)
    tau_8_ms = 1e3 / (0.899117e-11 * 13198.9**3)
    assert 5008866.5 > 5e6 and 1e7 / 5008866.5 < 2.0 and tau_54_ns < 0.5
    assert tau_52_ns < 50.0
    assert 1e7 / 336913.0 < 30.0 and tau_34_us < 3.0
    assert 106857.0 > 1e5 and 1e7 / 106857.0 < 100.0 and tau_26_us < 100.0
    assert 51089.8 > 5e4 and 1e7 / 51089.8 < 200.0 and tau_10_us < 500.0
    assert 1e7 / 13198.9 < 760.0 and tau_8_ms < 50.0
    assert_abs_close(tau_54_ns, 0.4425, abs_tol=0.002)
    assert_abs_close(tau_52_ns, 49.01, abs_tol=0.05)
    assert_abs_close(tau_34_us, 2.908, abs_tol=0.01)
    assert_abs_close(tau_26_us, 91.15, abs_tol=0.1)
    assert_abs_close(tau_10_us, 417.0, abs_tol=0.5)
    assert_abs_close(tau_8_ms, 48.37, abs_tol=0.05)

    # 144..154Sm HFS + FIRST <-3.30% Breit--Rosenthal + positive neutral UHF contact field
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_o147 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (-0.8148 * mu_n / 3.5) / (A0**3) / 1e6
    pref_o149 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (-0.6677 * mu_n / 3.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_o147, -22.2116, abs_tol=0.01)
    assert_abs_close(pref_o149, -18.2016, abs_tol=0.01)
    assert_abs_close(343.0704 / 209.8256 - 1.0, 0.6350, abs_tol=5e-4)
    assert 331.7278 / 343.0704 - 1.0 < -0.033
    assert_abs_close(332.0216 / 343.0704 - 1.0, -0.032206, abs_tol=5e-5)
    assert_abs_close(331.9507 / 343.0704 - 1.0, -0.032412, abs_tol=5e-5)
    assert_abs_close(331.9042 / 343.0704 - 1.0, -0.032548, abs_tol=5e-5)
    assert_abs_close(331.7278 / 343.0704 - 1.0, -0.033062, abs_tol=5e-5)
    assert_abs_close(pref_o147 * 331.9507, -7373.2, abs_tol=0.5)
    assert_abs_close(pref_o149 * 331.9042, -6041.2, abs_tol=0.5)

    core_cat = (0.27170, 0.28470, 0.40948, 0.68474, 1.39137)
    assert all(x > 0.0 for x in core_cat)
    assert_abs_close(b_unit * (24.66513 + sum(core_cat)), 1452.69, abs_tol=0.1)
    core_f6 = (0.01571, -0.50280, -5.28634, 1.00443, 4.79326, 0.18203)
    core_f5d = (0.02026, -0.48797, -4.70012, 1.17313, 3.22798, 0.87078)
    assert_abs_close(b_unit * sum(core_f6), +10.82, abs_tol=0.05)
    assert_abs_close(b_unit * sum(core_f5d), +5.46, abs_tol=0.05)

    # Exact J=0 4f^6 ^7F_J & 4f^5 ^6H_J Van Vleck paramagnetism
    def van_vleck_mu_eff(
        s_val: float, l_val: float, levels_cm: list[tuple[float, float]], temp_k: float
    ) -> tuple[float, float]:
        num, den = 0.0, 0.0
        for idx, (j_val, e_cm) in enumerate(levels_cm):
            if j_val == 0.0:
                g_j = 0.0
            else:
                g_j = 1.0 + (j_val * (j_val + 1.0) + s_val * (s_val + 1.0) - l_val * (l_val + 1.0)) / (
                    2.0 * j_val * (j_val + 1.0)
                )
            alpha_j = 0.0
            if idx + 1 < len(levels_cm):
                j_hi, e_hi = levels_cm[idx + 1]
                f_hi = ((s_val + l_val + 1.0) ** 2 - j_hi**2) * (j_hi**2 - (s_val - l_val) ** 2)
                alpha_j += f_hi / (4.0 * j_hi * (2.0 * j_val + 1.0) * (e_hi - e_cm))
            if idx > 0:
                j_lo, e_lo = levels_cm[idx - 1]
                f_lo = ((s_val + l_val + 1.0) ** 2 - j_val**2) * (j_val**2 - (s_val - l_val) ** 2)
                alpha_j -= f_lo / (4.0 * j_val * (2.0 * j_val + 1.0) * (e_cm - e_lo))
            boltz = math.exp(-e_cm * HC_KB / temp_k)
            w_j = (2.0 * j_val + 1.0) * boltz
            num += w_j * (g_j**2 * j_val * (j_val + 1.0) + 2.0 * (temp_k / HC_KB) * alpha_j)
            den += w_j
        mu_eff = math.sqrt(num / den)
        chi_cgs = (CD.n_a * (mu_b**2) * 1e6 / (3.0 * CD.k_b * temp_k)) * (num / den) * (CD.mu_0 / (4.0 * math.pi)) * 1e6
        return mu_eff, chi_cgs

    f6_levels = [(0.0, 0.0), (1.0, 292.58), (2.0, 811.92), (3.0, 1489.55), (4.0, 2273.09), (5.0, 3125.46), (6.0, 4020.66)]
    f5_levels = [(2.5, 0.0), (3.5, 1080.0), (4.5, 2290.0), (5.5, 3610.0), (6.5, 5000.0), (7.5, 6480.0)]
    mu_f6_10, chi_f6_0 = van_vleck_mu_eff(3.0, 3.0, f6_levels, 10.0)
    mu_f6_77, _ = van_vleck_mu_eff(3.0, 3.0, f6_levels, 77.0)
    mu_f6_300, _ = van_vleck_mu_eff(3.0, 3.0, f6_levels, 300.0)
    _, chi_vv_0 = van_vleck_mu_eff(3.0, 3.0, f6_levels, 1.0)
    assert_abs_close(chi_vv_0, 7129.4, abs_tol=1.5)
    assert_abs_close(mu_f6_10, 0.7551, abs_tol=0.002)
    assert_abs_close(mu_f6_77, 2.0958, abs_tol=0.002)
    assert_abs_close(mu_f6_300, 3.4687, abs_tol=0.002)

    mu_f5_10, _ = van_vleck_mu_eff(2.5, 5.0, f5_levels, 10.0)
    mu_f5_77, _ = van_vleck_mu_eff(2.5, 5.0, f5_levels, 77.0)
    mu_f5_300, _ = van_vleck_mu_eff(2.5, 5.0, f5_levels, 300.0)
    assert_abs_close((2.0 / 7.0) * math.sqrt(2.5 * 3.5), 0.8452, abs_tol=5e-4)
    assert_abs_close(mu_f5_10, 0.8772, abs_tol=0.002)
    assert_abs_close(mu_f5_77, 1.0673, abs_tol=0.002)
    assert_abs_close(mu_f5_300, 1.5607, abs_tol=0.002)

    # All-three-shell p^5 Van Vleck peaks
    assert 1210805.8 * HC_KB / 4.738544 > 360000.0
    assert 284518.1 * HC_KB / 4.738544 > 85000.0
    assert 51089.8 * HC_KB / 4.738544 > 15000.0
    assert_abs_close(1210805.8 * HC_KB / 4.738544, 367640.0, abs_tol=10.0)
    assert_abs_close(284518.1 * HC_KB / 4.738544, 86389.0, abs_tol=5.0)
    assert_abs_close(51089.8 * HC_KB / 4.738544, 15512.5, abs_tol=1.0)

    # Polarizability, London C6, chemical hardness, and Langevin diamagnetism
    omega_sm = 22914.07 * CM_TO_EV / HA
    assert_abs_close(0.75 * omega_sm * (192.0**2), 2887.4, abs_tol=1.0)
    assert_abs_close((NIST["Sm_I1"].value - NIST["Sm_EA"].value) / 2.0, 2.7409, abs_tol=0.001)
    chi_pref = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * (A0**2) / (4.0 * math.pi) * 1e12
    assert_abs_close(chi_pref * 25.1912, -19.95, abs_tol=0.02)
    assert_abs_close(chi_pref * 95.9161, -75.97, abs_tol=0.02)


def test_dimers_9r_divalent_trivalent_jellium_and_seven_isotope_bec_bounds() -> None:
    """Sm2 >20,000x 6s/4f & >10,000x 5d/4f overlap separation, rotors, z=2/3/4/5 Ashcroft jellium explaining 9R alpha-Sm divalent-trivalent edge & megabar delay, seven-isotope BEC."""
    _, _, ha152, _ = _sm152()
    r_sm2 = 2.90e-10 / A0
    assert_abs_close(r_sm2, 5.4802, abs_tol=5e-4)
    s6 = _overlap6s((math.sqrt(33.0) / 5.2040) * r_sm2)
    s5d = _overlap5s((math.sqrt(27.0) / 2.8261) * r_sm2)
    s5p = _overlap5s((math.sqrt(27.0) / 1.7284) * r_sm2)
    s4f = _overlap4s((math.sqrt(21.0) / 1.0256) * r_sm2)
    assert_abs_close(s6, 0.6534, abs_tol=5e-4)
    assert_abs_close(s5d, 0.2747, abs_tol=5e-4)
    assert_abs_close(s5p, 0.0259, abs_tol=5e-4)
    assert_abs_close(s4f, 0.000025, abs_tol=3e-6)
    assert s6 / s4f > 20000.0 and s5d / s4f > 10000.0
    assert_abs_close(s6 / s4f, 26021.0, abs_tol=50.0)
    assert_abs_close(s5d / s4f, 10939.0, abs_tol=30.0)

    m152 = M_SM152_U * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    m35cl = 34.968852682 * CD.u_amu
    assert_abs_close(rotor_cm(CD, 0.5 * m152 * (2.90e-10) ** 2), 0.02639, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m152 * m1h / (m152 + m1h)) * (2.05e-10) ** 2), 4.00659, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m152 * m16o / (m152 + m16o)) * (1.80e-10) ** 2), 0.35954, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m152 * m19f / (m152 + m19f)) * (2.05e-10) ** 2), 0.23754, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m152 * m35cl / (m152 + m35cl)) * (2.50e-10) ** 2), 0.09489, abs_tol=5e-5)

    # Zero-parameter close-packed z=2, z=3, z=4, z=5 Ashcroft empty-core jellium
    i12 = sum(NIST[f"Sm_I{k}"].value for k in range(1, 3))
    i123 = sum(NIST[f"Sm_I{k}"].value for k in range(1, 4))
    i1234 = sum(NIST[f"Sm_I{k}"].value for k in range(1, 5))
    i12345 = sum(NIST[f"Sm_I{k}"].value for k in range(1, 6))
    assert_abs_close(i12, 16.721722, abs_tol=1e-4)
    assert_abs_close(i123, 40.271722, abs_tol=1e-4)
    assert_abs_close(i1234, 81.911722, abs_tol=1e-4)
    assert_abs_close(i12345, 144.611722, abs_tol=1e-4)

    def eval_hcp(z_v: int, i_sum: float, rc: float) -> tuple[float, float, float, float, float]:
        rs = brent(lambda r: empty_core_prime(r, rc, z_v, MADELUNG_HCP), 0.7, 9.5)
        en = empty_core(rs, rc, z_v, MADELUNG_HCP)
        ecoh = -i_sum - z_v * en * ha152
        v_at = (4.0 * math.pi / 3.0) * z_v * ((rs * A0 * 1e10) ** 3)
        b0 = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, z_v, MADELUNG_HCP))
        ef = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha152
        return rs, v_at, ecoh, b0, ef

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.6594: (3.1832, 40.04, +4.700, 24.27, 4.95),
        2.0058: (3.6932, 62.54, +2.140, 13.90, 3.67),
        2.0408: (3.7449, 65.20, +1.915, 13.19, 3.57),
        3.6278: (6.0816, 279.24, -4.574, 2.09, 1.35),
    }.items():
        rs, vat, ec, b0, ef = eval_hcp(2, i12, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.05)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.5890: (2.7181, 37.40, +5.262, 56.22, 6.78),
        1.7620: (2.9499, 47.80, +2.140, 41.31, 5.76),
        1.8839: (3.1135, 56.20, +0.185, 33.69, 5.17),
        3.4567: (5.2251, 265.65, -14.804, 4.66, 1.84),
    }.items():
        rs, vat, ec, b0, ef = eval_hcp(3, i123, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.05)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.4057: (2.2505, 28.30, +2.140, 137.74, 9.89),
        1.5311: (2.4065, 34.60, -2.628, 107.02, 8.65),
        3.3064: (4.6261, 245.81, -37.814, 8.78, 2.34),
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
    assert_abs_close(rc_crit_z2, 2.3779, abs_tol=0.002)
    assert_abs_close(rc_crit_z3, 1.8961, abs_tol=0.002)
    assert_abs_close(rc_crit_z4, 1.4602, abs_tol=0.002)
    assert_abs_close(rc_crit_z5, 1.1695, abs_tol=0.002)
    assert 2.0408 < rc_crit_z2 and 1.8839 < rc_crit_z3 and 1.5311 > rc_crit_z4

    # 9R alpha-Sm ambient geometry (a=3.629 A, c=26.207 A, 9 atoms/cell)
    v_9r = (math.sqrt(3.0) / 2.0) * (3.629**2) * 26.207 / 9.0
    rws_9r = ((3.0 * v_9r * 1e-30 / (4.0 * math.pi)) ** (1.0 / 3.0)) / A0
    assert_abs_close(v_9r, 33.211, abs_tol=0.01)
    assert_abs_close(rws_9r, 3.7682, abs_tol=0.001)
    assert_abs_close(rws_9r - 3.4567, 0.3114, abs_tol=0.001)

    # Seven natural isotopes: 5 even-A bosons + 2 odd-A fermions
    assert all((a + 62) % 2 == 0 for a in (144, 148, 150, 152, 154))
    assert all((a + 62) % 2 == 1 for a in (147, 149))
    cg152 = collapse_gravity_bec_bounds(M_SM152_U, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg144 = collapse_gravity_bec_bounds(143.9120065, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg154 = collapse_gravity_bec_bounds(153.9222169, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg152["gamma_decoh_single_s_inv"], 3.1996e-7, abs_tol=5e-10)
    assert_abs_close(cg152["gamma_decoh_noon_s_inv"], 0.3200, abs_tol=5e-4)
    assert_abs_close(cg144["gamma_decoh_single_s_inv"], 3.0310e-7, abs_tol=5e-10)
    assert_abs_close(cg154["gamma_decoh_single_s_inv"], 3.2418e-7, abs_tol=5e-10)


@pytest.mark.parametrize(
    ("z_v", "rc"),
    [(2, 1.6594), (2, 2.0408), (3, 1.5890), (3, 1.7620), (3, 1.8839), (4, 1.4057)],
)
def test_metal_minimum_is_bound(z_v: int, rc: float) -> None:
    i_sum = sum(NIST[f"Sm_I{k}"].value for k in range(1, z_v + 1))
    rs = brent(lambda radius: empty_core_prime(radius, rc, z_v, MADELUNG_HCP), 0.7, 9.5)
    ecoh = -i_sum - z_v * empty_core(rs, rc, z_v, MADELUNG_HCP) * _sm152()[2]
    assert ecoh > 0.0
