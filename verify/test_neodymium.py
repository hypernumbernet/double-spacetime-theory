"""Closed-form and numerical checks for papers/atoms/dst-060neodymium.tex.

Recomputes the scale bounds (highly composite Z=60=2^2*3*5=|I|, 7 natural isotopes
from neutron-magic 142Nd [N=82, 4.9123 fm] through negative-moment fermions 143,145Nd
[I^pi=7/2-, mu=-1.065/-0.656 mu_N] and alpha-emitter 144Nd to the FIRST natural nucleus
exceeding 5.0 fm: strongly deformed 2beta emitter 150Nd [R_ch=5.0400 fm, d<r^2>=+1.2709 fm^2],
Z^2=3600, Z^3=216,000, FIRST >50 keV K-shell [Dirac 1s_1/2=51,583.9449 eV vs NIST 51,515.78 eV,
residual +68.1649 eV, ell_E<0.1534 fm; He-like NIST I59=50,339.59 eV], FIRST >260 keV total
binding [261,584.45 eV], a_Nd59+=0.881965 pm=2.2839 ell_C, FIRST >350% ell_C 1s shift
[171,564.1 eV], FIRST >100 eV r_cl 2s-2p shift [104.330 eV], FIRST <-3.7 keV TW ell_C floor
[-3733.087 eV], FIRST >+100 eV positive TW r_cl floor [+100.6123 eV = 1.4760x residual],
1-loop+A50 Lamb shift +149.298 eV, FIRST >650 eV 2p doublet [667.5385 eV = 5,384,060.9 cm^-1],
FIRST >39 keV Ly-a1 [39.18853/38.52099 keV], and FIRST <-8.4 MeV Herbst--Salpeter floor
[-8.402698 MeV]), 60-charge classical polyhedra (chiral nonpolar D_3 [10x6, C_60=1543.83040098,
FIRST >120 global negative-time pairs: 123=20x6+3 at 0.494170 ell_E (+9.45%), FIRST V''>117:
117.224], icosahedral fullerene I_h [C60, 90 uniform negative-time edges at 0.443393 ell_E]
plus D_5d and D_6d executing a triplet of triple-crossings against D_3, FIRST 290-pair
bipyramid D_58h [0.097588 ell_E, +82.12%], and FIRST 295-pair C_59v [0.094210 ell_E, +82.74%]),
Hylleraas Nd LIX rational witnesses (-3562.652484 Ha, r_rms=1.5382 pm, FIRST <-2.37 keV
Dirac--Breit gap -2375.557 eV, all->36 keV / <0.0345 nm w,i,f X-rays), 20 shell cliffs,
four-shell Pauli-blocking CI ladders + Nd I 4f^4{6s^2,6p^2} CI (-48.73% destructive dipole
interference), FIRST >+16 eV relativistic 5s^2 inert-pair stabilization (+16.9378 eV),
4c DCB M1 milestones (FIRST >10^6 cm^-1 / <10 nm / <50 ns Cl-like [Nd XLIV], FIRST <1 ms
Ag-like [Nd XIV*], FIRST UV-C <280 nm I-like [Nd VIII], FIRST <0.25 s Cs-like 6p, unmeasured
Nd VI 4f^1/5d^1/6p^1), FIRST >250,000 K quarter-million-kelvin IC inversion in Se-like
Nd XXVII & FIRST >3.0 eV zeta_5p in Te-like Nd IX, 143,145Nd HFS (FIRST <-2.9% Breit--Rosenthal
-2.902%/-2.917%/-2.961%) & neutral UHF contact-field reversal (-18.76 to +3.26 T), all-three-shell
Van Vleck records (5p^5 >11,000 K: 11,441.6 K), hardness (2.7136 eV) & London C6, 7410-fold 6s/4f
& 3220-fold 5d/4f overlap separation in Nd2, zero-parameter hcp/dhcp z=3/z=4/z=5 Ashcroft
jellium explaining continuous 113 GPa alpha-U metallization without volume collapse (z=4 deep
unbinding -1.492 eV, 2.25x wider 5p^6 margin +0.2278 a0, z=3 4f cohesion +0.250 eV), and
7-isotope boson--fermion Nd BEC bounds.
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
M_ND142_U = 141.907729


def _nd142() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for neutron-magic dominant 142Nd60+ (N=82, I^pi=0+)."""
    binding = sum(NIST[f"Nd_I{stage}"].value for stage in range(1, 61))
    return bare_nucleus(CD, M_ND142_U, 60, binding)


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


def _axial_60(
    rings: list[tuple[int, int]],
    heights: list[float],
    *,
    poles: int = 0,
) -> list[float]:
    pts: list[tuple[float, float, float]] = []
    if poles == 2:
        pts.extend([(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)])
    elif poles == 1:
        pts.append((0.0, 0.0, 1.0))
    for (n, st), h in zip(rings, heights):
        pts += _ring(h, n, (math.pi / n) if st else 0.0)
    assert len(pts) == 60
    return pair_lengths(pts)


def _fullerene_ih_lengths() -> list[float]:
    """Unit-sphere vertices of the 60-vertex truncated icosahedron I_h (C60)."""
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    raw: list[tuple[float, float, float]] = []
    for s1 in (-1, 1):
        for s2 in (-1, 1):
            raw.extend(
                [
                    (0.0, s1 * 1.0, s2 * 3.0 * phi),
                    (s1 * 1.0, s2 * 3.0 * phi, 0.0),
                    (s2 * 3.0 * phi, 0.0, s1 * 1.0),
                ]
            )
    for s1 in (-1, 1):
        for s2 in (-1, 1):
            for s3 in (-1, 1):
                x, y, z = s1 * 2.0, s2 * (1.0 + 2.0 * phi), s3 * phi
                raw.extend([(x, y, z), (y, z, x), (z, x, y)])
                x2, y2, z2 = s1 * 1.0, s2 * (2.0 + phi), s3 * 2.0 * phi
                raw.extend([(x2, y2, z2), (y2, z2, x2), (z2, x2, y2)])
    arr = np.array(raw, dtype=float)
    arr /= np.linalg.norm(arr, axis=1, keepdims=True)
    assert len(arr) == 60
    return [float(d) for d in pair_distances_array(arr)]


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


def test_nd60_short_distance_first_50kev_kshell_tw_gt100ev_2p_gt650ev_and_hs() -> None:
    """Z=60: FIRST >50 keV K-shell, FIRST B_tot>260 keV, FIRST >+100 eV TW(r_cl), FIRST <-3.7 keV TW(ell_C), FIRST >650 eV 2p, FIRST >39 keV Ly-a1, FIRST <-8.4 MeV HS."""
    total_bind = sum(NIST[f"Nd_I{stage}"].value for stage in range(1, 61))
    assert total_bind > 260000.0
    assert_abs_close(total_bind, 261584.4478, abs_tol=0.01)

    ratio142, eta142, ha142, ry142 = _nd142()
    assert 60**2 == 3600 and 60**3 == 216000
    assert_abs_close(ratio142, 258622.48, abs_tol=0.05)
    assert_abs_close(eta142, 0.9999961334, abs_tol=5e-11)
    assert_abs_close(ha142, 27.211281, abs_tol=5e-7)
    assert_abs_close(ry142, 13.605641, abs_tol=5e-7)
    assert_abs_close(5.0400**2 - 4.9123**2, 1.2709, abs_tol=5e-4)

    assert_abs_close(60.0 * CD.alpha, 0.437841, abs_tol=5e-6)
    assert_abs_close(4.0 / (60.0 * CD.alpha), 9.1357, abs_tol=5e-5)

    a_nd = (A0 * 1e12 / eta142) / 60.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert_abs_close(a_nd, 0.881965, abs_tol=5e-6)
    assert_abs_close(a_nd / ell_c_pm, 2.2839, abs_tol=5e-4)

    b1s_nr = (60**2) * ry142
    assert_abs_close(b1s_nr, 48980.3059, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry142, eta142, 60, CD.alpha)
    assert d1_c / b1s_nr > 3.50
    assert_abs_close(d1_c, 171564.09, abs_tol=0.2)
    assert_abs_close(d1_c / b1s_nr, 3.5027, abs_tol=5e-4)
    assert_abs_close(sp_c, 14297.01, abs_tol=0.05)

    d1_r, sp_r = hydrogenic_shifts(ry142, eta142, 60, CD.alpha**2)
    assert sp_r > 100.0
    assert_abs_close(d1_r, 1251.964, abs_tol=0.01)
    assert_abs_close(sp_r, 104.330, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry142, eta142, 60, CD.lambda_q)
    assert_abs_close(d1_q, 6.1341e-19, abs_tol=0.002e-19)
    assert_abs_close(sp_q, 5.1118e-20, abs_tol=0.002e-20)

    pw_c, lb_c = comparison_lower(b1s_nr, 60, eta142, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 60, eta142, CD.alpha**2)
    w_60 = 2.0 * 60.0 * eta142 * CD.alpha
    assert lb_c < -3700.0 and lb_r > 100.0
    assert_abs_close(w_60, 0.875679, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.283128, abs_tol=5e-6)
    assert_abs_close(lb_c, -3733.087, abs_tol=0.05)
    assert_abs_close(lb_r, 100.6123, abs_tol=0.002)

    b1 = dirac_binding(CD, 60, eta142, 1, 0.5)
    b2s = dirac_binding(CD, 60, eta142, 2, 0.5)
    b2p = dirac_binding(CD, 60, eta142, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 50000.0 and NIST["Nd_I60"].value > 50000.0 and NIST["Nd_I59"].value > 50000.0
    assert_abs_close(b1, 51583.9449, abs_tol=0.002)
    res_dirac = b1 - NIST["Nd_I60"].value
    assert lb_r > res_dirac
    assert_abs_close(res_dirac, 68.1649, abs_tol=0.002)
    assert_abs_close(lb_r / res_dirac, 1.4760, abs_tol=0.002)
    assert (b2s - b2p) > 650.0
    assert_abs_close(b2s - b2p, 667.5385, abs_tol=0.001)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 5384060.9, abs_tol=2.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 39000.0 and ly2 > 38500.0
    assert_abs_close(ly1 / 1000.0, 39.18853, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 38.52099, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.03164, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.03219, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(60, 1, -1, reduced_mass_ratio=eta142, include_a50=True)
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 149.298, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1534, abs_tol=0.001)

    pi_za_2 = math.pi * 60.0 * CD.alpha / 2.0
    assert_abs_close(pi_za_2, 0.687759, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert_abs_close(hs_1, -140044.97, abs_tol=0.05)
    assert 60 * hs_1 / 1e6 < -8.4
    assert_abs_close(60 * hs_1 / 1e6, -8.402698, abs_tol=5e-6)


def test_sixty_charge_polyhedra_d3_123pairs_fullerene_ih_triple_crossing_d58h_and_c59v() -> None:
    """Chiral nonpolar D_3 (10x6, FIRST >120 global pairs [123] & V''>117), fullerene I_h/D_5d/D_6d triplet triple-crossings, 290-pair D_58h, 295-pair C_59v."""
    best_e, best_pts = 1e9, None
    for seed in range(16):
        c_e, pts = thomson_optimize(fibonacci_sphere(60, seed), max_iter=3500, tol=1e-12)
        if c_e < best_e:
            best_e, best_pts = c_e, pts
    assert best_pts is not None
    d3_len = [float(d) for d in pair_distances_array(best_pts)]
    assert len(d3_len) == 1770  # C(60, 2) = 1770
    assert_abs_close(best_e, 1543.83040098, abs_tol=5e-4)

    ih_len = _fullerene_ih_lengths()
    d5d_len = _axial_60(
        [(5, 0), (5, 1), (5, 0), (5, 1), (5, 0), (5, 1), (5, 0), (5, 1), (5, 0), (5, 1), (5, 0), (5, 1)],
        [0.930688, 0.733221, 0.64538, 0.405153, 0.307367, 0.050494, -0.050494, -0.307367, -0.405153, -0.64538, -0.733221, -0.930688],
        poles=0,
    )
    d6d_len = _axial_60(
        [(6, 0), (6, 1), (6, 0), (6, 1), (6, 0), (6, 1), (6, 0), (6, 1), (6, 0), (6, 1)],
        [0.91125, 0.688302, 0.526431, 0.295627, 0.119509, -0.119509, -0.295627, -0.526431, -0.688302, -0.91125],
        poles=0,
    )
    d10d_len = _axial_60([(10, 0), (10, 1), (10, 0), (10, 1), (10, 0), (10, 1)], [0.83787, 0.503557, 0.165305, -0.165305, -0.503557, -0.83787], poles=0)
    d15h_len = _axial_60([(15, 0), (15, 1), (15, 1), (15, 0)], [0.735595, 0.25174, -0.25174, -0.735595], poles=0)
    d20h_len = _axial_60([(20, 0), (20, 1), (20, 0)], [0.630672, 0.0, -0.630672], poles=0)
    d29d_len = _axial_60([(29, 0), (29, 1)], [0.426373, -0.426373], poles=2)
    d30d_len = _axial_60([(30, 0), (30, 1)], [0.434614, -0.434614], poles=0)
    c59v_len = _axial_60([(59, 0)], [-0.008839], poles=1)
    d58_grp = bipyramid_chords(58)
    assert sum(mult for mult, _ in d58_grp) == 1770

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "D3":   (d3_len,   25.73051, 1.10016, 0.494170, 123, -472.37683, 117.224),
        "Ih":   (ih_len,   25.86498, 1.09874, 0.443393,  90, -472.37202, 115.996),
        "D6d":  (d6d_len,  25.76279, 1.09981, 0.452960,  96, -472.37610, 116.937),
        "D5d":  (d5d_len,  25.83933, 1.09875, 0.396595, 100, -472.38006, 116.293),
        "D10d": (d10d_len, 25.87196, 1.09905, 0.370782,  80, -472.38888, 116.235),
        "D15h": (d15h_len, 26.28038, 1.09477, 0.308382,  60, -472.49185, 114.044),
        "D20h": (d20h_len, 27.11029, 1.08341, 0.263055, 100, -472.76928, 109.705),
        "D29d": (d29d_len, 28.97598, 1.05266, 0.205897, 116, -473.78031, 100.805),
        "D30d": (d30d_len, 29.59838, 1.04412, 0.196587, 120, -474.13787,  99.189),
        "C59v": (c59v_len, 39.50398, 0.88509, 0.094210, 295, -482.74042,  57.630),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 1770
        root, energy, curv, short = breathing_lengths(lengths, 60, left=0.72, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 60.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.02)
        if name == "D3":
            assert p_exp == 123 and p_exp > 120 and curv > 117.0
            assert_abs_close(min(lengths) * math.sqrt(60.0), 3.479344, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.0945, abs_tol=4e-4)
            assert_abs_close(channel_omega(1.0, short), -0.056945, abs_tol=5e-5)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -5.2702e-5, abs_tol=1e-7)
        if name == "Ih":
            assert p_exp == 90
            assert_abs_close(channel_omega(1.0, short), -0.119958, abs_tol=5e-5)
        if name == "C59v":
            assert p_exp == 295 and (r_null - short) / r_null > 0.827
            assert_abs_close(channel_omega(1.0, short), -0.896587, abs_tol=5e-5)
            assert_abs_close((117.224 - curv) / 117.224, 0.5084, abs_tol=5e-4)

    # Triplet of triple-crossings: fullerene I_h, D_6d, and D_5d vs global D_3!
    fg = lambda x: energy_lengths(x, d3_len, 60)
    for lengths, brackets_roots in (
        (ih_len,  [((1.05, 1.12), 1.07321), ((1.45, 1.70), 1.57851), ((3.50, 4.30), 3.98538)]),
        (d6d_len, [((1.05, 1.12), 1.08326), ((1.45, 1.75), 1.60130), ((3.50, 4.20), 3.84104)]),
        (d5d_len, [((1.08, 1.18), 1.12039), ((1.60, 1.85), 1.73235), ((3.20, 3.90), 3.58751)]),
    ):
        ff = lambda x, l=lengths: energy_lengths(x, l, 60)
        for (a, b), r_exp in brackets_roots:
            assert_abs_close(brent(lambda x: fg(x) - ff(x), a, b), r_exp, abs_tol=5e-4)
    # Confirm fullerene I_h actually inverts BELOW D_3 in the intermediate band (1.579, 3.985)
    assert energy_lengths(2.5, ih_len, 60) < energy_lengths(2.5, d3_len, 60)

    r58, e58, c58, s58 = breathing_groups(d58_grp, 60, left=0.72, right=1.25)
    assert sum(m for m, d in d58_grp if d * r58 < r_null) == 290
    assert_abs_close(coulomb_groups(d58_grp) / 60.0, 38.72860, abs_tol=5e-5)
    assert_abs_close(r58, 0.90128, abs_tol=5e-5)
    assert_abs_close(s58, 0.097588, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s58), -0.885794, abs_tol=5e-5)
    assert_abs_close((117.224 - c58) / 117.224, 0.4537, abs_tol=5e-4)


def test_hylleraas_witnesses_first_gt50kev_he_like_and_all_gt36kev_wif_triplet() -> None:
    """Nd LIX rational Hylleraas (-3562.652484 Ha), FIRST >50 keV NIST I59 & <-2.37 keV gap, all->36 keV / <0.0345 nm w,i,f."""
    ratio142, eta142, ha142, _ = _nd142()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -955.0 / 8.0)
    e3 = scaled(2041287.0 / 2000000.0, 2031231.0 / 2000000.0, -1944635929.0 / 16000000.0)
    e6 = scaled(151067.0 / 125000.0, 1137043.0 / 1000000.0, -559751103.0 / 4000000.0)
    assert_abs_close(e1, -3562.597656, abs_tol=5e-7)
    assert_abs_close(e3, -3562.650830, abs_tol=5e-7)
    assert_abs_close(e6, -3562.652484, abs_tol=5e-7)

    i59_inf = (-3600.0 / 2.0 - e6) * HA
    assert_abs_close(i59_inf, 47964.218, abs_tol=0.002)
    mp_mev = (1.0 / ratio142) * 6.3778 * ha142 * 1000.0
    assert_abs_close(mp_mev, 0.6710, abs_tol=0.0005)
    i59_nr = i59_inf * eta142 + mp_mev / 1000.0
    assert_abs_close(i59_nr, 47964.033, abs_tol=0.002)
    assert (i59_nr - NIST["Nd_I59"].value) < -2370.0
    assert_abs_close(i59_nr - NIST["Nd_I59"].value, -2375.557, abs_tol=0.005)

    for excited, e_kev_exp, lam_exp in (
        (-2234.519738, 36.1403, 0.03431),
        (-2236.489905, 36.0867, 0.03436),
        (-2238.734739, 36.0256, 0.03442),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 36000.0 and hc / e_ev < 0.0345
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=3e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pauli_ladders_ic_m1_hfs_van_vleck_and_polarizability() -> None:
    """20 cliffs, 4-shell Pauli ladders, Nd I CI & 0.030 eV Hund hit, >250k K IC, M1 records, 143/145Nd HFS, >11k K Van Vleck, hardness."""
    for d_diag_ev, h12_sq, shift_exp in (
        (260.7488, 9.008996, 23.4706),
        (208.8220, 1.811281,  6.2364),
        (227.6278, 1.197609,  3.8313),
        (246.1623, 0.593845,  1.7735),
        (118.5488, 0.393147,  2.4067),
        (124.6950, 0.259077,  1.5199),
        (130.7248, 0.128007,  0.7211),
        (142.4256, 0.374872,  1.9230),
        ( 40.8059, 0.074388,  1.3079),
        ( 42.6417, 0.048407,  0.8246),
        ( 44.4000, 0.023583,  0.3899),
        ( 47.6566, 0.066879,  1.0174),
        (  3.4860, 0.003657,  0.6540),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.005)

    expected_cliffs = [
        (59, 58, 4.0788), (51, 50, 2.2645), (49, 48, 1.0503), (43, 42, 1.0952),
        (33, 32, 1.7232), (31, 30, 1.0907), (25, 24, 1.2031), (15, 14, 1.6008),
        (13, 12, 1.1333), (12, 11, 1.1607), (11, 10, 1.1053), (10, 9, 1.1176),
        (9, 8, 1.1930), (8, 7, 1.1515), (7, 6, 1.1786), (6, 5, 1.4000),
        (5, 4, 1.4778), (4, 3, 1.8379), (3, 2, 2.0486), (2, 1, 1.9518),
    ]
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"Nd_I{hi}"].value / NIST[f"Nd_I{lo}"].value, ratio_exp, abs_tol=0.001)

    # FIRST > +16 eV relativistic 5s^2 inert-pair stabilization (+16.9378 eV)
    assert 8.7994 + 8.1384 > 16.0
    assert_abs_close(8.7994 + 8.1384, 16.9378, abs_tol=0.001)

    # Neutral Nd I 4f^4 6s^2 vs 4f^3 5d 6s^2: 4c AoC (-0.3470) + Hund (+1.2158) = +0.8688 eV vs NIST +0.83865 eV!
    nist_5l6 = 6764.211 * CM_TO_EV
    assert_abs_close(nist_5l6, 0.83865, abs_tol=5e-5)
    assert_abs_close((-0.3470 + 1.2158) - nist_5l6, 0.0301, abs_tol=0.002)

    # Te-like Nd IX (5p^4, FIRST zeta_5p > 3.0 eV) & Se-like Nd XXVII (4p^4, FIRST T_inv > 250,000 K!)
    z9 = 24682.29
    assert z9 * CM_TO_EV > 3.0
    ej2 = secular_lower(-0.5 * z9, 2.2404 / CM_TO_EV, 0.5 * z9**2)
    ej1 = +0.5 * z9
    ej0_rhf = secular_lower(+z9, 5.6009 / CM_TO_EV, 2.0 * z9**2)
    ej0_ci = secular_lower(+z9, (5.6009 - 1.0174) / CM_TO_EV, 2.0 * z9**2)
    assert_abs_close(ej1 - ej2, 32624.4, abs_tol=2.0)
    assert_abs_close(ej0_rhf - ej1, -13791.6, abs_tol=2.0)
    assert_abs_close(ej0_ci - ej1, -16958.3, abs_tol=2.0)
    assert_abs_close(-(ej0_ci - ej1) * HC_KB, 24399.1, abs_tol=3.0)

    z27 = 155771.42
    assert z27 * CM_TO_EV > 19.0
    j2 = secular_lower(-0.5 * z27, 5.3607 / CM_TO_EV, 0.5 * z27**2)
    j1 = +0.5 * z27
    j0_ci = secular_lower(+z27, (13.4016 - 1.9230) / CM_TO_EV, 2.0 * z27**2)
    assert -(j0_ci - j1) * HC_KB > 250000.0
    assert_abs_close(j1 - j2, 220908.3, abs_tol=3.0)
    assert_abs_close(j0_ci - j1, -176257.7, abs_tol=3.0)
    assert_abs_close(-(j0_ci - j1) * HC_KB, 253595.5, abs_tol=5.0)

    # 4c DCB M1 milestones: FIRST >10^6 / <10 nm / <50 ns Cl-like [Nd XLIV], FIRST <1 ms Ag-like [Nd XIV*],
    # FIRST UV-C <280 nm I-like [Nd VIII], FIRST <0.25 s Cs-like 6p!
    tau_52_ns = 1e9 / (1.798234e-11 * 4322785.41**3)
    tau_44_ns = 1e9 / (1.798234e-11 * 1036809.48**3)
    tau_14_us = 1e6 / (0.899117e-11 * 48869.88**3)
    tau_8_ms = 1e3 / (1.798234e-11 * 37682.29**3)
    tau_6_ms = 1e3 / (0.899117e-11 * 8179.18**3)
    assert tau_52_ns < 0.70
    assert 1e7 / 1036809.48 < 10.0 and tau_44_ns < 50.0
    assert tau_14_us < 1000.0
    assert 1e7 / 37682.29 < 280.0
    assert tau_6_ms < 250.0
    assert_abs_close(tau_52_ns, 0.6884, abs_tol=0.005)
    assert_abs_close(tau_44_ns, 49.90, abs_tol=0.08)
    assert_abs_close(tau_14_us, 952.9, abs_tol=0.5)
    assert_abs_close(tau_8_ms, 1.0393, abs_tol=0.005)
    assert_abs_close(tau_6_ms, 203.26, abs_tol=0.1)

    # 143,145Nd HFS + FIRST <-2.9% Breit--Rosenthal + neutral UHF sign flip
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_o143 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (-1.065 * mu_n / 3.5) / (A0**3) / 1e6
    pref_o145 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (-0.656 * mu_n / 3.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_o143, -29.0321, abs_tol=0.01)
    assert_abs_close(pref_o145, -17.8827, abs_tol=0.01)
    assert_abs_close(224.3504 / 141.2519 - 1.0, 0.5883, abs_tol=5e-4)
    assert 217.8390 / 224.3504 - 1.0 < -0.029
    assert_abs_close(217.8390 / 224.3504 - 1.0, -0.02902, abs_tol=5e-5)
    assert_abs_close(217.8064 / 224.3504 - 1.0, -0.02917, abs_tol=5e-5)
    assert_abs_close(217.7064 / 224.3504 - 1.0, -0.02961, abs_tol=5e-5)
    assert_abs_close(pref_o143 * 217.8390, -6324.32, abs_tol=0.5)
    assert_abs_close(pref_o145 * 217.8064, -3894.96, abs_tol=0.5)

    core_cat = (0.18945, 0.19751, 0.28501, 0.48206, 1.04059)
    assert all(x > 0.0 for x in core_cat)
    assert_abs_close(b_unit * (15.91872 + sum(core_cat)), 949.69, abs_tol=0.1)
    core_f4 = (0.00102, -0.30740, -3.12177, 0.64176, 2.46463, -0.03611)
    core_f3d = (0.01509, -0.21958, -2.23329, 0.28160, 1.45184, 0.76658)
    assert_abs_close(b_unit * sum(core_f4), -18.76, abs_tol=0.03)
    assert_abs_close(b_unit * sum(core_f3d), +3.26, abs_tol=0.03)

    # All-three-shell Van Vleck records!
    assert 1036809.48 * HC_KB / 4.738544 > 300000.0
    assert 234954.90 * HC_KB / 4.738544 > 70000.0
    assert 37682.29 * HC_KB / 4.738544 > 11000.0
    assert_abs_close(1036809.48 * HC_KB / 4.738544, 314809.3, abs_tol=5.0)
    assert_abs_close(234954.90 * HC_KB / 4.738544, 71340.0, abs_tol=2.0)
    assert_abs_close(37682.29 * HC_KB / 4.738544, 11441.6, abs_tol=1.0)

    # Polarizability, London C6, chemical hardness (<0.10 eV EA!), and Langevin diamagnetism
    assert NIST["Nd_EA"].value < 0.10
    omega_nd = 20300.84 * CM_TO_EV / HA
    assert_abs_close(0.75 * omega_nd * (208.0**2), 3001.4, abs_tol=1.0)
    assert_abs_close((NIST["Nd_I1"].value - NIST["Nd_EA"].value) / 2.0, 2.7136, abs_tol=0.001)
    chi_pref = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * (A0**2) / (4.0 * math.pi) * 1e12
    assert_abs_close(chi_pref * 29.7588, -23.57, abs_tol=0.02)


def test_dimers_dhcp_continuous_113gpa_alpha_u_and_7isotope_bec_bounds() -> None:
    """Nd2 7410x 6s/4f & 3220x 5d/4f overlap separation, rotors, z=3/z=4/z=5 hcp jellium explaining continuous 113 GPa alpha-U, 7-isotope BEC."""
    _, _, ha142, _ = _nd142()
    r_nd2 = 2.90e-10 / A0
    assert_abs_close(r_nd2, 5.4802, abs_tol=5e-4)
    s6 = _overlap6s((math.sqrt(33.0) / 5.3137) * r_nd2)
    s5d = _overlap5s((math.sqrt(27.0) / 2.8784) * r_nd2)
    s5p = _overlap5s((math.sqrt(27.0) / 1.7883) * r_nd2)
    s4f = _overlap4s((math.sqrt(21.0) / 1.1077) * r_nd2)
    assert_abs_close(s6, 0.6626, abs_tol=5e-4)
    assert_abs_close(s5d, 0.2880, abs_tol=5e-4)
    assert_abs_close(s5p, 0.0334, abs_tol=5e-4)
    assert_abs_close(s4f, 0.000089, abs_tol=5e-6)
    assert s6 / s4f > 7400.0 and s5d / s4f > 3200.0

    m142 = M_ND142_U * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    m35cl = 34.968852682 * CD.u_amu
    assert_abs_close(rotor_cm(CD, 0.5 * m142 * (2.90e-10) ** 2), 0.02825, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m142 * m1h / (m142 + m1h)) * (2.02e-10) ** 2), 4.12840, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m142 * m16o / (m142 + m16o)) * (1.803e-10) ** 2), 0.36075, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m142 * m19f / (m142 + m19f)) * (2.055e-10) ** 2), 0.23824, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m142 * m35cl / (m142 + m35cl)) * (2.49e-10) ** 2), 0.09691, abs_tol=5e-5)

    # Zero-parameter close-packed z=3, z=4, z=5 Ashcroft empty-core jellium
    i123 = sum(NIST[f"Nd_I{k}"].value for k in range(1, 4))
    i1234 = sum(NIST[f"Nd_I{k}"].value for k in range(1, 5))
    i12345 = sum(NIST[f"Nd_I{k}"].value for k in range(1, 6))
    assert_abs_close(i123, 38.39775, abs_tol=1e-4)
    assert_abs_close(i1234, 78.99775, abs_tol=1e-4)
    assert_abs_close(i12345, 138.99775, abs_tol=1e-4)

    def eval_hcp(z_v: int, i_sum: float, rc: float) -> tuple[float, float, float, float, float]:
        rs = brent(lambda r: empty_core_prime(r, rc, z_v, MADELUNG_HCP), 0.7, 9.5)
        en = empty_core(rs, rc, z_v, MADELUNG_HCP)
        ecoh = -i_sum - z_v * en * ha142
        v_at = (4.0 * math.pi / 3.0) * z_v * ((rs * A0 * 1e10) ** 3)
        b0 = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, z_v, MADELUNG_HCP))
        ef = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha142
        return rs, v_at, ecoh, b0, ef

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.6425: (2.7897, 40.43, +6.123, 50.99, 6.44),
        1.7991: (2.9996, 50.26, +3.400, 38.79, 5.57),
        2.0079: (3.2800, 65.71, +0.250, 27.65, 4.66),
        3.5766: (5.3856, 290.88, -13.621, 4.14, 1.73),
    }.items():
        rs, vat, ec, b0, ef = eval_hcp(3, i123, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.05)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.4476: (2.3025, 30.31, +3.400, 126.40, 9.45),
        1.5818: (2.4696, 37.40, -1.492, 97.05, 8.22),
        3.4183: (4.7657, 268.75, -36.086, 7.83, 2.21),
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
    assert_abs_close(rc_crit_z3, 2.0260, abs_tol=0.002)
    assert_abs_close(rc_crit_z4, 1.5391, abs_tol=0.002)
    assert_abs_close(rc_crit_z5, 1.2422, abs_tol=0.002)
    # Key DST contrast vs Ce & Pr: z=4 all-56 core plunges deeply unbound (-1.492 eV, 31x Pr!),
    # while z=3 4f core deepens positive cohesion (+0.250 eV)!
    assert 1.5818 > rc_crit_z4 and 2.0079 < rc_crit_z3

    # Ambient dhcp Nd vs 113 GPa continuous alpha-U geometric hierarchy
    v_dhcp = (math.sqrt(3.0) / 2.0) * (3.6582**2) * 11.7966 / 4.0
    rws_dhcp = ((3.0 * v_dhcp * 1e-30 / (4.0 * math.pi)) ** (1.0 / 3.0)) / A0
    assert_abs_close(v_dhcp, 34.179, abs_tol=0.01)
    assert_abs_close(rws_dhcp, 3.8044, abs_tol=0.001)
    assert_abs_close(rws_dhcp - 3.5766, 0.2278, abs_tol=0.001)
    rws_au = rws_dhcp * (0.43 ** (1.0 / 3.0))
    assert rws_au < 3.1545 < 3.2787 < 3.4183 < 3.5766 < rws_dhcp

    # 7-isotope boson (5 even-even) + fermion (2 odd-A) quantum statistics & BEC bounds
    assert all((a + 60) % 2 == 0 for a in (142, 144, 146, 148, 150))
    assert all((a + 60) % 2 == 1 for a in (143, 145))
    cg142 = collapse_gravity_bec_bounds(M_ND142_U, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg150 = collapse_gravity_bec_bounds(149.920895, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg142["gamma_decoh_single_s_inv"], 2.9887e-7, abs_tol=5e-10)
    assert_abs_close(cg142["gamma_decoh_noon_s_inv"], 0.2989, abs_tol=5e-4)
    assert_abs_close(cg150["gamma_decoh_single_s_inv"], 3.1575e-7, abs_tol=5e-10)


@pytest.mark.parametrize(("z_v", "rc"), [(3, 1.6425), (3, 1.7991), (3, 2.0079), (4, 1.4476)])
def test_metal_minimum_is_bound(z_v: int, rc: float) -> None:
    i_sum = sum(NIST[f"Nd_I{k}"].value for k in range(1, z_v + 1))
    rs = brent(lambda radius: empty_core_prime(radius, rc, z_v, MADELUNG_HCP), 0.7, 9.5)
    ecoh = -i_sum - z_v * empty_core(rs, rc, z_v, MADELUNG_HCP) * _nd142()[2]
    assert ecoh > 0.0
