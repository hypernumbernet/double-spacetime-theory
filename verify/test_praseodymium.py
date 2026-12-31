"""Closed-form and numerical checks for papers/atoms/dst-059praseodymium.tex.

Recomputes the scale bounds (safe prime Z=59=2*29+1, 100% monoisotopic neutron-magic
141Pr [N=82, 140.907660 u, I^pi=5/2+, R_ch=4.8919 fm, mu_I=+4.2754 mu_N, Q=-0.0589 b],
100% composite-boson A+Z=200 with giant nuclear spin, Z^2=3481, FIRST Z^3>200,000
[205,379], Z*alpha=0.430544, 4/(Z*alpha)=9.2906, FIRST quarter-MeV total binding
B_tot>250 keV [251,060.20 eV], FIRST sub-0.90 pm hydrogenic Bohr radius
a_Pr58+=0.896914 pm=2.3227 ell_C, B_1s^nr=47,361.2333 eV, Dirac 1s_1/2=49,786.5952 eV
vs NIST 49,722.44 eV [residual +64.1552 eV, ell_E<0.1519 fm], ell_C shifts
163,128.1/13,594.0 eV, r_cl shifts 1190.403/99.200 eV, FIRST <-3.0 keV TW ell_C floor
[-3105.939 eV at w=0.861084], FIRST >+95 eV positive TW r_cl floor [+95.6743 eV = 1.4913x
residual], 1-loop+A50 Lamb shift +138.459 eV, FIRST >600 eV & >5e6 cm^-1 hydrogenic 2p
doublet [621.2847 eV = 5,010,999.0 cm^-1], FIRST all->37 keV Lyman-alpha pair
[37.80584/37.18455 keV, 0.03279/0.03334 nm], and Herbst--Salpeter floor -7.940344 MeV),
59-charge classical polyhedra (chiral polar C_2 [1+29x2, C_59=1490.77333528, FIRST >100
global negative-time pairs: 108 pairs at 0.498145 ell_E (+8.73%), Omega=-0.052321,
FIRST global V''>113: 113.398], safe-prime axial competitors D_19h, C_29v [+62.71%, 116
pairs], FIRST sub-0.10 ell_E bipyramid D_57h [0.099400 ell_E, +81.79%, 285 pairs, -45.53%
softening], and FIRST 290-pair C_58v [0.095880 ell_E, +82.43%, Omega=-0.891264, -51.18%
softening]), Hylleraas Pr LVIII rational witnesses (-3444.277727 Ha, r_rms=1.5645 pm,
FIRST <-2.2 keV Dirac--Breit gap -2209.736 eV, all->34.8 keV / <0.0357 nm w,i,f X-rays),
19 shell cliffs (including FIRST >2.0 lanthanide I3/I2=2.0340), four-shell Pauli-blocking
CI ladders + Pr I 4f^3{6s^2,6p^2} CI (-52.17% destructive dipole interference), FIRST
>+14 eV relativistic 5s^2 inert-pair stabilization (+14.7496 eV), 4c DCB M1 milestones
(FIRST >4e6 cm^-1 / <2.5 nm / <1 ns F-like [Pr LI], FIRST >1e6 cm^-1 / <10 nm Na- & Al-like,
FIRST UV-B <315 nm / <2 ms I-like [Pr VII], FIRST <0.5 s Cs-like 6p, 95.67% Pr V 4f,
92.23% 5d, 92.75% 6p), >226,000 K IC inversion in Se-like Pr XXVI & FIRST >2.5 eV zeta_5p
in Te-like Pr VIII, 141Pr4+ (6s) HFS (FIRST <-2.7% Breit--Rosenthal -2.744%, 95.1% of
Kaufman-Sugar optical 2.9 cm^-1) & neutral mirror UHF sign flip (-5.78 vs +5.65 T),
FIRST >9500 K 5p^5 Van Vleck peak (9694.3 K), hardness (2.6805 eV) & London C6, 4410-fold
6s/4f & 2003-fold 5d/4f overlap separation in Pr2, zero-parameter hcp/dhcp z=3/z=4/z=5
Ashcroft jellium explaining the delayed 20 GPa alpha-U volume collapse (z=4 ambient
unbinding flip E_coh=-0.048 eV, +74% wider 5p^6 margin, first positive z=3 4f cohesion
+0.179 eV), and 100% monoisotopic high-spin composite-boson 141Pr BEC bounds.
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
MADELUNG_HCP = 1.79167624
CM_TO_EV = CD.h_planck * CD.c_light * 100.0 / CD.e_charge
HC_KB = CD.h_planck * CD.c_light * 100.0 / CD.k_b
M_PR141_U = 140.907660


def _pr141() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for 100% monoisotopic neutron-magic 141Pr59+ (N=82, I^pi=5/2+)."""
    binding = sum(NIST[f"Pr_I{stage}"].value for stage in range(1, 60))
    return bare_nucleus(CD, M_PR141_U, 59, binding)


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


def _axial_59(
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
    assert len(pts) == 59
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


def test_pr59_short_distance_quarter_mev_sub090pm_tw_below_minus3kev_2p_gt600ev_and_hs() -> None:
    """Z=59: FIRST B_tot>250 keV, FIRST Z^3>200k, FIRST a<0.90 pm, FIRST TW(ell_C)<-3 keV & TW(r_cl)>+95 eV, FIRST 2p>600 eV / >5e6 cm^-1, FIRST all->37 keV Ly-a."""
    total_bind = sum(NIST[f"Pr_I{stage}"].value for stage in range(1, 60))
    assert total_bind > 250000.0
    assert_abs_close(total_bind, 251060.1959, abs_tol=0.01)

    ratio141, eta141, ha141, ry141 = _pr141()
    assert 59**2 == 3481 and 59**3 == 205379 and 59**3 > 200000
    assert_abs_close(ratio141, 256800.44, abs_tol=0.05)
    assert_abs_close(eta141, 0.9999961059, abs_tol=5e-11)
    assert_abs_close(ha141, 27.211280, abs_tol=5e-7)
    assert_abs_close(ry141, 13.605640, abs_tol=5e-7)

    assert_abs_close(59.0 * CD.alpha, 0.430544, abs_tol=5e-6)
    assert_abs_close(4.0 / (59.0 * CD.alpha), 9.2906, abs_tol=5e-5)

    a_pr = (A0 * 1e12 / eta141) / 59.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert a_pr < 0.90
    assert_abs_close(a_pr, 0.896914, abs_tol=5e-6)
    assert_abs_close(a_pr / ell_c_pm, 2.3227, abs_tol=5e-4)

    b1s_nr = (59**2) * ry141
    assert_abs_close(b1s_nr, 47361.2333, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry141, eta141, 59, CD.alpha)
    assert_abs_close(d1_c, 163128.05, abs_tol=0.2)
    assert_abs_close(d1_c / b1s_nr, 3.4443, abs_tol=5e-4)
    assert_abs_close(sp_c, 13594.00, abs_tol=0.05)

    d1_r, sp_r = hydrogenic_shifts(ry141, eta141, 59, CD.alpha**2)
    assert_abs_close(d1_r, 1190.403, abs_tol=0.01)
    assert_abs_close(sp_r, 99.200, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry141, eta141, 59, CD.lambda_q)
    assert_abs_close(d1_q, 5.8325e-19, abs_tol=0.002e-19)
    assert_abs_close(sp_q, 4.8604e-20, abs_tol=0.002e-20)

    pw_c, lb_c = comparison_lower(b1s_nr, 59, eta141, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 59, eta141, CD.alpha**2)
    w_59 = 2.0 * 59.0 * eta141 * CD.alpha
    assert lb_c < -3000.0 and lb_r > 95.0
    assert_abs_close(w_59, 0.861084, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.278409, abs_tol=5e-6)
    assert_abs_close(lb_c, -3105.939, abs_tol=0.05)
    assert_abs_close(lb_r, 95.6743, abs_tol=0.002)

    b1 = dirac_binding(CD, 59, eta141, 1, 0.5)
    b2s = dirac_binding(CD, 59, eta141, 2, 0.5)
    b2p = dirac_binding(CD, 59, eta141, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert_abs_close(b1, 49786.5952, abs_tol=0.002)
    res_dirac = b1 - NIST["Pr_I59"].value
    assert lb_r > res_dirac
    assert_abs_close(res_dirac, 64.1552, abs_tol=0.002)
    assert_abs_close(lb_r / res_dirac, 1.4913, abs_tol=0.002)
    assert (b2s - b2p) > 600.0 and (b2s - b2p) / CM_TO_EV > 5000000.0
    assert_abs_close(b2s - b2p, 621.2847, abs_tol=0.001)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 5010999.0, abs_tol=2.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 37000.0 and ly2 > 37000.0
    assert_abs_close(ly1 / 1000.0, 37.80584, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 37.18455, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.03279, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.03334, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(59, 1, -1, reduced_mass_ratio=eta141, include_a50=True)
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 138.459, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1519, abs_tol=0.001)

    pi_za_2 = math.pi * 59.0 * CD.alpha / 2.0
    assert_abs_close(pi_za_2, 0.676297, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert_abs_close(hs_1, -134582.10, abs_tol=0.05)
    assert_abs_close(59 * hs_1 / 1e6, -7.940344, abs_tol=5e-6)


def test_fifty_nine_charge_polyhedra_c2_108pairs_vpp_gt113_sub010_d57h_and_290pair_c58v() -> None:
    """Chiral polar C_2 (1+29x2, FIRST >100 global pairs [108] & V''>113), safe-prime D_19h/C_29v, FIRST sub-0.10 D_57h, FIRST 290-pair C_58v."""
    best_e, best_pts = 1e9, None
    for seed in range(16):
        c_e, pts = thomson_optimize(fibonacci_sphere(59, seed), max_iter=3500, tol=1e-12)
        if c_e < best_e:
            best_e, best_pts = c_e, pts
    assert best_pts is not None
    c2_len = [float(d) for d in pair_distances_array(best_pts)]
    assert len(c2_len) == 1711  # C(59, 2) = 1711
    assert_abs_close(best_e, 1490.77333528, abs_tol=5e-4)

    d3_len = _axial_59(
        [(3, 0), (6, 1), (6, 0), (6, 1), (6, 0), (3, 1), (6, 0), (6, 1), (6, 0), (6, 1), (3, 0)],
        [0.9360074, 0.5391191, 0.7643636, 0.108028, 0.413193, 0.1037939, -0.2133975, -0.3286752, -0.5909417, -0.7521457, -0.9267206],
        poles=2,
    )
    d19h_len = _axial_59([(19, 0), (19, 1), (19, 0)], [0.6168376, 0.0, -0.6168376], poles=2)
    c29v_len = _axial_59([(29, 0), (29, 1)], [0.4185418, -0.4437965], poles=1)
    c58v_len = _axial_59([(58, 0)], [-0.009026], poles=1)
    d57_grp = bipyramid_chords(57)
    assert sum(mult for mult, _ in d57_grp) == 1711

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "C2":   (c2_len,   25.26734, 1.10015, 0.498145, 108, -456.88545, 113.398),
        "D3":   (d3_len,   25.38929, 1.09906, 0.349151,  81, -456.89939, 112.613),
        "D19h": (d19h_len, 26.26757, 1.08734, 0.281732,  57, -457.12032, 107.329),
        "C29v": (c29v_len, 28.70480, 1.05019, 0.203502, 116, -458.33786,  96.998),
        "C58v": (c58v_len, 38.67985, 0.88554, 0.095880, 290, -466.73231,  55.365),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 1711
        root, energy, curv, short = breathing_lengths(lengths, 59, left=0.75, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 59.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.01)
        if name == "C2":
            assert p_exp == 108 and p_exp > 100 and curv > 113.0 and short < 0.50
            assert_abs_close(min(lengths) * math.sqrt(59.0), 3.478001, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.0873, abs_tol=4e-4)
            assert_abs_close(channel_omega(1.0, short), -0.052321, abs_tol=5e-5)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -4.1162e-5, abs_tol=1e-7)
        if name == "C29v":
            assert (r_null - short) / r_null > 0.62
            assert_abs_close(channel_omega(1.0, short), -0.566489, abs_tol=5e-5)
        if name == "C58v":
            assert p_exp == 290 and (r_null - short) / r_null > 0.82
            assert_abs_close(channel_omega(1.0, short), -0.891264, abs_tol=5e-5)
            assert_abs_close((113.398 - curv) / 113.398, 0.5118, abs_tol=5e-4)

    fg = lambda x: energy_lengths(x, c2_len, 59)
    for lengths, r_cross in (
        (d3_len, 3.02218),
        (d19h_len, 2.36832),
        (c29v_len, 1.64786),
        (c58v_len, 1.72600),
    ):
        ff = lambda x, l=lengths: energy_lengths(x, l, 59)
        assert_abs_close(brent(lambda x: fg(x) - ff(x), 1.40, 3.50), r_cross, abs_tol=5e-4)

    r57, e57, c57, s57 = breathing_groups(d57_grp, 59, left=0.75, right=1.25)
    assert sum(m for m, d in d57_grp if d * r57 < r_null) == 285
    assert s57 < 0.10
    assert_abs_close(coulomb_groups(d57_grp) / 59.0, 37.91003, abs_tol=5e-5)
    assert_abs_close(r57, 0.90220, abs_tol=5e-5)
    assert_abs_close(s57, 0.099400, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s57), -0.879966, abs_tol=5e-5)
    d5_r57 = 2.0 * math.sin(5.0 * math.pi / 57.0) * r57
    assert d5_r57 < r_null and channel_omega(1.0, d5_r57) < 0.0
    assert_abs_close(d5_r57, 0.490983, abs_tol=5e-5)
    assert_abs_close((113.398 - c57) / 113.398, 0.4553, abs_tol=5e-4)


def test_hylleraas_witnesses_first_minus2200ev_gap_and_all_gt34800_wif_triplet() -> None:
    """Pr LVIII rational Hylleraas (-3444.277727 Ha), FIRST <-2.2 keV Dirac-Breit gap, all->34.8 keV / <0.0357 nm w,i,f."""
    ratio141, eta141, ha141, _ = _pr141()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -939.0 / 8.0)
    e3 = scaled(2041287.0 / 2000000.0, 2031231.0 / 2000000.0, -1912056217.0 / 16000000.0)
    e6 = scaled(1201851.0 / 1000000.0, 226537.0 / 200000.0, -219118451.0 / 1600000.0)
    assert_abs_close(e1, -3444.222656, abs_tol=5e-7)
    assert_abs_close(e3, -3444.276138, abs_tol=5e-7)
    assert_abs_close(e6, -3444.277727, abs_tol=5e-7)

    i58_inf = (-3481.0 / 2.0 - e6) * HA
    assert_abs_close(i58_inf, 46362.154, abs_tol=0.002)
    mp_mev = (1.0 / ratio141) * 6.1850 * ha141 * 1000.0
    assert_abs_close(mp_mev, 0.6554, abs_tol=0.0005)
    i58_nr = i58_inf * eta141 + mp_mev / 1000.0
    assert i58_nr > 46300.0
    assert_abs_close(i58_nr, 46361.974, abs_tol=0.002)
    assert (i58_nr - NIST["Pr_I58"].value) < -2200.0
    assert_abs_close(i58_nr - NIST["Pr_I58"].value, -2209.736, abs_tol=0.005)

    for excited, e_kev_exp, lam_exp in (
        (-2160.439344, 34.9350, 0.03549),
        (-2162.375307, 34.8823, 0.03554),
        (-2164.582605, 34.8223, 0.03560),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 34800.0 and hc / e_ev < 0.0357
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=3e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pauli_ladders_ic_m1_hfs_van_vleck_and_polarizability() -> None:
    """19 cliffs, 4-shell Pauli ladders, Pr I CI interference, Pr VIII/XXVI IC, M1 milestones, 141Pr HFS, >9500 K Van Vleck, hardness."""
    for d_diag_ev, h12_sq, shift_exp in (
        (239.9899, 8.710759, 24.3960),
        (197.2881, 1.750452,  6.3645),
        (203.6394, 1.157660,  4.1258),
        (240.0750, 0.573735,  1.7567),
        (112.4168, 0.375831,  2.4233),
        (112.9970, 0.247581,  1.5997),
        (126.7667, 0.122086,  0.7091),
        (127.5362, 0.356815,  2.0390),
        ( 36.9729, 0.069057,  1.3348),
        ( 36.4505, 0.044815,  0.8887),
        ( 41.4480, 0.021656,  0.3833),
        ( 40.1441, 0.060782,  1.0914),
        (  3.1463, 0.003689,  0.7085),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.005)

    expected_cliffs = [
        (58, 57, 4.0831), (50, 49, 2.2707), (48, 47, 1.0517), (42, 41, 1.0972),
        (32, 31, 1.7258), (30, 29, 1.0934), (24, 23, 1.2112), (14, 13, 1.6128),
        (12, 11, 1.2099), (11, 10, 1.0946), (10, 9, 1.1298), (9, 8, 1.1696),
        (8, 7, 1.1546), (7, 6, 1.1829), (6, 5, 1.4253), (5, 4, 1.4758),
        (4, 3, 1.8027), (3, 2, 2.0340), (2, 1, 1.9434),
    ]
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"Pr_I{hi}"].value / NIST[f"Pr_I{lo}"].value, ratio_exp, abs_tol=0.001)
    assert NIST["Pr_I3"].value / NIST["Pr_I2"].value > 2.0

    # FIRST > +14 eV relativistic 5s^2 inert-pair stabilization (+14.7496 eV)
    assert 7.6827 + 7.0670 > 14.0
    assert_abs_close(7.6827 + 7.0670, 14.7496, abs_tol=0.001)

    # Te-like Pr VIII (5p^4, FIRST zeta_5p > 2.5 eV) & Se-like Pr XXVI (4p^4, T_inv > 226,000 K!)
    z8 = 20844.47
    assert z8 * CM_TO_EV > 2.5
    ej2 = secular_lower(-0.5 * z8, 2.1328 / CM_TO_EV, 0.5 * z8**2)
    ej1 = +0.5 * z8
    ej0_rhf = secular_lower(+z8, 5.3321 / CM_TO_EV, 2.0 * z8**2)
    ej0_ci = secular_lower(+z8, (5.3321 - 1.0914) / CM_TO_EV, 2.0 * z8**2)
    assert_abs_close(ej1 - ej2, 27231.8, abs_tol=2.0)
    assert_abs_close(ej0_rhf - ej1, -9989.2, abs_tol=2.0)
    assert_abs_close(ej0_ci - ej1, -13124.0, abs_tol=2.0)
    assert_abs_close(-(ej0_ci - ej1) * HC_KB, 18882.6, abs_tol=3.0)

    z26 = 141262.16
    assert z26 * CM_TO_EV > 17.5
    j2 = secular_lower(-0.5 * z26, 5.2166 / CM_TO_EV, 0.5 * z26**2)
    j1 = +0.5 * z26
    j0_ci = secular_lower(+z26, (13.0414 - 2.0390) / CM_TO_EV, 2.0 * z26**2)
    assert -(j0_ci - j1) * HC_KB > 226000.0
    assert_abs_close(j1 - j2, 199596.4, abs_tol=3.0)
    assert_abs_close(j0_ci - j1, -157123.3, abs_tol=3.0)
    assert_abs_close(-(j0_ci - j1) * HC_KB, 226065.4, abs_tol=5.0)

    # 4c DCB M1 milestones: FIRST >4e6 cm^-1 / <2.5 nm / <1 ns F-like [Pr LI], FIRST >1e6 / <10 nm Na/Al-like,
    # FIRST UV-B <315 nm / <2 ms I-like [Pr VII], FIRST <0.5 s Cs-like 6p, 95.67% Pr V 4f!
    tau_55_ns = 1e9 / (0.899117e-11 * 4297626.15**3)
    tau_51_ns = 1e9 / (1.798234e-11 * 4009208.69**3)
    tau_49_ns = 1e9 / (0.899117e-11 * 1044459.98**3)
    tau_43_ns = 1e9 / (1.798234e-11 * 957422.43**3)
    tau_25_us = 1e6 / (1.798234e-11 * 213331.95**3)
    tau_11_ms = 1e3 / (0.899117e-11 * 39163.42**3)
    tau_7_ms = 1e3 / (1.798234e-11 * 31927.81**3)
    tau_5_s = 1.0 / (0.899117e-11 * 6085.43**3)
    assert 1e7 / 4009208.69 < 2.5 and tau_51_ns < 1.0
    assert 1e7 / 1044459.98 < 10.0 and tau_49_ns < 100.0
    assert 1e7 / 31927.81 < 315.0 and tau_7_ms < 2.0
    assert tau_5_s < 0.5
    assert_abs_close(tau_55_ns, 1.401, abs_tol=0.01)
    assert_abs_close(tau_51_ns, 0.8629, abs_tol=0.005)
    assert_abs_close(tau_49_ns, 97.61, abs_tol=0.1)
    assert_abs_close(tau_43_ns, 63.36, abs_tol=0.1)
    assert_abs_close(tau_25_us, 5.728, abs_tol=0.02)
    assert_abs_close(tau_11_ms, 1.852, abs_tol=0.01)
    assert_abs_close(tau_7_ms, 1.709, abs_tol=0.01)
    assert_abs_close(tau_5_s, 0.4935, abs_tol=0.005)
    assert_abs_close(2896.34 / 3027.4, 0.9567, abs_tol=0.0005)
    assert_abs_close(3192.64 / 3461.5, 0.9223, abs_tol=0.0005)
    assert_abs_close(6085.43 / 6561.4, 0.9275, abs_tol=0.0005)

    # 100% monoisotopic 141Pr (I=5/2+, mu=+4.2754) HFS + FIRST <-2.7% Breit--Rosenthal + mirror neutral UHF flip
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_c141 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (4.2754 * mu_n / 2.5) / (A0**3) / 1e6
    pref_o141 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (4.2754 * mu_n / 2.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_c141, 1366.9488, abs_tol=0.05)
    assert_abs_close(pref_o141, 163.1675, abs_tol=0.02)
    core_cat = (0.15799, 0.16586, 0.24040, 0.41738, 0.93850)
    assert all(x > 0.0 for x in core_cat)
    rho_6s = 12.95519
    assert_abs_close(sum(core_cat) / rho_6s, 0.1482, abs_tol=5e-4)
    assert_abs_close(b_unit * (rho_6s + sum(core_cat)), 779.92, abs_tol=0.1)
    assert_abs_close(173.6083 / 110.7408 - 1.0, 0.5677, abs_tol=5e-4)
    assert 168.8442 / 173.6083 - 1.0 < -0.027
    assert_abs_close(168.8442 / 173.6083 - 1.0, -0.02744, abs_tol=5e-5)
    a6s_fin = pref_o141 * 168.8442
    dnu_cm = (3.0 * a6s_fin * 1e6) / (CD.c_light * 100.0)
    assert_abs_close(a6s_fin, 27549.89, abs_tol=0.5)
    assert_abs_close(dnu_cm, 2.7569, abs_tol=0.001)
    assert_abs_close(dnu_cm / 2.9, 0.9507, abs_tol=0.002)

    core_neut_f3 = (0.00335, -0.15421, -1.69125, 0.28021, 1.39744, 0.05427)
    core_neut_f2d = (0.00966, -0.03075, -0.42765, -0.00329, 0.27060, 0.28911)
    assert_abs_close(sum(core_neut_f3), -0.11019, abs_tol=1e-4)
    assert_abs_close(b_unit * sum(core_neut_f3), -5.78, abs_tol=0.02)
    assert_abs_close(sum(core_neut_f2d), +0.10768, abs_tol=1e-4)
    assert_abs_close(b_unit * sum(core_neut_f2d), +5.65, abs_tol=0.02)

    # Van Vleck peaks: FIRST >9500 K 5p^5 peak!
    assert 31927.81 * HC_KB / 4.738544 > 9500.0
    assert_abs_close(957422.43 * HC_KB / 4.738544, 290704.8, abs_tol=5.0)
    assert_abs_close(213331.95 * HC_KB / 4.738544, 64774.6, abs_tol=2.0)
    assert_abs_close(31927.81 * HC_KB / 4.738544, 9694.3, abs_tol=1.0)

    # Polarizability, London C6, chemical hardness, and Langevin diamagnetism
    omega_pr = 20190.06 * CM_TO_EV / HA
    assert_abs_close(0.75 * omega_pr * (216.0**2), 3219.0, abs_tol=1.0)
    assert_abs_close((NIST["Pr_I1"].value - NIST["Pr_EA"].value) / 2.0, 2.6805, abs_tol=0.001)
    chi_pref = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * (A0**2) / (4.0 * math.pi) * 1e12
    assert_abs_close(chi_pref * 32.5854, -25.81, abs_tol=0.02)


def test_dimers_dhcp_alpha_u_volume_collapse_delay_and_100pct_boson_bec_bounds() -> None:
    """Pr2 4410x 6s/4f & 2003x 5d/4f overlap separation, rotors, z=3/z=4/z=5 hcp jellium & 20 GPa alpha-U delay, 100% monoisotopic boson 141Pr BEC."""
    _, _, ha141, _ = _pr141()
    r_pr2 = 2.86e-10 / A0
    assert_abs_close(r_pr2, 5.4046, abs_tol=5e-4)
    s6 = _overlap6s((math.sqrt(33.0) / 5.3799) * r_pr2)
    s5d = _overlap5s((math.sqrt(27.0) / 2.9107) * r_pr2)
    s5p = _overlap5s((math.sqrt(27.0) / 1.8209) * r_pr2)
    s4f = _overlap4s((math.sqrt(21.0) / 1.1315) * r_pr2)
    assert_abs_close(s6, 0.6740, abs_tol=5e-4)
    assert_abs_close(s5d, 0.3061, abs_tol=5e-4)
    assert_abs_close(s5p, 0.0417, abs_tol=5e-4)
    assert_abs_close(s4f, 0.000153, abs_tol=5e-6)
    assert s6 / s4f > 4400.0 and s5d / s4f > 2000.0

    m141 = M_PR141_U * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    m35cl = 34.968852682 * CD.u_amu
    assert_abs_close(rotor_cm(CD, 0.5 * m141 * (2.86e-10) ** 2), 0.02925, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m141 * m1h / (m141 + m1h)) * (2.02e-10) ** 2), 4.12861, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m141 * m16o / (m141 + m16o)) * (1.801e-10) ** 2), 0.36181, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m141 * m19f / (m141 + m19f)) * (2.057e-10) ** 2), 0.23798, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m141 * m35cl / (m141 + m35cl)) * (2.50e-10) ** 2), 0.09627, abs_tol=5e-5)

    # Zero-parameter close-packed z=3, z=4, z=5 Ashcroft empty-core jellium
    i123 = sum(NIST[f"Pr_I{k}"].value for k in range(1, 4))
    i1234 = sum(NIST[f"Pr_I{k}"].value for k in range(1, 5))
    i12345 = sum(NIST[f"Pr_I{k}"].value for k in range(1, 6))
    assert_abs_close(i123, 37.7249, abs_tol=1e-4)
    assert_abs_close(i1234, 76.7059, abs_tol=1e-4)
    assert_abs_close(i12345, 134.2359, abs_tol=1e-4)

    def eval_hcp(z_v: int, i_sum: float, rc: float) -> tuple[float, float, float, float, float]:
        rs = brent(lambda r: empty_core_prime(r, rc, z_v, MADELUNG_HCP), 0.8, 9.0)
        en = empty_core(rs, rc, z_v, MADELUNG_HCP)
        ecoh = -i_sum - z_v * en * ha141
        v_at = (4.0 * math.pi / 3.0) * z_v * ((rs * A0 * 1e10) ** 3)
        b0 = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, z_v, MADELUNG_HCP))
        ef = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha141
        return rs, v_at, ecoh, b0, ef

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.6690: (2.8252, 41.99, +6.310, 48.62, 6.28),
        1.8221: (3.0305, 51.83, +3.700, 37.31, 5.46),
        2.0623: (3.3531, 70.20, +0.179, 25.43, 4.46),
        3.6418: (5.4728, 305.24, -13.308, 3.89, 1.67),
    }.items():
        rs, vat, ec, b0, ef = eval_hcp(3, i123, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.05)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.5003: (2.3681, 32.97, +3.700, 113.72, 8.94),
        1.6068: (2.5008, 38.83, -0.048, 92.56, 8.01),
        3.4757: (4.8374, 281.05, -34.378, 7.39, 2.14),
    }.items():
        rs, vat, ec, b0, ef = eval_hcp(4, i1234, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.08)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    rc_crit_z3 = brent(lambda rc: eval_hcp(3, i123, rc)[2], 1.5, 4.0)
    rc_crit_z4 = brent(lambda rc: eval_hcp(4, i1234, rc)[2], 1.0, 3.5)
    rc_crit_z5 = brent(lambda rc: eval_hcp(5, i12345, rc)[2], 0.8, 3.0)
    assert_abs_close(rc_crit_z3, 2.0758, abs_tol=0.002)
    assert_abs_close(rc_crit_z4, 1.6054, abs_tol=0.002)
    assert_abs_close(rc_crit_z5, 1.3085, abs_tol=0.002)
    # Key DST contrast vs Ce: z=4 all-55 core flips strictly UNBOUND (rc > rc_crit_z4),
    # while z=3 4f core flips strictly BOUND (rc_4f < rc_crit_z3)!
    assert 1.6068 > rc_crit_z4 and 2.0623 < rc_crit_z3

    # Ambient dhcp Pr-I vs 20 GPa Pr-III / alpha-U Pr-IV geometric hierarchy
    v_dhcp = (math.sqrt(3.0) / 2.0) * (3.6721**2) * 11.8326 / 4.0
    rws_dhcp = ((3.0 * v_dhcp * 1e-30 / (4.0 * math.pi)) ** (1.0 / 3.0)) / A0
    assert_abs_close(v_dhcp, 34.545, abs_tol=0.01)
    assert_abs_close(rws_dhcp, 3.8179, abs_tol=0.001)
    assert_abs_close(rws_dhcp - 3.6418, 0.1762, abs_tol=0.001)
    rws_pr3 = rws_dhcp * (0.62 ** (1.0 / 3.0))
    rws_pr4 = rws_dhcp * (0.56 ** (1.0 / 3.0))
    assert rws_pr4 < rws_pr3 < 3.3314 < 3.4757 < 3.6418 < rws_dhcp

    # 100% monoisotopic composite-boson 141Pr: A + Z = 141 + 59 = 200 (even!)
    assert (141 + 59) % 2 == 0
    cg = collapse_gravity_bec_bounds(M_PR141_U, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg["gamma_decoh_single_s_inv"], 2.9677e-7, abs_tol=5e-10)
    assert_abs_close(cg["gamma_decoh_noon_s_inv"], 0.2968, abs_tol=5e-4)


@pytest.mark.parametrize(("z_v", "rc"), [(3, 1.6690), (3, 1.8221), (3, 2.0623), (4, 1.5003)])
def test_metal_minimum_is_bound(z_v: int, rc: float) -> None:
    i_sum = sum(NIST[f"Pr_I{k}"].value for k in range(1, z_v + 1))
    rs = brent(lambda radius: empty_core_prime(radius, rc, z_v, MADELUNG_HCP), 0.8, 9.0)
    ecoh = -i_sum - z_v * empty_core(rs, rc, z_v, MADELUNG_HCP) * _pr141()[2]
    assert ecoh > 0.0
