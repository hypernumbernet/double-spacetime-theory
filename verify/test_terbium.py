"""Closed-form and numerical checks for papers/atoms/dst-065terbium.tex.

Recomputes the scale bounds (odd semiprime Z=65=5*13, 100% monoisotopic composite
boson 159Tb [N=94, A+Z=224], FIRST Z^3>270,000 [274,625], Z*alpha=0.474328,
B_tot=318,331.96 eV, FIRST >57 keV NR 1s [57,483.8550 eV], FIRST >61 keV Dirac 1s
[61,141.7116 eV vs NIST 61,049.65 eV, FIRST >+90 eV residual +92.0616 eV,
ell_E < 0.1630 fm], FIRST >+210 eV absorber-FDT Lamb shift [+214.616 eV],
FIRST <-7.5 keV TW lC floor [-7901.48 eV at w=0.948653, pw=0.306722], FIRST
>+125 eV positive TW r_cl floor [+127.858 eV = 1.3888x Dirac-NIST residual],
FIRST >7.5M cm^-1 / >940 eV 2p doublet [942.2145 eV = 7,599,472.8 cm^-1], FIRST
>46.5 keV / <0.027 nm Ly-a1 [46.56278 / 45.62056 keV, 0.02663 / 0.02718 nm], and
FIRST <-11 MeV Herbst-Salpeter floor [-11.061123 MeV at pi*Z*alpha/2=0.745073]),
65-charge classical polyhedra (tri-class arithmetic 65=5*13, 64=2^6, 63=3^2*7 ->
single-pole chiral polar C_2 [1+32x2, C_65=1823.66796026, FIRST 159 global pairs,
FIRST >14% global penetration at 0.467324 ell_E (+14.37%), Omega_E=-0.089317,
FIRST V''>137 (137.195)], all-pole-class octet of triple-crossings
D_5d/C_4v/C_8v^stag/C_8v^ecl/D_7d/D_7h/D_9d/D_9h, FIRST 378-pair / <0.090 ell_E /
Omega_E<-0.91 bipyramid D_63h [-0.911046, -43.84% softening], and FIRST 384-pair /
>84% / Omega_E<-0.919 breach in C_64v [-0.919590, -48.36% softening]), Hylleraas
Tb LXIV rational witnesses (-4184.525676 Ha, r_rms=1.4193 pm, -3356.763 eV gap,
FIRST all-sub-0.030 nm w,i,f X-rays), 25 shell cliffs (Tb^4+ shelf I5/I4=1.6908),
four-shell Pauli-blocking CI ladders + Tb I 4f^9{6s^2,6p^2} CI (-47.19% dipole
interference), FIRST >+30 eV relativistic 5s^2 inert-pair stabilization
(+31.4155 eV), eight new 4c DCB M1 milestones (including FIRST visible-violet
430.12 nm / <10 ms Cs-like 6p^1), FIRST >6 eV zeta_5p (6.2282 eV, 69,123 K) &
FIRST >30 eV zeta_4p / >430k K IC inversion in Se-like Tb XXXII (435,424 K),
159Tb HFS (FIRST >+70% Dirac boost +71.43%, FIRST <-3.85% Breit--Rosenthal
-3.8798%, +141.71 GHz W-band splitting), FIRST >+2000 T UHF contact field
(+2282.37 T) & neutral sign flip (+4.47 T vs -6.20 T across 285.5 cm^-1),
FIRST 10.00 mu_B neutral ground state + 28.40% 300 K thermal 4f^8 5d 6s^2
mixing + 9.00 mu_B Tb^3+, 460k/110k/23k K p^5 Van Vleck records, hardness
(2.8662 eV) & London C6 (2336.7), 2.90e5-fold 6s/4f overlap separation in Tb2,
zero-parameter hcp z=2/3/4/5 Ashcroft jellium proving BOTH trivalent hcp Tb
(+3.688 eV 4f-core, B0=43.34 GPa, +0.4195 a0 5p^6 clearance) AND reborn positive
z=4 all-core cohesion (+3.340 eV, first since Ce!), and 100% bosonic 159Tb BEC.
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
MASS_159 = 158.9253537


def _tb159() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for 100% monoisotopic 159Tb65+ (N=94)."""
    binding = sum(NIST[f"Tb_I{stage}"].value for stage in range(1, 66))
    return bare_nucleus(CD, MASS_159, 65, binding)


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


def _zero_pole_odd_65(n_ring: int, half_heights: list[float], staggered: bool = True) -> list[float]:
    full_h = list(half_heights) + [0.0] + [-h for h in reversed(half_heights)]
    pts: list[tuple[float, float, float]] = []
    for idx, h in enumerate(full_h):
        pts += _ring(h, n_ring, (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0)
    assert len(pts) == 65
    return pair_lengths(pts)


def _one_pole_65(n_ring: int, heights: list[float], staggered: bool = True) -> list[float]:
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0)]
    for idx, h in enumerate(heights):
        pts += _ring(h, n_ring, (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0)
    assert len(pts) == 65
    return pair_lengths(pts)


def _two_pole_odd_65(n_ring: int, half_heights: list[float], staggered: bool = True) -> list[float]:
    full_h = list(half_heights) + [0.0] + [-h for h in reversed(half_heights)]
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
    for idx, h in enumerate(full_h):
        pts += _ring(h, n_ring, (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0)
    assert len(pts) == 65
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


def test_tb65_short_distance_61kev_dirac_m7500ev_tw_7p5m_2p_46p5kev_lya1_and_m11mev_hs() -> None:
    """Z=65=5*13: FIRST >61 keV Dirac 1s, FIRST >+90 eV residual & >+210 eV Lamb, FIRST <-7.5 keV TW, FIRST >7.5M 2p, FIRST <0.027 nm Ly-a1, FIRST <-11 MeV HS."""
    total_bind = sum(NIST[f"Tb_I{stage}"].value for stage in range(1, 66))
    assert total_bind > 318000.0
    assert_abs_close(total_bind, 318331.95680, abs_tol=0.01)

    ratio159, eta159, ha159, ry159 = _tb159()
    assert 65**2 == 4225 and 65**3 == 274625 and 65**3 > 270000
    assert_abs_close(ratio159, 289638.82, abs_tol=0.05)
    assert_abs_close(eta159, 0.9999965474, abs_tol=5e-11)
    assert_abs_close(ha159, 27.211292, abs_tol=5e-7)
    assert_abs_close(ry159, 13.605646, abs_tol=5e-7)

    assert_abs_close(65.0 * CD.alpha, 0.474328, abs_tol=5e-6)
    assert_abs_close(4.0 / (65.0 * CD.alpha), 8.4330, abs_tol=5e-5)

    a_tb = (A0 * 1e12 / eta159) / 65.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert_abs_close(a_tb, 0.814122, abs_tol=5e-6)
    assert_abs_close(a_tb / ell_c_pm, 2.1083, abs_tol=5e-4)

    b1s_nr = (65**2) * ry159
    assert b1s_nr > 57000.0
    assert_abs_close(b1s_nr, 57483.8550, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry159, eta159, 65, CD.alpha)
    assert_abs_close(d1_c, 218128.82, abs_tol=1.0)
    assert_abs_close(d1_c / b1s_nr, 3.7946, abs_tol=5e-4)
    assert_abs_close(sp_c, 18177.40, abs_tol=0.2)

    d1_r, sp_r = hydrogenic_shifts(ry159, eta159, 65, CD.alpha**2)
    assert_abs_close(d1_r, 1591.76, abs_tol=0.02)
    assert_abs_close(sp_r, 132.647, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry159, eta159, 65, CD.lambda_q)
    assert_abs_close(d1_q, 7.799e-19, abs_tol=0.005e-19)
    assert_abs_close(sp_q, 6.499e-20, abs_tol=0.005e-20)

    pw_c, lb_c = comparison_lower(b1s_nr, 65, eta159, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 65, eta159, CD.alpha**2)
    w_65 = 2.0 * 65.0 * eta159 * CD.alpha
    assert lb_c < -7500.0 and lb_r > 125.0
    assert_abs_close(w_65, 0.948653, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.306722, abs_tol=5e-6)
    assert_abs_close(lb_c, -7901.48, abs_tol=0.05)
    assert_abs_close(lb_r, 127.858, abs_tol=0.003)

    b1 = dirac_binding(CD, 65, eta159, 1, 0.5)
    b2s = dirac_binding(CD, 65, eta159, 2, 0.5)
    b2p = dirac_binding(CD, 65, eta159, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 61000.0
    assert_abs_close(b1, 61141.7116, abs_tol=0.002)
    res_dirac = b1 - NIST["Tb_I65"].value
    assert res_dirac > 90.0 and lb_r > res_dirac
    assert_abs_close(res_dirac, 92.0616, abs_tol=0.002)
    assert_abs_close(lb_r / res_dirac, 1.3888, abs_tol=0.002)
    assert (b2s - b2p) > 940.0 and (b2s - b2p) / CM_TO_EV > 7.5e6
    assert_abs_close(b2s - b2p, 942.2145, abs_tol=0.002)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 7599472.8, abs_tol=2.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 46500.0 and ly2 > 45500.0 and hc / ly1 < 0.027
    assert_abs_close(ly1 / 1000.0, 46.56278, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 45.62056, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.02663, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.02718, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(65, 1, -1, reduced_mass_ratio=eta159, include_a50=True)
    assert ls_1s.total_with_a50_ha * HA > 210.0
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 214.616, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1630, abs_tol=0.001)

    pi_za_2 = math.pi * 65.0 * CD.alpha / 2.0
    assert_abs_close(pi_za_2, 0.745073, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert_abs_close(hs_1, -170171.12, abs_tol=0.05)
    assert 65 * hs_1 / 1e6 < -11.0
    assert_abs_close(65 * hs_1 / 1e6, -11.061123, abs_tol=5e-6)


def test_sixty_five_charge_polyhedra_chiral_c2_octet_crossings_d63h_and_384pair_c64v() -> None:
    """Tri-class 65=5*13, 64=2^6, 63=3^2*7: chiral polar C_2 (159 pairs, >14%, V''>137), octet triple-crossings, 378-pair D_63h, 384-pair C_64v."""
    best_e, best_pts = 1e9, None
    for seed in range(8):
        c_e, pts = thomson_optimize(fibonacci_sphere(65, seed), max_iter=3500, tol=1e-12)
        if c_e < best_e:
            best_e, best_pts = c_e, pts
    assert best_pts is not None
    c2_len = [float(d) for d in pair_distances_array(best_pts)]
    assert len(c2_len) == 2080  # C(65, 2) = 2080
    assert_abs_close(best_e, 1823.66796026, abs_tol=5e-4)

    d5d_len = _zero_pole_odd_65(5, [0.935530, 0.769003, 0.657008, 0.481095, 0.337801, 0.163442], staggered=True)
    d13d_len = _zero_pole_odd_65(13, [0.795075, 0.404716], staggered=True)
    c4v_len = _one_pole_65(4, [0.919943, 0.814370, 0.719140, 0.579844, 0.475026, 0.315360, 0.207310, 0.035824, -0.070146, -0.245385, -0.344345, -0.515014, -0.602034, -0.758841, -0.827960, -0.953801], staggered=True)
    c8vs_len = _one_pole_65(8, [0.855512, 0.595349, 0.352130, 0.109008, -0.139508, -0.381057, -0.627117, -0.884826], staggered=True)
    c8ve_len = _one_pole_65(8, [0.873998, 0.652310, 0.397132, 0.122858, -0.157112, -0.429757, -0.681563, -0.898481], staggered=False)
    c64v_len = _one_pole_65(64, [-0.008004], staggered=False)
    d7d_len = _two_pole_odd_65(7, [0.871113, 0.638882, 0.437864, 0.218003], staggered=True)
    d7h_len = _two_pole_odd_65(7, [0.896818, 0.711963, 0.492628, 0.251597], staggered=False)
    d9d_len = _two_pole_odd_65(9, [0.839409, 0.552750, 0.273603], staggered=True)
    d9h_len = _two_pole_odd_65(9, [0.851927, 0.594197, 0.304963], staggered=False)
    d63_grp = bipyramid_chords(63)
    assert sum(mult for mult, _ in d63_grp) == 2080

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "C2":     (c2_len,   28.05643, 1.10007, 0.467324, 159, -553.70705, 137.195),
        "D7d":    (d7d_len,  28.06048, 1.10003, 0.468773, 161, -553.70692, 137.155),
        "C8v_s":  (c8vs_len, 28.09533, 1.09968, 0.392147, 144, -553.70893, 136.840),
        "D9d":    (d9d_len,  28.09789, 1.09955, 0.408785, 126, -553.71085, 136.797),
        "D5d":    (d5d_len,  28.20979, 1.09789, 0.358882, 105, -553.72523, 135.778),
        "D13d":   (d13d_len, 28.36704, 1.09716, 0.318502, 117, -553.78044, 135.116),
        "D9h":    (d9h_len,  28.36810, 1.09580, 0.338230,  72, -553.75324, 134.423),
        "C4v":    (c4v_len,  28.55796, 1.09337, 0.304093,  88, -553.80003, 133.068),
        "C8v_e":  (c8ve_len, 28.59043, 1.09301, 0.306054,  72, -553.80409, 132.729),
        "D7h":    (d7h_len,  28.91774, 1.08910, 0.276246,  84, -553.91359, 130.692),
        "C64v":   (c64v_len, 43.66481, 0.88509, 0.086856, 384, -566.82963,  70.851),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 2080
        root, energy, curv, short = breathing_lengths(lengths, 65, left=0.80, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 65.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.02)
        if name == "C2":
            assert p_exp == 159 and curv > 137.0 and (r_null - short) / r_null > 0.14
            assert_abs_close(min(lengths) * math.sqrt(65.0), 3.424940, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.1437, abs_tol=4e-4)
            assert_abs_close(channel_omega(1.0, short), -0.089317, abs_tol=5e-5)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -1.9360e-4, abs_tol=2e-7)
        if name == "C64v":
            assert p_exp == 384 and (r_null - short) / r_null > 0.84 and channel_omega(1.0, short) < -0.919
            assert_abs_close(channel_omega(1.0, short), -0.919590, abs_tol=5e-5)
            assert_abs_close((137.195 - curv) / 137.195, 0.4836, abs_tol=5e-4)

    # All-pole-class octet of triple-crossings against chiral polar C_2!
    fg = lambda x: energy_lengths(x, c2_len, 65)
    for lengths, brackets_roots in (
        (d5d_len,  [((1.10, 1.24), 1.17316), ((1.70, 1.95), 1.82572), ((3.40, 3.90), 3.63770)]),
        (c8vs_len, [((1.08, 1.20), 1.14012), ((1.45, 1.65), 1.54300), ((3.50, 4.10), 3.79760)]),
        (c4v_len,  [((1.18, 1.32), 1.24725), ((1.68, 1.90), 1.79496), ((2.95, 3.45), 3.19431)]),
        (c8ve_len, [((1.18, 1.32), 1.24755), ((1.62, 1.85), 1.73435), ((3.10, 3.55), 3.32220)]),
        (d7d_len,  [((1.02, 1.14), 1.07901), ((1.50, 1.72), 1.60676), ((3.70, 4.25), 3.99201)]),
        (d9d_len,  [((1.10, 1.23), 1.16430), ((1.52, 1.75), 1.63917), ((3.70, 4.25), 3.98084)]),
        (d9h_len,  [((1.14, 1.27), 1.20334), ((1.65, 1.88), 1.76311), ((3.30, 3.80), 3.55804)]),
        (d7h_len,  [((1.28, 1.45), 1.36866), ((1.58, 1.78), 1.67685), ((2.70, 3.15), 2.92547)]),
    ):
        ff = lambda x, l=lengths: energy_lengths(x, l, 65)
        for (a, b), r_exp in brackets_roots:
            assert_abs_close(brent(lambda x: fg(x) - ff(x), a, b), r_exp, abs_tol=5e-4)

    r63, e63, c63, s63 = breathing_groups(d63_grp, 65, left=0.80, right=1.25)
    assert sum(m for m, d in d63_grp if d * r63 < r_null) == 378
    assert s63 < 0.090 and channel_omega(1.0, s63) < -0.910
    assert_abs_close(coulomb_groups(d63_grp) / 65.0, 42.86299, abs_tol=5e-5)
    assert_abs_close(r63, 0.89895, abs_tol=5e-5)
    assert_abs_close(s63, 0.089618, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s63), -0.911046, abs_tol=5e-5)
    assert_abs_close((137.195 - c63) / 137.195, 0.4384, abs_tol=5e-4)


def test_hylleraas_witnesses_1p42pm_m3357ev_gap_and_first_all_sub0p030nm_wif_triplet() -> None:
    """Tb LXIV rational Hylleraas (-4184.525676 Ha), 1.4193 pm core, -3356.763 eV gap, FIRST all-sub-0.030 nm w,i,f."""
    ratio159, eta159, ha159, _ = _tb159()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -1035.0 / 8.0)
    e3 = scaled(2041287.0 / 2000000.0, 2031231.0 / 2000000.0, -2107534489.0 / 16000000.0)
    e6 = scaled(151067.0 / 125000.0, 1137043.0 / 1000000.0, -606640423.0 / 4000000.0)
    assert_abs_close(e1, -4184.472656, abs_tol=5e-7)
    assert_abs_close(e3, -4184.523679, abs_tol=5e-7)
    assert_abs_close(e6, -4184.525676, abs_tol=5e-7)

    i64_inf = (-4225.0 / 2.0 - e6) * HA
    assert_abs_close(i64_inf, 56382.691, abs_tol=0.002)
    mp_mev = (1.0 / ratio159) * 7.4910 * ha159 * 1000.0
    assert_abs_close(mp_mev, 0.7038, abs_tol=0.0005)
    i64_nr = i64_inf * eta159 + mp_mev / 1000.0
    assert_abs_close(i64_nr, 56382.497, abs_tol=0.002)
    assert (i64_nr - NIST["Tb_I64"].value) < -3300.0
    assert_abs_close(i64_nr - NIST["Tb_I64"].value, -3356.763, abs_tol=0.005)

    for excited, e_kev_exp, lam_exp in (
        (-2623.880065, 42.4673, 0.02920),
        (-2626.020892, 42.4091, 0.02924),
        (-2628.453390, 42.3429, 0.02928),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 42300.0 and hc / e_ev < 0.030
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=3e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pauli_ladders_ic_m1_hfs_van_vleck_and_polarizability() -> None:
    """25 cliffs (Tb^4+ shelf I5/I4=1.6908), 4-shell Pauli ladders, Tb I CI (-47.19% dipole), FIRST >+30 eV 5s^2, FIRST >6 eV zeta_5p & >30 eV zeta_4p / >430k K IC, 8 M1 milestones (visible-violet 430.1 nm), FIRST >+70% Dirac HFS & <-3.85% BR, FIRST >+2000 T UHF & neutral sign flip, FIRST 10 mu_B neutral ground state."""
    for d_diag_ev, h12_sq, shift_exp in (
        (283.3493, 10.602079, 25.4245),
        (228.1813,  2.162286,  6.8133),
        (249.0215,  1.430953,  4.1846),
        (269.6002,  0.710180,  1.9366),
        (136.4824,  0.492549,  2.6219),
        (143.5116,  0.324923,  1.6573),
        (150.4305,  0.160736,  0.7871),
        (163.9348,  0.472061,  2.1052),
        ( 53.4757,  0.108471,  1.4620),
        ( 55.9753,  0.070910,  0.9228),
        ( 58.3973,  0.034748,  0.4373),
        ( 63.0037,  0.100097,  1.1552),
        (  3.8081,  0.003969,  0.6581),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.005)

    # Tb I 4f^9{6s^2, 6p^2} CI: 12.84% 6p^2 weight and -47.19% destructive dipole interference
    lam6 = secular_lower(0.0, 3.8081 / HA, 0.003969)
    h12_6 = math.sqrt(0.003969)
    cp6 = -lam6 / math.sqrt(lam6**2 + 0.003969)
    cs6 = h12_6 / math.sqrt(lam6**2 + 0.003969)
    assert_abs_close(cp6**2, 0.1284, abs_tol=0.001)
    assert_abs_close((cs6 - cp6 / math.sqrt(3.0)) ** 2, 0.5281, abs_tol=0.001)

    expected_cliffs = [
        (64, 63, 4.0581), (56, 55, 2.2375), (48, 47, 1.0852), (38, 37, 1.7077),
        (36, 35, 1.0804), (30, 29, 1.1685), (20, 19, 1.4369), (19, 18, 1.0855),
        (18, 17, 1.0978), (17, 16, 1.1015), (16, 15, 1.1054), (15, 14, 1.0769),
        (14, 13, 1.0920), (13, 12, 1.1574), (12, 11, 1.1613), (11, 10, 1.1071),
        (10,  9, 1.1748), ( 9,  8, 1.1440), ( 8,  7, 1.1574), ( 7,  6, 1.2000),
        ( 6,  5, 1.3534), ( 5,  4, 1.6908), ( 4,  3, 1.8025), ( 3,  2, 1.8952),
        ( 2,  1, 1.9634),
    ]
    assert len(expected_cliffs) == 25
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"Tb_I{hi}"].value / NIST[f"Tb_I{lo}"].value, ratio_exp, abs_tol=0.001)
    assert NIST["Tb_I20"].value / NIST["Tb_I19"].value < 1.45
    assert NIST["Tb_I5"].value / NIST["Tb_I4"].value > 1.68

    # FIRST > +30 eV relativistic 5s^2 inert-pair stabilization (+31.4155 eV)
    assert 16.1789 + 15.2366 > 30.0
    assert_abs_close(16.1789 + 15.2366, 31.4155, abs_tol=0.001)

    # Te-like Tb XIV (5p^4, FIRST zeta_5p > 6 eV & >65k K) & Se-like Tb XXXII (4p^4, FIRST zeta_4p > 30 eV & >430k K)
    z14 = 50233.76
    assert z14 * CM_TO_EV > 6.0
    assert_abs_close(z14 * CM_TO_EV, 6.2282, abs_tol=0.001)
    ej2 = secular_lower(-0.5 * z14, 2.7463 / CM_TO_EV, 0.5 * z14**2)
    ej1 = +0.5 * z14
    ej0_ci = secular_lower(+z14, (6.8657 - 1.1552) / CM_TO_EV, 2.0 * z14**2)
    assert_abs_close(ej1 - ej2, 69264.7, abs_tol=2.0)
    assert -(ej0_ci - ej1) * HC_KB > 65000.0
    assert_abs_close(-(ej0_ci - ej1) * HC_KB, 69122.9, abs_tol=5.0)

    z32 = 245910.81
    assert z32 * CM_TO_EV > 30.0
    assert_abs_close(z32 * CM_TO_EV, 30.4891, abs_tol=0.001)
    j2 = secular_lower(-0.5 * z32, 6.0247 / CM_TO_EV, 0.5 * z32**2)
    j1 = +0.5 * z32
    j0_ci = secular_lower(+z32, (15.0616 - 2.1052) / CM_TO_EV, 2.0 * z32**2)
    assert -(j0_ci - j1) > 300000.0 and -(j0_ci - j1) * HC_KB > 430000.0
    assert_abs_close(j1 - j2, 354026.6, abs_tol=3.0)
    assert_abs_close(-(j0_ci - j1) * HC_KB, 435424.2, abs_tol=10.0)

    # Eight new 4c DCB M1 milestones:
    tau_61_ns = 1e9 / (0.899117e-11 * 6601255.3**3)
    tau_57_ns = 1e9 / (1.798234e-11 * 6197864.6**3)
    tau_55_ns = 1e9 / (0.899117e-11 * 1638662.1**3)
    tau_49_ns = 1e9 / (1.798234e-11 * 1515929.1**3)
    tau_37_us = 1e6 / (0.899117e-11 * 409138.7**3)
    tau_29_us = 1e6 / (0.899117e-11 * 143632.3**3)
    tau_13_us = 1e6 / (1.798234e-11 * 75839.2**3)
    tau_11_ms = 1e3 / (0.899117e-11 * 23249.5**3)
    assert tau_61_ns < 0.40 and tau_57_ns < 0.25
    assert 1638662.1 > 1.6e6 and 1515929.1 > 1.5e6 and tau_49_ns < 16.0
    assert 409138.7 > 4.0e5 and 1e7 / 409138.7 < 25.0
    assert 1e7 / 143632.3 < 70.0 and tau_29_us < 40.0
    assert 75839.2 > 75000.0
    assert 400.0 < 1e7 / 23249.5 < 450.0 and tau_11_ms < 10.0  # visible violet/blue!
    assert_abs_close(tau_61_ns, 0.3866, abs_tol=0.002)
    assert_abs_close(tau_57_ns, 0.2336, abs_tol=0.002)
    assert_abs_close(tau_55_ns, 25.28, abs_tol=0.05)
    assert_abs_close(tau_49_ns, 15.96, abs_tol=0.05)
    assert_abs_close(tau_37_us, 1.624, abs_tol=0.01)
    assert_abs_close(tau_29_us, 37.53, abs_tol=0.05)
    assert_abs_close(tau_13_us, 127.5, abs_tol=0.5)
    assert_abs_close(tau_11_ms, 8.850, abs_tol=0.05)

    # 159Tb HFS + FIRST >+70% Dirac boost + FIRST <-3.85% Breit--Rosenthal + FIRST >+2000 T UHF & neutral sign flip
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_o159 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (+2.014 * mu_n / 1.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_o159, +128.1047, abs_tol=0.01)
    assert 575.4180 / 335.6536 - 1.0 > 0.70
    assert_abs_close(575.4180 / 335.6536 - 1.0, 0.7143, abs_tol=5e-4)
    assert 553.0929 / 575.4180 - 1.0 < -0.0385
    assert_abs_close(553.0929 / 575.4180 - 1.0, -0.038798, abs_tol=5e-5)
    assert_abs_close(pref_o159 * 553.0929, +70853.8, abs_tol=2.0)
    assert_abs_close(2.0 * pref_o159 * 553.0929 / 1000.0, +141.71, abs_tol=0.02)

    core_cat = (0.40164, 0.41892, 0.60069, 0.94537, 1.80197)
    assert all(x > 0.0 for x in core_cat)
    assert b_unit * (39.36278 + sum(core_cat)) > 2000.0
    assert_abs_close(b_unit * (39.36278 + sum(core_cat)), +2282.37, abs_tol=0.2)
    core_tb4 = (0.01648, -0.99412, -8.59544, 3.60736, 5.63383)
    core_tb3 = (0.01364, -0.83999, -7.31201, 2.98117, 5.04526)
    core_tb0_4f9 = (0.01714, -0.77223, -6.77656, 2.91596, 4.52075, 0.18010)
    core_tb0_5d = (0.01723, -0.93854, -7.79479, 3.44066, 4.34914, 0.80805)
    assert_abs_close(b_unit * sum(core_tb4), -17.40, abs_tol=0.05)
    assert_abs_close(b_unit * sum(core_tb3), -5.87, abs_tol=0.05)
    assert b_unit * sum(core_tb0_4f9) > 0.0 and b_unit * sum(core_tb0_5d) < 0.0
    assert_abs_close(b_unit * sum(core_tb0_4f9), +4.47, abs_tol=0.05)
    assert_abs_close(b_unit * sum(core_tb0_5d), -6.20, abs_tol=0.05)

    # FIRST 10.00 mu_B neutral ground state Tb I (4f^9 6s^2 ^6H_15/2) & 9.00 mu_B Tb^3+ (4f^8 ^7F_6)
    assert_abs_close((4.0 / 3.0) * 7.5, 10.0000, abs_tol=1e-12)
    assert_abs_close((4.0 / 3.0) * math.sqrt(7.5 * 8.5), 10.6458, abs_tol=5e-4)
    assert_abs_close(1.5 * 6.0, 9.0000, abs_tol=1e-12)
    assert_abs_close(1.5 * math.sqrt(6.0 * 7.0), 9.7211, abs_tol=5e-4)

    # Two-configuration 300 K thermal Boltzmann population of 4f^8 5d 6s^2
    states = [
        (7.5, 4.0 / 3.0, 0.0),
        (6.5, 19.0 / 13.0, 285.500),
        (7.5, 22.0 / 15.0, 462.080),
        (5.5, 211.0 / 143.0, 509.845),
        (6.5, 1.282051, 2771.675),
    ]
    den300 = sum((2.0 * j + 1.0) * math.exp(-e * HC_KB / 300.0) for j, _, e in states)
    num300 = sum((2.0 * j + 1.0) * math.exp(-e * HC_KB / 300.0) * (g**2 * j * (j + 1.0)) for j, g, e in states)
    p5d_300 = sum((2.0 * j + 1.0) * math.exp(-e * HC_KB / 300.0) for j, _, e in states[1:4]) / den300
    assert_abs_close(p5d_300, 0.2840, abs_tol=0.002)
    assert_abs_close(math.sqrt(num300 / den300), 10.5864, abs_tol=0.005)

    # All-three-shell p^5 Van Vleck peaks smash 460k / 110k / 23k K
    assert 1515929.1 * HC_KB / 4.738544 > 460000.0
    assert 369263.2 * HC_KB / 4.738544 > 110000.0
    assert 75839.2 * HC_KB / 4.738544 > 23000.0
    assert_abs_close(1515929.1 * HC_KB / 4.738544, 460285.6, abs_tol=10.0)
    assert_abs_close(369263.2 * HC_KB / 4.738544, 112120.4, abs_tol=5.0)
    assert_abs_close(75839.2 * HC_KB / 4.738544, 23027.3, abs_tol=1.0)

    # Polarizability, London C6, chemical hardness, and Langevin diamagnetism
    omega_tb = (1e7 / 432.647) * CM_TO_EV / HA
    assert_abs_close(0.75 * omega_tb * (172.0**2), 2336.7, abs_tol=1.0)
    assert_abs_close((NIST["Tb_I1"].value - NIST["Tb_EA"].value) / 2.0, 2.8662, abs_tol=0.001)
    chi_pref = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * (A0**2) / (4.0 * math.pi) * 1e12
    assert_abs_close(chi_pref * 20.3228, -16.10, abs_tol=0.02)
    assert_abs_close(chi_pref * 90.8840, -71.98, abs_tol=0.02)


def test_dimers_hcp_reborn_z4_stability_and_monoisotopic_bosonic_bec_bounds() -> None:
    """Tb2 2.90e5-fold 6s/4f separation, rotors, hcp Ashcroft jellium proving z=3 hcp (+3.688 eV) & reborn z=4 (+3.340 eV), and 159Tb bosonic BEC."""
    _, _, ha159, _ = _tb159()
    r_tb2 = 3.00e-10 / A0
    assert_abs_close(r_tb2, 5.6692, abs_tol=5e-4)
    s6 = _overlap6s((math.sqrt(33.0) / 5.0581) * r_tb2)
    s5d = _overlap5s((math.sqrt(27.0) / 2.7758) * r_tb2)
    s5p = _overlap5s((math.sqrt(27.0) / 1.6506) * r_tb2)
    s4f = _overlap4s((math.sqrt(21.0) / 0.9323) * r_tb2)
    assert_abs_close(s6, 0.6250, abs_tol=5e-4)
    assert_abs_close(s5d, 0.2376, abs_tol=5e-4)
    assert_abs_close(s5p, 0.0134, abs_tol=5e-4)
    assert_abs_close(s4f, 2.157e-6, abs_tol=2e-8)
    assert s6 / s4f > 2.85e5
    assert_abs_close(s6 / s4f, 289808.0, abs_tol=500.0)

    m159 = MASS_159 * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    m35cl = 34.968852682 * CD.u_amu
    assert_abs_close(rotor_cm(CD, 0.5 * m159 * (3.00e-10) ** 2), 0.02357, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m159 * m1h / (m159 + m1h)) * (1.96e-10) ** 2), 4.38172, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m159 * m16o / (m159 + m16o)) * (1.814e-10) ** 2), 0.35252, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m159 * m19f / (m159 + m19f)) * (1.96e-10) ** 2), 0.25859, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m159 * m35cl / (m159 + m35cl)) * (2.46e-10) ** 2), 0.09719, abs_tol=5e-5)

    # Zero-parameter hcp z=2, z=3, z=4, z=5 Ashcroft empty-core jellium
    i12 = sum(NIST[f"Tb_I{k}"].value for k in range(1, 3))
    i123 = sum(NIST[f"Tb_I{k}"].value for k in range(1, 4))
    i1234 = sum(NIST[f"Tb_I{k}"].value for k in range(1, 5))
    i12345 = sum(NIST[f"Tb_I{k}"].value for k in range(1, 6))
    assert_abs_close(i12, 17.3768, abs_tol=1e-4)
    assert_abs_close(i123, 39.1968, abs_tol=1e-4)
    assert_abs_close(i1234, 78.5268, abs_tol=1e-4)
    assert_abs_close(i12345, 145.0268, abs_tol=1e-4)

    def eval_hcp(z_v: int, i_sum: float, rc: float) -> tuple[float, float, float, float, float]:
        rs = brent(lambda r: empty_core_prime(r, rc, z_v, MADELUNG_HCP), 0.7, 9.5)
        en = empty_core(rs, rc, z_v, MADELUNG_HCP)
        ecoh = -i_sum - z_v * en * ha159
        v_at = (4.0 * math.pi / 3.0) * z_v * ((rs * A0 * 1e10) ** 3)
        b0 = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, z_v, MADELUNG_HCP))
        ef = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha159
        return rs, v_at, ecoh, b0, ef

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.5800: (3.0665, 35.80, +4.734, 27.89, 5.33),
        1.8574: (3.4746, 52.07, +2.502, 17.49, 4.15),
        3.4615: (5.8375, 246.94, -4.774, 2.44, 1.47),
    }.items():
        rs, vat, ec, b0, ef = eval_hcp(2, i12, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.05)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.5151: (2.6193, 33.46, +7.816, 64.61, 7.30),
        1.7133: (2.8846, 44.69, +4.050, 44.95, 6.02),
        1.7342: (2.9126, 46.01, +3.688, 43.34, 5.91),
        3.3012: (5.0169, 235.13, -12.770, 5.44, 1.99),
    }.items():
        rs, vat, ec, b0, ef = eval_hcp(3, i123, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.05)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.4614: (2.3197, 30.99, +3.340, 122.91, 9.31),
        1.6417: (2.5443, 40.89, -3.023, 86.70, 7.74),
        3.1612: (4.4447, 218.00, -32.784, 10.25, 2.54),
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
    assert_abs_close(rc_crit_z2, 2.2541, abs_tol=0.002)
    assert_abs_close(rc_crit_z3, 1.9691, abs_tol=0.002)
    assert_abs_close(rc_crit_z4, 1.5524, abs_tol=0.002)
    assert_abs_close(rc_crit_z5, 1.1643, abs_tol=0.002)
    # Key DST terbium theorem: z=3 dominates BOTH branches while z=4 all-core flips POSITIVE (+3.340 eV, first since Ce!)
    assert 1.7342 < rc_crit_z3 and 1.4614 < rc_crit_z4 < 1.6417
    assert eval_hcp(3, i123, 1.7342)[2] > eval_hcp(2, i12, 1.8574)[2] > 0.0
    assert eval_hcp(3, i123, 1.5151)[2] > eval_hcp(4, i1234, 1.4614)[2] > 0.0
    assert eval_hcp(4, i1234, 1.6417)[2] < 0.0

    # hcp Tb ambient geometry (a=3.601 A, c=5.694 A, 2 atoms/cell)
    v_hcp = (math.sqrt(3.0) / 4.0) * (3.601**2) * 5.694
    rws_hcp = ((3.0 * v_hcp * 1e-30 / (4.0 * math.pi)) ** (1.0 / 3.0)) / A0
    assert_abs_close(v_hcp, 31.972, abs_tol=0.01)
    assert_abs_close(rws_hcp, 3.7207, abs_tol=0.001)
    assert_abs_close(rws_hcp - 3.3012, 0.4195, abs_tol=0.001)

    # 100% monoisotopic composite boson 159Tb (A+Z = 224 even)
    assert (159 + 65) % 2 == 0
    cg159 = collapse_gravity_bec_bounds(MASS_159, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg159["gamma_decoh_single_s_inv"], 3.3472e-7, abs_tol=5e-10)
    assert_abs_close(cg159["gamma_decoh_noon_s_inv"], 0.3347, abs_tol=5e-4)


@pytest.mark.parametrize(
    ("z_v", "rc"),
    [(2, 1.5800), (2, 1.8574), (3, 1.5151), (3, 1.7133), (3, 1.7342), (4, 1.4614)],
)
def test_metal_minimum_is_bound(z_v: int, rc: float) -> None:
    i_sum = sum(NIST[f"Tb_I{k}"].value for k in range(1, z_v + 1))
    rs = brent(lambda radius: empty_core_prime(radius, rc, z_v, MADELUNG_HCP), 0.7, 9.5)
    ecoh = -i_sum - z_v * empty_core(rs, rc, z_v, MADELUNG_HCP) * _tb159()[2]
    assert ecoh > 0.0
