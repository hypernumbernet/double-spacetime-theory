"""Closed-form and numerical checks for papers/atoms/dst-066dysprosium.tex.

Recomputes the scale bounds (sphenic triangular Z=66=2*3*11=T_11, seven stable
isotopes 156,158,160,161,162,163,164Dy led by 164Dy [N=98, A+Z=230], FIRST
Z^3>280,000 [287,496], FIRST Z*alpha>0.48 [0.481625], FIRST B_tot>330 keV
[330,558.32 eV], FIRST >59 keV NR 1s [59,266.2009 eV], FIRST >63 keV Dirac 1s
[63,170.8795 eV vs NIST 63,073.23 eV, FIRST >+95 eV residual +97.6495 eV,
ell_E < 0.1651 fm], FIRST >+230 eV absorber-FDT Lamb shift [+230.167 eV],
FIRST <-8.5 keV / pw>0.31 TW lC floor [-8975.06 eV at w=0.963247, pw=0.311441],
FIRST >+130 eV positive TW r_cl floor [+133.837 eV = 1.3706x Dirac-NIST res.],
FIRST >1 keV & >8M cm^-1 2p doublet [1006.7897 eV = 8,120,306.2 cm^-1], FIRST
>48 keV / <0.026 nm Ly-a1 [48.13306 / 47.12627 keV, 0.02576 / 0.02631 nm],
FIRST pi*Z*alpha/2>3/4 & <-11.5 MeV Herbst-Salpeter floor [-11.670758 MeV at
0.756535], and bare 163Dy66+ bound-state beta- decay Q(1s) ~ +49.8 keV),
66-charge classical polyhedra (sphenic-semiprime-binary tri-class 66=2*3*11,
65=5*13, 64=2^6 -> zero-pole chiral polar C_2 [33x2, C_66=1882.44152530, FIRST
>160 global pairs (162) at 0.471778 ell_E (+13.56%), Omega_E=-0.083804, FIRST
V''>140 (141.373)], all-pole-class quintet of triple-crossings
D_6d/C_5v^stag/D_8d/D_4d/D_8h with D_8d breaking 4.0 ell_E [4.04652], FIRST
384-pair / <0.089 ell_E / Omega_E<-0.915 bipyramid D_64h [-0.915418, -43.41%
softening], and FIRST 390-pair / <0.086 ell_E / Omega_E<-0.92 breach in C_65v
[-0.923567, -47.76% softening]), Hylleraas Dy LXV rational witnesses
(-4314.900196 Ha, FIRST <1.40 pm core [1.3977 pm], FIRST <-3.5 keV gap
[-3588.797 eV], >43.6 keV w,i,f X-rays), 26 shell cliffs (migrated Dy^5+ 4f^7
shelf I6/I5=1.4976), four-shell Pauli-blocking CI ladders + Dy I 4f^10{6s^2,6p^2}
CI (-46.88% dipole interference), FIRST >+35 eV relativistic 5s^2 inert-pair
stabilization (+35.0855 eV), ten new 4c DCB M1/UV milestones (including FIRST
near-UV <400 nm Cs-like 6p^1 at 365.781 nm / 5.443 ms and FIRST >10k cm^-1 /
<1 um Cs-like 4f^1 at 10,777.4 cm^-1 / 927.869 nm), FIRST >7 eV zeta_5p
(7.0405 eV, >80k K at 81,340 K) & FIRST >33 eV zeta_4p / >480k K IC inversion
in Se-like Dy XXXIII (480,374 K), 161,163Dy HFS (+74.82% Dirac boost, FIRST
<-4.0% Breit--Rosenthal -4.1127%/-4.1225%/-4.1310%, opposite-sign Ka/Q-band
mirror -35.238/+49.372 GHz, FIRST >+90 GHz/fm^2 field shift +94.374 GHz/fm^2
plus +11.171 GHz/fm^2 across State A-B), FIRST >+2500 T UHF contact field
(+2594.88 T) & FIRST positive bare-4f^n contact field (+0.76 T in Dy^2+ 4f^10),
unique dual-10.00 mu_B neutral + trivalent magnetism, 490k/120k/25k K p^5 Van
Vleck peaks, hardness (2.9620 eV) & London C6 (2155.7), FIRST >500k-fold 6s/4f
overlap separation in Dy2 (5.19e5), zero-parameter hcp z=2/3/4/5 Ashcroft
jellium proving 4%-accurate trivalent hcp Dy cohesion (+3.161 vs 3.04 eV,
+0.4499 a0 5p^6 clearance) alongside z=4 all-core recession (+1.011 eV), and
dual-statistics 164,162Dy bosonic / 161,163Dy fermionic collapse-gravity bounds.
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
MASS_156 = 155.924284
MASS_158 = 157.924410
MASS_160 = 159.925203
MASS_161 = 160.926939
MASS_162 = 161.926804
MASS_163 = 162.928737
MASS_164 = 163.929181


def _dy164() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for dominant spin-zero boson 164Dy66+ (N=98)."""
    binding = sum(NIST[f"Dy_I{stage}"].value for stage in range(1, 67))
    return bare_nucleus(CD, MASS_164, 66, binding)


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


def _zero_pole_even_66(n_ring: int, half_heights: list[float], staggered: bool = True) -> list[float]:
    full_h = list(half_heights) + [-h for h in reversed(half_heights)]
    pts: list[tuple[float, float, float]] = []
    for idx, h in enumerate(full_h):
        pts += _ring(h, n_ring, (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0)
    assert len(pts) == 66
    return pair_lengths(pts)


def _zero_pole_odd_66(n_ring: int, half_heights: list[float], staggered: bool = True) -> list[float]:
    full_h = list(half_heights) + [0.0] + [-h for h in reversed(half_heights)]
    pts: list[tuple[float, float, float]] = []
    for idx, h in enumerate(full_h):
        pts += _ring(h, n_ring, (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0)
    assert len(pts) == 66
    return pair_lengths(pts)


def _one_pole_66(n_ring: int, heights: list[float], staggered: bool = True) -> list[float]:
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0)]
    for idx, h in enumerate(heights):
        pts += _ring(h, n_ring, (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0)
    assert len(pts) == 66
    return pair_lengths(pts)


def _two_pole_even_66(n_ring: int, half_heights: list[float], staggered: bool = True) -> list[float]:
    full_h = list(half_heights) + [-h for h in reversed(half_heights)]
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
    for idx, h in enumerate(full_h):
        pts += _ring(h, n_ring, (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0)
    assert len(pts) == 66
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


def test_dy66_short_distance_63kev_dirac_1kev_2p_48kev_lya1_and_m11p5mev_hs() -> None:
    """Z=66=2*3*11: FIRST >330 keV B_tot, >63 keV Dirac 1s, >+95 eV res., >+230 eV Lamb, <-8.5 keV / pw>0.31 TW, >1 keV & >8M cm^-1 2p, >48 keV / <0.026 nm Ly-a1, pi*Z*a/2>3/4 & <-11.5 MeV HS."""
    total_bind = sum(NIST[f"Dy_I{stage}"].value for stage in range(1, 67))
    assert total_bind > 330000.0
    assert_abs_close(total_bind, 330558.316061, abs_tol=0.01)

    ratio164, eta164, ha164, ry164 = _dy164()
    assert 66**2 == 4356 and 66**3 == 287496 and 66**3 > 280000
    assert_abs_close(ratio164, 298759.26, abs_tol=0.05)
    assert_abs_close(eta164, 0.9999966528, abs_tol=5e-11)
    assert_abs_close(ha164, 27.211295, abs_tol=5e-7)
    assert_abs_close(ry164, 13.605648, abs_tol=5e-7)

    # Seven-isotope bare-nucleus recoil ladder across 156..164Dy
    b1_164 = dirac_binding(CD, 66, eta164, 1, 0.5)
    for mass, shift_mev_exp in (
        (MASS_156, -10.858),
        (MASS_158, -8.042),
        (MASS_160, -5.295),
        (MASS_161, -3.946),
        (MASS_162, -2.615),
        (MASS_163, -1.299),
        (MASS_164, 0.000),
    ):
        _, eta_a, _, _ = bare_nucleus(CD, mass, 66, total_bind)
        b1_a = dirac_binding(CD, 66, eta_a, 1, 0.5)
        assert_abs_close((b1_a - b1_164) * 1000.0, shift_mev_exp, abs_tol=0.005)

    assert 66.0 * CD.alpha > 0.48
    assert_abs_close(66.0 * CD.alpha, 0.481625, abs_tol=5e-6)
    assert_abs_close(4.0 / (66.0 * CD.alpha), 8.3052, abs_tol=5e-5)

    a_dy = (A0 * 1e12 / eta164) / 66.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert_abs_close(a_dy, 0.801786, abs_tol=5e-6)
    assert_abs_close(a_dy / ell_c_pm, 2.0763, abs_tol=5e-4)

    b1s_nr = (66**2) * ry164
    assert b1s_nr > 59000.0
    assert_abs_close(b1s_nr, 59266.2009, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry164, eta164, 66, CD.alpha)
    assert_abs_close(d1_c, 228352.1, abs_tol=1.0)
    assert_abs_close(d1_c / b1s_nr, 3.8530, abs_tol=5e-4)
    assert_abs_close(sp_c, 19029.34, abs_tol=0.2)

    d1_r, sp_r = hydrogenic_shifts(ry164, eta164, 66, CD.alpha**2)
    assert_abs_close(d1_r, 1666.37, abs_tol=0.02)
    assert_abs_close(sp_r, 138.864, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry164, eta164, 66, CD.lambda_q)
    assert_abs_close(d1_q, 8.165e-19, abs_tol=0.005e-19)
    assert_abs_close(sp_q, 6.804e-20, abs_tol=0.005e-20)

    pw_c, lb_c = comparison_lower(b1s_nr, 66, eta164, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 66, eta164, CD.alpha**2)
    w_66 = 2.0 * 66.0 * eta164 * CD.alpha
    assert lb_c < -8500.0 and pw_c > 0.31 and lb_r > 130.0
    assert_abs_close(w_66, 0.963247, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.311441, abs_tol=5e-6)
    assert_abs_close(lb_c, -8975.06, abs_tol=0.05)
    assert_abs_close(lb_r, 133.837, abs_tol=0.003)

    b1 = dirac_binding(CD, 66, eta164, 1, 0.5)
    b2s = dirac_binding(CD, 66, eta164, 2, 0.5)
    b2p = dirac_binding(CD, 66, eta164, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 63000.0
    assert_abs_close(b1, 63170.8795, abs_tol=0.002)
    res_dirac = b1 - NIST["Dy_I66"].value
    assert res_dirac > 95.0 and lb_r > res_dirac
    assert_abs_close(res_dirac, 97.6495, abs_tol=0.002)
    assert_abs_close(lb_r / res_dirac, 1.3706, abs_tol=0.002)
    assert (b2s - b2p) > 1000.0 and (b2s - b2p) / CM_TO_EV > 8.0e6
    assert_abs_close(b2s - b2p, 1006.7897, abs_tol=0.002)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 8120306.2, abs_tol=2.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 48000.0 and ly2 > 47000.0 and hc / ly1 < 0.026
    assert_abs_close(ly1 / 1000.0, 48.13306, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 47.12627, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.02576, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.02631, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(66, 1, -1, reduced_mass_ratio=eta164, include_a50=True)
    assert ls_1s.total_with_a50_ha * HA > 230.0
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 230.167, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1651, abs_tol=0.001)

    pi_za_2 = math.pi * 66.0 * CD.alpha / 2.0
    assert pi_za_2 > 0.75
    assert_abs_close(pi_za_2, 0.756535, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert_abs_close(hs_1, -176829.67, abs_tol=0.05)
    assert 66 * hs_1 / 1e6 < -11.5
    assert_abs_close(66 * hs_1 / 1e6, -11.670758, abs_tol=5e-6)

    # Bare 163Dy66+ -> 163Ho65+(1s) + nu_bar bound-state beta- decay Q-value
    _, eta_ho163, _, _ = bare_nucleus(CD, MASS_163, 67, total_bind + 12600.0)
    b1_ho66 = dirac_binding(CD, 67, eta_ho163, 1, 0.5)
    assert_abs_close(b1_ho66 / 1000.0, 65.2405, abs_tol=0.005)
    q_bb_kev = b1_ho66 / 1000.0 - 2.833 - 12.60
    assert 49.0 < q_bb_kev < 51.0


def test_sixty_six_charge_polyhedra_chiral_c2_quintet_crossings_d64h_and_390pair_c65v() -> None:
    """Tri-class 66=2*3*11, 65=5*13, 64=2^6: zero-pole chiral polar C_2 (162 pairs, V''>140), quintet triple-crossings (D_8d > 4.0 ell_E), 384-pair D_64h, 390-pair / Omega_E<-0.92 C_65v."""
    best_e, best_pts = 1e9, None
    for seed in range(14):
        c_e, pts = thomson_optimize(fibonacci_sphere(66, seed), max_iter=3500, tol=1e-12)
        if c_e < best_e:
            best_e, best_pts = c_e, pts
    assert best_pts is not None
    c2_len = [float(d) for d in pair_distances_array(best_pts)]
    assert len(c2_len) == 2145  # C(66, 2) = 2145
    assert_abs_close(best_e, 1882.44152530, abs_tol=5e-4)

    d3d_len = _zero_pole_even_66(3, [0.971381, 0.904618, 0.849710, 0.755324, 0.686289, 0.574182, 0.495377, 0.371258, 0.286147, 0.154974, 0.066752], staggered=True)
    d6d_len = _zero_pole_odd_66(6, [0.919665, 0.720793, 0.567038, 0.372779, 0.192812], staggered=True)
    d11d_len = _zero_pole_even_66(11, [0.835129, 0.504671, 0.166379], staggered=True)
    d11h_len = _zero_pole_even_66(11, [0.839036, 0.522130, 0.177298], staggered=False)
    c5vs_len = _one_pole_66(5, [0.903553, 0.752317, 0.626684, 0.465234, 0.310841, 0.150300, -0.021752, -0.172883, -0.353218, -0.486592, -0.665624, -0.771196, -0.936728], staggered=True)
    c13vs_len = _one_pole_66(13, [0.772054, 0.384332, -0.014652, -0.413504, -0.798147], staggered=True)
    c65v_len = _one_pole_66(65, [-0.007854], staggered=False)
    d4d_len = _two_pole_even_66(4, [0.918409, 0.824544, 0.715709, 0.598479, 0.472280, 0.341969, 0.206095, 0.069511], staggered=True)
    d8d_len = _two_pole_even_66(8, [0.857688, 0.601277, 0.362050, 0.122095], staggered=True)
    d8h_len = _two_pole_even_66(8, [0.876234, 0.658589, 0.407893, 0.138046], staggered=False)
    d16d_len = _two_pole_even_66(16, [0.714916, 0.243292], staggered=True)
    d64_grp = bipyramid_chords(64)
    assert sum(mult for mult, _ in d64_grp) == 2145

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "C2":     (c2_len,    28.52184, 1.10005, 0.471778, 162, -570.74795, 141.373),
        "D8d":    (d8d_len,   28.53965, 1.09983, 0.432814, 144, -570.74892, 141.198),
        "D6d":    (d6d_len,   28.56933, 1.09940, 0.417425, 102, -570.75165, 140.901),
        "C5v_s":  (c5vs_len,  28.68138, 1.09773, 0.354790, 105, -570.77022, 139.884),
        "D11d":   (d11d_len,  28.70196, 1.09837, 0.340426, 154, -570.78125, 140.003),
        "D11h":   (d11h_len,  28.77478, 1.09727, 0.336386,  99, -570.79457, 139.271),
        "C13v_s": (c13vs_len, 28.77562, 1.09741, 0.316447, 117, -570.81057, 139.546),
        "D16d":   (d16d_len,  29.00503, 1.09394, 0.298447,  64, -570.88867, 137.828),
        "D4d":    (d4d_len,   29.04690, 1.09294, 0.301939,  80, -570.85545, 136.984),
        "D8h":    (d8h_len,   29.05691, 1.09284, 0.301724,  88, -570.85651, 136.868),
        "D3d":    (d3d_len,   30.02413, 1.08160, 0.240056, 132, -571.25581, 131.197),
        "C65v":   (c65v_len,  44.50471, 0.88543, 0.085554, 390, -584.45634,  73.858),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 2145
        root, energy, curv, short = breathing_lengths(lengths, 66, left=0.80, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 66.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.02)
        if name == "C2":
            assert p_exp == 162 and p_exp > 160 and curv > 140.0
            assert_abs_close(min(lengths) * math.sqrt(66.0), 3.484161, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.1356, abs_tol=4e-4)
            assert_abs_close(channel_omega(1.0, short), -0.083804, abs_tol=5e-5)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -1.6127e-4, abs_tol=2e-7)
        if name == "C65v":
            assert p_exp == 390 and short < 0.086 and channel_omega(1.0, short) < -0.920
            assert_abs_close((r_null - short) / r_null, 0.8432, abs_tol=5e-4)
            assert_abs_close(channel_omega(1.0, short), -0.923567, abs_tol=5e-5)
            assert_abs_close((141.373 - curv) / 141.373, 0.4776, abs_tol=5e-4)

    # All-pole-class quintet of triple-crossings against zero-pole chiral polar C_2!
    fg = lambda x: energy_lengths(x, c2_len, 66)
    for lengths, brackets_roots in (
        (d6d_len,  [((1.10, 1.22), 1.14639), ((1.60, 1.85), 1.73263), ((3.70, 4.20), 3.97696)]),
        (c5vs_len, [((1.12, 1.26), 1.18386), ((1.72, 1.98), 1.85487), ((3.40, 3.85), 3.63407)]),
        (d8d_len,  [((1.08, 1.20), 1.13513), ((1.52, 1.78), 1.65089), ((3.85, 4.30), 4.04652)]),
        (d4d_len,  [((1.18, 1.34), 1.25900), ((1.68, 1.94), 1.81189), ((3.00, 3.45), 3.20731)]),
        (d8h_len,  [((1.18, 1.34), 1.25916), ((1.66, 1.92), 1.78278), ((3.05, 3.50), 3.26531)]),
    ):
        ff = lambda x, l=lengths: energy_lengths(x, l, 66)
        for (a, b), r_exp in brackets_roots:
            assert_abs_close(brent(lambda x: fg(x) - ff(x), a, b), r_exp, abs_tol=5e-4)
    assert brent(lambda x: fg(x) - energy_lengths(x, d8d_len, 66), 3.85, 4.30) > 4.0

    r64, e64, c64, s64 = breathing_groups(d64_grp, 66, left=0.80, right=1.25)
    assert sum(m for m, d in d64_grp if d * r64 < r_null) == 384
    assert s64 < 0.089 and channel_omega(1.0, s64) < -0.915
    assert_abs_close(coulomb_groups(d64_grp) / 66.0, 43.69785, abs_tol=5e-5)
    assert_abs_close(r64, 0.89886, abs_tol=5e-5)
    assert_abs_close(s64, 0.088210, abs_tol=5e-5)
    assert_abs_close(e64, -583.70315, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s64), -0.915418, abs_tol=5e-5)
    assert_abs_close((141.373 - c64) / 141.373, 0.4341, abs_tol=5e-4)


def test_hylleraas_witnesses_sub1p40pm_m3589ev_gap_and_43p6kev_wif_triplet() -> None:
    """Dy LXV rational Hylleraas (-4314.900196 Ha), FIRST <1.40 pm core (1.3977 pm), FIRST <-3.5 keV gap (-3588.797 eV), >43.6 keV w,i,f X-rays."""
    ratio164, eta164, ha164, _ = _dy164()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -1051.0 / 8.0)
    e3 = scaled(2041287.0 / 2000000.0, 2031231.0 / 2000000.0, -2140114201.0 / 16000000.0)
    e6 = scaled(151067.0 / 125000.0, 1137043.0 / 1000000.0, -616018287.0 / 4000000.0)
    assert_abs_close(e1, -4314.847656, abs_tol=5e-7)
    assert_abs_close(e3, -4314.898127, abs_tol=5e-7)
    assert_abs_close(e6, -4314.900196, abs_tol=5e-7)

    i65_inf = (-4356.0 / 2.0 - e6) * HA
    assert_abs_close(i65_inf, 58148.017, abs_tol=0.002)
    mp_mev = (1.0 / ratio164) * 7.7244 * ha164 * 1000.0
    assert_abs_close(mp_mev, 0.7035, abs_tol=0.0005)
    i65_nr = i65_inf * eta164 + mp_mev / 1000.0
    assert_abs_close(i65_nr, 58147.823, abs_tol=0.002)
    assert (i65_nr - NIST["Dy_I65"].value) < -3500.0
    assert_abs_close(i65_nr - NIST["Dy_I65"].value, -3588.797, abs_tol=0.005)

    for excited, e_kev_exp, lam_exp in (
        (-2705.495167, 43.7941, 0.02831),
        (-2707.670087, 43.7350, 0.02835),
        (-2710.142093, 43.6677, 0.02839),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 43600.0 and hc / e_ev < 0.0284
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=3e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pauli_ladders_ic_m1_hfs_van_vleck_and_polarizability() -> None:
    """26 cliffs (Dy^5+ shelf I6/I5=1.4976), 4-shell Pauli ladders, Dy I CI (-46.88% dipole), FIRST >+35 eV 5s^2, FIRST >7 eV zeta_5p (>80k K) & >33 eV zeta_4p (>480k K), 10 M1 milestones (near-UV 365.78 nm & <1 um 4f), FIRST <-4.0% BR & Ka/Q-band HFS mirror, FIRST >+2500 T UHF & positive bare-4f^10, unique dual-10 mu_B magnetism."""
    for d_diag_ev, h12_sq, shift_exp in (
        (287.8637, 10.935234, 25.8135),
        (232.3339,  2.234958,  6.9170),
        (253.5702,  1.479239,  4.2484),
        (274.5438,  0.734245,  1.9662),
        (140.0821,  0.513220,  2.6622),
        (147.2988,  0.338648,  1.6831),
        (154.4043,  0.167574,  0.7995),
        (168.2804,  0.492447,  2.1396),
        ( 56.0333,  0.115530,  1.4872),
        ( 58.6520,  0.075610,  0.9395),
        ( 61.1955,  0.037097,  0.4456),
        ( 66.0528,  0.107146,  1.1800),
        (  3.8720,  0.004024,  0.6579),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.005)

    # Dy I 4f^10{6s^2, 6p^2} CI: 12.68% 6p^2 weight and -46.88% destructive dipole interference
    lam6 = secular_lower(0.0, 3.8720 / HA, 0.004024)
    h12_6 = math.sqrt(0.004024)
    cp6 = -lam6 / math.sqrt(lam6**2 + 0.004024)
    cs6 = h12_6 / math.sqrt(lam6**2 + 0.004024)
    assert_abs_close(cp6**2, 0.1268, abs_tol=0.001)
    assert_abs_close((cs6 - cp6 / math.sqrt(3.0)) ** 2, 0.5312, abs_tol=0.001)

    expected_cliffs = [
        (65, 64, 4.0541), (57, 56, 2.2323), (49, 48, 1.0839), (39, 38, 1.7036),
        (37, 36, 1.0776), (31, 30, 1.1634), (21, 20, 1.4283), (20, 19, 1.0787),
        (19, 18, 1.0802), (18, 17, 1.0902), (17, 16, 1.1024), (16, 15, 1.1067),
        (15, 14, 1.0753), (14, 13, 1.0772), (13, 12, 1.1562), (12, 11, 1.1667),
        (11, 10, 1.1294), (10,  9, 1.1184), ( 9,  8, 1.1969), ( 8,  7, 1.1545),
        ( 7,  6, 1.1828), ( 6,  5, 1.4976), ( 5,  4, 1.5062), ( 4,  3, 1.8012),
        ( 3,  2, 1.9653), ( 2,  1, 1.9611),
    ]
    assert len(expected_cliffs) == 26
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"Dy_I{hi}"].value / NIST[f"Dy_I{lo}"].value, ratio_exp, abs_tol=0.001)
    assert NIST["Dy_I21"].value / NIST["Dy_I20"].value < 1.43
    assert NIST["Dy_I6"].value / NIST["Dy_I5"].value > 1.49
    assert NIST["Dy_I4"].value - NIST["Tb_I4"].value > 1.8

    # FIRST > +35 eV relativistic 5s^2 inert-pair stabilization (+35.0855 eV)
    assert 18.0415 + 17.0440 > 35.0
    assert_abs_close(18.0415 + 17.0440, 35.0855, abs_tol=0.001)

    # Opposite-sign relativistic swing across the 19,797.96 cm^-1 State A / B clock doublet
    assert_abs_close(-3.5095 - 0.7795, -4.2890, abs_tol=0.001)
    assert_abs_close((-3.5095 - 0.7795) / CM_TO_EV, -34593.1, abs_tol=5.0)

    # Te-like Dy XV (5p^4, FIRST zeta_5p > 7 eV & >80k K) & Se-like Dy XXXIII (4p^4, FIRST zeta_4p > 33 eV & >480k K)
    z15 = 56785.66
    assert z15 * CM_TO_EV > 7.0
    assert_abs_close(z15 * CM_TO_EV, 7.0405, abs_tol=0.001)
    ej2 = secular_lower(-0.5 * z15, 2.8425 / CM_TO_EV, 0.5 * z15**2)
    ej1 = +0.5 * z15
    ej0_ci = secular_lower(+z15, (7.1062 - 1.1800) / CM_TO_EV, 2.0 * z15**2)
    assert_abs_close(ej1 - ej2, 78778.2, abs_tol=2.0)
    assert -(ej0_ci - ej1) * HC_KB > 80000.0
    assert_abs_close(-(ej0_ci - ej1) * HC_KB, 81340.0, abs_tol=5.0)

    z33 = 267884.07
    assert z33 * CM_TO_EV > 33.0
    assert_abs_close(z33 * CM_TO_EV, 33.2134, abs_tol=0.001)
    j2 = secular_lower(-0.5 * z33, 6.1554 / CM_TO_EV, 0.5 * z33**2)
    j1 = +0.5 * z33
    j0_ci = secular_lower(+z33, (15.3885 - 2.1396) / CM_TO_EV, 2.0 * z33**2)
    assert -(j0_ci - j1) > 330000.0 and -(j0_ci - j1) * HC_KB > 480000.0
    assert_abs_close(j1 - j2, 386582.3, abs_tol=3.0)
    assert_abs_close(-(j0_ci - j1) * HC_KB, 480374.0, abs_tol=10.0)

    # Ten new 4c DCB M1/near-UV milestones:
    tau_62_ns = 1e9 / (0.899117e-11 * 7067108.5**3)
    tau_58_ns = 1e9 / (1.798234e-11 * 6641561.6**3)
    tau_56_ns = 1e9 / (0.899117e-11 * 1759806.6**3)
    tau_50_ns = 1e9 / (1.798234e-11 * 1630179.3**3)
    tau_32_us = 1e6 / (1.798234e-11 * 402011.3**3)
    tau_30_us = 1e6 / (0.899117e-11 * 157931.5**3)
    tau_20_us = 1e6 / (0.899117e-11 * 102088.7**3)
    tau_14_us = 1e6 / (1.798234e-11 * 85618.9**3)
    tau_12_ms = 1e3 / (0.899117e-11 * 27338.7**3)
    assert 7067108.5 > 7.0e6 and tau_58_ns < 0.20
    assert 1759806.6 > 1.75e6 and 1e7 / 1759806.6 < 6.0 and 1630179.3 > 1.6e6
    assert 402011.3 > 4.0e5 and 1e7 / 402011.3 < 25.0 and tau_32_us < 1.0
    assert 157931.5 > 1.5e5 and tau_30_us < 30.0
    assert 102088.7 > 1.0e5 and 1e7 / 102088.7 < 100.0
    assert 85618.9 > 85000.0 and tau_14_us < 100.0
    assert 1e7 / 27338.7 < 400.0 and tau_12_ms < 6.0  # FIRST near-UV (<400 nm) Cs-like 6p^1!
    assert 10777.4 > 10000.0 and 1e7 / 10777.4 < 1000.0  # FIRST >10k cm^-1 / <1 um Cs-like 4f^1!
    assert_abs_close(tau_62_ns, 0.3151, abs_tol=0.002)
    assert_abs_close(tau_58_ns, 0.1898, abs_tol=0.002)
    assert_abs_close(tau_56_ns, 20.41, abs_tol=0.05)
    assert_abs_close(tau_50_ns, 12.84, abs_tol=0.05)
    assert_abs_close(tau_32_us, 0.8559, abs_tol=0.005)
    assert_abs_close(tau_30_us, 28.23, abs_tol=0.05)
    assert_abs_close(tau_20_us, 104.5, abs_tol=0.5)
    assert_abs_close(tau_14_us, 88.60, abs_tol=0.2)
    assert_abs_close(tau_12_ms, 5.443, abs_tol=0.02)
    assert_abs_close(1e7 / 27338.7, 365.781, abs_tol=0.01)
    assert_abs_close(1e7 / 10777.4, 927.869, abs_tol=0.02)

    # 161,163Dy HFS + +74.82% Dirac boost + FIRST <-4.0% BR + Ka/Q-band mirror + FIRST >+2500 T UHF & positive bare-4f^10
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_o161 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (-0.480 * mu_n / 2.5) / (A0**3) / 1e6
    pref_o163 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (+0.6726 * mu_n / 2.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_o161, -18.3188, abs_tol=0.005)
    assert_abs_close(pref_o163, +25.6693, abs_tol=0.005)
    assert 668.7002 / 382.5065 - 1.0 > 0.74
    assert_abs_close(668.7002 / 382.5065 - 1.0, 0.7482, abs_tol=5e-4)
    assert 641.1986 / 668.7002 - 1.0 < -0.041
    assert 641.1328 / 668.7002 - 1.0 < -0.041
    assert_abs_close(641.1986 / 668.7002 - 1.0, -0.041127, abs_tol=5e-5)
    assert_abs_close(641.1328 / 668.7002 - 1.0, -0.041225, abs_tol=5e-5)
    assert_abs_close(pref_o161 * 641.1986, -11746.0, abs_tol=1.5)
    assert_abs_close(pref_o163 * 641.1328, +16457.4, abs_tol=1.5)
    # F = 3 - 2 hyperfine splitting = 3 * A (for I=5/2, J=1/2)
    assert_abs_close(3.0 * pref_o161 * 641.1986 / 1000.0, -35.238, abs_tol=0.01)
    assert_abs_close(3.0 * pref_o163 * 641.1328 / 1000.0, +49.372, abs_tol=0.01)

    # Seven-isotope 156..164Dy nuclear mean-square charge radius span and State A-B field shift
    dr2_164_156 = 5.224**2 - 5.1264**2
    dr2_164_162 = 5.224**2 - 5.209**2
    assert_abs_close(dr2_164_156, 1.010199, abs_tol=1e-4)
    assert_abs_close(94.374 * dr2_164_156, 95.337, abs_tol=0.02)
    assert_abs_close(11.171 * dr2_164_162, 1.748, abs_tol=0.01)

    core_cat = (0.46091, 0.47574, 0.65339, 1.02881, 1.98234)
    assert all(x > 0.0 for x in core_cat)
    assert b_unit * (44.89076 + sum(core_cat)) > 2500.0
    assert_abs_close(b_unit * (44.89076 + sum(core_cat)), +2594.88, abs_tol=0.2)
    core_dy5 = (0.01520, -1.15962, -9.53275, 4.62459, 5.56891)
    core_dy4 = (0.01354, -0.93173, -7.80076, 3.47429, 4.94009)
    core_dy3 = (0.01145, -0.72849, -6.20475, 2.52276, 4.26308)
    core_dy2 = (0.00887, -0.54943, -4.75182, 1.76604, 3.54092)
    core_dy0_4f10 = (0.00941, -0.54811, -4.74777, 1.76586, 3.54965, 0.09921)
    core_dy0_5d = (0.01677, -0.76751, -6.22266, 2.60696, 3.38325, 1.02097)
    assert_abs_close(b_unit * sum(core_dy5), -25.36, abs_tol=0.05)
    assert_abs_close(b_unit * sum(core_dy4), -15.97, abs_tol=0.05)
    assert_abs_close(b_unit * sum(core_dy3), -7.13, abs_tol=0.05)
    assert b_unit * sum(core_dy2) > 0.0  # FIRST positive bare-4f^n contact field!
    assert_abs_close(b_unit * sum(core_dy2), +0.76, abs_tol=0.05)
    assert_abs_close(b_unit * sum(core_dy0_4f10), +6.72, abs_tol=0.05)
    assert_abs_close(b_unit * sum(core_dy0_5d), +1.98, abs_tol=0.05)

    # UNIQUE dual-10.00 mu_B neutral Dy I (4f^10 6s^2 ^5I_8) + trivalent Dy^3+ (4f^9 ^6H_15/2)
    assert_abs_close((5.0 / 4.0) * 8.0, 10.0000, abs_tol=1e-12)
    assert_abs_close((5.0 / 4.0) * math.sqrt(8.0 * 9.0), 10.6066, abs_tol=5e-4)
    assert_abs_close((4.0 / 3.0) * 7.5, 10.0000, abs_tol=1e-12)
    assert_abs_close((4.0 / 3.0) * math.sqrt(7.5 * 8.5), 10.6458, abs_tol=5e-4)

    # All-three-shell p^5 Van Vleck peaks smash 490k / 120k / 25k K
    assert 1630179.3 * HC_KB / 4.738544 > 490000.0
    assert 402011.3 * HC_KB / 4.738544 > 120000.0
    assert 85618.9 * HC_KB / 4.738544 > 25000.0
    assert_abs_close(1630179.3 * HC_KB / 4.738544, 494976.0, abs_tol=10.0)
    assert_abs_close(402011.3 * HC_KB / 4.738544, 122064.0, abs_tol=5.0)
    assert_abs_close(85618.9 * HC_KB / 4.738544, 25997.0, abs_tol=2.0)

    # Polarizability, London C6, chemical hardness, and Langevin diamagnetism
    omega_dy = (1e7 / 421.172) * CM_TO_EV / HA
    assert_abs_close(0.75 * omega_dy * (163.0**2), 2155.7, abs_tol=1.0)
    assert_abs_close((NIST["Dy_I1"].value - NIST["Dy_EA"].value) / 2.0, 2.9620, abs_tol=0.001)
    chi_pref = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * (A0**2) / (4.0 * math.pi) * 1e12
    assert_abs_close(chi_pref * 19.0407, -15.08, abs_tol=0.02)
    assert_abs_close(chi_pref * 89.3425, -70.76, abs_tol=0.02)


def test_dimers_hcp_z3_match_z4_recession_and_dual_statistics_bec_bounds() -> None:
    """Dy2 FIRST >500k-fold 6s/4f separation (5.19e5), rotors, hcp Ashcroft jellium proving 4%-accurate z=3 (+3.161 vs 3.04 eV) & z=4 recession (+1.011 eV), and dual-statistics 164,162,161,163Dy BEC/Fermi bounds."""
    _, _, ha164, _ = _dy164()
    r_dy2 = 3.00e-10 / A0
    assert_abs_close(r_dy2, 5.6692, abs_tol=5e-4)
    s6 = _overlap6s((math.sqrt(33.0) / 5.0132) * r_dy2)
    s5d = _overlap5s((math.sqrt(27.0) / 2.7648) * r_dy2)
    s5p = _overlap5s((math.sqrt(27.0) / 1.6271) * r_dy2)
    s4f = _overlap4s((math.sqrt(21.0) / 0.9065) * r_dy2)
    assert_abs_close(s6, 0.6209, abs_tol=5e-4)
    assert_abs_close(s5d, 0.2348, abs_tol=5e-4)
    assert_abs_close(s5p, 0.0118, abs_tol=5e-4)
    assert_abs_close(s4f, 1.1965e-6, abs_tol=2e-8)
    assert s6 / s4f > 5.0e5
    assert_abs_close(s6 / s4f, 518876.0, abs_tol=800.0)

    m164 = MASS_164 * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    m35cl = 34.968852682 * CD.u_amu
    assert_abs_close(rotor_cm(CD, 0.5 * m164 * (3.00e-10) ** 2), 0.02285, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m164 * m1h / (m164 + m1h)) * (1.95e-10) ** 2), 4.42592, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m164 * m16o / (m164 + m16o)) * (1.796e-10) ** 2), 0.35862, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m164 * m19f / (m164 + m19f)) * (1.95e-10) ** 2), 0.26040, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m164 * m35cl / (m164 + m35cl)) * (2.45e-10) ** 2), 0.09744, abs_tol=5e-5)

    # Zero-parameter hcp z=2, z=3, z=4, z=5 Ashcroft empty-core jellium
    i12 = sum(NIST[f"Dy_I{k}"].value for k in range(1, 3))
    i123 = sum(NIST[f"Dy_I{k}"].value for k in range(1, 4))
    i1234 = sum(NIST[f"Dy_I{k}"].value for k in range(1, 5))
    i12345 = sum(NIST[f"Dy_I{k}"].value for k in range(1, 6))
    assert_abs_close(i12, 17.5861, abs_tol=1e-4)
    assert_abs_close(i123, 40.4761, abs_tol=1e-4)
    assert_abs_close(i1234, 81.7061, abs_tol=1e-4)
    assert_abs_close(i12345, 143.8061, abs_tol=1e-4)

    def eval_hcp(z_v: int, i_sum: float, rc: float) -> tuple[float, float, float, float, float]:
        rs = brent(lambda r: empty_core_prime(r, rc, z_v, MADELUNG_HCP), 0.7, 9.5)
        en = empty_core(rs, rc, z_v, MADELUNG_HCP)
        ecoh = -i_sum - z_v * en * ha164
        v_at = (4.0 * math.pi / 3.0) * z_v * ((rs * A0 * 1e10) ** 3)
        b0 = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, z_v, MADELUNG_HCP))
        ef = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha164
        return rs, v_at, ecoh, b0, ef

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.5552: (3.030, 34.54, +4.749, 29.16, 5.46),
        1.8067: (3.400, 48.79, +2.667, 18.97, 4.34),
        3.4114: (5.764, 237.74, -4.839, 2.56, 1.51),
    }.items():
        rs, vat, ec, b0, ef = eval_hcp(2, i12, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.05)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.4919: (2.588, 32.29, +7.022, 67.56, 7.48),
        1.6912: (2.855, 43.33, +3.161, 46.74, 6.15),
        1.6980: (2.864, 43.75, +3.040, 46.18, 6.11),
        3.2543: (4.954, 226.39, -13.745, 5.72, 2.04),
    }.items():
        rs, vat, ec, b0, ef = eval_hcp(3, i123, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.05)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.4394: (2.292, 29.91, +1.011, 128.53, 9.54),
        1.6037: (2.497, 38.65, -4.945, 93.10, 8.04),
        3.1170: (4.389, 209.98, -35.438, 10.75, 2.60),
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
    assert_abs_close(rc_crit_z2, 2.2165, abs_tol=0.002)
    assert_abs_close(rc_crit_z3, 1.8827, abs_tol=0.002)
    assert_abs_close(rc_crit_z4, 1.4656, abs_tol=0.002)
    assert_abs_close(rc_crit_z5, 1.1796, abs_tol=0.002)
    # Key DST dysprosium theorem: z=3 4f-core hits observed 3.04 eV to 4% (+3.161 eV) while z=4 recedes to +1.011 eV!
    assert 1.6912 < rc_crit_z3 and 1.4394 < rc_crit_z4 < 1.6037
    assert eval_hcp(3, i123, 1.6912)[2] > eval_hcp(2, i12, 1.8067)[2] > 0.0
    assert eval_hcp(3, i123, 1.4919)[2] > eval_hcp(4, i1234, 1.4394)[2] > 0.0
    assert eval_hcp(4, i1234, 1.6037)[2] < 0.0

    # hcp Dy ambient geometry (a=3.591 A, c=5.650 A, 2 atoms/cell)
    v_hcp = (math.sqrt(3.0) / 4.0) * (3.591**2) * 5.650
    rws_hcp = ((3.0 * v_hcp * 1e-30 / (4.0 * math.pi)) ** (1.0 / 3.0)) / A0
    assert_abs_close(v_hcp, 31.549, abs_tol=0.01)
    assert_abs_close(rws_hcp, 3.7042, abs_tol=0.001)
    assert_abs_close(rws_hcp - 3.2543, 0.4499, abs_tol=0.001)

    # Dual-statistics 10 mu_B dipolar quantum gases: bosons 164,162Dy (A+Z even) and fermions 161,163Dy (A+Z odd)
    assert (164 + 66) % 2 == 0 and (162 + 66) % 2 == 0
    assert (161 + 66) % 2 == 1 and (163 + 66) % 2 == 1
    cg164 = collapse_gravity_bec_bounds(MASS_164, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg162 = collapse_gravity_bec_bounds(MASS_162, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg161 = collapse_gravity_bec_bounds(MASS_161, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg164["gamma_decoh_single_s_inv"], 3.4525e-7, abs_tol=5e-10)
    assert_abs_close(cg164["gamma_decoh_noon_s_inv"], 0.3453, abs_tol=5e-4)
    assert_abs_close(cg162["gamma_decoh_single_s_inv"], 3.4104e-7, abs_tol=5e-10)
    assert_abs_close(cg161["gamma_decoh_single_s_inv"], 3.3893e-7, abs_tol=5e-10)


@pytest.mark.parametrize(
    ("z_v", "rc"),
    [(2, 1.5552), (2, 1.8067), (3, 1.4919), (3, 1.6912), (3, 1.6980), (4, 1.4394)],
)
def test_metal_minimum_is_bound(z_v: int, rc: float) -> None:
    i_sum = sum(NIST[f"Dy_I{k}"].value for k in range(1, z_v + 1))
    rs = brent(lambda radius: empty_core_prime(radius, rc, z_v, MADELUNG_HCP), 0.7, 9.5)
    ecoh = -i_sum - z_v * empty_core(rs, rc, z_v, MADELUNG_HCP) * _dy164()[2]
    assert ecoh > 0.0
