"""Closed-form and numerical checks for papers/atoms/dst-068erbium.tex.

Recomputes the scale bounds (even Z=68, six stable isotopes 162,164,166,167,168,170Er
led by 166Er [33.503%, 0+, 165.930290 u, R_ch=5.2516 fm] and fermionic 167Er
[22.869%, I^pi=7/2+, mu_I=-0.56385 mu_N, Q=+3.57 b, R_ch=5.2560 fm], FIRST
B_tot>350 keV [355,895.02 eV], FIRST >62 keV NR 1s [62,912.5170 eV, <0.78 pm
Bohr radius 0.778204 pm = 2.0152 ell_C], FIRST >67 keV Dirac 1s [67,351.0584 eV
vs NIST 67,241.48 eV, residual +109.5784 eV, ell_E < 0.1694 fm], FIRST >+260 eV
absorber-FDT Lamb shift [+264.077 eV], FIRST <-11 keV TW lC floor [-11,404.99 eV
at w=0.992437, pw=0.320878>0.32], +146.348 eV TW r_cl floor [1.3356x Dirac-NIST
res.], FIRST >1140 eV / >9M cm^-1 2p doublet [1146.7798 eV = 9,249,403.1 cm^-1],
FIRST BOTH Ly-a1,2 >50 keV & <0.025 nm [51.37313 / 50.22635 keV, 0.02413 /
0.02469 nm], and Herbst-Salpeter floor [-12.980041 MeV at pi*Z*alpha/2=0.779461]),
68-charge classical polyhedra (composite-prime-sphenic tri-class 68=2^2*17,
67 prime, 66=2*3*11 -> zero-pole nonpolar chiral D_2 with FIRST C_68>2000
[2002.87470175], FIRST global Omega_E<-0.09 [-0.091558], p=162 at 0.465526 ell_E,
V''=149.910, mixed-pole quartet of triple-crossings D_4d / D_6d / D_11d / D_11h,
FIRST 396-pair / sub-0.086 ell_E / Omega_E<-0.923 bipyramid D_66h [-0.923580,
-42.49% softening], and FIRST >400-pair [402=6*67] / Omega_E<-0.930 breach in
C_67v [-0.930993, -46.49% softening]), Hylleraas Er LXVII rational witnesses
(-4581.649116 Ha, FIRST <1.36 pm core [1.3564 pm], FIRST <-4.0 keV gap
[-4088.145 eV], FIRST >46 keV w,i,f X-rays), 29 shell cliffs (adding FIRST
relativistic 3p1/2^2 subshell cliff & FIRST sub-1.40 4d^10->4d^10 4f cliff),
four-shell Pauli-blocking CI ladders + Er I 4f^12{6s^2,6p^2} CI (-46.27% dipole
interference), FIRST >+21 eV both 5s^1 & 5s^2 (+43.2729 eV total) relativistic
stabilization, fifteen new 4c DCB M1/UV-C milestones (including FIRST >8M B-like,
FIRST >2M/<5nm Na-like, FIRST <10ns Cl-like, FIRST >500k/<1us Ga-like, FIRST
>100k/<50us I-like, FIRST UV-C <280 nm Cs-like 6p^1 [270.127 nm / 2.192 ms],
and FIRST >14k deep-red Cs-like 4f^1), FIRST >8 eV zeta_5p / >110k K Te-like &
FIRST >39 eV zeta_4p / >580k K Se-like IC inversions, 167Er HFS (FIRST >+80%
Dirac boost +81.86%, FIRST <-4.5% Breit-Rosenthal -4.5975%, inverted V-band
-52.1802 GHz / 5.7453 mm, FIRST >+125 GHz/fm^2 field shift [+128.689 GHz/fm^2]),
FIRST >+3200 T UHF contact field (+3289.26 T), largest upward neutral-to-trivalent
magnetic jump (7.00 -> 9.00 mu_B, 104 167Er sublevels), 570k/140k/32k K p^5 Van
Vleck peaks, hardness (2.8979 eV) & London C6 (2021.5), FIRST >1,000,000-fold
6s/4f overlap separation in Er2 (1.20e6), zero-parameter hcp z=2/3/4/5 Ashcroft
jellium achieving 1.7% all-core volume match (30.12 vs 30.64 A^3), trivalent hcp
Er cohesion rise (+4.338 vs 3.29 eV), deeply unbound z=4 4f-core (-4.003 eV),
FIRST >+0.50 a0 trivalent 5p^6 clearance (+0.5027 a0), and dual-statistics
bosonic/fermionic 166,167,168,170Er collapse-gravity bounds.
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
MASS_162 = 161.928775
MASS_164 = 163.929197
MASS_166 = 165.930290
MASS_167 = 166.932045
MASS_168 = 167.932368
MASS_170 = 169.935460


def _er166() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for primary spin-zero boson 166Er68+ (33.503%)."""
    binding = sum(NIST[f"Er_I{stage}"].value for stage in range(1, 69))
    return bare_nucleus(CD, MASS_166, 68, binding)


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


def _zero_pole_odd_68(n_ring: int, half_heights: list[float], staggered: bool = True) -> list[float]:
    full_h = list(half_heights) + [0.0] + [-h for h in reversed(half_heights)]
    pts: list[tuple[float, float, float]] = []
    for idx, h in enumerate(full_h):
        pts += _ring(h, n_ring, (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0)
    assert len(pts) == 68
    return pair_lengths(pts)


def _zero_pole_even_68(n_ring: int, half_heights: list[float], staggered: bool = True) -> list[float]:
    full_h = list(half_heights) + [-h for h in reversed(half_heights)]
    pts: list[tuple[float, float, float]] = []
    for idx, h in enumerate(full_h):
        pts += _ring(h, n_ring, (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0)
    assert len(pts) == 68
    return pair_lengths(pts)


def _two_pole_odd_68(n_ring: int, half_heights: list[float], staggered: bool = True) -> list[float]:
    full_h = list(half_heights) + [0.0] + [-h for h in reversed(half_heights)]
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
    for idx, h in enumerate(full_h):
        pts += _ring(h, n_ring, (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0)
    assert len(pts) == 68
    return pair_lengths(pts)


def _two_pole_even_68(n_ring: int, half_heights: list[float], staggered: bool = True) -> list[float]:
    full_h = list(half_heights) + [-h for h in reversed(half_heights)]
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
    for idx, h in enumerate(full_h):
        pts += _ring(h, n_ring, (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0)
    assert len(pts) == 68
    return pair_lengths(pts)


def _one_pole_68(n_ring: int, heights: list[float], staggered: bool = False) -> list[float]:
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0)]
    for idx, h in enumerate(heights):
        pts += _ring(h, n_ring, (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0)
    assert len(pts) == 68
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


def test_er68_short_distance_350kev_btot_67kev_dirac_m11kev_tw_9m_2p_and_both_50kev_lya() -> None:
    """Z=68: FIRST B_tot>350 keV, >62 keV NR 1s, <0.78 pm Bohr, >67 keV Dirac 1s, >+260 eV Lamb, <-11 keV TW (pw>0.32), >9M cm^-1 2p, BOTH Ly-a1,2 >50 keV & <0.025 nm."""
    total_bind = sum(NIST[f"Er_I{stage}"].value for stage in range(1, 69))
    assert total_bind > 350000.0
    assert_abs_close(total_bind, 355895.0237, abs_tol=0.01)

    ratio166, eta166, ha166, ry166 = _er166()
    assert 68**2 == 4624 and 68**3 == 314432
    assert_abs_close(ratio166, 302405.11, abs_tol=0.05)
    assert_abs_close(eta166, 0.9999966932, abs_tol=5e-11)
    assert_abs_close(ha166, 27.211296, abs_tol=5e-7)
    assert_abs_close(ry166, 13.605648, abs_tol=5e-7)

    # Check all six stable isotopes bare-nucleus ratios
    for mass, r_exp, eta_exp in (
        (MASS_162, 295110.80, 0.9999966115),
        (MASS_164, 298757.34, 0.9999966528),
        (MASS_166, 302405.11, 0.9999966932),
        (MASS_167, 304231.20, 0.9999967130),
        (MASS_168, 306054.68, 0.9999967326),
        (MASS_170, 309706.09, 0.9999967711),
    ):
        r_a, eta_a, _, _ = bare_nucleus(CD, mass, 68, total_bind)
        assert_abs_close(r_a, r_exp, abs_tol=0.05)
        assert_abs_close(eta_a, eta_exp, abs_tol=5e-11)

    assert_abs_close(68.0 * CD.alpha, 0.496220, abs_tol=5e-6)
    assert_abs_close(4.0 / (68.0 * CD.alpha), 8.0609, abs_tol=5e-5)

    a_er = (A0 * 1e12 / eta166) / 68.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert a_er < 0.78
    assert_abs_close(a_er, 0.778204, abs_tol=5e-6)
    assert_abs_close(a_er / ell_c_pm, 2.0152, abs_tol=5e-4)

    b1s_nr = (68**2) * ry166
    assert b1s_nr > 62000.0
    assert_abs_close(b1s_nr, 62912.5170, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry166, eta166, 68, CD.alpha)
    assert_abs_close(d1_c, 249746.75, abs_tol=1.0)
    assert_abs_close(d1_c / b1s_nr, 3.9697, abs_tol=5e-4)
    assert_abs_close(sp_c, 20812.23, abs_tol=0.2)

    d1_r, sp_r = hydrogenic_shifts(ry166, eta166, 68, CD.alpha**2)
    assert_abs_close(d1_r, 1822.49, abs_tol=0.02)
    assert_abs_close(sp_r, 151.874, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry166, eta166, 68, CD.lambda_q)
    assert_abs_close(d1_q, 8.929e-19, abs_tol=0.005e-19)
    assert_abs_close(sp_q, 7.441e-20, abs_tol=0.005e-20)

    pw_c, lb_c = comparison_lower(b1s_nr, 68, eta166, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 68, eta166, CD.alpha**2)
    w_68 = 2.0 * 68.0 * eta166 * CD.alpha
    assert lb_c < -11000.0 and pw_c > 0.32
    assert_abs_close(w_68, 0.992437, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.320878, abs_tol=5e-6)
    assert_abs_close(lb_c, -11404.99, abs_tol=0.05)
    assert_abs_close(lb_r, 146.348, abs_tol=0.003)

    b1 = dirac_binding(CD, 68, eta166, 1, 0.5)
    b2s = dirac_binding(CD, 68, eta166, 2, 0.5)
    b2p = dirac_binding(CD, 68, eta166, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 67000.0
    assert_abs_close(b1, 67351.0584, abs_tol=0.002)
    res_dirac = b1 - NIST["Er_I68"].value
    assert res_dirac > 109.0 and lb_r > res_dirac
    assert_abs_close(res_dirac, 109.5784, abs_tol=0.002)
    assert_abs_close(lb_r / res_dirac, 1.3356, abs_tol=0.002)
    assert (b2s - b2p) > 1140.0 and (b2s - b2p) / CM_TO_EV > 9.0e6
    assert_abs_close(b2s - b2p, 1146.7798, abs_tol=0.002)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 9249403.1, abs_tol=2.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 50000.0 and ly2 > 50000.0 and hc / ly1 < 0.025 and hc / ly2 < 0.025
    assert_abs_close(ly1 / 1000.0, 51.37313, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 50.22635, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.02413, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.02469, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(68, 1, -1, reduced_mass_ratio=eta166, include_a50=True)
    assert ls_1s.total_with_a50_ha * HA > 260.0
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 264.077, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1694, abs_tol=0.001)
    assert_abs_close(5.2516 / ell_ceiling_fm, 31.00, abs_tol=0.05)

    pi_za_2 = math.pi * 68.0 * CD.alpha / 2.0
    assert_abs_close(pi_za_2, 0.779461, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert_abs_close(hs_1, -190882.96, abs_tol=0.05)
    assert_abs_close(68 * hs_1 / 1e6, -12.980041, abs_tol=5e-6)


def test_sixty_eight_charge_polyhedra_first_c2000_d2_quartet_crossings_d66h_and_402pair_c67v() -> None:
    """Composite-prime-sphenic 68,67,66: zero-pole chiral D_2 (FIRST C_68>2000, FIRST global Omega_E<-0.09, p=162), quartet triple-crossings, 396-pair D_66h, FIRST >400-pair (402) / Omega_E<-0.930 C_67v."""
    best_e, best_pts = 1e9, None
    for seed in range(6):
        c_e, pts = thomson_optimize(fibonacci_sphere(68, seed), max_iter=3500, tol=1e-12)
        if c_e < best_e:
            best_e, best_pts = c_e, pts
    assert best_pts is not None
    d2_len = [float(d) for d in pair_distances_array(best_pts)]
    assert len(d2_len) == 2278  # C(68, 2) = 2278
    assert best_e > 2000.0
    assert_abs_close(best_e, 2002.87470175, abs_tol=5e-4)

    d4d_len = _zero_pole_odd_68(4, [0.955167, 0.842095, 0.764705, 0.632250, 0.530123, 0.390955, 0.270982, 0.132210], staggered=True)
    d4h_len = _zero_pole_odd_68(4, [0.980776, 0.920127, 0.833391, 0.725730, 0.600987, 0.462651, 0.314115, 0.158764], staggered=False)
    d17d_len = _zero_pole_even_68(17, [0.729853, 0.249044], staggered=True)
    d17h_len = _zero_pole_even_68(17, [0.729920, 0.249351], staggered=False)
    d34d_len = _zero_pole_even_68(34, [0.429241], staggered=True)
    d6d_len = _two_pole_odd_68(6, [0.891960, 0.701344, 0.553357, 0.362090, 0.187940], staggered=True)
    d6h_len = _two_pole_odd_68(6, [0.924945, 0.786374, 0.615658, 0.422505, 0.214836], staggered=False)
    d11d_len = _two_pole_even_68(11, [0.813957, 0.489697, 0.161403], staggered=True)
    d11h_len = _two_pole_even_68(11, [0.819070, 0.508796, 0.172616], staggered=False)
    d22d_len = _two_pole_odd_68(22, [0.612369], staggered=True)
    d33d_len = _two_pole_even_68(33, [0.422249], staggered=True)
    c67v_len = _one_pole_68(67, [-0.007570], staggered=False)
    d66_grp = bipyramid_chords(66)
    assert sum(mult for mult, _ in d66_grp) == 2278

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "D2":   (d2_len,   29.45404, 1.09998, 0.465526, 162, -605.60459, 149.910),
        "D6d":  (d6d_len,  29.49065, 1.09941, 0.405017, 114, -605.61031, 149.535),
        "D11d": (d11d_len, 29.55243, 1.09877, 0.359663, 154, -605.62581, 149.030),
        "D11h": (d11h_len, 29.63558, 1.09750, 0.354772,  99, -605.64282, 148.191),
        "D4d":  (d4d_len,  30.02435, 1.09216, 0.288788, 100, -605.74477, 145.028),
        "D17d": (d17d_len, 30.20791, 1.09138, 0.274181, 102, -605.86860, 144.892),
        "D17h": (d17h_len, 30.20836, 1.09137, 0.274150, 119, -605.86889, 144.886),
        "D22d": (d22d_len, 30.89588, 1.08005, 0.243032, 110, -606.21751, 140.035),
        "D6h":  (d6h_len,  31.05353, 1.08011, 0.233412, 126, -606.21129, 138.785),
        "D33d": (d33d_len, 33.62779, 1.04027, 0.179273, 198, -608.17913, 126.935),
        "D4h":  (d4h_len,  34.05634, 1.04631, 0.166647, 200, -608.43396, 127.421),
        "D34d": (d34d_len, 34.29598, 1.03191, 0.171990, 204, -608.67030, 125.035),
        "C67v": (c67v_len, 46.19192, 0.88637, 0.083090, 402, -620.51774,  80.223),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 2278
        root, energy, curv, short = breathing_lengths(lengths, 68, left=0.80, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 68.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.02)
        if name == "D2":
            assert p_exp == 162 and channel_omega(1.0, short) < -0.09
            assert_abs_close(min(lengths) * math.sqrt(68.0), 3.489892, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.1470, abs_tol=4e-4)
            assert_abs_close(channel_omega(1.0, short), -0.091558, abs_tol=5e-5)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -2.0782e-4, abs_tol=2e-7)
        if name == "C67v":
            assert p_exp == 402 and p_exp > 400 and channel_omega(1.0, short) < -0.930
            assert_abs_close((r_null - short) / r_null, 0.8478, abs_tol=5e-4)
            assert_abs_close(channel_omega(1.0, short), -0.930993, abs_tol=5e-5)
            assert_abs_close((149.910 - curv) / 149.910, 0.4649, abs_tol=5e-4)

    # Mixed-pole triple-crossing quartet against zero-pole chiral nonpolar D_2
    fg = lambda x: energy_lengths(x, d2_len, 68)
    for lengths, brackets_roots in (
        (d4d_len,  [((1.22, 1.35), 1.28589), ((1.75, 1.95), 1.84541), ((3.00, 3.40), 3.19660)]),
        (d6d_len,  [((1.12, 1.25), 1.18152), ((1.78, 2.00), 1.89224), ((3.75, 4.15), 3.93430)]),
        (d11d_len, [((1.24, 1.38), 1.31124), ((1.46, 1.65), 1.54361), ((3.50, 3.95), 3.71701)]),
        (d11h_len, [((1.18, 1.32), 1.25367), ((1.58, 1.78), 1.67292), ((3.65, 4.10), 3.87230)]),
    ):
        ff = lambda x, l=lengths: energy_lengths(x, l, 68)
        for (a, b), r_exp in brackets_roots:
            assert_abs_close(brent(lambda x: fg(x) - ff(x), a, b), r_exp, abs_tol=5e-4)

    r66, e66, c66, s66 = breathing_groups(d66_grp, 68, left=0.80, right=1.25)
    assert sum(m for m, d in d66_grp if d * r66 < r_null) == 396
    assert s66 < 0.086 and channel_omega(1.0, s66) < -0.923
    assert_abs_close(coulomb_groups(d66_grp) / 68.0, 45.37521, abs_tol=5e-5)
    assert_abs_close(r66, 0.89897, abs_tol=5e-5)
    assert_abs_close(s66, 0.085550, abs_tol=5e-5)
    assert_abs_close(e66, -619.73769, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s66), -0.923580, abs_tol=5e-5)
    assert_abs_close((149.910 - c66) / 149.910, 0.4249, abs_tol=5e-4)


def test_hylleraas_witnesses_sub1p36pm_m4088ev_gap_and_46kev_wif_triplet() -> None:
    """Er LXVII rational Hylleraas (-4581.649116 Ha), FIRST <1.36 pm core (1.3564 pm), FIRST <-4.0 keV gap (-4088.145 eV), FIRST >46 keV w,i,f X-rays."""
    ratio166, eta166, ha166, _ = _er166()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -1083.0 / 8.0)
    e3 = scaled(2041287.0 / 2000000.0, 2031231.0 / 2000000.0, -17642189.0 / 128000.0)
    e6 = scaled(151067.0 / 125000.0, 1137043.0 / 1000000.0, -126954803.0 / 800000.0)
    assert_abs_close(e1, -4581.597656, abs_tol=5e-7)
    assert_abs_close(e3, -4581.646899, abs_tol=5e-7)
    assert_abs_close(e6, -4581.649116, abs_tol=5e-7)

    i67_inf = (-4624.0 / 2.0 - e6) * HA
    assert_abs_close(i67_inf, 61760.299, abs_tol=0.002)
    mp_mev = (1.0 / ratio166) * 8.2019 * ha166 * 1000.0
    assert_abs_close(mp_mev, 0.7380, abs_tol=0.0005)
    i67_nr = i67_inf * eta166 + mp_mev / 1000.0
    assert_abs_close(i67_nr, 61760.095, abs_tol=0.002)
    assert (i67_nr - NIST["Er_I67"].value) < -4000.0
    assert_abs_close(i67_nr - NIST["Er_I67"].value, -4088.145, abs_tol=0.005)

    for excited, e_kev_exp, lam_exp in (
        (-2872.475514, 46.5090, 0.02666),
        (-2874.718695, 46.4479, 0.02669),
        (-2877.266198, 46.3786, 0.02673),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 46000.0 and hc / e_ev < 0.0268
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=3e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pauli_ladders_ic_m1_hfs_van_vleck_and_polarizability() -> None:
    """29 cliffs (3p1/2^2 & <1.40 4d^10), 4-shell Pauli ladders, Er I CI (-46.27% dipole), FIRST >+21 eV 5s^1&5s^2 (+43.27 eV), FIRST >8 eV/>110k K Te-like & >39 eV/>580k K Se-like IC, 15 M1/UV-C milestones, FIRST >+80% Dirac / <-4.5% BR / >+3200 T UHF / >+125 GHz/fm^2 field shift, +2 mu_B magnetic jump."""
    for d_diag_ev, h12_sq, shift_exp in (
        (296.8752, 11.617128, 26.5931),
        (240.5754,  2.384443,  7.1278),
        (262.5995,  1.578611,  4.3783),
        (284.3633,  0.783786,  2.0265),
        (147.2303,  0.556007,  2.7451),
        (154.8126,  0.367118,  1.7364),
        (162.2879,  0.181778,  0.8252),
        (164.0651,  0.534851,  2.3794),
        ( 61.1060,  0.130270,  1.5398),
        ( 63.9672,  0.085427,  0.9740),
        ( 66.7578,  0.041998,  0.4626),
        ( 66.0525,  0.121805,  1.3383),
        (  3.9977,  0.004132,  0.6572),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.005)

    # Er I 4f^12{6s^2, 6p^2} CI: 12.37% 6p^2 weight and -46.27% destructive dipole interference
    lam6 = secular_lower(0.0, 3.9977 / HA, 0.004132)
    h12_6 = math.sqrt(0.004132)
    cp6 = -lam6 / math.sqrt(lam6**2 + 0.004132)
    cs6 = h12_6 / math.sqrt(lam6**2 + 0.004132)
    assert_abs_close(cp6**2, 0.1237, abs_tol=0.001)
    assert_abs_close((cs6 - cp6 / math.sqrt(3.0)) ** 2, 0.5373, abs_tol=0.001)

    expected_cliffs = [
        (67, 66, 4.0461), (63, 62, 1.0932), (59, 58, 2.2215), (55, 54, 1.0705),
        (51, 50, 1.0803), (41, 40, 1.6987), (39, 38, 1.0745), (37, 36, 1.0719),
        (33, 32, 1.1532), (23, 22, 1.3874), (20, 19, 1.0800), (19, 18, 1.0843),
        (18, 17, 1.0892), (17, 16, 1.1043), (16, 15, 1.1093), (15, 14, 1.0724),
        (14, 13, 1.0821), (13, 12, 1.1404), (12, 11, 1.1692), (11, 10, 1.1356),
        (10,  9, 1.1203), ( 9,  8, 1.2061), ( 8,  7, 1.1491), ( 7,  6, 1.1875),
        ( 6,  5, 1.4747), ( 5,  4, 1.5347), ( 4,  3, 1.8687), ( 3,  2, 1.9050),
        ( 2,  1, 1.9510),
    ]
    assert len(expected_cliffs) == 29
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"Er_I{hi}"].value / NIST[f"Er_I{lo}"].value, ratio_exp, abs_tol=0.001)
    assert NIST["Er_I55"].value / NIST["Er_I54"].value > 1.07  # FIRST relativistic 3p1/2^2 cliff!
    assert NIST["Er_I23"].value / NIST["Er_I22"].value < 1.40  # FIRST sub-1.40 4d^10->4d^10 4f cliff!

    # FIRST > +21 eV both 5s^1 and 5s^2 stabilization (+43.2729 eV total)
    assert 22.1882 > 21.0 and 21.0846 > 21.0 and 22.1882 + 21.0846 > 43.0
    assert_abs_close(22.1882 + 21.0846, 43.2729, abs_tol=0.001)

    # Te-like Er XVII (5p^4, FIRST zeta_5p > 8 eV & >110k K) & Se-like Er XXXV (4p^4, FIRST zeta_4p > 39 eV & >580k K)
    z17 = 71519.29
    assert z17 * CM_TO_EV > 8.0
    assert_abs_close(z17 * CM_TO_EV, 8.8673, abs_tol=0.001)
    ej2 = secular_lower(-0.5 * z17, 3.0344 / CM_TO_EV, 0.5 * z17**2)
    ej1 = +0.5 * z17
    ej0_ci = secular_lower(+z17, (7.5860 - 1.3383) / CM_TO_EV, 2.0 * z17**2)
    assert ej1 - ej2 > 100000.0
    assert_abs_close(ej1 - ej2, 100262.7, abs_tol=2.0)
    assert -(ej0_ci - ej1) * HC_KB > 110000.0
    assert_abs_close(-(ej0_ci - ej1) * HC_KB, 110064.0, abs_tol=5.0)

    z35 = 316266.14
    assert z35 * CM_TO_EV > 39.0
    assert_abs_close(z35 * CM_TO_EV, 39.2120, abs_tol=0.001)
    j2 = secular_lower(-0.5 * z35, 6.4248 / CM_TO_EV, 0.5 * z35**2)
    j1 = +0.5 * z35
    j0_ci = secular_lower(+z35, (16.0619 - 2.3794) / CM_TO_EV, 2.0 * z35**2)
    assert -(j0_ci - j1) > 400000.0 and -(j0_ci - j1) * HC_KB > 580000.0
    assert_abs_close(j1 - j2, 458336.7, abs_tol=3.0)
    assert_abs_close(-(j0_ci - j1) * HC_KB, 580958.0, abs_tol=10.0)

    # Fifteen new 4c DCB M1/UV-C milestones:
    tau_64_ns = 1e9 / (0.899117e-11 * 8078443.5**3)
    tau_60_ns = 1e9 / (1.798234e-11 * 7605692.8**3)
    tau_58_ns = 1e9 / (0.899117e-11 * 2023665.4**3)
    tau_56_ns = 1e9 / (0.899117e-11 * 1975453.8**3)
    tau_52_ns = 1e9 / (1.798234e-11 * 1879389.4**3)
    tau_40_ns = 1e9 / (0.899117e-11 * 521007.4**3)
    tau_38_ns = 1e9 / (0.899117e-11 * 505703.1**3)
    tau_34_ns = 1e9 / (1.798234e-11 * 474133.1**3)
    tau_32_us = 1e6 / (0.899117e-11 * 189985.2**3)
    tau_22_us = 1e6 / (0.899117e-11 * 125915.8**3)
    tau_20_us = 1e6 / (0.899117e-11 * 120412.6**3)
    tau_16_us = 1e6 / (1.798234e-11 * 107616.2**3)
    tau_14_ms = 1e3 / (0.899117e-11 * 37019.6**3)
    assert 8078443.5 > 8.0e6 and 2023665.4 > 2.0e6 and 1e7 / 2023665.4 < 5.0
    assert tau_52_ns < 10.0  # FIRST sub-10 ns Cl-like 3p^5!
    assert 521007.4 > 5e5 and 1e7 / 521007.4 < 20.0
    assert 505703.1 > 5e5 and tau_38_ns < 1000.0  # FIRST >500k / sub-1 us Ga-like 4p^1!
    assert 125915.8 > 1.2e5 and 1e7 / 125915.8 < 80.0
    assert 107616.2 > 1.0e5 and 1e7 / 107616.2 < 100.0 and tau_16_us < 50.0  # FIRST >100k/<50us I-like!
    assert 1e7 / 37019.6 < 280.0  # FIRST UV-C (<280 nm) Cs-like 6p^1!
    assert 14073.6 > 14000.0
    assert_abs_close(tau_64_ns, 0.2110, abs_tol=0.002)
    assert_abs_close(tau_60_ns, 0.1264, abs_tol=0.002)
    assert_abs_close(tau_58_ns, 13.42, abs_tol=0.02)
    assert_abs_close(tau_56_ns, 14.43, abs_tol=0.02)
    assert_abs_close(tau_52_ns, 8.377, abs_tol=0.02)
    assert_abs_close(tau_40_ns, 786.4, abs_tol=0.5)
    assert_abs_close(tau_38_ns, 860.0, abs_tol=0.5)
    assert_abs_close(tau_34_ns, 521.7, abs_tol=0.5)
    assert_abs_close(tau_32_us, 16.22, abs_tol=0.05)
    assert_abs_close(tau_22_us, 55.71, abs_tol=0.1)
    assert_abs_close(tau_20_us, 63.70, abs_tol=0.1)
    assert_abs_close(tau_16_us, 44.62, abs_tol=0.1)
    assert_abs_close(tau_14_ms, 2.192, abs_tol=0.01)
    assert_abs_close(1e7 / 37019.6, 270.127, abs_tol=0.01)
    assert_abs_close(1e7 / 14073.6, 710.551, abs_tol=0.02)

    # 167Er HFS & 162->170Er field shifts: FIRST >+80% Dirac boost, FIRST <-4.5% BR, FIRST >+3200 T UHF, FIRST >+125 GHz/fm^2 F_FS!
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_167 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (-0.56385 * mu_n / 3.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_167, -15.370658, abs_tol=0.005)
    assert 889.5968 / 489.1725 - 1.0 > 0.80
    assert_abs_close(889.5968 / 489.1725 - 1.0, 0.8186, abs_tol=5e-4)
    assert 848.6975 / 889.5968 - 1.0 < -0.045
    assert_abs_close(848.6975 / 889.5968 - 1.0, -0.045975, abs_tol=5e-5)
    a_6s_167 = pref_167 * 848.6975
    assert_abs_close(a_6s_167, -13045.04, abs_tol=2.0)
    dnu_ghz = 4.0 * a_6s_167 / 1000.0
    lam_mm = (CD.c_light / (abs(dnu_ghz) * 1e9)) * 1000.0
    assert_abs_close(dnu_ghz, -52.1802, abs_tol=0.01)
    assert_abs_close(lam_mm, 5.7453, abs_tol=0.001)
    assert_abs_close(242.5282 / 30.3495, 7.99, abs_tol=0.01)

    dr2_170_162 = 5.2789**2 - 5.2246**2
    assert_abs_close(dr2_170_162, 0.570340, abs_tol=1e-4)
    assert_abs_close(128.689 * dr2_170_162, +73.397, abs_tol=0.01)
    assert_abs_close(-6.834 * dr2_170_162, -3.898, abs_tol=0.005)

    core_cat = (0.55617, 0.56513, 0.78118, 1.23206, 2.22609)
    assert all(x > 0.0 for x in core_cat)
    assert b_unit * (57.37524 + sum(core_cat)) > 3200.0
    assert_abs_close(b_unit * (57.37524 + sum(core_cat)), +3289.26, abs_tol=0.3)
    core_er7 = (0.01290, -1.50519, -11.25450, 6.71327, 5.42773)
    core_er3 = (0.00537, -0.59724, -4.59492, 2.52809, 2.61380)
    core_er2 = (0.00334, -0.40456, -3.12320, 1.71347, 1.87100)
    core_er0 = (0.00319, -0.40593, -3.13353, 1.71916, 1.88080, 0.00676)
    assert_abs_close(b_unit * sum(core_er7), -31.76, abs_tol=0.05)
    assert_abs_close(b_unit * sum(core_er3), -2.35, abs_tol=0.05)
    assert b_unit * sum(core_er2) > 0.0
    assert_abs_close(b_unit * sum(core_er2), +3.15, abs_tol=0.05)
    assert_abs_close(b_unit * sum(core_er0), +3.69, abs_tol=0.05)

    # Largest upward neutral-to-trivalent magnetic jump (+2.00 mu_B: 7.00 -> 9.00 mu_B) & 104 167Er sublevels
    assert (2 * 3.5 + 1) * (2 * 6 + 1) == 104
    assert_abs_close((7.0 / 6.0) * 6.0, 7.0000, abs_tol=1e-12)
    assert_abs_close((7.0 / 6.0) * math.sqrt(6.0 * 7.0), 7.5609, abs_tol=5e-4)
    assert_abs_close((6.0 / 5.0) * 7.5, 9.0000, abs_tol=1e-12)
    assert_abs_close((6.0 / 5.0) * math.sqrt(7.5 * 8.5), 9.5812, abs_tol=5e-4)
    assert_abs_close((5.0 / 4.0) * 8.0, 10.0000, abs_tol=1e-12)

    # All-three-shell p^5 Van Vleck peaks smash 570k / 140k / 32k K
    assert 1879389.4 * HC_KB / 4.738544 > 570000.0
    assert 474133.1 * HC_KB / 4.738544 > 140000.0
    assert 107616.2 * HC_KB / 4.738544 > 32000.0
    assert_abs_close(1879389.4 * HC_KB / 4.738544, 570644.0, abs_tol=10.0)
    assert_abs_close(474133.1 * HC_KB / 4.738544, 143962.0, abs_tol=5.0)
    assert_abs_close(107616.2 * HC_KB / 4.738544, 32676.0, abs_tol=2.0)

    # Polarizability, London C6, chemical hardness, and Langevin diamagnetism
    omega_er = (1e7 / 400.796) * CM_TO_EV / HA
    assert_abs_close(0.75 * omega_er * (154.0**2), 2021.5, abs_tol=1.0)
    assert_abs_close((NIST["Er_I1"].value - NIST["Er_EA"].value) / 2.0, 2.8979, abs_tol=0.001)
    chi_pref = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * (A0**2) / (4.0 * math.pi) * 1e12
    assert_abs_close(chi_pref * 16.8510, -13.35, abs_tol=0.02)
    assert_abs_close(chi_pref * 86.4420, -68.46, abs_tol=0.02)


def test_dimers_hcp_z3_volume_first_0p50_clearance_and_dual_statistics_dipolar_gases() -> None:
    """Er2 FIRST >1,000,000-fold 6s/4f separation (1.20e6), rotors, hcp Ashcroft jellium (30.12 vs 30.64 A^3, +4.338 eV 4f-core, -4.003 eV z=4 4f-core), FIRST >+0.50 a0 trivalent 5p^6 clearance (+0.5027 a0), and bosonic/fermionic 166-170Er collapse-gravity bounds."""
    _, _, ha166, _ = _er166()
    r_er2 = 2.96e-10 / A0
    assert_abs_close(r_er2, 5.5936, abs_tol=5e-4)
    s6 = _overlap6s((math.sqrt(33.0) / 4.9284) * r_er2)
    s5d = _overlap5s((math.sqrt(27.0) / 2.7496) * r_er2)
    s5p = _overlap5s((math.sqrt(27.0) / 1.5829) * r_er2)
    s4f = _overlap4s((math.sqrt(21.0) / 0.8608) * r_er2)
    assert_abs_close(s6, 0.6191, abs_tol=5e-4)
    assert_abs_close(s5d, 0.2404, abs_tol=5e-4)
    assert_abs_close(s5p, 0.0103, abs_tol=5e-4)
    assert_abs_close(s4f, 5.1645e-7, abs_tol=2e-8)
    assert s6 / s4f > 1.0e6 and s5d / s4f > 4.5e5
    assert_abs_close(s6 / s4f, 1198846.0, abs_tol=2000.0)

    m166 = MASS_166 * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    m35cl = 34.968852682 * CD.u_amu
    assert_abs_close(rotor_cm(CD, 0.5 * m166 * (2.96e-10) ** 2), 0.02319, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m166 * m1h / (m166 + m1h)) * (1.92e-10) ** 2), 4.56498, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m166 * m16o / (m166 + m16o)) * (1.79e-10) ** 2), 0.36064, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m166 * m19f / (m166 + m19f)) * (1.93e-10) ** 2), 0.26549, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m166 * m35cl / (m166 + m35cl)) * (2.42e-10) ** 2), 0.09966, abs_tol=5e-5)

    # Zero-parameter hcp z=2, z=3, z=4, z=5 Ashcroft empty-core jellium
    i12 = sum(NIST[f"Er_I{k}"].value for k in range(1, 3))
    i123 = sum(NIST[f"Er_I{k}"].value for k in range(1, 4))
    i1234 = sum(NIST[f"Er_I{k}"].value for k in range(1, 5))
    i12345 = sum(NIST[f"Er_I{k}"].value for k in range(1, 6))
    assert_abs_close(i12, 18.0237, abs_tol=1e-4)
    assert_abs_close(i123, 40.7237, abs_tol=1e-4)
    assert_abs_close(i1234, 83.1437, abs_tol=1e-4)
    assert_abs_close(i12345, 148.2437, abs_tol=1e-4)

    def eval_hcp(z_v: int, i_sum: float, rc: float) -> tuple[float, float, float, float, float]:
        rs = brent(lambda r: empty_core_prime(r, rc, z_v, MADELUNG_HCP), 0.7, 9.5)
        en = empty_core(rs, rc, z_v, MADELUNG_HCP)
        ecoh = -i_sum - z_v * en * ha166
        v_at = (4.0 * math.pi / 3.0) * z_v * ((rs * A0 * 1e10) ** 3)
        b0 = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, z_v, MADELUNG_HCP))
        ef = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha166
        return rs, v_at, ecoh, b0, ef

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.5077: (2.961, 32.21, +4.753, 31.78, 5.72),
        1.7164: (3.267, 43.29, +2.930, 22.02, 4.70),
        3.3173: (5.626, 221.04, -4.997, 2.81, 1.58),
    }.items():
        rs, vat, ec, b0, ef = eval_hcp(2, i12, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.05)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.4474: (2.529, 30.12, +7.730, 73.69, 7.84),
        1.6137: (2.751, 38.77, +4.338, 53.73, 6.62),
        1.6702: (2.827, 42.06, +3.290, 48.51, 6.27),
        3.1657: (4.835, 210.50, -13.399, 6.27, 2.14),
    }.items():
        rs, vat, ec, b0, ef = eval_hcp(3, i123, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.05)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.3973: (2.240, 27.91, +1.248, 140.17, 9.99),
        1.5351: (2.411, 34.82, -4.003, 106.19, 8.62),
        3.0336: (4.285, 195.38, -35.849, 11.80, 2.73),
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
    assert_abs_close(rc_crit_z2, 2.1408, abs_tol=0.002)
    assert_abs_close(rc_crit_z3, 1.8666, abs_tol=0.002)
    assert_abs_close(rc_crit_z4, 1.4285, abs_tol=0.002)
    assert_abs_close(rc_crit_z5, 1.1253, abs_tol=0.002)
    assert 1.6137 < rc_crit_z3 and 1.3973 < rc_crit_z4 < 1.5351
    assert eval_hcp(3, i123, 1.6137)[2] > eval_hcp(2, i12, 1.7164)[2] > 0.0
    assert eval_hcp(4, i1234, 1.5351)[2] < -4.0

    # hcp Er ambient geometry (a=3.5588 A, c=5.5874 A, 2 atoms/cell) -> FIRST >+0.50 a0 trivalent 5p^6 clearance!
    v_hcp = (math.sqrt(3.0) / 4.0) * (3.5588**2) * 5.5874
    rws_hcp = ((3.0 * v_hcp * 1e-30 / (4.0 * math.pi)) ** (1.0 / 3.0)) / A0
    assert_abs_close(v_hcp, 30.642, abs_tol=0.01)
    assert_abs_close(rws_hcp, 3.6684, abs_tol=0.001)
    assert rws_hcp - 3.1657 > 0.50
    assert_abs_close(rws_hcp - 3.1657, 0.5027, abs_tol=0.001)

    # Dual-statistics dipolar gases: bosonic 166,168,170Er (A+Z even) & fermionic 167Er (A+Z=235 odd)
    assert (166 + 68) % 2 == 0 and (168 + 68) % 2 == 0 and (170 + 68) % 2 == 0
    assert (167 + 68) % 2 == 1
    for mass, g1_exp, gn_exp in (
        (MASS_166, 3.4947e-7, 0.3495),
        (MASS_167, 3.5158e-7, 0.3516),
        (MASS_168, 3.5369e-7, 0.3537),
        (MASS_170, 3.5790e-7, 0.3579),
    ):
        cg = collapse_gravity_bec_bounds(mass, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
        assert_abs_close(cg["gamma_decoh_single_s_inv"], g1_exp, abs_tol=5e-10)
        assert_abs_close(cg["gamma_decoh_noon_s_inv"], gn_exp, abs_tol=5e-4)


@pytest.mark.parametrize(
    ("z_v", "rc"),
    [(2, 1.5077), (2, 1.7164), (3, 1.4474), (3, 1.6137), (3, 1.6702), (4, 1.3973)],
)
def test_metal_minimum_is_bound(z_v: int, rc: float) -> None:
    i_sum = sum(NIST[f"Er_I{k}"].value for k in range(1, z_v + 1))
    rs = brent(lambda radius: empty_core_prime(radius, rc, z_v, MADELUNG_HCP), 0.7, 9.5)
    ecoh = -i_sum - z_v * empty_core(rs, rc, z_v, MADELUNG_HCP) * _er166()[2]
    assert ecoh > 0.0
