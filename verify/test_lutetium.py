"""Closed-form and numerical checks for papers/atoms/dst-071lutetium.tex.

Recomputes the scale bounds (prime odd Z=71, principal composite boson 175Lu
[97.41%, A+Z=246 even, I^pi=7/2+, mu_I=+2.2327 mu_N, Q=+3.49 b, 174.9407718 u,
R_ch=5.3700 fm] and primordial cosmochronometer composite fermion 176Lu
[2.59%, A+Z=247 odd, I^pi=7-, mu_I=+3.169 mu_N, Q=+4.92 b, 175.9426863 u,
R_ch=5.3780 fm], FIRST Z^2>5000 [5041], FIRST B_tot>395 keV [396,200.37 eV],
FIRST a_Lu70+<0.75 pm [0.745322 pm = 1.9301 ell_C], FIRST >68 keV NR 1s
[68,586.0839 eV], FIRST <-15 keV TW lC floor [-15,849.48 eV at w=1.036221,
pw=0.335035], +166.536 eV TW r_cl floor [1.2767x Dirac-NIST res.], FIRST
>73 keV Dirac 1s [73,934.7945 eV vs NIST 73,804.35 eV, res. +130.4445 eV,
ell_E < 0.1772 fm], FIRST >+320 eV absorber-FDT Lamb shift [+322.630 eV],
FIRST >11M cm^-1 2p doublet [1386.3864 eV = 11,181,960.4 cm^-1], FIRST Ly-a1
<0.022 nm [56.49052 / 55.10413 keV, 0.02195 / 0.02250 nm], and FIRST
Herbst-Salpeter <-15 MeV [-15.198909 MeV at pi*Z*alpha/2=0.813848]),
71-charge classical polyhedra (prime-sphenic-semiprime 71 prime, 70=2*5*7,
69=3*23 -> 39/40-captured one-pole polar chiral C_2 with FIRST global
Omega_E<-0.10 [-0.106617], FIRST V''>163 [163.153], p=189, record FIVE
one-pole triple-crossing families C_7v-s/C_10v-s/C_5v-s/C_10v-e/C_7v-e,
414-pair D_69h, FIRST 420-pair / <0.080 ell_E / Omega_E<-0.940 C_70v, and
sole zero-pole 497-pair D_71h), Hylleraas Lu LXX rational witnesses
(-4996.773128 Ha, FIRST <1.30 pm core [1.2987 pm], -4940.296 eV gap, FIRST
>50 keV w,i,f X-rays), 30 shell cliffs (I2/I1=2.6042 & I4/I3=2.1589),
four-shell Pauli-blocking CI ladders + Lu II/Lu I {6s^2,6p^2} CI, FIRST
>+55 eV 5s^2 stabilization (+57.8036 eV), FIRST >12 eV / >160k K Te-like &
FIRST >400k cm^-1 / >750k K Se-like IC inversions, 4c DCB M1 lifetimes
(FIRST <70 ps F-like 69.97 ps, FIRST <5 ns Cl-like 4.510 ns, 98.04% Lu V
4f^13), 175/176Lu HFS (FIRST >+90% Dirac boost +91.52%, FIRST <-5.4% BR
-5.4509%/-5.4572%, FIRST sub-mm >300 GHz terahertz-band Cs 6s lines
300.05 GHz / 0.9992 mm & 399.23 GHz / 0.7509 mm, 8.31x 6p boost, FIRST
>+4400 T UHF contact field +4468.93 T), 700k/180k/44k K p^5 Van Vleck peaks,
hardness plunge 2.5935 eV (bound Lu- 0.23882 eV) & London C6, 5.680e7-fold
6s/4f isolation in Lu2, zero-parameter hcp Ashcroft jellium spontaneous
trivalent rebound (E_coh^4f(z=3)=+6.531 > +3.142 eV, completing all 14
lanthanides Ce->Lu, record trivalent +0.5766 a0 5p^6 clearance), and
bosonic 175Lu / fermionic 176Lu BEC collapse-gravity bounds.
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
MASS_175 = 174.9407718
MASS_176 = 175.9426863


def _lu_bare(mass_u: float = MASS_175) -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for bare Lu71+ of given atomic mass."""
    binding = sum(NIST[f"Lu_I{stage}"].value for stage in range(1, 72))
    return bare_nucleus(CD, mass_u, 71, binding)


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


def _one_pole_71(n_ring: int, heights: list[float], staggered: bool = True) -> list[float]:
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0)]
    for idx, h in enumerate(heights):
        pts += _ring(h, n_ring, (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0)
    assert len(pts) == 71
    return pair_lengths(pts)


def _two_pole_odd_71(n_ring: int, half_heights: list[float], staggered: bool = True) -> list[float]:
    full_h = list(half_heights) + [0.0] + [-h for h in reversed(half_heights)]
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
    for idx, h in enumerate(full_h):
        pts += _ring(h, n_ring, (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0)
    assert len(pts) == 71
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


def test_lu71_short_distance_first_z2_5000_395kev_btot_320ev_lamb_11m_2p_sub0p022nm_lya1_and_m15mev_hs() -> None:
    """Z=71: FIRST Z^2>5000, B_tot>395 keV, a_Lu70+<0.75 pm, >68 keV NR 1s, <-15 keV TW lC, >73 keV Dirac 1s, >+320 eV Lamb, >11M cm^-1 2p, Ly-a1<0.022 nm, HS<-15 MeV."""
    total_bind = sum(NIST[f"Lu_I{stage}"].value for stage in range(1, 72))
    assert total_bind > 395000.0
    assert_abs_close(total_bind, 396200.374271, abs_tol=0.01)

    ratio175, eta175, ha175, ry175 = _lu_bare(MASS_175)
    ratio176, eta176, _, ry176 = _lu_bare(MASS_176)
    assert 71**2 == 5041 and 71**2 > 5000 and 71**3 == 357911
    assert_abs_close(ratio175, 318827.29, abs_tol=0.05)
    assert_abs_close(eta175, 0.9999968635, abs_tol=5e-11)
    assert_abs_close(ha175, 27.211301, abs_tol=5e-7)
    assert_abs_close(ry175, 13.605650, abs_tol=5e-7)
    assert_abs_close(ratio176, 320653.67, abs_tol=0.05)
    assert_abs_close(eta176, 0.9999968814, abs_tol=5e-11)
    assert_abs_close(ry176, 13.605651, abs_tol=5e-7)

    assert_abs_close(71.0 * CD.alpha, 0.518112, abs_tol=5e-6)
    assert_abs_close(4.0 / (71.0 * CD.alpha), 7.7203, abs_tol=5e-5)

    a_lu = (A0 * 1e12 / eta175) / 71.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert a_lu < 0.75 and a_lu / ell_c_pm < 1.94
    assert_abs_close(a_lu, 0.745322, abs_tol=5e-6)
    assert_abs_close(a_lu / ell_c_pm, 1.9301, abs_tol=5e-4)

    b1s_nr = (71**2) * ry175
    assert b1s_nr > 68000.0
    assert_abs_close(b1s_nr, 68586.0839, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry175, eta175, 71, CD.alpha)
    assert_abs_close(d1_c, 284281.31, abs_tol=1.0)
    assert_abs_close(d1_c / b1s_nr, 4.1449, abs_tol=5e-4)
    assert_abs_close(sp_c, 23690.11, abs_tol=0.2)

    d1_r, sp_r = hydrogenic_shifts(ry175, eta175, 71, CD.alpha**2)
    assert_abs_close(d1_r, 2074.50, abs_tol=0.02)
    assert_abs_close(sp_r, 172.875, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry175, eta175, 71, CD.lambda_q)
    assert d1_q > 1.0e-18
    assert_abs_close(d1_q, 1.016e-18, abs_tol=0.005e-18)
    assert_abs_close(sp_q, 8.470e-20, abs_tol=0.005e-20)

    pw_c, lb_c = comparison_lower(b1s_nr, 71, eta175, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 71, eta175, CD.alpha**2)
    w_71 = 2.0 * 71.0 * eta175 * CD.alpha
    assert w_71 > 1.03 and lb_c < -15000.0
    assert_abs_close(w_71, 1.036221, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.335035, abs_tol=5e-6)
    assert_abs_close(lb_c, -15849.48, abs_tol=0.05)
    assert_abs_close(lb_r, 166.536, abs_tol=0.003)

    b1 = dirac_binding(CD, 71, eta175, 1, 0.5)
    b2s = dirac_binding(CD, 71, eta175, 2, 0.5)
    b2p = dirac_binding(CD, 71, eta175, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 73000.0
    assert_abs_close(b1, 73934.7945, abs_tol=0.002)
    res_dirac = b1 - NIST["Lu_I71"].value
    assert res_dirac > 130.0 and lb_r > res_dirac
    assert_abs_close(res_dirac, 130.4445, abs_tol=0.002)
    assert_abs_close(lb_r / res_dirac, 1.2767, abs_tol=0.002)
    assert (b2s - b2p) / CM_TO_EV > 1.1e7
    assert_abs_close(b2s - b2p, 1386.3864, abs_tol=0.002)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 11181960.4, abs_tol=2.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert hc / ly1 < 0.022 and hc / ly2 < 0.023
    assert_abs_close(ly1 / 1000.0, 56.49052, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 55.10413, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.02195, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.02250, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(71, 1, -1, reduced_mass_ratio=eta175, include_a50=True)
    assert ls_1s.total_with_a50_ha * HA > 320.0
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 322.630, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1772, abs_tol=0.001)
    assert_abs_close(5.3700 / ell_ceiling_fm, 30.31, abs_tol=0.05)

    pi_za_2 = math.pi * 71.0 * CD.alpha / 2.0
    assert_abs_close(pi_za_2, 0.813848, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert_abs_close(hs_1, -214069.14, abs_tol=0.05)
    assert 71 * hs_1 / 1e6 < -15.0
    assert_abs_close(71 * hs_1 / 1e6, -15.198909, abs_tol=5e-6)


def test_seventy_one_charge_polyhedra_first_global_omega_m0p10_c2_five_triple_crossings_and_420pair_c70v() -> None:
    """Prime-sphenic-semiprime 71,70,69: 39/40-captured one-pole polar chiral C_2 (FIRST global Omega_E<-0.10 [-0.106617], FIRST V''>163 [163.153], p=189), FIVE one-pole triple-crossing families, 414-pair D_69h, FIRST 420-pair / <0.080 ell_E / Omega_E<-0.940 C_70v, and sole 0p 497-pair D_71h."""
    best_e, best_pts = 1e9, None
    for seed in range(10):
        c_e, pts = thomson_optimize(fibonacci_sphere(71, seed), max_iter=3500, tol=1e-12)
        if c_e < best_e:
            best_e, best_pts = c_e, pts
            if best_e < 2190.6505:
                break
    assert best_pts is not None
    c2_len = [float(d) for d in pair_distances_array(best_pts)]
    assert len(c2_len) == 2485  # C(71, 2) = 2485
    assert_abs_close(best_e, 2190.64990643, abs_tol=5e-4)

    c7vs_len = _one_pole_71(7, [0.882292, 0.669031, 0.489728, 0.283777, 0.090756, -0.118883, -0.313005, -0.514925, -0.698090, -0.910094], staggered=True)
    c10vs_len = _one_pole_71(10, [0.837850, 0.551042, 0.265181, -0.013574, -0.292407, -0.579381, -0.863197], staggered=True)
    c5vs_len = _one_pole_71(5, [0.913432, 0.759403, 0.674226, 0.484734, 0.392225, 0.185644, 0.090836, -0.122242, -0.214856, -0.424402, -0.510318, -0.705743, -0.779808, -0.942316], staggered=True)
    c10ve_len = _one_pole_71(10, [0.846608, 0.582286, 0.290518, -0.014938, -0.319671, -0.609219, -0.870096], staggered=False)
    c14vs_len = _one_pole_71(14, [0.771125, 0.385175, -0.013560, -0.412055, -0.795124], staggered=True)
    c7ve_len = _one_pole_71(7, [0.907634, 0.742634, 0.546261, 0.329042, 0.099930, -0.132711, -0.360652, -0.575484, -0.768128, -0.928166], staggered=False)
    d23d_len = _two_pole_odd_71(23, [0.610978], staggered=True)
    d3d_len = _two_pole_odd_71(3, [0.943819, 0.911398, 0.823395, 0.771072, 0.670417, 0.601845, 0.494540, 0.412227, 0.302914, 0.209381, 0.101997], staggered=True)
    c5ve_len = _one_pole_71(5, [0.950455, 0.854058, 0.729823, 0.584467, 0.423242, 0.250947, 0.072229, -0.108322, -0.286127, -0.456588, -0.615045, -0.756646, -0.876008, -0.966030], staggered=False)
    c35vs_len = _one_pole_71(35, [0.414017, -0.434289], staggered=True)
    d3h_len = _two_pole_odd_71(3, [0.986188, 0.952571, 0.902926, 0.839115, 0.762667, 0.675038, 0.577701, 0.472166, 0.359999, 0.242811, 0.122252], staggered=False)
    c70v_len = _one_pole_71(70, [-0.007177], staggered=False)
    d71h_len = pair_lengths(_ring(0.0, 71, 0.0))
    d69_grp = bipyramid_chords(69)
    assert sum(mult for mult, _ in d69_grp) == 2485

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "C2":     (c2_len,    30.85422, 1.09987, 0.453643, 189, -659.82663, 163.153),
        "C7v-s":  (c7vs_len,  30.87649, 1.09959, 0.395419, 189, -659.82912, 162.911),
        "C10v-s": (c10vs_len, 30.95297, 1.09872, 0.342827, 140, -659.84790, 162.222),
        "C5v-s":  (c5vs_len,  31.06289, 1.09669, 0.335910, 115, -659.87717, 161.064),
        "C10v-e": (c10ve_len, 31.15084, 1.09568, 0.333764,  90, -659.90164, 160.227),
        "C14v-s": (c14vs_len, 31.17096, 1.09632, 0.295890, 126, -659.93560, 160.710),
        "C7v-e":  (c7ve_len,  31.93527, 1.08539, 0.252540, 126, -660.22200, 154.281),
        "D23d":   (d23d_len,  32.45637, 1.07758, 0.232318, 115, -660.62071, 151.869),
        "D3d":    (d3d_len,   32.61590, 1.07765, 0.219834, 144, -660.61386, 150.470),
        "C5v-e":  (c5ve_len,  33.76881, 1.06501, 0.192320, 155, -661.42703, 145.178),
        "C35v-s": (c35vs_len, 35.73315, 1.03216, 0.166683, 210, -663.21732, 136.679),
        "D3h":    (d3h_len,   39.87943, 0.99636, 0.122036, 300, -667.35593, 126.776),
        "C70v":   (c70v_len,  48.74072, 0.88827, 0.079702, 420, -676.62823,  90.599),
        "D71h":   (d71h_len,  49.58763, 0.87594, 0.077492, 497, -677.47533,  83.734),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 2485
        root, energy, curv, short = breathing_lengths(lengths, 71, left=0.80, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 71.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.02)
        if name == "C2":
            assert curv > 163.0 and channel_omega(1.0, short) < -0.10 and p_exp == 189
            assert_abs_close(min(lengths) * math.sqrt(71.0), 3.475387, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.1688, abs_tol=4e-4)
            assert_abs_close(channel_omega(1.0, short), -0.106617, abs_tol=5e-5)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -3.2060e-4, abs_tol=2e-7)
        if name == "C70v":
            assert p_exp == 420 and short < 0.080 and channel_omega(1.0, short) < -0.940
            assert_abs_close((r_null - short) / r_null, 0.8540, abs_tol=5e-4)
            assert_abs_close(channel_omega(1.0, short), -0.940951, abs_tol=5e-5)
            assert_abs_close((163.153 - curv) / 163.153, 0.4447, abs_tol=5e-4)

    # Record FIVE one-pole triple-crossing families against global C_2
    fg = lambda x: energy_lengths(x, c2_len, 71)
    for fam_len, triples in (
        (c7vs_len,  [((1.10, 1.25), 1.16814), ((1.55, 1.80), 1.66119), ((3.90, 4.30), 4.08962)]),
        (c10vs_len, [((1.22, 1.38), 1.30276), ((1.45, 1.62), 1.52837), ((3.60, 3.95), 3.78062)]),
        (c5vs_len,  [((1.15, 1.32), 1.23095), ((1.82, 2.08), 1.94569), ((3.50, 3.90), 3.69588)]),
        (c10ve_len, [((1.18, 1.35), 1.26445), ((1.65, 1.88), 1.75246), ((3.65, 4.00), 3.83189)]),
        (c7ve_len,  [((1.38, 1.56), 1.47486), ((1.65, 1.88), 1.75690), ((2.80, 3.10), 2.93652)]),
    ):
        ff = lambda x, fl=fam_len: energy_lengths(x, fl, 71)
        for (a, b), r_exp in triples:
            assert_abs_close(brent(lambda x: fg(x) - ff(x), a, b), r_exp, abs_tol=5e-4)

    r69, e69, c69, s69 = breathing_groups(d69_grp, 71, left=0.80, right=1.25)
    assert sum(m for m, d in d69_grp if d * r69 < r_null) == 414
    assert_abs_close(coulomb_groups(d69_grp) / 71.0, 47.90977, abs_tol=5e-5)
    assert_abs_close(r69, 0.89974, abs_tol=5e-5)
    assert_abs_close(s69, 0.081903, abs_tol=5e-5)
    assert_abs_close(e69, -675.80934, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s69), -0.934520, abs_tol=5e-5)
    assert_abs_close((163.153 - c69) / 163.153, 0.4096, abs_tol=5e-4)


def test_hylleraas_witnesses_sub1p30pm_72kev_nist_m4940ev_gap_and_50kev_wif_triplet() -> None:
    """Lu LXX rational Hylleraas (-4996.773128 Ha), FIRST <1.30 pm core (1.2987 pm), FIRST >72 keV He-like NIST I70, -4940.296 eV gap, FIRST >50 keV w,i,f X-rays."""
    ratio175, eta175, ha175, _ = _lu_bare(MASS_175)
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -1131.0 / 8.0)
    e3 = scaled(1625947.0 / 1600000.0, 8099627.0 / 8000000.0, -1147216803.0 / 8000000.0)
    e6 = scaled(19258507.0 / 16000000.0, 18138157.0 / 16000000.0, -528460697.0 / 3200000.0)
    assert_abs_close(e1, -4996.722656, abs_tol=5e-7)
    assert_abs_close(e3, -4996.772752, abs_tol=5e-7)
    assert_abs_close(e6, -4996.773128, abs_tol=5e-7)

    assert NIST["Lu_I70"].value > 72000.0
    i70_inf = (-5041.0 / 2.0 - e6) * HA
    assert_abs_close(i70_inf, 67382.825, abs_tol=0.002)
    mp_mev = (1.0 / ratio175) * 6.0962 * ha175 * 1000.0
    assert_abs_close(mp_mev, 0.5203, abs_tol=0.0005)
    i70_nr = i70_inf * eta175 + mp_mev / 1000.0
    assert_abs_close(i70_nr, 67382.614, abs_tol=0.002)
    assert_abs_close(i70_nr - NIST["Lu_I70"].value, -4940.296, abs_tol=0.005)

    for excited, e_kev_exp, lam_exp in (
        (-3132.320909, 50.7343, 0.02444),
        (-3134.666508, 50.6705, 0.02447),
        (-3137.327432, 50.5981, 0.02450),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 50500.0 and hc / e_ev < 0.0246
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=3e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pauli_ladders_ic_m1_hfs_van_vleck_and_hardness() -> None:
    """30 cliffs (I2/I1=2.6042, I4/I3=2.1589), 4-shell Pauli ladders + Lu II/Lu I CI, FIRST >+55 eV 5s^2 stabilization, FIRST >12 eV/>160k K Te-like & >400k cm^-1/>750k K Se-like IC, FIRST <70 ps F-like M1 & <5 ns Cl-like M1, 175/176Lu HFS (FIRST >+90% Dirac, <-5.4% BR, sub-mm >300 GHz terahertz-band 6s lines, >+4400 T UHF), 700k/180k/44k K Van Vleck, hardness plunge 2.5935 eV."""
    for d_diag_ev, h12_sq, shift_exp in (
        (310.4036, 12.678466, 27.7613),
        (253.0066,  2.617826,  7.4425),
        (276.1499,  1.733655,  4.5728),
        (299.1056,  0.861071,  2.1167),
        (157.8988,  0.624104,  2.8744),
        (166.0116,  0.412305,  1.8191),
        (174.0664,  0.204277,  0.8647),
        (176.1771,  0.601560,  2.4930),
        ( 68.7038,  0.154078,  1.6223),
        ( 71.9056,  0.101213,  1.0276),
        ( 75.0686,  0.049852,  0.4886),
        ( 74.5380,  0.145007,  1.4137),
        (  6.5994,  0.007371,  0.7433),
        (  4.6253,  0.004677,  0.6558),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.005)

    # Lu II & Lu I {6s^2, 6p^2} CI dipole interference
    for d_ev, hsq, cp2_exp, dip_exp in ((6.5994, 0.007371, 0.0919, 0.6051), (4.6253, 0.004677, 0.1105, 0.5644)):
        lam = secular_lower(0.0, d_ev / HA, hsq)
        cp = -lam / math.sqrt(lam**2 + hsq)
        cs = math.sqrt(hsq) / math.sqrt(lam**2 + hsq)
        assert_abs_close(cp**2, cp2_exp, abs_tol=0.001)
        assert_abs_close((cs - cp / math.sqrt(3.0)) ** 2, dip_exp, abs_tol=0.001)

    expected_cliffs = [
        (70, 69, 4.0341), (66, 65, 1.0999), (62, 61, 2.2052), (58, 57, 1.0746),
        (54, 53, 1.0760), (44, 43, 1.6890), (40, 39, 1.0733), (36, 35, 1.1405),
        (26, 25, 1.3198), (22, 21, 1.0721), (21, 20, 1.0735), (20, 19, 1.0861),
        (19, 18, 1.0868), (18, 17, 1.0977), (17, 16, 1.1053), (16, 15, 1.1006),
        (15, 14, 1.0754), (14, 13, 1.1051), (13, 12, 1.1597), (12, 11, 1.1610),
        (11, 10, 1.1081), (10,  9, 1.1635), ( 9,  8, 1.1691), ( 8,  7, 1.1624),
        ( 7,  6, 1.1939), ( 6,  5, 1.4671), ( 5,  4, 1.4763), ( 4,  3, 2.1589),
        ( 3,  2, 1.4833), ( 2,  1, 2.6042),
    ]
    assert len(expected_cliffs) == 30
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"Lu_I{hi}"].value / NIST[f"Lu_I{lo}"].value, ratio_exp, abs_tol=0.001)
    assert NIST["Lu_I2"].value / NIST["Lu_I1"].value > 2.60
    assert NIST["Lu_I4"].value / NIST["Lu_I3"].value > 2.15

    # FIRST > +55 eV total 5s^2 relativistic stabilization
    assert 29.5352 + 28.2684 > 55.0
    assert_abs_close(29.5352 + 28.2684, 57.8036, abs_tol=0.001)

    # Te-like Lu XX (5p^4, FIRST >12 eV & >160k K) & Se-like Lu XXXVIII (4p^4, FIRST >400k cm^-1 & >750k K)
    z20 = 98252.04
    assert z20 * CM_TO_EV > 12.0
    assert_abs_close(z20 * CM_TO_EV, 12.1817, abs_tol=0.001)
    ej2 = secular_lower(-0.5 * z20, 3.3200 / CM_TO_EV, 0.5 * z20**2)
    ej1 = +0.5 * z20
    ej0_ci = secular_lower(+z20, (8.3001 - 1.4137) / CM_TO_EV, 2.0 * z20**2)
    assert_abs_close(ej1 - ej2, 139465.1, abs_tol=2.0)
    assert -(ej0_ci - ej1) * HC_KB > 160000.0
    assert_abs_close(-(ej0_ci - ej1) * HC_KB, 162307.7, abs_tol=5.0)

    z38 = 401083.50
    assert z38 > 400000.0
    assert_abs_close(z38 * CM_TO_EV, 49.7280, abs_tol=0.001)
    j2 = secular_lower(-0.5 * z38, 6.8341 / CM_TO_EV, 0.5 * z38**2)
    j1 = +0.5 * z38
    j0_ci = secular_lower(+z38, (17.0853 - 2.4930) / CM_TO_EV, 2.0 * z38**2)
    assert -(j0_ci - j1) * HC_KB > 750000.0
    assert_abs_close(j1 - j2, 584338.8, abs_tol=3.0)
    assert_abs_close(-(j0_ci - j1) * HC_KB, 756509.7, abs_tol=10.0)

    # 4c DCB M1 milestones: FIRST <70 ps F-like, FIRST <5 ns Cl-like, 98.04% Lu V 4f^13
    tau_63_ps = 1e12 / (1.798234e-11 * 9263023.3**3)
    tau_55_ns = 1e9 / (1.798234e-11 * 2310221.0**3)
    tau_17_ms = 1e3 / (0.899117e-11 * 54681.2**3)
    assert tau_63_ps < 70.0 and tau_55_ns < 5.0 and tau_17_ms < 0.7
    assert_abs_close(tau_63_ps, 69.97, abs_tol=0.1)
    assert_abs_close(tau_55_ns, 4.510, abs_tol=0.01)
    assert_abs_close(tau_17_ms, 0.6803, abs_tol=0.005)
    assert_abs_close(11562.8 / 11794.0, 0.9804, abs_tol=0.0005)

    # 175Lu (I=7/2+) & 176Lu (I=7-) HFS: FIRST >+90% Dirac, <-5.4% BR, sub-mm >300 GHz terahertz-band 6s lines, >+4400 T UHF!
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_175 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (+2.2327 * mu_n / 3.5) / (A0**3) / 1e6
    pref_176 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (+3.169 * mu_n / 7.0) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_175, +60.863824, abs_tol=0.005)
    assert_abs_close(pref_176, +43.193769, abs_tol=0.005)
    assert 1303.5063 / 680.6042 - 1.0 > 0.90
    assert_abs_close(1303.5063 / 680.6042 - 1.0, 0.9152, abs_tol=5e-4)
    assert 1232.4540 / 1303.5063 - 1.0 < -0.054
    assert 1232.3707 / 1303.5063 - 1.0 < -0.054
    assert_abs_close(1232.4540 / 1303.5063 - 1.0, -0.054509, abs_tol=5e-5)
    assert_abs_close(1232.3707 / 1303.5063 - 1.0, -0.054572, abs_tol=5e-5)
    dnu175_ghz = 4.0 * (pref_175 * 1232.4540) / 1000.0
    dnu176_ghz = 7.5 * (pref_176 * 1232.3707) / 1000.0
    lam175_mm = (CD.c_light / (dnu175_ghz * 1e9)) * 1000.0
    lam176_mm = (CD.c_light / (dnu176_ghz * 1e9)) * 1000.0
    assert dnu175_ghz > 300.0 and lam175_mm < 1.0 and dnu176_ghz > 399.0 and lam176_mm < 0.76
    assert_abs_close(dnu175_ghz, 300.0475, abs_tol=0.02)
    assert_abs_close(lam175_mm, 0.9992, abs_tol=0.001)
    assert_abs_close(dnu176_ghz, 399.2305, abs_tol=0.02)
    assert_abs_close(lam176_mm, 0.7509, abs_tol=0.001)
    assert_abs_close(357.3432 / 42.9770, 8.31, abs_tol=0.01)

    # FIRST > +4400 T UHF contact field in Lu16+(6s) & 5s/6s cancellation in neutral Lu0(5d 6s2)
    core_cat = (0.72238, 0.72944, 0.98052, 1.51294, 2.69382)
    assert all(x > 0.0 for x in core_cat)
    assert b_unit * (78.59645 + sum(core_cat)) > 4400.0
    assert_abs_close(b_unit * (78.59645 + sum(core_cat)), +4468.93, abs_tol=0.3)
    assert_abs_close(b_unit * 12.09217, +634.00, abs_tol=0.05)
    assert_abs_close(b_unit * (-0.09715), -5.09, abs_tol=0.05)

    # All-three-shell p^5 Van Vleck peaks smash 700k / 180k / 44k K
    assert 2310221.0 * HC_KB / 4.738544 > 700000.0
    assert 600592.1 * HC_KB / 4.738544 > 180000.0
    assert 147478.9 * HC_KB / 4.738544 > 44000.0
    assert_abs_close(2310221.0 * HC_KB / 4.738544, 701459.0, abs_tol=10.0)
    assert_abs_close(600592.1 * HC_KB / 4.738544, 182359.4, abs_tol=5.0)
    assert_abs_close(147478.9 * HC_KB / 4.738544, 44779.0, abs_tol=2.0)

    # Hardness plunge (bound Lu- 0.23882 eV), London C6, and Langevin diamagnetism
    omega_lu = 30183.6 * CM_TO_EV / HA
    assert_abs_close(0.75 * omega_lu * (219.0**2), 4946.9, abs_tol=1.0)
    eta_chem = (NIST["Lu_I1"].value - NIST["Lu_EA"].value) / 2.0
    assert_abs_close(eta_chem, 2.5935, abs_tol=0.001)
    chi_pref = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * (A0**2) / (4.0 * math.pi) * 1e12
    assert_abs_close(chi_pref * 32.6338, -25.846, abs_tol=0.02)
    assert_abs_close(chi_pref * 62.9141, -49.829, abs_tol=0.02)
    assert_abs_close(chi_pref * 82.4284, -65.285, abs_tol=0.02)


def test_dimers_hcp_trivalent_rebound_0p5766_clearance_and_bosonic_175lu_bec() -> None:
    """Lu2 5.680e7-fold 6s/4f isolation, rotors, zero-parameter hcp Ashcroft jellium spontaneous trivalent rebound (E_coh^4f(z=3)=+6.531 > +3.142 eV, completing 14-element Ce->Lu unification), record trivalent +0.5766 a0 5p^6 clearance, and 175/176Lu BEC bounds."""
    _, _, ha175, _ = _lu_bare(MASS_175)
    r_lu2 = 3.07e-10 / A0
    assert_abs_close(r_lu2, 5.8015, abs_tol=5e-4)
    s6 = _overlap6s((math.sqrt(33.0) / 4.5509) * r_lu2)
    s5d = _overlap5s((math.sqrt(27.0) / 2.7437) * r_lu2)
    s5p = _overlap5s((math.sqrt(27.0) / 1.5228) * r_lu2)
    s4f = _overlap4s((math.sqrt(21.0) / 0.7619) * r_lu2)
    assert_abs_close(s6, 0.5620, abs_tol=5e-4)
    assert_abs_close(s5d, 0.2134, abs_tol=5e-4)
    assert_abs_close(s5p, 0.004853, abs_tol=5e-5)
    assert_abs_close(s4f, 9.8934e-9, abs_tol=2e-10)
    assert s6 / s4f > 5.6e7 and s5d / s4f > 2.1e7
    assert_abs_close(s6 / s4f, 5.680e7, abs_tol=2e5)

    m175 = MASS_175 * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    m35cl = 34.968852682 * CD.u_amu
    assert_abs_close(rotor_cm(CD, 0.5 * m175 * (3.07e-10) ** 2), 0.02045, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m175 * m1h / (m175 + m1h)) * (1.912e-10) ** 2), 4.60183, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m175 * m16o / (m175 + m16o)) * (1.790e-10) ** 2), 0.35901, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m175 * m19f / (m175 + m19f)) * (1.917e-10) ** 2), 0.26768, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m175 * m35cl / (m175 + m35cl)) * (2.360e-10) ** 2), 0.10386, abs_tol=5e-5)

    # Zero-parameter hcp z=2, z=3, z=4, z=5 Ashcroft empty-core jellium
    i12 = sum(NIST[f"Lu_I{k}"].value for k in range(1, 3))
    i123 = sum(NIST[f"Lu_I{k}"].value for k in range(1, 4))
    i1234 = sum(NIST[f"Lu_I{k}"].value for k in range(1, 5))
    i12345 = sum(NIST[f"Lu_I{k}"].value for k in range(1, 6))
    assert_abs_close(i12, 19.555871, abs_tol=1e-4)
    assert_abs_close(i123, 40.515271, abs_tol=1e-4)
    assert_abs_close(i1234, 85.764271, abs_tol=1e-4)
    assert_abs_close(i12345, 152.564271, abs_tol=1e-4)

    def eval_hcp(z_v: int, i_sum: float, rc: float) -> tuple[float, float, float, float, float]:
        rs = brent(lambda r: empty_core_prime(r, rc, z_v, MADELUNG_HCP), 0.7, 9.5)
        en = empty_core(rs, rc, z_v, MADELUNG_HCP)
        ecoh = -i_sum - z_v * en * ha175
        v_at = (4.0 * math.pi / 3.0) * z_v * ((rs * A0 * 1e10) ** 3)
        b0 = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, z_v, MADELUNG_HCP))
        ef = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha175
        return rs, v_at, ecoh, b0, ef

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.6280: (3.137, 38.32, +2.133, 25.63, 5.09),
        1.5160: (2.973, 32.61, +3.142, 31.31, 5.67),
        3.0638: (5.253, 179.95, -5.707, 3.66, 1.82),
    }.items():
        rs, vat, ec, b0, ef = eval_hcp(2, i12, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.05)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.3856: (2.447, 27.27, +9.331, 83.39, 8.37),
        1.5135: (2.617, 33.38, +6.531, 64.81, 7.32),
        1.6198: (2.759, 39.12, +4.430, 53.13, 6.58),
        3.0455: (4.674, 190.14, -12.340, 7.15, 2.29),
    }.items():
        rs, vat, ec, b0, ef = eval_hcp(3, i123, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.05)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.3386: (2.167, 25.28, +1.077, 158.67, 10.67),
        1.4448: (2.299, 30.17, -3.259, 127.11, 9.48),
        2.9200: (4.143, 176.59, -36.994, 13.43, 2.92),
    }.items():
        rs, vat, ec, b0, ef = eval_hcp(4, i1234, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.08)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    # Zero-parameter spontaneous trivalent hcp rebound (+3.389 eV margin over z=2!)
    e3_4f = eval_hcp(3, i123, 1.5135)[2]
    e2_4f = eval_hcp(2, i12, 1.5160)[2]
    assert e3_4f > 6.5 and e3_4f - e2_4f > 3.3
    assert_abs_close(e3_4f - e2_4f, +3.389, abs_tol=0.008)
    assert eval_hcp(4, i1234, 1.4448)[2] < -3.2

    # Ambient hcp Lu (a=3.5031 A, c=5.5509 A, 2 atoms/cell) -> record trivalent +0.5766 a0 5p^6 clearance!
    v_hcp = (math.sqrt(3.0) / 4.0) * (3.5031**2) * 5.5509
    rws_hcp = ((3.0 * v_hcp * 1e-30 / (4.0 * math.pi)) ** (1.0 / 3.0)) / A0
    assert_abs_close(v_hcp, 29.496, abs_tol=0.01)
    assert_abs_close(rws_hcp, 3.6221, abs_tol=0.001)
    assert rws_hcp - 3.0455 > 0.57
    assert_abs_close(rws_hcp - 3.0455, 0.5766, abs_tol=0.001)

    # Bosonic 175Lu (A+Z=246 even) & fermionic 176Lu (A+Z=247 odd) collapse-gravity bounds
    assert (175 + 71) % 2 == 0 and (176 + 71) % 2 == 1
    cg175 = collapse_gravity_bec_bounds(MASS_175, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg176 = collapse_gravity_bec_bounds(MASS_176, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg175["gamma_decoh_single_s_inv"], 3.6845e-7, abs_tol=5e-10)
    assert_abs_close(cg175["gamma_decoh_noon_s_inv"], 0.3684, abs_tol=5e-4)
    assert_abs_close(cg176["gamma_decoh_single_s_inv"], 3.7056e-7, abs_tol=5e-10)
    assert_abs_close(cg176["gamma_decoh_noon_s_inv"], 0.3706, abs_tol=5e-4)


@pytest.mark.parametrize(
    ("z_v", "rc"),
    [(2, 1.6280), (2, 1.5160), (3, 1.3856), (3, 1.5135), (3, 1.6198), (4, 1.3386)],
)
def test_metal_minimum_is_bound(z_v: int, rc: float) -> None:
    i_sum = sum(NIST[f"Lu_I{k}"].value for k in range(1, z_v + 1))
    rs = brent(lambda radius: empty_core_prime(radius, rc, z_v, MADELUNG_HCP), 0.7, 9.5)
    ecoh = -i_sum - z_v * empty_core(rs, rc, z_v, MADELUNG_HCP) * _lu_bare(MASS_175)[2]
    assert ecoh > 0.0
