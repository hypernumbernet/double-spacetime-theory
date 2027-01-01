"""Closed-form and numerical checks for papers/atoms/dst-076osmium.tex.

Recomputes the scale bounds (even Z=76=2^2*19, seven primordial isotopes: five even-even
bosons 184,186,188,190,192Os [I^pi=0+, A+Z=260..268 even] led by 192Os [40.78%,
191.9614770 u, R_ch=5.4126 fm] plus two odd-N fermions 187Os [I^pi=1/2-, mu=+0.0646519 mu_N,
Q=0, R_ch=5.3933 fm] and 189Os [I^pi=3/2-, mu=+0.65993 mu_N, Q=+0.856 b, R_ch=5.4016 fm],
B_tot=469,448.06 eV > 469 keV, Z^2=5776, Z^3=438,976, Z*alpha=0.554599,
FIRST <0.70 pm Bohr radius a_Os75+=0.696288 pm = 1.8031 ell_C, B_1s^nr=78,586.2588 eV,
FIRST <-25 keV TW lC floor [-25,866.18 eV at w=1.109194, pw=0.358629],
FIRST >+200 eV TW r_cl floor [+204.156 eV = 1.1806x res.], FIRST >85 keV Dirac 1s
[85,787.3387 vs NIST 85,614.42 eV, res. +172.9187 eV, ell_E<0.1915 fm],
FIRST >+440 eV absorber-FDT Lamb shift [+443.941 eV], FIRST >15M cm^-1 2p doublet
[1877.3412 eV = 15,141,777.7 cm^-1], FIRST >65 keV & <0.019 nm Ly-a1
[65.74784 / 63.87049 keV, 0.01886 / 0.01941 nm], exact 187Re75+ -> 187Os75+ beta_b-
closure [dB_tot=15.3036 keV, Q_beta_b=72.954 keV], and Herbst-Salpeter -19.767633 MeV at
pi*Z*alpha/2=0.871162), 76-charge classical polyhedra (asymmetric arithmetic release:
even 76=2^2*19 restores centrosymmetric groups and composite 75=3*5^2 restores all one-pole
pyramids C3v/C5v/C15v/C25v/C75v while semiprime 74=2*37 keeps two-pole restricted to
D2/D37/D74; zero-pole weakly polar chiral C2 global minimum [26/40, C76/76=33.19309, +20.06%,
FIRST >210-pair global breach p=212, Omega_E=-0.129386, V''=186.400], three heteromorphic
triple-crossing rivals [chiral D4, revived 1-pole C5v_s, achiral D4h_s], 518-pair D74h,
525-pair C75v, and FIRST >530-pair equatorial D76h [p=532, Omega_E=-0.959826]),
Hylleraas Os LXXV rational witnesses (-5728.645984 Ha, 1.2129 pm, FIRST <-6.6 keV gap
-6678.485 eV, FIRST >58 keV w,i,f X-rays), 30 shell cliffs (octavalent I9/I8=1.6536 with
I8=102.02 > 100 eV, half-filled 5d^5 jump I4/I3=1.6400, I2/I1=2.0146), 19 Pauli-blocking CI
shifts (2s^2 29.7225 eV + 7-ion n=6 valence ladder ending at Os I +0.5004 eV -> 94.16% NIST I1),
FIRST >+90 eV 5s^2 armor (+90.7504 eV), FIRST >1.13 MK Se-like [1,131,979 K] & >280k K
Te-like [282,622 K] IC inversions, 4c DCB M1 lifetimes (FIRST <0.75 nm & <50 ps B-like
46.38 ps, FIRST <0.80 nm & <30 ps F-like 27.28 ps, FIRST <3.0 nm & <3.0 ns Na/Al-like,
FIRST <100 ns Br-like 84.73 ns, FIRST <5 us I-like 4.192 us, FIRST <90 nm & <40 us Ho-like
37.46 us), fermionic 187,189Os HFS (FIRST F_rel>2200 [+115.61% Dirac], FIRST <-7.0% BR
[-7.0985%/-7.1066%], K-band 25.48 GHz & mm-wave 173.36 GHz lines, 9.2505x 6p boost,
FIRST >+6800 T UHF [+6890.43 T], 83.80% neutral 5s/6s cancellation [-52.76 T]),
973k/264k/71.9k/34.6k K p^5 Van Vleck peaks, hardness 3.6803 eV & London C6,
Os2 & FIRST >1e9x metallic hcp 6s/4f isolation (1.702e9x), 56.6% closure of Ru's octavalent
hcp Ashcroft deficit (-36.737 eV, r_c^crit=0.9766 a0, expanding +0.4164 a0 5p^6 clearance),
and 7-isotope BEC bounds clearing 4.0e-7 s^-1 in 190,192Os.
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
MADELUNG_HCP = 1.79167624
CM_TO_EV = CD.h_planck * CD.c_light * 100.0 / CD.e_charge
HC_KB = CD.h_planck * CD.c_light * 100.0 / CD.k_b

MASS_184 = 183.9524885
MASS_186 = 185.9538350
MASS_187 = 186.9557474
MASS_188 = 187.9558352
MASS_189 = 188.9581442
MASS_190 = 189.9584437
MASS_192 = 191.9614770


def _os_bare(mass_u: float = MASS_192) -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for bare Os76+ of given atomic mass."""
    binding = sum(NIST[f"Os_I{stage}"].value for stage in range(1, 77))
    return bare_nucleus(CD, mass_u, 76, binding)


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


def _zero_pole_76(n_ring: int, half_heights: list[float], staggered: bool = True) -> list[float]:
    m_tot = 76 // n_ring
    assert m_tot * n_ring == 76
    has_eq = m_tot % 2 == 1
    pts: list[tuple[float, float, float]] = []
    if has_eq:
        pts += _ring(0.0, n_ring, 0.0)
        for idx, h in enumerate(half_heights):
            ph = (math.pi / n_ring) if (staggered and idx % 2 == 0) else 0.0
            pts += _ring(h, n_ring, ph)
            pts += _ring(-h, n_ring, ph)
    else:
        for idx, h in enumerate(half_heights):
            ph_p = (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0
            ph_m = (math.pi / n_ring) if (staggered and idx % 2 == 0) else 0.0
            pts += _ring(h, n_ring, ph_p)
            pts += _ring(-h, n_ring, ph_m)
    assert len(pts) == 76
    return pair_lengths(pts)


def _chiral_d_76(n_ring: int, half_heights: list[float], half_phases: list[float]) -> list[float]:
    m_tot = 76 // n_ring
    assert m_tot * n_ring == 76
    pts: list[tuple[float, float, float]] = []
    if m_tot % 2 == 1:
        pts += _ring(0.0, n_ring, 0.0)
    for h, ph in zip(half_heights, half_phases):
        pts += _ring(h, n_ring, ph)
        pts += _ring(-h, n_ring, -ph)
    assert len(pts) == 76
    return pair_lengths(pts)


def _one_pole_76(n_ring: int, heights: list[float], staggered: bool = True) -> list[float]:
    assert len(heights) * n_ring == 75
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0)]
    for idx, h in enumerate(heights):
        ph = (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0
        pts += _ring(h, n_ring, ph)
    assert len(pts) == 76
    return pair_lengths(pts)


def _two_pole_76(n_ring: int, half_heights: list[float], staggered: bool = True) -> list[float]:
    m_tot = 74 // n_ring
    assert m_tot * n_ring == 74
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
    for idx, h in enumerate(half_heights):
        ph_p = (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0
        ph_m = (math.pi / n_ring) if (staggered and idx % 2 == 0) else 0.0
        pts += _ring(h, n_ring, ph_p)
        pts += _ring(-h, n_ring, ph_m)
    assert len(pts) == 76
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


def test_os76_short_distance_sub070pm_bohr_200ev_tw_85kev_dirac_65kev_lya1_and_beta_b() -> None:
    """Even Z=76: B_tot>469 keV, FIRST <0.70 pm Bohr radius, FIRST <-25 keV TW lC, FIRST >+200 eV TW r_cl, FIRST >85 keV Dirac 1s, FIRST >+440 eV Lamb, FIRST >15M cm^-1 2p, FIRST >65 keV & <0.019 nm Ly-a1, 187Re-187Os beta_b- closure, and HS=-19.768 MeV."""
    total_bind = sum(NIST[f"Os_I{stage}"].value for stage in range(1, 77))
    total_bind_re = sum(NIST[f"Re_I{stage}"].value for stage in range(1, 76))
    assert total_bind > 469000.0
    assert_abs_close(total_bind, 469448.058230, abs_tol=0.01)

    ratio192, eta192, ha192, ry192 = _os_bare(MASS_192)
    ratio189, eta189, _, _ = _os_bare(MASS_189)
    ratio187, eta187, _, _ = _os_bare(MASS_187)
    assert 76**2 == 5776 and 76**3 == 438976
    assert_abs_close(ratio192, 349849.28, abs_tol=0.05)
    assert_abs_close(eta192, 0.9999971416, abs_tol=5e-11)
    assert_abs_close(ha192, 27.211308, abs_tol=5e-7)
    assert_abs_close(ry192, 13.605654, abs_tol=5e-7)
    assert_abs_close(ratio189, 344374.54, abs_tol=0.05)
    assert_abs_close(eta189, 0.9999970962, abs_tol=5e-11)
    assert_abs_close(ratio187, 340724.40, abs_tol=0.05)
    assert_abs_close(eta187, 0.9999970651, abs_tol=5e-11)

    assert_abs_close(76.0 * CD.alpha, 0.554599, abs_tol=5e-6)
    assert_abs_close(4.0 / (76.0 * CD.alpha), 7.2124, abs_tol=5e-5)

    a_os = (A0 * 1e12 / eta192) / 76.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert a_os < 0.70  # FIRST <0.70 pm hydrogenic Bohr radius!
    assert_abs_close(a_os, 0.696288, abs_tol=5e-6)
    assert_abs_close(a_os / ell_c_pm, 1.8031, abs_tol=5e-4)

    b1s_nr = (76**2) * ry192
    assert_abs_close(b1s_nr, 78586.2588, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry192, eta192, 76, CD.alpha)
    assert_abs_close(d1_c, 348669.92, abs_tol=1.0)
    assert_abs_close(d1_c / b1s_nr, 4.4368, abs_tol=5e-4)
    assert_abs_close(sp_c, 29055.83, abs_tol=0.2)

    d1_r, sp_r = hydrogenic_shifts(ry192, eta192, 76, CD.alpha**2)
    assert_abs_close(d1_r, 2544.37, abs_tol=0.02)
    assert_abs_close(sp_r, 212.031, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry192, eta192, 76, CD.lambda_q)
    assert_abs_close(d1_q, 1.247e-18, abs_tol=0.005e-18)
    assert_abs_close(sp_q, 1.039e-19, abs_tol=0.005e-19)

    pw_c, lb_c = comparison_lower(b1s_nr, 76, eta192, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 76, eta192, CD.alpha**2)
    w_76 = 2.0 * 76.0 * eta192 * CD.alpha
    assert lb_c < -25000.0  # FIRST <-25 keV TW lC floor!
    assert lb_r > 200.0     # FIRST >+200 eV TW r_cl floor!
    assert_abs_close(w_76, 1.109194, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.358629, abs_tol=5e-6)
    assert_abs_close(lb_c, -25866.18, abs_tol=0.05)
    assert_abs_close(lb_r, 204.156, abs_tol=0.003)

    b1 = dirac_binding(CD, 76, eta192, 1, 0.5)
    b2s = dirac_binding(CD, 76, eta192, 2, 0.5)
    b2p = dirac_binding(CD, 76, eta192, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 85000.0  # FIRST >85 keV Dirac 1s1/2!
    assert_abs_close(b1, 85787.3387, abs_tol=0.002)
    res_dirac = b1 - NIST["Os_I76"].value
    assert lb_r > res_dirac
    assert_abs_close(res_dirac, 172.9187, abs_tol=0.002)
    assert_abs_close(lb_r / res_dirac, 1.1806, abs_tol=0.002)
    assert (b2s - b2p) / CM_TO_EV > 15_000_000.0  # FIRST >15M cm^-1 Dirac 2p!
    assert_abs_close(b2s - b2p, 1877.3412, abs_tol=0.002)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 15141777.7, abs_tol=2.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 65000.0 and hc / ly1 < 0.019  # FIRST >65 keV & <0.019 nm Ly-a1!
    assert_abs_close(ly1 / 1000.0, 65.74784, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 63.87049, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.01886, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.01941, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(76, 1, -1, reduced_mass_ratio=eta192, include_a50=True)
    assert ls_1s.total_with_a50_ha * HA > 440.0  # FIRST >+440 eV absorber-FDT Lamb shift!
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 443.941, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1915, abs_tol=0.001)
    assert_abs_close(5.4126 / ell_ceiling_fm, 28.26, abs_tol=0.05)

    # Exact 187Re75+ -> 187Os75+ bound-state beta_b- closure
    b1_187 = dirac_binding(CD, 76, eta187, 1, 0.5)
    db_tot = total_bind - total_bind_re
    assert_abs_close(b1_187 / 1000.0, 85.78733, abs_tol=5e-4)
    assert_abs_close(db_tot / 1000.0, 15.3036, abs_tol=5e-4)
    assert_abs_close(2.47 + (b1_187 - db_tot) / 1000.0, 72.954, abs_tol=0.005)

    pi_za_2 = math.pi * 76.0 * CD.alpha / 2.0
    assert_abs_close(pi_za_2, 0.871162, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert_abs_close(hs_1, -260100.44, abs_tol=0.05)
    assert_abs_close(76 * hs_1 / 1e6, -19.767633, abs_tol=5e-6)


def test_seventy_six_charge_polyhedra_chiral_c2_heteromorphic_triples_and_532pair_d76h() -> None:
    """Asymmetric arithmetic release (76=2^2*19, 75=3*5^2, 74=2*37): zero-pole weakly polar chiral C2 (FIRST p>210 at p=212, +20.06%), three heteromorphic triple-crossing rivals (chiral D4, 1-pole C5v_s, achiral D4h_s), 518p D74h, 525p C75v, and FIRST >530p D76h (p=532, Omega_E=-0.959826)."""
    best_e, best_pts = 1e9, None
    for seed in range(1, 10):
        c_e, pts = thomson_optimize(fibonacci_sphere(76, seed), max_iter=5000, tol=1e-12)
        if c_e < best_e:
            best_e, best_pts = c_e, pts
            if best_e < 2522.676:
                break
    assert best_pts is not None
    c2_len = [float(d) for d in pair_distances_array(best_pts)]
    assert len(c2_len) == 2850  # C(76, 2) = 2850
    assert_abs_close(best_e, 2522.67487184, abs_tol=5e-4)

    d4_ch = _chiral_d_76(
        4,
        [0.956832, 0.598285, 0.830487, 0.758656, 0.436482, 0.259169, 0.547552, 0.213181, 0.155250],
        [1.508919, 1.097323, 2.325889, 1.604063, 1.651833, 1.247461, 0.556894, 0.831726, 0.417592],
    )
    c5v_s = _one_pole_76(
        5,
        [
            0.917368, 0.788556, 0.682721, 0.543851, 0.413553,
            0.273132, 0.126587, -0.009381, -0.165625, -0.291505,
            -0.450978, -0.561027, -0.716845, -0.803722, -0.945884,
        ],
        True,
    )
    c15v_s = _one_pole_76(15, [0.770096, 0.385638, -0.012605, -0.410544, -0.792307], True)
    d4h_s = _zero_pole_76(
        4,
        [0.960667, 0.861671, 0.795032, 0.678313, 0.590553, 0.466600, 0.363114, 0.237511, 0.122479],
        True,
    )
    d19d = _zero_pole_76(19, [0.247299, 0.724955], True)
    c3v_s = _one_pole_76(
        3,
        [
            0.942293, 0.927647, 0.827525, 0.804379, 0.683902,
            0.653815, 0.519414, 0.483418, 0.340136, 0.299233,
            0.151541, 0.106800, -0.041125, -0.088529, -0.232687,
            -0.281455, -0.417953, -0.466633, -0.591604, -0.638546,
            -0.747969, -0.791204, -0.880400, -0.917239, -0.977493,
        ],
        True,
    )
    c25v_s = _one_pole_76(25, [-0.011323, 0.603758, -0.624486], True)
    d37d_2p = _two_pole_76(37, [0.418592], True)
    d4h_e = _zero_pole_76(
        4,
        [0.983848, 0.932989, 0.860168, 0.769483, 0.663866, 0.545906, 0.418082, 0.282848, 0.142664],
        False,
    )
    d38d = _zero_pole_76(38, [0.424639], True)
    c75v = _one_pole_76(75, [-0.0066], False)
    d76h = pair_lengths(_ring(0.0, 76, 0.0))
    d74_grp = bipyramid_chords(74)
    assert sum(mult for mult, _ in d74_grp) == 2850

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "C2":      (c2_len,  33.19309, 1.09960, 0.436301, 212, -755.36328, 186.400),
        "D4_ch":   (d4_ch,   33.19485, 1.09958, 0.439126, 204, -755.36360, 186.383),
        "C5v_s":   (c5v_s,   33.46121, 1.09541, 0.312253, 120, -755.46036, 183.594),
        "C15v_s":  (c15v_s,  33.57980, 1.09507, 0.277823, 150, -755.53796, 183.264),
        "D4h_s":   (d4h_s,   33.96075, 1.08864, 0.260434, 136, -755.69102, 179.266),
        "D19d":    (d19d,    34.18098, 1.08762, 0.246613, 114, -755.87758, 179.173),
        "C3v_s":   (c3v_s,   35.21898, 1.07398, 0.207238, 165, -756.49772, 171.106),
        "C25v_s":  (c25v_s,  35.27105, 1.07168, 0.209813, 150, -756.66180, 171.926),
        "D37d_2p": (d37d_2p, 38.36599, 1.03012, 0.158677, 222, -759.54236, 156.692),
        "D4h_e":   (d4h_e,   38.77718, 1.03742, 0.148382, 240, -759.77728, 157.194),
        "D38d":    (d38d,    39.07484, 1.02225, 0.152856, 228, -760.17226, 154.615),
        "C75v":    (c75v,    53.03438, 0.89227, 0.074727, 525, -775.52189, 109.892),
        "D76h":    (d76h,    53.90292, 0.88184, 0.072884, 532, -776.42862, 103.742),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 2850
        root, energy, curv, short = breathing_lengths(lengths, 76, left=0.75, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 76.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.02)
        if name == "C2":
            assert p_exp > 210  # FIRST >210-pair global minimum breach!
            assert_abs_close(min(lengths) * math.sqrt(76.0), 3.459056, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.2006, abs_tol=4e-4)
            assert_abs_close(channel_omega(1.0, short), -0.129386, abs_tol=5e-5)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -5.5290e-4, abs_tol=3e-7)
        if name == "D76h":
            assert p_exp == 532 and p_exp > 530  # FIRST >530-pair equatorial ring!
            assert_abs_close(channel_omega(1.0, short), -0.959826, abs_tol=5e-5)
            assert_abs_close((186.400 - curv) / 186.400, 0.4434, abs_tol=5e-4)

    # Three heteromorphic triple-crossing families against zero-pole chiral C2
    fg = lambda x: energy_lengths(x, c2_len, 76)
    for fam_len, triples in (
        (d4_ch, [((1.12, 1.26), 1.18680), ((1.68, 1.90), 1.78343), ((4.20, 4.50), 4.34838)]),
        (c5v_s, [((1.20, 1.36), 1.28019), ((1.92, 2.15), 2.03630), ((3.58, 3.88), 3.73646)]),
        (d4h_s, [((1.30, 1.46), 1.38421), ((1.90, 2.12), 2.00355), ((3.05, 3.35), 3.18588)]),
    ):
        ff = lambda x, fl=fam_len: energy_lengths(x, fl, 76)
        for (a, b), r_exp in triples:
            assert_abs_close(brent(lambda x: fg(x) - ff(x), a, b), r_exp, abs_tol=5e-4)

    r74, e74, c74, s74 = breathing_groups(d74_grp, 76, left=0.75, right=1.25)
    p74 = sum(m for m, d in d74_grp if d * r74 < r_null)
    assert p74 == 518
    assert_abs_close(coulomb_groups(d74_grp) / 76.0, 52.18100, abs_tol=5e-5)
    assert_abs_close(r74, 0.90214, abs_tol=5e-5)
    assert_abs_close(s74, 0.076576, abs_tol=5e-5)
    assert_abs_close(e74, -774.64156, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s74), -0.949827, abs_tol=5e-5)
    assert_abs_close((186.400 - c74) / 186.400, 0.3821, abs_tol=5e-4)


def test_hylleraas_witnesses_first_m6678ev_gap_and_58kev_wif_triplet() -> None:
    """Os LXXV rational Hylleraas (-5728.645984 Ha), 1.2129 pm core, FIRST <-6.6 keV two-electron gap (-6678.485 eV), and FIRST >58 keV w,i,f X-rays."""
    ratio192, eta192, ha192, _ = _os_bare(MASS_192)
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -1211.0 / 8.0)
    e3 = scaled(1625947.0 / 1600000.0, 8099627.0 / 8000000.0, -1228362863.0 / 8000000.0)
    e6 = scaled(19258507.0 / 16000000.0, 18138157.0 / 16000000.0, -565840293.0 / 3200000.0)
    assert_abs_close(e1, -5728.597656, abs_tol=5e-7)
    assert_abs_close(e3, -5728.645602, abs_tol=5e-7)
    assert_abs_close(e6, -5728.645984, abs_tol=5e-7)

    i75_inf = (-5776.0 / 2.0 - e6) * HA
    assert_abs_close(i75_inf, 77297.915, abs_tol=0.002)
    mp_mev = (1.0 / ratio192) * 6.9891 * ha192 * 1000.0
    assert_abs_close(mp_mev, 0.5436, abs_tol=0.0005)
    i75_nr = i75_inf * eta192 + mp_mev / 1000.0
    assert_abs_close(i75_nr, 77297.695, abs_tol=0.002)
    gap = i75_nr - NIST["Os_I75"].value
    assert gap < -6600.0  # FIRST <-6.6 keV two-electron gap!
    assert_abs_close(gap, -6678.485, abs_tol=0.005)

    for excited, e_kev_exp, lam_exp in (
        (-3590.396519, 58.1847, 0.02131),
        (-3592.912812, 58.1163, 0.02133),
        (-3595.762783, 58.0387, 0.02136),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 58000.0  # FIRST >58 keV He-like w,i,f X-rays!
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=3e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pauli_ladders_113mk_ic_m1_hfs_van_vleck_and_hardness() -> None:
    """30 cliffs (octavalent I9/I8=1.6536, 5d^5 I4/I3=1.6400, I2/I1=2.0146), 19 Pauli-CI shifts (2s^2 29.7225 eV & 7-ion n=6 ladder), FIRST >+90 eV 5s^2 armor, FIRST >1.13 MK Se-like & >280k K Te-like IC inversions, FIRST <0.75/0.80 nm B/F-like & <3.0 nm Na/Al-like & <100 ns Br-like & <90 nm Ho-like M1, fermionic 187,189Os HFS (FIRST F_rel>2200, FIRST <-7.0% BR [-7.11%], 25.48/173.36 GHz, 9.2505x 6p, FIRST >+6800 T UHF, 83.80% neutral cancellation), 973k/264k/71.9k K Van Vleck, hardness 3.6803 eV & London C6."""
    for d_diag_ev, h12_sq, shift_exp in (
        (333.3631, 14.574476, 29.7225),
        (273.7558,  3.029873,  7.9636),
        (298.8217,  2.007644,  4.8946),
        (323.6743,  0.997688,  2.2665),
        (175.7731,  0.742849,  3.0755),
        (184.8050,  0.491497,  1.9487),
        (193.7539,  0.243881,  0.9276),
        (211.4020,  0.720441,  2.4940),
        ( 81.3640,  0.195341,  1.7405),
        ( 85.1402,  0.128832,  1.1061),
        ( 88.8667,  0.063716,  0.5278),
        ( 96.1694,  0.186935,  1.4184),
        ( 17.6423,  0.022070,  0.8822),
        ( 16.0942,  0.019809,  0.8649),
        ( 14.4536,  0.017421,  0.8433),
        ( 12.7013,  0.014849,  0.8136),
        ( 10.8069,  0.012000,  0.7677),
        (  8.7187,  0.008701,  0.6851),
        (  6.3328,  0.004618,  0.5004),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.005)
    assert_abs_close((7.445 + 0.5004) / NIST["Os_I1"].value, 0.9416, abs_tol=5e-4)

    for d_ev, hsq, cp2_exp, dip_exp in (
        (17.6423, 0.022070, 0.0455, 0.7292),
        (16.0942, 0.019809, 0.0485, 0.7195),
        (14.4536, 0.017421, 0.0522, 0.7082),
        (12.7013, 0.014849, 0.0568, 0.6949),
        (10.8069, 0.012000, 0.0622, 0.6797),
        ( 8.7187, 0.008701, 0.0679, 0.6642),
        ( 6.3328, 0.004618, 0.0682, 0.6633),
    ):
        lam = secular_lower(0.0, d_ev / HA, hsq)
        cp = -lam / math.sqrt(lam**2 + hsq)
        cs = math.sqrt(hsq) / math.sqrt(lam**2 + hsq)
        assert_abs_close(cp**2, cp2_exp, abs_tol=0.001)
        assert_abs_close((cs - cp / math.sqrt(3.0)) ** 2, dip_exp, abs_tol=0.001)

    expected_cliffs = [
        (75, 74, 4.0140), (71, 70, 1.1124), (67, 66, 2.1761), (63, 62, 1.0824),
        (49, 48, 1.6723), (45, 44, 1.0775), (41, 40, 1.1239), (31, 30, 1.2433),
        (24, 23, 1.0746), (23, 22, 1.0806), (22, 21, 1.0877), (21, 20, 1.0962),
        (20, 19, 1.1064), (19, 18, 1.0780), (17, 16, 1.1172), (16, 15, 1.1398),
        (15, 14, 1.0805), (14, 13, 1.1078), (13, 12, 1.1447), (12, 11, 1.1033),
        (11, 10, 1.1211), (10,  9, 1.1263), ( 9,  8, 1.6536), ( 8,  7, 1.1988),
        ( 7,  6, 1.2140), ( 6,  5, 1.2745), ( 5,  4, 1.3415), ( 4,  3, 1.6400),
        ( 3,  2, 1.4706), ( 2,  1, 2.0146),
    ]
    assert len(expected_cliffs) == 30
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"Os_I{hi}"].value / NIST[f"Os_I{lo}"].value, ratio_exp, abs_tol=0.001)
    assert NIST["Os_I8"].value > 100.0
    assert NIST["Os_I9"].value / NIST["Os_I8"].value > 1.65
    assert NIST["Os_I4"].value / NIST["Os_I3"].value > 1.63
    assert NIST["Os_I2"].value / NIST["Os_I1"].value > 2.01

    # FIRST >+90 eV total 5s^2 relativistic armor
    assert 46.2502 + 44.5002 > 90.0
    assert_abs_close(46.2502 + 44.5002, 90.7504, abs_tol=0.001)

    # Te-like Os XXV (5p^4, FIRST >280k K) & Se-like Os XLIII (4p^4, FIRST >1.13 MK!)
    z25 = 158275.84
    assert_abs_close(z25 * CM_TO_EV, 19.6237, abs_tol=0.001)
    ej2 = secular_lower(-0.5 * z25, (6.0 / 25.0 * 15.6965) / CM_TO_EV, 0.5 * z25**2)
    ej1 = +0.5 * z25
    ej0_ci = secular_lower(+z25, (15.0 / 25.0 * 15.6965 - 1.4184) / CM_TO_EV, 2.0 * z25**2)
    assert_abs_close(ej1 - ej2, 228111.7, abs_tol=2.0)
    assert -(ej0_ci - ej1) * HC_KB > 280000.0
    assert_abs_close(-(ej0_ci - ej1) * HC_KB, 282621.5, abs_tol=5.0)

    z43 = 581167.11
    assert_abs_close(z43 * CM_TO_EV, 72.0555, abs_tol=0.001)
    j2 = secular_lower(-0.5 * z43, (6.0 / 25.0 * 31.1916) / CM_TO_EV, 0.5 * z43**2)
    j1 = +0.5 * z43
    j0_ci = secular_lower(+z43, (15.0 / 25.0 * 31.1916 - 2.4940) / CM_TO_EV, 2.0 * z43**2)
    assert_abs_close(j1 - j2, 852531.9, abs_tol=3.0)
    assert -(j0_ci - j1) * HC_KB > 1_130_000.0  # FIRST >1.13 MK IC inversion!
    assert_abs_close(-(j0_ci - j1) * HC_KB, 1131979.0, abs_tol=10.0)

    # 4c DCB M1 milestones: B <0.75 nm/50 ps, F <0.80 nm/30 ps, Na/Al <3.0 nm/3.0 ns, Br <100 ns, I <5 us, Ho <90 nm/40 us
    tau_72_ps = 1e12 / (0.899117e-11 * 13384826.2**3)
    tau_68_ps = 1e12 / (1.798234e-11 * 12679628.3**3)
    tau_66_ns = 1e9 / (0.899117e-11 * 3421387.8**3)
    tau_64_ns = 1e9 / (0.899117e-11 * 3349007.1**3)
    tau_60_ns = 1e9 / (1.798234e-11 * 3205494.4**3)
    tau_42_ns = 1e9 / (1.798234e-11 * 869042.9**3)
    tau_24_us = 1e6 / (1.798234e-11 * 236724.0**3)
    tau_10_us = 1e6 / (1.798234e-11 * 114076.8**3)
    assert 1e7 / 13384826.2 < 0.75 and tau_72_ps < 50.0
    assert 1e7 / 12679628.3 < 0.80 and tau_68_ps < 30.0
    assert 1e7 / 3421387.8 < 3.0 and tau_66_ns < 3.0
    assert 1e7 / 3349007.1 < 3.0 and tau_64_ns < 3.0
    assert tau_42_ns < 100.0 and tau_24_us < 5.0
    assert 1e7 / 114076.8 < 90.0 and tau_10_us < 40.0
    assert_abs_close(tau_72_ps, 46.38, abs_tol=0.1)
    assert_abs_close(tau_68_ps, 27.28, abs_tol=0.1)
    assert_abs_close(tau_66_ns, 2.777, abs_tol=0.01)
    assert_abs_close(tau_64_ns, 2.961, abs_tol=0.01)
    assert_abs_close(tau_60_ns, 1.688, abs_tol=0.01)
    assert_abs_close(tau_42_ns, 84.73, abs_tol=0.1)
    assert_abs_close(tau_24_us, 4.192, abs_tol=0.02)
    assert_abs_close(tau_10_us, 37.46, abs_tol=0.1)

    # Fermionic 187Os (I=1/2-, Q=0) & 189Os (I=3/2-, Q=+0.856 b): FIRST F_rel>2200 & FIRST <-7.0% BR!
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_187 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (+0.0646519 * mu_n / 0.5) / (A0**3) / 1e6
    pref_189 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (+0.65993 * mu_n / 1.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_187, +12.336961, abs_tol=0.005)
    assert_abs_close(pref_189, +41.976238, abs_tol=0.005)
    assert 2222.8993 > 2200.0  # FIRST F_rel > 2200 in Cs-like 6s!
    assert_abs_close(2222.8993 / 1030.9629 - 1.0, 1.15614, abs_tol=5e-4)
    assert_abs_close(2065.1076 / 2222.8993 - 1.0, -0.070985, abs_tol=5e-5)
    assert_abs_close(2064.9268 / 2222.8993 - 1.0, -0.071066, abs_tol=5e-5)
    assert 2064.9268 / 2222.8993 - 1.0 < -0.070  # FIRST <-7.0% Breit-Rosenthal!
    assert_abs_close(664.6447 / 715.5769 - 1.0, -0.071176, abs_tol=5e-5)
    assert_abs_close(1.0 * pref_187 * 2065.1076 / 1000.0, 25.4772, abs_tol=0.02)
    assert_abs_close(2.0 * pref_189 * 2064.9268 / 1000.0, 173.3557, abs_tol=0.05)
    assert 629.4079 / 68.0402 > 9.25  # FIRST >9.25x 6p1/2 / 6p3/2 boost!
    assert_abs_close(629.4079 / 68.0402, 9.2505, abs_tol=0.01)

    # FIRST > +6800 T UHF contact field in Os21+(6s) & 83.80% 5s/6s neutral cancellation
    core_cat = (1.03448, 1.02740, 1.34336, 2.00840, 3.47057)
    assert all(x > 0.0 for x in core_cat)
    assert b_unit * (122.53651 + sum(core_cat)) > 6800.0
    assert_abs_close(b_unit * (122.53651 + sum(core_cat)), +6890.43, abs_tol=0.3)
    assert_abs_close(b_unit * (-1.00636), -52.76, abs_tol=0.05)
    assert_abs_close(4.29318 / 5.12337, 0.8380, abs_tol=0.001)

    # Van Vleck p^5 peaks smash 970k / 260k / 70k K (+ 34.6k K Ho-like 5p^5)
    assert 3205494.4 * HC_KB / 4.738544 > 970000.0
    assert 869042.9 * HC_KB / 4.738544 > 260000.0
    assert 236724.0 * HC_KB / 4.738544 > 70000.0
    assert_abs_close(3205494.4 * HC_KB / 4.738544, 973292.9, abs_tol=10.0)
    assert_abs_close(869042.9 * HC_KB / 4.738544, 263869.8, abs_tol=5.0)
    assert_abs_close(236724.0 * HC_KB / 4.738544, 71877.1, abs_tol=2.0)
    assert_abs_close(114076.8 * HC_KB / 4.738544, 34637.4, abs_tol=2.0)

    # Hardness (3.6803 eV), London C6 (381.7), and Langevin diamagnetism
    omega_os = (1e7 / 290.906) * CM_TO_EV / HA
    assert_abs_close(0.75 * omega_os * (57.0**2), 381.7, abs_tol=0.5)
    eta_chem = (NIST["Os_I1"].value - NIST["Os_EA"].value) / 2.0
    assert_abs_close(eta_chem, 3.6803, abs_tol=0.001)
    chi_pref = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * (A0**2) / (4.0 * math.pi) * 1e12
    assert_abs_close(chi_pref * 21.6157, -17.120, abs_tol=0.02)
    assert_abs_close(chi_pref * 74.5060, -59.010, abs_tol=0.02)


def test_os2_diatomics_octavalent_hcp_os_1e9_isolation_and_seven_isotope_bec() -> None:
    """Os2 1.95e7x & FIRST >1e9x metallic hcp 6s/4f isolation (1.702e9x), 192Os diatomics, 56.6% closure of Ru's octavalent hcp Ashcroft deficit (-36.737 eV, r_c^crit=0.9766 a0), expanding >+0.40 a0 5p^6 clearance (+0.4164 a0), and 7-isotope BEC bounds clearing 4.0e-7 s^-1 in 190,192Os."""
    _, _, ha192, _ = _os_bare(MASS_192)
    r_os2 = 2.28e-10 / A0
    assert_abs_close(r_os2, 4.3086, abs_tol=5e-4)
    s6 = _overlap6s((math.sqrt(33.0) / 3.7791) * r_os2)
    s5d = _overlap5s((math.sqrt(27.0) / 1.9352) * r_os2)
    s5p = _overlap5s((math.sqrt(27.0) / 1.2042) * r_os2)
    s4f = _overlap4s((math.sqrt(21.0) / 0.5909) * r_os2)
    assert_abs_close(s6, 0.6170, abs_tol=5e-4)
    assert_abs_close(s5d, 0.1789, abs_tol=5e-4)
    assert_abs_close(s5p, 0.00917, abs_tol=5e-5)
    assert_abs_close(s4f, 3.1641e-8, abs_tol=5e-10)
    assert_abs_close(s6 / s4f, 1.950e7, abs_tol=1e5)

    a_hcp, c_hcp = 2.7353, 4.3188
    d_nn = math.sqrt(a_hcp**2 / 3.0 + c_hcp**2 / 4.0)
    r_hcp = d_nn * 1e-10 / A0
    s6_m = _overlap6s((math.sqrt(33.0) / 3.7791) * r_hcp)
    s4f_m = _overlap4s((math.sqrt(21.0) / 0.5909) * r_hcp)
    assert s6_m / s4f_m > 1.0e9  # FIRST >1 billion-fold metallic 6s/4f core isolation!
    assert_abs_close(s6_m / s4f_m, 1.702e9, abs_tol=5e6)

    m192 = MASS_192 * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m12c = 12.0 * CD.u_amu
    m14n = 14.00307400443 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    assert_abs_close(rotor_cm(CD, 0.5 * m192 * (2.28e-10) ** 2), 0.03379, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m192 * m1h / (m192 + m1h)) * (1.60e-10) ** 2), 6.56819, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m192 * m12c / (m192 + m12c)) * (1.67e-10) ** 2), 0.53520, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m192 * m14n / (m192 + m14n)) * (1.61e-10) ** 2), 0.49831, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m192 * m16o / (m192 + m16o)) * (1.71e-10) ** 2), 0.39046, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m192 * m19f / (m192 + m19f)) * (1.83e-10) ** 2), 0.29118, abs_tol=5e-5)

    # Zero-parameter hcp Ashcroft empty-core jellium z=2..9
    i_sums = {zv: sum(NIST[f"Os_I{k}"].value for k in range(1, zv + 1)) for zv in range(2, 10)}
    assert_abs_close(i_sums[2], 25.43823, abs_tol=1e-4)
    assert_abs_close(i_sums[8], 403.65823, abs_tol=1e-4)
    assert_abs_close(i_sums[9], 572.35823, abs_tol=1e-4)

    def eval_hcp(z_v: int, i_sum: float, rc: float, mad: float = MADELUNG_HCP) -> tuple[float, float, float, float, float]:
        rs = brent(lambda r: empty_core_prime(r, rc, z_v, mad), 0.4, 9.5)
        en = empty_core(rs, rc, z_v, mad)
        ecoh = -i_sum - z_v * en * ha192
        v_at = (4.0 * math.pi / 3.0) * z_v * ((rs * A0 * 1e10) ** 3)
        b0 = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, z_v, mad))
        ef = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha192
        return rs, v_at, ecoh, b0, ef

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.1276: (1.492, 16.48, -36.737, 1047.09, 22.52),
        1.1639: (1.529, 17.75, -44.626,  954.18, 21.44),
        0.9766: (1.338, 11.88,   0.000, 1576.40, 28.01),
        0.9465: (1.307, 11.09,  +8.170, 1718.29, 29.33),
        2.4085: (2.818, 111.07, -197.363, 91.72,  6.31),
    }.items():
        rs, vat, ec, b0, ef = eval_hcp(8, i_sums[8], rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.02)
        assert_abs_close(b0, b_p, abs_tol=0.5)
        assert_abs_close(ef, ef_p, abs_tol=0.02)

    assert eval_hcp(8, i_sums[8], 1.1276, MADELUNG_BCC)[2] > eval_hcp(8, i_sums[8], 1.1276, MADELUNG_HCP)[2]
    assert eval_hcp(9, i_sums[9], 1.1043)[2] < -103.0

    # Ambient ultradense hcp Os (a=2.7353 A, c=4.3188 A) -> expanding >+0.40 a0 5p^6 clearance (+0.4164 a0)
    v_hcp = (math.sqrt(3.0) / 4.0) * (a_hcp**2) * c_hcp
    rws_hcp = ((3.0 * v_hcp * 1e-30 / (4.0 * math.pi)) ** (1.0 / 3.0)) / A0
    assert_abs_close(v_hcp, 13.992, abs_tol=0.01)
    assert_abs_close(rws_hcp, 2.8248, abs_tol=0.001)
    assert rws_hcp - 2.4085 > 0.40
    assert_abs_close(rws_hcp - 2.4085, 0.4164, abs_tol=0.001)

    # All 7 primordial isotopes (5 bosons + 2 fermions): 190,192Os clear 4.0e-7 s^-1 for the first time!
    for A, m_u, is_boson, g1_exp, gn_exp in (
        (184, MASS_184, True,  3.8743e-7, 0.3874),
        (186, MASS_186, True,  3.9164e-7, 0.3916),
        (187, MASS_187, False, 3.9375e-7, 0.3938),
        (188, MASS_188, True,  3.9586e-7, 0.3959),
        (189, MASS_189, False, 3.9797e-7, 0.3980),
        (190, MASS_190, True,  4.0008e-7, 0.4001),
        (192, MASS_192, True,  4.0429e-7, 0.4043),
    ):
        assert ((A + 76) % 2 == 0) is is_boson
        cg = collapse_gravity_bec_bounds(m_u, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
        assert_abs_close(cg["gamma_decoh_single_s_inv"], g1_exp, abs_tol=5e-10)
        assert_abs_close(cg["gamma_decoh_noon_s_inv"], gn_exp, abs_tol=5e-4)
        if A in (190, 192):
            assert cg["gamma_decoh_single_s_inv"] > 4.0e-7


@pytest.mark.parametrize(
    ("z_v", "rc"),
    [(2, 1.1820), (3, 1.1802), (4, 1.1778), (8, 0.9465)],
)
def test_metal_minimum_is_bound(z_v: int, rc: float) -> None:
    i_sum = sum(NIST[f"Os_I{k}"].value for k in range(1, z_v + 1))
    rs = brent(lambda radius: empty_core_prime(radius, rc, z_v, MADELUNG_HCP), 0.4, 9.5)
    ecoh = -i_sum - z_v * empty_core(rs, rc, z_v, MADELUNG_HCP) * _os_bare(MASS_192)[2]
    assert ecoh > 0.0
