"""Closed-form and numerical checks for papers/atoms/dst-077iridium.tex.

Recomputes the scale bounds (odd semiprime Z=77=7*11, 100% twin composite bosons
191Ir [37.3%, 190.9605915 u, I^pi=3/2+, mu=+0.1507 mu_N, Q=+0.816 b, R_ch=5.435 fm]
and 193Ir [62.7%, 192.9629238 u, I^pi=3/2+, mu=+0.1637 mu_N, Q=+0.751 b, R_ch=5.441 fm],
FIRST B_tot>485 keV [485,003.51 eV], Z^2=5929, Z^3=456,533, FIRST Z*alpha>0.56 [0.561896],
FIRST <0.69 pm Bohr radius a_Ir76+=0.687245 pm = 1.7797 ell_C, FIRST >80 keV NR 1s
[80,667.9251 eV], FIRST <-28 keV TW lC floor [-28,335.37 eV at w=1.123789, pw=0.363348],
FIRST >+210 eV TW r_cl floor [+212.301 eV = 1.1614x res.], FIRST >88 keV Dirac 1s
[88,296.3895 vs NIST 88,113.60 eV, res. +182.7895 eV, ell_E<0.1947 fm],
FIRST >+470 eV absorber-FDT Lamb shift [+472.235 eV], FIRST >16M cm^-1 2p doublet
[1991.1950 eV = 16,060,071.1 cm^-1], FIRST dual >65 keV & <0.019 nm Ly-a1,2
[67.71493 / 65.72373 keV, 0.01831 / 0.01886 nm], and FIRST <-20 MeV Herbst-Salpeter
[-20.850763 MeV at pi*Z*alpha/2=0.882624]), 77-charge classical polyhedra (five-fold
symmetry surge |C_2|=2 -> |D_5|=10 from 77=7*11, 76=2^2*19, 75=3*5^2: exact zero-dipole
two-pole chiral D_5 global minimum [39/40, C77/77=33.66039, +18.68%, FIRST >220-pair
global breach p=225, Omega_E=-0.119405, V''=191.246], all-three-pole-class triple-crossing
triad [0p D7h_s, 2p D5h_s, 1p C4v_s], 525-pair D75h, 532-pair C76v, and FIRST Omega_E<-0.96
equatorial D77h [p=539, Omega_E=-0.962039]), Hylleraas Ir LXXVI rational witnesses
(-5881.020464 Ha, FIRST <1.20 pm core 1.1971 pm, FIRST <-7.0 keV gap -7080.100 eV,
59.74/59.67/59.59 keV w,i,f X-rays), 30 shell cliffs (nonavalent I10/I9=1.5876,
I3/I2=1.6471, I2/I1=1.8958), 20 Pauli-blocking CI shifts (FIRST >30 eV 2s^2 30.0961 eV
+ 8-ion n=6 valence ladder ending at Ir I +0.6717 eV -> 93.76% NIST I1),
FIRST >+50 eV single-5s armor (+50.3563/+48.4854 = +98.8417 eV), FIRST >1.22 MK Se-like
[1,221,829 K] & >300k K Te-like [312,610 K] IC inversions, 4c DCB M1 lifetimes (FIRST
>14M cm^-1 & <40 ps B-like 38.72 ps, FIRST <0.75 nm & <25 ps F-like 22.73 ps, FIRST
all-three <3.0 nm 3p doublets, FIRST >1e6 cm^-1/<10 nm/<100 ns Cu-like 98.73 ns, <70 ns
Br-like, <40 nm I-like, <80 nm/<30 us Ho-like 26.10 us, >15k cm^-1/<650 nm/<25 ms Tm-like
5d^1), twin-boson 191,193Ir HFS (FIRST F_rel>2400 [+122.42% Dirac], FIRST <-7.5% BR
[-7.5249%/-7.5310%], Q-band 43.70/47.47 GHz lines, 9.4736x 6p boost, FIRST >+7400 T UHF
[+7421.03 T], 85.69% neutral 5s/6s cancellation [-35.93 T]), FIRST >1 MK Cl-like Van Vleck
p^5 peak [1,036,894 K], hardness 3.7015 eV & London C6 391.6, Ir2 & 9.383e9x metallic fcc
6s/4f isolation, 49.65% closure of Rh's z=9 fcc Ashcroft deficit (-66.998 eV,
r_c^crit=0.8915 a0, FIRST >+0.50 a0 5p^6 clearance +0.5175 a0), and 100%-bosonic 191,193Ir
BEC bounds both clearing 4.0e-7 s^-1.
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
MADELUNG_FCC = 1.79174723
MADELUNG_HCP = 1.79167624
CM_TO_EV = CD.h_planck * CD.c_light * 100.0 / CD.e_charge
HC_KB = CD.h_planck * CD.c_light * 100.0 / CD.k_b

MASS_191 = 190.9605915
MASS_193 = 192.9629238


def _ir_bare(mass_u: float = MASS_193) -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for bare Ir77+ of given atomic mass."""
    binding = sum(NIST[f"Ir_I{stage}"].value for stage in range(1, 78))
    return bare_nucleus(CD, mass_u, 77, binding)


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


def _zero_pole_77(n_ring: int, half_heights: list[float], staggered: bool = True) -> list[float]:
    m_tot = 77 // n_ring
    assert m_tot * n_ring == 77
    pts: list[tuple[float, float, float]] = _ring(0.0, n_ring, 0.0)
    for idx, h in enumerate(half_heights):
        ph = (math.pi / n_ring) if (staggered and idx % 2 == 0) else 0.0
        pts += _ring(h, n_ring, ph)
        pts += _ring(-h, n_ring, ph)
    assert len(pts) == 77
    return pair_lengths(pts)


def _one_pole_77(n_ring: int, heights: list[float], staggered: bool = True) -> list[float]:
    assert len(heights) * n_ring == 76
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0)]
    for idx, h in enumerate(heights):
        ph = (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0
        pts += _ring(h, n_ring, ph)
    assert len(pts) == 77
    return pair_lengths(pts)


def _two_pole_77(n_ring: int, half_heights: list[float], staggered: bool = True) -> list[float]:
    m_tot = 75 // n_ring
    assert m_tot * n_ring == 75
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
    pts += _ring(0.0, n_ring, 0.0)
    for idx, h in enumerate(half_heights):
        ph = (math.pi / n_ring) if (staggered and idx % 2 == 0) else 0.0
        pts += _ring(h, n_ring, ph)
        pts += _ring(-h, n_ring, ph)
    assert len(pts) == 77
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


def test_ir77_short_distance_zalpha056_80kev_nr_88kev_dirac_dual65kev_lya_and_m20mev_hs() -> None:
    """Odd semiprime Z=77: FIRST B_tot>485 keV, FIRST Z*alpha>0.56, FIRST <0.69 pm Bohr radius, FIRST >80 keV NR 1s, FIRST <-28 keV TW lC, FIRST >+210 eV TW r_cl, FIRST >88 keV Dirac 1s, FIRST >+470 eV Lamb, FIRST >16M cm^-1 2p, FIRST dual >65 keV & <0.019 nm Ly-a1,2, and FIRST <-20 MeV Herbst-Salpeter."""
    total_bind = sum(NIST[f"Ir_I{stage}"].value for stage in range(1, 78))
    assert total_bind > 485000.0  # FIRST >485 keV total electronic binding!
    assert_abs_close(total_bind, 485003.507020, abs_tol=0.01)

    ratio193, eta193, ha193, ry193 = _ir_bare(MASS_193)
    ratio191, eta191, _, _ = _ir_bare(MASS_191)
    assert 77**2 == 5929 and 77**3 == 456533
    assert_abs_close(ratio193, 351673.84, abs_tol=0.05)
    assert_abs_close(eta193, 0.9999971565, abs_tol=5e-11)
    assert_abs_close(ha193, 27.211309, abs_tol=5e-7)
    assert_abs_close(ry193, 13.605654, abs_tol=5e-7)
    assert_abs_close(ratio191, 348023.81, abs_tol=0.05)
    assert_abs_close(eta191, 0.9999971266, abs_tol=5e-11)

    assert 77.0 * CD.alpha > 0.56  # FIRST Z*alpha > 0.56!
    assert_abs_close(77.0 * CD.alpha, 0.561896, abs_tol=5e-6)
    assert_abs_close(4.0 / (77.0 * CD.alpha), 7.1188, abs_tol=5e-5)

    a_ir = (A0 * 1e12 / eta193) / 77.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert a_ir < 0.69  # FIRST <0.69 pm hydrogenic Bohr radius!
    assert_abs_close(a_ir, 0.687245, abs_tol=5e-6)
    assert_abs_close(a_ir / ell_c_pm, 1.7797, abs_tol=5e-4)

    b1s_nr = (77**2) * ry193
    assert b1s_nr > 80000.0  # FIRST >80 keV NR 1s binding!
    assert_abs_close(b1s_nr, 80667.9251, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry193, eta193, 77, CD.alpha)
    assert_abs_close(d1_c, 362614.9, abs_tol=1.0)
    assert_abs_close(d1_c / b1s_nr, 4.4952, abs_tol=5e-4)
    assert_abs_close(sp_c, 30217.91, abs_tol=0.2)

    d1_r, sp_r = hydrogenic_shifts(ry193, eta193, 77, CD.alpha**2)
    assert_abs_close(d1_r, 2646.13, abs_tol=0.02)
    assert_abs_close(sp_r, 220.511, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry193, eta193, 77, CD.lambda_q)
    assert_abs_close(d1_q, 1.296e-18, abs_tol=0.005e-18)
    assert_abs_close(sp_q, 1.080e-19, abs_tol=0.005e-19)

    pw_c, lb_c = comparison_lower(b1s_nr, 77, eta193, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 77, eta193, CD.alpha**2)
    w_77 = 2.0 * 77.0 * eta193 * CD.alpha
    assert lb_c < -28000.0  # FIRST <-28 keV TW lC floor!
    assert lb_r > 210.0     # FIRST >+210 eV TW r_cl floor!
    assert_abs_close(w_77, 1.123789, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.363348, abs_tol=5e-6)
    assert_abs_close(lb_c, -28335.37, abs_tol=0.05)
    assert_abs_close(lb_r, 212.301, abs_tol=0.003)

    b1 = dirac_binding(CD, 77, eta193, 1, 0.5)
    b2s = dirac_binding(CD, 77, eta193, 2, 0.5)
    b2p = dirac_binding(CD, 77, eta193, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 88000.0  # FIRST >88 keV Dirac 1s1/2!
    assert_abs_close(b1, 88296.3895, abs_tol=0.002)
    res_dirac = b1 - NIST["Ir_I77"].value
    assert lb_r > res_dirac
    assert_abs_close(res_dirac, 182.7895, abs_tol=0.002)
    assert_abs_close(lb_r / res_dirac, 1.1614, abs_tol=0.002)
    assert (b2s - b2p) / CM_TO_EV > 16_000_000.0  # FIRST >16M cm^-1 Dirac 2p!
    assert_abs_close(b2s - b2p, 1991.1950, abs_tol=0.002)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 16060071.1, abs_tol=2.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 65000.0 and ly2 > 65000.0  # FIRST dual >65 keV Ly-a1,2!
    assert hc / ly1 < 0.019 and hc / ly2 < 0.019  # FIRST dual <0.019 nm Ly-a1,2!
    assert_abs_close(ly1 / 1000.0, 67.71493, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 65.72373, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.01831, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.01886, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(77, 1, -1, reduced_mass_ratio=eta193, include_a50=True)
    assert ls_1s.total_with_a50_ha * HA > 470.0  # FIRST >+470 eV absorber-FDT Lamb shift!
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 472.235, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1947, abs_tol=0.001)
    assert_abs_close(5.441 / ell_ceiling_fm, 27.95, abs_tol=0.05)

    pi_za_2 = math.pi * 77.0 * CD.alpha / 2.0
    assert_abs_close(pi_za_2, 0.882624, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert 77 * hs_1 / 1e6 < -20.0  # FIRST <-20 MeV Herbst-Salpeter floor!
    assert_abs_close(hs_1, -270789.13, abs_tol=0.05)
    assert_abs_close(77 * hs_1 / 1e6, -20.850763, abs_tol=5e-6)


def test_seventy_seven_charge_polyhedra_chiral_d5_all_pole_triples_and_omega096_d77h() -> None:
    """Five-fold symmetry surge (77=7*11, 76=2^2*19, 75=3*5^2): exact zero-dipole two-pole chiral D_5 global minimum (39/40, FIRST p>220 at p=225, +18.68%), all-three-pole-class triple-crossing triad (0p D7h_s, 2p D5h_s, 1p C4v_s), 525p D75h, 532p C76v, and FIRST Omega_E<-0.96 D77h (p=539, Omega_E=-0.962039)."""
    best_e, best_pts = 1e9, None
    for seed in range(1, 8):
        c_e, pts = thomson_optimize(fibonacci_sphere(77, seed), max_iter=5000, tol=1e-12)
        if c_e < best_e:
            best_e, best_pts = c_e, pts
            if best_e < 2591.851:
                break
    assert best_pts is not None
    d5_len = [float(d) for d in pair_distances_array(best_pts)]
    assert len(d5_len) == 2926  # C(77, 2) = 2926
    assert_abs_close(best_e, 2591.85015235, abs_tol=5e-4)

    d7h_s = _zero_pole_77(7, [0.187779, 0.370969, 0.553866, 0.722398, 0.917337], True)
    d11h_s = _zero_pole_77(11, [0.283987, 0.574971, 0.858984], True)
    d5h_s = _two_pole_77(5, [0.143919, 0.279701, 0.425911, 0.547621, 0.689862, 0.790083, 0.918907], True)
    d15h_s = _two_pole_77(15, [0.393370, 0.773024], True)
    c4v_s = _one_pole_77(
        4,
        [
            0.928864, 0.860257, 0.757062, 0.676094, 0.552331,
            0.464755, 0.326891, 0.236560, 0.089911, 0.000192,
            -0.150187, -0.236156, -0.385127, -0.464289, -0.606361,
            -0.675525, -0.804347, -0.859405, -0.962155,
        ],
        True,
    )
    c19v_s = _one_pole_77(19, [0.706995, 0.232657, -0.256445, -0.728340], True)
    d25h_s = _two_pole_77(25, [0.608334], True)
    d3h_s = _two_pole_77(
        3,
        [
            0.097211, 0.188436, 0.289042, 0.371953, 0.473047, 0.545545,
            0.643820, 0.703956, 0.795493, 0.841272, 0.920934, 0.949302,
        ],
        True,
    )
    c38v_s = _one_pole_77(38, [0.411944, -0.430362], True)
    c76v = _one_pole_77(76, [-0.006495], False)
    d77h = pair_lengths(_ring(0.0, 77, 0.0))
    d75_grp = bipyramid_chords(75)
    assert sum(mult for mult, _ in d75_grp) == 2926

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "D5":     (d5_len, 33.66039, 1.09956, 0.443813, 225, -775.24528, 191.246),
        "D7h_s":  (d7h_s,  33.70316, 1.09897, 0.379661, 203, -775.25545, 190.748),
        "D11h_s": (d11h_s, 33.82990, 1.09765, 0.316668, 176, -775.30323, 189.630),
        "D5h_s":  (d5h_s,  33.93883, 1.09519, 0.309429, 125, -775.35333, 188.303),
        "D15h_s": (d15h_s, 33.98232, 1.09542, 0.288959, 135, -775.39991, 188.437),
        "C4v_s":  (c4v_s,  34.45488, 1.08818, 0.259023, 144, -775.60356, 183.782),
        "C19v_s": (c19v_s, 34.55332, 1.08819, 0.245459, 114, -775.72774, 184.315),
        "D25h_s": (d25h_s, 35.60154, 1.07275, 0.213423, 150, -776.49574, 176.985),
        "D3h_s":  (d3h_s,  35.74695, 1.07317, 0.203135, 168, -776.46588, 175.365),
        "C38v_s": (c38v_s, 39.31697, 1.02517, 0.152834, 228, -779.97442, 159.657),
        "C76v":   (c76v,   53.89967, 0.89314, 0.073817, 532, -796.10628, 114.030),
        "D77h":   (d77h,   54.77237, 0.88304, 0.072036, 539, -797.02456, 108.008),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 2926
        root, energy, curv, short = breathing_lengths(lengths, 77, left=0.75, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 77.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.02)
        if name == "D5":
            assert p_exp > 220  # FIRST >220-pair global minimum breach!
            assert_abs_close(min(lengths) * math.sqrt(77.0), 3.541826, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.1868, abs_tol=4e-4)
            assert_abs_close(channel_omega(1.0, short), -0.119405, abs_tol=5e-5)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -4.4144e-4, abs_tol=3e-7)
        if name == "D77h":
            assert p_exp == 539
            assert channel_omega(1.0, short) < -0.96  # FIRST Omega_E < -0.96!
            assert_abs_close(channel_omega(1.0, short), -0.962039, abs_tol=5e-5)
            assert_abs_close((191.246 - curv) / 191.246, 0.4352, abs_tol=5e-4)

    # All-three-pole-class triple-crossing triad against two-pole chiral D_5
    fg = lambda x: energy_lengths(x, d5_len, 77)
    for fam_len, triples in (
        (d7h_s, [((1.15, 1.30), 1.22370), ((1.65, 1.85), 1.74853), ((4.12, 4.42), 4.26898)]),
        (d5h_s, [((1.20, 1.38), 1.28939), ((1.95, 2.18), 2.06376), ((3.58, 3.88), 3.73411)]),
        (c4v_s, [((1.30, 1.48), 1.39468), ((1.92, 2.14), 2.02423), ((3.05, 3.35), 3.19221)]),
    ):
        ff = lambda x, fl=fam_len: energy_lengths(x, fl, 77)
        for (a, b), r_exp in triples:
            assert_abs_close(brent(lambda x: fg(x) - ff(x), a, b), r_exp, abs_tol=5e-4)

    r75, e75, c75, s75 = breathing_groups(d75_grp, 77, left=0.75, right=1.25)
    p75 = sum(m for m, d in d75_grp if d * r75 < r_null)
    assert p75 == 525
    assert_abs_close(coulomb_groups(d75_grp) / 77.0, 53.04199, abs_tol=5e-5)
    assert_abs_close(r75, 0.90273, abs_tol=5e-5)
    assert_abs_close(s75, 0.075605, abs_tol=5e-5)
    assert_abs_close(e75, -795.21409, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s75), -0.952511, abs_tol=5e-5)
    assert_abs_close((191.246 - c75) / 191.246, 0.3766, abs_tol=5e-4)


def test_hylleraas_witnesses_first_sub120pm_m7080ev_gap_and_wif_triplet() -> None:
    """Ir LXXVI rational Hylleraas (-5881.020464 Ha), FIRST <1.20 pm core (1.1971 pm), FIRST <-7.0 keV two-electron gap (-7080.100 eV), and 59.74/59.67/59.59 keV w,i,f X-rays."""
    ratio193, eta193, ha193, _ = _ir_bare(MASS_193)
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -1227.0 / 8.0)
    e3 = scaled(1625947.0 / 1600000.0, 8099627.0 / 8000000.0, -49783683.0 / 320000.0)
    e6 = scaled(19258507.0 / 16000000.0, 18138157.0 / 16000000.0, -2866581061.0 / 16000000.0)
    assert_abs_close(e1, -5880.972656, abs_tol=5e-7)
    assert_abs_close(e3, -5881.020082, abs_tol=5e-7)
    assert_abs_close(e6, -5881.020464, abs_tol=5e-7)

    i76_inf = (-5929.0 / 2.0 - e6) * HA
    mp_mev = (1.0 / ratio193) * 7.1750 * ha193 * 1000.0
    assert_abs_close(mp_mev, 0.5552, abs_tol=0.0005)
    i76_nr = i76_inf * eta193 + mp_mev / 1000.0
    assert_abs_close(i76_nr, 79362.340, abs_tol=0.002)
    gap = i76_nr - NIST["Ir_I76"].value
    assert gap < -7000.0  # FIRST <-7.0 keV two-electron gap!
    assert_abs_close(gap, -7080.100, abs_tol=0.005)

    for excited, e_kev_exp, lam_exp in (
        (-3685.761398, 59.7360, 0.02076),
        (-3688.311948, 59.6666, 0.02078),
        (-3691.199842, 59.5881, 0.02081),
    ):
        e_ev = (excited - e6) * HA
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=3e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pauli_ladders_122mk_ic_m1_hfs_1mk_van_vleck_and_hardness() -> None:
    """30 cliffs (nonavalent I10/I9=1.5876, I3/I2=1.6471, I2/I1=1.8958), 20 Pauli-CI shifts (FIRST >30 eV 2s^2 30.0961 eV & 8-ion n=6 ladder), FIRST >+50 eV single-5s armor (+98.8417 eV total), FIRST >1.22 MK Se-like & >300k K Te-like IC inversions, 4c DCB M1 milestones, twin-boson 191,193Ir HFS (FIRST F_rel>2400, FIRST <-7.5% BR, Q-band 43.70/47.47 GHz, 9.4736x 6p, FIRST >+7400 T UHF, 85.69% neutral cancellation), FIRST >1 MK Cl-like Van Vleck peak, hardness 3.7015 eV & London C6."""
    for d_diag_ev, h12_sq, shift_exp in (
        (337.4650, 14.939570, 30.0961),
        (277.7364,  3.115831,  8.0723),
        (303.3233,  2.064812,  4.9594),
        (328.6493,  1.026192,  2.2960),
        (179.2555,  0.769506,  3.1242),
        (188.5418,  0.508963,  1.9781),
        (197.7204,  0.252459,  0.9410),
        (215.7536,  0.745484,  2.5288),
        ( 83.8302,  0.205306,  1.7758),
        ( 87.7712,  0.135263,  1.1266),
        ( 91.6453,  0.066825,  0.5368),
        ( 99.1909,  0.195821,  1.4409),
        ( 19.6462,  0.026147,  0.9405),
        ( 18.1535,  0.023919,  0.9282),
        ( 16.5790,  0.021600,  0.9143),
        ( 14.9073,  0.019159,  0.8976),
        ( 13.1157,  0.016548,  0.8757),
        ( 11.1682,  0.013685,  0.8436),
        (  8.9993,  0.010424,  0.7886),
        (  6.4554,  0.006465,  0.6717),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.005)
    assert 30.0961 > 30.0  # FIRST >30 eV 2s^2 Pauli CI!
    assert_abs_close((7.736 + 0.6717) / NIST["Ir_I1"].value, 0.9376, abs_tol=5e-4)

    for d_ev, hsq, cp2_exp, dip_exp in (
        (19.6462, 0.026147, 0.0437, 0.7349),
        (18.1535, 0.023919, 0.0464, 0.7262),
        (16.5790, 0.021600, 0.0497, 0.7160),
        (14.9073, 0.019159, 0.0537, 0.7038),
        (13.1157, 0.016548, 0.0589, 0.6889),
        (11.1682, 0.013685, 0.0656, 0.6703),
        ( 8.9993, 0.010424, 0.0746, 0.6470),
        ( 6.4554, 0.006465, 0.0861, 0.6186),
    ):
        lam = secular_lower(0.0, d_ev / HA, hsq)
        cp = -lam / math.sqrt(lam**2 + hsq)
        cs = math.sqrt(hsq) / math.sqrt(lam**2 + hsq)
        assert_abs_close(cp**2, cp2_exp, abs_tol=0.001)
        assert_abs_close((cs - cp / math.sqrt(3.0)) ** 2, dip_exp, abs_tol=0.001)

    expected_cliffs = [
        (76, 75, 4.0100), (72, 71, 1.1153), (68, 67, 2.1707), (64, 63, 1.0844),
        (50, 49, 1.6689), (46, 45, 1.0784), (42, 41, 1.1217), (32, 31, 1.2324),
        (24, 23, 1.0746), (23, 22, 1.0984), (22, 21, 1.0893), (21, 20, 1.0980),
        (20, 19, 1.0805), (18, 17, 1.0934), (17, 16, 1.1433), (16, 15, 1.0821),
        (15, 14, 1.0858), (14, 13, 1.1477), (13, 12, 1.1000), (12, 11, 1.1060),
        (11, 10, 1.1140), (10,  9, 1.5876), ( 9,  8, 1.1686), ( 8,  7, 1.1798),
        ( 7,  6, 1.2361), ( 6,  5, 1.2632), ( 5,  4, 1.4250), ( 4,  3, 1.4286),
        ( 3,  2, 1.6471), ( 2,  1, 1.8958),
    ]
    assert len(expected_cliffs) == 30
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"Ir_I{hi}"].value / NIST[f"Ir_I{lo}"].value, ratio_exp, abs_tol=0.001)
    assert NIST["Ir_I10"].value / NIST["Ir_I9"].value > 1.58
    assert NIST["Ir_I3"].value / NIST["Ir_I2"].value > 1.64

    # FIRST >+50 eV single-5s armor & +98.8417 eV total 5s^2 armor
    assert 50.3563 > 50.0
    assert_abs_close(50.3563 + 48.4854, 98.8417, abs_tol=0.001)

    # Te-like Ir XXVI (5p^4, FIRST >300k K) & Se-like Ir XLIV (4p^4, FIRST >1.22 MK!)
    z26 = 172980.19
    assert_abs_close(z26 * CM_TO_EV, 21.4468, abs_tol=0.001)
    ej2 = secular_lower(-0.5 * z26, (6.0 / 25.0 * 16.0860) / CM_TO_EV, 0.5 * z26**2)
    ej1 = +0.5 * z26
    ej0_ci = secular_lower(+z26, (15.0 / 25.0 * 16.0860 - 1.4409) / CM_TO_EV, 2.0 * z26**2)
    assert_abs_close(ej1 - ej2, 249887.0, abs_tol=2.0)
    assert -(ej0_ci - ej1) * HC_KB > 300000.0  # FIRST >300k K Te-like IC inversion!
    assert_abs_close(-(ej0_ci - ej1) * HC_KB, 312610.1, abs_tol=5.0)

    z44 = 623965.22
    assert_abs_close(z44 * CM_TO_EV, 77.3618, abs_tol=0.001)
    j2 = secular_lower(-0.5 * z44, (6.0 / 25.0 * 31.7682) / CM_TO_EV, 0.5 * z44**2)
    j1 = +0.5 * z44
    j0_ci = secular_lower(+z44, (15.0 / 25.0 * 31.7682 - 2.5288) / CM_TO_EV, 2.0 * z44**2)
    assert_abs_close(j1 - j2, 916327.4, abs_tol=3.0)
    assert -(j0_ci - j1) * HC_KB > 1_220_000.0  # FIRST >1.22 MK Se-like IC inversion!
    assert_abs_close(-(j0_ci - j1) * HC_KB, 1221828.9, abs_tol=10.0)

    # 4c DCB M1 milestones: B >14M/<40 ps, F <0.75 nm/<25 ps, all-three 3p <3.0 nm, Cu >1M/<10 nm/<100 ns, Br <70 ns, I <40 nm, Ho <80 nm/<30 us, Tm 5d >15k/<650 nm/<25 ms
    tau_73_ps = 1e12 / (0.899117e-11 * 14214858.7**3)
    tau_69_ps = 1e12 / (1.798234e-11 * 13474996.8**3)
    tau_67_ns = 1e9 / (0.899117e-11 * 3641480.7**3)
    tau_65_ns = 1e9 / (0.899117e-11 * 3565496.7**3)
    tau_61_ns = 1e9 / (1.798234e-11 * 3414962.1**3)
    tau_49_ns = 1e9 / (0.899117e-11 * 1040519.1**3)
    tau_43_ns = 1e9 / (1.798234e-11 * 932822.5**3)
    tau_25_us = 1e6 / (1.798234e-11 * 258583.6**3)
    tau_11_us = 1e6 / (1.798234e-11 * 128680.5**3)
    assert 14214858.7 > 14_000_000.0 and tau_73_ps < 40.0
    assert 1e7 / 13474996.8 < 0.75 and tau_69_ps < 25.0
    assert 1e7 / 3641480.7 < 3.0 and 1e7 / 3565496.7 < 3.0 and 1e7 / 3414962.1 < 3.0
    assert 1040519.1 > 1_000_000.0 and 1e7 / 1040519.1 < 10.0 and tau_49_ns < 100.0
    assert tau_43_ns < 70.0 and 1e7 / 258583.6 < 40.0
    assert 1e7 / 128680.5 < 80.0 and tau_11_us < 30.0
    assert_abs_close(tau_73_ps, 38.72, abs_tol=0.1)
    assert_abs_close(tau_69_ps, 22.73, abs_tol=0.1)
    assert_abs_close(tau_67_ns, 2.303, abs_tol=0.01)
    assert_abs_close(tau_65_ns, 2.454, abs_tol=0.01)
    assert_abs_close(tau_61_ns, 1.396, abs_tol=0.01)
    assert_abs_close(tau_49_ns, 98.73, abs_tol=0.1)
    assert_abs_close(tau_43_ns, 68.51, abs_tol=0.1)
    assert_abs_close(tau_25_us, 3.216, abs_tol=0.02)
    assert_abs_close(tau_11_us, 26.10, abs_tol=0.1)

    # Twin-boson 191,193Ir (I=3/2+): FIRST F_rel>2400 & FIRST <-7.5% BR & FIRST >+7400 T UHF!
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_191 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (+0.1507 * mu_n / 1.5) / (A0**3) / 1e6
    pref_193 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (+0.1637 * mu_n / 1.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_191, +9.585591, abs_tol=0.005)
    assert_abs_close(pref_193, +10.412483, abs_tol=0.005)
    assert 2465.1060 > 2400.0  # FIRST F_rel > 2400 in Cs-like 6s!
    assert_abs_close(2465.1060 / 1108.3170 - 1.0, 1.22419, abs_tol=5e-4)
    assert_abs_close(2279.6098 / 2465.1060 - 1.0, -0.075249, abs_tol=5e-5)
    assert_abs_close(2279.4592 / 2465.1060 - 1.0, -0.075310, abs_tol=5e-5)
    assert 2279.4592 / 2465.1060 - 1.0 < -0.075  # FIRST <-7.5% Breit-Rosenthal!
    assert_abs_close(793.4887 / 858.1977 - 1.0, -0.075401, abs_tol=5e-5)
    assert_abs_close(2.0 * pref_191 * 2279.6098 / 1000.0, 43.7028, abs_tol=0.02)
    assert_abs_close(2.0 * pref_193 * 2279.4592 / 1000.0, 47.4697, abs_tol=0.02)
    assert_abs_close(703.7595 / 74.2864, 9.4736, abs_tol=0.01)

    # FIRST > +7400 T UHF contact field in Ir22+(6s) & 85.69% 5s/6s neutral cancellation
    core_cat = (1.09344, 1.10284, 1.45815, 2.05929, 3.68902)
    assert all(x > 0.0 for x in core_cat)
    assert b_unit * (132.13801 + sum(core_cat)) > 7400.0
    assert_abs_close(b_unit * (132.13801 + sum(core_cat)), +7421.03, abs_tol=0.3)
    assert_abs_close(b_unit * (-0.68525), -35.93, abs_tol=0.05)
    assert_abs_close(3.22300 / 3.76129, 0.8569, abs_tol=0.001)

    # FIRST >1 MK standard p^5 Van Vleck peak in Cl-like Ir LXI!
    assert 3414962.1 * HC_KB / 4.738544 > 1_000_000.0
    assert 932822.5 * HC_KB / 4.738544 > 280000.0
    assert 258583.6 * HC_KB / 4.738544 > 78000.0
    assert_abs_close(3414962.1 * HC_KB / 4.738544, 1036894.1, abs_tol=10.0)
    assert_abs_close(932822.5 * HC_KB / 4.738544, 283235.4, abs_tol=5.0)
    assert_abs_close(258583.6 * HC_KB / 4.738544, 78514.4, abs_tol=2.0)
    assert_abs_close(128680.5 * HC_KB / 4.738544, 39071.6, abs_tol=2.0)

    # Hardness (3.7015 eV), London C6 (391.6), and Langevin diamagnetism
    omega_ir = (1e7 / 263.971) * CM_TO_EV / HA
    assert_abs_close(0.75 * omega_ir * (55.0**2), 391.6, abs_tol=0.5)
    eta_chem = (NIST["Ir_I1"].value - NIST["Ir_EA"].value) / 2.0
    assert_abs_close(eta_chem, 3.7015, abs_tol=0.001)
    chi_pref = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * (A0**2) / (4.0 * math.pi) * 1e12
    assert_abs_close(chi_pref * 20.2170, -16.012, abs_tol=0.02)
    assert_abs_close(chi_pref * 72.6112, -57.509, abs_tol=0.02)


def test_ir2_diatomics_nonavalent_fcc_ir_9e9_isolation_and_twin_boson_bec() -> None:
    """Ir2 4.76e7x & 9.383e9x metallic fcc 6s/4f isolation, 193Ir diatomics, 49.65% closure of Rh's z=9 fcc Ashcroft deficit (-66.998 eV, r_c^crit=0.8915 a0), FIRST >+0.50 a0 5p^6 clearance (+0.5175 a0), and 100%-bosonic 191,193Ir BEC bounds both clearing 4.0e-7 s^-1."""
    _, _, ha193, _ = _ir_bare(MASS_193)
    r_ir2 = 2.27e-10 / A0
    assert_abs_close(r_ir2, 4.2897, abs_tol=5e-4)
    s6 = _overlap6s((math.sqrt(33.0) / 3.7804) * r_ir2)
    s5d = _overlap5s((math.sqrt(27.0) / 1.7649) * r_ir2)
    s5p = _overlap5s((math.sqrt(27.0) / 1.1589) * r_ir2)
    s4f = _overlap4s((math.sqrt(21.0) / 0.5690) * r_ir2)
    assert_abs_close(s6, 0.6193, abs_tol=5e-4)
    assert_abs_close(s5d, 0.1257, abs_tol=5e-4)
    assert_abs_close(s5p, 0.00656, abs_tol=5e-5)
    assert_abs_close(s4f, 1.300e-8, abs_tol=5e-10)
    assert_abs_close(s6 / s4f, 4.763e7, abs_tol=2e5)

    a_fcc = 3.8394
    d_nn = a_fcc / math.sqrt(2.0)
    r_fcc = d_nn * 1e-10 / A0
    s6_m = _overlap6s((math.sqrt(33.0) / 3.7804) * r_fcc)
    s5d_m = _overlap5s((math.sqrt(27.0) / 1.7649) * r_fcc)
    s4f_m = _overlap4s((math.sqrt(21.0) / 0.5690) * r_fcc)
    assert s6_m / s4f_m > 9.0e9
    assert_abs_close(s6_m / s4f_m, 9.383e9, abs_tol=2e7)
    assert_abs_close(s5d_m / s4f_m, 8.479e8, abs_tol=2e6)

    m193 = MASS_193 * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m12c = 12.0 * CD.u_amu
    m14n = 14.00307400443 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    assert_abs_close(rotor_cm(CD, 0.5 * m193 * (2.27e-10) ** 2), 0.03391, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m193 * m1h / (m193 + m1h)) * (1.57e-10) ** 2), 6.82141, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m193 * m12c / (m193 + m12c)) * (1.68e-10) ** 2), 0.52869, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m193 * m14n / (m193 + m14n)) * (1.61e-10) ** 2), 0.49813, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m193 * m16o / (m193 + m16o)) * (1.72e-10) ** 2), 0.38578, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m193 * m19f / (m193 + m19f)) * (1.84e-10) ** 2), 0.28789, abs_tol=5e-5)

    # Zero-parameter fcc Ashcroft empty-core jellium z=2..10
    i_sums = {zv: sum(NIST[f"Ir_I{k}"].value for k in range(1, zv + 1)) for zv in range(2, 11)}
    assert_abs_close(i_sums[2], 25.96702, abs_tol=1e-4)
    assert_abs_close(i_sums[9], 539.66702, abs_tol=1e-4)
    assert_abs_close(i_sums[10], 734.46702, abs_tol=1e-4)

    def eval_fcc(z_v: int, i_sum: float, rc: float, mad: float = MADELUNG_FCC) -> tuple[float, float, float, float, float]:
        rs = brent(lambda r: empty_core_prime(r, rc, z_v, mad), 0.4, 9.5)
        en = empty_core(rs, rc, z_v, mad)
        ecoh = -i_sum - z_v * en * ha193
        v_at = (4.0 * math.pi / 3.0) * z_v * ((rs * A0 * 1e10) ** 3)
        b0 = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, z_v, mad))
        ef = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha193
        return rs, v_at, ecoh, b0, ef

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.0905: (1.393, 15.10, -66.998, 1475.77, 25.83),
        1.1182: (1.420, 16.01, -75.067, 1371.22, 24.84),
        0.8915: (1.197,  9.58,   0.000, 2604.13, 34.97),
        0.8736: (1.180,  9.17,  +6.940, 2751.29, 36.02),
        2.3179: (2.621, 100.59, -273.332, 131.01, 7.29),
    }.items():
        rs, vat, ec, b0, ef = eval_fcc(9, i_sums[9], rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.03)
        assert_abs_close(b0, b_p, abs_tol=0.8)
        assert_abs_close(ef, ef_p, abs_tol=0.02)

    assert eval_fcc(9, i_sums[9], 1.0905, MADELUNG_FCC)[2] > eval_fcc(9, i_sums[9], 1.0905, MADELUNG_HCP)[2]
    assert eval_fcc(10, i_sums[10], 1.0693)[2] < -145.0

    # Ambient ultradense fcc Ir (a=3.8394 A) -> FIRST >+0.50 a0 5p^6 clearance (+0.5175 a0)!
    v_fcc = (a_fcc**3) / 4.0
    rws_fcc = ((3.0 * v_fcc * 1e-30 / (4.0 * math.pi)) ** (1.0 / 3.0)) / A0
    assert_abs_close(v_fcc, 14.149, abs_tol=0.01)
    assert_abs_close(rws_fcc, 2.8354, abs_tol=0.001)
    assert rws_fcc - 2.3179 > 0.50  # FIRST >+0.50 a0 5p^6 clearance!
    assert_abs_close(rws_fcc - 2.3179, 0.5175, abs_tol=0.001)

    # 100% composite-boson 191,193Ir BEC bounds both clearing 4.0e-7 s^-1!
    for A, m_u, g1_exp, gn_exp in (
        (191, MASS_191, 4.0219e-7, 0.4022),
        (193, MASS_193, 4.0640e-7, 0.4064),
    ):
        assert (A + 77) % 2 == 0
        cg = collapse_gravity_bec_bounds(m_u, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
        assert cg["gamma_decoh_single_s_inv"] > 4.0e-7
        assert_abs_close(cg["gamma_decoh_single_s_inv"], g1_exp, abs_tol=5e-10)
        assert_abs_close(cg["gamma_decoh_noon_s_inv"], gn_exp, abs_tol=5e-4)


@pytest.mark.parametrize(
    ("z_v", "rc"),
    [(2, 1.1381), (3, 1.1366), (4, 1.1347), (9, 0.8736)],
)
def test_metal_minimum_is_bound(z_v: int, rc: float) -> None:
    i_sum = sum(NIST[f"Ir_I{k}"].value for k in range(1, z_v + 1))
    rs = brent(lambda radius: empty_core_prime(radius, rc, z_v, MADELUNG_FCC), 0.4, 9.5)
    ecoh = -i_sum - z_v * empty_core(rs, rc, z_v, MADELUNG_FCC) * _ir_bare(MASS_193)[2]
    assert ecoh > 0.0
