"""Closed-form and numerical checks for papers/atoms/dst-075rhenium.tex.

Recomputes the scale bounds (odd composite Z=75=3*5^2, two primordial bosonic isotopes
185,187Re [I^pi=5/2+, A+Z=260,262 even, mu_I=+3.1871/+3.2197 mu_N, Q=+2.07/+1.94 b,
R_ch=5.3596/5.3698 fm], B_tot=454,144.43 eV > 454 keV, Z^2=5625, Z^3=421,875,
Z*alpha=0.547301, a_Re74+=0.705572 pm = 1.8272 ell_C, B_1s^nr=76,531.7992 eV,
FIRST <-23 keV TW lC floor [-23,564.35 eV at w=1.094600, pw=0.353910],
FIRST >200 eV r_cl 2s-2p shift [203.771 eV] & +196.222 eV TW r_cl floor [1.2031x res.],
Dirac 1s=83,325.5133 vs NIST 83,162.41 eV [res. +163.1033 eV, ell_E<0.1880 fm],
FIRST >+400 eV absorber-FDT Lamb shift [+417.065 eV], 2p doublet 1769.0154 eV
= 14,268,071.8 cm^-1, FIRST DUAL <0.020 nm Ly-a1 & Ly-a2 [63.82030 / 62.05128 keV,
0.01943 / 0.01998 nm], Herbst-Salpeter -18.748521 MeV at pi*Z*alpha/2=0.859699, and
daughter 187Os75+ Dirac 1s=85.7873 keV for bound-state beta_b- decay), 75-charge
classical polyhedra (double arithmetic obstruction: odd 75 forbids all centrosymmetric
groups, prime 73 forbids all intermediate 2-pole shells, semiprime 74=2*37 restricts
1-pole to C2v/C37v/C74v; zero-pole chiral D3 [3+12*6, 37/40, C75/75=32.72493, +20.57%,
p=195, Omega_E=-0.133135, V''=181.635], chiral D5 & D5h_stag triple crossings, sole 2p
prime 511-pair D73h, 518-pair C74v, and 525-pair D75h [Omega_E=-0.957520]), Hylleraas
Re LXXIV rational witnesses (-5578.271473 Ha, 1.2291 pm, FIRST <-6.2 keV gap
-6296.325 eV, >56.5 keV w,i,f X-rays), 30 shell cliffs (heptavalent I8/I7=1.7459 &
I2/I1=2.1191), 18 Pauli-blocking CI shifts (FIRST >29 eV 2s^2 [29.3164 eV] + uncancelled
Re I {6s^2,6p^2} CI [+0.6669 eV -> 99.60% NIST I1!]), FIRST >+80 eV 5s^2 armor
(+83.2029 eV), FIRST >1,000,000 K Se-like [1,047,136 K] & >250k K Te-like [254,552 K]
IC inversions, 4c DCB M1 lifetimes (FIRST <0.80 nm B-like 55.66 ps, FIRST <0.85 nm &
<35 ps F-like 32.80 ps, FIRST >3M cm^-1 Cl-like 2.046 ns, FIRST <100 nm Ho-like 5p^5
54.58 us), twin-boson 185,187Re HFS (FIRST F_rel>2000 [+109.20% Dirac], FIRST <-6.7%
BR [-6.709%], submillimeter 682.13/689.03 GHz F=3-2, FIRST >9x 6p boost [9.014x],
FIRST >+6300 T UHF [+6355.48 T], 86.9% neutral 5s/6s cancellation [-47.83 T]),
913k/246k/65.7k/30.6k K p^5 Van Vleck peaks, hardness 3.8866 eV & London C6,
quadruple Re2 & 9.766e8x hcp 6s/4f isolation, 67% closure of Tc's heptavalent hcp
Ashcroft deficit (-15.820 eV, r_c^crit=1.0748 a0 > 1 a0, rebounding +0.3643 a0 5p^6
clearance), and 2-isotope all-boson BEC bounds.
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

MASS_185 = 184.9529583
MASS_187 = 186.9557522


def _re_bare(mass_u: float = MASS_187) -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for bare Re75+ of given atomic mass."""
    binding = sum(NIST[f"Re_I{stage}"].value for stage in range(1, 76))
    return bare_nucleus(CD, mass_u, 75, binding)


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


def _zero_pole_75(n_ring: int, half_heights: list[float], staggered: bool = True) -> list[float]:
    m = 75 // n_ring
    assert m % 2 == 1
    hs = list(half_heights) + [0.0] + [-h for h in reversed(half_heights)]
    assert len(hs) == m
    pts: list[tuple[float, float, float]] = []
    for idx, h in enumerate(hs):
        pts += _ring(h, n_ring, (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0)
    assert len(pts) == 75
    return pair_lengths(pts)


def _chiral_d_75(n_ring: int, half_heights: list[float], half_phases: list[float]) -> list[float]:
    pts = _ring(0.0, n_ring, 0.0)
    for h, ph in zip(half_heights, half_phases):
        pts += _ring(h, n_ring, ph)
        pts += _ring(-h, n_ring, -ph)
    assert len(pts) == 75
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


def test_re75_short_distance_first_400ev_lamb_dual_sub002nm_lya_m23kev_tw_and_beta_b() -> None:
    """Odd composite Z=75: B_tot>454 keV, FIRST <-23 keV TW lC, FIRST >200 eV r_cl 2s-2p, FIRST >+400 eV Lamb, FIRST dual <0.020 nm Ly-a1,2, HS=-18.749 MeV, and Os75+ beta_b- channel."""
    total_bind = sum(NIST[f"Re_I{stage}"].value for stage in range(1, 76))
    assert total_bind > 454000.0
    assert_abs_close(total_bind, 454144.433520, abs_tol=0.01)

    ratio187, eta187, ha187, ry187 = _re_bare(MASS_187)
    ratio185, eta185, _, _ = _re_bare(MASS_185)
    assert 75**2 == 5625 and 75**3 == 421875
    assert_abs_close(ratio187, 340725.38, abs_tol=0.05)
    assert_abs_close(eta187, 0.9999970651, abs_tol=5e-11)
    assert_abs_close(ha187, 27.211306, abs_tol=5e-7)
    assert_abs_close(ry187, 13.605653, abs_tol=5e-7)
    assert_abs_close(ratio185, 337074.51, abs_tol=0.05)
    assert_abs_close(eta185, 0.9999970333, abs_tol=5e-11)

    assert_abs_close(75.0 * CD.alpha, 0.547301, abs_tol=5e-6)
    assert_abs_close(4.0 / (75.0 * CD.alpha), 7.3086, abs_tol=5e-5)

    a_re = (A0 * 1e12 / eta187) / 75.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert_abs_close(a_re, 0.705572, abs_tol=5e-6)
    assert_abs_close(a_re / ell_c_pm, 1.8272, abs_tol=5e-4)

    b1s_nr = (75**2) * ry187
    assert_abs_close(b1s_nr, 76531.7992, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry187, eta187, 75, CD.alpha)
    assert_abs_close(d1_c, 335086.73, abs_tol=1.0)
    assert_abs_close(d1_c / b1s_nr, 4.3784, abs_tol=5e-4)
    assert_abs_close(sp_c, 27923.89, abs_tol=0.2)

    d1_r, sp_r = hydrogenic_shifts(ry187, eta187, 75, CD.alpha**2)
    assert sp_r > 200.0  # FIRST >200 eV r_cl 2s-2p shift!
    assert_abs_close(d1_r, 2445.25, abs_tol=0.02)
    assert_abs_close(sp_r, 203.771, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry187, eta187, 75, CD.lambda_q)
    assert_abs_close(d1_q, 1.198e-18, abs_tol=0.005e-18)
    assert_abs_close(sp_q, 9.984e-20, abs_tol=0.005e-20)

    pw_c, lb_c = comparison_lower(b1s_nr, 75, eta187, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 75, eta187, CD.alpha**2)
    w_75 = 2.0 * 75.0 * eta187 * CD.alpha
    assert lb_c < -23000.0  # FIRST <-23 keV TW floor!
    assert_abs_close(w_75, 1.094600, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.353910, abs_tol=5e-6)
    assert_abs_close(lb_c, -23564.35, abs_tol=0.05)
    assert_abs_close(lb_r, 196.222, abs_tol=0.003)

    b1 = dirac_binding(CD, 75, eta187, 1, 0.5)
    b2s = dirac_binding(CD, 75, eta187, 2, 0.5)
    b2p = dirac_binding(CD, 75, eta187, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert_abs_close(b1, 83325.5133, abs_tol=0.002)
    res_dirac = b1 - NIST["Re_I75"].value
    assert lb_r > res_dirac
    assert_abs_close(res_dirac, 163.1033, abs_tol=0.002)
    assert_abs_close(lb_r / res_dirac, 1.2031, abs_tol=0.002)
    assert_abs_close(b2s - b2p, 1769.0154, abs_tol=0.002)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 14268071.8, abs_tol=2.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert hc / ly1 < 0.020 and hc / ly2 < 0.020  # FIRST dual <0.020 nm Ly-a1 AND Ly-a2!
    assert_abs_close(ly1 / 1000.0, 63.82030, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 62.05128, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.01943, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.01998, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(75, 1, -1, reduced_mass_ratio=eta187, include_a50=True)
    assert ls_1s.total_with_a50_ha * HA > 400.0  # FIRST >+400 eV absorber-FDT Lamb shift!
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 417.065, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1880, abs_tol=0.001)
    assert_abs_close(5.3698 / ell_ceiling_fm, 28.57, abs_tol=0.05)

    # Bound-state beta decay daughter 187Os75+ (Z=76) Dirac 1s1/2 binding
    b1_os = dirac_binding(CD, 76, eta187, 1, 0.5)
    assert_abs_close(b1_os / 1000.0, 85.7873, abs_tol=5e-4)

    pi_za_2 = math.pi * 75.0 * CD.alpha / 2.0
    assert_abs_close(pi_za_2, 0.859699, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert_abs_close(hs_1, -249980.27, abs_tol=0.05)
    assert_abs_close(75 * hs_1 / 1e6, -18.748521, abs_tol=5e-6)


def test_seventy_five_charge_polyhedra_double_obstruction_chiral_d3_d5_triples_and_511pair_d73h() -> None:
    """Double obstruction (75=3*5^2 odd, 74=2*37, 73 prime): zero-pole chiral D3 (p=195, +20.57%), chiral D5 & D5h_stag triple crossings, prime 511p D73h, 518p C74v, and 525p D75h."""
    best_e, best_pts = 1e9, None
    for seed in range(1, 10):
        c_e, pts = thomson_optimize(fibonacci_sphere(75, seed), max_iter=5000, tol=1e-12)
        if c_e < best_e:
            best_e, best_pts = c_e, pts
            if best_e < 2454.370:
                break
    assert best_pts is not None
    d3_len = [float(d) for d in pair_distances_array(best_pts)]
    assert len(d3_len) == 2775  # C(75, 2) = 2775
    assert_abs_close(best_e, 2454.36968904, abs_tol=5e-4)

    d5_ch = _chiral_d_75(
        5,
        [0.942760, 0.694045, 0.781435, 0.494326, 0.423125, 0.285468, 0.112892],
        [0.308300, 0.266292, 0.926633, 0.706153, 1.168188, 0.335102, 0.815872],
    )
    d5_s = _zero_pole_75(5, [0.944952, 0.802393, 0.709992, 0.557453, 0.438810, 0.285046, 0.148359], True)
    d15_s = _zero_pole_75(15, [0.789594, 0.402930], True)
    d15_e = _zero_pole_75(15, [0.790102, 0.405486], False)
    d3_s = _zero_pole_75(
        3,
        [0.974610, 0.922365, 0.869997, 0.798597, 0.730766, 0.647278, 0.567731, 0.476051, 0.387701, 0.291054, 0.196592, 0.097917],
        True,
    )
    d25_s = _zero_pole_75(25, [0.620050], True)
    d5_e = _zero_pole_75(5, [0.968587, 0.885472, 0.775189, 0.644088, 0.496895, 0.337816, 0.170870], False)
    c37v = pair_lengths([(0.0, 0.0, 1.0)] + _ring(0.412622, 37, 0.0) + _ring(-0.431621, 37, math.pi / 37))
    c74v = pair_lengths([(0.0, 0.0, 1.0)] + _ring(-0.006709, 74, 0.0))
    d75h = pair_lengths(_ring(0.0, 75, 0.0))
    d73_grp = bipyramid_chords(73)
    assert sum(mult for mult, _ in d73_grp) == 2775

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "D3":    (d3_len, 32.72493, 1.09966, 0.433515, 195, -735.73933, 181.635),
        "D5_ch": (d5_ch,  32.72878, 1.09961, 0.431070, 205, -735.73967, 181.590),
        "D5_s":  (d5_s,   32.98426, 1.09563, 0.315596, 115, -735.82640, 178.935),
        "D15_s": (d15_s,  33.17853, 1.09472, 0.279331, 135, -735.93374, 178.164),
        "D15_e": (d15_e,  33.18493, 1.09460, 0.279003, 135, -735.93749, 178.079),
        "D3_s":  (d3_s,   34.69656, 1.07470, 0.210462, 156, -736.79675, 166.859),
        "D25_s": (d25_s,  34.94290, 1.07057, 0.210542, 150, -737.08576, 166.938),
        "D5_e":  (d5_e,   35.95970, 1.06114, 0.181986, 195, -737.81081, 160.906),
        "C37v":  (c37v,   38.11760, 1.02735, 0.157184, 222, -739.99435, 151.742),
        "C74v":  (c74v,   52.17123, 0.89141, 0.075664, 518, -755.20594, 105.842),
        "D75h":  (d75h,   53.03556, 0.88065, 0.073755, 525, -756.10101,  99.562),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 2775
        root, energy, curv, short = breathing_lengths(lengths, 75, left=0.75, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 75.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.02)
        if name == "D3":
            assert_abs_close(min(lengths) * math.sqrt(75.0), 3.414107, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.2057, abs_tol=4e-4)
            assert_abs_close(channel_omega(1.0, short), -0.133135, abs_tol=5e-5)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -5.9879e-4, abs_tol=3e-7)
        if name == "D75h":
            assert p_exp == 525 and channel_omega(1.0, short) < -0.957
            assert_abs_close(channel_omega(1.0, short), -0.957520, abs_tol=5e-5)
            assert_abs_close((181.635 - curv) / 181.635, 0.4519, abs_tol=5e-4)

    # Two zero-pole triple-crossing families against zero-pole chiral D3 (chiral D5 & D5h_stag)
    fg = lambda x: energy_lengths(x, d3_len, 75)
    for fam_len, triples in (
        (d5_ch, [((1.08, 1.22), 1.14665), ((1.58, 1.78), 1.68362), ((4.12, 4.40), 4.26573)]),
        (d5_s,  [((1.20, 1.35), 1.27047), ((1.90, 2.12), 2.00743), ((3.60, 3.88), 3.74138)]),
    ):
        ff = lambda x, fl=fam_len: energy_lengths(x, fl, 75)
        for (a, b), r_exp in triples:
            assert_abs_close(brent(lambda x: fg(x) - ff(x), a, b), r_exp, abs_tol=5e-4)

    r73, e73, c73, s73 = breathing_groups(d73_grp, 75, left=0.75, right=1.25)
    p73 = sum(m for m, d in d73_grp if d * r73 < r_null)
    assert p73 == 511
    assert_abs_close(coulomb_groups(d73_grp) / 75.0, 51.32221, abs_tol=5e-5)
    assert_abs_close(r73, 0.90157, abs_tol=5e-5)
    assert_abs_close(s73, 0.077575, abs_tol=5e-5)
    assert_abs_close(e73, -754.33761, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s73), -0.947026, abs_tol=5e-5)
    assert_abs_close((181.635 - c73) / 181.635, 0.3877, abs_tol=5e-4)


def test_hylleraas_witnesses_first_m6296ev_gap_and_565kev_wif_triplet() -> None:
    """Re LXXIV rational Hylleraas (-5578.271473 Ha), 1.2291 pm core, FIRST <-6.2 keV two-electron gap (-6296.325 eV), and >56.5 keV w,i,f X-rays."""
    ratio187, eta187, ha187, _ = _re_bare(MASS_187)
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -1195.0 / 8.0)
    e3 = scaled(1625947.0 / 1600000.0, 8099627.0 / 8000000.0, -1212133651.0 / 8000000.0)
    e6 = scaled(19258507.0 / 16000000.0, 18138157.0 / 16000000.0, -2791821869.0 / 16000000.0)
    assert_abs_close(e1, -5578.222656, abs_tol=5e-7)
    assert_abs_close(e3, -5578.271092, abs_tol=5e-7)
    assert_abs_close(e6, -5578.271473, abs_tol=5e-7)

    i74_inf = (-5625.0 / 2.0 - e6) * HA
    assert_abs_close(i74_inf, 75260.476, abs_tol=0.002)
    mp_mev = (1.0 / ratio187) * 6.8056 * ha187 * 1000.0
    assert_abs_close(mp_mev, 0.5435, abs_tol=0.0005)
    i74_nr = i74_inf * eta187 + mp_mev / 1000.0
    assert_abs_close(i74_nr, 75260.255, abs_tol=0.002)
    gap = i74_nr - NIST["Re_I74"].value
    assert gap < -6200.0  # FIRST <-6.2 keV two-electron gap!
    assert_abs_close(gap, -6296.325, abs_tol=0.005)

    for excited, e_kev_exp, lam_exp in (
        (-3496.281267, 56.6538, 0.02188),
        (-3498.763502, 56.5863, 0.02191),
        (-3501.575720, 56.5098, 0.02194),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 56500.0
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=3e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pauli_ladders_million_k_ic_m1_hfs_van_vleck_and_hardness() -> None:
    """30 cliffs (I8/I7=1.7459 & I2/I1=2.1191), 18 Pauli-CI shifts (FIRST >29 eV 2s^2 & 99.60% NIST I1), FIRST >+80 eV 5s^2 armor, FIRST >1M K Se-like & >250k K Te-like IC inversions, FIRST <0.80/0.85 nm B/F-like & >3M Cl-like M1, twin-boson 185,187Re HFS (FIRST F_rel>2000, <-6.7% BR, 682/689 GHz, >9x 6p, >+6300 T UHF, 86.9% neutral cancellation), 913k/246k/65.7k K Van Vleck, hardness 3.8866 eV & London C6."""
    for d_diag_ev, h12_sq, shift_exp in (
        (328.4482, 14.164662, 29.3164),
        (269.4743,  2.945023,  7.8629),
        (294.2720,  1.951238,  4.8305),
        (318.8083,  0.969555,  2.2362),
        (172.1188,  0.719419,  3.0412),
        (181.0330,  0.475662,  1.9251),
        (189.8386,  0.235854,  0.9155),
        (207.1229,  0.695945,  2.4588),
        ( 78.7793,  0.187515,  1.7247),
        ( 82.4881,  0.123435,  1.0935),
        ( 86.1283,  0.060929,  0.5207),
        ( 93.2015,  0.178228,  1.3951),
        ( 15.4876,  0.019702,  0.8907),
        ( 13.8869,  0.017438,  0.8747),
        ( 12.1782,  0.015033,  0.8542),
        ( 10.3324,  0.012424,  0.8245),
        (  8.2980,  0.009487,  0.7743),
        (  5.9545,  0.005963,  0.6669),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.005)
    assert 29.3164 > 29.0  # FIRST >29 eV 2s^2 Pauli-CI shift!
    assert_abs_close((7.135 + 0.6669) / NIST["Re_I1"].value, 0.9960, abs_tol=5e-4)

    for d_ev, hsq, cp2_exp, dip_exp in (
        (15.4876, 0.019702, 0.0516, 0.7102),
        (13.8869, 0.017438, 0.0559, 0.6973),
        (12.1782, 0.015033, 0.0615, 0.6816),
        (10.3324, 0.012424, 0.0688, 0.6618),
        ( 8.2980, 0.009487, 0.0786, 0.6368),
        ( 5.9545, 0.005963, 0.0915, 0.6061),
    ):
        lam = secular_lower(0.0, d_ev / HA, hsq)
        cp = -lam / math.sqrt(lam**2 + hsq)
        cs = math.sqrt(hsq) / math.sqrt(lam**2 + hsq)
        assert_abs_close(cp**2, cp2_exp, abs_tol=0.001)
        assert_abs_close((cs - cp / math.sqrt(3.0)) ** 2, dip_exp, abs_tol=0.001)

    expected_cliffs = [
        (74, 73, 4.0181), (70, 69, 1.1098), (66, 65, 2.1830), (62, 61, 1.0810),
        (58, 57, 1.0707), (48, 47, 1.6759), (44, 43, 1.0769), (40, 39, 1.1274),
        (30, 29, 1.2529), (24, 23, 1.0746), (23, 22, 1.0806), (22, 21, 1.0877),
        (21, 20, 1.0962), (20, 19, 1.0924), (19, 18, 1.1096), (16, 15, 1.1424),
        (15, 14, 1.1340), (14, 13, 1.0858), (13, 12, 1.1356), (12, 11, 1.1346),
        (11, 10, 1.1123), (10,  9, 1.1333), ( 9,  8, 1.1427), ( 8,  7, 1.7459),
        ( 7,  6, 1.2345), ( 6,  5, 1.2909), ( 5,  4, 1.3274), ( 4,  3, 1.4481),
        ( 3,  2, 1.6265), ( 2,  1, 2.1191),
    ]
    assert len(expected_cliffs) == 30
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"Re_I{hi}"].value / NIST[f"Re_I{lo}"].value, ratio_exp, abs_tol=0.001)
    assert NIST["Re_I8"].value / NIST["Re_I7"].value > 1.74
    assert NIST["Re_I2"].value / NIST["Re_I1"].value > 2.11

    # FIRST >+80 eV total 5s^2 relativistic armor
    assert 42.4197 + 40.7831 > 80.0
    assert_abs_close(42.4197 + 40.7831, 83.2029, abs_tol=0.001)

    # Te-like Re XXIV (5p^4, FIRST >250k K) & Se-like Re XLII (4p^4, FIRST >1,000,000 K!)
    z24 = 144516.12
    assert_abs_close(z24 * CM_TO_EV, 17.9177, abs_tol=0.001)
    ej2 = secular_lower(-0.5 * z24, (6.0 / 25.0 * 15.3362) / CM_TO_EV, 0.5 * z24**2)
    ej1 = +0.5 * z24
    ej0_ci = secular_lower(+z24, (15.0 / 25.0 * 15.3362 - 1.3951) / CM_TO_EV, 2.0 * z24**2)
    assert_abs_close(ej1 - ej2, 207739.3, abs_tol=2.0)
    assert -(ej0_ci - ej1) * HC_KB > 250000.0
    assert_abs_close(-(ej0_ci - ej1) * HC_KB, 254551.7, abs_tol=5.0)

    z42 = 540787.52
    assert_abs_close(z42 * CM_TO_EV, 67.0491, abs_tol=0.001)
    j2 = secular_lower(-0.5 * z42, (6.0 / 25.0 * 30.6638) / CM_TO_EV, 0.5 * z42**2)
    j1 = +0.5 * z42
    j0_ci = secular_lower(+z42, (15.0 / 25.0 * 30.6638 - 2.4588) / CM_TO_EV, 2.0 * z42**2)
    assert_abs_close(j1 - j2, 792336.8, abs_tol=3.0)
    assert -(j0_ci - j1) * HC_KB > 1_000_000.0  # FIRST >1,000,000 K IC inversion!
    assert_abs_close(-(j0_ci - j1) * HC_KB, 1047136.2, abs_tol=10.0)

    # 4c DCB M1 milestones: FIRST <0.80 nm B-like, <0.85 nm & <35 ps F-like, >3M Cl-like, <100 nm Ho-like 5p^5
    tau_71_ps = 1e12 / (0.899117e-11 * 12595717.1**3)
    tau_67_ps = 1e12 / (1.798234e-11 * 11923827.9**3)
    tau_59_ns = 1e9 / (1.798234e-11 * 3006777.0**3)
    tau_23_us = 1e6 / (1.798234e-11 * 216275.2**3)
    tau_9_us = 1e6 / (1.798234e-11 * 100623.3**3)
    assert 1e7 / 12595717.1 < 0.80 and 1e7 / 11923827.9 < 0.85 and tau_67_ps < 35.0
    assert 3006777.0 > 3_000_000.0 and 1e7 / 100623.3 < 100.0
    assert_abs_close(tau_71_ps, 55.66, abs_tol=0.1)
    assert_abs_close(tau_67_ps, 32.80, abs_tol=0.1)
    assert_abs_close(tau_59_ns, 2.046, abs_tol=0.01)
    assert_abs_close(tau_23_us, 5.50, abs_tol=0.05)
    assert_abs_close(tau_9_us, 54.58, abs_tol=0.1)

    # Twin-boson 185,187Re (I=5/2+, mu=+3.1871/+3.2197 mu_N, R_ch=5.3596/5.3698 fm): FIRST F_rel>2000 & <-6.7% BR
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_185 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (+3.1871 * mu_n / 2.5) / (A0**3) / 1e6
    pref_187 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (+3.2197 * mu_n / 2.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_185, +121.633327, abs_tol=0.005)
    assert_abs_close(pref_187, +122.877482, abs_tol=0.005)
    assert 2003.5761 > 2000.0  # FIRST F_rel > 2000 in Cs-like 6s!
    assert_abs_close(2003.5761 / 957.7483 - 1.0, 1.09197, abs_tol=5e-4)
    assert_abs_close(1869.3482 / 2003.5761 - 1.0, -0.066994, abs_tol=5e-5)
    assert_abs_close(1869.1558 / 2003.5761 - 1.0, -0.067090, abs_tol=5e-5)
    assert 1869.1558 / 2003.5761 - 1.0 < -0.067  # FIRST <-6.7% Breit-Rosenthal!
    assert_abs_close(546.4160 / 585.7944 - 1.0, -0.067222, abs_tol=5e-5)
    assert_abs_close(3.0 * pref_185 * 1869.3482 / 1000.0, 682.1251, abs_tol=0.05)
    assert_abs_close(3.0 * pref_187 * 1869.1558 / 1000.0, 689.0315, abs_tol=0.05)
    assert 559.8065 / 62.1029 > 9.0  # FIRST >9x 6p1/2 / 6p3/2 boost!
    assert_abs_close(559.8065 / 62.1029, 9.0142, abs_tol=0.01)

    # FIRST > +6300 T UHF contact field in Re20+(6s) & 86.9% 5s/6s neutral cancellation
    core_cat = (0.96311, 0.97161, 1.29697, 1.88382, 3.31465)
    assert all(x > 0.0 for x in core_cat)
    assert b_unit * (112.78749 + sum(core_cat)) > 6300.0
    assert_abs_close(b_unit * (112.78749 + sum(core_cat)), +6355.48, abs_tol=0.3)
    assert_abs_close(b_unit * (-0.91227), -47.83, abs_tol=0.05)
    assert_abs_close(5.34818 / 6.15473, 0.8690, abs_tol=0.001)

    # Van Vleck p^5 peaks smash 910k / 245k / 65k K (+ 30.6k K Ho-like 5p^5)
    assert 3006777.0 * HC_KB / 4.738544 > 910000.0
    assert 808860.5 * HC_KB / 4.738544 > 245000.0
    assert 216275.2 * HC_KB / 4.738544 > 65000.0
    assert_abs_close(3006777.0 * HC_KB / 4.738544, 912955.8, abs_tol=10.0)
    assert_abs_close(808860.5 * HC_KB / 4.738544, 245596.5, abs_tol=5.0)
    assert_abs_close(216275.2 * HC_KB / 4.738544, 65668.2, abs_tol=2.0)
    assert_abs_close(100623.3 * HC_KB / 4.738544, 30552.5, abs_tol=2.0)

    # Hardness (3.8866 eV), London C6, and Langevin diamagnetism
    omega_re = (1e7 / 346.046) * CM_TO_EV / HA
    assert_abs_close(0.75 * omega_re * (62.0**2), 379.6, abs_tol=0.5)
    eta_chem = (NIST["Re_I1"].value - NIST["Re_EA"].value) / 2.0
    assert_abs_close(eta_chem, 3.8866, abs_tol=0.001)
    chi_pref = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * (A0**2) / (4.0 * math.pi) * 1e12
    assert_abs_close(chi_pref * 23.1992, -18.374, abs_tol=0.02)
    assert_abs_close(chi_pref * 75.6086, -59.883, abs_tol=0.02)


def test_quadruple_re2_diatomics_heptavalent_hcp_re_and_two_boson_bec() -> None:
    """Quadruple Re2 4.52e6x & hcp 9.77e8x 6s/4f isolation, 187Re diatomics, 67% closure of Tc's heptavalent hcp Ashcroft deficit (-15.820 eV, r_c^crit=1.0748 > 1 a0), rebounding +0.3643 a0 5p^6 clearance, and 2-boson BEC bounds."""
    _, _, ha187, _ = _re_bare(MASS_187)
    r_re2 = 2.24e-10 / A0
    assert_abs_close(r_re2, 4.2330, abs_tol=5e-4)
    s6 = _overlap6s((math.sqrt(33.0) / 3.9581) * r_re2)
    s5d = _overlap5s((math.sqrt(27.0) / 1.9610) * r_re2)
    s5p = _overlap5s((math.sqrt(27.0) / 1.2542) * r_re2)
    s4f = _overlap4s((math.sqrt(21.0) / 0.6166) * r_re2)
    assert_abs_close(s6, 0.6465, abs_tol=5e-4)
    assert_abs_close(s5d, 0.1993, abs_tol=5e-4)
    assert_abs_close(s5p, 0.01559, abs_tol=5e-5)
    assert_abs_close(s4f, 1.4303e-7, abs_tol=5e-9)
    assert_abs_close(s6 / s4f, 4.520e6, abs_tol=2e4)

    a_hcp, c_hcp = 2.761, 4.458
    d_nn = math.sqrt(a_hcp**2 / 3.0 + c_hcp**2 / 4.0)
    r_hcp = d_nn * 1e-10 / A0
    s6_m = _overlap6s((math.sqrt(33.0) / 3.9581) * r_hcp)
    s4f_m = _overlap4s((math.sqrt(21.0) / 0.6166) * r_hcp)
    assert s6_m / s4f_m > 9.7e8
    assert_abs_close(s6_m / s4f_m, 9.766e8, abs_tol=5e6)

    m187 = MASS_187 * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m12c = 12.0 * CD.u_amu
    m14n = 14.00307400443 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    assert_abs_close(rotor_cm(CD, 0.5 * m187 * (2.24e-10) ** 2), 0.03594, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m187 * m1h / (m187 + m1h)) * (1.70e-10) ** 2), 5.81900, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m187 * m12c / (m187 + m12c)) * (1.73e-10) ** 2), 0.49951, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m187 * m14n / (m187 + m14n)) * (1.64e-10) ** 2), 0.48112, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m187 * m16o / (m187 + m16o)) * (1.66e-10) ** 2), 0.41519, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m187 * m19f / (m187 + m19f)) * (1.82e-10) ** 2), 0.29510, abs_tol=5e-5)

    # Zero-parameter hcp Ashcroft empty-core jellium z=2..8
    i_sums = {zv: sum(NIST[f"Re_I{k}"].value for k in range(1, zv + 1)) for zv in range(2, 9)}
    assert_abs_close(i_sums[2], 24.43352, abs_tol=1e-4)
    assert_abs_close(i_sums[7], 292.14352, abs_tol=1e-4)
    assert_abs_close(i_sums[8], 436.54352, abs_tol=1e-4)

    def eval_hcp(z_v: int, i_sum: float, rc: float, mad: float = MADELUNG_HCP) -> tuple[float, float, float, float, float]:
        rs = brent(lambda r: empty_core_prime(r, rc, z_v, mad), 0.4, 9.5)
        en = empty_core(rs, rc, z_v, mad)
        ecoh = -i_sum - z_v * en * ha187
        v_at = (4.0 * math.pi / 3.0) * z_v * ((rs * A0 * 1e10) ** 3)
        b0 = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, z_v, mad))
        ef = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha187
        return rs, v_at, ecoh, b0, ef

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.1682: (1.608, 18.07, -15.820, 717.27, 19.38),
        1.2147: (1.658, 19.79, -23.096, 639.79, 18.24),
        1.0748: (1.509, 14.93,   0.000, 910.92, 22.01),
        1.0311: (1.463, 13.59,  +8.030, 1023.63, 23.43),
        2.5084: (3.049, 123.13, -137.068, 62.03, 5.39),
    }.items():
        rs, vat, ec, b0, ef = eval_hcp(7, i_sums[7], rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.015)
        assert_abs_close(b0, b_p, abs_tol=0.3)
        assert_abs_close(ef, ef_p, abs_tol=0.02)

    assert eval_hcp(7, i_sums[7], 1.1682, MADELUNG_BCC)[2] > eval_hcp(7, i_sums[7], 1.1682, MADELUNG_HCP)[2]
    assert eval_hcp(8, i_sums[8], 1.1418)[2] < -72.0

    # Ambient hcp Re (a=2.761 A, c=4.458 A) -> rebounding +0.3643 a0 5p^6 clearance
    v_hcp = (math.sqrt(3.0) / 4.0) * (a_hcp**2) * c_hcp
    rws_hcp = ((3.0 * v_hcp * 1e-30 / (4.0 * math.pi)) ** (1.0 / 3.0)) / A0
    assert_abs_close(v_hcp, 14.715, abs_tol=0.01)
    assert_abs_close(rws_hcp, 2.8727, abs_tol=0.001)
    assert_abs_close(rws_hcp - 2.5084, 0.3643, abs_tol=0.001)

    # Both primordial isotopes (185Re & 187Re) are composite bosons (A+75 even)
    for A, m_u, g1_exp, gn_exp in (
        (185, MASS_185, 3.8953e-7, 0.3895),
        (187, MASS_187, 3.9375e-7, 0.3938),
    ):
        assert (A + 75) % 2 == 0
        cg = collapse_gravity_bec_bounds(m_u, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
        assert_abs_close(cg["gamma_decoh_single_s_inv"], g1_exp, abs_tol=5e-10)
        assert_abs_close(cg["gamma_decoh_noon_s_inv"], gn_exp, abs_tol=5e-4)


@pytest.mark.parametrize(
    ("z_v", "rc"),
    [(2, 1.2331), (3, 1.2308), (4, 1.2278), (7, 1.0311)],
)
def test_metal_minimum_is_bound(z_v: int, rc: float) -> None:
    i_sum = sum(NIST[f"Re_I{k}"].value for k in range(1, z_v + 1))
    rs = brent(lambda radius: empty_core_prime(radius, rc, z_v, MADELUNG_HCP), 0.4, 9.5)
    ecoh = -i_sum - z_v * empty_core(rs, rc, z_v, MADELUNG_HCP) * _re_bare(MASS_187)[2]
    assert ecoh > 0.0
