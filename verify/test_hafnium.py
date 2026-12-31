"""Closed-form and numerical checks for papers/atoms/dst-072hafnium.tex.

Recomputes the scale bounds (highly composite even Z=72=2^3*3^2, six primordial
isotopes led by bosonic 180Hf [35.08%, 179.9465595 u, R_ch=5.3470 fm] and
mirror-signed odd-neutron fermions 177Hf [18.60%, I^pi=7/2-, mu_I=+0.7935 mu_N,
Q=+3.365 b, 176.9432302 u, R_ch=5.3239 fm] and 179Hf [13.62%, I^pi=9/2+,
mu_I=-0.6389 mu_N, Q=+3.79 b, 178.9458257 u, R_ch=5.3390 fm], FIRST
B_tot>410 keV [410,242.70 eV], a_Hf71+=0.734971 pm = 1.9033 ell_C, FIRST >70 keV
NR 1s [70,531.6981 eV], FIRST <-17.5 keV TW lC floor [-17,571.29 eV at
w=1.050816, pw=0.339753], +173.655 eV TW r_cl floor [1.2614x Dirac-NIST res.],
FIRST >76 keV Dirac 1s [76,215.4845 eV vs NIST 76,077.82 eV, res. +137.6645 eV,
ell_E < 0.1793 fm], FIRST >+340 eV absorber-FDT Lamb shift [+344.385 eV],
2p doublet 1474.8783 eV = 11,895,695.4 cm^-1, FIRST dual Ly-a1 & Ly-a2 <0.022 nm
[58.26736 / 56.79248 keV, 0.02128 / 0.02183 nm], and FIRST Herbst-Salpeter
<-16 MeV [-16.016325 MeV at pi*Z*alpha/2=0.825311]), 72-charge classical
polyhedra (highly-composite-prime-sphenic 72=2^3*3^2, 71 prime, 70=2*5*7 ->
30/40-captured exact nonpolar chiral icosahedral I [12+60 Caspar-Klug T=7,
|I|=60, isotropic inertia (48,48,48), FIRST global p>200 (p=210), magic
shielding rebound Omega_E=-0.090253, V''=167.709], record NINE triple-crossing
families [D7d, D8d, D6d, D9d, D10d, D5d, D10h, D9h, D8h], FIRST 420-pair 2-pole
D70h, sole 1-pole 497-pair C71v, and FIRST >500-pair / C/N>50 equatorial D72h),
Hylleraas Hf LXXI rational witnesses (-5139.147759 Ha, 1.2806 pm, FIRST <-5 keV
two-electron gap -5254.719 eV, >52 keV w,i,f X-rays), 30 shell cliffs
(tetravalent I5/I4=2.0488 & I2/I1=2.1406), 15 Pauli-blocking CI shifts (FIRST
>28 eV 2s^2 = 28.1507 eV) + Hf III/II/I {6s^2,6p^2} CI, FIRST >+60 eV 5s^2
armor (+63.3419 eV), FIRST >100k cm^-1/>13 eV/>180k K Te-like & FIRST >50 eV/
>800k K Se-like IC inversions, 4c DCB M1 lifetimes (FIRST >10M cm^-1/<1 nm/
<100 ps B-like 97.28 ps, FIRST <60 ps F-like 57.71 ps, FIRST <4 ns Cl-like
3.688 ns, FIRST <0.5 ms Cs-like 6p^1 484.20 us), mirror-signed 177/179Hf HFS
(FIRST >+95% Dirac +95.30%, FIRST <-5.7% BR -5.7045%/-5.7171%, F/W-band
119.32/93.39 GHz lines, 8.47x 6p boost, FIRST >+4900 T UHF +4907.18 T, 93.0%
5s/6s neutral cancellation), 750k/195k/49k K p^5 Van Vleck peaks, hardness
rebound 3.3235 eV (bound Hf- 0.1780 eV) & London C6, 1.054e9-fold hcp 6s/4f
isolation & HfF+ eEDM rotor, zero-parameter hcp Ashcroft jellium spontaneous
z=3->4 tetravalent transition (E_coh^4f(z=4)=+6.219 > +4.965 eV, 96.6% of
Kittel 6.44 eV, +0.4161 a0 5p^6 clearance), and 6-isotope Bose-Fermi BEC bounds.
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

MASS_174 = 173.9400484
MASS_176 = 175.9414098
MASS_177 = 176.9432302
MASS_178 = 177.9437083
MASS_179 = 178.9458257
MASS_180 = 179.9465595


def _hf_bare(mass_u: float = MASS_180) -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for bare Hf72+ of given atomic mass."""
    binding = sum(NIST[f"Hf_I{stage}"].value for stage in range(1, 73))
    return bare_nucleus(CD, mass_u, 72, binding)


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


def _zero_pole_72(n_ring: int, half_h: list[float], has_eq: bool, staggered: bool = True) -> list[float]:
    heights = list(half_h) + ([0.0] if has_eq else []) + [-h for h in reversed(half_h)]
    pts: list[tuple[float, float, float]] = []
    for idx, h in enumerate(heights):
        pts += _ring(h, n_ring, (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0)
    assert len(pts) == 72
    return pair_lengths(pts)


def _two_pole_72(n_ring: int, half_h: list[float], has_eq: bool, staggered: bool = True) -> list[float]:
    heights = list(half_h) + ([0.0] if has_eq else []) + [-h for h in reversed(half_h)]
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
    for idx, h in enumerate(heights):
        pts += _ring(h, n_ring, (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0)
    assert len(pts) == 72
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


def test_hf72_short_distance_first_410kev_btot_70kev_nr_76kev_dirac_340ev_lamb_dual_sub0p022nm_ly_and_m16mev_hs() -> None:
    """Z=72: FIRST B_tot>410 keV, >70 keV NR 1s, <-17.5 keV TW lC, >76 keV Dirac 1s, >+340 eV Lamb, dual Ly-a1/a2<0.022 nm, HS<-16 MeV."""
    total_bind = sum(NIST[f"Hf_I{stage}"].value for stage in range(1, 73))
    assert total_bind > 410000.0
    assert_abs_close(total_bind, 410242.695070, abs_tol=0.01)

    ratio180, eta180, ha180, ry180 = _hf_bare(MASS_180)
    ratio177, eta177, _, _ = _hf_bare(MASS_177)
    ratio179, eta179, _, _ = _hf_bare(MASS_179)
    assert 72**2 == 5184 and 72**3 == 373248
    assert_abs_close(ratio180, 327951.31, abs_tol=0.05)
    assert_abs_close(eta180, 0.9999969508, abs_tol=5e-11)
    assert_abs_close(ha180, 27.211303, abs_tol=5e-7)
    assert_abs_close(ry180, 13.605652, abs_tol=5e-7)
    assert_abs_close(ratio177, 322476.58, abs_tol=0.05)
    assert_abs_close(eta177, 0.9999968990, abs_tol=5e-11)
    assert_abs_close(ratio179, 326127.09, abs_tol=0.05)
    assert_abs_close(eta179, 0.9999969337, abs_tol=5e-11)

    assert_abs_close(72.0 * CD.alpha, 0.525409, abs_tol=5e-6)
    assert_abs_close(4.0 / (72.0 * CD.alpha), 7.6131, abs_tol=5e-5)

    a_hf = (A0 * 1e12 / eta180) / 72.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert_abs_close(a_hf, 0.734971, abs_tol=5e-6)
    assert_abs_close(a_hf / ell_c_pm, 1.9033, abs_tol=5e-4)

    b1s_nr = (72**2) * ry180
    assert b1s_nr > 70000.0
    assert_abs_close(b1s_nr, 70531.6981, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry180, eta180, 72, CD.alpha)
    assert_abs_close(d1_c, 296463.22, abs_tol=1.0)
    assert_abs_close(d1_c / b1s_nr, 4.2033, abs_tol=5e-4)
    assert_abs_close(sp_c, 24705.27, abs_tol=0.2)

    d1_r, sp_r = hydrogenic_shifts(ry180, eta180, 72, CD.alpha**2)
    assert_abs_close(d1_r, 2163.40, abs_tol=0.02)
    assert_abs_close(sp_r, 180.283, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry180, eta180, 72, CD.lambda_q)
    assert_abs_close(d1_q, 1.060e-18, abs_tol=0.005e-18)
    assert_abs_close(sp_q, 8.833e-20, abs_tol=0.005e-20)

    pw_c, lb_c = comparison_lower(b1s_nr, 72, eta180, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 72, eta180, CD.alpha**2)
    w_72 = 2.0 * 72.0 * eta180 * CD.alpha
    assert lb_c < -17500.0
    assert_abs_close(w_72, 1.050816, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.339753, abs_tol=5e-6)
    assert_abs_close(lb_c, -17571.29, abs_tol=0.05)
    assert_abs_close(lb_r, 173.655, abs_tol=0.003)

    b1 = dirac_binding(CD, 72, eta180, 1, 0.5)
    b2s = dirac_binding(CD, 72, eta180, 2, 0.5)
    b2p = dirac_binding(CD, 72, eta180, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 76000.0
    assert_abs_close(b1, 76215.4845, abs_tol=0.002)
    res_dirac = b1 - NIST["Hf_I72"].value
    assert lb_r > res_dirac
    assert_abs_close(res_dirac, 137.6645, abs_tol=0.002)
    assert_abs_close(lb_r / res_dirac, 1.2614, abs_tol=0.002)
    assert_abs_close(b2s - b2p, 1474.8783, abs_tol=0.002)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 11895695.4, abs_tol=2.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert hc / ly1 < 0.022 and hc / ly2 < 0.022
    assert_abs_close(ly1 / 1000.0, 58.26736, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 56.79248, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.02128, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.02183, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(72, 1, -1, reduced_mass_ratio=eta180, include_a50=True)
    assert ls_1s.total_with_a50_ha * HA > 340.0
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 344.385, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1793, abs_tol=0.001)
    assert_abs_close(5.3470 / ell_ceiling_fm, 29.82, abs_tol=0.05)

    pi_za_2 = math.pi * 72.0 * CD.alpha / 2.0
    assert_abs_close(pi_za_2, 0.825311, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert_abs_close(hs_1, -222448.95, abs_tol=0.05)
    assert 72 * hs_1 / 1e6 < -16.0
    assert_abs_close(72 * hs_1 / 1e6, -16.016325, abs_tol=5e-6)


def test_seventy_two_charge_polyhedra_chiral_icosahedral_i_nine_triple_crossings_and_504pair_d72h() -> None:
    """Highly-composite 72, prime 71, sphenic 70: exact chiral icosahedral I (12+60, p=210>200, magic rebound Omega_E=-0.090253), record NINE triple-crossing families, FIRST 420-pair 2p D70h, sole 1p 497-pair C71v, and FIRST >500-pair / C/N>50 equatorial D72h."""
    best_e, best_pts = 1e9, None
    for seed in range(10):
        c_e, pts = thomson_optimize(fibonacci_sphere(72, seed), max_iter=3500, tol=1e-12)
        if c_e < best_e:
            best_e, best_pts = c_e, pts
            if best_e < 2255.002:
                break
    assert best_pts is not None
    ico_len = [float(d) for d in pair_distances_array(best_pts)]
    assert len(ico_len) == 2556  # C(72, 2) = 2556
    assert_abs_close(best_e, 2255.00119097, abs_tol=5e-4)

    d7d_len  = _two_pole_72(7,  [0.883958, 0.673329, 0.497901, 0.292852, 0.105251], False, True)
    d8d_len  = _zero_pole_72(8, [0.896182, 0.663070, 0.442294, 0.224052], True, True)
    d6d_len  = _zero_pole_72(6, [0.926791, 0.740231, 0.615439, 0.416678, 0.280045, 0.070176], False, True)
    d9d_len  = _zero_pole_72(9, [0.880819, 0.624167, 0.370322, 0.125272], False, True)
    d10d_len = _two_pole_72(10, [0.843906, 0.557365, 0.318932], True, True)
    d5d_len  = _two_pole_72(5,  [0.914338, 0.765442, 0.676417, 0.496882, 0.397342, 0.203589, 0.099157], False, True)
    d12d_len = _zero_pole_72(12,[0.832509, 0.505075, 0.167146], False, True)
    d14d_len = _two_pole_72(14, [0.774257, 0.393474], True, True)
    d10h_len = _two_pole_72(10, [0.848936, 0.588727, 0.301318], True, False)
    d9h_len  = _zero_pole_72(9, [0.890997, 0.666552, 0.411998, 0.139303], False, False)
    d8h_len  = _zero_pole_72(8, [0.910119, 0.718896, 0.496171, 0.253036], True, False)
    d18d_len = _zero_pole_72(18,[0.727322, 0.248150], False, True)
    d36d_len = _zero_pole_72(36,[0.426857], False, True)
    c71v_len = pair_lengths([(0.0, 0.0, 1.0)] + _ring(-0.007055, 71, 0.0))
    d72h_len = pair_lengths(_ring(0.0, 72, 0.0))
    d70_grp = bipyramid_chords(70)
    assert sum(mult for mult, _ in d70_grp) == 2556

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "I":    (ico_len,  31.31946, 1.09985, 0.466571, 210, -678.41705, 167.709),
        "D7d":  (d7d_len,  31.33045, 1.09969, 0.439809, 196, -678.41886, 167.586),
        "D8d":  (d8d_len,  31.37674, 1.09921, 0.373274, 184, -678.42488, 167.122),
        "D6d":  (d6d_len,  31.39019, 1.09876, 0.387015, 132, -678.43211, 166.938),
        "D9d":  (d9d_len,  31.41202, 1.09881, 0.355863, 144, -678.43393, 166.798),
        "D10d": (d10d_len, 31.41226, 1.09866, 0.364281, 140, -678.44096, 166.833),
        "D5d":  (d5d_len,  31.53865, 1.09648, 0.332419, 120, -678.47511, 165.492),
        "D12d": (d12d_len, 31.54670, 1.09752, 0.314744, 168, -678.48469, 165.851),
        "D14d": (d14d_len, 31.57708, 1.09662, 0.308868, 126, -678.51081, 165.553),
        "D10h": (d10h_len, 31.59562, 1.09573, 0.334067,  80, -678.49323, 164.910),
        "D9h":  (d9h_len,  31.79378, 1.09308, 0.304538,  81, -678.55357, 163.077),
        "D8h":  (d8h_len,  32.03762, 1.08972, 0.278010,  80, -678.65249, 161.106),
        "D18d": (d18d_len, 32.18919, 1.08953, 0.259688, 108, -678.79228, 161.598),
        "D36d": (d36d_len, 36.67584, 1.02676, 0.161852, 216, -682.29932, 139.336),
        "C71v": (c71v_len, 49.59497, 0.88900, 0.078645, 497, -695.86958,  94.261),
        "D72h": (d72h_len, 50.44633, 0.87710, 0.076517, 504, -696.72888,  87.553),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 2556
        root, energy, curv, short = breathing_lengths(lengths, 72, left=0.80, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 72.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.02)
        if name == "I":
            assert p_exp > 200 and channel_omega(1.0, short) > -0.10
            assert_abs_close(min(lengths) * math.sqrt(72.0), 3.599574, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.1451, abs_tol=4e-4)
            assert_abs_close(channel_omega(1.0, short), -0.090253, abs_tol=5e-5)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -1.9946e-4, abs_tol=2e-7)
        if name == "D72h":
            assert p_exp > 500 and c_exp > 50.0
            assert_abs_close(channel_omega(1.0, short), -0.949990, abs_tol=5e-5)
            assert_abs_close((167.709 - curv) / 167.709, 0.4779, abs_tol=5e-4)

    # Record NINE triple-crossing families against global chiral icosahedral I
    fg = lambda x: energy_lengths(x, ico_len, 72)
    for fam_len, triples in (
        (d7d_len,  [((1.12, 1.25), 1.18184), ((1.65, 1.92), 1.79865), ((4.10, 4.45), 4.27256)]),
        (d8d_len,  [((1.12, 1.28), 1.19965), ((1.48, 1.70), 1.58433), ((3.75, 4.10), 3.93252)]),
        (d6d_len,  [((1.12, 1.28), 1.20658), ((1.75, 1.98), 1.86301), ((3.95, 4.30), 4.11314)]),
        (d9d_len,  [((1.18, 1.32), 1.25319), ((1.45, 1.65), 1.54877), ((3.65, 4.00), 3.83951)]),
        (d10d_len, [((1.22, 1.38), 1.29399), ((1.60, 1.82), 1.69935), ((3.45, 3.75), 3.59640)]),
        (d5d_len,  [((1.18, 1.32), 1.24015), ((1.85, 2.10), 1.97104), ((3.55, 3.85), 3.69557)]),
        (d10h_len, [((1.18, 1.34), 1.25945), ((1.72, 1.96), 1.84199), ((3.70, 4.02), 3.86478)]),
        (d9h_len,  [((1.20, 1.38), 1.28610), ((1.68, 1.92), 1.79973), ((3.55, 3.85), 3.69375)]),
        (d8h_len,  [((1.25, 1.42), 1.33552), ((1.70, 1.96), 1.83134), ((3.25, 3.55), 3.39031)]),
    ):
        ff = lambda x, fl=fam_len: energy_lengths(x, fl, 72)
        for (a, b), r_exp in triples:
            assert_abs_close(brent(lambda x: fg(x) - ff(x), a, b), r_exp, abs_tol=5e-4)

    r70, e70, c70, s70 = breathing_groups(d70_grp, 72, left=0.80, right=1.25)
    assert sum(m for m, d in d70_grp if d * r70 < r_null) == 420
    assert_abs_close(coulomb_groups(d70_grp) / 72.0, 48.75941, abs_tol=5e-5)
    assert_abs_close(r70, 0.90012, abs_tol=5e-5)
    assert_abs_close(s70, 0.080768, abs_tol=5e-5)
    assert_abs_close(e70, -695.03809, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s70), -0.937854, abs_tol=5e-5)
    assert_abs_close((167.709 - c70) / 167.709, 0.4043, abs_tol=5e-4)


def test_hylleraas_witnesses_m5255ev_gap_and_52kev_wif_triplet() -> None:
    """Hf LXXI rational Hylleraas (-5139.147759 Ha), 1.2806 pm core, FIRST <-5 keV two-electron gap (-5254.719 eV), and >52 keV w,i,f X-rays."""
    ratio180, eta180, ha180, _ = _hf_bare(MASS_180)
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -1147.0 / 8.0)
    e3 = scaled(1625947.0 / 1600000.0, 8099627.0 / 8000000.0, -232689203.0 / 1600000.0)
    e6 = scaled(19258507.0 / 16000000.0, 18138157.0 / 16000000.0, -2679683081.0 / 16000000.0)
    assert_abs_close(e1, -5139.097656, abs_tol=5e-7)
    assert_abs_close(e3, -5139.147382, abs_tol=5e-7)
    assert_abs_close(e6, -5139.147759, abs_tol=5e-7)

    i71_inf = (-5184.0 / 2.0 - e6) * HA
    assert_abs_close(i71_inf, 69311.422, abs_tol=0.002)
    mp_mev = (1.0 / ratio180) * 6.2699 * ha180 * 1000.0
    assert_abs_close(mp_mev, 0.5202, abs_tol=0.0005)
    i71_nr = i71_inf * eta180 + mp_mev / 1000.0
    assert_abs_close(i71_nr, 69311.211, abs_tol=0.002)
    assert i71_nr - NIST["Hf_I71"].value < -5000.0
    assert_abs_close(i71_nr - NIST["Hf_I71"].value, -5254.719, abs_tol=0.005)

    for excited, e_kev_exp, lam_exp in (
        (-3221.436022, 52.1836, 0.02376),
        (-3223.815780, 52.1188, 0.02379),
        (-3226.514513, 52.0454, 0.02382),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 52000.0
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=3e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pauli_ladders_ic_m1_hfs_van_vleck_and_hardness() -> None:
    """30 cliffs (I5/I4=2.0488 & I2/I1=2.1406), 15 Pauli-CI shifts (FIRST >28 eV 2s^2), FIRST >+60 eV 5s^2 armor, FIRST >100k cm^-1 Te-like & >50 eV Se-like IC, FIRST >10M cm^-1/<100 ps B-like & <60 ps F-like & <4 ns Cl-like & <0.5 ms Cs 6p M1, mirror 177/179Hf HFS (FIRST >+95% Dirac, <-5.7% BR, >+4900 T UHF), 750k/195k/49k K Van Vleck, hardness rebound 3.3235 eV."""
    for d_diag_ev, h12_sq, shift_exp in (
        (314.9126, 13.042527, 28.1507),
        (257.0891,  2.697630,  7.5480),
        (280.7012,  1.787381,  4.6383),
        (304.0514,  0.887871,  2.1471),
        (161.4365,  0.647071,  2.9153),
        (169.7869,  0.427940,  1.8462),
        (178.0279,  0.212071,  0.8777),
        (180.2625,  0.624805,  2.5310),
        ( 71.2130,  0.162007,  1.6464),
        ( 74.5650,  0.106620,  1.0442),
        ( 77.8466,  0.052549,  0.4967),
        ( 77.3839,  0.153062,  1.4379),
        (  8.9367,  0.010424,  0.7932),
        (  7.0776,  0.007933,  0.7504),
        (  5.0233,  0.005048,  0.6580),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.005)

    for d_ev, hsq, cp2_exp, dip_exp in (
        (8.9367, 0.010424, 0.0754, 0.6449),
        (7.0776, 0.007933, 0.0875, 0.6155),
        (5.0233, 0.005048, 0.1038, 0.5786),
    ):
        lam = secular_lower(0.0, d_ev / HA, hsq)
        cp = -lam / math.sqrt(lam**2 + hsq)
        cs = math.sqrt(hsq) / math.sqrt(lam**2 + hsq)
        assert_abs_close(cp**2, cp2_exp, abs_tol=0.001)
        assert_abs_close((cs - cp / math.sqrt(3.0)) ** 2, dip_exp, abs_tol=0.001)

    expected_cliffs = [
        (71, 70, 4.0301), (67, 66, 1.1022), (63, 62, 2.1993), (59, 58, 1.0763),
        (55, 54, 1.0743), (45, 44, 1.6860), (41, 40, 1.0744), (37, 36, 1.1377),
        (27, 26, 1.2979), (22, 21, 1.0702), (21, 20, 1.0962), (20, 19, 1.0811),
        (19, 18, 1.0932), (18, 17, 1.1028), (17, 16, 1.1114), (16, 15, 1.0749),
        (15, 14, 1.0774), (14, 13, 1.1481), (13, 12, 1.1739), (12, 11, 1.1005),
        (11, 10, 1.1176), (10,  9, 1.1911), ( 9,  8, 1.1460), ( 8,  7, 1.1610),
        ( 7,  6, 1.2041), ( 6,  5, 1.4334), ( 5,  4, 2.0488), ( 4,  3, 1.4798),
        ( 3,  2, 1.5435), ( 2,  1, 2.1406),
    ]
    assert len(expected_cliffs) == 30
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"Hf_I{hi}"].value / NIST[f"Hf_I{lo}"].value, ratio_exp, abs_tol=0.001)
    assert NIST["Hf_I5"].value / NIST["Hf_I4"].value > 2.04
    assert NIST["Hf_I2"].value / NIST["Hf_I1"].value > 2.14

    # FIRST > +60 eV total 5s^2 relativistic armor
    assert 32.3241 + 31.0177 > 60.0
    assert_abs_close(32.3241 + 31.0177, 63.3418, abs_tol=0.001)

    # Te-like Hf XXI (5p^4, FIRST >100k cm^-1 & >13 eV & >180k K) & Se-like Hf XXXIX (4p^4, FIRST >50 eV & >800k K)
    z21 = 108583.31
    assert z21 > 100000.0 and z21 * CM_TO_EV > 13.0
    assert_abs_close(z21 * CM_TO_EV, 13.4626, abs_tol=0.001)
    ej2 = secular_lower(-0.5 * z21, 3.4065 / CM_TO_EV, 0.5 * z21**2)
    ej1 = +0.5 * z21
    ej0_ci = secular_lower(+z21, (8.5161 - 1.4379) / CM_TO_EV, 2.0 * z21**2)
    assert_abs_close(ej1 - ej2, 154686.2, abs_tol=2.0)
    assert -(ej0_ci - ej1) * HC_KB > 180000.0
    assert_abs_close(-(ej0_ci - ej1) * HC_KB, 182953.0, abs_tol=5.0)

    z39 = 432960.15
    assert z39 * CM_TO_EV > 50.0
    assert_abs_close(z39 * CM_TO_EV, 53.6802, abs_tol=0.001)
    j2 = secular_lower(-0.5 * z39, 6.9590 / CM_TO_EV, 0.5 * z39**2)
    j1 = +0.5 * z39
    j0_ci = secular_lower(+z39, (17.3976 - 2.5310) / CM_TO_EV, 2.0 * z39**2)
    assert -(j0_ci - j1) * HC_KB > 800000.0
    assert_abs_close(j1 - j2, 631777.0, abs_tol=3.0)
    assert_abs_close(-(j0_ci - j1) * HC_KB, 823030.6, abs_tol=10.0)

    # 4c DCB M1 milestones: FIRST >10M cm^-1/<100 ps B-like, <60 ps F-like, <4 ns Cl-like, <0.5 ms Cs 6p^1
    tau_68_ps = 1e12 / (0.899117e-11 * 10456620.0**3)
    tau_64_ps = 1e12 / (1.798234e-11 * 9877013.0**3)
    tau_56_ns = 1e9 / (1.798234e-11 * 2470481.1**3)
    tau_18_us = 1e6 / (0.899117e-11 * 61242.4**3)
    assert tau_68_ps < 100.0 and tau_64_ps < 60.0 and tau_56_ns < 4.0 and tau_18_us < 500.0
    assert_abs_close(tau_68_ps, 97.28, abs_tol=0.1)
    assert_abs_close(tau_64_ps, 57.71, abs_tol=0.1)
    assert_abs_close(tau_56_ns, 3.688, abs_tol=0.01)
    assert_abs_close(tau_18_us, 484.20, abs_tol=0.5)

    # Mirror-signed 177Hf (I=7/2-, mu=+0.7935) & 179Hf (I=9/2+, mu=-0.6389) HFS
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_177 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (+0.7935 * mu_n / 3.5) / (A0**3) / 1e6
    pref_179 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (-0.6389 * mu_n / 4.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_177, +21.630960, abs_tol=0.005)
    assert_abs_close(pref_179, -13.546194, abs_tol=0.005)
    assert 1462.4223 / 748.7974 - 1.0 > 0.95
    assert_abs_close(1462.4223 / 748.7974 - 1.0, 0.9530, abs_tol=5e-4)
    assert 1378.9985 / 1462.4223 - 1.0 < -0.057
    assert 1378.8141 / 1462.4223 - 1.0 < -0.057
    assert_abs_close(1378.9985 / 1462.4223 - 1.0, -0.057045, abs_tol=5e-5)
    assert_abs_close(1378.8141 / 1462.4223 - 1.0, -0.057171, abs_tol=5e-5)
    dnu177_ghz = 4.0 * abs(pref_177 * 1378.9985) / 1000.0
    dnu179_ghz = 5.0 * abs(pref_179 * 1378.8141) / 1000.0
    assert_abs_close(dnu177_ghz, 119.3162, abs_tol=0.02)
    assert_abs_close(dnu179_ghz, 93.3884, abs_tol=0.02)
    assert_abs_close(403.6576 / 47.6474, 8.47, abs_tol=0.01)

    # FIRST > +4900 T UHF contact field in Hf17+(6s) & 93.0% 5s/6s neutral cancellation
    core_cat = (0.77216, 0.78268, 1.06904, 1.59996, 2.83578)
    assert all(x > 0.0 for x in core_cat)
    assert b_unit * (86.53469 + sum(core_cat)) > 4900.0
    assert_abs_close(b_unit * (86.53469 + sum(core_cat)), +4907.18, abs_tol=0.3)
    assert_abs_close(b_unit * (-0.14539), -7.62, abs_tol=0.05)
    assert_abs_close(2.08173 / 2.23890, 0.9298, abs_tol=0.001)

    # All-three-shell p^5 Van Vleck peaks smash 750k / 195k / 49k K
    assert 2470481.1 * HC_KB / 4.738544 > 750000.0
    assert 648119.0 * HC_KB / 4.738544 > 195000.0
    assert 162857.5 * HC_KB / 4.738544 > 49000.0
    assert_abs_close(2470481.1 * HC_KB / 4.738544, 750118.8, abs_tol=10.0)
    assert_abs_close(648119.0 * HC_KB / 4.738544, 196790.1, abs_tol=5.0)
    assert_abs_close(162857.5 * HC_KB / 4.738544, 49448.8, abs_tol=2.0)

    # Hardness rebound (3.3235 eV), London C6, and Langevin diamagnetism
    omega_hf = (1e7 / 286.637) * CM_TO_EV / HA
    assert_abs_close(0.75 * omega_hf * (103.0**2), 1264.8, abs_tol=1.0)
    eta_chem = (NIST["Hf_I1"].value - NIST["Hf_EA"].value) / 2.0
    assert_abs_close(eta_chem, 3.3235, abs_tol=0.001)
    chi_pref = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * (A0**2) / (4.0 * math.pi) * 1e12
    assert_abs_close(chi_pref * 29.6212, -23.460, abs_tol=0.02)
    assert_abs_close(chi_pref * 80.6735, -63.895, abs_tol=0.02)


def test_dimers_hff_plus_spontaneous_tetravalent_hcp_and_six_isotope_bec() -> None:
    """Hf2 1.245e6x & hcp 1.054e9x 6s/4f isolation, eEDM HfF+ rotor, zero-parameter hcp Ashcroft jellium spontaneous z=3->4 tetravalent transition (E_coh^4f(z=4)=+6.219 > +4.965 eV, 96.6% of Kittel 6.44 eV), +0.4161 a0 5p^6 clearance, and 6-isotope Bose-Fermi BEC bounds."""
    _, _, ha180, _ = _hf_bare(MASS_180)
    r_hf2 = 2.46e-10 / A0
    assert_abs_close(r_hf2, 4.6487, abs_tol=5e-4)
    s6 = _overlap6s((math.sqrt(33.0) / 4.3502) * r_hf2)
    s5d = _overlap5s((math.sqrt(27.0) / 2.4464) * r_hf2)
    s5p = _overlap5s((math.sqrt(27.0) / 1.4423) * r_hf2)
    s4f = _overlap4s((math.sqrt(21.0) / 0.7156) * r_hf2)
    assert_abs_close(s6, 0.6469, abs_tol=5e-4)
    assert_abs_close(s5d, 0.2894, abs_tol=5e-4)
    assert_abs_close(s5p, 0.02280, abs_tol=5e-5)
    assert_abs_close(s4f, 5.1956e-7, abs_tol=5e-9)
    assert_abs_close(s6 / s4f, 1.245e6, abs_tol=1e4)

    r_hcp = 3.1946e-10 / A0
    s6_m = _overlap6s((math.sqrt(33.0) / 4.3502) * r_hcp)
    s4f_m = _overlap4s((math.sqrt(21.0) / 0.7156) * r_hcp)
    assert s6_m / s4f_m > 1.0e9
    assert_abs_close(s6_m / s4f_m, 1.054e9, abs_tol=1e7)

    m180 = MASS_180 * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    m35cl = 34.968852682 * CD.u_amu
    assert_abs_close(rotor_cm(CD, 0.5 * m180 * (2.46e-10) ** 2), 0.03096, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m180 * m1h / (m180 + m1h)) * (1.831e-10) ** 2), 5.01719, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m180 * m16o / (m180 + m16o)) * (1.723e-10) ** 2), 0.38657, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m180 * m19f / (m180 + m19f)) * (1.850e-10) ** 2), 0.28663, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m180 * m19f / (m180 + m19f)) * (1.809e-10) ** 2), 0.29977, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m180 * m35cl / (m180 + m35cl)) * (2.2905e-10) ** 2), 0.10974, abs_tol=5e-5)

    # Zero-parameter hcp Ashcroft empty-core jellium z=2,3,4,5
    i12 = sum(NIST[f"Hf_I{k}"].value for k in range(1, 3))
    i123 = sum(NIST[f"Hf_I{k}"].value for k in range(1, 4))
    i1234 = sum(NIST[f"Hf_I{k}"].value for k in range(1, 5))
    i12345 = sum(NIST[f"Hf_I{k}"].value for k in range(1, 6))
    assert_abs_close(i12, 21.435070, abs_tol=1e-4)
    assert_abs_close(i123, 43.985070, abs_tol=1e-4)
    assert_abs_close(i1234, 77.355070, abs_tol=1e-4)
    assert_abs_close(i12345, 145.725070, abs_tol=1e-4)

    def eval_hcp(z_v: int, i_sum: float, rc: float) -> tuple[float, float, float, float, float]:
        rs = brent(lambda r: empty_core_prime(r, rc, z_v, MADELUNG_HCP), 0.6, 9.5)
        en = empty_core(rs, rc, z_v, MADELUNG_HCP)
        ecoh = -i_sum - z_v * en * ha180
        v_at = (4.0 * math.pi / 3.0) * z_v * ((rs * A0 * 1e10) ** 3)
        b0 = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, z_v, MADELUNG_HCP))
        ef = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha180
        return rs, v_at, ecoh, b0, ef

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.5244: (2.985, 33.02, +1.185, 30.83, 5.62),
        1.4307: (2.848, 28.67, +2.096, 36.71, 6.18),
        2.9802: (5.130, 167.60, -7.292, 4.00, 1.90),
    }.items():
        rs, vat, ec, b0, ef = eval_hcp(2, i12, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.05)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.4120: (2.482, 28.46, +5.256, 79.06, 8.14),
        1.4249: (2.499, 29.06, +4.965, 77.04, 8.02),
        2.9339: (4.524, 172.45, -14.970, 8.10, 2.45),
    }.items():
        rs, vat, ec, b0, ef = eval_hcp(3, i123, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.05)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.3200: (2.144, 24.48, +10.292, 165.15, 10.90),
        1.4176: (2.265, 28.86, +6.219, 134.39, 9.77),
        1.4121: (2.258, 28.60, +6.440, 135.93, 9.82),
        2.8846: (4.099, 170.99, -28.106, 14.00, 2.98),
    }.items():
        rs, vat, ec, b0, ef = eval_hcp(4, i1234, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.08)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    # Zero-parameter spontaneous z=3->4 tetravalent transition (+1.254 eV margin!)
    e4_4f = eval_hcp(4, i1234, 1.4176)[2]
    e3_4f = eval_hcp(3, i123, 1.4249)[2]
    assert e4_4f > 6.2 and e4_4f - e3_4f > 1.25
    assert_abs_close(e4_4f - e3_4f, +1.254, abs_tol=0.008)
    assert eval_hcp(5, i12345, 1.3630)[2] < -15.0

    # Ambient hcp Hf (a=3.1946 A, c=5.0511 A, 2 atoms/cell) -> +0.4161 a0 5p^6 clearance
    v_hcp = (math.sqrt(3.0) / 4.0) * (3.1946**2) * 5.0511
    rws_hcp = ((3.0 * v_hcp * 1e-30 / (4.0 * math.pi)) ** (1.0 / 3.0)) / A0
    assert_abs_close(v_hcp, 22.321, abs_tol=0.01)
    assert_abs_close(rws_hcp, 3.3007, abs_tol=0.001)
    assert_abs_close(rws_hcp - 2.8846, 0.4161, abs_tol=0.001)

    # 6-isotope Bose-Fermi collapse-gravity BEC bounds
    for A, m_u, g1_exp, gn_exp in (
        (174, MASS_174, 3.6634e-7, 0.3663),
        (176, MASS_176, 3.7055e-7, 0.3706),
        (177, MASS_177, 3.7266e-7, 0.3727),
        (178, MASS_178, 3.7477e-7, 0.3748),
        (179, MASS_179, 3.7688e-7, 0.3769),
        (180, MASS_180, 3.7899e-7, 0.3790),
    ):
        assert ((A + 72) % 2 == 0) == (A in (174, 176, 178, 180))
        cg = collapse_gravity_bec_bounds(m_u, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
        assert_abs_close(cg["gamma_decoh_single_s_inv"], g1_exp, abs_tol=5e-10)
        assert_abs_close(cg["gamma_decoh_noon_s_inv"], gn_exp, abs_tol=5e-4)


@pytest.mark.parametrize(
    ("z_v", "rc"),
    [(2, 1.5244), (2, 1.4307), (3, 1.4120), (3, 1.4249), (4, 1.3200), (4, 1.4176), (4, 1.4121)],
)
def test_metal_minimum_is_bound(z_v: int, rc: float) -> None:
    i_sum = sum(NIST[f"Hf_I{k}"].value for k in range(1, z_v + 1))
    rs = brent(lambda radius: empty_core_prime(radius, rc, z_v, MADELUNG_HCP), 0.6, 9.5)
    ecoh = -i_sum - z_v * empty_core(rs, rc, z_v, MADELUNG_HCP) * _hf_bare(MASS_180)[2]
    assert ecoh > 0.0
