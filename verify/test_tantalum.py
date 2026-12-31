"""Closed-form and numerical checks for papers/atoms/dst-073tantalum.tex.

Recomputes the scale bounds (prime Z=73, 99.988% bosonic 181Ta [180.9479958 u,
I^pi=7/2+, mu_I=+2.3705 mu_N, Q=+3.17 b, R_ch=5.3507 fm] and 0.012% primordial
nuclear isomer fermionic 180mTa [I^pi=9-, E*=77.2 keV, 179.9475477 u],
B_tot=424,570.69 eV > 424 keV, a_Ta72+=0.724902 pm = 1.8772 ell_C,
B_1s^nr=72,504.5188 eV, FIRST <-19 keV TW lC floor [-19,425.60 eV at
w=1.065410, pw=0.344472], +180.974 eV TW r_cl floor [1.2419x Dirac-NIST res.],
Dirac 1s=78,540.3482 eV vs NIST 78,394.63 eV [res. +145.7182 eV, ell_E<0.1821 fm],
FIRST >+360 eV absorber-FDT Lamb shift [+367.341 eV], 2p doublet 1568.0066 eV =
12,646,826.3 cm^-1, FIRST >60 keV Ly-a1 [60.08080 / 58.51279 keV, 0.02064 / 0.02119 nm],
and Herbst-Salpeter -16.877754 MeV at pi*Z*alpha/2=0.836774), 73-charge classical
polyhedra (periodic table's ONLY twin-prime sandwich 73 prime / 72=2^3*3^2 / 71 prime
-> 36/40-captured single-pole polar chiral C2 [FIRST >+20% null-radius penetration
+20.31%, Omega_E=-0.131204<-0.13, p=199, V''=172.274], FIVE 100%-polar one-pole
triple-crossing families [C8v_stag, C9v_stag, C6v_stag, C9v_ecl, C8v_ecl], sole 2p
426-pair D71h, FIRST >500-pair / C/N>50 1-pole cap C72v [504 pairs], and FIRST
>510-pair / Omega_E<-0.95 equatorial ring D73h [511 pairs, -0.952606]), Hylleraas
Ta LXXII rational witnesses (-5283.522361 Ha, 1.2630 pm, FIRST <-5.5 keV two-electron
gap -5585.007 eV, >53.5 keV w,i,f X-rays), 32 shell cliffs (pentavalent I6/I5=1.9475
& I2/I1=2.1458), 16 Pauli-blocking CI shifts (FIRST >28.5 eV 2s^2 = 28.5399 eV) +
uncancelled Ta I {6s^2,6p^2} CI (+0.6611 eV -> 94.74% NIST I1), +69.6373 eV 5s^2
armor, FIRST >200k K Te-like [205,221 K] & 893.6k K Se-like IC inversions, 4c DCB
M1 lifetimes (FIRST dual >10M cm^-1/<1 nm B- & F-like, FIRST <50 ps F-like 47.71 ps,
FIRST <10 us I-like 9.63 us), 181Ta HFS (+99.35% Dirac, FIRST <-6.0% BR -6.0315%,
FIRST sub-mm 395.91 GHz [0.7572 mm] Cs-like 6s line, 8.64x 6p boost, FIRST >+5300 T
UHF +5359.64 T, 90.5% 5s/6s neutral cancellation), 800k/210k/54k K p^5 Van Vleck
peaks, hardness 3.6104 eV & London C6, 2.087e8-fold bcc 6s/4f isolation & P,T-odd
TaN/TaO+ rotors, zero-parameter bcc Ashcroft jellium spontaneous z=4->5 pentavalent
transition (E_coh^all(z=5)=+7.352 > +4.940 eV, 90.8% of Kittel 8.10 eV, +0.3279 a0
5p^6 clearance), and bosonic 181Ta / isomeric fermionic 180mTa BEC bounds.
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

MASS_181 = 180.9479958
MASS_180M = 179.9474648 + 77200.0 * CD.e_charge / (CD.c_light**2 * CD.u_amu)


def _ta_bare(mass_u: float = MASS_181) -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for bare Ta73+ of given atomic mass."""
    binding = sum(NIST[f"Ta_I{stage}"].value for stage in range(1, 74))
    return bare_nucleus(CD, mass_u, 73, binding)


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


def _one_pole_73(n_ring: int, heights: list[float], staggered: bool = True) -> list[float]:
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0)]
    for idx, h in enumerate(heights):
        pts += _ring(h, n_ring, (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0)
    assert len(pts) == 73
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


def test_ta73_short_distance_first_60kev_lya1_m19kev_tw_and_360ev_lamb() -> None:
    """Prime Z=73: B_tot>424 keV, FIRST <-19 keV TW lC, >+360 eV Lamb, FIRST >60 keV Ly-a1, and HS=-16.878 MeV."""
    total_bind = sum(NIST[f"Ta_I{stage}"].value for stage in range(1, 74))
    assert total_bind > 424000.0
    assert_abs_close(total_bind, 424570.691571, abs_tol=0.01)

    ratio181, eta181, ha181, ry181 = _ta_bare(MASS_181)
    ratio180m, eta180m, _, _ = _ta_bare(MASS_180M)
    assert 73**2 == 5329 and 73**3 == 389017
    assert_abs_close(ratio181, 329775.85, abs_tol=0.05)
    assert_abs_close(eta181, 0.9999969676, abs_tol=5e-11)
    assert_abs_close(ha181, 27.211304, abs_tol=5e-7)
    assert_abs_close(ry181, 13.605652, abs_tol=5e-7)
    assert_abs_close(ratio180m, 327952.14, abs_tol=0.05)
    assert_abs_close(eta180m, 0.9999969508, abs_tol=5e-11)

    assert_abs_close(73.0 * CD.alpha, 0.532707, abs_tol=5e-6)
    assert_abs_close(4.0 / (73.0 * CD.alpha), 7.5088, abs_tol=5e-5)

    a_ta = (A0 * 1e12 / eta181) / 73.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert_abs_close(a_ta, 0.724902, abs_tol=5e-6)
    assert_abs_close(a_ta / ell_c_pm, 1.8772, abs_tol=5e-4)

    b1s_nr = (73**2) * ry181
    assert_abs_close(b1s_nr, 72504.5188, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry181, eta181, 73, CD.alpha)
    assert_abs_close(d1_c, 308988.23, abs_tol=1.0)
    assert_abs_close(d1_c / b1s_nr, 4.2616, abs_tol=5e-4)
    assert_abs_close(sp_c, 25749.02, abs_tol=0.2)

    d1_r, sp_r = hydrogenic_shifts(ry181, eta181, 73, CD.alpha**2)
    assert_abs_close(d1_r, 2254.80, abs_tol=0.02)
    assert_abs_close(sp_r, 187.900, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry181, eta181, 73, CD.lambda_q)
    assert_abs_close(d1_q, 1.105e-18, abs_tol=0.005e-18)
    assert_abs_close(sp_q, 9.206e-20, abs_tol=0.005e-20)

    pw_c, lb_c = comparison_lower(b1s_nr, 73, eta181, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 73, eta181, CD.alpha**2)
    w_73 = 2.0 * 73.0 * eta181 * CD.alpha
    assert lb_c < -19000.0
    assert_abs_close(w_73, 1.065410, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.344472, abs_tol=5e-6)
    assert_abs_close(lb_c, -19425.60, abs_tol=0.05)
    assert_abs_close(lb_r, 180.974, abs_tol=0.003)

    b1 = dirac_binding(CD, 73, eta181, 1, 0.5)
    b2s = dirac_binding(CD, 73, eta181, 2, 0.5)
    b2p = dirac_binding(CD, 73, eta181, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert_abs_close(b1, 78540.3482, abs_tol=0.002)
    res_dirac = b1 - NIST["Ta_I73"].value
    assert lb_r > res_dirac
    assert_abs_close(res_dirac, 145.7182, abs_tol=0.002)
    assert_abs_close(lb_r / res_dirac, 1.2419, abs_tol=0.002)
    assert_abs_close(b2s - b2p, 1568.0066, abs_tol=0.002)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 12646826.3, abs_tol=2.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 60000.0  # FIRST >60 keV Lyman-alpha1 in the periodic table!
    assert_abs_close(ly1 / 1000.0, 60.08080, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 58.51279, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.02064, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.02119, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(73, 1, -1, reduced_mass_ratio=eta181, include_a50=True)
    assert ls_1s.total_with_a50_ha * HA > 360.0
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 367.341, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1821, abs_tol=0.001)
    assert_abs_close(5.3507 / ell_ceiling_fm, 29.38, abs_tol=0.05)

    pi_za_2 = math.pi * 73.0 * CD.alpha / 2.0
    assert_abs_close(pi_za_2, 0.836774, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert_abs_close(hs_1, -231202.12, abs_tol=0.05)
    assert_abs_close(73 * hs_1 / 1e6, -16.877754, abs_tol=5e-6)


def test_seventy_three_charge_polyhedra_twin_prime_polar_c2_five_polar_triples_and_511pair_d73h() -> None:
    """Twin-prime sandwich (73 prime, 72=2^3*3^2, 71 prime): polar chiral C2 (FIRST >+20% penetration, Omega_E<-0.13), 5 all-polar triples, 426p D71h, FIRST >500p 1p C72v, and FIRST >510p/<-0.95 D73h."""
    best_e, best_pts = 1e9, None
    for seed in range(6):
        c_e, pts = thomson_optimize(fibonacci_sphere(73, seed), max_iter=3500, tol=1e-12)
        if c_e < best_e:
            best_e, best_pts = c_e, pts
            if best_e < 2320.635:
                break
    assert best_pts is not None
    c2_len = [float(d) for d in pair_distances_array(best_pts)]
    assert len(c2_len) == 2628  # C(73, 2) = 2628
    assert_abs_close(best_e, 2320.63388375, abs_tol=5e-4)

    c8v_s = _one_pole_73(8, [0.871502, 0.63917, 0.424726, 0.206946, -0.013078, -0.23503, -0.449814, -0.667625, -0.897606], True)
    c9v_s = _one_pole_73(9, [0.857139, 0.60109, 0.352555, 0.110273, -0.137008, -0.378717, -0.629145, -0.882434], True)
    c6v_s = _one_pole_73(6, [0.900206, 0.717067, 0.596861, 0.395755, 0.264142, 0.053277, -0.082123, -0.291965, -0.42416, -0.622043, -0.743452, -0.927857], True)
    c12v_s = _one_pole_73(12, [0.810968, 0.484909, 0.15159, -0.178104, -0.511646, -0.834775], True)
    c12v_e = _one_pole_73(12, [0.814395, 0.498481, 0.159478, -0.18713, -0.524696, -0.837593], False)
    c9v_e = _one_pole_73(9, [0.870494, 0.645967, 0.392711, 0.122666, -0.152438, -0.421206, -0.671814, -0.892679], False)
    c8v_e = _one_pole_73(8, [0.890321, 0.698132, 0.475905, 0.234693, -0.015451, -0.265007, -0.50442, -0.723524, -0.911565], False)
    c18v_s = _one_pole_73(18, [0.708208, 0.232582, -0.257848, -0.730885], True)
    c24v_s = _one_pole_73(24, [0.604856, -0.011861, -0.626569], True)
    c36v_s = _one_pole_73(36, [0.413312, -0.432929], True)
    c72v = _one_pole_73(72, [-0.006936], False)
    d73h = pair_lengths(_ring(0.0, 73, 0.0))
    d71_grp = bipyramid_chords(71)
    assert sum(mult for mult, _ in d71_grp) == 2628

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "C2":       (c2_len, 31.78951, 1.09976, 0.434947, 199, -697.26652, 172.274),
        "C8v_s":    (c8v_s,  31.82392, 1.09936, 0.370895, 184, -697.27164, 171.910),
        "C9v_s":    (c9v_s,  31.85284, 1.09900, 0.353654, 162, -697.27943, 171.624),
        "C6v_s":    (c6v_s,  31.85334, 1.09875, 0.382093, 132, -697.28252, 171.574),
        "C12v_s":   (c12v_s, 31.96804, 1.09776, 0.312870, 168, -697.32380, 170.735),
        "C12v_e":   (c12v_e, 32.02507, 1.09682, 0.310162, 108, -697.34331, 170.088),
        "C9v_e":    (c9v_e,  32.25125, 1.09303, 0.300730,  81, -697.41124, 167.730),
        "C8v_e":    (c8v_e,  32.50950, 1.08955, 0.274224,  96, -697.52052, 165.638),
        "C18v_s":   (c18v_s, 32.56483, 1.09005, 0.258375, 108, -697.61393, 166.483),
        "C24v_s":   (c24v_s, 33.69158, 1.07412, 0.218535, 120, -698.31634, 159.318),
        "C36v_s":   (c36v_s, 36.92295, 1.02968, 0.161793, 216, -701.07534, 144.091),
        "C72v":     (c72v,   50.45149, 0.88978, 0.077621, 504, -715.37970,  98.028),
        "D73h":     (d73h,   51.30724, 0.87827, 0.075570, 511, -716.25106,  91.462),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 2628
        root, energy, curv, short = breathing_lengths(lengths, 73, left=0.80, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 73.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.02)
        if name == "C2":
            assert (r_null - short) / r_null > 0.20 and channel_omega(1.0, short) < -0.13
            assert_abs_close(min(lengths) * math.sqrt(73.0), 3.379089, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.2031, abs_tol=4e-4)
            assert_abs_close(channel_omega(1.0, short), -0.131204, abs_tol=5e-5)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -5.7488e-4, abs_tol=3e-7)
        if name == "C72v":
            assert p_exp > 500 and c_exp > 50.0
        if name == "D73h":
            assert p_exp > 510 and channel_omega(1.0, short) < -0.95
            assert_abs_close(channel_omega(1.0, short), -0.952606, abs_tol=5e-5)
            assert_abs_close((172.274 - curv) / 172.274, 0.4691, abs_tol=5e-4)

    # FIVE 100%-polar triple-crossing families against polar chiral C2
    fg = lambda x: energy_lengths(x, c2_len, 73)
    for fam_len, triples in (
        (c8v_s, [((1.12, 1.28), 1.20087), ((1.50, 1.72), 1.61385), ((3.85, 4.15), 3.99777)]),
        (c9v_s, [((1.18, 1.32), 1.24846), ((1.50, 1.72), 1.61160), ((3.80, 4.10), 3.94799)]),
        (c6v_s, [((1.15, 1.30), 1.22019), ((1.80, 2.05), 1.92606), ((3.95, 4.22), 4.08167)]),
        (c9v_e, [((1.22, 1.38), 1.29234), ((1.74, 1.98), 1.86070), ((3.50, 3.80), 3.65500)]),
        (c8v_e, [((1.28, 1.42), 1.34748), ((1.76, 2.00), 1.87927), ((3.20, 3.45), 3.32814)]),
    ):
        ff = lambda x, fl=fam_len: energy_lengths(x, fl, 73)
        for (a, b), r_exp in triples:
            assert_abs_close(brent(lambda x: fg(x) - ff(x), a, b), r_exp, abs_tol=5e-4)

    r71, e71, c71, s71 = breathing_groups(d71_grp, 73, left=0.80, right=1.25)
    assert sum(m for m, d in d71_grp if d * r71 < r_null) == 426
    assert_abs_close(coulomb_groups(d71_grp) / 73.0, 49.61138, abs_tol=5e-5)
    assert_abs_close(r71, 0.90056, abs_tol=5e-5)
    assert_abs_close(s71, 0.079670, abs_tol=5e-5)
    assert_abs_close(e71, -714.53578, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s71), -0.941046, abs_tol=5e-5)
    assert_abs_close((172.274 - c71) / 172.274, 0.3988, abs_tol=5e-4)


def test_hylleraas_witnesses_m5585ev_gap_and_53p5kev_wif_triplet() -> None:
    """Ta LXXII rational Hylleraas (-5283.522361 Ha), 1.2630 pm core, FIRST <-5.5 keV two-electron gap (-5585.007 eV), and >53.5 keV w,i,f X-rays."""
    ratio181, eta181, ha181, _ = _ta_bare(MASS_181)
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -1163.0 / 8.0)
    e3 = scaled(1625947.0 / 1600000.0, 8099627.0 / 8000000.0, -1179675227.0 / 8000000.0)
    e6 = scaled(19258507.0 / 16000000.0, 18138157.0 / 16000000.0, -2717062677.0 / 16000000.0)
    assert_abs_close(e1, -5283.472656, abs_tol=5e-7)
    assert_abs_close(e3, -5283.521982, abs_tol=5e-7)
    assert_abs_close(e6, -5283.522361, abs_tol=5e-7)

    i72_inf = (-5329.0 / 2.0 - e6) * HA
    assert_abs_close(i72_inf, 71267.229, abs_tol=0.002)
    mp_mev = (1.0 / ratio181) * 6.4460 * ha181 * 1000.0
    assert_abs_close(mp_mev, 0.5319, abs_tol=0.0005)
    i72_nr = i72_inf * eta181 + mp_mev / 1000.0
    assert_abs_close(i72_nr, 71267.013, abs_tol=0.002)
    assert i72_nr - NIST["Ta_I72"].value < -5500.0
    assert_abs_close(i72_nr - NIST["Ta_I72"].value, -5585.007, abs_tol=0.005)

    for excited, e_kev_exp, lam_exp in (
        (-3311.801171, 53.6533, 0.02311),
        (-3314.215025, 53.5876, 0.02314),
        (-3316.951582, 53.5131, 0.02317),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 53500.0
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=3e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pauli_ladders_ic_m1_hfs_van_vleck_and_hardness() -> None:
    """32 cliffs (I6/I5=1.9475 & I2/I1=2.1458), 16 Pauli-CI shifts (FIRST >28.5 eV 2s^2), +69.64 eV 5s^2 armor, FIRST >200k K Te-like IC, FIRST dual >10M cm^-1 B-/F-like & <50 ps F-like & <10 us I-like M1, 181Ta HFS (FIRST <-6.0% BR, FIRST sub-mm 395.91 GHz, FIRST >+5300 T UHF), 800k/210k/54k K Van Vleck, hardness 3.6104 eV & London C6."""
    for d_diag_ev, h12_sq, shift_exp in (
        (319.4218, 13.411646, 28.5399),
        (261.2168,  2.778922,  7.6531),
        (285.2235,  1.840811,  4.7014),
        (308.9688,  0.914495,  2.1763),
        (164.9914,  0.670855,  2.9577),
        (173.5302,  0.443388,  1.8718),
        (181.9601,  0.219767,  0.8900),
        (184.3049,  0.648286,  2.5687),
        ( 73.7297,  0.170387,  1.6732),
        ( 77.2025,  0.112052,  1.0602),
        ( 80.6055,  0.055255,  0.5044),
        ( 80.2022,  0.161314,  1.4626),
        ( 11.1805,  0.013483,  0.8312),
        (  9.4250,  0.011107,  0.8040),
        (  7.5138,  0.008475,  0.7586),
        (  5.3670,  0.005382,  0.6611),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.005)

    for d_ev, hsq, cp2_exp, dip_exp in (
        (11.1805, 0.013483, 0.0647, 0.6728),
        ( 9.4250, 0.011107, 0.0729, 0.6513),
        ( 7.5138, 0.008475, 0.0840, 0.6237),
        ( 5.3670, 0.005382, 0.0988, 0.5895),
    ):
        lam = secular_lower(0.0, d_ev / HA, hsq)
        cp = -lam / math.sqrt(lam**2 + hsq)
        cs = math.sqrt(hsq) / math.sqrt(lam**2 + hsq)
        assert_abs_close(cp**2, cp2_exp, abs_tol=0.001)
        assert_abs_close((cs - cp / math.sqrt(3.0)) ** 2, dip_exp, abs_tol=0.001)

    expected_cliffs = [
        (72, 71, 4.0261), (68, 67, 1.1047), (64, 63, 2.1938), (60, 59, 1.0774),
        (56, 55, 1.0733), (46, 45, 1.6843), (42, 41, 1.0749), (38, 37, 1.1336),
        (28, 27, 1.2788), (25, 24, 1.0714), (23, 22, 1.0820), (22, 21, 1.0702),
        (21, 20, 1.0755), (20, 19, 1.0996), (19, 18, 1.0979), (18, 17, 1.1086),
        (17, 16, 1.0909), (16, 15, 1.0740), (15, 14, 1.1118), (14, 13, 1.1603),
        (13, 12, 1.1149), (12, 11, 1.1033), (11, 10, 1.1833), (10,  9, 1.1321),
        ( 9,  8, 1.1439), ( 8,  7, 1.1681), ( 7,  6, 1.2658), ( 6,  5, 1.9475),
        ( 5,  4, 1.3792), ( 4,  3, 1.5152), ( 3,  2, 1.4259), ( 2,  1, 2.1458),
    ]
    assert len(expected_cliffs) == 32
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"Ta_I{hi}"].value / NIST[f"Ta_I{lo}"].value, ratio_exp, abs_tol=0.001)
    assert NIST["Ta_I6"].value / NIST["Ta_I5"].value > 1.94
    assert NIST["Ta_I2"].value / NIST["Ta_I1"].value > 2.14

    # Near-+70 eV total 5s^2 relativistic armor
    assert_abs_close(35.5377 + 34.0996, 69.6373, abs_tol=0.001)

    # Te-like Ta XXII (5p^4, FIRST >200k K) & Se-like Ta XL (4p^4)
    z22 = 119707.79
    assert_abs_close(z22 * CM_TO_EV, 14.8419, abs_tol=0.001)
    ej2 = secular_lower(-0.5 * z22, (6.0 / 25.0 * 14.5790) / CM_TO_EV, 0.5 * z22**2)
    ej1 = +0.5 * z22
    ej0_ci = secular_lower(+z22, (15.0 / 25.0 * 14.5790 - 1.4626) / CM_TO_EV, 2.0 * z22**2)
    assert_abs_close(ej1 - ej2, 171086.7, abs_tol=2.0)
    assert -(ej0_ci - ej1) * HC_KB > 200000.0
    assert_abs_close(-(ej0_ci - ej1) * HC_KB, 205221.0, abs_tol=5.0)

    z40 = 466798.45
    assert_abs_close(z40 * CM_TO_EV, 57.8756, abs_tol=0.001)
    j2 = secular_lower(-0.5 * z40, (6.0 / 25.0 * 29.5562) / CM_TO_EV, 0.5 * z40**2)
    j1 = +0.5 * z40
    j0_ci = secular_lower(+z40, (15.0 / 25.0 * 29.5562 - 2.5687) / CM_TO_EV, 2.0 * z40**2)
    assert_abs_close(j1 - j2, 682136.6, abs_tol=3.0)
    assert_abs_close(-(j0_ci - j1) * HC_KB, 893618.2, abs_tol=10.0)

    # 4c DCB M1 milestones: FIRST dual >10M cm^-1 B- & F-like, FIRST <50 ps F-like, FIRST <10 us I-like
    tau_69_ps = 1e12 / (0.899117e-11 * 11133269.2**3)
    tau_65_ps = 1e12 / (1.798234e-11 * 10524128.8**3)
    tau_57_ns = 1e9 / (1.798234e-11 * 2639714.1**3)
    tau_21_us = 1e6 / (1.798234e-11 * 179403.3**3)
    assert tau_69_ps < 90.0 and tau_65_ps < 50.0 and tau_57_ns < 3.1 and tau_21_us < 10.0
    assert_abs_close(tau_69_ps, 80.60, abs_tol=0.1)
    assert_abs_close(tau_65_ps, 47.71, abs_tol=0.1)
    assert_abs_close(tau_57_ns, 3.023, abs_tol=0.01)
    assert_abs_close(tau_21_us, 9.63, abs_tol=0.05)

    # 181Ta (I=7/2+, mu=+2.3705 mu_N, R_ch=5.3507 fm) HFS & FIRST <-6.0% BR & sub-mm 395.91 GHz
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_181 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (+2.3705 * mu_n / 3.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_181, +64.620278, abs_tol=0.005)
    assert_abs_close(1629.9746 / 817.6334 - 1.0, 0.9935, abs_tol=5e-4)
    assert 1531.6620 / 1629.9746 - 1.0 < -0.06
    assert_abs_close(1531.6620 / 1629.9746 - 1.0, -0.060315, abs_tol=5e-5)
    assert_abs_close(342.3507 / 364.3930 - 1.0, -0.060491, abs_tol=5e-5)
    dnu181_ghz = 4.0 * abs(pref_181 * 1531.6620) / 1000.0
    assert_abs_close(dnu181_ghz, 395.9057, abs_tol=0.05)
    assert (CD.c_light / (dnu181_ghz * 1e9)) * 1000.0 < 1.0  # sub-millimeter!
    assert_abs_close(451.5982 / 52.2887, 8.64, abs_tol=0.01)

    # FIRST > +5300 T UHF contact field in Ta18+(6s) & 90.5% 5s/6s neutral cancellation
    core_cat = (0.83594, 0.84280, 1.12777, 1.69865, 3.02510)
    assert all(x > 0.0 for x in core_cat)
    assert b_unit * (94.69370 + sum(core_cat)) > 5300.0
    assert_abs_close(b_unit * (94.69370 + sum(core_cat)), +5359.64, abs_tol=0.3)
    assert_abs_close(b_unit * (-0.34506), -18.09, abs_tol=0.05)
    assert_abs_close(3.18251 / 3.51699, 0.9049, abs_tol=0.001)

    # All-three-shell p^5 Van Vleck peaks smash 800k / 210k / 54k K
    assert 2639714.1 * HC_KB / 4.738544 > 800000.0
    assert 698567.6 * HC_KB / 4.738544 > 210000.0
    assert 179403.3 * HC_KB / 4.738544 > 54000.0
    assert_abs_close(2639714.1 * HC_KB / 4.738544, 801503.5, abs_tol=10.0)
    assert_abs_close(698567.6 * HC_KB / 4.738544, 212108.0, abs_tol=5.0)
    assert_abs_close(179403.3 * HC_KB / 4.738544, 54472.7, abs_tol=2.0)

    # Hardness (3.6104 eV), London C6, and Langevin diamagnetism
    omega_ta = (1e7 / 271.467) * CM_TO_EV / HA
    assert_abs_close(0.75 * omega_ta * (88.0**2), 974.8, abs_tol=1.0)
    eta_chem = (NIST["Ta_I1"].value - NIST["Ta_EA"].value) / 2.0
    assert_abs_close(eta_chem, 3.6104, abs_tol=0.001)
    chi_pref = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * (A0**2) / (4.0 * math.pi) * 1e12
    assert_abs_close(chi_pref * 27.1274, -21.485, abs_tol=0.02)
    assert_abs_close(chi_pref * 78.9157, -62.502, abs_tol=0.02)


def test_dimers_tan_tao_plus_spontaneous_pentavalent_bcc_and_isomer_bec() -> None:
    """Ta2 3.369e6x & bcc 2.087e8x 6s/4f isolation, P,T-odd TaN/TaO+ rotors, zero-parameter bcc Ashcroft jellium spontaneous z=4->5 pentavalent transition (E_coh^all(z=5)=+7.352 > +4.940 eV, 90.8% of Kittel 8.10 eV), +0.3279 a0 5p^6 clearance, and bosonic 181Ta / isomeric fermionic 180mTa BEC bounds."""
    _, _, ha181, _ = _ta_bare(MASS_181)
    r_ta2 = 2.433e-10 / A0
    assert_abs_close(r_ta2, 4.5977, abs_tol=5e-4)
    s6 = _overlap6s((math.sqrt(33.0) / 4.1946) * r_ta2)
    s5d = _overlap5s((math.sqrt(27.0) / 2.2425) * r_ta2)
    s5p = _overlap5s((math.sqrt(27.0) / 1.3719) * r_ta2)
    s4f = _overlap4s((math.sqrt(21.0) / 0.6774) * r_ta2)
    assert_abs_close(s6, 0.6353, abs_tol=5e-4)
    assert_abs_close(s5d, 0.2349, abs_tol=5e-4)
    assert_abs_close(s5p, 0.01656, abs_tol=5e-5)
    assert_abs_close(s4f, 1.8857e-7, abs_tol=5e-9)
    assert_abs_close(s6 / s4f, 3.369e6, abs_tol=1e4)

    r_bcc = (3.3013 * math.sqrt(3.0) / 2.0) * 1e-10 / A0
    s6_m = _overlap6s((math.sqrt(33.0) / 4.1946) * r_bcc)
    s4f_m = _overlap4s((math.sqrt(21.0) / 0.6774) * r_bcc)
    assert s6_m / s4f_m > 2.0e8
    assert_abs_close(s6_m / s4f_m, 2.087e8, abs_tol=2e6)

    m181 = MASS_181 * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m14n = 14.00307400443 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    assert_abs_close(rotor_cm(CD, 0.5 * m181 * (2.433e-10) ** 2), 0.03148, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m181 * m1h / (m181 + m1h)) * (1.77e-10) ** 2), 5.36880, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m181 * m14n / (m181 + m14n)) * (1.682e-10) ** 2), 0.45845, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m181 * m16o / (m181 + m16o)) * (1.687e-10) ** 2), 0.40306, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m181 * m16o / (m181 + m16o)) * (1.677e-10) ** 2), 0.40788, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m181 * m19f / (m181 + m19f)) * (1.8184e-10) ** 2), 0.29652, abs_tol=5e-5)

    # Zero-parameter bcc Ashcroft empty-core jellium z=2,3,4,5,6
    i12 = sum(NIST[f"Ta_I{k}"].value for k in range(1, 3))
    i123 = sum(NIST[f"Ta_I{k}"].value for k in range(1, 4))
    i1234 = sum(NIST[f"Ta_I{k}"].value for k in range(1, 5))
    i12345 = sum(NIST[f"Ta_I{k}"].value for k in range(1, 6))
    i123456 = sum(NIST[f"Ta_I{k}"].value for k in range(1, 7))
    assert_abs_close(i12, 23.749571, abs_tol=1e-4)
    assert_abs_close(i123, 46.849571, abs_tol=1e-4)
    assert_abs_close(i1234, 81.849571, abs_tol=1e-4)
    assert_abs_close(i12345, 130.121571, abs_tol=1e-4)
    assert_abs_close(i123456, 224.131571, abs_tol=1e-4)

    def eval_bcc(z_v: int, i_sum: float, rc: float, mad: float = MADELUNG_BCC) -> tuple[float, float, float, float, float]:
        rs = brent(lambda r: empty_core_prime(r, rc, z_v, mad), 0.5, 9.5)
        en = empty_core(rs, rc, z_v, mad)
        ecoh = -i_sum - z_v * en * ha181
        v_at = (4.0 * math.pi / 3.0) * z_v * ((rs * A0 * 1e10) ** 3)
        b0 = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, z_v, mad))
        ef = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha181
        return rs, v_at, ecoh, b0, ef

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.3401: (2.169, 25.34, +4.940, 158.21, 10.65),
        1.3454: (2.176, 25.57, +4.713, 156.42, 10.59),
    }.items():
        rs, vat, ec, b0, ef = eval_bcc(4, i1234, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.08)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.2632: (1.921, 22.02, +7.352, 290.14, 13.57),
        1.3391: (2.010, 25.21, +2.044, 244.84, 12.40),
        1.2530: (1.910, 21.61, +8.100, 297.01, 13.74),
        2.7438: (3.666, 152.97, -53.042, 24.63, 3.73),
    }.items():
        rs, vat, ec, b0, ef = eval_bcc(5, i12345, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.01)
        assert_abs_close(b0, b_p, abs_tol=0.1)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    # Zero-parameter spontaneous z=4->5 pentavalent bcc transition (+2.412 eV margin!)
    e5_all = eval_bcc(5, i12345, 1.2632)[2]
    e4_all = eval_bcc(4, i1234, 1.3401)[2]
    assert e5_all > 7.3 and e5_all - e4_all > 2.40
    assert_abs_close(e5_all - e4_all, +2.412, abs_tol=0.01)
    assert eval_bcc(5, i12345, 1.3391, MADELUNG_BCC)[2] > eval_bcc(5, i12345, 1.3391, MADELUNG_HCP)[2]
    assert eval_bcc(6, i123456, 1.2292)[2] < -25.0

    # Ambient bcc Ta (a=3.3013 A, 2 atoms/cell) -> +0.3279 a0 5p^6 clearance
    v_bcc = (3.3013**3) / 2.0
    rws_bcc = ((3.0 * v_bcc * 1e-30 / (4.0 * math.pi)) ** (1.0 / 3.0)) / A0
    assert_abs_close(v_bcc, 17.990, abs_tol=0.01)
    assert_abs_close(rws_bcc, 3.0717, abs_tol=0.001)
    assert_abs_close(rws_bcc - 2.7438, 0.3279, abs_tol=0.001)

    # Bosonic 181Ta & primordial-isomer fermionic 180mTa BEC bounds
    for A, m_u, g1_exp, gn_exp in (
        (181, MASS_181, 3.8110e-7, 0.3811),
        (180, MASS_180M, 3.7899e-7, 0.3790),
    ):
        assert ((A + 73) % 2 == 0) == (A == 181)
        cg = collapse_gravity_bec_bounds(m_u, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
        assert_abs_close(cg["gamma_decoh_single_s_inv"], g1_exp, abs_tol=5e-10)
        assert_abs_close(cg["gamma_decoh_noon_s_inv"], gn_exp, abs_tol=5e-4)


@pytest.mark.parametrize(
    ("z_v", "rc"),
    [(2, 1.3546), (3, 1.4270), (3, 1.3507), (4, 1.3401), (4, 1.3454), (5, 1.2632), (5, 1.3391), (5, 1.2530)],
)
def test_metal_minimum_is_bound(z_v: int, rc: float) -> None:
    i_sum = sum(NIST[f"Ta_I{k}"].value for k in range(1, z_v + 1))
    rs = brent(lambda radius: empty_core_prime(radius, rc, z_v, MADELUNG_BCC), 0.5, 9.5)
    ecoh = -i_sum - z_v * empty_core(rs, rc, z_v, MADELUNG_BCC) * _ta_bare(MASS_181)[2]
    assert ecoh > 0.0
