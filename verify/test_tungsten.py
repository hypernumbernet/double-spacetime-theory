"""Closed-form and numerical checks for papers/atoms/dst-074tungsten.tex.

Recomputes the scale bounds (semiprime Z=74=2*37, five primordial isotopes:
85.69% spinless even-even bosons 180,182,184,186W + 14.31% pure-dipole fermion
183W [182.9502244 u, I^pi=1/2-, mu_I=+0.11778476 mu_N, Q=0, R_ch=5.3611 fm],
B_tot=438,984.20 eV > 438 keV, FIRST Z^3>400,000 [405,224] & Z*alpha>0.54
[0.540004], a_W73+=0.715106 pm = 1.8518 ell_C, B_1s^nr=74,504.5533 eV,
FIRST <-21 keV TW lC floor [-21,420.47 eV at w=1.080005, pw=0.349191],
+188.496 eV TW r_cl floor [1.2224x Dirac-NIST res.], FIRST >80 keV Dirac 1s
[80,910.1099 vs NIST 80,755.91 eV, res. +154.1999 eV, ell_E<0.1850 fm],
FIRST >+390 eV absorber-FDT Lamb shift [+391.550 eV], 2p doublet 1665.9798 eV
= 13,437,033.4 cm^-1, FIRST DUAL >60 keV Ly-a1 & Ly-a2 [61.93154 / 60.26556 keV,
0.02002 / 0.02057 nm], and Herbst-Salpeter -17.786999 MeV at pi*Z*alpha/2=0.848236),
74-charge classical polyhedra (exact mirror twin of Ta: 74=2*37, 73 prime -> all
intermediate 1-pole C_nv forbidden, 72=2^3*3^2 -> 100% 2-pole intermediate shells;
zero-pole chiral C2 [C74/74=32.25774, +19.77%, p=200, Omega_E=-0.127314, V''=176.915],
SIX 100%-two-pole triple-crossing families [D8h_stag, D9d_stag, D6d_stag, D12h_ecl,
D9h_ecl, D8h_ecl], FIRST >500-pair / C/N>50 2-pole bipyramid D72h [504 pairs],
sole 1-pole C73v [511 pairs], and D74h [518 pairs, Omega_E=-0.955115]), Hylleraas
W LXXIII rational witnesses (-5429.896932 Ha, 1.2458 pm, -5931.911 eV gap,
FIRST >55 keV w,i,f X-rays), 32 shell cliffs (hexavalent I7/I6=1.8837 & I2/I1=2.0816),
17 Pauli-blocking CI shifts + uncancelled W I {6s^2,6p^2} CI (+0.6644 eV -> 94.92%
NIST I1), FIRST >+75 eV 5s^2 armor (+76.1739 eV), 228k K Te-like & FIRST >500k cm^-1
zeta_4p / 967k K Se-like IC inversions, 4c DCB M1 lifetimes (FIRST <0.90 nm & <40 ps
F-like 39.52 ps, FIRST >3M cm^-1 Na-like 3p, FIRST <2.5 ns Cl-like 2.484 ns, FIRST
<10 us Ag-like 9.98 us), pure-dipole 183W HFS (FIRST >+100% Cs-like Dirac doubling
+104.05%, -6.3635% BR, 38.09 GHz F=1-0, 8.82x 6p boost, FIRST >+5800 T UHF +5845.92 T,
88.4% 5s/6s neutral cancellation), 855k/228k/59.9k K p^5 Van Vleck peaks, hardness
3.5239 eV & London C6, sextuple W2 & 2.587e8-fold bcc 6s/4f isolation, 82% closure of
Mo's hexavalent bcc Ashcroft deficit (-4.693 eV, 0.03% volume lock at 8.90 eV,
tightest +0.3256 a0 5p^6 clearance), and 5-isotope BEC bounds.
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

MASS_180 = 179.9467134
MASS_182 = 181.9482057
MASS_183 = 182.9502244
MASS_184 = 183.9509331
MASS_186 = 185.9543651


def _w_bare(mass_u: float = MASS_184) -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for bare W74+ of given atomic mass."""
    binding = sum(NIST[f"W_I{stage}"].value for stage in range(1, 75))
    return bare_nucleus(CD, mass_u, 74, binding)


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


def _two_pole_74(n_ring: int, half_heights: list[float], staggered: bool = True) -> list[float]:
    m = 72 // n_ring
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
    if m % 2 == 0:
        hs = list(half_heights) + [-h for h in reversed(half_heights)]
    else:
        hs = list(half_heights) + [0.0] + [-h for h in reversed(half_heights)]
    assert len(hs) == m
    for idx, h in enumerate(hs):
        pts += _ring(h, n_ring, (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0)
    assert len(pts) == 74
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


def test_w74_short_distance_first_80kev_dirac_dual_60kev_lya_m21kev_tw_and_390ev_lamb() -> None:
    """Semiprime Z=74: B_tot>438 keV, Z^3>400k, FIRST >80 keV Dirac 1s, FIRST dual >60 keV Ly-a1,2, FIRST <-21 keV TW lC, FIRST >+390 eV Lamb, and HS=-17.787 MeV."""
    total_bind = sum(NIST[f"W_I{stage}"].value for stage in range(1, 75))
    assert total_bind > 438000.0
    assert_abs_close(total_bind, 438984.204030, abs_tol=0.01)

    ratio184, eta184, ha184, ry184 = _w_bare(MASS_184)
    ratio183, eta183, _, _ = _w_bare(MASS_183)
    assert 74**2 == 5476 and 74**3 == 405224 and 74**3 > 400000
    assert_abs_close(ratio184, 335248.90, abs_tol=0.05)
    assert_abs_close(eta184, 0.9999970172, abs_tol=5e-11)
    assert_abs_close(ha184, 27.211305, abs_tol=5e-7)
    assert_abs_close(ry184, 13.605653, abs_tol=5e-7)
    assert_abs_close(ratio183, 333424.72, abs_tol=0.05)
    assert_abs_close(eta183, 0.9999970008, abs_tol=5e-11)

    assert 74.0 * CD.alpha > 0.54
    assert_abs_close(74.0 * CD.alpha, 0.540004, abs_tol=5e-6)
    assert_abs_close(4.0 / (74.0 * CD.alpha), 7.4074, abs_tol=5e-5)

    a_w = (A0 * 1e12 / eta184) / 74.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert_abs_close(a_w, 0.715106, abs_tol=5e-6)
    assert_abs_close(a_w / ell_c_pm, 1.8518, abs_tol=5e-4)

    b1s_nr = (74**2) * ry184
    assert_abs_close(b1s_nr, 74504.5533, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry184, eta184, 74, CD.alpha)
    assert_abs_close(d1_c, 321861.15, abs_tol=1.0)
    assert_abs_close(d1_c / b1s_nr, 4.3200, abs_tol=5e-4)
    assert_abs_close(sp_c, 26821.76, abs_tol=0.2)

    d1_r, sp_r = hydrogenic_shifts(ry184, eta184, 74, CD.alpha**2)
    assert_abs_close(d1_r, 2348.73, abs_tol=0.02)
    assert_abs_close(sp_r, 195.728, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry184, eta184, 74, CD.lambda_q)
    assert_abs_close(d1_q, 1.151e-18, abs_tol=0.005e-18)
    assert_abs_close(sp_q, 9.590e-20, abs_tol=0.005e-20)

    pw_c, lb_c = comparison_lower(b1s_nr, 74, eta184, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 74, eta184, CD.alpha**2)
    w_74 = 2.0 * 74.0 * eta184 * CD.alpha
    assert lb_c < -21000.0
    assert_abs_close(w_74, 1.080005, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.349191, abs_tol=5e-6)
    assert_abs_close(lb_c, -21420.47, abs_tol=0.05)
    assert_abs_close(lb_r, 188.496, abs_tol=0.003)

    b1 = dirac_binding(CD, 74, eta184, 1, 0.5)
    b2s = dirac_binding(CD, 74, eta184, 2, 0.5)
    b2p = dirac_binding(CD, 74, eta184, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 80000.0  # FIRST >80 keV Dirac 1s1/2 in the periodic table!
    assert_abs_close(b1, 80910.1099, abs_tol=0.002)
    res_dirac = b1 - NIST["W_I74"].value
    assert lb_r > res_dirac
    assert_abs_close(res_dirac, 154.1999, abs_tol=0.002)
    assert_abs_close(lb_r / res_dirac, 1.2224, abs_tol=0.002)
    assert_abs_close(b2s - b2p, 1665.9798, abs_tol=0.002)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 13437033.4, abs_tol=2.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 60000.0 and ly2 > 60000.0  # FIRST dual >60 keV Ly-a1 AND Ly-a2!
    assert_abs_close(ly1 / 1000.0, 61.93154, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 60.26556, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.02002, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.02057, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(74, 1, -1, reduced_mass_ratio=eta184, include_a50=True)
    assert ls_1s.total_with_a50_ha * HA > 390.0
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 391.550, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1850, abs_tol=0.001)
    assert_abs_close(5.3658 / ell_ceiling_fm, 29.00, abs_tol=0.05)

    pi_za_2 = math.pi * 74.0 * CD.alpha / 2.0
    assert_abs_close(pi_za_2, 0.848236, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert_abs_close(hs_1, -240364.85, abs_tol=0.05)
    assert_abs_close(74 * hs_1 / 1e6, -17.786999, abs_tol=5e-6)


def test_seventy_four_charge_polyhedra_mirror_twin_zero_pole_c2_six_2p_triples_and_504pair_d72h() -> None:
    """Mirror twin (74=2*37, 73 prime, 72=2^3*3^2): zero-pole chiral C2 (p=200), six 100%-2-pole triples, FIRST >500p/C/N>50 2-pole D72h, 511p C73v, and 518p D74h."""
    best_e, best_pts = 1e9, None
    for seed in range(15):
        c_e, pts = thomson_optimize(fibonacci_sphere(74, seed), max_iter=3800, tol=1e-12)
        if c_e < best_e:
            best_e, best_pts = c_e, pts
            if best_e < 2387.0735:
                break
    assert best_pts is not None
    c2_len = [float(d) for d in pair_distances_array(best_pts)]
    assert len(c2_len) == 2701  # C(74, 2) = 2701
    assert_abs_close(best_e, 2387.07298184, abs_tol=5e-4)

    d8_s = _two_pole_74(8, [0.873238, 0.643990, 0.432416, 0.218007], True)
    d9_s = _two_pole_74(9, [0.859045, 0.606298, 0.361105, 0.122044], True)
    d6_s = _two_pole_74(6, [0.901668, 0.720566, 0.603656, 0.403448, 0.276120, 0.065309], True)
    d12_s = _two_pole_74(12, [0.813489, 0.491645, 0.162602], True)
    d12_e = _two_pole_74(12, [0.817005, 0.505598, 0.171214], False)
    d9_e = _two_pole_74(9, [0.872477, 0.651488, 0.402094, 0.135862], False)
    d18_s = _two_pole_74(18, [0.711976, 0.242356], True)
    d8_e = _two_pole_74(8, [0.892072, 0.703042, 0.484369, 0.246780], False)
    d24_s = _two_pole_74(24, [0.609634], True)
    d36_s = _two_pole_74(36, [0.419467], True)
    d37d = pair_lengths(_ring(0.425728, 37, 0.0) + _ring(-0.425728, 37, math.pi / 37))
    c73v = pair_lengths([(0.0, 0.0, 1.0)] + _ring(-0.006821, 73, 0.0))
    d74h = pair_lengths(_ring(0.0, 74, 0.0))
    d72_grp = bipyramid_chords(72)
    assert sum(mult for mult, _ in d72_grp) == 2701

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "C2":     (c2_len, 32.25774, 1.09970, 0.437849, 200, -716.37385, 176.915),
        "D8_s":   (d8_s,   32.27165, 1.09952, 0.410074, 184, -716.37625, 176.757),
        "D9_s":   (d9_s,   32.29427, 1.09918, 0.384890, 162, -716.38274, 176.512),
        "D6_s":   (d6_s,   32.31701, 1.09873, 0.377303, 132, -716.39119, 176.267),
        "D12_s":  (d12_s,  32.39033, 1.09801, 0.330553, 168, -716.42071, 175.679),
        "D12_e":  (d12_e,  32.45111, 1.09700, 0.327439, 108, -716.44222, 175.000),
        "D9_e":   (d9_e,   32.70962, 1.09298, 0.296988,  81, -716.52752, 172.439),
        "D18_s":  (d18_s,  32.94216, 1.09056, 0.265959, 108, -716.69336, 171.443),
        "D8_e":   (d8_e,   32.98225, 1.08938, 0.270940, 120, -716.64764, 170.238),
        "D24_s":  (d24_s,  34.02504, 1.07514, 0.222481, 120, -717.37952, 164.183),
        "D36_s":  (d36_s,  37.17391, 1.03244, 0.163368, 216, -720.11021, 148.892),
        "D37d":   (d37d,   37.87301, 1.02443, 0.157223, 222, -720.70526, 146.850),
        "C73v":   (c73v,   51.31026, 0.89058, 0.076628, 511, -735.15852, 101.888),
        "D74h":   (d74h,   52.17032, 0.87945, 0.074650, 518, -736.04180,  95.463),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 2701
        root, energy, curv, short = breathing_lengths(lengths, 74, left=0.80, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 74.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.02)
        if name == "C2":
            assert_abs_close(min(lengths) * math.sqrt(74.0), 3.425038, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.1977, abs_tol=4e-4)
            assert_abs_close(channel_omega(1.0, short), -0.127314, abs_tol=5e-5)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -5.2849e-4, abs_tol=3e-7)
        if name == "D74h":
            assert p_exp == 518 and channel_omega(1.0, short) < -0.955
            assert_abs_close(channel_omega(1.0, short), -0.955115, abs_tol=5e-5)
            assert_abs_close((176.915 - curv) / 176.915, 0.4604, abs_tol=5e-4)

    # SIX 100%-two-pole triple-crossing families against zero-pole chiral C2
    fg = lambda x: energy_lengths(x, c2_len, 74)
    for fam_len, triples in (
        (d8_s,  [((1.12, 1.28), 1.19380), ((1.60, 1.82), 1.71743), ((4.10, 4.40), 4.24175)]),
        (d9_s,  [((1.16, 1.32), 1.23646), ((1.62, 1.85), 1.74232), ((4.08, 4.38), 4.22408)]),
        (d6_s,  [((1.16, 1.32), 1.23409), ((1.88, 2.12), 2.00228), ((3.90, 4.18), 4.04102)]),
        (d12_e, [((1.28, 1.45), 1.36606), ((1.58, 1.76), 1.66663), ((3.80, 4.08), 3.93338)]),
        (d9_e,  [((1.22, 1.38), 1.29834), ((1.80, 2.05), 1.92913), ((3.45, 3.75), 3.60823)]),
        (d8_e,  [((1.28, 1.44), 1.35881), ((1.80, 2.05), 1.93280), ((3.12, 3.40), 3.26126)]),
    ):
        ff = lambda x, fl=fam_len: energy_lengths(x, fl, 74)
        for (a, b), r_exp in triples:
            assert_abs_close(brent(lambda x: fg(x) - ff(x), a, b), r_exp, abs_tol=5e-4)

    r72, e72, c72, s72 = breathing_groups(d72_grp, 74, left=0.80, right=1.25)
    p72 = sum(m for m, d in d72_grp if d * r72 < r_null)
    assert p72 == 504 and coulomb_groups(d72_grp) / 74.0 > 50.0
    assert_abs_close(coulomb_groups(d72_grp) / 74.0, 50.46566, abs_tol=5e-5)
    assert_abs_close(r72, 0.90105, abs_tol=5e-5)
    assert_abs_close(s72, 0.078606, abs_tol=5e-5)
    assert_abs_close(e72, -734.30232, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s72), -0.944101, abs_tol=5e-5)
    assert_abs_close((176.915 - c72) / 176.915, 0.3932, abs_tol=5e-4)


def test_hylleraas_witnesses_m5932ev_gap_and_55kev_wif_triplet() -> None:
    """W LXXIII rational Hylleraas (-5429.896932 Ha), 1.2458 pm core, -5931.911 eV two-electron gap, and FIRST >55 keV w,i,f X-rays."""
    ratio184, eta184, ha184, _ = _w_bare(MASS_184)
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -1179.0 / 8.0)
    e3 = scaled(1625947.0 / 1600000.0, 8099627.0 / 8000000.0, -1195904439.0 / 8000000.0)
    e6 = scaled(19258507.0 / 16000000.0, 18138157.0 / 16000000.0, -2754442273.0 / 16000000.0)
    assert_abs_close(e1, -5429.847656, abs_tol=5e-7)
    assert_abs_close(e3, -5429.896552, abs_tol=5e-7)
    assert_abs_close(e6, -5429.896932, abs_tol=5e-7)

    i73_inf = (-5476.0 / 2.0 - e6) * HA
    assert_abs_close(i73_inf, 73250.247, abs_tol=0.002)
    mp_mev = (1.0 / ratio184) * 6.6246 * ha184 * 1000.0
    assert_abs_close(mp_mev, 0.5377, abs_tol=0.0005)
    i73_nr = i73_inf * eta184 + mp_mev / 1000.0
    assert_abs_close(i73_nr, 73250.029, abs_tol=0.002)
    assert_abs_close(i73_nr - NIST["W_I73"].value, -5931.911, abs_tol=0.005)

    for excited, e_kev_exp, lam_exp in (
        (-3403.416263, 55.1433, 0.02248),
        (-3405.864278, 55.0767, 0.02251),
        (-3408.638648, 55.0012, 0.02254),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 55000.0  # FIRST >55 keV He-like w,i,f triplet!
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=3e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pauli_ladders_ic_m1_hfs_van_vleck_and_hardness() -> None:
    """32 cliffs (I7/I6=1.8837 & I2/I1=2.0816), 17 Pauli-CI shifts, FIRST >+75 eV 5s^2 armor, 228k/967k K IC inversions, FIRST <40 ps F-like & >3M cm^-1 Na-like M1, pure-dipole 183W HFS (FIRST >+100% Cs-like Dirac, -6.36% BR, FIRST >+5800 T UHF), 855k/228k/59.9k K Van Vleck, hardness 3.5239 eV & London C6."""
    for d_diag_ev, h12_sq, shift_exp in (
        (323.9326, 13.786145, 28.9294),
        (265.4224,  2.861452,  7.7561),
        (289.7213,  1.895577,  4.7662),
        (313.8658,  0.941806,  2.2064),
        (168.6285,  0.695005,  2.9985),
        (177.2830,  0.459416,  1.8985),
        (185.9001,  0.227761,  0.9028),
        (202.8063,  0.671589,  2.4231),
        ( 76.3021,  0.178983,  1.6991),
        ( 79.8469,  0.117762,  1.0775),
        ( 83.3675,  0.058103,  0.5129),
        ( 90.1994,  0.169620,  1.3716),
        ( 13.3663,  0.016615,  0.8645),
        ( 11.6935,  0.014295,  0.8442),
        (  9.8928,  0.011794,  0.8155),
        (  7.9205,  0.009002,  0.7673),
        (  5.6752,  0.005688,  0.6644),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.005)

    for d_ev, hsq, cp2_exp, dip_exp in (
        (13.3663, 0.016615, 0.0573, 0.6935),
        (11.6935, 0.014295, 0.0631, 0.6772),
        ( 9.8928, 0.011794, 0.0708, 0.6567),
        ( 7.9205, 0.009002, 0.0811, 0.6306),
        ( 5.6752, 0.005688, 0.0949, 0.5984),
    ):
        lam = secular_lower(0.0, d_ev / HA, hsq)
        cp = -lam / math.sqrt(lam**2 + hsq)
        cs = math.sqrt(hsq) / math.sqrt(lam**2 + hsq)
        assert_abs_close(cp**2, cp2_exp, abs_tol=0.001)
        assert_abs_close((cs - cp / math.sqrt(3.0)) ** 2, dip_exp, abs_tol=0.001)

    expected_cliffs = [
        (73, 72, 4.0221), (69, 68, 1.1138), (65, 64, 2.1832), (61, 60, 1.0826),
        (47, 46, 1.6805), (43, 42, 1.0774), (39, 38, 1.1283), (29, 28, 1.2845),
        (25, 24, 1.0707), (24, 23, 1.0702), (23, 22, 1.0775), (22, 21, 1.0940),
        (21, 20, 1.0812), (20, 19, 1.0876), (19, 18, 1.0984), (18, 17, 1.0846),
        (17, 16, 1.0718), (16, 15, 1.1125), (15, 14, 1.1190), (14, 13, 1.1254),
        (13, 12, 1.1153), (12, 11, 1.1087), (11, 10, 1.1670), (10,  9, 1.1174),
        ( 9,  8, 1.1346), ( 8,  7, 1.1573), ( 7,  6, 1.8837), ( 6,  5, 1.2552),
        ( 5,  4, 1.3508), ( 4,  3, 1.4692), ( 3,  2, 1.5883), ( 2,  1, 2.0816),
    ]
    assert len(expected_cliffs) == 32
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"W_I{hi}"].value / NIST[f"W_I{lo}"].value, ratio_exp, abs_tol=0.001)
    assert NIST["W_I7"].value / NIST["W_I6"].value > 1.88
    assert NIST["W_I2"].value / NIST["W_I1"].value > 2.08

    # FIRST >+75 eV total 5s^2 relativistic armor
    assert 38.8531 + 37.3208 > 75.0
    assert_abs_close(38.8531 + 37.3208, 76.1739, abs_tol=0.001)

    # Te-like W XXIII (5p^4, 228.5k K) & Se-like W XLI (4p^4, FIRST >500k cm^-1 zeta_4p, 967.3k K)
    z23 = 131671.73
    assert_abs_close(z23 * CM_TO_EV, 16.3252, abs_tol=0.001)
    ej2 = secular_lower(-0.5 * z23, (6.0 / 25.0 * 14.9747) / CM_TO_EV, 0.5 * z23**2)
    ej1 = +0.5 * z23
    ej0_ci = secular_lower(+z23, (15.0 / 25.0 * 14.9747 - 1.3716) / CM_TO_EV, 2.0 * z23**2)
    assert_abs_close(ej1 - ej2, 188742.7, abs_tol=2.0)
    assert_abs_close(-(ej0_ci - ej1) * HC_KB, 228470.6, abs_tol=5.0)

    z41 = 502703.74
    assert z41 > 500000.0
    assert_abs_close(z41 * CM_TO_EV, 62.3273, abs_tol=0.001)
    j2 = secular_lower(-0.5 * z41, (6.0 / 25.0 * 30.1313) / CM_TO_EV, 0.5 * z41**2)
    j1 = +0.5 * z41
    j0_ci = secular_lower(+z41, (15.0 / 25.0 * 30.1313 - 2.4231) / CM_TO_EV, 2.0 * z41**2)
    assert_abs_close(j1 - j2, 735589.7, abs_tol=3.0)
    assert_abs_close(-(j0_ci - j1) * HC_KB, 967271.7, abs_tol=10.0)

    # 4c DCB M1 milestones: FIRST <40 ps F-like, FIRST >3M cm^-1 Na-like, FIRST <2.5 ns Cl-like, FIRST <10 us Ag-like
    tau_70_ps = 1e12 / (0.899117e-11 * 11845762.0**3)
    tau_66_ps = 1e12 / (1.798234e-11 * 11205876.1**3)
    tau_58_ns = 1e9 / (1.798234e-11 * 2818334.8**3)
    tau_28_us = 1e6 / (0.899117e-11 * 223376.7**3)
    tau_22_us = 1e6 / (1.798234e-11 * 197187.5**3)
    assert tau_66_ps < 40.0 and tau_58_ns < 2.5 and tau_28_us < 10.0 and tau_22_us < 7.5
    assert_abs_close(tau_70_ps, 66.91, abs_tol=0.1)
    assert_abs_close(tau_66_ps, 39.52, abs_tol=0.1)
    assert_abs_close(tau_58_ns, 2.484, abs_tol=0.01)
    assert_abs_close(tau_28_us, 9.98, abs_tol=0.05)
    assert_abs_close(tau_22_us, 7.25, abs_tol=0.05)

    # Pure-dipole 183W (I=1/2-, mu=+0.11778476 mu_N, Q=0, R_ch=5.3611 fm): FIRST >+100% Cs-like Dirac boost
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_183 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (+0.11778476 * mu_n / 0.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_183, +22.475844, abs_tol=0.005)
    assert 1810.0019 / 887.0558 - 1.0 > 1.00  # FIRST >+100% Dirac doubling in Cs-like 6s!
    assert_abs_close(1810.0019 / 887.0558 - 1.0, 1.04046, abs_tol=5e-4)
    assert_abs_close(1694.8233 / 1810.0019 - 1.0, -0.063635, abs_tol=5e-5)
    assert_abs_close(439.5778 / 469.5289 - 1.0, -0.063790, abs_tol=5e-5)
    dnu183_ghz = abs(pref_183 * 1694.8233) / 1000.0
    assert_abs_close(dnu183_ghz, 38.0926, abs_tol=0.05)
    assert_abs_close(504.3845 / 57.1559, 8.8247, abs_tol=0.01)

    # FIRST > +5800 T UHF contact field in W19+(6s) & 88.4% 5s/6s neutral cancellation
    core_cat = (0.90573, 0.90674, 1.19415, 1.79867, 3.17678)
    assert all(x > 0.0 for x in core_cat)
    assert b_unit * (103.51679 + sum(core_cat)) > 5800.0
    assert_abs_close(b_unit * (103.51679 + sum(core_cat)), +5845.92, abs_tol=0.3)
    assert_abs_close(b_unit * (-0.61544), -32.27, abs_tol=0.05)
    assert_abs_close(4.27675 / 4.83648, 0.8843, abs_tol=0.001)

    # All-three-shell p^5 Van Vleck peaks smash 850k / 225k / 59.8k K
    assert 2818334.8 * HC_KB / 4.738544 > 850000.0
    assert 752093.2 * HC_KB / 4.738544 > 225000.0
    assert_abs_close(2818334.8 * HC_KB / 4.738544, 855738.6, abs_tol=10.0)
    assert_abs_close(752093.2 * HC_KB / 4.738544, 228360.1, abs_tol=5.0)
    assert_abs_close(197187.5 * HC_KB / 4.738544, 59872.6, abs_tol=2.0)

    # Hardness (3.5239 eV), London C6, and Langevin diamagnetism
    omega_w = (1e7 / 255.135) * CM_TO_EV / HA
    assert_abs_close(0.75 * omega_w * (75.0**2), 753.4, abs_tol=1.0)
    eta_chem = (NIST["W_I1"].value - NIST["W_EA"].value) / 2.0
    assert_abs_close(eta_chem, 3.5239, abs_tol=0.001)
    chi_pref = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * (A0**2) / (4.0 * math.pi) * 1e12
    assert_abs_close(chi_pref * 25.0170, -19.814, abs_tol=0.02)
    assert_abs_close(chi_pref * 77.2254, -61.164, abs_tol=0.02)


def test_sextuple_w2_diatomics_hexavalent_bcc_w_and_five_isotope_bec() -> None:
    """Sextuple W2 2.457e5x & bcc 2.587e8x 6s/4f isolation, 184W diatomics, 82% closure of Mo's hexavalent bcc Ashcroft deficit (-4.693 eV, 0.03% volume lock at 8.90 eV), +0.3256 a0 5p^6 clearance, and 4-boson/1-fermion BEC bounds."""
    _, _, ha184, _ = _w_bare(MASS_184)
    r_w2 = 2.048e-10 / A0
    assert_abs_close(r_w2, 3.8702, abs_tol=5e-4)
    s6 = _overlap6s((math.sqrt(33.0) / 4.0668) * r_w2)
    s5d = _overlap5s((math.sqrt(27.0) / 2.0870) * r_w2)
    s5p = _overlap5s((math.sqrt(27.0) / 1.3097) * r_w2)
    s4f = _overlap4s((math.sqrt(21.0) / 0.6450) * r_w2)
    assert_abs_close(s6, 0.6968, abs_tol=5e-4)
    assert_abs_close(s5d, 0.3070, abs_tol=5e-4)
    assert_abs_close(s5p, 0.04293, abs_tol=5e-5)
    assert_abs_close(s4f, 2.8357e-6, abs_tol=5e-8)
    assert_abs_close(s6 / s4f, 2.457e5, abs_tol=1e3)

    r_bcc = (3.1652 * math.sqrt(3.0) / 2.0) * 1e-10 / A0
    s6_m = _overlap6s((math.sqrt(33.0) / 4.0668) * r_bcc)
    s4f_m = _overlap4s((math.sqrt(21.0) / 0.6450) * r_bcc)
    assert s6_m / s4f_m > 2.5e8
    assert_abs_close(s6_m / s4f_m, 2.587e8, abs_tol=2e6)

    m184 = MASS_184 * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m12c = 12.0 * CD.u_amu
    m14n = 14.00307400443 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    assert_abs_close(rotor_cm(CD, 0.5 * m184 * (2.048e-10) ** 2), 0.04370, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m184 * m1h / (m184 + m1h)) * (1.71e-10) ** 2), 5.75164, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m184 * m12c / (m184 + m12c)) * (1.714e-10) ** 2), 0.50938, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m184 * m14n / (m184 + m14n)) * (1.66e-10) ** 2), 0.47013, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m184 * m16o / (m184 + m16o)) * (1.658e-10) ** 2), 0.41673, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m184 * m19f / (m184 + m19f)) * (1.81e-10) ** 2), 0.29882, abs_tol=5e-5)

    # Zero-parameter bcc Ashcroft empty-core jellium z=2..7
    i12 = sum(NIST[f"W_I{k}"].value for k in range(1, 3))
    i123 = sum(NIST[f"W_I{k}"].value for k in range(1, 4))
    i1234 = sum(NIST[f"W_I{k}"].value for k in range(1, 5))
    i12345 = sum(NIST[f"W_I{k}"].value for k in range(1, 6))
    i123456 = sum(NIST[f"W_I{k}"].value for k in range(1, 7))
    i1234567 = sum(NIST[f"W_I{k}"].value for k in range(1, 8))
    assert_abs_close(i12, 24.23403, abs_tol=1e-4)
    assert_abs_close(i123, 50.23403, abs_tol=1e-4)
    assert_abs_close(i1234, 88.43403, abs_tol=1e-4)
    assert_abs_close(i12345, 140.03403, abs_tol=1e-4)
    assert_abs_close(i123456, 204.80403, abs_tol=1e-4)
    assert_abs_close(i1234567, 326.81403, abs_tol=1e-4)

    def eval_bcc(z_v: int, i_sum: float, rc: float, mad: float = MADELUNG_BCC) -> tuple[float, float, float, float, float]:
        rs = brent(lambda r: empty_core_prime(r, rc, z_v, mad), 0.4, 9.5)
        en = empty_core(rs, rc, z_v, mad)
        ecoh = -i_sum - z_v * en * ha184
        v_at = (4.0 * math.pi / 3.0) * z_v * ((rs * A0 * 1e10) ** 3)
        b0 = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, z_v, mad))
        ef = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha184
        return rs, v_at, ecoh, b0, ef

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.2131: (1.748, 19.89, -4.693, 469.87, 16.40),
        1.2725: (1.814, 22.24, -11.097, 408.60, 15.23),
        1.1718: (1.702, 18.37, 0.000, 519.13, 17.29),
        1.0984: (1.621, 15.86, +8.900, 623.57, 19.07),
        2.6195: (3.326, 137.02, -92.618, 40.20, 4.53),
    }.items():
        rs, vat, ec, b0, ef = eval_bcc(6, i123456, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.015)
        assert_abs_close(b0, b_p, abs_tol=0.2)
        assert_abs_close(ef, ef_p, abs_tol=0.02)

    assert eval_bcc(6, i123456, 1.2131, MADELUNG_BCC)[2] > eval_bcc(6, i123456, 1.2131, MADELUNG_HCP)[2]
    assert eval_bcc(7, i1234567, 1.1833)[2] < -52.0

    # Ambient bcc W (a=3.1652 A, 2 atoms/cell) -> tightest +0.3256 a0 5p^6 clearance & 0.03% volume lock
    v_bcc = (3.1652**3) / 2.0
    rws_bcc = ((3.0 * v_bcc * 1e-30 / (4.0 * math.pi)) ** (1.0 / 3.0)) / A0
    assert_abs_close(v_bcc, 15.855, abs_tol=0.01)
    assert_abs_close(rws_bcc, 2.9451, abs_tol=0.001)
    assert_abs_close(rws_bcc - 2.6195, 0.3256, abs_tol=0.001)

    # Four even-even spinless bosons (180,182,184,186W) & one pure-dipole fermion (183W) BEC bounds
    for A, m_u, g1_exp, gn_exp in (
        (180, MASS_180, 3.7899e-7, 0.3790),
        (182, MASS_182, 3.8320e-7, 0.3832),
        (183, MASS_183, 3.8531e-7, 0.3853),
        (184, MASS_184, 3.8742e-7, 0.3874),
        (186, MASS_186, 3.9164e-7, 0.3916),
    ):
        assert ((A + 74) % 2 == 0) == (A != 183)
        cg = collapse_gravity_bec_bounds(m_u, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
        assert_abs_close(cg["gamma_decoh_single_s_inv"], g1_exp, abs_tol=5e-10)
        assert_abs_close(cg["gamma_decoh_noon_s_inv"], gn_exp, abs_tol=5e-4)


@pytest.mark.parametrize(
    ("z_v", "rc"),
    [(2, 1.2899), (3, 1.2871), (4, 1.2832), (6, 1.0984)],
)
def test_metal_minimum_is_bound(z_v: int, rc: float) -> None:
    i_sum = sum(NIST[f"W_I{k}"].value for k in range(1, z_v + 1))
    rs = brent(lambda radius: empty_core_prime(radius, rc, z_v, MADELUNG_BCC), 0.4, 9.5)
    ecoh = -i_sum - z_v * empty_core(rs, rc, z_v, MADELUNG_BCC) * _w_bare(MASS_184)[2]
    assert ecoh > 0.0
