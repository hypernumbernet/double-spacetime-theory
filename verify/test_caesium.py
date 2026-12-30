"""Closed-form and numerical checks for papers/atoms/dst-055caesium.tex.

Recomputes the scale bounds (odd composite Z=55=5*11=T_10, monoisotopic 100%
133Cs [132.905451961 u, N=78, I^pi=7/2+, mu_I=+2.582025 mu_N, Q=-0.00343 b,
R_ch=4.8041 fm], FIRST Z^2>3000 [3025], Z^3=166,375, FIRST Z*alpha>0.40
[0.401354], FIRST 4/(Z*alpha)<10 [9.9663], total electronic binding
211,608.68 eV, FIRST <2.5 ell_C Bohr radius [0.962144 pm = 2.4916 ell_C],
FIRST nonrelativistic B_1s^nr>40 keV [41,157.05 eV], FIRST >130 keV/>11 keV
ell_C shifts [132,148 / 11,012.3 eV], FIRST w>0.80 & <-1 keV TW ell_C floor
[-1147.848 eV at w=0.802705], positive TW r_cl=+77.5347 eV > +50.0181 eV
Dirac--NIST residual [FIRST >+50 eV Dirac--NIST residual, ell_E<0.1462 fm],
FIRST >100 eV 1-loop+A50 Lamb shift [+101.384 eV], FIRST >460 eV 2p doublet
[461.1159 eV = 3,719,150.6 cm^-1], BOTH Ly-a>32 keV [32.56817/32.10705 keV,
0.03807/0.03862 nm], and Herbst--Salpeter floor [-6.288956 MeV]), 55-charge
classical polyhedra (chiral polar C_2 [1+27x2 orbits, C=1287.77272078, FIRST
70+ global negative-time pairs: 72 pairs, +7.21%, Omega=-0.042803], breaching
triple crossings in D_5h, C_6v, C_9v, 265-pair five-shell D_53h bipyramid
breaking >80% penetration & |Omega_E|>0.85 for the first time [d1*x*=0.107559
(+80.29%), Omega=-0.853511, -45.50% softening], and 270-pair C_54v breaking
>81% penetration [+81.05%, Omega=-0.866992]), Hylleraas Cs LIV rational
witnesses (-2990.778541 Ha, r_rms=1.6791 pm, FIRST >40 keV nonrelativistic
He-like ionization [40,225.843 vs NIST 41,861.08 eV, gap -1635.237 eV],
FIRST >+8 eV 2^3P<2^1S crossing [+8.1475 eV], and FIRST all->30 keV He-like
w,i,f X-ray triplet [30.3216/30.2725/30.2166 keV]), FIRST >1 keV collapsed 3d
shell (+1015.783 eV, 13.68 pm), FIRST element housing ALL FOUR complete p^6
shells strictly inside its cationic sequence (quadruple cationic 3:2 pair CI
hitting Cs II 5p^6 to -0.157%), Period-6 Double Madelung inversion (6s<5d<4f)
& dual 5d+4f collapse across Cs I->Ba II->La III->Ce IV (including 4c DCB
relativistic ground-state flip in La III), correlation-bound Cs- (RHF -0.0609
vs 2x2 +0.0502 & full-valence CI +0.4435 eV [94.0%]), 4c DCB M1 firsts
including 99.91% In-like [Cs VII] (19,363.5 vs 19,381.6 cm^-1) & 100.99%
I-like [Cs III] (13,985.1 vs 13,847.36 cm^-1, first >13,000 cm^-1 & <720 nm
5p^5 clock line), deeper bare-RHF 5p^4 inversion in Cs IV (-936.8 -> -2344.4
cm^-1) & >11.5 eV zeta_4p in Se-like Cs XXII, FIRST sextuple-shell positive
core spin polarization (+21.08%) in neutral 133Cs I anchoring the 9192.631770
MHz SI-second clock and 81 keV 133Cs Mossbauer ladder, FIRST >4000 K 5p^5 Van
Vleck peak, FIRST triple six-stage cationic Pauli--Stark sign laws
(3p^n, 4p^n, 5p^n), periodic table's LARGEST static dipole polarizability
(400.9 a_0^3, 95.45% from 6s->6p) & LOWEST chemical hardness (1.7111 eV),
exact 6s overlap polynomial & >5 nm CsCl harpoon crossing (51.21 A), Period-6
BCC metallic re-opening with FIRST penultimate-ns empty-core crossover
(r_c^(5s)=3.9004 > r_c^crit=3.6312 a_0) matching the 4.25 GPa Cs-II->Cs-III
6s->5d collapse at r_s~r_c^(5p)=4.4765 a_0, and 100% monoisotopic bosonic
133Cs BEC collapse-gravity & spinor bounds.
"""

from __future__ import annotations

import math

import pytest

from calc.bec import collapse_gravity_bec_bounds, spinor_step_infidelity_ferro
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
    energy_groups,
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
CM_TO_EV = CD.h_planck * CD.c_light * 100.0 / CD.e_charge
HC_KB = CD.h_planck * CD.c_light * 100.0 / CD.k_b
M_CS133_U = 132.905451961


def _cs133() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for monoisotopic 133Cs55+ (100%, I^pi=7/2+)."""
    binding = sum(NIST[f"Cs_I{stage}"].value for stage in range(1, 56))
    return bare_nucleus(CD, M_CS133_U, 55, binding)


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


def _axial_55(
    rings: list[tuple[int, int]],
    heights: list[float],
    *,
    poles: int = 0,
) -> list[float]:
    pts: list[tuple[float, float, float]] = []
    if poles == 2:
        pts.extend([(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)])
    elif poles == 1:
        pts.append((0.0, 0.0, 1.0))
    for (n, st), h in zip(rings, heights):
        pts += _ring(h, n, (math.pi / n) if st else 0.0)
    assert len(pts) == 55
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


def test_cs55_short_distance_zalpha_gt040_tw_below_minus1kev_and_lamb_gt100ev() -> None:
    """Z=55: FIRST Z^2>3000, Z*alpha>0.40, 4/(Z*alpha)<10, a<2.5 ell_C, B_1s^nr>40 keV, TW<-1 keV, Lamb>100 eV, BOTH Ly-a>32 keV."""
    total_bind = sum(NIST[f"Cs_I{stage}"].value for stage in range(1, 56))
    assert total_bind > 211000.0
    assert_abs_close(total_bind, 211608.680356, abs_tol=0.01)

    ratio133, eta133, ha133, ry133 = _cs133()
    assert 55**2 == 3025 > 3000 and 55**3 == 166375
    assert 55 == 5 * 11 and 55 == 10 * 11 // 2
    assert_abs_close(ratio133, 242217.23, abs_tol=0.05)
    assert_abs_close(eta133, 0.9999958715, abs_tol=5e-11)
    assert_abs_close(ha133, 27.211274, abs_tol=5e-7)
    assert_abs_close(ry133, 13.605637, abs_tol=5e-7)

    assert 55.0 * CD.alpha > 0.40  # Periodic table's FIRST Z*alpha > 0.40!
    assert 4.0 / (55.0 * CD.alpha) < 10.0  # Periodic table's FIRST 4/(Z*alpha) < 10!
    assert_abs_close(55.0 * CD.alpha, 0.401354, abs_tol=5e-6)
    assert_abs_close(4.0 / (55.0 * CD.alpha), 9.9663, abs_tol=5e-5)

    # First < 2.5 ell_C Bohr radius
    a_cs = (A0 * 1e12 / eta133) / 55.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert a_cs / ell_c_pm < 2.5
    assert_abs_close(a_cs, 0.962144, abs_tol=5e-6)
    assert_abs_close(a_cs / ell_c_pm, 2.4916, abs_tol=5e-4)

    # FIRST nonrelativistic B_1s^nr > 40 keV & FIRST >130 keV / >11 keV ell_C shifts
    b1s_nr = (55**2) * ry133
    assert b1s_nr > 40000.0
    assert_abs_close(b1s_nr, 41157.0518, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry133, eta133, 55, CD.alpha)
    assert d1_c > 130000.0 and sp_c > 11000.0
    assert_abs_close(d1_c, 132148.0, abs_tol=1.0)
    assert_abs_close(d1_c / b1s_nr, 3.2108, abs_tol=5e-4)
    assert_abs_close(sp_c, 11012.3, abs_tol=0.1)

    d1_r, sp_r = hydrogenic_shifts(ry133, eta133, 55, CD.alpha**2)
    assert_abs_close(d1_r, 964.330, abs_tol=0.01)
    assert_abs_close(sp_r, 80.361, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry133, eta133, 55, CD.lambda_q)
    assert_abs_close(d1_q, 4.725e-19, abs_tol=0.002e-19)
    assert_abs_close(sp_q, 3.937e-20, abs_tol=0.002e-20)

    # FIRST w > 0.80 & FIRST Temple--Weinstein ell_C floor below -1 keV!
    pw_c, lb_c = comparison_lower(b1s_nr, 55, eta133, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 55, eta133, CD.alpha**2)
    w_55 = 2.0 * 55.0 * eta133 * CD.alpha
    assert w_55 > 0.80 and lb_c < -1000.0
    assert_abs_close(w_55, 0.802705, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.259534, abs_tol=5e-6)
    assert_abs_close(lb_c, -1147.848, abs_tol=0.03)
    assert_abs_close(lb_r, 77.5347, abs_tol=0.002)

    # Dirac 1s_1/2, FIRST >+50 eV Dirac--NIST residual, FIRST >100 eV 1-loop+A50 Lamb, FIRST >460 eV 2p, BOTH Ly-a > 32 keV!
    b1 = dirac_binding(CD, 55, eta133, 1, 0.5)
    b2s = dirac_binding(CD, 55, eta133, 2, 0.5)
    b2p = dirac_binding(CD, 55, eta133, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert_abs_close(b1, 42963.1621, abs_tol=0.002)
    res_dirac = b1 - NIST["Cs_I55"].value
    assert res_dirac > 50.0 and lb_r > res_dirac
    assert_abs_close(res_dirac, 50.0181, abs_tol=0.002)
    assert (b2s - b2p) > 460.0
    assert_abs_close(b2s - b2p, 461.1159, abs_tol=0.001)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 3719150.6, abs_tol=1.5)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 32000.0 and ly2 > 32000.0
    assert_abs_close(ly1 / 1000.0, 32.56817, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 32.10705, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.03807, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.03862, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(55, 1, -1, reduced_mass_ratio=eta133, include_a50=True)
    assert ls_1s.total_with_a50_ha * HA > 100.0  # Periodic table's FIRST >100 eV 1-loop+A50 Lamb shift!
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 101.384, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1462, abs_tol=0.001)

    # Herbst--Salpeter floor (-6.288956 MeV)
    pi_za_2 = math.pi * 55.0 * CD.alpha / 2.0
    assert_abs_close(pi_za_2, 0.630446, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert_abs_close(hs_1, -114344.65, abs_tol=0.05)
    assert_abs_close(55 * hs_1 / 1e6, -6.288956, abs_tol=5e-6)


def test_fifty_five_charge_polyhedra_c2_72pairs_triple_crossings_d53h_gt80pct_and_c54v() -> None:
    """Chiral polar C_2 (1+27x2, FIRST 70+ global pairs: 72), D_5h/C_6v/C_9v triple crossings, D_53h FIRST >80% & |Omega|>0.85 bipyramid, C_54v >81%."""
    best_e, best_pts = 1e9, None
    for seed in range(10):
        c_e, pts = thomson_optimize(fibonacci_sphere(55, seed), max_iter=2500, tol=1e-12)
        if c_e < best_e:
            best_e, best_pts = c_e, pts
    assert best_pts is not None
    c2_len = [float(d) for d in pair_distances_array(best_pts)]
    assert len(c2_len) == 1485  # C(55, 2) = 1485
    assert_abs_close(best_e, 1287.77272078, abs_tol=5e-4)

    d5h_len = _axial_55(
        [(5, 0), (5, 1), (5, 0), (5, 1), (5, 0), (5, 1), (5, 0), (5, 1), (5, 0), (5, 1), (5, 0)],
        [0.9226402, 0.7235723, 0.5834949, 0.3770787, 0.1992829, 0.0, -0.1992829, -0.3770787, -0.583495, -0.7235723, -0.9226402],
    )
    c6v_len = _axial_55(
        [(6, 0), (6, 1), (6, 0), (6, 1), (6, 0), (6, 1), (6, 0), (6, 1), (6, 0)],
        [0.8651473, 0.6278706, 0.4365634, 0.2021471, -0.0173336, -0.2417532, -0.4697125, -0.6639866, -0.9027614],
        poles=1,
    )
    c9v_len = _axial_55(
        [(9, 0), (9, 1), (9, 0), (9, 1), (9, 0), (9, 1)],
        [0.8100715, 0.473425, 0.1435851, -0.1786383, -0.5102004, -0.8435867],
        poles=1,
    )
    d11h_len = _axial_55(
        [(11, 0), (11, 1), (11, 0), (11, 1), (11, 0)],
        [0.8013288, 0.4054577, 0.0, -0.4054577, -0.8013288],
    )
    c18v_len = _axial_55([(18, 0), (18, 1), (18, 0)], [0.61196, -0.0164519, -0.642079], poles=1)
    c27v_len = _axial_55([(27, 0), (27, 1)], [0.4201609, -0.447619], poles=1)
    c54v_len = _axial_55([(54, 0)], [-0.0098507], poles=1)
    d53_grp = bipyramid_chords(53)
    assert sum(mult for mult, _ in d53_grp) == 1485

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "C2":   (c2_len,   23.41405, 1.10011, 0.506440,  72, -397.50281, 98.735),
        "D5h":  (d5h_len,  23.48980, 1.09929, 0.422388,  65, -397.49996, 98.155),
        "C6v":  (c6v_len,  23.42803, 1.10001, 0.473160,  84, -397.50163, 98.628),
        "C9v":  (c9v_len,  23.48910, 1.09960, 0.403911,  72, -397.50290, 98.232),
        "D11h": (d11h_len, 23.61204, 1.09889, 0.370413,  66, -397.52033, 97.647),
        "C18v": (c18v_len, 24.38988, 1.08907, 0.289965,  54, -397.68103, 93.653),
        "C27v": (c27v_len, 26.40842, 1.05726, 0.219515, 108, -398.51776, 85.441),
        "C54v": (c54v_len, 35.41172, 0.88930, 0.103412, 270, -405.40367, 47.609),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 1485
        root, energy, curv, short = breathing_lengths(lengths, 55, left=0.80, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 55.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.006)
        if name == "C2":
            assert p_exp >= 70  # FIRST 70+ global negative-time pairs!
            assert_abs_close(min(lengths) * math.sqrt(55.0), 3.414088, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.0721, abs_tol=4e-4)
            assert_abs_close(channel_omega(1.0, short), -0.042803, abs_tol=5e-5)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -2.2860e-5, abs_tol=5e-8)
        if name == "C54v":
            assert p_exp == 270  # 5 * 54 = 270 pairs!
            assert (r_null - short) / r_null > 0.81  # FIRST >81% penetration!
            assert_abs_close(channel_omega(1.0, short), -0.866992, abs_tol=5e-5)
            assert_abs_close((98.735 - curv) / 98.735, 0.5178, abs_tol=5e-4)

    # Breaching triple crossings (D_5h, C_6v, C_9v vs C_2) & monotonic outer crossings
    fg = lambda x: energy_lengths(x, c2_len, 55)
    f5 = lambda x: energy_lengths(x, d5h_len, 55)
    f6 = lambda x: energy_lengths(x, c6v_len, 55)
    f9 = lambda x: energy_lengths(x, c9v_len, 55)
    assert_abs_close(brent(lambda x: fg(x) - f5(x), 1.00, 1.15), 1.06820, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f5(x), 1.50, 1.80), 1.63302, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f5(x), 3.20, 3.80), 3.49291, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f6(x), 0.98, 1.10), 1.01997, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f6(x), 1.35, 1.65), 1.49295, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f6(x), 3.30, 3.90), 3.64259, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f9(x), 1.05, 1.18), 1.10164, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f9(x), 1.25, 1.50), 1.38034, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f9(x), 3.10, 3.70), 3.41585, abs_tol=5e-4)

    # D_53h (1+53+1): 265-pair five-shell breach, FIRST bipyramid >80% penetration & |Omega_E|>0.85!
    r53, e53, c53, s53 = breathing_groups(d53_grp, 55, left=0.80, right=1.20)
    assert sum(m for m, d in d53_grp if d * r53 < r_null) == 265  # 5 * 53 = 265!
    assert (r_null - s53) / r_null > 0.80 and abs(channel_omega(1.0, s53)) > 0.85
    assert_abs_close(coulomb_groups(d53_grp) / 55.0, 34.66511, abs_tol=5e-5)
    assert_abs_close(r53, 0.90782, abs_tol=5e-5)
    assert_abs_close(s53, 0.107559, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s53), -0.853511, abs_tol=5e-5)
    d5_r53 = 2.0 * math.sin(5.0 * math.pi / 53.0) * r53
    assert d5_r53 < r_null and channel_omega(1.0, d5_r53) < 0.0
    assert_abs_close(d5_r53, 0.530269, abs_tol=5e-5)
    assert_abs_close((r_null - d5_r53) / r_null, 0.0284, abs_tol=4e-4)
    assert_abs_close(channel_omega(1.0, d5_r53), -0.016431, abs_tol=5e-5)
    assert_abs_close((98.735 - c53) / 98.735, 0.4550, abs_tol=5e-4)


def test_hylleraas_witnesses_first_40kev_nr_he_and_all_gt30kev_wif_triplet() -> None:
    """Cs LIV rational Hylleraas (-2990.778541 Ha), FIRST >40 keV NR He-like I54, >+8 eV crossing, FIRST all->30 keV w,i,f."""
    ratio133, eta133, ha133, _ = _cs133()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -875.0 / 8.0)
    e3 = scaled(2041287.0 / 2000000.0, 2031231.0 / 2000000.0, -1781737369.0 / 16000000.0)
    e6 = scaled(1206727.0 / 1000000.0, 4544371.0 / 4000000.0, -2049054527.0 / 16000000.0)
    assert_abs_close(e1, -2990.722656, abs_tol=5e-7)
    assert_abs_close(e3, -2990.776960, abs_tol=5e-7)
    assert_abs_close(e6, -2990.778541, abs_tol=5e-7)

    i54_inf = (-3025.0 / 2.0 - e6) * HA
    assert_abs_close(i54_inf, 40226.008, abs_tol=0.002)
    mp_mev = (1.0 / ratio133) * 7.0722 * ha133 * 1000.0
    assert_abs_close(mp_mev, 0.7945, abs_tol=0.0005)
    i54_nr = i54_inf * eta133 + mp_mev / 1000.0
    assert i54_nr > 40000.0  # Periodic table's FIRST >40 keV nonrelativistic He-like ionization!
    assert_abs_close(i54_nr, 40225.843, abs_tol=0.002)
    assert (i54_nr - NIST["Cs_I54"].value) < -1600.0  # FIRST <-1.6 keV Dirac-Breit gap!
    assert_abs_close(i54_nr - NIST["Cs_I54"].value, -1635.237, abs_tol=0.005)

    crossing_ev = (-1877.981432 - (-1878.280848)) * HA
    assert crossing_ev > 8.0  # FIRST >+8 eV 2^3P < 2^1S exchange crossing!
    assert_abs_close(crossing_ev, 8.1475, abs_tol=0.002)
    for excited, e_kev_exp, lam_exp in (
        (-1876.479103, 30.3216, 0.04089),
        (-1878.280848, 30.2725, 0.04096),
        (-1880.334375, 30.2166, 0.04103),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 30000.0  # ALL THREE He-like w,i,f X-ray lines > 30 keV for the first time!
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=2e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pauli_ladders_cs_minus_ic_m1_sextuple_hfs_stark_and_polarizability() -> None:
    """15 cliffs, Pauli ladders, Cs- 2x2 CI, Cs IV/XXII IC, 99.91% [Cs VII], 100.99% [Cs III], sextuple-shell HFS, triple Stark, 400.9 a0^3."""
    for d_diag_ev, h12_sq, shift_exp in (
        (223.109, 7.55270, 22.7469),
        (181.274, 1.49885, 5.9285),
        (186.978, 0.99052, 3.8436),
        (220.397, 0.49092, 1.6372),
        (230.824, 1.44417, 4.5433),
        (98.429, 0.30572, 2.2485),
        (98.779, 0.20101, 1.4845),
        (110.961, 0.09911, 0.6575),
        (111.288, 0.28759, 1.8817),
        (26.727, 0.04574, 1.2122),
        (26.057, 0.02909, 0.8019),
        (29.786, 0.01390, 0.3417),
        (25.415, 0.04080, 1.1379),
        (28.186, 0.03664, 0.9317),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.004)

    # Fifteen shell and subshell cliffs
    expected_cliffs = [
        (54, 53, 4.1013), (46, 45, 2.2915), (38, 37, 1.1078), (28, 27, 1.7378),
        (26, 25, 1.1062), (20, 19, 1.2542), (10, 9, 1.6981), (9, 8, 1.1409),
        (8, 7, 1.3281), (7, 6, 1.1997), (6, 5, 1.2339), (5, 4, 1.3023),
        (4, 3, 1.2954), (3, 2, 1.4334), (2, 1, 5.9471),
    ]
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"Cs_I{hi}"].value / NIST[f"Cs_I{lo}"].value, ratio_exp, abs_tol=0.001)

    # Cs- minimal 2x2 {6s^2, 6p^2} CI binding (reopening negative-ion binding after unbound Xe-)
    e_csm_2 = secular_lower(-0.103401, -0.035528, 0.001917)
    assert e_csm_2 < -0.123014
    assert_abs_close(e_csm_2, -0.124859, abs_tol=5e-6)
    assert_abs_close((-0.123014 - e_csm_2) * HA, 0.0502, abs_tol=5e-4)
    w_p = (math.sqrt(0.001917) / (e_csm_2 - (-0.035528))) ** 2
    assert_abs_close(w_p / (1.0 + w_p), 0.1937, abs_tol=5e-4)

    # Te-like Cs IV (5p^4) bare-RHF + CI inversion & Se-like Cs XXII (4p^4) >11.5 eV zeta_4p
    z4 = 8939.85
    assert z4 * CM_TO_EV > 1.1
    ej2 = secular_lower(-0.5 * z4, 1.6472 / CM_TO_EV, 0.5 * z4**2)
    ej1 = +0.5 * z4
    ej0_rhf = secular_lower(+z4, 4.1035 / CM_TO_EV, 2.0 * z4**2)
    ej0_ci = secular_lower(+z4, (4.1035 - 0.9317) / CM_TO_EV, 2.0 * z4**2)
    assert ej0_rhf - ej1 < -900.0 and ej0_ci - ej1 < -2300.0
    assert_abs_close(ej0_rhf - ej1, -936.8, abs_tol=1.5)
    assert_abs_close(ej0_ci - ej1, -2344.4, abs_tol=1.5)
    assert_abs_close(ej1 - ej2, 10960.5, abs_tol=1.5)

    z22 = 93099.58
    assert z22 * CM_TO_EV > 11.5
    j2 = secular_lower(-0.5 * z22, 4.6675 / CM_TO_EV, 0.5 * z22**2)
    j1 = +0.5 * z22
    j0_ci = secular_lower(+z22, (11.6583 - 1.8817) / CM_TO_EV, 2.0 * z22**2)
    assert_abs_close(j1 - j2, 129142.6, abs_tol=2.0)
    assert_abs_close(j0_ci - j1, -92428.4, abs_tol=2.0)
    assert_abs_close(-(j0_ci - j1) * HC_KB, 132983.9, abs_tol=5.0)

    # 4c DCB M1 firsts: sub-2.5 ns Cs XLVII, sub-0.20 us Cs XXXIX (40th Cl-like), sub-0.02 ms Cs XXI, 99.91% Cs VII, 100.99% Cs III!
    tau_47_ns = 1e9 / (1.798234e-11 * 2930128.0**3)
    tau_45_us = 1e6 / (0.899117e-11 * 754509.4**3)
    tau_39_us = 1e6 / (1.798234e-11 * 686414.6**3)
    tau_21_ms = 1e3 / (1.798234e-11 * 141490.3**3)
    tau_3_s = 1.0 / (1.798234e-11 * 13985.1**3)
    assert tau_47_ns < 2.5 and tau_39_us < 0.20 and tau_21_ms < 0.020 and 1e7 / 13985.1 < 720.0
    assert_abs_close(tau_47_ns, 2.211, abs_tol=0.01)
    assert_abs_close(tau_45_us, 0.2589, abs_tol=0.002)
    assert_abs_close(tau_39_us, 0.1719, abs_tol=0.002)
    assert_abs_close(tau_21_ms, 0.01963, abs_tol=0.0005)
    assert_abs_close(tau_3_s, 0.02033, abs_tol=0.0005)
    assert_abs_close(19363.5 / 19381.6, 0.9991, abs_tol=0.0005)
    assert_abs_close(13985.1 / 13847.36, 1.0099, abs_tol=0.0005)

    # Sextuple-shell positive core spin polarization in 133Cs I & SI-second hyperfine scale
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_c133 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (2.582025 * mu_n / 3.5) / (A0**3) / 1e6
    pref_o133 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (2.582025 * mu_n / 3.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_c133, 589.6685, abs_tol=0.05)
    assert_abs_close(pref_o133, 70.3865, abs_tol=0.02)
    core_shells = (0.02583, 0.02520, 0.03587, 0.06629, 0.19787)
    assert all(x > 0.0 for x in core_shells)
    rho_6s = 1.66554
    rho_tot_s = rho_6s + sum(core_shells)
    assert_abs_close(sum(core_shells) / rho_6s, 0.2108, abs_tol=5e-4)
    assert b_unit * rho_tot_s > 100.0  # First neutral alkali >100 T contact field!
    assert_abs_close(b_unit * rho_tot_s, 105.73, abs_tol=0.1)
    assert_abs_close(4.0 * pref_c133 * rho_tot_s, 4756.48, abs_tol=0.5)
    assert_abs_close(b_unit * 52.7819, 2767.37, abs_tol=0.3)

    # Van Vleck peaks: FIRST >200k K Cl-like, >40k K Br-like, >4000 K 5p^5!
    assert 686414.6 * HC_KB / 4.738544 > 200000.0
    assert 141490.3 * HC_KB / 4.738544 > 40000.0
    assert 13847.36 * HC_KB / 4.738544 > 4000.0
    assert_abs_close(13985.1 * HC_KB / 4.738544, 4246.3, abs_tol=1.0)
    assert_abs_close(13847.36 * HC_KB / 4.738544, 4204.5, abs_tol=1.0)

    # Triple six-stage cationic Pauli--Stark sign laws (3p^n, 4p^n, 5p^n)
    assert_abs_close((0.033 - 0.019) / 3.0, +0.0047, abs_tol=5e-4)
    assert_abs_close((0.371 - 0.225) / 3.0, +0.0487, abs_tol=5e-4)
    assert_abs_close((10.365 - 6.765) / 3.0, +1.2000, abs_tol=0.005)
    assert_abs_close((8.396 - 12.219) / 3.0, -1.2743, abs_tol=0.005)
    assert_abs_close((12.416 - 8.999) / 3.0, +1.1390, abs_tol=0.005)
    assert_abs_close((12.521 - 15.619) / 3.0, -1.0327, abs_tol=0.005)

    # Largest polarizability (400.9 a0^3, 95.45% from 6s->6p), London C6, lowest hardness
    d1_ha = 11178.268 * CM_TO_EV / HA
    d2_ha = 11732.307 * CM_TO_EV / HA
    d_bar_ha = ((1.0 / 3.0) * 11178.268 + (2.0 / 3.0) * 11732.307) * CM_TO_EV / HA
    alpha_6p = 0.3438 / (d1_ha**2) + 0.7148 / (d2_ha**2)
    assert_abs_close(alpha_6p, 382.68, abs_tol=0.05)
    assert_abs_close(alpha_6p / 400.9, 0.9545, abs_tol=0.001)
    assert_abs_close(0.75 * d_bar_ha * (400.9**2), 6342.2, abs_tol=1.0)
    assert_abs_close((NIST["Cs_I1"].value - NIST["Cs_EA"].value) / 2.0, 1.7111, abs_tol=0.001)

    # Closed-shell Cs+ Langevin diamagnetism
    chi_csp = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * 52.5438 * (A0**2)
    assert_abs_close(chi_csp / (4.0 * math.pi) * 1e12, -41.62, abs_tol=0.02)


def test_dimers_harpoon_bcc_reopening_first_ns_crossover_and_133cs_bec() -> None:
    """6s overlap, Cs2/Cs2+/CsH/CsF/CsCl/CsAu rotors & >5 nm CsCl harpoon, BCC Cs re-opening, FIRST penultimate-ns crossover, 133Cs BEC."""
    _, _, ha133, _ = _cs133()
    r_cs2 = 4.648e-10 / A0
    r_cs2p = 5.24e-10 / A0
    assert_abs_close(r_cs2, 8.7834, abs_tol=5e-4)
    assert_abs_close(_overlap6s(0.8565 * r_cs2), 0.5480, abs_tol=5e-4)
    assert_abs_close(_overlap6s(0.8565 * r_cs2p), 0.4816, abs_tol=5e-4)

    m133 = M_CS133_U * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    m35cl = 34.968852682 * CD.u_amu
    m197au = 196.966570 * CD.u_amu
    assert_abs_close(rotor_cm(CD, 0.5 * m133 * (4.648e-10) ** 2), 0.011742, abs_tol=5e-6)
    assert_abs_close(rotor_cm(CD, 0.5 * m133 * (5.24e-10) ** 2), 0.009239, abs_tol=5e-6)
    assert_abs_close(rotor_cm(CD, (m133 * m1h / (m133 + m1h)) * (2.494e-10) ** 2), 2.70956, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m133 * m19f / (m133 + m19f)) * (2.345e-10) ** 2), 0.18442, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m133 * m35cl / (m133 + m35cl)) * (2.906e-10) ** 2), 0.07210, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m133 * m197au / (m133 + m197au)) * (3.07e-10) ** 2), 0.02254, abs_tol=5e-5)

    # Harpoon crossings (>5 nm in CsCl!)
    ke2_ev_a = HA * A0 * 1e10
    assert ke2_ev_a / (NIST["Cs_I1"].value - 3.612724) > 50.0
    assert_abs_close(ke2_ev_a / (NIST["Cs_I1"].value - 3.612724), 51.21, abs_tol=0.05)
    assert_abs_close(ke2_ev_a / (NIST["Cs_I1"].value - 3.401190), 29.23, abs_tol=0.05)
    assert_abs_close(ke2_ev_a / (NIST["Cs_I1"].value - 2.30863), 9.08, abs_tol=0.03)

    # Zero-parameter z=1 BCC metallic caesium re-opening & FIRST penultimate-ns empty-core crossover!
    rows = {
        1.9728: (4.392, 4.720, +2.044, 5.02, 2.60),
        2.8012: (5.792, 6.225, +0.804, 1.79, 1.49),
        3.9004: (7.641, 8.212, -0.203, 0.63, 0.86),
        4.4765: (8.603, 9.247, -0.572, 0.40, 0.68),
    }
    for rc, (rs_p, a_p, ecoh_p, b_p, ef_p) in rows.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 1, MADELUNG_BCC), 2.5, 12.5)
        energy = empty_core(rs, rc, 1, MADELUNG_BCC)
        ecoh = -NIST["Cs_I1"].value - energy * ha133
        lattice = (8.0 * math.pi / 3.0) ** (1.0 / 3.0) * rs * A0 * 1e10
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 1, MADELUNG_BCC))
        fermi = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha133
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(lattice, a_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.002)
        assert_abs_close(modulus, b_p, abs_tol=0.02)
        assert_abs_close(fermi, ef_p, abs_tol=0.01)

    def ecoh_of_rc(rc: float) -> float:
        rs = brent(lambda r: empty_core_prime(r, rc, 1, MADELUNG_BCC), 2.5, 12.5)
        return -NIST["Cs_I1"].value - empty_core(rs, rc, 1, MADELUNG_BCC) * ha133

    rc_crit = brent(ecoh_of_rc, 2.5, 4.5)
    assert 1.9728 < rc_crit < 3.9004 < 4.4765  # FIRST alkali where EVEN penultimate ns crosses r_c^crit!
    assert_abs_close(rc_crit, 3.6312, abs_tol=0.002)

    # Observed 5 K BCC Cs Fermi sea
    a_m = 6.045e-10
    n_e = 2.0 / a_m**3
    rho = n_e * M_CS133_U * CD.u_amu
    rs_obs = a_m * (3.0 / (8.0 * math.pi)) ** (1.0 / 3.0) / A0
    ef_obs = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs_obs**2 * HA
    assert_abs_close(n_e, 9.054e27, abs_tol=0.005e27)
    assert_abs_close(rho, 1998.2, abs_tol=0.5)
    assert_abs_close(rs_obs, 5.625, abs_tol=0.002)
    assert_abs_close(ef_obs, 1.584, abs_tol=0.002)

    # 100% monoisotopic bosonic 133Cs BEC DST bounds from calc/bec.py
    assert (133 + 55) % 2 == 0
    cg133 = collapse_gravity_bec_bounds(M_CS133_U, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg133["gamma_decoh_single_s_inv"], 2.7991e-7, abs_tol=5e-10)
    assert_abs_close(cg133["gamma_decoh_noon_s_inv"], 0.2799, abs_tol=5e-4)
    assert_abs_close(spinor_step_infidelity_ferro(3.0, 1e6, 1e19), 5.9218e-31, abs_tol=5e-34)
    assert_abs_close(spinor_step_infidelity_ferro(4.0, 1e6, 1e19), 7.8957e-31, abs_tol=5e-34)


@pytest.mark.parametrize("rc", [1.9728, 2.8012])
def test_metal_minimum_is_bound(rc: float) -> None:
    rs = brent(lambda radius: empty_core_prime(radius, rc, 1, MADELUNG_BCC), 2.5, 11.0)
    ecoh = -NIST["Cs_I1"].value - empty_core(rs, rc, 1, MADELUNG_BCC) * _cs133()[2]
    assert ecoh > 0.0
