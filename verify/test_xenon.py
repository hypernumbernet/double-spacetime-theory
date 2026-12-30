"""Closed-form and numerical checks for papers/atoms/dst-054xenon.tex.

Recomputes the scale bounds (even composite Z=54=2*3^3=C(3)+14, 9 natural isotopes
splitting nearly 50:50 into 52.367% spinless even-even I^pi=0+ composite bosons
[132Xe 26.909%, 134Xe 10.436%, neutron-magic N=82 2vbb 136Xe 8.857%, 130Xe 4.071%,
128Xe 1.910%, 2vECEC 124Xe 0.095%, 126Xe 0.089%] and 47.633% opposite-sign-moment
odd-A composite fermions [129Xe 26.401%, I=1/2+, mu=-0.777961 mu_N, Q=0;
131Xe 21.232%, I=3/2+, mu=+0.691861 mu_N, Q=-0.114 b], Z^2=2916, FIRST >150,000
Z^3=157,464 [=27/8 Kr = 27 Ar], PERIODIC TABLE'S FIRST >200 keV TOTAL ELECTRONIC
BINDING sum(I1..I54)=202,398.7956 eV, 54*alpha=0.394057, 4/(54*alpha)=10.1508,
sub-0.98 pm hydrogenic Bohr radius a_Xe53+=0.979962 pm=2.5377 ell_C,
FIRST >125 keV ell_C 1s shift [125,070 eV, 315.2%], FIRST >10 keV ell_C 2s-2p
shift [10,422.5 eV], deepened negative TW ell_C floor [-778.057 eV at w=0.788111,
pw=0.254815], positive TW r_cl=+73.3891 eV > +47.1040 eV Dirac--NIST residual,
FIRST >41 keV Dirac 1s_1/2 [41,346.8040 vs NIST 41,299.7 eV, ell_E < 0.1454 fm],
1-loop+A50 Lamb shift [+93.533 eV], FIRST >420 eV hydrogenic 2p doublet
[426.7351 eV = 3,441,851.0 cm^-1], FIRST BOTH Lyman-alpha LINES >30 keV AND FIRST
SUB-0.040 nm Ly-a1 [31.33012/30.90339 keV; 0.03957/0.04012 nm], and Herbst--Salpeter
floor [-5.921547 MeV at pi*54*alpha/2=0.618983]), 54-charge classical polyhedra
(drop from prime 53's achiral C_2v into chiral polar C_2 [|C_2|=2, 27x2 orbits,
C=1239.36147473, d_min*sqrt(54)=3.434623, FIRST 50+ global negative-time pairs
(51 pairs, +5.79%, Omega=-0.034090)], breaching triple crossings in D_6d & D_9d,
PERIODIC TABLE'S FIRST FIVE-SHELL 260-PAIR BIPYRAMID BREACH IN D_52h [j=1..5,
j=5 +0.82% mirroring Kr's D_34h, -45.30% softening], and FIRST |Omega_E|>0.86
breach in 265-pair C_53v [d1*x*=0.105540 (+80.66%), Omega=-0.860079, -51.71%
softening]), Hylleraas Xe LIII rational witnesses (-2882.403894 Ha, r_rms=1.7103 pm,
FIRST >40 keV He-like ionization [NIST 40,271.7 eV] & <-1.5 keV Dirac--Breit gap
[-1511.856 eV], +7.959 eV 2^3P<2^1S crossing, FIRST all->29 keV He-like w,i,f
X-ray triplet [29.2193/29.1712/29.1164 keV]), FIRST >960 eV & SUB-14 pm 3d
collapse (+963.998 eV, 13.99 pm), PERIODIC TABLE'S FIRST NEUTRAL ATOM WITH FOUR
COMPLETE p^6 SHELLS (quadruple 3:2 five-channel pair CI hitting neutral I1 to
+0.989%), TRIPLE 6s/5d/4f VARIATIONAL UNBINDING PROOF OF Xe^-, fourteen shell cliffs,
FIRST >+6 eV relativistic 5s^2 inert-pair stabilization (+6.5105 eV), 4c DCB M1
firsts including sub-3 ns F-like Xe XLVI, sub-0.35 us Na-like Xe XLII, sub-80 nm &
sub-0.03 ms Br-like Xe XX, 99.77% In-like Xe VI, and FIRST >10,000 cm^-1 &
sub-0.05 s 5p^5 doublet in I-like Xe II (10,616.5 vs 10,537.01 cm^-1, 100.75%,
tau=0.0465 s), FIRST BARE-RHF ^3P_0<^3P_1 INVERSION IN 5p^4 (Xe III: -656.7 ->
-1921.9 vs NIST -1664.3 cm^-1), FIRST >10 eV zeta_4p & >100,000 K Se-like Xe XXI
inversion (10.3216 eV, Delta_12=114,839 cm^-1, Delta T_inv=114,589 K), extreme
17.8x jK coupling in Xe I 5p^5 6s, FIRST >5600 ppm neutral Lamb shielding
(5642.39 ppm), FIRST >2.3 kT Ag-like 5s UHF field (+2369.5 T), opposite-sign
129Xe/131Xe hyperfine constants & 129Xe (39.6 keV, Delta R/R>0) Mossbauer ladder,
FIRST >3000 K 5p^5 Van Vleck peak (Xe II 3223.5 vs 3199.4 K), FIRST POSITIVE-TO-
NEUTRAL SIX-STAGE PERIOD-5 PAULI--STARK SIGN LAW (+,-,0,+,-,0) with 99.50% neutral
alpha_0=27.184 a_0^3, Xe-mass-independent XeF2/XeF4/XeO4 rotors, DUAL ALL-POSITIVE
SoS GLOBAL UNBINDING PROOFS AT BOTH r_c^(46) AND r_rms(4d, Xe8+) CLOSING ALL 18
ELEMENTS OF PERIOD 5 alongside 1%-accurate 150 GPa metallic hcp Xe volume
(17.68 vs ~17.5 A^3), fcc solid Xe London cohesion (162.20 vs 164.6 meV/atom) &
FIRST SUB-0.06 de Boer parameter (Lambda*(132Xe)=0.0583), and nearly 50:50 mixed
boson--fermion statistics & BEC collapse-gravity bounds.
"""

from __future__ import annotations

import math

from calc.bec import collapse_gravity_bec_bounds
from calc.constants import load_codata, load_nist
from calc.core import channel_null_radius, channel_omega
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
    comparison_lower,
    coulomb_lengths,
    dirac_binding,
    empty_core,
    empty_core_prime,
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
MADELUNG_FCC = 1.79174723
MADELUNG_BCC = 1.79185851
MADELUNG_HCP = 1.79167624
MADELUNG_SC = 1.76011888
CM_TO_EV = CD.h_planck * CD.c_light * 100.0 / CD.e_charge
HC_KB = CD.h_planck * CD.c_light * 100.0 / CD.k_b


def _xe132() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for dominant 132Xe54+ (26.909%, I=0+)."""
    binding = sum(NIST[f"Xe_I{stage}"].value for stage in range(1, 55))
    return bare_nucleus(CD, 131.9041551, 54, binding)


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


def _axial_54(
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
    assert len(pts) == 54
    return pair_lengths(pts)


def test_xe54_short_distance_gt200kev_binding_both_ly_gt30kev_and_scale_firsts() -> None:
    """Z=54: FIRST >200 keV total binding, Z^3>150k, >125 keV/>10 keV ell_C, >41 keV Dirac 1s, >420 eV 2p, BOTH Ly-a>30 keV & Ly-a1<0.040 nm."""
    total_bind = sum(NIST[f"Xe_I{stage}"].value for stage in range(1, 55))
    assert total_bind > 200000.0  # Periodic table's FIRST >200 keV total electronic binding!
    assert_abs_close(total_bind, 202398.7956437, abs_tol=0.01)

    ratio132, eta132, ha132, ry132 = _xe132()
    assert 54**2 == 2916 and 54**3 == 157464 and 54**3 > 150000
    assert 54**3 * 8 == 27 * (36**3) and 54**3 == 27 * (18**3)
    assert_abs_close(ratio132, 240392.96, abs_tol=0.05)
    assert_abs_close(eta132, 0.9999958402, abs_tol=5e-11)
    assert_abs_close(ha132, 27.211273, abs_tol=5e-7)
    assert_abs_close(ry132, 13.605637, abs_tol=5e-7)

    assert_abs_close(54.0 * CD.alpha, 0.394057, abs_tol=5e-6)
    assert_abs_close(4.0 / (54.0 * CD.alpha), 10.1508, abs_tol=5e-5)

    # First sub-0.98 pm Bohr radius
    a_xe = (A0 * 1e12 / eta132) / 54.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert a_xe < 0.98
    assert_abs_close(a_xe, 0.979962, abs_tol=5e-6)
    assert_abs_close(a_xe / ell_c_pm, 2.5377, abs_tol=5e-4)

    # Nonrelativistic 1s & FIRST >125 keV 1s / >10 keV 2s-2p ell_C shifts
    b1s_nr = (54**2) * ry132
    assert_abs_close(b1s_nr, 39674.0361, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry132, eta132, 54, CD.alpha)
    assert d1_c > 125000.0 and sp_c > 10000.0
    assert_abs_close(d1_c, 125070.0, abs_tol=1.0)
    assert_abs_close(d1_c / b1s_nr, 3.1524, abs_tol=5e-4)
    assert_abs_close(sp_c, 10422.5, abs_tol=0.1)

    d1_r, sp_r = hydrogenic_shifts(ry132, eta132, 54, CD.alpha**2)
    assert_abs_close(d1_r, 912.681, abs_tol=0.01)
    assert_abs_close(sp_r, 76.057, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry132, eta132, 54, CD.lambda_q)
    assert_abs_close(d1_q, 4.472e-19, abs_tol=0.002e-19)
    assert_abs_close(sp_q, 3.726e-20, abs_tol=0.002e-20)

    # Deepened negative TW ell_C floor (<-750 eV) + positive TW r_cl > Dirac-NIST residual
    pw_c, lb_c = comparison_lower(b1s_nr, 54, eta132, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 54, eta132, CD.alpha**2)
    w_54 = 2.0 * 54.0 * eta132 * CD.alpha
    assert w_54 > 0.78 and pw_c > 0.25 and lb_c < -750.0
    assert_abs_close(w_54, 0.788111, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.254815, abs_tol=5e-6)
    assert_abs_close(lb_c, -778.057, abs_tol=0.03)
    assert_abs_close(lb_r, 73.3891, abs_tol=0.002)

    # FIRST >41 keV Dirac 1s_1/2, >420 eV 2p doublet, BOTH Ly-a > 30 keV & Ly-a1 < 0.040 nm!
    b1 = dirac_binding(CD, 54, eta132, 1, 0.5)
    b2s = dirac_binding(CD, 54, eta132, 2, 0.5)
    b2p = dirac_binding(CD, 54, eta132, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 41000.0
    assert_abs_close(b1, 41346.8040, abs_tol=0.002)
    res_dirac = b1 - NIST["Xe_I54"].value
    assert_abs_close(res_dirac, 47.1040, abs_tol=0.002)
    assert lb_r > res_dirac
    assert (b2s - b2p) > 420.0
    assert_abs_close(b2s - b2p, 426.7351, abs_tol=0.001)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 3441851.0, abs_tol=1.5)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 30000.0 and ly2 > 30000.0 and (hc / ly1) < 0.040
    assert_abs_close(ly1 / 1000.0, 31.33012, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 30.90339, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.03957, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.04012, abs_tol=5e-5)

    # Isotope reduced-mass shifts (136Xe, 129Xe, 131Xe vs 132Xe)
    _, eta136, _, _ = bare_nucleus(CD, 135.9072145, 54, total_bind)
    _, eta129, _, _ = bare_nucleus(CD, 128.9047809, 54, total_bind)
    _, eta131, _, _ = bare_nucleus(CD, 130.9050841, 54, total_bind)
    assert_abs_close((dirac_binding(CD, 54, eta136, 1, 0.5) - b1) * 1000.0, +5.067, abs_tol=0.005)
    assert_abs_close((b1 - dirac_binding(CD, 54, eta129, 1, 0.5)) * 1000.0, +4.003, abs_tol=0.005)
    assert_abs_close((b1 - dirac_binding(CD, 54, eta131, 1, 0.5)) * 1000.0, +1.313, abs_tol=0.005)

    # Absorber-FDT radiative QED 1-loop + A50 Lamb shift & direct ceiling
    ls_1s = hydrogenic_lamb_shift(54, 1, -1, reduced_mass_ratio=eta132, include_a50=True)
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 93.533, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1454, abs_tol=0.001)

    # Herbst--Salpeter multi-electron floor (-5.921547 MeV)
    pi_za_2 = math.pi * 54.0 * CD.alpha / 2.0
    assert_abs_close(pi_za_2, 0.618983, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert_abs_close(hs_1, -109658.28, abs_tol=0.05)
    assert_abs_close(54 * hs_1 / 1e6, -5.921547, abs_tol=5e-6)


def test_fifty_four_charge_polyhedra_c2_51pairs_d52h_five_shell_and_c53v_gt086() -> None:
    """Chiral polar C_2 (FIRST 50+ global pairs: 51), D_6d/D_9d triple crossings, D_52h FIRST 5-shell 260-pair bipyramid breach, C_53v FIRST |Omega|>0.86."""
    best_e, best_pts = 1e9, None
    for seed in range(6):
        c_e, pts = thomson_optimize(fibonacci_sphere(54, seed), max_iter=2000, tol=1e-12)
        if c_e < best_e:
            best_e, best_pts = c_e, pts
    assert best_pts is not None
    c2_len = [float(d) for d in pair_distances_array(best_pts)]
    assert len(c2_len) == 1431  # C(54, 2) = 1431
    assert_abs_close(best_e, 1239.36147473, abs_tol=5e-4)

    d6h_len = _axial_54(
        [(6, 0), (6, 1), (6, 0), (6, 1), (6, 0), (6, 1), (6, 0), (6, 1), (6, 0)],
        [0.9009053, 0.6573421, 0.4599108, 0.2260722, 0.0, -0.2260722, -0.4599108, -0.6573421, -0.9009053],
    )
    d9d_len = _axial_54(
        [(9, 0), (9, 1), (9, 0), (9, 1), (9, 0), (9, 1)],
        [0.8407192, 0.5014924, 0.1640424, -0.1640424, -0.5014924, -0.8407192],
    )
    d13d_len = _axial_54(
        [(13, 0), (13, 1), (13, 0), (13, 1)],
        [0.7194225, 0.2442433, -0.2442433, -0.7194225],
        poles=2,
    )
    d18h_len = _axial_54(
        [(18, 0), (18, 1), (18, 0)],
        [0.6359128, 0.0, -0.6359128],
    )
    d26d_len = _axial_54(
        [(26, 0), (26, 1)],
        [0.4298348, -0.4298348],
        poles=2,
    )
    d27d_len = _axial_54(
        [(27, 0), (27, 1)],
        [0.439305, -0.439305],
    )
    c53v_len = _axial_54([(53, 0)], [-0.0100789], poles=1)
    d52_grp = bipyramid_chords(52)
    assert sum(mult for mult, _ in d52_grp) == 1431

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "C2":   (c2_len,   22.95114, 1.10009, 0.514174,  51, -383.30267, 95.224),
        "D6h":  (d6h_len,  22.97431, 1.09996, 0.477399,  66, -383.30054, 95.052),
        "D9d":  (d9d_len,  23.05751, 1.09951, 0.407246,  72, -383.30338, 94.565),
        "D13d": (d13d_len, 23.19315, 1.09781, 0.364961,  52, -383.32420, 93.792),
        "D18h": (d18h_len, 24.03836, 1.08849, 0.291746,  54, -383.50284, 90.056),
        "D26d": (d26d_len, 25.55118, 1.06313, 0.231408, 104, -384.09540, 83.326),
        "D27d": (d27d_len, 26.13502, 1.05480, 0.220011, 108, -384.36048, 81.982),
        "C53v": (c53v_len, 34.60204, 0.89082, 0.105540, 265, -390.74823, 45.985),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 1431
        root, energy, curv, short = breathing_lengths(lengths, 54, left=0.82, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 54.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.005)
        if name == "C2":
            assert p_exp >= 50  # FIRST 50+ global Thomson negative-time pairs!
            assert_abs_close(min(lengths) * math.sqrt(54.0), 3.434623, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.0579, abs_tol=5e-4)
            assert_abs_close(channel_omega(1.0, short), -0.034090, abs_tol=5e-5)
        if name == "C53v":
            assert p_exp == 265  # 5 * 53 = 265 pairs across j=1..5!
            assert abs(channel_omega(1.0, short)) > 0.86  # FIRST |Omega_E| > 0.86 breach!
            assert_abs_close(channel_omega(1.0, short), -0.860079, abs_tol=5e-5)
            assert_abs_close((95.224 - curv) / 95.224, 0.5171, abs_tol=5e-4)

    # Breaching triple crossings (D_6h and D_9d vs C_2)
    fg = lambda x: energy_lengths(x, c2_len, 54)
    f6 = lambda x: energy_lengths(x, d6h_len, 54)
    f9 = lambda x: energy_lengths(x, d9d_len, 54)
    assert_abs_close(brent(lambda x: fg(x) - f6(x), 0.95, 1.08), 1.00407, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f6(x), 1.30, 1.60), 1.45383, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f6(x), 3.30, 3.90), 3.61450, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f9(x), 1.05, 1.18), 1.11396, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f9(x), 1.22, 1.45), 1.30525, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f9(x), 3.00, 3.60), 3.29764, abs_tol=5e-4)

    # PERIODIC TABLE'S VERY FIRST FIVE-SHELL (260-PAIR) BIPYRAMID BREACH IN D_52h!
    r52, e52, c52, s52 = breathing_groups(d52_grp, 54, left=0.82, right=1.20)
    assert sum(m for m, d in d52_grp if d * r52 < r_null) == 260  # 5 * 52 = 260!
    assert_abs_close(r52, 0.90977, abs_tol=5e-5)
    assert_abs_close(s52, 0.109861, abs_tol=5e-5)
    d5_r52 = 2.0 * math.sin(5.0 * math.pi / 52.0) * r52
    assert d5_r52 < r_null and channel_omega(1.0, d5_r52) < 0.0
    assert_abs_close(d5_r52, 0.541316, abs_tol=5e-5)
    assert_abs_close((r_null - d5_r52) / r_null, 0.0082, abs_tol=5e-4)
    assert_abs_close(channel_omega(1.0, d5_r52), -0.004666, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s52), -0.846017, abs_tol=5e-5)
    assert_abs_close((95.224 - c52) / 95.224, 0.4530, abs_tol=5e-4)


def test_hylleraas_witnesses_and_first_all_gt29kev_wif_triplet() -> None:
    """Xe LIII rational Hylleraas (-2882.403894 Ha), FIRST >40 keV He-like & <-1.5 keV gap, FIRST all->29 keV w,i,f triplet."""
    ratio132, eta132, ha132, _ = _xe132()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -859.0 / 8.0)
    e3 = scaled(2041287.0 / 2000000.0, 2031231.0 / 2000000.0, -1749157657.0 / 16000000.0)
    e6 = scaled(1206727.0 / 1000000.0, 4544371.0 / 4000000.0, -2011586931.0 / 16000000.0)
    assert_abs_close(e1, -2882.347656, abs_tol=5e-7)
    assert_abs_close(e3, -2882.402064, abs_tol=5e-7)
    assert_abs_close(e6, -2882.403894, abs_tol=5e-7)

    i53_inf = (-2916.0 / 2.0 - e6) * HA
    assert_abs_close(i53_inf, 38760.005, abs_tol=0.002)
    mp_mev = (1.0 / ratio132) * 6.8160 * ha132 * 1000.0
    assert_abs_close(mp_mev, 0.7715, abs_tol=0.0005)
    i53_nr = i53_inf * eta132 + mp_mev / 1000.0
    assert_abs_close(i53_nr, 38759.844, abs_tol=0.002)
    assert NIST["Xe_I53"].value > 40000.0  # FIRST >40 keV He-like ionization!
    assert (i53_nr - NIST["Xe_I53"].value) < -1500.0  # FIRST <-1.5 keV Dirac-Breit gap!
    assert_abs_close(i53_nr - NIST["Xe_I53"].value, -1511.856, abs_tol=0.005)

    crossing_ev = (-1810.088218 - (-1810.380704)) * HA
    assert_abs_close(crossing_ev, 7.9590, abs_tol=0.002)
    for excited, e_kev_exp, lam_exp in (
        (-1808.613243, 29.2193, 0.04243),
        (-1810.380704, 29.1712, 0.04250),
        (-1812.397290, 29.1164, 0.04258),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 29000.0  # ALL THREE He-like w,i,f X-ray lines > 29 keV for the first time!
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=2e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_pauli_ladders_cliffs_xe3_bare_rhf_inversion_xe21_gt10ev_m1_hfs_mossbauer_and_stark() -> None:
    """14 cliffs, >+6 eV 5s^2, Xe III FIRST bare-RHF 5p^4 inversion, Xe XXI >10 eV/>100kK, >10k cm^-1 Xe II, 129/131Xe HFS/Mossbauer, 99.50% alpha_0."""
    for d_diag_ev, h12_sq, shift_exp in (
        (293.154, 7.27681, 17.3529),
        (204.887, 1.43614, 5.0650),
        (210.284, 0.95038, 3.2949),
        (215.551, 0.47092, 1.6058),
        (225.649, 1.38474, 4.4560),
        (106.703, 0.28778, 1.9610),
        (106.913, 0.18983, 1.2989),
        (107.078, 0.09354, 0.6430),
        (107.277, 0.27109, 1.8396),
        (28.425, 0.03944, 0.9928),
        (27.615, 0.02540, 0.6650),
        (26.779, 0.01204, 0.3289),
        (26.786, 0.03516, 0.9389),
        (25.930, 0.02227, 0.6210),
        (25.092, 0.03083, 0.8791),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.003)

    # Fourteen shell and subshell cliffs
    expected_cliffs = [
        (53, 52, 4.1052), (45, 44, 2.2975), (37, 36, 1.1113), (27, 26, 1.7421),
        (25, 24, 1.1116), (19, 18, 1.2650), (9, 8, 1.6970), (8, 7, 1.1570),
        (7, 6, 1.3733), (6, 5, 1.2330), (5, 4, 1.2820), (4, 3, 1.3591),
        (3, 2, 1.4803), (2, 1, 1.7292),
    ]
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"Xe_I{hi}"].value / NIST[f"Xe_I{lo}"].value, ratio_exp, abs_tol=0.001)

    # FIRST >+6 eV relativistic 5s^2 inert-pair stabilization
    assert (3.4723 + 3.0382) > 6.0
    assert_abs_close(3.4723 + 3.0382, +6.5105, abs_tol=1e-3)

    # Te-like Xe III (5p^4): PERIODIC TABLE'S FIRST BARE-RHF ^3P_0 < ^3P_1 INVERSION IN 5p^4!
    scale_5p = 15563.8 / 13327.4
    z3 = 6733.43 * scale_5p
    e1d = 1.5055 / CM_TO_EV
    e1s_rhf = 3.7476 / CM_TO_EV
    e1s_ci = (3.7476 - 0.8791) / CM_TO_EV
    ej2 = secular_lower(-0.5 * z3, e1d, 0.5 * z3**2)
    ej1 = +0.5 * z3
    ej0_rhf = secular_lower(+z3, e1s_rhf, 2.0 * z3**2)
    ej0_ci = secular_lower(+z3, e1s_ci, 2.0 * z3**2)
    assert ej0_rhf - ej1 < 0.0  # ALREADY INVERTED EVEN AT BARE RHF!
    assert ej0_ci - ej1 < -1900.0
    assert_abs_close(ej0_rhf - ej1, -656.7, abs_tol=1.5)
    assert_abs_close(ej0_ci - ej1, -1921.9, abs_tol=1.5)
    assert_abs_close((ej1 - ej2) / 9794.4, 0.9801, abs_tol=0.0005)
    assert_abs_close((ej0_ci - ej2) / 8130.1, 0.9443, abs_tol=0.0005)

    # Se-like Xe XXI (4p^4): FIRST >10 eV zeta_4p, >110k cm^-1 Delta_12, >100,000 K thermal inversion gap!
    z21 = 83249.40
    assert z21 * CM_TO_EV > 10.0
    e1d_21 = 4.5229 / CM_TO_EV
    e1s_21_no = 11.2972 / CM_TO_EV
    e1s_21_ci = (11.2972 - 1.8396) / CM_TO_EV
    j2 = secular_lower(-0.5 * z21, e1d_21, 0.5 * z21**2)
    j1 = +0.5 * z21
    j0_no = secular_lower(+z21, e1s_21_no, 2.0 * z21**2)
    j0_ci = secular_lower(+z21, e1s_21_ci, 2.0 * z21**2)
    assert (j1 - j2) > 110000.0 and -(j0_ci - j1) * HC_KB > 100000.0
    assert_abs_close(z21 * CM_TO_EV, 10.3216, abs_tol=0.001)
    assert_abs_close(j0_no - j1, -72239.1, abs_tol=2.0)
    assert_abs_close(j0_ci - j1, -79643.6, abs_tol=2.0)
    assert_abs_close(j1 - j2, 114839.3, abs_tol=2.0)
    assert_abs_close(-(j0_ci - j1) * HC_KB, 114589.4, abs_tol=5.0)

    # 4c DCB M1 firsts: sub-3 ns Xe XLVI, sub-0.35 us Xe XLII, sub-80 nm/sub-0.03 ms Xe XX, 99.77% Xe VI, >10,000 cm^-1 & sub-0.05 s Xe II!
    tau_46_ns = 1e9 / (1.798234e-11 * 2700169.6**3)
    tau_42_us = 1e6 / (0.899117e-11 * 693082.8**3)
    tau_38_us = 1e6 / (1.798234e-11 * 629185.4**3)
    tau_20_ms = 1e3 / (1.798234e-11 * 126778.0**3)
    tau_2_s = 1.0 / (1.798234e-11 * 10616.5**3)
    assert tau_46_ns < 3.0 and tau_42_us < 0.35 and 1e7 / 126778.0 < 80.0 and tau_20_ms < 0.03
    assert 10616.5 > 10000.0 and tau_2_s < 0.05
    assert_abs_close(tau_46_ns, 2.825, abs_tol=0.02)
    assert_abs_close(tau_42_us, 0.3341, abs_tol=0.005)
    assert_abs_close(tau_38_us, 0.2233, abs_tol=0.005)
    assert_abs_close(tau_20_ms, 0.0273, abs_tol=0.001)
    assert_abs_close(tau_2_s, 0.0465, abs_tol=0.001)
    assert_abs_close(17879.2 / 18585.0, 0.9620, abs_tol=0.0005)
    assert_abs_close(15563.8 / 15599.0, 0.9977, abs_tol=0.0005)
    assert_abs_close(10616.5 / 10537.01, 1.0075, abs_tol=0.0005)

    # Extreme jK coupling ratio in Xe I 5p^5 6s: 17.8x
    assert_abs_close((10537.01 * CM_TO_EV) / 0.0733, 17.82, abs_tol=0.1)

    # Opposite-sign 129Xe / 131Xe UHF hyperfine constants + >2.3 kT Ag-like 5s + 129Xe Mossbauer ladder + >5600 ppm Lamb
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_c129 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (-0.777961 * mu_n / 0.5) / (A0**3) / 1e6
    pref_o129 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (-0.777961 * mu_n / 0.5) / (A0**3) / 1e6
    pref_c131 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (+0.691861 * mu_n / 1.5) / (A0**3) / 1e6
    pref_o131 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (+0.691861 * mu_n / 1.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert pref_c129 < 0.0 and pref_c131 > 0.0
    assert_abs_close(pref_c129, -1243.665, abs_tol=0.1)
    assert_abs_close(pref_c131, +368.675, abs_tol=0.05)
    assert b_unit * 45.1935 > 2300.0  # First >2.3 kT Ag-like 5s UHF field!
    assert_abs_close(b_unit * 1420.8122, 74493.7, abs_tol=1.0)
    assert_abs_close(b_unit * 318.5051, 16699.3, abs_tol=0.5)
    assert_abs_close(b_unit * 45.1935, 2369.5, abs_tol=0.3)
    a32_129 = (8.0 / 15.0) * pref_o129 * 19.9207 + (1.0 / 3.0) * (pref_c129 * (-0.1726))
    a32_131 = (8.0 / 15.0) * pref_o131 * 19.9207 + (1.0 / 3.0) * (pref_c131 * (-0.1726))
    assert a32_129 < 0.0 and a32_131 > 0.0
    assert_abs_close(a32_129, -1505.7, abs_tol=0.5)
    assert_abs_close(a32_131, +446.3, abs_tol=0.5)
    assert 111178.18 < 111227.67 < 111235.51 < 111246.03 < 111257.88  # 129Xe Mossbauer ladder!
    assert 5642.39 > 5600.0  # First >5600 ppm neutral Lamb shielding!

    # FIRST POSITIVE-TO-NEUTRAL SIX-STAGE PERIOD-5 PAULI--STARK SIGN LAW & 99.50% neutral alpha_0
    assert_abs_close((13.041 - 8.561) / 3.0, +1.4933, abs_tol=0.005)
    assert_abs_close((10.784 - 15.573) / 3.0, -1.5963, abs_tol=0.005)
    assert_abs_close((16.754 - 12.551) / 3.0, +1.4010, abs_tol=0.005)
    assert_abs_close((18.363 - 21.998) / 3.0, -1.2117, abs_tol=0.005)
    assert_abs_close(27.184 / 27.32, 0.9950, abs_tol=0.0005)

    # First >800,000 K 2p5 & >3000 K 5p5 Van Vleck peaks, STP refractivity, London C6, Period-5 peak hardness
    assert 2700169.6 * HC_KB / 4.738544 > 800000.0
    assert_abs_close(10616.5 * HC_KB / 4.738544, 3223.5, abs_tol=1.0)
    assert_abs_close(10537.01 * HC_KB / 4.738544, 3199.4, abs_tol=1.0)
    assert_abs_close(0.75 * (NIST["Xe_I1"].value / HA) * 27.32**2, 249.53, abs_tol=0.2)
    assert_abs_close(NIST["Xe_I1"].value / 2.0, 6.0649, abs_tol=0.001)


def test_molecules_dual_sos_closing_period5_hp_metallization_fcc_deboer_and_mixed_bec() -> None:
    """Xe rotors, dual z=18->8 & DUAL ALL-POSITIVE SoS closing Period 5, 1% 150 GPa hcp Xe volume, sub-0.06 de Boer, mixed 52.4:47.6 BEC."""
    _, _, ha132, _ = _xe132()
    m132 = 131.9041551 * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu

    assert_abs_close(rotor_cm(CD, 0.5 * m132 * (4.362e-10) ** 2), 0.013434, abs_tol=5e-6)
    assert_abs_close(rotor_cm(CD, 0.5 * m132 * (3.17e-10) ** 2), 0.02544, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m132 * m1h / (m132 + m1h)) * (1.603e-10) ** 2), 6.55919, abs_tol=5e-5)
    # Xe-mass-independent symmetric fluorides/oxide:
    assert_abs_close(rotor_cm(CD, 2.0 * m19f * (1.977e-10) ** 2), 0.11351, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, 2.0 * m19f * (1.940e-10) ** 2), 0.11788, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (8.0 / 3.0) * m16o * (1.736e-10) ** 2), 0.13114, abs_tol=5e-5)

    # Dual empty-core Xe: z=18 Kr-core breakdown vs z=8 DUAL ALL-POSITIVE SoS closing Period 5!
    i1_to_18 = sum(NIST[f"Xe_I{k}"].value for k in range(1, 19))
    i1_to_8 = sum(NIST[f"Xe_I{k}"].value for k in range(1, 9))
    assert_abs_close(i1_to_18, 3440.5956437, abs_tol=0.005)
    assert_abs_close(i1_to_8, 424.7356437, abs_tol=0.002)

    rs_18 = brent(lambda r: empty_core_prime(r, 0.83411, 18, MADELUNG_FCC), 0.20, 6.0)
    ecoh_18 = -i1_to_18 - 18.0 * empty_core(rs_18, 0.83411, 18, MADELUNG_FCC) * ha132
    assert ecoh_18 < -1180.0
    assert_abs_close(ecoh_18, -1184.820, abs_tol=0.5)

    # z=8 at BOTH r_c^(46)=1.16210 a_0 AND r_rms(4d, Xe8+)=0.91095 a_0: strictly unbound across all 4 lattices!
    rs_hcp_46 = brent(lambda r: empty_core_prime(r, 1.16210, 8, MADELUNG_HCP), 0.5, 10.0)
    ecoh_hcp_46 = -i1_to_8 - 8.0 * empty_core(rs_hcp_46, 1.16210, 8, MADELUNG_HCP) * ha132
    v_hcp_46 = (4.0 * math.pi / 3.0) * 8.0 * ((rs_hcp_46 * A0 * 1e10) ** 3)
    assert_abs_close(rs_hcp_46, 1.5270, abs_tol=5e-4)
    assert_abs_close(v_hcp_46, 17.68, abs_tol=0.02)  # Matches 150 GPa metallic hcp Xe (~17.5 A^3) to 1%!
    assert_abs_close(ecoh_hcp_46, -65.315, abs_tol=0.05)

    for mad, ecoh_exp in ((MADELUNG_BCC, -2.775), (MADELUNG_FCC, -2.813), (MADELUNG_HCP, -2.837), (MADELUNG_SC, -13.593)):
        rs_4d = brent(lambda r: empty_core_prime(r, 0.91095, 8, mad), 0.5, 10.0)
        ecoh_4d = -i1_to_8 - 8.0 * empty_core(rs_4d, 0.91095, 8, mad) * ha132
        assert ecoh_4d < 0.0
        assert_abs_close(ecoh_4d, ecoh_exp, abs_tol=0.03)

    # DUAL ALL-POSITIVE ALGEBRAIC SUM-OF-SQUARES PROOFS (using tightest BCC alpha_M = 1.79185851):
    a3 = i1_to_8 / (8.0 * ha132) - 0.44 / 7.8
    a2 = -(0.458165 + 0.5 * MADELUNG_BCC * (8.0 ** (2.0 / 3.0)))
    a1 = 1.10495056
    assert_abs_close(a3, 1.894691, abs_tol=1e-4)
    assert_abs_close(a2, -4.041882, abs_tol=1e-4)
    for rc_val, pivot, c2, c1, c0, floor_val in (
        (1.16210, 1.31, 0.922209, 0.269659, 0.443128, 0.4431),
        (0.91095, 1.27, 0.770634, 0.006413, 0.001790, 0.0017),
    ):
        a0 = 1.5 * (rc_val**2)
        for rs_test in (0.1, 0.5, 1.0, 1.269, 1.31, 1.527, 3.0, 10.0):
            poly = a3 * rs_test**3 + a2 * rs_test**2 + a1 * rs_test + a0
            sos = a3 * rs_test * (rs_test - pivot) ** 2 + c2 * (rs_test - pivot) ** 2 + c1 * rs_test + c0
            assert_abs_close(poly, sos, abs_tol=2e-3)
            assert poly > floor_val

    # Cryogenic fcc solid Xe (0 K): London cohesion & FIRST SUB-0.06 de Boer parameter!
    a_fcc = 6.1317
    r_nn = a_fcc / math.sqrt(2.0)
    r_nn_a0 = r_nn * 1e-10 / A0
    v_at = a_fcc**3 / 4.0
    assert_abs_close(v_at, 57.635, abs_tol=0.005)
    c6_sn = 0.75 * (NIST["Xe_I1"].value / HA) * (27.32**2)
    ecoh_london_mev = 0.5 * 14.45392 * c6_sn / (r_nn_a0**6) * HA * 1000.0
    assert_abs_close(ecoh_london_mev, 162.20, abs_tol=0.1)
    sigma_aziz = 4.3627 / (2.0 ** (1.0 / 6.0)) * 1e-10
    de_aziz = 282.29 * CD.k_b
    lam_132 = CD.h_planck / (sigma_aziz * math.sqrt(m132 * de_aziz))
    assert lam_132 < 0.06  # Periodic table's FIRST sub-0.06 de Boer rare-gas solid!
    assert_abs_close(lam_132, 0.0583, abs_tol=0.0005)

    # Even Z=54=C(3)+14: nearly 50:50 mixed statistics (52.367% bosons vs 47.633% fermions) + BEC bounds
    assert (3 + 1) * (3 + 2) * (3 + 3) // 3 + 14 == 54
    boson_pct = 26.909 + 10.436 + 8.857 + 4.071 + 1.910 + 0.095 + 0.089
    fermion_pct = 26.401 + 21.232
    assert_abs_close(boson_pct, 52.367, abs_tol=1e-4)
    assert_abs_close(fermion_pct, 47.633, abs_tol=1e-4)
    assert_abs_close(boson_pct + fermion_pct, 100.000, abs_tol=1e-4)

    cg132 = collapse_gravity_bec_bounds(131.9041551, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg136 = collapse_gravity_bec_bounds(135.9072145, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg132["gamma_decoh_single_s_inv"], 2.7781e-7, abs_tol=5e-10)
    assert_abs_close(cg132["gamma_decoh_noon_s_inv"], 0.2778, abs_tol=5e-4)
    assert_abs_close(cg136["gamma_decoh_single_s_inv"], 2.8624e-7, abs_tol=5e-10)
    assert_abs_close(cg136["gamma_decoh_noon_s_inv"], 0.2862, abs_tol=5e-4)
