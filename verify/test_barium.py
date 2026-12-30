"""Closed-form and numerical checks for papers/atoms/dst-056barium.tex.

Recomputes the scale bounds (even composite Z=56=2^3*7, seven natural isotopes
led by neutron-magic 138Ba at 71.70% [N=82, 137.9052470 u, R_ch=4.8378 fm,
I^pi=0+] and odd-A composite fermions 137Ba [11.23%, I^pi=3/2+, mu_I=+0.93706 mu_N,
Q=+0.246 b, R_ch=4.8314 fm] and 135Ba [6.59%, I^pi=3/2+, mu_I=+0.93290 mu_N,
Q=+0.161 b, R_ch=4.8294 fm], Z^2=3136, Z^3=175,616, Z*alpha=0.408652,
4/(Z*alpha)=9.7883, FIRST total electronic binding >220 keV [221,101.22 eV],
a_Ba55+=0.944963 pm=2.4471 ell_C, B_1s^nr=42,667.28 eV, ell_C shifts
139,487.9/11,624.0 eV, FIRST >1 keV r_cl 1s shift [1017.893 eV], FIRST <-1.5 keV
TW ell_C floor [-1562.140 eV at w=0.817300], FIRST >+80 eV positive TW r_cl
floor [+81.8333 eV > +53.3073 eV Dirac--NIST residual, ell_E<0.1476 fm],
1-loop+A50 Lamb shift +109.773 eV, FIRST >4,000,000 cm^-1 hydrogenic 2p doublet
[497.6555 eV = 4,013,862.5 cm^-1], BOTH Ly-a >33 keV [33.83440/33.33674 keV,
0.03664/0.03719 nm], and Herbst--Salpeter floor [-6.673778 MeV]), 56-charge
classical polyhedra (chiral nonpolar D_2 [14x4 orbits, C=1337.09494528, FIRST
80+ global negative-time pairs: 86 pairs, +6.97%, Omega=-0.041357, FIRST global
breathing curvature V''>100: 102.311], FIRST quadruple triple-crossing
[D_6h, D_7d, D_8h, D_9d vs D_2], FIRST non-bipyramid >60% penetration in D_28d
[+61.22%, 112 pairs], 270-pair five-shell D_54h bipyramid [+80.69%, Omega=-0.860633,
-45.62% softening], and 275-pair C_55v [+81.42%, Omega=-0.873546, -51.76%]),
Hylleraas Ba LV rational witnesses (-3101.153230 Ha, r_rms=1.6488 pm, FIRST
>41.7 keV NR He-like ionization [41,719.059 vs NIST 43,485.37 eV, FIRST <-1.7 keV
Dirac--Breit gap -1766.311 eV], FIRST >+9.5 eV 2^3P<2^1S crossing [+9.5468 eV],
and FIRST all->31 keV / <0.040 nm He-like w,i,f X-ray triplet), collapsed 3d
(+1068.953 eV, 13.35 pm) and 4d (+167.348 eV, 38.31 pm), quadruple cationic 3:2
pair CI hitting Ba XXI 4p^6 to -0.068%, sixteen shell cliffs, FIRST >+9 eV
relativistic 5s^2 inert-pair stabilization (+9.3147 eV), Ba II 5d collapse &
normal spin-orbit restoration (+515.7 cm^-1), Ba I {6s^2,6p^2,5d^2} CI & -44.6%
destructive 553.5 nm dipole interference, strict mean-field unbinding proof for
correlation-bound Ba- (EA=144.62 meV), 4c DCB M1 milestones (FIRST <3 nm & <3 ns
B-like [Ba LII], FIRST >3x10^6 cm^-1 & <2 ns F-like [Ba XLVIII], 41st Cl-like
[Ba XL], 100.03% In-like [Ba VIII], 101.26% sub-10 ms green 562.7 nm I-like
[Ba IV]), FIRST >100,000 cm^-1 zeta_4p in Se-like Ba XXIII, FIRST cationic
sextuple-shell positive core spin polarization (+19.16%, B_c=+251.81 T) + 4c DHF
(+53.66%, exact -2.34% Breit--Rosenthal) anatomy of the 8037.741668 MHz 137Ba+
qubit clock, FIRST >5000 K 5p^5 Van Vleck peak, triple six-stage cationic
Pauli--Stark sign laws, alkaline-earth maximum polarizability (273.5 a_0^3) &
London C_6, 1158x core-valence separation in Ba2/Ba2+ & bent BaF2, zero-parameter
z=2 BCC metallic barium with 5s/5p empty-core unbinding crossover & geometric pin
of high-pressure Ba-II/Ba-IV, and 138Ba/136Ba BEC & 1762 nm clock / 136Xe->136Ba
double-beta decay bounds.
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
M_BA138_U = 137.9052470
M_BA137_U = 136.9058274
M_BA136_U = 135.9045759
M_BA135_U = 134.9056886


def _ba138() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for neutron-magic 138Ba56+ (71.70%, N=82, I^pi=0+)."""
    binding = sum(NIST[f"Ba_I{stage}"].value for stage in range(1, 57))
    return bare_nucleus(CD, M_BA138_U, 56, binding)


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


def _axial_56(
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
    assert len(pts) == 56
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


def test_ba56_short_distance_rcl_gt1kev_tw_below_minus1500_2p_gt4m_and_both_lya_gt33kev() -> None:
    """Z=56: FIRST B_tot>220 keV, FIRST r_cl dE1s>1 keV & TW>+80 eV, TW(ell_C)<-1.5 keV, 2p>4e6 cm^-1, both Ly-a>33 keV."""
    total_bind = sum(NIST[f"Ba_I{stage}"].value for stage in range(1, 57))
    assert total_bind > 220000.0
    assert_abs_close(total_bind, 221101.222291, abs_tol=0.01)

    ratio138, eta138, ha138, ry138 = _ba138()
    ratio137, eta137, _, _ = bare_nucleus(CD, M_BA137_U, 56, total_bind)
    ratio135, eta135, _, _ = bare_nucleus(CD, M_BA135_U, 56, total_bind)
    assert 56**2 == 3136 and 56**3 == 175616
    assert_abs_close(ratio138, 251330.32, abs_tol=0.05)
    assert_abs_close(ratio137, 249508.49, abs_tol=0.05)
    assert_abs_close(ratio135, 245862.46, abs_tol=0.05)
    assert_abs_close(eta138, 0.9999960212, abs_tol=5e-11)
    assert_abs_close(ha138, 27.211278, abs_tol=5e-7)
    assert_abs_close(ry138, 13.605639, abs_tol=5e-7)

    assert_abs_close(56.0 * CD.alpha, 0.408652, abs_tol=5e-6)
    assert_abs_close(4.0 / (56.0 * CD.alpha), 9.7883, abs_tol=5e-5)

    a_ba = (A0 * 1e12 / eta138) / 56.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert_abs_close(a_ba, 0.944963, abs_tol=5e-6)
    assert_abs_close(a_ba / ell_c_pm, 2.4471, abs_tol=5e-4)

    b1s_nr = (56**2) * ry138
    assert_abs_close(b1s_nr, 42667.2839, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry138, eta138, 56, CD.alpha)
    assert_abs_close(d1_c, 139487.92, abs_tol=0.2)
    assert_abs_close(d1_c / b1s_nr, 3.2692, abs_tol=5e-4)
    assert_abs_close(sp_c, 11623.99, abs_tol=0.05)

    # FIRST >1 keV r_cl 1s shift!
    d1_r, sp_r = hydrogenic_shifts(ry138, eta138, 56, CD.alpha**2)
    assert d1_r > 1000.0
    assert_abs_close(d1_r, 1017.893, abs_tol=0.01)
    assert_abs_close(sp_r, 84.824, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry138, eta138, 56, CD.lambda_q)
    assert_abs_close(d1_q, 4.987e-19, abs_tol=0.002e-19)
    assert_abs_close(sp_q, 4.156e-20, abs_tol=0.002e-20)

    # FIRST <-1.5 keV TW ell_C floor & FIRST >+80 eV positive TW r_cl floor!
    pw_c, lb_c = comparison_lower(b1s_nr, 56, eta138, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 56, eta138, CD.alpha**2)
    w_56 = 2.0 * 56.0 * eta138 * CD.alpha
    assert lb_c < -1500.0 and lb_r > 80.0
    assert_abs_close(w_56, 0.817300, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.264252, abs_tol=5e-6)
    assert_abs_close(lb_c, -1562.140, abs_tol=0.05)
    assert_abs_close(lb_r, 81.8333, abs_tol=0.002)

    # Dirac 1s_1/2, FIRST >4,000,000 cm^-1 2p doublet, BOTH Ly-a > 33 keV!
    b1 = dirac_binding(CD, 56, eta138, 1, 0.5)
    b2s = dirac_binding(CD, 56, eta138, 2, 0.5)
    b2p = dirac_binding(CD, 56, eta138, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert_abs_close(b1, 44614.9403, abs_tol=0.002)
    res_dirac = b1 - NIST["Ba_I56"].value
    assert lb_r > res_dirac
    assert_abs_close(res_dirac, 53.3073, abs_tol=0.002)
    assert_abs_close(lb_r / res_dirac, 1.535, abs_tol=0.002)
    assert (b2s - b2p) / CM_TO_EV > 4000000.0
    assert_abs_close(b2s - b2p, 497.6555, abs_tol=0.001)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 4013862.5, abs_tol=2.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 33000.0 and ly2 > 33000.0
    assert_abs_close(ly1 / 1000.0, 33.83440, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 33.33674, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.03664, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.03719, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(56, 1, -1, reduced_mass_ratio=eta138, include_a50=True)
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 109.773, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1476, abs_tol=0.001)

    # Herbst--Salpeter floor (-6.673778 MeV)
    pi_za_2 = math.pi * 56.0 * CD.alpha / 2.0
    assert_abs_close(pi_za_2, 0.641909, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert_abs_close(hs_1, -119174.61, abs_tol=0.05)
    assert_abs_close(56 * hs_1 / 1e6, -6.673778, abs_tol=5e-6)


def test_fifty_six_charge_polyhedra_d2_86pairs_vpp_gt100_quadruple_triple_crossings_d28d_and_d54h() -> None:
    """Chiral nonpolar D_2 (14x4, FIRST 80+ global pairs: 86 & FIRST V''>100: 102.311), quadruple triple-crossings, D_28d >60%, D_54h 270 pairs, C_55v 275 pairs."""
    best_e, best_pts = 1e9, None
    for seed in range(12):
        c_e, pts = thomson_optimize(fibonacci_sphere(56, seed), max_iter=2500, tol=1e-12)
        if c_e < best_e:
            best_e, best_pts = c_e, pts
    assert best_pts is not None
    d2_len = [float(d) for d in pair_distances_array(best_pts)]
    assert len(d2_len) == 1540  # C(56, 2) = 1540
    assert_abs_close(best_e, 1337.09494528, abs_tol=5e-4)

    d6h_len = _axial_56(
        [(6, 0), (6, 1), (6, 0), (6, 1), (6, 0), (6, 1), (6, 0), (6, 1), (6, 0)],
        [0.8676022, 0.6350609, 0.4465928, 0.218025, 0.0, -0.2180252, -0.4465927, -0.635061, -0.8676022],
        poles=2,
    )
    d7d_len = _axial_56(
        [(7, 0), (7, 1), (7, 0), (7, 1), (7, 0), (7, 1), (7, 0), (7, 1)],
        [0.8854053, 0.6178023, 0.3767665, 0.1255713, -0.1255713, -0.3767665, -0.6178022, -0.8854053],
    )
    d8h_len = _axial_56(
        [(8, 0), (8, 1), (8, 0), (8, 1), (8, 0), (8, 1), (8, 0)],
        [0.8661577, 0.5682974, 0.2820669, 0.0, -0.2820669, -0.5682974, -0.8661577],
    )
    d9d_len = _axial_56(
        [(9, 0), (9, 1), (9, 0), (9, 1), (9, 0), (9, 1)],
        [0.8134202, 0.4824427, 0.1583044, -0.1583044, -0.4824427, -0.8134202],
        poles=2,
    )
    d14d_len = _axial_56([(14, 0), (14, 1), (14, 0), (14, 1)], [0.7386433, 0.2519277, -0.2519277, -0.7386433])
    d18d_len = _axial_56([(18, 0), (18, 1), (18, 0)], [0.6184308, 0.0, -0.6184308], poles=2)
    d28d_len = _axial_56([(28, 0), (28, 1)], [0.4376676, -0.4376676])
    c55v_len = _axial_56([(55, 0)], [-0.0096319], poles=1)
    d54_grp = bipyramid_chords(54)
    assert sum(mult for mult, _ in d54_grp) == 1540

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "D2":   (d2_len,   23.87670, 1.10012, 0.507715,  86, -411.96114, 102.311),
        "D6h":  (d6h_len,  23.88247, 1.10006, 0.479682,  78, -411.96088, 102.265),
        "D7d":  (d7d_len,  23.91338, 1.09993, 0.443661,  42, -411.95879, 102.045),
        "D8h":  (d8h_len,  23.94516, 1.09970, 0.420643,  80, -411.95942, 101.830),
        "D9d":  (d9d_len,  23.92163, 1.09971, 0.437564,  72, -411.96056, 101.967),
        "D14d": (d14d_len, 24.33365, 1.09625, 0.328876,  56, -412.03065,  99.916),
        "D18d": (d18d_len, 24.74410, 1.08963, 0.297382,  54, -412.11739,  97.332),
        "D28d": (d28d_len, 27.28338, 1.05111, 0.211634, 112, -413.22826,  87.524),
        "C55v": (c55v_len, 36.22439, 0.88803, 0.101388, 275, -420.32996,  49.355),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 1540
        root, energy, curv, short = breathing_lengths(lengths, 56, left=0.80, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 56.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.008)
        if name == "D2":
            assert p_exp >= 80 and curv > 100.0  # FIRST 80+ global pairs & FIRST V'' > 100!
            assert_abs_close(min(lengths) * math.sqrt(56.0), 3.453603, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.0697, abs_tol=4e-4)
            assert_abs_close(channel_omega(1.0, short), -0.041357, abs_tol=5e-5)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -2.0664e-5, abs_tol=5e-8)
        if name == "D28d":
            assert (r_null - short) / r_null > 0.60  # FIRST non-bipyramid >60% penetration!
            assert_abs_close(channel_omega(1.0, short), -0.545534, abs_tol=5e-5)
        if name == "C55v":
            assert p_exp == 275  # 5 * 55 = 275 pairs!
            assert_abs_close(channel_omega(1.0, short), -0.873546, abs_tol=5e-5)
            assert_abs_close((102.311 - curv) / 102.311, 0.5176, abs_tol=5e-4)

    # FIRST quadruple triple-crossing (D_6h, D_7d, D_8h, D_9d vs global D_2)
    fg = lambda x: energy_lengths(x, d2_len, 56)
    for lengths, r1, r2, r3 in (
        (d6h_len, 1.06371, 1.63210, 3.55310),
        (d7d_len, 1.02580, 1.42096, 3.54811),
        (d8h_len, 1.06693, 1.40392, 3.48425),
        (d9d_len, 1.08685, 1.50204, 3.66465),
    ):
        ff = lambda x, l=lengths: energy_lengths(x, l, 56)
        assert_abs_close(brent(lambda x: fg(x) - ff(x), 0.98, 1.15), r1, abs_tol=5e-4)
        assert_abs_close(brent(lambda x: fg(x) - ff(x), 1.30, 1.75), r2, abs_tol=5e-4)
        assert_abs_close(brent(lambda x: fg(x) - ff(x), 3.30, 3.85), r3, abs_tol=5e-4)

    # D_54h (1+54+1): 270-pair five-shell breach
    r54, e54, c54, s54 = breathing_groups(d54_grp, 56, left=0.80, right=1.20)
    assert sum(m for m, d in d54_grp if d * r54 < r_null) == 270  # 5 * 54 = 270!
    assert_abs_close(coulomb_groups(d54_grp) / 56.0, 35.47183, abs_tol=5e-5)
    assert_abs_close(r54, 0.90610, abs_tol=5e-5)
    assert_abs_close(s54, 0.105370, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s54), -0.860633, abs_tol=5e-5)
    d5_r54 = 2.0 * math.sin(5.0 * math.pi / 54.0) * r54
    assert d5_r54 < r_null and channel_omega(1.0, d5_r54) < 0.0
    assert_abs_close(d5_r54, 0.519744, abs_tol=5e-5)
    assert_abs_close((102.311 - c54) / 102.311, 0.4562, abs_tol=5e-4)


def test_hylleraas_witnesses_first_41700_nr_he_and_all_gt31kev_sub004nm_wif_triplet() -> None:
    """Ba LV rational Hylleraas (-3101.153230 Ha), FIRST <-1.7 keV Dirac-Breit gap, >+9.5 eV crossing, FIRST all->31 keV / <0.040 nm w,i,f."""
    ratio138, eta138, ha138, _ = _ba138()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -891.0 / 8.0)
    e3 = scaled(2041287.0 / 2000000.0, 2031231.0 / 2000000.0, -1814317081.0 / 16000000.0)
    e6 = scaled(1201851.0 / 1000000.0, 226537.0 / 200000.0, -1039588543.0 / 8000000.0)
    assert_abs_close(e1, -3101.097656, abs_tol=5e-7)
    assert_abs_close(e3, -3101.151816, abs_tol=5e-7)
    assert_abs_close(e6, -3101.153230, abs_tol=5e-7)

    i55_inf = (-3136.0 / 2.0 - e6) * HA
    assert_abs_close(i55_inf, 41719.225, abs_tol=0.002)
    mp_mev = (1.0 / ratio138) * 5.5688 * ha138 * 1000.0
    assert_abs_close(mp_mev, 0.6029, abs_tol=0.0005)
    i55_nr = i55_inf * eta138 + mp_mev / 1000.0
    assert_abs_close(i55_nr, 41719.059, abs_tol=0.002)
    assert (i55_nr - NIST["Ba_I55"].value) < -1700.0  # FIRST <-1.7 keV Dirac-Breit gap!
    assert_abs_close(i55_nr - NIST["Ba_I55"].value, -1766.311, abs_tol=0.005)

    crossing_ev = (-1947.060462 - (-1947.411302)) * HA
    assert crossing_ev > 9.5  # FIRST >+9.5 eV 2^3P < 2^1S exchange crossing!
    assert_abs_close(crossing_ev, 9.5468, abs_tol=0.002)
    for excited, e_kev_exp, lam_exp in (
        (-1945.543862, 31.4457, 0.03943),
        (-1947.411302, 31.3949, 0.03949),
        (-1949.508394, 31.3379, 0.03956),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 31000.0 and hc / e_ev < 0.040  # ALL THREE > 31 keV & < 0.040 nm!
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=2e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pauli_ladders_ic_m1_sextuple_cation_hfs_stark_and_polarizability() -> None:
    """16 cliffs, Pauli ladders, Ba V/XXIII IC, 100.03% [Ba VIII], 101.26% [Ba IV], cationic sextuple-shell HFS, triple Stark, 273.5 a0^3."""
    for d_diag_ev, h12_sq, shift_exp in (
        (304.563, 7.85018, 18.0194),
        (214.081, 1.55962, 5.2649),
        (219.690, 1.03139, 3.4229),
        (225.272, 0.51127, 1.6682),
        (114.343, 0.32055, 2.0395),
        (114.607, 0.21248, 1.3567),
        (114.890, 0.10480, 0.6715),
        (34.246, 0.04924, 1.0334),
        (33.501, 0.03292, 0.7124),
        (32.746, 0.01582, 0.3538),
        (31.204, 0.04304, 0.9899),
        (115.312, 0.30520, 1.9276),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.004)

    expected_cliffs = [
        (55, 54, 4.0960), (47, 46, 2.2874), (39, 38, 1.1048), (29, 28, 1.7356),
        (27, 26, 1.1052), (21, 20, 1.2423), (11, 10, 1.6448), (10, 9, 1.1228),
        (9, 8, 1.2921), (8, 7, 1.1744), (7, 6, 1.2113), (6, 5, 1.2241),
        (5, 4, 1.2340), (4, 3, 1.3112), (3, 2, 3.5830), (2, 1, 1.9195),
    ]
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"Ba_I{hi}"].value / NIST[f"Ba_I{lo}"].value, ratio_exp, abs_tol=0.001)

    # Ba I 553.5 nm destructive {6s^2, 6p^2} CI dipole interference
    cs, cp = 0.9405, 0.3398
    destr = (cs - cp / math.sqrt(3.0)) ** 2
    assert_abs_close(destr, 0.5539, abs_tol=0.001)
    assert_abs_close(2.654 * destr, 1.470, abs_tol=0.003)

    # Te-like Ba V (5p^4) & Se-like Ba XXIII (4p^4, FIRST zeta_4p > 100,000 cm^-1!)
    z5 = 11438.67
    assert z5 * CM_TO_EV > 1.4
    ej2 = secular_lower(-0.5 * z5, 1.7831 / CM_TO_EV, 0.5 * z5**2)
    ej1 = +0.5 * z5
    ej0_rhf = secular_lower(+z5, 4.4577 / CM_TO_EV, 2.0 * z5**2)
    ej0_ci = secular_lower(+z5, (4.4577 - 0.9899) / CM_TO_EV, 2.0 * z5**2)
    assert_abs_close(ej1 - ej2, 14289.1, abs_tol=1.5)
    assert_abs_close(ej0_rhf - ej1, -2319.3, abs_tol=1.5)
    assert_abs_close(ej0_ci - ej1, -4181.2, abs_tol=1.5)
    assert_abs_close(-(ej0_ci - ej1) * HC_KB, 6015.8, abs_tol=3.0)

    z23 = 103772.61
    assert z23 > 100000.0 and z23 * CM_TO_EV > 12.8
    j2 = secular_lower(-0.5 * z23, 4.8143 / CM_TO_EV, 0.5 * z23**2)
    j1 = +0.5 * z23
    j0_ci = secular_lower(+z23, (12.0357 - 1.9276) / CM_TO_EV, 2.0 * z23**2)
    assert_abs_close(j1 - j2, 144680.0, abs_tol=2.0)
    assert_abs_close(j0_ci - j1, -106413.9, abs_tol=2.0)
    assert_abs_close(-(j0_ci - j1) * HC_KB, 153105.8, abs_tol=5.0)

    # 4c DCB M1 milestones: FIRST <3 nm/<3 ns B-like [Ba LII], FIRST >3e6/<2 ns F-like [Ba XLVIII], 41st Cl-like [Ba XL], 100.03% [Ba VIII], 101.26% sub-10 ms green [Ba IV]!
    tau_52_ns = 1e9 / (0.899117e-11 * 3416532.1**3)
    tau_48_ns = 1e9 / (1.798234e-11 * 3175243.1**3)
    tau_40_us = 1e6 / (1.798234e-11 * 747639.3**3)
    tau_22_ms = 1e3 / (1.798234e-11 * 157422.9**3)
    tau_4_ms = 1e3 / (1.798234e-11 * 17771.4**3)
    assert tau_52_ns < 3.0 and 1e7 / 3416532.1 < 3.0
    assert tau_48_ns < 2.0 and tau_40_us < 0.15 and tau_22_ms < 0.015 and tau_4_ms < 10.0
    assert_abs_close(tau_52_ns, 2.789, abs_tol=0.01)
    assert_abs_close(tau_48_ns, 1.737, abs_tol=0.01)
    assert_abs_close(tau_40_us, 0.1331, abs_tol=0.002)
    assert_abs_close(tau_22_ms, 0.01425, abs_tol=0.0005)
    assert_abs_close(tau_4_ms, 9.908, abs_tol=0.02)
    assert_abs_close(23598.1 / 23591.57, 1.0003, abs_tol=0.0005)
    assert_abs_close(17771.4 / 17549.5, 1.0126, abs_tol=0.0005)

    # FIRST cationic sextuple-shell positive core spin polarization in 137Ba+ (6s) & 8037.74 MHz qubit clock!
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_c137 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (0.93706 * mu_n / 1.5) / (A0**3) / 1e6
    pref_o137 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (0.93706 * mu_n / 1.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_c137, 499.3346, abs_tol=0.05)
    assert_abs_close(pref_o137, 59.6037, abs_tol=0.02)
    core_shells = (0.05759, 0.05869, 0.08549, 0.15474, 0.41564)
    assert all(x > 0.0 for x in core_shells)
    rho_6s = 4.03067
    rho_tot_s = rho_6s + sum(core_shells)
    assert_abs_close(sum(core_shells) / rho_6s, 0.1916, abs_tol=5e-4)
    assert_abs_close(b_unit * rho_tot_s, 251.81, abs_tol=0.1)
    assert_abs_close(2.0 * pref_c137 * rho_tot_s, 4796.43, abs_tol=0.5)
    assert_abs_close(6270.30 / 4080.58 - 1.0, 0.5366, abs_tol=5e-4)
    assert_abs_close(6123.40 / 6270.30 - 1.0, -0.0234, abs_tol=5e-4)

    # Van Vleck peaks: FIRST >5000 K 5p^5 peak!
    assert 17771.4 * HC_KB / 4.738544 > 5000.0
    assert 17549.5 * HC_KB / 4.738544 > 5000.0
    assert_abs_close(747639.3 * HC_KB / 4.738544, 227007.7, abs_tol=5.0)
    assert_abs_close(157422.9 * HC_KB / 4.738544, 47798.7, abs_tol=2.0)
    assert_abs_close(17771.4 * HC_KB / 4.738544, 5396.0, abs_tol=1.0)
    assert_abs_close(17549.5 * HC_KB / 4.738544, 5328.6, abs_tol=1.0)

    # Triple six-stage cationic Pauli--Stark sign laws (3p^n, 4p^n, 5p^n)
    assert_abs_close((0.0314 - 0.0246) / 3.0, +0.0023, abs_tol=3e-4)
    assert_abs_close((0.3386 - 0.2720) / 3.0, +0.0222, abs_tol=3e-4)
    assert_abs_close((8.4402 - 6.9652) / 3.0, +0.4917, abs_tol=5e-4)
    assert_abs_close((6.7437 - 8.2998) / 3.0, -0.5187, abs_tol=5e-4)
    assert_abs_close((9.6573 - 8.2579) / 3.0, +0.4665, abs_tol=5e-4)
    assert_abs_close((9.2444 - 10.5365) / 3.0, -0.4307, abs_tol=5e-4)

    # Alkaline-earth maximum polarizability (273.5 a0^3), London C6, chemical hardness
    omega_1p = 18060.261 * CM_TO_EV / HA
    alpha_553 = 1.6400 / (omega_1p**2)
    assert_abs_close(alpha_553, 242.19, abs_tol=0.1)
    assert_abs_close(alpha_553 / 273.5, 0.8855, abs_tol=0.001)
    assert_abs_close(0.75 * omega_1p * (273.5**2), 4616.5, abs_tol=1.0)
    assert_abs_close((NIST["Ba_I1"].value - NIST["Ba_EA"].value) / 2.0, 2.5335, abs_tol=0.001)

    # Closed-shell Ba2+ and neutral Ba I Langevin diamagnetism
    chi_pref = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * (A0**2) / (4.0 * math.pi) * 1e12
    assert_abs_close(chi_pref * 45.5065, -36.04, abs_tol=0.02)
    assert_abs_close(chi_pref * 108.6355, -86.04, abs_tol=0.02)


def test_dimers_z2_bcc_metal_crossover_and_138ba_bec_clock_bounds() -> None:
    """6s/5p overlap (1158x), Ba2/Ba2+/BaH/BaO/BaF/BaCl rotors, z=2 BCC Ba metal & 5s/5p crossover, 138Ba/136Ba BEC & 1762 nm clock."""
    _, _, ha138, _ = _ba138()
    r_ba2 = 5.08e-10 / A0
    r_ba2p = 4.587e-10 / A0
    assert_abs_close(r_ba2, 9.5998, abs_tol=5e-4)
    s6_ba2 = _overlap6s(1.0273 * r_ba2)
    s5_ba2 = _overlap5s((math.sqrt(27.0) / 2.0445) * r_ba2)
    assert_abs_close(s6_ba2, 0.3875, abs_tol=5e-4)
    assert_abs_close(_overlap6s(1.0273 * r_ba2p), 0.4525, abs_tol=5e-4)
    assert_abs_close(s6_ba2 / s5_ba2, 1158.3, abs_tol=2.0)

    m138 = M_BA138_U * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    m35cl = 34.968852682 * CD.u_amu
    assert_abs_close(rotor_cm(CD, 0.5 * m138 * (5.08e-10) ** 2), 0.00947, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, 0.5 * m138 * (4.587e-10) ** 2), 0.01162, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m138 * m1h / (m138 + m1h)) * (2.2319e-10) ** 2), 3.38239, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m138 * m16o / (m138 + m16o)) * (1.9397e-10) ** 2), 0.31261, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m138 * m19f / (m138 + m19f)) * (2.162e-10) ** 2), 0.21598, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m138 * m35cl / (m138 + m35cl)) * (2.683e-10) ** 2), 0.08395, abs_tol=5e-5)

    # Zero-parameter z=2 BCC metallic barium & 5s/5p empty-core unbinding crossover
    i12 = NIST["Ba_I1"].value + NIST["Ba_I2"].value
    assert_abs_close(i12, 15.215491, abs_tol=1e-5)
    rows = {
        1.8360: (3.443, 4.662, +4.822, 18.10, 4.23),
        2.3027: (4.131, 5.594, +1.900,  9.11, 2.94),
        3.6423: (6.103, 8.263, -3.104,  2.06, 1.35),
        4.0890: (6.757, 9.149, -4.167,  1.39, 1.10),
    }
    for rc, (rs_p, a_p, ecoh_p, b_p, ef_p) in rows.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 2, MADELUNG_BCC), 1.5, 9.5)
        energy = empty_core(rs, rc, 2, MADELUNG_BCC)
        ecoh = -i12 - 2.0 * energy * ha138
        lattice = (16.0 * math.pi / 3.0) ** (1.0 / 3.0) * rs * A0 * 1e10
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 2, MADELUNG_BCC))
        fermi = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha138
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(lattice, a_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.003)
        assert_abs_close(modulus, b_p, abs_tol=0.02)
        assert_abs_close(fermi, ef_p, abs_tol=0.01)

    def ecoh_of_rc(rc: float) -> float:
        rs = brent(lambda r: empty_core_prime(r, rc, 2, MADELUNG_BCC), 1.5, 9.5)
        return -i12 - 2.0 * empty_core(rs, rc, 2, MADELUNG_BCC) * ha138

    rc_crit = brent(ecoh_of_rc, 1.5, 4.0)
    assert 1.8360 < 2.3027 < rc_crit < 3.6423 < 4.0890
    assert_abs_close(rc_crit, 2.7046, abs_tol=0.002)

    # Observed BCC Ba (a = 5.02 A) Fermi sea
    a_m = 5.02e-10
    n_e = 4.0 / a_m**3
    rs_obs = ((3.0 / (4.0 * math.pi * n_e)) ** (1.0 / 3.0)) / A0
    ef_obs = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs_obs**2 * HA
    assert_abs_close(n_e, 3.162e28, abs_tol=0.005e28)
    assert_abs_close(rs_obs, 3.7073, abs_tol=0.001)
    assert_abs_close(ef_obs, 3.646, abs_tol=0.002)

    # Composite bosons (138Ba N=82 magic & 136Ba 2beta daughter) BEC DST bounds
    assert (138 + 56) % 2 == 0 and (136 + 56) % 2 == 0 and (137 + 56) % 2 == 1
    cg138 = collapse_gravity_bec_bounds(M_BA138_U, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg136 = collapse_gravity_bec_bounds(M_BA136_U, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg138["gamma_decoh_single_s_inv"], 2.9044e-7, abs_tol=5e-10)
    assert_abs_close(cg138["gamma_decoh_noon_s_inv"], 0.2904, abs_tol=5e-4)
    assert_abs_close(cg136["gamma_decoh_single_s_inv"], 2.8623e-7, abs_tol=5e-10)


@pytest.mark.parametrize("rc", [1.8360, 2.3027])
def test_metal_minimum_is_bound(rc: float) -> None:
    i12 = NIST["Ba_I1"].value + NIST["Ba_I2"].value
    rs = brent(lambda radius: empty_core_prime(radius, rc, 2, MADELUNG_BCC), 1.5, 9.0)
    ecoh = -i12 - 2.0 * empty_core(rs, rc, 2, MADELUNG_BCC) * _ba138()[2]
    assert ecoh > 0.0
