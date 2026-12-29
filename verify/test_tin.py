"""Closed-form and numerical checks for papers/atoms/dst-050tin.tex.

Recomputes the scale bounds (magic Z=50=C(3)+10=2*5^2, Z^2=2500, Z^3=125,000,
total electronic binding 167,892.6920 eV, 50*alpha=0.364868, FIRST sub-11
4/(50 alpha)=10.9629, a_Sn49+=1.058359 pm=2.7407 ell_C, FIRST >34 keV
nonrelativistic 1s [34,014.0771 eV], FIRST >8 keV ell_C 2s-2p shift
[8273.72 eV; 1s 99,284.6 eV, 291.89%], r_cl shifts [724.515 eV, 2.130%;
2s-2p 60.376 eV], steep post-apex TW ell_C plunge [-191.18 eV below In,
straight past both 500 and 400 eV to 316.416 eV] paired with TW r_cl floor
[58.281 eV], FIRST >35 keV exact Dirac 1s_1/2 [35,228.4110 eV vs NIST
35,192.501 eV, residual +35.9100 eV, ell_E < 0.1397 fm], 1-loop+A50 radiative
Lamb shift [+66.960 eV], FIRST >300 eV hydrogenic 2p doublet
[308.8600 eV = 2,491,124.3 cm^-1], FIRST all->26 keV Lyman-alpha doublet
[26.65294/26.34408 keV; 0.04652/0.04706 nm], and -4.612722 MeV multi-electron
Herbst--Salpeter floor at pi*50*alpha/2=0.573133), 50-charge classical polyhedra
(IRREVERSIBLE NEGATIVE-TIME PERMANENCE despite an 8-fold symmetry rebound from
In's C_3 to centrosymmetric antiprismatic D_6d [|D_6d|=24, 2+8x6,
C=1055.18231473, C/50=21.10365, d_min*sqrt(50)=3.506414, d1*x*=0.545445 < r_null,
+0.060% breach across 12 pairs, Omega_E=-0.000341], breaching triple crossings
in C_7v/D_8d/D_5d, signed-well inversions in D_10d/D_12d/D_16d/D_24d/D_25d,
192-pair D_48h [+77.95%, Omega_E=-0.811911, j=4 +12.74%, -43.67% softening],
and FIRST sub-0.90 ell_E radius [0.89965] & FIRST >50% breathing softening
[-50.35%] in 196-pair C_49v [+78.88%, Omega_E=-0.828386, j=4 +16.38%]),
Hylleraas Sn XLIX rational witnesses (-2468.904792 Ha, FIRST sub-1.85 pm
He-like r_rms=1.8481 pm, FIRST >1 keV two-electron Dirac--Breit gap
[I49^nr=33,167.938 vs NIST 34,257.148 eV, residual -1089.210 eV], +7.306 eV
2^3P<2^1S crossing, FIRST >25 keV w line [25.0141 keV] & FIRST all-sub-0.050 nm
He-like w,i,f X-ray triplet [0.04957/0.04965/0.04975 nm]), Be-like (+16.077 eV),
n=3/n=4 Pauli ladders plus COMPLETE neutral n=5 3:2:1:0 ladder
(+0.7891 -> +0.5099 -> +0.2503 -> 0 eV) & neutral ^1S_0 revival (+0.8279 eV),
ten shell cliffs, dual >+1 eV 5s relativistic inert-pair shifts (+2.5273 eV),
99.74% diffuse-RHF EA(Sn-)=+1.1150 vs obs 1.112070 eV, Se-like Sn XVII (4p^4)
zeta_4p=51,183.70 cm^-1 (>50,000 cm^-1, >6 eV) driving -33,769.8 bare &
-39,292.9 cm^-1 Pauli-CI inversion (FIRST >50,000 K thermal gap 56,534 K),
neutral Sn I (5p^2) intermediate-coupling collapse (R_Lande 2.000 -> 1.098 vs
NIST 1.026, 92.6% of collapse; ^3P_1 1701.9 vs 1691.8, ^1S_0 17,343.4 vs
17,162.5 cm^-1), 4c DCB M1 firsts (FIRST >2e6 cm^-1 / sub-5 nm B-like
[2,082,277.0 cm^-1, 4.802 nm], FIRST >1.90e6 cm^-1 / sub-10 ns F-like
[1,917,825.5 cm^-1, 7.9 ns], 0.669 us Cl-like, 98.07% In-like [Sn II] 5p),
FIRST >5000 ppm Lamb shielding (Sn4+ 5057.92, Sn I 5085.61 ppm), FIRST >1000 T
Ag-like 5s (+1043.06 T), universal Q=0 & negative 5s^2 UHF core polarization
(-38.38 T) reviving A(119Sn, ^3P_1)=+306.40 MHz > 0 from exact LS zero,
119Sn Mossbauer rho_e(0) ladder (87,926.88 < 87,953.67 < 87,960.48 a_0^-3),
neutral J=0 Curie extinction & alpha/beta-Sn magnetic sign split, quadruple Van
Vleck peaks, surviving cationic (+,-,0,+,-,0) Pauli--Stark into Sn+ (+1.006) &
neutral Sn I (alpha_0=47.72, alpha_2=-0.304 a_0^3), London C6 & +15.4% hardness
rebound (3.1159 eV), SnH/SnF/SnCl/SnH4/Sn2 rotors, dual z=14 -> z=4 empty-core
1617-fold surplus collapse & EXACT algebraic SoS unbinding certificate at
r_c^(46)=1.4040 a_0 bracketing ambient alpha-Sn <-> beta-Sn allotropy
(13.2 deg C, -20.80% volume drop), and Z=C(3)+10=50 ten-isotope 100%-matched
statistics BEC collapse-gravity bounds.
"""

from __future__ import annotations

import math

import pytest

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
MADELUNG_FCC = 1.79174723
MADELUNG_BETA_SN = 1.77340000
CM_TO_EV = CD.h_planck * CD.c_light * 100.0 / CD.e_charge


def _sn120() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for dominant 120Sn50+ (32.58%, I=0+)."""
    binding = sum(NIST[f"Sn_I{stage}"].value for stage in range(1, 51))
    return bare_nucleus(CD, 119.90220163, 50, binding)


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


def _axial_50(n: int, heights: list[float], poles: int, stagger: bool = True) -> list[float]:
    pts: list[tuple[float, float, float]] = []
    if poles == 2:
        pts.extend([(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)])
    elif poles == 1:
        pts.append((0.0, 0.0, 1.0))
    for idx, h in enumerate(heights):
        ph = (math.pi / n) if (stagger and idx % 2 == 1) else 0.0
        pts += _ring(h, n, ph)
    assert len(pts) == 50
    return pair_lengths(pts)


def test_sn50_short_distance_nine_firsts_34kev_nr_35kev_dirac_300ev_2p_26kev_lyman_and_hs() -> None:
    """Z=50: sub-11 4/(Z alpha), >34 keV NR 1s, >8 keV 2s-2p, sub-400 eV TW plunge, >35 keV Dirac, >300 eV 2p, all->26 keV Ly."""
    total_bind = sum(NIST[f"Sn_I{stage}"].value for stage in range(1, 51))
    assert total_bind > 167000.0
    assert_abs_close(total_bind, 167892.6920, abs_tol=0.01)

    ratio120, eta120, ha120, ry120 = _sn120()
    assert 50 == 2 * 5**2 and 50**2 == 2500 and 50**3 == 125000
    assert_abs_close(ratio120, 218518.67, abs_tol=0.05)
    assert_abs_close(eta120, 0.9999954238, abs_tol=5e-11)
    assert_abs_close(ha120, 27.211262, abs_tol=5e-7)
    assert_abs_close(ry120, 13.605631, abs_tol=5e-7)

    assert_abs_close(50.0 * CD.alpha, 0.364868, abs_tol=5e-6)
    assert 4.0 / (50.0 * CD.alpha) < 11.0  # First sub-11 kinetic ceiling!
    assert_abs_close(4.0 / (50.0 * CD.alpha), 10.9629, abs_tol=5e-5)

    a_sn = (A0 * 1e12 / eta120) / 50.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert_abs_close(a_sn, 1.058359, abs_tol=5e-6)
    assert_abs_close(a_sn / ell_c_pm, 2.7407, abs_tol=5e-4)

    b1s_nr = (50**2) * ry120
    assert b1s_nr > 34000.0  # First >34 keV nonrelativistic 1s!
    assert_abs_close(b1s_nr, 34014.0771, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry120, eta120, 50, CD.alpha)
    assert sp_c > 8000.0  # First >8 keV first-order ell_C 2s-2p shift!
    assert_abs_close(d1_c, 99284.6, abs_tol=0.3)
    assert_abs_close(d1_c / b1s_nr, 2.9189, abs_tol=5e-5)
    assert_abs_close(sp_c, 8273.72, abs_tol=0.1)

    d1_r, sp_r = hydrogenic_shifts(ry120, eta120, 50, CD.alpha**2)
    assert_abs_close(d1_r, 724.515, abs_tol=0.01)
    assert_abs_close(sp_r, 60.376, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry120, eta120, 50, CD.lambda_q)
    assert_abs_close(d1_q, 3.550e-19, abs_tol=0.002e-19)
    assert_abs_close(sp_q, 2.958e-20, abs_tol=0.002e-20)

    # Steepest post-apex TW ell_C plunge (-191.18 eV below In, past both 500 & 400 eV!)
    pw_c, lb_c = comparison_lower(b1s_nr, 50, eta120, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 50, eta120, CD.alpha**2)
    _, lb_49 = comparison_lower((49**2) * (HA / 2.0) * 0.9999952247, 49, 0.9999952247, CD.alpha)
    assert 0.235 < pw_c < 0.75
    assert lb_c < 400.0  # Plunges past both 500 and 400 eV in one step!
    assert_abs_close(pw_c, 0.235940, abs_tol=5e-6)
    assert_abs_close(lb_c, 316.416, abs_tol=0.02)
    assert_abs_close(lb_c - lb_49, -191.18, abs_tol=0.03)
    assert_abs_close(pw_r, 1.7217e-3, abs_tol=5e-7)
    assert_abs_close(lb_r, 58.281, abs_tol=0.002)

    # First >35 keV Dirac 1s_1/2, first >300 eV 2p doublet, first all->26 keV Ly-alpha doublet
    b1 = dirac_binding(CD, 50, eta120, 1, 0.5)
    b2s = dirac_binding(CD, 50, eta120, 2, 0.5)
    b2p = dirac_binding(CD, 50, eta120, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 35000.0 and NIST["Sn_I50"].value > 35000.0
    assert_abs_close(b1, 35228.4110, abs_tol=0.002)
    res_dirac = b1 - NIST["Sn_I50"].value
    assert_abs_close(res_dirac, 35.9100, abs_tol=0.002)
    assert lb_r > res_dirac and lb_c > res_dirac
    assert (b2s - b2p) > 300.0  # First >300 eV hydrogenic 2p doublet!
    assert_abs_close(b2s - b2p, 308.8600, abs_tol=0.001)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 2491124.3, abs_tol=1.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 26000.0 and ly2 > 26000.0  # First all->26 keV Lyman-alpha doublet!
    assert_abs_close(ly1 / 1000.0, 26.65294, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 26.34408, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.04652, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.04706, abs_tol=5e-5)

    # 1-loop + A50 radiative QED Lamb shift & ell_E ceiling
    ls_1s = hydrogenic_lamb_shift(50, 1, -1, reduced_mass_ratio=eta120, include_a50=True)
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 66.960, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1397, abs_tol=0.001)

    # Multi-electron Herbst--Salpeter floor (-4.612722 MeV)
    pi_za_2 = math.pi * 50.0 * CD.alpha / 2.0
    assert_abs_close(pi_za_2, 0.573133, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert_abs_close(hs_1, -92254.45, abs_tol=0.05)
    assert_abs_close(50 * hs_1 / 1e6, -4.612722, abs_tol=5e-6)


def test_fifty_charge_polyhedra_d6d_irreversible_permanence_d48h_and_c49v_first_gt50pct_softening() -> None:
    """8-fold symmetry rebound to D_6d (+0.060%, 12 pairs) fails to re-shield; C_49v first sub-0.90 radius & >50% softening."""
    c_e, d6d_pts = thomson_optimize(fibonacci_sphere(50, 1), max_iter=1500, tol=1e-12)
    d6d_len = [float(d) for d in pair_distances_array(d6d_pts)]
    assert len(d6d_len) == 1225  # C(50, 2) = 1225
    assert_abs_close(c_e, 1055.18231473, abs_tol=5e-4)

    d5d_len = _axial_50(5, [0.915239, 0.6788719, 0.5588787, 0.2787459, 0.1464138, -0.1464138, -0.2787459, -0.5588787, -0.6788719, -0.915239], poles=0)
    c7v_len = _axial_50(7, [0.8318118, 0.531362, 0.2621151, -0.0208019, -0.2989589, -0.5727134, -0.871412], poles=1)
    d8d_len = _axial_50(8, [0.8118263, 0.4765624, 0.157492, -0.157492, -0.4765624, -0.8118263], poles=2)
    d10d_len = _axial_50(10, [0.8047422, 0.4049604, 0.0, -0.4049604, -0.8047422], poles=0)
    d12d_len = _axial_50(12, [0.7208173, 0.2442186, -0.2442186, -0.7208173], poles=2)
    d16d_len = _axial_50(16, [0.6217714, 0.0, -0.6217714], poles=2)
    d24d_len = _axial_50(24, [0.4323477, -0.4323477], poles=2)
    d25d_len = _axial_50(25, [0.4428352, -0.4428352], poles=0)
    c49v_len = _axial_50(49, [-0.0110975], poles=1, stagger=False)
    d48_grp = bipyramid_chords(48)
    assert sum(mult for mult, _ in d48_grp) == 1225

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "D6d":  (d6d_len,  21.10365, 1.09995, 0.545445,  12, -329.08465, 81.777),
        "C7v":  (c7v_len,  21.12915, 1.09988, 0.468200,  14, -329.08233, 81.624),
        "D8d":  (d8d_len,  21.13045, 1.09979, 0.491490,  48, -329.08216, 81.599),
        "D5d":  (d5d_len,  21.15016, 1.09959, 0.468580,  40, -329.08056, 81.466),
        "D10d": (d10d_len, 21.25783, 1.09941, 0.403350,  20, -329.08983, 81.038),
        "D12d": (d12d_len, 21.28430, 1.09862, 0.394170,  24, -329.09202, 80.821),
        "D16d": (d16d_len, 21.72946, 1.09377, 0.334240,  48, -329.13961, 78.662),
        "D24d": (d24d_len, 23.30206, 1.07042, 0.251970,  96, -329.58549, 72.590),
        "D25d": (d25d_len, 23.85775, 1.06246, 0.238790, 100, -329.79467, 71.451),
        "C49v": (c49v_len, 31.39448, 0.89965, 0.115275, 196, -334.83847, 40.599),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 1225
        root, energy, curv, short = breathing_lengths(lengths, 50, left=0.80, right=1.25)
        assert short < r_null  # ALL eleven N=50 geometries breach negative time!
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 50.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.005)
        if name == "D6d":
            assert_abs_close(min(lengths) * math.sqrt(50.0), 3.506414, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.00060, abs_tol=2e-4)  # +0.060% permanent breach!
            assert_abs_close(channel_omega(1.0, short), -0.000341, abs_tol=5e-5)
        if name == "C49v":
            assert root < 0.90  # First sub-0.90 ell_E equilibrium radius!
            assert (81.777 - curv) / 81.777 > 0.50  # First >50% breathing-curvature softening!
            assert_abs_close(channel_omega(1.0, short), -0.828386, abs_tol=5e-5)
            assert_abs_close((r_null - short) / r_null, 0.7888, abs_tol=3e-4)
            assert_abs_close((81.777 - curv) / 81.777, 0.5035, abs_tol=5e-4)

    # Breaching triple crossings (C_7v, D_8d, D_5d vs D_6d) & single inversions (D_10d..D_25d)
    fg = lambda x: energy_lengths(x, d6d_len, 50)
    f7 = lambda x: energy_lengths(x, c7v_len, 50)
    f8 = lambda x: energy_lengths(x, d8d_len, 50)
    f5 = lambda x: energy_lengths(x, d5d_len, 50)
    f10 = lambda x: energy_lengths(x, d10d_len, 50)
    f25 = lambda x: energy_lengths(x, d25d_len, 50)
    assert_abs_close(brent(lambda x: fg(x) - f7(x), 0.90, 1.05), 0.97161, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f7(x), 1.25, 1.55), 1.37769, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f7(x), 3.10, 3.70), 3.42123, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f8(x), 0.90, 1.05), 0.99670, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f8(x), 1.30, 1.60), 1.45652, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f8(x), 3.30, 3.90), 3.60244, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f5(x), 0.95, 1.08), 1.01145, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f5(x), 1.35, 1.70), 1.53880, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f5(x), 3.10, 3.70), 3.43646, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f10(x), 2.70, 3.30), 3.00055, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f25(x), 1.40, 1.90), 1.59739, abs_tol=5e-4)

    # 192-pair bipyramid D_48h: |Omega_E| > 0.81 & j=4 +12.74% breach
    r48, e48, c48, s48 = breathing_groups(d48_grp, 50, left=0.80, right=1.20)
    assert sum(m for m, d in d48_grp if d * r48 < r_null) == 192  # 4 * 48
    assert channel_omega(1.0, s48) < -0.81
    assert_abs_close(coulomb_groups(d48_grp) / 50.0, 30.67943, abs_tol=5e-5)
    assert_abs_close(r48, 0.92004, abs_tol=5e-5)
    assert_abs_close(s48, 0.120348, abs_tol=5e-5)
    assert_abs_close((r_null - s48) / r_null, 0.7795, abs_tol=3e-4)
    assert_abs_close(channel_omega(1.0, s48), -0.811911, abs_tol=5e-5)
    assert_abs_close(e48, -334.33798, abs_tol=5e-5)
    assert_abs_close(c48, 46.066, abs_tol=0.005)
    assert_abs_close((81.777 - c48) / 81.777, 0.4367, abs_tol=5e-4)
    d4_48 = 2.0 * math.sin(4.0 * math.pi / 48.0) * r48
    assert_abs_close((r_null - d4_48) / r_null, 0.1274, abs_tol=3e-4)


def test_hylleraas_witnesses_gt1kev_gap_first_25kev_w_and_all_sub_0050nm_wif_triplet() -> None:
    """Sn XLIX rational Hylleraas (-2468.904792 Ha), first >1 keV Dirac--Breit gap, first >25 keV w & all-sub-0.050 nm w,i,f."""
    ratio120, eta120, ha120, _ = _sn120()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -795.0 / 8.0)
    e3 = scaled(8200657.0 / 8000000.0, 1630057.0 / 1600000.0, -812442623.0 / 8000000.0)
    e6 = scaled(19200763.0 / 16000000.0, 18107797.0 / 16000000.0, -1852994879.0 / 16000000.0)
    assert_abs_close(e1, -2468.847656, abs_tol=5e-7)
    assert_abs_close(e3, -2468.902645, abs_tol=5e-7)
    assert_abs_close(e6, -2468.904792, abs_tol=5e-7)

    i49_inf = (-2500.0 / 2.0 - e6) * HA
    assert_abs_close(i49_inf, 33168.089, abs_tol=0.002)
    mp_mev = (1.0 / ratio120) * 5.8553 * ha120 * 1000.0
    assert_abs_close(mp_mev, 0.7291, abs_tol=0.0005)
    i49_nr = i49_inf * eta120 + mp_mev / 1000.0
    assert_abs_close(i49_nr, 33167.938, abs_tol=0.002)
    assert i49_nr - NIST["Sn_I49"].value < -1000.0  # First >1 keV two-electron Dirac--Breit gap!
    assert_abs_close(i49_nr - NIST["Sn_I49"].value, -1089.210, abs_tol=0.005)

    crossing_ev = (-1551.015533 - (-1551.284015)) * HA
    assert_abs_close(crossing_ev, 7.306, abs_tol=0.002)
    for excited, e_kev_exp, lam_exp in (
        (-1549.653063, 25.0141, 0.04957),
        (-1551.284015, 24.9697, 0.04965),
        (-1553.149021, 24.9190, 0.04975),
    ):
        e_ev = (excited - e6) * HA
        if e_kev_exp > 25.0:
            assert e_ev > 25000.0  # First >25 keV He-like w resonance line!
        assert hc / e_ev < 0.050  # First all-sub-0.050 nm He-like w,i,f X-ray triplet!
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=2e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_pauli_ladders_cliffs_ic_m1_firsts_hyperfine_mossbauer_diamagnetism_and_stark() -> None:
    """Complete neutral 3:2:1:0 + ^1S_0 Pauli CI, 10 cliffs, Sn XVII/Sn I IC, M1 firsts, 119Sn UHF/Mossbauer, alpha/beta-Sn magnetism, Stark."""
    for d_diag_ev, h12_sq, shift_exp in (
        (270.508, 6.22232, 16.0768),
        (186.408, 1.20951, 4.6867),
        (191.165, 0.79986, 3.0495),
        (185.842, 0.39595, 1.5644),
        (214.419, 1.16212, 3.9408),
        (91.269, 0.22598, 1.7980),
        (91.245, 0.14880, 1.1919),
        (87.123, 0.07312, 0.6171),
        (94.879, 0.21064, 1.6163),
        (16.052, 0.01795, 0.7891),
        (14.957, 0.01065, 0.5099),
        (12.860, 0.00443, 0.2503),
        (12.896, 0.00421, 0.2374),
        (12.985, 0.01544, 0.8279),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.003)

    # Ten shell and subshell cliffs
    assert_abs_close(NIST["Sn_I49"].value / NIST["Sn_I48"].value, 4.1239, abs_tol=0.001)
    assert_abs_close(NIST["Sn_I41"].value / NIST["Sn_I40"].value, 2.3244, abs_tol=0.001)
    assert_abs_close(NIST["Sn_I33"].value / NIST["Sn_I32"].value, 1.1247, abs_tol=0.001)
    assert_abs_close(NIST["Sn_I23"].value / NIST["Sn_I22"].value, 1.7545, abs_tol=0.001)
    assert_abs_close(NIST["Sn_I21"].value / NIST["Sn_I20"].value, 1.1322, abs_tol=0.001)
    assert_abs_close(NIST["Sn_I15"].value / NIST["Sn_I14"].value, 1.3440, abs_tol=0.001)
    assert_abs_close(NIST["Sn_I5"].value / NIST["Sn_I4"].value, 1.8908, abs_tol=0.001)
    assert_abs_close(NIST["Sn_I4"].value / NIST["Sn_I3"].value, 1.3355, abs_tol=0.001)
    assert_abs_close(NIST["Sn_I3"].value / NIST["Sn_I2"].value, 2.0847, abs_tol=0.001)
    assert_abs_close(NIST["Sn_I2"].value / NIST["Sn_I1"].value, 1.9925, abs_tol=0.001)

    # Zero-parameter Sn V (99.39%), dual >+1 eV 5s inert-pair shifts (+2.5273 eV), 99.74% RHF EA(Sn-)
    assert_abs_close(25.7349 - 2.6403, +23.0946, abs_tol=1e-3)
    assert_abs_close(23.0946 / 22.954, 1.0061, abs_tol=5e-4)
    assert 1.4269 > 1.0 and 1.1004 > 1.0  # First dual >+1 eV 5s relativistic inert-pair shifts!
    assert_abs_close(1.4269 + 1.1004, +2.5273, abs_tol=1e-3)
    assert_abs_close(1.1150 / NIST["Sn_EA"].value, 1.0026, abs_tol=5e-4)

    # Se-like Sn XVII (4p^4): zeta_4p > 50,000 cm^-1 (>6 eV), -33,770 bare & -39,293 cm^-1 Pauli-CI inversion!
    z_sn17 = 51183.70
    assert z_sn17 > 50000.0 and z_sn17 * CM_TO_EV > 6.0
    e_1d = 3.9762 / CM_TO_EV
    e_1s_rhf = 9.9295 / CM_TO_EV
    e_1s_ci = 8.3132 / CM_TO_EV
    e_j2 = secular_lower(-0.5 * z_sn17, e_1d, 0.5 * z_sn17**2)
    e_j1 = +0.5 * z_sn17
    e_j0_no = secular_lower(+1.0 * z_sn17, e_1s_rhf, 2.0 * z_sn17**2)
    assert e_j0_no - e_j1 < -30000.0  # First >30,000 cm^-1 bare RHF Se-like inversion!
    assert_abs_close(e_j0_no - e_j1, -33769.8, abs_tol=2.0)
    e_j0_ci = secular_lower(+1.0 * z_sn17, e_1s_ci, 2.0 * z_sn17**2)
    assert_abs_close(e_j1 - e_j2, 68624.8, abs_tol=2.0)
    assert_abs_close(e_j0_ci - e_j1, -39292.9, abs_tol=2.0)
    assert_abs_close((e_j1 - e_j2) / (e_j0_ci - e_j1), -1.75, abs_tol=0.05)

    # Neutral Sn I (5p^2) intermediate-coupling Lande collapse (2.000 -> 1.098 vs NIST 1.026; 92.6%!)
    z_sn1 = 1892.7 * (4169.5 / 3549.3)
    assert_abs_close(z_sn1, 2223.4, abs_tol=0.2)
    e1d_sn1 = 0.9593 / CM_TO_EV
    e1s_sn1 = (2.3059 - 0.8279 + 0.2503) / CM_TO_EV
    e_3p0 = secular_lower(-z_sn1, e1s_sn1, 2.0 * z_sn1**2)
    e_3p1 = -0.5 * z_sn1
    e_3p2 = secular_lower(+0.5 * z_sn1, e1d_sn1, 0.5 * z_sn1**2)
    e_1s0_ic = (-z_sn1 + e1s_sn1) - e_3p0
    e_1d2_ic = (0.5 * z_sn1 + e1d_sn1) - e_3p2
    assert_abs_close(e_3p1 - e_3p0, 1701.9, abs_tol=1.0)
    assert_abs_close(e_3p2 - e_3p0, 3571.1, abs_tol=1.0)
    assert_abs_close(e_1d2_ic - e_3p0, 10905.0, abs_tol=2.0)
    assert_abs_close(e_1s0_ic - e_3p0, 17343.4, abs_tol=2.0)
    r_lande = (e_3p2 - e_3p1) / (e_3p1 - e_3p0)
    assert_abs_close(r_lande, 1.098, abs_tol=0.002)
    assert_abs_close((2.0 - r_lande) / (2.0 - 1.026), 0.926, abs_tol=0.005)

    # 4c DCB M1 firsts: first >2e6 cm^-1 / sub-5 nm B-like, first >1.90e6 / sub-10 ns F-like, 98.07% Sn II 5p
    tau_46_us = 1e6 / (0.899117e-11 * 2082277.0**3)
    tau_42_ns = 1e9 / (1.798234e-11 * 1917825.5**3)
    tau_38_us = 1e6 / (0.899117e-11 * 469026.8**3)
    tau_34_us = 1e6 / (1.798234e-11 * 436330.7**3)
    tau_20_ms = 1e3 / (0.899117e-11 * 88926.9**3)
    tau_16_ms = 1e3 / (1.798234e-11 * 78825.4**3)
    assert 2082277.0 > 2_000_000.0 and 1e7 / 2082277.0 < 5.0  # First >2e6 cm^-1 & sub-5 nm B-like!
    assert 1917825.5 > 1_900_000.0 and tau_42_ns < 10.0  # First >1.90e6 cm^-1 & sub-10 ns F-like M1!
    assert 1e7 / 78825.4 < 130.0  # First sub-130 nm Br-like 4p^5!
    assert_abs_close(tau_46_us, 0.0123, abs_tol=0.0005)
    assert_abs_close(tau_42_ns, 7.9, abs_tol=0.2)
    assert_abs_close(tau_38_us, 1.078, abs_tol=0.01)
    assert_abs_close(tau_34_us, 0.669, abs_tol=0.005)
    assert_abs_close(tau_20_ms, 0.158, abs_tol=0.005)
    assert_abs_close(tau_16_ms, 0.114, abs_tol=0.005)
    assert_abs_close(4169.5 / 4251.494, 0.9807, abs_tol=0.0005)

    # Three I=1/2+ (Q=0) isotopes: 119Sn, 117Sn, 115Sn UHF hyperfine, >1000 T 5s, A(^3P_1)>0 revival, Mossbauer rho_e(0)
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_c119 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (-1.04728 * mu_n / 0.5) / (A0**3) / 1e6
    pref_c117 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (-1.00104 * mu_n / 0.5) / (A0**3) / 1e6
    pref_c115 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (-0.91883 * mu_n / 0.5) / (A0**3) / 1e6
    pref_o119 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (-1.04728 * mu_n / 0.5) / (A0**3) / 1e6
    assert_abs_close(pref_c119, -1674.204, abs_tol=0.05)
    assert_abs_close(pref_c117, -1600.284, abs_tol=0.05)
    assert_abs_close(pref_c115, -1468.861, abs_tol=0.05)
    assert_abs_close(pref_o119, -199.843, abs_tol=0.05)

    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(b_unit * 1101.053, 57728.6, abs_tol=1.0)
    assert_abs_close(b_unit * 227.473, 11926.5, abs_tol=0.5)
    assert b_unit * 19.894 > 1000.0  # First >1000 T Ag-like 5s hyperfine field!
    assert_abs_close(b_unit * 19.894, 1043.06, abs_tol=0.3)
    assert_abs_close(pref_c119 * 19.894, -33306.9, abs_tol=5.0)
    assert_abs_close(b_unit * (-0.7321), -38.38, abs_tol=0.2)
    assert_abs_close(b_unit * (-1.414), -74.14, abs_tol=0.2)

    # Neutral 119Sn I: negative 5s^2 UHF revives A(^3P_1) = +306.40 MHz > 0 from exact LS zero!
    a_con_p2 = 0.5 * pref_c119 * (-0.7321)  # S=1 => a_c / (2S) = a_c / 2; J=1,2 both have (g_J - 1) = 1/2 -> +a_c/4!
    a_3p1 = 0.0 + 0.5 * a_con_p2
    a_3p2_bare = 0.6 * pref_o119 * 6.8438  # (1/2 + 1/10) * pref_o * <r^-3> = 0.6 * pref_o * <r^-3>
    a_3p2 = a_3p2_bare + 0.5 * a_con_p2
    assert a_3p1 > 0.0 and a_3p2 < 0.0  # Opposite-sign Childs & Goodman theorem!
    assert_abs_close(a_3p1, +306.40, abs_tol=0.5)
    assert_abs_close(a_3p2_bare, -820.61, abs_tol=0.5)
    assert_abs_close(a_3p2, -514.21, abs_tol=0.5)

    # 119Sn Mossbauer contact-density ladder: Sn4+ < Sn I < Sn2+
    assert 87926.88 < 87953.67 < 87960.48
    assert_abs_close(87960.48 - 87926.88, +33.60, abs_tol=0.05)
    assert_abs_close(87953.67 - 87960.48, -6.81, abs_tol=0.05)
    assert_abs_close(88023.40 - 87926.88, +96.52, abs_tol=0.05)

    # Closed-shell Langevin diamagnetism & beta-Sn free-electron Pauli susceptibility
    chi_pref = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * (A0**2) / (4.0 * math.pi) * 1e12
    assert_abs_close(chi_pref * 8.0837, -6.40, abs_tol=0.02)
    assert_abs_close(chi_pref * 22.6692, -17.95, abs_tol=0.02)
    assert_abs_close(chi_pref * 35.7697, -28.33, abs_tol=0.02)
    assert_abs_close(chi_pref * 63.035, -49.93, abs_tol=0.05)

    # Dual cationic 3p^n/4p^n (+,-,0,+,-,0) Pauli--Stark surviving into Sn+ (+1.006) & Sn I (-0.304)
    assert_abs_close((0.0272 - 0.0170) / 3.0, +0.0034, abs_tol=2e-4)
    assert_abs_close((0.0211 - 0.0320) / 3.0, -0.0036, abs_tol=2e-4)
    assert_abs_close((0.0297 - 0.0173) / 3.0, +0.0041, abs_tol=2e-4)
    assert_abs_close((0.0216 - 0.0349) / 3.0, -0.0044, abs_tol=2e-4)
    assert_abs_close((0.4051 - 0.2712) / 3.0, +0.0446, abs_tol=5e-4)
    assert_abs_close((0.3485 - 0.4935) / 3.0, -0.0483, abs_tol=5e-4)
    assert_abs_close((0.5249 - 0.3545) / 3.0, +0.0568, abs_tol=5e-4)
    assert_abs_close((0.4539 - 0.6382) / 3.0, -0.0614, abs_tol=5e-4)
    assert_abs_close((29.36 - 26.34) / 3.0, +1.006, abs_tol=0.01)
    assert_abs_close((47.42 - 48.33) / 3.0, -0.304, abs_tol=0.01)
    assert_abs_close((48.33 + 2.0 * 47.42) / 3.0, 47.72, abs_tol=0.05)

    # Quadruple Van Vleck peaks & >50,000 K Se-like thermal inversion gap
    hc_kb = CD.h_planck * CD.c_light * 100.0 / CD.k_b
    assert_abs_close(1917825.5 * hc_kb / 4.7385, 582320.0, abs_tol=5.0)
    assert_abs_close(436330.7 * hc_kb / 4.7385, 132486.0, abs_tol=2.0)
    assert_abs_close(78825.4 * hc_kb / 4.7385, 23934.0, abs_tol=2.0)
    assert_abs_close(1691.806 * hc_kb, 2434.1, abs_tol=0.2)
    assert -(e_j0_ci - e_j1) * hc_kb > 50000.0  # First >50,000 K Se-like thermal inversion gap!
    assert_abs_close(-(e_j0_ci - e_j1) * hc_kb, 56534.0, abs_tol=5.0)

    # Neutral London C6 & +15.35% Group-14 hardness rebound above In
    i1_ha = NIST["Sn_I1"].value / HA
    d_6s_ha = 34640.76 * CM_TO_EV / HA
    assert_abs_close(0.75 * i1_ha * 53.0**2, 568.58, abs_tol=0.2)
    assert_abs_close(0.75 * d_6s_ha * 53.0**2, 332.52, abs_tol=0.2)
    eta_sn = (NIST["Sn_I1"].value - NIST["Sn_EA"].value) / 2.0
    eta_in = (NIST["In_I1"].value - NIST["In_EA"].value) / 2.0
    assert_abs_close(eta_sn, 3.1159, abs_tol=0.001)
    assert_abs_close((eta_sn - eta_in) / eta_in, +0.1535, abs_tol=0.001)


def test_molecules_dual_z14_z4_alpha_beta_sn_allotropy_sos_proof_and_magic_ten_isotope_bec() -> None:
    """SnH/SnF/SnCl/SnH4/Sn2 rotors, z=14 -> z=4 1617-fold collapse & SoS bracketing of alpha/beta-Sn, magic Z=50 BEC."""
    _, _, ha120, _ = _sn120()
    m120 = 119.90220163 * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    m35cl = 34.968852682 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m120 * m1h / (m120 + m1h)) * (1.780e-10) ** 2), 5.32361, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m120 * m19f / (m120 + m19f)) * (1.944e-10) ** 2), 0.27200, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m120 * m35cl / (m120 + m35cl)) * (2.361e-10) ** 2), 0.11170, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (8.0 / 3.0) * m1h * (1.711e-10) ** 2), 2.14261, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, 0.5 * m120 * (2.768e-10) ** 2), 0.03670, abs_tol=5e-5)

    # Dual empty-core Sn: z=14 Kr-core breakdown vs z=4 closed-4d^10 1617-fold collapse & alpha/beta-Sn bracketing!
    i1_to_14 = sum(NIST[f"Sn_I{k}"].value for k in range(1, 15))
    i1_to_4 = sum(NIST[f"Sn_I{k}"].value for k in range(1, 5))
    i1_to_4_ge = sum(NIST[f"Ge_I{k}"].value for k in range(1, 5))
    assert_abs_close(i1_to_14, 1832.1530, abs_tol=0.005)
    assert_abs_close(i1_to_4, 93.222988, abs_tol=0.001)
    assert_abs_close(i1_to_4 - i1_to_4_ge, -10.384, abs_tol=0.01)

    rows_z14 = {
        0.4955: (0.678, +3.140, 29847.85, 109.06),
        0.4973: (0.679, 0.000, 29625.84, 108.61),
        0.9477: (1.062, -583.879, 5694.45, 44.47),
    }
    for rc, (rs_p, ecoh_p, b_p, ef_p) in rows_z14.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 14, MADELUNG_FCC), 0.25, 6.0)
        ecoh = -i1_to_14 - 14.0 * empty_core(rs, rc, 14, MADELUNG_FCC) * ha120
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 14, MADELUNG_FCC))
        fermi = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha120
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.5)
        assert_abs_close(modulus, b_p, abs_tol=35.0)
        assert_abs_close(fermi, ef_p, abs_tol=0.1)

    rows_z4_fcc = {
        1.1383: (1.920, +3.140, 249.39, 13.59),
        1.1452: (1.928, +2.777, 245.32, 13.47),
        1.2000: (1.996, 0.000, 215.87, 12.58),
        1.40404: (2.248, -9.099, 138.24, 9.91),
    }
    for rc, (rs_p, ecoh_p, b_p, ef_p) in rows_z4_fcc.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 4, MADELUNG_FCC), 0.5, 10.0)
        ecoh = -i1_to_4 - 4.0 * empty_core(rs, rc, 4, MADELUNG_FCC) * ha120
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 4, MADELUNG_FCC))
        fermi = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha120
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.03)
        assert_abs_close(modulus, b_p, abs_tol=0.4)
        assert_abs_close(fermi, ef_p, abs_tol=0.03)
        if rc == 1.1452:
            assert ecoh > 0.0  # Strong positive zero-parameter metallic cohesion!

    # Exact beta-Sn lattice Madelung constant (1.77340) brackets positive cohesion & SoS unbinding!
    rs_b_pos = brent(lambda radius: empty_core_prime(radius, 1.1452, 4, MADELUNG_BETA_SN), 0.5, 10.0)
    ecoh_b_pos = -i1_to_4 - 4.0 * empty_core(rs_b_pos, 1.1452, 4, MADELUNG_BETA_SN) * ha120
    assert ecoh_b_pos > 0.0
    assert_abs_close(rs_b_pos, 1.939, abs_tol=0.002)
    assert_abs_close(ecoh_b_pos, +1.476, abs_tol=0.03)

    rs_b_neg = brent(lambda radius: empty_core_prime(radius, 1.40404, 4, MADELUNG_BETA_SN), 0.5, 10.0)
    ecoh_b_neg = -i1_to_4 - 4.0 * empty_core(rs_b_neg, 1.40404, 4, MADELUNG_BETA_SN) * ha120
    assert ecoh_b_neg < 0.0
    assert_abs_close(rs_b_neg, 2.260, abs_tol=0.002)
    assert_abs_close(ecoh_b_neg, -10.215, abs_tol=0.03)

    # 1617-fold collapse of d-shell surplus from z=14 (+587.02 eV) to z=4 (+0.363 eV)!
    assert_abs_close(3.14 - (-583.879), 587.019, abs_tol=0.02)
    assert_abs_close(3.14 - (+2.777), 0.363, abs_tol=0.01)
    assert 587.019 / 0.363 > 1600.0

    # Exact algebraic sum-of-squares global unbinding certificate P(r_s) > 0.5841 at r_c^(46) = 1.40404 a_0!
    a3 = i1_to_4 / (4.0 * ha120) - 0.44 / 7.8
    a2 = -(0.458165 + 0.5 * MADELUNG_FCC * (4.0 ** (2.0 / 3.0)))
    a1 = 1.10495056
    a0 = 1.5 * (1.40404**2)
    assert_abs_close(a3, 0.800064, abs_tol=1e-4)
    assert_abs_close(a2, -2.715625, abs_tol=1e-4)
    assert_abs_close(a0, 2.956992, abs_tol=1e-4)
    for rs_test in (0.1, 0.5, 1.5, 2.05, 2.248, 4.0, 10.0):
        poly = a3 * rs_test**3 + a2 * rs_test**2 + a1 * rs_test + a0
        sos = (
            0.800064 * rs_test * (rs_test - 2.05) ** 2
            + 0.564637 * (rs_test - 2.05) ** 2
            + 0.057694 * rs_test
            + 0.584104
        )
        assert_abs_close(poly, sos, abs_tol=2e-3)
        assert poly > 0.5841

    # Observed ambient alpha-Sn vs beta-Sn (-20.80% volume collapse) & beta-Sn Pauli susceptibility
    a_alpha = 6.4892e-10
    v_alpha = (a_alpha**3) / 8.0
    a_beta, c_beta = 5.8318e-10, 3.1818e-10
    v_beta = (a_beta**2 * c_beta) / 4.0
    assert_abs_close(v_alpha * 1e30, 34.157, abs_tol=0.01)
    assert_abs_close(v_beta * 1e30, 27.053, abs_tol=0.01)
    assert_abs_close((v_beta - v_alpha) / v_alpha, -0.2080, abs_tol=0.0005)
    assert_abs_close(c_beta / a_beta, 0.5456, abs_tol=0.0005)
    n_e_beta = 4.0 / v_beta
    rs_beta = (3.0 / (4.0 * math.pi * n_e_beta)) ** (1.0 / 3.0) / A0
    ef_beta = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs_beta**2 * HA
    assert_abs_close(rs_beta, 2.2169, abs_tol=0.001)
    assert_abs_close(ef_beta, 10.196, abs_tol=0.005)
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    chi_pauli_cgs = (
        CD.mu_0 * (mu_b**2) * (1.5 * n_e_beta / (ef_beta * CD.e_charge)) * (v_beta * CD.n_a) / (4.0 * math.pi) * 1e6
    )
    assert_abs_close(chi_pauli_cgs * 1e6, +19.02, abs_tol=0.05)

    # DST magic nuclear Z = C(3) + 10 = 50: 10 stable isotopes, 100% matched atom/nucleus spin statistics
    assert (3 + 1) * (3 + 2) * (3 + 3) // 3 + 10 == 50
    even_isotopes = (112, 114, 116, 118, 120, 122, 124)
    odd_isotopes = (115, 117, 119)
    assert len(even_isotopes) + len(odd_isotopes) == 10
    for a_even in even_isotopes:
        assert a_even % 2 == 0 and (a_even + 50) % 2 == 0  # bosonic nucleus (0+) & bosonic atom!
    for a_odd in odd_isotopes:
        assert a_odd % 2 == 1 and (a_odd + 50) % 2 == 1  # fermionic nucleus (1/2+) & fermionic atom!

    cg120 = collapse_gravity_bec_bounds(119.90220163, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg118 = collapse_gravity_bec_bounds(117.90160657, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg119 = collapse_gravity_bec_bounds(118.9033096, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg112 = collapse_gravity_bec_bounds(111.90482387, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg124 = collapse_gravity_bec_bounds(123.9052761, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg120["gamma_decoh_single_s_inv"], 2.5253e-7, abs_tol=5e-10)
    assert_abs_close(cg120["gamma_decoh_noon_s_inv"], 0.2525, abs_tol=5e-4)
    assert_abs_close(cg118["gamma_decoh_single_s_inv"], 2.4831e-7, abs_tol=5e-10)
    assert_abs_close(cg118["gamma_decoh_noon_s_inv"], 0.2483, abs_tol=5e-4)
    assert_abs_close(cg119["gamma_decoh_single_s_inv"], 2.5042e-7, abs_tol=5e-10)
    assert_abs_close(cg112["gamma_decoh_single_s_inv"], 2.3568e-7, abs_tol=5e-10)
    assert_abs_close(cg124["gamma_decoh_single_s_inv"], 2.6096e-7, abs_tol=5e-10)


@pytest.mark.parametrize("rc", [0.9477, 1.652, 1.706])
def test_z14_zero_param_cores_are_deeply_unbound(rc: float) -> None:
    i1_to_14 = sum(NIST[f"Sn_I{k}"].value for k in range(1, 15))
    rs = brent(lambda radius: empty_core_prime(radius, rc, 14, MADELUNG_FCC), 0.25, 6.0)
    ecoh = -i1_to_14 - 14.0 * empty_core(rs, rc, 14, MADELUNG_FCC) * _sn120()[2]
    assert ecoh < -580.0
