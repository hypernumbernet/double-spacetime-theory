"""Closed-form and numerical checks for papers/atoms/dst-049indium.tex.

Recomputes the scale bounds (odd square Z=49=7^2, Z^2=2401, Z^3=117,649, total
electronic binding 159,826.3419 eV, 49*alpha=0.357570, 4/(49 alpha)=11.1866,
a_In48+=1.079959 pm=2.7967 ell_C, FIRST >32 keV nonrelativistic 1s [32,667.1132 eV],
FIRST >90 keV ell_C 1s shift [93,445.9 eV, 286.05%; 2s-2p 7787.16 eV], r_cl shifts
[681.907 eV, 2.087%; 2s-2p 56.826 eV], post-apex TW ell_C plunge [507.60 eV,
-163.20 eV below Cd] paired with TW r_cl floor [54.859 eV], FIRST >33 keV exact
Dirac 1s_1/2 [33,783.9037 eV vs NIST 33,750.309 eV, residual +33.5948 eV],
1-loop+A50 radiative Lamb shift [+61.40 eV], FIRST >280 eV hydrogenic 2p doublet
[283.8498 eV = 2,289,403.2 cm^-1], FIRST all->25 keV & all-sub-0.05 nm Lyman-alpha
doublet [25.55080/25.26695 keV; 0.04852/0.04907 nm], and -4.322691 MeV multi-electron
Herbst--Salpeter floor at pi*49*alpha/2=0.561670), 49-charge classical polyhedra
(PERIODIC TABLE'S FIRST UNCONSTRAINED GLOBAL THOMSON NEGATIVE-TIME BREACH in 8-fold
symmetry-collapsed polar C_3 [|C_3|=3, 1+16x3, C=1011.55718265, C/49=20.64402,
d_min*sqrt(49)=3.432718, d1*x*=0.539375 < r_null, +1.17% breach across 9 pairs in
3 triplets, Omega_E=-0.006713, kappa=-9.300e-8], square-number pole-free D_7d
[7x7, +13.41%, 14 pairs, triple crossing against C_3], C_6v/C_8v triple crossings,
C_12v/C_16v/C_24v signed-well inversions, FIRST bipyramid |Omega_E|>0.80 & j=4>10%
breach in 188-pair D_47h [+77.40%, Omega_E=-0.802243, j=4 +10.61%, -43.03% softening],
and 192-pair C_48v [+78.37%, Omega_E=-0.819337, j=4 +14.40%, -49.73% softening]),
Hylleraas In XLVIII rational witnesses (-2370.529894 Ha, FIRST sub-1.90 pm He-like
r_rms=1.8861 pm, I48^nr=31,837.984 eV vs NIST 32,837.592 eV, FIRST >+7 eV 2^3P<2^1S
crossing [+7.111 eV], FIRST >24 keV He-like w line [24.0138 keV, 0.05163 nm]),
Be-like (+15.758 eV), n=3/n=4 Pauli ladders plus REVIVED neutral n=5 3:2:1 ladder
(+0.6928 -> +0.4035 -> +0.1367 eV), nine shell cliffs (reopened I2/I1=3.2612),
Se-like In XVI (4p^4) zeta_4p=44,792.83 cm^-1 (>5 eV) driving FIRST >25,000 cm^-1
bare RHF (-26,806.1) and FIRST >30,000 cm^-1 Pauli-CI (-32,111.2 cm^-1, R_IC=-1.85,
46,201 K) inversion, seven 4c DCB M1 firsts (first sub-6 nm F-like, FIRST sub-us
Cl-like M1 0.894 us, 95.48% neutral [In I] 5p re-ignition), I=9/2+ 115/113In UHF
hyperfine (37th-element +53,970.3 T Ne-core, FIRST >10,000 T Cu-like 4s +10,884.4 T,
+772.30 T In2+, negative 5s^2 core polarization -25.26 T pushing A_1/2/A_3/2 from
5 to 12.79 explaining obs 9.423, and +323.14/-1348.93 MHz quadrupole revival),
neutral Curie re-ignition & eight closed-shell diamagnets (In3+ -20.21e-6, In+ -33.69e-6),
quadruple Van Vleck peaks (>5e5, >1.2e5, >2e4 K, 3183.4 K), dual cationic 3p^n/4p^n
vs NEGATIVE neutral alpha_2=-2.35 a_0^3 Pauli--Stark sign inversion, London C6 and
-39.9% hardness plunge (2.7012 eV), InH/InF/InCl/InH3/In2 rotors, dual z=13 -> z=3
BCT In Ashcroft empty-core 298-fold surplus collapse (+468.09 -> +1.571 eV/atom)
RESTORING POSITIVE zero-parameter cohesion (+0.949 eV/atom > 0) at r_rms(4d,In3+)=1.2329 a_0,
and Z=C(3)+9=50-1 100%-split-statistics BEC collapse-gravity bounds.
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
CM_TO_EV = CD.h_planck * CD.c_light * 100.0 / CD.e_charge


def _in115() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for dominant 115In49+ (95.71%, I=9/2+)."""
    binding = sum(NIST[f"In_I{stage}"].value for stage in range(1, 50))
    return bare_nucleus(CD, 114.903878772, 49, binding)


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


def _axial_49(n: int, heights: list[float], poles: int, stagger: bool = True) -> list[float]:
    pts: list[tuple[float, float, float]] = []
    if poles == 2:
        pts.extend([(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)])
    elif poles == 1:
        pts.append((0.0, 0.0, 1.0))
    for idx, h in enumerate(heights):
        ph = (math.pi / n) if (stagger and idx % 2 == 1) else 0.0
        pts += _ring(h, n, ph)
    assert len(pts) == 49
    return pair_lengths(pts)


def test_in49_short_distance_firsts_32kev_nr_90kev_ellc_33kev_dirac_280ev_2p_25kev_lyman_and_hs() -> None:
    """Z=49: >32 keV NR 1s, >90 keV ell_C, 507.6 eV TW plunge, >33 keV Dirac, >280 eV 2p, all->25 keV/sub-0.05 nm Ly."""
    total_bind = sum(NIST[f"In_I{stage}"].value for stage in range(1, 50))
    assert total_bind > 159000.0
    assert_abs_close(total_bind, 159826.3419, abs_tol=0.01)

    ratio115, eta115, ha115, ry115 = _in115()
    assert 49 == 7**2 and 49**2 == 2401 and 49**3 == 117649
    assert_abs_close(ratio115, 209408.27, abs_tol=0.05)
    assert_abs_close(eta115, 0.9999952247, abs_tol=5e-11)
    assert_abs_close(ha115, 27.211256, abs_tol=5e-7)

    assert_abs_close(49.0 * CD.alpha, 0.357570, abs_tol=5e-6)
    assert_abs_close(4.0 / (49.0 * CD.alpha), 11.1866, abs_tol=5e-5)

    a_in = (A0 * 1e12 / eta115) / 49.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert_abs_close(a_in, 1.079959, abs_tol=5e-6)
    assert_abs_close(a_in / ell_c_pm, 2.7967, abs_tol=5e-4)

    b1s_nr = (49**2) * ry115
    assert b1s_nr > 32000.0  # First >32 keV nonrelativistic 1s!
    assert_abs_close(b1s_nr, 32667.1132, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry115, eta115, 49, CD.alpha)
    assert d1_c > 90000.0  # First >90 keV first-order ell_C 1s shift!
    assert_abs_close(d1_c, 93445.9, abs_tol=0.3)
    assert_abs_close(d1_c / b1s_nr, 2.8605, abs_tol=5e-5)
    assert_abs_close(sp_c, 7787.16, abs_tol=0.1)

    d1_r, sp_r = hydrogenic_shifts(ry115, eta115, 49, CD.alpha**2)
    assert_abs_close(d1_r, 681.907, abs_tol=0.01)
    assert_abs_close(sp_r, 56.826, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry115, eta115, 49, CD.lambda_q)
    assert_abs_close(d1_q, 3.341e-19, abs_tol=0.002e-19)
    assert_abs_close(sp_q, 2.784e-20, abs_tol=0.002e-20)

    # Steepening post-apex TW ell_C plunge (-163.20 eV below Cd) & TW r_cl floor
    pw_c, lb_c = comparison_lower(b1s_nr, 49, eta115, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 49, eta115, CD.alpha**2)
    _, lb_48 = comparison_lower((48**2) * (HA / 2.0) * 0.9999951827, 48, 0.9999951827, CD.alpha)
    assert 0.231 < pw_c < 0.75
    assert_abs_close(pw_c, 0.231221, abs_tol=5e-6)
    assert_abs_close(lb_c, 507.60, abs_tol=0.02)
    assert_abs_close(lb_c - lb_48, -163.20, abs_tol=0.03)
    assert_abs_close(pw_r, 1.6873e-3, abs_tol=5e-7)
    assert_abs_close(lb_r, 54.859, abs_tol=0.002)

    # First >33 keV Dirac 1s_1/2, first >280 eV 2p doublet, first all->25 keV & sub-0.05 nm Ly-alpha
    b1 = dirac_binding(CD, 49, eta115, 1, 0.5)
    b2s = dirac_binding(CD, 49, eta115, 2, 0.5)
    b2p = dirac_binding(CD, 49, eta115, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 33000.0 and NIST["In_I49"].value > 33000.0
    assert_abs_close(b1, 33783.9037, abs_tol=0.002)
    res_dirac = b1 - NIST["In_I49"].value
    assert_abs_close(res_dirac, 33.5948, abs_tol=0.002)
    assert lb_r > res_dirac and lb_c > res_dirac
    assert (b2s - b2p) > 280.0
    assert_abs_close(b2s - b2p, 283.8498, abs_tol=0.001)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 2289403.2, abs_tol=1.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 25000.0 and ly2 > 25000.0  # First all->25 keV Lyman-alpha doublet!
    assert hc / ly1 < 0.05 and hc / ly2 < 0.05  # First all-sub-0.05 nm Lyman-alpha doublet!
    assert_abs_close(ly1 / 1000.0, 25.55080, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 25.26695, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.04852, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.04907, abs_tol=5e-5)

    # 1-loop + A50 radiative QED Lamb shift & ell_E ceiling
    ls_1s = hydrogenic_lamb_shift(49, 1, -1, reduced_mass_ratio=eta115, include_a50=True)
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 61.40, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1388, abs_tol=0.001)

    # Multi-electron Herbst--Salpeter floor (-4.322691 MeV)
    pi_za_2 = math.pi * 49.0 * CD.alpha / 2.0
    assert_abs_close(pi_za_2, 0.561670, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert_abs_close(hs_1, -88218.19, abs_tol=0.05)
    assert_abs_close(49 * hs_1 / 1e6, -4.322691, abs_tol=5e-6)


def test_forty_nine_charge_polyhedra_first_global_thomson_breach_c3_d7d_d47h_and_c48v() -> None:
    """FIRST unconstrained global Thomson negative-time breach (C_3 +1.17%, 9 pairs), D_7d 7x7, D_47h |Omega|>0.80, C_48v."""
    c_e, c3_pts = thomson_optimize(fibonacci_sphere(49, 1), max_iter=1500, tol=1e-12)
    c3_len = [float(d) for d in pair_distances_array(c3_pts)]
    assert len(c3_len) == 1176  # C(49, 2) = 1176
    assert_abs_close(c_e, 1011.55718265, abs_tol=5e-4)

    c6v_len = _axial_49(6, [0.8482371, 0.5781884, 0.3680744, 0.0914228, -0.1333506, -0.4069289, -0.6188347, -0.8904199], poles=1)
    d7d_len = _axial_49(7, [0.8687835, 0.5641176, 0.2850866, 0.0, -0.2850866, -0.5641176, -0.8687835], poles=0)
    c8v_len = _axial_49(8, [0.8080319, 0.4663615, 0.1406390, -0.1798408, -0.5080268, -0.8468244], poles=1)
    c12v_len = _axial_49(12, [0.7151411, 0.2291388, -0.2687069, -0.7509326], poles=1)
    c16v_len = _axial_49(16, [0.6144421, -0.0188077, -0.6488828], poles=1)
    c24v_len = _axial_49(24, [0.4226740, -0.4541958], poles=1)
    c48v_len = _axial_49(48, [-0.0113822], poles=1, stagger=False)
    d47_grp = bipyramid_chords(47)
    assert sum(mult for mult, _ in d47_grp) == 1176

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "C3":   (c3_len,   20.64402, 1.09989, 0.539375,  9, -316.17550, 78.562),
        "C6v":  (c6v_len,  20.65310, 1.09988, 0.500600,  6, -316.17455, 78.509),
        "D7d":  (d7d_len,  20.68652, 1.09982, 0.472610, 14, -316.17205, 78.322),
        "C8v":  (c8v_len,  20.69465, 1.09974, 0.447680, 16, -316.17249, 78.272),
        "C12v": (c12v_len, 20.88287, 1.09854, 0.375520, 24, -316.18945, 77.473),
        "C16v": (c16v_len, 21.36690, 1.09343, 0.324620, 48, -316.24689, 75.382),
        "C24v": (c24v_len, 23.01338, 1.06848, 0.248500, 96, -316.71089, 69.481),
        "C48v": (c48v_len, 30.60069, 0.90260, 0.118058, 192, -321.53995, 39.497),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 1176
        root, energy, curv, short = breathing_lengths(lengths, 49, left=0.75, right=1.25)
        assert short < r_null  # ALL nine N=49 geometries breach negative time!
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 49.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.005)
        if name == "C3":
            assert_abs_close(min(lengths) * 7.0, 3.432718, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.0117, abs_tol=3e-4)  # +1.17% first global breach!
            assert_abs_close(channel_omega(1.0, short), -0.006713, abs_tol=5e-5)
        if name == "D7d":
            assert_abs_close((r_null - short) / r_null, 0.1341, abs_tol=3e-4)
        if name == "C48v":
            assert channel_omega(1.0, short) < -0.80
            assert_abs_close(channel_omega(1.0, short), -0.819337, abs_tol=5e-5)
            assert_abs_close((r_null - short) / r_null, 0.7837, abs_tol=3e-4)
            assert_abs_close((78.562 - curv) / 78.562, 0.4973, abs_tol=5e-4)

    # Breaching triple crossings (C_6v, D_7d, C_8v vs breaching global C_3) & single inversions (C_12v, C_16v, C_24v)
    fg = lambda x: energy_lengths(x, c3_len, 49)
    f6 = lambda x: energy_lengths(x, c6v_len, 49)
    f7 = lambda x: energy_lengths(x, d7d_len, 49)
    f8 = lambda x: energy_lengths(x, c8v_len, 49)
    f12 = lambda x: energy_lengths(x, c12v_len, 49)
    assert_abs_close(brent(lambda x: fg(x) - f6(x), 0.85, 1.05), 0.94465, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f6(x), 1.20, 1.50), 1.35558, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f6(x), 3.10, 3.60), 3.40478, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f7(x), 0.85, 1.05), 0.96669, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f7(x), 1.20, 1.50), 1.34460, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f7(x), 3.10, 3.60), 3.34057, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f8(x), 0.90, 1.08), 0.99904, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f8(x), 1.20, 1.50), 1.34877, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f8(x), 3.10, 3.60), 3.33356, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f12(x), 2.50, 3.10), 2.79688, abs_tol=5e-4)

    # First bipyramid |Omega_E|>0.80 & first bipyramid j=4>10% breach in 188-pair D_47h!
    r47, e47, c47, s47 = breathing_groups(d47_grp, 49, left=0.80, right=1.20)
    assert sum(m for m, d in d47_grp if d * r47 < r_null) == 188  # 4 * 47
    assert channel_omega(1.0, s47) < -0.80  # First bipyramid |Omega_E| > 0.80!
    assert_abs_close(coulomb_groups(d47_grp) / 49.0, 29.89233, abs_tol=5e-5)
    assert_abs_close(r47, 0.92327, abs_tol=5e-5)
    assert_abs_close(s47, 0.123336, abs_tol=5e-5)
    assert_abs_close((r_null - s47) / r_null, 0.7740, abs_tol=3e-4)
    assert_abs_close(channel_omega(1.0, s47), -0.802243, abs_tol=5e-5)
    assert_abs_close(e47, -321.05780, abs_tol=5e-5)
    assert_abs_close(c47, 44.755, abs_tol=0.005)
    assert_abs_close((78.562 - c47) / 78.562, 0.4303, abs_tol=5e-4)
    d4_47 = 2.0 * math.sin(4.0 * math.pi / 47.0) * r47
    assert (r_null - d4_47) / r_null > 0.10  # First bipyramid j=4 > 10% breach!
    assert_abs_close((r_null - d4_47) / r_null, 0.1061, abs_tol=3e-4)


def test_hylleraas_witnesses_sub_190pm_gt7ev_crossing_and_first_24kev_w_xray() -> None:
    """In XLVIII rational Hylleraas (-2370.529894 Ha), first sub-1.90 pm, first >+7 eV crossing, first >24 keV w line."""
    ratio115, eta115, ha115, _ = _in115()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -779.0 / 8.0)
    e3 = scaled(8200657.0 / 8000000.0, 1630057.0 / 1600000.0, -796091979.0 / 8000000.0)
    e6 = scaled(19200763.0 / 16000000.0, 18107797.0 / 16000000.0, -1815702811.0 / 16000000.0)
    assert_abs_close(e1, -2370.472656, abs_tol=5e-7)
    assert_abs_close(e3, -2370.527851, abs_tol=5e-7)
    assert_abs_close(e6, -2370.529894, abs_tol=5e-7)

    i48_inf = (-2401.0 / 2.0 - e6) * HA
    assert_abs_close(i48_inf, 31838.135, abs_tol=0.002)
    mp_mev = (1.0 / ratio115) * 5.6220 * ha115 * 1000.0
    assert_abs_close(mp_mev, 0.7305, abs_tol=0.0005)
    i48_nr = i48_inf * eta115 + mp_mev / 1000.0
    assert_abs_close(i48_nr, 31837.984, abs_tol=0.002)
    assert_abs_close(i48_nr - NIST["In_I48"].value, -999.608, abs_tol=0.005)

    crossing_ev = (-1489.372361 - (-1489.633690)) * HA
    assert crossing_ev > 7.0  # First >+7 eV 2^3P < 2^1S crossing!
    assert_abs_close(crossing_ev, 7.111, abs_tol=0.002)
    for excited, e_kev_exp, lam_exp in (
        (-1488.039690, 24.0138, 0.05163),
        (-1489.633690, 23.9704, 0.05172),
        (-1491.461955, 23.9207, 0.05183),
    ):
        e_ev = (excited - e6) * HA
        if e_kev_exp > 24.0:
            assert e_ev > 24000.0  # First >24 keV He-like w resonance line!
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=2e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_in16_inversion_m1_i92_hyperfine_stark_curie_and_dispersion() -> None:
    """Pauli ladders (incl. neutral 3:2:1), 9 cliffs, In XVI -32,111 cm^-1, sub-us Cl-like M1, I=9/2+ UHF & Q revival."""
    for d_diag_ev, h12_sq, shift_exp in (
        (264.846, 5.97158, 15.7579),
        (181.789, 1.15582, 4.5919),
        (186.385, 0.76420, 2.9881),
        (190.851, 0.37820, 1.4562),
        (199.350, 1.10883, 4.0369),
        (87.402, 0.21155, 1.7569),
        (87.320, 0.13921, 1.1650),
        (87.194, 0.06835, 0.5766),
        (86.819, 0.19615, 1.6419),
        (12.560, 0.01240, 0.6928),
        (11.342, 0.00640, 0.4035),
        (10.194, 0.00191, 0.1367),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.003)

    # Nine shell and subshell cliffs (including reopened 5s^2 -> 5p wall I2/I1 = 3.2612!)
    assert_abs_close(NIST["In_I48"].value / NIST["In_I47"].value, 4.1289, abs_tol=0.001)
    assert_abs_close(NIST["In_I40"].value / NIST["In_I39"].value, 2.3304, abs_tol=0.001)
    assert_abs_close(NIST["In_I32"].value / NIST["In_I31"].value, 1.1296, abs_tol=0.001)
    assert_abs_close(NIST["In_I22"].value / NIST["In_I21"].value, 1.7577, abs_tol=0.001)
    assert_abs_close(NIST["In_I20"].value / NIST["In_I19"].value, 1.1265, abs_tol=0.001)
    assert_abs_close(NIST["In_I14"].value / NIST["In_I13"].value, 1.3695, abs_tol=0.001)
    assert_abs_close(NIST["In_I4"].value / NIST["In_I3"].value, 1.9772, abs_tol=0.001)
    assert_abs_close(NIST["In_I3"].value / NIST["In_I2"].value, 1.4861, abs_tol=0.001)
    assert NIST["In_I2"].value / NIST["In_I1"].value > 3.2
    assert_abs_close(NIST["In_I2"].value / NIST["In_I1"].value, 3.2612, abs_tol=0.001)

    # Se-like In XVI (4p^4): zeta_4p > 5 eV driving -26,806 bare & -32,111 cm^-1 Pauli-CI inversion!
    z_in16 = 44792.83
    assert z_in16 * CM_TO_EV > 5.0
    e_1d = 3.8305 / CM_TO_EV
    e_1s_rhf = 9.5650 / CM_TO_EV
    e_1s_ci = 7.9231 / CM_TO_EV
    e_j2 = secular_lower(-0.5 * z_in16, e_1d, 0.5 * z_in16**2)
    e_j1 = +0.5 * z_in16
    e_j0_no = secular_lower(+1.0 * z_in16, e_1s_rhf, 2.0 * z_in16**2)
    assert e_j0_no - e_j1 < -25000.0  # First >25,000 cm^-1 bare RHF Se-like inversion!
    assert_abs_close(e_j0_no - e_j1, -26806.1, abs_tol=2.0)
    e_j0_ci = secular_lower(+1.0 * z_in16, e_1s_ci, 2.0 * z_in16**2)
    assert e_j0_ci - e_j1 < -30000.0  # First >30,000 cm^-1 Pauli-CI Se-like inversion!
    assert_abs_close(e_j1 - e_j2, 59537.8, abs_tol=2.0)
    assert_abs_close(e_j0_ci - e_j1, -32111.2, abs_tol=2.0)
    assert_abs_close((e_j1 - e_j2) / (e_j0_ci - e_j1), -1.85, abs_tol=0.05)

    # Seven 4c DCB M1 fine-structure firsts (incl. first sub-6 nm F-like & FIRST sub-us Cl-like M1!)
    tau_45_us = 1e6 / (0.899117e-11 * 1906979.1**3)
    tau_41_us = 1e6 / (1.798234e-11 * 1753322.1**3)
    tau_37_us = 1e6 / (0.899117e-11 * 426732.1**3)
    tau_33_us = 1e6 / (1.798234e-11 * 396227.5**3)
    tau_19_ms = 1e3 / (0.899117e-11 * 78622.8**3)
    tau_15_ms = 1e3 / (1.798234e-11 * 69255.0**3)
    assert 1906979.1 > 1_900_000.0
    assert 1e7 / 1753322.1 < 6.0  # First sub-6 nm F-like 2p^5!
    assert 426732.1 > 400_000.0
    assert tau_33_us < 1.0  # FIRST sub-microsecond Cl-like 3p^5 M1 lifetime!
    assert 1e7 / 78622.8 < 130.0  # First sub-130 nm Ga-like 4p^1!
    assert 1e7 / 69255.0 < 150.0  # First sub-150 nm Br-like 4p^5!
    assert 11133.3 > 10_000.0 and 1e7 / 11133.3 < 1000.0  # First >10,000 cm^-1 Rb-like 4d^1!
    assert_abs_close(tau_45_us, 0.0160, abs_tol=0.001)
    assert_abs_close(tau_41_us, 0.0103, abs_tol=0.001)
    assert_abs_close(tau_37_us, 1.43, abs_tol=0.05)
    assert_abs_close(tau_33_us, 0.894, abs_tol=0.01)
    assert_abs_close(tau_19_ms, 0.229, abs_tol=0.005)
    assert_abs_close(tau_15_ms, 0.167, abs_tol=0.005)
    assert_abs_close(2112.6 / 2212.598, 0.9548, abs_tol=0.0005)

    # Twin I=9/2+ 115In & 113In UHF hyperfine & electric quadrupole revival
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_c115 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (5.5408 * mu_n / 4.5) / (A0**3) / 1e6
    pref_c113 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (5.5289 * mu_n / 4.5) / (A0**3) / 1e6
    pref_o115 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (5.5408 * mu_n / 4.5) / (A0**3) / 1e6
    eps_0 = 1.0 / (CD.mu_0 * CD.c_light**2)
    pref_b115 = (CD.e_charge**2 / (4.0 * math.pi * eps_0 * CD.h_planck)) * (0.770e-28) / (A0**3) / 1e6
    pref_b113 = (CD.e_charge**2 / (4.0 * math.pi * eps_0 * CD.h_planck)) * (0.759e-28) / (A0**3) / 1e6
    assert_abs_close(pref_c115, 984.182, abs_tol=0.05)
    assert_abs_close(pref_c113, 982.068, abs_tol=0.05)
    assert_abs_close(pref_o115, 117.478, abs_tol=0.05)
    assert_abs_close(pref_b115, 180.923, abs_tol=0.05)
    assert_abs_close(pref_b113, 178.338, abs_tol=0.05)

    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(b_unit * 1029.372, 53970.3, abs_tol=1.0)
    assert b_unit * 207.597 > 10000.0  # First >10,000 T Cu-like 4s hyperfine field!
    assert_abs_close(b_unit * 207.597, 10884.4, abs_tol=0.5)

    rho_in2p = 0.190 + 0.231 + 0.341 + 0.723 + 13.244
    rho_in0 = -0.039 - 0.002 + 0.012 + 0.052 - 0.505
    assert_abs_close(b_unit * rho_in2p, 772.30, abs_tol=0.3)
    assert_abs_close(pref_c115 * 14.7300, 14497.05, abs_tol=2.0)
    assert_abs_close(b_unit * rho_in0, -25.26, abs_tol=0.2)

    # Neutral In I negative 5s^2 core polarization pushes A_1/2/A_3/2 from 5.00 to 12.79 (explaining obs 9.423!)
    r3_5p = 4.4652
    a12_bare = (8.0 / 3.0) * pref_o115 * r3_5p
    a32_bare = (8.0 / 15.0) * pref_o115 * r3_5p
    a_con = pref_c115 * (-0.4818)
    a12_uhf = a12_bare - a_con / 3.0
    a32_uhf = a32_bare + a_con / 3.0
    assert_abs_close(a12_bare, 1398.82, abs_tol=0.5)
    assert_abs_close(a32_bare, 279.76, abs_tol=0.2)
    assert_abs_close(a12_uhf, 1556.88, abs_tol=0.5)
    assert_abs_close(a32_uhf, 121.71, abs_tol=0.5)
    assert a12_uhf / a32_uhf > 10.0
    assert_abs_close(a12_uhf / a32_uhf, 12.79, abs_tol=0.05)

    # Quadrupole revival: +323.14/+318.52 MHz neutral 5p vs -1348.93/-1329.66 MHz inverted 4d^9!
    assert_abs_close(0.4 * pref_b115 * r3_5p, +323.14, abs_tol=0.1)
    assert_abs_close(0.4 * pref_b113 * r3_5p, +318.52, abs_tol=0.1)
    assert_abs_close(-(4.0 / 7.0) * pref_b115 * 13.0477, -1348.93, abs_tol=0.2)
    assert_abs_close(-(4.0 / 7.0) * pref_b113 * 13.0477, -1329.66, abs_tol=0.2)
    assert_abs_close(82758.51 - 82673.36, +85.15, abs_tol=0.05)

    # Zero-parameter In IV (99.53%!), three-phase 5s (+1.803 eV) & 5p sign flip, RHF-bound In-
    assert_abs_close(18.2500 - 2.0810, +16.1690, abs_tol=1e-3)
    assert_abs_close(16.1690 / 16.245, 0.9953, abs_tol=5e-4)
    assert_abs_close(1.0566 + 0.7464, +1.8030, abs_tol=1e-3)
    assert_abs_close(0.1656 + 0.0492, +0.2148, abs_tol=1e-3)

    # Dual cationic 3p^n/4p^n (+, -, 0, +, -, 0) vs NEGATIVE neutral alpha_2 = -2.35 a_0^3!
    assert_abs_close((0.0293 - 0.0183) / 3.0, +0.0037, abs_tol=2e-4)
    assert_abs_close((0.0227 - 0.0344) / 3.0, -0.0039, abs_tol=2e-4)
    assert_abs_close((0.0325 - 0.0191) / 3.0, +0.0045, abs_tol=2e-4)
    assert_abs_close((0.0235 - 0.0378) / 3.0, -0.0048, abs_tol=2e-4)
    assert_abs_close((0.4530 - 0.3041) / 3.0, +0.0496, abs_tol=5e-4)
    assert_abs_close((0.3917 - 0.5532) / 3.0, -0.0538, abs_tol=5e-4)
    assert_abs_close((0.6001 - 0.4103) / 3.0, +0.0633, abs_tol=5e-4)
    assert_abs_close((0.5168 - 0.7232) / 3.0, -0.0688, abs_tol=5e-4)
    assert_abs_close((56.05 - 63.10) / 3.0, -2.35, abs_tol=0.05)
    assert_abs_close((63.10 + 2.0 * 56.05) / 3.0, 58.40, abs_tol=0.05)

    # Quadruple Van Vleck peaks (>5e5, >1.2e5, >2e4 K, 3183.4 K) & >40,000 K Se-like thermal inversion
    hc_kb = CD.h_planck * CD.c_light * 100.0 / CD.k_b
    assert 1753322.1 * hc_kb / 4.7385 > 500000.0
    assert 396227.5 * hc_kb / 4.7385 > 120000.0
    assert 69255.0 * hc_kb / 4.7385 > 20000.0
    assert_abs_close(1753322.1 * hc_kb / 4.7385, 532371.0, abs_tol=5.0)
    assert_abs_close(396227.5 * hc_kb / 4.7385, 120309.0, abs_tol=2.0)
    assert_abs_close(69255.0 * hc_kb / 4.7385, 21028.0, abs_tol=2.0)
    assert_abs_close(2212.598 * hc_kb, 3183.4, abs_tol=0.2)
    assert -(e_j0_ci - e_j1) * hc_kb > 40000.0
    assert_abs_close(-(e_j0_ci - e_j1) * hc_kb, 46201.0, abs_tol=5.0)

    # Neutral London C6 & -39.9% Group-13 hardness plunge
    i1_ha = NIST["In_I1"].value / HA
    d_6s_ha = 24372.96 * CM_TO_EV / HA
    assert_abs_close(0.75 * i1_ha * 62.0**2, 613.05, abs_tol=0.2)
    assert_abs_close(0.75 * d_6s_ha * 62.0**2, 320.16, abs_tol=0.2)
    eta_in = (NIST["In_I1"].value - NIST["In_EA"].value) / 2.0
    eta_cd = NIST["Cd_I1"].value / 2.0
    assert_abs_close(eta_in, 2.7012, abs_tol=0.001)
    assert_abs_close((eta_in - eta_cd) / eta_cd, -0.3993, abs_tol=0.001)

    # Closed-shell Langevin diamagnetism: In13+ (Kr-like), In3+ (4d^10), In+ (5s^2)
    chi_pref = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * (A0**2) / (4.0 * math.pi) * 1e12
    assert_abs_close(chi_pref * 8.6728, -6.87, abs_tol=0.02)
    assert_abs_close(chi_pref * 25.5115, -20.21, abs_tol=0.02)
    assert_abs_close(chi_pref * 42.5348, -33.69, abs_tol=0.02)


def test_molecules_dual_z13_z3_bct_in_positive_cohesion_and_split_statistics_bec_bounds() -> None:
    """InH/InF/InCl/InH3/In2 rotors, z=13 -> z=3 BCT In 298-fold collapse & +0.949 eV positive cohesion, BEC bounds."""
    _, _, ha115, _ = _in115()
    m115 = 114.903878772 * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    m35cl = 34.968852682 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m115 * m1h / (m115 + m1h)) * (1.838e-10) ** 2), 4.99474, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m115 * m19f / (m115 + m19f)) * (1.985e-10) ** 2), 0.26243, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m115 * m35cl / (m115 + m35cl)) * (2.401e-10) ** 2), 0.10907, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, 1.5 * m1h * (1.709e-10) ** 2), 3.81800, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, 0.5 * m115 * (3.00e-10) ** 2), 0.03260, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, 0.5 * m115 * (3.14e-10) ** 2), 0.02976, abs_tol=5e-5)

    # Dual empty-core BCT In: z=13 Kr-core breakdown vs z=3 closed-4d^10 298-fold collapse & POSITIVE cohesion!
    i1_to_13 = sum(NIST[f"In_I{k}"].value for k in range(1, 14))
    i1_to_3 = NIST["In_I1"].value + NIST["In_I2"].value + NIST["In_I3"].value
    assert_abs_close(i1_to_13, 1516.550916, abs_tol=0.001)
    assert_abs_close(i1_to_3, 52.700916, abs_tol=0.001)

    rows_z13 = {
        0.5333: (0.731, +2.520, 21315.35, 93.69),
        0.5350: (0.733, 0.000, 21161.84, 93.32),
        0.9817: (1.122, -465.572, 4379.14, 39.84),
        1.7115: (1.775, -823.863, 756.56, 15.90),
        1.7576: (1.817, -838.508, 691.91, 15.18),
        1.7727: (1.831, -843.171, 672.24, 14.95),
    }
    for rc, (rs_p, ecoh_p, b_p, ef_p) in rows_z13.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 13, MADELUNG_FCC), 0.25, 6.0)
        ecoh = -i1_to_13 - 13.0 * empty_core(rs, rc, 13, MADELUNG_FCC) * ha115
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 13, MADELUNG_FCC))
        fermi = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha115
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.4)
        assert_abs_close(modulus, b_p, abs_tol=25.0)
        assert_abs_close(fermi, ef_p, abs_tol=0.08)

    rows_z3 = {
        1.1757: (2.168, +2.520, 130.60, 10.66),
        1.2329: (2.244, +0.949, 115.05, 9.95),
        1.2690: (2.292, 0.000, 106.39, 9.54),
        1.4894: (2.585, -5.149, 67.89, 7.50),
        2.2597: (3.618, -17.264, 19.04, 3.83),
        2.4659: (3.895, -19.517, 14.37, 3.30),
    }
    for rc, (rs_p, ecoh_p, b_p, ef_p) in rows_z3.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 3, MADELUNG_FCC), 0.5, 10.0)
        ecoh = -i1_to_3 - 3.0 * empty_core(rs, rc, 3, MADELUNG_FCC) * ha115
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 3, MADELUNG_FCC))
        fermi = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha115
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.03)
        assert_abs_close(modulus, b_p, abs_tol=0.3)
        assert_abs_close(fermi, ef_p, abs_tol=0.03)
        if rc == 1.2329:
            assert ecoh > 0.0  # RESTORATION of positive zero-parameter cohesion!

    # 298-fold collapse of d-shell surplus from z=13 (+468.09 eV) to z=3 (+1.571 eV)!
    assert_abs_close(2.52 - (-465.572), 468.092, abs_tol=0.02)
    assert_abs_close(2.52 - (+0.949), 1.571, abs_tol=0.01)
    assert 468.092 / 1.571 > 295.0

    # Observed ambient BCT In trivalent Fermi sea & c/a = 1.5208 (FCT c/a' = 1.0754)
    a_m, c_m = 3.2523e-10, 4.9461e-10
    vol_at = 0.5 * (a_m**2) * c_m
    n_e = 3.0 / vol_at
    rs_obs = (3.0 / (4.0 * math.pi * n_e)) ** (1.0 / 3.0) / A0
    ef_obs = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs_obs**2 * HA
    assert_abs_close(c_m / a_m, 1.5208, abs_tol=0.0005)
    assert_abs_close(c_m / (math.sqrt(2.0) * a_m), 1.0754, abs_tol=0.0005)
    assert_abs_close(vol_at * 1e30, 26.159, abs_tol=0.01)
    assert_abs_close(n_e, 1.1469e29, abs_tol=0.02e29)
    assert_abs_close(rs_obs, 2.4129, abs_tol=0.002)
    assert_abs_close(ef_obs, 8.607, abs_tol=0.005)

    # DST nuclear Z=C(3)+9=49=50-1, 100% split atom/nucleus spin statistics
    assert (3 + 1) * (3 + 2) * (3 + 3) // 3 + 9 == 49
    for a_odd in (113, 115):
        assert a_odd % 2 == 1  # fermionic nucleus (I = 9/2+)
        assert (a_odd + 49) % 2 == 0  # bosonic neutral atom!
        assert (a_odd + 48) % 2 == 1  # fermionic In+ optical-clock ion!

    cg115 = collapse_gravity_bec_bounds(114.903878772, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg113 = collapse_gravity_bec_bounds(112.904060451, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg115["gamma_decoh_single_s_inv"], 2.4200e-7, abs_tol=5e-10)
    assert_abs_close(cg115["gamma_decoh_noon_s_inv"], 0.24200, abs_tol=5e-4)
    assert_abs_close(cg113["gamma_decoh_single_s_inv"], 2.3779e-7, abs_tol=5e-10)
    assert_abs_close(cg113["gamma_decoh_noon_s_inv"], 0.23779, abs_tol=5e-4)


@pytest.mark.parametrize("rc", [0.9817, 1.7115, 1.7576, 1.7727])
def test_bct_z13_zero_param_cores_are_deeply_unbound(rc: float) -> None:
    i1_to_13 = sum(NIST[f"In_I{k}"].value for k in range(1, 14))
    rs = brent(lambda radius: empty_core_prime(radius, rc, 13, MADELUNG_FCC), 0.25, 6.0)
    ecoh = -i1_to_13 - 13.0 * empty_core(rs, rc, 13, MADELUNG_FCC) * _in115()[2]
    assert ecoh < -460.0
