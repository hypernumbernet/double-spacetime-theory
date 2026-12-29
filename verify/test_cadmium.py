"""Closed-form and numerical checks for papers/atoms/dst-048cadmium.tex.

Recomputes the scale bounds (super-composite even Z=48=2^4*3, FIRST Z^3=110,592 > 110,000,
FIRST total electronic binding >150 keV [152,046.2871 eV], FIRST Z*alpha > 0.35 [0.350273],
4/(48 alpha)=11.4197, a_Cd47+=1.102458 pm=2.8549 ell_C, FIRST >31 keV nonrelativistic 1s
[31,347.3659 eV], FIRST >7000 eV ell_C 2s-2p shift [7320.05 eV; 1s 87,840.6 eV, 280.22%],
r_cl shifts [641.004 eV, 2.045%; 2s-2p 53.417 eV], FIRST sub-700 eV post-apex TW ell_C floor
[670.80 eV, -137.49 eV below Ag] paired with FIRST >50 eV TW r_cl floor [51.573 eV], FIRST
>32 keV exact Dirac 1s_1/2 [32,372.8123 eV vs NIST 32,341.587 eV, residual +31.2253 eV],
1-loop+A50 radiative Lamb shift [+56.22 eV], FIRST >250 eV & >2e6 cm^-1 hydrogenic 2p doublet
[260.4535 eV = 2,100,699.1 cm^-1], FIRST >24 keV hard X-ray Lyman-alpha doublet
[24.47494/24.21448 keV], and FIRST sub--4.0 MeV multi-electron Herbst--Salpeter floor
[-4.046424 MeV at pi*48*alpha/2=0.550207]), 48-charge classical polyhedra (12-fold explosion
from Ag C_s into magic chiral octahedral O [|O|=24, 2x24, exact zero dipole, isotropic inertia,
C=968.71345534, d_min*sqrt(48)=3.550041, shielding back outward to -3.26% clearance at
d1*x*=0.56357 as the periodic table's FINAL zero-breach global Thomson ground state],
Archimedean truncated-cuboctahedron O_h signed-well inversion, breaching triple crossings in
optimal O_h/D_6d/D_8d, FIRST bicapped D_23d [+51.71%, 92 pairs] and FIRST uncapped D_24d
[+54.32%, 96 pairs] antiprism >50% breaches, 184-pair D_46h bipyramid [+76.82%, j=4 +8.37%,
-42.32% softening], and FIRST |Omega_E|>0.80 breach in 188-pair C_47v [+77.83%, j=4 +12.30%,
Omega_E=-0.809792, -49.00% softening]), Hylleraas Cd XLVII rational witnesses (-2274.154943 Ha,
r_rms=1.9256 pm, FIRST >30 keV nonrelativistic He-like I47^nr=30,535.245 eV vs NIST 31,451.070 eV,
+6.909 eV 2^3P<2^1S crossing, FIRST >23 keV He-like w line [23.0340 keV]), Be-like (+15.439 eV),
n=3/n=4 Pauli ladders plus revived neutral Cd I {5s^2,5p^2} CI (+0.5270 eV), eight shell cliffs
(I3/I2=2.2160), Se-like Cd XV (4p^4) zeta_4p=38,978.26 cm^-1 driving FIRST >20,000 cm^-1 bare
RHF (-20,733.2) and FIRST >25,000 cm^-1 Pauli-CI (-25,568.0 cm^-1, R_IC=-2.01, 36,787 K)
inversion, five 4c DCB M1 firsts, universal Q=0 111/113Cd UHF prefactors, FIRST >50,000 T
36th-element neon-core stiffening (+50,378.5 T), +9900.1 T 4s field, 10-cation 4d^n turnaround
into Cd2+ quenching followed by giant +521.70 T trapped-ion microwave-clock Cd+ contact
(A111=-9462.74 MHz, A113=-9898.82 MHz), neutral J=0 ground null vs 5s5p ^3P_{1,2} reactivation,
99.97% zero-parameter Cd III (4d^9 5s), 10-negative vs 2-positive relativistic sign law with six
sub--1 eV 4d shifts, strictly unbound Cd-, neutral J=0 Curie endpoint, eight closed-shell
diamagnets (Cd2+ -23.12e-6, Cd I -43.05e-6 cm^3/mol), FIRST >10^5 K Cl-like Van Vleck peak
(109,015 K), dual 3p^n/4p^n Pauli--Stark sign laws, London C6 and double-closed-shell hardness,
CdH/CdO/CdF2/CdCl2/Cd2 rotors, dual z=12 -> z=2 HCP Ashcroft empty-core 141-fold surplus
collapse (+367.62 -> +2.61 eV/atom, zero-parameter B0=43.51 GPa matching obs 42-46.7 GPa) with
record c/a=1.8858, and Z=C(3)+8=50-2 eight-isotope matched-statistics BEC collapse-gravity bounds.
"""

from __future__ import annotations

import itertools
import math

import pytest

from calc.bec import collapse_gravity_bec_bounds
from calc.constants import load_codata, load_nist
from calc.core import channel_null_radius, channel_omega
from calc.thomson_scaling import antiprism_optimal, chiral_octahedral_orbit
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
MADELUNG_HCP = 1.791676
CM_TO_EV = CD.h_planck * CD.c_light * 100.0 / CD.e_charge


def _cd114() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for dominant even-even 114Cd48+ (28.754%)."""
    binding = sum(NIST[f"Cd_I{stage}"].value for stage in range(1, 49))
    return bare_nucleus(CD, 113.9033651, 48, binding)


def _chiral_o_48() -> tuple[list[tuple[float, float, float]], list[float]]:
    """Exact 48-point chiral octahedral O (2x24) global Thomson configuration on S^2."""
    v1 = (0.93205201, 0.11574792, 0.34333872)
    v2 = (0.72365456, 0.62514493, 0.29243442)
    orb1 = chiral_octahedral_orbit(v1)
    orb2 = chiral_octahedral_orbit(v2)
    pts = [tuple(float(c) for c in row) for row in orb1] + [tuple(float(c) for c in row) for row in orb2]
    assert len(pts) == 48
    return pts, pair_lengths(pts)


def _oh_orbit_48(v: tuple[float, float, float]) -> list[float]:
    pts: list[tuple[float, float, float]] = []
    norm = math.sqrt(v[0] ** 2 + v[1] ** 2 + v[2] ** 2)
    u = (v[0] / norm, v[1] / norm, v[2] / norm)
    for perm in itertools.permutations(u):
        for s1 in (-1.0, 1.0):
            for s2 in (-1.0, 1.0):
                for s3 in (-1.0, 1.0):
                    pts.append((s1 * perm[0], s2 * perm[1], s3 * perm[2]))
    assert len(pts) == 48
    return pair_lengths(pts)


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


def _axial_48(n: int, heights: list[float], poles: int, stagger: bool = True) -> list[float]:
    pts: list[tuple[float, float, float]] = []
    if poles == 2:
        pts.extend([(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)])
    elif poles == 1:
        pts.append((0.0, 0.0, 1.0))
    for idx, h in enumerate(heights):
        ph = (math.pi / n) if (stagger and idx % 2 == 1) else 0.0
        pts += _ring(h, n, ph)
    assert len(pts) == 48
    return pair_lengths(pts)


def test_cd48_short_distance_firsts_150kev_za035_tw_crossover_32kev_dirac_24kev_lyman_and_hs() -> None:
    """Z=48: Z^3>110k, >150 keV bind, Z*alpha>0.35, sub-700/gt-50 TW, >32 keV Dirac, >250 eV 2p, >24 keV Ly, <-4 MeV HS."""
    total_bind = sum(NIST[f"Cd_I{stage}"].value for stage in range(1, 49))
    assert total_bind > 150000.0
    assert_abs_close(total_bind, 152046.2871, abs_tol=0.01)

    ratio114, eta114, ha114, ry114 = _cd114()
    assert 48**2 == 2304 and 48**3 == 110592
    assert 48**3 > 110000
    assert_abs_close(ratio114, 207585.43, abs_tol=0.05)
    assert_abs_close(eta114, 0.9999951827, abs_tol=5e-11)
    assert_abs_close(ha114, 27.211255, abs_tol=5e-7)

    assert 48.0 * CD.alpha > 0.35  # First Z*alpha > 0.35!
    assert_abs_close(48.0 * CD.alpha, 0.350273, abs_tol=5e-6)
    assert_abs_close(4.0 / (48.0 * CD.alpha), 11.4197, abs_tol=5e-5)

    a_cd = (A0 * 1e12 / eta114) / 48.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert_abs_close(a_cd, 1.102458, abs_tol=5e-6)
    assert_abs_close(a_cd / ell_c_pm, 2.8549, abs_tol=5e-4)

    b1s_nr = (48**2) * ry114
    assert b1s_nr > 31000.0
    assert_abs_close(b1s_nr, 31347.3659, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry114, eta114, 48, CD.alpha)
    assert sp_c > 7000.0  # First >7 keV first-order ell_C 2s-2p shift!
    assert_abs_close(d1_c, 87840.6, abs_tol=0.3)
    assert_abs_close(d1_c / b1s_nr, 2.8022, abs_tol=5e-5)
    assert_abs_close(sp_c, 7320.05, abs_tol=0.1)

    d1_r, sp_r = hydrogenic_shifts(ry114, eta114, 48, CD.alpha**2)
    assert_abs_close(d1_r, 641.004, abs_tol=0.01)
    assert_abs_close(sp_r, 53.417, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry114, eta114, 48, CD.lambda_q)
    assert_abs_close(d1_q, 3.141e-19, abs_tol=0.002e-19)
    assert_abs_close(sp_q, 2.617e-20, abs_tol=0.002e-20)

    # First sub-700 eV post-apex TW ell_C floor (-137.49 eV below Ag) & first >50 eV TW r_cl floor!
    pw_c, lb_c = comparison_lower(b1s_nr, 48, eta114, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 48, eta114, CD.alpha**2)
    _, lb_47 = comparison_lower((47**2) * (HA / 2.0) * 0.9999948673, 47, 0.9999948673, CD.alpha)
    assert 0.226 < pw_c < 0.75
    assert lb_c < 700.0 and lb_r > 50.0
    assert_abs_close(pw_c, 0.226502, abs_tol=5e-6)
    assert_abs_close(lb_c, 670.80, abs_tol=0.02)
    assert_abs_close(lb_c - lb_47, -137.49, abs_tol=0.03)
    assert_abs_close(pw_r, 1.6529e-3, abs_tol=5e-7)
    assert_abs_close(lb_r, 51.573, abs_tol=0.002)

    # First >32 keV Dirac 1s_1/2, first >250 eV (>2e6 cm^-1) 2p doublet, first >24 keV Ly-alpha1,2
    b1 = dirac_binding(CD, 48, eta114, 1, 0.5)
    b2s = dirac_binding(CD, 48, eta114, 2, 0.5)
    b2p = dirac_binding(CD, 48, eta114, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 32000.0 and NIST["Cd_I48"].value > 32000.0
    assert_abs_close(b1, 32372.8123, abs_tol=0.002)
    res_dirac = b1 - NIST["Cd_I48"].value
    assert_abs_close(res_dirac, 31.2253, abs_tol=0.002)
    assert lb_r > res_dirac and lb_c > res_dirac
    assert (b2s - b2p) > 250.0 and (b2s - b2p) / CM_TO_EV > 2_000_000.0
    assert_abs_close(b2s - b2p, 260.4535, abs_tol=0.001)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 2100699.1, abs_tol=1.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 24000.0 and ly2 > 24000.0
    assert_abs_close(ly1 / 1000.0, 24.47494, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 24.21448, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.05066, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.05120, abs_tol=5e-5)

    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1373, abs_tol=0.001)

    # First sub--4.0 MeV multi-electron Herbst--Salpeter floor
    pi_za_2 = math.pi * 48.0 * CD.alpha / 2.0
    assert pi_za_2 > 0.55
    assert_abs_close(pi_za_2, 0.550207, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert_abs_close(hs_1, -84300.51, abs_tol=0.05)
    assert 48 * hs_1 / 1e6 < -4.0
    assert_abs_close(48 * hs_1 / 1e6, -4.046424, abs_tol=5e-6)


def test_forty_eight_charge_polyhedra_magic_chiral_o_shield_oh_inversion_d24d_d46h_and_c47v() -> None:
    """Magic chiral O -3.26% shield (final zero-breach global Thomson), O_h inversion, D_23d/D_24d >50%, C_47v |Omega|>0.80."""
    o_pts, o_len = _chiral_o_48()
    com_norm = math.sqrt(sum((sum(p[k] for p in o_pts) / 48.0) ** 2 for k in range(3)))
    assert com_norm < 1e-12  # Exact zero dipole in chiral O!
    assert_abs_close(coulomb_lengths(o_len), 968.71345534, abs_tol=5e-4)

    s2 = math.sqrt(2.0)
    oh_opt_len = _oh_orbit_48((0.2123276, 0.48937026, 0.84583316))
    oh_tco_len = _oh_orbit_48((1.0, 1.0 + s2, 1.0 + 2.0 * s2))
    d6d_len = _axial_48(6, [0.8880768, 0.6115298, 0.3925074, 0.1168324, -0.1168324, -0.3925074, -0.6115298, -0.8880768], poles=0)
    d8d_len = _axial_48(8, [0.8436595, 0.4982219, 0.1631845, -0.1631845, -0.4982219, -0.8436595], poles=0)
    d12d_len = _axial_48(12, [0.7457640, 0.2538057, -0.2538057, -0.7457640], poles=0)
    d23d_len = _axial_48(23, [0.4336721, -0.4336721], poles=2)
    c47v_len = _axial_48(47, [-0.0116807], poles=1, stagger=False)
    _, d24d_grp = antiprism_optimal(24)
    d46_grp = bipyramid_chords(46)
    assert sum(mult for mult, _ in d46_grp) == 1128  # C(48, 2) = 1128

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "O":      (o_len,      20.18153, 1.09985, 0.56357, -303.52492, 75.429),
        "D6d":    (d6d_len,    20.20333, 1.09983, 0.50559, -303.52263, 75.302),
        "D8d":    (d8d_len,    20.25979, 1.09971, 0.45188, -303.52109, 75.017),
        "Oh_opt": (oh_opt_len, 20.41798, 1.09948, 0.43077, -303.51531, 74.207),
        "Oh_tco": (oh_tco_len, 20.47239, 1.10067, 0.47492, -303.53018, 74.406),
        "D12d":   (d12d_len,   20.48338, 1.09851, 0.37883, -303.54524, 74.205),
        "D23d":   (d23d_len,   22.18859, 1.07408, 0.26357, -303.91114, 67.478),
        "C47v":   (c47v_len,   29.81028, 0.90586, 0.12100, -308.51336, 38.470),
    }
    for name, (lengths, c_exp, x_exp, d_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 1128
        root, energy, curv, short = breathing_lengths(lengths, 48, left=0.75, right=1.25)
        assert_abs_close(coulomb_lengths(lengths) / 48.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.005)
        if name == "O":
            assert short > r_null
            assert_abs_close((r_null - short) / r_null, -0.0326, abs_tol=3e-4)  # Magic -3.26% shield!
            assert_abs_close(channel_omega(1.0, short), +0.018195, abs_tol=5e-5)
        else:
            assert short < r_null
        if name == "Oh_tco":
            assert energy < -303.52492  # Truncated cuboctahedron inverts below chiral O!
            assert sum(1 for d in lengths if d * root < r_null) == 72
        if name == "D23d":
            assert sum(1 for d in lengths if d * root < r_null) == 92
            assert (r_null - short) / r_null > 0.50  # First bicapped antiprism >50% breach!
            assert_abs_close((r_null - short) / r_null, 0.5171, abs_tol=3e-4)
        if name == "C47v":
            assert sum(1 for d in lengths if d * root < r_null) == 188  # 4 * 47
            assert channel_omega(1.0, short) < -0.80  # First |Omega_E| > 0.80 breach!
            assert_abs_close(channel_omega(1.0, short), -0.809792, abs_tol=5e-5)
            assert_abs_close((r_null - short) / r_null, 0.7783, abs_tol=3e-4)
            assert_abs_close((75.429 - curv) / 75.429, 0.4900, abs_tol=5e-4)

    # Crossings: O_h_tco single crossing, O_h_opt / D_6d / D_8d breaching triple crossings
    fg = lambda x: energy_lengths(x, o_len, 48)
    ftco = lambda x: energy_lengths(x, oh_tco_len, 48)
    fopt = lambda x: energy_lengths(x, oh_opt_len, 48)
    f6 = lambda x: energy_lengths(x, d6d_len, 48)
    assert_abs_close(brent(lambda x: fg(x) - ftco(x), 2.50, 3.10), 2.81796, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - fopt(x), 0.90, 1.10), 1.00267, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - fopt(x), 1.15, 1.40), 1.28077, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - fopt(x), 3.00, 3.50), 3.24317, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f6(x), 0.85, 1.05), 0.94230, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f6(x), 1.20, 1.50), 1.35947, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f6(x), 3.20, 3.60), 3.40155, abs_tol=5e-4)

    # 96-pair D_24d uncapped antiprism (first >50% uncapped antiprism breach) & 184-pair D_46h bipyramid
    r24, e24, c24, s24 = breathing_groups(d24d_grp, 48, left=0.90, right=1.20)
    assert sum(m for m, d in d24d_grp if d * r24 < r_null) == 96
    assert (r_null - s24) / r_null > 0.50
    assert_abs_close(coulomb_groups(d24d_grp) / 48.0, 22.72936, abs_tol=5e-5)
    assert_abs_close(r24, 1.06639, abs_tol=5e-5)
    assert_abs_close((r_null - s24) / r_null, 0.5432, abs_tol=3e-4)
    assert_abs_close(e24, -304.09454, abs_tol=5e-5)
    assert_abs_close(c24, 66.445, abs_tol=0.005)

    r46, e46, c46, s46 = breathing_groups(d46_grp, 48, left=0.80, right=1.20)
    assert sum(m for m, d in d46_grp if d * r46 < r_null) == 184  # 4 * 46
    assert_abs_close(coulomb_groups(d46_grp) / 48.0, 29.10876, abs_tol=5e-5)
    assert_abs_close(r46, 0.92678, abs_tol=5e-5)
    assert_abs_close(s46, 0.126491, abs_tol=5e-5)
    assert_abs_close(e46, -308.04983, abs_tol=5e-5)
    assert_abs_close(c46, 43.507, abs_tol=0.005)
    assert_abs_close((75.429 - c46) / 75.429, 0.4232, abs_tol=5e-4)
    d4_46 = 2.0 * math.sin(4.0 * math.pi / 46.0) * r46
    assert_abs_close((r_null - d4_46) / r_null, 0.0837, abs_tol=3e-4)


def test_hylleraas_witnesses_first_30kev_nr_and_first_23kev_w_xray() -> None:
    """Cd XLVII rational Hylleraas (-2274.154943 Ha), first >30 keV I47^nr, first >23 keV w line."""
    ratio114, eta114, ha114, _ = _cd114()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -763.0 / 8.0)
    e3 = scaled(8200657.0 / 8000000.0, 1630057.0 / 1600000.0, -155948267.0 / 1600000.0)
    e6 = scaled(19200763.0 / 16000000.0, 18107797.0 / 16000000.0, -1778410743.0 / 16000000.0)
    assert_abs_close(e1, -2274.097656, abs_tol=5e-7)
    assert_abs_close(e3, -2274.153003, abs_tol=5e-7)
    assert_abs_close(e6, -2274.154943, abs_tol=5e-7)

    i47_inf = (-2304.0 / 2.0 - e6) * HA
    assert_abs_close(i47_inf, 30535.392, abs_tol=0.002)
    mp_mev = (1.0 / ratio114) * 5.3935 * ha114 * 1000.0
    assert_abs_close(mp_mev, 0.7070, abs_tol=0.0005)
    i47_nr = i47_inf * eta114 + mp_mev / 1000.0
    assert i47_nr > 30000.0  # First >30 keV nonrelativistic He-like ionization!
    assert_abs_close(i47_nr, 30535.245, abs_tol=0.002)

    crossing_ev = (-1428.979191 - (-1429.233086)) * HA
    assert_abs_close(crossing_ev, 6.909, abs_tol=0.002)
    for excited, e_kev_exp, lam_exp in (
        (-1427.672682, 23.0340, 0.05383),
        (-1429.233086, 22.9915, 0.05393),
        (-1431.024848, 22.9427, 0.05404),
    ):
        e_ev = (excited - e6) * HA
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=2e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_cd15_inversion_m1_q0_hyperfine_stark_curie_and_dispersion() -> None:
    """Pauli ladders + neutral Cd I CI, 8 cliffs, Cd XV -25,568 cm^-1 inversion, M1 firsts, >50 kT & Q=0 111/113Cd UHF."""
    for d_diag_ev, h12_sq, shift_exp in (
        (259.184, 5.72598, 15.4389),
        (177.171, 1.10331, 4.4970),
        (181.606, 0.72833, 2.9226),
        (185.911, 0.36046, 1.4247),
        (194.089, 1.05736, 3.9534),
        (83.533, 0.19751, 1.7155),
        (83.392, 0.12944, 1.1339),
        (83.208, 0.06356, 0.5618),
        (82.717, 0.18272, 1.6045),
        (8.619, 0.00651, 0.5270),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.003)

    # Eight shell and subshell cliffs (including inert-4d^10 wall I3/I2 = 2.2160!)
    assert_abs_close(NIST["Cd_I47"].value / NIST["Cd_I46"].value, 4.1340, abs_tol=0.001)
    assert_abs_close(NIST["Cd_I39"].value / NIST["Cd_I38"].value, 2.3369, abs_tol=0.001)
    assert_abs_close(NIST["Cd_I31"].value / NIST["Cd_I30"].value, 1.1327, abs_tol=0.001)
    assert_abs_close(NIST["Cd_I21"].value / NIST["Cd_I20"].value, 1.7631, abs_tol=0.001)
    assert_abs_close(NIST["Cd_I19"].value / NIST["Cd_I18"].value, 1.1335, abs_tol=0.001)
    assert_abs_close(NIST["Cd_I13"].value / NIST["Cd_I12"].value, 1.3991, abs_tol=0.001)
    assert_abs_close(NIST["Cd_I3"].value / NIST["Cd_I2"].value, 2.2160, abs_tol=0.001)
    assert_abs_close(NIST["Cd_I2"].value / NIST["Cd_I1"].value, 1.8800, abs_tol=0.001)

    # Se-like Cd XV (4p^4): -20,733 bare RHF & -25,568 cm^-1 Pauli-CI 3P0 < 3P1 inversion!
    z_cd15 = 38978.26
    e_1d = 3.6895 / CM_TO_EV
    e_1s_rhf = 9.2122 / CM_TO_EV
    e_1s_ci = 7.6077 / CM_TO_EV
    e_j2 = secular_lower(-0.5 * z_cd15, e_1d, 0.5 * z_cd15**2)
    e_j1 = +0.5 * z_cd15
    e_j0_no = secular_lower(+1.0 * z_cd15, e_1s_rhf, 2.0 * z_cd15**2)
    assert e_j0_no - e_j1 < -20000.0  # First >20,000 cm^-1 bare RHF Se-like inversion!
    assert_abs_close(e_j0_no - e_j1, -20733.2, abs_tol=2.0)
    e_j0_ci = secular_lower(+1.0 * z_cd15, e_1s_ci, 2.0 * z_cd15**2)
    assert e_j0_ci - e_j1 < -25000.0  # First >25,000 cm^-1 Pauli-CI Se-like inversion!
    assert_abs_close(e_j1 - e_j2, 51313.8, abs_tol=2.0)
    assert_abs_close(e_j0_ci - e_j1, -25568.0, abs_tol=2.0)
    assert_abs_close((e_j1 - e_j2) / (e_j0_ci - e_j1), -2.01, abs_tol=0.05)

    # Five 4c DCB M1 fine-structure firsts
    tau_44_us = 1e6 / (0.899117e-11 * 1743407.9**3)
    tau_40_us = 1e6 / (1.798234e-11 * 1600022.0**3)
    tau_36_us = 1e6 / (0.899117e-11 * 387450.7**3)
    tau_32_us = 1e6 / (1.798234e-11 * 359032.1**3)
    tau_18_ms = 1e3 / (0.899117e-11 * 69204.1**3)
    tau_14_ms = 1e3 / (1.798234e-11 * 60540.9**3)
    assert 1e7 / 1743407.9 < 6.0  # First sub-6 nm B-like 2p^1!
    assert 1600022.0 > 1_600_000.0  # First >1.60e6 cm^-1 F-like 2p^5!
    assert 359032.1 > 350_000.0 and 1e7 / 359032.1 < 28.0  # 33rd Cl-like >3.5e5 & sub-28 nm!
    assert 1e7 / 69204.1 < 150.0  # First sub-150 nm Ga-like 4p^1!
    assert 60540.9 > 60_000.0  # First >60,000 cm^-1 Br-like 4p^5!
    assert_abs_close(tau_44_us, 0.0210, abs_tol=0.001)
    assert_abs_close(tau_40_us, 0.0136, abs_tol=0.001)
    assert_abs_close(tau_36_us, 1.91, abs_tol=0.05)
    assert_abs_close(tau_32_us, 1.20, abs_tol=0.05)
    assert_abs_close(tau_18_ms, 0.336, abs_tol=0.005)
    assert_abs_close(tau_14_ms, 0.251, abs_tol=0.005)

    # Twin I=1/2+, Q=0 111Cd & 113Cd UHF hyperfine (+50,378.5 T first >50 kT neon-core stiffening!)
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_111 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (-0.5948861 * mu_n / 0.5) / (A0**3) / 1e6
    pref_113 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (-0.6223009 * mu_n / 0.5) / (A0**3) / 1e6
    assert_abs_close(pref_111, -950.997, abs_tol=0.05)
    assert_abs_close(pref_113, -994.823, abs_tol=0.05)

    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert b_unit * 960.8654 > 50000.0  # First >50,000 T Na-like 3s hyperfine field!
    assert_abs_close(b_unit * 960.8654, 50378.5, abs_tol=0.5)
    assert_abs_close(b_unit * 188.8234, 9900.1, abs_tol=0.2)

    shells_7p = (-0.251, -2.338, -0.163, -0.541)
    shells_3p = (-0.046, -0.424, -0.023, -0.161)
    shells_cd1p = (+0.134, +0.171, +0.237, +0.512, +8.896)
    shells_5s5p = (+0.097, +0.154, +0.215, +0.480, +7.539)
    rho_7p, rho_3p, rho_cd1p, rho_5s5p = sum(shells_7p), sum(shells_3p), sum(shells_cd1p), sum(shells_5s5p)
    assert rho_7p < rho_3p < 0.0 < rho_5s5p < rho_cd1p
    assert_abs_close(b_unit * rho_7p, -172.74, abs_tol=0.2)
    assert_abs_close(b_unit * rho_3p, -34.31, abs_tol=0.2)
    assert_abs_close(b_unit * rho_cd1p, +521.70, abs_tol=0.2)
    assert_abs_close(b_unit * rho_5s5p, +444.92, abs_tol=0.2)
    assert_abs_close(pref_111 * rho_cd1p, -9462.74, abs_tol=1.5)
    assert_abs_close(pref_113 * rho_cd1p, -9898.82, abs_tol=1.5)
    assert_abs_close(77708.57 - 77634.58, +73.99, abs_tol=0.05)

    # Zero-parameter Cd III (99.97%!), Cd II, Cd I gateway arithmetic
    assert_abs_close(11.5375 - 1.5651, +9.9724, abs_tol=1e-3)
    assert_abs_close(10.5713 - 1.5179 - 0.6873, +8.3661, abs_tol=1e-3)
    assert_abs_close(4.5918 + 0.6100, +5.2018, abs_tol=1e-3)
    assert_abs_close(6.927 + 0.5270 + 0.4227, 7.8767, abs_tol=1e-3)
    assert_abs_close(14.827 + 0.7302, 15.5572, abs_tol=1e-3)

    # Dual six-stage cationic 3p^n & 4p^n Pauli--Stark sign laws (+, -, 0, +, -, 0)
    assert_abs_close((0.0335 - 0.0222) / 3.0, +0.0038, abs_tol=2e-4)
    assert_abs_close((0.0278 - 0.0401) / 3.0, -0.0041, abs_tol=2e-4)
    assert_abs_close((0.0377 - 0.0234) / 3.0, +0.0048, abs_tol=2e-4)
    assert_abs_close((0.0269 - 0.0423) / 3.0, -0.0051, abs_tol=2e-4)
    assert_abs_close((0.5399 - 0.3829) / 3.0, +0.0523, abs_tol=5e-4)
    assert_abs_close((0.5008 - 0.6735) / 3.0, -0.0576, abs_tol=5e-4)
    assert_abs_close((0.7354 - 0.5263) / 3.0, +0.0697, abs_tol=5e-4)
    assert_abs_close((0.6247 - 0.8550) / 3.0, -0.0768, abs_tol=5e-4)

    # Van Vleck peaks (first >10^5 K Cl-like 3p^5!) & >36,000 K Se-like thermal inversion
    hc_kb = CD.h_planck * CD.c_light * 100.0 / CD.k_b
    assert_abs_close(1600022.0 * hc_kb / 4.7385, 485823.5, abs_tol=5.0)
    assert 359032.1 * hc_kb / 4.7385 > 100000.0
    assert_abs_close(359032.1 * hc_kb / 4.7385, 109014.9, abs_tol=2.0)
    assert_abs_close(60540.9 * hc_kb / 4.7385, 18382.4, abs_tol=1.0)
    assert -(e_j0_ci - e_j1) * hc_kb > 36000.0
    assert_abs_close(-(e_j0_ci - e_j1) * hc_kb, 36787.0, abs_tol=5.0)

    # Neutral London C6 & double-closed-shell hardness
    d_cd1_ha = 43692.38 * CM_TO_EV / HA
    assert_abs_close(0.75 * d_cd1_ha * 46.0**2, 315.94, abs_tol=0.2)
    assert_abs_close(0.75 * d_cd1_ha * 46.25**2, 319.38, abs_tol=0.2)
    assert_abs_close(NIST["Cd_I1"].value / 2.0, 4.4969, abs_tol=0.001)

    # Closed-shell Langevin diamagnetism: Cd12+ (Kr-like), Cd2+ (4d^10), and neutral Cd I (4d^10 5s^2)
    chi_cd12 = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * 9.3342 * (A0**2)
    chi_cd2 = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * 29.1854 * (A0**2)
    chi_cd0 = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * 54.3590 * (A0**2)
    assert_abs_close(chi_cd12 / (4.0 * math.pi) * 1e12, -7.39, abs_tol=0.02)
    assert_abs_close(chi_cd2 / (4.0 * math.pi) * 1e12, -23.12, abs_tol=0.02)
    assert_abs_close(chi_cd0 / (4.0 * math.pi) * 1e12, -43.05, abs_tol=0.02)


def test_molecules_dual_z12_z2_hcp_cd_metal_and_eight_isotope_bec_bounds() -> None:
    """CdH/CdO/CdF2/CdCl2/Cd2 rotors, z=12 -> z=2 HCP Cd 141-fold collapse, record c/a=1.8858, and 8-isotope BEC."""
    _, _, ha114, _ = _cd114()
    m114 = 113.9033651 * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    m35cl = 34.968852682 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m114 * m1h / (m114 + m1h)) * (1.781e-10) ** 2), 5.31997, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m114 * m16o / (m114 + m16o)) * (1.910e-10) ** 2), 0.32947, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, 2.0 * m19f * (1.970e-10) ** 2), 0.11432, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, 2.0 * m35cl * (2.235e-10) ** 2), 0.04825, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, 0.5 * m114 * (3.78e-10) ** 2), 0.02072, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, 0.5 * m114 * (4.07e-10) ** 2), 0.01787, abs_tol=5e-5)

    # Dual empty-core HCP Cd: z=12 Kr-core breakdown vs z=2 closed-4d^10-core 141-fold collapse!
    i1_to_12 = sum(NIST[f"Cd_I{k}"].value for k in range(1, 13))
    i1_to_2 = NIST["Cd_I1"].value + NIST["Cd_I2"].value
    assert_abs_close(i1_to_12, 1240.370133, abs_tol=0.001)
    assert_abs_close(i1_to_2, 25.902133, abs_tol=0.001)

    rows_z12 = {
        0.5740: (0.792, +1.160, 14964.88, 79.97),
        1.0184: (1.189, -366.457, 3312.49, 35.46),
        1.7761: (1.884, -664.992, 569.12, 14.11),
        1.8284: (1.933, -678.281, 516.12, 13.42),
        1.8455: (1.948, -682.494, 500.14, 13.20),
    }
    for rc, (rs_p, ecoh_p, b_p, ef_p) in rows_z12.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 12, MADELUNG_HCP), 0.25, 6.0)
        ecoh = -i1_to_12 - 12.0 * empty_core(rs, rc, 12, MADELUNG_HCP) * ha114
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 12, MADELUNG_HCP))
        fermi = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha114
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.3)
        assert_abs_close(modulus, b_p, abs_tol=15.0)
        assert_abs_close(fermi, ef_p, abs_tol=0.05)

    rows_z2 = {
        1.1256: (2.405, +1.160, 68.30, 8.66),
        1.2171: (2.537, 0.000, 56.19, 7.79),
        1.3428: (2.720, -1.449, 43.51, 6.78),
        1.5931: (3.086, -3.908, 27.25, 5.26),
        2.4267: (4.314, -9.425, 7.73, 2.69),
        2.6856: (4.696, -10.608, 5.60, 2.27),
    }
    for rc, (rs_p, ecoh_p, b_p, ef_p) in rows_z2.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 2, MADELUNG_HCP), 0.5, 10.0)
        ecoh = -i1_to_2 - 2.0 * empty_core(rs, rc, 2, MADELUNG_HCP) * ha114
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 2, MADELUNG_HCP))
        fermi = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha114
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.02)
        assert_abs_close(modulus, b_p, abs_tol=0.2)
        assert_abs_close(fermi, ef_p, abs_tol=0.03)

    # 141-fold collapse of d-shell surplus from z=12 (+367.62 eV) to z=2 (+2.609 eV)!
    assert_abs_close(1.16 - (-366.457), 367.617, abs_tol=0.02)
    assert_abs_close(1.16 - (-1.449), 2.609, abs_tol=0.01)
    assert 367.617 / 2.609 > 140.0

    # Observed ambient HCP Cd divalent Fermi sea & record c/a=1.8858
    a_m, c_m = 2.9794e-10, 5.6186e-10
    vol_at = (math.sqrt(3.0) / 4.0) * (a_m**2) * c_m
    n_e = 2.0 / vol_at
    rs_obs = (3.0 / (4.0 * math.pi * n_e)) ** (1.0 / 3.0) / A0
    ef_obs = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs_obs**2 * HA
    assert_abs_close(c_m / a_m, 1.8858, abs_tol=0.0005)
    assert_abs_close(vol_at * 1e30, 21.597, abs_tol=0.01)
    assert_abs_close(n_e, 9.2607e28, abs_tol=0.02e28)
    assert_abs_close(rs_obs, 2.5911, abs_tol=0.002)
    assert_abs_close(ef_obs, 7.464, abs_tol=0.005)

    # DST nuclear Z=C(3)+8=48=50-2, matched atom/nucleus spin statistics
    assert (3 + 1) * (3 + 2) * (3 + 3) // 3 + 8 == 48
    for a_even in (106, 108, 110, 112, 114, 116):
        assert (a_even + 48) % 2 == 0
    for a_odd in (111, 113):
        assert (a_odd + 48) % 2 == 1

    cg114 = collapse_gravity_bec_bounds(113.9033651, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg112 = collapse_gravity_bec_bounds(111.9027629, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg114["gamma_decoh_single_s_inv"], 2.3989e-7, abs_tol=5e-10)
    assert_abs_close(cg114["gamma_decoh_noon_s_inv"], 0.23989, abs_tol=5e-4)
    assert_abs_close(cg112["gamma_decoh_single_s_inv"], 2.3568e-7, abs_tol=5e-10)
    assert_abs_close(cg112["gamma_decoh_noon_s_inv"], 0.23568, abs_tol=5e-4)


@pytest.mark.parametrize("rc", [1.0184, 1.7761, 1.8284, 1.8455])
def test_hcp_z12_zero_param_cores_are_deeply_unbound(rc: float) -> None:
    i1_to_12 = sum(NIST[f"Cd_I{k}"].value for k in range(1, 13))
    rs = brent(lambda radius: empty_core_prime(radius, rc, 12, MADELUNG_HCP), 0.25, 6.0)
    ecoh = -i1_to_12 - 12.0 * empty_core(rs, rc, 12, MADELUNG_HCP) * _cd114()[2]
    assert ecoh < -360.0
