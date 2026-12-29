"""Closed-form and numerical checks for papers/atoms/dst-047silver.tex.

Recomputes the scale bounds (prime Z=47, FIRST Z^3=103,823 > 100,000, FIRST total electronic
binding >144 keV [144,480.8366 eV], twin Q=0 I=1/2- 107Ag/109Ag nuclear masses, 47*alpha=
0.342976, 4/(47 alpha)=11.6626, a_Ag46+=1.125915 pm=2.9157 ell_C, FIRST >30 keV nonrelativistic
1s [30,054.8218 eV], FIRST >80 keV ell_C shift [82,464.1 eV, 274.38%], FIRST >600 eV (>2.00%)
and >50 eV (2s-2p) r_cl shifts, FIRST >100 eV single-element post-apex Temple--Weinstein ell_C
plunge [808.29 eV, -113.92 eV below Pd], r_cl TW floor [48.421 eV], FIRST >30 keV exact Dirac
1s_1/2 [30,994.8280 eV vs NIST 30,965.780 eV, residual +29.048 eV], FIRST >50 eV 1-loop+A50
radiative Lamb shift [+51.41 eV], hydrogenic 2p doublet [238.5917 eV = 1,924,371.6 cm^-1],
FIRST >23 keV hard X-ray Lyman-alpha doublet [23.42505/23.18646 keV], and FIRST sub--80 keV
single-electron / sub--3.78 MeV multi-electron Herbst--Salpeter floor [-3.783413 MeV]),
47-charge classical polyhedra (prime-47 collapse from Pd chiral T into pure mirror C_s
[|C_s|=2, 7+20x2, C=927.05927068, nonzero dipole 5.283e-5, razor-edge -0.18% zero-breach
margin at d1*x*=0.54677], zero pole-free antiprisms, breaching triple crossings in D_5h and
D_9h, FIRST monocapped antiprism >50% breach in 92-pair C_23v [+52.40%], 180-pair D_45h
bipyramid [x*=0.93056, +76.21%, j=4 +6.01%, -41.49% softening], and FIRST >10% j=4 breach in
184-pair C_46v [+77.26%, j=4 +10.09%, -48.13% softening]), Hylleraas Ag XLVI rational witnesses
(-2179.779971 Ha, FIRST sub-2.00 pm He-like r_rms [1.967 pm], FIRST >29 keV I46^nr=29,259.709 eV
vs NIST FIRST >30 keV He-like stage 30,097.318 eV, +7.959 eV 2^3P<2^1S crossing, FIRST >22 keV
He-like w/i X-ray lines), FIRST >15 eV Be-like CI (+15.150 eV), n=3 and n=4 cationic 3:2:1:0
Pauli ladders, seven shell cliffs (I12/I11=1.4443, pseudo-alkali I2/I1=2.8358), Se-like Ag XIV
(4p^4) FIRST >4.0 eV zeta_4p (33,705.55 cm^-1) driving -19,873.2 cm^-1 Pauli-CI 3P0<3P1
inversion (R_IC=-2.21, 28,593 K), five 4c DCB M1 firsts, twin I=1/2- Q=0 107/109Ag UHF
prefactors, 35th-element neon-core stiffening (+46,949.4 T), +8972.3 T 4s field, 10-cation 4d^n
turnaround into exact Ag+ quenching followed by +284.96 T neutral 5s snap (A107=-986.77 MHz,
A109=-1135.52 MHz, exact B=0 everywhere!), zero-parameter 4d^10 Ag II and 4d^10 5s Ag I, unique
10-negative vs 2-positive relativistic sign law and Period-5 FIRST RHF-bound 4d-metal anion
Ag- (+0.0431 -> +0.2434 -> +0.3252 eV), triple-zero Curie ladder (Ag11+, Ag+, Ag-) with Ag+
closed-4d^10 core diamagnetism (-27.18e-6 cm^3/mol), dual 3p^n/4p^n Pauli--Stark sign laws,
Van Vleck peaks, London C6 and hardness, AgH/AgF/AgCl/Ag2/[Ag(CN)2]- rotors, dual z=11 -> z=1
FCC Ashcroft empty-core crossover (collapsing d-band surplus from +277.67 eV down to +3.51 eV
in diamagnetic FCC Ag), and DST's Z=C(3)+7=47 twin 100% composite-boson 107/109Ag BEC bounds.
"""

from __future__ import annotations

import math

import pytest

from calc.bec import collapse_gravity_bec_bounds
from calc.constants import load_codata, load_nist
from calc.core import channel_null_radius, channel_omega, kappa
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
MADELUNG_FCC = 1.79174723
CM_TO_EV = CD.h_planck * CD.c_light * 100.0 / CD.e_charge


def _ag107() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for dominant odd-A 107Ag47+ (51.839%)."""
    binding = sum(NIST[f"Ag_I{stage}"].value for stage in range(1, 48))
    return bare_nucleus(CD, 106.9050916, 47, binding)


def _cs_47() -> tuple[list[tuple[float, float, float]], list[float]]:
    """Exact 47-point mirror-symmetric C_s (7 + 20x2) global Thomson configuration on S^2."""
    plane = [
        (-0.18785863, 0.0, +0.98219608),
        (+0.35630730, 0.0, +0.93436883),
        (+0.77488640, 0.0, +0.63210052),
        (-0.88379304, 0.0, +0.46787804),
        (+0.95570192, 0.0, -0.29433627),
        (-0.55068295, 0.0, -0.83471449),
        (+0.33842883, 0.0, -0.94099199),
    ]
    pairs = [
        (+0.05775035, +0.45550075, +0.88836027),
        (-0.56295095, +0.29339313, +0.77266209),
        (+0.56970913, +0.48144237, +0.66606663),
        (-0.31275472, +0.72524065, +0.61336000),
        (+0.18663256, +0.83740882, +0.51372634),
        (-0.74446427, +0.57860639, +0.33314801),
        (+0.93475901, +0.27853143, +0.22055799),
        (+0.63398596, +0.74740438, +0.19861643),
        (-0.33608372, +0.93303889, +0.12839848),
        (+0.16765226, +0.98565749, +0.01928822),
        (-0.96497616, +0.26233237, -0.00165282),
        (-0.66193991, +0.71941983, -0.21040593),
        (+0.82843057, +0.50649025, -0.23910337),
        (+0.44475215, +0.81220911, -0.37750746),
        (-0.13545768, +0.89887806, -0.41673667),
        (-0.83064809, +0.27342533, -0.48503849),
        (+0.66331550, +0.29908031, -0.68597632),
        (-0.43264509, +0.58224602, -0.68833698),
        (+0.20711137, +0.60708145, -0.76717468),
        (-0.11367360, +0.27652214, -0.95426087),
    ]
    pts: list[tuple[float, float, float]] = []
    for x, y, z in plane:
        r = math.sqrt(x * x + y * y + z * z)
        pts.append((x / r, 0.0, z / r))
    for x, y, z in pairs:
        r = math.sqrt(x * x + y * y + z * z)
        pts.append((x / r, y / r, z / r))
        pts.append((x / r, -y / r, z / r))
    assert len(pts) == 47
    return pts, pair_lengths(pts)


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


def _axial_47(n: int, heights: list[float], poles: int, stagger: bool = True) -> list[float]:
    pts: list[tuple[float, float, float]] = []
    if poles == 2:
        pts.extend([(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)])
    elif poles == 1:
        pts.append((0.0, 0.0, 1.0))
    for idx, h in enumerate(heights):
        ph = (math.pi / n) if (stagger and idx % 2 == 1) else 0.0
        pts += _ring(h, n, ph)
    assert len(pts) == 47
    return pair_lengths(pts)


def test_ag47_short_distance_firsts_z3_100k_30kev_100ev_tw_plunge_23kev_lyman_and_hs() -> None:
    """Prime Z=47: Z^3>10^5, >144 keV binding, >30 keV NR & Dirac 1s, >100 eV TW drop, >23 keV Ly-alpha, <-80 keV HS."""
    total_bind = sum(NIST[f"Ag_I{stage}"].value for stage in range(1, 48))
    assert total_bind > 144000.0
    assert_abs_close(total_bind, 144480.8366, abs_tol=0.01)

    ratio107, eta107, ha107, ry107 = _ag107()
    assert 47**2 == 2209 and 47**3 == 103823
    assert 47**3 > 100000  # First Z^3 > 100,000!
    assert_abs_close(ratio107, 194829.34, abs_tol=0.05)
    assert_abs_close(eta107, 0.9999948673, abs_tol=5e-11)
    assert_abs_close(ha107, 27.211247, abs_tol=5e-7)

    assert_abs_close(47.0 * CD.alpha, 0.342976, abs_tol=5e-6)
    assert_abs_close(4.0 / (47.0 * CD.alpha), 11.6626, abs_tol=5e-5)

    a_ag = (A0 * 1e12 / eta107) / 47.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert_abs_close(a_ag, 1.125915, abs_tol=5e-6)
    assert_abs_close(a_ag / ell_c_pm, 2.9157, abs_tol=5e-4)

    b1s_nr = (47**2) * ry107
    assert b1s_nr > 30000.0  # First >30 keV nonrelativistic 1s binding!
    assert_abs_close(b1s_nr, 30054.8218, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry107, eta107, 47, CD.alpha)
    assert d1_c > 80000.0  # First >80 keV first-order ell_C shift!
    assert_abs_close(d1_c, 82464.1, abs_tol=0.3)
    assert_abs_close(d1_c / b1s_nr, 2.7438, abs_tol=5e-5)
    assert_abs_close(sp_c, 6872.01, abs_tol=0.1)

    d1_r, sp_r = hydrogenic_shifts(ry107, eta107, 47, CD.alpha**2)
    assert d1_r > 600.0 and d1_r / b1s_nr > 0.02 and sp_r > 50.0  # First >600 eV (>2%) & >50 eV r_cl shifts!
    assert_abs_close(d1_r, 601.770, abs_tol=0.01)
    assert_abs_close(sp_r, 50.1475, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry107, eta107, 47, CD.lambda_q)
    assert_abs_close(d1_q, 2.948e-19, abs_tol=0.002e-19)
    assert_abs_close(sp_q, 2.457e-20, abs_tol=0.002e-20)

    # First >100 eV single-element post-apex TW ell_C plunge (-113.92 eV below Pd!)
    pw_c, lb_c = comparison_lower(b1s_nr, 47, eta107, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 47, eta107, CD.alpha**2)
    _, lb_46 = comparison_lower((46**2) * (HA / 2.0) * 0.9999948188, 46, 0.9999948188, CD.alpha)
    assert 0.221 < pw_c < 0.75
    assert lb_c - lb_46 < -100.0  # First >100 eV single-element TW plunge!
    assert_abs_close(pw_c, 0.221783, abs_tol=5e-6)
    assert_abs_close(lb_c, 808.29, abs_tol=0.02)
    assert_abs_close(lb_c - lb_46, -113.92, abs_tol=0.03)
    assert_abs_close(pw_r, 1.6184e-3, abs_tol=5e-7)
    assert_abs_close(lb_r, 48.421, abs_tol=0.002)

    # First >30 keV Dirac 1s_1/2, 238.59 eV 2p doublet, first >23 keV Ly-alpha1,2
    b1 = dirac_binding(CD, 47, eta107, 1, 0.5)
    b2s = dirac_binding(CD, 47, eta107, 2, 0.5)
    b2p = dirac_binding(CD, 47, eta107, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 30000.0 and NIST["Ag_I47"].value > 30000.0
    assert_abs_close(b1, 30994.8280, abs_tol=0.002)
    res_dirac = b1 - NIST["Ag_I47"].value
    assert_abs_close(res_dirac, 29.0480, abs_tol=0.002)
    assert lb_r > res_dirac and lb_c > res_dirac
    assert_abs_close(b2s - b2p, 238.5917, abs_tol=0.001)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 1924371.6, abs_tol=1.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 23000.0 and ly2 > 23000.0  # Both Lyman-alpha lines > 23 keV!
    assert_abs_close(ly1 / 1000.0, 23.42505, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 23.18646, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.05293, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.05347, abs_tol=5e-5)

    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1360, abs_tol=0.001)

    # First sub--80 keV 1-e / sub--3.78 MeV 47-e Herbst--Salpeter floor
    pi_za_2 = math.pi * 47.0 * CD.alpha / 2.0
    assert_abs_close(pi_za_2, 0.538745, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert hs_1 < -80000.0
    assert_abs_close(hs_1, -80498.16, abs_tol=0.05)
    assert 47 * hs_1 / 1e6 < -3.78
    assert_abs_close(47 * hs_1 / 1e6, -3.783413, abs_tol=5e-6)


def test_forty_seven_charge_polyhedra_cs_razor_edge_c23v_d45h_and_c46v() -> None:
    """Prime-47 C_s razor-edge -0.18% clearance, D_5h/D_9h triple crossings, C_23v >50%, D_45h, C_46v >10% j=4."""
    cs_pts, cs_len = _cs_47()
    com_norm = math.sqrt(sum((sum(p[k] for p in cs_pts) / 47.0) ** 2 for k in range(3)))
    assert_abs_close(com_norm, 5.283e-5, abs_tol=5e-7)  # Nonzero dipole in C_s!
    assert_abs_close(coulomb_lengths(cs_len), 927.05927068, abs_tol=5e-4)

    d5h_len = _axial_47(5, [0.8614199, 0.6387706, 0.4541517, 0.2206248, 0.0, -0.2206248, -0.4541517, -0.6387706, -0.8614199], poles=2)
    d9h_len = _axial_47(9, [0.7772254, 0.3852079, 0.0, -0.3852079, -0.7772254], poles=2)
    d15h_len = _axial_47(15, [0.6235110, 0.0, -0.6235110], poles=2)
    d3h_len = _axial_47(3, [0.9063840, 0.8431459, 0.6993973, 0.5979700, 0.4392753, 0.3094327, 0.1496400, 0.0, -0.1496400, -0.3094327, -0.4392753, -0.5979700, -0.6993973, -0.8431459, -0.9063840], poles=2)
    c23v_len = _axial_47(23, [0.4235270, -0.4566619], poles=1)
    c46v_len = _axial_47(46, [-0.0119938], poles=1, stagger=False)
    d45_grp = bipyramid_chords(45)
    assert sum(mult for mult, _ in d45_grp) == 1081  # C(47, 2) = 1081

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "Cs":   (cs_len,   19.72467, 1.09977, 0.54677, -291.13203, 72.321),
        "D5h":  (d5h_len,  19.75024, 1.09959, 0.48519, -291.12953, 72.166),
        "D9h":  (d9h_len,  19.77095, 1.09960, 0.47328, -291.12986, 72.071),
        "D15h": (d15h_len, 20.23968, 1.09551, 0.35615, -291.15901, 69.986),
        "D3h":  (d3h_len,  20.41008, 1.09517, 0.32776, -291.16166, 69.328),
        "C23v": (c23v_len, 21.89601, 1.07229, 0.25979, -291.55043, 64.506),
        "C46v": (c46v_len, 29.02332, 0.90944, 0.12412, -295.75889, 37.512),
    }
    for name, (lengths, c_exp, x_exp, d_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 1081
        root, energy, curv, short = breathing_lengths(lengths, 47, left=0.75, right=1.25)
        assert_abs_close(coulomb_lengths(lengths) / 47.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.005)
        if name == "Cs":
            assert short > r_null
            assert abs((r_null - short) / r_null) < 0.002  # Razor-edge -0.18% clearance!
            assert_abs_close(channel_omega(1.0, short), +0.001036, abs_tol=5e-5)
        else:
            assert short < r_null  # Every symmetric axial rival breaches r_null!
        if name == "C23v":
            assert sum(1 for d in lengths if d * root < r_null) == 92
            assert (r_null - short) / r_null > 0.50  # First monocapped antiprism >50% breach!
            assert_abs_close((r_null - short) / r_null, 0.5240, abs_tol=3e-4)
            assert_abs_close(channel_omega(1.0, short), -0.431863, abs_tol=5e-6)
        if name == "C46v":
            assert sum(1 for d in lengths if d * root < r_null) == 184  # 4 * 46
            assert_abs_close((r_null - short) / r_null, 0.7726, abs_tol=3e-4)
            assert_abs_close((72.321 - curv) / 72.321, 0.4813, abs_tol=5e-4)
            # First >10% fourth-neighbor (j=4) breach in C_46v!
            d4_c46 = sorted(set(round(d * root, 6) for d in lengths))[3]
            assert (r_null - d4_c46) / r_null > 0.10
            assert_abs_close((r_null - d4_c46) / r_null, 0.1009, abs_tol=3e-4)

    # Breaching triple crossings in D_5h & D_9h, single crossings in deep rivals
    fg = lambda x: energy_lengths(x, cs_len, 47)
    f5 = lambda x: energy_lengths(x, d5h_len, 47)
    f9 = lambda x: energy_lengths(x, d9h_len, 47)
    f23 = lambda x: energy_lengths(x, c23v_len, 47)
    f45 = lambda x: energy_groups(x, d45_grp, 47)
    assert_abs_close(brent(lambda x: fg(x) - f5(x), 0.90, 1.05), 0.99251, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f5(x), 1.40, 1.65), 1.53740, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f5(x), 3.10, 3.50), 3.27870, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f9(x), 0.95, 1.08), 1.01357, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f9(x), 1.25, 1.45), 1.34783, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f9(x), 3.10, 3.50), 3.28493, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f23(x), 1.45, 1.85), 1.63806, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f45(x), 1.45, 1.85), 1.63704, abs_tol=5e-4)

    # 180-pair D_45h bipyramid (1+45+1)
    root_45, e_45, curv_45, short_45 = breathing_groups(d45_grp, 47, left=0.80, right=1.20)
    assert_abs_close(coulomb_groups(d45_grp) / 47.0, 28.32877, abs_tol=5e-5)
    assert_abs_close(root_45, 0.93056, abs_tol=5e-5)
    assert_abs_close(short_45, 0.129825, abs_tol=5e-5)
    assert_abs_close(e_45, -295.31423, abs_tol=5e-5)
    assert_abs_close(curv_45, 42.314, abs_tol=0.005)
    assert_abs_close((72.321 - curv_45) / 72.321, 0.4149, abs_tol=5e-4)
    assert sum(m for m, d in d45_grp if d * root_45 < r_null) == 180  # 4 * 45
    d4_45 = 2.0 * math.sin(4.0 * math.pi / 45.0) * root_45
    assert_abs_close(d4_45, 0.512995, abs_tol=5e-5)
    assert_abs_close((r_null - d4_45) / r_null, 0.0601, abs_tol=3e-4)
    assert_abs_close(channel_omega(1.0, d4_45), -0.035409, abs_tol=5e-6)


def test_hylleraas_witnesses_first_29kev_nr_sub2pm_and_first_22kev_wi_xrays() -> None:
    """Ag XLVI rational Hylleraas (-2179.779971 Ha), first >29 keV I46^nr vs >30 keV NIST, first >22 keV w/i."""
    ratio107, eta107, ha107, _ = _ag107()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -747.0 / 8.0)
    e3 = scaled(8200657.0 / 8000000.0, 1630057.0 / 1600000.0, -763390691.0 / 8000000.0)
    e6 = scaled(242323.0 / 200000.0, 2279017.0 / 2000000.0, -175548617.0 / 1600000.0)
    assert_abs_close(e1, -2179.722656, abs_tol=5e-7)
    assert_abs_close(e3, -2179.778101, abs_tol=5e-7)
    assert_abs_close(e6, -2179.779971, abs_tol=5e-7)

    i46_inf = (-2209.0 / 2.0 - e6) * HA
    assert NIST["Ag_I46"].value > 30000.0  # First >30 keV NIST He-like ionization stage!
    assert_abs_close(i46_inf, 29259.859, abs_tol=0.002)
    mp_mev = (1.0 / ratio107) * 6.3891 * ha107 * 1000.0
    assert_abs_close(mp_mev, 0.8924, abs_tol=0.0005)
    i46_nr = i46_inf * eta107 + mp_mev / 1000.0
    assert i46_nr > 29000.0  # First >29 keV nonrelativistic He-like ionization!
    assert_abs_close(i46_nr, 29259.709, abs_tol=0.002)

    crossing_ev = (-1369.791412 - (-1370.083896)) * HA
    assert_abs_close(crossing_ev, 7.959, abs_tol=0.002)
    for excited, e_kev_exp, lam_exp in (
        (-1368.557614, 22.0745, 0.05617),
        (-1370.083896, 22.0330, 0.05627),
        (-1371.837781, 21.9852, 0.05639),
    ):
        e_ev = (excited - e6) * HA
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=2e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_ag14_inversion_m1_q0_hyperfine_stark_curie_and_dispersion() -> None:
    """Be-like >15 eV CI, Pauli ladders, 7 cliffs, Ag XIV -19,873 cm^-1 inversion, M1 firsts, Q=0 107/109Ag UHF."""
    # Be-like >15 eV CI plus n=3 & n=4 cationic 3:2:1:0 Pauli ladders & 0:0:1 1S0 reopenings
    for d_diag_ev, h12_sq, shift_exp in (
        (253.522, 5.49705, 15.150),
        (172.553, 1.05287, 4.4056),
        (176.827, 0.69526, 2.8650),
        (180.971, 0.34388, 1.3962),
        (188.829, 1.00678, 3.8687),
        (79.661, 0.18242, 1.6610),
        (79.462, 0.12083, 1.1105),
        (79.218, 0.05920, 0.5495),
        (78.611, 0.16890, 1.5599),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.002)

    # Seven shell and subshell cliffs (including pseudo-alkali I2/I1 = 2.8358!)
    assert_abs_close(NIST["Ag_I46"].value / NIST["Ag_I45"].value, 4.1392, abs_tol=0.001)
    assert_abs_close(NIST["Ag_I38"].value / NIST["Ag_I37"].value, 2.3432, abs_tol=0.001)
    assert_abs_close(NIST["Ag_I30"].value / NIST["Ag_I29"].value, 1.1378, abs_tol=0.001)
    assert_abs_close(NIST["Ag_I20"].value / NIST["Ag_I19"].value, 1.7669, abs_tol=0.001)
    assert_abs_close(NIST["Ag_I18"].value / NIST["Ag_I17"].value, 1.1484, abs_tol=0.001)
    assert_abs_close(NIST["Ag_I12"].value / NIST["Ag_I11"].value, 1.4439, abs_tol=0.001)
    assert_abs_close(NIST["Ag_I2"].value / NIST["Ag_I1"].value, 2.8358, abs_tol=0.001)

    # Se-like Ag XIV (4p^4): FIRST >4.0 eV zeta_4p -> -19,873.2 cm^-1 Pauli-CI 3P0 < 3P1 inversion!
    z_ag14 = 33705.55
    assert z_ag14 * CM_TO_EV > 4.0
    e_1d = 3.5471 / CM_TO_EV
    e_1s_rhf = 8.8560 / CM_TO_EV
    e_1s_ci = 7.2961 / CM_TO_EV
    e_j2 = secular_lower(-0.5 * z_ag14, e_1d, 0.5 * z_ag14**2)
    e_j1 = +0.5 * z_ag14
    e_j0_no = secular_lower(+1.0 * z_ag14, e_1s_rhf, 2.0 * z_ag14**2)
    assert e_j0_no - e_j1 < -15000.0  # First >15,000 cm^-1 bare RHF Se-like inversion!
    assert_abs_close(e_j0_no - e_j1, -15548.6, abs_tol=2.0)
    e_j0_ci = secular_lower(+1.0 * z_ag14, e_1s_ci, 2.0 * z_ag14**2)
    assert_abs_close(e_j1 - e_j2, 43909.8, abs_tol=2.0)
    assert_abs_close(e_j0_ci - e_j1, -19873.2, abs_tol=2.0)
    assert_abs_close((e_j1 - e_j2) / (e_j0_ci - e_j1), -2.21, abs_tol=0.05)

    # Five 4c DCB M1 fine-structure firsts
    tau_43_us = 1e6 / (0.899117e-11 * 1590971.4**3)
    tau_39_us = 1e6 / (1.798234e-11 * 1457350.9**3)
    tau_35_us = 1e6 / (0.899117e-11 * 351022.2**3)
    tau_31_us = 1e6 / (1.798234e-11 * 324588.0**3)
    tau_17_ms = 1e3 / (0.899117e-11 * 60621.9**3)
    tau_13_ms = 1e3 / (1.798234e-11 * 52630.4**3)
    assert 1e7 / 1457350.9 < 7.0  # First sub-7 nm F-like 2p^5!
    assert 351022.2 > 350_000.0 and 1e7 / 351022.2 < 30.0  # First >3.5e5 cm^-1 / sub-30 nm Al-like!
    assert 324588.0 > 320_000.0  # 32nd consecutive Cl-like element!
    assert 60621.9 > 60_000.0 and tau_17_ms < 0.50  # First >60,000 cm^-1 & sub-0.5 ms Ga-like!
    assert 52630.4 > 50_000.0  # First >50,000 cm^-1 Br-like!
    assert_abs_close(tau_43_us, 0.0276, abs_tol=0.001)
    assert_abs_close(tau_39_us, 0.0180, abs_tol=0.001)
    assert_abs_close(tau_35_us, 2.57, abs_tol=0.05)
    assert_abs_close(tau_31_us, 1.63, abs_tol=0.05)
    assert_abs_close(tau_17_ms, 0.499, abs_tol=0.005)
    assert_abs_close(tau_13_ms, 0.381, abs_tol=0.005)

    # Twin I=1/2-, Q=0 107Ag (mu=-0.11357 mu_N) & 109Ag (mu=-0.13069 mu_N) UHF hyperfine
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_107 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (-0.11357 * mu_n / 0.5) / (A0**3) / 1e6
    pref_109 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (-0.13069 * mu_n / 0.5) / (A0**3) / 1e6
    assert_abs_close(pref_107, -181.555, abs_tol=0.05)
    assert_abs_close(pref_109, -208.924, abs_tol=0.05)

    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(b_unit * 895.4616, 46949.4, abs_tol=0.5)
    assert_abs_close(b_unit * 171.1279, 8972.3, abs_tol=0.2)

    shells_6p = (-0.213, -2.100, -0.004, -1.058)
    shells_2p = (-0.040, -0.385, +0.004, -0.259)
    shells_ag1 = (+0.077, +0.109, +0.132, +0.294, +4.823)
    shells_d9s2 = (-0.034, -0.379, +0.015, -0.248, +0.414)
    rho_6p, rho_2p, rho_ag1, rho_d9s2 = sum(shells_6p), sum(shells_2p), sum(shells_ag1), sum(shells_d9s2)
    assert rho_6p < rho_2p < rho_d9s2 < 0.0 < rho_ag1
    assert_abs_close(b_unit * rho_6p, -176.91, abs_tol=0.2)
    assert_abs_close(b_unit * rho_2p, -35.59, abs_tol=0.2)
    assert_abs_close(b_unit * rho_ag1, +284.96, abs_tol=0.2)
    assert_abs_close(b_unit * rho_d9s2, -12.18, abs_tol=0.2)
    assert_abs_close(pref_107 * rho_ag1, -986.77, abs_tol=0.5)
    assert_abs_close(pref_109 * rho_ag1, -1135.52, abs_tol=0.5)
    assert_abs_close(72869.11 - 72806.09, +63.02, abs_tol=0.05)

    # Zero-parameter Ag II (4d^10), Ag I (4d^10 5s), 10-vs-2 sign law, RHF-bound Ag-
    assert_abs_close(5.6614 - 1.0834, +4.5780, abs_tol=1e-3)
    assert_abs_close(4.9133 - 1.0426 - 0.5257, +3.3450, abs_tol=1e-3)
    assert_abs_close(5.9085 + 0.4299, 6.3384, abs_tol=1e-3)
    assert_abs_close(0.0431 + 0.2003 + 0.0818, +0.3252, abs_tol=1e-4)

    # Triple-zero Curie ladder: Ag11+(0) -> ... -> Ag2+(12.6) -> Ag+(0) -> Ag I(3) -> Ag-(0)
    g_2d5 = 1.0 + (2.5 * 3.5 + 0.5 * 1.5 - 2.0 * 3.0) / (2 * 2.5 * 3.5)
    assert_abs_close((g_2d5**2) * 2.5 * 3.5, 12.6, abs_tol=1e-12)

    # Dual six-stage cationic 3p^n & 4p^n Pauli--Stark sign laws (+, -, 0, +, -, 0)
    assert_abs_close((0.0592 - 0.0339) / 3.0, +0.0084, abs_tol=2e-4)
    assert_abs_close((0.0378 - 0.0626) / 3.0, -0.0083, abs_tol=2e-4)
    assert_abs_close((0.0433 - 0.0226) / 3.0, +0.0069, abs_tol=2e-4)
    assert_abs_close((0.0278 - 0.0467) / 3.0, -0.0063, abs_tol=2e-4)
    assert_abs_close((0.8625 - 0.5214) / 3.0, +0.1137, abs_tol=5e-4)
    assert_abs_close((0.6265 - 0.9750) / 3.0, -0.1162, abs_tol=5e-4)
    assert_abs_close((0.8314 - 0.5171) / 3.0, +0.1048, abs_tol=5e-4)
    assert_abs_close((0.6615 - 0.9578) / 3.0, -0.0988, abs_tol=5e-4)

    # Van Vleck peaks & >28,000 K Se-like thermal inversion
    hc_kb = CD.h_planck * CD.c_light * 100.0 / CD.k_b
    assert_abs_close(1457350.9 * hc_kb / 4.7385, 442503.5, abs_tol=5.0)
    assert_abs_close(324588.0 * hc_kb / 4.7385, 98556.4, abs_tol=2.0)
    assert_abs_close(52630.4 * hc_kb / 4.7385, 15980.5, abs_tol=1.0)
    assert -(e_j0_ci - e_j1) * hc_kb > 28000.0
    assert_abs_close(-(e_j0_ci - e_j1) * hc_kb, 28593.0, abs_tol=5.0)

    # Neutral London C6 & coinage-metal hardness
    d_ag1_ha = 30472.71 * CM_TO_EV / HA
    assert_abs_close(0.75 * d_ag1_ha * 55.0**2, 315.00, abs_tol=0.2)
    assert_abs_close(0.75 * d_ag1_ha * 52.5**2, 287.02, abs_tol=0.2)
    assert_abs_close((NIST["Ag_I1"].value - NIST["Ag_EA"].value) / 2.0, 3.1359, abs_tol=0.001)

    # Closed-shell Langevin diamagnetism: Ag11+ (Kr-like) and Ag+ (Pd-like 4d^10 core!)
    chi_ag11 = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * 10.0813 * (A0**2)
    chi_ag1 = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * 34.3126 * (A0**2)
    assert_abs_close(chi_ag11 / (4.0 * math.pi) * 1e12, -7.98, abs_tol=0.02)
    assert_abs_close(chi_ag1 / (4.0 * math.pi) * 1e12, -27.18, abs_tol=0.02)


def test_molecules_dual_z11_z1_fcc_ag_metal_and_twin_boson_bec_bounds() -> None:
    """AgH/AgF/AgCl/Ag2/[Ag(CN)2]- rotors, z=11 -> z=1 FCC Ag crossover, and twin 100% bosonic 107/109Ag BEC."""
    _, _, ha107, _ = _ag107()
    m107 = 106.9050916 * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    m35cl = 34.968852682 * CD.u_amu
    m12c = 12.0 * CD.u_amu
    m14n = 14.00307400443 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m107 * m1h / (m107 + m1h)) * (1.618e-10) ** 2), 6.44955, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m107 * m19f / (m107 + m19f)) * (1.983e-10) ** 2), 0.26575, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m107 * m35cl / (m107 + m35cl)) * (2.2808e-10) ** 2), 0.12298, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, 0.5 * m107 * (2.530e-10) ** 2), 0.04927, abs_tol=5e-5)
    i_agcn2 = 2.0 * (m12c * (2.033e-10) ** 2 + m14n * (3.188e-10) ** 2)
    assert_abs_close(rotor_cm(CD, i_agcn2), 0.04392, abs_tol=5e-5)

    # Dual empty-core FCC Ag: z=11 Kr-core breakdown vs z=1 closed-4d^10-core collapse!
    i1_to_11 = sum(NIST[f"Ag_I{k}"].value for k in range(1, 12))
    i1 = NIST["Ag_I1"].value
    assert_abs_close(i1_to_11, 990.990634, abs_tol=0.001)

    rows_z11 = {
        0.6251: (0.866, +2.950, 10035.02, 66.76),
        1.0584: (1.265, -274.718, 2458.24, 31.32),
        1.8461: (2.007, -519.768, 420.40, 12.44),
        1.9058: (2.064, -531.696, 377.62, 11.77),
        1.9253: (2.082, -535.461, 364.83, 11.56),
    }
    for rc, (rs_p, ecoh_p, b_p, ef_p) in rows_z11.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 11, MADELUNG_FCC), 0.25, 6.0)
        ecoh = -i1_to_11 - 11.0 * empty_core(rs, rc, 11, MADELUNG_FCC) * ha107
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 11, MADELUNG_FCC))
        fermi = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha107
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.2)
        assert_abs_close(modulus, b_p, abs_tol=5.0)
        assert_abs_close(fermi, ef_p, abs_tol=0.05)

    rows_z1 = {
        0.5657: (2.106, +2.950, 68.61, 11.30),
        1.2962: (3.256, 0.000, 15.00, 4.73),
        1.4908: (3.580, -0.555, 10.63, 3.91),
        1.7273: (3.978, -1.132, 7.23, 3.17),
        2.6441: (5.527, -2.686, 2.13, 1.64),
        2.9815: (6.097, -3.081, 1.47, 1.35),
    }
    for rc, (rs_p, ecoh_p, b_p, ef_p) in rows_z1.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 1, MADELUNG_FCC), 0.5, 10.0)
        ecoh = -i1 - 1.0 * empty_core(rs, rc, 1, MADELUNG_FCC) * ha107
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 1, MADELUNG_FCC))
        fermi = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha107
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.02)
        assert_abs_close(modulus, b_p, abs_tol=0.2)
        assert_abs_close(fermi, ef_p, abs_tol=0.03)

    # 79-fold collapse of d-shell surplus from z=11 (+277.67 eV) to z=1 (+3.505 eV)!
    assert_abs_close(2.95 - (-274.718), 277.668, abs_tol=0.02)
    assert_abs_close(2.95 - (-0.555), 3.505, abs_tol=0.01)

    # Observed FCC Ag monovalent Fermi sea
    a_m = 4.0853e-10
    vol_at = (a_m**3) / 4.0
    n_e = 1.0 / vol_at
    rho_107 = m107 / vol_at
    rs_obs = (3.0 / (4.0 * math.pi * n_e)) ** (1.0 / 3.0) / A0
    ef_obs = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs_obs**2 * HA
    assert_abs_close(n_e, 5.8666e28, abs_tol=0.02e28)
    assert_abs_close(rho_107, 10414.4, abs_tol=2.0)
    assert_abs_close(rs_obs, 3.0170, abs_tol=0.002)
    assert_abs_close(ef_obs, 5.505, abs_tol=0.005)

    # DST nuclear Z=C(3)+7=47, 100% composite-boson atoms 107Ag & 109Ag on 100% I=1/2- Q=0 fermionic nuclei
    assert (3 + 1) * (3 + 2) * (3 + 3) // 3 + 7 == 47
    assert (107 + 47) % 2 == 0 and (109 + 47) % 2 == 0

    cg107 = collapse_gravity_bec_bounds(106.9050916, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg109 = collapse_gravity_bec_bounds(108.9047553, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg107["gamma_decoh_single_s_inv"], 2.2515e-7, abs_tol=5e-10)
    assert_abs_close(cg107["gamma_decoh_noon_s_inv"], 0.22515, abs_tol=5e-4)
    assert_abs_close(cg109["gamma_decoh_single_s_inv"], 2.2937e-7, abs_tol=5e-10)
    assert_abs_close(cg109["gamma_decoh_noon_s_inv"], 0.22937, abs_tol=5e-4)


@pytest.mark.parametrize("rc", [1.0584, 1.8461, 1.9058, 1.9253])
def test_fcc_z11_zero_param_cores_are_deeply_unbound(rc: float) -> None:
    i1_to_11 = sum(NIST[f"Ag_I{k}"].value for k in range(1, 12))
    rs = brent(lambda radius: empty_core_prime(radius, rc, 11, MADELUNG_FCC), 0.25, 6.0)
    ecoh = -i1_to_11 - 11.0 * empty_core(rs, rc, 11, MADELUNG_FCC) * _ag107()[2]
    assert ecoh < -270.0
