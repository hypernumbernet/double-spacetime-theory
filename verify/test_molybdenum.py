"""Closed-form and numerical checks for papers/atoms/dst-042molybdenum.tex.

Recomputes the scale bounds (Z=42, Z^2=1764, Z^3=74088, total electronic binding
>110 keV, 98Mo nuclear mass, FIRST Z*alpha>0.30 [0.306488], FIRST sub-1.26 pm Bohr
radius [1.259953 pm], FIRST nonrelativistic >24 keV hydrogenic 1s [24000.3082 eV],
FIRST >24.5 keV exact Dirac 1s_1/2 [24592.0638 eV], FIRST >1.2e6 cm^-1 hydrogenic
2p doublet [149.7294 eV = 1,207,649.0 cm^-1], hard X-ray Lyman-alpha
[18.55634/18.40661 keV, 0.06682/0.06736 nm], accelerating sub-1200 eV post-apex
descent of DST's unimodal Temple--Weinstein ell_C floor [1181.16 eV], r_cl floor
[34.5702 eV], relativistic ceiling 4/(42 alpha)=13.0510, and Herbst--Salpeter floor
[-2.650901 MeV]), 42-charge classical polyhedra (six-in-a-row magic five-orbit D_5h
global minimizer [2+10+10+10+10, C=732.07810754] executing four-rival triple energy
re-crossings against chiral D_3, exact full-icosahedral I_h [12+30, |I_h|=120,
widest -10.09% zero-breach margin], 14-pair breaching D_7d, and 20-pair breaching
D_10d, FIRST >47% non-bipyramid breach in D_21d [+47.45%, 42 pairs, Omega=-0.375120],
and four simultaneous milestones in 120-pair D_40h [first 120 pairs, first sub-0.15 lE
chord 0.149629, first >72% breach +72.58%, Omega=-0.719331, first >36% softening
-36.16%]), Hylleraas Mo XLI rational witnesses (-1737.905608 Ha, FIRST nonrelativistic
>23 keV He-like I41=23290.248 eV, FIRST >7 eV 2^3P<2^1S crossing [+7.135 eV], w/i/f
X-rays), n=3 and n=4 cationic 3:2:1:0 Pauli ladders, six shell cliffs (Period-5 FIRST
sub-2.0 I7/I6=1.8254), FIRST >3000 cm^-1 Pauli-CI 3P0<3P1 level inversion in Se-like
Mo IX (-1505.3 -> -3449.8 cm^-1, R_IC=-5.37), FIRST sub-0.10 us 2p M1 lifetime
([Mo XXXIV]), 95,97Mo (I=5/2+, mu=-0.9142/-0.9335 mu_N, Q=-0.022/+0.255 b) hyperfine
prefactors, FIRST >5000 T 4s contact field (+5131.91 T), pure-L=0 Fermi-contact
contrast (Mo+ +208.07/+212.46 MHz vs neutral Mo I ^7S_3), 4d-block maximum Curie
moment 4*sqrt(3) mu_B (C_el=48), dual six-stage cationic 3p^n & 4p^n Pauli--Stark sign
laws, 57,258 K Van Vleck peak ([Mo XXVI]), London C6 and hardness, Mo2/MoF6/MoO rotors,
deep z=6 BCC Ashcroft empty-core unbinding (-25.984 eV isolating +32.80 eV 4d-band
surplus), and DST's paired Z=C(3)+2=42 1g_{9/2}^2 composite bosons (92,98,100Mo) + BEC
CPTP collapse-gravity bounds. NIST ionization energies are read from data/.
"""

from __future__ import annotations

import math

import pytest

from calc.bec import collapse_gravity_bec_bounds
from calc.constants import load_codata, load_nist
from calc.core import channel_beta, channel_null_radius, channel_omega, kappa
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


def _mo98() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for bare dominant 98Mo42+."""
    binding = sum(NIST[f"Mo_I{stage}"].value for stage in range(1, 43))
    return bare_nucleus(CD, 97.90540361, 42, binding)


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


def _d5h_global_42() -> list[float]:
    """Global five-orbit D_5h Thomson minimizer (2+10+10+10+10 = 42)."""
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
    for sgn in (1.0, -1.0):
        pts += _ring(sgn * 0.84799344, 5, 0.0)
        pts += _ring(sgn * 0.54754814, 5, math.pi / 5.0)
        pts += _ring(sgn * 0.42170511, 5, 0.0)
    pts += _ring(0.0, 5, math.radians(20.3776))
    pts += _ring(0.0, 5, math.radians(51.6224))
    assert len(pts) == 42
    return pair_lengths(pts)


def _d3_second_42() -> list[float]:
    """Second local Thomson minimum (chiral D_3, seven 6-orbits = 42)."""
    layers = [
        (+0.94192154, 54.284),
        (+0.76413412, 0.0),
        (+0.64368383, 76.0702),
        (+0.52827533, 38.8459),
        (+0.29797473, 8.0816),
        (+0.24382489, 95.4428),
        (+0.10425713, 61.3839),
        (-0.10425713, 31.8108),
        (-0.24382489, 117.7519),
        (-0.29797473, 85.1131),
        (-0.52827533, 54.3488),
        (-0.64368383, 17.1246),
        (-0.76413412, 93.1948),
        (-0.94192154, 38.9107),
    ]
    pts: list[tuple[float, float, float]] = []
    for z_val, deg in layers:
        pts += _ring(z_val, 3, math.radians(deg))
    assert len(pts) == 42
    return pair_lengths(pts)


def _ih_42() -> list[float]:
    """Exact full-icosahedral I_h (12 icosahedron + 30 edge midpoints = 42)."""
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    raw = []
    for s1 in (-1.0, 1.0):
        for s2 in (-1.0, 1.0):
            raw.append((0.0, s1, s2 * phi))
            raw.append((s1, s2 * phi, 0.0))
            raw.append((s2 * phi, 0.0, s1))
    ico = [
        (x / math.sqrt(x * x + y * y + z * z), y / math.sqrt(x * x + y * y + z * z), z / math.sqrt(x * x + y * y + z * z))
        for x, y, z in raw
    ]
    mids = []
    for i in range(12):
        for j in range(i + 1, 12):
            if math.dist(ico[i], ico[j]) < 1.1:
                mx = ico[i][0] + ico[j][0]
                my = ico[i][1] + ico[j][1]
                mz = ico[i][2] + ico[j][2]
                norm = math.sqrt(mx * mx + my * my + mz * mz)
                mids.append((mx / norm, my / norm, mz / norm))
    pts = ico + mids
    assert len(pts) == 42
    return pair_lengths(pts)


def _d7d_42() -> list[float]:
    h1, h2, h3 = 0.8466795, 0.4934002, 0.1646891
    pts = (
        _ring(h1, 7, 0.0)
        + _ring(h2, 7, math.pi / 7.0)
        + _ring(h3, 7, 0.0)
        + _ring(-h3, 7, math.pi / 7.0)
        + _ring(-h2, 7, 0.0)
        + _ring(-h1, 7, math.pi / 7.0)
    )
    assert len(pts) == 42
    return pair_lengths(pts)


def _d10d_42() -> list[float]:
    h1, h2 = 0.7228621, 0.2428102
    pts = (
        [(0.0, 0.0, 1.0)]
        + _ring(h1, 10, 0.0)
        + _ring(h2, 10, math.pi / 10.0)
        + _ring(-h2, 10, 0.0)
        + _ring(-h1, 10, math.pi / 10.0)
        + [(0.0, 0.0, -1.0)]
    )
    assert len(pts) == 42
    return pair_lengths(pts)


def _d14h_42() -> list[float]:
    h = 0.6490437
    pts = _ring(h, 14, 0.0) + _ring(0.0, 14, math.pi / 14.0) + _ring(-h, 14, 0.0)
    assert len(pts) == 42
    return pair_lengths(pts)


def _d20d_42() -> list[float]:
    h = 0.4379448
    pts = [(0.0, 0.0, 1.0)] + _ring(h, 20, 0.0) + _ring(-h, 20, math.pi / 20.0) + [(0.0, 0.0, -1.0)]
    assert len(pts) == 42
    return pair_lengths(pts)


def _d21d_42() -> list[float]:
    h = 0.4511789
    pts = _ring(h, 21, 0.0) + _ring(-h, 21, math.pi / 21.0)
    assert len(pts) == 42
    return pair_lengths(pts)


def test_mo42_six_firsts_accelerating_sub1200_tw_descent_and_hs() -> None:
    """Bare 98Mo, total binding >110 keV, six short-distance firsts, sub-1200 eV TW ell_C, HS."""
    total_bind = sum(NIST[f"Mo_I{stage}"].value for stage in range(1, 43))
    assert total_bind > 110000.0  # First element above 110 keV total electronic binding!
    assert_abs_close(total_bind, 110095.1645, abs_tol=0.005)

    ratio98, eta98, ha98, ry98 = _mo98()
    assert 42**2 == 1764 and 42**3 == 74088
    assert_abs_close(ratio98, 178428.85, abs_tol=0.05)
    assert_abs_close(eta98, 0.9999943956, abs_tol=5e-11)
    assert_abs_close(ha98, 27.211234, abs_tol=5e-7)

    # First Z*alpha > 0.30, first sub-1.26 pm Bohr radius, first >24 keV NR 1s
    assert 42.0 * CD.alpha > 0.30
    assert_abs_close(42.0 * CD.alpha, 0.306488, abs_tol=5e-6)
    assert_abs_close(4.0 / (42.0 * CD.alpha), 13.0510, abs_tol=5e-5)

    a_mo = (A0 * 1e12 / eta98) / 42.0
    assert a_mo < 1.26
    assert_abs_close(a_mo, 1.259953, abs_tol=5e-6)
    b1s_nr = (42**2) * ry98
    assert b1s_nr > 24000.0
    assert_abs_close(b1s_nr, 24000.3082, abs_tol=5e-4)

    # First-order shifts
    d1_c, sp_c = hydrogenic_shifts(ry98, eta98, 42, CD.alpha)
    assert_abs_close(d1_c, 58846.3, abs_tol=0.2)
    assert_abs_close(d1_c / b1s_nr, 2.4519, abs_tol=5e-5)
    assert_abs_close(sp_c, 4903.86, abs_tol=0.1)

    d1_r, sp_r = hydrogenic_shifts(ry98, eta98, 42, CD.alpha**2)
    assert_abs_close(d1_r, 429.422, abs_tol=0.01)
    assert_abs_close(sp_r, 35.7852, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry98, eta98, 42, CD.lambda_q)
    assert_abs_close(d1_q, 2.104e-19, abs_tol=0.002e-19)
    assert_abs_close(sp_q, 1.753e-20, abs_tol=0.002e-20)

    # Accelerating post-apex descent of TW ell_C floor below 1200 eV!
    pw_c, lb_c = comparison_lower(b1s_nr, 42, eta98, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 42, eta98, CD.alpha**2)
    _, lb_41 = comparison_lower((41**2) * (HA / 2.0), 41, 1.0, CD.alpha)
    _, lb_40 = comparison_lower((40**2) * (HA / 2.0), 40, 1.0, CD.alpha)
    assert lb_c < 1200.0 < lb_41 < lb_40
    assert (lb_41 - lb_c) > 2.0 * (lb_40 - lb_41)  # Accelerating descent!
    assert pw_c < 0.75
    assert_abs_close(pw_c, 0.198189, abs_tol=5e-6)
    assert_abs_close(lb_c, 1181.16, abs_tol=0.02)
    assert_abs_close(pw_r, 1.4463e-3, abs_tol=5e-7)
    assert_abs_close(lb_r, 34.5702, abs_tol=0.001)

    # First >24.5 keV Dirac 1s_1/2 and first >1.2e6 cm^-1 2p doublet
    b1 = dirac_binding(CD, 42, eta98, 1, 0.5)
    b2s = dirac_binding(CD, 42, eta98, 2, 0.5)
    b2p = dirac_binding(CD, 42, eta98, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 24500.0
    assert_abs_close(b1, 24592.0638, abs_tol=0.002)
    res_dirac = b1 - NIST["Mo_I42"].value
    assert_abs_close(res_dirac, 19.8038, abs_tol=0.002)
    assert lb_r > res_dirac and lb_c > res_dirac
    assert (b2s - b2p) / CM_TO_EV > 1_200_000.0
    assert_abs_close(b2s - b2p, 149.7294, abs_tol=0.001)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 1207649.0, abs_tol=1.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert_abs_close(ly1 / 1000.0, 18.55634, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 18.40661, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.06682, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.06736, abs_tol=5e-5)

    # Direct Lamb ceiling in Mo XLII alone (if res=19.8038 eV)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1300, abs_tol=0.001)

    # Multi-electron Herbst--Salpeter floor (-2.650901 MeV)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - (math.pi * 42.0 * CD.alpha / 2.0) ** 2))
    assert_abs_close(hs_1, -63116.69, abs_tol=0.05)
    assert_abs_close(42 * hs_1 / 1e6, -2.650901, abs_tol=5e-6)


def test_forty_two_charge_polyhedra_d5h_ih_recrossings_d21d_and_d40h() -> None:
    """Six-in-a-row magic D_5h, exact I_h four-rival triple re-crossings, >47% D_21d, 120-pair D_40h."""
    d5h_len = _d5h_global_42()
    d3_len = _d3_second_42()
    ih_len = _ih_42()
    d7d_len = _d7d_42()
    d10d_len = _d10d_42()
    d14h_len = _d14h_42()
    d20d_len = _d20d_42()
    d21d_len = _d21d_42()
    d40_grp = bipyramid_chords(40)
    assert sum(mult for mult, _ in d40_grp) == 861
    assert_abs_close(coulomb_lengths(d5h_len), 732.07810754, abs_tol=5e-4)
    assert_abs_close(coulomb_lengths(ih_len), 732.25624103, abs_tol=5e-5)

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "D5h_glob": (d5h_len,  17.43043, 1.09936, 0.59211, -233.04242, 57.820),
        "D3_2nd":   (d3_len,   17.43219, 1.09935, 0.58699, -233.04206, 57.808),
        "Ih":       (ih_len,   17.43467, 1.09942, 0.60087, -233.04228, 57.808),
        "D7d":      (d7d_len,  17.48076, 1.09957, 0.50772, -233.03886, 57.618),
        "D10d":     (d10d_len, 17.51538, 1.09929, 0.46946, -233.04090, 57.487),
        "D14h":     (d14h_len, 18.02191, 1.09688, 0.37137, -233.07583, 56.066),
        "D20d":     (d20d_len, 18.89671, 1.08472, 0.30510, -233.19343, 53.126),
        "D21d":     (d21d_len, 19.38874, 1.07820, 0.28682, -233.30987, 52.414),
    }
    for name, (lengths, c_exp, x_exp, d_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 861
        root, energy, curv, short = breathing_lengths(lengths, 42, left=0.80, right=1.30)
        assert_abs_close(coulomb_lengths(lengths) / 42.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.005)
        if name in {"D5h_glob", "D3_2nd", "Ih"}:
            assert short > r_null
        if name == "Ih":
            assert_abs_close((r_null - short) / r_null, -0.1009, abs_tol=3e-4)
            assert energy < -233.04206  # I_h beats 2nd Coulomb min D_3 in DST energy!
        if name == "D21d":
            pen = (r_null - short) / r_null
            assert pen > 0.47  # First >47% non-bipyramid breach!
            assert_abs_close(pen, 0.4745, abs_tol=3e-4)
            assert_abs_close(channel_omega(1.0, short), -0.375120, abs_tol=5e-6)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -8.7482e-3, abs_tol=5e-7)

    # Four-rival triple energy re-crossings of global D_5h against D_3, I_h, D_7d, and D_10d
    f_g = lambda x: energy_lengths(x, d5h_len, 42)
    f_3 = lambda x: energy_lengths(x, d3_len, 42)
    f_ih = lambda x: energy_lengths(x, ih_len, 42)
    f_7 = lambda x: energy_lengths(x, d7d_len, 42)
    f_10 = lambda x: energy_lengths(x, d10d_len, 42)
    f_14 = lambda x: energy_lengths(x, d14h_len, 42)
    f_20 = lambda x: energy_lengths(x, d20d_len, 42)
    f_21 = lambda x: energy_lengths(x, d21d_len, 42)
    f_40 = lambda x: energy_groups(x, d40_grp, 42)

    assert_abs_close(brent(lambda x: f_g(x) - f_3(x), 0.85, 1.00), 0.92945, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_3(x), 1.40, 1.80), 1.58062, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_3(x), 3.40, 4.40), 3.90821, abs_tol=1e-3)
    assert_abs_close(brent(lambda x: f_g(x) - f_ih(x), 0.75, 0.90), 0.81404, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_ih(x), 1.10, 1.25), 1.14378, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_ih(x), 2.50, 3.30), 2.93375, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_7(x), 0.82, 0.98), 0.90159, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_7(x), 1.18, 1.38), 1.25679, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_7(x), 2.70, 3.50), 3.12131, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_10(x), 0.95, 1.08), 1.02172, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_10(x), 1.15, 1.35), 1.22482, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_10(x), 2.50, 3.30), 2.93687, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_14(x), 1.90, 2.70), 2.31349, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_20(x), 1.60, 2.30), 1.92115, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_21(x), 1.40, 1.95), 1.65126, abs_tol=3e-4)
    assert_abs_close(brent(lambda x: f_g(x) - f_40(x), 1.35, 1.85), 1.58907, abs_tol=3e-4)

    # D_40h bipyramid: 120 pairs, sub-0.15 ell_E chord, >72% breach, >45% j=2, >36% softening
    root_40, e_40, curv_40, short_40 = breathing_groups(d40_grp, 42, left=0.80, right=1.30)
    assert_abs_close(coulomb_groups(d40_grp) / 42.0, 24.48582, abs_tol=5e-5)
    assert_abs_close(root_40, 0.95355, abs_tol=5e-5)
    assert short_40 < 0.15  # First sub-0.15 ell_E chord!
    assert_abs_close(short_40, 0.149629, abs_tol=5e-5)
    assert_abs_close(e_40, -235.72675, abs_tol=5e-5)
    assert_abs_close(curv_40, 36.911, abs_tol=0.005)
    soft = (57.820 - curv_40) / 57.820
    assert soft > 0.36  # First >36% curvature softening!
    assert_abs_close(soft, 0.3616, abs_tol=5e-4)

    d1_40 = 2.0 * math.sin(1.0 * math.pi / 40.0) * root_40
    d2_40 = 2.0 * math.sin(2.0 * math.pi / 40.0) * root_40
    d3_40 = 2.0 * math.sin(3.0 * math.pi / 40.0) * root_40
    d4_40 = 2.0 * math.sin(4.0 * math.pi / 40.0) * root_40
    assert d1_40 < r_null and d2_40 < r_null and d3_40 < r_null < d4_40  # 120 pairs inside!
    assert (r_null - d1_40) / r_null > 0.72
    assert_abs_close((r_null - d1_40) / r_null, 0.7258, abs_tol=3e-4)
    assert_abs_close(channel_omega(1.0, d1_40), -0.719331, abs_tol=5e-6)
    assert_abs_close(float(kappa(channel_beta(1.0, d1_40))), -2.5514e-2, abs_tol=5e-6)
    assert (r_null - d2_40) / r_null > 0.45
    assert_abs_close(d2_40, 0.298335, abs_tol=5e-6)
    assert_abs_close(channel_omega(1.0, d2_40), -0.352322, abs_tol=5e-6)
    assert_abs_close(d3_40, 0.445202, abs_tol=5e-6)
    assert_abs_close((r_null - d3_40) / r_null, 0.1843, abs_tol=3e-4)
    assert_abs_close(channel_omega(1.0, d3_40), -0.117580, abs_tol=5e-6)
    assert channel_omega(1.0, d4_40) > 0.0


def test_hylleraas_witnesses_first_23kev_nr_and_7ev_crossing() -> None:
    """Mo XLI rational Hylleraas (-1737.905608 Ha), >23 keV I41^nr, >7 eV 2^3P<2^1S crossing."""
    ratio98, eta98, _, _ = _mo98()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -667.0 / 8.0)
    e3 = scaled(4118131.0 / 4000000.0, 817571.0 / 800000.0, -1368360797.0 / 16000000.0)
    e6 = scaled(4792987.0 / 4000000.0, 4523167.0 / 4000000.0, -388210721.0 / 4000000.0)
    assert_abs_close(e1, -1737.847656, abs_tol=5e-7)
    assert_abs_close(e3, -1737.903398, abs_tol=5e-7)
    assert_abs_close(e6, -1737.905608, abs_tol=5e-7)
    i41_inf = (-1764.0 / 2.0 - e6) * HA
    assert i41_inf > 23000.0
    assert_abs_close(i41_inf, 23290.378, abs_tol=0.002)
    mp_mev = (1.0 / ratio98) * 5.1228 * HA * 1000.0
    assert_abs_close(mp_mev, 0.7813, abs_tol=0.0005)
    assert_abs_close(i41_inf * eta98 + mp_mev / 1000.0, 23290.248, abs_tol=0.002)

    crossing_ev = (-1092.825622 - (-1093.087816)) * HA
    assert crossing_ev > 7.0  # First >7 eV 2^3P < 2^1S crossing!
    assert_abs_close(crossing_ev, 7.135, abs_tol=0.002)
    for excited, e_kev_exp, lam_exp in (
        (-1091.732120, 17.5833, 0.0705),
        (-1093.087816, 17.5464, 0.0707),
        (-1094.652444, 17.5038, 0.0708),
    ):
        e_ev = (excited - e6) * HA
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=2e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_mo9_inversion_m1_hyperfine_stark_curie_and_dispersion() -> None:
    """Pauli ladders, 6 cliffs, >3000 cm^-1 Mo IX inversion, sub-0.10 us M1, 95,97Mo UHF, Stark."""
    # n=3 and n=4 cationic 3:2:1:0 Pauli ladders & 0:0:1 selective 1S0 reopenings
    for d_diag_ev, h12_sq, shift_exp in (
        (149.463, 0.81318, 3.9255),
        (144.812, 0.53616, 2.6915),
        (156.271, 0.26462, 1.2439),
        (162.522, 0.77253, 3.4465),
        (60.240, 0.12142, 1.4573),
        (59.733, 0.07895, 0.9631),
        (59.181, 0.03842, 0.4768),
        (57.965, 0.10778, 1.3456),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.002)

    # Six shell and subshell cliffs — Period-5 FIRST sub-2.0 N->4d cliff!
    assert_abs_close(NIST["Mo_I41"].value / NIST["Mo_I40"].value, 4.1677, abs_tol=0.001)
    assert_abs_close(NIST["Mo_I33"].value / NIST["Mo_I32"].value, 2.3783, abs_tol=0.001)
    assert_abs_close(NIST["Mo_I25"].value / NIST["Mo_I24"].value, 1.1673, abs_tol=0.001)
    assert_abs_close(NIST["Mo_I15"].value / NIST["Mo_I14"].value, 1.7978, abs_tol=0.001)
    assert_abs_close(NIST["Mo_I13"].value / NIST["Mo_I12"].value, 1.2120, abs_tol=0.001)
    n4d_cliff = NIST["Mo_I7"].value / NIST["Mo_I6"].value
    assert n4d_cliff < 2.0
    assert_abs_close(n4d_cliff, 1.8254, abs_tol=0.001)

    # FIRST >3000 cm^-1 PAULI-CI 3P0 < 3P1 LEVEL INVERSION IN Se-LIKE Mo IX (4p^4)
    z_mo9 = 15119.50
    e_1d = 2.8070 / CM_TO_EV
    e_1s_rhf = 7.0038 / CM_TO_EV
    e_1s_ci = 5.6583 / CM_TO_EV
    e_j2 = secular_lower(-0.5 * z_mo9, e_1d, 0.5 * z_mo9**2)
    e_j1 = +0.5 * z_mo9
    e_j0_no = secular_lower(+1.0 * z_mo9, e_1s_rhf, 2.0 * z_mo9**2)
    assert e_j0_no - e_j1 < -1500.0  # First >1500 cm^-1 bare inversion!
    assert_abs_close(e_j0_no - e_j1, -1505.3, abs_tol=2.0)
    e_j0_ci = secular_lower(+1.0 * z_mo9, e_1s_ci, 2.0 * z_mo9**2)
    assert e_j0_ci - e_j1 < -3000.0  # First >3000 cm^-1 Pauli-CI inversion!
    assert_abs_close(e_j1 - e_j2, 18521.1, abs_tol=2.0)
    assert_abs_close(e_j0_ci - e_j1, -3449.8, abs_tol=2.0)
    assert_abs_close((e_j1 - e_j2) / (e_j0_ci - e_j1), -5.37, abs_tol=0.05)

    # M1 radiative lifetimes: FIRST sub-0.10 us 2p M1 ([Mo XXXIV]) + [Mo XXXVIII], [Mo XXVI], [Mo VIII]
    tau_mo34_us = 1e6 / (1.7982e-11 * 884806.56**3)
    assert tau_mo34_us < 0.10
    assert_abs_close(tau_mo34_us, 0.0803, abs_tol=0.001)
    assert_abs_close(1e6 / (0.8991e-11 * 976598.53**3), 0.1194, abs_tol=0.001)
    assert_abs_close(1e3 / (1.7982e-11 * 188574.23**3), 0.0083, abs_tol=0.0005)
    assert_abs_close(1e3 / (1.7982e-11 * 23388.63**3), 4.35, abs_tol=0.05)

    # 95Mo and 97Mo (I=5/2+, mu=-0.9142/-0.9335 mu_N, Q=-0.022/+0.255 b) prefactors & >5000 T 4s
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_c95 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (-0.9142 * mu_n / 2.5) / (A0**3) / 1e6
    pref_c97 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (-0.9335 * mu_n / 2.5) / (A0**3) / 1e6
    pref_q95 = (CD.hartree_j / CD.h_planck / 1e6) * (-0.022 * 1e-28 / (A0**2))
    pref_q97 = (CD.hartree_j / CD.h_planck / 1e6) * (+0.255 * 1e-28 / (A0**2))
    assert_abs_close(pref_c95, -292.292, abs_tol=0.05)
    assert_abs_close(pref_c97, -298.463, abs_tol=0.05)
    assert_abs_close(pref_q95, -5.169, abs_tol=0.02)
    assert_abs_close(pref_q97, +59.916, abs_tol=0.02)

    b_mo31 = (2.0 * CD.mu_0 / 3.0) * mu_b * 612.46102 / (A0**3)
    b_mo13 = (2.0 * CD.mu_0 / 3.0) * mu_b * 97.88055 / (A0**3)
    assert b_mo31 > 32000.0
    assert b_mo13 > 5000.0  # First >5000 T valence-4s contact field!
    assert_abs_close(b_mo31, 32111.55, abs_tol=0.5)
    assert_abs_close(b_mo13, 5131.91, abs_tol=0.1)

    # Pure L=0 Fermi-contact sign clash: Mo+ (4d^5 6S) vs neutral Mo I (4d^5 5s 7S) vs Mo I (4d^4 5s^2 5D)
    shells_mo_plus = (-0.04047, -0.88517, +0.23964, -2.87331)
    shells_7s = (+0.04440, -0.75513, +0.37786, -2.46332, +4.53275)
    shells_5d = (+0.00365, -0.68969, +0.28101, -2.09101, +2.24413)
    rho_plus = sum(shells_mo_plus)
    rho_7s = sum(shells_7s)
    rho_5d = sum(shells_5d)
    assert rho_plus < 0.0 and rho_7s > 0.0 and rho_5d < 0.0
    assert_abs_close(rho_plus, -3.55931, abs_tol=5e-5)
    assert_abs_close(rho_7s, +1.73656, abs_tol=5e-5)
    assert_abs_close(rho_5d, -0.25191, abs_tol=5e-5)
    # A_con = pref_c * rho / (2*S): 2*S = 5 for Mo+ 6S, 2*S = 6 for Mo I 7S
    assert_abs_close(pref_c95 * rho_plus / 5.0, +208.07, abs_tol=0.1)
    assert_abs_close(pref_c97 * rho_plus / 5.0, +212.46, abs_tol=0.1)
    assert_abs_close(pref_c95 * 4.16135 / 6.0, -202.72, abs_tol=0.1)
    assert_abs_close(pref_c97 * 4.16135 / 6.0, -207.00, abs_tol=0.1)
    canc_5d = 1.0 - abs(rho_5d) / sum(abs(x) for x in shells_5d)
    assert_abs_close(canc_5d, 0.9526, abs_tol=5e-4)

    # Madelung balance & 4c-DCB+171-CSF threshold-crossing Mo-
    assert_abs_close(2.8885 - 0.6152 - 0.7125, +1.5608, abs_tol=1e-4)
    assert -0.6320 + 0.5553 + 0.0506 < 0.0  # Angular p^2 CI + 4c DCB still unbound!
    assert_abs_close(-0.6320 + 0.5553 + 0.0506, -0.0261, abs_tol=1e-4)
    assert -0.6320 + 0.6265 < 0.0  # Full 171-CSF CI still unbound nonrelativistically!
    assert -0.6320 + 0.6265 + 0.0506 > 0.0  # 4c DCB crosses threshold!
    assert_abs_close(-0.6320 + 0.6265 + 0.0506, +0.0451, abs_tol=2e-4)

    # 4d-block maximum Curie moment: Mo I 4d^5 5s ^7S_3 (g_J=2, J=3 -> C_el=48, mu_eff=4*sqrt(3))
    c_el_mo1 = (2.0**2) * 3.0 * 4.0
    assert c_el_mo1 == 48.0
    assert_abs_close(math.sqrt(c_el_mo1), 6.9282, abs_tol=1e-4)

    # Dual six-stage cationic 3p^n & 4p^n Pauli--Stark sign laws (+, -, 0, +, -, 0)
    assert_abs_close((0.0901 - 0.0518) / 3.0, +0.0128, abs_tol=2e-4)
    assert_abs_close((0.0581 - 0.0959) / 3.0, -0.0126, abs_tol=2e-4)
    assert_abs_close((0.0674 - 0.0358) / 3.0, +0.0105, abs_tol=2e-4)
    assert_abs_close((0.0443 - 0.0733) / 3.0, -0.0097, abs_tol=2e-4)
    assert_abs_close((1.7729 - 1.0841) / 3.0, +0.2296, abs_tol=5e-4)
    assert_abs_close((1.3295 - 2.0418) / 3.0, -0.2374, abs_tol=5e-4)
    assert_abs_close((1.8489 - 1.2034) / 3.0, +0.2152, abs_tol=5e-4)
    assert_abs_close((1.5846 - 2.1924) / 3.0, -0.2026, abs_tol=5e-4)

    # 57,258 K Van Vleck peak in [Mo XXVI], London C6, hardness, Langevin diamagnetism
    hc_kb = CD.h_planck * CD.c_light * 100.0 / CD.k_b
    assert_abs_close(188574.23 * hc_kb / 4.7385, 57257.8, abs_tol=2.0)
    assert_abs_close(23388.63 * hc_kb / 4.7385, 7101.6, abs_tol=0.5)

    d_mo1_ha = 26320.42 * CM_TO_EV / HA
    assert_abs_close(0.75 * d_mo1_ha * 87.0**2, 680.8, abs_tol=1.0)
    assert_abs_close((NIST["Mo_I1"].value - NIST["Mo_EA"].value) / 2.0, 3.1726, abs_tol=0.001)

    chi_mo6p = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * 15.898 * (A0**2)
    chi_mo24p = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * 1.557 * (A0**2)
    assert_abs_close(chi_mo6p / (4.0 * math.pi) * 1e12, -12.59, abs_tol=0.02)
    assert_abs_close(chi_mo24p / (4.0 * math.pi) * 1e12, -1.23, abs_tol=0.02)


def test_molecules_z6_bcc_metal_unbinding_and_paired_1g92_bec_bounds() -> None:
    """Mo2/MoF6/MoO rotors, deep z=6 BCC empty-core unbinding, and paired 1g_{9/2}^2 BEC bounds."""
    _, _, ha98, _ = _mo98()
    m98 = 97.90540361 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m98 / 2.0) * (1.929e-10) ** 2), 0.09255, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m98 / 2.0) * (1.938e-10) ** 2), 0.09169, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m98 * m16o / (m98 + m16o)) * (1.713e-10) ** 2), 0.41785, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, 4.0 * m19f * (1.818e-10) ** 2), 0.06712, abs_tol=5e-5)

    # Deep unbinding of zero-parameter z=6 BCC empty-core metal!
    i1_to_6 = sum(NIST[f"Mo_I{k}"].value for k in range(1, 7))
    assert_abs_close(i1_to_6, 213.95647, abs_tol=0.001)
    rows = {
        1.0442: (1.561, +6.820, 717.71, 20.56),
        1.3291: (1.877, -25.984, 359.19, 14.22),
        2.3151: (2.984, -90.027, 61.14, 5.63),
        2.4417: (3.126, -95.203, 51.08, 5.13),
        2.4824: (3.172, -96.775, 48.29, 4.98),
    }
    for rc, (rs_p, ecoh_p, b_p, ef_p) in rows.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 6, MADELUNG_BCC), 0.7, 6.0)
        energy = empty_core(rs, rc, 6, MADELUNG_BCC)
        ecoh = -i1_to_6 - 6.0 * energy * ha98
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 6, MADELUNG_BCC))
        fermi = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha98
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.02)
        assert_abs_close(modulus, b_p, abs_tol=0.2)
        assert_abs_close(fermi, ef_p, abs_tol=0.02)

    def ecoh_of_rc(rc: float) -> float:
        rs = brent(lambda r: empty_core_prime(r, rc, 6, MADELUNG_BCC), 0.7, 6.0)
        return -i1_to_6 - 6.0 * empty_core(rs, rc, 6, MADELUNG_BCC) * ha98

    rc_crit = brent(ecoh_of_rc, 0.7, 2.0)
    assert rc_crit < 1.3291  # Full core r_c^(36) sits well outside r_c^crit -> deeply unbound!
    assert_abs_close(rc_crit, 1.0964, abs_tol=0.002)
    assert_abs_close(6.82 - (-25.984), 32.804, abs_tol=0.02)  # +32.80 eV/atom 4d-band surplus!

    # Observed BCC Mo Fermi sea
    a_m = 3.1470e-10
    vol_at = (a_m**3) / 2.0
    n_e = 6.0 / vol_at
    m_nat = 95.95 * CD.u_amu
    rho_nat = m_nat / vol_at
    rs_obs = (3.0 / (4.0 * math.pi * n_e)) ** (1.0 / 3.0) / A0
    ef_obs = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs_obs**2 * HA
    assert_abs_close(n_e, 3.850e29, abs_tol=0.02e29)
    assert_abs_close(rho_nat, 10224.3, abs_tol=2.0)
    assert_abs_close(rs_obs, 1.611, abs_tol=0.002)
    assert_abs_close(ef_obs, 19.299, abs_tol=0.005)

    # DST nuclear paired 1g_{9/2}^2 proton intruder Z=C(3)+2=42, 74.56% bosons, and BEC bounds
    assert (3 + 1) * (3 + 2) * (3 + 3) // 3 + 2 == 42
    assert_abs_close(14.53 + 9.15 + 16.67 + 24.39 + 9.82, 74.56, abs_tol=1e-6)
    assert_abs_close(15.84 + 9.60, 25.44, abs_tol=1e-6)
    for a_mass in (92, 94, 96, 98, 100):
        assert (a_mass + 42) % 2 == 0
    for a_mass in (95, 97):
        assert (a_mass + 42) % 2 == 1

    cg98 = collapse_gravity_bec_bounds(97.90540361, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg92 = collapse_gravity_bec_bounds(91.90680715, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg100 = collapse_gravity_bec_bounds(99.9074680, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg98["gamma_decoh_single_s_inv"], 2.0620e-7, abs_tol=5e-10)
    assert_abs_close(cg98["gamma_decoh_noon_s_inv"], 0.20620, abs_tol=5e-4)
    assert_abs_close(cg92["gamma_decoh_single_s_inv"], 1.9357e-7, abs_tol=5e-10)
    assert_abs_close(cg100["gamma_decoh_single_s_inv"], 2.1042e-7, abs_tol=5e-10)


@pytest.mark.parametrize("rc", [1.3291, 2.3151, 2.4417, 2.4824])
def test_bcc_z6_zero_param_cores_are_deeply_unbound(rc: float) -> None:
    i1_to_6 = sum(NIST[f"Mo_I{k}"].value for k in range(1, 7))
    rs = brent(lambda radius: empty_core_prime(radius, rc, 6, MADELUNG_BCC), 0.7, 6.0)
    ecoh = -i1_to_6 - 6.0 * empty_core(rs, rc, 6, MADELUNG_BCC) * _mo98()[2]
    assert ecoh < -20.0
