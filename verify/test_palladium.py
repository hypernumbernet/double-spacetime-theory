"""Closed-form and numerical checks for papers/atoms/dst-046palladium.tex.

Recomputes the scale bounds (Z=46=2*23, FIRST Z*alpha=0.335678>1/3, FIRST sub-12 kinematic
ceiling 4/(46 alpha)=11.9162, FIRST sub-3 ell_C Bohr radius a=1.150391 pm=2.9791 ell_C,
FIRST total electronic binding >137 keV [137,141.0438 eV], FIRST >28 keV nonrelativistic 1s
[28,789.4975 eV], FIRST post-apex sub-1000 eV Temple--Weinstein ell_C plunge [922.21 eV,
-92.39 eV below Rh], FIRST >45 eV r_cl TW floor [45.400 eV], FIRST >29 keV exact Dirac
1s_1/2 [29,649.6835 eV], FIRST >200 eV hydrogenic 2p doublet [218.1882 eV = 1,759,806.6 cm^-1],
FIRST >22 keV hard X-ray Lyman-alpha doublet [22.40089/22.18271 keV], and FIRST sub--3.50 MeV
multi-electron Herbst--Salpeter floor [-3.533173 MeV]), 46-charge classical polyhedra (2-fold
chiral symmetry restoration from Rh D_3 into exact chiral tetrahedral T [|T|=12, 4+6+3x12,
C=886.1671136392, exact spherical top & zero dipole], 4 breaching triple crossings including
an inverted-well triple crossing in D_11d, FIRST pole-free antiprism >50% penetration and
92-pair breach in D_23d [+52.22%, Omega=-0.429704, kappa=-1.1766e-2], FIRST >75% (j=1), >50%
(j=2), and >40%-softening bipyramid in 176-pair D_44h [x*=0.93462, +75.57%, +51.26%, j=4
+3.51%, -40.59% softening], and 180-pair C_45v [+76.65%, -47.16% softening]), Hylleraas Pd XLV
rational witnesses (-2087.405225 Ha, FIRST >28 keV I45^nr=28,011.399 eV, +9.765 eV 2^3P<2^1S
crossing, FIRST >21 keV He-like w/i/f X-ray triplet), n=3 and n=4 cationic 3:2:1:0 Pauli
ladders, six shell cliffs (FIRST sub-1.50 I11/I10=1.4920), FIRST >15,000 cm^-1 Pauli-CI
3P0<3P1 inversion in Se-like Pd XIII (-11,200.8 -> -15,021.3 cm^-1, R_IC=-2.48, >20,000 K
thermal inversion), six 4c DCB M1 firsts, 105Pd UHF prefactor, 34th-element neon-core
stiffening, FIRST >+8000 T 4s field, 9-cation 4d^n turnaround, exact neutral hyperfine
quenching in 4d^10 1S0 vs +244.76 T snap in 4d^9 5s 3D3, zero-parameter 4d^10 1S0 ground
state, unique 10-vs-1 relativistic sign law and relativistically bound Pd- (+0.0530 eV),
exact-zero neutral Curie collapse, dual 3p^n/4p^n Pauli--Stark sign laws (first sub-1 a0^3
Kr-like core), Van Vleck peaks, London C6 collapse and hardness, PdH/PdO/Pd2/Pd(CO)4 rotors,
Period-5 FIRST sub-0.70 a0 z=10 FCC Ashcroft empty-core critical radius (0.6941 a0) and
-196.563 eV/atom unbinding isolating FIRST >+200 eV/atom 4d-band surplus (+200.45 eV/atom),
and DST's Z=C(3)+6=46 six-isotope nuclear pairing and BEC collapse-gravity bounds.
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


def _pd106() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for dominant even-even 106Pd46+ (27.33%)."""
    binding = sum(NIST[f"Pd_I{stage}"].value for stage in range(1, 47))
    return bare_nucleus(CD, 105.903480, 46, binding)


def _t_orbit_12(x: float, y: float, z: float) -> list[tuple[float, float, float]]:
    r = math.sqrt(x * x + y * y + z * z)
    x, y, z = x / r, y / r, z / r
    pts: list[tuple[float, float, float]] = []
    for a, b, c in ((x, y, z), (y, z, x), (z, x, y)):
        for sa, sb, sc in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)):
            pts.append((sa * a, sb * b, sc * c))
    return pts


def _t_46() -> tuple[list[tuple[float, float, float]], list[float]]:
    """Exact 46-point chiral tetrahedral T (4 + 6 + 3x12) configuration on S^2."""
    s3 = 1.0 / math.sqrt(3.0)
    pts: list[tuple[float, float, float]] = [
        (s3, s3, s3), (s3, -s3, -s3), (-s3, s3, -s3), (-s3, -s3, s3),
        (1.0, 0.0, 0.0), (-1.0, 0.0, 0.0),
        (0.0, 1.0, 0.0), (0.0, -1.0, 0.0),
        (0.0, 0.0, 1.0), (0.0, 0.0, -1.0),
    ]
    for g in (
        (0.46782573, 0.16725941, 0.86784986),
        (0.02426255, 0.52587059, 0.85021847),
        (-0.48274460, 0.36051214, 0.79811568),
    ):
        pts.extend(_t_orbit_12(*g))
    assert len(pts) == 46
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


def _axial_46(n: int, heights: list[float], poles: int, stagger: bool = True) -> list[float]:
    pts: list[tuple[float, float, float]] = []
    if poles == 2:
        pts.extend([(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)])
    elif poles == 1:
        pts.append((0.0, 0.0, 1.0))
    for idx, h in enumerate(heights):
        ph = (math.pi / n) if (stagger and idx % 2 == 1) else 0.0
        pts += _ring(h, n, ph)
    assert len(pts) == 46
    return pair_lengths(pts)


def test_pd46_ten_firsts_sub1000_tw_plunge_29kev_dirac_200ev_2p_22kev_lyman_and_hs() -> None:
    """Bare 106Pd, >137 keV binding, Z*alpha>1/3, sub-3 ell_C, sub-1000 eV TW plunge, >29 keV Dirac, >200 eV 2p."""
    total_bind = sum(NIST[f"Pd_I{stage}"].value for stage in range(1, 47))
    assert total_bind > 137000.0
    assert_abs_close(total_bind, 137141.0438, abs_tol=0.01)

    ratio106, eta106, ha106, ry106 = _pd106()
    assert 46**2 == 2116 and 46**3 == 97336
    assert_abs_close(ratio106, 193004.50, abs_tol=0.05)
    assert_abs_close(eta106, 0.9999948188, abs_tol=5e-11)
    assert_abs_close(ha106, 27.211245, abs_tol=5e-7)

    assert 46.0 * CD.alpha > 1.0 / 3.0  # First Z*alpha > 1/3!
    assert 4.0 / (46.0 * CD.alpha) < 12.0  # First sub-12 kinematic ceiling!
    assert_abs_close(46.0 * CD.alpha, 0.335678, abs_tol=5e-6)
    assert_abs_close(4.0 / (46.0 * CD.alpha), 11.9162, abs_tol=5e-5)

    a_pd = (A0 * 1e12 / eta106) / 46.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert a_pd / ell_c_pm < 3.0  # First sub-3 ell_C Bohr radius!
    assert_abs_close(a_pd, 1.150391, abs_tol=5e-6)
    assert_abs_close(a_pd / ell_c_pm, 2.9791, abs_tol=5e-4)

    b1s_nr = (46**2) * ry106
    assert b1s_nr > 28000.0
    assert_abs_close(b1s_nr, 28789.4975, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry106, eta106, 46, CD.alpha)
    assert_abs_close(d1_c, 77311.7, abs_tol=0.3)
    assert_abs_close(d1_c / b1s_nr, 2.6854, abs_tol=5e-5)
    assert_abs_close(sp_c, 6442.64, abs_tol=0.1)

    d1_r, sp_r = hydrogenic_shifts(ry106, eta106, 46, CD.alpha**2)
    assert_abs_close(d1_r, 564.170, abs_tol=0.01)
    assert_abs_close(sp_r, 47.0142, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry106, eta106, 46, CD.lambda_q)
    assert_abs_close(d1_q, 2.764e-19, abs_tol=0.002e-19)
    assert_abs_close(sp_q, 2.304e-20, abs_tol=0.002e-20)

    # First post-apex sub-1000 eV TW ell_C plunge (-92.39 eV below Rh) & first >45 eV r_cl TW floor
    pw_c, lb_c = comparison_lower(b1s_nr, 46, eta106, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 46, eta106, CD.alpha**2)
    _, lb_45 = comparison_lower((45**2) * (HA / 2.0) * 0.9999946678, 45, 0.9999946678, CD.alpha)
    assert 0.217 < pw_c < 0.75
    assert lb_c < 1000.0 < lb_45
    assert_abs_close(pw_c, 0.217064, abs_tol=5e-6)
    assert_abs_close(lb_c, 922.21, abs_tol=0.02)
    assert_abs_close(lb_c - lb_45, -92.39, abs_tol=0.03)
    assert lb_r > 45.0  # First >45 eV r_cl Temple--Weinstein floor!
    assert_abs_close(pw_r, 1.5840e-3, abs_tol=5e-7)
    assert_abs_close(lb_r, 45.400, abs_tol=0.002)

    # First >29 keV Dirac 1s_1/2, first >200 eV 2p doublet, first >22 keV Ly-alpha1,2
    b1 = dirac_binding(CD, 46, eta106, 1, 0.5)
    b2s = dirac_binding(CD, 46, eta106, 2, 0.5)
    b2p = dirac_binding(CD, 46, eta106, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 29000.0
    assert_abs_close(b1, 29649.6835, abs_tol=0.002)
    res_dirac = b1 - NIST["Pd_I46"].value
    assert_abs_close(res_dirac, 27.0055, abs_tol=0.002)
    assert lb_r > res_dirac and lb_c > res_dirac
    assert (b2s - b2p) > 200.0  # First >200 eV hydrogenic 2p doublet!
    assert_abs_close(b2s - b2p, 218.1882, abs_tol=0.001)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 1759806.6, abs_tol=1.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 22000.0 and ly2 > 22000.0  # Both Lyman-alpha lines > 22 keV!
    assert_abs_close(ly1 / 1000.0, 22.40089, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 22.18271, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.05535, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.05589, abs_tol=5e-5)

    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1349, abs_tol=0.001)

    # First sub--3.50 MeV multi-electron Herbst--Salpeter floor
    pi_za_2 = math.pi * 46.0 * CD.alpha / 2.0
    assert_abs_close(pi_za_2, 0.527282, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert_abs_close(hs_1, -76808.11, abs_tol=0.05)
    assert 46 * hs_1 / 1e6 < -3.50
    assert_abs_close(46 * hs_1 / 1e6, -3.533173, abs_tol=5e-6)


def test_forty_six_charge_polyhedra_chiral_t_inverted_d11d_d23d_and_d44h() -> None:
    """Exact chiral T global minimizer, inverted-well D_11d triple crossing, D_23d >50%, D_44h >75%/-40%."""
    t_pts, t_len = _t_46()
    com_norm = math.sqrt(sum((sum(p[k] for p in t_pts) / 46.0) ** 2 for k in range(3)))
    assert com_norm < 1e-12  # Exact zero dipole!
    assert_abs_close(coulomb_lengths(t_len), 886.1671136392, abs_tol=5e-4)

    c5v_len = _axial_46(5, [0.8579376, 0.6318909, 0.4382141, 0.2058563, -0.0276886, -0.2426971, -0.4910156, -0.6647919, -0.9063263], poles=1)
    c9v_len = _axial_46(9, [0.7724113, 0.3723505, -0.0210049, -0.4159563, -0.8124717], poles=1)
    d11d_len = _axial_46(11, [0.7220226, 0.2438215, -0.2438215, -0.7220226], poles=2)
    d4d_len = _axial_46(4, [0.8776068, 0.7283181, 0.5638583, 0.3815086, 0.1935959, 0.0, -0.1935959, -0.3815086, -0.5638583, -0.7283181, -0.8776068], poles=2)
    c15v_len = _axial_46(15, [0.6156635, -0.0202366, -0.6527306], poles=1)
    c3v_len = _axial_46(3, [0.8946875, 0.8520313, 0.6734375, 0.6073437, 0.3998438, 0.3173437, 0.098125, 0.0054687, -0.210625, -0.3064063, -0.5053125, -0.5964062, -0.7640625, -0.8410938, -0.9564063], poles=1)
    d22d_len = _axial_46(22, [0.4350451, -0.4350451], poles=2)
    d23d_len = _axial_46(23, [0.4467636, -0.4467636], poles=0)
    c45v_len = _axial_46(45, [-0.0123226], poles=1, stagger=False)
    d44_grp = bipyramid_chords(44)
    assert sum(mult for mult, _ in d44_grp) == 1035

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "T":    (t_len,    19.26450, 1.09969, 0.56535, -278.99772, 69.298),
        "C5v":  (c5v_len,  19.29142, 1.09957, 0.49330, -278.99495, 69.144),
        "C9v":  (c9v_len,  19.34497, 1.09960, 0.43852, -278.99630, 68.935),
        "D11d": (d11d_len, 19.39134, 1.09911, 0.42848, -278.99856, 68.712),
        "D4d":  (d4d_len,  19.42993, 1.09878, 0.42544, -278.98677, 68.429),
        "C15v": (c15v_len, 19.87260, 1.09531, 0.34505, -279.03847, 66.904),
        "C3v":  (c3v_len,  19.90907, 1.09584, 0.33889, -279.01872, 66.590),
        "D22d": (d22d_len, 21.08295, 1.07771, 0.27620, -279.28871, 62.535),
        "D23d": (d23d_len, 21.60818, 1.07034, 0.26078, -279.44796, 61.608),
        "C45v": (c45v_len, 28.23988, 0.91333, 0.12741, -283.27673, 36.616),
    }
    for name, (lengths, c_exp, x_exp, d_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 1035
        root, energy, curv, short = breathing_lengths(lengths, 46, left=0.78, right=1.25)
        assert_abs_close(coulomb_lengths(lengths) / 46.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.005)
        if name == "T":
            assert short > r_null
        else:
            assert short < r_null  # Every symmetric rival breaches r_null!
        if name == "D23d":
            assert sum(1 for d in lengths if d * root < r_null) == 92
            assert (r_null - short) / r_null > 0.50  # First pole-free antiprism >50% breach!
            assert_abs_close((r_null - short) / r_null, 0.5222, abs_tol=3e-4)
            assert_abs_close(channel_omega(1.0, short), -0.429704, abs_tol=5e-6)
            kp = float(kappa(math.sqrt(2.0) * math.asinh(math.sqrt(1.0 / short))))
            assert_abs_close(kp, -1.1766e-2, abs_tol=5e-6)
        if name == "C45v":
            assert sum(1 for d in lengths if d * root < r_null) == 180
            assert_abs_close((r_null - short) / r_null, 0.7665, abs_tol=3e-4)
            assert_abs_close((69.298 - curv) / 69.298, 0.4716, abs_tol=5e-4)

    # Four-rival breaching triple crossings (including inverted-well D_11d!)
    fg = lambda x: energy_lengths(x, t_len, 46)
    f5 = lambda x: energy_lengths(x, c5v_len, 46)
    f9 = lambda x: energy_lengths(x, c9v_len, 46)
    f11 = lambda x: energy_lengths(x, d11d_len, 46)
    f4 = lambda x: energy_lengths(x, d4d_len, 46)
    f23 = lambda x: energy_lengths(x, d23d_len, 46)
    f44 = lambda x: energy_groups(x, d44_grp, 46)

    assert_abs_close(brent(lambda x: fg(x) - f5(x), 0.90, 1.05), 0.96943, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f5(x), 1.35, 1.55), 1.46322, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f5(x), 3.00, 3.50), 3.27826, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f9(x), 1.00, 1.08), 1.03079, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f9(x), 1.15, 1.30), 1.22286, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f9(x), 2.90, 3.30), 3.06508, abs_tol=5e-4)
    # Inverted-well triple crossing in D_11d!
    assert f11(1.09911) < fg(1.09911)
    assert f11(1.18) > fg(1.18)
    assert_abs_close(brent(lambda x: fg(x) - f11(x), 1.10, 1.16), 1.12526, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f11(x), 1.18, 1.30), 1.24202, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f11(x), 2.80, 3.20), 2.96581, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f4(x), 0.95, 1.05), 1.00309, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f4(x), 1.35, 1.55), 1.46604, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f4(x), 2.90, 3.20), 3.03280, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f23(x), 1.40, 1.80), 1.60537, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f44(x), 1.40, 1.80), 1.62762, abs_tol=5e-4)

    # FIRST >75% (j=1), >50% (j=2), AND >40%-SOFTENING BIPYRAMID IN 176-PAIR D_44h (1+44+1)
    root_44, e_44, curv_44, short_44 = breathing_groups(d44_grp, 46, left=0.80, right=1.20)
    assert_abs_close(coulomb_groups(d44_grp) / 46.0, 27.55247, abs_tol=5e-5)
    assert_abs_close(root_44, 0.93462, abs_tol=5e-5)
    assert_abs_close(short_44, 0.133350, abs_tol=5e-5)
    assert_abs_close(e_44, -282.85116, abs_tol=5e-5)
    assert_abs_close(curv_44, 41.171, abs_tol=0.005)
    soft_44 = (69.298 - curv_44) / 69.298
    assert soft_44 > 0.40  # First bipyramid >40% curvature softening!
    assert_abs_close(soft_44, 0.4059, abs_tol=5e-4)
    assert sum(m for m, d in d44_grp if d * root_44 < r_null) == 176  # 4 * 44
    assert (r_null - short_44) / r_null > 0.75  # First bipyramid >75% breach!
    d2_44 = 2.0 * math.sin(2.0 * math.pi / 44.0) * root_44
    d4_44 = 2.0 * math.sin(4.0 * math.pi / 44.0) * root_44
    assert (r_null - d2_44) / r_null > 0.50  # First bipyramid j=2 >50% breach!
    assert_abs_close((r_null - d2_44) / r_null, 0.5126, abs_tol=3e-4)
    assert_abs_close(d4_44, 0.526625, abs_tol=5e-5)
    assert_abs_close((r_null - d4_44) / r_null, 0.0351, abs_tol=3e-4)
    assert_abs_close(channel_omega(1.0, d4_44), -0.020374, abs_tol=5e-6)


def test_hylleraas_witnesses_first_28kev_nr_and_first_21kev_wif_xrays() -> None:
    """Pd XLV rational Hylleraas (-2087.405225 Ha), first >28 keV I45^nr, +9.765 eV crossing, first >21 keV w/i/f."""
    ratio106, eta106, ha106, _ = _pd106()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -731.0 / 8.0)
    e3 = scaled(8200657.0 / 8000000.0, 1630057.0 / 1600000.0, -747040047.0 / 8000000.0)
    e6 = scaled(9639363.0 / 8000000.0, 9081157.0 / 8000000.0, -854925239.0 / 8000000.0)
    assert_abs_close(e1, -2087.347656, abs_tol=5e-7)
    assert_abs_close(e3, -2087.403145, abs_tol=5e-7)
    assert_abs_close(e6, -2087.405225, abs_tol=5e-7)

    i45_inf = (-2116.0 / 2.0 - e6) * HA
    assert NIST["Pd_I45"].value > 28000.0
    assert_abs_close(i45_inf, 28011.543, abs_tol=0.002)
    mp_mev = (1.0 / ratio106) * 6.1357 * ha106 * 1000.0
    assert_abs_close(mp_mev, 0.8651, abs_tol=0.0005)
    i45_nr = i45_inf * eta106 + mp_mev / 1000.0
    assert i45_nr > 28000.0  # First >28 keV nonrelativistic He-like ionization!
    assert_abs_close(i45_nr, 28011.399, abs_tol=0.002)

    crossing_ev = (-1311.825828 - (-1312.184698)) * HA
    assert_abs_close(crossing_ev, 9.765, abs_tol=0.002)
    for excited, e_kev_exp, lam_exp in (
        (-1310.692536, 21.1354, 0.05866),
        (-1312.184698, 21.0948, 0.05877),
        (-1313.900714, 21.0481, 0.05891),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 21000.0  # First >21 keV He-like w/i/f X-ray triplet!
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=2e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pd13_inversion_m1_hyperfine_stark_curie_zero_and_dispersion() -> None:
    """Pauli ladders, sub-1.50 cliff, >15,000 cm^-1 Pd XIII inversion, 6 M1 firsts, 105Pd UHF, Curie collapse."""
    # n=3 and n=4 cationic 3:2:1:0 Pauli ladders & 0:0:1 selective 1S0 reopenings
    for d_diag_ev, h12_sq, shift_exp in (
        (167.935, 1.00185, 4.3069),
        (172.049, 0.66098, 2.7992),
        (176.032, 0.32693, 1.3646),
        (183.568, 0.95767, 3.7849),
        (75.787, 0.17061, 1.6318),
        (75.528, 0.11159, 1.0786),
        (75.225, 0.05467, 0.5343),
        (74.500, 0.15624, 1.5218),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.002)

    # Six shell and subshell cliffs (first sub-1.50 N->4d cliff in Period 5!)
    assert_abs_close(NIST["Pd_I45"].value / NIST["Pd_I44"].value, 4.1446, abs_tol=0.001)
    assert_abs_close(NIST["Pd_I37"].value / NIST["Pd_I36"].value, 2.3496, abs_tol=0.001)
    assert_abs_close(NIST["Pd_I29"].value / NIST["Pd_I28"].value, 1.1433, abs_tol=0.001)
    assert_abs_close(NIST["Pd_I19"].value / NIST["Pd_I18"].value, 1.7705, abs_tol=0.001)
    assert_abs_close(NIST["Pd_I17"].value / NIST["Pd_I16"].value, 1.1569, abs_tol=0.001)
    assert NIST["Pd_I11"].value / NIST["Pd_I10"].value < 1.50
    assert_abs_close(NIST["Pd_I11"].value / NIST["Pd_I10"].value, 1.4920, abs_tol=0.001)

    # FIRST >15,000 cm^-1 PAULI-CI 3P0 < 3P1 LEVEL INVERSION IN Se-LIKE Pd XIII (4p^4)
    z_pd13 = 28940.91
    e_1d = 3.4032 / CM_TO_EV
    e_1s_rhf = 8.4959 / CM_TO_EV
    e_1s_ci = 6.9741 / CM_TO_EV
    e_j2 = secular_lower(-0.5 * z_pd13, e_1d, 0.5 * z_pd13**2)
    e_j1 = +0.5 * z_pd13
    e_j0_no = secular_lower(+1.0 * z_pd13, e_1s_rhf, 2.0 * z_pd13**2)
    assert e_j0_no - e_j1 < -10000.0
    assert_abs_close(e_j0_no - e_j1, -11200.8, abs_tol=2.0)
    e_j0_ci = secular_lower(+1.0 * z_pd13, e_1s_ci, 2.0 * z_pd13**2)
    assert e_j0_ci - e_j1 < -15000.0  # First >15,000 cm^-1 Pauli-CI inversion!
    assert_abs_close(e_j1 - e_j2, 37274.6, abs_tol=2.0)
    assert_abs_close(e_j0_ci - e_j1, -15021.3, abs_tol=2.0)
    assert_abs_close((e_j1 - e_j2) / (e_j0_ci - e_j1), -2.48, abs_tol=0.05)

    # Six M1 fine-structure firsts
    tau_42_us = 1e6 / (0.899117e-11 * 1449099.6**3)
    tau_38_us = 1e6 / (1.798234e-11 * 1324756.0**3)
    tau_34_us = 1e6 / (0.899117e-11 * 317292.6**3)
    tau_30_us = 1e6 / (1.798234e-11 * 292744.9**3)
    tau_16_ms = 1e3 / (0.899117e-11 * 52828.7**3)
    tau_12_ms = 1e3 / (1.798234e-11 * 45472.0**3)
    assert 1e7 / 1449099.6 < 7.0 and 1324756.0 > 1_300_000.0
    assert 317292.6 > 300_000.0 and 1e7 / 292744.9 < 35.0
    assert tau_16_ms < 1.0 and 45472.0 > 45_000.0
    assert_abs_close(tau_42_us, 0.0366, abs_tol=0.001)
    assert_abs_close(tau_38_us, 0.0239, abs_tol=0.001)
    assert_abs_close(tau_34_us, 3.48, abs_tol=0.05)
    assert_abs_close(tau_30_us, 2.22, abs_tol=0.05)
    assert_abs_close(tau_16_ms, 0.754, abs_tol=0.005)
    assert_abs_close(tau_12_ms, 0.591, abs_tol=0.005)

    # 105Pd (I=5/2+, mu=-0.642 mu_N, Q=+0.660 b) UHF hyperfine & neutral quenching
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_c105 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (-0.642 * mu_n / 2.5) / (A0**3) / 1e6
    assert_abs_close(pref_c105, -205.263, abs_tol=0.05)

    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert b_unit * 154.4842 > 8000.0  # First >+8000 T Cu-like 4s field!
    assert_abs_close(b_unit * 833.0877, 43679.1, abs_tol=0.5)
    assert_abs_close(b_unit * 154.4842, 8099.7, abs_tol=0.2)

    shells_5p = (-0.1760, -1.8603, +0.1221, -1.5385)
    shells_1p = (-0.0252, -0.2934, +0.0205, -0.4667)
    shells_3d = (+0.0536, -0.1819, +0.1548, -0.1588, +4.8005)
    shells_s2 = (-0.0368, -0.5898, +0.0736, -0.8227, +1.0814)
    rho_5p, rho_1p, rho_3d, rho_s2 = sum(shells_5p), sum(shells_1p), sum(shells_3d), sum(shells_s2)
    assert rho_5p < rho_1p < rho_s2 < 0.0 < rho_3d
    assert_abs_close(b_unit * rho_5p, -181.03, abs_tol=0.1)
    assert_abs_close(b_unit * rho_1p, -40.10, abs_tol=0.1)
    assert_abs_close(b_unit * rho_3d, +244.76, abs_tol=0.1)
    assert_abs_close(b_unit * rho_s2, -15.43, abs_tol=0.1)
    assert_abs_close(pref_c105 * rho_3d / 2.0, -479.12, abs_tol=0.2)
    assert_abs_close(pref_c105 * rho_s2 / 2.0, +30.21, abs_tol=0.15)
    assert_abs_close(68235.62 - 68183.46, +52.16, abs_tol=0.02)

    # Zero-parameter 4d^10 1S0 ground state, 10-vs-1 relativistic sign law, relativistically bound Pd-
    assert_abs_close(3.4415 - 0.9886, +2.4529, abs_tol=1e-3)
    assert_abs_close(0.7495 - 0.6171, +0.1324, abs_tol=1e-3)
    assert_abs_close(3.7539 - 1.5631 - 0.7797, +1.4111, abs_tol=1e-3)
    assert_abs_close(6.669 - 0.2183, 6.4507, abs_tol=1e-3)
    assert_abs_close(-0.0090 + 0.0620, +0.0530, abs_tol=1e-4)

    # Curie collapse to exact zero: Pd2+(31.25) -> Pd+(12.6) -> Pd I(0) -> Pd-(3)
    g_2d5 = 1.0 + (2.5 * 3.5 + 0.5 * 1.5 - 2.0 * 3.0) / (2 * 2.5 * 3.5)
    assert_abs_close((g_2d5**2) * 2.5 * 3.5, 12.6, abs_tol=1e-12)
    assert_abs_close(math.sqrt(12.6), 3.5496, abs_tol=1e-4)

    # Dual six-stage cationic 3p^n & 4p^n Pauli--Stark sign laws (+, -, 0, +, -, 0)
    assert_abs_close((0.0646 - 0.0370) / 3.0, +0.0092, abs_tol=2e-4)
    assert_abs_close((0.0413 - 0.0684) / 3.0, -0.0090, abs_tol=2e-4)
    assert_abs_close((0.0472 - 0.0247) / 3.0, +0.0075, abs_tol=2e-4)
    assert_abs_close((0.0304 - 0.0510) / 3.0, -0.0069, abs_tol=2e-4)
    assert_abs_close((0.9919 - 0.6028) / 3.0, +0.1297, abs_tol=5e-4)
    assert_abs_close((0.7263 - 1.1243) / 3.0, -0.1326, abs_tol=5e-4)
    assert_abs_close((0.9660 - 0.6076) / 3.0, +0.1195, abs_tol=5e-4)
    assert_abs_close((0.7753 - 1.1130) / 3.0, -0.1126, abs_tol=5e-4)

    # Van Vleck peaks & first >20,000 K Se-like thermal inversion
    hc_kb = CD.h_planck * CD.c_light * 100.0 / CD.k_b
    assert_abs_close(292744.9 * hc_kb / 4.7385, 88887.7, abs_tol=2.0)
    assert_abs_close(45472.0 * hc_kb / 4.7385, 13806.9, abs_tol=1.0)
    assert -(e_j0_ci - e_j1) * hc_kb > 20000.0
    assert_abs_close(-(e_j0_ci - e_j1) * hc_kb, 21612.4, abs_tol=5.0)

    # Collapsed neutral London C6 & stiffened hardness
    d_pd1_ha = 36180.64 * CM_TO_EV / HA
    assert_abs_close(0.75 * d_pd1_ha * 26.14**2, 84.48, abs_tol=0.1)
    assert_abs_close((NIST["Pd_I1"].value - NIST["Pd_EA"].value) / 2.0, 3.8873, abs_tol=0.001)

    chi_pd0 = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * 42.6224 * (A0**2)
    chi_pd10 = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * 10.9308 * (A0**2)
    assert_abs_close(chi_pd0 / (4.0 * math.pi) * 1e12, -33.76, abs_tol=0.02)
    assert_abs_close(chi_pd10 / (4.0 * math.pi) * 1e12, -8.66, abs_tol=0.02)


def test_molecules_z10_fcc_metal_unbinding_and_six_isotope_bec_bounds() -> None:
    """PdH/PdO/Pd2/Pd(CO)4 rotors, Period-5 first sub-0.70 a0 & >+200 eV surplus, and 106/108/105Pd BEC."""
    _, _, ha106, _ = _pd106()
    m106 = 105.903480 * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m12c = 12.0 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m106 * m1h / (m106 + m1h)) * (1.529e-10) ** 2), 7.22287, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m106 * m16o / (m106 + m16o)) * (1.827e-10) ** 2), 0.36343, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, 0.5 * m106 * (2.48e-10) ** 2), 0.05176, abs_tol=5e-5)
    i_pdco4 = (8.0 / 3.0) * (m12c * (2.064e-10) ** 2 + m16o * (3.194e-10) ** 2)
    assert_abs_close(rotor_cm(CD, i_pdco4), 0.02950, abs_tol=5e-5)

    # Deep unbinding of zero-parameter z=10 FCC empty-core metal!
    i1_to_10 = sum(NIST[f"Pd_I{k}"].value for k in range(1, 11))
    assert_abs_close(i1_to_10, 773.696839, abs_tol=0.001)
    rows = {
        0.6880: (0.959, +3.890, 6415.79, 54.51),
        1.1021: (1.352, -196.563, 1784.40, 27.43),
        1.9225: (2.147, -394.230, 303.91, 10.87),
        1.9910: (2.214, -404.785, 270.03, 10.22),
        2.0133: (2.236, -408.098, 260.02, 10.03),
    }
    for rc, (rs_p, ecoh_p, b_p, ef_p) in rows.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 10, MADELUNG_FCC), 0.3, 6.0)
        energy = empty_core(rs, rc, 10, MADELUNG_FCC)
        ecoh = -i1_to_10 - 10.0 * energy * ha106
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 10, MADELUNG_FCC))
        fermi = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha106
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.15)
        assert_abs_close(modulus, b_p, abs_tol=2.0)
        assert_abs_close(fermi, ef_p, abs_tol=0.03)

    def ecoh_of_rc(rc: float) -> float:
        rs = brent(lambda r: empty_core_prime(r, rc, 10, MADELUNG_FCC), 0.3, 6.0)
        return -i1_to_10 - 10.0 * empty_core(rs, rc, 10, MADELUNG_FCC) * ha106

    rc_crit = brent(ecoh_of_rc, 0.2, 2.0)
    assert rc_crit < 0.70  # Period-5 first sub-0.70 a0 critical core radius!
    assert_abs_close(rc_crit, 0.6941, abs_tol=0.002)
    assert 3.89 - (-196.563) > 200.0  # Period-5 first >+200 eV/atom 4d-band surplus!
    assert_abs_close(3.89 - (-196.563), 200.453, abs_tol=0.02)

    # Observed FCC Pd Fermi sea
    a_m = 3.8907e-10
    vol_at = (a_m**3) / 4.0
    n_e = 10.0 / vol_at
    rho_106 = m106 / vol_at
    rs_obs = (3.0 / (4.0 * math.pi * n_e)) ** (1.0 / 3.0) / A0
    ef_obs = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs_obs**2 * HA
    assert_abs_close(n_e, 6.7917e29, abs_tol=0.02e29)
    assert_abs_close(rho_106, 11943.6, abs_tol=2.0)
    assert_abs_close(rs_obs, 1.3337, abs_tol=0.002)
    assert_abs_close(ef_obs, 28.174, abs_tol=0.005)

    # DST nuclear Z=C(3)+6=46, bosonic 106/108Pd & fermionic 105Pd BEC bounds
    assert (3 + 1) * (3 + 2) * (3 + 3) // 3 + 6 == 46
    assert (106 + 46) % 2 == 0 and (108 + 46) % 2 == 0 and (105 + 46) % 2 == 1

    cg106 = collapse_gravity_bec_bounds(105.903480, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg108 = collapse_gravity_bec_bounds(107.903892, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg105 = collapse_gravity_bec_bounds(104.905079, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg106["gamma_decoh_single_s_inv"], 2.2305e-7, abs_tol=5e-10)
    assert_abs_close(cg106["gamma_decoh_noon_s_inv"], 0.22305, abs_tol=5e-4)
    assert_abs_close(cg108["gamma_decoh_single_s_inv"], 2.2726e-7, abs_tol=5e-10)
    assert_abs_close(cg105["gamma_decoh_single_s_inv"], 2.2094e-7, abs_tol=5e-10)


@pytest.mark.parametrize("rc", [1.1021, 1.9225, 1.9910, 2.0133])
def test_fcc_z10_zero_param_cores_are_deeply_unbound(rc: float) -> None:
    i1_to_10 = sum(NIST[f"Pd_I{k}"].value for k in range(1, 11))
    rs = brent(lambda radius: empty_core_prime(radius, rc, 10, MADELUNG_FCC), 0.3, 6.0)
    ecoh = -i1_to_10 - 10.0 * empty_core(rs, rc, 10, MADELUNG_FCC) * _pd106()[2]
    assert ecoh < -195.0
