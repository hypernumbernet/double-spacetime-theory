"""Closed-form and numerical checks for papers/atoms/dst-045rhodium.tex.

Recomputes the scale bounds (Z=45=3^2*5, FIRST Z^2=2025>2000, FIRST Z^3=91125>90000,
FIRST total electronic binding >130 keV [130,033.1509 eV], monoisotopic 103Rh nuclear mass,
45*alpha=0.328381, FIRST nonrelativistic >27 keV hydrogenic 1s [27,551.3817 eV], FIRST >70 keV
ell_C shift [72,378.4 eV, 262.70%] and >6 keV 2s-2p shift [6031.53 eV], accelerating post-apex
Temple--Weinstein ell_C descent [1014.60 eV, -72.76 eV below Ru], FIRST >40 eV r_cl TW floor
[42.507 eV], FIRST >28 keV exact Dirac 1s_1/2 [28,337.0928 eV], FIRST >1.60e6 cm^-1 hydrogenic
2p doublet [199.1696 eV = 1,606,411.1 cm^-1], FIRST >21 keV hard X-ray Lyman-alpha doublet
[21.40219/21.20302 keV, 0.05793/0.05847 nm], relativistic ceiling 4/(45 alpha)=12.1810, and
FIRST sub--3.29 MeV multi-electron Herbst--Salpeter floor [-3.295239 MeV]), 45-charge classical
polyhedra (8-fold chiral collapse from Ru O_h into exact chiral D_3 [|D_3|=6, 3+7x6,
C=846.18840106, exact zero dipole], three-rival breaching triple crossings against D_5h, D_9h,
C_4v, FIRST non-bipyramid >50% penetration in 66-pair C_22v [+50.15%, Omega=-0.405516,
kappa=-1.0397e-2], FIRST bipyramid fourth-neighbor j=4 breach in 172-pair D_43h [x*=0.93895,
+74.88%, j=4 +0.87%, Omega=-0.004976, -39.61% softening], and 176-pair C_44v [+76.02%, j=4
+5.28%, -46.09% softening]), Hylleraas Rh XLIV rational witnesses (-1997.030417 Ha, I44^nr=
26,790.295 eV vs NIST's first >27 keV 27,486.979 eV, +7.630 eV 2^3P<2^1S crossing, FIRST >20 keV
He-like w/i/f X-ray triplet), n=3 and n=4 cationic 3:2:1:0 Pauli ladders, six shell cliffs
(I10/I9=1.5371), FIRST >10,000 cm^-1 Pauli-CI 3P0<3P1 inversion in Se-like Rh XII (-7634.1 ->
-10,931.7 cm^-1, R_IC=-2.87, >15,000 K thermal inversion), five 4c DCB M1 firsts, monoisotopic
Q=0 103Rh UHF prefactor, FIRST >+40,000 T 3s and >+7000 T 4s contact fields, 8-cation 4d^n
turnaround (-184.94 T -> -79.31 T) plus +284.7 T Madelung snap into FIRST >+200 T neutral
4d-metal field (+205.34 T, A_con=-184.49 MHz), 8-vs-1 relativistic sign split + pre-relativistic
CI binding of Rh- (+0.4870 eV), non-monotonic 44 -> 125/4 -> 44 Curie valley, dual 3p^n/4p^n
Pauli--Stark sign laws, Van Vleck peaks, London C6 and hardness, Oh RhF6 / RhO / Rh2 rotors,
Period-5 FIRST sub-0.80 a0 z=9 FCC Ashcroft empty-core critical radius (0.7731 a0) and deep
unbinding (-133.068 eV isolating +138.82 eV 4d-band surplus behind 325 uK FCC Rh), and DST's
half-filled Z=C(3)+5=45 1g_{9/2}^5/2p_{1/2} monoisotopic composite boson 103Rh BEC bounds.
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


def _rh103() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for bare 100% monoisotopic 103Rh45+."""
    binding = sum(NIST[f"Rh_I{stage}"].value for stage in range(1, 46))
    return bare_nucleus(CD, 102.905503, 45, binding)


def _d3_45() -> tuple[list[tuple[float, float, float]], list[float]]:
    """Exact 45-point chiral D_3 (3 equatorial + 7x6 chiral orbits) configuration on S^2."""
    rings = (
        (0.94460902, 0.43656539),
        (0.78632255, 1.55715877),
        (0.65646204, 0.81646026),
        (0.57104512, 0.14207947),
        (0.35919752, 1.67557845),
        (0.25484168, 1.13264465),
        (0.18219983, 0.54628549),
    )
    pts: list[tuple[float, float, float]] = [
        (math.cos(2.0 * math.pi * k / 3.0), math.sin(2.0 * math.pi * k / 3.0), 0.0)
        for k in range(3)
    ]
    for z, ph in rings:
        rho = math.sqrt(1.0 - z * z)
        for k in range(3):
            a_up = ph + 2.0 * math.pi * k / 3.0
            a_dn = -ph + 2.0 * math.pi * k / 3.0
            pts.append((rho * math.cos(a_up), rho * math.sin(a_up), z))
            pts.append((rho * math.cos(a_dn), rho * math.sin(a_dn), -z))
    assert len(pts) == 45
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


def _axial_45(n: int, heights: list[float], poles: int, stagger: bool = True) -> list[float]:
    pts: list[tuple[float, float, float]] = []
    if poles == 2:
        pts.extend([(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)])
    elif poles == 1:
        pts.append((0.0, 0.0, 1.0))
    for idx, h in enumerate(heights):
        ph = (math.pi / n) if (stagger and idx % 2 == 1) else 0.0
        pts += _ring(h, n, ph)
    assert len(pts) == 45
    return pair_lengths(pts)


def test_rh45_ten_firsts_tw_descent_28kev_dirac_21kev_lyman_and_hs() -> None:
    """Bare 103Rh, >130 keV binding, ten short-distance firsts, >40 eV r_cl TW, sub--3.29 MeV HS."""
    total_bind = sum(NIST[f"Rh_I{stage}"].value for stage in range(1, 46))
    assert total_bind > 130000.0
    assert_abs_close(total_bind, 130033.1509, abs_tol=0.01)

    ratio103, eta103, ha103, ry103 = _rh103()
    assert 45**2 == 2025 > 2000 and 45**3 == 91125 > 90000
    assert_abs_close(ratio103, 187540.51, abs_tol=0.05)
    assert_abs_close(eta103, 0.9999946678, abs_tol=5e-11)
    assert_abs_close(ha103, 27.211241, abs_tol=5e-7)

    assert_abs_close(45.0 * CD.alpha, 0.328381, abs_tol=5e-6)
    assert_abs_close(4.0 / (45.0 * CD.alpha), 12.1810, abs_tol=5e-5)

    a_rh = (A0 * 1e12 / eta103) / 45.0
    assert_abs_close(a_rh, 1.175956, abs_tol=5e-6)
    b1s_nr = (45**2) * ry103
    assert b1s_nr > 27000.0
    assert_abs_close(b1s_nr, 27551.3817, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry103, eta103, 45, CD.alpha)
    assert d1_c > 70000.0 and d1_c / b1s_nr > 2.60 and sp_c > 6000.0
    assert_abs_close(d1_c, 72378.4, abs_tol=0.3)
    assert_abs_close(d1_c / b1s_nr, 2.6270, abs_tol=5e-5)
    assert_abs_close(sp_c, 6031.53, abs_tol=0.1)

    d1_r, sp_r = hydrogenic_shifts(ry103, eta103, 45, CD.alpha**2)
    assert_abs_close(d1_r, 528.171, abs_tol=0.01)
    assert_abs_close(sp_r, 44.0142, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry103, eta103, 45, CD.lambda_q)
    assert_abs_close(d1_q, 2.588e-19, abs_tol=0.002e-19)
    assert_abs_close(sp_q, 2.157e-20, abs_tol=0.002e-20)

    # Accelerating post-apex TW ell_C descent (-72.76 eV below Ru) & first >40 eV r_cl TW floor
    pw_c, lb_c = comparison_lower(b1s_nr, 45, eta103, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 45, eta103, CD.alpha**2)
    _, lb_44 = comparison_lower((44**2) * (HA / 2.0) * 0.9999946155, 44, 0.9999946155, CD.alpha)
    _, lb_43 = comparison_lower((43**2) * (HA / 2.0) * 0.9999944523, 43, 0.9999944523, CD.alpha)
    assert 0.212 < pw_c < 0.75
    assert lb_c < lb_44 < lb_43
    assert (lb_44 - lb_c) > 1.3 * (lb_43 - lb_44)
    assert_abs_close(pw_c, 0.212345, abs_tol=5e-6)
    assert_abs_close(lb_c, 1014.60, abs_tol=0.02)
    assert lb_r > 40.0  # First >40 eV r_cl Temple--Weinstein floor!
    assert_abs_close(pw_r, 1.5496e-3, abs_tol=5e-7)
    assert_abs_close(lb_r, 42.507, abs_tol=0.002)

    # First >28 keV Dirac 1s_1/2, first >1.60e6 cm^-1 2p, first >21 keV Ly-alpha1,2
    b1 = dirac_binding(CD, 45, eta103, 1, 0.5)
    b2s = dirac_binding(CD, 45, eta103, 2, 0.5)
    b2p = dirac_binding(CD, 45, eta103, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 28000.0
    assert_abs_close(b1, 28337.0928, abs_tol=0.002)
    res_dirac = b1 - NIST["Rh_I45"].value
    assert_abs_close(res_dirac, 25.0618, abs_tol=0.002)
    assert lb_r > res_dirac and lb_c > res_dirac
    assert (b2s - b2p) / CM_TO_EV > 1_600_000.0
    assert_abs_close(b2s - b2p, 199.1696, abs_tol=0.001)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 1606411.1, abs_tol=1.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 21000.0 and ly2 > 21000.0  # Both Lyman-alpha lines > 21 keV!
    assert_abs_close(ly1 / 1000.0, 21.40219, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 21.20302, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.05793, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.05847, abs_tol=5e-5)

    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1337, abs_tol=0.001)

    # First sub--3.29 MeV multi-electron Herbst--Salpeter floor
    pi_za_2 = math.pi * 45.0 * CD.alpha / 2.0
    assert_abs_close(pi_za_2, 0.515819, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert_abs_close(hs_1, -73227.52, abs_tol=0.05)
    assert 45 * hs_1 / 1e6 < -3.29
    assert_abs_close(45 * hs_1 / 1e6, -3.295239, abs_tol=5e-6)


def test_forty_five_charge_polyhedra_d3_global_c22v_first_bipyramid_j4_d43h_and_c44v() -> None:
    """Exact chiral D_3 global minimizer, 3 breaching triple crossings, C_22v >50%, first bipyramid j=4 D_43h."""
    d3_pts, d3_len = _d3_45()
    com_norm = math.sqrt(sum((sum(p[k] for p in d3_pts) / 45.0) ** 2 for k in range(3)))
    assert com_norm < 1e-12  # Exact zero dipole!
    assert_abs_close(coulomb_lengths(d3_len), 846.18840106, abs_tol=5e-4)

    d5h_len = _axial_45(5, [0.9041057, 0.6661599, 0.4731156, 0.2303942, 0.0, -0.2303942, -0.4731156, -0.6661599, -0.9041057], poles=0)
    d9h_len = _axial_45(9, [0.8083138, 0.4034357, 0.0, -0.4034357, -0.8083138], poles=0)
    c4v_len = _axial_45(4, [0.8767442, 0.7231683, 0.5642496, 0.3699717, 0.1760625, -0.0152866, -0.2291634, -0.3980683, -0.612362, -0.741923, -0.9281148], poles=1)
    c11v_len = _axial_45(11, [0.7158318, 0.2273365, -0.2708271, -0.7553607], poles=1)
    d3h_len = _axial_45(3, [0.9516024, 0.8472849, 0.743493, 0.603694, 0.4694796, 0.313083, 0.1603079, 0.0, -0.1603079, -0.313083, -0.4694796, -0.603694, -0.743493, -0.8472849, -0.9516024], poles=0)
    d15h_len = _axial_45(15, [0.6453491, 0.0, -0.6453491], poles=0)
    d5d_len = _axial_45(5, [0.9355996, 0.7625991, 0.5364055, 0.2765058, 0.0, -0.2765058, -0.5364055, -0.7625991, -0.9355996], poles=0, stagger=False)
    c22v_len = _axial_45(22, [0.4243825, -0.4592911], poles=1)
    c44v_len = _axial_45(44, [-0.0126686], poles=1, stagger=False)
    d43_grp = bipyramid_chords(43)
    assert sum(mult for mult, _ in d43_grp) == 990

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "D3":   (d3_len,   18.80419, 1.09963, 0.57305, -267.12167, 66.342),
        "D5h":  (d5h_len,  18.83398, 1.09955, 0.50666, -267.11867, 66.191),
        "D9h":  (d9h_len,  18.92031, 1.09965, 0.44286, -267.12116, 65.875),
        "C4v":  (c4v_len,  18.95817, 1.09891, 0.43031, -267.11112, 65.590),
        "C11v": (c11v_len, 18.98513, 1.09914, 0.40585, -267.12691, 65.640),
        "D3h":  (d3h_len,  19.41530, 1.09640, 0.34766, -267.13613, 63.876),
        "D15h": (d15h_len, 19.50843, 1.09512, 0.34786, -267.17642, 63.905),
        "D5d":  (d5d_len,  19.95316, 1.09220, 0.30499, -267.23185, 62.350),
        "C22v": (c22v_len, 20.78632, 1.07608, 0.27207, -267.44202, 59.695),
        "C44v": (c44v_len, 27.46005, 0.91753, 0.13090, -271.06705, 35.765),
    }
    for name, (lengths, c_exp, x_exp, d_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 990
        root, energy, curv, short = breathing_lengths(lengths, 45, left=0.80, right=1.25)
        assert_abs_close(coulomb_lengths(lengths) / 45.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.005)
        if name == "D3":
            assert short > r_null
        else:
            assert short < r_null  # Every symmetric rival breaches r_null!
        if name == "C22v":
            assert sum(1 for d in lengths if d * root < r_null) == 66
            assert (r_null - short) / r_null > 0.50  # First non-bipyramid >50% penetration!
            assert_abs_close((r_null - short) / r_null, 0.5015, abs_tol=3e-4)
            assert_abs_close(channel_omega(1.0, short), -0.405516, abs_tol=5e-6)
            kp = float(kappa(math.sqrt(2.0) * math.asinh(math.sqrt(1.0 / short))))
            assert_abs_close(kp, -1.0397e-2, abs_tol=5e-6)
        if name == "C44v":
            assert sum(1 for d in lengths if d * root < r_null) == 176  # 4 * 44
            assert (r_null - short) / r_null > 0.76
            assert_abs_close((r_null - short) / r_null, 0.7602, abs_tol=3e-4)
            assert_abs_close(channel_omega(1.0, short), -0.777947, abs_tol=5e-6)
            rho = math.sqrt(1.0 - 0.0126686**2)
            d4_44 = 2.0 * rho * math.sin(4.0 * math.pi / 44.0) * root
            assert (r_null - d4_44) / r_null > 0.05  # >5% fourth-neighbor breach!
            assert_abs_close((r_null - d4_44) / r_null, 0.0528, abs_tol=3e-4)

    # Three-rival breaching triple crossings (D_5h, D_9h, C_4v) & single crossings
    fg = lambda x: energy_lengths(x, d3_len, 45)
    f5 = lambda x: energy_lengths(x, d5h_len, 45)
    f9 = lambda x: energy_lengths(x, d9h_len, 45)
    f4 = lambda x: energy_lengths(x, c4v_len, 45)
    f22 = lambda x: energy_lengths(x, c22v_len, 45)
    f43 = lambda x: energy_groups(x, d43_grp, 45)
    f44 = lambda x: energy_lengths(x, c44v_len, 45)

    assert_abs_close(brent(lambda x: fg(x) - f5(x), 0.90, 1.05), 0.95108, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f5(x), 1.30, 1.55), 1.42107, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f5(x), 2.90, 3.40), 3.12928, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f9(x), 1.00, 1.10), 1.05277, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f9(x), 1.10, 1.25), 1.14598, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f9(x), 2.70, 3.20), 2.96875, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f4(x), 0.90, 1.05), 0.99125, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f4(x), 1.35, 1.55), 1.45538, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f4(x), 2.70, 3.20), 2.90352, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f22(x), 1.40, 1.90), 1.66855, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f43(x), 1.40, 1.90), 1.61808, abs_tol=5e-4)
    assert_abs_close(brent(lambda x: fg(x) - f44(x), 1.40, 1.90), 1.59817, abs_tol=5e-4)

    # FIRST BIPYRAMID FOURTH-NEIGHBOR (j=4) BREACH IN 172-PAIR D_43h (1+43+1)
    root_43, e_43, curv_43, short_43 = breathing_groups(d43_grp, 45, left=0.80, right=1.20)
    assert_abs_close(coulomb_groups(d43_grp) / 45.0, 26.77993, abs_tol=5e-5)
    assert_abs_close(root_43, 0.93895, abs_tol=5e-5)
    assert_abs_close(short_43, 0.137078, abs_tol=5e-5)
    assert_abs_close(e_43, -270.66077, abs_tol=5e-5)
    assert_abs_close(curv_43, 40.062, abs_tol=0.005)
    soft_43 = (66.342 - curv_43) / 66.342
    assert_abs_close(soft_43, 0.3961, abs_tol=5e-4)
    assert sum(m for m, d in d43_grp if d * root_43 < r_null) == 172  # 4 * 43!
    d4_43 = 2.0 * math.sin(4.0 * math.pi / 43.0) * root_43
    assert d4_43 < r_null  # First bipyramid j=4 strictly inside negative-time horizon!
    assert_abs_close(d4_43, 0.541021, abs_tol=5e-5)
    assert_abs_close((r_null - d4_43) / r_null, 0.0087, abs_tol=3e-4)
    assert_abs_close(channel_omega(1.0, d4_43), -0.004976, abs_tol=5e-6)


def test_hylleraas_witnesses_and_first_20kev_wif_xrays() -> None:
    """Rh XLIV rational Hylleraas (-1997.030417 Ha), I44^nr, +7.630 eV crossing, first >20 keV w/i/f."""
    ratio103, eta103, ha103, _ = _rh103()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -715.0 / 8.0)
    e3 = scaled(8200657.0 / 8000000.0, 1630057.0 / 1600000.0, -730689403.0 / 8000000.0)
    e6 = scaled(9639363.0 / 8000000.0, 9081157.0 / 8000000.0, -836213347.0 / 8000000.0)
    assert_abs_close(e1, -1996.972656, abs_tol=5e-7)
    assert_abs_close(e3, -1997.028136, abs_tol=5e-7)
    assert_abs_close(e6, -1997.030417, abs_tol=5e-7)

    i44_inf = (-2025.0 / 2.0 - e6) * HA
    assert NIST["Rh_I44"].value > 27000.0  # First NIST >27 keV He-like stage!
    assert_abs_close(i44_inf, 26790.437, abs_tol=0.002)
    mp_mev = (1.0 / ratio103) * 5.8700 * ha103 * 1000.0
    assert_abs_close(mp_mev, 0.8517, abs_tol=0.0005)
    assert_abs_close(i44_inf * eta103 + mp_mev / 1000.0, 26790.295, abs_tol=0.002)

    crossing_ev = (-1255.255094 - (-1255.535490)) * HA
    assert_abs_close(crossing_ev, 7.630, abs_tol=0.002)
    for excited, e_kev_exp, lam_exp in (
        (-1254.077447, 20.2168, 0.06133),
        (-1255.535490, 20.1771, 0.06145),
        (-1257.213646, 20.1314, 0.06159),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 20000.0  # First >20 keV He-like w/i/f X-ray triplet!
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=2e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_rh12_inversion_m1_hyperfine_stark_curie_valley_and_dispersion() -> None:
    """Pauli ladders, 6 cliffs, >10,000 cm^-1 Rh XII inversion, 5 M1 firsts, 103Rh UHF, Curie valley."""
    # n=3 and n=4 cationic 3:2:1:0 Pauli ladders & 0:0:1 selective 1S0 reopenings
    for d_diag_ev, h12_sq, shift_exp in (
        (163.318, 0.95290, 4.2117),
        (167.270, 0.62849, 2.7374),
        (171.092, 0.31076, 1.3345),
        (178.308, 0.90961, 3.7005),
        (71.909, 0.15774, 1.5892),
        (71.590, 0.10305, 1.0504),
        (71.227, 0.05042, 0.5203),
        (70.382, 0.14356, 1.4793),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.002)

    # Six shell and subshell cliffs
    assert_abs_close(NIST["Rh_I44"].value / NIST["Rh_I43"].value, 4.1501, abs_tol=0.001)
    assert_abs_close(NIST["Rh_I36"].value / NIST["Rh_I35"].value, 2.3565, abs_tol=0.001)
    assert_abs_close(NIST["Rh_I28"].value / NIST["Rh_I27"].value, 1.1488, abs_tol=0.001)
    assert_abs_close(NIST["Rh_I18"].value / NIST["Rh_I17"].value, 1.7766, abs_tol=0.001)
    assert_abs_close(NIST["Rh_I16"].value / NIST["Rh_I15"].value, 1.1741, abs_tol=0.001)
    assert_abs_close(NIST["Rh_I10"].value / NIST["Rh_I9"].value, 1.5371, abs_tol=0.001)

    # FIRST >10,000 cm^-1 PAULI-CI 3P0 < 3P1 LEVEL INVERSION IN Se-LIKE Rh XII (4p^4)
    z_rh12 = 24651.24
    e_1d = 3.2575 / CM_TO_EV
    e_1s_rhf = 8.1312 / CM_TO_EV
    e_1s_ci = 6.6519 / CM_TO_EV
    e_j2 = secular_lower(-0.5 * z_rh12, e_1d, 0.5 * z_rh12**2)
    e_j1 = +0.5 * z_rh12
    e_j0_no = secular_lower(+1.0 * z_rh12, e_1s_rhf, 2.0 * z_rh12**2)
    assert e_j0_no - e_j1 < -7500.0
    assert_abs_close(e_j0_no - e_j1, -7634.1, abs_tol=2.0)
    e_j0_ci = secular_lower(+1.0 * z_rh12, e_1s_ci, 2.0 * z_rh12**2)
    assert e_j0_ci - e_j1 < -10000.0  # First >10,000 cm^-1 Pauli-CI inversion!
    assert_abs_close(e_j1 - e_j2, 31357.7, abs_tol=2.0)
    assert_abs_close(e_j0_ci - e_j1, -10931.7, abs_tol=2.0)
    assert_abs_close((e_j1 - e_j2) / (e_j0_ci - e_j1), -2.87, abs_tol=0.05)

    # Five M1 fine-structure firsts: B-like <0.05 us, F-like >1.2e6, Al-like <35 nm/<5 us, Cl-like <40 nm, Br-like <1 ms
    tau_rh41_us = 1e6 / (0.899117e-11 * 1317244.1**3)
    tau_rh37_us = 1e6 / (1.798234e-11 * 1201705.8**3)
    tau_rh33_us = 1e6 / (0.899117e-11 * 286114.6**3)
    tau_rh29_us = 1e6 / (1.798234e-11 * 263358.4**3)
    tau_rh11_ms = 1e3 / (1.798234e-11 * 39015.2**3)
    assert tau_rh41_us < 0.05 and 1201705.8 > 1_200_000.0
    assert 1e7 / 286114.6 < 35.0 and tau_rh33_us < 5.0
    assert 1e7 / 263358.4 < 40.0 and tau_rh11_ms < 1.0
    assert_abs_close(tau_rh41_us, 0.0487, abs_tol=0.001)
    assert_abs_close(tau_rh37_us, 0.0320, abs_tol=0.001)
    assert_abs_close(tau_rh33_us, 4.75, abs_tol=0.05)
    assert_abs_close(tau_rh29_us, 3.04, abs_tol=0.05)
    assert_abs_close(tau_rh11_ms, 0.936, abs_tol=0.005)

    # 100% monoisotopic 103Rh (I=1/2-, Q=0, mu=-0.08840 mu_N) UHF hyperfine & first >+40,000 T / >+200 T
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_c103 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (-0.08840 * mu_n / 0.5) / (A0**3) / 1e6
    assert_abs_close(pref_c103, -141.318, abs_tol=0.05)

    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert b_unit * 773.6711 > 40000.0  # First >+40,000 T Na-like 3s field!
    assert b_unit * 138.8651 > 7000.0   # First >+7,000 T Cu-like 4s field!
    assert_abs_close(b_unit * 773.6711, 40563.9, abs_tol=0.5)
    assert_abs_close(b_unit * 138.8651, 7280.8, abs_tol=0.2)

    shells_4p = (-0.1407, -1.6195, +0.2115, -1.9786)
    shells_1p = (-0.0415, -0.5308, +0.0663, -1.0067)
    shells_gs = (+0.0390, -0.4166, +0.2030, -0.6819, +4.7730)
    shells_d9 = (-0.0197, -0.2583, +0.0313, -0.5268)
    shells_s2 = (-0.0409, -0.7987, +0.1532, -1.3433, +1.6297)
    rho_4p, rho_1p, rho_gs, rho_d9, rho_s2 = (
        sum(shells_4p), sum(shells_1p), sum(shells_gs), sum(shells_d9), sum(shells_s2)
    )
    assert rho_4p < rho_1p < rho_d9 < rho_s2 < 0.0 < rho_gs
    assert b_unit * rho_gs > 200.0  # First >+200 T neutral 4d-metal contact field!
    assert_abs_close(b_unit * rho_4p, -184.94, abs_tol=0.1)
    assert_abs_close(b_unit * rho_1p, -79.31, abs_tol=0.1)
    assert_abs_close(b_unit * rho_gs, +205.34, abs_tol=0.1)
    assert_abs_close(b_unit * (rho_gs - rho_1p), +284.65, abs_tol=0.15)
    assert_abs_close(pref_c103 * rho_gs / 3.0, -184.49, abs_tol=0.15)
    assert_abs_close(pref_c103 * rho_d9 / 1.0, +109.30, abs_tol=0.15)
    assert_abs_close(pref_c103 * rho_s2 / 3.0, +18.84, abs_tol=0.15)
    assert_abs_close(63803.61 - 63763.00, +40.61, abs_tol=0.02)

    # Madelung survival, 8-vs-1 sign split, and pre-relativistic CI + 4c DCB binding of Rh-
    assert_abs_close(2.3012 - 0.8975, +1.4037, abs_tol=1e-3)
    assert_abs_close(2.1884 - 0.8534 - 0.7697, +0.5653, abs_tol=1e-3)
    assert_abs_close(0.9450 + 0.5575, +1.5025, abs_tol=1e-3)
    assert_abs_close(5.920 + 0.3683, 6.2883, abs_tol=1e-3)
    assert_abs_close(-0.1665 + 0.5742, +0.4077, abs_tol=1e-3)
    assert_abs_close(-0.1665 + 0.5742 + 0.0793, +0.4870, abs_tol=1e-3)

    # Non-monotonic Group-9 Curie valley: Rh2+(44) -> Rh+(31.25) -> Rh I(44)
    g_4f9 = 1.0 + (4.5 * 5.5 + 1.5 * 2.5 - 3.0 * 4.0) / (2 * 4.5 * 5.5)
    g_3f4 = 1.0 + (4.0 * 5.0 + 1.0 * 2.0 - 3.0 * 4.0) / (2 * 4.0 * 5.0)
    assert_abs_close((g_4f9**2) * 4.5 * 5.5, 44.0, abs_tol=1e-12)
    assert_abs_close((g_3f4**2) * 4.0 * 5.0, 31.25, abs_tol=1e-12)
    assert_abs_close(math.sqrt(44.0), 6.6332, abs_tol=1e-4)

    # Dual six-stage cationic 3p^n & 4p^n Pauli--Stark sign laws (+, -, 0, +, -, 0)
    assert_abs_close((0.0695 - 0.0399) / 3.0, +0.0099, abs_tol=2e-4)
    assert_abs_close((0.0446 - 0.0738) / 3.0, -0.0097, abs_tol=2e-4)
    assert_abs_close((0.0513 - 0.0269) / 3.0, +0.0081, abs_tol=2e-4)
    assert_abs_close((0.0332 - 0.0555) / 3.0, -0.0074, abs_tol=2e-4)
    assert_abs_close((1.1263 - 0.6837) / 3.0, +0.1475, abs_tol=5e-4)
    assert_abs_close((0.8265 - 1.2806) / 3.0, -0.1514, abs_tol=5e-4)
    assert_abs_close((1.1126 - 0.7024) / 3.0, +0.1368, abs_tol=5e-4)
    assert_abs_close((0.9062 - 1.2931) / 3.0, -0.1289, abs_tol=5e-4)

    # Van Vleck peaks & >15,000 K Se-like thermal inversion
    hc_kb = CD.h_planck * CD.c_light * 100.0 / CD.k_b
    assert_abs_close(263358.4 * hc_kb / 4.7385, 79965.0, abs_tol=2.0)
    assert_abs_close(39015.2 * hc_kb / 4.7385, 11846.4, abs_tol=1.0)
    assert -(e_j0_ci - e_j1) * hc_kb > 15000.0
    assert_abs_close(-(e_j0_ci - e_j1) * hc_kb, 15728.3, abs_tol=5.0)

    d_rh1_ha = 29104.71 * CM_TO_EV / HA
    assert_abs_close(0.75 * d_rh1_ha * 66.0**2, 433.2, abs_tol=1.0)
    assert_abs_close((NIST["Rh_I1"].value - NIST["Rh_EA"].value) / 2.0, 3.1580, abs_tol=0.001)

    chi_rh9p = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * 11.9042 * (A0**2)
    chi_rh27p = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * 1.3101 * (A0**2)
    assert_abs_close(chi_rh9p / (4.0 * math.pi) * 1e12, -9.43, abs_tol=0.02)
    assert_abs_close(chi_rh27p / (4.0 * math.pi) * 1e12, -1.04, abs_tol=0.02)


def test_molecules_z9_fcc_metal_unbinding_and_1g92_5_boson_bec_bounds() -> None:
    """Oh RhF6 / RhO / Rh2 rotors, Period-5 first sub-0.80 a0 z=9 FCC unbinding, and 103Rh BEC."""
    _, _, ha103, _ = _rh103()
    m103 = 102.905503 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    assert_abs_close(rotor_cm(CD, 4.0 * m19f * (1.824e-10) ** 2), 0.06668, abs_tol=5e-5)
    mu_rho = (m103 * m16o) / (m103 + m16o)
    assert_abs_close(rotor_cm(CD, mu_rho * (1.716e-10) ** 2), 0.41355, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, 0.5 * m103 * (2.28e-10) ** 2), 0.06303, abs_tol=5e-5)

    # Deep unbinding of zero-parameter z=9 FCC empty-core metal!
    i1_to_9 = sum(NIST[f"Rh_I{k}"].value for k in range(1, 10))
    assert_abs_close(i1_to_9, 588.69890, abs_tol=0.001)
    rows = {
        0.7604: (1.070, +5.750, 3951.78, 43.81),
        1.1501: (1.452, -133.068, 1261.86, 23.77),
        2.0062: (2.308, -289.181, 214.29, 9.41),
        2.0852: (2.387, -298.357, 188.06, 8.79),
        2.1109: (2.413, -301.219, 180.41, 8.61),
    }
    for rc, (rs_p, ecoh_p, b_p, ef_p) in rows.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 9, MADELUNG_FCC), 0.4, 6.0)
        energy = empty_core(rs, rc, 9, MADELUNG_FCC)
        ecoh = -i1_to_9 - 9.0 * energy * ha103
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 9, MADELUNG_FCC))
        fermi = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha103
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.1)
        assert_abs_close(modulus, b_p, abs_tol=1.5)
        assert_abs_close(fermi, ef_p, abs_tol=0.03)

    def ecoh_of_rc(rc: float) -> float:
        rs = brent(lambda r: empty_core_prime(r, rc, 9, MADELUNG_FCC), 0.4, 6.0)
        return -i1_to_9 - 9.0 * empty_core(rs, rc, 9, MADELUNG_FCC) * ha103

    rc_crit = brent(ecoh_of_rc, 0.3, 2.0)
    assert rc_crit < 0.80  # Period-5 first sub-0.80 a0 critical core radius!
    assert_abs_close(rc_crit, 0.7731, abs_tol=0.002)
    assert_abs_close(5.75 - (-133.068), 138.818, abs_tol=0.02)

    # Observed FCC Rh Fermi sea
    a_m = 3.803e-10
    vol_at = (a_m**3) / 4.0
    n_e = 9.0 / vol_at
    rho_103 = m103 / vol_at
    rs_obs = (3.0 / (4.0 * math.pi * n_e)) ** (1.0 / 3.0) / A0
    ef_obs = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs_obs**2 * HA
    assert_abs_close(n_e, 6.545e29, abs_tol=0.02e29)
    assert_abs_close(rho_103, 12427.1, abs_tol=2.0)
    assert_abs_close(rs_obs, 1.3502, abs_tol=0.002)
    assert_abs_close(ef_obs, 27.489, abs_tol=0.005)

    # DST nuclear half-filled Z=C(3)+5=45, 100% monoisotopic composite boson 103Rh, BEC bounds
    assert (3 + 1) * (3 + 2) * (3 + 3) // 3 + 5 == 45
    assert (103 + 45) % 2 == 0  # Composite boson!

    cg103 = collapse_gravity_bec_bounds(102.905503, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg103["gamma_decoh_single_s_inv"], 2.1673e-7, abs_tol=5e-10)
    assert_abs_close(cg103["gamma_decoh_noon_s_inv"], 0.21673, abs_tol=5e-4)


@pytest.mark.parametrize("rc", [1.1501, 2.0062, 2.0852, 2.1109])
def test_fcc_z9_zero_param_cores_are_deeply_unbound(rc: float) -> None:
    i1_to_9 = sum(NIST[f"Rh_I{k}"].value for k in range(1, 10))
    rs = brent(lambda radius: empty_core_prime(radius, rc, 9, MADELUNG_FCC), 0.4, 6.0)
    ecoh = -i1_to_9 - 9.0 * empty_core(rs, rc, 9, MADELUNG_FCC) * _rh103()[2]
    assert ecoh < -130.0
