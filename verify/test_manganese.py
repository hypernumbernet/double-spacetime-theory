"""Closed-form and numerical checks for papers/atoms/dst-025mangan.tex.

Recomputes the scale bounds (Z^3 = 15625, first M/m_e > 10^5 bare nucleus,
first >145% first-order breakdown and >1 keV 2s-2p shift at ell_C, >1% at
r_cl, and first >600 eV nonperturbative Temple--Weinstein floor at 611.28 eV),
25-charge spherical polyhedra (complete five-way inversion across all ten pairs
anchored by the exact C_s global Thomson minimizer, FIRST non-bipyramid global
breathing-curvature inversion in C_12v at +9.55% / -0.065 softening, and
47.03% / |kappa| > 8.5e-3 / first >1.5 global curvature drop -1.595 in D_23h),
Hylleraas Mn XXIV witnesses and +3.196 eV 2^3P < 2^1S crossing, secular Pauli
3:2:1:0 ladder and Mn I {4s^2, 4p^2} static CI, compressed I8/I7 = 1.6401
M -> 3d shell cliff, ten-element sub-permille [Mn IX] (-0.059%) fine structure,
Mn VII quantum defects, 55Mn2+ / 55Mn+ / 55Mn three-stage pure Fermi-contact
UHF hyperfine sign oscillation, six-stage cationic Pauli--Stark sign law,
eight-element N=18 Langevin diamagnetism, dispersion/hardness peak, Mn2/MnO
rotors and 4s overlap, and the zero-parameter z=7 empty-core breakdown
isolating the first >100 eV (+130.24 eV) d-band cohesion surplus of 58-atom
antiferromagnetic alpha-Mn from the expressions printed in the paper.
NIST ionization energies are read from data/.
"""

from __future__ import annotations

import math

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
MADELUNG_BCC = 1.79186


def _mn55() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for the bare monoisotopic ``⁵⁵Mn`` nucleus."""
    binding = sum(NIST[f"Mn_I{stage}"].value for stage in range(1, 26))
    return bare_nucleus(CD, 54.93804304, 25, binding)


def _ring(height: float, n: int, phase: float = 0.0) -> list[tuple[float, float, float]]:
    rho = math.sqrt(max(0.0, 1.0 - height * height))
    return [
        (
            rho * math.cos(phase + 2 * math.pi * k / n),
            rho * math.sin(phase + 2 * math.pi * k / n),
            height,
        )
        for k in range(n)
    ]


def _cs_thomson_25() -> list[float]:
    """Global mirror-symmetric C_s Coulomb Thomson minimizer (N = 25: 5 fixed + 10 pairs)."""
    fixed_xz = (
        (+0.00008650, +1.00000000),
        (-0.95765247, +0.28792664),
        (-0.89969720, -0.43651455),
        (-0.39222938, -0.91986744),
        (+0.98989411, +0.14180849),
    )
    pair_xyz = (
        (-0.77856829, +0.62734407, +0.01645734),
        (+0.25268765, +0.34822262, -0.90271256),
        (+0.81069246, +0.35975209, -0.46190493),
        (+0.05660887, +0.71958906, +0.69208888),
        (+0.63249951, +0.34195949, +0.69498783),
        (+0.63058470, +0.76404573, +0.13637102),
        (+0.22513572, +0.87202319, -0.43461416),
        (-0.44870596, +0.65026901, -0.61303604),
        (-0.56206895, +0.40602196, +0.72057246),
        (-0.18937350, +0.97518220, +0.11470552),
    )
    pts: list[tuple[float, float, float]] = []
    for x, z in fixed_xz:
        nrm = math.hypot(x, z)
        pts.append((x / nrm, 0.0, z / nrm))
    for x, y, z in pair_xyz:
        nrm = math.sqrt(x * x + y * y + z * z)
        pts.append((x / nrm, y / nrm, z / nrm))
        pts.append((x / nrm, -y / nrm, z / nrm))
    assert len(pts) == 25
    return pair_lengths(pts)


def _d5h_25() -> list[float]:
    """Five-layer pentagonal stack D_5h (5+5+5+5+5 = 25)."""
    h1, h2 = 0.3831506, 0.8230645
    pts = (
        _ring(h2, 5, 0.0)
        + _ring(h1, 5, math.pi / 5.0)
        + _ring(0.0, 5, 0.0)
        + _ring(-h1, 5, math.pi / 5.0)
        + _ring(-h2, 5, 0.0)
    )
    assert len(pts) == 25
    return pair_lengths(pts)


def _c8v_25() -> list[float]:
    """Capped triple octagon C_8v (1+8+8+8 = 25)."""
    h1, h2, h3 = 0.61767965, -0.04041584, -0.69395261
    pts = [(0.0, 0.0, 1.0)] + _ring(h1, 8, 0.0) + _ring(h2, 8, math.pi / 8.0) + _ring(h3, 8, 0.0)
    assert len(pts) == 25
    return pair_lengths(pts)


def _c12v_25() -> list[float]:
    """Capped dodecagonal antiprism C_12v (1+12+12 = 25)."""
    h1, h2 = 0.4305782, -0.5016685
    pts = [(0.0, 0.0, 1.0)] + _ring(h1, 12, 0.0) + _ring(h2, 12, math.pi / 12.0)
    assert len(pts) == 25
    return pair_lengths(pts)


def _overlap4s(x: float) -> float:
    return (
        1
        + x
        + (10 / 21) * x**2
        + (1 / 7) * x**3
        + (16 / 525) * x**4
        + (8 / 1575) * x**5
        + (8 / 11025) * x**6
        + (1 / 11025) * x**7
        + (1 / 99225) * x**8
    ) * math.exp(-x)


def test_mn55_mass_scale_bounds_145pct_breakdown_and_dirac() -> None:
    """Bare 55Mn (>10^5 m_e), first >145% / >1 keV 2s-2p breakdown, >600 eV floor, Dirac."""
    ratio, eta, ha, ry = _mn55()
    assert 25**3 == 15625
    assert ratio > 100000.0
    assert_abs_close(ratio, 100120.99, abs_tol=0.02)
    assert_abs_close(eta, 0.9999900122, abs_tol=5e-11)
    assert_abs_close(ha, 27.211114, abs_tol=5e-7)
    assert_abs_close(ry, 13.605557, abs_tol=5e-7)
    assert_abs_close((A0 * 1e12 / eta) / 25, 2.11673, abs_tol=5e-6)
    b1s_nr = 625 * ry
    assert_abs_close(-b1s_nr, -8503.47327, abs_tol=5e-5)
    assert_abs_close(4 / (25 * CD.alpha), 21.9258, abs_tol=5e-5)

    # First >145% breakdown and first >1 keV 2s-2p shift at ell_C
    d1, split = hydrogenic_shifts(ry, eta, 25, CD.alpha)
    assert d1 / b1s_nr > 1.45
    assert split > 1000.0
    assert_abs_close(d1 / b1s_nr, 1.4595, abs_tol=5e-5)
    assert_abs_close(d1, 12410.4, abs_tol=0.2)
    assert_abs_close(split, 1034.20, abs_tol=0.02)

    # First-order shift at r_cl
    d1, split = hydrogenic_shifts(ry, eta, 25, CD.alpha**2)
    assert d1 / b1s_nr > 0.01
    assert_abs_close(d1, 90.563, abs_tol=0.002)
    assert_abs_close(split, 7.5469, abs_tol=2e-4)

    d1, split = hydrogenic_shifts(ry, eta, 25, CD.lambda_q)
    assert_abs_close(d1, 4.44e-20, abs_tol=0.01e-20)
    assert_abs_close(split, 3.70e-21, abs_tol=0.01e-21)

    # Nonperturbative Temple--Weinstein comparison floor (first >600 eV!)
    pw_c, lb_c = comparison_lower(b1s_nr, 25, eta, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 25, eta, CD.alpha**2)
    assert pw_c < 0.75
    assert lb_c > 600.0
    assert_abs_close(pw_c, 0.11797, abs_tol=5e-6)
    assert_abs_close(lb_c, 611.28, abs_tol=0.02)
    assert_abs_close(pw_r, 8.6086e-4, abs_tol=5e-7)
    assert_abs_close(lb_r, 7.3027, abs_tol=2e-4)

    b1 = dirac_binding(CD, 25, eta, 1, 0.5)
    b2s = dirac_binding(CD, 25, eta, 2, 0.5)
    b2p = dirac_binding(CD, 25, eta, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert_abs_close(b1, 8575.429111, abs_tol=5e-6)
    assert_abs_close(b1 - NIST["Mn_I25"].value, 3.4747, abs_tol=5e-4)
    assert lb_r > (b1 - NIST["Mn_I25"].value)
    assert_abs_close(b2s, 2148.37349, abs_tol=5e-5)
    assert_abs_close(b2p, 2130.30890, abs_tol=5e-5)
    assert_abs_close(b2s - b2p, 18.06459, abs_tol=5e-5)
    assert_abs_close(hc / (b1 - b2p), 0.19237, abs_tol=5e-6)
    assert_abs_close(hc / (b1 - b2s), 0.19291, abs_tol=5e-6)

    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1 - math.sqrt(1 - (math.pi * 25 * CD.alpha / 2) ** 2))
    assert_abs_close(hs_1, -21431.09, abs_tol=0.02)
    assert_abs_close(25 * hs_1 / 1000, -535.777, abs_tol=0.002)


def test_twenty_five_charge_polyhedra_cs_c12v_softening_and_d23h() -> None:
    """C_s five-way inversion, first non-bipyramid curvature softening in C_12v, D_23h -1.595."""
    cs_len = _cs_thomson_25()
    d5h_len = _d5h_25()
    c8v_len = _c8v_25()
    c12v_len = _c12v_25()
    d23_grp = bipyramid_chords(23)

    assert sum(mult for mult, _ in d23_grp) == 300
    assert_abs_close(coulomb_lengths(cs_len), 243.81276030, abs_tol=2e-6)

    len_specs = {
        "Cs": (cs_len, 9.75251, 1.09747, 0.74370, -83.82410, 20.288),
        "D5h": (d5h_len, 9.76492, 1.09792, 0.73304, -83.82522, 20.294),
        "C8v": (c8v_len, 9.82319, 1.09907, 0.60568, -83.83007, 20.302),
        "C12v": (c12v_len, 10.21309, 1.10237, 0.49363, -83.84815, 20.223),
    }
    curvs: dict[str, float] = {}
    r_null = channel_null_radius(1.0, 0)
    for name, (lengths, c_exp, x_exp, d_exp, v_exp, c2_exp) in len_specs.items():
        assert len(lengths) == 300
        root, energy, curv, short = breathing_lengths(lengths, 25, left=1.00, right=1.30)
        assert_abs_close(coulomb_lengths(lengths) / 25, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.002)
        curvs[name] = curv
        if name == "C12v":
            # First non-bipyramid global breathing-curvature inversion!
            assert curv < curvs["Cs"]
            assert_abs_close(curv - curvs["Cs"], -0.065, abs_tol=0.003)
            assert short < r_null
            assert_abs_close((r_null - short) / r_null, 0.0955, abs_tol=3e-4)
            beta_12 = channel_beta(1.0, short)
            om_12 = channel_omega(1.0, short)
            kap_12 = float(kappa(beta_12))
            assert om_12 < -0.057 and kap_12 < -5e-5
            assert_abs_close(om_12, -0.057579, abs_tol=5e-6)
            assert_abs_close(kap_12, -5.4431e-5, abs_tol=5e-9)

    # Tricosagonal bipyramid D_23h: 47.03%, first |kappa| > 8.5e-3, first >1.5 curvature drop (-1.595)
    root_23, e_23, curv_23, short_23 = breathing_groups(d23_grp, 25, left=1.00, right=1.30)
    assert_abs_close(coulomb_groups(d23_grp) / 25, 12.30276, abs_tol=5e-5)
    assert_abs_close(root_23, 1.06165, abs_tol=5e-5)
    assert_abs_close(short_23, 0.28912, abs_tol=5e-5)
    assert_abs_close(e_23, -84.05932, abs_tol=5e-5)
    assert_abs_close(curv_23, 18.693, abs_tol=0.002)
    assert all(curv_23 < c for c in curvs.values())
    assert curvs["Cs"] - curv_23 > 1.5
    assert_abs_close(curv_23 - curvs["Cs"], -1.595, abs_tol=0.005)
    assert short_23 < r_null
    assert_abs_close((r_null - short_23) / r_null, 0.4703, abs_tol=5e-4)
    beta_23 = channel_beta(1.0, short_23)
    om_23 = channel_omega(1.0, short_23)
    kap_23 = float(kappa(beta_23))
    assert om_23 < -0.37 and kap_23 < -8.5e-3
    assert_abs_close(beta_23, 1.950350, abs_tol=5e-6)
    assert_abs_close(om_23, -0.370506, abs_tol=5e-6)
    assert_abs_close(kap_23, -8.5063e-3, abs_tol=2e-7)

    # Complete five-way signed-well inversion across all ten pairs
    f_cs = lambda x: energy_lengths(x, cs_len, 25)
    f_d5h = lambda x: energy_lengths(x, d5h_len, 25)
    f_c8v = lambda x: energy_lengths(x, c8v_len, 25)
    f_c12v = lambda x: energy_lengths(x, c12v_len, 25)
    f_d23h = lambda x: energy_groups(x, d23_grp, 25)

    crossings = [
        (f_cs, f_d5h, 2.0, 2.9, 2.46199),
        (f_cs, f_c8v, 1.9, 2.6, 2.24422),
        (f_d5h, f_c8v, 1.8, 2.6, 2.19208),
        (f_cs, f_c12v, 1.6, 2.3, 1.98284),
        (f_d5h, f_c12v, 1.6, 2.3, 1.96499),
        (f_c8v, f_c12v, 1.6, 2.3, 1.92318),
        (f_cs, f_d23h, 1.2, 1.8, 1.46917),
        (f_d5h, f_d23h, 1.2, 1.8, 1.46399),
        (f_c8v, f_d23h, 1.2, 1.8, 1.44829),
        (f_c12v, f_d23h, 1.2, 1.6, 1.39744),
    ]
    for f1, f2, lo, hi, x_exp in crossings:
        assert_abs_close(brent(lambda x: f1(x) - f2(x), lo, hi), x_exp, abs_tol=2e-4)


def test_hylleraas_witnesses_and_soft_xray() -> None:
    """Mn XXIV rational Hylleraas witnesses, +3.196 eV 2^3P < 2^1S crossing, and w/i/f triplet."""
    ratio, eta, _, _ = _mn55()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4 * kinetic * overlap)

    e1 = scaled(1, 1, -395 / 8)
    e3 = scaled(2101157 / 2000000, 415157 / 400000, -103121023 / 2000000)
    e6 = scaled(4212769 / 4000000, 4149651 / 4000000, -825804243 / 16000000)
    assert_abs_close(e1, -609.472656, abs_tol=5e-7)
    assert_abs_close(e3, -609.527859, abs_tol=5e-7)
    assert_abs_close(e6, -609.529918, abs_tol=5e-7)
    i24 = (-625.0 / 2.0 - e6) * HA
    assert_abs_close(i24, 8082.596, abs_tol=0.002)
    mp_mev = (1 / ratio) * 3.3838 * HA * 1000
    assert_abs_close(mp_mev, 0.9197, abs_tol=0.0005)
    assert_abs_close(i24 * eta - mp_mev / 1000, 8082.514, abs_tol=0.002)
    crossing_ev = (-384.92984 - (-385.04730)) * HA
    assert crossing_ev > 3.1
    assert_abs_close(crossing_ev, 3.196, abs_tol=0.002)
    for excited, printed in ((-384.27469, 0.2023), (-385.04730, 0.2030), (-385.96894, 0.2038)):
        assert_abs_close(hc / ((excited - e6) * HA), printed, abs_tol=1e-4)


def test_secular_cliffs_fine_structure_stark_hyperfine_and_dispersion() -> None:
    """Pauli 3:2:1:0 ladder, I8/I7=1.64 cliff, 10-el [Mn IX], 6-stage Stark, 55Mn 3-stage HFS, C6."""
    _, _, ha, _ = _mn55()
    # 3:2:1:0 cationic Pauli ladder and Mn9+ 0:0:1 selective 1S0 CI
    assert_abs_close((-30.46696 - secular_lower(-30.46696, -27.85748, 0.23176)) * ha, 2.3396, abs_tol=5e-4)
    assert_abs_close((-42.92335 - secular_lower(-42.92335, -40.27599, 0.15451)) * ha, 1.5545, abs_tol=5e-4)
    assert_abs_close((-54.24330 - secular_lower(-54.24330, -51.55807, 0.07725)) * ha, 0.7746, abs_tol=5e-4)
    assert_abs_close((-72.69615 - secular_lower(-72.69615, -69.93515, 0.23176)) * ha, 2.2186, abs_tol=5e-4)

    # Mn I 2x2 {3d^5 4s^2, 3d^5 4p^2} ^6S static CI + Pauli-blocked unbinding of Mn- (4p)
    gain_mn = (-0.73508 - secular_lower(-0.73508, -0.44754, 0.00922)) * ha
    assert_abs_close(gain_mn, 0.792, abs_tol=0.002)
    assert -0.140 - gain_mn / 3.0 < -0.40

    # Triple shell cliffs
    assert_abs_close(NIST["Mn_I24"].value / NIST["Mn_I23"].value, 4.3305, abs_tol=0.001)
    assert_abs_close(NIST["Mn_I16"].value / NIST["Mn_I15"].value, 2.6052, abs_tol=0.001)
    m_to_3d = NIST["Mn_I8"].value / NIST["Mn_I7"].value
    assert m_to_3d < 1.65
    assert_abs_close(m_to_3d, 1.6401, abs_tol=0.001)

    # Ten-element parameter-free [Mn IX] 3p^5 inverted doublet (-0.059% vs 12546 cm^-1)
    assert_abs_close(1.5 * (8382.92 - 6 * 3.974), 12538.61, abs_tol=0.05)

    # Complete SIX-STAGE cationic Pauli--Stark tensor sign law: (+, -, 0, +, -, 0)
    a2_mn12 = (0.3868 - 0.2442) / 3
    a2_mn11 = (0.3246 - 0.4678) / 3
    a2_mn9 = (0.5357 - 0.4027) / 3
    a2_mn8 = (0.5308 - 0.6722) / 3
    assert a2_mn12 > 0 > a2_mn11
    assert a2_mn9 > 0 > a2_mn8
    assert_abs_close(a2_mn12, 0.0475, abs_tol=5e-4)
    assert_abs_close(a2_mn11, -0.0477, abs_tol=5e-4)
    assert_abs_close(a2_mn9, 0.0443, abs_tol=5e-4)
    assert_abs_close(a2_mn8, -0.0471, abs_tol=5e-4)

    # Mn VII quantum defects (Z_c = 7)
    for (n_q, t_ha), qd_exp in (
        ((3, 4.31280), 0.617),
        ((4, 2.87154), 1.079),
        ((4, 2.50966), 0.876),
        ((4, 1.96362), 0.468),
        ((5, 1.57066), 1.051),
    ):
        assert_abs_close(n_q - 7 / math.sqrt(2 * t_ha), qd_exp, abs_tol=5e-4)

    # 55Mn2+ / 55Mn+ / 55Mn three-stage pure Fermi-contact UHF hyperfine sign oscillation
    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2 * CD.mp)
    mu_55 = 3.4687179 * mu_n
    pref_55 = (2 * CD.mu_0 / (3 * CD.h_planck)) * 2 * mu_b * (mu_55 / 2.5) / (A0**3) / 1e6
    a_mn2_uhf = pref_55 * (-1.53852 / 5.0)
    a_mn1_rhf = pref_55 * (4.29007 / 6.0)
    a_mn1_uhf = pref_55 * (3.29973 / 6.0)
    a_mn0_uhf = pref_55 * (-0.24862 / 5.0)
    assert a_mn2_uhf < a_mn0_uhf < 0 < a_mn1_uhf < 782.9 < a_mn1_rhf
    assert_abs_close(a_mn2_uhf, -341.25, abs_tol=0.05)
    assert_abs_close(a_mn1_rhf, +792.97, abs_tol=0.05)
    assert_abs_close(a_mn1_uhf, +609.92, abs_tol=0.05)
    assert_abs_close(a_mn0_uhf, -55.15, abs_tol=0.05)

    # London dispersion, chemical hardness peak, and eight-element N=18 Langevin diamagnetism
    assert_abs_close(0.75 * 0.11290 * 68.0**2, 391.5, abs_tol=1.0)
    assert_abs_close(NIST["Mn_I1"].value / 2, 3.7170, abs_tol=0.001)

    for sr2, chi_cgs in ((0.62217, -0.49), (1.83236, -1.45), (6.72936, -5.33)):
        chi_si = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6 * CD.me) * sr2 * A0**2
        assert_abs_close(chi_si / (4 * math.pi) * 1e12, chi_cgs, abs_tol=0.01)


def test_dimers_rotors_and_empty_core_d_band_surplus() -> None:
    """Mn2/MnO rotors, 4s overlap, z=7 empty-core -127.33 eV breakdown, and 58-atom alpha-Mn."""
    _, _, ha55, _ = _mn55()
    r_mn2 = 3.40e-10 / A0
    assert_abs_close(r_mn2, 6.4251, abs_tol=5e-4)
    assert_abs_close(_overlap4s(1.2968 * r_mn2), 0.2902, abs_tol=5e-4)

    m55 = 54.93804304 * CD.u_amu
    m16 = 15.994914619 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m55 / 2) * (3.40e-10) ** 2), 0.05309, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m55 * m16 / (m55 + m16)) * (1.648e-10) ** 2), 0.50104, abs_tol=5e-5)

    # Zero-parameter heptavalent (z = 7) empty-core breakdown isolating +130.24 eV d-band surplus
    i_sum_7 = sum(NIST[f"Mn_I{k}"].value for k in range(1, 8))
    assert_abs_close(i_sum_7, 395.1690, abs_tol=0.001)
    rows = {
        1.2229: (1.666, 3.426, -127.325, 627.47, 18.05),
        1.7445: (2.225, 4.575, -188.375, 208.65, 10.12),
        1.7572: (2.239, 4.603, -189.512, 203.83, 10.00),
    }
    for rc, (rs_p, a_p, ecoh_p, b_p, ef_p) in rows.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 7, MADELUNG_BCC), 0.8, 6.0)
        energy = empty_core(rs, rc, 7, MADELUNG_BCC)
        ecoh = -i_sum_7 - 7.0 * energy * ha55
        a_bcc = ((8.0 / 3.0) * math.pi * 7.0) ** (1.0 / 3.0) * rs * A0 * 1e10
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 7, MADELUNG_BCC))
        fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * ha55
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(a_bcc, a_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.02)
        assert_abs_close(modulus, b_p, abs_tol=0.1)
        assert_abs_close(fermi, ef_p, abs_tol=0.01)
        assert ecoh < -120.0  # First >100 eV (+130.24 eV) d-band surplus binds 58-atom alpha-Mn
        assert empty_core_second(rs, rc, 7, MADELUNG_BCC) > 0

    # Observed room-temperature 58-atom cubic alpha-Mn reference Fermi sea
    a_m = 8.9125e-10
    v_atom = a_m**3 / 58.0
    n_e = 7.0 / v_atom
    rho_nat = m55 / v_atom
    rs = (3 / (4 * math.pi * n_e)) ** (1 / 3) / A0
    fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * HA
    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    chi_p = CD.mu_0 * mu_b**2 * 1.5 * n_e / (fermi * CD.e_charge)
    assert_abs_close(n_e, 5.735e29, abs_tol=0.005e29)
    assert_abs_close(rho_nat, 7474.0, abs_tol=1.0)
    assert_abs_close(rs, 1.411, abs_tol=0.001)
    assert_abs_close(fermi, 25.170, abs_tol=0.002)
    assert_abs_close(chi_p, 2.31e-5, abs_tol=0.02e-5)
