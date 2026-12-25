"""Closed-form and numerical checks for papers/atoms/dst-030zinc.tex.

Recomputes the scale bounds (Z=30, Z^3 = 27000, bare 64Zn M/m_e = 116505.79,
first >20 keV (>175%) first-order breakdown at ell_C, first >150 eV at r_cl,
first >12 keV Dirac 1s_1/2 binding, >889 eV (ell_C) and >12.6 eV (r_cl)
nonperturbative Temple--Weinstein comparison floors, first sub-18.3 relativistic
kinetic ceiling 4/(30 alpha) = 18.2715, and first <-900 keV Herbst--Salpeter
multi-electron floor -934.918 keV), 30-charge spherical polyhedra (exact chiral
dihedral D_2 global Thomson minimizer 2+7x4, exact golden-ratio Archimedean
icosidodecahedron I_h inversion below D_2, complete five-way inversion across
all ten pairs, first >25% (+26.11%) and |kappa| > 1e-3 non-bipyramid negative-time
breach in uncapped D_15d vs bicapped D_14d, and D_28h fifty-six-pair double-shell
negative-time breach with first second-neighbor |Omega_E| > 0.10 and first >5.0 /
>17% global breathing-curvature drop), Hylleraas Zn XXIX witnesses and first >4 eV
(+4.026 eV) 2^3P < 2^1S crossing + >8.8 keV X-ray w/i/f triplet, secular Pauli
3:2:1:0 ladder and neutral Zn I {3d^10 4s^2, 3d^10 4p^2} static CI, first sub-1.35
M -> 3d shell cliff (I13/I12 = 1.3436) and I3/I2 = 2.2112 closed-3d^10 wall,
fifteen-element [Zn XIV] coronal fine structure, Zn XII quantum defects, 67Zn
(I=5/2^-, Q>0) five-regime hyperfine structure (exact J=0 zero in Zn I, Lurio
4s4p ^3P_2/^3P_1 with B sign reversal, giant +351.64 T pure contact in Zn+,
negative-B 3d^9 Zn3+, and negative core-polarization Zn7+), six-stage cationic
Pauli--Stark sign law, thirteen-element N=18, N=28 (Zn2+), and first neutral
N=30 (Zn) Langevin diamagnetism, Van Vleck >10000 K T_max, dispersion and
hardness, van der Waals Zn2 vs ZnH/ZnO rotors and overlaps, and the complete
z=12 -> z=2 HCP empty-core restoration in diamagnetic HCP Zn (+1.813 eV at
r_rms(3d, Zn2+) = 0.9765 a_0, a_id* = 2.644 A vs obs a = 2.665 A, E_coh = +1.35 eV).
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
MADELUNG_HCP = 1.791676


def _zn64() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for the bare ``⁶⁴Zn`` nucleus."""
    binding = sum(NIST[f"Zn_I{stage}"].value for stage in range(1, 31))
    return bare_nucleus(CD, 63.92914178, 30, binding)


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


def _d2_thomson_30() -> list[float]:
    """Global chiral dihedral D_2 Coulomb Thomson minimizer (2 + 7x4 = 30)."""
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
    orbits = (
        (0.77695893, 0.49798537),
        (0.76738721, 1.61425016),
        (0.71976444, 2.59706242),
        (0.35257368, 1.02782610),
        (0.30866853, 0.12608092),
        (0.24624815, 1.81725738),
        (0.15872643, 2.53157110),
    )
    for z, phi in orbits:
        r = math.sqrt(1.0 - z * z)
        x = r * math.cos(phi)
        y = r * math.sin(phi)
        pts.extend([(x, y, z), (-x, -y, z), (x, -y, -z), (-x, y, -z)])
    assert len(pts) == 30
    return pair_lengths(pts)


def _ih_icosidodecahedron_30() -> list[float]:
    """Exact Archimedean icosidodecahedron I_h (order 120, 60 edges of length 1/phi)."""
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    pts: list[tuple[float, float, float]] = [
        (1.0, 0.0, 0.0), (-1.0, 0.0, 0.0),
        (0.0, 1.0, 0.0), (0.0, -1.0, 0.0),
        (0.0, 0.0, 1.0), (0.0, 0.0, -1.0),
    ]
    for sx in (-1.0, 1.0):
        for sy in (-1.0, 1.0):
            for sz in (-1.0, 1.0):
                x, y, z = sx / (2.0 * phi), sy * 0.5, sz * (phi / 2.0)
                pts.extend([(x, y, z), (y, z, x), (z, x, y)])
    assert len(pts) == 30
    return pair_lengths(pts)


def _d14d_30() -> list[float]:
    """Bicapped tetradecagonal antiprism D_14d (1 + 14 + 14 + 1 = 30)."""
    h = 0.44795978
    pts = (
        [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
        + _ring(h, 14, 0.0)
        + _ring(-h, 14, math.pi / 14.0)
    )
    assert len(pts) == 30
    return pair_lengths(pts)


def _d15d_30() -> list[float]:
    """Uncapped pentadecagonal antiprism D_15d (15 + 15 = 30)."""
    h = 0.46881178
    pts = _ring(h, 15, 0.0) + _ring(-h, 15, math.pi / 15.0)
    assert len(pts) == 30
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


def test_zn64_mass_scale_bounds_20kev_breakdown_and_900kev_hs() -> None:
    """Bare 64Zn, Z^3=27000, >21 keV ell_C breakdown, >12 keV Dirac, >889/>12.6 eV TW, <-900 keV HS."""
    ratio, eta, ha, ry = _zn64()
    assert 30**3 == 27000
    assert_abs_close(ratio, 116505.79, abs_tol=0.02)
    assert_abs_close(eta, 0.9999914168, abs_tol=5e-11)
    assert_abs_close(ha, 27.211153, abs_tol=5e-7)
    assert_abs_close(ry, 13.605576, abs_tol=5e-7)
    bohr_pm = (A0 * 1e12 / eta) / 30
    assert_abs_close(bohr_pm, 1.76394, abs_tol=5e-6)
    b1s_nr = 900 * ry
    assert_abs_close(-b1s_nr, -12245.01871, abs_tol=5e-5)

    # First sub-18.3 relativistic kinetic ceiling
    rel_ceil = 4 / (30 * CD.alpha)
    assert rel_ceil < 18.3
    assert_abs_close(rel_ceil, 18.2715, abs_tol=5e-5)

    # First >20 keV (>21 keV) breakdown and >1.7 keV 2s-2p shift at ell_C; first >150 eV at r_cl
    d1, split = hydrogenic_shifts(ry, eta, 30, CD.alpha)
    assert d1 > 21000.0 and split > 1700.0
    assert_abs_close(d1 / b1s_nr, 1.7513, abs_tol=5e-5)
    assert_abs_close(d1, 21445.3, abs_tol=0.2)
    assert_abs_close(split, 1787.1, abs_tol=0.2)

    d1, split = hydrogenic_shifts(ry, eta, 30, CD.alpha**2)
    assert d1 > 150.0
    assert_abs_close(d1, 156.494, abs_tol=0.002)
    assert_abs_close(split, 13.0412, abs_tol=2e-4)

    d1, split = hydrogenic_shifts(ry, eta, 30, CD.lambda_q)
    assert_abs_close(d1, 7.67e-20, abs_tol=0.01e-20)
    assert_abs_close(split, 6.39e-21, abs_tol=0.01e-21)

    # Nonperturbative Temple--Weinstein comparison floors: >889 eV (ell_C) and >12.6 eV (r_cl)
    pw_c, lb_c = comparison_lower(b1s_nr, 30, eta, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 30, eta, CD.alpha**2)
    assert pw_c < 0.75
    assert lb_c > 880.0 and lb_r > 12.6
    assert_abs_close(pw_c, 0.141563, abs_tol=5e-6)
    assert_abs_close(lb_c, 889.35, abs_tol=0.02)
    assert_abs_close(pw_r, 1.03304e-3, abs_tol=5e-7)
    assert_abs_close(lb_r, 12.6130, abs_tol=2e-4)

    # First >12 keV Dirac 1s_1/2 binding threshold and >9.3 keV Lyman-alpha doublet
    b1 = dirac_binding(CD, 30, eta, 1, 0.5)
    b2s = dirac_binding(CD, 30, eta, 2, 0.5)
    b2p = dirac_binding(CD, 30, eta, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 12000.0
    assert_abs_close(b1, 12395.357778, abs_tol=5e-6)
    assert_abs_close(b1 - NIST["Zn_I30"].value, 6.4151, abs_tol=5e-4)
    assert lb_r > (b1 - NIST["Zn_I30"].value)
    assert_abs_close(b2s, 3108.29305, abs_tol=5e-5)
    assert_abs_close(b2p, 3070.47967, abs_tol=5e-5)
    assert_abs_close(b2s - b2p, 37.81338, abs_tol=5e-5)
    assert_abs_close(hc / (b1 - b2p), 0.13296, abs_tol=5e-6)
    assert_abs_close(hc / (b1 - b2s), 0.13350, abs_tol=5e-6)

    # First <-900 keV relativistic Herbst--Salpeter multi-electron floor
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1 - math.sqrt(1 - (math.pi * 30 * CD.alpha / 2) ** 2))
    assert 30 * hs_1 / 1000 < -900.0
    assert_abs_close(hs_1, -31163.92, abs_tol=0.02)
    assert_abs_close(30 * hs_1 / 1000, -934.918, abs_tol=0.002)


def test_thirty_charge_polyhedra_and_negative_time_milestones() -> None:
    """D_2 minimizer, I_h icosidodecahedron inversion, D_15d >26% (|kappa|>1e-3), D_28h 56-pair & >5.0 drop."""
    d2_len = _d2_thomson_30()
    ih_len = _ih_icosidodecahedron_30()
    d14d_len = _d14d_30()
    d15d_len = _d15d_30()
    d28_grp = bipyramid_chords(28)

    assert sum(mult for mult, _ in d28_grp) == 435
    assert_abs_close(coulomb_lengths(d2_len), 359.60394590, abs_tol=2e-6)
    assert_abs_close(coulomb_lengths(ih_len), 361.31441690, abs_tol=2e-6)

    len_specs = {
        "D2": (d2_len, 11.98680, 1.09788, 0.69568, -119.96412, 29.391),
        "Ih": (ih_len, 12.04381, 1.09939, 0.67946, -119.96618, 29.358),
        "D14d": (d14d_len, 12.57358, 1.10004, 0.43770, -119.97738, 28.646),
        "D15d": (d15d_len, 12.94371, 1.09788, 0.40325, -120.01535, 28.538),
    }
    curvs: dict[str, float] = {}
    r_null = channel_null_radius(1.0, 0)
    for name, (lengths, c_exp, x_exp, d_exp, v_exp, c2_exp) in len_specs.items():
        assert len(lengths) == 435
        root, energy, curv, short = breathing_lengths(lengths, 30, left=0.85, right=1.30)
        assert_abs_close(coulomb_lengths(lengths) / 30, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.002)
        curvs[name] = curv
        if name == "D14d":
            pen_14 = (r_null - short) / r_null
            assert_abs_close(pen_14, 0.1980, abs_tol=3e-4)
            assert_abs_close(channel_omega(1.0, short), -0.127516, abs_tol=5e-6)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -5.3084e-4, abs_tol=5e-8)
        if name == "D15d":
            # First >25% (+26.11%) and |kappa| > 1e-3 non-bipyramid negative-time breach!
            pen_15 = (r_null - short) / r_null
            om_15 = channel_omega(1.0, short)
            kap_15 = float(kappa(channel_beta(1.0, short)))
            assert pen_15 > 0.25 and kap_15 < -1e-3 and curv < curvs["D2"]
            assert_abs_close(pen_15, 0.2611, abs_tol=3e-4)
            assert_abs_close(om_15, -0.175593, abs_tol=5e-6)
            assert_abs_close(kap_15, -1.2829e-3, abs_tol=5e-7)

    # Octacosagonal bipyramid D_28h: 56 double-shell pairs, first |Omega_2| > 0.10, first >5.0 (>17%) drop!
    root_28, e_28, curv_28, short_28 = breathing_groups(d28_grp, 30, left=0.85, right=1.30)
    assert_abs_close(coulomb_groups(d28_grp) / 30, 15.71788, abs_tol=5e-5)
    assert_abs_close(root_28, 1.02926, abs_tol=5e-5)
    assert_abs_close(short_28, 0.23048, abs_tol=5e-5)
    assert_abs_close(e_28, -120.53905, abs_tol=5e-5)
    assert_abs_close(curv_28, 24.367, abs_tol=0.002)
    assert curvs["D2"] - curv_28 > 5.0
    assert_abs_close(curv_28 - curvs["D2"], -5.024, abs_tol=0.005)
    assert_abs_close((r_null - short_28) / r_null, 0.5777, abs_tol=5e-4)
    beta_1 = channel_beta(1.0, short_28)
    assert_abs_close(beta_1, 2.093230, abs_tol=5e-6)
    assert_abs_close(channel_omega(1.0, short_28), -0.498991, abs_tol=5e-6)
    assert_abs_close(float(kappa(beta_1)), -1.5819e-2, abs_tol=5e-6)

    # Second-neighbor chords cross |Omega_E| > 0.10 and |kappa| > 2.7e-4 for the first time!
    d2_28 = 2.0 * math.sin(2.0 * math.pi / 28.0) * root_28
    assert_abs_close(d2_28, 0.458062, abs_tol=5e-6)
    assert_abs_close((r_null - d2_28) / r_null, 0.1607, abs_tol=2e-4)
    beta_2 = channel_beta(1.0, d2_28)
    om_2 = channel_omega(1.0, d2_28)
    kap_2 = float(kappa(beta_2))
    assert om_2 < -0.10 and kap_2 < -2.7e-4
    assert_abs_close(beta_2, 1.671936, abs_tol=5e-6)
    assert_abs_close(om_2, -0.100967, abs_tol=5e-6)
    assert_abs_close(kap_2, -2.7469e-4, abs_tol=5e-8)

    # Complete five-way signed-well inversion across all ten pairs
    f_d2 = lambda x: energy_lengths(x, d2_len, 30)
    f_ih = lambda x: energy_lengths(x, ih_len, 30)
    f_d14d = lambda x: energy_lengths(x, d14d_len, 30)
    f_d15d = lambda x: energy_lengths(x, d15d_len, 30)
    f_d28h = lambda x: energy_groups(x, d28_grp, 30)

    crossings = [
        (f_d2, f_ih, 2.2, 3.1, 2.67255),
        (f_d2, f_d14d, 1.8, 2.5, 2.14947),
        (f_d2, f_d15d, 1.6, 2.2, 1.87057),
        (f_d2, f_d28h, 1.3, 1.7, 1.48297),
        (f_ih, f_d14d, 1.8, 2.4, 2.05587),
        (f_ih, f_d15d, 1.5, 2.1, 1.79304),
        (f_ih, f_d28h, 1.3, 1.7, 1.47029),
        (f_d14d, f_d15d, 1.4, 1.8, 1.58571),
        (f_d14d, f_d28h, 1.3, 1.7, 1.44508),
        (f_d15d, f_d28h, 1.3, 1.7, 1.43289),
    ]
    for f1, f2, lo, hi, x_exp in crossings:
        assert_abs_close(brent(lambda x: f1(x) - f2(x), lo, hi), x_exp, abs_tol=2e-4)


def test_hylleraas_witnesses_and_soft_xray() -> None:
    """Zn XXIX rational Hylleraas witnesses, first >4 eV (+4.026 eV) 2^3P < 2^1S crossing, >8.8 keV w/i/f."""
    ratio, eta, _, _ = _zn64()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4 * kinetic * overlap)

    e1 = scaled(1, 1, -475 / 8)
    e3 = scaled(8343653 / 8000000, 8252369 / 8000000, -492702427 / 8000000)
    e6 = scaled(19085731 / 16000000, 3609497 / 3200000, -1101997403 / 16000000)
    assert_abs_close(e1, -881.347656, abs_tol=5e-7)
    assert_abs_close(e3, -881.403029, abs_tol=5e-7)
    assert_abs_close(e6, -881.405310, abs_tol=5e-7)
    i29 = (-900.0 / 2.0 - e6) * HA
    assert_abs_close(i29, 11739.136, abs_tol=0.002)
    mp_mev = (1 / ratio) * 4.1224 * HA * 1000
    assert_abs_close(mp_mev, 0.9628, abs_tol=0.0005)
    assert_abs_close(i29 * eta - mp_mev / 1000, 11739.035, abs_tol=0.002)
    crossing_ev = (-555.64553 - (-555.79348)) * HA
    assert crossing_ev > 4.0
    assert_abs_close(crossing_ev, 4.026, abs_tol=0.002)
    for excited, printed in ((-554.85034, 0.1395), (-555.79348, 0.1399), (-556.90423, 0.1404)):
        assert_abs_close(hc / ((excited - e6) * HA), printed, abs_tol=1e-4)


def test_secular_cliffs_coronal_stark_hyperfine_and_dispersion() -> None:
    """Pauli 3:2:1:0, Zn I {4s^2,4p^2} CI, sub-1.35 cliff, 15-el [Zn XIV], Stark, 67Zn HFS, C6."""
    _, _, ha, _ = _zn64()
    # 3:2:1:0 cationic Pauli ladder and Zn14+ 0:0:1 selective 1S0 CI
    assert_abs_close((-52.00318 - secular_lower(-52.00318, -48.53898, 0.37039)) * ha, 2.8248, abs_tol=5e-4)
    assert_abs_close((-74.39286 - secular_lower(-74.39286, -70.85978, 0.24693)) * ha, 1.8656, abs_tol=5e-4)
    assert_abs_close((-95.31721 - secular_lower(-95.31721, -91.71526, 0.12346)) * ha, 0.9240, abs_tol=5e-4)
    assert_abs_close((-131.77269 - secular_lower(-131.77269, -128.03299, 0.37039)) * ha, 2.6272, abs_tol=5e-4)

    # Neutral Zn I pseudo-alkaline-earth 2x2 {3d^10 4s^2, 3d^10 4p^2} ^1S_0 static CI
    gain_zn_rel = (-1777.844336 - secular_lower(-1777.844336, -1777.472151, 0.00867)) * ha
    assert_abs_close(gain_zn_rel, 0.5988, abs_tol=0.002)
    gain_zn_froz = (-0.86156 - secular_lower(-0.86156, -0.48719, 0.01256)) * ha
    assert_abs_close(gain_zn_froz, 0.8429, abs_tol=0.001)

    # Quadruple shell cliffs (first sub-1.35 M -> 3d cliff + closed-3d^10 I3/I2 wall!)
    assert_abs_close(NIST["Zn_I29"].value / NIST["Zn_I28"].value, 4.2649, abs_tol=0.001)
    assert_abs_close(NIST["Zn_I21"].value / NIST["Zn_I20"].value, 2.5046, abs_tol=0.001)
    assert NIST["Zn_I13"].value / NIST["Zn_I12"].value < 1.35
    assert_abs_close(NIST["Zn_I13"].value / NIST["Zn_I12"].value, 1.3436, abs_tol=0.001)
    assert_abs_close(NIST["Zn_I3"].value / NIST["Zn_I2"].value, 2.2112, abs_tol=0.001)
    assert_abs_close(NIST["Zn_I2"].value / NIST["Zn_I1"].value, 1.9123, abs_tol=0.001)

    # Fifteen-element parameter-free [Zn XIV] 3p^5 coronal line (-0.837% vs 34217 cm^-1)
    assert_abs_close(1.5 * (22677.91 - 6 * 9.569), 33930.74, abs_tol=0.05)

    # Complete SIX-STAGE cationic Pauli--Stark tensor sign law: (+, -, 0, +, -, 0)
    a2_zn17 = (0.1424 - 0.0893) / 3
    a2_zn16 = (0.1153 - 0.1677) / 3
    a2_zn14 = (0.1798 - 0.1327) / 3
    a2_zn13 = (0.1694 - 0.2187) / 3
    assert a2_zn17 > 0 > a2_zn16
    assert a2_zn14 > 0 > a2_zn13
    assert_abs_close(a2_zn17, 0.0177, abs_tol=5e-4)
    assert_abs_close(a2_zn16, -0.0175, abs_tol=5e-4)
    assert_abs_close(a2_zn14, 0.0157, abs_tol=5e-4)
    assert_abs_close(a2_zn13, -0.0165, abs_tol=5e-4)

    # Zn XII quantum defects (Z_c = 12)
    for (n_q, t_ha), qd_exp in (
        ((3, 11.31303), 0.477),
        ((4, 6.98585), 0.790),
        ((4, 6.39035), 0.643),
        ((4, 5.43870), 0.362),
        ((5, 4.02369), 0.770),
        ((5, 3.74301), 0.614),
    ):
        assert_abs_close(n_q - 12 / math.sqrt(2 * t_ha), qd_exp, abs_tol=5e-4)

    # 67Zn magnetic-dipole and electric-quadrupole hyperfine structure
    # (I = 5/2^-, mu_67 = +0.875479 mu_N, Q_67 = +0.150 b > 0)
    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2 * CD.mp)
    pref_c = (2 * CD.mu_0 / (3 * CD.h_planck)) * 2 * mu_b * (0.875479 * mu_n / 2.5) / (A0**3) / 1e6
    pref_orb = (CD.mu_0 / (4 * math.pi * CD.h_planck)) * 2 * mu_b * (0.875479 * mu_n / 2.5) / (A0**3) / 1e6
    pref_b = (CD.hartree_j / CD.h_planck) * (0.150e-28 / (A0**2)) / 1e6

    # Zn+ (3d^10 4s ^2S_1/2): giant L=0 pure Fermi contact (+351.64 T)
    assert_abs_close(pref_c * 5.99641, +1678.47, abs_tol=0.05)
    assert_abs_close(pref_c * 6.70676, +1877.30, abs_tol=0.05)
    assert_abs_close((2 * CD.mu_0 / 3) * mu_b * 6.70676 / (A0**3), +351.64, abs_tol=0.05)

    # Metastable 67Zn I* (4s4p ^3P_2, ^3P_1) vs Lurio (1962): B flips sign (+28.35 vs -14.17 MHz)!
    a_s_3p = pref_c * 5.54667
    a_p_3p = pref_orb * 2.0109
    assert_abs_close(0.25 * a_s_3p + 0.4 * a_p_3p, +415.02, abs_tol=0.05)
    assert_abs_close(0.25 * a_s_3p + 1.0 * a_p_3p, +455.33, abs_tol=0.05)
    assert_abs_close(+0.4 * pref_b * 2.0109, +28.35, abs_tol=0.05)
    assert_abs_close(-0.2 * pref_b * 2.0109, -14.17, abs_tol=0.05)

    # Zn3+ (3d^9 ^2D_5/2): negative quadrupole B < 0 (opposite to Cu since Q_67Zn > 0!)
    a_d0 = pref_orb * 10.3442
    assert_abs_close((4.0 / 5.0) * a_d0 - (4.0 / 35.0) * a_d0 + pref_c * (-0.33529), +143.14, abs_tol=0.05)
    assert_abs_close(-(4.0 / 7.0) * pref_b * 10.3442, -208.33, abs_tol=0.05)

    # Opposite-sign pure core-polarization Zn7+ (3d^5 ^6S_5/2)
    assert_abs_close(pref_c * (-1.44786 / 5.0), -81.05, abs_tol=0.05)
    assert_abs_close((2 * CD.mu_0 / 3) * mu_b * (-1.44786) / (A0**3), -75.91, abs_tol=0.05)

    # London dispersion, chemical hardness (EA <= 0), Van Vleck >10000 K, and Langevin diamagnetism
    assert_abs_close(0.75 * 0.21299 * 38.67**2, 238.9, abs_tol=0.5)
    assert_abs_close(NIST["Zn_I1"].value / 2, 4.697, abs_tol=0.001)
    hc_kb = CD.h_planck * CD.c_light * 100.0 / CD.k_b
    assert 34217.0 * hc_kb / 4.7385 > 10000.0
    assert_abs_close(34217.0 * hc_kb / 4.7385, 10389.5, abs_tol=1.0)

    for sr2, chi_cgs in (
        (0.40392, -0.32),
        (1.14848, -0.91),
        (3.84591, -3.05),
        (14.72281, -11.66),
        (35.02750, -27.74),
    ):
        chi_si = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6 * CD.me) * sr2 * A0**2
        assert_abs_close(chi_si / (4 * math.pi) * 1e12, chi_cgs, abs_tol=0.01)


def test_dimers_rotors_and_complete_hcp_empty_core_restoration() -> None:
    """Zn2 van der Waals collapse, ZnH/ZnO rotors, and z=12 breakdown vs z=2 restoration in HCP Zn."""
    _, _, ha64, _ = _zn64()
    r_zn2 = 4.19e-10 / A0
    assert_abs_close(r_zn2, 7.9180, abs_tol=5e-4)
    assert_abs_close(_overlap4s(1.5080 * r_zn2), 0.0755, abs_tol=5e-4)

    m64 = 63.92914178 * CD.u_amu
    m1h = 1.007825032 * CD.u_amu
    m16 = 15.994914619 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m64 / 2) * (4.19e-10) ** 2), 0.03004, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m64 * m1h / (m64 + m1h)) * (1.5949e-10) ** 2), 6.67940, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m64 * m16 / (m64 + m16)) * (1.7047e-10) ** 2), 0.45342, abs_tol=5e-5)

    # (A) z=12 Argon-core breakdown (I1+...+I12 = 1651.25 eV -> E_coh* = -717.92 eV)
    i_sum_12 = sum(NIST[f"Zn_I{k}"].value for k in range(1, 13))
    assert_abs_close(i_sum_12, 1651.25489, abs_tol=0.001)
    rows_z12 = {
        0.9245: (1.104, 2.419, -717.923, 4382.81, 41.15),
        1.3095: (1.455, 3.189, -922.238, 1537.78, 23.67),
        1.3104: (1.456, 3.191, -922.616, 1534.41, 23.65),
    }
    for rc, (rs_p, a_p, ecoh_p, b_p, ef_p) in rows_z12.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 12, MADELUNG_HCP), 0.6, 5.0)
        energy = empty_core(rs, rc, 12, MADELUNG_HCP)
        ecoh = -i_sum_12 - 12.0 * energy * ha64
        v_at = (4.0 * math.pi / 3.0) * 12.0 * ((rs * A0 * 1e10) ** 3)
        a_hcp = (math.sqrt(2.0) * v_at) ** (1.0 / 3.0)
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 12, MADELUNG_HCP))
        fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * ha64
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(a_hcp, a_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.05)
        assert_abs_close(modulus, b_p, abs_tol=0.3)
        assert_abs_close(fermi, ef_p, abs_tol=0.02)
        assert empty_core_second(rs, rc, 12, MADELUNG_HCP) > 0

    # (B) z=2 Closed-3d^10 core complete restoration (Zn2+ core vs I1+I2 = 27.35859 eV!)
    # Zero-parameter E_coh* = +1.813 eV exceeds obs +1.35 eV -> d-band surplus vanishes completely!
    i_sum_2 = NIST["Zn_I1"].value + NIST["Zn_I2"].value
    assert_abs_close(i_sum_2, 27.35859, abs_tol=1e-4)
    rows_z2 = {
        0.9765: (2.192, 2.644, +1.813, 95.60, 10.43),
        1.4503: (2.876, 3.470, -4.024, 35.37, 6.06),
        1.7826: (3.364, 4.059, -6.924, 19.73, 4.43),
        1.9530: (3.615, 4.362, -8.148, 15.06, 3.83),
    }
    for rc, (rs_p, a_p, ecoh_p, b_p, ef_p) in rows_z2.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 2, MADELUNG_HCP), 1.0, 8.0)
        energy = empty_core(rs, rc, 2, MADELUNG_HCP)
        ecoh = -i_sum_2 - 2.0 * energy * ha64
        v_at = (4.0 * math.pi / 3.0) * 2.0 * ((rs * A0 * 1e10) ** 3)
        a_hcp = (math.sqrt(2.0) * v_at) ** (1.0 / 3.0)
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 2, MADELUNG_HCP))
        fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * ha64
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(a_hcp, a_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.005)
        assert_abs_close(modulus, b_p, abs_tol=0.05)
        assert_abs_close(fermi, ef_p, abs_tol=0.01)
        assert empty_core_second(rs, rc, 2, MADELUNG_HCP) > 0

    # Observed room-temperature diamagnetic HCP Zn divalent Fermi sea (z = 2, c/a = 1.8563)
    a_m = 2.6649e-10
    c_m = 4.9468e-10
    assert_abs_close(c_m / a_m, 1.8563, abs_tol=1e-4)
    v_atom = (math.sqrt(3.0) / 4.0) * (a_m**2) * c_m
    n_e = 2.0 / v_atom
    rho_nat = 65.38 * CD.u_amu / v_atom
    rs = (3 / (4 * math.pi * n_e)) ** (1 / 3) / A0
    fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * HA
    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    chi_p = CD.mu_0 * mu_b**2 * 1.5 * n_e / (fermi * CD.e_charge)
    assert_abs_close(n_e, 1.3147e29, abs_tol=0.005e29)
    assert_abs_close(rho_nat, 7136.9, abs_tol=1.0)
    assert_abs_close(rs, 2.305, abs_tol=0.001)
    assert_abs_close(fermi, 9.428, abs_tol=0.002)
    assert_abs_close(chi_p, 1.411e-5, abs_tol=0.02e-5)
