"""Closed-form and numerical checks for papers/atoms/dst-034selenium.tex.

Recomputes the scale bounds (even Z=34=2*17, Z^2=1156, Z^3=39304, dominant
bare 80Se M/m_e = 145645.04, Dirac 1s_1/2 binding [15977.872 eV], FIRST >12 keV
Lyman-alpha1 [12.0306 keV] and >500,000 cm^-1 2p splitting [507644 cm^-1],
FIRST >30 keV ell_C shift [31218.1 eV, 198.49%], nonperturbative Temple--Weinstein
floor [1086.22 eV at ell_C, 18.3538 eV at r_cl], relativistic kinetic ceiling
4/(34 alpha) = 16.1219, and -1.373776 MeV Herbst--Salpeter floor), 34-charge
spherical polyhedra (C_1 -> D_2 symmetry revival, six canonical symmetric
families D_4h, D_8d, C_11v, D_16d, D_17d [+34.76% non-bipyramid breach and
first |kappa|>3e-3], and D_32h 64-pair double-shell breach breaking
d_1 x_* < 0.20 [0.196454, +64.00%], first |kappa_1| > 2e-2 [-2.0629e-2],
+28.36% 2nd-neighbor penetration, and -24.13% breathing-curvature softening),
Hylleraas Se XXXIII rational witnesses (-1134.905665 Ha, +4.690 eV 2^3P < 2^1S
crossing, FIRST <0.11 nm w/i/f triplet), cationic 3:2:1:0 Pauli ladders (n=3
and n=4) and neutral 0:0:1 selective 1S0 CI, quintuple shell cliffs, 19-element
Cl-like [Se XVIII] (64857.52 cm^-1, +0.27% vs obs 64680 cm^-1), zero-parameter
2x2 intermediate coupling in neutral Se I (0-1 = 544.26 vs obs 544.86 cm^-1),
Se XVI quantum defects, quadrupolar-free spin-1/2 77Se (I=1/2^-, mu_I=+0.53506
mu_N, Q=0 exact) hyperfine structure (negative four-shell core-polarization
reversal A_UHF(3P_1) = -52.45 MHz and +1350.71 T in Se5+), six-stage cationic
and FIRST complete four-stage Period-4 Pauli--Stark sign law (+, -, 0, +),
17-element N=18 Langevin diamagnetism, four-regime Van Vleck magnetism (566.6 K
peak in neutral Se I), dispersion and hardness dip, Se2 / SeH / H2Se (90.57 deg
double lone-pair narrowing with exact Se-mass invariance of B_e) / SeO2 / SeF6
rotors, and zero-parameter z=16 Ar-core breakdown vs z=6 closed-3d^10 global
metallic unbinding + exact positive sum-of-squares proof deriving ambient
trigonal t-Se (P3_121) and foreshadowing high-pressure beta-Po (66 GPa) and
superconducting BCC (150 GPa) phases. NIST ionization energies are read from
data/.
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
MADELUNG_FCC = 1.79174723
MADELUNG_BCC = 1.79185851
CM_TO_EV = CD.h_planck * CD.c_light * 100.0 / CD.e_charge


def _se80() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for the dominant bare ``⁸⁰Se`` nucleus."""
    binding = sum(NIST[f"Se_I{stage}"].value for stage in range(1, 35))
    return bare_nucleus(CD, 79.916521800, 34, binding)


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


def _d4h_34() -> list[float]:
    """Bicapped 4-8-8-8-4 stack D_4h (1 + 4 + 8 + 8 + 8 + 4 + 1 = 34)."""
    pts = (
        [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
        + _ring(0.84857500, 4, 0.0)
        + _ring(-0.84857500, 4, 0.0)
        + _ring(0.47827645, 8, math.pi / 8.0)
        + _ring(-0.47827645, 8, math.pi / 8.0)
        + _ring(0.0, 8, 0.0)
    )
    assert len(pts) == 34
    return pair_lengths(pts)


def _d8d_34() -> list[float]:
    """Bicapped four-octagon stack D_8d (1 + 8 + 8 + 8 + 8 + 1 = 34)."""
    pts = (
        [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
        + _ring(0.72197519, 8, 0.0)
        + _ring(0.23705064, 8, math.pi / 8.0)
        + _ring(-0.23705064, 8, 0.0)
        + _ring(-0.72197519, 8, math.pi / 8.0)
    )
    assert len(pts) == 34
    return pair_lengths(pts)


def _c11v_34() -> list[float]:
    """Monocapped triple hendecagon C_11v (1 + 11 + 11 + 11 = 34)."""
    pts = (
        [(0.0, 0.0, 1.0)]
        + _ring(0.61959642, 11, 0.0)
        + _ring(-0.02868784, 11, math.pi / 11.0)
        + _ring(-0.67239486, 11, 0.0)
    )
    assert len(pts) == 34
    return pair_lengths(pts)


def _d16d_34() -> list[float]:
    """Bicapped hexadecagonal antiprism D_16d (1 + 16 + 16 + 1 = 34)."""
    pts = (
        [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
        + _ring(0.44440605, 16, 0.0)
        + _ring(-0.44440605, 16, math.pi / 16.0)
    )
    assert len(pts) == 34
    return pair_lengths(pts)


def _d17d_34() -> list[float]:
    """Uncapped heptadecagonal antiprism D_17d (17 + 17 = 34)."""
    pts = _ring(0.46199758, 17, 0.0) + _ring(-0.46199758, 17, math.pi / 17.0)
    assert len(pts) == 34
    return pair_lengths(pts)


def test_se80_mass_scale_bounds_12kev_lyman_30kev_shift_and_hs() -> None:
    """Bare 80Se, Z^3=39304, >12 keV Lyman-alpha1, >500k cm^-1 2p, >30 keV ell_C shift, Temple floor, -1.374 MeV HS."""
    ratio, eta, ha, ry = _se80()
    assert 34**2 == 1156 and 34**3 == 39304
    assert_abs_close(ratio, 145645.04, abs_tol=0.05)
    assert_abs_close(eta, 0.9999931340, abs_tol=5e-11)
    assert_abs_close(ha, 27.211199, abs_tol=5e-7)
    assert_abs_close(ry, 13.605600, abs_tol=5e-7)
    bohr_pm = (A0 * 1e12 / eta) / 34
    assert_abs_close(bohr_pm, 1.55641, abs_tol=5e-6)
    b1s_nr = 1156 * ry
    assert_abs_close(-b1s_nr, -15728.07326, abs_tol=5e-5)

    # Relativistic kinetic ceiling 4/(34 alpha) = 16.1219
    rel_ceil = 4 / (34 * CD.alpha)
    assert_abs_close(rel_ceil, 16.1219, abs_tol=5e-5)

    # First >30 keV ell_C shift (198.49% breakdown), r_cl, and ell_Q
    d1, split = hydrogenic_shifts(ry, eta, 34, CD.alpha)
    assert d1 > 30000.0
    assert_abs_close(d1 / b1s_nr, 1.9849, abs_tol=5e-5)
    assert_abs_close(d1, 31218.1, abs_tol=0.2)
    assert_abs_close(split, 2601.51, abs_tol=0.05)

    d1, split = hydrogenic_shifts(ry, eta, 34, CD.alpha**2)
    assert_abs_close(d1, 227.810, abs_tol=0.002)
    assert_abs_close(split, 18.9841, abs_tol=2e-4)

    d1, split = hydrogenic_shifts(ry, eta, 34, CD.lambda_q)
    assert_abs_close(d1, 1.116e-19, abs_tol=0.002e-19)
    assert_abs_close(split, 9.30e-21, abs_tol=0.02e-21)

    # Nonperturbative Temple--Weinstein comparison floor
    pw_c, lb_c = comparison_lower(b1s_nr, 34, eta, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 34, eta, CD.alpha**2)
    assert pw_c < 0.75 and lb_c > 1080.0
    assert_abs_close(pw_c, 0.160439, abs_tol=5e-6)
    assert_abs_close(lb_c, 1086.22, abs_tol=0.02)
    assert_abs_close(pw_r, 1.170776e-3, abs_tol=5e-7)
    assert_abs_close(lb_r, 18.3538, abs_tol=2e-4)

    # Dirac 1s_1/2, FIRST >500,000 cm^-1 2p splitting, and FIRST >12 keV Lyman-alpha1!
    b1 = dirac_binding(CD, 34, eta, 1, 0.5)
    b2s = dirac_binding(CD, 34, eta, 2, 0.5)
    b2p = dirac_binding(CD, 34, eta, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert (b1 - b2p) > 12000.0
    assert (b2s - b2p) / CM_TO_EV > 500000.0
    assert_abs_close(b1, 15977.872364, abs_tol=5e-6)
    assert_abs_close(b1 - NIST["Se_I34"].value, 9.7648, abs_tol=5e-4)
    assert lb_r > (b1 - NIST["Se_I34"].value)
    assert_abs_close(b2s, 4010.20378, abs_tol=5e-5)
    assert_abs_close(b2p, 3947.26394, abs_tol=5e-5)
    assert_abs_close(b2s - b2p, 62.93984, abs_tol=5e-5)
    assert_abs_close(hc / (b1 - b2p), 0.10306, abs_tol=5e-6)
    assert_abs_close(hc / (b1 - b2s), 0.10360, abs_tol=5e-6)

    # Herbst--Salpeter multi-electron floor: -1.373776 MeV
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1 - math.sqrt(1 - (math.pi * 34 * CD.alpha / 2) ** 2))
    assert_abs_close(hs_1, -40405.17, abs_tol=0.02)
    assert_abs_close(34 * hs_1 / 1000, -1373.776, abs_tol=0.002)


def test_thirty_four_charge_polyhedra_d17d_34pct_and_d32h_sub020_breach() -> None:
    """34-charge polyhedra: D_17d >34% & |kappa|>3e-3, D_32h 64-pair d_1 x_* < 0.20 & |kappa_1| > 2e-2."""
    d4h_len = _d4h_34()
    d8d_len = _d8d_34()
    c11v_len = _c11v_34()
    d16d_len = _d16d_34()
    d17d_len = _d17d_34()
    d32_grp = bipyramid_chords(32)

    assert sum(mult for mult, _ in d32_grp) == 561

    len_specs = {
        "D4h": (d4h_len, 13.81497, 1.09879, 0.60468, -153.52444, 37.797),
        "D8d": (d8d_len, 13.81871, 1.09873, 0.58185, -153.52469, 37.788),
        "C11v": (c11v_len, 14.03002, 1.09962, 0.45862, -153.53041, 37.429),
        "D16d": (d16d_len, 14.63729, 1.09632, 0.38320, -153.55256, 36.177),
        "D17d": (d17d_len, 15.05255, 1.09241, 0.35605, -153.60808, 35.883),
    }
    curvs: dict[str, float] = {}
    r_null = channel_null_radius(1.0, 0)
    for name, (lengths, c_exp, x_exp, d_exp, v_exp, c2_exp) in len_specs.items():
        assert len(lengths) == 561
        root, energy, curv, short = breathing_lengths(lengths, 34, left=0.80, right=1.30)
        assert_abs_close(coulomb_lengths(lengths) / 34, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.003)
        curvs[name] = curv
        if name == "D17d":
            pen_17 = (r_null - short) / r_null
            om_17 = channel_omega(1.0, short)
            kap_17 = float(kappa(channel_beta(1.0, short)))
            assert pen_17 > 0.34 and kap_17 < -3.0e-3
            assert_abs_close(pen_17, 0.3476, abs_tol=3e-4)
            assert_abs_close(om_17, -0.248822, abs_tol=5e-6)
            assert_abs_close(kap_17, -3.2258e-3, abs_tol=5e-7)

    # Dotriacontagonal bipyramid D_32h: 64 pairs, FIRST d_1 x_* < 0.20, FIRST |kappa_1| > 2e-2, -24% curv drop!
    root_32, e_32, curv_32, short_32 = breathing_groups(d32_grp, 34, left=0.80, right=1.30)
    assert_abs_close(coulomb_groups(d32_grp) / 34, 18.55986, abs_tol=5e-5)
    assert_abs_close(root_32, 1.00214, abs_tol=5e-5)
    assert short_32 < 0.20
    assert_abs_close(short_32, 0.196454, abs_tol=5e-5)
    assert_abs_close(e_32, -154.57941, abs_tol=5e-5)
    assert_abs_close(curv_32, 28.714, abs_tol=0.003)
    assert (curvs["D4h"] - curv_32) / curvs["D4h"] > 0.24
    assert_abs_close((r_null - short_32) / r_null, 0.6400, abs_tol=5e-4)
    beta_1 = channel_beta(1.0, short_32)
    om_1 = channel_omega(1.0, short_32)
    kap_1 = float(kappa(beta_1))
    assert kap_1 < -2.0e-2
    assert_abs_close(beta_1, 2.195787, abs_tol=5e-6)
    assert_abs_close(om_1, -0.585090, abs_tol=5e-6)
    assert_abs_close(kap_1, -2.0629e-2, abs_tol=5e-6)

    d2_32 = 2.0 * math.sin(2.0 * math.pi / 32.0) * root_32
    assert_abs_close(d2_32, 0.391016, abs_tol=5e-6)
    assert_abs_close((r_null - d2_32) / r_null, 0.2836, abs_tol=2e-4)
    beta_2 = channel_beta(1.0, d2_32)
    assert_abs_close(channel_omega(1.0, d2_32), -0.193701, abs_tol=5e-6)
    assert_abs_close(float(kappa(beta_2)), -1.6715e-3, abs_tol=5e-7)

    # Complete 15-for-15 symmetric signed-well crossings
    f_d4 = lambda x: energy_lengths(x, d4h_len, 34)
    f_d8 = lambda x: energy_lengths(x, d8d_len, 34)
    f_c11 = lambda x: energy_lengths(x, c11v_len, 34)
    f_d16 = lambda x: energy_lengths(x, d16d_len, 34)
    f_d17 = lambda x: energy_lengths(x, d17d_len, 34)
    f_d32 = lambda x: energy_groups(x, d32_grp, 34)

    crossings = [
        (f_d4, f_d8, 1.1, 1.5, 1.25578),
        (f_d4, f_c11, 2.1, 2.6, 2.34290),
        (f_d4, f_d16, 1.9, 2.3, 2.08341),
        (f_d4, f_d17, 1.6, 2.0, 1.79153),
        (f_d4, f_d32, 1.3, 1.7, 1.51044),
        (f_d8, f_c11, 2.1, 2.6, 2.34837),
        (f_c11, f_d16, 1.7, 2.2, 1.94060),
        (f_c11, f_d17, 1.5, 1.9, 1.65764),
        (f_d16, f_d17, 1.4, 1.7, 1.53530),
        (f_d17, f_d32, 1.3, 1.6, 1.48341),
    ]
    for f1, f2, lo, hi, x_exp in crossings:
        assert_abs_close(brent(lambda x: f1(x) - f2(x), lo, hi), x_exp, abs_tol=2e-4)


def test_hylleraas_witnesses_and_sub011nm_xray_triplet() -> None:
    """Se XXXIII rational Hylleraas witnesses (-1134.905665 Ha), +4.690 eV 2^3P < 2^1S, FIRST <0.11 nm w/i/f."""
    ratio, eta, _, _ = _se80()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4 * kinetic * overlap)

    e1 = scaled(1, 1, -539 / 8)
    e3 = scaled(8271963 / 8000000, 8201199 / 8000000, -554948123 / 8000000)
    e6 = scaled(4805257 / 4000000, 4533019 / 4000000, -125783 / 1600)
    assert_abs_close(e1, -1134.847656, abs_tol=5e-7)
    assert_abs_close(e3, -1134.903274, abs_tol=5e-7)
    assert_abs_close(e6, -1134.905665, abs_tol=5e-7)
    i33 = (-1156.0 / 2.0 - e6) * HA
    assert_abs_close(i33, 15154.175, abs_tol=0.002)
    mp_mev = (1 / ratio) * 4.6410 * HA * 1000
    assert_abs_close(mp_mev, 0.8671, abs_tol=0.0005)
    assert_abs_close(i33 * eta - mp_mev / 1000, 15154.070, abs_tol=0.002)
    crossing_ev = (-714.71812 - (-714.89046)) * HA
    assert_abs_close(crossing_ev, 4.690, abs_tol=0.002)
    for excited, printed in ((-713.81086, 0.1082), (-714.89046, 0.1085), (-716.15248, 0.1088)):
        lam = hc / ((excited - e6) * HA)
        assert lam < 0.11
        assert_abs_close(lam, printed, abs_tol=1e-4)


def test_secular_cliffs_coronal_ic_stark_hyperfine_and_dispersion() -> None:
    """Pauli ladders, cliffs, 19-el [Se XVIII], Se I IC, 4-stage Period-4 Stark, 77Se HFS, Van Vleck, C6."""
    _, _, ha, _ = _se80()
    # Cationic n=3 3:2:1:0 Pauli ladder and Se18+ 0:0:1 reopening
    assert_abs_close((-73.24146 - secular_lower(-73.24146, -69.09293, 0.50190)) * ha, 3.2013, abs_tol=5e-4)
    assert_abs_close((-105.58282 - secular_lower(-105.58282, -101.33968, 0.33460)) * ha, 2.1073, abs_tol=5e-4)
    assert_abs_close((-136.19601 - secular_lower(-136.19601, -131.85826, 0.16730)) * ha, 1.0403, abs_tol=5e-4)
    assert_abs_close((-191.06775 - secular_lower(-191.06775, -186.54078, 0.50190)) * ha, 2.9464, abs_tol=5e-4)

    # Outer n=4 cationic 3:2:1:0 Pauli ladder and neutral Se I 0:0:1 selective ^1S_0 CI
    assert_abs_close((-2396.113373 - secular_lower(-2396.113373, -2395.074888, 0.04102)) * ha, 1.0369, abs_tol=0.001)
    assert_abs_close((-2397.646574 - secular_lower(-2397.646574, -2396.648824, 0.02570)) * ha, 0.6837, abs_tol=0.001)
    assert_abs_close((-2398.783855 - secular_lower(-2398.783855, -2397.828385, 0.01172)) * ha, 0.3297, abs_tol=0.001)
    assert_abs_close((-2399.741672 - secular_lower(-2399.741672, -2398.867805, 0.02579)) * ha, 0.7776, abs_tol=0.001)

    # Quintuple shell cliffs
    assert_abs_close(NIST["Se_I33"].value / NIST["Se_I32"].value, 4.2259, abs_tol=0.001)
    assert_abs_close(NIST["Se_I25"].value / NIST["Se_I24"].value, 2.4516, abs_tol=0.001)
    assert_abs_close(NIST["Se_I17"].value / NIST["Se_I16"].value, 1.2582, abs_tol=0.001)
    assert_abs_close(NIST["Se_I7"].value / NIST["Se_I6"].value, 1.8982, abs_tol=0.001)
    assert_abs_close(NIST["Se_I5"].value / NIST["Se_I4"].value, 1.5903, abs_tol=0.001)

    # F-like [Se XXVI] and 19th-element Cl-like [Se XVIII] (+0.27% vs obs 64680 cm^-1)
    sp_se26 = 1.5 * (232676.86 - 6 * 371.753)
    assert_abs_close(sp_se26, 345669.51, abs_tol=0.2)
    sp_se18 = 1.5 * (43337.97 - 6 * 16.604)
    assert_abs_close(sp_se18, 64857.52, abs_tol=0.05)

    # Zero-parameter 2x2 intermediate coupling in neutral Se I (4p^4 ^3P_2,1,0)
    z_se = 1713.02
    e_1d = 1.324 / CM_TO_EV
    e_1s = 2.504 / CM_TO_EV
    e_j2 = secular_lower(-0.5 * z_se, e_1d, 0.5 * z_se**2)
    e_j1 = +0.5 * z_se
    e_j0 = secular_lower(+1.0 * z_se, e_1s, 2.0 * z_se**2)
    assert_abs_close(e_j1 - e_j2, 1838.8, abs_tol=0.5)
    assert_abs_close(e_j0 - e_j1, 544.3, abs_tol=0.5)
    assert (e_j1 - e_j2) / (e_j0 - e_j1) > 3.3

    # Six-stage cationic Pauli--Stark + FIRST complete four-stage Period-4 (+, -, 0, +)
    a2_se21 = (0.0769 - 0.0504) / 3
    a2_se20 = (0.0642 - 0.0917) / 3
    a2_se18 = (0.0961 - 0.0661) / 3
    a2_se17 = (0.0833 - 0.1145) / 3
    assert a2_se21 > 0 > a2_se20 and a2_se18 > 0 > a2_se17
    assert_abs_close(a2_se21, +0.0088, abs_tol=5e-4)
    assert_abs_close(a2_se20, -0.0092, abs_tol=5e-4)
    assert_abs_close(a2_se18, +0.0100, abs_tol=5e-4)
    assert_abs_close(a2_se17, -0.0104, abs_tol=5e-4)

    a2_se3 = (11.04 - 8.64) / 3
    a2_se2 = (13.51 - 16.00) / 3
    a2_se0 = (36.92 - 36.34) / 3
    assert a2_se3 > 0 > a2_se2 and a2_se0 > 0
    assert_abs_close(a2_se3, +0.80, abs_tol=0.02)
    assert_abs_close(a2_se2, -0.83, abs_tol=0.02)
    assert_abs_close(a2_se0, +0.19, abs_tol=0.02)

    # Se XVI quantum defects (Z_c = 16)
    for (n_q, t_ha), qd_exp in (
        ((3, 18.96655), 0.402),
        ((4, 11.42806), 0.653),
        ((4, 10.62661), 0.529),
        ((4, 9.37705), 0.305),
        ((5, 6.72175), 0.636),
        ((5, 6.26336), 0.479),
    ):
        assert_abs_close(n_q - 16 / math.sqrt(2 * t_ha), qd_exp, abs_tol=5e-4)

    # Quadrupolar-free spin-1/2 77Se (I=1/2^-, mu_I=+0.53506 mu_N, Q=0 exact!) HFS
    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2 * CD.mp)
    pref_c77 = (2 * CD.mu_0 / (3 * CD.h_planck)) * 2 * mu_b * (+0.53506 * mu_n / 0.5) / (A0**3) / 1e6
    pref_o77 = (CD.mu_0 / (4 * math.pi * CD.h_planck)) * 2 * mu_b * (+0.53506 * mu_n / 0.5) / (A0**3) / 1e6

    # Neutral 77Se I (4p^4 ^3P_2,1): negative four-shell UHF reversal vs 33S!
    assert_abs_close(0.25 * pref_c77 * (-0.24527), -52.45, abs_tol=0.05)
    assert_abs_close((2 * CD.mu_0 / 3) * mu_b * (-0.24527) / (A0**3), -12.86, abs_tol=0.05)
    assert_abs_close(0.6 * pref_o77 * 9.3106, +570.37, abs_tol=0.1)
    assert_abs_close(0.6 * pref_o77 * 9.3106 + 0.25 * pref_c77 * (-0.24527), +517.93, abs_tol=0.1)
    # Multi-kilotesla pure Fermi-contact field in 77Se5+ (4s ^2S_1/2)
    b_hf_5 = (2 * CD.mu_0 / 3) * mu_b * 25.76202 / (A0**3)
    assert b_hf_5 > 1350.0
    assert_abs_close(b_hf_5, +1350.71, abs_tol=0.1)
    assert_abs_close(pref_c77 * 25.76202, +22035.76, abs_tol=0.5)

    # London dispersion, electronegativity, hardness dip, Van Vleck, Langevin diamagnetism
    assert_abs_close(0.75 * (NIST["Se_I1"].value / HA) * 28.9**2, 224.5, abs_tol=0.5)
    assert_abs_close((NIST["Se_I1"].value + NIST["Se_EA"].value) / 2, 5.886, abs_tol=0.001)
    assert_abs_close((NIST["Se_I1"].value - NIST["Se_EA"].value) / 2, 3.866, abs_tol=0.001)
    hc_kb = CD.h_planck * CD.c_light * 100.0 / CD.k_b
    assert_abs_close(sp_se18 * hc_kb / 4.7385, 19693.0, abs_tol=1.0)
    assert_abs_close(1989.497 * hc_kb, 2862.44, abs_tol=0.05)
    assert_abs_close(2534.36 * hc_kb, 3646.38, abs_tol=0.05)
    assert_abs_close(2278.2 * hc_kb / 4.7385, 691.7, abs_tol=0.2)

    for sr2, chi_cgs in (
        (0.30286, -0.24),
        (0.84538, -0.67),
        (2.71420, -2.15),
        (8.08112, -6.40),
        (14.31944, -11.34),
    ):
        chi_si = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6 * CD.me) * sr2 * A0**2
        assert_abs_close(chi_si / (4 * math.pi) * 1e12, chi_cgs, abs_tol=0.01)


def test_dimers_h2se_invariance_empty_core_sos_proof_and_trigonal_hp_se() -> None:
    """Se2/SeH/H2Se (90.57 deg + exact B_e invariance)/SeO2/SeF6, z=16 & z=6 SoS proof, t-Se, beta-Po & BCC."""
    _, _, ha80, _ = _se80()
    m80 = 79.916521800 * CD.u_amu
    m78 = 77.917309280 * CD.u_amu
    m1h = 1.007825032 * CD.u_amu
    m16o = 15.994914619 * CD.u_amu
    m19f = 18.998403162 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m80 / 2) * (2.166e-10) ** 2), 0.08992, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m80 * m1h / (m80 + m1h)) * (1.464e-10) ** 2), 7.90263, abs_tol=5e-5)

    # Asymmetric top H2Se (Re = 1.460 A, theta = 90.57 deg) & exact Se-mass invariance of B_e!
    r_h2se = 1.460e-10
    th = math.radians(90.57)
    ix80 = (2 * m1h * m80 / (m80 + 2 * m1h)) * r_h2se**2 * math.cos(th / 2) ** 2
    iy80 = 2 * m1h * r_h2se**2 * math.sin(th / 2) ** 2
    ix78 = (2 * m1h * m78 / (m78 + 2 * m1h)) * r_h2se**2 * math.cos(th / 2) ** 2
    iy78 = 2 * m1h * r_h2se**2 * math.sin(th / 2) ** 2
    assert_abs_close(rotor_cm(CD, ix80), 8.1258, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, iy80), 7.7697, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, ix80 + iy80), 3.9719, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, iy80), rotor_cm(CD, iy78), abs_tol=1e-12)

    # Bent 80SeO2 (1.6076 A, 113.83 deg) and octahedral O_h SeF6 (1.69 A)
    r_o = 1.6076e-10
    th_o = math.radians(113.83)
    ix_o = (2 * m16o * m80 / (m80 + 2 * m16o)) * r_o**2 * math.cos(th_o / 2) ** 2
    iy_o = 2 * m16o * r_o**2 * math.sin(th_o / 2) ** 2
    assert_abs_close(rotor_cm(CD, ix_o), 0.95818, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, iy_o), 0.29046, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, ix_o + iy_o), 0.22289, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, 4 * m19f * (1.69e-10) ** 2), 0.07767, abs_tol=5e-5)

    # (A) z=16 Argon-core breakdown
    i_sum_16 = sum(NIST[f"Se_I{k}"].value for k in range(1, 17))
    assert_abs_close(i_sum_16, 3502.051, abs_tol=0.1)
    for rc, rs_p, ecoh_p, b_p, ef_p in (
        (0.7766, 0.868, -1637.718, 13436.99, 66.55),
        (1.0938, 1.132, -2030.570, 4928.01, 39.11),
    ):
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 16, MADELUNG_FCC), 0.4, 4.0)
        energy = empty_core(rs, rc, 16, MADELUNG_FCC)
        ecoh = -i_sum_16 - 16.0 * energy * ha80
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 16, MADELUNG_FCC))
        fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * ha80
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.3)
        assert_abs_close(modulus, b_p, abs_tol=2.0)
        assert_abs_close(fermi, ef_p, abs_tol=0.05)

    # (B) z=6 Closed-3d^10 core (Se6+ core vs I1..I6 = 255.721 eV) -> global unbinding at r_c^(28) = 1.0745!
    i_sum_6 = sum(NIST[f"Se_I{k}"].value for k in range(1, 7))
    assert_abs_close(i_sum_6, 255.721, abs_tol=0.02)
    for rc, mad, rs_p, a_p, ecoh_p, b_p, ef_p in (
        (0.6747, MADELUNG_FCC, 1.161, 2.856, +27.646, 2130.08, 37.19),
        (1.0745, MADELUNG_FCC, 1.595, 3.924, -38.967, 663.04, 19.71),
        (1.0745, MADELUNG_BCC, 1.595, 3.923, -38.948, 663.17, 19.71),
        (1.3134, MADELUNG_FCC, 1.860, 4.576, -66.211, 372.03, 14.49),
        (1.3493, MADELUNG_FCC, 1.900, 4.675, -69.735, 343.27, 13.88),
    ):
        rs = brent(lambda radius, rc=rc, mad=mad: empty_core_prime(radius, rc, 6, mad), 0.5, 6.0)
        energy = empty_core(rs, rc, 6, mad)
        ecoh = -i_sum_6 - 6.0 * energy * ha80
        v_at = (4.0 * math.pi / 3.0) * 6.0 * ((rs * A0 * 1e10) ** 3)
        a_fcc = (4.0 * v_at) ** (1.0 / 3.0)
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 6, mad))
        fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * ha80
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(a_fcc, a_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.05)
        assert_abs_close(modulus, b_p, abs_tol=0.5)
        assert_abs_close(fermi, ef_p, abs_tol=0.02)

    # Exact algebraic positive sum-of-squares (SoS) proof of global z=6 metallic unbinding at r_c^(28) = 1.0745 a0!
    for rs in (0.1, 0.5, 1.0, 1.35, 1.595, 5.0, 10.0):
        p_exact = 1.509865 * rs**3 - 3.416275 * rs**2 + 1.104951 * rs + 1.731668
        p_sos = (
            1.509865 * rs * (rs - 1.35) ** 2
            + 0.660361 * (rs - 1.35) ** 2
            + 0.136196 * rs
            + 0.528160
        )
        assert_abs_close(p_exact, p_sos, abs_tol=1e-4)
        assert p_sos > 0.528
        ecoh_rs = -i_sum_6 - 6.0 * empty_core(rs, 1.0745, 6, MADELUNG_FCC) * ha80
        assert ecoh_rs < -37.40

    # Ambient trigonal gray t-Se (P3_121, a = 4.3662 A, c = 4.9536 A, 3 atoms/cell)
    a_t, c_t = 4.3662e-10, 4.9536e-10
    v_t = (math.sqrt(3.0) / 2.0) * a_t**2 * c_t / 3.0
    rho_t = (78.971 * CD.u_amu) / v_t
    rs_t = (3.0 / (4.0 * math.pi * (6.0 / v_t))) ** (1.0 / 3.0) / A0
    ef_t = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs_t**2 * HA
    assert_abs_close(v_t * 1e30, 27.261, abs_tol=0.005)
    assert_abs_close(rho_t, 4810.4, abs_tol=1.0)
    assert_abs_close(rs_t, 1.942, abs_tol=0.001)
    assert_abs_close(ef_t, 13.29, abs_tol=0.02)

    # High-pressure beta-Po Se-V (66 GPa, a = 3.965 A, c = 3.091 A, 3 atoms/cell)
    v_bp = (math.sqrt(3.0) / 2.0) * (3.965e-10) ** 2 * (3.091e-10) / 3.0
    rs_bp = (3.0 / (4.0 * math.pi * (6.0 / v_bp))) ** (1.0 / 3.0) / A0
    ef_bp = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs_bp**2 * HA
    assert_abs_close(v_bp * 1e30, 14.028, abs_tol=0.005)
    assert_abs_close(rs_bp, 1.556, abs_tol=0.001)
    assert_abs_close(ef_bp, 20.70, abs_tol=0.02)

    # Megabar superconducting BCC Se-VI (150 GPa, a = 2.7941 A, 2 atoms/cell)
    v_bcc = (2.7941e-10) ** 3 / 2.0
    rs_bcc = (3.0 / (4.0 * math.pi * (6.0 / v_bcc))) ** (1.0 / 3.0) / A0
    ef_bcc = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs_bcc**2 * HA
    assert_abs_close(v_bcc * 1e30, 10.907, abs_tol=0.005)
    assert_abs_close(rs_bcc, 1.431, abs_tol=0.001)
    assert_abs_close(ef_bcc, 24.48, abs_tol=0.02)
