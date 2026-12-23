"""Closed-form and numerical checks for papers/atoms/dst-028nickel.tex.

Recomputes the scale bounds (Z^3 = 21952 > 2e4, bare 58Ni M/m_e = 105581.75,
first >160% first-order breakdown at ell_C, first >10 eV nonperturbative
Temple--Weinstein r_cl comparison floor, first sub-20 relativistic kinetic
ceiling 4/(28 alpha) = 19.5766, and first <-750 keV Herbst--Salpeter
multi-electron floor -756.968 keV), 28-charge spherical polyhedra (exact chiral
tetrahedral T global Thomson minimizer 4+12+12, complete five-way inversion
across all ten pairs, first non-bipyramid >20% negative-time penetration and
|kappa| > 5e-4 in D_14d, and D_26h fifty-two-pair double-shell negative-time
breach + first >3.0 global breathing-curvature drop), Hylleraas Ni XXVII
witnesses and +3.694 eV 2^3P < 2^1S crossing + 7.72 keV soft X-ray w/i/f
triplet, secular Pauli 3:2:1:0 ladder and Ni I {4s^2, 4p^2} static CI,
compressed I11/I10 = 1.4219 M -> 3d shell cliff, thirteen-element [Ni XII]
coronal fine structure, Ni I spin--orbit centroid rescue (-462.3 vs -445.13
cm^-1), Ni X quantum defects, 61Ni four-term magnetic + electric-quadrupole
hyperfine structure (quadrupole flip & single-hole doubling plus 3d^9 4s
unpaired-4s contact surge), six-stage cationic Pauli--Stark sign law,
eleven-element N=18 Langevin diamagnetism, dispersion and hardness, Ni2/NiO
rotors and 4s overlap, and the zero-parameter z=10 FCC empty-core breakdown
against the first >1 keV decavalent ionization cost isolating the +409.17 eV
(>100x scandium) d-band cohesion surplus of ferromagnetic FCC Ni.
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
MADELUNG_FCC = 1.791747


def _ni58() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for the bare ``⁵⁸Ni`` nucleus."""
    binding = sum(NIST[f"Ni_I{stage}"].value for stage in range(1, 29))
    return bare_nucleus(CD, 57.9353428, 28, binding)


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


def _t_orbit(v: tuple[float, float, float]) -> list[tuple[float, float, float]]:
    x, y, z = v
    norm = math.sqrt(x * x + y * y + z * z)
    x, y, z = x / norm, y / norm, z / norm
    signs = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    perms = [(x, y, z), (y, z, x), (z, x, y)]
    return [(sx * a, sy * b, sz * c) for a, b, c in perms for sx, sy, sz in signs]


def _t_thomson_28() -> list[float]:
    """Global chiral tetrahedral T Coulomb Thomson minimizer (4+12+12 = 28)."""
    s = 1.0 / math.sqrt(3.0)
    tet = [(s, s, s), (s, -s, -s), (-s, s, -s), (-s, -s, s)]
    v1 = (0.79135446, -0.20776428, 0.57497141)
    v2 = (0.31567706, 0.11000274, 0.94246878)
    pts = tet + _t_orbit(v1) + _t_orbit(v2)
    assert len(pts) == 28
    return pair_lengths(pts)


def _d7d_28() -> list[float]:
    """Quadruple heptagonal antiprism stack D_7d (7+7+7+7 = 28)."""
    h1 = 0.76878139
    h2 = 0.24986096
    pts = (
        _ring(h1, 7, 0.0)
        + _ring(h2, 7, math.pi / 7.0)
        + _ring(-h2, 7, 0.0)
        + _ring(-h1, 7, math.pi / 7.0)
    )
    assert len(pts) == 28
    return pair_lengths(pts)


def _d13d_28() -> list[float]:
    """Bicapped tridecagonal antiprism D_13d (1+13+13+1 = 28)."""
    h = 0.44979626
    pts = (
        [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
        + _ring(h, 13, 0.0)
        + _ring(-h, 13, math.pi / 13.0)
    )
    assert len(pts) == 28
    return pair_lengths(pts)


def _d14d_28() -> list[float]:
    """Tetradecagonal antiprism D_14d (14+14 = 28)."""
    h = 0.47270866
    pts = _ring(h, 14, 0.0) + _ring(-h, 14, math.pi / 14.0)
    assert len(pts) == 28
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


def test_ni58_mass_scale_bounds_10ev_tw_rcl_and_sub20_ceiling() -> None:
    """Bare 58Ni, Z^3>2e4, >160% ell_C breakdown, >10 eV TW r_cl, <20 rel ceiling, <-750 keV HS."""
    ratio, eta, ha, ry = _ni58()
    assert 28**3 == 21952 and 28**3 > 20000
    assert_abs_close(ratio, 105581.75, abs_tol=0.02)
    assert_abs_close(eta, 0.9999905288, abs_tol=5e-11)
    assert_abs_close(ha, 27.211129, abs_tol=5e-7)
    assert_abs_close(ry, 13.605564, abs_tol=5e-7)
    bohr_pm = (A0 * 1e12 / eta) / 28
    assert_abs_close(bohr_pm, 1.88994, abs_tol=5e-6)
    b1s_nr = 784 * ry
    assert_abs_close(-b1s_nr, -10666.76238, abs_tol=5e-5)

    # First sub-20 relativistic kinetic ceiling
    rel_ceil = 4 / (28 * CD.alpha)
    assert rel_ceil < 20.0
    assert_abs_close(rel_ceil, 19.5766, abs_tol=5e-5)

    # First >160% breakdown at ell_C
    d1, split = hydrogenic_shifts(ry, eta, 28, CD.alpha)
    assert d1 / b1s_nr > 1.60
    assert_abs_close(d1 / b1s_nr, 1.6346, abs_tol=5e-5)
    assert_abs_close(d1, 17435.8, abs_tol=0.2)
    assert_abs_close(split, 1453.0, abs_tol=0.2)

    d1, split = hydrogenic_shifts(ry, eta, 28, CD.alpha**2)
    assert_abs_close(d1, 127.235, abs_tol=0.002)
    assert_abs_close(split, 10.6029, abs_tol=2e-4)

    d1, split = hydrogenic_shifts(ry, eta, 28, CD.lambda_q)
    assert_abs_close(d1, 6.23e-20, abs_tol=0.01e-20)
    assert_abs_close(split, 5.20e-21, abs_tol=0.01e-21)

    # First >10 eV nonperturbative Temple--Weinstein comparison floor at r_cl
    pw_c, lb_c = comparison_lower(b1s_nr, 28, eta, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 28, eta, CD.alpha**2)
    assert pw_c < 0.75
    assert lb_r > 10.0
    assert_abs_close(pw_c, 0.132125, abs_tol=5e-6)
    assert_abs_close(lb_c, 778.61, abs_tol=0.02)
    assert_abs_close(pw_r, 9.6417e-4, abs_tol=5e-7)
    assert_abs_close(lb_r, 10.2568, abs_tol=2e-4)

    # Dirac 1s_1/2 binding threshold and Lyman-alpha doublet
    b1 = dirac_binding(CD, 28, eta, 1, 0.5)
    b2s = dirac_binding(CD, 28, eta, 2, 0.5)
    b2p = dirac_binding(CD, 28, eta, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert_abs_close(b1, 10780.480681, abs_tol=5e-6)
    assert_abs_close(b1 - NIST["Ni_I28"].value, 5.0859, abs_tol=5e-4)
    assert lb_r > (b1 - NIST["Ni_I28"].value)
    assert_abs_close(b2s, 2702.26530, abs_tol=5e-5)
    assert_abs_close(b2p, 2673.68539, abs_tol=5e-5)
    assert_abs_close(b2s - b2p, 28.57991, abs_tol=5e-5)
    assert_abs_close(hc / (b1 - b2p), 0.15294, abs_tol=5e-6)
    assert_abs_close(hc / (b1 - b2s), 0.15348, abs_tol=5e-6)

    # First <-750 keV relativistic Herbst--Salpeter multi-electron floor
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1 - math.sqrt(1 - (math.pi * 28 * CD.alpha / 2) ** 2))
    assert 28 * hs_1 / 1000 < -750.0
    assert_abs_close(hs_1, -27034.57, abs_tol=0.02)
    assert_abs_close(28 * hs_1 / 1000, -756.968, abs_tol=0.002)


def test_twenty_eight_charge_polyhedra_and_negative_time_milestones() -> None:
    """Chiral T global minimizer, five-way inversion, D_14d >20% record, D_26h 52-pair & >3.0 drop."""
    t_len = _t_thomson_28()
    d7d_len = _d7d_28()
    d13d_len = _d13d_28()
    d14d_len = _d14d_28()
    d26_grp = bipyramid_chords(26)

    assert sum(mult for mult, _ in d26_grp) == 378
    assert_abs_close(coulomb_lengths(t_len), 310.49154236, abs_tol=2e-6)

    len_specs = {
        "T": (t_len, 11.08898, 1.09763, 0.71151, -104.73319, 25.553),
        "D7d": (d7d_len, 11.15009, 1.09905, 0.60992, -104.73693, 25.534),
        "D13d": (d13d_len, 11.56092, 1.10120, 0.47074, -104.74485, 25.128),
        "D14d": (d14d_len, 11.90632, 1.09999, 0.43139, -104.77703, 25.104),
    }
    curvs: dict[str, float] = {}
    r_null = channel_null_radius(1.0, 0)
    for name, (lengths, c_exp, x_exp, d_exp, v_exp, c2_exp) in len_specs.items():
        assert len(lengths) == 378
        root, energy, curv, short = breathing_lengths(lengths, 28, left=0.90, right=1.30)
        assert_abs_close(coulomb_lengths(lengths) / 28, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.002)
        curvs[name] = curv
        if name == "D13d":
            assert short < r_null and curv < curvs["T"]
            assert_abs_close((r_null - short) / r_null, 0.1375, abs_tol=3e-4)
        if name == "D14d":
            # First non-bipyramid >20% penetration and |kappa| > 5e-4
            pen_14 = (r_null - short) / r_null
            om_14 = channel_omega(1.0, short)
            kap_14 = float(kappa(channel_beta(1.0, short)))
            assert pen_14 > 0.20 and kap_14 < -5e-4 and curv < curvs["T"]
            assert_abs_close(pen_14, 0.2096, abs_tol=3e-4)
            assert_abs_close(om_14, -0.136007, abs_tol=5e-6)
            assert_abs_close(kap_14, -6.3549e-4, abs_tol=5e-8)

    # Hexacosagonal bipyramid D_26h: 52 double-shell pairs, d_2*x* < 0.50, and first >3.0 curvature drop!
    root_26, e_26, curv_26, short_26 = breathing_groups(d26_grp, 28, left=0.90, right=1.30)
    assert_abs_close(coulomb_groups(d26_grp) / 28, 14.33210, abs_tol=5e-5)
    assert_abs_close(root_26, 1.04266, abs_tol=5e-5)
    assert_abs_close(short_26, 0.25136, abs_tol=5e-5)
    assert_abs_close(e_26, -105.14156, abs_tol=5e-5)
    assert_abs_close(curv_26, 22.120, abs_tol=0.002)
    assert curvs["T"] - curv_26 > 3.0
    assert_abs_close(curv_26 - curvs["T"], -3.433, abs_tol=0.005)
    assert_abs_close((r_null - short_26) / r_null, 0.5394, abs_tol=5e-4)
    beta_1 = channel_beta(1.0, short_26)
    assert_abs_close(beta_1, 2.038185, abs_tol=5e-6)
    assert_abs_close(channel_omega(1.0, short_26), -0.450556, abs_tol=5e-6)
    assert_abs_close(float(kappa(beta_1)), -1.2974e-2, abs_tol=5e-6)

    # Second-neighbor chords cross below 0.50 ell_E and |Omega_E| > 0.05!
    d2_26 = 2.0 * math.sin(2.0 * math.pi / 26.0) * root_26
    assert d2_26 < 0.50
    assert_abs_close(d2_26, 0.499050, abs_tol=5e-6)
    assert_abs_close((r_null - d2_26) / r_null, 0.08561, abs_tol=2e-4)
    beta_2 = channel_beta(1.0, d2_26)
    om_2 = channel_omega(1.0, d2_26)
    kap_2 = float(kappa(beta_2))
    assert om_2 < -0.05 and kap_2 < 0.0
    assert_abs_close(beta_2, 1.622093, abs_tol=5e-6)
    assert_abs_close(om_2, -0.051274, abs_tol=5e-6)
    assert_abs_close(kap_2, -3.8800e-5, abs_tol=5e-9)

    # Complete five-way signed-well inversion across all ten pairs
    f_t = lambda x: energy_lengths(x, t_len, 28)
    f_d7d = lambda x: energy_lengths(x, d7d_len, 28)
    f_d13d = lambda x: energy_lengths(x, d13d_len, 28)
    f_d14d = lambda x: energy_lengths(x, d14d_len, 28)
    f_d26h = lambda x: energy_groups(x, d26_grp, 28)

    crossings = [
        (f_t, f_d7d, 2.2, 2.8, 2.48510),
        (f_t, f_d13d, 1.9, 2.4, 2.15154),
        (f_d7d, f_d13d, 1.8, 2.3, 2.07928),
        (f_t, f_d14d, 1.6, 2.1, 1.88263),
        (f_d7d, f_d14d, 1.6, 2.1, 1.81744),
        (f_d13d, f_d14d, 1.4, 1.9, 1.61978),
        (f_t, f_d26h, 1.2, 1.7, 1.47318),
        (f_d7d, f_d26h, 1.2, 1.7, 1.45858),
        (f_d13d, f_d26h, 1.2, 1.7, 1.42817),
        (f_d14d, f_d26h, 1.2, 1.7, 1.40946),
    ]
    for f1, f2, lo, hi, x_exp in crossings:
        assert_abs_close(brent(lambda x: f1(x) - f2(x), lo, hi), x_exp, abs_tol=2e-4)


def test_hylleraas_witnesses_and_soft_xray() -> None:
    """Ni XXVII rational Hylleraas witnesses, +3.694 eV 2^3P < 2^1S crossing, and 7.72 keV w/i/f."""
    ratio, eta, _, _ = _ni58()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4 * kinetic * overlap)

    e1 = scaled(1, 1, -443 / 8)
    e3 = scaled(8343653 / 8000000, 8252369 / 8000000, -91902391 / 1600000)
    e6 = scaled(48653 / 40000, 572199 / 500000, -261338549 / 4000000)
    assert_abs_close(e1, -766.597656, abs_tol=5e-7)
    assert_abs_close(e3, -766.652869, abs_tol=5e-7)
    assert_abs_close(e6, -766.655496, abs_tol=5e-7)
    i27 = (-784.0 / 2.0 - e6) * HA
    assert_abs_close(i27, 10194.895, abs_tol=0.002)
    mp_mev = (1 / ratio) * 3.5434 * HA * 1000
    assert_abs_close(mp_mev, 0.9132, abs_tol=0.0005)
    assert_abs_close(i27 * eta - mp_mev / 1000, 10194.798, abs_tol=0.002)
    crossing_ev = (-483.60925 - (-483.74500)) * HA
    assert_abs_close(crossing_ev, 3.694, abs_tol=0.002)
    for excited, printed in ((-482.87008, 0.1606), (-483.74500, 0.1611), (-484.78011, 0.1616)):
        assert_abs_close(hc / ((excited - e6) * HA), printed, abs_tol=1e-4)


def test_secular_cliffs_coronal_rescue_stark_hyperfine_and_dispersion() -> None:
    """Pauli 3:2:1:0, I11/I10 cliff, [Ni XII], Ni I SO rescue, 6-stage Stark, 61Ni HFS+B, C6."""
    _, _, ha, _ = _ni58()
    # 3:2:1:0 cationic Pauli ladder and Ni12+ 0:0:1 selective 1S0 CI
    assert_abs_close((-42.72042 - secular_lower(-42.72042, -39.59700, 0.31092)) * ha, 2.6275, abs_tol=5e-4)
    assert_abs_close((-60.80203 - secular_lower(-60.80203, -57.62282, 0.20728)) * ha, 1.7392, abs_tol=5e-4)
    assert_abs_close((-77.55051 - secular_lower(-77.55051, -74.31552, 0.10364)) * ha, 0.8633, abs_tol=5e-4)
    assert_abs_close((-106.13996 - secular_lower(-106.13996, -102.79339, 0.31092)) * ha, 2.4616, abs_tol=5e-4)

    # Ni I 2x2 {3d^8 4s^2, 3d^8 4p^2} ^3F static CI + Pauli-blocked p-wave unbinding of Ni-
    gain_ni = (-0.76984 - secular_lower(-0.76984, -0.44294, 0.01119)) * ha
    assert_abs_close(gain_ni, 0.850, abs_tol=0.002)
    assert -0.482 - gain_ni / 3.0 < -0.76

    # Triple shell cliffs
    assert_abs_close(NIST["Ni_I27"].value / NIST["Ni_I26"].value, 4.2884, abs_tol=0.001)
    assert_abs_close(NIST["Ni_I19"].value / NIST["Ni_I18"].value, 2.5371, abs_tol=0.001)
    assert_abs_close(NIST["Ni_I11"].value / NIST["Ni_I10"].value, 1.4219, abs_tol=0.001)

    # Thirteen-element parameter-free [Ni XII] 3p^5 coronal line (-0.424% vs 23626 cm^-1)
    assert_abs_close(1.5 * (15725.58 - 6 * 6.951), 23525.82, abs_tol=0.05)

    # Spin--orbit centroid rescue of Ni I (3d^8 4s^2 ^3F_4 vs 3d^9 4s ^3D_3)
    c_3f = (9 * 0.0 + 7 * 1332.164 + 5 * 2216.550) / 21.0
    c_3d = (7 * 204.787 + 5 * 879.816 + 3 * 1713.087) / 15.0
    assert c_3d < c_3f  # LS-term centroid of 3d^9 4s lies BELOW 3d^8 4s^2!
    assert_abs_close(c_3d - c_3f, -240.35, abs_tol=0.02)
    so_obs = (-c_3f) - (204.787 - c_3d)
    so_dst = -1.5 * 783.27 + 712.61
    assert_abs_close(so_obs, -445.13, abs_tol=0.02)
    assert_abs_close(so_dst, -462.30, abs_tol=0.05)

    # Complete SIX-STAGE cationic Pauli--Stark tensor sign law: (+, -, 0, +, -, 0)
    a2_ni15 = (0.2059 - 0.1294) / 3
    a2_ni14 = (0.1687 - 0.2447) / 3
    a2_ni12 = (0.2678 - 0.1987) / 3
    a2_ni11 = (0.2563 - 0.3291) / 3
    assert a2_ni15 > 0 > a2_ni14
    assert a2_ni12 > 0 > a2_ni11
    assert_abs_close(a2_ni15, 0.0255, abs_tol=5e-4)
    assert_abs_close(a2_ni14, -0.0253, abs_tol=5e-4)
    assert_abs_close(a2_ni12, 0.0230, abs_tol=5e-4)
    assert_abs_close(a2_ni11, -0.0243, abs_tol=5e-4)

    # Ni X quantum defects (Z_c = 10)
    for (n_q, t_ha), qd_exp in (
        ((3, 8.16709), 0.526),
        ((4, 5.14703), 0.883),
        ((4, 4.64644), 0.720),
        ((4, 3.84477), 0.394),
        ((5, 2.92125), 0.863),
        ((5, 2.69618), 0.694),
    ):
        assert_abs_close(n_q - 10 / math.sqrt(2 * t_ha), qd_exp, abs_tol=5e-4)

    # 61Ni magnetic-dipole and electric-quadrupole hyperfine structure (I = 3/2^-, mu_I = -0.75002 mu_N, Q = +0.162 b)
    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2 * CD.mp)
    mu_61 = -0.75002 * mu_n
    q_61 = 0.162e-28
    pref_61 = (2 * CD.mu_0 / (3 * CD.h_planck)) * 2 * mu_b * (mu_61 / 1.5) / (A0**3) / 1e6
    pref_61_orb = (CD.mu_0 / (4 * math.pi * CD.h_planck)) * 2 * mu_b * (mu_61 / 1.5) / (A0**3) / 1e6
    b_pref = (CD.hartree_j / CD.h_planck) * (q_61 / (A0**2)) / 1e6

    a_ni5_uhf = pref_61 * (-1.32326 / 5.0)
    b_hf_ni5 = (2 * CD.mu_0 / 3) * mu_b * (-1.32326) / (A0**3)
    assert_abs_close(a_ni5_uhf, +105.77, abs_tol=0.05)
    assert_abs_close(b_hf_ni5, -69.38, abs_tol=0.05)

    # Neutral 61Ni (3d^8 4s^2 ^3F_4)
    a_d0 = pref_61_orb * 6.9807
    a_ni0_orb = (3.0 / 4.0) * a_d0
    a_ni0_sd = -(1.0 / 28.0) * a_d0
    a_ni0_c = pref_61 * (-0.17763 / 8.0)
    b_ni0 = -(2.0 / 7.0) * b_pref * 6.9807
    assert_abs_close(a_ni0_orb, -249.77, abs_tol=0.05)
    assert_abs_close(a_ni0_sd, +11.89, abs_tol=0.05)
    assert_abs_close(a_ni0_c, +8.87, abs_tol=0.05)
    assert_abs_close(a_ni0_orb + a_ni0_sd + a_ni0_c, -229.00, abs_tol=0.05)
    assert_abs_close(b_ni0, -75.92, abs_tol=0.05)

    # Quadrupole parity flip & single-hole doubling (3d^7 -> 3d^8 -> 3d^9)
    b_ni3 = +(2.0 / 7.0) * b_pref * 7.7993
    b_ni2 = -(2.0 / 7.0) * b_pref * 7.0930
    b_ni1 = -(4.0 / 7.0) * b_pref * 6.4173
    assert b_ni3 > 0 > b_ni2 > b_ni1
    assert_abs_close(b_ni3, +84.82, abs_tol=0.05)
    assert_abs_close(b_ni2, -77.14, abs_tol=0.05)
    assert_abs_close(b_ni1, -139.58, abs_tol=0.05)

    # Unpaired-4s contact surge in nearby 3d^9 4s ^3D_3
    a_d_3d = pref_61_orb * 6.3619
    a_3d_tot = (2.0 / 3.0) * a_d_3d - (2.0 / 21.0) * a_d_3d + pref_61 * (3.11277 / 6.0)
    b_hf_3d = (2 * CD.mu_0 / 3) * mu_b * 3.11277 / (A0**3)
    assert_abs_close(a_3d_tot, -380.78, abs_tol=0.05)
    assert_abs_close(b_hf_3d, +163.20, abs_tol=0.05)

    # London dispersion, chemical hardness, and eleven-element N=18 Langevin diamagnetism
    assert_abs_close(0.75 * 0.19633 * 49.0**2, 353.5, abs_tol=1.0)
    assert NIST["Ni_EA"].value > 1.0  # First >1 eV 3d-metal electron affinity
    assert_abs_close((NIST["Ni_I1"].value - NIST["Ni_EA"].value) / 2, 3.241, abs_tol=0.001)

    for sr2, chi_cgs in ((0.47465, -0.38), (1.36597, -1.08), (4.71488, -3.73)):
        chi_si = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6 * CD.me) * sr2 * A0**2
        assert_abs_close(chi_si / (4 * math.pi) * 1e12, chi_cgs, abs_tol=0.01)


def test_dimers_rotors_and_empty_core_d_band_surplus() -> None:
    """Ni2/NiO rotors, 4s overlap, first >1 keV z=10 FCC empty-core >400 eV surplus, and FCC Ni."""
    _, _, ha58, _ = _ni58()
    r_ni2 = 2.1545e-10 / A0
    assert_abs_close(r_ni2, 4.0714, abs_tol=5e-4)
    assert_abs_close(_overlap4s(1.4334 * r_ni2), 0.5383, abs_tol=5e-4)

    m58 = 57.9353428 * CD.u_amu
    m16 = 15.994914619 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m58 / 2) * (2.1545e-10) ** 2), 0.12537, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m58 * m16 / (m58 + m16)) * (1.6271e-10) ** 2), 0.50800, abs_tol=5e-5)

    # First >1 keV decavalent ionization cost and >400 eV (>100x Sc) d-band surplus in FCC Ni
    i_sum_10 = sum(NIST[f"Ni_I{k}"].value for k in range(1, 11))
    assert i_sum_10 > 1000.0
    assert_abs_close(i_sum_10, 1011.87572, abs_tol=0.001)
    rows = {
        1.0236: (1.276, 3.724, -404.725, 2214.90, 30.76),
        1.4535: (1.691, 4.934, -539.873, 760.97, 17.52),
        1.4576: (1.695, 4.946, -540.890, 754.07, 17.44),
    }
    for rc, (rs_p, a_p, ecoh_p, b_p, ef_p) in rows.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 10, MADELUNG_FCC), 0.7, 5.0)
        energy = empty_core(rs, rc, 10, MADELUNG_FCC)
        ecoh = -i_sum_10 - 10.0 * energy * ha58
        v_at = (4.0 * math.pi / 3.0) * 10.0 * ((rs * A0 * 1e10) ** 3)
        a_fcc = (4.0 * v_at) ** (1.0 / 3.0)
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 10, MADELUNG_FCC))
        fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * ha58
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(a_fcc, a_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.05)
        assert_abs_close(modulus, b_p, abs_tol=0.2)
        assert_abs_close(fermi, ef_p, abs_tol=0.01)
        assert 4.44 - ecoh > 400.0  # +409.17 eV (>100x Sc) d-band surplus binds FCC Ni
        assert empty_core_second(rs, rc, 10, MADELUNG_FCC) > 0

    # Observed room-temperature FCC Ni reference Fermi sea
    a_m = 3.524e-10
    v_atom = (a_m**3) / 4.0
    n_e = 10.0 / v_atom
    rho_nat = 58.6934 * CD.u_amu / v_atom
    rs = (3 / (4 * math.pi * n_e)) ** (1 / 3) / A0
    fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * HA
    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    chi_p = CD.mu_0 * mu_b**2 * 1.5 * n_e / (fermi * CD.e_charge)
    assert_abs_close(n_e, 9.140e29, abs_tol=0.005e29)
    assert_abs_close(rho_nat, 8908.2, abs_tol=1.0)
    assert_abs_close(rs, 1.208, abs_tol=0.001)
    assert_abs_close(fermi, 34.343, abs_tol=0.002)
    assert_abs_close(chi_p, 2.69e-5, abs_tol=0.02e-5)
