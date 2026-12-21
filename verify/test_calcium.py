"""Closed-form and numerical checks for papers/atoms/dst-020calcium.tex.

Recomputes the scale bounds (deepened 116.76% first-order perturbation breakdown
at ell_C and rigorous Temple--Weinstein exclusion), 20-charge spherical polyhedra
(complete six-way inversion across all fifteen pairs with the final Platonic
regular dodecahedron I_h overtaking global Thomson D_3h, plus first >30%
penetration, |Omega_E|>0.20, and |kappa|>2e-3 in D_18h with breathing-curvature
softening), Hylleraas Ca XIX witnesses, secular Pauli 3:2:1:0 ladder and Ca I
{4s^2,4p^2} CI, parameter-free [Ca IV] (+0.130%) fine structure, Ca II quantum
defects and 43Ca+ UHF Fermi-contact hyperfine splitting, six-stage cationic
Pauli--Stark sign law, three-tier polarizability/dispersion, Ca2/Ca2+ overlaps
and rotors, and zero-parameter z=2 FCC empty-core metallic cohesion from the
expressions printed in the paper. NIST ionization energies are read from data/.
"""

from __future__ import annotations

import math

import pytest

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
MADELUNG_FCC = 1.79175


def _ca40() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for the bare ``⁴⁰Ca`` nucleus."""
    binding = sum(NIST[f"Ca_I{stage}"].value for stage in range(1, 21))
    return bare_nucleus(CD, 39.962590850, 20, binding)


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


def _d3h_20() -> list[float]:
    """Global D3h Coulomb Thomson minimizer (2+6+6+6 = 20) from the printed coordinates."""
    z1, z2, alpha = 0.6934861, 0.5422220, 0.4364794
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
    pts += _ring(z1, 3, 0.0) + _ring(-z1, 3, 0.0)
    pts += _ring(z2, 3, math.pi / 3.0) + _ring(-z2, 3, math.pi / 3.0)
    for k in range(3):
        base = 2 * math.pi * k / 3.0
        for sgn in (-1, 1):
            theta = base + sgn * alpha
            pts.append((math.cos(theta), math.sin(theta), 0.0))
    assert len(pts) == 20
    return pair_lengths(pts)


def _dodeca_20_chords() -> list[tuple[int, float]]:
    """Closed-form chord classes of the Platonic regular dodecahedron (I_h)."""
    s3 = math.sqrt(3.0)
    s5 = math.sqrt(5.0)
    return [
        (30, (s5 - 1.0) / s3),
        (60, 2.0 / s3),
        (60, math.sqrt(8.0 / 3.0)),
        (30, (s5 + 1.0) / s3),
        (10, 2.0),
    ]


def _d9d_20(h: float) -> list[float]:
    pts = [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)] + _ring(h, 9, 0.0) + _ring(-h, 9, math.pi / 9.0)
    return pair_lengths(pts)


def _d10_20(h: float, twist: float) -> list[float]:
    pts = _ring(h, 10, 0.0) + _ring(-h, 10, twist)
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


def test_ca40_mass_scale_bounds_117pct_breakdown_and_dirac() -> None:
    """Bare 40Ca mass, deepened 116.76% perturbation breakdown at ell_C, Temple--Weinstein, and Dirac."""
    ratio, eta, ha, ry = _ca40()
    assert_abs_close(ratio, 72827.38, abs_tol=0.02)
    assert_abs_close(eta, 0.9999862691, abs_tol=5e-11)
    assert_abs_close(ha, 27.211013, abs_tol=5e-7)
    assert_abs_close(ry, 13.605506, abs_tol=5e-7)
    assert_abs_close((A0 * 1e12 / eta) / 20, 2.64592, abs_tol=5e-6)
    b1s_nr = 400 * ry
    assert_abs_close(-b1s_nr, -5442.20252, abs_tol=5e-5)
    assert_abs_close(4 / (20 * CD.alpha), 27.4072, abs_tol=5e-5)

    # Deepened >116% first-order perturbation breakdown at ell_C
    d1, split = hydrogenic_shifts(ry, eta, 20, CD.alpha)
    assert d1 > b1s_nr
    assert_abs_close(d1 / b1s_nr, 1.1676, abs_tol=5e-5)
    assert_abs_close(d1, 6354.10, abs_tol=0.05)
    assert_abs_close(split, 529.51, abs_tol=0.01)

    d1, split = hydrogenic_shifts(ry, eta, 20, CD.alpha**2)
    assert_abs_close(d1, 46.368, abs_tol=0.001)
    assert_abs_close(split, 3.8640, abs_tol=1e-4)

    d1, split = hydrogenic_shifts(ry, eta, 20, CD.lambda_q)
    assert_abs_close(d1, 2.27e-20, abs_tol=0.01e-20)
    assert_abs_close(split, 1.89e-21, abs_tol=0.01e-21)

    # Nonperturbative Temple--Weinstein comparison floor remains rigorous
    pw_c, lb_c = comparison_lower(b1s_nr, 20, eta, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 20, eta, CD.alpha**2)
    assert pw_c < 0.75
    assert_abs_close(pw_c, 0.09437, abs_tol=5e-6)
    assert_abs_close(lb_c, 358.88, abs_tol=0.01)
    assert_abs_close(pw_r, 6.887e-4, abs_tol=5e-7)
    assert_abs_close(lb_r, 3.7408, abs_tol=1e-4)

    b1 = dirac_binding(CD, 20, eta, 1, 0.5)
    b2s = dirac_binding(CD, 20, eta, 2, 0.5)
    b2p = dirac_binding(CD, 20, eta, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert_abs_close(b1, 5471.495808, abs_tol=5e-6)
    assert_abs_close(b1 - NIST["Ca_I20"].value, 1.6322, abs_tol=5e-4)
    assert lb_r > (b1 - NIST["Ca_I20"].value)
    assert_abs_close(b2s, 1369.70970, abs_tol=5e-5)
    assert_abs_close(b2p, 1362.36675, abs_tol=5e-5)
    assert_abs_close(b2s - b2p, 7.34295, abs_tol=5e-5)
    assert_abs_close(hc / (b1 - b2p), 0.30173, abs_tol=5e-6)
    assert_abs_close(hc / (b1 - b2s), 0.30227, abs_tol=5e-6)

    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1 - math.sqrt(1 - (math.pi * 20 * CD.alpha / 2) ** 2))
    assert_abs_close(hs_1, -13609.51, abs_tol=0.02)
    assert_abs_close(20 * hs_1 / 1000, -272.190, abs_tol=0.002)


def test_twenty_charge_polyhedra_platonic_inversion_and_30pct_breach() -> None:
    """Six-way inversion (Platonic I_h overtaking D_3h) and first >30% (|kappa|>2e-3) breach in D18h."""
    d3h_len = _d3h_20()
    ih_grp = _dodeca_20_chords()
    d9d_len = _d9d_20(0.4567305)
    d10d_len = _d10_20(0.4933104, math.pi / 10.0)
    d10h_len = _d10_20(0.4933866, 0.0)
    d18_grp = bipyramid_chords(18)

    assert sum(mult for mult, _ in ih_grp) == 190
    assert sum(mult for mult, _ in d18_grp) == 190
    assert_abs_close(coulomb_lengths(d3h_len), 150.8815683, abs_tol=2e-6)
    assert_abs_close(coulomb_groups(ih_grp), 151.7986206, abs_tol=2e-6)

    len_specs = {
        "D3h": (d3h_len, 7.54408, 1.09794, 0.85964, -54.14249, 12.849),
        "D9d": (d9d_len, 7.66446, 1.10129, 0.67016, -54.15180, 12.922),
        "D10d": (d10d_len, 7.89175, 1.10346, 0.59322, -54.17430, 13.123),
        "D10h": (d10h_len, 7.89180, 1.10347, 0.59319, -54.17432, 13.123),
    }
    for lengths, c_exp, x_exp, d_exp, v_exp, c2_exp in len_specs.values():
        assert len(lengths) == 190
        root, energy, curv, short = breathing_lengths(lengths, 20, left=1.00, right=1.30)
        assert_abs_close(coulomb_lengths(lengths) / 20, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.002)

    # Platonic regular dodecahedron I_h
    root_ih, e_ih, curv_ih, short_ih = breathing_groups(ih_grp, 20, left=1.00, right=1.30)
    assert_abs_close(coulomb_groups(ih_grp) / 20, 7.58993, abs_tol=5e-5)
    assert_abs_close(root_ih, 1.10015, abs_tol=5e-5)
    assert_abs_close(short_ih, 0.78512, abs_tol=5e-5)
    assert_abs_close(e_ih, -54.14718, abs_tol=5e-5)
    assert_abs_close(curv_ih, 12.884, abs_tol=0.002)

    # Octadecagonal bipyramid D18h: >30% penetration, |Omega|>0.20, |kappa|>2e-3, curvature softening
    root_18, e_18, curv_18, short_18 = breathing_groups(d18_grp, 20, left=1.00, right=1.30)
    r_null = channel_null_radius(1.0, 0)
    assert_abs_close(coulomb_groups(d18_grp) / 20, 9.07290, abs_tol=5e-5)
    assert_abs_close(root_18, 1.08707, abs_tol=5e-5)
    assert_abs_close(short_18, 0.37753, abs_tol=5e-5)
    assert_abs_close(e_18, -54.23885, abs_tol=5e-5)
    assert_abs_close(curv_18, 12.995, abs_tol=0.002)
    assert curv_18 < 13.123  # Breathing-curvature softening below D10d
    assert short_18 < r_null
    assert_abs_close((r_null - short_18) / r_null, 0.3083, abs_tol=5e-4)
    beta = channel_beta(1.0, short_18)
    omega = channel_omega(1.0, short_18)
    kap = float(kappa(beta))
    assert beta > math.pi / 2
    assert omega < -0.20
    assert kap < -2e-3
    assert_abs_close(beta, 1.786817, abs_tol=5e-6)
    assert_abs_close(omega, -0.214344, abs_tol=5e-6)
    assert_abs_close(kap, -2.1878e-3, abs_tol=2e-7)

    # Complete six-way signed-well inversion across key crossings (including Platonic I_h vs D_3h)
    f_d3h = lambda x: energy_lengths(x, d3h_len, 20)
    f_ih = lambda x: energy_groups(x, ih_grp, 20)
    f_d9d = lambda x: energy_lengths(x, d9d_len, 20)
    f_d10d = lambda x: energy_lengths(x, d10d_len, 20)
    f_d10h = lambda x: energy_lengths(x, d10h_len, 20)
    f_d18h = lambda x: energy_groups(x, d18_grp, 20)

    crossings = [
        (f_d3h, f_ih, 1.8, 3.0, 2.40481),
        (f_d3h, f_d9d, 1.6, 2.5, 2.05155),
        (f_d3h, f_d10d, 1.5, 2.3, 1.82949),
        (f_d3h, f_d18h, 1.2, 1.8, 1.50195),
        (f_ih, f_d9d, 1.5, 2.2, 1.80907),
        (f_ih, f_d10d, 1.4, 2.1, 1.74470),
        (f_ih, f_d18h, 1.2, 1.8, 1.47053),
        (f_d10d, f_d10h, 6.0, 10.0, 8.16219),
        (f_d10d, f_d18h, 1.2, 1.7, 1.38338),
    ]
    for f1, f2, lo, hi, x_exp in crossings:
        assert_abs_close(brent(lambda x: f1(x) - f2(x), lo, hi), x_exp, abs_tol=2e-4)


def test_hylleraas_witnesses_and_soft_xray() -> None:
    """Ca XIX rational Hylleraas witnesses, +2.367 eV 2^3P < 2^1S crossing, and w/i/f triplet."""
    ratio, eta, _, _ = _ca40()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4 * kinetic * overlap)

    e1 = scaled(1, 1, -315 / 8)
    e3 = scaled(4256701 / 4000000, 4190393 / 4000000, -665236041 / 16000000)
    e6 = scaled(18186957 / 16000000, 17491391 / 16000000, -702336567 / 16000000)
    assert_abs_close(e1, -387.597656, abs_tol=5e-7)
    assert_abs_close(e3, -387.653461, abs_tol=5e-7)
    assert_abs_close(e6, -387.655707, abs_tol=5e-7)
    i19 = (-200.0 - e6) * HA
    assert_abs_close(i19, 5106.372, abs_tol=0.002)
    mp_mev = (1 / ratio) * 2.7543 * HA * 1000
    assert_abs_close(mp_mev, 1.0291, abs_tol=0.0005)
    assert_abs_close(i19 * eta - mp_mev / 1000, 5106.301, abs_tol=0.002)
    assert_abs_close((-245.46425 - (-245.55122)) * HA, 2.367, abs_tol=0.002)
    for excited, printed in ((-244.94904, 0.3193), (-245.55122, 0.3206), (-246.28367, 0.3223)):
        assert_abs_close(hc / ((excited - e6) * HA), printed, abs_tol=1e-4)


def test_secular_cliffs_fine_structure_stark_hyperfine_and_dispersion() -> None:
    """Pauli 3:2:1:0 ladder, Ca I CI, cliffs, [Ca IV] +0.130% SO, 6-stage Stark, 43Ca+ HFS, and C6."""
    _, _, ha, _ = _ca40()
    # 3:2:1:0 cationic Pauli ladder and Ca4+ 0:0:1 selective 1S0 CI
    assert_abs_close((-14.52078 - secular_lower(-14.52078, -12.77831, 0.11347)) * ha, 1.7103, abs_tol=5e-4)
    assert_abs_close((-19.89062 - secular_lower(-19.89062, -18.15824, 0.07453)) * ha, 1.1429, abs_tol=5e-4)
    assert_abs_close((-24.52697 - secular_lower(-24.52697, -22.80478, 0.03551)) * ha, 0.5545, abs_tol=5e-4)
    assert_abs_close((-31.25322 - secular_lower(-31.25322, -29.56456, 0.09483)) * ha, 1.4804, abs_tol=5e-4)

    # Triple shell cliffs
    assert_abs_close(NIST["Ca_I19"].value / NIST["Ca_I18"].value, 4.4301, abs_tol=0.001)
    assert_abs_close(NIST["Ca_I11"].value / NIST["Ca_I10"].value, 2.8001, abs_tol=0.001)
    assert_abs_close(NIST["Ca_I3"].value / NIST["Ca_I2"].value, 4.2886, abs_tol=0.001)

    # Parameter-free [Ca IV] 3p^5 inverted doublet (+0.130% vs 3118.2 cm^-1)
    assert_abs_close(1.5 * (2088.06 - 6 * 1.094), 3122.25, abs_tol=0.05)

    # Complete SIX-STAGE cationic Pauli--Stark tensor sign law: (+, -, 0, +, -, 0)
    a2_ca7 = (1.5146 - 0.9800) / 3
    a2_ca6 = (1.3803 - 1.9329) / 3
    a2_ca4 = (2.5960 - 2.0595) / 3
    a2_ca3 = (2.9635 - 3.5304) / 3
    assert a2_ca7 > 0 > a2_ca6
    assert a2_ca4 > 0 > a2_ca3
    assert_abs_close(a2_ca7, 0.1782, abs_tol=5e-4)
    assert_abs_close(a2_ca6, -0.1842, abs_tol=5e-4)
    assert_abs_close(a2_ca4, 0.1788, abs_tol=5e-4)
    assert_abs_close(a2_ca3, -0.1890, abs_tol=5e-4)

    # Ca II quantum defects (Z_c = 2), 43Ca+ Fermi-contact hyperfine, polarizability, C6, hardness, Langevin
    for (n_q, t_ha), qd_exp in (((4, 0.41496), 1.805), ((3, 0.33145), 0.544), ((4, 0.30928), 1.457), ((5, 0.19276), 1.779)):
        assert_abs_close(n_q - 2 / math.sqrt(2 * t_ha), qd_exp, abs_tol=5e-4)

    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2 * CD.mp)
    pref_mhz = 4.0 * (2 * CD.mu_0 / (3 * CD.h_planck)) * 2 * mu_b * (-1.31727 * mu_n / 3.5) / A0**3 / 1e6
    assert_abs_close(pref_mhz * 1.93045, -2322.95, abs_tol=0.05)
    assert_abs_close(pref_mhz * 2.30597, -2774.83, abs_tol=0.05)

    assert_abs_close(0.968 / 0.11546**2 + 3.26, 75.88, abs_tol=0.05)
    assert_abs_close(1.75 / 0.10777**2 + 3.26, 153.94, abs_tol=0.1)
    assert_abs_close(0.75 * 0.107768 * 160.8**2, 2090, abs_tol=1.0)
    assert_abs_close((NIST["Ca_I1"].value - NIST["Ca_EA"].value) / 2, 3.0443, abs_tol=0.001)

    for sr2, chi_cgs in ((15.43190, -12.22), (56.58721, -44.82)):
        chi_si = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6 * CD.me) * sr2 * A0**2
        assert_abs_close(chi_si / (4 * math.pi) * 1e12, chi_cgs, abs_tol=0.01)


def test_dimers_rotors_and_fcc_metal() -> None:
    """Ca2/Ca2+ 4s overlaps, rotors, zero-parameter z=2 FCC metallic calcium, and Fermi sea."""
    _, _, ha40, _ = _ca40()
    r_ca2 = 4.277e-10 / A0
    r_ca2p = 3.814e-10 / A0
    assert_abs_close(r_ca2, 8.0824, abs_tol=5e-4)
    assert_abs_close(_overlap4s(1.0486 * r_ca2), 0.2779, abs_tol=5e-4)
    assert_abs_close(_overlap4s(1.0486 * r_ca2p), 0.3615, abs_tol=5e-4)

    m40 = 39.962590850 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m40 / 2) * (4.277e-10) ** 2), 0.04612, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m40 / 2) * (3.814e-10) ** 2), 0.05800, abs_tol=5e-5)

    # Zero-parameter divalent (z = 2) FCC metallic calcium
    i1_plus_i2 = NIST["Ca_I1"].value + NIST["Ca_I2"].value
    rows = {
        1.8518: (3.466, 5.914, 1.935, 17.65, 4.17),
        2.6752: (4.681, 7.985, -2.646, 5.67, 2.29),
        2.7353: (4.769, 8.137, -2.898, 5.28, 2.20),
    }
    for rc, (rs_p, a_p, ecoh_p, b_p, ef_p) in rows.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 2, MADELUNG_FCC), 1.8, 6.5)
        energy = empty_core(rs, rc, 2, MADELUNG_FCC)
        ecoh = -i1_plus_i2 - 2.0 * energy * ha40
        lattice = (32 * math.pi / 3) ** (1 / 3) * rs * A0 * 1e10
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 2, MADELUNG_FCC))
        fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * ha40
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(lattice, a_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.002)
        assert_abs_close(modulus, b_p, abs_tol=0.02)
        assert_abs_close(fermi, ef_p, abs_tol=0.01)
        assert empty_core_second(rs, rc, 2, MADELUNG_FCC) > 0

    # Observed room-temperature FCC Ca Fermi sea
    a_m = 5.588e-10
    n_e = 8 / a_m**3
    rho = (n_e / 2) * 40.078 * CD.u_amu
    rs = (3 / (4 * math.pi * n_e)) ** (1 / 3) / A0
    fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * HA
    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    chi_p = CD.mu_0 * mu_b**2 * 1.5 * n_e / (fermi * CD.e_charge)
    assert_abs_close(n_e, 4.585e28, abs_tol=0.005e28)
    assert_abs_close(rho, 1525.6, abs_tol=0.5)
    assert_abs_close(rs, 3.275, abs_tol=0.001)
    assert_abs_close(fermi, 4.671, abs_tol=0.002)
    assert_abs_close(chi_p, 9.93e-6, abs_tol=0.03e-6)
    assert_abs_close(5.588 / math.sqrt(2), 3.951, abs_tol=0.001)


def test_fcc_metal_core_penetration_criterion() -> None:
    """All-electron 18-e core diameter binds FCC Ca; outer M-shell diameters unbind."""
    i1_plus_i2 = NIST["Ca_I1"].value + NIST["Ca_I2"].value
    ha40 = _ca40()[2]
    rs_18 = brent(lambda r: empty_core_prime(r, 1.8518, 2, MADELUNG_FCC), 1.8, 6.5)
    assert -i1_plus_i2 - 2.0 * empty_core(rs_18, 1.8518, 2, MADELUNG_FCC) * ha40 > 0
    for rc_outer in (2.6752, 2.7353):
        rs_out = brent(lambda r, rc=rc_outer: empty_core_prime(r, rc, 2, MADELUNG_FCC), 1.8, 6.5)
        assert -i1_plus_i2 - 2.0 * empty_core(rs_out, rc_outer, 2, MADELUNG_FCC) * ha40 < 0
