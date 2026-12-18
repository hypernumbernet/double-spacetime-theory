"""Closed-form and numerical checks for papers/atoms/dst-011sodium.tex.

Algebraic identities live in the Sodium Lean modules. This file recomputes
the scale table, eleven-charge polyhedra, Dirac and Hylleraas witnesses,
secular 2×2 gains, response formulas, and the BCC empty-core metal from the
expressions printed in the paper. NIST ionization energies are read from
data/, not retyped as proofs.
"""

from __future__ import annotations

import math

import pytest

from calc.constants import load_codata, load_nist
from calc.core import channel_null_radius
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
    golden_min,
    hc_ev_nm,
    hydrogenic_shifts,
    pair_lengths,
    rotor_cm,
    secular_lower,
    secular_upper,
)
from verify.tolerances import assert_abs_close

CD = load_codata()
HA = CD.hartree_ev
A0 = CD.a0
NIST = load_nist()
Z = 11
MADELUNG_BCC = 1.79186


def _na23() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for the bare ``²³Na`` nucleus."""
    binding = sum(NIST[f"Na_I{stage}"].value for stage in range(1, 12))
    return bare_nucleus(CD, 22.9897692820, Z, binding)


def _overlap3s(x: float) -> float:
    return (
        1 + x + (7 / 15) * x**2 + (2 / 15) * x**3 + (2 / 75) * x**4
        + (1 / 225) * x**5 + (1 / 1575) * x**6
    ) * math.exp(-x)


def _c2v_lengths() -> list[float]:
    """Thomson ``C_{2v}`` minimizer at the printed five coordinates."""
    z1, z2, z3 = 0.5153071, -0.5526815, -0.8059549
    x4, z4 = 0.4889224, 0.1683597

    def mirror_xz(height: float) -> list[tuple[float, float, float]]:
        radius = math.sqrt(1.0 - height * height)
        return [(radius, 0.0, height), (-radius, 0.0, height)]

    y3 = math.sqrt(1.0 - z3 * z3)
    y4 = math.sqrt(1.0 - x4 * x4 - z4 * z4)
    points = [(0.0, 0.0, 1.0), *mirror_xz(z1), *mirror_xz(z2), (0.0, y3, z3), (0.0, -y3, z3)]
    points.extend((sx * x4, sy * y4, z4) for sx in (1.0, -1.0) for sy in (1.0, -1.0))
    return pair_lengths(points)


def _c5v_chords(h1: float, h2: float) -> list[tuple[int, float]]:
    b1 = math.sqrt(1.0 - h1 * h1)
    b2 = math.sqrt(1.0 - h2 * h2)
    chords = [(5, math.sqrt(2.0 * (1.0 - h1))), (5, math.sqrt(2.0 * (1.0 + h2)))]
    for step in (1, 2):
        chords.append((5, 2 * b1 * math.sin(step * math.pi / 5)))
        chords.append((5, 2 * b2 * math.sin(step * math.pi / 5)))
        angle = (2 * step - 1) * math.pi / 5
        chords.append((10, math.sqrt(2 + 2 * h1 * h2 - 2 * b1 * b2 * math.cos(angle))))
    chords.append((5, math.sqrt(2 + 2 * h1 * h2 + 2 * b1 * b2)))
    return chords


def _c5v_minimum() -> tuple[float, float]:
    h1, h2 = 0.40, 0.59
    for _ in range(8):
        h1 = golden_min(lambda height, h2=h2: coulomb_groups(_c5v_chords(height, h2)), 0.20, 0.70)
        h2 = golden_min(lambda height, h1=h1: coulomb_groups(_c5v_chords(h1, height)), 0.30, 0.85)
    return h1, h2


def test_na23_mass_and_scale_table() -> None:
    """Bare nuclear mass, reduced Rydberg, and the three length rows."""
    ratio, eta, ha, ry = _na23()
    assert_abs_close(ratio, 41896.79, abs_tol=0.005)
    assert_abs_close(eta, 0.9999761324, abs_tol=5e-11)
    assert_abs_close(ha, 27.210737, abs_tol=5e-7)
    assert_abs_close(A0 * 1e12 / (eta * Z), 4.81082, abs_tol=5e-6)
    assert_abs_close(-121 * ry, -1646.24957, abs_tol=5e-6)
    assert_abs_close(channel_null_radius(1.0, 0), 0.545772, abs_tol=5e-7)
    assert_abs_close(channel_null_radius(CD.ell_q, 0), 7.54e-37, abs_tol=0.01e-37)
    assert_abs_close(4 / (Z * CD.alpha), 49.8313, abs_tol=5e-5)

    d1, split = hydrogenic_shifts(ry, eta, Z, CD.alpha)
    assert_abs_close(d1, 1057.14, abs_tol=0.005)
    assert_abs_close(split, 88.095, abs_tol=5e-4)
    d1, split = hydrogenic_shifts(ry, eta, Z, CD.alpha**2)
    assert_abs_close(d1, 7.7143, abs_tol=5e-5)
    assert_abs_close(split, 0.64286, abs_tol=5e-6)
    d1, split = hydrogenic_shifts(ry, eta, Z, CD.lambda_q)
    assert_abs_close(d1, 3.78e-21, abs_tol=0.01e-21)
    assert_abs_close(split, 3.15e-22, abs_tol=0.01e-22)

    binding = 121 * ry
    for ell, printed_pw, printed_lb in (
        (CD.alpha, 0.05191, 72.15),
        (CD.alpha**2, 3.79e-4, 0.6229),
    ):
        pw, lower = comparison_lower(binding, Z, eta, ell)
        assert_abs_close(pw, printed_pw, abs_tol=5e-6 if ell == CD.alpha else 5e-7)
        assert_abs_close(lower, printed_lb, abs_tol=0.005 if ell == CD.alpha else 5e-5)


def test_eleven_charge_signed_well_table() -> None:
    """Far-field sums, outermost-well minima, and the three ordering crossings."""
    c2v = _c2v_lengths()
    assert len(c2v) == 55
    assert_abs_close(coulomb_lengths(c2v), 40.5964505, abs_tol=5e-8)
    h1, h2 = _c5v_minimum()
    assert_abs_close(h1, 0.3942745, abs_tol=5e-8)
    assert_abs_close(h2, 0.5889648, abs_tol=5e-8)
    c5v = _c5v_chords(h1, h2)
    assert sum(mult for mult, _ in c5v) == 55
    assert_abs_close(coulomb_groups(c5v), 40.6151173, abs_tol=5e-8)
    d9 = bipyramid_chords(9)
    assert sum(mult for mult, _ in d9) == 55

    specs = {"C2v": c2v, "C5v": c5v, "D9h": d9}
    expected = {
        "C2v": (3.69059, 1.10940, 1.08482, -16.99967, 3.795),
        "C5v": (3.69228, 1.10925, 1.05384, -16.99988, 3.797),
        "D9h": (3.92285, 1.10370, 0.75497, -17.01909, 4.054),
    }

    def energy_of(name: str, radius: float) -> float:
        if name == "C2v":
            return energy_lengths(radius, c2v, Z)
        return energy_groups(radius, specs[name], Z)

    for name in specs:
        if name == "C2v":
            c_far = coulomb_lengths(c2v) / Z
            root, energy, curv, short = breathing_lengths(c2v, Z)
        else:
            c_far = coulomb_groups(specs[name]) / Z
            root, energy, curv, short = breathing_groups(specs[name], Z)
        c_exp, x_exp, d_exp, v_exp, c2_exp = expected[name]
        assert_abs_close(c_far, c_exp, abs_tol=5e-6)
        assert_abs_close(root, x_exp, abs_tol=5e-6)
        assert_abs_close(short, d_exp, abs_tol=5e-6)
        assert_abs_close(energy, v_exp, abs_tol=5e-6)
        assert_abs_close(curv, c2_exp, abs_tol=0.001)
        assert short > channel_null_radius(1.0, 0)

    crossings = {
        ("C2v", "C5v"): (1.38812, -0.00108, 0.00021),
        ("C2v", "D9h"): (1.45901, -0.11205, 0.01910),
        ("C5v", "D9h"): (1.45985, -0.11097, 0.01889),
    }
    for (left, right), (printed, at_3, at_112) in crossings.items():
        diff = lambda radius, left=left, right=right: energy_of(left, radius) - energy_of(right, radius)
        root = brent(diff, printed - 0.05, printed + 0.05)
        assert_abs_close(root, printed, abs_tol=5e-5)
        assert_abs_close(diff(3.0), at_3, abs_tol=5e-6)
        assert_abs_close(diff(1.12), at_112, abs_tol=5e-6)


def test_dirac_doublet_and_lyman() -> None:
    _, eta, _, _ = _na23()
    b1 = dirac_binding(CD, Z, eta, 1, 0.5)
    b2s = dirac_binding(CD, Z, eta, 2, 0.5)
    b2p = dirac_binding(CD, Z, eta, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert_abs_close(b1, 1648.91002, abs_tol=5e-6)
    assert_abs_close(b1 - NIST["Na_I11"].value, 0.20774, abs_tol=1e-5)
    assert_abs_close(b2s, 412.39392, abs_tol=5e-6)
    assert_abs_close(b2p, 411.72827, abs_tol=5e-6)
    assert_abs_close(b2s - b2p, 0.66565, abs_tol=5e-6)
    assert_abs_close(hc / (b1 - b2p), 1.00215, abs_tol=5e-6)
    assert_abs_close(hc / (b1 - b2s), 1.00269, abs_tol=5e-6)


def test_hylleraas_witnesses_and_soft_xray() -> None:
    ratio, eta, _, _ = _na23()
    hc = hc_ev_nm(CD)
    assert_abs_close(-29241 / 256, -114.222656, abs_tol=5e-7)
    i_one = (114.222656 - 60.5) * HA
    i_six = (114.280730 - 60.5) * HA
    mass_polarization_mev = (1.3803 / ratio) * HA * 1000
    i_reduced = i_six * eta - mass_polarization_mev / 1000
    assert_abs_close(i_one, 1461.868, abs_tol=0.001)
    assert_abs_close(i_six, 1463.448, abs_tol=0.001)
    assert_abs_close(mass_polarization_mev, 0.896, abs_tol=0.001)
    assert_abs_close(i_reduced, 1463.412, abs_tol=0.001)
    assert_abs_close(i_one * eta / 298.888, 4.8909, abs_tol=0.0002)
    assert_abs_close(i_one / 298.888, 4.891, abs_tol=0.001)

    ground = -114.28073
    for excited, printed in ((-72.91284, 1.1014), (-73.20896, 1.1094), (-73.60041, 1.1200)):
        assert_abs_close(hc / ((excited - ground) * HA), printed, abs_tol=5e-5)
    assert_abs_close(hc / ((-73.20896 - -73.60041) * HA), 116.40, abs_tol=0.005)
    assert_abs_close((-73.17678 - -73.20896) * HA, 0.876, abs_tol=0.001)
    assert secular_lower(-114.12500, -73.21277, 1.47354) < -114.0
    assert_abs_close(secular_upper(-114.12500, -73.21277, 1.47354), -73.17678, abs_tol=5e-6)


def test_printed_secular_matrices() -> None:
    """Gains from the printed H_ij. The last quoted digit sits inside the matrix rounding."""
    _, _, ha, _ = _na23()
    anion = secular_lower(-0.178353, -0.024420, 0.003391)
    assert_abs_close(anion, -0.197902, abs_tol=5e-6)
    assert anion < -0.182119
    assert_abs_close((-0.182119 - anion) * ha, 0.4295, abs_tol=2e-4)
    assert_abs_close((-0.182119 - -0.198121) * ha, 0.4354, abs_tol=5e-5)
    coupling = math.sqrt(0.003391)
    ratio = coupling / (anion - -0.024420)
    assert_abs_close(ratio**2 / (1.0 + ratio**2), 0.1013, abs_tol=5e-5)
    be_like = secular_lower(-134.73029, -132.91962, 0.27390)
    assert_abs_close(be_like, -134.87068, abs_tol=5e-6)
    assert_abs_close((-134.73029 - be_like) * HA, 3.820, abs_tol=0.001)
    assert_abs_close(45.737 / 4.9558, 9.2290, abs_tol=5e-5)
    assert_abs_close(NIST["Na_I2"].value / NIST["Na_I1"].value, 9.2013, abs_tol=5e-5)
    assert_abs_close(NIST["Na_I10"].value / NIST["Na_I9"].value, 4.8860, abs_tol=5e-5)


def test_fine_structure_and_quantum_defects() -> None:
    hc = hc_ev_nm(CD)
    assert_abs_close(1.5 * 1441.28, 2161.92, abs_tol=0.005)
    assert_abs_close(1.5 * (911.57 - 6 * 4.823), 1323.95, abs_tol=0.005)
    assert_abs_close(1.5 * (936.41 - 6 * 4.880), 1360.69, abs_tol=0.005)
    assert_abs_close(1189.24 / 649.76, 1.830, abs_tol=0.001)
    assert_abs_close(649.76 + 1189.24, 1839.0, abs_tol=0.01)
    assert_abs_close(1079.34 / 498.72, 2.164, abs_tol=0.001)
    assert_abs_close(1079.34 + 498.72, 1578.06, abs_tol=0.01)
    assert_abs_close((1366.5 / 780.424) ** 3, 5.37, abs_tol=0.005)
    assert_abs_close(1 / 4.589e-2, 21.79, abs_tol=0.005)
    assert_abs_close(CD.e_charge / (2 * math.pi * CD.me) / 1e9, 27.99249, abs_tol=5e-6)

    terms = {
        (3, 0.18212): 1.343,
        (3, 0.10948): 0.863,
        (4, 0.06981): 1.324,
        (3, 0.05566): 0.0029,
        (4, 0.05023): 0.845,
    }
    for (n, binding), printed in terms.items():
        assert_abs_close(n - 1 / math.sqrt(2 * binding), printed, abs_tol=5e-4)
    gaps = (
        (0.18212 - 0.10948, 627.3),
        (0.18212 - 0.05023, 345.5),
        (0.10948 - 0.06981, 1148.7),
        (0.10948 - 0.05566, 846.7),
    )
    for gap, printed in gaps:
        assert_abs_close(hc / (gap * HA), printed, abs_tol=0.2)


def test_polarizability_dispersion_and_diamagnetism() -> None:
    assert_abs_close(9 / (2 * 11**4), 3.074e-4, abs_tol=5e-8)
    assert_abs_close(9 / (171 / 16) ** 4, 6.898e-4, abs_tol=5e-8)
    assert_abs_close((4 / 90) * 6.4389**2, 1.843, abs_tol=5e-4)
    alpha = 162.7
    delta = 0.07731
    assert_abs_close(0.75 * delta * alpha**2, 1535, abs_tol=0.5)
    assert_abs_close(160.7 / alpha, 0.987, abs_tol=0.001)
    assert_abs_close((NIST["Na_I1"].value - NIST["Na_EA"].value) / 2, 2.296, abs_tol=0.001)
    chi = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6 * CD.me) * 6.4389 * A0**2
    assert_abs_close(chi, -6.408e-11, abs_tol=0.001e-11)
    assert_abs_close(chi / (4 * math.pi) * 1e6, -5.100e-6, abs_tol=0.001e-6)


def test_dimer_overlaps_rotors_and_metal() -> None:
    r_bohr = 3.0789e-10 / A0
    assert_abs_close(r_bohr, 5.8183, abs_tol=5e-5)
    assert_abs_close(_overlap3s(0.87 * r_bohr), 0.4957, abs_tol=5e-5)
    w = (171 / 16) * r_bohr
    assert_abs_close((1 + w + w**2 / 3) * math.exp(-w), 1.33e-24, abs_tol=0.01e-24)
    cation = 3.598e-10 / A0
    assert_abs_close(_overlap3s(0.87 * cation), 0.3855, abs_tol=5e-5)
    reduced = 22.9897692820 * CD.u_amu / 2
    assert_abs_close(rotor_cm(CD, reduced * (3.0789e-10) ** 2), 0.15470, abs_tol=5e-6)
    assert_abs_close(rotor_cm(CD, reduced * (3.598e-10) ** 2), 0.11328, abs_tol=5e-6)
    assert_abs_close(6.4 / 9.066, 0.706, abs_tol=0.001)
    assert_abs_close(8.156 / 9.251, 0.882, abs_tol=0.001)
    assert_abs_close(9.001 / 11.339, 0.794, abs_tol=0.001)

    rows = {
        1.6049: (3.771, 4.053, 1.592, 8.79, 3.52),
        1.8130: (4.122, 4.430, 1.119, 6.34, 2.95),
    }
    for rc, (rs_p, a_p, ecoh_p, b_p, ef_p) in rows.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 1, MADELUNG_BCC), 3.2, 4.8)
        energy = empty_core(rs, rc, 1, MADELUNG_BCC)
        ecoh = -NIST["Na_I1"].value - energy * _na23()[2]
        lattice = (8 * math.pi / 3) ** (1 / 3) * rs * A0 * 1e10
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 1, MADELUNG_BCC))
        fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * _na23()[2]
        assert_abs_close(rs, rs_p, abs_tol=0.001)
        assert_abs_close(lattice, a_p, abs_tol=0.001)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.001)
        assert_abs_close(modulus, b_p, abs_tol=0.01)
        assert_abs_close(fermi, ef_p, abs_tol=0.005)
        assert empty_core_second(rs, rc, 1, MADELUNG_BCC) > 0

    lattice_m = 4.2906e-10
    density_n = 2 / lattice_m**3
    rho = density_n * 22.9897692820 * CD.u_amu
    rs = lattice_m * (3 / (8 * math.pi)) ** (1 / 3) / A0
    fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * HA
    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    chi_p = CD.mu_0 * mu_b**2 * 1.5 * density_n / (fermi * CD.e_charge)
    assert_abs_close(density_n, 2.532e28, abs_tol=0.001e28)
    assert_abs_close(rho, 966.6, abs_tol=0.1)
    assert_abs_close(rs, 3.992, abs_tol=0.001)
    assert_abs_close((9 * math.pi / 4) ** (1 / 3) / rs / (A0 * 1e10), 0.9084, abs_tol=5e-5)
    assert_abs_close(fermi, 3.144, abs_tol=0.001)
    assert_abs_close(fermi * CD.e_charge / CD.k_b, 3.65e4, abs_tol=0.01e4)
    assert_abs_close(chi_p, 8.15e-6, abs_tol=0.01e-6)
    assert_abs_close(math.sqrt(3) / 2 * 4.2906, 3.716, abs_tol=0.001)


def test_energy_hierarchy() -> None:
    hc_per_cm = CD.h_planck * CD.c_light / CD.e_charge * 100
    two_b = 2 * 0.15470 * hc_per_cm * 1000
    vibrational = (159.124 - 2 * 0.725) * hc_per_cm * 1000
    zero_point = 79.38 * hc_per_cm * 1000
    melt = CD.k_b * 370.944 / CD.e_charge * 1000
    boil = CD.k_b * 1156.09 / CD.e_charge * 1000
    assert_abs_close(two_b, 0.038, abs_tol=0.001)
    assert_abs_close(vibrational, 19.55, abs_tol=0.01)
    assert_abs_close(zero_point, 9.84, abs_tol=0.01)
    assert_abs_close(0.7466 - zero_point / 1000, 0.7368, abs_tol=0.0001)
    assert_abs_close(melt, 31.97, abs_tol=0.01)
    assert_abs_close(boil, 99.62, abs_tol=0.01)
    assert two_b < vibrational < melt < boil
    assert 0.7368 < 1.113 < 3.144 < NIST["Na_I1"].value < NIST["Na_I2"].value < NIST["Na_I11"].value


@pytest.mark.parametrize("rc", [1.6049, 1.8130])
def test_metal_minimum_is_bound(rc: float) -> None:
    rs = brent(lambda radius: empty_core_prime(radius, rc, 1, MADELUNG_BCC), 3.2, 4.8)
    ecoh = -NIST["Na_I1"].value - empty_core(rs, rc, 1, MADELUNG_BCC) * _na23()[2]
    assert ecoh > 0
