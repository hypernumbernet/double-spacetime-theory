"""Closed-form and numerical checks for papers/atoms/dst-012magnesium.tex.

Algebraic identities live in the Magnesium Lean modules. This file recomputes
the scale table, twelve-charge polyhedra, Dirac and Hylleraas witnesses,
secular 2×2 gains, response formulas, and the HCP empty-core metal from the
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
    brent,
    bulk_modulus_gpa,
    comparison_lower,
    coulomb_groups,
    dirac_binding,
    empty_core,
    empty_core_prime,
    empty_core_second,
    energy_groups,
    golden_min,
    hc_ev_nm,
    hydrogenic_shifts,
    rotor_cm,
    secular_upper,
)
from verify.tolerances import assert_abs_close

CD = load_codata()
HA = CD.hartree_ev
A0 = CD.a0
NIST = load_nist()
Z = 12
MADELUNG_HCP = 1.79168
MASS_24 = 23.98504170
MASS_25 = 24.9858370
MASS_26 = 25.9825930


def _binding() -> float:
    return sum(NIST[f"Mg_I{stage}"].value for stage in range(1, 13))


def _mg(mass_u: float) -> tuple[float, float, float, float]:
    return bare_nucleus(CD, mass_u, Z, _binding())


def _overlap3s(x: float) -> float:
    return (
        1 + x + (7 / 15) * x**2 + (2 / 15) * x**3 + (2 / 75) * x**4
        + (1 / 225) * x**5 + (1 / 1575) * x**6
    ) * math.exp(-x)


def _icosahedron() -> list[tuple[int, float]]:
    root5 = math.sqrt(5.0)
    return [
        (30, math.sqrt(2 - 2 / root5)),
        (30, math.sqrt(2 + 2 / root5)),
        (6, 2.0),
    ]


def _cuboctahedron() -> list[tuple[int, float]]:
    return [(24, 1.0), (12, math.sqrt(2.0)), (24, math.sqrt(3.0)), (6, 2.0)]


def _hex_antiprism(height: float) -> list[tuple[int, float]]:
    radius = math.sqrt(1.0 - height * height)
    chords = [(12, radius), (12, math.sqrt(3.0) * radius), (6, 2 * radius)]
    for step in (1, 2, 3):
        angle = (2 * step - 1) * math.pi / 6
        length = math.sqrt(4 * height * height + 2 * radius * radius * (1 - math.cos(angle)))
        chords.append((12, length))
    return chords


def test_mg24_mass_and_scale_table() -> None:
    """Bare nuclear masses, reduced Rydberg, and the three length rows."""
    ratio, eta, ha, ry = _mg(MASS_24)
    _, eta25, _, ry25 = _mg(MASS_25)
    _, eta26, ha26, ry26 = _mg(MASS_26)
    assert_abs_close(ratio, 43710.07, abs_tol=0.005)
    assert_abs_close(eta, 0.9999771225, abs_tol=5e-11)
    assert_abs_close(ha, 27.210764, abs_tol=5e-7)
    assert_abs_close(_mg(MASS_25)[0], 45534.41, abs_tol=0.005)
    assert_abs_close(eta25, 0.9999780391, abs_tol=5e-11)
    assert_abs_close(_mg(MASS_26)[0], 47351.38, abs_tol=0.005)
    assert_abs_close(eta26, 0.9999788817, abs_tol=5e-11)
    assert_abs_close(ha26, 27.210812, abs_tol=5e-7)
    assert_abs_close(A0 * 1e12 / (eta * Z), 4.40991, abs_tol=5e-6)
    assert_abs_close(-144 * ry, -1959.17499, abs_tol=5e-6)
    assert_abs_close(144 * (ry25 - ry) * 1000, 1.796, abs_tol=0.001)
    assert_abs_close(144 * (ry26 - ry) * 1000, 3.447, abs_tol=0.001)
    assert_abs_close(channel_null_radius(1.0, 0), 0.545772, abs_tol=5e-7)
    assert_abs_close(channel_null_radius(CD.ell_q, 0), 7.54e-37, abs_tol=0.01e-37)
    assert_abs_close(1 / (3 * CD.alpha), 45.6787, abs_tol=5e-5)

    d1, split = hydrogenic_shifts(ry, eta, Z, CD.alpha)
    assert_abs_close(d1, 1372.46, abs_tol=0.005)
    assert_abs_close(split, 114.372, abs_tol=5e-4)
    d1, split = hydrogenic_shifts(ry, eta, Z, CD.alpha**2)
    assert_abs_close(d1, 10.0153, abs_tol=5e-5)
    assert_abs_close(split, 0.83461, abs_tol=5e-6)
    d1, split = hydrogenic_shifts(ry, eta, Z, CD.lambda_q)
    assert_abs_close(d1, 4.91e-21, abs_tol=0.01e-21)
    assert_abs_close(split, 4.09e-22, abs_tol=0.01e-22)

    binding = 144 * ry
    for ell, printed_pw, printed_lb in (
        (CD.alpha, 0.05662, 91.98),
        (CD.alpha**2, 4.13e-4, 0.8086),
    ):
        pw, lower = comparison_lower(binding, Z, eta, ell)
        assert_abs_close(pw, printed_pw, abs_tol=5e-6 if ell == CD.alpha else 5e-7)
        assert_abs_close(lower, printed_lb, abs_tol=0.005 if ell == CD.alpha else 5e-5)


def test_twelve_charge_signed_well_table() -> None:
    """Far-field sums, outermost-well minima, and the six ordering crossings."""
    height = golden_min(lambda h: coulomb_groups(_hex_antiprism(h)), 0.40, 0.70)
    assert_abs_close(height, 0.5299164, abs_tol=5e-7)
    specs = {
        "Ih": _icosahedron(),
        "Oh": _cuboctahedron(),
        "D6d": _hex_antiprism(height),
        "D10h": bipyramid_chords(10),
    }
    expected_sum = {
        "Ih": 49.1652531,
        "Oh": 49.3416878,
        "D6d": 49.9655168,
        "D10h": 53.2666346,
    }
    expected = {
        "Ih": (4.09710, 1.10661, 1.16355, -20.09073, 4.504),
        "Oh": (4.11181, 1.10665, 1.10665, -20.09339, 4.530),
        "D6d": (4.16379, 1.10617, 0.93808, -20.10008, 4.605),
        "D10h": (4.43889, 1.10248, 0.68137, -20.11939, 4.875),
    }
    for name, chords in specs.items():
        assert sum(mult for mult, _ in chords) == 66
        assert_abs_close(coulomb_groups(chords), expected_sum[name], abs_tol=5e-7)
        c_far = coulomb_groups(chords) / Z
        root, energy, curv, short = breathing_groups(chords, Z)
        c_exp, x_exp, d_exp, v_exp, c2_exp = expected[name]
        assert_abs_close(c_far, c_exp, abs_tol=5e-6)
        assert_abs_close(root, x_exp, abs_tol=5e-6)
        assert_abs_close(short, d_exp, abs_tol=5e-6)
        assert_abs_close(energy, v_exp, abs_tol=5e-6)
        assert_abs_close(curv, c2_exp, abs_tol=0.001)
        assert short > channel_null_radius(1.0, 0)

    crossings = {
        ("Ih", "Oh"): (1.70923, -0.00711, 0.00266),
        ("Ih", "D6d"): (1.61064, -0.03342, 0.00936),
        ("Oh", "D6d"): (1.58044, -0.02631, 0.00670),
        ("Ih", "D10h"): (1.49527, -0.16362, 0.02874),
        ("Oh", "D10h"): (1.48239, -0.15651, 0.02608),
        ("D6d", "D10h"): (1.45841, -0.13020, 0.01938),
    }
    for (left, right), (printed, at_3, at_110) in crossings.items():
        diff = lambda radius, left=left, right=right: (
            energy_groups(radius, specs[left], Z) - energy_groups(radius, specs[right], Z)
        )
        root = brent(diff, printed - 0.05, printed + 0.05)
        assert_abs_close(root, printed, abs_tol=5e-5)
        assert_abs_close(diff(3.0), at_3, abs_tol=5e-6)
        assert_abs_close(diff(1.10), at_110, abs_tol=5e-6)


def test_dirac_doublet_and_lyman() -> None:
    _, eta, _, _ = _mg(MASS_24)
    b1 = dirac_binding(CD, Z, eta, 1, 0.5)
    b2s = dirac_binding(CD, Z, eta, 2, 0.5)
    b2p = dirac_binding(CD, Z, eta, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert_abs_close(b1, 1962.945291, abs_tol=5e-7)
    assert_abs_close(b1 - NIST["Mg_I12"].value, 0.28140, abs_tol=1e-5)
    assert_abs_close(b2s, 490.97219, abs_tol=5e-6)
    assert_abs_close(b2p, 490.02871, abs_tol=5e-6)
    assert_abs_close(b2s - b2p, 0.94348, abs_tol=5e-6)
    assert_abs_close(hc / (b1 - b2p), 0.84176, abs_tol=5e-6)
    assert_abs_close(hc / (b1 - b2s), 0.84230, abs_tol=5e-6)


def test_hylleraas_witnesses_and_soft_xray() -> None:
    ratio, eta, _, _ = _mg(MASS_24)
    ratio26 = _mg(MASS_26)[0]
    hc = hc_ev_nm(CD)
    assert_abs_close(-34969 / 256, -136.597656, abs_tol=5e-7)
    i_one = (136.597656 - 72.0) * HA
    i_six = (136.655675 - 72.0) * HA
    mp24 = (1.4831 / ratio) * HA * 1000
    mp26 = (1.4831 / ratio26) * HA * 1000
    assert_abs_close(i_one, 1757.792, abs_tol=0.001)
    assert_abs_close(i_six, 1759.371, abs_tol=0.001)
    assert_abs_close(mp24, 0.923, abs_tol=0.001)
    assert_abs_close(mp26, 0.852, abs_tol=0.001)
    assert_abs_close(i_six * eta - mp24 / 1000, 1759.329, abs_tol=0.001)
    assert_abs_close(i_six * (_mg(MASS_26)[1] - eta) * 1000, 3.095, abs_tol=0.001)
    assert_abs_close(mp24 - mp26, 0.071, abs_tol=0.001)
    assert_abs_close(1.687 * (12 / 11) ** 4, 2.39, abs_tol=0.005)

    ground = -136.65568
    for excited, printed in ((-87.02798, 0.9181), (-87.35801, 0.9243), (-87.78741, 0.9324)):
        assert_abs_close(hc / ((excited - ground) * HA), printed, abs_tol=1e-4)
    assert_abs_close(hc / ((-87.35801 - -87.78741) * HA), 106.11, abs_tol=0.005)
    assert_abs_close(secular_upper(-136.50000, -87.35631, 1.79764), -87.31976, abs_tol=5e-6)
    assert_abs_close((-87.31976 - -87.35801) * HA, 1.041, abs_tol=0.001)


def test_polarizability_dispersion_and_diamagnetism() -> None:
    assert_abs_close(9 / (2 * 12**4), 2.170e-4, abs_tol=5e-8)
    assert_abs_close(9 / (187 / 16) ** 4, 4.823e-4, abs_tol=5e-8)
    assert_abs_close((4 / 90) * 4.7518**2, 1.004, abs_tol=5e-4)
    alpha = 1.83 / 0.15971**2
    assert_abs_close(alpha, 71.75, abs_tol=0.01)
    assert_abs_close(0.75 * 0.15971 * 71.2**2, 607.2, abs_tol=0.1)
    assert_abs_close(0.75 * 0.15971 * alpha**2, 616.6, abs_tol=0.1)
    assert_abs_close(NIST["Mg_I1"].value / 2, 3.823, abs_tol=0.001)
    for moment, printed_si, printed_cgs in (
        (4.7518, -4.729e-11, -3.763e-6),
        (27.993, -2.786e-10, -2.217e-5),
    ):
        chi = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6 * CD.me) * moment * A0**2
        assert_abs_close(chi, printed_si, abs_tol=0.001 * abs(printed_si))
        assert_abs_close(chi / (4 * math.pi) * 1e6, printed_cgs, abs_tol=0.001 * abs(printed_cgs))


def test_dimer_overlaps_rotors_and_metal() -> None:
    r_bohr = 3.890e-10 / A0
    assert_abs_close(r_bohr, 7.3510, abs_tol=5e-5)
    overlap = _overlap3s(0.9515 * r_bohr)
    assert_abs_close(overlap, 0.2650, abs_tol=5e-5)
    assert_abs_close((1 + overlap) / (1 - overlap), 1.721, abs_tol=0.001)
    w = (187 / 16) * r_bohr
    assert_abs_close((1 + w + w**2 / 3) * math.exp(-w), 1.24e-34, abs_tol=0.01e-34)
    cation = 3.015e-10 / A0
    assert_abs_close(_overlap3s(0.9515 * cation), 0.4481, abs_tol=5e-5)
    reduced = MASS_24 * CD.u_amu / 2
    assert_abs_close(rotor_cm(CD, reduced * (3.890e-10) ** 2), 0.09289, abs_tol=5e-6)
    assert_abs_close(rotor_cm(CD, reduced * (3.015e-10) ** 2), 0.15464, abs_tol=5e-6)
    hydrogen = 1.00782503224 * CD.u_amu
    hydride = rotor_cm(CD, 2 * hydrogen * (1.703327e-10) ** 2)
    assert_abs_close(hydride, 2.8826, abs_tol=5e-5)
    hc_per_cm = CD.h_planck * CD.c_light / CD.e_charge * 100
    assert_abs_close(430.3 * hc_per_cm * 1000, 53.35, abs_tol=0.01)
    assert_abs_close(405.1 * hc_per_cm * 1000, 50.23, abs_tol=0.01)
    assert_abs_close(10572.3 * hc_per_cm, 1.3108, abs_tol=5e-5)
    assert_abs_close(math.sqrt(8 / 3), 1.6330, abs_tol=5e-5)

    rows = {
        1.3787: (2.772, 3.344, 1.387, 40.6, 6.52, 0.1441),
        1.5405: (3.009, 3.629, -0.212, 29.9, 5.54, 0.1154),
    }
    ionization = NIST["Mg_I1"].value + NIST["Mg_I2"].value
    ha = _mg(MASS_24)[2]
    for rc, (rs_p, a_p, ecoh_p, b_p, ef_p, curv_p) in rows.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 2, MADELUNG_HCP), 2.3, 3.6)
        energy = empty_core(rs, rc, 2, MADELUNG_HCP)
        second = empty_core_second(rs, rc, 2, MADELUNG_HCP)
        ecoh = -ionization - 2 * energy * ha
        lattice = (16 * math.pi / (3 * math.sqrt(2))) ** (1 / 3) * rs * A0 * 1e10
        assert_abs_close(rs, rs_p, abs_tol=0.001)
        assert_abs_close(lattice, a_p, abs_tol=0.001)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.001)
        assert_abs_close(bulk_modulus_gpa(CD, rs, second), b_p, abs_tol=0.05)
        assert_abs_close(0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * ha, ef_p, abs_tol=0.005)
        assert_abs_close(second, curv_p, abs_tol=0.001)
        assert second > 0

    a = 3.2094e-10
    c = 5.2108e-10
    density_n = 4 / ((math.sqrt(3) / 2) * a**2 * c)
    mean_u = 0.7899 * MASS_24 + 0.1000 * MASS_25 + 0.1101 * MASS_26
    # Two valence electrons per atom: volume per electron is half the atomic volume.
    rs = ((math.sqrt(3) / 8) * a**2 * c) ** (1 / 3) * (3 / (4 * math.pi)) ** (1 / 3) / A0
    fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * HA
    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    chi_p = CD.mu_0 * mu_b**2 * 1.5 * density_n / (fermi * CD.e_charge)
    assert_abs_close(c / a, 1.6236, abs_tol=5e-5)
    assert_abs_close(math.sqrt(a**2 / 3 + c**2 / 4) * 1e10, 3.1971, abs_tol=5e-5)
    assert_abs_close(density_n, 8.606e28, abs_tol=0.001e28)
    assert_abs_close(density_n / 2 * MASS_24 * CD.u_amu, 1713.7, abs_tol=0.1)
    assert_abs_close(density_n / 2 * mean_u * CD.u_amu, 1736.6, abs_tol=0.1)
    assert_abs_close(rs, 2.655, abs_tol=0.001)
    assert_abs_close((9 * math.pi / 4) ** (1 / 3) / rs / (A0 * 1e10), 1.3658, abs_tol=5e-5)
    assert_abs_close(fermi, 7.108, abs_tol=0.001)
    assert_abs_close(fermi * CD.e_charge / CD.k_b, 8.25e4, abs_tol=0.01e4)
    assert_abs_close(chi_p, 1.23e-5, abs_tol=0.01e-5)


@pytest.mark.parametrize(
    ("rc", "bound"),
    [(1.3787, True), (1.5405, False)],
)
def test_metal_cohesion_sign(rc: float, bound: bool) -> None:
    rs = brent(lambda radius: empty_core_prime(radius, rc, 2, MADELUNG_HCP), 2.3, 3.6)
    ionization = NIST["Mg_I1"].value + NIST["Mg_I2"].value
    ecoh = -ionization - 2 * empty_core(rs, rc, 2, MADELUNG_HCP) * _mg(MASS_24)[2]
    assert (ecoh > 0) is bound
