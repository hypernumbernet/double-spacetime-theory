"""Closed-form and numerical checks for papers/atoms/dst-013aluminium.tex.

Algebraic identities live in the Aluminium Lean modules. This file recomputes
the scale table, the constructible thirteen-charge polyhedra, Dirac and
Hylleraas witnesses, secular 2×2 gains, the Van Vleck moment, and the FCC
empty-core metal from the expressions printed in the paper. The ``C_{2v}``
Thomson minimizer is quoted only as a pair sum; its vertex coordinates are
not printed, so its breathing minimum is not recomputed here. NIST ionization
energies are read from data/, not retyped as proofs.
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
Z = 13
MADELUNG_FCC = 1.79175
MASS_27 = 26.98153841
MASS_26 = 25.98689186


def _binding() -> float:
    return sum(NIST[f"Al_I{stage}"].value for stage in range(1, 14))


def _al(mass_u: float) -> tuple[float, float, float, float]:
    return bare_nucleus(CD, mass_u, Z, _binding())


def _overlap3s(x: float) -> float:
    return (
        1 + x + (7 / 15) * x**2 + (2 / 15) * x**3 + (2 / 75) * x**4
        + (1 / 225) * x**5 + (1 / 1575) * x**6
    ) * math.exp(-x)


def _overlap3p_pi(x: float) -> float:
    return (
        1 + x + (34 / 75) * x**2 + (3 / 25) * x**3 + (31 / 1575) * x**4 + (1 / 525) * x**5
    ) * math.exp(-x)


def _overlap3p_sig(x: float) -> float:
    return (
        -1 - x - (9 / 25) * x**2 - (2 / 75) * x**3
        + (34 / 1575) * x**4 + (13 / 1575) * x**5 + (1 / 525) * x**6
    ) * math.exp(-x)


def _ring(height: float, n_side: int, twist: float) -> list[tuple[float, float, float]]:
    radius = math.sqrt(1.0 - height * height)
    return [
        (
            radius * math.cos(twist + k * 2 * math.pi / n_side),
            radius * math.sin(twist + k * 2 * math.pi / n_side),
            height,
        )
        for k in range(n_side)
    ]


def _c4v_lengths() -> list[float]:
    """Capped staggered squares at the printed heights, twists ``0, π/4, π/2``."""
    heights = (0.5429435, -0.0619618, -0.7306043)
    points = [(0.0, 0.0, 1.0)]
    for index, height in enumerate(heights):
        points.extend(_ring(height, 4, index * math.pi / 4))
    return pair_lengths(points)


def _c6v_lengths(h1: float, h2: float) -> list[float]:
    points = [(0.0, 0.0, 1.0), *_ring(h1, 6, 0.0), *_ring(-h2, 6, math.pi / 6)]
    return pair_lengths(points)


def _c6v_minimum() -> tuple[float, float]:
    h1, h2 = 0.41, 0.57
    for _ in range(8):
        h1 = golden_min(lambda height, h2=h2: coulomb_lengths(_c6v_lengths(height, h2)), 0.25, 0.60)
        h2 = golden_min(lambda height, h1=h1: coulomb_lengths(_c6v_lengths(h1, height)), 0.40, 0.75)
    return h1, h2


def _mu_eff(temp: float) -> float:
    x = 161.23 / temp
    numer = 2 / 3 + (80 / 3) * math.exp(-x) + (8 / 3) * (1 - math.exp(-x)) / x
    denom = 2 + 4 * math.exp(-x)
    return math.sqrt(numer / denom)


def test_al27_mass_and_scale_table() -> None:
    """Bare nuclear masses, reduced Rydberg, and the three length rows."""
    ratio, eta, ha, ry = _al(MASS_27)
    _, eta26, _, ry26 = _al(MASS_26)
    assert_abs_close(ratio, 49171.35, abs_tol=0.005)
    assert_abs_close(eta, 0.9999796634, abs_tol=5e-11)
    assert_abs_close(ha, 27.210833, abs_tol=5e-7)
    assert_abs_close(_al(MASS_26)[0], 47358.22, abs_tol=0.005)
    assert_abs_close(eta26, 0.9999788848, abs_tol=5e-11)
    assert_abs_close(A0 * 1e12 / (eta * Z), 4.07068, abs_tol=5e-6)
    assert_abs_close(-169 * ry, -2299.31538, abs_tol=5e-6)
    assert_abs_close(169 * (ry - ry26) * 1000, 1.790, abs_tol=0.001)
    assert_abs_close(channel_null_radius(1.0, 0), 0.545772, abs_tol=5e-7)
    assert_abs_close(channel_null_radius(CD.ell_q, 0), 7.54e-37, abs_tol=0.01e-37)
    assert_abs_close(4 / (Z * CD.alpha), 42.1649, abs_tol=5e-5)
    assert_abs_close(2197 / 1728, 1.2714, abs_tol=5e-5)

    d1, split = hydrogenic_shifts(ry, eta, Z, CD.alpha)
    assert_abs_close(d1, 1745.0, abs_tol=0.05)
    assert_abs_close(split, 145.41, abs_tol=0.005)
    d1, split = hydrogenic_shifts(ry, eta, Z, CD.alpha**2)
    assert_abs_close(d1, 12.734, abs_tol=0.001)
    assert_abs_close(split, 1.0611, abs_tol=5e-5)
    d1, split = hydrogenic_shifts(ry, eta, Z, CD.lambda_q)
    assert_abs_close(d1, 6.24e-21, abs_tol=0.01e-21)
    assert_abs_close(split, 5.20e-22, abs_tol=0.01e-22)

    binding = 169 * ry
    for ell, printed_pw, printed_lb in (
        (CD.alpha, 0.06134, 114.75),
        (CD.alpha**2, 4.48e-4, 1.0280),
    ):
        pw, lower = comparison_lower(binding, Z, eta, ell)
        assert_abs_close(pw, printed_pw, abs_tol=5e-6 if ell == CD.alpha else 5e-7)
        assert_abs_close(lower, printed_lb, abs_tol=0.005 if ell == CD.alpha else 5e-5)


def test_thirteen_charge_signed_well_table() -> None:
    """C4v, C6v, and D11h. The C2v vertex set is not printed."""
    c4v = _c4v_lengths()
    assert len(c4v) == 78
    assert_abs_close(coulomb_lengths(c4v), 58.8995330, abs_tol=5e-7)
    h1, h2 = _c6v_minimum()
    assert_abs_close(h1, 0.4104938, abs_tol=5e-7)
    assert_abs_close(h2, 0.5690256, abs_tol=5e-7)
    c6v = _c6v_lengths(h1, h2)
    assert len(c6v) == 78
    assert_abs_close(coulomb_lengths(c6v), 59.1948605, abs_tol=5e-7)
    d11 = bipyramid_chords(11)
    assert sum(mult for mult, _ in d11) == 78
    assert_abs_close(coulomb_groups(d11), 64.6320243, abs_tol=5e-7)
    assert_abs_close(58.8532306 / Z, 4.52717, abs_tol=5e-6)

    expected = {
        "C4v": (4.53073, 1.10472, 1.03747, -23.44434, 5.322),
        "C6v": (4.55345, 1.10468, 0.90840, -23.44737, 5.356),
        "D11h": (4.97169, 1.10172, 0.62078, -23.47814, 5.756),
    }
    lengths = {"C4v": c4v, "C6v": c6v}

    def energy_of(name: str, radius: float) -> float:
        if name == "D11h":
            return energy_groups(radius, d11, Z)
        return energy_lengths(radius, lengths[name], Z)

    for name in ("C4v", "C6v"):
        c_far = coulomb_lengths(lengths[name]) / Z
        root, energy, curv, short = breathing_lengths(lengths[name], Z)
        c_exp, x_exp, d_exp, v_exp, c2_exp = expected[name]
        assert_abs_close(c_far, c_exp, abs_tol=5e-6)
        assert_abs_close(root, x_exp, abs_tol=5e-6)
        assert_abs_close(short, d_exp, abs_tol=5e-6)
        assert_abs_close(energy, v_exp, abs_tol=5e-6)
        assert_abs_close(curv, c2_exp, abs_tol=0.001)
        assert short > channel_null_radius(1.0, 0)
    c_far = coulomb_groups(d11) / Z
    root, energy, curv, short = breathing_groups(d11, Z)
    c_exp, x_exp, d_exp, v_exp, c2_exp = expected["D11h"]
    assert_abs_close(c_far, c_exp, abs_tol=5e-6)
    assert_abs_close(root, x_exp, abs_tol=5e-6)
    assert_abs_close(short, d_exp, abs_tol=5e-6)
    assert_abs_close(energy, v_exp, abs_tol=5e-6)
    assert_abs_close(curv, c2_exp, abs_tol=0.001)

    crossings = {
        ("C4v", "C6v"): (1.61000, -0.01174, 0.00303),
        ("C4v", "D11h"): (1.50135, -0.21043, 0.03385),
        ("C6v", "D11h"): (1.49356, -0.19870, 0.03082),
    }
    for (left, right), (printed, at_3, at_110) in crossings.items():
        diff = lambda radius, left=left, right=right: energy_of(left, radius) - energy_of(right, radius)
        root = brent(diff, printed - 0.05, printed + 0.05)
        assert_abs_close(root, printed, abs_tol=5e-5)
        assert_abs_close(diff(3.0), at_3, abs_tol=5e-6)
        assert_abs_close(diff(1.10), at_110, abs_tol=5e-6)


def test_dirac_doublet_and_lyman() -> None:
    _, eta, _, _ = _al(MASS_27)
    b1 = dirac_binding(CD, Z, eta, 1, 0.5)
    b2s = dirac_binding(CD, Z, eta, 2, 0.5)
    b2p = dirac_binding(CD, Z, eta, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert_abs_close(b1, 2304.511946, abs_tol=5e-7)
    assert_abs_close(b1 - NIST["Al_I13"].value, 0.37159, abs_tol=1e-5)
    assert_abs_close(b2s, 576.45314, abs_tol=5e-6)
    assert_abs_close(b2p, 575.15253, abs_tol=5e-6)
    assert_abs_close(b2s - b2p, 1.30061, abs_tol=5e-6)
    assert_abs_close(hc / (b1 - b2p), 0.71694, abs_tol=5e-6)
    assert_abs_close(hc / (b1 - b2s), 0.71748, abs_tol=5e-6)


def test_hylleraas_witnesses_and_soft_xray() -> None:
    ratio, eta, _, _ = _al(MASS_27)
    hc = hc_ev_nm(CD)
    assert_abs_close(-41209 / 256, -160.972656, abs_tol=5e-7)
    i_one = (160.972656 - 84.5) * HA
    i_six = (161.030438 - 84.5) * HA
    mp = (1.5618 / ratio) * HA * 1000
    assert_abs_close(i_one, 2080.927, abs_tol=0.001)
    assert_abs_close(i_six, 2082.499, abs_tol=0.001)
    assert_abs_close(mp, 0.864, abs_tol=0.001)
    assert_abs_close(i_six * eta - mp / 1000, 2082.456, abs_tol=0.001)
    assert_abs_close(2.476 * (13 / 12) ** 4, 3.41, abs_tol=0.005)
    assert_abs_close(secular_upper(-160.87500, -102.74979, 2.15374), -102.71276, abs_tol=5e-6)
    assert_abs_close(secular_lower(-191.58492, -189.35229, 0.39423), -191.74939, abs_tol=1e-5)

    ground = -161.03044
    for excited, printed in ((-102.39312, 0.7771), (-102.75709, 0.7819), (-103.22442, 0.7882)):
        assert_abs_close(hc / ((excited - ground) * HA), printed, abs_tol=1e-4)
    assert_abs_close(hc / ((-102.75709 - -103.22442) * HA), 97.50, abs_tol=0.005)
    assert_abs_close((-102.71276 - -102.75709) * HA, 1.206, abs_tol=0.001)


def test_van_vleck_polarizability_and_dispersion() -> None:
    assert_abs_close(
        [_mu_eff(t) for t in (10, 50, 161.23, 300, 1000)],
        [0.645, 1.081, 1.872, 2.055, 2.186],
        abs_tol=0.001,
    )
    assert_abs_close(_mu_eff(1e-6), 1 / math.sqrt(3), abs_tol=1e-4)
    assert_abs_close(9 / (2 * 13**4), 1.576e-4, abs_tol=5e-8)
    assert_abs_close(9 / (203 / 16) ** 4, 3.473e-4, abs_tol=5e-8)
    assert_abs_close((4 / 90) * 3.6361**2, 0.588, abs_tol=5e-4)
    assert_abs_close(1.742 / 0.27271**2, 23.42, abs_tol=0.01)
    assert_abs_close((111.0 + 2 * 81.7) / 3, 91.5, abs_tol=0.05)
    assert_abs_close((81.7 - 111.0) / 3, -9.78, abs_tol=0.02)
    assert (81.7 - 111.0) / 3 < 0
    assert_abs_close(0.75 * 0.21998 * 57.8**2, 551.2, abs_tol=0.1)
    chi = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6 * CD.me) * 3.6361 * A0**2
    assert_abs_close(chi, -3.619e-11, abs_tol=0.001e-11)
    assert_abs_close(chi / (4 * math.pi) * 1e6, -2.880e-6, abs_tol=0.001e-6)
    hc_per_cm = CD.h_planck * CD.c_light / CD.e_charge * 100
    assert_abs_close(112.061 * hc_per_cm * CD.e_charge / CD.k_b, 161.23, abs_tol=0.01)
    assert_abs_close((NIST["Al_I1"].value - NIST["Al_EA"].value) / 2, 2.776, abs_tol=0.001)


def test_overlaps_rotors_and_metal() -> None:
    for bond_m, zeta_s, zeta_p, s_s, s_sig, s_pi in (
        (2.701e-10, 1.1937, 0.8562, 0.3640, 0.2508, 0.4333),
        (2.466e-10, 1.1937, 0.8562, 0.4298, 0.1681, 0.4948),
    ):
        bond = bond_m / A0
        assert_abs_close(_overlap3s(zeta_s * bond), s_s, abs_tol=5e-5)
        assert_abs_close(_overlap3p_sig(zeta_p * bond), s_sig, abs_tol=5e-5)
        assert_abs_close(_overlap3p_pi(zeta_p * bond), s_pi, abs_tol=5e-5)
    w = (203 / 16) * (2.701e-10 / A0)
    assert_abs_close((1 + w + w**2 / 3) * math.exp(-w), 1.1e-25, abs_tol=0.1e-25)
    reduced = MASS_27 * CD.u_amu / 2
    assert_abs_close(rotor_cm(CD, reduced * (2.701e-10) ** 2), 0.17128, abs_tol=5e-6)
    assert_abs_close(rotor_cm(CD, reduced * (2.466e-10) ** 2), 0.20548, abs_tol=5e-6)
    hydrogen = 1.00782503224 * CD.u_amu
    hydride = rotor_cm(CD, 1.5 * hydrogen * (1.578e-10) ** 2)
    assert_abs_close(hydride, 4.478, abs_tol=0.001)
    assert_abs_close(hydride / 2, 2.239, abs_tol=0.001)
    assert_abs_close(math.degrees(math.acos(-0.5)), 120.0, abs_tol=1e-9)

    rows = {
        1.2066: (2.209, 4.314, 1.099, 121.9, 10.27, 0.345),
        1.3399: (2.386, 4.659, -2.333, 91.6, 8.80, None),
        1.120: (2.095, 4.091, 3.577, 148.3, 11.42, None),
    }
    ionization = NIST["Al_I1"].value + NIST["Al_I2"].value + NIST["Al_I3"].value
    ha = _al(MASS_27)[2]
    for rc, (rs_p, a_p, ecoh_p, b_p, ef_p, curv_p) in rows.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 3, MADELUNG_FCC), 1.8, 2.8)
        energy = empty_core(rs, rc, 3, MADELUNG_FCC)
        second = empty_core_second(rs, rc, 3, MADELUNG_FCC)
        ecoh = -ionization - 3 * energy * ha
        lattice = (16 * math.pi) ** (1 / 3) * rs * A0 * 1e10
        assert_abs_close(rs, rs_p, abs_tol=0.001)
        assert_abs_close(lattice, a_p, abs_tol=0.001)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.002)
        assert_abs_close(bulk_modulus_gpa(CD, rs, second), b_p, abs_tol=0.1)
        assert_abs_close(0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * ha, ef_p, abs_tol=0.01)
        if curv_p is not None:
            assert_abs_close(second, curv_p, abs_tol=0.001)

    lattice_m = 4.0495e-10
    density_n = 12 / lattice_m**3
    rs = lattice_m * (1 / (16 * math.pi)) ** (1 / 3) / A0
    fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * HA
    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    chi_p = CD.mu_0 * mu_b**2 * 1.5 * density_n / (fermi * CD.e_charge)
    assert_abs_close(density_n, 1.8071e29, abs_tol=0.0001e29)
    assert_abs_close(density_n / 3 * MASS_27 * CD.u_amu, 2698.8, abs_tol=0.1)
    assert_abs_close(rs, 2.0735, abs_tol=5e-5)
    assert_abs_close((9 * math.pi / 4) ** (1 / 3) / rs / (A0 * 1e10), 1.7490, abs_tol=5e-5)
    assert_abs_close(fermi, 11.655, abs_tol=0.001)
    assert_abs_close(fermi * CD.e_charge / CD.k_b, 1.353e5, abs_tol=0.001e5)
    assert_abs_close(chi_p, 1.57e-5, abs_tol=0.01e-5)
    assert_abs_close(lattice_m / math.sqrt(2) * 1e10, 2.8634, abs_tol=5e-5)
    assert_abs_close(CD.k_b * 1.18 / CD.e_charge * 1000, 0.102, abs_tol=0.001)


@pytest.mark.parametrize(("rc", "bound"), [(1.2066, True), (1.3399, False), (1.120, True)])
def test_metal_cohesion_sign(rc: float, bound: bool) -> None:
    rs = brent(lambda radius: empty_core_prime(radius, rc, 3, MADELUNG_FCC), 1.8, 2.8)
    ionization = NIST["Al_I1"].value + NIST["Al_I2"].value + NIST["Al_I3"].value
    ecoh = -ionization - 3 * empty_core(rs, rc, 3, MADELUNG_FCC) * _al(MASS_27)[2]
    assert (ecoh > 0) is bound
