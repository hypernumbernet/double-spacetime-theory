"""Closed-form and numerical checks for papers/atoms/dst-015phosphorus.tex.

Algebraic identities live in the Phosphorus Lean modules. This file recomputes
the scale table, fifteen-charge polyhedra, secular gains, response formulas,
and the z=5 empty-core metal from the expressions printed in the paper.
NIST ionization energies are read from data/, not retyped as proofs.
"""

from __future__ import annotations

import math

import pytest

from calc.constants import load_codata, load_nist
from calc.core import channel_beta, channel_null_radius, channel_omega, kappa
from verify.tolerances import assert_abs_close

CD = load_codata()
HA = CD.hartree_ev
A0 = CD.a0
NIST = load_nist()


def _p31() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for the bare ``³¹P`` nucleus."""
    binding = sum(NIST[f"P_I{stage}"].value for stage in range(1, 16))
    mass = (
        30.9737619977 * CD.u_amu
        - 15 * CD.me
        + binding * CD.e_charge / CD.c_light**2
    )
    ratio = mass / CD.me
    eta = 1.0 / (1.0 + CD.me / mass)
    ha = HA * eta
    return ratio, eta, ha, ha / 2


def _beta(u: float) -> float:
    return math.sqrt(2.0) * math.asinh(math.sqrt(u))


def _v(x: float) -> float:
    omega = math.cos(_beta(1.0 / x))
    return (1.0 - omega**4) / 4.0


def _v_prime(x: float) -> float:
    u = 1.0 / x
    beta = _beta(u)
    omega = math.cos(beta)
    dv_du = (omega**3) * math.sin(beta) / (math.sqrt(2.0) * math.sqrt(u * (1.0 + u)))
    return dv_du * (-1.0 / x**2)


def _brent(func, left: float, right: float) -> float:
    fa, fb = func(left), func(right)
    if fa * fb > 0:
        raise AssertionError(f"no root on [{left}, {right}]")
    for _ in range(80):
        mid = 0.5 * (left + right)
        fm = func(mid)
        if abs(right - left) < 1e-12:
            return mid
        if fa * fm <= 0:
            right, fb = mid, fm
        else:
            left, fa = mid, fm
    return 0.5 * (left + right)


def _golden_min(func, left: float, right: float) -> float:
    ratio = (math.sqrt(5.0) - 1.0) / 2.0
    c = right - ratio * (right - left)
    d = left + ratio * (right - left)
    fc, fd = func(c), func(d)
    for _ in range(80):
        if abs(right - left) < 1e-12:
            return 0.5 * (left + right)
        if fc < fd:
            right, d, fd = d, c, fc
            c = right - ratio * (right - left)
            fc = func(c)
        else:
            left, c, fc = c, d, fd
            d = left + ratio * (right - left)
            fd = func(d)
    return 0.5 * (left + right)


def _pair_lengths(points: list[tuple[float, float, float]]) -> list[float]:
    lengths: list[float] = []
    for i, pi in enumerate(points):
        for pj in points[i + 1 :]:
            lengths.append(math.dist(pi, pj))
    return lengths


def _pentagon(height: float, twist: float) -> list[tuple[float, float, float]]:
    rho = math.sqrt(1.0 - height * height)
    return [
        (
            rho * math.cos(twist + k * 2 * math.pi / 5),
            rho * math.sin(twist + k * 2 * math.pi / 5),
            height,
        )
        for k in range(5)
    ]


def _pentagonal_stack(height: float, stagger: bool) -> list[float]:
    twist = math.pi / 5 if stagger else 0.0
    points = [
        *_pentagon(0.0, 0.0),
        *_pentagon(height, twist),
        *_pentagon(-height, twist),
    ]
    return _pair_lengths(points)


def _triangular_stack(h1: float, h2: float, phi1: float, phi2: float) -> list[float]:
    def ring(height: float, phi: float) -> list[tuple[float, float, float]]:
        rho = math.sqrt(1.0 - height * height)
        return [
            (
                rho * math.cos(phi + k * 2 * math.pi / 3),
                rho * math.sin(phi + k * 2 * math.pi / 3),
                height,
            )
            for k in range(3)
        ]

    points = [
        *ring(h1, phi1),
        *ring(h2, phi2),
        *ring(0.0, 0.0),
        *ring(-h2, -phi2),
        *ring(-h1, -phi1),
    ]
    return _pair_lengths(points)


def _bipyramid(n_eq: int) -> list[tuple[int, float]]:
    """Closed chords of an ``n_eq``-gonal bipyramid on the unit sphere.

    Equatorial steps run through ``j = 1, …, floor((n-1)/2)``. An even polygon
    replaces the final step by ``n/2`` diameters of length 2.
    """
    chords = [(1, 2.0), (2 * n_eq, math.sqrt(2.0))]
    last = n_eq // 2
    for step in range(1, last):
        chords.append((n_eq, 2 * math.sin(step * math.pi / n_eq)))
    if n_eq % 2 == 0:
        chords.append((n_eq // 2, 2.0))
    else:
        chords.append((n_eq, 2 * math.sin(last * math.pi / n_eq)))
    return chords


def _coulomb_lengths(lengths: list[float]) -> float:
    return sum(1.0 / length for length in lengths)


def _coulomb_groups(chords: list[tuple[int, float]]) -> float:
    return sum(mult / length for mult, length in chords)


def _energy_lengths(x: float, lengths: list[float], z: int = 15) -> float:
    return -(z**2) * _v(x) + sum(_v(length * x) for length in lengths)


def _balance_lengths(x: float, lengths: list[float], z: int = 15) -> float:
    return -(z**2) * _v_prime(x) + sum(length * _v_prime(length * x) for length in lengths)


def _energy_groups(x: float, chords: list[tuple[int, float]], z: int = 15) -> float:
    return -(z**2) * _v(x) + sum(mult * _v(length * x) for mult, length in chords)


def _balance_groups(x: float, chords: list[tuple[int, float]], z: int = 15) -> float:
    return -(z**2) * _v_prime(x) + sum(
        mult * length * _v_prime(length * x) for mult, length in chords
    )


def _breathing_lengths(lengths: list[float]) -> tuple[float, float, float, float]:
    root = _brent(lambda x: _balance_lengths(x, lengths), 1.02, 1.25)
    energy = _energy_lengths(root, lengths)
    step = 1e-4
    curv = (
        _energy_lengths(root + step, lengths) - 2 * energy + _energy_lengths(root - step, lengths)
    ) / step**2
    shortest = min(lengths) * root
    return root, energy, curv, shortest


def _lower_root(h11: float, h22: float, h12_sq: float) -> float:
    half = 0.5 * (h11 + h22)
    disc = math.sqrt((0.5 * (h11 - h22)) ** 2 + h12_sq)
    return half - disc


def _metal(rs: float, rc: float, madelung: float = 1.79175) -> float:
    kin = 0.3 * (9 * math.pi / 4) ** (2 / 3)
    ex = (3 / (4 * math.pi)) * (9 * math.pi / 4) ** (1 / 3) + madelung * (5 ** (2 / 3)) / 2
    return kin / rs**2 - ex / rs + 1.5 * rc**2 / rs**3 - 0.44 / (rs + 7.8)


def _metal_prime(rs: float, rc: float, madelung: float = 1.79175) -> float:
    kin = 0.3 * (9 * math.pi / 4) ** (2 / 3)
    ex = (3 / (4 * math.pi)) * (9 * math.pi / 4) ** (1 / 3) + madelung * (5 ** (2 / 3)) / 2
    return -2 * kin / rs**3 + ex / rs**2 - 4.5 * rc**2 / rs**4 + 0.44 / (rs + 7.8) ** 2


def _metal_second(rs: float, rc: float, madelung: float = 1.79175) -> float:
    kin = 0.3 * (9 * math.pi / 4) ** (2 / 3)
    ex = (3 / (4 * math.pi)) * (9 * math.pi / 4) ** (1 / 3) + madelung * (5 ** (2 / 3)) / 2
    return 6 * kin / rs**4 - 2 * ex / rs**3 + 18 * rc**2 / rs**5 - 0.88 / (rs + 7.8) ** 3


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


def _dirac(eta: float, n: int, j: float) -> float:
    za = 15 * CD.alpha
    radical = math.sqrt((j + 0.5) ** 2 - za**2)
    denom = n - j - 0.5 + radical
    mc2 = CD.me * eta * CD.c_light**2 / CD.e_charge
    return mc2 * (1 - 1 / math.sqrt(1 + (za / denom) ** 2))


def _hc_ev_nm() -> float:
    return CD.h_planck * CD.c_light / CD.e_charge * 1e9


def test_p31_mass_and_scale_table() -> None:
    """Bare nuclear mass, reduced Rydberg, and the three length rows."""
    ratio, eta, ha, ry = _p31()
    assert_abs_close(ratio, 56446.73, abs_tol=0.005)
    assert_abs_close(eta, 0.9999822845, abs_tol=5e-11)
    assert_abs_close(ha, 27.210904, abs_tol=5e-7)
    assert_abs_close(ry, 13.605452, abs_tol=5e-7)
    assert_abs_close((A0 * 1e12 / eta) / 15, 3.52791, abs_tol=5e-6)
    assert_abs_close(-225 * ry, -3061.22672, abs_tol=5e-6)
    assert_abs_close(channel_null_radius(1.0, 0), 0.545772, abs_tol=5e-7)
    assert_abs_close(channel_null_radius(CD.ell_q, 0), 7.54e-37, abs_tol=0.01e-37)
    assert_abs_close(CD.ell_q, 1.381e-36, abs_tol=0.001e-36)
    assert_abs_close(4 / (15 * CD.alpha), 36.5429, abs_tol=5e-5)

    def shifts(ell_over_a0: float) -> tuple[float, float]:
        factor = ell_over_a0 * eta
        return 8 * 3375 * ry * factor, (2 / 3) * 3375 * ry * factor

    d1, split = shifts(CD.alpha)
    assert_abs_close(d1, 2680.6, abs_tol=0.05)
    assert_abs_close(split, 223.38, abs_tol=0.005)
    d1, split = shifts(CD.alpha**2)
    assert_abs_close(d1, 19.561, abs_tol=0.001)
    assert_abs_close(split, 1.6301, abs_tol=5e-5)
    d1, split = shifts(CD.lambda_q)
    assert_abs_close(d1, 9.58e-21, abs_tol=0.01e-21)
    assert_abs_close(split, 7.99e-22, abs_tol=0.01e-22)

    probability = 1 - 5 * math.exp(-2)
    binding = 225 * ry
    for ell, printed_pw, printed_lb in (
        (CD.alpha, 0.07078, 169.42),
        (CD.alpha**2, 5.165e-4, 1.5789),
    ):
        weight = 2 * 15 * eta * ell
        pw = probability * weight
        lower = binding * (
            pw - probability * (1 - probability) * weight**2 / (0.75 - pw)
        )
        assert_abs_close(pw, printed_pw, abs_tol=5e-6 if ell == CD.alpha else 5e-7)
        assert_abs_close(lower, printed_lb, abs_tol=0.001 if ell == CD.alpha else 5e-5)


def test_fifteen_charge_signed_well_table() -> None:
    """Far-field sums, outermost-well minima, and the six ordering crossings."""
    h_stag = _golden_min(lambda h: _coulomb_lengths(_pentagonal_stack(h, True)), 0.55, 0.85)
    h_ecl = _golden_min(lambda h: _coulomb_lengths(_pentagonal_stack(h, False)), 0.55, 0.85)
    assert_abs_close(h_stag, 0.7029824, abs_tol=5e-7)
    assert_abs_close(h_ecl, 0.7264296, abs_tol=5e-7)
    # D3 ring heights and twists are the local Coulomb minimum of the chiral
    # five-tier triangular stack. Neighboring steps raise the pair sum.
    h1, h2, phi1, phi2 = 0.827219, 0.406749, -0.121534, 0.949075
    d3 = _triangular_stack(h1, h2, phi1, phi2)
    d3_sum = _coulomb_lengths(d3)
    assert_abs_close(d3_sum, 80.6702441, abs_tol=5e-8)
    assert_abs_close(min(d3), 0.83296, abs_tol=5e-6)
    for delta in (1e-4, -1e-4):
        assert _coulomb_lengths(_triangular_stack(h1 + delta, h2, phi1, phi2)) > d3_sum
        assert _coulomb_lengths(_triangular_stack(h1, h2 + delta, phi1, phi2)) > d3_sum
    specs = {
        "D3": d3,
        "stag": _pentagonal_stack(h_stag, True),
        "ecl": _pentagonal_stack(h_ecl, False),
    }
    expected = {
        "D3": (5.37802, 1.10136, 0.91739, -30.92205, 7.120),
        "stag": (5.39617, 1.10189, 0.92126, -30.92559, 7.153),
        "ecl": (5.42663, 1.10331, 0.87261, -30.92982, 7.194),
    }
    for name, lengths in specs.items():
        c_far = _coulomb_lengths(lengths) / 15
        root, energy, curv, short = _breathing_lengths(lengths)
        c_exp, x_exp, d_exp, v_exp, c2_exp = expected[name]
        assert_abs_close(c_far, c_exp, abs_tol=5e-6)
        assert_abs_close(root, x_exp, abs_tol=5e-6)
        assert_abs_close(short, d_exp, abs_tol=5e-6)
        assert_abs_close(energy, v_exp, abs_tol=5e-6)
        assert_abs_close(curv, c2_exp, abs_tol=0.001)
    d13 = _bipyramid(13)
    assert sum(mult for mult, _ in d13) == 105
    assert_abs_close(_coulomb_groups(d13), 91.2320659, abs_tol=5e-8)
    root = _brent(lambda x: _balance_groups(x, d13), 1.02, 1.25)
    energy = _energy_groups(root, d13)
    step = 1e-4
    curv = (
        _energy_groups(root + step, d13) - 2 * energy + _energy_groups(root - step, d13)
    ) / step**2
    short = min(length for _, length in d13) * root
    assert_abs_close(_coulomb_groups(d13) / 15, 6.08214, abs_tol=5e-6)
    assert_abs_close(root, 1.09995, abs_tol=5e-6)
    assert_abs_close(short, 0.52647, abs_tol=5e-6)
    assert_abs_close(energy, -30.97066, abs_tol=5e-6)
    assert_abs_close(curv, 7.664, abs_tol=0.001)
    assert short < channel_null_radius(1.0, 0)
    # The force does not change sign on [0.9, 1.0]; 0.9833 is not a stationary point.
    assert _balance_groups(0.9, d13) < 0 and _balance_groups(1.0, d13) < 0
    beta = channel_beta(1.0, short)
    assert beta > math.pi / 2
    assert_abs_close(beta, 1.591337, abs_tol=5e-7)
    assert_abs_close(channel_omega(1.0, short), -0.020540, abs_tol=5e-7)
    assert_abs_close(float(kappa(beta)), -2.610e-6, abs_tol=5e-9)
    inside = (channel_null_radius(1.0, 0) - short) / channel_null_radius(1.0, 0)
    assert_abs_close(inside, 0.0354, abs_tol=5e-5)

    ordered = {
        "D3": d3,
        "stag": specs["stag"],
        "ecl": specs["ecl"],
        "D13h": d13,
    }

    def energy_of(name: str, x: float) -> float:
        if name == "D13h":
            return _energy_groups(x, d13)
        return _energy_lengths(x, ordered[name])

    crossings = {
        ("D3", "stag"): (1.86801, -0.00855, 0.00354),
        ("D3", "ecl"): (1.96019, -0.01928, 0.00774),
        ("stag", "ecl"): (2.02862, -0.01072, 0.00420),
        ("D3", "D13h"): (1.52544, -0.33155, 0.04862),
        ("stag", "D13h"): (1.51143, -0.32300, 0.04508),
        ("ecl", "D13h"): (1.48393, -0.31228, 0.04087),
    }
    for (left, right), (printed, at_3, at_110) in crossings.items():
        diff = lambda x, left=left, right=right: energy_of(left, x) - energy_of(right, x)
        root = _brent(diff, printed - 0.05, printed + 0.05)
        assert_abs_close(root, printed, abs_tol=5e-5)
        assert_abs_close(diff(3.0), at_3, abs_tol=5e-6)
        assert_abs_close(diff(1.10), at_110, abs_tol=5e-6)


def test_dirac_doublet_and_lyman() -> None:
    _, eta, _, _ = _p31()
    b1 = _dirac(eta, 1, 0.5)
    b2s = _dirac(eta, 2, 0.5)
    b2p = _dirac(eta, 2, 1.5)
    hc = _hc_ev_nm()
    assert_abs_close(b1, 3070.451632, abs_tol=5e-7)
    assert_abs_close(b1 - NIST["P_I15"].value, 0.609487, abs_tol=5e-7)
    assert_abs_close(b2s, 768.19033, abs_tol=5e-6)
    assert_abs_close(b2p, 765.88064, abs_tol=5e-6)
    assert_abs_close(b2s - b2p, 2.30970, abs_tol=1e-5)
    assert_abs_close((b2s - b2p) / HA * CD.rydberg_cm * 2, 18629.0, abs_tol=0.1)
    assert_abs_close(hc / (b1 - b2p), 0.53799, abs_tol=5e-6)
    assert_abs_close(hc / (b1 - b2s), 0.53853, abs_tol=5e-6)


def test_hylleraas_witnesses_and_soft_xray() -> None:
    _, eta, _, _ = _p31()
    hc = _hc_ev_nm()

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4 * kinetic * overlap)

    e1 = scaled(1, 1, -235 / 8)
    e3 = scaled(8685447 / 8000000, 8511051 / 8000000, -252593203 / 8000000)
    e6 = scaled(4426887 / 4000000, 4314051 / 4000000, -12838917 / 400000)
    assert_abs_close(235 / 16, 14.6875, abs_tol=0)
    assert_abs_close(e1, -215.722656, abs_tol=5e-7)
    assert_abs_close(e3, -215.778396, abs_tol=5e-7)
    assert_abs_close(e6, -215.780940, abs_tol=5e-7)
    i1 = (26425 / 256) * HA
    i6 = (-225 / 2 - e6) * HA
    assert_abs_close(i1, 2808.832, abs_tol=0.001)
    assert_abs_close(i6, 2810.418, abs_tol=0.001)
    mass_polarization_mev = (1 / _p31()[0]) * 1.9405 * HA * 1000
    assert_abs_close(mass_polarization_mev, 0.9355, abs_tol=0.0002)
    reduced = i6 * eta - mass_polarization_mev / 1000
    assert_abs_close(reduced, 2810.367, abs_tol=0.001)
    assert_abs_close(NIST["P_I14"].value - reduced, 6.542, abs_tol=0.001)
    assert_abs_close(4.863 * (15 / 14) ** 4, 6.41, abs_tol=0.005)
    assert_abs_close((-137.24884 - (-137.30534)) * HA, 1.538, abs_tol=0.001)
    ground = -215.78094
    for excited, printed in ((-136.87339, 0.5774), (-137.30534, 0.5806), (-137.84846, 0.5847)):
        assert_abs_close(hc / ((excited - ground) * HA), printed, abs_tol=5e-5)
    assert_abs_close(hc / ((-137.30534 - (-137.84846)) * HA), 83.89, abs_tol=0.005)


def test_printed_secular_and_fine_structure_arithmetic() -> None:
    _, _, ha, _ = _p31()
    gain_p2 = (-5.27123 - _lower_root(-5.27123, -4.45500, 0.02306)) * ha
    gain_p1 = (-5.97583 - _lower_root(-5.97583, -5.19935, 0.01011)) * ha
    assert_abs_close(gain_p2, 0.7438, abs_tol=2e-4)
    assert_abs_close(gain_p1, 0.3485, abs_tol=2e-4)
    assert_abs_close((0.01376 + 0.01928) / 0.01408, 2.35, abs_tol=0.005)
    assert_abs_close(-0.540 + (0.968 - 0.385), 0.043, abs_tol=0.001)
    assert_abs_close((6 / 25) * 0.16351 * ha, 1.068, abs_tol=0.002)
    assert_abs_close((3 / 5) * 0.16351 * ha, 2.670, abs_tol=0.002)
    assert_abs_close(1.5 * 6560.82, 9841.23, abs_tol=0.01)
    assert_abs_close(1.5 * (4877.80 - 6 * 18.799), 7147.50, abs_tol=0.01)
    assert_abs_close(5762.59 / 3062.67, 1.882, abs_tol=0.001)
    assert_abs_close(5448.55 / 2574.40, 2.116, abs_tol=0.001)
    assert_abs_close(176.88 + 87.70, 264.58, abs_tol=0.01)
    assert_abs_close((264.58 - 264.0) / 264.0, 0.0022, abs_tol=5e-5)
    assert_abs_close(1.7211 - 0.2107, 1.5104, abs_tol=5e-5)
    assert_abs_close(1 - (1.5104 / 1.7625) ** 2, 0.266, abs_tol=0.001)
    assert_abs_close(734.74 / 67.634, 10.86, abs_tol=0.01)
    contact = -0.34833 + 0.24900 + 0.02657
    assert_abs_close(contact, -0.07276, abs_tol=5e-6)
    gross = 0.34833 + 0.24900 + 0.02657
    assert_abs_close(1 - abs(contact) / gross, 0.8834, abs_tol=5e-5)
    assert_abs_close((1 / 3) * 1809.00 * contact, -43.87, abs_tol=0.01)
    uhf_density = 0.4765 + 0.7149 + 8.7398
    assert_abs_close(uhf_density, 9.9312, abs_tol=5e-5)
    assert_abs_close((uhf_density - 8.87939) / 8.87939, 0.1185, abs_tol=5e-5)
    alpha0_p2 = (10.911 + 2 * 14.562) / 3
    alpha2_p2 = (14.562 - 10.911) / 3
    alpha0_p1 = (22.533 + 2 * 19.103) / 3
    alpha2_p1 = (19.103 - 22.533) / 3
    assert_abs_close(alpha0_p2, 13.345, abs_tol=5e-4)
    assert_abs_close(alpha2_p2, 1.217, abs_tol=5e-4)
    assert_abs_close(alpha0_p1, 20.246, abs_tol=5e-4)
    assert_abs_close(alpha2_p1, -1.143, abs_tol=5e-4)
    assert alpha2_p2 > 0 > alpha2_p1
    assert_abs_close(9 / (2 * 15**4), 8.889e-5, abs_tol=5e-9)
    assert_abs_close(9 / (235 / 16) ** 4, 1.934e-4, abs_tol=5e-8)
    assert_abs_close((4 / (9 * 10)) * 2.3626**2, 0.248, abs_tol=0.001)
    assert_abs_close(0.75 * 0.38539 * 24.5**2, 173.5, abs_tol=0.05)
    assert_abs_close((NIST["P_I1"].value - NIST["P_EA"].value) / 2, 4.870, abs_tol=0.001)
    pref = CD.mu_0 * CD.n_a * CD.e_charge**2 / (6 * CD.me)
    chi5 = -pref * 2.3626 * A0**2
    chi3 = -pref * 9.0122 * A0**2
    assert_abs_close(chi5, -2.351e-11, abs_tol=0.001e-11)
    assert_abs_close(chi5 * 1e6 / (4 * math.pi), -1.871e-6, abs_tol=0.001e-6)
    assert_abs_close(chi3, -8.970e-11, abs_tol=0.001e-11)
    assert_abs_close(math.sqrt(15), 3.8730, abs_tol=5e-5)
    assert_abs_close(math.sqrt(27 / 2), 3.6742, abs_tol=5e-5)
    mu_n = CD.e_charge * CD.hbar / (2 * CD.mp)
    assert_abs_close(2.26320 * mu_n / CD.h_planck / 1e6, 17.2515, abs_tol=5e-5)
    assert_abs_close(NIST["P_I14"].value / NIST["P_I13"].value, 4.605, abs_tol=0.001)
    assert_abs_close(NIST["P_I6"].value / NIST["P_I5"].value, 3.390, abs_tol=0.001)
    assert_abs_close(219.160 / 64.359, 3.405, abs_tol=0.001)


def test_empty_core_metal_density_and_hierarchy() -> None:
    i_sum = sum(NIST[f"P_I{stage}"].value for stage in range(1, 6))
    assert_abs_close(i_sum, 176.928, abs_tol=0.001)
    rows = {
        (0.97212, 1.79175): (1.584, -1.19284, -14.634, 595.9, 19.97, 12.33),
        (0.97212, 1.76012): (1.599, -1.16378, -18.587, 563.9, 19.59, 12.70),
        (1.0671, 1.79175): (1.693, -1.12676, -23.624, 465.1, 17.47, 15.07),
    }
    for (rc, madelung), (rs_p, e_p, ecoh_p, b_p, ef_p, vol_p) in rows.items():
        rs = _brent(lambda r, rc=rc, madelung=madelung: _metal_prime(r, rc, madelung), 1.3, 2.2)
        energy = _metal(rs, rc, madelung)
        ecoh = 5 * abs(energy) * HA - i_sum
        ef = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * HA
        bulk = (
            _metal_second(rs, rc, madelung)
            / (12 * math.pi * rs)
            * CD.hartree_j
            / A0**3
            / 1e9
        )
        volume = 5 * (4 / 3) * math.pi * (rs * A0 * 1e10) ** 3
        assert_abs_close(rs, rs_p, abs_tol=0.001)
        assert_abs_close(energy, e_p, abs_tol=5e-5)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.004)
        assert_abs_close(ef, ef_p, abs_tol=0.01)
        assert_abs_close(bulk, b_p, abs_tol=0.1)
        assert_abs_close(volume, vol_p, abs_tol=0.01)
        assert 5 * abs(energy) * HA < i_sum
    samples = (0.2, 1.0, 1.584, 4.0, 20.0)
    for rs in samples:
        poly = 1.16 * rs**3 - 3.078 * rs**2 + 1.1049 * rs + 1.4175
        sos = (
            1.16 * rs * (rs - 1.55) ** 2
            + 0.518 * (rs - 1.64) ** 2
            + 0.01704 * rs
            + 0.0242872
        )
        assert_abs_close(poly, sos, abs_tol=1e-12)
        assert sos > 0
    assert 5 * 1.2165 * HA < 165.52
    assert -i_sum + 5 * 1.2165 * HA < -11.41

    cell = 3.3136 * 10.478 * 4.3763
    v_atom = cell / 8
    number_density = 1e30 / v_atom
    density = number_density * 30.9737619977 * CD.u_amu
    molar = CD.n_a * v_atom * 1e-24
    assert_abs_close(v_atom, 18.993, abs_tol=0.001)
    assert_abs_close(number_density, 5.265e28, abs_tol=0.001e28)
    assert_abs_close(density, 2708, abs_tol=0.5)
    assert_abs_close(molar, 11.438, abs_tol=0.001)
    v_sc = 2.377**3
    assert_abs_close(v_sc, 13.430, abs_tol=0.001)
    assert_abs_close((v_atom - v_sc) / v_atom, 0.293, abs_tol=0.001)
    density_sc = (1e30 / v_sc) * 30.9737619977 * CD.u_amu
    assert_abs_close(density_sc, 3830, abs_tol=1)

    def rs_valence(volume_a3: float) -> float:
        per_electron = volume_a3 / 5
        radius = (per_electron * 1e-30 / ((4 / 3) * math.pi)) ** (1 / 3)
        return radius / A0

    rs_bp = rs_valence(v_atom)
    rs_sc = rs_valence(v_sc)
    rs_star = _brent(lambda r: _metal_prime(r, 0.97212), 1.3, 2.2)
    assert_abs_close(rs_bp, 1.829, abs_tol=0.001)
    assert_abs_close(rs_sc, 1.630, abs_tol=0.001)
    assert_abs_close((rs_sc - rs_star) / rs_star, 0.029, abs_tol=0.001)
    ef_sc = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs_sc**2 * HA
    assert_abs_close(ef_sc, 18.87, abs_tol=0.01)


def test_overlaps_rotors_and_energy_order() -> None:
    def arg(zeta: float, angstrom: float) -> float:
        return zeta * (angstrom * 1e-10 / A0)

    assert_abs_close(_overlap3s(arg(1.7937, 1.8934)), 0.3263, abs_tol=1e-4)
    assert_abs_close(_overlap3p_sig(arg(1.4797, 1.8934)), 0.3659, abs_tol=2e-4)
    assert_abs_close(_overlap3p_pi(arg(1.4797, 1.8934)), 0.3023, abs_tol=2e-4)
    assert_abs_close(_overlap3p_sig(arg(1.6367, 1.8934)), 0.3850, abs_tol=5e-5)
    assert_abs_close(_overlap3p_pi(arg(1.6367, 1.8934)), 0.2370, abs_tol=2e-4)
    sig = _overlap3p_sig(arg(1.4797, 2.21))
    pi = _overlap3p_pi(arg(1.4797, 2.21))
    assert_abs_close(sig, 0.3826, abs_tol=5e-5)
    assert_abs_close(pi, 0.2044, abs_tol=5e-5)
    assert_abs_close(sig / pi, 1.87, abs_tol=0.005)
    assert 3 * 2.08 > 5.03
    assert 9.76 > 3 * 1.66

    mass = 30.9737619977 * CD.u_amu
    hydrogen = 1.00782503224 * CD.u_amu

    def rotor(inertia: float) -> float:
        return CD.h_planck / (8 * math.pi**2 * CD.c_light * inertia) / 100

    assert_abs_close(rotor((mass / 2) * (1.8934e-10) ** 2), 0.30363, abs_tol=5e-6)
    assert_abs_close(rotor(mass * (2.1994e-10) ** 2), 0.11251, abs_tol=5e-6)
    angle = math.radians(93.33)
    beta = math.acos(math.sqrt((2 * math.cos(angle) + 1) / 3))
    bond = 1.4116e-10
    rho = bond * math.sin(beta)
    height = bond * math.cos(beta)
    z_cm = 3 * hydrogen * height / (mass + 3 * hydrogen)
    inertia_c = 3 * hydrogen * rho**2
    inertia_b = mass * z_cm**2
    for k in range(3):
        y = rho * math.sin(k * 2 * math.pi / 3)
        inertia_b += hydrogen * (y**2 + (height - z_cm) ** 2)
    assert_abs_close(rotor(inertia_b), 4.5051, abs_tol=5e-5)
    assert_abs_close(rotor(inertia_c), 3.9668, abs_tol=5e-5)
    assert_abs_close(rotor((8 / 3) * hydrogen * (1.396e-10) ** 2), 3.2186, abs_tol=5e-5)
    assert_abs_close(math.degrees(math.acos(-1 / 3)), 109.4712, abs_tol=5e-5)

    mev_per_cm = CD.h_planck * CD.c_light / CD.e_charge * 100 * 1000
    ladder = [
        2 * 0.11251 * mev_per_cm,
        2 * 0.30363 * mev_per_cm,
        1.94,
        3.14,
        27.3,
        47.7,
        96.8,
        330,
        747,
        1525,
        3430,
        5030,
        10490,
        18870,
        19770,
        220430,
        3_069_840,
    ]
    assert_abs_close(ladder[0], 0.0279, abs_tol=0.0002)
    assert_abs_close(ladder[1], 0.0753, abs_tol=0.0002)
    assert all(left < right for left, right in zip(ladder, ladder[1:]))


@pytest.mark.parametrize("rc,madelung", [(0.97212, 1.79175), (0.97212, 1.76012), (1.0671, 1.79175)])
def test_metal_minimum_is_unbound(rc: float, madelung: float) -> None:
    rs = _brent(lambda r: _metal_prime(r, rc, madelung), 1.3, 2.2)
    i_sum = sum(NIST[f"P_I{stage}"].value for stage in range(1, 6))
    assert 5 * abs(_metal(rs, rc, madelung)) * HA < i_sum
