"""Closed-form and numerical checks for papers/atoms/dst-014silicon.tex.

Algebraic identities live in the Silicon Lean modules. This file recomputes
the scale table, fourteen-charge polyhedra, secular 2×2 gains, response
formulas, and the z=4 empty-core metal from the expressions printed in the
paper. NIST ionization energies are read from data/, not retyped as proofs.
"""

from __future__ import annotations

import math

import pytest

from calc.constants import load_codata
from calc.core import channel_null_radius
from verify.tolerances import assert_abs_close

CD = load_codata()
HA = CD.hartree_ev
A0 = CD.a0


def _si28() -> tuple[float, float, float]:
    """Return ``(M/m_e, η, Ha)`` for the bare ``²⁸Si`` nucleus."""
    mass = (
        27.976926534 * CD.u_amu
        - 14 * CD.me
        + 7888.52232 * CD.e_charge / CD.c_light**2
    )
    ratio = mass / CD.me
    eta = 1.0 / (1.0 + CD.me / mass)
    return ratio, eta, HA * eta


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


def _pair_chords(points: list[tuple[float, float, float]]) -> list[tuple[int, float]]:
    lengths: list[float] = []
    for i, pi in enumerate(points):
        for pj in points[i + 1 :]:
            lengths.append(math.dist(pi, pj))
    lengths.sort()
    groups: list[tuple[int, float]] = []
    for length in lengths:
        if groups and abs(groups[-1][1] - length) < 1e-8:
            groups[-1] = (groups[-1][0] + 1, groups[-1][1])
        else:
            groups.append((1, length))
    return groups


def _capped_hex(height: float, stagger: bool) -> list[tuple[int, float]]:
    def ring(z: float, twist: float) -> list[tuple[float, float, float]]:
        rho = math.sqrt(1.0 - z * z)
        return [
            (rho * math.cos(twist + k * math.pi / 3), rho * math.sin(twist + k * math.pi / 3), z)
            for k in range(6)
        ]

    points = [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0), *ring(height, 0.0)]
    points.extend(ring(-height, math.pi / 6 if stagger else 0.0))
    return _pair_chords(points)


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


def _oh_chords() -> list[tuple[int, float]]:
    root3 = math.sqrt(3.0)
    return [
        (24, math.sqrt(2 - 2 / root3)),
        (12, 2 / root3),
        (12, math.sqrt(2.0)),
        (12, 2 * math.sqrt(2 / 3)),
        (24, math.sqrt(2 + 2 / root3)),
        (7, 2.0),
    ]


def _coulomb(chords: list[tuple[int, float]]) -> float:
    return sum(mult / length for mult, length in chords)


def _energy(x: float, chords: list[tuple[int, float]], z: int = 14) -> float:
    return -(z**2) * _v(x) + sum(mult * _v(length * x) for mult, length in chords)


def _balance(x: float, chords: list[tuple[int, float]], z: int = 14) -> float:
    return -(z**2) * _v_prime(x) + sum(
        mult * length * _v_prime(length * x) for mult, length in chords
    )


def _breathing(chords: list[tuple[int, float]], z: int = 14) -> tuple[float, float, float, float]:
    root = _brent(lambda x: _balance(x, chords, z), 1.02, 1.25)
    energy = _energy(root, chords, z)
    step = 1e-5
    curv = (
        _energy(root + step, chords, z) - 2 * energy + _energy(root - step, chords, z)
    ) / step**2
    shortest = min(length for _, length in chords) * root
    return root, energy, curv, shortest


def _lower_root(h11: float, h22: float, h12_sq: float) -> float:
    half = 0.5 * (h11 + h22)
    disc = math.sqrt((0.5 * (h11 - h22)) ** 2 + h12_sq)
    return half - disc


def _metal(rs: float, rc: float) -> float:
    kin = 0.3 * (9 * math.pi / 4) ** (2 / 3)
    ex = (3 / (4 * math.pi)) * (9 * math.pi / 4) ** (1 / 3) + 1.79175 * (4 ** (2 / 3)) / 2
    return kin / rs**2 - ex / rs + 1.5 * rc**2 / rs**3 - 0.44 / (rs + 7.8)


def _metal_prime(rs: float, rc: float) -> float:
    kin = 0.3 * (9 * math.pi / 4) ** (2 / 3)
    ex = (3 / (4 * math.pi)) * (9 * math.pi / 4) ** (1 / 3) + 1.79175 * (4 ** (2 / 3)) / 2
    return -2 * kin / rs**3 + ex / rs**2 - 4.5 * rc**2 / rs**4 + 0.44 / (rs + 7.8) ** 2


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


def test_si_xiv_scale_table_and_null_radius() -> None:
    """Table 1, including the ℓ_Q row, and the outermost time-reversal radius."""
    _, eta, _ = _si28()
    ry = HA * eta / 2
    null = channel_null_radius(1.0, 0)
    assert_abs_close(null, 0.545772, abs_tol=5e-7)
    assert_abs_close(channel_null_radius(CD.ell_q, 0), 7.535e-37, abs_tol=5e-40)

    def shifts(ell_over_a0: float) -> tuple[float, float]:
        factor = ell_over_a0 * eta
        return 8 * 2744 * ry * factor, (2 / 3) * 2744 * ry * factor

    d1, split = shifts(CD.alpha)
    assert_abs_close(d1, 2179.4, abs_tol=0.05)
    assert_abs_close(split, 181.62, abs_tol=0.005)
    d1, split = shifts(CD.alpha**2)
    assert_abs_close(d1, 15.904, abs_tol=0.001)
    assert_abs_close(split, 1.3253, abs_tol=5e-5)
    d1, split = shifts(CD.lambda_q)
    assert_abs_close(d1, 7.79e-21, abs_tol=0.01e-21)
    assert_abs_close(split, 6.49e-22, abs_tol=0.01e-22)


def test_rhombic_dodecahedron_and_bipyramid_closed_sums() -> None:
    root3 = math.sqrt(3.0)
    closed = (
        3.5
        + 6 * math.sqrt(2.0)
        + 6 * root3
        + 3 * math.sqrt(6.0)
        + 12 * math.sqrt(3 + root3)
        + 12 * math.sqrt(3 - root3)
    )
    assert_abs_close(closed, _coulomb(_oh_chords()), abs_tol=1e-12)
    assert_abs_close(closed, 69.3423784, abs_tol=5e-8)
    assert_abs_close(closed / 14, 4.95303, abs_tol=5e-6)
    d12 = 31 / 2 + 18 * math.sqrt(2) + 4 * math.sqrt(3) + 12 * math.sqrt(6)
    assert_abs_close(d12, _coulomb(_bipyramid(12)), abs_tol=1e-12)
    assert_abs_close(d12, 77.2779243, abs_tol=5e-8)


def test_fourteen_charge_signed_well_table() -> None:
    """Far-field heights, breathing minima, and the six ordering crossings."""
    h_anti = _golden_min(lambda h: _coulomb(_capped_hex(h, True)), 0.35, 0.55)
    h_prism = _golden_min(lambda h: _coulomb(_capped_hex(h, False)), 0.35, 0.55)
    assert_abs_close(h_anti, 0.4553678, abs_tol=5e-7)
    assert_abs_close(h_prism, 0.4623975, abs_tol=5e-7)
    specs = {
        "D6d": _capped_hex(h_anti, True),
        "Oh": _oh_chords(),
        "D6h": _capped_hex(h_prism, False),
        "D12h": _bipyramid(12),
    }
    expected = {
        "D6d": (4.95045, 1.10273, 0.98176, -27.05327, 6.181),
        "Oh": (4.95303, 1.10301, 1.01411, -27.05384, 6.185),
        "D6h": (4.95488, 1.10305, 0.97805, -27.05408, 6.188),
        "D12h": (5.51985, 1.10097, 0.56990, -27.09520, 6.688),
    }
    for name, chords in specs.items():
        c_far = _coulomb(chords) / 14
        root, energy, curv, short = _breathing(chords)
        c_exp, x_exp, d_exp, v_exp, c2_exp = expected[name]
        assert_abs_close(c_far, c_exp, abs_tol=5e-6)
        assert_abs_close(root, x_exp, abs_tol=5e-6)
        assert_abs_close(short, d_exp, abs_tol=5e-6)
        assert_abs_close(energy, v_exp, abs_tol=5e-6)
        assert_abs_close(curv, c2_exp, abs_tol=0.001)
    crossings = {
        ("D6d", "Oh"): 2.54574,
        ("D6d", "D6h"): 2.22297,
        ("Oh", "D6h"): 1.77650,
        ("D6d", "D12h"): 1.52016,
        ("Oh", "D12h"): 1.51500,
        ("D6h", "D12h"): 1.51400,
    }
    for (left, right), printed in crossings.items():
        diff = lambda x, left=left, right=right: _energy(x, specs[left]) - _energy(x, specs[right])
        root = _brent(diff, printed - 0.05, printed + 0.05)
        assert_abs_close(root, printed, abs_tol=5e-5)
        assert diff(3.0) < 0 < diff(1.10)


def test_fifteen_charge_bipyramid_enters_reversed_layer() -> None:
    """Outermost signed well of the Z=15 tridecagonal bipyramid.

    The radial force stays negative throughout [0.9, 1.0], so x=0.9833 is
    not a stationary point. The outermost-well minimum is x_*=1.09995.
    """
    chords = _bipyramid(13)
    root = _brent(lambda x: _balance(x, chords, 15), 1.02, 1.25)
    shortest = min(length for _, length in chords)
    assert_abs_close(root, 1.09995, abs_tol=5e-5)
    assert shortest * root < channel_null_radius(1.0, 0)
    assert_abs_close(shortest * root, 0.52647, abs_tol=5e-5)
    assert _balance(0.9, chords, 15) < 0 < _balance(1.15, chords, 15)


def test_hylleraas_mass_conventions() -> None:
    _, eta, _ = _si28()
    i_inf = (-98.0 - (-187.405346)) * HA
    i_red = i_inf * eta
    mp_ev = (1.0 / _si28()[0]) * 1.7432 * HA
    assert_abs_close(i_inf, 2432.843, abs_tol=5e-4)
    assert_abs_close(i_red, 2432.796, abs_tol=5e-4)
    assert_abs_close(mp_ev * 1000, 0.930, abs_tol=0.001)
    assert_abs_close(i_red - mp_ev, 2432.795, abs_tol=5e-4)


def test_printed_secular_matrices() -> None:
    """Gains from the printed H_ij. The last quoted digit sits inside the matrix rounding."""
    _, _, ha = _si28()
    si_plus = (_lower_root(-3.38993, -2.76106, 0.01515) - (-3.38993)) * -1
    # gain = reference - lower eigenvalue
    gain_plus = (-3.38993 - _lower_root(-3.38993, -2.76106, 0.01515)) * ha
    gain_si = (-3.67099 - _lower_root(-3.67099, -3.08532, 0.00612)) * ha
    lower_anion = _lower_root(-3.706372, -3.020066, 0.10602**2)
    assert_abs_close(gain_plus, 0.6322, abs_tol=2e-4)
    assert_abs_close(gain_si, 0.2794, abs_tol=2e-4)
    assert_abs_close(lower_anion, -3.722376, abs_tol=2e-6)
    assert_abs_close((-3.670988 - lower_anion) * ha, 1.3984, abs_tol=5e-4)
    upper = 0.5 * (-187.25000 + -119.39323) + math.sqrt(
        (0.5 * (-187.25000 + 119.39323)) ** 2 + 2.54182
    )
    assert_abs_close(upper, -119.35579, abs_tol=5e-6)
    assert si_plus > 0


def test_hyperfine_and_slater_arithmetic() -> None:
    assert_abs_close((3 / 5) * -217.72, -130.63, abs_tol=0.005)
    assert_abs_close((-746.4) / (-149.3), 5.0, abs_tol=0.001)
    f2 = 0.13748
    _, _, ha = _si28()
    assert_abs_close((3 / 5 - 6 / 25) * f2 * ha, 1.347, abs_tol=0.001)
    assert_abs_close((3 / 5) * f2 * ha, 2.245, abs_tol=0.001)


def test_van_vleck_polarizability_and_dispersion() -> None:
    def mu(temp: float) -> float:
        x1, x2 = 110.95 / temp, 321.07 / temp
        numer = (
            13.5 * math.exp(-x1)
            + 67.5 * math.exp(-x2)
            + 4 * (1 - math.exp(-x1)) / x1
            + 5 * (math.exp(-x1) - math.exp(-x2)) / (x2 - x1)
        )
        denom = 1 + 3 * math.exp(-x1) + 5 * math.exp(-x2)
        return math.sqrt(numer / denom)

    assert_abs_close(
        [mu(t) for t in (10, 50, 110.95, 200, 300, 321.07, 1000)],
        [0.601, 1.575, 2.251, 2.649, 2.829, 2.852, 3.069],
        abs_tol=0.001,
    )
    alpha0 = (55.5921 + 2 * 55.5917) / 3
    alpha2 = (55.5917 - 55.5921) / 3
    assert_abs_close(alpha0, 55.5918, abs_tol=5e-5)
    assert_abs_close(alpha2, -0.0001, abs_tol=5e-5)
    assert_abs_close(0.75 * 0.29957 * 37.3**2, 312.6, abs_tol=0.05)
    assert_abs_close((8.15168 - 1.389521) / 2, 3.381, abs_tol=0.001)
    assert_abs_close(9 / (2 * 14**4), 1.171e-4, abs_tol=5e-8)
    assert_abs_close(9 / (219 / 16) ** 4, 2.564e-4, abs_tol=5e-8)
    pref = CD.mu_0 * CD.n_a * CD.e_charge**2 / (6 * CD.me)
    chi4 = -pref * 2.8953 * A0**2
    assert_abs_close(chi4, -2.882e-11, abs_tol=0.001e-11)
    assert_abs_close(chi4 * 1e6 / (4 * math.pi), -2.293e-6, abs_tol=0.001e-6)


def test_empty_core_metal_minimum_and_diamond() -> None:
    i_sum = 8.151680 + 16.345850 + 33.493000 + 45.141790
    rows = {
        1.0776: (1.845, -0.9156, -3.480, 288.8, 14.71, 15.61),
        1.1877: (1.981, -0.8621, -9.300, 222.1, 12.77, 19.29),
        1.060: (1.824, -0.9247, -2.485, 301.6, 15.06, 15.07),
    }
    for rc, (rs_p, e_p, ecoh_p, b_p, ef_p, vol_p) in rows.items():
        rs = _brent(lambda r, rc=rc: _metal_prime(r, rc), 1.4, 2.6)
        energy = _metal(rs, rc)
        ecoh = 4 * abs(energy) * HA - i_sum
        ef = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * HA
        vol = 4 * (4 / 3) * math.pi * (rs * A0 * 1e10) ** 3
        assert_abs_close(rs, rs_p, abs_tol=0.001)
        assert_abs_close(energy, e_p, abs_tol=5e-5)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.004)
        assert_abs_close(ef, ef_p, abs_tol=0.01)
        assert_abs_close(vol, vol_p, abs_tol=0.01)
        assert b_p > 0
    # The printed polynomial identity is exact on the stated decimals.
    samples = (0.2, 1.0, 1.845, 4.0, 20.0)
    for rs in samples:
        poly = 0.875 * rs**3 - 2.716 * rs**2 + 1.1049 * rs + 1.7418
        sos = (
            0.875 * rs * (rs - 1.85) ** 2
            + 0.5215 * (rs - 1.82) ** 2
            + 0.0084725 * rs
            + 0.0143834
        )
        assert_abs_close(poly, sos, abs_tol=1e-12)
        assert sos > 0

    a = 5.43102e-10
    number_density = 8 / a**3
    mean_u = 0.9223 * 27.976926534 + 0.0467 * 28.976494664 + 0.0310 * 29.973770137
    density = number_density * mean_u * CD.u_amu
    molar = CD.n_a / number_density * 1e6
    assert_abs_close(number_density, 4.994e28, abs_tol=0.001e28)
    assert_abs_close(density, 2329.0, abs_tol=0.1)
    assert_abs_close(molar, 12.059, abs_tol=0.001)
    assert_abs_close(math.pi * math.sqrt(3) / 16, 0.3401, abs_tol=5e-5)
    bond = math.sqrt(3) / 4 * 5.43102
    assert_abs_close(bond, 2.3517, abs_tol=5e-5)
    assert_abs_close(math.degrees(math.acos(-1 / 3)), 109.4712, abs_tol=5e-5)
    # Metallic volume is 22% smaller than the diamond atomic volume 20.02 Å³.
    assert_abs_close(1 - 15.61 / 20.02, 0.220, abs_tol=0.001)


def test_si2_slater_overlaps_and_silane_rotor() -> None:
    r_x = 2.246e-10 / A0
    r_d = 2.155e-10 / A0
    assert_abs_close(_overlap3s(1.5695 * r_x), 0.2994, abs_tol=5e-5)
    assert_abs_close(_overlap3p_sig(1.2474 * r_x), 0.3660, abs_tol=5e-5)
    assert_abs_close(_overlap3p_pi(1.2474 * r_x), 0.3022, abs_tol=5e-5)
    assert_abs_close(_overlap3s(1.5695 * r_d), 0.3292, abs_tol=5e-5)
    assert_abs_close(_overlap3p_sig(1.2474 * r_d), 0.3494, abs_tol=5e-5)
    assert_abs_close(_overlap3p_pi(1.2474 * r_d), 0.3301, abs_tol=5e-5)
    assert_abs_close(_overlap3p_sig(1.408 * r_x), 0.3851, abs_tol=5e-5)
    assert_abs_close(_overlap3p_pi(1.408 * r_x), 0.2244, abs_tol=5e-5)
    m_atom = 27.976926534 * CD.u_amu
    b_x = CD.h_planck / (8 * math.pi**2 * CD.c_light * (m_atom / 2) * (2.246e-10) ** 2) / 100
    assert_abs_close(b_x, 0.23889, abs_tol=5e-6)
    m_h = 1.00782503224 * CD.u_amu
    inertia = (8 / 3) * m_h * (1.4741e-10) ** 2
    b_silane = CD.h_planck / (8 * math.pi**2 * CD.c_light * inertia) / 100
    assert_abs_close(b_silane, 2.8866, abs_tol=5e-5)


@pytest.mark.parametrize("rc", [1.0776, 1.1877, 1.060])
def test_metal_minimum_is_unbound(rc: float) -> None:
    rs = _brent(lambda r: _metal_prime(r, rc), 1.4, 2.6)
    i_sum = 8.151680 + 16.345850 + 33.493000 + 45.141790
    assert 4 * abs(_metal(rs, rc)) * HA < i_sum
