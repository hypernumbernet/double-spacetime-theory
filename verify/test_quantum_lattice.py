"""Dimensionless one-axis tests for Problem 1 of dst-extended-quantum-logic.

Enumerate small grids in turns independently of the integer criteria in
Discrete/Resolution.lean. Only the signed cosine check converts to radians.
"""

from fractions import Fraction
from math import gcd, lcm, pi, sin, tau

import numpy as np
import pytest

from calc.core import omega
from calc.quantum_lattice import (
    angle_image,
    available_divisor,
    has_null_site,
    pulled_divisor,
    residue_label,
    resolutions,
    site_turn,
)
from verify.tolerances import assert_abs_close


def grid(n: int, half: bool) -> dict[Fraction, int]:
    offset = Fraction(int(half), 2)
    return {(m + offset) / n: m for m in range(n)}


def test_resolution_chains() -> None:
    previous = resolutions(1)
    for b in range(1, 65):
        levels = resolutions(b)
        full, odd, doubled = levels
        assert all(new % old == 0 for old, new in zip(previous, levels))
        assert all(full % k == 0 for k in range(1, b + 1))
        assert odd == lcm(*range(1, b + 1, 2))
        assert doubled == 2 * odd
        assert has_null_site(full) == (b >= 4)
        assert not has_null_site(odd) and not has_null_site(doubled)
        previous = levels
    assert resolutions(3) == (6, 3, 6)
    assert resolutions(4) == (12, 3, 6)
    assert resolutions(5) == resolutions(6) == (60, 15, 30)
    assert resolutions(8) == (840, 105, 210)
    assert resolutions(9) == (2520, 315, 630)
    assert pulled_divisor(210, 630, 3) == 1


def test_available_predicates_and_nonzero_cyclic_distance() -> None:
    for b in range(1, 21):
        for n in range(5, 90):
            divisor = available_divisor(n, b)
            assert divisor == lcm(*(k for k in range(1, b + 1) if n % k == 0))
            assert all(min(j, n - j) >= divisor for j in range(divisor, n, divisor))
        for n in resolutions(b)[1:]:
            if n > 4:
                assert available_divisor(n, b) == n


@pytest.mark.parametrize("half", [False, True])
def test_null_sites_and_polarities(half: bool) -> None:
    for n in range(5, 65):
        turns = grid(n, half)
        assert all(site_turn(n, m, half_shift=half) == t for t, m in turns.items())
        nulls = turns.keys() & {Fraction(1, 4), Fraction(3, 4)}
        assert has_null_site(n, half_shift=half) == bool(nulls)
        values = omega(tau * np.array(list(turns), dtype=float))
        if nulls:
            assert len(nulls) == 2
            assert_abs_close(values[[turns[t] for t in nulls]], 0)
            continue
        assert abs(sum(values > 0) - sum(values < 0)) == n % 2
        if n % 2 == 0:
            assert_abs_close(np.roll(values, n // 2), -values)
        if not half:
            gap = pi / (2 * n) if n % 2 else pi / n
            assert_abs_close(min(abs(values)), sin(gap))


@pytest.mark.parametrize("half", [False, True])
def test_same_angle_inclusion_and_composition(half: bool) -> None:
    for n in range(5, 26):
        for r in range(1, 7):
            fine = r * n
            target = grid(fine, half)
            for turn, m in grid(n, half).items():
                j = angle_image(n, fine, m, half_shift=half)
                assert j == target.get(turn)
                for s in (2, 3):
                    via = None if j is None else angle_image(fine, s * fine, j, half_shift=half)
                    assert via == angle_image(n, s * fine, m, half_shift=half)
                if not half and n % 2 == 0:
                    assert angle_image(n, fine, m + n // 2) == (j + fine // 2) % fine


def test_half_shift_odd_vs_even_ratio() -> None:
    assert grid(8, True).keys() <= grid(24, True).keys()
    assert grid(8, True).keys().isdisjoint(grid(16, True))


def test_divisor_pullbacks_on_all_small_labels() -> None:
    for n in range(5, 31):
        for r in range(1, 8):
            fine = n * r
            for d in range(1, fine + 1):
                if fine % d:
                    continue
                actual = {m for m in range(n) if angle_image(n, fine, m) % d == 0}
                assert actual == set(range(0, n, pulled_divisor(n, fine, d)))
                if n % d == 0:
                    assert (actual == set(range(0, n, d))) == (gcd(d, r) == 1)
                    assert pulled_divisor(n, fine, r * d) == d
                    preimage = {j for j in range(fine) if residue_label(n, fine, j) % d == 0}
                    assert preimage == set(range(0, fine, d))


def test_angle_corner_vs_unital_amplification() -> None:
    """6 → 18: fixed 3-divisibility becomes true on the entire old image."""
    n, fine, d = 6, 18, 3
    j = np.eye(fine)[:, [angle_image(n, fine, m) for m in range(n)]]
    p = np.diag((np.arange(n) % d == 0).astype(float))
    q = np.diag((np.arange(fine) % d == 0).astype(float))
    assert np.array_equal(j.T @ q @ j, np.eye(n))
    assert np.array_equal(j @ p @ j.T, np.diag(np.arange(fine) % 9 == 0))
    assert not np.array_equal(j @ (np.eye(n) - p) @ j.T, np.eye(fine) - j @ p @ j.T)
    assert np.array_equal(np.kron(np.eye(3), p), q)
    assert np.array_equal(np.kron(np.eye(3), np.eye(n) - p), np.eye(fine) - q)


def test_invalid_resolutions_and_divisors() -> None:
    with pytest.raises(ValueError):
        resolutions(0)
    with pytest.raises(ValueError):
        has_null_site(0)
    with pytest.raises(ValueError):
        angle_image(6, 10, 1)
    with pytest.raises(ValueError):
        residue_label(0, 10, 1)
    with pytest.raises(ValueError):
        pulled_divisor(6, 18, 4)
