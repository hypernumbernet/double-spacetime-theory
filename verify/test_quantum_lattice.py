"""Dimensionless one-axis tests for Problems 1, 3 and 4 of dst-extended-quantum-logic.

Enumerate small grids in turns independently of the integer criteria in
Discrete/Resolution.lean. Fourier phases and signed cosines use radians.
"""

from collections import Counter
from fractions import Fraction
from math import gcd, lcm, pi, sin, tau

import numpy as np
import pytest

from calc.core import omega
from calc.quantum_lattice import (
    angle_image,
    available_divisor,
    has_null_site,
    normalized_return_ceiling,
    pulled_divisor,
    residue_label,
    resolutions,
    site_turn,
    truncation_errors,
    worst_integer_error,
)
from verify.tolerances import assert_abs_close, assert_rel_close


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


@pytest.mark.parametrize("b,c", [(5, 6), (5, 7), (8, 9)])
def test_fourier_refinement_on_every_old_basis_vector(b: int, c: int) -> None:
    """Identity, a new prime, and a higher power of an existing prime."""
    for n, fine in zip(resolutions(b)[1:], resolutions(c)[1:]):
        r = fine // n
        assert r % 2 == 1
        cols = [angle_image(n, fine, m) for m in range(n)]
        rows = [residue_label(n, fine, k) for k in range(fine)]
        j = np.zeros((fine, n))
        j[cols, np.arange(n)] = 1
        fj = np.fft.fft(j, axis=0, norm="ortho")
        # Direct character evaluation on the quotient, including the sign.
        phase = np.outer(rows, np.arange(n)) % n
        vf = np.exp(-1j * tau * phase / n) / np.sqrt(n) / np.sqrt(r)
        assert_abs_close(np.abs(fj - vf), 0)

        k = np.arange(fine)
        for d in ([3] if n % 2 else [2, 3, 6]):
            masked = fj * (k % d == 0)[:, None]
            dual = np.fft.ifft(masked, axis=0, norm="ortho")
            # Translate the *old* labels before embedding the subgroup average.
            expected = sum(np.roll(j, -t * (n // d), axis=1) for t in range(d)) / d
            assert_abs_close(np.abs(dual - expected), 0)
            if d == 2:
                # Even-label projection and half-turn average still fail to commute on |0>.
                commutator = (k % 2 == 0) * dual[:, 0] - dual[:, 0]
                assert_abs_close(np.linalg.norm(commutator), 0.5)

        signed = omega(tau * k / fine)
        assert_abs_close(signed[cols], omega(tau * np.arange(n) / n))
        if n % 2 == 0:
            shifted = np.roll(j, fine // 2, axis=0)
            assert np.array_equal(shifted, np.roll(j, n // 2, axis=1))
            assert_abs_close(signed[:, None] * shifted, -shifted * signed[cols])
            fa = np.fft.fft(shifted, axis=0, norm="ortho")
            assert_abs_close(np.abs(fa - (-1) ** k[:, None] * fj), 0)


def test_fixed_angle_tests_stabilize_on_old_subspaces() -> None:
    """Use exact labels even when the fine grid is too large to enumerate."""
    for b in (5, 8):
        old = resolutions(b).odd
        for u in (1, 3, 5, 9, 15):
            # Once old*u divides the odd LCM, the ratio absorbs all of u.
            for c in (old * u, old * u + 2):
                for n, fine in zip(resolutions(b)[1:], resolutions(c)[1:]):
                    assert pulled_divisor(n, fine, u) == 1
                    if n % 2 == 0:
                        assert pulled_divisor(n, fine, 2 * u) == 2
                    for m in range(n):
                        label = angle_image(n, fine, m)
                        assert label % u == 0
                        if n % 2 == 0:
                            assert (label % (2 * u) == 0) == (m % 2 == 0)


def test_integer_errors_against_residue_histograms() -> None:
    """Count each available predicate on residues, including negative inputs."""
    weights = {-210: 3, -105: 1, -15: 4, -1: 2, 0: 7, 15: 3, 30: 1, 210: 2}
    mass = sum(weights.values())
    moment = sum(abs(x) * w for x, w in weights.items())
    for n in (6, 15, 30, 105, 210, 315, 630):
        hist = Counter()
        for x, w in weights.items():
            hist[x % n] += w
        cyclic = sum(min(j, n - j) * w for j, w in hist.items())
        for b in range(1, 12):
            tests = [d for d in range(1, b + 1) if n % d == 0]
            finite = sum(w for j, w in hist.items() if j and all(j % d == 0 for d in tests))
            errors = truncation_errors(n, b, weights)
            assert errors.finite == Fraction(finite, mass)
            assert errors.alias == Fraction(hist[0] - weights[0], mass)
            assert errors.finite * lcm(*tests) <= Fraction(cyclic, mass)
            assert errors.total <= worst_integer_error(n, b, Fraction(moment, mass))


def test_cutoff_and_resolution_are_independent() -> None:
    for b in range(2, 17):
        for k in range(3, 17):
            for s, n in enumerate(resolutions(k)[1:], 1):
                if n > 4:
                    assert available_divisor(n, b) == s * resolutions(min(b, k)).odd

    # B=5: the same wrong answer moves from the zero bin to a nonzero bin.
    assert truncation_errors(15, 5, {15: 1}) == (0, 1)
    assert truncation_errors(105, 5, {15: 1}) == (1, 0)
    assert truncation_errors(105, 7, {15: 1}) == (0, 0)
    for n in (30, 210):
        assert truncation_errors(n, 5, {15: 1}) == (0, 0)


@pytest.mark.parametrize("n,first_pass", [(15, 15), (105, 15), (30, 30), (210, 30)])
def test_sharp_first_moment_bound(n: int, first_pass: int) -> None:
    for cap in (0, Fraction(3, 2), first_pass, 2 * first_pass):
        worst = worst_integer_error(n, 5, cap)
        # A law supported at zero and the first nonzero accepted magnitude.
        assert worst * first_pass <= cap
        assert worst == 1 or worst * first_pass == cap
        for x in (first_pass, -first_pass):
            errors = truncation_errors(n, 5, {0: 1 - worst, x: worst})
            assert errors.total == worst
            assert errors.alias == (worst if n == first_pass else 0)


def test_normalized_ceiling_and_matched_product() -> None:
    """c C/(2R) from the slowest site; the moment cap is one lattice step."""
    for k in range(5, 10):
        _, odd, doubled = resolutions(k)
        assert normalized_return_ceiling(odd) == normalized_return_ceiling(doubled)
        for n in (odd, doubled):
            signed = omega(tau * np.arange(n) / n)
            assert min(signed) < 0 < max(signed)
            assert_rel_close(normalized_return_ceiling(n), 1 / min(signed**2))
    for s in (1, 2):
        products = []
        for b in (5, 6, 7, 8, 9, 20):
            n = s * resolutions(b).odd
            products.append(normalized_return_ceiling(n) * float(worst_integer_error(n, b, 1))**2)
        a, b6, b7, b8, b9, last = products
        assert a == b6 > b7 == b8 > b9 > last
        assert_rel_close(last, 4 / (pi * s)**2)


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
    for weights in ({}, {0: 0}, {0: 2, 1: -1}):
        with pytest.raises(ValueError):
            truncation_errors(15, 5, weights)
    with pytest.raises(ValueError):
        worst_integer_error(15, 5, -1)
    for n in (3, 4, 8):
        with pytest.raises(ValueError):
            normalized_return_ceiling(n)


def test_polarity_subspace_dimensions_and_floor() -> None:
    """Exact site counts for H_+ and H_- across N mod 4 in {1, 2, 3}."""
    for n in range(5, 65):
        if has_null_site(n):
            continue
        vals = omega(tau * np.arange(n) / n)
        n_pos = int(np.sum(vals > 0))
        n_neg = int(np.sum(vals < 0))
        assert n_pos + n_neg == n
        if n % 4 == 2:
            assert (n_pos, n_neg) == (n // 2, n // 2)
        elif n % 4 == 1:
            assert (n_pos, n_neg) == ((n + 1) // 2, (n - 1) // 2)
        else:
            assert (n_pos, n_neg) == ((n - 1) // 2, (n + 1) // 2)


def test_fixed_law_decays_faster_than_worst_case_tradeoff() -> None:
    """For a fixed law with finite E|X|, C_B * A(s O_B)^2 decays strictly below the limit."""
    # Geometric-like symmetric law P(|X| = k) proportional to 2^{-k} on k = 1..40, plus mass at 0.
    weights = {0: Fraction(1, 2)}
    total_tail = sum(Fraction(1, 2**k) for k in range(1, 41))
    for k in range(1, 41):
        w = Fraction(1, 4) * Fraction(1, 2**k) / total_tail
        weights[k] = w
        weights[-k] = w
    moment = sum(abs(x) * w for x, w in weights.items())
    asymptotic_cap = 4 * float(moment) ** 2 / pi**2
    vals = []
    for b in (5, 7, 9, 11):
        n = resolutions(b).odd
        err = float(truncation_errors(n, b, weights).total)
        vals.append(normalized_return_ceiling(n) * err**2)
    assert vals[-1] < vals[0]
    assert vals[-1] < 1e-6 * asymptotic_cap
