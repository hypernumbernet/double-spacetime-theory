"""Numerical metrics for the discrete-warp paper.

Hop gain, return-time ceilings and hop efficiency reuse the null-free
return ceiling of ``calc.quantum_lattice``. Bézout and Frobenius
arithmetic is exact integer arithmetic.
"""

from math import gcd, pi

from calc.quantum_lattice import (
    has_null_site,
    normalized_return_ceiling,
    resolutions,
)


def hop_gain(prime: int, depth: int) -> int:
    """Effective light-speed ratio p^k in the flat limit Omega = 1."""
    if prime < 2 or depth < 1:
        raise ValueError("prime power p^k requires p ≥ 2 and k ≥ 1")
    return prime**depth


def specialized_resolution(prime: int, depth: int) -> int:
    """Single odd-prime lattice N = 2 p^k."""
    if prime == 2 or prime % 2 == 0:
        raise ValueError("warp lattices use an odd prime")
    n = 2 * hop_gain(prime, depth)
    if n <= 4 or has_null_site(n):
        raise ValueError("specialized warp lattice must be null-free and N > 4")
    return n


def min_angular_gap(n: int) -> float:
    """Minimum angular offset delta_N = pi / (2 D_odd) in radians."""
    if n <= 4 or has_null_site(n):
        raise ValueError("the angular gap requires N > 4 and 4 not dividing N")
    odd = n if n % 2 else n // 2
    return pi / (2 * odd)


def hop_efficiency(gain: int, n: int) -> float:
    """Dimensionless hop efficiency eta = G sin^2(delta_N) = G / C_N."""
    if gain <= 0:
        raise ValueError("hop gain must be positive")
    return gain / normalized_return_ceiling(n)


def max_monitored_prime_power(bound: int, primes: tuple[int, ...] = (3, 5, 7)) -> int:
    """Largest p^k <= B among the monitored odd primes."""
    if bound < 1:
        raise ValueError("B must be positive")
    best = 1
    for prime in primes:
        power = 1
        while power * prime <= bound:
            power *= prime
        if power > best:
            best = power
    return best


def uniform_lattice_row(bound: int) -> dict[str, float | int]:
    """One row of the uniform-resolution table N = 2 D_B^odd."""
    levels = resolutions(bound)
    n = levels.doubled_odd
    gain = max_monitored_prime_power(bound)
    return {
        "bound": bound,
        "odd": levels.odd,
        "resolution": n,
        "gap": min_angular_gap(n),
        "return_multiplier": normalized_return_ceiling(n),
        "gain": gain,
        "efficiency": hop_efficiency(gain, n),
    }


def specialized_lattice_row(prime: int, depth: int) -> dict[str, float | int]:
    """One row of the single odd-prime table N = 2 p^k."""
    gain = hop_gain(prime, depth)
    n = specialized_resolution(prime, depth)
    return {
        "prime": prime,
        "depth": depth,
        "gain": gain,
        "resolution": n,
        "gap": min_angular_gap(n),
        "return_multiplier": normalized_return_ceiling(n),
        "efficiency": hop_efficiency(gain, n),
    }


def frobenius_number(m1: int, m2: int) -> int:
    """Largest integer not representable as a m1 + b m2 with a, b >= 0."""
    if m1 <= 1 or m2 <= 1 or gcd(m1, m2) != 1:
        raise ValueError("Frobenius formula requires coprime integers greater than 1")
    return m1 * m2 - m1 - m2


def bezout_min_abs(n: int, m1: int, m2: int) -> tuple[int, int]:
    """Solve n = a m1 + b m2 with |b| <= floor(m1/2)."""
    if gcd(m1, m2) != 1:
        raise ValueError("moduli must be coprime")
    inverse = pow(m2, -1, m1)
    residue = (n * inverse) % m1
    if residue > m1 // 2:
        residue -= m1
    hop_a = (n - residue * m2) // m1
    return hop_a, residue


def nonnegative_combination(n: int, m1: int, m2: int) -> tuple[int, int] | None:
    """Return one pair (a, b) >= 0 with n = a m1 + b m2, or None."""
    if n < 0:
        return None
    for hops_b in range(n // m2 + 1):
        remainder = n - hops_b * m2
        if remainder % m1 == 0:
            return remainder // m1, hops_b
    return None


def hybrid_split(n: int, main_gain: int, threshold: int = 8) -> tuple[int, int]:
    """Coarse hop count and remainder for the two-stage CRT algorithm."""
    if n < main_gain + threshold:
        raise ValueError("hybrid split requires n ≥ M_main + threshold")
    coarse = (n - threshold) // main_gain
    remainder = n - coarse * main_gain
    if not threshold <= remainder < main_gain + threshold:
        raise RuntimeError("hybrid remainder escaped the fine-approach window")
    return coarse, remainder
