"""Exact one-axis grids for DST quantum logic (angles measured in turns).

Arithmetic is defined even for the initial resolutions 1..4; the physical
dual circle uses N > 4. No operation enumerates the sites of a resolution.
"""

from fractions import Fraction
from math import gcd, lcm
from typing import NamedTuple


class Resolutions(NamedTuple):
    full: int
    odd: int
    doubled_odd: int


def resolutions(bound: int) -> Resolutions:
    """LCM through B, its odd part, and the branch retaining one factor 2."""
    if bound < 1:
        raise ValueError("B must be positive")
    full = 1
    for k in range(2, bound + 1):
        full = lcm(full, k)
    # The 2-part of the LCM is the largest power of two at most B.
    odd = full >> (bound.bit_length() - 1)
    return Resolutions(full, odd, 2 * odd)


def available_divisor(n: int, bound: int) -> int:
    """LCM of the prime powers ≤ B that define predicates modulo N."""
    if n <= 0:
        raise ValueError("N must be positive")
    return gcd(n, resolutions(bound).full)


def has_null_site(n: int, *, half_shift: bool = False) -> bool:
    """Check the entire grid before any sites are removed."""
    if n <= 0:
        raise ValueError("N must be positive")
    return n % 4 == (2 if half_shift else 0)


def site_turn(n: int, m: int, *, half_shift: bool = False) -> Fraction:
    """Canonical angle β/(2π) for a label modulo N."""
    if n <= 0:
        raise ValueError("N must be positive")
    return Fraction(2 * (m % n) + int(half_shift), 2 * n)


def _ratio(n: int, fine: int) -> int:
    if n <= 0 or fine <= 0 or fine % n:
        raise ValueError("fine resolution must be a positive multiple of N")
    return fine // n


def angle_image(n: int, fine: int, m: int, *, half_shift: bool = False) -> int | None:
    """Same-angle label, or None if the two half-shifted grids are disjoint."""
    r = _ratio(n, fine)
    if half_shift and r % 2 == 0:
        return None
    return r * (m % n) + (r // 2 if half_shift else 0)


def residue_label(n: int, fine: int, label: int) -> int:
    """Quotient of labels from the fine grid to N, not an angle map."""
    _ratio(n, fine)
    return label % n


def pulled_divisor(n: int, fine: int, d: int) -> int:
    """Divisor tested on the ordinary coarse grid by pulling back d | r*m.

    A fixed predicate is preserved on every label iff the result equals d.
    Also accepts fine-only divisors, e.g. r*d for a coarse divisor d.
    """
    r = _ratio(n, fine)
    if d <= 0 or fine % d:
        raise ValueError("d must be a positive divisor of the fine resolution")
    return d // gcd(d, r)
