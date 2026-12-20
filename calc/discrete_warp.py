"""Numerical metrics for the discrete-warp paper.

Hop gain, return-time ceilings and hop efficiency reuse the null-free
return ceiling of ``calc.quantum_lattice``. Bézout and Frobenius
arithmetic is exact integer arithmetic.
"""

from math import exp, gcd, pi, sqrt

import numpy as np

from calc.quantum_lattice import (
    has_null_site,
    normalized_return_ceiling,
    resolutions,
)
from calc.weyl_channel import weyl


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


def canonical_velocity(omega_val: float, p: float, m: float, c: float = 1.0) -> float:
    """Canonical velocity ∂H/∂p = Ω³ c² p / √(Ω² c² p² + m² c⁴)."""
    rad = omega_val**2 * c**2 * p**2 + m**2 * c**4
    if rad <= 0:
        return 0.0
    return (omega_val**3 * c**2 * p) / sqrt(rad)


def hybrid_effective_speed(
    n: int,
    main_gain: int,
    *,
    a_grid: float = 1.0,
    c: float = 1.0,
    t_switch: float = 0.0,
) -> float:
    """Mean effective light speed c'_eff(n) of the two-stage CRT voyage (Ω = 1)."""
    coarse, remainder = hybrid_split(n, main_gain, threshold=8)
    pair = nonnegative_combination(remainder, 3, 5)
    if pair is None:
        raise RuntimeError("remainder above Frobenius threshold must decompose")
    hops_a, hops_b = pair
    duration = (coarse + hops_a + hops_b) * a_grid / c + t_switch
    return n * a_grid / duration


def hybrid_speed_lower_bound(
    n: int,
    main_gain: int,
    *,
    a_grid: float = 1.0,
    c: float = 1.0,
    t_switch: float = 0.0,
) -> float:
    """Exact analytic lower bound on c'_eff(n) for the two-stage CRT voyage."""
    if main_gain < 3 or n <= 0:
        raise ValueError("requires M_main >= 3 and n > 0")
    denom = (
        1.0
        + (main_gain - 3) * (main_gain + 7) / (3.0 * n)
        + main_gain * c * t_switch / (n * a_grid)
    )
    return main_gain * c / denom


def _check_odd_modulus(d: int) -> int:
    if d < 3 or d % 2 == 0:
        raise ValueError("specialized warp modulus d must be an odd integer >= 3")
    return 2 * d


def divisibility_projection(n: int, d: int) -> np.ndarray:
    """Diagonal divisibility projection P_d = ∑_{d | m} |m⟩⟨m| on ℂ[ℤ/nℤ]."""
    if n <= 0 or d <= 0 or n % d != 0:
        raise ValueError("d must be a positive divisor of n")
    j = np.arange(n)
    return np.diag((j % d == 0).astype(complex))


def divisibility_projection_weyl(n: int, d: int) -> np.ndarray:
    """Exact Weyl clock power-sum representation (1/d) ∑_{t=0}^{d-1} M_{n/d}^t."""
    if n <= 0 or d <= 0 or n % d != 0:
        raise ValueError("d must be a positive divisor of n")
    step = n // d
    clock = weyl(n, step, 0)
    acc = np.zeros((n, n), dtype=complex)
    power = np.eye(n, dtype=complex)
    for _ in range(d):
        acc += power
        power = power @ clock
    return acc / d


def pos_time_projection(d: int) -> np.ndarray:
    """Physical positive-time sector projection Π_+ (cos(π m / d) > 0) on N = 2 d."""
    n = _check_odd_modulus(d)
    j = np.arange(n)
    mask = (2 * j < d) | (3 * d < 2 * j)
    return np.diag(mask.astype(complex))


def coset_shifts(d: int, gauge: str = "polarity") -> list[int]:
    """Canonical coset representatives σ(r) ∈ ℤ/(2d)ℤ with σ(r) ≡ r (mod d), σ(0) = 0."""
    _check_odd_modulus(d)
    if gauge == "parity":
        return [r if r % 2 == 0 else r + d for r in range(d)]
    if gauge == "polarity":
        return [r if 2 * r < d else r + d for r in range(d)]
    raise ValueError("gauge must be 'polarity' or 'parity'")


def boarding_kraus(d: int, gauge: str = "polarity") -> list[np.ndarray]:
    """Kraus family K_r = P_d S_{-σ(r)} for linear CPTP boarding on N = 2 d."""
    n = _check_odd_modulus(d)
    p_d = divisibility_projection(n, d)
    return [p_d @ weyl(n, 0, (-s) % n) for s in coset_shifts(d, gauge=gauge)]


def boarding_channel(d: int, rho: np.ndarray, gauge: str = "polarity") -> np.ndarray:
    """Apply the linear CPTP boarding channel ℬ_d^σ(ρ) = ∑_r K_r ρ K_r†."""
    ks = boarding_kraus(d, gauge=gauge)
    return sum(k @ rho @ k.conj().T for k in ks)


def alighting_channel(d: int, rho: np.ndarray, gauge: str = "polarity") -> np.ndarray:
    """Apply the unital CPTP alighting twirl 𝒜_d^σ(ρ) = (1/d) ∑_r S_{σ(r)} ρ S_{σ(r)}†."""
    n = _check_odd_modulus(d)
    shifts = [weyl(n, 0, s % n) for s in coset_shifts(d, gauge=gauge)]
    return sum(u @ rho @ u.conj().T for u in shifts) / d


def lindblad_lock_generator(
    d: int, gamma: float, rho: np.ndarray, gauge: str = "polarity"
) -> np.ndarray:
    """Continuous-time GKSL locking generator ℒ_d^σ(γ, ρ) with L_r = √γ K_r (r ≥ 1)."""
    n = _check_odd_modulus(d)
    p_d = divisibility_projection(n, d)
    q_d = np.eye(n, dtype=complex) - p_d
    b_rho = boarding_channel(d, rho, gauge=gauge)
    return gamma * (b_rho - p_d @ rho @ p_d) - 0.5 * gamma * (q_d @ rho + rho @ q_d)


def lindblad_lock_trajectory(
    d: int, gamma: float, rho0: np.ndarray, t: float, gauge: str = "polarity"
) -> np.ndarray:
    """Exact closed-form solution ρ(t) = exp(t ℒ_d^σ)(ρ_0) of the Lindblad locking ODE."""
    n = _check_odd_modulus(d)
    p_d = divisibility_projection(n, d)
    q_d = np.eye(n, dtype=complex) - p_d
    b_rho0 = boarding_channel(d, rho0, gauge=gauge)
    e1 = exp(-gamma * t)
    e2 = exp(-0.5 * gamma * t)
    return (
        e1 * (q_d @ rho0 @ q_d)
        + e2 * (p_d @ rho0 @ q_d + q_d @ rho0 @ p_d)
        + p_d @ rho0 @ p_d
        + (1.0 - e1) * (b_rho0 - p_d @ rho0 @ p_d)
    )
