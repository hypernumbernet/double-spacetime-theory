"""Numerical tables and navigation arithmetic for dst-discrete-warp.

Uniform and specialized lattices reuse the null-free return ceiling.
Paper table entries are the four-significant-figure roundings of those
exact values. Bézout and Frobenius checks are exact integer arithmetic.
"""

from math import cos, exp, log, pi, sin, sqrt

import numpy as np
import pytest
from sympy import factorint

from calc.discrete_warp import (
    alighting_channel,
    bezout_min_abs,
    boarding_channel,
    boarding_kraus,
    canonical_velocity,
    divisibility_projection,
    divisibility_projection_weyl,
    frobenius_number,
    hop_efficiency,
    hop_gain,
    hybrid_effective_speed,
    hybrid_speed_lower_bound,
    hybrid_split,
    lindblad_lock_generator,
    lindblad_lock_trajectory,
    max_monitored_prime_power,
    nonnegative_combination,
    pos_time_projection,
    specialized_lattice_row,
    specialized_resolution,
    uniform_lattice_row,
)
from calc.quantum_lattice import has_null_site, normalized_return_ceiling, resolutions
from calc.weyl_channel import weyl
from verify.tolerances import assert_rel_close

UNIFORM_BOUNDS = (3, 5, 7, 9, 11, 13, 25, 27)
SPECIALIZED_MODES = tuple((p, k) for p in (3, 5, 7) for k in (1, 2, 3))

# Four-significant-figure entries of Tables 2 and 3 in dst-discrete-warp.
PAPER_UNIFORM = {
    3: (3, 6, 5.236e-1, 4.000e0, 3, 7.500e-1),
    5: (15, 30, 1.047e-1, 9.152e1, 5, 5.463e-2),
    7: (105, 210, 1.496e-2, 4.469e3, 7, 1.567e-3),
    9: (315, 630, 4.987e-3, 4.022e4, 9, 2.238e-4),
    11: (3465, 6930, 4.533e-4, 4.866e6, 9, 1.850e-6),
    13: (45045, 90090, 3.487e-5, 8.223e8, 9, 1.094e-8),
    25: (1.673e9, 3.346e9, 9.388e-10, 1.135e18, 25, 2.203e-17),
    27: (5.020e9, 1.004e10, 3.129e-10, 1.021e19, 27, 2.644e-18),
}
PAPER_SPECIALIZED = {
    (3, 1): (3, 6, 5.236e-1, 4.000e0, 7.500e-1),
    (3, 2): (9, 18, 1.745e-1, 3.316e1, 2.714e-1),
    (3, 3): (27, 54, 5.818e-2, 2.958e2, 9.128e-2),
    (5, 1): (5, 10, 3.142e-1, 1.047e1, 4.775e-1),
    (5, 2): (25, 50, 6.283e-2, 2.536e2, 9.857e-2),
    (5, 3): (125, 250, 1.257e-2, 6.333e3, 1.974e-2),
    (7, 1): (7, 14, 2.244e-1, 2.020e1, 3.466e-1),
    (7, 2): (49, 98, 3.206e-2, 9.734e2, 5.034e-2),
    (7, 3): (343, 686, 4.580e-3, 4.768e4, 7.194e-3),
}

# Four-significant-figure rounding is coarser than the shared 1e-12 default.
PAPER_REL_TOL = 5e-4


def test_uniform_lattice_matches_doubled_odd_branch() -> None:
    for bound in UNIFORM_BOUNDS:
        row = uniform_lattice_row(bound)
        levels = resolutions(bound)
        assert row["odd"] == levels.odd
        assert row["resolution"] == levels.doubled_odd == 2 * levels.odd
        assert not has_null_site(row["resolution"])
        assert_rel_close(row["gap"], pi / (2 * levels.odd))
        assert_rel_close(row["return_multiplier"], normalized_return_ceiling(row["resolution"]))
        assert_rel_close(row["efficiency"], row["gain"] / row["return_multiplier"])
        paper_odd, paper_n, paper_gap, paper_c, paper_gain, paper_eta = PAPER_UNIFORM[bound]
        assert_rel_close(row["odd"], paper_odd, rel_tol=PAPER_REL_TOL)
        assert_rel_close(row["resolution"], paper_n, rel_tol=PAPER_REL_TOL)
        assert_rel_close(row["gap"], paper_gap, rel_tol=PAPER_REL_TOL)
        assert_rel_close(row["return_multiplier"], paper_c, rel_tol=PAPER_REL_TOL)
        assert row["gain"] == paper_gain
        assert_rel_close(row["efficiency"], paper_eta, rel_tol=PAPER_REL_TOL)


def test_uniform_lattice_cost_explosion() -> None:
    shallow = uniform_lattice_row(3)
    deep = uniform_lattice_row(27)
    assert deep["gain"] / shallow["gain"] == 9
    assert deep["return_multiplier"] / shallow["return_multiplier"] > 1e18
    assert max_monitored_prime_power(13) == 9
    assert max_monitored_prime_power(25) == 25
    assert max_monitored_prime_power(27) == 27


def test_specialized_lattice_is_null_free() -> None:
    for prime, depth in SPECIALIZED_MODES:
        row = specialized_lattice_row(prime, depth)
        n = specialized_resolution(prime, depth)
        assert row["gain"] == hop_gain(prime, depth) == prime**depth
        assert row["resolution"] == n == 2 * prime**depth
        assert n > 4 and n % 4 != 0
        assert not has_null_site(n)
        assert_rel_close(row["gap"], pi / (2 * prime**depth))
        assert_rel_close(row["return_multiplier"], 1 / sin(row["gap"]) ** 2)
        assert_rel_close(row["efficiency"], hop_efficiency(row["gain"], n))
        paper_gain, paper_n, paper_gap, paper_c, paper_eta = PAPER_SPECIALIZED[(prime, depth)]
        assert row["gain"] == paper_gain
        assert row["resolution"] == paper_n
        assert_rel_close(row["gap"], paper_gap, rel_tol=PAPER_REL_TOL)
        assert_rel_close(row["return_multiplier"], paper_c, rel_tol=PAPER_REL_TOL)
        assert_rel_close(row["efficiency"], paper_eta, rel_tol=PAPER_REL_TOL)


def test_specialized_lattice_beats_uniform_cost() -> None:
    specialized = specialized_lattice_row(3, 3)
    uniform = uniform_lattice_row(27)
    assert specialized["gain"] == uniform["gain"] == 27
    assert specialized["return_multiplier"] < 300
    assert uniform["return_multiplier"] > 1e19


def test_shallow_modes_maximize_hop_efficiency() -> None:
    efficiencies = {
        (prime, depth): specialized_lattice_row(prime, depth)["efficiency"]
        for prime, depth in SPECIALIZED_MODES
    }
    ranked = sorted(efficiencies, key=efficiencies.get, reverse=True)
    assert ranked[0] == (3, 1)
    assert ranked[1] == (5, 1)
    assert ranked[2] == (7, 1)
    assert efficiencies[(3, 1)] > efficiencies[(3, 2)] > efficiencies[(3, 3)]
    assert specialized_lattice_row(7, 3)["return_multiplier"] > 4.7e4


def test_specialized_scaling_at_large_depth() -> None:
    for prime, depth in ((3, 3), (5, 3), (7, 3)):
        row = specialized_lattice_row(prime, depth)
        gain = row["gain"]
        assert_rel_close(row["return_multiplier"], 4 / pi**2 * gain**2, rel_tol=2e-3)
        assert_rel_close(row["efficiency"], pi**2 / 4 / gain, rel_tol=2e-3)


def test_bezout_decomposition_for_three_and_five() -> None:
    for n in range(-20, 41):
        hops_a, hops_b = bezout_min_abs(n, 3, 5)
        assert hops_a * 3 + hops_b * 5 == n
        assert abs(hops_b) <= 1
        residue = n % 3
        if residue == 0:
            assert hops_b == 0 and hops_a == n // 3
        elif residue == 1:
            assert hops_b == -1 and hops_a == (n + 5) // 3
        else:
            assert hops_b == 1 and hops_a == (n - 5) // 3


def test_frobenius_threshold_for_three_and_five() -> None:
    assert frobenius_number(3, 5) == 7
    assert (3 - 1) * (5 - 1) == 8
    missing = [n for n in range(0, 8) if nonnegative_combination(n, 3, 5) is None]
    assert missing == [1, 2, 4, 7]
    for n in range(8, 80):
        pair = nonnegative_combination(n, 3, 5)
        assert pair is not None
        hops_a, hops_b = pair
        assert hops_a >= 0 and hops_b >= 0
        assert hops_a * 3 + hops_b * 5 == n


@pytest.mark.parametrize("main_gain", [9, 25, 27, 49])
def test_hybrid_crt_remainder_window(main_gain: int) -> None:
    for n in range(main_gain + 8, main_gain + 40):
        coarse, remainder = hybrid_split(n, main_gain)
        assert coarse >= 1
        assert 8 <= remainder < main_gain + 8
        assert n == coarse * main_gain + remainder
        pair = nonnegative_combination(remainder, 3, 5)
        assert pair is not None
        hops_a, hops_b = pair
        assert hops_a * 3 + hops_b * 5 == remainder


def test_three_dimensional_rounding_bound() -> None:
    # Worst-case nearest-lattice residual on the unit cube of side a_grid.
    residual = ((0.5) ** 2 + (0.5) ** 2 + (0.5) ** 2) ** 0.5
    assert_rel_close(residual, 3**0.5 / 2)


def test_canonical_velocity_local_speed_bound() -> None:
    c = 2.99792458e8
    for beta in (-2.7, -1.1, 0.0, 0.4, 2.2, pi):
        om = cos(beta)
        for m in (0.0, 1e-30, 1.0):
            for p in (-1e5, -1.0, 0.0, 1.0, 1e5):
                v = canonical_velocity(om, p, m, c=c)
                assert abs(v) <= c * om**2 + 1e-6
                assert c * om**2 <= c + 1e-12
                if m == 0.0 and p != 0.0 and abs(om) > 1e-12:
                    assert_rel_close(abs(v), c * om**2)


def test_rational_product_formula_and_padic_compression() -> None:
    for n in (1, 6, 15, 27, 45, 105, 315, 2025, 3465):
        fac = factorint(n)
        prod_padic = 1.0
        log_sum = log(n)
        for p, e in fac.items():
            norm_p = p ** (-e)
            prod_padic *= norm_p
            log_sum += log(norm_p)
        assert_rel_close(n * prod_padic, 1.0)
        assert abs(log_sum) < 1e-12


@pytest.mark.parametrize(("n", "d1", "d2"), [(6, 2, 3), (10, 2, 5), (30, 3, 5), (210, 5, 7)])
def test_divisibility_projection_weyl_power_sum_and_algebra(n: int, d1: int, d2: int) -> None:
    p1 = divisibility_projection(n, d1)
    p2 = divisibility_projection(n, d2)
    p12 = divisibility_projection(n, d1 * d2)
    assert np.allclose(p1, divisibility_projection_weyl(n, d1), atol=1e-12)
    assert np.allclose(p2, divisibility_projection_weyl(n, d2), atol=1e-12)
    assert np.allclose(p1 @ p1, p1, atol=1e-12)
    assert np.allclose(p1.conj().T, p1, atol=1e-12)
    assert_rel_close(np.trace(p1).real, n / d1)
    assert np.allclose(p1 @ p2, p12, atol=1e-12)
    assert np.allclose(p1 @ p2, p2 @ p1, atol=1e-12)


def test_exact_analytic_bounds_and_global_monotonicity() -> None:
    # Exact closed forms at N = 6 and N = 10.
    row3 = specialized_lattice_row(3, 1)
    row5 = specialized_lattice_row(5, 1)
    assert_rel_close(row3["return_multiplier"], 4.0)
    assert_rel_close(row3["efficiency"], 0.75)
    assert_rel_close(row5["return_multiplier"], 6.0 + 2.0 * sqrt(5.0))
    assert_rel_close(row5["efficiency"], (15.0 - 5.0 * sqrt(5.0)) / 8.0)

    # Exact two-sided bounds and strict global monotonicity over odd M >= 3.
    prev_eta = float("inf")
    for m in range(3, 101, 2):
        n = 2 * m
        c_val = normalized_return_ceiling(n)
        eta = hop_efficiency(m, n)
        assert (4.0 / pi**2) * m**2 < c_val <= (4.0 / 9.0) * m**2 + 1e-12
        assert 9.0 / (4.0 * m) - 1e-12 <= eta < (pi**2) / (4.0 * m)
        assert eta < prev_eta
        prev_eta = eta


def test_hybrid_effective_speed_exact_bounds_and_asymptotics() -> None:
    for main_gain in (5, 7, 9, 25, 27):
        for t_switch in (0.0, 12.5):
            for n in (main_gain + 8, 500, 10_000, 500_000):
                eff = hybrid_effective_speed(n, main_gain, t_switch=t_switch)
                low = hybrid_speed_lower_bound(n, main_gain, t_switch=t_switch)
                assert low - 1e-12 <= eff <= main_gain + 1e-12
            eff_far = hybrid_effective_speed(10_000_000, main_gain, t_switch=t_switch)
            assert_rel_close(eff_far, float(main_gain), rel_tol=1e-4)


@pytest.mark.parametrize("d", [3, 5, 7, 9, 25])
@pytest.mark.parametrize("gauge", ["polarity", "parity"])
def test_cptp_boarding_alighting_and_lindblad_locking(d: int, gauge: str) -> None:
    n = 2 * d
    p_d = divisibility_projection(n, d)
    p_2 = divisibility_projection(n, 2)
    pi_pos = pos_time_projection(d)
    t_half = weyl(n, 0, d)
    ks = boarding_kraus(d, gauge=gauge)

    # CPTP completeness: sum K_r^dag K_r == I.
    comp = sum(k.conj().T @ k for k in ks)
    assert np.allclose(comp, np.eye(n), atol=1e-12)

    # Non-unitality witness: B(I) = d * P_d.
    assert np.allclose(boarding_channel(d, np.eye(n), gauge=gauge), d * p_d, atol=1e-12)

    # Random mixed density matrix.
    rng = np.random.default_rng(100 + d)
    mat = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    rho = mat @ mat.conj().T
    rho /= np.trace(rho)

    locked = boarding_channel(d, rho, gauge=gauge)
    assert np.allclose(np.trace(locked), 1.0, atol=1e-12)
    assert np.allclose(p_d @ locked @ p_d, locked, atol=1e-12)
    assert np.allclose(boarding_channel(d, locked, gauge=gauge), locked, atol=1e-12)
    # T_{1/2} covariance.
    flipped = t_half @ rho @ t_half.conj().T
    assert np.allclose(
        boarding_channel(d, flipped, gauge=gauge),
        t_half @ locked @ t_half.conj().T,
        atol=1e-12,
    )
    # Gauge-specific conservation law.
    if gauge == "parity":
        assert np.allclose(np.trace(p_2 @ locked), np.trace(p_2 @ rho), atol=1e-12)
    else:
        assert np.allclose(np.trace(pi_pos @ locked), np.trace(pi_pos @ rho), atol=1e-12)
        # Positive-time pure pole locking: Pi_+ rho Pi_+ -> |0><0|.
        rho_pos = pi_pos @ rho @ pi_pos
        rho_pos /= np.trace(rho_pos)
        pole0 = np.zeros((n, n), dtype=complex)
        pole0[0, 0] = 1.0
        assert np.allclose(boarding_channel(d, rho_pos, gauge="polarity"), pole0, atol=1e-12)

    # Alighting twirl properties: unital, disperses P_d to I/d, and forms an exact
    # recovery pair B_d(A_d(rho_locked)) = rho_locked on the locked subspace for every gauge.
    assert np.allclose(alighting_channel(d, np.eye(n), gauge=gauge), np.eye(n), atol=1e-12)
    assert np.allclose(alighting_channel(d, p_d, gauge=gauge), np.eye(n) / d, atol=1e-12)
    assert np.allclose(
        boarding_channel(d, alighting_channel(d, locked, gauge=gauge), gauge=gauge),
        locked,
        atol=1e-12,
    )
    if gauge == "parity":
        # Even shifts form a subgroup of Z/(2d)Z, so B o A = B on every input state.
        assert np.allclose(
            boarding_channel(d, alighting_channel(d, rho, gauge=gauge), gauge=gauge),
            locked,
            atol=1e-12,
        )
    else:
        # Polarity alighting disperses |0><0| strictly onto the uniform positive-time sector.
        pole0 = np.zeros((n, n), dtype=complex)
        pole0[0, 0] = 1.0
        assert np.allclose(alighting_channel(d, pole0, gauge="polarity"), pi_pos / d, atol=1e-12)

    # Continuous-time GKSL Lindblad trajectory & exact exponential decay.
    gamma = 1.7
    t = 0.65
    dt = 1e-7
    rho_t = lindblad_lock_trajectory(d, gamma, rho, t, gauge=gauge)
    num_deriv = (
        lindblad_lock_trajectory(d, gamma, rho, t + dt, gauge=gauge)
        - lindblad_lock_trajectory(d, gamma, rho, t - dt, gauge=gauge)
    ) / (2.0 * dt)
    assert np.allclose(num_deriv, lindblad_lock_generator(d, gamma, rho_t, gauge=gauge), atol=1e-6)
    q_d = np.eye(n) - p_d
    assert_rel_close(
        np.trace(q_d @ rho_t).real,
        exp(-gamma * t) * np.trace(q_d @ rho).real,
    )
