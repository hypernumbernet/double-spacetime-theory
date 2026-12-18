"""Quantum-gravity numerical checks: barrier slope, geodetic factor, CHSH.

Lean: ``Quantum/DiracGravity.lean``, ``Quantum/Entanglement.lean``.
Paper: ``papers/dst-quantum-gravity.tex``.

Dirac matrices and Clifford identities stay in Lean. These tests check the
scalar bounds the paper quotes.
"""

from __future__ import annotations

import math

import numpy as np

from calc.core import omega
from calc.quantum import (
    barrier_slope_coeff,
    chsh_standard,
    g_so_minus,
    g_so_plus,
    probability_speed_ceiling,
    singlet_correlation,
)
from verify.tolerances import assert_abs_close, assert_rel_close

SQRT2 = math.sqrt(2.0)


def test_barrier_slope_lies_between_2_and_2_2() -> None:
    """``2 < r_s κ_Ω < 2.2``, with value ``≈ 2.084``.

    Lean: ``barrierSlopeCoeff``, ``barrier_slope_bounds``.
    """
    x = math.pi / (2.0 * SQRT2)
    written = SQRT2 * math.sinh(x) ** 3 / math.cosh(x)
    slope = barrier_slope_coeff()
    assert_rel_close(slope, written)
    assert 2.0 < slope < 2.2
    assert_abs_close(slope, 2.0842, abs_tol=1e-4)


def test_omega_squared_has_a_double_zero_at_the_barrier() -> None:
    """``Ω = cos β = 0`` at ``β = π/2`` forces ``d(Ω²)/dβ = 0``.

    Lean: ``continuum_double_zero_surface_gravity``. ``β`` is in radians.
    """
    beta = math.pi / 2.0
    assert_abs_close(float(omega(beta)), 0.0, abs_tol=1e-15)
    assert_abs_close(-math.sin(2.0 * beta), 0.0, abs_tol=1e-15)
    step = 1e-6

    def omega_sq(value: float) -> float:
        return float(omega(value)) ** 2

    deriv = (omega_sq(beta + step) - omega_sq(beta - step)) / (2.0 * step)
    assert abs(deriv) < 1e-9


def test_geodetic_factor_is_three_halves_and_reverses_in_negative_time() -> None:
    """``g_SO⁺(1, m) = 3/(4m)``, so ``2 m g_SO⁺ = 3/2``.

    ``g_SO⁻(-Ω, E) = -g_SO⁺(Ω, E)``, and ``g_SO⁻(-1, m) = -3/(4m)``.
    Lean: ``geodetic_spin_orbit_three_halves``.
    """
    mass = 4.0
    plus_rest = g_so_plus(1.0, mass, mass)
    assert_rel_close(plus_rest, 3.0 / (4.0 * mass))
    assert_rel_close(2.0 * mass * plus_rest, 1.5)
    assert_rel_close(g_so_minus(-1.0, mass, mass), -3.0 / (4.0 * mass))

    omega_value, energy, mass_g = 0.7, 1.4, 0.5
    plus = (
        omega_value**3
        * (2.0 * energy + mass_g * omega_value)
        / (energy + mass_g * omega_value) ** 2
    )
    flipped = -omega_value
    minus = (
        flipped**3
        * (2.0 * energy - mass_g * flipped)
        / (energy - mass_g * flipped) ** 2
    )
    assert_rel_close(g_so_plus(omega_value, energy, mass_g), plus)
    assert_rel_close(g_so_minus(flipped, energy, mass_g), minus)
    assert_rel_close(minus, -plus)


def test_singlet_chsh_exceeds_two() -> None:
    """Standard-angle CHSH sum is ``2√2 > 2``. Correlation is ``-â · b̂``.

    Lean: ``singlet_correlation_and_chsh``.
    """
    a = (1.0, 0.0, 0.0)
    assert_abs_close(singlet_correlation(a, a), -1.0)
    assert_abs_close(singlet_correlation(a, (0.0, 1.0, 0.0)), 0.0)
    value = chsh_standard()
    assert_rel_close(value, 2.0 * math.sqrt(2.0))
    assert value > 2.0


def test_probability_speed_ceiling_stays_positive_for_negative_omega() -> None:
    """The ceiling is ``c Ω²``. ``Ω < 0`` does not flip the sign of the bound.

    Lean: ``signedDirac_probability_speed_bound``. ``c`` is in m s⁻¹ and the
    current components are in units of the density ``ρ``.
    """
    c = 2.0
    omega_value = -0.4
    ceiling = probability_speed_ceiling(c, omega_value)
    assert ceiling > 0.0
    assert_abs_close(ceiling, c * omega_value**2)
    assert_abs_close(ceiling, probability_speed_ceiling(c, -omega_value))

    rho = 1.0
    saturated = np.array([rho, 0.0, 0.0])
    speed = c * float(np.linalg.norm(omega_value**2 * saturated)) / rho
    assert_abs_close(speed, c * omega_value**2)

    interior = np.array([0.2, 0.2, 0.0])
    interior_speed = c * float(np.linalg.norm(omega_value**2 * interior)) / rho
    assert interior_speed < c * omega_value**2
