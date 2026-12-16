"""Gravity checks: weak-field 1PN and negative-time force reversal.

Observational inputs (``G``, masses, …) are not asserted as “derived” here.
These tests check constitutive relations and sign structure against the Lean
positive source ``DoubleSpacetimeTheory/Gravity/Constitutive.lean`` and
``Light.lean`` (``γ = 1``, ``β_PPN = 1``).
"""

from __future__ import annotations

import math

import pytest
import sympy as sp

from calc.core import (
    field_angle,
    field_omega,
    field_potential,
    kappa,
    omega,
    release_acceleration,
)
from verify.tolerances import assert_abs_close, assert_rel_close

SQRT2 = math.sqrt(2.0)


def test_weak_field_omega_sq_gives_gamma_one_and_beta_ppn_one() -> None:
    """``Ω² = 1 - 2U + 2U² + O(U³)`` ⇒ ``γ = 1``, ``β_PPN = 1``.

    Lean: ``omega_channels_1pn``, ``hyperbolic_newtonian_fixes_1pn``.
    The refused conformal reading would give ``γ = -1``, ``β_PPN = 2/3``.
    """
    u = sp.symbols("U", real=True, nonnegative=True)
    omega_approx = 1 - u + u**2 / 2
    omega_sq = sp.expand(omega_approx**2)
    # Coefficient of U: -2 ⇒ γ = 1 in g₀₀ ∼ 1 + 2γ Φ/c² with U = -Φ/c².
    assert omega_sq.coeff(u, 1) == -2
    # Coefficient of U²: +2 ⇒ 2 β_PPN = 2 ⇒ β_PPN = 1.
    assert omega_sq.coeff(u, 2) == 2

    for u_val in (1e-4, 1e-5, 1e-6):
        approx = 1.0 - 2.0 * u_val + 2.0 * u_val**2
        actual = float(field_omega(u_val)) ** 2
        assert abs(actual - approx) < 20.0 * u_val**3


def test_refused_conformal_reading_does_not_match_hyperbolic_1pn() -> None:
    """``β²/2 = U`` (no U² correction) yields ``β_PPN = 2/3``, not DST."""
    u = sp.symbols("U", real=True, nonnegative=True)
    refused = sp.expand((1 - u + u**2 / 6) ** 2)
    assert refused.coeff(u, 2) == sp.Rational(4, 3)  # 2 * (2/3)
    canonical = sp.expand((1 - u + u**2 / 2) ** 2)
    assert canonical.coeff(u, 2) == 2


def test_newtonian_scale_c0_fixes_quartic_coefficient() -> None:
    """Matching Newtonian ``c₀² = 1/2`` fixes ``(1/3) c₀⁴ = 1/12``.

    Lean: ``hyperbolic_newtonian_fixes_1pn``.
    """
    c0_sq = 0.5
    assert_abs_close((1.0 / 3.0) * c0_sq**2, 1.0 / 12.0)
    beta = 0.05
    # U = sinh(c₀ β)² with c₀ = 1/√2 equals β²/2 + β⁴/12 + O(β⁶).
    u = float(field_potential(beta))
    approx = beta**2 / 2.0 + beta**4 / 12.0
    # Next term is O(β⁶); residual must stay well below β⁴.
    assert abs(u - approx) < beta**6


def test_release_acceleration_reverses_when_omega_negative() -> None:
    """For fixed ``∂Ω > 0`` (outward decreasing Ω), ``a`` flips with ``Ω³``.

    Positive time (``Ω > 0``): attraction toward denser potential (``a`` and
    ``∂Ω`` opposite). Negative time (``Ω < 0``): repulsion.
    """
    c = 1.0
    d_omega = 0.02  # ∂Ω > 0
    a_pos = float(release_acceleration(0.8, d_omega, c))
    a_neg = float(release_acceleration(-0.8, d_omega, c))
    assert a_pos < 0.0
    assert a_neg > 0.0
    assert_abs_close(a_neg, -a_pos)


def test_kappa_sign_tracks_sin_two_beta_across_pi_over_2() -> None:
    """Attraction (``κ > 0``) for ``β ∈ (0, π/2)``; repulsion for ``β ∈ (π/2, π)``."""
    assert float(kappa(0.4)) > 0.0
    assert float(kappa(1.2)) > 0.0
    assert float(kappa(math.pi / 2.0 + 0.3)) < 0.0
    assert float(kappa(2.5)) < 0.0
    # Ω itself changes sign at π/2.
    assert float(omega(1.0)) > 0.0
    assert float(omega(math.pi / 2.0 + 0.3)) < 0.0


def test_field_angle_crosses_pi_over_2_at_finite_u() -> None:
    """Hyperbolic law is unbounded: some finite ``U`` has ``β > π/2``."""
    u_cross = float(field_potential(math.pi / 2.0))
    assert u_cross > 0.0
    assert float(field_angle(u_cross)) == pytest.approx(math.pi / 2.0)
    assert float(field_omega(u_cross * 1.01)) < 0.0
