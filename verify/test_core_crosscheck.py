"""Cross-check ``calc.core`` against the Lean canonical formulas.

Expected values are the statements in
``DoubleSpacetimeTheory/Gravity/Constitutive.lean``, not a second call
into the function under test. SymPy assumptions are explicit
(``real=True``, and ``nonnegative=True`` where ``U ≥ 0``).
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
    release_factor,
)
from verify.tolerances import assert_abs_close, assert_rel_close

SQRT2 = math.sqrt(2.0)


def _lean_kappa(beta: float) -> float:
    """Lean ``releaseFactor`` written out independently of ``calc.core``."""
    return (math.cos(beta) ** 2 * math.sin(2.0 * beta)) / (
        SQRT2 * math.sinh(SQRT2 * beta)
    )


def test_constitutive_scale_is_beta_over_sqrt2_not_beta_over_2() -> None:
    beta = 0.8
    canonical = math.sinh(beta / SQRT2) ** 2
    wrong_half = math.sinh(beta / 2.0) ** 2
    assert_abs_close(field_potential(beta), canonical)
    assert canonical != pytest.approx(wrong_half)


def test_field_angle_inverts_field_potential_for_nonnegative_u() -> None:
    for u in (0.0, 1e-6, 0.01, 0.5, 2.0, 10.0):
        beta = float(field_angle(u))
        assert beta >= 0.0
        assert_rel_close(field_potential(beta), u, abs_tol=1e-12)


def test_field_angle_rejects_negative_potential() -> None:
    with pytest.raises(ValueError, match="U ≥ 0"):
        field_angle(-0.1)


def test_weak_field_omega_matches_1pn_through_u_squared() -> None:
    """``Ω = 1 - U + U²/2 + O(U³)`` (Lean ``hyperbolic_cos_1pn``)."""
    for u in (1e-4, 1e-5, 1e-6):
        approx = 1.0 - u + 0.5 * u**2
        remainder = float(field_omega(u)) - approx
        assert abs(remainder) < 10.0 * u**3


def test_u_series_starts_beta_squared_over_2_plus_beta_fourth_over_12() -> None:
    """``U(β) = β²/2 + β⁴/12 + O(β⁶)`` from ``(cosh(√2 β) - 1) / 2``."""
    beta = sp.symbols("beta", real=True)
    u = sp.sinh(beta / sp.sqrt(2)) ** 2
    series = sp.series(u, beta, 0, 6).removeO()
    expected = beta**2 / 2 + beta**4 / 12
    assert sp.expand(series - expected) == 0


def test_wrong_half_angle_scale_does_not_match_u_squared_coefficient() -> None:
    """``sinh(β/2)²`` does not reproduce ``β²/2 + β⁴/12``."""
    beta = sp.symbols("beta", real=True)
    wrong = sp.series(sp.sinh(beta / 2) ** 2, beta, 0, 6).removeO()
    canonical = beta**2 / 2 + beta**4 / 12
    assert sp.expand(wrong - canonical) != 0


def test_omega_positive_before_pi_over_2_and_negative_after() -> None:
    assert float(omega(0.3)) > 0.0
    assert float(omega(1.0)) > 0.0
    assert float(omega(math.pi / 2.0 + 0.2)) < 0.0
    assert float(omega(2.5)) < 0.0
    assert float(field_omega(0.0)) == pytest.approx(1.0)
    # No absolute value: a negative cosine stays negative.
    assert float(omega(2.5)) == pytest.approx(math.cos(2.5))
    assert float(omega(2.5)) != pytest.approx(abs(math.cos(2.5)))


def test_kappa_matches_lean_release_factor() -> None:
    samples = (0.2, 0.7, 1.2, math.pi / 2.0, 2.0, 2.8, -0.4)
    for beta in samples:
        assert_rel_close(kappa(beta), _lean_kappa(beta), abs_tol=1e-15)
        assert_rel_close(release_factor(beta), _lean_kappa(beta), abs_tol=1e-15)


def test_kappa_undefined_at_zero() -> None:
    with pytest.raises(ValueError, match="undefined"):
        kappa(0.0)


def test_kappa_newtonian_limit_is_one() -> None:
    beta = sp.symbols("beta", real=True, positive=True)
    expr = (sp.cos(beta) ** 2 * sp.sin(2 * beta)) / (
        sp.sqrt(2) * sp.sinh(sp.sqrt(2) * beta)
    )
    assert sp.limit(expr, beta, 0) == 1
    # κ(β) = 1 + O(β²). The deficit at β = 10⁻⁴ is about 2 β².
    for small in (1e-3, 1e-4, 1e-6):
        assert abs(float(kappa(small)) - 1.0) < 3.0 * small**2


def test_release_acceleration_angle_identity_both_signs() -> None:
    """Lean ``release_acceleration_signed`` on both sides of ``π/2``.

    ``-Ω³ c² dΩ = (1/2) cos²β · c² · sin(2β) · dβ``
    with ``Ω = cos β`` and ``dΩ = -sin β · dβ``.
    """
    c = 2.5
    d_beta = 0.03
    for beta in (0.4, 1.2, math.pi / 2.0 + 0.3, 2.7):
        om = math.cos(beta)
        d_omega = -math.sin(beta) * d_beta
        actual = float(release_acceleration(om, d_omega, c))
        expected = (
            0.5 * math.cos(beta) ** 2 * c**2 * math.sin(2.0 * beta) * d_beta
        )
        assert_abs_close(actual, expected)
        assert om == pytest.approx(float(omega(beta)))


def test_sympy_does_not_fold_negative_omega_to_absolute_value() -> None:
    beta = sp.symbols("beta", real=True)
    signed = sp.cos(beta)
    assert sp.simplify(signed.subs(beta, 2.5) - abs(math.cos(2.5))) != 0
    assert float(signed.subs(beta, 2.5)) == pytest.approx(math.cos(2.5))
