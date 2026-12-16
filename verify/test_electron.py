"""Electron-shell checks: charge channel, spherical groove, ``ℓ_E`` vs ``ℓ_Q``.

``ℓ_Q = √α ℓ_P`` is derived from observational CODATA inputs (including ``G``).
``ℓ_E`` is an electromagnetic characteristic length bounded by Lamb-shift
phenomenology; it is **not** identified with ``ℓ_Q``, ``ℓ_C``, or ``r_cl``.
Observational bounds on ``ℓ_E`` are inputs to the comparison, not theory
outputs asserted as “derived success.”
"""

from __future__ import annotations

import math

import pytest

from calc.constants import load_codata
from calc.core import (
    channel_eq_radius,
    channel_force,
    channel_null_radius,
    channel_omega,
    channel_potential,
    field_potential,
    kappa,
)
from verify.tolerances import assert_abs_close, assert_rel_close

# Phenomenological upper bounds quoted in README / electron-shell paper.
# These are observational constraints on ℓ_E, not DST-derived values.
ELL_E_LAMB_FULL_SHIFT_M = 0.0256e-15  # < 0.0256 fm from full Lamb shift alone
ELL_E_LAMB_10KHZ_M = 2.5e-22  # < 2.5e-7 fm at 10 kHz residual
R_CL_M = 2.8179403262e-15  # classical electron radius (CODATA-scale reference)


@pytest.fixture(scope="module")
def observational_codata():
    """Fixture name marks CODATA rows as observational inputs (README rule 4)."""
    return load_codata()


def test_ell_q_matches_paper_scale(observational_codata) -> None:
    """``ℓ_Q ≈ 1.381×10⁻³⁶ m``, ``λ_Q ≈ 2.609×10⁻²⁶`` from CODATA + ``G``."""
    c = observational_codata
    assert_rel_close(c.ell_q, 1.381e-36, rel_tol=5e-3)
    assert_rel_close(c.lambda_q, 2.609e-26, rel_tol=5e-3)


def test_ell_q_is_not_compton_or_classical_radius(observational_codata) -> None:
    """Charge spacetime length stays distinct from ``ℓ_C`` and ``r_cl``."""
    c = observational_codata
    assert c.ell_q < 1e-30
    assert c.ell_compton == pytest.approx(3.8615926796e-13, rel=1e-9)
    assert c.ell_q / c.ell_compton < 1e-20
    assert c.ell_q / R_CL_M < 1e-20


def test_ell_e_lamb_bounds_are_far_above_ell_q(observational_codata) -> None:
    """Lamb-shift caps on ``ℓ_E`` still dwarf ``ℓ_Q``; they are not equal."""
    ell_q = observational_codata.ell_q
    assert ELL_E_LAMB_FULL_SHIFT_M > ell_q * 1e10
    assert ELL_E_LAMB_10KHZ_M > ell_q * 1e10
    # Even the tight 10 kHz cap is ≪ Compton / classical radii.
    assert ELL_E_LAMB_10KHZ_M < observational_codata.ell_compton * 1e-6
    assert ELL_E_LAMB_10KHZ_M < R_CL_M * 1e-6


def test_outer_null_barrier_factor_is_about_0_5458() -> None:
    """``r_{E,0}^null / ℓ = 1 / sinh²(π/(2√2)) ≈ 0.5458``.

    Lean: ``channelNullRadius``; README quote ``≈ 0.5458 ℓ_E``.
    """
    factor = 1.0 / float(field_potential(0.5 * math.pi))
    assert_rel_close(factor, 0.5458, rel_tol=5e-4)
    ell = 1.0e-15
    assert_rel_close(channel_null_radius(ell, 0), factor * ell, abs_tol=0.0)


def test_null_radius_has_omega_zero_and_groove_depth() -> None:
    """At every barrier, ``Ω = 0`` and ``V = k_pair / (4 ℓ)`` (quartic groove floor)."""
    ell = 2.0e-15
    k_pair = 1.0
    for n in (0, 1, 2):
        r_null = channel_null_radius(ell, n)
        assert_abs_close(channel_omega(ell, r_null), 0.0, abs_tol=1e-12)
        assert_rel_close(
            channel_potential(k_pair, ell, r_null),
            k_pair / (4.0 * ell),
            abs_tol=1e-18,
        )


def test_layer_contraction_ratio_tends_to_exp_minus_sqrt2_pi() -> None:
    """``r_{n+1}^null / r_n^null → exp(-√2 π)`` as ``n → ∞``."""
    ell = 1.0
    target = math.exp(-math.sqrt(2.0) * math.pi)
    ratio = channel_null_radius(ell, 20) / channel_null_radius(ell, 19)
    assert_rel_close(ratio, target, rel_tol=1e-6)


def test_force_reverses_across_outer_null_barrier() -> None:
    """Charge-channel force sign flips across ``r_0^null`` with ``κ(β)``."""
    ell = 1.0e-15
    k_pair = -1.0  # opposite charges: Newtonian attraction when κ > 0
    r0 = channel_null_radius(ell, 0)
    f_outer = channel_force(k_pair, ell, r0 * 1.2)
    f_inner = channel_force(k_pair, ell, r0 * 0.8)
    # Outer positive-time well: κ > 0 ⇒ F = κ k_pair/r² < 0 (attraction).
    assert f_outer < 0.0
    assert f_inner > 0.0
    # κ itself changes sign across π/2, which sits at r_0^null.
    assert float(kappa(1.0)) > 0.0
    assert float(kappa(math.pi / 2.0 + 0.2)) < 0.0


def test_eq_radius_lies_inside_null_radius() -> None:
    ell = 1.0
    assert channel_eq_radius(ell, 0) < channel_null_radius(ell, 0)
    assert channel_eq_radius(ell, 1) < channel_null_radius(ell, 1)
