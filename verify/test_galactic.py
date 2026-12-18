"""Galactic rotation checks: ``x coth x``, the acceleration cap, and the chord moment.

Lean: ``Gravity/Galactic.lean``, ``Gravity/GalacticInstability.lean``.
Paper: ``papers/dst-galactic-rotation.tex``.

The RAR comparison functions ``ν_MLS``, ``ν_simp``, and ``ν_std`` are empirical
or MOND interpolations. They are not DST derivations. ``a_gal`` is the galactic
acceleration scale from ``data/cosmology.toml``, not the Bohr radius.
"""

from __future__ import annotations

import math

from calc.constants import load_cosmology
from calc.galactic import (
    anomalous_acceleration,
    chord_angle_sq,
    chord_radial,
    dual_coth,
    dual_enhancement,
    epicyclic_ratio,
    nu_dst,
    nu_mls,
    nu_simp,
    nu_std,
    radial_image_sine,
)
from verify.tolerances import assert_abs_close, assert_rel_close


def test_transition_enhancement_at_unit_x_sits_between_1_31_and_1_32() -> None:
    """At ``g_N = a_gal`` (``x = 1``), ``1.31 < coth 1 < 1.32``.

    Lean: ``enhancement_at_a0_bounds``. Paper value ``coth 1 ≈ 1.31304``.
    """
    written = math.cosh(1.0) / math.sinh(1.0)
    enhancement = float(dual_enhancement(1.0))
    assert_rel_close(enhancement, written)
    assert 1.31 < enhancement < 1.32
    assert_abs_close(enhancement, 1.31304, abs_tol=5e-6)


def test_rotation_curve_is_flat_past_three_patch_radii() -> None:
    """For ``x ≥ 3``, ``1 < coth x < 1.005`` and ``√(coth x) < 1.0025``.

    Lean: ``dualCoth_flat_past_three``. The curve approaches the BTFR
    asymptote from above, flat to better than 0.25% (dimensionless ``x = r/R``).
    """
    for x in (3.0, 5.0, 10.0):
        coth_x = float(dual_coth(x))
        assert 1.0 < coth_x < 1.005
        assert math.sqrt(coth_x) < 1.0025


def test_anomalous_acceleration_stays_below_a_gal_over_three() -> None:
    """``0 < x coth x - 1 < x²/3``, so ``0 < g - g_N < a_gal / 3``.

    ``g_N = a_gal / x²``. Accelerations are in m s⁻².
    """
    a_gal = load_cosmology().a_gal
    cap = a_gal / 3.0
    for x in (0.2, 1.0, 3.0, 5.0):
        excess_factor = float(dual_enhancement(x)) - 1.0
        assert 0.0 < excess_factor < x**2 / 3.0
        excess = anomalous_acceleration(a_gal, x)
        assert 0.0 < excess < cap


def test_epicyclic_ratio_stays_between_kepler_and_flat() -> None:
    """``1 < 2 - 2x/sinh(2x) < 2`` for ``x > 0``.

    Lean: ``dstEpicyclicRatio`` and ``dst_planar_rayleigh_stable``.
    """
    for x in (1e-3, 0.5, 1.0, 4.0):
        written = 2.0 - (2.0 * x) / math.sinh(2.0 * x)
        ratio = epicyclic_ratio(x)
        assert_rel_close(ratio, written)
        assert 1.0 < ratio < 2.0


def test_chord_radial_is_positive_and_below_two_thirds_chi_fourth() -> None:
    """``0 < h(χ) < (2/3) χ⁴`` for ``χ > 0``. Lean: ``chordRadial_bounds_and_mono``."""
    for chi in (0.2, 1.0, 2.0):
        written = chi * (chi - math.sin(chi) * math.cos(chi))
        factor = chord_radial(chi)
        assert_rel_close(factor, written)
        assert 0.0 < factor < (2.0 / 3.0) * chi**4


def test_chord_angle_peaks_at_120_degrees() -> None:
    """``((1 - cos α) sin α)² ≤ 27/16``, with equality at ``α = 2π/3``.

    Lean: ``chordAngle_max_at_120deg``.
    """
    peak = 2.0 * math.pi / 3.0
    assert_abs_close(chord_angle_sq(peak), 27.0 / 16.0)
    assert chord_angle_sq(1.0) < 27.0 / 16.0
    assert chord_angle_sq(math.pi) <= 27.0 / 16.0


def test_rar_transition_orders_standard_dst_mls_simple() -> None:
    """At ``y = 1``, ``ν_std < ν_DST < ν_MLS < ν_simp``.

    Printed row (four decimals): 1.2720, 1.3130, 1.5820, 1.6180.
    The full RAR table is not recomputed.
    """
    y = 1.0
    x = y**-0.5
    assert_rel_close(nu_dst(y), x * (math.cosh(x) / math.sinh(x)))
    assert_rel_close(nu_mls(y), 1.0 / (1.0 - math.exp(-math.sqrt(y))))
    assert_rel_close(nu_simp(y), 0.5 * (1.0 + math.sqrt(1.0 + 4.0 / y)))
    assert_rel_close(nu_std(y), math.sqrt(0.5 * (1.0 + math.sqrt(1.0 + 4.0 / y**2))))

    std, dst, mls, simp = nu_std(y), nu_dst(y), nu_mls(y), nu_simp(y)
    assert std < dst < mls < simp
    assert_abs_close(std, 1.2720, abs_tol=1e-4)
    assert_abs_close(dst, 1.3130, abs_tol=1e-4)
    assert_abs_close(mls, 1.5820, abs_tol=1e-4)
    assert_abs_close(simp, 1.6180, abs_tol=1e-4)


def test_usual_radius_images_hit_a_zero_at_the_antipode() -> None:
    """``sin(r / R) = 0`` at ``r = π R``. Lean: ``radial_image_antipode_singular``."""
    radius = 4.0
    assert_abs_close(radial_image_sine(math.pi * radius, radius), 0.0, abs_tol=1e-15)
