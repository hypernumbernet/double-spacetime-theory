"""Shared absolute and relative comparison helpers for ``verify/``.

NIST and CODATA comparisons should use :func:`assert_rel_close`.
Series coefficients and symbolic limits should use exact equality or
:func:`assert_abs_close`.
"""

from __future__ import annotations

import math
from collections.abc import Sequence

import numpy as np

REL_TOL = 1e-12
ABS_TOL = 1e-12

Number = float | np.ndarray | Sequence[float]


def assert_abs_close(
    actual: Number,
    expected: Number,
    *,
    abs_tol: float = ABS_TOL,
) -> None:
    """Fail unless ``|actual - expected| ≤ abs_tol`` elementwise."""
    if isinstance(actual, (int, float)) and isinstance(expected, (int, float)):
        if math.isfinite(actual) and math.isfinite(expected):
            if abs(actual - expected) <= abs_tol:
                return
            raise AssertionError(
                f"absolute mismatch: actual={actual!r} expected={expected!r} abs_tol={abs_tol}"
            )
    a = np.asarray(actual, dtype=float)
    e = np.asarray(expected, dtype=float)
    if not np.allclose(a, e, rtol=0.0, atol=abs_tol):
        raise AssertionError(
            f"absolute mismatch: actual={actual!r} expected={expected!r} abs_tol={abs_tol}"
        )


def assert_rel_close(
    actual: Number,
    expected: Number,
    *,
    rel_tol: float = REL_TOL,
    abs_tol: float = 0.0,
) -> None:
    """Fail unless the relative error is within ``rel_tol``.

    ``abs_tol`` is a floor for values near zero (NIST rows that can vanish).
    """
    if isinstance(actual, (int, float)) and isinstance(expected, (int, float)):
        if math.isfinite(actual) and math.isfinite(expected):
            if abs(actual - expected) <= abs_tol + rel_tol * abs(expected):
                return
            raise AssertionError(
                f"relative mismatch: actual={actual!r} expected={expected!r} "
                f"rel_tol={rel_tol} abs_tol={abs_tol}"
            )
    a = np.asarray(actual, dtype=float)
    e = np.asarray(expected, dtype=float)
    if not np.allclose(a, e, rtol=rel_tol, atol=abs_tol):
        raise AssertionError(
            f"relative mismatch: actual={actual!r} expected={expected!r} "
            f"rel_tol={rel_tol} abs_tol={abs_tol}"
        )
