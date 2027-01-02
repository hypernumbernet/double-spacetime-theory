"""Shared 1D numerical root-finding, bounded minimization, and Gauss--Legendre quadrature.

Consolidates duplicate scalar solvers previously re-implemented across
``calc/thomson_scaling.py``, ``calc/supernova.py``, ``calc/rotating_torsion_star.py``,
``calc/finite_layer_torsion_star.py``, ``calc/high_pressure_metallization.py``,
``calc/atomic_observables.py``, and ``verify/signed_channel.py``.
"""

from __future__ import annotations

import math
from collections.abc import Callable
from functools import lru_cache

import numpy as np

_GOLDEN_RATIO: float = (math.sqrt(5.0) - 1.0) / 2.0


def brent_root(
    func: Callable[[float], float],
    lo: float,
    hi: float,
    tol: float = 1e-13,
    max_iter: int = 200,
) -> float:
    """Find a root of a continuous function ``func`` on a sign-changing bracket ``[lo, hi]``.

    Uses Brent's method (inverse quadratic interpolation / secant with guaranteed
    bisection fallback), converging in ~6--12 evaluations instead of ~50--80 for
    plain bisection while preserving full machine precision.
    """
    fa = func(lo)
    if fa == 0.0:
        return lo
    fb = func(hi)
    if fb == 0.0:
        return hi
    if fa * fb > 0.0:
        raise ValueError(f"Root not bracketed on [{lo}, {hi}]: f(lo)={fa}, f(hi)={fb}")

    a, b = lo, hi
    c, fc = a, fa
    d = e = b - a
    for _ in range(max_iter):
        if fb * fc > 0.0:
            c, fc = a, fa
            d = e = b - a
        if abs(fc) < abs(fb):
            a, b, c = b, c, b
            fa, fb, fc = fb, fc, fb
        tol1 = 2e-15 * abs(b) + 0.5 * tol
        xm = 0.5 * (c - b)
        if abs(xm) <= tol1 or fb == 0.0:
            return b
        if abs(e) >= tol1 and abs(fa) > abs(fb):
            s = fb / fa
            if a == c:
                p = 2.0 * xm * s
                q = 1.0 - s
            else:
                q = fa / fc
                r = fb / fc
                p = s * (2.0 * xm * q * (q - r) - (b - a) * (r - 1.0))
                q = (q - 1.0) * (r - 1.0) * (s - 1.0)
            if p > 0.0:
                q = -q
            p = abs(p)
            if 2.0 * p < min(3.0 * xm * q - abs(tol1 * q), abs(e * q)):
                e = d
                d = p / q
            else:
                d = xm
                e = d
        else:
            d = xm
            e = d
        a, fa = b, fb
        b += d if abs(d) > tol1 else math.copysign(tol1, xm)
        fb = func(b)
    return b


def golden_minimize(
    func: Callable[[float], float],
    lo: float,
    hi: float,
    *,
    tol: float = 1e-13,
    max_iter: int = 200,
) -> tuple[float, float]:
    """Minimize a unimodal function on ``[lo, hi]`` using Brent's parabolic-golden search.

    Combines parabolic interpolation with golden-section fallback, typically
    requiring 15--25 evaluations instead of 60--90 for pure golden-section search.
    Returns ``(x_min, f(x_min))``.
    """
    c_gold = 1.0 - _GOLDEN_RATIO  # (3 - sqrt(5)) / 2
    a, b = (lo, hi) if lo <= hi else (hi, lo)
    x = w = v = a + c_gold * (b - a)
    fx = fw = fv = func(x)
    d = 0.0
    e = 0.0

    for _ in range(max_iter):
        xm = 0.5 * (a + b)
        tol1 = 1e-11 * abs(x) + 0.5 * tol
        tol2 = 2.0 * tol1
        if abs(x - xm) <= tol2 - 0.5 * (b - a) or (b - a) <= tol:
            return x, fx

        use_golden = True
        if abs(e) > tol1:
            r = (x - w) * (fx - fv)
            q = (x - v) * (fx - fw)
            p = (x - v) * q - (x - w) * r
            q = 2.0 * (q - r)
            if q > 0.0:
                p = -p
            q = abs(q)
            etemp = e
            e = d
            if abs(p) < abs(0.5 * q * etemp) and p > q * (a - x) and p < q * (b - x):
                d = p / q
                u = x + d
                if (u - a) < tol2 or (b - u) < tol2:
                    d = tol1 if xm >= x else -tol1
                use_golden = False
        if use_golden:
            e = (b - x) if x < xm else (a - x)
            d = c_gold * e

        u = (x + d) if abs(d) >= tol1 else (x + (tol1 if d > 0.0 else -tol1))
        fu = func(u)
        if fu <= fx:
            if u < x:
                b = x
            else:
                a = x
            v, fv = w, fw
            w, fw = x, fx
            x, fx = u, fu
        else:
            if u < x:
                a = u
            else:
                b = u
            if fu <= fw or w == x:
                v, fv = w, fw
                w, fw = u, fu
            elif fu <= fv or v == x or v == w:
                v, fv = u, fu
    return x, fx


@lru_cache(maxsize=32)
def leggauss_cached(n: int) -> tuple[np.ndarray, np.ndarray]:
    """Cached Gauss--Legendre nodes and weights on ``[-1, 1]``."""
    nodes, weights = np.polynomial.legendre.leggauss(n)
    nodes.setflags(write=False)
    weights.setflags(write=False)
    return nodes, weights
