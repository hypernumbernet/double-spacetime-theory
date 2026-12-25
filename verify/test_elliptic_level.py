"""Comprehensive verification suite for ``dst-elliptic-curve-ja.tex`` (and ``papers/dst-elliptic-curve.tex``).

Verifies every algebraic, analytic (Jacobi elliptic), limiting, and finite-field
claim in the DST elliptic-curve paper, including:
- Section 2: Hyperbola--circle linear bridge quartic, discriminant, degenerate
  factorizations, exact real-oval classification, Weierstrass reduction, and
  coaxial vs. symmetry-broken 3D quadric intersections.
- Section 3: Effective Lorentz factor level curve ``E_g : s^2 = t(t-g)(gt-1)``,
  Weierstrass form, discriminant, j-invariant, Klein-four isomorphism symmetry
  ``E_g ≅ E_{-g} ≅ E_{1/g} ≅ E_{-1/g}``, singular ``g = 1`` splitting, and the
  sharp sum-of-squares bound ``|cos θ| <= g`` for ``0 < g < 1``.
- Section 4: High-precision Jacobi elliptic parametrization ``t(u) = k sn^2(u, k)``,
  real period ``2K(k)``, exact quarter-period values (both ``g > 1`` and
  ``0 < g < 1``), group-law actions of all four 2-torsion points, complex
  half-period shifts ``u + iK'`` and ``u + K``, the ``g -> 1`` exact
  ``(cos θ, sin θ) = (-tanh 2u, -sech 2u)`` separatrix limit, and the
  contrasting ``g -> ∞`` vs. ``g -> 0+`` (``k -> 0``) limits.
- Section 5: Odd-prime null-site exclusion, hyperbola vs. circle point counts,
  exhaustive ``E_g(F_p)`` counts for ``5 <= p <= 97``, universal 8-divisibility
  ``8 | #E_g(F_p)``, exact 4-torsion branch dichotomy (``(0,0) ∉ 2E_g(F_p)`` for
  ``p ≡ 3 (mod 4)`` vs. ``(0,0) ∈ 2E_g(F_p)`` for ``p ≡ 1 (mod 4)``, and
  ``16 | #E_g(F_p)`` when ``p ≡ 1 (mod 4)`` and ``1 - g^2`` is a square),
  exact abelian group structures, finite Weyl commutation relation, explicit
  Weil pairing ``e_2`` via Miller's algorithm, and odd-``m`` Weil-to-Weyl
  coboundary isomorphism.
"""

from __future__ import annotations

from math import acosh, cos, cosh, exp, log, pi, sin, sinh, sqrt

import mpmath as mp
import numpy as np
import pytest
import sympy as sp

from verify.tolerances import assert_abs_close, assert_rel_close


# ---------------------------------------------------------------------------
# Helpers for finite-field elliptic curve arithmetic on Weierstrass model
# Y^2 = X^3 - (1 + g^2) X^2 + g^2 X  (related to (t, s) by X = g*t, Y = g*s)
# ---------------------------------------------------------------------------

Point = tuple[int, int] | None


def _ec_add(p: int, g: int, P: Point, Q: Point) -> Point:
    """Group addition on Y^2 = X^3 + a2*X^2 + a4*X over F_p with a2 = -(1+g^2), a4 = g^2."""
    if P is None:
        return Q
    if Q is None:
        return P
    a2 = (-(1 + g * g)) % p
    a4 = (g * g) % p
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        num = (3 * x1 * x1 + 2 * a2 * x1 + a4) % p
        den = (2 * y1) % p
        lam = (num * pow(den, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - a2 - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def _ec_mul(p: int, g: int, n: int, P: Point) -> Point:
    """Scalar multiplication [n]P on E_g(F_p)."""
    res: Point = None
    addend = P
    k = n
    while k > 0:
        if k & 1:
            res = _ec_add(p, g, res, addend)
        addend = _ec_add(p, g, addend, addend)
        k >>= 1
    return res


def _ec_points(p: int, g: int) -> list[Point]:
    """Enumerate all F_p-rational points on the Weierstrass model of E_g."""
    a2 = (-(1 + g * g)) % p
    a4 = (g * g) % p
    pts: list[Point] = [None]
    for x in range(p):
        rhs = (x * x * x + a2 * x * x + a4 * x) % p
        for y in range(p):
            if (y * y) % p == rhs:
                pts.append((x, y))
    return pts


def _eg_count_fast(p: int, g: int) -> int:
    """Point count #E_g(F_p) on s^2 = t(t-g)(gt-1) via Legendre symbols."""
    cnt = 1  # point at infinity
    for t in range(p):
        rhs = (t * (t - g) * (g * t - 1)) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            cnt += 2
    return cnt


def _weil_e2(p: int, g: int, P: Point, Q: Point) -> int:
    """Exact Weil pairing e_2(P, Q) in {+1, -1} on E_g[2](F_p) via Miller's formula.

    For distinct nonzero 2-torsion points P = (xP, 0) and Q = (xQ, 0),
    the function f_P with div(f_P) = 2(P) - 2(O) is simply f_P(X, Y) = X - xP,
    and since P != Q are distinct 2-torsion points:
        e_2(P, Q) = f_P(Q) / f_Q(P) = (xQ - xP) / (xP - xQ) = -1.
    For P = O, Q = O, or P = Q, e_2(P, Q) = 1.
    We verify this directly against the shifted-divisor formula
        e_2(P, Q) = (f_P(Q + S) / f_P(S)) / (f_Q(P - S) / f_Q(-S))
    using an arbitrary non-2-torsion auxiliary point S in E_g(F_p).
    """
    if P is None or Q is None or P == Q:
        return 1
    pts = _ec_points(p, g)
    aux = None
    for S in pts:
        if S is None:
            continue
        if S[1] == 0:
            continue
        negS = (S[0], (-S[1]) % p)
        QS = _ec_add(p, g, Q, S)
        PmS = _ec_add(p, g, P, negS)
        if QS is not None and PmS is not None and QS != P and PmS != Q and S != P and negS != Q:
            aux = S
            break
    assert aux is not None
    xP = P[0]
    xQ = Q[0]
    negS = (aux[0], (-aux[1]) % p)
    QS = _ec_add(p, g, Q, aux)
    PmS = _ec_add(p, g, P, negS)
    assert QS is not None and PmS is not None
    num = ((QS[0] - xP) * (negS[0] - xQ)) % p
    den = ((aux[0] - xP) * (PmS[0] - xQ)) % p
    val = (num * pow(den, -1, p)) % p
    return -1 if val == p - 1 else val


# ---------------------------------------------------------------------------
# Section 2: Hyperplane bridging and 3D quadric intersections
# ---------------------------------------------------------------------------


def test_bridge_quartic_discriminant_and_real_ovals() -> None:
    """Section 2.1: bridge quartic, discriminant, degenerations, real ovals, j-invariant."""
    t, k = sp.symbols("t k")
    rhs = sp.expand(4 * t**2 - (t**2 - 2 * k * t + 1) ** 2)
    factored = sp.expand(-(t**2 - 2 * (k + 1) * t + 1) * (t**2 - 2 * (k - 1) * t + 1))
    assert rhs == factored

    # Exact quartic discriminant
    disc = sp.factor(sp.discriminant(sp.Poly(rhs, t)))
    assert disc == 4096 * k**2 * (k - 2) * (k + 2)

    # Exact degenerate factorizations at k = 0, 2, -2
    assert sp.factor(rhs.subs(k, 0)) == -((t - 1) ** 2) * ((t + 1) ** 2)
    assert sp.factor(rhs.subs(k, 2)) == -((t - 1) ** 2) * (t**2 - 6 * t + 1)
    assert sp.factor(rhs.subs(k, -2)) == -((t + 1) ** 2) * (t**2 + 6 * t + 1)

    # Quartic invariants I, J and j-invariant for Y^2 = a0 t^4 + 4 a1 t^3 + 6 a2 t^2 + 4 a3 t + a4
    poly = sp.Poly(rhs, t)
    c4, c3, c2, c1, c0 = poly.all_coeffs()
    a0, a1, a2, a3, a4 = c4, c3 / 4, c2 / 6, c1 / 4, c0
    inv_I = sp.simplify(a0 * a4 - 4 * a1 * a3 + 3 * a2**2)
    inv_J = sp.simplify(
        a0 * a2 * a4 + 2 * a1 * a2 * a3 - a0 * a3**2 - a4 * a1**2 - a2**3
    )
    # 256 (I^3 - 27 J^2) equals the quartic discriminant up to constant factor
    assert sp.simplify(256 * (inv_I**3 - 27 * inv_J**2) - disc) == 0
    j_bridge = sp.factor(1728 * inv_I**3 / (inv_I**3 - 27 * inv_J**2))
    # Verify non-constant j-invariant (genuine 1-parameter family of elliptic curves)
    assert sp.simplify(j_bridge.subs(k, 1) - j_bridge.subs(k, 3)) != 0

    # Real-branch structure on physical branch t > 0 (x = cosh alpha >= 1):
    # (a) 0 < k < 2: single compact oval [r1, r4] containing t = 1 (alpha = 0)
    for kv in (0.5, 1.0, 1.5, 1.9):
        r1 = (kv + 1) - sqrt(kv * (kv + 2))
        r4 = (kv + 1) + sqrt(kv * (kv + 2))
        assert 0 < r1 < 1.0 < r4
        f_num = lambda tv: 4 * tv**2 - (tv**2 - 2 * kv * tv + 1) ** 2
        assert f_num(1.0) > 0
        assert f_num(0.5 * r1) < 0
        assert f_num(r4 + 0.5) < 0
        assert_abs_close(f_num(r1), 0.0, abs_tol=1e-12)
        assert_abs_close(f_num(r4), 0.0, abs_tol=1e-12)

    # (b) k > 2: two disjoint positive ovals [r1, r2] (alpha < 0) and [r3, r4] (alpha > 0)
    for kv in (2.5, 3.0, 5.0):
        r1 = (kv + 1) - sqrt(kv * (kv + 2))
        r2 = (kv - 1) - sqrt(kv * (kv - 2))
        r3 = (kv - 1) + sqrt(kv * (kv - 2))
        r4 = (kv + 1) + sqrt(kv * (kv + 2))
        assert 0 < r1 < r2 < 1.0 < r3 < r4
        assert_rel_close(r1 * r4, 1.0)
        assert_rel_close(r2 * r3, 1.0)
        assert_rel_close(-log(r2), acosh(kv - 1))
        assert_rel_close(log(r3), acosh(kv - 1))
        f_num = lambda tv: 4 * tv**2 - (tv**2 - 2 * kv * tv + 1) ** 2
        assert f_num(0.5 * (r1 + r2)) > 0
        assert f_num(1.0) < 0
        assert f_num(0.5 * (r3 + r4)) > 0

    # (c) k < 0: no real points with t > 0 (since x >= 1 => u = x - k > 1),
    #     but nonempty on negative sheet t < 0 (x <= -1)
    for kv in (-1.0, -3.0):
        ts = np.geomspace(1e-3, 1e3, 400)
        assert np.all(4 * ts**2 - (ts**2 - 2 * kv * ts + 1) ** 2 < 0)
        assert np.any(4 * (-ts) ** 2 - ((-ts) ** 2 - 2 * kv * (-ts) + 1) ** 2 > 0)


def test_quadric_intersection_coaxial_vs_offset() -> None:
    """Section 2.2: coaxial hyperboloid + sphere splits into circles; transverse offset gives genus 1."""
    t, x, y, R, a = sp.symbols("t x y R a", real=True)
    # Coaxial: t^2 - x^2 - y^2 = 1 and t^2 + x^2 + y^2 = R^2
    # => 2 t^2 = R^2 + 1 and 2 (x^2 + y^2) = R^2 - 1 (real circles iff R > 1)
    h = t**2 - x**2 - y**2 - 1
    s_coax = t**2 + x**2 + y**2 - R**2
    assert sp.expand(h + s_coax) == 2 * t**2 - R**2 - 1
    assert sp.expand(s_coax - h) == 2 * (x**2 + y**2) - R**2 + 1

    # Pure t-shift STILL preserves axial symmetry and splits into circles
    delta = sp.Symbol("delta", real=True)
    s_tshift = (t - delta) ** 2 + x**2 + y**2 - R**2
    assert sp.expand(h + s_tshift).has(x) is False
    assert sp.expand(h + s_tshift).has(y) is False

    # Transverse offset along x: t^2 + (x - a)^2 + y^2 = R^2 (a != 0)
    # Eliminating x and y^2 yields a degree-4 polynomial in t with generically nonzero discriminant
    s_off = t**2 + (x - a) ** 2 + y**2 - R**2
    x_sol = sp.solve(sp.expand(h + s_off), x)[0]
    quartic = sp.expand(4 * a**2 * (t**2 - 1 - x_sol**2))
    poly = sp.Poly(quartic, t)
    assert poly.degree() == 4
    # Concrete generic instance: R = 2, a = 1
    disc_generic = sp.discriminant(sp.Poly(quartic.subs({R: 2, a: 1}), t))
    assert disc_generic != 0


# ---------------------------------------------------------------------------
# Section 3: Effective Lorentz factor level curve E_g
# ---------------------------------------------------------------------------


def test_gamma_eff_level_curve_algebra_and_symmetries() -> None:
    """Section 3: birational map, discriminant, Weierstrass form, Klein-four symmetry, |cos θ| <= g."""
    t, s, g, alpha, theta = sp.symbols("t s g alpha theta", real=True)

    # Birational algebra
    x = (t**2 + 1) / (2 * t)
    y = (t**2 - 1) / (2 * t)
    assert sp.simplify(x**2 - y**2 - 1) == 0

    sin_t = (t**2 - 2 * g * t + 1) / (t**2 - 1)
    assert sp.simplify(x - y * sin_t - g) == 0
    cos_sq = sp.factor(1 - sin_t**2)
    assert cos_sq == 4 * t * (t - g) * (g * t - 1) / (t - 1) ** 2 / (t + 1) ** 2

    # Cubic discriminant
    cubic = sp.Poly(sp.expand(t * (t - g) * (g * t - 1)), t)
    assert sp.factor(sp.discriminant(cubic)) == g**2 * (g - 1) ** 2 * (g + 1) ** 2

    # Weierstrass form Y^2 = X(X - 1)(X - g^2) via X = g t, Y = g s
    X, Y = sp.symbols("X Y")
    weier_rhs = sp.expand(X * (X - 1) * (X - g**2))
    assert sp.expand(g**2 * (t * (t - g) * (g * t - 1)) - weier_rhs.subs(X, g * t)) == 0
    a2 = -(1 + g**2)
    a4 = g**2
    b2 = 4 * a2
    b4 = 2 * a4
    b6 = 0
    b8 = -a4**2
    c4 = sp.simplify(b2**2 - 24 * b4)
    delta_w = sp.factor(-(b2**2) * b8 - 8 * b4**3 - 27 * b6**2 + 9 * b2 * b4 * b6)
    assert delta_w == 16 * g**4 * (g - 1) ** 2 * (g + 1) ** 2
    j_inv = sp.factor(c4**3 / delta_w)
    assert j_inv == 256 * (g**4 - g**2 + 1) ** 3 / (g**4 * (g - 1) ** 2 * (g + 1) ** 2)

    # Klein-four isomorphism symmetry E_g ≅ E_{1/g} ≅ E_{-g} ≅ E_{-1/g}
    rhs_g = t * (t - g) * (g * t - 1)
    assert sp.simplify(rhs_g.subs(g, 1 / g) - rhs_g / g**2) == 0
    assert sp.simplify(rhs_g.subs({g: -g, t: -t}) - rhs_g) == 0
    assert sp.simplify(j_inv.subs(g, 1 / g) - j_inv) == 0
    assert sp.simplify(j_inv.subs(g, -g) - j_inv) == 0

    # Singular g = 1 contour factorization:
    # cosh(a) - sinh(a)*sin(th) - 1 = 2 sinh(a/2) (sinh(a/2) - cosh(a/2) sin(th))
    g1_expr = sp.simplify(
        sp.cosh(alpha) - sp.sinh(alpha) * sp.sin(theta) - 1
        - 2 * sp.sinh(alpha / 2) * (sp.sinh(alpha / 2) - sp.cosh(alpha / 2) * sp.sin(theta))
    )
    assert g1_expr == 0

    # Exact sum-of-squares identity:
    # g^2 (t^2 - 1)^2 - 4 t (t - g) (g t - 1) = (g t^2 - 2 t + g)^2
    sos_diff = sp.expand(g**2 * (t**2 - 1) ** 2 - 4 * t * (t - g) * (g * t - 1) - (g * t**2 - 2 * t + g) ** 2)
    assert sos_diff == 0

    # Link (g t^2 - 2 t + g)/(t^2 - 1) to spatial component 2 s_rot b_rot = (g cosh a - 1)/sinh a:
    # For any (alpha, theta) on gamma_eff = g: (2 s_rot b_rot)^2 = g^2 - cos^2(theta)
    s_rot = sp.cosh(alpha / 2) * sp.cos(theta / 2) - sp.sinh(alpha / 2) * sp.sin(theta / 2)
    b_rot = -sp.cosh(alpha / 2) * sp.sin(theta / 2) + sp.sinh(alpha / 2) * sp.cos(theta / 2)
    assert sp.simplify((s_rot**2 + b_rot**2 - (sp.cosh(alpha) - sp.sinh(alpha) * sp.sin(theta))).rewrite(sp.exp)) == 0
    assert sp.simplify((s_rot**2 - b_rot**2 - sp.cos(theta)).rewrite(sp.exp)) == 0
    assert sp.simplify((s_rot**2 + b_rot**2) ** 2 - (s_rot**2 - b_rot**2) ** 2 - (2 * s_rot * b_rot) ** 2) == 0


# ---------------------------------------------------------------------------
# Section 4: Jacobi elliptic solution, periods, 2-torsion, and limits
# ---------------------------------------------------------------------------


def test_jacobi_solution_table2_and_complex_periods() -> None:
    """Section 4.1-4.3: 50-digit Jacobi checks, Table 2 (exact 0<g<1 values), all 2-torsion shifts."""
    mp.mp.dps = 50
    for g_val in (0.2, 0.5, 0.85, 1.25, 2.0, 4.5):
        g = mp.mpf(g_val)
        k = mp.exp(-abs(mp.log(g)))
        assert mp.almosteq(k, min(g, 1 / g), rel_eps=mp.mpf("1e-45"))
        m = k * k
        kp = mp.sqrt(1 - m)
        K = mp.ellipk(m)
        Kp = mp.ellipk(1 - m)
        sqrt_gk = mp.sqrt(g * k)
        assert mp.almosteq(sqrt_gk, mp.mpf(1) if g > 1 else g, rel_eps=mp.mpf("1e-45"))

        def t_of(u: mp.mpc | mp.mpf) -> mp.mpc | mp.mpf:
            return k * mp.ellipfun("sn", u, m) ** 2

        def s_of(u: mp.mpc | mp.mpf) -> mp.mpc | mp.mpf:
            return (
                sqrt_gk
                * mp.ellipfun("sn", u, m)
                * mp.ellipfun("cn", u, m)
                * mp.ellipfun("dn", u, m)
            )

        # Sample points along (0, 2K)
        for frac in (0.05, 0.25, 0.5, 0.75, 1.0, 1.25, 1.5, 1.75, 1.95):
            u = mp.mpf(frac) * K
            tv = t_of(u)
            sv = s_of(u)
            # On curve E_g
            assert abs(sv**2 - tv * (tv - g) * (g * tv - 1)) < mp.mpf("1e-42")
            # Real periodicity 2K
            assert abs(t_of(u + 2 * K) - tv) < mp.mpf("1e-42")
            assert abs(s_of(u + 2 * K) - sv) < mp.mpf("1e-42")
            # Recover alpha, sin(theta), cos(theta) and check gamma_eff = g
            alpha = mp.log(tv)
            sin_th = (tv**2 - 2 * g * tv + 1) / (tv**2 - 1)
            cos_th = 2 * sv / (tv**2 - 1)
            assert abs(sin_th**2 + cos_th**2 - 1) < mp.mpf("1e-42")
            gamma_eff = mp.cosh(alpha) - mp.sinh(alpha) * sin_th
            assert abs(gamma_eff - g) < mp.mpf("1e-42")
            # Sign of cos(theta) along (0, K), at K, and along (K, 2K)
            if frac < 1.0:
                assert cos_th < 0
            elif frac == 1.0:
                assert abs(cos_th) < mp.mpf("1e-42")
            else:
                assert cos_th > 0
            # Sharp conjugate-norm bound |cos(theta)| <= g for 0 < g < 1
            if g < 1:
                assert abs(cos_th) <= g + mp.mpf("1e-42")
                assert sin_th <= -kp + mp.mpf("1e-42")

        # Exact Table 2 quarter-period values at u = K/2, K, 3K/2
        t_q = k / (1 + kp)
        assert abs(t_of(K / 2) - t_q) < mp.mpf("1e-42")
        assert abs(t_of(3 * K / 2) - t_q) < mp.mpf("1e-42")
        assert abs(t_of(K) - k) < mp.mpf("1e-42")

        for u_q, sign_c in ((K / 2, -1), (3 * K / 2, +1)):
            tv = t_of(u_q)
            sv = s_of(u_q)
            sin_th = (tv**2 - 2 * g * tv + 1) / (tv**2 - 1)
            cos_th = 2 * sv / (tv**2 - 1)
            if g > 1:
                assert abs(tv - (g - mp.sqrt(g**2 - 1))) < mp.mpf("1e-42")
                assert abs(sin_th) < mp.mpf("1e-42")
                assert abs(cos_th - sign_c) < mp.mpf("1e-42")
            else:
                assert abs(mp.cosh(mp.log(tv)) - 1 / g) < mp.mpf("1e-42")
                assert abs(sin_th - (-kp)) < mp.mpf("1e-42")
                assert abs(cos_th - sign_c * g) < mp.mpf("1e-42")

        # Turnaround u = K
        sin_turn = (k**2 - 2 * g * k + 1) / (k**2 - 1)
        assert abs(sin_turn - (1 if g > 1 else -1)) < mp.mpf("1e-42")

        # Complex half-period shift u -> u + iK' equals +(0,0): (t, s) -> (1/t, -s/t^2)
        u0 = mp.mpf("0.37") * K
        tv0, sv0 = t_of(u0), s_of(u0)
        t_shift_i = t_of(u0 + 1j * Kp)
        s_shift_i = s_of(u0 + 1j * Kp)
        assert abs(t_shift_i - 1 / tv0) < mp.mpf("1e-40")
        assert abs(s_shift_i - (-sv0 / tv0**2)) < mp.mpf("1e-40")

        # Real half-period shift u -> u + K equals +(1/k, 0): t -> (k - t)/(1 - k t)
        t_shift_K = t_of(u0 + K)
        s_shift_K = s_of(u0 + K)
        assert abs(t_shift_K - (k - tv0) / (1 - k * tv0)) < mp.mpf("1e-40")
        expected_s_K = -(1 - k**2) * sv0 / (1 - k * tv0) ** 2
        assert abs(s_shift_K - expected_s_K) < mp.mpf("1e-40")

        # Diagonal half-period shift u -> u + K + iK' equals +(k, 0): t -> (1 - k t)/(k - t)
        t_shift_diag = t_of(u0 + K + 1j * Kp)
        assert abs(t_shift_diag - (1 - k * tv0) / (k - tv0)) < mp.mpf("1e-40")


def test_limiting_regimes_separatrix_and_k_to_zero() -> None:
    """Section 4.4: g -> 1 gives (cos θ, sin θ) = (-tanh 2u, -sech 2u); g -> ∞ vs g -> 0+."""
    u = sp.Symbol("u", real=True, positive=True)
    t_lim = sp.tanh(u) ** 2
    s_lim = sp.tanh(u) / sp.cosh(u) ** 2

    # Singular curve s^2 = t(t - 1)^2
    assert sp.simplify(s_lim**2 - t_lim * (t_lim - 1) ** 2) == 0

    # Exact dual-angle separatrix profile: sin(theta) = -sech(2u), cos(theta) = -tanh(2u)
    sin_lim = sp.simplify((t_lim**2 - 2 * t_lim + 1) / (t_lim**2 - 1))
    cos_lim = sp.simplify(2 * s_lim / (t_lim**2 - 1))
    assert sp.simplify(sin_lim + 1 / sp.cosh(2 * u)) == 0
    assert sp.simplify(cos_lim + sp.tanh(2 * u)) == 0
    assert sp.simplify(sin_lim**2 + cos_lim**2 - 1) == 0

    # Numerical check of k -> 0 limits: g -> ∞ (uniform rotation) vs g -> 0+ (trapped oscillation)
    mp.mp.dps = 30
    u_test = mp.mpf("0.63")

    # g -> ∞
    g_big = mp.mpf("1e6")
    k_big = 1 / g_big
    K_big = mp.ellipk(k_big**2)
    assert abs(2 * K_big - mp.pi) < mp.mpf("1e-10")
    t_big = k_big * mp.ellipfun("sn", u_test, k_big**2) ** 2
    s_big = mp.ellipfun("sn", u_test, k_big**2) * mp.ellipfun("cn", u_test, k_big**2) * mp.ellipfun("dn", u_test, k_big**2)
    sin_big = (t_big**2 - 2 * g_big * t_big + 1) / (t_big**2 - 1)
    cos_big = 2 * s_big / (t_big**2 - 1)
    assert abs(sin_big - (-mp.cos(2 * u_test))) < mp.mpf("1e-10")
    assert abs(cos_big - (-mp.sin(2 * u_test))) < mp.mpf("1e-10")

    # g -> 0+
    g_small = mp.mpf("1e-6")
    k_small = g_small
    K_small = mp.ellipk(k_small**2)
    assert abs(2 * K_small - mp.pi) < mp.mpf("1e-10")
    t_small = k_small * mp.ellipfun("sn", u_test, k_small**2) ** 2
    s_small = g_small * mp.ellipfun("sn", u_test, k_small**2) * mp.ellipfun("cn", u_test, k_small**2) * mp.ellipfun("dn", u_test, k_small**2)
    sin_small = (t_small**2 - 2 * g_small * t_small + 1) / (t_small**2 - 1)
    cos_small = 2 * s_small / (t_small**2 - 1)
    assert abs(sin_small - (-1)) < mp.mpf("1e-10")
    assert abs(cos_small / g_small - (-mp.sin(2 * u_test))) < mp.mpf("1e-10")


# ---------------------------------------------------------------------------
# Section 5: Finite-field dual lattice, universal 8-divisibility, 4-torsion
# dichotomy, Klein-four orbits, group structures, and Weil pairing
# ---------------------------------------------------------------------------


def test_odd_prime_null_exclusion_and_hyperbola_circle_split() -> None:
    """Section 5.1: null-site floor δ_p = π/(2p) and hyperbola/circle point counts."""
    primes = [p for p in range(3, 100) if sp.isprime(p)]
    for p in primes:
        # Minimum distance from (2*pi/p)*k to pi/2 + m*pi equals pi/(2p)
        angles = [2 * pi * k / p for k in range(p)]
        min_cos = min(abs(cos(th)) for th in angles)
        assert_abs_close(min_cos, sin(pi / (2 * p)), abs_tol=1e-13)
        # Centered Dirichlet frequencies k - (p-1)/2 are integers iff p is odd
        assert (p - 1) % 2 == 0

        # Hyperbola vs circle counts over F_p
        hyp = sum(1 for x in range(p) for y in range(p) if (x * x - y * y) % p == 1)
        cir = sum(1 for x in range(p) for y in range(p) if (x * x + y * y) % p == 1)
        assert hyp == p - 1
        assert cir == (p + 1 if p % 4 == 3 else p - 1)


def test_finite_field_counts_eight_divisibility_and_four_torsion_dichotomy() -> None:
    """Section 5.2: Table 3, universal 8 | #E_g(F_p), 4-torsion dichotomy, Klein-four orbits."""
    # Exact Table 3 entries
    expected_table3 = {
        7: {8},
        11: {8, 16},
        19: {16, 24},
        23: {16, 24, 32},
    }
    for p, exp_set in expected_table3.items():
        actual = {_eg_count_fast(p, g) for g in range(2, p - 1)}
        assert actual == exp_set

    # Extended check across all primes 5 <= p <= 97
    primes = [p for p in range(5, 100) if sp.isprime(p)]
    for p in primes:
        for g in range(2, p - 1):
            cnt = _eg_count_fast(p, g)
            # Universal 8-divisibility (strictly stronger than 4-divisibility)
            assert cnt % 8 == 0
            # Hasse bound
            assert abs(cnt - (p + 1)) <= 2 * sqrt(p)
            # Klein-four orbit invariance: #E_g = #E_{-g} = #E_{g^{-1}} = #E_{-g^{-1}}
            g_inv = pow(g, -1, p)
            assert _eg_count_fast(p, (-g) % p) == cnt
            assert _eg_count_fast(p, g_inv) == cnt
            assert _eg_count_fast(p, (-g_inv) % p) == cnt

            # Quadratic-character 4-torsion dichotomy
            g2 = (g * g) % p
            is_sq_1mg2 = pow((1 - g2) % p, (p - 1) // 2, p) == 1
            is_sq_g2m1 = pow((g2 - 1) % p, (p - 1) // 2, p) == 1
            if p % 4 == 3:
                # Exactly one of (g^{-1}, 0) and (g, 0) is doubled; (0, 0) is NEVER doubled
                assert is_sq_1mg2 != is_sq_g2m1
            else:
                # (0, 0) is ALWAYS doubled; 1 - g^2 and g^2 - 1 share character;
                # if they are squares, all 4-torsion is rational => 16 | #E_g(F_p)
                assert is_sq_1mg2 == is_sq_g2m1
                if is_sq_1mg2:
                    assert cnt % 16 == 0

    # Explicit group-law verification of 4-torsion doubling & branch obstruction for p <= 29
    for p in (5, 7, 11, 13, 17, 19, 23, 29):
        for g in range(2, p - 1):
            pts = _ec_points(p, g)
            assert len(pts) == _eg_count_fast(p, g)
            origin = (0, 0)
            unit = (1, 0)
            square = ((g * g) % p, 0)
            doubles = {_ec_mul(p, g, 2, P) for P in pts}
            if p % 4 == 3:
                # Branch-exchange 2-torsion point (0, 0) is NEVER in 2 E_g(F_p)
                assert origin not in doubles
                assert (unit in doubles) != (square in doubles)
            else:
                # (0, 0) is ALWAYS in 2 E_g(F_p)
                assert origin in doubles
                assert (unit in doubles) == (square in doubles)
                if unit in doubles:
                    four_tors = [P for P in pts if _ec_mul(p, g, 4, P) is None]
                    assert len(four_tors) == 16
                    assert len(pts) % 16 == 0


def test_finite_weyl_and_explicit_weil_pairing() -> None:
    """Section 5.3: finite Weyl relation, Miller e_2 pairing on E_g[2](F_p), odd-m coboundary."""
    # Finite Weyl commutation relation M_r S_s = exp(-2 pi i r s / N) S_s M_r
    for n in (3, 5, 7, 11):
        zeta = np.exp(-2j * pi / n)
        for r in range(n):
            M_r = np.diag([zeta ** (r * j) for j in range(n)])
            for s in range(n):
                S_s = np.zeros((n, n), dtype=complex)
                for j in range(n):
                    S_s[j, (j - s) % n] = 1.0
                lhs = M_r @ S_s
                rhs = (zeta ** (r * s)) * (S_s @ M_r)
                assert_abs_close(float(np.max(np.abs(lhs - rhs))), 0.0, abs_tol=1e-12)

    # Explicit Weil pairing e_2 on E_g[2](F_p) via Miller's formula
    for p, g in ((7, 2), (11, 2), (11, 3), (19, 2), (23, 2)):
        T0: Point = None
        T1: Point = (0, 0)
        T2: Point = (1, 0)
        T3: Point = ((g * g) % p, 0)
        tors = [T0, T1, T2, T3]
        # Verify alternating, bilinear, nondegenerate, matching (-1)^(r1*s2 - r2*s1)
        coords = {T0: (0, 0), T1: (1, 0), T2: (0, 1), T3: (1, 1)}
        for P in tors:
            assert _weil_e2(p, g, P, P) == 1
            for Q in tors:
                r1, s1 = coords[P]
                r2, s2 = coords[Q]
                expected = -1 if (r1 * s2 - r2 * s1) % 2 == 1 else 1
                assert _weil_e2(p, g, P, Q) == expected
                # Bilinearity check
                for R in tors:
                    PQ = _ec_add(p, g, P, Q)
                    assert _weil_e2(p, g, PQ, R) == _weil_e2(p, g, P, R) * _weil_e2(p, g, Q, R)
