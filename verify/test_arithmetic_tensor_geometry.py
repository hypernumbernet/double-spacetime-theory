"""Comprehensive verification suite for ``papers/dst-arithmetic-tensor-geometry.tex``.

All checks are dimensionless except the Planck-to-proton mass ratio test, which
loads SI constants from ``data/codata2018.toml`` via ``calc.constants.load_codata``.
"""

from __future__ import annotations

from itertools import combinations
from math import cos, gcd, pi, sin, sqrt

import numpy as np
import pytest
import sympy as sp
from sympy.polys.galoistools import gf_factor

from calc.constants import load_codata
from verify.tolerances import assert_abs_close, assert_rel_close


def _dft_matrix(n: int) -> np.ndarray:
    j = np.arange(n)
    return np.exp(-2j * pi * np.outer(j, j) / n) / sqrt(n)


def _weyl_matrix(n: int, r: int, s: int) -> np.ndarray:
    zeta = np.exp(2j * pi / n)
    m = np.zeros((n, n), dtype=complex)
    for j in range(n):
        m[j, (j - s) % n] = zeta ** (-r * j)
    return m


def _su2_rotor(theta: float, n1: float, n2: float, n3: float) -> np.ndarray:
    c = cos(theta / 2.0)
    s = sin(theta / 2.0)
    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
    sz = np.array([[1, 0], [0, -1]], dtype=complex)
    return c * np.eye(2, dtype=complex) - 1j * s * (n1 * sx + n2 * sy + n3 * sz)


def _light_cone_filter(u: np.ndarray) -> np.ndarray:
    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
    sz = np.array([[1, 0], [0, -1]], dtype=complex)
    m0 = float(np.real(np.vdot(u, u)))
    r = np.array(
        [
            float(np.real(np.vdot(u, sx @ u))),
            float(np.real(np.vdot(u, sy @ u))),
            float(np.real(np.vdot(u, sz @ u))),
        ]
    )
    return np.array([m0, r[0], r[1], r[2]])


def test_plancherel_bloch_and_wintner() -> None:
    """Section 2: positive definiteness, 1- and 3-axis Plancherel, Bloch identity, Wintner."""
    rng = np.random.default_rng(20261225)
    for n in (3, 5, 6):
        f = rng.normal(size=n) + 1j * rng.normal(size=n)
        f_hat = np.fft.fft(f)
        assert_rel_close(np.sum(np.abs(f_hat) ** 2), n * np.sum(np.abs(f) ** 2))

        f3 = rng.normal(size=(n, n, n)) + 1j * rng.normal(size=(n, n, n))
        f3_hat = np.fft.fftn(f3)
        assert_rel_close(np.sum(np.abs(f3_hat) ** 2), (n**3) * np.sum(np.abs(f3) ** 2))

        # Wintner trace obstruction on M_n(C) and M_{2 n^3}(C)
        for dim in (n, 2 * n**3):
            a = rng.normal(size=(dim, dim)) + 1j * rng.normal(size=(dim, dim))
            b = rng.normal(size=(dim, dim)) + 1j * rng.normal(size=(dim, dim))
            assert_abs_close(abs(np.trace(a @ b - b @ a)), 0.0, abs_tol=1e-10)
            assert abs(np.trace(1j * np.eye(dim))) == pytest.approx(dim)

    # Bloch identity ||r(u)||^2 = ||u||^4 and nullness Q(m(u)) = 0
    for _ in range(10):
        u = rng.normal(size=2) + 1j * rng.normal(size=2)
        m = _light_cone_filter(u)
        norm_sq = float(np.real(np.vdot(u, u)))
        assert_rel_close(m[0], norm_sq)
        assert_rel_close(m[1] ** 2 + m[2] ** 2 + m[3] ** 2, norm_sq**2)
        assert_abs_close(-(m[0] ** 2) + m[1] ** 2 + m[2] ** 2 + m[3] ** 2, 0.0, abs_tol=1e-11)


def test_cyclic_convolution_fourier_crt_and_restriction() -> None:
    """Section 3: unitary Fourier diagonalization, 3-axis lift, CRT factorization, restriction."""
    for n in (2, 3, 4, 5, 6):
        t_cyc = np.zeros((n, n, n), dtype=complex)
        for a in range(n):
            for b in range(n):
                t_cyc[a, b, (a + b) % n] = 1.0
        f_mat = _dft_matrix(n)
        diag = np.einsum("ia,jb,kc,abc->ijk", f_mat, f_mat, f_mat.conj().T, t_cyc, optimize=True)
        expected = np.zeros((n, n, n), dtype=complex)
        for k in range(n):
            expected[k, k, k] = sqrt(n)
        assert_abs_close(float(np.max(np.abs(diag - expected))), 0.0, abs_tol=1e-12)

    # 3-axis Fourier diagonalization for N = 2, 3 (weight N^{3/2})
    for n in (2, 3):
        f_mat = _dft_matrix(n)
        f3 = np.kron(np.kron(f_mat, f_mat), f_mat)
        dim = n**3
        t3 = np.zeros((dim, dim, dim), dtype=complex)
        for a in range(dim):
            a0, a1, a2 = a // (n * n), (a // n) % n, a % n
            for b in range(dim):
                b0, b1, b2 = b // (n * n), (b // n) % n, b % n
                c = ((a0 + b0) % n) * (n * n) + ((a1 + b1) % n) * n + ((a2 + b2) % n)
                t3[a, b, c] = 1.0
        diag3 = np.einsum("ia,jb,kc,abc->ijk", f3, f3, f3.conj().T, t3, optimize=True)
        expected3 = np.zeros((dim, dim, dim), dtype=complex)
        for k in range(dim):
            expected3[k, k, k] = n**1.5
        assert_abs_close(float(np.max(np.abs(diag3 - expected3))), 0.0, abs_tol=1e-11)

    # CRT structure-tensor factorization for coprime (m, n)
    for m, n in ((2, 3), (3, 4), (3, 5)):
        assert gcd(m, n) == 1
        mn = m * n
        for a in range(mn):
            for b in range(mn):
                for c in range(mn):
                    lhs = int(c == (a + b) % mn)
                    rhs = int(c % m == (a + b) % m) * int(c % n == (a + b) % n)
                    assert lhs == rhs

    # Monotone tensor restriction T_{Z/NZ} <= T_{Z/(rN)Z} via a -> r*a
    for n in (3, 4, 5):
        for r in (2, 3, 4):
            rn = r * n
            for a in range(n):
                for b in range(n):
                    for c in range(n):
                        assert ((r * c) % rn == (r * a + r * b) % rn) == (c == (a + b) % n)


def test_cyclotomic_splitting_and_winograd_bounds() -> None:
    """Section 3.2: cyclotomic splitting over Q and F_q, Winograd rank bounds, Karatsuba check."""
    x = sp.Symbol("x")
    for n in range(1, 17):
        facs = sp.factor_list(x**n - 1)[1]
        divs = sp.divisors(n)
        assert len(facs) == len(divs)
        assert sum(int(sp.totient(d)) for d in divs) == n
        global_lb = 2 * n - len(divs)
        if n >= 3:
            assert global_lb > n
        for d in divs:
            if d >= 3:
                assert 2 * int(sp.totient(d)) - 1 > int(sp.totient(d))

    # Explicit rank-3 bilinear multiplication of Q(zeta_3) = Q[x]/(x^2 + x + 1) (attaining 2*2-1=3)
    a0, a1, b0, b1 = sp.symbols("a0 a1 b0 b1", real=True)
    m1 = a0 * b0
    m2 = a1 * b1
    m3 = (a0 + a1) * (b0 + b1)
    c0 = sp.expand(m1 - m2)
    c1 = sp.expand(m3 - m1 - 2 * m2)
    poly_prod = sp.rem(sp.expand((a0 + a1 * x) * (b0 + b1 * x)), x**2 + x + 1, x)
    assert sp.expand(poly_prod - (c0 + c1 * x)) == 0

    # Splitting over finite fields F_q with gcd(q, N) = 1: count = sum_{d | N} phi(d) / ord_d(q)
    for q in (2, 3, 5, 7, 11):
        for n in (3, 4, 5, 6, 7, 8, 9, 12):
            if gcd(q, n) != 1:
                continue
            poly_coeffs = [sp.ZZ(1)] + [sp.ZZ(0)] * (n - 1) + [sp.ZZ(q - 1)]
            _, facs_q = gf_factor(poly_coeffs, q, sp.ZZ)
            t_q = sum(
                1 if d == 1 else int(sp.totient(d)) // int(sp.n_order(q, d))
                for d in sp.divisors(n)
            )
            assert len(facs_q) == t_q
            if q % n == 1:
                assert t_q == n
            else:
                assert 2 * n - t_q > n


def test_weyl_algebra_isomorphism_and_crt() -> None:
    """Section 4.1: Weyl exact order, HS basis, T_{Weyl,N} -> <N,N,N>, and CRT Weyl splitting."""
    for n in (2, 3, 4, 5):
        zeta = np.exp(2j * pi / n)
        s1 = _weyl_matrix(n, 0, 1)
        m1 = _weyl_matrix(n, 1, 0)
        # Exact order N
        assert_abs_close(
            float(np.max(np.abs(np.linalg.matrix_power(s1, n) - np.eye(n)))), 0.0, abs_tol=1e-12
        )
        assert_abs_close(
            float(np.max(np.abs(np.linalg.matrix_power(m1, n) - np.eye(n)))), 0.0, abs_tol=1e-12
        )
        for k in range(1, n):
            assert np.max(np.abs(np.linalg.matrix_power(s1, k) - np.eye(n))) > 0.1
            assert np.max(np.abs(np.linalg.matrix_power(m1, k) - np.eye(n))) > 0.1

        # Weyl relation, cocycle, and HS orthonormality
        w = {(r, s): _weyl_matrix(n, r, s) for r in range(n) for s in range(n)}
        for r1 in range(n):
            for s1_idx in range(n):
                for r2 in range(n):
                    for s2_idx in range(n):
                        hs = np.trace(w[(r1, s1_idx)].conj().T @ w[(r2, s2_idx)]) / n
                        target = 1.0 if (r1, s1_idx) == (r2, s2_idx) else 0.0
                        assert_abs_close(abs(hs - target), 0.0, abs_tol=1e-12)
                        prod = w[(r1, s1_idx)] @ w[(r2, s2_idx)]
                        expected_prod = (zeta ** (s1_idx * r2)) * w[((r1 + r2) % n, (s1_idx + s2_idx) % n)]
                        assert_abs_close(float(np.max(np.abs(prod - expected_prod))), 0.0, abs_tol=1e-12)

        # Explicit change-of-basis tensor isomorphism T_{Weyl, N} -> <N, N, N>
        u_mat = np.zeros((n * n, n * n), dtype=complex)
        for r in range(n):
            for s in range(n):
                for a in range(n):
                    for b in range(n):
                        u_mat[a * n + b, r * n + s] = w[(r, s)][a, b]
        u_inv = u_mat.conj().T / n
        assert_abs_close(float(np.max(np.abs(u_inv @ u_mat - np.eye(n * n)))), 0.0, abs_tol=1e-12)

        t_weyl = np.zeros((n * n, n * n, n * n), dtype=complex)
        for r1 in range(n):
            for s1_idx in range(n):
                for r2 in range(n):
                    for s2_idx in range(n):
                        r3, s3 = (r1 + r2) % n, (s1_idx + s2_idx) % n
                        t_weyl[r1 * n + s1_idx, r2 * n + s2_idx, r3 * n + s3] = zeta ** (s1_idx * r2)

        mm = np.einsum("ip,jq,kr,pqr->ijk", u_inv.T, u_inv.T, u_mat, t_weyl, optimize=True)
        mm_expected = np.zeros((n * n, n * n, n * n), dtype=complex)
        for a in range(n):
            for b in range(n):
                for c in range(n):
                    mm_expected[a * n + b, b * n + c, a * n + c] = 1.0
        assert_abs_close(float(np.max(np.abs(mm - mm_expected))), 0.0, abs_tol=1e-12)

    # CRT Weyl factorization for N = m * n with gcd(m, n) = 1
    for m, n in ((2, 3), (3, 5)):
        mn = m * n
        u_mod = pow(n, -1, m)
        v_mod = pow(m, -1, n)
        for r in range(mn):
            for s in range(mn):
                w_mn = _weyl_matrix(mn, r, s)
                w_m = _weyl_matrix(m, (u_mod * r) % m, s % m)
                w_n = _weyl_matrix(n, (v_mod * r) % n, s % n)
                for j in range(mn):
                    for k in range(mn):
                        assert_abs_close(
                            abs(w_mn[j, k] - w_m[j % m, k % m] * w_n[j % n, k % n]),
                            0.0,
                            abs_tol=1e-12,
                        )


def test_dirichlet_picket_fence_chebotarev_and_tao() -> None:
    """Section 4.2: Dirichlet kernel, picket-fence equality (coprime & prime-power), Chebotarev, Tao."""
    # Dirichlet kernel bound and lattice sign (-1)^{m(N+1)}
    thetas = np.linspace(-4 * pi, 4 * pi, 401)
    for n in (3, 4, 5, 6, 7):
        k_idx = np.arange(n) - (n - 1) / 2.0
        vals = np.mean(np.exp(1j * np.outer(thetas, k_idx)), axis=1)
        assert np.max(np.abs(np.imag(vals))) < 1e-12
        assert np.max(np.abs(np.real(vals))) <= 1.0 + 1e-12
        for m in range(5):
            val_lat = np.mean(np.exp(1j * 2 * pi * m * k_idx))
            assert_abs_close(abs(val_lat - (-1) ** (m * (n + 1))), 0.0, abs_tol=1e-12)

    # Picket-fence equality A = N/d, B = d, AB = N for both coprime (6, 2) and non-coprime (9, 3), (8, 4)
    for n, d in ((6, 2), (6, 3), (9, 3), (8, 2), (8, 4), (12, 4), (12, 6)):
        psi = np.array([1.0 if j % d == 0 else 0.0 for j in range(n)], dtype=complex)
        psi_hat = np.fft.fft(psi)
        a_cnt = int(np.sum(np.abs(psi) > 1e-10))
        b_cnt = int(np.sum(np.abs(psi_hat) > 1e-10))
        assert (a_cnt, b_cnt, a_cnt * b_cnt) == (n // d, d, n)

    # Exhaustive Chebotarev minor nonvanishing for primes p = 2, 3, 5, 7
    for p in (2, 3, 5, 7):
        j = np.arange(p)
        f_unnorm = np.exp(-2j * pi * np.outer(j, j) / p)
        for m in range(1, p + 1):
            for rows in combinations(range(p), m):
                for cols in combinations(range(p), m):
                    assert abs(np.linalg.det(f_unnorm[np.ix_(rows, cols)])) > 1e-9

    # Tao's additive bound A + B >= p + 1 and exact attainment A + B = p + 1 for every 1 <= A <= p
    for p in (3, 5, 7, 11):
        f_mat = _dft_matrix(p)
        for a_cnt in range(1, p + 1):
            # Choose first a_cnt sites and force a_cnt - 1 zeros in frequency space (so B = p + 1 - a_cnt)
            b_zeros = a_cnt - 1
            if b_zeros == 0:
                v_small = np.array([1.0], dtype=complex)
            else:
                sub = f_mat[:b_zeros, :a_cnt]
                _, _, vh = np.linalg.svd(sub, full_matrices=True)
                v_small = vh[-1].conj()
            psi = np.zeros(p, dtype=complex)
            psi[:a_cnt] = v_small
            psi_hat = f_mat @ psi
            supp_a = int(np.sum(np.abs(psi) > 1e-9))
            supp_b = int(np.sum(np.abs(psi_hat) > 1e-9))
            assert supp_a + supp_b >= p + 1
            assert supp_a == a_cnt
            assert supp_b == p + 1 - a_cnt


def test_elliptic_universal_eight_divisibility_and_weil_coboundary() -> None:
    """Section 5.1: circle/hyperbola, universal 8 | M_p, 4-torsion dichotomy, Weil -> Weyl."""
    primes = [p for p in range(3, 102) if sp.isprime(p)]
    for p in primes:
        # Hyperbola always p - 1; circle p + 1 iff p == 3 (mod 4) else p - 1
        hyp = sum(1 for x in range(p) for y in range(p) if (x * x - y * y) % p == 1)
        cir = sum(1 for x in range(p) for y in range(p) if (x * x + y * y) % p == 1)
        assert hyp == p - 1
        assert cir == (p + 1 if p % 4 == 3 else p - 1)

        for g in range(2, p - 1):
            cnt = 1
            for t in range(p):
                rhs = (t * (t - g) * (g * t - 1)) % p
                if rhs == 0:
                    cnt += 1
                elif pow(rhs, (p - 1) // 2, p) == 1:
                    cnt += 2
            assert cnt % 8 == 0
            assert abs(cnt - (p + 1)) <= 2 * sqrt(p)
            g2 = (g * g) % p
            sq1 = pow((1 - g2) % p, (p - 1) // 2, p) == 1
            sq2 = pow((g2 - 1) % p, (p - 1) // 2, p) == 1
            if p % 4 == 3:
                assert sq1 != sq2
            else:
                assert sq1 == sq2
                if sq1:
                    assert cnt % 16 == 0

    # Weil-to-Weyl exact coboundary isomorphism for odd m = 3, 5, 7
    for m in (3, 5, 7):
        h = (m + 1) // 2
        zeta = np.exp(2j * pi / m)
        t_weyl = np.zeros((m * m, m * m, m * m), dtype=complex)
        t_weil = np.zeros((m * m, m * m, m * m), dtype=complex)
        for r1 in range(m):
            for s1 in range(m):
                for r2 in range(m):
                    for s2 in range(m):
                        r3, s3 = (r1 + r2) % m, (s1 + s2) % m
                        t_weyl[r1 * m + s1, r2 * m + s2, r3 * m + s3] = zeta ** (s1 * r2)
                        t_weil[r1 * m + s1, r2 * m + s2, r3 * m + s3] = zeta ** (
                            h * (s1 * r2 - r1 * s2)
                        )
        diag_cob = np.diag([zeta ** (h * r * s) for r in range(m) for s in range(m)])
        diag_inv = np.diag([zeta ** (-h * r * s) for r in range(m) for s in range(m)])
        transformed = np.einsum(
            "ip,jq,kr,pqr->ijk", diag_cob, diag_cob, diag_inv, t_weyl, optimize=True
        )
        assert_abs_close(float(np.max(np.abs(transformed - t_weil))), 0.0, abs_tol=1e-12)


def test_spinor_steps_light_cone_and_interferometer() -> None:
    """Section 6: two-axis spinor probabilities, commutator, Planck/proton scale, m(u), M_{-1}."""
    e_up = np.array([1.0, 0.0], dtype=complex)
    sz = np.array([[1, 0], [0, -1]], dtype=complex)
    for n in (3, 4, 5, 7, 13, 100):
        theta = 2 * pi / n
        rx = _su2_rotor(theta, 1.0, 0.0, 0.0)
        ry = _su2_rotor(theta, 0.0, 1.0, 0.0)
        p1 = 1.0 - abs(np.vdot(e_up, rx @ e_up)) ** 2
        p2 = 1.0 - abs(np.vdot(e_up, (rx @ rx) @ e_up)) ** 2
        pxy = 1.0 - abs(np.vdot(e_up, (ry @ rx) @ e_up)) ** 2
        pyx = 1.0 - abs(np.vdot(e_up, (rx @ ry) @ e_up)) ** 2
        assert_abs_close(p1, sin(pi / n) ** 2, abs_tol=1e-13)
        assert_abs_close(p2, sin(2 * pi / n) ** 2, abs_tol=1e-13)
        assert_abs_close(pxy, 0.5 * p2, abs_tol=1e-13)
        assert_abs_close(pyx, 0.5 * p2, abs_tol=1e-13)
        assert pxy < 2 * p1
        assert_abs_close(
            float(np.max(np.abs((rx @ ry - ry @ rx) - (-2j * sin(pi / n) ** 2 * sz)))),
            0.0,
            abs_tol=1e-13,
        )

    # Planck-to-proton mass ratio scale (SI constants from CODATA 2018)
    codata = load_codata()
    m_planck = sqrt(codata.hbar * codata.c_light / codata.G)
    ratio = m_planck / codata.mp
    assert 1.2e19 < ratio < 1.4e19
    assert (pi / 1e19) ** 2 < 1e-37
    assert (pi / ratio) ** 2 < 1e-37

    # Future light-cone parallelogram law, interference, and timelike rest current J(u, iu)
    rng = np.random.default_rng(42)
    u = rng.normal(size=2) + 1j * rng.normal(size=2)
    v = rng.normal(size=2) + 1j * rng.normal(size=2)
    assert_abs_close(
        _light_cone_filter(u + v) + _light_cone_filter(u - v),
        2 * (_light_cone_filter(u) + _light_cone_filter(v)),
        abs_tol=1e-12,
    )
    m_u = _light_cone_filter(u)
    m_iu = _light_cone_filter(1j * u)
    # Rest current J(u, iu) = (m(u)_0 + m(iu)_0, m(u)_r - m(iu)_r) = (2||u||^2, 0, 0, 0)
    j_rest = np.array([m_u[0] + m_iu[0], *(m_u[1:] - m_iu[1:])])
    assert_abs_close(j_rest, np.array([2 * m_u[0], 0.0, 0.0, 0.0]), abs_tol=1e-12)
    q_j = -(j_rest[0] ** 2) + float(np.sum(j_rest[1:] ** 2))
    assert_rel_close(q_j, -4.0 * m_u[0] ** 2)
    assert q_j < 0.0

    # Interferometer clock observable M_{-1} has diagonal real part cos(2 pi j / N)
    for n in (5, 6, 7, 15):
        m_neg1 = _weyl_matrix(n, -1 % n, 0)
        for j in range(n):
            assert_abs_close(float(np.real(m_neg1[j, j])), cos(2 * pi * j / n), abs_tol=1e-13)
