"""Dimensionless single-register CHSH scores, joint laws and Wigner weights."""

from itertools import combinations, product

import numpy as np
import pytest
from sympy import divisors, isprime

from calc.arithmetic_contextuality import (
    chsh_norm, cyclic_wigner, incompatibility, optimal_witness, reflections,
)
from calc.quantum_lattice import angle_image, has_null_site
from calc.weyl_channel import weyl
from verify.tolerances import ABS_TOL, assert_abs_close


def mixed(n):
    rng = np.random.default_rng(n)
    z = rng.normal(size=(n, 3)) + 1j * rng.normal(size=(n, 3))
    return z @ z.conj().T / np.linalg.norm(z)**2


def settings(n, d, e, f, g):
    return *reflections(n, d, e), *reflections(n, f, g)


def bell(a, b, c, d):
    return a @ (c + d) + b @ (c - d)


def test_all_divisor_pairs_and_compatible_quartets():
    # Independent FFT construction; select contexts by matrix commutation.
    for n in range(5, 61):
        if has_null_site(n):
            continue
        div = divisors(n)[1:]
        fft = np.fft.fft(np.eye(n), norm="ortho")
        pos = {d: np.diag(2 * (np.arange(n) % d == 0) - 1) for d in div}
        dual = {}
        for e in div:
            q = fft.conj().T @ pos[e] @ fft
            avg = sum(weyl(n, 0, j * n // e) for j in range(e)) / e
            assert_abs_close(abs(q - (2 * avg - np.eye(n))), 0)
            dual[e] = q.real
        compatible = set()
        for d, e in product(div, repeat=2):
            a, b = reflections(n, d, e)
            assert_abs_close(a, pos[d])
            assert_abs_close(b, dual[e])
            comm = pos[d] @ dual[e] - dual[e] @ pos[d]
            if np.max(abs(comm)) < ABS_TOL:
                compatible.add((d, e))
            assert ((d, e) in compatible) == (n % (d * e) == 0)
            assert_abs_close(np.linalg.norm(comm, 2) / 2, incompatibility(n, d, e))

        best = 2.
        for (d, e), (f, g) in combinations(product(div, repeat=2), 2):
            if (d, g) not in compatible or (f, e) not in compatible:
                continue
            h = bell(pos[d], dual[e], pos[f], dual[g])
            assert_abs_close(h, h.T)
            score = max(abs(np.linalg.eigvalsh(h)))
            assert_abs_close(score, chsh_norm(n, d, e, f, g))
            best = max(best, score)
        primes = [p for p in div if isprime(p)]
        if len(primes) == 1:
            assert_abs_close(best, 2)
            with pytest.raises(ValueError):
                optimal_witness(n)
        else:
            assert best > 2 + ABS_TOL
            labels, psi = optimal_witness(n)
            assert_abs_close(psi @ psi, 1)
            assert_abs_close(bell(*settings(n, *labels)) @ psi, best * psi)


@pytest.mark.parametrize("p,a", [(3, 2), (3, 3), (5, 2)])
def test_prime_power_gluing(p, a):
    n = p**a
    rho = mixed(n)
    pairs = [reflections(n, p**k, p**k) for k in range(1, a + 1)]
    tests = [x for x, _ in reversed(pairs)] + [y for _, y in pairs]
    # Drop the largest remaining P exponent before adding the next Q.
    laws = []
    for start in range(a + 1):
        for x, y in combinations(tests[start:start+a], 2):
            assert_abs_close(x @ y, y @ x)
        law = np.zeros((2,) * a)
        for bits in np.ndindex(law.shape):
            effect = np.eye(n)
            for k, bit in enumerate(bits):
                effect = effect @ ((np.eye(n) + (-1)**bit * tests[start+k]) / 2)
            law[bits] = np.trace(rho @ effect).real
        laws.append(law)
    joint = laws[0]
    for law in laws[1:]:
        overlap = law.sum(axis=-1, keepdims=True)
        cond = np.divide(law, overlap, out=np.full_like(law, .5), where=overlap > ABS_TOL)
        joint = joint[..., None] * cond
    assert joint.min() >= -ABS_TOL
    assert_abs_close(joint.sum(), 1)
    for start, law in enumerate(laws):
        outside = tuple(k for k in range(2*a) if not start <= k < start+a)
        assert_abs_close(joint.sum(axis=outside), law)


@pytest.mark.parametrize("n", [6, 15, 18, 45, 63, 90, 105])
def test_four_joint_measurements(n):
    labels, psi = optimal_witness(n)
    a, b, c, d = settings(n, *labels)
    laws = np.empty((2, 2, 2, 2))
    for i, x in enumerate((a, b)):
        for j, y in enumerate((c, d)):
            for u, v in product(range(2), repeat=2):
                post = (np.eye(n) + (-1)**u * x) @ psi / 2
                post = (np.eye(n) + (-1)**v * y) @ post / 2
                laws[i, j, u, v] = post @ post
    assert_abs_close(laws.sum(axis=(2, 3)), 1)
    assert_abs_close(laws[:, 0].sum(axis=-1), laws[:, 1].sum(axis=-1))
    assert_abs_close(laws[0].sum(axis=-2), laws[1].sum(axis=-2))
    corr = np.sum(laws * [[1, -1], [-1, 1]], axis=(2, 3))
    assert_abs_close(corr[0].sum() + corr[1, 0] - corr[1, 1], chsh_norm(n, *labels))
    if n == 6:
        assert_abs_close(corr, np.array([[1, 1], [np.sqrt(2), -np.sqrt(2)]]) / np.sqrt(3))


@pytest.mark.parametrize("n,r", [(6, 3), (6, 5), (15, 3), (15, 2)])
def test_transport_preserves_correlations(n, r):
    (d, e, f, g), psi = optimal_witness(n)
    j = np.eye(n*r)[:, [angle_image(n, n*r, k) for k in range(n)]]
    old = settings(n, d, e, f, g)
    new = settings(n*r, r*d, e, r*f, g)
    for x, y in zip(old, new):
        assert_abs_close(y @ j, j @ x)
    assert_abs_close(bell(*new) @ j, j @ bell(*old))
    if (n, r) == (6, 3):
        fixed = bell(*settings(18, 2, 2, 3, 3))
        assert_abs_close(max(abs(np.linalg.eigvalsh(fixed))), 2)
        assert_abs_close((j @ psi) @ fixed @ (j @ psi), psi @ bell(*old) @ psi / 2)
        assert_abs_close(bell(*settings(18, 2, 2, 9, 3)) @ j, j @ bell(*old))


@pytest.mark.parametrize("n", [9, 15, 21, 27, 45])
def test_wigner_marginals_and_negativity(n):
    rho = mixed(n)
    w = cyclic_wigner(rho)
    fft = np.fft.fft(np.eye(n), norm="ortho")
    assert_abs_close(abs(w.sum(axis=0) - np.diag(fft @ rho @ fft.conj().T)), 0)
    for d, e in product(divisors(n), repeat=2):
        if n % (d * e) == 0:
            a, b = reflections(n, d, e)
            prob = np.trace(rho @ (np.eye(n) + a) @ (np.eye(n) + b)) / 4
            assert_abs_close(abs(w[::d, ::e].sum() - prob), 0)
    if n in (9, 27):
        return
    (d, e, f, g), psi = optimal_witness(n)
    w = cyclic_wigner(np.outer(psi, psi))
    k = np.arange(n)
    a, b, c, h = [2 * (j % t == 0) - 1 for j, t in
                  [(k[:, None], d), (k, e), (k[:, None], f), (k, g)]]
    scores = a * (c + h) + b * (c - h)
    assert np.all(abs(scores) == 2)
    value = (w * scores).sum()
    assert_abs_close(value, chsh_norm(n, d, e, f, g))
    assert -w[w < 0].sum() + ABS_TOL >= (value - 2) / 4 > 0


def test_inadmissible_settings():
    with pytest.raises(ValueError):
        chsh_norm(6, 2, 2, 2, 3)
    with pytest.raises(ValueError):
        reflections(6, 4, 2)
    with pytest.raises(ValueError):
        cyclic_wigner(np.eye(6)/6)
