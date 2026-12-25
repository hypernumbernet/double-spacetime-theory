"""Dimensionless finite Weyl interferometry and calibration (WeylChannel.lean)."""

import numpy as np
import pytest

from calc.core import omega
from calc.quantum_effects import apply_channel, probability, pullback, spin_coordinates
from calc.quantum_lattice import angle_image, site_turn
from calc.weyl_channel import controlled_kraus, fringe, weyl
from verify.tolerances import ABS_TOL, assert_abs_close


def state(n):
    rng = np.random.default_rng(120 + n)
    a = rng.normal(size=(n, 3)) + 1j * rng.normal(size=(n, 3))
    return a @ a.conj().T / np.linalg.norm(a)**2


@pytest.mark.parametrize("n", [5, 6, 9, 15])
def test_joint_channel_matches_partial_trace_and_effect(n):
    w = weyl(n, 2, 1)
    k = controlled_kraus(w)
    u = np.block([[np.eye(n), 0*w], [0*w, w]])
    joint = state(2*n)
    rotated = u @ joint @ u.conj().T
    expected = np.trace(rotated.reshape(2, n, 2, n), axis1=1, axis2=3)
    out = apply_channel(k, joint)
    assert_abs_close(abs(out - expected), 0)
    assert_abs_close(abs(out[1, 0] - np.trace(w @ joint[n:, :n])), 0)
    y_plus = np.array([[1, -1j], [1j, 1]]) / 2
    assert_abs_close(probability(joint, pullback(k, y_plus)), probability(out, y_plus))
    assert_abs_close(abs(pullback(k, np.eye(2)) - np.eye(2*n)), 0)
    # An entangled input and the product of its marginals have different fringes.
    v = np.eye(2*n)[1] + np.eye(2*n)[n]
    entangled = np.outer(v, v) / 2
    mixed = np.kron(np.eye(2)/2, np.diag([.5, .5] + [0]*(n-2)))
    assert_abs_close(abs(apply_channel(k, entangled)[1, 0]), .5)
    assert_abs_close(abs(apply_channel(k, mixed)[1, 0]), 0)


@pytest.mark.parametrize("visibility", [1., .999, .8, 0.])
def test_calibration_deficit_and_environment_freedom(visibility):
    n = 6
    w = weyl(n, -2, 0)  # Repeated eigenvalues.
    q = np.fft.fft(np.eye(2*n), norm="ortho")
    a, orthogonal = q[:, :n], q[:, n:]
    b = visibility * a @ w + np.sqrt(1-visibility**2) * orthogonal
    k = np.zeros((2*n, 2, 2*n), complex)
    k[:, 0, :n], k[:, 1, n:] = a, b
    for j, e in enumerate(np.eye(n)):
        v = np.kron([1, 1], e)
        out = apply_channel(k, np.outer(v, v)/2)
        _, x, y, z = spin_coordinates(out)
        matched = (w[j, j].conjugate() * complex(x, y)).real
        assert_abs_close([matched, z], [visibility, 0])
        assert_abs_close(np.linalg.norm(b[:, j] - w[j, j]*a[:, j])**2, 2*(1-matched))
    joint = state(2*n)
    canonical = apply_channel(controlled_kraus(w), joint)
    observed = apply_channel(k, joint)
    assert_abs_close(abs(observed - canonical * [[1, visibility], [visibility, 1]]), 0)
    distance = np.linalg.norm(observed - canonical, ord="nuc")/2
    assert distance <= np.sqrt(2*n*(1-visibility)) + ABS_TOL


def test_x_only_cannot_orient_the_clock():
    z = weyl(6, -1, 0)
    rho = np.diag([0, 1, 0, 0, 0, 0])
    forward, backward = fringe(z, rho), fringe(z.conj().T, rho)
    assert_abs_close([forward.real, backward.real], .5)
    assert_abs_close([forward.imag, backward.imag], [np.sqrt(3)/2, -np.sqrt(3)/2])


@pytest.mark.parametrize("n", [5, 6, 9])
def test_complete_weyl_readout_recovers_the_lattice_state(n):
    rho = state(n)
    recovered = np.zeros_like(rho)
    for r in range(n):
        for s in range(n):
            w = weyl(n, r, s)
            recovered += fringe(w, rho) * w.conj().T / n
    assert_abs_close(abs(recovered - rho), 0)


@pytest.mark.parametrize("n", [5, 6, 9, 15, 18])
def test_two_quadratures_reconstruct_weyl_moments_and_divisors(n):
    rho = state(n)
    f = np.fft.fft(np.eye(n), norm="ortho")
    w = weyl(n, 2, 1)
    assert_abs_close(abs(fringe(w, rho) - np.trace(rho @ w)), 0)
    product = w @ weyl(n, 1, 3)
    assert_abs_close(abs(product - np.exp(2j*np.pi/n) * weyl(n, 3, 4)), 0)
    for d in range(1, n+1):
        if n % d:
            continue
        p = np.diag((np.arange(n) % d == 0).astype(float))
        h = n // d
        for r, s, test in [(-h, 0, p), (0, h, f.conj().T @ p @ f)]:
            mean = sum(fringe(weyl(n, r*t, s*t), rho) for t in range(d)) / d
            yes = probability(rho, test)
            assert_abs_close([mean.real, mean.imag], [yes, 0])
            # A single binary test needs a controlled reflection instead.
            reflected = fringe(2*test - np.eye(n), rho)
            assert_abs_close((1 + reflected.real)/2, yes)


@pytest.mark.parametrize("a,b", [(2, 3), (3, 5), (2, 9)])
def test_crt_clock_uses_inverse_cofactors(a, b):
    n = a*b
    j = np.arange(n)
    order = (j % a)*b + j % b
    left = weyl(a, pow(b, -1, a), 2)
    right = weyl(b, pow(a, -1, b), 2)
    w = weyl(n, 1, 2)
    assert_abs_close(abs(w - np.kron(left, right)[np.ix_(order, order)]), 0)
    rho = np.kron(state(a), state(b))[np.ix_(order, order)]
    assert_abs_close(abs(fringe(w, rho) - fringe(left, state(a))*fringe(right, state(b))), 0)


def test_refinement_preserves_signed_clock_but_not_divisibility():
    for m in range(6):
        for n in (6, 18):
            j = angle_image(6, n, m)
            e = np.eye(n)[j]
            rho = np.outer(e, e)
            z = weyl(n, -1, 0)
            signed = fringe(z, rho).real
            assert_abs_close(signed, omega(2*np.pi*float(site_turn(6, m))))
            half = weyl(n, 0, n//2)
            assert_abs_close(fringe(z, half @ rho @ half.T).real, -signed)
            mean = sum(fringe(weyl(n, -(n//3)*t, 0), rho) for t in range(3))/3
            assert_abs_close(mean.real, float(n == 18 or m % 3 == 0))


def test_invalid_controls_and_preparations():
    with pytest.raises(ValueError, match="unitary"):
        controlled_kraus(np.diag([1, .8]))
    with pytest.raises(ValueError, match="unit trace"):
        fringe(np.eye(2), np.eye(2))
    with pytest.raises(ValueError, match="matching"):
        fringe(np.eye(3), np.eye(2)/2)


def test_sharpened_calibration_bound_with_reference_and_saturation():
    """Verify the tightened bound (1/2)||A†B - W||_op <= sqrt(sum(delta)/2) and saturation."""
    rng = np.random.default_rng(314)
    for d_l, d_e, d_r in [(2, 3, 1), (3, 5, 2), (4, 6, 3)]:
        g = rng.normal(size=(d_l, d_l)) + 1j * rng.normal(size=(d_l, d_l))
        w, _ = np.linalg.qr(g)
        eigvals, u = np.linalg.eig(w)
        a, _ = np.linalg.qr(rng.normal(size=(d_e, d_l)) + 1j * rng.normal(size=(d_e, d_l)))
        b0, _ = np.linalg.qr(rng.normal(size=(d_e, d_l)) + 1j * rng.normal(size=(d_e, d_l)))
        b, _ = np.linalg.qr(0.7 * (a @ w) + 0.3 * b0)
        deltas = [
            1.0 - (eigvals[j].conjugate() * np.vdot(a @ u[:, j], b @ u[:, j])).real
            for j in range(d_l)
        ]
        sum_delta = sum(deltas)
        dim = 2 * d_l * d_r
        z = rng.normal(size=(dim, 3)) + 1j * rng.normal(size=(dim, 3))
        r = z @ z.conj().T / np.linalg.norm(z) ** 2
        r_blk = r.reshape(2, d_l, d_r, 2, d_l, d_r)

        def apply_arms(arm0, arm1):
            out = np.zeros((2, d_r, 2, d_r), dtype=complex)
            arms = (arm0, arm1)
            for bi in range(2):
                for ci in range(2):
                    m = arms[ci].conj().T @ arms[bi]
                    out[bi, :, ci, :] = np.einsum("ki,irks->rs", m, r_blk[bi, :, :, ci, :, :])
            return out.reshape(2 * d_r, 2 * d_r)

        diff = apply_arms(a, b) - apply_arms(np.eye(d_l), w)
        td = 0.5 * np.linalg.norm(diff, ord="nuc")
        mid = 0.5 * np.linalg.norm(a.conj().T @ b - w, ord=2)
        tight = min(1.0, np.sqrt(0.5 * sum_delta))
        assert td <= mid + ABS_TOL
        assert mid <= tight + ABS_TOL

    # Exact saturation across all phase mismatches theta in (0, pi].
    for theta in (0.1, 0.7, np.pi / 2, 2.3, np.pi):
        delta = 1.0 - np.cos(theta)
        k_ideal = controlled_kraus(np.array([[1.0 + 0j]]))
        k_phase = controlled_kraus(np.array([[np.exp(1j * theta)]]))
        plus = np.full((2, 2), 0.5, dtype=complex)
        td = 0.5 * np.linalg.norm(apply_channel(k_phase, plus) - apply_channel(k_ideal, plus), ord="nuc")
        assert_abs_close(td, np.sqrt(0.5 * delta))

    # Linear error (1 - v)/2 = delta/2 for pure visibility loss v.
    for v in (1.0, 0.9, 0.5, 0.0):
        a = np.array([[1.0], [0.0]], dtype=complex)
        b = np.array([[v], [np.sqrt(1 - v**2)]], dtype=complex)
        mid = 0.5 * np.linalg.norm(a.conj().T @ b - np.eye(1), ord=2)
        assert_abs_close(mid, 0.5 * (1 - v))
