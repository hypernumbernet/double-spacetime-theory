"""Problem 2: dimensionless spin effects, finite mixtures and local channels."""

from fractions import Fraction
from math import pi, sqrt

import numpy as np
import pytest

from calc.core import channel_beta, channel_null_radius
from calc.quantum_effects import (
    mixture,
    probability,
    pullback,
    remote_marginal,
    signed_flip_kraus,
    spin_coordinates,
)
from verify.tolerances import assert_abs_close


def outer(u):
    return np.outer(u, np.conj(u))


Z_BASIS = np.eye(2)
X_BASIS = np.array([[1, 1], [1, -1]]) / sqrt(2)
SINGLET = np.array([0, 1, -1, 0]) / sqrt(2)
UP = outer(Z_BASIS[0])


def test_light_cone_superposition_is_not_a_mixture():
    # Spinor.lean uses unnormalized spinors and the (t,x,y,z) order.
    u, v = Z_BASIS
    assert_abs_close(spin_coordinates(outer(u + v)), [2, 2, 0, 0])
    assert_abs_close(spin_coordinates(outer(u + 1j * v)), [2, 0, 2, 0])
    assert_abs_close(spin_coordinates(outer(u) + outer(v)), [2, 0, 0, 0])
    for basis in (Z_BASIS, X_BASIS):
        rho = mixture([0.5, 0.5], [outer(w) for w in basis])
        assert_abs_close(spin_coordinates(rho), [1, 0, 0, 0])


@pytest.mark.parametrize("beta,up", [(0, 1), (pi/3, .75), (pi/2, .5), (2*pi/3, .25), (pi, 0)])
def test_signed_effect_and_complement(beta, up):
    k = signed_flip_kraus(beta)
    f = pullback(k, UP)
    assert_abs_close(np.abs(f - np.diag([up, 1 - up])), 0)
    assert_abs_close(np.abs(f + pullback(k, np.eye(2) - UP) - np.eye(2)), 0)
    if 0 < up < 1:
        assert not np.allclose(f @ f, f)


def test_distance_crossing_reverses_contrast_not_probabilities():
    barrier = channel_null_radius(1, 0)
    values = [probability(UP, pullback(signed_flip_kraus(channel_beta(1, r)), UP))
              for r in (2 * barrier, barrier, barrier / 2)]
    assert 1 > values[0] > .5 > values[2] > 0
    assert_abs_close(values[1], .5)


@pytest.mark.parametrize("t", [0, .2, .5, 1])
def test_affine_complex_effect_and_rectangular_duality(t):
    # An isometry C² → C³ embeds the imaginary coherence in coordinates 0 and 2.
    k = np.eye(3)[:, [0, 2]]
    e = outer(np.array([1, 0, 1j]) / sqrt(2))
    states = [outer(np.array([1, 1j]) / sqrt(2)), UP]
    rho = mixture([t, 1-t], states)
    f = pullback([k], e)
    expected = t + (1-t) / 2
    assert_abs_close(probability(rho, f), expected)
    assert_abs_close(probability(k @ rho @ k.conj().T, e), expected)
    assert_abs_close(t * probability(states[0], f) + (1-t) * probability(states[1], f),
                     expected)


def test_local_nonselective_channel_preserves_remote_coherence():
    # Amplitude damping is trace preserving but not unital. Also discard A entirely.
    decay = [np.diag([1, .8]), np.array([[0, .6], [0, 0]])]
    discard = [np.array([[1, 0]]), np.array([[0, 1]])]
    y = outer(np.array([1, 1j]) / sqrt(2))
    rho = mixture([.6, .4], [outer(SINGLET), np.kron(UP, y)])
    for k in (decay, discard, signed_flip_kraus(2*pi/3)):
        bob = remote_marginal(rho, k)
        assert_abs_close(np.abs(bob - (.3 * np.eye(2) + .4 * y)), 0)
        assert_abs_close(probability(bob, y), .7)
    with pytest.raises(ValueError, match="trace preserving"):
        remote_marginal(rho, decay[:1])


def steered_average(basis, effect, a, b):
    """Use Born weights on Alice; change only Bob's conditional binary response."""
    branches = [outer(u.conj() @ SINGLET.reshape(2, 2)) for u in basis]
    weights = [np.trace(branch).real for branch in branches]
    states = [branch / w for branch, w in zip(branches, weights)]
    assert_abs_close(weights, [.5, .5])
    assert_abs_close(np.abs(mixture(weights, states) - np.eye(2)/2), 0)
    ps = [probability(rho, effect) for rho in states]
    return sum(w * a*p / (a*p + b*(1-p)) for w, p in zip(weights, ps))


@pytest.mark.parametrize("beta,z,x", [
    (0, Fraction(1, 2), Fraction(2, 3)),
    (pi/3, Fraction(22, 35), Fraction(2, 3)),
    (pi/2, Fraction(2, 3), Fraction(2, 3)),
    (2*pi/3, Fraction(22, 35), Fraction(2, 3)),
    (pi, Fraction(1, 2), Fraction(2, 3)),
])
def test_same_marginal_different_componentwise_responses(beta, z, x):
    f = pullback(signed_flip_kraus(beta), UP)
    for basis, expected in [(Z_BASIS, z), (X_BASIS, x)]:
        bob = remote_marginal(outer(SINGLET), [outer(u) for u in basis])
        assert_abs_close(probability(bob, f), .5)
        assert_abs_close(steered_average(basis, f, 1, 1), .5)
        assert_abs_close(steered_average(basis, f, 2, 1), float(expected))


def test_invalid_state_effect_and_weights_are_not_renormalized():
    with pytest.raises(ValueError):
        probability(np.eye(2), UP)
    with pytest.raises(ValueError):
        probability(UP, np.diag([1.1, 0]))
    with pytest.raises(ValueError):
        probability(UP, np.array([[1, 1j], [0, 0]]))
    for weights in ([.2, .5], [-1, 2], [1]):
        with pytest.raises(ValueError):
            mixture(weights, [UP, UP])


def test_steering_povm_and_ordinary_postselection_independence():
    """Verify the canonical steering POVM on support and ensemble-independent postselection."""
    rng = np.random.default_rng(2026)
    d = 3
    states = []
    for _ in range(3):
        z = rng.normal(size=(d, 2)) + 1j * rng.normal(size=(d, 2))
        states.append(z @ z.conj().T / np.linalg.norm(z) ** 2)
    weights = [0.25, 0.35, 0.40]
    rho = mixture(weights, states)
    evals, evecs = np.linalg.eigh(rho)
    sqrt_rho = evecs @ np.diag(np.sqrt(evals)) @ evecs.conj().T
    inv_sqrt_rho = evecs @ np.diag(1 / np.sqrt(evals)) @ evecs.conj().T
    povm = [(inv_sqrt_rho @ (w * r) @ inv_sqrt_rho).T for w, r in zip(weights, states)]
    assert_abs_close(np.abs(sum(povm) - np.eye(d)), 0)
    for m, w, r in zip(povm, weights, states):
        assert np.linalg.eigvalsh(m).min() >= -1e-12
        cond_unnorm = sqrt_rho @ m.T @ sqrt_rho
        assert_abs_close(np.abs(cond_unnorm - w * r), 0)

    # Ordinary postselection gives the same conditional yes rate for any ensemble of rho.
    e = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    eff = e @ e.conj().T
    eff /= (np.linalg.eigvalsh(eff).max() + 0.5)
    a, b = 2.3, 0.7
    ps = [probability(r, eff) for r in states]
    p_avg = probability(rho, eff)
    post_rate = sum(w * a * p for w, p in zip(weights, ps)) / sum(
        w * (a * p + b * (1 - p)) for w, p in zip(weights, ps)
    )
    direct_rate = a * p_avg / (a * p_avg + b * (1 - p_avg))
    assert_abs_close(post_rate, direct_rate)
