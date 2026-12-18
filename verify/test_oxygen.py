"""Headline checks for papers/atoms/dst-008oxygen.tex."""

from __future__ import annotations

import math

from calc.constants import load_codata
from calc.core import channel_null_radius
from verify.signed_channel import bare_nucleus, breathing_groups, coulomb_groups
from verify.tolerances import assert_abs_close

Z = 8
CD = load_codata()
CUBE = [
    (12, 2.0 / math.sqrt(3.0)),
    (12, 2.0 * math.sqrt(2.0 / 3.0)),
    (4, 2.0),
]


def _o16():
    return bare_nucleus(CD, 15.994914619, Z, 2043.843)


def test_o16_scale_and_kinetic_ceiling():
    ratio, _eta, _ha, ry = _o16()
    compton = (Z**3) * ry * CD.alpha
    assert_abs_close(ratio, 29148.95, abs_tol=0.01)
    assert_abs_close(8 * compton, 406.660, abs_tol=0.001)
    assert_abs_close((2 / 3) * compton, 33.888, abs_tol=0.001)
    assert_abs_close(8 * compton * CD.alpha, 2.9675, abs_tol=5e-5)
    assert_abs_close((2 / 3) * compton * CD.alpha * 1e3, 247.29, abs_tol=0.01)
    assert 68.51 < 4 / (Z * CD.alpha) < 68.52
    assert 1.380e-36 < CD.ell_q < 1.382e-36


def test_classical_cube():
    root, energy, curv, shortest = breathing_groups(CUBE, Z)
    far = 3 * math.sqrt(3.0) / 4 + 3 * math.sqrt(6.0) / 8 + 0.25
    assert_abs_close(coulomb_groups(CUBE) / Z, far, abs_tol=1e-12)
    assert_abs_close(far, 2.46760, abs_tol=5e-6)
    assert_abs_close(root, 1.1208, abs_tol=5e-5)
    assert_abs_close(energy, -9.2724, abs_tol=5e-5)
    assert_abs_close(curv / Z, 0.2540, abs_tol=5e-5)
    assert_abs_close(shortest, 1.2942, abs_tol=1e-4)
    assert shortest > channel_null_radius(1.0, 0)


def test_one_term_hylleraas_and_polarizability():
    _ratio, _eta, ha, ry = _o16()
    zeta = 123 / 16
    energy = -(zeta**2) * ha
    assert_abs_close(energy, -1608.074, abs_tol=0.001)
    assert_abs_close(-energy - (Z**2) * ry, 737.340, abs_tol=0.001)
    assert_abs_close(6 / zeta**2, 0.10153, abs_tol=5e-6)
    assert_abs_close(9 / zeta**4, 0.002577, abs_tol=5e-7)
