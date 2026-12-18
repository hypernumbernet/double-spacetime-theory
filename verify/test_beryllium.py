"""Headline checks for papers/atoms/dst-004beryllium.tex."""

from __future__ import annotations

import math

from calc.constants import load_codata
from calc.core import channel_null_radius
from verify.signed_channel import bare_nucleus, breathing_groups
from verify.tolerances import assert_abs_close

Z = 4
CD = load_codata()


def _be9():
    return bare_nucleus(CD, 9.0121831, Z, 399.15)


def test_be9_scale_and_kinetic_ceiling():
    ratio, _eta, _ha, ry = _be9()
    compton = (Z**3) * ry * CD.alpha
    assert_abs_close(ratio, 16424.21, abs_tol=0.01)
    assert_abs_close((2 / 3) * compton, 4.236, abs_tol=0.001)
    assert_abs_close((2 / 3) * compton * CD.alpha * 1e3, 30.91, abs_tol=0.01)
    assert 137.03 < 1 / CD.alpha < 137.04
    assert_abs_close(channel_null_radius(1.0, 0), 0.54577, abs_tol=5e-6)
    assert 1.380e-36 < CD.ell_q < 1.382e-36


def test_classical_tetrahedron():
    root, energy, _curv, shortest = breathing_groups([(6, math.sqrt(8.0 / 3.0))], Z)
    assert_abs_close(root, 1.1348, abs_tol=5e-5)
    assert_abs_close(energy, -2.5789, abs_tol=5e-5)
    assert shortest > channel_null_radius(1.0, 0)


def test_one_term_hylleraas():
    _ratio, _eta, ha, ry = _be9()
    zeta = 59 / 16
    energy = -(zeta**2) * ha
    assert_abs_close(energy, -369.989, abs_tol=0.001)
    assert_abs_close(-energy - (Z**2) * ry, 152.311, abs_tol=0.001)
    assert_abs_close(6 / zeta**2, 0.4413, abs_tol=1e-4)
