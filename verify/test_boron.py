"""Headline checks for papers/atoms/dst-005boron.tex."""

from __future__ import annotations

import math

from calc.constants import load_codata
from calc.core import channel_null_radius
from verify.signed_channel import bare_nucleus, two_shell_minimum
from verify.tolerances import assert_abs_close

Z = 5
CD = load_codata()


def _b11():
    return bare_nucleus(CD, 11.00930536, Z, 670.984)


def test_b11_scale_and_kinetic_ceiling():
    ratio, _eta, _ha, ry = _b11()
    compton = (Z**3) * ry * CD.alpha
    assert_abs_close(ratio, 20063.74, abs_tol=0.01)
    assert_abs_close((2 / 3) * compton, 8.273, abs_tol=0.001)
    assert_abs_close((2 / 3) * compton * CD.alpha * 1e3, 60.37, abs_tol=0.01)
    assert 109.62 < 4 / (Z * CD.alpha) < 109.63
    assert 1.380e-36 < CD.ell_q < 1.382e-36


def test_classical_trigonal_bipyramid():
    far_gap = 0.25 + math.sqrt(2.0) / 4.0 - 1.0 / math.sqrt(3.0)
    axial, equatorial, energy = two_shell_minimum(Z, 3, [(3, math.sqrt(3.0))])
    assert_abs_close(far_gap, 0.0262, abs_tol=5e-5)
    assert_abs_close(axial, 1.1208, abs_tol=5e-5)
    assert_abs_close(equatorial, 1.1401, abs_tol=5e-5)
    assert_abs_close(axial / equatorial, 0.9831, abs_tol=5e-5)
    assert_abs_close(energy, -3.8658, abs_tol=1e-4)
    assert min(2 * axial, math.sqrt(3.0) * equatorial) > channel_null_radius(1.0, 0)


def test_one_term_hylleraas():
    _ratio, _eta, ha, ry = _b11()
    zeta = 75 / 16
    energy = -(zeta**2) * ha
    assert_abs_close(energy, -597.877, abs_tol=0.001)
    assert_abs_close(-energy - (Z**2) * ry, 257.751, abs_tol=0.001)
    assert_abs_close(6 / zeta**2, 0.2731, abs_tol=5e-5)
