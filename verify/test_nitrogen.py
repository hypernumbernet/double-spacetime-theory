"""Headline checks for papers/atoms/dst-007nitrogen.tex."""

from __future__ import annotations

import math

from calc.constants import load_codata
from calc.core import channel_null_radius
from verify.signed_channel import bare_nucleus, two_shell_minimum
from verify.tolerances import assert_abs_close

Z = 7
CD = load_codata()


def _n14():
    return bare_nucleus(CD, 14.003074004, Z, 1486.058)


def test_n14_scale_and_kinetic_ceiling():
    ratio, _eta, _ha, ry = _n14()
    compton = (Z**3) * ry * CD.alpha
    assert_abs_close(ratio, 25519.05, abs_tol=0.01)
    assert_abs_close((2 / 3) * compton, 22.702, abs_tol=0.001)
    assert_abs_close((2 / 3) * compton * CD.alpha * 1e3, 165.67, abs_tol=0.01)
    assert 78.30 < 4 / (Z * CD.alpha) < 78.31
    assert 1.380e-36 < CD.ell_q < 1.382e-36


def test_classical_pentagonal_bipyramid():
    nearest = 2 * math.sin(math.pi / 5)
    next_chord = 2 * math.sin(2 * math.pi / 5)
    far_axial = 0.25 + 5 * math.sqrt(2.0) / 4
    far_equatorial = 1 / math.sqrt(2.0) + 1 / nearest + 1 / next_chord
    axial, equatorial, energy = two_shell_minimum(Z, 5, [(5, nearest), (5, next_chord)])
    assert_abs_close(far_axial, 2.01777, abs_tol=5e-6)
    assert_abs_close(far_equatorial, 2.08349, abs_tol=5e-6)
    assert_abs_close(axial, 1.1457, abs_tol=1e-4)
    assert_abs_close(equatorial, 1.1184, abs_tol=1e-4)
    assert_abs_close(axial / equatorial, 1.0244, abs_tol=5e-5)
    assert_abs_close(energy, -7.2120, abs_tol=5e-5)
    assert min(2 * axial, nearest * equatorial) > channel_null_radius(1.0, 0)


def test_one_term_hylleraas_and_polarizability():
    _ratio, _eta, ha, ry = _n14()
    zeta = 107 / 16
    energy = -(zeta**2) * ha
    assert_abs_close(energy, -1216.918, abs_tol=0.001)
    assert_abs_close(-energy - (Z**2) * ry, 550.265, abs_tol=0.001)
    assert_abs_close(6 / zeta**2, 0.13416, abs_tol=5e-6)
    assert_abs_close(9 / zeta**4, 0.004500, abs_tol=5e-7)
