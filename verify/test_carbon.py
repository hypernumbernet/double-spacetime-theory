"""Headline checks for papers/atoms/dst-006carbon.tex."""

from __future__ import annotations

import math

from calc.constants import load_codata
from calc.core import channel_null_radius
from verify.signed_channel import bare_nucleus, breathing_groups, coulomb_groups
from verify.tolerances import assert_abs_close

Z = 6
CD = load_codata()
OCTAHEDRON = [(12, math.sqrt(2.0)), (3, 2.0)]


def _c12():
    return bare_nucleus(CD, 12.0, Z, 1030.108)


def test_c12_scale_and_kinetic_ceiling():
    ratio, _eta, _ha, ry = _c12()
    compton = (Z**3) * ry * CD.alpha
    assert_abs_close(ratio, 21868.66, abs_tol=0.01)
    assert_abs_close((2 / 3) * compton, 14.296, abs_tol=0.001)
    assert_abs_close((2 / 3) * compton * CD.alpha * 1e3, 104.33, abs_tol=0.01)
    assert 91.35 < 4 / (Z * CD.alpha) < 91.36
    assert 1.380e-36 < CD.ell_q < 1.382e-36


def test_classical_octahedron():
    root, energy, curv, shortest = breathing_groups(OCTAHEDRON, Z)
    assert_abs_close(coulomb_groups(OCTAHEDRON) / Z, math.sqrt(2.0) + 0.25, abs_tol=1e-12)
    assert_abs_close(root, 1.1340, abs_tol=5e-5)
    assert_abs_close(energy, -5.4101, abs_tol=5e-5)
    assert_abs_close(curv / Z, 0.1952, abs_tol=5e-5)
    assert shortest > channel_null_radius(1.0, 0)


def test_one_term_hylleraas():
    _ratio, _eta, ha, ry = _c12()
    zeta = 91 / 16
    energy = -(zeta**2) * ha
    assert_abs_close(energy, -880.184, abs_tol=0.001)
    assert_abs_close(-energy - (Z**2) * ry, 390.402, abs_tol=0.001)
    assert_abs_close(6 / zeta**2, 0.18549, abs_tol=5e-5)
