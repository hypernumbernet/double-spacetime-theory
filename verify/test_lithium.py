"""Headline checks for papers/atoms/dst-003lithium.tex.

The ionization ledger stays in ``test_atoms.py``. These checks recompute the
printed scale, the classical triangle, and the one-term Hylleraas closure.
"""

from __future__ import annotations

import math

from calc.constants import load_codata
from calc.core import channel_null_radius
from verify.signed_channel import bare_nucleus, breathing_groups
from verify.tolerances import assert_abs_close

Z = 3
CD = load_codata()


def _li7():
    return bare_nucleus(CD, 7.0160034, Z, 203.5)


def test_li7_scale_and_kinetic_ceiling():
    ratio, _eta, _ha, ry = _li7()
    compton = (Z**3) * ry * CD.alpha
    assert_abs_close(ratio, 12786.39, abs_tol=0.01)
    assert_abs_close(ry, 13.604629, abs_tol=5e-7)
    assert_abs_close(8 * compton, 21.444, abs_tol=0.001)
    assert_abs_close((2 / 3) * compton, 1.787, abs_tol=0.001)
    assert_abs_close(8 * compton * CD.alpha * 1e3, 156.5, abs_tol=0.1)
    assert_abs_close((2 / 3) * compton * CD.alpha * 1e3, 13.04, abs_tol=0.01)
    assert 182.71 < 4 / (Z * CD.alpha) < 182.72
    assert 1.380e-36 < CD.ell_q < 1.382e-36


def test_classical_triangle():
    root, energy, _curv, shortest = breathing_groups([(3, math.sqrt(3.0))], Z)
    assert_abs_close(root, 1.1071, abs_tol=5e-5)
    assert_abs_close(energy, -1.5463, abs_tol=1e-4)
    assert shortest > channel_null_radius(1.0, 0)


def test_one_term_hylleraas():
    _ratio, _eta, ha, ry = _li7()
    zeta = 43 / 16
    energy = -(zeta**2) * ha
    assert_abs_close(energy, -196.523, abs_tol=0.001)
    assert_abs_close(-energy - (Z**2) * ry, 74.082, abs_tol=0.001)
    assert_abs_close(6 / zeta**2, 0.8307, abs_tol=1e-4)
