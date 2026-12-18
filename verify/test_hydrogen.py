"""Closed reduced-mass and H2 checks for papers/atoms/dst-001hydrogen.tex.

Radial eigenvalues of the signed potential are not recomputed here. The
checks use the reduced-mass Rydberg, the first-order Lamb bound, and the
printed H2 length and rotor.
"""

from __future__ import annotations

from calc.constants import load_codata
from calc.core import channel_null_radius
from verify.signed_channel import rotor_cm
from verify.tolerances import assert_abs_close

CD = load_codata()


def _protium():
    eta = 1.0 / (1.0 + CD.me / CD.mp)
    ry = CD.rydberg_ev * eta
    return eta, ry


def test_reduced_rydberg_spectrum():
    eta, ry = _protium()
    assert_abs_close(eta, 0.9994557, abs_tol=5e-8)
    assert_abs_close(CD.a0 * (1.0 + CD.me / CD.mp) * 1e12, 52.9465, abs_tol=1e-4)
    assert_abs_close(ry, 13.59829, abs_tol=5e-6)
    assert_abs_close(-ry, -13.59829, abs_tol=5e-6)
    assert_abs_close(0.75 * ry, 10.1987, abs_tol=5e-5)
    assert_abs_close((5.0 / 36.0) * ry, 1.8887, abs_tol=1e-4)
    assert_abs_close(-0.25 * CD.alpha**2 * ry * 1e3, -0.181, abs_tol=0.001)


def test_first_order_lamb_bound():
    _eta, ry = _protium()
    per_lambda = (2.0 / 3.0) * ry
    lamb_shift = 4.375e-6
    length = lamb_shift / per_lambda
    assert_abs_close(length, 4.83e-7, abs_tol=0.01e-7)
    assert_abs_close(length * CD.a0 * 1e15, 0.0256, abs_tol=0.0001)
    tight = 4.14e-11 / per_lambda
    assert_abs_close(tight, 4.6e-12, abs_tol=0.1e-12)
    assert_abs_close(tight * CD.a0 * 1e15, 2.5e-7, abs_tol=0.1e-7)
    assert per_lambda * (CD.ell_q / CD.a0) < 1e-24
    assert 548.14 < 4 / CD.alpha < 548.15


def test_charge_length_and_h2_rotor():
    assert_abs_close(CD.ell_q, 1.3807e-36, abs_tol=0.0001e-36)
    assert_abs_close(CD.ell_q / CD.a0, 2.609e-26, abs_tol=0.001e-26)
    assert_abs_close(channel_null_radius(CD.ell_q, 0), 7.535e-37, abs_tol=0.001e-37)
    bond = 1.40112 * CD.a0
    assert_abs_close(bond * 1e10, 0.74144, abs_tol=5e-6)
    inertia = 0.5 * (CD.mp + CD.me) * bond**2
    assert 60.85 < rotor_cm(CD, inertia) < 60.86
    assert_abs_close(rotor_cm(CD, inertia), 60.854, abs_tol=0.001)
    wavenumber = CD.h_planck * CD.c_light / CD.e_charge * 100.0
    zero_point = 2170.3 * wavenumber
    assert_abs_close(zero_point, 0.2691, abs_tol=0.0001)
    assert_abs_close(4.7475 - zero_point, 4.478, abs_tol=0.001)
