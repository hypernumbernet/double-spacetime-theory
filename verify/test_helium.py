"""Headline checks for papers/atoms/dst-002helium.tex.

Hylleraas scaling, Langevin diamagnetism, and the closed He2 headlines.
Radial eigenvalues are not recomputed.
"""

from __future__ import annotations

import math

from calc.constants import load_codata
from verify.signed_channel import hc_ev_nm
from verify.tolerances import assert_abs_close

CD = load_codata()
M4 = 6.6446573357e-27
M3 = 5.0064127796e-27
ZETA_3_2 = 2.612375348685488


def _ry(mass: float) -> float:
    return CD.rydberg_ev / (1.0 + CD.me / mass)


def _chi(second_moment: float) -> float:
    return -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * second_moment * CD.a0**2


def test_he_plus_reduced_mass_and_dirac():
    ry4 = _ry(M4)
    ry3 = _ry(M3)
    assert_abs_close(M4 / CD.me, 7294.30, abs_tol=0.01)
    assert_abs_close((CD.a0 / 2.0) * (1.0 + CD.me / M4) * 1e12, 26.4625, abs_tol=1e-4)
    assert 54.4152 < 4 * ry4 < 54.4154
    assert_abs_close(4 * ry4, 54.4153, abs_tol=0.0001)
    assert_abs_close(4 * ry3, 54.41287, abs_tol=5e-6)
    assert_abs_close((4 * ry4 - 4 * ry3) * 1e3, 2.441, abs_tol=0.001)
    assert 30.37 < hc_ev_nm(CD) / (3 * ry4) < 30.39
    assert_abs_close(hc_ev_nm(CD) / (3 * ry4), 30.380, abs_tol=0.001)
    assert_abs_close(-4 * CD.alpha**2 * ry4 * 1e3, -2.8977, abs_tol=0.0001)
    assert_abs_close(4 * ry4 + 4 * CD.alpha**2 * ry4, 54.41821, abs_tol=5e-6)
    assert_abs_close(CD.alpha**2 * ry4 * 1e3, 0.7244, abs_tol=0.0001)
    assert_abs_close(CD.alpha**2 * ry4 * CD.e_charge / CD.h_planck / 1e9, 175.17, abs_tol=0.01)


def test_hylleraas_and_diamagnetism():
    ha = 2.0 * _ry(M4)
    zeta = 27 / 16
    second = 6.0 / zeta**2
    assert_abs_close(-(zeta**2) * ha, -77.478, abs_tol=0.001)
    assert_abs_close(second, 2.1070, abs_tol=5e-5)
    assert_abs_close(9.0 / zeta**4, 65536 / 59049, abs_tol=1e-12)
    assert_abs_close(9.0 / zeta**4, 1.110, abs_tol=0.001)
    assert_abs_close(_chi(second), -2.097e-11, abs_tol=0.001e-11)
    assert_abs_close(_chi(2.3809), -2.370e-11, abs_tol=0.001e-11)
    assert_abs_close(_chi(2.3809) / (4 * math.pi) * 1e6, -1.886e-6, abs_tol=0.001e-6)
    assert_abs_close(math.sqrt(2.3809 / 2.0) * CD.a0 * 1e12, 57.74, abs_tol=0.01)
    density = 101325.0 / (CD.k_b * 273.15)
    assert_abs_close(2 * math.pi * density * 1.3718 * CD.a0**3, 3.432e-5, abs_tol=0.001e-5)


def test_he2_dispersion_and_statistics():
    assert_abs_close(0.75 * 0.9033 * 1.3718**2, 1.275, abs_tol=0.001)
    atomic4 = M4 + 2 * CD.me
    atomic3 = M3 + 2 * CD.me
    epsilon = 10.95 * CD.k_b
    sigma = 2.637e-10
    bohr4 = CD.h_planck / (sigma * math.sqrt(atomic4 * epsilon))
    bohr3 = CD.h_planck / (sigma * math.sqrt(atomic3 * epsilon))
    assert_abs_close(bohr4, 2.507, abs_tol=0.001)
    assert_abs_close(bohr3, 2.888, abs_tol=0.001)
    assert_abs_close(math.sqrt(atomic4 / atomic3), 1.152, abs_tol=0.001)
    number4 = 145.0 / atomic4
    number3 = 81.9 / atomic3
    bec = (2 * math.pi * CD.hbar**2) / (atomic4 * CD.k_b) * (number4 / ZETA_3_2) ** (2.0 / 3.0)
    fermi = CD.hbar**2 / (2 * atomic3 * CD.k_b) * (3 * math.pi**2 * number3) ** (2.0 / 3.0)
    assert_abs_close(number4, 2.182e28, abs_tol=0.001e28)
    assert_abs_close(bec, 3.134, abs_tol=0.001)
    assert_abs_close(number3, 1.635e28, abs_tol=0.001e28)
    assert_abs_close(fermi, 4.959, abs_tol=0.001)
    assert_abs_close(1.5e-3 * CD.k_b / CD.e_charge, 1.3e-7, abs_tol=0.1e-7)
