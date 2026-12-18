"""Blackbody prefactor: Bose integral, hemisphere factor, and CODATA σ.

The quadrature and the published Stefan--Boltzmann value are independent of
the algebraic assembly. Wien brackets are the ones proved for ``g_3`` and ``g_5``.
"""

from __future__ import annotations

import math

import pytest

from calc.constants import load_codata
from calc.thermal import (
    bose_integral,
    cavity_energy_density_from_integral,
    hemisphere_factor,
    mode_density_one_polarization,
    stefan_sigma,
    wien_root,
)
from verify.tolerances import assert_abs_close, assert_rel_close

# CODATA 2018 derived Stefan--Boltzmann constant (W m⁻² K⁻⁴), quoted digits.
CODATA2018_SIGMA = 5.670374419e-8


@pytest.fixture(scope="module")
def observational_codata():
    """``h``, ``c``, and ``k_B`` are observational inputs."""
    return load_codata()


def test_bose_integral_matches_pi_fourth_over_fifteen() -> None:
    """Quadrature of ``∫ x³/(eˣ−1) dx`` agrees with the known value ``π⁴/15``."""
    exact = math.pi**4 / 15.0
    assert_rel_close(bose_integral(), exact, rel_tol=1e-9)


def test_hemisphere_factor_is_one_quarter() -> None:
    """The outward average of ``c cosθ`` over the hemisphere is ``c/4``."""
    assert_rel_close(hemisphere_factor(), 0.25, rel_tol=1e-10)


def test_stefan_sigma_matches_codata2018(observational_codata) -> None:
    """``2 π⁵ k_B⁴ / (15 h³ c²)`` reproduces the CODATA 2018 value of ``σ``."""
    cd = observational_codata
    sigma = stefan_sigma(cd.h_planck, cd.c_light, cd.k_b)
    assert_rel_close(sigma, CODATA2018_SIGMA, rel_tol=1e-10)


def test_wien_roots_lie_in_proved_brackets() -> None:
    """Frequency peak in ``(5/2, 3)`` and wavelength peak in ``(9/2, 5)``."""
    x_nu = wien_root(3.0)
    x_lam = wien_root(5.0)
    assert 2.5 < x_nu < 3.0
    assert 4.5 < x_lam < 5.0
    assert_abs_close((3.0 - x_nu) * math.exp(x_nu) - 3.0, 0.0, abs_tol=1e-12)
    assert_abs_close((5.0 - x_lam) * math.exp(x_lam) - 5.0, 0.0, abs_tol=1e-12)
    # Paper quotes, rounded.
    assert_abs_close(x_nu, 2.8214, abs_tol=5e-5)
    assert_abs_close(x_lam, 4.9651, abs_tol=5e-5)


def test_room_temperature_wavelength_peak(observational_codata) -> None:
    """At ``300 K`` the wavelength peak is ``9.659 μm`` and ``0.1284 eV``."""
    cd = observational_codata
    temperature = 300.0
    kT_ev = cd.k_b * temperature / cd.e_charge
    x_lam = wien_root(5.0)
    b_wien = cd.h_planck * cd.c_light / (x_lam * cd.k_b)
    lambda_um = b_wien / temperature * 1.0e6
    peak_ev = x_lam * kT_ev
    assert_abs_close(kT_ev, 0.02585, abs_tol=5e-6)
    assert_abs_close(lambda_um, 9.659, abs_tol=5e-4)
    assert_abs_close(peak_ev, 0.1284, abs_tol=5e-5)
    assert_abs_close(peak_ev / kT_ev, 4.965, abs_tol=5e-4)


def test_mode_density_coefficient(observational_codata) -> None:
    """One polarization is ``4π ν²/c³``; two polarizations give ``8π ν²/c³``."""
    c = observational_codata.c_light
    nu = 1.0e14
    one = mode_density_one_polarization(nu, c)
    assert_rel_close(one, 4.0 * math.pi * nu**2 / c**3, rel_tol=1e-12)
    assert_rel_close(2.0 * one, 8.0 * math.pi * nu**2 / c**3, rel_tol=1e-12)


def test_cavity_energy_density_matches_codata_sigma(observational_codata) -> None:
    """Quadrature plus ``8π h/c³`` reproduces ``(4σ/c) T⁴`` for the CODATA ``σ``."""
    cd = observational_codata
    temperature = 300.0
    u = cavity_energy_density_from_integral(
        temperature, cd.h_planck, cd.c_light, cd.k_b, bose_integral()
    )
    u_sigma = (4.0 * CODATA2018_SIGMA / cd.c_light) * temperature**4
    assert_rel_close(u, u_sigma, rel_tol=1e-9)
    exitance = (cd.c_light / 4.0) * u
    assert_rel_close(exitance, CODATA2018_SIGMA * temperature**4, rel_tol=1e-9)
