"""Blackbody spectrum assembled from cavity geometry and CODATA inputs.

The large-cavity wavevector measure ``d³k / (2π)³`` and the vacuum dispersion
``ν = c |k| / (2π)`` are geometric inputs. Two transverse polarizations and the
outward-hemisphere projection then fix the Stefan--Boltzmann constant

    σ = 2 π⁵ k_B⁴ / (15 h³ c²)

once ``h``, ``c``, and ``k_B`` are read from ``data/codata2018.toml``.
"""

from __future__ import annotations

import math

import numpy as np

PI = math.pi


def bose_integrand(x: np.ndarray) -> np.ndarray:
    """``x³ / (eˣ − 1)`` on ``(0, ∞)``. The ``x → 0`` value is the limit ``x²``."""
    x = np.asarray(x, dtype=float)
    out = np.empty_like(x)
    small = x < 1e-6
    out[small] = x[small] ** 2 / (1.0 + 0.5 * x[small])
    out[~small] = x[~small] ** 3 / np.expm1(x[~small])
    return out


def bose_integral() -> float:
    """Quadrature of ``∫_0^∞ x³ / (eˣ − 1) dx`` (dimensionless)."""
    grids = (
        np.linspace(0.0, 1.0, 200_001),
        np.linspace(1.0, 40.0, 400_001),
        np.linspace(40.0, 200.0, 200_001),
    )
    return float(sum(np.trapezoid(bose_integrand(grid), grid) for grid in grids))


def hemisphere_factor() -> float:
    """Outward-hemisphere average ``(1/(4π)) ∫ cosθ dΩ``, dimensionless."""
    theta = np.linspace(0.0, 0.5 * PI, 400_001)
    angular = float(np.trapezoid(np.cos(theta) * np.sin(theta), theta))
    return (2.0 * PI) * angular / (4.0 * PI)


def wien_root(p: float) -> float:
    """Positive root of ``(p − x) eˣ = p`` for ``p > 1`` (dimensionless)."""
    x = p - 0.5
    for _ in range(40):
        ex = math.exp(x)
        f = (p - x) * ex - p
        df = (p - 1.0 - x) * ex
        x -= f / df
    return x


def mode_density_one_polarization(nu: float, c: float) -> float:
    """Modes per volume per frequency for one polarization, in s/m³.

    Shell ``4π k² dk`` in the measure ``d³k / (2π)³``, with ``k = 2π ν / c``.
    """
    k = 2.0 * PI * nu / c
    dk_dnu = 2.0 * PI / c
    return (4.0 * PI * k**2 * dk_dnu) / (2.0 * PI) ** 3


def stefan_sigma(h: float, c: float, k_b: float) -> float:
    """Stefan--Boltzmann constant ``2 π⁵ k_B⁴ / (15 h³ c²)`` in W m⁻² K⁻⁴."""
    return 2.0 * PI**5 * k_b**4 / (15.0 * h**3 * c**2)


def spectral_energy_density(nu: float, temperature: float, h: float, c: float, k_b: float) -> float:
    """Planck energy density per frequency, ``u(ν)`` in J s / m³.

    Two transverse polarizations give the factor ``8π h ν³ / c³``.
    """
    x = h * nu / (k_b * temperature)
    return (8.0 * PI * h * nu**3 / c**3) / math.expm1(x)


def cavity_energy_density_from_integral(
    temperature: float, h: float, c: float, k_b: float, bose: float
) -> float:
    """``(8π h / c³) (k_B T / h)⁴ ∫ x³/(eˣ−1) dx`` in J/m³."""
    return (8.0 * PI * h / c**3) * (k_b * temperature / h) ** 4 * bose
