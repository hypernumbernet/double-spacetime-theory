"""Signed-channel numerics shared by the element papers.

The constitutive law on the unit charge length is
``sinh^2(β/√2) = 1/x`` with signed ``Ω = cos β`` and kernel
``v(x) = (1-Ω^4)/4``. Polyhedron vertices, Slater overlaps, and the
element-specific inputs of the empty-core metal stay in the element tests.
"""

from __future__ import annotations

import math
from collections.abc import Callable

import numpy as np

from calc.constants import Codata2018
from calc.core import SQRT2
from calc.numerics import brent_root, golden_minimize

Number = float


def beta(u: Number) -> Number:
    """Field angle from ``sinh^2(β/√2) = u``."""
    return SQRT2 * math.asinh(math.sqrt(u))


def pair_potential(x: Number) -> Number:
    """Dimensionless kernel ``v(x) = ℓ_E V_1(ℓ_E x)``."""
    omega = math.cos(beta(1.0 / x))
    om2 = omega * omega
    return (1.0 - om2 * om2) * 0.25


def pair_potential_prime(x: Number) -> Number:
    """Radial derivative ``dv/dx``."""
    u = 1.0 / x
    angle = beta(u)
    omega = math.cos(angle)
    dv_du = (omega * omega * omega) * math.sin(angle) / (SQRT2 * math.sqrt(u * (1.0 + u)))
    return dv_du * (-u * u)


def _vec_pair_potential(x: np.ndarray) -> np.ndarray:
    ang = SQRT2 * np.arcsinh(np.sqrt(1.0 / x))
    om2 = np.cos(ang) ** 2
    return (1.0 - om2 * om2) * 0.25


def _vec_pair_potential_prime(x: np.ndarray) -> np.ndarray:
    u = 1.0 / x
    ang = SQRT2 * np.arcsinh(np.sqrt(u))
    om = np.cos(ang)
    dv_du = (om * om * om) * np.sin(ang) / (SQRT2 * np.sqrt(u * (1.0 + u)))
    return -dv_du * (u * u)


def brent(func: Callable[[float], float], left: float, right: float) -> float:
    """Root of a sign-changing continuous function on ``[left, right]``."""
    try:
        return brent_root(func, left, right, tol=1e-12)
    except ValueError as exc:
        raise AssertionError(f"no root on [{left}, {right}]") from exc


def golden_min(func: Callable[[float], float], left: float, right: float) -> float:
    """Minimize a unimodal function on ``[left, right]``."""
    xm, _ = golden_minimize(func, left, right, tol=1e-12)
    return xm


def coulomb_groups(chords: list[tuple[int, float]]) -> float:
    """Far-field pair sum ``Σ m_d / d``."""
    return sum(mult / length for mult, length in chords)


def coulomb_lengths(lengths: list[float]) -> float:
    """Far-field pair sum of individual chord lengths."""
    if len(lengths) > 32:
        return float(np.sum(1.0 / np.asarray(lengths, dtype=float)))
    return sum(1.0 / length for length in lengths)


def pair_lengths(points: list[tuple[float, float, float]]) -> list[float]:
    """All unordered pairwise distances of a point set."""
    n = len(points)
    if n >= 16:
        arr = np.asarray(points, dtype=float)
        sq = np.einsum("ij,ij->i", arr, arr)
        dist2 = np.maximum(0.0, sq[:, None] + sq[None, :] - 2.0 * (arr @ arr.T))
        return np.sqrt(dist2[np.triu_indices(n, 1)]).tolist()
    lengths: list[float] = []
    for i, pi in enumerate(points):
        for pj in points[i + 1 :]:
            lengths.append(math.dist(pi, pj))
    return lengths


def bipyramid_chords(n_eq: int) -> list[tuple[int, float]]:
    """Closed chords of an ``n_eq``-gonal bipyramid on the unit sphere.

    Equatorial steps run through ``j = 1, …, floor((n-1)/2)``. An even polygon
    replaces the final step by ``n/2`` diameters of length 2.
    """
    chords = [(1, 2.0), (2 * n_eq, SQRT2)]
    last = n_eq // 2
    for step in range(1, last):
        chords.append((n_eq, 2 * math.sin(step * math.pi / n_eq)))
    if n_eq % 2 == 0:
        chords.append((n_eq // 2, 2.0))
    else:
        chords.append((n_eq, 2 * math.sin(last * math.pi / n_eq)))
    return chords


def energy_groups(x: float, chords: list[tuple[int, float]], z: int) -> float:
    """Dimensionless energy of a common-radius chord list around charge ``z``."""
    return -(z**2) * pair_potential(x) + sum(
        mult * pair_potential(length * x) for mult, length in chords
    )


def balance_groups(x: float, chords: list[tuple[int, float]], z: int) -> float:
    """Radial force whose zero is the breathing stationary point."""
    return -(z**2) * pair_potential_prime(x) + sum(
        mult * length * pair_potential_prime(length * x) for mult, length in chords
    )


def energy_lengths(x: float, lengths: list[float], z: int) -> float:
    if len(lengths) > 32:
        arr = np.asarray(lengths, dtype=float)
        return -(z**2) * pair_potential(x) + float(np.sum(_vec_pair_potential(arr * x)))
    return -(z**2) * pair_potential(x) + sum(pair_potential(length * x) for length in lengths)


def balance_lengths(x: float, lengths: list[float], z: int) -> float:
    if len(lengths) > 32:
        arr = np.asarray(lengths, dtype=float)
        return -(z**2) * pair_potential_prime(x) + float(np.sum(arr * _vec_pair_potential_prime(arr * x)))
    return -(z**2) * pair_potential_prime(x) + sum(
        length * pair_potential_prime(length * x) for length in lengths
    )


def breathing_groups(
    chords: list[tuple[int, float]],
    z: int,
    *,
    left: float = 1.02,
    right: float = 1.25,
    step: float = 1e-5,
) -> tuple[float, float, float, float]:
    """Return ``(x_*, energy, curvature, shortest chord)`` of the outer well."""
    if len(chords) > 16:
        mults = np.array([m for m, _ in chords], dtype=float)
        lens = np.array([d for _, d in chords], dtype=float)
        z2 = float(z * z)

        def _bal(x: float) -> float:
            return -z2 * pair_potential_prime(x) + float(np.sum(mults * lens * _vec_pair_potential_prime(lens * x)))

        def _eng(x: float) -> float:
            return -z2 * pair_potential(x) + float(np.sum(mults * _vec_pair_potential(lens * x)))

        root = brent(_bal, left, right)
        energy = _eng(root)
        curv = (_eng(root + step) - 2.0 * energy + _eng(root - step)) / (step * step)
        shortest = float(np.min(lens)) * root
        return root, energy, curv, shortest
    root = brent(lambda x: balance_groups(x, chords, z), left, right)
    energy = energy_groups(root, chords, z)
    curv = (
        energy_groups(root + step, chords, z) - 2 * energy + energy_groups(root - step, chords, z)
    ) / step**2
    shortest = min(length for _, length in chords) * root
    return root, energy, curv, shortest


def two_shell_energy(
    ra: float,
    re: float,
    z: int,
    n_eq: int,
    equatorial: list[tuple[int, float]],
) -> float:
    """Energy of two axial charges and an equatorial polygon.

    ``equatorial`` lists ``(multiplicity, chord / R_e)``. The axial–equatorial
    separation is ``√(R_a²+R_e²)`` and the axial pair sits at ``2 R_a``.
    """
    separation = math.hypot(ra, re)
    energy = -z * (2.0 * pair_potential(ra) + n_eq * pair_potential(re))
    energy += pair_potential(2.0 * ra) + (2 * n_eq) * pair_potential(separation)
    energy += sum(mult * pair_potential(length * re) for mult, length in equatorial)
    return energy


def two_shell_minimum(
    z: int,
    n_eq: int,
    equatorial: list[tuple[int, float]],
    *,
    left: float = 0.7,
    right: float = 1.6,
    rounds: int = 24,
) -> tuple[float, float, float]:
    """Return ``(R_a, R_e, energy)`` of the outer two-radius well."""
    axial = equatorial_radius = 1.1
    for _ in range(rounds):
        axial = golden_min(
            lambda radius, equatorial_radius=equatorial_radius: two_shell_energy(
                radius, equatorial_radius, z, n_eq, equatorial
            ),
            left,
            right,
        )
        equatorial_radius = golden_min(
            lambda radius, axial=axial: two_shell_energy(axial, radius, z, n_eq, equatorial),
            left,
            right,
        )
    return axial, equatorial_radius, two_shell_energy(axial, equatorial_radius, z, n_eq, equatorial)


def breathing_lengths(
    lengths: list[float],
    z: int,
    *,
    left: float = 1.02,
    right: float = 1.25,
    step: float = 1e-5,
) -> tuple[float, float, float, float]:
    arr = np.asarray(lengths, dtype=float)
    z2 = float(z * z)

    def _bal(x: float) -> float:
        return -z2 * pair_potential_prime(x) + float(np.sum(arr * _vec_pair_potential_prime(arr * x)))

    def _eng(x: float) -> float:
        return -z2 * pair_potential(x) + float(np.sum(_vec_pair_potential(arr * x)))

    root = brent(_bal, left, right)
    energy = _eng(root)
    curv = (_eng(root + step) - 2.0 * energy + _eng(root - step)) / (step * step)
    shortest = float(np.min(arr)) * root
    return root, energy, curv, shortest


def secular_lower(h11: float, h22: float, h12_sq: float) -> float:
    """Lower eigenvalue of a real 2×2 matrix with off-diagonal square ``h12_sq``."""
    half = 0.5 * (h11 + h22)
    disc = math.sqrt((0.5 * (h11 - h22)) ** 2 + h12_sq)
    return half - disc


def secular_upper(h11: float, h22: float, h12_sq: float) -> float:
    half = 0.5 * (h11 + h22)
    disc = math.sqrt((0.5 * (h11 - h22)) ** 2 + h12_sq)
    return half + disc


def dirac_binding(codata: Codata2018, z: int, eta: float, n: int, j: float) -> float:
    """Reduced-mass point-nucleus Dirac binding energy in eV."""
    za = z * codata.alpha
    radical = math.sqrt((j + 0.5) ** 2 - za**2)
    denom = n - j - 0.5 + radical
    mc2 = codata.me * eta * codata.c_light**2 / codata.e_charge
    return mc2 * (1.0 - 1.0 / math.sqrt(1.0 + (za / denom) ** 2))


def hc_ev_nm(codata: Codata2018) -> float:
    """``hc`` in eV·nm."""
    return codata.h_planck * codata.c_light / codata.e_charge * 1e9


def bare_nucleus(
    codata: Codata2018,
    mass_u: float,
    z: int,
    binding_ev: float,
) -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for a bare nucleus.

    ``mass_u`` is the atomic mass in u and ``binding_ev`` is the total
    electronic binding energy restored as a mass equivalent. Both are inputs
    to the mass formula; the returned scales are what the tests check.
    """
    mass = (
        mass_u * codata.u_amu
        - z * codata.me
        + binding_ev * codata.e_charge / codata.c_light**2
    )
    ratio = mass / codata.me
    eta = 1.0 / (1.0 + codata.me / mass)
    ha = codata.hartree_ev * eta
    return ratio, eta, ha, ha / 2.0


def hydrogenic_shifts(ry: float, eta: float, z: int, ell_over_a0: float) -> tuple[float, float]:
    """Return ``(δE_1s, δE_2s-δE_2p)`` in eV from the first-order pair shift."""
    factor = ell_over_a0 * eta
    amp = (z**3) * ry * factor
    return 8.0 * amp, (2.0 / 3.0) * amp


def comparison_lower(binding: float, z: int, eta: float, ell_over_a0: float) -> tuple[float, float]:
    """Return ``(pw, upward shift)`` of the Temple--Weinstein comparison bound.

    ``binding`` is the positive Coulomb binding ``Z^2 Ry_μ`` in eV.
    """
    probability = 1.0 - 5.0 * math.exp(-2.0)
    weight = 2.0 * z * eta * ell_over_a0
    pw = probability * weight
    lower = binding * (pw - probability * (1.0 - probability) * weight**2 / (0.75 - pw))
    return pw, lower


def _exchange_madelung(valence: int, madelung: float) -> tuple[float, float]:
    kinetic = 0.3 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0)
    exchange = (3.0 / (4.0 * math.pi)) * (9.0 * math.pi / 4.0) ** (1.0 / 3.0)
    exchange += madelung * (valence ** (2.0 / 3.0)) / 2.0
    return kinetic, exchange


def empty_core(rs: float, rc: float, valence: int, madelung: float) -> float:
    """Ashcroft empty-core energy per conduction electron, in Hartree.

    ``rs`` and ``rc`` are in units of ``a_0``. ``valence = 1`` recovers the
    BCC sodium form with the Madelung constant standing alone.
    """
    kinetic, exchange = _exchange_madelung(valence, madelung)
    return kinetic / rs**2 - exchange / rs + 1.5 * rc**2 / rs**3 - 0.44 / (rs + 7.8)


def empty_core_prime(rs: float, rc: float, valence: int, madelung: float) -> float:
    kinetic, exchange = _exchange_madelung(valence, madelung)
    return -2 * kinetic / rs**3 + exchange / rs**2 - 4.5 * rc**2 / rs**4 + 0.44 / (rs + 7.8) ** 2


def empty_core_second(rs: float, rc: float, valence: int, madelung: float) -> float:
    kinetic, exchange = _exchange_madelung(valence, madelung)
    return 6 * kinetic / rs**4 - 2 * exchange / rs**3 + 18 * rc**2 / rs**5 - 0.88 / (rs + 7.8) ** 3


def bulk_modulus_gpa(codata: Codata2018, rs: float, second: float) -> float:
    """``B_0 = E''(r_s) / (12 π r_s)`` converted from Hartree per ``a_0^3`` to GPa."""
    hartree_per_a03 = codata.hartree_j / codata.a0**3
    return second / (12.0 * math.pi * rs) * hartree_per_a03 / 1e9


def rotor_cm(codata: Codata2018, inertia_kg_m2: float) -> float:
    """Rigid-rotor ``B`` in cm^-1 from an inertia in kg·m^2."""
    return codata.h_planck / (8.0 * math.pi**2 * codata.c_light * inertia_kg_m2) / 100.0
