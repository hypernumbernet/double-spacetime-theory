"""Exact rational Hylleraas two-electron variational engine (Z = 2..84).

Mirrors the exact rational ``(s, t, u)`` integral algebra formalized in
``DoubleSpacetimeTheory/ElectronShell/HeliumSpectrum.lean`` and reads the
single-source-of-truth witness lists directly from ``data/hylleraas.toml``.

Coordinates & units (atomic units, ``ħ = m_e = e = 1``):
  * ``s = k (r₁ + r₂)``, ``t = k (r₁ - r₂)``, ``u = k r₁₂`` with variational
    exponential scale ``k > 0``.
  * Trial wavefunctions are ``ψ(s, t, u) = e^{-s} Σ_i c_i s^{a_i} t^{b_i} u^{c_i}``
    on the standard 1-, 3-, and 6-term bases:
      - 1-term: ``(1)``
      - 3-term: ``(1, u, t²)``
      - 6-term: ``(1, u, t², s, s², u²)``
  * All unscaled quadratic forms ``S`` (overlap), ``T`` (kinetic), ``V`` (potential),
    ``MP`` (mass-polarization gradient form), ``R²`` (``r₁² + r₂²``), ``U²`` (``r₁₂²``),
    and ``S₁`` (``r₁ + r₂``) are computed in exact ``fractions.Fraction`` arithmetic.
"""

from __future__ import annotations

import math
import tomllib
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

from calc.constants import ROOT

HYLLERAAS_PATH = ROOT / "data" / "hylleraas.toml"

Monomial = tuple[int, int, int]
HyllPoly = list[tuple[Fraction, int, int, int]]

BASIS_1: tuple[Monomial, ...] = ((0, 0, 0),)
BASIS_3: tuple[Monomial, ...] = ((0, 0, 0), (0, 0, 1), (0, 2, 0))
BASIS_6: tuple[Monomial, ...] = (
    (0, 0, 0),
    (0, 0, 1),
    (0, 2, 0),
    (1, 0, 0),
    (2, 0, 0),
    (0, 0, 2),
)

_W_VOL: HyllPoly = [(Fraction(1), 2, 0, 1), (Fraction(-1), 0, 2, 1)]
_W_SU: HyllPoly = [(Fraction(1), 1, 0, 2), (Fraction(-1), 1, 2, 0)]
_W_TU: HyllPoly = [(Fraction(1), 2, 1, 0), (Fraction(-1), 0, 1, 2)]
_W_R2: HyllPoly = [(Fraction(1, 2), 4, 0, 1), (Fraction(-1, 2), 0, 4, 1)]
_W_U2: HyllPoly = [(Fraction(1), 2, 0, 3), (Fraction(-1), 0, 2, 3)]
_W_S1: HyllPoly = [(Fraction(1), 3, 0, 1), (Fraction(-1), 1, 2, 1)]
_W_MP1: HyllPoly = [
    (Fraction(1), 2, 0, 1),
    (Fraction(1), 0, 2, 1),
    (Fraction(-2), 0, 0, 3),
]


@lru_cache(maxsize=2048)
def hyll_int(a: int, b: int, c: int) -> Fraction:
    """Exact rational Hylleraas master integral ``I(a, b, c)``.

    ``I(a, b, c) = ∫₀^∞ ds e^{-2s} s^a ∫₀^s du u^c ∫_{-u}^u dt t^b``.
    """
    if b % 2 == 1:
        return Fraction(0)
    return (
        Fraction(2, b + 1)
        * Fraction(1, b + c + 2)
        * Fraction(math.factorial(a + b + c + 2), 1 << (a + b + c + 3))
    )


def _poly_mul(p: HyllPoly, q: HyllPoly) -> HyllPoly:
    return [
        (v1 * v2, a1 + a2, b1 + b2, c1 + c2)
        for v1, a1, b1, c1 in p
        for v2, a2, b2, c2 in q
    ]


def _poly_scale(k: Fraction, p: HyllPoly) -> HyllPoly:
    return [(k * v, a, b, c) for v, a, b, c in p]


def _poly_int(p: HyllPoly) -> Fraction:
    total = Fraction(0)
    for v, a, b, c in p:
        total += v * hyll_int(a, b, c)
    return total


def _deriv_s(a: int, b: int, c: int) -> HyllPoly:
    if a == 0:
        return [(Fraction(-1), a, b, c)]
    return [(Fraction(-1), a, b, c), (Fraction(a), a - 1, b, c)]


def _deriv_t(a: int, b: int, c: int) -> HyllPoly:
    if b == 0:
        return []
    return [(Fraction(b), a, b - 1, c)]


def _deriv_u(a: int, b: int, c: int) -> HyllPoly:
    if c == 0:
        return []
    return [(Fraction(c), a, b, c - 1)]


@lru_cache(maxsize=512)
def kinetic_entry(bi: Monomial, bj: Monomial) -> Fraction:
    """Kinetic-energy matrix element ``(1/2) ∫ (∇₁ψ_i·∇₁ψ_j + ∇₂ψ_i·∇₂ψ_j) dV / π²``."""
    a1, b1, c1 = bi
    a2, b2, c2 = bj
    dsi, dti, dui = _deriv_s(a1, b1, c1), _deriv_t(a1, b1, c1), _deriv_u(a1, b1, c1)
    dsj, dtj, duj = _deriv_s(a2, b2, c2), _deriv_t(a2, b2, c2), _deriv_u(a2, b2, c2)
    t1 = _poly_mul(dsi, dsj) + _poly_mul(dti, dtj) + _poly_mul(dui, duj)
    t2 = _poly_mul(dsi, duj) + _poly_mul(dui, dsj)
    t3 = _poly_mul(dti, duj) + _poly_mul(dui, dtj)
    return _poly_int(_poly_mul(_W_VOL, t1) + _poly_mul(_W_SU, t2) + _poly_mul(_W_TU, t3))


@lru_cache(maxsize=512)
def mass_pol_entry(bi: Monomial, bj: Monomial) -> Fraction:
    """Mass-polarization matrix element ``∫ (∇₁ψ_i · ∇₂ψ_j) dV / π²``."""
    a1, b1, c1 = bi
    a2, b2, c2 = bj
    dsi, dti, dui = _deriv_s(a1, b1, c1), _deriv_t(a1, b1, c1), _deriv_u(a1, b1, c1)
    dsj, dtj, duj = _deriv_s(a2, b2, c2), _deriv_t(a2, b2, c2), _deriv_u(a2, b2, c2)
    p1 = _poly_mul(dsi, dsj) + _poly_scale(Fraction(-1), _poly_mul(dti, dtj))
    p2 = _poly_mul(dsi, duj) + _poly_mul(dui, dsj)
    p3 = _poly_mul(dti, duj) + _poly_mul(dui, dtj)
    p4 = _poly_mul(dui, duj)
    return _poly_int(
        _poly_mul(_W_MP1, p1)
        + _poly_scale(Fraction(-1), _poly_mul(_W_SU, p2))
        + _poly_scale(Fraction(-1), _poly_mul(_W_TU, p3))
        + _poly_scale(Fraction(-1), _poly_mul(_W_VOL, p4))
    )


def _weighted_entry(w: HyllPoly, bi: Monomial, bj: Monomial) -> Fraction:
    a = bi[0] + bj[0]
    b = bi[1] + bj[1]
    c = bi[2] + bj[2]
    return _poly_int([(v, wa + a, wb + b, wc + c) for v, wa, wb, wc in w])


def _quad_form(
    basis: tuple[Monomial, ...],
    coeffs: tuple[Fraction, ...],
    entry_fn,
) -> Fraction:
    total = Fraction(0)
    for bi, ci in zip(basis, coeffs):
        for bj, cj in zip(basis, coeffs):
            total += ci * cj * entry_fn(bi, bj)
    return total


@dataclass(frozen=True)
class HylleraasSeries:
    """One witness entry from ``data/hylleraas.toml``."""

    name: str
    z: int
    basis: str
    terms: tuple[Fraction, ...]


@dataclass(frozen=True)
class HylleraasWitness:
    """Exact rational Hylleraas expectation values for a two-electron ion ``Z``."""

    z: int
    basis: str
    coeffs: tuple[Fraction, ...]
    overlap: Fraction
    kinetic: Fraction
    potential: Fraction
    mass_pol_raw: Fraction
    r2_raw: Fraction
    u2_raw: Fraction
    s1_raw: Fraction

    @property
    def scale_k(self) -> Fraction:
        """Virial-optimal exponential scale ``k_* = -V / (2 T)``."""
        return -self.potential / (2 * self.kinetic)

    @property
    def energy_ha(self) -> Fraction:
        """Exact virial-scaled infinite-mass energy ``E_* = -V² / (4 T S)`` (Ha)."""
        return -(self.potential * self.potential) / (4 * self.kinetic * self.overlap)

    @property
    def p1_dot_p2_au(self) -> Fraction:
        """Expectation ``⟨p₁·p₂⟩ = (MP / S) · k_*²`` (a.u.).

        In the paper convention ``ΔE_MP = +(m_e / M) ⟨p₁·p₂⟩ Ha_μ`` for ionization
        energy (positive mass-polarization increase of ``I_{Z-1}`` when ``MP > 0``).
        """
        k = self.scale_k
        return (self.mass_pol_raw / self.overlap) * k * k

    @property
    def r1_sq_plus_r2_sq(self) -> Fraction:
        """Expectation ``⟨r₁² + r₂²⟩ = (R² / S) / k_*²`` (``a_0²``)."""
        k = self.scale_k
        return (self.r2_raw / self.overlap) / (k * k)

    @property
    def r_rms_a0(self) -> float:
        """Single-electron root-mean-square radius ``√(⟨r₁² + r₂²⟩ / 2)`` (``a_0``)."""
        return math.sqrt(float(self.r1_sq_plus_r2_sq) / 2.0)

    @property
    def r12_rms_a0(self) -> float:
        """Inter-electronic rms separation ``√⟨r₁₂²⟩`` (``a_0``)."""
        k = self.scale_k
        return math.sqrt(float((self.u2_raw / self.overlap) / (k * k)))


def basis_for_name(basis: str) -> tuple[Monomial, ...]:
    if basis == "1":
        return BASIS_1
    if basis == "3":
        return BASIS_3
    if basis == "6":
        return BASIS_6
    raise ValueError(f"Unsupported Hylleraas basis: {basis!r} (expected '1', '3', or '6')")


def evaluate_hylleraas(
    z: int,
    coeffs: tuple[Fraction, ...],
    basis: str = "6",
) -> HylleraasWitness:
    """Evaluate all exact rational Hylleraas expectation values for charge ``z``."""
    basis_tuples = basis_for_name(basis)
    if len(coeffs) != len(basis_tuples):
        raise ValueError(f"Basis {basis!r} expects {len(basis_tuples)} terms, got {len(coeffs)}")
    w_pot: HyllPoly = [
        (Fraction(-4 * z), 1, 0, 1),
        (Fraction(1), 2, 0, 0),
        (Fraction(-1), 0, 2, 0),
    ]
    return HylleraasWitness(
        z=z,
        basis=basis,
        coeffs=coeffs,
        overlap=_quad_form(basis_tuples, coeffs, lambda bi, bj: _weighted_entry(_W_VOL, bi, bj)),
        kinetic=_quad_form(basis_tuples, coeffs, kinetic_entry),
        potential=_quad_form(basis_tuples, coeffs, lambda bi, bj: _weighted_entry(w_pot, bi, bj)),
        mass_pol_raw=_quad_form(basis_tuples, coeffs, mass_pol_entry),
        r2_raw=_quad_form(basis_tuples, coeffs, lambda bi, bj: _weighted_entry(_W_R2, bi, bj)),
        u2_raw=_quad_form(basis_tuples, coeffs, lambda bi, bj: _weighted_entry(_W_U2, bi, bj)),
        s1_raw=_quad_form(basis_tuples, coeffs, lambda bi, bj: _weighted_entry(_W_S1, bi, bj)),
    )


@lru_cache(maxsize=1)
def load_hylleraas_series() -> tuple[HylleraasSeries, ...]:
    """Load all rational Hylleraas witness lists from ``data/hylleraas.toml``."""
    raw = tomllib.loads(HYLLERAAS_PATH.read_text(encoding="utf-8"))["series"]
    return tuple(
        HylleraasSeries(
            name=entry["name"],
            z=int(entry["z"]),
            basis=str(entry["basis"]),
            terms=tuple(Fraction(tok) for tok in entry["terms"]),
        )
        for entry in raw
    )


def hylleraas_witness(z: int, basis: str = "6") -> HylleraasWitness:
    """Evaluate the SSOT rational Hylleraas witness for element ``z`` and basis ``'1'|'3'|'6'``."""
    if basis == "1":
        return evaluate_hylleraas(z, (Fraction(1),), basis="1")
    for entry in load_hylleraas_series():
        if entry.z == z and entry.basis == basis:
            return evaluate_hylleraas(z, entry.terms, basis=basis)
    raise KeyError(f"No Hylleraas witness in data/hylleraas.toml for Z={z}, basis={basis!r}")
