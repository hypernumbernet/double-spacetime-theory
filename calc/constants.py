"""Observational inputs loaded from ``data/`` (SSOT).

Policy (Phase 2): Python reads ``data/*.toml`` directly. ``scripts/emit_data.py``
continues to generate Lean and TeX only; it does **not** emit this module.
Derived scales (Bohr ``a0``, Hartree, ``ℓ_Q``, ``L_U``, ``Λ_eff``, …) are
computed here from the inputs and are never second-copied into ``data/``.
"""

from __future__ import annotations

import math
import tomllib
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CODATA_PATH = ROOT / "data" / "codata2018.toml"
COSMOLOGY_PATH = ROOT / "data" / "cosmology.toml"
NIST_DIR = ROOT / "data" / "nist"
IONIZATION_PATH = ROOT / "data" / "ionization.toml"

# IAU 2012 astronomical unit (m). One parsec is ``648000/π`` AU (IAU 2015).
AU_M = 149_597_870_700.0


def _f(token: str) -> float:
    return float(token)


@dataclass(frozen=True)
class Codata2018:
    """CODATA 2018 observational inputs and derived SI / atomic scales."""

    me: float
    mp: float
    hbar: float
    h_planck: float
    c_light: float
    alpha: float
    alpha_inv: float
    e_charge: float
    k_b: float
    n_a: float
    mu_0: float
    u_amu: float
    rydberg_cm: float
    G: float

    @property
    def a0(self) -> float:
        """Bohr radius ``ħ / (m_e c α)`` (m)."""
        return self.hbar / (self.me * self.c_light * self.alpha)

    @property
    def hartree_j(self) -> float:
        """Hartree energy in joules."""
        return self.me * (self.alpha * self.c_light) ** 2

    @property
    def hartree_ev(self) -> float:
        """Hartree energy in eV."""
        return self.hartree_j / self.e_charge

    @property
    def rydberg_ev(self) -> float:
        """Infinite-mass Rydberg in eV."""
        return self.hartree_ev / 2.0

    @property
    def ell_compton(self) -> float:
        """Reduced Compton wavelength ``ħ / (m_e c)`` (m)."""
        return self.hbar / (self.me * self.c_light)

    @property
    def ell_planck(self) -> float:
        """Planck length ``√(ħ G / c³)`` (m). Observational ``G`` enters here."""
        return (self.hbar * self.G / self.c_light**3) ** 0.5

    @property
    def ell_q(self) -> float:
        """DST parameter-free charge spacetime length ``ℓ_Q = √α ℓ_P`` (m)."""
        return self.alpha**0.5 * self.ell_planck

    @property
    def lambda_q(self) -> float:
        """``λ_Q = ℓ_Q / a₀`` (dimensionless)."""
        return self.ell_q / self.a0


def mpc_m() -> float:
    """One megaparsec in metres (IAU parsec × 10⁶)."""
    return 1e6 * (648_000.0 / math.pi) * AU_M


def gpc_m() -> float:
    """One gigaparsec in metres."""
    return 1e3 * mpc_m()


@dataclass(frozen=True)
class CosmologyInputs:
    """Paper calibration for galactic acceleration and late-time expansion.

    ``a_gal`` is the galactic acceleration scale (m s⁻²). It is not the Bohr
    radius :attr:`Codata2018.a0`. ``L_U`` and ``Λ_eff`` are derived and are
    not stored in ``data/cosmology.toml``.
    """

    a_gal: float
    h0_km_s_mpc: float
    omega_lambda: float

    @property
    def h0_si(self) -> float:
        """``H_0`` in s⁻¹. ``h0_km_s_mpc`` is in km s⁻¹ Mpc⁻¹."""
        return self.h0_km_s_mpc * 1_000.0 / mpc_m()

    def l_u(self, c: float) -> float:
        """``L_U = c / (√Ω_Λ H_0)`` in metres.

        ``c`` is the CODATA speed of light (m s⁻¹).
        """
        if c <= 0.0:
            raise ValueError("l_u requires c > 0")
        if self.omega_lambda <= 0.0 or self.h0_si <= 0.0:
            raise ValueError("l_u requires Ω_Λ > 0 and H_0 > 0")
        return c / (math.sqrt(self.omega_lambda) * self.h0_si)

    def lambda_eff(self, c: float) -> float:
        """``Λ_eff = 3 / L_U²`` in m⁻²."""
        return 3.0 / self.l_u(c) ** 2


@dataclass(frozen=True)
class NistQuantity:
    """One NIST / literature reference row from ``data/nist/*.toml``."""

    id: str
    ion: str
    quantity: str
    value: float
    unit: str
    kind: str
    cite: str


@dataclass(frozen=True)
class IonizationRow:
    """One DST-vs-reference ionization / affinity comparison row.

    ``dst`` is a theory-side result; ``ref`` points at an observational
    ``NistQuantity`` id. Tests must not treat ``ref`` values as derived.
    """

    z: int
    element: str
    ion: str
    quantity: str
    dst: float
    method: str
    ref: str
    summary: bool


@lru_cache(maxsize=1)
def load_codata() -> Codata2018:
    raw = tomllib.loads(CODATA_PATH.read_text(encoding="utf-8"))["input"]
    return Codata2018(
        me=_f(raw["me"]),
        mp=_f(raw["mp"]),
        hbar=_f(raw["hbar"]),
        h_planck=_f(raw["h_planck"]),
        c_light=_f(raw["c_light"]),
        alpha=_f(raw["alpha"]),
        alpha_inv=_f(raw["alpha_inv"]),
        e_charge=_f(raw["e_charge"]),
        k_b=_f(raw["k_b"]),
        n_a=_f(raw["n_a"]),
        mu_0=_f(raw["mu_0"]),
        u_amu=_f(raw["u_amu"]),
        rydberg_cm=_f(raw["rydberg_cm"]),
        G=_f(raw["G"]),
    )


@lru_cache(maxsize=1)
def load_cosmology() -> CosmologyInputs:
    raw = tomllib.loads(COSMOLOGY_PATH.read_text(encoding="utf-8"))["input"]
    return CosmologyInputs(
        a_gal=_f(raw["a_gal"]),
        h0_km_s_mpc=_f(raw["h0_km_s_mpc"]),
        omega_lambda=_f(raw["omega_lambda"]),
    )


@lru_cache(maxsize=1)
def load_nist() -> dict[str, NistQuantity]:
    refs: dict[str, NistQuantity] = {}
    for path in sorted(NIST_DIR.glob("*.toml")):
        for quantity in tomllib.loads(path.read_text(encoding="utf-8"))["quantity"]:
            qid = quantity["id"]
            refs[qid] = NistQuantity(
                id=qid,
                ion=quantity["ion"],
                quantity=quantity["quantity"],
                value=_f(quantity["value"]),
                unit=quantity["unit"],
                kind=quantity["kind"],
                cite=quantity["cite"],
            )
    return refs


@lru_cache(maxsize=1)
def load_ionization_rows() -> tuple[IonizationRow, ...]:
    raw = tomllib.loads(IONIZATION_PATH.read_text(encoding="utf-8"))["row"]
    return tuple(
        IonizationRow(
            z=int(row["z"]),
            element=row["element"],
            ion=row["ion"],
            quantity=row["quantity"],
            dst=_f(row["dst"]),
            method=row["method"],
            ref=row["ref"],
            summary=bool(row["summary"]),
        )
        for row in raw
    )


def ionization_rows_for(element: str) -> tuple[IonizationRow, ...]:
    return tuple(row for row in load_ionization_rows() if row.element == element)
