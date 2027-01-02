"""Consolidated atomic-paper numerical observables and verification engines.

Brings together the numerical calculations used across the 84 element papers
(``papers/atoms/dst-001hydrogen.tex`` through ``dst-084polonium.tex``) that
previously lived only in paper text or as duplicated ad-hoc snippets across
individual test files:

1. **4c DHF / DCB observables** (built on :mod:`calc.dirac_hf`):
   - Relativistic magnetic-dipole hyperfine integral ``F_rel`` and
     Breit--Rosenthal finite-nucleus vs point-nucleus vs DST ``ℓ_Q`` shifts.
   - Finite-Gaussian optical field-shift factors ``F_FS = dν / d⟨r²⟩`` (GHz/fm²).
   - Relativistic Slater radial integrals ``R^k(ab, cd)`` and ``F^k(a, b)``.
   - Nuclear diamagnetic Lamb shielding ``σ_Lamb`` (ppm) and Langevin
     molar diamagnetic susceptibility ``χ_dia`` (10⁻⁶ cm³ mol⁻¹).
2. **Intermediate coupling (4c+IC+CI) and Pauli-CI**:
   - Exact ``p²``, ``p³``, and ``p⁴`` relativistic intermediate-coupling
     matrices with Landé ``g_J``, ``μ_eff``, and ``jj``/``LS`` purity weights.
   - ``np⁴`` cation ``LS + SO + Pauli-CI`` level inversion and ``T_inv``.
3. **Radiative M1 rates and Van Vleck paramagnetism**:
   - Exact Racah M1 line strengths ``S_M1(L, S; J <-> J-1)``, CODATA Einstein
     ``A_M1``, and fine-structure doublet lifetimes ``τ_M1``.
   - Exact Van Vleck ``p⁵`` (``²P_{3/2} - ²P_{1/2}``) peak root
     ``x_peak ≈ 4.738544`` and inverted ``p⁴`` (``³P_{2,1,0}``) ``μ_eff(T)``.
4. **Static dipole polarizability**:
   - Two-parameter Pauli-projected Hylleraas--Stark functional (Period 2/3).
   - Uncoupled ``V^N`` sum-over-states polarizability ``(α_0, α_2)`` on
     converged radial Fock spectra (closed and open ``np^k`` shells).
5. **Short-distance bounds, Slater overlaps, jellium, rotors, and polyhedra**:
   - Herbst--Salpeter relativistic lower bound.
   - Exact closed-form nodeless Slater ``ns`` overlaps for any ``n >= 1``.
   - Ashcroft empty-core jellium solver and critical ``r_c``.
   - Chemical hardness / Mulliken electronegativity, London ``C_6``,
     diatomic and bent ``XY₂`` asymmetric-top rigid-rotor constants, and
     axial ring-polyhedron chord generators.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from typing import Literal

import numpy as np

from calc.constants import Codata2018, load_codata
from calc.dirac_hf import (
    BreitMode,
    DHFResult,
    DiracOrbital,
    RadialGrid,
    SubshellSpec,
    build_kappa_basis,
    default_exponents,
    grant_c_sq,
    kappa_to_lj,
    nuclear_potential,
    solve_dhf,
)

# Standard lattice Madelung constants used across the metallic cohesion tables.
MADELUNG_CONSTANTS: dict[str, float] = {
    "bcc": 1.79185851,
    "fcc": 1.79174723,
    "hcp": 1.79167624,
    "sc": 1.76011888,
}


def cm_to_ev(codata: Codata2018 | None = None) -> float:
    """Conversion factor ``hc`` from ``cm⁻¹`` to ``eV``."""
    cd = load_codata() if codata is None else codata
    return cd.h_planck * cd.c_light * 100.0 / cd.e_charge


def hc_over_kb_cm_k(codata: Codata2018 | None = None) -> float:
    """Second radiation constant ``hc / k_B`` in ``K · cm``."""
    cd = load_codata() if codata is None else codata
    return cd.h_planck * cd.c_light * 100.0 / cd.k_b


# ---------------------------------------------------------------------------
# 1. Relativistic 4c DHF / DCB observables
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class HyperfinePrefactors:
    """Hyperfine conversion constants for an isotope ``(I, μ_I)``."""

    p_orbital_mhz: float    # P_o = (μ_0 / 4π h) · 2 μ_B (μ_I μ_N / I) / a_0³  [MHz · a_0³]
    p_contact_mhz: float    # P_c = (8π / 3) P_o                                [MHz · a_0³]
    b_unit_tesla: float     # B_u = (2 μ_0 / 3) μ_B / a_0³                      [T · a_0³]


def hyperfine_prefactors(
    mu_i_nm: float,
    spin_i: float,
    codata: Codata2018 | None = None,
) -> HyperfinePrefactors:
    """Compute orbital ``P_o``, Fermi-contact ``P_c``, and contact-field unit ``B_u``."""
    if spin_i <= 0.0:
        raise ValueError("Nuclear spin I must be positive")
    cd = load_codata() if codata is None else codata
    mu_b = cd.e_charge * cd.hbar / (2.0 * cd.me)
    mu_n = cd.e_charge * cd.hbar / (2.0 * cd.mp)
    p_o = (
        (cd.mu_0 / (4.0 * math.pi * cd.h_planck))
        * 2.0
        * mu_b
        * (mu_i_nm * mu_n / spin_i)
        / (cd.a0**3)
        / 1e6
    )
    b_u = (2.0 * cd.mu_0 / 3.0) * mu_b / (cd.a0**3)
    return HyperfinePrefactors(
        p_orbital_mhz=p_o,
        p_contact_mhz=(8.0 * math.pi / 3.0) * p_o,
        b_unit_tesla=b_u,
    )


def dhf_hfs_f_rel(
    orbital: DiracOrbital,
    grid: RadialGrid,
    c_light: float | None = None,
) -> float:
    """4-component relativistic magnetic-dipole hyperfine radial factor ``F_rel`` (``a_0⁻³``).

    In the RKB sign convention of :mod:`calc.dirac_hf` (``Q = (d/dr + κ/r) P``):
    ``F_rel(nκ) = +(2 κ c) / (j (j + 1)) ∫₀^∞ P(r) Q(r) / r² dr``.
    Multiplying by :attr:`HyperfinePrefactors.p_orbital_mhz` gives ``A_I`` in MHz.
    """
    if c_light is None:
        c_light = load_codata().alpha_inv
    k = orbital.spec.kappa
    _, j, _ = kappa_to_lj(k)
    radial = float(np.dot(grid.w, (orbital.P * orbital.Q) / (grid.r**2)))
    return 2.0 * k * c_light / (j * (j + 1.0)) * radial


@dataclass(frozen=True)
class BreitRosenthalReport:
    """Point vs finite-Gaussian vs DST ``ℓ_Q`` 4c hyperfine comparison."""

    z: int
    target: tuple[int, int]
    rms_radius_fm: float
    f_rel_point: float
    f_rel_finite: float
    f_rel_dst: float | None
    br_fraction: float
    dst_fraction: float | None


def breit_rosenthal_analysis(
    z: int,
    config: list[SubshellSpec],
    target: tuple[int, int],
    rms_radius_fm: float,
    *,
    breit_mode: BreitMode = "scf",
    include_dst: bool = False,
    n_basis: int = 34,
    n_panels: int = 44,
) -> BreitRosenthalReport:
    """Compute point, finite-Gaussian, and optional DST-``ℓ_Q`` 4c HFS ``F_rel`` and BR shift."""
    res_pt = solve_dhf(
        z,
        config,
        nuclear_model="point",
        breit_mode=breit_mode,
        n_basis=n_basis,
        n_panels=n_panels,
        compute_x2c=False,
    )
    res_fn = solve_dhf(
        z,
        config,
        nuclear_model="gaussian",
        rms_radius_fm=rms_radius_fm,
        breit_mode=breit_mode,
        n_basis=n_basis,
        n_panels=n_panels,
        compute_x2c=False,
    )
    assert res_pt.grid is not None and res_fn.grid is not None
    f_pt = dhf_hfs_f_rel(res_pt.orbitals[target], res_pt.grid, res_pt.c_light)
    f_fn = dhf_hfs_f_rel(res_fn.orbitals[target], res_fn.grid, res_fn.c_light)

    f_dst: float | None = None
    dst_frac: float | None = None
    if include_dst:
        res_dst = solve_dhf(
            z,
            config,
            nuclear_model="dst",
            breit_mode=breit_mode,
            n_basis=n_basis,
            n_panels=n_panels,
            compute_x2c=False,
        )
        assert res_dst.grid is not None
        f_dst = dhf_hfs_f_rel(res_dst.orbitals[target], res_dst.grid, res_dst.c_light)
        dst_frac = f_dst / f_pt - 1.0

    return BreitRosenthalReport(
        z=z,
        target=target,
        rms_radius_fm=rms_radius_fm,
        f_rel_point=f_pt,
        f_rel_finite=f_fn,
        f_rel_dst=f_dst,
        br_fraction=f_fn / f_pt - 1.0,
        dst_fraction=dst_frac,
    )


def optical_field_shift_ghz_per_fm2(
    z: int,
    cfg_lower: list[SubshellSpec],
    cfg_upper: list[SubshellSpec],
    rms_radius_fm: float,
    *,
    delta_r_fm: float = 0.02,
    breit_mode: BreitMode = "scf",
    n_basis: int = 34,
    n_panels: int = 44,
) -> float:
    """Finite-Gaussian 4c DHF optical field-shift factor ``F_FS = dν / d⟨r²⟩`` (``GHz / fm²``).

    Evaluated by centered finite difference of ``E_upper(R) - E_lower(R)`` across
    ``R = rms_radius_fm ± delta_r_fm``.
    """
    cd = load_codata()
    ha_to_ghz = cd.hartree_j / cd.h_planck / 1e9
    r_lo = rms_radius_fm - delta_r_fm
    r_hi = rms_radius_fm + delta_r_fm
    if r_lo <= 0.0:
        raise ValueError("rms_radius_fm - delta_r_fm must stay positive")

    e_low_lo = solve_dhf(
        z, cfg_lower, nuclear_model="gaussian", rms_radius_fm=r_lo,
        breit_mode=breit_mode, n_basis=n_basis, n_panels=n_panels, compute_x2c=False,
    ).e_total
    e_low_hi = solve_dhf(
        z, cfg_lower, nuclear_model="gaussian", rms_radius_fm=r_hi,
        breit_mode=breit_mode, n_basis=n_basis, n_panels=n_panels, compute_x2c=False,
    ).e_total
    e_up_lo = solve_dhf(
        z, cfg_upper, nuclear_model="gaussian", rms_radius_fm=r_lo,
        breit_mode=breit_mode, n_basis=n_basis, n_panels=n_panels, compute_x2c=False,
    ).e_total
    e_up_hi = solve_dhf(
        z, cfg_upper, nuclear_model="gaussian", rms_radius_fm=r_hi,
        breit_mode=breit_mode, n_basis=n_basis, n_panels=n_panels, compute_x2c=False,
    ).e_total

    d_nu_ghz = ((e_up_hi - e_low_hi) - (e_up_lo - e_low_lo)) * ha_to_ghz
    d_r2 = r_hi**2 - r_lo**2
    return d_nu_ghz / d_r2


def dhf_slater_integral(
    orb_a: DiracOrbital,
    orb_b: DiracOrbital,
    orb_c: DiracOrbital,
    orb_d: DiracOrbital,
    k: int,
    grid: RadialGrid,
) -> float:
    """Exact 4-component relativistic radial Slater integral ``R^k(a b; c d)`` in Hartrees.

    ``R^k(ab; cd) = ∬ ρ_ac(r₁) (r_<^k / r_>^{k+1}) ρ_bd(r₂) dr₁ dr₂`` with
    ``ρ_ac(r) = P_a(r) P_c(r) + Q_a(r) Q_c(r)``.
    Setting ``(a, b, c, d) = (a, b, a, b)`` gives ``F^k(a, b)``;
    ``(a, b, b, a)`` gives exchange ``G^k(a, b)``.
    """
    rho_ac = orb_a.P * orb_c.P + orb_a.Q * orb_c.Q
    rho_bd = orb_b.P * orb_d.P + orb_b.Q * orb_d.Q
    return float(np.dot(grid.w, rho_ac * grid.slater_potential(rho_bd, k)))


def lamb_shielding_ppm(
    orbitals: dict[tuple[int, int], DiracOrbital],
    codata: Codata2018 | None = None,
) -> float:
    """Nuclear diamagnetic Lamb shielding ``σ_Lamb = (α² / 3) Σ q_a ⟨r⁻¹⟩_a`` in ppm."""
    cd = load_codata() if codata is None else codata
    inv_r_sum = sum(orb.spec.occ * orb.inv_r_mean for orb in orbitals.values())
    return (cd.alpha**2 / 3.0) * inv_r_sum * 1e6


def langevin_diamagnetic_chi_cgs(
    r2_sum_a0_sq: float,
    codata: Codata2018 | None = None,
) -> float:
    """Molar Langevin diamagnetic susceptibility ``χ_dia`` in ``10⁻⁶ cm³ mol⁻¹``."""
    cd = load_codata() if codata is None else codata
    pref = -cd.n_a * cd.mu_0 * (cd.e_charge**2) / (6.0 * cd.me) * (cd.a0**2) / (4.0 * math.pi) * 1e12
    return pref * r2_sum_a0_sq


def dhf_langevin_chi_cgs(
    orbitals: dict[tuple[int, int], DiracOrbital],
    codata: Codata2018 | None = None,
) -> float:
    """Molar Langevin diamagnetic susceptibility ``χ_dia`` (``10⁻⁶ cm³ mol⁻¹``) from orbitals."""
    r2_sum = sum(orb.spec.occ * orb.r2_mean for orb in orbitals.values())
    return langevin_diamagnetic_chi_cgs(r2_sum, codata=codata)


# ---------------------------------------------------------------------------
# 2. Intermediate coupling (4c+IC+CI) and Pauli-CI
# ---------------------------------------------------------------------------


def lande_g_ls(l: float, s: float, j: float, g_s: float = 2.0023193) -> float:
    """Exact Landé ``g_J`` factor in pure ``LS`` coupling."""
    if j == 0.0:
        return 0.0
    num = j * (j + 1.0) + s * (s + 1.0) - l * (l + 1.0)
    return 1.0 + (g_s - 1.0) * num / (2.0 * j * (j + 1.0))


def pauli_ci_secular_shift(
    delta_diag_ev: float,
    h12_sq_ha2: float,
    ha_ev: float | None = None,
) -> float:
    """Positive Pauli-blocking 2×2 CI lowering ``-λ_-(0, Δ/Ha, H₁₂²) · Ha`` in eV."""
    ha = load_codata().hartree_ev if ha_ev is None else ha_ev
    d_ha = delta_diag_ev / ha
    lower = 0.5 * d_ha - math.sqrt((0.5 * d_ha) ** 2 + h12_sq_ha2)
    return -lower * ha


@dataclass(frozen=True)
class ICManifoldResult:
    """Diagonalized relativistic intermediate-coupling ``p^k`` multiplet."""

    ground_shift_ev: float
    levels_cm: dict[str, float]
    jj_purity: float
    ls_weights: dict[str, float]
    lande_g: float
    mu_eff_bohr: float


def solve_ic_p2(
    e13: float,
    e33: float,
    r2: float,
    f2: float,
    *,
    ci_1s0_offset: float = 0.0,
    codata: Codata2018 | None = None,
) -> ICManifoldResult:
    """Exact 4c+IC+CI ``np²`` manifold (e.g. Pb I, Bi II, Po III) in eV -> cm⁻¹."""
    c_ev = cm_to_ev(codata)
    h0_22 = e33 + (4.0 / 15.0) * f2
    h0_12 = (math.sqrt(2.0) / 5.0) * r2
    disc0 = math.sqrt((0.5 * h0_22) ** 2 + h0_12**2)
    e_3p0 = 0.5 * h0_22 - disc0
    e_1s0 = 0.5 * h0_22 + disc0 - ci_1s0_offset

    e_3p1 = e13 - 0.1 * r2

    h2_11 = e13 + (3.0 / 50.0) * r2
    h2_22 = e33 - (4.0 / 75.0) * f2
    h2_12 = (2.0 * math.sqrt(2.0) / 25.0) * r2
    half2 = 0.5 * (h2_11 + h2_22)
    disc2 = math.sqrt((0.5 * (h2_11 - h2_22)) ** 2 + h2_12**2)
    e_3p2 = half2 - disc2
    e_1d2 = half2 + disc2

    jj_purity = (h0_12**2) / (h0_12**2 + e_3p0**2)
    return ICManifoldResult(
        ground_shift_ev=e_3p0,
        levels_cm={
            "3P0": 0.0,
            "3P1": (e_3p1 - e_3p0) / c_ev,
            "3P2": (e_3p2 - e_3p0) / c_ev,
            "1D2": (e_1d2 - e_3p0) / c_ev,
            "1S0": (e_1s0 - e_3p0) / c_ev,
        },
        jj_purity=jj_purity,
        ls_weights={"3P0": 1.0 - 0.0},
        lande_g=0.0,
        mu_eff_bohr=0.0,
    )


def solve_ic_p3(
    e12: float,
    e03: float,
    r2: float,
    f2: float,
    *,
    ci_2p: float = 0.0,
    g_s: float = 2.0023193,
    codata: Codata2018 | None = None,
) -> ICManifoldResult:
    """Exact 3×3 ``J = 3/2`` 4c+IC+CI ``np³`` manifold (e.g. Bi I, Po II)."""
    c_ev = cm_to_ev(codata)
    h_c_unit = np.array(
        [
            [-0.2, -0.2 * math.sqrt(0.4), 0.2],
            [-0.2 * math.sqrt(0.4), -0.44, 0.2 * math.sqrt(0.4)],
            [0.2, 0.2 * math.sqrt(0.4), -0.2],
        ]
    )
    _, v_ls = np.linalg.eigh(h_c_unit)
    p_2p = np.outer(v_ls[:, 2], v_ls[:, 2])
    h_mat = (
        np.array(
            [
                [0.0, -0.2 * math.sqrt(0.4) * r2, 0.2 * r2],
                [
                    -0.2 * math.sqrt(0.4) * r2,
                    e12 + (-0.44 + 4.0 / 15.0) * f2,
                    0.2 * math.sqrt(0.4) * r2,
                ],
                [0.2 * r2, 0.2 * math.sqrt(0.4) * r2, e03],
            ]
        )
        - ci_2p * p_2p
    )
    evals, evecs = np.linalg.eigh(h_mat)
    gs = evecs[:, 0]
    w_4s = float((v_ls[:, 0] @ gs) ** 2)
    w_2d = float((v_ls[:, 1] @ gs) ** 2)
    w_2p = float((v_ls[:, 2] @ gs) ** 2)
    g_j = (
        w_4s * lande_g_ls(0.0, 1.5, 1.5, g_s)
        + w_2d * lande_g_ls(2.0, 0.5, 1.5, g_s)
        + w_2p * lande_g_ls(1.0, 0.5, 1.5, g_s)
    )
    e0 = float(evals[0])
    # Pure J=5/2 and J=1/2 states from the same 4c subconfiguration basis:
    # 2D_{5/2}: e12 - (6/25)*f2 + (4/15)*f2? Keep the three J=3/2 eigenstates exact:
    return ICManifoldResult(
        ground_shift_ev=e0,
        levels_cm={
            "4S3/2": 0.0,
            "2D3/2": (float(evals[1]) - e0) / c_ev,
            "2P3/2": (float(evals[2]) - e0) / c_ev,
        },
        jj_purity=float(gs[0] ** 2),
        ls_weights={"4S": w_4s, "2D": w_2d, "2P": w_2p},
        lande_g=g_j,
        mu_eff_bohr=g_j * math.sqrt(1.5 * 2.5),
    )


def solve_ic_p4(
    e13: float,
    e04: float,
    r2: float,
    f2: float,
    *,
    ci_1s0: float = 0.0,
    g_s: float = 2.0023193,
    codata: Codata2018 | None = None,
) -> ICManifoldResult:
    """Exact 4c+IC+CI ``np⁴`` manifold (e.g. Bi⁻, Po I) including ``³P₀ < ³P₁`` inversion."""
    c_ev = cm_to_ev(codata)
    h2 = np.array(
        [
            [-(4.0 / 75.0) * f2, (2.0 * math.sqrt(2.0) / 25.0) * r2],
            [(2.0 * math.sqrt(2.0) / 25.0) * r2, e13 + (3.0 / 50.0) * r2],
        ]
    )
    ev2, vc2 = np.linalg.eigh(h2)
    e_3p2, e_1d2 = float(ev2[0]), float(ev2[1])

    v_1s0 = np.array([math.sqrt(2.0 / 3.0), math.sqrt(1.0 / 3.0)])
    h0 = (
        np.array(
            [
                [(4.0 / 15.0) * f2, (math.sqrt(2.0) / 5.0) * r2],
                [(math.sqrt(2.0) / 5.0) * r2, e04],
            ]
        )
        - ci_1s0 * np.outer(v_1s0, v_1s0)
    )
    ev0, _ = np.linalg.eigh(h0)
    e_3p0, e_1s0 = float(ev0[0]), float(ev0[1])
    e_3p1 = e13 - 0.1 * r2

    gs = vc2[:, 0]
    w_3p2 = float((np.array([math.sqrt(2.0 / 3.0), -math.sqrt(1.0 / 3.0)]) @ gs) ** 2)
    w_1d2 = float((np.array([math.sqrt(1.0 / 3.0), math.sqrt(2.0 / 3.0)]) @ gs) ** 2)
    g_j = w_3p2 * lande_g_ls(1.0, 1.0, 2.0, g_s) + w_1d2 * lande_g_ls(2.0, 0.0, 2.0, g_s)

    return ICManifoldResult(
        ground_shift_ev=e_3p2,
        levels_cm={
            "3P2": 0.0,
            "3P0": (e_3p0 - e_3p2) / c_ev,
            "3P1": (e_3p1 - e_3p2) / c_ev,
            "1D2": (e_1d2 - e_3p2) / c_ev,
            "1S0": (e_1s0 - e_3p2) / c_ev,
            "3P0_minus_3P1": (e_3p0 - e_3p1) / c_ev,
        },
        jj_purity=float(gs[0] ** 2),
        ls_weights={"3P2": w_3p2, "1D2": w_1d2},
        lande_g=g_j,
        mu_eff_bohr=g_j * math.sqrt(6.0),
    )


def solve_ic_p4_cation_ls(
    zeta_cm: float,
    f2_ev: float,
    ci_1s0_ev: float = 0.0,
    codata: Codata2018 | None = None,
) -> dict[str, float]:
    """``np⁴`` cation ``LS + SO + Pauli-CI`` spectrum (Se-like, Te-like) and ``T_inv`` (K)."""
    c_ev = cm_to_ev(codata)
    hckb = hc_over_kb_cm_k(codata)
    h2_11 = -0.5 * zeta_cm
    h2_22 = (6.0 / 25.0 * f2_ev) / c_ev
    e_j2 = 0.5 * (h2_11 + h2_22) - math.sqrt((0.5 * (h2_11 - h2_22)) ** 2 + 0.5 * zeta_cm**2)
    e_j1 = 0.5 * zeta_cm
    h0_11 = zeta_cm
    h0_22 = (15.0 / 25.0 * f2_ev - ci_1s0_ev) / c_ev
    e_j0 = 0.5 * (h0_11 + h0_22) - math.sqrt((0.5 * (h0_11 - h0_22)) ** 2 + 2.0 * zeta_cm**2)
    inv_cm = e_j0 - e_j1
    return {
        "zeta_ev": zeta_cm * c_ev,
        "3P1_minus_3P2_cm": e_j1 - e_j2,
        "3P0_minus_3P2_cm": e_j0 - e_j2,
        "delta_01_cm": inv_cm,
        "t_inv_k": -inv_cm * hckb,
    }


# ---------------------------------------------------------------------------
# 3. Exact M1 fine-structure transition rates and Van Vleck paramagnetism
# ---------------------------------------------------------------------------


def m1_prefactor_cm3_s_inv(codata: Codata2018 | None = None) -> float:
    """Exact CODATA M1 Einstein prefactor ``(μ_0 / 4π) (64 π⁴ / 3 h) μ_B² (100 cm/m)³``."""
    cd = load_codata() if codata is None else codata
    mu_b = cd.e_charge * cd.hbar / (2.0 * cd.me)
    return (cd.mu_0 / (4.0 * math.pi)) * (64.0 * (math.pi**4) / (3.0 * cd.h_planck)) * (mu_b**2) * (100.0**3)


def m1_line_strength_ls(l: float, s: float, j_hi: float, g_s: float = 2.0) -> float:
    """Exact Racah M1 line strength ``S_M1(L, S; J_hi <-> J_hi - 1)`` in units of ``μ_B²``."""
    num = (
        (j_hi + l + s + 1.0)
        * (j_hi + l - s)
        * (j_hi - l + s)
        * (l + s + 1.0 - j_hi)
    )
    return num / (4.0 * j_hi) * ((g_s - 1.0) ** 2)


def m1_transition_rate_s_inv(
    wavenumber_cm: float,
    l: float,
    s: float,
    j_hi: float,
    j_upper: float,
    *,
    g_s: float = 2.0,
    codata: Codata2018 | None = None,
) -> float:
    """Spontaneous M1 transition rate ``A_M1`` (``s⁻¹``) for ``J_hi <-> J_hi - 1``."""
    pref = m1_prefactor_cm3_s_inv(codata)
    s_m1 = m1_line_strength_ls(l, s, j_hi, g_s=g_s)
    return pref * (wavenumber_cm**3) * s_m1 / (2.0 * j_upper + 1.0)


def m1_doublet_lifetime_s(
    wavenumber_cm: float,
    l: int,
    *,
    is_hole: bool = False,
    codata: Codata2018 | None = None,
) -> float:
    """Spontaneous M1 lifetime ``τ_M1 = 1 / A_M1`` (s) for a single-electron/hole doublet.

    * ``is_hole=False`` (``p¹, d¹, f¹``): upper level is ``J_u = l + 1/2``.
    * ``is_hole=True``  (``p⁵, d⁹, f¹³``): upper level is ``J_u = l - 1/2``.
    """
    j_hi = l + 0.5
    j_upper = (l - 0.5) if is_hole else j_hi
    rate = m1_transition_rate_s_inv(wavenumber_cm, float(l), 0.5, j_hi, j_upper, codata=codata)
    return 1.0 / rate


def van_vleck_p5_mu_eff_sq(x: float) -> float:
    """Squared Van Vleck effective moment ``μ_eff²(x)`` (``μ_B²``) for inverted ``p⁵`` (``²P_{3/2,1/2}``).

    Here ``x = Δ / (k_B T) > 0`` is the dimensionless fine-structure Boltzmann ratio.
    """
    if x <= 0.0:
        raise ValueError("Dimensionless x = Delta / (k_B T) must be positive")
    ex = math.exp(-x)
    return (80.0 / 3.0 + (2.0 / 3.0) * ex + (8.0 / 3.0) * (1.0 - ex) / x) / (4.0 + 2.0 * ex)


@lru_cache(maxsize=1)
def van_vleck_p5_peak_x() -> float:
    """Unique positive root ``x_peak ≈ 4.738544`` of ``d μ_eff²(x) / dx = 0`` for ``p⁵``."""
    def deriv(x: float) -> float:
        ex = math.exp(-x)
        num = 80.0 / 3.0 + (2.0 / 3.0) * ex + (8.0 / 3.0) * (1.0 - ex) / x
        den = 4.0 + 2.0 * ex
        d_num = -(2.0 / 3.0) * ex + (8.0 / 3.0) * (x * ex - (1.0 - ex)) / (x * x)
        d_den = -2.0 * ex
        return (d_num * den - num * d_den) / (den * den)

    lo, hi = 1.0, 10.0
    flo = deriv(lo)
    for _ in range(90):
        mid = 0.5 * (lo + hi)
        if abs(hi - lo) < 1e-14:
            return mid
        fmid = deriv(mid)
        if flo * fmid <= 0.0:
            hi = mid
        else:
            lo, flo = mid, fmid
    return 0.5 * (lo + hi)


def van_vleck_p5_peak_temp_k(
    wavenumber_cm: float,
    codata: Codata2018 | None = None,
) -> float:
    """Temperature ``T_peak`` (K) where ``μ_eff(T)`` peaks for a ``p⁵`` doublet."""
    return wavenumber_cm * hc_over_kb_cm_k(codata) / van_vleck_p5_peak_x()


def van_vleck_p4_inverted_mu_eff(
    temp_k: float,
    e1_cm: float,
    e0_cm: float,
    codata: Codata2018 | None = None,
) -> float:
    """Van Vleck effective moment ``μ_eff(T)`` (``μ_B``) for inverted ``p⁴`` (``³P_{2,1,0}``).

    ``e1_cm`` is ``E(³P₁) - E(³P₂)`` and ``e0_cm`` is ``E(³P₀) - E(³P₂)`` in ``cm⁻¹``.
    """
    hckb = hc_over_kb_cm_k(codata)
    x1 = e1_cm * hckb / temp_k
    x0 = e0_cm * hckb / temp_k
    e1 = math.exp(-x1)
    e0 = math.exp(-x0)
    # Curie terms: J=2 (g=3/2): 5 * (9/4) * 6 = 135/2; J=1 (g=3/2): 3 * (9/4) * 2 = 27/2; J=0: 0
    # Off-diagonal Van Vleck terms: 2 * S_M1(2<->1) = 5, 2 * S_M1(1<->0) = 4
    num = (
        67.5
        + 13.5 * e1
        + 5.0 * (1.0 - e1) / x1
        + 4.0 * (e1 - e0) / (x0 - x1)
    )
    den = 5.0 + 3.0 * e1 + e0
    return math.sqrt(num / den)


# ---------------------------------------------------------------------------
# 4. Static dipole polarizability (Pauli--Stark & Uncoupled V^N SOS)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class PolarizabilityResult:
    """Scalar ``α_0`` and tensor ``α_2`` static electric dipole polarizability (``a_0³``)."""

    alpha_m0: float
    alpha_m1: float
    alpha_0: float
    alpha_2: float


_NP_OCC_TABLE: dict[int, tuple[tuple[int, int], tuple[int, int]]] = {
    # n_p: ((n_pz, n_block) for M_L=0, (n_pz, n_block) for |M_L|=1)
    1: ((1, 1), (0, 0)),
    2: ((0, 0), (1, 1)),
    3: ((1, 1), (1, 1)),
    4: ((2, 2), (1, 1)),
    5: ((1, 1), (2, 2)),
    6: ((2, 2), (2, 2)),
}


def pauli_stark_two_param(
    n_p: int,
    r1_s: float,
    r2_s: float,
    r3_s: float,
    r1_p: float,
    r2_p: float,
    r3_p: float,
    x1_sp: float,
    x2_sp: float,
    *,
    n_s: int = 2,
) -> PolarizabilityResult:
    """Two-parameter Pauli-projected Hylleraas--Stark functional for ``ns² np^k`` (``a_0³``)."""
    if n_p not in _NP_OCC_TABLE:
        raise ValueError(f"n_p must be in 1..6, got {n_p}")

    def _eval_substate(n_pz: int, n_block: int) -> float:
        n_pxy = n_p - n_pz
        c2_p = 0.6 * n_pz + 0.2 * n_pxy
        c2_s = n_s / 3.0
        m11 = 0.5 * (n_s + n_p)
        m12 = 0.5 * (r1_s * (n_s + c2_s) + r1_p * (n_p + c2_p))
        m22 = 0.5 * (r2_s * (n_s + 3.0 * c2_s) + r2_p * (n_p + 3.0 * c2_p))
        v1 = c2_s * r2_s + c2_p * r2_p - (2.0 / 3.0) * n_block * (x1_sp**2)
        v2 = c2_s * r3_s + c2_p * r3_p - (2.0 / 3.0) * n_block * (x1_sp * x2_sp)
        mat = np.array([[m11, m12], [m12, m22]], dtype=float)
        vec = np.array([v1, v2], dtype=float)
        return float(2.0 * vec @ np.linalg.solve(mat, vec))

    (pz0, blk0), (pz1, blk1) = _NP_OCC_TABLE[n_p]
    a_m0 = _eval_substate(pz0, blk0)
    a_m1 = _eval_substate(pz1, blk1)
    return PolarizabilityResult(
        alpha_m0=a_m0,
        alpha_m1=a_m1,
        alpha_0=(a_m0 + 2.0 * a_m1) / 3.0,
        alpha_2=(a_m1 - a_m0) / 3.0,
    )


def uncoupled_vn_polarizability(
    res: DHFResult,
    n_valence: int,
    n_p_electrons: int,
    *,
    include_core: bool = True,
    intrashell_mode: Literal["spherical_vacancy", "exact_pauli"] = "spherical_vacancy",
) -> PolarizabilityResult:
    """Uncoupled ``V^N`` sum-over-states static dipole polarizability ``(α_0, α_2)`` (``a_0³``).

    Operates on a nonrelativistic-limit :class:`DHFResult` (e.g. ``c_light=1e4``)
    for an ``[core] ns² np^k`` ion (``k = 1..6``), constructing a consistent
    spherical ``V^N`` Fock operator across ``l = 0, 1, 2`` in the identical radial
    basis and summing all dipole-allowed virtual transitions:

    * ``intrashell_mode="spherical_vacancy"`` (default, used in the Period 4–6
      ``V^N`` Pauli--Stark tables): applies the isotropic vacancy factor
      ``(6 - k) / 6`` to the closed-shell ``ns → np`` channel while resolving the
      exact ``np_z`` vs ``np_{x,y}`` anisotropy in ``np → ks, kd``.
    * ``intrashell_mode="exact_pauli"``: resolves state-specific ``M_L`` Pauli
      blocking in the intrashell ``ns → np_z`` channel alongside ``np → ks, kd``.
    """
    if res.grid is None:
        raise ValueError("DHFResult must include its radial grid")
    if n_p_electrons not in _NP_OCC_TABLE:
        raise ValueError(f"n_p_electrons must be in 1..6, got {n_p_electrons}")

    grid = res.grid
    w, r = grid.w, grid.r
    w_row = w[None, :]
    rho_tot = sum(orb.spec.occ * (orb.P**2) for orb in res.orbitals.values())
    v_dir = grid.slater_potential(rho_tot, 0)
    v_nuc = nuclear_potential(r, res.z, model=res.nuclear_model)

    # Consistent pure-V^N Fock operator across l = 0, 1, 2
    rep_kappa = {0: -1, 1: -2, 2: -3}
    n_basis = len(next(iter(res.bases.values())).exponents)
    eig_l: dict[int, np.ndarray] = {}
    P_l: dict[int, np.ndarray] = {}
    for l, k in rep_kappa.items():
        b = (
            res.bases[k]
            if k in res.bases
            else build_kappa_basis(k, grid, v_nuc, res.c_light, default_exponents(res.z, l, n_basis=n_basis))
        )
        fock = b.H1.copy()
        n_L = b.n_L
        fock[:n_L, :n_L] += (b.P_orth * (w * v_dir)[None, :]) @ b.P_orth.T
        ja = abs(k) - 0.5
        for orb in res.orbitals.values():
            jb = orb.spec.j
            kb = orb.spec.kappa
            rows = b.P_orth * orb.P[None, :]
            for multipole in range(0, int(round(ja + jb)) + 1):
                ck = grant_c_sq(k, kb, multipole)
                if ck == 0.0:
                    continue
                fock[:n_L, :n_L] -= (orb.spec.occ * ck) * (
                    (rows * w_row) @ grid.slater_potential(rows, multipole).T
                )
        fock = 0.5 * (fock + fock.T)
        ev, ec = np.linalg.eigh(fock)
        n_S = b.n_S
        eig_l[l] = ev[n_S:]
        P_l[l] = ec[:n_L, n_S:].T @ b.P_orth

    # Count closed core shells per l (below n_valence)
    occ_shells: dict[int, set[int]] = {0: set(), 1: set(), 2: set()}
    for (n, kappa) in res.orbitals:
        l, _, _ = kappa_to_lj(kappa)
        if l in occ_shells:
            occ_shells[l].add(n - l - 1)

    core_s = {idx for idx in occ_shells[0] if idx < n_valence - 1}
    core_p = {idx for idx in occ_shells[1] if idx < n_valence - 2}
    core_d = occ_shells[2]
    idx_ns = n_valence - 1
    idx_np = n_valence - 2

    def _sos_channel(l_from: int, i_from: int, l_to: int, blocked_to: set[int]) -> float:
        e_i = eig_l[l_from][i_from]
        p_i = P_l[l_from][i_from]
        acc = 0.0
        for j in range(len(eig_l[l_to])):
            if j in blocked_to:
                continue
            de = eig_l[l_to][j] - e_i
            if de <= 1e-12:
                continue
            dip = float(np.dot(w, p_i * P_l[l_to][j] * r))
            acc += (dip * dip) / de
        return acc

    # Core isotropic contribution
    alpha_core = 0.0
    if include_core:
        for i in core_s:
            alpha_core += 2.0 * (2.0 / 3.0) * _sos_channel(0, i, 1, core_p | {idx_np})
        for i in core_p:
            s_to_s = _sos_channel(1, i, 0, core_s | {idx_ns})
            s_to_d = _sos_channel(1, i, 2, core_d)
            alpha_core += 6.0 * (2.0 / 9.0) * (1.0 * s_to_s + 2.0 * s_to_d)
        for i in core_d:
            s_to_p = _sos_channel(2, i, 1, core_p | {idx_np})
            alpha_core += 10.0 * (2.0 / 15.0) * (2.0 * s_to_p)

    # Valence ns^2 np^k radial SOS sums
    s_ns_to_p_ext = _sos_channel(0, idx_ns, 1, core_p | {idx_np})
    de_ns_np = eig_l[1][idx_np] - eig_l[0][idx_ns]
    s_ns_to_np = (
        (float(np.dot(w, P_l[0][idx_ns] * P_l[1][idx_np] * r)) ** 2) / de_ns_np
        if de_ns_np > 1e-12
        else 0.0
    )
    s_np_to_s = _sos_channel(1, idx_np, 0, core_s | {idx_ns})
    s_np_to_d = _sos_channel(1, idx_np, 2, core_d)

    def _valence_alpha(n_pz: int, n_block: int) -> float:
        n_pxy = n_p_electrons - n_pz
        if intrashell_mode == "spherical_vacancy":
            a_ns = 2.0 * (2.0 / 3.0) * (s_ns_to_p_ext + ((6 - n_p_electrons) / 6.0) * s_ns_to_np)
        elif intrashell_mode == "exact_pauli":
            a_ns = 2.0 * (1.0 / 3.0) * (
                2.0 * s_ns_to_p_ext + (2 - n_block) * s_ns_to_np
            )
        else:
            raise ValueError(f"Unknown intrashell_mode: {intrashell_mode!r}")
        a_pz = 2.0 * n_pz * ((1.0 / 3.0) * s_np_to_s + (4.0 / 15.0) * s_np_to_d)
        a_pxy = 2.0 * n_pxy * ((1.0 / 5.0) * s_np_to_d)
        return alpha_core + a_ns + a_pz + a_pxy

    (pz0, blk0), (pz1, blk1) = _NP_OCC_TABLE[n_p_electrons]
    a_m0 = _valence_alpha(pz0, blk0)
    a_m1 = _valence_alpha(pz1, blk1)
    return PolarizabilityResult(
        alpha_m0=a_m0,
        alpha_m1=a_m1,
        alpha_0=(a_m0 + 2.0 * a_m1) / 3.0,
        alpha_2=(a_m1 - a_m0) / 3.0,
    )


# ---------------------------------------------------------------------------
# 5. Short-distance bounds, Slater overlaps, jellium, rotors, and polyhedra
# ---------------------------------------------------------------------------


def herbst_salpeter_floor_ev(
    z: int,
    n_electrons: int | None = None,
    codata: Codata2018 | None = None,
) -> tuple[float, float]:
    """Return ``(E_HS^(1), E_HS^(N))`` relativistic Herbst--Salpeter lower bounds in eV.

    Valid for ``π Z α / 2 < 1`` (``Z <= 87``).
    """
    cd = load_codata() if codata is None else codata
    n_e = z if n_electrons is None else n_electrons
    pi_za_2 = 0.5 * math.pi * z * cd.alpha
    if pi_za_2 >= 1.0:
        raise ValueError(f"Herbst--Salpeter critical threshold exceeded: pi*Z*alpha/2 = {pi_za_2}")
    mc2 = cd.me * (cd.c_light**2) / cd.e_charge
    e1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    return e1, n_e * e1


def chemical_hardness_and_en(i1_ev: float, ea_ev: float) -> tuple[float, float]:
    """Return chemical hardness ``η_chem = (I₁ - EA) / 2`` and Mulliken ``χ_M = (I₁ + EA) / 2`` (eV)."""
    return 0.5 * (i1_ev - ea_ev), 0.5 * (i1_ev + ea_ev)


def london_c6_ha_a06(omega_ha: float, alpha0_a03: float) -> float:
    """London dispersion coefficient ``C_6 = (3/4) ω_0 α_0²`` in ``Ha · a_0⁶``."""
    return 0.75 * omega_ha * (alpha0_a03**2)


@lru_cache(maxsize=16)
def slater_ns_overlap_coeffs(n: int) -> tuple[Fraction, ...]:
    """Exact rational polynomial coefficients ``c_0, ..., c_{2n}`` of nodeless Slater ``S_{ns}(x)``.

    ``S_{ns}(x) = e^{-x} Σ_{k=0}^{2n} c_k x^k`` for ``R_n(r) ∝ r^{n-1} e^{-ζ r}``
    and dimensionless separation ``x = ζ R``.
    """
    if n < 1:
        raise ValueError(f"Principal quantum number n must be >= 1, got {n}")
    pref = Fraction(1, 2 * math.factorial(2 * n))
    coeffs = [Fraction(0)] * (2 * n + 1)
    for j in range(n + 1):
        m = 2 * n - 2 * j
        term = pref * math.comb(n, j) * ((-1) ** j) * Fraction(2, 2 * j + 1) * math.factorial(m)
        for r in range(m + 1):
            coeffs[2 * j + r] += term * Fraction(1, math.factorial(r))
    return tuple(coeffs)


def slater_ns_overlap(n: int, x: float) -> float:
    """Exact closed-form two-center overlap ``S_{ns}(x)`` for any nodeless Slater ``ns`` orbital."""
    coeffs = slater_ns_overlap_coeffs(n)
    # Horner evaluation for stability and speed
    acc = 0.0
    for c in reversed(coeffs):
        acc = acc * x + float(c)
    return acc * math.exp(-x)


@dataclass(frozen=True)
class JelliumSolution:
    """Equilibrium Ashcroft empty-core jellium state."""

    rs_a0: float
    v_atom_a3: float
    e_coh_ev: float
    b0_gpa: float
    ef_ev: float


def _empty_core_coeffs(valence: int, madelung: float) -> tuple[float, float]:
    kinetic = 0.3 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0)
    exchange = (3.0 / (4.0 * math.pi)) * (9.0 * math.pi / 4.0) ** (1.0 / 3.0)
    exchange += madelung * (valence ** (2.0 / 3.0)) / 2.0
    return kinetic, exchange


def solve_ashcroft_jellium(
    valence: int,
    i_sum_ev: float,
    rc_a0: float,
    madelung: float = MADELUNG_CONSTANTS["bcc"],
    *,
    ha_ev: float | None = None,
    codata: Codata2018 | None = None,
    r_left: float = 0.20,
    r_right: float = 12.0,
) -> JelliumSolution:
    """Solve the equilibrium Ashcroft empty-core jellium equations ``E'(r_s) = 0``."""
    cd = load_codata() if codata is None else codata
    ha = cd.hartree_ev if ha_ev is None else ha_ev
    kin, exc = _empty_core_coeffs(valence, madelung)

    def energy(rs: float) -> float:
        return kin / rs**2 - exc / rs + 1.5 * rc_a0**2 / rs**3 - 0.44 / (rs + 7.8)

    def prime(rs: float) -> float:
        return -2.0 * kin / rs**3 + exc / rs**2 - 4.5 * rc_a0**2 / rs**4 + 0.44 / (rs + 7.8) ** 2

    def second(rs: float) -> float:
        return 6.0 * kin / rs**4 - 2.0 * exc / rs**3 + 18.0 * rc_a0**2 / rs**5 - 0.88 / (rs + 7.8) ** 3

    lo, hi = r_left, r_right
    flo = prime(lo)
    for _ in range(90):
        mid = 0.5 * (lo + hi)
        if abs(hi - lo) < 1e-13:
            break
        fmid = prime(mid)
        if flo * fmid <= 0.0:
            hi = mid
        else:
            lo, flo = mid, fmid
    rs = 0.5 * (lo + hi)
    ecoh = -i_sum_ev - valence * energy(rs) * ha
    v_at = (4.0 * math.pi / 3.0) * valence * ((rs * cd.a0 * 1e10) ** 3)
    hartree_per_a03 = cd.hartree_j / (cd.a0**3)
    b0 = second(rs) / (12.0 * math.pi * rs) * hartree_per_a03 / 1e9
    ef = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / (rs**2) * ha
    return JelliumSolution(rs_a0=rs, v_atom_a3=v_at, e_coh_ev=ecoh, b0_gpa=b0, ef_ev=ef)


def jellium_critical_rc(
    valence: int,
    i_sum_ev: float,
    madelung: float = MADELUNG_CONSTANTS["bcc"],
    *,
    target_ecoh_ev: float = 0.0,
    ha_ev: float | None = None,
    codata: Codata2018 | None = None,
    rc_left: float = 0.15,
    rc_right: float = 4.0,
) -> float:
    """Find core radius ``r_c`` (``a_0``) where ``E_coh(r_c) = target_ecoh_ev``."""
    def residual(rc: float) -> float:
        return (
            solve_ashcroft_jellium(valence, i_sum_ev, rc, madelung, ha_ev=ha_ev, codata=codata).e_coh_ev
            - target_ecoh_ev
        )

    lo, hi = rc_left, rc_right
    flo = residual(lo)
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if abs(hi - lo) < 1e-12:
            return mid
        fmid = residual(mid)
        if flo * fmid <= 0.0:
            hi = mid
        else:
            lo, flo = mid, fmid
    return 0.5 * (lo + hi)


def diatomic_rotor_cm(
    m1_u: float,
    m2_u: float,
    r_angstrom: float,
    codata: Codata2018 | None = None,
) -> float:
    """Exact rigid-rotor constant ``B_e`` (``cm⁻¹``) for a diatomic molecule."""
    cd = load_codata() if codata is None else codata
    mu = (m1_u * m2_u / (m1_u + m2_u)) * cd.u_amu
    inertia = mu * ((r_angstrom * 1e-10) ** 2)
    return cd.h_planck / (8.0 * math.pi**2 * cd.c_light * inertia) / 100.0


def bent_xy2_rotor_cm(
    m_center_u: float,
    m_ligand_u: float,
    r_angstrom: float,
    angle_deg: float,
    codata: Codata2018 | None = None,
) -> tuple[float, float, float]:
    """Exact asymmetric-top rigid-rotor constants ``(A_0, B_0, C_0)`` (``cm⁻¹``) for bent ``XY₂``."""
    cd = load_codata() if codata is None else codata
    mc = m_center_u * cd.u_amu
    ml = m_ligand_u * cd.u_amu
    r = r_angstrom * 1e-10
    th = math.radians(angle_deg)
    xh = r * math.sin(0.5 * th)
    zh = r * math.cos(0.5 * th)
    zcm = 2.0 * ml * zh / (mc + 2.0 * ml)
    ix = 2.0 * ml * (zh - zcm) ** 2 + mc * zcm**2
    iz = 2.0 * ml * xh**2
    iy = ix + iz
    pref = cd.h_planck / (8.0 * math.pi**2 * cd.c_light) / 100.0
    a_r, b_r, c_r = (pref / iv for iv in sorted((ix, iz, iy)))
    return a_r, b_r, c_r


def ring_points(height: float, n: int, phase: float = 0.0) -> list[tuple[float, float, float]]:
    """``n`` equally spaced points on the unit sphere at latitude ``z = height``."""
    rho = math.sqrt(max(0.0, 1.0 - height * height))
    return [
        (
            rho * math.cos(phase + 2.0 * math.pi * k / n),
            rho * math.sin(phase + 2.0 * math.pi * k / n),
            height,
        )
        for k in range(n)
    ]


def _all_pair_lengths(points: list[tuple[float, float, float]]) -> list[float]:
    return [
        math.dist(pi, pj)
        for i, pi in enumerate(points)
        for pj in points[i + 1 :]
    ]


def zero_pole_lengths(
    n_ring: int,
    half_heights: list[float],
    *,
    staggered: bool = True,
    equatorial: bool = False,
) -> list[float]:
    """Pairwise chord lengths for a zero-pole symmetric multi-ring polyhedron on ``S²``."""
    pts: list[tuple[float, float, float]] = []
    if equatorial:
        pts.extend(ring_points(0.0, n_ring, 0.0))
        for idx, h in enumerate(half_heights):
            ph = (math.pi / n_ring) if (staggered and idx % 2 == 0) else 0.0
            pts.extend(ring_points(h, n_ring, ph))
            pts.extend(ring_points(-h, n_ring, ph))
    else:
        for idx, h in enumerate(half_heights):
            ph_top = (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0
            ph_bot = (math.pi / n_ring) if (staggered and idx % 2 == 0) else 0.0
            pts.extend(ring_points(h, n_ring, ph_top))
            pts.extend(ring_points(-h, n_ring, ph_bot))
    return _all_pair_lengths(pts)


def one_pole_lengths(
    n_ring: int,
    heights: list[float],
    *,
    staggered: bool = False,
) -> list[float]:
    """Pairwise chord lengths for a one-pole (north pole + rings) polyhedron on ``S²``."""
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0)]
    for idx, h in enumerate(heights):
        ph = (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0
        pts.extend(ring_points(h, n_ring, ph))
    return _all_pair_lengths(pts)


def two_pole_lengths(
    n_ring: int,
    half_heights: list[float],
    *,
    staggered: bool = True,
    equatorial: bool = False,
) -> list[float]:
    """Pairwise chord lengths for a two-pole (north & south poles + rings) polyhedron on ``S²``."""
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
    if equatorial:
        pts.extend(ring_points(0.0, n_ring, 0.0))
        for idx, h in enumerate(half_heights):
            ph = (math.pi / n_ring) if (staggered and idx % 2 == 0) else 0.0
            pts.extend(ring_points(h, n_ring, ph))
            pts.extend(ring_points(-h, n_ring, ph))
    else:
        for idx, h in enumerate(half_heights):
            ph_top = (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0
            ph_bot = (math.pi / n_ring) if (staggered and idx % 2 == 0) else 0.0
            pts.extend(ring_points(h, n_ring, ph_top))
            pts.extend(ring_points(-h, n_ring, ph_bot))
    return _all_pair_lengths(pts)
