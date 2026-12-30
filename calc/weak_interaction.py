"""Weak-interaction Cl(3,1) bimodule algebra, discrete-lattice polarity separation,
and compact-object neutrino benchmarks in Double Spacetime Theory.

Positive algebraic source: ``DoubleSpacetimeTheory/Algebra/WeakAlgebra.lean``.
Cross-checked against ``papers/dst-weak-interaction.tex`` in
``verify/test_weak_interaction.py``.
"""

from __future__ import annotations

import math
from collections.abc import Sequence
from dataclasses import dataclass

import numpy as np

from calc.constants import load_codata
from calc.core import SQRT2, field_angle, field_omega
from calc.mhd_pulsar import (
    ALPHA0_BARRIER,
    R0_OVER_LG,
    U0_BARRIER,
    delta_n,
    glitch_waiting_time,
    min_branch_preserving_jump,
    reference_star,
)
from calc.supernova import RHO_NUC_SAT

SEC_PER_YEAR: float = 365.25 * 24.0 * 3600.0
U_CRIT: float = U0_BARRIER
ALPHA_0: float = ALPHA0_BARRIER


def comm(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Matrix commutator ``[A, B] = A B - B A``."""
    return a @ b - b @ a


def acomm(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Matrix anticommutator ``{A, B} = A B + B A``."""
    return a @ b + b @ a


def left_op(a: np.ndarray) -> np.ndarray:
    """16x16 matrix of left multiplication ``L_A(X) = A X`` under row-major vec."""
    return np.kron(a, np.eye(4))


def right_op(b: np.ndarray) -> np.ndarray:
    """16x16 matrix of right multiplication ``R_B(X) = X B`` under row-major vec."""
    return np.kron(np.eye(4), b.T)


def conj_lr(
    op: np.ndarray,
    ul: np.ndarray,
    ul_inv: np.ndarray,
    ur: np.ndarray,
    ur_inv: np.ndarray,
) -> np.ndarray:
    """Bilateral conjugation ``X -> U_L M(U_L^{-1} X U_R^{-1}) U_R`` on ``End(Cl(3,1))``."""
    s = np.kron(ul, ur.T)
    s_inv = np.kron(ul_inv, ur_inv.T)
    return s @ op @ s_inv


@dataclass(frozen=True)
class Cl31Basis:
    """Faithful real 4x4 representation of ``Cl(3,1)`` with signature ``(-,+,+,+)``."""

    e0: np.ndarray
    e1: np.ndarray
    e2: np.ndarray
    e3: np.ndarray
    i_vol: np.ndarray
    b_dual: np.ndarray
    t0: np.ndarray
    t1: np.ndarray
    t2: np.ndarray
    t3: np.ndarray
    h0: np.ndarray
    h1: np.ndarray
    h2: np.ndarray
    h3: np.ndarray
    u_p: np.ndarray
    u_p_inv: np.ndarray
    u_t: np.ndarray
    u_t_inv: np.ndarray
    u_c: np.ndarray
    u_c_inv: np.ndarray

    @property
    def vectors(self) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
        return (self.e0, self.e1, self.e2, self.e3)

    @property
    def bivectors(self) -> list[np.ndarray]:
        vecs = self.vectors
        return [vecs[i] @ vecs[j] for i in range(4) for j in range(i + 1, 4)]


def cl31_basis() -> Cl31Basis:
    """Construct the canonical real 4x4 generators of ``Cl(3,1) ≅ M_4(R)``."""
    i2 = np.eye(2)
    s1 = np.array([[0.0, 1.0], [1.0, 0.0]])
    s3 = np.array([[1.0, 0.0], [0.0, -1.0]])
    j_mat = np.array([[0.0, -1.0], [1.0, 0.0]])

    e0 = np.kron(j_mat, i2)
    e1 = np.kron(s1, i2)
    e2 = np.kron(s3, s1)
    e3 = np.kron(s3, s3)

    i_vol = e0 @ e1 @ e2 @ e3
    b_dual = e1 @ e2

    t0 = b_dual
    t1 = e1 @ e2 @ e3
    t2 = e1 @ e2 @ e3 @ e0
    t3 = e0

    h0 = np.eye(4)
    h1 = -(e0 @ e1 @ e2)
    h2 = e0 @ e3
    h3 = e3

    u_p = e0
    u_p_inv = -e0
    u_t = e1 @ e2 @ e3
    u_t_inv = -u_t
    u_c = e1
    u_c_inv = e1

    return Cl31Basis(
        e0=e0,
        e1=e1,
        e2=e2,
        e3=e3,
        i_vol=i_vol,
        b_dual=b_dual,
        t0=t0,
        t1=t1,
        t2=t2,
        t3=t3,
        h0=h0,
        h1=h1,
        h2=h2,
        h3=h3,
        u_p=u_p,
        u_p_inv=u_p_inv,
        u_t=u_t,
        u_t_inv=u_t_inv,
        u_c=u_c,
        u_c_inv=u_c_inv,
    )


def pauli_matrices() -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Standard complex 2x2 Pauli basis ``(sigma_0, sigma_1, sigma_2, sigma_3)``."""
    s0 = np.eye(2, dtype=complex)
    s1 = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
    s2 = np.array([[0.0, -1.0j], [1.0j, 0.0]], dtype=complex)
    s3 = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)
    return (s0, s1, s2, s3)


def phi_m2c(m: np.ndarray) -> np.ndarray:
    """Exact R-*-algebra isomorphism ``Phi: M_2(C) -> Z_{Cl(3,1)}(B)`` (Lean: ``phiM2C``)."""
    mc = np.asarray(m, dtype=complex)
    if mc.shape != (2, 2):
        raise ValueError(f"phi_m2c expects a 2x2 matrix, got shape {mc.shape}")
    a = np.real(mc)
    y = np.imag(mc)
    s1 = np.array([[0.0, 1.0], [1.0, 0.0]])
    return np.block([[a, -y @ s1], [s1 @ y, s1 @ a @ s1]])


def psi_cl31(x: np.ndarray) -> np.ndarray:
    """Left inverse ``Psi: Cl(3,1) -> M_2(C)`` of ``phi_m2c`` (Lean: ``psiCl31``)."""
    xr = np.asarray(x, dtype=float)
    if xr.shape != (4, 4):
        raise ValueError(f"psi_cl31 expects a 4x4 matrix, got shape {xr.shape}")
    return np.array(
        [
            [xr[0, 0] - 1.0j * xr[0, 3], xr[0, 1] - 1.0j * xr[0, 2]],
            [xr[1, 0] - 1.0j * xr[1, 3], xr[1, 1] - 1.0j * xr[1, 2]],
        ],
        dtype=complex,
    )


def centralizer_dimension(generators: Sequence[np.ndarray], tol: float = 1e-10) -> int:
    """Real dimension of ``{X in M_4(R) | [G, X] = 0 for all G in generators}``."""
    constraints = np.vstack([left_op(g) - right_op(g) for g in generators])
    return 16 - int(np.linalg.matrix_rank(constraints, tol=tol))


@dataclass(frozen=True)
class WeakBimoduleOps:
    """16x16 bimodule operators on ``Cl(3,1)`` for chirality, weak isospin, and 4 sectors."""

    gamma5: np.ndarray
    p_l: np.ndarray
    p_r: np.ndarray
    i_eff: np.ndarray
    r0: np.ndarray
    r1: np.ndarray
    r2: np.ndarray
    r3: np.ndarray
    j1: np.ndarray
    j2: np.ndarray
    j3: np.ndarray
    j_plus: np.ndarray
    j_minus: np.ndarray
    p_up: np.ndarray
    p_dn: np.ndarray
    p_lu: np.ndarray
    p_ld: np.ndarray
    p_ru: np.ndarray
    p_rd: np.ndarray


def weak_bimodule_ops(basis: Cl31Basis | None = None) -> WeakBimoduleOps:
    """Construct the real chirality, right-action ``u(2)``, ladder, and 4-sector operators."""
    b = cl31_basis() if basis is None else basis
    i16 = np.eye(16)

    gamma5 = left_op(b.i_vol) @ right_op(b.b_dual)
    p_l = 0.5 * (i16 - gamma5)
    p_r = 0.5 * (i16 + gamma5)
    i_eff = right_op(b.b_dual)

    r0 = 0.5 * right_op(b.t0)
    r1 = 0.5 * right_op(b.t1)
    r2 = 0.5 * right_op(b.t2)
    r3 = 0.5 * right_op(b.t3)

    j1 = i_eff @ r1
    j2 = i_eff @ r2
    j3 = i_eff @ r3
    j_plus = j1 + i_eff @ j2
    j_minus = j1 - i_eff @ j2

    p_up = 0.5 * i16 + j3
    p_dn = 0.5 * i16 - j3
    p_lu = p_l @ p_up
    p_ld = p_l @ p_dn
    p_ru = p_r @ p_up
    p_rd = p_r @ p_dn

    return WeakBimoduleOps(
        gamma5=gamma5,
        p_l=p_l,
        p_r=p_r,
        i_eff=i_eff,
        r0=r0,
        r1=r1,
        r2=r2,
        r3=r3,
        j1=j1,
        j2=j2,
        j3=j3,
        j_plus=j_plus,
        j_minus=j_minus,
        p_up=p_up,
        p_dn=p_dn,
        p_lu=p_lu,
        p_ld=p_ld,
        p_ru=p_ru,
        p_rd=p_rd,
    )


def p_weak_operator(omega_val: float, ops: WeakBimoduleOps | None = None) -> np.ndarray:
    """Step-like causal-polarity chiral projector ``P_weak(Omega)`` (Lean: ``P_weak``)."""
    w = weak_bimodule_ops() if ops is None else ops
    return w.p_l if omega_val >= 0.0 else w.p_r


# ==============================================================================
# Discrete dual lattice (4 ∤ N) & half-turn T_{1/2}
# ==============================================================================


def admissible_delta_n(n_lattice: int) -> float:
    """Occupied-lattice angular floor ``delta_N`` enforcing ``N > 4`` and ``4 ∤ N``."""
    if n_lattice <= 4 or n_lattice % 4 == 0:
        raise ValueError(f"N={n_lattice} violates the null-exclusion rule (N > 4 and 4 ∤ N)")
    return delta_n(n_lattice)


def mod2_noncommuting_pair() -> tuple[np.ndarray, np.ndarray, np.ndarray, float]:
    """Return ``(P_2, P_2_tilde, [P_2, P_2_tilde], s(2))`` on ``ell^2(Z/2Z)``."""
    s0, sx, _, sz = pauli_matrices()
    p2 = 0.5 * (s0 + sz)
    p2_tilde = 0.5 * (s0 + sx)
    c2 = comm(p2, p2_tilde)
    s2 = 2.0 * float(np.linalg.norm(c2, ord=2))
    return (p2, p2_tilde, c2, s2)


def lattice_half_turn_omega(
    n_even_odd: int,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Compute ``A_N = X_N^{N/2}``, clock ``Z_N``, and half-turn flip ``Omega_k -> -Omega_k``."""
    if n_even_odd <= 4 or n_even_odd % 4 != 2:
        raise ValueError(f"Half-turn even-odd branch requires N > 4 and N ≡ 2 (mod 4), got {n_even_odd}")
    x_mat = np.roll(np.eye(n_even_odd, dtype=complex), 1, axis=0)
    z_mat = np.diag(np.exp(2.0j * np.pi * np.arange(n_even_odd) / n_even_odd))
    a_mat = np.linalg.matrix_power(x_mat, n_even_odd // 2)
    z_flipped = a_mat.conj().T @ z_mat @ a_mat
    omega_orig = np.real(np.diag(z_mat))
    omega_flipped = np.real(np.diag(z_flipped))
    return (omega_orig, omega_flipped, z_mat, a_mat, z_flipped)


# ==============================================================================
# Benchmark 1: SN 1987A (1.4 M_sun) chirality-switch discrimination
# ==============================================================================


@dataclass(frozen=True)
class SN1987ARow:
    """Single structural location / compression state in the 1.4 M_sun SN 1987A benchmark."""

    label: str
    u: float
    beta: float
    omega: float
    omega_sq: float
    g_r_continuous: float


@dataclass(frozen=True)
class SN1987ABenchmark:
    """Summary of the SN 1987A Layer-1 chirality-switch test."""

    mass_solar: float
    ell_g_m: float
    r_sat_m: float
    rows: tuple[SN1987ARow, ...]
    tan2_center: float
    tan4_center: float
    tau_l_ref: float
    tau_r_weight: float
    tau_r_amp: float


def sn1987a_chirality_benchmark(
    mass_solar: float = 1.4,
    rho_0: float = RHO_NUC_SAT,
    tau_l_ref: float = 6.0e3,
) -> SN1987ABenchmark:
    """Evaluate ``U, beta, Omega, Omega^2, (1 - Omega)/2`` for a canonical SN 1987A iron core."""
    codata = load_codata()
    star = reference_star(mass_solar)
    mass_kg = star.mc2_j / (codata.c_light**2)
    r_sat = (3.0 * mass_kg / (4.0 * math.pi * rho_0)) ** (1.0 / 3.0)

    u_surf = star.ell_g / r_sat
    u_cent = 1.5 * u_surf
    u_cent_10 = u_cent * (10.0 ** (1.0 / 3.0))

    specs = (
        ("Surface (rho_0)", u_surf),
        ("Center (rho_0)", u_cent),
        ("Extreme central compression (10 rho_0)", u_cent_10),
    )
    rows: list[SN1987ARow] = []
    for label, u_val in specs:
        beta = float(field_angle(u_val))
        om = float(field_omega(u_val))
        rows.append(
            SN1987ARow(
                label=label,
                u=u_val,
                beta=beta,
                omega=om,
                omega_sq=om**2,
                g_r_continuous=0.5 * (1.0 - om),
            )
        )

    om_c = rows[1].omega
    g_l = 0.5 * (1.0 + om_c)
    g_r = 0.5 * (1.0 - om_c)
    tan2 = g_r / g_l
    tan4 = tan2**2
    return SN1987ABenchmark(
        mass_solar=mass_solar,
        ell_g_m=star.ell_g,
        r_sat_m=r_sat,
        rows=tuple(rows),
        tan2_center=tan2,
        tan4_center=tan4,
        tau_l_ref=tau_l_ref,
        tau_r_weight=tau_l_ref * tan4,
        tau_r_amp=tau_l_ref * tan2,
    )


# ==============================================================================
# Benchmark 2: Massive core collapse (3 M_sun, 10 M_sun) delayed bursts
# ==============================================================================


def _trapz(y: np.ndarray, x: np.ndarray) -> float:
    """NumPy 1.x / 2.x compatible trapezoidal quadrature."""
    return float(np.sum(0.5 * (y[:-1] + y[1:]) * np.diff(x)))


@dataclass(frozen=True)
class BarrierCrossingMetrics:
    """Analytic and log-grid numerical barrier crossing delay and opacity metrics."""

    mass_solar: float
    n_lattice: int
    ell_g_m: float
    r0_m: float
    t_g_s: float
    delta_n_rad: float
    t_cross_analytic_s: float
    t_cross_numeric_s: float
    t_echo_analytic_s: float
    t_upper_s: float
    tau_log_factor: float
    tau_numeric_factor: float


def barrier_crossing_metrics(
    mass_solar: float,
    n_lattice: int,
    delta_r_hat: float = 0.5,
    n_grid: int = 40_000,
) -> BarrierCrossingMetrics:
    """Compute outermost-barrier crossing delay, echo period, and opacity enhancement factor."""
    star = reference_star(mass_solar)
    r0 = R0_OVER_LG * star.ell_g
    d_n = admissible_delta_n(n_lattice)
    sin_d = math.sin(d_n)
    x_min_hat = sin_d / ALPHA_0

    t_cross_analytic = star.tau_0 / (ALPHA_0 * sin_d)
    t_echo_analytic = 4.0 * t_cross_analytic
    t_upper = 2.0 * R0_OVER_LG * star.tau_0 / (sin_d**2)
    tau_log_factor = math.log(1.0 / sin_d)

    x_grid = np.geomspace(x_min_hat, delta_r_hat, n_grid)
    u_grid = 1.0 / (R0_OVER_LG + x_grid)
    om_abs = np.maximum(np.abs(field_omega(u_grid)), sin_d)
    t_cross_num = star.tau_0 * _trapz(1.0 / (om_abs**2), x_grid)
    tau_num = ALPHA_0 * _trapz(1.0 / om_abs, x_grid)

    return BarrierCrossingMetrics(
        mass_solar=mass_solar,
        n_lattice=n_lattice,
        ell_g_m=star.ell_g,
        r0_m=r0,
        t_g_s=star.tau_0,
        delta_n_rad=d_n,
        t_cross_analytic_s=t_cross_analytic,
        t_cross_numeric_s=t_cross_num,
        t_echo_analytic_s=t_echo_analytic,
        t_upper_s=t_upper,
        tau_log_factor=tau_log_factor,
        tau_numeric_factor=tau_num,
    )


@dataclass(frozen=True)
class Layer2SpectralRow:
    """Signed time factor and redshifted direct-escape neutrino energy in Layer 2."""

    label: str
    u: float
    omega: float
    e_inf_min_mev: float
    e_inf_max_mev: float


def layer2_spectral_split(
    e_loc_min_mev: float = 30.0,
    e_loc_max_mev: float = 50.0,
) -> tuple[Layer2SpectralRow, ...]:
    """Evaluate Layer-2 ``Omega(U)`` and redshifted energy ``E_{nu,inf} = |Omega| E_loc``."""
    specs = (
        ("Shallow Layer 2", 2.0),
        ("Mid Layer 2", 2.5),
        ("Deep Layer 2", 5.0),
        ("Plummer collapse peak", 7.29),
    )
    rows: list[Layer2SpectralRow] = []
    for label, u_val in specs:
        om = float(field_omega(u_val))
        rows.append(
            Layer2SpectralRow(
                label=label,
                u=u_val,
                omega=om,
                e_inf_min_mev=abs(om) * e_loc_min_mev,
                e_inf_max_mev=abs(om) * e_loc_max_mev,
            )
        )
    return tuple(rows)


# ==============================================================================
# Benchmark 3: Vela-class non-rotating pulsar cooling and glitch budget
# ==============================================================================


def q_durca(rho_ratio: float, t9: float) -> float:
    """Representative direct-URCA neutrino emissivity ``[W m^-3]`` (``T_9 = T / 10^9 K``)."""
    return 4.0e26 * (rho_ratio ** (1.0 / 3.0)) * (t9**6)


def q_murca(rho_ratio: float, t9: float) -> float:
    """Representative modified-URCA neutrino emissivity ``[W m^-3]`` (``T_9 = T / 10^9 K``)."""
    return 1.0e20 * (rho_ratio ** (2.0 / 3.0)) * (t9**8)


@dataclass(frozen=True)
class VelaCoolingZone:
    """Redshifted neutrino luminosity ``L_{nu,inf} = Omega^2 V Q_nu`` for one pulsar zone."""

    zone: str
    process: str
    volume_m3: float
    omega_sq: float
    rho_ratio: float
    luminosities_w: dict[float, float]


def vela_cooling_zones(
    mass_solar: float = 1.4,
    dr_jr_m: float = 10.0e-6,
    r_bulk_m: float = 10.0e3,
    om2_l1: float = 0.6,
    rho_l2: float = 5.0,
    om2_l2: float = 0.1,
    t9_grid: Sequence[float] = (0.2, 0.3, 0.5, 1.0),
) -> tuple[VelaCoolingZone, VelaCoolingZone, VelaCoolingZone]:
    """Compare redshifted neutrino cooling across the JR shell, Layer 1 bulk, and Layer 2 sea."""
    star = reference_star(mass_solar)
    r0 = R0_OVER_LG * star.ell_g

    eta_jr = dr_jr_m / star.ell_g
    v_jr = 4.0 * math.pi * (r0**2) * dr_jr_m
    om2_jr = (ALPHA_0 * eta_jr) ** 2

    v_l1 = (4.0 / 3.0) * math.pi * (r_bulk_m**3)
    v_l2 = (4.0 / 3.0) * math.pi * (r0**3)

    jr_zone = VelaCoolingZone(
        zone="Barrier JR shell",
        process="dURCA",
        volume_m3=v_jr,
        omega_sq=om2_jr,
        rho_ratio=1.0,
        luminosities_w={t9: om2_jr * v_jr * q_durca(1.0, t9) for t9 in t9_grid},
    )
    l1_zone = VelaCoolingZone(
        zone="Layer 1 bulk",
        process="mURCA",
        volume_m3=v_l1,
        omega_sq=om2_l1,
        rho_ratio=1.0,
        luminosities_w={t9: om2_l1 * v_l1 * q_murca(1.0, t9) for t9 in t9_grid},
    )
    l2_zone = VelaCoolingZone(
        zone="Layer 2 chaotic sea",
        process="dURCA",
        volume_m3=v_l2,
        omega_sq=om2_l2,
        rho_ratio=rho_l2,
        luminosities_w={t9: om2_l2 * v_l2 * q_durca(rho_l2, t9) for t9 in t9_grid},
    )
    return (jr_zone, l1_zone, l2_zone)


@dataclass(frozen=True)
class VelaGlitchBudget:
    """Branch-invariant Vela inter-glitch waiting time and residual-heat evacuation budget."""

    n_lattice: int
    abs_delta_n_min: int
    delta_n_rad: float
    min_glitch_amp: float
    m_shell_over_m: float
    l_rad_w: float
    l_nu_w: float
    t9_l2: float
    dt_glitch_s: float
    dt_glitch_yr: float
    t_cool_burst_s: float
    t_cross_s: float


def vela_glitch_budget(
    n_lattice: int = 2_000_001,
    m_shell_over_m: float = 1.0e-2,
    l_rad_w: float = 7.0e29,
    l_nu_target_w: float | None = 5.0e31,
    t9_l2: float | None = None,
    de_res_j: float = 1.0e36,
    mass_solar: float = 1.4,
    rho_l2: float = 5.0,
    om2_l2: float = 0.1,
) -> VelaGlitchBudget:
    """Evaluate Vela-class branch-invariant glitch waiting time and burst cooling timescale.

    Uses the exact branch-preserving jump from ``calc.mhd_pulsar.min_branch_preserving_jump``:
    ``|Delta N_min| = 2`` for odd ``N`` and ``|Delta N_min| = 4`` for ``N ≡ 2 (mod 4)``,
    so ``|Delta P / P|_min = 2 |Delta N_min| / N = 8 delta_N / pi`` is branch-invariant.
    """
    star = reference_star(mass_solar)
    r0 = R0_OVER_LG * star.ell_g
    v_l2 = (4.0 / 3.0) * math.pi * (r0**3)

    d_n = admissible_delta_n(n_lattice)
    abs_dn = min_branch_preserving_jump(n_lattice)
    min_amp = 2.0 * abs_dn / n_lattice

    l_nu_t1 = om2_l2 * v_l2 * q_durca(rho_l2, 1.0)
    if t9_l2 is not None:
        l_nu_w = om2_l2 * v_l2 * q_durca(rho_l2, t9_l2)
        t9_val = t9_l2
    elif l_nu_target_w is not None:
        l_nu_w = l_nu_target_w
        t9_val = (l_nu_w / l_nu_t1) ** (1.0 / 6.0)
    else:
        raise ValueError("Provide either l_nu_target_w or t9_l2")

    dt_s = glitch_waiting_time(
        m_shell_over_m=m_shell_over_m,
        mc2_j=star.mc2_j,
        l_rad_w=l_rad_w,
        l_nu_w=l_nu_w,
        min_glitch_amp=min_amp,
    )
    t_cool_burst = de_res_j / l_nu_t1
    t_cross = barrier_crossing_metrics(mass_solar=mass_solar, n_lattice=n_lattice).t_cross_analytic_s

    return VelaGlitchBudget(
        n_lattice=n_lattice,
        abs_delta_n_min=abs_dn,
        delta_n_rad=d_n,
        min_glitch_amp=min_amp,
        m_shell_over_m=m_shell_over_m,
        l_rad_w=l_rad_w,
        l_nu_w=l_nu_w,
        t9_l2=t9_val,
        dt_glitch_s=dt_s,
        dt_glitch_yr=dt_s / SEC_PER_YEAR,
        t_cool_burst_s=t_cool_burst,
        t_cross_s=t_cross,
    )


__all__ = [
    "ALPHA_0",
    "BarrierCrossingMetrics",
    "Cl31Basis",
    "Layer2SpectralRow",
    "SEC_PER_YEAR",
    "SN1987ABenchmark",
    "SN1987ARow",
    "U_CRIT",
    "VelaCoolingZone",
    "VelaGlitchBudget",
    "WeakBimoduleOps",
    "acomm",
    "admissible_delta_n",
    "barrier_crossing_metrics",
    "centralizer_dimension",
    "cl31_basis",
    "comm",
    "conj_lr",
    "lattice_half_turn_omega",
    "layer2_spectral_split",
    "left_op",
    "mod2_noncommuting_pair",
    "p_weak_operator",
    "pauli_matrices",
    "phi_m2c",
    "psi_cl31",
    "q_durca",
    "q_murca",
    "right_op",
    "sn1987a_chirality_benchmark",
    "vela_cooling_zones",
    "vela_glitch_budget",
    "weak_bimodule_ops",
]
