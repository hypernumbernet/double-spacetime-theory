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
# Chiral electroweak algebra, 8D anticentralizer A(B) breaking, and CPTP Kraus
# ==============================================================================


@dataclass(frozen=True)
class ElectroweakOps:
    """Left-handed ``su(2)_L`` generators ``T_L^a = P_L J_a`` and right isospin ``Y_R = P_R J_3``."""

    t_l1: np.ndarray
    t_l2: np.ndarray
    t_l3: np.ndarray
    y_r: np.ndarray


def electroweak_ops(ops: WeakBimoduleOps | None = None) -> ElectroweakOps:
    """Construct chiral ``su(2)_L`` generators and right-handed hypercharge core ``P_R J_3``."""
    w = weak_bimodule_ops() if ops is None else ops
    return ElectroweakOps(
        t_l1=w.p_l @ w.j1,
        t_l2=w.p_l @ w.j2,
        t_l3=w.p_l @ w.j3,
        y_r=w.p_r @ w.j3,
    )


def hypercharge_op(y0: float, ops: WeakBimoduleOps | None = None) -> np.ndarray:
    """Weak hypercharge operator ``Y = P_R J_3 + y_0 I`` with ``y_0 = (B - L) / 2``."""
    w = weak_bimodule_ops() if ops is None else ops
    return w.p_r @ w.j3 + y0 * np.eye(16)


def electric_charge_op(y0: float, ops: WeakBimoduleOps | None = None) -> np.ndarray:
    """Parity-preserving vector electric charge ``Q = T_L^3 + Y = J_3 + y_0 I``."""
    w = weak_bimodule_ops() if ops is None else ops
    return w.j3 + y0 * np.eye(16)


def neutral_current_op(
    sin2_theta_w: float,
    y0: float,
    ops: WeakBimoduleOps | None = None,
) -> np.ndarray:
    """Neutral-current ``Z^0`` coupling operator ``Q_Z = T_L^3 - sin^2(theta_W) Q``."""
    w = weak_bimodule_ops() if ops is None else ops
    return (w.p_l @ w.j3) - sin2_theta_w * electric_charge_op(y0, w)


def anticentralizer_b_basis(
    basis: Cl31Basis | None = None,
) -> tuple[tuple[np.ndarray, ...], tuple[np.ndarray, ...]]:
    """Return the neutral ``A_0(B)`` and charged ``A_pm(B)`` 4D bases of ``A_{Cl(3,1)}(B)``."""
    b = cl31_basis() if basis is None else basis
    neutral = (b.e1, b.e2, b.e0 @ b.e1, b.e0 @ b.e2)
    charged = (b.e1 @ b.e3, b.e2 @ b.e3, b.e0 @ b.e1 @ b.e3, b.e0 @ b.e2 @ b.e3)
    return (neutral, charged)


@dataclass(frozen=True)
class ElectroweakMassSpectrum:
    """Gauge-boson mass-squared matrix ``M_{AB} = Tr([G_A, R_A]^T [G_B, R_A])`` and spectrum."""

    mass_sq_matrix: np.ndarray
    eigenvalues: np.ndarray
    m_gamma_sq: float
    m_w_sq: float
    m_z_sq: float
    cos2_theta_w: float
    rho_param: float


def electroweak_mass_matrix(
    a_mat: np.ndarray,
    g: float,
    gp: float,
    ops: WeakBimoduleOps | None = None,
) -> ElectroweakMassSpectrum:
    """Compute the 4x4 gauge-boson mass-squared matrix induced by ``Phi = R_A``."""
    ew = electroweak_ops(ops)
    phi = right_op(np.asarray(a_mat, dtype=float))
    gens = (g * ew.t_l1, g * ew.t_l2, g * ew.t_l3, gp * ew.y_r)
    comms = [comm(gen, phi) for gen in gens]
    m_sq = np.array(
        [[float(np.trace(ci.T @ cj)) for cj in comms] for ci in comms],
        dtype=float,
    )
    eigs = np.sort(np.linalg.eigvalsh(m_sq))
    cos2_tw = (g**2) / (g**2 + gp**2)
    m_gamma_sq = float(eigs[0])
    m_w_sq = float(0.5 * (eigs[1] + eigs[2]))
    m_z_sq = float(eigs[3])
    rho = m_w_sq / (m_z_sq * cos2_tw) if abs(m_z_sq) > 1e-15 else float("nan")
    return ElectroweakMassSpectrum(
        mass_sq_matrix=m_sq,
        eigenvalues=eigs,
        m_gamma_sq=m_gamma_sq,
        m_w_sq=m_w_sq,
        m_z_sq=m_z_sq,
        cos2_theta_w=cos2_tw,
        rho_param=rho,
    )


@dataclass(frozen=True)
class GenerationAnomalySummary:
    """Chiral gauge-anomaly coefficients and algebraic ``sin^2(theta_W)`` for one generation."""

    n_colors: int
    y_q: float
    su2_sq_u1: float
    grav_sq_u1: float
    color_sq_u1: float
    u1_cubed: float
    sin2_theta_w_alg: float


def generation_anomaly_summary(n_colors: int = 3, y_q: float = 1.0 / 6.0) -> GenerationAnomalySummary:
    """Evaluate gauge anomalies and ``Tr(T_{3L}^2) / Tr(Q^2)`` for ``N_c`` quark colors + 1 lepton."""
    su2_y = 2.0 * n_colors * y_q - 1.0
    grav_y = n_colors * (2.0 * y_q - ((y_q + 0.5) + (y_q - 0.5))) + (2.0 * (-0.5) - (0.0 + (-1.0)))
    color_y = 2.0 * y_q - ((y_q + 0.5) + (y_q - 0.5))
    y3 = n_colors * (2.0 * y_q**3 - ((y_q + 0.5) ** 3 + (y_q - 0.5) ** 3)) + (
        2.0 * (-0.5) ** 3 - (0.0**3 + (-1.0) ** 3)
    )
    tr_t3l_sq = 0.5 * (n_colors + 1.0)
    tr_q_sq = 2.0 * (n_colors * ((y_q + 0.5) ** 2 + (y_q - 0.5) ** 2) + 1.0)
    return GenerationAnomalySummary(
        n_colors=n_colors,
        y_q=y_q,
        su2_sq_u1=su2_y,
        grav_sq_u1=grav_y,
        color_sq_u1=color_y,
        u1_cubed=y3,
        sin2_theta_w_alg=tr_t3l_sq / tr_q_sq,
    )


def weak_kraus_ops(
    gamma_eff: float,
    t: float,
    omega_val: float,
    ops: WeakBimoduleOps | None = None,
) -> tuple[np.ndarray, np.ndarray]:
    """Exact closed-form finite-time Kraus operators ``(K_0(t), K_1(t))`` for nilpotent weak decay."""
    if gamma_eff < 0.0 or t < 0.0:
        raise ValueError("gamma_eff and t must be non-negative")
    w = weak_bimodule_ops() if ops is None else ops
    p_w = p_weak_operator(omega_val, w)
    decay = math.exp(-gamma_eff * t)
    k0 = np.eye(16) - (1.0 - math.sqrt(decay)) * (p_w @ w.p_dn)
    k1 = math.sqrt(1.0 - decay) * (p_w @ w.j_plus)
    return (k0, k1)


def two_pathway_cp_asymmetry(
    omega_val: float,
    gamma1: float,
    gamma2: float,
    a1: float,
    a2: float,
    phi1: float,
    phi2: float,
    delta1: float,
    delta2: float,
) -> tuple[float, float, float]:
    """Return ``(Gamma, Gamma_CP, Gamma - Gamma_CP)`` for coherent two-pathway weak decay."""
    c1 = math.sqrt(gamma1) * a1
    c2 = math.sqrt(gamma2) * a2
    amp = c1 * np.exp(1.0j * (phi1 + delta1)) + c2 * np.exp(1.0j * (phi2 + delta2))
    amp_cp = c1 * np.exp(1.0j * (-phi1 + delta1)) + c2 * np.exp(1.0j * (-phi2 + delta2))
    scale = abs(omega_val)
    rate = float(scale * (abs(amp) ** 2))
    rate_cp = float(scale * (abs(amp_cp) ** 2))
    return (rate, rate_cp, rate - rate_cp)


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


@dataclass(frozen=True)
class BarrierOscillationMetrics:
    """Signed-time vacuum oscillation phase and barrier MSW resonance scaling."""

    mass_solar: float
    n_lattice: int
    energy_mev: float
    delta_m2_ev2: float
    l_osc_m: float
    dphi_vac_analytic_rad: float
    dphi_vac_numeric_rad: float
    dphi_vac_naive_time_rad: float
    rho_msw_flat_kgm3: float
    rho_msw_barrier_floor_kgm3: float


def barrier_neutrino_oscillation_metrics(
    mass_solar: float,
    n_lattice: int,
    energy_mev: float = 15.0,
    delta_m2_ev2: float = 2.5e-3,
    cos_2theta: float = 0.956,
    y_e: float = 0.5,
    delta_r_hat: float = 0.5,
    n_grid: int = 20_000,
) -> BarrierOscillationMetrics:
    """Compute exact DST vacuum oscillation phase across the barrier and MSW resonance shift."""
    codata = load_codata()
    star = reference_star(mass_solar)
    d_n = admissible_delta_n(n_lattice)
    sin_d = math.sin(d_n)
    x_min_hat = sin_d / ALPHA_0

    hbar_c_gev_m = 1.973269804e-16
    g_f_gev_m2 = 1.1663788e-5
    m_u_kg = 1.66053906660e-27

    e_gev = energy_mev * 1.0e-3
    dm2_gev2 = delta_m2_ev2 * 1.0e-18
    m2_gev = math.sqrt(dm2_gev2)
    l_osc_m = 4.0 * math.pi * hbar_c_gev_m * e_gev / dm2_gev2

    x_grid = np.geomspace(x_min_hat, delta_r_hat, n_grid)
    u_grid = 1.0 / (R0_OVER_LG + x_grid)
    om_abs = np.maximum(np.abs(field_omega(u_grid)), sin_d)
    # Exact relativistic momentum splitting:
    # c(p_1 - p_2) = (sqrt(E^2) - sqrt(E^2 - Omega^2 m_2^2)) / Omega^2
    #              = m_2^2 / (E + sqrt(E^2 - Omega^2 m_2^2))
    dp_c = dm2_gev2 / (e_gev + np.sqrt(e_gev**2 - (om_abs * m2_gev) ** 2))
    dphi_num = _trapz(dp_c, x_grid) * (star.ell_g / hbar_c_gev_m)
    dphi_ana = (dm2_gev2 / (2.0 * e_gev)) * (delta_r_hat - x_min_hat) * (star.ell_g / hbar_c_gev_m)

    t_cross = star.tau_0 / (ALPHA_0 * sin_d)
    dphi_naive = 2.0 * math.pi * (codata.c_light * t_cross) / l_osc_m

    v_res_gev = dm2_gev2 * cos_2theta / (2.0 * e_gev)
    n_e_flat = v_res_gev / (math.sqrt(2.0) * g_f_gev_m2 * (hbar_c_gev_m**3))
    rho_flat = (m_u_kg / y_e) * n_e_flat
    rho_floor = sin_d * rho_flat

    return BarrierOscillationMetrics(
        mass_solar=mass_solar,
        n_lattice=n_lattice,
        energy_mev=energy_mev,
        delta_m2_ev2=delta_m2_ev2,
        l_osc_m=l_osc_m,
        dphi_vac_analytic_rad=dphi_ana,
        dphi_vac_numeric_rad=dphi_num,
        dphi_vac_naive_time_rad=dphi_naive,
        rho_msw_flat_kgm3=rho_flat,
        rho_msw_barrier_floor_kgm3=rho_floor,
    )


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
    "BarrierOscillationMetrics",
    "Cl31Basis",
    "ElectroweakMassSpectrum",
    "ElectroweakOps",
    "GenerationAnomalySummary",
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
    "anticentralizer_b_basis",
    "barrier_crossing_metrics",
    "barrier_neutrino_oscillation_metrics",
    "centralizer_dimension",
    "cl31_basis",
    "comm",
    "conj_lr",
    "electric_charge_op",
    "electroweak_mass_matrix",
    "electroweak_ops",
    "generation_anomaly_summary",
    "hypercharge_op",
    "lattice_half_turn_omega",
    "layer2_spectral_split",
    "left_op",
    "mod2_noncommuting_pair",
    "neutral_current_op",
    "p_weak_operator",
    "pauli_matrices",
    "phi_m2c",
    "psi_cl31",
    "q_durca",
    "q_murca",
    "right_op",
    "sn1987a_chirality_benchmark",
    "two_pathway_cp_asymmetry",
    "vela_cooling_zones",
    "vela_glitch_budget",
    "weak_bimodule_ops",
    "weak_kraus_ops",
]
