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
# Three-generation Yukawa / Jarlskog CP invariant, Type-I seesaw, and 1-loop RG
# ==============================================================================


def a0_complex_yukawa_op(
    y_u: complex,
    y_d: complex,
    basis: Cl31Basis | None = None,
) -> np.ndarray:
    """Construct neutral Yukawa element ``A_0 in A_0(B)`` from complex ``(y_u, y_d)``."""
    b = cl31_basis() if basis is None else basis
    e1, e2, e01, e02 = anticentralizer_b_basis(b)[0]
    c1 = 0.5 * (y_u.real + y_d.real)
    c2 = 0.5 * (y_u.imag + y_d.imag)
    c3 = 0.5 * (y_u.imag - y_d.imag)
    c4 = 0.5 * (y_d.real - y_u.real)
    return c1 * e1 + c2 * e2 + c3 * e01 + c4 * e02


def ckm_matrix(theta12: float, theta23: float, theta13: float, delta_km: float) -> np.ndarray:
    """Standard 3-generation unitary CKM mixing matrix."""
    c12, s12 = math.cos(theta12), math.sin(theta12)
    c23, s23 = math.cos(theta23), math.sin(theta23)
    c13, s13 = math.cos(theta13), math.sin(theta13)
    eid = np.exp(1.0j * delta_km)
    return np.array(
        [
            [c12 * c13, s12 * c13, s13 * np.conj(eid)],
            [-s12 * c23 - c12 * s23 * s13 * eid, c12 * c23 - s12 * s23 * s13 * eid, s23 * c13],
            [s12 * s23 - c12 * c23 * s13 * eid, -c12 * s23 - s12 * c23 * s13 * eid, c23 * c13],
        ],
        dtype=complex,
    )


def jarlskog_from_yukawa(
    y_u: np.ndarray,
    y_d: np.ndarray,
) -> tuple[complex, float, float, float]:
    """Return ``(det([H_u, H_d]), Delta_u, Delta_d, J_CP)`` for 3x3 complex Yukawa matrices."""
    h_u = y_u @ y_u.conj().T
    h_d = y_d @ y_d.conj().T
    det_comm = complex(np.linalg.det(h_u @ h_d - h_d @ h_u))
    u_sq = np.sort(np.linalg.eigvalsh(h_u))
    d_sq = np.sort(np.linalg.eigvalsh(h_d))
    delta_u = float((u_sq[2] - u_sq[1]) * (u_sq[2] - u_sq[0]) * (u_sq[1] - u_sq[0]))
    delta_d = float((d_sq[2] - d_sq[1]) * (d_sq[2] - d_sq[0]) * (d_sq[1] - d_sq[0]))
    j_cp = float(np.imag(det_comm) / (2.0 * delta_u * delta_d))
    return (det_comm, delta_u, delta_d, j_cp)


@dataclass(frozen=True)
class OneLoopRGResult:
    """One-loop electroweak RG running from DST's algebraic ``sin^2(theta_W) = 3/8``."""

    n_higgs: int
    b1: float
    b2: float
    b3: float
    lambda_12_gev: float
    alpha_u_inv_12: float
    sw2_three_unif: float
    lambda_gut_gev: float
    sw2_from_planck: float
    sw2_from_charge_scale: float


def one_loop_ew_rg_running(
    n_higgs: int = 2,
    n_gen: int = 3,
    m_z_gev: float = 91.1876,
    alpha_em_inv_mz: float = 127.951,
    alpha_s_mz: float = 0.1180,
    sw2_obs_mz: float = 0.23122,
) -> OneLoopRGResult:
    """Evaluate 1-loop RG evolution of ``sin^2(theta_W)`` from ``3/8`` down to ``M_Z``."""
    codata = load_codata()
    hbar_c_gev_m = 1.973269804e-16
    ell_p = math.sqrt(codata.hbar * codata.G / (codata.c_light**3))
    ell_q = math.sqrt(codata.alpha) * ell_p
    lambda_p = hbar_c_gev_m / ell_p
    lambda_q = hbar_c_gev_m / ell_q

    alpha_em = 1.0 / alpha_em_inv_mz
    b1 = (4.0 / 3.0) * n_gen + 0.1 * n_higgs
    b2 = -(22.0 / 3.0) + (4.0 / 3.0) * n_gen + (n_higgs / 6.0)
    b3 = -11.0 + (4.0 / 3.0) * n_gen

    slope = (5.0 / (16.0 * math.pi)) * alpha_em * (b1 - b2)
    t_12 = (0.375 - sw2_obs_mz) / slope
    lambda_12 = m_z_gev * math.exp(t_12)
    alpha_u_inv = (sw2_obs_mz / alpha_em) - (b2 / (2.0 * math.pi)) * t_12

    sw2_3u = ((3.0 / 5.0) * (b2 - b3) + (b1 - b2) * (alpha_em / alpha_s_mz)) / (
        (b1 - b2) + (8.0 / 5.0) * (b2 - b3)
    )
    t_gut = (0.375 - sw2_3u) / slope
    lambda_gut = m_z_gev * math.exp(t_gut)

    sw2_planck = 0.375 - slope * math.log(lambda_p / m_z_gev)
    sw2_charge = 0.375 - slope * math.log(lambda_q / m_z_gev)

    return OneLoopRGResult(
        n_higgs=n_higgs,
        b1=b1,
        b2=b2,
        b3=b3,
        lambda_12_gev=lambda_12,
        alpha_u_inv_12=alpha_u_inv,
        sw2_three_unif=sw2_3u,
        lambda_gut_gev=lambda_gut,
        sw2_from_planck=sw2_planck,
        sw2_from_charge_scale=sw2_charge,
    )


def type_i_seesaw_masses(m_d: float, m_r: float) -> tuple[float, float]:
    """Return ``(m_light, m_heavy)`` magnitudes for a Type-I seesaw pair ``(m_D, M_R)``."""
    disc = math.sqrt(m_r**2 + 4.0 * m_d**2)
    m_heavy = 0.5 * (m_r + disc)
    m_light = (m_d**2) / m_heavy
    return (m_light, m_heavy)


# ==============================================================================
# Signed-time Dirac H_Omega barrier scattering, chirality flip, MSW, and seesaw
# ==============================================================================


@dataclass(frozen=True)
class BimoduleDiracOps:
    """Real 16D Cl(3,1) bimodule realization of the signed-time Dirac operators."""

    alpha_1: np.ndarray
    alpha_2: np.ndarray
    alpha_3: np.ndarray
    beta_d: np.ndarray
    omega_dual: np.ndarray

    @property
    def alphas(self) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        return (self.alpha_1, self.alpha_2, self.alpha_3)


def bimodule_dirac_ops(basis: Cl31Basis | None = None) -> BimoduleDiracOps:
    """Construct ``alpha_bim^k = L_{e0 ek}``, ``beta_bim = -L_{e0} R_B``, and ``omega_bim = -L_I``."""
    b = cl31_basis() if basis is None else basis
    ops = weak_bimodule_ops(b)
    return BimoduleDiracOps(
        alpha_1=left_op(b.e0 @ b.e1),
        alpha_2=left_op(b.e0 @ b.e2),
        alpha_3=left_op(b.e0 @ b.e3),
        beta_d=-ops.i_eff @ left_op(b.e0),
        omega_dual=ops.i_eff @ ops.gamma5,
    )


@dataclass(frozen=True)
class ObliqueBarrierScattering:
    """Exact 3+1D H_Omega single sign-flip barrier scattering (Omega: +Omega0 -> -Omega0)."""

    energy: float
    m0: float
    theta_rad: float
    k_tot: float
    k_perp: float
    k_z: float
    r_tot: float
    t_tot: float
    eta_spin_mix: float
    r_flip: float
    r_pres: float
    t_flip: float
    t_pres: float
    p_flip_tot: float
    gamma5_incident: float
    gamma5_reflected_flip: float
    gamma5_transmitted_pres: float


def h_omega_oblique_barrier_scattering(
    energy: float,
    m0: float,
    theta_rad: float = 0.0,
) -> ObliqueBarrierScattering:
    """Evaluate exact 3+1D transmission, reflection, and helicity/chirality flip across
    a discrete sign-flip barrier ``Omega: +Omega_0 -> -Omega_0`` (``M_0 = m Omega_0``).
    """
    if m0 < 0.0 or energy <= m0:
        raise ValueError("Propagating barrier scattering requires energy > m0 >= 0")
    if not (0.0 <= theta_rad < 0.5 * math.pi):
        raise ValueError("Incident angle theta_rad must lie in [0, pi/2)")

    k_tot = math.sqrt(energy**2 - m0**2)
    sin_th = math.sin(theta_rad)
    cos_th = math.cos(theta_rad)
    k_perp = k_tot * sin_th
    k_z = k_tot * cos_th

    r_tot = (m0**2) / (m0**2 + k_z**2)
    t_tot = (k_z**2) / (m0**2 + k_z**2)
    eta = r_tot * (sin_th**2)
    r_flip = r_tot * (1.0 - eta)
    r_pres = r_tot * eta
    t_flip = t_tot * eta
    t_pres = t_tot * (1.0 - eta)
    g5_mag = k_tot / energy

    return ObliqueBarrierScattering(
        energy=energy,
        m0=m0,
        theta_rad=theta_rad,
        k_tot=k_tot,
        k_perp=k_perp,
        k_z=k_z,
        r_tot=r_tot,
        t_tot=t_tot,
        eta_spin_mix=eta,
        r_flip=r_flip,
        r_pres=r_pres,
        t_flip=t_flip,
        t_pres=t_pres,
        p_flip_tot=r_flip + t_flip,
        gamma5_incident=-g5_mag,
        gamma5_reflected_flip=+g5_mag,
        gamma5_transmitted_pres=-g5_mag,
    )


@dataclass(frozen=True)
class ObliqueFluxAverages:
    """Exact isotropic hemisphere flux-weighted averages (weight ``2 cos(theta) sin(theta) dtheta``)."""

    x_ratio: float
    r_tot_flux: float
    t_tot_flux: float
    r_flip_flux: float
    r_pres_flux: float
    t_flip_flux: float
    t_pres_flux: float
    p_flip_flux: float


def h_omega_oblique_flux_averages(energy: float, m0: float) -> ObliqueFluxAverages:
    """Exact closed-form isotropic incident-hemisphere flux averages for a single sign-flip barrier."""
    if m0 < 0.0 or energy <= m0:
        raise ValueError("Propagating flux averages require energy > m0 >= 0")
    if m0 == 0.0:
        return ObliqueFluxAverages(
            x_ratio=0.0,
            r_tot_flux=0.0,
            t_tot_flux=1.0,
            r_flip_flux=0.0,
            r_pres_flux=0.0,
            t_flip_flux=0.0,
            t_pres_flux=1.0,
            p_flip_flux=0.0,
        )
    k_tot = math.sqrt(energy**2 - m0**2)
    x = m0 / k_tot
    x2 = x * x
    log_term = math.log1p(1.0 / x2)
    r_tot_f = x2 * log_term
    t_tot_f = 1.0 - r_tot_f
    r_flip_f = x2 * ((1.0 + x2) * log_term - 1.0)
    r_pres_f = r_tot_f - r_flip_f
    t_flip_f = x2 * ((1.0 + 2.0 * x2) * log_term - 2.0)
    t_pres_f = t_tot_f - t_flip_f
    return ObliqueFluxAverages(
        x_ratio=x,
        r_tot_flux=r_tot_f,
        t_tot_flux=t_tot_f,
        r_flip_flux=r_flip_f,
        r_pres_flux=r_pres_f,
        t_flip_flux=t_flip_f,
        t_pres_flux=t_pres_f,
        p_flip_flux=r_flip_f + t_flip_f,
    )


@dataclass(frozen=True)
class ObliqueSlabScattering:
    """Exact 3+1D H_Omega negative-time slab scattering (+Omega0 -> -Omega0 [L_*] -> +Omega0)."""

    energy: float
    m0: float
    theta_rad: float
    width_tortoise: float
    k_z: float
    r_tot: float
    t_tot: float
    eta_spin_mix: float
    r_flip: float
    r_pres: float
    t_flip: float
    t_pres: float


def h_omega_oblique_slab_scattering(
    energy: float,
    m0: float,
    theta_rad: float,
    width_tortoise: float,
) -> ObliqueSlabScattering:
    """Exact 3+1D Fabry-Perot reflection and helicity-flip across a negative-time slab of tortoise width ``L_*``."""
    if m0 < 0.0 or energy <= m0:
        raise ValueError("Propagating slab scattering requires energy > m0 >= 0")
    if width_tortoise < 0.0:
        raise ValueError("width_tortoise must be non-negative")
    if not (0.0 <= theta_rad < 0.5 * math.pi):
        raise ValueError("Incident angle theta_rad must lie in [0, pi/2)")

    k_tot = math.sqrt(energy**2 - m0**2)
    sin_th = math.sin(theta_rad)
    k_z = k_tot * math.cos(theta_rad)
    e_eff2 = m0**2 + k_z**2
    sin2_kl = math.sin(k_z * width_tortoise) ** 2
    num = 4.0 * e_eff2 * (m0**2) * sin2_kl
    den = (k_z**4) + num
    r_tot = num / den
    t_tot = (k_z**4) / den
    eta = ((m0**2) / e_eff2) * (sin_th**2)
    return ObliqueSlabScattering(
        energy=energy,
        m0=m0,
        theta_rad=theta_rad,
        width_tortoise=width_tortoise,
        k_z=k_z,
        r_tot=r_tot,
        t_tot=t_tot,
        eta_spin_mix=eta,
        r_flip=r_tot * (1.0 - eta),
        r_pres=r_tot * eta,
        t_flip=0.0,
        t_pres=t_tot,
    )


def h_omega_smooth_tanh_reflection(
    energy: float,
    m0: float,
    width_tortoise: float,
    theta_rad: float = 0.0,
) -> float:
    """Exact Poschl-Teller reflection probability for a smooth barrier ``M(z_*) = -M_0 tanh(z_*/w)``."""
    if m0 < 0.0 or energy <= m0:
        raise ValueError("Propagating smooth-barrier reflection requires energy > m0 >= 0")
    if width_tortoise < 0.0:
        raise ValueError("width_tortoise must be non-negative")
    k_z = math.sqrt(energy**2 - m0**2) * math.cos(theta_rad)
    if width_tortoise == 0.0:
        return (m0**2) / (m0**2 + k_z**2)
    s2 = math.sin(math.pi * m0 * width_tortoise) ** 2
    sh2 = math.sinh(math.pi * k_z * width_tortoise) ** 2
    return s2 / (sh2 + s2)


@dataclass(frozen=True)
class ChiralMSWBarrierScattering:
    """Exact 1D H_Omega barrier scattering with chiral MSW potentials ``V_L P_L + V_R P_R``."""

    e_eff_1: float
    e_eff_2: float
    m_1: float
    m_2: float
    propagating_2: bool
    r_flip: float
    t_pres: float


def h_omega_chiral_msw_barrier(
    energy: float,
    m_1: float,
    m_2: float,
    v_l1: float,
    v_r1: float,
    v_l2: float,
    v_r2: float,
) -> ChiralMSWBarrierScattering:
    """Exact 1D reflection (chirality-flipping) and transmission (chirality-preserving)
    across a barrier with signed masses ``(M_1, M_2)`` and chiral potentials ``(V_{L,j}, V_{R,j})``.
    """
    e1 = energy - 0.5 * (v_l1 + v_r1)
    e2 = energy - 0.5 * (v_l2 + v_r2)
    if abs(e1) <= abs(m_1):
        raise ValueError("Incident region must be propagating (|E_eff,1| > |M_1|)")
    if abs(e2) <= abs(m_2):
        return ChiralMSWBarrierScattering(
            e_eff_1=e1,
            e_eff_2=e2,
            m_1=m_1,
            m_2=m_2,
            propagating_2=False,
            r_flip=1.0,
            t_pres=0.0,
        )
    k1 = math.sqrt(e1**2 - m_1**2)
    k2 = math.sqrt(e2**2 - m_2**2)
    s1_e = 1.0 if e1 > 0.0 else -1.0
    s2_e = 1.0 if e2 > 0.0 else -1.0
    a1 = m_1 / (e1 + s1_e * k1)
    a2 = m_2 / (e2 + s2_e * k2)
    r_amp = (a1 - a2) / (1.0 - a1 * a2)
    r_prob = r_amp**2
    return ChiralMSWBarrierScattering(
        e_eff_1=e1,
        e_eff_2=e2,
        m_1=m_1,
        m_2=m_2,
        propagating_2=True,
        r_flip=r_prob,
        t_pres=1.0 - r_prob,
    )


@dataclass(frozen=True)
class SeesawBarrierScattering:
    """1D H_Omega sign-flip barrier scattering in the Type-I seesaw (Dirac ``m_D`` + Majorana ``M_R``) sector."""

    m_light: float
    m_heavy: float
    sin2_theta_s: float
    heavy_channel_open: bool
    r_to_sterile_at_barrier: float
    r_to_antinu_at_barrier: float
    r_to_sterile_asymp: float
    r_to_antinu_asymp: float


def h_omega_seesaw_barrier_scattering(
    energy: float,
    m_d: float,
    m_r: float,
    omega_0: float = 1.0,
) -> SeesawBarrierScattering:
    """Evaluate sterile ``nu_L -> nu_R`` vs ``Delta L = 2`` active ``nu_L -> bar_nu_R`` barrier reflection."""
    if energy <= 0.0 or m_d < 0.0 or m_r < 0.0 or omega_0 <= 0.0:
        raise ValueError("Require energy > 0, omega_0 > 0, m_d >= 0, m_r >= 0")
    m_light, m_heavy = type_i_seesaw_masses(m_d, m_r)
    if m_light * omega_0 >= energy:
        raise ValueError("Light seesaw eigenstate must be above barrier threshold (m_light * Omega_0 < E)")
    disc = math.sqrt(m_r**2 + 4.0 * m_d**2)
    if disc == 0.0:
        sin2_th = 0.0
        cos2_th = 1.0
    else:
        cos2_th = 0.5 * (1.0 + m_r / disc)
        sin2_th = 0.5 * (1.0 - m_r / disc)

    r1_sq = (m_light * omega_0 / energy) ** 2
    if m_heavy * omega_0 < energy:
        r2_sq = (m_heavy * omega_0 / energy) ** 2
        r_ster_0 = (m_d * omega_0 / energy) ** 2
        r_anti_0 = 0.0
        if m_r == 0.0:
            r_ster_inf = r_ster_0
            r_anti_inf = 0.0
        else:
            r_ster_inf = cos2_th * sin2_th * (r1_sq + r2_sq)
            r_anti_inf = (cos2_th**2) * r1_sq + (sin2_th**2) * r2_sq
        return SeesawBarrierScattering(
            m_light=m_light,
            m_heavy=m_heavy,
            sin2_theta_s=sin2_th,
            heavy_channel_open=True,
            r_to_sterile_at_barrier=r_ster_0,
            r_to_antinu_at_barrier=r_anti_0,
            r_to_sterile_asymp=r_ster_inf,
            r_to_antinu_asymp=r_anti_inf,
        )
    # Heavy eigenstate kinematically closed (evanescent): only light Majorana state propagates
    return SeesawBarrierScattering(
        m_light=m_light,
        m_heavy=m_heavy,
        sin2_theta_s=sin2_th,
        heavy_channel_open=False,
        r_to_sterile_at_barrier=sin2_th * r1_sq,
        r_to_antinu_at_barrier=cos2_th * r1_sq,
        r_to_sterile_asymp=sin2_th * r1_sq,
        r_to_antinu_asymp=cos2_th * r1_sq,
    )


@dataclass(frozen=True)
class AdiabaticSpinOrbitFlip:
    """Profile-independent adiabatic Berry/WKB spin-orbit phase and transmitted helicity flip."""

    phi_so_rad: float
    geom_angle_rad: float
    t_flip_adiabatic: float
    t_pres_adiabatic: float


def h_omega_spin_orbit_adiabatic_flip(
    energy: float,
    m0: float,
    theta_rad: float,
    n_grid: int = 20_000,
) -> AdiabaticSpinOrbitFlip:
    """Evaluate exact adiabatic transmitted helicity flip under simultaneously varying
    ``K_perp(z_*) = p_perp Omega(z_*)^2`` and ``M(z_*) = m Omega(z_*)`` across ``Omega: +Omega0 -> -Omega0``.
    """
    if m0 <= 0.0 or energy <= m0:
        raise ValueError("Require energy > m0 > 0")
    if not (0.0 <= theta_rad < 0.5 * math.pi):
        raise ValueError("theta_rad must lie in [0, pi/2)")
    k_tot = math.sqrt(energy**2 - m0**2)
    kx0 = k_tot * math.sin(theta_rad)
    # Dimensionless variable u = Omega / Omega0 in [-1, 1]:
    # R_signed(u) = u * sqrt(m0^2 + (kx0 * u)^2), dpsi/du = (m0 * kx0) / (m0^2 + (kx0 * u)^2)
    u_grid = np.linspace(-1.0, 1.0, n_grid + 1)
    r2 = (u_grid**2) * (m0**2 + (kx0 * u_grid) ** 2)
    integrand = (energy / np.sqrt(energy**2 - r2)) * (m0 * kx0) / (m0**2 + (kx0 * u_grid) ** 2)
    phi_so = _trapz(integrand, u_grid)
    geom_ang = math.atan((energy / m0) * math.tan(theta_rad))
    t_flip = math.sin(0.5 * phi_so - geom_ang) ** 2
    return AdiabaticSpinOrbitFlip(
        phi_so_rad=phi_so,
        geom_angle_rad=geom_ang,
        t_flip_adiabatic=t_flip,
        t_pres_adiabatic=1.0 - t_flip,
    )


@dataclass(frozen=True)
class SpinOrbitPolarizationResult:
    """Transverse spin-orbit polarization filtering ``(T_+, T_-, P_T)`` across a smooth ``tanh`` barrier."""

    t_plus: float
    t_minus: float
    polarization: float


def h_omega_varying_omega_spin_polarization(
    energy: float,
    m0: float,
    theta_rad: float,
    width_tortoise: float,
    n_steps: int = 3_000,
) -> SpinOrbitPolarizationResult:
    """Integrate the decoupled ``S_T = +-1`` 2x2 blocks for ``Omega(z_*)/Omega_0 = -tanh(z_*/w)``
    with simultaneously varying ``K_perp(z_*) = K_perp0 (Omega/Omega_0)^2`` and ``M(z_*) = M_0 (Omega/Omega_0)``.
    """
    if m0 <= 0.0 or energy <= m0 or width_tortoise <= 0.0:
        raise ValueError("Require energy > m0 > 0 and width_tortoise > 0")
    s1 = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
    s2 = np.array([[0.0, -1.0j], [1.0j, 0.0]], dtype=complex)
    s3 = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)
    i2 = np.eye(2, dtype=complex)

    k_tot = math.sqrt(energy**2 - m0**2)
    kx0 = k_tot * math.sin(theta_rad)
    z_lim = max(12.0 * width_tortoise, 2.0)
    zs = np.linspace(z_lim, -z_lim, n_steps + 1)
    h_st = float(zs[1] - zs[0])

    def _solve_block(s_val: float) -> float:
        def _modes(m_sgn: float) -> tuple[np.ndarray, np.ndarray]:
            k_mat = s3 @ (energy * i2 - kx0 * s1 - s_val * m_sgn * s2)
            _, evecs = np.linalg.eig(k_mat)
            u_r = u_l = None
            for idx in range(2):
                v = evecs[:, idx]
                jz = float(np.real(v.conj() @ s3 @ v))
                if jz > 0.0:
                    u_r = v / math.sqrt(jz)
                else:
                    u_l = v / math.sqrt(-jz)
            assert u_r is not None and u_l is not None
            return u_r, u_l

        ur_in, ul_in = _modes(+m0)
        ur_out, _ = _modes(-m0)
        y = ur_out.copy()
        for idx in range(n_steps):
            z = float(zs[idx])

            def _rhs(zv: float, yv: np.ndarray) -> np.ndarray:
                u = -math.tanh(zv / width_tortoise)
                return (1.0j * s3 @ (energy * i2 - (kx0 * u * u) * s1 - s_val * (m0 * u) * s2)) @ yv

            k1 = _rhs(z, y)
            k2 = _rhs(z + 0.5 * h_st, y + 0.5 * h_st * k1)
            k3 = _rhs(z + 0.5 * h_st, y + 0.5 * h_st * k2)
            k4 = _rhs(z + h_st, y + h_st * k3)
            y = y + (h_st / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
        coeffs = np.linalg.solve(np.column_stack([ur_in, ul_in]), y)
        return float(abs(1.0 / coeffs[0]) ** 2)

    t_p = _solve_block(+1.0)
    t_m = _solve_block(-1.0)
    pol = (t_p - t_m) / (t_p + t_m)
    return SpinOrbitPolarizationResult(t_plus=t_p, t_minus=t_m, polarization=pol)


@dataclass(frozen=True)
class WeylMSWObliqueScattering:
    """Exact 3+1D oblique chirality-preserving Weyl scattering across a chiral MSW potential step."""

    k_1: float
    k_2: float
    theta1_rad: float
    theta2_rad: float | None
    critical_angle_rad: float | None
    total_reflection: bool
    r_pres: float
    t_pres: float


def h_omega_weyl_msw_oblique(
    energy: float,
    v_1: float,
    v_2: float,
    theta1_rad: float,
) -> WeylMSWObliqueScattering:
    """Exact 3+1D massless left-handed Weyl Fresnel reflection and critical total-reflection angle
    across a chiral MSW potential step ``V_L: V_1 -> V_2`` (strictly chirality-preserving).
    """
    k1 = abs(energy - v_1)
    k2 = abs(energy - v_2)
    if k1 <= 0.0:
        raise ValueError("Incident region requires E != V_1")
    if not (0.0 <= theta1_rad < 0.5 * math.pi):
        raise ValueError("theta1_rad must lie in [0, pi/2)")
    crit = math.asin(k2 / k1) if k2 < k1 else None
    sin_th2 = (k1 / k2) * math.sin(theta1_rad) if k2 > 0.0 else float("inf")
    if sin_th2 >= 1.0:
        return WeylMSWObliqueScattering(
            k_1=k1,
            k_2=k2,
            theta1_rad=theta1_rad,
            theta2_rad=None,
            critical_angle_rad=crit,
            total_reflection=True,
            r_pres=1.0,
            t_pres=0.0,
        )
    th2 = math.asin(sin_th2)
    r_w = (math.sin(0.5 * (theta1_rad - th2)) ** 2) / (math.cos(0.5 * (theta1_rad + th2)) ** 2)
    return WeylMSWObliqueScattering(
        k_1=k1,
        k_2=k2,
        theta1_rad=theta1_rad,
        theta2_rad=th2,
        critical_angle_rad=crit,
        total_reflection=False,
        r_pres=r_w,
        t_pres=1.0 - r_w,
    )


def _binary_entropy(x: float) -> float:
    if x <= 0.0 or x >= 1.0:
        return 0.0
    return -x * math.log(x) - (1.0 - x) * math.log(1.0 - x)


@dataclass(frozen=True)
class SeesawBogoliubovSpectrum:
    """Dynamical sign-flip Bogoliubov pair creation in the Type-I seesaw ``(m_D, M_R)`` sector."""

    m_light: float
    m_heavy: float
    beta_light_sq: float
    beta_heavy_sq: float
    n_active: float
    n_sterile: float
    p_anom_active_active: float
    p_anom_active_sterile: float
    s_ee_light: float
    s_ee_heavy: float


def h_omega_seesaw_bogoliubov(
    momentum: float,
    m_d: float,
    m_r: float,
    omega_0: float = 1.0,
) -> SeesawBogoliubovSpectrum:
    """Compute exact dynamical-collapse Bogoliubov pair numbers, ``Delta L = 2`` anomalous
    pair correlation, and mode entanglement entropies for a rapid flip ``Omega: +Omega_0 -> -Omega_0``.
    """
    if momentum <= 0.0 or omega_0 <= 0.0 or m_d < 0.0 or m_r < 0.0:
        raise ValueError("Require momentum > 0, omega_0 > 0, m_d >= 0, m_r >= 0")
    m_light, m_heavy = type_i_seesaw_masses(m_d, m_r)
    m1 = -m_light
    m2 = m_heavy
    disc = math.sqrt(m_r**2 + 4.0 * m_d**2)
    if disc == 0.0:
        c2, s2, cs = 1.0, 0.0, 0.0
    else:
        c2 = 0.5 * (1.0 + m_r / disc)
        s2 = 0.5 * (1.0 - m_r / disc)
        cs = math.sqrt(c2 * s2)

    kp = omega_0 * momentum
    e1_sq = kp**2 + m1**2
    e2_sq = kp**2 + m2**2
    b1_sq = (m1**2) / e1_sq
    b2_sq = (m2**2) / e2_sq
    n_act = c2 * b1_sq + s2 * b2_sq
    n_ster = s2 * b1_sq + c2 * b2_sq
    # Anomalous pair correlations P_ab = (O diag(a1 b1, a2 b2) O^T)_ab with a_j b_j = -i kp m_j / (kp^2 + m_j^2)
    ab1 = kp * m1 / e1_sq
    ab2 = kp * m2 / e2_sq
    p_aa = abs(c2 * ab1 + s2 * ab2)
    p_as = abs(cs * (ab2 - ab1))
    return SeesawBogoliubovSpectrum(
        m_light=m_light,
        m_heavy=m_heavy,
        beta_light_sq=b1_sq,
        beta_heavy_sq=b2_sq,
        n_active=n_act,
        n_sterile=n_ster,
        p_anom_active_active=p_aa,
        p_anom_active_sterile=p_as,
        s_ee_light=_binary_entropy(b1_sq),
        s_ee_heavy=_binary_entropy(b2_sq),
    )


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


@dataclass(frozen=True)
class MSWGradientRow:
    """Comparison of geometric ``|d ln|Omega|/dr|`` against power-law density gradient ``3/r``."""

    radius_m: float
    u: float
    omega: float
    dln_omega_dr: float
    geom_over_density_ratio: float


def signed_time_msw_gradient_profile(
    mass_solar: float = 3.0,
    radii_km: Sequence[float] = (2.42, 2.50, 3.0, 5.0, 10.0, 50.0, 500.0, 5000.0),
    density_power: float = 3.0,
) -> tuple[MSWGradientRow, ...]:
    """Evaluate the signed-time geometric MSW gradient ``d ln|Omega|/dr`` across Layer 1."""
    star = reference_star(mass_solar)
    rows: list[MSWGradientRow] = []
    for r_km in radii_km:
        r_m = r_km * 1.0e3
        u_val = star.ell_g / r_m
        om = float(field_omega(u_val))
        dr = r_m * 1.0e-6
        om_p = float(field_omega(star.ell_g / (r_m + dr)))
        om_m = float(field_omega(star.ell_g / (r_m - dr)))
        dln_om = (math.log(abs(om_p)) - math.log(abs(om_m))) / (2.0 * dr)
        rows.append(
            MSWGradientRow(
                radius_m=r_m,
                u=u_val,
                omega=om,
                dln_omega_dr=dln_om,
                geom_over_density_ratio=abs(dln_om) / (density_power / r_m),
            )
        )
    return tuple(rows)


def barrier_matter_locking_max_mixing(
    mass_solar: float = 3.0,
    n_lattice: int = 1_000_001,
    energy_mev: float = 15.0,
    delta_m2_ev2: float = 2.5e-3,
    theta_rad: float = 0.15,
    rho_r0_kgm3: float = 1.0e15,
    y_e: float = 0.3,
    r_max_km: float = 50.0,
    n_grid: int = 5_000,
) -> tuple[float, float]:
    """Return ``(max sin^2(2 theta_m), barrier MSW matter phase [rad])`` over ``[r_0+x_min, r_max]``."""
    star = reference_star(mass_solar)
    r0 = R0_OVER_LG * star.ell_g
    sin_d = math.sin(admissible_delta_n(n_lattice))
    x_min = (star.ell_g / ALPHA_0) * sin_d

    hbar_c_gev_m = 1.973269804e-16
    g_f_gev_m2 = 1.1663788e-5
    m_u_kg = 1.66053906660e-27

    e_gev = energy_mev * 1.0e-3
    dm2_gev2 = delta_m2_ev2 * 1.0e-18
    omega_vac = dm2_gev2 / (2.0 * e_gev * hbar_c_gev_m)

    r_grid = r0 + np.geomspace(x_min, r_max_km * 1.0e3 - r0, n_grid)
    om_grid = np.maximum(np.abs(field_omega(star.ell_g / r_grid)), sin_d)
    rho_grid = rho_r0_kgm3 * (r0 / r_grid) ** 3
    ne_grid = y_e * rho_grid / m_u_kg
    v_cc_gev = math.sqrt(2.0) * g_f_gev_m2 * (hbar_c_gev_m**3) * ne_grid
    omega_mat = v_cc_gev / (hbar_c_gev_m * om_grid)

    sin2_2thm = (omega_vac * math.sin(2.0 * theta_rad)) ** 2 / (
        (omega_vac * math.cos(2.0 * theta_rad) - omega_mat) ** 2
        + (omega_vac * math.sin(2.0 * theta_rad)) ** 2
    )
    mask_bar = r_grid <= r0 + 0.5 * star.ell_g
    phi_msw_bar = _trapz(omega_mat[mask_bar], r_grid[mask_bar])
    return (float(np.max(sin2_2thm)), phi_msw_bar)


@dataclass(frozen=True)
class HKBranchYield:
    """Hyper-Kamiokande IBD event yield forecast for a Galactic delayed secondary burst."""

    energy_mev: float
    sigma_ibd_m2: float
    events_equipartition: float
    events_barnue_dominated: float


def hyper_k_branch_a2_yields(
    distance_kpc: float = 10.0,
    delta_e2_j: float = 3.0e46,
    fiducial_kton: float = 187.0,
    energies_mev: Sequence[float] = (15.0, 25.0, 35.0),
) -> tuple[HKBranchYield, ...]:
    """Compute Hyper-Kamiokande IBD event yields for Branch A2 (vs 0 for Branch A1)."""
    codata = load_codata()
    n_protons = (fiducial_kton * 1.0e6 / 0.018015) * 2.0 * codata.n_a
    dist_m = distance_kpc * 3.085677581491367e19
    mev_j = 1.0e6 * codata.e_charge
    rows: list[HKBranchYield] = []
    for e_mev in energies_mev:
        e_e = e_mev - 1.293
        p_e = math.sqrt(e_e**2 - 0.511**2)
        sigma_m2 = 9.52e-48 * e_e * p_e
        n_nu_eq = (delta_e2_j / 6.0) / (e_mev * mev_j)
        fluence_eq = n_nu_eq / (4.0 * math.pi * (dist_m**2))
        ev_eq = n_protons * fluence_eq * sigma_m2
        rows.append(
            HKBranchYield(
                energy_mev=e_mev,
                sigma_ibd_m2=sigma_m2,
                events_equipartition=ev_eq,
                events_barnue_dominated=3.0 * ev_eq,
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
    "AdiabaticSpinOrbitFlip",
    "BarrierCrossingMetrics",
    "BarrierOscillationMetrics",
    "BimoduleDiracOps",
    "ChiralMSWBarrierScattering",
    "Cl31Basis",
    "ElectroweakMassSpectrum",
    "ElectroweakOps",
    "GenerationAnomalySummary",
    "HKBranchYield",
    "Layer2SpectralRow",
    "MSWGradientRow",
    "ObliqueBarrierScattering",
    "ObliqueFluxAverages",
    "ObliqueSlabScattering",
    "OneLoopRGResult",
    "SEC_PER_YEAR",
    "SN1987ABenchmark",
    "SN1987ARow",
    "SeesawBarrierScattering",
    "SeesawBogoliubovSpectrum",
    "SpinOrbitPolarizationResult",
    "U_CRIT",
    "VelaCoolingZone",
    "VelaGlitchBudget",
    "WeakBimoduleOps",
    "WeylMSWObliqueScattering",
    "a0_complex_yukawa_op",
    "acomm",
    "admissible_delta_n",
    "anticentralizer_b_basis",
    "barrier_crossing_metrics",
    "barrier_matter_locking_max_mixing",
    "barrier_neutrino_oscillation_metrics",
    "bimodule_dirac_ops",
    "centralizer_dimension",
    "ckm_matrix",
    "cl31_basis",
    "comm",
    "conj_lr",
    "electric_charge_op",
    "electroweak_mass_matrix",
    "electroweak_ops",
    "generation_anomaly_summary",
    "h_omega_chiral_msw_barrier",
    "h_omega_oblique_barrier_scattering",
    "h_omega_oblique_flux_averages",
    "h_omega_oblique_slab_scattering",
    "h_omega_seesaw_barrier_scattering",
    "h_omega_seesaw_bogoliubov",
    "h_omega_smooth_tanh_reflection",
    "h_omega_spin_orbit_adiabatic_flip",
    "h_omega_varying_omega_spin_polarization",
    "h_omega_weyl_msw_oblique",
    "hyper_k_branch_a2_yields",
    "hypercharge_op",
    "jarlskog_from_yukawa",
    "lattice_half_turn_omega",
    "layer2_spectral_split",
    "left_op",
    "mod2_noncommuting_pair",
    "neutral_current_op",
    "one_loop_ew_rg_running",
    "p_weak_operator",
    "pauli_matrices",
    "phi_m2c",
    "psi_cl31",
    "q_durca",
    "q_murca",
    "right_op",
    "signed_time_msw_gradient_profile",
    "sn1987a_chirality_benchmark",
    "two_pathway_cp_asymmetry",
    "type_i_seesaw_masses",
    "vela_cooling_zones",
    "vela_glitch_budget",
    "weak_bimodule_ops",
    "weak_kraus_ops",
]
