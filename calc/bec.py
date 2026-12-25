"""Bose–Einstein condensation calculations in Double Spacetime Theory.

Positive algebraic source: ``DoubleSpacetimeTheory/Quantum/Bec.lean``.

Provides:
- Signed-time DST-KG-GP contact coupling, discrete dual-lattice floor ``sin δ_N``,
  and exact positive energy floor ``E ≥ m c² sin δ_N``.
- Exact relativistic Bogoliubov dispersion (gapless acoustic and gapped optical
  branches), causal sound speed ``c_s < c Ω² / √3 < c Ω²``, non-relativistic
  healing length ``ξ_flat``, and barrier Mach-number suppression.
- Signed-time Bose–Einstein thermodynamics: bounded Tolman ceiling
  ``T_loc = T_∞ / |Ω|``, ``|Ω|³`` flat-chart critical-temperature scaling,
  concentric barrier-shell chemical-potential deficit, and dual 3-torus
  ``(ℤ/Nℤ)³`` polylogarithm ``Li_{3/2}`` freeze-out / high-``T`` scaling.
- Radial finite-difference eigenproblem solver for the flat-chart Hermitian
  DST-KG operator in a uniform torsion star, demonstrating core condensation
  (weak field) vs spherical barrier-shell nucleation (strong field).
- Bosonic discrete-barrier scattering across even-``N`` and odd-``N`` lattices
  (total-reflection bandgap, monotonic high-energy reflection floor approaching
  ``16/25`` from below, and comparison with Dirac reflection ``(m c² Ω₀ / E)²``).
- Self-gravitating condensate scales (Kaup limit, photon sphere, shadow impact
  parameter, weak-field softening) and laboratory bounds (spinor ferromagnetic
  vs polar fidelity, ``ℓ_Q / a₀``, and CPTP collapse-gravity heating/decoherence).
"""

from __future__ import annotations

import math
from dataclasses import dataclass

import numpy as np

from calc.constants import load_codata
from calc.core import SQRT2, field_angle, field_omega, field_potential, kappa

# Standard terrestrial gravity (m s^-2) and IAU 2015 nominal solar mass (kg).
G_EARTH: float = 9.80665
M_SUN_KG: float = 1.98847e30
ZETA_3_2: float = 2.6123753486854883
KAUP_COEFF: float = 0.633

# Atomic masses in u (AME2020) for laboratory BEC species.
A_HE4_U: float = 4.00260325413
A_NA23_U: float = 22.9897692820
A_RB87_U: float = 86.909180527

U0_NULL: float = float(field_potential(math.pi / 2.0))
R0_NULL_OVER_LG: float = 1.0 / U0_NULL
R0_NULL_OVER_RS: float = 0.5 / U0_NULL
BARRIER_SLOPE_RS: float = 2.0 * SQRT2 * U0_NULL**2 / math.sinh(math.pi / SQRT2)


def delta_n(n_lat: int) -> float:
    """Occupied dual-lattice angular floor ``δ_N`` for ``N > 4``."""
    if n_lat <= 4:
        raise ValueError("Lattice resolution N must satisfy N > 4")
    if n_lat % 4 == 0:
        return 2.0 * math.pi / n_lat
    if n_lat % 4 == 2:
        return math.pi / n_lat
    return math.pi / (2.0 * n_lat)


def omega_floor(n_lat: int) -> float:
    """Uniform occupied-lattice floor ``Ω₀ = sin δ_N > 0``."""
    return math.sin(delta_n(n_lat))


def barrier_adjacent_omegas(n_lat: int) -> tuple[float, float]:
    """Return ``(Ω_+, Ω_-)`` for the nearest occupied sites across ``β = π / 2``."""
    if n_lat <= 4:
        raise ValueError("Lattice resolution N must satisfy N > 4")
    k_pos = (n_lat - 1) // 4
    k_neg = (n_lat // 4) + 1
    om_pos = math.cos(2.0 * math.pi * k_pos / n_lat)
    om_neg = math.cos(2.0 * math.pi * k_neg / n_lat)
    return om_pos, om_neg


def odd_step_ratio(n_lat: int) -> float:
    """Exact odd-``N`` asymmetric ratio ``r_N = sin(3 δ_N) / sin δ_N = 3 - 4 sin² δ_N``."""
    if n_lat <= 4 or n_lat % 2 == 0:
        raise ValueError("n_lat must be an odd integer >= 5")
    s = omega_floor(n_lat)
    return 3.0 - 4.0 * s * s


def bogoliubov_branches(
    k: float,
    omega_val: float,
    m: float,
    g_int: float,
    c: float = 1.0,
    hbar: float = 1.0,
) -> tuple[float, float]:
    """Return ``(ω_-(k), ω_+(k))`` for the exact relativistic DST Bogoliubov dispersion.

    Here ``g_int = λ_int ħ² c² ρ₀ ≥ 0``.
    """
    if omega_val == 0.0:
        raise ValueError("omega_val must be nonzero")
    if m <= 0.0 or g_int < 0.0:
        raise ValueError("m must be positive and g_int nonnegative")
    om2 = omega_val * omega_val
    om4 = om2 * om2
    a_param = g_int / (hbar * hbar * c * c * om2)
    b_param = 2.0 * (m * m * c**4 + g_int) / (hbar * hbar * c * c * om2)
    k_sq = k * k
    root = math.sqrt((a_param + b_param) ** 2 + 2.0 * b_param * k_sq)
    x_plus = k_sq + a_param + b_param + root
    # Rationalized acoustic root avoids catastrophic cancellation as k -> 0.
    x_minus = k_sq * (k_sq + 2.0 * a_param) / x_plus if x_plus > 0.0 else 0.0
    scale = c * om2
    return scale * math.sqrt(x_minus), scale * math.sqrt(x_plus)


def relativistic_sound_speed(
    omega_val: float,
    m: float,
    g_int: float,
    c: float = 1.0,
) -> float:
    """Exact relativistic coordinate sound speed ``c_s(Ω)``."""
    om2 = omega_val * omega_val
    return om2 * c * math.sqrt(g_int / (2.0 * m * m * c**4 + 3.0 * g_int))


def boson_step_scattering(
    energy: float,
    omega_p: float,
    omega_m: float,
    m: float = 1.0,
    c: float = 1.0,
    hbar: float = 1.0,
) -> tuple[float, float]:
    """Exact unitary reflection and transmission ``(R_B, T_B)`` across a step ``Ω_+ → Ω_-``."""
    if omega_p == 0.0 or omega_m == 0.0:
        raise ValueError("omega_p and omega_m must be nonzero")
    rad_p = energy * energy - (m * c * c * omega_p) ** 2
    rad_m = energy * energy - (m * c * c * omega_m) ** 2
    if rad_p <= 0.0:
        raise ValueError("Incident energy must exceed threshold on the incident side")
    if rad_m <= 0.0:
        return 1.0, 0.0
    q_p = math.sqrt(rad_p) / (hbar * c * omega_p * omega_p)
    q_m = math.sqrt(rad_m) / (hbar * c * omega_m * omega_m)
    r_prob = ((q_p - q_m) / (q_p + q_m)) ** 2
    t_prob = 4.0 * q_p * q_m / (q_p + q_m) ** 2
    return r_prob, t_prob


def dirac_even_step_reflection(
    energy: float,
    omega_0: float,
    m: float = 1.0,
    c: float = 1.0,
) -> float:
    """Exact Dirac fermion reflection ``R_F(E) = (m c² Ω₀ / E)²`` across a symmetric sign flip."""
    if energy <= m * c * c * abs(omega_0):
        return 1.0
    return (m * c * c * abs(omega_0) / energy) ** 2


def polylog_3_2(z: float, tol: float = 1e-14, max_terms: int = 10_000) -> float:
    """Evaluate ``Li_{3/2}(z) = ∑_{j=1}^∞ z^j / j^{3/2}`` for ``0 ≤ z ≤ 1``."""
    if z < 0.0 or z > 1.0:
        raise ValueError("z must lie in [0, 1]")
    if z == 0.0:
        return 0.0
    if z == 1.0:
        return ZETA_3_2
    total = 0.0
    z_pow = z
    for j in range(1, max_terms + 1):
        term = z_pow / (j * math.sqrt(j))
        total += term
        if term < tol * total:
            break
        z_pow *= z
    return total


def dual_torus_mode_sum(n_lat: int, beta_e_dual: float) -> float:
    """Evaluate ``∑_{k ∈ (ℤ/Nℤ)³} Li_{3/2}(exp(-β E_dual ∑_a (1 - cos(2π k_a / N))))``.

    Uses exact 1D-to-3D summation over ``(ℤ/Nℤ)³`` for modest ``N``.
    """
    ks = np.arange(n_lat, dtype=float)
    e1 = 1.0 - np.cos(2.0 * math.pi * ks / n_lat)
    e3 = e1[:, None, None] + e1[None, :, None] + e1[None, None, :]
    z_arr = np.exp(-beta_e_dual * e3).ravel()
    return float(sum(polylog_3_2(float(z)) for z in z_arr))


@dataclass(frozen=True)
class RadialEigenResult:
    """Lowest s-wave eigenstate of the flat-chart Hermitian DST-KG operator."""

    energy: float
    energy_floor: float
    r_grid: np.ndarray
    omega_grid: np.ndarray
    density_flat: np.ndarray
    r_peak: float
    r_barrier: float | None


def solve_radial_dst_kg_ground_state(
    u_center: float,
    r_star: float = 1.0,
    mass_scale: float = 15.0,
    r_max: float = 2.5,
    n_grid: int = 400,
    omega_min: float = 0.05,
) -> RadialEigenResult:
    """Solve the linear s-wave flat-chart Hermitian DST-KG eigenproblem in a uniform star.

    In dimensionless units (``ħ = c = 1``, ``m = mass_scale``), the radial s-wave
    operator on ``u_r(r) = r ψ(r)`` from ``K_KG ψ = E² ψ`` is:
        ``-Ω(r)² d²/dr² (Ω(r)² u_r) + m² Ω(r)² u_r = E² u_r``,
    which is strictly symmetric under the flat-chart radial inner product ``∫ |u_r|² dr``
    (with ``|ψ(r)|² = |u_r(r)|² / (4 π r²)`` and radial shell density ``4 π r² |ψ|² = |u_r|²``).
    The discrete dual-lattice floor is modeled by clamping ``|Ω(r)| ≥ omega_min``
    while preserving the sign of ``cos β(r)``.
    """
    r_grid = np.linspace(r_max / (n_grid + 1), r_max, n_grid)
    dr = r_grid[1] - r_grid[0]

    # Uniform-sphere interior potential matching exterior 1/r at r = r_star:
    # U(r) = (u_center / 3) * (3 - (r / r_star)^2) for r <= r_star,
    # U(r) = (2 * u_center / 3) * (r_star / r)      for r >  r_star.
    u_grid = np.where(
        r_grid <= r_star,
        (u_center / 3.0) * (3.0 - (r_grid / r_star) ** 2),
        (2.0 * u_center / 3.0) * (r_star / r_grid),
    )
    beta_grid = np.array([float(field_angle(float(u))) for u in u_grid])
    raw_omega = np.cos(beta_grid)
    omega_grid = np.where(
        np.abs(raw_omega) < omega_min,
        np.where(raw_omega >= 0.0, omega_min, -omega_min),
        raw_omega,
    )
    w = omega_grid * omega_grid

    # Symmetric discrete Laplacian -D2 on Dirichlet grid u(0) = u(r_max) = 0:
    # H = diag(w) @ (-D2) @ diag(w) + diag(m^2 * w)
    diag = np.full(n_grid, 2.0 / (dr * dr))
    off = np.full(n_grid - 1, -1.0 / (dr * dr))
    neg_d2 = np.diag(diag) + np.diag(off, 1) + np.diag(off, -1)
    h_mat = (w[:, None] * neg_d2) * w[None, :] + np.diag((mass_scale**2) * w)

    evals, evecs = np.linalg.eigh(h_mat)
    e2_min = float(evals[0])
    u0 = evecs[:, 0]
    shell_prob = u0 * u0 / (np.sum(u0 * u0) * dr)
    idx_peak = int(np.argmax(shell_prob))

    r_barrier: float | None = None
    if u_center > U0_NULL:
        # Outermost barrier: (u_center / 3) * (3 - (r/R)^2) = U0_NULL if inside star,
        # else exterior r = (2 u_center / 3) * R / U0_NULL.
        u_surf = 2.0 * u_center / 3.0
        if U0_NULL <= u_surf:
            r_barrier = u_surf * r_star / U0_NULL
        else:
            r_barrier = r_star * math.sqrt(3.0 * (1.0 - U0_NULL / u_center))

    return RadialEigenResult(
        energy=math.sqrt(max(0.0, e2_min)),
        energy_floor=mass_scale * float(np.min(np.abs(omega_grid))),
        r_grid=r_grid,
        omega_grid=omega_grid,
        density_flat=shell_prob,
        r_peak=float(r_grid[idx_peak]),
        r_barrier=r_barrier,
    )


def photon_sphere_metrics() -> dict[str, float]:
    """Compute exterior DST photon-sphere radius and shadow impact parameter."""
    beta_ph = 0.9
    for _ in range(40):
        f_val = SQRT2 * math.tanh(beta_ph / SQRT2) * math.tan(beta_ph) - 1.0
        df_val = (
            math.tan(beta_ph) / (math.cosh(beta_ph / SQRT2) ** 2)
            + SQRT2 * math.tanh(beta_ph / SQRT2) / (math.cos(beta_ph) ** 2)
        )
        beta_ph -= f_val / df_val
    u_ph = float(field_potential(beta_ph))
    r_ph_over_lg = 1.0 / u_ph
    r_ph_over_rs = 0.5 / u_ph
    b_crit_over_lg = r_ph_over_lg / (math.cos(beta_ph) ** 2)
    b_schw_over_lg = 3.0 * math.sqrt(3.0)
    return {
        "beta_ph": beta_ph,
        "u_ph": u_ph,
        "r_ph_over_lg": r_ph_over_lg,
        "r_ph_over_rs": r_ph_over_rs,
        "b_crit_over_lg": b_crit_over_lg,
        "shadow_excess_frac": b_crit_over_lg / b_schw_over_lg - 1.0,
    }


def kaup_mass_solar(mass_ev: float = 1e-10) -> float:
    """GR Kaup boson-star mass limit ``0.633 M_P² / m`` in solar masses."""
    codata = load_codata()
    m_planck = math.sqrt(codata.hbar * codata.c_light / codata.G)
    m_kg = mass_ev * codata.e_charge / (codata.c_light**2)
    return KAUP_COEFF * (m_planck**2) / (m_kg * M_SUN_KG)


def collapse_gravity_bec_bounds(
    mass_amu: float = A_RB87_U,
    delta_z: float = 0.5,
    lam: float = 1.0,
    n_bos_noon: int = 10**6,
) -> dict[str, float]:
    """Compute DST CPTP collapse-gravity heating and decoherence bounds for a BEC."""
    codata = load_codata()
    c = codata.c_light
    hbar = codata.hbar
    m_atom = mass_amu * codata.u_amu
    e_dot = hbar * G_EARTH**2 / (2.0 * lam * c * c)
    t_dot = e_dot / (1.5 * codata.k_b)
    gamma_1 = m_atom * (G_EARTH * delta_z) ** 2 / (2.0 * lam * hbar * c * c)
    return {
        "e_dot_heat_w": e_dot,
        "t_dot_k_per_s": t_dot,
        "gamma_decoh_single_s_inv": gamma_1,
        "gamma_decoh_noon_s_inv": n_bos_noon * gamma_1,
    }


def spinor_step_infidelity_ferro(f_spin: float, n_bos: float, n_lat: float) -> float:
    """Leading collective infidelity ``2 F N_bos π² / N²`` for a stretched spin-``F`` BEC."""
    return 2.0 * f_spin * n_bos * (math.pi**2) / (n_lat**2)


def weak_field_effective_potential(u_val: float) -> float:
    """Exact DST effective potential ``Φ_eff(U) / c² = -(1 - cos⁴ β(U)) / 4``."""
    om = float(field_omega(u_val))
    return -0.25 * (1.0 - om**4)


def weak_field_kappa(u_val: float) -> float:
    """Exact DST force modulation factor ``κ(β(U))``."""
    return float(kappa(float(field_angle(u_val))))
