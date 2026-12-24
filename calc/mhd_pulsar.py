"""Strong-field MHD and non-rotating multilayer torsion-star pulsar calculations.

Positive algebraic source: ``DoubleSpacetimeTheory/Gravity/MhdPulsar.lean``.

Provides:
- Strong-field DST vs isotropic Schwarzschild GR comparison (light speed and
  gravitational modulation factor).
- Outermost time-reversal barrier geometry, frame-angle gradient ``α₀``,
  quartic spherical groove period (exact beta-function formula and full
  nonlinear potential quadrature), and exact mass-shell barrier crossing.
- Discrete dual-lattice echo period, modulo-4 admissible branch floor ``δ_N``,
  and branch-invariant minimum glitch amplitude ``|ΔP/P|_min = (8/π) √(2 η τ₀ / P)``.
- First-principles barrier localization hierarchy (exact ``H_Ω`` zero mode,
  bare Compton scale, proper-time Jackiw–Rebbi Gaussian, and quartic zero-point
  width).
- Non-rotational Lorentzian / ``arctan`` linear polarization sweep.
- Neutrino advance payment, shell-mass lever amplification, and inter-glitch
  waiting-time scaling.
"""

from __future__ import annotations

import math
from dataclasses import dataclass

import numpy as np

from calc.constants import load_codata
from calc.core import SQRT2, field_angle, field_omega, field_potential, kappa

# IAU 2015 nominal solar mass parameter (m^3 s^-2) and nominal solar radius (m).
GM_SUN: float = 1.3271244e20
R_SUN: float = 6.957e8

U0_BARRIER: float = float(field_potential(math.pi / 2.0))
R0_OVER_LG: float = 1.0 / U0_BARRIER
ALPHA0_BARRIER: float = SQRT2 * U0_BARRIER**2 / math.sinh(math.pi / SQRT2)
BETA_QUARTIC_CONST: float = math.gamma(0.25) * math.gamma(0.5) / math.gamma(0.75)
QUARTIC_PERIOD_COEFF: float = BETA_QUARTIC_CONST / ALPHA0_BARRIER


@dataclass(frozen=True)
class ReferenceStar:
    """Reference compact star scales for a given mass in solar masses."""

    mass_solar: float
    ell_g: float
    tau_0: float
    mc2_j: float


def reference_star(mass_solar: float = 1.4) -> ReferenceStar:
    """Return gravitational length ``ℓ_G = GM/c²``, light time ``τ₀ = ℓ_G/c``, and ``Mc²``."""
    if mass_solar <= 0.0:
        raise ValueError("mass_solar must be positive")
    codata = load_codata()
    c = codata.c_light
    gm = mass_solar * GM_SUN
    ell_g = gm / (c**2)
    tau_0 = ell_g / c
    mc2_j = (gm / codata.G) * (c**2)
    return ReferenceStar(mass_solar=mass_solar, ell_g=ell_g, tau_0=tau_0, mc2_j=mc2_j)


def isotropic_gr_speed(u: float) -> float:
    """Isotropic Schwarzschild coordinate light speed ``v_GR / c = (1 - U/2)/(1 + U/2)³``."""
    if u < 0.0 or u > 2.0:
        raise ValueError("isotropic_gr_speed is defined on the exterior 0 <= U <= 2")
    return (1.0 - 0.5 * u) / (1.0 + 0.5 * u) ** 3


def isotropic_gr_kappa(u: float) -> float:
    """Isotropic Schwarzschild radial release modulation ``κ_GR = (1 - U/2)/(1 + U/2)⁷``."""
    if u < 0.0 or u > 2.0:
        raise ValueError("isotropic_gr_kappa is defined on the exterior 0 <= U <= 2")
    return (1.0 - 0.5 * u) / (1.0 + 0.5 * u) ** 7


@dataclass(frozen=True)
class StrongFieldRow:
    """Comparison row between DST and isotropic Schwarzschild GR."""

    r_over_lg: float
    u: float
    beta: float
    omega: float
    v_dst: float
    v_gr: float | None
    kappa_dst: float
    kappa_gr: float | None


def strong_field_comparison_row(r_over_lg: float) -> StrongFieldRow:
    """Evaluate DST and isotropic GR strong-field quantities at ``r / ℓ_G``."""
    if r_over_lg <= 0.0:
        raise ValueError("r_over_lg must be positive")
    u = 1.0 / r_over_lg
    beta = float(field_angle(u))
    om = float(field_omega(u))
    v_dst = om**2
    k_dst = float(kappa(beta))
    v_gr = isotropic_gr_speed(u) if u <= 2.0 else None
    k_gr = isotropic_gr_kappa(u) if u <= 2.0 else None
    return StrongFieldRow(
        r_over_lg=r_over_lg,
        u=u,
        beta=beta,
        omega=om,
        v_dst=v_dst,
        v_gr=v_gr,
        kappa_dst=k_dst,
        kappa_gr=k_gr,
    )


def delta_n(n: int) -> float:
    """Occupied-lattice angular floor ``δ_N`` matching ``DoubleSpacetimeTheory.deltaN``."""
    if n <= 0:
        raise ValueError("n must be positive")
    if n % 4 == 0:
        return 2.0 * math.pi / n
    if n % 4 == 2:
        return math.pi / n
    return math.pi / (2.0 * n)


def min_branch_preserving_jump(n: int) -> int:
    """Minimum positive decrement ``|ΔN_min|`` preserving ``4 ∤ N`` and the floor branch."""
    if n <= 4 or n % 4 == 0:
        raise ValueError("n must satisfy n > 4 and 4 ∤ n")
    return 4 if n % 4 == 2 else 2


def echo_period(eta: float, tau_0: float, omega_min: float) -> float:
    """Round-trip turning-layer echo period ``P_echo = 2 η τ₀ / Ω_min²``."""
    if eta <= 0.0 or tau_0 <= 0.0 or omega_min <= 0.0:
        raise ValueError("eta, tau_0, and omega_min must be positive")
    return 2.0 * eta * tau_0 / (omega_min**2)


def branch_invariant_min_glitch(eta: float, tau_0: float, period_s: float) -> float:
    """Branch-invariant minimum glitch amplitude ``|ΔP/P|_min = (8/π) √(2 η τ₀ / P)``."""
    if eta <= 0.0 or tau_0 <= 0.0 or period_s <= 0.0:
        raise ValueError("eta, tau_0, and period_s must be positive")
    return (8.0 / math.pi) * math.sqrt(2.0 * eta * tau_0 / period_s)


def required_resolution_odd(eta: float, tau_0: float, period_s: float) -> float:
    """Odd-branch lattice resolution ``N_odd ≈ (π/2) √(P / (2 η τ₀))`` for small ``δ_N``."""
    delta = math.sqrt(2.0 * eta * tau_0 / period_s)
    return math.pi / (2.0 * delta)


def quartic_groove_period(tau_0: float, eps_over_c2: float) -> float:
    """Exact quartic-well oscillation period ``P_osc = (B(1/4, 1/2)/α₀) τ₀ (c²/ε)^(1/4)``."""
    if tau_0 <= 0.0 or eps_over_c2 <= 0.0:
        raise ValueError("tau_0 and eps_over_c2 must be positive")
    return QUARTIC_PERIOD_COEFF * tau_0 * (eps_over_c2 ** (-0.25))


def full_nonlinear_groove_period(tau_0: float, eps_over_c2: float, n_quad: int = 400) -> float:
    """Exact period in the full nonlinear effective potential ``Φ_eff = -(c²/4)(1 - cos⁴ β(r))``.

    Evaluated via Gauss–Chebyshev quadrature over the exact turning interval
    ``[r_in, r_out]`` where ``(1/4) cos⁴ β(r) = ε / c²``.
    """
    if tau_0 <= 0.0 or eps_over_c2 <= 0.0 or eps_over_c2 >= 0.25:
        raise ValueError("Requires tau_0 > 0 and 0 < eps_over_c2 < 1/4")
    om_max = (4.0 * eps_over_c2) ** 0.25
    b_out = math.acos(om_max)
    b_in = math.pi - b_out
    x_out = 1.0 / float(field_potential(b_out))
    x_in = 1.0 / float(field_potential(b_in))
    k = np.arange(1, n_quad + 1, dtype=float)
    theta = (2.0 * k - 1.0) * math.pi / (2.0 * n_quad)
    s = np.cos(theta)
    w = math.pi / n_quad
    mid = 0.5 * (x_out + x_in)
    half = 0.5 * (x_out - x_in)
    xs = mid + half * s
    dphis = 0.25 * np.cos(field_angle(1.0 / xs)) ** 4
    integrand = half * np.sin(theta) / np.sqrt(2.0 * (eps_over_c2 - dphis))
    return 2.0 * tau_0 * float(np.sum(w * integrand))


def mass_shell_linearized_period(tau_0: float, omega_min: float, omega_max: float) -> float:
    """Exact linearized mass-shell oscillation period across the barrier with floor ``Ω_min``:
    ``P_ms = (4 τ₀ / (α₀ Ω_min)) (1 + √(1 - (Ω_min / Ω_max)²))``.
    """
    if tau_0 <= 0.0 or omega_min <= 0.0 or omega_max <= omega_min:
        raise ValueError("Requires tau_0 > 0 and 0 < omega_min < omega_max")
    u_min = omega_min / omega_max
    return (4.0 * tau_0 / (ALPHA0_BARRIER * omega_min)) * (1.0 + math.sqrt(1.0 - u_min**2))


@dataclass(frozen=True)
class ShellThicknessHierarchy:
    """First-principles barrier localization scales for a given particle Compton length."""

    lambda_c: float
    jr_gaussian: float
    quartic_zpw: float
    eta_compton: float
    eta_jr_gaussian: float
    eta_quartic_zpw: float


def shell_thickness_hierarchy(ell_g: float, particle: str = "electron") -> ShellThicknessHierarchy:
    """Compute Compton, proper-time JR Gaussian, and quartic zero-point thicknesses."""
    codata = load_codata()
    if particle == "electron":
        lam_c = codata.ell_compton
    elif particle == "nucleon":
        lam_c = codata.hbar / (codata.mp * codata.c_light)
    else:
        raise ValueError("particle must be 'electron' or 'nucleon'")
    jr_gauss = math.sqrt(lam_c * ell_g / ALPHA0_BARRIER)
    zpw = (lam_c * ell_g**2) ** (1.0 / 3.0) * (ALPHA0_BARRIER ** (-2.0 / 3.0))
    return ShellThicknessHierarchy(
        lambda_c=lam_c,
        jr_gaussian=jr_gauss,
        quartic_zpw=zpw,
        eta_compton=lam_c / ell_g,
        eta_jr_gaussian=jr_gauss / ell_g,
        eta_quartic_zpw=zpw / ell_g,
    )


def polarization_sweep_angle(
    t: float,
    t0: float,
    psi0: float,
    kappa_pol: float,
    gamma: float,
    omega_min: float,
) -> float:
    """Exact S-shaped linear polarization angle ``ψ(t)`` across a barrier turning point."""
    tau_w = omega_min / gamma
    delta_psi_half = math.pi * kappa_pol / (2.0 * gamma * omega_min)
    return psi0 + delta_psi_half * (2.0 / math.pi) * math.atan((t - t0) / tau_w)


def glitch_waiting_time(
    m_shell_over_m: float,
    mc2_j: float,
    l_rad_w: float,
    l_nu_w: float,
    min_glitch_amp: float,
) -> float:
    """Inter-glitch waiting time ``Δt_glitch = (M_shell c² / (L_rad + L_ν)) |ΔP/P|_min``."""
    if m_shell_over_m <= 0.0 or mc2_j <= 0.0 or (l_rad_w + l_nu_w) <= 0.0 or min_glitch_amp <= 0.0:
        raise ValueError("All parameters must be strictly positive")
    return (m_shell_over_m * mc2_j / (l_rad_w + l_nu_w)) * min_glitch_amp
