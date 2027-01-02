"""Supernova explosions, outer-shell repulsive emergence, twin chaotic torsion stars,
and discrete-lattice delayed echoes in Double Spacetime Theory.

Positive algebraic source: ``DoubleSpacetimeTheory/Gravity/Supernova.lean``.
"""

from __future__ import annotations

import math
from dataclasses import dataclass

import numpy as np

from calc.constants import gpc_m, load_codata, load_cosmology
from calc.core import SQRT2, field_angle, field_potential, kappa
from calc.mhd_pulsar import ALPHA0_BARRIER, GM_SUN, R0_OVER_LG, R_SUN, U0_BARRIER, delta_n, reference_star
from calc.numerics import brent_root, golden_minimize, leggauss_cached

U_CRIT: float = U0_BARRIER
U_1_EQ: float = float(field_potential(math.pi))
U_2_NULL: float = float(field_potential(1.5 * math.pi))
CUBIC_FLATTENING_COEFF: float = SQRT2 / math.sinh(math.pi / SQRT2)
LAYER_DECAY_BOUND: float = math.exp(-SQRT2 * math.pi)
BARRIER_TO_MERGER_RATIO: float = U_1_EQ / U_CRIT  # = 4 cosh^2(pi / (2 sqrt(2)))
MERGER_TO_LAYER4_RATIO: float = U_2_NULL / U_1_EQ  # = (4 cosh^2 a - 1)^2 / (4 cosh^2 a)
LAYER2_TO_LAYER4_DENSITY_RATIO: float = (U_2_NULL / U_CRIT) ** 3  # = (4 cosh^2 a - 1)^6

# Nuclear saturation density (kg m^-3)
RHO_NUC_SAT: float = 2.7e17


def _minimize_golden(f, a: float, b: float, tol: float = 1e-13, max_iter: int = 200) -> float:
    xm, _ = golden_minimize(f, a, b, tol=tol, max_iter=max_iter)
    return xm


def _bisect_root(f, a: float, b: float, tol: float = 1e-13) -> float:
    return brent_root(f, a, b, tol=tol)


def _quad_gl(f, a: float, b: float, n: int = 64) -> float:
    x, w = leggauss_cached(n)
    mid = 0.5 * (a + b)
    half = 0.5 * (b - a)
    pts = mid + half * x
    vals = np.array([f(float(t)) for t in pts])
    return float(half * np.sum(w * vals))


def _quad_log_split_vec(f_vec, a: float, b: float, n_panels: int = 20, n_gl: int = 48) -> float:
    x, w = leggauss_cached(n_gl)
    edges = np.geomspace(a, b, n_panels + 1)
    mids = 0.5 * (edges[:-1] + edges[1:])
    halfs = 0.5 * (edges[1:] - edges[:-1])
    pts = mids[:, None] + halfs[:, None] * x[None, :]
    vals = f_vec(pts)
    return float(np.sum((vals @ w) * halfs))


def _quad_log_split(f, a: float, b: float, n_panels: int = 20, n_gl: int = 48) -> float:
    edges = np.geomspace(a, b, n_panels + 1)
    total = 0.0
    for lo, hi in zip(edges[:-1], edges[1:]):
        total += _quad_gl(f, float(lo), float(hi), n=n_gl)
    return total


def photon_sphere_radius_over_lg() -> tuple[float, float]:
    """Return ``(beta_ph, r_ph / ell_G)`` solving ``sqrt(2) tanh(beta / sqrt(2)) tan(beta) = 1``."""
    b_ph = _bisect_root(lambda b: SQRT2 * math.tanh(b / SQRT2) * math.tan(b) - 1.0, 0.1, math.pi / 2.0 - 1e-6)
    return b_ph, 1.0 / float(field_potential(b_ph))


def nuclear_gravitational_crossing_masses(rho_0: float = RHO_NUC_SAT) -> tuple[float, float]:
    """Return ``(M_cross_surface_Msun, M_cross_center_Msun)`` where ``R_nuc(rho_0)`` meets the
    gravitational reversal radius (surface ``U = U_crit`` and uniform-sphere center ``U(0) = U_crit``).
    """
    codata = load_codata()
    c = codata.c_light
    g_const = codata.G
    m_sun = GM_SUN / g_const
    m_surf_kg = math.sqrt(3.0 / (4.0 * math.pi * rho_0)) * (U_CRIT * c**2 / g_const) ** 1.5
    m_cent_kg = math.sqrt(3.0 / (4.0 * math.pi * rho_0)) * ((2.0 / 3.0) * U_CRIT * c**2 / g_const) ** 1.5
    return m_surf_kg / m_sun, m_cent_kg / m_sun


def min_supranuclear_compression_ratio(mass_solar: float, rho_0: float = RHO_NUC_SAT) -> float:
    """Minimum peak-density compression ratio ``rho_max / rho_0`` needed for a core of mass
    ``mass_solar`` to reach ``U(0) = U_crit`` under the shape-independent bathtub rearrangement bound.

    Lean: ``supranuclear_compression_ratio_for_barrier``.
    """
    if mass_solar <= 0.0 or rho_0 <= 0.0:
        raise ValueError("mass_solar and rho_0 must be positive")
    _, m_cross_center = nuclear_gravitational_crossing_masses(rho_0)
    return (m_cross_center / mass_solar) ** 2


def post_merger_potential_ratio(mass_ratio: float) -> float:
    """Static bathtub central-potential growth factor ``U_unif(M1 + M2, rho) / U_unif(M1, rho) = (1 + q)^(2/3)``.

    Lean: ``post_merger_static_potential_bound``.
    """
    if mass_ratio <= 0.0 or mass_ratio > 1.0:
        raise ValueError("mass_ratio must lie in (0, 1]")
    return (1.0 + mass_ratio) ** (2.0 / 3.0)


def null_barrier_echo_ratio(barrier_index: int = 1) -> float:
    """Crossing-time ratio ``g((m + 1/2) pi) / g(pi / 2)`` of the ``m``-th inner null barrier
    relative to the outermost time-reversal barrier (``m = 0``).

    Lean: ``radialMeasure_closed_form_and_barrier_decay``.
    """
    if barrier_index < 0:
        raise ValueError("barrier_index must be >= 0")
    return radial_measure((barrier_index + 0.5) * math.pi) / radial_measure(0.5 * math.pi)


def cosmological_repulsion_ratio(radius_m: float) -> float:
    """Return ``(R / L_U)^2`` using ``L_U`` from ``data/cosmology.toml``."""
    codata = load_codata()
    cosmo = load_cosmology()
    l_u = cosmo.l_u(codata.c_light)
    return (radius_m / l_u) ** 2


@dataclass(frozen=True)
class KappaPeak:
    """Extremum of the modulation factor ``|kappa(beta)|`` in a repulsive layer."""

    beta: float
    beta_deg: float
    abs_kappa: float
    u_value: float


def repulsive_kappa_peak(layer_index: int = 0) -> KappaPeak:
    """Locate the peak of ``|kappa(beta)|`` inside the ``n``-th repulsive layer ``((n+1/2)pi, (n+1)pi)``."""
    lo = (layer_index + 0.5) * math.pi + 1e-6
    hi = (layer_index + 1.0) * math.pi - 1e-6
    b_pk = _minimize_golden(lambda b: float(kappa(b)), lo, hi)
    return KappaPeak(
        beta=b_pk,
        beta_deg=math.degrees(b_pk),
        abs_kappa=abs(float(kappa(b_pk))),
        u_value=float(field_potential(b_pk)),
    )


def point_mass_acceleration_peaks() -> tuple[tuple[float, float, float], tuple[float, float, float]]:
    """Return ``((r_att/ell_G, U_att, |a_att|), (r_rep/ell_G, U_rep, a_rep))`` in units of ``c^2/ell_G``."""
    b_att = _minimize_golden(
        lambda b: -float(kappa(b)) * float(field_potential(b)) ** 2,
        1e-6,
        math.pi / 2.0 - 1e-6,
    )
    u_att = float(field_potential(b_att))
    a_att = float(kappa(b_att)) * u_att**2

    b_rep = _minimize_golden(
        lambda b: float(kappa(b)) * float(field_potential(b)) ** 2,
        math.pi / 2.0 + 1e-6,
        math.pi - 1e-6,
    )
    u_rep = float(field_potential(b_rep))
    a_rep = -float(kappa(b_rep)) * u_rep**2
    return (1.0 / u_att, u_att, a_att), (1.0 / u_rep, u_rep, a_rep)


def plummer_radial_acceleration(r_over_lg: float, a_over_lg: float) -> float:
    """Dimensionless radial DST acceleration ``a_r / (c^2 / ell_G)`` for a Plummer sphere."""
    if r_over_lg < 0.0 or a_over_lg <= 0.0:
        raise ValueError("Requires r >= 0 and a > 0")
    if r_over_lg == 0.0:
        return 0.0
    denom = math.sqrt(r_over_lg**2 + a_over_lg**2)
    u = 1.0 / denom
    b = float(field_angle(u))
    g_n = r_over_lg / (denom**3)
    return -float(kappa(b)) * g_n


@dataclass(frozen=True)
class PlummerRepulsionRow:
    """Summary of the first repulsive layer of a contracting Plummer sphere (units ``ell_G = 1, c = 1``)."""

    a_over_lg: float
    u_center: float
    r0_over_lg: float
    a_rep_max: float
    a_att_max: float
    rep_to_att_ratio: float
    r_peak_over_lg: float
    r_peak_over_a: float
    u_at_peak: float


def _vec_plummer_accel(rs: np.ndarray, a_over_lg: float) -> np.ndarray:
    denom = np.sqrt(rs * rs + a_over_lg * a_over_lg)
    u = 1.0 / denom
    b = SQRT2 * np.arcsinh(np.sqrt(u))
    cb = np.cos(b)
    kap = (cb * cb * np.sin(2.0 * b)) / (SQRT2 * np.sinh(SQRT2 * b))
    return -kap * (rs / (denom * denom * denom))


def plummer_repulsion_profile(a_over_lg: float) -> PlummerRepulsionRow:
    """Compute the barrier radius, peak repulsion, exterior peak attraction, and peak location."""
    if a_over_lg <= 0.0 or a_over_lg >= R0_OVER_LG:
        raise ValueError("Requires 0 < a_over_lg < r0 / ell_G so that a repulsive barrier exists")
    u0 = 1.0 / a_over_lg
    r0 = math.sqrt(R0_OVER_LG**2 - a_over_lg**2)

    rs_in = np.linspace(1e-6, r0, 4000)
    vals_in = _vec_plummer_accel(rs_in, a_over_lg)
    idx_rep = int(np.argmax(vals_in))
    r_lo = max(1e-8, float(rs_in[max(0, idx_rep - 2)]))
    r_hi = float(rs_in[min(len(rs_in) - 1, idx_rep + 2)])
    r_pk = _minimize_golden(lambda r: -plummer_radial_acceleration(r, a_over_lg), r_lo, r_hi)
    a_rep = plummer_radial_acceleration(r_pk, a_over_lg)
    u_pk = 1.0 / math.sqrt(r_pk**2 + a_over_lg**2)

    rs_out = np.linspace(r0 + 1e-5, 5.0, 2000)
    vals_out = _vec_plummer_accel(rs_out, a_over_lg)
    idx_att = int(np.argmin(vals_out))
    ro_lo = float(rs_out[max(0, idx_att - 2)])
    ro_hi = float(rs_out[min(len(rs_out) - 1, idx_att + 2)])
    r_att = _minimize_golden(lambda r: plummer_radial_acceleration(r, a_over_lg), ro_lo, ro_hi)
    a_att = -plummer_radial_acceleration(r_att, a_over_lg)

    return PlummerRepulsionRow(
        a_over_lg=a_over_lg,
        u_center=u0,
        r0_over_lg=r0,
        a_rep_max=a_rep,
        a_att_max=a_att,
        rep_to_att_ratio=a_rep / a_att,
        r_peak_over_lg=r_pk,
        r_peak_over_a=r_pk / a_over_lg,
        u_at_peak=u_pk,
    )


def plummer_outer_emergence_radius() -> float:
    """Critical Plummer core radius ``a_out / ell_G`` at which ``r_peak(a) = a``."""
    return _bisect_root(lambda a: plummer_repulsion_profile(a).r_peak_over_lg - a, 0.06, 0.12, tol=1e-9)


def plummer_mean_abs_effective_potential(a_over_lg: float, n_grid: int = 10000) -> float:
    """Mass-weighted mean ``<|Phi_eff|> / c^2`` of a Plummer sphere of core radius ``a / ell_G``."""
    th = np.linspace(1e-6, math.pi / 2.0 - 1e-6, n_grid)
    weights = 3.0 * np.sin(th) ** 2 * np.cos(th)
    u = np.cos(th) / a_over_lg
    om = np.cos(SQRT2 * np.arcsinh(np.sqrt(u)))
    abs_phi = 0.25 * (1.0 - om**4)
    return float(np.trapezoid(weights * abs_phi, th))


@dataclass(frozen=True)
class TwoSphereGeometry:
    """Exact axial saddle-point and critical-separation geometry for twin spheres of mass ratio ``q = M2/M1``."""

    mass_ratio: float
    x_saddle_over_d: float
    d_minus_x_saddle_over_d: float
    d_iso_over_l1: float
    d_bridge_over_l1: float
    d_merge_over_l1: float
    bridging_enhancement: float
    barrier_to_merger_ratio: float
    companion_potential_asymmetry: float


def two_sphere_geometry(mass_ratio: float) -> TwoSphereGeometry:
    """Compute exact twin-sphere saddle-point ratios and critical separations for ``q = M2 / M1 in (0, 1]``."""
    if mass_ratio <= 0.0 or mass_ratio > 1.0:
        raise ValueError("mass_ratio must lie in (0, 1]")
    sq = math.sqrt(mass_ratio)
    xs_frac = 1.0 / (1.0 + sq)
    d_iso = (1.0 + mass_ratio) / U_CRIT
    d_bridge = (1.0 + sq) ** 2 / U_CRIT
    d_merge = (1.0 + sq) ** 2 / U_1_EQ
    return TwoSphereGeometry(
        mass_ratio=mass_ratio,
        x_saddle_over_d=xs_frac,
        d_minus_x_saddle_over_d=1.0 - xs_frac,
        d_iso_over_l1=d_iso,
        d_bridge_over_l1=d_bridge,
        d_merge_over_l1=d_merge,
        bridging_enhancement=d_bridge / d_iso,
        barrier_to_merger_ratio=d_bridge / d_merge,
        companion_potential_asymmetry=1.0 / mass_ratio,
    )


def recoil_kick_velocity_kms(jet_mass_ratio: float, v_jet_over_c: float) -> float:
    """Remnant recoil kick velocity (km s^-1) from relativistic momentum balance."""
    if jet_mass_ratio < 0.0 or not (0.0 <= v_jet_over_c < 1.0):
        raise ValueError("Requires jet_mass_ratio >= 0 and 0 <= v_jet_over_c < 1")
    codata = load_codata()
    gamma = 1.0 / math.sqrt(1.0 - v_jet_over_c**2)
    return gamma * jet_mass_ratio * v_jet_over_c * (codata.c_light / 1e3)


def radial_measure(beta: float) -> float:
    """Dimensionless radial coordinate measure ``g(beta) = |dr/dbeta| / ell_G``."""
    u = float(field_potential(beta))
    return math.sinh(SQRT2 * beta) / (SQRT2 * u**2)


def radial_measure_deriv(beta: float) -> float:
    """Exact analytic derivative ``g'(beta) = -(3 + 2 U(beta)) / U(beta)^2``."""
    u = float(field_potential(beta))
    return -(3.0 + 2.0 * u) / (u**2)


@dataclass(frozen=True)
class BarrierEchoRow:
    """Barrier-crossing and round-trip echo times for a given mass and lattice resolution ``N``."""

    n_lattice: int
    delta_rad: float
    t_cross_linear_s: float
    dt_echo_linear_s: float
    f_echo_hz: float
    t_upper_s: float
    t_exact_out_s: float
    t_exact_in_s: float
    dt_echo_exact_s: float
    rel_diff_exact_vs_linear: float


def barrier_echo_row(mass_solar: float, n_lattice: int, use_odd_approx: bool = False) -> BarrierEchoRow:
    """Evaluate linearized and exact nonlinear barrier-crossing times.

    If ``use_odd_approx`` is True, evaluates ``delta = pi / (2 N)`` even for round powers of 10
    (matching the paper's ``N ≈ 10^k`` odd-branch convention). Otherwise uses exact ``delta_n(N)``.
    """
    star = reference_star(mass_solar)
    r0 = R0_OVER_LG * star.ell_g
    codata = load_codata()
    delta = math.pi / (2.0 * n_lattice) if use_odd_approx else delta_n(n_lattice)
    sin_d = math.sin(delta)

    t_cross_lin = star.tau_0 / (ALPHA0_BARRIER * sin_d)
    dt_echo_lin = 4.0 * t_cross_lin
    f_echo = 1.0 / dt_echo_lin
    t_upper = 2.0 * r0 / (codata.c_light * sin_d**2)

    b_ph, _ = photon_sphere_radius_over_lg()
    eps_out_max = math.pi / 2.0 - b_ph
    eps_in_max = math.pi / 2.0

    def _vec_radial_measure(beta_arr: np.ndarray) -> np.ndarray:
        s = np.sinh(beta_arr / SQRT2)
        u = s * s
        return np.sinh(SQRT2 * beta_arr) / (SQRT2 * u * u)

    def reg_out_vec(eps: np.ndarray) -> np.ndarray:
        return _vec_radial_measure(0.5 * math.pi - eps) / (np.sin(eps) ** 2) - 1.0 / (ALPHA0_BARRIER * eps * eps)

    def reg_in_vec(eps: np.ndarray) -> np.ndarray:
        return _vec_radial_measure(0.5 * math.pi + eps) / (np.sin(eps) ** 2) - 1.0 / (ALPHA0_BARRIER * eps * eps)

    sing_out = (1.0 / ALPHA0_BARRIER) * (1.0 / delta - 1.0 / eps_out_max)
    sing_in = (1.0 / ALPHA0_BARRIER) * (1.0 / delta - 1.0 / eps_in_max)
    t_ex_out = star.tau_0 * (sing_out + _quad_log_split_vec(reg_out_vec, delta, eps_out_max))
    t_ex_in = star.tau_0 * (sing_in + _quad_log_split_vec(reg_in_vec, delta, eps_in_max))
    dt_ex = 2.0 * (t_ex_out + t_ex_in)
    return BarrierEchoRow(
        n_lattice=n_lattice,
        delta_rad=delta,
        t_cross_linear_s=t_cross_lin,
        dt_echo_linear_s=dt_echo_lin,
        f_echo_hz=f_echo,
        t_upper_s=t_upper,
        t_exact_out_s=t_ex_out,
        t_exact_in_s=t_ex_in,
        dt_echo_exact_s=dt_ex,
        rel_diff_exact_vs_linear=(dt_ex - dt_echo_lin) / dt_echo_lin,
    )
