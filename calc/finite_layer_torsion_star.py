"""Finite-layer ceilings, cold Hamiltonian collapse, nuclear-saturation bounds,
and turbulent smearing for multilayer torsion stars in Double Spacetime Theory.

Positive algebraic source:
``DoubleSpacetimeTheory/Gravity/FiniteLayerTorsionStar.lean``.
"""

from __future__ import annotations

import math
from collections.abc import Sequence
from dataclasses import dataclass

import numpy as np

from calc.constants import load_codata
from calc.core import SQRT2, field_angle, field_potential, kappa
from calc.mhd_pulsar import GM_SUN, R0_OVER_LG, U0_BARRIER, reference_star
from calc.numerics import golden_minimize
from calc.supernova import RHO_NUC_SAT

POTENTIAL_LAYER_RATIO_ASYMP: float = math.exp(math.pi / SQRT2)
DENSITY_LAYER_RATIO_ASYMP: float = math.exp(3.0 * math.pi / SQRT2)
MASS_LAYER_RATIO_ASYMP: float = math.exp(1.5 * math.pi / SQRT2)
KAPPA_TWO_LAYER_DECAY_ASYMP: float = math.exp(-SQRT2 * math.pi)
LOG_LAYER_SLOPE: float = SQRT2 / math.pi

U_BOUNDARY_1: float = U0_BARRIER
U_BOUNDARY_2: float = float(field_potential(math.pi))


def _minimize_golden(f, a: float, b: float, tol: float = 1e-13, max_iter: int = 200) -> float:
    xm, _ = golden_minimize(f, a, b, tol=tol, max_iter=max_iter)
    return xm


def layer_boundary_u(k: int) -> float:
    """Boundary potential ``U_k = sinh^2(k pi / (2 sqrt(2)))`` separating Layer ``k`` and ``k + 1``.

    Lean: ``layerBoundaryU``.
    """
    if k < 0:
        raise ValueError("layer_boundary_u requires k >= 0")
    return float(field_potential(k * 0.5 * math.pi))


def layer_of_u(u: float, max_k: int = 30) -> int:
    """Return 1-indexed layer number ``k`` containing dimensionless potential ``u >= 0``."""
    if u < 0.0:
        raise ValueError("layer_of_u requires u >= 0")
    for k in range(1, max_k):
        if u < layer_boundary_u(k):
            return k
    return max_k


def layer_force_kind(k: int) -> str:
    """Return ``'attractive'`` for odd layers and ``'repulsive'`` for even layers."""
    if k < 1:
        raise ValueError("layer_force_kind requires k >= 1")
    return "attractive" if k % 2 == 1 else "repulsive"


def layer_time_sign(k: int) -> int:
    """Return signed time parity ``sgn(Omega)`` in Layer ``k`` (`+1` for `k ≡ 0, 1 mod 4`, `-1` for `2, 3`)."""
    if k < 1:
        raise ValueError("layer_time_sign requires k >= 1")
    return 1 if (k % 4) in (1, 0) else -1


def layer_kappa_peak(k: int) -> tuple[float, float, float]:
    """Return ``(beta_peak, u_peak, |kappa|_max)`` inside 1-indexed Layer ``k``."""
    if k < 1:
        raise ValueError("layer_kappa_peak requires k >= 1")
    if k == 1:
        return (0.0, 0.0, 1.0)
    b_lo = (k - 1) * 0.5 * math.pi + 1e-7
    b_hi = k * 0.5 * math.pi - 1e-7
    b_pk = _minimize_golden(lambda b: -abs(float(kappa(b))), b_lo, b_hi)
    return (b_pk, float(field_potential(b_pk)), abs(float(kappa(b_pk))))


@dataclass(frozen=True)
class LayerScalingRow:
    """Uniform-sphere entry threshold and modulation-peak summary for Layer ``k``."""

    layer: int
    force_kind: str
    time_sign: int
    u_min: float
    u_max: float
    beta_peak: float
    abs_kappa_max: float
    r_over_lg: float | None
    rho_over_rho2: float | None
    u_step_ratio: float | None
    rho_step_ratio: float | None
    kappa_step_ratio: float | None


def layer_scaling_table(max_layer: int = 10) -> list[LayerScalingRow]:
    """Compute exact layer scaling rows for Layers ``1 .. max_layer``."""
    if max_layer < 1:
        raise ValueError("max_layer must be >= 1")
    u1 = layer_boundary_u(1)
    r1 = 1.5 / u1
    rows: list[LayerScalingRow] = []
    prev_kmax: float | None = None
    prev_umin: float | None = None
    for k in range(1, max_layer + 1):
        u_lo = layer_boundary_u(k - 1)
        u_hi = layer_boundary_u(k)
        b_pk, _, k_max = layer_kappa_peak(k)
        if k == 1:
            r_req = None
            rho_ratio = None
            u_step = None
            rho_step = None
        else:
            r_req = 1.5 / u_lo
            rho_ratio = (r1 / r_req) ** 3
            if prev_umin is not None and prev_umin > 0.0:
                u_step = u_lo / prev_umin
                rho_step = u_step**3
            else:
                u_step = None
                rho_step = None
        k_step = (k_max / prev_kmax) if prev_kmax is not None else None
        rows.append(
            LayerScalingRow(
                layer=k,
                force_kind=layer_force_kind(k),
                time_sign=layer_time_sign(k),
                u_min=u_lo,
                u_max=u_hi,
                beta_peak=b_pk,
                abs_kappa_max=k_max,
                r_over_lg=r_req,
                rho_over_rho2=rho_ratio,
                u_step_ratio=u_step,
                rho_step_ratio=rho_step,
                kappa_step_ratio=k_step,
            )
        )
        prev_kmax = k_max
        prev_umin = u_lo
    return rows


def bound_state_turning_point(beta0: float) -> tuple[float, float]:
    """Exact Layer-2 turning point ``(beta_turn, U_turn)`` for rest infall from ``beta0 in (0, pi/2)``.

    Lean: ``rest_infall_turning_point``.
    """
    if not (0.0 < beta0 < 0.5 * math.pi):
        raise ValueError("beta0 must lie strictly in (0, pi/2)")
    beta_turn = math.pi - beta0
    return (beta_turn, float(field_potential(beta_turn)))


@dataclass(frozen=True)
class ColdCollapseResult:
    """Diagnostics for 1D pressureless, zero-turbulence DST spherical-shell Hamiltonian collapse."""

    branch: str
    profile: str
    p0: float
    peak_u: float
    peak_u_10pct: float
    peak_layer: int
    peak_layer_10pct: int
    t_peak: float
    end_u: float
    end_layer: int
    cross_steps: int
    n_in: int
    n_out: int
    r_med: float
    v_rms: float


def _init_shell_radii(n_shells: int, r0: float, profile: str) -> np.ndarray:
    """Construct sorted initial shell radii for ``profile``."""
    idx = np.arange(1, n_shells + 1)
    if profile == "uniform":
        r = r0 * ((idx - 0.5) / n_shells) ** (1.0 / 3.0)
    elif profile == "plummer":
        a = r0 * 0.25
        m_frac = (idx - 0.5) / n_shells
        m23 = m_frac ** (2.0 / 3.0)
        r = a * np.sqrt(m23 / (1.0 - m23 * 0.98))
    elif profile == "isothermal":
        r = r0 * ((idx - 0.5) / n_shells)
    else:
        raise ValueError(f"Unknown profile: {profile}")
    return np.sort(r)


def run_cold_dst_collapse_batch(
    cases: Sequence[tuple[str, float] | tuple[str, float, str]],
    *,
    n_shells: int = 100,
    r0: float = 6.0,
    floor: float = 0.05,
    t_max: float = 40.0,
    dt: float = 0.002,
    branch: str = "sigma_E",
    r_min: float = 1e-3,
) -> list[ColdCollapseResult]:
    """Run multiple 1D pressureless DST spherical-shell collapse cases in one vectorized batch.

    Each entry in ``cases`` is either ``(profile, p0)`` (using ``branch``) or
    ``(profile, p0, case_branch)``. Produces exact per-shell trajectories identical
    to calling :func:`run_cold_dst_collapse` on each case individually while amortizing
    Python/NumPy per-step dispatch across all cases.
    """
    if not cases:
        return []
    norm_cases: list[tuple[str, float, str]] = []
    for entry in cases:
        if len(entry) == 2:
            prof, p0_val = entry
            br = branch
        else:
            prof, p0_val, br = entry
        if br not in ("sigma_E", "sigma_H"):
            raise ValueError(f"Unknown branch: {br}")
        norm_cases.append((prof, float(p0_val), br))

    # Reorder internally so sigma_E cases come first and sigma_H second (contiguous slices).
    e_indices = [i for i, (_, _, br) in enumerate(norm_cases) if br == "sigma_E"]
    h_indices = [i for i, (_, _, br) in enumerate(norm_cases) if br == "sigma_H"]
    perm = e_indices + h_indices
    n_e = len(e_indices)
    n_h = len(h_indices)
    n_batch = len(norm_cases)

    dm = 1.0 / n_shells
    r = np.empty((n_batch, n_shells), dtype=float)
    p = np.empty((n_batch, n_shells), dtype=float)
    for row_i, orig_i in enumerate(perm):
        prof, p0_val, _ = norm_cases[orig_i]
        r[row_i] = _init_shell_radii(n_shells, r0, prof)
        p[row_i] = p0_val

    max_u_ever = np.zeros(n_batch, dtype=float)
    max_u_10pct = np.zeros(n_batch, dtype=float)
    t_peak = np.zeros(n_batch, dtype=float)
    cross_steps = [0] * n_batch
    idx_10pct = max(0, int(0.1 * n_shells) - 1)
    m_enc = (np.arange(n_shells, dtype=float) + 0.5) * dm
    dt_m_enc_inv_s2 = (dt / SQRT2) * m_enc
    floor2 = floor * floor
    sqrt2 = SQRT2
    steps = int(round(t_max / dt))

    # Pre-allocate scratch buffers to avoid allocations inside the 20k-30k step loop.
    inv_r = np.empty((n_batch, n_shells), dtype=float)
    c_inv = np.empty((n_batch, n_shells), dtype=float)
    u_s = np.empty((n_batch, n_shells), dtype=float)
    sqrt_u = np.empty((n_batch, n_shells), dtype=float)
    beta_s = np.empty((n_batch, n_shells), dtype=float)
    omega_s = np.empty((n_batch, n_shells), dtype=float)
    om2 = np.empty((n_batch, n_shells), dtype=float)
    om_abs2 = np.empty((n_batch, n_shells), dtype=float)
    om_abs = np.empty((n_batch, n_shells), dtype=float)
    p2 = np.empty((n_batch, n_shells), dtype=float)
    op2 = np.empty((n_batch, n_shells), dtype=float)
    tmp = np.empty((n_batch, n_shells), dtype=float)
    dp_dt_s = np.empty((n_batch, n_shells), dtype=float)
    cmp_buf = np.empty((n_batch, n_shells - 1), dtype=bool)
    row_ok = np.empty(n_batch, dtype=bool)
    gt_buf = np.empty(n_batch, dtype=bool)

    reciprocal = np.reciprocal
    subtract = np.subtract
    multiply = np.multiply
    add = np.add
    divide = np.divide
    sqrt = np.sqrt
    arcsinh = np.arcsinh
    cos = np.cos
    sin = np.sin
    copysign = np.copysign
    maximum = np.maximum
    less_equal = np.less_equal
    greater = np.greater
    min_reduce = np.minimum.reduce
    all_reduce = np.logical_and.reduce
    any_reduce = np.logical_or.reduce

    r_flat = r.ravel()
    r_left = r[:, :-1]
    r_right = r[:, 1:]
    c_last = c_inv[:, -1:]
    u0_col = u_s[:, 0]
    u10_col = u_s[:, idx_10pct]

    # Contiguous views for sigma_E and sigma_H sub-batches
    r_e, p_e = r[:n_e], p[:n_e]
    om_e, om2_e, oma2_e, oma_e = omega_s[:n_e], om2[:n_e], om_abs2[:n_e], om_abs[:n_e]
    p2_e, op2_e, tmp_e, dp_e = p2[:n_e], op2[:n_e], tmp[:n_e], dp_dt_s[:n_e]

    r_h, p_h = r[n_e:], p[n_e:]
    om_h, oma2_h, oma_h = omega_s[n_e:], om_abs2[n_e:], om_abs[n_e:]
    p2_h, op2_h, tmp_h, dp_h = p2[n_e:], op2[n_e:], tmp[n_e:], dp_dt_s[n_e:]

    for step in range(steps):
        if min_reduce(r_flat) < r_min:
            neg = r < 0.0
            if neg.any():
                r[neg] = -r[neg]
                p[neg] = -p[neg]
            maximum(r, r_min, out=r)

        if step > 0:
            less_equal(r_left, r_right, out=cmp_buf)
            all_reduce(cmp_buf, axis=1, out=row_ok)
            if not all_reduce(row_ok):
                for k in range(n_batch):
                    if not row_ok[k]:
                        cross_steps[k] += 1
                        rk = r[k]
                        order = rk.argsort(kind="mergesort")
                        r[k] = rk[order]
                        p[k] = p[k][order]

        reciprocal(r, out=inv_r)
        inv_r.cumsum(axis=1, out=c_inv)
        subtract(c_last, c_inv, out=u_s)
        u_s *= dm
        multiply(inv_r, m_enc, out=tmp)
        u_s += tmp

        sqrt(u_s, out=sqrt_u)
        arcsinh(sqrt_u, out=beta_s)
        beta_s *= sqrt2
        cos(beta_s, out=omega_s)

        # Exact algebraic identity: sinh(sqrt(2) * beta) = 2 * sqrt(u * (1 + u))
        # so sqrt(2) * sin(beta) / sinh(sqrt(2) * beta) = sin(beta) / (sqrt(2) * sqrt(u) * sqrt(1 + u)).
        sin(beta_s, out=tmp)
        add(u_s, 1.0, out=dp_dt_s)
        sqrt(dp_dt_s, out=dp_dt_s)
        dp_dt_s *= sqrt_u
        divide(tmp, dp_dt_s, out=tmp)
        tmp *= dt_m_enc_inv_s2
        tmp *= inv_r
        tmp *= inv_r

        multiply(omega_s, omega_s, out=om2)
        multiply(p, p, out=p2)
        add(om2, floor2, out=om_abs2)
        sqrt(om_abs2, out=om_abs)

        if n_e:
            multiply(om2_e, p2_e, out=op2_e)
            add(op2_e, 1.0, out=dp_e)
            sqrt(dp_e, out=dp_e)
            op2_e *= 2.0
            op2_e += 1.0
            divide(op2_e, dp_e, out=dp_e)
            dp_e *= tmp_e
            p_e -= dp_e

            multiply(p_e, p_e, out=p2_e)
            multiply(oma2_e, p2_e, out=op2_e)
            op2_e += 1.0
            sqrt(op2_e, out=op2_e)
            copysign(oma_e, om_e, out=dp_e)
            dp_e *= oma2_e
            dp_e *= p_e
            dp_e *= dt
            dp_e /= op2_e
            r_e += dp_e

        if n_h:
            multiply(oma2_h, p2_h, out=op2_h)
            add(op2_h, 1.0, out=dp_h)
            sqrt(dp_h, out=dp_h)
            op2_h *= 2.0
            op2_h += 1.0
            divide(op2_h, dp_h, out=dp_h)
            dp_h *= om_h
            dp_h /= oma_h
            dp_h *= tmp_h
            p_h -= dp_h

            multiply(p_h, p_h, out=p2_h)
            multiply(oma2_h, p2_h, out=op2_h)
            op2_h += 1.0
            sqrt(op2_h, out=op2_h)
            multiply(oma2_h, oma_h, out=dp_h)
            dp_h *= p_h
            dp_h *= dt
            dp_h /= op2_h
            r_h += dp_h

        greater(u0_col, max_u_ever, out=gt_buf)
        if any_reduce(gt_buf):
            max_u_ever[gt_buf] = u0_col[gt_buf]
            t_peak[gt_buf] = step * dt
        maximum(max_u_10pct, u10_col, out=max_u_10pct)

    out_ordered: list[ColdCollapseResult | None] = [None] * n_batch
    for row_i, orig_i in enumerate(perm):
        prof, p0_val, br = norm_cases[orig_i]
        order = r[row_i].argsort()
        r_s = r[row_i][order]
        p_s = p[row_i][order]
        inv_rk = 1.0 / r_s
        c_invk = np.cumsum(inv_rk)
        u_sk = m_enc * inv_rk + (c_invk[-1] - c_invk) * dm
        om_sk = np.cos(sqrt2 * np.arcsinh(np.sqrt(u_sk)))
        om_a2 = om_sk * om_sk + floor2
        om_a = np.sqrt(om_a2)
        if br == "sigma_E":
            omega_eff = np.where(om_sk >= 0.0, om_a, -om_a)
            v_s = (om_a2 * omega_eff) * p_s / np.sqrt(om_a2 * (p_s * p_s) + 1.0)
        else:
            v_s = (om_a2 * om_a) * p_s / np.sqrt(om_a2 * (p_s * p_s) + 1.0)
        end_u = float(u_sk[0])
        pk_u = float(max_u_ever[row_i])
        pk_u10 = float(max_u_10pct[row_i])
        out_ordered[orig_i] = ColdCollapseResult(
            branch=br,
            profile=prof,
            p0=p0_val,
            peak_u=pk_u,
            peak_u_10pct=pk_u10,
            peak_layer=layer_of_u(pk_u),
            peak_layer_10pct=layer_of_u(pk_u10),
            t_peak=float(t_peak[row_i]),
            end_u=end_u,
            end_layer=layer_of_u(end_u),
            cross_steps=cross_steps[row_i],
            n_in=int(np.sum(v_s < -1e-3)),
            n_out=int(np.sum(v_s > 1e-3)),
            r_med=float(np.median(r_s)),
            v_rms=float(np.sqrt(np.mean(v_s**2))),
        )
    return [res for res in out_ordered if res is not None]


def run_cold_dst_collapse(
    n_shells: int = 100,
    r0: float = 6.0,
    profile: str = "uniform",
    p0: float = 0.0,
    floor: float = 0.05,
    t_max: float = 40.0,
    dt: float = 0.002,
    branch: str = "sigma_E",
    r_min: float = 1e-3,
) -> ColdCollapseResult:
    """Simulate pressureless, zero-turbulence self-gravitating DST spherical shells (units ``G = c = M = 1``).

    Supports both mass-shell Hamiltonian branches:
    - ``branch="sigma_E"``: canonical local positive-inertial-energy branch
      ``H = Omega * sqrt(Omega^2 p^2 + 1)``, where discrete-lattice crossing into ``Omega < 0``
      immediately flips the velocity sign via ``Omega^3``.
    - ``branch="sigma_H"``: conserved coordinate-time energy branch
      ``H = |Omega| * sqrt(Omega^2 p^2 + 1)`` (smoothed at the lattice floor
      ``Omega_abs = sqrt(Omega^2 + floor^2)``), allowing shells to penetrate smoothly into Layer 2
      and rebound against the negative-time repulsive force.
    """
    return run_cold_dst_collapse_batch(
        [(profile, p0, branch)],
        n_shells=n_shells,
        r0=r0,
        floor=floor,
        t_max=t_max,
        dt=dt,
        branch=branch,
        r_min=r_min,
    )[0]


def uniform_center_potential(mass_solar: float, rho_kg_m3: float = RHO_NUC_SAT) -> float:
    """Shape-independent upper-bound central potential ``U(0)`` for total mass ``M`` and cap ``rho``.

    Uses CODATA 2018 ``G, c`` and IAU 2015 ``GM_sun`` (SSOT).
    """
    if mass_solar <= 0.0 or rho_kg_m3 <= 0.0:
        raise ValueError("mass_solar and rho_kg_m3 must be positive")
    codata = load_codata()
    c = codata.c_light
    g_const = codata.G
    gm = mass_solar * GM_SUN
    return (1.5 / (c**2)) * ((4.0 * math.pi * g_const * rho_kg_m3) / 3.0) ** (1.0 / 3.0) * (
        gm ** (2.0 / 3.0)
    )


def layer_threshold_mass_solar(k: int, rho_kg_m3: float = RHO_NUC_SAT) -> float:
    """Minimum mass (in ``M_sun``) needed for a density-capped body (``rho <= rho_kg_m3``) to enter Layer ``k >= 2``."""
    if k < 2:
        raise ValueError("layer_threshold_mass_solar requires k >= 2")
    if rho_kg_m3 <= 0.0:
        raise ValueError("rho_kg_m3 must be positive")
    codata = load_codata()
    c = codata.c_light
    g_const = codata.G
    u_req = layer_boundary_u(k - 1)
    gm_req = math.sqrt(3.0 / (4.0 * math.pi * g_const * rho_kg_m3)) * ((2.0 / 3.0) * u_req * c**2) ** 1.5
    return gm_req / GM_SUN


@dataclass(frozen=True)
class StaticSaturationRow:
    """Static nuclear-saturation upper bound for a given total mass (in ``M_sun``)."""

    mass_solar: float
    u_at_rho0: float
    layer_at_rho0: int
    u_at_10rho0: float
    layer_at_10rho0: int


DEFAULT_MASS_GRID: tuple[float, ...] = (
    1.4,
    3.0,
    10.0,
    30.0,
    100.0,
    1.0e3,
    1.0e6,
    1.0e9,
    1.0e10,
)


def static_saturation_table(
    masses_solar: Sequence[float] = DEFAULT_MASS_GRID,
    rho_0: float = RHO_NUC_SAT,
) -> list[StaticSaturationRow]:
    """Compute shape-independent static potential and layer ceilings at ``rho_0`` and ``10 rho_0``."""
    rows: list[StaticSaturationRow] = []
    for m_sol in masses_solar:
        u1 = uniform_center_potential(m_sol, rho_0)
        u10 = uniform_center_potential(m_sol, 10.0 * rho_0)
        rows.append(
            StaticSaturationRow(
                mass_solar=m_sol,
                u_at_rho0=u1,
                layer_at_rho0=layer_of_u(u1),
                u_at_10rho0=u10,
                layer_at_10rho0=layer_of_u(u10),
            )
        )
    return rows


def point_layer_radius(ell_g: float, k: int) -> float:
    """Exact point-mass ``k``-th layer boundary radius ``r_k = ell_G / U_k`` (``k >= 1``).

    Lean: ``pointLayerRadius``.
    """
    if ell_g <= 0.0 or k < 1:
        raise ValueError("point_layer_radius requires ell_g > 0 and k >= 1")
    return ell_g / layer_boundary_u(k)


def point_layer_thickness(ell_g: float, k: int) -> float:
    """Exact point-mass radial thickness ``Delta r_k = r_{k-1} - r_k`` of Layer ``k >= 2``.

    Lean: ``pointLayerThickness``.
    """
    if ell_g <= 0.0 or k < 2:
        raise ValueError("point_layer_thickness requires ell_g > 0 and k >= 2")
    return point_layer_radius(ell_g, k - 1) - point_layer_radius(ell_g, k)


@dataclass(frozen=True)
class TurbulenceMixingRow:
    """Effective resolvable layer ceiling for a given turbulent mixing scale ``L_turb``."""

    label: str
    l_turb_m: float
    eta: float
    k_core_exact: int
    k_shell_exact: int
    k_core_bound: float
    k_shell_bound: float


DEFAULT_TURBULENCE_SCALES: tuple[tuple[str, float], ...] = (
    ("Large eddy (100 m)", 100.0),
    ("Mesoscale turbulence (10 m)", 10.0),
    ("Small-scale turbulence (1 m)", 1.0),
    ("Centimetre eddy (1 cm)", 1.0e-2),
    ("Microturbulence (10 um)", 1.0e-5),
    ("Mean-free-path scale (1 um)", 1.0e-6),
)


def turbulence_mixing_table(
    mass_solar: float = 1.0,
    scales_m: Sequence[tuple[str, float]] = DEFAULT_TURBULENCE_SCALES,
    max_k: int = 30,
) -> list[TurbulenceMixingRow]:
    """Compute exact resolvable layer counts and strict logarithmic ceilings for ``mass_solar``."""
    star = reference_star(mass_solar)
    r_null = R0_OVER_LG * star.ell_g
    rows: list[TurbulenceMixingRow] = []
    for label, l_m in scales_m:
        if l_m <= 0.0:
            raise ValueError("Turbulence scale must be positive")
        eta = l_m / r_null
        k_core = 1
        for k in range(1, max_k):
            if point_layer_radius(star.ell_g, k) >= l_m:
                k_core = k
            else:
                break
        k_shell = 1
        for k in range(2, max_k):
            if point_layer_thickness(star.ell_g, k) >= l_m:
                k_shell = k
            else:
                break
        k_core_bd = 1.0 + LOG_LAYER_SLOPE * math.log(1.0 / eta)
        k_shell_bd = 2.0 + LOG_LAYER_SLOPE * math.log(1.0 / eta)
        rows.append(
            TurbulenceMixingRow(
                label=label,
                l_turb_m=l_m,
                eta=eta,
                k_core_exact=k_core,
                k_shell_exact=k_shell,
                k_core_bound=k_core_bd,
                k_shell_bound=k_shell_bd,
            )
        )
    return rows
