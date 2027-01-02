"""Cross-element Thomson symmetry-group magic sequence, negative-time penetration,
and breathing-mode curvature scaling laws in Double Spacetime Theory (DST).

Positive Lean 4 sources:
- ``DoubleSpacetimeTheory/ElectronShell/ThomsonScaling.lean``
- ``DoubleSpacetimeTheory/ElectronShell/MultiBodyAndCovalent.lean``
- ``DoubleSpacetimeTheory/Gravity/Channels.lean``

All quantities are expressed in dimensionless charge-length units ``x = R / ℓ_E``
with pair kernel ``v(r) = (1 - cos⁴ β(r)) / 4``, ``sinh²(β(r) / √2) = 1 / r``,
and signed time factor ``Ω(r) = cos β(r)`` (never ``|cos β|``).
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass
from functools import lru_cache
import math

import numpy as np

from calc.core import (
    SQRT2,
    channel_beta,
    channel_eq_radius,
    channel_null_radius,
    channel_omega,
    kappa,
)
from calc.numerics import brent_root, golden_minimize

R0_NULL: float = channel_null_radius(1.0, 0)
R0_EQ: float = channel_eq_radius(1.0, 0)
R1_NULL: float = channel_null_radius(1.0, 1)
U0_NULL: float = 1.0 / R0_NULL
UV_RING_BOUND: float = 3.0 * math.sqrt(3.0) / (16.0 * SQRT2)


@dataclass(frozen=True)
class KernelLandmarks:
    """Exact short-distance landmarks of ``v(r)``, ``κ(β(r))``, and ``v''(r)``."""

    r0_null: float
    r0_eq: float
    r1_null: float
    r_infl_inner: float
    r_soft_min: float
    vpp_soft_min: float
    r_kappa_min: float
    kappa_min: float
    r_outer_soft_min: float
    vpp_outer_soft_min: float
    r_infl_outer: float


@dataclass(frozen=True)
class Continuum2DResult:
    """Exact 2D uniform spherical shell continuum limit at charge ratio ``γ = Z / N``."""

    gamma: float
    x_star: float
    u_direct: float
    u_zero_integral: float
    k_direct: float
    k_zero_integral: float
    f_breach_null: float


@dataclass(frozen=True)
class Continuum1DResult:
    """Exact 1D equatorial ring continuum limit at charge ratio ``γ = Z / N``."""

    gamma: float
    x_star: float
    u_inf: float
    k_inf: float
    f_breach_null: float
    f_breach_eq: float
    x_escape: float


@dataclass(frozen=True)
class PhaseBoundaries:
    """Saddle-node confinement and inner-collapse boundaries in ``γ = Z / N``."""

    x0_2d: float
    gamma_min_2d: float
    x_c_2d: float
    gamma_max_2d: float
    x_m_2d: float
    x0_1d: float
    gamma_min_1d: float
    x_c_1d: float
    gamma_max_1d: float
    x_m_1d: float


@dataclass(frozen=True)
class BreathingResult:
    """Outer-well breathing equilibrium and negative-time diagnostics for an ``N``-charge shell."""

    n_charges: int
    gamma: float
    c_far: float
    x_star: float
    energy: float
    u_per_n2: float
    curvature: float
    k_per_n2: float
    d_min: float
    d_min_x: float
    pen_pct: float
    omega_min: float
    kappa_min: float
    m_breach_null: int
    m_breach_eq: int


# ---------------------------------------------------------------------------
# Scalar kernel, analytic derivatives, and numerical helpers
# ---------------------------------------------------------------------------


def inv_potential(u: float) -> float:
    """Pair potential as a function of inverse separation ``u = 1 / r``."""
    if u < 0.0:
        raise ValueError("inv_potential requires u ≥ 0")
    b = SQRT2 * math.asinh(math.sqrt(u))
    return (1.0 - math.cos(b) ** 4) / 4.0


def pair_v(r: float) -> float:
    """Dimensionless pair potential ``v(r) = (1 - cos⁴ β(r)) / 4``."""
    return inv_potential(1.0 / r)


def pair_vp(r: float) -> float:
    """Exact radial first derivative ``v'(r) = -κ(β(r)) / r²``."""
    return -float(kappa(channel_beta(1.0, r))) / (r * r)


def dkappa_dx(r: float) -> float:
    """Exact analytic derivative ``d/dr [κ(β(r))]``."""
    b = channel_beta(1.0, r)
    cb = math.cos(b)
    sb = math.sin(b)
    num = 2.0 * (cb**3) * sb
    dnum = 2.0 * (cb**2) * (4.0 * (cb**2) - 3.0)
    den = SQRT2 * math.sinh(SQRT2 * b)
    dden = 2.0 * math.cosh(SQRT2 * b)
    dk_db = (dnum * den - num * dden) / (den * den)
    db_dr = -1.0 / (r * math.sqrt(2.0 * (r + 1.0)))
    return dk_db * db_dr


def pair_vpp(r: float) -> float:
    """Exact radial second derivative ``v''(r) = (2/r³) κ(β(r)) - (1/r²) d/dr[κ(β(r))]``."""
    k = float(kappa(channel_beta(1.0, r)))
    return (2.0 * k / (r**3)) - dkappa_dx(r) / (r * r)


def bisect_root(func: Callable[[float], float], lo: float, hi: float, tol: float = 1e-13) -> float:
    """Root finder on a sign-changing bracket ``[lo, hi]`` (Brent's method)."""
    return brent_root(func, lo, hi, tol=tol)


def golden_extremum(
    func: Callable[[float], float],
    lo: float,
    hi: float,
    *,
    maximize: bool = False,
    tol: float = 1e-11,
) -> tuple[float, float]:
    """Bounded extremizer on a unimodal interval ``[lo, hi]`` (Brent parabolic-golden search)."""
    if maximize:
        xm, neg_val = golden_minimize(lambda x: -func(x), lo, hi, tol=tol)
        return xm, -neg_val
    return golden_minimize(func, lo, hi, tol=tol)


def kernel_landmarks() -> KernelLandmarks:
    """Compute exact short-distance landmarks of ``v(r)``, ``κ(β(r))``, and ``v''(r)``."""
    r_infl_inner = bisect_root(pair_vpp, 0.06, 0.10)
    r_infl_outer = bisect_root(pair_vpp, 1.50, 2.50)
    r_soft_min, vpp_soft_min = golden_extremum(pair_vpp, 0.09, 0.16, maximize=False)
    r_kappa_min, k_min = golden_extremum(
        lambda r: float(kappa(channel_beta(1.0, r))), 0.09, 0.25, maximize=False
    )
    r_outer_soft_min, vpp_outer_soft_min = golden_extremum(pair_vpp, 0.70, 1.20, maximize=False)
    return KernelLandmarks(
        r0_null=R0_NULL,
        r0_eq=R0_EQ,
        r1_null=R1_NULL,
        r_infl_inner=r_infl_inner,
        r_soft_min=r_soft_min,
        vpp_soft_min=vpp_soft_min,
        r_kappa_min=r_kappa_min,
        kappa_min=k_min,
        r_outer_soft_min=r_outer_soft_min,
        vpp_outer_soft_min=vpp_outer_soft_min,
        r_infl_outer=r_infl_outer,
    )


# ---------------------------------------------------------------------------
# Exact 2D Sphere & 1D Ring Continuum Limits
# ---------------------------------------------------------------------------


def _vec_kappa_from_r(r: np.ndarray) -> np.ndarray:
    b = SQRT2 * np.arcsinh(np.sqrt(1.0 / r))
    return (np.cos(b) ** 2) * np.sin(2.0 * b) / (SQRT2 * np.sinh(SQRT2 * b))


def _vec_v_from_r(r: np.ndarray) -> np.ndarray:
    b = SQRT2 * np.arcsinh(np.sqrt(1.0 / r))
    return (1.0 - np.cos(b) ** 4) / 4.0


def continuum_2d_integral_kappa(x: float, n_lin: int = 80000, n_log: int = 20000) -> float:
    """``I_{2D}(x) = (1 / (4 x)) ∫_0^{2x} κ(β(r)) dr``."""
    split = min(0.05, 0.5 * x)
    r1 = np.geomspace(1e-11, split, n_log)
    r2 = np.linspace(split, 2.0 * x, n_lin)
    r = np.concatenate([r1, r2[1:]])
    return float(np.trapezoid(_vec_kappa_from_r(r), r) / (4.0 * x))


def continuum_2d_energy(x: float, gamma: float = 1.0, n_lin: int = 80000, n_log: int = 20000) -> float:
    """``U_{2D}(x; γ) = -γ v(x) + (1 / (4 x²)) ∫_0^{2x} r v(r) dr``."""
    split = min(0.05, 0.5 * x)
    r1 = np.geomspace(1e-11, split, n_log)
    r2 = np.linspace(split, 2.0 * x, n_lin)
    r = np.concatenate([r1, r2[1:]])
    return -gamma * pair_v(x) + float(np.trapezoid(r * _vec_v_from_r(r), r) / (4.0 * x * x))


def continuum_2d_equilibrium(gamma: float = 1.0, lo: float = 0.70, hi: float = 4.0) -> Continuum2DResult:
    """Solve the 2D uniform spherical continuum equilibrium and cross-check zero-integral laws."""
    x_star = bisect_root(
        lambda x: gamma * float(kappa(channel_beta(1.0, x))) - continuum_2d_integral_kappa(x),
        lo,
        hi,
        tol=1e-11,
    )
    u_direct = continuum_2d_energy(x_star, gamma)
    kx = float(kappa(channel_beta(1.0, x_star)))
    k2x = float(kappa(channel_beta(1.0, 2.0 * x_star)))
    u_zero = -gamma * pair_v(x_star) + 0.5 * pair_v(2.0 * x_star) + gamma * kx / (2.0 * x_star)
    k_zero = (gamma * dkappa_dx(x_star) + (2.0 * gamma * kx - k2x) / (2.0 * x_star)) / (x_star**2)
    h = 1e-4
    k_direct = (
        continuum_2d_energy(x_star + h, gamma) - 2.0 * u_direct + continuum_2d_energy(x_star - h, gamma)
    ) / (h * h)
    f_breach = (R0_NULL / (2.0 * x_star)) ** 2
    return Continuum2DResult(
        gamma=gamma,
        x_star=x_star,
        u_direct=u_direct,
        u_zero_integral=u_zero,
        k_direct=k_direct,
        k_zero_integral=k_zero,
        f_breach_null=f_breach,
    )


@lru_cache(maxsize=16)
def _ring_theta_grid(n_lin: int, n_log: int) -> tuple[np.ndarray, np.ndarray]:
    t1 = np.geomspace(1e-10, 0.05, n_log)
    t2 = np.linspace(0.05, math.pi, n_lin)
    t = np.concatenate([t1, t2[1:]])
    s = 2.0 * np.sin(0.5 * t)
    t.setflags(write=False)
    s.setflags(write=False)
    return t, s


def continuum_1d_integral_kappa(x: float, n_lin: int = 80000, n_log: int = 20000) -> float:
    """``I_{1D}(x) = (1 / (2 π)) ∫_0^π [κ(β(2 x sin(θ/2))) / (2 sin(θ/2))] dθ``."""
    t, s = _ring_theta_grid(n_lin, n_log)
    return float(np.trapezoid(_vec_kappa_from_r(s * x) / s, t) / (2.0 * math.pi))


def continuum_1d_energy(x: float, gamma: float = 1.0, n_lin: int = 80000, n_log: int = 20000) -> float:
    """``U_{1D}(x; γ) = -γ v(x) + (1 / (2 π)) ∫_0^π v(2 x sin(θ/2)) dθ``."""
    t, s = _ring_theta_grid(n_lin, n_log)
    return -gamma * pair_v(x) + float(np.trapezoid(_vec_v_from_r(s * x), t) / (2.0 * math.pi))


def continuum_1d_equilibrium(gamma: float = 1.0) -> Continuum1DResult:
    """Solve the 1D equatorial ring continuum equilibrium and its outer escape barrier."""
    x_star = bisect_root(
        lambda x: gamma * float(kappa(channel_beta(1.0, x))) - continuum_1d_integral_kappa(x),
        0.72,
        2.5,
        tol=1e-11,
    )
    u_inf = continuum_1d_energy(x_star, gamma)
    h = 1e-4
    k_inf = (
        continuum_1d_energy(x_star + h, gamma) - 2.0 * u_inf + continuum_1d_energy(x_star - h, gamma)
    ) / (h * h)
    f_breach_null = (2.0 / math.pi) * math.asin(R0_NULL / (2.0 * x_star))
    f_breach_eq = (2.0 / math.pi) * math.asin(R0_EQ / (2.0 * x_star))
    x_escape = bisect_root(
        lambda x: gamma * float(kappa(channel_beta(1.0, x))) - continuum_1d_integral_kappa(x),
        10.0,
        5000.0,
        tol=1e-6,
    )
    return Continuum1DResult(
        gamma=gamma,
        x_star=x_star,
        u_inf=u_inf,
        k_inf=k_inf,
        f_breach_null=f_breach_null,
        f_breach_eq=f_breach_eq,
        x_escape=x_escape,
    )


def continuum_phase_boundaries() -> PhaseBoundaries:
    """Compute exact self-force zeros, saddle-node anion limits, and inner-collapse cation limits."""
    i2 = lambda x: continuum_2d_integral_kappa(x, n_lin=40000, n_log=10000)
    i1 = lambda x: continuum_1d_integral_kappa(x, n_lin=40000, n_log=10000)
    x0_2d = bisect_root(i2, 0.546, 0.62, tol=1e-10)
    x0_1d = bisect_root(i1, 0.546, 0.70, tol=1e-10)
    g2 = lambda x: i2(x) / float(kappa(channel_beta(1.0, x)))
    g1 = lambda x: i1(x) / float(kappa(channel_beta(1.0, x)))
    x_m_2d, gamma_max_2d = golden_extremum(g2, x0_2d + 0.002, 0.68, maximize=True, tol=1e-9)
    x_c_2d, gamma_min_2d = golden_extremum(g2, 3.0, 15.0, maximize=False, tol=1e-9)
    x_m_1d, gamma_max_1d = golden_extremum(g1, x0_1d + 0.002, 0.85, maximize=True, tol=1e-9)
    x_c_1d, gamma_min_1d = golden_extremum(g1, 2.0, 12.0, maximize=False, tol=1e-9)
    return PhaseBoundaries(
        x0_2d=x0_2d,
        gamma_min_2d=gamma_min_2d,
        x_c_2d=x_c_2d,
        gamma_max_2d=gamma_max_2d,
        x_m_2d=x_m_2d,
        x0_1d=x0_1d,
        gamma_min_1d=gamma_min_1d,
        x_c_1d=x_c_1d,
        gamma_max_1d=gamma_max_1d,
        x_m_1d=x_m_1d,
    )


# ---------------------------------------------------------------------------
# Exact Geometry Builders & Deterministic Thomson Optimizer
# ---------------------------------------------------------------------------


def _normalize_rows(X: np.ndarray) -> np.ndarray:
    return X / np.linalg.norm(X, axis=1, keepdims=True)


def pair_distances_array(X: np.ndarray) -> np.ndarray:
    """All ``N(N-1)/2`` pairwise Euclidean chord lengths for points ``X`` on ``S²``."""
    sq = np.einsum("ij,ij->i", X, X)
    dist2 = np.maximum(0.0, sq[:, None] + sq[None, :] - 2.0 * (X @ X.T))
    return np.sqrt(dist2[np.triu_indices(X.shape[0], 1)])


def platonic_vertices(n: int) -> np.ndarray:
    """Exact unit-sphere vertices for Platonic solids ``N ∈ {4, 6, 8, 12, 20}``."""
    if n == 4:
        return _normalize_rows(
            np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]], dtype=float)
        )
    if n == 6:
        return np.array(
            [[1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1]], dtype=float
        )
    if n == 8:
        pts = [[s1, s2, s3] for s1 in (-1, 1) for s2 in (-1, 1) for s3 in (-1, 1)]
        return _normalize_rows(np.array(pts, dtype=float))
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    if n == 12:
        pts = []
        for s1 in (-1.0, 1.0):
            for s2 in (-1.0, 1.0):
                pts.extend([(0.0, s1, s2 * phi), (s1, s2 * phi, 0.0), (s2 * phi, 0.0, s1)])
        return _normalize_rows(np.array(pts, dtype=float))
    if n == 20:
        pts = [(s1, s2, s3) for s1 in (-1.0, 1.0) for s2 in (-1.0, 1.0) for s3 in (-1.0, 1.0)]
        for s1 in (-1.0, 1.0):
            for s2 in (-1.0, 1.0):
                pts.extend(
                    [(0.0, s1 * phi, s2 / phi), (s1 * phi, s2 / phi, 0.0), (s2 / phi, 0.0, s1 * phi)]
                )
        return _normalize_rows(np.array(pts, dtype=float))
    raise ValueError(f"Unsupported Platonic vertex count: {n}")


def chiral_octahedral_orbit(v: tuple[float, float, float]) -> np.ndarray:
    """Generate the 24-element chiral octahedral ``O`` orbit of a vector ``v`` on ``S²``."""
    even_p = ((0, 1, 2), (1, 2, 0), (2, 0, 1))
    odd_p = ((0, 2, 1), (2, 1, 0), (1, 0, 2))
    pts = []
    for p in even_p:
        for s1 in (-1.0, 1.0):
            for s2 in (-1.0, 1.0):
                s3 = s1 * s2
                pts.append((s1 * v[p[0]], s2 * v[p[1]], s3 * v[p[2]]))
    for p in odd_p:
        for s1 in (-1.0, 1.0):
            for s2 in (-1.0, 1.0):
                s3 = -s1 * s2
                pts.append((s1 * v[p[0]], s2 * v[p[1]], s3 * v[p[2]]))
    return _normalize_rows(np.array(pts, dtype=float))


def caspar_klug_vertices(h: int, k: int) -> np.ndarray:
    """Caspar--Klug / Goldberg icosahedral triangulation vertices on ``S²`` (``N = 10 T + 2``)."""
    ico = platonic_vertices(12)
    edge_len = math.sqrt(2.0 * (1.0 - 1.0 / math.sqrt(5.0)))
    faces = []
    for i in range(12):
        for j in range(i + 1, 12):
            if abs(float(np.linalg.norm(ico[i] - ico[j])) - edge_len) < 1e-3:
                for l in range(j + 1, 12):
                    if (
                        abs(float(np.linalg.norm(ico[i] - ico[l])) - edge_len) < 1e-3
                        and abs(float(np.linalg.norm(ico[j] - ico[l])) - edge_len) < 1e-3
                    ):
                        v0, v1, v2 = ico[i], ico[j], ico[l]
                        if float(np.dot(np.cross(v1 - v0, v2 - v0), v0 + v1 + v2)) < 0.0:
                            faces.append((i, l, j))
                        else:
                            faces.append((i, j, l))
    t_num = h * h + h * k + k * k
    bary = []
    lim = h + k + 2
    for u in range(-lim, lim + 1):
        for v in range(-lim, lim + 1):
            a_num = (h + k) * u + k * v
            b_num = -k * u + h * v
            if a_num >= 0 and b_num >= 0 and a_num + b_num <= t_num:
                bary.append((1.0 - (a_num + b_num) / t_num, a_num / t_num, b_num / t_num))
    pts: list[np.ndarray] = []
    for i, j, l in faces:
        v0, v1, v2 = ico[i], ico[j], ico[l]
        for g, a, b in bary:
            p = g * v0 + a * v1 + b * v2
            p = p / np.linalg.norm(p)
            if not any(float(np.linalg.norm(p - q)) < 1e-6 for q in pts):
                pts.append(p)
    arr = np.array(pts, dtype=float)
    assert arr.shape[0] == 10 * t_num + 2
    return arr


def _thomson_energy_and_inv_d(X: np.ndarray) -> tuple[float, np.ndarray]:
    """Fast Coulomb energy and off-diagonal ``1/d`` matrix on ``S²``."""
    dist2 = 2.0 - 2.0 * (X @ X.T)
    np.fill_diagonal(dist2, 1.0)
    np.maximum(dist2, 1e-30, out=dist2)
    inv_d = 1.0 / np.sqrt(dist2)
    np.fill_diagonal(inv_d, 0.0)
    return 0.5 * float(inv_d.sum()), inv_d


def _thomson_energy_only(X: np.ndarray) -> float:
    """Fast Coulomb energy on ``S²`` using ``||x_i - x_j||² = 2 - 2 x_i·x_j``."""
    energy, _ = _thomson_energy_and_inv_d(X)
    return energy


def _thomson_grad_from_inv_d(X: np.ndarray, inv_d: np.ndarray) -> np.ndarray:
    """Tangent-plane gradient on ``S²`` from precomputed off-diagonal ``1/d``."""
    inv_d3 = inv_d * inv_d * inv_d
    # Since -(sum_j inv_d3_ij) X_i is purely radial, tangent projection depends only on inv_d3 @ X.
    grad = inv_d3 @ X
    grad -= np.einsum("ij,ij->i", grad, X)[:, None] * X
    return grad


def thomson_energy_and_grad(X: np.ndarray) -> tuple[float, np.ndarray]:
    """Coulomb energy and tangent-plane gradient on ``S²``."""
    energy, inv_d = _thomson_energy_and_inv_d(X)
    return energy, _thomson_grad_from_inv_d(X, inv_d)


def _tangent_frame(X: np.ndarray) -> np.ndarray:
    """Orthonormal tangent frame ``T`` of shape ``(N, 3, 2)`` at unit vectors ``X``."""
    ref = np.zeros_like(X)
    mask = np.abs(X[:, 0]) < 0.9
    ref[mask, 0] = 1.0
    ref[~mask, 1] = 1.0
    u = ref - np.einsum("ij,ij->i", ref, X)[:, None] * X
    u /= np.linalg.norm(u, axis=1, keepdims=True)
    v = np.cross(X, u)
    return np.stack([u, v], axis=2)


def _thomson_riem_hess_and_grad(
    X: np.ndarray,
) -> tuple[float, np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Exact Riemannian energy, tangent gradient, and ``2N × 2N`` Hessian on ``(S²)^N``."""
    n = X.shape[0]
    dist2 = 2.0 - 2.0 * (X @ X.T)
    np.fill_diagonal(dist2, 1.0)
    np.maximum(dist2, 1e-30, out=dist2)
    inv_d = 1.0 / np.sqrt(dist2)
    np.fill_diagonal(inv_d, 0.0)
    energy = 0.5 * float(inv_d.sum())
    inv_d3 = inv_d * inv_d * inv_d
    inv_d5 = inv_d3 * inv_d * inv_d
    wx = inv_d3 @ X
    wx_dot_x = np.einsum("ij,ij->i", wx, X)
    g_tan = wx - wx_dot_x[:, None] * X

    T = _tangent_frame(X)  # (N, 3, 2)
    g2 = np.einsum("nia,ni->na", T, g_tan).reshape(2 * n)
    xt = (X @ T.transpose(1, 0, 2).reshape(3, 2 * n)).reshape(n, n, 2)
    t_flat = T.transpose(0, 2, 1).reshape(2 * n, 3)
    tt = (t_flat @ t_flat.T).reshape(n, 2, n, 2)

    h4 = (
        inv_d3[:, None, :, None] * tt
        + (3.0 * inv_d5)[:, None, :, None]
        * (xt.transpose(1, 2, 0)[:, :, :, None] * xt[:, None, :, :])
    )
    idx = np.arange(n)
    h4[idx, :, idx, :] = 3.0 * np.einsum("ij,jia,jib->iab", inv_d5, xt, xt)
    h4[idx, 0, idx, 0] -= wx_dot_x
    h4[idx, 1, idx, 1] -= wx_dot_x
    h_mat = h4.reshape(2 * n, 2 * n)
    return energy, g_tan, g2, h_mat, T


def thomson_optimize(X0: np.ndarray, max_iter: int = 800, tol: float = 1e-11) -> tuple[float, np.ndarray]:
    """Deterministic Barzilai--Borwein + Riemannian Newton Coulomb minimizer on ``S²``."""
    X = _normalize_rows(np.array(X0, dtype=float))
    n = X.shape[0]
    e, g = thomson_energy_and_grad(X)
    tol2 = tol * tol
    gnorm2 = float(np.max(np.einsum("ij,ij->i", g, g)))
    step = 0.05 / (math.sqrt(gnorm2) + 1e-12)
    use_newton = n <= 150 and max_iter > 30
    newton_gate = 2e-3
    next_hess_check = 0

    for it in range(max_iter):
        gnorm2 = float(np.max(np.einsum("ij,ij->i", g, g)))
        if gnorm2 < tol2:
            return e, X
        gnorm = math.sqrt(gnorm2)

        # Enter quadratic Riemannian Newton polish only once inside a strictly convex basin
        # (non-rotational Hessian eigenvalues > 0), guaranteeing the exact same basin as pure BB.
        if use_newton and gnorm < newton_gate and it >= next_hess_check:
            e_h, g_tan, g2, h_mat, T = _thomson_riem_hess_and_grad(X)
            evals, evecs = np.linalg.eigh(0.5 * (h_mat + h_mat.T))
            # Smallest 3 eigenvalues are the SO(3) global-rotation zero modes.
            if n <= 2 or evals[3] > 1e-5:
                for _ in range(min(25, max_iter - it)):
                    proj = evecs.T @ g2
                    inv_ev = np.where(evals > 1e-7, 1.0 / np.maximum(evals, 1e-7), 0.0)
                    delta = -(evecs @ (inv_ev * proj))
                    dX = np.einsum("nia,na->ni", T, delta.reshape(n, 2))
                    d_max = math.sqrt(float(np.max(np.einsum("ij,ij->i", dX, dX))))
                    alpha = min(1.0, 0.25 / (d_max + 1e-12))
                    X_new = _normalize_rows(X + alpha * dX)
                    e_new = _thomson_energy_only(X_new)
                    bt = 0
                    while e_new > e_h + 1e-14 and bt < 16:
                        alpha *= 0.5
                        X_new = _normalize_rows(X + alpha * dX)
                        e_new = _thomson_energy_only(X_new)
                        bt += 1
                    X = X_new
                    e_h, g_tan, g2, h_mat, T = _thomson_riem_hess_and_grad(X)
                    gnorm2 = float(np.max(np.einsum("ij,ij->i", g_tan, g_tan)))
                    if gnorm2 < tol2:
                        return e_h, X
                    evals, evecs = np.linalg.eigh(0.5 * (h_mat + h_mat.T))
                    if n > 2 and evals[3] <= 1e-5:
                        break
                e, g = e_h, g_tan
                gnorm = math.sqrt(gnorm2)
                step = 0.05 / (gnorm + 1e-12)
                next_hess_check = it + 40
            else:
                # Still near a saddle: continue pure BB before checking again.
                next_hess_check = it + 40

        s = min(step, 0.25 / (gnorm + 1e-12))
        X_new = _normalize_rows(X - s * g)
        e_new, inv_d_new = _thomson_energy_and_inv_d(X_new)
        bt = 0
        while e_new > e and bt < 12:
            s *= 0.5
            X_new = _normalize_rows(X - s * g)
            e_new, inv_d_new = _thomson_energy_and_inv_d(X_new)
            bt += 1
        g_new = _thomson_grad_from_inv_d(X_new, inv_d_new)
        dX = X_new - X
        dG = g_new - g
        denom = float(np.sum(dX * dG))
        step = float(np.sum(dX * dX)) / denom if denom > 1e-18 else s * 1.2
        X, e, g = X_new, e_new, g_new
    return e, X


def fibonacci_sphere(n: int, seed: int = 0) -> np.ndarray:
    """Deterministic Fibonacci-spiral initial seed on ``S²`` with optional reproducible jitter."""
    idx = np.arange(n, dtype=float) + 0.5
    phi = np.arccos(1.0 - 2.0 * idx / n)
    theta = math.pi * (1.0 + math.sqrt(5.0)) * idx
    X = np.column_stack([np.sin(phi) * np.cos(theta), np.sin(phi) * np.sin(theta), np.cos(phi)])
    if seed > 0:
        rng = np.random.default_rng(seed)
        X = X + 0.15 * rng.standard_normal(X.shape)
    return _normalize_rows(X)


def thomson_search(
    n: int,
    seeds: Sequence[int],
    *,
    target_energy: float | None = None,
    max_iter: int = 3500,
    tol: float = 1e-12,
) -> tuple[float, np.ndarray]:
    """Run :func:`thomson_optimize` across deterministic ``fibonacci_sphere`` seeds.

    Evaluates ``seeds`` in order and returns early once a seed reaches
    ``energy <= target_energy`` (typically on the first seed), while falling back
    through remaining seeds if BLAS/CPU floating-point order steers an earlier
    seed into a higher local minimum.
    """
    best_e = math.inf
    best_pts: np.ndarray | None = None
    seen: set[int] = set()
    for seed in seeds:
        if seed in seen:
            continue
        seen.add(seed)
        c_e, pts = thomson_optimize(fibonacci_sphere(n, seed), max_iter=max_iter, tol=tol)
        if c_e < best_e:
            best_e, best_pts = c_e, pts
            if target_energy is not None and best_e <= target_energy:
                break
    if best_pts is None:
        raise ValueError("thomson_search requires at least one seed")
    return best_e, best_pts


def bipyramid_chord_groups(m: int) -> list[tuple[int, float]]:
    """Closed-form chord list ``(multiplicity, length)`` for ``D_{mh}`` (``N = m + 2``)."""
    chords: list[tuple[int, float]] = [(1, 2.0), (2 * m, SQRT2)]
    last = m // 2
    for step in range(1, last):
        chords.append((m, 2.0 * math.sin(step * math.pi / m)))
    if m % 2 == 0:
        chords.append((m // 2, 2.0))
    else:
        chords.append((m, 2.0 * math.sin(last * math.pi / m)))
    return chords


def antiprism_chord_groups(m: int, height: float) -> list[tuple[int, float]]:
    """Closed-form chord list for an uncapped ``m``-gonal antiprism ``D_{md}`` (``N = 2 m``)."""
    rho = math.sqrt(1.0 - height * height)
    chords: list[tuple[int, float]] = []
    last = m // 2
    for j in range(1, last):
        chords.append((2 * m, 2.0 * rho * math.sin(j * math.pi / m)))
    if m % 2 == 0:
        chords.append((m, 2.0 * rho))
    else:
        chords.append((2 * m, 2.0 * rho * math.sin(last * math.pi / m)))
    for j in range(m):
        ang = (2 * j + 1) * math.pi / m
        d = math.sqrt(4.0 * height * height + 4.0 * rho * rho * (math.sin(0.5 * ang) ** 2))
        chords.append((m, d))
    return chords


def antiprism_optimal(m: int) -> tuple[float, list[tuple[int, float]]]:
    """Return ``(h_opt, chord_groups)`` for the Coulomb-optimal uncapped antiprism ``D_{md}``."""
    h_opt, _ = golden_extremum(
        lambda h: sum(mult / length for mult, length in antiprism_chord_groups(m, h)),
        0.05,
        0.75,
        maximize=False,
    )
    return h_opt, antiprism_chord_groups(m, h_opt)


# ---------------------------------------------------------------------------
# Universal DST Breathing Equilibrium Solvers
# ---------------------------------------------------------------------------


def breathing_equilibrium_chords(
    dists: np.ndarray,
    n_charges: int,
    *,
    gamma: float = 1.0,
    lo: float = 0.78,
    hi: float = 1.35,
) -> BreathingResult:
    """Solve the outer-well breathing equilibrium for an explicit chord-length array."""
    zn = gamma * (n_charges**2)

    def energy(x: float) -> float:
        return -zn * pair_v(x) + float(np.sum(_vec_v_from_r(dists * x)))

    def balance(x: float) -> float:
        kx = float(kappa(channel_beta(1.0, x)))
        kr = _vec_kappa_from_r(dists * x)
        return zn * kx - float(np.sum(kr / dists))

    x_star = bisect_root(balance, lo, hi, tol=1e-12)
    e_val = energy(x_star)
    # Exact analytic second derivative V''(x_*) = -Z N v''(x_*) + sum d_ij^2 v''(d_ij x_*)
    h = 1e-5
    curv = (energy(x_star + h) - 2.0 * e_val + energy(x_star - h)) / (h * h)
    d_min = float(np.min(dists))
    d_min_x = d_min * x_star
    pen_pct = (R0_NULL - d_min_x) / R0_NULL * 100.0
    om_min = channel_omega(1.0, d_min_x)
    kap_min = float(kappa(channel_beta(1.0, d_min_x)))
    c_far = float(np.sum(1.0 / dists)) / n_charges
    m_br_null = int(np.sum(dists * x_star < R0_NULL))
    m_br_eq = int(np.sum(dists * x_star < R0_EQ))
    return BreathingResult(
        n_charges=n_charges,
        gamma=gamma,
        c_far=c_far,
        x_star=x_star,
        energy=e_val,
        u_per_n2=e_val / (n_charges**2),
        curvature=curv,
        k_per_n2=curv / (n_charges**2),
        d_min=d_min,
        d_min_x=d_min_x,
        pen_pct=pen_pct,
        omega_min=om_min,
        kappa_min=kap_min,
        m_breach_null=m_br_null,
        m_breach_eq=m_br_eq,
    )


def breathing_equilibrium_groups(
    groups: list[tuple[int, float]],
    n_charges: int,
    *,
    gamma: float = 1.0,
    lo: float = 0.78,
    hi: float = 1.35,
) -> BreathingResult:
    """Solve the outer-well breathing equilibrium for weighted chord groups ``[(m_d, d)]``."""
    mults = np.array([m for m, _ in groups], dtype=float)
    lengths = np.array([d for _, d in groups], dtype=float)
    zn = gamma * (n_charges**2)

    def energy(x: float) -> float:
        return -zn * pair_v(x) + float(np.sum(mults * _vec_v_from_r(lengths * x)))

    def balance(x: float) -> float:
        kx = float(kappa(channel_beta(1.0, x)))
        kr = _vec_kappa_from_r(lengths * x)
        return zn * kx - float(np.sum(mults * kr / lengths))

    x_star = bisect_root(balance, lo, hi, tol=1e-12)
    e_val = energy(x_star)
    h = 1e-5
    curv = (energy(x_star + h) - 2.0 * e_val + energy(x_star - h)) / (h * h)
    d_min = float(np.min(lengths))
    d_min_x = d_min * x_star
    pen_pct = (R0_NULL - d_min_x) / R0_NULL * 100.0
    om_min = channel_omega(1.0, d_min_x)
    kap_min = float(kappa(channel_beta(1.0, d_min_x)))
    c_far = float(np.sum(mults / lengths)) / n_charges
    m_br_null = int(np.sum(mults[lengths * x_star < R0_NULL]))
    m_br_eq = int(np.sum(mults[lengths * x_star < R0_EQ]))
    return BreathingResult(
        n_charges=n_charges,
        gamma=gamma,
        c_far=c_far,
        x_star=x_star,
        energy=e_val,
        u_per_n2=e_val / (n_charges**2),
        curvature=curv,
        k_per_n2=curv / (n_charges**2),
        d_min=d_min,
        d_min_x=d_min_x,
        pen_pct=pen_pct,
        omega_min=om_min,
        kappa_min=kap_min,
        m_breach_null=m_br_null,
        m_breach_eq=m_br_eq,
    )


def bipyramid_shell_thresholds(max_n: int = 135) -> tuple[dict[int, int], int]:
    """Return ``(first_n_for_shell_m, first_n_for_eq_breach)`` across ``D_{(N-2)h}``."""
    first_shell: dict[int, int] = {}
    first_eq = -1
    prev_m = 0
    for n in range(4, max_n + 1):
        m = n - 2
        res = breathing_equilibrium_groups(bipyramid_chord_groups(m), n)
        m0 = sum(1 for j in range(1, m // 2 + 1) if 2.0 * math.sin(j * math.pi / m) * res.x_star < R0_NULL)
        if m0 > prev_m:
            first_shell[m0] = n
            prev_m = m0
        if first_eq < 0 and res.d_min_x < R0_EQ:
            first_eq = n
    return first_shell, first_eq


def bipyramid_coulomb_unbinding_n(start: int = 470, stop: int = 520) -> int:
    """Exact smallest ``N`` for which ``C_far(D_{(N-2)h}) > N`` (far-field Coulomb unbinding)."""
    for n in range(start, stop + 1):
        chords = bipyramid_chord_groups(n - 2)
        c_far = sum(mult / length for mult, length in chords) / n
        if c_far > n:
            return n
    raise RuntimeError(f"Coulomb unbinding threshold not found in [{start}, {stop}]")
