"""4-component Dirac--Hartree--Fock (DHF) + Fokker Direct-Action Breit + Exact 2-Component (X2C) atomic solver.

Common relativistic electronic-structure foundation for Double Spacetime Theory (DST).

Hamiltonian (in atomic units ``ħ = m_e = e = 1``, ``c = 1/α`` from CODATA 2018):

    H_DCB = Σ_i [ c (α_i · p_i) + (β_i - 1) c² + V_nuc(r_i) ]
          + Σ_{i<j} [ V_ee(r_ij) + H_B(i, j) ]

where:
  * ``V_nuc(r)`` is the point Coulomb potential ``-Z/r``, a finite Gaussian nucleus,
    or DST's bounded signed-Coulomb potential ``-(Z/(4 ℓ_E))(1 - cos⁴ β_E(r))``
    with ``sinh²(β_E/√2) = ℓ_E / r`` (default ``ℓ_E = ℓ_Q = √α ℓ_P``).
  * ``H_B(i, j) = -[(α_i · α_j) + (α_i · n_ij)(α_j · n_ij)] / (2 r_ij)`` is the
    quasistatic Breit operator derived from the time-symmetric Fokker direct-action
    kernel contracted with the conserved Dirac spatial current
    (``DoubleSpacetimeTheory/Electromagnetism/Breit.lean``), split explicitly into
    Gaunt ``-(α_i · α_j)/r_ij`` and Fokker retardation/gauge
    ``+[(α_i · α_j) - (α_i · n_ij)(α_j · n_ij)] / (2 r_ij)``.

Numerical representation:
  * Even-tempered Gaussian (ETG) radial spinors with exact Restricted Kinetic Balance
    (RKB): ``Q_μ(r) = (d/dr + κ/r) P_μ(r)``.
  * Composite 8-point Gauss--Legendre quadrature on an exponential radial grid
    with exact spectral intra-panel lower/upper integration matrices for ``O(N_g)``
    Slater ``I_low^k`` and ``I_high^k`` integrals (used for Coulomb, Gaunt, and Gauge).
  * Exact 2-component (X2C) unitary block-diagonalization ``U† H U = diag(h_+, h_-)``
    for both the one-electron Dirac Hamiltonian and the converged 4c Fock operator.
"""

from __future__ import annotations

import math
from dataclasses import dataclass, field
from functools import lru_cache
from typing import Literal

import numpy as np

from calc.constants import load_codata
from calc.core import channel_potential
from calc.numerics import leggauss_cached

NuclearModel = Literal["point", "dst", "gaussian"]
BreitMode = Literal["none", "perturbative", "scf", "gaunt_perturbative", "gaunt_scf"]


# ---------------------------------------------------------------------------
# Relativistic quantum numbers and exact Wigner 3j / Grant angular factors
# ---------------------------------------------------------------------------

def kappa_to_lj(kappa: int) -> tuple[int, float, int]:
    """Return ``(l, j, l_bar)`` for Dirac relativistic quantum number ``κ ≠ 0``."""
    if kappa == 0:
        raise ValueError("Dirac quantum number kappa cannot be 0")
    j = abs(kappa) - 0.5
    if kappa > 0:
        return kappa, j, kappa - 1
    return -kappa - 1, j, -kappa


def subshell_capacity(kappa: int) -> int:
    """Subshell degeneracy ``g_κ = 2j + 1 = 2|κ|``."""
    if kappa == 0:
        raise ValueError("kappa cannot be 0")
    return 2 * abs(kappa)


def subshell_label(n: int, kappa: int) -> str:
    """Human-readable label like ``'1s1/2'``, ``'2p1/2'``, ``'2p3/2'``."""
    letters = "spdfghik"
    l, j, _ = kappa_to_lj(kappa)
    l_char = letters[l] if l < len(letters) else f"l{l}"
    two_j = int(round(2 * j))
    return f"{n}{l_char}{two_j}/2"


@lru_cache(maxsize=4096)
def wigner_3j_half_zero(two_ja: int, k: int, two_jb: int) -> float:
    """Exact Wigner 3j symbol ``(j_a, k, j_b; 1/2, 0, -1/2)`` via Racah's formula.

    ``two_ja = 2 j_a`` and ``two_jb = 2 j_b`` are positive odd integers; ``k >= 0``
    is an integer.
    """
    if two_ja <= 0 or two_jb <= 0 or two_ja % 2 == 0 or two_jb % 2 == 0 or k < 0:
        return 0.0
    two_k = 2 * k
    if two_k < abs(two_ja - two_jb) or two_k > two_ja + two_jb:
        return 0.0
    # All arguments in Racah's formula are integers because j_a + j_b + k is integer
    # and m1 = 1/2, m2 = 0, m3 = -1/2 match half-integer j_a, j_b.
    ja_p_jb_m_k = (two_ja + two_jb - two_k) // 2
    ja_m_jb_p_k = (two_ja - two_jb + two_k) // 2
    jb_m_ja_p_k = (two_jb - two_ja + two_k) // 2
    j_sum = (two_ja + two_jb + two_k) // 2

    tri = (
        math.factorial(ja_p_jb_m_k)
        * math.factorial(ja_m_jb_p_k)
        * math.factorial(jb_m_ja_p_k)
        / math.factorial(j_sum + 1)
    )
    ja_p_half = (two_ja + 1) // 2
    ja_m_half = (two_ja - 1) // 2
    jb_p_half = (two_jb + 1) // 2
    jb_m_half = (two_jb - 1) // 2

    pref = math.sqrt(
        tri
        * math.factorial(ja_p_half)
        * math.factorial(ja_m_half)
        * math.factorial(k)
        * math.factorial(k)
        * math.factorial(jb_m_half)
        * math.factorial(jb_p_half)
    )
    # Sum over integer t
    t_min = max(0, (two_jb - two_k - 1) // 2, (two_ja - two_k - 1) // 2)
    t_max = min(ja_p_jb_m_k, ja_m_half, jb_m_half)
    total = 0.0
    for t in range(t_min, t_max + 1):
        denom = (
            math.factorial(t)
            * math.factorial(ja_p_jb_m_k - t)
            * math.factorial(ja_m_half - t)
            * math.factorial(jb_m_half - t)
            * math.factorial((two_k - two_jb + 1) // 2 + t)
            * math.factorial((two_k - two_ja + 1) // 2 + t)
        )
        total += ((-1) ** t) / denom
    phase = (-1) ** ((two_ja - two_jb - 1) // 2)  # (-1)^(j_a - j_b - m_3) -> m_3=-1/2
    # Note: overall sign doesn't matter for squared Grant coefficients, but keep exact Condon-Shortley phase:
    # (-1)^{j1 - j2 - m3} with j1=ja, j2=k, j3=jb, m3=-1/2 -> (two_ja - two_k + 1)//2
    phase = (-1) ** ((two_ja - two_k + 1) // 2)
    return phase * pref * total


@lru_cache(maxsize=4096)
def grant_c_sq(ka: int, kb: int, k: int) -> float:
    """Grant's squared angular factor ``C^k(κ_a, κ_b) = (j_a k j_b; 1/2 0 -1/2)²``
    with parity rule ``(l_a + l_b + k)`` even.
    """
    la, _, _ = kappa_to_lj(ka)
    lb, _, _ = kappa_to_lj(kb)
    if (la + lb + k) % 2 != 0:
        return 0.0
    two_ja = 2 * abs(ka) - 1
    two_jb = 2 * abs(kb) - 1
    if 2 * k < abs(two_ja - two_jb) or 2 * k > two_ja + two_jb:
        return 0.0
    val = wigner_3j_half_zero(two_ja, k, two_jb)
    return val * val


# ---------------------------------------------------------------------------
# Composite Gauss--Legendre exponential radial grid & O(N_g) Slater operators
# ---------------------------------------------------------------------------

@lru_cache(maxsize=16)
def _panel_integration_matrices(order: int) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Return ``(nodes, weights, L_mat, U_mat)`` on ``[-1, 1]`` for Gauss--Legendre order ``p``.

    For a smooth function ``f`` sampled at the GL nodes ``x_0 < ... < x_{p-1}``:
      * ``(L_mat @ f)[i] ≈ ∫_{-1}^{x_i} f(x) dx``
      * ``(U_mat @ f)[i] ≈ ∫_{x_i}^{+1} f(x) dx``
    exact for all polynomials of degree ``<= p - 1``.
    """
    nodes, weights = leggauss_cached(order)
    # Build Legendre-basis interpolation: V_{ij} = P_j(nodes[i])
    V = np.polynomial.legendre.legvander(nodes, order - 1)  # (p, p)
    V_inv = np.linalg.inv(V)
    # Exact antiderivative of P_j(x) from -1 to x:
    # ∫_{-1}^x P_0(s) ds = x + 1
    # ∫_{-1}^x P_j(s) ds = (P_{j+1}(x) - P_{j-1}(x)) / (2j + 1)  for j >= 1
    V_ext = np.polynomial.legendre.legvander(nodes, order)  # (p, p+1)
    A_low = np.zeros((order, order), dtype=float)
    A_low[:, 0] = nodes + 1.0
    for j in range(1, order):
        A_low[:, j] = (V_ext[:, j + 1] - V_ext[:, j - 1]) / (2.0 * j + 1.0)
    L_mat = A_low @ V_inv

    # Total integral of P_j on [-1, 1] is 2 if j == 0 else 0
    A_tot = np.zeros((order, order), dtype=float)
    A_tot[:, 0] = 2.0
    U_mat = (A_tot - A_low) @ V_inv
    return nodes, weights, L_mat, U_mat


@dataclass
class RadialGrid:
    """Composite Gauss--Legendre exponential radial grid ``r(t) = r0 * (exp(alpha * t) - 1)``."""

    n_panels: int
    order: int
    r0: float
    r_max: float
    r: np.ndarray
    w: np.ndarray
    t_edges: np.ndarray
    panel_w: np.ndarray
    L_mat_T: np.ndarray
    U_mat_T: np.ndarray
    jac_half_dt: np.ndarray  # shape (n_panels, order): (dr/dt) * (dt/2)
    _r_pow_cache: dict[int, tuple[np.ndarray, np.ndarray]] = field(default_factory=dict)
    _lower_weight_cache: dict[int, tuple[np.ndarray, np.ndarray]] = field(default_factory=dict)
    _l_op: np.ndarray | None = field(default=None, repr=False)
    _nz_idx: np.ndarray | None = field(default=None, repr=False)
    _nz_idx_T: np.ndarray | None = field(default=None, repr=False)
    _k_low_nz_cache: dict[int, np.ndarray] = field(default_factory=dict, repr=False)
    _k_sub_cache: dict[tuple[int, ...], np.ndarray] = field(default_factory=dict, repr=False)

    @classmethod
    def create(
        cls,
        r_max: float = 60.0,
        r0: float = 1e-7,
        n_panels: int = 44,
        order: int = 8,
    ) -> RadialGrid:
        return _cached_radial_grid(float(r_max), float(r0), int(n_panels), int(order))

    def cum_lower(self, f: np.ndarray) -> np.ndarray:
        """Compute ``F(r_i) = ∫_0^{r_i} f(r') dr'`` for 1D ``(N_g,)`` or 2D ``(B, N_g)``."""
        is_1d = f.ndim == 1
        arr = f[None, :] if is_1d else f
        B = arr.shape[0]
        M, p = self.n_panels, self.order
        gm = (arr.reshape(B, M, p) * self.jac_half_dt[None, :, :]).reshape(B * M, p)
        totals = (gm @ self.panel_w).reshape(B, M)
        prefix = np.cumsum(totals, axis=1)
        prefix -= totals
        intra = (gm @ self.L_mat_T).reshape(B, M, p)
        intra += prefix[:, :, None]
        out = intra.reshape(B, M * p)
        return out[0] if is_1d else out

    def cum_upper(self, f: np.ndarray) -> np.ndarray:
        """Compute ``G(r_i) = ∫_{r_i}^{∞} f(r') dr'`` for 1D ``(N_g,)`` or 2D ``(B, N_g)``."""
        is_1d = f.ndim == 1
        arr = f[None, :] if is_1d else f
        B = arr.shape[0]
        M, p = self.n_panels, self.order
        gm = (arr.reshape(B, M, p) * self.jac_half_dt[None, :, :]).reshape(B * M, p)
        totals = (gm @ self.panel_w).reshape(B, M)
        suffix = np.cumsum(totals[:, ::-1], axis=1)[:, ::-1]
        suffix -= totals
        intra = (gm @ self.U_mat_T).reshape(B, M, p)
        intra += suffix[:, :, None]
        out = intra.reshape(B, M * p)
        return out[0] if is_1d else out

    def _r_pows(self, k: int) -> tuple[np.ndarray, np.ndarray]:
        pair = self._r_pow_cache.get(k)
        if pair is None:
            rk = self.r ** k
            inv_rkp1 = 1.0 / (rk * self.r)
            pair = (rk, inv_rkp1)
            self._r_pow_cache[k] = pair
        return pair

    def slater_low_high(self, f: np.ndarray, k: int) -> tuple[np.ndarray, np.ndarray]:
        """Return ``(I_low^k[f], I_high^k[f])`` where:

          * ``I_low^k[f](r)  = (1 / r^{k+1}) ∫_0^r (r')^k f(r') dr'``
          * ``I_high^k[f](r) = r^k ∫_r^∞ f(r') / (r')^{k+1} dr'``

        so ``I_low^k[f](r) + I_high^k[f](r) = ∫_0^∞ (r_<^k / r_>^{k+1}) f(r') dr'``.
        """
        rk, inv_rkp1 = self._r_pows(k)
        low = self.cum_lower(f * rk) * inv_rkp1
        high = rk * self.cum_upper(f * inv_rkp1)
        return low, high

    def slater_potential(self, f: np.ndarray, k: int) -> np.ndarray:
        """Return ``V^k[f](r) = ∫_0^∞ (r_<^k / r_>^{k+1}) f(r') dr'``."""
        low, high = self.slater_low_high(f, k)
        return low + high

    def slater_lower_matrix(self, rows: np.ndarray, k: int) -> np.ndarray:
        """Return ``A_k[i, j] = ∫ w(r) rows[i, r] I_low^k[rows[j]](r) dr`` in ``O(B N_g + B² N_g)``.

        By exact panel-quadrature symmetry ``(W L = (W U)^T)``, the full symmetric Slater
        matrix ``(rows * w) @ V^k[rows].T`` equals ``A_k + A_k.T`` to machine precision.
        """
        pair = self._lower_weight_cache.get(k)
        if pair is None:
            rk, inv_rkp1 = self._r_pows(k)
            rk_jac = np.ascontiguousarray(
                (rk.reshape(self.n_panels, self.order) * self.jac_half_dt).ravel()
            )
            w_inv = np.ascontiguousarray(self.w * inv_rkp1)
            pair = (rk_jac, w_inv)
            self._lower_weight_cache[k] = pair
        rk_jac, w_inv = pair
        B = rows.shape[0]
        M, p = self.n_panels, self.order
        gm = (rows * rk_jac).reshape(B * M, p)
        intra = (gm @ self.L_mat_T).reshape(B, M, p)
        totals = (gm @ self.panel_w).reshape(B, M)
        prefix = np.cumsum(totals, axis=1)
        prefix -= totals
        intra += prefix[:, :, None]
        return (rows * w_inv) @ intra.reshape(B, M * p).T

    def lower_kernel_nz(self, k_max: int) -> tuple[np.ndarray, np.ndarray]:
        """Return ``(nz_idx, K_low_nz)`` for block-lower compressed Slater kernels ``0..k_max``."""
        if self._l_op is None or self._nz_idx is None:
            n_g = len(self.r)
            l_op = np.ascontiguousarray(self.cum_lower(np.eye(n_g, dtype=float)).T)
            nz_idx = np.flatnonzero(l_op != 0.0)
            r_nz, c_nz = np.divmod(nz_idx, n_g)
            nz_idx_T = np.ascontiguousarray(c_nz * n_g + r_nz)
            nz_idx.setflags(write=False)
            nz_idx_T.setflags(write=False)
            self._l_op = l_op
            self._nz_idx = nz_idx
            self._nz_idx_T = nz_idx_T
        nz_idx = self._nz_idx
        l_op = self._l_op
        for k in range(k_max + 1):
            if k not in self._k_low_nz_cache:
                rk, inv_rkp1 = self._r_pows(k)
                kl = ((self.w * inv_rkp1)[:, None] * l_op) * rk[None, :]
                arr = np.ascontiguousarray(kl.ravel()[nz_idx])
                arr.setflags(write=False)
                self._k_low_nz_cache[k] = arr
        k_stack = np.stack([self._k_low_nz_cache[k] for k in range(k_max + 1)], axis=0)
        return nz_idx, k_stack

    def lower_kernel_sub(self, ks: tuple[int, ...]) -> np.ndarray:
        """Return cached contiguous ``K_low_nz[ks]`` without per-iteration fancy-index copying."""
        arr = self._k_sub_cache.get(ks)
        if arr is None:
            k_max = max(ks)
            if self._nz_idx is None or k_max not in self._k_low_nz_cache:
                self.lower_kernel_nz(k_max)
            arr = np.ascontiguousarray(np.stack([self._k_low_nz_cache[k] for k in ks], axis=0))
            arr.setflags(write=False)
            self._k_sub_cache[ks] = arr
        return arr


@lru_cache(maxsize=32)
def _cached_radial_grid(r_max: float, r0: float, n_panels: int, order: int) -> RadialGrid:
    nodes, weights, L_mat, U_mat = _panel_integration_matrices(order)
    alpha = math.log(1.0 + r_max / r0)
    t_edges = np.linspace(0.0, 1.0, n_panels + 1)
    mids = 0.5 * (t_edges[:-1] + t_edges[1:])
    halfs = 0.5 * (t_edges[1:] - t_edges[:-1])
    t_pts = mids[:, None] + halfs[:, None] * nodes[None, :]
    exp_at = np.exp(alpha * t_pts)
    r_pts = r0 * (exp_at - 1.0)
    dr_dt = r0 * alpha * exp_at
    jac_half_dt = dr_dt * halfs[:, None]
    r = np.ascontiguousarray(r_pts.ravel())
    w = np.ascontiguousarray((jac_half_dt * weights[None, :]).ravel())
    panel_w = weights.copy()
    l_mat_t = np.ascontiguousarray(L_mat.T)
    u_mat_t = np.ascontiguousarray(U_mat.T)
    jac_c = np.ascontiguousarray(jac_half_dt)
    for arr in (r, w, t_edges, panel_w, l_mat_t, u_mat_t, jac_c):
        arr.setflags(write=False)
    return RadialGrid(
        n_panels=n_panels,
        order=order,
        r0=r0,
        r_max=r_max,
        r=r,
        w=w,
        t_edges=t_edges,
        panel_w=panel_w,
        L_mat_T=l_mat_t,
        U_mat_T=u_mat_t,
        jac_half_dt=jac_c,
    )


# ---------------------------------------------------------------------------
# Nuclear potential models (point Coulomb, finite Gaussian, DST signed-Coulomb)
# ---------------------------------------------------------------------------

def nuclear_potential(
    r: np.ndarray,
    z: int,
    model: NuclearModel = "point",
    *,
    ell_e_a0: float | None = None,
    rms_radius_fm: float | None = None,
) -> np.ndarray:
    """Evaluate central nuclear potential ``V_nuc(r)`` in Hartrees (``r`` in ``a_0``).

    Models:
      * ``"point"``: ``-Z / r``
      * ``"dst"``: DST bounded signed-Coulomb potential
        ``V_E(r) = -(Z / (4 ℓ_E)) (1 - cos⁴ β_E(r))``, ``sinh²(β_E/√2) = ℓ_E / r``.
        Defaults to ``ℓ_E = ℓ_Q = √α ℓ_P`` (``λ_Q ≈ 2.609e-26 a_0``).
        Uses the exact analytic series ``-Z/r (1 - 2u + (14/5)u² - (113/35)u³)``
        when ``u = ℓ_E / r < 1e-6`` to avoid catastrophic cancellation in ``1 - cos⁴ β``.
      * ``"gaussian"``: Visscher--Dyall (1997) Gaussian nuclear charge distribution
        ``V_G(r) = -(Z / r) erf(√ξ r)`` with ``ξ = 3 / (2 R_rms²)``.
    """
    if model == "point":
        return -float(z) / r
    if model == "dst":
        if ell_e_a0 is None:
            ell_e_a0 = load_codata().lambda_q
        u = ell_e_a0 / r
        out = np.empty_like(r, dtype=float)
        small = u < 1e-6
        if np.any(small):
            us = u[small]
            # Exact DST weak-field series (papers/dst-electron-shell.tex Eq. 125)
            out[small] = -(float(z) / r[small]) * (
                1.0 - 2.0 * us + (14.0 / 5.0) * us**2 - (113.0 / 35.0) * us**3
            )
        if np.any(~small):
            ub = u[~small]
            beta_b = math.sqrt(2.0) * np.arcsinh(np.sqrt(ub))
            cos_b = np.cos(beta_b)
            out[~small] = -(float(z) / (4.0 * ell_e_a0)) * (1.0 - cos_b**4)
        return out
    if model == "gaussian":
        cd = load_codata()
        if rms_radius_fm is None:
            # Empirical nuclear RMS radius formula (Visscher & Dyall 1997):
            # R_rms = (0.836 A^{1/3} + 0.570) fm with approximate mass number A
            a_mass = 1.0 if z == 1 else (2.0 * z + 0.015 * z ** (5.0 / 3.0))
            rms_radius_fm = 0.836 * (a_mass ** (1.0 / 3.0)) + 0.570
        r_rms_a0 = (rms_radius_fm * 1e-15) / cd.a0
        eta = 1.5 / (r_rms_a0**2)
        sqrt_eta_r = np.sqrt(eta) * r
        erf_vals = np.fromiter(
            (math.erf(float(x)) for x in sqrt_eta_r), dtype=float, count=len(sqrt_eta_r)
        )
        return -float(z) * erf_vals / r
    raise ValueError(f"Unknown nuclear model: {model}")


# ---------------------------------------------------------------------------
# Restricted Kinetic Balance (RKB) even-tempered Gaussian radial basis
# ---------------------------------------------------------------------------

@dataclass
class KappaBlockBasis:
    """RKB radial basis and canonical orthonormalization for one Dirac ``κ``-symmetry."""

    kappa: int
    l: int
    j: float
    l_bar: int
    exponents: np.ndarray
    # Raw normalized basis functions evaluated on the grid: shape (n_raw, N_g)
    P_raw: np.ndarray
    Q_raw: np.ndarray
    # Canonical orthonormal basis functions on the grid: shape (n_L, N_g) and (n_S, N_g)
    P_orth: np.ndarray
    Q_orth: np.ndarray
    # Orthogonalization transforms X_L (n_raw, n_L) and X_S (n_raw, n_S)
    X_L: np.ndarray
    X_S: np.ndarray
    # One-electron Dirac Hamiltonian in orthonormal (L, S) basis: shape (n_L + n_S, n_L + n_S)
    H1: np.ndarray

    @property
    def n_L(self) -> int:
        return self.P_orth.shape[0]

    @property
    def n_S(self) -> int:
        return self.Q_orth.shape[0]


def _canonical_ortho(S: np.ndarray, tol: float = 1e-11) -> np.ndarray:
    """Return ``X`` such that ``X.T @ S @ X = I`` dropping eigenvalues ``<= tol``."""
    evals, evecs = np.linalg.eigh(S)
    keep = evals > tol * max(1.0, float(np.max(evals)))
    return evecs[:, keep] / np.sqrt(evals[keep])[None, :]


def build_kappa_basis(
    kappa: int,
    grid: RadialGrid,
    v_nuc: np.ndarray,
    c_light: float,
    exponents: np.ndarray,
    ortho_tol: float = 1e-11,
) -> KappaBlockBasis:
    """Build an exact RKB even-tempered Gaussian basis and 1e Dirac matrix for ``κ``."""
    l, j, l_bar = kappa_to_lj(kappa)
    r = grid.r
    w = grid.w
    n_raw = len(exponents)

    # Large component: g_mu(r) = N_mu * r^{l+1} * exp(-zeta_mu * r^2)
    # Kinetic balance: q_mu(r) = (d/dr + kappa/r) g_mu(r)
    #   = N_mu * [ (l + 1 + kappa) r^l - 2 zeta_mu r^{l+2} ] exp(-zeta_mu * r^2)
    # Note: for kappa < 0, l + 1 + kappa = 0 identically (single Gaussian).
    #       for kappa > 0, l + 1 + kappa = 2*kappa + 1 = 2*l + 1.
    exps = np.asarray(exponents, dtype=float)
    r2 = r * r
    log_r = np.log(r)
    log_norm_sq = math.lgamma(l + 1.5) - math.log(2.0) - (l + 1.5) * np.log(2.0 * exps)
    log_N = -0.5 * log_norm_sq[:, None]
    log_env = -exps[:, None] * r2[None, :]

    P_raw = np.exp(np.clip(log_N + (l + 1) * log_r[None, :] + log_env, -700.0, 700.0))
    Pi_P_raw = (-2.0 * exps[:, None]) * np.exp(
        np.clip(log_N + (l + 2) * log_r[None, :] + log_env, -700.0, 700.0)
    )
    coef_inner = l + 1 + kappa
    if coef_inner != 0:
        Pi_P_raw += coef_inner * np.exp(
            np.clip(log_N + l * log_r[None, :] + log_env, -700.0, 700.0)
        )
    # Normalize Q_raw individually for conditioning (kinetic balance subspace is preserved).
    q_norms = np.sqrt((Pi_P_raw * Pi_P_raw) @ w)
    Q_raw = Pi_P_raw / q_norms[:, None]

    S_LL = (P_raw * w[None, :]) @ P_raw.T
    S_SS = (Q_raw * w[None, :]) @ Q_raw.T
    X_L = _canonical_ortho(S_LL, tol=ortho_tol)
    X_S = _canonical_ortho(S_SS, tol=ortho_tol)

    P_orth = X_L.T @ P_raw  # (n_L, N_g)
    Q_orth = X_S.T @ Q_raw  # (n_S, N_g)

    # Since Pi_P_raw[b] = q_norms[b] * Q_raw[b], <Q_raw[a] | Pi | P_raw[b]> = S_SS[a, b] * q_norms[b].
    Pi_SL_raw = S_SS * q_norms[None, :]
    Pi_SL = X_S.T @ Pi_SL_raw @ X_L                # (n_S, n_L)

    V_LL = (P_orth * (w * v_nuc)[None, :]) @ P_orth.T
    V_SS = (Q_orth * (w * v_nuc)[None, :]) @ Q_orth.T

    n_L, n_S = P_orth.shape[0], Q_orth.shape[0]
    H1 = np.zeros((n_L + n_S, n_L + n_S), dtype=float)
    H1[:n_L, :n_L] = V_LL
    H1[:n_L, n_L:] = c_light * Pi_SL.T
    H1[n_L:, :n_L] = c_light * Pi_SL
    H1[n_L:, n_L:] = V_SS - 2.0 * (c_light**2) * np.eye(n_S)
    H1 = 0.5 * (H1 + H1.T)

    return KappaBlockBasis(
        kappa=kappa,
        l=l,
        j=j,
        l_bar=l_bar,
        exponents=exponents.copy(),
        P_raw=P_raw,
        Q_raw=Q_raw,
        P_orth=P_orth,
        Q_orth=Q_orth,
        X_L=X_L,
        X_S=X_S,
        H1=H1,
    )


def default_exponents(z: int, l: int, n_basis: int = 34) -> np.ndarray:
    """Even-tempered Gaussian exponents spanning diffuse valence to relativistic core cusp."""
    if z <= 2 and l <= 1:
        z_eff_min = 0.004
    elif l <= 1:
        z_eff_min = 0.012
    else:
        z_eff_min = 0.025
    z_max = max(5e7, 2e6 * (z**2))
    ratio = (z_max / z_eff_min) ** (1.0 / (n_basis - 1))
    return z_eff_min * (ratio ** np.arange(n_basis))


def dirac_point_energy(z: int, n: int, kappa: int, c_light: float | None = None) -> float:
    """Exact Sommerfeld--Dirac bound-state energy (shifted by ``-c²``) in Hartrees."""
    if c_light is None:
        c_light = load_codata().alpha_inv
    k = abs(kappa)
    za = z / c_light
    if za >= k:
        raise ValueError(f"Supercritical Z/c = {za} >= |kappa| = {k}")
    gamma = math.sqrt(k * k - za * za)
    n_r = n - k
    if n_r < 0:
        raise ValueError(f"Invalid principal quantum number n={n} for |kappa|={k}")
    return (c_light**2) * (1.0 / math.sqrt(1.0 + (za / (n_r + gamma)) ** 2) - 1.0)


# ---------------------------------------------------------------------------
# Exact 2-Component (X2C) unitary block-diagonalization
# ---------------------------------------------------------------------------

@dataclass
class X2CResult:
    """Result of exact 2-component (X2C) unitary block-diagonalization of a 4c matrix."""

    X: np.ndarray            # Coupling matrix C_S^+ (C_L^+)^{-1}, shape (n_S, n_L)
    R: np.ndarray            # Renormalization (I + X^T X)^{-1/2}, shape (n_L, n_L)
    R_tilde: np.ndarray      # Renormalization (I + X X^T)^{-1/2}, shape (n_S, n_S)
    U: np.ndarray            # Exact unitary block decoupling matrix, shape (n_L+n_S, n_L+n_S)
    h_plus: np.ndarray       # Exact positive-energy 2c Hamiltonian, shape (n_L, n_L)
    h_minus: np.ndarray      # Exact negative-energy 2c Hamiltonian, shape (n_S, n_S)
    evals_4c: np.ndarray     # Positive-energy eigenvalues from 4c matrix
    evals_x2c: np.ndarray    # Eigenvalues from h_plus
    decoupling_residual: float
    unitarity_error: float
    offdiag_block_norm: float
    max_eigenvalue_diff: float


def _sym_inv_sqrt(M: np.ndarray) -> np.ndarray:
    """Symmetric inverse square root ``M^{-1/2}`` for SPD matrix ``M``."""
    evals, evecs = np.linalg.eigh(0.5 * (M + M.T))
    return (evecs * (1.0 / np.sqrt(evals))[None, :]) @ evecs.T


def x2c_decouple(H_4c: np.ndarray, n_L: int, c_light: float) -> X2CResult:
    """Exact algebraic 2-component (X2C) unitary block-diagonalization of ``H_4c``.

    Constructs:
      * ``X = C_S^+ (C_L^+)^{-1}`` solving ``H_SL + H_SS X - X H_LL - X H_LS X = 0``
      * ``R = (I + X^T X)^{-1/2}``, ``R_tilde = (I + X X^T)^{-1/2}``
      * ``U = [[R, -X^T R_tilde], [X R, R_tilde]]`` (exact orthogonal/unitary)
      * ``h_+ = R (H_LL + H_LS X + X^T H_SL + X^T H_SS X) R``

    Reproduces all positive-energy eigenvalues of ``H_4c`` to machine precision.
    """
    n_tot = H_4c.shape[0]
    n_S = n_tot - n_L
    H_LL = H_4c[:n_L, :n_L]
    H_LS = H_4c[:n_L, n_L:]
    H_SL = H_4c[n_L:, :n_L]
    H_SS = H_4c[n_L:, n_L:]

    evals, evecs = np.linalg.eigh(0.5 * (H_4c + H_4c.T))
    # Positive-energy states sit above -c^2 (upper n_L eigenvalues)
    pos_idx = np.arange(n_S, n_tot)
    evals_pos = evals[pos_idx]
    C_L = evecs[:n_L, pos_idx]   # (n_L, n_L)
    C_S = evecs[n_L:, pos_idx]   # (n_S, n_L)

    # Coupling matrix X = C_S (C_L)^{-1}
    X = np.linalg.solve(C_L.T, C_S.T).T  # (n_S, n_L)

    # Verify Riccati decoupling equation: H_SL + H_SS X - X H_LL - X H_LS X = 0
    riccati = H_SL + H_SS @ X - X @ H_LL - X @ H_LS @ X
    decoupling_residual = float(np.linalg.norm(riccati))

    R = _sym_inv_sqrt(np.eye(n_L) + X.T @ X)
    R_tilde = _sym_inv_sqrt(np.eye(n_S) + X @ X.T)

    U = np.zeros((n_tot, n_tot), dtype=float)
    U[:n_L, :n_L] = R
    U[:n_L, n_L:] = -X.T @ R_tilde
    U[n_L:, :n_L] = X @ R
    U[n_L:, n_L:] = R_tilde

    unitarity_error = float(np.linalg.norm(U.T @ U - np.eye(n_tot)))
    H_bd = U.T @ H_4c @ U
    offdiag_block_norm = float(np.linalg.norm(H_bd[:n_L, n_L:]))

    h_plus = R @ (H_LL + H_LS @ X + X.T @ H_SL + X.T @ H_SS @ X) @ R
    h_plus = 0.5 * (h_plus + h_plus.T)
    h_minus = 0.5 * (H_bd[n_L:, n_L:] + H_bd[n_L:, n_L:].T)

    evals_x2c = np.linalg.eigvalsh(h_plus)
    max_eigenvalue_diff = float(np.max(np.abs(evals_x2c - evals_pos)))

    return X2CResult(
        X=X,
        R=R,
        R_tilde=R_tilde,
        U=U,
        h_plus=h_plus,
        h_minus=h_minus,
        evals_4c=evals_pos,
        evals_x2c=evals_x2c,
        decoupling_residual=decoupling_residual,
        unitarity_error=unitarity_error,
        offdiag_block_norm=offdiag_block_norm,
        max_eigenvalue_diff=max_eigenvalue_diff,
    )


# ---------------------------------------------------------------------------
# Subshell configuration and relativistic orbitals
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class SubshellSpec:
    """One occupied relativistic subshell ``(n, κ, q)``."""

    n: int
    kappa: int
    occ: float  # Number of electrons in [0, 2|κ|]

    @property
    def l(self) -> int:
        return kappa_to_lj(self.kappa)[0]

    @property
    def j(self) -> float:
        return kappa_to_lj(self.kappa)[1]

    @property
    def capacity(self) -> int:
        return subshell_capacity(self.kappa)

    @property
    def rad_index(self) -> int:
        """0-based index within the ``κ``-symmetry (``n - l - 1``)."""
        return self.n - self.l - 1

    @property
    def label(self) -> str:
        return subshell_label(self.n, self.kappa)


@dataclass
class DiracOrbital:
    """Converged 4-component radial spinor ``(P(r), Q(r))`` and orbital properties."""

    spec: SubshellSpec
    energy: float
    coeff: np.ndarray     # Eigenvector in orthonormal (L, S) basis
    P: np.ndarray         # Large component on radial grid
    Q: np.ndarray         # Small component on radial grid
    r_mean: float
    r2_mean: float
    inv_r_mean: float
    small_norm_sq: float


# Standard Aufbau filling order of relativistic subshells
_AUFBAU_ORDER: tuple[tuple[int, int], ...] = (
    (1, -1),              # 1s1/2  (2)
    (2, -1),              # 2s1/2  (4)
    (2, +1), (2, -2),     # 2p1/2, 2p3/2 (10)
    (3, -1),              # 3s1/2  (12)
    (3, +1), (3, -2),     # 3p1/2, 3p3/2 (18)
    (4, -1),              # 4s1/2  (20)
    (3, +2), (3, -3),     # 3d3/2, 3d5/2 (30)
    (4, +1), (4, -2),     # 4p1/2, 4p3/2 (36)
    (5, -1),              # 5s1/2  (38)
    (4, +2), (4, -3),     # 4d3/2, 4d5/2 (48)
    (5, +1), (5, -2),     # 5p1/2, 5p3/2 (54)
    (6, -1),              # 6s1/2  (56)
    (4, +3), (4, -4),     # 4f5/2, 4f7/2 (70)
    (5, +2), (5, -3),     # 5d3/2, 5d5/2 (80)
    (6, +1), (6, -2),     # 6p1/2, 6p3/2 (86)
    (7, -1),              # 7s1/2  (88)
)


def closed_shell_config(n_electrons: int) -> list[SubshellSpec]:
    """Build standard relativistic Aufbau configuration for closed-shell electron counts."""
    rem = n_electrons
    cfg: list[SubshellSpec] = []
    for n, kappa in _AUFBAU_ORDER:
        if rem <= 0:
            break
        cap = subshell_capacity(kappa)
        occ = min(rem, cap)
        cfg.append(SubshellSpec(n=n, kappa=kappa, occ=float(occ)))
        rem -= occ
    if rem != 0:
        raise ValueError(f"Electron count {n_electrons} exceeds built-in Aufbau table")
    return cfg


def closed_core_config(core_name: str) -> list[SubshellSpec]:
    """Return exact closed-shell core configurations, including d- and f-closed cores.

    Supported core names: ``"He"`` (2), ``"Be"`` (4), ``"Ne"`` (10), ``"Mg"`` (12),
    ``"Ar"`` (18), ``"Ni"`` (28 = ``[Ar] 3d¹⁰``), ``"Zn"`` (30 = ``[Ar] 3d¹⁰ 4s²``),
    ``"Kr"`` (36), ``"Pd"`` (46 = ``[Kr] 4d¹⁰``), ``"Cd"`` (48 = ``[Kr] 4d¹⁰ 5s²``),
    ``"Xe"`` (54), ``"Ba"`` (56 = ``[Xe] 6s²``), ``"Yb"`` (70 = ``[Xe] 4f¹⁴ 6s²``),
    ``"Hg"`` (80 = ``[Xe] 4f¹⁴ 5d¹⁰ 6s²``), ``"Rn"`` (86).
    """
    if core_name == "Ni":
        return closed_shell_config(18) + [SubshellSpec(3, +2, 4.0), SubshellSpec(3, -3, 6.0)]
    if core_name == "Pd":
        return closed_shell_config(36) + [SubshellSpec(4, +2, 4.0), SubshellSpec(4, -3, 6.0)]
    counts = {
        "He": 2,
        "Be": 4,
        "Ne": 10,
        "Mg": 12,
        "Ar": 18,
        "Zn": 30,
        "Kr": 36,
        "Cd": 48,
        "Xe": 54,
        "Ba": 56,
        "Yb": 70,
        "Hg": 80,
        "Rn": 86,
    }
    if core_name not in counts:
        raise ValueError(f"Unknown closed core: {core_name!r}")
    return closed_shell_config(counts[core_name])


def p_hole_configs(n_valence: int, core_electrons: int) -> tuple[list[SubshellSpec], list[SubshellSpec]]:
    """Return ``(cfg_J32, cfg_J12)`` for an ``np^5`` single-hole doublet (e.g. Ne II, Ar II, Kr II, Kr XX, Br I).

    * Ground level ``^2P_{3/2}``: ``np_{1/2}^2 np_{3/2}^3``
    * Excited level ``^2P_{1/2}``: ``np_{1/2}^1 np_{3/2}^4``
    """
    core = closed_shell_config(core_electrons)
    cfg_32 = core + [
        SubshellSpec(n_valence, +1, 2.0),
        SubshellSpec(n_valence, -2, 3.0),
    ]
    cfg_12 = core + [
        SubshellSpec(n_valence, +1, 1.0),
        SubshellSpec(n_valence, -2, 4.0),
    ]
    return cfg_32, cfg_12


def p_electron_configs(n_valence: int, core_electrons: int) -> tuple[list[SubshellSpec], list[SubshellSpec]]:
    """Return ``(cfg_J12, cfg_J32)`` for an ``np^1`` single-electron doublet (e.g. B I, Na-like 3p, Cu-like 4p)."""
    core = closed_shell_config(core_electrons)
    cfg_12 = core + [SubshellSpec(n_valence, +1, 1.0)]
    cfg_32 = core + [SubshellSpec(n_valence, -2, 1.0)]
    return cfg_12, cfg_32


def d_electron_configs(n_valence: int, core: list[SubshellSpec]) -> tuple[list[SubshellSpec], list[SubshellSpec]]:
    """Return ``(cfg_J32, cfg_J52)`` for an ``nd^1`` single-electron doublet (``d3/2`` vs ``d5/2``)."""
    cfg_32 = list(core) + [SubshellSpec(n_valence, +2, 1.0)]
    cfg_52 = list(core) + [SubshellSpec(n_valence, -3, 1.0)]
    return cfg_32, cfg_52


def d_hole_configs(n_valence: int, core: list[SubshellSpec]) -> tuple[list[SubshellSpec], list[SubshellSpec]]:
    """Return ``(cfg_J52, cfg_J32)`` for an ``nd^9`` single-hole doublet."""
    cfg_52 = list(core) + [SubshellSpec(n_valence, +2, 4.0), SubshellSpec(n_valence, -3, 5.0)]
    cfg_32 = list(core) + [SubshellSpec(n_valence, +2, 3.0), SubshellSpec(n_valence, -3, 6.0)]
    return cfg_52, cfg_32


def f_electron_configs(n_valence: int, core: list[SubshellSpec]) -> tuple[list[SubshellSpec], list[SubshellSpec]]:
    """Return ``(cfg_J52, cfg_J72)`` for an ``nf^1`` single-electron doublet (``f5/2`` vs ``f7/2``)."""
    cfg_52 = list(core) + [SubshellSpec(n_valence, +3, 1.0)]
    cfg_72 = list(core) + [SubshellSpec(n_valence, -4, 1.0)]
    return cfg_52, cfg_72


def f_hole_configs(n_valence: int, core: list[SubshellSpec]) -> tuple[list[SubshellSpec], list[SubshellSpec]]:
    """Return ``(cfg_J72, cfg_J52)`` for an ``nf^{13}`` single-hole doublet."""
    cfg_72 = list(core) + [SubshellSpec(n_valence, +3, 6.0), SubshellSpec(n_valence, -4, 7.0)]
    cfg_52 = list(core) + [SubshellSpec(n_valence, +3, 5.0), SubshellSpec(n_valence, -4, 8.0)]
    return cfg_72, cfg_52


# ---------------------------------------------------------------------------
# Fokker Direct-Action Breit (Gaunt + Gauge/Retardation) energies and Fock matrices
# ---------------------------------------------------------------------------

@lru_cache(maxsize=1024)
def _breit_block_weights(
    ka: int,
    kb: int,
    include_gauge: bool,
) -> tuple[tuple[int, float, float, float, float], ...]:
    """Static Breit Fock block weights ``(k, wLL, wLS, wSL, wSS)`` per unit ``occ_b`` on ``A_k``.

    Every magnetic, electric, and asymmetric gauge cross term contracts into the exact form
    ``C_k + C_k.T`` where ``C_k`` scales the 4 quadrants of ``A_k = (XY * w) @ I_low^k[XY]^T``
    with ``XY = [P_a * Q_b ; Q_a * P_b]``.
    """
    ja = abs(ka) - 0.5
    jb = abs(kb) - 0.5
    k_max = int(round(ja + jb))
    wbk: dict[int, list[float]] = {}

    def add_w(k: int, rx: float, ry: float, cx: float, cy: float, fac: float) -> None:
        arr = wbk.get(k)
        if arr is None:
            arr = [0.0, 0.0, 0.0, 0.0]
            wbk[k] = arr
        arr[0] += fac * rx * cx
        arr[1] += fac * rx * cy
        arr[2] += fac * ry * cx
        arr[3] += fac * ry * cy

    for L in range(1, k_max + 1):
        c_mag = grant_c_sq(ka, -kb, L)
        if c_mag != 0.0:
            add_w(L, 1.0, 1.0, 1.0, 1.0, c_mag * ((ka + kb) ** 2) / (L * (L + 1)))

    for J in range(0, k_max + 1):
        c_el = grant_c_sq(ka, kb, J)
        if c_el == 0.0:
            continue
        ep_x = float(ka - kb + J + 1)
        ep_y = float(ka - kb - J - 1)
        c_pp = 1.0 / ((J + 1) * (2 * J + 3))
        if include_gauge:
            c_pp -= 1.0 / ((2 * J + 1) * (2 * J + 3))
        if c_pp != 0.0:
            add_w(J + 1, ep_x, ep_y, ep_x, ep_y, c_el * c_pp)

        if J >= 1:
            em_x = float(ka - kb - J)
            em_y = float(ka - kb + J)
            c_mm = 1.0 / (J * (2 * J - 1))
            if include_gauge:
                c_mm -= 1.0 / ((2 * J - 1) * (2 * J + 1))
            if c_mm != 0.0:
                add_w(J - 1, em_x, em_y, em_x, em_y, c_el * c_mm)
            if include_gauge:
                c_cross = c_el * (0.5 / (2 * J + 1))
                add_w(J + 1, ep_x, ep_y, em_x, em_y, c_cross)
                add_w(J - 1, ep_x, ep_y, em_x, em_y, -c_cross)

    return tuple(
        (k, v[0], v[1], v[2], v[3])
        for k, v in sorted(wbk.items())
        if v[0] != 0.0 or v[1] != 0.0 or v[2] != 0.0 or v[3] != 0.0
    )


def breit_pair_exchange(
    grid: RadialGrid,
    ka: int,
    kb: int,
    Pa: np.ndarray,
    Qa: np.ndarray,
    Pb: np.ndarray,
    Qb: np.ndarray,
) -> tuple[float, float]:
    """Compute ``(S_gaunt, S_gauge)`` = ``Σ_{m_a, m_b} <a b | O | b a>`` for subshell pair ``(a, b)``.

    The closed-shell Breit exchange energy is:
      * ``E_ex(a < b) = - S_breit(a, b)``
      * ``E_ex(a = b) = - (1/2) S_breit(a, a)``
    where ``S_breit = S_gaunt + S_gauge``.

    Verified to ``< 1e-11`` against direct 3D ``S² × S²`` Dirac spinor integration.
    """
    w = grid.w
    ga = subshell_capacity(ka)
    gb = subshell_capacity(kb)
    ja = abs(ka) - 0.5
    jb = abs(kb) - 0.5
    k_max = int(round(ja + jb))

    X1 = Pa * Qb
    Y1 = Qa * Pb
    # Cache 2x2 lower integral A_k = [[<X|low_k(X)>, <X|low_k(Y)>], [<Y|low_k(X)>, <Y|low_k(Y)>]]
    # using the exact algebraic identities ep2 = -ep1, em2 = -em1 and W L = (W U)^T.
    xy = np.vstack([X1, Y1])
    ak_cache: dict[int, np.ndarray] = {}

    def _get_ak(k: int) -> np.ndarray:
        mat = ak_cache.get(k)
        if mat is None:
            mat = grid.slater_lower_matrix(xy, k)
            ak_cache[k] = mat
        return mat

    def _sym_quad(k: int, cx: float, cy: float) -> float:
        a = _get_ak(k)
        # (cx*X + cy*Y) @ (A + A^T) @ (cx*X + cy*Y)
        return 2.0 * (
            cx * cx * float(a[0, 0])
            + cx * cy * float(a[0, 1] + a[1, 0])
            + cy * cy * float(a[1, 1])
        )

    def _cross_quad(k: int, rx: float, ry: float, cx: float, cy: float) -> float:
        a = _get_ak(k)
        # 2 * [rx, ry] @ A_k @ [cx, cy]^T (symmetric sum of r1<r2 and r1>r2 terms)
        return 2.0 * (
            rx * cx * float(a[0, 0])
            + rx * cy * float(a[0, 1])
            + ry * cx * float(a[1, 0])
            + ry * cy * float(a[1, 1])
        )

    S_gaunt = 0.0
    S_gauge = 0.0

    # 1) Magnetic multipoles (J = L >= 1, l_a + l_b + L odd): pure Gaunt, zero Gauge
    for L in range(1, k_max + 1):
        c_mag = grant_c_sq(ka, -kb, L)
        if c_mag == 0.0:
            continue
        fac = ga * gb * c_mag * ((ka + kb) ** 2) / (L * (L + 1))
        S_gaunt += -fac * _sym_quad(L, 1.0, 1.0)

    # 2) Electric multipoles (J >= 0, l_a + l_b + J even): Gaunt + Fokker Gauge/Retardation
    # Note: ep2 = -ep1 and em2 = -em1 identically, supplying the leading minus sign on all terms.
    for J in range(0, k_max + 1):
        c_el = grant_c_sq(ka, kb, J)
        if c_el == 0.0:
            continue
        pref = ga * gb * c_el

        ep_x = float(ka - kb + J + 1)
        ep_y = float(ka - kb - J - 1)
        int_pp = -_sym_quad(J + 1, ep_x, ep_y)
        S_gaunt += pref / ((J + 1) * (2 * J + 3)) * int_pp
        S_gauge += -pref / ((2 * J + 1) * (2 * J + 3)) * int_pp

        if J >= 1:
            em_x = float(ka - kb - J)
            em_y = float(ka - kb + J)
            int_mm = -_sym_quad(J - 1, em_x, em_y)
            S_gaunt += pref / (J * (2 * J - 1)) * int_mm
            S_gauge += -pref / ((2 * J - 1) * (2 * J + 1)) * int_mm

            cross_sum = -(
                _cross_quad(J + 1, ep_x, ep_y, em_x, em_y)
                - _cross_quad(J - 1, ep_x, ep_y, em_x, em_y)
            )
            S_gauge += pref * (0.5 / (2 * J + 1)) * cross_sum

    return S_gaunt, S_gauge


def _add_breit_fock_from_orb(
    F_target: np.ndarray,
    grid: RadialGrid,
    basis_a: KappaBlockBasis,
    orb_b: DiracOrbital,
    weight_occ_b: float,
    include_gauge: bool = True,
) -> None:
    """Accumulate the Hermitian Fokker Breit (Gaunt [+ Gauge]) exchange Fock matrix on ``basis_a``
    sourced by occupied orbital ``orb_b`` with weight ``weight_occ_b`` (``= q_b / g_b`` for
    inter-shell, or ``(q_a - 1) / (g_a - 1)`` for intra-shell).

    Exact functional derivative of ``E_Breit = - (1/2) Σ_{a,b} w_{ab} S_B(a,b)`` with respect to
    ``(P_a, Q_a)``, manifestly symmetric in the ``(n_L + n_S)`` orthonormal basis.
    """
    ka = basis_a.kappa
    kb = orb_b.spec.kappa
    bw = _breit_block_weights(ka, kb, include_gauge)
    if not bw:
        return

    gb = subshell_capacity(kb)
    eff_w = weight_occ_b * gb
    P_a = basis_a.P_orth
    Q_a = basis_a.Q_orth
    n_L = P_a.shape[0]
    xy_rows = np.vstack([P_a * orb_b.Q[None, :], Q_a * orb_b.P[None, :]])

    C_acc = np.zeros_like(F_target)
    for k, wLL, wLS, wSL, wSS in bw:
        A_k = grid.slater_lower_matrix(xy_rows, k)
        if wLL != 0.0:
            C_acc[:n_L, :n_L] += (eff_w * wLL) * A_k[:n_L, :n_L]
        if wLS != 0.0:
            C_acc[:n_L, n_L:] += (eff_w * wLS) * A_k[:n_L, n_L:]
        if wSL != 0.0:
            C_acc[n_L:, :n_L] += (eff_w * wSL) * A_k[n_L:, :n_L]
        if wSS != 0.0:
            C_acc[n_L:, n_L:] += (eff_w * wSS) * A_k[n_L:, n_L:]
    F_target += C_acc + C_acc.T


# ---------------------------------------------------------------------------
# Full 4-component Dirac--Hartree--Fock (+ Fokker Breit + X2C) solver
# ---------------------------------------------------------------------------

@dataclass
class DHFResult:
    """Complete result of a 4-component Dirac--Hartree--Fock (+ Fokker Breit + X2C) run."""

    z: int
    c_light: float
    nuclear_model: NuclearModel
    breit_mode: BreitMode
    converged: bool
    iterations: int
    # Energies in Hartrees
    e_total: float           # Total energy (DC or DC+Breit according to breit_mode)
    e_dc: float              # Dirac--Coulomb energy E_1e + E_coul
    e_one_electron: float    # One-electron energy Σ q_a <a | h_D | a>
    e_coulomb: float         # Direct + Exchange Coulomb two-electron energy
    e_gaunt: float           # Fokker Gaunt energy (-(α₁·α₂)/r₁₂)
    e_gauge: float           # Fokker retardation/gauge energy (+(α₁·α₂ - (α₁·n)(α₂·n))/(2r₁₂))
    e_breit: float           # Total Fokker Breit energy = e_gaunt + e_gauge
    virial_ratio: float      # Relativistic virial ratio (or energy residual)
    orbitals: dict[tuple[int, int], DiracOrbital]
    fock_matrices: dict[int, np.ndarray]
    bases: dict[int, KappaBlockBasis]
    x2c_fock: dict[int, X2CResult] = field(default_factory=dict)
    grid: RadialGrid | None = None

    def orbital(self, n: int, kappa: int) -> DiracOrbital:
        return self.orbitals[(n, kappa)]


@lru_cache(maxsize=64)
def _grid_kernel_couplings(
    kappas: tuple[int, ...],
    include_breit: bool,
    include_gauge: bool,
) -> tuple[int, dict[int, tuple[tuple[tuple[int, ...], np.ndarray | None, slice | np.ndarray | None], ...]]]:
    """Precompute static multipole coupling matrices for block-lower grid-kernel Fock assembly."""
    n_kb = len(kappas)
    k_max_all = max(int(round(2 * (abs(k) - 0.5))) for k in kappas) + (1 if include_breit else 0)
    n_k = k_max_all + 1
    out: dict[int, tuple[tuple[np.ndarray, np.ndarray], ...]] = {}
    for ka in kappas:
        ja = abs(ka) - 0.5
        c_ll = np.zeros((n_k, 2 * n_kb), dtype=float)
        c_ss = np.zeros((n_k, 2 * n_kb), dtype=float)
        c_ls = np.zeros((n_k, 2 * n_kb), dtype=float)
        c_sl = np.zeros((n_k, 2 * n_kb), dtype=float)
        for j, kb in enumerate(kappas):
            jb = abs(kb) - 0.5
            k_max = int(round(ja + jb))
            for k in range(0, k_max + 1):
                ck = grant_c_sq(ka, kb, k)
                if ck != 0.0:
                    c_ll[k, j] -= ck
                    c_ss[k, n_kb + j] -= ck
                    c_ls[k, j] -= ck
                    c_sl[k, n_kb + j] -= ck
            if include_breit:
                for k, wLL, wLS, wSL, wSS in _breit_block_weights(ka, kb, include_gauge):
                    c_ll[k, n_kb + j] += wLL
                    c_ls[k, n_kb + j] += wLS
                    c_sl[k, j] += wSL
                    c_ss[k, j] += wSS

        packed = []
        for mat in (c_ll, c_ss, c_ls, c_sl):
            ks_arr = np.flatnonzero(np.any(mat != 0.0, axis=1))
            ks_tup = tuple(int(x) for x in ks_arr)
            if not ks_tup:
                packed.append((ks_tup, None, None))
                continue
            sub_full = mat[ks_arr]
            nz_cols = np.flatnonzero(np.any(sub_full != 0.0, axis=0))
            if nz_cols[-1] - nz_cols[0] + 1 == len(nz_cols):
                col_sel: slice | np.ndarray = slice(int(nz_cols[0]), int(nz_cols[-1]) + 1)
                sub = np.ascontiguousarray(sub_full[:, col_sel])
            else:
                col_sel = nz_cols
                col_sel.setflags(write=False)
                sub = np.ascontiguousarray(sub_full[:, nz_cols])
            sub.setflags(write=False)
            packed.append((ks_tup, sub, col_sel))
        out[ka] = tuple(packed)
    return k_max_all, out


def _compute_energy_breakdown(
    grid: RadialGrid,
    bases: dict[int, KappaBlockBasis],
    orbitals: dict[tuple[int, int], DiracOrbital],
    specs: list[SubshellSpec],
    *,
    eval_breit_energy: bool = True,
) -> tuple[float, float, float, float]:
    """Compute exact AoC ``(E_1e, E_coul, E_gaunt, E_gauge)`` directly from orbitals."""
    w = grid.w
    e_1e = 0.0
    for sp in specs:
        orb = orbitals[(sp.n, sp.kappa)]
        basis = bases[sp.kappa]
        e_1e += sp.occ * float(orb.coeff @ basis.H1 @ orb.coeff)

    n_sp = len(specs)
    rhos = [orbitals[(sp.n, sp.kappa)].P ** 2 + orbitals[(sp.n, sp.kappa)].Q ** 2 for sp in specs]
    v0s = [grid.slater_potential(rho, 0) for rho in rhos]

    e_coul = 0.0
    e_gaunt = 0.0
    e_gauge = 0.0
    for i in range(n_sp):
        si = specs[i]
        oi = orbitals[(si.n, si.kappa)]
        rho_i = rhos[i]
        gi = si.capacity
        # Intra-shell (i == i)
        if si.occ > 1.0:
            pair_fac = 0.5 * si.occ * (si.occ - 1.0)
            f0 = float(np.dot(w, rho_i * v0s[i]))
            ex_sum = 0.0
            for k in range(2, int(round(2 * si.j)) + 1, 2):
                ck = grant_c_sq(si.kappa, si.kappa, k)
                if ck > 0.0:
                    fk = float(np.dot(w, rho_i * grid.slater_potential(rho_i, k)))
                    ex_sum += ck * fk
            e_coul += pair_fac * (f0 - (gi / (gi - 1.0)) * ex_sum)
            if eval_breit_energy:
                s_gn, s_gg = breit_pair_exchange(grid, si.kappa, si.kappa, oi.P, oi.Q, oi.P, oi.Q)
                breit_fac = -0.5 * (si.occ * (si.occ - 1.0)) / (gi * (gi - 1.0))
                e_gaunt += breit_fac * s_gn
                e_gauge += breit_fac * s_gg

        # Inter-shell (i < j)
        for j in range(i + 1, n_sp):
            sj = specs[j]
            oj = orbitals[(sj.n, sj.kappa)]
            gj = sj.capacity
            f0_ij = float(np.dot(w, rho_i * v0s[j]))
            rho_ij = oi.P * oj.P + oi.Q * oj.Q
            ex_ij = 0.0
            for k in range(0, int(round(si.j + sj.j)) + 1):
                ck = grant_c_sq(si.kappa, sj.kappa, k)
                if ck > 0.0:
                    gk = float(np.dot(w, rho_ij * grid.slater_potential(rho_ij, k)))
                    ex_ij += ck * gk
            e_coul += si.occ * sj.occ * (f0_ij - ex_ij)

            if eval_breit_energy:
                s_gn, s_gg = breit_pair_exchange(grid, si.kappa, sj.kappa, oi.P, oi.Q, oj.P, oj.Q)
                b_fac = -(si.occ * sj.occ) / (gi * gj)
                e_gaunt += b_fac * s_gn
                e_gauge += b_fac * s_gg

    return e_1e, e_coul, e_gaunt, e_gauge


def _build_fock_and_energy(
    grid: RadialGrid,
    bases: dict[int, KappaBlockBasis],
    orbitals: dict[tuple[int, int], DiracOrbital],
    specs: list[SubshellSpec],
    *,
    include_breit_fock: bool = False,
    include_gauge_fock: bool = True,
    eval_breit_energy: bool = True,
    eval_energy_breakdown: bool = True,
) -> tuple[dict[int, np.ndarray], float, float, float, float]:
    """Assemble 4c Fock matrices for all ``κ`` blocks and compute ``(E_1e, E_coul, E_gaunt, E_gauge)``."""
    w = grid.w
    n_g = len(grid.r)

    # 1) Total spherical electron density for direct Coulomb potential
    rho_tot = np.zeros(n_g, dtype=float)
    for sp in specs:
        orb = orbitals[(sp.n, sp.kappa)]
        rho_tot += sp.occ * (orb.P * orb.P + orb.Q * orb.Q)
    V_dir_tot = grid.slater_potential(rho_tot, 0)  # ∫ ρ(r') / r_> dr'
    wv = w * V_dir_tot

    kappas_sorted = tuple(sorted(bases.keys()))
    use_grid_kernel = len(specs) > 6 and n_g <= 600

    fock: dict[int, np.ndarray] = {}
    if use_grid_kernel:
        k_max_all, static_ops = _grid_kernel_couplings(
            kappas_sorted, include_breit_fock, include_gauge_fock
        )
        nz_idx, _ = grid.lower_kernel_nz(k_max_all)
        nz_idx_T = grid._nz_idx_T
        assert nz_idx_T is not None
        n_nz = len(nz_idx)
        n_kb = len(kappas_sorted)
        by_kb: dict[int, list[tuple[SubshellSpec, DiracOrbital]]] = {kb: [] for kb in kappas_sorted}
        for sp in specs:
            by_kb[sp.kappa].append((sp, orbitals[(sp.n, sp.kappa)]))

        d_diag = np.zeros((2 * n_kb, n_nz), dtype=float)
        d_off = np.zeros((2 * n_kb, n_nz), dtype=float)
        for j, kb in enumerate(kappas_sorted):
            lst = by_kb[kb]
            if not lst:
                continue
            ps = np.array([orb.P for _, orb in lst])
            qs = np.array([orb.Q for _, orb in lst])
            ws = np.array([sp.occ for sp, _ in lst])
            np.take(((ps.T * ws) @ ps).ravel(), nz_idx, out=d_diag[j])
            np.take(((qs.T * ws) @ qs).ravel(), nz_idx, out=d_diag[n_kb + j])
            dls_r = ((ps.T * ws) @ qs).ravel()
            np.take(dls_r, nz_idx, out=d_off[j])
            np.take(dls_r, nz_idx_T, out=d_off[n_kb + j])

        c_buf = np.zeros(n_g * n_g, dtype=float)
        c_buf2 = np.zeros(n_g * n_g, dtype=float)
        c_mat = c_buf.reshape(n_g, n_g)
        c_mat2 = c_buf2.reshape(n_g, n_g)

        for kappa in kappas_sorted:
            basis = bases[kappa]
            F = basis.H1.copy()
            n_L = basis.n_L
            P_a = basis.P_orth
            Q_a = basis.Q_orth
            F[:n_L, :n_L] += (P_a * wv[None, :]) @ P_a.T
            F[n_L:, n_L:] += (Q_a * wv[None, :]) @ Q_a.T

            (ks_ll, c_ll, s_ll), (ks_ss, c_ss, s_ss), (ks_ls, c_ls, s_ls), (ks_sl, c_sl, s_sl) = static_ops[kappa]
            if ks_ll:
                c_buf.fill(0.0)
                c_buf[nz_idx] = np.einsum("kn,kn->n", grid.lower_kernel_sub(ks_ll), c_ll @ d_diag[s_ll])
                f_ll = (P_a @ c_mat) @ P_a.T
                F[:n_L, :n_L] += f_ll + f_ll.T
            if ks_ss:
                c_buf.fill(0.0)
                c_buf[nz_idx] = np.einsum("kn,kn->n", grid.lower_kernel_sub(ks_ss), c_ss @ d_diag[s_ss])
                f_ss = (Q_a @ c_mat) @ Q_a.T
                F[n_L:, n_L:] += f_ss + f_ss.T
            if ks_ls or ks_sl:
                c_buf.fill(0.0)
                if ks_ls:
                    c_buf[nz_idx] = np.einsum("kn,kn->n", grid.lower_kernel_sub(ks_ls), c_ls @ d_off[s_ls])
                if ks_sl:
                    c_buf2.fill(0.0)
                    c_buf2[nz_idx] = np.einsum("kn,kn->n", grid.lower_kernel_sub(ks_sl), c_sl @ d_off[s_sl])
                    f_ls = (P_a @ (c_mat + c_mat2.T)) @ Q_a.T
                else:
                    f_ls = (P_a @ c_mat) @ Q_a.T
                F[:n_L, n_L:] += f_ls
                F[n_L:, :n_L] += f_ls.T
            fock[kappa] = F
    else:
        for kappa, basis in bases.items():
            F = basis.H1.copy()
            n_L = basis.n_L
            P_a = basis.P_orth
            Q_a = basis.Q_orth
            F[:n_L, :n_L] += (P_a * wv[None, :]) @ P_a.T
            F[n_L:, n_L:] += (Q_a * wv[None, :]) @ Q_a.T

            ja = abs(kappa) - 0.5
            C_acc = np.zeros_like(F)
            for sp_b in specs:
                orb_b = orbitals[(sp_b.n, sp_b.kappa)]
                kb = sp_b.kappa
                jb = sp_b.j
                occ_b = sp_b.occ
                k_max = int(round(ja + jb))

                rho_rows = np.vstack([P_a * orb_b.P[None, :], Q_a * orb_b.Q[None, :]])
                for k in range(0, k_max + 1):
                    ck = grant_c_sq(kappa, kb, k)
                    if ck == 0.0:
                        continue
                    C_acc -= (occ_b * ck) * grid.slater_lower_matrix(rho_rows, k)

                if include_breit_fock:
                    bw = _breit_block_weights(kappa, kb, include_gauge_fock)
                    if bw:
                        xy_rows = np.vstack([P_a * orb_b.Q[None, :], Q_a * orb_b.P[None, :]])
                        for k, wLL, wLS, wSL, wSS in bw:
                            A_k = grid.slater_lower_matrix(xy_rows, k)
                            if wLL != 0.0:
                                C_acc[:n_L, :n_L] += (occ_b * wLL) * A_k[:n_L, :n_L]
                            if wLS != 0.0:
                                C_acc[:n_L, n_L:] += (occ_b * wLS) * A_k[:n_L, n_L:]
                            if wSL != 0.0:
                                C_acc[n_L:, :n_L] += (occ_b * wSL) * A_k[n_L:, :n_L]
                            if wSS != 0.0:
                                C_acc[n_L:, n_L:] += (occ_b * wSS) * A_k[n_L:, n_L:]
            F += C_acc + C_acc.T
            fock[kappa] = F

    # Open-shell AoC self-interaction correction via Roothaan's exact single-open-shell coupling
    multi_open = False
    for kappa, basis in bases.items():
        F = fock[kappa]
        n_L = basis.n_L
        P_a = basis.P_orth
        Q_a = basis.Q_orth
        open_in_k = [sp for sp in specs if sp.kappa == kappa and 0.0 < sp.occ < sp.capacity]
        if len(open_in_k) > 1:
            multi_open = True
        elif len(open_in_k) == 1:
            sp_o = open_in_k[0]
            orb_o = orbitals[(sp_o.n, sp_o.kappa)]
            gb = sp_o.capacity
            q_o = sp_o.occ
            Po, Qo = orb_o.P, orb_o.Q
            rho_o = Po * Po + Qo * Qo
            V_Jo = grid.slater_potential(rho_o, 0)
            wv_o = w * V_Jo

            dF = np.zeros_like(F)
            dF[:n_L, :n_L] -= (P_a * wv_o[None, :]) @ P_a.T
            dF[n_L:, n_L:] -= (Q_a * wv_o[None, :]) @ Q_a.T

            rho_o_rows = np.vstack([P_a * Po[None, :], Q_a * Qo[None, :]])
            c_open = (q_o / gb) * grid.slater_lower_matrix(rho_o_rows, 0)
            if gb > 1:
                diff_k = (gb - q_o) / (gb - 1)
                for k in range(2, int(round(2 * sp_o.j)) + 1, 2):
                    ck = grant_c_sq(kappa, kappa, k)
                    if ck == 0.0:
                        continue
                    c_open += (diff_k * ck) * grid.slater_lower_matrix(rho_o_rows, k)
            dF += c_open + c_open.T

            if include_breit_fock and gb > 1:
                d_w_breit = (q_o - 1.0) / (gb - 1.0) - q_o / gb
                _add_breit_fock_from_orb(
                    dF, grid, basis, orb_o, d_w_breit, include_gauge=include_gauge_fock
                )

            closed_in_k = [sp for sp in specs if sp.kappa == kappa and sp.occ == sp.capacity]
            n_tot = F.shape[0]
            P_c = np.zeros((n_tot, n_tot), dtype=float)
            for sp_c in closed_in_k:
                vc = orbitals[(sp_c.n, sp_c.kappa)].coeff
                P_c += np.outer(vc, vc)
            vo = orb_o.coeff
            P_o = np.outer(vo, vo)
            P_v = np.eye(n_tot) - P_c - P_o
            alpha_co = -q_o / (gb - q_o)
            F = F + (
                P_o @ dF @ P_o
                + P_o @ dF @ P_v
                + P_v @ dF @ P_o
                + alpha_co * (P_c @ dF @ P_o + P_o @ dF @ P_c)
            )
        fock[kappa] = 0.5 * (F + F.T)

    # 2) Energy evaluation: exact Fock contraction during SCF, full component breakdown when requested.
    if not eval_energy_breakdown and not multi_open:
        e_1e = 0.0
        e_2e = 0.0
        for sp in specs:
            orb = orbitals[(sp.n, sp.kappa)]
            h1_val = float(orb.coeff @ bases[sp.kappa].H1 @ orb.coeff)
            f_val = float(orb.coeff @ fock[sp.kappa] @ orb.coeff)
            e_1e += sp.occ * h1_val
            e_2e += 0.5 * sp.occ * (f_val - h1_val)
        return fock, e_1e, e_2e, 0.0, 0.0

    e_1e, e_coul, e_gaunt, e_gauge = _compute_energy_breakdown(
        grid, bases, orbitals, specs, eval_breit_energy=eval_breit_energy
    )
    return fock, e_1e, e_coul, e_gaunt, e_gauge


def _extract_orbitals(
    grid: RadialGrid,
    bases: dict[int, KappaBlockBasis],
    fock: dict[int, np.ndarray],
    specs: list[SubshellSpec],
) -> dict[tuple[int, int], DiracOrbital]:
    """Diagonalize each ``κ`` Fock matrix and extract the positive-energy occupied orbitals."""
    w = grid.w
    r = grid.r
    orbitals: dict[tuple[int, int], DiracOrbital] = {}
    by_kappa: dict[int, list[SubshellSpec]] = {}
    for sp in specs:
        by_kappa.setdefault(sp.kappa, []).append(sp)

    for kappa, sp_list in by_kappa.items():
        basis = bases[kappa]
        evals, evecs = np.linalg.eigh(fock[kappa])
        n_S = basis.n_S
        n_L = basis.n_L
        # Positive-energy states start at index n_S
        pos_evals = evals[n_S:]
        pos_evecs = evecs[:, n_S:]
        for sp in sp_list:
            idx = sp.rad_index
            coeff = pos_evecs[:, idx].copy()
            # Fix canonical sign: first major peak of P(r) positive
            P = coeff[:n_L] @ basis.P_orth
            Q = coeff[n_L:] @ basis.Q_orth
            peak_idx = int(np.argmax(np.abs(P)))
            if P[peak_idx] < 0.0:
                coeff = -coeff
                P = -P
                Q = -Q
            rho = P * P + Q * Q
            orbitals[(sp.n, sp.kappa)] = DiracOrbital(
                spec=sp,
                energy=float(pos_evals[idx]),
                coeff=coeff,
                P=P,
                Q=Q,
                r_mean=float(np.dot(w, rho * r)),
                r2_mean=float(np.dot(w, rho * r * r)),
                inv_r_mean=float(np.dot(w, rho / r)),
                small_norm_sq=float(np.dot(w, Q * Q)),
            )
    return orbitals


class _DIIS:
    """Pulay DIIS extrapolator over a dictionary of symmetric Fock matrices."""

    def __init__(self, max_vec: int = 8) -> None:
        self.max_vec = max_vec
        self.focks: list[dict[int, np.ndarray]] = []
        self.errors: list[np.ndarray] = []

    def update(self, fock: dict[int, np.ndarray], err_vec: np.ndarray) -> dict[int, np.ndarray]:
        self.focks.append({k: v.copy() for k, v in fock.items()})
        self.errors.append(err_vec.copy())
        if len(self.focks) > self.max_vec:
            self.focks.pop(0)
            self.errors.pop(0)
        m = len(self.focks)
        if m < 2:
            return fock
        B = np.empty((m + 1, m + 1), dtype=float)
        B[:m, m] = -1.0
        B[m, :m] = -1.0
        B[m, m] = 0.0
        for i in range(m):
            for j in range(i, m):
                val = float(np.dot(self.errors[i], self.errors[j]))
                B[i, j] = val
                B[j, i] = val
        rhs = np.zeros(m + 1, dtype=float)
        rhs[m] = -1.0
        try:
            coeffs = np.linalg.solve(B, rhs)[:m]
        except np.linalg.LinAlgError:
            return fock
        out: dict[int, np.ndarray] = {}
        for k in fock:
            acc = np.zeros_like(fock[k])
            for c, f_i in zip(coeffs, self.focks):
                acc += c * f_i[k]
            out[k] = 0.5 * (acc + acc.T)
        return out


def solve_dhf(
    z: int,
    config: list[SubshellSpec] | None = None,
    *,
    c_light: float | None = None,
    nuclear_model: NuclearModel = "point",
    ell_e_a0: float | None = None,
    rms_radius_fm: float | None = None,
    breit_mode: BreitMode = "perturbative",
    n_basis: int = 34,
    n_panels: int = 44,
    r_max: float = 60.0,
    max_iter: int = 80,
    tol: float = 1e-10,
    damping: float = 0.35,
    compute_x2c: bool = True,
    initial_fock: dict[int, np.ndarray] | None = None,
) -> DHFResult:
    """Solve the 4-component Dirac--Hartree--Fock (+ Fokker Breit) equations for an atom or ion.

    Parameters
    ----------
    z:
        Nuclear charge ``Z``.
    config:
        List of occupied :class:`SubshellSpec`. Defaults to neutral closed/Aufbau atom with ``Z`` electrons.
    c_light:
        Speed of light in atomic units. Defaults to CODATA 2018 ``1 / α = 137.035999084``.
        Passing a large value (e.g. ``1e4``) recovers the nonrelativistic RHF limit.
    nuclear_model:
        ``"point"`` (``-Z/r``), ``"dst"`` (bounded signed-Coulomb ``V_E`` at ``ell_e_a0``),
        or ``"gaussian"`` (finite nuclear charge distribution).
    breit_mode:
        * ``"none"``: Dirac--Coulomb only (``e_total = e_dc``; Breit still evaluated for inspection).
        * ``"perturbative"``: DC SCF + first-order Fokker Breit (``e_total = e_dc + e_breit``).
        * ``"scf"``: Self-consistent 4-component Dirac--Coulomb--Breit (Fokker Breit inside SCF).
        * ``"gaunt_perturbative"``: DC SCF + first-order Gaunt only (without retardation).
        * ``"gaunt_scf"``: Self-consistent Dirac--Coulomb--Gaunt (without retardation).
    compute_x2c:
        If ``True``, performs exact 2-component (X2C) unitary block-diagonalization on every
        converged 4c Fock block and stores the certificates in ``result.x2c_fock``.
    """
    if c_light is None:
        c_light = load_codata().alpha_inv
    if config is None:
        config = closed_shell_config(z)

    r0 = min(1e-7, 1e-6 / max(1, z))
    grid = RadialGrid.create(r_max=r_max, r0=r0, n_panels=n_panels, order=8)
    v_nuc = nuclear_potential(
        grid.r, z, model=nuclear_model, ell_e_a0=ell_e_a0, rms_radius_fm=rms_radius_fm
    )

    kappas = sorted({sp.kappa for sp in config})
    bases: dict[int, KappaBlockBasis] = {}
    for kappa in kappas:
        l, _, _ = kappa_to_lj(kappa)
        exps = default_exponents(z, l, n_basis=n_basis)
        bases[kappa] = build_kappa_basis(kappa, grid, v_nuc, c_light, exps)

    # Initial guess: bare 1-electron (or Thomas-Fermi screened) Dirac orbitals
    n_elec = sum(sp.occ for sp in config)
    if n_elec <= 1.0:
        # Exact 1-electron atom: 1 diagonalization!
        fock = {k: b.H1.copy() for k, b in bases.items()}
        orbitals = _extract_orbitals(grid, bases, fock, config)
        e_1e = sum(sp.occ * orbitals[(sp.n, sp.kappa)].energy for sp in config)
        x2c_map = (
            {k: x2c_decouple(fock[k], bases[k].n_L, c_light) for k in kappas}
            if compute_x2c
            else {}
        )
        return DHFResult(
            z=z,
            c_light=c_light,
            nuclear_model=nuclear_model,
            breit_mode=breit_mode,
            converged=True,
            iterations=1,
            e_total=e_1e,
            e_dc=e_1e,
            e_one_electron=e_1e,
            e_coulomb=0.0,
            e_gaunt=0.0,
            e_gauge=0.0,
            e_breit=0.0,
            virial_ratio=0.0,
            orbitals=orbitals,
            fock_matrices=fock,
            bases=bases,
            x2c_fock=x2c_map,
            grid=grid,
        )

    # Smooth Latter-screened initial guess (or warm start from compatible initial_fock)
    q_net = max(0.0, z - n_elec + 1.0)
    v_guess = -(q_net + (z - q_net) * np.exp(-0.9 * (z ** (1.0 / 3.0)) * grid.r)) / grid.r
    fock_init: dict[int, np.ndarray] = {}
    used_warm_start = False
    for k, b in bases.items():
        if initial_fock is not None and k in initial_fock and initial_fock[k].shape == b.H1.shape:
            fock_init[k] = initial_fock[k].copy()
            used_warm_start = True
        else:
            F0 = b.H1.copy()
            dv = v_guess - v_nuc
            n_L = b.n_L
            wdv = grid.w * dv
            F0[:n_L, :n_L] += (b.P_orth * wdv[None, :]) @ b.P_orth.T
            F0[n_L:, n_L:] += (b.Q_orth * wdv[None, :]) @ b.Q_orth.T
            fock_init[k] = 0.5 * (F0 + F0.T)
    orbitals = _extract_orbitals(grid, bases, fock_init, config)

    include_breit_scf = breit_mode in ("scf", "gaunt_scf")
    include_gauge_scf = breit_mode != "gaunt_scf"

    diis = _DIIS(max_vec=8)
    prev_fock: dict[int, np.ndarray] | None = None
    prev_energy = 0.0
    converged = False
    iters = 0
    e_1e = e_coul = e_gaunt = e_gauge = 0.0
    fock = fock_init
    occ_by_kappa = {k: [sp for sp in config if sp.kappa == k] for k in kappas}

    for it in range(1, max_iter + 1):
        iters = it
        fock_new, e_1e, e_2e, e_gn_it, e_gg_it = _build_fock_and_energy(
            grid,
            bases,
            orbitals,
            config,
            include_breit_fock=include_breit_scf,
            include_gauge_fock=include_gauge_scf,
            eval_breit_energy=include_breit_scf,
            eval_energy_breakdown=False,
        )
        if breit_mode == "scf":
            e_cur = e_1e + e_2e + e_gn_it + e_gg_it
        elif breit_mode == "gaunt_scf":
            e_cur = e_1e + e_2e + e_gn_it
        else:
            e_cur = e_1e + e_2e

        # Compute commutator error vector F D - D F over occupied space
        err_parts = []
        for k in kappas:
            n_tot = fock_new[k].shape[0]
            D_k = np.zeros((n_tot, n_tot), dtype=float)
            for sp in occ_by_kappa[k]:
                vc = orbitals[(sp.n, sp.kappa)].coeff
                D_k += np.outer(vc, vc)
            comm = fock_new[k] @ D_k - D_k @ fock_new[k]
            err_parts.append(comm.ravel())
        err_vec = np.concatenate(err_parts)
        err_norm = float(np.linalg.norm(err_vec))

        min_it_check = 2 if used_warm_start else 3
        # Scale commutator tolerance for large nonrelativistic-limit c_light (where H_SS ~ -2 c^2)
        c_scale = max(1.0, (c_light / 137.036) ** 2)
        err_tol = max(1e-7, 100.0 * tol) * c_scale
        if it >= min_it_check and abs(e_cur - prev_energy) < tol and err_norm < err_tol:
            fock = fock_new
            converged = True
            break

        if not used_warm_start and it <= 3 and prev_fock is not None:
            fock_mix = {
                k: (1.0 - damping) * fock_new[k] + damping * prev_fock[k] for k in kappas
            }
        else:
            fock_mix = diis.update(fock_new, err_vec)

        prev_fock = fock_new
        prev_energy = e_cur
        orbitals = _extract_orbitals(grid, bases, fock_mix, config)
        fock = fock_new

    # Final exact energy component breakdown (reuse converged Fock without rebuilding!)
    if converged:
        e_1e, e_coul, e_gaunt, e_gauge = _compute_energy_breakdown(
            grid, bases, orbitals, config, eval_breit_energy=True
        )
    else:
        fock, e_1e, e_coul, e_gaunt, e_gauge = _build_fock_and_energy(
            grid,
            bases,
            orbitals,
            config,
            include_breit_fock=include_breit_scf,
            include_gauge_fock=include_gauge_scf,
            eval_breit_energy=True,
            eval_energy_breakdown=True,
        )
    e_dc = e_1e + e_coul
    e_breit = e_gaunt + e_gauge

    if breit_mode in ("perturbative", "scf"):
        e_total = e_dc + e_breit
    elif breit_mode in ("gaunt_perturbative", "gaunt_scf"):
        e_total = e_dc + e_gaunt
    else:
        e_total = e_dc

    # Relativistic virial check: for point Coulomb, <c alpha.p + (beta-1)c^2> / <V> -> -1/2 in NR limit
    # In exact Dirac-Coulomb, E_total = <V_nuc + V_ee> + <T_D> and virial theorem states <T_kin_D> + <V> = 0
    # where T_kin_D = c alpha.p (kinetic without rest-mass shift): compute <r dV/dr> = -<V_nuc> - <V_ee>
    # vs <c alpha.p> = E_1e - <V_nuc> - <(beta-1)c^2> = E_1e - <V_nuc> + 2 c^2 Σ q_a <Q_a|Q_a>.
    e_vnuc = 0.0
    e_mass_shift = 0.0
    for sp in config:
        orb = orbitals[(sp.n, sp.kappa)]
        rho = orb.P * orb.P + orb.Q * orb.Q
        e_vnuc += sp.occ * float(np.dot(grid.w, rho * v_nuc))
        e_mass_shift += sp.occ * (-2.0 * (c_light**2) * orb.small_norm_sq)
    e_kin_dirac = e_1e - e_vnuc - e_mass_shift  # <c alpha . p>
    v_total = e_vnuc + e_coul
    virial_ratio = float(e_kin_dirac / (-v_total)) if abs(v_total) > 0 else 0.0

    x2c_map = (
        {k: x2c_decouple(fock[k], bases[k].n_L, c_light) for k in kappas}
        if compute_x2c
        else {}
    )

    return DHFResult(
        z=z,
        c_light=c_light,
        nuclear_model=nuclear_model,
        breit_mode=breit_mode,
        converged=converged,
        iterations=iters,
        e_total=e_total,
        e_dc=e_dc,
        e_one_electron=e_1e,
        e_coulomb=e_coul,
        e_gaunt=e_gaunt,
        e_gauge=e_gauge,
        e_breit=e_breit,
        virial_ratio=virial_ratio,
        orbitals=orbitals,
        fock_matrices=fock,
        bases=bases,
        x2c_fock=x2c_map,
        grid=grid,
    )


def solve_x2c_1e_hf(
    z: int,
    config: list[SubshellSpec] | None = None,
    *,
    c_light: float | None = None,
    nuclear_model: NuclearModel = "point",
    ell_e_a0: float | None = None,
    n_basis: int = 34,
    n_panels: int = 44,
    r_max: float = 60.0,
    max_iter: int = 80,
    tol: float = 1e-10,
) -> tuple[float, dict[tuple[int, int], float], dict[int, X2CResult]]:
    """Pure 1-electron X2C Hartree--Fock (decouple ``h_D`` first, then run 2-component SCF).

    This demonstrates the exact difference between:
      * 1e-X2C (untransformed 2e Coulomb on 2c spinors — omits two-electron picture-change / SS terms),
      * Full 4-component DC DHF (includes all LL/LS/SS two-electron Coulomb terms), and
      * Exact Fock-X2C (decoupling the converged 4c Fock matrix — agrees with 4c DHF to 1e-12 Ha!).
    """
    if c_light is None:
        c_light = load_codata().alpha_inv
    if config is None:
        config = closed_shell_config(z)

    r0 = min(1e-7, 1e-6 / max(1, z))
    grid = RadialGrid.create(r_max=r_max, r0=r0, n_panels=n_panels, order=8)
    v_nuc = nuclear_potential(grid.r, z, model=nuclear_model, ell_e_a0=ell_e_a0)
    kappas = sorted({sp.kappa for sp in config})

    bases: dict[int, KappaBlockBasis] = {}
    x2c_1e: dict[int, X2CResult] = {}
    for k in kappas:
        l, _, _ = kappa_to_lj(k)
        b = build_kappa_basis(k, grid, v_nuc, c_light, default_exponents(z, l, n_basis=n_basis))
        bases[k] = b
        x2c_1e[k] = x2c_decouple(b.H1, b.n_L, c_light)

    # Initial 2c orbitals from h_+^(1e)
    w = grid.w
    w_row = w[None, :]
    coeffs: dict[tuple[int, int], np.ndarray] = {}
    evals_map: dict[tuple[int, int], float] = {}
    P_map: dict[tuple[int, int], np.ndarray] = {}

    for k in kappas:
        ev, ec = np.linalg.eigh(x2c_1e[k].h_plus)
        for sp in config:
            if sp.kappa == k:
                idx = sp.rad_index
                coeffs[(sp.n, k)] = ec[:, idx].copy()
                evals_map[(sp.n, k)] = float(ev[idx])
                P_map[(sp.n, k)] = ec[:, idx] @ bases[k].P_orth

    if sum(sp.occ for sp in config) <= 1.0:
        e_tot = sum(sp.occ * evals_map[(sp.n, sp.kappa)] for sp in config)
        return e_tot, evals_map, x2c_1e

    diis = _DIIS(max_vec=8)
    prev_e = 0.0
    e_tot = 0.0
    for it in range(1, max_iter + 1):
        rho_tot = np.zeros_like(grid.r)
        for sp in config:
            P = P_map[(sp.n, sp.kappa)]
            rho_tot += sp.occ * (P * P)
        V_dir = grid.slater_potential(rho_tot, 0)

        fock_2c: dict[int, np.ndarray] = {}
        err_parts = []
        for k in kappas:
            b = bases[k]
            P_a = b.P_orth
            F = x2c_1e[k].h_plus.copy()
            F += (P_a * (w * V_dir)[None, :]) @ P_a.T
            ja = abs(k) - 0.5
            for sp_b in config:
                kb = sp_b.kappa
                gb = sp_b.capacity
                jb = sp_b.j
                Pb = P_map[(sp_b.n, kb)]
                rows = P_a * Pb[None, :]
                w_ex = sp_b.occ / gb
                c_acc = np.zeros_like(F)
                for L in range(0, int(round(ja + jb)) + 1):
                    ck = grant_c_sq(k, kb, L)
                    if ck == 0.0:
                        continue
                    c_acc -= (w_ex * gb * ck) * grid.slater_lower_matrix(rows, L)
                F += c_acc + c_acc.T
            F = 0.5 * (F + F.T)
            fock_2c[k] = F
            D_k = np.zeros_like(F)
            for sp in config:
                if sp.kappa == k:
                    v = coeffs[(sp.n, k)]
                    D_k += np.outer(v, v)
            err_parts.append((F @ D_k - D_k @ F).ravel())

        # Energy
        e_1e = sum(
            sp.occ * float(coeffs[(sp.n, sp.kappa)] @ x2c_1e[sp.kappa].h_plus @ coeffs[(sp.n, sp.kappa)])
            for sp in config
        )
        e_ee = 0.0
        for i, si in enumerate(config):
            Pi = P_map[(si.n, si.kappa)]
            rho_i = Pi * Pi
            gi = si.capacity
            if si.occ > 1.0:
                f0 = float(np.dot(w, rho_i * grid.slater_potential(rho_i, 0)))
                ex = sum(
                    grant_c_sq(si.kappa, si.kappa, L)
                    * float(np.dot(w, rho_i * grid.slater_potential(rho_i, L)))
                    for L in range(2, int(round(2 * si.j)) + 1, 2)
                )
                e_ee += 0.5 * si.occ * (si.occ - 1.0) * (f0 - (gi / (gi - 1.0)) * ex)
            for j in range(i + 1, len(config)):
                sj = config[j]
                Pj = P_map[(sj.n, sj.kappa)]
                f0 = float(np.dot(w, rho_i * grid.slater_potential(Pj * Pj, 0)))
                rij = Pi * Pj
                ex = sum(
                    grant_c_sq(si.kappa, sj.kappa, L)
                    * float(np.dot(w, rij * grid.slater_potential(rij, L)))
                    for L in range(0, int(round(si.j + sj.j)) + 1)
                )
                e_ee += si.occ * sj.occ * (f0 - ex)
        e_tot = e_1e + e_ee
        err_norm = float(np.linalg.norm(np.concatenate(err_parts)))
        if it > 2 and abs(e_tot - prev_e) < tol and err_norm < 1e-7:
            break
        prev_e = e_tot
        fock_mix = diis.update(fock_2c, np.concatenate(err_parts))
        for k in kappas:
            ev, ec = np.linalg.eigh(fock_mix[k])
            for sp in config:
                if sp.kappa == k:
                    idx = sp.rad_index
                    coeffs[(sp.n, k)] = ec[:, idx].copy()
                    evals_map[(sp.n, k)] = float(ev[idx])
                    P_map[(sp.n, k)] = ec[:, idx] @ bases[k].P_orth

    return e_tot, evals_map, x2c_1e


def fine_structure_doublet_cm(
    z: int,
    cfg_low: list[SubshellSpec],
    cfg_high: list[SubshellSpec],
    *,
    breit_mode: BreitMode = "scf",
    nuclear_model: NuclearModel = "point",
    n_basis: int = 34,
    n_panels: int = 44,
) -> dict[str, float]:
    """Compute relativistic ``ΔSCF`` fine-structure splitting (``cm⁻¹``) for a doublet.

    Returns total DC, Gaunt, Gauge (Fokker retardation), and full DCB splittings in ``cm⁻¹``,
    along with the converged :class:`DHFResult` energies.
    """
    cd = load_codata()
    ha_to_cm = 2.0 * cd.rydberg_cm  # 1 Ha = 2 R_∞ in cm^-1 (infinite nuclear mass)
    res_lo = solve_dhf(
        z, cfg_low, breit_mode=breit_mode, nuclear_model=nuclear_model,
        n_basis=n_basis, n_panels=n_panels, compute_x2c=False,
    )
    res_hi = solve_dhf(
        z, cfg_high, breit_mode=breit_mode, nuclear_model=nuclear_model,
        n_basis=n_basis, n_panels=n_panels, compute_x2c=False,
        initial_fock=res_lo.fock_matrices,
    )
    d_dc = (res_hi.e_dc - res_lo.e_dc) * ha_to_cm
    d_gaunt = (res_hi.e_gaunt - res_lo.e_gaunt) * ha_to_cm
    d_gauge = (res_hi.e_gauge - res_lo.e_gauge) * ha_to_cm
    d_breit = (res_hi.e_breit - res_lo.e_breit) * ha_to_cm
    d_total = (res_hi.e_total - res_lo.e_total) * ha_to_cm
    return {
        "dc_cm": d_dc,
        "gaunt_cm": d_gaunt,
        "gauge_cm": d_gauge,
        "breit_cm": d_breit,
        "total_cm": d_total,
        "converged": float(res_lo.converged and res_hi.converged),
    }
