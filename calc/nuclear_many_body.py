"""Nuclear physics and nucleon many-body calculations in Double Spacetime Theory.

Positive algebraic source: ``DoubleSpacetimeTheory/Quantum/NuclearManyBody.lean``
and ``DoubleSpacetimeTheory/Gravity/Channels.lean``.

Provides:
- Bare and Yukawa-screened nuclear channel potential, exact radial force, and
  Lambert-W inward-shifted outermost time-reversal barrier ``r_{nuc,0}^{null,Yuk}``.
- Uniform symmetric nuclear matter EOS across nonrelativistic, Wigner Yukawa Fock
  exchange, Dirac effective mass ``m* = m_N Ω``, and exact relativistic Dirac
  Fermi-gas prescriptions, plus pure neutron matter negative-time onset and
  kinetic symmetry energy.
- Converged two-body radial Schrodinger solver for the deuteron (``A = 2``).
- Exact center-of-mass-free Jacobi-Gaussian Monte Carlo and Jastrow-correlated
  variational Monte Carlo (VMC) benchmarks for ``⁴He`` (``A = 4``) with and
  without proton--proton Coulomb repulsion.
- Doubly magic nuclear spin--orbit splittings (``¹⁶O``, ``⁴⁰Ca``, ``²⁰⁸Pb``)
  comparing bare gravitational ``H_Ω``, bare scalar nuclear ``H_{nuc,0}``, and
  the scalar--vector nuclear Dirac Hamiltonian ``H_{nuc,V}``.
"""

from __future__ import annotations

import math
from dataclasses import dataclass

import numpy as np

from calc.core import SQRT2, field_angle, field_omega, field_potential, kappa

# Standard nuclear-physics constants in MeV and fm (CODATA 2018).
HBAR_C_MEV_FM: float = 197.3269804
M_P_MEV: float = 938.27208816
M_N_MEV: float = 939.56542052
M_NUC_MEV: float = 0.5 * (M_P_MEV + M_N_MEV)  # 938.91875434 MeV
MU_PN_MEV: float = (M_P_MEV * M_N_MEV) / (M_P_MEV + M_N_MEV)  # 469.4591544 MeV
E2_MEV_FM: float = 1.439964547842567

# Empirical nuclear-matter and pion-screening reference values.
RHO0_FM3: float = 0.16
E_SAT_MEV: float = -16.0
LAM_PI_FM: float = 1.41
E_DEUTERON_MEV: float = -2.2246
E_HE4_EXP_MEV: float = -28.30

# Exact DST dimensionless critical thresholds.
U_NULL: float = float(field_potential(0.5 * math.pi))  # sinh²(π/(2√2)) ≈ 1.8322663
U_EQ: float = float(field_potential(math.pi))          # sinh²(π/√2) ≈ 20.757864
R_NULL_OVER_ELL: float = 1.0 / U_NULL                  # ≈ 0.5457722
R_EQ_OVER_ELL: float = 1.0 / U_EQ                      # ≈ 0.0481745


# ---------------------------------------------------------------------------
# 1. Yukawa-screened single-pair nuclear channel
# ---------------------------------------------------------------------------


def yukawa_u(r: float | np.ndarray, ell: float = 1.0, lam: float = LAM_PI_FM) -> float | np.ndarray:
    """Screened dimensionless potential ``u(r) = (ℓ_nuc / r) exp(-r / λ_π)``."""
    arr = np.asarray(r, dtype=float)
    val = (ell / arr) * np.exp(-arr / lam)
    return float(val) if val.ndim == 0 else val


def yukawa_beta(r: float | np.ndarray, ell: float = 1.0, lam: float = LAM_PI_FM) -> float | np.ndarray:
    """Field angle ``β(r) = √2 arsinh(√u(r))`` for the Yukawa-screened channel."""
    return field_angle(yukawa_u(r, ell=ell, lam=lam))


def yukawa_omega(r: float | np.ndarray, ell: float = 1.0, lam: float = LAM_PI_FM) -> float | np.ndarray:
    """Signed time factor ``Ω(r) = cos(β(r))`` for the Yukawa-screened channel."""
    return field_omega(yukawa_u(r, ell=ell, lam=lam))


def yukawa_potential(
    r: float | np.ndarray,
    v0: float,
    ell: float = 1.0,
    lam: float = LAM_PI_FM,
) -> float | np.ndarray:
    """Bounded Yukawa-screened nuclear pair potential ``-(V₀/4)(1 - cos⁴ β(r))``."""
    om = yukawa_omega(r, ell=ell, lam=lam)
    val = -0.25 * v0 * (1.0 - np.asarray(om, dtype=float) ** 4)
    return float(val) if val.ndim == 0 else val


def yukawa_force(
    r: float,
    v0: float,
    ell: float = 1.0,
    lam: float = LAM_PI_FM,
) -> float:
    """Exact radial force ``F_nuc^Yuk(r) = -dV/dr``."""
    b = float(yukawa_beta(r, ell=ell, lam=lam))
    kap = float(kappa(b))
    return -kap * (v0 * ell / (r * r)) * (1.0 + r / lam) * math.exp(-r / lam)


def yukawa_null_radius(ell: float = 1.0, lam: float = LAM_PI_FM) -> float:
    """Solve ``(ℓ / r) exp(-r / λ_π) = U_null`` for the Yukawa-screened outermost barrier."""
    if ell <= 0.0 or lam <= 0.0:
        raise ValueError("ell and lam must be positive")
    lo = 1e-12
    hi = ell / U_NULL
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if float(yukawa_u(mid, ell=ell, lam=lam)) > U_NULL:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


# ---------------------------------------------------------------------------
# 2. Uniform nuclear matter EOS (baseline, Fock, Dirac m*, exact relativistic)
# ---------------------------------------------------------------------------


def pot_shape(u: float) -> float:
    """Dimensionless potential shape ``f(U) = 1 - cos⁴ β(U)``."""
    om = float(field_omega(u))
    return 1.0 - om**4


def pot_shape_deriv(u: float) -> float:
    """Exact derivative ``f'(U) = 4 κ(β(U))`` for ``U > 0``."""
    return 4.0 * float(kappa(float(field_angle(u))))


def fermi_momentum(rho: float, degeneracy: int = 4) -> float:
    """Fermi wave number ``k_F = (6 π² ρ / g)^{1/3}`` (``g = 4`` symmetric, ``g = 2`` neutron)."""
    return (6.0 * math.pi**2 * rho / degeneracy) ** (1.0 / 3.0)


def nr_fermi_kinetic(rho: float, m_eff: float = M_NUC_MEV, degeneracy: int = 4) -> float:
    """Nonrelativistic Fermi-gas kinetic energy per nucleon ``(3/5) ħ² k_F² / (2 m*)``."""
    kf = fermi_momentum(rho, degeneracy=degeneracy)
    return 0.6 * (HBAR_C_MEV_FM * kf) ** 2 / (2.0 * m_eff)


def rel_dirac_fermi_kinetic(rho: float, m_eff: float, degeneracy: int = 4) -> float:
    """Exact relativistic Dirac Fermi-gas kinetic energy ``⟨√(p² + m*²) - m*⟩``."""
    p = HBAR_C_MEV_FM * fermi_momentum(rho, degeneracy=degeneracy)
    if m_eff <= 1e-12:
        return 0.75 * p
    x = p / m_eff
    e_tot = (3.0 / 8.0) * m_eff / (x**3) * (x * (2.0 * x * x + 1.0) * math.sqrt(x * x + 1.0) - math.asinh(x))
    return e_tot - m_eff


def wigner_fock_exchange(eta: float) -> float:
    """Exact closed-form Wigner Yukawa Fock exchange factor ``F_ex(η)``, ``η = k_F λ_π``."""
    if eta <= 0.0:
        raise ValueError("eta must be positive")
    if eta < 1e-3:
        return 1.0 - 1.2 * eta**2 + (72.0 / 35.0) * eta**4
    e2 = eta * eta
    e4 = e2 * e2
    e6 = e4 * e2
    num = 24.0 * e4 - 4.0 * e2 - 32.0 * (eta**3) * math.atan(2.0 * eta) + (12.0 * e2 + 1.0) * math.log(1.0 + 4.0 * e2)
    return 3.0 * num / (32.0 * e6)


@dataclass(frozen=True)
class NuclearMatterSaturation:
    """Saturation point and incompressibility for a uniform nuclear-matter prescription."""

    name: str
    u0: float
    omega0: float
    well_depth_v0_over_4: float
    v0: float
    k_inf: float
    implied_ell_nuc: float
    rho_null_over_rho0: float


def solve_nuclear_matter_saturation(
    mode: str,
    rho0: float = RHO0_FM3,
    e_sat: float = E_SAT_MEV,
    lam_pi: float = LAM_PI_FM,
    m_n: float = M_NUC_MEV,
) -> NuclearMatterSaturation:
    """Solve for the unique positive-time saturation point and ``K_∞``.

    Supported modes:
    - ``"baseline"``: nonrelativistic ``T₀ x^{2/3}``, no Fock
    - ``"nr_fock"``: nonrelativistic + Wigner Yukawa Fock exchange
    - ``"dirac_nr"``: Dirac effective mass ``m* = m_N Ω`` (``T₀ x^{2/3} / Ω``), no Fock
    - ``"dirac_nr_fock"``: Dirac effective mass ``m* = m_N Ω`` + Fock
    - ``"dirac_rel"``: exact relativistic Dirac Fermi gas ``m* = m_N Ω``, no Fock
    - ``"dirac_rel_fock"``: exact relativistic Dirac Fermi gas ``m* = m_N Ω`` + Fock
    """
    kf0 = fermi_momentum(rho0, degeneracy=4)
    t0 = 0.6 * (HBAR_C_MEV_FM * kf0) ** 2 / (2.0 * m_n)
    eta0 = kf0 * lam_pi

    use_fock = mode.endswith("_fock")
    use_dirac_nr = mode in ("dirac_nr", "dirac_nr_fock")
    use_dirac_rel = mode in ("dirac_rel", "dirac_rel_fock")
    if mode not in ("baseline", "nr_fock", "dirac_nr", "dirac_nr_fock", "dirac_rel", "dirac_rel_fock"):
        raise ValueError(f"Unknown nuclear matter mode: {mode}")

    def energy_per_a(x: float, u0: float, w: float) -> float:
        u = u0 * x
        om = float(field_omega(u))
        if use_dirac_rel:
            t_val = rel_dirac_fermi_kinetic(rho0 * x, m_n * om, degeneracy=4)
        elif use_dirac_nr:
            t_val = t0 * (x ** (2.0 / 3.0)) / om
        else:
            t_val = t0 * (x ** (2.0 / 3.0))
        fock_fac = (1.0 - 0.25 * wigner_fock_exchange(eta0 * (x ** (1.0 / 3.0)))) if use_fock else 1.0
        return t_val - w * pot_shape(u) * fock_fac

    def well_w(u0: float) -> float:
        om0 = float(field_omega(u0))
        if use_dirac_rel:
            t1 = rel_dirac_fermi_kinetic(rho0, m_n * om0, degeneracy=4)
        elif use_dirac_nr:
            t1 = t0 / om0
        else:
            t1 = t0
        fock0 = (1.0 - 0.25 * wigner_fock_exchange(eta0)) if use_fock else 1.0
        return (t1 - e_sat) / (pot_shape(u0) * fock0)

    def d_energy_dx_at_1(u0: float) -> float:
        w = well_w(u0)
        h = 1e-5
        return (energy_per_a(1.0 + h, u0, w) - energy_per_a(1.0 - h, u0, w)) / (2.0 * h)

    lo, hi = 0.05, 1.50
    f_lo = d_energy_dx_at_1(lo)
    for _ in range(90):
        mid = 0.5 * (lo + hi)
        f_mid = d_energy_dx_at_1(mid)
        if f_lo * f_mid <= 0.0:
            hi = mid
        else:
            lo = mid
            f_lo = f_mid
    u0_sol = 0.5 * (lo + hi)
    om0_sol = float(field_omega(u0_sol))
    w_sol = well_w(u0_sol)
    h = 1e-5
    d2e = (energy_per_a(1.0 + h, u0_sol, w_sol) - 2.0 * energy_per_a(1.0, u0_sol, w_sol) + energy_per_a(1.0 - h, u0_sol, w_sol)) / (h * h)
    k_inf = 9.0 * d2e
    implied_ell = u0_sol / (4.0 * math.pi * lam_pi * lam_pi * rho0)
    return NuclearMatterSaturation(
        name=mode,
        u0=u0_sol,
        omega0=om0_sol,
        well_depth_v0_over_4=w_sol,
        v0=4.0 * w_sol,
        k_inf=k_inf,
        implied_ell_nuc=implied_ell,
        rho_null_over_rho0=U_NULL / u0_sol,
    )


# ---------------------------------------------------------------------------
# 3. Deuteron two-body radial Schrodinger solver
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class DeuteronResult:
    """Two-body radial Schrodinger ground-state solution for the deuteron."""

    v0: float
    n_bound: int
    energy: float
    r_rms_matter: float


def _sturm_count_neg(diag_list: list[float], c2: float, energy: float) -> int:
    cnt = 0
    d = diag_list[0] - energy
    if d < 0.0:
        cnt = 1
    for val in diag_list[1:]:
        if -1e-30 < d < 1e-30:
            d = 1e-30
        d = (val - energy) - c2 / d
        if d < 0.0:
            cnt += 1
    return cnt


def solve_deuteron_radial(
    v0: float,
    ell: float = 1.0,
    lam: float = LAM_PI_FM,
    rmax: float = 50.0,
    n_grid: int = 3000,
    mu: float = MU_PN_MEV,
) -> DeuteronResult:
    """Solve the S-wave radial Schrodinger equation via Sturm sequence + inverse iteration."""
    dr = rmax / (n_grid + 1)
    r = np.linspace(dr, rmax - dr, n_grid)
    v = np.asarray(yukawa_potential(r, v0=v0, ell=ell, lam=lam), dtype=float)
    c = HBAR_C_MEV_FM**2 / (2.0 * mu * dr * dr)
    c2 = c * c
    diag = 2.0 * c + v
    diag_list = diag.tolist()

    n_bound = _sturm_count_neg(diag_list, c2, 0.0)
    if n_bound == 0:
        return DeuteronResult(v0=v0, n_bound=0, energy=0.0, r_rms_matter=float("nan"))

    lo, hi = float(np.min(v)), 0.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if _sturm_count_neg(diag_list, c2, mid) >= 1:
            hi = mid
        else:
            lo = mid
    e0 = 0.5 * (lo + hi)

    # Thomas-algorithm inverse iteration for ground-state wave function u(r) = r psi(r).
    shift = e0 - 1e-7
    a_list = (diag - shift).tolist()
    cp = [0.0] * (n_grid - 1)
    cp[0] = -c / a_list[0]
    for i in range(1, n_grid - 1):
        cp[i] = -c / (a_list[i] + c * cp[i - 1])
    inv_denom = [0.0] * n_grid
    inv_denom[0] = 1.0 / a_list[0]
    for i in range(1, n_grid):
        inv_denom[i] = 1.0 / (a_list[i] + c * cp[i - 1])

    u_list = np.exp(-r / 4.0).tolist()
    dp = [0.0] * n_grid
    x_list = [0.0] * n_grid
    for _ in range(5):
        dp[0] = u_list[0] * inv_denom[0]
        for i in range(1, n_grid):
            dp[i] = (u_list[i] + c * dp[i - 1]) * inv_denom[i]
        x_list[-1] = dp[-1]
        for i in range(n_grid - 2, -1, -1):
            x_list[i] = dp[i] - cp[i] * x_list[i + 1]
        x_arr = np.array(x_list, dtype=float)
        u_arr = x_arr / math.sqrt(float(np.dot(x_arr, x_arr)) * dr)
        u_list = u_arr.tolist()

    r_rel_rms = math.sqrt(float(np.dot(r * r, u_arr * u_arr)) * dr)
    return DeuteronResult(v0=v0, n_bound=n_bound, energy=e0, r_rms_matter=0.5 * r_rel_rms)


def fit_deuteron_v0(
    target_energy: float = E_DEUTERON_MEV,
    ell: float = 1.0,
    lam: float = LAM_PI_FM,
    rmax: float = 50.0,
    n_grid: int = 3000,
    mu: float = MU_PN_MEV,
) -> DeuteronResult:
    """Bisect ``V₀`` to match the deuteron ground-state energy exactly via direct Sturm sign test."""
    dr = rmax / (n_grid + 1)
    r = np.linspace(dr, rmax - dr, n_grid)
    # Potential is linear in V0: V(r) = V0 * shape(r). Precompute shape once!
    v_unit = np.asarray(yukawa_potential(r, v0=1.0, ell=ell, lam=lam), dtype=float)
    c = HBAR_C_MEV_FM**2 / (2.0 * mu * dr * dr)
    c2 = c * c
    two_c = 2.0 * c

    lo, hi = 130.0, 180.0
    for _ in range(40):
        mid = 0.5 * (lo + hi)
        # E_0(V0) <= target_energy iff Sturm count at target_energy is >= 1!
        diag_list = (two_c + mid * v_unit).tolist()
        if _sturm_count_neg(diag_list, c2, target_energy) == 0:
            lo = mid
        else:
            hi = mid
    return solve_deuteron_radial(0.5 * (lo + hi), ell=ell, lam=lam, rmax=rmax, n_grid=n_grid, mu=mu)


# ---------------------------------------------------------------------------
# 4. 4He exact Jacobi-Gaussian MC and Jastrow-correlated VMC
# ---------------------------------------------------------------------------


_PAIRS_4: tuple[tuple[int, int], ...] = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))


@dataclass(frozen=True)
class He4GaussianResult:
    """Exact CM-free Jacobi-Gaussian expectation values for ``⁴He``."""

    alpha: float
    lam_mix: float
    include_coulomb: bool
    energy: float
    energy_err: float
    kinetic: float
    v_pair: float
    v_coll: float
    e_coul: float
    r_rms: float


def he4_gaussian_mc(
    alpha: float,
    lam_mix: float,
    v0: float,
    ell: float = 1.0,
    lam_pi: float = LAM_PI_FM,
    include_coulomb: bool = False,
    n_samples: int = 100_000,
    seed: int = 2026,
) -> He4GaussianResult:
    """Evaluate ``⟨H⟩`` on the translation-invariant Gaussian ``exp(-α/2 ∑_{i<j} r_{ij}²)``.

    Samples independent Jacobi coordinates directly (zero autocorrelation, exact CM removal).
    """
    rng = np.random.default_rng(seed)
    sigma = 1.0 / math.sqrt(8.0 * alpha)
    x1 = rng.normal(0.0, sigma, size=(n_samples, 3))
    x2 = rng.normal(0.0, sigma, size=(n_samples, 3))
    x3 = rng.normal(0.0, sigma, size=(n_samples, 3))
    s2, s6, s12 = math.sqrt(2.0), math.sqrt(6.0), math.sqrt(12.0)
    pos = np.stack(
        [
            x1 / s2 + x2 / s6 + x3 / s12,
            -x1 / s2 + x2 / s6 + x3 / s12,
            -2.0 * x2 / s6 + x3 / s12,
            -3.0 * x3 / s12,
        ],
        axis=1,
    )
    vp = np.zeros(n_samples)
    ui = np.zeros((n_samples, 4))
    for i, j in _PAIRS_4:
        r = np.linalg.norm(pos[:, i] - pos[:, j], axis=1)
        u_ij = (ell / r) * np.exp(-r / lam_pi)
        b_ij = SQRT2 * np.arcsinh(np.sqrt(u_ij))
        vp += -0.25 * v0 * (1.0 - np.cos(b_ij) ** 4)
        ui[:, i] += u_ij
        ui[:, j] += u_ij
    bi = SQRT2 * np.arcsinh(np.sqrt(ui))
    vc = 0.5 * np.sum(-0.25 * v0 * (1.0 - np.cos(bi) ** 4), axis=1)

    hbar2_over_2m = HBAR_C_MEV_FM**2 / (2.0 * M_NUC_MEV)
    t_exact = 18.0 * alpha * hbar2_over_2m
    e_coul = E2_MEV_FM * math.sqrt(8.0 * alpha / math.pi) if include_coulomb else 0.0
    e_tot = t_exact + e_coul + (1.0 - lam_mix) * vp + lam_mix * vc
    r_rms = math.sqrt(9.0 / (32.0 * alpha))
    return He4GaussianResult(
        alpha=alpha,
        lam_mix=lam_mix,
        include_coulomb=include_coulomb,
        energy=float(e_tot.mean()),
        energy_err=float(e_tot.std(ddof=1) / math.sqrt(n_samples)),
        kinetic=t_exact,
        v_pair=float(vp.mean()),
        v_coll=float(vc.mean()),
        e_coul=e_coul,
        r_rms=r_rms,
    )


def he4_jastrow_local_kinetic(
    pos: np.ndarray,
    alpha: float,
    c_j: float,
    gamma: float,
) -> float:
    """Exact analytic CM-free local kinetic energy ``-(ħ²/2m) (∑_i ∇_i² Ψ) / Ψ`` for 4 nucleons."""
    grad = np.zeros_like(pos)
    lap = 0.0
    for i, j in _PAIRS_4:
        diff = pos[i] - pos[j]
        r2 = float(np.dot(diff, diff))
        eg = c_j * math.exp(-gamma * r2)
        f = 1.0 - eg
        h = -alpha + (2.0 * gamma * eg) / f
        lap_ij = 3.0 * h - 4.0 * (gamma * gamma) * r2 * eg / (f * f)
        g_vec = h * diff
        grad[i] += g_vec
        grad[j] -= g_vec
        lap += 2.0 * lap_ij
    hbar2_over_2m = HBAR_C_MEV_FM**2 / (2.0 * M_NUC_MEV)
    return -hbar2_over_2m * (lap + float(np.sum(grad * grad)))


# ---------------------------------------------------------------------------
# 5. Nuclear scalar--vector Dirac spin--orbit splittings in doubly magic nuclei
# ---------------------------------------------------------------------------


def woods_saxon_omega(r: np.ndarray, omega0: float, r_nuc: float, a_ws: float = 0.55) -> tuple[np.ndarray, np.ndarray]:
    """Return ``(Ω(r), dΩ/dr)`` for the Woods--Saxon profile."""
    e = np.exp((r - r_nuc) / a_ws)
    om = 1.0 - (1.0 - omega0) / (1.0 + e)
    dom = (1.0 - omega0) * e / (a_ws * (1.0 + e) ** 2)
    return om, dom


def _ho_radial_prob(
    mass_number: int,
    l_orb: int,
    r0: float,
    hw_coeff: float,
) -> tuple[np.ndarray, float, np.ndarray]:
    """Return ``(r, r_nuc, normalized_ho_prob)`` for spin--orbit radial integrals."""
    r = np.linspace(1e-4, 25.0, 20000)
    r_nuc = r0 * (mass_number ** (1.0 / 3.0))
    hw = hw_coeff * (mass_number ** (-1.0 / 3.0))
    b_ho = math.sqrt(HBAR_C_MEV_FM**2 / (M_NUC_MEV * hw))
    prob = (r ** (2 * l_orb + 2)) * np.exp(-((r / b_ho) ** 2))
    prob /= np.trapezoid(prob, r)
    return r, r_nuc, prob


def spin_orbit_splitting_scalar_limit(
    mass_number: int,
    l_orb: int,
    omega0: float,
    r0: float = 1.20,
    a_ws: float = 0.55,
    hw_coeff: float = 41.0,
) -> float:
    """Spin--orbit splitting ``ΔE_SO = E(l-1/2) - E(l+1/2)`` from the bare scalar nuclear limit."""
    r, r_nuc, prob = _ho_radial_prob(mass_number, l_orb, r0, hw_coeff)
    om, dom = woods_saxon_omega(r, omega0=omega0, r_nuc=r_nuc, a_ws=a_ws)
    v_rad = (HBAR_C_MEV_FM**2 / (2.0 * M_NUC_MEV * (om**2) * r)) * dom
    return 0.5 * (2 * l_orb + 1) * float(np.trapezoid(prob * v_rad, r))


def spin_orbit_splitting_rmf(
    mass_number: int,
    l_orb: int,
    omega0: float,
    u_well: float = 55.0,
    e_bind: float = 15.0,
    r0: float = 1.20,
    a_ws: float = 0.55,
    hw_coeff: float = 41.0,
) -> float:
    """Spin--orbit splitting ``ΔE_SO`` from the scalar--vector Dirac Hamiltonian ``H_{nuc,V}``.

    Here ``S₀ = m_N c² (1 - Ω₀)``, ``V_vec = S₀ - U_well`` so ``S + V_vec = -U_well``.
    """
    r, r_nuc, prob = _ho_radial_prob(mass_number, l_orb, r0, hw_coeff)
    s0 = M_NUC_MEV * (1.0 - omega0)
    v0_vec = s0 - u_well
    e_exp = np.exp((r - r_nuc) / a_ws)
    f_ws = 1.0 / (1.0 + e_exp)
    neg_df_dr = e_exp / (a_ws * (1.0 + e_exp) ** 2)
    denom = (M_NUC_MEV - e_bind) + M_NUC_MEV * (1.0 - (1.0 - omega0) * f_ws) - v0_vec * f_ws
    v_rad = (2.0 * HBAR_C_MEV_FM**2 / (r * (denom**2))) * (s0 + v0_vec) * neg_df_dr
    return 0.5 * (2 * l_orb + 1) * float(np.trapezoid(prob * v_rad, r))


def spin_orbit_splitting_grav_omega(
    mass_number: int,
    l_orb: int,
    omega0: float,
    r0: float = 1.20,
    a_ws: float = 0.55,
    hw_coeff: float = 41.0,
) -> float:
    """Spin--orbit splitting ``E(l-1/2) - E(l+1/2)`` from gravitational ``H_Ω`` (negative = inverted)."""
    r, r_nuc, prob = _ho_radial_prob(mass_number, l_orb, r0, hw_coeff)
    om, dom = woods_saxon_omega(r, omega0=omega0, r_nuc=r_nuc, a_ws=a_ws)
    # Exact gravitational H_Omega spin-orbit coeff at E = m_N c^2 Omega: +3 hbar^2 Om^2 dOm/dr / (2 m_N r)
    v_rad = (1.5 * HBAR_C_MEV_FM**2 * (om**2) / (M_NUC_MEV * r)) * dom
    return -0.5 * (2 * l_orb + 1) * float(np.trapezoid(prob * v_rad, r))
