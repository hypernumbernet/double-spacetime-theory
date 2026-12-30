"""Electromagnetic--gravitational coupling, Route A/B/C benchmarks, 32D
``Cl(3,1) ⊗ R^2`` chiral mod-2 diagonalization, and Phase-1 standing-wave
clock differential simulation for ``papers/dst-antigravity.tex``.

Positive algebraic source: ``DoubleSpacetimeTheory/Algebra/ChiralMod2Coupling.lean``
(building on ``DoubleSpacetimeTheory/Algebra/WeakAlgebra.lean``).
Cross-checked in ``verify/test_antigravity.py``.
"""

from __future__ import annotations

from dataclasses import dataclass
import math

import numpy as np

from calc.constants import load_codata
from calc.weak_interaction import acomm, cl31_basis, comm, left_op, right_op

# Observational / geophysical reference inputs (distinct from CODATA 2018 SSOT)
G_SURF: float = 9.80665            # Standard gravity [m s^-2]
M_EARTH: float = 5.9722e24         # Earth mass [kg]
R_EARTH: float = 6.371e6           # Earth mean radius [m]
V_EW_EV: float = 246.22e9          # Electroweak Fermi VEV [eV]
M_RB87_U: float = 86.909180527     # 87Rb atomic mass [u]
M_SI28_U: float = 27.976926535     # 28Si atomic mass [u]


def eps0_codata() -> float:
    """Vacuum permittivity ``ε_0 = 1 / (μ_0 c^2)`` from CODATA 2018 SSOT."""
    cd = load_codata()
    return 1.0 / (cd.mu_0 * cd.c_light ** 2)


def u_earth() -> float:
    """Dimensionless Earth surface gravitational potential ``U_⊕ = G M_⊕ / (R_⊕ c^2)``."""
    cd = load_codata()
    return cd.G * M_EARTH / (R_EARTH * cd.c_light ** 2)


def energy_density_from_eV(energy_ev: float) -> float:
    """Compton energy density ``ρ_Λ = Λ^4 / (ħ c)^3`` [J m^-3] for ``Λ`` in eV."""
    cd = load_codata()
    e_j = energy_ev * cd.e_charge
    return float((e_j ** 4) / ((cd.hbar * cd.c_light) ** 3))


def eV_from_energy_density(rho_j_m3: float) -> float:
    """Inverse of :func:`energy_density_from_eV`: scale ``Λ`` [eV] from ``ρ`` [J m^-3]."""
    cd = load_codata()
    e_j = float((rho_j_m3 * ((cd.hbar * cd.c_light) ** 3)) ** 0.25)
    return e_j / cd.e_charge


# ==============================================================================
# 1. Route A: Phase-Biased Linear CPTP Dissipative Thrust
# ==============================================================================

@dataclass(frozen=True)
class RouteABenchmark:
    """Quantitative 1g cancellation benchmark for a linear CPTP dissipative channel."""

    label: str
    mass_kg: float
    recoil_mass_kg: float
    k_eff_inv_m: float
    gamma_tot_inv_s: float
    dp_min_n2_s: float
    p_heat_min_w: float
    p_em_w: float | None
    t_dot_cm_k_s: float


def route_a_from_k(
    label: str,
    mass_kg: float,
    k_eff_inv_m: float,
    *,
    recoil_mass_kg: float | None = None,
    accel_m_s2: float = G_SURF,
    include_em_power: bool = True,
) -> RouteABenchmark:
    """Evaluate Cauchy--Schwarz-saturated Route A quantities from ``k_eff``."""
    cd = load_codata()
    m_rec = mass_kg if recoil_mass_kg is None else recoil_mass_kg
    force = mass_kg * accel_m_s2
    gamma_tot = force / (cd.hbar * k_eff_inv_m)
    dp_min = (force ** 2) / gamma_tot
    p_heat = dp_min / (2.0 * m_rec)
    p_em = cd.c_light * force if include_em_power else None
    t_dot_cm = dp_min / (mass_kg * cd.k_b)
    return RouteABenchmark(
        label=label,
        mass_kg=mass_kg,
        recoil_mass_kg=m_rec,
        k_eff_inv_m=k_eff_inv_m,
        gamma_tot_inv_s=gamma_tot,
        dp_min_n2_s=dp_min,
        p_heat_min_w=p_heat,
        p_em_w=p_em,
        t_dot_cm_k_s=t_dot_cm,
    )


def route_a_from_gamma(
    label: str,
    mass_kg: float,
    gamma_tot_inv_s: float,
    *,
    recoil_mass_kg: float | None = None,
    accel_m_s2: float = G_SURF,
    include_em_power: bool = False,
) -> RouteABenchmark:
    """Evaluate Cauchy--Schwarz-saturated Route A quantities from ``Γ_tot``."""
    cd = load_codata()
    m_rec = mass_kg if recoil_mass_kg is None else recoil_mass_kg
    force = mass_kg * accel_m_s2
    k_eff = force / (cd.hbar * gamma_tot_inv_s)
    dp_min = (force ** 2) / gamma_tot_inv_s
    p_heat = dp_min / (2.0 * m_rec)
    p_em = cd.c_light * force if include_em_power else None
    t_dot_cm = dp_min / (mass_kg * cd.k_b)
    return RouteABenchmark(
        label=label,
        mass_kg=mass_kg,
        recoil_mass_kg=m_rec,
        k_eff_inv_m=k_eff,
        gamma_tot_inv_s=gamma_tot_inv_s,
        dp_min_n2_s=dp_min,
        p_heat_min_w=p_heat,
        p_em_w=p_em,
        t_dot_cm_k_s=t_dot_cm,
    )


def route_a_benchmarks() -> list[RouteABenchmark]:
    """Return the six 1g benchmarks of Table 1 in ``papers/dst-antigravity.tex``."""
    cd = load_codata()
    m_rb = M_RB87_U * cd.u_amu
    m_si = M_SI28_U * cd.u_amu
    gamma_compton_p = cd.mp * (cd.c_light ** 2) / cd.hbar
    n_nucleons_1kg = 1.0 / cd.mp

    return [
        route_a_from_k("87Rb atom (780 nm)", m_rb, 2.0 * math.pi / 780.0e-9),
        route_a_from_k("Nanoparticle, optical (1064 nm)", 1.0e-17, 2.0 * math.pi / 1064.0e-9),
        route_a_from_gamma(
            "Nanoparticle, 1 ms test", 1.0e-17, 1.0e3, include_em_power=False
        ),
        route_a_from_k(
            "1 kg 28Si, 1 um NIR", 1.0, 2.0 * math.pi / 1.0e-6, recoil_mass_kg=m_si
        ),
        route_a_from_k(
            "1 kg 28Si, 10 GHz MW",
            1.0,
            2.0 * math.pi * 10.0e9 / cd.c_light,
            recoil_mass_kg=m_si,
        ),
        route_a_from_gamma(
            "DST natural gravity (1 kg nucleons)",
            1.0,
            n_nucleons_1kg * gamma_compton_p,
            recoil_mass_kg=cd.mp,
            include_em_power=False,
        ),
    ]


# ==============================================================================
# 2. Route B: Cl(3,1) Faraday Bivector, Standing CP Rotor, and Channels B1 / B2
# ==============================================================================

def faraday_bivector(
    e_vec: np.ndarray,
    b_vec: np.ndarray,
    *,
    c_light: float | None = None,
) -> np.ndarray:
    """Real 4x4 ``Cl(3,1)`` Faraday bivector ``F = Σ (E_k/c) e_k e_0 - Σ B_k I (e_k e_0)``."""
    c_val = load_codata().c_light if c_light is None else c_light
    b = cl31_basis()
    bvs = (b.e1 @ b.e0, b.e2 @ b.e0, b.e3 @ b.e0)
    f_mat = np.zeros((4, 4), dtype=float)
    for k in range(3):
        f_mat += (float(e_vec[k]) / c_val) * bvs[k] - float(b_vec[k]) * (b.i_vol @ bvs[k])
    return f_mat


def standing_cp_fields(
    e0: float,
    kz: np.ndarray | float,
    wt: np.ndarray | float,
    sigma: float,
    *,
    c_light: float | None = None,
) -> tuple[np.ndarray, np.ndarray]:
    """Mirror-reflected circularly polarized standing wave ``(E, B)`` (``E=0`` at ``z=0``)."""
    c_val = load_codata().c_light if c_light is None else c_light
    kz_arr = np.asarray(kz, dtype=float)
    wt_arr = np.asarray(wt, dtype=float)
    zero = np.zeros_like(kz_arr + wt_arr, dtype=float)
    e_vec = np.stack(
        [
            2.0 * e0 * np.sin(kz_arr) * np.sin(wt_arr),
            -sigma * 2.0 * e0 * np.sin(kz_arr) * np.cos(wt_arr),
            zero,
        ],
        axis=-1,
    )
    b_vec = np.stack(
        [
            (-sigma * 2.0 * e0 / c_val) * np.cos(kz_arr) * np.sin(wt_arr),
            (2.0 * e0 / c_val) * np.cos(kz_arr) * np.cos(wt_arr),
            zero,
        ],
        axis=-1,
    )
    return e_vec, b_vec


def standing_lp_fields(
    e0: float,
    kz: np.ndarray | float,
    wt: np.ndarray | float,
    *,
    c_light: float | None = None,
) -> tuple[np.ndarray, np.ndarray]:
    """Control mirror-reflected linearly polarized standing wave matched to the same intensity."""
    c_val = load_codata().c_light if c_light is None else c_light
    kz_arr = np.asarray(kz, dtype=float)
    wt_arr = np.asarray(wt, dtype=float)
    zero = np.zeros_like(kz_arr + wt_arr, dtype=float)
    amp = 2.0 * math.sqrt(2.0) * e0
    e_vec = np.stack([amp * np.sin(kz_arr) * np.sin(wt_arr), zero, zero], axis=-1)
    b_vec = np.stack([zero, (amp / c_val) * np.cos(kz_arr) * np.cos(wt_arr), zero], axis=-1)
    return e_vec, b_vec


def channel_b1_standing_accel(
    wavelength_m: float,
    e0_v_m: float,
    xi_eff: float = 1.0,
) -> float:
    """Channel B1 field-equation backreaction acceleration ``|δa_z| = (2 G λ / c^2) ξ_eff ε_0 E_0^2``."""
    cd = load_codata()
    eps0 = eps0_codata()
    return (2.0 * cd.G * wavelength_m / (cd.c_light ** 2)) * xi_eff * eps0 * (e0_v_m ** 2)


def channel_b1_static_slab_accel(
    e_v_m: float,
    b_t: float,
    length_m: float,
    xi_eff: float = 1.0,
) -> float:
    """Channel B1 parallel static field slab acceleration ``2 π G L ξ_eff ε_0 (E B / c)``."""
    cd = load_codata()
    eps0 = eps0_codata()
    # From ∇^2 U = -(4πG/c^2) (ξ_eff/c^2) I_P, I_P = ε_0 c E B -> δa = c^2 |∂_z U| = 2π G L ξ_eff I_P / c^2
    i_p = eps0 * cd.c_light * e_v_m * b_t
    return (2.0 * math.pi * cd.G * length_m / (cd.c_light ** 2)) * xi_eff * i_p


def channel_b2_local_1g_delta_omega(wavelength_m: float, accel_m_s2: float = G_SURF) -> float:
    """Required ``|δΩ_chiral|`` for local acceleration ``a`` across standing-wave gradient ``2k = 4π/λ``."""
    cd = load_codata()
    return accel_m_s2 * wavelength_m / (4.0 * math.pi * (cd.c_light ** 2))


# ==============================================================================
# 3. Unified Route B x Route C: 32D Real Bimodule Cl(3,1) ⊗ R^2
# ==============================================================================

@dataclass(frozen=True)
class CoupledMod2Ops:
    """16D bimodule operators and 32D coupled ``Cl(3,1) ⊗ R^2`` operators."""

    alpha: tuple[np.ndarray, np.ndarray, np.ndarray]
    beta_d: np.ndarray
    gamma5: np.ndarray
    j3: np.ndarray
    z2: np.ndarray
    x2: np.ndarray
    j3_32: np.ndarray


def build_coupled_mod2_ops() -> CoupledMod2Ops:
    """Construct the exact real symmetric 16D/32D operators matching ``ChiralMod2Coupling.lean``."""
    b = cl31_basis()
    alpha = (left_op(b.e1 @ b.e0), left_op(b.e2 @ b.e0), left_op(b.e3 @ b.e0))
    beta_d = left_op(b.e0) @ right_op(b.b_dual)
    gamma5 = left_op(b.i_vol) @ right_op(b.b_dual)
    j3 = 0.5 * right_op(b.e0 @ b.e1 @ b.e2)
    z2 = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=float)
    x2 = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=float)
    j3_32 = np.kron(j3, np.eye(2))
    return CoupledMod2Ops(
        alpha=alpha,
        beta_d=beta_d,
        gamma5=gamma5,
        j3=j3,
        z2=z2,
        x2=x2,
        j3_32=j3_32,
    )


def build_hamiltonians_32d(
    c_om2: float,
    p_vec: np.ndarray,
    delta0: float,
    g_s: float,
    delta_vac: float,
    g_p: float,
) -> dict[str, np.ndarray]:
    """Assemble ``H_0``, ``H_mass``, ``H_int_I``, ``H_I``, ``H_vac``, ``H_int_II``, ``H_II``."""
    ops = build_coupled_mod2_ops()
    i16 = np.eye(16)
    i2 = np.eye(2)
    h_kin_16 = c_om2 * sum(float(p_vec[k]) * ops.alpha[k] for k in range(3))
    h_mass = delta0 * np.kron(ops.beta_d, ops.z2)
    h0 = np.kron(h_kin_16, i2) + h_mass
    h_int_i = g_s * np.kron(ops.beta_d, ops.x2)
    h_i = h_mass + h_int_i
    h_vac = delta_vac * np.kron(i16, ops.z2)
    h_int_ii = g_p * np.kron(ops.gamma5, ops.x2)
    h_ii = h0 + h_vac + h_int_ii
    return {
        "H0": h0,
        "H_mass": h_mass,
        "H_int_I": h_int_i,
        "H_I": h_i,
        "H_vac": h_vac,
        "H_int_II": h_int_ii,
        "H_II": h_ii,
    }


def mod2_rotation_32d(theta: float) -> np.ndarray:
    """Fractional rotation ``U(θ) = I_16 ⊗ exp(-i (θ/2) Y_2)`` on ``Cl(3,1) ⊗ R^2``."""
    c_half = math.cos(0.5 * theta)
    s_half = math.sin(0.5 * theta)
    rot2 = np.array([[c_half, -s_half], [s_half, c_half]], dtype=float)
    return np.kron(np.eye(16), rot2)


@dataclass(frozen=True)
class ScaleBenchmarkRow:
    """Mixing angle and effective time-factor shift for one characteristic rigidity scale."""

    label: str
    rho_ref_j_m3: float
    theta_cw_rad: float
    d_omega_cw: float
    theta_pw_rad: float
    d_omega_pw: float


def physical_scale_benchmarks(
    i_cw_w_m2: float = 1.0e12,
    i_pw_w_m2: float = 1.0e22,
    delta_jr_ev: float = 5.0e-3,
) -> list[ScaleBenchmarkRow]:
    """Compute the five energy-scale benchmarks of Table 3 in ``papers/dst-antigravity.tex``."""
    cd = load_codata()
    inv_cw = 4.0 * i_cw_w_m2 / cd.c_light
    inv_pw = 4.0 * i_pw_w_m2 / cd.c_light
    u_e = u_earth()

    m_e_ev = cd.me * (cd.c_light ** 2) / cd.e_charge
    m_p_ev = cd.mp * (cd.c_light ** 2) / cd.e_charge

    rho_me = energy_density_from_eV(m_e_ev)
    rho_mp = energy_density_from_eV(m_p_ev)
    rho_ew = energy_density_from_eV(V_EW_EV)
    rho_me_earth = rho_me * u_e
    rho_jr = energy_density_from_eV(2.0 * delta_jr_ev)

    specs = [
        ("Ch. I: Electron (m_e = 0.511 MeV)", rho_me),
        ("Ch. I: Nucleon (m_p = 938 MeV)", rho_mp),
        ("Electroweak rigidity (v_EW = 246.2 GeV)", rho_ew),
        ("Ch. II: Electron + Earth bias (m_e c^2 U_earth)", rho_me_earth),
        ("Solid-state JR / Weyl analog (2 Delta_JR = 10 meV)", rho_jr),
    ]

    rows: list[ScaleBenchmarkRow] = []
    for label, rho_ref in specs:
        r_cw = inv_cw / rho_ref
        r_pw = inv_pw / rho_ref
        th_cw = math.atan(r_cw)
        th_pw = math.atan(r_pw)
        d_om_cw = 0.5 * (r_cw ** 2) if r_cw < 1.0e-6 else (1.0 - math.cos(th_cw))
        d_om_pw = 0.5 * (r_pw ** 2) if r_pw < 1.0e-6 else (1.0 - math.cos(th_pw))
        rows.append(
            ScaleBenchmarkRow(
                label=label,
                rho_ref_j_m3=rho_ref,
                theta_cw_rad=th_cw,
                d_omega_cw=d_om_cw,
                theta_pw_rad=th_pw,
                d_omega_pw=d_om_pw,
            )
        )
    return rows


# ==============================================================================
# 4. Phase-1 Experimental Protocol: Clock Differential Systematic Budget & Reach
# ==============================================================================

@dataclass(frozen=True)
class ClockSystematicsConfig:
    """Parameters for an optical lattice clock / nuclear clock systematic budget."""

    name: str
    nu0_Hz: float
    wavelength_m: float
    I_cav_W_m2: float
    scalar_stark_raw_per_I: float
    magic_detuning_supp: float
    vector_stark_per_I: float
    tensor_stark_per_I: float
    hyperpol_per_I2: float
    rel_power_mismatch_RL: float
    ellipticity_err_rad: float
    pos_offset_m: float
    dual_zone_I_grad: float
    mF_avg_residual: float
    bbr_diff_RL_frac: float
    zeeman_quad_diff_RL: float
    allan_1s: float


def compute_systematic_budget(cfg: ClockSystematicsConfig) -> dict[str, tuple[float, float]]:
    """Compute raw vs 4-fold double-difference residual shifts ``(raw, residual)``."""
    k = 2.0 * math.pi / cfg.wavelength_m
    i_loc = 2.0 * cfg.I_cav_W_m2
    spatial_asym = math.hypot(cfg.dual_zone_I_grad, 2.0 * k * cfg.pos_offset_m)

    raw_scalar = cfg.scalar_stark_raw_per_I * i_loc
    res_scalar = raw_scalar * cfg.magic_detuning_supp * cfg.rel_power_mismatch_RL * spatial_asym

    raw_vector = cfg.vector_stark_per_I * i_loc
    res_vector = raw_vector * cfg.mF_avg_residual * spatial_asym

    raw_tensor = cfg.tensor_stark_per_I * i_loc
    res_tensor = (
        raw_tensor
        * math.hypot(cfg.rel_power_mismatch_RL, 2.0 * (cfg.ellipticity_err_rad ** 2))
        * spatial_asym
    )

    raw_hyper = cfg.hyperpol_per_I2 * (i_loc ** 2)
    res_hyper = raw_hyper * (2.0 * cfg.rel_power_mismatch_RL) * spatial_asym

    raw_bbr = cfg.bbr_diff_RL_frac
    res_bbr = cfg.bbr_diff_RL_frac * 1.0e-2

    raw_zeeman = cfg.zeeman_quad_diff_RL
    res_zeeman = cfg.zeeman_quad_diff_RL * cfg.mF_avg_residual * 1.0e-1

    return {
        "Scalar AC Stark (magic + R-L + A-B)": (raw_scalar, res_scalar),
        "Vector AC Stark (+/-mF + A-B sign flip)": (raw_vector, res_vector),
        "Tensor AC Stark (R-L + ellipticity + A-B)": (raw_tensor, res_tensor),
        "Hyperpolarizability (I^2, R-L + A-B)": (raw_hyper, res_hyper),
        "Differential BBR heating (A-B common mode)": (raw_bbr, res_bbr),
        "Residual quadratic Zeeman shift": (raw_zeeman, res_zeeman),
    }


def total_systematic_floor(cfg: ClockSystematicsConfig) -> float:
    """Quadrature sum of residual fractional shifts after the 4-fold DD protocol."""
    budget = compute_systematic_budget(cfg)
    return float(math.sqrt(sum(res ** 2 for _, res in budget.values())))


def default_clock_configs() -> dict[str, ClockSystematicsConfig]:
    """Return the three benchmark clock configurations (87Sr base/upgraded, 229Th)."""
    return {
        "sr_base": ClockSystematicsConfig(
            name="87Sr Multiplexed OLC (Baseline, I_cav = 10^10 W/m^2)",
            nu0_Hz=4.29228004229873e14,
            wavelength_m=813.428e-9,
            I_cav_W_m2=1.0e10,
            scalar_stark_raw_per_I=1.0e-22,
            magic_detuning_supp=1.0e-5,
            vector_stark_per_I=2.5e-26,
            tensor_stark_per_I=5.0e-27,
            hyperpol_per_I2=1.0e-38,
            rel_power_mismatch_RL=1.0e-4,
            ellipticity_err_rad=1.0e-3,
            pos_offset_m=1.0e-9,
            dual_zone_I_grad=5.0e-3,
            mF_avg_residual=1.0e-3,
            bbr_diff_RL_frac=1.0e-18,
            zeeman_quad_diff_RL=1.0e-18,
            allan_1s=4.0e-17,
        ),
        "sr_upg": ClockSystematicsConfig(
            name="87Sr High-Finesse Cavity OLC (Upgraded, I_cav = 10^12 W/m^2)",
            nu0_Hz=4.29228004229873e14,
            wavelength_m=813.428e-9,
            I_cav_W_m2=1.0e12,
            scalar_stark_raw_per_I=1.0e-22,
            magic_detuning_supp=1.0e-6,
            vector_stark_per_I=2.5e-26,
            tensor_stark_per_I=5.0e-27,
            hyperpol_per_I2=1.0e-38,
            rel_power_mismatch_RL=1.0e-5,
            ellipticity_err_rad=5.0e-4,
            pos_offset_m=5.0e-10,
            dual_zone_I_grad=1.0e-3,
            mF_avg_residual=1.0e-4,
            bbr_diff_RL_frac=5.0e-19,
            zeeman_quad_diff_RL=5.0e-19,
            allan_1s=2.0e-17,
        ),
        "th229": ClockSystematicsConfig(
            name="229Th:CaF2 Nuclear Clock in 1064 nm CP Cavity (I_cav = 10^12 W/m^2)",
            nu0_Hz=2.020407384335e15,
            wavelength_m=1064.0e-9,
            I_cav_W_m2=1.0e12,
            scalar_stark_raw_per_I=1.0e-27,
            magic_detuning_supp=1.0,
            vector_stark_per_I=1.0e-31,
            tensor_stark_per_I=1.0e-31,
            hyperpol_per_I2=1.0e-45,
            rel_power_mismatch_RL=1.0e-4,
            ellipticity_err_rad=1.0e-3,
            pos_offset_m=2.0e-9,
            dual_zone_I_grad=5.0e-3,
            mF_avg_residual=1.0e-2,
            bbr_diff_RL_frac=2.0e-18,
            zeeman_quad_diff_RL=1.0e-19,
            allan_1s=5.0e-17,
        ),
    }


@dataclass(frozen=True)
class PlatformSpec:
    """Platform specification for 95% CL exclusion reach evaluation."""

    name: str
    sector: str
    wavelength_m: float
    I_P_amp_J_m3: float
    allan_1s: float
    sys_floor_RL: float
    sys_floor_CPLP: float


@dataclass(frozen=True)
class PlatformReachResult:
    """95% CL bounds on ``|δΩ|``, ``Λ_dual``, and ``Δ_vac`` for one platform."""

    name: str
    sector: str
    i_p_j_m3: float
    sigma_stat: float
    sigma_rl: float
    bound_rl_95: float
    bound_cplp_95: float
    lambda_dual_min_ev: float
    delta_vac_min_ev: float
    ratio_to_earth_bias: float


def default_platforms() -> list[PlatformSpec]:
    """Build the four Phase-1 experimental platforms (A1, A2, B, C)."""
    cd = load_codata()
    eps0 = eps0_codata()
    cfgs = default_clock_configs()
    sr_base, sr_upg, th229 = cfgs["sr_base"], cfgs["sr_upg"], cfgs["th229"]
    sys_sr_base = total_systematic_floor(sr_base)
    sys_sr_upg = total_systematic_floor(sr_upg)
    sys_th = total_systematic_floor(th229)

    e0_mw = 3.0e7
    i_p_mw = 2.0 * eps0 * (e0_mw ** 2)

    return [
        PlatformSpec(
            name="A1: 87Sr OLC (10^10 W/m^2)",
            sector="electron",
            wavelength_m=sr_base.wavelength_m,
            I_P_amp_J_m3=4.0 * sr_base.I_cav_W_m2 / cd.c_light,
            allan_1s=sr_base.allan_1s,
            sys_floor_RL=sys_sr_base,
            sys_floor_CPLP=5.0 * sys_sr_base,
        ),
        PlatformSpec(
            name="A2: 87Sr Cavity (10^12 W/m^2)",
            sector="electron",
            wavelength_m=sr_upg.wavelength_m,
            I_P_amp_J_m3=4.0 * sr_upg.I_cav_W_m2 / cd.c_light,
            allan_1s=sr_upg.allan_1s,
            sys_floor_RL=sys_sr_upg,
            sys_floor_CPLP=5.0 * sys_sr_upg,
        ),
        PlatformSpec(
            name="B:  229Th Nuclear (10^12 W/m^2)",
            sector="nucleon",
            wavelength_m=th229.wavelength_m,
            I_P_amp_J_m3=4.0 * th229.I_cav_W_m2 / cd.c_light,
            allan_1s=th229.allan_1s,
            sys_floor_RL=sys_th,
            sys_floor_CPLP=2.0 * sys_th,
        ),
        PlatformSpec(
            name="C:  10 GHz SRF + OLC (30 MV/m)",
            sector="electron",
            wavelength_m=cd.c_light / 10.0e9,
            I_P_amp_J_m3=i_p_mw,
            allan_1s=4.0e-17,
            sys_floor_RL=2.0e-19,
            sys_floor_CPLP=5.0e-19,
        ),
    ]


def evaluate_platform_reach(
    platforms: list[PlatformSpec] | None = None,
    T_int_s: float = 1.0e5,
) -> list[PlatformReachResult]:
    """Compute 95% CL (1.96 sigma) exclusion bounds across platforms."""
    cd = load_codata()
    u_e = u_earth()
    lam_ce = cd.ell_compton
    lam_cp = cd.hbar / (cd.mp * cd.c_light)
    delta_vac_earth_e = (cd.me * (cd.c_light ** 2) / cd.e_charge) * u_e
    delta_vac_earth_p = (cd.mp * (cd.c_light ** 2) / cd.e_charge) * u_e

    specs = default_platforms() if platforms is None else platforms
    results: list[PlatformReachResult] = []
    for p in specs:
        sigma_stat = p.allan_1s / math.sqrt(T_int_s)
        sigma_rl = math.hypot(sigma_stat, p.sys_floor_RL)
        sigma_cplp = math.hypot(sigma_stat, p.sys_floor_CPLP)
        bound_rl = 1.96 * sigma_rl
        bound_cplp = 1.96 * sigma_cplp

        rho_dual_min = p.I_P_amp_J_m3 / bound_rl
        lambda_dual_min_ev = eV_from_energy_density(rho_dual_min)

        if p.sector == "electron":
            g_p_ev = ((lam_ce ** 3) * p.I_P_amp_J_m3) / cd.e_charge
            ref_earth = delta_vac_earth_e
        else:
            g_p_ev = ((lam_cp ** 3) * p.I_P_amp_J_m3) / cd.e_charge
            ref_earth = delta_vac_earth_p

        delta_vac_min_ev = g_p_ev / math.sqrt(2.0 * bound_cplp)
        results.append(
            PlatformReachResult(
                name=p.name,
                sector=p.sector,
                i_p_j_m3=p.I_P_amp_J_m3,
                sigma_stat=sigma_stat,
                sigma_rl=sigma_rl,
                bound_rl_95=bound_rl,
                bound_cplp_95=bound_cplp,
                lambda_dual_min_ev=lambda_dual_min_ev,
                delta_vac_min_ev=delta_vac_min_ev,
                ratio_to_earth_bias=delta_vac_min_ev / ref_earth,
            )
        )
    return results


def run_monte_carlo_campaign(
    n_cycles: int = 2500,
    cycle_duration_s: float = 40.0,
    allan_1s: float = 4.0e-17,
    injected_dOmega_RL: float = 0.0,
    seed: int = 20261230,
) -> dict[str, float]:
    """Simulate an interleaved R/L campaign with dual-zone ``kz_A = π/4, kz_B = 3π/4``."""
    rng = np.random.default_rng(seed)
    t_half = 0.5 * cycle_duration_s
    sigma_half = allan_1s / math.sqrt(t_half)

    t_cycles = np.arange(n_cycles, dtype=float) * cycle_duration_s
    drift_common = 1.0e-15 * (t_cycles / (n_cycles * cycle_duration_s)) + 2.0e-16 * np.sin(
        2.0 * math.pi * t_cycles / 3600.0
    )
    drift_diff_ab = 5.0e-18 * np.cos(2.0 * math.pi * t_cycles / 7200.0)

    dp_rl = 1.0e-4 + rng.normal(0.0, 5.0e-5, size=n_cycles)
    vec_common = 5.0e-19 * (1.0 + rng.normal(0.0, 0.02, size=n_cycles))
    grad_ab = 5.0e-3
    scalar_locked = 2.0e-17

    order_sign = rng.choice([-1.0, +1.0], size=n_cycles)
    intra_drift_diff = np.gradient(drift_diff_ab, t_cycles) * t_half * order_sign

    ya_r = (
        drift_common
        + 0.5 * drift_diff_ab
        + scalar_locked * (1.0 + 0.5 * dp_rl)
        + vec_common * (1.0 + 0.5 * grad_ab)
        + injected_dOmega_RL
        + rng.normal(0.0, sigma_half, size=n_cycles)
    )
    yb_r = (
        drift_common
        - 0.5 * drift_diff_ab
        + scalar_locked * (1.0 + 0.5 * dp_rl) * (1.0 - grad_ab)
        + vec_common * (1.0 - 0.5 * grad_ab)
        - injected_dOmega_RL
        + rng.normal(0.0, sigma_half, size=n_cycles)
    )
    ya_l = (
        drift_common
        + 0.5 * (drift_diff_ab + intra_drift_diff)
        + scalar_locked * (1.0 - 0.5 * dp_rl)
        - vec_common * (1.0 + 0.5 * grad_ab)
        - injected_dOmega_RL
        + rng.normal(0.0, sigma_half, size=n_cycles)
    )
    yb_l = (
        drift_common
        - 0.5 * (drift_diff_ab + intra_drift_diff)
        + scalar_locked * (1.0 - 0.5 * dp_rl) * (1.0 - grad_ab)
        - vec_common * (1.0 - 0.5 * grad_ab)
        + injected_dOmega_RL
        + rng.normal(0.0, sigma_half, size=n_cycles)
    )

    naive_rl = 0.5 * (ya_r - ya_l)
    naive_mean = float(np.mean(naive_rl))
    naive_se = float(np.std(naive_rl, ddof=1) / math.sqrt(n_cycles))

    dd_series = 0.25 * ((ya_r - yb_r) - (ya_l - yb_l))
    dd_mean = float(np.mean(dd_series))
    dd_se = float(np.std(dd_series, ddof=1) / math.sqrt(n_cycles))

    return {
        "T_total_s": float(n_cycles * cycle_duration_s),
        "injected": float(injected_dOmega_RL),
        "naive_mean": naive_mean,
        "naive_se": naive_se,
        "dd_mean": dd_mean,
        "dd_se": dd_se,
        "z_score": (dd_mean - injected_dOmega_RL) / dd_se,
        "snr": abs(dd_mean) / dd_se,
    }


# ==============================================================================
# 5. Relativistic Heavy Metals (Hg, Z=80), 199Hg Spin Cells & SC Collective Scaling
# ==============================================================================

# Observational condensed-matter & nuclear-spin inputs (distinct from CODATA 2018 SSOT)
RHO_HG_G_CM3: float = 13.534          # Liquid Hg density at 293 K [g cm^-3]
RHO_FE_G_CM3: float = 7.874           # Solid Fe density at 293 K [g cm^-3]
TC_HG_ELEMENTAL_K: float = 4.15       # Elemental Hg (Type-I) superconducting Tc [K]
HC_HG_ELEMENTAL_T: float = 41.1e-3    # Elemental Hg thermodynamic critical field Hc(0) [T]
TC_HG1223_K: float = 133.0            # HgBa2Ca2Cu3O_{8+delta} (Type-II) ambient-pressure Tc [K]
GAMMA_HG199_HZ_PER_T: float = 7.5901152e6  # 199Hg nuclear gyromagnetic ratio gamma/(2*pi) [Hz T^-1]
EDM_HG199_UPPER_E_CM: float = 7.4e-30      # Graner et al. (2016) 95% CL |d_Hg| upper limit [e cm]
EDM_HG199_E_FIELD_V_M: float = 1.0e6       # 10 kV/cm static electric field in 199Hg EDM stack [V m^-1]
EDM_HG199_B_FIELD_T: float = 1.5e-6        # 1.5 uT holding magnetic field in 199Hg EDM stack [T]


def flux_quantum_wb() -> float:
    """Superconducting magnetic flux quantum ``Φ_0 = h / (2 e)`` [Wb]."""
    cd = load_codata()
    return cd.h_planck / (2.0 * cd.e_charge)


@dataclass(frozen=True)
class RelativisticChiralEnhancement:
    """Bouchiat--Bouchiat relativistic ``Z^3 K_rel(Z α)`` chiral enhancement metrics."""

    symbol: str
    z_atomic: int
    a_mass: int
    z_alpha: float
    gamma_dirac: float
    k_rel_bouchiat: float
    z3_k_rel: float


def bouchiat_relativistic_enhancement(
    symbol: str,
    z_atomic: int,
    a_mass: int,
) -> RelativisticChiralEnhancement:
    """Compute Dirac ``γ_D = √(1 - (Zα)^2)`` and Bouchiat relativistic factor ``K_rel``.

    Uses the standard point-nucleus Dirac ``s_{1/2}-p_{1/2}`` enhancement factor
    ``K_rel = 4 / Γ(2γ_D + 1)^2 * (2 Z R_nuc / a_0)^{2(γ_D - 1)}`` with
    ``R_nuc = 1.2 fm * A^{1/3}``.
    """
    cd = load_codata()
    z_alpha = z_atomic * cd.alpha
    gamma_d = math.sqrt(1.0 - z_alpha ** 2)
    r_nuc = 1.2e-15 * (a_mass ** (1.0 / 3.0))
    k_rel = (
        4.0 / (math.gamma(2.0 * gamma_d + 1.0) ** 2)
        * ((2.0 * z_atomic * r_nuc / cd.a0) ** (2.0 * (gamma_d - 1.0)))
    )
    return RelativisticChiralEnhancement(
        symbol=symbol,
        z_atomic=z_atomic,
        a_mass=a_mass,
        z_alpha=z_alpha,
        gamma_dirac=gamma_d,
        k_rel_bouchiat=k_rel,
        z3_k_rel=(z_atomic ** 3) * k_rel,
    )


def heavy_metal_chiral_table() -> list[RelativisticChiralEnhancement]:
    """Compare relativistic ``Z^3 K_rel`` chiral enhancement across Si, Sr, Hg, and Th."""
    return [
        bouchiat_relativistic_enhancement("Si", 14, 28),
        bouchiat_relativistic_enhancement("Sr", 38, 87),
        bouchiat_relativistic_enhancement("Hg", 80, 199),
        bouchiat_relativistic_enhancement("Th", 90, 229),
    ]


def mercury_null_baseline() -> dict[str, float]:
    """Verify DST null-baseline numbers for classical ambient liquid mercury."""
    cd = load_codata()
    z_hs_max = math.floor(2.0 / (math.pi * cd.alpha))
    u_e_atomic = cd.ell_q / 1.0e-10  # at r = 1 Angstrom
    return {
        "ell_q_m": cd.ell_q,
        "u_e_at_1_angstrom": u_e_atomic,
        "z_herbst_salpeter_max": float(z_hs_max),
        "hg_density_ratio_to_fe": RHO_HG_G_CM3 / RHO_FE_G_CM3,
        "hg_z_alpha": 80.0 * cd.alpha,
    }


@dataclass(frozen=True)
class Hg199CellReach:
    """Quantitative sensitivity of a ``199Hg`` nuclear-spin cell in a CP standing wave."""

    larmor_freq_hz: float
    delta_nu_min_hz: float
    delta_e_min_ev: float
    frac_larmor_min: float
    ip_static_edm_j_m3: float
    ip_srf_cp_j_m3: float
    ip_boost_factor: float
    g_p_nucleon_ev: float
    g_p_electron_ev: float
    delta_vac_nucleon_direct_ev: float
    delta_vac_transfer_lo_ev: float   # eps_HF = 1e-4
    delta_vac_transfer_hi_ev: float   # eps_HF = 1e-2


def hg199_edm_cell_benchmarks(
    e0_srf_v_m: float = 3.0e7,
    eps_hf_lo: float = 1.0e-4,
    eps_hf_hi: float = 1.0e-2,
) -> Hg199CellReach:
    """Evaluate Theme 1: ``199Hg`` EDM cell sensitivity under static vs 10 GHz SRF CP fields."""
    cd = load_codata()
    eps0 = eps0_codata()
    nu_l = GAMMA_HG199_HZ_PER_T * EDM_HG199_B_FIELD_T

    # Spin-1/2 EDM splitting Delta E = 2 * d * E -> Delta nu = 2 * d * E / h
    d_e_m = EDM_HG199_UPPER_E_CM * 1.0e-2  # [e m]
    delta_e_ev = 2.0 * d_e_m * EDM_HG199_E_FIELD_V_M  # [eV]
    h_ev_s = cd.h_planck / cd.e_charge
    delta_nu_min = delta_e_ev / h_ev_s
    frac_larmor = delta_nu_min / nu_l

    ip_static = eps0 * cd.c_light * EDM_HG199_E_FIELD_V_M * EDM_HG199_B_FIELD_T
    ip_srf = 2.0 * eps0 * (e0_srf_v_m ** 2)

    lam_cp = cd.hbar / (cd.mp * cd.c_light)
    lam_ce = cd.ell_compton
    g_p_p_ev = ((lam_cp ** 3) * ip_srf) / cd.e_charge
    g_p_e_ev = ((lam_ce ** 3) * ip_srf) / cd.e_charge

    # Quadratic Channel-II direct spin splitting: Delta E = g_P^2 / Delta_vac <= delta_e_ev
    dvac_p = (g_p_p_ev ** 2) / delta_e_ev
    dvac_lo = ((eps_hf_lo * g_p_e_ev) ** 2) / delta_e_ev
    dvac_hi = ((eps_hf_hi * g_p_e_ev) ** 2) / delta_e_ev

    return Hg199CellReach(
        larmor_freq_hz=nu_l,
        delta_nu_min_hz=delta_nu_min,
        delta_e_min_ev=delta_e_ev,
        frac_larmor_min=frac_larmor,
        ip_static_edm_j_m3=ip_static,
        ip_srf_cp_j_m3=ip_srf,
        ip_boost_factor=ip_srf / ip_static,
        g_p_nucleon_ev=g_p_p_ev,
        g_p_electron_ev=g_p_e_ev,
        delta_vac_nucleon_direct_ev=dvac_p,
        delta_vac_transfer_lo_ev=dvac_lo,
        delta_vac_transfer_hi_ev=dvac_hi,
    )


def standing_wave_spatial_form_factor(
    wavelength_m: float,
    z0_m: float,
    thickness_m: float,
) -> float:
    """Exact spatial average ``(1/L) ∫_{z0}^{z0+L} sin(2kz) dz`` of ``I_P(z)`` across a slab."""
    k = 2.0 * math.pi / wavelength_m
    if thickness_m == 0.0:
        return math.sin(2.0 * k * z0_m)
    # Integral of sin(2kz) from z0 to z0+L is [cos(2kz0) - cos(2k(z0+L))] / (2k)
    # = sin(kL) * sin(k(2z0 + L)) / k
    return (math.sin(k * thickness_m) * math.sin(k * (2.0 * z0_m + thickness_m))) / (k * thickness_m)


@dataclass(frozen=True)
class CollectiveScalingRow:
    """Superconducting Cooper-pair collective scaling row for ``Δ_vac^{(N)} = N^α Δ_vac^{(1)}``."""

    regime: str
    alpha_bias: float
    theta_enhancement: float
    phase_rate_enhancement: float
    collective_gap_enhancement: float


def superconducting_collective_scaling(
    n_pairs: float = 1.0e15,
    f_geo: float = 1.0,
) -> list[CollectiveScalingRow]:
    """Evaluate Theme 2: collective scaling across extensive, boundary, and single-mode biases."""
    regimes = [
        ("Extensive local bias (alpha = 1)", 1.0),
        ("JR boundary / surface bias (alpha = 2/3)", 2.0 / 3.0),
        ("Single topological mode (alpha = 0)", 0.0),
    ]
    rows: list[CollectiveScalingRow] = []
    for label, alpha in regimes:
        # tan(theta_N) / tan(theta_1) = (N * f_geo) / N^alpha = f_geo * N^(1 - alpha)
        theta_enh = abs(f_geo) * (n_pairs ** (1.0 - alpha))
        # Collective energy splitting scales as N^alpha (small-angle) and phase readout as N
        gap_enh = n_pairs ** alpha
        phase_enh = n_pairs * (abs(f_geo) ** 2) * (n_pairs ** (1.0 - alpha))
        rows.append(
            CollectiveScalingRow(
                regime=label,
                alpha_bias=alpha,
                theta_enhancement=theta_enh,
                phase_rate_enhancement=phase_enh,
                collective_gap_enhancement=gap_enh,
            )
        )
    return rows


def vortex_lattice_density(b_field_t: float) -> float:
    """Abrikosov quantized flux-vortex areal density ``n_v = B / Φ_0`` [m^-2]."""
    return b_field_t / flux_quantum_wb()


# ==============================================================================
# 6. Bichromatic / Co-Helicity CP Rotors & Resonant Open-Quantum-System Dynamics
# ==============================================================================

def cohelicity_cp_fields(
    e1: float,
    e2: float,
    phi1: np.ndarray | float,
    phi2: np.ndarray | float,
    sigma: float,
    *,
    c_light: float | None = None,
) -> tuple[np.ndarray, np.ndarray]:
    """Counter-propagating co-helicity CP waves (``+z`` phase ``φ_1``, ``-z`` phase ``φ_2``).

    For equal frequencies (``φ_1 = ωt - kz``, ``φ_2 = ωt + kz``), ``φ_1 + φ_2 = 2ωt``
    eliminates ``kz`` identically, achieving bulk spatial form factor ``F_geo = 1``.
    """
    c_val = load_codata().c_light if c_light is None else c_light
    p1 = np.asarray(phi1, dtype=float)
    p2 = np.asarray(phi2, dtype=float)
    zero = np.zeros_like(p1 + p2, dtype=float)
    e_vec = np.stack(
        [
            e1 * np.cos(p1) + e2 * np.cos(p2),
            sigma * e1 * np.sin(p1) - sigma * e2 * np.sin(p2),
            zero,
        ],
        axis=-1,
    )
    b_vec = np.stack(
        [
            (-sigma * e1 * np.sin(p1) - sigma * e2 * np.sin(p2)) / c_val,
            (e1 * np.cos(p1) - e2 * np.cos(p2)) / c_val,
            zero,
        ],
        axis=-1,
    )
    return e_vec, b_vec


def opposite_helicity_cp_fields(
    e1: float,
    e2: float,
    phi1: np.ndarray | float,
    phi2: np.ndarray | float,
    sigma: float,
    *,
    c_light: float | None = None,
) -> tuple[np.ndarray, np.ndarray]:
    """Bichromatic opposite-helicity counter-propagating CP waves driven by ``φ_1 - φ_2``."""
    c_val = load_codata().c_light if c_light is None else c_light
    p1 = np.asarray(phi1, dtype=float)
    p2 = np.asarray(phi2, dtype=float)
    zero = np.zeros_like(p1 + p2, dtype=float)
    e_vec = np.stack(
        [
            e1 * np.cos(p1) + e2 * np.cos(p2),
            sigma * e1 * np.sin(p1) + sigma * e2 * np.sin(p2),
            zero,
        ],
        axis=-1,
    )
    b_vec = np.stack(
        [
            (-sigma * e1 * np.sin(p1) + sigma * e2 * np.sin(p2)) / c_val,
            (e1 * np.cos(p1) - e2 * np.cos(p2)) / c_val,
            zero,
        ],
        axis=-1,
    )
    return e_vec, b_vec


def resonant_earth_electron_frequency() -> tuple[float, float, float]:
    """Return ``(Δ_vac [eV], ν_res [Hz], λ_res [m])`` for ``Δ_vac = m_e c^2 U_⊕``.

    For equal-frequency co-helicity counter-propagating CP waves, the pseudoscalar
    drive oscillates at ``2ω``, so resonance ``2ω = 2 Δ_vac / ħ`` fixes ``ν = Δ_vac / h``.
    """
    cd = load_codata()
    dvac_ev = (cd.me * (cd.c_light ** 2) / cd.e_charge) * u_earth()
    nu_res_hz = (dvac_ev * cd.e_charge) / cd.h_planck
    lam_res_m = cd.c_light / nu_res_hz
    return dvac_ev, nu_res_hz, lam_res_m


@dataclass(frozen=True)
class ResonantDriveBenchmark:
    """Open-quantum-system RWA resonant Channel II drive metrics at ``Δ_vac = m_e c^2 U_⊕``."""

    label: str
    intensity_w_m2: float
    t1_s: float
    t2_s: float
    rabi_freq_rad_s: float
    saturation_s: float
    delta_omega_res: float
    delta_omega_dc: float
    resonant_gain: float
    p_diss_per_electron_w: float
    p_diss_1kg_si_w: float


def resonant_channel_ii_benchmarks() -> list[ResonantDriveBenchmark]:
    """Evaluate resonant co-helicity W-band (86.01 GHz) drive vs static DC Channel II."""
    cd = load_codata()
    dvac_ev, _, _ = resonant_earth_electron_frequency()
    dvac_j = dvac_ev * cd.e_charge
    # Number of electrons in 1 kg of 28Si (14 electrons per 28Si atom)
    n_elec_1kg_si = 14.0 / (M_SI28_U * cd.u_amu)

    specs = [
        ("W-band gyrotron (10^9 W/m^2, T1=T2=1 ms)", 1.0e9, 1.0e-3, 1.0e-3),
        ("W-band gyrotron (10^9 W/m^2, T1=T2=1 us)", 1.0e9, 1.0e-6, 1.0e-6),
        ("High-finesse cavity (10^12 W/m^2, T1=T2=1 ms)", 1.0e12, 1.0e-3, 1.0e-3),
        ("High-finesse cavity (10^12 W/m^2, T1=T2=1 ns)", 1.0e12, 1.0e-9, 1.0e-9),
    ]
    rows: list[ResonantDriveBenchmark] = []
    for label, i_las, t1, t2 in specs:
        i_p = 4.0 * i_las / cd.c_light
        g_p_j = (cd.ell_compton ** 3) * i_p
        omega_r = g_p_j / cd.hbar
        sat_s = (omega_r ** 2) * t1 * t2
        d_om_res = sat_s / (1.0 + sat_s)
        d_om_dc = 0.5 * ((g_p_j / dvac_j) ** 2)
        # Steady-state absorption rate per electron: (2 Δ_vac) * Γ_1 * ρ_11 = Δ_vac * Γ_1 * δΩ_res
        p_diss_e = dvac_j * (1.0 / t1) * d_om_res
        rows.append(
            ResonantDriveBenchmark(
                label=label,
                intensity_w_m2=i_las,
                t1_s=t1,
                t2_s=t2,
                rabi_freq_rad_s=omega_r,
                saturation_s=sat_s,
                delta_omega_res=d_om_res,
                delta_omega_dc=d_om_dc,
                resonant_gain=d_om_res / d_om_dc,
                p_diss_per_electron_w=p_diss_e,
                p_diss_1kg_si_w=n_elec_1kg_si * p_diss_e,
            )
        )
    return rows


def solve_non_rwa_lindblad_steady_state(
    delta_vac: float,
    g_p: float,
    gamma1: float,
    gamma_phi: float,
    *,
    t_relax_mult: float = 10.0,
    n_steps: int = 16000,
) -> tuple[float, float]:
    """Integrate the full non-RWA time-dependent Lindblad equation by RK4.

    Returns ``(<Z2>_ss_numerical, <Z2>_ss_rwa)`` for ``H(t) = Δ_vac σ_z + g_P sin(2 Δ_vac t) σ_x``.
    """
    wd = 2.0 * delta_vac
    gamma2 = 0.5 * gamma1 + gamma_phi
    sat_s = (g_p ** 2) / (gamma1 * gamma2)
    w_rwa = 1.0 / (1.0 + sat_s)

    sz = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)
    sx = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
    l1 = math.sqrt(gamma1) * np.array([[0.0, 1.0], [0.0, 0.0]], dtype=complex)
    l1_dag = l1.conj().T
    l1_dag_l1 = l1_dag @ l1
    lp = math.sqrt(0.5 * gamma_phi) * sz
    lp_sq = lp @ lp

    def rhs(t: float, rho: np.ndarray) -> np.ndarray:
        h = delta_vac * sz + g_p * math.sin(wd * t) * sx
        drho = -1j * (h @ rho - rho @ h)
        drho += l1 @ rho @ l1_dag - 0.5 * (l1_dag_l1 @ rho + rho @ l1_dag_l1)
        drho += lp @ rho @ lp - 0.5 * (lp_sq @ rho + rho @ lp_sq)
        return drho

    rho = np.array([[1.0, 0.0], [0.0, 0.0]], dtype=complex)
    t_end = t_relax_mult / gamma1
    dt = t_end / n_steps
    t = 0.0
    for _ in range(n_steps):
        k1 = rhs(t, rho)
        k2 = rhs(t + 0.5 * dt, rho + 0.5 * dt * k1)
        k3 = rhs(t + 0.5 * dt, rho + 0.5 * dt * k2)
        k4 = rhs(t + dt, rho + dt * k3)
        rho = rho + (dt / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
        t += dt
    w_num = float(np.real(np.trace(rho @ sz)))
    return w_num, w_rwa


# ==============================================================================
# 7. Full 3D Hybrid Channel I + II Spectrum & Ehrenfest Gravitational Shielding
# ==============================================================================

def hybrid_3d_eigenvalues_analytic(
    c_om2: float,
    p_vec: np.ndarray,
    delta0: float,
    delta_vac: float,
    g_s: float,
    g_p: float,
) -> np.ndarray:
    """Exact 32D Hybrid I+II eigenvalues ``±√((E_p ± √(Δ_vac^2 + g_P^2))^2 + g_S^2)``."""
    e_p = math.sqrt((c_om2 ** 2) * float(np.dot(p_vec, p_vec)) + delta0 ** 2)
    r_vac = math.hypot(delta_vac, g_p)
    e_pp = math.hypot(e_p + r_vac, g_s)
    e_pm = math.hypot(e_p - r_vac, g_s)
    return np.sort(np.repeat([-e_pp, -e_pm, +e_pm, +e_pp], 8))


def hybrid_ehrenfest_shielding_factor(
    delta0: float,
    delta_vac: float,
    g_s: float,
    g_p: float,
    *,
    branch_sign: int = -1,
) -> float:
    """Rest-frame Ehrenfest gravitational-response factor ``∂E/∂Δ_0`` on branch ``±``."""
    r_vac = math.hypot(delta_vac, g_p)
    eff_gap = delta0 + branch_sign * r_vac
    e_branch = math.hypot(eff_gap, g_s)
    if e_branch == 0.0:
        return 0.0
    return eff_gap / e_branch


# ==============================================================================
# 8. Many-Body mod-2 Exact Diagonalization: Bulk Stiffening vs Domain-Wall α = 0
# ==============================================================================

def _spin_op_on_site(op: np.ndarray, site: int, n_sites: int) -> np.ndarray:
    res = np.array([[1.0]], dtype=float)
    eye2 = np.eye(2, dtype=float)
    for j in range(n_sites):
        res = np.kron(res, op if j == site else eye2)
    return res


def many_body_bulk_stiffening(
    n_sites: int,
    delta_vac: float,
    g_p: float,
    j_lock: float,
) -> tuple[float, float, float]:
    """Exact diagonalization of periodic ``N``-site ferromagnetic ``mod 2`` chain.

    Returns ``(delta_omega_exact, delta_omega_pert, spectral_gap)`` where the perturbative
    single-flip prediction is ``0.5 * (g_P / (Δ_vac + 2 J))^2``.
    """
    sz = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=float)
    sx = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=float)
    z_ops = [_spin_op_on_site(sz, j, n_sites) for j in range(n_sites)]
    x_ops = [_spin_op_on_site(sx, j, n_sites) for j in range(n_sites)]

    h = -delta_vac * sum(z_ops) + g_p * sum(x_ops)
    if j_lock != 0.0:
        h = h - j_lock * sum(z_ops[j] @ z_ops[(j + 1) % n_sites] for j in range(n_sites))
    evals, evecs = np.linalg.eigh(h)
    gs = evecs[:, 0]
    z_avg = sum(z_ops) / float(n_sites)
    d_om_exact = 1.0 - float(gs.T @ z_avg @ gs)
    d_om_pert = 0.5 * ((g_p / (delta_vac + 2.0 * j_lock)) ** 2)
    return d_om_exact, d_om_pert, float(evals[1] - evals[0])


def many_body_tunnel_splitting(
    n_sites: int,
    g_p: float,
    j_lock: float,
) -> float:
    """Collective tunneling splitting ``ΔE_01`` between ``|0..0⟩`` and ``|1..1⟩`` at ``Δ_vac=0``."""
    sz = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=float)
    sx = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=float)
    z_ops = [_spin_op_on_site(sz, j, n_sites) for j in range(n_sites)]
    x_ops = [_spin_op_on_site(sx, j, n_sites) for j in range(n_sites)]
    h = g_p * sum(x_ops) - j_lock * sum(z_ops[j] @ z_ops[(j + 1) % n_sites] for j in range(n_sites))
    evals = np.linalg.eigvalsh(h)
    return float(evals[1] - evals[0])


def many_body_domain_wall_vs_bulk(
    n_sites: int,
    delta_vac: float,
    g_p: float,
    j_lock: float,
    h_pin: float = 50.0,
) -> tuple[float, float, float]:
    """Compare opposite-pinned 1D domain-wall response against same-pinned bulk.

    Returns ``(delta_z_domain_wall, delta_z_bulk, enhancement_ratio)``.
    """
    sz = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=float)
    sx = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=float)
    z_ops = [_spin_op_on_site(sz, j, n_sites) for j in range(n_sites)]
    x_ops = [_spin_op_on_site(sx, j, n_sites) for j in range(n_sites)]

    h_ising = -j_lock * sum(z_ops[j] @ z_ops[j + 1] for j in range(n_sites - 1))
    h_vac = -delta_vac * sum(z_ops)
    h_drv = g_p * sum(x_ops)
    z_tot = sum(z_ops)

    h_pin_dw = -h_pin * z_ops[0] + h_pin * z_ops[-1]
    _, v_dw0 = np.linalg.eigh(h_ising + h_pin_dw + h_vac)
    _, v_dw1 = np.linalg.eigh(h_ising + h_pin_dw + h_vac + h_drv)
    dz_dw = abs(float(v_dw1[:, 0].T @ z_tot @ v_dw1[:, 0]) - float(v_dw0[:, 0].T @ z_tot @ v_dw0[:, 0]))

    h_pin_bk = -h_pin * z_ops[0] - h_pin * z_ops[-1]
    _, v_bk0 = np.linalg.eigh(h_ising + h_pin_bk + h_vac)
    _, v_bk1 = np.linalg.eigh(h_ising + h_pin_bk + h_vac + h_drv)
    dz_bk = abs(float(v_bk1[:, 0].T @ z_tot @ v_bk1[:, 0]) - float(v_bk0[:, 0].T @ z_tot @ v_bk0[:, 0]))
    return dz_dw, dz_bk, dz_dw / max(1.0e-15, dz_bk)


# ==============================================================================
# 9. Ab-Initio 4-Component DHF (+ Fokker Breit, Gaussian Nucleus) Chiral Overlaps
# ==============================================================================

HA_TO_EV: float = 27.211386245988
G_I_HG199: float = 1.011771  # μ(199Hg)/I = +0.5058855 / (1/2) μ_N


def nuclear_rms_radius_fm(a_mass: int) -> float:
    """Empirical RMS nuclear charge radius ``R_rms = 0.836 A^{1/3} + 0.570`` [fm]."""
    return 0.836 * (a_mass ** (1.0 / 3.0)) + 0.570


def _gaussian_nuclear_density(r_au: np.ndarray, rms_fm: float) -> np.ndarray:
    cd = load_codata()
    r_rms_au = (rms_fm * 1.0e-15) / cd.a0
    eta = 1.5 / (r_rms_au ** 2)
    return ((eta / math.pi) ** 1.5) * np.exp(-eta * (r_au ** 2))


def _extract_dhf_orbital(res, grid, kappa: int, rad_idx: int) -> tuple[float, np.ndarray, np.ndarray]:
    basis = res.bases[kappa]
    evals, evecs = np.linalg.eigh(res.fock_matrices[kappa])
    pos = np.where(evals > -(res.c_light ** 2))[0]
    idx = pos[rad_idx]
    vec = evecs[:, idx]
    p_r = vec[:basis.n_L] @ basis.P_orth
    q_r = vec[basis.n_L:] @ basis.Q_orth
    norm = math.sqrt(float(np.sum(grid.w * (p_r ** 2 + q_r ** 2))))
    p_r /= norm
    q_r /= norm
    if p_r[5] < 0.0:
        p_r, q_r = -p_r, -q_r
    return float(evals[idx]), p_r, q_r


@dataclass(frozen=True)
class DHFChiralIonMetrics:
    """Ab-initio 4c-DHF (+ Fokker Breit, Gaussian finite nucleus) chiral metrics."""

    symbol: str
    z_atomic: int
    a_mass: int
    n_val: int
    e_ns_ha: float
    e_np12_ha: float
    delta_e_sp_ev: float
    psi0_sq_au: float
    w_chiral_nuc_au: float
    gamma5_global: float
    small_norm_sq: float


@dataclass(frozen=True)
class Hg199AbInitioTransfer:
    """Ab-initio 4c-DHF hyperfine benchmark and closed- vs open-shell transfer in 199Hg."""

    a_hf_hgp_ghz: float
    e_hf_hgp_ev: float
    delta_e_sp_hg0_ev: float
    delta_e_sp_hgp_ev: float
    gamma5_global_hg0: float
    gamma5_global_hgp: float
    eps_hf_open_ratio: float
    eps_hf_closed_est: float
    delta_vac_closed_srf_ev: float


def ab_initio_dhf_chiral_ion_series(
    *,
    n_basis: int = 32,
    n_panels: int = 42,
) -> tuple[list[DHFChiralIonMetrics], Hg199AbInitioTransfer]:
    """Run 4c-DHF (+ Breit, Gaussian nucleus) on ``Zn+, Sr+, Cd+, Hg+`` and neutral ``199Hg``."""
    from calc.dirac_hf import RadialGrid, SubshellSpec, closed_shell_config, solve_dhf

    cd = load_codata()
    mu_n_si = cd.e_charge * cd.hbar / (2.0 * cd.mp)
    pref_si = (cd.mu_0 / (4.0 * math.pi)) * (cd.e_charge * cd.c_light / (cd.a0 ** 2))

    ion_specs = [
        ("Zn+", 30, 67, 4),
        ("Sr+", 38, 87, 5),
        ("Cd+", 48, 111, 5),
        ("Hg+", 80, 199, 6),
    ]
    rows: list[DHFChiralIonMetrics] = []
    a_hf_hgp_ghz = 0.0
    g5_hgp = 0.0
    de_sp_hgp_ev = 0.0

    for sym, z_val, a_val, n_val in ion_specs:
        rms_fm = nuclear_rms_radius_fm(a_val)
        r0 = min(1.0e-7, 1.0e-6 / z_val)
        grid = RadialGrid.create(r_max=60.0, r0=r0, n_panels=n_panels, order=8)
        cfg0 = closed_shell_config(z_val)
        cfgp = [
            SubshellSpec(s.n, s.kappa, 1.0 if (s.n == n_val and s.kappa == -1) else s.occ)
            for s in cfg0
        ]
        res = solve_dhf(
            z_val, cfgp, nuclear_model="gaussian", rms_radius_fm=rms_fm,
            breit_mode="perturbative", n_basis=n_basis, n_panels=n_panels,
            r_max=60.0, compute_x2c=False,
        )
        orb_s = res.orbital(n_val, -1)
        e_p, p_p, q_p = _extract_dhf_orbital(res, grid, +1, n_val - 2)
        rho_nuc = _gaussian_nuclear_density(grid.r, rms_fm)
        w_ch = abs(float(np.sum(grid.w * rho_nuc * (orb_s.P * q_p - orb_s.Q * p_p))))
        g5_gl = abs(float(np.sum(grid.w * (orb_s.P * q_p - orb_s.Q * p_p))))
        psi0_sq = float(np.sum(grid.w * rho_nuc * (orb_s.P ** 2 + orb_s.Q ** 2)))
        de_sp_ev = (e_p - orb_s.energy) * HA_TO_EV
        rows.append(
            DHFChiralIonMetrics(
                symbol=sym,
                z_atomic=z_val,
                a_mass=a_val,
                n_val=n_val,
                e_ns_ha=orb_s.energy,
                e_np12_ha=e_p,
                delta_e_sp_ev=de_sp_ev,
                psi0_sq_au=psi0_sq,
                w_chiral_nuc_au=w_ch,
                gamma5_global=g5_gl,
                small_norm_sq=orb_s.small_norm_sq,
            )
        )
        if sym == "Hg+":
            int_pq = float(np.sum(grid.w * orb_s.P * orb_s.Q / (grid.r ** 2)))
            a_hf_hgp_ghz = abs(pref_si * (G_I_HG199 * mu_n_si) * (-8.0 / 3.0) * int_pq / cd.h_planck) / 1.0e9
            g5_hgp = g5_gl
            de_sp_hgp_ev = de_sp_ev

    # Neutral closed-shell 199Hg (6s^2 ^1S_0)
    rms_hg = nuclear_rms_radius_fm(199)
    grid_hg = RadialGrid.create(r_max=60.0, r0=min(1.0e-7, 1.0e-6 / 80), n_panels=n_panels, order=8)
    res_hg0 = solve_dhf(
        80, closed_shell_config(80), nuclear_model="gaussian", rms_radius_fm=rms_hg,
        breit_mode="perturbative", n_basis=n_basis, n_panels=n_panels,
        r_max=60.0, compute_x2c=False,
    )
    orb_6s0 = res_hg0.orbital(6, -1)
    e_6p0, p_6p0, q_6p0 = _extract_dhf_orbital(res_hg0, grid_hg, +1, 4)
    g5_hg0 = abs(float(np.sum(grid_hg.w * (orb_6s0.P * q_6p0 - orb_6s0.Q * p_6p0))))
    de_sp_hg0_ev = (e_6p0 - orb_6s0.energy) * HA_TO_EV

    e_hf_hgp_ev = (a_hf_hgp_ghz * 1.0e9) * cd.h_planck / cd.e_charge
    eps_open = e_hf_hgp_ev / de_sp_hgp_ev
    eps_closed = (e_hf_hgp_ev / de_sp_hg0_ev) * g5_hg0

    hg_bench = hg199_edm_cell_benchmarks()
    dvac_closed_ev = ((eps_closed * hg_bench.g_p_electron_ev) ** 2) / hg_bench.delta_e_min_ev

    transfer = Hg199AbInitioTransfer(
        a_hf_hgp_ghz=a_hf_hgp_ghz,
        e_hf_hgp_ev=e_hf_hgp_ev,
        delta_e_sp_hg0_ev=de_sp_hg0_ev,
        delta_e_sp_hgp_ev=de_sp_hgp_ev,
        gamma5_global_hg0=g5_hg0,
        gamma5_global_hgp=g5_hgp,
        eps_hf_open_ratio=eps_open,
        eps_hf_closed_est=eps_closed,
        delta_vac_closed_srf_ev=dvac_closed_ev,
    )
    return rows, transfer


def _print_summary() -> None:
    """Print complete numerical summary of all DST gravity-control benchmarks."""
    print("=== 1. Route A: 1g Cancellation Benchmarks (CODATA 2018) ===")
    for row in route_a_benchmarks():
        p_em_str = "---" if row.p_em_w is None else f"{row.p_em_w:.2e} W"
        print(
            f"  {row.label:36s} | k={row.k_eff_inv_m:.2e} | G={row.gamma_tot_inv_s:.2e} | "
            f"Dp={row.dp_min_n2_s:.2e} | P_heat={row.p_heat_min_w:.2e} W | P_EM={p_em_str} | "
            f"Tdot={row.t_dot_cm_k_s:.2e} K/s"
        )

    print("\n=== 2. Route B Channel B1 & B2 Benchmarks ===")
    print(f"  Channel B1 (MW cavity, 0.1 m, 30 MV/m): {channel_b1_standing_accel(0.1, 3.0e7):.2e} xi m/s^2")
    print(f"  Channel B1 (Static E=1e8, B=30 T, 1 m): {channel_b1_static_slab_accel(1.0e8, 30.0, 1.0):.2e} xi m/s^2")
    print(f"  Channel B2 (1 um local 1g |dOmega|):    {channel_b2_local_1g_delta_omega(1.0e-6):.2e}")

    print("\n=== 3. Unified Route B x C Scale Benchmarks (CW 10^12 vs PW 10^22 W/m^2) ===")
    for row in physical_scale_benchmarks():
        print(
            f"  {row.label:50s} | rho={row.rho_ref_j_m3:.2e} | "
            f"CW: {row.theta_cw_rad:.2e}/{row.d_omega_cw:.2e} | "
            f"PW: {row.theta_pw_rad:.2e}/{row.d_omega_pw:.2e}"
        )

    print("\n=== 4. Phase-1 Clock Systematic Floors & 95% CL Reach (T = 1e5 s) ===")
    for key, cfg in default_clock_configs().items():
        print(f"  {key:8s}: total 4-fold DD systematic floor = {total_systematic_floor(cfg):.2e}")
    for res in evaluate_platform_reach(T_int_s=1.0e5):
        print(
            f"  {res.name:34s} | |I_P|={res.i_p_j_m3:.2e} | 95% RL={res.bound_rl_95:.2e} | "
            f"Lambda_dual>{res.lambda_dual_min_ev:.2e} eV | "
            f"Delta_vac>{res.delta_vac_min_ev:.2e} eV ({res.ratio_to_earth_bias:.2e}x U_E)"
        )

    print("\n=== 5. Phase-1 Monte Carlo Campaign (2500 cycles, 1e5 s) ===")
    mc_null = run_monte_carlo_campaign(injected_dOmega_RL=0.0, seed=101)
    mc_inj = run_monte_carlo_campaign(injected_dOmega_RL=5.0 * mc_null["dd_se"], seed=202)
    print(
        f"  Null: naive={mc_null['naive_mean']:+.2e}+/-{mc_null['naive_se']:.2e}, "
        f"DD={mc_null['dd_mean']:+.2e}+/-{mc_null['dd_se']:.2e} (pull={mc_null['z_score']:+.2f}s)"
    )
    print(
        f"  5sig: true={mc_inj['injected']:+.2e}, "
        f"DD={mc_inj['dd_mean']:+.2e}+/-{mc_inj['dd_se']:.2e} "
        f"(SNR={mc_inj['snr']:.2f}, pull={mc_inj['z_score']:+.2f}s)"
    )

    print("\n=== 6. Relativistic Heavy Metals (Z=80 Hg), 199Hg Cell & SC Collective Scaling ===")
    hm_rows = heavy_metal_chiral_table()
    si_ref = hm_rows[0].z3_k_rel
    sr_ref = hm_rows[1].z3_k_rel
    for r in hm_rows:
        print(
            f"  {r.symbol:2s} (Z={r.z_atomic:2d}, A={r.a_mass:3d}) | Z*alpha={r.z_alpha:.4f} | "
            f"gamma_D={r.gamma_dirac:.4f} | K_rel={r.k_rel_bouchiat:.2f} | "
            f"Z^3*K_rel={r.z3_k_rel:.2e} ({r.z3_k_rel/si_ref:.1f}x Si, {r.z3_k_rel/sr_ref:.1f}x Sr)"
        )
    hg = hg199_edm_cell_benchmarks()
    print(
        f"  199Hg EDM cell: nu_L={hg.larmor_freq_hz:.2f} Hz, dnu={hg.delta_nu_min_hz:.2e} Hz, "
        f"dE={hg.delta_e_min_ev:.2e} eV, frac={hg.frac_larmor_min:.2e}"
    )
    print(
        f"  199Hg |I_P|: static EDM={hg.ip_static_edm_j_m3:.2e} vs 10GHz SRF={hg.ip_srf_cp_j_m3:.2e} "
        f"({hg.ip_boost_factor:.2e}x boost)"
    )
    print(
        f"  199Hg Delta_vac reach: bare nucleon={hg.delta_vac_nucleon_direct_ev:.2e} eV, "
        f"e-n transfer (1e-4..1e-2)={hg.delta_vac_transfer_lo_ev:.2e}..{hg.delta_vac_transfer_hi_ev:.2e} eV"
    )
    f_opt_bulk = abs(standing_wave_spatial_form_factor(1.0e-6, 0.0, 1.0e-2))
    f_srf_lobe = standing_wave_spatial_form_factor(load_codata().c_light / 10.0e9, 0.0, 7.5e-3)
    print(
        f"  Spatial form factor: 1cm bulk @ 1um <= {f_opt_bulk:.2e} (1/(kL)={1.0e-6/(2*math.pi*1e-2):.2e}) | "
        f"7.5mm lobe @ 10GHz = {f_srf_lobe:.4f}"
    )
    print(
        f"  Flux quantum Phi_0 = {flux_quantum_wb():.4e} Wb, "
        f"vortex density at 10 T = {vortex_lattice_density(10.0):.2e} m^-2"
    )
    for row in superconducting_collective_scaling():
        print(
            f"  {row.regime:42s} | theta_enh={row.theta_enhancement:.2e} | "
            f"gap_enh={row.collective_gap_enhancement:.2e}"
        )


if __name__ == "__main__":
    _print_summary()
