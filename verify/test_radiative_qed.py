"""Verification suite for DST signed-time Green functions, radiation reaction,
ab initio Bethe logarithms, and four-component radiative QED self-energy /
vacuum polarization (``calc/radiative_qed.py``).

Cross-checks:
  * Exact SymPy algebraic/analytic identities matching
    ``DoubleSpacetimeTheory/Electromagnetism/RadiativeSelfEnergy.lean``
    (including negative-time ``Ω = cos β < 0`` sign reversal).
  * Dirac 1938 light-cone ``r → 0`` UV finiteness of ``G_rad`` and ALD ``2/3``.
  * Zero-temperature quantum FDT emergence of ``D_F = θ(ω) G_ret + θ(-ω) G_adv``
    and DDC ``1/2 + 1/2`` spontaneous emission (``A_{2p→1s}``) + ground-state stability.
  * Ab initio Coulomb--Sturmian Schwartz-integral Bethe logarithms against
    Drake & Swainson (1990) across all ``n <= 3`` states.
  * Smooth ``δ³``-free DST effective nuclear charge density ``ρ_eff = ∇² V_E / (4π)``,
    exact Gauss total charge conservation, and Bethe sum-rule convergence.
  * Hydrogenic 1-loop Lamb shifts (H ``2s-2p1/2``, H ``1s``, He+ ``2s-2p1/2``)
    against precision spectroscopy.
  * Smooth 4c DHF Uehling VP and 4c Schwinger AMM (``g - 2``) limits, ``A_{50}^{VP}``,
    high-Z relativistic enhancement, and Period 2--4 multi-electron fine structure vs NIST.
"""

from __future__ import annotations

import math

import numpy as np
import pytest
import sympy as sp

from calc.constants import load_codata
from calc.dirac_hf import (
    RadialGrid,
    SubshellSpec,
    p_electron_configs,
    p_hole_configs,
    solve_dhf,
)
from calc.radiative_qed import (
    BETHE_LOG_LITERATURE,
    amm_expectation_4c,
    bethe_logarithm,
    ddc_transition_rates,
    dst_bethe_sum_rule_1s,
    dst_effective_charge_density,
    eff_green,
    fdt_coth_weight,
    feynman_propagator_split,
    fine_structure_doublet_qed_cm,
    hydrogen_2p_1s_einstein_a_si,
    hydrogenic_lamb_shift,
    rad_green,
    retardation_expansion,
    schwinger_a_e,
    signed_time_damping,
    spherical_green_modes,
    sym_green,
    uehling_potential,
)
from verify.tolerances import assert_abs_close, assert_rel_close


def test_sympy_signed_time_green_and_ddc_identities() -> None:
    """Symbolic verification (real symbols) of Green-function decomposition,
    light-cone Taylor series, Kramers mass subtraction, DDC RR/AF split,
    and PV integral asymptotics (matching ``RadiativeSelfEnergy.lean``).
    """
    ret, adv, eta = sp.symbols("ret adv eta", real=True)
    g_sym = (ret + adv) / 2
    g_rad = (ret - adv) / 2
    g_eff = g_sym + eta * g_rad

    assert sp.simplify(g_eff.subs(eta, 0) - g_sym) == 0
    assert sp.simplify(g_eff.subs(eta, 1) - ret) == 0
    assert sp.simplify(g_eff.subs(eta, -1) - adv) == 0
    # Dual time reversal ret <-> adv flips g_rad and is equivalent to eta -> -eta
    assert sp.simplify(g_eff.subs({ret: adv, adv: ret}, simultaneous=True) - g_eff.subs(eta, -eta)) == 0

    # Light-cone frequency-space series: cos(w r / c)/r and sin(w r / c)/r
    w, r, c = sp.symbols("w r c", positive=True)
    sym_series = sp.series(sp.cos(w * r / c) / r, r, 0, 4).removeO()
    rad_series = sp.series(sp.sin(w * r / c) / r, r, 0, 4).removeO()
    assert sp.simplify(sym_series - (1 / r - w**2 * r / (2 * c**2) + w**4 * r**3 / (24 * c**4))) == 0
    assert sp.simplify(rad_series - (w / c - w**3 * r**2 / (6 * c**3))) == 0
    # 1/r singularity absent in rad_series: finite limit as r -> 0
    assert sp.limit(sp.sin(w * r / c) / r, r, 0) == w / c

    # Kramers mass renormalization + DDC RR/AF partial-fraction split
    w_ba, lam_cut = sp.symbols("w_ba Lambda", positive=True)
    bethe_kern = w / (w + w_ba) - 1
    assert sp.simplify(bethe_kern - (-w_ba / (w + w_ba))) == 0
    rr_kern = w_ba**2 / (w**2 - w_ba**2)
    af_kern = -(w * w_ba) / (w**2 - w_ba**2)
    assert sp.simplify(bethe_kern - (rr_kern + af_kern)) == 0

    # Exact principal-value integrals on (0, Lambda) for Lambda > w_ba:
    # PV ∫_0^Λ w_ba^2/(w^2 - w_ba^2) dw = (w_ba/2) ln((Λ - w_ba)/(Λ + w_ba)) -> 0 as Λ -> ∞
    # PV ∫_0^Λ (w w_ba)/(w^2 - w_ba^2) dw = (w_ba/2) ln((Λ^2 - w_ba^2)/w_ba^2) = w_ba ln(Λ/w_ba) + O(Λ^-2)
    pv_rr = (w_ba / 2) * sp.log((lam_cut - w_ba) / (lam_cut + w_ba))
    pv_af = (w_ba / 2) * sp.log((lam_cut**2 - w_ba**2) / w_ba**2)
    assert sp.limit(pv_rr, lam_cut, sp.oo) == 0
    assert sp.limit(pv_af - w_ba * sp.log(lam_cut / w_ba), lam_cut, sp.oo) == 0

    # Schwartz resolvent integrand O(k^-2) decay
    k, delta, kap = sp.symbols("k Delta kappa", positive=True)
    schw = k / (k + delta) - 1 + delta / (k + kap)
    assert sp.simplify(schw - delta * (delta - kap) / ((k + delta) * (k + kap))) == 0
    assert sp.simplify(sp.integrate(schw, (k, 0, sp.oo)) - delta * sp.log(delta / kap)) == 0

    # Leading 1-loop rational weights (in units of α (Zα)^4 m c^2 / (π n^3))
    assert sp.Rational(11, 18) + sp.Rational(1, 2) == sp.Rational(10, 9)
    assert sp.Rational(10, 9) - sp.Rational(4, 15) == sp.Rational(38, 45)
    assert sp.Rational(38, 45) == sp.Rational(4, 3) * sp.Rational(19, 30)
    assert sp.Rational(38, 45) - (-sp.Rational(1, 6)) == sp.Rational(91, 90)


def test_light_cone_uv_finiteness_and_beyond_breit_au() -> None:
    """Numerical check (atomic units) of Dirac 1938 UV finiteness ``|G_rad| <= |ω|/(4πc)``
    and accuracy of the quasistatic Breit ``O(ω^2)`` + beyond-Breit ``O(ω^4)`` series.
    """
    c_au = load_codata().alpha_inv
    omega = 0.375  # H 2p -> 1s transition frequency in Ha
    for r in (1e-6, 1e-4, 1e-2, 1.0, 10.0):
        g_sym, g_rad = spherical_green_modes(omega, r, c_au)
        assert abs(g_rad) <= abs(omega) / (4.0 * math.pi * c_au) + 1e-16
        terms = retardation_expansion(omega, r, c_au)
        # Sym expansion through O(ω^4) matches exact cos(ωr/c)/(4πr) to O((ωr/c)^6 / r)
        sym_approx = terms.static_coulomb + terms.breit_o2 + terms.beyond_breit_o4
        rad_approx = terms.rad_monopole_o1 + terms.rad_dipole_o3
        x = omega * r / c_au
        assert_abs_close(g_sym, sym_approx, abs_tol=(x**6) / (720.0 * 4.0 * math.pi * r) + 1e-15)
        assert_abs_close(g_rad, rad_approx, abs_tol=(x**5) / (120.0 * 4.0 * math.pi * r) + 1e-15)
    # Odd/even parity under omega -> -omega
    gs_p, gr_p = spherical_green_modes(omega, 1.0, c_au)
    gs_m, gr_m = spherical_green_modes(-omega, 1.0, c_au)
    assert_abs_close(gs_m, gs_p, abs_tol=1e-15)
    assert_abs_close(gr_m, -gr_p, abs_tol=1e-15)


def test_fdt_zero_temperature_feynman_propagator() -> None:
    """Zero-temperature complete-absorber FDT produces ``D_F = G_sym + i G_H^{(T=0)}``
    matching ``G_ret`` for ``ω > 0`` and ``G_adv`` for ``ω < 0``.
    """
    codata = load_codata()
    omega_ly_alpha = 2.0 * math.pi * 2.466061e15  # H Lyman-α angular frequency (rad/s)
    # At room temperature T = 300 K (ħω >> k_B T) and T -> 0+, coth -> sgn(ω)
    assert_abs_close(fdt_coth_weight(omega_ly_alpha, 300.0, codata), 1.0, abs_tol=1e-12)
    assert_abs_close(fdt_coth_weight(-omega_ly_alpha, 300.0, codata), -1.0, abs_tol=1e-12)
    assert_abs_close(fdt_coth_weight(omega_ly_alpha, 0.0, codata), 1.0, abs_tol=1e-15)
    assert_abs_close(fdt_coth_weight(-omega_ly_alpha, 0.0, codata), -1.0, abs_tol=1e-15)

    S, A = -1.73, 0.42
    for omega in (+2.5, -2.5):
        d_f, g_ret, g_adv, g_h0 = feynman_propagator_split(S, A, omega)
        assert_abs_close(g_h0, A, abs_tol=1e-15)
        assert_abs_close(d_f.real, S, abs_tol=1e-15)
        assert_abs_close(d_f.imag, A, abs_tol=1e-15)
        if omega > 0:
            assert d_f == g_ret
        else:
            assert d_f == g_adv
        # Average of ret and adv recovers real Fokker kernel S
        assert_abs_close(sym_green(g_ret.real, g_adv.real), S, abs_tol=1e-15)
        assert_abs_close(sym_green(g_ret.imag, g_adv.imag), 0.0, abs_tol=1e-15)
        assert_abs_close(eff_green(1.0, g_ret.imag, g_adv.imag), g_ret.imag, abs_tol=1e-15)
        assert_abs_close(eff_green(-1.0, g_ret.imag, g_adv.imag), g_adv.imag, abs_tol=1e-15)


def test_ddc_spontaneous_emission_and_ground_stability_si() -> None:
    """DDC ``1/2 + 1/2`` theorem: H ``2p → 1s`` Einstein ``A`` rate (SI s⁻¹) matches
    NIST ``6.2649 × 10⁸ s⁻¹``, while upward ``1s → 2p`` cancels identically to ``0``.
    """
    a_2p1s = hydrogen_2p_1s_einstein_a_si(reduced_mass=True)
    # NIST ASD H I Lyman-alpha A_ki = 6.2649e8 s^-1 (reduced-mass value ~6.26488e8 s^-1)
    assert_rel_close(a_2p1s, 6.26488e8, rel_tol=2e-4)

    g_rr_dn, g_af_dn, g_tot_dn = ddc_transition_rates(a_2p1s, +0.375)
    assert_rel_close(g_rr_dn, 0.5 * a_2p1s, rel_tol=1e-14)
    assert_rel_close(g_af_dn, 0.5 * a_2p1s, rel_tol=1e-14)
    assert_rel_close(g_tot_dn, a_2p1s, rel_tol=1e-14)

    g_rr_up, g_af_up, g_tot_up = ddc_transition_rates(a_2p1s, -0.375)
    assert g_rr_up < 0.0
    assert g_af_up > 0.0
    assert_abs_close(g_tot_up, 0.0, abs_tol=1e-15)


def test_signed_time_damping_reversal_across_null_barriers() -> None:
    """DST signed-time factor ``Ω = cos β`` reverses coordinate radiative damping across
    every negative-time layer ``(π/2, 3π/2)``, matching absorber flip ``η → -η``.
    """
    gamma_0 = 1.0
    # Positive-time layer
    assert signed_time_damping(0.0, gamma_0) == 1.0
    assert signed_time_damping(0.6, gamma_0) > 0.0
    # Continuum null barrier β = π/2
    assert_abs_close(signed_time_damping(math.pi / 2.0, gamma_0), 0.0, abs_tol=1e-15)
    # Negative-time layer (Ω < 0): damping inverts to time-reversed return
    assert signed_time_damping(2.0, gamma_0) < 0.0
    assert_abs_close(signed_time_damping(math.pi, gamma_0), -1.0, abs_tol=1e-15)
    # Equivalence to ret <-> adv flip
    ret_v, adv_v = 1.7, -0.4
    assert_abs_close(rad_green(adv_v, ret_v), -rad_green(ret_v, adv_v), abs_tol=1e-15)


@pytest.mark.parametrize(("n", "l"), [(1, 0), (2, 0), (2, 1), (3, 0), (3, 1), (3, 2)])
def test_ab_initio_bethe_logarithms_n1_to_n3(n: int, l: int) -> None:
    """Ab initio Coulomb--Sturmian Schwartz-integral Bethe logarithms ``ln(k_0/(Z² Ry))``
    match Drake & Swainson (1990) to better than ``10⁻⁶`` across all ``n <= 3`` states.
    """
    computed = bethe_logarithm(n, l)
    ref = BETHE_LOG_LITERATURE[(n, l)]
    assert_abs_close(computed, ref, abs_tol=1e-6)


def test_dst_smooth_effective_charge_density_and_bethe_sum_rule_au() -> None:
    """Smooth ``δ³``-free DST effective nuclear charge density ``ρ_eff = ∇² V_E / (4π)``
    satisfies exact Gauss flux ``Q_enc(R) = Z κ(β_E(R)) → Z``, oscillates in sign across
    negative-time layers, and reproduces the exact Bethe denominator ``2 Z⁴`` as ``ℓ_E → 0``.
    """
    from calc.radiative_qed import dst_force_modulation_kappa

    # Probe positive-time (β < π/2) and deep negative-time (β ∈ (π/2, π), e.g. β ≈ 2.6 -> r/ℓ ≈ 0.10)
    ell = 1e-3
    r_probe = np.array([0.08 * ell, 0.12 * ell, 0.6 * ell, 1.5 * ell, 10.0 * ell])
    rho_probe = dst_effective_charge_density(r_probe, z=1, ell_e_a0=ell)
    assert np.any(rho_probe > 0.0) and np.any(rho_probe < 0.0)

    # Exact Gauss law Q_enc(R) = Z * κ(β(R)) across orders of magnitude in ℓ_E
    for z, ell_e in [(1, 1e-2), (1, 1e-4), (1, 1e-6), (10, 1e-5)]:
        q_tot, half_lap = dst_bethe_sum_rule_1s(z=z, ell_e_a0=ell_e, n_panels=96)
        r_max = 40.0 / z
        beta_max = math.sqrt(2.0) * math.asinh(math.sqrt(ell_e / r_max))
        q_exact_rmax = z * float(dst_force_modulation_kappa(beta_max))
        assert_rel_close(q_tot, q_exact_rmax, rel_tol=1e-5)
        if z * ell_e <= 1e-5:
            # Converges smoothly to exact 1s Bethe sum-rule denominator 2 Z^4 (no δ³!)
            assert_rel_close(half_lap, 2.0 * (z**4), rel_tol=1e-2)

    # Contrast excluded Compton scale ℓ_C vs small-ℓ_E limit on Z = 10
    codata = load_codata()
    ell_c_a0 = codata.alpha  # ℓ_C / a_0 = α
    _, lap_ell_c = dst_bethe_sum_rule_1s(z=10, ell_e_a0=ell_c_a0, n_panels=96)
    # At ℓ_C, the 1s Bethe sum-rule denominator collapses by >50% from 2 Z^4 = 20000
    assert abs(lap_ell_c - 20000.0) / 20000.0 > 0.50


def test_hydrogenic_lamb_shifts_mhz_vs_experiment() -> None:
    """Ab initio Bethe-log + 1-loop QED Lamb shifts (MHz) for H ``2s-2p1/2``, H ``1s``,
    and He+ ``2s-2p1/2`` agree with precision spectroscopy at the 1-loop (``~0.01%``) level.
    """
    h_2s = hydrogenic_lamb_shift(z=1, n=2, kappa=-1)
    h_2p12 = hydrogenic_lamb_shift(z=1, n=2, kappa=+1)
    h_2s_2p12 = h_2s.total_with_a50_mhz - h_2p12.total_with_a50_mhz
    # Precision measurement (Lundeen & Pipkin / CODATA): 1057.845 MHz
    # 1-loop O(α^5) + O(α^6) (without 2-loop/higher O(α^6 ln^2 α) ~ -0.1 MHz) gives ~1057.93 MHz
    assert_rel_close(h_2s_2p12, 1057.845, rel_tol=2e-4)

    h_1s = hydrogenic_lamb_shift(z=1, n=1, kappa=-1)
    # Precision measurement / CODATA 1s Lamb shift: ~8172.837 MHz (1-loop O(α^5)+A50 gives ~8173.7 MHz)
    assert_rel_close(h_1s.total_with_a50_mhz, 8172.837, rel_tol=2e-4)

    # He+ (Z = 2, reduced mass η_He4 = 1 / (1 + m_e / m_alpha))
    codata = load_codata()
    eta_he = 1.0 / (1.0 + codata.me / (4.001506179127 * codata.u_amu))
    he_2s = hydrogenic_lamb_shift(z=2, n=2, kappa=-1, reduced_mass_ratio=eta_he)
    he_2p12 = hydrogenic_lamb_shift(z=2, n=2, kappa=+1, reduced_mass_ratio=eta_he)
    he_2s_2p12 = he_2s.total_with_a50_mhz - he_2p12.total_with_a50_mhz
    # Experimental He+ 2s1/2 - 2p1/2 Lamb shift: 14041.13 MHz (van Wijngaarden et al. 2000)
    # 1-loop through O(α (Zα)^5) omits O(α (Zα)^6 ln^2(Zα)) ~ -16 MHz (~0.12%)
    assert_rel_close(he_2s_2p12, 14041.13, rel_tol=2e-3)


def test_4c_dhf_uehling_and_amm_limits_au() -> None:
    """Smooth ``δ³``-free 4c DHF expectations of ``V_Ueh(r)`` and ``ΔH_AMM`` on H (``Z = 1``)
    reproduce exact leading QED coefficients ``-4/15`` (plus ``A_{50}^{VP} = +5π/48``),
    ``+1/2`` (``1s, 2s``), ``-1/6`` (``2p1/2``), ``+1/12`` (``2p3/2``), and zero ``2p`` centroid.
    """
    codata = load_codata()
    alpha = codata.alpha
    c_au = codata.alpha_inv
    a_e = schwinger_a_e(alpha, order=1)

    grid = RadialGrid.create(r_max=60.0, r0=1e-7, n_panels=56, order=8)
    v_u = uehling_potential(grid.r, z=1, c_light=c_au)
    v_p = 1.0 / (grid.r**2)

    amm_scaled: dict[str, float] = {}
    ueh_scaled: dict[str, float] = {}
    for n, kap, label in [(1, -1, "1s"), (2, -1, "2s"), (2, +1, "2p1/2"), (2, -2, "2p3/2")]:
        res = solve_dhf(
            z=1,
            config=[SubshellSpec(n, kap, 1)],
            nuclear_model="point",
            breit_mode="none",
            n_basis=38,
            n_panels=56,
            r_max=60.0,
            c_light=c_au,
            compute_x2c=False,
        )
        orb = res.orbital(n, kap)
        unit = (alpha**3) / (math.pi * (n**3))
        ueh_scaled[label] = float(np.dot(grid.w, (orb.P**2 + orb.Q**2) * v_u)) / unit
        amm_scaled[label] = amm_expectation_4c(grid, orb, v_p, c_au, a_e) / unit

    # Smooth 4c Schwinger AMM matches exact analytical limits (with tiny O(α^2) relativistic shift)
    assert_abs_close(amm_scaled["1s"], +0.5, abs_tol=1e-4)
    assert_abs_close(amm_scaled["2s"], +0.5, abs_tol=1e-4)
    assert_abs_close(amm_scaled["2p1/2"], -1.0 / 6.0, abs_tol=1e-4)
    assert_abs_close(amm_scaled["2p3/2"], +1.0 / 12.0, abs_tol=1e-4)
    # Capacity-weighted 2p doublet centroid vanishes up to O(α^2) relativistic contraction
    assert_abs_close(2.0 * amm_scaled["2p1/2"] + 4.0 * amm_scaled["2p3/2"], 0.0, abs_tol=1e-4)

    # Smooth 4c Uehling matches -4/15 + α * (5π/48) + O(α^2 ln α)
    expected_ueh_1s = -4.0 / 15.0 + alpha * (5.0 * math.pi / 48.0)
    assert_abs_close(ueh_scaled["1s"], expected_ueh_1s, abs_tol=6e-4)
    assert_abs_close(ueh_scaled["2s"], expected_ueh_1s, abs_tol=6e-4)
    # 2p1/2 small component is s-wave -> small negative Uehling shift (larger magnitude than 2p3/2)
    assert ueh_scaled["2p1/2"] < ueh_scaled["2p3/2"] < 0.0


def test_4c_dhf_high_z_relativistic_uehling_and_amm_au() -> None:
    """At ``Z = 36`` (``Kr^{35+}``), 4c spinors capture all-orders ``(Zα)^{2k}`` relativistic
    enhancement of AMM (``> +10%`` on ``1s, 2s, 2p1/2``) and Uehling small-component ``2p1/2`` shift.
    """
    codata = load_codata()
    alpha = codata.alpha
    c_au = codata.alpha_inv
    a_e = schwinger_a_e(alpha, order=1)
    z = 36
    r0 = min(1e-7, 1e-6 / z)
    grid = RadialGrid.create(r_max=60.0, r0=r0, n_panels=56, order=8)
    v_u = uehling_potential(grid.r, z=z, c_light=c_au)
    v_p = z / (grid.r**2)

    res_1s = solve_dhf(z=z, config=[SubshellSpec(1, -1, 1)], breit_mode="none", n_basis=38, n_panels=56, compute_x2c=False)
    res_2p12 = solve_dhf(z=z, config=[SubshellSpec(2, +1, 1)], breit_mode="none", n_basis=38, n_panels=56, compute_x2c=False)
    orb_1s = res_1s.orbital(1, -1)
    orb_2p12 = res_2p12.orbital(2, +1)

    unit_1 = (z**4) * (alpha**3) / math.pi
    unit_2 = unit_1 / 8.0
    amm_1s = amm_expectation_4c(grid, orb_1s, v_p, c_au, a_e) / unit_1
    ueh_2p12 = float(np.dot(grid.w, (orb_2p12.P**2 + orb_2p12.Q**2) * v_u)) / unit_2
    amm_2p12 = amm_expectation_4c(grid, orb_2p12, v_p, c_au, a_e) / unit_2

    # Relativistic 1s AMM exceeds nonrelativistic +0.5 by >11% at Z=36
    assert 0.55 < amm_1s < 0.57
    # Relativistic 2p1/2 AMM exceeds -1/6 in magnitude by >14% at Z=36
    assert -0.20 < amm_2p12 < -0.185
    # Nonzero negative Uehling shift on 2p1/2 from its s-wave small component
    assert -0.006 < ueh_2p12 < -0.004


def test_multielectron_4c_dhf_fine_structure_qed_cm() -> None:
    """Multi-electron 4c DCB + 4c Uehling + 4c Schwinger AMM fine-structure doublets (cm⁻¹)
    exhibit the universal ``~+0.25%`` (``2 a_e``) AMM enhancement and remain within
    sub-percent agreement with NIST across Periods 2--4.
    """
    cases = [
        ("B I",   5,  p_electron_configs(2, 4),  15.29,   0.006),
        ("Ar II", 18, p_hole_configs(3, 12),     1431.58, 0.003),
        ("Br I",  35, p_hole_configs(4, 30),     3685.24, 0.004),
        ("Kr II", 36, p_hole_configs(4, 30),     5370.10, 0.004),
    ]
    for _name, z, (cfg_lo, cfg_hi), nist_cm, rel_bound in cases:
        out = fine_structure_doublet_qed_cm(z, cfg_lo, cfg_hi)
        # AMM always enhances p3/2 - p1/2 splitting by ~2 a_e ~ +0.23% .. +0.35%
        amm_frac = out["amm_cm"] / out["dcb_cm"]
        assert 0.0020 < amm_frac < 0.0040
        assert_rel_close(out["dcb_qed_cm"], nist_cm, rel_tol=rel_bound)
