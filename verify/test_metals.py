"""Comprehensive numerical and symbolic verification for papers/dst-metals.tex.

Covers every quantitative benchmark in the paper:
1. Ambient-pressure null baseline (constitutive law, symbolic force derivative across
   positive- and negative-time layers, weak-field series, Lamb-shift upper bounds,
   Reissner-Nordstrom charge-spacetime length ell_Q and metallic spacing ratio).
2. Three normalization-independent spectral exclusion theorems (pointwise domination
   with barrier saturation, Herbst-Salpeter bounds for Au/Hg/Pb, Dirac-Coulomb min-max
   bounds for Au/Hg/Pb/U, isolated-trough Salpeter-Sobolev Z <= 302 and radial Dirac
   Prufer Z <= 528 bounds).
3. Unified zero-parameter empty-core metallic cohesion across Period 2 (Li, Be),
   Period 3 (Na, Mg, Al bound; Si, P, S, Cl, Ar unbound), and Period 4 (K, Ca bound;
   Sc, Ti, V, Cr quantitative 3d-band covalent cohesion separation), plus blackbody
   Wien/Stefan-Boltzmann consistency.
4. Four falsifiable predictions:
   - Prediction 1: Jackiw-Rebbi chiral surface mode dispersion, area-law sandwich,
     release acceleration reversal in negative time, and discrete return-time ceiling.
   - Prediction 2: Radial 1s_{1/2} Dirac supercritical diving threshold at ell_E = ell_Q
     (Z_crit * alpha = 1.001964, Z_crit = 137.305).
   - Prediction 3: Mesoscopic ring arithmetic contextuality (M_N = 2 sqrt(1 + s(p) s(q)),
     exact M_6 = 2(1 + sqrt(2))/sqrt(3) vs M_9 = 2, odd-composite Wigner negativity,
     4 not dividing N doubled-odd survival, calibration trace-distance bound, and
     matched-stage resolution-return tradeoff 8 R L^2 / (c pi^2 s^2)).
   - Prediction 4: Linear CPTP phase-bias force formula, zero force for Hermitian
     spatial dissipators, Cauchy-Schwarz inequality F_diss^2 <= Gamma_tot * D_p,
     and mass-independent DST Compton heating power hbar g^2 / (2 lambda c^2).
"""

from __future__ import annotations

import cmath
import math

import numpy as np
import pytest
import sympy as sp

from calc.arithmetic_contextuality import chsh_norm, cyclic_wigner, optimal_witness
from calc.constants import load_codata, load_nist
from calc.core import channel_force, channel_null_radius, channel_omega, channel_potential
from calc.quantum_lattice import (
    normalized_return_ceiling,
    resolutions,
    worst_integer_error,
)
from calc.thermal import bose_integral, stefan_sigma, wien_root
from verify.signed_channel import (
    bare_nucleus,
    brent,
    bulk_modulus_gpa,
    empty_core,
    empty_core_prime,
    empty_core_second,
    pair_potential,
)
from verify.tolerances import assert_abs_close, assert_rel_close

CD = load_codata()
NIST = load_nist()
HA = CD.hartree_ev
A0 = CD.a0
MC2_EV = CD.me * CD.c_light**2 / CD.e_charge

MADELUNG_BCC = 1.79186
MADELUNG_FCC = 1.79175
MADELUNG_HCP = 1.79168


# ---------------------------------------------------------------------------
# Section 2.1: Bounded charge-channel potential and ambient-pressure null baseline
# ---------------------------------------------------------------------------


def test_symbolic_constitutive_force_and_weak_field_series() -> None:
    """Verify F_E = -dV_E/dr = kappa(beta) k q1 q2 / r^2 and weak-field -2U, -4U terms."""
    r, ell, kq = sp.symbols("r ell kq", positive=True, real=True)
    b = sp.symbols("b", positive=True, real=True)

    # Implicit constitutive relation U = ell/r = sinh(b/sqrt(2))^2
    u_expr = sp.sinh(b / sp.sqrt(2)) ** 2
    du_db = sp.simplify(sp.diff(u_expr, b))
    # V_E = kq / (4 ell) * (1 - cos(b)^4)
    v_b = kq / (4 * ell) * (1 - sp.cos(b) ** 4)
    # -dV_E/dr = -(dV_E/db) / (dr/db) = -(dV_E/db) * (-U^2 / ell) / (dU/db)
    # Since r = ell / U => dr/dU = -ell / U^2 => dU/dr = -U^2 / ell = -ell / r^2
    # Therefore F_E = -dV_E/dr = (dV_E/db) / (dU/db) * (ell / r^2)
    f_over_coulomb = sp.simplify(sp.diff(v_b, b) / du_db * ell / kq)
    kappa_paper = sp.cos(b) ** 2 * sp.sin(2 * b) / (sp.sqrt(2) * sp.sinh(sp.sqrt(2) * b))
    assert sp.simplify(f_over_coulomb - kappa_paper) == 0

    # Check both positive-time (b in (0, pi/2)) and negative-time (b in (pi/2, pi)) signs
    assert float(kappa_paper.subs(b, 0.7)) > 0.0
    assert float(kappa_paper.subs(b, 2.2)) < 0.0
    assert abs(float(kappa_paper.subs(b, sp.pi / 2))) < 1e-15

    # Weak-field series in U = ell/r through O(U^3) via analytic variable t = sqrt(U)
    t = sp.symbols("t", positive=True, real=True)
    u = t**2
    b_of_t = sp.sqrt(2) * sp.asinh(t)
    v_ratio_series = sp.series((1 - sp.cos(b_of_t) ** 4) / (4 * u), t, 0, 8).removeO()
    kappa_series = sp.series(kappa_paper.subs(b, b_of_t), t, 0, 8).removeO()
    assert sp.simplify(v_ratio_series - (1 - 2 * u + sp.Rational(14, 5) * u**2 - sp.Rational(113, 35) * u**3)) == 0
    assert sp.simplify(kappa_series - (1 - 4 * u + sp.Rational(42, 5) * u**2 - sp.Rational(452, 35) * u**3)) == 0


def test_lamb_shift_bounds_and_metallic_null_baseline() -> None:
    """Verify Lamb-shift bounds on ell_E, Reissner-Nordstrom ell_Q, and metallic null baseline."""
    eta_h = 1.0 / (1.0 + CD.me / CD.mp)
    ry_h = CD.hartree_ev * eta_h / 2.0
    h_ev_s = CD.h_planck / CD.e_charge

    # First-order 2s-2p shift: delta(2s-2p) = (2/3) * Z^3 * Ry_H * eta_H * (ell_E / a0)
    lamb_full_ev = 1057.845e6 * h_ev_s
    lamb_10khz_ev = 10e3 * h_ev_s
    ell_e_full_fm = lamb_full_ev / ((2.0 / 3.0) * ry_h * eta_h) * A0 * 1e15
    ell_e_10khz_fm = lamb_10khz_ev / ((2.0 / 3.0) * ry_h * eta_h) * A0 * 1e15
    assert_rel_close(ell_e_full_fm, 0.02555, rel_tol=2e-3)
    assert ell_e_full_fm < 0.0256
    assert_rel_close(ell_e_10khz_fm, 2.415e-7, rel_tol=5e-3)
    assert ell_e_10khz_fm < 2.5e-7

    # Excluded scales: Compton wavelength and classical electron radius
    r_cl_fm = CD.alpha * CD.ell_compton * 1e15
    assert_rel_close(CD.ell_compton * 1e15, 386.16, rel_tol=1e-4)
    assert_rel_close(r_cl_fm, 2.818, rel_tol=1e-3)

    # Parameter-free Reissner-Nordstrom length ell_Q = sqrt(alpha) * ell_P
    assert_rel_close(CD.ell_q, 1.380678e-36, rel_tol=1e-4)
    assert_rel_close(CD.lambda_q, 2.6091e-26, rel_tol=1e-4)
    assert_rel_close(channel_null_radius(1.0, 0), 0.545772, rel_tol=1e-4)

    # At typical metallic spacing r = 2.5e-10 m, relative deviation -2 ell_Q / r ~ -1e-26
    r_metal = 2.5e-10
    u_metal = CD.ell_q / r_metal
    assert u_metal < 1e-26
    assert abs(-2.0 * u_metal) < 2e-26


# ---------------------------------------------------------------------------
# Section 2.2: Three normalization-independent spectral bounds
# ---------------------------------------------------------------------------


def test_pointwise_domination_and_exact_barrier_saturation() -> None:
    """0 <= V_1(r) <= 1/(4 ell_E) with equality at barriers, and V_1(r) < 1/r everywhere."""
    ell = 1.0
    for n in (0, 1, 2, 3):
        r_null = channel_null_radius(ell, n)
        v1_null = pair_potential(r_null)
        assert_abs_close(v1_null, 0.25, abs_tol=1e-15)
        assert v1_null < 1.0 / r_null
        assert_abs_close(channel_omega(ell, r_null), 0.0, abs_tol=1e-12)
    for x in np.geomspace(1e-3, 1e3, 200):
        v1 = pair_potential(float(x))
        assert 0.0 <= v1 <= 0.25 + 1e-15
        assert v1 < 1.0 / float(x)


def test_herbst_salpeter_and_dirac_coulomb_heavy_metals() -> None:
    """Verify Herbst-Salpeter (Z <= 87: Au, Hg, Pb) and Dirac-Coulomb (Z <= 137: U) bounds."""
    alpha = CD.alpha
    assert 87 * alpha < 2.0 / math.pi < 88 * alpha
    assert 137 * alpha < 1.0 < 138 * alpha

    # Per-electron Herbst-Salpeter lower bounds (eV) for Au, Hg, Pb
    expected_hs = {79: 294212.7, 80: 307182.5, 82: 336571.5}
    for z, ref_ev in expected_hs.items():
        e_hs = MC2_EV * (1.0 - math.sqrt(1.0 - (math.pi * z * alpha / 2.0) ** 2))
        assert_rel_close(e_hs, ref_ev, rel_tol=1e-4)

    # Dirac-Coulomb 1s_{1/2} energy lower bounds (eV) for Au, Hg, Pb, U
    expected_dc = {79: 417539.1, 80: 414883.1, 82: 409417.6, 92: 378719.0}
    for z, ref_ev in expected_dc.items():
        e_dc = MC2_EV * math.sqrt(1.0 - (z * alpha) ** 2)
        assert_rel_close(e_dc, ref_ev, rel_tol=1e-4)


def test_isolated_trough_zero_bound_state_thresholds() -> None:
    """Verify isolated-trough (r <= 4 ell_E) zero-bound-state limits: Z <= 302 and Z <= 528."""
    alpha = CD.alpha
    xs = np.linspace(1e-6, 4.0, 100001)
    vs = np.array([pair_potential(float(x)) for x in xs])

    # 1. Salpeter-Sobolev sharp H^{1/2} -> L^3 bound: S_{1/2} = 2^(1/3) pi^(2/3)
    norm_v3 = (4.0 * math.pi * float(np.trapezoid(vs**3 * xs**2, xs))) ** (1.0 / 3.0)
    s_half = (2.0 ** (1.0 / 3.0)) * (math.pi ** (2.0 / 3.0))
    z_sobolev = (s_half / norm_v3) / alpha
    assert_rel_close(z_sobolev, 302.75, rel_tol=1e-3)
    assert math.floor(z_sobolev) == 302

    # 2. Radial massless Dirac Prufer ODE (kappa = -1) on [0, 4]: theta' = -g v(x) - sin(2 theta)/x
    def prufer_end(g: float, nsteps: int = 8000) -> float:
        theta = 0.0
        x = 1e-6
        h = (4.0 - x) / nsteps
        for _ in range(nsteps):
            k1 = -g * pair_potential(x) - math.sin(2.0 * theta) / x
            xm = x + 0.5 * h
            vm = pair_potential(xm)
            k2 = -g * vm - math.sin(2.0 * (theta + 0.5 * h * k1)) / xm
            k3 = -g * vm - math.sin(2.0 * (theta + 0.5 * h * k2)) / xm
            xn = x + h
            k4 = -g * pair_potential(xn) - math.sin(2.0 * (theta + h * k3)) / xn
            theta += (h / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
            x = xn
        return theta

    lo, hi = 3.5, 4.2
    for _ in range(30):
        mid = 0.5 * (lo + hi)
        if prufer_end(mid) > -0.5 * math.pi:
            lo = mid
        else:
            hi = mid
    g_crit = 0.5 * (lo + hi)
    z_prufer = g_crit / alpha
    assert_rel_close(z_prufer, 528.26, rel_tol=1e-3)
    assert math.floor(z_prufer) == 528


# ---------------------------------------------------------------------------
# Section 3: Unified zero-parameter empty-core metallic cohesion (Li -- Cr)
# ---------------------------------------------------------------------------


def test_unified_empty_core_cohesion_arc_period2_to_period4() -> None:
    """Verify zero-parameter empty-core cohesion across Li, Be, Na-Ar, K, Ca, Sc-Cr."""
    # All core radii are first-principles all-electron core diameters from the element papers.
    # For Be, NIST Be_I2 (18.21114 eV) and total binding (399.15 eV) follow test_beryllium.py.
    def ha_and_isum(mass_u: float, z_nuc: int, val: int, sym: str) -> tuple[float, float]:
        if sym == "Be":
            ha = bare_nucleus(CD, mass_u, z_nuc, 399.15)[2]
            i_sum = NIST["Be_I1"].value + 18.21114
            return ha, i_sum
        binding = sum(NIST[f"{sym}_I{k}"].value for k in range(1, z_nuc + 1))
        ha = bare_nucleus(CD, mass_u, z_nuc, binding)[2]
        i_sum = sum(NIST[f"{sym}_I{k}"].value for k in range(1, val + 1))
        return ha, i_sum

    cases = [
        # Period 2 metals
        ("Li", 3, 1, 7.0160034, 1.336, MADELUNG_BCC, 3.322, +2.06, 13.9, True),
        ("Be", 4, 2, 9.0121831, 0.9640, MADELUNG_HCP, 2.174, +1.83, 98.4, True),
        # Period 3 bound metals
        ("Na", 11, 1, 22.9897692820, 1.6049, MADELUNG_BCC, 3.771, +1.592, 8.79, True),
        ("Mg", 12, 2, 23.985041697, 1.3787, MADELUNG_HCP, 2.772, +1.387, 40.6, True),
        ("Al", 13, 3, 26.98153841, 1.2066, MADELUNG_FCC, 2.209, +1.099, 121.9, True),
        # Period 3 ambient nonmetals (strictly unbound empty-core metal)
        ("Si", 14, 4, 27.976926534, 1.0776, MADELUNG_FCC, 1.845, -3.480, 288.8, False),
        ("P", 15, 5, 30.973761998, 0.97212, MADELUNG_FCC, 1.584, -14.634, 595.9, False),
        ("S", 16, 6, 31.972071174, 0.88700, MADELUNG_FCC, 1.389, -32.454, 1106.9, False),
        ("Cl", 17, 7, 34.96885268, 0.81589, MADELUNG_FCC, 1.237, -62.042, 1906.2, False),
        ("Ar", 18, 8, 39.9623831238, 0.75560, MADELUNG_FCC, 1.115, -105.838, 3093.8, False),
        # Period 4 metallic re-opening (K, Ca)
        ("K", 19, 1, 38.9637064864, 2.0843, MADELUNG_BCC, 4.580, +1.393, 4.29, True),
        ("Ca", 20, 2, 39.962590850, 1.8518, MADELUNG_FCC, 3.466, +1.935, 17.65, True),
        # Period 4 3d transition metals: sp empty-core breakdown isolating d-band cohesion
        ("Sc", 21, 3, 44.955907051, 1.6730, MADELUNG_HCP, 2.831, -0.155, 48.28, False),
        ("Ti", 22, 4, 47.9479409, 1.5288, MADELUNG_HCP, 2.404, -11.797, 107.50, False),
        ("V", 23, 5, 50.94395766, 1.4098, MADELUNG_BCC, 2.093, -35.109, 210.29, False),
        ("Cr", 24, 6, 51.94050623, 1.3091, MADELUNG_BCC, 1.855, -73.511, 375.73, False),
    ]

    ecoh_map: dict[str, float] = {}
    for sym, z_nuc, val, mass_u, rc, mad, rs_ref, ecoh_ref, b0_ref, is_bound in cases:
        ha, i_sum = ha_and_isum(mass_u, z_nuc, val, sym)
        rs = brent(lambda r, rc=rc, val=val, mad=mad: empty_core_prime(r, rc, val, mad), 0.7, 7.0)
        sec = empty_core_second(rs, rc, val, mad)
        assert sec > 0.0
        ecoh = -i_sum - val * empty_core(rs, rc, val, mad) * ha
        b0 = bulk_modulus_gpa(CD, rs, sec)
        assert_abs_close(rs, rs_ref, abs_tol=0.005)
        assert_abs_close(ecoh, ecoh_ref, abs_tol=0.15)
        assert_rel_close(b0, b0_ref, rel_tol=0.02)
        assert (ecoh > 0.0) is is_bound
        ecoh_map[sym] = ecoh

    # Period-4 re-opening jump from Ar (-105.84 eV) to K (+1.39 eV) is +107.2 eV
    assert_abs_close(ecoh_map["K"] - ecoh_map["Ar"], 107.23, abs_tol=0.1)

    # Quantitative 3d-band covalent cohesion surplus = E_coh(obs) - E_coh^*(empty-core)
    obs_3d = {"Sc": 3.90, "Ti": 4.85, "V": 5.31, "Cr": 4.10}
    expected_surplus = {"Sc": 4.06, "Ti": 16.65, "V": 40.42, "Cr": 77.61}
    for sym, obs_val in obs_3d.items():
        surplus = obs_val - ecoh_map[sym]
        assert_abs_close(surplus, expected_surplus[sym], abs_tol=0.03)


def test_thermal_radiation_laws_for_metals() -> None:
    """Verify Wien displacement peak x_lambda in (9/2, 5) and Stefan-Boltzmann sigma."""
    x_lambda = wien_root(5.0)
    assert 4.5 < x_lambda < 5.0
    assert_rel_close(x_lambda, 4.965114, rel_tol=1e-5)
    assert_rel_close(bose_integral(), math.pi**4 / 15.0, rel_tol=1e-6)
    sigma_si = stefan_sigma(CD.h_planck, CD.c_light, CD.k_b)
    assert_rel_close(sigma_si, 5.670374419e-8, rel_tol=1e-7)


# ---------------------------------------------------------------------------
# Section 4: Four falsifiable predictions
# ---------------------------------------------------------------------------


def test_prediction1_chiral_surface_area_law_and_negative_time_reversal() -> None:
    """Verify Jackiw-Rebbi area-law mode count sandwich and signed-time acceleration flip."""
    # Area-law sandwich: (m^2 / (2 pi Omega0^2)) A0 - 2 m r0 / Omega0 < 2K(K+1) <= +2 m r0 / Omega0
    for m, omega0, r0 in [(1.0, 0.25, 10.0), (2.5, 0.1, 40.3), (2.5, 0.1, 40.0)]:
        x_val = m * r0 / omega0
        k_max = math.floor(x_val)
        n_surf = 2 * k_max * (k_max + 1)
        area = 4.0 * math.pi * r0**2
        leading = (m**2 / (2.0 * math.pi * omega0**2)) * area
        margin = 2.0 * m * r0 / omega0
        assert leading - margin < n_surf <= leading + margin + 1e-6

    # Universal release acceleration a_i = -Omega^3 c^2 d_i Omega reverses sign across Omega < 0
    c = CD.c_light
    d_omega = 1.0e-4  # radial gradient dOmega/dr > 0 (increasing outward toward 1)
    a_pos = -(0.5**3) * c**2 * d_omega
    a_neg = -((-0.5) ** 3) * c**2 * d_omega
    assert a_pos < 0.0 < a_neg
    assert_abs_close(a_pos + a_neg, 0.0, abs_tol=1e-12)


def test_prediction2_radial_dirac_supercritical_diving_threshold() -> None:
    """Solve radial 1s_{1/2} Dirac equation at ell_E = ell_Q: Z_crit*alpha = 1.001964, Z_crit = 137.31."""
    alpha = CD.alpha
    ell_ratio = CD.ell_q / CD.ell_compton

    def log_gamma_complex(z: complex) -> complex:
        acc = 0j
        zz = z
        for _ in range(12):
            acc -= cmath.log(zz)
            zz += 1.0
        inv = 1.0 / zz
        inv2 = inv * inv
        stirl = (zz - 0.5) * cmath.log(zz) - zz + 0.5 * math.log(2.0 * math.pi)
        stirl += inv / 12.0 - inv * inv2 / 360.0 + inv * inv2**2 / 1260.0
        return stirl + acc

    def inner_theta(g: float, x_match: float = 1e5, nsteps: int = 12000) -> float:
        theta = 0.0
        s0, s1 = math.log(1e-6), math.log(x_match)
        h = (s1 - s0) / nsteps
        s = s0
        for _ in range(nsteps):
            x0 = math.exp(s)
            k1 = -g * x0 * pair_potential(x0) - math.sin(2.0 * theta)
            xm = math.exp(s + 0.5 * h)
            vm = xm * pair_potential(xm)
            k2 = -g * vm - math.sin(2.0 * (theta + 0.5 * h * k1))
            k3 = -g * vm - math.sin(2.0 * (theta + 0.5 * h * k2))
            x1 = math.exp(s + h)
            k4 = -g * x1 * pair_potential(x1) - math.sin(2.0 * (theta + h * k3))
            theta += (h / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
            s += h
        return theta

    lo, hi = 1.0018, 1.0022
    xm = 1e5
    for _ in range(24):
        mid = 0.5 * (lo + hi)
        th_in = inner_theta(mid, xm)
        gamma = math.sqrt(mid * mid - 1.0)
        phi = gamma * math.log(2.0 * mid * ell_ratio * xm) - log_gamma_complex(1.0 + 2j * gamma).imag
        diff = math.tan(th_in) - (gamma / math.tan(phi) - 1.0) / mid
        if diff > 0.0:
            lo = mid
        else:
            hi = mid
    g_crit = 0.5 * (lo + hi)
    z_crit = g_crit / alpha
    assert_abs_close(g_crit, 1.001964, abs_tol=1e-5)
    assert_abs_close(z_crit, 137.305, abs_tol=0.005)
    assert_abs_close(round(g_crit, 4), 1.0020, abs_tol=1e-12)
    assert_abs_close(round(z_crit, 2), 137.31, abs_tol=1e-12)


def test_prediction3_mesoscopic_ring_contextuality_and_tradeoff() -> None:
    """Verify M_6 = 2(1+sqrt(2))/sqrt(3), M_9 = 2, Wigner negativity, and C_B W^2 limit."""
    # Exact prime-power vs composite dichotomy
    m6_exact = 2.0 * (1.0 + math.sqrt(2.0)) / math.sqrt(3.0)
    assert_abs_close(m6_exact, 2.7876941, abs_tol=1e-6)
    labels6, _ = optimal_witness(6)
    assert_abs_close(chsh_norm(6, *labels6), m6_exact, abs_tol=1e-12)

    with pytest.raises(ValueError):
        optimal_witness(9)

    # Odd composite N = 15 = 3 * 5: Wigner negative mass >= (M_15 - 2) / 4 > 0
    labels15, psi15 = optimal_witness(15)
    m15 = chsh_norm(15, *labels15)
    s3 = 2.0 * math.sqrt(2.0) / 3.0
    s5 = 2.0 * math.sqrt(4.0) / 5.0
    assert_abs_close(m15, 2.0 * math.sqrt(1.0 + s3 * s5), abs_tol=1e-12)
    w15 = cyclic_wigner(np.outer(psi15, psi15))
    neg_mass = -float(w15[w15 < 0].sum())
    assert neg_mass >= (m15 - 2.0) / 4.0 - 1e-12 > 0.0

    # Matched-stage tradeoff C_B * W_{B, s O_B}(L)^2 -> 8 R L^2 / (c pi^2 s^2)
    # In dimensionless units c C_B / (2 R) = normalized_return_ceiling(N),
    # so normalized_return_ceiling(s O_B) * W(L)^2 -> 4 L^2 / (pi^2 s^2).
    for s in (1, 2):
        n_b = s * resolutions(20).odd
        assert n_b % 4 != 0
        w_val = float(worst_integer_error(n_b, 20, 1))
        prod = normalized_return_ceiling(n_b) * w_val**2
        assert_rel_close(prod, 4.0 / (math.pi * s) ** 2, rel_tol=1e-4)


def test_prediction4_nanoresonator_cptp_force_heating_inequality() -> None:
    """Verify F_diss = hbar sum Im(g_k^* g_k'), zero Hermitian force, and F^2 <= Gamma D_p."""
    hbar = CD.hbar
    # Symbolic check for a single jump function g(x) = r(x) exp(i phi(x))
    r_val, r_p, phi_val, phi_p = sp.symbols("r rp phi phip", real=True)
    g_sym = r_val * sp.exp(sp.I * phi_val)
    g_prime = (r_p + sp.I * r_val * phi_p) * sp.exp(sp.I * phi_val)
    prod_sym = sp.simplify(sp.conjugate(g_sym) * g_prime)
    im_part = sp.simplify(sp.im(prod_sym))
    assert sp.simplify(im_part - r_val**2 * phi_p) == 0

    # Purely real/Hermitian spatial localization (phi' = 0) yields zero net force
    assert sp.simplify(im_part.subs(phi_p, 0)) == 0

    # Numerical Cauchy-Schwarz check on random multi-channel jump amplitudes
    rng = np.random.default_rng(2026)
    for _ in range(20):
        g = rng.normal(size=5) + 1j * rng.normal(size=5)
        gp = rng.normal(size=5) + 1j * rng.normal(size=5)
        gamma_tot = float(np.sum(np.abs(g) ** 2))
        f_diss = hbar * float(np.sum(np.imag(np.conj(g) * gp)))
        d_p = (hbar**2) * float(np.sum(np.abs(gp) ** 2))
        assert f_diss**2 <= gamma_tot * d_p + 1e-12 * gamma_tot * d_p

    # Pure phase bias g_k' = i kappa g_k saturates equality identically
    kappa_bias = 1.7e12
    g_sat = rng.normal(size=4) + 1j * rng.normal(size=4)
    gp_sat = 1j * kappa_bias * g_sat
    gamma_sat = float(np.sum(np.abs(g_sat) ** 2))
    f_sat = hbar * float(np.sum(np.imag(np.conj(g_sat) * gp_sat)))
    d_sat = (hbar**2) * float(np.sum(np.abs(gp_sat) ** 2))
    assert_rel_close(f_sat**2, gamma_sat * d_sat, rel_tol=1e-12)

    # DST Compton-rate mass-independent heating power P_heat = hbar g^2 / (2 lambda c^2)
    g_earth = 9.80665
    lam = 1.0
    p_heat_dst = hbar * g_earth**2 / (2.0 * lam * CD.c_light**2)
    assert_rel_close(p_heat_dst, 5.642e-50, rel_tol=1e-3)
