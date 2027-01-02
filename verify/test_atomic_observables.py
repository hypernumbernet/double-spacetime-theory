"""First-principles verification of consolidated atomic-paper numerics.

Verifies :mod:`calc.hylleraas` and :mod:`calc.atomic_observables` (built on
:mod:`calc.dirac_hf`) against:
  1. Exact symbolic checks (SymPy with explicit ``real=True`` / ``positive=True``):
     nodeless Slater ``S_{ns}(x)`` prolate-spheroidal integrals, Racah M1 line
     strengths, and Van Vleck susceptibility asymptotics / stationary peak.
  2. Exact rational Hylleraas evaluation directly from ``data/hylleraas.toml``
     across all 83 two-electron ions (``Z = 2..84``), cross-checked against
     Lean ``HeliumSpectrum.lean`` / ``BerylliumSpectrum.lean`` and ``dst-084polonium.tex``.
  3. 4-component Dirac--Hartree--Fock (+ Fokker Breit) paper-only observables:
     relativistic hyperfine ``F_rel`` and Breit--Rosenthal finite-nucleus vs
     point-nucleus vs DST ``ℓ_Q`` shifts, finite-Gaussian optical field shifts
     ``F_FS`` (GHz/fm²), relativistic Slater integrals ``R^2, F^2``, nuclear
     diamagnetic Lamb shielding (ppm), and Langevin diamagnetism.
  4. Uncoupled ``V^N`` Pauli--Stark static dipole polarizability ``(α_0, α_2)``
     across ``3p^1..3p^6`` and two-parameter Hylleraas--Stark Period-2 sign law.
  5. Exact 4c+IC+CI multiplets (``p², p³, p⁴``), M1 lifetimes, Van Vleck peaks,
     Herbst--Salpeter floor, Ashcroft empty-core jellium critical ``r_c``,
     and asymmetric-top rigid rotors.

Units: Hartrees (Ha), Bohr radii (``a_0``), eV, cm⁻¹, GHz/fm², MHz, K, ppm,
and ``10⁻⁶ cm³ mol⁻¹`` as indicated in each test name / docstring.
"""

from __future__ import annotations

import math
from fractions import Fraction

import pytest
import sympy as sp

from calc.atomic_observables import (
    MADELUNG_CONSTANTS,
    bent_xy2_rotor_cm,
    breit_rosenthal_analysis,
    chemical_hardness_and_en,
    cm_to_ev,
    dhf_langevin_chi_cgs,
    dhf_slater_integral,
    diatomic_rotor_cm,
    hc_over_kb_cm_k,
    herbst_salpeter_floor_ev,
    hyperfine_prefactors,
    jellium_critical_rc,
    lamb_shielding_ppm,
    langevin_diamagnetic_chi_cgs,
    london_c6_ha_a06,
    m1_doublet_lifetime_s,
    m1_line_strength_ls,
    m1_prefactor_cm3_s_inv,
    m1_transition_rate_s_inv,
    one_pole_lengths,
    optical_field_shift_ghz_per_fm2,
    pauli_ci_secular_shift,
    pauli_stark_two_param,
    slater_ns_overlap,
    slater_ns_overlap_coeffs,
    solve_ashcroft_jellium,
    solve_ic_p2,
    solve_ic_p3,
    solve_ic_p4,
    solve_ic_p4_cation_ls,
    two_pole_lengths,
    uncoupled_vn_polarizability,
    van_vleck_p4_inverted_mu_eff,
    van_vleck_p5_mu_eff_sq,
    van_vleck_p5_peak_temp_k,
    van_vleck_p5_peak_x,
    zero_pole_lengths,
)
from calc.constants import load_codata, load_nist
from calc.dirac_hf import SubshellSpec, closed_shell_config, solve_dhf
from calc.hylleraas import hylleraas_witness, load_hylleraas_series
from verify.tolerances import assert_abs_close, assert_rel_close

CD = load_codata()
HA = CD.hartree_ev
NIST = load_nist()


# ---------------------------------------------------------------------------
# 1. Symbolic cross-checks (SymPy)
# ---------------------------------------------------------------------------


def test_symbolic_slater_ns_overlap_matches_prolate_spheroidal_integral() -> None:
    """Exact rational coefficients of ``S_{ns}(x)`` match SymPy for ``n = 1..6``."""
    xi, eta, x = sp.symbols("xi eta x", real=True, positive=True)
    xi_ints: dict[int, sp.Expr] = {}
    for n in range(1, 7):
        inner = sp.integrate(sp.expand((xi**2 - eta**2) ** n), (eta, -1, 1))
        outer = sp.Integer(0)
        for (p,), coeff in sp.Poly(inner, xi).terms():
            if p not in xi_ints:
                anti = sp.integrate(sp.exp(-x * xi) * xi**p, xi)
                assert sp.limit(anti, xi, sp.oo) == 0
                xi_ints[p] = -anti.subs(xi, 1)
            outer += coeff * xi_ints[p]
        poly = sp.Poly(sp.expand(x ** (2 * n + 1) / (2 * sp.factorial(2 * n)) * outer * sp.exp(x)), x)
        sympy_coeffs = [Fraction(int(c.p), int(c.q)) for c in reversed(poly.all_coeffs())]
        assert list(slater_ns_overlap_coeffs(n)) == sympy_coeffs
        assert_abs_close(slater_ns_overlap(n, 0.0), 1.0, abs_tol=1e-14)
        assert 0.0 < slater_ns_overlap(n, 5.0) < 1.0


def test_symbolic_m1_racah_strengths_and_codata_doublet_prefactors() -> None:
    """Exact Racah M1 strengths recover every doublet prefactor across p, d, f shells."""
    assert_abs_close(m1_line_strength_ls(1.0, 0.5, 1.5), 4.0 / 3.0, abs_tol=1e-15)
    assert_abs_close(m1_line_strength_ls(2.0, 0.5, 2.5), 12.0 / 5.0, abs_tol=1e-15)
    assert_abs_close(m1_line_strength_ls(3.0, 0.5, 3.5), 24.0 / 7.0, abs_tol=1e-15)
    assert_abs_close(m1_line_strength_ls(1.0, 1.0, 2.0), 5.0 / 2.0, abs_tol=1e-15)
    assert_abs_close(m1_line_strength_ls(1.0, 1.0, 1.0), 2.0, abs_tol=1e-15)

    pref = m1_prefactor_cm3_s_inv(CD)
    assert_rel_close(pref, 2.69735e-11, rel_tol=1e-5)
    # Cross-check exact CODATA rates per nu^3 (s^-1 cm^3) for p1, p5, d1, d9, f1, f13
    assert_rel_close(m1_transition_rate_s_inv(1.0, 1.0, 0.5, 1.5, 1.5), 0.899117e-11, rel_tol=2e-6)
    assert_rel_close(m1_transition_rate_s_inv(1.0, 1.0, 0.5, 1.5, 0.5), 1.798234e-11, rel_tol=2e-6)
    assert_rel_close(m1_transition_rate_s_inv(1.0, 2.0, 0.5, 2.5, 2.5), 1.078940e-11, rel_tol=2e-6)
    assert_rel_close(m1_transition_rate_s_inv(1.0, 3.0, 0.5, 3.5, 2.5), 1.541343e-11, rel_tol=2e-6)

    # Po milestones from dst-084polonium.tex Table tab:po-doublets
    assert_abs_close(m1_doublet_lifetime_s(21338127.3, 1, is_hole=False) * 1e12, 11.45, abs_tol=0.05)
    assert_abs_close(m1_doublet_lifetime_s(20312908.8, 1, is_hole=True) * 1e12, 6.63, abs_tol=0.05)
    assert_abs_close(m1_doublet_lifetime_s(305327.1, 2, is_hole=False) * 1e6, 3.256, abs_tol=0.01)
    assert_abs_close(m1_doublet_lifetime_s(47465.9, 3, is_hole=True) * 1e6, 606.7, abs_tol=1.0)


def test_symbolic_van_vleck_p5_peak_and_p4_asymptotics() -> None:
    """SymPy derivative vanishes at ``x_peak ≈ 4.738544`` and reproduces O I / Po peaks."""
    x = sp.Symbol("x", real=True, positive=True)
    mu2 = (sp.Rational(80, 3) + sp.Rational(2, 3) * sp.exp(-x) + sp.Rational(8, 3) * (1 - sp.exp(-x)) / x) / (
        4 + 2 * sp.exp(-x)
    )
    dmu2 = sp.diff(mu2, x)
    x_pk = van_vleck_p5_peak_x()
    assert_abs_close(x_pk, 4.738544, abs_tol=1e-6)
    assert abs(float(dmu2.subs(x, x_pk))) < 1e-12
    assert_abs_close(math.sqrt(van_vleck_p5_mu_eff_sq(x_pk)), 2.603445, abs_tol=1e-5)

    # Low-T (x -> inf: sqrt(20/3)) and high-T (x -> 0: sqrt(5)) limits
    assert_abs_close(van_vleck_p5_mu_eff_sq(200.0), 20.0 / 3.0, abs_tol=1e-2)
    assert_abs_close(van_vleck_p5_mu_eff_sq(1e-5), 5.0, abs_tol=1e-4)

    # Po LXVIII (Cl-like 3p^5) > 1.58 MK peak & O I inverted 3P_{2,1,0} (dst-008oxygen.tex)
    assert_abs_close(van_vleck_p5_peak_temp_k(5227258.4), 1587166.5, abs_tol=10.0)
    assert_abs_close(van_vleck_p4_inverted_mu_eff(300.0, 158.265, 226.977), 3.422, abs_tol=0.002)
    assert_abs_close(van_vleck_p4_inverted_mu_eff(1e6, 158.265, 226.977), math.sqrt(10.0), abs_tol=1e-3)


# ---------------------------------------------------------------------------
# 2. Exact rational Hylleraas engine across all 83 elements (Z = 2..84)
# ---------------------------------------------------------------------------


def test_hylleraas_exact_rational_identities_match_lean_and_po_paper() -> None:
    """Exact ``Fraction`` matrix elements match Lean ``HeliumSpectrum`` / ``BerylliumSpectrum`` and Po."""
    # He (Z=2) 1-term
    he1 = hylleraas_witness(2, "1")
    assert he1.overlap == Fraction(1)
    assert he1.kinetic == Fraction(1)
    assert he1.potential == Fraction(-27, 8)
    assert he1.energy_ha == Fraction(-729, 256)
    assert he1.p1_dot_p2_au == Fraction(0)

    # Be (Z=4) 3-term & 6-term exact match to DoubleSpacetimeTheory/ElectronShell/BerylliumSpectrum.lean
    be3 = hylleraas_witness(4, "3")
    assert be3.overlap == Fraction(5539719, 4000000)
    assert be3.kinetic == Fraction(1030551, 800000)
    assert be3.potential == Fraction(-157932517, 16000000)
    assert be3.mass_pol_raw == Fraction(36687, 800000)
    assert be3.r2_raw == Fraction(3768333, 400000)

    be6 = hylleraas_witness(4, "6")
    assert be6.overlap == Fraction(10546997, 8000000)
    assert be6.kinetic == Fraction(9961917, 8000000)
    assert be6.potential == Fraction(-15150891, 1600000)
    assert be6.mass_pol_raw == Fraction(308757, 8000000)

    # Po LXXXIII (Z=84) exact match to papers/atoms/dst-084polonium.tex
    po3 = hylleraas_witness(84, "3")
    assert po3.overlap == Fraction(1625947, 1600000)
    assert po3.kinetic == Fraction(8099627, 8000000)
    assert po3.potential == Fraction(-1358196559, 8000000)

    po6 = hylleraas_witness(84, "6")
    assert po6.overlap == Fraction(9682779, 8000000)
    assert po6.kinetic == Fraction(9103963, 8000000)
    assert po6.potential == Fraction(-628589581, 3200000)
    assert_abs_close(float(po6.energy_ha), -7003.641038, abs_tol=5e-7)
    assert_abs_close(float(po6.p1_dot_p2_au), 8.5153, abs_tol=5e-4)
    assert_abs_close(po6.r_rms_a0 * CD.a0 * 1e12, 1.0969, abs_tol=5e-4)


def test_hylleraas_variational_ordering_across_all_83_elements() -> None:
    """Every element ``Z = 2..84`` in ``data/hylleraas.toml`` satisfies ``E_6 < E_3 < E_1``."""
    series = load_hylleraas_series()
    assert len(series) >= 166
    for z in range(2, 85):
        w1 = hylleraas_witness(z, "1")
        w3 = hylleraas_witness(z, "3")
        w6 = hylleraas_witness(z, "6")
        assert w6.energy_ha < w3.energy_ha < w1.energy_ha, f"Variational ordering violated at Z={z}"
        assert w6.overlap > 0 and w6.kinetic > 0 and w6.potential < 0


# ---------------------------------------------------------------------------
# 3. 4c DHF / DCB paper-only observables (HFS/BR, Field Shift, Slater, Lamb)
# ---------------------------------------------------------------------------


def test_4c_dhf_hfs_and_breit_rosenthal_po83_and_po29() -> None:
    """4c DHF + Fokker Breit reproduces ``209Po`` HFS ``F_rel`` and Breit--Rosenthal shifts."""
    pref = hyperfine_prefactors(+0.68, 0.5, CD)
    assert_abs_close(pref.p_orbital_mhz, +129.758499, abs_tol=5e-4)
    assert_abs_close(pref.b_unit_tesla, 52.4304, abs_tol=5e-3)

    # Hydrogenic Po83+ (1s): point, finite-Gaussian (R_ch = 5.565 fm), and DST ell_Q
    br_1s = breit_rosenthal_analysis(
        84,
        [SubshellSpec(1, -1, 1.0)],
        (1, -1),
        rms_radius_fm=5.565,
        breit_mode="none",
        include_dst=True,
    )
    assert_abs_close(br_1s.f_rel_point, 3399573.7966, abs_tol=0.1)
    assert_abs_close(br_1s.f_rel_finite, 3050465.2910, abs_tol=0.1)
    assert_abs_close(br_1s.br_fraction, -0.102692, abs_tol=5e-5)
    assert br_1s.dst_fraction is not None
    assert abs(br_1s.dst_fraction) < 1e-12

    # Cs-like Po29+ (6s1/2): self-consistent 4c DCB matches dst-084polonium.tex Table tab:po-hfs
    cfg_6s = closed_shell_config(54) + [SubshellSpec(6, -1, 1.0)]
    br_6s = breit_rosenthal_analysis(
        84,
        cfg_6s,
        (6, -1),
        rms_radius_fm=5.565,
        breit_mode="scf",
    )
    assert_abs_close(br_6s.f_rel_point, 5149.7006, abs_tol=0.02)
    assert_abs_close(br_6s.f_rel_finite, 4579.5536, abs_tol=0.02)
    assert_abs_close(br_6s.br_fraction, -0.110715, abs_tol=5e-5)
    assert_abs_close(pref.p_orbital_mhz * br_6s.f_rel_finite / 1e3, 594.24, abs_tol=0.05)


def test_4c_dhf_optical_field_shift_cs_like_po() -> None:
    """Finite-Gaussian 4c DCB optical field shift breaks +1 THz/fm² in Cs-like Po XXX*."""
    core_xe = closed_shell_config(54)
    cfg_4f = core_xe + [SubshellSpec(4, +3, 1.0)]
    cfg_6s = core_xe + [SubshellSpec(6, -1, 1.0)]
    f_fs = optical_field_shift_ghz_per_fm2(
        84,
        cfg_4f,
        cfg_6s,
        rms_radius_fm=5.5704,
        delta_r_fm=0.02,
        breit_mode="scf",
    )
    assert f_fs > 1000.0  # First > +1 THz/fm^2 Cs-like field shift
    assert_abs_close(f_fs, +1042.175, abs_tol=0.3)


def test_lamb_shielding_and_langevin_diamagnetism_from_orbitals() -> None:
    """Nuclear diamagnetic Lamb shielding (ppm) and Langevin susceptibility from orbitals."""
    # Po82+ (1s^2) nonrelativistic limit: 2970.98 ppm (dst-084polonium.tex)
    res_po_he = solve_dhf(84, [SubshellSpec(1, -1, 2.0)], c_light=1e4, breit_mode="none", compute_x2c=False)
    assert_abs_close(lamb_shielding_ppm(res_po_he.orbitals, CD), 2970.98, abs_tol=0.2)

    # Neutral Ne I closed shell (10e): fast exact benchmark
    res_ne = solve_dhf(10, closed_shell_config(10), c_light=1e4, breit_mode="none", compute_x2c=False)
    assert_abs_close(lamb_shielding_ppm(res_ne.orbitals, CD), 552.3, abs_tol=0.5)
    chi_ne = dhf_langevin_chi_cgs(res_ne.orbitals, CD)
    assert -8.0 < chi_ne < -7.0
    assert_abs_close(langevin_diamagnetic_chi_cgs(81.3091, CD), -64.398, abs_tol=0.02)


def test_4c_slater_integrals_and_ic_ci_multiplets() -> None:
    """Relativistic Slater integrals and exact 4c+IC+CI ``p²/p³/p⁴`` solvers."""
    # Verify exact 4c Slater R^2, F^2 extraction on light Ne-core Ar I (3p^6) fast benchmark
    res_ar = solve_dhf(18, closed_shell_config(18), breit_mode="none", compute_x2c=False)
    assert res_ar.grid is not None
    o3p12 = res_ar.orbitals[(3, +1)]
    o3p32 = res_ar.orbitals[(3, -2)]
    f2_32 = dhf_slater_integral(o3p32, o3p32, o3p32, o3p32, 2, res_ar.grid) * HA
    r2_1232 = dhf_slater_integral(o3p12, o3p32, o3p32, o3p12, 2, res_ar.grid) * HA
    assert f2_32 > 0.0 and r2_1232 > 0.0
    assert_rel_close(r2_1232, f2_32, rel_tol=0.02)

    # Full Po III (6p^2), Po II (6p^3), Po I (6p^4), and Se-like Po LI IC+CI verification
    ic2 = solve_ic_p2(2.5471, 5.8664, 5.2834, 5.2340, ci_1s0_offset=1.0039 - 0.2733)
    assert_abs_close(ic2.ground_shift_ev, -0.2955, abs_tol=0.001)
    assert_abs_close(ic2.jj_purity, 0.9624, abs_tol=0.001)
    assert_abs_close(ic2.levels_cm["3P1"], 18665.8, abs_tol=2.0)
    assert_abs_close(ic2.levels_cm["1S0"], 57446.8, abs_tol=5.0)

    ic3 = solve_ic_p3(2.3810, 5.5062, 4.9296, 4.8698, ci_2p=0.4986)
    assert_abs_close(ic3.ground_shift_ev, -0.5824, abs_tol=0.002)
    assert_abs_close(ic3.jj_purity, 0.8745, abs_tol=0.002)
    assert_abs_close(ic3.lande_g, 1.6418, abs_tol=0.002)

    ic4 = solve_ic_p4(2.2099, 5.1360, 4.5354, 4.3976, ci_1s0=0.6719)
    assert_abs_close(ic4.ground_shift_ev, -0.3282, abs_tol=0.002)
    assert_abs_close(ic4.jj_purity, 0.9677, abs_tol=0.002)
    assert_abs_close(ic4.lande_g, 1.4122, abs_tol=0.002)
    assert_abs_close(ic4.levels_cm["3P0"], 6782.0, abs_tol=5.0)
    assert_abs_close(ic4.levels_cm["3P1"], 16813.3, abs_tol=5.0)
    assert_abs_close(ic4.levels_cm["3P0_minus_3P1"], -10031.2, abs_tol=5.0)
    assert_abs_close(ic4.levels_cm["1S0"], 43976.4, abs_tol=8.0)

    se_like = solve_ic_p4_cation_ls(1002501.52, 35.6260, 2.9733)
    assert se_like["t_inv_k"] > 2_000_000.0
    assert_abs_close(se_like["t_inv_k"], 2023577.3, abs_tol=10.0)


# ---------------------------------------------------------------------------
# 4. Pauli--Stark & Uncoupled V^N polarizability
# ---------------------------------------------------------------------------


def test_uncoupled_vn_pauli_stark_polarizability_po_3p_sequence() -> None:
    """Uncoupled ``V^N`` polarizability reproduces Po ``3p^{1..6}`` Table ``tab:po-polar``."""
    core_mg = closed_shell_config(12)
    expected = {
        1: (0.0042, -0.0001),
        2: (0.0044, +0.0001),
        3: (0.0044, 0.0),
        4: (0.0042, -0.0001),
        5: (0.0040, +0.0001),
        6: (0.0036, 0.0),
    }
    prev_fock = None
    for n_p, (a0_exp, a2_exp) in expected.items():
        occ12 = min(2, n_p)
        occ32 = max(0, n_p - 2)
        cfg = (
            core_mg
            + ([SubshellSpec(3, +1, float(occ12))] if occ12 else [])
            + ([SubshellSpec(3, -2, float(occ32))] if occ32 else [])
        )
        res = solve_dhf(
            84, cfg, c_light=1e4, breit_mode="none", compute_x2c=False, initial_fock=prev_fock
        )
        prev_fock = res.fock_matrices
        pol = uncoupled_vn_polarizability(res, 3, n_p)
        assert_abs_close(pol.alpha_0, a0_exp, abs_tol=0.0003)
        assert_abs_close(pol.alpha_2, a2_exp, abs_tol=0.0001)
        if n_p in (3, 6):
            assert_abs_close(pol.alpha_2, 0.0, abs_tol=1e-12)
        elif n_p in (1, 4):
            assert pol.alpha_2 < 0.0
        else:
            assert pol.alpha_2 > 0.0


def test_pauli_stark_two_param_period2_sign_law() -> None:
    """Two-parameter Pauli--Stark functional satisfies ``(+1, -1, 0, +1)`` on Period-2 STOs."""
    bs, bp = 1.29, 1.21
    r1_s = math.factorial(5) / (24.0 * (2.0 * bs))
    r2_s = math.factorial(6) / (24.0 * (2.0 * bs) ** 2)
    r3_s = math.factorial(7) / (24.0 * (2.0 * bs) ** 3)
    r1_p = math.factorial(5) / (24.0 * (2.0 * bp))
    r2_p = math.factorial(6) / (24.0 * (2.0 * bp) ** 2)
    r3_p = math.factorial(7) / (24.0 * (2.0 * bp) ** 3)
    x1 = ((2 * bs) ** 2.5 * (2 * bp) ** 2.5 / 24.0) * math.factorial(5) / ((bs + bp) ** 6)
    x2 = ((2 * bs) ** 2.5 * (2 * bp) ** 2.5 / 24.0) * math.factorial(6) / ((bs + bp) ** 7)

    p1 = pauli_stark_two_param(1, r1_s, r2_s, r3_s, r1_p, r2_p, r3_p, x1, x2)
    p2 = pauli_stark_two_param(2, r1_s, r2_s, r3_s, r1_p, r2_p, r3_p, x1, x2)
    p3 = pauli_stark_two_param(3, r1_s, r2_s, r3_s, r1_p, r2_p, r3_p, x1, x2)
    p4 = pauli_stark_two_param(4, r1_s, r2_s, r3_s, r1_p, r2_p, r3_p, x1, x2)
    assert p1.alpha_2 > 0.0
    assert p2.alpha_2 < 0.0
    assert_abs_close(p3.alpha_2, 0.0, abs_tol=1e-12)
    assert p4.alpha_2 > 0.0


# ---------------------------------------------------------------------------
# 5. Bounds, jellium, rotors, and polyhedron helpers
# ---------------------------------------------------------------------------


def test_bounds_jellium_rotors_and_polyhedra_helpers() -> None:
    """Herbst--Salpeter, Pauli-CI, hardness, London C6, jellium critical ``r_c``, rotors, polyhedra."""
    hs1, hsn = herbst_salpeter_floor_ev(84)
    assert_abs_close(hs1, -373034.09, abs_tol=0.05)
    assert_abs_close(hsn / 1e6, -31.334864, abs_tol=5e-6)

    assert_abs_close(pauli_ci_secular_shift(17.3782, 0.016378, HA), 0.6719, abs_tol=0.005)
    eta_c, chi_m = chemical_hardness_and_en(NIST["Po_I1"].value, NIST["Po_EA"].value)
    assert_abs_close(eta_c, 3.5090, abs_tol=0.001)
    assert_abs_close(chi_m, 4.9090, abs_tol=0.001)
    assert_abs_close(london_c6_ha_a06(39081.19 * cm_to_ev(CD) / HA, 44.0), 258.6, abs_tol=0.5)

    # Ashcroft jellium equilibrium & critical r_c for Po z=4
    i4 = sum(NIST[f"Po_I{k}"].value for k in range(1, 5))
    bcc = solve_ashcroft_jellium(4, i4, 1.2131, MADELUNG_CONSTANTS["bcc"])
    sc = solve_ashcroft_jellium(4, i4, 1.2131, MADELUNG_CONSTANTS["sc"])
    assert bcc.e_coh_ev > 1.50 and sc.e_coh_ev < -0.50
    assert_abs_close(bcc.e_coh_ev, +1.570, abs_tol=0.02)
    assert_abs_close(sc.e_coh_ev, -0.583, abs_tol=0.02)
    assert_abs_close(jellium_critical_rc(4, i4, MADELUNG_CONSTANTS["bcc"]), 1.2460, abs_tol=5e-4)
    assert_abs_close(
        jellium_critical_rc(4, i4, MADELUNG_CONSTANTS["bcc"], target_ecoh_ev=1.50),
        1.2146,
        abs_tol=5e-4,
    )

    # Diatomic and bent XY2 rotors
    assert_abs_close(diatomic_rotor_cm(209.9828736, 209.9828736, 2.864), 0.01957, abs_tol=5e-5)
    a0, b0, c0 = bent_xy2_rotor_cm(209.9828736, 1.00782503223, 1.773, 89.6)
    assert_abs_close(a0, 5.35842, abs_tol=5e-4)
    assert_abs_close(b0, 5.33484, abs_tol=5e-4)
    assert_abs_close(c0, 2.67330, abs_tol=5e-4)

    # Axial polyhedron chord counts match C(84, 2) = 3486
    assert len(zero_pole_lengths(7, [0.08, 0.26, 0.42, 0.59, 0.74, 0.92])) == 3486
    assert len(one_pole_lengths(83, [-0.005838])) == 3486
    assert len(two_pole_lengths(41, [0.415318])) == 3486
    assert hc_over_kb_cm_k(CD) > 1.43
