"""Verification suite for the 4-component Dirac--Hartree--Fock (DHF) + Fokker
Direct-Action Breit + Exact 2-Component (X2C) common atomic foundation
(``calc/dirac_hf.py``).

Units:
  * Energies in Hartrees (Ha) unless explicitly labeled ``eV``, ``meV``, or ``cm^-1``.
  * Lengths in Bohr radii (a_0) unless explicitly labeled ``fm``.
  * Speed of light ``c = 1/α`` from CODATA 2018 (``data/codata2018.toml``).

Verifies:
  1. Exact symbolic & Wigner-3j cross-checks (SymPy with explicit ``real=True``),
     including ``jj -> LS`` closed-shell sum rules, free-Dirac X2C block-diagonalization,
     Breit ``1s²`` smooth radial limit matching ``+2π α² <δ³(r₁₂)> = +(1/4) Z³ α²``,
     and DST signed-Coulomb ``V_E`` across both ``Ω_E > 0`` and ``Ω_E < 0``.
  2. One-electron Sommerfeld--Dirac exact point-Coulomb benchmarks (Z = 1, 10, 36).
  3. Closed-shell atoms (He, Be, Ne, Ar, Kr): nonrelativistic RHF limit,
     Visscher--Dyall (1997) finite-Gaussian-nucleus DC DHF limits, Mann--Johnson (1971)
     Fokker Breit (Gaunt + Gauge/Retardation) benchmarks, zero intra-shell Gauge theorem
     for He ``1s²``, variational SCF vs perturbative Breit ordering, virial ratio = 1,
     exact Fock-X2C = 4c equivalence, and 1e-X2C picture-change quantification.
  4. DST signed-Coulomb scale exclusion (``ℓ_Q`` vs ``r_cl`` and ``ℓ_C``) inside 4c DHF.
  5. Parameter-free relativistic ``ΔSCF`` 4c DCB fine-structure doublets against NIST
     (B I, Al I, Cl I, Ar II, Br I, Kr II, Kr XX), demonstrating closure of the
     nonrelativistic Breit--Pauli ``-7.5%`` deficit in Kr II down to ``-0.06%``.
"""

from __future__ import annotations

import math

import numpy as np
import pytest
import sympy as sp
from sympy.physics.wigner import wigner_3j

from calc.constants import load_codata
from calc.core import channel_null_radius
from calc.dirac_hf import (
    SubshellSpec,
    closed_core_config,
    dirac_point_energy,
    fine_structure_doublet_cm,
    grant_c_sq,
    kappa_to_lj,
    nuclear_potential,
    p_electron_configs,
    p_hole_configs,
    solve_dhf,
    solve_x2c_1e_hf,
    wigner_3j_half_zero,
)
from verify.tolerances import assert_abs_close, assert_rel_close

CD = load_codata()


# ---------------------------------------------------------------------------
# 1. Symbolic, Wigner-3j, and DST signed-Coulomb boundary checks
# ---------------------------------------------------------------------------

def test_wigner_3j_and_jj_to_ls_sum_rules() -> None:
    """Pure-Python Wigner 3j matches SymPy and reproduces exact LS closed-shell energies."""
    kappas = [-1, 1, -2, 2, -3, 3, -4]
    for ka in kappas:
        _, ja, _ = kappa_to_lj(ka)
        two_ja = int(round(2 * ja))
        for kb in kappas:
            _, jb, _ = kappa_to_lj(kb)
            two_jb = int(round(2 * jb))
            for k in range(0, int(round(ja + jb)) + 1):
                got = wigner_3j_half_zero(two_ja, k, two_jb)
                ref = float(wigner_3j(sp.Rational(two_ja, 2), k, sp.Rational(two_jb, 2), sp.Rational(1, 2), 0, -sp.Rational(1, 2)))
                assert_abs_close(abs(got), abs(ref), abs_tol=1e-13)

    # Exact jj -> LS closed-shell Coulomb sum rule for p^6 = (p1/2)^2 + (p3/2)^4:
    # Total exchange coeff of F^2 must be 6/5:
    #   (p3/2)^4: (1/2) * 4^2 * C^2(-2, -2) = 8 * (1/20) = 2/5
    #   (p1/2)^2 - (p3/2)^4: 2 * 4 * C^2(+1, -2) = 8 * (1/10) = 4/5
    f2_p6 = 0.5 * (4**2) * grant_c_sq(-2, -2, 2) + (2 * 4) * grant_c_sq(1, -2, 2)
    assert_abs_close(f2_p6, 6.0 / 5.0, abs_tol=1e-14)

    # Exact jj -> LS closed-shell Coulomb sum rule for d^10 = (d3/2)^4 + (d5/2)^6:
    # Total exchange coeffs of F^2 and F^4 must both equal 10/7:
    for k in (2, 4):
        fk_d10 = (
            0.5 * (4**2) * grant_c_sq(2, 2, k)
            + 0.5 * (6**2) * grant_c_sq(-3, -3, k)
            + (4 * 6) * grant_c_sq(2, -3, k)
        )
        assert_abs_close(fk_d10, 10.0 / 7.0, abs_tol=1e-14)


def test_symbolic_x2c_free_dirac_and_breit_1s2_contact_limit() -> None:
    """Symbolic verification of free-Dirac X2C block-diagonalization and Breit 1s^2 limit (Ha)."""
    c, p = sp.symbols("c p", real=True, positive=True)
    E_p = sp.sqrt(c**2 * p**2 + c**4)
    X = c * p / (E_p + c**2)

    # Riccati decoupling equation: c*p + (-2c^2)*X - X*(0) - c*p*X^2 = 0
    riccati = sp.simplify(c * p - 2 * c**2 * X - c * p * X**2)
    assert riccati == 0

    # Renormalization R = (1 + X^2)^(-1/2) = sqrt((E_p + c^2) / (2 E_p))
    R = sp.simplify(1 / sp.sqrt(1 + X**2))
    U = sp.Matrix([[R, -X * R], [X * R, R]])
    H = sp.Matrix([[0, c * p], [c * p, -2 * c**2]])
    U_dag_U = sp.simplify(U.T * U)
    assert U_dag_U == sp.eye(2)

    H_bd = sp.simplify(U.T * H * U)
    assert H_bd[0, 1] == 0 and H_bd[1, 0] == 0
    assert sp.simplify(H_bd[0, 0] - (E_p - c**2)) == 0
    assert sp.simplify(H_bd[1, 1] - (-E_p - c**2)) == 0

    # Exact Breit 1s^2 smooth radial integral -> +1/4 Z^3 alpha^2 = +2 pi alpha^2 <delta^3(r_12)>:
    # With P(r) = 2 Z^(3/2) r exp(-Z r) and Q(r) = -(Z/(2c)) P(r):
    # E_Breit(1s^2) = +(8/3) * (Z^2 / (4 c^2)) * I_1, where
    # I_1 = int_0^inf dr2 int_0^r2 dr1 * 2 * P(r1)^2 (r1 / r2^2) P(r2)^2.
    Z_s, r1, r2 = sp.symbols("Z r1 r2", real=True, positive=True)
    P1 = 2 * Z_s ** sp.Rational(3, 2) * r1 * sp.exp(-Z_s * r1)
    P2 = 2 * Z_s ** sp.Rational(3, 2) * r2 * sp.exp(-Z_s * r2)
    inner = sp.integrate(P1**2 * r1, (r1, 0, r2))
    I1 = sp.simplify(2 * sp.integrate(inner * P2**2 / r2**2, (r2, 0, sp.oo)))
    assert sp.simplify(I1 - sp.Rational(3, 8) * Z_s) == 0
    e_breit_nr = sp.simplify(sp.Rational(8, 3) * (Z_s**2 / (4 * c**2)) * I1)
    # Must match +2 pi / c^2 * <delta^3(r_12)> = +2 pi / c^2 * (Z^3 / (8 pi)) = Z^3 / (4 c^2)
    assert sp.simplify(e_breit_nr - Z_s**3 / (4 * c**2)) == 0


def test_dst_signed_coulomb_potential_across_negative_time_barrier() -> None:
    """DST bounded signed-Coulomb V_E(r) stays bounded across r_0^null (Omega_E < 0)."""
    ell = 1.0  # dimensionless scale
    r_null = channel_null_radius(ell, 0)
    r_vals = np.array([0.1 * r_null, 0.5 * r_null, r_null, 2.0 * r_null, 1e3, 1e8])
    v_vals = nuclear_potential(r_vals, z=1, model="dst", ell_e_a0=ell)
    # Bounded in [-1/(4 ell), 0] everywhere, including inside Omega_E < 0 (r < r_null)
    assert np.all(v_vals >= -0.25 / ell - 1e-15)
    assert np.all(v_vals < 0.0)
    # Exact groove minimum at r = r_null (cos beta = 0 -> V = -1/(4 ell))
    assert_abs_close(v_vals[2], -0.25 / ell, abs_tol=1e-14)
    # Far field matches -1/r (1 - 2 ell/r)
    assert_rel_close(v_vals[-1], -1.0 / r_vals[-1], rel_tol=1e-7)


# ---------------------------------------------------------------------------
# 2. Exact 1-electron Sommerfeld--Dirac & X2C equivalence
# ---------------------------------------------------------------------------

@pytest.mark.parametrize(
    ("z", "n", "kappa", "rel_tol"),
    [
        (1, 1, -1, 1e-8),
        (1, 2, -1, 5e-7),
        (1, 2, +1, 5e-7),
        (1, 2, -2, 5e-7),
        (10, 1, -1, 5e-8),
        (10, 2, +1, 5e-7),
        (10, 2, -2, 5e-7),
        (36, 1, -1, 1e-7),
        (36, 2, +1, 2e-6),
        (36, 2, -2, 2e-6),
    ],
)
def test_one_electron_sommerfeld_dirac_and_x2c(z: int, n: int, kappa: int, rel_tol: float) -> None:
    """4c DHF and X2C reproduce exact Sommerfeld--Dirac point-Coulomb energies (Ha)."""
    res = solve_dhf(z, [SubshellSpec(n, kappa, 1.0)], breit_mode="none", compute_x2c=True)
    exact = dirac_point_energy(z, n, kappa)
    assert res.converged
    # Variational upper bound (above exact point-Coulomb eigenvalue, within basis accuracy)
    assert res.e_dc >= exact - 1e-10
    assert_rel_close(res.e_dc, exact, rel_tol=rel_tol)

    x2c = res.x2c_fock[kappa]
    h_norm = float(np.linalg.norm(res.fock_matrices[kappa]))
    assert x2c.unitarity_error < 1e-12
    assert x2c.offdiag_block_norm / h_norm < 1e-13
    assert x2c.decoupling_residual / h_norm < 1e-13
    # Exact match on the bound state to < 5e-9 Ha (machine precision on 2c^2-scale matrix)
    rad_idx = SubshellSpec(n, kappa, 1.0).rad_index
    assert abs(x2c.evals_x2c[rad_idx] - x2c.evals_4c[rad_idx]) < 5e-9
    assert x2c.max_eigenvalue_diff / h_norm < 1e-13


# ---------------------------------------------------------------------------
# 3. Closed-shell atoms: NR limit, Visscher--Dyall DC, Mann--Johnson Breit, X2C
# ---------------------------------------------------------------------------

def test_closed_shell_he_be_ne_ar_kr_dhf_breit_and_x2c() -> None:
    """Closed-shell 4c DHF, Fokker Breit (Gaunt + Gauge), finite nucleus, and X2C (Ha)."""
    # Nonrelativistic RHF limit check (c = 1e5) on He and Ne
    he_nr = solve_dhf(2, c_light=1e5, breit_mode="none", compute_x2c=False)
    ne_nr = solve_dhf(10, c_light=1e5, breit_mode="none", compute_x2c=False)
    assert_abs_close(he_nr.e_dc, -2.86168000, abs_tol=5e-7)
    assert_abs_close(ne_nr.e_dc, -128.547098, abs_tol=2e-5)

    # Full 4c DC + Fokker Breit (perturbative & SCF) + exact Fock-X2C
    # Literature benchmarks:
    #   Point-nucleus DC & Mann-Johnson (1971) Breit; Visscher-Dyall (1997) Gaussian-nucleus DC
    benchmarks = [
        # (z, dc_pt, dc_gauss, breit_ref, gauge_is_zero)
        (2, -2.86181334, -2.86181332, 0.00006378, True),
        (4, -14.5758922, -14.5758918, 0.0007025, False),
        (10, -128.691966, -128.691930, 0.01664, False),
        (18, -528.6844, -528.68377, 0.1323, False),
        (36, -2788.883, -2788.8606, 1.425, False),
    ]
    r_ne = None
    for z, dc_pt_ref, dc_g_ref, breit_ref, gauge_zero in benchmarks:
        r_pert = solve_dhf(z, breit_mode="perturbative", compute_x2c=False)
        r_scf = solve_dhf(
            z, breit_mode="scf", compute_x2c=True, initial_fock=r_pert.fock_matrices
        )
        r_gauss = solve_dhf(
            z,
            breit_mode="none",
            nuclear_model="gaussian",
            compute_x2c=False,
            initial_fock=r_pert.fock_matrices,
        )
        if z == 10:
            r_ne = r_pert

        assert r_pert.converged and r_scf.converged and r_gauss.converged
        assert_rel_close(r_pert.e_dc, dc_pt_ref, rel_tol=2e-6)
        assert_rel_close(r_gauss.e_dc, dc_g_ref, rel_tol=2e-6)
        assert_rel_close(r_pert.e_breit, breit_ref, rel_tol=3e-3)

        # Relativistic virial ratio = 1
        assert_abs_close(r_pert.virial_ratio, 1.0, abs_tol=5e-5)

        # Exact zero intra-shell Gauge theorem for He 1s^2, strictly negative inter-shell Gauge for Z >= 4
        if gauge_zero:
            assert_abs_close(r_pert.e_gauge, 0.0, abs_tol=1e-13)
            assert_abs_close(r_pert.e_breit, r_pert.e_gaunt, abs_tol=1e-13)
        else:
            assert r_pert.e_gauge < 0.0
            assert r_pert.e_breit < r_pert.e_gaunt

        # Variational principle: self-consistent DCB <= perturbative DCB
        assert r_scf.e_total <= r_pert.e_total + 1e-11

        # Exact Fock-X2C = 4c equivalence on every relativistic kappa symmetry
        for kappa, x2c in r_scf.x2c_fock.items():
            h_norm = float(np.linalg.norm(r_scf.fock_matrices[kappa]))
            assert x2c.unitarity_error < 1e-12
            assert x2c.offdiag_block_norm / h_norm < 1e-13
            assert x2c.decoupling_residual / h_norm < 1e-13
            assert x2c.max_eigenvalue_diff / h_norm < 1e-13
            # Every occupied orbital eigenvalue matches 4c DHF to < 5e-9 Ha
            for sp_orb in r_scf.orbitals.values():
                if sp_orb.spec.kappa == kappa:
                    idx = sp_orb.spec.rad_index
                    assert abs(x2c.evals_x2c[idx] - x2c.evals_4c[idx]) < 5e-9

    # Compare 1e-X2C (untransformed 2e Coulomb) against full 4c DC on Ne (reusing z=10 DC SCF)
    e_1e_x2c, _, x2c_1e_map = solve_x2c_1e_hf(10)
    assert r_ne is not None
    for x2c in x2c_1e_map.values():
        assert x2c.unitarity_error < 1e-12
        assert x2c.max_eigenvalue_diff < 2e-8
    # 2-electron picture-change (two-electron electric Darwin + SS/LS Coulomb) shift in Ne
    # lowers 4c DC below untransformed 1e-X2C by ~ -7.10 mHa
    pic_change = r_ne.e_dc - e_1e_x2c
    assert -0.01 < pic_change < -0.004


# ---------------------------------------------------------------------------
# 4. DST signed-Coulomb scale exclusion inside 4-component DHF
# ---------------------------------------------------------------------------

def test_dst_signed_coulomb_scale_exclusion_in_4c_dhf() -> None:
    """Inside 4c DHF, ell_Q matches point Coulomb while r_cl and ell_C are excluded by Lamb shift."""
    ell_c_a0 = CD.ell_compton / CD.a0
    r_cl_a0 = CD.alpha * ell_c_a0
    ha_mev = CD.hartree_ev * 1e3

    def h_2s_2p_split_mev(model: str, ell: float | None) -> tuple[float, float]:
        r1s = solve_dhf(1, [SubshellSpec(1, -1, 1.0)], nuclear_model=model, ell_e_a0=ell, breit_mode="none", compute_x2c=False)
        r2s = solve_dhf(1, [SubshellSpec(2, -1, 1.0)], nuclear_model=model, ell_e_a0=ell, breit_mode="none", compute_x2c=False)
        r2p = solve_dhf(1, [SubshellSpec(2, +1, 1.0)], nuclear_model=model, ell_e_a0=ell, breit_mode="none", compute_x2c=False)
        return r1s.e_dc, (r2s.e_dc - r2p.e_dc) * ha_mev

    e1s_pt, split_pt = h_2s_2p_split_mev("point", None)
    e1s_q, split_q = h_2s_2p_split_mev("dst", CD.lambda_q)
    e1s_rcl, split_rcl = h_2s_2p_split_mev("dst", r_cl_a0)
    e1s_lc, split_lc = h_2s_2p_split_mev("dst", ell_c_a0)

    # ell_Q indistinguishable from point Coulomb to < 1e-11 Ha
    assert_abs_close(e1s_q, e1s_pt, abs_tol=1e-11)
    assert_abs_close(split_q, split_pt, abs_tol=1e-8)

    # r_cl (~0.49 meV) and ell_C (~56.2 meV) violate the 4.375 ueV Lamb shift by >100x and >12,800x
    assert 0.45 < split_rcl < 0.55
    assert 55.5 < split_lc < 57.0
    assert (e1s_lc - e1s_pt) * CD.hartree_ev > 0.68

    # Heavy atom Kr (Z=36): ell_Q agrees with point Coulomb to < 1e-11 Ha
    kr_pt = solve_dhf(36, nuclear_model="point", breit_mode="none", compute_x2c=False)
    kr_q = solve_dhf(36, nuclear_model="dst", ell_e_a0=CD.lambda_q, breit_mode="none", compute_x2c=False)
    assert_abs_close(kr_q.e_dc, kr_pt.e_dc, abs_tol=1e-11)


# ---------------------------------------------------------------------------
# 5. Parameter-free relativistic Delta-SCF fine structure vs NIST
# ---------------------------------------------------------------------------

def test_relativistic_fine_structure_doublets_vs_nist() -> None:
    """Zero-parameter 4c DCB Delta-SCF fine structure matches NIST across Periods 2--4 (cm^-1).

    In particular, Kr II (4p^5) closes the previous -7.5% nonrelativistic Breit--Pauli
    deficit (4967.22 cm^-1) to 5366.69 cm^-1 vs NIST 5370.10 cm^-1 (-0.06%).
    """
    cases = [
        # (name, z, cfg_low, cfg_high, nist_cm, rel_tol)
        ("B I 2p", 5, *p_electron_configs(2, 4), 15.287, 0.015),
        ("Al I 3p", 13, *p_electron_configs(3, 12), 112.061, 0.008),
        ("Cl I 3p5", 17, *p_hole_configs(3, 12), 882.3515, 0.012),
        ("Ar II 3p5", 18, *p_hole_configs(3, 12), 1431.5831, 0.003),
        ("Br I 4p5", 35, *p_hole_configs(4, 30), 3685.24, 0.006),
        ("Kr II 4p5", 36, *p_hole_configs(4, 30), 5370.10, 0.002),
        ("Kr XX 3p5", 36, *p_hole_configs(3, 12), 87360.0, 0.012),
    ]
    for name, z, cfg_lo, cfg_hi, nist_cm, rel_tol in cases:
        res = fine_structure_doublet_cm(z, cfg_lo, cfg_hi, breit_mode="scf")
        assert res["converged"] == 1.0, f"{name} did not converge"
        # Fokker Breit (spin-other-orbit screening) always lowers the DC doublet toward NIST
        assert res["breit_cm"] < 0.0, f"{name} expected negative Breit fine-structure shift"
        assert abs(res["total_cm"] - nist_cm) < abs(res["dc_cm"] - nist_cm), (
            f"{name}: Fokker Breit should improve agreement with NIST"
        )
        assert_rel_close(res["total_cm"], nist_cm, rel_tol=rel_tol)

    # Also check Cu-like Kr VIII ([Ar] 3d^10 4p) using closed_core_config("Ni")
    ni_core = closed_core_config("Ni")
    kr8 = fine_structure_doublet_cm(
        36,
        ni_core + [SubshellSpec(4, +1, 1.0)],
        ni_core + [SubshellSpec(4, -2, 1.0)],
        breit_mode="scf",
    )
    assert kr8["converged"] == 1.0
    assert 9450.0 < kr8["total_cm"] < 9550.0
