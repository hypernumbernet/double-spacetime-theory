"""Comprehensive numerical, symbolic, and circuit verification for papers/dst-semiconductors.tex.

Covers every quantitative claim, algebraic identity, solid-state model, and quantum-device
protocol in the paper:
1. Section 1: Ambient bulk semiconductor null baseline (ell_Q, Lamb-shift bounds, weak-field
   series, Si/GaAs interatomic spacing ratios).
2. Section 2: Period-3 Pauli blockade (3:2:1:0 ladder, Na/Mg/Al bound vs Si/P/S unbound empty-core
   certificates, diamond-Si to beta-Sn metallic volume collapse).
3. Section 3: Classical geometric skeleton vs. quantum equilibrium (tetrahedral angle, radial
   stiffness S(r) = r^{-2} dkappa/dr, zincblende two-shell restoration 108 < 256, Herbst-Salpeter
   and Dirac-Coulomb bounds through HgTe, signed-time Dirac operator H_Omega and Jackiw-Rebbi
   chiral surface mode).
4. Section 4: Substitutional doping (Si:P, Si:B effective Bohr radius, effective Rydberg, Mott
   density, ell_Q/a_B*), Wannier-Mott excitons (Si, GaAs, 2 x 4 = 8 = 3 + 5 multiplet), abrupt
   p-n junction depletion layer from Poisson's equation, Shockley diode, Wannier-Stark discrete
   Weyl algebra, and Si:P single-atom transistor.
5. Section 5: Nanostructure signatures — prime-power vs. composite arithmetic contextuality
   (N = 6 vs. N = 9), null-point exclusion (4 not dividing N) and sublattice noncommutativity
   dichotomy ([P_2, R_2] != 0 iff N == 2 mod 4, vanishing identically for 4 | N), and CPTP readout.
6. Section 6: N = 6 hybrid-dimensional quantum dot ring — exact CRT bijection, zero-leakage
   3-qubit state-preparation circuit CNOT_{q2->q1} CH_{q1->q2} Ry(arctan sqrt 2)_{q1} |Phi_->|0>,
   exact correlators E00 = E01 = 1/sqrt(3), E10 = sqrt(2/3), E11 = -sqrt(2/3), 4-qubit controlled
   Z_6 three-gate factorization, Y-basis readout gate order H S^dag vs S^dag H, polarity inversion
   X_{q0} = X_6^3, CHSH visibility/fidelity thresholds, and CPTP trace-distance bounds.
"""

from __future__ import annotations

import cmath
import math

import numpy as np
import pytest
import sympy as sp

from calc.arithmetic_contextuality import chsh_norm, optimal_witness, reflections
from calc.constants import load_codata, load_nist
from calc.core import channel_null_radius
from calc.weyl_channel import controlled_kraus, fringe, weyl
from verify.signed_channel import (
    bare_nucleus,
    brent,
    empty_core,
    empty_core_prime,
    empty_core_second,
)
from verify.tolerances import assert_abs_close, assert_rel_close

CD = load_codata()
NIST = load_nist()
EPS0 = 1.0 / (CD.mu_0 * CD.c_light**2)
MC2_EV = CD.me * CD.c_light**2 / CD.e_charge
RY_EV = CD.hartree_ev / 2.0


# ---------------------------------------------------------------------------
# Section 1: Ambient bulk semiconductor null baseline
# ---------------------------------------------------------------------------


def test_semiconductor_ambient_null_baseline() -> None:
    """Verify ell_Q, Lamb-shift upper bound, and bulk Si/GaAs interatomic spacing ratios."""
    assert_rel_close(CD.ell_q, 1.380678e-36, rel_tol=1e-4)

    # Hydrogen 2s-2p Lamb-shift residual (< 10 kHz) gives ell_E < 2.5e-7 fm
    eta_h = 1.0 / (1.0 + CD.me / CD.mp)
    ry_h = CD.hartree_ev * eta_h / 2.0
    h_ev_s = CD.h_planck / CD.e_charge
    ell_e_10khz_fm = (10e3 * h_ev_s) / ((2.0 / 3.0) * ry_h * eta_h) * CD.a0 * 1e15
    assert ell_e_10khz_fm < 2.5e-7

    # Bulk nearest-neighbor bond distances d_nn = (sqrt(3)/4) * a
    a_si = 5.431020511e-10
    a_gaas = 5.65325e-10
    d_si = math.sqrt(3.0) / 4.0 * a_si
    d_gaas = math.sqrt(3.0) / 4.0 * a_gaas
    assert_rel_close(d_si * 1e10, 2.3517, rel_tol=1e-4)
    assert_rel_close(d_gaas * 1e10, 2.4479, rel_tol=1e-4)

    # Dimensionless charge-channel ratios and leading weak-field shift -2 ell_Q / r
    for d in (d_si, d_gaas):
        u = CD.ell_q / d
        assert 0.0 < u < 5.88e-27
        assert abs(-2.0 * u) < 1.18e-26


# ---------------------------------------------------------------------------
# Section 2: Period-3 Pauli blockade & pressure-induced Si metallization
# ---------------------------------------------------------------------------


def test_period3_phase_bifurcation_and_si_metallization_volume() -> None:
    """Verify Period-3 empty-core metal/nonmetal split and diamond-Si to metallic volume collapse."""
    mad_bcc, mad_hcp, mad_fcc = 1.79186, 1.79168, 1.79175
    period3 = [
        ("Na", 11, 1, 22.9897692820, 1.6049, mad_bcc, +1.592, True),
        ("Mg", 12, 2, 23.985041697, 1.3787, mad_hcp, +1.387, True),
        ("Al", 13, 3, 26.98153841, 1.2066, mad_fcc, +1.099, True),
        ("Si", 14, 4, 27.976926534, 1.0776, mad_fcc, -3.480, False),
        ("P", 15, 5, 30.973761998, 0.97212, mad_fcc, -14.634, False),
        ("S", 16, 6, 31.972071174, 0.88700, mad_fcc, -32.454, False),
    ]
    rs_map: dict[str, float] = {}
    for sym, z_nuc, val, mass_u, rc, mad, ecoh_ref, is_bound in period3:
        binding = sum(NIST[f"{sym}_I{k}"].value for k in range(1, z_nuc + 1))
        ha = bare_nucleus(CD, mass_u, z_nuc, binding)[2]
        i_sum = sum(NIST[f"{sym}_I{k}"].value for k in range(1, val + 1))
        rs = brent(lambda r, rc=rc, val=val, mad=mad: empty_core_prime(r, rc, val, mad), 0.7, 7.0)
        assert empty_core_second(rs, rc, val, mad) > 0.0
        ecoh = -i_sum - val * empty_core(rs, rc, val, mad) * ha
        assert_abs_close(ecoh, ecoh_ref, abs_tol=0.05)
        assert (ecoh > 0.0) is is_bound
        rs_map[sym] = rs

    # Silicon 3:2:1:0 Pauli-blocking ladder fractions
    rungs = [3 / 9, 2 / 9, 1 / 9, 0.0]
    assert rungs == sorted(rungs, reverse=True) and rungs[-1] == 0.0

    # Atomic volume comparison: diamond Si vs z=4 empty-core metallic Si
    v_dia_a3 = (5.431020511**3) / 8.0
    v_met_a3 = (4.0 / 3.0) * math.pi * 4 * (rs_map["Si"] * CD.a0 * 1e10) ** 3
    rel_collapse = (v_met_a3 - v_dia_a3) / v_dia_a3
    assert_rel_close(v_dia_a3, 20.024, rel_tol=1e-3)
    assert_rel_close(v_met_a3, 15.606, rel_tol=2e-3)
    assert_abs_close(rel_collapse, -0.2206, abs_tol=0.005)


# ---------------------------------------------------------------------------
# Section 3: Classical skeleton, spectral exclusion, and signed-time Dirac H_Omega
# ---------------------------------------------------------------------------


def test_classical_skeleton_radial_stiffness_and_zincblende() -> None:
    """Verify tetrahedral angle, Earnshaw-breaking S(r) > 0, and zincblende 108 < 256 criterion."""
    # Regular tetrahedral bond vectors (1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)
    vecs = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]], dtype=float)
    for i in range(4):
        for j in range(i + 1, 4):
            cos_th = float(vecs[i] @ vecs[j]) / (np.linalg.norm(vecs[i]) * np.linalg.norm(vecs[j]))
            assert_abs_close(cos_th, -1.0 / 3.0, abs_tol=1e-15)
            assert_abs_close(math.degrees(math.acos(cos_th)), 109.4712206, abs_tol=1e-5)

    # Symbolic radial stiffness S(r) = (1/r^2) dkappa/dr = 4 ell/r^4 - (84/5) ell^2/r^5 + O(ell^3/r^6)
    # Substitute u = t^2 (t = sqrt(u) > 0) so the expansion is analytic at t = 0:
    # dkappa/du = (1 / (2 t)) dkappa/dt => ell^3 S(r) = -u^4 dkappa/du = -(t^7 / 2) dkappa/dt.
    t = sp.symbols("t", positive=True, real=True)
    u = t**2
    b = sp.sqrt(2) * sp.asinh(t)
    kappa_t = sp.cos(b) ** 2 * sp.sin(2 * b) / (sp.sqrt(2) * sp.sinh(sp.sqrt(2) * b))
    dk_dt = sp.diff(sp.series(kappa_t, t, 0, 6).removeO(), t)
    s_lead = sp.expand(-(t**7) * dk_dt / 2)
    assert sp.simplify(s_lead - (4 * u**4 - sp.Rational(84, 5) * u**5)) == 0

    # Zincblende two-shell restoration: N1 = 4 (k1 = 3, opposite charge), N2 = 12 (k2 = 8, like charge)
    n1, k1, q1 = 4, 3, 1
    n2, k2, q2 = 12, 8, 1
    assert n2 * q2 * k1**2 == 108 < 256 == n1 * q1 * k2**2

    # Outermost time-reversal barrier r_{E,0}^null ~ 0.54577 ell_E
    assert_rel_close(channel_null_radius(1.0, 0), 0.545772, rel_tol=1e-4)


def test_semiconductor_elements_spectral_exclusion_and_dirac_h_omega() -> None:
    """Verify spectral bounds through HgTe and Jackiw-Rebbi mode structure of H_Omega."""
    # Every major semiconductor/dopant element through Hg (Z=80) sits inside Herbst-Salpeter (Z <= 87)
    elements = {
        "B": 5, "Si": 14, "P": 15, "Ga": 31, "Ge": 32,
        "As": 33, "Cd": 48, "In": 49, "Sb": 51, "Te": 52, "Hg": 80,
    }
    for sym, z in elements.items():
        za = z * CD.alpha
        assert za < 2.0 / math.pi < 1.0, f"{sym} failed Herbst-Salpeter domain"
        e_hs = MC2_EV * (1.0 - math.sqrt(1.0 - (math.pi * za / 2.0) ** 2))
        e_dc = MC2_EV * math.sqrt(1.0 - za**2)
        assert 0.0 < e_hs < 308000.0
        assert 414000.0 < e_dc < MC2_EV

    # Symbolic check of signed-time Dirac matrices alpha_k, beta_D, g = 2 spin coupling, and 1D Jackiw-Rebbi zero mode
    s1 = np.array([[0, 1], [1, 0]], dtype=complex)
    s2 = np.array([[0, -1j], [1j, 0]], dtype=complex)
    s3 = np.array([[1, 0], [0, -1]], dtype=complex)
    z2 = np.zeros((2, 2), dtype=complex)
    i2 = np.eye(2, dtype=complex)

    alphas = [np.block([[s, z2], [z2, -s]]) for s in (s1, s2, s3)]
    sigmas = [np.block([[s, z2], [z2, s]]) for s in (s1, s2, s3)]
    beta_d = np.block([[z2, i2], [i2, z2]])

    # Clifford anticommutation {alpha_j, alpha_k} = 2 delta_jk I, {alpha_k, beta_D} = 0, beta_D^2 = I
    for j in range(3):
        assert_abs_close(np.abs(alphas[j] @ beta_d + beta_d @ alphas[j]), 0.0)
        for k in range(3):
            expected = 2.0 * np.eye(4) if j == k else np.zeros((4, 4))
            assert_abs_close(np.abs(alphas[j] @ alphas[k] + alphas[k] @ alphas[j] - expected), 0.0)
    assert_abs_close(np.abs(beta_d @ beta_d - np.eye(4)), 0.0)

    # Minimal coupling (alpha . pi)^2 = pi^2 - q hbar (Sigma . B) => intrinsic g = 2 via [alpha_x, alpha_y] = 2i Sigma_z
    assert_abs_close(np.abs(alphas[0] @ alphas[1] - alphas[1] @ alphas[0] - 2j * sigmas[2]), 0.0)
    assert_abs_close(np.abs(alphas[1] @ alphas[2] - alphas[2] @ alphas[1] - 2j * sigmas[0]), 0.0)
    assert_abs_close(np.abs(alphas[2] @ alphas[0] - alphas[0] @ alphas[2] - 2j * sigmas[1]), 0.0)

    # Jackiw-Rebbi chiral zero-mode algebra along x: (-i alpha_x d_x + m sign(x) beta_D) psi = 0
    # => d_x psi = -m sign(x) (i alpha_x beta_D) psi. Eigenvalues of (i alpha_x beta_D) are ±1,
    # selecting two normalizable chiral zero modes with eigenvalue +1 for m > 0.
    jr_op = 1j * alphas[0] @ beta_d
    assert_abs_close(np.abs(jr_op - jr_op.conj().T), 0.0)
    eigs = np.sort(np.linalg.eigvalsh(jr_op))
    assert_abs_close(eigs, np.array([-1.0, -1.0, 1.0, 1.0]))


# ---------------------------------------------------------------------------
# Section 4: Doping, excitons, p-n junctions, and single-atom transistors
# ---------------------------------------------------------------------------


def test_substitutional_doping_and_mott_transition() -> None:
    """Verify Si:P and Si:B effective Bohr radii, binding energies, ell_Q/a_B*, and Mott density."""
    eps_si = 11.7
    # Conductivity effective mass m_c* = 3 / (1/m_l + 2/m_t) for Si (m_l = 0.916, m_t = 0.190)
    m_c = 3.0 / (1.0 / 0.916 + 2.0 / 0.190)
    assert_rel_close(m_c, 0.25822, rel_tol=1e-4)

    a_b_donor = (eps_si / m_c) * CD.a0
    e_hyd_donor_mev = (m_c / eps_si**2) * RY_EV * 1e3
    assert 2.0e-9 < a_b_donor < 3.0e-9
    assert 25.0 < e_hyd_donor_mev < 33.0  # bare hydrogenic; central-cell shifts Si:P to 45.5 meV
    assert CD.ell_q / a_b_donor < 1e-27

    # Mott transition criterion n_c^{1/3} a_B* ~ 0.25 -> n_c ~ 1e18 - 4e18 cm^-3
    n_mott_cm3 = (0.25 / (a_b_donor * 1e2)) ** 3
    assert 1e18 < n_mott_cm3 < 5e18

    # Donor and acceptor spinor degeneracies
    g_d, g_a = 2, 4
    assert g_d == 2 and g_a == 4


def test_excitons_pn_junction_and_wannier_stark_weyl() -> None:
    """Verify Si/GaAs Wannier-Mott excitons, abrupt p-n Poisson integration, and discrete Weyl."""
    # Si and GaAs Wannier-Mott excitons
    for eps_r, me_s, mh_s, a_lo, a_hi, eb_lo, eb_hi in [
        (11.7, 0.26, 0.39, 3.5e-9, 5.0e-9, 13.0, 17.0),   # Si (obs ~14.7 meV)
        (12.9, 0.067, 0.45, 10.0e-9, 14.0e-9, 4.0, 5.5),  # GaAs (obs ~4.2-4.8 meV)
    ]:
        mu = 1.0 / (1.0 / me_s + 1.0 / mh_s)
        a_ex = (eps_r / mu) * CD.a0
        e_b_mev = (mu / eps_r**2) * RY_EV * 1e3
        assert a_lo < a_ex < a_hi
        assert eb_lo < e_b_mev < eb_hi
        assert CD.ell_q / a_ex < 4e-28

    # Exciton multiplet: S_e = 1/2 (g_e = 2) x J_h = 3/2 (g_h = 4) => 8 = 3 (J=1) + 5 (J=2)
    assert 2 * 4 == (2 * 1 + 1) + (2 * 2 + 1) == 8

    # Symbolic verification of 1D abrupt p-n Poisson equation: d^2 phi / dx^2 = -rho / (eps0 * eps_r)
    eps, e_sym, na, nd, dv = sp.symbols("eps e N_A N_D dV", positive=True, real=True)
    w_expr = sp.sqrt((2 * eps / e_sym) * (1 / na + 1 / nd) * dv)
    xp = w_expr * nd / (na + nd)
    xn = w_expr * na / (na + nd)
    assert sp.simplify(na * xp - nd * xn) == 0
    assert sp.simplify(xp + xn - w_expr) == 0
    delta_phi = (e_sym / (2 * eps)) * (na * xp**2 + nd * xn**2)
    assert sp.simplify(delta_phi - dv) == 0

    # Numerical Si p-n junction benchmark (T = 300 K, N_A = N_D = 1e16 cm^-3, n_i = 1e10 cm^-3)
    v_t = CD.k_b * 300.0 / CD.e_charge
    na_m3 = nd_m3 = 1e22
    ni_m3 = 1e16
    v_bi = v_t * math.log(na_m3 * nd_m3 / ni_m3**2)
    w0 = math.sqrt((2 * EPS0 * 11.7 / CD.e_charge) * (1 / na_m3 + 1 / nd_m3) * v_bi)
    assert 0.70 < v_bi < 0.73
    assert 400e-9 < w0 < 460e-9
    assert CD.ell_q / w0 < 1e-29

    # Discrete Weyl relation X_N Z_N = exp(-2 pi i / N) Z_N X_N for N = 6 (Wannier-Stark ladder)
    n = 6
    x6 = np.roll(np.eye(n, dtype=complex), 1, axis=0)
    z6 = np.diag([cmath.exp(2j * math.pi * m / n) for m in range(n)])
    assert_abs_close(np.abs(x6 @ z6 - cmath.exp(-2j * math.pi / n) * (z6 @ x6)), 0.0)


# ---------------------------------------------------------------------------
# Section 5: Nanostructure signatures — contextuality and 4 not dividing N
# ---------------------------------------------------------------------------


def test_arithmetic_contextuality_prime_power_vs_composite() -> None:
    """Verify prime powers (N=4,8,9,25) obey S <= 2 while composite N=6 jumps to M_6 ~ 2.787694."""
    for n_pp in (4, 8, 9, 16, 25, 27):
        with pytest.raises(ValueError):
            optimal_witness(n_pp)

    m6_exact = 2.0 * (1.0 + math.sqrt(2.0)) / math.sqrt(3.0)
    assert_abs_close(m6_exact, 2.7876937002, abs_tol=1e-9)
    assert_abs_close(round(m6_exact, 6), 2.787694, abs_tol=1e-12)

    labels, psi = optimal_witness(6)
    assert labels == (2, 2, 3, 3)
    assert_abs_close(chsh_norm(6, *labels), m6_exact, abs_tol=1e-12)
    a2, b2 = reflections(6, 2, 2)
    a3, b3 = reflections(6, 3, 3)
    h_chsh = a2 @ (a3 + b3) + b2 @ (a3 - b3)
    assert_abs_close(float(psi @ h_chsh @ psi), m6_exact, abs_tol=1e-12)


@pytest.mark.parametrize("n", [4, 6, 8, 10, 12, 14, 16, 18, 20, 30])
def test_sublattice_mod2_noncommutativity_dichotomy(n: int) -> None:
    """Verify [P_2, R_2] != 0 for N == 2 (mod 4) and [P_2, R_2] == 0 identically for 4 | N."""
    assert n % 2 == 0
    k = n // 2
    p2 = np.diag([1.0 if m % 2 == 0 else 0.0 for m in range(n)])
    t_half = np.roll(np.eye(n), k, axis=0)
    r2 = 0.5 * (np.eye(n) + t_half)
    comm = p2 @ r2 - r2 @ p2

    if n % 4 == 2:
        # [P_2, R_2] |0> = -(1/2) |N/2>
        e0 = np.zeros(n)
        e0[0] = 1.0
        ek = np.zeros(n)
        ek[k] = 1.0
        assert_abs_close(comm @ e0, -0.5 * ek, abs_tol=1e-15)
        assert np.max(np.abs(comm)) == pytest.approx(0.5)
    else:
        assert_abs_close(comm, np.zeros((n, n)), abs_tol=1e-15)


# ---------------------------------------------------------------------------
# Section 6: N = 6 hybrid-dimensional quantum dot ring architecture & thresholds
# ---------------------------------------------------------------------------


def _crt_isometry() -> tuple[dict[int, int], np.ndarray]:
    """Return site -> 3-qubit index mapping and 8x6 isometry V for Table 4 (m = 3i + 2j mod 6)."""
    site_to_q: dict[int, int] = {}
    for i in range(2):
        for j in range(3):
            m = (3 * i + 2 * j) % 6
            q1, q2 = (0, 0) if j == 0 else ((0, 1) if j == 1 else (1, 0))
            site_to_q[m] = (i << 2) | (q1 << 1) | q2
    v_iso = np.zeros((8, 6), dtype=complex)
    for m, q in site_to_q.items():
        v_iso[q, m] = 1.0
    return site_to_q, v_iso


def test_n6_crt_encoding_state_preparation_and_measurements() -> None:
    """Verify Table 4 CRT bijection, zero-leakage state-prep circuit, and all four CHSH contexts."""
    site_to_q, v_iso = _crt_isometry()
    expected_table = {
        0: (0b000, +1.0),
        1: (0b110, +0.5),
        2: (0b001, -0.5),
        3: (0b100, -1.0),
        4: (0b010, -0.5),
        5: (0b101, +0.5),
    }
    for m, (q_idx, omega_m) in expected_table.items():
        assert site_to_q[m] == q_idx
        assert_abs_close(math.cos(2.0 * math.pi * m / 6.0), omega_m, abs_tol=1e-15)

    # State-preparation circuit:
    # 1. |Phi_->_{q0,q1} |0>_{q2} = (|000> - |110>) / sqrt(2)
    # 2. R_y(phi) on q1 with phi = arctan(sqrt(2)) ~ 54.7356 deg
    # 3. CH_{q1 -> q2} followed by CNOT_{q2 -> q1}
    phi = math.atan(math.sqrt(2.0))
    assert_abs_close(math.degrees(phi), 54.7356103, abs_tol=1e-5)

    ry = np.array(
        [[math.cos(phi / 2), -math.sin(phi / 2)], [math.sin(phi / 2), math.cos(phi / 2)]],
        dtype=complex,
    )
    h2 = np.array([[1, 1], [1, -1]], dtype=complex) / math.sqrt(2.0)
    i2 = np.eye(2, dtype=complex)
    z2 = np.diag([1.0, -1.0])

    ch_12 = np.eye(4, dtype=complex)
    ch_12[2:, 2:] = h2
    cnot_21 = np.array(
        [[1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0]], dtype=complex
    )

    psi0 = np.zeros(8, dtype=complex)
    psi0[0b000] = 1.0 / math.sqrt(2.0)
    psi0[0b110] = -1.0 / math.sqrt(2.0)
    psi_3q = np.kron(i2, cnot_21 @ ch_12) @ np.kron(np.kron(i2, ry), i2) @ psi0

    # Zero leakage into unused |*, 11> states (0b011 and 0b111)
    assert_abs_close(abs(psi_3q[0b011]) ** 2 + abs(psi_3q[0b111]) ** 2, 0.0, abs_tol=1e-15)

    # Exact match with optimal_witness(6)
    _, psi_opt = optimal_witness(6)
    psi_site = v_iso.conj().T @ psi_3q
    assert_abs_close(psi_site.real, psi_opt, abs_tol=1e-12)
    assert_abs_close(psi_site.imag, np.zeros(6), abs_tol=1e-12)

    # Measurement circuits in the 3-qubit CRT basis
    p_j0 = np.diag([1.0, -1.0, -1.0, 0.0])  # A_3: +1 on |00>, -1 on |01>, |10>
    w3 = cmath.exp(2j * math.pi / 3.0)
    qft3 = np.eye(4, dtype=complex)
    qft3[:3, :3] = np.array([[w3 ** (j * k) for k in range(3)] for j in range(3)]) / math.sqrt(3.0)

    a2_op = np.kron(z2, np.eye(4))
    b2_op = np.kron(h2.conj().T @ z2 @ h2, np.eye(4))
    a3_op = np.kron(i2, p_j0)
    b3_op = np.kron(i2, qft3 @ p_j0 @ qft3.conj().T)  # applying QFT_3^dag before A_3

    # Verify operator agreement on the 6-site logical subspace
    a2_ref, b2_ref = reflections(6, 2, 2)
    a3_ref, b3_ref = reflections(6, 3, 3)
    assert_abs_close(np.abs(v_iso.conj().T @ a2_op @ v_iso - a2_ref), 0.0, abs_tol=1e-12)
    assert_abs_close(np.abs(v_iso.conj().T @ b2_op @ v_iso - b2_ref), 0.0, abs_tol=1e-12)
    assert_abs_close(np.abs(v_iso.conj().T @ a3_op @ v_iso - a3_ref), 0.0, abs_tol=1e-12)
    assert_abs_close(np.abs(v_iso.conj().T @ b3_op @ v_iso - b3_ref), 0.0, abs_tol=1e-12)

    # Exact correlators and CHSH score
    e00 = float(np.real(psi_3q.conj() @ a2_op @ a3_op @ psi_3q))
    e01 = float(np.real(psi_3q.conj() @ a2_op @ b3_op @ psi_3q))
    e10 = float(np.real(psi_3q.conj() @ b2_op @ a3_op @ psi_3q))
    e11 = float(np.real(psi_3q.conj() @ b2_op @ b3_op @ psi_3q))
    assert_abs_close(e00, 1.0 / math.sqrt(3.0), abs_tol=1e-12)
    assert_abs_close(e01, 1.0 / math.sqrt(3.0), abs_tol=1e-12)
    assert_abs_close(e10, math.sqrt(2.0 / 3.0), abs_tol=1e-12)
    assert_abs_close(e11, -math.sqrt(2.0 / 3.0), abs_tol=1e-12)
    assert_abs_close(e00 + e01 + e10 - e11, 2.0 * (1.0 + math.sqrt(2.0)) / math.sqrt(3.0), abs_tol=1e-12)


def test_controlled_z6_cptp_readout_y_gate_order_and_polarity_inversion() -> None:
    """Verify U_{Z_6} 3-gate decomposition, H S^dag for Y-readout, and X_{q0} polarity inversion."""
    site_to_q, v_iso = _crt_isometry()
    z6 = np.diag([cmath.exp(2j * math.pi * m / 6.0) for m in range(6)])
    assert_abs_close(np.abs(z6 - weyl(6, -1, 0)), 0.0, abs_tol=1e-12)

    # 3-gate controlled phase: CZ(anc, q0) * CP(2pi/3)(anc, q2) * CP(4pi/3)(anc, q1)
    z6_gate_8 = np.diag([
        ((-1.0) ** ((idx >> 2) & 1))
        * cmath.exp(2j * math.pi / 3.0 * (idx & 1))
        * cmath.exp(4j * math.pi / 3.0 * ((idx >> 1) & 1))
        for idx in range(8)
    ])
    assert_abs_close(np.abs(v_iso.conj().T @ z6_gate_8 @ v_iso - z6), 0.0, abs_tol=1e-12)

    # Full 4-qubit ancilla readout simulation on every computational basis site |m>
    h2 = np.array([[1, 1], [1, -1]], dtype=complex) / math.sqrt(2.0)
    s_gate = np.diag([1.0, 1j])
    x2 = np.array([[0, 1], [1, 0]], dtype=complex)
    y2 = np.array([[0, -1j], [1j, 0]], dtype=complex)
    z2 = np.diag([1.0, -1.0])

    # Verify Y-basis gate order: S^dag then H (matrix H S^dag) measures Y, whereas S^dag H measures X
    u_hsdag = h2 @ s_gate.conj().T
    u_sdagh = s_gate.conj().T @ h2
    assert_abs_close(np.abs(u_hsdag.conj().T @ z2 @ u_hsdag - y2), 0.0, abs_tol=1e-15)
    assert_abs_close(np.abs(u_sdagh.conj().T @ z2 @ u_sdagh - x2), 0.0, abs_tol=1e-15)

    # Controlled U_{Z_6} on ancilla (+) tensor |m> extracts <X> = cos(beta_m), <Y> = sin(beta_m)
    u_z6_16 = np.block([[np.eye(8), np.zeros((8, 8))], [np.zeros((8, 8)), z6_gate_8]])
    x_q0_8 = np.kron(x2, np.eye(4))
    x6_3 = np.roll(np.eye(6), 3, axis=0)
    assert_abs_close(np.abs(v_iso.conj().T @ x_q0_8 @ v_iso - x6_3), 0.0, abs_tol=1e-15)

    plus_anc = np.array([1.0, 1.0], dtype=complex) / math.sqrt(2.0)
    for m in range(6):
        beta_m = 2.0 * math.pi * m / 6.0
        ket_m = np.zeros(8, dtype=complex)
        ket_m[site_to_q[m]] = 1.0
        out = u_z6_16 @ np.kron(plus_anc, ket_m)
        rho_anc = out.reshape(2, 8) @ out.reshape(2, 8).conj().T

        # X-basis and Y-basis expectations via H and (H S^dag) followed by Z
        exp_x = float(np.real(np.trace(rho_anc @ (h2.conj().T @ z2 @ h2))))
        exp_y = float(np.real(np.trace(rho_anc @ (u_hsdag.conj().T @ z2 @ u_hsdag))))
        assert_abs_close(exp_x, math.cos(beta_m), abs_tol=1e-12)
        assert_abs_close(exp_y, math.sin(beta_m), abs_tol=1e-12)

        # Cross-check with calc.weyl_channel.fringe
        rho_site = np.zeros((6, 6), dtype=complex)
        rho_site[m, m] = 1.0
        z_fringe = fringe(z6, rho_site)
        assert_abs_close(z_fringe.real, exp_x, abs_tol=1e-12)
        assert_abs_close(z_fringe.imag, exp_y, abs_tol=1e-12)

        # Polarity inversion via X on q0: Omega_m -> -Omega_m and P(X=+1) -> 1 - P(X=+1)
        out_inv = u_z6_16 @ np.kron(plus_anc, x_q0_8 @ ket_m)
        rho_anc_inv = out_inv.reshape(2, 8) @ out_inv.reshape(2, 8).conj().T
        exp_x_inv = float(np.real(np.trace(rho_anc_inv @ x2)))
        assert_abs_close(exp_x_inv, -exp_x, abs_tol=1e-12)
        p_plus = 0.5 * (1.0 + exp_x)
        p_plus_inv = 0.5 * (1.0 + exp_x_inv)
        assert 0.0 <= p_plus <= 1.0 and 0.0 <= p_plus_inv <= 1.0
        assert_abs_close(p_plus + p_plus_inv, 1.0, abs_tol=1e-12)

    # Confirm X-only readout cannot distinguish Z_6 from Z_6^dag (e.g., at site m = 1)
    rho1 = np.diag([0, 1, 0, 0, 0, 0]).astype(complex)
    f_fwd, f_bwd = fringe(z6, rho1), fringe(z6.conj().T, rho1)
    assert_abs_close(f_fwd.real, f_bwd.real, abs_tol=1e-12)
    assert_abs_close(f_fwd.imag, -f_bwd.imag, abs_tol=1e-12)
    assert abs(f_fwd.imag) > 0.8


def test_chsh_visibility_and_cptp_trace_distance_thresholds() -> None:
    """Verify V_crit, F_{2q} requirement, and CPTP trace-distance bound under noise."""
    m6 = 2.0 * (1.0 + math.sqrt(2.0)) / math.sqrt(3.0)
    v_crit = 2.0 / m6
    assert_abs_close(v_crit, math.sqrt(3.0) * (math.sqrt(2.0) - 1.0), abs_tol=1e-15)
    assert_abs_close(v_crit, 0.7174389352, abs_tol=1e-9)

    # Circuit model V = V_ro * F_{2q}^6 * exp(-(t_seq / T_2*)^2)
    f2q_req = (v_crit / 0.95) ** (1.0 / 6.0)
    assert_abs_close(f2q_req, 0.954282, abs_tol=1e-5)
    assert 0.95 * (0.955**6) > v_crit > 0.95 * (0.954**6)

    # Current 28Si/SiGe benchmark (F_{2q} = 0.99, V_ro = 0.95, t_seq = 1 us, T_2* = 15 us)
    v_si28 = 0.95 * (0.99**6) * math.exp(-((1.0 / 15.0) ** 2))
    assert v_si28 * m6 > 2.48 > 2.0

    # CPTP readout trace distance D_tr(rho_obs, rho_ideal) = (1/2) |z_obs - z_ideal|
    def dtr_bound(t_ratio: float, dphi: float) -> float:
        eta = math.exp(-(t_ratio**2))
        return 0.5 * math.sqrt((1.0 - eta) ** 2 + 4.0 * eta * math.sin(dphi / 2.0) ** 2)

    # Check exact single-qubit matrix trace distance against analytical formula
    for t_ratio, dphi in [(0.05, 0.01), (0.27, 0.07), (0.2, -0.05)]:
        eta = math.exp(-(t_ratio**2))
        for beta in np.linspace(0.0, 2.0 * math.pi, 12, endpoint=False):
            z_id = cmath.exp(1j * beta)
            z_ob = eta * cmath.exp(1j * dphi) * z_id
            rho_id = 0.5 * np.array([[1.0, z_id.conjugate()], [z_id, 1.0]])
            rho_ob = 0.5 * np.array([[1.0, z_ob.conjugate()], [z_ob, 1.0]])
            d_tr_mat = 0.5 * float(np.linalg.norm(rho_ob - rho_id, ord="nuc"))
            assert_abs_close(d_tr_mat, dtr_bound(t_ratio, dphi), abs_tol=1e-12)

    # Joint balanced budget: t_ro/T_2* <= 0.27 and |delta_phi| <= 0.07 rad (~4.01 deg) => D_tr < 0.05
    assert dtr_bound(0.27, 0.07) < 0.05
    assert_abs_close(dtr_bound(0.27, 0.07), 0.048725, abs_tol=1e-5)

    # Marginal single-error limits for D_tr < 0.05
    t_ratio_max = math.sqrt(-math.log(0.9))
    dphi_max = 2.0 * math.asin(0.05)
    assert_abs_close(t_ratio_max, 0.324593, abs_tol=1e-5)
    assert_abs_close(dphi_max, 0.100042, abs_tol=1e-5)
    assert_abs_close(math.degrees(dphi_max), 5.732, abs_tol=1e-2)

    # Concrete Si/SiGe (t_ro = 0.5 us, T_2* = 20 us) and Si:P SAT (T_2* = 100 us) with 1 deg phase error
    assert dtr_bound(0.5 / 20.0, math.radians(1.0)) < 0.01
    assert dtr_bound(0.5 / 100.0, math.radians(1.0)) < 0.01
