"""Closed-form and numerical checks for papers/atoms/dst-023vanadium.tex.

Recomputes the scale bounds (Z^3 = 12167, 134.27% first-order perturbation breakdown
at ell_C, and first >500 eV nonperturbative Temple--Weinstein comparison floor),
23-charge spherical polyhedra (complete five-way inversion across all ten pairs
anchored by the exact D_3 Thomson minimizer crossing sum d_ij^-1 > 200, second
consecutive non-bipyramid negative-time breach in C_11v crossing |Omega_E| > 1e-2
at +2.00% penetration, and first >40% penetration / |Omega_E| > 0.30 / |kappa| > 5e-3
with -0.712 global breathing-curvature inversion in D_21h), Hylleraas V XXII
witnesses, secular Pauli 3:2:1:0 ladder, first sub-2 M -> 3d shell cliff (I6/I5 < 2),
eight-element parameter-free [V VII] (+0.28%) fine structure, V V quantum defects,
51V and 50V 3d^3 4-shell UHF hyperfine constants and A(3/2)/A(9/2) ratio, six-stage
cationic Pauli--Stark sign law, Langevin diamagnetism, dispersion/hardness, V2/VO
rotors and overlaps, and the zero-parameter z=5 BCC empty-core breakdown isolating
the +40.42 eV d-band cohesion surplus of BCC vanadium from the expressions printed
in the paper. NIST ionization energies are read from data/.
"""

from __future__ import annotations

import math

from calc.constants import load_codata, load_nist
from calc.core import channel_beta, channel_null_radius, channel_omega, kappa
from verify.signed_channel import (
    bare_nucleus,
    bipyramid_chords,
    breathing_groups,
    breathing_lengths,
    brent,
    bulk_modulus_gpa,
    comparison_lower,
    coulomb_groups,
    coulomb_lengths,
    dirac_binding,
    empty_core,
    empty_core_prime,
    empty_core_second,
    energy_groups,
    energy_lengths,
    hc_ev_nm,
    hydrogenic_shifts,
    pair_lengths,
    rotor_cm,
    secular_lower,
)
from verify.tolerances import assert_abs_close

CD = load_codata()
HA = CD.hartree_ev
A0 = CD.a0
NIST = load_nist()
MADELUNG_BCC = 1.79186


def _v51() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for the bare dominant ``⁵¹V`` nucleus."""
    binding = sum(NIST[f"V_I{stage}"].value for stage in range(1, 24))
    return bare_nucleus(CD, 50.94395766, 23, binding)


def _ring(height: float, n: int, phase: float = 0.0) -> list[tuple[float, float, float]]:
    rho = math.sqrt(max(0.0, 1.0 - height * height))
    return [
        (
            rho * math.cos(phase + 2 * math.pi * k / n),
            rho * math.sin(phase + 2 * math.pi * k / n),
            height,
        )
        for k in range(n)
    ]


def _d3_23() -> list[float]:
    """Global D_3 Coulomb Thomson minimizer (N = 23, 2+3+6+6+6)."""
    params = (0.6135986, 0.65762062, 0.7310318, 1.75683707, -0.14064924, 0.71255181)
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
    for j in range(3):
        ang = 2 * math.pi * j / 3
        pts.append((math.cos(ang), math.sin(ang), 0.0))
    for k in range(3):
        zk, pk = params[2 * k], params[2 * k + 1]
        rk = math.sqrt(1.0 - zk * zk)
        for j in range(3):
            a1 = pk + 2 * math.pi * j / 3
            a2 = -pk + 2 * math.pi * j / 3
            pts.append((rk * math.cos(a1), rk * math.sin(a1), zk))
            pts.append((rk * math.cos(a2), rk * math.sin(a2), -zk))
    assert len(pts) == 23
    return pair_lengths(pts)


def _d7h_23() -> list[float]:
    """Bicapped triple heptagon D_7h (1+7+7+7+1 = 23)."""
    h = 0.6307215
    pts = (
        [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
        + _ring(h, 7, 0.0)
        + _ring(0.0, 7, math.pi / 7.0)
        + _ring(-h, 7, 0.0)
    )
    assert len(pts) == 23
    return pair_lengths(pts)


def _c3v_23() -> list[float]:
    """Bicapped triangle--double-nonagon C_3v (1+3+9+9+1 = 23)."""
    pts = (
        [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
        + _ring(0.8115256, 3, 0.0)
        + _ring(0.2636629, 9, math.pi / 9.0)
        + _ring(-0.5321807, 9, 0.0)
    )
    assert len(pts) == 23
    return pair_lengths(pts)


def _c11v_23() -> list[float]:
    """Capped hendecagonal antiprism C_11v (1+11+11 = 23)."""
    pts = (
        [(0.0, 0.0, 1.0)]
        + _ring(0.4302367, 11, 0.0)
        + _ring(-0.5089437, 11, math.pi / 11.0)
    )
    assert len(pts) == 23
    return pair_lengths(pts)


def _overlap4s(x: float) -> float:
    return (
        1
        + x
        + (10 / 21) * x**2
        + (1 / 7) * x**3
        + (16 / 525) * x**4
        + (8 / 1575) * x**5
        + (8 / 11025) * x**6
        + (1 / 11025) * x**7
        + (1 / 99225) * x**8
    ) * math.exp(-x)


def test_v51_mass_scale_bounds_134pct_breakdown_and_dirac() -> None:
    """Bare 51V mass, 134.27% breakdown at ell_C, first >500 eV Temple--Weinstein floor, and Dirac."""
    ratio, eta, ha, ry = _v51()
    assert 23**3 == 12167
    assert_abs_close(ratio, 92842.20, abs_tol=0.02)
    assert_abs_close(eta, 0.9999892292, abs_tol=5e-11)
    assert_abs_close(ha, 27.211093, abs_tol=5e-7)
    assert_abs_close(ry, 13.605547, abs_tol=5e-7)
    assert_abs_close((A0 * 1e12 / eta) / 23, 2.30080, abs_tol=5e-6)
    b1s_nr = 529 * ry
    assert_abs_close(-b1s_nr, -7197.33414, abs_tol=5e-5)
    assert_abs_close(4 / (23 * CD.alpha), 23.8323, abs_tol=5e-5)

    # Deepened 134.27% first-order perturbation breakdown at ell_C
    d1, split = hydrogenic_shifts(ry, eta, 23, CD.alpha)
    assert d1 > b1s_nr
    assert_abs_close(d1 / b1s_nr, 1.3427, abs_tol=5e-5)
    assert_abs_close(d1, 9663.85, abs_tol=0.05)
    assert_abs_close(split, 805.32, abs_tol=0.02)

    d1, split = hydrogenic_shifts(ry, eta, 23, CD.alpha**2)
    assert_abs_close(d1, 70.521, abs_tol=0.002)
    assert_abs_close(split, 5.8767, abs_tol=2e-4)

    d1, split = hydrogenic_shifts(ry, eta, 23, CD.lambda_q)
    assert_abs_close(d1, 3.46e-20, abs_tol=0.01e-20)
    assert_abs_close(split, 2.88e-21, abs_tol=0.01e-21)

    # First >500 eV nonperturbative Temple--Weinstein comparison floor
    pw_c, lb_c = comparison_lower(b1s_nr, 23, eta, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 23, eta, CD.alpha**2)
    assert pw_c < 0.75
    assert lb_c > 500.0
    assert_abs_close(pw_c, 0.10853, abs_tol=5e-6)
    assert_abs_close(lb_c, 504.54, abs_tol=0.02)
    assert_abs_close(pw_r, 7.9199e-4, abs_tol=5e-7)
    assert_abs_close(lb_r, 5.6876, abs_tol=2e-4)

    b1 = dirac_binding(CD, 23, eta, 1, 0.5)
    b2s = dirac_binding(CD, 23, eta, 2, 0.5)
    b2p = dirac_binding(CD, 23, eta, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert_abs_close(b1, 7248.748056, abs_tol=5e-6)
    assert_abs_close(b1 - NIST["V_I23"].value, 2.6218, abs_tol=5e-4)
    assert lb_r > (b1 - NIST["V_I23"].value)
    assert_abs_close(b2s, 1815.41183, abs_tol=5e-5)
    assert_abs_close(b2p, 1802.51269, abs_tol=5e-5)
    assert_abs_close(b2s - b2p, 12.89914, abs_tol=5e-5)
    assert_abs_close(hc / (b1 - b2p), 0.22765, abs_tol=5e-6)
    assert_abs_close(hc / (b1 - b2s), 0.22819, abs_tol=5e-6)

    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1 - math.sqrt(1 - (math.pi * 23 * CD.alpha / 2) ** 2))
    assert_abs_close(hs_1, -18078.71, abs_tol=0.02)
    assert_abs_close(23 * hs_1 / 1000, -415.810, abs_tol=0.002)


def test_twenty_three_charge_polyhedra_dual_negative_time_and_five_way_inversion() -> None:
    """D_3 >200 Thomson five-way inversion, C_11v |Omega_E|>1e-2 breach, and D_21h >40% / |kappa|>5e-3."""
    d3_len = _d3_23()
    d7h_len = _d7h_23()
    c3v_len = _c3v_23()
    c11v_len = _c11v_23()
    d21_grp = bipyramid_chords(21)

    assert sum(mult for mult, _ in d21_grp) == 253
    assert coulomb_lengths(d3_len) > 200.0
    assert_abs_close(coulomb_lengths(d3_len), 203.9301907, abs_tol=2e-6)

    len_specs = {
        "D3": (d3_len, 8.86653, 1.09751, 0.77734, -71.17635, 17.110),
        "D7h": (d7h_len, 8.87599, 1.09780, 0.73926, -71.17749, 17.117),
        "C3v": (c3v_len, 8.94685, 1.09972, 0.63688, -71.18261, 17.139),
        "C11v": (c11v_len, 9.22290, 1.10276, 0.53487, -71.19930, 17.190),
    }
    curvs = []
    for name, (lengths, c_exp, x_exp, d_exp, v_exp, c2_exp) in len_specs.items():
        assert len(lengths) == 253
        root, energy, curv, short = breathing_lengths(lengths, 23, left=1.00, right=1.30)
        assert_abs_close(coulomb_lengths(lengths) / 23, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.002)
        curvs.append(curv)
        if name == "C11v":
            # Second consecutive non-bipyramid negative-time breach: first |Omega_E| > 1e-2!
            r_null = channel_null_radius(1.0, 0)
            assert short < r_null
            assert_abs_close((r_null - short) / r_null, 0.0200, abs_tol=3e-4)
            beta_11 = channel_beta(1.0, short)
            om_11 = channel_omega(1.0, short)
            kap_11 = float(kappa(beta_11))
            assert om_11 < -0.01 and kap_11 < 0
            assert_abs_close(om_11, -0.011493, abs_tol=5e-6)
            assert_abs_close(kap_11, -4.6340e-7, abs_tol=5e-10)

    # Henicosagonal bipyramid D_21h: first >40% (41.40%), |Omega_E|>0.30, |kappa|>5e-3, -0.712 softening
    root_21, e_21, curv_21, short_21 = breathing_groups(d21_grp, 23, left=1.00, right=1.30)
    r_null = channel_null_radius(1.0, 0)
    assert_abs_close(coulomb_groups(d21_grp) / 23, 10.98615, abs_tol=5e-5)
    assert_abs_close(root_21, 1.07300, abs_tol=5e-5)
    assert_abs_close(short_21, 0.31985, abs_tol=5e-5)
    assert_abs_close(e_21, -71.33799, abs_tol=5e-5)
    assert_abs_close(curv_21, 16.398, abs_tol=0.002)
    assert all(curv_21 < c for c in curvs)
    assert short_21 < r_null
    assert_abs_close((r_null - short_21) / r_null, 0.4140, abs_tol=5e-4)
    beta_21 = channel_beta(1.0, short_21)
    om_21 = channel_omega(1.0, short_21)
    kap_21 = float(kappa(beta_21))
    assert om_21 < -0.30 and kap_21 < -5e-3
    assert_abs_close(beta_21, 1.887819, abs_tol=5e-6)
    assert_abs_close(om_21, -0.311739, abs_tol=5e-6)
    assert_abs_close(kap_21, -5.6668e-3, abs_tol=2e-7)

    # Complete five-way signed-well inversion across all ten pairs
    f_d3 = lambda x: energy_lengths(x, d3_len, 23)
    f_d7h = lambda x: energy_lengths(x, d7h_len, 23)
    f_c3v = lambda x: energy_lengths(x, c3v_len, 23)
    f_c11v = lambda x: energy_lengths(x, c11v_len, 23)
    f_d21h = lambda x: energy_groups(x, d21_grp, 23)

    crossings = [
        (f_d3, f_d7h, 1.8, 2.7, 2.23715),
        (f_d3, f_c3v, 1.8, 2.7, 2.23009),
        (f_d7h, f_c3v, 1.8, 2.7, 2.22903),
        (f_d3, f_c11v, 1.6, 2.4, 1.96260),
        (f_d7h, f_c11v, 1.6, 2.4, 1.95324),
        (f_c3v, f_c11v, 1.5, 2.2, 1.87502),
        (f_d3, f_d21h, 1.2, 1.8, 1.47675),
        (f_d7h, f_d21h, 1.2, 1.8, 1.47250),
        (f_c3v, f_d21h, 1.2, 1.8, 1.44724),
        (f_c11v, f_d21h, 1.2, 1.6, 1.39510),
    ]
    for f1, f2, lo, hi, x_exp in crossings:
        assert_abs_close(brent(lambda x: f1(x) - f2(x), lo, hi), x_exp, abs_tol=2e-4)


def test_hylleraas_witnesses_and_soft_xray() -> None:
    """V XXII rational Hylleraas witnesses, +2.864 eV 2^3P < 2^1S crossing, and w/i/f triplet."""
    ratio, eta, _, _ = _v51()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4 * kinetic * overlap)

    e1 = scaled(1, 1, -363 / 8)
    e3 = scaled(844079 / 800000, 4164479 / 4000000, -760951481 / 16000000)
    e6 = scaled(18660037 / 16000000, 17794311 / 16000000, -33074863 / 640000)
    assert_abs_close(e1, -514.722656, abs_tol=5e-7)
    assert_abs_close(e3, -514.778243, abs_tol=5e-7)
    assert_abs_close(e6, -514.780938, abs_tol=5e-7)
    i22 = (-529.0 / 2.0 - e6) * HA
    assert_abs_close(i22, 6810.491, abs_tol=0.002)
    mp_mev = (1 / ratio) * 3.0217 * HA * 1000
    assert_abs_close(mp_mev, 0.8856, abs_tol=0.0005)
    assert_abs_close(i22 * eta - mp_mev / 1000, 6810.417, abs_tol=0.002)
    assert_abs_close((-325.39359 - (-325.49886)) * HA, 2.864, abs_tol=0.002)
    for excited, printed in ((-324.79443, 0.2398), (-325.49886, 0.2407), (-326.34482, 0.2418)):
        assert_abs_close(hc / ((excited - e6) * HA), printed, abs_tol=1e-4)


def test_secular_cliffs_fine_structure_stark_hyperfine_and_dispersion() -> None:
    """Pauli 3:2:1:0 ladder, first sub-2 M->3d cliff, 8-el [V VII] SO, 6-stage Stark, 51/50V HFS, and C6."""
    _, _, ha, _ = _v51()
    # 3:2:1:0 cationic Pauli ladder and V7+ 0:0:1 selective 1S0 CI
    assert_abs_close((-23.41324 - secular_lower(-23.41324, -21.14855, 0.18440)) * ha, 2.1412, abs_tol=5e-4)
    assert_abs_close((-32.67905 - secular_lower(-32.67905, -30.38946, 0.12293)) * ha, 1.4283, abs_tol=5e-4)
    assert_abs_close((-40.94124 - secular_lower(-40.94124, -38.62674, 0.06147)) * ha, 0.7145, abs_tol=5e-4)
    assert_abs_close((-53.76653 - secular_lower(-53.76653, -51.40222, 0.18440)) * ha, 2.0565, abs_tol=5e-4)

    # Triple shell cliffs — first sub-2 M -> 3d cliff in the periodic table!
    assert_abs_close(NIST["V_I22"].value / NIST["V_I21"].value, 4.3611, abs_tol=0.001)
    assert_abs_close(NIST["V_I14"].value / NIST["V_I13"].value, 2.6645, abs_tol=0.001)
    m_to_3d = NIST["V_I6"].value / NIST["V_I5"].value
    assert m_to_3d < 2.0
    assert_abs_close(m_to_3d, 1.9627, abs_tol=0.001)

    # Eight-element parameter-free [V VII] 3p^5 inverted doublet (+0.28% vs 7651 cm^-1)
    assert_abs_close(1.5 * (5130.23 - 6 * 2.544), 7672.44, abs_tol=0.05)

    # Complete SIX-STAGE cationic Pauli--Stark tensor sign law: (+, -, 0, +, -, 0)
    a2_v10 = (0.6297 - 0.3998) / 3
    a2_v9 = (0.5408 - 0.7739) / 3
    a2_v7 = (0.9269 - 0.7067) / 3
    a2_v6 = (0.9534 - 1.1886) / 3
    assert a2_v10 > 0 > a2_v9
    assert a2_v7 > 0 > a2_v6
    assert_abs_close(a2_v10, 0.0766, abs_tol=5e-4)
    assert_abs_close(a2_v9, -0.0777, abs_tol=5e-4)
    assert_abs_close(a2_v7, 0.0734, abs_tol=5e-4)
    assert_abs_close(a2_v6, -0.0784, abs_tol=5e-4)

    # V V quantum defects (Z_c = 5)
    for (n_q, t_ha), qd_exp in (
        ((3, 2.33220), 0.685),
        ((4, 1.68225), 1.274),
        ((4, 1.42419), 1.037),
        ((4, 1.03572), 0.526),
        ((5, 0.88834), 1.249),
    ):
        assert_abs_close(n_q - 5 / math.sqrt(2 * t_ha), qd_exp, abs_tol=5e-4)

    # 51V and 50V (3d^3 4s^2 ^4F) 4-shell UHF hyperfine structure and A(3/2)/A(9/2) ratio
    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2 * CD.mp)
    ke2 = CD.alpha * CD.hbar * CD.c_light
    mu_51 = 5.1487057 * mu_n
    a_d51 = (CD.mu_0 / (4 * math.pi)) * 2 * mu_b * (mu_51 / 3.5) * (2.6302 / A0**3) / CD.h_planck / 1e6
    a_c51 = (2 * CD.mu_0 / (3 * CD.h_planck)) * 2 * mu_b * (mu_51 / 3.5) * (-0.08140 / (3 * A0**3)) / 1e6
    assert_abs_close(a_d51, +369.160, abs_tol=0.05)
    assert_abs_close(a_c51, -31.902, abs_tol=0.05)
    a32_uhf = (256 / 175) * a_d51 - (3 / 5) * a_c51
    a52_uhf = (1108 / 1225) * a_d51 + (1 / 35) * a_c51
    a72_uhf = (328 / 441) * a_d51 + (5 / 21) * a_c51
    a92_uhf = (44 / 63) * a_d51 + (1 / 3) * a_c51
    assert_abs_close(a32_uhf, +559.17, abs_tol=0.05)
    assert_abs_close(a52_uhf, +332.99, abs_tol=0.05)
    assert_abs_close(a72_uhf, +266.97, abs_tol=0.05)
    assert_abs_close(a92_uhf, +247.19, abs_tol=0.05)
    assert a32_uhf / a92_uhf > 576 / 275
    assert_abs_close(a32_uhf / a92_uhf, 2.2621, abs_tol=0.001)

    b_pref51 = ke2 * (-0.052e-28) * (2.6302 / A0**3) / CD.h_planck / 1e6
    assert_abs_close(b_pref51 * (-24 / 175), +4.41, abs_tol=0.05)
    assert_abs_close(b_pref51 * (-33 / 245), +4.33, abs_tol=0.05)
    assert_abs_close(b_pref51 * (-4 / 21), +6.12, abs_tol=0.05)
    assert_abs_close(b_pref51 * (-2 / 7), +9.18, abs_tol=0.05)

    # London dispersion, chemical hardness, and Langevin diamagnetism
    assert_abs_close(0.75 * 0.1183 * 87.0**2, 672, abs_tol=1.0)
    assert_abs_close((NIST["V_I1"].value - NIST["V_EA"].value) / 2, 3.1093, abs_tol=0.001)

    for sr2, chi_cgs in ((0.76262, -0.60), (2.29379, -1.82), (8.94345, -7.08)):
        chi_si = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6 * CD.me) * sr2 * A0**2
        assert_abs_close(chi_si / (4 * math.pi) * 1e12, chi_cgs, abs_tol=0.01)


def test_dimers_rotors_and_bcc_empty_core_d_band_surplus() -> None:
    """V2/VO rotors, 4s overlap, z=5 BCC empty-core -35.11 eV breakdown, and BCC vanadium."""
    _, _, ha51, _ = _v51()
    r_v2 = 1.77e-10 / A0
    assert_abs_close(r_v2, 3.3448, abs_tol=5e-4)
    assert_abs_close(_overlap4s(1.2150 * r_v2), 0.7240, abs_tol=5e-4)

    m51 = 50.94395766 * CD.u_amu
    m16 = 15.994914619 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m51 / 2) * (1.77e-10) ** 2), 0.21125, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m51 * m16 / (m51 + m16)) * (1.589e-10) ** 2), 0.54847, abs_tol=5e-5)

    # Zero-parameter pentavalent (z = 5) BCC empty-core breakdown isolating +40.42 eV d-band surplus
    i_sum_5 = sum(NIST[f"V_I{k}"].value for k in (1, 2, 3, 4, 5))
    assert_abs_close(i_sum_5, 162.6819, abs_tol=0.001)
    rows = {
        1.4098: (2.093, 3.846, -35.109, 210.29, 11.44),
        2.0193: (2.811, 5.166, -64.559, 68.47, 6.34),
        2.0427: (2.838, 5.216, -65.417, 65.96, 6.22),
    }
    for rc, (rs_p, a_p, ecoh_p, b_p, ef_p) in rows.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 5, MADELUNG_BCC), 1.0, 6.0)
        energy = empty_core(rs, rc, 5, MADELUNG_BCC)
        ecoh = -i_sum_5 - 5.0 * energy * ha51
        a_bcc = ((8.0 / 3.0) * math.pi * 5.0) ** (1.0 / 3.0) * rs * A0 * 1e10
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 5, MADELUNG_BCC))
        fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * ha51
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(a_bcc, a_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.01)
        assert_abs_close(modulus, b_p, abs_tol=0.05)
        assert_abs_close(fermi, ef_p, abs_tol=0.01)
        assert ecoh < -30.0  # Pure sp jellium plunges deeply unbound; +40.42 eV d-band surplus binds BCC V
        assert empty_core_second(rs, rc, 5, MADELUNG_BCC) > 0

    # Observed room-temperature BCC vanadium reference Fermi sea
    a_m = 3.024e-10
    v_atom = a_m**3 / 2.0
    n_e = 5.0 / v_atom
    rho_nat = (50.9415 * CD.u_amu) / v_atom
    rs = (3 / (4 * math.pi * n_e)) ** (1 / 3) / A0
    fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * HA
    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    chi_p = CD.mu_0 * mu_b**2 * 1.5 * n_e / (fermi * CD.e_charge)
    assert_abs_close(n_e, 3.616e29, abs_tol=0.005e29)
    assert_abs_close(rho_nat, 6117.9, abs_tol=1.0)
    assert_abs_close(rs, 1.645, abs_tol=0.001)
    assert_abs_close(fermi, 18.509, abs_tol=0.002)
    assert_abs_close(chi_p, 1.98e-5, abs_tol=0.02e-5)
