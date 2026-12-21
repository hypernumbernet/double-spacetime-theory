"""Closed-form and numerical checks for papers/atoms/dst-021scandium.tex.

Recomputes the scale bounds (deepened 122.59% first-order perturbation breakdown
at ell_C and rigorous Temple--Weinstein exclusion), 21-charge spherical polyhedra
(complete five-way inversion across all ten pairs anchored by the post-Platonic
C_2v Thomson minimizer, plus 34.69% penetration, >0.25 rad phase breach,
|kappa|>3e-3, and first global breathing-curvature inversion in D_19h below even
C_2v), Hylleraas Sc XX witnesses, secular Pauli 3:2:1:0 ladder, shell cliffs,
parameter-free [Sc V] (+0.08%) fine structure, Sc III quantum defects, 45Sc
4-shell UHF hyperfine ratio, six-stage cationic Pauli--Stark sign law, Langevin
diamagnetism, dispersion/hardness, Sc2/ScO rotors and overlaps, and the
zero-parameter z=3 HCP empty-core d-band cohesion threshold from the expressions
printed in the paper. NIST ionization energies are read from data/.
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
MADELUNG_HCP = 1.79168


def _sc45() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for the bare monoisotopic ``⁴⁵Sc`` nucleus."""
    binding = sum(NIST[f"Sc_I{stage}"].value for stage in range(1, 22))
    return bare_nucleus(CD, 44.955907051, 21, binding)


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


def _c2v_21() -> list[float]:
    """Global C2v Coulomb Thomson minimizer (N = 21) from the printed coordinates."""
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0)]
    for z in (0.7154428, -0.0691425, -0.8227632):
        r = math.sqrt(1.0 - z * z)
        pts.extend([(0.0, r, z), (0.0, -r, z)])
    for z in (0.7128950, -0.0728993, -0.8486957):
        r = math.sqrt(1.0 - z * z)
        pts.extend([(r, 0.0, z), (-r, 0.0, z)])
    for z, alpha in ((0.3488914, 0.7876413), (-0.4066614, 0.7721633)):
        r = math.sqrt(1.0 - z * z)
        cx, sy = r * math.cos(alpha), r * math.sin(alpha)
        pts.extend([(cx, sy, z), (-cx, sy, z), (cx, -sy, z), (-cx, -sy, z)])
    assert len(pts) == 21
    return pair_lengths(pts)


def _d3h_21() -> list[float]:
    """Four-tier threefold D3h (3+6+6+6 = 21) from the printed coordinates."""
    z1, z2, z3 = 0.3278979, 0.6030332, 0.8809506
    pts = _ring(0.0, 3, 0.0)
    pts += _ring(z1, 3, math.pi / 3.0) + _ring(-z1, 3, math.pi / 3.0)
    pts += _ring(z2, 3, 0.0) + _ring(-z2, 3, 0.0)
    pts += _ring(z3, 3, math.pi / 3.0) + _ring(-z3, 3, math.pi / 3.0)
    assert len(pts) == 21
    return pair_lengths(pts)


def _d7h_21() -> list[float]:
    """Staggered triple heptagon D7h (7+7+7 = 21)."""
    h = 0.6881237
    pts = _ring(0.0, 7, 0.0) + _ring(h, 7, math.pi / 7.0) + _ring(-h, 7, math.pi / 7.0)
    assert len(pts) == 21
    return pair_lengths(pts)


def _c10v_21() -> list[float]:
    """Capped decagonal antiprism C10v (1+10+10 = 21)."""
    pts = [(0.0, 0.0, 1.0)] + _ring(0.4293442, 10, 0.0) + _ring(-0.5173136, 10, math.pi / 10.0)
    assert len(pts) == 21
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


def test_sc45_mass_scale_bounds_123pct_breakdown_and_dirac() -> None:
    """Bare 45Sc mass, deepened 122.59% perturbation breakdown at ell_C, Temple--Weinstein, and Dirac."""
    ratio, eta, ha, ry = _sc45()
    assert_abs_close(ratio, 81928.65, abs_tol=0.02)
    assert_abs_close(eta, 0.9999877944, abs_tol=5e-11)
    assert_abs_close(ha, 27.211054, abs_tol=5e-7)
    assert_abs_close(ry, 13.605527, abs_tol=5e-7)
    assert_abs_close((A0 * 1e12 / eta) / 21, 2.51992, abs_tol=5e-6)
    b1s_nr = 441 * ry
    assert_abs_close(-b1s_nr, -6000.03743, abs_tol=5e-5)
    assert_abs_close(4 / (21 * CD.alpha), 26.1021, abs_tol=5e-5)

    # Deepened 122.59% first-order perturbation breakdown at ell_C
    d1, split = hydrogenic_shifts(ry, eta, 21, CD.alpha)
    assert d1 > b1s_nr
    assert_abs_close(d1 / b1s_nr, 1.2259, abs_tol=5e-5)
    assert_abs_close(d1, 7355.69, abs_tol=0.05)
    assert_abs_close(split, 612.97, abs_tol=0.02)

    d1, split = hydrogenic_shifts(ry, eta, 21, CD.alpha**2)
    assert_abs_close(d1, 53.677, abs_tol=0.002)
    assert_abs_close(split, 4.4731, abs_tol=1e-4)

    d1, split = hydrogenic_shifts(ry, eta, 21, CD.lambda_q)
    assert_abs_close(d1, 2.63e-20, abs_tol=0.01e-20)
    assert_abs_close(split, 2.19e-21, abs_tol=0.01e-21)

    # Nonperturbative Temple--Weinstein comparison floor remains rigorous
    pw_c, lb_c = comparison_lower(b1s_nr, 21, eta, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 21, eta, CD.alpha**2)
    assert pw_c < 0.75
    assert_abs_close(pw_c, 0.09909, abs_tol=5e-6)
    assert_abs_close(lb_c, 405.13, abs_tol=0.02)
    assert_abs_close(pw_r, 7.231e-4, abs_tol=5e-7)
    assert_abs_close(lb_r, 4.3300, abs_tol=2e-4)

    b1 = dirac_binding(CD, 21, eta, 1, 0.5)
    b2s = dirac_binding(CD, 21, eta, 2, 0.5)
    b2p = dirac_binding(CD, 21, eta, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert_abs_close(b1, 6035.683216, abs_tol=5e-6)
    assert_abs_close(b1 - NIST["Sc_I21"].value, 1.9268, abs_tol=5e-4)
    assert lb_r > (b1 - NIST["Sc_I21"].value)
    assert_abs_close(b2s, 1511.15527, abs_tol=5e-5)
    assert_abs_close(b2p, 1502.21747, abs_tol=5e-5)
    assert_abs_close(b2s - b2p, 8.93780, abs_tol=5e-5)
    assert_abs_close(hc / (b1 - b2p), 0.27349, abs_tol=5e-6)
    assert_abs_close(hc / (b1 - b2s), 0.27403, abs_tol=5e-6)

    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1 - math.sqrt(1 - (math.pi * 21 * CD.alpha / 2) ** 2))
    assert_abs_close(hs_1, -15025.59, abs_tol=0.02)
    assert_abs_close(21 * hs_1 / 1000, -315.537, abs_tol=0.002)


def test_twenty_one_charge_polyhedra_five_way_inversion_and_global_curvature_softening() -> None:
    """Post-Platonic C2v five-way inversion and first global breathing-curvature inversion in D19h."""
    c2v_len = _c2v_21()
    d3h_len = _d3h_21()
    d7h_len = _d7h_21()
    c10v_len = _c10v_21()
    d19_grp = bipyramid_chords(19)

    assert sum(mult for mult, _ in d19_grp) == 210
    assert_abs_close(coulomb_lengths(c2v_len), 167.6416224, abs_tol=2e-6)

    len_specs = {
        "C2v": (c2v_len, 7.98293, 1.09770, 0.82810, -59.56196, 14.201),
        "D3h": (d3h_len, 8.02562, 1.09909, 0.69908, -59.56569, 14.231),
        "D7h": (d7h_len, 8.05305, 1.09978, 0.69247, -59.57116, 14.273),
        "C10v": (c10v_len, 8.24899, 1.10273, 0.58325, -59.58323, 14.355),
    }
    curvs = []
    for lengths, c_exp, x_exp, d_exp, v_exp, c2_exp in len_specs.values():
        assert len(lengths) == 210
        root, energy, curv, short = breathing_lengths(lengths, 21, left=1.00, right=1.30)
        assert_abs_close(coulomb_lengths(lengths) / 21, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.002)
        curvs.append(curv)

    # Nonadecagonal bipyramid D19h: 34.69% penetration, >0.25 rad, |kappa|>3e-3, global curvature softening
    root_19, e_19, curv_19, short_19 = breathing_groups(d19_grp, 21, left=1.00, right=1.30)
    r_null = channel_null_radius(1.0, 0)
    assert_abs_close(coulomb_groups(d19_grp) / 21, 9.70186, abs_tol=5e-5)
    assert_abs_close(root_19, 1.08284, abs_tol=5e-5)
    assert_abs_close(short_19, 0.35646, abs_tol=5e-5)
    assert_abs_close(e_19, -59.67538, abs_tol=5e-5)
    assert_abs_close(curv_19, 14.120, abs_tol=0.002)
    # Global breathing-curvature inversion: strictly below every rival including C2v
    assert all(curv_19 < c for c in curvs)
    assert short_19 < r_null
    assert_abs_close((r_null - short_19) / r_null, 0.3469, abs_tol=5e-4)
    beta = channel_beta(1.0, short_19)
    omega = channel_omega(1.0, short_19)
    kap = float(kappa(beta))
    assert beta - math.pi / 2 > 0.25
    assert kap < -3e-3
    assert_abs_close(beta, 1.821558, abs_tol=5e-6)
    assert_abs_close(omega, -0.248142, abs_tol=5e-6)
    assert_abs_close(kap, -3.2033e-3, abs_tol=2e-7)

    # Complete five-way signed-well inversion across all ten pairs
    f_c2v = lambda x: energy_lengths(x, c2v_len, 21)
    f_d3h = lambda x: energy_lengths(x, d3h_len, 21)
    f_d7h = lambda x: energy_lengths(x, d7h_len, 21)
    f_c10v = lambda x: energy_lengths(x, c10v_len, 21)
    f_d19h = lambda x: energy_groups(x, d19_grp, 21)

    crossings = [
        (f_c2v, f_d3h, 1.8, 2.5, 2.15331),
        (f_c2v, f_d7h, 1.8, 2.5, 2.09369),
        (f_d3h, f_d7h, 1.7, 2.4, 2.02149),
        (f_c2v, f_c10v, 1.6, 2.3, 1.93323),
        (f_d3h, f_c10v, 1.6, 2.2, 1.88849),
        (f_d7h, f_c10v, 1.5, 2.2, 1.86011),
        (f_c2v, f_d19h, 1.2, 1.8, 1.49274),
        (f_d3h, f_d19h, 1.2, 1.8, 1.47358),
        (f_d7h, f_d19h, 1.2, 1.8, 1.45746),
        (f_c10v, f_d19h, 1.2, 1.7, 1.40760),
    ]
    for f1, f2, lo, hi, x_exp in crossings:
        assert_abs_close(brent(lambda x: f1(x) - f2(x), lo, hi), x_exp, abs_tol=2e-4)


def test_hylleraas_witnesses_and_soft_xray() -> None:
    """Sc XX rational Hylleraas witnesses, +2.533 eV 2^3P < 2^1S crossing, and w/i/f triplet."""
    ratio, eta, _, _ = _sc45()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4 * kinetic * overlap)

    e1 = scaled(1, 1, -331 / 8)
    e3 = scaled(1059631 / 1000000, 208871 / 200000, -34822321 / 800000)
    e6 = scaled(19452873 / 16000000, 18320147 / 16000000, -781131091 / 16000000)
    assert_abs_close(e1, -427.972656, abs_tol=5e-7)
    assert_abs_close(e3, -428.028472, abs_tol=5e-7)
    assert_abs_close(e6, -428.030929, abs_tol=5e-7)
    i20 = (-220.5 - e6) * HA
    assert_abs_close(i20, 5647.204, abs_tol=0.002)
    mp_mev = (1 / ratio) * 2.9481 * HA * 1000
    assert_abs_close(mp_mev, 0.9792, abs_tol=0.0005)
    assert_abs_close(i20 * eta - mp_mev / 1000, 5647.134, abs_tol=0.002)
    assert_abs_close((-270.85736 - (-270.95043)) * HA, 2.533, abs_tol=0.002)
    for excited, printed in ((-270.31417, 0.2889), (-270.95043, 0.2901), (-271.72072, 0.2915)):
        assert_abs_close(hc / ((excited - e6) * HA), printed, abs_tol=1e-4)


def test_secular_cliffs_fine_structure_stark_hyperfine_and_dispersion() -> None:
    """Pauli 3:2:1:0 ladder, cliffs, [Sc V] +0.08% SO, 6-stage Stark, 45Sc HFS ratio, and C6."""
    _, _, ha, _ = _sc45()
    # 3:2:1:0 cationic Pauli ladder and Sc5+ 0:0:1 selective 1S0 CI
    assert_abs_close((-17.25423 - secular_lower(-17.25423, -15.33377, 0.14184)) * ha, 1.9379, abs_tol=5e-4)
    assert_abs_close((-23.77734 - secular_lower(-23.77734, -21.84433, 0.09456)) * ha, 1.2990, abs_tol=5e-4)
    assert_abs_close((-29.42991 - secular_lower(-29.42991, -27.48434, 0.04728)) * ha, 0.6532, abs_tol=5e-4)
    assert_abs_close((-37.52547 - secular_lower(-37.52547, -35.55480, 0.14184)) * ha, 1.8918, abs_tol=5e-4)

    # Triple shell cliffs (including narrowed M -> 3d cliff)
    assert_abs_close(NIST["Sc_I20"].value / NIST["Sc_I19"].value, 4.4061, abs_tol=0.001)
    assert_abs_close(NIST["Sc_I12"].value / NIST["Sc_I11"].value, 2.7517, abs_tol=0.001)
    assert_abs_close(NIST["Sc_I4"].value / NIST["Sc_I3"].value, 2.9684, abs_tol=0.001)

    # Parameter-free [Sc V] 3p^5 inverted doublet (+0.08% vs 4325.6 cm^-1)
    assert_abs_close(1.5 * (2895.02 - 6 * 1.494), 4329.09, abs_tol=0.05)

    # Complete SIX-STAGE cationic Pauli--Stark tensor sign law: (+, -, 0, +, -, 0)
    a2_sc8 = (1.1133 - 0.7090) / 3
    a2_sc7 = (0.9838 - 1.3974) / 3
    a2_sc5 = (1.7762 - 1.3787) / 3
    a2_sc4 = (1.9289 - 2.3531) / 3
    assert a2_sc8 > 0 > a2_sc7
    assert a2_sc5 > 0 > a2_sc4
    assert_abs_close(a2_sc8, 0.1348, abs_tol=5e-4)
    assert_abs_close(a2_sc7, -0.1379, abs_tol=5e-4)
    assert_abs_close(a2_sc5, 0.1325, abs_tol=5e-4)
    assert_abs_close(a2_sc4, -0.1414, abs_tol=5e-4)

    # Sc III quantum defects (Z_c = 3)
    for (n_q, t_ha), qd_exp in (
        ((3, 0.85265), 0.703),
        ((4, 0.76504), 1.575),
        ((4, 0.60733), 1.278),
        ((4, 0.38478), 0.580),
        ((5, 0.37768), 1.548),
    ):
        assert_abs_close(n_q - 3 / math.sqrt(2 * t_ha), qd_exp, abs_tol=5e-4)

    # 45Sc (3d4s^2 ^2D) 4-shell UHF hyperfine structure and anomalous A(3/2)/A(5/2) ratio
    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2 * CD.mp)
    mu_sc = 4.756487 * mu_n
    a_d = (CD.mu_0 / (4 * math.pi)) * 2 * mu_b * (mu_sc / 3.5) * (1.4063 / A0**3) / CD.h_planck / 1e6
    a_c = (2 * CD.mu_0 / (3 * CD.h_planck)) * 2 * mu_b * (mu_sc / 3.5) * (-0.02822 / A0**3) / 1e6
    assert_abs_close(a_d, 182.34, abs_tol=0.05)
    assert_abs_close(a_c, -30.65, abs_tol=0.05)
    a32_uhf = (8 / 5) * a_d - 0.2 * a_c
    a52_uhf = (24 / 35) * a_d + 0.2 * a_c
    assert_abs_close(a32_uhf, 297.88, abs_tol=0.05)
    assert_abs_close(a52_uhf, 118.91, abs_tol=0.05)
    assert a32_uhf / a52_uhf > 7 / 3
    assert_abs_close(a32_uhf / a52_uhf, 2.5052, abs_tol=0.001)

    ke2 = CD.alpha * CD.hbar * CD.c_light
    b_pref = ke2 * (-0.220e-28) * (1.4063 / A0**3) / CD.h_planck / 1e6
    assert_abs_close(b_pref * (2 / 5), -29.08, abs_tol=0.05)
    assert_abs_close(b_pref * (4 / 7), -41.54, abs_tol=0.05)

    # London dispersion, chemical hardness, and Langevin diamagnetism
    assert_abs_close(0.75 * 0.1165 * 97.0**2, 822, abs_tol=1.0)
    assert_abs_close((NIST["Sc_I1"].value - NIST["Sc_EA"].value) / 2, 3.1911, abs_tol=0.001)

    for sr2, chi_cgs in ((0.95796, -0.76), (2.96112, -2.35), (12.59479, -9.98)):
        chi_si = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6 * CD.me) * sr2 * A0**2
        assert_abs_close(chi_si / (4 * math.pi) * 1e12, chi_cgs, abs_tol=0.01)


def test_dimers_rotors_and_hcp_empty_core_d_band_threshold() -> None:
    """Sc2/ScO rotors, 4s overlap, z=3 HCP empty-core zero-cohesion threshold, and HCP alpha-Sc."""
    _, _, ha45, _ = _sc45()
    r_sc2 = 2.71e-10 / A0
    assert_abs_close(r_sc2, 5.1212, abs_tol=5e-4)
    assert_abs_close(_overlap4s(1.1153 * r_sc2), 0.5515, abs_tol=5e-4)

    m45 = 44.955907051 * CD.u_amu
    m16 = 15.994914619 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m45 / 2) * (2.71e-10) ** 2), 0.10212, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m45 * m16 / (m45 + m16)) * (1.668e-10) ** 2), 0.51359, abs_tol=5e-5)

    # Zero-parameter trivalent (z = 3) HCP empty-core threshold: even 18-e core crosses just below 0
    i_sum_3 = NIST["Sc_I1"].value + NIST["Sc_I2"].value + NIST["Sc_I3"].value
    assert_abs_close(i_sum_3, 44.1181, abs_tol=0.001)
    rows = {
        1.6730: (2.831, 3.909, -0.155, 48.28, 6.25),
        2.4098: (3.820, 5.275, -10.353, 15.48, 3.43),
        2.4520: (3.877, 5.354, -10.794, 14.63, 3.33),
    }
    for rc, (rs_p, a_p, ecoh_p, b_p, ef_p) in rows.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 3, MADELUNG_HCP), 1.5, 6.0)
        energy = empty_core(rs, rc, 3, MADELUNG_HCP)
        ecoh = -i_sum_3 - 3.0 * energy * ha45
        a_hcp = ((4 * math.pi * math.sqrt(2.0)) ** (1 / 3)) * rs * A0 * 1e10
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 3, MADELUNG_HCP))
        fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * ha45
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(a_hcp, a_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.005)
        assert_abs_close(modulus, b_p, abs_tol=0.05)
        assert_abs_close(fermi, ef_p, abs_tol=0.01)
        assert ecoh < 0  # Proves pure sp empty-core jellium cannot supply HCP Sc's +3.90 eV cohesion
        assert empty_core_second(rs, rc, 3, MADELUNG_HCP) > 0

    # Observed room-temperature HCP alpha-Sc reference Fermi sea
    a_m = 3.309e-10
    c_m = 5.273e-10
    v_atom = (math.sqrt(3.0) / 4.0) * a_m**2 * c_m
    n_e = 3.0 / v_atom
    rho = m45 / v_atom
    rs = (3 / (4 * math.pi * n_e)) ** (1 / 3) / A0
    fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * HA
    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    chi_p = CD.mu_0 * mu_b**2 * 1.5 * n_e / (fermi * CD.e_charge)
    assert_abs_close(c_m / a_m, 1.5935, abs_tol=0.0005)
    assert_abs_close(n_e, 1.200e29, abs_tol=0.005e29)
    assert_abs_close(rho, 2986.0, abs_tol=1.0)
    assert_abs_close(rs, 2.377, abs_tol=0.001)
    assert_abs_close(fermi, 8.871, abs_tol=0.002)
    assert_abs_close(chi_p, 1.37e-5, abs_tol=0.02e-5)
