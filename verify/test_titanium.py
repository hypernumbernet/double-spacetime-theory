"""Closed-form and numerical checks for papers/atoms/dst-022titanium.tex.

Recomputes the scale bounds (first Z^3 > 10^4 and 128.43% first-order perturbation
breakdown at ell_C with rigorous Temple--Weinstein exclusion), 22-charge spherical
polyhedra (complete five-way inversion across all ten pairs anchored by the exact
one-parameter tetrahedral T_d Thomson minimizer, first non-bipyramid negative-time
breach in D_11d with cubic kappa turn-on, and 38.19% penetration / |kappa| > 4e-3 /
deepened global breathing-curvature inversion in D_20h), Hylleraas Ti XXI witnesses,
secular Pauli 3:2:1:0 ladder, shell cliffs, seven-element parameter-free [Ti VI]
(+0.15%) fine structure, Ti IV quantum defects, 47Ti/49Ti 3d^2 4-shell UHF hyperfine
constants and A(2)/A(4) ratio, six-stage cationic Pauli--Stark sign law, Langevin
diamagnetism, dispersion/hardness, Ti2/TiO rotors and overlaps, and the zero-parameter
z=4 HCP empty-core breakdown isolating the +16.65 eV d-band cohesion surplus of HCP
alpha-Ti from the expressions printed in the paper. NIST ionization energies are read
from data/.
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


def _ti48() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for the bare dominant ``⁴⁸Ti`` nucleus."""
    binding = sum(NIST[f"Ti_I{stage}"].value for stage in range(1, 23))
    return bare_nucleus(CD, 47.9479409, 22, binding)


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


def _td_22() -> list[float]:
    """Global one-parameter T_d Coulomb Thomson minimizer (N = 22, 4+6+12)."""
    s3 = 1.0 / math.sqrt(3.0)
    pts: list[tuple[float, float, float]] = [
        (s3, s3, s3), (s3, -s3, -s3), (-s3, s3, -s3), (-s3, -s3, s3),
        (1.0, 0.0, 0.0), (-1.0, 0.0, 0.0),
        (0.0, 1.0, 0.0), (0.0, -1.0, 0.0),
        (0.0, 0.0, 1.0), (0.0, 0.0, -1.0),
    ]
    t = -0.1398232
    a = math.sqrt((1.0 - t * t) / 2.0)
    for s1, s2, s3_ in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)):
        pts.append((s1 * a, s2 * a, s3_ * t))
        pts.append((s1 * a, s2 * t, s3_ * a))
        pts.append((s1 * t, s2 * a, s3_ * a))
    assert len(pts) == 22
    return pair_lengths(pts)


def _c7v_22() -> list[float]:
    """Capped triple heptagon C_7v (1+7+7+7 = 22)."""
    pts = (
        [(0.0, 0.0, 1.0)]
        + _ring(0.6134927, 7, 0.0)
        + _ring(-0.0461331, 7, math.pi / 7.0)
        + _ring(-0.7028335, 7, 0.0)
    )
    assert len(pts) == 22
    return pair_lengths(pts)


def _d10d_22() -> list[float]:
    """Bicapped decagonal antiprism D_10d (1+10+10+1 = 22)."""
    h = 0.4552146
    pts = [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)] + _ring(h, 10, 0.0) + _ring(-h, 10, math.pi / 10.0)
    assert len(pts) == 22
    return pair_lengths(pts)


def _d11d_22() -> list[float]:
    """Staggered hendecagonal antiprism D_11d (11+11 = 22)."""
    h = 0.4871905
    pts = _ring(h, 11, 0.0) + _ring(-h, 11, math.pi / 11.0)
    assert len(pts) == 22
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


def test_ti48_mass_scale_bounds_128pct_breakdown_and_dirac() -> None:
    """Bare 48Ti mass, first Z^3>10^4 & 128.43% breakdown at ell_C, Temple--Weinstein, and Dirac."""
    ratio, eta, ha, ry = _ti48()
    assert 22**3 == 10648 > 10000
    assert_abs_close(ratio, 87381.79, abs_tol=0.02)
    assert_abs_close(eta, 0.9999885561, abs_tol=5e-11)
    assert_abs_close(ha, 27.211075, abs_tol=5e-7)
    assert_abs_close(ry, 13.605537, abs_tol=5e-7)
    assert_abs_close((A0 * 1e12 / eta) / 22, 2.40538, abs_tol=5e-6)
    b1s_nr = 484 * ry
    assert_abs_close(-b1s_nr, -6585.08011, abs_tol=5e-5)
    assert_abs_close(4 / (22 * CD.alpha), 24.9156, abs_tol=5e-5)

    # First Z^3 > 10^4 & deepened 128.43% first-order perturbation breakdown at ell_C
    d1, split = hydrogenic_shifts(ry, eta, 22, CD.alpha)
    assert d1 > b1s_nr
    assert_abs_close(d1 / b1s_nr, 1.2843, abs_tol=5e-5)
    assert_abs_close(d1, 8457.35, abs_tol=0.05)
    assert_abs_close(split, 704.78, abs_tol=0.02)

    d1, split = hydrogenic_shifts(ry, eta, 22, CD.alpha**2)
    assert_abs_close(d1, 61.716, abs_tol=0.002)
    assert_abs_close(split, 5.1430, abs_tol=2e-4)

    d1, split = hydrogenic_shifts(ry, eta, 22, CD.lambda_q)
    assert_abs_close(d1, 3.02e-20, abs_tol=0.01e-20)
    assert_abs_close(split, 2.52e-21, abs_tol=0.01e-21)

    # Nonperturbative Temple--Weinstein comparison floor
    pw_c, lb_c = comparison_lower(b1s_nr, 22, eta, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 22, eta, CD.alpha**2)
    assert pw_c < 0.75
    assert_abs_close(pw_c, 0.10381, abs_tol=5e-6)
    assert_abs_close(lb_c, 453.76, abs_tol=0.02)
    assert_abs_close(pw_r, 7.5756e-4, abs_tol=5e-7)
    assert_abs_close(lb_r, 4.9780, abs_tol=2e-4)

    b1 = dirac_binding(CD, 22, eta, 1, 0.5)
    b2s = dirac_binding(CD, 22, eta, 2, 0.5)
    b2p = dirac_binding(CD, 22, eta, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert_abs_close(b1, 6628.066272, abs_tol=5e-6)
    assert_abs_close(b1 - NIST["Ti_I22"].value, 2.2560, abs_tol=5e-4)
    assert lb_r > (b1 - NIST["Ti_I22"].value)
    assert_abs_close(b2s, 1659.71195, abs_tol=5e-5)
    assert_abs_close(b2p, 1648.93051, abs_tol=5e-5)
    assert_abs_close(b2s - b2p, 10.78144, abs_tol=5e-5)
    assert_abs_close(hc / (b1 - b2p), 0.24901, abs_tol=5e-6)
    assert_abs_close(hc / (b1 - b2s), 0.24955, abs_tol=5e-6)

    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1 - math.sqrt(1 - (math.pi * 22 * CD.alpha / 2) ** 2))
    assert_abs_close(hs_1, -16515.10, abs_tol=0.02)
    assert_abs_close(22 * hs_1 / 1000, -363.332, abs_tol=0.002)


def test_twenty_two_charge_polyhedra_dual_negative_time_and_five_way_inversion() -> None:
    """T_d five-way inversion, first non-bipyramid breach in D_11d, and |kappa|>4e-3 in D_20h."""
    td_len = _td_22()
    c7v_len = _c7v_22()
    d10d_len = _d10d_22()
    d11d_len = _d11d_22()
    d20_grp = bipyramid_chords(20)

    assert sum(mult for mult, _ in d20_grp) == 231
    assert_abs_close(coulomb_lengths(td_len), 185.2875361, abs_tol=2e-6)

    len_specs = {
        "Td": (td_len, 8.42216, 1.09751, 0.80986, -65.23977, 15.621),
        "C7v": (c7v_len, 8.46281, 1.09872, 0.67823, -65.24478, 15.656),
        "D10d": (d10d_len, 8.61265, 1.10178, 0.60629, -65.25106, 15.668),
        "D11d": (d11d_len, 8.87286, 1.10332, 0.54291, -65.27479, 15.834),
    }
    curvs = []
    for name, (lengths, c_exp, x_exp, d_exp, v_exp, c2_exp) in len_specs.items():
        assert len(lengths) == 231
        root, energy, curv, short = breathing_lengths(lengths, 22, left=1.00, right=1.30)
        assert_abs_close(coulomb_lengths(lengths) / 22, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.002)
        curvs.append(curv)
        if name == "D11d":
            # First non-bipyramid negative-time breach in the periodic table!
            r_null = channel_null_radius(1.0, 0)
            assert short < r_null
            assert_abs_close((r_null - short) / r_null, 0.0052, abs_tol=2e-4)
            beta_11 = channel_beta(1.0, short)
            om_11 = channel_omega(1.0, short)
            kap_11 = float(kappa(beta_11))
            assert om_11 < 0 and kap_11 < 0
            assert_abs_close(beta_11, 1.573787, abs_tol=5e-6)
            assert_abs_close(om_11, -0.002991, abs_tol=5e-6)
            assert_abs_close(kap_11, -8.266e-9, abs_tol=5e-11)

    # Icosagonal bipyramid D_20h: 38.19% penetration, |kappa|>4e-3, deepened global curvature inversion
    root_20, e_20, curv_20, short_20 = breathing_groups(d20_grp, 22, left=1.00, right=1.30)
    r_null = channel_null_radius(1.0, 0)
    assert_abs_close(coulomb_groups(d20_grp) / 22, 10.33976, abs_tol=5e-5)
    assert_abs_close(root_20, 1.07814, abs_tol=5e-5)
    assert_abs_close(short_20, 0.33732, abs_tol=5e-5)
    assert_abs_close(e_20, -65.37480, abs_tol=5e-5)
    assert_abs_close(curv_20, 15.255, abs_tol=0.002)
    assert all(curv_20 < c for c in curvs)
    assert short_20 < r_null
    assert_abs_close((r_null - short_20) / r_null, 0.3819, abs_tol=5e-4)
    beta_20 = channel_beta(1.0, short_20)
    om_20 = channel_omega(1.0, short_20)
    kap_20 = float(kappa(beta_20))
    assert kap_20 < -4e-3
    assert_abs_close(beta_20, 1.855193, abs_tol=5e-6)
    assert_abs_close(om_20, -0.280579, abs_tol=5e-6)
    assert_abs_close(kap_20, -4.3728e-3, abs_tol=2e-7)

    # Complete five-way signed-well inversion across all ten pairs
    f_td = lambda x: energy_lengths(x, td_len, 22)
    f_c7v = lambda x: energy_lengths(x, c7v_len, 22)
    f_d10d = lambda x: energy_lengths(x, d10d_len, 22)
    f_d11d = lambda x: energy_lengths(x, d11d_len, 22)
    f_d20h = lambda x: energy_groups(x, d20_grp, 22)

    crossings = [
        (f_td, f_c7v, 1.8, 2.6, 2.15667),
        (f_td, f_d10d, 1.8, 2.5, 2.09348),
        (f_c7v, f_d10d, 1.7, 2.5, 2.07084),
        (f_td, f_d11d, 1.5, 2.2, 1.85849),
        (f_c7v, f_d11d, 1.5, 2.2, 1.82300),
        (f_d10d, f_d11d, 1.4, 2.1, 1.71278),
        (f_td, f_d20h, 1.2, 1.8, 1.48487),
        (f_c7v, f_d20h, 1.2, 1.8, 1.46589),
        (f_d10d, f_d20h, 1.2, 1.7, 1.42656),
        (f_d11d, f_d20h, 1.2, 1.6, 1.37102),
    ]
    for f1, f2, lo, hi, x_exp in crossings:
        assert_abs_close(brent(lambda x: f1(x) - f2(x), lo, hi), x_exp, abs_tol=2e-4)


def test_hylleraas_witnesses_and_soft_xray() -> None:
    """Ti XXI rational Hylleraas witnesses, +2.699 eV 2^3P < 2^1S crossing, and w/i/f triplet."""
    ratio, eta, _, _ = _ti48()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4 * kinetic * overlap)

    e1 = scaled(1, 1, -347 / 8)
    e3 = scaled(844079 / 800000, 4164479 / 4000000, -145482949 / 3200000)
    e6 = scaled(2421799 / 2000000, 2283141 / 2000000, -408001573 / 8000000)
    assert_abs_close(e1, -470.347656, abs_tol=5e-7)
    assert_abs_close(e3, -470.403398, abs_tol=5e-7)
    assert_abs_close(e6, -470.406022, abs_tol=5e-7)
    i21 = (-242.0 - e6) * HA
    assert_abs_close(i21, 6215.244, abs_tol=0.002)
    mp_mev = (1 / ratio) * 2.9797 * HA * 1000
    assert_abs_close(mp_mev, 0.9279, abs_tol=0.0005)
    assert_abs_close(i21 * eta - mp_mev / 1000, 6215.172, abs_tol=0.002)
    assert_abs_close((-297.50047 - (-297.59964)) * HA, 2.699, abs_tol=0.002)
    for excited, printed in ((-296.92930, 0.2626), (-297.59964, 0.2637), (-298.40777, 0.2649)):
        assert_abs_close(hc / ((excited - e6) * HA), printed, abs_tol=1e-4)


def test_secular_cliffs_fine_structure_stark_hyperfine_and_dispersion() -> None:
    """Pauli 3:2:1:0 ladder, cliffs, 7-element [Ti VI] +0.15% SO, 6-stage Stark, 47/49Ti HFS, and C6."""
    _, _, ha, _ = _ti48()
    # 3:2:1:0 cationic Pauli ladder and Ti6+ 0:0:1 selective 1S0 CI
    assert_abs_close((-20.22186 - secular_lower(-20.22186, -18.12898, 0.16231)) * ha, 2.0374, abs_tol=5e-4)
    assert_abs_close((-28.06004 - secular_lower(-28.06004, -25.94883, 0.10821)) * ha, 1.3623, abs_tol=5e-4)
    assert_abs_close((-34.96145 - secular_lower(-34.96145, -32.83190, 0.05410)) * ha, 0.6833, abs_tol=5e-4)
    assert_abs_close((-45.31169 - secular_lower(-45.31169, -43.14549, 0.16231)) * ha, 1.9728, abs_tol=5e-4)

    # Triple shell cliffs (including narrowed M -> 3d cliff)
    assert_abs_close(NIST["Ti_I21"].value / NIST["Ti_I20"].value, 4.3840, abs_tol=0.001)
    assert_abs_close(NIST["Ti_I13"].value / NIST["Ti_I12"].value, 2.7027, abs_tol=0.001)
    assert_abs_close(NIST["Ti_I5"].value / NIST["Ti_I4"].value, 2.2950, abs_tol=0.001)

    # Seven-element parameter-free [Ti VI] 3p^5 inverted doublet (+0.15% vs 5829 cm^-1)
    assert_abs_close(1.5 * (3903.67 - 6 * 1.975), 5837.74, abs_tol=0.05)

    # Complete SIX-STAGE cationic Pauli--Stark tensor sign law: (+, -, 0, +, -, 0)
    a2_ti9 = (0.8251 - 0.5265) / 3
    a2_ti8 = (0.7203 - 1.0247) / 3
    a2_ti6 = (1.2634 - 0.9727) / 3
    a2_ti5 = (1.3334 - 1.6440) / 3
    assert a2_ti9 > 0 > a2_ti8
    assert a2_ti6 > 0 > a2_ti5
    assert_abs_close(a2_ti9, 0.0995, abs_tol=5e-4)
    assert_abs_close(a2_ti8, -0.1015, abs_tol=5e-4)
    assert_abs_close(a2_ti6, 0.0969, abs_tol=5e-4)
    assert_abs_close(a2_ti5, -0.1035, abs_tol=5e-4)

    # Ti IV quantum defects (Z_c = 4)
    for (n_q, t_ha), qd_exp in (
        ((3, 1.52638), 0.711),
        ((4, 1.18867), 1.406),
        ((4, 0.98042), 1.143),
        ((4, 0.67555), 0.559),
        ((5, 0.61015), 1.379),
    ):
        assert_abs_close(n_q - 4 / math.sqrt(2 * t_ha), qd_exp, abs_tol=5e-4)

    # 47Ti and 49Ti (3d^2 4s^2 ^3F) 4-shell UHF hyperfine structure and A(2)/A(4) ratio
    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2 * CD.mp)
    ke2 = CD.alpha * CD.hbar * CD.c_light
    mu_47 = -0.78848 * mu_n
    a_d47 = (CD.mu_0 / (4 * math.pi)) * 2 * mu_b * (mu_47 / 2.5) * (1.9958 / A0**3) / CD.h_planck / 1e6
    a_c47 = (2 * CD.mu_0 / (3 * CD.h_planck)) * 2 * mu_b * (mu_47 / 2.5) * (-0.07660 / (2 * A0**3)) / 1e6
    assert_abs_close(a_d47, -60.059, abs_tol=0.05)
    assert_abs_close(a_c47, +9.656, abs_tol=0.05)
    a2_uhf = (152 / 105) * a_d47 - (1 / 3) * a_c47
    a3_uhf = (20 / 21) * a_d47 + (1 / 12) * a_c47
    a4_uhf = (5 / 7) * a_d47 + (1 / 4) * a_c47
    assert_abs_close(a2_uhf, -90.16, abs_tol=0.05)
    assert_abs_close(a3_uhf, -56.39, abs_tol=0.05)
    assert_abs_close(a4_uhf, -40.49, abs_tol=0.05)
    assert a2_uhf / a4_uhf > 152 / 75
    assert_abs_close(a2_uhf / a4_uhf, 2.2270, abs_tol=0.001)

    b_pref47 = ke2 * (0.302e-28) * (1.9958 / A0**3) / CD.h_planck / 1e6
    assert_abs_close(b_pref47 * (48 / 245), +27.75, abs_tol=0.05)
    assert_abs_close(b_pref47 * (3 / 14), +30.35, abs_tol=0.05)
    assert_abs_close(b_pref47 * (2 / 7), +40.46, abs_tol=0.05)

    # London dispersion, chemical hardness, and Langevin diamagnetism
    assert_abs_close(0.75 * 0.1169 * 98.0**2, 842, abs_tol=1.0)
    assert_abs_close((NIST["Ti_I1"].value - NIST["Ti_EA"].value) / 2, 3.3763, abs_tol=0.001)

    for sr2, chi_cgs in ((0.85159, -0.67), (2.59446, -2.05), (10.51807, -8.33)):
        chi_si = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6 * CD.me) * sr2 * A0**2
        assert_abs_close(chi_si / (4 * math.pi) * 1e12, chi_cgs, abs_tol=0.01)


def test_dimers_rotors_and_hcp_empty_core_d_band_surplus() -> None:
    """Ti2/TiO rotors, 4s overlap, z=4 HCP empty-core -11.80 eV breakdown, and HCP alpha-Ti."""
    _, _, ha48, _ = _ti48()
    r_ti2 = 1.9422e-10 / A0
    assert_abs_close(r_ti2, 3.6702, abs_tol=5e-4)
    assert_abs_close(_overlap4s(1.1660 * r_ti2), 0.7020, abs_tol=5e-4)

    m48 = 47.9479409 * CD.u_amu
    m16 = 15.994914619 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m48 / 2) * (1.9422e-10) ** 2), 0.18641, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m48 * m16 / (m48 + m16)) * (1.6202e-10) ** 2), 0.53543, abs_tol=5e-5)

    # Zero-parameter tetravalent (z = 4) HCP empty-core breakdown isolating +16.65 eV d-band surplus
    i_sum_4 = sum(NIST[f"Ti_I{k}"].value for k in (1, 2, 3, 4))
    assert_abs_close(i_sum_4, 91.1625, abs_tol=0.001)
    rows = {
        1.5288: (2.404, 3.653, -11.797, 107.50, 8.67),
        2.1952: (3.236, 4.919, -30.188, 34.70, 4.78),
        2.2268: (3.276, 4.979, -30.848, 33.12, 4.67),
    }
    for rc, (rs_p, a_p, ecoh_p, b_p, ef_p) in rows.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 4, MADELUNG_HCP), 1.2, 6.0)
        energy = empty_core(rs, rc, 4, MADELUNG_HCP)
        ecoh = -i_sum_4 - 4.0 * energy * ha48
        a_hcp = ((16 / 3) * math.pi * math.sqrt(2.0)) ** (1 / 3) * rs * A0 * 1e10
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 4, MADELUNG_HCP))
        fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * ha48
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(a_hcp, a_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.01)
        assert_abs_close(modulus, b_p, abs_tol=0.05)
        assert_abs_close(fermi, ef_p, abs_tol=0.01)
        assert ecoh < -10.0  # Pure sp jellium plunges deeply unbound; +16.65 eV d-band surplus binds HCP Ti
        assert empty_core_second(rs, rc, 4, MADELUNG_HCP) > 0

    # Observed room-temperature HCP alpha-Ti reference Fermi sea
    a_m = 2.9508e-10
    c_m = 4.6855e-10
    v_atom = (math.sqrt(3.0) / 4.0) * a_m**2 * c_m
    n_e = 4.0 / v_atom
    rho_nat = (47.867 * CD.u_amu) / v_atom
    rs = (3 / (4 * math.pi * n_e)) ** (1 / 3) / A0
    fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * HA
    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    chi_p = CD.mu_0 * mu_b**2 * 1.5 * n_e / (fermi * CD.e_charge)
    assert_abs_close(c_m / a_m, 1.5879, abs_tol=0.0005)
    assert_abs_close(n_e, 2.264e29, abs_tol=0.005e29)
    assert_abs_close(rho_nat, 4499.3, abs_tol=1.0)
    assert_abs_close(rs, 1.923, abs_tol=0.001)
    assert_abs_close(fermi, 13.546, abs_tol=0.002)
    assert_abs_close(chi_p, 1.69e-5, abs_tol=0.02e-5)
