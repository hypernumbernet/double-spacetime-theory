"""Closed-form and numerical checks for papers/atoms/dst-038strontium.tex.

Recomputes the scale bounds (even Z=38=2*19, Z^2=1444, Z^3=54872, bare 84/86/87/88Sr
nuclear masses, 1.39258 pm Bohr radius, FIRST >20 keV Dirac 1s_1/2 binding energy
20039.436 eV, FIRST BOTH >15 keV hard X-ray Lyman-alpha doublet [15.10398/15.00478 keV,
0.08209/0.08263 nm], FIRST >800,000 cm^-1 2p doublet [99.2022 eV = 800120 cm^-1],
43583.4 eV [221.84%] ell_C 1s shift, nonperturbative Temple--Weinstein floors
[1206.247 eV at ell_C, 25.6137 eV at r_cl], relativistic ceiling 4/(38 alpha) = 14.4248,
and -1.938891 MeV Herbst--Salpeter floor), 38-charge even spherical polyhedra
(sixfold magic D_6d global minimizer with FIRST triple energy re-crossing against
D_12h at x=1.03413, 1.18489, 2.60854 and double re-crossing against D_9d, FIRST >40%
non-bipyramid breach and |Omega_E|>0.30 in D_19d [+41.73%, Omega=-0.315047], and
108-pair triple-shell j=1,2,3 D_36h breach with FIRST >30% curvature softening [-30.58%]),
Hylleraas Sr XXXVII rational witnesses (-1420.405781 Ha, FIRST >19 keV nonrelativistic
I37 = 19004.470 eV, +5.353 eV 2^3P < 2^1S crossing, FIRST all-three >14 keV w/i/f
X-rays), n=3 and n=4 cationic 3:2:1:0 Pauli ladders, six shell cliffs, neutral Sr I
2x2 {5s^2,5p^2} CI and 39.5% destructive dipole cut, 2p/3p/4p fine structure including
FIRST R>20 extreme intermediate coupling in Sr V (R_obs=20.234, R_IC=20.622), 87Sr
cationic quintuple-shell UHF clock hyperfine structure and FIRST >1 GHz cationic 4p^n
quadrupole sign law, dual six-stage cationic 3p^n and 4p^n Pauli--Stark sign laws,
FIRST >35,000 K 4c DCB Van Vleck peak (35039 K in [Sr XXII]), 99.6% resonance-saturated
polarizability and London C6 (2883.5 Ha a0^6), Sr2/Sr2+/SrO overlaps and rotors,
zero-parameter z=2 FCC Ashcroft empty-core metallic strontium (with FIRST Group-2 ns
unbinding crossover r_c^(4s) = 2.9598 > r_c^crit = 2.3774 a0), 84/88Sr BEC CPTP
collapse-gravity bounds, and 87Sr 698 nm optical-lattice clock millimeter redshift.
NIST ionization energies are read from data/.
"""

from __future__ import annotations

import math

import pytest

from calc.bec import collapse_gravity_bec_bounds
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
MADELUNG_FCC = 1.79174723
CM_TO_EV = CD.h_planck * CD.c_light * 100.0 / CD.e_charge
EPS0 = 1.0 / (CD.mu_0 * CD.c_light**2)


def _sr_iso(mass_u: float) -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for a bare strontium nucleus."""
    binding = sum(NIST[f"Sr_I{stage}"].value for stage in range(1, 39))
    return bare_nucleus(CD, mass_u, 38, binding)


def _sr88() -> tuple[float, float, float, float]:
    return _sr_iso(87.905612257)


def _sr87() -> tuple[float, float, float, float]:
    return _sr_iso(86.908877497)


def _sr86() -> tuple[float, float, float, float]:
    return _sr_iso(85.90926073)


def _sr84() -> tuple[float, float, float, float]:
    return _sr_iso(83.913419118)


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


def _d6d_38() -> list[float]:
    """Global D_6d sixfold magic Thomson minimizer (1 + 6x6 + 1 = 38)."""
    h1, h2, h3 = 0.8031706, 0.4581934, 0.1698721
    pts = (
        [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
        + _ring(h1, 6, 0.0)
        + _ring(-h1, 6, math.pi / 6.0)
        + _ring(h2, 6, math.pi / 6.0)
        + _ring(-h2, 6, 0.0)
        + _ring(h3, 6, 0.0)
        + _ring(-h3, 6, math.pi / 6.0)
    )
    assert len(pts) == 38
    return pair_lengths(pts)


def _d9d_38() -> list[float]:
    h1, h2 = 0.7230274, 0.2407815
    pts = (
        [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
        + _ring(h1, 9, 0.0)
        + _ring(-h1, 9, math.pi / 9.0)
        + _ring(h2, 9, math.pi / 9.0)
        + _ring(-h2, 9, 0.0)
    )
    assert len(pts) == 38
    return pair_lengths(pts)


def _d12h_38() -> list[float]:
    h1 = 0.6288269
    pts = (
        [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
        + _ring(h1, 12, 0.0)
        + _ring(0.0, 12, math.pi / 12.0)
        + _ring(-h1, 12, 0.0)
    )
    assert len(pts) == 38
    return pair_lengths(pts)


def _d18d_38() -> list[float]:
    h1 = 0.4410626
    pts = [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)] + _ring(h1, 18, 0.0) + _ring(-h1, 18, math.pi / 18.0)
    assert len(pts) == 38
    return pair_lengths(pts)


def _d19_38(twist: float) -> list[float]:
    h1 = 0.4562010
    pts = _ring(h1, 19, 0.0) + _ring(-h1, 19, twist)
    assert len(pts) == 38
    return pair_lengths(pts)


def _overlap5s(x: float) -> float:
    return (
        1.0
        + x
        + (13.0 / 27.0) * x**2
        + (4.0 / 27.0) * x**3
        + (31.0 / 945.0) * x**4
        + (16.0 / 2835.0) * x**5
        + (16.0 / 19845.0) * x**6
        + (2.0 / 19845.0) * x**7
        + (2.0 / 178605.0) * x**8
        + (1.0 / 893025.0) * x**9
        + (1.0 / 9823275.0) * x**10
    ) * math.exp(-x)


def test_sr38_mass_scale_bounds_first_20kev_1s_and_15kev_lyman() -> None:
    """Bare Sr isotopes, >20 keV Dirac 1s_1/2, both >15 keV Lyman-alpha, >800k cm^-1 2p, TW, HS."""
    ratio88, eta88, ha88, ry88 = _sr88()
    ratio87, eta87, ha87, _ = _sr87()
    ratio86, eta86, ha86, _ = _sr86()
    ratio84, eta84, ha84, _ = _sr84()
    assert 38**3 == 54872
    assert_abs_close(ratio88, 160204.30, abs_tol=0.05)
    assert_abs_close(ratio87, 158387.36, abs_tol=0.05)
    assert_abs_close(ratio86, 156565.17, abs_tol=0.05)
    assert_abs_close(ratio84, 152926.97, abs_tol=0.05)
    assert_abs_close(eta88, 0.9999937580, abs_tol=5e-11)
    assert_abs_close(ha88, 27.211216, abs_tol=5e-7)
    assert_abs_close(ha87, 27.211214, abs_tol=5e-7)
    assert_abs_close(ha86, 27.211212, abs_tol=5e-7)
    assert_abs_close(ha84, 27.211208, abs_tol=5e-7)
    assert_abs_close((A0 * 1e12 / eta88) / 38.0, 1.392580, abs_tol=5e-6)

    b1s_nr = (38**2) * ry88
    assert_abs_close(b1s_nr, 19646.4982, abs_tol=5e-4)
    assert_abs_close(4.0 / (38.0 * CD.alpha), 14.4248, abs_tol=5e-5)

    # First-order ell_C, r_cl, ell_Q shifts
    d1_c, sp_c = hydrogenic_shifts(ry88, eta88, 38, CD.alpha)
    assert_abs_close(d1_c, 43583.4, abs_tol=0.2)
    assert_abs_close(d1_c / b1s_nr, 2.2184, abs_tol=5e-5)
    assert_abs_close(sp_c, 3631.95, abs_tol=0.1)

    d1_r, sp_r = hydrogenic_shifts(ry88, eta88, 38, CD.alpha**2)
    assert_abs_close(d1_r, 318.04, abs_tol=0.01)
    assert_abs_close(sp_r, 26.5036, abs_tol=5e-4)

    d1_q, sp_q = hydrogenic_shifts(ry88, eta88, 38, CD.lambda_q)
    assert_abs_close(d1_q, 1.558e-19, abs_tol=0.002e-19)
    assert_abs_close(sp_q, 1.299e-20, abs_tol=0.002e-20)

    # Nonperturbative Temple--Weinstein comparison floors strictly exceed Dirac--NIST residual
    pw_c, lb_c = comparison_lower(b1s_nr, 38, eta88, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 38, eta88, CD.alpha**2)
    assert pw_c < 0.75
    assert_abs_close(pw_c, 0.179314, abs_tol=5e-6)
    assert_abs_close(lb_c, 1206.247, abs_tol=0.01)
    assert_abs_close(pw_r, 1.3085e-3, abs_tol=5e-7)
    assert_abs_close(lb_r, 25.6137, abs_tol=0.001)

    # FIRST >20 keV Dirac 1s_1/2, FIRST BOTH >15 keV Lyman-alpha, FIRST >800,000 cm^-1 2p doublet
    b1 = dirac_binding(CD, 38, eta88, 1, 0.5)
    b2s = dirac_binding(CD, 38, eta88, 2, 0.5)
    b2p = dirac_binding(CD, 38, eta88, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 20000.0
    assert_abs_close(b1, 20039.4359, abs_tol=0.002)
    res_dirac = b1 - NIST["Sr_I38"].value
    assert_abs_close(res_dirac, 14.1659, abs_tol=0.002)
    assert lb_r > res_dirac and lb_c > res_dirac
    assert_abs_close(b2s - b2p, 99.2022, abs_tol=0.001)
    assert (b2s - b2p) / CM_TO_EV > 800000.0
    assert_abs_close((b2s - b2p) / CM_TO_EV, 800119.7, abs_tol=1.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 15000.0 and ly2 > 15000.0
    assert_abs_close(ly1 / 1000.0, 15.10398, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 15.00478, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.08209, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.08263, abs_tol=5e-5)

    # Normal reduced-mass isotope shifts in Ly-alpha1
    ly1_86 = dirac_binding(CD, 38, eta86, 1, 0.5) - dirac_binding(CD, 38, eta86, 2, 1.5)
    ly1_87 = dirac_binding(CD, 38, eta87, 1, 0.5) - dirac_binding(CD, 38, eta87, 2, 1.5)
    assert_abs_close((ly1 - ly1_86) * 1000.0, 2.1914, abs_tol=0.002)
    assert_abs_close((ly1 - ly1_87) * 1000.0, 1.0815, abs_tol=0.002)

    # Multi-electron Herbst--Salpeter floor (-1.938891 MeV)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - (math.pi * 38.0 * CD.alpha / 2.0) ** 2))
    assert_abs_close(hs_1, -51023.45, abs_tol=0.05)
    assert_abs_close(38 * hs_1 / 1e6, -1.938891, abs_tol=5e-6)


def test_thirty_eight_charge_polyhedra_d6d_triple_recrossing_40pct_d19d_and_30pct_d36h() -> None:
    """Sixfold magic D_6d triple re-crossing, >40% non-bipyramid D_19d, and -30.58% 108-pair D_36h."""
    d6d_len = _d6d_38()
    d9d_len = _d9d_38()
    d12h_len = _d12h_38()
    d18d_len = _d18d_38()
    d19d_len = _d19_38(math.pi / 19.0)
    d19h_len = _d19_38(0.0)
    d36_grp = bipyramid_chords(36)
    assert sum(mult for mult, _ in d36_grp) == 703
    assert_abs_close(coulomb_lengths(d6d_len), 593.03850357, abs_tol=2e-6)

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "D6d": (d6d_len, 15.60628, 1.09892, 0.62857, -191.21798, 47.326),
        "D9d": (d9d_len, 15.65751, 1.09914, 0.51940, -191.21676, 47.169),
        "D12h": (d12h_len, 15.85067, 1.09886, 0.44228, -191.21601, 46.597),
        "D18d": (d18d_len, 16.74675, 1.09106, 0.34007, -191.28626, 44.342),
        "D19d": (d19d_len, 17.20235, 1.08569, 0.31804, -191.36794, 43.844),
        "D19h": (d19h_len, 17.20235, 1.08569, 0.31804, -191.36794, 43.843),
    }
    for name, (lengths, c_exp, x_exp, d_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 703
        root, energy, curv, short = breathing_lengths(lengths, 38, left=0.85, right=1.30)
        assert_abs_close(coulomb_lengths(lengths) / 38.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.005)
        if name == "D19d":
            pen = (r_null - short) / r_null
            assert pen > 0.40
            assert_abs_close(pen, 0.4173, abs_tol=3e-4)
            om = channel_omega(1.0, short)
            assert om < -0.30
            assert_abs_close(om, -0.315047, abs_tol=5e-6)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -5.8134e-3, abs_tol=5e-7)

    # FIRST TRIPLE ENERGY RE-CROSSING of magic D_6d against D_12h & double against D_9d
    f_d6 = lambda x: energy_lengths(x, d6d_len, 38)
    f_d9 = lambda x: energy_lengths(x, d9d_len, 38)
    f_d12 = lambda x: energy_lengths(x, d12h_len, 38)
    f_d18 = lambda x: energy_lengths(x, d18d_len, 38)
    f_d19 = lambda x: energy_lengths(x, d19d_len, 38)
    f_d36 = lambda x: energy_groups(x, d36_grp, 38)

    assert_abs_close(brent(lambda x: f_d6(x) - f_d9(x), 1.12, 1.35), 1.17899, abs_tol=2e-4)
    assert_abs_close(brent(lambda x: f_d6(x) - f_d9(x), 2.40, 3.30), 2.87379, abs_tol=2e-4)
    assert_abs_close(brent(lambda x: f_d6(x) - f_d12(x), 1.00, 1.09), 1.03413, abs_tol=2e-4)
    assert_abs_close(brent(lambda x: f_d6(x) - f_d12(x), 1.12, 1.35), 1.18489, abs_tol=2e-4)
    assert_abs_close(brent(lambda x: f_d6(x) - f_d12(x), 2.20, 3.00), 2.60854, abs_tol=2e-4)
    assert_abs_close(brent(lambda x: f_d6(x) - f_d18(x), 1.80, 2.30), 2.04428, abs_tol=2e-4)
    assert_abs_close(brent(lambda x: f_d6(x) - f_d19(x), 1.50, 2.00), 1.73714, abs_tol=2e-4)
    assert_abs_close(brent(lambda x: f_d6(x) - f_d36(x), 1.35, 1.80), 1.55027, abs_tol=2e-4)

    # Hexatriacontagonal bipyramid D_36h: 108-pair triple-shell breach & FIRST >30% curvature softening
    root_36, e_36, curv_36, short_36 = breathing_groups(d36_grp, 38, left=0.80, right=1.30)
    assert_abs_close(coulomb_groups(d36_grp) / 38.0, 21.48573, abs_tol=5e-5)
    assert_abs_close(root_36, 0.97638, abs_tol=5e-5)
    assert_abs_close(short_36, 0.170195, abs_tol=5e-5)
    assert_abs_close(e_36, -192.97035, abs_tol=5e-5)
    assert_abs_close(curv_36, 32.855, abs_tol=0.005)
    soft = (47.326 - curv_36) / 47.326
    assert soft > 0.30
    assert_abs_close(soft, 0.3058, abs_tol=5e-4)

    d1_36 = 2.0 * math.sin(1.0 * math.pi / 36.0) * root_36
    d2_36 = 2.0 * math.sin(2.0 * math.pi / 36.0) * root_36
    d3_36 = 2.0 * math.sin(3.0 * math.pi / 36.0) * root_36
    d4_36 = 2.0 * math.sin(4.0 * math.pi / 36.0) * root_36
    assert d1_36 < r_null and d2_36 < r_null and d3_36 < r_null < d4_36  # 108 pairs inside!
    assert_abs_close(channel_omega(1.0, d1_36), -0.658086, abs_tol=5e-6)
    assert_abs_close(float(kappa(channel_beta(1.0, d1_36))), -2.3873e-2, abs_tol=5e-6)
    assert_abs_close(d2_36, 0.339094, abs_tol=5e-6)
    assert_abs_close(channel_omega(1.0, d2_36), -0.277491, abs_tol=5e-6)
    assert_abs_close(d3_36, 0.505413, abs_tol=5e-6)
    assert_abs_close((r_null - d3_36) / r_null, 0.0739, abs_tol=3e-4)
    assert_abs_close(channel_omega(1.0, d3_36), -0.043972, abs_tol=5e-6)
    assert channel_omega(1.0, d4_36) > 0.0


def test_hylleraas_witnesses_first_19kev_nr_and_14kev_xray_triplet() -> None:
    """Sr XXXVII rational Hylleraas witnesses (-1420.405781 Ha), >19 keV I37^nr, and >14 keV w/i/f."""
    ratio88, eta88, _, _ = _sr88()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -603.0 / 8.0)
    e3 = scaled(8271963.0 / 8000000.0, 8201199.0 / 8000000.0, -620838731.0 / 8000000.0)
    e6 = scaled(19143171.0 / 16000000.0, 18077573.0 / 16000000.0, -1402210493.0 / 16000000.0)
    assert_abs_close(e1, -1420.347656, abs_tol=5e-7)
    assert_abs_close(e3, -1420.403326, abs_tol=5e-7)
    assert_abs_close(e6, -1420.405781, abs_tol=5e-7)
    i37_inf = (-1444.0 / 2.0 - e6) * HA
    assert i37_inf > 19000.0
    assert_abs_close(i37_inf, 19004.589, abs_tol=0.002)
    mp_mev = (1.0 / ratio88) * 5.0055 * HA * 1000.0
    assert_abs_close(mp_mev, 0.8502, abs_tol=0.0005)
    assert_abs_close(i37_inf * eta88 - mp_mev / 1000.0, 19004.470, abs_tol=0.002)

    crossing_ev = (-893.79073 - (-893.98746)) * HA
    assert_abs_close(crossing_ev, 5.353, abs_tol=0.002)
    for excited, e_kev_exp, lam_exp in (
        (-892.77137, 14.3577, 0.0864),
        (-893.98746, 14.3246, 0.0866),
        (-895.40074, 14.2861, 0.0868),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 14000.0 and hc / e_ev < 0.087
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=2e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_secular_cliffs_sr1_ci_sr5_ic_hyperfine_stark_van_vleck_and_dispersion() -> None:
    """Pauli ladders, 6 cliffs, Sr I CI & dipole cut, R>20 Sr V IC, 87Sr+ HFS, Stark, Van Vleck."""
    _, _, ha88, _ = _sr88()
    # n=3 and n=4 cationic 3:2:1:0 Pauli ladders & 0:0:1 selective 1S0 reopenings
    assert_abs_close((-98.06683 - secular_lower(-98.06683, -93.22990, 0.64226)) * ha88, 3.5191, abs_tol=0.001)
    assert_abs_close((-142.18313 - secular_lower(-142.18313, -137.25399, 0.42818)) * ha88, 2.3235, abs_tol=0.001)
    assert_abs_close((-184.35217 - secular_lower(-184.35217, -179.33080, 0.21409)) * ha88, 1.1505, abs_tol=0.001)
    assert_abs_close((-261.52829 - secular_lower(-261.52829, -256.32249, 0.64226)) * ha88, 3.2812, abs_tol=0.001)

    assert_abs_close((-12.02745 - secular_lower(-12.02745, -10.38237, 0.07593)) * ha88, 1.2226, abs_tol=0.001)
    assert_abs_close((-16.39451 - secular_lower(-16.39451, -14.78993, 0.05062)) * ha88, 0.8422, abs_tol=0.001)
    assert_abs_close((-20.16749 - secular_lower(-20.16749, -18.60343, 0.02531)) * ha88, 0.4359, abs_tol=0.001)
    assert_abs_close((-25.50139 - secular_lower(-25.50139, -24.01833, 0.07593)) * ha88, 1.3482, abs_tol=0.001)

    # Neutral Sr I 2x2 {5s^2, 5p^2} CI and 39.5% destructive dipole cut
    e_sr1 = secular_lower(-0.548146, -0.331023, 0.005898)
    assert_abs_close(e_sr1, -0.572565, abs_tol=5e-6)
    e_ion_5s = -10.2670 / ha88
    assert_abs_close((e_ion_5s - e_sr1) * ha88, 5.3133, abs_tol=0.002)
    w_p = (math.sqrt(0.005898) / (e_sr1 - (-0.331023))) ** 2
    w_p = w_p / (1.0 + w_p)
    assert_abs_close(w_p, 0.0918, abs_tol=5e-4)
    fac_dip = (math.sqrt(1.0 - w_p) - math.sqrt(w_p) / math.sqrt(3.0)) ** 2
    assert_abs_close(1.0 - fac_dip, 0.395, abs_tol=0.002)

    # Six shell and subshell cliffs
    assert_abs_close(NIST["Sr_I37"].value / NIST["Sr_I36"].value, 4.1943, abs_tol=0.001)
    assert_abs_close(NIST["Sr_I29"].value / NIST["Sr_I28"].value, 2.4111, abs_tol=0.001)
    assert_abs_close(NIST["Sr_I21"].value / NIST["Sr_I20"].value, 1.2041, abs_tol=0.001)
    assert_abs_close(NIST["Sr_I11"].value / NIST["Sr_I10"].value, 1.8278, abs_tol=0.001)
    assert_abs_close(NIST["Sr_I9"].value / NIST["Sr_I8"].value, 1.3062, abs_tol=0.001)
    assert_abs_close(NIST["Sr_I3"].value / NIST["Sr_I2"].value, 3.8878, abs_tol=0.001)

    # FIRST R>20 extreme 2x2 intermediate coupling in Sr V (4p^4 ^3P_{2,1,0}: R_obs = 20.234)
    z_sr5 = 6436.41
    e_1d = 2.154 / CM_TO_EV
    e_1s = 4.036 / CM_TO_EV
    e_j2 = secular_lower(-0.5 * z_sr5, e_1d, 0.5 * z_sr5**2)
    e_j1 = +0.5 * z_sr5
    e_j0 = secular_lower(+1.0 * z_sr5, e_1s, 2.0 * z_sr5**2)
    assert_abs_close(e_j1 - e_j2, 7397.6, abs_tol=2.0)
    assert_abs_close(e_j0 - e_j1, 358.7, abs_tol=2.0)
    r_ic = (e_j1 - e_j2) / (e_j0 - e_j1)
    assert r_ic > 20.0
    assert_abs_close(r_ic, 20.622, abs_tol=0.05)

    # M1 radiative lifetimes: B-like [Sr XXXIV] < 0.50 us, [Sr IV], [Sr XXII]
    assert_abs_close(1e6 / (0.8991e-11 * 623116.2**3), 0.460, abs_tol=0.002)
    assert_abs_close(1e6 / (1.7982e-11 * 559255.2**3), 0.318, abs_tol=0.002)
    assert_abs_close(1.0 / (1.7982e-11 * 9731.0**3), 0.0604, abs_tol=0.001)
    assert_abs_close(1e3 / (1.7982e-11 * 114320.0**3), 0.0372, abs_tol=0.0005)

    # 87Sr nuclear hyperfine prefactors & cationic quintuple-shell UHF clock splitting
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_c87 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (-1.09316 * mu_n / 4.5) / (A0**3) / 1e6
    pref_q87 = (CD.e_charge**2 / (4.0 * math.pi * EPS0 * CD.h_planck)) * (0.305e-28) / (A0**3) / 1e6
    assert_abs_close(pref_c87, -194.172, abs_tol=0.02)
    assert_abs_close(pref_q87, 71.664, abs_tol=0.02)

    # Sr9+ (4s) +2935.35 T contact field & 87Sr+ (5s) quintuple-shell UHF clock doublet
    assert_abs_close((2.0 * CD.mu_0 / 3.0) * mu_b * 55.9857 / (A0**3), 2935.35, abs_tol=0.1)
    assert_abs_close((2.0 * CD.mu_0 / 3.0) * mu_b * 3.89083 / (A0**3), 204.00, abs_tol=0.05)
    assert_abs_close(pref_c87 * 3.89083, -755.49, abs_tol=0.05)
    assert_abs_close(5.0 * abs(pref_c87 * 3.89083), 3777.45, abs_tol=0.2)

    # Dual six-stage cationic 3p^n & 4p^n Pauli--Stark sign laws (+, -, 0, +, -, 0)
    assert_abs_close((0.1322 - 0.0764) / 3.0, +0.0186, abs_tol=2e-4)
    assert_abs_close((0.0864 - 0.1416) / 3.0, -0.0184, abs_tol=2e-4)
    assert_abs_close((0.1016 - 0.0550) / 3.0, +0.0155, abs_tol=2e-4)
    assert_abs_close((0.0683 - 0.1112) / 3.0, -0.0143, abs_tol=2e-4)
    assert_abs_close((3.918 - 2.491) / 3.0, +0.476, abs_tol=2e-3)
    assert_abs_close((3.126 - 4.627) / 3.0, -0.500, abs_tol=2e-3)
    assert_abs_close((4.668 - 3.307) / 3.0, +0.454, abs_tol=2e-3)
    assert_abs_close((4.588 - 5.841) / 3.0, -0.418, abs_tol=2e-3)

    # FIRST >35,000 K 4c DCB Van Vleck peak in [Sr XXII], 99.6% polarizability saturation, C6, hardness
    hc_kb = CD.h_planck * CD.c_light * 100.0 / CD.k_b
    t_vv_4c = 115399.16 * hc_kb / 4.7385
    assert t_vv_4c > 35000.0
    assert_abs_close(t_vv_4c, 35039.3, abs_tol=2.0)
    assert_abs_close(114320.0 * hc_kb / 4.7385, 34711.6, abs_tol=2.0)
    assert_abs_close(9731.0 * hc_kb / 4.7385, 2954.7, abs_tol=0.5)

    d_sr1_ha = 21698.482 * CM_TO_EV / HA
    assert_abs_close(1.92 / (d_sr1_ha**2), 196.43, abs_tol=0.05)
    assert_abs_close(0.75 * d_sr1_ha * 197.2**2, 2883.5, abs_tol=1.0)
    assert_abs_close((NIST["Sr_I1"].value - NIST["Sr_EA"].value) / 2.0, 2.8214, abs_tol=0.001)

    # Closed-shell Sr2+ and neutral Sr Langevin diamagnetism
    chi_sr2p = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * 26.6872 * (A0**2)
    chi_sr0 = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * 76.0818 * (A0**2)
    assert_abs_close(chi_sr2p / (4.0 * math.pi) * 1e12, -21.14, abs_tol=0.01)
    assert_abs_close(chi_sr0 / (4.0 * math.pi) * 1e12, -60.26, abs_tol=0.02)


def test_dimers_fcc_metal_ns_crossover_bec_bounds_and_87sr_clock_redshift() -> None:
    """Sr2/Sr2+ 5s overlaps, rotors, FCC Sr with FIRST Group-2 ns crossover, BEC & clock bounds."""
    _, _, ha88, _ = _sr88()
    r_sr2 = 4.672e-10 / A0
    r_sr2p = 4.194e-10 / A0
    assert_abs_close(r_sr2, 8.8288, abs_tol=5e-4)
    assert_abs_close(_overlap5s(1.1605 * r_sr2), 0.2627, abs_tol=5e-4)
    assert_abs_close(_overlap5s(1.1605 * r_sr2p), 0.3407, abs_tol=5e-4)

    m88 = 87.905612257 * CD.u_amu
    m87 = 86.908877497 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m88 / 2.0) * (4.672e-10) ** 2), 0.01757, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m87 / 2.0) * (4.672e-10) ** 2), 0.01777, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m88 / 2.0) * (4.194e-10) ** 2), 0.02180, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m88 * m16o / (m88 + m16o)) * (1.920e-10) ** 2), 0.33792, abs_tol=5e-5)

    # Zero-parameter z=2 FCC metallic strontium & FIRST Group-2 ns empty-core crossover
    i12 = NIST["Sr_I1"].value + NIST["Sr_I2"].value
    rows = {
        1.7221: (3.275, 5.588, +4.184, 21.82, 4.67),
        2.0715: (3.790, 6.466, +1.720, 12.61, 3.49),
        2.9598: (5.100, 8.701, -2.507, 4.09, 1.93),
        3.3437: (5.664, 9.664, -3.777, 2.74, 1.56),
    }
    for rc, (rs_p, a_p, ecoh_p, b_p, ef_p) in rows.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 2, MADELUNG_FCC), 2.0, 6.5)
        energy = empty_core(rs, rc, 2, MADELUNG_FCC)
        ecoh = -i12 - 2.0 * energy * ha88
        lattice = (32.0 * math.pi / 3.0) ** (1.0 / 3.0) * rs * A0 * 1e10
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 2, MADELUNG_FCC))
        fermi = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha88
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(lattice, a_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.002)
        assert_abs_close(modulus, b_p, abs_tol=0.02)
        assert_abs_close(fermi, ef_p, abs_tol=0.01)

    # Critical unbinding core radius r_c^crit = 2.3774 a0 lies strictly BELOW r_c^(4s) = 2.9598 a0
    def ecoh_of_rc(rc: float) -> float:
        rs = brent(lambda r: empty_core_prime(r, rc, 2, MADELUNG_FCC), 2.0, 6.5)
        return -i12 - 2.0 * empty_core(rs, rc, 2, MADELUNG_FCC) * ha88

    rc_crit = brent(ecoh_of_rc, 1.7, 3.0)
    assert 1.7221 < rc_crit < 2.9598
    assert_abs_close(rc_crit, 2.3774, abs_tol=0.002)

    # Observed FCC Sr Fermi sea
    a_m = 6.085e-10
    n_e = 8.0 / a_m**3
    rho = (4.0 / a_m**3) * 87.62 * CD.u_amu
    rs_obs = (3.0 / (4.0 * math.pi * n_e)) ** (1.0 / 3.0) / A0
    ef_obs = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs_obs**2 * HA
    assert_abs_close(n_e, 3.551e28, abs_tol=0.005e28)
    assert_abs_close(rho, 2583.0, abs_tol=1.0)
    assert_abs_close(rs_obs, 3.567, abs_tol=0.002)
    assert_abs_close(ef_obs, 3.939, abs_tol=0.002)

    # 84Sr and 88Sr BEC CPTP collapse-gravity DST bounds from calc/bec.py
    cg84 = collapse_gravity_bec_bounds(83.913419118, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg88 = collapse_gravity_bec_bounds(87.905612257, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg84["gamma_decoh_single_s_inv"], 1.7673e-7, abs_tol=5e-10)
    assert_abs_close(cg84["gamma_decoh_noon_s_inv"], 0.17673, abs_tol=5e-4)
    assert_abs_close(cg88["gamma_decoh_single_s_inv"], 1.8514e-7, abs_tol=5e-10)
    assert_abs_close(cg88["gamma_decoh_noon_s_inv"], 0.18514, abs_tol=5e-4)

    # 87Sr 698 nm optical-lattice clock 1 mm signed-time gravitational redshift
    d_omega_mm = 9.80665 * 1e-3 / (CD.c_light**2)
    assert_abs_close(d_omega_mm, 1.0911e-19, abs_tol=5e-22)
    assert_abs_close(429.228004229873e12 * d_omega_mm * 1e6, 46.83, abs_tol=0.05)


@pytest.mark.parametrize("rc", [1.7221, 2.0715])
def test_metal_minimum_is_bound(rc: float) -> None:
    i12 = NIST["Sr_I1"].value + NIST["Sr_I2"].value
    rs = brent(lambda radius: empty_core_prime(radius, rc, 2, MADELUNG_FCC), 2.0, 6.5)
    ecoh = -i12 - 2.0 * empty_core(rs, rc, 2, MADELUNG_FCC) * _sr88()[2]
    assert ecoh > 0
