"""Closed-form and numerical checks for papers/atoms/dst-037rubidium.tex.

Recomputes the scale bounds (prime odd Z=37=6^2+1, Z^2=1369, FIRST Z^3>50,000
at 50653, bare 85Rb M/m_e=154747.88 and 87Rb M/m_e=158388.90, 1.43022 pm Bohr
radius, Dirac 1s_1/2 binding 18978.5068 eV, FIRST >14 keV hard X-ray Lyman-alpha
doublet [14.30058/14.21165 keV, 0.08670/0.08724 nm], 88.9302 eV [717270 cm^-1]
2p splitting, FIRST >40 keV ell_C 1s shift [40232.4 eV, 216.00%; 2s-2p 3352.7 eV],
nonperturbative Temple--Weinstein floors [1186.854 eV at ell_C, 23.6466 eV at
r_cl], relativistic ceiling 4/(37 alpha) = 14.8147, and -1.784688 MeV
Herbst--Salpeter floor), 37-charge prime spherical polyhedra (fivefold magic
D_5h global minimizer with double re-crossings against C_6v and C_9v, C_18v
+38.84% non-bipyramid breach, and 105-pair triple-shell j=1,2,3 D_35h breach
with -29.04% curvature softening), Hylleraas Rb XXXVI rational witnesses
(-1346.030729 Ha, FIRST >18 keV nonrelativistic I36 = 18001.051 eV, +5.188 eV
2^3P < 2^1S crossing, >13.5 keV w/i/f X-rays), n=3 and n=4 cationic 3:2:1:0
Pauli ladders, six shell cliffs, correlation-driven Rb- 2x2 {5s^2,5p^2} CI,
2p/3p/4p fine structure including Rb IV extreme intermediate coupling
(R_obs=9.107, R_IC=8.288), 85/87Rb quintuple-shell hyperfine clock splittings
and six-stage cationic 4p^n quadrupole sign law, dual six-stage cationic 3p^n
and 4p^n Pauli--Stark sign laws, FIRST >30,000 K Van Vleck peak (30397 K in
[Rb XXI]), 19.1x polarizability explosion and London C6 (4451.6 Ha a0^6),
exact S_5s overlap polynomial, Rb2/Rb2+/RbH/RbF/RbCl rotors and harpoon
crossings, zero-parameter z=1 Ashcroft empty-core BCC metallic re-opening
(including first Group-1 np unbinding crossover at r_c^crit = 3.3010 a0), and
100% bosonic 87Rb BEC CPTP collapse-gravity and spinor dual-lattice bounds.
NIST ionization energies are read from data/.
"""

from __future__ import annotations

import math

import pytest

from calc.bec import A_RB87_U, collapse_gravity_bec_bounds, spinor_step_infidelity_ferro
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
MADELUNG_BCC = 1.79185851
CM_TO_EV = CD.h_planck * CD.c_light * 100.0 / CD.e_charge
EPS0 = 1.0 / (CD.mu_0 * CD.c_light**2)


def _rb85() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for dominant bare ``⁸⁵Rb`` (72.17%)."""
    binding = sum(NIST[f"Rb_I{stage}"].value for stage in range(1, 38))
    return bare_nucleus(CD, 84.911789736, 37, binding)


def _rb87() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for neutron-magic bare ``⁸⁷Rb`` (27.83%)."""
    binding = sum(NIST[f"Rb_I{stage}"].value for stage in range(1, 38))
    return bare_nucleus(CD, 86.909180529, 37, binding)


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


def _d5h_37() -> list[float]:
    """Global D_5h fivefold magic Thomson minimizer (1 + 7x5 + 1 = 37)."""
    h1, h2, h3 = 0.8217755, 0.5348308, 0.2875616
    pts = (
        [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
        + _ring(h1, 5, 0.0)
        + _ring(-h1, 5, 0.0)
        + _ring(h2, 5, math.pi / 5.0)
        + _ring(-h2, 5, math.pi / 5.0)
        + _ring(h3, 5, 0.0)
        + _ring(-h3, 5, 0.0)
        + _ring(0.0, 5, math.pi / 5.0)
    )
    assert len(pts) == 37
    return pair_lengths(pts)


def _c6v_37() -> list[float]:
    hs = (0.7978069, 0.4446299, 0.1452289, -0.1979343, -0.4988239, -0.8539047)
    pts = [(0.0, 0.0, 1.0)]
    for idx, h in enumerate(hs):
        pts += _ring(h, 6, (math.pi / 6.0) if (idx % 2 == 1) else 0.0)
    assert len(pts) == 37
    return pair_lengths(pts)


def _c9v_37() -> list[float]:
    hs = (0.7154825, 0.2207316, -0.2745295, -0.7654008)
    pts = [(0.0, 0.0, 1.0)]
    for idx, h in enumerate(hs):
        pts += _ring(h, 9, (math.pi / 9.0) if (idx % 2 == 1) else 0.0)
    assert len(pts) == 37
    return pair_lengths(pts)


def _c12v_37() -> list[float]:
    hs = (0.6188903, -0.0260322, -0.6666918)
    pts = [(0.0, 0.0, 1.0)]
    for idx, h in enumerate(hs):
        pts += _ring(h, 12, (math.pi / 12.0) if (idx % 2 == 1) else 0.0)
    assert len(pts) == 37
    return pair_lengths(pts)


def _c18v_37() -> list[float]:
    pts = [(0.0, 0.0, 1.0)] + _ring(0.4277113, 18, 0.0) + _ring(-0.4718916, 18, math.pi / 18.0)
    assert len(pts) == 37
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


def test_rb37_mass_scale_bounds_first_40kev_ellc_and_14kev_lyman() -> None:
    """Bare 85/87Rb masses, Z^3>50,000, >40 keV ell_C shift, >14 keV Lyman-alpha, TW, and HS."""
    ratio85, eta85, ha85, ry85 = _rb85()
    ratio87, eta87, ha87, ry87 = _rb87()
    assert 37**3 == 50653 > 50000
    assert_abs_close(ratio85, 154747.88, abs_tol=0.05)
    assert_abs_close(ratio87, 158388.90, abs_tol=0.05)
    assert_abs_close(eta85, 0.9999935379, abs_tol=5e-11)
    assert_abs_close(ha85, 27.211210, abs_tol=5e-7)
    assert_abs_close(ry85, 13.605605, abs_tol=5e-7)
    assert_abs_close(ha87, 27.211214, abs_tol=5e-7)
    assert_abs_close((A0 * 1e12 / eta85) / 37.0, 1.430218, abs_tol=5e-6)

    b1s_nr = (37**2) * ry85
    assert_abs_close(b1s_nr, 18626.0735, abs_tol=5e-4)
    assert_abs_close(4.0 / (37.0 * CD.alpha), 14.8147, abs_tol=5e-5)

    # First >40 keV ell_C 1s shift (216.00% breakdown) & 3352.7 eV 2s-2p shift
    d1_c, sp_c = hydrogenic_shifts(ry85, eta85, 37, CD.alpha)
    assert d1_c > 40000.0
    assert_abs_close(d1_c, 40232.4, abs_tol=0.2)
    assert_abs_close(d1_c / b1s_nr, 2.1600, abs_tol=5e-5)
    assert_abs_close(sp_c, 3352.7, abs_tol=0.1)

    d1_r, sp_r = hydrogenic_shifts(ry85, eta85, 37, CD.alpha**2)
    assert_abs_close(d1_r, 293.59, abs_tol=0.01)
    assert_abs_close(sp_r, 24.4658, abs_tol=5e-4)

    d1_q, sp_q = hydrogenic_shifts(ry85, eta85, 37, CD.lambda_q)
    assert_abs_close(d1_q, 1.438e-19, abs_tol=0.002e-19)
    assert_abs_close(sp_q, 1.199e-20, abs_tol=0.002e-20)

    # Nonperturbative Temple--Weinstein comparison floors strictly exceed Dirac--NIST residual
    pw_c, lb_c = comparison_lower(b1s_nr, 37, eta85, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 37, eta85, CD.alpha**2)
    assert pw_c < 0.75
    assert_abs_close(pw_c, 0.174595, abs_tol=5e-6)
    assert_abs_close(lb_c, 1186.854, abs_tol=0.01)
    assert_abs_close(pw_r, 1.2741e-3, abs_tol=5e-7)
    assert_abs_close(lb_r, 23.6466, abs_tol=0.001)

    # Dirac 1s_1/2 and FIRST >14 keV hard X-ray Lyman-alpha doublet
    b1 = dirac_binding(CD, 37, eta85, 1, 0.5)
    b2s = dirac_binding(CD, 37, eta85, 2, 0.5)
    b2p = dirac_binding(CD, 37, eta85, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert_abs_close(b1, 18978.5068, abs_tol=0.002)
    res_dirac = b1 - NIST["Rb_I37"].value
    assert_abs_close(res_dirac, 13.5068, abs_tol=0.002)
    assert lb_r > res_dirac and lb_c > res_dirac
    assert_abs_close(b2s - b2p, 88.9302, abs_tol=0.001)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 717270.2, abs_tol=1.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 14000.0 and ly2 > 14000.0
    assert_abs_close(ly1 / 1000.0, 14.30058, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 14.21165, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.08670, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.08724, abs_tol=5e-5)

    # Normal reduced-mass isotope shift in Ly-alpha1 (87Rb - 85Rb)
    ly1_87 = dirac_binding(CD, 37, eta87, 1, 0.5) - dirac_binding(CD, 37, eta87, 2, 1.5)
    assert_abs_close((ly1_87 - ly1) * 1000.0, 2.1243, abs_tol=0.002)

    # Multi-electron Herbst--Salpeter floor (-1.784688 MeV)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - (math.pi * 37.0 * CD.alpha / 2.0) ** 2))
    assert_abs_close(hs_1, -48234.81, abs_tol=0.05)
    assert_abs_close(37 * hs_1 / 1e6, -1.784688, abs_tol=5e-6)


def test_thirty_seven_charge_polyhedra_d5h_magic_recrossings_and_105pair_d35h_breach() -> None:
    """Prime-37 D_5h magic recovery, double re-crossings, C_18v +38.84%, and 105-pair D_35h breach."""
    d5h_len = _d5h_37()
    c6v_len = _c6v_37()
    c9v_len = _c9v_37()
    c12v_len = _c12v_37()
    c18v_len = _c18v_37()
    d35_grp = bipyramid_chords(35)
    assert sum(mult for mult, _ in d35_grp) == 666
    assert_abs_close(coulomb_lengths(d5h_len), 560.61888773, abs_tol=2e-6)

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "D5h": (d5h_len, 15.15186, 1.09878, 0.61186, -181.40750, 44.861),
        "C6v": (c6v_len, 15.16455, 1.09895, 0.57193, -181.40671, 44.824),
        "C9v": (c9v_len, 15.24126, 1.09937, 0.48396, -181.40848, 44.654),
        "C12v": (c12v_len, 15.46839, 1.09911, 0.42405, -181.41374, 44.118),
        "C18v": (c18v_len, 16.43207, 1.09019, 0.33381, -181.49702, 42.025),
    }
    for name, (lengths, c_exp, x_exp, d_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 666
        root, energy, curv, short = breathing_lengths(lengths, 37, left=0.85, right=1.30)
        assert_abs_close(coulomb_lengths(lengths) / 37.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.005)
        if name == "C18v":
            assert_abs_close((r_null - short) / r_null, 0.3884, abs_tol=3e-4)
            assert_abs_close(channel_omega(1.0, short), -0.286706, abs_tol=5e-6)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -4.6145e-3, abs_tol=5e-7)

    # Double energy re-crossings of magic D_5h against C_6v and C_9v
    f_d5 = lambda x: energy_lengths(x, d5h_len, 37)
    f_c6 = lambda x: energy_lengths(x, c6v_len, 37)
    f_c9 = lambda x: energy_lengths(x, c9v_len, 37)
    f_c12 = lambda x: energy_lengths(x, c12v_len, 37)
    f_c18 = lambda x: energy_lengths(x, c18v_len, 37)
    f_d35 = lambda x: energy_groups(x, d35_grp, 37)

    assert_abs_close(brent(lambda x: f_d5(x) - f_c6(x), 1.10, 1.40), 1.19238, abs_tol=2e-4)
    assert_abs_close(brent(lambda x: f_d5(x) - f_c6(x), 2.50, 3.50), 3.01058, abs_tol=2e-4)
    assert_abs_close(brent(lambda x: f_d5(x) - f_c9(x), 1.02, 1.20), 1.05323, abs_tol=2e-4)
    assert_abs_close(brent(lambda x: f_d5(x) - f_c9(x), 2.20, 3.10), 2.69797, abs_tol=2e-4)
    assert_abs_close(brent(lambda x: f_d5(x) - f_c12(x), 2.10, 2.70), 2.42997, abs_tol=2e-4)
    assert_abs_close(brent(lambda x: f_d5(x) - f_c18(x), 1.65, 2.10), 1.88878, abs_tol=2e-4)
    assert_abs_close(brent(lambda x: f_d5(x) - f_d35(x), 1.35, 1.75), 1.54080, abs_tol=2e-4)

    # Pentatriacontagonal bipyramid D_35h: 105-pair triple-shell (j=1,2,3) breach & -29.04% softening
    root_35, e_35, curv_35, short_35 = breathing_groups(d35_grp, 37, left=0.80, right=1.30)
    assert_abs_close(coulomb_groups(d35_grp) / 37.0, 20.74696, abs_tol=5e-5)
    assert_abs_close(root_35, 0.98260, abs_tol=5e-5)
    assert_abs_close(short_35, 0.176159, abs_tol=5e-5)
    assert_abs_close(e_35, -182.96370, abs_tol=5e-5)
    assert_abs_close(curv_35, 31.835, abs_tol=0.005)
    assert_abs_close((44.861 - curv_35) / 44.861, 0.2904, abs_tol=5e-4)

    d1_35 = 2.0 * math.sin(1.0 * math.pi / 35.0) * root_35
    d2_35 = 2.0 * math.sin(2.0 * math.pi / 35.0) * root_35
    d3_35 = 2.0 * math.sin(3.0 * math.pi / 35.0) * root_35
    d4_35 = 2.0 * math.sin(4.0 * math.pi / 35.0) * root_35
    assert d1_35 < r_null and d2_35 < r_null and d3_35 < r_null < d4_35  # 105 pairs inside!
    assert_abs_close(channel_omega(1.0, d1_35), -0.640990, abs_tol=5e-6)
    assert_abs_close(float(kappa(channel_beta(1.0, d1_35))), -2.3218e-2, abs_tol=5e-6)
    assert_abs_close(d2_35, 0.350900, abs_tol=5e-6)
    assert_abs_close(channel_omega(1.0, d2_35), -0.257385, abs_tol=5e-6)
    assert_abs_close(d3_35, 0.522815, abs_tol=5e-6)
    assert_abs_close((r_null - d3_35) / r_null, 0.0421, abs_tol=3e-4)
    assert_abs_close(channel_omega(1.0, d3_35), -0.024530, abs_tol=5e-6)
    assert channel_omega(1.0, d4_35) > 0.0


def test_hylleraas_witnesses_first_18kev_nr_and_135kev_xray_triplet() -> None:
    """Rb XXXVI rational Hylleraas witnesses (-1346.030729 Ha), >18 keV I36^nr, and >13.5 keV w/i/f."""
    ratio85, eta85, _, _ = _rb85()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -587.0 / 8.0)
    e3 = scaled(8271963.0 / 8000000.0, 8201199.0 / 8000000.0, -604366079.0 / 8000000.0)
    e6 = scaled(19143171.0 / 16000000.0, 18077573.0 / 16000000.0, -1365005761.0 / 16000000.0)
    assert_abs_close(e1, -1345.972656, abs_tol=5e-7)
    assert_abs_close(e3, -1346.028443, abs_tol=5e-7)
    assert_abs_close(e6, -1346.030729, abs_tol=5e-7)
    i36_inf = (-1369.0 / 2.0 - e6) * HA
    assert i36_inf > 18000.0
    assert_abs_close(i36_inf, 18001.168, abs_tol=0.002)
    mp_mev = (1.0 / ratio85) * 4.7434 * HA * 1000.0
    assert_abs_close(mp_mev, 0.8341, abs_tol=0.0005)
    assert_abs_close(i36_inf * eta85 - mp_mev / 1000.0, 18001.051, abs_tol=0.002)

    crossing_ev = (-847.14757 - (-847.33821)) * HA
    assert_abs_close(crossing_ev, 5.188, abs_tol=0.002)
    for excited, e_kev_exp, lam_exp in (
        (-846.15624, 13.6023, 0.0911),
        (-847.33821, 13.5701, 0.0914),
        (-848.71368, 13.5327, 0.0916),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 13500.0 and hc / e_ev < 0.092
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=2e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_secular_cliffs_rb_minus_ic_hyperfine_stark_van_vleck_and_dispersion() -> None:
    """Pauli ladders, 6 cliffs, Rb- 2x2 CI, Rb IV IC, quintuple-shell 85/87Rb HFS, Stark, Van Vleck."""
    _, _, ha85, _ = _rb85()
    # n=3 and n=4 cationic 3:2:1:0 Pauli ladders & 0:0:1 reopening
    assert_abs_close((-91.51149 - secular_lower(-91.51149, -86.84167, 0.60011)) * ha85, 3.4056, abs_tol=0.001)
    assert_abs_close((-132.51554 - secular_lower(-132.51554, -127.75739, 0.40007)) * ha85, 2.2489, abs_tol=0.001)
    assert_abs_close((-171.63755 - secular_lower(-171.63755, -166.79107, 0.20004)) * ha85, 1.1137, abs_tol=0.001)
    assert_abs_close((-242.96364 - secular_lower(-242.96364, -237.94048, 0.60011)) * ha85, 3.1770, abs_tol=0.001)

    assert_abs_close((-10.13802 - secular_lower(-10.13802, -8.64778, 0.06662)) * ha85, 1.1820, abs_tol=0.001)
    assert_abs_close((-13.68708 - secular_lower(-13.68708, -12.23875, 0.04441)) * ha85, 0.8174, abs_tol=0.001)
    assert_abs_close((-16.68047 - secular_lower(-16.68047, -15.27404, 0.02221)) * ha85, 0.4249, abs_tol=0.001)
    assert_abs_close((-20.59788 - secular_lower(-20.59788, -19.27527, 0.06662)) * ha85, 1.3220, abs_tol=0.001)

    # Rb- minimal 2x2 {5s^2, 5p^2} CI binding
    e_rbm = secular_lower(-0.134527, -0.039287, 0.001976)
    assert e_rbm < -0.137095
    assert_abs_close(e_rbm, -0.152050, abs_tol=5e-6)
    assert_abs_close((-0.137095 - e_rbm) * ha85, 0.4069, abs_tol=5e-4)
    w_p = (math.sqrt(0.001976) / (e_rbm - (-0.039287))) ** 2
    assert_abs_close(w_p / (1.0 + w_p), 0.1345, abs_tol=5e-4)

    # Six shell and subshell cliffs
    assert_abs_close(NIST["Rb_I36"].value / NIST["Rb_I35"].value, 4.2016, abs_tol=0.001)
    assert_abs_close(NIST["Rb_I28"].value / NIST["Rb_I27"].value, 2.4203, abs_tol=0.001)
    assert_abs_close(NIST["Rb_I20"].value / NIST["Rb_I19"].value, 1.2139, abs_tol=0.001)
    assert_abs_close(NIST["Rb_I10"].value / NIST["Rb_I9"].value, 1.8398, abs_tol=0.001)
    assert_abs_close(NIST["Rb_I8"].value / NIST["Rb_I7"].value, 1.3458, abs_tol=0.001)
    assert_abs_close(NIST["Rb_I2"].value / NIST["Rb_I1"].value, 6.5331, abs_tol=0.001)

    # Extreme 2x2 intermediate coupling in Rb IV (4p^4 ^3P_{2,1,0}: R_obs = 9.107)
    z_rb4 = 4751.65
    e_1d = 1.973 / CM_TO_EV
    e_1s = 3.610 / CM_TO_EV
    e_j2 = secular_lower(-0.5 * z_rb4, e_1d, 0.5 * z_rb4**2)
    e_j1 = +0.5 * z_rb4
    e_j0 = secular_lower(+1.0 * z_rb4, e_1s, 2.0 * z_rb4**2)
    assert_abs_close(e_j1 - e_j2, 5349.4, abs_tol=2.0)
    assert_abs_close(e_j0 - e_j1, 645.4, abs_tol=2.0)
    assert (e_j1 - e_j2) / (e_j0 - e_j1) > 8.2

    # Rb III (4p^5) 1.355 um M1 lifetime & [Rb XXI] sub-0.06 ms lifetime
    assert_abs_close(1.0 / (1.7982e-11 * 7380.4**3), 0.1383, abs_tol=0.001)
    assert_abs_close(1e3 / (1.7982e-11 * 100110.0**3), 0.0554, abs_tol=0.0005)

    # 85Rb and 87Rb nuclear hyperfine prefactors & quintuple-shell clock doublets
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_c85 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (1.353824 * mu_n / 2.5) / (A0**3) / 1e6
    pref_c87 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (2.751824 * mu_n / 1.5) / (A0**3) / 1e6
    pref_q85 = (CD.e_charge**2 / (4.0 * math.pi * EPS0 * CD.h_planck)) * (0.276e-28) / (A0**3) / 1e6
    pref_q87 = (CD.e_charge**2 / (4.0 * math.pi * EPS0 * CD.h_planck)) * (0.135e-28) / (A0**3) / 1e6
    assert_abs_close(pref_c85, 432.850, abs_tol=0.02)
    assert_abs_close(pref_c87, 1466.375, abs_tol=0.05)
    assert_abs_close(pref_q85, 64.850, abs_tol=0.02)
    assert_abs_close(pref_q87, 31.720, abs_tol=0.02)

    # Rb8+ (4s) >2.4 kT contact field & neutral Rb I quintuple-shell UHF clock splittings
    assert_abs_close((2.0 * CD.mu_0 / 3.0) * mu_b * 47.0991 / (A0**3), 2469.42, abs_tol=0.1)
    assert_abs_close(3.0 * pref_c85 * 1.56970, 2038.34, abs_tol=0.1)
    assert_abs_close(2.0 * pref_c87 * 1.56970, 4603.54, abs_tol=0.2)
    assert_abs_close((2.0 * pref_c87) / (3.0 * pref_c85), 2.25848, abs_tol=5e-5)

    # Dual six-stage cationic 3p^n & 4p^n Pauli--Stark sign laws (+, -, 0, +, -, 0)
    assert_abs_close((0.1463 - 0.0847) / 3.0, +0.0205, abs_tol=2e-4)
    assert_abs_close((0.0959 - 0.1570) / 3.0, -0.0204, abs_tol=2e-4)
    assert_abs_close((0.1133 - 0.0615) / 3.0, +0.0173, abs_tol=2e-4)
    assert_abs_close((0.0767 - 0.1243) / 3.0, -0.0159, abs_tol=2e-4)
    assert_abs_close((4.831 - 3.045) / 3.0, +0.595, abs_tol=2e-3)
    assert_abs_close((3.896 - 5.783) / 3.0, -0.629, abs_tol=2e-3)
    assert_abs_close((6.122 - 4.444) / 3.0, +0.559, abs_tol=2e-3)
    assert_abs_close((6.452 - 7.954) / 3.0, -0.501, abs_tol=2e-3)

    # FIRST >30,000 K Van Vleck peak in [Rb XXI], 5s->5p polarizability saturation, London C6, hardness
    hc_kb = CD.h_planck * CD.c_light * 100.0 / CD.k_b
    t_vv_21 = 100110.0 * hc_kb / 4.7385
    assert t_vv_21 > 30000.0
    assert_abs_close(t_vv_21, 30397.0, abs_tol=2.0)
    assert_abs_close(7380.4 * hc_kb / 4.7385, 2241.0, abs_tol=0.5)

    d_bar_ha = ((1.0 / 3.0) * 12578.950 + (2.0 / 3.0) * 12816.545) * CM_TO_EV / HA
    alpha_5p = 0.34231 / (12578.950 * CM_TO_EV / HA) ** 2 + 0.69577 / (12816.545 * CM_TO_EV / HA) ** 2
    assert_abs_close(alpha_5p, 308.24, abs_tol=0.05)
    assert_abs_close(0.75 * d_bar_ha * 319.8**2, 4451.6, abs_tol=1.0)
    assert_abs_close((NIST["Rb_I1"].value - NIST["Rb_EA"].value) / 2.0, 1.8456, abs_tol=0.001)

    # Closed-shell Rb+ Langevin diamagnetism
    chi_rbp = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * 31.93300 * (A0**2)
    assert_abs_close(chi_rbp / (4.0 * math.pi) * 1e12, -25.29, abs_tol=0.01)


def test_dimers_bcc_metal_reopening_np_crossover_and_87rb_bec_bounds() -> None:
    """Rb2/Rb2+ 5s overlaps, rotors, harpoon crossings, BCC Rb re-opening, np crossover, and 87Rb BEC."""
    _, _, ha85, _ = _rb85()
    r_rb2 = 4.2099e-10 / A0
    r_rb2p = 4.83e-10 / A0
    assert_abs_close(r_rb2, 7.9556, abs_tol=5e-4)
    assert_abs_close(_overlap5s(0.9551 * r_rb2), 0.4714, abs_tol=5e-4)
    assert_abs_close(_overlap5s(0.9551 * r_rb2p), 0.3789, abs_tol=5e-4)

    m85 = 84.911789736 * CD.u_amu
    m87 = 86.909180529 * CD.u_amu
    m1h = 1.007825032 * CD.u_amu
    m19f = 18.998403162 * CD.u_amu
    m35cl = 34.968852682 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m85 / 2.0) * (4.2099e-10) ** 2), 0.02240, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m87 / 2.0) * (4.2099e-10) ** 2), 0.02189, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m85 / 2.0) * (4.83e-10) ** 2), 0.01702, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m85 * m1h / (m85 + m1h)) * (2.367e-10) ** 2), 3.02092, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m85 * m19f / (m85 + m19f)) * (2.2703e-10) ** 2), 0.21067, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m85 * m35cl / (m85 + m35cl)) * (2.7867e-10) ** 2), 0.08764, abs_tol=5e-5)

    # Zero-parameter z=1 BCC metallic rubidium re-opening & first Group-1 np empty-core crossover
    rows = {
        1.8836: (4.241, 4.558, +1.935, 5.71, 2.79),
        2.5388: (5.349, 5.749, +0.852, 2.41, 1.75),
        3.1982: (6.462, 6.945, +0.097, 1.18, 1.20),
        3.7165: (7.333, 7.881, -0.350, 0.73, 0.93),
    }
    for rc, (rs_p, a_p, ecoh_p, b_p, ef_p) in rows.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 1, MADELUNG_BCC), 2.5, 9.5)
        energy = empty_core(rs, rc, 1, MADELUNG_BCC)
        ecoh = -NIST["Rb_I1"].value - energy * ha85
        lattice = (8.0 * math.pi / 3.0) ** (1.0 / 3.0) * rs * A0 * 1e10
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 1, MADELUNG_BCC))
        fermi = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha85
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(lattice, a_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.002)
        assert_abs_close(modulus, b_p, abs_tol=0.02)
        assert_abs_close(fermi, ef_p, abs_tol=0.01)

    # Critical unbinding core radius r_c^crit = 3.3010 a0 lies strictly between r_c^(4s) and r_c^(4p)
    def ecoh_of_rc(rc: float) -> float:
        rs = brent(lambda r: empty_core_prime(r, rc, 1, MADELUNG_BCC), 2.5, 9.5)
        return -NIST["Rb_I1"].value - empty_core(rs, rc, 1, MADELUNG_BCC) * ha85

    rc_crit = brent(ecoh_of_rc, 2.5, 4.0)
    assert 3.1982 < rc_crit < 3.7165
    assert_abs_close(rc_crit, 3.3010, abs_tol=0.002)

    # Observed 5 K BCC Rb Fermi sea
    a_m = 5.585e-10
    n_e = 2.0 / a_m**3
    rho = n_e * 85.4678 * CD.u_amu
    rs_obs = a_m * (3.0 / (8.0 * math.pi)) ** (1.0 / 3.0) / A0
    ef_obs = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs_obs**2 * HA
    assert_abs_close(n_e, 1.148e28, abs_tol=0.003e28)
    assert_abs_close(rho, 1629.3, abs_tol=0.5)
    assert_abs_close(rs_obs, 5.197, abs_tol=0.002)
    assert_abs_close(ef_obs, 1.856, abs_tol=0.002)

    # 100% bosonic 87Rb BEC DST bounds from calc/bec.py
    cg1 = collapse_gravity_bec_bounds(A_RB87_U, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg1["gamma_decoh_single_s_inv"], 1.8304e-7, abs_tol=5e-10)
    assert_abs_close(cg1["gamma_decoh_noon_s_inv"], 0.18304, abs_tol=5e-4)
    assert_abs_close(spinor_step_infidelity_ferro(1.0, 1e6, 1e19), 1.9739e-31, abs_tol=5e-34)
    assert_abs_close(spinor_step_infidelity_ferro(2.0, 1e6, 1e19), 3.9478e-31, abs_tol=5e-34)


@pytest.mark.parametrize("rc", [1.8836, 2.5388, 3.1982])
def test_metal_minimum_is_bound(rc: float) -> None:
    rs = brent(lambda radius: empty_core_prime(radius, rc, 1, MADELUNG_BCC), 2.5, 9.5)
    ecoh = -NIST["Rb_I1"].value - empty_core(rs, rc, 1, MADELUNG_BCC) * _rb85()[2]
    assert ecoh > 0
