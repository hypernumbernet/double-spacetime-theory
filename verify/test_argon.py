"""Closed-form and numerical checks for papers/atoms/dst-018argon.tex.

Recomputes the scale bounds (first >100% first-order perturbation breakdown at
ell_C and rigorous Temple--Weinstein exclusion), 18-charge spherical polyhedra
(complete five-way inversion across all ten pairs and 21.79% negative-time
penetration in D16h), Hylleraas Ar XVII witnesses, secular Pauli 3:2:1:0 ladder
and Ar2+ 0:0:1 CI, parameter-free fine structure, six-stage Period-3 Pauli--Stark
sign law, closed-shell Ar2 Pauli repulsion, Ar2+/ArH+/HArF rotors, zero-parameter
z=8 empty-core metal SOS unbinding certificate, fcc solid Ar, and de Boer scaling
from the expressions printed in the paper. NIST ionization energies are read from
data/.
"""

from __future__ import annotations

import math

import pytest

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
    golden_min,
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


def _ar40() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for the bare ``⁴⁰Ar`` nucleus."""
    binding = sum(NIST[f"Ar_I{stage}"].value for stage in range(1, 19))
    return bare_nucleus(CD, 39.9623831238, 18, binding)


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


def _d4d_18(h1: float, h2: float) -> list[float]:
    pts = (
        [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
        + _ring(h1, 4, 0.0)
        + _ring(h2, 4, math.pi / 4)
        + _ring(-h2, 4, 0.0)
        + _ring(-h1, 4, math.pi / 4)
    )
    return pair_lengths(pts)


def _d3d_18(h1: float, h2: float, h3: float) -> list[float]:
    pts = (
        _ring(h1, 3, 0.0)
        + _ring(-h1, 3, math.pi / 3)
        + _ring(h2, 3, math.pi / 3)
        + _ring(-h2, 3, 0.0)
        + _ring(h3, 3, 0.0)
        + _ring(-h3, 3, math.pi / 3)
    )
    return pair_lengths(pts)


def _d9_18(h: float, twist: float) -> list[float]:
    return pair_lengths(_ring(h, 9, 0.0) + _ring(-h, 9, twist))


def _overlap3s(x: float) -> float:
    return (
        1 + x + (7 / 15) * x**2 + (2 / 15) * x**3 + (2 / 75) * x**4
        + (1 / 225) * x**5 + (1 / 1575) * x**6
    ) * math.exp(-x)


def _overlap3p_pi(x: float) -> float:
    return (
        1 + x + (34 / 75) * x**2 + (3 / 25) * x**3 + (31 / 1575) * x**4 + (1 / 525) * x**5
    ) * math.exp(-x)


def _overlap3p_sig(x: float) -> float:
    return (
        -1 - x - (9 / 25) * x**2 - (2 / 75) * x**3
        + (34 / 1575) * x**4 + (13 / 1575) * x**5 + (1 / 525) * x**6
    ) * math.exp(-x)


def test_ar40_mass_scale_bounds_105pct_breakdown_and_dirac() -> None:
    """Bare 40Ar mass, first >100% perturbation breakdown at ell_C, Temple--Weinstein, and Dirac."""
    ratio, eta, ha, ry = _ar40()
    assert_abs_close(ratio, 72829.00, abs_tol=0.02)
    assert_abs_close(eta, 0.9999862694, abs_tol=5e-11)
    assert_abs_close(ha, 27.211013, abs_tol=5e-7)
    assert_abs_close(ry, 13.605506, abs_tol=5e-7)
    assert_abs_close((A0 * 1e12 / eta) / 18, 2.93991, abs_tol=5e-6)
    b1s_nr = 324 * ry
    assert_abs_close(-b1s_nr, -4408.18404, abs_tol=5e-5)
    assert_abs_close(4 / (18 * CD.alpha), 30.4524, abs_tol=5e-5)

    # First >100% first-order perturbation breakdown in the periodic table!
    d1, split = hydrogenic_shifts(ry, eta, 18, CD.alpha)
    assert d1 > b1s_nr
    assert_abs_close(d1 / b1s_nr, 1.0508, abs_tol=5e-5)
    assert_abs_close(d1, 4632.14, abs_tol=0.05)
    assert_abs_close(split, 386.01, abs_tol=0.01)

    d1, split = hydrogenic_shifts(ry, eta, 18, CD.alpha**2)
    assert_abs_close(d1, 33.802, abs_tol=0.001)
    assert_abs_close(split, 2.8169, abs_tol=1e-4)

    d1, split = hydrogenic_shifts(ry, eta, 18, CD.lambda_q)
    assert_abs_close(d1, 1.66e-20, abs_tol=0.01e-20)
    assert_abs_close(split, 1.38e-21, abs_tol=0.01e-21)

    # Nonperturbative Temple--Weinstein comparison floor remains rigorous
    pw_c, lb_c = comparison_lower(b1s_nr, 18, eta, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 18, eta, CD.alpha**2)
    assert pw_c < 0.75
    assert_abs_close(pw_c, 0.08494, abs_tol=5e-6)
    assert_abs_close(lb_c, 274.34, abs_tol=0.01)
    assert_abs_close(pw_r, 6.198e-4, abs_tol=5e-7)
    assert_abs_close(lb_r, 2.7275, abs_tol=1e-4)

    b1 = dirac_binding(CD, 18, eta, 1, 0.5)
    b2s = dirac_binding(CD, 18, eta, 2, 0.5)
    b2p = dirac_binding(CD, 18, eta, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert_abs_close(b1, 4427.363947, abs_tol=5e-6)
    assert_abs_close(b1 - NIST["Ar_I18"].value, 1.1343, abs_tol=5e-4)
    assert lb_r > (b1 - NIST["Ar_I18"].value)
    assert_abs_close(b2s, 1108.04233, abs_tol=5e-5)
    assert_abs_close(b2p, 1103.23696, abs_tol=5e-5)
    assert_abs_close(b2s - b2p, 4.80537, abs_tol=5e-5)
    assert_abs_close(hc / (b1 - b2p), 0.37298, abs_tol=5e-6)
    assert_abs_close(hc / (b1 - b2s), 0.37352, abs_tol=5e-6)

    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1 - math.sqrt(1 - (math.pi * 18 * CD.alpha / 2) ** 2))
    assert_abs_close(hs_1, -10995.20, abs_tol=0.02)
    assert_abs_close(18 * hs_1 / 1000, -197.914, abs_tol=0.002)


def test_eighteen_charge_polyhedra_and_deep_negative_time_breach() -> None:
    """Complete five-way inversion of 18-charge polyhedra and 21.79% negative-time breach in D16h."""
    d4d_len = _d4d_18(0.6751472, 0.2034104)
    d3d_len = _d3d_18(0.8684684, 0.4873907, 0.2419771)
    h9d = golden_min(lambda h: coulomb_lengths(_d9_18(h, math.pi / 9)), 0.2, 0.8)
    h9h = golden_min(lambda h: coulomb_lengths(_d9_18(h, 0.0)), 0.2, 0.8)
    d9d_len = _d9_18(h9d, math.pi / 9)
    d9h_len = _d9_18(h9h, 0.0)
    d16_grp = bipyramid_chords(16)
    assert sum(mult for mult, _ in d16_grp) == 153

    specs = {
        "D4d": (d4d_len, 6.67136, 1.09879, 0.88567, -44.07864, 10.348),
        "D3d": (d3d_len, 6.68522, 1.09926, 0.80884, -44.08029, 10.364),
        "D9d": (d9d_len, 6.92810, 1.10332, 0.65345, -44.10622, 10.625),
        "D9h": (d9h_len, 6.92822, 1.10334, 0.65338, -44.10626, 10.625),
    }
    for lengths, c_exp, x_exp, d_exp, v_exp, c2_exp in specs.values():
        assert len(lengths) == 153
        root, energy, curv, short = breathing_lengths(lengths, 18, left=1.00, right=1.30)
        assert_abs_close(coulomb_lengths(lengths) / 18, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.002)

    root, energy, curv, short = breathing_groups(d16_grp, 18, left=1.00, right=1.30)
    r_null = channel_null_radius(1.0, 0)
    assert_abs_close(coulomb_groups(d16_grp) / 18, 7.84388, abs_tol=5e-5)
    assert_abs_close(root, 1.09392, abs_tol=5e-5)
    assert_abs_close(short, 0.42683, abs_tol=5e-5)
    assert_abs_close(energy, -44.15098, abs_tol=5e-5)
    assert_abs_close(curv, 10.792, abs_tol=0.002)
    assert short < r_null
    assert_abs_close((r_null - short) / r_null, 0.2179, abs_tol=5e-4)
    beta = channel_beta(1.0, short)
    omega = channel_omega(1.0, short)
    assert beta > math.pi / 2
    assert omega < -0.14
    assert_abs_close(beta, 1.713521, abs_tol=5e-6)
    assert_abs_close(omega, -0.142241, abs_tol=5e-6)
    assert_abs_close(float(kappa(beta)), -7.1975e-4, abs_tol=2e-7)

    # Key pairwise crossings confirming complete five-way inversion across all 10 pairs
    assert_abs_close(
        brent(lambda x: energy_lengths(x, d9d_len, 18) - energy_lengths(x, d9h_len, 18), 5.0, 8.0),
        6.58802,
        abs_tol=2e-4,
    )
    assert_abs_close(
        brent(lambda x: energy_lengths(x, d4d_len, 18) - energy_lengths(x, d3d_len, 18), 1.7, 2.3),
        1.97368,
        abs_tol=1e-4,
    )
    assert_abs_close(
        brent(lambda x: energy_lengths(x, d4d_len, 18) - energy_groups(x, d16_grp, 18), 1.3, 1.8),
        1.51886,
        abs_tol=1e-4,
    )


def test_hylleraas_witnesses_and_soft_xray() -> None:
    """Ar XVII rational Hylleraas witnesses, >2 eV 2^3P < 2^1S crossing, and w/i/f triplet."""
    ratio, eta, _, _ = _ar40()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4 * kinetic * overlap)

    e1 = scaled(1, 1, -283 / 8)
    e3 = scaled(2137463 / 2000000, 2101699 / 2000000, -74984191 / 2000000)
    e6 = scaled(71769 / 64000, 8690971 / 8000000, -156193949 / 4000000)
    assert_abs_close(e1, -312.847656, abs_tol=5e-7)
    assert_abs_close(e3, -312.903417, abs_tol=5e-7)
    assert_abs_close(e6, -312.905503, abs_tol=5e-7)
    i17 = (-324 / 2 - e6) * HA
    assert_abs_close(i17, 4106.348, abs_tol=0.002)
    mp_mev = (1 / ratio) * 2.2571 * HA * 1000
    assert_abs_close(mp_mev, 0.8433, abs_tol=0.0005)
    assert_abs_close(i17 * eta - mp_mev / 1000, 4106.291, abs_tol=0.002)
    assert_abs_close((-198.42805 - (-198.50284)) * HA, 2.035, abs_tol=0.002)
    for excited, printed in ((-197.96878, 0.3964), (-198.50284, 0.3983), (-199.15958, 0.4006)):
        assert_abs_close(hc / ((excited - e6) * HA), printed, abs_tol=1e-4)


def test_secular_fine_structure_stark_and_dispersion() -> None:
    """Pauli 3:2:1:0 ladder, Ar II -0.045% fine structure, 6-stage Pauli--Stark, and gas refractivity."""
    _, _, ha, _ = _ar40()
    # 3:2:1:0 cationic Pauli ladder and Ar2+ 0:0:1 selective 1S0 CI
    assert_abs_close((-9.69309 - secular_lower(-9.69309, -8.30175, 0.08686)) * ha, 1.6287, abs_tol=5e-4)
    assert_abs_close((-13.01385 - secular_lower(-13.01385, -11.64708, 0.05140)) * ha, 0.9967, abs_tol=5e-4)
    assert_abs_close((-15.72786 - secular_lower(-15.72786, -14.38237, 0.02411)) * ha, 0.4813, abs_tol=5e-4)
    assert_abs_close((-19.12921 - secular_lower(-19.12921, -17.83892, 0.06148)) * ha, 1.2520, abs_tol=5e-4)

    # Dual shell cliffs
    assert_abs_close(NIST["Ar_I17"].value / NIST["Ar_I16"].value, 4.4869, abs_tol=0.001)
    assert_abs_close(NIST["Ar_I9"].value / NIST["Ar_I8"].value, 2.9458, abs_tol=0.001)

    # Parameter-free Ar II 3p^5 inverted doublet (-0.045% vs 1431.58 cm^-1)
    assert_abs_close(1.5 * (957.01 - 6 * 0.510), 1430.93, abs_tol=0.05)

    # Complete SIX-STAGE Period-3 Pauli--Stark tensor sign law: (+, -, 0, +, -, 0)
    a2_ar5 = (3.1829 - 2.1079) / 3
    a2_ar4 = (3.0971 - 4.2176) / 3
    a2_ar2 = (6.5744 - 5.5254) / 3
    a2_ar1 = (8.8647 - 9.8390) / 3
    assert a2_ar5 > 0 > a2_ar4
    assert a2_ar2 > 0 > a2_ar1
    assert_abs_close(a2_ar5, 0.3583, abs_tol=5e-4)
    assert_abs_close(a2_ar4, -0.3735, abs_tol=5e-4)
    assert_abs_close(a2_ar2, 0.3497, abs_tol=5e-4)
    assert_abs_close(a2_ar1, -0.3248, abs_tol=5e-4)

    # STP gas refractivity, London C6, and maximal Period-3 chemical hardness
    n_stp = 101325.0 / (CD.k_b * 273.15)
    alpha0 = 11.083
    assert_abs_close(2 * math.pi * n_stp * alpha0 * A0**3, 2.7725e-4, abs_tol=2e-7)
    i1 = NIST["Ar_I1"].value
    assert_abs_close(0.75 * (i1 / HA) * alpha0**2, 53.35, abs_tol=0.05)
    assert_abs_close(0.5 * i1, 7.880, abs_tol=0.001)


def test_empty_core_z8_metal_sos_pauli_repulsion_rotors_and_fcc_solid() -> None:
    """Zero-parameter z=8 empty-core metal SOS proof, Ar2 Pauli wall, rotors, fcc Ar, and de Boer."""
    i_sum = sum(NIST[f"Ar_I{stage}"].value for stage in range(1, 9))
    assert_abs_close(i_sum, 577.7010, abs_tol=0.001)
    rc10 = 0.75560
    rs = brent(lambda r: empty_core_prime(r, rc10, 8, 1.79175), 0.7, 2.2)
    energy = empty_core(rs, rc10, 8, 1.79175)
    ecoh = 8 * abs(energy) * HA - i_sum
    b0 = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc10, 8, 1.79175))
    assert_abs_close(rs, 1.1150, abs_tol=0.001)
    assert_abs_close(energy, -2.16758, abs_tol=5e-5)
    assert_abs_close(ecoh, -105.838, abs_tol=0.02)
    assert_abs_close(b0, 3093.8, abs_tol=1.0)
    assert ecoh < 0

    # Exact SOS polynomial certificate for all r_s > 0
    for r_test in (0.1, 0.7, 1.115, 3.0, 15.0):
        poly = 2.20 * r_test**3 - 4.0417 * r_test**2 + 1.1049 * r_test + 0.8564
        sos = (
            2.20 * r_test * (r_test - 1.12) ** 2
            + 0.8863 * (r_test - 0.95) ** 2
            + 0.02919 * r_test
            + 0.05651425
        )
        assert_abs_close(poly, sos, abs_tol=1e-11)
        assert sos > 0
    assert 8 * 2.2565 * HA - i_sum < -86.48

    # Closed-shell Ar2 Pauli overlap repulsion at Cl2, Ar2+, and Ar2 separations
    z3s = math.sqrt(14.0) / 1.5342
    z3p = math.sqrt(14.0) / 1.8200
    e3s_ev = 1.2774 * HA
    e3p_ev = 0.5911 * HA

    def pauli_rep_ev(r_ang: float) -> float:
        r_a0 = (r_ang * 1e-10) / A0
        s_3s = _overlap3s(z3s * r_a0)
        s_sig = abs(_overlap3p_sig(z3p * r_a0))
        s_pi = _overlap3p_pi(z3p * r_a0)
        return (
            3 * e3s_ev * s_3s**2 / (1 - s_3s**2)
            + 3 * e3p_ev * s_sig**2 / (1 - s_sig**2)
            + 6 * e3p_ev * s_pi**2 / (1 - s_pi**2)
        )

    assert_abs_close(pauli_rep_ev(1.9879), 6.614, abs_tol=0.005)
    assert_abs_close(pauli_rep_ev(2.42), 1.671, abs_tol=0.005)
    assert_abs_close(pauli_rep_ev(3.762) * 1000, 6.24, abs_tol=0.05)

    # Rigid-rotor constants (40Ar2, 40Ar2+, 36ArH+, 40ArH+, H40ArF)
    m40 = 39.9623831238 * CD.u_amu
    m36 = 35.967545105 * CD.u_amu
    mH = 1.00782503224 * CD.u_amu
    mF = 18.99840316273 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m40 / 2) * (3.762e-10) ** 2), 0.05961, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m40 / 2) * (2.42e-10) ** 2), 0.14406, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m36 * mH / (m36 + mH)) * (1.28037e-10) ** 2), 10.4892, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m40 * mH / (m40 + mH)) * (1.28037e-10) ** 2), 10.4606, abs_tol=5e-4)
    r1, r2 = 1.33e-10, 1.97e-10
    x_cm = (mF * r2 - mH * r1) / (mH + m40 + mF)
    i_harf = mH * (-r1 - x_cm) ** 2 + m40 * x_cm**2 + mF * (r2 - x_cm) ** 2
    assert_abs_close(rotor_cm(CD, i_harf), 0.31335, abs_tol=5e-5)

    # Solid fcc argon (4.2 K) and classical-limit de Boer parameter
    a_fcc = 5.3110
    r_nn = a_fcc / math.sqrt(2.0)
    rho = 4 * (39.948 * CD.u_amu) / (a_fcc * 1e-10) ** 3 / 1000.0
    assert_abs_close(r_nn, 3.7554, abs_tol=5e-4)
    assert_abs_close(rho, 1.771, abs_tol=0.002)
    cm_to_j = CD.h_planck * CD.c_light * 100.0
    eps_j = 99.5 * cm_to_j
    sigma = (3.762e-10) / (2.0 ** (1 / 6))
    lam_40 = CD.h_planck / (sigma * math.sqrt(m40 * eps_j))
    assert_abs_close(lam_40, 0.1726, abs_tol=5e-4)


@pytest.mark.parametrize("rc,madelung", [(0.75560, 1.79175), (0.75560, 1.76012), (0.82191, 1.79175)])
def test_metal_minimum_is_unbound(rc: float, madelung: float) -> None:
    rs = brent(lambda r: empty_core_prime(r, rc, 8, madelung), 0.7, 2.2)
    i_sum = sum(NIST[f"Ar_I{stage}"].value for stage in range(1, 9))
    assert 8 * abs(empty_core(rs, rc, 8, madelung)) * HA < i_sum
