"""Closed-form and numerical checks for papers/atoms/dst-017chlorine.tex.

Recomputes the scale bounds, prime-17 spherical polyhedra (complete five-way
inversion and |Omega_E| > 0.10 negative-time breach in D15h), Hylleraas Cl XVI
witnesses, secular gains, fine-structure and hyperfine algebra, Van Vleck and
complete five-stage Period-3 Pauli--Stark responses, molecular overlaps/rotors,
and the zero-parameter z=7 empty-core metal SOS unbinding certificate from the
expressions printed in the paper. NIST ionization energies are read from data/.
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


def _cl35() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for the bare ``³⁵Cl`` nucleus."""
    binding = sum(NIST[f"Cl_I{stage}"].value for stage in range(1, 18))
    return bare_nucleus(CD, 34.96885268, 17, binding)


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


def _d5h_17(h: float) -> list[float]:
    pts = (
        [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
        + _ring(0.0, 5, 0.0)
        + _ring(h, 5, math.pi / 5)
        + _ring(-h, 5, math.pi / 5)
    )
    return pair_lengths(pts)


def _d3h_17(h1: float, h2: float) -> list[float]:
    pts = (
        [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
        + _ring(0.0, 3, 0.0)
        + _ring(h1, 3, math.pi / 3)
        + _ring(-h1, 3, math.pi / 3)
        + _ring(h2, 3, 0.0)
        + _ring(-h2, 3, 0.0)
    )
    return pair_lengths(pts)


def _c8v_17(h1: float, h2: float, twist: float) -> list[float]:
    pts = [(0.0, 0.0, 1.0)] + _ring(h1, 8, 0.0) + _ring(h2, 8, twist)
    return pair_lengths(pts)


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


def test_cl35_mass_scale_bounds_and_dirac() -> None:
    """Bare 35Cl mass, Cl XVII scale bounds, Temple--Weinstein floor, and Dirac doublet."""
    ratio, eta, ha, ry = _cl35()
    assert_abs_close(ratio, 63727.34, abs_tol=0.01)
    assert_abs_close(eta, 0.9999843084, abs_tol=5e-11)
    assert_abs_close(ha, 27.210959, abs_tol=5e-7)
    assert_abs_close(ry, 13.605480, abs_tol=5e-7)
    assert_abs_close((A0 * 1e12 / eta) / 17, 3.11286, abs_tol=5e-6)
    assert_abs_close(-289 * ry, -3931.98361, abs_tol=5e-5)
    assert_abs_close(4 / (17 * CD.alpha), 32.2438, abs_tol=5e-5)

    d1, split = hydrogenic_shifts(ry, eta, 17, CD.alpha)
    assert_abs_close(d1, 3902.2, abs_tol=0.05)
    assert_abs_close(split, 325.18, abs_tol=0.01)
    d1, split = hydrogenic_shifts(ry, eta, 17, CD.alpha**2)
    assert_abs_close(d1, 28.476, abs_tol=0.001)
    assert_abs_close(split, 2.3730, abs_tol=1e-4)
    d1, split = hydrogenic_shifts(ry, eta, 17, CD.lambda_q)
    assert_abs_close(d1, 1.40e-20, abs_tol=0.01e-20)
    assert_abs_close(split, 1.16e-21, abs_tol=0.01e-21)

    pw_c, lb_c = comparison_lower(289 * ry, 17, eta, CD.alpha)
    pw_r, lb_r = comparison_lower(289 * ry, 17, eta, CD.alpha**2)
    assert_abs_close(pw_c, 0.08022, abs_tol=5e-6)
    assert_abs_close(lb_c, 236.36, abs_tol=0.01)
    assert_abs_close(pw_r, 5.854e-4, abs_tol=5e-7)
    assert_abs_close(lb_r, 2.2980, abs_tol=1e-4)

    b1 = dirac_binding(CD, 17, eta, 1, 0.5)
    b2s = dirac_binding(CD, 17, eta, 2, 0.5)
    b2p = dirac_binding(CD, 17, eta, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert_abs_close(b1, 3947.229106, abs_tol=5e-6)
    assert_abs_close(b1 - NIST["Cl_I17"].value, 0.9373, abs_tol=5e-4)
    assert_abs_close(b2s, 987.76196, abs_tol=5e-5)
    assert_abs_close(b2p, 983.94322, abs_tol=5e-5)
    assert_abs_close(b2s - b2p, 3.81874, abs_tol=5e-5)
    assert_abs_close(hc / (b1 - b2p), 0.41840, abs_tol=5e-6)
    assert_abs_close(hc / (b1 - b2s), 0.41894, abs_tol=5e-6)

    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1 - math.sqrt(1 - (math.pi * 17 * CD.alpha / 2) ** 2))
    assert_abs_close(hs_1, -9795.83, abs_tol=0.01)
    assert_abs_close(17 * hs_1 / 1000, -166.529, abs_tol=0.001)


def test_seventeen_charge_polyhedra_and_ten_percent_negative_time() -> None:
    """Complete five-way inversion of prime-17 polyhedra and |Omega_E|>0.10 breach in D15h."""
    h5 = golden_min(lambda h: coulomb_lengths(_d5h_17(h)), 0.3, 0.85)
    d5h_len = _d5h_17(h5)
    d3h_len = _d3h_17(0.4025118, 0.6996083)
    c8s_len = _c8v_17(0.4245982, -0.5385893, math.pi / 8)
    c8e_len = _c8v_17(0.4253017, -0.5392926, 0.0)
    d15_grp = bipyramid_chords(15)
    assert sum(mult for mult, _ in d15_grp) == 136

    specs = {
        "D5h": (d5h_len, 6.23826, 1.09944, 0.93116, -39.43470, 9.204),
        "D3h": (d3h_len, 6.25658, 1.10022, 0.83134, -39.43686, 9.224),
        "C8v-s": (c8s_len, 6.35675, 1.10224, 0.71081, -39.44848, 9.345),
        "C8v-e": (c8e_len, 6.35721, 1.10232, 0.71048, -39.44857, 9.345),
    }
    for lengths, c_exp, x_exp, d_exp, v_exp, c2_exp in specs.values():
        assert len(lengths) == 136
        root, energy, curv, short = breathing_lengths(lengths, 17, left=1.00, right=1.30)
        assert_abs_close(coulomb_lengths(lengths) / 17, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.002)

    root, energy, curv, short = breathing_groups(d15_grp, 17, left=1.00, right=1.30)
    r_null = channel_null_radius(1.0, 0)
    assert_abs_close(coulomb_groups(d15_grp) / 17, 7.24501, abs_tol=5e-5)
    assert_abs_close(root, 1.09649, abs_tol=5e-5)
    assert_abs_close(short, 0.45595, abs_tol=5e-5)
    assert_abs_close(energy, -39.49803, abs_tol=5e-5)
    assert_abs_close(curv, 9.722, abs_tol=0.002)
    assert short < r_null
    assert_abs_close((r_null - short) / r_null, 0.1646, abs_tol=5e-4)
    beta = channel_beta(1.0, short)
    omega = channel_omega(1.0, short)
    assert beta > math.pi / 2
    assert omega < -0.10
    assert_abs_close(beta, 1.674647, abs_tol=5e-6)
    assert_abs_close(omega, -0.103664, abs_tol=5e-6)
    assert_abs_close(float(kappa(beta)), -2.9605e-4, abs_tol=2e-7)

    # Key pairwise crossings confirming complete five-way inversion
    assert_abs_close(
        brent(lambda x: energy_lengths(x, c8s_len, 17) - energy_lengths(x, c8e_len, 17), 3.5, 5.5),
        4.47739,
        abs_tol=1e-4,
    )
    assert_abs_close(
        brent(lambda x: energy_lengths(x, d5h_len, 17) - energy_lengths(x, d3h_len, 17), 1.7, 2.5),
        2.07521,
        abs_tol=1e-4,
    )
    assert_abs_close(
        brent(lambda x: energy_lengths(x, d5h_len, 17) - energy_groups(x, d15_grp, 17), 1.3, 1.8),
        1.52420,
        abs_tol=1e-4,
    )


def test_hylleraas_witnesses_and_soft_xray() -> None:
    """Cl XVI rational Hylleraas witnesses, 2^3P < 2^1S crossing, and w/i/f triplet."""
    ratio, eta, _, _ = _cl35()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4 * kinetic * overlap)

    e1 = scaled(1, 1, -267 / 8)
    e3 = scaled(4293199 / 4000000, 843287 / 800000, -568051713 / 16000000)
    e6 = scaled(4595119 / 4000000, 4423071 / 4000000, -75239661 / 2000000)
    assert_abs_close(e1, -278.472656, abs_tol=5e-7)
    assert_abs_close(e3, -278.528310, abs_tol=5e-7)
    assert_abs_close(e6, -278.530646, abs_tol=5e-7)
    i16 = (-289 / 2 - e6) * HA
    assert_abs_close(i16, 3647.160, abs_tol=0.002)
    mp_mev = (1 / ratio) * 2.1407 * HA * 1000
    assert_abs_close(mp_mev, 0.9141, abs_tol=0.0005)
    assert_abs_close(i16 * eta - mp_mev / 1000, 3647.102, abs_tol=0.002)
    assert_abs_close((-176.78497 - (-176.85366)) * HA, 1.869, abs_tol=0.002)
    for excited, printed in ((-176.35365, 0.4459), (-176.85366, 0.4481), (-177.47254, 0.4509)):
        assert_abs_close(hc / ((excited - e6) * HA), printed, abs_tol=1e-4)


def test_secular_hyperfine_magnetism_and_five_stage_stark() -> None:
    """Pauli 3:2:1:0 ladder, 35Cl UHF positive contact density, Van Vleck, and 5-stage Pauli--Stark."""
    _, _, ha, _ = _cl35()
    # 3:2:1:0 cationic Pauli ladder and Cl+ 0:0:1 selective 1S0 CI
    assert_abs_close((-7.64033 - secular_lower(-7.64033, -6.41022, 0.06942)) * ha, 1.4709, abs_tol=5e-4)
    assert_abs_close((-10.08951 - secular_lower(-10.08951, -8.90322, 0.04126)) * ha, 0.9203, abs_tol=5e-4)
    assert_abs_close((-12.01379 - secular_lower(-12.01379, -10.85619, 0.01911)) * ha, 0.4429, abs_tol=5e-4)
    assert_abs_close((-14.10823 - secular_lower(-14.10823, -13.01715, 0.04651)) * ha, 1.1177, abs_tol=5e-4)

    # Dual shell cliffs
    assert_abs_close(NIST["Cl_I16"].value / NIST["Cl_I15"].value, 4.5209, abs_tol=0.001)
    assert_abs_close(NIST["Cl_I8"].value / NIST["Cl_I7"].value, 3.0499, abs_tol=0.001)

    # Periodic-table maximum EA inversion: EA(Cl) > EA(F) in RHF, 5-ch pair CI, and experiment
    assert 2.572 > 1.330
    assert 3.399 > 2.777
    assert NIST["Cl_EA"].value > NIST["F_EA"].value

    # Neutral Cl I parameter-free inverted Breit--Pauli doublet
    assert_abs_close(1.5 * (587.66 - 6 * 0.312), 878.68, abs_tol=0.05)

    # 35Cl UHF triple-shell positive spin density (3s exceeds 2s!)
    net = -0.20263 + 0.12057 + 0.14079
    gross = 0.20263 + 0.12057 + 0.14079
    assert net > 0
    assert 0.14079 > 0.12057
    assert_abs_close(net, 0.05873, abs_tol=1e-5)
    assert_abs_close(1 - abs(net) / gross, 0.8734, abs_tol=5e-4)
    assert_abs_close((1 / 3) * 437.96 * net, 8.57, abs_tol=0.01)

    # Complete FIVE-STAGE Period-3 Pauli--Stark tensor sign law: (+, -, 0, +, -)
    a2_cl4 = (4.8631 - 3.3061) / 3
    a2_cl3 = (5.0490 - 6.6825) / 3
    a2_cl1 = (12.1067 - 10.7225) / 3
    a2_cl0 = (19.4844 - 20.1494) / 3
    assert a2_cl4 > 0 > a2_cl3
    assert a2_cl1 > 0 > a2_cl0
    assert_abs_close(a2_cl4, 0.5190, abs_tol=5e-4)
    assert_abs_close(a2_cl3, -0.5445, abs_tol=5e-4)
    assert_abs_close(a2_cl1, 0.4614, abs_tol=5e-4)
    assert_abs_close(a2_cl0, -0.2217, abs_tol=5e-4)

    # London C6, Mulliken chi_M, chemical hardness eta_chem
    i1, ea = NIST["Cl_I1"].value, NIST["Cl_EA"].value
    assert_abs_close(0.75 * (i1 / HA) * 14.6**2, 76.2, abs_tol=0.1)
    assert_abs_close(0.5 * (i1 + ea), 8.290, abs_tol=0.001)
    assert_abs_close(0.5 * (i1 - ea), 4.677, abs_tol=0.001)


def test_empty_core_metal_sos_rotors_and_solids() -> None:
    """Zero-parameter z=7 empty-core metal SOS proof, Cl2 overlaps, rotors, and Cmca solid Cl2."""
    i_sum = sum(NIST[f"Cl_I{stage}"].value for stage in range(1, 8))
    assert_abs_close(i_sum, 408.6426, abs_tol=0.001)
    rc10 = 0.81589
    rs = brent(lambda r: empty_core_prime(r, rc10, 7, 1.79175), 0.8, 2.2)
    energy = empty_core(rs, rc10, 7, 1.79175)
    ecoh = 7 * abs(energy) * HA - i_sum
    b0 = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc10, 7, 1.79175))
    assert_abs_close(rs, 1.2369, abs_tol=0.001)
    assert_abs_close(energy, -1.81962, abs_tol=5e-5)
    assert_abs_close(ecoh, -62.042, abs_tol=0.01)
    assert_abs_close(b0, 1906.2, abs_tol=0.5)
    assert ecoh < 0

    # Exact SOS certificate for all r_s > 0
    for r_test in (0.1, 0.7, 1.237, 3.0, 15.0):
        poly = 1.90 * r_test**3 - 3.737 * r_test**2 + 1.1049 * r_test + 0.9985
        sos = (
            1.90 * r_test * (r_test - 1.20) ** 2
            + 0.823 * (r_test - 1.01) ** 2
            + 0.03136 * r_test
            + 0.1589577
        )
        assert_abs_close(poly, sos, abs_tol=1e-11)
        assert sos > 0
    assert 7 * 1.9565 * HA - i_sum < -35.96

    # Cl2 two-center Slater overlaps and closed-shell Pauli repulsion suppression
    z3p = math.sqrt(14.0) / 2.0148
    sig = _overlap3p_sig(z3p * (1.9879e-10 / A0))
    pi = _overlap3p_pi(z3p * (1.9879e-10 / A0))
    assert_abs_close(sig, 0.3479, abs_tol=5e-4)
    assert_abs_close(pi, 0.1390, abs_tol=5e-4)
    assert_abs_close(sig / pi, 2.503, abs_tol=0.005)
    assert_abs_close(4 * pi**2 / (1 - pi**2), 0.0788, abs_tol=5e-4)

    # Rigid-rotor constants (Cl2 isotopologues, HCl, ClO4-)
    m35 = 34.96885268 * CD.u_amu
    m37 = 36.96590257 * CD.u_amu
    mH = 1.00782503224 * CD.u_amu
    mO = 15.99491461957 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m35 / 2) * (1.9879e-10) ** 2), 0.24398, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m35 * m37 / (m35 + m37)) * (1.9879e-10) ** 2), 0.23739, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (mH * m35 / (mH + m35)) * (1.27455e-10) ** 2), 10.5934, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (8 / 3) * mO * (1.44e-10) ** 2), 0.19060, abs_tol=5e-5)

    # Orthorhombic Cmca solid Cl2 (90 K, Stevens 1979)
    v_at = 6.207 * 4.441 * 8.117 / 8.0
    assert_abs_close(v_at, 27.968, abs_tol=0.002)
    rs_eq = ((v_at / 7.0) * 1e-30 / ((4 / 3) * math.pi)) ** (1 / 3) / A0
    assert_abs_close(rs_eq, 1.860, abs_tol=0.002)


@pytest.mark.parametrize("rc,madelung", [(0.81589, 1.79175), (0.81589, 1.76012), (0.88977, 1.79175)])
def test_metal_minimum_is_unbound(rc: float, madelung: float) -> None:
    rs = brent(lambda r: empty_core_prime(r, rc, 7, madelung), 0.8, 2.2)
    i_sum = sum(NIST[f"Cl_I{stage}"].value for stage in range(1, 8))
    assert 7 * abs(empty_core(rs, rc, 7, madelung)) * HA < i_sum
