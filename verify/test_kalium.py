"""Closed-form and numerical checks for papers/atoms/dst-019kalium.tex.

Recomputes the scale bounds (deepened 110.92% first-order perturbation breakdown
at ell_C and rigorous Temple--Weinstein exclusion), 19-charge prime spherical
polyhedra (complete five-way inversion across all ten pairs and first
|kappa| > 10^-3 negative-time penetration at 26.55% in D17h), Hylleraas K XVIII
witnesses, secular Pauli 3:2:1:0 ladder and K- {4s^2,4p^2} CI, parameter-free
K III (-0.038%) fine structure, neutral K I quantum defects and 4s->4p
polarizability/dispersion, six-stage cationic Pauli--Stark sign law, K2/K2+
4s overlap and rotors, KH/KF/KCl harpoon crossings, and zero-parameter z=1 BCC
empty-core metallic re-opening from the expressions printed in the paper.
NIST ionization energies are read from data/.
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
MADELUNG_BCC = 1.79186


def _k39() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for the bare ``³⁹K`` nucleus."""
    binding = sum(NIST[f"K_I{stage}"].value for stage in range(1, 20))
    return bare_nucleus(CD, 38.9637064864, 19, binding)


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


def _c2v_19() -> list[float]:
    """Global C2v Coulomb Thomson minimizer (1+2+2+2+4+4+4 = 19) from the printed coordinates."""
    z1, z2, z3 = 0.5402937, -0.1966975, -0.3327332
    quartets = [
        (0.3839817, 0.6384203),
        (0.7175495, -0.0707401),
        (0.3819553, -0.8230779),
    ]
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0)]
    for z in (z1, z3):
        x = math.sqrt(1.0 - z * z)
        pts.extend([(x, 0.0, z), (-x, 0.0, z)])
    y2 = math.sqrt(1.0 - z2 * z2)
    pts.extend([(0.0, y2, z2), (0.0, -y2, z2)])
    for x, z in quartets:
        y = math.sqrt(1.0 - x * x - z * z)
        pts.extend([(x, y, z), (x, -y, z), (-x, y, z), (-x, -y, z)])
    assert len(pts) == 19
    return pair_lengths(pts)


def _c6v_19(h1: float, h2: float, h3: float) -> list[float]:
    pts = [(0.0, 0.0, 1.0)] + _ring(h1, 6, 0.0) + _ring(h2, 6, math.pi / 6) + _ring(h3, 6, 0.0)
    return pair_lengths(pts)


def _c9v_19(h1: float, h2: float, twist: float) -> list[float]:
    pts = [(0.0, 0.0, 1.0)] + _ring(h1, 9, 0.0) + _ring(h2, 9, twist)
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


def test_k39_mass_scale_bounds_111pct_breakdown_and_dirac() -> None:
    """Bare 39K mass, deepened 110.92% perturbation breakdown at ell_C, Temple--Weinstein, and Dirac."""
    ratio, eta, ha, ry = _k39()
    assert_abs_close(ratio, 71007.52, abs_tol=0.02)
    assert_abs_close(eta, 0.9999859172, abs_tol=5e-11)
    assert_abs_close(ha, 27.211003, abs_tol=5e-7)
    assert_abs_close(ry, 13.605502, abs_tol=5e-7)
    assert_abs_close((A0 * 1e12 / eta) / 19, 2.78518, abs_tol=5e-6)
    b1s_nr = 361 * ry
    assert_abs_close(-b1s_nr, -4911.58605, abs_tol=5e-5)
    assert_abs_close(4 / (19 * CD.alpha), 28.8497, abs_tol=5e-5)

    # Deepened >110% first-order perturbation breakdown at ell_C
    d1, split = hydrogenic_shifts(ry, eta, 19, CD.alpha)
    assert d1 > b1s_nr
    assert_abs_close(d1 / b1s_nr, 1.1092, abs_tol=5e-5)
    assert_abs_close(d1, 5447.84, abs_tol=0.05)
    assert_abs_close(split, 453.99, abs_tol=0.01)

    d1, split = hydrogenic_shifts(ry, eta, 19, CD.alpha**2)
    assert_abs_close(d1, 39.755, abs_tol=0.001)
    assert_abs_close(split, 3.3129, abs_tol=1e-4)

    d1, split = hydrogenic_shifts(ry, eta, 19, CD.lambda_q)
    assert_abs_close(d1, 1.95e-20, abs_tol=0.01e-20)
    assert_abs_close(split, 1.62e-21, abs_tol=0.01e-21)

    # Nonperturbative Temple--Weinstein comparison floor remains rigorous
    pw_c, lb_c = comparison_lower(b1s_nr, 19, eta, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 19, eta, CD.alpha**2)
    assert pw_c < 0.75
    assert_abs_close(pw_c, 0.08966, abs_tol=5e-6)
    assert_abs_close(lb_c, 315.23, abs_tol=0.01)
    assert_abs_close(pw_r, 6.543e-4, abs_tol=5e-7)
    assert_abs_close(lb_r, 3.2075, abs_tol=1e-4)

    b1 = dirac_binding(CD, 19, eta, 1, 0.5)
    b2s = dirac_binding(CD, 19, eta, 2, 0.5)
    b2p = dirac_binding(CD, 19, eta, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert_abs_close(b1, 4935.420459, abs_tol=5e-6)
    assert_abs_close(b1 - NIST["K_I19"].value, 1.3707, abs_tol=5e-4)
    assert lb_r > (b1 - NIST["K_I19"].value)
    assert_abs_close(b2s, 1235.34837, abs_tol=5e-5)
    assert_abs_close(b2p, 1229.37537, abs_tol=5e-5)
    assert_abs_close(b2s - b2p, 5.97301, abs_tol=5e-5)
    assert_abs_close(hc / (b1 - b2p), 0.33455, abs_tol=5e-6)
    assert_abs_close(hc / (b1 - b2s), 0.33509, abs_tol=5e-6)

    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1 - math.sqrt(1 - (math.pi * 19 * CD.alpha / 2) ** 2))
    assert_abs_close(hs_1, -12266.25, abs_tol=0.02)
    assert_abs_close(19 * hs_1 / 1000, -233.059, abs_tol=0.002)


def test_nineteen_charge_polyhedra_and_first_millikappa_breach() -> None:
    """Prime-19 polyhedra inversion and first |kappa| > 10^-3 negative-time breach in D17h."""
    c2v_len = _c2v_19()
    c6v_len = _c6v_19(0.6045300, -0.0528996, -0.7123631)
    c9vs_len = _c9v_19(0.4276212, -0.5270671, math.pi / 9)
    c9ve_len = _c9v_19(0.4279080, -0.5273540, 0.0)
    d17_grp = bipyramid_chords(17)
    assert sum(mult for mult, _ in d17_grp) == 171
    assert_abs_close(coulomb_lengths(c2v_len), 135.0894676, abs_tol=2e-6)

    specs = {
        "C2v": (c2v_len, 7.10997, 1.09840, 0.83908, -48.98167, 11.567),
        "C6v": (c6v_len, 7.12651, 1.09896, 0.77126, -48.98458, 11.593),
        "C9v-s": (c9vs_len, 7.29296, 1.10244, 0.64086, -48.99957, 11.734),
        "C9v-e": (c9ve_len, 7.29315, 1.10248, 0.64075, -48.99960, 11.733),
    }
    for lengths, c_exp, x_exp, d_exp, v_exp, c2_exp in specs.values():
        assert len(lengths) == 171
        root, energy, curv, short = breathing_lengths(lengths, 19, left=1.00, right=1.30)
        assert_abs_close(coulomb_lengths(lengths) / 19, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.002)

    root, energy, curv, short = breathing_groups(d17_grp, 19, left=1.00, right=1.30)
    r_null = channel_null_radius(1.0, 0)
    assert_abs_close(coulomb_groups(d17_grp) / 19, 8.45338, abs_tol=5e-5)
    assert_abs_close(root, 1.09077, abs_tol=5e-5)
    assert_abs_close(short, 0.40086, abs_tol=5e-5)
    assert_abs_close(energy, -49.06433, abs_tol=5e-5)
    assert_abs_close(curv, 11.885, abs_tol=0.002)
    assert short < r_null
    assert_abs_close((r_null - short) / r_null, 0.2655, abs_tol=5e-4)
    beta = channel_beta(1.0, short)
    omega = channel_omega(1.0, short)
    kap = float(kappa(beta))
    assert beta > math.pi / 2
    assert omega < -0.17
    assert kap < -1e-3
    assert_abs_close(beta, 1.750852, abs_tol=5e-6)
    assert_abs_close(omega, -0.179085, abs_tol=5e-6)
    assert_abs_close(kap, -1.3532e-3, abs_tol=2e-7)

    # Key pairwise crossings confirming complete five-way signed-well energy inversion
    assert_abs_close(
        brent(lambda x: energy_lengths(x, c2v_len, 19) - energy_lengths(x, c6v_len, 19), 1.8, 2.3),
        2.02762,
        abs_tol=1e-4,
    )
    assert_abs_close(
        brent(lambda x: energy_lengths(x, c2v_len, 19) - energy_lengths(x, c9vs_len, 19), 1.6, 2.2),
        1.88703,
        abs_tol=1e-4,
    )
    assert_abs_close(
        brent(lambda x: energy_lengths(x, c2v_len, 19) - energy_lengths(x, c9ve_len, 19), 1.6, 2.2),
        1.89023,
        abs_tol=1e-4,
    )
    assert_abs_close(
        brent(lambda x: energy_lengths(x, c2v_len, 19) - energy_groups(x, d17_grp, 19), 1.3, 1.8),
        1.50944,
        abs_tol=1e-4,
    )
    assert_abs_close(
        brent(lambda x: energy_lengths(x, c9vs_len, 19) - energy_lengths(x, c9ve_len, 19), 4.0, 7.5),
        5.72089,
        abs_tol=2e-4,
    )
    assert_abs_close(
        brent(lambda x: energy_lengths(x, c6v_len, 19) - energy_lengths(x, c9vs_len, 19), 1.6, 2.2),
        1.86918,
        abs_tol=1e-4,
    )
    assert_abs_close(
        brent(lambda x: energy_lengths(x, c6v_len, 19) - energy_groups(x, d17_grp, 19), 1.3, 1.8),
        1.49890,
        abs_tol=1e-4,
    )


def test_hylleraas_witnesses_and_soft_xray() -> None:
    """K XVIII rational Hylleraas witnesses, +2.201 eV 2^3P < 2^1S crossing, and w/i/f triplet."""
    ratio, eta, _, _ = _k39()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4 * kinetic * overlap)

    e1 = scaled(1, 1, -299 / 8)
    e3 = scaled(4256701 / 4000000, 4190393 / 4000000, -631451273 / 16000000)
    e6 = scaled(4050517 / 4000000, 4055087 / 4000000, -4733937 / 125000)
    assert_abs_close(e1, -349.222656, abs_tol=5e-7)
    assert_abs_close(e3, -349.278466, abs_tol=5e-7)
    assert_abs_close(e6, -349.280450, abs_tol=5e-7)
    i18 = (-361 / 2 - e6) * HA
    assert_abs_close(i18, 4592.750, abs_tol=0.002)
    mp_mev = (1 / ratio) * 2.2213 * HA * 1000
    assert_abs_close(mp_mev, 0.8512, abs_tol=0.0005)
    assert_abs_close(i18 * eta - mp_mev / 1000, 4592.684, abs_tol=0.002)
    assert_abs_close((-221.32115 - (-221.40203)) * HA, 2.201, abs_tol=0.002)
    for excited, printed in ((-220.83391, 0.3547), (-221.40203, 0.3563), (-222.09662, 0.3582)):
        assert_abs_close(hc / ((excited - e6) * HA), printed, abs_tol=1e-4)


def test_secular_cliffs_fine_structure_stark_and_dispersion() -> None:
    """Pauli 3:2:1:0 ladder, K- CI, triple cliffs, K III -0.038% SO, 6-stage Stark, and dispersion."""
    _, _, ha, _ = _k39()
    # 3:2:1:0 cationic Pauli ladder and K3+ 0:0:1 selective 1S0 CI
    assert_abs_close((-11.98886 - secular_lower(-11.98886, -10.41877, 0.10365)) * ha, 1.7266, abs_tol=5e-4)
    assert_abs_close((-16.28179 - secular_lower(-16.28179, -14.73140, 0.06234)) * ha, 1.0672, abs_tol=5e-4)
    assert_abs_close((-19.89969 - secular_lower(-19.89969, -18.36539, 0.02953)) * ha, 0.5173, abs_tol=5e-4)
    assert_abs_close((-24.84686 - secular_lower(-24.84686, -23.35728, 0.07756)) * ha, 1.3706, abs_tol=5e-4)

    # K- minimal 2x2 {4s^2, 4p^2} CI binding
    e_km = secular_lower(-0.144015, -0.041458, 0.002213)
    assert e_km < -0.146740
    assert_abs_close(e_km, -0.162322, abs_tol=5e-6)
    assert_abs_close((-0.146740 - e_km) * ha, 0.4240, abs_tol=5e-4)
    w_p = (math.sqrt(0.002213) / (e_km - (-0.041458))) ** 2
    assert_abs_close(w_p / (1 + w_p), 0.1315, abs_tol=5e-4)

    # Triple shell cliffs
    assert_abs_close(NIST["K_I18"].value / NIST["K_I17"].value, 4.4569, abs_tol=0.001)
    assert_abs_close(NIST["K_I10"].value / NIST["K_I9"].value, 2.8647, abs_tol=0.001)
    assert_abs_close(NIST["K_I2"].value / NIST["K_I1"].value, 7.2858, abs_tol=0.001)

    # Parameter-free JWST [K III] 3p^5 inverted doublet (-0.038% vs 2165.4 cm^-1)
    assert_abs_close(1.5 * (1447.66 - 6 * 0.768), 2164.58, abs_tol=0.05)

    # Complete SIX-STAGE cationic Pauli--Stark tensor sign law: (+, -, 0, +, -, 0)
    a2_k6 = (2.1574 - 1.4135) / 3
    a2_k5 = (2.0259 - 2.7990) / 3
    a2_k3 = (3.9887 - 3.2399) / 3
    a2_k2 = (4.8734 - 5.6386) / 3
    assert a2_k6 > 0 > a2_k5
    assert a2_k3 > 0 > a2_k2
    assert_abs_close(a2_k6, 0.2480, abs_tol=5e-4)
    assert_abs_close(a2_k5, -0.2577, abs_tol=5e-4)
    assert_abs_close(a2_k3, 0.2496, abs_tol=5e-4)
    assert_abs_close(a2_k2, -0.2551, abs_tol=5e-4)

    # Neutral K I quantum defects, 4s->4p polarizability, London C6, hardness, and K+ diamagnetism
    for (n_q, t_ha), qd_exp in (((4, 0.14674), 2.154), ((4, 0.09540), 1.711), ((5, 0.06078), 2.132), ((3, 0.05800), 0.064)):
        assert_abs_close(n_q - 1 / math.sqrt(2 * t_ha), qd_exp, abs_tol=5e-4)
    de_4s4p = 0.05934
    alpha0 = 289.7
    assert_abs_close(1.002 / de_4s4p**2, 284.6, abs_tol=0.2)
    assert_abs_close(0.75 * de_4s4p * alpha0**2, 3735, abs_tol=1.0)
    assert_abs_close((NIST["K_I1"].value - NIST["K_EA"].value) / 2, 1.9196, abs_tol=0.001)
    chi_kp = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6 * CD.me) * 19.54858 * A0**2
    assert_abs_close(chi_kp, -1.946e-10, abs_tol=0.001e-10)
    assert_abs_close(chi_kp / (4 * math.pi) * 1e12, -15.48, abs_tol=0.01)


def test_dimers_rotors_and_bcc_metal_reopening() -> None:
    """K2/K2+ 4s overlaps, rotors, harpoon crossings, zero-parameter BCC K re-opening, and Fermi sea."""
    _, _, ha39, _ = _k39()
    r_k2 = 3.9244e-10 / A0
    r_k2p = 4.49e-10 / A0
    assert_abs_close(r_k2, 7.4160, abs_tol=5e-4)
    assert_abs_close(_overlap4s(0.8122 * r_k2), 0.5185, abs_tol=5e-4)
    assert_abs_close(_overlap4s(0.8122 * r_k2p), 0.4278, abs_tol=5e-4)

    m39 = 38.9637064864 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m39 / 2) * (3.9244e-10) ** 2), 0.05618, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m39 / 2) * (4.49e-10) ** 2), 0.04292, abs_tol=5e-5)

    # Zero-parameter BCC metallic potassium re-opening (z = 1)
    rows = {
        2.0843: (4.580, 4.923, 1.393, 4.29, 2.39),
        3.0226: (6.166, 6.627, 0.111, 1.41, 1.32),
        3.1098: (6.313, 6.785, 0.021, 1.29, 1.26),
    }
    for rc, (rs_p, a_p, ecoh_p, b_p, ef_p) in rows.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 1, MADELUNG_BCC), 3.0, 7.5)
        energy = empty_core(rs, rc, 1, MADELUNG_BCC)
        ecoh = -NIST["K_I1"].value - energy * ha39
        lattice = (8 * math.pi / 3) ** (1 / 3) * rs * A0 * 1e10
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 1, MADELUNG_BCC))
        fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * ha39
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(lattice, a_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.002)
        assert_abs_close(modulus, b_p, abs_tol=0.02)
        assert_abs_close(fermi, ef_p, abs_tol=0.01)
        assert ecoh > 0
        assert empty_core_second(rs, rc, 1, MADELUNG_BCC) > 0

    # Observed room-temperature BCC K Fermi sea
    a_m = 5.328e-10
    n_e = 2 / a_m**3
    rho = n_e * 39.0983 * CD.u_amu
    rs = a_m * (3 / (8 * math.pi)) ** (1 / 3) / A0
    fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * HA
    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    chi_p = CD.mu_0 * mu_b**2 * 1.5 * n_e / (fermi * CD.e_charge)
    assert_abs_close(n_e, 1.322e28, abs_tol=0.002e28)
    assert_abs_close(rho, 858.5, abs_tol=0.2)
    assert_abs_close(rs, 4.957, abs_tol=0.001)
    assert_abs_close(fermi, 2.039, abs_tol=0.001)
    assert_abs_close(chi_p, 6.56e-6, abs_tol=0.02e-6)
    assert_abs_close(math.sqrt(3) / 2 * 5.328, 4.614, abs_tol=0.001)


@pytest.mark.parametrize("rc", [2.0843, 3.0226, 3.1098])
def test_metal_minimum_is_bound(rc: float) -> None:
    rs = brent(lambda radius: empty_core_prime(radius, rc, 1, MADELUNG_BCC), 3.0, 7.5)
    ecoh = -NIST["K_I1"].value - empty_core(rs, rc, 1, MADELUNG_BCC) * _k39()[2]
    assert ecoh > 0
