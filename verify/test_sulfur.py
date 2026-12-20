"""Closed-form and numerical checks for papers/atoms/dst-016sulfur.tex.

Recomputes the scale bounds, sixteen-charge spherical polyhedra (complete
five-way inversion and deep negative-time layer crossing in D14h), Hylleraas
S XV witnesses, secular gains, fine-structure and hyperfine algebra, Van Vleck
and Pauli--Stark responses, molecular overlaps/rotors, and the zero-parameter
z=6 empty-core metal SOS unbinding certificate from the expressions printed in
the paper. NIST ionization energies are read from data/.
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


def _s32() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for the bare ``³²S`` nucleus."""
    binding = sum(NIST[f"S_I{stage}"].value for stage in range(1, 17))
    return bare_nucleus(CD, 31.9720711744, 16, binding)


def _four_square_d4d(h1: float, h2: float) -> list[float]:
    def ring(height: float, angle: float) -> list[tuple[float, float, float]]:
        rho = math.sqrt(1.0 - height * height)
        return [
            (
                rho * math.cos(angle + k * math.pi / 2),
                rho * math.sin(angle + k * math.pi / 2),
                height,
            )
            for k in range(4)
        ]

    pts = (
        ring(h1, 0.0)
        + ring(h2, math.pi / 4)
        + ring(-h2, 0.0)
        + ring(-h1, math.pi / 4)
    )
    return pair_lengths(pts)


def _tetrahedral_16(x: float, y: float, z: float) -> list[float]:
    tet = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    pts = [(u / math.sqrt(3), v / math.sqrt(3), w / math.sqrt(3)) for u, v, w in tet]
    nrm = math.sqrt(x * x + y * y + z * z)
    x, y, z = x / nrm, y / nrm, z / nrm
    for px, py, pz in [(x, y, z), (y, z, x), (z, x, y)]:
        for sx, sy, sz in tet:
            pts.append((sx * px, sy * py, sz * pz))
    return pair_lengths(pts)


def _octagonal(height: float, twist: float) -> list[float]:
    rho = math.sqrt(1.0 - height * height)
    pts: list[tuple[float, float, float]] = []
    for k in range(8):
        angle = k * math.pi / 4
        pts.append((rho * math.cos(angle), rho * math.sin(angle), height))
        pts.append((rho * math.cos(twist + angle), rho * math.sin(twist + angle), -height))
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


def test_s32_mass_scale_bounds_and_dirac() -> None:
    """Bare 32S mass, S XVI scale bounds, Temple--Weinstein floor, and Dirac doublet."""
    ratio, eta, ha, ry = _s32()
    assert_abs_close(ratio, 58265.54, abs_tol=0.01)
    assert_abs_close(eta, 0.9999828375, abs_tol=5e-11)
    assert_abs_close(ha, 27.210919, abs_tol=5e-7)
    assert_abs_close(ry, 13.605460, abs_tol=5e-7)
    assert_abs_close((A0 * 1e12 / eta) / 16, 3.30741, abs_tol=5e-6)
    assert_abs_close(-256 * ry, -3482.99766, abs_tol=5e-5)
    assert_abs_close(4 / (16 * CD.alpha), 34.2590, abs_tol=5e-5)

    d1, split = hydrogenic_shifts(ry, eta, 16, CD.alpha)
    assert_abs_close(d1, 3253.3, abs_tol=0.05)
    assert_abs_close(split, 271.11, abs_tol=0.01)
    d1, split = hydrogenic_shifts(ry, eta, 16, CD.alpha**2)
    assert_abs_close(d1, 23.740, abs_tol=0.001)
    assert_abs_close(split, 1.9784, abs_tol=1e-4)
    d1, split = hydrogenic_shifts(ry, eta, 16, CD.lambda_q)
    assert_abs_close(d1, 1.16e-20, abs_tol=0.01e-20)
    assert_abs_close(split, 9.69e-22, abs_tol=0.01e-22)

    pw_c, lb_c = comparison_lower(256 * ry, 16, eta, CD.alpha)
    pw_r, lb_r = comparison_lower(256 * ry, 16, eta, CD.alpha**2)
    assert_abs_close(pw_c, 0.07550, abs_tol=5e-6)
    assert_abs_close(lb_c, 201.36, abs_tol=0.01)
    assert_abs_close(pw_r, 5.509e-4, abs_tol=5e-7)
    assert_abs_close(lb_r, 1.9160, abs_tol=1e-4)

    b1 = dirac_binding(CD, 16, eta, 1, 0.5)
    b2s = dirac_binding(CD, 16, eta, 2, 0.5)
    b2p = dirac_binding(CD, 16, eta, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert_abs_close(b1, 3494.949626, abs_tol=5e-6)
    assert_abs_close(b1 - NIST["S_I16"].value, 0.7616, abs_tol=5e-4)
    assert_abs_close(b2s, 874.48568, abs_tol=5e-5)
    assert_abs_close(b2p, 871.49258, abs_tol=5e-5)
    assert_abs_close(b2s - b2p, 2.99310, abs_tol=5e-5)
    assert_abs_close(hc / (b1 - b2p), 0.47260, abs_tol=5e-6)
    assert_abs_close(hc / (b1 - b2s), 0.47314, abs_tol=5e-6)

    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1 - math.sqrt(1 - (math.pi * 16 * CD.alpha / 2) ** 2))
    assert_abs_close(hs_1, -8667.61, abs_tol=0.01)
    assert_abs_close(16 * hs_1 / 1000, -138.682, abs_tol=0.001)


def test_sixteen_charge_polyhedra_and_deep_negative_time() -> None:
    """Complete five-way signed-well inversion and 10.43% negative-time crossing in D14h."""
    t_len = _tetrahedral_16(-0.3351223, 0.2434002, 0.9101919)
    d4d_len = _four_square_d4d(0.7846026, 0.1966531)
    h_d8d = golden_min(lambda h: coulomb_lengths(_octagonal(h, math.pi / 8)), 0.3, 0.7)
    h_d8h = golden_min(lambda h: coulomb_lengths(_octagonal(h, 0.0)), 0.3, 0.7)
    d8d_len = _octagonal(h_d8d, math.pi / 8)
    d8h_len = _octagonal(h_d8h, 0.0)
    d14_grp = bipyramid_chords(14)
    assert sum(mult for mult, _ in d14_grp) == 120

    specs = {
        "T": (t_len, 5.80698, 1.10025, 0.91142, -35.04907, 8.126),
        "D4d": (d4d_len, 5.80752, 1.10032, 0.93224, -35.04916, 8.127),
        "D8d": (d8d_len, 5.98386, 1.10324, 0.72703, -35.07065, 8.357),
        "D8h": (d8h_len, 5.98414, 1.10330, 0.72685, -35.07073, 8.358),
    }
    for lengths, c_exp, x_exp, d_exp, v_exp, c2_exp in specs.values():
        assert len(lengths) == 120
        root, energy, curv, short = breathing_lengths(lengths, 16, left=1.00, right=1.30)
        assert_abs_close(coulomb_lengths(lengths) / 16, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.002)

    root, energy, curv, short = breathing_groups(d14_grp, 16, left=1.00, right=1.30)
    r_null = channel_null_radius(1.0, 0)
    assert_abs_close(coulomb_groups(d14_grp) / 16, 6.65750, abs_tol=5e-5)
    assert_abs_close(root, 1.09849, abs_tol=5e-5)
    assert_abs_close(short, 0.48887, abs_tol=5e-5)
    assert_abs_close(energy, -35.10478, abs_tol=5e-5)
    assert_abs_close(curv, 8.677, abs_tol=0.002)
    assert short < r_null
    assert_abs_close((r_null - short) / r_null, 0.1043, abs_tol=5e-4)
    beta = channel_beta(1.0, short)
    assert beta > math.pi / 2
    assert_abs_close(beta, 1.634010, abs_tol=5e-6)
    assert_abs_close(channel_omega(1.0, short), -0.063172, abs_tol=5e-6)
    assert_abs_close(float(kappa(beta)), -7.128e-5, abs_tol=5e-8)

    # Key pairwise crossings confirming complete five-way inversion
    assert_abs_close(
        brent(lambda x: energy_lengths(x, t_len, 16) - energy_lengths(x, d4d_len, 16), 2.5, 3.5),
        2.92390,
        abs_tol=1e-4,
    )
    assert_abs_close(
        brent(lambda x: energy_lengths(x, d8d_len, 16) - energy_lengths(x, d8h_len, 16), 4.0, 7.0),
        5.18425,
        abs_tol=1e-4,
    )
    assert_abs_close(
        brent(lambda x: energy_lengths(x, t_len, 16) - energy_groups(x, d14_grp, 16), 1.3, 1.8),
        1.52726,
        abs_tol=1e-4,
    )


def test_hylleraas_witnesses_and_soft_xray() -> None:
    """S XV rational Hylleraas witnesses, 2^3P < 2^1S crossing, and w/i/f triplet."""
    ratio, eta, _, _ = _s32()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4 * kinetic * overlap)

    e1 = scaled(1, 1, -251 / 8)
    e3 = scaled(1081079 / 1000000, 1060597 / 1000000, -537596721 / 16000000)
    e6 = scaled(9294609 / 8000000, 8914767 / 8000000, -2856311 / 80000)
    assert_abs_close(e1, -246.097656, abs_tol=5e-7)
    assert_abs_close(e3, -246.153174, abs_tol=5e-7)
    assert_abs_close(e6, -246.155686, abs_tol=5e-7)
    i6 = (-128 - e6) * HA
    assert_abs_close(i6, 3215.180, abs_tol=0.002)
    mp_mev = (1 / ratio) * 1.8815 * HA * 1000
    assert_abs_close(mp_mev, 0.8787, abs_tol=0.0005)
    assert_abs_close(i6 * eta - mp_mev / 1000, 3215.124, abs_tol=0.002)
    assert_abs_close((-156.39190 - (-156.45449)) * HA, 1.703, abs_tol=0.002)
    for excited, printed in ((-155.98852, 0.5053), (-156.45449, 0.5079), (-157.03550, 0.5113)):
        assert_abs_close(hc / ((excited - e6) * HA), printed, abs_tol=1e-4)


def test_secular_hyperfine_magnetism_and_polarizability() -> None:
    """Pauli 3:2:1:0 closure, 0:0:1 selective 1S0 CI, 33S UHF flip, Van Vleck, and Pauli--Stark."""
    _, _, ha, _ = _s32()
    # 3:2:1:0 Pauli ladder and 0:0:1 selective 1S0 CI
    assert_abs_close((-5.80069 - secular_lower(-5.80069, -4.76058, 0.04802)) * ha, 1.2051, abs_tol=5e-4)
    assert_abs_close((-7.50629 - secular_lower(-7.50629, -6.50417, 0.03186)) * ha, 0.8393, abs_tol=5e-4)
    assert_abs_close((-8.75923 - secular_lower(-8.75923, -7.79210, 0.01442)) * ha, 0.3997, abs_tol=5e-4)
    assert_abs_close((-9.79995 - secular_lower(-9.79995, -8.90105, 0.03131)) * ha, 0.9137, abs_tol=5e-4)

    # Clif ratios
    assert_abs_close(NIST["S_I15"].value / NIST["S_I14"].value, 4.560, abs_tol=0.001)
    assert_abs_close(NIST["S_I7"].value / NIST["S_I6"].value, 3.191, abs_tol=0.001)

    # S- RHF binding + 3d^2 pair CI and inverted Breit--Pauli doublet
    assert_abs_close(0.9180 + (1.3715 - 0.8200), 1.4695, abs_tol=5e-4)
    assert_abs_close(1.5 * (325.14 - 6 * 0.166), 486.22, abs_tol=0.05)

    # 33S UHF triple-shell spin-density flip
    net = -0.31534 + 0.21867 + 0.15952
    gross = 0.31534 + 0.21867 + 0.15952
    assert net > 0
    assert_abs_close(net, 0.06285, abs_tol=1e-5)
    assert_abs_close(1 - abs(net) / gross, 0.9094, abs_tol=5e-4)
    assert_abs_close(0.25 * 343.08 * net, 5.390, abs_tol=0.01)

    # Complete four-stage Period-3 Pauli--Stark tensor sign law
    a2_s3 = (7.9919 - 5.6337) / 3
    a2_s2 = (9.1381 - 11.5823) / 3
    a2_s0 = (26.8066 - 25.8606) / 3
    assert a2_s3 > 0 > a2_s2
    assert a2_s0 > 0
    assert_abs_close(a2_s3, 0.7861, abs_tol=5e-4)
    assert_abs_close(a2_s2, -0.8147, abs_tol=5e-4)
    assert_abs_close(a2_s0, 0.3153, abs_tol=5e-4)

    # London C6, Mulliken chi_M, chemical hardness eta_chem
    i1, ea = NIST["S_I1"].value, NIST["S_EA"].value
    assert_abs_close(0.75 * (i1 / HA) * 19.4**2, 107.5, abs_tol=0.1)
    assert_abs_close(0.5 * (i1 + ea), 6.219, abs_tol=0.001)
    assert_abs_close(0.5 * (i1 - ea), 4.141, abs_tol=0.001)


def test_empty_core_metal_sos_rotors_and_solids() -> None:
    """Zero-parameter z=6 empty-core metal SOS proof, overlaps, rotors, and alpha-S8/beta-Po."""
    i_sum = sum(NIST[f"S_I{stage}"].value for stage in range(1, 7))
    assert_abs_close(i_sum, 276.4273, abs_tol=0.001)
    rc10 = 0.88700
    rs = brent(lambda r: empty_core_prime(r, rc10, 6, 1.79175), 1.0, 2.2)
    energy = empty_core(rs, rc10, 6, 1.79175)
    ecoh = 6 * abs(energy) * HA - i_sum
    b0 = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc10, 6, 1.79175))
    assert_abs_close(rs, 1.3889, abs_tol=0.001)
    assert_abs_close(energy, -1.49431, abs_tol=5e-5)
    assert_abs_close(ecoh, -32.454, abs_tol=0.01)
    assert_abs_close(b0, 1106.9, abs_tol=0.5)
    assert ecoh < 0

    # Exact SOS certificate for all r_s > 0
    for r_test in (0.1, 0.8, 1.389, 3.0, 15.0):
        poly = 1.50 * r_test**3 - 3.419 * r_test**2 + 1.1049 * r_test + 1.1801
        sos = (
            1.50 * r_test * (r_test - 1.40) ** 2
            + 0.781 * (r_test - 1.21) ** 2
            + 0.05492 * r_test
            + 0.0366379
        )
        assert_abs_close(poly, sos, abs_tol=1e-11)
        assert sos > 0
    assert 6 * 1.5565 * HA - i_sum < -22.30

    # Overlaps and bond-energy reversal
    z3p = math.sqrt(14.0) / 2.2519
    sig = _overlap3p_sig(z3p * (2.055e-10 / A0))
    pi = _overlap3p_pi(z3p * (2.055e-10 / A0))
    assert_abs_close(sig / pi, 2.084, abs_tol=0.002)
    assert 2 * 2.75 > 4.369

    # Rigid-rotor constants (32S2, H2S exact B_e invariance, SF6, S8)
    m32 = 31.9720711744 * CD.u_amu
    m34 = 33.967867004 * CD.u_amu
    mH = 1.00782503224 * CD.u_amu
    mF = 18.99840316273 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m32 / 2) * (1.8892e-10) ** 2), 0.29546, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, 4 * mF * (1.561e-10) ** 2), 0.09104, abs_tol=5e-5)
    th = math.radians(92.11 / 2)
    r_sh = 1.3356e-10
    iy = 2 * mH * (r_sh * math.sin(th)) ** 2
    assert_abs_close(rotor_cm(CD, iy), 9.0439, abs_tol=5e-4)
    # Exact sulfur-mass invariance of B_e in H2 32S vs H2 34S
    ix32 = (2 * mH * m32 / (m32 + 2 * mH)) * (r_sh * math.cos(th)) ** 2
    ix34 = (2 * mH * m34 / (m34 + 2 * mH)) * (r_sh * math.cos(th)) ** 2
    assert_abs_close(rotor_cm(CD, ix32), 10.3491, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, ix34), 10.3130, abs_tol=5e-4)

    # Ambient alpha-S8 and high-pressure beta-Po S-V
    v_a = 10.4646 * 12.8660 * 24.4860 / 128.0
    v_b = (math.sqrt(3) / 2) * (3.277**2) * 2.584 / 3.0
    assert_abs_close(v_a, 25.756, abs_tol=0.002)
    assert_abs_close(v_b, 8.010, abs_tol=0.002)
    assert_abs_close((v_a - v_b) / v_a, 0.689, abs_tol=0.001)
    rs_b = ((v_b / 6.0) * 1e-30 / ((4 / 3) * math.pi)) ** (1 / 3) / A0
    assert_abs_close(rs_b, 1.291, abs_tol=0.001)


@pytest.mark.parametrize("rc,madelung", [(0.88700, 1.79175), (0.88700, 1.76012), (0.97022, 1.79175)])
def test_metal_minimum_is_unbound(rc: float, madelung: float) -> None:
    rs = brent(lambda r: empty_core_prime(r, rc, 6, madelung), 1.0, 2.2)
    i_sum = sum(NIST[f"S_I{stage}"].value for stage in range(1, 7))
    assert 6 * abs(empty_core(rs, rc, 6, madelung)) * HA < i_sum
