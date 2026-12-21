"""Closed-form and numerical checks for papers/atoms/dst-024chromium.tex.

Recomputes the scale bounds (Z^3 = 13824, first >140% / >10 keV first-order
perturbation breakdown at ell_C, first >1% shift at r_cl, and 557.16 eV
nonperturbative Temple--Weinstein comparison floor), 24-charge spherical
polyhedra (complete five-way inversion across all ten pairs anchored by the
chiral snub cube O global Thomson minimizer, third consecutive non-bipyramid
negative-time breach in D_12d at +8.35% across 24 chords, and 44.33% /
|kappa| > 7e-3 with first >1.0 global breathing-curvature inversion -1.120 in
D_22h), Hylleraas Cr XXIII witnesses and first >3 eV 2^3P < 2^1S crossing,
secular Pauli 3:2:1:0 ladder, compressed I7/I6 = 1.7685 M -> 3d shell cliff,
nine-element parameter-free [Cr VIII] (+0.14%) fine structure, Cr VI quantum
defects, 53Cr / 53Cr+ pure Fermi-contact UHF hyperfine sign reversal, six-stage
cationic Pauli--Stark sign law, seven-element N=18 Langevin diamagnetism,
dispersion/hardness, Cr2/CrO rotors and 4s overlap, and the zero-parameter z=6
BCC empty-core breakdown isolating the +77.61 eV d-band cohesion surplus of
antiferromagnetic BCC chromium from the expressions printed in the paper.
NIST ionization energies are read from data/.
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


def _cr52() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for the bare dominant ``⁵²Cr`` nucleus."""
    binding = sum(NIST[f"Cr_I{stage}"].value for stage in range(1, 25))
    return bare_nucleus(CD, 51.94050623, 24, binding)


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


def _snub_cube_24() -> list[float]:
    """Global chiral snub cube O Coulomb Thomson minimizer (N = 24)."""
    x, y, z = 0.25027190, 0.44156800, 0.86161574
    nrm = math.sqrt(x * x + y * y + z * z)
    x, y, z = x / nrm, y / nrm, z / nrm
    even_perms = ((x, y, z), (y, z, x), (z, x, y))
    odd_perms = ((x, z, y), (z, y, x), (y, x, z))
    pts: list[tuple[float, float, float]] = []
    for sx in (1, -1):
        for sy in (1, -1):
            for sz in (1, -1):
                perms = even_perms if sx * sy * sz == 1 else odd_perms
                for a, b, c in perms:
                    pts.append((sx * a, sy * b, sz * c))
    assert len(pts) == 24
    return pair_lengths(pts)


def _d6d_24() -> list[float]:
    """Quadruple hexagon D_6d (6+6+6+6 = 24)."""
    h1, h2 = 0.2420569, 0.7736983
    pts = (
        _ring(h2, 6, 0.0)
        + _ring(h1, 6, math.pi / 6.0)
        + _ring(-h1, 6, 0.0)
        + _ring(-h2, 6, math.pi / 6.0)
    )
    assert len(pts) == 24
    return pair_lengths(pts)


def _d8h_24() -> list[float]:
    """Triple octagon D_8h (8+8+8 = 24)."""
    h = 0.6807539
    pts = _ring(h, 8, 0.0) + _ring(0.0, 8, math.pi / 8.0) + _ring(-h, 8, 0.0)
    assert len(pts) == 24
    return pair_lengths(pts)


def _d12d_24() -> list[float]:
    """Dodecagonal antiprism D_12d (12+12 = 24)."""
    h = 0.4818044
    pts = _ring(h, 12, 0.0) + _ring(-h, 12, math.pi / 12.0)
    assert len(pts) == 24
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


def test_cr52_mass_scale_bounds_140pct_breakdown_and_dirac() -> None:
    """Bare 52Cr mass, first >140% / >10 keV breakdown at ell_C, >1% at r_cl, 557 eV floor, Dirac."""
    ratio, eta, ha, ry = _cr52()
    assert 24**3 == 13824
    assert_abs_close(ratio, 94657.81, abs_tol=0.02)
    assert_abs_close(eta, 0.9999894357, abs_tol=5e-11)
    assert_abs_close(ha, 27.211099, abs_tol=5e-7)
    assert_abs_close(ry, 13.605549, abs_tol=5e-7)
    assert_abs_close((A0 * 1e12 / eta) / 24, 2.20493, abs_tol=5e-6)
    b1s_nr = 576 * ry
    assert_abs_close(-b1s_nr, -7836.79645, abs_tol=5e-5)
    assert_abs_close(4 / (24 * CD.alpha), 22.8393, abs_tol=5e-5)

    # First >140% and >10 keV first-order perturbation breakdown at ell_C
    d1, split = hydrogenic_shifts(ry, eta, 24, CD.alpha)
    assert d1 > 10000.0
    assert d1 / b1s_nr > 1.40
    assert_abs_close(d1 / b1s_nr, 1.4011, abs_tol=5e-5)
    assert_abs_close(d1, 10980.0, abs_tol=0.2)
    assert_abs_close(split, 915.00, abs_tol=0.02)

    # First >1% first-order shift at r_cl
    d1, split = hydrogenic_shifts(ry, eta, 24, CD.alpha**2)
    assert d1 / b1s_nr > 0.01
    assert_abs_close(d1, 80.125, abs_tol=0.002)
    assert_abs_close(split, 6.6771, abs_tol=2e-4)

    d1, split = hydrogenic_shifts(ry, eta, 24, CD.lambda_q)
    assert_abs_close(d1, 3.93e-20, abs_tol=0.01e-20)
    assert_abs_close(split, 3.27e-21, abs_tol=0.01e-21)

    # Nonperturbative Temple--Weinstein comparison floor
    pw_c, lb_c = comparison_lower(b1s_nr, 24, eta, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 24, eta, CD.alpha**2)
    assert pw_c < 0.75
    assert lb_c > 550.0
    assert_abs_close(pw_c, 0.11325, abs_tol=5e-6)
    assert_abs_close(lb_c, 557.16, abs_tol=0.02)
    assert_abs_close(pw_r, 8.2643e-4, abs_tol=5e-7)
    assert_abs_close(lb_r, 6.4616, abs_tol=2e-4)

    b1 = dirac_binding(CD, 24, eta, 1, 0.5)
    b2s = dirac_binding(CD, 24, eta, 2, 0.5)
    b2p = dirac_binding(CD, 24, eta, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert_abs_close(b1, 7897.830214, abs_tol=5e-6)
    assert_abs_close(b1 - NIST["Cr_I24"].value, 3.0273, abs_tol=5e-4)
    assert lb_r > (b1 - NIST["Cr_I24"].value)
    assert_abs_close(b2s, 1978.28698, abs_tol=5e-5)
    assert_abs_close(b2p, 1962.96946, abs_tol=5e-5)
    assert_abs_close(b2s - b2p, 15.31751, abs_tol=5e-5)
    assert_abs_close(hc / (b1 - b2p), 0.20891, abs_tol=5e-6)
    assert_abs_close(hc / (b1 - b2s), 0.20945, abs_tol=5e-6)

    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1 - math.sqrt(1 - (math.pi * 24 * CD.alpha / 2) ** 2))
    assert_abs_close(hs_1, -19717.12, abs_tol=0.02)
    assert_abs_close(24 * hs_1 / 1000, -473.211, abs_tol=0.002)


def test_twenty_four_charge_polyhedra_snub_cube_d12d_and_d22h() -> None:
    """Chiral snub cube O five-way inversion, D_12d +8.35% breach, D_22h 44.33% / -1.120 softening."""
    o_len = _snub_cube_24()
    d6d_len = _d6d_24()
    d8h_len = _d8h_24()
    d12d_len = _d12d_24()
    d22_grp = bipyramid_chords(22)

    assert sum(mult for mult, _ in d22_grp) == 276
    assert_abs_close(coulomb_lengths(o_len), 223.34707405, abs_tol=2e-6)

    len_specs = {
        "O": (o_len, 9.30613, 1.09739, 0.78771, -77.37087, 18.665),
        "D6d": (d6d_len, 9.34396, 1.09866, 0.69606, -77.37439, 18.681),
        "D8h": (d8h_len, 9.41985, 1.10003, 0.61672, -77.38216, 18.718),
        "D12d": (d12d_len, 9.86985, 1.10272, 0.50019, -77.40811, 18.743),
    }
    curvs = []
    for name, (lengths, c_exp, x_exp, d_exp, v_exp, c2_exp) in len_specs.items():
        assert len(lengths) == 276
        root, energy, curv, short = breathing_lengths(lengths, 24, left=1.00, right=1.30)
        assert_abs_close(coulomb_lengths(lengths) / 24, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.002)
        curvs.append(curv)
        if name == "D12d":
            # Third consecutive non-bipyramid negative-time breach (+8.35% across 24 chords)
            r_null = channel_null_radius(1.0, 0)
            assert short < r_null
            assert_abs_close((r_null - short) / r_null, 0.0835, abs_tol=3e-4)
            beta_12 = channel_beta(1.0, short)
            om_12 = channel_omega(1.0, short)
            kap_12 = float(kappa(beta_12))
            assert om_12 < -0.049 and kap_12 < -3e-5
            assert_abs_close(om_12, -0.049957, abs_tol=5e-6)
            assert_abs_close(kap_12, -3.5958e-5, abs_tol=5e-9)

    # Docosagonal bipyramid D_22h: 44.33%, first |kappa| > 7e-3, first >1.0 curvature inversion (-1.120)
    root_22, e_22, curv_22, short_22 = breathing_groups(d22_grp, 24, left=1.00, right=1.30)
    r_null = channel_null_radius(1.0, 0)
    assert_abs_close(coulomb_groups(d22_grp) / 24, 11.64061, abs_tol=5e-5)
    assert_abs_close(root_22, 1.06749, abs_tol=5e-5)
    assert_abs_close(short_22, 0.30384, abs_tol=5e-5)
    assert_abs_close(e_22, -77.56587, abs_tol=5e-5)
    assert_abs_close(curv_22, 17.545, abs_tol=0.002)
    assert all(curv_22 < c for c in curvs)
    assert curvs[0] - curv_22 > 1.0
    assert_abs_close(curv_22 - curvs[0], -1.120, abs_tol=0.005)
    assert short_22 < r_null
    assert_abs_close((r_null - short_22) / r_null, 0.4433, abs_tol=5e-4)
    beta_22 = channel_beta(1.0, short_22)
    om_22 = channel_omega(1.0, short_22)
    kap_22 = float(kappa(beta_22))
    assert om_22 < -0.34 and kap_22 < -7e-3
    assert_abs_close(beta_22, 1.919516, abs_tol=5e-6)
    assert_abs_close(om_22, -0.341695, abs_tol=5e-6)
    assert_abs_close(kap_22, -7.0546e-3, abs_tol=2e-7)

    # Complete five-way signed-well inversion across all ten pairs
    f_o = lambda x: energy_lengths(x, o_len, 24)
    f_d6d = lambda x: energy_lengths(x, d6d_len, 24)
    f_d8h = lambda x: energy_lengths(x, d8h_len, 24)
    f_d12d = lambda x: energy_lengths(x, d12d_len, 24)
    f_d22h = lambda x: energy_groups(x, d22_grp, 24)

    crossings = [
        (f_o, f_d6d, 2.0, 2.8, 2.39011),
        (f_o, f_d8h, 1.8, 2.6, 2.17038),
        (f_d6d, f_d8h, 1.7, 2.5, 2.05816),
        (f_o, f_d12d, 1.6, 2.2, 1.87663),
        (f_d6d, f_d12d, 1.6, 2.2, 1.83176),
        (f_d8h, f_d12d, 1.5, 2.1, 1.78391),
        (f_o, f_d22h, 1.2, 1.8, 1.47289),
        (f_d6d, f_d22h, 1.2, 1.8, 1.45679),
        (f_d8h, f_d22h, 1.2, 1.8, 1.43488),
        (f_d12d, f_d22h, 1.2, 1.6, 1.37483),
    ]
    for f1, f2, lo, hi, x_exp in crossings:
        assert_abs_close(brent(lambda x: f1(x) - f2(x), lo, hi), x_exp, abs_tol=2e-4)


def test_hylleraas_witnesses_and_soft_xray() -> None:
    """Cr XXIII rational Hylleraas witnesses, first >3 eV 2^3P < 2^1S crossing, and w/i/f triplet."""
    ratio, eta, _, _ = _cr52()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4 * kinetic * overlap)

    e1 = scaled(1, 1, -379 / 8)
    e3 = scaled(2101157 / 2000000, 415157 / 400000, -98944379 / 2000000)
    e6 = scaled(19510813 / 16000000, 18350287 / 16000000, -179291999 / 3200000)
    assert_abs_close(e1, -561.097656, abs_tol=5e-7)
    assert_abs_close(e3, -561.153129, abs_tol=5e-7)
    assert_abs_close(e6, -561.155997, abs_tol=5e-7)
    i23 = (-576.0 / 2.0 - e6) * HA
    assert_abs_close(i23, 7432.953, abs_tol=0.002)
    mp_mev = (1 / ratio) * 3.2257 * HA * 1000
    assert_abs_close(mp_mev, 0.9273, abs_tol=0.0005)
    assert_abs_close(i23 * eta - mp_mev / 1000, 7432.874, abs_tol=0.002)
    crossing_ev = (-354.53671 - (-354.64808)) * HA
    assert crossing_ev > 3.0
    assert_abs_close(crossing_ev, 3.030, abs_tol=0.002)
    for excited, printed in ((-353.90956, 0.2199), (-354.64808, 0.2206), (-355.53188, 0.2216)):
        assert_abs_close(hc / ((excited - e6) * HA), printed, abs_tol=1e-4)


def test_secular_cliffs_fine_structure_stark_hyperfine_and_dispersion() -> None:
    """Pauli 3:2:1:0 ladder, I7/I6=1.77 cliff, 9-el [Cr VIII], 6-stage Stark, 53Cr HFS, C6."""
    _, _, ha, _ = _cr52()
    # 3:2:1:0 cationic Pauli ladder and Cr8+ 0:0:1 selective 1S0 CI
    assert_abs_close((-26.82778 - secular_lower(-26.82778, -24.39012, 0.20684)) * ha, 2.2337, abs_tol=5e-4)
    assert_abs_close((-37.63235 - secular_lower(-37.63235, -35.16344, 0.13789)) * ha, 1.4869, abs_tol=5e-4)
    assert_abs_close((-47.36727 - secular_lower(-47.36727, -44.86713, 0.06895)) * ha, 0.7423, abs_tol=5e-4)
    assert_abs_close((-62.89736 - secular_lower(-62.89736, -60.33473, 0.20684)) * ha, 2.1312, abs_tol=5e-4)

    # Cr- alkali-like 2x2 {3d^5 4s^2, 3d^5 4p^2} ^6S static CI binds Cr-!
    gain_crm = (-0.19444 - secular_lower(-0.19444, -0.02426, 0.00401)) * ha
    assert_abs_close(gain_crm, 0.5711, abs_tol=0.002)
    assert -0.5251 + gain_crm > 0.0
    assert_abs_close(-0.5251 + gain_crm, 0.0460, abs_tol=0.002)

    # Triple shell cliffs
    assert_abs_close(NIST["Cr_I23"].value / NIST["Cr_I22"].value, 4.3469, abs_tol=0.001)
    assert_abs_close(NIST["Cr_I15"].value / NIST["Cr_I14"].value, 2.6333, abs_tol=0.001)
    m_to_3d = NIST["Cr_I7"].value / NIST["Cr_I6"].value
    assert m_to_3d < 1.8
    assert_abs_close(m_to_3d, 1.7685, abs_tol=0.001)

    # Nine-element parameter-free [Cr VIII] 3p^5 inverted doublet (+0.14% vs 9894.7 cm^-1)
    assert_abs_close(1.5 * (6624.70 - 6 * 3.208), 9908.18, abs_tol=0.05)

    # Complete SIX-STAGE cationic Pauli--Stark tensor sign law: (+, -, 0, +, -, 0)
    a2_cr11 = (0.4902 - 0.3103) / 3
    a2_cr10 = (0.4160 - 0.5974) / 3
    a2_cr8 = (0.6974 - 0.5276) / 3
    a2_cr7 = (0.7023 - 0.8833) / 3
    assert a2_cr11 > 0 > a2_cr10
    assert a2_cr8 > 0 > a2_cr7
    assert_abs_close(a2_cr11, 0.0600, abs_tol=5e-4)
    assert_abs_close(a2_cr10, -0.0605, abs_tol=5e-4)
    assert_abs_close(a2_cr8, 0.0566, abs_tol=5e-4)
    assert_abs_close(a2_cr7, -0.0603, abs_tol=5e-4)

    # Cr VI quantum defects (Z_c = 6)
    for (n_q, t_ha), qd_exp in (
        ((3, 3.26213), 0.651),
        ((4, 2.24363), 1.168),
        ((4, 1.93636), 0.951),
        ((4, 1.46437), 0.494),
        ((5, 1.20976), 1.143),
    ):
        assert_abs_close(n_q - 6 / math.sqrt(2 * t_ha), qd_exp, abs_tol=5e-4)

    # 53Cr (3d^5 4s ^7S_3) and 53Cr+ (3d^5 ^6S_5/2) pure Fermi-contact UHF hyperfine sign reversal
    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2 * CD.mp)
    mu_53 = -0.47454 * mu_n
    pref_53 = (2 * CD.mu_0 / (3 * CD.h_planck)) * 2 * mu_b * (mu_53 / 1.5) / (A0**3) / 1e6
    a_7s_rhf = pref_53 * (2.21242 / 6.0)
    a_7s_uhf = pref_53 * (0.98845 / 6.0)
    a_6s_uhf = pref_53 * (-1.63959 / 5.0)
    assert a_7s_rhf < -82.5985 < a_7s_uhf < 0 < a_6s_uhf
    assert_abs_close(a_7s_rhf, -93.24, abs_tol=0.05)
    assert_abs_close(a_7s_uhf, -41.66, abs_tol=0.05)
    assert_abs_close(a_6s_uhf, +82.92, abs_tol=0.05)

    # London dispersion, chemical hardness, and seven-element N=18 Langevin diamagnetism
    assert_abs_close(0.75 * 0.1067 * 83.0**2, 551, abs_tol=1.0)
    assert_abs_close((NIST["Cr_I1"].value - NIST["Cr_EA"].value) / 2, 3.0453, abs_tol=0.001)

    for sr2, chi_cgs in ((0.68707, -0.54), (2.04451, -1.62), (7.71240, -6.11)):
        chi_si = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6 * CD.me) * sr2 * A0**2
        assert_abs_close(chi_si / (4 * math.pi) * 1e12, chi_cgs, abs_tol=0.01)


def test_dimers_rotors_and_bcc_empty_core_d_band_surplus() -> None:
    """Cr2/CrO rotors, 4s overlap, z=6 BCC empty-core -73.51 eV breakdown, and BCC chromium."""
    _, _, ha52, _ = _cr52()
    r_cr2 = 1.6788e-10 / A0
    assert_abs_close(r_cr2, 3.1725, abs_tol=5e-4)
    assert_abs_close(_overlap4s(1.1967 * r_cr2), 0.7510, abs_tol=5e-4)

    m52 = 51.94050623 * CD.u_amu
    m16 = 15.994914619 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m52 / 2) * (1.6788e-10) ** 2), 0.23032, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m52 * m16 / (m52 + m16)) * (1.615e-10) ** 2), 0.52852, abs_tol=5e-5)

    # Zero-parameter hexavalent (z = 6) BCC empty-core breakdown isolating +77.61 eV d-band surplus
    i_sum_6 = sum(NIST[f"Cr_I{k}"].value for k in (1, 2, 3, 4, 5, 6))
    assert_abs_close(i_sum_6, 263.4667, abs_tol=0.001)
    rows = {
        1.3091: (1.855, 3.623, -73.511, 375.73, 14.56),
        1.8712: (2.484, 4.852, -117.108, 123.60, 8.12),
        1.8884: (2.504, 4.890, -118.131, 119.98, 7.99),
    }
    for rc, (rs_p, a_p, ecoh_p, b_p, ef_p) in rows.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 6, MADELUNG_BCC), 1.0, 6.0)
        energy = empty_core(rs, rc, 6, MADELUNG_BCC)
        ecoh = -i_sum_6 - 6.0 * energy * ha52
        a_bcc = ((8.0 / 3.0) * math.pi * 6.0) ** (1.0 / 3.0) * rs * A0 * 1e10
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 6, MADELUNG_BCC))
        fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * ha52
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(a_bcc, a_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.01)
        assert_abs_close(modulus, b_p, abs_tol=0.05)
        assert_abs_close(fermi, ef_p, abs_tol=0.01)
        assert ecoh < -70.0  # Pure sp jellium plunges deeply unbound; +77.61 eV d-band surplus binds BCC Cr
        assert empty_core_second(rs, rc, 6, MADELUNG_BCC) > 0

    # Observed room-temperature BCC chromium reference Fermi sea
    a_m = 2.884e-10
    v_atom = a_m**3 / 2.0
    n_e = 6.0 / v_atom
    rho_nat = (51.9961 * CD.u_amu) / v_atom
    rs = (3 / (4 * math.pi * n_e)) ** (1 / 3) / A0
    fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * HA
    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    chi_p = CD.mu_0 * mu_b**2 * 1.5 * n_e / (fermi * CD.e_charge)
    assert_abs_close(n_e, 5.003e29, abs_tol=0.005e29)
    assert_abs_close(rho_nat, 7198.9, abs_tol=1.0)
    assert_abs_close(rs, 1.477, abs_tol=0.001)
    assert_abs_close(fermi, 22.979, abs_tol=0.002)
    assert_abs_close(chi_p, 2.20e-5, abs_tol=0.02e-5)
