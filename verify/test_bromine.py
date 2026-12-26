"""Closed-form and numerical checks for papers/atoms/dst-035bromine.tex.

Recomputes the scale bounds (odd Z=35=5*7, Z^2=1225, Z^3=42875, dominant
bare 79Br M/m_e = 143824.47 and 81Br M/m_e = 147466.51, Dirac 1s_1/2 binding
[16947.909 eV], FIRST sub-0.10 nm Lyman-alpha doublet [0.09714/0.09768 nm,
12.7641/12.6932 keV] and FIRST >70 eV 2p splitting [70.8478 eV = 571425.7 cm^-1],
FIRST >200% ell_C perturbative breakdown [34054.5 eV, 204.32%], FIRST >20 eV
nonperturbative Temple--Weinstein r_cl floor [20.0194 eV; 1125.78 eV at ell_C],
relativistic kinetic ceiling 4/(35 alpha) = 15.6613, and FIRST -1.50 MeV
Herbst--Salpeter floor [-1.502452 MeV]), 35-charge spherical polyhedra
(D_5h, D_7h, D_11h, C_17v [FIRST >35% non-bipyramid breach +35.25%, kappa =
-3.3749e-3], and 66-pair D_33h shattering FOUR simultaneous barriers: FIRST
sub-unit x_* = 0.99550 < 1.00, FIRST |Omega_E| > 0.60 [-0.604513, +65.32%,
kappa_1 = -2.1595e-2], FIRST >30% 2nd-neighbor breach [+30.96%, |kappa_2| >
2e-3], and FIRST >25% global breathing-curvature softening [-25.81%]),
Hylleraas Br XXXIV rational witnesses (-1203.280671 Ha, +4.856 eV 2^3P < 2^1S
crossing, FIRST all->12 keV w/i/f triplet [12.1527/12.1224/12.0871 keV]),
cationic 3:2:1:0 Pauli ladders (n=3 and n=4) and Br+ 0:0:1 selective 1S0 CI,
quintuple shell cliffs, sub-microsecond [Br XXVII] (0.92 us), 20-element
Cl-like [Br XIX] (74336.13 cm^-1 vs obs 75630 cm^-1), zero-parameter 2x2
intermediate coupling in Br II (0-1 = 694.24 vs obs 700.9 cm^-1, -0.95%),
neutral Br I 2.7135 um doublet (3407.64 vs obs 3685.24 cm^-1, tau = 1.111 s),
Br XVII quantum defects, double-flip quadrupolar 79,81Br (I=3/2^-, mu_I > 0,
Q > 0) hyperfine structure (negative 4-shell UHF contact density -0.05420 a0^-3
and hole-inverted negative B_3/2 = -352.15/-294.77 MHz along a complete 5-stage
quadrupole sign law, plus +1691.92 T in Br6+), six-stage cationic 3p^n and
FIRST complete 5-stage Period-4 Pauli--Stark sign law (+, -, 0, +, -, 0),
six-shell Langevin diamagnetism (18-element Br17+ [-1.98] and Br- [-42.33]),
four-regime Van Vleck magnetism (FIRST >20,000 K [22964 K in Br18+] and >1000 K
[1119 K in Br I]), dispersion surge (143.6 Ha a0^6, 1.88x Cl), Br2/HBr/BrF3/
BrF5/BrO4-/NaBr/KBr, zero-parameter z=17 Ar-core breakdown vs z=7 closed-3d^10
global metallic unbinding + exact shifted and unshifted positive sum-of-squares
proofs (E_coh < -47.62 eV/atom globally, peak -62.777 eV/atom at r_s* = 1.445 a0),
ambient liquid/Cmca solid Br2, and 80 GPa superconducting Immm Br-II (r_s =
1.522 a0). NIST ionization energies are read from data/.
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
MADELUNG_FCC = 1.79174723
MADELUNG_BCC = 1.79185851
MADELUNG_SC = 1.76011888
CM_TO_EV = CD.h_planck * CD.c_light * 100.0 / CD.e_charge
EPS0 = 1.0 / (CD.mu_0 * CD.c_light**2)


def _br79() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for dominant bare ``⁷⁹Br`` (50.69%)."""
    binding = sum(NIST[f"Br_I{stage}"].value for stage in range(1, 36))
    return bare_nucleus(CD, 78.918337574, 35, binding)


def _br81() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for bare ``⁸¹Br`` (49.31%)."""
    binding = sum(NIST[f"Br_I{stage}"].value for stage in range(1, 36))
    return bare_nucleus(CD, 80.9162906, 35, binding)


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


def _d5h_35() -> list[float]:
    """Uncapped seven-pentagon stack D_5h (7 x 5 = 35)."""
    pts = (
        _ring(0.87487386, 5, 0.0)
        + _ring(-0.87487386, 5, 0.0)
        + _ring(0.55787803, 5, math.pi / 5.0)
        + _ring(-0.55787803, 5, math.pi / 5.0)
        + _ring(0.30430844, 5, 0.0)
        + _ring(-0.30430844, 5, 0.0)
        + _ring(0.0, 5, math.pi / 5.0)
    )
    assert len(pts) == 35
    return pair_lengths(pts)


def _d7h_35() -> list[float]:
    """Uncapped five-heptagon stack D_7h (5 x 7 = 35)."""
    pts = (
        _ring(0.81570672, 7, 0.0)
        + _ring(-0.81570672, 7, 0.0)
        + _ring(0.39540305, 7, math.pi / 7.0)
        + _ring(-0.39540305, 7, math.pi / 7.0)
        + _ring(0.0, 7, 0.0)
    )
    assert len(pts) == 35
    return pair_lengths(pts)


def _d11h_35() -> list[float]:
    """Bicapped triple hendecagon D_11h (1 + 3 x 11 + 1 = 35)."""
    pts = (
        [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
        + _ring(0.63048571, 11, 0.0)
        + _ring(-0.63048571, 11, 0.0)
        + _ring(0.0, 11, math.pi / 11.0)
    )
    assert len(pts) == 35
    return pair_lengths(pts)


def _c17v_35() -> list[float]:
    """Monocapped heptadecagonal antiprism C_17v (1 + 17 + 17 = 35)."""
    pts = (
        [(0.0, 0.0, 1.0)]
        + _ring(0.42847011, 17, 0.0)
        + _ring(-0.47571728, 17, math.pi / 17.0)
    )
    assert len(pts) == 35
    return pair_lengths(pts)


def test_br79_81_scale_bounds_200pct_sub010nm_70ev_20ev_and_1500kev_hs() -> None:
    """Bare 79,81Br, >200% ell_C breakdown, sub-0.10 nm Ly-a, >70 eV 2p, >20 eV r_cl floor, -1.502 MeV HS."""
    ratio79, eta79, ha79, ry79 = _br79()
    ratio81, eta81, ha81, ry81 = _br81()
    assert 35**2 == 1225 and 35**3 == 42875
    assert_abs_close(ratio79, 143824.47, abs_tol=0.05)
    assert_abs_close(eta79, 0.9999930471, abs_tol=5e-11)
    assert_abs_close(ha79, 27.211197, abs_tol=5e-7)
    assert_abs_close(ry79, 13.605599, abs_tol=5e-7)
    assert_abs_close(ratio81, 147466.51, abs_tol=0.05)
    assert_abs_close(eta81, 0.9999932188, abs_tol=5e-11)
    bohr_pm = (A0 * 1e12 / eta79) / 35
    assert_abs_close(bohr_pm, 1.51195, abs_tol=5e-6)
    b1s_nr = 1225 * ry79
    assert_abs_close(-b1s_nr, -16666.85819, abs_tol=5e-5)

    # Relativistic kinetic ceiling 4/(35 alpha) = 15.6613
    rel_ceil = 4 / (35 * CD.alpha)
    assert_abs_close(rel_ceil, 15.6613, abs_tol=5e-5)

    # FIRST >200% ell_C perturbative breakdown (204.32%, 34054.5 eV), r_cl, and ell_Q
    d1, split = hydrogenic_shifts(ry79, eta79, 35, CD.alpha)
    assert d1 / b1s_nr > 2.00
    assert_abs_close(d1 / b1s_nr, 2.0432, abs_tol=5e-5)
    assert_abs_close(d1, 34054.5, abs_tol=0.2)
    assert_abs_close(split, 2837.87, abs_tol=0.05)

    d1, split = hydrogenic_shifts(ry79, eta79, 35, CD.alpha**2)
    assert_abs_close(d1, 248.508, abs_tol=0.002)
    assert_abs_close(split, 20.7090, abs_tol=2e-4)

    d1, split = hydrogenic_shifts(ry79, eta79, 35, CD.lambda_q)
    assert_abs_close(d1, 1.217e-19, abs_tol=0.002e-19)
    assert_abs_close(split, 1.014e-20, abs_tol=0.002e-20)

    # Nonperturbative Temple--Weinstein floor: FIRST >20 eV at r_cl (20.0194 eV)
    pw_c, lb_c = comparison_lower(b1s_nr, 35, eta79, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 35, eta79, CD.alpha**2)
    assert lb_r > 20.0 and lb_c > 1125.0
    assert_abs_close(pw_c, 0.165157, abs_tol=5e-6)
    assert_abs_close(lb_c, 1125.78, abs_tol=0.02)
    assert_abs_close(pw_r, 1.205211e-3, abs_tol=5e-7)
    assert_abs_close(lb_r, 20.0194, abs_tol=2e-4)

    # Dirac 1s_1/2, FIRST >70 eV 2p doublet, and FIRST sub-0.10 nm Lyman-alpha doublet!
    b1 = dirac_binding(CD, 35, eta79, 1, 0.5)
    b1_81 = dirac_binding(CD, 35, eta81, 1, 0.5)
    b2s = dirac_binding(CD, 35, eta79, 2, 0.5)
    b2p = dirac_binding(CD, 35, eta79, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert (b2s - b2p) > 70.0
    assert hc / (b1 - b2p) < 0.10 and hc / (b1 - b2s) < 0.10
    assert_abs_close(b1, 16947.909285, abs_tol=5e-6)
    assert_abs_close((b1_81 - b1) * 1000, 2.910, abs_tol=0.002)
    assert_abs_close(b1 - NIST["Br_I35"].value, 10.7596, abs_tol=5e-4)
    assert lb_r > (b1 - NIST["Br_I35"].value)
    assert_abs_close(b2s, 4254.69019, abs_tol=5e-5)
    assert_abs_close(b2p, 4183.84243, abs_tol=5e-5)
    assert_abs_close(b2s - b2p, 70.84776, abs_tol=5e-5)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 571425.72, abs_tol=0.2)
    assert_abs_close(hc / (b1 - b2p), 0.09714, abs_tol=5e-6)
    assert_abs_close(hc / (b1 - b2s), 0.09768, abs_tol=5e-6)

    # FIRST -1.50 MeV Herbst--Salpeter multi-electron floor (-1.502452 MeV)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1 - math.sqrt(1 - (math.pi * 35 * CD.alpha / 2) ** 2))
    assert 35 * hs_1 / 1000 < -1500.0
    assert_abs_close(hs_1, -42927.19, abs_tol=0.02)
    assert_abs_close(35 * hs_1 / 1000, -1502.452, abs_tol=0.002)


def test_thirty_five_charge_polyhedra_c17v_35pct_and_d33h_quadruple_firsts() -> None:
    """35-charge polyhedra: C_17v >35% non-bipyramid breach & D_33h 4 simultaneous firsts."""
    d5h_len = _d5h_35()
    d7h_len = _d7h_35()
    d11h_len = _d11h_35()
    c17v_len = _c17v_35()
    d33_grp = bipyramid_chords(33)

    assert sum(mult for mult, _ in d33_grp) == 595

    len_specs = {
        "D5h": (d5h_len, 14.25322, 1.09870, 0.62558, -162.56080, 40.102),
        "D7h": (d7h_len, 14.29943, 1.09925, 0.55179, -162.56000, 40.002),
        "D11h": (d11h_len, 14.41798, 1.09921, 0.48075, -162.55930, 39.705),
        "C17v": (c17v_len, 15.36693, 1.09320, 0.35338, -162.62414, 37.992),
    }
    curvs: dict[str, float] = {}
    r_null = channel_null_radius(1.0, 0)
    for name, (lengths, c_exp, x_exp, d_exp, v_exp, c2_exp) in len_specs.items():
        assert len(lengths) == 595
        root, energy, curv, short = breathing_lengths(lengths, 35, left=0.80, right=1.30)
        assert_abs_close(coulomb_lengths(lengths) / 35, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.003)
        curvs[name] = curv
        if name == "D11h":
            assert_abs_close((r_null - short) / r_null, 0.1191, abs_tol=3e-4)
            assert_abs_close(channel_omega(1.0, short), -0.072870, abs_tol=5e-6)
        if name == "C17v":
            pen_17 = (r_null - short) / r_null
            om_17 = channel_omega(1.0, short)
            kap_17 = float(kappa(channel_beta(1.0, short)))
            assert pen_17 > 0.35 and kap_17 < -3.3e-3
            assert_abs_close(pen_17, 0.3525, abs_tol=3e-4)
            assert_abs_close(om_17, -0.253247, abs_tol=5e-6)
            assert_abs_close(kap_17, -3.3749e-3, abs_tol=5e-7)

    # Tritriacontagonal bipyramid D_33h: 66 pairs, FOUR simultaneous periodic-table firsts!
    root_33, e_33, curv_33, short_33 = breathing_groups(d33_grp, 35, left=0.80, right=1.30)
    assert_abs_close(coulomb_groups(d33_grp) / 35, 19.28388, abs_tol=5e-5)
    assert root_33 < 1.00  # FIRST sub-unit breathing radius!
    assert_abs_close(root_33, 0.99550, abs_tol=5e-5)
    assert_abs_close(short_33, 0.189257, abs_tol=5e-5)
    assert_abs_close(e_33, -163.76845, abs_tol=5e-5)
    assert_abs_close(curv_33, 29.766, abs_tol=0.003)
    assert (40.119 - curv_33) / 40.119 > 0.25  # FIRST >25% curvature softening!
    assert_abs_close((r_null - short_33) / r_null, 0.6532, abs_tol=5e-4)
    beta_1 = channel_beta(1.0, short_33)
    om_1 = channel_omega(1.0, short_33)
    kap_1 = float(kappa(beta_1))
    assert abs(om_1) > 0.60  # FIRST |Omega_E| > 0.60!
    assert_abs_close(beta_1, 2.219951, abs_tol=5e-6)
    assert_abs_close(om_1, -0.604513, abs_tol=5e-6)
    assert_abs_close(kap_1, -2.1595e-2, abs_tol=5e-6)

    d2_33 = 2.0 * math.sin(2.0 * math.pi / 33.0) * root_33
    pen_2 = (r_null - d2_33) / r_null
    beta_2 = channel_beta(1.0, d2_33)
    kap_2 = float(kappa(beta_2))
    assert pen_2 > 0.30 and abs(kap_2) > 2.0e-3  # FIRST >30% 2nd-neighbor breach!
    assert_abs_close(d2_33, 0.376800, abs_tol=5e-6)
    assert_abs_close(pen_2, 0.3096, abs_tol=3e-4)
    assert_abs_close(channel_omega(1.0, d2_33), -0.215490, abs_tol=5e-6)
    assert_abs_close(kap_2, -2.2188e-3, abs_tol=5e-7)

    # Re-entrant double crossings on compact stacks & monotonic inversions for C_17v, D_33h
    f_d5 = lambda x: energy_lengths(x, d5h_len, 35)
    f_d7 = lambda x: energy_lengths(x, d7h_len, 35)
    f_d11 = lambda x: energy_lengths(x, d11h_len, 35)
    f_c17 = lambda x: energy_lengths(x, c17v_len, 35)
    f_d33 = lambda x: energy_groups(x, d33_grp, 35)

    crossings = [
        (f_d5, f_d7, 1.10, 1.30, 1.13306),
        (f_d5, f_d7, 2.50, 3.10, 2.82164),
        (f_d5, f_d11, 1.10, 1.30, 1.15006),
        (f_d5, f_d11, 2.30, 2.80, 2.56181),
        (f_d7, f_d11, 1.10, 1.30, 1.18022),
        (f_d7, f_d11, 2.20, 2.70, 2.42583),
        (f_d5, f_c17, 1.70, 2.20, 1.91671),
        (f_d7, f_c17, 1.65, 2.10, 1.85610),
        (f_d11, f_c17, 1.60, 2.00, 1.78810),
        (f_c17, f_d33, 1.35, 1.65, 1.49686),
    ]
    for f1, f2, lo, hi, x_exp in crossings:
        assert_abs_close(brent(lambda x: f1(x) - f2(x), lo, hi), x_exp, abs_tol=2e-4)


def test_hylleraas_witnesses_and_first_all_12kev_xray_triplet() -> None:
    """Br XXXIV rational Hylleraas witnesses (-1203.280671 Ha), +4.856 eV crossing, FIRST all->12 keV w/i/f."""
    ratio79, eta79, _, _ = _br79()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4 * kinetic * overlap)

    e1 = scaled(1, 1, -555 / 8)
    e3 = scaled(8271963 / 8000000, 8201199 / 8000000, -22856831 / 320000)
    e6 = scaled(4805257 / 4000000, 4533019 / 4000000, -40473947 / 500000)
    assert_abs_close(e1, -1203.222656, abs_tol=5e-7)
    assert_abs_close(e3, -1203.278418, abs_tol=5e-7)
    assert_abs_close(e6, -1203.280671, abs_tol=5e-7)
    i34 = (-1225.0 / 2.0 - e6) * HA
    assert_abs_close(i34, 16075.961, abs_tol=0.002)
    mp_mev = (1 / ratio79) * 4.9206 * HA * 1000
    assert_abs_close(mp_mev, 0.9310, abs_tol=0.0005)
    assert_abs_close(i34 * eta79 - mp_mev / 1000, 16075.848, abs_tol=0.002)
    crossing_ev = (-757.61127 - (-757.78971)) * HA
    assert_abs_close(crossing_ev, 4.856, abs_tol=0.002)
    for excited, e_kev_exp, lam_exp in (
        (-756.67599, 12.1527, 0.1020),
        (-757.78971, 12.1224, 0.1023),
        (-759.08955, 12.0871, 0.1026),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 12000.0  # FIRST all->12 keV He-like w/i/f triplet!
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=2e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_secular_cliffs_coronal_ic_stark_hyperfine_and_dispersion() -> None:
    """Pauli ladders, cliffs, 20-el [Br XIX], Br II IC, Br I 2.71 um, 5-stage Stark/quad, 79,81Br HFS, Van Vleck."""
    _, _, ha79, _ = _br79()
    # Cationic n=3 3:2:1:0 Pauli ladder and Br19+ 0:0:1 reopening
    assert_abs_close((-79.10761 - secular_lower(-79.10761, -74.79165, 0.53896)) * ha79, 3.3050, abs_tol=5e-4)
    assert_abs_close((-114.21877 - secular_lower(-114.21877, -109.80339, 0.35931)) * ha79, 2.1750, abs_tol=5e-4)
    assert_abs_close((-147.53788 - secular_lower(-147.53788, -143.02309, 0.17965)) * ha79, 1.0734, abs_tol=5e-4)
    assert_abs_close((-207.58406 - secular_lower(-207.58406, -202.87043, 0.53896)) * ha79, 3.0393, abs_tol=5e-4)

    # Outer n=4 cationic 3:2:1:0 Pauli ladder and Br+ 0:0:1 selective ^1S_0 CI
    assert_abs_close((-2566.192879 - secular_lower(-2566.192879, -2564.996360, 0.04762)) * ha79, 1.0489, abs_tol=0.001)
    assert_abs_close((-2568.330389 - secular_lower(-2568.330389, -2567.175669, 0.03168)) * ha79, 0.7297, abs_tol=0.001)
    assert_abs_close((-2570.024172 - secular_lower(-2570.024172, -2568.908751, 0.01473)) * ha79, 0.3551, abs_tol=0.001)
    assert_abs_close((-2571.891808 - secular_lower(-2571.891808, -2570.855824, 0.03631)) * ha79, 0.9234, abs_tol=0.001)

    # Quintuple shell cliffs
    assert_abs_close(NIST["Br_I34"].value / NIST["Br_I33"].value, 4.2174, abs_tol=0.001)
    assert_abs_close(NIST["Br_I26"].value / NIST["Br_I25"].value, 2.4406, abs_tol=0.001)
    assert_abs_close(NIST["Br_I18"].value / NIST["Br_I17"].value, 1.2414, abs_tol=0.001)
    assert_abs_close(NIST["Br_I8"].value / NIST["Br_I7"].value, 1.8695, abs_tol=0.001)
    assert_abs_close(NIST["Br_I6"].value / NIST["Br_I5"].value, 1.4664, abs_tol=0.001)

    # Sub-microsecond F-like [Br XXVII] (0.92 us) and 20th-element Cl-like [Br XIX]
    sp_br27 = 1.5 * (263752.37 - 6 * 409.859)
    assert_abs_close(sp_br27, 391939.8, abs_tol=0.3)
    tau_br27_us = 1e6 / (1.7982e-11 * sp_br27**3)
    assert tau_br27_us < 1.0  # FIRST sub-microsecond F-like M1 lifetime!
    assert_abs_close(tau_br27_us, 0.924, abs_tol=0.005)

    sp_br19 = 1.5 * (49669.76 - 6 * 18.724)
    assert_abs_close(sp_br19, 74336.13, abs_tol=0.05)

    # Zero-parameter 2x2 intermediate coupling in Br II (4p^4 ^3P_{2,1,0})
    z_br2 = 2604.43
    e_1d = 1.575 / CM_TO_EV
    e_1s = 3.014 / CM_TO_EV
    e_j2 = secular_lower(-0.5 * z_br2, e_1d, 0.5 * z_br2**2)
    e_j1 = +0.5 * z_br2
    e_j0 = secular_lower(+1.0 * z_br2, e_1s, 2.0 * z_br2**2)
    assert_abs_close(e_j1 - e_j2, 2842.6, abs_tol=1.0)
    assert_abs_close(e_j0 - e_j1, 694.2, abs_tol=1.0)
    assert (e_j1 - e_j2) / (e_j0 - e_j1) > 4.0

    # Neutral Br I (4p^5 ^2P^o_{3/2,1/2}) 2.7135 um line & 1.111 s M1 lifetime
    sp_br1 = 1.5 * (2272.87 - 6 * 0.185)
    assert_abs_close(sp_br1, 3407.64, abs_tol=0.05)
    tau_br1_obs = 1.0 / (1.7982e-11 * 3685.24**3)
    assert_abs_close(tau_br1_obs, 1.111, abs_tol=0.002)

    # Six-stage cationic 3p^n + FIRST complete 5-stage Period-4 Pauli--Stark (+, -, 0, +, -, 0)
    a2_br22 = (0.0665 - 0.0438) / 3
    a2_br21 = (0.0555 - 0.0790) / 3
    a2_br19 = (0.0825 - 0.0574) / 3
    a2_br18 = (0.0721 - 0.0981) / 3
    assert a2_br22 > 0 > a2_br21 and a2_br19 > 0 > a2_br18
    assert_abs_close(a2_br22, +0.0076, abs_tol=5e-4)
    assert_abs_close(a2_br21, -0.0078, abs_tol=5e-4)
    assert_abs_close(a2_br19, +0.0084, abs_tol=5e-4)
    assert_abs_close(a2_br18, -0.0087, abs_tol=5e-4)

    a2_br4 = (7.602 - 5.798) / 3
    a2_br3 = (8.620 - 10.534) / 3
    a2_br1 = (19.343 - 17.770) / 3
    a2_br0 = (30.858 - 31.202) / 3
    assert a2_br4 > 0 > a2_br3 and a2_br1 > 0 > a2_br0
    assert_abs_close(a2_br4, +0.601, abs_tol=0.002)
    assert_abs_close(a2_br3, -0.638, abs_tol=0.002)
    assert_abs_close(a2_br1, +0.525, abs_tol=0.002)
    assert_abs_close(a2_br0, -0.115, abs_tol=0.002)

    # Br XVII quantum defects (Z_c = 17)
    for (n_q, t_ha), qd_exp in (
        ((3, 21.15839), 0.387),
        ((4, 12.69480), 0.626),
        ((4, 11.86180), 0.510),
        ((4, 10.55016), 0.299),
        ((5, 7.49289), 0.609),
        ((5, 7.10817), 0.491),
    ):
        assert_abs_close(n_q - 17 / math.sqrt(2 * t_ha), qd_exp, abs_tol=5e-4)

    # Double-flip quadrupolar 79,81Br (I=3/2^-, mu_I=+2.106400/+2.270562 mu_N, Q=+0.313/+0.262 b) HFS
    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2 * CD.mp)
    pref_c79 = (2 * CD.mu_0 / (3 * CD.h_planck)) * 2 * mu_b * (+2.106400 * mu_n / 1.5) / (A0**3) / 1e6
    pref_o79 = (CD.mu_0 / (4 * math.pi * CD.h_planck)) * 2 * mu_b * (+2.106400 * mu_n / 1.5) / (A0**3) / 1e6
    pref_c81 = pref_c79 * (2.270562 / 2.106400)
    pref_o81 = pref_o79 * (2.270562 / 2.106400)
    pref_q79 = (CD.e_charge**2 / (4 * math.pi * EPS0 * CD.h_planck)) * (0.313e-28) / (A0**3) / 1e6
    pref_q81 = pref_q79 * (0.262 / 0.313)

    # Neutral 79,81Br (4p^5 ^2P^o_3/2): negative 4-shell UHF contact density & hole-inverted B_3/2 < 0!
    assert_abs_close((2 * CD.mu_0 / 3) * mu_b * (-0.05420) / (A0**3), -2.84, abs_tol=0.02)
    assert_abs_close((8.0 / 15.0) * pref_o79 * 11.9706, +855.38, abs_tol=0.1)
    assert_abs_close((8.0 / 15.0) * pref_o79 * 11.9706 + (1.0 / 3.0) * pref_c79 * (-0.05420), +835.10, abs_tol=0.1)
    assert_abs_close((8.0 / 15.0) * pref_o81 * 11.9706 + (1.0 / 3.0) * pref_c81 * (-0.05420), +900.19, abs_tol=0.1)
    assert_abs_close(-0.4 * pref_q79 * 11.9706, -352.15, abs_tol=0.1)
    assert_abs_close(-0.4 * pref_q81 * 11.9706, -294.77, abs_tol=0.1)
    # Multi-kilotesla pure Fermi-contact field in 79Br6+ (4s ^2S_1/2)
    b_hf_6 = (2 * CD.mu_0 / 3) * mu_b * 32.2698 / (A0**3)
    assert b_hf_6 > 1690.0
    assert_abs_close(b_hf_6, +1691.92, abs_tol=0.1)
    assert_abs_close(pref_c79 * 32.2698, +36221.13, abs_tol=1.0)

    # London dispersion surge (143.6 Ha a0^6), electronegativity, hardness, Van Vleck (>20,000 K & >1000 K), Langevin
    assert_abs_close(0.75 * (NIST["Br_I1"].value / HA) * 21.0**2, 143.6, abs_tol=0.3)
    assert_abs_close((NIST["Br_I1"].value + NIST["Br_EA"].value) / 2, 7.589, abs_tol=0.001)
    assert_abs_close((NIST["Br_I1"].value - NIST["Br_EA"].value) / 2, 4.225, abs_tol=0.001)
    hc_kb = CD.h_planck * CD.c_light * 100.0 / CD.k_b
    t_vv_18 = 75630.0 * hc_kb / 4.7385
    t_vv_0 = 3685.24 * hc_kb / 4.7385
    assert t_vv_18 > 20000.0 and t_vv_0 > 1000.0
    assert_abs_close(t_vv_18, 22964.0, abs_tol=1.5)
    assert_abs_close(t_vv_0, 1119.0, abs_tol=0.3)

    # Six-shell Langevin diamagnetism (including 18-element Br17+ < -2.0 and Kr-like Br-)
    for sr2, chi_cgs in (
        (0.28328, -0.22),
        (0.78823, -0.62),
        (2.50275, -1.98),
        (7.20765, -5.71),
        (12.46737, -9.87),
        (53.44328, -42.33),
    ):
        chi_si = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6 * CD.me) * sr2 * A0**2
        assert_abs_close(chi_si / (4 * math.pi) * 1e12, chi_cgs, abs_tol=0.01)


def test_dimers_hypervalent_alkali_empty_core_sos_proof_and_cmca_immm_br() -> None:
    """Br2/HBr/BrF3/BrF5/BrO4-/NaBr/KBr, z=17 & z=7 shifted/unshifted SoS proofs, Cmca & Immm Br."""
    _, _, ha79, _ = _br79()
    m79 = 78.918337574 * CD.u_amu
    m81 = 80.9162906 * CD.u_amu
    m1h = 1.007825032 * CD.u_amu
    m2d = 2.014101778 * CD.u_amu
    m16o = 15.994914619 * CD.u_amu
    m19f = 18.998403162 * CD.u_amu

    # Br2 isotopologues & HBr / DBr rigid rotors
    assert_abs_close(rotor_cm(CD, (m79 / 2) * (2.2810e-10) ** 2), 0.08211, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m79 * m81 / (m79 + m81)) * (2.2810e-10) ** 2), 0.08110, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m81 / 2) * (2.2810e-10) ** 2), 0.08008, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m79 * m1h / (m79 + m1h)) * (1.4144e-10) ** 2), 8.4679, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m81 * m1h / (m81 + m1h)) * (1.4144e-10) ** 2), 8.4653, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m79 * m2d / (m79 + m2d)) * (1.4144e-10) ** 2), 4.2906, abs_tol=5e-4)
    # Partial ionicity of HBr (12.17%)
    debye_cm = 1e-21 / CD.c_light
    assert_abs_close(0.827 / (CD.e_charge * 1.4144e-10 / debye_cm), 0.1217, abs_tol=5e-4)

    # T-shaped BrF3 (C_2v, 86.2 deg), square-pyramidal BrF5 (C_4v, 84.8 deg), T_d BrO4-
    r_eq, r_ax, th3 = 1.721e-10, 1.810e-10, math.radians(86.2)
    z_f3 = (m19f * r_eq + 2 * m19f * r_ax * math.cos(th3)) / (m79 + 3 * m19f)
    iz_3 = 2 * m19f * (r_ax * math.sin(th3)) ** 2
    ix_3 = (
        m79 * z_f3**2
        + m19f * (r_eq - z_f3) ** 2
        + 2 * m19f * (r_ax * math.cos(th3) - z_f3) ** 2
    )
    assert_abs_close(rotor_cm(CD, ix_3), 0.36171, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, iz_3), 0.13602, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, ix_3 + iz_3), 0.09885, abs_tol=5e-5)

    r_ax5, r_eq5, th5 = 1.689e-10, 1.774e-10, math.radians(84.8)
    z_f5 = (m19f * r_ax5 + 4 * m19f * r_eq5 * math.cos(th5)) / (m79 + 5 * m19f)
    ic_5 = 4 * m19f * (r_eq5 * math.sin(th5)) ** 2
    ib_5 = (
        m79 * z_f5**2
        + m19f * (r_ax5 - z_f5) ** 2
        + 4 * m19f * (r_eq5 * math.cos(th5) - z_f5) ** 2
        + 2 * m19f * (r_eq5 * math.sin(th5)) ** 2
    )
    assert_abs_close(rotor_cm(CD, ib_5), 0.10312, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, ic_5), 0.07107, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (8.0 / 3.0) * m16o * (1.61e-10) ** 2), 0.15247, abs_tol=5e-5)

    # Rock-salt NaBr & KBr Madelung energies (alpha_M = 1.747565)
    ke2_ev_a = CD.e_charge / (4 * math.pi * EPS0) * 1e10
    assert_abs_close(1.747565 * ke2_ev_a / (5.973 / 2), 8.426, abs_tol=0.002)
    assert_abs_close(1.747565 * ke2_ev_a / (6.598 / 2), 7.628, abs_tol=0.002)

    # (A) z=17 Argon-core breakdown
    i_sum_17 = sum(NIST[f"Br_I{k}"].value for k in range(1, 18))
    assert_abs_close(i_sum_17, 4099.683, abs_tol=0.1)
    for rc, rs_p, ecoh_p, b_p, ef_p in (
        (0.7458, 0.823, -1936.268, 17200.29, 74.06),
        (1.0483, 1.070, -2386.907, 6389.15, 43.79),
    ):
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 17, MADELUNG_FCC), 0.4, 4.0)
        energy = empty_core(rs, rc, 17, MADELUNG_FCC)
        ecoh = -i_sum_17 - 17.0 * energy * ha79
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 17, MADELUNG_FCC))
        fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * ha79
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.3)
        assert_abs_close(modulus, b_p, abs_tol=3.0)
        assert_abs_close(fermi, ef_p, abs_tol=0.05)

    # (B) z=7 Closed-3d^10 core (Br7+ core vs I1..I7 = 366.073 eV) -> global unbinding at r_c^(28) = 1.0147 a0!
    i_sum_7 = sum(NIST[f"Br_I{k}"].value for k in range(1, 8))
    assert_abs_close(i_sum_7, 366.073, abs_tol=0.02)
    for rc, mad, rs_p, a_p, ecoh_p, b_p, ef_p in (
        (0.6305, MADELUNG_FCC, 1.047, 2.712, +32.207, 3497.64, 45.71),
        (1.0147, MADELUNG_FCC, 1.445, 3.744, -62.777, 1070.17, 23.99),
        (1.0147, MADELUNG_BCC, 1.445, 3.744, -62.750, 1070.38, 23.99),
        (1.0147, MADELUNG_SC, 1.459, 3.780, -70.367, 1011.98, 23.53),
        (1.2392, MADELUNG_FCC, 1.684, 4.361, -100.692, 603.24, 17.68),
        (1.2610, MADELUNG_FCC, 1.707, 4.421, -103.889, 572.76, 17.20),
    ):
        rs = brent(lambda radius, rc=rc, mad=mad: empty_core_prime(radius, rc, 7, mad), 0.5, 6.0)
        energy = empty_core(rs, rc, 7, mad)
        ecoh = -i_sum_7 - 7.0 * energy * ha79
        v_at = (4.0 * math.pi / 3.0) * 7.0 * ((rs * A0 * 1e10) ** 3)
        a_fcc = (4.0 * v_at) ** (1.0 / 3.0)
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 7, mad))
        fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * ha79
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(a_fcc, a_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.05)
        assert_abs_close(modulus, b_p, abs_tol=0.5)
        assert_abs_close(fermi, ef_p, abs_tol=0.02)

    # Exact shifted & unshifted algebraic positive SoS proofs of global z=7 unbinding at r_c^(28) = 1.0147 a0!
    for rs in (0.1, 0.5, 1.0, 1.25, 1.40, 1.445, 5.0, 10.0):
        p_sh = 1.615450 * rs**3 - 3.736441 * rs**2 + 1.104951 * rs + 1.544420
        p_sh_sos = (
            1.615450 * rs * (rs - 1.40) ** 2
            + 0.786819 * (rs - 1.40) ** 2
            + 0.141762 * rs
            + 0.002255
        )
        assert_abs_close(p_sh, p_sh_sos, abs_tol=1e-4)
        assert p_sh_sos > 0.002

        p_un = 1.865450 * rs**3 - 3.736441 * rs**2 + 1.104951 * rs + 1.544420
        p_un_sos = (
            1.865450 * rs * (rs - 1.25) ** 2
            + 0.927184 * (rs - 1.25) ** 2
            + 0.508145 * rs
            + 0.095695
        )
        assert_abs_close(p_un, p_un_sos, abs_tol=1e-4)
        assert p_un_sos > 0.095

        ecoh_rs = -i_sum_7 - 7.0 * empty_core(rs, 1.0147, 7, MADELUNG_FCC) * ha79
        assert ecoh_rs < -47.62  # Globally unbound by > 47.62 eV/atom!

    # Ambient liquid Br2 (298 K), orthorhombic Cmca Br2 (5 K), and 80 GPa superconducting Immm Br-II
    m_nat = 79.904 * CD.u_amu
    v_liq = m_nat / 3102.8
    rs_liq = (3.0 / (4.0 * math.pi * (7.0 / v_liq))) ** (1.0 / 3.0) / A0
    assert_abs_close(v_liq * 1e30, 42.763, abs_tol=0.01)
    assert_abs_close(rs_liq, 2.143, abs_tol=0.002)

    v_cmca = (6.567e-10 * 4.468e-10 * 8.694e-10) / 8.0
    rho_cmca = m_nat / v_cmca
    rs_cmca = (3.0 / (4.0 * math.pi * (7.0 / v_cmca))) ** (1.0 / 3.0) / A0
    assert_abs_close(v_cmca * 1e30, 31.887, abs_tol=0.005)
    assert_abs_close(rho_cmca, 4161.1, abs_tol=1.0)
    assert_abs_close(rs_cmca, 1.943, abs_tol=0.001)

    v_immm = 15.31e-30
    rs_immm = (3.0 / (4.0 * math.pi * (7.0 / v_immm))) ** (1.0 / 3.0) / A0
    ef_immm = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs_immm**2 * HA
    assert_abs_close(rs_immm, 1.522, abs_tol=0.002)
    assert_abs_close(ef_immm, 21.64, abs_tol=0.03)
