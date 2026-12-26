"""Closed-form and numerical checks for papers/atoms/dst-036krypton.tex.

Recomputes the scale bounds (even perfect-square Z=36=6^2, Z^2=1296, Z^3=46656,
bare 84Kr M/m_e = 152925.45, 86Kr M/m_e = 156569.61, 83Kr M/m_e = 151107.35,
FIRST sub-1.50 pm Bohr radius [1.46995 pm], Dirac 1s_1/2 binding [17948.064 eV],
FIRST >13 keV hard X-ray Lyman-alpha doublet [13.5207/13.4412 keV,
0.09170/0.09224 nm], 79.4953 eV [641172.8 cm^-1] 2p splitting, FIRST >3 keV
ell_C 2s-2p shift [3088.14 eV, dE1s = 37057.6 eV, 210.16%], nonperturbative
Temple--Weinstein floors [1159.67 eV at ell_C, 21.7828 eV at r_cl], relativistic
kinetic ceiling 4/(36 alpha) = 15.2262, and -1.639317 MeV Herbst--Salpeter floor),
36-charge spherical polyhedra (D_6d, D_9d, D_12h, D_18d [+38.42% non-bipyramid
breach, kappa = -4.4578e-3], and 102-pair D_34h delivering the FIRST triple-shell
j=1,2,3 negative-time breach [d_3 x_* = 0.541295 < 0.545772, Omega_E = -0.004689]
and -27.44% global curvature softening), Hylleraas Kr XXXV rational witnesses
(-1273.655596 Ha, FIRST >+5 eV 2^3P < 2^1S crossing [+5.022 eV], FIRST
all-sub-0.10 nm w/i/f X-ray triplet [0.0964/0.0966/0.0969 nm]), cationic 3:2:1:0
Pauli ladders (n=3 and n=4) and Kr2+ 0:0:1 selective 1S0 CI, quintuple shell
cliffs, double sub-microsecond 2p M1 lifetimes ([Kr XXXII] 0.91 us, [Kr XXVIII]
0.636 us), 21-element sub-0.10 ms Cl-like [Kr XX] (85472.78 cm^-1, 0.0891 ms),
zero-parameter 2x2 intermediate coupling in Kr III (0-1 = 761.68 vs obs 764.3
cm^-1, -0.34%), Kr II 1.8622 um doublet (4967.22 vs obs 5370.1 cm^-1, tau =
0.3591 s), Kr XVIII quantum defects, high-spin 83Kr (I=9/2^+, mu_I < 0, Q > 0)
hyperfine structure (FIRST >2 kT valence-4s contact field +2064.12 T in Kr7+ and
6-stage positive-to-neutral quadrupole sign law), six-stage cationic 3p^n and
FIRST positive-to-neutral 6-stage Period-4 Pauli--Stark sign law (+,-,0,+,-,0),
six-shell Langevin diamagnetism (19-element Kr18+ [-1.84], neutral Kr [-31.31],
isoelectronic Rb+ [-25.21]), four-regime Van Vleck magnetism (FIRST >25,000 K
peak 25953 K in Kr19+), STP refractivity (4.1977e-4) and doubled London
dispersion (108.65 Ha a0^6, 2.04x Ar), Kr2/Kr2+/KrH+/KrF2/HKrF rotors (isotope-
mass-invariant B_e(KrF2) = 0.12433 cm^-1), zero-parameter z=18 Ar-core breakdown
vs z=8 closed-3d^10 global metallic unbinding + exact shifted and unshifted
positive sum-of-squares proofs (E_coh < -87.08 eV/atom globally, peak -95.608
eV/atom at r_s* = 1.323 a0, closing Period 4), and fcc solid Kr (a = 5.6459 A,
London cohesion 115.88 meV/atom, FIRST sub-0.10 de Boer parameter 0.0941).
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
MADELUNG_FCC = 1.79174723
MADELUNG_BCC = 1.79185851
MADELUNG_SC = 1.76011888
CM_TO_EV = CD.h_planck * CD.c_light * 100.0 / CD.e_charge
EPS0 = 1.0 / (CD.mu_0 * CD.c_light**2)


def _kr84() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for dominant bare ``⁸⁴Kr`` (56.987%)."""
    binding = sum(NIST[f"Kr_I{stage}"].value for stage in range(1, 37))
    return bare_nucleus(CD, 83.91149773, 36, binding)


def _kr86() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for neutron-magic bare ``⁸⁶Kr`` (17.279%)."""
    binding = sum(NIST[f"Kr_I{stage}"].value for stage in range(1, 37))
    return bare_nucleus(CD, 85.9106107, 36, binding)


def _kr83() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for high-spin bare ``⁸³Kr`` (11.500%)."""
    binding = sum(NIST[f"Kr_I{stage}"].value for stage in range(1, 37))
    return bare_nucleus(CD, 82.9141265, 36, binding)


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


def _d6d_36() -> list[float]:
    """Six-tier hexagonal antiprism stack D_6d (6 x 6 = 36)."""
    pts = (
        _ring(0.84981768, 6, 0.0)
        + _ring(0.48591218, 6, math.pi / 6.0)
        + _ring(0.17371186, 6, 0.0)
        + _ring(-0.17371186, 6, math.pi / 6.0)
        + _ring(-0.48591218, 6, 0.0)
        + _ring(-0.84981768, 6, math.pi / 6.0)
    )
    assert len(pts) == 36
    return pair_lengths(pts)


def _d9d_36() -> list[float]:
    """Four-tier nonagonal antiprism stack D_9d (4 x 9 = 36)."""
    pts = (
        _ring(0.75880596, 9, 0.0)
        + _ring(0.25477881, 9, math.pi / 9.0)
        + _ring(-0.25477881, 9, 0.0)
        + _ring(-0.75880596, 9, math.pi / 9.0)
    )
    assert len(pts) == 36
    return pair_lengths(pts)


def _d12h_36() -> list[float]:
    """Three-tier dodecagonal stack D_12h (3 x 12 = 36)."""
    pts = (
        _ring(0.65753526, 12, 0.0)
        + _ring(0.0, 12, math.pi / 12.0)
        + _ring(-0.65753526, 12, 0.0)
    )
    assert len(pts) == 36
    return pair_lengths(pts)


def _d18d_36() -> list[float]:
    """Octadecagonal antiprism D_18d (18 + 18 = 36)."""
    pts = _ring(0.45898949, 18, 0.0) + _ring(-0.45898949, 18, math.pi / 18.0)
    assert len(pts) == 36
    return pair_lengths(pts)


def test_kr84_86_83_scale_bounds_sub150pm_13kev_lya_3kev_shift_and_1639kev_hs() -> None:
    """Bare 84,86,83Kr, sub-1.50 pm Bohr, >13 keV Ly-a, >3 keV ell_C shift, -1.639 MeV HS."""
    ratio84, eta84, ha84, ry84 = _kr84()
    ratio86, eta86, _, _ = _kr86()
    ratio83, eta83, _, _ = _kr83()
    assert 36**2 == 1296 and 36**3 == 46656
    assert_abs_close(ratio84, 152925.45, abs_tol=0.05)
    assert_abs_close(eta84, 0.9999934609, abs_tol=5e-11)
    assert_abs_close(ha84, 27.211208, abs_tol=5e-7)
    assert_abs_close(ry84, 13.605604, abs_tol=5e-7)
    assert_abs_close(ratio86, 156569.61, abs_tol=0.05)
    assert_abs_close(ratio83, 151107.35, abs_tol=0.05)
    bohr_pm = (A0 * 1e12 / eta84) / 36
    assert bohr_pm < 1.50  # FIRST sub-1.50 pm hydrogen-like Bohr radius!
    assert_abs_close(bohr_pm, 1.46995, abs_tol=5e-6)
    b1s_nr = 1296 * ry84
    assert_abs_close(-b1s_nr, -17632.86298, abs_tol=5e-5)

    # Relativistic kinetic ceiling 4/(36 alpha) = 15.2262 (half of Ar's 30.4524)
    rel_ceil = 4 / (36 * CD.alpha)
    assert_abs_close(rel_ceil, 15.2262, abs_tol=5e-5)

    # FIRST >3 keV ell_C 2s-2p shift (3088.14 eV; dE1s = 37057.6 eV, 210.16%), r_cl, ell_Q
    d1, split = hydrogenic_shifts(ry84, eta84, 36, CD.alpha)
    assert d1 / b1s_nr > 2.10 and split > 3000.0
    assert_abs_close(d1 / b1s_nr, 2.1016, abs_tol=5e-5)
    assert_abs_close(d1, 37057.6, abs_tol=0.2)
    assert_abs_close(split, 3088.14, abs_tol=0.05)

    d1, split = hydrogenic_shifts(ry84, eta84, 36, CD.alpha**2)
    assert_abs_close(d1, 270.423, abs_tol=0.002)
    assert_abs_close(split, 22.535, abs_tol=5e-4)

    d1, split = hydrogenic_shifts(ry84, eta84, 36, CD.lambda_q)
    assert_abs_close(d1, 1.325e-19, abs_tol=0.002e-19)
    assert_abs_close(split, 1.104e-20, abs_tol=0.002e-20)

    # Nonperturbative Temple--Weinstein floor (1159.67 eV at ell_C, 21.7828 eV at r_cl)
    pw_c, lb_c = comparison_lower(b1s_nr, 36, eta84, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 36, eta84, CD.alpha**2)
    assert lb_r > 21.7 and lb_c > 1159.0
    assert_abs_close(pw_c, 0.169876, abs_tol=5e-6)
    assert_abs_close(lb_c, 1159.67, abs_tol=0.02)
    assert_abs_close(pw_r, 1.239646e-3, abs_tol=5e-7)
    assert_abs_close(lb_r, 21.7828, abs_tol=2e-4)

    # Dirac 1s_1/2, 79.495 eV 2p doublet, and FIRST >13 keV Lyman-alpha doublet!
    b1 = dirac_binding(CD, 36, eta84, 1, 0.5)
    b1_86 = dirac_binding(CD, 36, eta86, 1, 0.5)
    b1_83 = dirac_binding(CD, 36, eta83, 1, 0.5)
    b2s = dirac_binding(CD, 36, eta84, 2, 0.5)
    b2p = dirac_binding(CD, 36, eta84, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert (b1 - b2p) > 13500.0 and (b1 - b2s) > 13400.0
    assert_abs_close(b1, 17948.064336, abs_tol=5e-6)
    assert_abs_close((b1_86 - b1) * 1000, 2.732, abs_tol=0.002)
    assert_abs_close((b1 - b1_83) * 1000, 1.412, abs_tol=0.002)
    assert_abs_close(b1 - NIST["Kr_I36"].value, 11.8238, abs_tol=5e-4)
    assert lb_r > (b1 - NIST["Kr_I36"].value)
    assert_abs_close(b2s, 4506.89108, abs_tol=5e-5)
    assert_abs_close(b2p, 4427.39579, abs_tol=5e-5)
    assert_abs_close(b2s - b2p, 79.49529, abs_tol=5e-5)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 641172.8, abs_tol=0.2)
    assert_abs_close((b1 - b2p) / 1000.0, 13.5207, abs_tol=2e-4)
    assert_abs_close((b1 - b2s) / 1000.0, 13.4412, abs_tol=2e-4)
    assert_abs_close(hc / (b1 - b2p), 0.09170, abs_tol=5e-6)
    assert_abs_close(hc / (b1 - b2s), 0.09224, abs_tol=5e-6)

    # -1.639317 MeV Herbst--Salpeter multi-electron floor
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1 - math.sqrt(1 - (math.pi * 36 * CD.alpha / 2) ** 2))
    assert_abs_close(hs_1, -45536.58, abs_tol=0.02)
    assert_abs_close(36 * hs_1 / 1000, -1639.317, abs_tol=0.002)


def test_thirty_six_charge_polyhedra_d18d_and_d34h_first_triple_shell_102_pair_breach() -> None:
    """36-charge polyhedra: D_18d +38.42% breach & D_34h FIRST triple-shell (102-pair) breach!"""
    d6d_len = _d6d_36()
    d9d_len = _d9d_36()
    d12h_len = _d12h_36()
    d18d_len = _d18d_36()
    d34_grp = bipyramid_chords(34)

    assert sum(mult for mult, _ in d34_grp) == 630

    len_specs = {
        "D6d": (d6d_len, 14.72386, 1.09901, 0.57926, -171.85389, 42.394),
        "D9d": (d9d_len, 14.82701, 1.09968, 0.48994, -171.85894, 42.215),
        "D12h": (d12h_len, 15.08925, 1.09941, 0.42877, -171.87032, 41.721),
        "D18d": (d18d_len, 16.12263, 1.08918, 0.33607, -171.96618, 39.787),
    }
    r_null = channel_null_radius(1.0, 0)
    for name, (lengths, c_exp, x_exp, d_exp, v_exp, c2_exp) in len_specs.items():
        assert len(lengths) == 630
        root, energy, curv, short = breathing_lengths(lengths, 36, left=0.80, right=1.30)
        assert_abs_close(coulomb_lengths(lengths) / 36, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.003)
        if name == "D9d":
            assert_abs_close((r_null - short) / r_null, 0.1023, abs_tol=3e-4)
            assert_abs_close(channel_omega(1.0, short), -0.061916, abs_tol=5e-6)
        if name == "D12h":
            assert_abs_close((r_null - short) / r_null, 0.2144, abs_tol=3e-4)
            assert_abs_close(channel_omega(1.0, short), -0.139576, abs_tol=5e-6)
        if name == "D18d":
            pen_18 = (r_null - short) / r_null
            om_18 = channel_omega(1.0, short)
            kap_18 = float(kappa(channel_beta(1.0, short)))
            assert pen_18 > 0.38 and kap_18 < -4.4e-3
            assert_abs_close(pen_18, 0.3842, abs_tol=3e-4)
            assert_abs_close(om_18, -0.282751, abs_tol=5e-6)
            assert_abs_close(kap_18, -4.4578e-3, abs_tol=5e-7)

    # Tetratriacontagonal bipyramid D_34h: FIRST triple-shell (j=1,2,3 -> 102 pairs!) breach!
    root_34, e_34, curv_34, short_34 = breathing_groups(d34_grp, 36, left=0.80, right=1.30)
    assert_abs_close(coulomb_groups(d34_grp) / 36, 20.01296, abs_tol=5e-5)
    assert root_34 < 0.99
    assert_abs_close(root_34, 0.98898, abs_tol=5e-5)
    assert_abs_close(short_34, 0.182503, abs_tol=5e-5)
    assert_abs_close(e_34, -173.22980, abs_tol=5e-5)
    assert_abs_close(curv_34, 30.807, abs_tol=0.003)
    assert (42.457 - curv_34) / 42.457 > 0.27  # -27.44% global curvature softening!

    # Check all three breached shells j=1,2,3 and unbreached j=4
    d1_34 = 2.0 * math.sin(1.0 * math.pi / 34.0) * root_34
    d2_34 = 2.0 * math.sin(2.0 * math.pi / 34.0) * root_34
    d3_34 = 2.0 * math.sin(3.0 * math.pi / 34.0) * root_34
    d4_34 = 2.0 * math.sin(4.0 * math.pi / 34.0) * root_34
    assert d1_34 < r_null and d2_34 < r_null and d3_34 < r_null < d4_34  # 102 pairs inside!
    assert_abs_close(channel_omega(1.0, d1_34), -0.623140, abs_tol=5e-6)
    assert_abs_close(float(kappa(channel_beta(1.0, d1_34))), -2.2458e-2, abs_tol=5e-6)
    assert_abs_close(d2_34, 0.363449, abs_tol=5e-6)
    assert_abs_close(channel_omega(1.0, d2_34), -0.236718, abs_tol=5e-6)
    assert_abs_close(float(kappa(channel_beta(1.0, d2_34))), -2.8365e-3, abs_tol=5e-7)
    assert_abs_close(d3_34, 0.541295, abs_tol=5e-6)
    assert channel_beta(1.0, d3_34) > math.pi / 2
    assert channel_omega(1.0, d3_34) < 0.0 and float(kappa(channel_beta(1.0, d3_34))) < 0.0
    assert_abs_close(channel_omega(1.0, d3_34), -0.004689, abs_tol=5e-6)
    assert_abs_close(d4_34, 0.714522, abs_tol=5e-6)
    assert channel_omega(1.0, d4_34) > 0.0

    # Monotonic inversions across all negative-time pairs
    f_d6 = lambda x: energy_lengths(x, d6d_len, 36)
    f_d9 = lambda x: energy_lengths(x, d9d_len, 36)
    f_d12 = lambda x: energy_lengths(x, d12h_len, 36)
    f_d18 = lambda x: energy_lengths(x, d18d_len, 36)
    f_d34 = lambda x: energy_groups(x, d34_grp, 36)

    crossings = [
        (f_d6, f_d9, 2.20, 2.80, 2.51582),
        (f_d6, f_d12, 2.00, 2.50, 2.26042),
        (f_d6, f_d18, 1.55, 1.95, 1.75102),
        (f_d6, f_d34, 1.40, 1.65, 1.52877),
        (f_d9, f_d12, 1.90, 2.35, 2.13510),
        (f_d12, f_d18, 1.40, 1.70, 1.54093),
        (f_d18, f_d34, 1.35, 1.65, 1.50902),
    ]
    for f1, f2, lo, hi, x_exp in crossings:
        assert_abs_close(brent(lambda x: f1(x) - f2(x), lo, hi), x_exp, abs_tol=2e-4)


def test_hylleraas_witnesses_5ev_crossing_and_first_all_sub010nm_xray_triplet() -> None:
    """Kr XXXV rational Hylleraas witnesses (-1273.655596 Ha), >+5 eV crossing, all-sub-0.10 nm w/i/f."""
    ratio84, eta84, _, _ = _kr84()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4 * kinetic * overlap)

    e1 = scaled(1, 1, -571 / 8)
    e3 = scaled(8271963 / 8000000, 8201199 / 8000000, -587893427 / 8000000)
    e6 = scaled(951841 / 800000, 1125509 / 1000000, -264312483 / 3200000)
    assert_abs_close(e1, -1273.597656, abs_tol=5e-7)
    assert_abs_close(e3, -1273.653474, abs_tol=5e-7)
    assert_abs_close(e6, -1273.655596, abs_tol=5e-7)
    i35 = (-1296.0 / 2.0 - e6) * HA
    assert_abs_close(i35, 17024.956, abs_tol=0.002)
    mp_mev = (1 / ratio84) * 4.5008 * HA * 1000
    assert_abs_close(mp_mev, 0.8009, abs_tol=0.0005)
    assert_abs_close(i35 * eta84 - mp_mev / 1000, 17024.844, abs_tol=0.002)
    crossing_ev = (-801.75442 - (-801.93896)) * HA
    assert crossing_ev > 5.0  # FIRST >+5 eV 2^3P < 2^1S crossing!
    assert_abs_close(crossing_ev, 5.022, abs_tol=0.002)
    for excited, e_kev_exp, lam_exp in (
        (-800.79111, 12.8673, 0.0964),
        (-801.93896, 12.8360, 0.0966),
        (-803.27661, 12.7996, 0.0969),
    ):
        e_ev = (excited - e6) * HA
        assert hc / e_ev < 0.10  # FIRST all-sub-0.10 nm He-like w/i/f triplet!
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=2e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_secular_cliffs_coronal_ic_stark_hyperfine_refractivity_and_dispersion() -> None:
    """Pauli ladders, cliffs, 21-el [Kr XX], Kr III IC, Kr II, 6-stage Stark/quad, 83Kr HFS, Van Vleck."""
    _, _, ha84, _ = _kr84()
    # Cationic n=3 3:2:1:0 Pauli ladder and Kr20+ 0:0:1 reopening
    assert_abs_close((-85.19684 - secular_lower(-85.19684, -80.70975, 0.57636)) * ha84, 3.4005, abs_tol=5e-4)
    assert_abs_close((-123.18573 - secular_lower(-123.18573, -118.59308, 0.38424)) * ha84, 2.2366, abs_tol=5e-4)
    assert_abs_close((-159.31702 - secular_lower(-159.31702, -154.61880, 0.19212)) * ha84, 1.1032, abs_tol=5e-4)
    assert_abs_close((-224.74743 - secular_lower(-224.74743, -219.83807, 0.57636)) * ha84, 3.1216, abs_tol=5e-4)

    # Outer n=4 cationic 3:2:1:0 Pauli ladder and Kr2+ 0:0:1 selective ^1S_0 CI
    assert_abs_close((-2742.451453 - secular_lower(-2742.451453, -2741.110377, 0.05669)) * ha84, 1.1160, abs_tol=0.001)
    assert_abs_close((-2745.265594 - secular_lower(-2745.265594, -2743.958983, 0.03779)) * ha84, 0.7703, abs_tol=0.001)
    assert_abs_close((-2747.591120 - secular_lower(-2747.591120, -2746.320662, 0.01780)) * ha84, 0.3770, abs_tol=0.001)
    assert_abs_close((-2750.540711 - secular_lower(-2750.540711, -2749.344158, 0.04492)) * ha84, 0.9914, abs_tol=0.001)

    # Quintuple shell cliffs
    assert_abs_close(NIST["Kr_I35"].value / NIST["Kr_I34"].value, 4.2100, abs_tol=0.001)
    assert_abs_close(NIST["Kr_I27"].value / NIST["Kr_I26"].value, 2.4302, abs_tol=0.001)
    assert_abs_close(NIST["Kr_I19"].value / NIST["Kr_I18"].value, 1.2271, abs_tol=0.001)
    assert_abs_close(NIST["Kr_I9"].value / NIST["Kr_I8"].value, 1.8521, abs_tol=0.001)
    assert_abs_close(NIST["Kr_I7"].value / NIST["Kr_I6"].value, 1.3904, abs_tol=0.001)

    # Double sub-microsecond 2p M1 lifetimes ([Kr XXXII] & [Kr XXVIII]) and 21st-el sub-0.10 ms [Kr XX]
    sp_kr32 = 1.5 * 331203.95
    tau_kr32_us = 1e6 / (8.991e-12 * sp_kr32**3)
    assert tau_kr32_us < 1.0
    assert_abs_close(tau_kr32_us, 0.907, abs_tol=0.005)

    sp_kr28 = 1.5 * (298674.87 - 6 * 450.306)
    assert_abs_close(sp_kr28, 443959.5, abs_tol=0.3)
    tau_kr28_us = 1e6 / (1.7982e-11 * sp_kr28**3)
    assert tau_kr28_us < 0.7
    assert_abs_close(tau_kr28_us, 0.636, abs_tol=0.005)

    sp_kr20 = 1.5 * (57108.18 - 6 * 21.053)
    assert_abs_close(sp_kr20, 85472.78, abs_tol=0.05)
    tau_kr20_ms = 1e3 / (1.7982e-11 * sp_kr20**3)
    assert tau_kr20_ms < 0.10  # FIRST sub-0.10 ms Cl-like M1 lifetime!
    assert_abs_close(tau_kr20_ms, 0.0891, abs_tol=0.0005)

    # Zero-parameter 2x2 intermediate coupling in Kr III (4p^4 ^3P_{2,1,0})
    z_kr3 = 3696.28
    e_1d = 1.781 / CM_TO_EV
    e_1s = 3.442 / CM_TO_EV
    e_j2 = secular_lower(-0.5 * z_kr3, e_1d, 0.5 * z_kr3**2)
    e_j1 = +0.5 * z_kr3
    e_j0 = secular_lower(+1.0 * z_kr3, e_1s, 2.0 * z_kr3**2)
    assert_abs_close(e_j1 - e_j2, 4107.2, abs_tol=1.5)
    assert_abs_close(e_j0 - e_j1, 761.7, abs_tol=1.0)
    assert (e_j1 - e_j2) / (e_j0 - e_j1) > 5.3

    # Kr II (4p^5 ^2P^o_{3/2,1/2}) 1.8622 um line & 0.3591 s M1 lifetime
    sp_kr2 = 1.5 * (3313.13 - 6 * 0.275)
    assert_abs_close(sp_kr2, 4967.22, abs_tol=0.05)
    tau_kr2_obs = 1.0 / (1.7982e-11 * 5370.1**3)
    assert_abs_close(tau_kr2_obs, 0.3591, abs_tol=0.001)

    # Six-stage cationic 3p^n + FIRST positive-to-neutral 6-stage Period-4 Pauli--Stark (+,-,0,+,-,0)
    a2_kr23 = (0.0554 - 0.0336) / 3
    a2_kr22 = (0.0430 - 0.0642) / 3
    a2_kr20 = (0.0652 - 0.0469) / 3
    a2_kr19 = (0.0590 - 0.0781) / 3
    assert a2_kr23 > 0 > a2_kr22 and a2_kr20 > 0 > a2_kr19
    assert_abs_close(a2_kr23, +0.0072, abs_tol=5e-4)
    assert_abs_close(a2_kr22, -0.0071, abs_tol=5e-4)
    assert_abs_close(a2_kr20, +0.0061, abs_tol=5e-4)
    assert_abs_close(a2_kr19, -0.0064, abs_tol=5e-4)

    a2_kr5 = (5.772 - 3.916) / 3
    a2_kr4 = (5.771 - 7.691) / 3
    a2_kr2 = (11.899 - 10.121) / 3
    a2_kr1 = (15.759 - 17.369) / 3
    assert a2_kr5 > 0 > a2_kr4 and a2_kr2 > 0 > a2_kr1
    assert_abs_close(a2_kr5, +0.619, abs_tol=0.002)
    assert_abs_close(a2_kr4, -0.640, abs_tol=0.002)
    assert_abs_close(a2_kr2, +0.593, abs_tol=0.002)
    assert_abs_close(a2_kr1, -0.536, abs_tol=0.002)

    # Kr XVIII quantum defects (Z_c = 18)
    for (n_q, t_ha), qd_exp in (
        ((3, 23.46616), 0.373),
        ((4, 14.02731), 0.602),
        ((4, 13.14720), 0.490),
        ((4, 11.76174), 0.289),
        ((5, 8.31878), 0.587),
        ((5, 7.90318), 0.473),
    ):
        assert_abs_close(n_q - 18 / math.sqrt(2 * t_ha), qd_exp, abs_tol=5e-4)

    # High-spin 83Kr (I=9/2^+, mu_I=-0.970669 mu_N < 0, Q=+0.259 b > 0) HFS
    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2 * CD.mp)
    pref_c83 = (2 * CD.mu_0 / (3 * CD.h_planck)) * 2 * mu_b * (-0.970669 * mu_n / 4.5) / (A0**3) / 1e6
    pref_o83 = (CD.mu_0 / (4 * math.pi * CD.h_planck)) * 2 * mu_b * (-0.970669 * mu_n / 4.5) / (A0**3) / 1e6
    pref_q83 = (CD.e_charge**2 / (4 * math.pi * EPS0 * CD.h_planck)) * (0.259e-28) / (A0**3) / 1e6
    assert_abs_close(pref_c83, -172.415, abs_tol=0.02)
    assert_abs_close(pref_o83, -20.580, abs_tol=0.005)
    assert_abs_close(pref_q83, +60.856, abs_tol=0.01)

    # FIRST >2 kT valence-4s contact field in 83Kr7+ (4s ^2S_1/2)
    b_hf_7 = (2 * CD.mu_0 / 3) * mu_b * 39.3688 / (A0**3)
    assert b_hf_7 > 2000.0
    assert_abs_close(b_hf_7, +2064.12, abs_tol=0.1)
    assert_abs_close(pref_c83 * 39.3688, -6787.77, abs_tol=0.5)

    # Cationic 83Kr+ (4p^5 ^2P^o_3/2): positive 4-shell UHF contact density & negative B_3/2
    assert_abs_close((2 * CD.mu_0 / 3) * mu_b * (+0.20294) / (A0**3), +10.64, abs_tol=0.02)
    assert_abs_close((8.0 / 15.0) * pref_o83 * 16.9119, -185.63, abs_tol=0.05)
    assert_abs_close((8.0 / 15.0) * pref_o83 * 16.9119 + (1.0 / 3.0) * pref_c83 * (+0.20294), -197.29, abs_tol=0.05)
    assert_abs_close(-0.4 * pref_q83 * 16.9119, -411.68, abs_tol=0.1)

    # STP refractivity, doubled London dispersion (108.65 Ha a0^6), hardness, FIRST >25,000 K Van Vleck, Langevin
    n_stp = 101325.0 / (CD.k_b * 273.15)
    assert_abs_close(2.0 * math.pi * n_stp * 16.78 * (A0**3), 4.1977e-4, abs_tol=2e-7)
    c6_kr = 0.75 * (NIST["Kr_I1"].value / HA) * 16.78**2
    assert_abs_close(c6_kr, 108.65, abs_tol=0.05)
    assert_abs_close(NIST["Kr_I1"].value / 2.0, 7.000, abs_tol=0.001)

    hc_kb = CD.h_planck * CD.c_light * 100.0 / CD.k_b
    t_vv_19 = 85472.78 * hc_kb / 4.7385
    t_vv_1 = 5370.1 * hc_kb / 4.7385
    assert t_vv_19 > 25000.0  # FIRST >25,000 K Van Vleck peak!
    assert_abs_close(t_vv_19, 25953.0, abs_tol=2.0)
    assert_abs_close(t_vv_1, 1630.6, abs_tol=0.3)

    # Six-shell Langevin diamagnetism (19-element Kr18+, neutral Kr, and isoelectronic Rb+)
    for sr2, chi_cgs in (
        (0.26568, -0.21),
        (0.73664, -0.58),
        (2.32093, -1.84),
        (6.48069, -5.13),
        (11.00548, -8.72),
        (39.52937, -31.31),
        (31.82953, -25.21),
    ):
        chi_si = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6 * CD.me) * sr2 * A0**2
        assert_abs_close(chi_si / (4 * math.pi) * 1e12, chi_cgs, abs_tol=0.01)


def test_kr2_molecules_empty_core_z8_sos_proof_fcc_solid_and_sub010_de_boer() -> None:
    """Kr2/Kr2+/KrH+/KrF2/HKrF rotors, z=18 & z=8 shifted/unshifted SoS proofs, fcc Kr & de Boer."""
    _, _, ha84, _ = _kr84()
    m84 = 83.91149773 * CD.u_amu
    m86 = 85.9106107 * CD.u_amu
    m1h = 1.007825032 * CD.u_amu
    m19f = 18.998403162 * CD.u_amu

    # Molecular rigid-rotor constants B_e (cm^-1)
    assert_abs_close(rotor_cm(CD, (m84 / 2) * (4.017e-10) ** 2), 0.02490, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m84 / 2) * (2.487e-10) ** 2), 0.06496, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m84 * m1h / (m84 + m1h)) * (1.4212e-10) ** 2), 8.3808, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m86 * m1h / (m86 + m1h)) * (1.4212e-10) ** 2), 8.3785, abs_tol=5e-4)
    # Linear D_inf_h KrF2: strictly independent of Kr isotope mass!
    assert_abs_close(rotor_cm(CD, 2.0 * m19f * (1.889e-10) ** 2), 0.12433, abs_tol=5e-5)
    # Linear HKrF (R_HKr = 1.34 A, R_KrF = 2.02 A)
    x_cm = (-m1h * 1.34e-10 + m19f * 2.02e-10) / (m1h + m84 + m19f)
    i_hkrf = m1h * (-1.34e-10 - x_cm) ** 2 + m84 * x_cm**2 + m19f * (2.02e-10 - x_cm) ** 2
    assert_abs_close(rotor_cm(CD, i_hkrf), 0.25489, abs_tol=5e-5)

    # (A) z=18 Argon-core breakdown
    i_sum_18 = sum(NIST[f"Kr_I{k}"].value for k in range(1, 19))
    assert_abs_close(i_sum_18, 4762.159, abs_tol=0.1)
    for rc, rs_p, ecoh_p, b_p, ef_p in (
        (0.7182, 0.782, -2273.511, 21676.38, 81.85),
        (1.0082, 1.015, -2786.922, 8136.52, 48.64),
    ):
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 18, MADELUNG_FCC), 0.4, 4.0)
        energy = empty_core(rs, rc, 18, MADELUNG_FCC)
        ecoh = -i_sum_18 - 18.0 * energy * ha84
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 18, MADELUNG_FCC))
        fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * ha84
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.3)
        assert_abs_close(modulus, b_p, abs_tol=3.0)
        assert_abs_close(fermi, ef_p, abs_tol=0.05)

    # (B) z=8 Closed-3d^10 core (Kr8+ core vs I1..I8 = 503.159 eV) -> global unbinding closing Period 4!
    i_sum_8 = sum(NIST[f"Kr_I{k}"].value for k in range(1, 9))
    assert_abs_close(i_sum_8, 503.159, abs_tol=0.02)
    for rc, mad, rs_p, a_p, ecoh_p, b_p, ef_p in (
        (0.5925, MADELUNG_FCC, 0.955, 2.586, +33.726, 5434.43, 54.96),
        (0.9622, MADELUNG_FCC, 1.323, 3.583, -95.608, 1642.65, 28.63),
        (0.9622, MADELUNG_BCC, 1.323, 3.583, -95.571, 1642.98, 28.63),
        (0.9622, MADELUNG_SC, 1.336, 3.618, -105.966, 1552.08, 28.07),
        (1.1739, MADELUNG_FCC, 1.539, 4.168, -146.221, 930.54, 21.15),
        (1.1850, MADELUNG_FCC, 1.550, 4.199, -148.526, 905.14, 20.85),
    ):
        rs = brent(lambda radius, rc=rc, mad=mad: empty_core_prime(radius, rc, 8, mad), 0.5, 6.0)
        energy = empty_core(rs, rc, 8, mad)
        ecoh = -i_sum_8 - 8.0 * energy * ha84
        v_at = (4.0 * math.pi / 3.0) * 8.0 * ((rs * A0 * 1e10) ** 3)
        a_fcc = (4.0 * v_at) ** (1.0 / 3.0)
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 8, mad))
        fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * ha84
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(a_fcc, a_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.05)
        assert_abs_close(modulus, b_p, abs_tol=0.5)
        assert_abs_close(fermi, ef_p, abs_tol=0.02)

    # Exact shifted & unshifted algebraic positive SoS proofs of global z=8 unbinding at r_c^(28) = 0.9622 a0!
    for rs in (0.1, 0.5, 1.0, 1.10, 1.30, 1.323, 5.0, 10.0):
        p_sh = 1.854950 * rs**3 - 4.041661 * rs**2 + 1.104950 * rs + 1.388742
        p_sh_sos = (
            1.854950 * rs * (rs - 1.30) ** 2
            + 0.781209 * (rs - 1.30) ** 2
            + 0.001228 * rs
            + 0.068499
        )
        assert_abs_close(p_sh, p_sh_sos, abs_tol=1e-4)
        assert p_sh_sos > 0.068

        p_un = 2.254950 * rs**3 - 4.041661 * rs**2 + 1.104950 * rs + 1.388742
        p_un_sos = (
            2.254950 * rs * (rs - 1.10) ** 2
            + 0.919229 * (rs - 1.10) ** 2
            + 0.398764 * rs
            + 0.276475
        )
        assert_abs_close(p_un, p_un_sos, abs_tol=1e-4)
        assert p_un_sos > 0.276

        ecoh_rs = -i_sum_8 - 8.0 * empty_core(rs, 0.9622, 8, MADELUNG_FCC) * ha84
        assert ecoh_rs < -87.08  # Globally unbound by > 87.08 eV/atom!

    # fcc solid Kr (4.2 K, a = 5.6459 A), London fcc cohesion (115.88 meV/atom), & FIRST sub-0.10 de Boer!
    a_kr = 5.6459e-10
    r_nn = a_kr / math.sqrt(2.0)
    v_at_fcc = a_kr**3 / 4.0
    m_nat = 83.798 * CD.u_amu
    rho_fcc = m_nat / v_at_fcc / 1000.0  # g/cm^3
    rs_fcc = (3.0 / (4.0 * math.pi * (8.0 / v_at_fcc))) ** (1.0 / 3.0) / A0
    assert_abs_close(r_nn * 1e10, 3.9923, abs_tol=5e-4)
    assert_abs_close(v_at_fcc * 1e30, 44.992, abs_tol=0.005)
    assert_abs_close(rho_fcc, 3.093, abs_tol=0.002)
    assert_abs_close(rs_fcc, 2.085, abs_tol=0.002)

    c6_kr = 0.75 * (NIST["Kr_I1"].value / HA) * 16.78**2
    e_fcc_mev = 0.5 * 14.45392 * c6_kr / ((r_nn / A0) ** 6) * HA * 1000.0
    assert_abs_close(e_fcc_mev, 115.88, abs_tol=0.1)

    sigma_kr = 4.017e-10 / (2.0 ** (1.0 / 6.0))
    de_j = 139.8 * CM_TO_EV * CD.e_charge
    de_boer = CD.h_planck / (sigma_kr * math.sqrt(m84 * de_j))
    assert de_boer < 0.10  # FIRST sub-0.10 Group-18 de Boer parameter!
    assert_abs_close(de_boer, 0.0941, abs_tol=5e-4)
    de_boer_86 = CD.h_planck / (sigma_kr * math.sqrt(m86 * de_j))
    assert_abs_close(de_boer_86, 0.0930, abs_tol=5e-4)
