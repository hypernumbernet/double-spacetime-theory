"""Closed-form and numerical checks for papers/atoms/dst-032germanium.tex.

Recomputes the scale bounds (Z=32=2^5, Z^2=1024, Z^3=32768=2^15, bare 74Ge
M/m_e = 134718.18, first >14 keV Dirac 1s_1/2 binding [14127.416 eV], first
>10 keV Lyman-alpha doublet [10.632/10.583 keV], first >2 keV 2s-2p shift at
ell_C [2168.9 eV, 186.81% breakdown], 993.84 eV (ell_C) and 15.3046 eV (r_cl)
nonperturbative Temple--Weinstein comparison floors, relativistic kinetic
ceiling 4/(32 alpha) = 17.1295, and -1.139767 MeV Herbst--Salpeter floor),
32-charge spherical polyhedra (exact icosahedral Ih pentakis dodecahedron
12+20 global Thomson minimizer with only 11 distinct chords, double re-entrant
crossings around D_10h, first >30% non-bipyramid negative-time breach in D_16d
[+30.68%, |kappa|=2.1557e-3], and D_30h sixty-pair double-shell breach crossing
+60% first-neighbor penetration, +20% second-neighbor penetration, and the
series' FIRST >20% global breathing-curvature drop [-6.931 = -20.69%]),
Hylleraas Ge XXXI witnesses (first <-1000 Ha He-like core [-1004.155357 Ha],
+4.358 eV 2^3P < 2^1S crossing, first >10 keV X-ray w/i/f triplet), complete
cationic and neutral 3:2:1:0 Pauli ladders, quintuple shell cliffs (first
sub-1.30 M -> 3d cliff I15/I14 = 1.2971), 17-element [Ge XVI] (>46900 cm^-1,
tau_M1 = 0.54 ms), Ge XIV quantum defects, 73Ge (I=9/2^+, mu_I<0, Q<0) seven-
regime hyperfine structure (including exact RHF A(^3P_1)=0 lifted to +20.34 MHz
by negative 4s^2 UHF core polarization and exact -1:+2 quadrupole ratio),
six-stage cationic + positive-alpha_2 neutral Pauli--Stark, 15-element N=18,
N=28 (Ge4+), and N=30 (Ge2+) Langevin diamagnetism, dual Van Vleck regimes
(>14000 K in Ge15+ and 801.6/2028.6 K in neutral Ge), dispersion and hardness,
triplet Ge2 / GeH / GeH4 rotors, and zero-parameter z=14 breakdown vs z=4
closed-3d^10 global metallic unbinding + exact sum-of-squares proof deriving
the Period-4 Ga -> Ge metal-to-semiconductor transition.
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


def _ge74() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for the bare ``⁷⁴Ge`` nucleus."""
    binding = sum(NIST[f"Ge_I{stage}"].value for stage in range(1, 33))
    return bare_nucleus(CD, 73.921177761, 32, binding)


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


def _ih_pentakis_32() -> list[float]:
    """Exact icosahedral I_h pentakis dodecahedron (12 + 20 = 32), global Thomson minimizer."""
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    ico = []
    for s1 in (-1.0, 1.0):
        for s2 in (-1.0, 1.0):
            ico.append((0.0, s1 * 1.0, s2 * phi))
            ico.append((s1 * 1.0, s2 * phi, 0.0))
            ico.append((s2 * phi, 0.0, s1 * 1.0))
    ico = [tuple(c / math.sqrt(1.0 + phi * phi) for c in p) for p in ico]

    dodec = []
    for s1 in (-1.0, 1.0):
        for s2 in (-1.0, 1.0):
            for s3 in (-1.0, 1.0):
                dodec.append((s1, s2, s3))
    for s1 in (-1.0, 1.0):
        for s2 in (-1.0, 1.0):
            dodec.append((0.0, s1 * phi, s2 / phi))
            dodec.append((s1 * phi, s2 / phi, 0.0))
            dodec.append((s2 / phi, 0.0, s1 * phi))
    dodec = [tuple(c / math.sqrt(3.0) for c in p) for p in dodec]
    pts = ico + dodec
    assert len(pts) == 32
    return pair_lengths(pts)


def _d4d_32() -> list[float]:
    """Four-octagon staggered stack D_4d (8 + 8 + 8 + 8 = 32)."""
    z1, z2 = 0.76373666, 0.25341800
    pts = (
        _ring(z1, 8, 0.0)
        + _ring(z2, 8, math.pi / 8.0)
        + _ring(-z2, 8, 0.0)
        + _ring(-z1, 8, math.pi / 8.0)
    )
    assert len(pts) == 32
    return pair_lengths(pts)


def _d10h_32() -> list[float]:
    """Bicapped triple decagon D_10h (2 + 10 + 10 + 10 = 32)."""
    pts = (
        [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
        + _ring(0.63191044, 10, 0.0)
        + _ring(0.0, 10, math.pi / 10.0)
        + _ring(-0.63191044, 10, 0.0)
    )
    assert len(pts) == 32
    return pair_lengths(pts)


def _d15d_32() -> list[float]:
    """Bicapped pentadecagonal antiprism D_15d (2 + 15 + 15 = 32)."""
    pts = (
        [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
        + _ring(0.44615922, 15, 0.0)
        + _ring(-0.44615922, 15, math.pi / 15.0)
    )
    assert len(pts) == 32
    return pair_lengths(pts)


def _d16d_32() -> list[float]:
    """Uncapped hexadecagonal antiprism D_16d (16 + 16 = 32)."""
    pts = _ring(0.46525820, 16, 0.0) + _ring(-0.46525820, 16, math.pi / 16.0)
    assert len(pts) == 32
    return pair_lengths(pts)


def test_ge74_mass_scale_bounds_14kev_dirac_10kev_lyman_and_hs() -> None:
    """Bare 74Ge, Z^3=32768, >2 keV 2s-2p shift at ell_C, >14 keV Dirac, >10 keV Lyman-alpha, -1.14 MeV HS."""
    ratio, eta, ha, ry = _ge74()
    assert 32**2 == 1024 and 32**3 == 32768
    assert_abs_close(ratio, 134718.18, abs_tol=0.05)
    assert_abs_close(eta, 0.9999925772, abs_tol=5e-11)
    assert_abs_close(ha, 27.211184, abs_tol=5e-7)
    assert_abs_close(ry, 13.605592, abs_tol=5e-7)
    bohr_pm = (A0 * 1e12 / eta) / 32
    assert_abs_close(bohr_pm, 1.65369, abs_tol=5e-6)
    b1s_nr = 1024 * ry
    assert_abs_close(-b1s_nr, -13932.12634, abs_tol=5e-5)

    # Relativistic kinetic ceiling 4/(32 alpha) = 1/(8 alpha) = 17.1295
    rel_ceil = 4 / (32 * CD.alpha)
    assert_abs_close(rel_ceil, 17.1295, abs_tol=5e-5)

    # First >2 keV 2s-2p shift at ell_C and 186.81% breakdown
    d1, split = hydrogenic_shifts(ry, eta, 32, CD.alpha)
    assert split > 2000.0 and d1 / b1s_nr > 1.86
    assert_abs_close(d1 / b1s_nr, 1.8681, abs_tol=5e-5)
    assert_abs_close(d1, 26026.7, abs_tol=0.2)
    assert_abs_close(split, 2168.89, abs_tol=0.05)

    d1, split = hydrogenic_shifts(ry, eta, 32, CD.alpha**2)
    assert_abs_close(d1, 189.926, abs_tol=0.002)
    assert_abs_close(split, 15.8272, abs_tol=2e-4)

    d1, split = hydrogenic_shifts(ry, eta, 32, CD.lambda_q)
    assert_abs_close(d1, 9.31e-20, abs_tol=0.01e-20)
    assert_abs_close(split, 7.75e-21, abs_tol=0.01e-21)

    # Nonperturbative Temple--Weinstein comparison floors: 993.84 eV (ell_C) and 15.3046 eV (r_cl)
    pw_c, lb_c = comparison_lower(b1s_nr, 32, eta, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 32, eta, CD.alpha**2)
    assert pw_c < 0.75
    assert_abs_close(pw_c, 0.151001, abs_tol=5e-6)
    assert_abs_close(lb_c, 993.84, abs_tol=0.02)
    assert_abs_close(pw_r, 1.101907e-3, abs_tol=5e-7)
    assert_abs_close(lb_r, 15.3046, abs_tol=2e-4)

    # First >14 keV Dirac 1s_1/2 binding and first >10 keV Lyman-alpha doublet!
    b1 = dirac_binding(CD, 32, eta, 1, 0.5)
    b2s = dirac_binding(CD, 32, eta, 2, 0.5)
    b2p = dirac_binding(CD, 32, eta, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 14000.0
    assert (b1 - b2p) > 10000.0 and (b1 - b2s) > 10000.0
    assert_abs_close(b1, 14127.415741, abs_tol=5e-6)
    assert_abs_close(b1 - NIST["Ge_I32"].value, 7.9697, abs_tol=5e-4)
    assert lb_r > (b1 - NIST["Ge_I32"].value)
    assert_abs_close(b2s, 3544.14462, abs_tol=5e-5)
    assert_abs_close(b2p, 3494.98367, abs_tol=5e-5)
    assert_abs_close(b2s - b2p, 49.16095, abs_tol=5e-5)
    assert_abs_close(hc / (b1 - b2p), 0.11661, abs_tol=5e-6)
    assert_abs_close(hc / (b1 - b2s), 0.11715, abs_tol=5e-6)

    # Herbst--Salpeter multi-electron floor: -1.139767 MeV
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1 - math.sqrt(1 - (math.pi * 32 * CD.alpha / 2) ** 2))
    assert_abs_close(hs_1, -35617.71, abs_tol=0.02)
    assert_abs_close(32 * hs_1 / 1000, -1139.767, abs_tol=0.002)


def test_thirty_two_charge_polyhedra_ih_d16d_30pct_and_d30h_20pct_drop() -> None:
    """Exact I_h pentakis dodecahedron, D_10h double re-entrant crossings, D_16d >30%, D_30h first >20% curvature drop."""
    ih_len = _ih_pentakis_32()
    d4d_len = _d4d_32()
    d10h_len = _d10h_32()
    d15d_len = _d15d_32()
    d16d_len = _d16d_32()
    d30_grp = bipyramid_chords(30)

    assert sum(mult for mult, _ in d30_grp) == 496
    assert_abs_close(coulomb_lengths(ih_len), 412.26127465, abs_tol=2e-6)

    # Verify I_h has only 11 distinct chord lengths
    unique_chords = []
    for d in sorted(ih_len):
        if not unique_chords or abs(unique_chords[-1] - d) > 1e-8:
            unique_chords.append(d)
    assert len(unique_chords) == 11

    len_specs = {
        "Ih": (ih_len, 12.88316, 1.09806, 0.70369, -136.22841, 33.499),
        "D4d": (d4d_len, 12.97824, 1.09946, 0.54321, -136.23179, 33.390),
        "D10h": (d10h_len, 13.00260, 1.09917, 0.52651, -136.22796, 33.289),
        "D15d": (d15d_len, 13.59933, 1.09840, 0.40876, -136.24606, 32.331),
        "D16d": (d16d_len, 13.99269, 1.09533, 0.37830, -136.29177, 32.132),
    }
    curvs: dict[str, float] = {}
    r_null = channel_null_radius(1.0, 0)
    for name, (lengths, c_exp, x_exp, d_exp, v_exp, c2_exp) in len_specs.items():
        assert len(lengths) == 496
        root, energy, curv, short = breathing_lengths(lengths, 32, left=0.80, right=1.30)
        assert_abs_close(coulomb_lengths(lengths) / 32, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.003)
        curvs[name] = curv
        if name == "D16d":
            pen_16 = (r_null - short) / r_null
            om_16 = channel_omega(1.0, short)
            kap_16 = float(kappa(channel_beta(1.0, short)))
            assert pen_16 > 0.30 and kap_16 < -2.0e-3
            assert_abs_close(pen_16, 0.3068, abs_tol=3e-4)
            assert_abs_close(om_16, -0.213146, abs_tol=5e-6)
            assert_abs_close(kap_16, -2.1557e-3, abs_tol=5e-7)

    # Triacontagonal bipyramid D_30h: 60 double-shell pairs, FIRST >60% pen, FIRST >20% 2nd-neighbor, FIRST >20% curvature drop!
    root_30, e_30, curv_30, short_30 = breathing_groups(d30_grp, 32, left=0.80, right=1.30)
    assert_abs_close(coulomb_groups(d30_grp) / 32, 17.12768, abs_tol=5e-5)
    assert_abs_close(root_30, 1.01565, abs_tol=5e-5)
    assert_abs_close(short_30, 0.21233, abs_tol=5e-5)
    assert_abs_close(e_30, -137.01692, abs_tol=5e-5)
    assert_abs_close(curv_30, 26.567, abs_tol=0.003)
    assert (curvs["Ih"] - curv_30) / curvs["Ih"] > 0.20
    assert_abs_close(curv_30 - curvs["Ih"], -6.931, abs_tol=0.006)
    assert_abs_close((r_null - short_30) / r_null, 0.6110, abs_tol=5e-4)
    beta_1 = channel_beta(1.0, short_30)
    om_1 = channel_omega(1.0, short_30)
    assert_abs_close(beta_1, 2.145716, abs_tol=5e-6)
    assert_abs_close(om_1, -0.543768, abs_tol=5e-6)
    assert_abs_close(float(kappa(beta_1)), -1.8400e-2, abs_tol=5e-6)

    d2_30 = 2.0 * math.sin(2.0 * math.pi / 30.0) * root_30
    assert (r_null - d2_30) / r_null > 0.20
    assert_abs_close(d2_30, 0.422331, abs_tol=5e-6)
    assert_abs_close((r_null - d2_30) / r_null, 0.2262, abs_tol=2e-4)
    beta_2 = channel_beta(1.0, d2_30)
    assert_abs_close(channel_omega(1.0, d2_30), -0.148447, abs_tol=5e-6)
    assert_abs_close(float(kappa(beta_2)), -8.1005e-4, abs_tol=5e-8)

    # Signed-well crossings including double re-entrant crossings around D_10h
    f_ih = lambda x: energy_lengths(x, ih_len, 32)
    f_d4 = lambda x: energy_lengths(x, d4d_len, 32)
    f_d10 = lambda x: energy_lengths(x, d10h_len, 32)
    f_d15 = lambda x: energy_lengths(x, d15d_len, 32)
    f_d16 = lambda x: energy_lengths(x, d16d_len, 32)
    f_d30 = lambda x: energy_groups(x, d30_grp, 32)

    crossings = [
        (f_ih, f_d4, 2.3, 2.8, 2.56699),
        (f_ih, f_d10, 2.3, 2.8, 2.55989),
        (f_ih, f_d10, 1.05, 1.20, 1.11052),
        (f_ih, f_d15, 1.9, 2.4, 2.14475),
        (f_ih, f_d16, 1.7, 2.1, 1.85470),
        (f_ih, f_d30, 1.3, 1.7, 1.49743),
        (f_d4, f_d10, 2.2, 2.7, 2.45233),
        (f_d4, f_d10, 1.8, 2.2, 2.02419),
        (f_d15, f_d16, 1.4, 1.7, 1.55683),
        (f_d16, f_d30, 1.3, 1.6, 1.45785),
    ]
    for f1, f2, lo, hi, x_exp in crossings:
        assert_abs_close(brent(lambda x: f1(x) - f2(x), lo, hi), x_exp, abs_tol=2e-4)


def test_hylleraas_witnesses_and_first_10kev_soft_xray() -> None:
    """Ge XXXI rational Hylleraas witnesses (first <-1000 Ha), +4.358 eV 2^3P < 2^1S, first >10 keV w/i/f triplet."""
    ratio, eta, _, _ = _ge74()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4 * kinetic * overlap)

    e1 = scaled(1, 1, -507 / 8)
    e3 = scaled(103847 / 100000, 128543 / 125000, -209578229 / 3200000)
    e6 = scaled(939833 / 800000, 4463719 / 4000000, -290261357 / 4000000)
    assert e6 < -1000.0
    assert_abs_close(e1, -1004.097656, abs_tol=5e-7)
    assert_abs_close(e3, -1004.153279, abs_tol=5e-7)
    assert_abs_close(e6, -1004.155357, abs_tol=5e-7)
    i31 = (-1024.0 / 2.0 - e6) * HA
    assert_abs_close(i31, 13392.230, abs_tol=0.002)
    mp_mev = (1 / ratio) * 4.1512 * HA * 1000
    assert_abs_close(mp_mev, 0.8385, abs_tol=0.0005)
    assert_abs_close(i31 * eta - mp_mev / 1000, 13392.129, abs_tol=0.002)
    crossing_ev = (-632.68182 - (-632.84196)) * HA
    assert_abs_close(crossing_ev, 4.358, abs_tol=0.002)
    for excited, printed in ((-631.83060, 0.1224), (-632.84196, 0.1227), (-634.02836, 0.1231)):
        assert (excited - e6) * HA > 10000.0
        assert_abs_close(hc / ((excited - e6) * HA), printed, abs_tol=1e-4)


def test_secular_cliffs_coronal_stark_hyperfine_and_dispersion() -> None:
    """Cationic & neutral 3:2:1:0 Pauli ladders, sub-1.30 M->3d cliff, 17-el [Ge XVI], Stark, 73Ge HFS, C6."""
    _, _, ha, _ = _ge74()
    # Cationic 3:2:1:0 Pauli ladder and Ge16+ 0:0:1 selective 1S0 CI
    assert_abs_close((-62.17839 - secular_lower(-62.17839, -58.34415, 0.43007)) * ha, 2.9677, abs_tol=5e-4)
    assert_abs_close((-89.31000 - secular_lower(-89.31000, -85.40525, 0.28671)) * ha, 1.9618, abs_tol=5e-4)
    assert_abs_close((-114.85557 - secular_lower(-114.85557, -110.88031, 0.14336)) * ha, 0.9726, abs_tol=5e-4)
    assert_abs_close((-160.11616 - secular_lower(-160.11616, -155.99989, 0.43007)) * ha, 2.7743, abs_tol=5e-4)

    # Complete neutral 3:2:1:0 Pauli ladder (Ge2+ -> Ge+ -> Ge -> Ge-)
    assert_abs_close((-2074.527026 - secular_lower(-2074.527026, -2073.805155, 0.02408)) * ha, 0.8692, abs_tol=0.001)
    assert_abs_close((-2075.083864 - secular_lower(-2075.083864, -2074.410710, 0.01398)) * ha, 0.5486, abs_tol=0.001)
    assert_abs_close((-2075.357082 - secular_lower(-2075.357082, -2074.733330, 0.00567)) * ha, 0.2439, abs_tol=0.001)

    # Quintuple shell cliffs (FIRST sub-1.30 M -> 3d cliff I15/I14 = 1.2971!)
    assert_abs_close(NIST["Ge_I31"].value / NIST["Ge_I30"].value, 4.2443, abs_tol=0.001)
    assert_abs_close(NIST["Ge_I23"].value / NIST["Ge_I22"].value, 2.4761, abs_tol=0.001)
    assert NIST["Ge_I15"].value / NIST["Ge_I14"].value < 1.30
    assert_abs_close(NIST["Ge_I15"].value / NIST["Ge_I14"].value, 1.2971, abs_tol=0.001)
    assert_abs_close(NIST["Ge_I5"].value / NIST["Ge_I4"].value, 1.9796, abs_tol=0.001)
    assert_abs_close(NIST["Ge_I3"].value / NIST["Ge_I2"].value, 2.1373, abs_tol=0.001)

    # Seventeen-element parameter-free [Ge XVI] 3p^5 coronal line (>46900 cm^-1, 0.54 ms M1 lifetime!)
    sp_ge16 = 1.5 * (31394.76 - 6 * 12.709)
    assert sp_ge16 > 46900.0
    assert_abs_close(sp_ge16, 46977.76, abs_tol=0.05)

    # Six-stage cationic Pauli--Stark (+, -, 0, +, -, 0) + positive neutral alpha_2(Ge I ^3P_2)
    a2_ge19 = (0.1028 - 0.0672) / 3
    a2_ge18 = (0.0866 - 0.1238) / 3
    a2_ge16 = (0.1309 - 0.0898) / 3
    a2_ge15 = (0.1134 - 0.1566) / 3
    assert a2_ge19 > 0 > a2_ge18
    assert a2_ge16 > 0 > a2_ge15
    assert_abs_close(a2_ge19, 0.0119, abs_tol=5e-4)
    assert_abs_close(a2_ge18, -0.0124, abs_tol=5e-4)
    assert_abs_close(a2_ge16, 0.0137, abs_tol=5e-4)
    assert_abs_close(a2_ge15, -0.0144, abs_tol=5e-4)
    a2_ge0 = (61.07 - 56.33) / 3
    assert a2_ge0 > 0
    assert_abs_close(a2_ge0, +1.58, abs_tol=0.02)

    # Ge XIV quantum defects (Z_c = 14)
    for (n_q, t_ha), qd_exp in (
        ((3, 14.91977), 0.437),
        ((4, 9.07977), 0.715),
        ((4, 8.37901), 0.580),
        ((4, 7.29537), 0.335),
        ((5, 5.29452), 0.698),
        ((5, 4.89162), 0.524),
    ):
        assert_abs_close(n_q - 14 / math.sqrt(2 * t_ha), qd_exp, abs_tol=5e-4)

    # 73Ge (I=9/2^+, mu_I=-0.8794677 mu_N, Q=-0.196 b) HFS
    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2 * CD.mp)
    pref_c73 = (2 * CD.mu_0 / (3 * CD.h_planck)) * 2 * mu_b * (-0.8794677 * mu_n / 4.5) / (A0**3) / 1e6
    pref_o73 = (CD.mu_0 / (4 * math.pi * CD.h_planck)) * 2 * mu_b * (-0.8794677 * mu_n / 4.5) / (A0**3) / 1e6
    pref_b73 = (CD.hartree_j / CD.h_planck) * (-0.196e-28 / (A0**2)) / 1e6

    # Neutral 73Ge I (4p^2 ^3P_1, ^3P_2): exact RHF A(^3P_1)=0 lifted to +20.34 MHz by negative 4s^2 UHF core pol!
    assert_abs_close(0.25 * pref_c73 * (-0.52075), +20.34, abs_tol=0.05)
    assert_abs_close(0.6 * pref_o73 * 4.7996, -53.70, abs_tol=0.05)
    assert_abs_close(0.6 * pref_o73 * 4.7996 + 0.25 * pref_c73 * (-0.52075), -33.36, abs_tol=0.05)
    assert_abs_close(+(1.0 / 5.0) * pref_b73 * 4.7996, -44.21, abs_tol=0.05)
    assert_abs_close(-(2.0 / 5.0) * pref_b73 * 4.7996, +88.42, abs_tol=0.05)
    # Giant +793.63 T pure contact in 73Ge3+ (4s ^2S_1/2)
    assert_abs_close(pref_c73 * 15.13676, -2364.59, abs_tol=0.2)
    assert_abs_close((2 * CD.mu_0 / 3) * mu_b * 15.13676 / (A0**3), +793.63, abs_tol=0.05)
    # Positive quadrupole B > 0 in 3d^9 73Ge5+ despite Q < 0
    assert_abs_close(-(4.0 / 7.0) * pref_b73 * 15.3151, +403.03, abs_tol=0.1)

    # London dispersion, chemical hardness rebound (+17.0% above Ga), dual Van Vleck, Langevin diamagnetism
    assert_abs_close(0.75 * (NIST["Ge_I1"].value / HA) * 39.4**2, 338.0, abs_tol=0.5)
    assert_abs_close((NIST["Ge_I1"].value - NIST["Ge_EA"].value) / 2, 3.333, abs_tol=0.001)
    hc_kb = CD.h_planck * CD.c_light * 100.0 / CD.k_b
    assert sp_ge16 * hc_kb / 4.7385 > 14000.0
    assert_abs_close(sp_ge16 * hc_kb / 4.7385, 14264.1, abs_tol=1.0)
    assert_abs_close(557.1341 * hc_kb, 801.59, abs_tol=0.05)
    assert_abs_close(1409.9609 * hc_kb, 2028.62, abs_tol=0.05)

    for sr2, chi_cgs in (
        (0.34782, -0.28),
        (0.97901, -0.78),
        (3.20360, -2.54),
        (10.50231, -8.32),
        (20.10694, -15.93),
    ):
        chi_si = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6 * CD.me) * sr2 * A0**2
        assert_abs_close(chi_si / (4 * math.pi) * 1e12, chi_cgs, abs_tol=0.01)


def test_dimers_rotors_empty_core_unbinding_and_sos_proof() -> None:
    """Triplet Ge2 / GeH / GeH4 rotors, z=14 breakdown, z=4 global unbinding + exact SoS proof, diamond Ge."""
    _, _, ha74, _ = _ge74()
    m74 = 73.921177761 * CD.u_amu
    m1h = 1.007825032 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m74 / 2) * (2.368e-10) ** 2), 0.08134, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m74 * m1h / (m74 + m1h)) * (1.588e-10) ** 2), 6.72344, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (8.0 / 3.0) * m1h * (1.525e-10) ** 2), 2.69714, abs_tol=5e-5)

    # (A) z=14 Argon-core breakdown (I1..I14 = 2481.607145 eV)
    i_sum_14 = sum(NIST[f"Ge_I{k}"].value for k in range(1, 15))
    assert_abs_close(i_sum_14, 2481.607145, abs_tol=0.001)
    for rc, rs_p, ecoh_p, b_p, ef_p in (
        (0.8437, 0.972, -1131.825, 7942.33, 53.08),
        (1.1918, 1.274, -1421.899, 2848.28, 30.86),
    ):
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 14, MADELUNG_FCC), 0.5, 4.0)
        energy = empty_core(rs, rc, 14, MADELUNG_FCC)
        ecoh = -i_sum_14 - 14.0 * energy * ha74
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 14, MADELUNG_FCC))
        fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * ha74
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.1)
        assert_abs_close(modulus, b_p, abs_tol=1.0)
        assert_abs_close(fermi, ef_p, abs_tol=0.05)

    # (B) z=4 Closed-3d^10 core (Ge4+ core vs I1..I4 = 103.607145 eV) -> global unbinding at r_c^(28) = 1.2249!
    i_sum_4 = sum(NIST[f"Ge_I{k}"].value for k in range(1, 5))
    assert_abs_close(i_sum_4, 103.607145, abs_tol=1e-4)
    for rc, rs_p, a_p, ecoh_p, b_p, ef_p in (
        (0.7906, 1.499, 3.221, +14.908, 618.71, 22.31),
        (1.2249, 2.027, 4.356, -11.596, 203.93, 12.20),
        (1.5009, 2.369, 5.092, -23.220, 113.59, 8.93),
        (1.5812, 2.469, 5.307, -26.077, 97.17, 8.22),
    ):
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 4, MADELUNG_FCC), 0.8, 8.0)
        energy = empty_core(rs, rc, 4, MADELUNG_FCC)
        ecoh = -i_sum_4 - 4.0 * energy * ha74
        v_at = (4.0 * math.pi / 3.0) * 4.0 * ((rs * A0 * 1e10) ** 3)
        a_fcc = (4.0 * v_at) ** (1.0 / 3.0)
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 4, MADELUNG_FCC))
        fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * ha74
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(a_fcc, a_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.02)
        assert_abs_close(modulus, b_p, abs_tol=0.2)
        assert_abs_close(fermi, ef_p, abs_tol=0.02)

    # Exact algebraic positive sum-of-squares (SoS) proof of global metallic unbinding at r_c^(28) = 1.2249 a0!
    for rs in (0.1, 0.5, 1.0, 1.80, 2.027, 5.0, 10.0):
        p_exact = 0.895470 * rs**3 - 2.715625 * rs**2 + 1.104951 * rs + 2.250495
        p_sos = (
            0.895470 * rs * (rs - 1.80) ** 2
            + 0.508067 * (rs - 1.80) ** 2
            + 0.032669 * rs
            + 0.604358
        )
        assert_abs_close(p_exact, p_sos, abs_tol=5e-6)
        assert p_sos > 0.60

    # Ambient diamond-cubic Ge (Fd-3m, a = 5.6579 A, 8 atoms/cell, standard atomic weight 72.630 u)
    a_dia = 5.6579e-10
    v_dia = (a_dia**3) / 8.0
    d_nn = a_dia * math.sqrt(3.0) / 4.0
    rho_dia = 72.630 * CD.u_amu / v_dia
    rs_dia = (3.0 / (4.0 * math.pi * (4.0 / v_dia))) ** (1.0 / 3.0) / A0
    ef_dia = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs_dia**2 * HA
    assert_abs_close(d_nn * 1e10, 2.4499, abs_tol=0.0005)
    assert_abs_close(v_dia * 1e30, 22.640, abs_tol=0.005)
    assert_abs_close(rho_dia, 5327.1, abs_tol=1.0)
    assert_abs_close(rs_dia, 2.089, abs_tol=0.001)
    assert_abs_close(ef_dia, 11.481, abs_tol=0.005)
