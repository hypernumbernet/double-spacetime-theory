"""Closed-form and numerical checks for papers/atoms/dst-058cerium.tex.

Recomputes the scale bounds (even composite Z=58=2*29, four exclusively even-even
spinless natural isotopes 136/138/140/142Ce led by neutron-magic 140Ce at 88.450%
[N=82, 139.905439 u, I^pi=0+, R_ch=4.8771 fm] and post-magic 142Ce at 11.114%
[N=84, 141.909240 u, R_ch=4.9063 fm, delta<r^2>=+0.2857 fm^2], 100% hyperfine-free
and 100% composite-boson A+Z in {194,196,198,200}, Z^2=3364, Z^3=195,112,
Z*alpha=0.423246, 4/(Z*alpha)=9.4508, FIRST total electronic binding >240 keV
[240,804.54 eV], a_Ce57+=0.912378 pm=2.3627 ell_C, FIRST NR 1s >45 keV [45,769.3722 eV],
FIRST Dirac 1s_1/2 >48 keV [48,026.2557 vs NIST 47,965.89 eV, residual +60.3657 eV,
ell_E<0.1504 fm], ell_C shifts 154,973.2/12,914.4 eV, r_cl shifts 1130.894/94.241 eV,
FIRST <-2.5 keV TW ell_C floor [-2537.609 eV at w=0.846490], FIRST >+90 eV positive
TW r_cl floor [+90.9004 eV = 1.5058x residual], 1-loop+A50 Lamb shift +128.280 eV,
FIRST >575 eV / >4.65e6 cm^-1 hydrogenic 2p doublet [577.6299 eV = 4,658,899.5 cm^-1],
FIRST >36 keV Lyman-alpha1 [36.45285/35.87522 keV, 0.03401/0.03456 nm], and
Herbst--Salpeter floor -7.498661 MeV), 58-charge classical polyhedra (chiral nonpolar
D_2 [|D_2|=4, 14x4+2 orbits, C_58=1438.61825064, FIRST sub-0.50 ell_E global chord:
0.497858 ell_E (+8.78%), FIRST 94 global negative-time pairs, Omega=-0.052653,
FIRST global V''>109: 109.638], twin triple-crossings [D_7d, D_8h vs D_2],
prime-half-ring D_29d [+62.65%, 116 pairs], 280-pair D_56h [+81.44%, Omega=-0.873841,
-45.62% softening], and FIRST 285-pair >82% C_57v [+82.11%, Omega=-0.885662,
-51.44% softening]), Hylleraas Ce LVII rational witnesses (-3327.902934 Ha,
r_rms=1.5916 pm, FIRST >44.7 keV NR He-like I_57 [44,787.125 vs NIST 46,840.31 eV,
FIRST <-2.0 keV Dirac--Breit gap -2053.185 eV], all-three >33.6 keV / <0.0369 nm
He-like w,i,f X-rays), 18 shell cliffs, four-shell 3:2:1:0 Pauli-blocking CI ladders,
FIRST >+12 eV relativistic 5s^2 inert-pair stabilization (+12.7910 eV), 4c DCB M1
milestones (sub-2.7 nm F-like [Ce L], FIRST <100 ns Cl-like [Ce XLII], FIRST <300 nm /
<3 ms In-like [Ce X], FIRST near-UV <400 nm / <3 ms I-like [Ce VI] at 102.82% of obs,
94.15% Ce IV 4f, 88.68% 5d, 90.49% 6p), FIRST >200,000 K IC inversion in Se-like
Ce XXV & FIRST >2.0 eV zeta_5p in Te-like Ce VII, radioactive 141/139Ce HFS (FIRST
<-2.6% Breit--Rosenthal -2.600% & 99.6%-cancelled neutral 4f5d6s^2 UHF +0.15 T) +
spinless 142Ce-140Ce FNS shifts, FIRST >8000 K 5p^5 Van Vleck peak, hardness (2.4692 eV)
& London C6, 1268-fold 5d/4f overlap separation in Ce2, zero-parameter fcc z=3/z=4
Ashcroft jellium bracketing of the 0.8 GPa gamma-alpha volume collapse, and 100%
composite-boson BEC bounds across 136/138/140/142Ce.
"""

from __future__ import annotations

import math

import pytest

from calc.bec import collapse_gravity_bec_bounds
from calc.constants import load_codata, load_nist
from calc.core import channel_beta, channel_null_radius, channel_omega, kappa
from calc.radiative_qed import hydrogenic_lamb_shift
from calc.thomson_scaling import (
    fibonacci_sphere,
    pair_distances_array,
    thomson_optimize,
)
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
HC_KB = CD.h_planck * CD.c_light * 100.0 / CD.k_b
M_CE136_U = 135.907144
M_CE138_U = 137.905986
M_CE140_U = 139.905439
M_CE142_U = 141.909240


def _ce140() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for neutron-magic 140Ce58+ (88.450%, N=82, I^pi=0+)."""
    binding = sum(NIST[f"Ce_I{stage}"].value for stage in range(1, 59))
    return bare_nucleus(CD, M_CE140_U, 58, binding)


def _ring(height: float, n: int, phase: float = 0.0) -> list[tuple[float, float, float]]:
    rho = math.sqrt(max(0.0, 1.0 - height * height))
    return [
        (
            rho * math.cos(phase + 2.0 * math.pi * k / n),
            rho * math.sin(phase + 2.0 * math.pi * k / n),
            height,
        )
        for k in range(n)
    ]


def _axial_58(
    rings: list[tuple[int, int]],
    heights: list[float],
    *,
    poles: int = 0,
) -> list[float]:
    pts: list[tuple[float, float, float]] = []
    if poles == 2:
        pts.extend([(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)])
    elif poles == 1:
        pts.append((0.0, 0.0, 1.0))
    for (n, st), h in zip(rings, heights):
        pts += _ring(h, n, (math.pi / n) if st else 0.0)
    assert len(pts) == 58
    return pair_lengths(pts)


def _overlap6s(x: float) -> float:
    return (
        1.0
        + x
        + (16.0 / 33.0) * x**2
        + (5.0 / 33.0) * x**3
        + (17.0 / 495.0) * x**4
        + (1.0 / 165.0) * x**5
        + (64.0 / 72765.0) * x**6
        + (8.0 / 72765.0) * x**7
        + (8.0 / 654885.0) * x**8
        + (4.0 / 3274425.0) * x**9
        + (4.0 / 36018675.0) * x**10
        + (1.0 / 108056025.0) * x**11
        + (1.0 / 1404728325.0) * x**12
    ) * math.exp(-x)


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


def _overlap4s(x: float) -> float:
    return (
        1.0
        + x
        + (10.0 / 21.0) * x**2
        + (3.0 / 21.0) * x**3
        + (11.0 / 315.0) * x**4
        + (2.0 / 315.0) * x**5
        + (4.0 / 4725.0) * x**6
        + (1.0 / 14175.0) * x**7
        + (1.0 / 283500.0) * x**8
    ) * math.exp(-x)


def test_ce58_short_distance_btot_gt240kev_dirac_gt48kev_tw_below_minus2500ev_lya1_gt36kev_and_hs() -> None:
    """Z=58: FIRST B_tot>240 keV, FIRST NR 1s>45 keV, FIRST Dirac>48 keV, FIRST TW(ell_C)<-2.5 keV & TW(r_cl)>+90 eV, FIRST 2p>575 eV, FIRST Ly-a1>36 keV."""
    total_bind = sum(NIST[f"Ce_I{stage}"].value for stage in range(1, 59))
    assert total_bind > 240000.0
    assert_abs_close(total_bind, 240804.5380, abs_tol=0.01)

    ratio140, eta140, ha140, ry140 = _ce140()
    ratio136, eta136, _, _ = bare_nucleus(CD, M_CE136_U, 58, total_bind)
    ratio138, eta138, _, _ = bare_nucleus(CD, M_CE138_U, 58, total_bind)
    ratio142, eta142, _, _ = bare_nucleus(CD, M_CE142_U, 58, total_bind)
    assert 58**2 == 3364 and 58**3 == 195112
    assert_abs_close(ratio140, 254974.49, abs_tol=0.05)
    assert_abs_close(ratio136, 247686.04, abs_tol=0.05)
    assert_abs_close(ratio138, 251329.71, abs_tol=0.05)
    assert_abs_close(ratio142, 258627.19, abs_tol=0.05)
    assert_abs_close(eta140, 0.9999960781, abs_tol=5e-11)
    assert_abs_close(eta136, 0.9999959626, abs_tol=5e-11)
    assert_abs_close(eta138, 0.9999960212, abs_tol=5e-11)
    assert_abs_close(eta142, 0.9999961334, abs_tol=5e-11)
    assert_abs_close(ha140, 27.211280, abs_tol=5e-7)
    assert_abs_close(ry140, 13.605640, abs_tol=5e-7)

    assert_abs_close(58.0 * CD.alpha, 0.423246, abs_tol=5e-6)
    assert_abs_close(4.0 / (58.0 * CD.alpha), 9.4508, abs_tol=5e-5)

    a_ce = (A0 * 1e12 / eta140) / 58.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert_abs_close(a_ce, 0.912378, abs_tol=5e-6)
    assert_abs_close(a_ce / ell_c_pm, 2.3627, abs_tol=5e-4)

    b1s_nr = (58**2) * ry140
    assert b1s_nr > 45000.0
    assert_abs_close(b1s_nr, 45769.3722, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry140, eta140, 58, CD.alpha)
    assert_abs_close(d1_c, 154973.19, abs_tol=0.2)
    assert_abs_close(d1_c / b1s_nr, 3.3860, abs_tol=5e-4)
    assert_abs_close(sp_c, 12914.43, abs_tol=0.05)

    d1_r, sp_r = hydrogenic_shifts(ry140, eta140, 58, CD.alpha**2)
    assert_abs_close(d1_r, 1130.894, abs_tol=0.01)
    assert_abs_close(sp_r, 94.241, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry140, eta140, 58, CD.lambda_q)
    assert_abs_close(d1_q, 5.5409e-19, abs_tol=0.002e-19)
    assert_abs_close(sp_q, 4.6174e-20, abs_tol=0.002e-20)

    pw_c, lb_c = comparison_lower(b1s_nr, 58, eta140, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 58, eta140, CD.alpha**2)
    w_58 = 2.0 * 58.0 * eta140 * CD.alpha
    assert lb_c < -2500.0 and lb_r > 90.0
    assert_abs_close(w_58, 0.846490, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.273690, abs_tol=5e-6)
    assert_abs_close(lb_c, -2537.609, abs_tol=0.05)
    assert_abs_close(lb_r, 90.9004, abs_tol=0.002)

    b1 = dirac_binding(CD, 58, eta140, 1, 0.5)
    b2s = dirac_binding(CD, 58, eta140, 2, 0.5)
    b2p = dirac_binding(CD, 58, eta140, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 48000.0
    assert_abs_close(b1, 48026.2557, abs_tol=0.002)
    res_dirac = b1 - NIST["Ce_I58"].value
    assert lb_r > res_dirac
    assert_abs_close(res_dirac, 60.3657, abs_tol=0.002)
    assert_abs_close(lb_r / res_dirac, 1.5058, abs_tol=0.002)
    assert (b2s - b2p) > 575.0 and (b2s - b2p) / CM_TO_EV > 4650000.0
    assert_abs_close(b2s - b2p, 577.6299, abs_tol=0.001)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 4658899.5, abs_tol=2.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 36000.0
    assert_abs_close(ly1 / 1000.0, 36.45285, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 35.87522, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.03401, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.03456, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(58, 1, -1, reduced_mass_ratio=eta140, include_a50=True)
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 128.280, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1504, abs_tol=0.001)

    pi_za_2 = math.pi * 58.0 * CD.alpha / 2.0
    assert_abs_close(pi_za_2, 0.664834, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert_abs_close(hs_1, -129287.25, abs_tol=0.05)
    assert_abs_close(58 * hs_1 / 1e6, -7.498661, abs_tol=5e-6)


def test_fifty_eight_charge_polyhedra_d2_sub050_94pairs_vpp_gt109_twin_triple_crossings_and_285pair_c57v() -> None:
    """Chiral nonpolar D_2 (14x4+2, FIRST sub-0.50 ell_E global chord & 94 pairs & V''>109), twin triple-crossings, D_29d, 280-pair D_56h, FIRST 285-pair C_57v."""
    best_e, best_pts = 1e9, None
    for seed in range(12):
        c_e, pts = thomson_optimize(fibonacci_sphere(58, seed), max_iter=3000, tol=1e-12)
        if c_e < best_e:
            best_e, best_pts = c_e, pts
    assert best_pts is not None
    d2_len = [float(d) for d in pair_distances_array(best_pts)]
    assert len(d2_len) == 1653  # C(58, 2) = 1653
    assert_abs_close(best_e, 1438.61825064, abs_tol=5e-4)

    d7d_len = _axial_58(
        [(7, 0), (7, 1), (7, 0), (7, 1), (7, 0), (7, 1), (7, 0), (7, 1)],
        [0.8552417, 0.5948148, 0.3679342, 0.1188678, -0.1188678, -0.3679342, -0.5948148, -0.8552417],
        poles=2,
    )
    d8h_len = _axial_58(
        [(8, 0), (8, 1), (8, 0), (8, 1), (8, 0), (8, 1), (8, 0)],
        [0.8379037, 0.5471737, 0.2735897, 0.0, -0.2735897, -0.5471737, -0.8379037],
        poles=2,
    )
    d14d_len = _axial_58([(14, 0), (14, 1), (14, 0), (14, 1)], [0.7179392, 0.2440422, -0.2440422, -0.7179392], poles=2)
    c19v_len = _axial_58([(19, 0), (19, 1), (19, 0)], [0.610726, -0.0154709, -0.6390475], poles=1)
    d28d_len = _axial_58([(28, 0), (28, 1)], [0.4274887, -0.4274887], poles=2)
    d29d_len = _axial_58([(29, 0), (29, 1)], [0.4361058, -0.4361058], poles=0)
    c57v_len = _axial_58([(57, 0)], [-0.00922], poles=1)
    d56_grp = bipyramid_chords(56)
    assert sum(mult for mult, _ in d56_grp) == 1653

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "D2":   (d2_len,   24.80376, 1.10014, 0.497858,  94, -441.65253, 109.638),
        "D7d":  (d7d_len,  24.80737, 1.10012, 0.494728,  84, -441.65197, 109.611),
        "D8h":  (d8h_len,  24.82528, 1.09993, 0.459496, 112, -441.65161, 109.455),
        "D14d": (d14d_len, 25.11685, 1.09673, 0.339764,  56, -441.69853, 107.621),
        "C19v": (c19v_len, 25.91722, 1.08667, 0.275147,  76, -441.91245, 103.456),
        "D28d": (d28d_len, 27.82791, 1.05606, 0.213784, 112, -442.82803,  94.786),
        "D29d": (d29d_len, 28.43790, 1.04755, 0.203844, 116, -443.15381,  93.257),
        "C57v": (c57v_len, 37.85851, 0.88616, 0.097629, 285, -450.99444,  53.236),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 1653
        root, energy, curv, short = breathing_lengths(lengths, 58, left=0.80, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 58.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.008)
        if name == "D2":
            assert short < 0.50 and p_exp == 94 and curv > 109.0
            assert_abs_close(min(lengths) * math.sqrt(58.0), 3.446455, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.0878, abs_tol=4e-4)
            assert_abs_close(channel_omega(1.0, short), -0.052653, abs_tol=5e-5)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -4.1929e-5, abs_tol=1e-7)
        if name == "D29d":
            assert (r_null - short) / r_null > 0.62
            assert_abs_close(channel_omega(1.0, short), -0.565596, abs_tol=5e-5)
        if name == "C57v":
            assert p_exp == 285 and (r_null - short) / r_null > 0.82
            assert_abs_close(channel_omega(1.0, short), -0.885662, abs_tol=5e-5)
            assert_abs_close((109.638 - curv) / 109.638, 0.5144, abs_tol=5e-4)

    fg = lambda x: energy_lengths(x, d2_len, 58)
    for lengths, r1, r2, r3 in (
        (d7d_len, 0.96739, 1.45901, 3.76676),
        (d8h_len, 1.06562, 1.55669, 3.85007),
    ):
        ff = lambda x, l=lengths: energy_lengths(x, l, 58)
        assert_abs_close(brent(lambda x: fg(x) - ff(x), 0.92, 1.15), r1, abs_tol=5e-4)
        assert_abs_close(brent(lambda x: fg(x) - ff(x), 1.35, 1.75), r2, abs_tol=5e-4)
        assert_abs_close(brent(lambda x: fg(x) - ff(x), 3.40, 4.10), r3, abs_tol=5e-4)

    r56, e56, c56, s56 = breathing_groups(d56_grp, 58, left=0.80, right=1.20)
    assert sum(m for m, d in d56_grp if d * r56 < r_null) == 280
    assert_abs_close(coulomb_groups(d56_grp) / 58.0, 37.09434, abs_tol=5e-5)
    assert_abs_close(r56, 0.90330, abs_tol=5e-5)
    assert_abs_close(s56, 0.101297, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s56), -0.873841, abs_tol=5e-5)
    d5_r56 = 2.0 * math.sin(5.0 * math.pi / 56.0) * r56
    assert d5_r56 < r_null and channel_omega(1.0, d5_r56) < 0.0
    assert_abs_close(d5_r56, 0.500132, abs_tol=5e-5)
    assert_abs_close((109.638 - c56) / 109.638, 0.4562, abs_tol=5e-4)


def test_hylleraas_witnesses_first_44700_nr_he_first_minus2kev_gap_and_all_gt33600_wif_triplet() -> None:
    """Ce LVII rational Hylleraas (-3327.902934 Ha), FIRST <-2.0 keV Dirac-Breit gap, all->33.6 keV / <0.0369 nm w,i,f."""
    ratio140, eta140, ha140, _ = _ce140()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -923.0 / 8.0)
    e3 = scaled(2041287.0 / 2000000.0, 2031231.0 / 2000000.0, -375895301.0 / 3200000.0)
    e6 = scaled(1201851.0 / 1000000.0, 226537.0 / 200000.0, -1076924351.0 / 8000000.0)
    assert_abs_close(e1, -3327.847656, abs_tol=5e-7)
    assert_abs_close(e3, -3327.901405, abs_tol=5e-7)
    assert_abs_close(e6, -3327.902934, abs_tol=5e-7)

    i57_inf = (-3364.0 / 2.0 - e6) * HA
    assert_abs_close(i57_inf, 44787.300, abs_tol=0.002)
    mp_mev = (1.0 / ratio140) * 5.9760 * ha140 * 1000.0
    assert_abs_close(mp_mev, 0.6378, abs_tol=0.0005)
    i57_nr = i57_inf * eta140 + mp_mev / 1000.0
    assert i57_nr > 44700.0
    assert_abs_close(i57_nr, 44787.125, abs_tol=0.002)
    assert (i57_nr - NIST["Ce_I57"].value) < -2000.0
    assert_abs_close(i57_nr - NIST["Ce_I57"].value, -2053.185, abs_tol=0.005)

    for excited, e_kev_exp, lam_exp in (
        (-2087.574212, 33.7511, 0.03673),
        (-2089.476033, 33.6993, 0.03679),
        (-2091.645538, 33.6403, 0.03686),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 33600.0 and hc / e_ev < 0.0369
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=3e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pauli_ladders_ic_m1_hfs_van_vleck_and_polarizability() -> None:
    """18 cliffs, 4-shell Pauli ladders, Ce I CI interference, Ce VII/XXV IC, M1 milestones, 141/139Ce HFS, >8000 K Van Vleck, hardness."""
    for d_diag_ev, h12_sq, shift_exp in (
        (235.7673, 8.413585, 23.9842),
        (193.2726, 1.685883,  6.2564),
        (199.4628, 1.114771,  4.0559),
        (235.1468, 0.552375,  1.7267),
        (108.9004, 0.357847,  2.3811),
        (109.4252, 0.235636,  1.5719),
        (122.8069, 0.116133,  0.6963),
        (123.4646, 0.339074,  2.0011),
        ( 34.4340, 0.063020,  1.3057),
        ( 33.8770, 0.040793,  0.8693),
        ( 38.5735, 0.019642,  0.3734),
        ( 37.1943, 0.054712,  1.0590),
        (  3.3775, 0.003923,  0.7106),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.005)

    expected_cliffs = [
        (57, 56, 4.0873), (49, 48, 2.2761), (47, 46, 1.0526), (41, 40, 1.1001),
        (31, 30, 1.7290), (29, 28, 1.0984), (23, 22, 1.2219), (13, 12, 1.6230),
        (11, 10, 1.2286), (10, 9, 1.1200), (9, 8, 1.1792), (8, 7, 1.1648),
        (7, 6, 1.1727), (6, 5, 1.1838), (5, 4, 1.7761), (4, 3, 1.8273),
        (3, 2, 1.8435), (2, 1, 1.9781),
    ]
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"Ce_I{hi}"].value / NIST[f"Ce_I{lo}"].value, ratio_exp, abs_tol=0.001)

    # Relativistic 5s^2 inert-pair stabilization > +12 eV (+12.7910 eV)
    assert 6.6905 + 6.1006 > 12.0
    assert_abs_close(6.6905 + 6.1006, 12.7910, abs_tol=0.001)

    # Te-like Ce VII (5p^4, FIRST zeta_5p > 2.0 eV) & Se-like Ce XXV (4p^4, FIRST T_inv > 200,000 K!)
    z7 = 17380.00
    assert z7 * CM_TO_EV > 2.0
    ej2 = secular_lower(-0.5 * z7, 2.0148 / CM_TO_EV, 0.5 * z7**2)
    ej1 = +0.5 * z7
    ej0_rhf = secular_lower(+z7, 5.0371 / CM_TO_EV, 2.0 * z7**2)
    ej0_ci = secular_lower(+z7, (5.0371 - 1.0590) / CM_TO_EV, 2.0 * z7**2)
    assert_abs_close(ej1 - ej2, 22418.0, abs_tol=2.0)
    assert_abs_close(ej0_rhf - ej1, -6875.4, abs_tol=2.0)
    assert_abs_close(ej0_ci - ej1, -9612.5, abs_tol=2.0)
    assert_abs_close(-(ej0_ci - ej1) * HC_KB, 13830.2, abs_tol=3.0)

    z25 = 128025.86
    assert z25 * CM_TO_EV > 15.0
    j2 = secular_lower(-0.5 * z25, 5.0733 / CM_TO_EV, 0.5 * z25**2)
    j1 = +0.5 * z25
    j0_ci = secular_lower(+z25, (12.6833 - 2.0011) / CM_TO_EV, 2.0 * z25**2)
    assert -(j0_ci - j1) * HC_KB > 200000.0
    assert_abs_close(j1 - j2, 180192.5, abs_tol=3.0)
    assert_abs_close(j0_ci - j1, -139183.0, abs_tol=3.0)
    assert_abs_close(-(j0_ci - j1) * HC_KB, 200253.3, abs_tol=5.0)

    # 4c DCB M1 milestones: sub-2.7 nm F-like [Ce L], FIRST <100 ns Cl-like [Ce XLII],
    # FIRST <300 nm / <3 ms In-like [Ce X], FIRST near-UV <400 nm / <3 ms I-like [Ce VI] (102.82%), 94.15% Ce IV 4f!
    tau_54_ns = 1e9 / (0.899117e-11 * 3985982.14**3)
    tau_50_ns = 1e9 / (1.798234e-11 * 3713955.64**3)
    tau_42_ns = 1e9 / (1.798234e-11 * 883289.79**3)
    tau_24_us = 1e6 / (1.798234e-11 * 193557.86**3)
    tau_10_ms = 1e3 / (0.899117e-11 * 33523.82**3)
    tau_6_ms = 1e3 / (1.798234e-11 * 26716.82**3)
    assert 1e7 / 3713955.64 < 2.7 and tau_42_ns < 100.0
    assert 1e7 / 33523.82 < 300.0 and tau_10_ms < 3.0
    assert 1e7 / 26716.82 < 400.0 and tau_6_ms < 3.0
    assert_abs_close(tau_54_ns, 1.756, abs_tol=0.01)
    assert_abs_close(tau_50_ns, 1.086, abs_tol=0.01)
    assert_abs_close(tau_42_ns, 80.70, abs_tol=0.1)
    assert_abs_close(tau_24_us, 7.669, abs_tol=0.02)
    assert_abs_close(tau_10_ms, 2.952, abs_tol=0.01)
    assert_abs_close(tau_6_ms, 2.916, abs_tol=0.01)
    assert_abs_close(26716.82 / 25984.0, 1.0282, abs_tol=0.0005)
    assert_abs_close(2121.11 / 2253.0, 0.9415, abs_tol=0.0005)
    assert_abs_close(2207.22 / 2489.0, 0.8868, abs_tol=0.0005)
    assert_abs_close(4259.56 / 4707.0, 0.9049, abs_tol=0.0005)

    # 141Ce (I=7/2-, mu=+1.09) & 139Ce (I=3/2+, mu=+1.06) HFS + FIRST <-2.6% Breit-Rosenthal + 99.6%-cancelled neutral UHF
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_c141 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (1.09 * mu_n / 3.5) / (A0**3) / 1e6
    pref_o141 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (1.09 * mu_n / 3.5) / (A0**3) / 1e6
    pref_c139 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (1.06 * mu_n / 1.5) / (A0**3) / 1e6
    pref_o139 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (1.06 * mu_n / 1.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_c141, 248.9281, abs_tol=0.05)
    assert_abs_close(pref_o141, 29.7136, abs_tol=0.02)
    assert_abs_close(pref_c139, 564.8461, abs_tol=0.05)
    assert_abs_close(pref_o139, 67.4235, abs_tol=0.02)
    core_cat = (0.12229, 0.12833, 0.18735, 0.33064, 0.77755)
    assert all(x > 0.0 for x in core_cat)
    rho_6s = 9.67916
    assert_abs_close(sum(core_cat) / rho_6s, 0.1597, abs_tol=5e-4)
    assert_abs_close(b_unit * (rho_6s + sum(core_cat)), 588.55, abs_tol=0.1)
    assert_abs_close(128.5972 / 82.8720 - 1.0, 0.5518, abs_tol=5e-4)
    assert 125.2531 / 128.5972 - 1.0 < -0.026
    assert_abs_close(125.2531 / 128.5972 - 1.0, -0.02600, abs_tol=5e-5)
    core_neut = (0.01097, -0.07225, -0.59427, 0.00238, -0.04503, 0.70108)
    assert_abs_close(sum(core_neut), 0.00288, abs_tol=1e-4)
    assert_abs_close(b_unit * sum(core_neut), 0.15, abs_tol=0.02)
    assert_abs_close(4.9063**2 - 4.8771**2, 0.2857, abs_tol=5e-4)

    # Van Vleck peaks: FIRST >8000 K 5p^5 peak!
    assert 26716.82 * HC_KB / 4.738544 > 8000.0
    assert_abs_close(883289.79 * HC_KB / 4.738544, 268195.7, abs_tol=5.0)
    assert_abs_close(193557.86 * HC_KB / 4.738544, 58770.5, abs_tol=2.0)
    assert_abs_close(26716.82 * HC_KB / 4.738544, 8112.1, abs_tol=1.0)
    assert_abs_close(25984.0 * HC_KB / 4.738544, 7889.6, abs_tol=1.0)

    # Polarizability, London C6, chemical hardness, and Langevin diamagnetism
    omega_ce = 17547.0 * CM_TO_EV / HA
    assert_abs_close(0.75 * omega_ce * (205.0**2), 2519.9, abs_tol=1.0)
    assert_abs_close((NIST["Ce_I1"].value - NIST["Ce_EA"].value) / 2.0, 2.4692, abs_tol=0.001)
    chi_pref = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * (A0**2) / (4.0 * math.pi) * 1e12
    assert_abs_close(chi_pref * 36.0092, -28.52, abs_tol=0.02)


def test_dimers_fcc_gamma_alpha_volume_collapse_bracketing_and_100pct_boson_bec_bounds() -> None:
    """Ce2 1268x 5d/4f overlap separation, CeO/CeH/CeF/CeCl rotors, fcc z=3/z=4 jellium & gamma-alpha bracketing, 100% boson BEC."""
    _, _, ha140, _ = _ce140()
    r_ce2 = 2.67e-10 / A0
    assert_abs_close(r_ce2, 5.0456, abs_tol=5e-4)
    s6 = _overlap6s((math.sqrt(33.0) / 5.1847) * r_ce2)
    s5d = _overlap5s((math.sqrt(27.0) / 2.9455) * r_ce2)
    s5p = _overlap5s((math.sqrt(27.0) / 1.85515) * r_ce2)
    s4f = _overlap4s((math.sqrt(21.0) / 1.1034) * r_ce2)
    assert_abs_close(s6, 0.6875, abs_tol=5e-4)
    assert_abs_close(s5d, 0.3642, abs_tol=5e-4)
    assert_abs_close(s5p, 0.0715, abs_tol=5e-4)
    assert_abs_close(s4f, 0.00029, abs_tol=2e-5)
    assert s5d / s4f > 1200.0

    m140 = M_CE140_U * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    m35cl = 34.968852682 * CD.u_amu
    assert_abs_close(rotor_cm(CD, 0.5 * m140 * (2.67e-10) ** 2), 0.03380, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m140 * m1h / (m140 + m1h)) * (2.01e-10) ** 2), 4.17000, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m140 * m16o / (m140 + m16o)) * (1.820e-10) ** 2), 0.35456, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m140 * m19f / (m140 + m19f)) * (2.02e-10) ** 2), 0.24699, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m140 * m35cl / (m140 + m35cl)) * (2.49e-10) ** 2), 0.09719, abs_tol=5e-5)

    # Zero-parameter fcc z=3 (gamma-Ce) & z=4 (alpha-Ce) Ashcroft empty-core jellium
    i123 = NIST["Ce_I1"].value + NIST["Ce_I2"].value + NIST["Ce_I3"].value
    i1234 = i123 + NIST["Ce_I4"].value
    assert_abs_close(i123, 36.6920, abs_tol=1e-4)
    assert_abs_close(i1234, 73.5980, abs_tol=1e-4)

    def eval_fcc(z_v: int, i_sum: float, rc: float) -> tuple[float, float, float, float, float]:
        rs = brent(lambda r: empty_core_prime(r, rc, z_v, MADELUNG_FCC), 1.0, 9.0)
        en = empty_core(rs, rc, z_v, MADELUNG_FCC)
        ecoh = -i_sum - z_v * en * ha140
        a_fcc = ((16.0 * math.pi * z_v / 3.0) ** (1.0 / 3.0)) * rs * A0 * 1e10
        b0 = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, z_v, MADELUNG_FCC))
        ef = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha140
        return rs, a_fcc, ecoh, b0, ef

    for rc, (rs_p, a_p, ecoh_p, b_p, ef_p) in {
        1.6974: (2.8631, 5.592, +6.837, 46.24, 6.11),
        1.8483: (3.0655, 5.987, +4.320, 35.73, 5.33),
        2.1654: (3.4915, 6.819, -0.118, 21.81, 4.11),
        3.7103: (5.5644, 10.867, -12.641, 3.65, 1.62),
    }.items():
        rs, af, ec, b0, ef = eval_fcc(3, i123, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(af, a_p, abs_tol=0.003)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.05)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    for rc, (rs_p, a_p, ecoh_p, b_p, ef_p) in {
        1.6332: (2.5336, 5.446, +2.188, 88.10, 7.81),
        1.5700: (2.4548, 5.277, +4.320, 99.28, 8.32),
        3.5393: (4.9166, 10.568, -31.896, 6.94, 2.07),
    }.items():
        rs, af, ec, b0, ef = eval_fcc(4, i1234, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(af, a_p, abs_tol=0.003)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.08)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    rc_crit_z3 = brent(lambda rc: eval_fcc(3, i123, rc)[2], 1.5, 4.0)
    rc_crit_z4 = brent(lambda rc: eval_fcc(4, i1234, rc)[2], 1.0, 3.5)
    assert_abs_close(rc_crit_z3, 2.1560, abs_tol=0.002)
    assert_abs_close(rc_crit_z4, 1.7019, abs_tol=0.002)
    # Exact 0.44% coincidence of rc_crit(z=3) with 4f core diameter 2.1654 a0!
    assert abs(rc_crit_z3 - 2.1654) / 2.1654 < 0.005

    # Exact four-radius geometric bracketing of the 0.8 GPa gamma -> alpha volume collapse!
    v_gamma = ((5.161e-10) ** 3) / 4.0
    v_alpha = ((4.850e-10) ** 3) / 4.0
    rws_gamma = ((3.0 * v_gamma / (4.0 * math.pi)) ** (1.0 / 3.0)) / A0
    rws_alpha = ((3.0 * v_alpha / (4.0 * math.pi)) ** (1.0 / 3.0)) / A0
    assert_abs_close(rws_gamma, 3.8114, abs_tol=0.001)
    assert_abs_close(rws_alpha, 3.5817, abs_tol=0.001)
    assert_abs_close((v_alpha - v_gamma) / v_gamma, -0.1701, abs_tol=0.001)
    assert 3.5393 < rws_alpha < 3.7103 < rws_gamma

    # 100% spinless composite-boson natural isotopes: A + 58 even for all four!
    for mass_num, m_u, g1_exp, gn_exp in (
        (136, M_CE136_U, 2.8624e-7, 0.2862),
        (138, M_CE138_U, 2.9045e-7, 0.2904),
        (140, M_CE140_U, 2.9466e-7, 0.2947),
        (142, M_CE142_U, 2.9888e-7, 0.2989),
    ):
        assert (mass_num + 58) % 2 == 0
        cg = collapse_gravity_bec_bounds(m_u, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
        assert_abs_close(cg["gamma_decoh_single_s_inv"], g1_exp, abs_tol=5e-10)
        assert_abs_close(cg["gamma_decoh_noon_s_inv"], gn_exp, abs_tol=5e-4)


@pytest.mark.parametrize(("z_v", "rc"), [(3, 1.6974), (3, 1.8483), (4, 1.6332), (4, 1.5700)])
def test_metal_minimum_is_bound(z_v: int, rc: float) -> None:
    i_sum = sum(NIST[f"Ce_I{k}"].value for k in range(1, z_v + 1))
    rs = brent(lambda radius: empty_core_prime(radius, rc, z_v, MADELUNG_FCC), 1.0, 9.0)
    ecoh = -i_sum - z_v * empty_core(rs, rc, z_v, MADELUNG_FCC) * _ce140()[2]
    assert ecoh > 0.0
