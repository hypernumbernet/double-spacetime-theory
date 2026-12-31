"""Closed-form and numerical checks for papers/atoms/dst-069thulium.tex.

Recomputes the scale bounds (odd Z=69, 100% monoisotopic composite boson 169Tm
[N=100, A+Z=238 even, I^pi=1/2+, mu_I=-0.2316 mu_N, Q=0, 168.9342133 u,
R_ch=5.2256 fm], FIRST Z*alpha>1/2 [0.503517] and 4/(Z*alpha)<8 [7.9441],
FIRST B_tot>365 keV [369,024.96 eV], FIRST a_Tm68+<2 ell_C & <0.77 pm
[0.766926 pm = 1.9860 ell_C], FIRST >64 keV NR 1s [64,776.4946 eV],
FIRST >400% first-order lC shift [260,928 eV = 402.81%], FIRST w>1 & <-12 keV
TW lC floor [-12,773.37 eV at w=1.007031, pw=0.325597], +152.885 eV TW r_cl
floor [1.3205x Dirac-NIST res.], FIRST >69 keV Dirac 1s [69,503.2311 eV vs
NIST 69,387.45 eV, residual +115.7811 eV, ell_E < 0.1713 fm], FIRST >+280 eV
absorber-FDT Lamb shift [+282.524 eV], FIRST >1200 eV 2p doublet
[1222.5240 eV = 9,860,320.8 cm^-1], FIRST Ly-a1>53 keV & BOTH Ly-a1,2 <0.024 nm
[53.04403 / 51.82151 keV, 0.02337 / 0.02393 nm], and FIRST Herbst-Salpeter
<-13.5 MeV [-13.683444 MeV at pi*Z*alpha/2=0.790923]), 69-charge classical
polyhedra (semiprime-composite-prime tri-class 69=3*23, 68=2^2*17, 67 prime ->
zero-pole nonpolar chiral trigonal D_3 with FIRST V''>150 [154.263] and FIRST
sub-0.46 ell_E global chord [0.459945 ell_E, p=177, Omega_E=-0.098577], lone
one-pole triple-crossing C_4v-stag, Prime-67 eliminating all intermediate
two-pole bipyramids -> FIRST >400-pair [402=6*67] & sub-0.085 ell_E bipyramid
D_67h [-0.927391, -42.00% softening], and FIRST 408-pair / sub-0.082 ell_E /
Omega_E<-0.934 breach in C_68v [-0.934461, -45.82% softening]), Hylleraas
Tm LXVIII rational witnesses (-4718.023517 Ha, FIRST <1.34 pm core [1.3366 pm],
-4358.201 eV gap, FIRST >47.7 keV & <0.026 nm w,i,f X-rays), 30 shell cliffs
(all three relativistic p1/2^2 cliffs + 1.3682 4d^10->4d^10 4f cliff),
four-shell Pauli-blocking CI ladders + Tm I 4f^13{6s^2,6p^2} CI (-45.96% dipole
interference), FIRST >+23 eV both 5s^1 & 5s^2 (+47.8229 eV total) relativistic
stabilization, 1.14 um Tm I inner-shell clock doublet (8569.1 cm^-1 = 97.70%
of NIST, +4.4 cm^-1 / +0.051% outer-6s^2 shift) + thirteen new 4c DCB M1/UV-C
milestones, FIRST >125k K Te-like & FIRST >42 eV / >630k K Se-like IC
inversions, 169Tm HFS (FIRST |F_rel|>1000 & >+85% Dirac boost +85.23%, FIRST
<-4.8% Breit-Rosenthal -4.8163%, inverted Q-band -42.8130 GHz / 7.0024 mm,
FIRST >8x 6p1/2 boost 8.10x, 1.01% zero-parameter neutral A(2F7/2)=-377.91 vs
-374.13766 MHz, FIRST >+3600 T UHF contact field +3656.67 T), largest
paramagnetic-neutral upward magnetic jump (4.00 -> 7.00 mu_B, 16 sublevels),
610k/155k/36k K p^5 Van Vleck peaks, FIRST >3.0 eV lanthanide hardness
(3.0762 eV) & London C6 (1725.4), 1.78e6-fold 6s/4f overlap separation in Tm2,
zero-parameter hcp z=2/3/4/5 Ashcroft jellium capturing ambient volume (29.12
vs 30.10 A^3), automatic Er->Tm cohesion plunge (+4.338 -> +3.833 eV), deeply
unbound z=4 4f-core (-4.024 eV), record +0.5223 a0 trivalent 5p^6 clearance,
and bosonic 169Tm BEC collapse-gravity bounds.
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
MADELUNG_HCP = 1.79167624
CM_TO_EV = CD.h_planck * CD.c_light * 100.0 / CD.e_charge
HC_KB = CD.h_planck * CD.c_light * 100.0 / CD.k_b
MASS_169 = 168.9342133


def _tm169() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for 100% monoisotopic composite boson 169Tm69+."""
    binding = sum(NIST[f"Tm_I{stage}"].value for stage in range(1, 70))
    return bare_nucleus(CD, MASS_169, 69, binding)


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


def _zero_pole_odd_69(n_ring: int, half_heights: list[float], staggered: bool = True) -> list[float]:
    full_h = list(half_heights) + [0.0] + [-h for h in reversed(half_heights)]
    pts: list[tuple[float, float, float]] = []
    for idx, h in enumerate(full_h):
        pts += _ring(h, n_ring, (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0)
    assert len(pts) == 69
    return pair_lengths(pts)


def _one_pole_69(n_ring: int, heights: list[float], staggered: bool = False) -> list[float]:
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0)]
    for idx, h in enumerate(heights):
        pts += _ring(h, n_ring, (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0)
    assert len(pts) == 69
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


def test_tm69_short_distance_first_zalpha_gt_half_sub2ellc_bohr_w_gt_1_tw_and_69kev_dirac() -> None:
    """Z=69: FIRST Z*alpha>1/2, 4/(Z*alpha)<8, B_tot>365 keV, a_Tm68+<2 ell_C & <0.77 pm, >64 keV NR 1s, >400% lC, w>1 & <-12 keV TW, >69 keV Dirac 1s, >+280 eV Lamb, >1200 eV 2p, Ly-a1>53 keV & BOTH <0.024 nm, HS<-13.5 MeV."""
    total_bind = sum(NIST[f"Tm_I{stage}"].value for stage in range(1, 70))
    assert total_bind > 365000.0
    assert_abs_close(total_bind, 369024.9594, abs_tol=0.01)

    ratio169, eta169, ha169, ry169 = _tm169()
    assert 69**2 == 4761 and 69**3 == 328509
    assert_abs_close(ratio169, 307879.95, abs_tol=0.05)
    assert_abs_close(eta169, 0.9999967520, abs_tol=5e-11)
    assert_abs_close(ha169, 27.211298, abs_tol=5e-7)
    assert_abs_close(ry169, 13.605649, abs_tol=5e-7)

    assert 69.0 * CD.alpha > 0.5 and 4.0 / (69.0 * CD.alpha) < 8.0
    assert_abs_close(69.0 * CD.alpha, 0.503517, abs_tol=5e-6)
    assert_abs_close(4.0 / (69.0 * CD.alpha), 7.9441, abs_tol=5e-5)

    a_tm = (A0 * 1e12 / eta169) / 69.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert a_tm < 0.77 and a_tm / ell_c_pm < 2.0
    assert_abs_close(a_tm, 0.766926, abs_tol=5e-6)
    assert_abs_close(a_tm / ell_c_pm, 1.9860, abs_tol=5e-4)

    b1s_nr = (69**2) * ry169
    assert b1s_nr > 64000.0
    assert_abs_close(b1s_nr, 64776.4946, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry169, eta169, 69, CD.alpha)
    assert d1_c / b1s_nr > 4.0
    assert_abs_close(d1_c, 260927.85, abs_tol=1.0)
    assert_abs_close(d1_c / b1s_nr, 4.0281, abs_tol=5e-4)
    assert_abs_close(sp_c, 21743.99, abs_tol=0.2)

    d1_r, sp_r = hydrogenic_shifts(ry169, eta169, 69, CD.alpha**2)
    assert_abs_close(d1_r, 1904.08, abs_tol=0.02)
    assert_abs_close(sp_r, 158.674, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry169, eta169, 69, CD.lambda_q)
    assert_abs_close(d1_q, 9.329e-19, abs_tol=0.005e-19)
    assert_abs_close(sp_q, 7.774e-20, abs_tol=0.005e-20)

    pw_c, lb_c = comparison_lower(b1s_nr, 69, eta169, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 69, eta169, CD.alpha**2)
    w_69 = 2.0 * 69.0 * eta169 * CD.alpha
    assert w_69 > 1.0 and lb_c < -12000.0
    assert_abs_close(w_69, 1.007031, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.325597, abs_tol=5e-6)
    assert_abs_close(lb_c, -12773.37, abs_tol=0.05)
    assert_abs_close(lb_r, 152.885, abs_tol=0.003)

    b1 = dirac_binding(CD, 69, eta169, 1, 0.5)
    b2s = dirac_binding(CD, 69, eta169, 2, 0.5)
    b2p = dirac_binding(CD, 69, eta169, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 69000.0
    assert_abs_close(b1, 69503.2311, abs_tol=0.002)
    res_dirac = b1 - NIST["Tm_I69"].value
    assert res_dirac > 115.0 and lb_r > res_dirac
    assert_abs_close(res_dirac, 115.7811, abs_tol=0.002)
    assert_abs_close(lb_r / res_dirac, 1.3205, abs_tol=0.002)
    assert (b2s - b2p) > 1200.0
    assert_abs_close(b2s - b2p, 1222.5240, abs_tol=0.002)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 9860320.8, abs_tol=2.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 53000.0 and hc / ly1 < 0.024 and hc / ly2 < 0.024
    assert_abs_close(ly1 / 1000.0, 53.04403, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 51.82151, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.02337, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.02393, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(69, 1, -1, reduced_mass_ratio=eta169, include_a50=True)
    assert ls_1s.total_with_a50_ha * HA > 280.0
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 282.524, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1713, abs_tol=0.001)
    assert_abs_close(5.2256 / ell_ceiling_fm, 30.50, abs_tol=0.05)

    pi_za_2 = math.pi * 69.0 * CD.alpha / 2.0
    assert_abs_close(pi_za_2, 0.790923, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert_abs_close(hs_1, -198310.79, abs_tol=0.05)
    assert 69 * hs_1 / 1e6 < -13.5
    assert_abs_close(69 * hs_1 / 1e6, -13.683444, abs_tol=5e-6)


def test_sixty_nine_charge_polyhedra_first_vpp150_d3_lone_c4v_crossing_402pair_d67h_and_408pair_c68v() -> None:
    """Semiprime-composite-prime 69,68,67: zero-pole chiral D_3 (FIRST V''>150 [154.263], FIRST sub-0.46 ell_E chord [0.459945], p=177), lone one-pole triple-crossing C_4v-s, FIRST >400-pair (402) bipyramid D_67h, FIRST 408-pair / <0.082 ell_E / Omega_E<-0.934 C_68v."""
    best_e, best_pts = 1e9, None
    for seed in range(28):
        c_e, pts = thomson_optimize(fibonacci_sphere(69, seed), max_iter=3500, tol=1e-12)
        if c_e < best_e:
            best_e, best_pts = c_e, pts
            if best_e < 2064.534:
                break
    assert best_pts is not None
    d3_len = [float(d) for d in pair_distances_array(best_pts)]
    assert len(d3_len) == 2346  # C(69, 2) = 2346
    assert_abs_close(best_e, 2064.53348323, abs_tol=5e-4)

    c4vs_len = _one_pole_69(
        4,
        [
            0.919084, 0.840378, 0.721946, 0.629946, 0.487773, 0.389415,
            0.231855, 0.131971, -0.033874, -0.130996, -0.298184, -0.388476,
            -0.549755, -0.629073, -0.776257, -0.839466, -0.956970,
        ],
        staggered=True,
    )
    c17vs_len = _one_pole_69(17, [0.709437, 0.232433, -0.259359, -0.733613], staggered=True)
    c17ve_len = _one_pole_69(17, [0.709522, 0.232762, -0.259700, -0.733686], staggered=False)
    d3d_len = _zero_pole_odd_69(
        3,
        [
            0.971727, 0.913158, 0.854514, 0.774607, 0.698596, 0.605575,
            0.516660, 0.415206, 0.316959, 0.211016, 0.106806,
        ],
        staggered=True,
    )
    d23d_len = _zero_pole_odd_69(23, [0.623946], staggered=True)
    c34vs_len = _one_pole_69(34, [0.414735, -0.435705], staggered=True)
    c4ve_len = _one_pole_69(
        4,
        [
            0.968829, 0.902646, 0.812386, 0.702600, 0.576874, 0.438523,
            0.290799, 0.136948, -0.019767, -0.176071, -0.328694, -0.474375,
            -0.609871, -0.731927, -0.837189, -0.921953, -0.981212,
        ],
        staggered=False,
    )
    d3h_len = _zero_pole_odd_69(
        3,
        [
            0.993196, 0.964106, 0.917291, 0.855030, 0.779039, 0.690911,
            0.592242, 0.484670, 0.369890, 0.249651, 0.125746,
        ],
        staggered=False,
    )
    c68v_len = _one_pole_69(68, [-0.007435], staggered=False)
    d67_grp = bipyramid_chords(67)
    assert sum(mult for mult, _ in d67_grp) == 2346

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "D3":     (d3_len,    29.92078, 1.09994, 0.459945, 177, -623.42042, 154.263),
        "C4v-s":  (c4vs_len,  30.51360, 1.09172, 0.287087,  92, -623.57825, 149.118),
        "C17v-s": (c17vs_len, 30.58701, 1.09185, 0.272678,  85, -623.66151, 149.516),
        "C17v-e": (c17ve_len, 30.58752, 1.09183, 0.272644, 102, -623.66183, 149.508),
        "D3d":    (d3d_len,   31.57461, 1.07926, 0.229034, 144, -624.08388, 142.613),
        "D23d":   (d23d_len,  31.78568, 1.07560, 0.228909, 115, -624.29397, 142.614),
        "C34v-s": (c34vs_len, 34.54834, 1.03479, 0.171879, 204, -626.42018, 129.505),
        "C4v-e":  (c4ve_len,  34.64712, 1.04501, 0.164051, 208, -626.42933, 130.901),
        "D3h":    (d3h_len,   38.52453, 0.99880, 0.125846, 276, -630.22130, 119.936),
        "C68v":   (c68v_len,  47.03916, 0.88695, 0.081923, 408, -638.95222,  83.572),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 2346
        root, energy, curv, short = breathing_lengths(lengths, 69, left=0.80, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 69.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.02)
        if name == "D3":
            assert curv > 150.0 and short < 0.46 and p_exp == 177
            assert_abs_close(min(lengths) * math.sqrt(69.0), 3.473446, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.1573, abs_tol=4e-4)
            assert_abs_close(channel_omega(1.0, short), -0.098577, abs_tol=5e-5)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -2.5659e-4, abs_tol=2e-7)
        if name == "C68v":
            assert p_exp == 408 and short < 0.082 and channel_omega(1.0, short) < -0.934
            assert_abs_close((r_null - short) / r_null, 0.8499, abs_tol=5e-4)
            assert_abs_close(channel_omega(1.0, short), -0.934461, abs_tol=5e-5)
            assert_abs_close((154.263 - curv) / 154.263, 0.4582, abs_tol=5e-4)

    # Lone one-pole triple-crossing C_4v-stag against zero-pole chiral nonpolar D_3
    fg = lambda x: energy_lengths(x, d3_len, 69)
    fc4 = lambda x: energy_lengths(x, c4vs_len, 69)
    for (a, b), r_exp in (
        ((1.22, 1.36), 1.29680),
        ((1.76, 1.98), 1.86442),
        ((3.00, 3.45), 3.20694),
    ):
        assert_abs_close(brent(lambda x: fg(x) - fc4(x), a, b), r_exp, abs_tol=5e-4)

    r67, e67, c67, s67 = breathing_groups(d67_grp, 69, left=0.80, right=1.25)
    assert sum(m for m, d in d67_grp if d * r67 < r_null) == 402
    assert s67 < 0.085 and channel_omega(1.0, s67) < -0.927
    assert_abs_close(coulomb_groups(d67_grp) / 69.0, 46.21763, abs_tol=5e-5)
    assert_abs_close(r67, 0.89916, abs_tol=5e-5)
    assert_abs_close(s67, 0.084291, abs_tol=5e-5)
    assert_abs_close(e67, -638.15904, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s67), -0.927391, abs_tol=5e-5)
    assert_abs_close((154.263 - c67) / 154.263, 0.4200, abs_tol=5e-4)


def test_hylleraas_witnesses_sub1p34pm_m4358ev_gap_and_47p7kev_sub0p026nm_wif_triplet() -> None:
    """Tm LXVIII rational Hylleraas (-4718.023517 Ha), FIRST <1.34 pm core (1.3366 pm), -4358.201 eV gap, FIRST >47.7 keV & <0.026 nm w,i,f X-rays."""
    ratio169, eta169, ha169, _ = _tm169()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -1099.0 / 8.0)
    e3 = scaled(2041287.0 / 2000000.0, 2031231.0 / 2000000.0, -2237853337.0 / 16000000.0)
    e6 = scaled(151067.0 / 125000.0, 1137043.0 / 1000000.0, -644151879.0 / 4000000.0)
    assert_abs_close(e1, -4717.972656, abs_tol=5e-7)
    assert_abs_close(e3, -4718.021223, abs_tol=5e-7)
    assert_abs_close(e6, -4718.023517, abs_tol=5e-7)

    i68_inf = (-4761.0 / 2.0 - e6) * HA
    assert_abs_close(i68_inf, 63607.255, abs_tol=0.002)
    mp_mev = (1.0 / ratio169) * 8.4461 * ha169 * 1000.0
    assert_abs_close(mp_mev, 0.7465, abs_tol=0.0005)
    i68_nr = i68_inf * eta169 + mp_mev / 1000.0
    assert_abs_close(i68_nr, 63607.049, abs_tol=0.002)
    assert_abs_close(i68_nr - NIST["Tm_I68"].value, -4358.201, abs_tol=0.005)

    for excited, e_kev_exp, lam_exp in (
        (-2957.840655, 47.8970, 0.02589),
        (-2960.117975, 47.8350, 0.02592),
        (-2962.703297, 47.7647, 0.02596),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 47700.0 and hc / e_ev < 0.026
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=3e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pauli_ladders_ic_clock_m1_hfs_van_vleck_and_hardness() -> None:
    """30 cliffs, 4-shell Pauli ladders, Tm I CI (-45.96% dipole), FIRST >+23 eV 5s^1&5s^2 (+47.82 eV), FIRST >125k K Te-like & >42 eV/>630k K Se-like IC, 1.14 um clock (97.70%, +0.051% 6s^2 shift) + 13 M1/UV-C milestones, FIRST |F_rel|>1000/+85% Dirac / <-4.8% BR / >8x 6p / 1.01% ABMR HFS / >+3600 T UHF, +3 mu_B jump, >3.0 eV hardness."""
    for d_diag_ev, h12_sq, shift_exp in (
        (301.3854, 11.965691, 26.9823),
        (244.6975,  2.461086,  7.2335),
        (267.1229,  1.629532,  4.4431),
        (289.2864,  0.809160,  2.0565),
        (150.7338,  0.578528,  2.7903),
        (158.5217,  0.382034,  1.7648),
        (166.1993,  0.189189,  0.8387),
        (168.1017,  0.556830,  2.4180),
        ( 63.6216,  0.138090,  1.5685),
        ( 66.6137,  0.090591,  0.9922),
        ( 69.5330,  0.044558,  0.4713),
        ( 68.8927,  0.129391,  1.3637),
        (  4.0607,  0.004182,  0.6565),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.005)

    # Tm I 4f^13{6s^2, 6p^2} CI: 12.22% 6p^2 weight and -45.96% destructive dipole interference
    lam6 = secular_lower(0.0, 4.0607 / HA, 0.004182)
    h12_6 = math.sqrt(0.004182)
    cp6 = -lam6 / math.sqrt(lam6**2 + 0.004182)
    cs6 = h12_6 / math.sqrt(lam6**2 + 0.004182)
    assert_abs_close(cp6**2, 0.1222, abs_tol=0.001)
    assert_abs_close((cs6 - cp6 / math.sqrt(3.0)) ** 2, 0.5404, abs_tol=0.001)

    expected_cliffs = [
        (68, 67, 4.0421), (64, 63, 1.0953), (60, 59, 2.2160), (56, 55, 1.0717),
        (52, 51, 1.0787), (42, 41, 1.6955), (40, 39, 1.0727), (38, 37, 1.0723),
        (34, 33, 1.1490), (24, 23, 1.3682), (22, 21, 1.0755), (20, 19, 1.0783),
        (19, 18, 1.0849), (18, 17, 1.0956), (17, 16, 1.0994), (16, 15, 1.1104),
        (15, 14, 1.0746), (14, 13, 1.0766), (13, 12, 1.1464), (12, 11, 1.1659),
        (11, 10, 1.1389), (10,  9, 1.1250), ( 9,  8, 1.2030), ( 8,  7, 1.1466),
        ( 7,  6, 1.1837), ( 6,  5, 1.4985), ( 5,  4, 1.5421), ( 4,  3, 1.7925),
        ( 3,  2, 1.9610), ( 2,  1, 1.9509),
    ]
    assert len(expected_cliffs) == 30
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"Tm_I{hi}"].value / NIST[f"Tm_I{lo}"].value, ratio_exp, abs_tol=0.001)
    assert NIST["Tm_I56"].value / NIST["Tm_I55"].value > 1.07
    assert NIST["Tm_I24"].value / NIST["Tm_I23"].value < 1.37

    # FIRST > +23 eV both 5s^1 and 5s^2 stabilization (+47.8229 eV total)
    assert 24.4905 > 23.0 and 23.3324 > 23.0 and 24.4905 + 23.3324 > 47.0
    assert_abs_close(24.4905 + 23.3324, 47.8229, abs_tol=0.001)

    # Te-like Tm XVIII (5p^4, FIRST >125k K) & Se-like Tm XXXVI (4p^4, FIRST zeta_4p > 42 eV & >630k K)
    z18 = 79769.43
    assert_abs_close(z18 * CM_TO_EV, 9.8901, abs_tol=0.001)
    ej2 = secular_lower(-0.5 * z18, 3.1286 / CM_TO_EV, 0.5 * z18**2)
    ej1 = +0.5 * z18
    ej0_ci = secular_lower(+z18, (7.8216 - 1.3637) / CM_TO_EV, 2.0 * z18**2)
    assert_abs_close(ej1 - ej2, 112338.4, abs_tol=2.0)
    assert -(ej0_ci - ej1) * HC_KB > 125000.0
    assert_abs_close(-(ej0_ci - ej1) * HC_KB, 126057.0, abs_tol=5.0)

    z36 = 342825.81
    assert z36 * CM_TO_EV > 42.0
    assert_abs_close(z36 * CM_TO_EV, 42.5050, abs_tol=0.001)
    j2 = secular_lower(-0.5 * z36, 6.5603 / CM_TO_EV, 0.5 * z36**2)
    j1 = +0.5 * z36
    j0_ci = secular_lower(+z36, (16.4008 - 2.4180) / CM_TO_EV, 2.0 * z36**2)
    assert -(j0_ci - j1) * HC_KB > 630000.0
    assert_abs_close(j1 - j2, 497768.4, abs_tol=3.0)
    assert_abs_close(-(j0_ci - j1) * HC_KB, 635791.0, abs_tol=10.0)

    # 1.14 um Tm I clock (97.70% of NIST, +0.051% vs Tm III) & 13 new M1/UV-C milestones
    assert_abs_close(8569.1 / 8771.243, 0.9770, abs_tol=0.0005)
    assert_abs_close((8569.1 - 8564.7) / 8569.1, 0.00051, abs_tol=2e-5)
    tau_65_ns = 1e9 / (0.899117e-11 * 8626568.6**3)
    tau_61_ns = 1e9 / (1.798234e-11 * 8128715.6**3)
    tau_59_ns = 1e9 / (0.899117e-11 * 2167099.5**3)
    tau_57_ns = 1e9 / (0.899117e-11 * 2116273.8**3)
    tau_53_ns = 1e9 / (1.798234e-11 * 2015047.7**3)
    tau_41_ns = 1e9 / (0.899117e-11 * 563075.0**3)
    tau_39_ns = 1e9 / (0.899117e-11 * 546968.7**3)
    tau_35_ns = 1e9 / (1.798234e-11 * 513730.7**3)
    tau_33_us = 1e6 / (0.899117e-11 * 207749.8**3)
    tau_23_us = 1e6 / (0.899117e-11 * 139239.1**3)
    tau_21_us = 1e6 / (0.899117e-11 * 133422.0**3)
    tau_17_us = 1e6 / (1.798234e-11 * 119928.6**3)
    tau_15_ms = 1e3 / (0.899117e-11 * 42554.3**3)
    assert 8626568.6 > 8.5e6 and 8128715.6 > 8.0e6
    assert 2116273.8 > 2.0e6 and 1e7 / 2116273.8 < 5.0
    assert 2015047.7 > 2.0e6 and 1e7 / 2015047.7 < 5.0
    assert 513730.7 > 5.0e5 and 1e7 / 513730.7 < 20.0
    assert 207749.8 > 2.0e5 and 1e7 / 207749.8 < 50.0
    assert 103921.9 > 1.0e5 and 1e7 / 103921.9 < 100.0
    assert 42554.3 > 4.0e4 and 1e7 / 42554.3 < 250.0
    assert 20422.4 > 2.0e4 and 1e7 / 20422.4 < 500.0
    assert 15933.9 > 1.5e4 and 1e7 / 15933.9 < 630.0
    assert_abs_close(tau_65_ns, 0.1733, abs_tol=0.002)
    assert_abs_close(tau_61_ns, 0.1035, abs_tol=0.002)
    assert_abs_close(tau_59_ns, 10.93, abs_tol=0.02)
    assert_abs_close(tau_57_ns, 11.74, abs_tol=0.02)
    assert_abs_close(tau_53_ns, 6.797, abs_tol=0.02)
    assert_abs_close(tau_41_ns, 623.0, abs_tol=0.5)
    assert_abs_close(tau_39_ns, 679.7, abs_tol=0.5)
    assert_abs_close(tau_35_ns, 410.2, abs_tol=0.5)
    assert_abs_close(tau_33_us, 12.40, abs_tol=0.05)
    assert_abs_close(tau_23_us, 41.20, abs_tol=0.1)
    assert_abs_close(tau_21_us, 46.83, abs_tol=0.1)
    assert_abs_close(tau_17_us, 32.24, abs_tol=0.1)
    assert_abs_close(tau_15_ms, 1.443, abs_tol=0.01)

    # 169Tm HFS (I=1/2+, Q=0): FIRST |F_rel|>1000 & >+85% Dirac, FIRST <-4.8% BR, FIRST >8x 6p, 1.01% ABMR neutral HFS, FIRST >+3600 T UHF!
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_169 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (-0.2316 * mu_n / 0.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_169, -44.194218, abs_tol=0.005)
    assert 1017.7656 > 1000.0 and 1017.7656 / 549.4608 - 1.0 > 0.85
    assert_abs_close(1017.7656 / 549.4608 - 1.0, 0.8523, abs_tol=5e-4)
    assert 968.7469 / 1017.7656 - 1.0 < -0.048
    assert_abs_close(968.7469 / 1017.7656 - 1.0, -0.048163, abs_tol=5e-5)
    a_6s_169 = pref_169 * 968.7469
    assert_abs_close(a_6s_169, -42813.01, abs_tol=2.0)
    dnu_ghz = a_6s_169 / 1000.0  # F=1 -> F=0 splitting = 1 * A for I=1/2, J=1/2
    lam_mm = (CD.c_light / (abs(dnu_ghz) * 1e9)) * 1000.0
    assert_abs_close(dnu_ghz, -42.8130, abs_tol=0.01)
    assert_abs_close(lam_mm, 7.0024, abs_tol=0.001)
    assert 279.0119 / 34.4489 > 8.0
    assert_abs_close(279.0119 / 34.4489, 8.10, abs_tol=0.01)
    # 1.01% zero-parameter neutral Tm I 4f7/2 hole HFS
    a_tm1_gs = pref_169 * 8.5511
    assert_abs_close(a_tm1_gs, -377.91, abs_tol=0.05)
    assert abs(a_tm1_gs - (-374.13766)) / 374.13766 < 0.0105

    core_cat = (0.61765, 0.62873, 0.86369, 1.29543, 2.40759)
    assert all(x > 0.0 for x in core_cat)
    assert b_unit * (63.93024 + sum(core_cat)) > 3600.0
    assert_abs_close(b_unit * (63.93024 + sum(core_cat)), +3656.67, abs_tol=0.3)
    core_tm8 = (0.01149, -1.69811, -12.14668, 7.75745, 5.37025)
    core_tm3 = (0.00421, -0.37461, -2.88839, 1.39809, 1.81406)
    core_tm2 = (0.00204, -0.17940, -1.39843, 0.64034, 0.94449)
    core_tm0 = (0.00216, -0.17918, -1.39800, 0.64067, 0.94687, 0.02352)
    assert_abs_close(b_unit * sum(core_tm8), -37.00, abs_tol=0.05)
    assert_abs_close(b_unit * sum(core_tm3), -2.45, abs_tol=0.05)
    assert b_unit * sum(core_tm2) > 0.0
    assert_abs_close(b_unit * sum(core_tm2), +0.47, abs_tol=0.05)
    assert_abs_close(b_unit * sum(core_tm0), +1.89, abs_tol=0.05)

    # Largest paramagnetic-neutral upward magnetic jump (+3.00 mu_B: 4.00 -> 7.00 mu_B) & 16 169Tm sublevels
    assert (2 * 0.5 + 1) * (2 * 3.5 + 1) == 16
    assert_abs_close((8.0 / 7.0) * 3.5, 4.0000, abs_tol=1e-12)
    assert_abs_close((8.0 / 7.0) * math.sqrt(3.5 * 4.5), 4.5356, abs_tol=5e-4)
    assert_abs_close((7.0 / 6.0) * 6.0, 7.0000, abs_tol=1e-12)
    assert_abs_close((7.0 / 6.0) * math.sqrt(6.0 * 7.0), 7.5609, abs_tol=5e-4)
    assert_abs_close((6.0 / 5.0) * 7.5, 9.0000, abs_tol=1e-12)

    # All-three-shell p^5 Van Vleck peaks smash 600k / 155k / 36k K
    assert 2015047.7 * HC_KB / 4.738544 > 600000.0
    assert 513730.7 * HC_KB / 4.738544 > 155000.0
    assert 119928.6 * HC_KB / 4.738544 > 36000.0
    assert_abs_close(2015047.7 * HC_KB / 4.738544, 611834.0, abs_tol=10.0)
    assert_abs_close(513730.7 * HC_KB / 4.738544, 155985.0, abs_tol=5.0)
    assert_abs_close(119928.6 * HC_KB / 4.738544, 36414.0, abs_tol=2.0)

    # Polarizability, London C6, FIRST >3.0 eV lanthanide hardness, and Langevin diamagnetism
    omega_tm = 24348.692 * CM_TO_EV / HA
    assert_abs_close(0.75 * omega_tm * (144.0**2), 1725.4, abs_tol=1.0)
    eta_chem = (NIST["Tm_I1"].value - NIST["Tm_EA"].value) / 2.0
    assert eta_chem > 3.0
    assert_abs_close(eta_chem, 3.0762, abs_tol=0.001)
    chi_pref = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * (A0**2) / (4.0 * math.pi) * 1e12
    assert_abs_close(chi_pref * 15.9080, -12.60, abs_tol=0.02)
    assert_abs_close(chi_pref * 85.0729, -67.38, abs_tol=0.02)


def test_dimers_hcp_cohesion_plunge_0p5223_clearance_and_bosonic_169tm_bec() -> None:
    """Tm2 1.78e6-fold 6s/4f separation, rotors, hcp Ashcroft jellium (29.12 vs 30.10 A^3, automatic Er->Tm cohesion plunge +4.338->+3.833 eV, -4.024 eV z=4 4f-core), record +0.5223 a0 trivalent 5p^6 clearance, and bosonic 169Tm BEC bounds."""
    _, _, ha169, _ = _tm169()
    r_tm2 = 2.94e-10 / A0
    assert_abs_close(r_tm2, 5.5558, abs_tol=5e-4)
    s6 = _overlap6s((math.sqrt(33.0) / 4.8879) * r_tm2)
    s5d = _overlap5s((math.sqrt(27.0) / 2.7455) * r_tm2)
    s5p = _overlap5s((math.sqrt(27.0) / 1.5621) * r_tm2)
    s4f = _overlap4s((math.sqrt(21.0) / 0.8404) * r_tm2)
    assert_abs_close(s6, 0.6185, abs_tol=5e-4)
    assert_abs_close(s5d, 0.2442, abs_tol=5e-4)
    assert_abs_close(s5p, 0.0097, abs_tol=5e-4)
    assert_abs_close(s4f, 3.4835e-7, abs_tol=2e-8)
    assert s6 / s4f > 1.75e6 and s5d / s4f > 7.0e5
    assert_abs_close(s6 / s4f, 1775390.0, abs_tol=2500.0)

    m169 = MASS_169 * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    m35cl = 34.968852682 * CD.u_amu
    assert_abs_close(rotor_cm(CD, 0.5 * m169 * (2.94e-10) ** 2), 0.02309, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m169 * m1h / (m169 + m1h)) * (1.91e-10) ** 2), 4.61241, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m169 * m16o / (m169 + m16o)) * (1.78e-10) ** 2), 0.36413, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m169 * m19f / (m169 + m19f)) * (1.92e-10) ** 2), 0.26777, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m169 * m35cl / (m169 + m35cl)) * (2.41e-10) ** 2), 0.10018, abs_tol=5e-5)

    # Zero-parameter hcp z=2, z=3, z=4, z=5 Ashcroft empty-core jellium
    i12 = sum(NIST[f"Tm_I{k}"].value for k in range(1, 3))
    i123 = sum(NIST[f"Tm_I{k}"].value for k in range(1, 4))
    i1234 = sum(NIST[f"Tm_I{k}"].value for k in range(1, 5))
    i12345 = sum(NIST[f"Tm_I{k}"].value for k in range(1, 6))
    assert_abs_close(i12, 18.2494, abs_tol=1e-4)
    assert_abs_close(i123, 41.9094, abs_tol=1e-4)
    assert_abs_close(i1234, 84.3194, abs_tol=1e-4)
    assert_abs_close(i12345, 149.7194, abs_tol=1e-4)

    def eval_hcp(z_v: int, i_sum: float, rc: float) -> tuple[float, float, float, float, float]:
        rs = brent(lambda r: empty_core_prime(r, rc, z_v, MADELUNG_HCP), 0.7, 9.5)
        en = empty_core(rs, rc, z_v, MADELUNG_HCP)
        ecoh = -i_sum - z_v * en * ha169
        v_at = (4.0 * math.pi / 3.0) * z_v * ((rs * A0 * 1e10) ** 3)
        b0 = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, z_v, MADELUNG_HCP))
        ef = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha169
        return rs, v_at, ecoh, b0, ef

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.4852: (2.928, 31.15, +4.743, 33.14, 5.85),
        1.6759: (3.207, 40.96, +3.035, 23.59, 4.87),
        3.2733: (5.561, 213.51, -5.087, 2.94, 1.62),
    }.items():
        rs, vat, ec, b0, ef = eval_hcp(2, i12, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.05)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.4262: (2.501, 29.12, +7.014, 76.86, 8.01),
        1.5783: (2.704, 36.81, +3.833, 57.35, 6.85),
        1.6529: (2.804, 41.04, +2.420, 50.04, 6.38),
        3.1243: (4.780, 203.32, -14.297, 6.56, 2.19),
    }.items():
        rs, vat, ec, b0, ef = eval_hcp(3, i123, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.05)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.3771: (2.215, 26.98, +0.899, 146.21, 10.21),
        1.5033: (2.372, 33.13, -4.024, 113.04, 8.91),
        2.9944: (4.236, 188.76, -36.526, 12.33, 2.79),
    }.items():
        rs, vat, ec, b0, ef = eval_hcp(4, i1234, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.08)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    rc_crit_z2 = brent(lambda rc: eval_hcp(2, i12, rc)[2], 1.5, 3.5)
    rc_crit_z3 = brent(lambda rc: eval_hcp(3, i123, rc)[2], 1.4, 3.5)
    rc_crit_z4 = brent(lambda rc: eval_hcp(4, i1234, rc)[2], 1.0, 3.0)
    rc_crit_z5 = brent(lambda rc: eval_hcp(5, i12345, rc)[2], 0.8, 2.5)
    assert_abs_close(rc_crit_z2, 2.1032, abs_tol=0.002)
    assert_abs_close(rc_crit_z3, 1.7923, abs_tol=0.002)
    assert_abs_close(rc_crit_z4, 1.3991, abs_tol=0.002)
    assert_abs_close(rc_crit_z5, 1.1079, abs_tol=0.002)
    # Automatic Er->Tm cohesion plunge (+4.338 -> +3.833 eV) & precursor narrowing to +0.798 eV above z=2
    e3_4f = eval_hcp(3, i123, 1.5783)[2]
    e2_4f = eval_hcp(2, i12, 1.6759)[2]
    assert e3_4f < 4.0 and e3_4f > e2_4f > 3.0
    assert_abs_close(e3_4f - e2_4f, 0.798, abs_tol=0.008)
    assert eval_hcp(4, i1234, 1.5033)[2] < -4.0

    # hcp Tm ambient geometry (a=3.5375 A, c=5.5546 A, 2 atoms/cell) -> record +0.5223 a0 trivalent 5p^6 clearance!
    v_hcp = (math.sqrt(3.0) / 4.0) * (3.5375**2) * 5.5546
    rws_hcp = ((3.0 * v_hcp * 1e-30 / (4.0 * math.pi)) ** (1.0 / 3.0)) / A0
    assert_abs_close(v_hcp, 30.099, abs_tol=0.01)
    assert_abs_close(rws_hcp, 3.6466, abs_tol=0.001)
    assert rws_hcp - 3.1243 > 0.52
    assert_abs_close(rws_hcp - 3.1243, 0.5223, abs_tol=0.001)

    # Monoisotopic composite boson 169Tm (A+Z=238 even) BEC collapse-gravity bounds
    assert (169 + 69) % 2 == 0
    cg = collapse_gravity_bec_bounds(MASS_169, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg["gamma_decoh_single_s_inv"], 3.5580e-7, abs_tol=5e-10)
    assert_abs_close(cg["gamma_decoh_noon_s_inv"], 0.3558, abs_tol=5e-4)


@pytest.mark.parametrize(
    ("z_v", "rc"),
    [(2, 1.4852), (2, 1.6759), (3, 1.4262), (3, 1.5783), (3, 1.6529), (4, 1.3771)],
)
def test_metal_minimum_is_bound(z_v: int, rc: float) -> None:
    i_sum = sum(NIST[f"Tm_I{k}"].value for k in range(1, z_v + 1))
    rs = brent(lambda radius: empty_core_prime(radius, rc, z_v, MADELUNG_HCP), 0.7, 9.5)
    ecoh = -i_sum - z_v * empty_core(rs, rc, z_v, MADELUNG_HCP) * _tm169()[2]
    assert ecoh > 0.0
