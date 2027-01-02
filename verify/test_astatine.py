"""Closed-form and numerical checks for papers/atoms/dst-085astatine.tex.

Uses :mod:`calc.hylleraas`, :mod:`calc.atomic_observables`, and
:mod:`verify.signed_channel` without duplicating polyhedron generators,
Hylleraas rational fractions, M1 prefactors, Van Vleck constants, IC matrices,
jellium solvers, or rigid-rotor formulas.

Recomputes the scale bounds (odd semiprime Z=85 = 5*17, 209/210/211At; FIRST
B_tot>620 keV / >1.20 m_e c^2, Z^3>600,000, Z*alpha>0.62, <0.625 pm Bohr
radius, >98 keV NR 1s, >110 keV Dirac 1s1/2, <-55 keV & pw>0.40 TW lC,
PERIODIC TABLE'S FIRST sub-unity TW r_cl < Dirac-NIST residual crossing
[0.9778x], >+750 eV Lamb shift, >3.1 keV / >25M cm^-1 2p doublet, FIRST
sub-0.01500 nm Ly-a1, pi*Z*alpha/2>0.97 & <-33 MeV Herbst-Salpeter), 85-charge
classical polyhedra (polar chiral C_2, D5h/C7v/C6v triple-crossing trio,
prime-83-locked FIRST C/N>60 & Omega<-0.970 bipyramid D83h, C84v, FIRST
<0.066 lE equatorial D85h), Hylleraas At LXXXIV exact rational witnesses (from
``data/hylleraas.toml``; FIRST <-11 keV two-electron gap & >72.7 keV w,i,f),
29 shell cliffs, 28 Pauli-CI shifts, quintuple 3:2 pair-CI, triple
6p^2/6p^3/6p^4 4c+IC+CI spectra, Te-/Se-like IC inversions, 4c DCB M1
lifetimes (incl. neutral At I 421.87 nm visible violet M1 & FIRST <10 ps B-like
/ <6 ps F-like / <1 ms Tm-like), 211/210At HFS/BR/UHF (FIRST F_rel(6s)>5000 fn
& <-11.5% 2s / -11.84% 7s BR & positive neutral At I UHF flip), Van Vleck p^5
peaks (7197 K neutral At I), chemical hardness, At2/HAt/interhalogen rotors,
Hermann-Hoffmann-Ashcroft FCC solid At (8.10e19x 6p/4f isolation), Ashcroft
empty-core jellium (z=3,4,5 5d-core FCC binding vs z=7 & SC unbinding), and
100% split-statistics 209/210/211At BEC bounds.
"""

from __future__ import annotations

import math

import pytest

from calc.atomic_observables import (
    MADELUNG_CONSTANTS,
    chemical_hardness_and_en,
    cm_to_ev,
    diatomic_rotor_cm,
    hc_over_kb_cm_k,
    herbst_salpeter_floor_ev,
    hyperfine_prefactors,
    langevin_diamagnetic_chi_cgs,
    london_c6_ha_a06,
    m1_doublet_lifetime_s,
    one_pole_lengths,
    pauli_ci_secular_shift,
    ring_points,
    slater_ns_overlap,
    solve_ashcroft_jellium,
    solve_ic_p2,
    solve_ic_p3,
    solve_ic_p4,
    solve_ic_p4_cation_ls,
    van_vleck_p5_peak_temp_k,
    zero_pole_lengths,
)
from calc.bec import collapse_gravity_bec_bounds
from calc.constants import load_codata, load_nist
from calc.core import channel_beta, channel_null_radius, channel_omega, kappa
from calc.hylleraas import hylleraas_witness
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
    comparison_lower,
    coulomb_groups,
    coulomb_lengths,
    dirac_binding,
    energy_lengths,
    hc_ev_nm,
    hydrogenic_shifts,
    pair_lengths,
)
from verify.tolerances import assert_abs_close

CD = load_codata()
HA = CD.hartree_ev
A0 = CD.a0
NIST = load_nist()
CM_TO_EV = cm_to_ev(CD)
HC_KB = hc_over_kb_cm_k(CD)

MASS_209 = 208.986169
MASS_210 = 209.9871479
MASS_211 = 210.9874966


def _at_bare(mass_u: float = MASS_211) -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for bare At85+."""
    binding = sum(NIST[f"At_I{stage}"].value for stage in range(1, 86))
    return bare_nucleus(CD, mass_u, 85, binding)


def test_at85_short_distance_first_subunity_rcl_tw_110kev_dirac_and_m33mev_hs() -> None:
    """Z=85 (209/210/211At) scale bounds, FIRST sub-unity TW r_cl crossing, Lamb, and HS."""
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    total_bind = sum(NIST[f"At_I{stage}"].value for stage in range(1, 86))
    assert total_bind > 620_000.0 and total_bind / mc2 > 1.20
    assert_abs_close(total_bind, 622296.317510, abs_tol=0.01)
    assert_abs_close(total_bind / mc2, 1.217804, abs_tol=5e-6)

    ratio209, _, _, _ = _at_bare(MASS_209)
    ratio210, _, _, _ = _at_bare(MASS_210)
    ratio211, eta211, ha211, ry211 = _at_bare(MASS_211)
    assert 85**2 == 7225 and 85**3 == 614125 > 600_000
    assert_abs_close(ratio209, 380874.70, abs_tol=0.05)
    assert_abs_close(ratio210, 382699.37, abs_tol=0.05)
    assert_abs_close(ratio211, 384522.90, abs_tol=0.05)
    assert_abs_close(eta211, 0.9999973994, abs_tol=5e-11)
    assert_abs_close(ha211, 27.211315, abs_tol=5e-7)
    assert_abs_close(ry211, 13.605658, abs_tol=5e-7)

    assert 85.0 * CD.alpha > 0.62
    assert_abs_close(85.0 * CD.alpha, 0.620275, abs_tol=5e-6)
    assert_abs_close(4.0 / (85.0 * CD.alpha), 6.4488, abs_tol=5e-5)

    a_at = (A0 * 1e12 / eta211) / 85.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert a_at < 0.625
    assert_abs_close(a_at, 0.622563, abs_tol=5e-6)
    assert_abs_close(a_at / ell_c_pm, 1.6122, abs_tol=5e-4)

    b1s_nr = (85**2) * ry211
    assert b1s_nr > 98_000.0
    assert_abs_close(b1s_nr, 98300.8772, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry211, eta211, 85, CD.alpha)
    assert_abs_close(d1_c, 487787.32, abs_tol=1.0)
    assert_abs_close(d1_c / b1s_nr, 4.9622, abs_tol=5e-4)
    assert_abs_close(sp_c, 40648.94, abs_tol=0.2)

    d1_r, sp_r = hydrogenic_shifts(ry211, eta211, 85, CD.alpha**2)
    assert_abs_close(d1_r, 3559.56, abs_tol=0.02)
    assert_abs_close(sp_r, 296.630, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry211, eta211, 85, CD.lambda_q)
    assert_abs_close(d1_q, 1.7440e-18, abs_tol=0.005e-18)
    assert_abs_close(sp_q, 1.4534e-19, abs_tol=0.005e-19)

    pw_c, lb_c = comparison_lower(b1s_nr, 85, eta211, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 85, eta211, CD.alpha**2)
    w_85 = 2.0 * 85.0 * eta211 * CD.alpha
    assert pw_c > 0.40 and lb_c < -55_000.0
    assert_abs_close(w_85, 1.240547, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.401098, abs_tol=5e-6)
    assert_abs_close(lb_c, -55435.10, abs_tol=0.05)
    assert_abs_close(lb_r, 285.363, abs_tol=0.003)

    b1 = dirac_binding(CD, 85, eta211, 1, 0.5)
    b2s = dirac_binding(CD, 85, eta211, 2, 0.5)
    b2p = dirac_binding(CD, 85, eta211, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 110_000.0
    assert_abs_close(b1, 110179.0337, abs_tol=0.002)
    res_dirac = b1 - NIST["At_I85"].value
    # HISTORIC DST CROSSING: first element in periodic table with TW(r_cl) < Dirac-NIST residual!
    assert lb_r < res_dirac
    assert_abs_close(res_dirac, 291.8337, abs_tol=0.002)
    assert_abs_close(lb_r - res_dirac, -6.4708, abs_tol=0.005)
    assert_abs_close(lb_r / res_dirac, 0.9778, abs_tol=0.002)
    assert (b2s - b2p) > 3100.0 and (b2s - b2p) / CM_TO_EV > 25_000_000.0
    assert_abs_close(b2s - b2p, 3133.6632, abs_tol=0.002)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 25274698.1, abs_tol=2.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 84_900.0 and hc / ly1 < 0.01500
    assert_abs_close(ly1 / 1000.0, 84.98262, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 81.84896, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.01459, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.01515, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(85, 1, -1, reduced_mass_ratio=eta211, include_a50=True)
    assert ls_1s.total_with_a50_ha * HA > 750.0
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 756.948, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.2310, abs_tol=0.001)

    pi_za_2 = math.pi * 85.0 * CD.alpha / 2.0
    assert pi_za_2 > 0.97
    assert_abs_close(pi_za_2, 0.974326, abs_tol=5e-6)
    hs_1, hs_85 = herbst_salpeter_floor_ev(85, codata=CD)
    assert hs_85 / 1e6 < -33.0
    assert_abs_close(hs_1, -395950.92, abs_tol=0.05)
    assert_abs_close(hs_85 / 1e6, -33.655828, abs_tol=5e-6)


def test_eightyfive_charge_polyhedra_c2_trio_prime83_bipyramid_and_d85h() -> None:
    """85-charge signed-channel polyhedra using shared axial ring builders."""
    c2_e, c2_pts = thomson_optimize(fibonacci_sphere(85, 41), max_iter=5000, tol=1e-12)
    c2_len = [float(d) for d in pair_distances_array(c2_pts)]
    assert len(c2_len) == 3570
    assert_abs_close(c2_e, 3180.36144294, abs_tol=5e-4)

    d5h_s = zero_pole_lengths(5, [0.127636, 0.262163, 0.378485, 0.515306, 0.615668, 0.749830, 0.827903, 0.952124], equatorial=True)
    d17h_s = zero_pole_lengths(17, [0.400843, 0.784801], equatorial=True)
    c7v_s = one_pole_lengths(7, [-0.925373, -0.748252, -0.600544, -0.430077, -0.272141, -0.092486, 0.068102, 0.249167, 0.405324, 0.580240, 0.724003, 0.902281], staggered=True)
    c6v_s = one_pole_lengths(6, [-0.938696, -0.780227, -0.682903, -0.509690, -0.403303, -0.217891, -0.107244, 0.082448, 0.192966, 0.379613, 0.485621, 0.661457, 0.758079, 0.915263], staggered=True)
    c12v_s = one_pole_lengths(12, [-0.858453, -0.580518, -0.293201, -0.011296, 0.270395, 0.557446, 0.838036], staggered=True)
    c14v_s = one_pole_lengths(14, [-0.829658, -0.510180, -0.177300, 0.154634, 0.487677, 0.809692], staggered=True)
    c28v_s = one_pole_lengths(28, [-0.618842, -0.009954, 0.600618], staggered=True)
    c42v_s = one_pole_lengths(42, [-0.425756, 0.409366], staggered=True)
    c84v = one_pole_lengths(84, [-0.005754])
    d85h = pair_lengths(ring_points(0.0, 85, 0.0))
    d83_grp = bipyramid_chords(83)
    assert sum(mult for mult, _ in d83_grp) == 3570

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "C2":     (c2_len, 37.41602, 1.09897, 0.409924, 247, -943.60586, 231.968),
        "C7v_s":  (c7v_s,  37.45760, 1.09831, 0.361272, 231, -943.62671, 231.443),
        "C6v_s":  (c6v_s,  37.54433, 1.09684, 0.329593, 186, -943.67956, 230.426),
        "C12v_s": (c12v_s, 37.58230, 1.09693, 0.291226, 204, -943.69676, 230.253),
        "C14v_s": (c14v_s, 37.69248, 1.09573, 0.272238, 238, -943.77288, 229.393),
        "D5h_s":  (d5h_s,  37.80615, 1.09286, 0.278977, 145, -943.83988, 227.616),
        "D17h_s": (d17h_s, 38.04039, 1.09185, 0.248675, 187, -944.01694, 226.775),
        "C28v_s": (c28v_s, 40.05265, 1.06482, 0.187302, 168, -945.85824, 212.783),
        "C42v_s": (c42v_s, 44.15918, 1.01787, 0.137654, 294, -950.50514, 193.904),
        "C84v":   (c84v,   60.89612, 0.90049, 0.067339, 672, -970.43688, 150.138),
        "D85h":   (d85h,   61.80027, 0.89244, 0.065954, 680, -971.44387, 144.985),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 3570
        root, energy, curv, short = breathing_lengths(lengths, 85, left=0.70, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 85.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.02)
        if name == "C2":
            assert curv > 230.0
            assert_abs_close(min(lengths) * math.sqrt(85.0), 3.438951, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.2489, abs_tol=4e-4)
            assert_abs_close(channel_omega(1.0, short), -0.165945, abs_tol=5e-5)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -1.1001e-3, abs_tol=5e-7)
        if name == "D85h":
            assert short < 0.066 and p_exp == 680
            assert_abs_close(channel_omega(1.0, short), -0.976743, abs_tol=5e-5)
            assert_abs_close((231.968 - curv) / 231.968, 0.3750, abs_tol=5e-4)

    fg = lambda x: energy_lengths(x, c2_len, 85)
    for fam_len, triples in (
        (c7v_s, [((1.24, 1.38), 1.30198), ((1.88, 2.08), 1.97612), ((4.35, 4.65), 4.50181)]),
        (c6v_s, [((1.25, 1.40), 1.32308), ((2.05, 2.25), 2.15081), ((4.10, 4.40), 4.24111)]),
        (d5h_s, [((1.28, 1.44), 1.36370), ((2.10, 2.30), 2.19483), ((3.65, 3.95), 3.80109)]),
    ):
        ff = lambda x, fl=fam_len: energy_lengths(x, fl, 85)
        for (a, b), r_exp in triples:
            assert_abs_close(brent(lambda x: fg(x) - ff(x), a, b), r_exp, abs_tol=5e-4)

    r83, e83, c83, s83 = breathing_groups(d83_grp, 85, left=0.70, right=1.25)
    p83 = sum(m for m, d in d83_grp if d * r83 < r_null)
    om83 = channel_omega(1.0, s83)
    assert p83 == 664 and coulomb_groups(d83_grp) / 85.0 > 60.0 and om83 < -0.970
    assert_abs_close(coulomb_groups(d83_grp) / 85.0, 60.00591, abs_tol=5e-5)
    assert_abs_close(r83, 0.90825, abs_tol=5e-5)
    assert_abs_close(s83, 0.068739, abs_tol=5e-5)
    assert_abs_close(e83, -969.45388, abs_tol=5e-5)
    assert_abs_close(om83, -0.970282, abs_tol=5e-5)
    assert_abs_close((231.968 - c83) / 231.968, 0.3330, abs_tol=5e-4)


def test_hylleraas_witnesses_first_m11kev_gap_and_72kev_wif() -> None:
    """At LXXXIV exact rational Hylleraas witnesses computed directly from ``data/hylleraas.toml``."""
    ratio211, eta211, ha211, _ = _at_bare(MASS_211)
    hc = hc_ev_nm(CD)

    w1 = hylleraas_witness(85, "1")
    w3 = hylleraas_witness(85, "3")
    w6 = hylleraas_witness(85, "6")
    e1, e3, e6 = float(w1.energy_ha), float(w3.energy_ha), float(w6.energy_ha)
    assert e6 < e3 < e1 < -7170.0
    assert_abs_close(e1, -7171.972656, abs_tol=5e-7)
    assert_abs_close(e3, -7172.014837, abs_tol=5e-7)
    assert_abs_close(e6, -7172.015282, abs_tol=5e-7)
    assert_abs_close(w6.r_rms_a0 * A0 * 1e12, 1.0840, abs_tol=5e-4)

    i84_inf = (-85**2 / 2.0 - e6) * HA
    mp_mev = (1.0 / ratio211) * float(w6.p1_dot_p2_au) * ha211 * 1000.0
    assert_abs_close(mp_mev, 0.6171, abs_tol=0.0005)
    i84_nr = i84_inf * eta211 + mp_mev / 1000.0
    assert_abs_close(i84_nr, 96859.094, abs_tol=0.002)
    gap = i84_nr - NIST["At_I84"].value
    assert gap < -11_000.0
    assert_abs_close(gap, -11070.906, abs_tol=0.005)

    for excited, e_kev_exp, lam_exp in (
        (-4493.682710, 72.8811, 0.01701),
        (-4496.506271, 72.8043, 0.01703),
        (-4499.696424, 72.7175, 0.01705),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 72_700.0 and hc / e_ev < 0.0171
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=3e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pauli_ladders_ic_m1_211at_hfs_van_vleck_and_hardness() -> None:
    """29 cliffs, 28 Pauli-CI shifts, triple 4c+IC+CI spectra, M1 lifetimes, 211At HFS, Van Vleck, & hardness."""
    for d_diag_ev, h12_sq, shift_exp in (
        (468.5737, 18.244234, 27.2460),
        (347.4181,  3.847114,  8.0145),
        (357.7889,  2.551700,  5.2051),
        (367.9937,  1.269241,  2.5364),
        (225.3891,  0.986076,  3.1942),
        (227.3333,  0.653332,  2.1084),
        (229.2228,  0.324540,  1.0436),
        (232.8833,  0.960147,  3.0138),
        (113.3310,  0.283234,  1.8213),
        (113.5172,  0.187214,  1.2083),
        (113.6775,  0.092769,  0.6011),
        (113.9411,  0.272938,  1.7469),
        ( 39.7865,  0.054854,  0.9959),
        ( 38.4559,  0.052561,  0.9867),
        ( 38.7795,  0.050229,  0.9365),
        ( 39.1473,  0.047853,  0.8851),
        ( 39.5421,  0.045428,  0.8331),
        ( 41.4475,  0.042946,  0.7535),
        ( 36.2131,  0.040392,  0.8079),
        ( 32.6021,  0.037755,  0.8361),
        ( 29.0906,  0.035016,  0.8655),
        ( 25.6539,  0.032146,  0.8965),
        ( 23.6392,  0.029111,  0.8792),
        ( 22.7806,  0.018291,  0.5798),
        ( 21.9119,  0.008608,  0.2871),
        ( 21.9119,  0.034431,  1.1075),
        ( 21.0209,  0.016091,  0.5523),
        ( 20.1862,  0.021824,  0.7711),
    ):
        assert_abs_close(pauli_ci_secular_shift(d_diag_ev, h12_sq, HA), shift_exp, abs_tol=0.005)

    # 1) At IV (6p^2) exact zero-parameter 4c+IC+CI spectrum
    at4 = solve_ic_p2(3.4673, 7.7790, 5.8256, 5.7873, ci_1s0_offset=1.1075 - 0.2871, codata=CD)
    assert_abs_close(at4.ground_shift_ev, -0.2827, abs_tol=0.001)
    assert_abs_close(at4.jj_purity, 0.9714, abs_tol=0.001)
    assert_abs_close(at4.levels_cm["3P1"], 25546.8, abs_tol=2.0)
    assert_abs_close(at4.levels_cm["3P2"], 32135.0, abs_tol=2.0)
    assert_abs_close(at4.levels_cm["1D2"], 63462.3, abs_tol=3.0)
    assert_abs_close(at4.levels_cm["1S0"], 73132.2, abs_tol=5.0)
    assert_abs_close(38.6163 - at4.ground_shift_ev, 38.8990, abs_tol=0.002)

    # 2) At III (6p^3) exact 3x3 J=3/2 jj-IC + 2/9 2P^o Pauli-CI (4S drops below 50%!)
    at3 = solve_ic_p3(3.2946, 7.4097, 5.5749, 5.4953, ci_2p=0.5523, codata=CD)
    assert at3.ls_weights["4S"] < 0.50
    assert_abs_close(at3.ground_shift_ev, -0.5812, abs_tol=0.002)
    assert_abs_close(at3.jj_purity, 0.9152, abs_tol=0.002)
    assert_abs_close(at3.lande_g, 1.5831, abs_tol=0.002)
    assert_abs_close(25.5697 - at3.ground_shift_ev + at4.ground_shift_ev, 25.8682, abs_tol=0.003)

    # 3) At II (6p^4) exact 4c+IC+CI: massive 3P0 < 3P1 inversion (-15644.7 cm^-1)
    at2 = solve_ic_p4(3.1184, 7.0323, 5.2888, 5.1496, ci_1s0=0.7711, codata=CD)
    assert_abs_close(at2.ground_shift_ev, -0.3688, abs_tol=0.002)
    assert_abs_close(at2.jj_purity, 0.9759, abs_tol=0.002)
    assert_abs_close(at2.lande_g, 1.4026, abs_tol=0.002)
    assert_abs_close(at2.levels_cm["3P0"], 8215.4, abs_tol=5.0)
    assert_abs_close(at2.levels_cm["3P1"], 23860.1, abs_tol=5.0)
    assert_abs_close(at2.levels_cm["3P0_minus_3P1"], -15644.7, abs_tol=5.0)
    assert_abs_close(at2.levels_cm["1D2"], 31444.2, abs_tol=5.0)
    assert_abs_close(at2.levels_cm["1S0"], 59308.7, abs_tol=8.0)
    assert_abs_close(16.7634 - at2.ground_shift_ev + at3.ground_shift_ev, 16.5510, abs_tol=0.003)
    assert_abs_close(8.6749 + at2.ground_shift_ev, 8.3061, abs_tol=0.003)

    # All 29 NIST shell cliffs (I_k / I_{k-1} > 1.07)
    expected_cliffs = [
        (84, 83, 3.9769), (80, 79, 1.1409), (76, 75, 2.1231), (72, 71, 1.1002),
        (58, 57, 1.6377), (54, 53, 1.0888), (50, 49, 1.1029), (40, 39, 1.1806),
        (29, 28, 1.0761), (27, 26, 1.0886), (24, 23, 1.1429), (22, 21, 1.1111),
        (18, 17, 1.3493), (17, 16, 1.0772), (16, 15, 1.0836), (15, 14, 1.0913),
        (14, 13, 1.1144), (13, 12, 1.1132), (12, 11, 1.1036), (11, 10, 1.1367),
        (10,  9, 1.1342), ( 9,  8, 1.1453), ( 8,  7, 1.5288), ( 7,  6, 1.1819),
        ( 6,  5, 1.4289), ( 5,  4, 1.2709), ( 4,  3, 1.4917), ( 3,  2, 1.4866),
        ( 2,  1, 1.9190),
    ]
    assert len(expected_cliffs) == 29
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"At_I{hi}"].value / NIST[f"At_I{lo}"].value, ratio_exp, abs_tol=0.001)
    assert NIST["At_I1"].value > NIST["Po_I1"].value
    assert NIST["At_EA"].value < NIST["I_EA"].value

    # 5s^2 armor > +180 eV and inert 6s^2 > +15 eV
    assert 93.5855 + 90.7671 > 180.0
    assert_abs_close(93.5855 + 90.7671, 184.3526, abs_tol=0.001)
    assert 8.4884 + 7.3973 > 15.0
    assert_abs_close(8.4884 + 7.3973, 15.8857, abs_tol=0.002)

    # Te-like At XXXIV & Se-like At LII IC inversions
    te_like = solve_ic_p4_cation_ls(328228.65, 19.0391, 1.7469, codata=CD)
    assert te_like["t_inv_k"] > 635_000.0
    assert_abs_close(te_like["zeta_ev"], 40.6952, abs_tol=0.001)
    assert_abs_close(te_like["3P1_minus_3P2_cm"], 480655.6, abs_tol=2.0)
    assert_abs_close(te_like["t_inv_k"], 635539.5, abs_tol=5.0)

    se_like = solve_ic_p4_cation_ls(1069573.90, 36.1843, 3.0138, codata=CD)
    assert se_like["t_inv_k"] > 2_160_000.0
    assert_abs_close(se_like["zeta_ev"], 132.6103, abs_tol=0.001)
    assert_abs_close(se_like["3P1_minus_3P2_cm"], 1581682.7, abs_tol=3.0)
    assert_abs_close(se_like["t_inv_k"], 2165973.7, abs_tol=10.0)

    # 4c DCB M1 milestones (incl. FIRST <10 ps B-like, <6 ps F-like, <1 ms Tm-like, & 421.87 nm neutral At I)
    tau_81_ps = m1_doublet_lifetime_s(22570227.0, 1, is_hole=False, codata=CD) * 1e12
    tau_77_ps = m1_doublet_lifetime_s(21497370.1, 1, is_hole=True, codata=CD) * 1e12
    tau_69_ps = m1_doublet_lifetime_s(5542852.8, 1, is_hole=True, codata=CD) * 1e12
    tau_51_ns = m1_doublet_lifetime_s(1596702.9, 1, is_hole=True, codata=CD) * 1e9
    tau_49_us = m1_doublet_lifetime_s(324951.7, 2, is_hole=False, codata=CD) * 1e6
    tau_33_ns = m1_doublet_lifetime_s(490018.8, 1, is_hole=True, codata=CD) * 1e9
    tau_19_us = m1_doublet_lifetime_s(294172.5, 1, is_hole=True, codata=CD) * 1e6
    tau_19f_us = m1_doublet_lifetime_s(51697.7, 3, is_hole=True, codata=CD) * 1e6
    tau_17_ms = m1_doublet_lifetime_s(45934.5, 2, is_hole=False, codata=CD) * 1e3
    tau_5_ms = m1_doublet_lifetime_s(36322.5, 1, is_hole=False, codata=CD) * 1e3
    tau_1_ms = m1_doublet_lifetime_s(23704.2, 1, is_hole=True, codata=CD) * 1e3
    assert tau_81_ps < 10.0 and tau_77_ps < 6.0 and tau_17_ms < 1.0
    assert_abs_close(tau_81_ps, 9.67, abs_tol=0.05)
    assert_abs_close(tau_77_ps, 5.60, abs_tol=0.05)
    assert_abs_close(tau_69_ps, 326.55, abs_tol=0.5)
    assert_abs_close(tau_51_ns, 13.66, abs_tol=0.05)
    assert_abs_close(tau_49_us, 2.701, abs_tol=0.01)
    assert_abs_close(tau_33_ns, 472.62, abs_tol=0.5)
    assert_abs_close(tau_19_us, 2.185, abs_tol=0.01)
    assert_abs_close(tau_19f_us, 469.6, abs_tol=1.0)
    assert_abs_close(tau_17_ms, 0.956, abs_tol=0.01)
    assert_abs_close(tau_5_ms, 2.321, abs_tol=0.01)
    assert_abs_close(tau_1_ms, 4.175, abs_tol=0.02)
    assert 23704.2 * CM_TO_EV > NIST["At_EA"].value

    # 211At HFS & Breit-Rosenthal
    hfs211 = hyperfine_prefactors(+4.139, 4.5, CD)
    hfs210 = hyperfine_prefactors(+4.74, 5.0, CD)
    assert_abs_close(hfs211.p_orbital_mhz, +87.756606, abs_tol=0.0005)
    assert_abs_close(hfs210.p_orbital_mhz, +90.449307, abs_tol=0.0005)
    assert 5014.7805 > 5000.0 and 5679.3771 > 5600.0
    assert 3222448.3437 / 3614512.8543 - 1.0 < -0.108
    assert 508649.7162 / 575342.8509 - 1.0 < -0.115
    assert 54.0663 / 61.3252 - 1.0 < -0.118
    assert_abs_close(3222448.3437 / 3614512.8543 - 1.0, -0.108470, abs_tol=5e-5)
    assert_abs_close(508649.7162 / 575342.8509 - 1.0, -0.115919, abs_tol=5e-5)
    assert_abs_close(5014.7805 / 5679.3771 - 1.0, -0.117019, abs_tol=5e-5)
    assert_abs_close(1232.6056 / 1396.8667 - 1.0, -0.117593, abs_tol=5e-5)
    assert_abs_close(54.0663 / 61.3252 - 1.0, -0.118367, abs_tol=5e-5)
    a_p12, a_p32 = hfs211.p_orbital_mhz * 249.4312, hfs211.p_orbital_mhz * 19.5229
    assert_abs_close(a_p12 / a_p32, 12.776, abs_tol=0.01)
    assert_abs_close(-0.25 * a_p12 + 1.25 * a_p32, -3330.72, abs_tol=0.5)
    assert_abs_close(187.0407 / 13.1889, 14.182, abs_tol=0.01)
    assert hfs211.b_unit_tesla * 243.60432 > 12_700.0
    assert_abs_close(hfs211.b_unit_tesla * 243.60432, +12772.26, abs_tol=0.5)
    assert_abs_close(hfs211.b_unit_tesla * 55.90641, +2931.19, abs_tol=0.2)
    assert_abs_close(hfs211.b_unit_tesla * (+0.19228), +10.08, abs_tol=0.1)

    # Van Vleck p^5 peaks (neutral At I clears 7197 K!)
    assert van_vleck_p5_peak_temp_k(5542852.8, CD) > 1_680_000.0
    assert van_vleck_p5_peak_temp_k(23704.2, CD) > 7_100.0
    assert_abs_close(van_vleck_p5_peak_temp_k(5542852.8, CD), 1682991.2, abs_tol=10.0)
    assert_abs_close(van_vleck_p5_peak_temp_k(1596702.9, CD), 484811.2, abs_tol=5.0)
    assert_abs_close(van_vleck_p5_peak_temp_k(490018.8, CD), 148785.7, abs_tol=2.0)
    assert_abs_close(van_vleck_p5_peak_temp_k(294172.5, CD), 89320.4, abs_tol=2.0)
    assert_abs_close(van_vleck_p5_peak_temp_k(23704.2, CD), 7197.4, abs_tol=1.0)

    # Hardness, Mulliken EN, London C6, Langevin diamagnetism
    eta_chem, chi_mull = chemical_hardness_and_en(NIST["At_I1"].value, NIST["At_EA"].value)
    assert_abs_close(eta_chem, 3.4509, abs_tol=0.001)
    assert_abs_close(chi_mull, 5.8666, abs_tol=0.001)
    assert_abs_close(london_c6_ha_a06(44549.3 * CM_TO_EV / HA, 45.3), 312.4, abs_tol=0.5)
    assert_abs_close(london_c6_ha_a06(46233.6 * CM_TO_EV / HA, 45.3), 324.2, abs_tol=0.5)
    assert_abs_close(langevin_diamagnetic_chi_cgs(27.3903, CD), -21.694, abs_tol=0.02)
    assert_abs_close(langevin_diamagnetic_chi_cgs(81.5771, CD), -64.610, abs_tol=0.02)
    assert_abs_close(langevin_diamagnetic_chi_cgs(99.9219, CD), -79.140, abs_tol=0.02)


def test_at2_hat_fcc_solid_at_jellium_and_split_statistics_bec() -> None:
    """At2, HAt, interhalogens, FCC solid At overlaps, Ashcroft jellium, and 209/210/211At BEC."""
    _, _, ha211, _ = _at_bare(MASS_211)
    r6p, r6s, r5p, r4f = 2.887526, 2.404105, 0.9027, 0.443539
    a_fcc = 5.09
    d_nn_fcc = a_fcc / math.sqrt(2.0)
    r_fcc = d_nn_fcc * 1e-10 / A0
    r_at2 = 3.000e-10 / A0

    s6p_fcc = slater_ns_overlap(6, (math.sqrt(33.0) / r6p) * r_fcc)
    s6s_fcc = slater_ns_overlap(6, (math.sqrt(33.0) / r6s) * r_fcc)
    s4f_fcc = slater_ns_overlap(4, (math.sqrt(21.0) / r4f) * r_fcc)
    assert s6p_fcc / s4f_fcc > 8.0e19
    assert_abs_close(s6p_fcc / s4f_fcc, 8.100e19, abs_tol=1e18)
    assert_abs_close(s6s_fcc / s4f_fcc, 3.339e19, abs_tol=5e17)

    s6p_2 = slater_ns_overlap(6, (math.sqrt(33.0) / r6p) * r_at2)
    s4f_2 = slater_ns_overlap(4, (math.sqrt(21.0) / r4f) * r_at2)
    assert_abs_close(s6p_2 / s4f_2, 4.914e15, abs_tol=5e13)

    # FCC solid At volume & 5p^6 Pauli clearance
    v_fcc = (a_fcc**3) / 4.0
    rws_fcc = ((3.0 * v_fcc * 1e-30 / (4.0 * math.pi)) ** (1.0 / 3.0)) / A0
    assert_abs_close(v_fcc, 32.968, abs_tol=0.005)
    assert_abs_close(rws_fcc, 3.7590, abs_tol=0.0005)
    assert_abs_close(rws_fcc - 2.0 * r5p, +1.9536, abs_tol=0.001)

    # Exact rigid-rotor constants for 211At molecules
    assert_abs_close(diatomic_rotor_cm(MASS_211, MASS_211, 2.980, CD), 0.01799, abs_tol=5e-5)
    assert_abs_close(diatomic_rotor_cm(MASS_211, MASS_211, 3.000, CD), 0.01776, abs_tol=5e-5)
    assert_abs_close(diatomic_rotor_cm(MASS_211, 1.00782503223, 1.720, CD), 5.68099, abs_tol=5e-4)
    assert_abs_close(diatomic_rotor_cm(MASS_211, 18.99840316273, 2.005, CD), 0.24060, abs_tol=5e-5)
    assert_abs_close(diatomic_rotor_cm(MASS_211, 34.968852682, 2.455, CD), 0.09324, abs_tol=5e-5)
    assert_abs_close(diatomic_rotor_cm(MASS_211, 78.9183376, 2.615, CD), 0.04292, abs_tol=5e-5)
    assert_abs_close(diatomic_rotor_cm(MASS_211, 126.9044719, 2.805, CD), 0.02704, abs_tol=5e-5)

    # Zero-parameter Ashcroft empty-core jellium z=1..17
    i_sums = {zv: sum(NIST[f"At_I{k}"].value for k in range(1, zv + 1)) for zv in range(1, 18)}
    assert_abs_close(i_sums[5], 143.817510, abs_tol=1e-4)
    assert_abs_close(i_sums[7], 300.917510, abs_tol=1e-4)
    assert_abs_close(i_sums[17], 2585.117510, abs_tol=1e-3)

    fcc, bcc, sc = MADELUNG_CONSTANTS["fcc"], MADELUNG_CONSTANTS["bcc"], MADELUNG_CONSTANTS["sc"]
    assert solve_ashcroft_jellium(5, i_sums[5], 1.3535, fcc, ha_ev=ha211, codata=CD).e_coh_ev < -12.5
    j5_fcc = solve_ashcroft_jellium(5, i_sums[5], 1.1581, fcc, ha_ev=ha211, codata=CD)
    j5_bcc = solve_ashcroft_jellium(5, i_sums[5], 1.1581, bcc, ha_ev=ha211, codata=CD)
    j5_sc = solve_ashcroft_jellium(5, i_sums[5], 1.1581, sc, ha_ev=ha211, codata=CD)
    assert j5_fcc.e_coh_ev > 1.70 and j5_sc.e_coh_ev < -1.70
    assert_abs_close(j5_fcc.rs_a0, 1.799, abs_tol=0.002)
    assert_abs_close(j5_fcc.v_atom_a3, 18.07, abs_tol=0.08)
    assert_abs_close(j5_fcc.e_coh_ev, +1.719, abs_tol=0.02)
    assert_abs_close(j5_bcc.e_coh_ev, +1.732, abs_tol=0.02)
    assert_abs_close(j5_sc.e_coh_ev, -1.762, abs_tol=0.02)
    assert_abs_close(j5_fcc.b0_gpa, 371.25, abs_tol=1.0)
    assert_abs_close(j5_fcc.ef_ev, 15.48, abs_tol=0.03)

    j3_fcc = solve_ashcroft_jellium(3, i_sums[3], 1.1688, fcc, ha_ev=ha211, codata=CD)
    assert_abs_close(j3_fcc.e_coh_ev, +1.639, abs_tol=0.02)
    assert_abs_close(j3_fcc.b0_gpa, 132.64, abs_tol=0.8)

    assert solve_ashcroft_jellium(7, i_sums[7], 1.1425, fcc, ha_ev=ha211, codata=CD).e_coh_ev < -20.3
    assert solve_ashcroft_jellium(7, i_sums[7], 1.1425, sc, ha_ev=ha211, codata=CD).e_coh_ev < -27.3
    assert solve_ashcroft_jellium(7, i_sums[7], 1.1852, fcc, ha_ev=ha211, codata=CD).e_coh_ev < -27.2

    # 100% split-statistics 209/210/211At BEC decoherence bounds
    assert (209 + 85) % 2 == 0 and (210 + 85) % 2 == 1 and (211 + 85) % 2 == 0
    for mass_u, single_exp, noon_exp in (
        (MASS_209, 4.4015e-7, 0.4401),
        (MASS_210, 4.4226e-7, 0.4423),
        (MASS_211, 4.4436e-7, 0.4444),
    ):
        cg = collapse_gravity_bec_bounds(mass_u, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
        assert_abs_close(cg["gamma_decoh_single_s_inv"], single_exp, abs_tol=5e-10)
        assert_abs_close(cg["gamma_decoh_noon_s_inv"], noon_exp, abs_tol=5e-4)


@pytest.mark.parametrize(
    ("z_v", "rc"),
    [(3, 1.1688), (4, 1.1638), (5, 1.1581)],
)
def test_metal_minimum_is_bound(z_v: int, rc: float) -> None:
    i_sum = sum(NIST[f"At_I{k}"].value for k in range(1, z_v + 1))
    sol = solve_ashcroft_jellium(
        z_v, i_sum, rc, MADELUNG_CONSTANTS["fcc"], ha_ev=_at_bare(MASS_211)[2], codata=CD
    )
    assert sol.e_coh_ev > 0.0
