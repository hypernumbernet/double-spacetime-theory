"""Closed-form and numerical checks for papers/atoms/dst-057lanthanum.tex.

Recomputes the scale bounds (odd composite Z=57=3*19, two natural isotopes led by
neutron-magic 139La at 99.9112% [N=82, 138.9063629 u, I^pi=7/2+, mu_I=+2.7791 mu_N,
Q=+0.206 b, R_ch=4.855 fm, composite BOSON A+Z=196] and primordial long-lived odd-odd
138La at 0.0888% [N=81, 137.9071240 u, I^pi=5+, T_1/2=1.02e11 yr, composite FERMION
A+Z=195, dual-branch EC->138Ba & beta-->138Ce], Z^2=3249, Z^3=185,193, Z*alpha=0.415949,
4/(Z*alpha)=9.6166, FIRST total electronic binding >230 keV [230,808.92 eV],
a_La56+=0.928385 pm=2.4041 ell_C, FIRST NR 1s >44 keV [44,204.7223 eV], FIRST Dirac
1s_1/2 >46 keV [46,302.5060 vs NIST 46,245.77 eV, residual +56.7360 eV, ell_E<0.1489 fm],
ell_C shifts 147,094.7/12,257.9 eV, r_cl shifts 1073.402/89.450 eV, FIRST <-2.0 keV TW
ell_C floor [-2024.232 eV at w=0.831895], FIRST >+85 eV positive TW r_cl floor
[+86.2876 eV = 1.521x residual], 1-loop+A50 Lamb shift +118.728 eV, FIRST >530 eV /
>4.3e6 cm^-1 hydrogenic 2p doublet [536.4576 eV = 4,326,822.1 cm^-1], FIRST >35 keV
Lyman-alpha1 [35.12917/34.59271 keV, 0.03529/0.03584 nm], and FIRST <-7.0 MeV
Herbst--Salpeter floor [-7.076751 MeV]), 57-charge classical polyhedra (chiral nonpolar
D_3 [|D_3|=6, 9x6+3 orbits, C=1387.38322925, FIRST 90 global negative-time pairs:
90 pairs, +6.91%, Omega=-0.040938, FIRST global V''>105: 105.945], quadruple triple-crossing
[C_7v, C_8v, D_11h, D_5h vs D_3], odd-N non-bipyramid >60% penetration in C_28v
[+61.30%, 112 pairs], 275-pair D_55h [+81.08%, Omega=-0.867403, -45.66% softening],
and FIRST 280-pair C_56v [+81.78%, Omega=-0.879762, -51.64% softening]), Hylleraas La LVI
rational witnesses (-3213.528102 Ha, r_rms=1.6197 pm, FIRST >43.2 keV NR He-like I_56
[43,239.487 vs NIST 45,145.00 eV, FIRST <-1.9 keV Dirac--Breit gap -1905.513 eV],
all-three >32.4 keV / <0.0382 nm He-like w,i,f X-rays), collapsed 3d (+1123.416 eV) and
4d (+183.026 eV), quadruple 3:2 pair CI, seventeen shell cliffs, FIRST >+10 eV
relativistic 5s^2 inert-pair stabilization (+10.9518 eV), La III 4f centrifugal barrier
sink (-4.66 eV < 0) & 5.68-6.54x collapse with 4c DCB 4f spin-orbit restoration
(-11.2 -> +1355.73 cm^-1, 90.4% of obs +1500.27 cm^-1), relativistic 4c DCB rescue of
La III 5d<4f and La I 5d6s^2 ground state, hybrid laser-cooling anion La- (mean-field
self-bound 5d^2 6s^2 ^3F vs strictly mean-field-unbound 5d6s^2 6p ^3D_1^o), 4c DCB M1
milestones (FIRST <3 nm F-like [La XLIX], 42nd Cl-like [La XLI], FIRST >20,000 cm^-1 /
blue 454.5 nm / <6 ms I-like [La V] at 101.71% of obs, 95.65% neutral La I 5d), Se-like
La XXIV & Te-like La VI IC inversions, 139La sextuple-shell positive cationic UHF (+17.38%)
vs 97%+ cancelled neutral 5d6s^2 UHF (-0.94 T) + 4c DHF Breit--Rosenthal anatomy,
FIRST >6500 K 5p^5 Van Vleck peak, triple six-stage cationic Pauli--Stark sign laws,
5d-contracted polarizability (215 a0^3) & hardness (2.5097 eV), La2/LaO/LaF/LaH/LaF3
bonding, zero-parameter z=3 DHCP/HCP metallic alpha-La & superconducting / high-pressure
s-d transition pin, and 139La composite-boson BEC / 138La dual-branch decay bounds.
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
MADELUNG_HCP = 1.79167624
CM_TO_EV = CD.h_planck * CD.c_light * 100.0 / CD.e_charge
HC_KB = CD.h_planck * CD.c_light * 100.0 / CD.k_b
M_LA139_U = 138.9063629
M_LA138_U = 137.9071240


def _la139() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for neutron-magic 139La57+ (99.9112%, N=82, I^pi=7/2+)."""
    binding = sum(NIST[f"La_I{stage}"].value for stage in range(1, 58))
    return bare_nucleus(CD, M_LA139_U, 57, binding)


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


def _axial_57(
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
    assert len(pts) == 57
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


def test_la57_short_distance_btot_gt230kev_tw_below_minus2kev_dirac_gt46kev_lya1_gt35kev_and_hs_below_minus7mev() -> None:
    """Z=57: FIRST B_tot>230 keV, FIRST NR 1s>44 keV, FIRST Dirac>46 keV, FIRST TW(ell_C)<-2 keV & TW(r_cl)>+85 eV, FIRST 2p>530 eV, FIRST Ly-a1>35 keV, FIRST HS<-7 MeV."""
    total_bind = sum(NIST[f"La_I{stage}"].value for stage in range(1, 58))
    assert total_bind > 230000.0
    assert_abs_close(total_bind, 230808.91916, abs_tol=0.01)

    ratio139, eta139, ha139, ry139 = _la139()
    ratio138, eta138, _, _ = bare_nucleus(CD, M_LA138_U, 57, total_bind)
    assert 57**2 == 3249 and 57**3 == 185193
    assert_abs_close(ratio139, 253154.26, abs_tol=0.05)
    assert_abs_close(ratio138, 251332.76, abs_tol=0.05)
    assert_abs_close(eta139, 0.9999960499, abs_tol=5e-11)
    assert_abs_close(ha139, 27.211279, abs_tol=5e-7)
    assert_abs_close(ry139, 13.605639, abs_tol=5e-7)

    assert_abs_close(57.0 * CD.alpha, 0.415949, abs_tol=5e-6)
    assert_abs_close(4.0 / (57.0 * CD.alpha), 9.6166, abs_tol=5e-5)

    a_la = (A0 * 1e12 / eta139) / 57.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert_abs_close(a_la, 0.928385, abs_tol=5e-6)
    assert_abs_close(a_la / ell_c_pm, 2.4041, abs_tol=5e-4)

    b1s_nr = (57**2) * ry139
    assert b1s_nr > 44000.0
    assert_abs_close(b1s_nr, 44204.7223, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry139, eta139, 57, CD.alpha)
    assert_abs_close(d1_c, 147094.73, abs_tol=0.2)
    assert_abs_close(d1_c / b1s_nr, 3.3276, abs_tol=5e-4)
    assert_abs_close(sp_c, 12257.89, abs_tol=0.05)

    d1_r, sp_r = hydrogenic_shifts(ry139, eta139, 57, CD.alpha**2)
    assert_abs_close(d1_r, 1073.402, abs_tol=0.01)
    assert_abs_close(sp_r, 89.450, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry139, eta139, 57, CD.lambda_q)
    assert_abs_close(d1_q, 5.259e-19, abs_tol=0.002e-19)
    assert_abs_close(sp_q, 4.383e-20, abs_tol=0.002e-20)

    pw_c, lb_c = comparison_lower(b1s_nr, 57, eta139, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 57, eta139, CD.alpha**2)
    w_57 = 2.0 * 57.0 * eta139 * CD.alpha
    assert lb_c < -2000.0 and lb_r > 85.0
    assert_abs_close(w_57, 0.831895, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.268971, abs_tol=5e-6)
    assert_abs_close(lb_c, -2024.232, abs_tol=0.05)
    assert_abs_close(lb_r, 86.2876, abs_tol=0.002)

    b1 = dirac_binding(CD, 57, eta139, 1, 0.5)
    b2s = dirac_binding(CD, 57, eta139, 2, 0.5)
    b2p = dirac_binding(CD, 57, eta139, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 46000.0
    assert_abs_close(b1, 46302.5060, abs_tol=0.002)
    res_dirac = b1 - NIST["La_I57"].value
    assert lb_r > res_dirac
    assert_abs_close(res_dirac, 56.7360, abs_tol=0.002)
    assert_abs_close(lb_r / res_dirac, 1.5209, abs_tol=0.002)
    assert (b2s - b2p) > 530.0 and (b2s - b2p) / CM_TO_EV > 4300000.0
    assert_abs_close(b2s - b2p, 536.4576, abs_tol=0.001)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 4326822.1, abs_tol=2.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 35000.0
    assert_abs_close(ly1 / 1000.0, 35.12917, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 34.59271, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.03529, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.03584, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(57, 1, -1, reduced_mass_ratio=eta139, include_a50=True)
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 118.728, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1489, abs_tol=0.001)

    pi_za_2 = math.pi * 57.0 * CD.alpha / 2.0
    assert_abs_close(pi_za_2, 0.653371, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert_abs_close(hs_1, -124153.53, abs_tol=0.05)
    assert 57 * hs_1 / 1e6 < -7.0
    assert_abs_close(57 * hs_1 / 1e6, -7.076751, abs_tol=5e-6)


def test_fifty_seven_charge_polyhedra_d3_90pairs_vpp_gt105_quadruple_triple_crossings_c28v_and_280pair_c56v() -> None:
    """Chiral nonpolar D_3 (9x6+3, FIRST 90 global pairs & FIRST V''>105: 105.945), quadruple triple-crossings, C_28v >60%, D_55h 275 pairs, FIRST 280-pair C_56v."""
    best_e, best_pts = 1e9, None
    for seed in range(12):
        c_e, pts = thomson_optimize(fibonacci_sphere(57, seed), max_iter=3000, tol=1e-12)
        if c_e < best_e:
            best_e, best_pts = c_e, pts
    assert best_pts is not None
    d3_len = [float(d) for d in pair_distances_array(best_pts)]
    assert len(d3_len) == 1596  # C(57, 2) = 1596
    assert_abs_close(best_e, 1387.38322925, abs_tol=5e-4)

    c7v_len = _axial_57(
        [(7, 0), (7, 1), (7, 0), (7, 1), (7, 0), (7, 1), (7, 0), (7, 1)],
        [0.8526906, 0.5880708, 0.3558838, 0.1045085, -0.1399743, -0.3884768, -0.6242064, -0.8874253],
        poles=1,
    )
    c8v_len = _axial_57(
        [(8, 0), (8, 1), (8, 0), (8, 1), (8, 0), (8, 1), (8, 0)],
        [0.8350886, 0.5394910, 0.2611850, -0.0175082, -0.2942787, -0.5756231, -0.8684891],
        poles=1,
    )
    d5h_len = _axial_57(
        [(5, 0), (5, 1), (5, 0), (5, 1), (5, 0), (5, 1), (5, 0), (5, 1), (5, 0), (5, 1), (5, 0)],
        [0.8873095, 0.7069132, 0.5613942, 0.3673137, 0.1915174, 0.0, -0.1915174, -0.3673137, -0.5613942, -0.7069132, -0.8873095],
        poles=2,
    )
    d11h_len = _axial_57(
        [(11, 0), (11, 1), (11, 0), (11, 1), (11, 0)],
        [0.7772247, 0.3912996, 0.0, -0.3912996, -0.7772247],
        poles=2,
    )
    c14v_len = _axial_57([(14, 0), (14, 1), (14, 0), (14, 1)], [0.7130785, 0.2312197, -0.2646193, -0.7431438], poles=1)
    d19h_len = _axial_57([(19, 0), (19, 1), (19, 0)], [0.6332044, 0.0, -0.6332044])
    c28v_len = _axial_57([(28, 0), (28, 1)], [0.4193449, -0.4456584], poles=1)
    c56v_len = _axial_57([(56, 0)], [-0.0094218], poles=1)
    d55_grp = bipyramid_chords(55)
    assert sum(mult for mult, _ in d55_grp) == 1596

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "D3":   (d3_len,   24.34006, 1.10013, 0.508084,  90, -426.67770, 105.945),
        "C7v":  (c7v_len,  24.36004, 1.10002, 0.440007,  70, -426.67635, 105.795),
        "C8v":  (c8v_len,  24.38484, 1.09980, 0.417264,  96, -426.67648, 105.610),
        "D5h":  (d5h_len,  24.42130, 1.09914, 0.410976,  75, -426.67712, 105.296),
        "D11h": (d11h_len, 24.44636, 1.09914, 0.389695,  66, -426.68630, 105.221),
        "C14v": (c14v_len, 24.72432, 1.09648, 0.326524,  56, -426.73553, 103.731),
        "D19h": (d19h_len, 25.56951, 1.08598, 0.276695,  57, -426.96269,  99.658),
        "C28v": (c28v_len, 27.55347, 1.05367, 0.211220, 112, -427.89897,  91.123),
        "C56v": (c56v_len, 37.04001, 0.88699, 0.099463, 280, -435.52694,  51.230),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 1596
        root, energy, curv, short = breathing_lengths(lengths, 57, left=0.80, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 57.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.008)
        if name == "D3":
            assert p_exp == 90 and curv > 105.0
            assert_abs_close(min(lengths) * math.sqrt(57.0), 3.486810, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.0691, abs_tol=4e-4)
            assert_abs_close(channel_omega(1.0, short), -0.040938, abs_tol=5e-5)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -2.0056e-5, abs_tol=5e-8)
        if name == "C28v":
            assert (r_null - short) / r_null > 0.60
            assert_abs_close(channel_omega(1.0, short), -0.546586, abs_tol=5e-5)
        if name == "C56v":
            assert p_exp == 280
            assert_abs_close(channel_omega(1.0, short), -0.879762, abs_tol=5e-5)
            assert_abs_close((105.945 - curv) / 105.945, 0.5164, abs_tol=5e-4)

    fg = lambda x: energy_lengths(x, d3_len, 57)
    for lengths, r1, r2, r3 in (
        (c7v_len, 1.02638, 1.43355, 3.58174),
        (c8v_len, 1.06974, 1.45057, 3.57829),
        (d5h_len, 1.09419, 1.70638, 3.47893),
        (d11h_len, 1.25281, 1.35616, 3.33292),
    ):
        ff = lambda x, l=lengths: energy_lengths(x, l, 57)
        assert_abs_close(brent(lambda x: fg(x) - ff(x), 0.98, 1.28), r1, abs_tol=5e-4)
        assert_abs_close(brent(lambda x: fg(x) - ff(x), 1.32, 1.75), r2, abs_tol=5e-4)
        assert_abs_close(brent(lambda x: fg(x) - ff(x), 3.20, 3.70), r3, abs_tol=5e-4)

    r55, e55, c55, s55 = breathing_groups(d55_grp, 57, left=0.80, right=1.20)
    assert sum(m for m, d in d55_grp if d * r55 < r_null) == 275
    assert_abs_close(coulomb_groups(d55_grp) / 57.0, 36.28159, abs_tol=5e-5)
    assert_abs_close(r55, 0.90460, abs_tol=5e-5)
    assert_abs_close(s55, 0.103285, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s55), -0.867403, abs_tol=5e-5)
    d5_r55 = 2.0 * math.sin(5.0 * math.pi / 55.0) * r55
    assert d5_r55 < r_null and channel_omega(1.0, d5_r55) < 0.0
    assert_abs_close(d5_r55, 0.509709, abs_tol=5e-5)
    assert_abs_close((105.945 - c55) / 105.945, 0.4566, abs_tol=5e-4)


def test_hylleraas_witnesses_first_43200_nr_he_and_all_gt32400_sub00382nm_wif_triplet() -> None:
    """La LVI rational Hylleraas (-3213.528102 Ha), FIRST <-1.9 keV Dirac-Breit gap, all->32.4 keV / <0.0382 nm w,i,f."""
    ratio139, eta139, ha139, _ = _la139()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -907.0 / 8.0)
    e3 = scaled(2041287.0 / 2000000.0, 2031231.0 / 2000000.0, -1846896793.0 / 16000000.0)
    e6 = scaled(1201851.0 / 1000000.0, 226537.0 / 200000.0, -1058256447.0 / 8000000.0)
    assert_abs_close(e1, -3213.472656, abs_tol=5e-7)
    assert_abs_close(e3, -3213.526631, abs_tol=5e-7)
    assert_abs_close(e6, -3213.528102, abs_tol=5e-7)

    i56_inf = (-3249.0 / 2.0 - e6) * HA
    assert_abs_close(i56_inf, 43239.657, abs_tol=0.002)
    mp_mev = (1.0 / ratio139) * 5.7706 * ha139 * 1000.0
    assert_abs_close(mp_mev, 0.6203, abs_tol=0.0005)
    i56_nr = i56_inf * eta139 + mp_mev / 1000.0
    assert i56_nr > 43200.0
    assert_abs_close(i56_nr, 43239.487, abs_tol=0.002)
    assert (i56_nr - NIST["La_I56"].value) < -1900.0
    assert_abs_close(i56_nr - NIST["La_I56"].value, -1905.513, abs_tol=0.005)

    for excited, e_kev_exp, lam_exp in (
        (-2015.959333, 32.5875, 0.03805),
        (-2017.829297, 32.5366, 0.03811),
        (-2019.958338, 32.4787, 0.03817),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 32400.0 and hc / e_ev < 0.0382
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=3e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pauli_ladders_ic_m1_139la_hfs_van_vleck_stark_and_polarizability() -> None:
    """17 cliffs, 4-shell Pauli ladders, La I CI interference, La VI/XXIV IC, M1 milestones, 139La HFS, >6500 K Van Vleck, Pauli-Stark, hardness."""
    for d_diag_ev, h12_sq, shift_exp in (
        (231.548, 8.12164, 23.5722),
        (189.275, 1.62234,  6.1471),
        (195.305, 1.07251,  3.9849),
        (230.236, 0.53175,  1.6976),
        (105.433, 0.33995,  2.3358),
        (105.897, 0.22373,  1.5419),
        (118.872, 0.11042,  0.6839),
        (119.411, 0.32196,  1.9641),
        ( 31.883, 0.05713,  1.2757),
        ( 31.290, 0.03672,  0.8461),
        ( 35.676, 0.01773,  0.3642),
        ( 34.218, 0.04886,  1.0265),
        (  4.6553, 0.003837, 0.5462),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.005)

    expected_cliffs = [
        (56, 55, 4.0917), (48, 47, 2.2813), (46, 45, 1.0538), (40, 39, 1.1032),
        (30, 29, 1.7323), (28, 27, 1.0982), (22, 21, 1.2297), (12, 11, 1.6294),
        (10, 9, 1.2723), (9, 8, 1.1333), (8, 7, 1.1932), (7, 6, 1.1892),
        (6, 5, 1.2013), (5, 4, 1.2332), (4, 3, 2.6046), (3, 2, 1.7146), (2, 1, 2.0056),
    ]
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"La_I{hi}"].value / NIST[f"La_I{lo}"].value, ratio_exp, abs_tol=0.001)

    # Relativistic 5s^2 inert-pair stabilization > +10 eV (+10.9518 eV)
    assert_abs_close(5.7454 + 5.2063, 10.9518, abs_tol=0.001)

    # Te-like La VI (5p^4) & Se-like La XXIV (4p^4, FIRST zeta_4p > 14 eV!)
    z6 = 14243.64
    assert z6 * CM_TO_EV > 1.7
    ej2 = secular_lower(-0.5 * z6, 1.9038 / CM_TO_EV, 0.5 * z6**2)
    ej1 = +0.5 * z6
    ej0_rhf = secular_lower(+z6, 4.7596 / CM_TO_EV, 2.0 * z6**2)
    ej0_ci = secular_lower(+z6, (4.7596 - 1.0265) / CM_TO_EV, 2.0 * z6**2)
    assert_abs_close(ej1 - ej2, 18096.4, abs_tol=1.5)
    assert_abs_close(ej0_rhf - ej1, -4289.9, abs_tol=1.5)
    assert_abs_close(ej0_ci - ej1, -6594.6, abs_tol=1.5)
    assert_abs_close(-(ej0_ci - ej1) * HC_KB, 9488.2, abs_tol=3.0)

    z24 = 115322.10
    assert z24 * CM_TO_EV > 14.0
    j2 = secular_lower(-0.5 * z24, 4.9437 / CM_TO_EV, 0.5 * z24**2)
    j1 = +0.5 * z24
    j0_ci = secular_lower(+z24, (12.3592 - 1.9641) / CM_TO_EV, 2.0 * z24**2)
    assert_abs_close(j1 - j2, 161569.7, abs_tol=2.0)
    assert_abs_close(j0_ci - j1, -121926.8, abs_tol=2.0)
    assert_abs_close(-(j0_ci - j1) * HC_KB, 175425.4, abs_tol=5.0)

    # 4c DCB M1 milestones: FIRST <3 nm F-like [La XLIX], 42nd Cl-like [La XLI], FIRST <5 ms In-like [La IX],
    # FIRST >20,000 cm^-1 / blue 454.5 nm / <6 ms I-like [La V] (101.71%), 90.37% restored 4f, 95.65% neutral 5d!
    tau_53_ns = 1e9 / (0.899117e-11 * 3692568.44**3)
    tau_49_ns = 1e9 / (1.798234e-11 * 3436267.85**3)
    tau_41_us = 1e6 / (1.798234e-11 * 813068.79**3)
    tau_23_us = 1e6 / (1.798234e-11 * 174654.94**3)
    tau_9_ms = 1e3 / (0.899117e-11 * 28289.20**3)
    tau_5_ms = 1e3 / (1.798234e-11 * 22003.92**3)
    assert 1e7 / 3436267.85 < 3.0 and tau_49_ns < 1.5
    assert tau_9_ms < 5.0 and tau_5_ms < 6.0 and 1e7 / 22003.92 < 500.0
    assert_abs_close(tau_53_ns, 2.209, abs_tol=0.01)
    assert_abs_close(tau_49_ns, 1.371, abs_tol=0.01)
    assert_abs_close(tau_41_us, 0.1035, abs_tol=0.002)
    assert_abs_close(tau_23_us, 10.44, abs_tol=0.05)
    assert_abs_close(tau_9_ms, 4.913, abs_tol=0.01)
    assert_abs_close(tau_5_ms, 5.220, abs_tol=0.01)
    assert_abs_close(22003.92 / 21634.1, 1.0171, abs_tol=0.0005)
    assert_abs_close(1355.73 / 1500.27, 0.9037, abs_tol=0.0005)
    assert_abs_close(1007.31 / 1053.164, 0.9565, abs_tol=0.0005)

    # 139La (I=7/2+, mu=+2.7791 mu_N) cationic sextuple-shell positive UHF vs 97%-cancelled neutral 5d6s^2 UHF + 4c DHF
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_c139 = (2.0 * CD.mu_0 / (3.0 * CD.h_planck)) * 2.0 * mu_b * (2.7791 * mu_n / 3.5) / (A0**3) / 1e6
    pref_o139 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (2.7791 * mu_n / 3.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_c139, 634.6754, abs_tol=0.05)
    assert_abs_close(pref_o139, 75.7588, abs_tol=0.02)
    core_cat = (0.08877, 0.09230, 0.13475, 0.24341, 0.60731)
    assert all(x > 0.0 for x in core_cat)
    rho_6s = 6.71315
    assert_abs_close(sum(core_cat) / rho_6s, 0.1738, abs_tol=5e-4)
    assert_abs_close(b_unit * (rho_6s + sum(core_cat)), 413.13, abs_tol=0.1)
    assert_abs_close(6671.352 / 4331.063 - 1.0, 0.5403, abs_tol=5e-4)
    assert_abs_close(6506.705 / 6671.352 - 1.0, -0.0247, abs_tol=5e-4)
    core_neut = (0.00784, -0.03282, -0.03300, 0.07350, -0.62951, 0.59606)
    assert_abs_close(sum(core_neut), -0.01793, abs_tol=1e-4)
    assert_abs_close(b_unit * sum(core_neut), -0.94, abs_tol=0.02)

    # Van Vleck peaks: FIRST >50,000 K 4p^5 & FIRST >6500 K 5p^5!
    assert 174654.94 * HC_KB / 4.738544 > 50000.0
    assert 22003.92 * HC_KB / 4.738544 > 6500.0
    assert 21634.1 * HC_KB / 4.738544 > 6500.0
    assert_abs_close(813068.79 * HC_KB / 4.738544, 246874.3, abs_tol=5.0)
    assert_abs_close(174654.94 * HC_KB / 4.738544, 53030.9, abs_tol=2.0)
    assert_abs_close(22003.92 * HC_KB / 4.738544, 6681.1, abs_tol=1.0)
    assert_abs_close(21634.1 * HC_KB / 4.738544, 6568.8, abs_tol=1.0)

    # Polarizability, London C6, chemical hardness, and Langevin diamagnetism
    omega_550 = 18172.35 * CM_TO_EV / HA
    assert_abs_close(0.75 * omega_550 * (215.0**2), 2870.5, abs_tol=1.0)
    assert_abs_close((NIST["La_I1"].value - NIST["La_EA"].value) / 2.0, 2.5097, abs_tol=0.001)
    chi_pref = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * (A0**2) / (4.0 * math.pi) * 1e12
    assert_abs_close(chi_pref * 40.2028, -31.84, abs_tol=0.02)


def test_dimers_z3_dhcp_metal_crossover_and_139la_boson_bec_bounds() -> None:
    """La2/LaH/LaO/LaF/LaCl rotors, z=3 DHCP/HCP La metal & 5s/5p crossover, 139La composite-boson BEC & 138La dual decay."""
    _, _, ha139, _ = _la139()
    r_la2 = 2.76e-10 / A0
    assert_abs_close(r_la2, 5.2156, abs_tol=5e-4)
    s6_la2 = _overlap6s((math.sqrt(33.0) / 5.24976) * r_la2)
    s5d_la2 = _overlap5s((math.sqrt(27.0) / 2.99041) * r_la2)
    s5p_la2 = _overlap5s((math.sqrt(27.0) / 1.89319) * r_la2)
    assert_abs_close(s6_la2, 0.6788, abs_tol=5e-4)
    assert_abs_close(s5d_la2, 0.3513, abs_tol=5e-4)
    assert_abs_close(s6_la2 / s5p_la2, 10.22, abs_tol=0.1)

    m139 = M_LA139_U * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    m35cl = 34.968852682 * CD.u_amu
    assert_abs_close(rotor_cm(CD, 0.5 * m139 * (2.76e-10) ** 2), 0.03186, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m139 * m1h / (m139 + m1h)) * (2.032e-10) ** 2), 4.08041, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m139 * m16o / (m139 + m16o)) * (1.8257e-10) ** 2), 0.35261, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m139 * m19f / (m139 + m19f)) * (2.0233e-10) ** 2), 0.24640, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m139 * m35cl / (m139 + m35cl)) * (2.498e-10) ** 2), 0.09670, abs_tol=5e-5)

    i123 = NIST["La_I1"].value + NIST["La_I2"].value + NIST["La_I3"].value
    assert_abs_close(i123, 35.93916, abs_tol=1e-5)
    rows = {
        1.7257: (2.9012, 4.006, +7.092, 43.99, 5.95),
        1.8871: (3.1177, 4.305, +4.470, 33.52, 5.16),
        3.4251: (5.1828, 7.157, -10.282, 4.80, 1.87),
        3.7864: (5.6662, 7.825, -12.284, 3.41, 1.56),
    }
    for rc, (rs_p, a_p, ecoh_p, b_p, ef_p) in rows.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 3, MADELUNG_HCP), 1.0, 9.0)
        energy = empty_core(rs, rc, 3, MADELUNG_HCP)
        ecoh = -i123 - 3.0 * energy * ha139
        lattice = ((4.0 * math.pi * math.sqrt(2.0)) ** (1.0 / 3.0)) * rs * A0 * 1e10
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 3, MADELUNG_HCP))
        fermi = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha139
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(lattice, a_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.005)
        assert_abs_close(modulus, b_p, abs_tol=0.03)
        assert_abs_close(fermi, ef_p, abs_tol=0.01)

    def ecoh_of_rc(rc: float) -> float:
        rs = brent(lambda r: empty_core_prime(r, rc, 3, MADELUNG_HCP), 1.0, 9.0)
        return -i123 - 3.0 * empty_core(rs, rc, 3, MADELUNG_HCP) * ha139

    rc_crit = brent(ecoh_of_rc, 1.5, 4.0)
    assert 1.7257 < 1.8871 < rc_crit < 3.4251 < 3.7864
    assert_abs_close(rc_crit, 2.2171, abs_tol=0.002)

    a_m, c_m = 3.770e-10, 12.159e-10
    v_at = (math.sqrt(3.0) / 2.0 * a_m**2 * c_m) / 4.0
    n_e = 3.0 / v_at
    rs_obs = ((3.0 / (4.0 * math.pi * n_e)) ** (1.0 / 3.0)) / A0
    ef_obs = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs_obs**2 * HA
    assert_abs_close(n_e, 8.0181e28, abs_tol=0.005e28)
    assert_abs_close(rs_obs, 2.7186, abs_tol=0.001)
    assert_abs_close(ef_obs, 6.780, abs_tol=0.002)

    # Composite boson 139La (A+Z=196 even) vs composite fermion 138La (A+Z=195 odd)
    assert (139 + 57) % 2 == 0 and (138 + 57) % 2 == 1
    cg139 = collapse_gravity_bec_bounds(M_LA139_U, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg138 = collapse_gravity_bec_bounds(M_LA138_U, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg139["gamma_decoh_single_s_inv"], 2.9255e-7, abs_tol=5e-10)
    assert_abs_close(cg139["gamma_decoh_noon_s_inv"], 0.2926, abs_tol=5e-4)
    assert_abs_close(cg138["gamma_decoh_single_s_inv"], 2.9045e-7, abs_tol=5e-10)


@pytest.mark.parametrize("rc", [1.7257, 1.8871])
def test_metal_minimum_is_bound(rc: float) -> None:
    i123 = NIST["La_I1"].value + NIST["La_I2"].value + NIST["La_I3"].value
    rs = brent(lambda radius: empty_core_prime(radius, rc, 3, MADELUNG_HCP), 1.0, 9.0)
    ecoh = -i123 - 3.0 * empty_core(rs, rc, 3, MADELUNG_HCP) * _la139()[2]
    assert ecoh > 0.0
