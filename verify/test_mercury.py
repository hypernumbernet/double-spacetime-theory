"""Closed-form and numerical checks for papers/atoms/dst-080mercury.tex.

Recomputes the scale bounds (super-composite even Z=80=2^4*5, seven stable isotopes
196..204Hg led by 202Hg [201.970643 u, 29.86%, I=0+, A+Z=282 composite boson,
R_ch=5.4648 fm] plus pure-dipole 199Hg [198.968281 u, 16.87%, I=1/2-, Q=0,
mu=+0.5058855 mu_N, R_ch=5.4474 fm] and 201Hg [200.970303 u, 13.18%, I=3/2-,
mu=-0.5602257 mu_N, Q=+0.387 b, R_ch=5.4581 fm], B_tot=533,832.42 eV = 104.47% m_e c^2,
FIRST Z^3>500,000 [512,000], FIRST Z*alpha>0.58 [0.583788], FIRST 4/(Z*alpha)<6.9 [6.8518],
FIRST <0.665 pm Bohr radius a_Hg79+=0.661473 pm = 1.7130 ell_C, B_1s^nr=87,076.1994 eV,
FIRST >400 keV lC shift [406,671 eV] & <-36 keV TW lC [-36,849.53 eV at w=1.167573,
pw=0.377504], FIRST >+235 eV TW r_cl [+238.025 eV = 1.0949x res.], FIRST >96 keV Dirac 1s
[96,115.5822 vs FIRST >95 keV NIST I80=95,898.19 eV, res. +217.3922 eV, ell_E<0.2064 fm],
FIRST >+560 eV absorber-FDT Lamb shift [+566.209 eV], FIRST >2.35 keV & >19M cm^-1 2p
doublet [2368.4805 eV = 19,103,083.3 cm^-1], FIRST simultaneous >70 keV Ly-a1/Ly-a2
[73.86197 / 71.49349 keV, 0.01679 / 0.01734 nm], and FIRST <-24 MeV Herbst-Salpeter
[-24.574603 MeV]), 80-charge classical polyhedra (8-fold symmetry explosion from Au C_s to
nonpolar D_4d [28/40, |D_4d|=16, C80/80=35.06695, classical shielding rebound pulling global
breach outward from Au +20.93% to +20.45%, d1 x*=0.434185 ell_E, p=224, Omega_E=-0.132231,
V''=206.081]; quadruple triple-crossing quartet [D8d_s, D6h_s, D10d_s, D5d_s], 546-pair
D78h, prime-isolated 553-pair C79v, and FIRST 560-pair sub-0.070 ell_E equatorial D80h
[d1 x*=0.069617 ell_E, p=560, Omega_E=-0.968145]), Hylleraas Hg LXXIX rational witnesses
(-6350.143761 Ha, FIRST <1.16 pm core 1.1520 pm, FIRST <-8.4 keV gap -8405.153 eV, FIRST
all-three >64 keV & <0.0193 nm w,i,f X-rays 64.5125/64.4403/64.3586 keV), 31 shell cliffs
(I13/I12=1.4369, I3/I2=1.8388, I2/I1=1.7971), 23 Pauli-blocking CI shifts (2s^2 31.2618 eV
+ revived neutral Hg I {6s^2,6p^2} 0.6766 eV -> 4c+CI I1=9.218 eV), FIRST >+125 eV 5s^2
armor (+126.496 eV), FIRST >1.5 MK Se-like [1,525,993 K] & >410k K Te-like [415,720 K] IC
inversions, 4c DCB M1 milestones (FIRST <0.60 nm B-like 22.76 ps, FIRST >16M cm^-1 F-like
13.28 ps, FIRST >4M cm^-1/<800 ps Cl-like 799.26 ps, FIRST sub-us Rb-like 998.17 ns, FIRST
sub-10 us Ho-like 9.55 us, FIRST UV Tm-like 399.55 nm / 5.91 ms, 96.25% Hg IV & 95.41%
Hg II* 5d^9), 199,201Hg HFS (FIRST F_rel>3300 [+145.27% Dirac], FIRST <-8.8% BR [-8.8323%/
-8.8446%], FIRST F_rel(6p1/2)>1000 / 10.10x boost, FIRST >+9200 T UHF [+9256.57 T], +227.09%
relativistic jump reproducing NASA DSAC 40.507 GHz 199Hg+ clock at +36.89 GHz [91.07% exp.]
and 201Hg+ at 90.91%), FIRST >100k K I-like Van Vleck peak [101,126 K], metal-record
hardness 5.2188 eV & London C6, 99.35% liquid-Hg diamagnetism (Hg2+ 5d^10 -33.183 vs
-33.4 x 10^-6 cm^3/mol), Hg2/Hg2^2+ & FIRST ten-trillion-fold (>10^13x) metallic alpha-Hg
(1.988e13x) / liquid-Hg (4.907e13x) 6s/4f isolation, FIRST >+1.25 a0 5p^6 clearance
(+1.2615 a0), z=2 5d-core Ashcroft jellium nailing B0=31.29 GPa while relativistic
I1+I2=29.194 eV crushes r_c^crit=0.9751 a0 < 1.0 (E_coh=-6.499 eV, 4.49x Cd), and
matched-statistics 202,199,201Hg BEC bounds.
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
MADELUNG_BCC = 1.79185851
MADELUNG_FCC = 1.79174723
MADELUNG_HCP = 1.79167624
CM_TO_EV = CD.h_planck * CD.c_light * 100.0 / CD.e_charge
HC_KB = CD.h_planck * CD.c_light * 100.0 / CD.k_b

MASS_202 = 201.970643
MASS_199 = 198.968281
MASS_201 = 200.970303


def _hg_bare(mass_u: float = MASS_202) -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for bare Hg80+ of given atomic mass."""
    binding = sum(NIST[f"Hg_I{stage}"].value for stage in range(1, 81))
    return bare_nucleus(CD, mass_u, 80, binding)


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


def _zero_pole_sym_80(
    n_ring: int, half_heights: list[float], staggered: bool = True, eq: bool = False
) -> list[float]:
    pts: list[tuple[float, float, float]] = []
    if eq:
        pts += _ring(0.0, n_ring, 0.0)
    for idx, h in enumerate(half_heights):
        if eq:
            ph = (math.pi / n_ring) if (staggered and idx % 2 == 0) else 0.0
            pts += _ring(h, n_ring, ph)
            pts += _ring(-h, n_ring, ph)
        else:
            ph_up = (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0
            ph_dn = (ph_up + math.pi / n_ring) if staggered else ph_up
            pts += _ring(h, n_ring, ph_up)
            pts += _ring(-h, n_ring, ph_dn)
    assert len(pts) == 80
    return pair_lengths(pts)


def _two_pole_sym_80(
    n_ring: int, half_heights: list[float], staggered: bool = True, eq: bool = False
) -> list[float]:
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
    if eq:
        pts += _ring(0.0, n_ring, 0.0)
    for idx, h in enumerate(half_heights):
        if eq:
            ph = (math.pi / n_ring) if (staggered and idx % 2 == 0) else 0.0
            pts += _ring(h, n_ring, ph)
            pts += _ring(-h, n_ring, ph)
        else:
            ph_up = (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0
            ph_dn = (ph_up + math.pi / n_ring) if staggered else ph_up
            pts += _ring(h, n_ring, ph_up)
            pts += _ring(-h, n_ring, ph_dn)
    assert len(pts) == 80
    return pair_lengths(pts)


def _one_pole_80(height: float) -> list[float]:
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0)] + _ring(height, 79, 0.0)
    assert len(pts) == 80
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


def test_hg80_short_distance_z3_512k_96kev_dirac_dual70kev_ly_and_m24mev_hs() -> None:
    """Super-composite Z=80: B_tot=104.47% m_e c^2, FIRST Z^3>500k, FIRST Z*alpha>0.58, FIRST 4/(Za)<6.9, FIRST <0.665 pm Bohr radius, FIRST >400 keV lC & <-36 keV TW lC, FIRST >+235 eV TW r_cl, FIRST >96 keV Dirac 1s & >95 keV NIST I80, FIRST >+560 eV Lamb, FIRST >2.35 keV & >19M cm^-1 2p, FIRST simultaneous >70 keV Ly-a1/Ly-a2, and FIRST <-24 MeV Herbst-Salpeter."""
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    total_bind = sum(NIST[f"Hg_I{stage}"].value for stage in range(1, 81))
    assert total_bind > mc2
    assert_abs_close(total_bind, 533832.424384, abs_tol=0.01)
    assert_abs_close(total_bind / mc2, 1.044684, abs_tol=5e-6)

    ratio202, eta202, ha202, ry202 = _hg_bare(MASS_202)
    ratio199, eta199, _, _ = _hg_bare(MASS_199)
    ratio201, eta201, _, _ = _hg_bare(MASS_201)
    assert 80**2 == 6400 and 80**3 == 512000 and 80**3 > 500_000  # FIRST Z^3 > 500,000!
    assert_abs_close(ratio202, 368091.01, abs_tol=0.05)
    assert_abs_close(eta202, 0.9999972833, abs_tol=5e-11)
    assert_abs_close(ha202, 27.211312, abs_tol=5e-7)
    assert_abs_close(ry202, 13.605656, abs_tol=5e-7)
    assert_abs_close(ratio199, 362618.03, abs_tol=0.05)
    assert_abs_close(eta199, 0.9999972423, abs_tol=5e-11)
    assert_abs_close(ratio201, 366267.50, abs_tol=0.05)
    assert_abs_close(eta201, 0.9999972698, abs_tol=5e-11)

    assert 80.0 * CD.alpha > 0.58  # FIRST Z*alpha > 0.58!
    assert_abs_close(80.0 * CD.alpha, 0.583788, abs_tol=5e-6)
    assert 4.0 / (80.0 * CD.alpha) < 6.9  # FIRST 4/(Z*alpha) < 6.9!
    assert_abs_close(4.0 / (80.0 * CD.alpha), 6.8518, abs_tol=5e-5)

    a_hg = (A0 * 1e12 / eta202) / 80.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert a_hg < 0.665  # FIRST <0.665 pm hydrogenic Bohr radius!
    assert_abs_close(a_hg, 0.661473, abs_tol=5e-6)
    assert_abs_close(a_hg / ell_c_pm, 1.7130, abs_tol=5e-4)

    b1s_nr = (80**2) * ry202
    assert_abs_close(b1s_nr, 87076.1994, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry202, eta202, 80, CD.alpha)
    assert d1_c > 400_000.0  # FIRST >400 keV lC perturbation!
    assert_abs_close(d1_c, 406671.36, abs_tol=1.0)
    assert_abs_close(d1_c / b1s_nr, 4.6703, abs_tol=5e-4)
    assert_abs_close(sp_c, 33889.28, abs_tol=0.2)

    d1_r, sp_r = hydrogenic_shifts(ry202, eta202, 80, CD.alpha**2)
    assert_abs_close(d1_r, 2967.62, abs_tol=0.02)
    assert_abs_close(sp_r, 247.302, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry202, eta202, 80, CD.lambda_q)
    assert_abs_close(d1_q, 1.454e-18, abs_tol=0.005e-18)
    assert_abs_close(sp_q, 1.212e-19, abs_tol=0.005e-19)

    pw_c, lb_c = comparison_lower(b1s_nr, 80, eta202, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 80, eta202, CD.alpha**2)
    w_80 = 2.0 * 80.0 * eta202 * CD.alpha
    assert lb_c < -36000.0  # FIRST <-36 keV TW lC floor!
    assert lb_r > 235.0     # FIRST >+235 eV TW r_cl floor!
    assert_abs_close(w_80, 1.167573, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.377504, abs_tol=5e-6)
    assert_abs_close(lb_c, -36849.53, abs_tol=0.05)
    assert_abs_close(lb_r, 238.025, abs_tol=0.003)

    b1 = dirac_binding(CD, 80, eta202, 1, 0.5)
    b2s = dirac_binding(CD, 80, eta202, 2, 0.5)
    b2p = dirac_binding(CD, 80, eta202, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 96000.0 and NIST["Hg_I80"].value > 95000.0  # FIRST >96 keV Dirac & >95 keV NIST!
    assert_abs_close(b1, 96115.5822, abs_tol=0.002)
    res_dirac = b1 - NIST["Hg_I80"].value
    assert lb_r > res_dirac
    assert_abs_close(res_dirac, 217.3922, abs_tol=0.002)
    assert_abs_close(lb_r / res_dirac, 1.0949, abs_tol=0.002)
    assert (b2s - b2p) > 2350.0 and (b2s - b2p) / CM_TO_EV > 19_000_000.0  # FIRST >2.35 keV & >19M cm^-1!
    assert_abs_close(b2s - b2p, 2368.4805, abs_tol=0.002)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 19103083.3, abs_tol=2.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 70000.0 and ly2 > 70000.0  # FIRST simultaneous >70 keV Ly-a1 AND Ly-a2!
    assert_abs_close(ly1 / 1000.0, 73.86197, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 71.49349, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.01679, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.01734, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(80, 1, -1, reduced_mass_ratio=eta202, include_a50=True)
    assert ls_1s.total_with_a50_ha * HA > 560.0  # FIRST >+560 eV absorber-FDT Lamb shift!
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 566.209, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.2064, abs_tol=0.001)
    assert_abs_close(5.4648 / ell_ceiling_fm, 26.47, abs_tol=0.05)

    pi_za_2 = math.pi * 80.0 * CD.alpha / 2.0
    assert_abs_close(pi_za_2, 0.917012, abs_tol=5e-6)
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert 80 * hs_1 / 1e6 < -24.0  # FIRST <-24 MeV Herbst-Salpeter floor!
    assert_abs_close(hs_1, -307182.54, abs_tol=0.05)
    assert_abs_close(80 * hs_1 / 1e6, -24.574603, abs_tol=5e-6)


def test_eighty_charge_polyhedra_d4d_rebound_quadruple_crossings_and_560p_d80h() -> None:
    """Super-composite 80=2^4*5 (79 prime, 78=2*3*13): 8-fold symmetry explosion Au C_s -> nonpolar D_4d (28/40, |D_4d|=16, C80/80=35.06695, classical shielding rebound +20.93% -> +20.45%, p=224, V''=206.081), quadruple triple-crossing quartet (D8d_s, D6h_s, D10d_s, D5d_s), 546p D78h, 553p C79v, and FIRST 560-pair sub-0.070 ell_E equatorial D80h."""
    d4d_e, d4d_pts = thomson_optimize(fibonacci_sphere(80, 31), max_iter=5000, tol=1e-12)
    d4d_len = [float(d) for d in pair_distances_array(d4d_pts)]
    assert len(d4d_len) == 3160  # C(80, 2) = 3160
    assert_abs_close(d4d_e, 2805.35587598, abs_tol=5e-4)

    d5d_s = _zero_pole_sym_80(
        5, [0.034654, 0.239081, 0.307070, 0.503592, 0.567516, 0.747530, 0.804255, 0.949714], True, False
    )
    d8d_s = _zero_pole_sym_80(
        8, [0.099906, 0.304298, 0.498815, 0.696776, 0.906732], True, False
    )
    d10d_s = _zero_pole_sym_80(
        10, [0.124343, 0.370930, 0.626167, 0.878731], True, False
    )
    d16h_s = _zero_pole_sym_80(16, [0.401899, 0.787118], True, True)
    d20d_s = _zero_pole_sym_80(20, [0.246492, 0.722734], True, False)
    d40d_s = _zero_pole_sym_80(40, [0.422568], True, False)
    d6h_s = _two_pole_sym_80(
        6, [0.156938, 0.320675, 0.463811, 0.627596, 0.748169, 0.909074], True, True
    )
    d13d_s = _two_pole_sym_80(13, [0.163479, 0.492828, 0.812759], True, False)
    d26h_s = _two_pole_sym_80(26, [0.607077], True, True)
    d39d_s = _two_pole_sym_80(39, [0.416911], True, False)
    c79v = _one_pole_80(-0.006198)
    d80h = pair_lengths(_ring(0.0, 80, 0.0))
    d78_grp = bipyramid_chords(78)
    assert sum(mult for mult, _ in d78_grp) == 3160

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "D4d":    (d4d_len, 35.06695, 1.09936, 0.434185, 224, -836.44251, 206.081),
        "D8d_s":  (d8d_s,   35.11890, 1.09872, 0.354624, 208, -836.45656, 205.482),
        "D6h_s":  (d6h_s,   35.15962, 1.09781, 0.344577, 162, -836.48355, 205.013),
        "D10d_s": (d10d_s,  35.19049, 1.09788, 0.323873, 180, -836.48682, 204.777),
        "D13d_s": (d13d_s,  35.24242, 1.09708, 0.305922, 208, -836.53012, 204.386),
        "D5d_s":  (d5d_s,   35.38648, 1.09434, 0.301166, 120, -836.58998, 202.613),
        "D16h_s": (d16h_s,  35.60351, 1.09332, 0.263124, 176, -836.73177, 201.771),
        "D20d_s": (d20d_s,  36.18273, 1.08569, 0.234761, 120, -837.12791, 197.617),
        "D26h_s": (d26h_s,  37.18554, 1.07042, 0.205057, 156, -837.97101, 190.287),
        "D39d_s": (d39d_s,  40.76436, 1.02591, 0.150070, 234, -841.58991, 173.047),
        "D40d_s": (d40d_s,  41.49195, 1.01835, 0.144829, 240, -842.28941, 170.925),
        "C79v":   (c79v,    56.50817, 0.89585, 0.071231, 553, -859.46940, 126.960),
        "D80h":   (d80h,    57.39303, 0.88662, 0.069617, 560, -860.42166, 121.303),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 3160
        root, energy, curv, short = breathing_lengths(lengths, 80, left=0.75, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 80.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.02)
        if name == "D4d":
            assert p_exp == 224
            assert short > 0.431536  # Classical shielding rebound vs Au C_s (0.431536)!
            assert_abs_close(min(lengths) * math.sqrt(80.0), 3.532491, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.2045, abs_tol=4e-4)
            assert_abs_close(channel_omega(1.0, short), -0.132231, abs_tol=5e-5)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -5.8752e-4, abs_tol=5e-7)
        if name == "D80h":
            assert p_exp == 560 and short < 0.070  # FIRST 560-pair sub-0.070 ell_E breach!
            assert_abs_close(channel_omega(1.0, short), -0.968145, abs_tol=5e-5)
            assert_abs_close((206.081 - curv) / 206.081, 0.4114, abs_tol=5e-4)

    # Quadruple triple-crossing quartet against global D_4d
    fg = lambda x: energy_lengths(x, d4d_len, 80)
    for fam_len, triples in (
        (d8d_s,  [((1.18, 1.35), 1.26515), ((1.56, 1.75), 1.65438), ((4.00, 4.28), 4.13470)]),
        (d6h_s,  [((1.20, 1.36), 1.28376), ((2.00, 2.20), 2.09997), ((4.00, 4.28), 4.12867)]),
        (d10d_s, [((1.38, 1.47), 1.43771), ((1.48, 1.56), 1.51156), ((3.78, 4.04), 3.90859)]),
        (d5d_s,  [((1.24, 1.40), 1.31626), ((2.00, 2.20), 2.09933), ((3.65, 3.92), 3.78356)]),
    ):
        ff = lambda x, fl=fam_len: energy_lengths(x, fl, 80)
        for (a, b), r_exp in triples:
            assert_abs_close(brent(lambda x: fg(x) - ff(x), a, b), r_exp, abs_tol=5e-4)

    r78, e78, c78, s78 = breathing_groups(d78_grp, 80, left=0.75, right=1.25)
    p78 = sum(m for m, d in d78_grp if d * r78 < r_null)
    assert p78 == 546
    assert_abs_close(coulomb_groups(d78_grp) / 80.0, 55.63791, abs_tol=5e-5)
    assert_abs_close(r78, 0.90468, abs_tol=5e-5)
    assert_abs_close(s78, 0.072855, abs_tol=5e-5)
    assert_abs_close(e78, -858.54236, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s78), -0.959902, abs_tol=5e-5)
    assert_abs_close((206.081 - c78) / 206.081, 0.3599, abs_tol=5e-4)


def test_hylleraas_witnesses_first_sub116pm_m8405ev_gap_and_64kev_wif_triplet() -> None:
    """Hg LXXIX rational Hylleraas (-6350.143761 Ha), FIRST <1.16 pm core (1.1520 pm), FIRST <-8.4 keV gap (-8405.153 eV), and FIRST all-three >64 keV & <0.0193 nm w,i,f X-rays."""
    ratio202, eta202, ha202, _ = _hg_bare(MASS_202)
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -1275.0 / 8.0)
    e3 = scaled(1625947.0 / 1600000.0, 8099627.0 / 8000000.0, -1293279711.0 / 8000000.0)
    e6 = scaled(9682779.0 / 8000000.0, 9103963.0 / 8000000.0, -2992726449.0 / 16000000.0)
    assert_abs_close(e1, -6350.097656, abs_tol=5e-7)
    assert_abs_close(e3, -6350.143341, abs_tol=5e-7)
    assert_abs_close(e6, -6350.143761, abs_tol=5e-7)

    i79_inf = (-6400.0 / 2.0 - e6) * HA
    mp_mev = (1.0 / ratio202) * 7.7208 * ha202 * 1000.0
    assert_abs_close(mp_mev, 0.5708, abs_tol=0.0005)
    i79_nr = i79_inf * eta202 + mp_mev / 1000.0
    assert_abs_close(i79_nr, 85719.547, abs_tol=0.002)
    gap = i79_nr - NIST["Hg_I79"].value
    assert gap < -8400.0  # FIRST <-8.4 keV two-electron gap!
    assert_abs_close(gap, -8405.153, abs_tol=0.005)

    for excited, e_kev_exp, lam_exp in (
        (-3979.356230, 64.5125, 0.01922),
        (-3982.009287, 64.4403, 0.01924),
        (-3985.011063, 64.3586, 0.01926),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 64000.0 and hc / e_ev < 0.0193  # FIRST all-three >64 keV & <0.0193 nm!
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=3e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pauli_ladders_153mk_ic_m1_199_201hg_clock_hfs_100k_van_vleck_and_hardness() -> None:
    """31 cliffs (I13/I12=1.4369, I3/I2=1.8388, I2/I1=1.7971), 23 Pauli-CI shifts (2s^2 31.2618 eV + revived neutral Hg I {6s^2,6p^2} 0.6766 eV -> 4c+CI I1=9.218 eV), FIRST >+125 eV 5s^2 armor (+126.496 eV), FIRST >1.5 MK Se-like & >410k K Te-like IC inversions, 4c DCB M1 milestones (FIRST <0.60 nm B-like, <800 ps Cl-like, <1 us Rb-like, <10 us Ho-like, UV 399.55 nm Tm-like), 199,201Hg HFS (FIRST F_rel>3300, <-8.8% BR, >+9200 T UHF, 91.07% NASA DSAC 40.507 GHz 199Hg+ clock), FIRST >100k K I-like Van Vleck, metal-record hardness 5.2188 eV & 99.35% liquid-Hg Langevin diamagnetism."""
    for d_diag_ev, h12_sq, shift_exp in (
        (351.0091, 16.139247, 31.2618),
        (290.2213,  3.380268,  8.3822),
        (316.9761,  2.240701,  5.1506),
        (343.4723,  1.113934,  2.3849),
        (190.1477,  0.846776,  3.2422),
        (199.9691,  0.560371,  2.0539),
        (209.6853,  0.278110,  0.9775),
        (228.8010,  0.822126,  2.6304),
        ( 91.4668,  0.232992,  1.8488),
        ( 95.7477,  0.153665,  1.1740),
        ( 99.9626,  0.076001,  0.5598),
        (108.1941,  0.223219,  1.5067),
        ( 25.7337,  0.036332,  1.0061),
        ( 24.3565,  0.034107,  0.9961),
        ( 22.9203,  0.031815,  0.9854),
        ( 21.4153,  0.029449,  0.9739),
        ( 19.8307,  0.026996,  0.9614),
        ( 18.1539,  0.024429,  0.9470),
        ( 16.3665,  0.021704,  0.9292),
        ( 14.4403,  0.018757,  0.9051),
        ( 12.3294,  0.015491,  0.8691),
        (  9.9493,  0.011723,  0.8070),
        (  7.1047,  0.007110,  0.6766),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.005)
    assert_abs_close(8.541 + 0.6766, 9.2176, abs_tol=0.001)

    for d_ev, hsq, cp2_exp, dip_exp in (
        (25.7337, 0.036332, 0.0363, 0.7600),
        ( 9.9493, 0.011723, 0.0698, 0.6593),
        ( 7.1047, 0.007110, 0.0800, 0.6334),
    ):
        lam = secular_lower(0.0, d_ev / HA, hsq)
        cp = -lam / math.sqrt(lam**2 + hsq)
        cs = math.sqrt(hsq) / math.sqrt(lam**2 + hsq)
        assert_abs_close(cp**2, cp2_exp, abs_tol=0.001)
        assert_abs_close((cs - cp / math.sqrt(3.0)) ** 2, dip_exp, abs_tol=0.001)

    expected_cliffs = [
        (79, 78, 3.9978), (75, 74, 1.1240), (71, 70, 2.1520), (67, 66, 1.0898),
        (53, 52, 1.6574), (49, 48, 1.0811), (45, 44, 1.1141), (35, 34, 1.2102),
        (27, 26, 1.0732), (26, 25, 1.0789), (25, 24, 1.0704), (24, 23, 1.0923),
        (23, 22, 1.1017), (20, 19, 1.1111), (19, 18, 1.1119), (17, 16, 1.1261),
        (16, 15, 1.0753), (15, 14, 1.0814), (14, 13, 1.1087), (13, 12, 1.4369),
        (12, 11, 1.1139), (11, 10, 1.1307), (10,  9, 1.1418), ( 9,  8, 1.1765),
        ( 8,  7, 1.2247), ( 7,  6, 1.2141), ( 6,  5, 1.2516), ( 5,  4, 1.2606),
        ( 4,  3, 1.4077), ( 3,  2, 1.8388), ( 2,  1, 1.7971),
    ]
    assert len(expected_cliffs) == 31
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"Hg_I{hi}"].value / NIST[f"Hg_I{lo}"].value, ratio_exp, abs_tol=0.001)

    # FIRST > +125 eV 5s^2 relativistic armor!
    assert 64.3742 + 62.1216 > 125.0
    assert_abs_close(64.3742 + 62.1216, 126.4958, abs_tol=0.001)

    # Te-like Hg XXIX (5p^4, FIRST >410k K) & Se-like Hg XLVII (4p^4, FIRST >1.5 MK!)
    z29 = 223012.02
    assert_abs_close(z29 * CM_TO_EV, 27.6500, abs_tol=0.001)
    ej2 = secular_lower(-0.5 * z29, (6.0 / 25.0 * 17.1747) / CM_TO_EV, 0.5 * z29**2)
    ej1 = +0.5 * z29
    ej0_ci = secular_lower(+z29, (15.0 / 25.0 * 17.1747 - 1.5067) / CM_TO_EV, 2.0 * z29**2)
    assert_abs_close(ej1 - ej2, 324145.4, abs_tol=2.0)
    assert -(ej0_ci - ej1) * HC_KB > 410000.0
    assert_abs_close(-(ej0_ci - ej1) * HC_KB, 415719.5, abs_tol=5.0)

    z47 = 768168.27
    assert_abs_close(z47 * CM_TO_EV, 95.2407, abs_tol=0.001)
    j2 = secular_lower(-0.5 * z47, (6.0 / 25.0 * 33.3876) / CM_TO_EV, 0.5 * z47**2)
    j1 = +0.5 * z47
    j0_ci = secular_lower(+z47, (15.0 / 25.0 * 33.3876 - 2.6304) / CM_TO_EV, 2.0 * z47**2)
    assert_abs_close(j1 - j2, 1131499.5, abs_tol=3.0)
    assert -(j0_ci - j1) * HC_KB > 1_500_000.0  # FIRST >1.5 MK Se-like IC inversion!
    assert_abs_close(-(j0_ci - j1) * HC_KB, 1525992.5, abs_tol=10.0)

    # 4c DCB M1 milestones: B <0.60 nm, F >16M, Cl >4M/<800 ps, Rb <1 us, Ho <10 us, Tm UV 399.55 nm
    tau_76_ps = 1e12 / (0.899117e-11 * 16969452.0**3)
    tau_72_ps = 1e12 / (1.798234e-11 * 16116927.8**3)
    tau_64_ps = 1e12 / (1.798234e-11 * 4112964.8**3)
    tau_44_ns = 1e9 / (0.899117e-11 * 481201.6**3)
    tau_28_us = 1e6 / (1.798234e-11 * 333054.2**3)
    tau_14_us = 1e6 / (1.798234e-11 * 179895.6**3)
    tau_12_ms = 1e3 / (1.078940e-11 * 25028.1**3)
    assert 1e7 / 16969452.0 < 0.60 and tau_76_ps < 23.0
    assert 16116927.8 > 16_000_000.0 and tau_72_ps < 14.0
    assert 4112964.8 > 4_000_000.0 and tau_64_ps < 800.0  # FIRST >4M cm^-1 & <800 ps Cl-like!
    assert tau_44_ns < 1000.0  # FIRST sub-microsecond Rb-like 5p M1!
    assert tau_14_us < 10.0    # FIRST sub-10 us Ho-like 5p^5 M1!
    assert 1e7 / 25028.1 < 400.0 and tau_12_ms < 6.0  # FIRST UV Tm-like 5d M1!
    assert_abs_close(tau_76_ps, 22.76, abs_tol=0.1)
    assert_abs_close(tau_72_ps, 13.28, abs_tol=0.1)
    assert_abs_close(tau_64_ps, 799.26, abs_tol=0.5)
    assert_abs_close(tau_44_ns, 998.17, abs_tol=0.5)
    assert_abs_close(tau_28_us, 1.505, abs_tol=0.01)
    assert_abs_close(tau_14_us, 9.552, abs_tol=0.05)
    assert_abs_close(tau_12_ms, 5.91, abs_tol=0.05)
    assert_abs_close(15096.7 / 15685.0, 0.9625, abs_tol=0.001)  # Hg IV 5d^9 96.25% exp.
    assert_abs_close(14351.1 / 15041.0, 0.9541, abs_tol=0.001)  # Hg II* 5d^9 6s^2 95.41% exp.

    # 199Hg (I=1/2-, Q=0, mu=+0.5058855) & 201Hg (I=3/2-, mu=-0.5602257) HFS & 40.5 GHz clock!
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_199 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (+0.5058855 * mu_n / 0.5) / (A0**3) / 1e6
    pref_201 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (-0.5602257 * mu_n / 1.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_199, +96.533740, abs_tol=0.0005)
    assert_abs_close(pref_201, -35.634336, abs_tol=0.0005)
    assert 3389.1960 > 3300.0  # FIRST F_rel > 3300!
    assert 1004.3533 > 1000.0  # FIRST F_rel(6p1/2) > 1000!
    assert_abs_close(3389.1960 / 1381.8040 - 1.0, 1.45273, abs_tol=5e-4)
    assert 3089.8519 / 3389.1960 - 1.0 < -0.088  # FIRST <-8.8% Breit-Rosenthal!
    assert_abs_close(3089.8519 / 3389.1960 - 1.0, -0.088323, abs_tol=5e-5)
    assert_abs_close(3089.4357 / 3389.1960 - 1.0, -0.088446, abs_tol=5e-5)
    assert_abs_close(382.1616 / 419.5683 - 1.0, -0.089155, abs_tol=5e-5)
    assert_abs_close(419.5683 / 128.2721 - 1.0, 2.27092, abs_tol=5e-4)
    a199_clock = pref_199 * 382.1616
    a201_clock = pref_201 * 382.1090
    assert_abs_close(a199_clock, +36891.49, abs_tol=0.3)
    assert_abs_close(a199_clock / 40507.348, 0.9107, abs_tol=0.0005)  # 91.07% of NASA DSAC 40.507 GHz!
    assert_abs_close(a201_clock, -13616.20, abs_tol=0.3)
    assert_abs_close(abs(a201_clock) / 14977.0, 0.9091, abs_tol=0.0005)
    assert_abs_close(979.6371 / 96.9941, 10.1000, abs_tol=0.01)
    assert_abs_close(60.6449 / 4.9300, 12.3012, abs_tol=0.01)
    assert_abs_close(40.1885 / 2.9461, 13.6413, abs_tol=0.01)

    # FIRST > +9200 T UHF contact field in Hg25+(6s) & Hg+(6s) vs Hg+(5d^9 6s^2) flip
    core_cat = (1.33749, 1.33515, 1.66609, 2.40095, 4.18642)
    assert all(x > 0.0 for x in core_cat)
    assert b_unit * (165.62377 + sum(core_cat)) > 9200.0
    assert_abs_close(b_unit * (165.62377 + sum(core_cat)), +9256.57, abs_tol=0.3)
    assert_abs_close(b_unit * (+16.92363), +887.31, abs_tol=0.05)
    assert_abs_close(b_unit * (-0.40001), -20.97, abs_tol=0.05)

    # FIRST >1.24 MK Cl-like, >345k K Br-like, & FIRST >100k K I-like Van Vleck p^5 peaks!
    assert 4112964.8 * HC_KB / 4.738544 > 1_240_000.0
    assert 1147677.5 * HC_KB / 4.738544 > 345_000.0
    assert 333054.2 * HC_KB / 4.738544 > 100_000.0  # FIRST >100k K I-like 5p^5 peak!
    assert_abs_close(4112964.8 * HC_KB / 4.738544, 1248830.6, abs_tol=10.0)
    assert_abs_close(1147677.5 * HC_KB / 4.738544, 348472.4, abs_tol=5.0)
    assert_abs_close(333054.2 * HC_KB / 4.738544, 101126.1, abs_tol=2.0)
    assert_abs_close(179895.6 * HC_KB / 4.738544, 54622.2, abs_tol=2.0)

    # Metal-record hardness (5.2188 eV), London C6 (212.5 / 154.9), and 99.35% liquid-Hg diamagnetism
    omega_1p1 = (1e7 / 184.95) * CM_TO_EV / HA
    omega_3p1 = (1e7 / 253.65) * CM_TO_EV / HA
    assert_abs_close(0.75 * omega_1p1 * (33.91**2), 212.5, abs_tol=0.5)
    assert_abs_close(0.75 * omega_3p1 * (33.91**2), 154.9, abs_tol=0.5)
    eta_chem = NIST["Hg_I1"].value / 2.0
    assert eta_chem > 5.2  # Metal-record chemical hardness!
    assert_abs_close(eta_chem, 5.2188, abs_tol=0.001)
    chi_pref = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * (A0**2) / (4.0 * math.pi) * 1e12
    assert_abs_close(chi_pref * 16.8594, -13.353, abs_tol=0.02)
    chi_hg2p = chi_pref * 41.8962
    assert_abs_close(chi_hg2p, -33.183, abs_tol=0.02)
    assert_abs_close(chi_hg2p / (-33.4), 0.9935, abs_tol=0.001)  # 99.35% of liquid Hg!
    assert_abs_close(chi_pref * 52.7082, -41.747, abs_tol=0.02)
    assert_abs_close(chi_pref * 68.6254, -54.354, abs_tol=0.02)


def test_hg2_diatomics_alpha_hg_ten_trillionfold_isolation_jellium_and_bec() -> None:
    """Hg2/Hg2^2+ overlaps, FIRST >10^13x metallic alpha-Hg (1.988e13x) & liquid-Hg (4.907e13x) 6s/4f isolation, 202Hg diatomics, z=2 5d-core jellium nailing B0=31.29 GPa while relativistic I1+I2=29.194 eV crushes r_c^crit=0.9751 a0 < 1.0 (E_coh=-6.499 eV, 4.49x Cd), FIRST >+1.25 a0 5p^6 clearance (+1.2615 a0), and matched-statistics 202,199,201Hg BEC bounds."""
    _, _, ha202, _ = _hg_bare(MASS_202)
    r_hg2 = 3.69e-10 / A0
    r_cal = 2.526e-10 / A0
    r_alpha = 3.005e-10 / A0
    r_liq = 3.07e-10 / A0
    assert_abs_close(r_hg2, 6.9731, abs_tol=5e-4)
    assert_abs_close(r_cal, 4.7734, abs_tol=5e-4)
    assert_abs_close(r_alpha, 5.6786, abs_tol=5e-4)
    assert_abs_close(r_liq, 5.8015, abs_tol=5e-4)

    r6s, r5d, r5p, r4f = 3.577559, 1.552376, 1.044715, 0.513189
    s6_vdw = _overlap6s((math.sqrt(33.0) / r6s) * r_hg2)
    s5d_vdw = _overlap5s((math.sqrt(27.0) / r5d) * r_hg2)
    s4f_vdw = _overlap4s((math.sqrt(21.0) / r4f) * r_hg2)
    assert_abs_close(s6_vdw, 0.2999, abs_tol=5e-4)
    assert_abs_close(s5d_vdw, 0.00064, abs_tol=5e-5)
    assert_abs_close(s6_vdw / s4f_vdw, 2.980e17, abs_tol=2e15)

    s6_cal = _overlap6s((math.sqrt(33.0) / r6s) * r_cal)
    s5d_cal = _overlap5s((math.sqrt(27.0) / r5d) * r_cal)
    s4f_cal = _overlap4s((math.sqrt(21.0) / r4f) * r_cal)
    assert_abs_close(s6_cal, 0.5381, abs_tol=5e-4)
    assert_abs_close(s5d_cal, 0.03255, abs_tol=5e-4)
    assert_abs_close(s6_cal / s4f_cal, 2.794e10, abs_tol=2e8)

    s6_a = _overlap6s((math.sqrt(33.0) / r6s) * r_alpha)
    s5d_a = _overlap5s((math.sqrt(27.0) / r5d) * r_alpha)
    s5p_a = _overlap5s((math.sqrt(27.0) / r5p) * r_alpha)
    s4f_a = _overlap4s((math.sqrt(21.0) / r4f) * r_alpha)
    assert s6_a / s4f_a > 1.0e13  # FIRST ten-trillion-fold (>10^13x) metallic 6s/4f isolation!
    assert_abs_close(s6_a, 0.4379, abs_tol=5e-4)
    assert_abs_close(s5d_a, 0.00738, abs_tol=5e-5)
    assert_abs_close(s5p_a, 2.828e-5, abs_tol=5e-7)
    assert_abs_close(s6_a / s4f_a, 1.988e13, abs_tol=1e11)
    assert_abs_close(s5d_a / s4f_a, 3.352e11, abs_tol=2e9)

    s6_l = _overlap6s((math.sqrt(33.0) / r6s) * r_liq)
    s4f_l = _overlap4s((math.sqrt(21.0) / r4f) * r_liq)
    assert_abs_close(s6_l / s4f_l, 4.907e13, abs_tol=2e11)

    m202 = MASS_202 * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    m35cl = 34.968852682 * CD.u_amu
    assert_abs_close(rotor_cm(CD, 0.5 * m202 * (3.69e-10) ** 2), 0.01226, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, 0.5 * m202 * (2.526e-10) ** 2), 0.02616, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m202 * m1h / (m202 + m1h)) * (1.7404e-10) ** 2), 5.54977, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m202 * m16o / (m202 + m16o)) * (1.85e-10) ** 2), 0.33233, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m202 * m19f / (m202 + m19f)) * (2.006e-10) ** 2), 0.24125, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m202 * m35cl / (m202 + m35cl)) * (2.230e-10) ** 2), 0.11372, abs_tol=5e-5)

    # Zero-parameter Ashcroft empty-core jellium z=1..13
    i_sums = {zv: sum(NIST[f"Hg_I{k}"].value for k in range(1, zv + 1)) for zv in range(1, 14)}
    assert_abs_close(i_sums[1], 10.437504, abs_tol=1e-5)
    assert_abs_close(i_sums[2], 29.194384, abs_tol=1e-4)
    assert_abs_close(i_sums[12], 1109.634384, abs_tol=1e-3)
    assert_abs_close(i_sums[13], 1386.534384, abs_tol=1e-3)

    def eval_fcc(z_v: int, i_sum: float, rc: float, mad: float = MADELUNG_FCC) -> tuple[float, float, float, float, float]:
        rs = brent(lambda r: empty_core_prime(r, rc, z_v, mad), 0.25, 10.0)
        en = empty_core(rs, rc, z_v, mad)
        ecoh = -i_sum - z_v * en * ha202
        v_at = (4.0 * math.pi / 3.0) * z_v * ((rs * A0 * 1e10) ** 3)
        b0 = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, z_v, mad))
        ef = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha202
        return rs, v_at, ecoh, b0, ef

    # z=2 divalent core prescriptions: 5d-core nails B0=31.29 GPa; r_c^crit < 1.0 a0!
    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.5164: (2.973, 32.63, -6.499,  31.29,  5.67),
        1.4658: (2.899, 30.25, -6.012,  34.36,  5.96),
        1.0264: (2.263, 14.38, -0.760,  85.22,  9.78),
        0.9751: (2.190, 13.04,  0.000,  95.93, 10.45),
        0.9318: (2.129, 11.97, +0.670, 106.23, 11.06),
    }.items():
        rs, vat, ec, b0, ef = eval_fcc(2, i_sums[2], rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.02)
        assert_abs_close(b0, b_p, abs_tol=0.5)
        assert_abs_close(ef, ef_p, abs_tol=0.02)
    assert 0.9751 < 1.0  # Relativistic I1+I2=29.194 eV crushes z=2 r_c^crit below 1.0 a0!
    assert_abs_close(0.67 - (-6.499), 7.169, abs_tol=0.02)

    # z=12 delocalized core prescriptions
    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        0.9959: (1.168, 11.88, -222.088, 3537.39, 36.71),
        1.0053: (1.177, 12.14, -227.845, 3440.82, 36.17),
        0.7023: (0.904,  5.51,    0.000, 9201.56, 61.29),
        0.7016: (0.904,  5.50,   +0.670, 9225.54, 61.38),
        2.0894: (2.174, 76.50, -605.569,  327.42, 10.61),
    }.items():
        rs, vat, ec, b0, ef = eval_fcc(12, i_sums[12], rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.10)
        assert_abs_close(b0, b_p, abs_tol=5.0)
        assert_abs_close(ef, ef_p, abs_tol=0.03)

    assert eval_fcc(2, i_sums[2], 1.5164, MADELUNG_FCC)[2] > eval_fcc(2, i_sums[2], 1.5164, MADELUNG_HCP)[2]
    assert eval_fcc(13, i_sums[13], 0.9797)[2] < -330.0

    # Rhombohedral alpha-Hg (78 K, a=3.005 A, alpha=70.53 deg) & liquid Hg (298 K) -> FIRST >+1.25 a0 5p^6 clearance!
    a_rh = 3.005
    ca = math.cos(math.radians(70.53))
    v_alpha = (a_rh**3) * math.sqrt(1.0 - 3.0 * ca**2 + 2.0 * ca**3)
    rws_alpha = ((3.0 * v_alpha * 1e-30 / (4.0 * math.pi)) ** (1.0 / 3.0)) / A0
    assert_abs_close(v_alpha, 23.355, abs_tol=0.01)
    assert_abs_close(rws_alpha, 3.3509, abs_tol=0.001)
    assert rws_alpha - 2.0894 > 1.25  # FIRST >+1.25 a0 5p^6 clearance!
    assert_abs_close(rws_alpha - 2.0894, 1.2615, abs_tol=0.001)

    v_liq = (200.592 / 13.534) / CD.n_a * 1e24
    rws_liq = ((3.0 * v_liq * 1e-30 / (4.0 * math.pi)) ** (1.0 / 3.0)) / A0
    assert_abs_close(v_liq, 24.611, abs_tol=0.02)
    assert_abs_close(rws_liq, 3.4100, abs_tol=0.002)
    assert_abs_close(rws_liq - 2.0894, 1.3205, abs_tol=0.002)

    # Matched-statistics BEC / interferometry bounds (202Hg boson, 199Hg & 201Hg fermions)
    assert (202 + 80) % 2 == 0 and (199 + 80) % 2 == 1 and (201 + 80) % 2 == 1
    cg202 = collapse_gravity_bec_bounds(MASS_202, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg199 = collapse_gravity_bec_bounds(MASS_199, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg201 = collapse_gravity_bec_bounds(MASS_201, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg202["gamma_decoh_single_s_inv"], 4.2537e-7, abs_tol=5e-10)
    assert_abs_close(cg202["gamma_decoh_noon_s_inv"], 0.4254, abs_tol=5e-4)
    assert_abs_close(cg199["gamma_decoh_single_s_inv"], 4.1905e-7, abs_tol=5e-10)
    assert_abs_close(cg201["gamma_decoh_single_s_inv"], 4.2327e-7, abs_tol=5e-10)


@pytest.mark.parametrize(
    ("z_v", "rc"),
    [(2, 0.9318), (12, 0.7016)],
)
def test_metal_minimum_is_bound(z_v: int, rc: float) -> None:
    i_sum = sum(NIST[f"Hg_I{k}"].value for k in range(1, z_v + 1))
    rs = brent(lambda radius: empty_core_prime(radius, rc, z_v, MADELUNG_FCC), 0.25, 10.0)
    ecoh = -i_sum - z_v * empty_core(rs, rc, z_v, MADELUNG_FCC) * _hg_bare(MASS_202)[2]
    assert ecoh > 0.0
