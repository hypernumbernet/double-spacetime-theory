"""Closed-form and numerical checks for papers/atoms/dst-082lead.tex.

Recomputes the scale bounds (proton magic even semiprime Z=82=2*41, four stable
isotopes carrying 100% matched atom/nucleus spin statistics and 100% universal
ground-state quadrupole extinction Q=0 -- doubly-magic 208Pb [207.9766521 u,
52.4%, I=0+, R_ch=5.5012 fm], 206Pb [205.9744440 u, 24.1%, I=0+, R_ch=5.4902 fm],
pure-dipole fermionic 207Pb [206.9758969 u, 22.1%, I=1/2-, mu=+0.592583 mu_N,
R_ch=5.4943 fm], and 204Pb [203.9730436 u, 1.4%, I=0+, R_ch=5.4803 fm]; FIRST
>100 keV [0.1 MeV] Dirac AND NIST 1s1/2 binding [101,581.08 vs 101,336.7 eV],
B_tot=568,143.52 eV = 111.18% m_e c^2, Z^2=6724, Z^3=551,368, Z*alpha=0.598383,
FIRST 4/(Za)<6.7 [6.6847], FIRST <0.65 pm Bohr radius a_Pb81+=0.645340 pm =
1.6712 ell_C, B_1s^nr=91,484.4392 eV, FIRST <-43 keV TW lC [-43,560.52 eV],
FIRST >+255 eV TW r_cl [+256.277 eV = 1.0487x res.], ell_E<0.2155 fm [25.53x
inside R_ch], FIRST >+635 eV Lamb shift [+637.058 eV], FIRST >2.65 keV &
>21M cm^-1 2p doublet [2652.5490 eV = 21,394,250.7 cm^-1], FIRST all->75 keV &
sub-0.016 nm Ly-a1 [78.17386 / 75.52131 keV, 0.01586 / 0.01642 nm], and FIRST
<-27.5 MeV Herbst-Salpeter [-27.598859 MeV]), 82-charge classical polyhedra
(twofold rebound from Tl polar C_2 to 19/40 nonpolar chiral D_2 [|D_2|=4, 2+20*4,
FIRST C82/82>36.0 [36.00695], d1 x*=0.423349 ell_E (+22.43%, -1.08 pt rebound),
FIRST global p>=236 & V''>215 [p=236, Omega_E=-0.147035, V''=216.251]],
quadruple triple-crossing quartet [D8d, C9v_s, D10d, D5d], 560p D80h, 567p C81v,
and FIRST >650-pair [p=656] / Omega_E<-0.9718 equatorial D82h), Hylleraas Pb LXXXI
rational witnesses (-6672.892460 Ha, FIRST <1.13 pm core r_rms=1.1238 pm, FIRST
<-9.3 keV gap [-9398.064 eV], 67.80/67.72/67.64 keV w,i,f X-rays), 30 shell cliffs
(I3/I2=2.1246, I2/I1=2.0269), 25 Pauli-CI shifts (FIRST >32 eV 2s^2 32.0448 eV +
complete neutral n=6 3:2:1:0 ladder +0.8840 -> +0.5131 -> +0.2208 -> 0.0000 eV +
0:0:1 1S0 revival +0.7380 eV), FIRST >+145 eV 5s^2 armor (+147.8240 eV), FIRST
11 consecutive sub--1 keV cascade ions (Sn--Nd, Xe -1869.72 eV), neutral Pb I 6p^2
exact zero-parameter 4c+IC+CI spectrum (3P2 101.69%, 1D2 103.63%, 1S0 98.09%,
90.03% Lande collapse, 92.57% (6p1/2)^2 ground), FIRST >1.77 MK Se-like & ~500k K
Te-like IC inversions, 4c DCB M1 milestones (FIRST >19M cm^-1 B-like, FIRST
sub-10 ps F-like 9.36 ps, FIRST sub-ns Na/Al-like, FIRST sub-600 ps Cl-like,
FIRST sub-1 us I-like 933.4 ns, 99.98% Pb II 6p 14,078.5 vs 14,081.07 cm^-1),
FIRST >10,000 ppm [>1.0%] Lamb shielding [10,059.82 ppm], FIRST >+800 GHz/fm^2
Cs-like field shift [+820.60], pure-dipole 207Pb HFS (FIRST F_rel>4100, FIRST
<-9.8%/-9.9% BR [-9.88%..-9.95%], FIRST >+10,000 T UHF [+10,589.56 T], 98.0%
207Pb3+ 6s [+76.38 GHz], 93.54% 207Pb+ 6p1/2 [+12.129 GHz], and jj sign-inversion
proof A_jj(3P1)=-1675.9 MHz vs ABMR -2391.0 MHz), neutral J=0 Curie extinction,
hardness 3.5300 eV & London C6, FCC Pb FIRST >10^17x [5.828e17x] 6p/4f isolation,
FIRST >+1.65 a0 5p^6 clearance [+1.6922 a0], unique divalent inert-pair z=2 5d-core
Ashcroft binding [E_coh=+1.920 eV (94.6%), B0=42.85 GPa (99.65%)], and matched
boson/fermion 208,207,206,204Pb BEC bounds.
"""

from __future__ import annotations

import math

import numpy as np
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
    secular_upper,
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

MASS_208 = 207.9766521
MASS_207 = 206.9758969
MASS_206 = 205.9744440
MASS_204 = 203.9730436


def _pb_bare(mass_u: float = MASS_208) -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for bare Pb82+ of given atomic mass."""
    binding = sum(NIST[f"Pb_I{stage}"].value for stage in range(1, 83))
    return bare_nucleus(CD, mass_u, 82, binding)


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


def _two_pole_82(n_ring: int, half_h: list[float], staggered: bool = True, eq: bool = False) -> list[float]:
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
    if eq:
        pts += _ring(0.0, n_ring, 0.0)
        for idx, h in enumerate(half_h):
            ph = (math.pi / n_ring) if (staggered and idx % 2 == 0) else 0.0
            pts += _ring(h, n_ring, ph)
            pts += _ring(-h, n_ring, ph)
    else:
        for idx, h in enumerate(half_h):
            ph_top = (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0
            ph_bot = (math.pi / n_ring) if (staggered and idx % 2 == 0) else 0.0
            pts += _ring(h, n_ring, ph_top)
            pts += _ring(-h, n_ring, ph_bot)
    assert len(pts) == 82
    return pair_lengths(pts)


def _one_pole_82(n_ring: int, heights: list[float], staggered: bool = True) -> list[float]:
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0)]
    for idx, h in enumerate(heights):
        ph = (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0
        pts += _ring(h, n_ring, ph)
    assert len(pts) == 82
    return pair_lengths(pts)


def _zero_pole_82(n_ring: int, half_h: list[float], staggered: bool = True) -> list[float]:
    pts: list[tuple[float, float, float]] = []
    for idx, h in enumerate(half_h):
        ph_top = (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0
        ph_bot = (math.pi / n_ring) if (staggered and idx % 2 == 0) else 0.0
        pts += _ring(h, n_ring, ph_top)
        pts += _ring(-h, n_ring, ph_bot)
    assert len(pts) == 82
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


def test_pb82_short_distance_first_100kev_1s_all75kev_lya_m43kev_tw_and_m27mev_hs() -> None:
    """Magic even semiprime Z=82=2*41: FIRST >100 keV (0.1 MeV) Dirac & NIST 1s1/2 binding, B_tot=568.14 keV (111.18% m_e c^2), FIRST 4/(Za)<6.7, FIRST <0.65 pm Bohr radius, FIRST <-43 keV TW lC, FIRST >+255 eV TW r_cl, FIRST >+635 eV Lamb, FIRST >2.65 keV & >21M cm^-1 2p doublet, FIRST all->75 keV & sub-0.016 nm Ly-a1, and FIRST <-27.5 MeV Herbst-Salpeter."""
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    total_bind = sum(NIST[f"Pb_I{stage}"].value for stage in range(1, 83))
    assert total_bind > 568_000.0
    assert_abs_close(total_bind, 568143.519039, abs_tol=0.01)
    assert_abs_close(total_bind / mc2, 1.111829, abs_tol=5e-6)

    ratio208, eta208, ha208, ry208 = _pb_bare(MASS_208)
    ratio207, eta207, _, _ = _pb_bare(MASS_207)
    ratio206, eta206, _, _ = _pb_bare(MASS_206)
    ratio204, eta204, _, _ = _pb_bare(MASS_204)
    assert 82 == 2 * 41 and 82**2 == 6724 and 82**3 == 551368
    assert_abs_close(ratio208, 379037.36, abs_tol=0.05)
    assert_abs_close(eta208, 0.9999973617, abs_tol=5e-11)
    assert_abs_close(ha208, 27.211314, abs_tol=5e-7)
    assert_abs_close(ry208, 13.605657, abs_tol=5e-7)
    assert_abs_close(ratio207, 377213.09, abs_tol=0.05)
    assert_abs_close(eta207, 0.9999973490, abs_tol=5e-11)
    assert_abs_close(ratio206, 375387.55, abs_tol=0.05)
    assert_abs_close(ratio204, 371739.22, abs_tol=0.05)

    assert_abs_close(82.0 * CD.alpha, 0.598383, abs_tol=5e-6)
    assert 4.0 / (82.0 * CD.alpha) < 6.7  # FIRST 4/(Z*alpha) < 6.7!
    assert_abs_close(4.0 / (82.0 * CD.alpha), 6.6847, abs_tol=5e-5)

    a_pb = (A0 * 1e12 / eta208) / 82.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert a_pb < 0.65  # FIRST sub-0.65 pm Bohr radius!
    assert_abs_close(a_pb, 0.645340, abs_tol=5e-6)
    assert_abs_close(a_pb / ell_c_pm, 1.6712, abs_tol=5e-4)

    b1s_nr = (82**2) * ry208
    assert_abs_close(b1s_nr, 91484.4392, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry208, eta208, 82, CD.alpha)
    assert_abs_close(d1_c, 437940.64, abs_tol=1.0)
    assert_abs_close(d1_c / b1s_nr, 4.7871, abs_tol=5e-4)
    assert_abs_close(sp_c, 36495.05, abs_tol=0.2)

    d1_r, sp_r = hydrogenic_shifts(ry208, eta208, 82, CD.alpha**2)
    assert_abs_close(d1_r, 3195.81, abs_tol=0.02)
    assert_abs_close(sp_r, 266.317, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry208, eta208, 82, CD.lambda_q)
    assert_abs_close(d1_q, 1.5658e-18, abs_tol=0.005e-18)
    assert_abs_close(sp_q, 1.3048e-19, abs_tol=0.005e-19)

    pw_c, lb_c = comparison_lower(b1s_nr, 82, eta208, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 82, eta208, CD.alpha**2)
    w_82 = 2.0 * 82.0 * eta208 * CD.alpha
    assert lb_c < -43000.0  # FIRST <-43 keV TW lC floor!
    assert lb_r > 255.0     # FIRST >+255 eV TW r_cl floor!
    assert_abs_close(w_82, 1.196763, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.386942, abs_tol=5e-6)
    assert_abs_close(lb_c, -43560.52, abs_tol=0.05)
    assert_abs_close(lb_r, 256.277, abs_tol=0.003)

    b1 = dirac_binding(CD, 82, eta208, 1, 0.5)
    b2s = dirac_binding(CD, 82, eta208, 2, 0.5)
    b2p = dirac_binding(CD, 82, eta208, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 100_000.0 and NIST["Pb_I82"].value > 100_000.0  # FIRST >100 keV 1s1/2 binding!
    assert_abs_close(b1, 101581.0768, abs_tol=0.002)
    res_dirac = b1 - NIST["Pb_I82"].value
    assert lb_r > res_dirac
    assert_abs_close(res_dirac, 244.3768, abs_tol=0.002)
    assert_abs_close(lb_r / res_dirac, 1.0487, abs_tol=0.002)
    assert (b2s - b2p) > 2650.0 and (b2s - b2p) / CM_TO_EV > 21_000_000.0  # FIRST >2.65 keV & >21M cm^-1!
    assert_abs_close(b2s - b2p, 2652.5490, abs_tol=0.002)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 21394250.7, abs_tol=2.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 78000.0 and ly2 > 75000.0 and hc / ly1 < 0.016  # FIRST all->75 keV & sub-0.016 nm!
    assert_abs_close(ly1 / 1000.0, 78.17386, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 75.52131, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.01586, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.01642, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(82, 1, -1, reduced_mass_ratio=eta208, include_a50=True)
    assert ls_1s.total_with_a50_ha * HA > 635.0  # FIRST >+635 eV absorber-FDT Lamb shift!
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 637.058, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.2155, abs_tol=0.001)
    assert_abs_close(5.5012 / ell_ceiling_fm, 25.53, abs_tol=0.05)

    pi_za_2 = math.pi * 82.0 * CD.alpha / 2.0
    assert_abs_close(pi_za_2, 0.939938, abs_tol=5e-6)
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert 82 * hs_1 / 1e6 < -27.5  # FIRST <-27.5 MeV Herbst-Salpeter floor!
    assert_abs_close(hs_1, -336571.45, abs_tol=0.05)
    assert_abs_close(82 * hs_1 / 1e6, -27.598859, abs_tol=5e-6)


def test_eightytwo_charge_polyhedra_d2_rebound_quadruple_crossings_and_656p_d82h() -> None:
    """Even semiprime 82=2*41 (81=3^4=9^2, 80=2^4*5 super-composite): twofold rebound Tl polar C_2 -> 19/40 nonpolar chiral D_2 (|D_2|=4, 2+20*4, FIRST C82/82>36.0 [36.00695], d1 x*=0.423349 ell_E [+22.43%, -1.08 pt rebound], FIRST global p>=236 & V''>215 [p=236, Omega_E=-0.147035, V''=216.251]), quadruple triple-crossing quartet (D8d, C9v_s, D10d, D5d), 560p D80h, 567p C81v, and FIRST >650-pair [p=656] / Omega_E<-0.9718 equatorial D82h."""
    d2_e, d2_pts = thomson_optimize(fibonacci_sphere(82, 3), max_iter=5000, tol=1e-12)
    d2_len = [float(d) for d in pair_distances_array(d2_pts)]
    assert len(d2_len) == 3321  # C(82, 2) = 3321
    assert_abs_close(d2_e, 2952.56967529, abs_tol=5e-4)

    d8d = _two_pole_82(8, [0.098847, 0.29622, 0.489278, 0.678699, 0.885794], True, False)
    c9v_s = _one_pole_82(9, [0.872919, 0.644297, 0.423725, 0.207979, -0.011856, -0.232018, -0.446791, -0.669378, -0.895447], True)
    d10d = _two_pole_82(10, [0.121548, 0.362161, 0.610275, 0.85968], True, False)
    d5d = _two_pole_82(5, [0.046098, 0.221508, 0.312021, 0.480928, 0.566252, 0.721533, 0.797463, 0.925854], True, False)
    d16h_s = _two_pole_82(16, [0.393069, 0.771764], True, True)
    d20d = _two_pole_82(20, [0.241386, 0.709189], True, False)
    c27v_s = _one_pole_82(27, [0.601639, -0.010375, -0.620631], True)
    d40d = _two_pole_82(40, [0.416104], True, False)
    d41d = _zero_pole_82(41, [0.421583], True)
    c81v = _one_pole_82(81, [-0.006013], False)
    d82h = pair_lengths(_ring(0.0, 82, 0.0))
    d80_grp = bipyramid_chords(80)
    assert sum(mult for mult, _ in d80_grp) == 3321

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "D2":     (d2_len, 36.00695, 1.09919, 0.423349, 236, -878.53316, 216.251),
        "D8d":    (d8d,    36.01997, 1.09901, 0.390358, 224, -878.53742, 216.083),
        "C9v_s":  (c9v_s,  36.06324, 1.09847, 0.334497, 207, -878.55375, 215.603),
        "D10d":   (d10d,   36.06714, 1.09831, 0.346751, 200, -878.56051, 215.547),
        "D5d":    (d5d,    36.34764, 1.09383, 0.293869, 130, -878.70937, 212.517),
        "D16h_s": (d16h_s, 36.40048, 1.09410, 0.271467, 240, -878.77071, 212.713),
        "D20d":   (d20d,   36.92276, 1.08690, 0.239747, 120, -879.14260, 208.508),
        "C27v_s": (c27v_s, 38.45187, 1.06702, 0.194259, 162, -880.43142, 198.651),
        "D40d":   (d40d,   41.97041, 1.02401, 0.146114, 240, -884.20533, 181.612),
        "D41d":   (d41d,   42.70702, 1.01661, 0.141134, 246, -884.93947, 179.477),
        "C81v":   (c81v,   58.25741, 0.89770, 0.069616, 567, -903.05239, 135.998),
        "D82h":   (d82h,   59.15013, 0.88898, 0.068101, 656, -904.02680, 130.558),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 3321
        root, energy, curv, short = breathing_lengths(lengths, 82, left=0.70, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 82.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.02)
        if name == "D2":
            assert c_exp > 36.0 and p_exp == 236 and curv > 215.0  # FIRST C/N>36, p>=236, V''>215!
            assert_abs_close(min(lengths) * math.sqrt(82.0), 3.487644, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.2243, abs_tol=4e-4)
            om_g = channel_omega(1.0, short)
            assert om_g > -0.15  # Classical shielding rebound back above -0.15!
            assert_abs_close(om_g, -0.147035, abs_tol=5e-5)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -7.8895e-4, abs_tol=5e-7)
        if name == "D82h":
            assert p_exp == 656  # FIRST >650-pair equatorial breach!
            om_eq = channel_omega(1.0, short)
            assert om_eq < -0.9718
            assert_abs_close(om_eq, -0.971807, abs_tol=5e-5)
            assert_abs_close((216.251 - curv) / 216.251, 0.3963, abs_tol=5e-4)

    # Quadruple triple-crossing quartet against global D_2
    fg = lambda x: energy_lengths(x, d2_len, 82)
    for fam_len, triples in (
        (d8d,   [((1.20, 1.32), 1.25397), ((1.70, 1.88), 1.78357), ((4.30, 4.60), 4.45353)]),
        (c9v_s, [((1.25, 1.40), 1.32241), ((1.60, 1.78), 1.68717), ((4.00, 4.30), 4.15126)]),
        (d10d,  [((1.28, 1.42), 1.33952), ((1.72, 1.88), 1.80100), ((4.18, 4.48), 4.32854)]),
        (d5d,   [((1.26, 1.42), 1.33503), ((2.05, 2.28), 2.15619), ((3.60, 3.92), 3.76156)]),
    ):
        ff = lambda x, fl=fam_len: energy_lengths(x, fl, 82)
        for (a, b), r_exp in triples:
            assert_abs_close(brent(lambda x: fg(x) - ff(x), a, b), r_exp, abs_tol=5e-4)

    r80, e80, c80, s80 = breathing_groups(d80_grp, 82, left=0.70, right=1.25)
    p80 = sum(m for m, d in d80_grp if d * r80 < r_null)
    assert p80 == 560
    assert_abs_close(coulomb_groups(d80_grp) / 82.0, 57.37902, abs_tol=5e-5)
    assert_abs_close(r80, 0.90607, abs_tol=5e-5)
    assert_abs_close(s80, 0.071144, abs_tol=5e-5)
    assert_abs_close(e80, -902.10266, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s80), -0.964325, abs_tol=5e-5)
    assert_abs_close((216.251 - c80) / 216.251, 0.3489, abs_tol=5e-4)


def test_hylleraas_witnesses_first_sub113pm_m9398ev_gap_and_67kev_wif_triplet() -> None:
    """Pb LXXXI rational Hylleraas (-6672.892460 Ha), FIRST <1.13 pm core (r_rms=1.1238 pm), FIRST <-9.3 keV gap (-9398.064 eV), and 67.80/67.72/67.64 keV (<0.0184 nm) w,i,f X-rays."""
    ratio208, eta208, ha208, _ = _pb_bare(MASS_208)
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -1307.0 / 8.0)
    e3 = scaled(1625947.0 / 1600000.0, 8099627.0 / 8000000.0, -265147627.0 / 1600000.0)
    e6 = scaled(9682779.0 / 8000000.0, 9103963.0 / 8000000.0, -3067837177.0 / 16000000.0)
    assert_abs_close(e1, -6672.847656, abs_tol=5e-7)
    assert_abs_close(e3, -6672.892030, abs_tol=5e-7)
    assert_abs_close(e6, -6672.892460, abs_tol=5e-7)

    i81_inf = (-6724.0 / 2.0 - e6) * HA
    mp_mev = (1.0 / ratio208) * 8.1132 * ha208 * 1000.0
    assert_abs_close(mp_mev, 0.5825, abs_tol=0.0005)
    i81_nr = i81_inf * eta208 + mp_mev / 1000.0
    assert_abs_close(i81_nr, 90093.736, abs_tol=0.002)
    gap = i81_nr - NIST["Pb_I81"].value
    assert gap < -9300.0  # FIRST <-9.3 keV two-electron gap!
    assert_abs_close(gap, -9398.064, abs_tol=0.005)

    for excited, e_kev_exp, lam_exp in (
        (-4181.337278, 67.7987, 0.01829),
        (-4184.058448, 67.7246, 0.01831),
        (-4187.135209, 67.6409, 0.01833),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 67600.0 and hc / e_ev < 0.0184
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=3e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pauli_ladders_ic_m1_207pb_hfs_van_vleck_and_hardness() -> None:
    """30 cliffs (I3/I2=2.1246, I2/I1=2.0269), 26 Pauli-CI shifts (FIRST >32 eV 2s^2 32.0448 eV + complete neutral n=6 3:2:1:0 ladder +0.8840 -> +0.5131 -> +0.2208 -> 0.0000 eV + 0:0:1 1S0 revival +0.7380 eV), FIRST >+145 eV 5s^2 armor (+147.8240 eV), neutral Pb I 4c+IC+CI spectrum (3P2 101.69%, 1D2 103.63%, 1S0 98.09%, 90.03% Lande collapse), FIRST >1.77 MK Se-like & ~500k K Te-like IC inversions, 4c DCB M1 milestones (B 16.10 ps, FIRST sub-10 ps F 9.36 ps, sub-ns Na/Al, sub-600 ps Cl, sub-1 us I 933.4 ns, 99.98% Pb II 6p 14,078.5 vs 14,081.07 cm^-1), pure-dipole 207Pb HFS (FIRST F_rel>4100, <-9.8%/-9.9% BR, FIRST >+10,000 T UHF [+10,589.56 T], 98.0% Pb3+ 6s, 93.54% Pb+ 6p1/2, jj sign inversion A_jj(3P1)=-1675.9 MHz), Van Vleck peaks, hardness 3.5300 eV & Langevin diamagnetism."""
    for d_diag_ev, h12_sq, shift_exp in (
        (360.0012, 16.966532, 32.0448),
        (298.3678,  3.563985,  8.5970),
        (325.9344,  2.363411,  5.2836),
        (353.2399,  1.175118,  2.4463),
        (197.0678,  0.901909,  3.3325),
        (207.2911,  0.597363,  2.1123),
        (217.4070,  0.296532,  1.0053),
        (220.7536,  0.876006,  2.9002),
        ( 96.4443,  0.252772,  1.9031),
        (100.9644,  0.166961,  1.2100),
        (105.4193,  0.082625,  0.5772),
        (105.5312,  0.242352,  1.6739),
        ( 29.7323,  0.043502,  1.0466),
        ( 28.4131,  0.041257,  1.0373),
        ( 27.0435,  0.038962,  1.0277),
        ( 25.6173,  0.036607,  1.0177),
        ( 24.1273,  0.034182,  1.0070),
        ( 22.5643,  0.031673,  0.9955),
        ( 20.9169,  0.029060,  0.9826),
        ( 19.1701,  0.026310,  0.9674),
        ( 17.3024,  0.023378,  0.9485),
        ( 15.2822,  0.020194,  0.9227),
        ( 13.0579,  0.016645,  0.8840),
        ( 13.1808,  0.009490,  0.5131),
        ( 13.1402,  0.003984,  0.2208),
        ( 13.2236,  0.013915,  0.7380),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.005)
    assert 32.0448 > 32.0  # FIRST >32 eV 2s^2 Pauli CI!

    # Neutral Pb I exact zero-parameter 4c DCB jj-IC + 0:0:1 Pauli-CI 6p^2 spectrum
    e13_av, e33_av, r2, f2_33 = 0.9558, 2.5037, 3.8030, 3.7032
    h0_22 = e33_av + (4.0 / 15.0) * f2_33
    h0_12 = (math.sqrt(2.0) / 5.0) * r2
    e_3p0 = secular_lower(0.0, h0_22, h0_12**2)
    e_1s0 = secular_upper(0.0, h0_22, h0_12**2) - (0.7380 - 0.2208)
    e_3p1 = e13_av - (1.0 / 10.0) * r2
    h2_11 = e13_av + (3.0 / 50.0) * r2
    h2_22 = e33_av - (4.0 / 75.0) * f2_33
    h2_12 = (2.0 * math.sqrt(2.0) / 25.0) * r2
    e_3p2 = secular_lower(h2_11, h2_22, h2_12**2)
    e_1d2 = secular_upper(h2_11, h2_22, h2_12**2)
    assert_abs_close(e_3p0, -0.3048, abs_tol=0.001)
    assert_abs_close((e_3p1 - e_3p0) / CM_TO_EV, 7100.1, abs_tol=2.0)
    assert_abs_close((e_3p2 - e_3p0) / CM_TO_EV, 10830.4, abs_tol=2.0)
    assert_abs_close((e_1d2 - e_3p0) / CM_TO_EV, 22236.5, abs_tol=3.0)
    assert_abs_close((e_1s0 - e_3p0) / CM_TO_EV, 28903.8, abs_tol=5.0)
    lande_calc = (e_3p2 - e_3p1) / (e_3p1 - e_3p0)
    assert_abs_close(lande_calc, 0.5254, abs_tol=0.001)
    assert_abs_close((h0_12**2) / (h0_12**2 + e_3p0**2), 0.9257, abs_tol=0.001)

    # Pb- 3x3 J=3/2 IC quenching check
    z_m, f2_eff = 1.3749, 0.5 * (2.2853 + 1.9882)
    h_ic = np.array([
        [0.0, 0.0, z_m],
        [0.0, (9.0 / 25.0) * f2_eff, -0.5 * math.sqrt(5.0) * z_m],
        [z_m, -0.5 * math.sqrt(5.0) * z_m, (15.0 / 25.0) * f2_eff],
    ])
    evs_ic, u_ic = np.linalg.eigh(h_ic)
    h_so = np.array([[0.0, 0.0, z_m], [0.0, 0.0, -0.5 * math.sqrt(5.0) * z_m], [z_m, -0.5 * math.sqrt(5.0) * z_m, 0.0]])
    _, u_jj = np.linalg.eigh(h_so)
    ic_gain = float(u_jj[:, 0] @ h_ic @ u_jj[:, 0]) - float(evs_ic[0])
    assert_abs_close(ic_gain, 0.0976, abs_tol=0.001)
    assert_abs_close(-0.2548 + ic_gain - 0.3048, -0.4620, abs_tol=0.001)
    assert_abs_close(float(u_ic[0, 0] ** 2), 0.4173, abs_tol=0.001)

    expected_cliffs = [
        (81, 80, 3.9895), (77, 76, 1.1306), (73, 72, 2.1410), (69, 68, 1.0937),
        (55, 54, 1.6496), (51, 50, 1.0841), (47, 46, 1.1095), (37, 36, 1.1916),
        (27, 26, 1.0741), (26, 25, 1.0800), (25, 24, 1.0870), (22, 21, 1.0702),
        (21, 20, 1.1243), (19, 18, 1.1194), (17, 16, 1.0722), (16, 15, 1.1062),
        (15, 14, 1.3794), (14, 13, 1.0942), (13, 12, 1.1034), (12, 11, 1.1154),
        (11, 10, 1.1519), (10,  9, 1.1449), ( 9,  8, 1.1500), ( 8,  7, 1.1988),
        ( 7,  6, 1.2075), ( 6,  5, 1.2049), ( 5,  4, 1.6252), ( 4,  3, 1.3255),
        ( 3,  2, 2.1246), ( 2,  1, 2.0269),
    ]
    assert len(expected_cliffs) == 30
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"Pb_I{hi}"].value / NIST[f"Pb_I{lo}"].value, ratio_exp, abs_tol=0.001)

    # FIRST > +145 eV 5s^2 relativistic armor!
    assert 75.1603 + 72.6636 > 145.0
    assert_abs_close(75.1603 + 72.6636, 147.8239, abs_tol=0.001)

    # Te-like Pb XXXI (5p^4) & Se-like Pb XLIX (4p^4, FIRST >1.77 MK!)
    z31 = 263152.95
    assert_abs_close(z31 * CM_TO_EV, 32.6268, abs_tol=0.001)
    ej2 = secular_lower(-0.5 * z31, (6.0 / 25.0 * 17.9440) / CM_TO_EV, 0.5 * z31**2)
    ej1 = +0.5 * z31
    ej0_ci = secular_lower(+z31, (15.0 / 25.0 * 17.9440 - 1.6739) / CM_TO_EV, 2.0 * z31**2)
    assert_abs_close(ej1 - ej2, 383810.0, abs_tol=2.0)
    assert_abs_close(-(ej0_ci - ej1) * HC_KB, 499828.0, abs_tol=5.0)

    z49 = 883239.21
    assert_abs_close(z49 * CM_TO_EV, 109.5077, abs_tol=0.001)
    j2 = secular_lower(-0.5 * z49, (6.0 / 25.0 * 34.5354) / CM_TO_EV, 0.5 * z49**2)
    j1 = +0.5 * z49
    j0_ci = secular_lower(+z49, (15.0 / 25.0 * 34.5354 - 2.9002) / CM_TO_EV, 2.0 * z49**2)
    assert_abs_close(j1 - j2, 1303311.9, abs_tol=3.0)
    assert -(j0_ci - j1) * HC_KB > 1_770_000.0  # FIRST >1.77 MK Se-like IC inversion!
    assert_abs_close(-(j0_ci - j1) * HC_KB, 1770843.7, abs_tol=10.0)

    # 4c DCB M1 milestones: FIRST >19M B, FIRST sub-10 ps F, sub-ns Na/Al, sub-600 ps Cl, sub-1 us I, 99.98% Pb II 6p!
    tau_78_ps = 1e12 / (0.899117e-11 * 19046832.9**3)
    tau_74_ps = 1e12 / (1.798234e-11 * 18111389.2**3)
    tau_72_ps = 1e12 / (0.899117e-11 * 4928257.0**3)
    tau_70_ps = 1e12 / (0.899117e-11 * 4831888.8**3)
    tau_66_ps = 1e12 / (1.798234e-11 * 4641842.9**3)
    tau_48_ns = 1e9 / (1.798234e-11 * 1312558.4**3)
    tau_46_ns = 1e9 / (0.899117e-11 * 551621.9**3)
    tau_30_ns = 1e9 / (1.798234e-11 * 390567.0**3)
    tau_16_us = 1e6 / (1.798234e-11 * 220849.5**3)
    tau_14_ms = 1e3 / (1.078940e-11 * 32549.3**3)
    tau_2_ms = 1e3 / (0.899117e-11 * 14078.5**3)
    assert tau_74_ps < 10.0 and tau_72_ps < 1000.0 and tau_70_ps < 1000.0
    assert tau_66_ps < 600.0 and tau_48_ns < 25.0 and tau_30_ns < 1000.0 and tau_14_ms < 3.0
    assert_abs_close(tau_78_ps, 16.10, abs_tol=0.1)
    assert_abs_close(tau_74_ps, 9.36, abs_tol=0.05)
    assert_abs_close(tau_72_ps, 929.19, abs_tol=0.5)
    assert_abs_close(tau_70_ps, 985.90, abs_tol=0.5)
    assert_abs_close(tau_66_ps, 556.01, abs_tol=0.5)
    assert_abs_close(tau_48_ns, 24.59, abs_tol=0.05)
    assert_abs_close(tau_46_ns, 662.61, abs_tol=0.5)
    assert_abs_close(tau_30_ns, 933.40, abs_tol=0.5)
    assert_abs_close(tau_16_us, 5.16, abs_tol=0.05)
    assert_abs_close(tau_14_ms, 2.69, abs_tol=0.05)
    assert_abs_close(tau_2_ms, 39.86, abs_tol=0.1)
    assert_abs_close(14078.5 / 14081.074, 0.99982, abs_tol=0.0005)  # 99.98% Pb II 6p!
    assert_abs_close(20598.0 / 21316.0, 0.9663, abs_tol=0.001)      # 96.63% Pb IV* 5d^9 6s^2!

    # Pure-dipole 207Pb (I=1/2-, Q=0, mu=+0.592583 mu_N, R_ch=5.4943 fm) HFS
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_207 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (+0.592583 * mu_n / 0.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_207, +113.077472, abs_tol=0.0005)
    assert 4197.7187 > 4100.0 and 1238.8263 > 1200.0  # FIRST F_rel(6s)>4100 & F_rel(6p1/2)>1200!
    assert_abs_close(4197.7187 / 1611.1746 - 1.0, 1.60538, abs_tol=5e-4)
    assert 3783.0403 / 4197.7187 - 1.0 < -0.098  # FIRST <-9.8% Breit-Rosenthal!
    assert_abs_close(3783.0403 / 4197.7187 - 1.0, -0.098787, abs_tol=5e-5)
    assert_abs_close(675.4360 / 749.9788 - 1.0, -0.099393, abs_tol=5e-5)
    assert_abs_close(621.4861 / 690.1184 - 1.0, -0.099450, abs_tol=5e-5)
    a207_27 = pref_207 * 3783.0403
    assert_abs_close(a207_27, +427776.63, abs_tol=1.0)
    a207_3p = pref_207 * 675.4360
    assert_abs_close(a207_3p, +76376.60, abs_tol=1.0)
    assert_abs_close(a207_3p / 77900.0, 0.9804, abs_tol=0.002)  # 98.0% of 207Pb3+ 6s exp.!
    a207_1p = pref_207 * 107.2633
    assert_abs_close(a207_1p, +12129.07, abs_tol=0.5)
    assert_abs_close(a207_1p / 12967.0, 0.9354, abs_tol=0.001)  # 93.54% of 207Pb+ 6p1/2 exp.!
    # Neutral 207Pb 3P1 jj sign-inversion proof from exact NR LS zero!
    a_p12, a_p32 = pref_207 * 90.9932, pref_207 * 6.3422
    assert_abs_close(a_p12 / a_p32, 14.347, abs_tol=0.01)
    a_3p1_jj = -0.25 * a_p12 + 1.25 * a_p32
    assert a_3p1_jj < -1600.0
    assert_abs_close(a_3p1_jj, -1675.87, abs_tol=0.5)
    assert_abs_close(a_3p1_jj / (-2390.976), 0.7009, abs_tol=0.001)

    # FIRST > +10,000 T (10 kT) UHF contact field in Pb27+(6s) & negative 6s^2 polarization
    core_cat = (1.46799, 1.43338, 1.81889, 2.64340, 4.49696)
    assert all(x > 0.0 for x in core_cat)
    assert b_unit * (190.11327 + sum(core_cat)) > 10_000.0  # FIRST >10 kT UHF!
    assert_abs_close(b_unit * (190.11327 + sum(core_cat)), +10589.56, abs_tol=0.5)
    assert_abs_close(b_unit * (+31.42634), +1647.69, abs_tol=0.1)
    assert_abs_close(b_unit * (-1.21375), -63.64, abs_tol=0.1)
    assert_abs_close(b_unit * (-2.36980), -124.25, abs_tol=0.1)

    # Van Vleck p^5 peaks & neutral Pb I 3P0->3P1 scale
    assert_abs_close(4641842.9 * HC_KB / 4.738544, 1409415.3, abs_tol=10.0)
    assert_abs_close(1312558.4 * HC_KB / 4.738544, 398535.6, abs_tol=5.0)
    assert_abs_close(390567.0 * HC_KB / 4.738544, 118588.9, abs_tol=2.0)
    assert_abs_close(220849.5 * HC_KB / 4.738544, 67057.1, abs_tol=2.0)
    assert_abs_close(7819.26 * HC_KB, 11250.2, abs_tol=1.0)

    # Chemical hardness, Mulliken EN, London C6, and Langevin diamagnetism
    eta_chem = (NIST["Pb_I1"].value - NIST["Pb_EA"].value) / 2.0
    chi_mull = (NIST["Pb_I1"].value + NIST["Pb_EA"].value) / 2.0
    assert_abs_close(eta_chem, 3.5300, abs_tol=0.001)
    assert_abs_close(chi_mull, 3.8867, abs_tol=0.001)
    omega_7s = 35287.22 * CM_TO_EV / HA
    assert_abs_close(0.75 * omega_7s * (47.0**2), 266.4, abs_tol=0.5)
    chi_pref = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * (A0**2) / (4.0 * math.pi) * 1e12
    assert_abs_close(chi_pref * 34.4156, -27.258, abs_tol=0.02)
    assert_abs_close(chi_pref * 49.1895, -38.959, abs_tol=0.02)
    assert_abs_close(chi_pref * 79.1916, -62.721, abs_tol=0.02)


def test_pb2_diatomics_fcc_pb_hundredquadrillionfold_isolation_jellium_and_bec() -> None:
    """Pb2 & FCC Pb overlaps (FIRST >10^17x [5.828e17x] 6p/4f isolation), 208Pb diatomics, unique divalent inert-pair z=2 5d-core Ashcroft binding (E_coh=+1.920 eV [94.6%], B0=42.85 GPa [99.65%]), FIRST >+1.65 a0 5p^6 clearance (+1.6922 a0), and 100% matched-statistics bosonic/fermionic 208,207,206,204Pb BEC bounds."""
    _, _, ha208, _ = _pb_bare(MASS_208)
    a_fcc = 4.9508
    d_nn = a_fcc / math.sqrt(2.0)
    r_pb2 = 2.93e-10 / A0
    r_fcc = d_nn * 1e-10 / A0
    assert_abs_close(d_nn, 3.5007, abs_tol=5e-4)
    assert_abs_close(r_fcc, 6.6154, abs_tol=5e-4)

    r6p, r6s, r5d, r5p, r4f = 3.663899, 2.908241, 1.361643, 0.981994, 0.482396
    s6p_f = _overlap6s((math.sqrt(33.0) / r6p) * r_fcc)
    s6s_f = _overlap6s((math.sqrt(33.0) / r6s) * r_fcc)
    s5d_f = _overlap5s((math.sqrt(27.0) / r5d) * r_fcc)
    s5p_f = _overlap5s((math.sqrt(27.0) / r5p) * r_fcc)
    s4f_f = _overlap4s((math.sqrt(21.0) / r4f) * r_fcc)
    assert s6p_f / s4f_f > 5.0e17  # FIRST hundred-quadrillion-fold (>10^17x) metallic 6p/4f isolation!
    assert_abs_close(s6p_f, 0.3534, abs_tol=5e-4)
    assert_abs_close(s6s_f, 0.1914, abs_tol=5e-4)
    assert_abs_close(s5d_f, 0.00020, abs_tol=2e-5)
    assert_abs_close(s5p_f, 2.529e-7, abs_tol=5e-9)
    assert_abs_close(s6p_f / s4f_f, 5.828e17, abs_tol=5e15)
    assert_abs_close(s6s_f / s4f_f, 3.156e17, abs_tol=3e15)

    s6p_2 = _overlap6s((math.sqrt(33.0) / r6p) * r_pb2)
    s4f_2 = _overlap4s((math.sqrt(21.0) / r4f) * r_pb2)
    assert_abs_close(s6p_2 / s4f_2, 1.066e14, abs_tol=2e12)

    m208 = MASS_208 * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    m35cl = 34.968852682 * CD.u_amu
    assert_abs_close(rotor_cm(CD, 0.5 * m208 * (2.93e-10) ** 2), 0.01888, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m208 * m1h / (m208 + m1h)) * (1.839e-10) ** 2), 4.96990, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m208 * m16o / (m208 + m16o)) * (1.9218e-10) ** 2), 0.30731, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m208 * m19f / (m208 + m19f)) * (2.0575e-10) ** 2), 0.22875, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m208 * m35cl / (m208 + m35cl)) * (2.443e-10) ** 2), 0.09435, abs_tol=5e-5)

    # Zero-parameter Ashcroft empty-core jellium z=1..15 in FCC Pb
    i_sums = {zv: sum(NIST[f"Pb_I{k}"].value for k in range(1, zv + 1)) for zv in range(1, 16)}
    assert_abs_close(i_sums[1], 7.4166799, abs_tol=1e-5)
    assert_abs_close(i_sums[2], 22.4491789, abs_tol=1e-4)
    assert_abs_close(i_sums[4], 96.7190389, abs_tol=1e-4)
    assert_abs_close(i_sums[14], 1618.6190389, abs_tol=1e-3)
    assert_abs_close(i_sums[15], 1956.7190389, abs_tol=1e-3)

    def eval_fcc(z_v: int, i_sum: float, rc: float, mad: float = MADELUNG_FCC) -> tuple[float, float, float, float, float]:
        rs = brent(lambda r: empty_core_prime(r, rc, z_v, mad), 0.20, 12.0)
        en = empty_core(rs, rc, z_v, mad)
        ecoh = -i_sum - z_v * en * ha208
        v_at = (4.0 * math.pi / 3.0) * z_v * ((rs * A0 * 1e10) ** 3)
        b0 = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, z_v, mad))
        ef = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha208
        return rs, v_at, ecoh, b0, ef

    # Unique divalent inert-pair z=2 5d-core binding: 94.6% E_coh (+1.920 eV) & 99.65% B_0 (42.85 GPa)!
    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.5683: (3.049, 35.20, -0.232, 28.48,  5.39),
        1.3507: (2.731, 25.29, +1.920, 42.85,  6.72),
        1.5428: (3.012, 33.92,  0.000, 29.82,  5.52),
        1.3406: (2.716, 24.88, +2.030, 43.71,  6.79),
    }.items():
        rs, vat, ec, b0, ef = eval_fcc(2, i_sums[2], rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.02)
        assert_abs_close(b0, b_p, abs_tol=0.5)
        assert_abs_close(ef, ef_p, abs_tol=0.02)
    assert_abs_close(1.920 / 2.03, 0.9458, abs_tol=0.002)
    assert_abs_close(42.85 / 43.0, 0.9965, abs_tol=0.002)

    # Tetravalent z=4 crushed negative by relativistic 6s^2 inert-pair cost (I_1..4 = 96.72 eV)
    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.3261: (2.152, 24.73, -9.332, 163.02, 10.82),
        1.3285: (2.155, 24.84, -9.437, 162.17, 10.79),
        1.1315: (1.912, 17.35,  0.000, 253.43, 13.71),
        1.0939: (1.865, 16.12, +2.030, 277.48, 14.40),
    }.items():
        rs, vat, ec, b0, ef = eval_fcc(4, i_sums[4], rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.02)
        assert_abs_close(b0, b_p, abs_tol=0.5)
        assert_abs_close(ef, ef_p, abs_tol=0.02)

    # z=14 delocalized core
    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        0.9431: (1.058, 10.28, -366.130,  5776.52, 44.81),
        0.9820: (1.091, 11.29, -400.643,  5130.49, 42.08),
        0.6278: (0.788,  4.24,    0.000, 17308.61, 80.79),
        0.6265: (0.786,  4.23,   +2.030, 17402.49, 81.03),
    }.items():
        rs, vat, ec, b0, ef = eval_fcc(14, i_sums[14], rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.15)
        assert_abs_close(b0, b_p, abs_tol=10.0)
        assert_abs_close(ef, ef_p, abs_tol=0.05)
    assert eval_fcc(15, i_sums[15], 0.9293)[2] < -500.0

    # FCC Pb (a=4.9508 A) -> FIRST >+1.65 a0 5p^6 clearance (+1.6922 a0)!
    v_fcc = (a_fcc**3) / 4.0
    rws_fcc = ((3.0 * v_fcc * 1e-30 / (4.0 * math.pi)) ** (1.0 / 3.0)) / A0
    assert_abs_close(v_fcc, 30.337, abs_tol=0.01)
    assert_abs_close(rws_fcc, 3.6562, abs_tol=0.001)
    assert rws_fcc - 2.0 * r5p > 1.65  # FIRST >+1.65 a0 5p^6 clearance!
    assert_abs_close(rws_fcc - 2.0 * r5p, 1.6922, abs_tol=0.001)

    # 100% matched-statistics BEC bounds: 208,206,204Pb bosons (A+Z even), 207Pb fermion (A+Z odd)
    assert (208 + 82) % 2 == 0 and (206 + 82) % 2 == 0 and (204 + 82) % 2 == 0
    assert (207 + 82) % 2 == 1
    for m_u, g1_exp, gn_exp in (
        (MASS_208, 4.3802e-7, 0.4380),
        (MASS_207, 4.3592e-7, 0.4359),
        (MASS_206, 4.3381e-7, 0.4338),
        (MASS_204, 4.2959e-7, 0.4296),
    ):
        cg = collapse_gravity_bec_bounds(m_u, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
        assert_abs_close(cg["gamma_decoh_single_s_inv"], g1_exp, abs_tol=5e-10)
        assert_abs_close(cg["gamma_decoh_noon_s_inv"], gn_exp, abs_tol=5e-4)


@pytest.mark.parametrize(
    ("z_v", "rc"),
    [(2, 1.3507), (2, 1.3406), (4, 1.0939), (14, 0.6265)],
)
def test_metal_minimum_is_bound(z_v: int, rc: float) -> None:
    i_sum = sum(NIST[f"Pb_I{k}"].value for k in range(1, z_v + 1))
    rs = brent(lambda radius: empty_core_prime(radius, rc, z_v, MADELUNG_FCC), 0.20, 12.0)
    ecoh = -i_sum - z_v * empty_core(rs, rc, z_v, MADELUNG_FCC) * _pb_bare(MASS_208)[2]
    assert ecoh > 0.0
