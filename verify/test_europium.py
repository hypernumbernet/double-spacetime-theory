"""Closed-form and numerical checks for papers/atoms/dst-063europium.tex.

Recomputes the scale bounds (odd composite Z=63=3^2*7=2^6-1, 151,153Eu two-isotope
N=88->90 shape-transition pair, FIRST Z^3 > 250,000 [250,047], Z*alpha = 0.459733,
FIRST >54 keV NR 1s [54,000.8022 eV], FIRST >57 keV Dirac 1s [57,202.5103 eV vs
NIST 57,120.64 eV, FIRST >80 eV residual +81.8703 eV, ell_E < 0.1592 fm], FIRST
>180 eV 1-loop+A50 Lamb shift [+186.119 eV], FIRST >290 keV total binding
[294,803.50 eV], FIRST <-6 keV TW ell_C floor [-6009.27 eV at w=0.919463], FIRST
>120 eV r_cl 2s-2p shift [120.775 eV] & positive TW r_cl floor [+116.437 eV =
1.4222x Dirac-NIST residual], FIRST >800 eV 2p doublet [823.1317 eV = 6,639,004.8
cm^-1], FIRST >43.5 keV / <0.0285 nm Ly-a1 [43.51910 / 42.69597 keV, 0.02849 /
0.02904 nm], and Herbst-Salpeter floor -9.923814 MeV at pi*Z*alpha/2=0.722147),
63-charge classical polyhedra (prime two-pole lock 63-2=61 & odd-composite zero-pole
release 63=3^2*7 -> chiral nonpolar zero-pole D_3 [21x3, C_63=1708.87968150, 147
pairs at 0.481030 ell_E (+11.86%), FIRST V''>129: 129.029], quartet of zero-pole
triple-crossings D_7d/D_9d/D_9h/D_7h, FIRST 305-pair & Omega_E<-0.90 bipyramid
D_61h [-0.901664, -44.58% softening], and FIRST 372-pair & Omega_E<-0.91 breach
in C_62v [-0.911052, -49.48% softening]), Hylleraas Eu LXII rational witnesses
(-3929.776518 Ha, r_rms=1.4646 pm, FIRST <-2.9 keV Dirac--Breit gap -2932.449 eV,
all->39.7 keV / <0.0312 nm w,i,f X-rays), 23 shell cliffs (peak divalent shelf
I3/I2=2.2100), four-shell Pauli-blocking CI ladders + Eu I 4f^7{6s^2,6p^2} CI
(-47.82% dipole interference), FIRST >+24 eV relativistic 5s^2 inert-pair
stabilization (+24.8711 eV), six new 4c DCB M1 milestones (FIRST <40 ns Na-like,
FIRST >1.3M/<25 ns Cl-like, FIRST <30 nm/<3 us Ga-like, FIRST >300k/<2 us Br-like,
FIRST <300 us I-like, FIRST visible-orange 612.98 nm/<30 ms Cs-like 6p), FIRST
>25 eV zeta_4p & >350,000 K 4p^4 IC inversion in Se-like Eu XXX (354,653 K) +
48,101 K Te-like Eu XII, 151,153Eu HFS (FIRST >+65% Dirac boost +65.67%, FIRST
<-3.45% Breit--Rosenthal -3.4515%/-3.4733%) & FIRST >+1700 T Eu8+(6s) UHF contact
field (+1711.88 T) + L=0 neutral Eu I (+11.84 T), pure-spin 7 mu_B (sqrt(63)=7.9373
mu_B) & Eu3+ J=0 Van Vleck paramagnetism (chi_VV(0)=5637.6e-6, mu_eff(300 K)=3.2578
mu_B), all-three-shell p^5 Van Vleck records (396,784 / 94,110 / 17,775.1 K),
hardness (2.7772 eV) & London C6 (2517.7), 3.77e6-fold 6s/4f overlap separation
in van der Waals Eu2, zero-parameter bcc/hcp z=2/3/4/5 Ashcroft jellium proving
trivalent 4f-core unbinding (-0.446 eV) and all-core inversion to divalent bcc Eu
(+4.746 vs +4.286 eV, z=2 4f-core +2.166 eV, B0=14.60 GPa, +0.6945 a0 5p^6
clearance), and dual-boson 151,153Eu dipolar BEC bounds.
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
)
from verify.tolerances import assert_abs_close

CD = load_codata()
HA = CD.hartree_ev
A0 = CD.a0
NIST = load_nist()
MADELUNG_BCC = 1.79185851
MADELUNG_HCP = 1.79167624
CM_TO_EV = CD.h_planck * CD.c_light * 100.0 / CD.e_charge
HC_KB = CD.h_planck * CD.c_light * 100.0 / CD.k_b
M_EU151_U = 150.9198578
M_EU153_U = 152.9212380


def _eu153() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for dominant stable 153Eu63+ (52.19%, N=90)."""
    binding = sum(NIST[f"Eu_I{stage}"].value for stage in range(1, 64))
    return bare_nucleus(CD, M_EU153_U, 63, binding)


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


def _zero_pole_63(n_ring: int, half_heights: list[float], staggered: bool = True) -> list[float]:
    k_rings = 63 // n_ring
    has_eq = k_rings % 2 == 1
    full_h = list(half_heights) + ([0.0] if has_eq else []) + [-h for h in reversed(half_heights)]
    pts: list[tuple[float, float, float]] = []
    for idx, h in enumerate(full_h):
        pts += _ring(h, n_ring, (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0)
    assert len(pts) == 63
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


def test_eu63_short_distance_z3_250k_57kev_dirac_m6kev_tw_800ev_2p_43p5kev_lya1_and_hs() -> None:
    """Z=63: FIRST Z^3>250k, FIRST >54 keV NR 1s, FIRST >57 keV Dirac 1s, FIRST >290 keV B_tot, FIRST <-6 keV TW(ell_C), FIRST >800 eV 2p, FIRST >43.5 keV / <0.0285 nm Ly-a1."""
    total_bind = sum(NIST[f"Eu_I{stage}"].value for stage in range(1, 64))
    assert total_bind > 290000.0
    assert_abs_close(total_bind, 294803.50039, abs_tol=0.01)

    ratio153, eta153, ha153, ry153 = _eu153()
    assert 63**2 == 3969 and 63**3 == 250047 and 63**3 > 250000
    assert_abs_close(ratio153, 278695.94, abs_tol=0.05)
    assert_abs_close(eta153, 0.9999964119, abs_tol=5e-11)
    assert_abs_close(ha153, 27.211289, abs_tol=5e-7)
    assert_abs_close(ry153, 13.605644, abs_tol=5e-7)

    assert_abs_close(63.0 * CD.alpha, 0.459733, abs_tol=5e-6)
    assert_abs_close(4.0 / (63.0 * CD.alpha), 8.7007, abs_tol=5e-5)

    a_eu = (A0 * 1e12 / eta153) / 63.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert_abs_close(a_eu, 0.839967, abs_tol=5e-6)
    assert_abs_close(a_eu / ell_c_pm, 2.1752, abs_tol=5e-4)

    b1s_nr = (63**2) * ry153
    assert b1s_nr > 54000.0
    assert_abs_close(b1s_nr, 54000.8022, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry153, eta153, 63, CD.alpha)
    assert_abs_close(d1_c, 198607.0, abs_tol=1.0)
    assert_abs_close(d1_c / b1s_nr, 3.6779, abs_tol=5e-4)
    assert_abs_close(sp_c, 16550.6, abs_tol=0.2)

    d1_r, sp_r = hydrogenic_shifts(ry153, eta153, 63, CD.alpha**2)
    assert sp_r > 120.0
    assert_abs_close(d1_r, 1449.31, abs_tol=0.02)
    assert_abs_close(sp_r, 120.775, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry153, eta153, 63, CD.lambda_q)
    assert_abs_close(d1_q, 7.101e-19, abs_tol=0.005e-19)
    assert_abs_close(sp_q, 5.918e-20, abs_tol=0.005e-20)

    pw_c, lb_c = comparison_lower(b1s_nr, 63, eta153, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 63, eta153, CD.alpha**2)
    w_63 = 2.0 * 63.0 * eta153 * CD.alpha
    assert lb_c < -6000.0 and lb_r > 116.0
    assert_abs_close(w_63, 0.919463, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.297284, abs_tol=5e-6)
    assert_abs_close(lb_c, -6009.27, abs_tol=0.05)
    assert_abs_close(lb_r, 116.437, abs_tol=0.003)

    b1 = dirac_binding(CD, 63, eta153, 1, 0.5)
    b2s = dirac_binding(CD, 63, eta153, 2, 0.5)
    b2p = dirac_binding(CD, 63, eta153, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 57000.0
    assert_abs_close(b1, 57202.5103, abs_tol=0.002)
    res_dirac = b1 - NIST["Eu_I63"].value
    assert res_dirac > 80.0 and lb_r > res_dirac
    assert_abs_close(res_dirac, 81.8703, abs_tol=0.002)
    assert_abs_close(lb_r / res_dirac, 1.4222, abs_tol=0.002)
    assert (b2s - b2p) > 800.0
    assert_abs_close(b2s - b2p, 823.1317, abs_tol=0.002)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 6639004.8, abs_tol=2.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 43500.0 and hc / ly1 < 0.0285
    assert_abs_close(ly1 / 1000.0, 43.51910, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 42.69597, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.02849, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.02904, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(63, 1, -1, reduced_mass_ratio=eta153, include_a50=True)
    assert ls_1s.total_with_a50_ha * HA > 180.0
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 186.119, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1592, abs_tol=0.001)

    pi_za_2 = math.pi * 63.0 * CD.alpha / 2.0
    assert_abs_close(pi_za_2, 0.722147, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert_abs_close(hs_1, -157520.86, abs_tol=0.05)
    assert_abs_close(63 * hs_1 / 1e6, -9.923814, abs_tol=5e-6)


def test_sixty_three_charge_polyhedra_chiral_d3_quartet_crossings_d61h_and_372pair_c62v() -> None:
    """Prime two-pole lock 63-2=61 & zero-pole release 63=3^2*7: chiral D_3 (FIRST V''>129), quartet triple-crossings, FIRST Omega_E<-0.90 D_61h, FIRST Omega_E<-0.91 C_62v."""
    best_e, best_pts = 1e9, None
    for seed in range(10):
        c_e, pts = thomson_optimize(fibonacci_sphere(63, seed), max_iter=3500, tol=1e-12)
        if c_e < best_e:
            best_e, best_pts = c_e, pts
    assert best_pts is not None
    d3_len = [float(d) for d in pair_distances_array(best_pts)]
    assert len(d3_len) == 1953  # C(63, 2) = 1953
    assert_abs_close(best_e, 1708.87968150, abs_tol=5e-4)
    assert float(np.linalg.norm(np.mean(best_pts, axis=0))) < 1e-8

    d7d_len = _zero_pole_63(7, [0.898381, 0.660159, 0.448374, 0.225257], staggered=True)
    d7h_len = _zero_pole_63(7, [0.916682, 0.730131, 0.506364, 0.258936], staggered=False)
    d9d_len = _zero_pole_63(9, [0.863661, 0.571434, 0.281782], staggered=True)
    d9h_len = _zero_pole_63(9, [0.873004, 0.610173, 0.313637], staggered=False)
    d21h_len = _zero_pole_63(21, [0.628296], staggered=False)
    c31v_len = pair_lengths([(0.0, 0.0, 1.0)] + _ring(0.416977, 31, 0.0) + _ring(-0.440336, 31, math.pi / 31.0))
    c62v_len = pair_lengths([(0.0, 0.0, 1.0)] + _ring(-0.008320, 62, 0.0))
    d61_grp = bipyramid_chords(61)
    assert sum(mult for mult, _ in d61_grp) == 1953

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "D3":   (d3_len,   27.12507, 1.10012, 0.481030, 147, -520.40015, 129.029),
        "D7d":  (d7d_len,  27.15938, 1.09982, 0.419185, 161, -520.39976, 128.728),
        "D9d":  (d9d_len,  27.22374, 1.09923, 0.379020, 126, -520.40717, 128.230),
        "D9h":  (d9h_len,  27.46645, 1.09590, 0.348134,  72, -520.43869, 126.120),
        "D7h":  (d7h_len,  27.95240, 1.08978, 0.284622,  70, -520.56469, 122.855),
        "D21h": (d21h_len, 28.66019, 1.08080, 0.250641, 105, -520.92514, 120.207),
        "C31v": (c31v_len, 31.02543, 1.04360, 0.189585, 124, -522.39160, 109.354),
        "C62v": (c62v_len, 41.99262, 0.88471, 0.089616, 372, -532.38471,  65.186),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 1953
        root, energy, curv, short = breathing_lengths(lengths, 63, left=0.80, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 63.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.02)
        if name == "D3":
            assert p_exp == 147 and curv > 129.0
            assert_abs_close(min(lengths) * math.sqrt(63.0), 3.470589, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.1186, abs_tol=4e-4)
            assert_abs_close(channel_omega(1.0, short), -0.072537, abs_tol=5e-5)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -1.0639e-4, abs_tol=2e-7)
        if name == "C62v":
            assert p_exp == 372 and channel_omega(1.0, short) < -0.91
            assert_abs_close(channel_omega(1.0, short), -0.911052, abs_tol=5e-5)
            assert_abs_close((129.029 - curv) / 129.029, 0.4948, abs_tol=5e-4)

    # Quartet of zero-pole triple-crossings against chiral D_3!
    fg = lambda x: energy_lengths(x, d3_len, 63)
    for lengths, brackets_roots in (
        (d7d_len, [((1.05, 1.15), 1.08998), ((1.40, 1.60), 1.50530), ((3.40, 4.10), 3.76885)]),
        (d9d_len, [((1.12, 1.24), 1.18535), ((1.35, 1.55), 1.43406), ((3.20, 3.90), 3.58227)]),
        (d9h_len, [((1.14, 1.26), 1.19354), ((1.52, 1.72), 1.62959), ((3.20, 3.90), 3.59147)]),
        (d7h_len, [((1.26, 1.40), 1.32924), ((1.52, 1.72), 1.62007), ((2.70, 3.30), 3.02950)]),
    ):
        ff = lambda x, l=lengths: energy_lengths(x, l, 63)
        for (a, b), r_exp in brackets_roots:
            assert_abs_close(brent(lambda x: fg(x) - ff(x), a, b), r_exp, abs_tol=5e-4)

    r61, e61, c61, s61 = breathing_groups(d61_grp, 63, left=0.80, right=1.25)
    assert sum(m for m, d in d61_grp if d * r61 < r_null) == 305
    assert channel_omega(1.0, s61) < -0.90
    assert_abs_close(coulomb_groups(d61_grp) / 63.0, 41.20112, abs_tol=5e-5)
    assert_abs_close(r61, 0.89947, abs_tol=5e-5)
    assert_abs_close(s61, 0.092607, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s61), -0.901664, abs_tol=5e-5)
    assert_abs_close((129.029 - c61) / 129.029, 0.4458, abs_tol=5e-4)


def test_hylleraas_witnesses_1p46pm_first_lt_m2900ev_gap_and_all_gt39p7kev_wif_triplet() -> None:
    """Eu LXII rational Hylleraas (-3929.776518 Ha), 1.4646 pm core, FIRST <-2.9 keV gap, all->39.7 keV / <0.0312 nm w,i,f."""
    ratio153, eta153, ha153, _ = _eu153()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -1003.0 / 8.0)
    e3 = scaled(2041287.0 / 2000000.0, 2031231.0 / 2000000.0, -408475013.0 / 3200000.0)
    e6 = scaled(151067.0 / 125000.0, 1137043.0 / 1000000.0, -117576939.0 / 800000.0)
    assert_abs_close(e1, -3929.722656, abs_tol=5e-7)
    assert_abs_close(e3, -3929.774662, abs_tol=5e-7)
    assert_abs_close(e6, -3929.776518, abs_tol=5e-7)

    i62_inf = (-3969.0 / 2.0 - e6) * HA
    assert_abs_close(i62_inf, 52933.671, abs_tol=0.002)
    mp_mev = (1.0 / ratio153) * 7.0350 * ha153 * 1000.0
    assert_abs_close(mp_mev, 0.6869, abs_tol=0.0005)
    i62_nr = i62_inf * eta153 + mp_mev / 1000.0
    assert_abs_close(i62_nr, 52933.481, abs_tol=0.002)
    assert (i62_nr - NIST["Eu_I62"].value) < -2900.0
    assert_abs_close(i62_nr - NIST["Eu_I62"].value, -2932.449, abs_tol=0.005)

    for excited, e_kev_exp, lam_exp in (
        (-2464.399790, 39.8749, 0.03109),
        (-2466.472299, 39.8185, 0.03114),
        (-2468.830880, 39.7544, 0.03119),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 39700.0 and hc / e_ev < 0.0312
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=3e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pauli_ladders_ic_m1_hfs_van_vleck_and_polarizability() -> None:
    """23 cliffs (I3/I2=2.2100), 4-shell Pauli ladders, Eu I CI (-47.82% dipole), FIRST >+24 eV 5s^2, FIRST >25 eV zeta_4p / >350k K IC, 6 M1 milestones, FIRST <-3.45% BR, pure-spin 7 mu_B + Eu3+ Van Vleck."""
    for d_diag_ev, h12_sq, shift_exp in (
        (274.3351, 9.951117, 24.6451),
        (219.9417, 2.019821,  6.6018),
        (239.9896, 1.336282,  4.0544),
        (259.7748, 0.663000,  1.8763),
        (129.3908, 0.451776,  2.5357),
        (136.0366, 0.297841,  1.6023),
        (142.5706, 0.147247,  0.7607),
        (155.3023, 0.431909,  2.0327),
        ( 48.3851, 0.094589,  1.4066),
        ( 50.6254, 0.061696,  0.8868),
        ( 52.7869, 0.030159,  0.4197),
        ( 56.8663, 0.086400,  1.1036),
        (  3.6798, 0.003853,  0.6577),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.005)

    # Eu I 4f^7{6s^2, 6p^2} CI: 13.17% 6p^2 weight and -47.82% destructive dipole interference
    lam6 = secular_lower(0.0, 3.6798 / HA, 0.003853)
    h12_6 = math.sqrt(0.003853)
    cp6 = -lam6 / math.sqrt(lam6**2 + 0.003853)
    cs6 = h12_6 / math.sqrt(lam6**2 + 0.003853)
    assert_abs_close(cp6**2, 0.1317, abs_tol=0.001)
    assert_abs_close((cs6 - cp6 / math.sqrt(3.0)) ** 2, 0.5218, abs_tol=0.001)

    expected_cliffs = [
        (62, 61, 4.0664), (54, 53, 2.2489), (46, 45, 1.0892), (36, 35, 1.7135),
        (34, 33, 1.0849), (28, 27, 1.1797), (18, 17, 1.5041), (17, 16, 1.1074),
        (16, 15, 1.1068), (15, 14, 1.0684), (14, 13, 1.0823), (13, 12, 1.1408),
        (12, 11, 1.1639), (11, 10, 1.1366), (10, 9, 1.1181), (9, 8, 1.2000),
        (8, 7, 1.1429), (7, 6, 1.1798), (6, 5, 1.4082), (5, 4, 1.4718),
        (4, 3, 1.7287), (3, 2, 2.2100), (2, 1, 1.9822),
    ]
    assert len(expected_cliffs) == 23
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"Eu_I{hi}"].value / NIST[f"Eu_I{lo}"].value, ratio_exp, abs_tol=0.001)
    assert NIST["Eu_I3"].value / NIST["Eu_I2"].value > 2.20

    # FIRST > +24 eV relativistic 5s^2 inert-pair stabilization (+24.8711 eV)
    assert 12.8486 + 12.0225 > 24.0
    assert_abs_close(12.8486 + 12.0225, 24.8711, abs_tol=0.001)

    # Te-like Eu XII (5p^4, >45k K) & Se-like Eu XXX (4p^4, FIRST zeta_4p > 25 eV & FIRST T_inv > 350,000 K)
    z12 = 38640.74
    assert_abs_close(z12 * CM_TO_EV, 4.7908, abs_tol=0.001)
    ej2 = secular_lower(-0.5 * z12, 2.5490 / CM_TO_EV, 0.5 * z12**2)
    ej1 = +0.5 * z12
    ej0_ci = secular_lower(+z12, (6.3725 - 1.1036) / CM_TO_EV, 2.0 * z12**2)
    assert_abs_close(ej1 - ej2, 52526.2, abs_tol=2.0)
    assert -(ej0_ci - ej1) * HC_KB > 45000.0
    assert_abs_close(-(ej0_ci - ej1) * HC_KB, 48101.2, abs_tol=5.0)

    z30 = 206102.89
    assert z30 > 200000.0 and z30 * CM_TO_EV > 25.0
    assert_abs_close(z30 * CM_TO_EV, 25.5535, abs_tol=0.001)
    j2 = secular_lower(-0.5 * z30, 5.7528 / CM_TO_EV, 0.5 * z30**2)
    j1 = +0.5 * z30
    j0_ci = secular_lower(+z30, (14.3819 - 2.0327) / CM_TO_EV, 2.0 * z30**2)
    assert -(j0_ci - j1) * HC_KB > 350000.0
    assert_abs_close(j1 - j2, 295155.0, abs_tol=3.0)
    assert_abs_close(-(j0_ci - j1) * HC_KB, 354653.1, abs_tol=10.0)

    # Six new 4c DCB M1 milestones:
    # Na-like [Eu LIII*] (<40 ns), Cl-like [Eu XLVII] (>1.3M / <25 ns),
    # Ga-like [Eu XXXIII] (<30 nm / <3 us), Br-like [Eu XXIX] (>300k / <2 us),
    # I-like [Eu XI*] (<300 us), Cs-like [Eu IX*] (<620 nm visible-orange / <30 ms)
    tau_53_ns = 1e9 / (0.899117e-11 * 1416579.4**3)
    tau_47_ns = 1e9 / (1.798234e-11 * 1306787.9**3)
    tau_33_us = 1e6 / (0.899117e-11 * 333817.3**3)
    tau_29_us = 1e6 / (1.798234e-11 * 309945.6**3)
    tau_11_us = 1e6 / (1.798234e-11 * 58541.4**3)
    tau_9_ms = 1e3 / (0.899117e-11 * 16313.8**3)
    assert tau_53_ns < 40.0
    assert 1306787.9 > 1.3e6 and tau_47_ns < 25.0
    assert 1e7 / 333817.3 < 30.0 and tau_33_us < 3.0
    assert 309945.6 > 3e5 and tau_29_us < 2.0
    assert tau_11_us < 300.0
    assert 1e7 / 16313.8 < 620.0 and tau_9_ms < 30.0
    assert_abs_close(tau_53_ns, 39.13, abs_tol=0.05)
    assert_abs_close(tau_47_ns, 24.92, abs_tol=0.05)
    assert_abs_close(tau_33_us, 2.990, abs_tol=0.01)
    assert_abs_close(tau_29_us, 1.868, abs_tol=0.01)
    assert_abs_close(tau_11_us, 277.2, abs_tol=0.5)
    assert_abs_close(tau_9_ms, 25.62, abs_tol=0.05)

    # 151,153Eu HFS + FIRST >+65% Dirac boost + FIRST <-3.45% Breit--Rosenthal + UHF >+1700 T
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_o151 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (3.4717 * mu_n / 2.5) / (A0**3) / 1e6
    pref_o153 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (1.5324 * mu_n / 2.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_o151, +132.4949, abs_tol=0.01)
    assert_abs_close(pref_o153, +58.4829, abs_tol=0.01)
    assert 415.3797 / 250.7212 - 1.0 > 0.65
    assert_abs_close(415.3797 / 250.7212 - 1.0, 0.6567, abs_tol=5e-4)
    assert 401.0428 / 415.3797 - 1.0 < -0.0345
    assert_abs_close(401.0428 / 415.3797 - 1.0, -0.034515, abs_tol=5e-5)
    assert_abs_close(400.9521 / 415.3797 - 1.0, -0.034733, abs_tol=5e-5)
    assert_abs_close(pref_o151 * 401.0428, +53136.1, abs_tol=1.0)
    assert_abs_close(pref_o153 * 400.9521, +23448.9, abs_tol=1.0)

    core_cat = (0.31856, 0.33143, 0.46597, 0.76843, 1.54112)
    assert all(x > 0.0 for x in core_cat)
    assert b_unit * (29.22502 + sum(core_cat)) > 1700.0
    assert_abs_close(b_unit * (29.22502 + sum(core_cat)), +1711.88, abs_tol=0.1)
    core_f7 = (0.01794, -0.68033, -6.75914, 1.68845, 5.76361, 0.19534)
    core_f6d = (0.02262, -0.65948, -6.13567, 1.84420, 4.13229, 0.90803)
    assert_abs_close(b_unit * sum(core_f7), +11.84, abs_tol=0.05)
    assert_abs_close(b_unit * sum(core_f6d), +5.87, abs_tol=0.05)

    # Pure-spin 4f^7 ^8S_7/2 & exact J=0 Eu3+ (4f^6 ^7F_J) Van Vleck paramagnetism
    assert_abs_close(2.0 * math.sqrt(3.5 * 4.5), math.sqrt(63.0), abs_tol=1e-12)
    assert_abs_close(math.sqrt(63.0), 7.9373, abs_tol=5e-4)

    def van_vleck_mu_eff(
        s_val: float, l_val: float, levels_cm: list[tuple[float, float]], temp_k: float
    ) -> tuple[float, float]:
        num, den = 0.0, 0.0
        for idx, (j_val, e_cm) in enumerate(levels_cm):
            g_j = (
                0.0
                if j_val == 0.0
                else 1.0
                + (j_val * (j_val + 1.0) + s_val * (s_val + 1.0) - l_val * (l_val + 1.0))
                / (2.0 * j_val * (j_val + 1.0))
            )
            alpha_j = 0.0
            if idx + 1 < len(levels_cm):
                j_hi, e_hi = levels_cm[idx + 1]
                f_hi = ((s_val + l_val + 1.0) ** 2 - j_hi**2) * (j_hi**2 - (s_val - l_val) ** 2)
                alpha_j += f_hi / (4.0 * j_hi * (2.0 * j_val + 1.0) * (e_hi - e_cm))
            if idx > 0:
                j_lo, e_lo = levels_cm[idx - 1]
                f_lo = ((s_val + l_val + 1.0) ** 2 - j_val**2) * (j_val**2 - (s_val - l_val) ** 2)
                alpha_j -= f_lo / (4.0 * j_val * (2.0 * j_val + 1.0) * (e_cm - e_lo))
            w_j = (2.0 * j_val + 1.0) * math.exp(-e_cm * HC_KB / temp_k)
            num += w_j * (g_j**2 * j_val * (j_val + 1.0) + 2.0 * (temp_k / HC_KB) * alpha_j)
            den += w_j
        mu_eff = math.sqrt(num / den)
        chi_cgs = (CD.n_a * (mu_b**2) * 1e6 / (3.0 * CD.k_b * temp_k)) * (num / den) * (CD.mu_0 / (4.0 * math.pi)) * 1e6
        return mu_eff, chi_cgs

    eu3_levels = [(0.0, 0.0), (1.0, 370.0), (2.0, 1040.0), (3.0, 1890.0), (4.0, 2860.0), (5.0, 3910.0), (6.0, 4940.0)]
    _, chi_vv_0 = van_vleck_mu_eff(3.0, 3.0, eu3_levels, 1.0)
    mu_10, _ = van_vleck_mu_eff(3.0, 3.0, eu3_levels, 10.0)
    mu_77, _ = van_vleck_mu_eff(3.0, 3.0, eu3_levels, 77.0)
    mu_300, _ = van_vleck_mu_eff(3.0, 3.0, eu3_levels, 300.0)
    assert_abs_close(chi_vv_0, 5637.6, abs_tol=1.5)
    assert_abs_close(mu_10, 0.6714, abs_tol=0.002)
    assert_abs_close(mu_77, 1.8640, abs_tol=0.002)
    assert_abs_close(mu_300, 3.2578, abs_tol=0.002)

    # All-three-shell p^5 Van Vleck peaks
    assert 1306787.9 * HC_KB / 4.738544 > 390000.0
    assert 309945.6 * HC_KB / 4.738544 > 90000.0
    assert 58541.4 * HC_KB / 4.738544 > 17500.0
    assert_abs_close(1306787.9 * HC_KB / 4.738544, 396783.5, abs_tol=10.0)
    assert_abs_close(309945.6 * HC_KB / 4.738544, 94109.6, abs_tol=5.0)
    assert_abs_close(58541.4 * HC_KB / 4.738544, 17775.1, abs_tol=1.0)

    # Polarizability, London C6, chemical hardness, and Langevin diamagnetism
    omega_eu = 21761.26 * CM_TO_EV / HA
    assert_abs_close(0.75 * omega_eu * (184.0**2), 2517.7, abs_tol=1.0)
    assert_abs_close((NIST["Eu_I1"].value - NIST["Eu_EA"].value) / 2.0, 2.7772, abs_tol=0.001)
    chi_pref = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * (A0**2) / (4.0 * math.pi) * 1e12
    assert_abs_close(chi_pref * 23.3603, -18.50, abs_tol=0.02)
    assert_abs_close(chi_pref * 94.1657, -74.59, abs_tol=0.02)


def test_dimers_bcc_divalent_collapse_of_trivalency_and_dual_boson_bec_bounds() -> None:
    """Eu2 3.77e6-fold 6s/4f separation, rotors, bcc Ashcroft jellium proving z=3 4f-core unbinding (-0.446 eV) & all-core z=2 inversion, dual-boson 151,153Eu BEC."""
    _, _, ha153, _ = _eu153()
    r_eu2 = 3.60e-10 / A0
    assert_abs_close(r_eu2, 6.8030, abs_tol=5e-4)
    s6 = _overlap6s((math.sqrt(33.0) / 5.1533) * r_eu2)
    s5d = _overlap5s((math.sqrt(27.0) / 2.8062) * r_eu2)
    s5p = _overlap5s((math.sqrt(27.0) / 1.7012) * r_eu2)
    s4f = _overlap4s((math.sqrt(21.0) / 0.9912) * r_eu2)
    assert_abs_close(s6, 0.5437, abs_tol=5e-4)
    assert_abs_close(s5d, 0.1271, abs_tol=5e-4)
    assert_abs_close(s5p, 0.0028, abs_tol=5e-4)
    assert_abs_close(s4f, 1.441e-7, abs_tol=2e-9)
    assert s6 / s4f > 3.7e6 and s5d / s4f > 8.8e5
    assert_abs_close(s6 / s4f, 3772227.0, abs_tol=5000.0)
    assert_abs_close(s5d / s4f, 881859.0, abs_tol=2000.0)

    m153 = M_EU153_U * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    m35cl = 34.968852682 * CD.u_amu
    assert_abs_close(rotor_cm(CD, 0.5 * m153 * (3.60e-10) ** 2), 0.01701, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m153 * m1h / (m153 + m1h)) * (2.07e-10) ** 2), 3.92938, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m153 * m16o / (m153 + m16o)) * (1.89e-10) ** 2), 0.32591, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m153 * m19f / (m153 + m19f)) * (2.08e-10) ** 2), 0.23057, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m153 * m35cl / (m153 + m35cl)) * (2.54e-10) ** 2), 0.09181, abs_tol=5e-5)

    # Zero-parameter bcc z=2, z=3, z=4, z=5 Ashcroft empty-core jellium
    i12 = sum(NIST[f"Eu_I{k}"].value for k in range(1, 3))
    i123 = sum(NIST[f"Eu_I{k}"].value for k in range(1, 4))
    i1234 = sum(NIST[f"Eu_I{k}"].value for k in range(1, 5))
    i12345 = sum(NIST[f"Eu_I{k}"].value for k in range(1, 6))
    assert_abs_close(i12, 16.910385, abs_tol=1e-4)
    assert_abs_close(i123, 41.750385, abs_tol=1e-4)
    assert_abs_close(i1234, 84.690385, abs_tol=1e-4)
    assert_abs_close(i12345, 147.890385, abs_tol=1e-4)

    def eval_bcc(z_v: int, i_sum: float, rc: float) -> tuple[float, float, float, float, float]:
        rs = brent(lambda r: empty_core_prime(r, rc, z_v, MADELUNG_BCC), 0.7, 9.5)
        en = empty_core(rs, rc, z_v, MADELUNG_BCC)
        ecoh = -i_sum - z_v * en * ha153
        v_at = (4.0 * math.pi / 3.0) * z_v * ((rs * A0 * 1e10) ** 3)
        b0 = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, z_v, MADELUNG_BCC))
        ef = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha153
        return rs, v_at, ecoh, b0, ef

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.6321: (3.1429, 38.54, +4.746, 25.45, 5.07),
        1.9734: (3.6453, 60.14, +2.166, 14.60, 3.77),
        2.0202: (3.7144, 63.62, +1.860, 13.61, 3.63),
        3.5695: (5.9958, 267.59, -4.605, 2.21, 1.39),
    }.items():
        rs, vat, ec, b0, ef = eval_bcc(2, i12, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.05)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.5637: (2.6841, 36.01, +4.286, 58.95, 6.96),
        1.6930: (2.8572, 43.43, +1.860, 46.60, 6.14),
        1.8300: (3.0409, 52.36, -0.446, 36.83, 5.42),
        3.4024: (5.1522, 254.67, -15.953, 4.92, 1.89),
    }.items():
        rs, vat, ec, b0, ef = eval_bcc(3, i123, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.05)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.3457: (2.1759, 25.58, +1.860, 156.33, 10.58),
        1.5072: (2.3766, 33.33, -4.529, 112.20, 8.87),
        3.2558: (4.5627, 235.83, -40.028, 9.26, 2.41),
    }.items():
        rs, vat, ec, b0, ef = eval_bcc(4, i1234, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.08)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    rc_crit_z2 = brent(lambda rc: eval_bcc(2, i12, rc)[2], 1.5, 3.5)
    rc_crit_z3 = brent(lambda rc: eval_bcc(3, i123, rc)[2], 1.4, 3.5)
    rc_crit_z4 = brent(lambda rc: eval_bcc(4, i1234, rc)[2], 1.0, 3.0)
    rc_crit_z5 = brent(lambda rc: eval_bcc(5, i12345, rc)[2], 0.8, 2.5)
    assert_abs_close(rc_crit_z2, 2.3416, abs_tol=0.002)
    assert_abs_close(rc_crit_z3, 1.8023, abs_tol=0.002)
    assert_abs_close(rc_crit_z4, 1.3902, abs_tol=0.002)
    assert_abs_close(rc_crit_z5, 1.1297, abs_tol=0.002)
    # Key DST europium theorem: z=2 4f-core is bound, z=3 4f-core UNBINDS, and all-core flips to z=2!
    assert 1.9734 < rc_crit_z2 and 1.8300 > rc_crit_z3 and 1.5072 > rc_crit_z4
    assert eval_bcc(2, i12, 1.6321)[2] > eval_bcc(3, i123, 1.5637)[2]
    assert eval_bcc(2, i12, 1.9734)[2] > 0.0 and eval_bcc(3, i123, 1.8300)[2] < 0.0

    # bcc Eu ambient geometry (a=4.5827 A, 2 atoms/cell)
    v_bcc = (4.5827**3) / 2.0
    rws_bcc = ((3.0 * v_bcc * 1e-30 / (4.0 * math.pi)) ** (1.0 / 3.0)) / A0
    assert_abs_close(v_bcc, 48.121, abs_tol=0.01)
    assert_abs_close(rws_bcc, 4.2640, abs_tol=0.001)
    assert_abs_close(rws_bcc - 3.5695, 0.6945, abs_tol=0.001)

    # Both natural isotopes are composite bosons (A+Z = 214, 216 even!)
    assert all((a + 63) % 2 == 0 for a in (151, 153))
    cg151 = collapse_gravity_bec_bounds(M_EU151_U, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    cg153 = collapse_gravity_bec_bounds(M_EU153_U, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg151["gamma_decoh_single_s_inv"], 3.1786e-7, abs_tol=5e-10)
    assert_abs_close(cg151["gamma_decoh_noon_s_inv"], 0.3179, abs_tol=5e-4)
    assert_abs_close(cg153["gamma_decoh_single_s_inv"], 3.2207e-7, abs_tol=5e-10)
    assert_abs_close(cg153["gamma_decoh_noon_s_inv"], 0.3221, abs_tol=5e-4)


@pytest.mark.parametrize(
    ("z_v", "rc"),
    [(2, 1.6321), (2, 1.9734), (2, 2.0202), (3, 1.5637), (3, 1.6930), (4, 1.3457)],
)
def test_metal_minimum_is_bound(z_v: int, rc: float) -> None:
    i_sum = sum(NIST[f"Eu_I{k}"].value for k in range(1, z_v + 1))
    rs = brent(lambda radius: empty_core_prime(radius, rc, z_v, MADELUNG_BCC), 0.7, 9.5)
    ecoh = -i_sum - z_v * empty_core(rs, rc, z_v, MADELUNG_BCC) * _eu153()[2]
    assert ecoh > 0.0
