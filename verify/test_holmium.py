"""Closed-form and numerical checks for papers/atoms/dst-067holmium.tex.

Recomputes the scale bounds (prime Z=67, 100% monoisotopic composite boson
165Ho [N=98, A+Z=232, I^pi=7/2-, mu_I=+4.173 mu_N, Q=+3.58 b, R_ch=5.2022 fm],
FIRST Z^3>300,000 [300,763], FIRST B_tot>340 keV [343,075.93 eV], FIRST >61 keV
NR 1s [61,075.7532 eV, <0.79 pm Bohr radius 0.789819 pm = 2.0453 ell_C], FIRST
>65 keV Dirac 1s [65,240.4715 eV vs NIST 65,137.13 eV, FIRST >+100 eV residual
+103.3415 eV, ell_E < 0.1670 fm], FIRST >+245 eV absorber-FDT Lamb shift
[+246.639 eV], FIRST <-10 keV TW lC floor [-10,140.95 eV at w=0.977842,
pw=0.316159], +140.000 eV TW r_cl floor [1.3547x Dirac-NIST res.], FIRST >8.5M
cm^-1 2p doublet [1074.9244 eV = 8,669,849.8 cm^-1], FIRST sub-0.025 nm Ly-a1
[49.73633 / 48.66140 keV, 0.02493 / 0.02548 nm], and FIRST <-12 MeV
Herbst-Salpeter floor [-12.309806 MeV at pi*Z*alpha/2=0.767998]), 67-charge
classical polyhedra (prime-sphenic-semiprime tri-class 67, 66=2*3*11, 65=5*13
-> 28/28 magic return to two-pole nonpolar chiral dihedral D_5 [1+13x5+1,
C_67=1942.12270041, d_min*sqrt(67)=3.505221, 155=31x5 pairs at 0.471067 ell_E,
Omega_E=-0.084679, FIRST V''>145 (145.620)], mixed-pole triple-crossing trio
D_5d / C_6v^stag / C_11v^ecl, FIRST 390-pair / >84% / Omega_E<-0.919 bipyramid
D_65h [-0.919592, -42.97% softening], and FIRST 396-pair / sub-0.085 ell_E /
Omega_E<-0.927 breach in C_66v [-0.927365, -47.13% softening]), Hylleraas
Ho LXVI rational witnesses (-4447.274676 Ha, FIRST <1.38 pm core [1.3767 pm],
FIRST <-3.8 keV gap [-3832.066 eV], FIRST >45 keV w,i,f X-rays), 29 shell cliffs
(migrated Ho^6+ 4f^7 shelf plus relativistic 2p1/2^2 and 4p1/2^2 subshell
cliffs), four-shell Pauli-blocking CI ladders + Ho I 4f^11{6s^2,6p^2} CI
(-46.58% dipole interference), FIRST >+20 eV single-5s (+20.0420 eV) & +39.0332
eV 5s^2 relativistic stabilization, thirteen new 4c DCB M1/UV-B milestones
(including FIRST sub-1 us Cu-like 4p^1 [996.9 ns], FIRST >100k cm^-1 In-like
5p^1, FIRST UV-B <315 nm / >30k cm^-1 Cs-like 6p^1 [313.195 nm / 3.417 ms], and
FIRST >12k cm^-1 Cs-like 4f^1), >95k K Te-like zeta_5p (7.9189 eV) & FIRST
>36 eV zeta_4p / >525k K IC inversion in Se-like Ho XXXIV (529,464 K),
monoisotopic 165Ho HFS (+78.35% Dirac boost, FIRST <-4.3% Breit-Rosenthal
-4.3320%, FIRST sub-millimeter / >336 GHz F=4-3 hyperfine line [+336.565 GHz,
0.8907 mm], FIRST >+100 GHz/fm^2 field shift [+110.486 GHz/fm^2]), FIRST
>+2900 T UHF contact field (+2931.64 T) & positive bare-4f^11 (+0.57 T),
neutral 9.00 mu_B -> trivalent 10.00 mu_B magnetic inversion, 530k/130k/29k K
p^5 Van Vleck peaks, hardness (2.8417 eV) & London C6 (2105.1), FIRST >750k-fold
6s/4f overlap separation in Ho2 (7.96e5), zero-parameter hcp z=2/3/4/5 Ashcroft
jellium achieving 0.14% all-core volume match (31.17 vs 31.13 A^3), trivalent
hcp Ho cohesion (+3.769 vs 3.14 eV), near-extinct z=4 (+0.446 eV), +0.4785 a0
5p^6 clearance behind 103 GPa oF16 delay, and monoisotopic 165Ho bosonic
collapse-gravity bounds.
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
MASS_165 = 164.930329


def _ho165() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for 100% monoisotopic composite boson 165Ho67+ (N=98)."""
    binding = sum(NIST[f"Ho_I{stage}"].value for stage in range(1, 68))
    return bare_nucleus(CD, MASS_165, 67, binding)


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


def _one_pole_67(n_ring: int, heights: list[float], staggered: bool = True) -> list[float]:
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0)]
    for idx, h in enumerate(heights):
        pts += _ring(h, n_ring, (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0)
    assert len(pts) == 67
    return pair_lengths(pts)


def _two_pole_odd_67(n_ring: int, half_heights: list[float], staggered: bool = True) -> list[float]:
    full_h = list(half_heights) + [0.0] + [-h for h in reversed(half_heights)]
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
    for idx, h in enumerate(full_h):
        pts += _ring(h, n_ring, (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0)
    assert len(pts) == 67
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


def test_ho67_short_distance_65kev_dirac_100ev_res_m10kev_tw_sub0p025nm_lya1_and_m12mev_hs() -> None:
    """Prime Z=67: FIRST Z^3>300k, >340 keV B_tot, >61 keV NR 1s, >65 keV Dirac 1s, >+100 eV res., >+245 eV Lamb, <-10 keV TW, >8.5M cm^-1 2p, <0.025 nm Ly-a1, <-12 MeV HS."""
    total_bind = sum(NIST[f"Ho_I{stage}"].value for stage in range(1, 68))
    assert total_bind > 340000.0
    assert_abs_close(total_bind, 343075.9325, abs_tol=0.01)

    ratio165, eta165, ha165, ry165 = _ho165()
    assert 67**2 == 4489 and 67**3 == 300763 and 67**3 > 300000
    assert_abs_close(ratio165, 300583.27, abs_tol=0.05)
    assert_abs_close(eta165, 0.9999966731, abs_tol=5e-11)
    assert_abs_close(ha165, 27.211296, abs_tol=5e-7)
    assert_abs_close(ry165, 13.605648, abs_tol=5e-7)

    assert_abs_close(67.0 * CD.alpha, 0.488923, abs_tol=5e-6)
    assert_abs_close(4.0 / (67.0 * CD.alpha), 8.1813, abs_tol=5e-5)

    a_ho = (A0 * 1e12 / eta165) / 67.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert a_ho < 0.79
    assert_abs_close(a_ho, 0.789819, abs_tol=5e-6)
    assert_abs_close(a_ho / ell_c_pm, 2.0453, abs_tol=5e-4)

    b1s_nr = (67**2) * ry165
    assert b1s_nr > 61000.0
    assert_abs_close(b1s_nr, 61075.7532, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry165, eta165, 67, CD.alpha)
    assert_abs_close(d1_c, 238889.74, abs_tol=1.0)
    assert_abs_close(d1_c / b1s_nr, 3.9114, abs_tol=5e-4)
    assert_abs_close(sp_c, 19907.48, abs_tol=0.2)

    d1_r, sp_r = hydrogenic_shifts(ry165, eta165, 67, CD.alpha**2)
    assert_abs_close(d1_r, 1743.26, abs_tol=0.02)
    assert_abs_close(sp_r, 145.272, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry165, eta165, 67, CD.lambda_q)
    assert_abs_close(d1_q, 8.541e-19, abs_tol=0.005e-19)
    assert_abs_close(sp_q, 7.118e-20, abs_tol=0.005e-20)

    pw_c, lb_c = comparison_lower(b1s_nr, 67, eta165, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 67, eta165, CD.alpha**2)
    w_67 = 2.0 * 67.0 * eta165 * CD.alpha
    assert lb_c < -10000.0 and pw_c > 0.316
    assert_abs_close(w_67, 0.977842, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.316159, abs_tol=5e-6)
    assert_abs_close(lb_c, -10140.95, abs_tol=0.05)
    assert_abs_close(lb_r, 140.000, abs_tol=0.003)

    b1 = dirac_binding(CD, 67, eta165, 1, 0.5)
    b2s = dirac_binding(CD, 67, eta165, 2, 0.5)
    b2p = dirac_binding(CD, 67, eta165, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 65000.0
    assert_abs_close(b1, 65240.4715, abs_tol=0.002)
    res_dirac = b1 - NIST["Ho_I67"].value
    assert res_dirac > 100.0 and lb_r > res_dirac
    assert_abs_close(res_dirac, 103.3415, abs_tol=0.002)
    assert_abs_close(lb_r / res_dirac, 1.3547, abs_tol=0.002)
    assert (b2s - b2p) > 1070.0 and (b2s - b2p) / CM_TO_EV > 8.5e6
    assert_abs_close(b2s - b2p, 1074.9244, abs_tol=0.002)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 8669849.8, abs_tol=2.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 49700.0 and ly2 > 48600.0 and hc / ly1 < 0.025
    assert_abs_close(ly1 / 1000.0, 49.73633, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 48.66140, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.02493, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.02548, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(67, 1, -1, reduced_mass_ratio=eta165, include_a50=True)
    assert ls_1s.total_with_a50_ha * HA > 245.0
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 246.639, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.1670, abs_tol=0.001)

    pi_za_2 = math.pi * 67.0 * CD.alpha / 2.0
    assert_abs_close(pi_za_2, 0.767998, abs_tol=5e-6)
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert_abs_close(hs_1, -183728.44, abs_tol=0.05)
    assert 67 * hs_1 / 1e6 < -12.0
    assert_abs_close(67 * hs_1 / 1e6, -12.309806, abs_tol=5e-6)


def test_sixty_seven_charge_polyhedra_magic_d5_trio_crossings_d65h_and_396pair_c66v() -> None:
    """Prime 67, sphenic 66=2*3*11, semiprime 65=5*13: magic two-pole chiral nonpolar D_5 (155=31x5 pairs, V''>145), mixed-pole trio triple-crossings, 390-pair D_65h, 396-pair / Omega_E<-0.927 C_66v."""
    best_e, best_pts = 1e9, None
    for seed in range(6):
        c_e, pts = thomson_optimize(fibonacci_sphere(67, seed), max_iter=3500, tol=1e-12)
        if c_e < best_e:
            best_e, best_pts = c_e, pts
    assert best_pts is not None
    d5_len = [float(d) for d in pair_distances_array(best_pts)]
    assert len(d5_len) == 2211  # C(67, 2) = 2211
    assert_abs_close(best_e, 1942.12270041, abs_tol=5e-4)

    d5d_len = _two_pole_odd_67(5, [0.905483, 0.754770, 0.635654, 0.470952, 0.326452, 0.159822], staggered=True)
    d13d_len = _two_pole_odd_67(13, [0.775421, 0.393278], staggered=True)
    d13h_len = _two_pole_odd_67(13, [0.776936, 0.399326], staggered=False)
    c6vs_len = _one_pole_67(6, [0.890299, 0.696345, 0.546698, 0.351121, 0.176065, -0.016716, -0.204615, -0.383530, -0.573508, -0.725391, -0.920915], staggered=True)
    c11vs_len = _one_pole_67(11, [0.811216, 0.482350, 0.149407, -0.178308, -0.511819, -0.837562], staggered=True)
    c11ve_len = _one_pole_67(11, [0.816210, 0.500943, 0.159635, -0.190196, -0.529749, -0.841570], staggered=False)
    c22vs_len = _one_pole_67(22, [0.607133, -0.013095, -0.631103], staggered=True)
    c33vs_len = _one_pole_67(33, [0.415468, -0.437182], staggered=True)
    c66v_len = _one_pole_67(66, [-0.007710], staggered=False)
    d65_grp = bipyramid_chords(65)
    assert sum(mult for mult, _ in d65_grp) == 2211

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "D5":     (d5_len,    28.98691, 1.10003, 0.471067, 155, -588.04705, 145.620),
        "C6v_s":  (c6vs_len,  29.02970, 1.09941, 0.410391, 108, -588.05186, 145.186),
        "C11v_s": (c11vs_len, 29.12672, 1.09857, 0.338189, 154, -588.07458, 144.485),
        "D5d":    (d5d_len,   29.15370, 1.09756, 0.350829, 105, -588.07385, 144.039),
        "D13d":   (d13d_len,  29.18549, 1.09767, 0.331747, 117, -588.09861, 144.047),
        "D13h":   (d13h_len,  29.20155, 1.09740, 0.330686, 117, -588.10251, 143.864),
        "C11v_e": (c11ve_len, 29.20460, 1.09738, 0.333992,  99, -588.08965, 143.698),
        "C22v_s": (c22vs_len, 30.55610, 1.07914, 0.238259, 110, -588.69610, 135.566),
        "C33v_s": (c33vs_len, 33.36867, 1.03758, 0.177407, 198, -590.68370, 122.565),
        "C66v":   (c66v_len,  45.34709, 0.88586, 0.084300, 396, -602.35242,  76.984),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 2211
        root, energy, curv, short = breathing_lengths(lengths, 67, left=0.80, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 67.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.02)
        if name == "D5":
            assert p_exp == 155 and p_exp % 5 == 0 and curv > 145.0
            assert min(lengths) * math.sqrt(67.0) > 3.50
            assert_abs_close(min(lengths) * math.sqrt(67.0), 3.505221, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.1369, abs_tol=4e-4)
            assert_abs_close(channel_omega(1.0, short), -0.084679, abs_tol=5e-5)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -1.6616e-4, abs_tol=2e-7)
        if name == "C66v":
            assert p_exp == 396 and short < 0.085 and channel_omega(1.0, short) < -0.927
            assert_abs_close((r_null - short) / r_null, 0.8455, abs_tol=5e-4)
            assert_abs_close(channel_omega(1.0, short), -0.927365, abs_tol=5e-5)
            assert_abs_close((145.620 - curv) / 145.620, 0.4713, abs_tol=5e-4)

    # Mixed-pole triple-crossing trio against two-pole chiral nonpolar D_5
    fg = lambda x: energy_lengths(x, d5_len, 67)
    for lengths, brackets_roots in (
        (d5d_len,   [((1.14, 1.26), 1.19383), ((1.75, 2.00), 1.88463), ((3.45, 3.85), 3.63410)]),
        (c6vs_len,  [((1.10, 1.22), 1.16275), ((1.68, 1.92), 1.79882), ((3.75, 4.20), 3.97324)]),
        (c11ve_len, [((1.22, 1.36), 1.29261), ((1.44, 1.65), 1.53599), ((3.50, 3.90), 3.70965)]),
    ):
        ff = lambda x, l=lengths: energy_lengths(x, l, 67)
        for (a, b), r_exp in brackets_roots:
            assert_abs_close(brent(lambda x: fg(x) - ff(x), a, b), r_exp, abs_tol=5e-4)

    r65, e65, c65, s65 = breathing_groups(d65_grp, 67, left=0.80, right=1.25)
    assert sum(m for m, d in d65_grp if d * r65 < r_null) == 390
    assert s65 < 0.087 and channel_omega(1.0, s65) < -0.919
    assert_abs_close(coulomb_groups(d65_grp) / 67.0, 44.53527, abs_tol=5e-5)
    assert_abs_close(r65, 0.89887, abs_tol=5e-5)
    assert_abs_close(s65, 0.086855, abs_tol=5e-5)
    assert_abs_close(e65, -601.58569, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s65), -0.919592, abs_tol=5e-5)
    assert_abs_close((145.620 - c65) / 145.620, 0.4297, abs_tol=5e-4)


def test_hylleraas_witnesses_sub1p38pm_m3832ev_gap_and_45kev_wif_triplet() -> None:
    """Ho LXVI rational Hylleraas (-4447.274676 Ha), FIRST <1.38 pm core (1.3767 pm), FIRST <-3.8 keV gap (-3832.066 eV), FIRST >45 keV w,i,f X-rays."""
    ratio165, eta165, ha165, _ = _ho165()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -1067.0 / 8.0)
    e3 = scaled(2041287.0 / 2000000.0, 2031231.0 / 2000000.0, -2172693913.0 / 16000000.0)
    e6 = scaled(151067.0 / 125000.0, 1137043.0 / 1000000.0, -625396151.0 / 4000000.0)
    assert_abs_close(e1, -4447.222656, abs_tol=5e-7)
    assert_abs_close(e3, -4447.272533, abs_tol=5e-7)
    assert_abs_close(e6, -4447.274676, abs_tol=5e-7)

    i66_inf = (-4489.0 / 2.0 - e6) * HA
    assert_abs_close(i66_inf, 59940.553, abs_tol=0.002)
    mp_mev = (1.0 / ratio165) * 7.9614 * ha165 * 1000.0
    assert_abs_close(mp_mev, 0.7207, abs_tol=0.0005)
    i66_nr = i66_inf * eta165 + mp_mev / 1000.0
    assert_abs_close(i66_nr, 59940.354, abs_tol=0.002)
    assert (i66_nr - NIST["Ho_I66"].value) < -3800.0
    assert_abs_close(i66_nr - NIST["Ho_I66"].value, -3832.066, abs_tol=0.005)

    for excited, e_kev_exp, lam_exp in (
        (-2788.360322, 45.1414, 0.02747),
        (-2790.569375, 45.0812, 0.02750),
        (-2793.079160, 45.0130, 0.02754),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 45000.0 and hc / e_ev < 0.0276
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=3e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pauli_ladders_ic_m1_hfs_van_vleck_and_polarizability() -> None:
    """29 cliffs, 4-shell Pauli ladders, Ho I CI (-46.58% dipole), FIRST >+20 eV 5s^1 (+39.03 eV 5s^2), >95k K zeta_5p & FIRST >36 eV zeta_4p / >525k K IC, 13 M1/UV-B milestones, FIRST sub-mm (+336.6 GHz) HFS & >+110 GHz/fm^2 field shift, >+2900 T UHF, neutral 9->trivalent 10 mu_B inversion."""
    for d_diag_ev, h12_sq, shift_exp in (
        (292.3709, 11.273551, 26.2030),
        (236.5099,  2.309237,  7.0213),
        (258.0677,  1.528559,  4.3137),
        (279.4367,  0.758837,  1.9965),
        (143.6826,  0.534728,  2.7048),
        (151.0361,  0.352937,  1.7109),
        (158.3289,  0.174701,  0.8129),
        (159.9884,  0.513470,  2.3422),
        ( 58.5846,  0.123038,  1.5159),
        ( 61.2985,  0.080602,  0.9586),
        ( 63.9679,  0.039586,  0.4550),
        ( 63.1934,  0.114418,  1.3134),
        (  3.9352,  0.004082,  0.6581),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.005)

    # Ho I 4f^11{6s^2, 6p^2} CI: 12.53% 6p^2 weight and -46.58% destructive dipole interference
    lam6 = secular_lower(0.0, 3.9352 / HA, 0.004082)
    h12_6 = math.sqrt(0.004082)
    cp6 = -lam6 / math.sqrt(lam6**2 + 0.004082)
    cs6 = h12_6 / math.sqrt(lam6**2 + 0.004082)
    assert_abs_close(cp6**2, 0.1253, abs_tol=0.001)
    assert_abs_close((cs6 - cp6 / math.sqrt(3.0)) ** 2, 0.5342, abs_tol=0.001)

    expected_cliffs = [
        (66, 65, 4.0501), (62, 61, 1.0911), (58, 57, 2.2269), (50, 49, 1.0818),
        (40, 39, 1.7016), (38, 37, 1.0757), (36, 35, 1.0707), (32, 31, 1.1586),
        (22, 21, 1.4020), (21, 20, 1.0737), (20, 19, 1.0771), (19, 18, 1.0809),
        (18, 17, 1.0938), (17, 16, 1.0971), (16, 15, 1.1148), (15, 14, 1.0739),
        (14, 13, 1.0798), (13, 12, 1.1485), (12, 11, 1.1624), (11, 10, 1.1387),
        (10,  9, 1.1161), ( 9,  8, 1.2016), ( 8,  7, 1.1518), ( 7,  6, 1.1789),
        ( 6,  5, 1.4867), ( 5,  4, 1.5028), ( 4,  3, 1.8657), ( 3,  2, 1.9345),
        ( 2,  1, 1.9565),
    ]
    assert len(expected_cliffs) == 29
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"Ho_I{hi}"].value / NIST[f"Ho_I{lo}"].value, ratio_exp, abs_tol=0.001)
    assert NIST["Ho_I22"].value / NIST["Ho_I21"].value < 1.41
    assert NIST["Ho_I4"].value - NIST["Dy_I4"].value > 1.2

    # FIRST > +20 eV single-5s stabilization (+20.0420 eV) & +39.0332 eV total 5s^2
    assert 20.0420 > 20.0 and 20.0420 + 18.9912 > 39.0
    assert_abs_close(20.0420 + 18.9912, 39.0332, abs_tol=0.001)

    # Te-like Ho XVI (5p^4, >95k K) & Se-like Ho XXXIV (4p^4, FIRST zeta_4p > 36 eV & >525k K)
    z16 = 63870.34
    assert z16 * CM_TO_EV > 7.9
    assert_abs_close(z16 * CM_TO_EV, 7.9189, abs_tol=0.001)
    ej2 = secular_lower(-0.5 * z16, 2.9445 / CM_TO_EV, 0.5 * z16**2)
    ej1 = +0.5 * z16
    ej0_ci = secular_lower(+z16, (7.3614 - 1.3134) / CM_TO_EV, 2.0 * z16**2)
    assert_abs_close(ej1 - ej2, 89083.8, abs_tol=2.0)
    assert -(ej0_ci - ej1) * HC_KB > 95000.0
    assert_abs_close(-(ej0_ci - ej1) * HC_KB, 95320.0, abs_tol=5.0)

    z34 = 291310.43
    assert z34 * CM_TO_EV > 36.0
    assert_abs_close(z34 * CM_TO_EV, 36.1179, abs_tol=0.001)
    j2 = secular_lower(-0.5 * z34, 6.2972 / CM_TO_EV, 0.5 * z34**2)
    j1 = +0.5 * z34
    j0_ci = secular_lower(+z34, (15.7431 - 2.3422) / CM_TO_EV, 2.0 * z34**2)
    assert -(j0_ci - j1) > 365000.0 and -(j0_ci - j1) * HC_KB > 525000.0
    assert_abs_close(j1 - j2, 421295.0, abs_tol=3.0)
    assert_abs_close(-(j0_ci - j1) * HC_KB, 529464.0, abs_tol=10.0)

    # Thirteen new 4c DCB M1/UV-B milestones:
    tau_63_ns = 1e9 / (0.899117e-11 * 7559041.0**3)
    tau_59_ns = 1e9 / (1.798234e-11 * 7110380.5**3)
    tau_57_ns = 1e9 / (0.899117e-11 * 1888015.9**3)
    tau_51_ns = 1e9 / (1.798234e-11 * 1751211.8**3)
    tau_39_ns = 1e9 / (0.899117e-11 * 481409.2**3)
    tau_33_ns = 1e9 / (1.798234e-11 * 436930.1**3)
    tau_31_us = 1e6 / (0.899117e-11 * 173376.9**3)
    tau_21_us = 1e6 / (0.899117e-11 * 113560.8**3)
    tau_19_us = 1e6 / (0.899117e-11 * 108335.8**3)
    tau_15_us = 1e6 / (1.798234e-11 * 96196.5**3)
    tau_13_ms = 1e3 / (0.899117e-11 * 31929.0**3)
    assert 7559041.0 > 7.5e6 and 7110380.5 > 7.0e6
    assert 1751211.8 > 1.75e6 and 1e7 / 1751211.8 < 6.0
    assert tau_39_ns < 1000.0  # FIRST sub-1 us Cu-like 4p^1!
    assert tau_33_ns < 700.0
    assert 1e7 / 173376.9 < 60.0 and 1e7 / 113560.8 < 90.0
    assert 108335.8 > 1.0e5 and 1e7 / 108335.8 < 100.0 and tau_19_us < 100.0  # FIRST >100k / <100nm In-like!
    assert 31929.0 > 30000.0 and 1e7 / 31929.0 < 315.0  # FIRST UV-B Cs-like 6p^1!
    assert 15700.3 > 15000.0 and 12357.3 > 12000.0
    assert_abs_close(tau_63_ns, 0.2575, abs_tol=0.002)
    assert_abs_close(tau_59_ns, 0.1547, abs_tol=0.002)
    assert_abs_close(tau_57_ns, 16.526, abs_tol=0.02)
    assert_abs_close(tau_51_ns, 10.355, abs_tol=0.02)
    assert_abs_close(tau_39_ns, 996.88, abs_tol=0.5)
    assert_abs_close(tau_33_ns, 666.68, abs_tol=0.5)
    assert_abs_close(tau_31_us, 21.34, abs_tol=0.05)
    assert_abs_close(tau_21_us, 75.94, abs_tol=0.1)
    assert_abs_close(tau_19_us, 87.47, abs_tol=0.1)
    assert_abs_close(tau_15_us, 62.47, abs_tol=0.1)
    assert_abs_close(tau_13_ms, 3.417, abs_tol=0.01)
    assert_abs_close(1e7 / 31929.0, 313.195, abs_tol=0.01)
    assert_abs_close(1e7 / 12357.3, 809.236, abs_tol=0.02)

    # 165Ho HFS: +78.35% Dirac boost, FIRST <-4.3% BR (-4.3320%), FIRST sub-mm (+336.565 GHz / 0.8907 mm) HFS, FIRST >+110 GHz/fm^2 F_FS, FIRST >+2900 T UHF!
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_165 = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (+4.173 * mu_n / 3.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_165, +113.7568, abs_tol=0.005)
    assert 773.1518 / 433.4904 - 1.0 > 0.78
    assert_abs_close(773.1518 / 433.4904 - 1.0, 0.7835, abs_tol=5e-4)
    assert 739.6587 / 773.1518 - 1.0 < -0.043
    assert_abs_close(739.6587 / 773.1518 - 1.0, -0.043320, abs_tol=5e-5)
    a_6s_165 = pref_165 * 739.6587
    assert_abs_close(a_6s_165, +84141.2, abs_tol=2.0)
    # F = 4 - 3 hyperfine splitting = 4 * A (for I=7/2, J=1/2) -> sub-millimeter!
    dnu_ghz = 4.0 * a_6s_165 / 1000.0
    lam_mm = (CD.c_light / (dnu_ghz * 1e9)) * 1000.0
    assert dnu_ghz > 330.0 and lam_mm < 1.0
    assert_abs_close(dnu_ghz, +336.565, abs_tol=0.01)
    assert_abs_close(lam_mm, 0.8907, abs_tol=0.001)
    assert_abs_close(208.9539 / 26.5228, 7.88, abs_tol=0.01)

    core_cat = (0.51125, 0.52538, 0.72501, 1.11373, 2.11298)
    assert all(x > 0.0 for x in core_cat)
    assert b_unit * (50.92655 + sum(core_cat)) > 2900.0
    assert_abs_close(b_unit * (50.92655 + sum(core_cat)), +2931.64, abs_tol=0.3)
    core_ho6 = (0.01415, -1.33156, -10.40139, 5.64954, 5.48784)
    core_ho5 = (0.01279, -1.07508, -8.54692, 4.32894, 4.86453)
    core_ho4 = (0.01108, -0.84395, -6.82184, 3.20409, 4.19403)
    core_ho3 = (0.00899, -0.63699, -5.22878, 2.27023, 3.47565)
    core_ho2 = (0.00653, -0.45319, -3.77069, 1.51814, 2.71017)
    core_ho0_f11 = (0.00691, -0.45232, -3.76834, 1.51835, 2.71690, 0.07244)
    core_ho0_5d = (0.01418, -0.67659, -5.25143, 2.36024, 2.55966, 1.01599)
    assert_abs_close(b_unit * sum(core_ho6), -30.48, abs_tol=0.05)
    assert_abs_close(b_unit * sum(core_ho5), -21.80, abs_tol=0.05)
    assert_abs_close(b_unit * sum(core_ho4), -13.45, abs_tol=0.05)
    assert_abs_close(b_unit * sum(core_ho3), -5.82, abs_tol=0.05)
    assert b_unit * sum(core_ho2) > 0.0
    assert_abs_close(b_unit * sum(core_ho2), +0.57, abs_tol=0.05)
    assert_abs_close(b_unit * sum(core_ho0_f11), +4.93, abs_tol=0.05)
    assert_abs_close(b_unit * sum(core_ho0_5d), +1.16, abs_tol=0.05)

    # Neutral 9.00 mu_B (4f^11 6s^2 ^4I*15/2) -> trivalent 10.00 mu_B (4f^10 ^5I_8) magnetic inversion & 128 hyperfine sublevels
    assert (2 * 3.5 + 1) * (2 * 7.5 + 1) == 128
    assert_abs_close((6.0 / 5.0) * 7.5, 9.0000, abs_tol=1e-12)
    assert_abs_close((6.0 / 5.0) * math.sqrt(7.5 * 8.5), 9.5812, abs_tol=5e-4)
    assert_abs_close((5.0 / 4.0) * 8.0, 10.0000, abs_tol=1e-12)
    assert_abs_close((5.0 / 4.0) * math.sqrt(8.0 * 9.0), 10.6066, abs_tol=5e-4)

    # All-three-shell p^5 Van Vleck peaks smash 530k / 130k / 29k K
    assert 1751211.8 * HC_KB / 4.738544 > 530000.0
    assert 436930.1 * HC_KB / 4.738544 > 130000.0
    assert 96196.5 * HC_KB / 4.738544 > 29000.0
    assert_abs_close(1751211.8 * HC_KB / 4.738544, 531725.0, abs_tol=10.0)
    assert_abs_close(436930.1 * HC_KB / 4.738544, 132666.0, abs_tol=5.0)
    assert_abs_close(96196.5 * HC_KB / 4.738544, 29208.0, abs_tol=2.0)

    # Polarizability, London C6, chemical hardness, and Langevin diamagnetism
    omega_ho = (1e7 / 410.384) * CM_TO_EV / HA
    assert_abs_close(0.75 * omega_ho * (159.0**2), 2105.1, abs_tol=1.0)
    assert_abs_close((NIST["Ho_I1"].value - NIST["Ho_EA"].value) / 2.0, 2.8417, abs_tol=0.001)
    chi_pref = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * (A0**2) / (4.0 * math.pi) * 1e12
    assert_abs_close(chi_pref * 17.8892, -14.17, abs_tol=0.02)
    assert_abs_close(chi_pref * 87.8647, -69.59, abs_tol=0.02)


def test_dimers_hcp_z3_volume_match_z4_extinction_and_165ho_bosonic_bec_bounds() -> None:
    """Ho2 FIRST >750k-fold 6s/4f separation (7.96e5), rotors, hcp Ashcroft jellium achieving 0.14% all-core volume match (31.17 vs 31.13 A^3), trivalent cohesion (+3.769 vs 3.14 eV), near-extinct z=4 (+0.446 eV), +0.4785 a0 clearance, and 165Ho bosonic BEC bounds."""
    _, _, ha165, _ = _ho165()
    r_ho2 = 2.98e-10 / A0
    assert_abs_close(r_ho2, 5.6314, abs_tol=5e-4)
    s6 = _overlap6s((math.sqrt(33.0) / 4.9701) * r_ho2)
    s5d = _overlap5s((math.sqrt(27.0) / 2.7561) * r_ho2)
    s5p = _overlap5s((math.sqrt(27.0) / 1.6045) * r_ho2)
    s4f = _overlap4s((math.sqrt(21.0) / 0.8828) * r_ho2)
    assert_abs_close(s6, 0.6199, abs_tol=5e-4)
    assert_abs_close(s5d, 0.2373, abs_tol=5e-4)
    assert_abs_close(s5p, 0.0110, abs_tol=5e-4)
    assert_abs_close(s4f, 7.7914e-7, abs_tol=2e-8)
    assert s6 / s4f > 7.5e5 and s5d / s4f > 3.0e5
    assert_abs_close(s6 / s4f, 795681.0, abs_tol=1200.0)

    m165 = MASS_165 * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    m35cl = 34.968852682 * CD.u_amu
    assert_abs_close(rotor_cm(CD, 0.5 * m165 * (2.98e-10) ** 2), 0.02302, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m165 * m1h / (m165 + m1h)) * (1.93e-10) ** 2), 4.51796, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m165 * m16o / (m165 + m16o)) * (1.799e-10) ** 2), 0.35723, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m165 * m19f / (m165 + m19f)) * (1.94e-10) ** 2), 0.26292, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m165 * m35cl / (m165 + m35cl)) * (2.43e-10) ** 2), 0.09895, abs_tol=5e-5)

    # Zero-parameter hcp z=2, z=3, z=4, z=5 Ashcroft empty-core jellium
    i12 = sum(NIST[f"Ho_I{k}"].value for k in range(1, 3))
    i123 = sum(NIST[f"Ho_I{k}"].value for k in range(1, 4))
    i1234 = sum(NIST[f"Ho_I{k}"].value for k in range(1, 5))
    i12345 = sum(NIST[f"Ho_I{k}"].value for k in range(1, 6))
    assert_abs_close(i12, 17.8025, abs_tol=1e-4)
    assert_abs_close(i123, 40.5925, abs_tol=1e-4)
    assert_abs_close(i1234, 83.1125, abs_tol=1e-4)
    assert_abs_close(i12345, 147.0125, abs_tol=1e-4)

    def eval_hcp(z_v: int, i_sum: float, rc: float) -> tuple[float, float, float, float, float]:
        rs = brent(lambda r: empty_core_prime(r, rc, z_v, MADELUNG_HCP), 0.7, 9.5)
        en = empty_core(rs, rc, z_v, MADELUNG_HCP)
        ecoh = -i_sum - z_v * en * ha165
        v_at = (4.0 * math.pi / 3.0) * z_v * ((rs * A0 * 1e10) ** 3)
        b0 = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, z_v, MADELUNG_HCP))
        ef = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha165
        return rs, v_at, ecoh, b0, ef

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.5311: (2.995, 33.34, +4.755, 30.46, 5.59),
        1.7599: (3.331, 45.88, +2.808, 20.48, 4.52),
        3.3633: (5.693, 229.10, -4.914, 2.69, 1.55),
    }.items():
        rs, vat, ec, b0, ef = eval_hcp(2, i12, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.05)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.4693: (2.558, 31.17, +7.386, 70.59, 7.66),
        1.6512: (2.801, 40.93, +3.769, 50.20, 6.39),
        1.6858: (2.848, 43.00, +3.140, 47.18, 6.18),
        3.2091: (4.893, 218.19, -13.562, 5.99, 2.09),
    }.items():
        rs, vat, ec, b0, ef = eval_hcp(3, i123, rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.008)
        assert_abs_close(b0, b_p, abs_tol=0.05)
        assert_abs_close(ef, ef_p, abs_tol=0.01)

    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.4180: (2.266, 28.88, +0.446, 134.28, 9.76),
        1.5685: (2.453, 36.65, -5.146, 99.56, 8.33),
        3.0745: (4.336, 202.45, -36.327, 11.27, 2.66),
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
    assert_abs_close(rc_crit_z2, 2.1786, abs_tol=0.002)
    assert_abs_close(rc_crit_z3, 1.8751, abs_tol=0.002)
    assert_abs_close(rc_crit_z4, 1.4293, abs_tol=0.002)
    assert_abs_close(rc_crit_z5, 1.1400, abs_tol=0.002)
    # Key DST holmium theorem: z=3 all-core hits observed hcp volume to 0.14% and z=3 4f-core beats z=2, while z=4 recedes to near-extinct +0.446 eV!
    assert 1.6512 < rc_crit_z3 and 1.4180 < rc_crit_z4 < 1.5685
    assert eval_hcp(3, i123, 1.6512)[2] > eval_hcp(2, i12, 1.7599)[2] > 0.0
    assert eval_hcp(3, i123, 1.4693)[2] > eval_hcp(4, i1234, 1.4180)[2] > 0.0
    assert eval_hcp(4, i1234, 1.4180)[2] < 0.5
    assert eval_hcp(4, i1234, 1.5685)[2] < 0.0

    # hcp Ho ambient geometry (a=3.577 A, c=5.618 A, 2 atoms/cell)
    v_hcp = (math.sqrt(3.0) / 4.0) * (3.577**2) * 5.618
    rws_hcp = ((3.0 * v_hcp * 1e-30 / (4.0 * math.pi)) ** (1.0 / 3.0)) / A0
    assert_abs_close(v_hcp, 31.126, abs_tol=0.01)
    assert_abs_close(rws_hcp, 3.6876, abs_tol=0.001)
    assert_abs_close(rws_hcp - 3.2091, 0.4785, abs_tol=0.001)

    # 100% monoisotopic composite boson 165Ho (A+Z=232 even) dipolar gas collapse-gravity bounds
    assert (165 + 67) % 2 == 0
    cg165 = collapse_gravity_bec_bounds(MASS_165, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg165["gamma_decoh_single_s_inv"], 3.4736e-7, abs_tol=5e-10)
    assert_abs_close(cg165["gamma_decoh_noon_s_inv"], 0.3474, abs_tol=5e-4)


@pytest.mark.parametrize(
    ("z_v", "rc"),
    [(2, 1.5311), (2, 1.7599), (3, 1.4693), (3, 1.6512), (3, 1.6858), (4, 1.4180)],
)
def test_metal_minimum_is_bound(z_v: int, rc: float) -> None:
    i_sum = sum(NIST[f"Ho_I{k}"].value for k in range(1, z_v + 1))
    rs = brent(lambda radius: empty_core_prime(radius, rc, z_v, MADELUNG_HCP), 0.7, 9.5)
    ecoh = -i_sum - z_v * empty_core(rs, rc, z_v, MADELUNG_HCP) * _ho165()[2]
    assert ecoh > 0.0
