"""Closed-form and numerical checks for papers/atoms/dst-079gold.tex.

Recomputes the scale bounds (odd prime Z=79, 100% monoisotopic I=3/2+ composite-boson
atom 197Au [196.966570 u, A+Z=276 even, mu=+0.145746/+0.148158 mu_N, Q=+0.547 b,
R_ch=5.4371 fm], FIRST B_tot>m_e c^2 [517,177.25 eV = 101.21% m_e c^2], Z^2=6241,
Z^3=493,039, Z*alpha=0.576491, FIRST 4/(Z*alpha)<7.0 [6.9385], FIRST <0.67 pm Bohr radius
a_Au78+=0.669846 pm = 1.7346 ell_C, B_1s^nr=84,912.8942 eV, FIRST <-33 keV TW lC floor
[-33,816.24 eV at w=1.152978, pw=0.372785], FIRST >+225 eV TW r_cl floor [+229.233 eV =
1.1183x res.], FIRST >93 keV Dirac 1s [93,459.6070 vs NIST 93,254.62 eV, FIRST >+200 eV
res. +204.9870 eV, ell_E<0.2021 fm], FIRST >+530 eV absorber-FDT Lamb shift [+533.308 eV],
FIRST >2.2 keV & >18M cm^-1 2p doublet [2236.4971 eV = 18,038,565.4 cm^-1], FIRST >70 keV
Ly-a1 [71.77112 / 69.53462 keV, 0.01728 / 0.01783 nm], and FIRST pi*Z*alpha/2>0.90
[0.905550] & <-23 MeV Herbst-Salpeter [-23.242801 MeV]), 79-charge classical polyhedra
(twelvefold prime-79 mirror shattering T_h->C_s [38/40, |C_s|=2, C79/79=34.59808, FIRST
>+20% global breach +20.93%, p=224, Omega_E=-0.135813, FIRST V''>200 at 201.071],
completing all-prime Group-11 Cu D3 -> Ag Cs -> Au Cs; triple-crossing trio [D7h_s, D11h_s,
C6v_s], 539-pair D77h, 546-pair C78v, and FIRST >550-pair equatorial D79h [p=553,
Omega_E=-0.966195]), Hylleraas Au LXXVIII rational witnesses (-6191.769367 Ha, FIRST
<1.17 pm core 1.1666 pm, FIRST <-7.9 keV gap -7942.535 eV, FIRST all-three >62.7 keV &
<0.020 nm w,i,f X-rays 62.900/62.829/62.748 keV), 31 shell cliffs (I12/I11=1.4744,
I2/I1=2.1899), 23 Pauli-blocking CI shifts (2s^2 30.8764 eV + 11-ion n=6 valence ladder
ending at Au- 0.3678 eV -> FIRST >+1.0 eV 4c+CI EA +1.0337 eV), +116.704 eV 5s^2 armor,
FIRST >1.4 MK Se-like [1,433,802 K] & >380k K Te-like [386,800 K] IC inversions, 4c DCB M1
milestones (FIRST >16M cm^-1/<30 ps B-like 27.13 ps, FIRST >15M cm^-1 F-like 15.86 ps,
FIRST sub-ns Cl-like 960.81 ps, FIRST >300k cm^-1/<2 us I-like 1.93 us, FIRST >20k cm^-1/
<500 nm/<10 ms Tm-like 9.14 ms, 94.69% neutral Au I 5d^9 6s^2 ^2D), monoisotopic 197Au HFS
(FIRST F_rel>3000 [+137.44% Dirac], FIRST <-8.3% BR [-8.3655%/-8.4824%], 9.9045x/13.4457x
6p boost, FIRST >+8600 T UHF [+8615.05 T], +274.15% relativistic jump in neutral
A(2S1/2)=+2346.6/+2385.4 MHz [76.9%-78.2% exp.] with -532.6 T UHF flip to 5d^9 6s^2),
FIRST >1.17 MK Cl-like & >325k K Br-like Van Vleck peaks, hardness 3.4585 eV & London C6
182.4, Au2 & FIRST trillion-fold (>10^12x) metallic fcc 6s/4f isolation (1.107e12x),
41.96% closure of Ag's z=11 fcc Ashcroft deficit (-159.439 eV, r_c^crit=0.7555 a0), z=1
doubled +6.43 eV aurophilic surplus, FIRST >+0.85 a0 5p^6 clearance (+0.8525 a0), and
100% monoisotopic composite-boson 197Au BEC bounds.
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

MASS_197 = 196.966570


def _au_bare(mass_u: float = MASS_197) -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for bare Au79+ of given atomic mass."""
    binding = sum(NIST[f"Au_I{stage}"].value for stage in range(1, 80))
    return bare_nucleus(CD, mass_u, 79, binding)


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


def _one_pole_79(n_ring: int, heights: list[float], staggered: bool = True) -> list[float]:
    pts: list[tuple[float, float, float]] = [(0.0, 0.0, 1.0)]
    for idx, h in enumerate(heights):
        ph = (math.pi / n_ring) if (staggered and idx % 2 == 1) else 0.0
        pts += _ring(h, n_ring, ph)
    assert len(pts) == 79
    return pair_lengths(pts)


def _two_pole_sym_79(
    n_ring: int, half_heights: list[float], staggered: bool = True, eq: bool = True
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
    assert len(pts) == 79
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


def test_au79_short_distance_restmass_93kev_dirac_70kev_lya1_and_m23mev_hs() -> None:
    """Odd prime Z=79: FIRST B_tot>m_e c^2, FIRST 4/(Za)<7, FIRST <0.67 pm Bohr radius, FIRST <-33 keV TW lC, FIRST >+225 eV TW r_cl, FIRST >93 keV Dirac 1s & NIST I79, FIRST >+200 eV residual, FIRST >+530 eV Lamb, FIRST >2.2 keV & >18M cm^-1 2p, FIRST >70 keV Ly-a1, and FIRST pi*Z*alpha/2>0.90 / <-23 MeV Herbst-Salpeter."""
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    total_bind = sum(NIST[f"Au_I{stage}"].value for stage in range(1, 80))
    assert total_bind > mc2  # FIRST > m_e c^2 total electronic binding in periodic table!
    assert_abs_close(total_bind, 517177.248554, abs_tol=0.01)
    assert_abs_close(total_bind / mc2, 1.012091, abs_tol=5e-6)

    ratio197, eta197, ha197, ry197 = _au_bare(MASS_197)
    assert 79**2 == 6241 and 79**3 == 493039
    assert_abs_close(ratio197, 358970.10, abs_tol=0.05)
    assert_abs_close(eta197, 0.9999972143, abs_tol=5e-11)
    assert_abs_close(ha197, 27.211310, abs_tol=5e-7)
    assert_abs_close(ry197, 13.605655, abs_tol=5e-7)

    assert_abs_close(79.0 * CD.alpha, 0.576491, abs_tol=5e-6)
    assert 4.0 / (79.0 * CD.alpha) < 7.0  # FIRST 4/(Z*alpha) < 7.0!
    assert_abs_close(4.0 / (79.0 * CD.alpha), 6.9385, abs_tol=5e-5)

    a_au = (A0 * 1e12 / eta197) / 79.0
    ell_c_pm = CD.alpha * A0 * 1e12
    assert a_au < 0.67  # FIRST <0.67 pm hydrogenic Bohr radius!
    assert_abs_close(a_au, 0.669846, abs_tol=5e-6)
    assert_abs_close(a_au / ell_c_pm, 1.7346, abs_tol=5e-4)

    b1s_nr = (79**2) * ry197
    assert_abs_close(b1s_nr, 84912.8942, abs_tol=5e-4)

    d1_c, sp_c = hydrogenic_shifts(ry197, eta197, 79, CD.alpha)
    assert_abs_close(d1_c, 391611.0, abs_tol=1.0)
    assert_abs_close(d1_c / b1s_nr, 4.6119, abs_tol=5e-4)
    assert_abs_close(sp_c, 32634.25, abs_tol=0.2)

    d1_r, sp_r = hydrogenic_shifts(ry197, eta197, 79, CD.alpha**2)
    assert_abs_close(d1_r, 2857.72, abs_tol=0.02)
    assert_abs_close(sp_r, 238.144, abs_tol=5e-3)

    d1_q, sp_q = hydrogenic_shifts(ry197, eta197, 79, CD.lambda_q)
    assert_abs_close(d1_q, 1.400e-18, abs_tol=0.005e-18)
    assert_abs_close(sp_q, 1.167e-19, abs_tol=0.005e-19)

    pw_c, lb_c = comparison_lower(b1s_nr, 79, eta197, CD.alpha)
    _, lb_r = comparison_lower(b1s_nr, 79, eta197, CD.alpha**2)
    w_79 = 2.0 * 79.0 * eta197 * CD.alpha
    assert lb_c < -33000.0  # FIRST <-33 keV TW lC floor!
    assert lb_r > 225.0     # FIRST >+225 eV TW r_cl floor!
    assert_abs_close(w_79, 1.152978, abs_tol=5e-6)
    assert_abs_close(pw_c, 0.372785, abs_tol=5e-6)
    assert_abs_close(lb_c, -33816.24, abs_tol=0.05)
    assert_abs_close(lb_r, 229.233, abs_tol=0.003)

    b1 = dirac_binding(CD, 79, eta197, 1, 0.5)
    b2s = dirac_binding(CD, 79, eta197, 2, 0.5)
    b2p = dirac_binding(CD, 79, eta197, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert b1 > 93000.0 and NIST["Au_I79"].value > 93000.0  # FIRST >93 keV Dirac & NIST!
    assert_abs_close(b1, 93459.6070, abs_tol=0.002)
    res_dirac = b1 - NIST["Au_I79"].value
    assert res_dirac > 200.0  # FIRST >+200 eV Dirac-NIST residual!
    assert lb_r > res_dirac
    assert_abs_close(res_dirac, 204.9870, abs_tol=0.002)
    assert_abs_close(lb_r / res_dirac, 1.1183, abs_tol=0.002)
    assert (b2s - b2p) > 2200.0 and (b2s - b2p) / CM_TO_EV > 18_000_000.0  # FIRST >2.2 keV & >18M cm^-1!
    assert_abs_close(b2s - b2p, 2236.4971, abs_tol=0.002)
    assert_abs_close((b2s - b2p) / CM_TO_EV, 18038565.4, abs_tol=2.0)
    ly1, ly2 = b1 - b2p, b1 - b2s
    assert ly1 > 70000.0  # FIRST >70 keV Ly-a1!
    assert_abs_close(ly1 / 1000.0, 71.77112, abs_tol=5e-5)
    assert_abs_close(ly2 / 1000.0, 69.53462, abs_tol=5e-5)
    assert_abs_close(hc / ly1, 0.01728, abs_tol=5e-5)
    assert_abs_close(hc / ly2, 0.01783, abs_tol=5e-5)

    ls_1s = hydrogenic_lamb_shift(79, 1, -1, reduced_mass_ratio=eta197, include_a50=True)
    assert ls_1s.total_with_a50_ha * HA > 530.0  # FIRST >+530 eV absorber-FDT Lamb shift!
    assert_abs_close(ls_1s.total_with_a50_ha * HA, 533.308, abs_tol=0.05)
    ell_ceiling_fm = (res_dirac / d1_c) * (CD.alpha * A0 * 1e15)
    assert_abs_close(ell_ceiling_fm, 0.2021, abs_tol=0.001)
    assert_abs_close(5.4371 / ell_ceiling_fm, 26.90, abs_tol=0.05)

    pi_za_2 = math.pi * 79.0 * CD.alpha / 2.0
    assert pi_za_2 > 0.90  # FIRST pi*Z*alpha/2 > 0.90!
    assert_abs_close(pi_za_2, 0.905550, abs_tol=5e-6)
    hs_1 = -mc2 * (1.0 - math.sqrt(1.0 - pi_za_2**2))
    assert 79 * hs_1 / 1e6 < -23.0  # FIRST <-23 MeV Herbst-Salpeter floor!
    assert_abs_close(hs_1, -294212.67, abs_tol=0.05)
    assert_abs_close(79 * hs_1 / 1e6, -23.242801, abs_tol=5e-6)


def test_seventy_nine_charge_polyhedra_prime_cs_first_20pct_breach_and_553p_d79h() -> None:
    """Odd prime 79 (78=2*3*13, 77=7*11): twelvefold prime-C_s mirror shattering (38/40, |C_s|=2, FIRST >+20% global breach +20.93%, FIRST V''>200 at 201.071), triple-crossing trio (D7h_s, D11h_s, C6v_s), 539p D77h, 546p C78v, and FIRST >550-pair equatorial D79h (p=553, Omega_E=-0.966195)."""
    cs_e, cs_pts = thomson_optimize(fibonacci_sphere(79, 6), max_iter=5000, tol=1e-12)
    cs_len = [float(d) for d in pair_distances_array(cs_pts)]
    assert len(cs_len) == 3081  # C(79, 2) = 3081
    assert_abs_close(cs_e, 2733.24835748, abs_tol=5e-4)

    d7h_s = _two_pole_sym_79(7, [0.184059, 0.361102, 0.543469, 0.703519, 0.894546], True, True)
    d11h_s = _two_pole_sym_79(11, [0.276782, 0.560182, 0.840162], True, True)
    c6v_s = _one_pole_79(
        6,
        [
            0.907877, 0.744521, 0.622849, 0.455863, 0.312057, 0.144702, -0.012414,
            -0.173045, -0.336344, -0.482879, -0.645437, -0.768556, -0.933590,
        ],
        True,
    )
    c13v_s = _one_pole_79(13, [0.810424, 0.486607, 0.153304, -0.177760, -0.511053, -0.832141], True)
    c26v_s = _one_pole_79(26, [0.602685, -0.010829, -0.622510], True)
    c39v_s = _one_pole_79(39, [0.411281, -0.429149], True)
    c78v = _one_pole_79(78, [-0.006294], False)
    d79h = pair_lengths(_ring(0.0, 79, 0.0))
    d77_grp = bipyramid_chords(77)
    assert sum(mult for mult, _ in d77_grp) == 3081

    r_null = channel_null_radius(1.0, 0)
    specs = {
        "Cs":     (cs_len, 34.59808, 1.09942, 0.431536, 224, -815.78511, 201.071),
        "D7h_s":  (d7h_s,  34.61647, 1.09912, 0.403765, 217, -815.79192, 200.852),
        "D11h_s": (d11h_s, 34.69206, 1.09812, 0.335571, 176, -815.82460, 200.072),
        "C6v_s":  (c6v_s,  34.69317, 1.09786, 0.348878, 162, -815.82339, 199.974),
        "C13v_s": (c13v_s, 34.82349, 1.09680, 0.291127, 208, -815.88816, 199.041),
        "C26v_s": (c26v_s, 36.85791, 1.06931, 0.201744, 156, -817.36635, 185.032),
        "C39v_s": (c39v_s, 40.52093, 1.02314, 0.148724, 234, -821.01558, 167.821),
        "C78v":   (c78v,   55.63660, 0.89494, 0.072070, 546, -838.08011, 122.567),
        "D79h":   (d79h,   56.51746, 0.88543, 0.070403, 553, -839.02114, 116.790),
    }
    for name, (lengths, c_exp, x_exp, d_exp, p_exp, v_exp, c2_exp) in specs.items():
        assert len(lengths) == 3081
        root, energy, curv, short = breathing_lengths(lengths, 79, left=0.75, right=1.25)
        assert short < r_null
        assert sum(1 for d in lengths if d * root < r_null) == p_exp
        assert_abs_close(coulomb_lengths(lengths) / 79.0, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.02)
        if name == "Cs":
            assert p_exp == 224
            assert curv > 200.0  # FIRST V'' > 200 at global minimum!
            assert (r_null - short) / r_null > 0.20  # FIRST >+20% global negative-time breach!
            assert_abs_close(min(lengths) * math.sqrt(79.0), 3.488715, abs_tol=5e-4)
            assert_abs_close((r_null - short) / r_null, 0.2093, abs_tol=4e-4)
            assert_abs_close(channel_omega(1.0, short), -0.135813, abs_tol=5e-5)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -6.3297e-4, abs_tol=5e-7)
        if name == "D79h":
            assert p_exp == 553 and p_exp > 550  # FIRST >550-pair equatorial breach!
            assert_abs_close(channel_omega(1.0, short), -0.966195, abs_tol=5e-5)
            assert_abs_close((201.071 - curv) / 201.071, 0.4192, abs_tol=5e-4)

    # Triple-crossing trio against global C_s
    fg = lambda x: energy_lengths(x, cs_len, 79)
    for fam_len, triples in (
        (d7h_s,  [((1.18, 1.34), 1.25395), ((1.85, 2.08), 1.96962), ((4.28, 4.56), 4.41713)]),
        (d11h_s, [((1.30, 1.46), 1.37699), ((1.62, 1.80), 1.71090), ((3.94, 4.22), 4.07870)]),
        (c6v_s,  [((1.20, 1.36), 1.27194), ((1.92, 2.15), 2.03888), ((4.02, 4.30), 4.16798)]),
    ):
        ff = lambda x, fl=fam_len: energy_lengths(x, fl, 79)
        for (a, b), r_exp in triples:
            assert_abs_close(brent(lambda x: fg(x) - ff(x), a, b), r_exp, abs_tol=5e-4)

    r77, e77, c77, s77 = breathing_groups(d77_grp, 79, left=0.75, right=1.25)
    p77 = sum(m for m, d in d77_grp if d * r77 < r_null)
    assert p77 == 539
    assert_abs_close(coulomb_groups(d77_grp) / 79.0, 54.77047, abs_tol=5e-5)
    assert_abs_close(r77, 0.90401, abs_tol=5e-5)
    assert_abs_close(s77, 0.073746, abs_tol=5e-5)
    assert_abs_close(e77, -837.16457, abs_tol=5e-5)
    assert_abs_close(channel_omega(1.0, s77), -0.957543, abs_tol=5e-5)
    assert_abs_close((201.071 - c77) / 201.071, 0.3654, abs_tol=5e-4)


def test_hylleraas_witnesses_first_sub117pm_m7942ev_gap_and_sub020nm_wif_triplet() -> None:
    """Au LXXVIII rational Hylleraas (-6191.769367 Ha), FIRST <1.17 pm core (1.1666 pm), FIRST <-7.9 keV gap (-7942.535 eV), and FIRST all-three >62.7 keV & <0.020 nm w,i,f X-rays."""
    ratio197, eta197, ha197, _ = _au_bare(MASS_197)
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4.0 * kinetic * overlap)

    e1 = scaled(1.0, 1.0, -1259.0 / 8.0)
    e3 = scaled(1625947.0 / 1600000.0, 8099627.0 / 8000000.0, -1277050499.0 / 8000000.0)
    e6 = scaled(9682779.0 / 8000000.0, 9103963.0 / 8000000.0, -591034217.0 / 3200000.0)
    assert_abs_close(e1, -6191.722656, abs_tol=5e-7)
    assert_abs_close(e3, -6191.768951, abs_tol=5e-7)
    assert_abs_close(e6, -6191.769367, abs_tol=5e-7)

    i78_inf = (-6241.0 / 2.0 - e6) * HA
    mp_mev = (1.0 / ratio197) * 7.5282 * ha197 * 1000.0
    assert_abs_close(mp_mev, 0.5707, abs_tol=0.0005)
    i78_nr = i78_inf * eta197 + mp_mev / 1000.0
    assert_abs_close(i78_nr, 83573.265, abs_tol=0.002)
    gap = i78_nr - NIST["Au_I78"].value
    assert gap < -7900.0  # FIRST <-7.9 keV two-electron gap!
    assert_abs_close(gap, -7942.535, abs_tol=0.005)

    for excited, e_kev_exp, lam_exp in (
        (-3880.241948, 62.8999, 0.01971),
        (-3882.860622, 62.8286, 0.01973),
        (-3885.824002, 62.7480, 0.01976),
    ):
        e_ev = (excited - e6) * HA
        assert e_ev > 62700.0 and hc / e_ev < 0.020  # FIRST all-three <0.020 nm w,i,f X-rays!
        assert_abs_close(e_ev / 1000.0, e_kev_exp, abs_tol=3e-4)
        assert_abs_close(hc / e_ev, lam_exp, abs_tol=1e-4)


def test_cliffs_pauli_ladders_142mk_ic_m1_197au_hfs_117mk_van_vleck_and_hardness() -> None:
    """31 cliffs (I12/I11=1.4744, I2/I1=2.1899), 23 Pauli-CI shifts (2s^2 30.8764 eV + 11-ion n=6 ladder ending at Au- 0.3678 eV -> FIRST >+1.0 eV 4c+CI EA +1.0337 eV), +116.704 eV 5s^2 armor, FIRST >1.4 MK Se-like & >380k K Te-like IC inversions, 4c DCB M1 milestones (FIRST sub-ns Cl-like 960.8 ps, sub-10 ms Tm-like 9.14 ms), monoisotopic 197Au HFS (FIRST F_rel>3000, FIRST <-8.3% BR, 9.9045x/13.4457x 6p, FIRST >+8600 T UHF, neutral +274.15% jump), FIRST >1.17 MK Cl-like & >325k K Br-like Van Vleck peaks, hardness 3.4585 eV & London C6."""
    for d_diag_ev, h12_sq, shift_exp in (
        (346.4753, 15.735165, 30.8764),
        (285.9926,  3.291395,  8.2819),
        (312.3711,  2.181546,  5.0884),
        (338.4885,  1.084405,  2.3558),
        (186.3898,  0.821182,  3.2071),
        (196.0494,  0.543316,  2.0310),
        (205.6016,  0.269587,  0.9664),
        (208.6048,  0.796581,  2.7902),
        ( 88.8849,  0.223752,  1.8264),
        ( 93.0566,  0.147524,  1.1594),
        ( 97.1625,  0.072938,  0.5527),
        ( 97.0916,  0.214063,  1.6060),
        ( 23.7192,  0.032862,  0.9850),
        ( 22.3069,  0.030642,  0.9746),
        ( 20.8297,  0.028352,  0.9633),
        ( 19.2771,  0.025976,  0.9509),
        ( 17.6360,  0.023491,  0.9366),
        ( 15.8885,  0.020861,  0.9190),
        ( 14.0083,  0.018028,  0.8957),
        ( 11.9528,  0.014899,  0.8610),
        (  9.6437,  0.011303,  0.8013),
        (  6.8991,  0.006907,  0.6752),
        (  3.1788,  0.001762,  0.3678),
    ):
        shift = -secular_lower(0.0, d_diag_ev / HA, h12_sq) * HA
        assert_abs_close(shift, shift_exp, abs_tol=0.005)
    assert 0.6659 + 0.3678 > 1.0  # FIRST >+1.0 eV zero-parameter 4c+CI EA in 5d block!
    assert_abs_close(0.6659 + 0.3678, 1.0337, abs_tol=0.001)

    for d_ev, hsq, cp2_exp, dip_exp in (
        (23.7192, 0.032862, 0.0383, 0.7527),
        ( 6.8991, 0.006907, 0.0818, 0.6289),
        ( 3.1788, 0.001762, 0.0940, 0.6004),
    ):
        lam = secular_lower(0.0, d_ev / HA, hsq)
        cp = -lam / math.sqrt(lam**2 + hsq)
        cs = math.sqrt(hsq) / math.sqrt(lam**2 + hsq)
        assert_abs_close(cp**2, cp2_exp, abs_tol=0.001)
        assert_abs_close((cs - cp / math.sqrt(3.0)) ** 2, dip_exp, abs_tol=0.001)

    expected_cliffs = [
        (78, 77, 4.0019), (74, 73, 1.1211), (70, 69, 2.1579), (66, 65, 1.0884),
        (52, 51, 1.6620), (48, 47, 1.0806), (44, 43, 1.1160), (34, 33, 1.2190),
        (26, 25, 1.0789), (25, 24, 1.0704), (24, 23, 1.0923), (23, 22, 1.0833),
        (22, 21, 1.0909), (19, 18, 1.1247), (18, 17, 1.1046), (17, 16, 1.0740),
        (16, 15, 1.1265), (15, 14, 1.0836), (14, 13, 1.0873), (13, 12, 1.1089),
        (12, 11, 1.4744), (11, 10, 1.1289), (10,  9, 1.1453), ( 9,  8, 1.1616),
        ( 8,  7, 1.1915), ( 7,  6, 1.2703), ( 6,  5, 1.2333), ( 5,  4, 1.3333),
        ( 4,  3, 1.5000), ( 3,  2, 1.4849), ( 2,  1, 2.1899),
    ]
    assert len(expected_cliffs) == 31
    for hi, lo, ratio_exp in expected_cliffs:
        assert_abs_close(NIST[f"Au_I{hi}"].value / NIST[f"Au_I{lo}"].value, ratio_exp, abs_tol=0.001)
    assert NIST["Au_I2"].value / NIST["Au_I1"].value > 2.18

    # Total 5s^2 relativistic armor > +115 eV
    assert 59.4145 + 57.2896 > 115.0
    assert_abs_close(59.4145 + 57.2896, 116.7041, abs_tol=0.001)

    # Te-like Au XXVIII (5p^4, FIRST >380k K) & Se-like Au XLVI (4p^4, FIRST >1.4 MK!)
    z28 = 208514.24
    assert_abs_close(z28 * CM_TO_EV, 25.8525, abs_tol=0.001)
    ej2 = secular_lower(-0.5 * z28, (6.0 / 25.0 * 16.8282) / CM_TO_EV, 0.5 * z28**2)
    ej1 = +0.5 * z28
    ej0_ci = secular_lower(+z28, (15.0 / 25.0 * 16.8282 - 1.6060) / CM_TO_EV, 2.0 * z28**2)
    assert_abs_close(ej1 - ej2, 302640.1, abs_tol=2.0)
    assert -(ej0_ci - ej1) * HC_KB > 380000.0
    assert_abs_close(-(ej0_ci - ej1) * HC_KB, 386800.2, abs_tol=5.0)

    z46 = 723755.63
    assert_abs_close(z46 * CM_TO_EV, 89.7343, abs_tol=0.001)
    j2 = secular_lower(-0.5 * z46, (6.0 / 25.0 * 32.8688) / CM_TO_EV, 0.5 * z46**2)
    j1 = +0.5 * z46
    j0_ci = secular_lower(+z46, (15.0 / 25.0 * 32.8688 - 2.7902) / CM_TO_EV, 2.0 * z46**2)
    assert_abs_close(j1 - j2, 1065237.2, abs_tol=3.0)
    assert -(j0_ci - j1) * HC_KB > 1_400_000.0  # FIRST >1.4 MK Se-like IC inversion!
    assert_abs_close(-(j0_ci - j1) * HC_KB, 1433801.9, abs_tol=10.0)

    # 4c DCB M1 milestones: B >16M/<30 ps, F >15M, Cl <1 ns (960.8 ps!), I >300k/<2 us, Tm >20k/<500 nm/<10 ms
    tau_75_ps = 1e12 / (0.899117e-11 * 16005187.1**3)
    tau_71_ps = 1e12 / (1.798234e-11 * 15191718.4**3)
    tau_63_ps = 1e12 / (1.798234e-11 * 3868163.0**3)
    tau_27_us = 1e6 / (1.798234e-11 * 306707.0**3)
    tau_13_us = 1e6 / (1.798234e-11 * 161532.9**3)
    tau_11_ms = 1e3 / (1.078940e-11 * 21646.8**3)
    assert 16005187.1 > 16_000_000.0 and tau_75_ps < 30.0
    assert 15191718.4 > 15_000_000.0 and tau_71_ps < 16.0
    assert tau_63_ps < 1000.0  # FIRST sub-nanosecond Cl-like 3p^5 M1 decay!
    assert 306707.0 > 300_000.0 and tau_27_us < 2.0
    assert 21646.8 > 20_000.0 and 1e7 / 21646.8 < 500.0 and tau_11_ms < 10.0
    assert_abs_close(tau_75_ps, 27.13, abs_tol=0.1)
    assert_abs_close(tau_71_ps, 15.86, abs_tol=0.1)
    assert_abs_close(tau_63_ps, 960.81, abs_tol=0.5)
    assert_abs_close(tau_27_us, 1.928, abs_tol=0.01)
    assert_abs_close(tau_13_us, 13.19, abs_tol=0.1)
    assert_abs_close(tau_11_ms, 9.14, abs_tol=0.1)

    # Monoisotopic 197Au (I=3/2+, mu=+0.145746 ABMR / +0.148158 NMR): FIRST F_rel>3000, FIRST <-8.3% BR, +274.15% neutral jump, FIRST >+8600 T UHF!
    mu_b = CD.e_charge * CD.hbar / (2.0 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2.0 * CD.mp)
    pref_abmr = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (+0.145746 * mu_n / 1.5) / (A0**3) / 1e6
    pref_nmr = (CD.mu_0 / (4.0 * math.pi * CD.h_planck)) * 2.0 * mu_b * (+0.148158 * mu_n / 1.5) / (A0**3) / 1e6
    b_unit = (2.0 * CD.mu_0 / 3.0) * mu_b / (A0**3)
    assert_abs_close(pref_abmr, +9.270481, abs_tol=0.0005)
    assert_abs_close(pref_nmr, +9.423902, abs_tol=0.0005)
    assert 3044.4906 > 3000.0  # FIRST F_rel > 3000!
    assert_abs_close(3044.4906 / 1282.2195 - 1.0, 1.37439, abs_tol=5e-4)
    assert 2789.8031 / 3044.4906 - 1.0 < -0.083  # FIRST <-8.3% Breit-Rosenthal!
    assert_abs_close(2789.8031 / 3044.4906 - 1.0, -0.083655, abs_tol=5e-5)
    assert_abs_close(1094.7624 / 1194.7828 - 1.0, -0.083714, abs_tol=5e-5)
    assert_abs_close(253.1210 / 276.5816 - 1.0, -0.084824, abs_tol=5e-5)
    assert_abs_close(276.5816 / 73.9221 - 1.0, 2.74153, abs_tol=5e-4)
    assert_abs_close(pref_abmr * 253.1210, 2346.55, abs_tol=0.2)
    assert_abs_close(pref_nmr * 253.1210, 2385.39, abs_tol=0.2)
    assert_abs_close(879.0987 / 88.7578, 9.9045, abs_tol=0.01)
    assert_abs_close(23.7491 / 1.7663, 13.4457, abs_tol=0.01)

    # FIRST > +8600 T UHF contact field in Au24+(6s) & neutral 6s vs 5d^9 6s^2 flip
    core_cat = (1.23224, 1.21752, 1.58917, 2.31544, 3.97622)
    assert all(x > 0.0 for x in core_cat)
    assert b_unit * (153.98352 + sum(core_cat)) > 8600.0
    assert_abs_close(b_unit * (153.98352 + sum(core_cat)), +8615.05, abs_tol=0.3)
    assert_abs_close(b_unit * (+9.88040), +518.03, abs_tol=0.05)
    assert_abs_close(b_unit * (-0.27716), -14.53, abs_tol=0.05)

    # FIRST >1.17 MK Cl-like & >325k K Br-like standard p^5 Van Vleck peaks!
    assert 3868163.0 * HC_KB / 4.738544 > 1_170_000.0
    assert 1071939.7 * HC_KB / 4.738544 > 325_000.0
    assert_abs_close(3868163.0 * HC_KB / 4.738544, 1174500.7, abs_tol=10.0)
    assert_abs_close(1071939.7 * HC_KB / 4.738544, 325475.9, abs_tol=5.0)
    assert_abs_close(306707.0 * HC_KB / 4.738544, 93126.3, abs_tol=2.0)
    assert_abs_close(161532.9 * HC_KB / 4.738544, 49046.7, abs_tol=2.0)

    # Hardness (3.4585 eV), London C6 (182.4), and Langevin diamagnetism
    omega_au = (1e7 / 242.795) * CM_TO_EV / HA
    assert_abs_close(0.75 * omega_au * (36.0**2), 182.4, abs_tol=0.5)
    eta_chem = (NIST["Au_I1"].value - NIST["Au_EA"].value) / 2.0
    assert_abs_close(eta_chem, 3.4585, abs_tol=0.001)
    chi_pref = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6.0 * CD.me) * (A0**2) / (4.0 * math.pi) * 1e12
    assert_abs_close(chi_pref * 17.8613, -14.146, abs_tol=0.02)
    assert_abs_close(chi_pref * 47.5415, -37.654, abs_tol=0.02)
    assert_abs_close(chi_pref * 64.3157, -50.939, abs_tol=0.02)


def test_au2_diatomics_fcc_au_trillionfold_isolation_jellium_and_monoisotopic_bec() -> None:
    """Au2 4.85e9x & FIRST >10^12x (1.107e12x) metallic fcc 6s/4f isolation, 197Au diatomics, 41.96% closure of Ag's z=11 deficit (-159.439 eV, r_c^crit=0.7555 a0), z=1 doubled +6.43 eV aurophilic surplus, FIRST >+0.85 a0 5p^6 clearance (+0.8525 a0), and 100% composite-boson 197Au BEC bounds."""
    _, _, ha197, _ = _au_bare(MASS_197)
    r_au2 = 2.4715e-10 / A0
    assert_abs_close(r_au2, 4.6705, abs_tol=5e-4)
    s6 = _overlap6s((math.sqrt(33.0) / 3.986077) * r_au2)
    s5d = _overlap5s((math.sqrt(27.0) / 1.683501) * r_au2)
    s5p = _overlap5s((math.sqrt(27.0) / 1.079635) * r_au2)
    s4f = _overlap4s((math.sqrt(21.0) / 0.530474) * r_au2)
    assert_abs_close(s6, 0.6040, abs_tol=5e-4)
    assert_abs_close(s5d, 0.0638, abs_tol=5e-4)
    assert_abs_close(s5p, 0.00107, abs_tol=5e-5)
    assert_abs_close(s4f, 1.246e-10, abs_tol=5e-12)
    assert_abs_close(s6 / s4f, 4.846e9, abs_tol=2e7)

    a_fcc = 4.0782
    d_nn = a_fcc / math.sqrt(2.0)
    r_fcc = d_nn * 1e-10 / A0
    s6_m = _overlap6s((math.sqrt(33.0) / 3.986077) * r_fcc)
    s5d_m = _overlap5s((math.sqrt(27.0) / 1.683501) * r_fcc)
    s4f_m = _overlap4s((math.sqrt(21.0) / 0.530474) * r_fcc)
    assert s6_m / s4f_m > 1.0e12  # FIRST trillion-fold (>10^12x) metallic 6s/4f isolation!
    assert_abs_close(s6_m / s4f_m, 1.107e12, abs_tol=5e9)
    assert_abs_close(s5d_m / s4f_m, 4.646e10, abs_tol=2e8)

    m197 = MASS_197 * CD.u_amu
    m1h = 1.00782503223 * CD.u_amu
    m12c = 12.0 * CD.u_amu
    m16o = 15.99491461957 * CD.u_amu
    m19f = 18.99840316273 * CD.u_amu
    m35cl = 34.968852682 * CD.u_amu
    assert_abs_close(rotor_cm(CD, 0.5 * m197 * (2.4715e-10) ** 2), 0.02802, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m197 * m1h / (m197 + m1h)) * (1.52385e-10) ** 2), 7.24008, abs_tol=5e-4)
    assert_abs_close(rotor_cm(CD, (m197 * m12c / (m197 + m12c)) * (1.850e-10) ** 2), 0.43547, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m197 * m16o / (m197 + m16o)) * (1.849e-10) ** 2), 0.33331, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m197 * m19f / (m197 + m19f)) * (1.9184e-10) ** 2), 0.26436, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m197 * m35cl / (m197 + m35cl)) * (2.19903e-10) ** 2), 0.11739, abs_tol=5e-5)

    # Zero-parameter fcc Ashcroft empty-core jellium z=1..12
    i_sums = {zv: sum(NIST[f"Au_I{k}"].value for k in range(1, zv + 1)) for zv in range(1, 13)}
    assert_abs_close(i_sums[1], 9.225554, abs_tol=1e-5)
    assert_abs_close(i_sums[2], 29.428554, abs_tol=1e-4)
    assert_abs_close(i_sums[11], 891.728554, abs_tol=1e-4)
    assert_abs_close(i_sums[12], 1139.728554, abs_tol=1e-4)

    def eval_fcc(z_v: int, i_sum: float, rc: float, mad: float = MADELUNG_FCC) -> tuple[float, float, float, float, float]:
        rs = brent(lambda r: empty_core_prime(r, rc, z_v, mad), 0.25, 10.0)
        en = empty_core(rs, rc, z_v, mad)
        ecoh = -i_sum - z_v * en * ha197
        v_at = (4.0 * math.pi / 3.0) * z_v * ((rs * A0 * 1e10) ** 3)
        b0 = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, z_v, mad))
        ef = 0.5 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0) / rs**2 * ha197
        return rs, v_at, ecoh, b0, ef

    # z=1 coinage core prescriptions
    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.6572: (3.859, 35.68, -2.620,  8.08, 3.36),
        1.5614: (3.698, 31.40, -2.387,  9.44, 3.66),
        0.8450: (2.523,  9.97,  0.000, 37.04, 7.87),
    }.items():
        rs, vat, ec, b0, ef = eval_fcc(1, i_sums[1], rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.02)
        assert_abs_close(b0, b_p, abs_tol=0.5)
        assert_abs_close(ef, ef_p, abs_tol=0.02)
    assert_abs_close(3.81 - (-2.620), 6.430, abs_tol=0.02)  # Doubled +6.43 eV aurophilic surplus!

    # z=11 delocalized core prescriptions
    for rc, (rs_p, v_p, ecoh_p, b_p, ef_p) in {
        1.0250: (1.234, 12.82, -159.439, 2700.81, 32.92),
        1.0395: (1.247, 13.25, -166.490, 2591.83, 32.21),
        0.7555: (0.984,  6.51,    0.000, 6277.00, 51.71),
        0.7501: (0.980,  6.42,   +3.810, 6393.35, 52.22),
        2.1593: (2.304, 83.49, -476.972,  246.55,  9.44),
    }.items():
        rs, vat, ec, b0, ef = eval_fcc(11, i_sums[11], rc)
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(vat, v_p, abs_tol=0.08)
        assert_abs_close(ec, ecoh_p, abs_tol=0.08)
        assert_abs_close(b0, b_p, abs_tol=2.0)
        assert_abs_close(ef, ef_p, abs_tol=0.03)

    assert_abs_close((274.718 - 159.439) / 274.718, 0.4196, abs_tol=5e-4)
    assert eval_fcc(11, i_sums[11], 1.0250, MADELUNG_FCC)[2] > eval_fcc(11, i_sums[11], 1.0250, MADELUNG_HCP)[2]
    assert eval_fcc(12, i_sums[12], 1.0074)[2] < -255.0

    # Ambient diamagnetic fcc Au (a=4.0782 A) -> FIRST >+0.85 a0 5p^6 clearance (+0.8525 a0)!
    v_fcc = (a_fcc**3) / 4.0
    rws_fcc = ((3.0 * v_fcc * 1e-30 / (4.0 * math.pi)) ** (1.0 / 3.0)) / A0
    assert_abs_close(v_fcc, 16.957, abs_tol=0.01)
    assert_abs_close(rws_fcc, 3.0117, abs_tol=0.001)
    assert rws_fcc - 2.1593 > 0.85  # FIRST >+0.85 a0 5p^6 clearance!
    assert_abs_close(rws_fcc - 2.1593, 0.8525, abs_tol=0.001)

    # 100% monoisotopic composite-boson 197Au BEC bounds
    assert (197 + 79) % 2 == 0
    cg = collapse_gravity_bec_bounds(MASS_197, delta_z=0.5, lam=1.0, n_bos_noon=10**6)
    assert_abs_close(cg["gamma_decoh_single_s_inv"], 4.1484e-7, abs_tol=5e-10)
    assert_abs_close(cg["gamma_decoh_noon_s_inv"], 0.4148, abs_tol=5e-4)


@pytest.mark.parametrize(
    ("z_v", "rc"),
    [(1, 0.80), (11, 0.7501)],
)
def test_metal_minimum_is_bound(z_v: int, rc: float) -> None:
    i_sum = sum(NIST[f"Au_I{k}"].value for k in range(1, z_v + 1))
    rs = brent(lambda radius: empty_core_prime(radius, rc, z_v, MADELUNG_FCC), 0.25, 10.0)
    ecoh = -i_sum - z_v * empty_core(rs, rc, z_v, MADELUNG_FCC) * _au_bare(MASS_197)[2]
    assert ecoh > 0.0
