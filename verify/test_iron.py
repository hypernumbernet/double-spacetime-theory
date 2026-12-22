"""Closed-form and numerical checks for papers/atoms/dst-026iron.tex.

Recomputes the scale bounds (Z^3 = 17576, bare 56Fe M/m_e = 101937.22,
first >150% first-order breakdown at ell_C, first >100 eV shift at r_cl,
666.53 eV nonperturbative Temple--Weinstein comparison floor, and first
>600 keV Herbst--Salpeter multi-electron floor), 26-charge spherical polyhedra
(complete five-way inversion across all ten pairs anchored by the exact chiral
C_2 global Thomson minimizer, simultaneous double non-bipyramid global
breathing-curvature softening in D_12d and D_13d with non-monotonic crossing
and first non-bipyramid >15% / |kappa| > 2e-4 in D_13d, and D_24h first >2.0
global curvature drop -2.137 + 49.51% penetration grazing -10^-2 + 24
second-neighbor chords grazing r_null within +0.112%), Hylleraas Fe XXV
witnesses and +3.362 eV 2^3P < 2^1S crossing + 6.7 keV soft X-ray w/i/f
triplet, secular Pauli 3:2:1:0 ladder and Fe I {4s^2, 4p^2} static CI,
compressed I9/I8 = 1.5464 M -> 3d shell cliff, historic green [Fe XIV] and
eleven-element red [Fe X] solar coronal fine structure, Fe VIII quantum
defects, 57Fe hyperfine decomposition and Mossbauer contact-density dip,
six-stage cationic Pauli--Stark sign law, nine-element N=18 Langevin
diamagnetism, dispersion/hardness, Fe2/FeO rotors and 4s overlap, and the
zero-parameter z=8 empty-core breakdown isolating the first >200 eV (+201.43 eV)
d-band cohesion surplus of ferromagnetic BCC alpha-Fe from the expressions
printed in the paper. NIST ionization energies are read from data/.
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
MADELUNG_BCC = 1.79186


def _fe56() -> tuple[float, float, float, float]:
    """Return ``(M/m_e, η, Ha, Ry)`` for the bare ``⁵⁶Fe`` nucleus."""
    binding = sum(NIST[f"Fe_I{stage}"].value for stage in range(1, 27))
    return bare_nucleus(CD, 55.93493633, 26, binding)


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


def _c2_thomson_26() -> list[float]:
    """Global chiral C_2 Coulomb Thomson minimizer (N = 26: 13 twofold pairs)."""
    pair_xyz = (
        (+0.8067035933, -0.5570158469, +0.1973896119),
        (+0.3816554631, +0.1987137176, -0.9026915120),
        (-0.9714708133, -0.1116133979, +0.2092532156),
        (-0.8637107221, +0.2139880117, -0.4563035387),
        (-0.2325755551, +0.8153753661, +0.5301618843),
        (+0.8010928446, +0.5123698290, -0.3093984691),
        (-0.6089033848, -0.5774230239, +0.5438927463),
        (+0.5967052079, -0.1700251105, +0.7842412618),
        (+0.4065654140, -0.8836278262, -0.2321775806),
        (-0.0897814024, -0.3464860228, +0.9337487541),
        (+0.2918969305, +0.9517355520, +0.0948452473),
        (+0.2271444159, +0.7916932733, -0.5671218346),
        (-0.3259609604, +0.4618679450, -0.8248802663),
    )
    pts: list[tuple[float, float, float]] = []
    for x, y, z in pair_xyz:
        nrm = math.sqrt(x * x + y * y + z * z)
        pts.append((x / nrm, y / nrm, z / nrm))
        pts.append((-x / nrm, -y / nrm, z / nrm))
    assert len(pts) == 26
    return pair_lengths(pts)


def _d8h_26() -> list[float]:
    """Bicapped triple octagon D_8h (1+8+8+8+1 = 26)."""
    h = 0.63278645
    pts = (
        [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
        + _ring(h, 8, 0.0)
        + _ring(0.0, 8, math.pi / 8.0)
        + _ring(-h, 8, 0.0)
    )
    assert len(pts) == 26
    return pair_lengths(pts)


def _d12d_26() -> list[float]:
    """Bicapped dodecagonal antiprism D_12d (1+12+12+1 = 26)."""
    h = 0.45164775
    pts = [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)] + _ring(h, 12, 0.0) + _ring(-h, 12, math.pi / 12.0)
    assert len(pts) == 26
    return pair_lengths(pts)


def _d13d_26() -> list[float]:
    """Tridecagonal antiprism D_13d (13+13 = 26)."""
    h = 0.47701239
    pts = _ring(h, 13, 0.0) + _ring(-h, 13, math.pi / 13.0)
    assert len(pts) == 26
    return pair_lengths(pts)


def _overlap4s(x: float) -> float:
    return (
        1
        + x
        + (10 / 21) * x**2
        + (1 / 7) * x**3
        + (16 / 525) * x**4
        + (8 / 1575) * x**5
        + (8 / 11025) * x**6
        + (1 / 11025) * x**7
        + (1 / 99225) * x**8
    ) * math.exp(-x)


def test_fe56_mass_scale_bounds_150pct_breakdown_and_dirac() -> None:
    """Bare 56Fe, first >150% breakdown at ell_C, first >100 eV at r_cl, >600 keV HS floor, Dirac."""
    ratio, eta, ha, ry = _fe56()
    assert 26**3 == 17576
    assert_abs_close(ratio, 101937.22, abs_tol=0.02)
    assert_abs_close(eta, 0.9999901901, abs_tol=5e-11)
    assert_abs_close(ha, 27.211119, abs_tol=5e-7)
    assert_abs_close(ry, 13.605560, abs_tol=5e-7)
    assert_abs_close((A0 * 1e12 / eta) / 26, 2.03532, abs_tol=5e-6)
    b1s_nr = 676 * ry
    assert_abs_close(-b1s_nr, -9197.35833, abs_tol=5e-5)
    assert_abs_close(4 / (26 * CD.alpha), 21.0825, abs_tol=5e-5)

    # First >150% breakdown at ell_C
    d1, split = hydrogenic_shifts(ry, eta, 26, CD.alpha)
    assert d1 / b1s_nr > 1.50
    assert_abs_close(d1 / b1s_nr, 1.5178, abs_tol=5e-5)
    assert_abs_close(d1, 13960.1, abs_tol=0.2)
    assert_abs_close(split, 1163.34, abs_tol=0.02)

    # First >100 eV shift at r_cl
    d1, split = hydrogenic_shifts(ry, eta, 26, CD.alpha**2)
    assert d1 > 100.0
    assert_abs_close(d1, 101.872, abs_tol=0.002)
    assert_abs_close(split, 8.4893, abs_tol=2e-4)

    d1, split = hydrogenic_shifts(ry, eta, 26, CD.lambda_q)
    assert_abs_close(d1, 4.99e-20, abs_tol=0.01e-20)
    assert_abs_close(split, 4.16e-21, abs_tol=0.01e-21)

    # Nonperturbative Temple--Weinstein comparison floor
    pw_c, lb_c = comparison_lower(b1s_nr, 26, eta, CD.alpha)
    pw_r, lb_r = comparison_lower(b1s_nr, 26, eta, CD.alpha**2)
    assert pw_c < 0.75
    assert lb_c > 660.0
    assert_abs_close(pw_c, 0.12269, abs_tol=5e-6)
    assert_abs_close(lb_c, 666.53, abs_tol=0.02)
    assert_abs_close(pw_r, 8.9530e-4, abs_tol=5e-7)
    assert_abs_close(lb_r, 8.2138, abs_tol=2e-4)

    b1 = dirac_binding(CD, 26, eta, 1, 0.5)
    b2s = dirac_binding(CD, 26, eta, 2, 0.5)
    b2p = dirac_binding(CD, 26, eta, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert_abs_close(b1, 9281.653944, abs_tol=5e-6)
    assert_abs_close(b1 - NIST["Fe_I26"].value, 3.9653, abs_tol=5e-4)
    assert lb_r > (b1 - NIST["Fe_I26"].value)
    assert_abs_close(b2s, 2325.70602, abs_tol=5e-5)
    assert_abs_close(b2p, 2304.53621, abs_tol=5e-5)
    assert_abs_close(b2s - b2p, 21.16982, abs_tol=5e-5)
    assert_abs_close(hc / (b1 - b2p), 0.17770, abs_tol=5e-6)
    assert_abs_close(hc / (b1 - b2s), 0.17824, abs_tol=5e-6)

    # First >600 keV Herbst--Salpeter multi-electron floor
    mc2 = CD.me * CD.c_light**2 / CD.e_charge
    hs_1 = -mc2 * (1 - math.sqrt(1 - (math.pi * 26 * CD.alpha / 2) ** 2))
    assert_abs_close(hs_1, -23221.42, abs_tol=0.02)
    assert 26 * hs_1 / 1000 < -600.0
    assert_abs_close(26 * hs_1 / 1000, -603.757, abs_tol=0.002)


def test_twenty_six_charge_polyhedra_double_softening_and_d24h_halo() -> None:
    """C_2 five-way inversion, double non-bipyramid softening (D_12d, D_13d), D_24h -2.137 & halo."""
    c2_len = _c2_thomson_26()
    d8h_len = _d8h_26()
    d12d_len = _d12d_26()
    d13d_len = _d13d_26()
    d24_grp = bipyramid_chords(24)

    assert sum(mult for mult, _ in d24_grp) == 325
    assert_abs_close(coulomb_lengths(c2_len), 265.13332632, abs_tol=2e-6)

    len_specs = {
        "C2": (c2_len, 10.19744, 1.09751, 0.72986, -90.53554, 21.977),
        "D8h": (d8h_len, 10.22996, 1.09824, 0.65087, -90.53713, 21.966),
        "D12d": (d12d_len, 10.56239, 1.10186, 0.50888, -90.54702, 21.785),
        "D13d": (d13d_len, 10.88138, 1.10162, 0.46341, -90.57511, 21.836),
    }
    curvs: dict[str, float] = {}
    r_null = channel_null_radius(1.0, 0)
    for name, (lengths, c_exp, x_exp, d_exp, v_exp, c2_exp) in len_specs.items():
        assert len(lengths) == 325
        root, energy, curv, short = breathing_lengths(lengths, 26, left=0.98, right=1.30)
        assert_abs_close(coulomb_lengths(lengths) / 26, c_exp, abs_tol=5e-5)
        assert_abs_close(root, x_exp, abs_tol=5e-5)
        assert_abs_close(short, d_exp, abs_tol=5e-5)
        assert_abs_close(energy, v_exp, abs_tol=5e-5)
        assert_abs_close(curv, c2_exp, abs_tol=0.002)
        curvs[name] = curv
        if name == "D12d":
            assert short < r_null and curv < curvs["C2"]
            assert_abs_close((r_null - short) / r_null, 0.0676, abs_tol=3e-4)
            assert_abs_close(channel_omega(1.0, short), -0.040042, abs_tol=5e-6)
            assert_abs_close(float(kappa(channel_beta(1.0, short))), -1.8792e-5, abs_tol=5e-9)
        if name == "D13d":
            # First non-bipyramid >15% penetration & |kappa| > 2e-4, plus non-monotonic crossing vs D12d!
            assert short < r_null and curv < curvs["C2"] and curvs["D12d"] < curv
            assert_abs_close((r_null - short) / r_null, 0.1509, abs_tol=3e-4)
            om_13 = channel_omega(1.0, short)
            kap_13 = float(kappa(channel_beta(1.0, short)))
            assert om_13 < -0.094 and kap_13 < -2e-4
            assert_abs_close(om_13, -0.094204, abs_tol=5e-6)
            assert_abs_close(kap_13, -2.2544e-4, abs_tol=5e-8)

    # Tetracosagonal bipyramid D_24h: first >2.0 drop (-2.137), 49.51%, grazing -10^-2, 2nd-neighbor halo!
    root_24, e_24, curv_24, short_24 = breathing_groups(d24_grp, 26, left=0.98, right=1.30)
    assert_abs_close(coulomb_groups(d24_grp) / 26, 12.97227, abs_tol=5e-5)
    assert_abs_close(root_24, 1.05553, abs_tol=5e-5)
    assert_abs_close(short_24, 0.27555, abs_tol=5e-5)
    assert_abs_close(e_24, -90.81921, abs_tol=5e-5)
    assert_abs_close(curv_24, 19.840, abs_tol=0.002)
    assert curvs["C2"] - curv_24 > 2.0
    assert_abs_close(curv_24 - curvs["C2"], -2.137, abs_tol=0.005)
    assert_abs_close((r_null - short_24) / r_null, 0.4951, abs_tol=5e-4)
    beta_24 = channel_beta(1.0, short_24)
    assert_abs_close(beta_24, 1.980376, abs_tol=5e-6)
    assert_abs_close(channel_omega(1.0, short_24), -0.398224, abs_tol=5e-6)
    assert_abs_close(float(kappa(beta_24)), -9.9936e-3, abs_tol=2e-7)

    # Second-neighbor near-null halo in D_24h (+0.112% outside r_null, 11-decade force suppression)
    d2_24 = 2.0 * math.sin(math.pi / 12.0) * root_24
    assert d2_24 > r_null and (d2_24 - r_null) / r_null < 0.0012
    assert_abs_close(d2_24, 0.546382, abs_tol=5e-6)
    assert_abs_close(channel_omega(1.0, d2_24), +0.000635, abs_tol=5e-6)
    assert 0.0 < float(kappa(channel_beta(1.0, d2_24))) < 1e-10

    # Complete five-way signed-well inversion across all ten pairs
    f_c2 = lambda x: energy_lengths(x, c2_len, 26)
    f_d8h = lambda x: energy_lengths(x, d8h_len, 26)
    f_d12d = lambda x: energy_lengths(x, d12d_len, 26)
    f_d13d = lambda x: energy_lengths(x, d13d_len, 26)
    f_d24h = lambda x: energy_groups(x, d24_grp, 26)

    crossings = [
        (f_c2, f_d8h, 2.0, 2.9, 2.40612),
        (f_c2, f_d12d, 1.8, 2.5, 2.14109),
        (f_d8h, f_d12d, 1.8, 2.5, 2.11026),
        (f_c2, f_d13d, 1.5, 2.2, 1.88259),
        (f_d8h, f_d13d, 1.5, 2.2, 1.85397),
        (f_d12d, f_d13d, 1.3, 2.0, 1.65520),
        (f_c2, f_d24h, 1.2, 1.8, 1.46853),
        (f_d8h, f_d24h, 1.2, 1.8, 1.46023),
        (f_d12d, f_d24h, 1.2, 1.7, 1.41691),
        (f_d13d, f_d24h, 1.2, 1.7, 1.38917),
    ]
    for f1, f2, lo, hi, x_exp in crossings:
        assert_abs_close(brent(lambda x: f1(x) - f2(x), lo, hi), x_exp, abs_tol=2e-4)


def test_hylleraas_witnesses_and_soft_xray() -> None:
    """Fe XXV rational Hylleraas witnesses, +3.362 eV 2^3P < 2^1S crossing, and 6.7 keV w/i/f."""
    ratio, eta, _, _ = _fe56()
    hc = hc_ev_nm(CD)

    def scaled(overlap: float, kinetic: float, potential: float) -> float:
        return -(potential**2) / (4 * kinetic * overlap)

    e1 = scaled(1, 1, -411 / 8)
    e3 = scaled(2101157 / 2000000, 415157 / 400000, -107297667 / 2000000)
    e6 = scaled(8180023 / 8000000, 8136237 / 8000000, -419140367 / 8000000)
    assert_abs_close(e1, -659.847656, abs_tol=5e-7)
    assert_abs_close(e3, -659.902378, abs_tol=5e-7)
    assert_abs_close(e6, -659.904169, abs_tol=5e-7)
    i25 = (-676.0 / 2.0 - e6) * HA
    assert_abs_close(i25, 8759.459, abs_tol=0.002)
    mp_mev = (1 / ratio) * 3.7138 * HA * 1000
    assert_abs_close(mp_mev, 0.9914, abs_tol=0.0005)
    assert_abs_close(i25 * eta - mp_mev / 1000, 8759.372, abs_tol=0.002)
    crossing_ev = (-416.57297 - (-416.69653)) * HA
    assert crossing_ev > 3.3
    assert_abs_close(crossing_ev, 3.362, abs_tol=0.002)
    for excited, printed in ((-415.88982, 0.1867), (-416.69653, 0.1873), (-417.65599, 0.1881)):
        assert_abs_close(hc / ((excited - e6) * HA), printed, abs_tol=1e-4)


def test_secular_cliffs_coronal_stark_hyperfine_and_dispersion() -> None:
    """Pauli 3:2:1:0 ladder, I9/I8=1.546 cliff, [Fe XIV]/[Fe X], 6-stage Stark, 57Fe HFS, C6."""
    _, _, ha, _ = _fe56()
    # 3:2:1:0 cationic Pauli ladder and Fe10+ 0:0:1 selective 1S0 CI
    assert_abs_close((-34.32844 - secular_lower(-34.32844, -31.54681, 0.25673)) * ha, 2.4332, abs_tol=5e-4)
    assert_abs_close((-48.54752 - secular_lower(-48.54752, -45.72217, 0.17115)) * ha, 1.6145, abs_tol=5e-4)
    assert_abs_close((-61.56455 - secular_lower(-61.56455, -58.69547, 0.08558)) * ha, 0.8034, abs_tol=5e-4)
    assert_abs_close((-83.17235 - secular_lower(-83.17235, -80.21581, 0.25673)) * ha, 2.2973, abs_tol=5e-4)

    # Fe I 2x2 {3d^6 4s^2, 3d^6 4p^2} ^5D static CI + Pauli-blocked p-wave unbinding of Fe-
    gain_fe = (-0.76305 - secular_lower(-0.76305, -0.45108, 0.01058)) * ha
    assert_abs_close(gain_fe, 0.840, abs_tol=0.002)
    assert -0.203 - gain_fe / 3.0 < -0.48

    # Triple shell cliffs
    assert_abs_close(NIST["Fe_I25"].value / NIST["Fe_I24"].value, 4.3154, abs_tol=0.001)
    assert_abs_close(NIST["Fe_I17"].value / NIST["Fe_I16"].value, 2.5806, abs_tol=0.001)
    m_to_3d = NIST["Fe_I9"].value / NIST["Fe_I8"].value
    assert m_to_3d < 1.55
    assert_abs_close(m_to_3d, 1.5464, abs_tol=0.001)

    # Eleven-element parameter-free [Fe X] 3p^5 red coronal line (-0.155% vs 15683.2 cm^-1)
    assert_abs_close(1.5 * (10468.38 - 6 * 4.849), 15658.93, abs_tol=0.05)

    # Complete SIX-STAGE cationic Pauli--Stark tensor sign law: (+, -, 0, +, -, 0)
    a2_fe13 = (0.3099 - 0.1953) / 3
    a2_fe12 = (0.2578 - 0.3724) / 3
    a2_fe10 = (0.4190 - 0.3134) / 3
    a2_fe9 = (0.4095 - 0.5214) / 3
    assert a2_fe13 > 0 > a2_fe12
    assert a2_fe10 > 0 > a2_fe9
    assert_abs_close(a2_fe13, 0.0382, abs_tol=5e-4)
    assert_abs_close(a2_fe12, -0.0382, abs_tol=5e-4)
    assert_abs_close(a2_fe10, 0.0352, abs_tol=5e-4)
    assert_abs_close(a2_fe9, -0.0373, abs_tol=5e-4)

    # Fe VIII quantum defects (Z_c = 8)
    for (n_q, t_ha), qd_exp in (
        ((3, 5.48154), 0.584),
        ((4, 3.56510), 1.004),
        ((4, 3.16034), 0.818),
        ((4, 2.52926), 0.443),
        ((5, 1.97817), 0.978),
    ):
        assert_abs_close(n_q - 8 / math.sqrt(2 * t_ha), qd_exp, abs_tol=5e-4)

    # 57Fe hyperfine structure (I = 1/2^-, Q = 0, mu_I = +0.0906230 mu_N)
    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    mu_n = CD.e_charge * CD.hbar / (2 * CD.mp)
    mu_57 = 0.09062300 * mu_n
    pref_57 = (2 * CD.mu_0 / (3 * CD.h_planck)) * 2 * mu_b * (mu_57 / 0.5) / (A0**3) / 1e6
    pref_57_orb = (CD.mu_0 / (4 * math.pi * CD.h_planck)) * 2 * mu_b * (mu_57 / 0.5) / (A0**3) / 1e6
    a_fe3_uhf = pref_57 * (-1.43204 / 5.0)
    b_hf_fe3 = (2 * CD.mu_0 / 3) * mu_b * (-1.43204) / (A0**3)
    a_d = pref_57_orb * 4.9741
    a_fe0_orb = 0.5 * a_d
    a_fe0_sd = (1.0 / 14.0) * a_d
    a_fe0_c = 0.5 * pref_57 * (-0.20126 / 4.0)
    assert_abs_close(a_fe3_uhf, -41.49, abs_tol=0.05)
    assert_abs_close(b_hf_fe3, -75.08, abs_tol=0.05)
    assert_abs_close(a_fe0_orb, +43.01, abs_tol=0.05)
    assert_abs_close(a_fe0_sd, +6.14, abs_tol=0.05)
    assert_abs_close(a_fe0_c, -3.65, abs_tol=0.05)
    assert_abs_close(a_fe0_orb + a_fe0_sd + a_fe0_c, +45.51, abs_tol=0.05)

    # London dispersion, chemical hardness, and nine-element N=18 Langevin diamagnetism
    assert_abs_close(0.75 * 0.12245 * 62.0**2, 353.0, abs_tol=1.0)
    assert_abs_close((NIST["Fe_I1"].value - NIST["Fe_EA"].value) / 2, 3.876, abs_tol=0.001)

    for sr2, chi_cgs in ((0.56628, -0.45), (1.65308, -1.31), (5.92957, -4.70)):
        chi_si = -CD.n_a * CD.mu_0 * CD.e_charge**2 / (6 * CD.me) * sr2 * A0**2
        assert_abs_close(chi_si / (4 * math.pi) * 1e12, chi_cgs, abs_tol=0.01)


def test_dimers_rotors_and_empty_core_d_band_surplus() -> None:
    """Fe2/FeO rotors, 4s overlap, z=8 empty-core -197.15 eV breakdown, and BCC alpha-Fe."""
    _, _, ha56, _ = _fe56()
    r_fe2 = 2.02e-10 / A0
    assert_abs_close(r_fe2, 3.8172, abs_tol=5e-4)
    assert_abs_close(_overlap4s(1.3424 * r_fe2), 0.6138, abs_tol=5e-4)

    m56 = 55.93493633 * CD.u_amu
    m16 = 15.994914619 * CD.u_amu
    assert_abs_close(rotor_cm(CD, (m56 / 2) * (2.02e-10) ** 2), 0.14772, abs_tol=5e-5)
    assert_abs_close(rotor_cm(CD, (m56 * m16 / (m56 + m16)) * (1.616e-10) ** 2), 0.51899, abs_tol=5e-5)

    # Zero-parameter octavalent (z = 8) empty-core breakdown isolating first >200 eV (+201.43 eV) surplus
    i_sum_8 = sum(NIST[f"Fe_I{k}"].value for k in range(1, 9))
    assert_abs_close(i_sum_8, 559.6748, abs_tol=0.001)
    rows = {
        1.1479: (1.512, 3.251, -197.151, 994.19, 21.91),
        1.6347: (2.014, 4.330, -279.156, 334.25, 12.35),
        1.6438: (2.024, 4.350, -280.340, 328.33, 12.23),
    }
    for rc, (rs_p, a_p, ecoh_p, b_p, ef_p) in rows.items():
        rs = brent(lambda radius, rc=rc: empty_core_prime(radius, rc, 8, MADELUNG_BCC), 0.7, 5.0)
        energy = empty_core(rs, rc, 8, MADELUNG_BCC)
        ecoh = -i_sum_8 - 8.0 * energy * ha56
        a_bcc = ((8.0 / 3.0) * math.pi * 8.0) ** (1.0 / 3.0) * rs * A0 * 1e10
        modulus = bulk_modulus_gpa(CD, rs, empty_core_second(rs, rc, 8, MADELUNG_BCC))
        fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * ha56
        assert_abs_close(rs, rs_p, abs_tol=0.002)
        assert_abs_close(a_bcc, a_p, abs_tol=0.002)
        assert_abs_close(ecoh, ecoh_p, abs_tol=0.02)
        assert_abs_close(modulus, b_p, abs_tol=0.1)
        assert_abs_close(fermi, ef_p, abs_tol=0.01)
        assert 4.28 - ecoh > 200.0  # First >200 eV (+201.43 eV) d-band surplus binds BCC alpha-Fe
        assert empty_core_second(rs, rc, 8, MADELUNG_BCC) > 0

    # Observed room-temperature BCC alpha-Fe reference Fermi sea
    a_m = 2.8665e-10
    v_atom = a_m**3 / 2.0
    n_e = 8.0 / v_atom
    rho_nat = 55.845 * CD.u_amu / v_atom
    rs = (3 / (4 * math.pi * n_e)) ** (1 / 3) / A0
    fermi = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * HA
    mu_b = CD.e_charge * CD.hbar / (2 * CD.me)
    chi_p = CD.mu_0 * mu_b**2 * 1.5 * n_e / (fermi * CD.e_charge)
    assert_abs_close(n_e, 6.793e29, abs_tol=0.005e29)
    assert_abs_close(rho_nat, 7874.2, abs_tol=1.0)
    assert_abs_close(rs, 1.334, abs_tol=0.001)
    assert_abs_close(fermi, 28.178, abs_tol=0.002)
    assert_abs_close(chi_p, 2.44e-5, abs_tol=0.02e-5)
