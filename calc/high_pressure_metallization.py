"""Cross-periodic SoS non-binding, high-pressure metallic density, and enthalpy H = E + PV
transition-pressure analysis in Double Spacetime Theory (Periods 2--4: B--Ne, Al--Ar, Ga--Kr).

Implements:
1. Exact zero-parameter Ashcroft/Wigner--Seitz empty-core equilibrium (r_s*, V*, rho*, E_coh*, B_0*)
   and exact hydrostatic equation of state P_ec(r_s) = -e_ec'(r_s) / (4 pi r_s^2).
2. Universal canonical single-pivot sum-of-squares (SoS) positivity certificate builder and
   verifier for the master unbinding cubic P(r_s) = mu r_s^3 - B r_s^2 + A r_s + C.
3. Exact Legendre-transform enthalpy H_ec(P) = min_{r_s}[E_atom(r_s) + P V(r_s)] versus
   Murnaghan ambient enthalpy H_amb(P), rigid-phase lower bound P_rigid = dE_bare / dV_0,
   exact volume-inversion pressure P_inv, maximum PV work W_max, and minimum enthalpy gap dH_min.
4. Thermodynamic isolation of the missing band-structure stabilization energy E_bs_req^(2)
   and zero-parameter Ashcroft--Lindhard second-order band-structure energy E_bs^(2) across
   FCC, BCC, SC, beta-Sn, and diamond crystal structures.
5. Period-4 3d^10 vs 3p^6 core-radius excess diagnostic across Ga -> Ge -> As -> Se -> Br.
"""

from __future__ import annotations

import math
from dataclasses import dataclass

from calc.constants import Codata2018, load_codata, load_nist

MADELUNG_FCC = 1.79174723
MADELUNG_BCC = 1.79185851
MADELUNG_HCP = 1.79167624
MADELUNG_SC = 1.76011888
MADELUNG_BETASN = 1.7734
MADELUNG_DIAMOND = 1.67085141

A_KINETIC = 0.3 * (9.0 * math.pi / 4.0) ** (2.0 / 3.0)
EXCHANGE_BASE = (3.0 / (4.0 * math.pi)) * (9.0 * math.pi / 4.0) ** (1.0 / 3.0)
D_CORR = 0.44
S0_CORR = 7.8

# Period-2 valence ionization sums (I_1 + ... + I_z in eV) from NIST / DST atom papers.
PERIOD2_VALENCE_ISUM: dict[str, float] = {
    "B": 71.383,
    "C": 148.027,
    "N": 266.944,
    "O": 433.106,
    "F": 658.876,
    "Ne": 953.690,
}

# Period-4 3p^6 outer core diameters r_c^(3p) (a_0) from DST Period-4 atom papers,
# used to diagnose 3d^10 core inflation r_c^(28) / r_c^(3p) - 1 across Ga..Br.
PERIOD4_RC_3P: dict[str, float] = {
    "Ga": 1.2476,
    "Ge": 1.1918,
    "As": 1.1402,
    "Se": 1.0938,
    "Br": 1.0483,
    "Kr": 1.0082,
}


@dataclass(frozen=True)
class PBlockElement:
    symbol: str
    period: int
    z_nuc: int
    valence: int
    mass_u: float
    rc_a0: float
    madelung_ref: float
    ambient_phase: str
    v_amb_a3: float
    ecoh_amb_ev: float
    b0_amb_gpa: float
    hp_phase: str
    p_tr_gpa: float | None
    p_meas_gpa: float | None
    v_hp_obs_a3: float | None
    hp_lattice: str


# Complete 18-element p-block catalog across Periods 2--4 (zero fitted parameters).
# Experimental high-pressure XRD volumes follow Jamieson (1963), Hu et al. (1986),
# Menoni et al. (1986), Kikegawa & Iwasaki (1983, 1987), Luo et al. (1993),
# Akahama et al. (1993), Fujii et al. (1989), Bosio (1978), and the DST atom papers.
PBLOCK_ELEMENTS: tuple[PBlockElement, ...] = (
    # Period 2 (1s^2 He core)
    PBlockElement("B",  2,  5, 3, 10.811,  0.7537,  MADELUNG_FCC, "alpha-B12",  7.310, 5.81, 224.0, "alpha-Ga-B",  160.0, 175.0,  5.02,  "fcc"),
    PBlockElement("C",  2,  6, 4, 12.011,  0.6188,  MADELUNG_FCC, "diamond",    5.673, 7.37, 442.0, "BC8-C*",     1000.0,1000.0,  3.10,  "fcc"),
    PBlockElement("N",  2,  7, 5, 14.007,  0.5255,  MADELUNG_FCC, "alpha-N2",  22.740, 4.92,   2.2, "cg-N",        110.0, 115.0,  6.70,  "sc"),
    PBlockElement("O",  2,  8, 6, 15.999,  0.4559,  MADELUNG_FCC, "alpha-O2",  17.360, 2.60,   2.5, "zeta-O",       96.0, 116.0,  6.50,  "fcc"),
    PBlockElement("F",  2,  9, 7, 18.998,  0.40280, MADELUNG_FCC, "alpha-F2",  16.040, 0.84,   2.0, "Cmca-F*",     250.0, 250.0,  5.50,  "fcc"),
    PBlockElement("Ne", 2, 10, 8, 20.180,  0.36105, MADELUNG_FCC, "fcc-Ne",    22.240, 0.02,   1.1, "met-Ne*",      None,  None,  None,  "fcc"),
    # Period 3 ([Ne] 10-electron core)
    PBlockElement("Al", 3, 13, 3, 26.982,  1.2066,  MADELUNG_FCC, "fcc-Al",    16.607, 3.39,  76.0, "fcc-Al",        0.0,   0.0, 16.607, "fcc"),
    PBlockElement("Si", 3, 14, 4, 28.085,  1.0776,  MADELUNG_FCC, "diamond",   20.024, 4.63,  97.8, "beta-Sn Si",   11.3,  11.7, 14.191, "beta-Sn"),
    PBlockElement("P",  3, 15, 5, 30.974,  0.97212, MADELUNG_SC,  "black-P",   18.993, 3.43,  36.0, "sc-P",         10.7,  10.7, 13.430, "sc"),
    PBlockElement("S",  3, 16, 6, 32.06,   0.88700, MADELUNG_FCC, "alpha-S8",  25.756, 2.85,   7.7, "beta-Po S-V",  93.0, 206.5,  8.010, "sc"),
    PBlockElement("Cl", 3, 17, 7, 35.45,   0.81589, MADELUNG_FCC, "Cmca-Cl2",  27.968, 1.55,  12.0, "mono-Cl",     200.0, 260.0,  7.50,  "fcc"),
    PBlockElement("Ar", 3, 18, 8, 39.948,  0.75560, MADELUNG_FCC, "fcc-Ar",    37.454, 0.08,   2.7, "met-Ar*",      None,  None,  None,  "fcc"),
    # Period 4 ([Ar] 3d^10 28-electron core)
    PBlockElement("Ga", 4, 31, 3, 69.723,  1.3244,  MADELUNG_FCC, "alpha-Ga",  19.595, 2.81,  61.3, "Ga-II",         2.2,   2.5, 17.60,  "fcc"),
    PBlockElement("Ge", 4, 32, 4, 72.630,  1.2249,  MADELUNG_FCC, "diamond",   22.640, 3.85,  75.0, "beta-Sn Ge",   10.6,  11.5, 16.053, "beta-Sn"),
    PBlockElement("As", 4, 33, 5, 74.922,  1.1435,  MADELUNG_SC,  "A7-As",     21.521, 2.96,  55.6, "sc-As",        25.0,  25.0, 16.581, "sc"),
    PBlockElement("Se", 4, 34, 6, 78.971,  1.0745,  MADELUNG_FCC, "t-Se",      27.261, 2.25,   9.1, "beta-Po Se-V", 23.0,  66.0, 14.028, "sc"),
    PBlockElement("Br", 4, 35, 7, 79.904,  1.0147,  MADELUNG_FCC, "Cmca-Br2",  31.889, 1.16,  14.0, "Immm Br-II",   80.0,  80.0, 15.31,  "fcc"),
    PBlockElement("Kr", 4, 36, 8, 83.798,  0.9622,  MADELUNG_FCC, "fcc-Kr",    44.992, 0.116,  3.5, "met-Kr*",      None,  None,  None,  "fcc"),
)

PBLOCK_BY_SYMBOL: dict[str, PBlockElement] = {e.symbol: e for e in PBLOCK_ELEMENTS}


def valence_ionization_sum(elem: PBlockElement) -> float:
    """Return NIST valence ionization sum I_1 + ... + I_z in eV."""
    if elem.symbol in PERIOD2_VALENCE_ISUM:
        return PERIOD2_VALENCE_ISUM[elem.symbol]
    nist = load_nist()
    return sum(nist[f"{elem.symbol}_I{k}"].value for k in range(1, elem.valence + 1))


def b_coeff(valence: int, madelung: float) -> float:
    return EXCHANGE_BASE + 0.5 * madelung * (valence ** (2.0 / 3.0))


def empty_core_energy(rs: float, rc: float, valence: int, madelung: float) -> float:
    b = b_coeff(valence, madelung)
    return A_KINETIC / rs**2 - b / rs + 1.5 * rc**2 / rs**3 - D_CORR / (rs + S0_CORR)


def empty_core_deriv(rs: float, rc: float, valence: int, madelung: float) -> float:
    b = b_coeff(valence, madelung)
    return -2.0 * A_KINETIC / rs**3 + b / rs**2 - 4.5 * rc**2 / rs**4 + D_CORR / (rs + S0_CORR) ** 2


def empty_core_second(rs: float, rc: float, valence: int, madelung: float) -> float:
    b = b_coeff(valence, madelung)
    return 6.0 * A_KINETIC / rs**4 - 2.0 * b / rs**3 + 18.0 * rc**2 / rs**5 - 2.0 * D_CORR / (rs + S0_CORR) ** 3


def _brent(func, lo: float, hi: float, tol: float = 1e-13) -> float:
    fa, fb = func(lo), func(hi)
    if fa * fb > 0.0:
        raise ValueError(f"Root not bracketed on [{lo}, {hi}]: f(lo)={fa}, f(hi)={fb}")
    a, b = lo, hi
    c, fc = a, fa
    d = e = b - a
    for _ in range(200):
        if fb * fc > 0.0:
            c, fc = a, fa
            d = e = b - a
        if abs(fc) < abs(fb):
            a, b, c = b, c, b
            fa, fb, fc = fb, fc, fb
        tol1 = 2e-15 * abs(b) + 0.5 * tol
        xm = 0.5 * (c - b)
        if abs(xm) <= tol1 or fb == 0.0:
            return b
        if abs(e) >= tol1 and abs(fa) > abs(fb):
            s = fb / fa
            if a == c:
                p = 2.0 * xm * s
                q = 1.0 - s
            else:
                q = fa / fc
                r = fb / fc
                p = s * (2.0 * xm * q * (q - r) - (b - a) * (r - 1.0))
                q = (q - 1.0) * (r - 1.0) * (s - 1.0)
            if p > 0.0:
                q = -q
            p = abs(p)
            if 2.0 * p < min(3.0 * xm * q - abs(tol1 * q), abs(e * q)):
                e = d
                d = p / q
            else:
                d = xm
                e = d
        else:
            d = xm
            e = d
        a, fa = b, fb
        b += d if abs(d) > tol1 else math.copysign(tol1, xm)
        fb = func(b)
    return b


def vol_a3_from_rs(rs: float, valence: int, cd: Codata2018 | None = None) -> float:
    cd = cd or load_codata()
    a0_ang = cd.a0 * 1e10
    return (4.0 * math.pi / 3.0) * valence * (rs * a0_ang) ** 3


def rs_from_vol_a3(v_a3: float, valence: int, cd: Codata2018 | None = None) -> float:
    cd = cd or load_codata()
    a0_ang = cd.a0 * 1e10
    return (3.0 * v_a3 / (4.0 * math.pi * valence)) ** (1.0 / 3.0) / a0_ang


def density_kg_m3(mass_u: float, v_a3: float, cd: Codata2018 | None = None) -> float:
    cd = cd or load_codata()
    return (mass_u * cd.u_amu) / (v_a3 * 1e-30)


def pressure_ec_gpa(rs: float, rc: float, valence: int, madelung: float, cd: Codata2018 | None = None) -> float:
    cd = cd or load_codata()
    ha_per_a03_gpa = cd.hartree_j / (cd.a0**3) / 1e9
    return -empty_core_deriv(rs, rc, valence, madelung) / (4.0 * math.pi * rs**2) * ha_per_a03_gpa


def equilibrium_rs(rc: float, valence: int, madelung: float) -> float:
    return _brent(lambda r: empty_core_deriv(r, rc, valence, madelung), 0.25, 8.0)


def rs_at_pressure_gpa(p_gpa: float, rc: float, valence: int, madelung: float, rs0: float | None = None, cd: Codata2018 | None = None) -> float:
    rs0 = rs0 if rs0 is not None else equilibrium_rs(rc, valence, madelung)
    if p_gpa <= 0.0:
        return rs0
    lo = min(0.25, rs0 * 0.5)
    while pressure_ec_gpa(lo, rc, valence, madelung, cd) < p_gpa:
        lo *= 0.65
    return _brent(lambda r: pressure_ec_gpa(r, rc, valence, madelung, cd) - p_gpa, lo, rs0)


def canonical_sos_certificate(elem: PBlockElement, cd: Codata2018 | None = None) -> dict[str, float | str]:
    """Build exact canonical SoS decomposition for the element's master unbinding cubic
    P(r_s) = mu r_s^3 - B r_s^2 + A r_s + C on (0, infinity)."""
    cd = cd or load_codata()
    i_sum = valence_ionization_sum(elem)
    mu = i_sum / (elem.valence * cd.hartree_ev) - D_CORR / S0_CORR
    b = b_coeff(elem.valence, elem.madelung_ref)
    c = 1.5 * elem.rc_a0**2
    if b * b <= 4.0 * mu * A_KINETIC:
        return {
            "case": "case1_discriminant",
            "mu": mu,
            "A": A_KINETIC,
            "B": b,
            "C": c,
            "pivot": b / (2.0 * mu),
            "b_quad": 0.0,
            "c_lin": A_KINETIC - b * b / (4.0 * mu),
            "p_min": c,
        }
    rp = (b + math.sqrt(b * b - 3.0 * mu * A_KINETIC)) / (3.0 * mu)
    p_rp = mu * rp**3 - b * rp**2 + A_KINETIC * rp + c
    return {
        "case": "case2_canonical_3term",
        "mu": mu,
        "A": A_KINETIC,
        "B": b,
        "C": c,
        "pivot": rp,
        "b_quad": 2.0 * mu * rp - b,
        "c_lin": 0.0,
        "p_min": p_rp,
    }


def murnaghan_vol_and_enthalpy_ev(
    p_gpa: float, e0_ev: float, v0_a3: float, b0_gpa: float, bp: float = 4.0, cd: Codata2018 | None = None
) -> tuple[float, float]:
    """Exact Murnaghan EOS volume V(P) (A^3) and enthalpy H(P) = E(V(P)) + P V(P) (eV)."""
    cd = cd or load_codata()
    ev_per_a3_gpa = cd.e_charge / 1e-30 / 1e9
    if p_gpa <= 0.0:
        return v0_a3, e0_ev
    fac = 1.0 + bp * p_gpa / b0_gpa
    vp = v0_a3 * fac ** (-1.0 / bp)
    dh_ev = v0_a3 * b0_gpa / (bp - 1.0) * (fac ** (1.0 - 1.0 / bp) - 1.0) / ev_per_a3_gpa
    return vp, e0_ev + dh_ev


def ec_vol_and_enthalpy_ev(
    p_gpa: float, elem: PBlockElement, rs0: float | None = None, cd: Codata2018 | None = None
) -> tuple[float, float, float]:
    """Exact Legendre-transform empty-core volume V_ec(P) (A^3), enthalpy H_ec(P) (eV), and r_s(P)."""
    cd = cd or load_codata()
    ev_per_a3_gpa = cd.e_charge / 1e-30 / 1e9
    i_sum = valence_ionization_sum(elem)
    rp = rs_at_pressure_gpa(p_gpa, elem.rc_a0, elem.valence, elem.madelung_ref, rs0, cd)
    ep = i_sum + elem.valence * empty_core_energy(rp, elem.rc_a0, elem.valence, elem.madelung_ref) * cd.hartree_ev
    vp = vol_a3_from_rs(rp, elem.valence, cd)
    hp = ep + p_gpa * vp / ev_per_a3_gpa
    return vp, hp, rp


def enthalpy_analysis(elem: PBlockElement, bp_amb: float = 4.0, cd: Codata2018 | None = None) -> dict[str, float | bool | None]:
    """Complete H = E + PV analysis: P_rigid, P_inv, W_max, dH_min, bare crossing flag,
    and thermodynamic decomposition isolating required second-order band-structure energy E_bs_req."""
    cd = cd or load_codata()
    ev_per_a3_gpa = cd.e_charge / 1e-30 / 1e9
    ha_per_a03_gpa = cd.hartree_j / (cd.a0**3) / 1e9
    i_sum = valence_ionization_sum(elem)
    rs0 = equilibrium_rs(elem.rc_a0, elem.valence, elem.madelung_ref)
    e0_ec = empty_core_energy(rs0, elem.rc_a0, elem.valence, elem.madelung_ref)
    ecoh_star = -i_sum - elem.valence * e0_ec * cd.hartree_ev
    b0_star = empty_core_second(rs0, elem.rc_a0, elem.valence, elem.madelung_ref) / (12.0 * math.pi * rs0) * ha_per_a03_gpa
    v_star = vol_a3_from_rs(rs0, elem.valence, cd)
    dv0 = elem.v_amb_a3 - v_star
    de_bare = elem.ecoh_amb_ev - ecoh_star

    p_rigid = (de_bare / dv0 * ev_per_a3_gpa) if (dv0 > 0.0 and de_bare > 0.0) else None

    def dv_of_p(p: float) -> float:
        va, _ = murnaghan_vol_and_enthalpy_ev(p, -elem.ecoh_amb_ev, elem.v_amb_a3, elem.b0_amb_gpa, bp_amb, cd)
        ve, _, _ = ec_vol_and_enthalpy_ev(p, elem, rs0, cd)
        return va - ve

    p_inv: float | None = None
    w_max: float | None = None
    dh_min: float | None = None
    bare_crosses: bool = False
    if dv0 > 0.0:
        p_hi = 1.0
        while p_hi < 1e6 and dv_of_p(p_hi) > 0.0:
            p_hi *= 1.5
        if dv_of_p(p_hi) <= 0.0:
            p_inv = _brent(dv_of_p, 0.0, p_hi)
            _, h_amb_inv = murnaghan_vol_and_enthalpy_ev(p_inv, -elem.ecoh_amb_ev, elem.v_amb_a3, elem.b0_amb_gpa, bp_amb, cd)
            _, h_ec_inv, _ = ec_vol_and_enthalpy_ev(p_inv, elem, rs0, cd)
            dh_min = h_ec_inv - h_amb_inv
            w_max = de_bare - dh_min
            bare_crosses = dh_min <= 0.0
        else:
            bare_crosses = True

    rs_p: float | None = None
    rs_obs: float | None = None
    de_true: float | None = None
    e_bs_req: float | None = None
    if elem.v_hp_obs_a3 is not None and elem.p_meas_gpa is not None and elem.p_tr_gpa is not None:
        rs_obs = rs_from_vol_a3(elem.v_hp_obs_a3, elem.valence, cd)
        rs_p = rs_at_pressure_gpa(elem.p_meas_gpa, elem.rc_a0, elem.valence, elem.madelung_ref, rs0, cd)
        _, h_amb_tr = murnaghan_vol_and_enthalpy_ev(elem.p_tr_gpa, -elem.ecoh_amb_ev, elem.v_amb_a3, elem.b0_amb_gpa, bp_amb, cd)
        de_true = (h_amb_tr + elem.ecoh_amb_ev) - elem.p_tr_gpa * elem.v_hp_obs_a3 / ev_per_a3_gpa
        e_ec_at_vhp = i_sum + elem.valence * empty_core_energy(rs_obs, elem.rc_a0, elem.valence, elem.madelung_ref) * cd.hartree_ev
        e_met_true = -elem.ecoh_amb_ev + de_true
        e_bs_req = e_met_true - e_ec_at_vhp

    return {
        "rs0": rs0,
        "v_star": v_star,
        "ecoh_star": ecoh_star,
        "b0_star": b0_star,
        "dv0": dv0,
        "de_bare": de_bare,
        "p_rigid": p_rigid,
        "p_inv": p_inv,
        "w_max": w_max,
        "dh_min": dh_min,
        "bare_crosses": bare_crosses,
        "rs_p": rs_p,
        "rs_obs": rs_obs,
        "de_true": de_true,
        "e_bs_req": e_bs_req,
    }


def lindhard_function(eta: float) -> float:
    """Dimensionless Lindhard response function f(eta) with eta = q / (2 k_F), f(0) = 1."""
    if eta < 1e-8:
        return 1.0
    if abs(eta - 1.0) < 1e-10:
        return 0.5
    return 0.5 + ((1.0 - eta**2) / (4.0 * eta)) * math.log(abs((1.0 + eta) / (1.0 - eta)))


def ashcroft_band_energy_ev(
    rs: float,
    rc: float,
    valence: int,
    lattice: str = "fcc",
    gmax: int = 7,
    local_field: str = "GV",
    cd: Codata2018 | None = None,
) -> float:
    """Zero-parameter Ashcroft empty-core second-order band-structure energy E_bs^(2) (eV/atom)
    using the exact same first-principles r_c and Geldart--Vosko (or RPA) dielectric screening."""
    cd = cd or load_codata()
    omega_at = (4.0 * math.pi / 3.0) * valence * rs**3
    k_f = (9.0 * math.pi / 4.0) ** (1.0 / 3.0) / rs

    g_list: list[tuple[float, float]] = []
    if lattice == "sc":
        a = omega_at ** (1.0 / 3.0)
        b = 2.0 * math.pi / a
        for h in range(-gmax, gmax + 1):
            for k in range(-gmax, gmax + 1):
                for l in range(-gmax, gmax + 1):
                    if h == 0 and k == 0 and l == 0:
                        continue
                    g_list.append((b * math.sqrt(h * h + k * k + l * l), 1.0))
    elif lattice == "fcc":
        a = (4.0 * omega_at) ** (1.0 / 3.0)
        b = 2.0 * math.pi / a
        for h in range(-gmax, gmax + 1):
            for k in range(-gmax, gmax + 1):
                for l in range(-gmax, gmax + 1):
                    if h == 0 and k == 0 and l == 0:
                        continue
                    if (h % 2 == k % 2) and (k % 2 == l % 2):
                        g_list.append((b * math.sqrt(h * h + k * k + l * l), 1.0))
    elif lattice == "bcc":
        a = (2.0 * omega_at) ** (1.0 / 3.0)
        b = 2.0 * math.pi / a
        for h in range(-gmax, gmax + 1):
            for k in range(-gmax, gmax + 1):
                for l in range(-gmax, gmax + 1):
                    if h == 0 and k == 0 and l == 0:
                        continue
                    if (h + k + l) % 2 == 0:
                        g_list.append((b * math.sqrt(h * h + k * k + l * l), 1.0))
    elif lattice == "diamond":
        a = (8.0 * omega_at) ** (1.0 / 3.0)
        b = 2.0 * math.pi / a
        for h in range(-gmax, gmax + 1):
            for k in range(-gmax, gmax + 1):
                for l in range(-gmax, gmax + 1):
                    if h == 0 and k == 0 and l == 0:
                        continue
                    if (h % 2 == k % 2) and (k % 2 == l % 2):
                        s2 = math.cos(0.25 * math.pi * (h + k + l)) ** 2
                        if s2 > 1e-12:
                            g_list.append((b * math.sqrt(h * h + k * k + l * l), s2))
    elif lattice == "beta-Sn":
        ca = 0.546
        a = (4.0 * omega_at / ca) ** (1.0 / 3.0)
        c = ca * a
        ba = 2.0 * math.pi / a
        bc = 2.0 * math.pi / c
        basis = [(0.0, 0.0, 0.0), (0.5, 0.5, 0.5), (0.0, 0.5, 0.25), (0.5, 0.0, 0.75)]
        for h in range(-gmax, gmax + 1):
            for k in range(-gmax, gmax + 1):
                for l in range(-gmax, gmax + 1):
                    if h == 0 and k == 0 and l == 0:
                        continue
                    re = sum(math.cos(2.0 * math.pi * (h * x + k * y + l * zc)) for x, y, zc in basis) / 4.0
                    im = sum(math.sin(2.0 * math.pi * (h * x + k * y + l * zc)) for x, y, zc in basis) / 4.0
                    s2 = re * re + im * im
                    if s2 > 1e-12:
                        g_list.append((math.sqrt((h * ba) ** 2 + (k * ba) ** 2 + (l * bc) ** 2), s2))
    else:
        raise ValueError(f"Unsupported lattice: {lattice}")

    e_bs_ha = 0.0
    for g, s2 in g_list:
        eta = g / (2.0 * k_f)
        chi0 = -(k_f / (math.pi**2)) * lindhard_function(eta)
        vc = 4.0 * math.pi / (g * g)
        if local_field == "RPA":
            g_xc = 0.0
        elif local_field == "GV":
            xi = 2.0 / (1.0 + 0.0155 * math.pi / k_f)
            g_xc = 0.5 * (g * g) / (g * g + xi * k_f * k_f)
        else:
            raise ValueError(f"Unsupported local_field: {local_field}")
        chi = chi0 / (1.0 - vc * (1.0 - g_xc) * chi0)
        w0 = -(4.0 * math.pi * valence / (omega_at * g * g)) * math.cos(g * rc)
        e_bs_ha += 0.5 * omega_at * s2 * (w0 * w0) * chi
    return e_bs_ha * cd.hartree_ev
