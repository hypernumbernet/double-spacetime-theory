"""Recompute dst-014 closed forms and numerical tables before promoting them.

Constitutive law: U = sinh(β/√2)², Ω = cos β (signed).
"""

from __future__ import annotations

import math
from decimal import Decimal

from calc.constants import load_codata
from calc.core import channel_null_radius

cd = load_codata()
HA = cd.hartree_ev
RY = cd.rydberg_ev
A0 = cd.a0
ALPHA = cd.alpha


def nucleus(mass_u: str, bind_ev: str) -> tuple[float, float, float, float]:
    m_at = Decimal(mass_u)
    bind = Decimal(bind_ev)
    mass = m_at * Decimal(str(cd.u_amu)) - 14 * Decimal(str(cd.me)) + bind * Decimal(str(cd.e_charge)) / Decimal(str(cd.c_light)) ** 2
    ratio = mass / Decimal(str(cd.me))
    eta = 1 / (1 + Decimal(str(cd.me)) / mass)
    ha = Decimal(str(HA)) * eta
    ry = ha / 2
    return float(ratio), float(eta), float(ha), float(ry)


def scale_row(ry: float, eta: float, ell_over_a0: float) -> tuple[float, float]:
    z3 = 14**3
    d1 = 8 * z3 * ry * (ell_over_a0 * eta)
    d2 = (2 / 3) * z3 * ry * (ell_over_a0 * eta)
    return d1, d2


def beta_of_u(u: float) -> float:
    return math.sqrt(2.0) * math.asinh(math.sqrt(u))


def v_of_x(x: float) -> float:
    om = math.cos(beta_of_u(1.0 / x))
    return (1.0 - om**4) / 4.0


def v_prime(x: float) -> float:
    u = 1.0 / x
    beta = beta_of_u(u)
    om = math.cos(beta)
    sn = math.sin(beta)
    dv_du = (om**3) * sn / (math.sqrt(2.0) * math.sqrt(u * (1.0 + u)))
    return dv_du * (-1.0 / x**2)


def coulomb_sum(chords: list[tuple[int, float]]) -> float:
    return sum(m / d for m, d in chords)


def cal_v(x: float, chords: list[tuple[int, float]], z: int = 14) -> float:
    return -(z**2) * v_of_x(x) + sum(m * v_of_x(d * x) for m, d in chords)


def force_balance(x: float, chords: list[tuple[int, float]], z: int = 14) -> float:
    return -(z**2) * v_prime(x) + sum(m * d * v_prime(d * x) for m, d in chords)


def brent(f, a: float, b: float, tol: float = 1e-12) -> float:
    fa, fb = f(a), f(b)
    if fa * fb > 0:
        raise ValueError(f"no sign change on [{a}, {b}]: {fa}, {fb}")
    for _ in range(80):
        c = 0.5 * (a + b)
        fc = f(c)
        if abs(fc) < tol or abs(b - a) < tol:
            return c
        if fa * fc <= 0:
            b, fb = c, fc
        else:
            a, fa = c, fc
    return 0.5 * (a + b)


def golden_min(f, a: float, b: float, tol: float = 1e-12) -> float:
    gr = (math.sqrt(5) - 1) / 2
    c = b - gr * (b - a)
    d = a + gr * (b - a)
    fc, fd = f(c), f(d)
    for _ in range(80):
        if abs(b - a) < tol:
            return 0.5 * (a + b)
        if fc < fd:
            b, d, fd = d, c, fc
            c = b - gr * (b - a)
            fc = f(c)
        else:
            a, c, fc = c, d, fd
            d = a + gr * (b - a)
            fd = f(d)
    return 0.5 * (a + b)


def ring(z: float, twist: float) -> list[tuple[float, float, float]]:
    rho = math.sqrt(1.0 - z * z)
    return [
        (rho * math.cos(twist + k * math.pi / 3), rho * math.sin(twist + k * math.pi / 3), z)
        for k in range(6)
    ]


def pair_chords(points: list[tuple[float, float, float]]) -> list[tuple[int, float]]:
    raw: list[float] = []
    for i in range(len(points)):
        for j in range(i + 1, len(points)):
            dx = points[i][0] - points[j][0]
            dy = points[i][1] - points[j][1]
            dz = points[i][2] - points[j][2]
            raw.append(math.sqrt(dx * dx + dy * dy + dz * dz))
    raw.sort()
    groups: list[tuple[int, float]] = []
    for length in raw:
        if groups and abs(groups[-1][1] - length) < 1e-9:
            groups[-1] = (groups[-1][0] + 1, groups[-1][1])
        else:
            groups.append((1, length))
    assert sum(m for m, _ in groups) == len(points) * (len(points) - 1) // 2
    return groups


def capped_hex(h: float, stagger: bool) -> list[tuple[int, float]]:
    upper = ring(h, 0.0)
    lower = ring(-h, math.pi / 6 if stagger else 0.0)
    points = [(0.0, 0.0, 1.0), (0.0, 0.0, -1.0), *upper, *lower]
    return pair_chords(points)


def bipyramid(n_eq: int) -> list[tuple[int, float]]:
    chords = [(1, 2.0), (2 * n_eq, math.sqrt(2.0))]
    for j in range(1, n_eq // 2):
        chords.append((n_eq, 2 * math.sin(j * math.pi / n_eq)))
    if n_eq % 2 == 0:
        chords.append((n_eq // 2, 2.0))
    return chords


def oh_chords() -> list[tuple[int, float]]:
    s3 = math.sqrt(3.0)
    return [
        (24, math.sqrt(2 - 2 / s3)),
        (12, 2 / s3),
        (12, math.sqrt(2.0)),
        (12, 2 * math.sqrt(2 / 3)),
        (24, math.sqrt(2 + 2 / s3)),
        (7, 2.0),
    ]


def oh_closed() -> float:
    s2 = math.sqrt(2.0)
    s3 = math.sqrt(3.0)
    s6 = math.sqrt(6.0)
    return (
        3.5
        + 6 * s2
        + 6 * s3
        + 3 * s6
        + 12 * math.sqrt(3 + s3)
        + 12 * math.sqrt(3 - s3)
    )


def d12_closed() -> float:
    return 31 / 2 + 18 * math.sqrt(2) + 4 * math.sqrt(3) + 12 * math.sqrt(6)


def breathing(chords: list[tuple[int, float]], z: int = 14) -> tuple[float, float, float, float]:
    root = brent(lambda x: force_balance(x, chords, z), 1.02, 1.25)
    energy = cal_v(root, chords, z)
    step = 1e-5
    curv = (cal_v(root + step, chords, z) - 2 * energy + cal_v(root - step, chords, z)) / step**2
    shortest = min(d for _, d in chords) * root
    return root, energy, curv, shortest


def sec2(h11: float, h22: float, h12sq: float) -> tuple[float, float]:
    half = 0.5 * (h11 + h22)
    disc = math.sqrt((0.5 * (h11 - h22)) ** 2 + h12sq)
    lower, upper = half - disc, half + disc
    return lower, upper


def overlap1s(x: float) -> float:
    return (1 + x + x**2 / 3) * math.exp(-x)


def overlap2s(x: float) -> float:
    return (1 + x + (4 / 9) * x**2 + (1 / 9) * x**3 + (1 / 45) * x**4) * math.exp(-x)


def overlap2p_sig(x: float) -> float:
    return (-1 - x - (1 / 5) * x**2 + (2 / 15) * x**3 + (1 / 15) * x**4) * math.exp(-x)


def overlap3s(x: float) -> float:
    return (
        1 + x + (7 / 15) * x**2 + (2 / 15) * x**3 + (2 / 75) * x**4 + (1 / 225) * x**5 + (1 / 1575) * x**6
    ) * math.exp(-x)


def overlap3p_pi(x: float) -> float:
    return (1 + x + (34 / 75) * x**2 + (3 / 25) * x**3 + (31 / 1575) * x**4 + (1 / 525) * x**5) * math.exp(-x)


def overlap3p_sig(x: float) -> float:
    return (
        -1 - x - (9 / 25) * x**2 - (2 / 75) * x**3 + (34 / 1575) * x**4 + (13 / 1575) * x**5 + (1 / 525) * x**6
    ) * math.exp(-x)


def metal_energy(rs: float, rc: float, z: int = 4, alpha_m: float = 1.79175) -> float:
    kin = 0.3 * (9 * math.pi / 4) ** (2 / 3)
    ex = (3 / (4 * math.pi)) * (9 * math.pi / 4) ** (1 / 3) + alpha_m * (z ** (2 / 3)) / 2
    return kin / rs**2 - ex / rs + 1.5 * rc**2 / rs**3 - 0.44 / (rs + 7.8)


def metal_min(rc: float) -> dict[str, float]:
    rs = golden_min(lambda r: metal_energy(r, rc), 1.2, 3.0)
    e = metal_energy(rs, rc)
    step = 1e-5
    e2 = (metal_energy(rs + step, rc) - 2 * e + metal_energy(rs - step, rc)) / step**2
    # B = E'' / (12 π r_s) in Ha/a0³
    b_au = e2 / (12 * math.pi * rs)
    b_gpa = b_au * (cd.hartree_j / A0**3) / 1e9
    ef = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * HA
    vol = 4 * (4 / 3) * math.pi * (rs * A0 * 1e10) ** 3
    i_sum = 8.15168 + 16.34585 + 33.49302 + 45.14181
    ecoh = 4 * abs(e) * HA - i_sum
    return {
        "rs": rs,
        "e_ha": e,
        "e_ev": e * HA,
        "ef": ef,
        "b_gpa": b_gpa,
        "vol": vol,
        "ecoh": -ecoh if False else (4 * abs(e) * HA - i_sum) * -1 if False else 4 * abs(e) * HA - i_sum,
    }


def sos_identity() -> float:
    def poly(rs: float) -> float:
        return 0.875 * rs**3 - 2.716 * rs**2 + 1.1049 * rs + 1.7418

    def sos(rs: float) -> float:
        return (
            0.875 * rs * (rs - 1.85) ** 2
            + 0.5215 * (rs - 1.82) ** 2
            + 0.0084725 * rs
            + 0.0143834
        )

    return max(abs(poly(rs) - sos(rs)) for rs in [0.1, 0.5, 1.0, 1.85, 3.0, 10.0])


def dirac_bind(eta: float, n: int, j: float, z: int = 14) -> float:
    za = z * ALPHA
    mc2 = cd.me * eta * cd.c_light**2 / cd.e_charge
    gamma = math.sqrt((j + 0.5) ** 2 - za**2)
    denom = n - j - 0.5 + gamma
    return mc2 * (1 - 1 / math.sqrt(1 + (za / denom) ** 2))


def van_vleck(t: float, t1: float = 110.95, t2: float = 321.07) -> float:
    x1, x2 = t1 / t, t2 / t
    num = (
        13.5 * math.exp(-x1)
        + 67.5 * math.exp(-x2)
        + 4 * (1 - math.exp(-x1)) / x1
        + 5 * (math.exp(-x1) - math.exp(-x2)) / (x2 - x1)
    )
    den = 1 + 3 * math.exp(-x1) + 5 * math.exp(-x2)
    return math.sqrt(num / den)


def main() -> None:
    print("null", channel_null_radius(1.0, 0))
    print("lambda_Q", cd.lambda_q, "ell_Q", cd.ell_q)
    print("Ha_inf", HA, "Ry_inf", RY)
    masses = {}
    for label, mass_u in (
        ("28", "27.976926534"),
        ("29", "28.976494664"),
        ("30", "29.973770137"),
    ):
        ratio, eta, ha, ry = nucleus(mass_u, "7888.52232")
        masses[label] = (ratio, eta, ha, ry)
        print(f"Si{label} M/me={ratio:.6f} eta={eta:.10f} Ha={ha:.6f} Ry={ry:.6f}")
    _, eta, _, ry = masses["28"]
    for name, ell in (
        ("lC", ALPHA),
        ("rcl", ALPHA**2),
        ("lQ", cd.lambda_q),
    ):
        d1, d2 = scale_row(ry, eta, ell)
        print(f"shift {name}: 1s={d1:.6e} split={d2:.6e}")
    print("r_null(lQ)",  channel_null_radius(cd.ell_q, 0))

    b1 = dirac_bind(eta, 1, 0.5)
    b2s = dirac_bind(eta, 2, 0.5)
    b2p = dirac_bind(eta, 2, 1.5)
    print(f"Dirac 1s={b1:.6f} 2s={b2s:.5f} 2p3/2={b2p:.5f} fs={b2s-b2p:.5f}")
    hc_ev_m = cd.h_planck * cd.c_light / cd.e_charge
    for name, de in (("Ly a 3/2", b1 - b2p), ("Ly a 1/2", b1 - b2s)):
        print(name, "nm", hc_ev_m / de * 1e9)

    print("Oh closed", oh_closed(), "direct", coulomb_sum(oh_chords()), "Cfar", oh_closed() / 14)
    print("D12 closed", d12_closed(), "direct", coulomb_sum(bipyramid(12)), "Cfar", d12_closed() / 14)

    h_d6d = golden_min(lambda h: coulomb_sum(capped_hex(h, True)), 0.35, 0.55)
    h_d6h = golden_min(lambda h: coulomb_sum(capped_hex(h, False)), 0.35, 0.55)
    specs = {
        "D6d": capped_hex(h_d6d, True),
        "Oh": oh_chords(),
        "D6h": capped_hex(h_d6h, False),
        "D12h": bipyramid(12),
    }
    print(f"h D6d={h_d6d:.7f} sum={coulomb_sum(specs['D6d']):.7f} C={coulomb_sum(specs['D6d'])/14:.5f}")
    print(f"h D6h={h_d6h:.7f} sum={coulomb_sum(specs['D6h']):.7f} C={coulomb_sum(specs['D6h'])/14:.5f}")
    results = {}
    for name, chords in specs.items():
        root, energy, curv, short = breathing(chords)
        results[name] = (root, energy, curv, short, coulomb_sum(chords) / 14)
        print(f"{name}: x*={root:.5f} V={energy:.5f} V''={curv:.3f} min_d={short:.5f} C={results[name][4]:.5f}")

    names = list(specs)
    for i in range(len(names)):
        for j in range(i + 1, len(names)):
            a, b = names[i], names[j]
            diff = lambda x, a=a, b=b: cal_v(x, specs[a]) - cal_v(x, specs[b])
            # search a crossing in (1.2, 3.5)
            grid = [1.2 + 0.05 * k for k in range(50)]
            hit = None
            for u, v in zip(grid, grid[1:]):
                if diff(u) * diff(v) <= 0:
                    hit = brent(diff, u, v)
                    break
            print(f"cross {a}-{b}: {hit}  at3={diff(3):.5f} at1.10={diff(1.10):.5f}")

    d13 = bipyramid(13)
    short_chord = min(d for _, d in d13)
    print("N15 chord", short_chord, "at 1.10", short_chord * 1.10)
    for x in [0.9, 1.0, 1.05, 1.1, 1.2, 1.4, 1.8, 2.5, 4.0]:
        try:
            print(f"  f15({x})={force_balance(x, d13, 15):.6f} V={cal_v(x, d13, 15):.5f}")
        except ValueError as exc:
            print("  fail", x, exc)

    # Hylleraas reduced mass
    e6 = -187.405346
    i_inf = (-98 - e6) * HA
    i_red = i_inf * eta
    mp = (1 / masses["28"][0]) * 1.7432 * HA * 1000  # meV, me/M * <p1p2> * Ha
    print(f"I13 inf={i_inf:.4f} red={i_red:.4f} MP_meV={mp:.4f} red-MP={i_red - mp/1000:.4f}")
    print("NIST deficit red", 2437.658 - i_red, "inf", 2437.658 - i_inf)

    for label, (h11, h22, h12sq, href) in {
        "Si+": (-3.38993, -2.76106, 0.01515, -3.38993),
        "Si": (-3.67099, -3.08532, 0.00612, -3.67099),
        "Si-": (-3.706372, -3.020066, 0.10602**2, -3.706372),
    }.items():
        lo, hi = sec2(h11, h22, h12sq)
        gain = (href - lo) * masses["28"][2]
        print(f"{label} lower={lo:.6f} upper={hi:.6f} gain_eV={gain:.4f}")
    lo, hi = sec2(-187.25000, -119.39323, 2.54182)
    print(f"2 1S upper={hi:.5f} lower={lo:.5f}")
    e_g = -187.40535
    for name, e in (("w", -119.00826), ("i", -119.40621), ("f", -119.91144)):
        lam = hc_ev_m / ((e_g - e) * HA) * 1e9
        print(name, "nm", lam)

    # intervals from F2
    f2 = 0.13748
    ha28 = masses["28"][2]
    print("D-S", (3/5 - 6/25) * f2 * ha28, "P-S", (3/5) * f2 * ha28, "ratio", 1.5)

    print("A 3P2", (3/5) * -217.72, "ratio", -746.4 / -149.3)
    print("alpha_h", 9 / (2 * 14**4), "alpha_core", 9 / (219 / 16) ** 4)
    print("kirkwood", (4 / (9 * 10)) * 2.8953**2, (4 / (9 * 12)) * 11.9810**2)
    # Langevin χ = -μ0 NA e² /(6 m) * Σ<r²>
    a0 = A0
    pref = cd.mu_0 * cd.n_a * cd.e_charge**2 / (6 * cd.me)
    for s in (2.8953, 11.9810):
        chi = -pref * s * a0**2
        print("chi", s, chi, chi * 1e6)
    for t in (10, 50, 110.95, 200, 300, 321.07, 1000):
        print(f"mu({t})={van_vleck(t):.4f}")
    print("sqrt10", math.sqrt(10), "sqrt15", math.sqrt(15))
    a0_stark = (55.5921 + 2 * 55.5917) / 3
    a2 = (55.5917 - 55.5921) / 3
    print("alpha0", a0_stark, "alpha2", a2)
    c6 = 0.75 * 0.29957 * 37.3**2
    print("C6", c6, "pct", (c6 - 308) / 308)
    print("hardness", (8.15168 - 1.389521) / 2)
    # 120.65 nm polarizability
    e_nm = hc_ev_m / 120.65e-9
    e_ha = e_nm / HA
    print("Si2+ alpha", 1.641 / e_ha**2, "E_eV", e_nm)

    print("sos max abs", sos_identity())
    # rational identity via Decimal
    def D(x: str) -> Decimal:
        return Decimal(x)
    # check identity symbolically by expanding
    # 0.875*rs*(rs-1.85)^2 + 0.5215*(rs-1.82)^2 + 0.0084725*rs + 0.0143834
    rs = D("1")  # dummy, expand coefficients by hand below
    # Use fractions
    from fractions import Fraction as F
    a = F("0.875")
    b = F("1.85")
    c = F("0.5215")
    d = F("1.82")
    e = F("0.0084725")
    f = F("0.0143834")
    # a*rs*(rs^2 - 2b rs + b^2) + c*(rs^2 - 2d rs + d^2) + e rs + f
    # = a rs^3 - 2 a b rs^2 + a b^2 rs + c rs^2 - 2 c d rs + c d^2 + e rs + f
    c3 = a
    c2 = -2 * a * b + c
    c1 = a * b**2 - 2 * c * d + e
    c0 = c * d**2 + f
    print("expanded", float(c3), float(c2), float(c1), float(c0))
    print("target", 0.875, -2.716, 1.1049, 1.7418)
    print("delta", float(c3 - F("0.875")), float(c2 - F("-2.716")), float(c1 - F("1.1049")), float(c0 - F("1.7418")))

    i_sum = 8.15168 + 16.34585 + 33.49302 + 45.14181
    print("Isum", i_sum)
    for rc in (1.0776, 1.1877, 1.060):
        row = metal_min(rc)
        row["ecoh_signed"] = row["ecoh"] - 2 * row["ecoh"]  # flip: paper Ecoh = binding - I = negative of (I - 4|E|)
        # paper E_coh* = 4|E| - I   which is negative
        print(f"rc={rc} rs={row['rs']:.4f} E={row['e_ha']:.4f} Ha {row['e_ev']:.3f} eV EF={row['ef']:.2f} B={row['b_gpa']:.1f} V={row['vol']:.2f} Ecoh={row['ecoh'] - 2*i_sum + 2*i_sum and (4*abs(row['e_ha'])*HA - i_sum):.3f}")

    # The print above is messy. Clean:
    for rc in (1.0776, 1.1877, 1.060):
        rs = golden_min(lambda r, rc=rc: metal_energy(r, rc), 1.2, 3.0)
        e = metal_energy(rs, rc)
        step = 1e-6
        e2 = (metal_energy(rs + step, rc) - 2 * e + metal_energy(rs - step, rc)) / step**2
        b_gpa = (e2 / (12 * math.pi * rs)) * (cd.hartree_j / A0**3) / 1e9
        ef = 0.5 * (9 * math.pi / 4) ** (2 / 3) / rs**2 * HA
        vol = 4 * (4 / 3) * math.pi * (rs * A0 * 1e10) ** 3
        ecoh = 4 * abs(e) * HA - i_sum
        # paper writes E_coh* as negative of the deficit? 
        # "E_coh* = -3.480" and "4|E|=99.652 < I=103.132" so E_coh* = 4|E| - I = -3.480
        print(f"rc={rc:.4f} rs={rs:.4f} Eha={e:.4f} Eev={e*HA:.3f} EF={ef:.2f} B={b_gpa:.1f} V={vol:.2f} 4|E|={4*abs(e)*HA:.3f} Ecoh={-ecoh if ecoh>0 else ecoh:.3f} as 4|E|-I={4*abs(e)*HA - i_sum:.3f}")

    # global bound
    kin = 0.3 * (9 * math.pi / 4) ** (2 / 3)
    ex = (3 / (4 * math.pi)) * (9 * math.pi / 4) ** (1 / 3) + 1.79175 * (4 ** (2 / 3)) / 2
    print("kin", kin, "ex", ex, "1.5 rc2", 1.5 * 1.0776**2, 1.5 * 1.1877**2, 1.5 * 1.060**2)

    a = 5.43102e-10
    n = 8 / a**3
    masses_u = (0.9223 * 27.976926534 + 0.0467 * 28.976494664 + 0.0310 * 29.973770137)
    m_kg = masses_u * cd.u_amu
    rho = n * m_kg
    vm = cd.n_a / n * 1e6  # cm^3/mol
    eta_pack = math.pi * math.sqrt(3) / 16
    # r_s from volume per valence electron: 8 atoms * 4 e = 32
    vol_e = a**3 / 32
    rs = (vol_e / (4 / 3 * math.pi)) ** (1 / 3)
    print(f"n={n:.6e} rho={rho:.2f} Vm={vm:.4f} pack={eta_pack*100:.4f}% rs_m={rs*1e12:.2f} pm rs_a0={rs/A0:.4f}")
    d_bond = math.sqrt(3) / 4 * 5.43102
    print("bond A", d_bond)
    print("angle deg", math.degrees(math.acos(-1 / 3)))

    # rigid rotor Si2 and SiH4
    # B(cm^-1) = h / (8 π² c I)
    def B_cm(mu_kg: float, r_m: float) -> float:
        I = mu_kg * r_m**2
        return cd.h_planck / (8 * math.pi**2 * cd.c_light * I) / 100

    m28 = masses["28"][0] * cd.me  # nuclear mass approx? paper uses atomic mass for rotor
    # Paper: reduced mass m_28Si / 2. Use atomic mass in u.
    m_atom = 27.976926534 * cd.u_amu
    print("Be X", B_cm(m_atom / 2, 2.246e-10))
    print("Be D", B_cm(m_atom / 2, 2.155e-10))
    m_h = 1.00782503224 * cd.u_amu  # may not be in data; use proton? check
    # Use u * 1.007825032 from typical CODATA if not present
    print("mp", cd.mp)

    # overlaps
    r_x = 2.246e-10 / A0
    r_d = 2.155e-10 / A0
    print("R a0", r_x, r_d)
    for label, r, z3s, z3p in (
        ("X", r_x, 1.5695, 1.2474),
        ("D", r_d, 1.5695, 1.2474),
        ("avg", r_x, 1.408, 1.408),
    ):
        print(
            label,
            "3s", overlap3s(z3s * r),
            "3ps", -overlap3p_sig(z3p * r),
            "3pp", overlap3p_pi(z3p * r),
        )
    print("core", overlap1s((219 / 16) * r_x), overlap2s(5.5635 * r_x), -overlap2p_sig(4.9302 * r_x))

    # zeta check
    print("zeta 3s", math.sqrt(14) / 2.3840, "3p", math.sqrt(14) / 2.9996)


if __name__ == "__main__":
    main()
