"""Lab checks for dst-014 / dst-015 before the Silicon and Phosphorus Lean modules.

Constitutive inputs are CODATA 2018 from data/codata2018.toml. Nuclear masses use the
paper's atomic masses and total electronic binding energies. Chord sums use the closed
forms stated for the Oh rhombic dodecahedron and the D12h / D13h bipyramids.
"""

from __future__ import annotations

import math
from decimal import Decimal

import tomllib
from pathlib import Path

from calc.core import channel_null_radius

ROOT = Path(__file__).resolve().parents[1]
src = tomllib.loads((ROOT / "data" / "codata2018.toml").read_text())["input"]
me = Decimal(src["me"])
c = Decimal(src["c_light"])
alpha = Decimal(src["alpha"])
e = Decimal(src["e_charge"])
u = Decimal(src["u_amu"])
hbar = Decimal(src["hbar"])


def hartree_ev() -> Decimal:
    return alpha**2 * me * c**2 / e


def nucleus(mass_u: str, z: int, bind_ev: str) -> None:
    m_at = Decimal(mass_u)
    bind = Decimal(bind_ev)
    mass = m_at * u - z * me + bind * e / c**2
    ratio = mass / me
    eta = 1 / (1 + me / mass)
    ha = hartree_ev() * eta
    ry = ha / 2
    print(f"Z={z} M/me={ratio:.6f} eta={eta:.10f} Ha={ha:.6f} Ry={ry:.6f}")


def chords_oh() -> float:
    s3 = math.sqrt(3)
    terms = [
        (24, math.sqrt(2 - 2 / s3)),
        (12, 2 / s3),
        (12, math.sqrt(2)),
        (12, 2 * math.sqrt(2 / 3)),
        (24, math.sqrt(2 + 2 / s3)),
        (7, 2.0),
    ]
    assert sum(m for m, _ in terms) == 91
    total = sum(m / d for m, d in terms)
    print(f"Oh sum 1/d={total:.7f} C_far={total / 14:.5f} paper 69.3423784 / 4.95303")
    return total


def bipyramid(n_eq: int, z: int) -> None:
    # Two poles plus a regular n_eq-gon. Pole-pole: 1 chord of length 2.
    # Pole-equator: 2*n_eq chords of length sqrt(2).
    # Equatorial step j=1..n_eq//2-1: n_eq chords; diameter: n_eq/2 chords of length 2.
    total_m = 1 + 2 * n_eq
    inv = 1 / 2 + (2 * n_eq) / math.sqrt(2)
    for j in range(1, n_eq // 2):
        length = 2 * math.sin(j * math.pi / n_eq)
        mult = n_eq
        total_m += mult
        inv += mult / length
    total_m += n_eq // 2
    inv += (n_eq // 2) / 2
    pairs = z * (z - 1) // 2
    print(
        f"D_{n_eq}h pairs={total_m} (C({z},2)={pairs}) "
        f"sum={inv:.7f} C_far={inv / z:.5f}"
    )


def screened(z: int) -> None:
    zeta = z - Decimal(5) / 16
    energy = -(zeta**2)
    print(f"Z={z} zeta={zeta} = {float(zeta):.7f} E1={energy} = {float(energy):.6f}")


def dirac_1s(eta: float, z: int) -> float:
    za = z * float(alpha)
    mc2 = float(me * c**2 / e) * eta
    return mc2 * (1 - math.sqrt(1 - za**2))


def scale_and_temple(eta: float, ry: float, z: int) -> None:
    z3 = z**3
    d1 = 8 * z3 * ry * (float(alpha) * eta)
    d2 = (2 / 3) * z3 * ry * (float(alpha) * eta)
    d1r = 8 * z3 * ry * (float(alpha) ** 2 * eta)
    d2r = (2 / 3) * z3 * ry * (float(alpha) ** 2 * eta)
    lam_q = 2.609104e-26
    print(f"Z={z} dE1s lC={d1:.2f} split={d2:.3f} rcl={d1r:.4f} {d2r:.4f}")
    print(f"  lQ dE1s={8 * z3 * ry * lam_q * eta:.3e}")
    p = 1 - 5 * math.exp(-2)
    b = (z**2) * ry
    for name, w in (("lC", 2 * z * eta * float(alpha)), ("rcl", 2 * z * eta * float(alpha) ** 2)):
        pw = p * w
        lb = b * (pw - p * (1 - p) * w**2 / (0.75 - pw))
        print(f"  temple {name}: pw={pw:.6e} lb={lb:.4f}")
    mc2 = float(me * c**2 / e)
    eta_hs = math.pi * z * float(alpha) / 2
    hs = -mc2 * (1 - math.sqrt(1 - eta_hs**2))
    print(f"  4/(Z alpha)={4 / (z * float(alpha)):.4f} HS={hs:.2f} N*HS/1000={z * hs / 1000:.3f}")
    a0 = float(hbar / (me * c * alpha))
    print(f"  a_pm={(a0 * 1e12 / eta) / z:.5f} E1s={-(z**2) * ry:.5f}")
    print(f"  alpha_h={9 / (2 * z**4):.6e} alpha_core={9 / (float(Decimal(z) - Decimal(5) / 16) ** 4):.6e}")


def main() -> None:
    print("hartree", hartree_ev())
    print("r_null/ell", channel_null_radius(1.0, 0))
    print("-- Si --")
    nucleus("27.976926534", 14, "7888.52232")
    nucleus("28.976494664", 14, "7888.52232")
    nucleus("29.973770137", 14, "7888.52232")
    print("-- P --")
    nucleus("30.9737619977", 15, "9305.78962")
    chords_oh()
    bipyramid(12, 14)
    bipyramid(13, 15)
    screened(14)
    screened(15)
    # eta / Ry filled after the prints above; recompute floats for the brackets.
    for label, mass_u, z, bind, paper_b in (
        ("Si28", "27.976926534", 14, "7888.52232", 2673.658269),
        ("P31", "30.9737619977", 15, "9305.78962", 3070.451632),
    ):
        mass = Decimal(mass_u) * u - z * me + Decimal(bind) * e / c**2
        eta = float(1 / (1 + me / mass))
        ha = float(hartree_ev()) * eta
        print(label, "Dirac", dirac_1s(eta, z), "paper", paper_b)
        scale_and_temple(eta, ha / 2, z)


if __name__ == "__main__":
    main()
