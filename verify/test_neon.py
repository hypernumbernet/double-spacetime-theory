"""Closed-form and numerical checks for papers/atoms/dst-010neon.tex.

Algebraic identities live in the Neon Lean modules. This file recomputes the
scale table, ten-charge polyhedra, Dirac and Hylleraas witnesses, the secular
singlet, and the refractivity / London formulas printed in the paper. NIST
ionization energies are read from data/, not retyped as proofs.
"""

from __future__ import annotations

import math

from calc.constants import load_codata, load_nist
from calc.core import channel_null_radius
from verify.signed_channel import (
    bare_nucleus,
    bipyramid_chords,
    breathing_groups,
    brent,
    comparison_lower,
    coulomb_groups,
    dirac_binding,
    energy_groups,
    golden_min,
    hc_ev_nm,
    hydrogenic_shifts,
    secular_lower,
    secular_upper,
)
from verify.tolerances import assert_abs_close

CD = load_codata()
HA = CD.hartree_ev
A0 = CD.a0
NIST = load_nist()
Z = 10


def _binding() -> float:
    return sum(NIST[f"Ne_I{stage}"].value for stage in range(1, 11))


def _ne(mass_u: float) -> tuple[float, float, float, float]:
    return bare_nucleus(CD, mass_u, Z, _binding())


def _d4d(height: float) -> list[tuple[int, float]]:
    radius = math.sqrt(1.0 - height * height)
    return [
        (1, 2.0),
        (8, math.sqrt(2 * (1 - height))),
        (8, math.sqrt(2 * (1 + height))),
        (8, math.sqrt(2.0) * radius),
        (4, 2 * radius),
        (8, math.sqrt(2 + 2 * height**2 - math.sqrt(2) * radius**2)),
        (8, math.sqrt(2 + 2 * height**2 + math.sqrt(2) * radius**2)),
    ]


def _d5d(height: float) -> list[tuple[int, float]]:
    radius = math.sqrt(1.0 - height * height)
    chords = [(5, 2.0)]
    for step in (1, 2):
        chords.append((10, 2 * radius * math.sin(step * math.pi / 5)))
        angle = (2 * step - 1) * math.pi / 5
        chords.append((10, math.sqrt(2 + 2 * height**2 - 2 * radius**2 * math.cos(angle))))
    return chords


def test_ne20_mass_and_scale_table() -> None:
    ratio, eta, ha, ry = _ne(19.9924401753)
    ratio21, eta21, _, _ = _ne(20.99384669)
    ratio22, eta22, _, _ = _ne(21.991385114)
    assert_abs_close(ratio, 36434.00, abs_tol=0.005)
    assert_abs_close(eta, 0.9999725539, abs_tol=5e-11)
    assert_abs_close(ha, 27.210639, abs_tol=5e-7)
    assert_abs_close(ratio21, 38259.45, abs_tol=0.005)
    assert_abs_close(eta21, 0.9999738633, abs_tol=5e-11)
    assert_abs_close(ratio22, 40077.85, abs_tol=0.005)
    assert_abs_close(eta22, 0.9999750492, abs_tol=5e-11)
    assert_abs_close(A0 * 1e12 / (eta * Z), 5.29192, abs_tol=5e-6)
    assert_abs_close(-100 * ry, -1360.53197, abs_tol=5e-6)
    assert_abs_close(channel_null_radius(1.0, 0), 0.545772, abs_tol=5e-7)
    assert_abs_close(2 / (5 * CD.alpha), 54.8144, abs_tol=5e-5)

    d1, split = hydrogenic_shifts(ry, eta, Z, CD.alpha)
    assert_abs_close(d1, 794.24, abs_tol=0.005)
    assert_abs_close(split, 66.187, abs_tol=5e-4)
    d1, split = hydrogenic_shifts(ry, eta, Z, CD.alpha**2)
    assert_abs_close(d1, 5.7959, abs_tol=5e-5)
    assert_abs_close(split, 0.48299, abs_tol=5e-6)
    d1, split = hydrogenic_shifts(ry, eta, Z, CD.lambda_q)
    assert_abs_close(d1, 2.84e-21, abs_tol=0.01e-21)
    assert_abs_close(split, 2.37e-22, abs_tol=0.01e-22)

    binding = 100 * ry
    for ell, printed_pw, printed_lb in (
        (CD.alpha, 0.04719, 55.18),
        (CD.alpha**2, 3.44e-4, 0.4680),
    ):
        pw, lower = comparison_lower(binding, Z, eta, ell)
        assert_abs_close(pw, printed_pw, abs_tol=5e-6 if ell == CD.alpha else 5e-7)
        assert_abs_close(lower, printed_lb, abs_tol=0.005 if ell == CD.alpha else 5e-5)


def test_ten_charge_signed_well_table() -> None:
    h4 = golden_min(lambda h: coulomb_groups(_d4d(h)), 0.30, 0.60)
    h5 = golden_min(lambda h: coulomb_groups(_d5d(h)), 0.40, 0.70)
    assert_abs_close(h4, 0.4226874, abs_tol=5e-7)
    assert_abs_close(h5, 0.5439306, abs_tol=5e-7)
    specs = {"D4d": _d4d(h4), "D5d": _d5d(h5), "D8h": bipyramid_chords(8)}
    expected = {
        "D4d": (3.27169, 1.11300, 1.19595, -14.16465, 3.130),
        "D5d": (3.29480, 1.11166, 1.09660, -14.16754, 3.162),
        "D8h": (3.42526, 1.10603, 0.84652, -14.17761, 3.304),
    }
    for name, chords in specs.items():
        assert sum(mult for mult, _ in chords) == 45
        root, energy, curv, short = breathing_groups(chords, Z)
        c_exp, x_exp, d_exp, v_exp, c2_exp = expected[name]
        assert_abs_close(coulomb_groups(chords) / Z, c_exp, abs_tol=5e-6)
        assert_abs_close(root, x_exp, abs_tol=5e-6)
        assert_abs_close(short, d_exp, abs_tol=5e-6)
        assert_abs_close(energy, v_exp, abs_tol=5e-6)
        assert_abs_close(curv, c2_exp, abs_tol=0.001)
        assert short > channel_null_radius(1.0, 0)
    crossings = {
        ("D4d", "D5d"): (1.48182, -0.01193, 0.00285),
        ("D4d", "D8h"): (1.42414, -0.07473, 0.01271),
        ("D5d", "D8h"): (1.41142, -0.06280, 0.00986),
    }
    for (left, right), (printed, at_3, at_112) in crossings.items():
        diff = lambda radius, left=left, right=right: (
            energy_groups(radius, specs[left], Z) - energy_groups(radius, specs[right], Z)
        )
        assert_abs_close(brent(diff, printed - 0.05, printed + 0.05), printed, abs_tol=5e-5)
        assert_abs_close(diff(3.0), at_3, abs_tol=5e-6)
        assert_abs_close(diff(1.12), at_112, abs_tol=5e-6)


def test_dirac_hylleraas_refractivity_and_dispersion() -> None:
    _, eta, _, _ = _ne(19.9924401753)
    _, eta22, _, _ = _ne(21.991385114)
    b1 = dirac_binding(CD, Z, eta, 1, 0.5)
    b1_22 = dirac_binding(CD, Z, eta22, 1, 0.5)
    b2s = dirac_binding(CD, Z, eta, 2, 0.5)
    b2p = dirac_binding(CD, Z, eta, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert_abs_close(b1, 1362.34806, abs_tol=5e-6)
    assert_abs_close(b1 - NIST["Ne_I10"].value, 0.14881, abs_tol=1e-5)
    assert_abs_close(b2s, 340.70060, abs_tol=5e-6)
    assert_abs_close(b2p, 340.24627, abs_tol=5e-6)
    assert_abs_close(b2s - b2p, 0.45433, abs_tol=5e-6)
    assert_abs_close(hc / (b1 - b2p), 1.21303, abs_tol=5e-6)
    assert_abs_close(hc / (b1 - b2s), 1.21357, abs_tol=5e-6)
    assert_abs_close((b1_22 - b1) * 1000, 3.400, abs_tol=0.001)

    ratio = _ne(19.9924401753)[0]
    assert_abs_close(-24025 / 256, -93.847656, abs_tol=5e-7)
    i_one = (93.847656 - 50.0) * HA
    i_six = (93.905694 - 50.0) * HA
    mp = (1.220 / ratio) * HA * 1000
    assert_abs_close(i_one, 1193.156, abs_tol=0.001)
    assert_abs_close(i_six, 1194.735, abs_tol=0.001)
    assert_abs_close(mp, 0.911, abs_tol=0.001)
    assert_abs_close(i_six * eta - mp / 1000, 1194.701, abs_tol=0.001)
    assert_abs_close(secular_upper(-375 / 4, -60.31914, 1.18146), -60.28384, abs_tol=5e-6)
    assert_abs_close(secular_lower(-110.05356, -108.45423, 0.22155), -110.18180, abs_tol=1e-5)

    moment = 9.378
    assert_abs_close((4 / (9 * Z)) * moment**2, 3.91, abs_tol=0.005)
    number = 101325 / (CD.k_b * 273.15)
    alpha = 2.6611
    assert_abs_close(number, 2.6868e25, abs_tol=0.0001e25)
    assert_abs_close(2 * math.pi * number * alpha * A0**3, 6.657e-5, abs_tol=5e-8)
    assert_abs_close(0.75 * alpha**2 * 0.79248, 4.209, abs_tol=0.001)
