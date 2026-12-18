"""Closed-form and numerical checks for papers/atoms/dst-009fluorine.tex.

Algebraic identities live in the Fluorine Lean modules. This file recomputes
the scale table, nine-charge polyhedra, Dirac and Hylleraas witnesses, and
the Mulliken / London closed forms printed in the paper. NIST ionization
energies are read from data/, not retyped as proofs.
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
)
from verify.tolerances import assert_abs_close

CD = load_codata()
HA = CD.hartree_ev
A0 = CD.a0
NIST = load_nist()
Z = 9


def _f19() -> tuple[float, float, float, float]:
    # The paper's total electronic binding. ``data/nist/f.toml`` stores I1, EA, and I9 only.
    return bare_nucleus(CD, 18.998403163, Z, 2715.89135)


def _prism(height: float) -> list[tuple[int, float]]:
    radius = math.sqrt(1.0 - height * height)
    return [
        (6, math.sqrt(3.0) * radius),
        (3, math.sqrt(3.0)),
        (3, 2 * height),
        (6, math.sqrt(3.0 + height * height)),
        (12, math.sqrt(2.0 - radius)),
        (6, math.sqrt(2.0 + 2 * radius)),
    ]


def test_f19_mass_and_scale_table() -> None:
    ratio, eta, _, ry = _f19()
    assert_abs_close(ratio, 34622.98, abs_tol=0.005)
    assert_abs_close(eta, 0.9999711183, abs_tol=5e-11)
    assert_abs_close(A0 * 1e12 / (eta * Z), 5.87992, abs_tol=5e-6)
    assert_abs_close(-81 * ry, -1102.02931, abs_tol=5e-6)
    assert_abs_close(channel_null_radius(1.0, 0), 0.545772, abs_tol=5e-7)
    assert_abs_close(channel_null_radius(CD.ell_q, 0), 7.54e-37, abs_tol=0.01e-37)
    assert 60.90 < 4 / (Z * CD.alpha) < 60.91
    d1, split = hydrogenic_shifts(ry, eta, Z, CD.alpha)
    assert_abs_close(d1, 579.00, abs_tol=0.005)
    assert_abs_close(split, 48.250, abs_tol=5e-4)
    d1, split = hydrogenic_shifts(ry, eta, Z, CD.alpha**2)
    assert_abs_close(d1, 4.2252, abs_tol=5e-5)
    assert_abs_close(split, 0.35210, abs_tol=5e-6)
    d1, split = hydrogenic_shifts(ry, eta, Z, CD.lambda_q)
    assert_abs_close(d1, 2.07e-21, abs_tol=0.01e-21)
    assert_abs_close(split, 1.73e-22, abs_tol=0.01e-22)

    for ell, printed in ((CD.alpha, 40.92), (CD.alpha**2, 0.3412)):
        _, lower = comparison_lower(81 * ry, Z, eta, ell)
        assert_abs_close(lower, printed, abs_tol=0.005 if ell == CD.alpha else 5e-5)


def test_nine_charge_signed_well_table() -> None:
    height = golden_min(lambda h: coulomb_groups(_prism(h)), 0.55, 0.85)
    assert_abs_close(height, 0.7036484, abs_tol=5e-7)
    specs = {"D3h": _prism(height), "D7h": bipyramid_chords(7)}
    expected = {
        "D3h": (2.86222, 1.11692, 1.26831, -11.58872, 2.541),
        "D7h": (2.94809, 1.11025, 0.96344, -11.59554, 2.635),
    }
    for name, chords in specs.items():
        assert sum(mult for mult, _ in chords) == 36
        root, energy, curv, short = breathing_groups(chords, Z)
        c_exp, x_exp, d_exp, v_exp, c2_exp = expected[name]
        assert_abs_close(coulomb_groups(chords) / Z, c_exp, abs_tol=5e-6)
        assert_abs_close(root, x_exp, abs_tol=5e-6)
        assert_abs_close(short, d_exp, abs_tol=5e-6)
        assert_abs_close(energy, v_exp, abs_tol=5e-6)
        assert_abs_close(curv, c2_exp, abs_tol=0.001)
        assert short > channel_null_radius(1.0, 0)
    diff = lambda radius: energy_groups(radius, specs["D3h"], Z) - energy_groups(
        radius, specs["D7h"], Z
    )
    assert_abs_close(brent(diff, 1.30, 1.50), 1.38050, abs_tol=5e-5)
    assert_abs_close(diff(3.0), -0.04177, abs_tol=5e-6)
    assert_abs_close(diff(1.12), 0.00670, abs_tol=5e-6)


def test_dirac_doublet_hylleraas_and_mulliken() -> None:
    ratio, eta, _, _ = _f19()
    b1 = dirac_binding(CD, Z, eta, 1, 0.5)
    b2s = dirac_binding(CD, Z, eta, 2, 0.5)
    b2p = dirac_binding(CD, Z, eta, 2, 1.5)
    hc = hc_ev_nm(CD)
    assert_abs_close(b1, 1103.22025, abs_tol=5e-6)
    assert_abs_close(b1 - NIST["F_I9"].value, 0.10272, abs_tol=1e-5)
    assert_abs_close(b2s, 275.87953, abs_tol=5e-6)
    assert_abs_close(b2p, 275.58164, abs_tol=5e-6)
    assert_abs_close(b2s - b2p, 0.29789, abs_tol=5e-6)
    assert_abs_close(hc / (b1 - b2s), 1.49859, abs_tol=5e-6)
    assert_abs_close(hc / (b1 - b2p), 1.49805, abs_tol=5e-6)

    assert_abs_close(-19321 / 256, -75.472656, abs_tol=5e-7)
    i_one = (75.472656 - 40.5) * HA
    i_six = (75.530576 - 40.5) * HA
    mp = (1.101 / ratio) * HA * 1000
    assert_abs_close(i_one, 951.654, abs_tol=0.001)
    assert_abs_close(i_six, 953.231, abs_tol=0.001)
    assert_abs_close(mp, 0.865, abs_tol=0.001)
    assert_abs_close(i_six * eta - mp / 1000, 953.202, abs_tol=0.001)
    i1 = NIST["F_I1"].value
    ea = NIST["F_EA"].value
    assert_abs_close((i1 + ea) / 2, 10.412, abs_tol=0.001)
    assert_abs_close((i1 - ea) / 2, 7.011, abs_tol=0.001)
    assert_abs_close(0.75 * 3.74**2 * (i1 / HA), 6.72, abs_tol=0.01)
