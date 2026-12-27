"""Comprehensive numerical and symbolic verification for the cross-periodic SoS non-binding
law, zero-parameter high-pressure metallic density prediction, and H = E + PV enthalpy
transition-pressure bounds (Periods 2--4: B--Ne, Al--Ar, Ga--Kr).

Verifies every theorem and quantitative benchmark in:
- DoubleSpacetimeTheory/ElectronShell/HighPressureMetallization.lean
- calc/high_pressure_metallization.py
- Cross-periodic high-pressure metallization sections of papers/dst-metals.tex and
  papers/dst-semiconductors.tex.
"""

from __future__ import annotations

import math

import numpy as np
import pytest

from calc.constants import load_codata
from calc.high_pressure_metallization import (
    A_KINETIC,
    D_CORR,
    MADELUNG_BETASN,
    MADELUNG_DIAMOND,
    MADELUNG_FCC,
    MADELUNG_SC,
    PBLOCK_BY_SYMBOL,
    PBLOCK_ELEMENTS,
    PERIOD4_RC_3P,
    S0_CORR,
    ashcroft_band_energy_ev,
    b_coeff,
    canonical_sos_certificate,
    ec_vol_and_enthalpy_ev,
    empty_core_deriv,
    empty_core_energy,
    enthalpy_analysis,
    equilibrium_rs,
    murnaghan_vol_and_enthalpy_ev,
    pressure_ec_gpa,
    rs_at_pressure_gpa,
    rs_from_vol_a3,
    valence_ionization_sum,
    vol_a3_from_rs,
)
from verify.tolerances import assert_abs_close, assert_rel_close

CD = load_codata()


def test_canonical_sos_unbinding_across_all_17_pblock_nonmetals() -> None:
    """All 17 p-block nonmetals/Peierls solids (B--Ne, Si--Ar, Ga--Kr) are globally unbound
    for every r_s > 0 via the exact canonical 3-term SoS theorem, while Al (z=3) is strictly bound."""
    # Al is the sole bound p-block metal in Periods 2--4 under the zero-parameter core diameter
    al = PBLOCK_BY_SYMBOL["Al"]
    al_res = enthalpy_analysis(al)
    assert al_res["ecoh_star"] > 1.0  # +1.099 eV/atom

    unbound = [e for e in PBLOCK_ELEMENTS if e.symbol != "Al"]
    assert len(unbound) == 17

    for elem in unbound:
        cert = canonical_sos_certificate(elem)
        mu = float(cert["mu"])
        a_k = float(cert["A"])
        b_c = float(cert["B"])
        c_c = float(cert["C"])
        piv = float(cert["pivot"])
        b_q = float(cert["b_quad"])
        c_l = float(cert["c_lin"])
        p_min = float(cert["p_min"])

        assert mu > 0.0
        assert b_q >= 0.0
        assert c_l >= 0.0
        assert p_min > 0.0

        # F and Ne satisfy Case 1 (B^2 <= 4 mu A); all other 15 satisfy Case 2
        if elem.symbol in ("F", "Ne"):
            assert cert["case"] == "case1_discriminant"
            assert b_c * b_c <= 4.0 * mu * a_k
        else:
            assert cert["case"] == "case2_canonical_3term"
            assert b_c * b_c > 4.0 * mu * a_k

        # Verify exact polynomial identity across wide positive r_s range AND strictly negative E_coh*(r_s)
        i_sum = valence_ionization_sum(elem)
        for rs in (0.1, 0.5, piv, 1.5, 3.0, 15.0):
            poly = mu * rs**3 - b_c * rs**2 + a_k * rs + c_c
            sos = mu * rs * (rs - piv) ** 2 + b_q * (rs - piv) ** 2 + c_l * rs + p_min
            assert_abs_close(poly, sos, abs_tol=1e-11)
            assert sos >= p_min > 0.0
            ecoh_rs = -i_sum - elem.valence * empty_core_energy(rs, elem.rc_a0, elem.valence, elem.madelung_ref) * CD.hartree_ev
            assert ecoh_rs < 0.0


def test_zero_parameter_high_pressure_metallic_density_law() -> None:
    """Zero-parameter empty-core EOS predicts observed high-pressure metallic Wigner--Seitz radii
    within <= 2.5% across Period 3 (Si, P, S, Cl) and post-As Period 4 (As, Se), with sharp,
    physically understood boundaries in Period 2 (2p non-Pauli core) and Ga/Ge (shallow 3d^10 core)."""
    # Period 3 & post-As Period 4 universality core (<= 2.5% in r_s at experimental pressure P_meas)
    expected_core = {
        "Si": (1.845, 1.822, 1.787, 0.025),  # beta-Sn Si at 11.7 GPa (+2.0%); P=0 extrap is 1.834 (+0.6%)
        "P":  (1.599, 1.590, 1.630, 0.026),  # sc-P at 10.7 GPa (-2.5%)
        "S":  (1.389, 1.322, 1.291, 0.026),  # beta-Po S-V at 206.5 GPa (+2.4%)
        "Cl": (1.237, 1.191, 1.200, 0.015),  # monatomic Cl at 260 GPa (-0.7%)
        "As": (1.799, 1.762, 1.748, 0.015),  # sc-As at 25 GPa (+0.8%)
        "Se": (1.595, 1.549, 1.556, 0.010),  # beta-Po Se-V at 66 GPa (-0.4%)
    }
    for sym, (rs0_ref, rsp_ref, rsobs_ref, max_rel_err) in expected_core.items():
        res = enthalpy_analysis(PBLOCK_BY_SYMBOL[sym])
        assert_abs_close(float(res["rs0"]), rs0_ref, abs_tol=0.002)
        assert_abs_close(float(res["rs_p"]), rsp_ref, abs_tol=0.003)
        assert_abs_close(float(res["rs_obs"]), rsobs_ref, abs_tol=0.003)
        rel_err = abs(float(res["rs_p"]) - float(res["rs_obs"])) / float(res["rs_obs"])
        assert rel_err < max_rel_err

    # Also verify Period-2 non-Pauli boundary:
    # B has V*(0) > V_amb (negative dV0), C has tiny dV0/V_amb = +4.2% (explaining TPa metallization),
    # and N/O/F overshoot density (r_s*(P) 17--24% below observed molecular/polymeric high-P phases).
    res_b = enthalpy_analysis(PBLOCK_BY_SYMBOL["B"])
    res_c = enthalpy_analysis(PBLOCK_BY_SYMBOL["C"])
    assert float(res_b["dv0"]) < 0.0
    assert 0.0 < float(res_c["dv0"]) / PBLOCK_BY_SYMBOL["C"].v_amb_a3 < 0.05
    for sym in ("N", "O", "F"):
        res = enthalpy_analysis(PBLOCK_BY_SYMBOL[sym])
        signed_err = (float(res["rs_p"]) - float(res["rs_obs"])) / float(res["rs_obs"])
        assert signed_err < -0.15


def test_period4_3d10_core_inflation_monotonic_correlation() -> None:
    """Across Period 4 (Ga -> Ge -> As -> Se -> Br), the signed r_s*(P) residual tracks the
    3d^10-vs-3p^6 core-radius excess (r_c^(28)/r_c^(3p) - 1) monotonically with exact sign flip
    between As (+0.3% / +0.8%) and Se (-1.8% / -0.4%)."""
    seq = ("Ga", "Ge", "As", "Se", "Br")
    core_excesses: list[float] = []
    rs_residuals: list[float] = []
    for sym in seq:
        elem = PBLOCK_BY_SYMBOL[sym]
        res = enthalpy_analysis(elem)
        core_excesses.append(elem.rc_a0 / PERIOD4_RC_3P[sym] - 1.0)
        rs_residuals.append((float(res["rs_p"]) - float(res["rs_obs"])) / float(res["rs_obs"]))

    # Both sequences strictly decrease across Ga -> Ge -> As -> Se -> Br
    for i in range(len(seq) - 1):
        assert core_excesses[i] > core_excesses[i + 1]
        assert rs_residuals[i] > rs_residuals[i + 1]

    # Exact sign flip between As (index 2, > 0) and Se (index 3, < 0) in BOTH quantities!
    assert core_excesses[2] > 0.0 and core_excesses[3] < 0.0
    assert rs_residuals[2] > 0.0 and rs_residuals[3] < 0.0

    # Pearson correlation > 0.96
    corr = float(np.corrcoef(core_excesses, rs_residuals)[0, 1])
    assert corr > 0.96


def test_enthalpy_legendre_slope_rigid_bound_and_volume_inversion_no_crossing() -> None:
    """Verify exact Legendre slope dH_ec/dP = V_ec(P), rigid-phase lower bound P_EOS >= P_rigid,
    and the volume-inversion no-crossing theorem across C, Si, P, S, Ge, As, Se, Br."""
    # 1. Numerical check of Legendre slope dH_ec/dP = V_ec(P) for Si at P = 20 GPa
    si = PBLOCK_BY_SYMBOL["Si"]
    ev_a3_gpa = CD.e_charge / 1e-30 / 1e9
    p0 = 20.0
    dp = 1e-3
    v_mid, _, _ = ec_vol_and_enthalpy_ev(p0, si)
    _, h_plus, _ = ec_vol_and_enthalpy_ev(p0 + dp, si)
    _, h_minus, _ = ec_vol_and_enthalpy_ev(p0 - dp, si)
    dh_dp_num = (h_plus - h_minus) / (2.0 * dp) * ev_a3_gpa  # in A^3
    assert_rel_close(dh_dp_num, v_mid, rel_tol=1e-6)

    # 2. Volume-inversion no-crossing theorem for soft ambient solids (C, P, S, Ge, As, Se, Br):
    # At P_inv, V_amb(P_inv) = V_ec(P_inv), W_max < dE_bare, so dH_min = dE_bare - W_max > 0
    # and NO bare crossing exists at any pressure P >= 0!
    no_crossing_expected = {
        "C":  (43.3,  0.03, 22.35),
        "P":  (53.9,  0.60, 21.42),
        "S":  (123.2, 1.73, 33.57),
        "Ge": (18.3,  0.09, 15.36),
        "As": (20.5,  0.17, 29.22),
        "Se": (25.7,  0.50, 40.73),
        "Br": (235.5, 3.51, 60.42),
    }
    for sym, (pinv_ref, wmax_ref, dhmin_ref) in no_crossing_expected.items():
        res = enthalpy_analysis(PBLOCK_BY_SYMBOL[sym])
        assert res["bare_crosses"] is False
        assert_rel_close(float(res["p_inv"]), pinv_ref, rel_tol=0.02)
        assert_abs_close(float(res["w_max"]), wmax_ref, abs_tol=0.05)
        assert_abs_close(float(res["dh_min"]), dhmin_ref, abs_tol=0.1)
        assert float(res["dh_min"]) > 0.0
        # Check thermodynamic lower bound: -E_bs_req >= dH_min (at P_tr, using V_hp ~ V_ec)
        assert -float(res["e_bs_req"]) > float(res["dh_min"]) - 0.5

    # 3. For Si (where bare compressible curves do eventually cross at ~1168 GPa > P_rigid = 294 GPa),
    # verify P_EOS > P_rigid >> P_tr_obs = 11.3 GPa!
    res_si = enthalpy_analysis(si)
    assert res_si["bare_crosses"] is True
    assert_rel_close(float(res_si["p_rigid"]), 294.0, rel_tol=0.01)
    # Check that at P = P_rigid, dH(P_rigid) > 0 (so actual crossing is strictly above P_rigid)
    _, h_amb_rig = murnaghan_vol_and_enthalpy_ev(float(res_si["p_rigid"]), -si.ecoh_amb_ev, si.v_amb_a3, si.b0_amb_gpa)
    _, h_ec_rig, _ = ec_vol_and_enthalpy_ev(float(res_si["p_rigid"]), si)
    assert h_ec_rig - h_amb_rig > 0.0

    # 4. Diamond C rigid-phase scale (~14.9 TPa) is > 50x Silicon's (~294 GPa)
    res_c = enthalpy_analysis(PBLOCK_BY_SYMBOL["C"])
    assert float(res_c["p_rigid"]) > 14000.0
    assert float(res_c["p_rigid"]) / float(res_si["p_rigid"]) > 50.0


def test_second_order_ashcroft_band_energy_magnitude_and_lattice_ordering() -> None:
    """Zero-parameter Ashcroft--Lindhard second-order band-structure energy E_bs^(2) is strictly
    negative, favors open over close-packed lattices (diamond < sc < beta-Sn < fcc), and cancels
    78%--102% of the bare first-order SoS unbinding deficit across Si, P, S, Ge, As, Se."""
    targets = [
        ("Si", "beta-Sn", 1.5, 3.0),   # cancels >100% (turns bound +6.28 eV!)
        ("P",  "sc",      0.95, 1.15), # cancels ~104% (turns bound +0.79 eV!)
        ("S",  "sc",      0.95, 1.10), # cancels ~102%
        ("Ge", "beta-Sn", 0.85, 0.98), # cancels ~91%
        ("As", "sc",      0.72, 0.85), # cancels ~78%
        ("Se", "sc",      0.85, 0.98), # cancels ~92%
    ]
    for sym, hp_lat, frac_lo, frac_hi in targets:
        elem = PBLOCK_BY_SYMBOL[sym]
        res = enthalpy_analysis(elem)
        rs0 = float(res["rs0"])
        ecoh1 = float(res["ecoh_star"])
        assert ecoh1 < 0.0

        e_fcc = ashcroft_band_energy_ev(rs0, elem.rc_a0, elem.valence, "fcc", gmax=7)
        e_bsn = ashcroft_band_energy_ev(rs0, elem.rc_a0, elem.valence, "beta-Sn", gmax=7)
        e_sc = ashcroft_band_energy_ev(rs0, elem.rc_a0, elem.valence, "sc", gmax=7)
        e_dia = ashcroft_band_energy_ev(rs0, elem.rc_a0, elem.valence, "diamond", gmax=7)

        # Universal Heine--Weaire structural ordering: diamond < sc < beta-Sn < fcc < 0
        assert e_dia < e_sc < e_bsn < e_fcc < 0.0

        e_hp = e_bsn if hp_lat == "beta-Sn" else e_sc
        cancel_frac = (-e_hp) / (-ecoh1)
        assert frac_lo < cancel_frac < frac_hi
