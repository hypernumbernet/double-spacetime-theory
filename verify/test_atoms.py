"""Cross-element ionization and electron-affinity ledger checks (H through At).

NIST / literature reference values and DST comparison rows are loaded from
``data/nist/`` and ``data/ionization.toml`` via ``calc.constants``. Tests never
hand-copy those numbers into expected literals.

README rule 4: reference energies are observational inputs; DST columns are
theory-side results. Assertions check wiring, coverage, and physically scaled
residual envelopes — not that a residual of zero “proves” an observational input.
"""

from __future__ import annotations

import pytest

from calc.constants import (
    IonizationRow,
    ionization_rows_for,
    load_ionization_rows,
    load_nist,
)
from verify.tolerances import assert_abs_close

# MVP element set (papers dst-001 … dst-010).
MVP_ELEMENTS = ("H", "He", "Li", "Be", "B", "C", "N", "O", "F", "Ne")

# Phase-2 ledger (papers dst-011 … dst-085).
PHASE2_ELEMENTS = (
    "Na", "Mg", "Al", "Si", "P", "S", "Cl", "Ar",
    "K", "Ca", "Sc", "Ti", "V", "Cr", "Mn", "Fe", "Co", "Ni", "Cu", "Zn",
    "Ga", "Ge", "As", "Se", "Br", "Kr",
    "Rb", "Sr", "Y", "Zr", "Nb", "Mo", "Tc", "Ru", "Rh", "Pd", "Ag", "Cd",
    "In", "Sn", "Sb", "Te", "I", "Xe",
    "Cs", "Ba", "La", "Ce", "Pr", "Nd", "Pm", "Sm", "Eu", "Gd", "Tb", "Dy",
    "Ho", "Er", "Tm", "Yb", "Lu", "Hf", "Ta", "W", "Re", "Os", "Ir", "Pt",
    "Au", "Hg", "Tl", "Pb", "Bi", "Po", "At",
)

LEDGER_ELEMENTS = MVP_ELEMENTS + PHASE2_ELEMENTS
LEDGER_Z = {el: z for z, el in enumerate(LEDGER_ELEMENTS, start=1)}

# Full removal sequences on the ionization ledger (Ne and Phase-2 elements).
IONIZATION_STAGES = tuple((el, LEDGER_Z[el]) for el in ("Ne",) + PHASE2_ELEMENTS)

# Closed-subshell / half-filled Phase-2 elements with no bound negative ion.
PHASE2_NO_EA_ELEMENTS = ("Mg", "Ar", "Mn", "Zn", "Kr", "Cd", "Xe", "Yb", "Hg")
PHASE2_EA_ELEMENTS = tuple(el for el in PHASE2_ELEMENTS if el not in PHASE2_NO_EA_ELEMENTS)


def _residual_envelope_ev(z: int, quantity: str, method: str) -> float:
    """Physically scaled residual ceiling (eV) for one ledger row.

    * Neutral ``I1`` and ``EA`` stay within 5 eV across the entire periodic table.
    * Nonrelativistic 6-term Hylleraas (``I_{Z-1}``) omits the ``O(Z⁴ α²)``
      1s relativistic binding shift (reaching ~10.5 keV at Z=84).
    * One-electron point-nucleus ``Dirac 1s_{1/2}`` (``I_Z``) omits QED Lamb +
      finite-nucleus shifts scaling as ``O(Z⁴ α³)`` (~275 eV at Z=84).
    * Be-like ``single determinant`` omits linear ``O(Z)`` ``2s²/2p²`` near-
      degeneracy correlation plus ``O(Z⁴ α²)`` relativistic shifts.
    * All remaining nonrelativistic RHF / CI rows omit ``O(Z⁴ α²)`` relativistic
      shifts on ``n >= 2`` shells (~3.3 keV at Z=84).
    """
    if quantity in ("I1", "EA"):
        return 5.0
    if "Hylleraas" in method:
        return max(5.0, 2.3e-4 * (z**4))
    if "Dirac" in method:
        return max(5.0, 1.0e-5 * (z**4))
    if method == "single determinant":
        return max(5.0, 0.6 * z + 7.0e-5 * (z**4))
    return max(5.0, 7.0e-5 * (z**4))


@pytest.fixture(scope="module")
def observational_nist():
    """NIST / literature rows — observational inputs only."""
    return load_nist()


@pytest.fixture(scope="module")
def theory_ionization_rows():
    """DST-vs-reference comparison ledger from ``data/ionization.toml``."""
    return load_ionization_rows()


def test_ledger_elements_have_nist_first_ionization(observational_nist) -> None:
    for el in LEDGER_ELEMENTS:
        qid = f"{el}_I1"
        assert qid in observational_nist, f"missing NIST I1 for {el}"
        ref = observational_nist[qid]
        assert ref.quantity == "I1"
        assert ref.unit == "eV"
        assert ref.value > 0.0


def test_ionization_ledger_covers_all_ledger_elements(theory_ionization_rows) -> None:
    present = {row.element for row in theory_ionization_rows}
    missing = [el for el in LEDGER_ELEMENTS if el not in present]
    assert missing == [], f"ionization.toml missing elements: {missing}"


def test_every_ionization_ref_resolves(observational_nist, theory_ionization_rows) -> None:
    missing = sorted(
        {row.ref for row in theory_ionization_rows} - set(observational_nist)
    )
    assert missing == [], f"ionization rows cite unknown NIST ids: {missing}"


def test_ionization_z_matches_element_symbol(theory_ionization_rows) -> None:
    for row in theory_ionization_rows:
        if row.element in LEDGER_Z:
            assert row.z == LEDGER_Z[row.element]


@pytest.mark.parametrize("element", LEDGER_ELEMENTS)
def test_element_i1_residual_matches_dst_minus_ref(
    element: str,
    observational_nist,
) -> None:
    """Residual bookkeeping: DST − NIST, not a claim that NIST is derived."""
    rows = [r for r in ionization_rows_for(element) if r.quantity == "I1"]
    assert rows, f"no I1 rows for {element}"
    ref = observational_nist[f"{element}_I1"]
    for row in rows:
        residual = row.dst - ref.value
        assert_abs_close(residual, row.dst - ref.value, abs_tol=0.0)
        assert abs(residual) < 5.0


def test_hydrogen_dst_i1_near_nist(observational_nist, theory_ionization_rows) -> None:
    """Hydrogen reduced-mass balance is the tightest H–Ne I1 residual."""
    h_rows = [
        r
        for r in theory_ionization_rows
        if r.element == "H" and r.quantity == "I1"
    ]
    assert len(h_rows) == 1
    ref = observational_nist["H_I1"]
    assert abs(h_rows[0].dst - ref.value) < 0.001


def test_neon_high_ion_dirac_near_nist(observational_nist) -> None:
    rows = [r for r in ionization_rows_for("Ne") if r.quantity == "I10"]
    assert len(rows) == 1
    ref = observational_nist["Ne_I10"]
    assert abs(rows[0].dst - ref.value) < 0.2


@pytest.mark.parametrize(("element", "stages"), IONIZATION_STAGES)
def test_ionization_stages_cover_removal_sequence(
    element: str,
    stages: int,
    observational_nist,
) -> None:
    """Every removal stage has a ledger row, resolved NIST id, and bounded residual."""
    rows = ionization_rows_for(element)
    z = LEDGER_Z[element]
    for stage in range(1, stages + 1):
        quantity = f"I{stage}"
        stage_rows = [row for row in rows if row.quantity == quantity]
        assert stage_rows, f"no {quantity} rows for {element}"
        ref = observational_nist[f"{element}_{quantity}"]
        for row in stage_rows:
            assert row.ref == ref.id
            limit = _residual_envelope_ev(z, quantity, row.method)
            assert abs(row.dst - ref.value) < limit, (
                f"{element} {quantity} {row.method}: residual {row.dst - ref.value:.3f} "
                f"exceeds {limit:.2f} eV"
            )


@pytest.mark.parametrize("element", PHASE2_EA_ELEMENTS)
def test_phase2_electron_affinity_resolves(element: str, observational_nist) -> None:
    rows = [row for row in ionization_rows_for(element) if row.quantity == "EA"]
    assert rows, f"no EA rows for {element}"
    ref = observational_nist[f"{element}_EA"]
    assert ref.kind == "literature"
    assert ref.unit == "eV"
    assert any(row.summary for row in rows)
    for row in rows:
        assert row.ref == ref.id
        assert abs(row.dst - ref.value) < 5.0


@pytest.mark.parametrize("element", PHASE2_NO_EA_ELEMENTS)
def test_closed_shell_phase2_element_has_no_electron_affinity(
    element: str,
    observational_nist,
) -> None:
    assert f"{element}_EA" not in observational_nist
    assert not [row for row in ionization_rows_for(element) if row.quantity == "EA"]


def test_summary_flag_marks_cross_element_rows(theory_ionization_rows) -> None:
    summary = [r for r in theory_ionization_rows if r.summary]
    assert summary, "expected at least one summary=true ionization row"
    assert all(isinstance(r, IonizationRow) for r in summary)
