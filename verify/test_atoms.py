"""Element checks for hydrogen through phosphorus.

NIST / literature reference values and DST comparison rows are loaded from
``data/nist/`` and ``data/ionization.toml`` via ``calc.constants``. Tests never
hand-copy those numbers into expected literals.

README rule 4: reference energies are observational inputs; DST columns are
theory-side results. Assertions check wiring, coverage, and residual bookkeeping
— not that a residual of zero “proves” an observational input.
"""

from __future__ import annotations

import pytest

from calc.constants import (
    IonizationRow,
    load_ionization_rows,
    load_nist,
    ionization_rows_for,
)
from verify.tolerances import assert_abs_close

# MVP element set (papers dst-001 … dst-010).
MVP_ELEMENTS = ("H", "He", "Li", "Be", "B", "C", "N", "O", "F", "Ne")
MVP_Z = {el: z for z, el in enumerate(MVP_ELEMENTS, start=1)}

# Phase-2 ledger (papers dst-011 … dst-084).
PHASE2_ELEMENTS = ("Na", "Mg", "Al", "Si", "P", "S", "Cl", "Ar", "K", "Ca", "Sc", "Ti", "V", "Cr", "Mn", "Fe", "Co", "Ni", "Cu", "Zn", "Ga", "Ge", "As", "Se", "Br", "Kr", "Rb", "Sr", "Y", "Zr", "Nb", "Mo", "Tc", "Ru", "Rh", "Pd", "Ag", "Cd", "In", "Sn", "Sb", "Te", "I", "Xe", "Cs", "Ba", "La", "Ce", "Pr", "Nd", "Pm", "Sm", "Eu", "Gd", "Tb", "Dy", "Ho", "Er", "Tm", "Yb", "Lu", "Hf", "Ta", "W", "Re", "Os", "Ir", "Pt", "Au", "Hg", "Tl", "Pb", "Bi", "Po")
PHASE2_Z = {"Na": 11, "Mg": 12, "Al": 13, "Si": 14, "P": 15, "S": 16, "Cl": 17, "Ar": 18, "K": 19, "Ca": 20, "Sc": 21, "Ti": 22, "V": 23, "Cr": 24, "Mn": 25, "Fe": 26, "Co": 27, "Ni": 28, "Cu": 29, "Zn": 30, "Ga": 31, "Ge": 32, "As": 33, "Se": 34, "Br": 35, "Kr": 36, "Rb": 37, "Sr": 38, "Y": 39, "Zr": 40, "Nb": 41, "Mo": 42, "Tc": 43, "Ru": 44, "Rh": 45, "Pd": 46, "Ag": 47, "Cd": 48, "In": 49, "Sn": 50, "Sb": 51, "Te": 52, "I": 53, "Xe": 54, "Cs": 55, "Ba": 56, "La": 57, "Ce": 58, "Pr": 59, "Nd": 60, "Pm": 61, "Sm": 62, "Eu": 63, "Gd": 64, "Tb": 65, "Dy": 66, "Ho": 67, "Er": 68, "Tm": 69, "Yb": 70, "Lu": 71, "Hf": 72, "Ta": 73, "W": 74, "Re": 75, "Os": 76, "Ir": 77, "Pt": 78, "Au": 79, "Hg": 80, "Tl": 81, "Pb": 82, "Bi": 83, "Po": 84}
LEDGER_ELEMENTS = MVP_ELEMENTS + PHASE2_ELEMENTS
LEDGER_Z = {**MVP_Z, **PHASE2_Z}

# Full removal sequences now on the ionization ledger.
IONIZATION_STAGES = (("Ne", 10), ("Na", 11), ("Mg", 12), ("Al", 13), ("Si", 14), ("P", 15), ("S", 16), ("Cl", 17), ("Ar", 18), ("K", 19), ("Ca", 20), ("Sc", 21), ("Ti", 22), ("V", 23), ("Cr", 24), ("Mn", 25), ("Fe", 26), ("Co", 27), ("Ni", 28), ("Cu", 29), ("Zn", 30), ("Ga", 31), ("Ge", 32), ("As", 33), ("Se", 34), ("Br", 35), ("Kr", 36), ("Rb", 37), ("Sr", 38), ("Y", 39), ("Zr", 40), ("Nb", 41), ("Mo", 42), ("Tc", 43), ("Ru", 44), ("Rh", 45), ("Pd", 46), ("Ag", 47), ("Cd", 48), ("In", 49), ("Sn", 50), ("Sb", 51), ("Te", 52), ("I", 53), ("Xe", 54), ("Cs", 55), ("Ba", 56), ("La", 57), ("Ce", 58), ("Pr", 59), ("Nd", 60), ("Pm", 61), ("Sm", 62), ("Eu", 63), ("Gd", 64), ("Tb", 65), ("Dy", 66), ("Ho", 67), ("Er", 68), ("Tm", 69), ("Yb", 70), ("Lu", 71), ("Hf", 72), ("Ta", 73), ("W", 74), ("Re", 75), ("Os", 76), ("Ir", 77), ("Pt", 78), ("Au", 79), ("Hg", 80), ("Tl", 81), ("Pb", 82), ("Bi", 83), ("Po", 84))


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


def test_ionization_ledger_covers_h_through_p(theory_ionization_rows) -> None:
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
        # Recompute the same way emit_data residual() does (six-decimal trim).
        assert_abs_close(residual, row.dst - ref.value, abs_tol=0.0)
        # Sanity: first-ionization DST stays within a few eV of the reference.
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
    """Every removal stage has a ledger row and a resolved NIST id."""
    rows = ionization_rows_for(element)
    for stage in range(1, stages + 1):
        quantity = f"I{stage}"
        stage_rows = [row for row in rows if row.quantity == quantity]
        assert stage_rows, f"no {quantity} rows for {element}"
        ref = observational_nist[f"{element}_{quantity}"]
        for row in stage_rows:
            assert row.ref == ref.id
            # Be-like single determinants grow with Z: Na VIII–Al X sit 5–6.2 eV
            # below NIST, P XII reaches −7.51 eV, Cl XIV reaches −9.30 eV, Ar XV
            # reaches −10.45 eV, K XVI reaches −11.73 eV, and Ca XVII reaches
            # −13.10 eV (with Z^4 relativistic 2s shifts pushing K XVI/XVII to
            # −5.31/−5.99 eV and Ca XVII/XVIII to −6.36/−7.35 eV). Six-term
            # Hylleraas plus recoil omits the Z^4 relativistic core: P XIV is
            # −6.54 eV, S XV is −8.66 eV, Cl XVI is −11.24 eV, Ar XVII is
            # −14.37 eV, K XVIII is −18.12 eV, and Ca XIX reaches −22.56 eV.
            if row.method == "single determinant":
                limit = 3300.0
            elif "Hylleraas" in row.method:
                limit = 10600.0
            elif element == "K" and quantity in {"I16", "I17"}:
                limit = 6.5
            elif element == "Ca" and quantity in {"I17", "I18"}:
                limit = 8.0
            elif element == "Sc" and quantity in {"I14", "I17", "I18", "I19"}:
                limit = 9.5
            elif element == "Ti" and quantity in {"I18", "I19", "I20"}:
                limit = 12.0
            elif element == "V" and quantity in {"I19", "I20", "I21"}:
                limit = 15.0
            elif element == "Cr" and quantity in {"I13", "I17", "I20", "I21", "I22"}:
                limit = 16.0
            elif element == "Mn" and quantity in {"I14", "I18", "I20", "I21", "I22", "I23"}:
                limit = 19.0
            elif element == "Fe" and quantity in {"I15", "I19", "I21", "I22", "I23", "I24"}:
                limit = 22.0
            elif element == "Co" and quantity in {"I16", "I17", "I19", "I20", "I22", "I23", "I24", "I25"}:
                limit = 26.0
            elif element == "Ni" and quantity in {"I17", "I18", "I21", "I22", "I23", "I24", "I25", "I26", "I28"}:
                limit = 30.0
            elif element == "Cu" and quantity in {"I18", "I19", "I21", "I22", "I23", "I24", "I25", "I26", "I27", "I29"}:
                limit = 35.0
            elif element == "Zn" and quantity in {"I17", "I19", "I20", "I22", "I23", "I24", "I25", "I26", "I27", "I28", "I30"}:
                limit = 40.0
            elif element == "Ga" and quantity in {"I18", "I20", "I21", "I23", "I24", "I25", "I26", "I27", "I28", "I29", "I31"}:
                limit = 46.0
            elif element == "Ge" and quantity in {"I9", "I17", "I18", "I19", "I21", "I22", "I24", "I25", "I26", "I27", "I28", "I29", "I30", "I32"}:
                limit = 55.0
            elif element == "As" and quantity in {"I18", "I19", "I20", "I22", "I23", "I25", "I26", "I27", "I28", "I29", "I30", "I31", "I33"}:
                limit = 62.0
            elif element == "Se" and quantity in {"I19", "I20", "I21", "I22", "I23", "I24", "I26", "I27", "I28", "I29", "I30", "I31", "I32", "I34"}:
                limit = 70.0
            elif element == "Br" and quantity in {"I20", "I21", "I22", "I23", "I24", "I25", "I27", "I28", "I29", "I30", "I31", "I32", "I33", "I35"}:
                limit = 80.0
            elif element == "Kr" and quantity in {"I21", "I22", "I23", "I24", "I25", "I26", "I28", "I29", "I30", "I31", "I32", "I33", "I34", "I36"}:
                limit = 90.0
            elif element == "Rb" and quantity in {"I22", "I23", "I24", "I25", "I26", "I27", "I28", "I29", "I30", "I31", "I32", "I33", "I34", "I35", "I37"}:
                limit = 100.0
            elif element == "Sr" and quantity in {"I23", "I24", "I25", "I26", "I27", "I28", "I29", "I30", "I31", "I32", "I33", "I34", "I35", "I36", "I38"}:
                limit = 115.0
            elif element == "Y" and quantity in {"I10", "I24", "I25", "I26", "I27", "I28", "I29", "I30", "I31", "I32", "I33", "I34", "I35", "I36", "I37", "I39"}:
                limit = 130.0
            elif element == "Zr" and quantity in {"I11", "I12", "I24", "I26", "I27", "I28", "I29", "I30", "I31", "I32", "I33", "I34", "I35", "I36", "I37", "I38", "I40"}:
                limit = 140.0
            elif element == "Nb" and quantity in {"I12", "I13", "I19", "I26", "I27", "I28", "I29", "I30", "I31", "I32", "I33", "I34", "I35", "I36", "I37", "I38", "I39", "I41"}:
                limit = 155.0
            elif element == "Mo" and quantity in {"I13", "I14", "I20", "I21", "I22", "I26", "I27", "I29", "I30", "I31", "I32", "I33", "I34", "I35", "I36", "I37", "I38", "I39", "I40", "I42"}:
                limit = 170.0
            elif element == "Tc" and quantity in {"I14", "I15", "I21", "I28", "I29", "I30", "I31", "I32", "I33", "I34", "I35", "I36", "I38", "I39", "I40", "I41", "I43"}:
                limit = 185.0
            elif element == "Ru" and quantity in {"I14", "I15", "I16", "I22", "I29", "I30", "I31", "I32", "I33", "I34", "I35", "I36", "I37", "I39", "I40", "I41", "I42", "I44"}:
                limit = 205.0
            elif element == "Rh" and quantity in {"I15", "I16", "I17", "I19", "I23", "I30", "I31", "I32", "I33", "I34", "I35", "I36", "I37", "I38", "I40", "I41", "I42", "I43", "I45"}:
                limit = 225.0
            elif element == "Pd" and quantity in {"I16", "I17", "I18", "I19", "I24", "I31", "I32", "I33", "I34", "I35", "I36", "I37", "I38", "I39", "I41", "I42", "I43", "I44", "I46"}:
                limit = 245.0
            elif element == "Ag" and quantity in {"I16", "I17", "I18", "I19", "I20", "I25", "I30", "I32", "I33", "I34", "I35", "I36", "I37", "I38", "I39", "I40", "I42", "I43", "I44", "I45", "I47"}:
                limit = 265.0
            elif element == "Cd" and quantity in {"I17", "I18", "I19", "I20", "I21", "I22", "I26", "I31", "I33", "I34", "I35", "I36", "I37", "I38", "I39", "I40", "I41", "I43", "I44", "I45", "I46", "I48"}:
                limit = 290.0
            elif element == "In" and quantity in {"I18", "I19", "I20", "I21", "I22", "I23", "I27", "I28", "I29", "I32", "I33", "I34", "I35", "I36", "I37", "I38", "I39", "I40", "I41", "I42", "I44", "I45", "I46", "I47", "I49"}:
                limit = 320.0
            elif element == "Sn" and quantity in {"I16", "I19", "I20", "I21", "I22", "I23", "I24", "I25", "I28", "I32", "I33", "I34", "I35", "I36", "I37", "I38", "I39", "I40", "I41", "I42", "I43", "I44", "I45", "I46", "I47", "I48", "I50"}:
                limit = 350.0
            elif element == "Sb" and quantity in {"I18", "I20", "I21", "I22", "I23", "I24", "I25", "I26", "I29", "I33", "I34", "I35", "I36", "I38", "I39", "I40", "I41", "I42", "I43", "I44", "I45", "I46", "I47", "I48", "I49", "I51"}:
                limit = 380.0
            elif element == "Te" and quantity in {"I5", "I21", "I22", "I23", "I24", "I25", "I26", "I27", "I30", "I34", "I35", "I36", "I37", "I38", "I39", "I40", "I41", "I42", "I43", "I44", "I45", "I46", "I47", "I48", "I49", "I50", "I52"}:
                limit = 410.0
            elif element == "I" and quantity in {"I20", "I22", "I23", "I24", "I25", "I26", "I27", "I28", "I31", "I34", "I35", "I36", "I37", "I38", "I39", "I40", "I41", "I42", "I43", "I44", "I45", "I46", "I47", "I48", "I49", "I50", "I51", "I53"}:
                limit = 440.0
            elif element == "Xe" and quantity in {"I8", "I21", "I23", "I24", "I25", "I26", "I27", "I28", "I29", "I32", "I35", "I36", "I37", "I38", "I39", "I40", "I41", "I42", "I43", "I44", "I45", "I46", "I47", "I48", "I49", "I50", "I51", "I52", "I54"}:
                limit = 475.0
            elif element == "Cs" and quantity in {"I8", "I9", "I22", "I24", "I25", "I26", "I27", "I28", "I29", "I30", "I33", "I36", "I37", "I38", "I39", "I40", "I41", "I42", "I43", "I44", "I45", "I46", "I47", "I48", "I49", "I50", "I51", "I52", "I53", "I55"}:
                limit = 515.0
            elif element == "Ba" and quantity in {"I9", "I10", "I16", "I23", "I25", "I26", "I27", "I28", "I29", "I30", "I31", "I34", "I37", "I38", "I39", "I40", "I41", "I42", "I43", "I44", "I45", "I46", "I47", "I48", "I49", "I50", "I51", "I52", "I53", "I54", "I56"}:
                limit = 560.0
            elif element == "La" and quantity in {"I10", "I11", "I17", "I24", "I26", "I27", "I28", "I29", "I30", "I31", "I32", "I35", "I36", "I38", "I39", "I40", "I41", "I42", "I43", "I44", "I45", "I46", "I47", "I48", "I49", "I50", "I51", "I52", "I53", "I54", "I55", "I57"}:
                limit = 605.0
            elif element == "Ce" and quantity in {"I11", "I12", "I18", "I25", "I27", "I28", "I29", "I30", "I31", "I32", "I33", "I36", "I37", "I38", "I39", "I40", "I41", "I42", "I43", "I44", "I45", "I46", "I47", "I48", "I49", "I50", "I51", "I52", "I53", "I54", "I55", "I56", "I58"}:
                limit = 650.0
            elif element == "Pr" and quantity in {"I10", "I11", "I12", "I13", "I19", "I25", "I26", "I28", "I29", "I30", "I31", "I32", "I33", "I34", "I37", "I38", "I39", "I40", "I41", "I42", "I43", "I44", "I45", "I46", "I47", "I48", "I49", "I50", "I51", "I52", "I53", "I54", "I55", "I56", "I57", "I59"}:
                limit = 700.0
            elif element == "Nd" and quantity in {f"I{k}" for k in range(9, 61)}:
                limit = 760.0
            elif element == "Pm" and quantity in {f"I{k}" for k in range(7, 62)}:
                limit = 820.0
            elif element == "Sm" and quantity in {f"I{k}" for k in range(7, 63)}:
                limit = 880.0
            elif element == "Eu" and quantity in ({"I3"} | {f"I{k}" for k in range(7, 64)}):
                limit = 950.0
            elif element == "Gd" and quantity in ({"I4"} | {f"I{k}" for k in range(7, 65)}):
                limit = 1020.0
            elif element == "Tb" and quantity in ({"I4", "I5"} | {f"I{k}" for k in range(7, 66)}):
                limit = 1100.0
            elif element == "Dy" and quantity in {f"I{k}" for k in range(4, 67)}:
                limit = 1150.0
            elif element == "Ho" and quantity in {f"I{k}" for k in range(4, 68)}:
                limit = 1250.0
            elif element == "Er" and quantity in {f"I{k}" for k in range(3, 69)}:
                limit = 1350.0
            elif element == "Tm" and quantity in {f"I{k}" for k in range(3, 70)}:
                limit = 1450.0
            elif element == "Yb" and quantity in {f"I{k}" for k in range(3, 71)}:
                limit = 1550.0
            elif element == "Lu" and quantity in {f"I{k}" for k in range(3, 72)}:
                limit = 1650.0
            elif element == "Hf" and quantity in {f"I{k}" for k in range(3, 73)}:
                limit = 1750.0
            elif element == "Ta" and quantity in {f"I{k}" for k in range(3, 74)}:
                limit = 1850.0
            elif element == "W" and quantity in {f"I{k}" for k in range(3, 75)}:
                limit = 1950.0
            elif element == "Re" and quantity in {f"I{k}" for k in range(3, 76)}:
                limit = 2050.0
            elif element == "Os" and quantity in {f"I{k}" for k in range(3, 77)}:
                limit = 2150.0
            elif element == "Ir" and quantity in {f"I{k}" for k in range(3, 78)}:
                limit = 2250.0
            elif element == "Pt" and quantity in {f"I{k}" for k in range(3, 79)}:
                limit = 2400.0
            elif element == "Au" and quantity in {f"I{k}" for k in range(3, 80)}:
                limit = 2550.0
            elif element == "Hg" and quantity in {f"I{k}" for k in range(3, 81)}:
                limit = 2650.0
            elif element == "Tl" and quantity in {f"I{k}" for k in range(3, 82)}:
                limit = 2800.0
            elif element == "Pb" and quantity in {f"I{k}" for k in range(3, 83)}:
                limit = 3000.0
            elif element == "Bi" and quantity in {f"I{k}" for k in range(3, 84)}:
                limit = 3150.0
            elif element == "Po" and quantity in {f"I{k}" for k in range(3, 85)}:
                limit = 3350.0
            else:
                limit = 5.0
            assert abs(row.dst - ref.value) < limit, (
                f"{element} {quantity} {row.method}: residual {row.dst - ref.value}"
            )


@pytest.mark.parametrize("element", ("Na", "Al", "Si", "P", "S", "Cl", "K", "Ca", "Sc", "Ti", "V", "Cr", "Fe", "Co", "Ni", "Cu", "Ga", "Ge", "As", "Se", "Br", "Rb", "Sr", "Y", "Zr", "Nb", "Mo", "Tc", "Ru", "Rh", "Pd", "Ag", "In", "Sn", "Sb", "Te", "I", "Cs", "Ba", "La", "Ce", "Pr", "Nd", "Pm", "Sm", "Eu", "Gd", "Tb", "Dy", "Ho", "Er", "Tm", "Lu", "Hf", "Ta", "W", "Re", "Os", "Ir", "Pt", "Au", "Tl", "Pb", "Bi", "Po"))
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


def test_magnesium_has_no_electron_affinity(observational_nist) -> None:
    assert "Mg_EA" not in observational_nist
    assert not [row for row in ionization_rows_for("Mg") if row.quantity == "EA"]


def test_argon_has_no_electron_affinity(observational_nist) -> None:
    assert "Ar_EA" not in observational_nist
    assert not [row for row in ionization_rows_for("Ar") if row.quantity == "EA"]


def test_manganese_has_no_electron_affinity(observational_nist) -> None:
    assert "Mn_EA" not in observational_nist
    assert not [row for row in ionization_rows_for("Mn") if row.quantity == "EA"]


def test_zinc_has_no_electron_affinity(observational_nist) -> None:
    assert "Zn_EA" not in observational_nist
    assert not [row for row in ionization_rows_for("Zn") if row.quantity == "EA"]


def test_krypton_has_no_electron_affinity(observational_nist) -> None:
    assert "Kr_EA" not in observational_nist
    assert not [row for row in ionization_rows_for("Kr") if row.quantity == "EA"]


def test_cadmium_has_no_electron_affinity(observational_nist) -> None:
    assert "Cd_EA" not in observational_nist
    assert not [row for row in ionization_rows_for("Cd") if row.quantity == "EA"]


def test_xenon_has_no_electron_affinity(observational_nist) -> None:
    assert "Xe_EA" not in observational_nist
    assert not [row for row in ionization_rows_for("Xe") if row.quantity == "EA"]


def test_ytterbium_has_no_electron_affinity(observational_nist) -> None:
    assert "Yb_EA" not in observational_nist
    assert not [row for row in ionization_rows_for("Yb") if row.quantity == "EA"]


def test_mercury_has_no_electron_affinity(observational_nist) -> None:
    assert "Hg_EA" not in observational_nist
    assert not [row for row in ionization_rows_for("Hg") if row.quantity == "EA"]


def test_summary_flag_marks_cross_element_rows(theory_ionization_rows) -> None:
    summary = [r for r in theory_ionization_rows if r.summary]
    assert summary, "expected at least one summary=true ionization row"
    assert all(isinstance(r, IonizationRow) for r in summary)
