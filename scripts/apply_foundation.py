#!/usr/bin/env python3
"""One-shot edit: point Lean and the atom papers at the shared foundation.

Safe to re-run: replacements are skipped when the new text is already present.
"""

from __future__ import annotations

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SHELL = ROOT / "DoubleSpacetimeTheory" / "ElectronShell"
ATOMS = ROOT / "papers" / "atoms"

LITERALS = {
    "9.1093837015e-31": "me",
    "1.67262192369e-27": "mp",
    "1.054571817e-34": "hbar",
    "6.62607015e-34": "hPlanck",
    "7.2973525693e-3": "alpha",
    "137.035999084": "alphaInv",
    "1.602176634e-19": "eCharge",
    "1.380649e-23": "kB",
    "6.02214076e23": "nA",
    "1.25663706212e-6": "mu0",
    "1.66053906660e-27": "uAmu",
    "13.618055": "nist_O_I1",
    "1.4611136": "nist_O_EA",
    "24.587387": "nist_He_I1",
    "54.417760": "nist_He_I2",
}

# NIST electron affinity in the oxygen paper is 1.46111; the Lean witness
# 1.4611136 is a tighter tabulation and is replaced only in Lean.
SKIP_GENERATED = {"Codata.lean", "Nist.lean", "HylleraasCoeffs.lean"}

ALIAS_RE = re.compile(
    r"^noncomputable abbrev (?P<name>(?:li|be|b|c|n|o|f)"
    r"(?:Me|Mp|Hbar|H|C|Alpha|E|KB|NA|Mu0|UAmu|A0|HaJ|HaInf|RyInf|HcNm|"
    r"CmToEv|RadRatePref|MuB|MuN)) : ℝ :=.*\n",
    re.M,
)

SHIFT = {
    "helium_ion_shift_coefficients": 2,
    "lithium_ion_shift_coefficients": 3,
    "beryllium_ion_shift_coefficients": 4,
    "boron_ion_shift_coefficients": 5,
    "carbon_ion_shift_coefficients": 6,
    "nitrogen_ion_shift_coefficients": 7,
    "oxygen_ion_shift_coefficients": 8,
    "fluorine_ion_shift_coefficients": 9,
}

WAVELENGTH = {
    "beWavelength_bounds": ("beHa9", "beHa9_bounds", "beHcNm"),
    "bWavelength_bounds": ("bHa11", "bHa11_bounds", "bHcNm"),
    "cWavelength_bounds": ("cHa12", "cHa12_bounds", "cHcNm"),
    "nWavelength_bounds": ("nHa14", "nHa14_bounds", "nHcNm"),
    "oWavelength_bounds": ("oHa16", "oHa16_bounds", "oHcNm"),
    "fWavelength_bounds": ("fHa19", "fHa19_bounds", "fHcNm"),
}

COEFF_NAMES = [
    "hyllCoeffs3",
    "hyllCoeffs6",
    "hyllCoeffsZ3",
    "hyllCoeffsZ4",
    "hyllCoeffsZ5",
    "hyllCoeffsZ6",
    "hyllCoeffsZ7",
    "hyllCoeffsZ8",
    "liHyllCoeffs3",
    "liHyllCoeffs6",
    "beHyllCoeffs3",
    "beHyllCoeffs6",
    "bHyllCoeffs3",
    "bHyllCoeffs6",
    "cHyllCoeffs3",
    "cHyllCoeffs6",
    "nHyllCoeffs3",
    "nHyllCoeffs6",
    "oHyllCoeffs3",
    "fHyllCoeffs3",
    "fHyllCoeffs6",
]

ADDENDA = {
    "dst-001hydrogen.tex": (
        "The radiative Lamb shift that accounts for the sub-meV residual of "
        r"\(E_{1s}\), and the nuclear-spin statistics of \(\mathrm{H}_{2}\), "
        "remain assumptions under investigation."
    ),
    "dst-002helium.tex": (
        r"The \(2^{3}P_{J}\) Breit fine structure, the \(^{3}\mathrm{He}\) nuclear moment, "
        r"and the shift from \(T_{\mathrm{BEC}}\) to \(T_{\lambda}\) remain assumptions under investigation."
    ),
    "dst-003lithium.tex": (
        r"Quantitative hyperfine constants of \(^{6}\mathrm{Li}\) and \(^{7}\mathrm{Li}\) beyond the valence Zeeman interval remain assumptions under investigation."
    ),
    "dst-004beryllium.tex": (
        r"No bound \(\mathrm{Be}^{-}\) is claimed. A channel that would bind it remains an assumption under investigation."
    ),
    "dst-005boron.tex": (
        r"The photodetachment value of \(\mathrm{EA}(\mathrm{B})\) is an observational input. The DST row states the residual against it."
    ),
    "dst-006carbon.tex": (
        r"Dynamical correlation beyond the \(2\times 2\) CI, and the diamond--graphite interlayer binding, remain assumptions under investigation."
    ),
    "dst-007nitrogen.tex": (
        r"The unbound \(\mathrm{N}^{-}\) resonance and the inversion barrier of \(\mathrm{NH}_{3}\) beyond the static pyramidal well remain assumptions under investigation."
    ),
    "dst-008oxygen.tex": (
        r"The radiative QED remainder that separates the correlated \(I_{1}\) from NIST, the \(^{17}\mathrm{O}\) hyperfine magnitude beyond the RHF cancellation, and the intermolecular binding of \(\alpha\text{-O}_{2}\) remain assumptions under investigation."
    ),
    "dst-009fluorine.tex": (
        r"Correlation that would close the double-zeta residuals of \(I_{1}\) and the electron affinity, and the \(\mathrm{F}_{2}\) bond beyond the single-configuration estimate, remain assumptions under investigation."
    ),
}

ADDENDA_JA = {
    "dst-001hydrogen-ja.tex": "\(E_{1s}\) の meV 未満の残差を埋める放射ラム・シフトと、\(\mathrm{H}_{2}\) の核スピン統計は、現在研究中の仮定である。",
    "dst-002helium-ja.tex": r"\(2^{3}P_{J}\) のブライト微細構造、\(^{3}\mathrm{He}\) の核磁気モーメント、および \(T_{\mathrm{BEC}}\) から \(T_{\lambda}\) へのずれは、現在研究中の仮定である。",
    "dst-003lithium-ja.tex": r"価電子ゼーマン間隔を超える \(^{6}\mathrm{Li}\) と \(^{7}\mathrm{Li}\) の超微細定数は、現在研究中の仮定である。",
    "dst-004beryllium-ja.tex": r"束縛された \(\mathrm{Be}^{-}\) は主張しない。それを束縛する経路は現在研究中の仮定である。",
    "dst-005boron-ja.tex": r"\(\mathrm{EA}(\mathrm{B})\) の光脱離値は観測入力である。DST の行はそれとの残差を述べる。",
    "dst-006carbon-ja.tex": r"\(2\times 2\) CI を超える動的相関と、ダイヤモンド--グラファイトの層間結合は、現在研究中の仮定である。",
    "dst-007nitrogen-ja.tex": r"非束縛の \(\mathrm{N}^{-}\) 共鳴と、静的なピラミッド井戸を超える \(\mathrm{NH}_{3}\) の反転障壁は、現在研究中の仮定である。",
}

Z_OF = {
    "001": (1, 1),
    "002": (2, 2),
    "003": (3, 3),
    "004": (4, 4),
    "005": (5, 5),
    "006": (6, 6),
    "007": (7, 7),
    "008": (8, 8),
    "009": (9, 9),
}
SLUG_OF = {
    "001": "h",
    "002": "he",
    "003": "li",
    "004": "be",
    "005": "b",
    "006": "c",
    "007": "n",
    "008": "o",
    "009": "f",
}


def ensure_import(text: str, line: str) -> str:
    if line in text:
        return text
    return line + "\n" + text


def replace_literals(text: str) -> str:
    for literal, name in LITERALS.items():
        text = re.sub(rf"(?<![\w.]){re.escape(literal)}(?![\w])", name, text)
    text = re.sub(r"(?<![\w.])299792458(?![\d])", "cLight", text)
    return text


def drop_alias_lines(text: str) -> str:
    text = ALIAS_RE.sub("", text)
    text = text.replace(
        "lemma liHcNm_bounds : (1239.84 : ℝ) < liHcNm ∧ liHcNm < 1239.85 := by norm_num\n",
        "",
    )
    return text


def replace_shift_theorems(text: str) -> str:
    for name, z in SHIFT.items():
        if f"theorem {name}" not in text:
            continue
        if f"ionShiftRatios ({z} : ℚ)" in text:
            continue
        pattern = re.compile(
            rf"theorem {name}\s*:.*?:=\s*by\s+norm_num\n",
            re.S,
        )
        repl = (
            f"theorem {name} :=\n"
            f"  ionShiftRatios ({z} : ℚ) (by norm_num)\n"
        )
        text, n = pattern.subn(repl, text, count=1)
        if n != 1:
            raise SystemExit(f"did not find {name}")
    return text


def replace_wavelength(text: str) -> str:
    for name, (ha, bounds, hc) in WAVELENGTH.items():
        marker = f"lemma {name} "
        start = text.find(marker)
        if start < 0:
            continue
        by_at = text.find(":= by", start)
        if by_at < 0:
            raise SystemExit(f"no proof for {name}")
        end = text.find("\n\n", by_at)
        if end < 0:
            raise SystemExit(f"no end for {name}")
        if "wavelength_bounds" in text[by_at:end]:
            continue
        proof = (
            ":=\n"
            f"  wavelength_bounds (ha := {ha}) (hc := {hc}) {bounds} hcNm_bounds\n"
            "    hpos hlo hhi hlam_lo h1 h2 (by norm_num) (by norm_num)"
        )
        text = text[:by_at] + proof + text[end:]
    return text


def drop_coeff_defs(text: str) -> str:
    for name in COEFF_NAMES:
        text = re.sub(
            rf"def {name} : List ℚ :=\n(?:  )?\[[^\]]*\]\n",
            "",
            text,
        )
        text = re.sub(
            rf"def {name} : List ℚ := \[[^\]]*\]\n",
            "",
            text,
        )
    return text


def patch_falpha(text: str) -> str:
    old = (
        "/-- Fine-structure conversion factor `α² R_∞` in `cm⁻¹` (CODATA 2022). -/\n"
        "noncomputable def fAlpha2RyCm : ℝ :=\n"
        "  (7.2973525643e-3 : ℝ) ^ 2 * (109737.31568157 : ℝ)\n"
    )
    # literals may already have been rewritten if this runs after replace_literals;
    # the 2022 alpha is NOT in the replacement map, so the original text remains
    # unless we match both.
    new = (
        "/-- Fine-structure conversion `α² R_∞` in `cm⁻¹`, CODATA 2018 (`alpha`, `rydbergCm`). -/\n"
        "noncomputable abbrev fAlpha2RyCm : ℝ := alpha ^ 2 * rydbergCm\n"
    )
    if old not in text:
        old_spaced = old.replace("  (", "    (")
        if old_spaced in text:
            old = old_spaced
        else:
            text2, n = re.subn(
                r"/-- Fine-structure conversion factor `α² R_∞` in `cm⁻¹` \(CODATA 2022\)\. -/\n"
                r"noncomputable def fAlpha2RyCm : ℝ :=\n"
                r"\s+\(7\.2973525643e-3 : ℝ\) \^ 2 \* \(109737\.31568157 : ℝ\)\n",
                new,
                text,
                count=1,
            )
            if n != 1 and "rydbergCm" not in text:
                raise SystemExit("fAlpha2RyCm not found")
            text = text2
    else:
        text = text.replace(old, new, 1)
    text = text.replace(
        "dsimp only [fAlpha2RyCm, fHyperfineFactorMHz]",
        "dsimp only [fAlpha2RyCm, alpha, rydbergCm, fHyperfineFactorMHz]",
    )
    return text


def patch_lean_file(path: Path) -> None:
    text = path.read_text()
    original = text
    if path.name == "ForceAndGroove.lean":
        text = ensure_import(text, "import DoubleSpacetimeTheory.ElectronShell.Nist")
        text = ensure_import(text, "import DoubleSpacetimeTheory.ElectronShell.ShellCalculus")
    if path.name == "GrooveExclusion.lean":
        text = ensure_import(text, "import DoubleSpacetimeTheory.ElectronShell.Codata")
    if path.name == "HeliumSpectrum.lean":
        text = ensure_import(text, "import DoubleSpacetimeTheory.ElectronShell.HylleraasCoeffs")
    text = replace_literals(text)
    text = drop_alias_lines(text)
    text = replace_shift_theorems(text)
    text = replace_wavelength(text)
    text = drop_coeff_defs(text)
    if path.name == "FluorineResponse.lean":
        text = patch_falpha(text)
    if text != original:
        path.write_text(text)


def brace_end(text: str, open_at: int) -> int:
    depth = 0
    i = open_at
    while i < len(text):
        if text[i] == "{":
            depth += 1
        elif text[i] == "}":
            depth -= 1
            if depth == 0:
                return i
        i += 1
    raise SystemExit("unbalanced braces")


def replace_preamble(text: str) -> str:
    if text.startswith("\\input{common/preamble}"):
        return text
    end = text.find("\\newcolumntype{R}")
    if end < 0:
        raise SystemExit("preamble marker missing")
    end = text.find("\n", end)
    return "\\input{common/preamble}\n" + text[end + 1 :]


def insert_groove(text: str, z: int, n: int) -> str:
    call = f"\\GrooveExclusion{{{z}}}{{{n}}}"
    if call in text:
        return text
    for label in ("\\label{sec:exclusion}", "\\label{sec:kinetic-exclusion}"):
        at = text.find(label)
        if at >= 0:
            line_end = text.find("\n", at)
            return text[: line_end + 1] + "\n" + call + "\n" + text[line_end + 1 :]
    raise SystemExit("exclusion label missing")


def replace_caption_before(text: str, label: str, caption: str) -> str:
    at = text.find(label)
    if at < 0:
        return text
    cap = text.rfind("\\caption{", 0, at)
    if cap < 0:
        return text
    end = brace_end(text, cap + len("\\caption"))
    return text[: cap + len("\\caption{")] + caption + text[end:]


def replace_tabular_after(text: str, label: str, replacement: str) -> str:
    at = text.find(label)
    if at < 0:
        raise SystemExit(f"missing {label}")
    start = text.find("\\begin{tabular}", at)
    end = text.find("\\end{tabular}", start)
    if start < 0 or end < 0:
        raise SystemExit(f"tabular missing after {label}")
    end = end + len("\\end{tabular}")
    return text[:start] + replacement + text[end:]


def replace_ledger(text: str, addendum: str, paragraph: str) -> str:
    if "\\input{common/assumptions}" in text:
        return text
    at = text.find("\\label{tab:ledger}")
    if at < 0:
        raise SystemExit("ledger missing")
    begin = text.rfind("\\begin{table}", 0, at)
    end = text.find("\\end{table}", at)
    if begin < 0 or end < 0:
        raise SystemExit("ledger table bounds missing")
    end = end + len("\\end{table}")
    block = (
        "\\input{common/assumptions}\n\n"
        f"\\paragraph{{{paragraph}}}\n"
        f"{addendum}\n"
    )
    return text[:begin] + block + text[end:]


def claim_language(text: str, japanese: bool) -> str:
    if japanese:
        text = re.sub(
            r"(電荷時空長(?:(?!を選択する).){0,120})を選択する",
            r"\1を、現在研究中の仮定として採用する",
            text,
        )
        text = text.replace(
            "定常量子状態としては選ばず",
            "定常量子状態としては Herbst--Salpeter 下界により排除し",
        )
        text = text.replace(
            "定常量子状態としては選ばない",
            "定常量子状態としては Herbst--Salpeter 下界により排除する",
        )
        text = text.replace("を定常量子状態から区別し", "を定常量子状態から排除し")
        text = text.replace("定常量子状態からは区別される", "定常量子状態からは Herbst--Salpeter 下界によって排除される")
        return text
    text = text.replace(
        "selecting DST's parameter-free",
        "adopting as an assumption under investigation DST's parameter-free",
    )
    text = text.replace(
        "select DST's parameter-free",
        "adopt as an assumption under investigation DST's parameter-free",
    )
    text = text.replace(
        "the comparison does not select, as a stationary quantum state,",
        "the Herbst--Salpeter bound excludes, as a stationary quantum state,",
    )
    text = text.replace(
        "the comparison does not select classical",
        "the Herbst--Salpeter bound excludes classical",
    )
    text = text.replace(
        "the kinetic comparison does not select",
        "the Herbst--Salpeter bound excludes",
    )
    text = text.replace(
        "keeps it distinct from the stationary quantum state",
        "excludes it as the stationary quantum state",
    )
    text = text.replace(
        "kept distinct from the stationary quantum state",
        "excluded as the stationary quantum state",
    )
    text = text.replace(
        "kept distinct from stationary quantum states",
        "excluded as stationary quantum states",
    )
    text = text.replace(
        "rather than an external import or the output of an equal-time Faraday boost",
        "The Fokker kernel is an assumption under investigation: an input, not a consequence of the equal-time reduction",
    )
    return text


def patch_paper(path: Path) -> None:
    text = path.read_text()
    japanese = path.parent.name == "japanese"
    number = path.name[4:7]
    text = replace_preamble(text)
    text = claim_language(text, japanese)
    z, n = Z_OF[number]
    text = insert_groove(text, z, n)
    slug = SLUG_OF[number]
    if japanese:
        ion = f"\\input{{../common/ionization/{slug}-ja.tex}}"
        caption = (
            "系列共通の列によるイオン化エネルギーと電子親和力。"
            "列は原子番号、イオン、DST の値、出典付きの参照値、残差（DST から参照値を引いた値）、計算法である。"
        )
        paragraph = "この元素に残る境界。"
        addendum = ADDENDA_JA[path.name]
    else:
        ion = f"\\input{{common/ionization/{slug}.tex}}"
        caption = (
            "Ionization energies and electron affinities on the series columns: "
            "nuclear charge, ion, DST value, reference with source, residual "
            "(DST minus reference), and method."
        )
        paragraph = "Element-specific boundaries."
        addendum = ADDENDA[path.name]
    if "\\label{tab:energies}" in text:
        text = replace_caption_before(text, "\\label{tab:energies}", caption)
        text = replace_tabular_after(text, "\\label{tab:energies}", ion)
    elif "\\label{tab:H-spectrum}" in text and ion not in text:
        at = text.find("\\label{tab:H-spectrum}")
        end = text.find("\\end{table}", at)
        end = end + len("\\end{table}")
        extra = (
            "\n\n\\begin{table}[ht]\n\\centering\n"
            f"\\caption{{{caption}}}\n"
            "\\label{tab:energies}\n"
            f"{ion}\n"
            "\\end{table}\n"
        )
        text = text[:end] + extra + text[end:]
    text = replace_ledger(text, addendum, paragraph)
    path.write_text(text)


def patch_root_and_readme() -> None:
    root = ROOT / "DoubleSpacetimeTheory.lean"
    text = root.read_text()
    for line in (
        "import DoubleSpacetimeTheory.ElectronShell.Codata",
        "import DoubleSpacetimeTheory.ElectronShell.Nist",
        "import DoubleSpacetimeTheory.ElectronShell.ShellCalculus",
        "import DoubleSpacetimeTheory.ElectronShell.HylleraasCoeffs",
    ):
        if line not in text:
            text = text.replace(
                "import DoubleSpacetimeTheory.ElectronShell.ForceAndGroove\n",
                line + "\nimport DoubleSpacetimeTheory.ElectronShell.ForceAndGroove\n",
            )
    root.write_text(text)
    readme = ROOT / "README.md"
    doc = readme.read_text()
    bullet = (
        "   - CODATA 2018 の定数、NIST および文献の参照値、イオン化エネルギーと電子親和力の結果行、"
        "Hylleraas 係数は `data/` だけを編集する。`python3 scripts/emit_data.py` が Lean と TeX を生成する。"
        "生成物は手で直さない。`python3 scripts/emit_data.py --check` で再生成との一致を確認する。\n"
    )
    anchor = "   - 理論の数式・数値・命題を更新した場合は、対応する英語論文と日本語論文の対"
    if "data/` だけを編集する" not in doc:
        doc = doc.replace(anchor, bullet + anchor)
    readme.write_text(doc)


def main() -> None:
    for path in sorted(SHELL.glob("*.lean")):
        if path.name in SKIP_GENERATED:
            continue
        patch_lean_file(path)
    for path in sorted(ATOMS.glob("dst-00*.tex")):
        patch_paper(path)
    for path in sorted((ATOMS / "japanese").glob("dst-00*.tex")):
        patch_paper(path)
    patch_root_and_readme()
    print("patched lean and papers")


if __name__ == "__main__":
    main()
