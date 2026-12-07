import DoubleSpacetimeTheory.ElectronShell.Nitrogen
import DoubleSpacetimeTheory.ElectronShell.CarbonSpectrum

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Nitrogen core and ionic spectra: `N VI` Hylleraas core & `2³P < 2¹S` crossing,
# `N V` alkali-like spectrum, `N IV` CI & `{2s2p, 2p3d}` dipole interference,
# `N III` (`2s2p²`), and `N II` (`2p²` CI & `2s2p³`)

This module extends `DoubleSpacetimeTheory.ElectronShell.Nitrogen` with:
1. Exact rational 1-, 3-, and 6-term Hylleraas moments (`nHyll3*`, `nHyll6*`) for the closed
   `N⁵⁺` (`1s² ¹S₀`) core, virial energies, angular anti-correlation `⟨r₁ · r₂⟩ < 0`, positive
   mass polarization `⟨p₁ · p₂⟩ > 0`, `I₆(¹⁴N)`, `¹⁵N–¹⁴N` isotope shift, and `13.90 pm` core radius.
2. Complete `N VI` (`N⁵⁺`) excited para/ortho spectrum (`2³S, 2³P, 2¹S, 2¹P`), exact first-order
   Slater integrals and zero-parameter rational energies (`-72767381/2500000`, `-72378419/2500000`),
   explicit proof of the **`2³P < 2¹S₀` level crossing at `Z = 7`** (`-0.221 eV`), soft-X-ray
   resonance (`2.8787 nm`, matching NIST to five digits), and UV triplet (`190.4 nm`).
3. Exact rational Slater evaluation of alkali-like `N V` (`N⁴⁺`, `1s² nl`) on the unified
   `a = 107/16` core: 2- and 3-parameter `2s` ground states (`I₅ = 96.718 → 97.712 eV`), `I₆/I₅`
   shell cliff (`5.69`), `2p, 3s, 3p, 3d` terms with exact orthogonality, Ritz quantum defects
   (`Z_eff = 5`), UV/EUV lines (`134.2, 21.30, 26.45, 24.96 nm`), and `2²P` lifetime (`3.60 ns`).
4. Exact rational Slater evaluation of beryllium-like `N IV` (`N³⁺`, `1s² 2s²`): single determinant
   and `2×2` `{2s², 2p²}` CI (`7.46%` `2p²` weight, `2.285 eV` static correlation, `I₄^CI = 77.010 eV`),
   singlet–triplet excited spectrum (`2³P, 2¹P, 3³S, 3¹S`, `{2s2p, 2p3d}` CI resonance at `74.65 nm`),
   and destructive CI dipole interference (`34.3%` squared amplitude suppression,
   `f: 1.064 → 0.637–0.653`, `τ = 0.414 ns`).
5. Exact rational Slater evaluation of boron-like `N III` (`N²⁺`, `1s² 2s² 2p`): 1-STO and 2-STO `2p`
   ground states (`I₃ = 47.281 → 47.602 eV`), `2×2` `{2s² 2p, 2p³}` CI (`4.31%` weight,
   `1.337 eV` static correlation), and `2s2p²` (`⁴P, ²D, ²S, ²P`) spectrum (`101.7 nm` VUV line).
6. Exact rational Slater evaluation of carbon-like `N II` (`N⁺`, `1s² 2s² 2p²`): 1-STO and 2-STO `2p`
   ground states (`I₂ = 28.617 → 29.419 eV`), `2p²` multiplet (`³P, ¹D, ¹S`), `2×2` `{2s² 2p², 2p⁴}`
   CI (`1.96%` weight, `0.602 eV` static correlation, `1 : 1 : 4` compression), and `2s2p³` six-term
   spectrum (`103.5 nm` VUV line).
-/

open Real MeasureTheory

namespace DoubleSpacetimeTheory

/-! ### 1. Correlated Hylleraas `N⁵⁺` (`1s² ¹S₀`) ground state (`Z = 7`) -/

/-- Potential weight `-4 Z s u + (s² - t²)` at `Z = 7` (`-28 s u + s² - t²`). -/
def wPotN : HyllPoly := [(-28, 1, 0, 1), (1, 2, 0, 0), (-1, 0, 2, 0)]

def nHyllCoeffs3 : List ℚ := [1, 38 / 1000, 6 / 1000]
def nHyllCoeffs6 : List ℚ :=
  [1, 54 / 1000, 7 / 1000, -7 / 1000, 3 / 1000, -4 / 1000]

/-- Shared canonical Hylleraas `N⁵⁺` core values (certified by the exact rational theorems below
and reused across `NitrogenNeutral`, `NitrogenResponse`, and `NitrogenBonding`). -/
abbrev nCoreExpQ : ℚ := 107 / 16
noncomputable abbrev nCoreEnergy : ℝ := -(11449 / 256 : ℝ)

noncomputable abbrev nHyll3S : ℝ := 478173 / 400000
noncomputable abbrev nHyll3T : ℝ := 2290293 / 2000000
noncomputable abbrev nHyll3V : ℝ := -6263503 / 400000
noncomputable abbrev nHyll3MP : ℝ := 48773 / 2000000
noncomputable abbrev nHyll3k : ℝ := -nHyll3V / (2 * nHyll3T)
noncomputable abbrev nHyll3E : ℝ := -(nHyll3V ^ 2) / (4 * nHyll3T * nHyll3S)
noncomputable abbrev nHyll3mpAu : ℝ := nHyll3k ^ 2 * nHyll3MP / nHyll3S
noncomputable abbrev nHyll3r2 : ℝ := (3846711 / 500000 : ℝ) / (nHyll3S * nHyll3k ^ 2)
noncomputable abbrev nHyll3u2 : ℝ := (31448169 / 4000000 : ℝ) / (nHyll3S * nHyll3k ^ 2)
noncomputable abbrev nHyll3s1 : ℝ := (2960021 / 800000 : ℝ) / (nHyll3S * nHyll3k)
noncomputable abbrev nHyll3b1 : ℝ := (30099207 / 4000000 : ℝ) / (nHyll3S * 3 * nHyll3k ^ 2)
noncomputable abbrev nHyll3b2 : ℝ := (157932753 / 4000000 : ℝ) / (nHyll3S * 6 * nHyll3k ^ 3)

noncomputable abbrev nHyll6S : ℝ := 9979169 / 8000000
noncomputable abbrev nHyll6T : ℝ := 9412019 / 8000000
noncomputable abbrev nHyll6V : ℝ := -2026669 / 125000
noncomputable abbrev nHyll6MP : ℝ := 35343 / 1600000
noncomputable abbrev nHyll6k : ℝ := -nHyll6V / (2 * nHyll6T)
noncomputable abbrev nHyll6E : ℝ := -(nHyll6V ^ 2) / (4 * nHyll6T * nHyll6S)
noncomputable abbrev nHyll6mpAu : ℝ := nHyll6k ^ 2 * nHyll6MP / nHyll6S
noncomputable abbrev nHyll6r2 : ℝ := (2043993 / 250000 : ℝ) / (nHyll6S * nHyll6k ^ 2)
noncomputable abbrev nHyll6u2 : ℝ := (66475689 / 8000000 : ℝ) / (nHyll6S * nHyll6k ^ 2)
noncomputable abbrev nHyll6s1 : ℝ := (249303 / 64000 : ℝ) / (nHyll6S * nHyll6k)
noncomputable abbrev nHyll6b1 : ℝ := (64339863 / 8000000 : ℝ) / (nHyll6S * 3 * nHyll6k ^ 2)
noncomputable abbrev nHyll6b2 : ℝ := (136415427 / 3200000 : ℝ) / (nHyll6S * 6 * nHyll6k ^ 3)

/-- Exact 1-term screened monopole singlet of `N⁵⁺` (`Z = 7`):
`ζ_* = 107/16`, `E₁ = -11449/256 Ha`, `⟨r₁² + r₂²⟩ = 1536/11449 a₀²`. -/
theorem nitrogen_ion_hylleraas_1term_exact :
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wVol) = 1 ∧
    hyllQuadForm hyllBasis1 [1] hyllKinEntry = 1 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wPotN) = -107 / 8 ∧
    hyllQuadForm hyllBasis1 [1] hyllMPEntry = 0 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wR2) = 6 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wU2) = 6 ∧
    (7 : ℚ) - 5 / 16 = 107 / 16 ∧
    -((7 : ℚ) - 5 / 16) ^ 2 = -11449 / 256 ∧
    (6 : ℚ) / (107 / 16) ^ 2 = 1536 / 11449 := by
  decide +kernel

/-- Exact rational 3-term Hylleraas (`1, u, t²`) expectation values for `N⁵⁺` (`Z = 7`)
at `c = (1, 38/1000, 6/1000)`. -/
theorem nitrogen_ion_hylleraas_3term_exact :
    hyllQuadForm hyllBasis3 nHyllCoeffs3 (hyllWeightedEntry wVol) = 478173 / 400000 ∧
    hyllQuadForm hyllBasis3 nHyllCoeffs3 hyllKinEntry = 2290293 / 2000000 ∧
    hyllQuadForm hyllBasis3 nHyllCoeffs3 (hyllWeightedEntry wPotN) = -6263503 / 400000 ∧
    hyllQuadForm hyllBasis3 nHyllCoeffs3 hyllMPEntry = 48773 / 2000000 ∧
    hyllQuadForm hyllBasis3 nHyllCoeffs3 (hyllWeightedEntry wR2) = 3846711 / 500000 ∧
    hyllQuadForm hyllBasis3 nHyllCoeffs3 (hyllWeightedEntry wU2) = 31448169 / 4000000 ∧
    hyllQuadForm hyllBasis3 nHyllCoeffs3 (hyllWeightedEntry wS1) = 2960021 / 800000 ∧
    hyllQuadForm hyllBasis3 nHyllCoeffs3 (hyllWeightedEntry wB1) = 30099207 / 4000000 ∧
    hyllQuadForm hyllBasis3 nHyllCoeffs3 (hyllWeightedEntry wB2) = 157932753 / 4000000 := by
  decide +kernel

/-- Exact rational 6-term Hylleraas (`1, u, t², s, s², u²`) expectation values for `N⁵⁺` (`Z = 7`)
at `c = (1, 54/1000, 7/1000, -7/1000, 3/1000, -4/1000)`. -/
theorem nitrogen_ion_hylleraas_6term_exact :
    hyllQuadForm hyllBasis6 nHyllCoeffs6 (hyllWeightedEntry wVol) = 9979169 / 8000000 ∧
    hyllQuadForm hyllBasis6 nHyllCoeffs6 hyllKinEntry = 9412019 / 8000000 ∧
    hyllQuadForm hyllBasis6 nHyllCoeffs6 (hyllWeightedEntry wPotN) = -2026669 / 125000 ∧
    hyllQuadForm hyllBasis6 nHyllCoeffs6 hyllMPEntry = 35343 / 1600000 ∧
    hyllQuadForm hyllBasis6 nHyllCoeffs6 (hyllWeightedEntry wR2) = 2043993 / 250000 ∧
    hyllQuadForm hyllBasis6 nHyllCoeffs6 (hyllWeightedEntry wU2) = 66475689 / 8000000 ∧
    hyllQuadForm hyllBasis6 nHyllCoeffs6 (hyllWeightedEntry wS1) = 249303 / 64000 ∧
    hyllQuadForm hyllBasis6 nHyllCoeffs6 (hyllWeightedEntry wB1) = 64339863 / 8000000 ∧
    hyllQuadForm hyllBasis6 nHyllCoeffs6 (hyllWeightedEntry wB2) = 136415427 / 3200000 := by
  decide +kernel

/-- Virial-optimized Rayleigh–Ritz energies, correlation moments, mass-polarization shifts,
sixth ionization energies, `¹⁵N⁵⁺ – ¹⁴N⁵⁺` isotope shift (NMS + SMS), and `13.90 pm` rms core
radius of `N⁵⁺`. -/
theorem nitrogen_ion_hylleraas_ground_brackets :
    let r2_1 : ℝ := 1536 / 11449
    let E1_14 : ℝ := nCoreEnergy * nHa14
    let I6_1 : ℝ := -49 * nRy14 - E1_14
    let mp3_14 : ℝ := nHyll3mpAu * (nMe / nM14) * nHaInf
    let E3_14 : ℝ := nHyll3E * nHa14 + mp3_14
    let I6_3 : ℝ := -49 * nRy14 - E3_14
    let mp6_14 : ℝ := nHyll6mpAu * (nMe / nM14) * nHaInf
    let mp6_15 : ℝ := nHyll6mpAu * (nMe / nM15) * nHaInf
    let E6_14 : ℝ := nHyll6E * nHa14 + mp6_14
    let E6_15 : ℝ := nHyll6E * nHa15 + mp6_15
    let I6_6_14 : ℝ := -49 * nRy14 - E6_14
    let I6_6_15 : ℝ := -49 * nRy15 - E6_15
    let r_dot_3 : ℝ := (nHyll3r2 - nHyll3u2) / 2
    let r_dot_6 : ℝ := (nHyll6r2 - nHyll6u2) / 2
    let r_rms_pm : ℝ := Real.sqrt (nHyll6r2 / 2) * (nA0 * 1e12)
    0.1341 < r2_1 ∧ r2_1 < 0.1342 ∧
      -1216.92 < E1_14 ∧ E1_14 < -1216.91 ∧
      550.26 < I6_1 ∧ I6_1 < 550.27 ∧
      6.836 < nHyll3k ∧ nHyll3k < 6.838 ∧
      -44.7785 < nHyll3E ∧ nHyll3E < -44.7783 ∧
      0.1376 < nHyll3r2 ∧ nHyll3r2 < 0.1378 ∧
      r_dot_3 < -0.0015 ∧
      0.953 < nHyll3mpAu ∧ nHyll3mpAu < 0.954 ∧
      -1218.44 < E3_14 ∧ E3_14 < -1218.43 ∧
      551.77 < I6_3 ∧ I6_3 < 551.79 ∧
      6.890 < nHyll6k ∧ nHyll6k < 6.891 ∧
      -44.7805 < nHyll6E ∧ nHyll6E < -44.7804 ∧
      0.1380 < nHyll6r2 ∧ nHyll6r2 < 0.1381 ∧
      r_dot_6 < -0.0011 ∧
      0.840 < nHyll6mpAu ∧ nHyll6mpAu < 0.841 ∧
      8.96e-4 < mp6_14 ∧ mp6_14 < 8.98e-4 ∧
      -1218.50 < E6_14 ∧ E6_14 < -1218.48 ∧
      551.83 < I6_6_14 ∧ I6_6_14 < 551.84 ∧
      1.49e-3 < I6_6_15 - I6_6_14 ∧ I6_6_15 - I6_6_14 < 1.51e-3 ∧
      13.89 < r_rms_pm ∧ r_rms_pm < 13.91 := by
  dsimp only
  have hr_lo : (0.2627 : ℝ) < Real.sqrt (nHyll6r2 / 2) :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hr_hi : Real.sqrt (nHyll6r2 / 2) < (0.2628 : ℝ) :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have ha0_lo : (52.917 : ℝ) < nA0 * 1e12 := by norm_num
  have ha0_hi : nA0 * 1e12 < (52.918 : ℝ) := by norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by nlinarith only [hr_lo, ha0_lo], by nlinarith only [hr_hi, ha0_hi]⟩

/-! ### 2. Singly excited para–ortho spectrum and `2³P < 2¹S₀` level crossing of `N VI` (`N⁵⁺`) -/

def nExc1s7 : RadPoly := [(1, 0, 7)]
def nExc2sUnscr : RadPoly := [(1, 0, 7 / 2), (-7 / 2, 1, 7 / 2)]
def nExc2pUnscr : RadPoly := [(1, 1, 7 / 2)]

/-- Orthogonalized `2s` orbital `R_{2s}(r) = (1 - (7 + b)/3 · r) e^{-b r}` on `1s(7)`. -/
def nExc2sOrth (b : ℚ) : RadPoly := [(1, 0, b), (-(7 + b) / 3, 1, b)]

def nOneElecH (R : RadPoly) (l : ℕ) : ℚ :=
  let dR := radDerivBP R
  let T := (1 / 2 : ℚ) * radOverlap dR dR +
    ((l * (l + 1) : ℕ) : ℚ) / 2 * radInt (radMul R R)
  let V := -7 * radInt ((radMul R R).map fun (c, n, a) => (c, n + 1, a))
  (T + V) / radNormSq R

def nExc2SEnergy (b : ℚ) (singlet : Bool) : ℚ :=
  let R2s := nExc2sOrth b
  let J := radJ nExc1s7 R2s
  let K := radK nExc1s7 R2s 0
  nOneElecH nExc1s7 0 + nOneElecH R2s 0 + if singlet then J + K else J - K

def nExc2PEnergy (b : ℚ) (singlet : Bool) : ℚ :=
  let R2p : RadPoly := [(1, 1, b / 2)]
  let J := radJ nExc1s7 R2p
  let K := radK nExc1s7 R2p 1
  nOneElecH nExc1s7 0 + nOneElecH R2p 1 + if singlet then J + K else J - K

def nExc21S_H11 : ℚ := 2 * nOneElecH nExc1s7 0 + radJ nExc1s7 nExc1s7
def nExc21S_H22 : ℚ := nExc2SEnergy (61 / 20) true
def nExc21S_H12Sq : ℚ :=
  let R2s := nExc2sOrth (61 / 20)
  let r0 := slaterRk (radMul nExc1s7 nExc1s7) (radMul nExc1s7 R2s) 0
  2 * r0 ^ 2 / (radNormSq nExc1s7 ^ 3 * radNormSq R2s)

/-- Exact first-order rational Slater integrals at `Z = 7`, zero-parameter `(a = 7, b = 6)`
`2³P` / `2¹P` energies (`-72767381/2500000`, `-72378419/2500000`), and variational witness
rational values for `N VI` (`N⁵⁺`). -/
theorem nitrogen_vi_excited_slater_exact :
    radJ nExc1s7 nExc2sUnscr = 119 / 81 ∧
    radK nExc1s7 nExc2sUnscr 0 = 112 / 729 ∧
    radJ nExc1s7 nExc2pUnscr = 413 / 243 ∧
    radK nExc1s7 nExc2pUnscr 1 = 784 / 6561 ∧
    nExc2PEnergy 6 false = -72767381 / 2500000 ∧
    nExc2PEnergy 6 true = -72378419 / 2500000 ∧
    radOverlap nExc1s7 (nExc2sOrth (13 / 4)) = 0 ∧
    radOverlap nExc1s7 (nExc2sOrth (61 / 20)) = 0 ∧
    (-29.35263 : ℚ) < nExc2SEnergy (13 / 4) false ∧ nExc2SEnergy (13 / 4) false < -29.35261 ∧
    nExc21S_H11 = -357 / 8 ∧
    (-29.13781 : ℚ) < nExc21S_H22 ∧ nExc21S_H22 < -29.13779 ∧
    (0.50623 : ℚ) < nExc21S_H12Sq ∧ nExc21S_H12Sq < 0.50625 ∧
    (-29.11332 : ℚ) < nExc2PEnergy (31 / 5) false ∧ nExc2PEnergy (31 / 5) false < -29.11330 ∧
    (-28.95212 : ℚ) < nExc2PEnergy (59 / 10) true ∧ nExc2PEnergy (59 / 10) true < -28.95210 := by
  decide +kernel

/-- Complete `N VI` (`N⁵⁺`) excited term brackets, explicit **`2³P < 2¹S₀` level crossing at `Z = 7`**
(`E(2¹S₀) - E(2³P) ∈ (0.219, 0.223) eV > 0`), and signature radiative lines (`2³P → 2³S` UV triplet
at `190.4 nm`, `2¹P → 1¹S` soft-X-ray resonance at `2.8787 nm`). -/
theorem nitrogen_vi_excited_crossing_and_lines :
    let E_11S : ℝ := nHyll6E
    let E_23S : ℝ := (nExc2SEnergy (13 / 4) false : ℝ)
    let E_21S : ℝ := ((nExc21S_H11 : ℝ) + (nExc21S_H22 : ℝ) +
      Real.sqrt (((nExc21S_H11 : ℝ) - (nExc21S_H22 : ℝ)) ^ 2 + 4 * (nExc21S_H12Sq : ℝ))) / 2
    let E_23P : ℝ := (nExc2PEnergy (31 / 5) false : ℝ)
    let E_21P : ℝ := (nExc2PEnergy (59 / 10) true : ℝ)
    (-29.10525 : ℝ) < E_21S ∧ E_21S < -29.10510 ∧
      E_11S < E_23S ∧ E_23S < E_23P ∧ E_23P < E_21S ∧ E_21S < E_21P ∧ E_21P < -(49 / 2) ∧
      0.219 < (E_21S - E_23P) * nHa14 ∧ (E_21S - E_23P) * nHa14 < 0.224 ∧
      190.3 < nHcNm / ((E_23P - E_23S) * nHa14) ∧ nHcNm / ((E_23P - E_23S) * nHa14) < 190.5 ∧
      2.878 < nHcNm / ((E_21P - E_11S) * nHa14) ∧ nHcNm / ((E_21P - E_11S) * nHa14) < 2.880 := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, h23s_lo_q, h23s_hi_q, h11_q, h22_lo_q, h22_hi_q,
      h12_lo_q, h12_hi_q, h23p_lo_q, h23p_hi_q, h21p_lo_q, h21p_hi_q⟩ :=
    nitrogen_vi_excited_slater_exact
  have h23s_lo := rat_lt_realCast (x := (-29.35263 : ℝ)) (by norm_num) h23s_lo_q
  have h23s_hi := realCast_lt_rat h23s_hi_q (x := (-29.35261 : ℝ)) (by norm_num)
  have h11 : (nExc21S_H11 : ℝ) = -357 / 8 := by exact_mod_cast h11_q
  have h22_lo := rat_lt_realCast (x := (-29.13781 : ℝ)) (by norm_num) h22_lo_q
  have h22_hi := realCast_lt_rat h22_hi_q (x := (-29.13779 : ℝ)) (by norm_num)
  have h12_lo := rat_lt_realCast (x := (0.50623 : ℝ)) (by norm_num) h12_lo_q
  have h12_hi := realCast_lt_rat h12_hi_q (x := (0.50625 : ℝ)) (by norm_num)
  have h23p_lo := rat_lt_realCast (x := (-29.11332 : ℝ)) (by norm_num) h23p_lo_q
  have h23p_hi := realCast_lt_rat h23p_hi_q (x := (-29.11330 : ℝ)) (by norm_num)
  have h21p_lo := rat_lt_realCast (x := (-28.95212 : ℝ)) (by norm_num) h21p_lo_q
  have h21p_hi := realCast_lt_rat h21p_hi_q (x := (-28.95210 : ℝ)) (by norm_num)
  set disc := ((nExc21S_H11 : ℝ) - (nExc21S_H22 : ℝ)) ^ 2 + 4 * (nExc21S_H12Sq : ℝ)
  have hdiff_lo : (-15.48722 : ℝ) < (nExc21S_H11 : ℝ) - (nExc21S_H22 : ℝ) := by linarith only [h11, h22_hi]
  have hdiff_hi : (nExc21S_H11 : ℝ) - (nExc21S_H22 : ℝ) < -15.48718 := by linarith only [h11, h22_lo]
  have hsq_lo : (15.55240 : ℝ) < Real.sqrt disc :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hdiff_lo, hdiff_hi, h12_lo])
  have hsq_hi : Real.sqrt disc < (15.55250 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by nlinarith only [hdiff_lo, hdiff_hi, h12_hi])
  set E21S := ((nExc21S_H11 : ℝ) + (nExc21S_H22 : ℝ) + Real.sqrt disc) / 2
  have h21s_lo : (-29.10525 : ℝ) < E21S := by dsimp only [E21S]; linarith only [h11, h22_lo, hsq_lo]
  have h21s_hi : E21S < (-29.10510 : ℝ) := by dsimp only [E21S]; linarith only [h11, h22_hi, hsq_hi]
  have h11s_lo : (-44.7805 : ℝ) < nHyll6E := by norm_num
  have h11s_hi : nHyll6E < (-44.7804 : ℝ) := by norm_num
  obtain ⟨hHa_lo, hHa_hi⟩ := nHa14_bounds
  have hlam1 := nWavelength_bounds (dE := (nExc2PEnergy (31 / 5) false : ℝ) - (nExc2SEnergy (13 / 4) false : ℝ))
    (dE_lo := 0.23929) (dE_hi := 0.23933) (lam_lo := 190.3) (lam_hi := 190.5)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have hlam2 := nWavelength_bounds (dE := (nExc2PEnergy (59 / 10) true : ℝ) - nHyll6E)
    (dE_lo := 15.8282) (dE_hi := 15.8284) (lam_lo := 2.878) (lam_hi := 2.880)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨h21s_lo, h21s_hi, by linarith, by linarith, by linarith, by linarith, by linarith,
    by nlinarith only [h21s_lo, h23p_hi, hHa_lo], by nlinarith only [h21s_hi, h23p_lo, hHa_lo, hHa_hi],
    hlam1.1, hlam1.2, hlam2.1, hlam2.2⟩

/-! ### 3. Unified frozen core `1s(107/16)²` and `N V` (`N⁴⁺`) alkali-like spectrum -/

def nOrb1s : RadPoly := [(1, 0, nCoreExpQ)]
def nFrozenCoreQ : ℚ := -11449 / 256

/-- Effective one-electron valence energy `h_eff(nl) = h_nl + 2 J(1s, nl) - K(1s, nl)` on the
unified `1s(107/16)²` core at `Z = 7`. -/
def nValEffH (R : RadPoly) (l : ℕ) : ℚ :=
  nOneElecH R l + 2 * radJ nOrb1s R - radK nOrb1s R l

def nDetEnergy (R : RadPoly) (l : ℕ) : ℚ := nFrozenCoreQ + nValEffH R l

def nOrb2sV : RadPoly := wilsonOrb2s nCoreExpQ (19 / 8)
def nOrb2sV_3p : RadPoly :=
  let p1 := wilsonOrb2s nCoreExpQ (27 / 10)
  let p2 := wilsonOrb2s nCoreExpQ (24 / 5)
  p1 ++ p2.map fun (c, n, a) => (-(9 / 10 : ℚ) * c, n, a)
def nOrb2pV : RadPoly := [(1, 1, 131 / 50)]
def nOrb3sV : RadPoly :=
  let raw : RadPoly := [(1, 2, 149 / 100)]
  let s1 := radOverlap nOrb1s raw / radNormSq nOrb1s
  let p1 := raw ++ nOrb1s.map fun (c, n, a) => (-s1 * c, n, a)
  let s2 := radOverlap nOrb2sV p1 / radNormSq nOrb2sV
  p1 ++ nOrb2sV.map fun (c, n, a) => (-s2 * c, n, a)
def nOrb3pV : RadPoly :=
  let raw : RadPoly := [(1, 2, 151 / 100)]
  let s := radOverlap nOrb2pV raw / radNormSq nOrb2pV
  raw ++ nOrb2pV.map fun (c, n, a) => (-s * c, n, a)
def nOrb3dV : RadPoly := [(1, 2, 5 / 3)]

/-- Exact rational Slater evaluations for `N V` (`N⁴⁺`) on the unified `1s(107/16)²` core. -/
theorem nitrogen_v_slater_exact :
    radOverlap nOrb1s nOrb2sV = 0 ∧
    radOverlap nOrb1s nOrb2sV_3p = 0 ∧
    radOverlap nOrb1s nOrb3sV = 0 ∧
    radOverlap nOrb2sV nOrb3sV = 0 ∧
    radOverlap nOrb2pV nOrb3pV = 0 ∧
    (-48.27711 : ℚ) < nDetEnergy nOrb2sV 0 ∧ nDetEnergy nOrb2sV 0 < -48.27710 ∧
    (-48.31363 : ℚ) < nDetEnergy nOrb2sV_3p 0 ∧ nDetEnergy nOrb2sV_3p 0 < -48.31362 ∧
    (-47.93750 : ℚ) < nDetEnergy nOrb2pV 1 ∧ nDetEnergy nOrb2pV 1 < -47.93749 ∧
    (-46.21152 : ℚ) < nDetEnergy nOrb3sV 0 ∧ nDetEnergy nOrb3sV 0 < -46.21151 ∧
    (-46.13708 : ℚ) < nDetEnergy nOrb3pV 1 ∧ nDetEnergy nOrb3pV 1 < -46.13706 ∧
    (-46.11218 : ℚ) < nDetEnergy nOrb3dV 2 ∧ nDetEnergy nOrb3dV 2 < -46.11216 ∧
    (0.2242 : ℚ) < radMoment nOrb1s 1 ∧ radMoment nOrb1s 1 < 0.2244 ∧
    (1.094 : ℚ) < radMoment nOrb2sV 1 ∧ radMoment nOrb2sV 1 < 1.095 ∧
    (1.425 : ℚ) < radMoment nOrb2sV 2 ∧ radMoment nOrb2sV 2 < 1.426 ∧
    (0.9932 : ℚ) < radTransProd nOrb2sV nOrb2pV 1 1 ∧
      radTransProd nOrb2sV nOrb2pV 1 1 < 0.9934 := by
  decide +kernel

/-- Complete `N V` (`N⁴⁺`) spectroscopic brackets: `I₅ = 96.718 → 97.712 eV`, `n = 1 → n = 2`
shell cliff (`I₆/I₅ = 5.69`), strict level ordering `2²S < 2²P < 3²S < 3²P < 3²D`,
Ritz quantum defects (`Z_eff = 5`), UV/EUV lines (`134.2, 21.30, 26.45, 24.96 nm`),
oscillator strength (`f = 0.2249`), and radiative lifetime (`τ = 3.60 ns`). -/
theorem nitrogen_v_spectrum_and_lifetime :
    let E2s : ℝ := (nDetEnergy nOrb2sV 0 : ℝ)
    let E2s3 : ℝ := (nDetEnergy nOrb2sV_3p 0 : ℝ)
    let E2p : ℝ := (nDetEnergy nOrb2pV 1 : ℝ)
    let E3s : ℝ := (nDetEnergy nOrb3sV 0 : ℝ)
    let E3p : ℝ := (nDetEnergy nOrb3pV 1 : ℝ)
    let E3d : ℝ := (nDetEnergy nOrb3dV 2 : ℝ)
    let I5_2p : ℝ := (nCoreEnergy - E2s) * nHa14
    let I5_3p : ℝ := (nCoreEnergy - E2s3) * nHa14
    let I6_1 : ℝ := -49 * nRy14 - nCoreEnergy * nHa14
    let dE_2p2s : ℝ := E2p - E2s
    let f_dst : ℝ := (2 / 3 : ℝ) * dE_2p2s * (radTransProd nOrb2sV nOrb2pV 1 1 : ℝ)
    let A_dst : ℝ := nRadRatePref * dE_2p2s ^ 2 * f_dst
    96.71 < I5_2p ∧ I5_2p < 96.73 ∧
      97.70 < I5_3p ∧ I5_3p < 97.72 ∧
      5.68 < I6_1 / I5_2p ∧ I6_1 / I5_2p < 5.70 ∧
      E2s < E2p ∧ E2p < E3s ∧ E3s < E3p ∧ E3p < E3d ∧ E3d < nCoreEnergy ∧
      0.124 < 2 - 5 / Real.sqrt (2 * (nCoreEnergy - E2s)) ∧
        2 - 5 / Real.sqrt (2 * (nCoreEnergy - E2s)) < 0.126 ∧
      0.102 < 3 - 5 / Real.sqrt (2 * (nCoreEnergy - E3s)) ∧
        3 - 5 / Real.sqrt (2 * (nCoreEnergy - E3s)) < 0.104 ∧
      0.027 < 2 - 5 / Real.sqrt (2 * (nCoreEnergy - E2p)) ∧
        2 - 5 / Real.sqrt (2 * (nCoreEnergy - E2p)) < 0.029 ∧
      134.1 < nHcNm / (dE_2p2s * nHa14) ∧ nHcNm / (dE_2p2s * nHa14) < 134.3 ∧
      21.25 < nHcNm / ((E3p - E2s) * nHa14) ∧ nHcNm / ((E3p - E2s) * nHa14) < 21.35 ∧
      26.35 < nHcNm / ((E3s - E2p) * nHa14) ∧ nHcNm / ((E3s - E2p) * nHa14) < 26.45 ∧
      24.90 < nHcNm / ((E3d - E2p) * nHa14) ∧ nHcNm / ((E3d - E2p) * nHa14) < 25.02 ∧
      0.224 < f_dst ∧ f_dst < 0.226 ∧
      3.58e-9 < 1 / A_dst ∧ 1 / A_dst < 3.62e-9 := by
  dsimp only
  obtain ⟨_, _, _, _, _, h2s_lo_q, h2s_hi_q, h2s3_lo_q, h2s3_hi_q, h2p_lo_q, h2p_hi_q,
      h3s_lo_q, h3s_hi_q, h3p_lo_q, h3p_hi_q, h3d_lo_q, h3d_hi_q, _, _, _, _, _, _,
      hdip_lo_q, hdip_hi_q⟩ := nitrogen_v_slater_exact
  have h2s_lo := rat_lt_realCast (x := (-48.27711 : ℝ)) (by norm_num) h2s_lo_q
  have h2s_hi := realCast_lt_rat h2s_hi_q (x := (-48.27710 : ℝ)) (by norm_num)
  have h2s3_lo := rat_lt_realCast (x := (-48.31363 : ℝ)) (by norm_num) h2s3_lo_q
  have h2s3_hi := realCast_lt_rat h2s3_hi_q (x := (-48.31362 : ℝ)) (by norm_num)
  have h2p_lo := rat_lt_realCast (x := (-47.93750 : ℝ)) (by norm_num) h2p_lo_q
  have h2p_hi := realCast_lt_rat h2p_hi_q (x := (-47.93749 : ℝ)) (by norm_num)
  have h3s_lo := rat_lt_realCast (x := (-46.21152 : ℝ)) (by norm_num) h3s_lo_q
  have h3s_hi := realCast_lt_rat h3s_hi_q (x := (-46.21151 : ℝ)) (by norm_num)
  have h3p_lo := rat_lt_realCast (x := (-46.13708 : ℝ)) (by norm_num) h3p_lo_q
  have h3p_hi := realCast_lt_rat h3p_hi_q (x := (-46.13706 : ℝ)) (by norm_num)
  have h3d_lo := rat_lt_realCast (x := (-46.11218 : ℝ)) (by norm_num) h3d_lo_q
  have h3d_hi := realCast_lt_rat h3d_hi_q (x := (-46.11216 : ℝ)) (by norm_num)
  have hdip_lo := rat_lt_realCast (x := (0.9932 : ℝ)) (by norm_num) hdip_lo_q
  have hdip_hi := realCast_lt_rat hdip_hi_q (x := (0.9934 : ℝ)) (by norm_num)
  obtain ⟨hHa_lo, hHa_hi⟩ := nHa14_bounds
  have hcore : nCoreEnergy = -44.72265625 := by norm_num
  have hI5_lo : (96.71 : ℝ) < (nCoreEnergy - (nDetEnergy nOrb2sV 0 : ℝ)) * nHa14 := by
    rw [hcore]; nlinarith only [h2s_hi, hHa_lo]
  have hI5_hi : (nCoreEnergy - (nDetEnergy nOrb2sV 0 : ℝ)) * nHa14 < (96.73 : ℝ) := by
    rw [hcore]; nlinarith only [h2s_lo, hHa_hi]
  have hI53_lo : (97.70 : ℝ) < (nCoreEnergy - (nDetEnergy nOrb2sV_3p 0 : ℝ)) * nHa14 := by
    rw [hcore]; nlinarith only [h2s3_hi, hHa_lo]
  have hI53_hi : (nCoreEnergy - (nDetEnergy nOrb2sV_3p 0 : ℝ)) * nHa14 < (97.72 : ℝ) := by
    rw [hcore]; nlinarith only [h2s3_lo, hHa_hi]
  have hI6_lo : (550.26 : ℝ) < -49 * nRy14 - nCoreEnergy * nHa14 := by norm_num
  have hI6_hi : -49 * nRy14 - nCoreEnergy * nHa14 < (550.27 : ℝ) := by norm_num
  have hsq2s_lo : (2.6660 : ℝ) < Real.sqrt (2 * (nCoreEnergy - (nDetEnergy nOrb2sV 0 : ℝ))) :=
    lt_sqrt_of_sq_lt (by norm_num) (by rw [hcore]; linarith only [h2s_hi])
  have hsq2s_hi : Real.sqrt (2 * (nCoreEnergy - (nDetEnergy nOrb2sV 0 : ℝ))) < (2.6665 : ℝ) :=
    sqrt_lt_of_lt_sq (by rw [hcore]; linarith only [h2s_hi]) (by norm_num) (by rw [hcore]; linarith only [h2s_lo])
  have hsq3s_lo : (1.7254 : ℝ) < Real.sqrt (2 * (nCoreEnergy - (nDetEnergy nOrb3sV 0 : ℝ))) :=
    lt_sqrt_of_sq_lt (by norm_num) (by rw [hcore]; linarith only [h3s_hi])
  have hsq3s_hi : Real.sqrt (2 * (nCoreEnergy - (nDetEnergy nOrb3sV 0 : ℝ))) < (1.7258 : ℝ) :=
    sqrt_lt_of_lt_sq (by rw [hcore]; linarith only [h3s_hi]) (by norm_num) (by rw [hcore]; linarith only [h3s_lo])
  have hsq2p_lo : (2.5355 : ℝ) < Real.sqrt (2 * (nCoreEnergy - (nDetEnergy nOrb2pV 1 : ℝ))) :=
    lt_sqrt_of_sq_lt (by norm_num) (by rw [hcore]; linarith only [h2p_hi])
  have hsq2p_hi : Real.sqrt (2 * (nCoreEnergy - (nDetEnergy nOrb2pV 1 : ℝ))) < (2.5359 : ℝ) :=
    sqrt_lt_of_lt_sq (by rw [hcore]; linarith only [h2p_hi]) (by norm_num) (by rw [hcore]; linarith only [h2p_lo])
  have hlam1 := nWavelength_bounds (dE := (nDetEnergy nOrb2pV 1 : ℝ) - (nDetEnergy nOrb2sV 0 : ℝ))
    (dE_lo := 0.33960) (dE_hi := 0.33962) (lam_lo := 134.1) (lam_hi := 134.3)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have hlam2 := nWavelength_bounds (dE := (nDetEnergy nOrb3pV 1 : ℝ) - (nDetEnergy nOrb2sV 0 : ℝ))
    (dE_lo := 2.1400) (dE_hi := 2.1401) (lam_lo := 21.25) (lam_hi := 21.35)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have hlam3 := nWavelength_bounds (dE := (nDetEnergy nOrb3sV 0 : ℝ) - (nDetEnergy nOrb2pV 1 : ℝ))
    (dE_lo := 1.7259) (dE_hi := 1.7261) (lam_lo := 26.35) (lam_hi := 26.45)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have hlam4 := nWavelength_bounds (dE := (nDetEnergy nOrb3dV 2 : ℝ) - (nDetEnergy nOrb2pV 1 : ℝ))
    (dE_lo := 1.8253) (dE_hi := 1.8254) (lam_lo := 24.90) (lam_hi := 25.02)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  set dE : ℝ := (nDetEnergy nOrb2pV 1 : ℝ) - (nDetEnergy nOrb2sV 0 : ℝ)
  set f : ℝ := (2 / 3 : ℝ) * dE * (radTransProd nOrb2sV nOrb2pV 1 1 : ℝ)
  have hdE_lo : (0.33960 : ℝ) < dE := by linarith only [h2p_lo, h2s_hi]
  have hdE_hi : dE < (0.33962 : ℝ) := by linarith only [h2p_hi, h2s_lo]
  have hf_lo : (0.2248 : ℝ) < f := by dsimp only [f]; nlinarith only [hdE_lo, hdip_lo]
  have hf_hi : f < (0.2250 : ℝ) := by dsimp only [f]; nlinarith only [hdE_lo, hdE_hi, hdip_lo, hdip_hi]
  have hA_lo : (277000000 : ℝ) < nRadRatePref * dE ^ 2 * f := by
    have hsq : (0.11532 : ℝ) < dE ^ 2 := by nlinarith only [hdE_lo]
    have hm : (0.02592 : ℝ) < dE ^ 2 * f := by nlinarith only [hsq, hf_lo]
    have hP_lo : (10700000000 : ℝ) < nRadRatePref := by norm_num
    rw [mul_assoc]; nlinarith only [hP_lo, hm]
  have hA_hi : nRadRatePref * dE ^ 2 * f < (278500000 : ℝ) := by
    have hsq_pos : (0 : ℝ) < dE ^ 2 := by nlinarith only [hdE_lo]
    have hsq : dE ^ 2 < (0.11535 : ℝ) := by nlinarith only [hdE_lo, hdE_hi]
    have hm : dE ^ 2 * f < (0.02596 : ℝ) := by nlinarith only [hsq_pos, hsq, hf_lo, hf_hi]
    have hm_pos : (0 : ℝ) < dE ^ 2 * f := by nlinarith only [hsq_pos, hf_lo]
    have hP_lo' : (10700000000 : ℝ) < nRadRatePref := by norm_num
    have hP_hi' : nRadRatePref < (10720000000 : ℝ) := by norm_num
    rw [mul_assoc]; nlinarith only [hP_lo', hP_hi', hm, hm_pos]
  have hA_pos : (0 : ℝ) < nRadRatePref * dE ^ 2 * f := lt_trans (by norm_num) hA_lo
  have hI5_pos : (0 : ℝ) < (nCoreEnergy - (nDetEnergy nOrb2sV 0 : ℝ)) * nHa14 :=
    lt_trans (by norm_num) hI5_lo
  refine ⟨hI5_lo, hI5_hi, hI53_lo, hI53_hi,
    by rw [lt_div_iff₀ hI5_pos]; linarith only [hI6_lo, hI5_hi],
    by rw [div_lt_iff₀ hI5_pos]; linarith only [hI6_hi, hI5_lo],
    by linarith only [h2s_hi, h2p_lo], by linarith only [h2p_hi, h3s_lo],
    by linarith only [h3s_hi, h3p_lo], by linarith only [h3p_hi, h3d_lo],
    by rw [hcore]; linarith only [h3d_hi],
    ?_, ?_, ?_, ?_, ?_, ?_,
    hlam1.1, hlam1.2, hlam2.1, hlam2.2, hlam3.1, hlam3.2, hlam4.1, hlam4.2,
    by linarith only [hf_lo], by linarith only [hf_hi],
    ?_, ?_⟩
  · have hq : (5 : ℝ) / Real.sqrt (2 * (nCoreEnergy - (nDetEnergy nOrb2sV 0 : ℝ))) < 1.8755 := by
      rw [div_lt_iff₀ (lt_trans (by norm_num) hsq2s_lo)]; linarith only [hsq2s_lo]
    linarith only [hq]
  · have hq : (1.8750 : ℝ) < 5 / Real.sqrt (2 * (nCoreEnergy - (nDetEnergy nOrb2sV 0 : ℝ))) := by
      rw [lt_div_iff₀ (lt_trans (by norm_num) hsq2s_lo)]; linarith only [hsq2s_hi]
    linarith only [hq]
  · have hq : (5 : ℝ) / Real.sqrt (2 * (nCoreEnergy - (nDetEnergy nOrb3sV 0 : ℝ))) < 2.8979 := by
      rw [div_lt_iff₀ (lt_trans (by norm_num) hsq3s_lo)]; linarith only [hsq3s_lo]
    linarith only [hq]
  · have hq : (2.8971 : ℝ) < 5 / Real.sqrt (2 * (nCoreEnergy - (nDetEnergy nOrb3sV 0 : ℝ))) := by
      rw [lt_div_iff₀ (lt_trans (by norm_num) hsq3s_lo)]; linarith only [hsq3s_hi]
    linarith only [hq]
  · have hq : (5 : ℝ) / Real.sqrt (2 * (nCoreEnergy - (nDetEnergy nOrb2pV 1 : ℝ))) < 1.9721 := by
      rw [div_lt_iff₀ (lt_trans (by norm_num) hsq2p_lo)]; linarith only [hsq2p_lo]
    linarith only [hq]
  · have hq : (1.9716 : ℝ) < 5 / Real.sqrt (2 * (nCoreEnergy - (nDetEnergy nOrb2pV 1 : ℝ))) := by
      rw [lt_div_iff₀ (lt_trans (by norm_num) hsq2p_lo)]; linarith only [hsq2p_hi]
    linarith only [hq]
  · rw [lt_div_iff₀ hA_pos]
    have hc : (3.58e-9 : ℝ) * (nRadRatePref * dE ^ 2 * f) < (3.58e-9 : ℝ) * 278500000 :=
      mul_lt_mul_of_pos_left hA_hi (by norm_num)
    linarith only [hc, show (3.58e-9 : ℝ) * 278500000 < 1 by norm_num]
  · rw [div_lt_iff₀ hA_pos]
    have hc : (3.62e-9 : ℝ) * 277000000 < (3.62e-9 : ℝ) * (nRadRatePref * dE ^ 2 * f) :=
      mul_lt_mul_of_pos_left hA_lo (by norm_num)
    linarith only [hc, show (1 : ℝ) < (3.62e-9 : ℝ) * 277000000 by norm_num]

/-! ### 4. Beryllium-like `N IV` (`N³⁺`, `1s² 2s²`): `2×2` CI, `{2s2p, 2p3d}` CI & dipole interference -/

def nOrb2sIV : RadPoly := wilsonOrb2s nCoreExpQ (113 / 50)
def nOrb2pIV_CI : RadPoly := [(1, 1, 121 / 50)]

def nIVH11 : ℚ := nFrozenCoreQ + 2 * nValEffH nOrb2sIV 0 + radJ nOrb2sIV nOrb2sIV
def nIVH22 : ℚ :=
  nFrozenCoreQ + 2 * nValEffH nOrb2pIV_CI 1 +
    radJ nOrb2pIV_CI nOrb2pIV_CI + (2 / 5 : ℚ) * radFk nOrb2pIV_CI 2
def nIVH12Sq : ℚ := (1 / 3 : ℚ) * (radGk nOrb2sIV nOrb2pIV_CI 1) ^ 2

def n2s2pEnergy (bs bp : ℚ) (singlet : Bool) : ℚ :=
  let R2s := wilsonOrb2s nCoreExpQ bs
  let R2p : RadPoly := [(1, 1, bp)]
  let J := radJ R2s R2p
  let K := radK R2s R2p 1
  nFrozenCoreQ + nValEffH R2s 0 + nValEffH R2p 1 + if singlet then J + K else J - K

def n2s3sEnergy (bs b3 : ℚ) (singlet : Bool) : ℚ :=
  let R2s := wilsonOrb2s nCoreExpQ bs
  let raw : RadPoly := [(1, 2, b3)]
  let s1 := radOverlap nOrb1s raw / radNormSq nOrb1s
  let s2 := radOverlap R2s raw / radNormSq R2s
  let R3s := raw ++ nOrb1s.map (fun (c, n, a) => (-s1 * c, n, a)) ++
    R2s.map (fun (c, n, a) => (-s2 * c, n, a))
  let J := radJ R2s R3s
  let K := radK R2s R3s 0
  nFrozenCoreQ + nValEffH R2s 0 + nValEffH R3s 0 + if singlet then J + K else J - K

def nOrb2sIV_1P : RadPoly := wilsonOrb2s nCoreExpQ (23 / 10)
def nOrb2pIV_1P : RadPoly := [(1, 1, 23 / 10)]
def n1PH11 : ℚ := n2s2pEnergy (23 / 10) (23 / 10) true
def n1PH22 : ℚ :=
  let Rp : RadPoly := [(1, 1, 23 / 10)]
  let Rd : RadPoly := [(1, 2, 13 / 5)]
  let f0 := radJ Rp Rd
  let f2 := slaterRk (radMul Rp Rp) (radMul Rd Rd) 2 / (radNormSq Rp * radNormSq Rd)
  let g1 := radGk Rp Rd 1
  let g3 := radGk Rp Rd 3
  nFrozenCoreQ + nValEffH Rp 1 + nValEffH Rd 2 +
    f0 + (1 / 5 : ℚ) * f2 + (1 / 15 : ℚ) * g1 + (9 / 35 : ℚ) * g3
def n1PH12Sq : ℚ :=
  let Rs := nOrb2sIV_1P
  let Rp := nOrb2pIV_1P
  let Rd : RadPoly := [(1, 2, 13 / 5)]
  let r1 := slaterRk (radMul Rs Rp) (radMul Rp Rd) 1
  let r2 := slaterRk (radMul Rs Rd) (radMul Rp Rp) 2
  let normProd := radNormSq Rs * radNormSq Rp * radNormSq Rp * radNormSq Rd
  2 * ((1 / 3 : ℚ) * r1 + (1 / 5 : ℚ) * r2) ^ 2 / normProd

theorem nitrogen_iv_slater_exact :
    radOverlap nOrb1s nOrb2sIV = 0 ∧
    (-51.02290 : ℚ) < nIVH11 ∧ nIVH11 < -51.02288 ∧
    (-50.06568 : ℚ) < nIVH22 ∧ nIVH22 < -50.06567 ∧
    (0.08744 : ℚ) < nIVH12Sq ∧ nIVH12Sq < 0.08746 ∧
    (1.145 : ℚ) < radMoment nOrb2sIV 1 ∧ radMoment nOrb2sIV 1 < 1.146 ∧
    (1.561 : ℚ) < radMoment nOrb2sIV 2 ∧ radMoment nOrb2sIV 2 < 1.562 ∧
    (1.280 : ℚ) < radMoment nOrb2pIV_CI 2 ∧ radMoment nOrb2pIV_CI 2 < 1.281 := by
  decide +kernel

theorem nitrogen_iv_excited_slater_exact :
    (-50.79813 : ℚ) < n2s2pEnergy (47 / 20) (47 / 20) false ∧
      n2s2pEnergy (47 / 20) (47 / 20) false < -50.79811 ∧
    (-50.45310 : ℚ) < n1PH11 ∧ n1PH11 < -50.45308 ∧
    (-47.94372 : ℚ) < n1PH22 ∧ n1PH22 < -47.94370 ∧
    (0.11071 : ℚ) < n1PH12Sq ∧ n1PH12Sq < 0.11073 ∧
    (-49.3735 : ℚ) < n2s3sEnergy (19 / 8) (67 / 50) false ∧
      n2s3sEnergy (19 / 8) (67 / 50) false < -49.3730 ∧
    (-49.2932 : ℚ) < n2s3sEnergy (19 / 8) (67 / 50) true ∧
      n2s3sEnergy (19 / 8) (67 / 50) true < -49.2927 ∧
    (1.2209 : ℚ) < radOvDipSq nOrb2sIV nOrb2sIV_1P nOrb2pIV_1P ∧
      radOvDipSq nOrb2sIV nOrb2sIV_1P nOrb2pIV_1P < 1.2210 ∧
    (1.1279 : ℚ) < radOvDipSq nOrb2pIV_CI nOrb2pIV_1P nOrb2sIV_1P ∧
      radOvDipSq nOrb2pIV_CI nOrb2pIV_1P nOrb2sIV_1P < 1.1280 := by
  decide +kernel

/-- Shared `N IV` CI ground energy and `2p²` admixture weight `w₂ = c₂²` (reused in `NitrogenResponse`). -/
noncomputable abbrev nIVCI_E : ℝ :=
  ((nIVH11 : ℝ) + (nIVH22 : ℝ) -
    Real.sqrt (((nIVH11 : ℝ) - (nIVH22 : ℝ)) ^ 2 + 4 * (nIVH12Sq : ℝ))) / 2

noncomputable abbrev nIVCI_w2p : ℝ :=
  (nIVH12Sq : ℝ) / (((nIVH22 : ℝ) - nIVCI_E) ^ 2 + (nIVH12Sq : ℝ))

lemma nIVCI_E_and_w2p_bounds :
    (-51.10695 : ℝ) < nIVCI_E ∧ nIVCI_E < -51.10680 ∧
      0.0745 < nIVCI_w2p ∧ nIVCI_w2p < 0.0748 := by
  obtain ⟨_, h11_lo_q, h11_hi_q, h22_lo_q, h22_hi_q, h12_lo_q, h12_hi_q, _⟩ := nitrogen_iv_slater_exact
  have h11_lo := rat_lt_realCast (x := (-51.02290 : ℝ)) (by norm_num) h11_lo_q
  have h11_hi := realCast_lt_rat h11_hi_q (x := (-51.02288 : ℝ)) (by norm_num)
  have h22_lo := rat_lt_realCast (x := (-50.06568 : ℝ)) (by norm_num) h22_lo_q
  have h22_hi := realCast_lt_rat h22_hi_q (x := (-50.06567 : ℝ)) (by norm_num)
  have h12_lo := rat_lt_realCast (x := (0.08744 : ℝ)) (by norm_num) h12_lo_q
  have h12_hi := realCast_lt_rat h12_hi_q (x := (0.08746 : ℝ)) (by norm_num)
  set disc := ((nIVH11 : ℝ) - (nIVH22 : ℝ)) ^ 2 + 4 * (nIVH12Sq : ℝ)
  have hd_lo : (-0.95723 : ℝ) < (nIVH11 : ℝ) - (nIVH22 : ℝ) := by linarith only [h11_lo, h22_hi]
  have hd_hi : (nIVH11 : ℝ) - (nIVH22 : ℝ) < -0.95720 := by linarith only [h11_hi, h22_lo]
  have hsq_lo : (1.12515 : ℝ) < Real.sqrt disc :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hd_lo, hd_hi, h12_lo])
  have hsq_hi : Real.sqrt disc < (1.12525 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by nlinarith only [hd_lo, hd_hi, h12_hi])
  have hE_lo : (-51.10695 : ℝ) < nIVCI_E := by unfold nIVCI_E; linarith only [h11_lo, h22_lo, hsq_hi]
  have hE_hi : nIVCI_E < (-51.10680 : ℝ) := by unfold nIVCI_E; linarith only [h11_hi, h22_hi, hsq_lo]
  have hgap_lo : (1.0411 : ℝ) < (nIVH22 : ℝ) - nIVCI_E := by linarith only [h22_lo, hE_hi]
  have hgap_hi : (nIVH22 : ℝ) - nIVCI_E < (1.0413 : ℝ) := by linarith only [h22_hi, hE_lo]
  have hden_pos : (0 : ℝ) < ((nIVH22 : ℝ) - nIVCI_E) ^ 2 + (nIVH12Sq : ℝ) := by positivity
  refine ⟨hE_lo, hE_hi, ?_, ?_⟩
  · unfold nIVCI_w2p; rw [lt_div_iff₀ hden_pos]; nlinarith only [h12_lo, h12_hi, hgap_lo, hgap_hi]
  · unfold nIVCI_w2p; rw [div_lt_iff₀ hden_pos]; nlinarith only [h12_lo, h12_hi, hgap_lo]

/-- Shared `N IV` `2¹S₀ → 2¹P₁` CI dipole amplitude and NIST-ΔE oscillator strength. -/
noncomputable abbrev nIV_D_ci : ℝ :=
  Real.sqrt (1 - nIVCI_w2p) * Real.sqrt (radOvDipSq nOrb2sIV nOrb2sIV_1P nOrb2pIV_1P : ℝ) -
    Real.sqrt (nIVCI_w2p / 3) * Real.sqrt (radOvDipSq nOrb2pIV_CI nOrb2pIV_1P nOrb2sIV_1P : ℝ)

noncomputable abbrev nIV_dE_nist : ℝ := 16.2044 / nHa14
noncomputable abbrev nIV_f_ci_nist : ℝ := (4 / 3 : ℝ) * nIV_dE_nist * nIV_D_ci ^ 2

/-- Complete `N IV` (`N³⁺`) brackets: `I₄ = 74.714 → 77.010 eV` (`+2.285 eV` static correlation),
nebular `2³P₁` (`147.6 nm`), `{2s2p, 2p3d}` CI `2¹P₁` VUV resonance (`16.610 eV`, `74.65 nm`),
and destructive CI dipole interference (`34.3%` squared suppression, `f: 1.064 → 0.637`, `τ = 0.414 ns`). -/
theorem nitrogen_iv_spectrum_and_dipole_interference :
    let I4_det : ℝ := ((nDetEnergy nOrb2sV 0 : ℝ) - (nIVH11 : ℝ)) * nHa14
    let I4_ci  : ℝ := ((nDetEnergy nOrb2sV 0 : ℝ) - nIVCI_E) * nHa14
    let dE_stat : ℝ := ((nIVH11 : ℝ) - nIVCI_E) * nHa14
    let E_3P : ℝ := (n2s2pEnergy (47 / 20) (47 / 20) false : ℝ)
    let E_1P_ci : ℝ := ((n1PH11 : ℝ) + (n1PH22 : ℝ) -
      Real.sqrt (((n1PH11 : ℝ) - (n1PH22 : ℝ)) ^ 2 + 4 * (n1PH12Sq : ℝ))) / 2
    let dE_1P_1cfg : ℝ := (n1PH11 : ℝ) - nIVCI_E
    let dE_1P_ci   : ℝ := E_1P_ci - nIVCI_E
    let D_unc_sq : ℝ := (radOvDipSq nOrb2sIV nOrb2sIV_1P nOrb2pIV_1P : ℝ)
    let f_unc : ℝ := (4 / 3 : ℝ) * dE_1P_1cfg * D_unc_sq
    let f_ci_ci : ℝ := (4 / 3 : ℝ) * dE_1P_ci * nIV_D_ci ^ 2
    let A_1P : ℝ := nRadRatePref * nIV_dE_nist ^ 2 * nIV_f_ci_nist
    74.70 < I4_det ∧ I4_det < 74.73 ∧
      76.99 < I4_ci ∧ I4_ci < 77.01 ∧
      2.28 < dE_stat ∧ dE_stat < 2.29 ∧
      8.39 < (E_3P - nIVCI_E) * nHa14 ∧ (E_3P - nIVCI_E) * nHa14 < 8.41 ∧
      147.4 < nHcNm / ((E_3P - nIVCI_E) * nHa14) ∧ nHcNm / ((E_3P - nIVCI_E) * nHa14) < 147.8 ∧
      (-50.4966 : ℝ) < E_1P_ci ∧ E_1P_ci < -50.4963 ∧
      16.60 < dE_1P_ci * nHa14 ∧ dE_1P_ci * nHa14 < 16.62 ∧
      74.58 < nHcNm / (dE_1P_ci * nHa14) ∧ nHcNm / (dE_1P_ci * nHa14) < 74.72 ∧
      0.894 < nIV_D_ci ∧ nIV_D_ci < 0.897 ∧
      0.654 < nIV_D_ci ^ 2 / D_unc_sq ∧ nIV_D_ci ^ 2 / D_unc_sq < 0.660 ∧
      1.060 < f_unc ∧ f_unc < 1.068 ∧
      0.650 < f_ci_ci ∧ f_ci_ci < 0.657 ∧
      0.634 < nIV_f_ci_nist ∧ nIV_f_ci_nist < 0.640 ∧
      0.411e-9 < 1 / A_1P ∧ 1 / A_1P < 0.418e-9 := by
  dsimp only
  obtain ⟨_, _, _, _, _, h2s_lo_q, h2s_hi_q, _⟩ := nitrogen_v_slater_exact
  obtain ⟨_, h11_lo_q, h11_hi_q, _⟩ := nitrogen_iv_slater_exact
  obtain ⟨h3p_lo_q, h3p_hi_q, h1p11_lo_q, h1p11_hi_q, h1p22_lo_q, h1p22_hi_q,
      h1p12_lo_q, h1p12_hi_q, _, _, _, _, hd1_lo_q, hd1_hi_q, hd2_lo_q, hd2_hi_q⟩ :=
    nitrogen_iv_excited_slater_exact
  obtain ⟨hEci_lo, hEci_hi, hw_lo, hw_hi⟩ := nIVCI_E_and_w2p_bounds
  obtain ⟨hHa_lo, hHa_hi⟩ := nHa14_bounds
  have h2s_lo := rat_lt_realCast (x := (-48.27711 : ℝ)) (by norm_num) h2s_lo_q
  have h2s_hi := realCast_lt_rat h2s_hi_q (x := (-48.27710 : ℝ)) (by norm_num)
  have h11_lo := rat_lt_realCast (x := (-51.02290 : ℝ)) (by norm_num) h11_lo_q
  have h11_hi := realCast_lt_rat h11_hi_q (x := (-51.02288 : ℝ)) (by norm_num)
  have h3p_lo := rat_lt_realCast (x := (-50.79813 : ℝ)) (by norm_num) h3p_lo_q
  have h3p_hi := realCast_lt_rat h3p_hi_q (x := (-50.79811 : ℝ)) (by norm_num)
  have h1p11_lo := rat_lt_realCast (x := (-50.45310 : ℝ)) (by norm_num) h1p11_lo_q
  have h1p11_hi := realCast_lt_rat h1p11_hi_q (x := (-50.45308 : ℝ)) (by norm_num)
  have h1p22_lo := rat_lt_realCast (x := (-47.94372 : ℝ)) (by norm_num) h1p22_lo_q
  have h1p22_hi := realCast_lt_rat h1p22_hi_q (x := (-47.94370 : ℝ)) (by norm_num)
  have h1p12_lo := rat_lt_realCast (x := (0.11071 : ℝ)) (by norm_num) h1p12_lo_q
  have h1p12_hi := realCast_lt_rat h1p12_hi_q (x := (0.11073 : ℝ)) (by norm_num)
  have hd1_lo := rat_lt_realCast (x := (1.2209 : ℝ)) (by norm_num) hd1_lo_q
  have hd1_hi := realCast_lt_rat hd1_hi_q (x := (1.2210 : ℝ)) (by norm_num)
  have hd2_lo := rat_lt_realCast (x := (1.1279 : ℝ)) (by norm_num) hd2_lo_q
  have hd2_hi := realCast_lt_rat hd2_hi_q (x := (1.1280 : ℝ)) (by norm_num)
  set disc1P := ((n1PH11 : ℝ) - (n1PH22 : ℝ)) ^ 2 + 4 * (n1PH12Sq : ℝ)
  have hdp_lo : (-2.50940 : ℝ) < (n1PH11 : ℝ) - (n1PH22 : ℝ) := by linarith only [h1p11_lo, h1p22_hi]
  have hdp_hi : (n1PH11 : ℝ) - (n1PH22 : ℝ) < -2.50936 := by linarith only [h1p11_hi, h1p22_lo]
  have hsq1P_lo : (2.59605 : ℝ) < Real.sqrt disc1P :=
    lt_sqrt_of_sq_lt (by norm_num) (by dsimp only [disc1P]; nlinarith only [hdp_lo, hdp_hi, h1p12_lo])
  have hsq1P_hi : Real.sqrt disc1P < (2.59625 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by dsimp only [disc1P]; nlinarith only [hdp_lo, hdp_hi, h1p12_hi])
  set E1Pci := ((n1PH11 : ℝ) + (n1PH22 : ℝ) - Real.sqrt disc1P) / 2
  have hE1P_lo : (-50.4966 : ℝ) < E1Pci := by dsimp only [E1Pci]; linarith only [h1p11_lo, h1p22_lo, hsq1P_hi]
  have hE1P_hi : E1Pci < (-50.4963 : ℝ) := by dsimp only [E1Pci]; linarith only [h1p11_hi, h1p22_hi, hsq1P_lo]
  have hlam3p := nWavelength_bounds (dE := (n2s2pEnergy (47 / 20) (47 / 20) false : ℝ) - nIVCI_E)
    (dE_lo := 0.3086) (dE_hi := 0.3089) (lam_lo := 147.4) (lam_hi := 147.8)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have hlam1p := nWavelength_bounds (dE := E1Pci - nIVCI_E)
    (dE_lo := 0.6102) (dE_hi := 0.6107) (lam_lo := 74.58) (lam_hi := 74.72)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  -- Dipole interference bounds:
  have hc1_lo : (0.9618 : ℝ) < Real.sqrt (1 - nIVCI_w2p) := lt_sqrt_of_sq_lt (by norm_num) (by linarith only [hw_hi])
  have hc1_hi : Real.sqrt (1 - nIVCI_w2p) < (0.9621 : ℝ) := sqrt_lt_of_lt_sq (by linarith only [hw_hi]) (by norm_num) (by linarith only [hw_lo])
  have hc2_lo : (0.1575 : ℝ) < Real.sqrt (nIVCI_w2p / 3) := lt_sqrt_of_sq_lt (by norm_num) (by linarith only [hw_lo])
  have hc2_hi : Real.sqrt (nIVCI_w2p / 3) < (0.1580 : ℝ) := sqrt_lt_of_lt_sq (by linarith only [hw_lo]) (by norm_num) (by linarith only [hw_hi])
  have hsd1_lo : (1.1049 : ℝ) < Real.sqrt (radOvDipSq nOrb2sIV nOrb2sIV_1P nOrb2pIV_1P : ℝ) :=
    lt_sqrt_of_sq_lt (by norm_num) (by linarith only [hd1_lo])
  have hsd1_hi : Real.sqrt (radOvDipSq nOrb2sIV nOrb2sIV_1P nOrb2pIV_1P : ℝ) < (1.1050 : ℝ) :=
    sqrt_lt_of_lt_sq (by linarith only [hd1_lo]) (by norm_num) (by linarith only [hd1_hi])
  have hsd2_lo : (1.0620 : ℝ) < Real.sqrt (radOvDipSq nOrb2pIV_CI nOrb2pIV_1P nOrb2sIV_1P : ℝ) :=
    lt_sqrt_of_sq_lt (by norm_num) (by linarith only [hd2_lo])
  have hsd2_hi : Real.sqrt (radOvDipSq nOrb2pIV_CI nOrb2pIV_1P nOrb2sIV_1P : ℝ) < (1.0621 : ℝ) :=
    sqrt_lt_of_lt_sq (by linarith only [hd2_lo]) (by norm_num) (by linarith only [hd2_hi])
  have hD_lo : (0.8948 : ℝ) < nIV_D_ci := by
    unfold nIV_D_ci; nlinarith only [hc1_lo, hsd1_lo, hc2_lo, hc2_hi, hsd2_lo, hsd2_hi]
  have hD_hi : nIV_D_ci < (0.8960 : ℝ) := by
    unfold nIV_D_ci; nlinarith only [hc1_lo, hc1_hi, hsd1_lo, hsd1_hi, hc2_lo, hsd2_lo]
  have hD2_lo : (0.8006 : ℝ) < nIV_D_ci ^ 2 := by nlinarith only [hD_lo]
  have hD2_hi : nIV_D_ci ^ 2 < (0.8029 : ℝ) := by nlinarith only [hD_lo, hD_hi]
  have hdEn_lo : (0.59551 : ℝ) < nIV_dE_nist := by norm_num [nIV_dE_nist]
  have hdEn_hi : nIV_dE_nist < (0.59554 : ℝ) := by norm_num [nIV_dE_nist]
  have hfn_lo : (0.6356 : ℝ) < nIV_f_ci_nist := by unfold nIV_f_ci_nist; nlinarith only [hdEn_lo, hD2_lo]
  have hfn_hi : nIV_f_ci_nist < (0.6376 : ℝ) := by unfold nIV_f_ci_nist; nlinarith only [hdEn_lo, hdEn_hi, hD2_lo, hD2_hi]
  have hA_lo : (2410000000 : ℝ) < nRadRatePref * nIV_dE_nist ^ 2 * nIV_f_ci_nist := by
    have hsq : (0.35463 : ℝ) < nIV_dE_nist ^ 2 := by nlinarith only [hdEn_lo]
    have hm : (0.2253 : ℝ) < nIV_dE_nist ^ 2 * nIV_f_ci_nist := by nlinarith only [hsq, hfn_lo]
    have hP_lo : (10700000000 : ℝ) < nRadRatePref := by norm_num
    rw [mul_assoc]
    calc (2410000000 : ℝ) < 10700000000 * 0.2253 := by norm_num
      _ < nRadRatePref * (nIV_dE_nist ^ 2 * nIV_f_ci_nist) :=
        mul_lt_mul hP_lo (le_of_lt hm) (by norm_num) (by linarith only [hP_lo])
  have hA_hi : nRadRatePref * nIV_dE_nist ^ 2 * nIV_f_ci_nist < (2426000000 : ℝ) := by
    have hsq_pos : (0 : ℝ) < nIV_dE_nist ^ 2 := by positivity
    have hsq : nIV_dE_nist ^ 2 < (0.35467 : ℝ) := by nlinarith only [hdEn_lo, hdEn_hi]
    have hm : nIV_dE_nist ^ 2 * nIV_f_ci_nist < (0.2262 : ℝ) := by nlinarith only [hsq_pos, hsq, hfn_lo, hfn_hi]
    have hm_pos : (0 : ℝ) < nIV_dE_nist ^ 2 * nIV_f_ci_nist := by nlinarith only [hsq_pos, hfn_lo]
    have hP_lo : (10700000000 : ℝ) < nRadRatePref := by norm_num
    have hP_hi : nRadRatePref < (10720000000 : ℝ) := by norm_num
    rw [mul_assoc]
    calc nRadRatePref * (nIV_dE_nist ^ 2 * nIV_f_ci_nist) < 10720000000 * 0.2262 :=
        mul_lt_mul hP_hi (le_of_lt hm) hm_pos (by norm_num)
      _ < (2426000000 : ℝ) := by norm_num
  have hA_pos : (0 : ℝ) < nRadRatePref * nIV_dE_nist ^ 2 * nIV_f_ci_nist := lt_trans (by norm_num) hA_lo
  have hd1_pos : (0 : ℝ) < (radOvDipSq nOrb2sIV nOrb2sIV_1P nOrb2pIV_1P : ℝ) := by linarith only [hd1_lo]
  refine ⟨by nlinarith only [h2s_lo, h11_hi, hHa_lo], by nlinarith only [h2s_hi, h11_lo, hHa_hi],
    by nlinarith only [h2s_lo, hEci_hi, hHa_lo], by nlinarith only [h2s_hi, hEci_lo, hHa_hi],
    by nlinarith only [h11_lo, hEci_hi, hHa_lo], by nlinarith only [h11_hi, hEci_lo, hHa_hi],
    by nlinarith only [h3p_lo, hEci_hi, hHa_lo], by nlinarith only [h3p_hi, hEci_lo, hHa_hi],
    hlam3p.1, hlam3p.2, hE1P_lo, hE1P_hi,
    by nlinarith only [hE1P_lo, hEci_hi, hHa_lo], by nlinarith only [hE1P_hi, hEci_lo, hHa_hi],
    hlam1p.1, hlam1p.2, by linarith only [hD_lo], by linarith only [hD_hi],
    by rw [lt_div_iff₀ hd1_pos]; nlinarith only [hD2_lo, hd1_hi],
    by rw [div_lt_iff₀ hd1_pos]; nlinarith only [hD2_hi, hd1_lo],
    by nlinarith only [h1p11_lo, hEci_hi, hd1_lo],
    by nlinarith only [h1p11_hi, hEci_lo, hd1_lo, hd1_hi],
    by nlinarith only [hE1P_lo, hEci_hi, hD2_lo],
    by nlinarith only [hE1P_hi, hEci_lo, hD2_lo, hD2_hi],
    by linarith only [hfn_lo], by linarith only [hfn_hi],
    ?_, ?_⟩
  · rw [lt_div_iff₀ hA_pos]
    have hc : (0.411e-9 : ℝ) * (nRadRatePref * nIV_dE_nist ^ 2 * nIV_f_ci_nist) < (0.411e-9 : ℝ) * 2426000000 :=
      mul_lt_mul_of_pos_left hA_hi (by norm_num)
    linarith only [hc, show (0.411e-9 : ℝ) * 2426000000 < 1 by norm_num]
  · rw [div_lt_iff₀ hA_pos]
    have hc : (0.418e-9 : ℝ) * 2410000000 < (0.418e-9 : ℝ) * (nRadRatePref * nIV_dE_nist ^ 2 * nIV_f_ci_nist) :=
      mul_lt_mul_of_pos_left hA_lo (by norm_num)
    linarith only [hc, show (1 : ℝ) < (0.418e-9 : ℝ) * 2410000000 by norm_num]

/-! ### 5. Boron-like `N III` (`N²⁺`, `1s² 2s² 2p ²P°`) and carbon-like `N II` (`N⁺`, `1s² 2s² 2p² ³P`) -/

def nOrb2sIII : RadPoly := wilsonOrb2s nCoreExpQ (213 / 100)
def nOrb2pIII : RadPoly := [(1, 1, 23 / 10)]
def nOrb2pIII_DZ : RadPoly := [(1, 1, 21 / 10), (4 / 5, 1, 41 / 10)]

def nIIIGroundEnergy (R2s R2p : RadPoly) : ℚ :=
  nFrozenCoreQ + 2 * nValEffH R2s 0 + radJ R2s R2s +
    nValEffH R2p 1 + 2 * radJ R2s R2p - (1 / 3 : ℚ) * radGk R2s R2p 1

def nIIIH11 : ℚ := nIIIGroundEnergy nOrb2sIII nOrb2pIII
def nIIIDZ_E : ℚ := nIIIGroundEnergy nOrb2sIII nOrb2pIII_DZ
def nIIIH22 : ℚ :=
  nFrozenCoreQ + 3 * nValEffH nOrb2pIII 1 + 3 * radJ nOrb2pIII nOrb2pIII
def nIIIH12Sq : ℚ := (2 / 9 : ℚ) * (radGk nOrb2sIII nOrb2pIII 1) ^ 2

def nIII2s2p2Term (bs bp f2c g1c : ℚ) : ℚ :=
  let R2s := wilsonOrb2s nCoreExpQ bs
  let R2p : RadPoly := [(1, 1, bp)]
  nFrozenCoreQ + nValEffH R2s 0 + 2 * nValEffH R2p 1 +
    2 * radJ R2s R2p + radJ R2p R2p + f2c * radFk R2p 2 + g1c * radGk R2s R2p 1

theorem nitrogen_iii_slater_exact :
    radOverlap nOrb1s nOrb2sIII = 0 ∧
    (-52.76050 : ℚ) < nIIIH11 ∧ nIIIH11 < -52.76049 ∧
    (-52.77229 : ℚ) < nIIIDZ_E ∧ nIIIDZ_E < -52.77228 ∧
    (-51.71845 : ℚ) < nIIIH22 ∧ nIIIH22 < -51.71844 ∧
    (0.05363 : ℚ) < nIIIH12Sq ∧ nIIIH12Sq < 0.05364 ∧
    (4.694 : ℚ) < radInvCube nOrb2pIII_DZ ∧ radInvCube nOrb2pIII_DZ < 4.695 ∧
    (-52.3124 : ℚ) < nIII2s2p2Term (53 / 25) (56 / 25) (1 / 25) (-1 / 3) ∧
      nIII2s2p2Term (53 / 25) (56 / 25) (1 / 25) (-1 / 3) < -52.3123 := by
  decide +kernel

def nOrb2sII : RadPoly := wilsonOrb2s nCoreExpQ (101 / 50)
def nOrb2pII : RadPoly := [(1, 1, 211 / 100)]
def nOrb2pII_DZ : RadPoly := [(1, 1, 9 / 5), (3 / 2, 1, 18 / 5)]

def nIITermEnergy (R2s R2p : RadPoly) (f2c : ℚ) : ℚ :=
  nFrozenCoreQ + 2 * nValEffH R2s 0 + radJ R2s R2s +
    2 * nValEffH R2p 1 + 4 * radJ R2s R2p - (2 / 3 : ℚ) * radGk R2s R2p 1 +
    radJ R2p R2p + f2c * radFk R2p 2

def nIIH11_3P : ℚ := nIITermEnergy nOrb2sII nOrb2pII (-1 / 5)
def nIIDZ_3P : ℚ := nIITermEnergy nOrb2sII nOrb2pII_DZ (-1 / 5)
def nIIDZ_1D : ℚ := nIITermEnergy nOrb2sII nOrb2pII_DZ (1 / 25)
def nIIDZ_1S : ℚ := nIITermEnergy nOrb2sII nOrb2pII_DZ (2 / 5)

def nIIH22_3P : ℚ :=
  nFrozenCoreQ + 4 * nValEffH nOrb2pII 1 + 6 * radJ nOrb2pII nOrb2pII - (3 / 5 : ℚ) * radFk nOrb2pII 2
def nIIH12Sq_3P : ℚ := (1 / 9 : ℚ) * (radGk nOrb2sII nOrb2pII 1) ^ 2

def nII2s2p3Term (bs bp f2c g1c : ℚ) : ℚ :=
  let R2s := wilsonOrb2s nCoreExpQ bs
  let R2p : RadPoly := [(1, 1, bp)]
  nFrozenCoreQ + nValEffH R2s 0 + 3 * nValEffH R2p 1 +
    3 * radJ R2s R2p + 3 * radJ R2p R2p + f2c * radFk R2p 2 + g1c * radGk R2s R2p 1

theorem nitrogen_ii_slater_exact :
    radOverlap nOrb1s nOrb2sII = 0 ∧
    (-53.81219 : ℚ) < nIIH11_3P ∧ nIIH11_3P < -53.81218 ∧
    (-53.85347 : ℚ) < nIIDZ_3P ∧ nIIDZ_3P < -53.85346 ∧
    (-53.77115 : ℚ) < nIIDZ_1D ∧ nIIDZ_1D < -53.77113 ∧
    (-53.64767 : ℚ) < nIIDZ_1S ∧ nIIDZ_1S < -53.64766 ∧
    (-52.7268 : ℚ) < nIIH22_3P ∧ nIIH22_3P < -52.7267 ∧
    (0.02449 : ℚ) < nIIH12Sq_3P ∧ nIIH12Sq_3P < 0.02450 ∧
    (3.841 : ℚ) < radInvCube nOrb2pII_DZ ∧ radInvCube nOrb2pII_DZ < 3.842 ∧
    (-53.3718 : ℚ) < nII2s2p3Term (103 / 50) (52 / 25) (-6 / 25) (-2 / 3) ∧
      nII2s2p3Term (103 / 50) (52 / 25) (-6 / 25) (-2 / 3) < -53.3717 := by
  decide +kernel

/-- Complete `N III` (`N²⁺`) and `N II` (`N⁺`) ionization, CI, and VUV transition brackets:
- `I₃ = 47.281 → 47.602 eV`, `N III` static CI `1.337 eV` (`4.31%`), `2s2p² ²D → 2p ²P°` at `101.7 nm`;
- `I₂ = 28.617 → 29.419 eV`, `N II` static CI `0.602 eV` (`1.96%`), `2s2p³ ³D° → 2p² ³P` at `103.5 nm`. -/
theorem nitrogen_iii_and_ii_brackets :
    let I3_det : ℝ := ((nIVH11 : ℝ) - (nIIIH11 : ℝ)) * nHa14
    let I3_dz  : ℝ := ((nIVH11 : ℝ) - (nIIIDZ_E : ℝ)) * nHa14
    let E3_ci  : ℝ := ((nIIIH11 : ℝ) + (nIIIH22 : ℝ) -
      Real.sqrt (((nIIIH11 : ℝ) - (nIIIH22 : ℝ)) ^ 2 + 4 * (nIIIH12Sq : ℝ))) / 2
    let I2_det : ℝ := ((nIIIH11 : ℝ) - (nIIH11_3P : ℝ)) * nHa14
    let I2_dz  : ℝ := ((nIIIDZ_E : ℝ) - (nIIDZ_3P : ℝ)) * nHa14
    let E2_ci  : ℝ := ((nIIH11_3P : ℝ) + (nIIH22_3P : ℝ) -
      Real.sqrt (((nIIH11_3P : ℝ) - (nIIH22_3P : ℝ)) ^ 2 + 4 * (nIIH12Sq_3P : ℝ))) / 2
    let dE_N3_2D : ℝ := (nIII2s2p2Term (53 / 25) (56 / 25) (1 / 25) (-1 / 3) : ℝ) - (nIIIH11 : ℝ)
    let dE_N2_3D : ℝ := (nII2s2p3Term (103 / 50) (52 / 25) (-6 / 25) (-2 / 3) : ℝ) - (nIIH11_3P : ℝ)
    47.27 < I3_det ∧ I3_det < 47.29 ∧
      47.59 < I3_dz ∧ I3_dz < 47.61 ∧
      1.33 < ((nIIIH11 : ℝ) - E3_ci) * nHa14 ∧ ((nIIIH11 : ℝ) - E3_ci) * nHa14 < 1.35 ∧
      101.6 < nHcNm / (dE_N3_2D * nHa14) ∧ nHcNm / (dE_N3_2D * nHa14) < 101.8 ∧
      28.61 < I2_det ∧ I2_det < 28.63 ∧
      29.41 < I2_dz ∧ I2_dz < 29.43 ∧
      0.59 < ((nIIH11_3P : ℝ) - E2_ci) * nHa14 ∧ ((nIIH11_3P : ℝ) - E2_ci) * nHa14 < 0.61 ∧
      103.3 < nHcNm / (dE_N2_3D * nHa14) ∧ nHcNm / (dE_N2_3D * nHa14) < 103.6 := by
  dsimp only
  obtain ⟨_, h4_lo_q, h4_hi_q, _⟩ := nitrogen_iv_slater_exact
  obtain ⟨_, h3_lo_q, h3_hi_q, h3dz_lo_q, h3dz_hi_q, h322_lo_q, h322_hi_q, h312_lo_q, h312_hi_q,
      _, _, h32d_lo_q, h32d_hi_q⟩ := nitrogen_iii_slater_exact
  obtain ⟨_, h2_lo_q, h2_hi_q, h2dz_lo_q, h2dz_hi_q, _, _, _, _, h222_lo_q, h222_hi_q,
      h212_lo_q, h212_hi_q, _, _, h23d_lo_q, h23d_hi_q⟩ := nitrogen_ii_slater_exact
  obtain ⟨hHa_lo, hHa_hi⟩ := nHa14_bounds
  have h4_lo := rat_lt_realCast (x := (-51.02290 : ℝ)) (by norm_num) h4_lo_q
  have h4_hi := realCast_lt_rat h4_hi_q (x := (-51.02288 : ℝ)) (by norm_num)
  have h3_lo := rat_lt_realCast (x := (-52.76050 : ℝ)) (by norm_num) h3_lo_q
  have h3_hi := realCast_lt_rat h3_hi_q (x := (-52.76049 : ℝ)) (by norm_num)
  have h3dz_lo := rat_lt_realCast (x := (-52.77229 : ℝ)) (by norm_num) h3dz_lo_q
  have h3dz_hi := realCast_lt_rat h3dz_hi_q (x := (-52.77228 : ℝ)) (by norm_num)
  have h322_lo := rat_lt_realCast (x := (-51.71845 : ℝ)) (by norm_num) h322_lo_q
  have h322_hi := realCast_lt_rat h322_hi_q (x := (-51.71844 : ℝ)) (by norm_num)
  have h312_lo := rat_lt_realCast (x := (0.05363 : ℝ)) (by norm_num) h312_lo_q
  have h312_hi := realCast_lt_rat h312_hi_q (x := (0.05364 : ℝ)) (by norm_num)
  have h32d_lo := rat_lt_realCast (x := (-52.3124 : ℝ)) (by norm_num) h32d_lo_q
  have h32d_hi := realCast_lt_rat h32d_hi_q (x := (-52.3123 : ℝ)) (by norm_num)
  have h2_lo := rat_lt_realCast (x := (-53.81219 : ℝ)) (by norm_num) h2_lo_q
  have h2_hi := realCast_lt_rat h2_hi_q (x := (-53.81218 : ℝ)) (by norm_num)
  have h2dz_lo := rat_lt_realCast (x := (-53.85347 : ℝ)) (by norm_num) h2dz_lo_q
  have h2dz_hi := realCast_lt_rat h2dz_hi_q (x := (-53.85346 : ℝ)) (by norm_num)
  have h222_lo := rat_lt_realCast (x := (-52.7268 : ℝ)) (by norm_num) h222_lo_q
  have h222_hi := realCast_lt_rat h222_hi_q (x := (-52.7267 : ℝ)) (by norm_num)
  have h212_lo := rat_lt_realCast (x := (0.02449 : ℝ)) (by norm_num) h212_lo_q
  have h212_hi := realCast_lt_rat h212_hi_q (x := (0.02450 : ℝ)) (by norm_num)
  have h23d_lo := rat_lt_realCast (x := (-53.3718 : ℝ)) (by norm_num) h23d_lo_q
  have h23d_hi := realCast_lt_rat h23d_hi_q (x := (-53.3717 : ℝ)) (by norm_num)
  -- N III CI:
  set disc3 := ((nIIIH11 : ℝ) - (nIIIH22 : ℝ)) ^ 2 + 4 * (nIIIH12Sq : ℝ)
  have hd3_lo : (-1.04207 : ℝ) < (nIIIH11 : ℝ) - (nIIIH22 : ℝ) := by linarith only [h3_lo, h322_hi]
  have hd3_hi : (nIIIH11 : ℝ) - (nIIIH22 : ℝ) < -1.04203 := by linarith only [h3_hi, h322_lo]
  have hsq3_lo : (1.14030 : ℝ) < Real.sqrt disc3 :=
    lt_sqrt_of_sq_lt (by norm_num) (by dsimp only [disc3]; nlinarith only [hd3_lo, hd3_hi, h312_lo])
  have hsq3_hi : Real.sqrt disc3 < (1.14045 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by dsimp only [disc3]; nlinarith only [hd3_lo, hd3_hi, h312_hi])
  -- N II CI:
  set disc2 := ((nIIH11_3P : ℝ) - (nIIH22_3P : ℝ)) ^ 2 + 4 * (nIIH12Sq_3P : ℝ)
  have hd2_lo : (-1.0856 : ℝ) < (nIIH11_3P : ℝ) - (nIIH22_3P : ℝ) := by linarith only [h2_lo, h222_hi]
  have hd2_hi : (nIIH11_3P : ℝ) - (nIIH22_3P : ℝ) < -1.0853 := by linarith only [h2_hi, h222_lo]
  have hsq2_lo : (1.1295 : ℝ) < Real.sqrt disc2 :=
    lt_sqrt_of_sq_lt (by norm_num) (by dsimp only [disc2]; nlinarith only [hd2_lo, hd2_hi, h212_lo])
  have hsq2_hi : Real.sqrt disc2 < (1.1299 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by dsimp only [disc2]; nlinarith only [hd2_lo, hd2_hi, h212_hi])
  have hlam3 := nWavelength_bounds
    (dE := (nIII2s2p2Term (53 / 25) (56 / 25) (1 / 25) (-1 / 3) : ℝ) - (nIIIH11 : ℝ))
    (dE_lo := 0.4480) (dE_hi := 0.4483) (lam_lo := 101.6) (lam_hi := 101.8)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have hlam2 := nWavelength_bounds
    (dE := (nII2s2p3Term (103 / 50) (52 / 25) (-6 / 25) (-2 / 3) : ℝ) - (nIIH11_3P : ℝ))
    (dE_lo := 0.4403) (dE_hi := 0.4406) (lam_lo := 103.3) (lam_hi := 103.6)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by nlinarith only [h4_lo, h3_hi, hHa_lo], by nlinarith only [h4_hi, h3_lo, hHa_hi],
    by nlinarith only [h4_lo, h3dz_hi, hHa_lo], by nlinarith only [h4_hi, h3dz_lo, hHa_hi],
    by nlinarith only [h3_lo, h3_hi, h322_lo, h322_hi, hsq3_lo, hHa_lo],
    by nlinarith only [h3_lo, h3_hi, h322_lo, h322_hi, hsq3_hi, hHa_hi],
    hlam3.1, hlam3.2,
    by nlinarith only [h3_lo, h2_hi, hHa_lo], by nlinarith only [h3_hi, h2_lo, hHa_hi],
    by nlinarith only [h3dz_lo, h2dz_hi, hHa_lo], by nlinarith only [h3dz_hi, h2dz_lo, hHa_hi],
    by nlinarith only [h2_lo, h2_hi, h222_lo, h222_hi, hsq2_lo, hHa_lo],
    by nlinarith only [h2_lo, h2_hi, h222_lo, h222_hi, hsq2_hi, hHa_hi],
    hlam2.1, hlam2.2⟩

end DoubleSpacetimeTheory
