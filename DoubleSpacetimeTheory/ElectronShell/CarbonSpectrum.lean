import DoubleSpacetimeTheory.ElectronShell.Carbon
import DoubleSpacetimeTheory.ElectronShell.BoronExtended

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Carbon ionic spectra in DST: correlated Hylleraas `C⁴⁺` core, `C V` excited
# para/ortho spectrum, `C IV` (`C³⁺`) alkali-like spectrum, `C III` (`C²⁺`) `2×2` `{2s², 2p²}` CI
# & `{2s2p, 2p3d}` CI dipole interference, and `C II` (`C⁺`) ground + `2s2p²` spectrum

This module extends `DoubleSpacetimeTheory.ElectronShell.Carbon` with:
1. Exact rational 1-, 3-, and 6-term Hylleraas moments (`cHyll3*`, `cHyll6*`) for the closed
   `C⁴⁺` (`1s² ¹S₀`) core, virial energies, angular anti-correlation `⟨r₁ · r₂⟩ < 0`, positive
   mass polarization `⟨p₁ · p₂⟩ > 0`, `I₅(¹²C)`, `¹³C–¹²C` isotope shift, and `16.37 pm` core radius.
2. Complete `C V` (`C⁴⁺`) excited para/ortho spectrum (`2³S, 2¹S, 2³P, 2¹P`), exact first-order
   Slater integrals and zero-parameter rational energies, `2¹S–2³P` near-degeneracy at `Z = 6`,
   UV (`226.8 nm`) and soft-X-ray (`4.0258 nm`) wavelengths, and electric-dipole metastability.
3. Exact rational Slater evaluation of alkali-like `C IV` (`C³⁺`, `1s² nl`) on the unified
   `a = 91/16` core: 2- and 3-parameter `2s` ground states, `I₅/I₄` six-fold shell cliff,
   `2p, 3s, 3p, 3d` terms (with `3s` orthogonalized to both `1s` and `2s`), strict ordering,
   Ritz quantum defects (`Z_eff = 4`), UV doublet (`163.2 nm`) and VUV lines (`31.8, 41.7, 38.8 nm`),
   and `2²P` radiative lifetime (`4.25 ns`).
4. Exact rational Slater evaluation of beryllium-like `C III` (`C²⁺`, `1s² 2s²`): single determinant
   and `2×2` `{2s², 2p²}` CI (`7.81%` `2p²` weight, `1.919 eV` static correlation, `I₃^CI = 47.641 eV`),
   singlet–triplet excited spectrum (`2³P, 2¹P, 3³S, 3¹S`, `{2s2p, 2p3d}` CI resonance at `94.11 nm`),
   and destructive CI dipole interference (`35.6%` squared amplitude suppression,
   `f: 1.277 → 0.727–0.822`, `τ = 0.590 ns`).
5. Exact rational Slater evaluation of boron-like `C II` (`C⁺`, `1s² 2s² 2p`): 1-STO and 2-STO `2p`
   ground states (`I₂ = 24.013 → 24.317 eV`), `2×2` `{2s² 2p, 2p³}` CI (`4.73%` weight,
   `1.139 eV` static correlation), and `2s2p²` (`⁴P, ²D, ²S, ²P`) spectrum (`132.3 nm` VUV line).
-/

open Real MeasureTheory

namespace DoubleSpacetimeTheory

/-! ### 1. Correlated Hylleraas `C⁴⁺` (`1s² ¹S₀`) ground state (`Z = 6`) -/

/-- Potential weight `-4 Z s u + (s² - t²)` at `Z = 6` (`-24 s u + s² - t²`). -/
def wPotC : HyllPoly := [(-24, 1, 0, 1), (1, 2, 0, 0), (-1, 0, 2, 0)]

def cHyllCoeffs3 : List ℚ := [1, 45 / 1000, 8 / 1000]
def cHyllCoeffs6 : List ℚ :=
  [1, 60 / 1000, 8 / 1000, -16 / 1000, 2 / 1000, -4 / 1000]

/-- Shared canonical Hylleraas `C⁴⁺` core values (certified by the exact rational theorems below
and reused across `CarbonNeutral`, `CarbonResponse`, and `CarbonBonding`). -/
abbrev cCoreExpQ : ℚ := 91 / 16
noncomputable abbrev cCoreEnergy : ℝ := -(8281 / 256 : ℝ)

noncomputable abbrev cHyll3S : ℝ := 618533 / 500000
noncomputable abbrev cHyll3T : ℝ := 117697 / 100000
noncomputable abbrev cHyll3V : ℝ := -219798341 / 16000000
noncomputable abbrev cHyll3MP : ℝ := 11601 / 400000
noncomputable abbrev cHyll3k : ℝ := -cHyll3V / (2 * cHyll3T)
noncomputable abbrev cHyll3E : ℝ := -(cHyll3V ^ 2) / (4 * cHyll3T * cHyll3S)
noncomputable abbrev cHyll3mpAu : ℝ := cHyll3k ^ 2 * cHyll3MP / cHyll3S
noncomputable abbrev cHyll3r2 : ℝ := (3229773 / 400000 : ℝ) / (cHyll3S * cHyll3k ^ 2)
noncomputable abbrev cHyll3u2 : ℝ := (3311421 / 400000 : ℝ) / (cHyll3S * cHyll3k ^ 2)
noncomputable abbrev cHyll3s1 : ℝ := (770427 / 200000 : ℝ) / (cHyll3S * cHyll3k)
noncomputable abbrev cHyll3b1 : ℝ := (5037 / 640 : ℝ) / (cHyll3S * 3 * cHyll3k ^ 2)
noncomputable abbrev cHyll3b2 : ℝ := (4172421 / 100000 : ℝ) / (cHyll3S * 6 * cHyll3k ^ 3)

noncomputable abbrev cHyll6S : ℝ := 298993 / 250000
noncomputable abbrev cHyll6T : ℝ := 575603 / 500000
noncomputable abbrev cHyll6V : ℝ := -26718051 / 2000000
noncomputable abbrev cHyll6MP : ℝ := 3213 / 125000
noncomputable abbrev cHyll6k : ℝ := -cHyll6V / (2 * cHyll6T)
noncomputable abbrev cHyll6E : ℝ := -(cHyll6V ^ 2) / (4 * cHyll6T * cHyll6S)
noncomputable abbrev cHyll6mpAu : ℝ := cHyll6k ^ 2 * cHyll6MP / cHyll6S
noncomputable abbrev cHyll6r2 : ℝ := (30835317 / 4000000 : ℝ) / (cHyll6S * cHyll6k ^ 2)
noncomputable abbrev cHyll6u2 : ℝ := (15728931 / 2000000 : ℝ) / (cHyll6S * cHyll6k ^ 2)
noncomputable abbrev cHyll6s1 : ℝ := (1850919 / 500000 : ℝ) / (cHyll6S * cHyll6k)
noncomputable abbrev cHyll6b1 : ℝ := (7553193 / 1000000 : ℝ) / (cHyll6S * 3 * cHyll6k ^ 2)
noncomputable abbrev cHyll6b2 : ℝ := (31822521 / 800000 : ℝ) / (cHyll6S * 6 * cHyll6k ^ 3)

/-- Exact 1-term screened monopole singlet of `C⁴⁺` (`Z = 6`):
`ζ_* = 91/16`, `E₁ = -8281/256 Ha`, `⟨r₁² + r₂²⟩ = 1536/8281 a₀²`. -/
theorem carbon_ion_hylleraas_1term_exact :
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wVol) = 1 ∧
    hyllQuadForm hyllBasis1 [1] hyllKinEntry = 1 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wPotC) = -91 / 8 ∧
    hyllQuadForm hyllBasis1 [1] hyllMPEntry = 0 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wR2) = 6 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wU2) = 6 ∧
    (6 : ℚ) - 5 / 16 = 91 / 16 ∧
    -((6 : ℚ) - 5 / 16) ^ 2 = -8281 / 256 ∧
    (6 : ℚ) / (91 / 16) ^ 2 = 1536 / 8281 := by
  decide +kernel

/-- Exact rational 3-term Hylleraas (`1, u, t²`) expectation values for `C⁴⁺` (`Z = 6`)
at `c = (1, 45/1000, 8/1000)`. -/
theorem carbon_ion_hylleraas_3term_exact :
    hyllQuadForm hyllBasis3 cHyllCoeffs3 (hyllWeightedEntry wVol) = 618533 / 500000 ∧
    hyllQuadForm hyllBasis3 cHyllCoeffs3 hyllKinEntry = 117697 / 100000 ∧
    hyllQuadForm hyllBasis3 cHyllCoeffs3 (hyllWeightedEntry wPotC) = -219798341 / 16000000 ∧
    hyllQuadForm hyllBasis3 cHyllCoeffs3 hyllMPEntry = 11601 / 400000 ∧
    hyllQuadForm hyllBasis3 cHyllCoeffs3 (hyllWeightedEntry wR2) = 3229773 / 400000 ∧
    hyllQuadForm hyllBasis3 cHyllCoeffs3 (hyllWeightedEntry wU2) = 3311421 / 400000 ∧
    hyllQuadForm hyllBasis3 cHyllCoeffs3 (hyllWeightedEntry wS1) = 770427 / 200000 ∧
    hyllQuadForm hyllBasis3 cHyllCoeffs3 (hyllWeightedEntry wB1) = 5037 / 640 ∧
    hyllQuadForm hyllBasis3 cHyllCoeffs3 (hyllWeightedEntry wB2) = 4172421 / 100000 := by
  decide +kernel

/-- Exact rational 6-term Hylleraas (`1, u, t², s, s², u²`) expectation values for `C⁴⁺` (`Z = 6`)
at `c = (1, 60/1000, 8/1000, -16/1000, 2/1000, -4/1000)`. -/
theorem carbon_ion_hylleraas_6term_exact :
    hyllQuadForm hyllBasis6 cHyllCoeffs6 (hyllWeightedEntry wVol) = 298993 / 250000 ∧
    hyllQuadForm hyllBasis6 cHyllCoeffs6 hyllKinEntry = 575603 / 500000 ∧
    hyllQuadForm hyllBasis6 cHyllCoeffs6 (hyllWeightedEntry wPotC) = -26718051 / 2000000 ∧
    hyllQuadForm hyllBasis6 cHyllCoeffs6 hyllMPEntry = 3213 / 125000 ∧
    hyllQuadForm hyllBasis6 cHyllCoeffs6 (hyllWeightedEntry wR2) = 30835317 / 4000000 ∧
    hyllQuadForm hyllBasis6 cHyllCoeffs6 (hyllWeightedEntry wU2) = 15728931 / 2000000 ∧
    hyllQuadForm hyllBasis6 cHyllCoeffs6 (hyllWeightedEntry wS1) = 1850919 / 500000 ∧
    hyllQuadForm hyllBasis6 cHyllCoeffs6 (hyllWeightedEntry wB1) = 7553193 / 1000000 ∧
    hyllQuadForm hyllBasis6 cHyllCoeffs6 (hyllWeightedEntry wB2) = 31822521 / 800000 := by
  decide +kernel

/-- Virial-optimized Rayleigh–Ritz energies, correlation moments, mass-polarization shifts,
fifth ionization energies, `¹³C⁴⁺ – ¹²C⁴⁺` isotope shift (NMS + SMS), and `16.37 pm` rms core
radius of `C⁴⁺`. -/
theorem carbon_ion_hylleraas_ground_brackets :
    let r2_1 : ℝ := 1536 / 8281
    let E1_12 : ℝ := cCoreEnergy * cHa12
    let I5_1 : ℝ := -36 * cRy12 - E1_12
    let mp3_12 : ℝ := cHyll3mpAu * (cMe / cM12) * cHaInf
    let E3_12 : ℝ := cHyll3E * cHa12 + mp3_12
    let I5_3 : ℝ := -36 * cRy12 - E3_12
    let mp6_12 : ℝ := cHyll6mpAu * (cMe / cM12) * cHaInf
    let mp6_13 : ℝ := cHyll6mpAu * (cMe / cM13) * cHaInf
    let E6_12 : ℝ := cHyll6E * cHa12 + mp6_12
    let E6_13 : ℝ := cHyll6E * cHa13 + mp6_13
    let I5_6_12 : ℝ := -36 * cRy12 - E6_12
    let I5_6_13 : ℝ := -36 * cRy13 - E6_13
    let r_dot_3 : ℝ := (cHyll3r2 - cHyll3u2) / 2
    let r_dot_6 : ℝ := (cHyll6r2 - cHyll6u2) / 2
    let r_rms_pm : ℝ := Real.sqrt (cHyll6r2 / 2) * (cA0 * 1e12)
    0.1854 < r2_1 ∧ r2_1 < 0.1856 ∧
      -880.19 < E1_12 ∧ E1_12 < -880.18 ∧
      390.40 < I5_1 ∧ I5_1 < 390.41 ∧
      5.835 < cHyll3k ∧ cHyll3k < 5.837 ∧
      -32.4035 < cHyll3E ∧ cHyll3E < -32.4033 ∧
      0.1916 < cHyll3r2 ∧ cHyll3r2 < 0.1917 ∧
      r_dot_3 < -0.0024 ∧
      0.798 < cHyll3mpAu ∧ cHyll3mpAu < 0.799 ∧
      -881.71 < E3_12 ∧ E3_12 < -881.69 ∧
      391.91 < I5_3 ∧ I5_3 < 391.93 ∧
      5.802 < cHyll6k ∧ cHyll6k < 5.803 ∧
      -32.4053 < cHyll6E ∧ cHyll6E < -32.4052 ∧
      0.1914 < cHyll6r2 ∧ cHyll6r2 < 0.1915 ∧
      r_dot_6 < -0.0019 ∧
      0.723 < cHyll6mpAu ∧ cHyll6mpAu < 0.724 ∧
      8.99e-4 < mp6_12 ∧ mp6_12 < 9.01e-4 ∧
      -881.76 < E6_12 ∧ E6_12 < -881.74 ∧
      391.96 < I5_6_12 ∧ I5_6_12 < 391.98 ∧
      1.45e-3 < I5_6_13 - I5_6_12 ∧ I5_6_13 - I5_6_12 < 1.46e-3 ∧
      16.36 < r_rms_pm ∧ r_rms_pm < 16.38 := by
  dsimp only
  have hr_lo : (0.3093 : ℝ) < Real.sqrt (cHyll6r2 / 2) :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hr_hi : Real.sqrt (cHyll6r2 / 2) < (0.3095 : ℝ) :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have ha0_lo : (52.917 : ℝ) < cA0 * 1e12 := by norm_num
  have ha0_hi : cA0 * 1e12 < (52.918 : ℝ) := by norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by nlinarith only [hr_lo, ha0_lo], by nlinarith only [hr_hi, ha0_hi]⟩

/-! ### 2. Singly excited para–ortho spectrum of `C V` (`C⁴⁺`) -/

def cExc1s6 : RadPoly := [(1, 0, 6)]
def cExc2sUnscr : RadPoly := [(1, 0, 3), (-3, 1, 3)]
def cExc2pUnscr : RadPoly := [(1, 1, 3)]
def cExc2pScr5 : RadPoly := [(1, 1, 5 / 2)]

/-- Orthogonalized `2s` orbital `R_{2s}(r) = (1 - (6 + b)/3 · r) e^{-b r}` on `1s(6)`. -/
def cExc2sOrth (b : ℚ) : RadPoly := [(1, 0, b), (-(6 + b) / 3, 1, b)]

def cOneElecH (R : RadPoly) (l : ℕ) : ℚ :=
  let dR := radDerivBP R
  let T := (1 / 2 : ℚ) * radOverlap dR dR +
    ((l * (l + 1) : ℕ) : ℚ) / 2 * radInt (radMul R R)
  let V := -6 * radInt ((radMul R R).map fun (c, n, a) => (c, n + 1, a))
  (T + V) / radNormSq R

def cExc2SEnergy (b : ℚ) (singlet : Bool) : ℚ :=
  let R2s := cExc2sOrth b
  let J := radJ cExc1s6 R2s
  let K := radK cExc1s6 R2s 0
  cOneElecH cExc1s6 0 + cOneElecH R2s 0 + if singlet then J + K else J - K

def cExc2PEnergy (b : ℚ) (singlet : Bool) : ℚ :=
  let R2p : RadPoly := [(1, 1, b / 2)]
  let J := radJ cExc1s6 R2p
  let K := radK cExc1s6 R2p 1
  cOneElecH cExc1s6 0 + cOneElecH R2p 1 + if singlet then J + K else J - K

def cExc21S_H11 : ℚ := 2 * cOneElecH cExc1s6 0 + radJ cExc1s6 cExc1s6
def cExc21S_H22 : ℚ := cExc2SEnergy (51 / 20) true
def cExc21S_H12Sq : ℚ :=
  let R2s := cExc2sOrth (51 / 20)
  let r0 := slaterRk (radMul cExc1s6 cExc1s6) (radMul cExc1s6 R2s) 0
  2 * r0 ^ 2 / (radNormSq cExc1s6 ^ 3 * radNormSq R2s)

/-- Exact first-order rational Slater integrals at `Z = 6`, zero-parameter `(a = 6, b = 5)`
`2³P` / `2¹P` energies, and variational witness rational values for `C V` (`C⁴⁺`). -/
theorem carbon_v_excited_slater_exact :
    radJ cExc1s6 cExc2sUnscr = 34 / 27 ∧
    radK cExc1s6 cExc2sUnscr 0 = 32 / 243 ∧
    radJ cExc1s6 cExc2pUnscr = 118 / 81 ∧
    radK cExc1s6 cExc2pUnscr 1 = 224 / 2187 ∧
    cExc2PEnergy 5 false = -69622891987 / 3282709384 ∧
    cExc2PEnergy 5 true = -69219691987 / 3282709384 ∧
    radOverlap cExc1s6 (cExc2sOrth (11 / 4)) = 0 ∧
    radOverlap cExc1s6 (cExc2sOrth (51 / 20)) = 0 ∧
    (-21.41578 : ℚ) < cExc2SEnergy (11 / 4) false ∧ cExc2SEnergy (11 / 4) false < -21.41577 ∧
    cExc21S_H11 = -129 / 4 ∧
    (-21.24348 : ℚ) < cExc21S_H22 ∧ cExc21S_H22 < -21.24347 ∧
    (0.34244 : ℚ) < cExc21S_H12Sq ∧ cExc21S_H12Sq < 0.34245 ∧
    (-21.21486 : ℚ) < cExc2PEnergy (26 / 5) false ∧ cExc2PEnergy (26 / 5) false < -21.21485 ∧
    (-21.08685 : ℚ) < cExc2PEnergy (49 / 10) true ∧ cExc2PEnergy (49 / 10) true < -21.08684 := by
  decide +kernel

/-- Complete `C V` (`C⁴⁺`) excited term brackets, near-degeneracy of `2¹S₀` and `2³P` at `Z = 6`,
and signature radiative lines (`2³P → 2³S` UV triplet at `226.8 nm`, `2¹P → 1¹S` soft-X-ray
resonance at `4.0258 nm`). -/
theorem carbon_v_excited_ordering_and_lines :
    let E_11S : ℝ := cHyll6E
    let E_23S : ℝ := (cExc2SEnergy (11 / 4) false : ℝ)
    let E_21S : ℝ := ((cExc21S_H11 : ℝ) + (cExc21S_H22 : ℝ) +
      Real.sqrt (((cExc21S_H11 : ℝ) - (cExc21S_H22 : ℝ)) ^ 2 + 4 * (cExc21S_H12Sq : ℝ))) / 2
    let E_23P : ℝ := (cExc2PEnergy (26 / 5) false : ℝ)
    let E_21P : ℝ := (cExc2PEnergy (49 / 10) true : ℝ)
    (-21.2125 : ℝ) < E_21S ∧ E_21S < -21.2124 ∧
      E_11S < E_23S ∧ E_23S < E_23P ∧ E_23P < E_21S ∧ E_21S < E_21P ∧ E_21P < -18 ∧
      (E_21S - E_23P) * cHa12 < 0.068 ∧
      226.7 < cHcNm / ((E_23P - E_23S) * cHa12) ∧ cHcNm / ((E_23P - E_23S) * cHa12) < 226.9 ∧
      4.025 < cHcNm / ((E_21P - E_11S) * cHa12) ∧ cHcNm / ((E_21P - E_11S) * cHa12) < 4.027 := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, h23s_lo_q, h23s_hi_q, h11_q, h22_lo_q, h22_hi_q,
      h12_lo_q, h12_hi_q, h23p_lo_q, h23p_hi_q, h21p_lo_q, h21p_hi_q⟩ :=
    carbon_v_excited_slater_exact
  have h23s_lo := rat_lt_realCast (x := (-21.41578 : ℝ)) (by norm_num) h23s_lo_q
  have h23s_hi := realCast_lt_rat h23s_hi_q (x := (-21.41577 : ℝ)) (by norm_num)
  have h11 : (cExc21S_H11 : ℝ) = -129 / 4 := by exact_mod_cast h11_q
  have h22_lo := rat_lt_realCast (x := (-21.24348 : ℝ)) (by norm_num) h22_lo_q
  have h22_hi := realCast_lt_rat h22_hi_q (x := (-21.24347 : ℝ)) (by norm_num)
  have h12_lo := rat_lt_realCast (x := (0.34244 : ℝ)) (by norm_num) h12_lo_q
  have h12_hi := realCast_lt_rat h12_hi_q (x := (0.34245 : ℝ)) (by norm_num)
  have h23p_lo := rat_lt_realCast (x := (-21.21486 : ℝ)) (by norm_num) h23p_lo_q
  have h23p_hi := realCast_lt_rat h23p_hi_q (x := (-21.21485 : ℝ)) (by norm_num)
  have h21p_lo := rat_lt_realCast (x := (-21.08685 : ℝ)) (by norm_num) h21p_lo_q
  have h21p_hi := realCast_lt_rat h21p_hi_q (x := (-21.08684 : ℝ)) (by norm_num)
  set disc := ((cExc21S_H11 : ℝ) - (cExc21S_H22 : ℝ)) ^ 2 + 4 * (cExc21S_H12Sq : ℝ)
  have hdiff_lo : (-11.00654 : ℝ) < (cExc21S_H11 : ℝ) - (cExc21S_H22 : ℝ) := by linarith only [h11, h22_hi]
  have hdiff_hi : (cExc21S_H11 : ℝ) - (cExc21S_H22 : ℝ) < -11.00651 := by linarith only [h11, h22_lo]
  have hsq_lo : (11.06855 : ℝ) < Real.sqrt disc :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hdiff_lo, hdiff_hi, h12_lo])
  have hsq_hi : Real.sqrt disc < (11.06865 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by nlinarith only [hdiff_lo, hdiff_hi, h12_hi])
  set E21S := ((cExc21S_H11 : ℝ) + (cExc21S_H22 : ℝ) + Real.sqrt disc) / 2
  have h21s_lo : (-21.2125 : ℝ) < E21S := by dsimp only [E21S]; linarith only [h11, h22_lo, hsq_lo]
  have h21s_hi : E21S < (-21.2124 : ℝ) := by dsimp only [E21S]; linarith only [h11, h22_hi, hsq_hi]
  have h11s_lo : (-32.4053 : ℝ) < cHyll6E := by norm_num
  have h11s_hi : cHyll6E < (-32.4052 : ℝ) := by norm_num
  obtain ⟨hHa_lo, hHa_hi⟩ := cHa12_bounds
  have hlam1 := cWavelength_bounds (dE := (cExc2PEnergy (26 / 5) false : ℝ) - (cExc2SEnergy (11 / 4) false : ℝ))
    (dE_lo := 0.20090) (dE_hi := 0.20094) (lam_lo := 226.7) (lam_hi := 226.9)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have hlam2 := cWavelength_bounds (dE := (cExc2PEnergy (49 / 10) true : ℝ) - cHyll6E)
    (dE_lo := 11.3183) (dE_hi := 11.3185) (lam_lo := 4.025) (lam_hi := 4.027)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨h21s_lo, h21s_hi, by linarith, by linarith, by linarith, by linarith, by linarith,
    by nlinarith only [h21s_hi, h23p_lo, hHa_lo, hHa_hi],
    hlam1.1, hlam1.2, hlam2.1, hlam2.2⟩

/-! ### 3. Unified frozen core `1s(91/16)²` and `C IV` (`C³⁺`) alkali-like spectrum -/

def cOrb1s : RadPoly := [(1, 0, cCoreExpQ)]
def cFrozenCoreQ : ℚ := -8281 / 256

/-- Effective one-electron valence energy `h_eff(nl) = h_nl + 2 J(1s, nl) - K(1s, nl)` on the
unified `1s(91/16)²` core at `Z = 6`. -/
def cValEffH (R : RadPoly) (l : ℕ) : ℚ :=
  cOneElecH R l + 2 * radJ cOrb1s R - radK cOrb1s R l

def cDetEnergy (R : RadPoly) (l : ℕ) : ℚ := cFrozenCoreQ + cValEffH R l

def cOrb2sIV : RadPoly := wilsonOrb2s cCoreExpQ (39 / 20)
def cOrb2sIV_3p : RadPoly :=
  let p1 := wilsonOrb2s cCoreExpQ (11 / 5)
  let p2 := wilsonOrb2s cCoreExpQ 4
  p1 ++ p2.map fun (c, n, a) => (-(9 / 10 : ℚ) * c, n, a)
def cOrb2pIV : RadPoly := [(1, 1, 211 / 100)]
def cOrb3sIV : RadPoly :=
  let raw : RadPoly := [(1, 2, 121 / 100)]
  let s1 := radOverlap cOrb1s raw / radNormSq cOrb1s
  let p1 := raw ++ cOrb1s.map fun (c, n, a) => (-s1 * c, n, a)
  let s2 := radOverlap cOrb2sIV p1 / radNormSq cOrb2sIV
  p1 ++ cOrb2sIV.map fun (c, n, a) => (-s2 * c, n, a)
def cOrb3pIV : RadPoly :=
  let raw : RadPoly := [(1, 2, 121 / 100)]
  let s := radOverlap cOrb2pIV raw / radNormSq cOrb2pIV
  raw ++ cOrb2pIV.map fun (c, n, a) => (-s * c, n, a)
def cOrb3dIV : RadPoly := [(1, 2, 4 / 3)]

/-- Exact rational Slater evaluations for `C IV` (`C³⁺`) on the unified `1s(91/16)²` core,
including 2- and 3-parameter `2s` ground states, all `2p, 3s, 3p, 3d` excited states (with exact
orthogonality of `3s` to both `1s` and `2s` and of `3p` to `2p`), mean/rms radii, and the
`2s–2p` squared radial dipole matrix element. -/
theorem carbon_iv_slater_exact :
    radOverlap cOrb1s cOrb2sIV = 0 ∧
    radOverlap cOrb1s cOrb2sIV_3p = 0 ∧
    radOverlap cOrb1s cOrb3sIV = 0 ∧
    radOverlap cOrb2sIV cOrb3sIV = 0 ∧
    radOverlap cOrb2pIV cOrb3pIV = 0 ∧
    (-34.68957 : ℚ) < cDetEnergy cOrb2sIV 0 ∧ cDetEnergy cOrb2sIV 0 < -34.68956 ∧
    (-34.71281 : ℚ) < cDetEnergy cOrb2sIV_3p 0 ∧ cDetEnergy cOrb2sIV_3p 0 < -34.71280 ∧
    (-34.41040 : ℚ) < cDetEnergy cOrb2pIV 1 ∧ cDetEnergy cOrb2pIV 1 < -34.41039 ∧
    (-33.31867 : ℚ) < cDetEnergy cOrb3sIV 0 ∧ cDetEnergy cOrb3sIV 0 < -33.31866 ∧
    (-33.25499 : ℚ) < cDetEnergy cOrb3pIV 1 ∧ cDetEnergy cOrb3pIV 1 < -33.25498 ∧
    (-33.23693 : ℚ) < cDetEnergy cOrb3dIV 2 ∧ cDetEnergy cOrb3dIV 2 < -33.23692 ∧
    (0.2637 : ℚ) < radMoment cOrb1s 1 ∧ radMoment cOrb1s 1 < 0.2638 ∧
    (1.3289 : ℚ) < radMoment cOrb2sIV 1 ∧ radMoment cOrb2sIV 1 < 1.3291 ∧
    (2.102 : ℚ) < radMoment cOrb2sIV 2 ∧ radMoment cOrb2sIV 2 < 2.103 ∧
    (1.5163 : ℚ) < radTransProd cOrb2sIV cOrb2pIV 1 1 ∧
      radTransProd cOrb2sIV cOrb2pIV 1 1 < 1.5165 := by
  decide +kernel

/-- Complete `C IV` (`C³⁺`) spectroscopic brackets: `I₄ = 63.724 → 64.356 eV`, six-fold
`n = 1 → n = 2` shell cliff (`I₅/I₄ = 6.13`), strict level ordering `2²S < 2²P < 3²S < 3²P < 3²D`,
Ritz quantum defects (`δ_{2s} = 0.152`, `δ_{3s} = 0.130`, `δ_{2p} = 0.031`, `δ_{3p} = 0.031`,
`δ_{3d} = 0.0006`), astrophysical UV doublet (`163.2 nm`) and VUV lines (`31.8, 41.7, 38.8 nm`),
oscillator strength (`f = 0.2822`), and radiative lifetime (`τ = 4.25 ns`). -/
theorem carbon_iv_spectrum_and_lifetime :
    let E2s : ℝ := (cDetEnergy cOrb2sIV 0 : ℝ)
    let E2s3 : ℝ := (cDetEnergy cOrb2sIV_3p 0 : ℝ)
    let E2p : ℝ := (cDetEnergy cOrb2pIV 1 : ℝ)
    let E3s : ℝ := (cDetEnergy cOrb3sIV 0 : ℝ)
    let E3p : ℝ := (cDetEnergy cOrb3pIV 1 : ℝ)
    let E3d : ℝ := (cDetEnergy cOrb3dIV 2 : ℝ)
    let I4_2p : ℝ := (cCoreEnergy - E2s) * cHa12
    let I4_3p : ℝ := (cCoreEnergy - E2s3) * cHa12
    let I5_1 : ℝ := -36 * cRy12 - cCoreEnergy * cHa12
    let dE_2p2s : ℝ := E2p - E2s
    let f_2s2p : ℝ := (2 / 3 : ℝ) * dE_2p2s * (radTransProd cOrb2sIV cOrb2pIV 1 1 : ℝ)
    let A_2p2s : ℝ := cRadRatePref * dE_2p2s ^ 2 * f_2s2p
    let δ_2s : ℝ := 2 - 4 / Real.sqrt (2 * (cCoreEnergy - E2s))
    let δ_3s : ℝ := 3 - 4 / Real.sqrt (2 * (cCoreEnergy - E3s))
    let δ_2p : ℝ := 2 - 4 / Real.sqrt (2 * (cCoreEnergy - E2p))
    63.72 < I4_2p ∧ I4_2p < 63.73 ∧
      64.35 < I4_3p ∧ I4_3p < 64.36 ∧
      6.12 < I5_1 / I4_2p ∧ I5_1 / I4_2p < 6.13 ∧
      E2s < E2p ∧ E2p < E3s ∧ E3s < E3p ∧ E3p < E3d ∧ E3d < cCoreEnergy ∧
      0.151 < δ_2s ∧ δ_2s < 0.153 ∧
      0.129 < δ_3s ∧ δ_3s < 0.131 ∧
      0.030 < δ_2p ∧ δ_2p < 0.032 ∧
      163.1 < cHcNm / (dE_2p2s * cHa12) ∧ cHcNm / (dE_2p2s * cHa12) < 163.4 ∧
      31.7 < cHcNm / ((E3p - E2s) * cHa12) ∧ cHcNm / ((E3p - E2s) * cHa12) < 31.9 ∧
      41.6 < cHcNm / ((E3s - E2p) * cHa12) ∧ cHcNm / ((E3s - E2p) * cHa12) < 41.9 ∧
      38.7 < cHcNm / ((E3d - E2p) * cHa12) ∧ cHcNm / ((E3d - E2p) * cHa12) < 39.0 ∧
      0.281 < f_2s2p ∧ f_2s2p < 0.283 ∧
      4.23e-9 < 1 / A_2p2s ∧ 1 / A_2p2s < 4.26e-9 := by
  dsimp only
  obtain ⟨_, _, _, _, _, h2s_lo_q, h2s_hi_q, h2s3_lo_q, h2s3_hi_q,
      h2p_lo_q, h2p_hi_q, h3s_lo_q, h3s_hi_q, h3p_lo_q, h3p_hi_q, h3d_lo_q, h3d_hi_q,
      _, _, _, _, _, _, hdip_lo_q, hdip_hi_q⟩ := carbon_iv_slater_exact
  have h2s_lo := rat_lt_realCast (x := (-34.68957 : ℝ)) (by norm_num) h2s_lo_q
  have h2s_hi := realCast_lt_rat h2s_hi_q (x := (-34.68956 : ℝ)) (by norm_num)
  have h2s3_lo := rat_lt_realCast (x := (-34.71281 : ℝ)) (by norm_num) h2s3_lo_q
  have h2s3_hi := realCast_lt_rat h2s3_hi_q (x := (-34.71280 : ℝ)) (by norm_num)
  have h2p_lo := rat_lt_realCast (x := (-34.41040 : ℝ)) (by norm_num) h2p_lo_q
  have h2p_hi := realCast_lt_rat h2p_hi_q (x := (-34.41039 : ℝ)) (by norm_num)
  have h3s_lo := rat_lt_realCast (x := (-33.31867 : ℝ)) (by norm_num) h3s_lo_q
  have h3s_hi := realCast_lt_rat h3s_hi_q (x := (-33.31866 : ℝ)) (by norm_num)
  have h3p_lo := rat_lt_realCast (x := (-33.25499 : ℝ)) (by norm_num) h3p_lo_q
  have h3p_hi := realCast_lt_rat h3p_hi_q (x := (-33.25498 : ℝ)) (by norm_num)
  have h3d_lo := rat_lt_realCast (x := (-33.23693 : ℝ)) (by norm_num) h3d_lo_q
  have h3d_hi := realCast_lt_rat h3d_hi_q (x := (-33.23692 : ℝ)) (by norm_num)
  have hdip_lo := rat_lt_realCast (x := (1.5163 : ℝ)) (by norm_num) hdip_lo_q
  have hdip_hi := realCast_lt_rat hdip_hi_q (x := (1.5165 : ℝ)) (by norm_num)
  obtain ⟨hHa_lo, hHa_hi⟩ := cHa12_bounds
  obtain ⟨hP_lo, hP_hi⟩ := beRadRatePref_bounds
  have hcore : cCoreEnergy = -(8281 / 256 : ℝ) := rfl
  have hI4_lo : (63.72 : ℝ) < (cCoreEnergy - (cDetEnergy cOrb2sIV 0 : ℝ)) * cHa12 := by
    norm_num [hcore]; nlinarith only [h2s_hi, hHa_lo]
  have hI4_hi : (cCoreEnergy - (cDetEnergy cOrb2sIV 0 : ℝ)) * cHa12 < 63.73 := by
    norm_num [hcore]; nlinarith only [h2s_lo, hHa_hi]
  have hI43_lo : (64.35 : ℝ) < (cCoreEnergy - (cDetEnergy cOrb2sIV_3p 0 : ℝ)) * cHa12 := by
    norm_num [hcore]; nlinarith only [h2s3_hi, hHa_lo]
  have hI43_hi : (cCoreEnergy - (cDetEnergy cOrb2sIV_3p 0 : ℝ)) * cHa12 < 64.36 := by
    norm_num [hcore]; nlinarith only [h2s3_lo, hHa_hi]
  have hI5_lo : (390.40 : ℝ) < -36 * cRy12 - cCoreEnergy * cHa12 := by norm_num
  have hI5_hi : -36 * cRy12 - cCoreEnergy * cHa12 < 390.41 := by norm_num
  -- Quantum defects
  have hsq2s_lo : (2.1642 : ℝ) < Real.sqrt (2 * (cCoreEnergy - (cDetEnergy cOrb2sIV 0 : ℝ))) :=
    lt_sqrt_of_sq_lt (by norm_num) (by rw [hcore]; linarith only [h2s_hi])
  have hsq2s_hi : Real.sqrt (2 * (cCoreEnergy - (cDetEnergy cOrb2sIV 0 : ℝ))) < 2.1643 :=
    sqrt_lt_of_lt_sq (by rw [hcore]; linarith only [h2s_hi]) (by norm_num) (by rw [hcore]; linarith only [h2s_lo])
  have hsq3s_lo : (1.3935 : ℝ) < Real.sqrt (2 * (cCoreEnergy - (cDetEnergy cOrb3sIV 0 : ℝ))) :=
    lt_sqrt_of_sq_lt (by norm_num) (by rw [hcore]; linarith only [h3s_hi])
  have hsq3s_hi : Real.sqrt (2 * (cCoreEnergy - (cDetEnergy cOrb3sIV 0 : ℝ))) < 1.3936 :=
    sqrt_lt_of_lt_sq (by rw [hcore]; linarith only [h3s_hi]) (by norm_num) (by rw [hcore]; linarith only [h3s_lo])
  have hsq2p_lo : (2.0311 : ℝ) < Real.sqrt (2 * (cCoreEnergy - (cDetEnergy cOrb2pIV 1 : ℝ))) :=
    lt_sqrt_of_sq_lt (by norm_num) (by rw [hcore]; linarith only [h2p_hi])
  have hsq2p_hi : Real.sqrt (2 * (cCoreEnergy - (cDetEnergy cOrb2pIV 1 : ℝ))) < 2.0312 :=
    sqrt_lt_of_lt_sq (by rw [hcore]; linarith only [h2p_hi]) (by norm_num) (by rw [hcore]; linarith only [h2p_lo])
  have hlam1 := cWavelength_bounds (dE := (cDetEnergy cOrb2pIV 1 : ℝ) - (cDetEnergy cOrb2sIV 0 : ℝ))
    (dE_lo := 0.27915) (dE_hi := 0.27918) (lam_lo := 163.1) (lam_hi := 163.4)
    (by norm_num) (by linarith only [h2p_lo, h2s_hi]) (by linarith only [h2p_hi, h2s_lo]) (by norm_num) (by norm_num) (by norm_num)
  have hlam2 := cWavelength_bounds (dE := (cDetEnergy cOrb3pIV 1 : ℝ) - (cDetEnergy cOrb2sIV 0 : ℝ))
    (dE_lo := 1.4345) (dE_hi := 1.4347) (lam_lo := 31.7) (lam_hi := 31.9)
    (by norm_num) (by linarith only [h3p_lo, h2s_hi]) (by linarith only [h3p_hi, h2s_lo]) (by norm_num) (by norm_num) (by norm_num)
  have hlam3 := cWavelength_bounds (dE := (cDetEnergy cOrb3sIV 0 : ℝ) - (cDetEnergy cOrb2pIV 1 : ℝ))
    (dE_lo := 1.0917) (dE_hi := 1.0918) (lam_lo := 41.6) (lam_hi := 41.9)
    (by norm_num) (by linarith only [h3s_lo, h2p_hi]) (by linarith only [h3s_hi, h2p_lo]) (by norm_num) (by norm_num) (by norm_num)
  have hlam4 := cWavelength_bounds (dE := (cDetEnergy cOrb3dIV 2 : ℝ) - (cDetEnergy cOrb2pIV 1 : ℝ))
    (dE_lo := 1.1734) (dE_hi := 1.1736) (lam_lo := 38.7) (lam_hi := 39.0)
    (by norm_num) (by linarith only [h3d_lo, h2p_hi]) (by linarith only [h3d_hi, h2p_lo]) (by norm_num) (by norm_num) (by norm_num)
  set dE := (cDetEnergy cOrb2pIV 1 : ℝ) - (cDetEnergy cOrb2sIV 0 : ℝ)
  have hdE_lo : (0.27915 : ℝ) < dE := by linarith only [h2p_lo, h2s_hi]
  have hdE_hi : dE < 0.27918 := by linarith only [h2p_hi, h2s_lo]
  set f := (2 / 3 : ℝ) * dE * (radTransProd cOrb2sIV cOrb2pIV 1 1 : ℝ)
  have hf_lo : (0.2821 : ℝ) < f := by dsimp only [f]; nlinarith only [hdE_lo, hdip_lo]
  have hf_hi : f < 0.2823 := by dsimp only [f]; nlinarith only [hdE_lo, hdE_hi, hdip_lo, hdip_hi]
  have hA_lo : (234800000 : ℝ) < cRadRatePref * dE ^ 2 * f := by
    have hsq : (0.27915 : ℝ) ^ 2 < dE ^ 2 := by nlinarith only [hdE_lo]
    have hm : (0.27915 : ℝ) ^ 2 * 0.2821 < dE ^ 2 * f := by nlinarith only [hsq, hf_lo]
    have hP_lo' : (10700000000 : ℝ) < cRadRatePref := by norm_num
    rw [mul_assoc]; nlinarith only [hP_lo', hm]
  have hA_hi : cRadRatePref * dE ^ 2 * f < 236400000 := by
    have hsq : dE ^ 2 < (0.27918 : ℝ) ^ 2 := by nlinarith only [hdE_lo, hdE_hi]
    have hsq_pos : (0 : ℝ) < dE ^ 2 := by nlinarith only [hdE_lo]
    have hm : dE ^ 2 * f < (0.27918 : ℝ) ^ 2 * 0.2823 := by nlinarith only [hsq, hsq_pos, hf_lo, hf_hi]
    have hm_pos : (0 : ℝ) < dE ^ 2 * f := by nlinarith only [hsq_pos, hf_lo]
    have hP_lo' : (10700000000 : ℝ) < cRadRatePref := by norm_num
    have hP_hi' : cRadRatePref < (10720000000 : ℝ) := by norm_num
    rw [mul_assoc]; nlinarith only [hP_lo', hP_hi', hm, hm_pos]
  have hA_pos : (0 : ℝ) < cRadRatePref * dE ^ 2 * f := by linarith only [hA_lo]
  have hI4_pos : (0 : ℝ) < (cCoreEnergy - (cDetEnergy cOrb2sIV 0 : ℝ)) * cHa12 :=
    lt_trans (by norm_num) hI4_lo
  refine ⟨hI4_lo, hI4_hi, hI43_lo, hI43_hi,
    by rw [lt_div_iff₀ hI4_pos]; linarith only [hI5_lo, hI4_hi],
    by rw [div_lt_iff₀ hI4_pos]; linarith only [hI5_hi, hI4_lo],
    by linarith only [h2s_hi, h2p_lo], by linarith only [h2p_hi, h3s_lo],
    by linarith only [h3s_hi, h3p_lo], by linarith only [h3p_hi, h3d_lo],
    by rw [hcore]; linarith only [h3d_hi],
    ?_, ?_, ?_, ?_, ?_, ?_,
    hlam1.1, hlam1.2, hlam2.1, hlam2.2, hlam3.1, hlam3.2, hlam4.1, hlam4.2,
    by linarith only [hf_lo], by linarith only [hf_hi],
    ?_, ?_⟩
  · have hq : (4 : ℝ) / Real.sqrt (2 * (cCoreEnergy - (cDetEnergy cOrb2sIV 0 : ℝ))) < 1.8484 := by
      rw [div_lt_iff₀ (lt_trans (by norm_num) hsq2s_lo)]; linarith only [hsq2s_lo]
    linarith only [hq]
  · have hq : (1.8481 : ℝ) < 4 / Real.sqrt (2 * (cCoreEnergy - (cDetEnergy cOrb2sIV 0 : ℝ))) := by
      rw [lt_div_iff₀ (lt_trans (by norm_num) hsq2s_lo)]; linarith only [hsq2s_hi]
    linarith only [hq]
  · have hq : (4 : ℝ) / Real.sqrt (2 * (cCoreEnergy - (cDetEnergy cOrb3sIV 0 : ℝ))) < 2.8706 := by
      rw [div_lt_iff₀ (lt_trans (by norm_num) hsq3s_lo)]; linarith only [hsq3s_lo]
    linarith only [hq]
  · have hq : (2.8702 : ℝ) < 4 / Real.sqrt (2 * (cCoreEnergy - (cDetEnergy cOrb3sIV 0 : ℝ))) := by
      rw [lt_div_iff₀ (lt_trans (by norm_num) hsq3s_lo)]; linarith only [hsq3s_hi]
    linarith only [hq]
  · have hq : (4 : ℝ) / Real.sqrt (2 * (cCoreEnergy - (cDetEnergy cOrb2pIV 1 : ℝ))) < 1.9694 := by
      rw [div_lt_iff₀ (lt_trans (by norm_num) hsq2p_lo)]; linarith only [hsq2p_lo]
    linarith only [hq]
  · have hq : (1.9692 : ℝ) < 4 / Real.sqrt (2 * (cCoreEnergy - (cDetEnergy cOrb2pIV 1 : ℝ))) := by
      rw [lt_div_iff₀ (lt_trans (by norm_num) hsq2p_lo)]; linarith only [hsq2p_hi]
    linarith only [hq]
  · rw [lt_div_iff₀ hA_pos]
    have hmul : (4.23e-9 : ℝ) * 236400000 < 1 := by norm_num
    have hc : (4.23e-9 : ℝ) * (cRadRatePref * dE ^ 2 * f) < (4.23e-9 : ℝ) * 236400000 :=
      mul_lt_mul_of_pos_left hA_hi (by norm_num)
    linarith only [hc, hmul]
  · rw [div_lt_iff₀ hA_pos]
    have hmul : (1 : ℝ) < (4.26e-9 : ℝ) * 234800000 := by norm_num
    have hc : (4.26e-9 : ℝ) * 234800000 < (4.26e-9 : ℝ) * (cRadRatePref * dE ^ 2 * f) :=
      mul_lt_mul_of_pos_left hA_lo (by norm_num)
    linarith only [hc, hmul]

/-! ### 4. Beryllium-like `C III` (`C²⁺`, `1s² 2s²`): `2×2` CI, `{2s2p, 2p3d}` CI & dipole interference -/

def cOrb2sIII : RadPoly := wilsonOrb2s cCoreExpQ (183 / 100)
def cOrb2pIII_CI : RadPoly := [(1, 1, 193 / 100)]

def cIIIH11 : ℚ := cFrozenCoreQ + 2 * cValEffH cOrb2sIII 0 + radJ cOrb2sIII cOrb2sIII
def cIIIH22 : ℚ :=
  cFrozenCoreQ + 2 * cValEffH cOrb2pIII_CI 1 +
    radJ cOrb2pIII_CI cOrb2pIII_CI + (2 / 5 : ℚ) * radFk cOrb2pIII_CI 2
def cIIIH12Sq : ℚ := (1 / 3 : ℚ) * (radGk cOrb2sIII cOrb2pIII_CI 1) ^ 2

def c2s2pEnergy (bs bp : ℚ) (singlet : Bool) : ℚ :=
  let R2s := wilsonOrb2s cCoreExpQ bs
  let R2p : RadPoly := [(1, 1, bp)]
  let J := radJ R2s R2p
  let K := radK R2s R2p 1
  cFrozenCoreQ + cValEffH R2s 0 + cValEffH R2p 1 + if singlet then J + K else J - K

def c2s3sEnergy (bs b3 : ℚ) (singlet : Bool) : ℚ :=
  let R2s := wilsonOrb2s cCoreExpQ bs
  let raw : RadPoly := [(1, 2, b3)]
  let s1 := radOverlap cOrb1s raw / radNormSq cOrb1s
  let s2 := radOverlap R2s raw / radNormSq R2s
  let R3s := raw ++ cOrb1s.map (fun (c, n, a) => (-s1 * c, n, a)) ++
    R2s.map (fun (c, n, a) => (-s2 * c, n, a))
  let J := radJ R2s R3s
  let K := radK R2s R3s 0
  cFrozenCoreQ + cValEffH R2s 0 + cValEffH R3s 0 + if singlet then J + K else J - K

def cOrb2sIII_1P : RadPoly := wilsonOrb2s cCoreExpQ (19 / 10)
def cOrb2pIII_1P : RadPoly := [(1, 1, 19 / 10)]
def c1PH11 : ℚ := c2s2pEnergy (19 / 10) (19 / 10) true
def c1PH22 : ℚ :=
  let Rp : RadPoly := [(1, 1, 19 / 10)]
  let Rd : RadPoly := [(1, 2, 11 / 5)]
  let f0 := radJ Rp Rd
  let f2 := slaterRk (radMul Rp Rp) (radMul Rd Rd) 2 / (radNormSq Rp * radNormSq Rd)
  let g1 := radGk Rp Rd 1
  let g3 := radGk Rp Rd 3
  cFrozenCoreQ + cValEffH Rp 1 + cValEffH Rd 2 +
    f0 + (1 / 5 : ℚ) * f2 + (1 / 15 : ℚ) * g1 + (9 / 35 : ℚ) * g3
def c1PH12Sq : ℚ :=
  let Rs := cOrb2sIII_1P
  let Rp := cOrb2pIII_1P
  let Rd : RadPoly := [(1, 2, 11 / 5)]
  let r1 := slaterRk (radMul Rs Rp) (radMul Rp Rd) 1
  let r2 := slaterRk (radMul Rs Rd) (radMul Rp Rp) 2
  let normProd := radNormSq Rs * radNormSq Rp * radNormSq Rp * radNormSq Rd
  2 * ((1 / 3 : ℚ) * r1 + (1 / 5 : ℚ) * r2) ^ 2 / normProd

theorem carbon_iii_slater_exact :
    radOverlap cOrb1s cOrb2sIII = 0 ∧
    (-36.36988 : ℚ) < cIIIH11 ∧ cIIIH11 < -36.36987 ∧
    (-35.60738 : ℚ) < cIIIH22 ∧ cIIIH22 < -35.60737 ∧
    (0.05876 : ℚ) < cIIIH12Sq ∧ cIIIH12Sq < 0.05877 ∧
    (1.409 : ℚ) < radMoment cOrb2sIII 1 ∧ radMoment cOrb2sIII 1 < 1.410 ∧
    (2.363 : ℚ) < radMoment cOrb2sIII 2 ∧ radMoment cOrb2sIII 2 < 2.365 ∧
    (2.013 : ℚ) < radMoment cOrb2pIII_CI 2 ∧ radMoment cOrb2pIII_CI 2 < 2.014 := by
  decide +kernel

theorem carbon_iii_excited_slater_exact :
    (-36.19784 : ℚ) < c2s2pEnergy (19 / 10) (19 / 10) false ∧
      c2s2pEnergy (19 / 10) (19 / 10) false < -36.19783 ∧
    (-35.91298 : ℚ) < c1PH11 ∧ c1PH11 < -35.91297 ∧
    (-34.14781 : ℚ) < c1PH22 ∧ c1PH22 < -34.14780 ∧
    (0.07829 : ℚ) < c1PH12Sq ∧ c1PH12Sq < 0.07830 ∧
    (-35.3432 : ℚ) < c2s3sEnergy (39 / 20) (53 / 50) false ∧
      c2s3sEnergy (39 / 20) (53 / 50) false < -35.3429 ∧
    (-35.2827 : ℚ) < c2s3sEnergy (39 / 20) (53 / 50) true ∧
      c2s3sEnergy (39 / 20) (53 / 50) true < -35.2824 ∧
    (1.8153 : ℚ) < radOvDipSq cOrb2sIII cOrb2sIII_1P cOrb2pIII_1P ∧
      radOvDipSq cOrb2sIII cOrb2sIII_1P cOrb2pIII_1P < 1.8154 ∧
    (1.7312 : ℚ) < radOvDipSq cOrb2pIII_CI cOrb2pIII_1P cOrb2sIII_1P ∧
      radOvDipSq cOrb2pIII_CI cOrb2pIII_1P cOrb2sIII_1P < 1.7313 := by
  decide +kernel

noncomputable abbrev cIIICI_disc : ℝ :=
  ((cIIIH11 : ℝ) - (cIIIH22 : ℝ)) ^ 2 + 4 * (cIIIH12Sq : ℝ)
noncomputable abbrev cIIICI_E : ℝ :=
  ((cIIIH11 : ℝ) + (cIIIH22 : ℝ) - Real.sqrt cIIICI_disc) / 2
noncomputable abbrev cIIICI_w2p : ℝ :=
  (1 - ((cIIIH22 : ℝ) - (cIIIH11 : ℝ)) / Real.sqrt cIIICI_disc) / 2
noncomputable abbrev cIII_D_unc : ℝ :=
  Real.sqrt (radOvDipSq cOrb2sIII cOrb2sIII_1P cOrb2pIII_1P : ℝ)
noncomputable abbrev cIII_D_ci : ℝ :=
  Real.sqrt (1 - cIIICI_w2p) * cIII_D_unc -
    Real.sqrt (cIIICI_w2p / 3) * Real.sqrt (radOvDipSq cOrb2pIII_CI cOrb2pIII_1P cOrb2sIII_1P : ℝ)
noncomputable abbrev cIII_dE_nist : ℝ := 12.690 / cHa12
noncomputable abbrev cIII_f_ci_nist : ℝ := (4 / 3 : ℝ) * cIII_dE_nist * cIII_D_ci ^ 2

lemma cIIICI_E_and_w2p_bounds :
    (-36.4405 : ℝ) < cIIICI_E ∧ cIIICI_E < -36.4403 ∧
      0.0780 < cIIICI_w2p ∧ cIIICI_w2p < 0.0782 := by
  obtain ⟨_, h11_lo_q, h11_hi_q, h22_lo_q, h22_hi_q, h12_lo_q, h12_hi_q, _⟩ := carbon_iii_slater_exact
  have h11_lo := rat_lt_realCast (x := (-36.36988 : ℝ)) (by norm_num) h11_lo_q
  have h11_hi := realCast_lt_rat h11_hi_q (x := (-36.36987 : ℝ)) (by norm_num)
  have h22_lo := rat_lt_realCast (x := (-35.60738 : ℝ)) (by norm_num) h22_lo_q
  have h22_hi := realCast_lt_rat h22_hi_q (x := (-35.60737 : ℝ)) (by norm_num)
  have h12_lo := rat_lt_realCast (x := (0.05876 : ℝ)) (by norm_num) h12_lo_q
  have h12_hi := realCast_lt_rat h12_hi_q (x := (0.05877 : ℝ)) (by norm_num)
  have hd_lo : (0.76249 : ℝ) < (cIIIH22 : ℝ) - (cIIIH11 : ℝ) := by linarith
  have hd_hi : (cIIIH22 : ℝ) - (cIIIH11 : ℝ) < 0.76251 := by linarith
  have hsq_lo : (0.90356 : ℝ) < Real.sqrt cIIICI_disc :=
    lt_sqrt_of_sq_lt (by norm_num) (by dsimp only [cIIICI_disc]; nlinarith only [hd_lo, hd_hi, h12_lo])
  have hsq_hi : Real.sqrt cIIICI_disc < (0.90362 : ℝ) :=
    sqrt_lt_of_lt_sq (by dsimp only [cIIICI_disc]; positivity) (by norm_num)
      (by dsimp only [cIIICI_disc]; nlinarith only [hd_lo, hd_hi, h12_hi])
  have hsq_pos : (0 : ℝ) < Real.sqrt cIIICI_disc := lt_trans (by norm_num) hsq_lo
  have hrat_lo : (0.8438 : ℝ) < ((cIIIH22 : ℝ) - (cIIIH11 : ℝ)) / Real.sqrt cIIICI_disc := by
    rw [lt_div_iff₀ hsq_pos]; nlinarith only [hd_lo, hsq_hi]
  have hrat_hi : ((cIIIH22 : ℝ) - (cIIIH11 : ℝ)) / Real.sqrt cIIICI_disc < 0.8439 := by
    rw [div_lt_iff₀ hsq_pos]; nlinarith only [hd_hi, hsq_lo]
  exact ⟨by dsimp only [cIIICI_E]; linarith only [h11_lo, h22_lo, hsq_hi],
    by dsimp only [cIIICI_E]; linarith only [h11_hi, h22_hi, hsq_lo],
    by dsimp only [cIIICI_w2p]; linarith only [hrat_hi],
    by dsimp only [cIIICI_w2p]; linarith only [hrat_lo]⟩

/-- Complete `C III` (`C²⁺`) ground-state CI, `{2s2p, 2p3d}` `2¹P` CI (`94.11 nm`), nebular
`2³P₁ → 2¹S₀` (`187.8 nm`), destructive `2s²–2p²` CI dipole interference (`35.6%` squared
suppression, `f: 1.277 → 0.727–0.822`), and sub-nanosecond radiative lifetime (`0.590 ns`). -/
theorem carbon_iii_spectrum_and_dipole_interference :
    let E_21S : ℝ := cIIICI_E
    let E_23P : ℝ := (c2s2pEnergy (19 / 10) (19 / 10) false : ℝ)
    let E_21P_CI : ℝ := ((c1PH11 : ℝ) + (c1PH22 : ℝ) -
      Real.sqrt (((c1PH11 : ℝ) - (c1PH22 : ℝ)) ^ 2 + 4 * (c1PH12Sq : ℝ))) / 2
    let E_33S : ℝ := (c2s3sEnergy (39 / 20) (53 / 50) false : ℝ)
    let E_31S : ℝ := (c2s3sEnergy (39 / 20) (53 / 50) true : ℝ)
    let E_thr : ℝ := (cDetEnergy cOrb2sIV 0 : ℝ)
    let I3_det : ℝ := (E_thr - (cIIIH11 : ℝ)) * cHa12
    let I3_ci : ℝ := (E_thr - E_21S) * cHa12
    let dE_static : ℝ := ((cIIIH11 : ℝ) - E_21S) * cHa12
    let dE_1det : ℝ := (c1PH11 : ℝ) - E_21S
    let f_unc : ℝ := (4 / 3 : ℝ) * dE_1det * cIII_D_unc ^ 2
    let f_ci_dst : ℝ := (4 / 3 : ℝ) * dE_1det * cIII_D_ci ^ 2
    let A_ci : ℝ := cRadRatePref * cIII_dE_nist ^ 2 * cIII_f_ci_nist
    45.71 < I3_det ∧ I3_det < 45.73 ∧
      47.63 < I3_ci ∧ I3_ci < 47.65 ∧
      1.915 < dE_static ∧ dE_static < 1.924 ∧
      (-35.9564 : ℝ) < E_21P_CI ∧ E_21P_CI < -35.9561 ∧
      E_21S < E_23P ∧ E_23P < E_21P_CI ∧ E_21P_CI < E_33S ∧ E_33S < E_31S ∧ E_31S < E_thr ∧
      187.7 < cHcNm / ((E_23P - E_21S) * cHa12) ∧ cHcNm / ((E_23P - E_21S) * cHa12) < 188.0 ∧
      94.0 < cHcNm / ((E_21P_CI - E_21S) * cHa12) ∧ cHcNm / ((E_21P_CI - E_21S) * cHa12) < 94.3 ∧
      53.2 < cHcNm / ((E_33S - E_23P) * cHa12) ∧ cHcNm / ((E_33S - E_23P) * cHa12) < 53.4 ∧
      0.642 < (cIII_D_ci / cIII_D_unc) ^ 2 ∧ (cIII_D_ci / cIII_D_unc) ^ 2 < 0.646 ∧
      1.274 < f_unc ∧ f_unc < 1.280 ∧
      0.820 < f_ci_dst ∧ f_ci_dst < 0.825 ∧
      0.725 < cIII_f_ci_nist ∧ cIII_f_ci_nist < 0.729 ∧
      0.587e-9 < 1 / A_ci ∧ 1 / A_ci < 0.593e-9 := by
  dsimp only
  obtain ⟨_, h11_lo_q, h11_hi_q, _⟩ := carbon_iii_slater_exact
  obtain ⟨h3p_lo_q, h3p_hi_q, h1p11_lo_q, h1p11_hi_q, h1p22_lo_q, h1p22_hi_q, h1p12_lo_q, h1p12_hi_q,
      h33_lo_q, h33_hi_q, h31_lo_q, h31_hi_q, ht1_lo_q, ht1_hi_q, ht2_lo_q, ht2_hi_q⟩ :=
    carbon_iii_excited_slater_exact
  obtain ⟨_, _, _, _, _, hthr_lo_q, hthr_hi_q, _⟩ := carbon_iv_slater_exact
  have h11_lo := rat_lt_realCast (x := (-36.36988 : ℝ)) (by norm_num) h11_lo_q
  have h11_hi := realCast_lt_rat h11_hi_q (x := (-36.36987 : ℝ)) (by norm_num)
  have hthr_lo := rat_lt_realCast (x := (-34.68957 : ℝ)) (by norm_num) hthr_lo_q
  have hthr_hi := realCast_lt_rat hthr_hi_q (x := (-34.68956 : ℝ)) (by norm_num)
  have h3p_lo := rat_lt_realCast (x := (-36.19784 : ℝ)) (by norm_num) h3p_lo_q
  have h3p_hi := realCast_lt_rat h3p_hi_q (x := (-36.19783 : ℝ)) (by norm_num)
  have h1p11_lo := rat_lt_realCast (x := (-35.91298 : ℝ)) (by norm_num) h1p11_lo_q
  have h1p11_hi := realCast_lt_rat h1p11_hi_q (x := (-35.91297 : ℝ)) (by norm_num)
  have h1p22_lo := rat_lt_realCast (x := (-34.14781 : ℝ)) (by norm_num) h1p22_lo_q
  have h1p22_hi := realCast_lt_rat h1p22_hi_q (x := (-34.14780 : ℝ)) (by norm_num)
  have h1p12_lo := rat_lt_realCast (x := (0.07829 : ℝ)) (by norm_num) h1p12_lo_q
  have h1p12_hi := realCast_lt_rat h1p12_hi_q (x := (0.07830 : ℝ)) (by norm_num)
  have h33_lo := rat_lt_realCast (x := (-35.3432 : ℝ)) (by norm_num) h33_lo_q
  have h33_hi := realCast_lt_rat h33_hi_q (x := (-35.3429 : ℝ)) (by norm_num)
  have h31_lo := rat_lt_realCast (x := (-35.2827 : ℝ)) (by norm_num) h31_lo_q
  have h31_hi := realCast_lt_rat h31_hi_q (x := (-35.2824 : ℝ)) (by norm_num)
  have ht1_lo := rat_lt_realCast (x := (1.8153 : ℝ)) (by norm_num) ht1_lo_q
  have ht1_hi := realCast_lt_rat ht1_hi_q (x := (1.8154 : ℝ)) (by norm_num)
  have ht2_lo := rat_lt_realCast (x := (1.7312 : ℝ)) (by norm_num) ht2_lo_q
  have ht2_hi := realCast_lt_rat ht2_hi_q (x := (1.7313 : ℝ)) (by norm_num)
  obtain ⟨h21s_lo, h21s_hi, hw_lo, hw_hi⟩ := cIIICI_E_and_w2p_bounds
  obtain ⟨hHa_lo, hHa_hi⟩ := cHa12_bounds
  obtain ⟨hP_lo, hP_hi⟩ := beRadRatePref_bounds
  -- 2s2p–2p3d CI eigenvalue
  set disc1 := ((c1PH11 : ℝ) - (c1PH22 : ℝ)) ^ 2 + 4 * (c1PH12Sq : ℝ)
  have hd1_lo : (-1.76518 : ℝ) < (c1PH11 : ℝ) - (c1PH22 : ℝ) := by linarith only [h1p11_lo, h1p22_hi]
  have hd1_hi : (c1PH11 : ℝ) - (c1PH22 : ℝ) < -1.76516 := by linarith only [h1p11_hi, h1p22_lo]
  have hsq1_lo : (1.85174 : ℝ) < Real.sqrt disc1 :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hd1_lo, hd1_hi, h1p12_lo])
  have hsq1_hi : Real.sqrt disc1 < (1.85178 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by nlinarith only [hd1_lo, hd1_hi, h1p12_hi])
  set E1P := ((c1PH11 : ℝ) + (c1PH22 : ℝ) - Real.sqrt disc1) / 2
  have hE1P_lo : (-35.9564 : ℝ) < E1P := by dsimp only [E1P]; linarith only [h1p11_lo, h1p22_lo, hsq1_hi]
  have hE1P_hi : E1P < (-35.9561 : ℝ) := by dsimp only [E1P]; linarith only [h1p11_hi, h1p22_hi, hsq1_lo]
  -- Dipole amplitudes
  have hDu_lo : (1.3473 : ℝ) < cIII_D_unc := lt_sqrt_of_sq_lt (by norm_num) (by norm_num; linarith only [ht1_lo])
  have hDu_hi : cIII_D_unc < 1.3474 := sqrt_lt_of_lt_sq (by linarith only [ht1_lo]) (by norm_num) (by norm_num; linarith only [ht1_hi])
  have hd2_lo : (1.3157 : ℝ) < Real.sqrt (radOvDipSq cOrb2pIII_CI cOrb2pIII_1P cOrb2sIII_1P : ℝ) :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num; linarith only [ht2_lo])
  have hd2_hi : Real.sqrt (radOvDipSq cOrb2pIII_CI cOrb2pIII_1P cOrb2sIII_1P : ℝ) < 1.3158 :=
    sqrt_lt_of_lt_sq (by linarith only [ht2_lo]) (by norm_num) (by norm_num; linarith only [ht2_hi])
  have hc1_lo : (0.9601 : ℝ) < Real.sqrt (1 - cIIICI_w2p) := lt_sqrt_of_sq_lt (by norm_num) (by norm_num; linarith only [hw_hi])
  have hc1_hi : Real.sqrt (1 - cIIICI_w2p) < 0.9603 := sqrt_lt_of_lt_sq (by linarith only [hw_hi]) (by norm_num) (by norm_num; linarith only [hw_lo])
  have hc2_lo : (0.1612 : ℝ) < Real.sqrt (cIIICI_w2p / 3) := lt_sqrt_of_sq_lt (by norm_num) (by norm_num; linarith only [hw_lo])
  have hc2_hi : Real.sqrt (cIIICI_w2p / 3) < 0.1615 := sqrt_lt_of_lt_sq (by linarith only [hw_lo]) (by norm_num) (by norm_num; linarith only [hw_hi])
  have hDc_lo : (1.0808 : ℝ) < cIII_D_ci := by
    dsimp only [cIII_D_ci]; nlinarith only [hc1_lo, hDu_lo, hc2_lo, hc2_hi, hd2_lo, hd2_hi]
  have hDc_hi : cIII_D_ci < 1.0820 := by
    dsimp only [cIII_D_ci]; nlinarith only [hc1_lo, hc1_hi, hDu_lo, hDu_hi, hc2_lo, hd2_lo]
  have hDu_pos : (0 : ℝ) < cIII_D_unc := lt_trans (by norm_num) hDu_lo
  have hrat_lo : (0.8021 : ℝ) < cIII_D_ci / cIII_D_unc := by rw [lt_div_iff₀ hDu_pos]; nlinarith only [hDc_lo, hDu_hi]
  have hrat_hi : cIII_D_ci / cIII_D_unc < 0.8031 := by rw [div_lt_iff₀ hDu_pos]; nlinarith only [hDc_hi, hDu_lo]
  have hdE_lo : (0.5273 : ℝ) < (c1PH11 : ℝ) - cIIICI_E := by linarith only [h1p11_lo, h21s_hi]
  have hdE_hi : (c1PH11 : ℝ) - cIIICI_E < 0.5276 := by linarith only [h1p11_hi, h21s_lo]
  have hHa_pos : (0 : ℝ) < cHa12 := lt_trans (by norm_num) hHa_lo
  have hdn_lo : (0.46636 : ℝ) < cIII_dE_nist := by
    dsimp only [cIII_dE_nist]; rw [lt_div_iff₀ hHa_pos]; linarith only [hHa_hi]
  have hdn_hi : cIII_dE_nist < 0.46638 := by
    dsimp only [cIII_dE_nist]; rw [div_lt_iff₀ hHa_pos]; linarith only [hHa_lo]
  have hf_n_lo : (0.726 : ℝ) < cIII_f_ci_nist := by
    dsimp only [cIII_f_ci_nist]
    have hsq : (1.0808 : ℝ) ^ 2 < cIII_D_ci ^ 2 := by nlinarith only [hDc_lo]
    nlinarith only [hdn_lo, hsq]
  have hf_n_hi : cIII_f_ci_nist < 0.729 := by
    dsimp only [cIII_f_ci_nist]
    have hsq : cIII_D_ci ^ 2 < (1.0820 : ℝ) ^ 2 := by nlinarith only [hDc_lo, hDc_hi]
    nlinarith only [hdn_lo, hdn_hi, hsq]
  have hA_lo : (1688000000 : ℝ) < cRadRatePref * cIII_dE_nist ^ 2 * cIII_f_ci_nist := by
    have hsq : (0.21749 : ℝ) < cIII_dE_nist ^ 2 := by nlinarith only [hdn_lo]
    have hm : (0.15789 : ℝ) < cIII_dE_nist ^ 2 * cIII_f_ci_nist := by nlinarith only [hsq, hf_n_lo]
    have hP_lo' : (10700000000 : ℝ) < cRadRatePref := by norm_num
    rw [mul_assoc]
    have h1 := mul_lt_mul'' hP_lo' hm (by norm_num) (by norm_num)
    exact lt_trans (by norm_num) h1
  have hA_hi : cRadRatePref * cIII_dE_nist ^ 2 * cIII_f_ci_nist < 1703000000 := by
    have hsq : cIII_dE_nist ^ 2 < (0.21752 : ℝ) := by nlinarith only [hdn_lo, hdn_hi]
    have hsq_pos : (0 : ℝ) < cIII_dE_nist ^ 2 := sq_pos_of_pos (lt_trans (by norm_num) hdn_lo)
    have hm : cIII_dE_nist ^ 2 * cIII_f_ci_nist < (0.1586 : ℝ) := by nlinarith only [hsq, hsq_pos, hf_n_lo, hf_n_hi]
    have hm_pos : (0 : ℝ) < cIII_dE_nist ^ 2 * cIII_f_ci_nist := by nlinarith only [hsq_pos, hf_n_lo]
    have hP_lo' : (10700000000 : ℝ) < cRadRatePref := by norm_num
    have hP_hi' : cRadRatePref < (10720000000 : ℝ) := by norm_num
    rw [mul_assoc]
    have h1 := mul_lt_mul'' hP_hi' hm (by linarith only [hP_lo']) hm_pos.le
    exact lt_trans h1 (by norm_num)
  have hA_pos : (0 : ℝ) < cRadRatePref * cIII_dE_nist ^ 2 * cIII_f_ci_nist := by linarith only [hA_lo]
  have hlam_ic := cWavelength_bounds (dE := (c2s2pEnergy (19 / 10) (19 / 10) false : ℝ) - cIIICI_E)
    (dE_lo := 0.2424) (dE_hi := 0.2427) (lam_lo := 187.7) (lam_hi := 188.0)
    (by norm_num) (by linarith only [h3p_lo, h21s_hi]) (by linarith only [h3p_hi, h21s_lo]) (by norm_num) (by norm_num) (by norm_num)
  have hlam_1p := cWavelength_bounds (dE := E1P - cIIICI_E)
    (dE_lo := 0.4839) (dE_hi := 0.4844) (lam_lo := 94.0) (lam_hi := 94.3)
    (by norm_num) (by linarith only [hE1P_lo, h21s_hi]) (by linarith only [hE1P_hi, h21s_lo]) (by norm_num) (by norm_num) (by norm_num)
  have hlam_3s := cWavelength_bounds (dE := (c2s3sEnergy (39 / 20) (53 / 50) false : ℝ) -
      (c2s2pEnergy (19 / 10) (19 / 10) false : ℝ))
    (dE_lo := 0.8546) (dE_hi := 0.8550) (lam_lo := 53.2) (lam_hi := 53.4)
    (by norm_num) (by linarith only [h33_lo, h3p_hi]) (by linarith only [h33_hi, h3p_lo]) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by nlinarith only [hthr_lo, h11_hi, hHa_lo],
    by nlinarith only [hthr_hi, h11_lo, hHa_hi],
    by nlinarith only [hthr_lo, h21s_hi, hHa_lo],
    by nlinarith only [hthr_hi, h21s_lo, hHa_hi],
    by nlinarith only [h11_lo, h21s_hi, hHa_lo],
    by nlinarith only [h11_hi, h21s_lo, hHa_hi],
    hE1P_lo, hE1P_hi,
    by linarith only [h21s_hi, h3p_lo], by linarith only [h3p_hi, hE1P_lo],
    by linarith only [hE1P_hi, h33_lo], by linarith only [h33_hi, h31_lo],
    by linarith only [h31_hi, hthr_lo],
    hlam_ic.1, hlam_ic.2, hlam_1p.1, hlam_1p.2, hlam_3s.1, hlam_3s.2,
    by nlinarith only [hrat_lo], by nlinarith only [hrat_lo, hrat_hi],
    ?_, ?_, ?_, ?_, by linarith only [hf_n_lo], hf_n_hi,
    ?_, ?_⟩
  · have hsq : (1.3473 : ℝ) ^ 2 < cIII_D_unc ^ 2 := by nlinarith only [hDu_lo]
    nlinarith only [hdE_lo, hsq]
  · have hsq : cIII_D_unc ^ 2 < (1.3474 : ℝ) ^ 2 := by nlinarith only [hDu_lo, hDu_hi]
    nlinarith only [hdE_lo, hdE_hi, hsq]
  · have hsq : (1.0808 : ℝ) ^ 2 < cIII_D_ci ^ 2 := by nlinarith only [hDc_lo]
    nlinarith only [hdE_lo, hsq]
  · have hsq : cIII_D_ci ^ 2 < (1.0820 : ℝ) ^ 2 := by nlinarith only [hDc_lo, hDc_hi]
    nlinarith only [hdE_lo, hdE_hi, hsq]
  · rw [lt_div_iff₀ hA_pos]
    have hmul : (0.587e-9 : ℝ) * 1703000000 < 1 := by norm_num
    have hc : (0.587e-9 : ℝ) * (cRadRatePref * cIII_dE_nist ^ 2 * cIII_f_ci_nist) <
        (0.587e-9 : ℝ) * 1703000000 := mul_lt_mul_of_pos_left hA_hi (by norm_num)
    linarith only [hc, hmul]
  · rw [div_lt_iff₀ hA_pos]
    have hmul : (1 : ℝ) < (0.593e-9 : ℝ) * 1688000000 := by norm_num
    have hc : (0.593e-9 : ℝ) * 1688000000 <
        (0.593e-9 : ℝ) * (cRadRatePref * cIII_dE_nist ^ 2 * cIII_f_ci_nist) :=
      mul_lt_mul_of_pos_left hA_lo (by norm_num)
    linarith only [hc, hmul]

/-! ### 5. Boron-like `C II` (`C⁺`, `1s² 2s² 2p`): ground state, `2×2` CI, and `2s2p²` spectrum -/

def cOrb2sII : RadPoly := wilsonOrb2s cCoreExpQ (43 / 25)
def cOrb2pII : RadPoly := [(1, 1, 177 / 100)]
def cOrb2pII_DZ : RadPoly := [(1, 1, 8 / 5), (1, 1, 17 / 5)]

def cIIDetEnergy (R2s R2p : RadPoly) : ℚ :=
  cFrozenCoreQ + 2 * cValEffH R2s 0 + radJ R2s R2s +
    cValEffH R2p 1 + 2 * radJ R2s R2p - (1 / 3 : ℚ) * radGk R2s R2p 1

def cIIH11 : ℚ := cIIDetEnergy cOrb2sII cOrb2pII
def cIIDZ_E : ℚ := cIIDetEnergy cOrb2sII cOrb2pII_DZ
def cIIH22 : ℚ := cFrozenCoreQ + 3 * cValEffH cOrb2pII 1 + 3 * radJ cOrb2pII cOrb2pII
def cIIH12Sq : ℚ := (2 / 9 : ℚ) * (radGk cOrb2sII cOrb2pII 1) ^ 2

def cII_2s2p2Energy (f2c g1c : ℚ) : ℚ :=
  let Rs := wilsonOrb2s cCoreExpQ (7 / 4)
  let Rp : RadPoly := [(1, 1, 44 / 25)]
  cFrozenCoreQ + cValEffH Rs 0 + 2 * cValEffH Rp 1 +
    2 * radJ Rs Rp + radJ Rp Rp + f2c * radFk Rp 2 + g1c * radGk Rs Rp 1

theorem carbon_ii_slater_exact :
    radOverlap cOrb1s cOrb2sII = 0 ∧
    (-37.25239 : ℚ) < cIIH11 ∧ cIIH11 < -37.25238 ∧
    (-37.26355 : ℚ) < cIIDZ_E ∧ cIIDZ_E < -37.26354 ∧
    (-36.45161 : ℚ) < cIIH22 ∧ cIIH22 < -36.45159 ∧
    (0.03526 : ℚ) < cIIH12Sq ∧ cIIH12Sq < 0.03527 ∧
    (2.2508 : ℚ) < radInvCube cOrb2pII_DZ ∧ radInvCube cOrb2pII_DZ < 2.2510 ∧
    (-37.1161 : ℚ) < cII_2s2p2Energy (-1 / 5) (-2 / 3) ∧
      cII_2s2p2Energy (-1 / 5) (-2 / 3) < -37.1160 ∧
    (-36.9080 : ℚ) < cII_2s2p2Energy (1 / 25) (-1 / 3) ∧
      cII_2s2p2Energy (1 / 25) (-1 / 3) < -36.9079 ∧
    (-36.7966 : ℚ) < cII_2s2p2Energy (2 / 5) (-1 / 3) ∧
      cII_2s2p2Energy (2 / 5) (-1 / 3) < -36.7965 ∧
    (-36.7147 : ℚ) < cII_2s2p2Energy (-1 / 5) (1 / 3) ∧
      cII_2s2p2Energy (-1 / 5) (1 / 3) < -36.7145 := by
  decide +kernel

noncomputable abbrev cIICI_disc : ℝ :=
  ((cIIH11 : ℝ) - (cIIH22 : ℝ)) ^ 2 + 4 * (cIIH12Sq : ℝ)
noncomputable abbrev cIICI_E : ℝ :=
  ((cIIH11 : ℝ) + (cIIH22 : ℝ) - Real.sqrt cIICI_disc) / 2
noncomputable abbrev cIICI_w2p3 : ℝ :=
  (1 - ((cIIH22 : ℝ) - (cIIH11 : ℝ)) / Real.sqrt cIICI_disc) / 2

theorem carbon_ii_ground_and_excited_brackets :
    let I2_det : ℝ := ((cIIIH11 : ℝ) - (cIIH11 : ℝ)) * cHa12
    let I2_dz : ℝ := ((cIIIH11 : ℝ) - (cIIDZ_E : ℝ)) * cHa12
    let I2_ci : ℝ := (cIIICI_E - cIICI_E) * cHa12
    let dE_2D : ℝ := (cII_2s2p2Energy (1 / 25) (-1 / 3) : ℝ) - (cIIH11 : ℝ)
    24.01 < I2_det ∧ I2_det < 24.02 ∧
      24.31 < I2_dz ∧ I2_dz < 24.32 ∧
      23.22 < I2_ci ∧ I2_ci < 23.24 ∧
      (-37.2943 : ℝ) < cIICI_E ∧ cIICI_E < -37.2941 ∧
      0.0472 < cIICI_w2p3 ∧ cIICI_w2p3 < 0.0475 ∧
      1.136 < ((cIIH11 : ℝ) - cIICI_E) * cHa12 ∧ ((cIIH11 : ℝ) - cIICI_E) * cHa12 < 1.142 ∧
      9.36 < dE_2D * cHa12 ∧ dE_2D * cHa12 < 9.38 ∧
      132.1 < cHcNm / (dE_2D * cHa12) ∧ cHcNm / (dE_2D * cHa12) < 132.5 := by
  dsimp only
  obtain ⟨_, h11_lo_q, h11_hi_q, hdz_lo_q, hdz_hi_q, h22_lo_q, h22_hi_q, h12_lo_q, h12_hi_q,
      _, _, _, _, h2d_lo_q, h2d_hi_q, _⟩ := carbon_ii_slater_exact
  obtain ⟨_, hc3_lo_q, hc3_hi_q, _⟩ := carbon_iii_slater_exact
  have h11_lo := rat_lt_realCast (x := (-37.25239 : ℝ)) (by norm_num) h11_lo_q
  have h11_hi := realCast_lt_rat h11_hi_q (x := (-37.25238 : ℝ)) (by norm_num)
  have hdz_lo := rat_lt_realCast (x := (-37.26355 : ℝ)) (by norm_num) hdz_lo_q
  have hdz_hi := realCast_lt_rat hdz_hi_q (x := (-37.26354 : ℝ)) (by norm_num)
  have h22_lo := rat_lt_realCast (x := (-36.45161 : ℝ)) (by norm_num) h22_lo_q
  have h22_hi := realCast_lt_rat h22_hi_q (x := (-36.45159 : ℝ)) (by norm_num)
  have h12_lo := rat_lt_realCast (x := (0.03526 : ℝ)) (by norm_num) h12_lo_q
  have h12_hi := realCast_lt_rat h12_hi_q (x := (0.03527 : ℝ)) (by norm_num)
  have hc3_lo := rat_lt_realCast (x := (-36.36988 : ℝ)) (by norm_num) hc3_lo_q
  have hc3_hi := realCast_lt_rat hc3_hi_q (x := (-36.36987 : ℝ)) (by norm_num)
  have h2d_lo := rat_lt_realCast (x := (-36.9080 : ℝ)) (by norm_num) h2d_lo_q
  have h2d_hi := realCast_lt_rat h2d_hi_q (x := (-36.9079 : ℝ)) (by norm_num)
  obtain ⟨hHa_lo, hHa_hi⟩ := cHa12_bounds
  obtain ⟨hiii_lo, hiii_hi, _, _⟩ := cIIICI_E_and_w2p_bounds
  have hd_lo : (0.80077 : ℝ) < (cIIH22 : ℝ) - (cIIH11 : ℝ) := by linarith
  have hd_hi : (cIIH22 : ℝ) - (cIIH11 : ℝ) < 0.80080 := by linarith
  have hsq_lo : (0.88446 : ℝ) < Real.sqrt cIICI_disc :=
    lt_sqrt_of_sq_lt (by norm_num) (by dsimp only [cIICI_disc]; nlinarith only [hd_lo, hd_hi, h12_lo])
  have hsq_hi : Real.sqrt cIICI_disc < (0.88452 : ℝ) :=
    sqrt_lt_of_lt_sq (by dsimp only [cIICI_disc]; positivity) (by norm_num)
      (by dsimp only [cIICI_disc]; nlinarith only [hd_lo, hd_hi, h12_hi])
  have hE_lo : (-37.29426 : ℝ) < cIICI_E := by dsimp only [cIICI_E]; linarith only [h11_lo, h22_lo, hsq_hi]
  have hE_hi : cIICI_E < (-37.29420 : ℝ) := by dsimp only [cIICI_E]; linarith only [h11_hi, h22_hi, hsq_lo]
  have hsq_pos : (0 : ℝ) < Real.sqrt cIICI_disc := lt_trans (by norm_num) hsq_lo
  have hrat_lo : (0.9053 : ℝ) < ((cIIH22 : ℝ) - (cIIH11 : ℝ)) / Real.sqrt cIICI_disc := by
    rw [lt_div_iff₀ hsq_pos]; nlinarith only [hd_lo, hsq_hi]
  have hrat_hi : ((cIIH22 : ℝ) - (cIIH11 : ℝ)) / Real.sqrt cIICI_disc < 0.9055 := by
    rw [div_lt_iff₀ hsq_pos]; nlinarith only [hd_hi, hsq_lo]
  have hlam := cWavelength_bounds (dE := (cII_2s2p2Energy (1 / 25) (-1 / 3) : ℝ) - (cIIH11 : ℝ))
    (dE_lo := 0.3443) (dE_hi := 0.3445) (lam_lo := 132.1) (lam_hi := 132.5)
    (by norm_num) (by linarith only [h2d_lo, h11_hi]) (by linarith only [h2d_hi, h11_lo]) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by nlinarith only [hc3_lo, h11_hi, hHa_lo],
    by nlinarith only [hc3_hi, h11_lo, hHa_hi],
    by nlinarith only [hc3_lo, hdz_hi, hHa_lo],
    by nlinarith only [hc3_hi, hdz_lo, hHa_hi],
    by nlinarith only [hiii_lo, hE_hi, hHa_lo],
    by nlinarith only [hiii_hi, hE_lo, hHa_hi],
    by linarith only [hE_lo], by linarith only [hE_hi],
    by dsimp only [cIICI_w2p3]; linarith only [hrat_hi], by dsimp only [cIICI_w2p3]; linarith only [hrat_lo],
    by nlinarith only [h11_lo, hE_hi, hHa_lo],
    by nlinarith only [h11_hi, hE_lo, hHa_hi],
    by nlinarith only [h2d_lo, h11_hi, hHa_lo],
    by nlinarith only [h2d_hi, h11_lo, hHa_hi],
    hlam.1, hlam.2⟩

end DoubleSpacetimeTheory
