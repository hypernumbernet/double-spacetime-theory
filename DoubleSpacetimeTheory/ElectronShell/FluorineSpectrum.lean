import DoubleSpacetimeTheory.ElectronShell.Fluorine
import DoubleSpacetimeTheory.ElectronShell.OxygenSpectrum

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Fluorine core and ionic spectra: `F VIII` Hylleraas core and `2³P < 2¹S` crossing,
# `F VII` resonance lifetime, `F VI` `{2s², 2p²}` CI, and `F V`–`F II` cations

This module extends `DoubleSpacetimeTheory.ElectronShell.Fluorine` with:
1. Exact rational 1-, 3-, and 6-term Hylleraas moments for the closed `F⁷⁺` (`1s² ¹S₀`) core,
   virial energies, angular anti-correlation (`⟨r₁ · r₂⟩ < 0`), positive mass polarization
   (`1.101 a.u.`, `0.865 meV`), `I₈(¹⁹F) = 953.202 eV`, and the `10.66 pm` core rms radius.
2. The singly excited para–ortho spectrum of `F VIII` (`F⁷⁺`): exact first-order Slater integrals
   at `Z = 9`, variational `2³S, 2¹S, 2³P, 2¹P` levels with the `2×2` `{1s², 1s2s}` singlet
   projection, the widened `2³P < 2¹S₀` crossing (`+0.546 eV`), and the soft X-ray triplet
   (`w = 1.6815 nm`, `i = 1.6958 nm`, `f = 1.7159 nm`) plus the UV `2³P → 2³S` line (`144.45 nm`).
3. The lithium-like `F VII` (`F⁶⁺`) ground determinant on the frozen core `1s(139/16)²`,
   both the two-parameter (`I₇ = 184.524 eV`) and three-parameter (`I₇ = 184.845 eV`) `2s`
   orbitals, the `K → L` shell cliff `I₈⁽¹⁾ / I₇ = 5.157`, and the `2²P → 2²S` resonance line
   (`89.51 nm`, `f = 0.1698`, lifetime `τ = 2.12 ns`).
4. The beryllium-like `F VI` (`F⁵⁺`) single determinant (`I₆ = 153.017 eV`) and `{2s², 2p²}`
   `2×2` CI (`E_CI = -87.9935 Ha`, correlation gain `+3.157 eV`, `2p²` weight `7.16%`,
   raising `I₆` to `156.175 eV`).
5. The cation ground determinants `F V` (`2p¹`), `F IV` (`2p² ³P`), `F III` (`2p³ ⁴S`), and
   `F II` (`2p⁴ ³P`) in common-core SZ and DZ spaces, together with the `F II` multiplet ratio
   `3/2` and selective `{2s² 2p⁴, 2p⁶} ¹S₀` configuration interaction.
-/

open Real

namespace DoubleSpacetimeTheory

/-! ### 1. Correlated Hylleraas `F⁷⁺` (`1s² ¹S₀`) ground state (`Z = 9`) -/

def fHyllCoeffs3 : List ℚ := [1, 29 / 1000, 5 / 1000]
def fHyllCoeffs6 : List ℚ := [1, 42 / 1000, 5 / 1000, 14 / 1000, 3 / 1000, -3 / 1000]

/-- One-term screened monopole exponent and frozen-core energy of `F⁷⁺`. -/
abbrev fCoreExpQ : ℚ := 139 / 16
def fFrozenCoreQ : ℚ := -19321 / 256

noncomputable abbrev fHyll3S : ℝ := 9188333 / 8000000
noncomputable abbrev fHyll3T : ℝ := 8885497 / 8000000
noncomputable abbrev fHyll3V : ℝ := -157052383 / 8000000
noncomputable abbrev fHyll3MP : ℝ := 147929 / 8000000
noncomputable abbrev fHyll3k : ℝ := -fHyll3V / (2 * fHyll3T)
noncomputable abbrev fHyll3E : ℝ := -(fHyll3V ^ 2) / (4 * fHyll3T * fHyll3S)
noncomputable abbrev fHyll3mpAu : ℝ := fHyll3k ^ 2 * fHyll3MP / fHyll3S
noncomputable abbrev fHyll3r2 : ℝ := (29145507 / 4000000 : ℝ) / (fHyll3S * fHyll3k ^ 2)
noncomputable abbrev fHyll3u2 : ℝ := (23717493 / 3200000 : ℝ) / (fHyll3S * fHyll3k ^ 2)

noncomputable abbrev fHyll6S : ℝ := 5357809 / 4000000
noncomputable abbrev fHyll6T : ℝ := 4913521 / 4000000
noncomputable abbrev fHyll6V : ℝ := -5573929 / 250000
noncomputable abbrev fHyll6MP : ℝ := 71619 / 4000000
noncomputable abbrev fHyll6k : ℝ := -fHyll6V / (2 * fHyll6T)
noncomputable abbrev fHyll6E : ℝ := -(fHyll6V ^ 2) / (4 * fHyll6T * fHyll6S)
noncomputable abbrev fHyll6mpAu : ℝ := fHyll6k ^ 2 * fHyll6MP / fHyll6S
noncomputable abbrev fHyll6r2 : ℝ := (143189391 / 16000000 : ℝ) / (fHyll6S * fHyll6k ^ 2)
noncomputable abbrev fHyll6u2 : ℝ := (72495879 / 8000000 : ℝ) / (fHyll6S * fHyll6k ^ 2)

/-- Exact one-term screened monopole singlet of `F⁷⁺`: `ζ_* = 139/16`, `E₁ = -19321/256 Ha`,
`⟨r₁² + r₂²⟩ = 1536/19321 a₀²`. -/
theorem fluorine_ion_hylleraas_1term_exact :
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wVol) = 1 ∧
    hyllQuadForm hyllBasis1 [1] hyllKinEntry = 1 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry (wPotZ 9)) = -139 / 8 ∧
    hyllQuadForm hyllBasis1 [1] hyllMPEntry = 0 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wR2) = 6 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wU2) = 6 ∧
    (9 : ℚ) - 5 / 16 = 139 / 16 ∧
    -((9 : ℚ) - 5 / 16) ^ 2 = -19321 / 256 ∧
    (6 : ℚ) / (139 / 16) ^ 2 = 1536 / 19321 ∧
    (-139 / 8 : ℚ) = -2 * (139 / 16) := by
  decide +kernel

/-- The screened singlet `E(ζ) = ζ² - 2 Z ζ + (5/8) ζ` at `Z = 9` is uniquely minimized at
`ζ_* = 139/16`. -/
theorem fluorine_screened_singlet_minimum (ζ : ℝ) :
    ζ ^ 2 - 2 * (9 : ℝ) * ζ + (5 / 8) * ζ =
      (ζ - (139 / 16)) ^ 2 - (139 / 16) ^ 2 ∧
    -(139 / 16 : ℝ) ^ 2 ≤ ζ ^ 2 - 2 * 9 * ζ + (5 / 8) * ζ := by
  have h := helium_screened_singlet_variational_min (9 : ℝ) ζ
  have hz : (9 : ℝ) - 5 / 16 = 139 / 16 := by norm_num
  constructor
  · simpa [hz] using h.1
  · simpa [hz] using h.2.1

/-- Exact rational 3-term Hylleraas moments of `F⁷⁺` at `(1, 29/1000, 5/1000)`. -/
theorem fluorine_ion_hylleraas_3term_exact :
    hyllQuadForm hyllBasis3 fHyllCoeffs3 (hyllWeightedEntry wVol) = 9188333 / 8000000 ∧
    hyllQuadForm hyllBasis3 fHyllCoeffs3 hyllKinEntry = 8885497 / 8000000 ∧
    hyllQuadForm hyllBasis3 fHyllCoeffs3 (hyllWeightedEntry (wPotZ 9)) = -157052383 / 8000000 ∧
    hyllQuadForm hyllBasis3 fHyllCoeffs3 hyllMPEntry = 147929 / 8000000 ∧
    hyllQuadForm hyllBasis3 fHyllCoeffs3 (hyllWeightedEntry wR2) = 29145507 / 4000000 ∧
    hyllQuadForm hyllBasis3 fHyllCoeffs3 (hyllWeightedEntry wU2) = 23717493 / 3200000 := by
  decide +kernel

/-- Exact rational 6-term Hylleraas moments of `F⁷⁺` at `(1, 42/1000, 5/1000, 14/1000, 3/1000, -3/1000)`. -/
theorem fluorine_ion_hylleraas_6term_exact :
    hyllQuadForm hyllBasis6 fHyllCoeffs6 (hyllWeightedEntry wVol) = 5357809 / 4000000 ∧
    hyllQuadForm hyllBasis6 fHyllCoeffs6 hyllKinEntry = 4913521 / 4000000 ∧
    hyllQuadForm hyllBasis6 fHyllCoeffs6 (hyllWeightedEntry (wPotZ 9)) = -5573929 / 250000 ∧
    hyllQuadForm hyllBasis6 fHyllCoeffs6 hyllMPEntry = 71619 / 4000000 ∧
    hyllQuadForm hyllBasis6 fHyllCoeffs6 (hyllWeightedEntry wR2) = 143189391 / 16000000 ∧
    hyllQuadForm hyllBasis6 fHyllCoeffs6 (hyllWeightedEntry wU2) = 72495879 / 8000000 := by
  decide +kernel

/-- Virial energies, correlation moments, angular anti-correlation, mass polarization, `I₈(¹⁹F)`,
and the rms radius (`10.66 pm`) of the `F⁷⁺` core. -/
theorem fluorine_ion_hylleraas_ground_brackets :
    let r2_1 : ℝ := 1536 / 19321
    let E1 : ℝ := -(19321 / 256) * fHa19
    let I8_1 : ℝ := -81 * fRy19 - E1
    let mp3 : ℝ := fHyll3mpAu * (fMe / fM19) * fHaInf
    let E3_tot : ℝ := fHyll3E * fHa19 + mp3
    let I8_3 : ℝ := -81 * fRy19 - E3_tot
    let mp6 : ℝ := fHyll6mpAu * (fMe / fM19) * fHaInf
    let E6_tot : ℝ := fHyll6E * fHa19 + mp6
    let I8_6 : ℝ := -81 * fRy19 - E6_tot
    let r_dot_3 : ℝ := (fHyll3r2 - fHyll3u2) / 2
    let r_dot_6 : ℝ := (fHyll6r2 - fHyll6u2) / 2
    let r_rms : ℝ := Real.sqrt (fHyll6r2 / 2) * (fA0 * 1e12)
    0.07949 < r2_1 ∧ r2_1 < 0.07951 ∧
      -2053.657 < E1 ∧ E1 < -2053.655 ∧
      951.626 < I8_1 ∧ I8_1 < 951.628 ∧
      8.8375 < fHyll3k ∧ fHyll3k < 8.8376 ∧
      -75.52846 < fHyll3E ∧ fHyll3E < -75.52845 ∧
      0.08122 < fHyll3r2 ∧ fHyll3r2 < 0.08124 ∧
      -0.000700 < r_dot_3 ∧ r_dot_3 < -0.000698 ∧
      1.2574 < fHyll3mpAu ∧ fHyll3mpAu < 1.2575 ∧
      9.87e-4 < mp3 ∧ mp3 < 9.90e-4 ∧
      -2055.175 < E3_tot ∧ E3_tot < -2055.172 ∧
      953.143 < I8_3 ∧ I8_3 < 953.146 ∧
      9.0752 < fHyll6k ∧ fHyll6k < 9.0753 ∧
      -75.530577 < fHyll6E ∧ fHyll6E < -75.530575 ∧
      0.08112 < fHyll6r2 ∧ fHyll6r2 < 0.08113 ∧
      -0.000512 < r_dot_6 ∧ r_dot_6 < -0.000510 ∧
      1.1009 < fHyll6mpAu ∧ fHyll6mpAu < 1.1010 ∧
      8.64e-4 < mp6 ∧ mp6 < 8.67e-4 ∧
      -2055.232 < E6_tot ∧ E6_tot < -2055.230 ∧
      953.201 < I8_6 ∧ I8_6 < 953.203 ∧
      10.65 < r_rms ∧ r_rms < 10.67 := by
  dsimp only
  have hr_lo : (0.20139 : ℝ) < Real.sqrt (fHyll6r2 / 2) :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hr_hi : Real.sqrt (fHyll6r2 / 2) < (0.20141 : ℝ) :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have ha0_lo : (52.917 : ℝ) < fA0 * 1e12 := by norm_num [fA0, cA0]
  have ha0_hi : fA0 * 1e12 < (52.918 : ℝ) := by norm_num [fA0, cA0]
  refine ⟨by norm_num, by norm_num,
    by norm_num [fHa19, fHaInf, fEta, fM19, fMe, cHaInf, cUAmu, cMe],
    by norm_num [fHa19, fHaInf, fEta, fM19, fMe, cHaInf, cUAmu, cMe],
    by norm_num [fRy19, fHa19, fHaInf, fEta, fM19, fMe, cHaInf, cUAmu, cMe],
    by norm_num [fRy19, fHa19, fHaInf, fEta, fM19, fMe, cHaInf, cUAmu, cMe],
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num,
    by norm_num [fHaInf, fM19, fMe, cHaInf, cUAmu, cMe],
    by norm_num [fHaInf, fM19, fMe, cHaInf, cUAmu, cMe],
    by norm_num [fHa19, fHaInf, fEta, fM19, fMe, cHaInf, cUAmu, cMe],
    by norm_num [fHa19, fHaInf, fEta, fM19, fMe, cHaInf, cUAmu, cMe],
    by norm_num [fRy19, fHa19, fHaInf, fEta, fM19, fMe, cHaInf, cUAmu, cMe],
    by norm_num [fRy19, fHa19, fHaInf, fEta, fM19, fMe, cHaInf, cUAmu, cMe],
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num,
    by norm_num [fHaInf, fM19, fMe, cHaInf, cUAmu, cMe],
    by norm_num [fHaInf, fM19, fMe, cHaInf, cUAmu, cMe],
    by norm_num [fHa19, fHaInf, fEta, fM19, fMe, cHaInf, cUAmu, cMe],
    by norm_num [fHa19, fHaInf, fEta, fM19, fMe, cHaInf, cUAmu, cMe],
    by norm_num [fRy19, fHa19, fHaInf, fEta, fM19, fMe, cHaInf, cUAmu, cMe],
    by norm_num [fRy19, fHa19, fHaInf, fEta, fM19, fMe, cHaInf, cUAmu, cMe],
    by nlinarith only [hr_lo, ha0_lo], by nlinarith only [hr_hi, ha0_hi]⟩

/-! ### 2. Singly excited para–ortho spectrum and the widened `2³P < 2¹S₀` crossing of `F VIII` -/

def fExc1s : RadPoly := [(1, 0, 9)]
def fExc2sUnscr : RadPoly := [(1, 0, 9 / 2), (-9 / 2, 1, 9 / 2)]
def fExc2pUnscr : RadPoly := [(1, 1, 9 / 2)]

/-- Orthogonalized `2s` amplitude `R(r) = (1 - (9 + b) r / 3) e^{-b r}` on `1s(9)`. -/
def fExc2sOrth (b : ℚ) : RadPoly := [(1, 0, b), (-(9 + b) / 3, 1, b)]

/-- Exact rational one-electron radial Hamiltonian at `Z = 9`. -/
def fOneElecH (R : RadPoly) (l : ℕ) : ℚ :=
  let dR := radDerivBP R
  let T := (1 / 2 : ℚ) * radOverlap dR dR +
    ((l * (l + 1) : ℕ) : ℚ) / 2 * radInt (radMul R R)
  let V := -9 * radInt ((radMul R R).map fun (c, n, a) => (c, n + 1, a))
  (T + V) / radNormSq R

def fExc2SEnergy (b : ℚ) (singlet : Bool) : ℚ :=
  let R2s := fExc2sOrth b
  let J := radJ fExc1s R2s
  let K := radK fExc1s R2s 0
  fOneElecH fExc1s 0 + fOneElecH R2s 0 + if singlet then J + K else J - K

def fExc2PEnergy (b : ℚ) (singlet : Bool) : ℚ :=
  let R2p : RadPoly := [(1, 1, b / 2)]
  let J := radJ fExc1s R2p
  let K := radK fExc1s R2p 1
  fOneElecH fExc1s 0 + fOneElecH R2p 1 + if singlet then J + K else J - K

def fExc21S_H11 : ℚ := 2 * fOneElecH fExc1s 0 + radJ fExc1s fExc1s
def fExc21S_H22 : ℚ := fExc2SEnergy (101 / 25) true
def fExc21S_H12Sq : ℚ :=
  let R2s := fExc2sOrth (101 / 25)
  let r0 := slaterRk (radMul fExc1s fExc1s) (radMul fExc1s R2s) 0
  2 * r0 ^ 2 / (radNormSq fExc1s ^ 3 * radNormSq R2s)

/-- Exact first-order Slater integrals at `Z = 9` and variational excited witnesses of `F VIII`. -/
theorem fluorine_viii_excited_slater_exact :
    radJ fExc1s fExc2sUnscr = 17 / 9 ∧
    radK fExc1s fExc2sUnscr 0 = 16 / 81 ∧
    radJ fExc1s fExc2pUnscr = 59 / 27 ∧
    radK fExc1s fExc2pUnscr 1 = 112 / 729 ∧
    (0 : ℚ) < radK fExc1s fExc2sUnscr 0 ∧
    (0 : ℚ) < radK fExc1s fExc2pUnscr 1 ∧
    radOverlap fExc1s (fExc2sOrth (17 / 4)) = 0 ∧
    radOverlap fExc1s (fExc2sOrth (101 / 25)) = 0 ∧
    (-48.976458 : ℚ) < fExc2SEnergy (17 / 4) false ∧ fExc2SEnergy (17 / 4) false < -48.976456 ∧
    fExc21S_H11 = -603 / 8 ∧
    (-48.675446 : ℚ) < fExc21S_H22 ∧ fExc21S_H22 < -48.675444 ∧
    (0.922437 : ℚ) < fExc21S_H12Sq ∧ fExc21S_H12Sq < 0.922438 ∧
    (-48.661021 : ℚ) < fExc2PEnergy (33 / 4) false ∧ fExc2PEnergy (33 / 4) false < -48.661019 ∧
    (-48.432490 : ℚ) < fExc2PEnergy (79 / 10) true ∧ fExc2PEnergy (79 / 10) true < -48.432488 := by
  decide +kernel

/-- Wavelength bracket helper for `¹⁹F` transitions: `lam = fHcNm / (dE * fHa19)`. -/
private lemma fSpecWavelength_bounds {dE dE_lo dE_hi lam_lo lam_hi : ℝ}
    (hdE_pos : 0 < dE_lo) (hdE_lo : dE_lo < dE) (hdE_hi : dE < dE_hi)
    (hlam_lo_pos : 0 < lam_lo)
    (h1 : lam_lo * (dE_hi * 27.210601) < 1239.8419)
    (h2 : 1239.8420 < lam_hi * (dE_lo * 27.210600)) :
    lam_lo < fHcNm / (dE * fHa19) ∧ fHcNm / (dE * fHa19) < lam_hi := by
  obtain ⟨hHa_lo, hHa_hi⟩ := fHa19_bounds
  have hhc_lo : (1239.8419 : ℝ) < fHcNm := by norm_num [fHcNm, cHcNm, cH, cC, cE]
  have hhc_hi : fHcNm < (1239.8420 : ℝ) := by norm_num [fHcNm, cHcNm, cH, cC, cE]
  have hd_pos : 0 < dE := lt_trans hdE_pos hdE_lo
  have hden_pos : 0 < dE * fHa19 := mul_pos hd_pos (lt_trans (by norm_num) hHa_lo)
  have hden_lo : dE_lo * 27.210600 < dE * fHa19 :=
    mul_lt_mul hdE_lo hHa_lo.le (by norm_num) hd_pos.le
  have hden_hi : dE * fHa19 < dE_hi * 27.210601 :=
    mul_lt_mul hdE_hi hHa_hi.le (lt_trans (by norm_num) hHa_lo) (lt_trans hdE_pos (lt_trans hdE_lo hdE_hi)).le
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden_pos]
    have hm : lam_lo * (dE * fHa19) < lam_lo * (dE_hi * 27.210601) :=
      mul_lt_mul_of_pos_left hden_hi hlam_lo_pos
    exact lt_trans (lt_trans hm h1) hhc_lo
  · rw [div_lt_iff₀ hden_pos]
    have hlam_hi_pos : 0 < lam_hi := by
      have : 0 < dE_lo * 27.210600 := by positivity
      nlinarith
    have hm : lam_hi * (dE_lo * 27.210600) < lam_hi * (dE * fHa19) :=
      mul_lt_mul_of_pos_left hden_lo hlam_hi_pos
    exact lt_trans hhc_hi (lt_trans h2 hm)

/-- The `2³P < 2¹S₀` crossing of `F⁷⁺` widens to `+0.546 eV`, and the soft X-ray triplet and UV
triplet sit at `w = 1.6815 nm`, `i = 1.6958 nm`, `f = 1.7159 nm`, and `144.45 nm`. -/
theorem fluorine_viii_excited_crossing_and_lines :
    let E_11S : ℝ := fHyll6E
    let E_23S : ℝ := (fExc2SEnergy (17 / 4) false : ℝ)
    let E_21S : ℝ := ((fExc21S_H11 : ℝ) + (fExc21S_H22 : ℝ) +
      Real.sqrt (((fExc21S_H11 : ℝ) - (fExc21S_H22 : ℝ)) ^ 2 + 4 * (fExc21S_H12Sq : ℝ))) / 2
    let E_23P : ℝ := (fExc2PEnergy (33 / 4) false : ℝ)
    let E_21P : ℝ := (fExc2PEnergy (79 / 10) true : ℝ)
    (-48.64095 : ℝ) < E_21S ∧ E_21S < -48.64093 ∧
      E_11S < E_23S ∧ E_23S < E_23P ∧ E_23P < E_21S ∧ E_21S < E_21P ∧ E_21P < -81 / 2 ∧
      0.546 < (E_21S - E_23P) * fHa19 ∧ (E_21S - E_23P) * fHa19 < 0.547 ∧
      1.6814 < fHcNm / ((E_21P - E_11S) * fHa19) ∧ fHcNm / ((E_21P - E_11S) * fHa19) < 1.6816 ∧
      1.6957 < fHcNm / ((E_23P - E_11S) * fHa19) ∧ fHcNm / ((E_23P - E_11S) * fHa19) < 1.6959 ∧
      1.7158 < fHcNm / ((E_23S - E_11S) * fHa19) ∧ fHcNm / ((E_23S - E_11S) * fHa19) < 1.7160 ∧
      144.44 < fHcNm / ((E_23P - E_23S) * fHa19) ∧ fHcNm / ((E_23P - E_23S) * fHa19) < 144.46 := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, h23s_lo_q, h23s_hi_q, h11_q, h22_lo_q, h22_hi_q,
      h12_lo_q, h12_hi_q, h23p_lo_q, h23p_hi_q, h21p_lo_q, h21p_hi_q⟩ :=
    fluorine_viii_excited_slater_exact
  have h23s_lo := rat_lt_realCast (x := (-48.976458 : ℝ)) (by norm_num) h23s_lo_q
  have h23s_hi := realCast_lt_rat h23s_hi_q (x := (-48.976456 : ℝ)) (by norm_num)
  have h11 : (fExc21S_H11 : ℝ) = -603 / 8 := by exact_mod_cast h11_q
  have h22_lo := rat_lt_realCast (x := (-48.675446 : ℝ)) (by norm_num) h22_lo_q
  have h22_hi := realCast_lt_rat h22_hi_q (x := (-48.675444 : ℝ)) (by norm_num)
  have h12_lo := rat_lt_realCast (x := (0.922437 : ℝ)) (by norm_num) h12_lo_q
  have h12_hi := realCast_lt_rat h12_hi_q (x := (0.922438 : ℝ)) (by norm_num)
  have h23p_lo := rat_lt_realCast (x := (-48.661021 : ℝ)) (by norm_num) h23p_lo_q
  have h23p_hi := realCast_lt_rat h23p_hi_q (x := (-48.661019 : ℝ)) (by norm_num)
  have h21p_lo := rat_lt_realCast (x := (-48.432490 : ℝ)) (by norm_num) h21p_lo_q
  have h21p_hi := realCast_lt_rat h21p_hi_q (x := (-48.432488 : ℝ)) (by norm_num)
  set disc := ((fExc21S_H11 : ℝ) - (fExc21S_H22 : ℝ)) ^ 2 + 4 * (fExc21S_H12Sq : ℝ)
  have hdiff_lo : (-26.699557 : ℝ) < (fExc21S_H11 : ℝ) - (fExc21S_H22 : ℝ) := by
    linarith only [h11, h22_hi]
  have hdiff_hi : (fExc21S_H11 : ℝ) - (fExc21S_H22 : ℝ) < -26.699553 := by
    linarith only [h11, h22_lo]
  have hsq_lo : (26.76855 : ℝ) < Real.sqrt disc :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hdiff_lo, hdiff_hi, h12_lo])
  have hsq_hi : Real.sqrt disc < (26.76858 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by nlinarith only [hdiff_lo, hdiff_hi, h12_hi])
  set E21S := ((fExc21S_H11 : ℝ) + (fExc21S_H22 : ℝ) + Real.sqrt disc) / 2
  have h21s_lo : (-48.64095 : ℝ) < E21S := by dsimp only [E21S]; linarith only [h11, h22_lo, hsq_lo]
  have h21s_hi : E21S < (-48.64093 : ℝ) := by dsimp only [E21S]; linarith only [h11, h22_hi, hsq_hi]
  have h11s_lo : (-75.530577 : ℝ) < fHyll6E := by norm_num
  have h11s_hi : fHyll6E < (-75.530575 : ℝ) := by norm_num
  obtain ⟨hHa_lo, hHa_hi⟩ := fHa19_bounds
  have hlam_w := fSpecWavelength_bounds (dE := (fExc2PEnergy (79 / 10) true : ℝ) - fHyll6E)
    (dE_lo := 27.09808) (dE_hi := 27.09810) (lam_lo := 1.6814) (lam_hi := 1.6816)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have hlam_i := fSpecWavelength_bounds (dE := (fExc2PEnergy (33 / 4) false : ℝ) - fHyll6E)
    (dE_lo := 26.86955) (dE_hi := 26.86957) (lam_lo := 1.6957) (lam_hi := 1.6959)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have hlam_f := fSpecWavelength_bounds (dE := (fExc2SEnergy (17 / 4) false : ℝ) - fHyll6E)
    (dE_lo := 26.55411) (dE_hi := 26.55413) (lam_lo := 1.7158) (lam_hi := 1.7160)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have hlam_uv := fSpecWavelength_bounds
    (dE := (fExc2PEnergy (33 / 4) false : ℝ) - (fExc2SEnergy (17 / 4) false : ℝ))
    (dE_lo := 0.31543) (dE_hi := 0.31545) (lam_lo := 144.44) (lam_hi := 144.46)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨h21s_lo, h21s_hi, by linarith, by linarith, by linarith, by linarith, by linarith,
    by nlinarith only [h21s_lo, h23p_hi, hHa_lo],
    by nlinarith only [h21s_hi, h23p_lo, hHa_lo, hHa_hi],
    hlam_w.1, hlam_w.2, hlam_i.1, hlam_i.2, hlam_f.1, hlam_f.2, hlam_uv.1, hlam_uv.2⟩

/-! ### 3. Frozen core `1s(139/16)²`, `F VII` (`F⁶⁺`) cliff and resonance lifetime -/

def fOrb1s : RadPoly := [(1, 0, fCoreExpQ)]

/-- Single-exponent orthogonalized `2s_⊥` amplitude `R(r) = (1 - (a + b) r / 3) e^{-b r}`
orthogonal to the frozen `1s(139/16)` core. -/
def fOrb2sOrth (b : ℚ) : RadPoly := [(1, 0, b), (-(fCoreExpQ + b) / 3, 1, b)]

/-- Valence effective one-electron energy `h_eff = h + 2 J(1s, nl) - K(1s, nl)` on the
frozen `1s(139/16)²` core. -/
def fValEffH (R : RadPoly) (l : ℕ) : ℚ :=
  fOneElecH R l + 2 * radJ fOrb1s R - radK fOrb1s R l

def fDetEnergy (R : RadPoly) (l : ℕ) : ℚ := fFrozenCoreQ + fValEffH R l

def fOrb2sVII : RadPoly := fOrb2sOrth (39 / 10)
def fOrb2sVII_3p : RadPoly :=
  let p1 := wilsonOrb2s fCoreExpQ (18 / 5)
  let p2 := wilsonOrb2s fCoreExpQ (34 / 5)
  p1 ++ p2.map fun (c, n, a) => (-(9 / 10 : ℚ) * c, n, a)
def fOrb2pVII : RadPoly := [(1, 1, 91 / 25)]

theorem fluorine_vii_exact :
    radOverlap fOrb1s fOrb2sVII = 0 ∧
    radOverlap fOrb1s fOrb2sVII_3p = 0 ∧
    (-82.253981 : ℚ) < fDetEnergy fOrb2sVII 0 ∧ fDetEnergy fOrb2sVII 0 < -82.253979 ∧
    (-82.265773 : ℚ) < fDetEnergy fOrb2sVII_3p 0 ∧ fDetEnergy fOrb2sVII_3p 0 < -82.265771 ∧
    (-81.744913 : ℚ) < fDetEnergy fOrb2pVII 1 ∧ fDetEnergy fOrb2pVII 1 < -81.744911 ∧
    (0.50038 : ℚ) < radTransProd fOrb2sVII fOrb2pVII 1 1 ∧
      radTransProd fOrb2sVII fOrb2pVII 1 1 < 0.50039 := by
  decide +kernel

/-- `I₇ = 184.524 → 184.845 eV`, `K → L` shell cliff `I₈⁽¹⁾ / I₇ = 5.157`, and the `F⁶⁺`
`2²P → 2²S` resonance line (`89.51 nm`, `f = 0.1698`, radiative lifetime `τ = 2.12 ns`). -/
theorem fluorine_vii_cliff_and_resonance :
    let E2 : ℝ := (fDetEnergy fOrb2sVII 0 : ℝ)
    let E3 : ℝ := (fDetEnergy fOrb2sVII_3p 0 : ℝ)
    let E2p : ℝ := (fDetEnergy fOrb2pVII 1 : ℝ)
    let I7_2 : ℝ := ((fFrozenCoreQ : ℝ) - E2) * fHa19
    let I7_3 : ℝ := ((fFrozenCoreQ : ℝ) - E3) * fHa19
    let I8_1 : ℝ := -81 * fRy19 - (-(19321 / 256) * fHa19)
    let dE : ℝ := E2p - E2
    let f : ℝ := (2 / 3 : ℝ) * dE * (radTransProd fOrb2sVII fOrb2pVII 1 1 : ℝ)
    let A : ℝ := cRadRatePref * dE ^ 2 * f
    184.523 < I7_2 ∧ I7_2 < 184.525 ∧
      184.843 < I7_3 ∧ I7_3 < 184.846 ∧
      5.156 < I8_1 / I7_2 ∧ I8_1 / I7_2 < 5.159 ∧
      0.50906 < dE ∧ dE < 0.50908 ∧
      89.50 < fHcNm / (dE * fHa19) ∧ fHcNm / (dE * fHa19) < 89.52 ∧
      0.1698 < f ∧ f < 0.1699 ∧
      2.11e-9 < 1 / A ∧ 1 / A < 2.13e-9 := by
  dsimp only
  obtain ⟨_, _, h2_lo_q, h2_hi_q, h3_lo_q, h3_hi_q, h2p_lo_q, h2p_hi_q, hdip_lo_q, hdip_hi_q⟩ :=
    fluorine_vii_exact
  have h2_lo := rat_lt_realCast (x := (-82.253981 : ℝ)) (by norm_num) h2_lo_q
  have h2_hi := realCast_lt_rat h2_hi_q (x := (-82.253979 : ℝ)) (by norm_num)
  have h3_lo := rat_lt_realCast (x := (-82.265773 : ℝ)) (by norm_num) h3_lo_q
  have h3_hi := realCast_lt_rat h3_hi_q (x := (-82.265771 : ℝ)) (by norm_num)
  have h2p_lo := rat_lt_realCast (x := (-81.744913 : ℝ)) (by norm_num) h2p_lo_q
  have h2p_hi := realCast_lt_rat h2p_hi_q (x := (-81.744911 : ℝ)) (by norm_num)
  have hdip_lo := rat_lt_realCast (x := (0.50038 : ℝ)) (by norm_num) hdip_lo_q
  have hdip_hi := realCast_lt_rat hdip_hi_q (x := (0.50039 : ℝ)) (by norm_num)
  have hcore : (fFrozenCoreQ : ℝ) = -19321 / 256 := by unfold fFrozenCoreQ; norm_num
  obtain ⟨hHa_lo, hHa_hi⟩ := fHa19_bounds
  obtain ⟨hRy_lo, hRy_hi⟩ := fRy19_bounds
  have hI2_lo : (184.523 : ℝ) < ((fFrozenCoreQ : ℝ) - (fDetEnergy fOrb2sVII 0 : ℝ)) * fHa19 := by
    nlinarith only [h2_hi, hcore, hHa_lo]
  have hI2_hi : ((fFrozenCoreQ : ℝ) - (fDetEnergy fOrb2sVII 0 : ℝ)) * fHa19 < 184.525 := by
    nlinarith only [h2_lo, hcore, hHa_hi]
  have hI3_lo : (184.843 : ℝ) < ((fFrozenCoreQ : ℝ) - (fDetEnergy fOrb2sVII_3p 0 : ℝ)) * fHa19 := by
    nlinarith only [h3_hi, hcore, hHa_lo]
  have hI3_hi : ((fFrozenCoreQ : ℝ) - (fDetEnergy fOrb2sVII_3p 0 : ℝ)) * fHa19 < 184.846 := by
    nlinarith only [h3_lo, hcore, hHa_hi]
  have hI8_lo : (951.626 : ℝ) < -81 * fRy19 - (-(19321 / 256) * fHa19) := by
    nlinarith only [hRy_hi, hHa_lo]
  have hI8_hi : -81 * fRy19 - (-(19321 / 256) * fHa19) < 951.628 := by
    nlinarith only [hRy_lo, hHa_hi]
  have hI2_pos : (0 : ℝ) < ((fFrozenCoreQ : ℝ) - (fDetEnergy fOrb2sVII 0 : ℝ)) * fHa19 :=
    lt_trans (by norm_num) hI2_lo
  set dE := (fDetEnergy fOrb2pVII 1 : ℝ) - (fDetEnergy fOrb2sVII 0 : ℝ)
  set dip := (radTransProd fOrb2sVII fOrb2pVII 1 1 : ℝ)
  have hd_lo : (0.50906 : ℝ) < dE := by linarith only [h2p_lo, h2_hi]
  have hd_hi : dE < (0.50908 : ℝ) := by linarith only [h2p_hi, h2_lo]
  have hlam := fSpecWavelength_bounds (dE := dE) (dE_lo := 0.50906) (dE_hi := 0.50908)
    (lam_lo := 89.50) (lam_hi := 89.52) (by norm_num) hd_lo hd_hi
    (by norm_num) (by norm_num) (by norm_num)
  have hd_pos : 0 < dE := lt_trans (by norm_num) hd_lo
  have hdip_pos : 0 < dip := lt_trans (by norm_num) hdip_lo
  have hf_lo : (0.1698 : ℝ) < (2 / 3 : ℝ) * dE * dip := by
    have hm := mul_lt_mul hd_lo hdip_lo.le (by norm_num) hd_pos.le
    nlinarith
  have hf_hi : (2 / 3 : ℝ) * dE * dip < (0.1699 : ℝ) := by
    have hm := mul_lt_mul hd_hi hdip_hi.le hdip_pos (by norm_num)
    nlinarith
  have hsq_lo : (0.25914 : ℝ) < dE ^ 2 := by nlinarith only [hd_lo]
  have hsq_hi : dE ^ 2 < (0.25917 : ℝ) := by nlinarith only [hd_lo, hd_hi]
  have hP_lo : (10700000000 : ℝ) < cRadRatePref := by norm_num [cRadRatePref, cAlpha, cHaJ, cHbar]
  have hP_hi : cRadRatePref < (10720000000 : ℝ) := by norm_num [cRadRatePref, cAlpha, cHaJ, cHbar]
  set A := cRadRatePref * dE ^ 2 * ((2 / 3 : ℝ) * dE * dip)
  have hA_lo : (4.70e8 : ℝ) < A := by
    have hfd : (0.25914 : ℝ) * 0.1698 < dE ^ 2 * ((2 / 3 : ℝ) * dE * dip) :=
      mul_lt_mul hsq_lo hf_lo.le (by norm_num) (by positivity)
    have hsc : (10700000000 : ℝ) * (0.25914 * 0.1698) <
        cRadRatePref * (dE ^ 2 * ((2 / 3 : ℝ) * dE * dip)) :=
      mul_lt_mul hP_lo hfd.le (by norm_num) (by linarith)
    have hnum : (4.70e8 : ℝ) < 10700000000 * (0.25914 * 0.1698) := by norm_num
    have hassoc : A = cRadRatePref * (dE ^ 2 * ((2 / 3 : ℝ) * dE * dip)) := by unfold A; ring
    rw [hassoc]; linarith
  have hA_hi : A < (4.73e8 : ℝ) := by
    have hfd : dE ^ 2 * ((2 / 3 : ℝ) * dE * dip) < (0.25917 : ℝ) * 0.1699 :=
      mul_lt_mul hsq_hi hf_hi.le (by linarith only [hf_lo]) (by norm_num)
    have hsc : cRadRatePref * (dE ^ 2 * ((2 / 3 : ℝ) * dE * dip)) <
        (10720000000 : ℝ) * (0.25917 * 0.1699) :=
      mul_lt_mul' hP_hi.le hfd (by nlinarith only [hsq_lo, hf_lo]) (by norm_num)
    have hnum : (10720000000 : ℝ) * (0.25917 * 0.1699) < 4.73e8 := by norm_num
    have hassoc : A = cRadRatePref * (dE ^ 2 * ((2 / 3 : ℝ) * dE * dip)) := by unfold A; ring
    rw [hassoc]; linarith
  have hA_pos : 0 < A := lt_trans (by norm_num) hA_lo
  refine ⟨hI2_lo, hI2_hi, hI3_lo, hI3_hi, ?_, ?_, hd_lo, hd_hi, hlam.1, hlam.2,
    hf_lo, hf_hi, ?_, ?_⟩
  · rw [lt_div_iff₀ hI2_pos]; nlinarith only [hI8_lo, hI2_hi]
  · rw [div_lt_iff₀ hI2_pos]; nlinarith only [hI8_hi, hI2_lo]
  · rw [lt_div_iff₀ hA_pos]; nlinarith only [hA_hi]
  · rw [div_lt_iff₀ hA_pos]; nlinarith only [hA_lo]

/-! ### 4. Beryllium-like `F VI` (`F⁵⁺`): single determinant and `{2s², 2p²}` CI -/

def fOrb2sVI : RadPoly := fOrb2sOrth (189 / 50)
def fOrb2pVI : RadPoly := [(1, 1, 341 / 100)]

def fVIH11 : ℚ := fFrozenCoreQ + 2 * fValEffH fOrb2sVI 0 + radJ fOrb2sVI fOrb2sVI
def fVIH22 : ℚ :=
  fFrozenCoreQ + 2 * fValEffH fOrb2pVI 1 + radJ fOrb2pVI fOrb2pVI +
    (2 / 5 : ℚ) * radFk fOrb2pVI 2
def fVIH12Sq : ℚ := (1 / 3 : ℚ) * (radGk fOrb2sVI fOrb2pVI 1) ^ 2

theorem fluorine_vi_slater_exact :
    radOverlap fOrb1s fOrb2sVI = 0 ∧
    (-87.877424 : ℚ) < fVIH11 ∧ fVIH11 < -87.877422 ∧
    (-86.489712 : ℚ) < fVIH22 ∧ fVIH22 < -86.489710 ∧
    (0.174478 : ℚ) < fVIH12Sq ∧ fVIH12Sq < 0.174480 := by
  decide +kernel

noncomputable abbrev fVICI_E : ℝ :=
  ((fVIH11 : ℝ) + (fVIH22 : ℝ) -
    Real.sqrt (((fVIH11 : ℝ) - (fVIH22 : ℝ)) ^ 2 + 4 * (fVIH12Sq : ℝ))) / 2

/-- The `{2s², 2p²}` CI ground state of `F⁵⁺` lies in `(-87.99346, -87.99344) Ha`, giving a
`+3.157 eV` correlation gain, a `7.16%` `2p²` weight, and raising `I₆` from `153.017 eV` to
`156.175 eV`. -/
theorem fluorine_vi_ci_and_ionization :
    (-87.99347 : ℝ) < fVICI_E ∧ fVICI_E < -87.99344 ∧
      let I6_det : ℝ := ((fDetEnergy fOrb2sVII 0 : ℝ) - (fVIH11 : ℝ)) * fHa19
      let I6_ci : ℝ := ((fDetEnergy fOrb2sVII 0 : ℝ) - fVICI_E) * fHa19
      let dE : ℝ := ((fVIH11 : ℝ) - fVICI_E) * fHa19
      let w : ℝ := (fVIH12Sq : ℝ) / (((fVIH22 : ℝ) - fVICI_E) ^ 2 + (fVIH12Sq : ℝ))
      153.016 < I6_det ∧ I6_det < 153.019 ∧
        156.173 < I6_ci ∧ I6_ci < 156.176 ∧
        3.156 < dE ∧ dE < 3.159 ∧
        0.0715 < w ∧ w < 0.0718 := by
  dsimp only
  obtain ⟨_, h11_lo_q, h11_hi_q, h22_lo_q, h22_hi_q, h12_lo_q, h12_hi_q⟩ := fluorine_vi_slater_exact
  obtain ⟨_, _, h2_lo_q, h2_hi_q, _⟩ := fluorine_vii_exact
  have h11_lo := rat_lt_realCast (x := (-87.877424 : ℝ)) (by norm_num) h11_lo_q
  have h11_hi := realCast_lt_rat h11_hi_q (x := (-87.877422 : ℝ)) (by norm_num)
  have h22_lo := rat_lt_realCast (x := (-86.489712 : ℝ)) (by norm_num) h22_lo_q
  have h22_hi := realCast_lt_rat h22_hi_q (x := (-86.489710 : ℝ)) (by norm_num)
  have h12_lo := rat_lt_realCast (x := (0.174478 : ℝ)) (by norm_num) h12_lo_q
  have h12_hi := realCast_lt_rat h12_hi_q (x := (0.174480 : ℝ)) (by norm_num)
  have h2_lo := rat_lt_realCast (x := (-82.253981 : ℝ)) (by norm_num) h2_lo_q
  have h2_hi := realCast_lt_rat h2_hi_q (x := (-82.253979 : ℝ)) (by norm_num)
  set disc := ((fVIH11 : ℝ) - (fVIH22 : ℝ)) ^ 2 + 4 * (fVIH12Sq : ℝ)
  have hd_lo : (-1.387714 : ℝ) < (fVIH11 : ℝ) - (fVIH22 : ℝ) := by linarith only [h11_lo, h22_hi]
  have hd_hi : (fVIH11 : ℝ) - (fVIH22 : ℝ) < -1.387710 := by linarith only [h11_hi, h22_lo]
  have hsq_lo : (1.61976 : ℝ) < Real.sqrt disc :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hd_lo, hd_hi, h12_lo])
  have hsq_hi : Real.sqrt disc < (1.61979 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by nlinarith only [hd_lo, hd_hi, h12_hi])
  have hE_lo : (-87.99347 : ℝ) < fVICI_E := by unfold fVICI_E; linarith only [h11_lo, h22_lo, hsq_hi]
  have hE_hi : fVICI_E < (-87.99344 : ℝ) := by unfold fVICI_E; linarith only [h11_hi, h22_hi, hsq_lo]
  obtain ⟨hHa_lo, hHa_hi⟩ := fHa19_bounds
  have hgap_lo : (1.50372 : ℝ) < (fVIH22 : ℝ) - fVICI_E := by linarith only [h22_lo, hE_hi]
  have hgap_hi : (fVIH22 : ℝ) - fVICI_E < (1.50376 : ℝ) := by linarith only [h22_hi, hE_lo]
  have hden_pos : (0 : ℝ) < ((fVIH22 : ℝ) - fVICI_E) ^ 2 + (fVIH12Sq : ℝ) := by positivity
  refine ⟨hE_lo, hE_hi,
    by nlinarith only [h2_lo, h11_hi, hHa_lo],
    by nlinarith only [h2_hi, h11_lo, hHa_hi],
    by nlinarith only [h2_lo, hE_hi, hHa_lo],
    by nlinarith only [h2_hi, hE_lo, hHa_hi],
    by nlinarith only [h11_lo, hE_hi, hHa_lo],
    by nlinarith only [h11_hi, hE_lo, hHa_hi], ?_, ?_⟩
  · rw [lt_div_iff₀ hden_pos]; nlinarith only [h12_lo, h12_hi, hgap_lo, hgap_hi]
  · rw [div_lt_iff₀ hden_pos]; nlinarith only [h12_lo, h12_hi, hgap_lo, hgap_hi]

/-! ### 5. `F V`–`F II` common-core cation grounds and `F II` selective `{2s² 2p⁴, 2p⁶} ¹S₀` CI -/

/-- General common-core `1s² 2s² 2pⁿ` term energy at `Z = 9` with `F²_{pp}` coefficient `f2c`. -/
def fShell2pnTerm (n : ℕ) (f2c : ℚ) (R2s R2p : RadPoly) : ℚ :=
  fFrozenCoreQ + 2 * fValEffH R2s 0 + radJ R2s R2s +
    (n : ℚ) * fValEffH R2p 1 + (2 * n : ℚ) * radJ R2s R2p -
    ((n : ℚ) / 3) * radGk R2s R2p 1 +
    ((n * (n - 1) / 2 : ℕ) : ℚ) * radJ R2p R2p + f2c * radFk R2p 2

def fOrb2sV : RadPoly := fOrb2sOrth (73 / 20)
def fOrb2pV : RadPoly := [(1, 1, 333 / 100)]
def fOrb2pV_DZ : RadPoly := [(1, 1, 31 / 10), (11 / 20, 1, 297 / 50)]

def fOrb2sIV : RadPoly := fOrb2sOrth (88 / 25)
def fOrb2pIV : RadPoly := [(1, 1, 157 / 50)]
def fOrb2pIV_DZ : RadPoly := [(1, 1, 141 / 50), (22 / 25, 1, 269 / 50)]

def fOrb2sIII : RadPoly := fOrb2sOrth (339 / 100)
def fOrb2sIII_DZ : RadPoly := fOrb2sOrth (17 / 5)
def fOrb2pIII : RadPoly := [(1, 1, 74 / 25)]
def fOrb2pIII_DZ : RadPoly := [(1, 1, 253 / 100), (27 / 20, 1, 124 / 25)]

def fOrb2sII : RadPoly := fOrb2sOrth (82 / 25)
def fOrb2sII_DZ : RadPoly := fOrb2sOrth (329 / 100)
def fOrb2pII : RadPoly := [(1, 1, 137 / 50)]
def fOrb2pII_DZ : RadPoly := [(1, 1, 217 / 100), (47 / 20, 1, 113 / 25)]

def fII_2p6_E : ℚ :=
  fFrozenCoreQ + 6 * fValEffH fOrb2pII_DZ 1 + 15 * radJ fOrb2pII_DZ fOrb2pII_DZ -
    (6 / 5 : ℚ) * radFk fOrb2pII_DZ 2

def fII_CI_H12Sq : ℚ := (1 / 3 : ℚ) * (radGk fOrb2sII_DZ fOrb2pII_DZ 1) ^ 2

theorem fluorine_cation_grounds_and_fii_exact :
    (-92.029064 : ℚ) < fShell2pnTerm 1 0 fOrb2sV fOrb2pV ∧
      fShell2pnTerm 1 0 fOrb2sV fOrb2pV < -92.029062 ∧
    (-92.041998 : ℚ) < fShell2pnTerm 1 0 fOrb2sV fOrb2pV_DZ ∧
      fShell2pnTerm 1 0 fOrb2sV fOrb2pV_DZ < -92.041996 ∧
    (-95.157421 : ℚ) < fShell2pnTerm 2 (-1 / 5) fOrb2sIV fOrb2pIV ∧
      fShell2pnTerm 2 (-1 / 5) fOrb2sIV fOrb2pIV < -95.157419 ∧
    (-95.201454 : ℚ) < fShell2pnTerm 2 (-1 / 5) fOrb2sIV fOrb2pIV_DZ ∧
      fShell2pnTerm 2 (-1 / 5) fOrb2sIV fOrb2pIV_DZ < -95.201452 ∧
    (-97.350896 : ℚ) < fShell2pnTerm 3 (-3 / 5) fOrb2sIII fOrb2pIII ∧
      fShell2pnTerm 3 (-3 / 5) fOrb2sIII fOrb2pIII < -97.350894 ∧
    (-97.452864 : ℚ) < fShell2pnTerm 3 (-3 / 5) fOrb2sIII_DZ fOrb2pIII_DZ ∧
      fShell2pnTerm 3 (-3 / 5) fOrb2sIII_DZ fOrb2pIII_DZ < -97.452862 ∧
    (-98.407650 : ℚ) < fShell2pnTerm 4 (-3 / 5) fOrb2sII fOrb2pII ∧
      fShell2pnTerm 4 (-3 / 5) fOrb2sII fOrb2pII < -98.407648 ∧
    (-98.635497 : ℚ) < fShell2pnTerm 4 (-3 / 5) fOrb2sII_DZ fOrb2pII_DZ ∧
      fShell2pnTerm 4 (-3 / 5) fOrb2sII_DZ fOrb2pII_DZ < -98.635495 ∧
    (-98.532408 : ℚ) < fShell2pnTerm 4 (-9 / 25) fOrb2sII_DZ fOrb2pII_DZ ∧
      fShell2pnTerm 4 (-9 / 25) fOrb2sII_DZ fOrb2pII_DZ < -98.532406 ∧
    (-98.377774 : ℚ) < fShell2pnTerm 4 0 fOrb2sII_DZ fOrb2pII_DZ ∧
      fShell2pnTerm 4 0 fOrb2sII_DZ fOrb2pII_DZ < -98.377772 ∧
    (-96.889597 : ℚ) < fII_2p6_E ∧ fII_2p6_E < -96.889595 ∧
    (0.118505 : ℚ) < fII_CI_H12Sq ∧ fII_CI_H12Sq < 0.118507 := by
  decide +kernel

/-- Exact `2p⁴` single-configuration multiplet ratio `((¹S - ³P) - (¹D - ³P)) / (¹D - ³P) = 3/2`,
plus the `F V`–`F II` ionization steps (`I₅, I₄, I₃, I₂`) and selective `{2s² 2p⁴, 2p⁶} ¹S₀` CI
in `F⁺` (`¹D - ³P = 2.805 eV`, `¹S - ³P : 7.013 → 4.951 eV`). -/
theorem fluorine_cation_ladder_and_fii_ci :
    let E_VI : ℝ := (fVIH11 : ℝ)
    let E_V_dz : ℝ := (fShell2pnTerm 1 0 fOrb2sV fOrb2pV_DZ : ℝ)
    let E_IV_dz : ℝ := (fShell2pnTerm 2 (-1 / 5) fOrb2sIV fOrb2pIV_DZ : ℝ)
    let E_III_dz : ℝ := (fShell2pnTerm 3 (-3 / 5) fOrb2sIII_DZ fOrb2pIII_DZ : ℝ)
    let E_II_3P : ℝ := (fShell2pnTerm 4 (-3 / 5) fOrb2sII_DZ fOrb2pII_DZ : ℝ)
    let E_II_1D : ℝ := (fShell2pnTerm 4 (-9 / 25) fOrb2sII_DZ fOrb2pII_DZ : ℝ)
    let E_II_1S : ℝ := (fShell2pnTerm 4 0 fOrb2sII_DZ fOrb2pII_DZ : ℝ)
    let E_2p6 : ℝ := (fII_2p6_E : ℝ)
    let E_1S_ci : ℝ := (E_II_1S + E_2p6 -
      Real.sqrt ((E_II_1S - E_2p6) ^ 2 + 4 * (fII_CI_H12Sq : ℝ))) / 2
    ((3 / 5 : ℝ) - 6 / 25) / (6 / 25) = 3 / 2 ∧
      113.320 < (E_VI - E_V_dz) * fHa19 ∧ (E_VI - E_V_dz) * fHa19 < 113.323 ∧
      85.970 < (E_V_dz - E_IV_dz) * fHa19 ∧ (E_V_dz - E_IV_dz) * fHa19 < 85.973 ∧
      61.261 < (E_IV_dz - E_III_dz) * fHa19 ∧ (E_IV_dz - E_III_dz) * fHa19 < 61.264 ∧
      32.179 < (E_III_dz - E_II_3P) * fHa19 ∧ (E_III_dz - E_II_3P) * fHa19 < 32.182 ∧
      2.804 < (E_II_1D - E_II_3P) * fHa19 ∧ (E_II_1D - E_II_3P) * fHa19 < 2.806 ∧
      7.011 < (E_II_1S - E_II_3P) * fHa19 ∧ (E_II_1S - E_II_3P) * fHa19 < 7.014 ∧
      4.949 < (E_1S_ci - E_II_3P) * fHa19 ∧ (E_1S_ci - E_II_3P) * fHa19 < 4.953 := by
  dsimp only
  obtain ⟨_, h6_lo_q, h6_hi_q, _⟩ := fluorine_vi_slater_exact
  obtain ⟨_, _, h5_lo_q, h5_hi_q, _, _, h4_lo_q, h4_hi_q, _, _, h3_lo_q, h3_hi_q,
      _, _, h2_lo_q, h2_hi_q, h1d_lo_q, h1d_hi_q, h1s_lo_q, h1s_hi_q,
      hp6_lo_q, hp6_hi_q, hc_lo_q, hc_hi_q⟩ := fluorine_cation_grounds_and_fii_exact
  have h6_lo := rat_lt_realCast (x := (-87.877424 : ℝ)) (by norm_num) h6_lo_q
  have h6_hi := realCast_lt_rat h6_hi_q (x := (-87.877422 : ℝ)) (by norm_num)
  have h5_lo := rat_lt_realCast (x := (-92.041998 : ℝ)) (by norm_num) h5_lo_q
  have h5_hi := realCast_lt_rat h5_hi_q (x := (-92.041996 : ℝ)) (by norm_num)
  have h4_lo := rat_lt_realCast (x := (-95.201454 : ℝ)) (by norm_num) h4_lo_q
  have h4_hi := realCast_lt_rat h4_hi_q (x := (-95.201452 : ℝ)) (by norm_num)
  have h3_lo := rat_lt_realCast (x := (-97.452864 : ℝ)) (by norm_num) h3_lo_q
  have h3_hi := realCast_lt_rat h3_hi_q (x := (-97.452862 : ℝ)) (by norm_num)
  have h2_lo := rat_lt_realCast (x := (-98.635497 : ℝ)) (by norm_num) h2_lo_q
  have h2_hi := realCast_lt_rat h2_hi_q (x := (-98.635495 : ℝ)) (by norm_num)
  have h1d_lo := rat_lt_realCast (x := (-98.532408 : ℝ)) (by norm_num) h1d_lo_q
  have h1d_hi := realCast_lt_rat h1d_hi_q (x := (-98.532406 : ℝ)) (by norm_num)
  have h1s_lo := rat_lt_realCast (x := (-98.377774 : ℝ)) (by norm_num) h1s_lo_q
  have h1s_hi := realCast_lt_rat h1s_hi_q (x := (-98.377772 : ℝ)) (by norm_num)
  have hp6_lo := rat_lt_realCast (x := (-96.889597 : ℝ)) (by norm_num) hp6_lo_q
  have hp6_hi := realCast_lt_rat hp6_hi_q (x := (-96.889595 : ℝ)) (by norm_num)
  have hc_lo := rat_lt_realCast (x := (0.118505 : ℝ)) (by norm_num) hc_lo_q
  have hc_hi := realCast_lt_rat hc_hi_q (x := (0.118507 : ℝ)) (by norm_num)
  set disc := ((fShell2pnTerm 4 0 fOrb2sII_DZ fOrb2pII_DZ : ℝ) - (fII_2p6_E : ℝ)) ^ 2 +
    4 * (fII_CI_H12Sq : ℝ)
  have hd_lo : (-1.488180 : ℝ) <
      (fShell2pnTerm 4 0 fOrb2sII_DZ fOrb2pII_DZ : ℝ) - (fII_2p6_E : ℝ) := by
    linarith only [h1s_lo, hp6_hi]
  have hd_hi : (fShell2pnTerm 4 0 fOrb2sII_DZ fOrb2pII_DZ : ℝ) - (fII_2p6_E : ℝ) < -1.488175 := by
    linarith only [h1s_hi, hp6_lo]
  have hsq_lo : (1.63971 : ℝ) < Real.sqrt disc :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hd_lo, hd_hi, hc_lo])
  have hsq_hi : Real.sqrt disc < (1.63975 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by nlinarith only [hd_lo, hd_hi, hc_hi])
  set E1Sci := ((fShell2pnTerm 4 0 fOrb2sII_DZ fOrb2pII_DZ : ℝ) + (fII_2p6_E : ℝ) -
    Real.sqrt disc) / 2
  have hci_lo : (-98.45357 : ℝ) < E1Sci := by dsimp only [E1Sci]; linarith only [h1s_lo, hp6_lo, hsq_hi]
  have hci_hi : E1Sci < (-98.45353 : ℝ) := by dsimp only [E1Sci]; linarith only [h1s_hi, hp6_hi, hsq_lo]
  obtain ⟨hHa_lo, hHa_hi⟩ := fHa19_bounds
  refine ⟨by norm_num,
    by nlinarith only [h6_lo, h5_hi, hHa_lo], by nlinarith only [h6_hi, h5_lo, hHa_hi],
    by nlinarith only [h5_lo, h4_hi, hHa_lo], by nlinarith only [h5_hi, h4_lo, hHa_hi],
    by nlinarith only [h4_lo, h3_hi, hHa_lo], by nlinarith only [h4_hi, h3_lo, hHa_hi],
    by nlinarith only [h3_lo, h2_hi, hHa_lo], by nlinarith only [h3_hi, h2_lo, hHa_hi],
    by nlinarith only [h1d_lo, h2_hi, hHa_lo], by nlinarith only [h1d_hi, h2_lo, hHa_hi],
    by nlinarith only [h1s_lo, h2_hi, hHa_lo], by nlinarith only [h1s_hi, h2_lo, hHa_hi],
    by nlinarith only [hci_lo, h2_hi, hHa_lo], by nlinarith only [hci_hi, h2_lo, hHa_hi]⟩

/-! ### 6. NIST experimental comparisons (`F VIII` X-ray triplet, `F VII` doublet) and exact
Table 2 `F V`–`F II` orbitals & `F II` `{2s² 2p⁴, 2p⁶} ¹S₀` CI -/

/-- Experimental NIST comparison for the `F VIII` soft X-ray `w, i, f` triplet
(`1.6807, 1.6951, 1.7153 nm`) and the `F VII` `2²P°_{3/2, 1/2} → 2²S_{1/2}` resonance doublet
(`88.31, 89.08 nm`, statistically weighted mean `88.57 nm`):
- All three `F VIII` variational lines agree with experiment within `0.06%`.
- The frozen-core `F VII` resonance wavelength (`89.51 nm`) agrees with the weighted doublet
  mean within `1.1%`. -/
theorem fluorine_viii_and_vii_nist_comparisons :
    let E_11S : ℝ := fHyll6E
    let E_23S : ℝ := (fExc2SEnergy (17 / 4) false : ℝ)
    let E_23P : ℝ := (fExc2PEnergy (33 / 4) false : ℝ)
    let E_21P : ℝ := (fExc2PEnergy (79 / 10) true : ℝ)
    let lam_w : ℝ := fHcNm / ((E_21P - E_11S) * fHa19)
    let lam_i : ℝ := fHcNm / ((E_23P - E_11S) * fHa19)
    let lam_f : ℝ := fHcNm / ((E_23S - E_11S) * fHa19)
    let lam_vii : ℝ := fHcNm / (((fDetEnergy fOrb2pVII 1 : ℝ) - (fDetEnergy fOrb2sVII 0 : ℝ)) * fHa19)
    let lam_vii_mean : ℝ := (4 * 88.31 + 2 * 89.08) / 6
    |lam_w - 1.6807| / 1.6807 < 0.0006 ∧
      |lam_i - 1.6951| / 1.6951 < 0.0006 ∧
      |lam_f - 1.7153| / 1.7153 < 0.0006 ∧
      88.56 < lam_vii_mean ∧ lam_vii_mean < 88.57 ∧
      |lam_vii - lam_vii_mean| / lam_vii_mean < 0.011 := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hw_lo, hw_hi, hi_lo, hi_hi, hf_lo, hf_hi, _⟩ :=
    fluorine_viii_excited_crossing_and_lines
  obtain ⟨_, _, _, _, _, _, _, _, hv_lo, hv_hi, _⟩ := fluorine_vii_cliff_and_resonance
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num, ?_⟩
  · rw [div_lt_iff₀ (by norm_num), abs_lt]; constructor <;> linarith
  · rw [div_lt_iff₀ (by norm_num), abs_lt]; constructor <;> linarith
  · rw [div_lt_iff₀ (by norm_num), abs_lt]; constructor <;> linarith
  · rw [div_lt_iff₀ (by norm_num), abs_lt]; constructor <;> linarith

/-- Exact Table 2 DZ orbitals for `F V`, `F IV`, `F III`, and `F II` (5-decimal parameters). -/
def fTab2_2sV : RadPoly := fOrb2sOrth (364865 / 100000)
def fTab2_2pV : RadPoly := [(1, 1, 309842 / 100000), (55011 / 100000, 1, 593598 / 100000)]
def fTab2_2sIV : RadPoly := fOrb2sOrth (352043 / 100000)
def fTab2_2pIV : RadPoly := [(1, 1, 281741 / 100000), (88498 / 100000, 1, 537934 / 100000)]
def fTab2_2sIII : RadPoly := fOrb2sOrth (339628 / 100000)
def fTab2_2pIII : RadPoly := [(1, 1, 253303 / 100000), (135426 / 100000, 1, 495870 / 100000)]
def fTab2_2sII : RadPoly := fOrb2sOrth (328941 / 100000)
def fTab2_2pII : RadPoly := [(1, 1, 216633 / 100000), (235009 / 100000, 1, 451680 / 100000)]

def fTab2_II_2p6 : ℚ :=
  fFrozenCoreQ + 6 * fValEffH fTab2_2pII 1 + 15 * radJ fTab2_2pII fTab2_2pII -
    (6 / 5 : ℚ) * radFk fTab2_2pII 2

def fTab2_II_H12Sq : ℚ := (1 / 3 : ℚ) * (radGk fTab2_2sII fTab2_2pII 1) ^ 2

/-- Exact rational verification of Table 2 DZ cation ground energies (`-92.042000`, `-95.201455`,
`-97.452902`, `-98.635537 Ha`) and `F II` `F²_{pp} = 0.428674 Ha` and `{2s² 2p⁴, 2p⁶} ¹S₀` CI
matrix elements. -/
theorem fluorine_table2_cation_exact :
    (-92.042001 : ℚ) < fShell2pnTerm 1 0 fTab2_2sV fTab2_2pV ∧
      fShell2pnTerm 1 0 fTab2_2sV fTab2_2pV < -92.041999 ∧
    (-95.201456 : ℚ) < fShell2pnTerm 2 (-1 / 5) fTab2_2sIV fTab2_2pIV ∧
      fShell2pnTerm 2 (-1 / 5) fTab2_2sIV fTab2_2pIV < -95.201454 ∧
    (-97.452903 : ℚ) < fShell2pnTerm 3 (-3 / 5) fTab2_2sIII fTab2_2pIII ∧
      fShell2pnTerm 3 (-3 / 5) fTab2_2sIII fTab2_2pIII < -97.452901 ∧
    (-98.635538 : ℚ) < fShell2pnTerm 4 (-3 / 5) fTab2_2sII fTab2_2pII ∧
      fShell2pnTerm 4 (-3 / 5) fTab2_2sII fTab2_2pII < -98.635536 ∧
    (0.428673 : ℚ) < radFk fTab2_2pII 2 ∧ radFk fTab2_2pII 2 < 0.428675 ∧
    (-96.890471 : ℚ) < fTab2_II_2p6 ∧ fTab2_II_2p6 < -96.890469 ∧
    (0.118284 : ℚ) < fTab2_II_H12Sq ∧ fTab2_II_H12Sq < 0.118286 := by
  decide +kernel

/-- Exact verification of the `F II` `{2s² 2p⁴, 2p⁶} ¹S₀` selective CI numbers in Section 5.1:
- `Δ_D = 2.800 eV`, `Δ_S = 6.999 eV`, off-diagonal `9.359 eV`, `Δ_prom = 47.486 eV`;
- Lower eigenvalue `4.940 eV`, promoted `2p⁶` weight `4.62%`, compressed ratio `0.765`;
- Observed `³P` centroid `168.123 cm⁻¹`, observed `(¹D, ¹S)` at `(2.567, 5.548) eV`, ratio `1.161`. -/
theorem fluorine_fii_selective_ci_and_observed_centroid :
    let F2 : ℝ := (radFk fTab2_2pII 2 : ℝ)
    let E3P : ℝ := (fShell2pnTerm 4 (-3 / 5) fTab2_2sII fTab2_2pII : ℝ)
    let E2p6 : ℝ := (fTab2_II_2p6 : ℝ)
    let H12Sq : ℝ := (fTab2_II_H12Sq : ℝ)
    let dD : ℝ := (6 / 25 : ℝ) * F2 * fHaInf
    let dS : ℝ := (3 / 5 : ℝ) * F2 * fHaInf
    let dProm : ℝ := (E2p6 - E3P) * fHaInf
    let offSq : ℝ := H12Sq * fHaInf ^ 2
    let E_lo : ℝ := (dS + dProm - Real.sqrt ((dS - dProm) ^ 2 + 4 * offSq)) / 2
    let wt : ℝ := offSq / ((dProm - E_lo) ^ 2 + offSq)
    let cg_cm : ℝ := (5 * 0 + 3 * 341.1400 + 1 * 489.6845) / 9
    let obs_D : ℝ := (20873.4 - cg_cm) * fCmToEv
    let obs_S : ℝ := (44918.1 - cg_cm) * fCmToEv
    2.799 < dD ∧ dD < 2.801 ∧
      6.998 < dS ∧ dS < 7.000 ∧
      9.358 < Real.sqrt offSq ∧ Real.sqrt offSq < 9.360 ∧
      47.484 < dProm ∧ dProm < 47.488 ∧
      4.938 < E_lo ∧ E_lo < 4.942 ∧
      0.0461 < wt ∧ wt < 0.0463 ∧
      0.763 < (E_lo - dD) / dD ∧ (E_lo - dD) / dD < 0.766 ∧
      168.122 < cg_cm ∧ cg_cm < 168.124 ∧
      2.566 < obs_D ∧ obs_D < 2.568 ∧
      5.547 < obs_S ∧ obs_S < 5.549 ∧
      1.160 < (obs_S - obs_D) / obs_D ∧ (obs_S - obs_D) / obs_D < 1.162 := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, h3p_lo_q, h3p_hi_q, hf2_lo_q, hf2_hi_q, hp6_lo_q, hp6_hi_q,
    hc_lo_q, hc_hi_q⟩ := fluorine_table2_cation_exact
  have h3p_lo := rat_lt_realCast (x := (-98.635538 : ℝ)) (by norm_num) h3p_lo_q
  have h3p_hi := realCast_lt_rat h3p_hi_q (x := (-98.635536 : ℝ)) (by norm_num)
  have hf2_lo := rat_lt_realCast (x := (0.428673 : ℝ)) (by norm_num) hf2_lo_q
  have hf2_hi := realCast_lt_rat hf2_hi_q (x := (0.428675 : ℝ)) (by norm_num)
  have hp6_lo := rat_lt_realCast (x := (-96.890471 : ℝ)) (by norm_num) hp6_lo_q
  have hp6_hi := realCast_lt_rat hp6_hi_q (x := (-96.890469 : ℝ)) (by norm_num)
  have hc_lo := rat_lt_realCast (x := (0.118284 : ℝ)) (by norm_num) hc_lo_q
  have hc_hi := realCast_lt_rat hc_hi_q (x := (0.118286 : ℝ)) (by norm_num)
  have hHa_lo : (27.211386 : ℝ) < fHaInf := by norm_num [fHaInf, cHaInf, cHaJ, cMe, cC, cAlpha, cE]
  have hHa_hi : fHaInf < (27.211387 : ℝ) := by norm_num [fHaInf, cHaInf, cHaJ, cMe, cC, cAlpha, cE]
  set dD : ℝ := (6 / 25 : ℝ) * (radFk fTab2_2pII 2 : ℝ) * fHaInf
  set dS : ℝ := (3 / 5 : ℝ) * (radFk fTab2_2pII 2 : ℝ) * fHaInf
  set dProm : ℝ := ((fTab2_II_2p6 : ℝ) - (fShell2pnTerm 4 (-3 / 5) fTab2_2sII fTab2_2pII : ℝ)) * fHaInf
  set offSq : ℝ := (fTab2_II_H12Sq : ℝ) * fHaInf ^ 2
  have hdD_lo : (2.7995 : ℝ) < dD := by dsimp only [dD]; nlinarith only [hf2_lo, hHa_lo]
  have hdD_hi : dD < (2.7997 : ℝ) := by dsimp only [dD]; nlinarith only [hf2_hi, hHa_hi]
  have hdS_lo : (6.9987 : ℝ) < dS := by dsimp only [dS]; nlinarith only [hf2_lo, hHa_lo]
  have hdS_hi : dS < (6.9992 : ℝ) := by dsimp only [dS]; nlinarith only [hf2_hi, hHa_hi]
  have hdP_lo : (47.4850 : ℝ) < dProm := by dsimp only [dProm]; nlinarith only [hp6_lo, h3p_hi, hHa_lo]
  have hdP_hi : dProm < (47.4865 : ℝ) := by dsimp only [dProm]; nlinarith only [hp6_hi, h3p_lo, hHa_hi]
  have hoff_lo : (87.583 : ℝ) < offSq := by
    dsimp only [offSq]
    have hHa2 : (740.459 : ℝ) < fHaInf ^ 2 := by nlinarith only [hHa_lo]
    nlinarith only [hc_lo, hHa2]
  have hoff_hi : offSq < (87.588 : ℝ) := by
    dsimp only [offSq]
    have hHa2 : fHaInf ^ 2 < (740.460 : ℝ) := by nlinarith only [hHa_lo, hHa_hi]
    nlinarith only [hc_hi, hHa2]
  have hsqrt_off_lo : (9.358 : ℝ) < Real.sqrt offSq := by
    rw [Real.lt_sqrt (by norm_num)]; linarith only [hoff_lo]
  have hsqrt_off_hi : Real.sqrt offSq < (9.360 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith only [hoff_hi]
  set disc : ℝ := (dS - dProm) ^ 2 + 4 * offSq
  have hdiff_lo : (-40.488 : ℝ) < dS - dProm := by linarith only [hdS_lo, hdP_hi]
  have hdiff_hi : dS - dProm < (-40.485 : ℝ) := by linarith only [hdS_hi, hdP_lo]
  have hdisc_lo : (44.602 : ℝ) < Real.sqrt disc := by
    rw [Real.lt_sqrt (by norm_num)]; dsimp only [disc]; nlinarith only [hdiff_lo, hdiff_hi, hoff_lo]
  have hdisc_hi : Real.sqrt disc < (44.606 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; dsimp only [disc]; nlinarith only [hdiff_lo, hdiff_hi, hoff_hi]
  set E_lo : ℝ := (dS + dProm - Real.sqrt disc) / 2
  have hE_lo : (4.9385 : ℝ) < E_lo := by dsimp only [E_lo]; linarith only [hdS_lo, hdP_lo, hdisc_hi]
  have hE_hi : E_lo < (4.942 : ℝ) := by dsimp only [E_lo]; linarith only [hdS_hi, hdP_hi, hdisc_lo]
  have hgap_lo : (42.543 : ℝ) < dProm - E_lo := by linarith only [hdP_lo, hE_hi]
  have hgap_hi : dProm - E_lo < (42.548 : ℝ) := by linarith only [hdP_hi, hE_lo]
  have hden_pos : (0 : ℝ) < (dProm - E_lo) ^ 2 + offSq := by positivity
  have hcm_lo : (1.2398419e-4 : ℝ) < fCmToEv := by norm_num [fCmToEv, cCmToEv, cH, cC, cE]
  have hcm_hi : fCmToEv < (1.2398420e-4 : ℝ) := by norm_num [fCmToEv, cCmToEv, cH, cC, cE]
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    hsqrt_off_lo, hsqrt_off_hi, by linarith, by linarith,
    by linarith, by linarith, ?_, ?_, ?_, ?_,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hden_pos]; nlinarith only [hoff_lo, hoff_hi, hgap_lo, hgap_hi]
  · rw [div_lt_iff₀ hden_pos]; nlinarith only [hoff_lo, hoff_hi, hgap_lo, hgap_hi]
  · rw [lt_div_iff₀ (by linarith only [hdD_lo])]; nlinarith only [hE_lo, hdD_hi]
  · rw [div_lt_iff₀ (by linarith only [hdD_lo])]; nlinarith only [hE_hi, hdD_lo]
  · nlinarith only [hcm_lo]
  · nlinarith only [hcm_hi]
  · nlinarith only [hcm_lo]
  · nlinarith only [hcm_hi]
  · rw [lt_div_iff₀ (by nlinarith only [hcm_lo])]; nlinarith only [hcm_lo, hcm_hi]
  · rw [div_lt_iff₀ (by nlinarith only [hcm_lo])]; nlinarith only [hcm_lo, hcm_hi]

end DoubleSpacetimeTheory
