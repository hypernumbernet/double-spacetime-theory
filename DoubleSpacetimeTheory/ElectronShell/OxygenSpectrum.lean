import DoubleSpacetimeTheory.ElectronShell.Oxygen
import DoubleSpacetimeTheory.ElectronShell.CarbonSpectrum

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Oxygen core and ionic spectra: `O VII` Hylleraas core and `2³P < 2¹S` crossing,
# `O VI` alkali-like cliff, and `O V` `{2s², 2p²}` CI

This module extends `DoubleSpacetimeTheory.ElectronShell.Oxygen` with:
1. Exact rational 1-, 3-, and 6-term Hylleraas moments for the closed `O⁶⁺` (`1s² ¹S₀`) core,
   virial energies, angular anti-correlation, positive mass polarization, `I₇(¹⁶O)`, the
   `¹⁷O–¹⁶O` and `¹⁸O–¹⁶O` isotope shifts, and the `12.06 pm` core radius.
2. The singly excited para–ortho spectrum of `O VII` (`O⁶⁺`): exact first-order Slater integrals,
   the zero-parameter rational energies at `(a, b) = (8, 7)`, the widened `2³P < 2¹S₀` crossing
   (`-0.380 eV`), and the X-ray triplet together with the UV triplet.
3. The lithium-like `O VI` (`O⁵⁺`) ground determinant on the frozen core `1s(123/16)²`,
   the two-parameter and three-parameter ionization energies, and the shell cliff `I₇/I₆ = 5.40`.
4. The beryllium-like `O V` (`O⁴⁺`) single determinant and `2×2` `{2s², 2p²}` CI.
-/

open Real

namespace DoubleSpacetimeTheory

/-! ### 1. Correlated Hylleraas `O⁶⁺` (`1s² ¹S₀`) ground state (`Z = 8`) -/

def oHyllCoeffs3 : List ℚ := [1, 32 / 1000, 6 / 1000]

/-- One-term screened monopole exponent and frozen-core energy of `O⁶⁺`. -/
abbrev oCoreExpQ : ℚ := 123 / 16
def oFrozenCoreQ : ℚ := -15129 / 256

noncomputable abbrev oHyll3S : ℝ := 291579 / 250000
noncomputable abbrev oHyll3T : ℝ := 281097 / 250000
noncomputable abbrev oHyll3V : ℝ := -70460553 / 4000000
noncomputable abbrev oHyll3MP : ℝ := 511 / 25000
noncomputable abbrev oHyll3k : ℝ := -oHyll3V / (2 * oHyll3T)
noncomputable abbrev oHyll3E : ℝ := -(oHyll3V ^ 2) / (4 * oHyll3T * oHyll3S)
noncomputable abbrev oHyll3mpAu : ℝ := oHyll3k ^ 2 * oHyll3MP / oHyll3S
noncomputable abbrev oHyll3r2 : ℝ := (465567 / 62500 : ℝ) / (oHyll3S * oHyll3k ^ 2)
noncomputable abbrev oHyll3u2 : ℝ := (1897191 / 250000 : ℝ) / (oHyll3S * oHyll3k ^ 2)

noncomputable abbrev oHyll6S : ℝ := 22025847 / 16000000
noncomputable abbrev oHyll6T : ℝ := 20080269 / 16000000
noncomputable abbrev oHyll6V : ℝ := -323503371 / 16000000
noncomputable abbrev oHyll6MP : ℝ := 340321 / 16000000
noncomputable abbrev oHyll6k : ℝ := -oHyll6V / (2 * oHyll6T)
noncomputable abbrev oHyll6E : ℝ := -(oHyll6V ^ 2) / (4 * oHyll6T * oHyll6S)
noncomputable abbrev oHyll6mpAu : ℝ := oHyll6k ^ 2 * oHyll6MP / oHyll6S
noncomputable abbrev oHyll6r2 : ℝ := (148526691 / 16000000 : ℝ) / (oHyll6S * oHyll6k ^ 2)
noncomputable abbrev oHyll6u2 : ℝ := (150752529 / 16000000 : ℝ) / (oHyll6S * oHyll6k ^ 2)

/-- Exact one-term screened monopole singlet of `O⁶⁺`: `ζ_* = 123/16`, `E₁ = -15129/256 Ha`,
`⟨r₁² + r₂²⟩ = 1536/15129 a₀²`. The quadratic potential equals `-2 ζ_*`. -/
theorem oxygen_ion_hylleraas_1term_exact :
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wVol) = 1 ∧
    hyllQuadForm hyllBasis1 [1] hyllKinEntry = 1 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry (wPotZ 8)) = -123 / 8 ∧
    hyllQuadForm hyllBasis1 [1] hyllMPEntry = 0 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wR2) = 6 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wU2) = 6 ∧
    (8 : ℚ) - 5 / 16 = 123 / 16 ∧
    -((8 : ℚ) - 5 / 16) ^ 2 = -15129 / 256 ∧
    (6 : ℚ) / (123 / 16) ^ 2 = 1536 / 15129 ∧
    (-123 / 8 : ℚ) = -2 * (123 / 16) := by
  decide +kernel

/-- The screened singlet `E(ζ) = ζ² - 2 Z ζ + (5/8) ζ` at `Z = 8` is minimized at `ζ_* = 123/16`. -/
theorem oxygen_screened_singlet_minimum (ζ : ℝ) :
    ζ ^ 2 - 2 * (8 : ℝ) * ζ + (5 / 8) * ζ =
      (ζ - (123 / 16)) ^ 2 - (123 / 16) ^ 2 ∧
    -(123 / 16 : ℝ) ^ 2 ≤ ζ ^ 2 - 2 * 8 * ζ + (5 / 8) * ζ := by
  have h := helium_screened_singlet_variational_min (8 : ℝ) ζ
  have hz : (8 : ℝ) - 5 / 16 = 123 / 16 := by norm_num
  constructor
  · simpa [hz] using h.1
  · simpa [hz] using h.2.1

/-- Exact rational 3-term Hylleraas moments of `O⁶⁺` at `(1, 32/1000, 6/1000)`. -/
theorem oxygen_ion_hylleraas_3term_exact :
    hyllQuadForm hyllBasis3 oHyllCoeffs3 (hyllWeightedEntry wVol) = 291579 / 250000 ∧
    hyllQuadForm hyllBasis3 oHyllCoeffs3 hyllKinEntry = 281097 / 250000 ∧
    hyllQuadForm hyllBasis3 oHyllCoeffs3 (hyllWeightedEntry (wPotZ 8)) = -70460553 / 4000000 ∧
    hyllQuadForm hyllBasis3 oHyllCoeffs3 hyllMPEntry = 511 / 25000 ∧
    hyllQuadForm hyllBasis3 oHyllCoeffs3 (hyllWeightedEntry wR2) = 465567 / 62500 ∧
    hyllQuadForm hyllBasis3 oHyllCoeffs3 (hyllWeightedEntry wU2) = 1897191 / 250000 := by
  decide +kernel

/-- Exact rational 6-term Hylleraas moments of `O⁶⁺` at `hyllCoeffsZ8`.
The norm, kinetic, and potential integrals are the `Z = 8` row of
`helium_orbit_orbit_witnesses`; the mass-polarization and radial moments are new. -/
theorem oxygen_ion_hylleraas_6term_exact :
    hyllQuadForm hyllBasis6 hyllCoeffsZ8 (hyllWeightedEntry wVol) = 22025847 / 16000000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffsZ8 hyllKinEntry = 20080269 / 16000000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffsZ8 (hyllWeightedEntry (wPotZ 8)) = -323503371 / 16000000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffsZ8 hyllMPEntry = 340321 / 16000000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffsZ8 (hyllWeightedEntry wR2) = 148526691 / 16000000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffsZ8 (hyllWeightedEntry wU2) = 150752529 / 16000000 := by
  decide +kernel

/-- Virial energies, correlation moments, ionization energies, isotope shifts, and the rms radius
of the `O⁶⁺` core. -/
theorem oxygen_ion_hylleraas_ground_brackets :
    let r2_1 : ℝ := 1536 / 15129
    let E1 : ℝ := -(15129 / 256) * oHa16
    let I7_1 : ℝ := -64 * oRy16 - E1
    let mp3 : ℝ := oHyll3mpAu * (oMe / oM16) * oHaInf
    let E3_tot : ℝ := oHyll3E * oHa16 + mp3
    let I7_3 : ℝ := -64 * oRy16 - E3_tot
    let mp6_16 : ℝ := oHyll6mpAu * (oMe / oM16) * oHaInf
    let mp6_17 : ℝ := oHyll6mpAu * (oMe / oM17) * oHaInf
    let mp6_18 : ℝ := oHyll6mpAu * (oMe / oM18) * oHaInf
    let E6_16 : ℝ := oHyll6E * oHa16 + mp6_16
    let E6_17 : ℝ := oHyll6E * oHa17 + mp6_17
    let E6_18 : ℝ := oHyll6E * oHa18 + mp6_18
    let I7_16 : ℝ := -64 * oRy16 - E6_16
    let I7_17 : ℝ := -64 * oRy17 - E6_17
    let I7_18 : ℝ := -64 * oRy18 - E6_18
    let r_dot_3 : ℝ := (oHyll3r2 - oHyll3u2) / 2
    let r_dot_6 : ℝ := (oHyll6r2 - oHyll6u2) / 2
    let r_rms : ℝ := Real.sqrt (oHyll6r2 / 2) * (oA0 * 1e12)
    0.1015 < r2_1 ∧ r2_1 < 0.1016 ∧
      -1608.074 < E1 ∧ E1 < -1608.073 ∧
      737.339 < I7_1 ∧ I7_1 < 737.340 ∧
      7.8332 < oHyll3k ∧ oHyll3k < 7.8333 ∧
      -59.15340 < oHyll3E ∧ oHyll3E < -59.15339 ∧
      0.10408 < oHyll3r2 ∧ oHyll3r2 < 0.10410 ∧
      -0.00098 < r_dot_3 ∧ r_dot_3 < -0.00097 ∧
      1.0753 < oHyll3mpAu ∧ oHyll3mpAu < 1.0754 ∧
      1.003e-3 < mp3 ∧ mp3 < 1.005e-3 ∧
      -1609.590 < E3_tot ∧ E3_tot < -1609.589 ∧
      738.855 < I7_3 ∧ I7_3 < 738.856 ∧
      8.0552 < oHyll6k ∧ oHyll6k < 8.0553 ∧
      -59.155549 < oHyll6E ∧ oHyll6E < -59.155548 ∧
      0.10392 < oHyll6r2 ∧ oHyll6r2 < 0.10393 ∧
      -0.000779 < r_dot_6 ∧ r_dot_6 < -0.000778 ∧
      1.0025 < oHyll6mpAu ∧ oHyll6mpAu < 1.0026 ∧
      9.35e-4 < mp6_16 ∧ mp6_16 < 9.37e-4 ∧
      8.80e-4 < mp6_17 ∧ mp6_17 < 8.82e-4 ∧
      8.31e-4 < mp6_18 ∧ mp6_18 < 8.33e-4 ∧
      -1609.6484 < E6_16 ∧ E6_16 < -1609.6483 ∧
      738.9138 < I7_16 ∧ I7_16 < 738.9139 ∧
      1.552e-3 < I7_17 - I7_16 ∧ I7_17 - I7_16 < 1.554e-3 ∧
      2.927e-3 < I7_18 - I7_16 ∧ I7_18 - I7_16 < 2.929e-3 ∧
      12.06 < r_rms ∧ r_rms < 12.07 := by
  dsimp only
  have hr_lo : (0.22795 : ℝ) < Real.sqrt (oHyll6r2 / 2) :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hr_hi : Real.sqrt (oHyll6r2 / 2) < (0.22796 : ℝ) :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have ha0_lo : (52.917 : ℝ) < oA0 * 1e12 := by norm_num
  have ha0_hi : oA0 * 1e12 < (52.918 : ℝ) := by norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by nlinarith only [hr_lo, ha0_lo], by nlinarith only [hr_hi, ha0_hi]⟩

/-! ### 2. Singly excited para–ortho spectrum and the `2³P < 2¹S₀` crossing of `O VII` -/

def oExc1s : RadPoly := [(1, 0, 8)]
def oExc2sUnscr : RadPoly := [(1, 0, 4), (-4, 1, 4)]
def oExc2pUnscr : RadPoly := [(1, 1, 4)]

/-- Orthogonalized `2s` amplitude `R(r) = (1 - (8 + b) r / 3) e^{-b r}` on `1s(8)`. -/
def oExc2sOrth (b : ℚ) : RadPoly := [(1, 0, b), (-(8 + b) / 3, 1, b)]

def oOneElecH (R : RadPoly) (l : ℕ) : ℚ :=
  let dR := radDerivBP R
  let T := (1 / 2 : ℚ) * radOverlap dR dR +
    ((l * (l + 1) : ℕ) : ℚ) / 2 * radInt (radMul R R)
  let V := -8 * radInt ((radMul R R).map fun (c, n, a) => (c, n + 1, a))
  (T + V) / radNormSq R

def oExc2SEnergy (b : ℚ) (singlet : Bool) : ℚ :=
  let R2s := oExc2sOrth b
  let J := radJ oExc1s R2s
  let K := radK oExc1s R2s 0
  oOneElecH oExc1s 0 + oOneElecH R2s 0 + if singlet then J + K else J - K

def oExc2PEnergy (b : ℚ) (singlet : Bool) : ℚ :=
  let R2p : RadPoly := [(1, 1, b / 2)]
  let J := radJ oExc1s R2p
  let K := radK oExc1s R2p 1
  oOneElecH oExc1s 0 + oOneElecH R2p 1 + if singlet then J + K else J - K

def oExc21S_H11 : ℚ := 2 * oOneElecH oExc1s 0 + radJ oExc1s oExc1s
def oExc21S_H22 : ℚ := oExc2SEnergy (71 / 20) true
def oExc21S_H12Sq : ℚ :=
  let R2s := oExc2sOrth (71 / 20)
  let r0 := slaterRk (radMul oExc1s oExc1s) (radMul oExc1s R2s) 0
  2 * r0 ^ 2 / (radNormSq oExc1s ^ 3 * radNormSq R2s)

/-- Exact Slater integrals at `Z = 8`, the zero-parameter `(a, b) = (8, 7)` energies, and the
variational witnesses of `O VII`. -/
theorem oxygen_vii_excited_slater_exact :
    radJ oExc1s oExc2sUnscr = 136 / 81 ∧
    radK oExc1s oExc2sUnscr 0 = 128 / 729 ∧
    radJ oExc1s oExc2pUnscr = 472 / 243 ∧
    radK oExc1s oExc2pUnscr 1 = 896 / 6561 ∧
    (0 : ℚ) < radK oExc1s oExc2sUnscr 0 ∧
    (0 : ℚ) < radK oExc1s oExc2pUnscr 1 ∧
    oExc2PEnergy 7 false = -3126059526859 / 81715810728 ∧
    oExc2PEnergy 7 true = -3110639037131 / 81715810728 ∧
    radOverlap oExc1s (oExc2sOrth (15 / 4)) = 0 ∧
    radOverlap oExc1s (oExc2sOrth (71 / 20)) = 0 ∧
    (-38.539520 : ℚ) < oExc2SEnergy (15 / 4) false ∧ oExc2SEnergy (15 / 4) false < -38.539519 ∧
    oExc21S_H11 = -59 ∧
    (-38.28182 : ℚ) < oExc21S_H22 ∧ oExc21S_H22 < -38.28181 ∧
    (0.70205 : ℚ) < oExc21S_H12Sq ∧ oExc21S_H12Sq < 0.70206 ∧
    (-38.261967 : ℚ) < oExc2PEnergy (36 / 5) false ∧ oExc2PEnergy (36 / 5) false < -38.261966 ∧
    (-38.06732 : ℚ) < oExc2PEnergy (69 / 10) true ∧ oExc2PEnergy (69 / 10) true < -38.06731 := by
  decide +kernel

/-- The `2³P < 2¹S₀` crossing of `O⁶⁺` is `-0.380 eV`, and the four radiative lines sit at
`2.1607 nm`, `2.1808 nm`, `2.2102 nm`, and `164.17 nm`. -/
theorem oxygen_vii_excited_crossing_and_lines :
    let E_11S : ℝ := oHyll6E
    let E_23S : ℝ := (oExc2SEnergy (15 / 4) false : ℝ)
    let E_21S : ℝ := ((oExc21S_H11 : ℝ) + (oExc21S_H22 : ℝ) +
      Real.sqrt (((oExc21S_H11 : ℝ) - (oExc21S_H22 : ℝ)) ^ 2 + 4 * (oExc21S_H12Sq : ℝ))) / 2
    let E_23P : ℝ := (oExc2PEnergy (36 / 5) false : ℝ)
    let E_21P : ℝ := (oExc2PEnergy (69 / 10) true : ℝ)
    (-38.24799 : ℝ) < E_21S ∧ E_21S < -38.24797 ∧
      E_11S < E_23S ∧ E_23S < E_23P ∧ E_23P < E_21S ∧ E_21S < E_21P ∧ E_21P < -32 ∧
      0.380 < (E_21S - E_23P) * oHa16 ∧ (E_21S - E_23P) * oHa16 < 0.381 ∧
      2.1606 < oHcNm / ((E_21P - E_11S) * oHa16) ∧ oHcNm / ((E_21P - E_11S) * oHa16) < 2.1608 ∧
      2.1807 < oHcNm / ((E_23P - E_11S) * oHa16) ∧ oHcNm / ((E_23P - E_11S) * oHa16) < 2.1809 ∧
      2.2101 < oHcNm / ((E_23S - E_11S) * oHa16) ∧ oHcNm / ((E_23S - E_11S) * oHa16) < 2.2103 ∧
      164.16 < oHcNm / ((E_23P - E_23S) * oHa16) ∧ oHcNm / ((E_23P - E_23S) * oHa16) < 164.18 := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h23s_lo_q, h23s_hi_q, h11_q, h22_lo_q, h22_hi_q,
      h12_lo_q, h12_hi_q, h23p_lo_q, h23p_hi_q, h21p_lo_q, h21p_hi_q⟩ :=
    oxygen_vii_excited_slater_exact
  have h23s_lo := rat_lt_realCast (x := (-38.539520 : ℝ)) (by norm_num) h23s_lo_q
  have h23s_hi := realCast_lt_rat h23s_hi_q (x := (-38.539519 : ℝ)) (by norm_num)
  have h11 : (oExc21S_H11 : ℝ) = -59 := by exact_mod_cast h11_q
  have h22_lo := rat_lt_realCast (x := (-38.28182 : ℝ)) (by norm_num) h22_lo_q
  have h22_hi := realCast_lt_rat h22_hi_q (x := (-38.28181 : ℝ)) (by norm_num)
  have h12_lo := rat_lt_realCast (x := (0.70205 : ℝ)) (by norm_num) h12_lo_q
  have h12_hi := realCast_lt_rat h12_hi_q (x := (0.70206 : ℝ)) (by norm_num)
  have h23p_lo := rat_lt_realCast (x := (-38.261967 : ℝ)) (by norm_num) h23p_lo_q
  have h23p_hi := realCast_lt_rat h23p_hi_q (x := (-38.261966 : ℝ)) (by norm_num)
  have h21p_lo := rat_lt_realCast (x := (-38.06732 : ℝ)) (by norm_num) h21p_lo_q
  have h21p_hi := realCast_lt_rat h21p_hi_q (x := (-38.06731 : ℝ)) (by norm_num)
  set disc := ((oExc21S_H11 : ℝ) - (oExc21S_H22 : ℝ)) ^ 2 + 4 * (oExc21S_H12Sq : ℝ)
  have hdiff_lo : (-20.71819 : ℝ) < (oExc21S_H11 : ℝ) - (oExc21S_H22 : ℝ) := by linarith only [h11, h22_hi]
  have hdiff_hi : (oExc21S_H11 : ℝ) - (oExc21S_H22 : ℝ) < -20.71818 := by linarith only [h11, h22_lo]
  have hsq_lo : (20.78584 : ℝ) < Real.sqrt disc :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hdiff_lo, hdiff_hi, h12_lo])
  have hsq_hi : Real.sqrt disc < (20.78586 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by nlinarith only [hdiff_lo, hdiff_hi, h12_hi])
  set E21S := ((oExc21S_H11 : ℝ) + (oExc21S_H22 : ℝ) + Real.sqrt disc) / 2
  have h21s_lo : (-38.24799 : ℝ) < E21S := by dsimp only [E21S]; linarith only [h11, h22_lo, hsq_lo]
  have h21s_hi : E21S < (-38.24797 : ℝ) := by dsimp only [E21S]; linarith only [h11, h22_hi, hsq_hi]
  have h11s_lo : (-59.155549 : ℝ) < oHyll6E := by norm_num
  have h11s_hi : oHyll6E < (-59.155548 : ℝ) := by norm_num
  obtain ⟨hHa_lo, hHa_hi⟩ := oHa16_bounds
  have hlam_r := oWavelength_bounds (dE := (oExc2PEnergy (69 / 10) true : ℝ) - oHyll6E)
    (dE_lo := 21.08822) (dE_hi := 21.08824) (lam_lo := 2.1606) (lam_hi := 2.1608)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have hlam_i := oWavelength_bounds (dE := (oExc2PEnergy (36 / 5) false : ℝ) - oHyll6E)
    (dE_lo := 20.89357) (dE_hi := 20.89359) (lam_lo := 2.1807) (lam_hi := 2.1809)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have hlam_f := oWavelength_bounds (dE := (oExc2SEnergy (15 / 4) false : ℝ) - oHyll6E)
    (dE_lo := 20.61601) (dE_hi := 20.61604) (lam_lo := 2.2101) (lam_hi := 2.2103)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have hlam_uv := oWavelength_bounds (dE := (oExc2PEnergy (36 / 5) false : ℝ) - (oExc2SEnergy (15 / 4) false : ℝ))
    (dE_lo := 0.27755) (dE_hi := 0.27756) (lam_lo := 164.16) (lam_hi := 164.18)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨h21s_lo, h21s_hi, by linarith, by linarith, by linarith, by linarith, by linarith,
    by nlinarith only [h21s_lo, h23p_hi, hHa_lo],
    by nlinarith only [h21s_hi, h23p_lo, hHa_lo, hHa_hi],
    hlam_r.1, hlam_r.2, hlam_i.1, hlam_i.2, hlam_f.1, hlam_f.2, hlam_uv.1, hlam_uv.2⟩

/-! ### 3. Frozen core `1s(123/16)²` and lithium-like `O VI` (`O⁵⁺`) -/

def oOrb1s : RadPoly := [(1, 0, oCoreExpQ)]

/-- Valence energy `h_eff = h + 2 J(1s, nl) - K(1s, nl)` on the frozen `1s(123/16)²` core. -/
def oValEffH (R : RadPoly) (l : ℕ) : ℚ :=
  oOneElecH R l + 2 * radJ oOrb1s R - radK oOrb1s R l

def oDetEnergy (R : RadPoly) (l : ℕ) : ℚ := oFrozenCoreQ + oValEffH R l

def oOrb2sVI : RadPoly := wilsonOrb2s oCoreExpQ (14 / 5)
def oOrb2sVI_3p : RadPoly :=
  let p1 := wilsonOrb2s oCoreExpQ (16 / 5)
  let p2 := wilsonOrb2s oCoreExpQ (28 / 5)
  p1 ++ p2.map fun (c, n, a) => (-(9 / 10 : ℚ) * c, n, a)

theorem oxygen_vi_ground_exact :
    radOverlap oOrb1s oOrb2sVI = 0 ∧
    radOverlap oOrb1s oOrb2sVI_3p = 0 ∧
    (-64.11200 : ℚ) < oDetEnergy oOrb2sVI 0 ∧ oDetEnergy oOrb2sVI 0 < -64.11199 ∧
    (-64.16474 : ℚ) < oDetEnergy oOrb2sVI_3p 0 ∧ oDetEnergy oOrb2sVI_3p 0 < -64.16473 := by
  decide +kernel

/-- `I₆ = 136.443 → 137.878 eV`, and the one-term cliff `I₇⁽¹⁾ / I₆^det` is `5.40`. -/
theorem oxygen_vi_ionization_cliff :
    let E2 : ℝ := (oDetEnergy oOrb2sVI 0 : ℝ)
    let E3 : ℝ := (oDetEnergy oOrb2sVI_3p 0 : ℝ)
    let I6_2 : ℝ := ((oFrozenCoreQ : ℝ) - E2) * oHa16
    let I6_3 : ℝ := ((oFrozenCoreQ : ℝ) - E3) * oHa16
    let I7_1 : ℝ := -64 * oRy16 - (-(15129 / 256) * oHa16)
    136.442 < I6_2 ∧ I6_2 < 136.444 ∧
      137.877 < I6_3 ∧ I6_3 < 137.879 ∧
      5.403 < I7_1 / I6_2 ∧ I7_1 / I6_2 < 5.406 := by
  dsimp only
  obtain ⟨_, _, h2_lo_q, h2_hi_q, h3_lo_q, h3_hi_q⟩ := oxygen_vi_ground_exact
  have h2_lo := rat_lt_realCast (x := (-64.11200 : ℝ)) (by norm_num) h2_lo_q
  have h2_hi := realCast_lt_rat h2_hi_q (x := (-64.11199 : ℝ)) (by norm_num)
  have h3_lo := rat_lt_realCast (x := (-64.16474 : ℝ)) (by norm_num) h3_lo_q
  have h3_hi := realCast_lt_rat h3_hi_q (x := (-64.16473 : ℝ)) (by norm_num)
  have hcore : (oFrozenCoreQ : ℝ) = -15129 / 256 := by unfold oFrozenCoreQ; norm_num
  obtain ⟨hHa_lo, hHa_hi⟩ := oHa16_bounds
  obtain ⟨hRy_lo, hRy_hi⟩ := oRy16_bounds
  have hI2_lo : (136.442 : ℝ) < ((oFrozenCoreQ : ℝ) - (oDetEnergy oOrb2sVI 0 : ℝ)) * oHa16 := by
    nlinarith only [h2_hi, hcore, hHa_lo]
  have hI2_hi : ((oFrozenCoreQ : ℝ) - (oDetEnergy oOrb2sVI 0 : ℝ)) * oHa16 < 136.444 := by
    nlinarith only [h2_lo, hcore, hHa_hi]
  have hI3_lo : (137.877 : ℝ) < ((oFrozenCoreQ : ℝ) - (oDetEnergy oOrb2sVI_3p 0 : ℝ)) * oHa16 := by
    nlinarith only [h3_hi, hcore, hHa_lo]
  have hI3_hi : ((oFrozenCoreQ : ℝ) - (oDetEnergy oOrb2sVI_3p 0 : ℝ)) * oHa16 < 137.879 := by
    nlinarith only [h3_lo, hcore, hHa_hi]
  have hI7_lo : (737.339 : ℝ) < -64 * oRy16 - (-(15129 / 256) * oHa16) := by
    nlinarith only [hRy_hi, hHa_lo]
  have hI7_hi : -64 * oRy16 - (-(15129 / 256) * oHa16) < 737.340 := by
    nlinarith only [hRy_lo, hHa_hi]
  have hI2_pos : (0 : ℝ) < ((oFrozenCoreQ : ℝ) - (oDetEnergy oOrb2sVI 0 : ℝ)) * oHa16 :=
    lt_trans (by norm_num) hI2_lo
  refine ⟨hI2_lo, hI2_hi, hI3_lo, hI3_hi, ?_, ?_⟩
  · rw [lt_div_iff₀ hI2_pos]; nlinarith only [hI7_lo, hI2_hi]
  · rw [div_lt_iff₀ hI2_pos]; nlinarith only [hI7_hi, hI2_lo]

/-! ### 4. Beryllium-like `O V` (`O⁴⁺`): single determinant and `{2s², 2p²}` CI -/

def oOrb2sV : RadPoly := wilsonOrb2s oCoreExpQ (67 / 25)
def oOrb2pV : RadPoly := [(1, 1, 29 / 10)]

def oVH11 : ℚ := oFrozenCoreQ + 2 * oValEffH oOrb2sV 0 + radJ oOrb2sV oOrb2sV
def oVH22 : ℚ :=
  oFrozenCoreQ + 2 * oValEffH oOrb2pV 1 + radJ oOrb2pV oOrb2pV + (2 / 5 : ℚ) * radFk oOrb2pV 2
def oVH12Sq : ℚ := (1 / 3 : ℚ) * (radGk oOrb2sV oOrb2pV 1) ^ 2

theorem oxygen_v_slater_exact :
    radOverlap oOrb1s oOrb2sV = 0 ∧
    (-68.17131 : ℚ) < oVH11 ∧ oVH11 < -68.17130 ∧
    (-67.02694 : ℚ) < oVH22 ∧ oVH22 < -67.02693 ∧
    (0.12060 : ℚ) < oVH12Sq ∧ oVH12Sq < 0.12061 := by
  decide +kernel

noncomputable abbrev oVCI_E : ℝ :=
  ((oVH11 : ℝ) + (oVH22 : ℝ) -
    Real.sqrt (((oVH11 : ℝ) - (oVH22 : ℝ)) ^ 2 + 4 * (oVH12Sq : ℝ))) / 2

/-- The `{2s², 2p²}` CI ground state of `O⁴⁺` lies in `(-68.26847, -68.26843) Ha`.
Relative to the two-parameter `O⁵⁺` determinant, `I₅` rises from `110.455 eV` to `113.099 eV`. -/
theorem oxygen_v_ci_and_ionization :
    (-68.26847 : ℝ) < oVCI_E ∧ oVCI_E < -68.26843 ∧
      let I5_det : ℝ := ((oDetEnergy oOrb2sVI 0 : ℝ) - (oVH11 : ℝ)) * oHa16
      let I5_ci : ℝ := ((oDetEnergy oOrb2sVI 0 : ℝ) - oVCI_E) * oHa16
      let dE : ℝ := ((oVH11 : ℝ) - oVCI_E) * oHa16
      110.454 < I5_det ∧ I5_det < 110.456 ∧
        113.096 < I5_ci ∧ I5_ci < 113.102 ∧
        2.642 < dE ∧ dE < 2.645 := by
  obtain ⟨_, h11_lo_q, h11_hi_q, h22_lo_q, h22_hi_q, h12_lo_q, h12_hi_q⟩ := oxygen_v_slater_exact
  obtain ⟨_, _, h2_lo_q, h2_hi_q, _⟩ := oxygen_vi_ground_exact
  have h11_lo := rat_lt_realCast (x := (-68.17131 : ℝ)) (by norm_num) h11_lo_q
  have h11_hi := realCast_lt_rat h11_hi_q (x := (-68.17130 : ℝ)) (by norm_num)
  have h22_lo := rat_lt_realCast (x := (-67.02694 : ℝ)) (by norm_num) h22_lo_q
  have h22_hi := realCast_lt_rat h22_hi_q (x := (-67.02693 : ℝ)) (by norm_num)
  have h12_lo := rat_lt_realCast (x := (0.12060 : ℝ)) (by norm_num) h12_lo_q
  have h12_hi := realCast_lt_rat h12_hi_q (x := (0.12061 : ℝ)) (by norm_num)
  have h2_lo := rat_lt_realCast (x := (-64.11200 : ℝ)) (by norm_num) h2_lo_q
  have h2_hi := realCast_lt_rat h2_hi_q (x := (-64.11199 : ℝ)) (by norm_num)
  set disc := ((oVH11 : ℝ) - (oVH22 : ℝ)) ^ 2 + 4 * (oVH12Sq : ℝ)
  have hd_lo : (-1.14438 : ℝ) < (oVH11 : ℝ) - (oVH22 : ℝ) := by linarith only [h11_lo, h22_hi]
  have hd_hi : (oVH11 : ℝ) - (oVH22 : ℝ) < -1.14436 := by linarith only [h11_hi, h22_lo]
  have hsq_lo : (1.33864 : ℝ) < Real.sqrt disc :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hd_lo, hd_hi, h12_lo])
  have hsq_hi : Real.sqrt disc < (1.33868 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by nlinarith only [hd_lo, hd_hi, h12_hi])
  have hE_lo : (-68.26847 : ℝ) < oVCI_E := by
    unfold oVCI_E; linarith only [h11_lo, h22_lo, hsq_hi]
  have hE_hi : oVCI_E < (-68.26843 : ℝ) := by
    unfold oVCI_E; linarith only [h11_hi, h22_hi, hsq_lo]
  obtain ⟨hHa_lo, hHa_hi⟩ := oHa16_bounds
  refine ⟨hE_lo, hE_hi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith only [h2_lo, h11_hi, hHa_lo]
  · nlinarith only [h2_hi, h11_lo, hHa_hi]
  · nlinarith only [h2_lo, hE_hi, hHa_lo]
  · nlinarith only [h2_hi, hE_lo, hHa_hi]
  · nlinarith only [h11_lo, hE_hi, hHa_lo]
  · nlinarith only [h11_hi, hE_lo, hHa_hi]

/-- The `2p²` weight in the `O⁴⁺` ground CI is `7.26%`. -/
theorem oxygen_v_ci_weight :
    let w : ℝ := (oVH12Sq : ℝ) / (((oVH22 : ℝ) - oVCI_E) ^ 2 + (oVH12Sq : ℝ))
    0.0725 < w ∧ w < 0.0727 := by
  dsimp only
  obtain ⟨_, h11_lo_q, h11_hi_q, h22_lo_q, h22_hi_q, h12_lo_q, h12_hi_q⟩ := oxygen_v_slater_exact
  obtain ⟨hE_lo, hE_hi, _⟩ := oxygen_v_ci_and_ionization
  have h22_lo := rat_lt_realCast (x := (-67.02694 : ℝ)) (by norm_num) h22_lo_q
  have h22_hi := realCast_lt_rat h22_hi_q (x := (-67.02693 : ℝ)) (by norm_num)
  have h12_lo := rat_lt_realCast (x := (0.12060 : ℝ)) (by norm_num) h12_lo_q
  have h12_hi := realCast_lt_rat h12_hi_q (x := (0.12061 : ℝ)) (by norm_num)
  have hgap_lo : (1.24149 : ℝ) < (oVH22 : ℝ) - oVCI_E := by linarith only [h22_lo, hE_hi]
  have hgap_hi : (oVH22 : ℝ) - oVCI_E < 1.24154 := by linarith only [h22_hi, hE_lo]
  have hden_pos : (0 : ℝ) < ((oVH22 : ℝ) - oVCI_E) ^ 2 + (oVH12Sq : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden_pos]; nlinarith only [h12_lo, h12_hi, hgap_lo, hgap_hi]
  · rw [div_lt_iff₀ hden_pos]; nlinarith only [h12_lo, h12_hi, hgap_lo, hgap_hi]

/-! ### 5. `O VI` resonance lifetime and the `O IV`–`O II` ground determinants -/

def oOrb2pVI : RadPoly := [(1, 1, 313 / 100)]

def oIVGround (R2s R2p : RadPoly) : ℚ :=
  oFrozenCoreQ + 2 * oValEffH R2s 0 + radJ R2s R2s +
    oValEffH R2p 1 + 2 * radJ R2s R2p - (1 / 3 : ℚ) * radGk R2s R2p 1

def oIIITerm (R2s R2p : RadPoly) (f2c : ℚ) : ℚ :=
  oFrozenCoreQ + 2 * oValEffH R2s 0 + radJ R2s R2s +
    2 * oValEffH R2p 1 + 4 * radJ R2s R2p - (2 / 3 : ℚ) * radGk R2s R2p 1 +
    radJ R2p R2p + f2c * radFk R2p 2

def oIITerm (R2s R2p : RadPoly) (f2c : ℚ) : ℚ :=
  oFrozenCoreQ + 2 * oValEffH R2s 0 + radJ R2s R2s +
    3 * oValEffH R2p 1 + 6 * radJ R2s R2p - radGk R2s R2p 1 +
    3 * radJ R2p R2p + f2c * radFk R2p 2

def oOrb2sIV : RadPoly := wilsonOrb2s oCoreExpQ (64 / 25)
def oOrb2pIV : RadPoly := [(1, 1, 141 / 50)]
def oOrb2pIV_DZ : RadPoly := [(1, 1, 13 / 5), (3 / 5, 1, 5)]
def oOrb2sIII : RadPoly := wilsonOrb2s oCoreExpQ (61 / 25)
def oOrb2pIII : RadPoly := [(1, 1, 66 / 25)]
def oOrb2pIII_DZ : RadPoly := [(1, 1, 23 / 10), (6 / 5, 1, 22 / 5)]
def oOrb2sII : RadPoly := wilsonOrb2s oCoreExpQ (233 / 100)
def oOrb2pII : RadPoly := [(1, 1, 49 / 20)]
def oOrb2pII_DZ : RadPoly := [(1, 1, 2), (2, 1, 4)]

theorem oxygen_vi_resonance_and_cation_grounds :
    (-63.71582 : ℚ) < oDetEnergy oOrb2pVI 1 ∧ oDetEnergy oOrb2pVI 1 < -63.71581 ∧
    (0.6996 : ℚ) < radTransProd oOrb2sVI oOrb2pVI 1 1 ∧
      radTransProd oOrb2sVI oOrb2pVI 1 1 < 0.6997 ∧
    (-71.01768 : ℚ) < oIVGround oOrb2sIV oOrb2pIV ∧ oIVGround oOrb2sIV oOrb2pIV < -71.01767 ∧
    (-71.02977 : ℚ) < oIVGround oOrb2sIV oOrb2pIV_DZ ∧
      oIVGround oOrb2sIV oOrb2pIV_DZ < -71.02976 ∧
    (-73.00817 : ℚ) < oIIITerm oOrb2sIII oOrb2pIII (-1 / 5) ∧
      oIIITerm oOrb2sIII oOrb2pIII (-1 / 5) < -73.00816 ∧
    (-73.05034 : ℚ) < oIIITerm oOrb2sIII oOrb2pIII_DZ (-1 / 5) ∧
      oIIITerm oOrb2sIII oOrb2pIII_DZ (-1 / 5) < -73.05033 ∧
    (-74.23128 : ℚ) < oIITerm oOrb2sII oOrb2pII (-3 / 5) ∧
      oIITerm oOrb2sII oOrb2pII (-3 / 5) < -74.23127 ∧
    (-74.32996 : ℚ) < oIITerm oOrb2sII oOrb2pII_DZ (-3 / 5) ∧
      oIITerm oOrb2sII oOrb2pII_DZ (-3 / 5) < -74.32995 := by
  decide +kernel

/-- The `O⁵⁺` `2²P → 2²S` lifetime is `3.22 ns`, and the cation ionization ladder is
`I₄ = 77.451 → 77.780 eV`, `I₃ = 54.162 → 54.980 eV`, `I₂ = 33.281 → 34.819 eV`. -/
theorem oxygen_vi_lifetime_and_cation_ionization :
    let E2s : ℝ := (oDetEnergy oOrb2sVI 0 : ℝ)
    let E2p : ℝ := (oDetEnergy oOrb2pVI 1 : ℝ)
    let dE : ℝ := E2p - E2s
    let f : ℝ := (2 / 3 : ℝ) * dE * (radTransProd oOrb2sVI oOrb2pVI 1 1 : ℝ)
    let A : ℝ := oRadRatePref * dE ^ 2 * f
    let I4 : ℝ := ((oVH11 : ℝ) - (oIVGround oOrb2sIV oOrb2pIV : ℝ)) * oHa16
    let I4dz : ℝ := ((oVH11 : ℝ) - (oIVGround oOrb2sIV oOrb2pIV_DZ : ℝ)) * oHa16
    let I3 : ℝ := ((oIVGround oOrb2sIV oOrb2pIV : ℝ) -
      (oIIITerm oOrb2sIII oOrb2pIII (-1 / 5) : ℝ)) * oHa16
    let I3dz : ℝ := ((oIVGround oOrb2sIV oOrb2pIV_DZ : ℝ) -
      (oIIITerm oOrb2sIII oOrb2pIII_DZ (-1 / 5) : ℝ)) * oHa16
    let I2 : ℝ := ((oIIITerm oOrb2sIII oOrb2pIII (-1 / 5) : ℝ) -
      (oIITerm oOrb2sII oOrb2pII (-3 / 5) : ℝ)) * oHa16
    let I2dz : ℝ := ((oIIITerm oOrb2sIII oOrb2pIII_DZ (-1 / 5) : ℝ) -
      (oIITerm oOrb2sII oOrb2pII_DZ (-3 / 5) : ℝ)) * oHa16
    0.39617 < dE ∧ dE < 0.39619 ∧
      0.1847 < f ∧ f < 0.1849 ∧
      3.21e-9 < 1 / A ∧ 1 / A < 3.23e-9 ∧
      77.450 < I4 ∧ I4 < 77.453 ∧
      77.779 < I4dz ∧ I4dz < 77.782 ∧
      54.161 < I3 ∧ I3 < 54.164 ∧
      54.979 < I3dz ∧ I3dz < 54.982 ∧
      33.280 < I2 ∧ I2 < 33.283 ∧
      34.818 < I2dz ∧ I2dz < 34.821 := by
  dsimp only
  obtain ⟨_, _, h2_lo_q, h2_hi_q, _⟩ := oxygen_vi_ground_exact
  obtain ⟨h2p_lo_q, h2p_hi_q, hdip_lo_q, hdip_hi_q, h4_lo_q, h4_hi_q, h4d_lo_q, h4d_hi_q,
      h3_lo_q, h3_hi_q, h3d_lo_q, h3d_hi_q, h2s_lo_q, h2s_hi_q, h2d_lo_q, h2d_hi_q⟩ :=
    oxygen_vi_resonance_and_cation_grounds
  obtain ⟨_, h11_lo_q, h11_hi_q, _⟩ := oxygen_v_slater_exact
  have h2_lo := rat_lt_realCast (x := (-64.11200 : ℝ)) (by norm_num) h2_lo_q
  have h2_hi := realCast_lt_rat h2_hi_q (x := (-64.11199 : ℝ)) (by norm_num)
  have h2p_lo := rat_lt_realCast (x := (-63.71582 : ℝ)) (by norm_num) h2p_lo_q
  have h2p_hi := realCast_lt_rat h2p_hi_q (x := (-63.71581 : ℝ)) (by norm_num)
  have hdip_lo := rat_lt_realCast (x := (0.6996 : ℝ)) (by norm_num) hdip_lo_q
  have hdip_hi := realCast_lt_rat hdip_hi_q (x := (0.6997 : ℝ)) (by norm_num)
  have h4_lo := rat_lt_realCast (x := (-71.01768 : ℝ)) (by norm_num) h4_lo_q
  have h4_hi := realCast_lt_rat h4_hi_q (x := (-71.01767 : ℝ)) (by norm_num)
  have h4d_lo := rat_lt_realCast (x := (-71.02977 : ℝ)) (by norm_num) h4d_lo_q
  have h4d_hi := realCast_lt_rat h4d_hi_q (x := (-71.02976 : ℝ)) (by norm_num)
  have h3_lo := rat_lt_realCast (x := (-73.00817 : ℝ)) (by norm_num) h3_lo_q
  have h3_hi := realCast_lt_rat h3_hi_q (x := (-73.00816 : ℝ)) (by norm_num)
  have h3d_lo := rat_lt_realCast (x := (-73.05034 : ℝ)) (by norm_num) h3d_lo_q
  have h3d_hi := realCast_lt_rat h3d_hi_q (x := (-73.05033 : ℝ)) (by norm_num)
  have h2s_lo := rat_lt_realCast (x := (-74.23128 : ℝ)) (by norm_num) h2s_lo_q
  have h2s_hi := realCast_lt_rat h2s_hi_q (x := (-74.23127 : ℝ)) (by norm_num)
  have h2d_lo := rat_lt_realCast (x := (-74.32996 : ℝ)) (by norm_num) h2d_lo_q
  have h2d_hi := realCast_lt_rat h2d_hi_q (x := (-74.32995 : ℝ)) (by norm_num)
  have h11_lo := rat_lt_realCast (x := (-68.17131 : ℝ)) (by norm_num) h11_lo_q
  have h11_hi := realCast_lt_rat h11_hi_q (x := (-68.17130 : ℝ)) (by norm_num)
  obtain ⟨hHa_lo, hHa_hi⟩ := oHa16_bounds
  have hd_lo : (0.39617 : ℝ) < (oDetEnergy oOrb2pVI 1 : ℝ) - (oDetEnergy oOrb2sVI 0 : ℝ) := by
    linarith only [h2p_lo, h2_hi]
  have hd_hi : (oDetEnergy oOrb2pVI 1 : ℝ) - (oDetEnergy oOrb2sVI 0 : ℝ) < 0.39619 := by
    linarith only [h2p_hi, h2_lo]
  set dE := (oDetEnergy oOrb2pVI 1 : ℝ) - (oDetEnergy oOrb2sVI 0 : ℝ)
  set dip := (radTransProd oOrb2sVI oOrb2pVI 1 1 : ℝ)
  have hdip_pos : (0 : ℝ) < dip := lt_trans (by norm_num) hdip_lo
  have hd_pos : (0 : ℝ) < dE := lt_trans (by norm_num) hd_lo
  have hmul_lo : (0.39617 : ℝ) * 0.6996 < dE * dip :=
    mul_lt_mul hd_lo hdip_lo.le (by norm_num) (le_of_lt hd_pos)
  have hmul_hi : dE * dip < (0.39619 : ℝ) * 0.6997 :=
    mul_lt_mul hd_hi hdip_hi.le hdip_pos (by norm_num)
  have hf_lo : (0.1847 : ℝ) < (2 / 3) * dE * dip := by
    have hnum : (0.1847 : ℝ) < (2 / 3) * (0.39617 * 0.6996) := by norm_num
    have hstep : (2 / 3 : ℝ) * (0.39617 * 0.6996) < (2 / 3) * (dE * dip) :=
      mul_lt_mul_of_pos_left hmul_lo (by norm_num)
    have hassoc : (2 / 3 : ℝ) * dE * dip = (2 / 3) * (dE * dip) := by ring
    rw [hassoc]; linarith
  have hf_hi : (2 / 3) * dE * dip < (0.1849 : ℝ) := by
    have hnum : (2 / 3 : ℝ) * (0.39619 * 0.6997) < 0.1849 := by norm_num
    have hstep : (2 / 3 : ℝ) * (dE * dip) < (2 / 3) * (0.39619 * 0.6997) :=
      mul_lt_mul_of_pos_left hmul_hi (by norm_num)
    have hassoc : (2 / 3 : ℝ) * dE * dip = (2 / 3) * (dE * dip) := by ring
    rw [hassoc]; linarith
  have hsq_lo : (0.39617 : ℝ) ^ 2 < dE ^ 2 := by
    have h := mul_lt_mul hd_lo hd_lo.le (by norm_num) (le_of_lt hd_pos)
    simpa [pow_two, mul_assoc] using h
  have hsq_hi : dE ^ 2 < (0.39619 : ℝ) ^ 2 := by
    have h := mul_lt_mul hd_hi hd_hi.le hd_pos (by norm_num)
    simpa [pow_two] using h
  have hP_lo : (10700000000 : ℝ) < oRadRatePref := by norm_num
  have hP_hi : oRadRatePref < (10720000000 : ℝ) := by norm_num
  set A := oRadRatePref * dE ^ 2 * ((2 / 3) * dE * dip)
  have hA_lo : (3.101e8 : ℝ) < A := by
    have hfd : (0.15695 : ℝ) * 0.1847 < dE ^ 2 * ((2 / 3) * dE * dip) := by
      have hsq : (0.15695 : ℝ) < dE ^ 2 := by nlinarith only [hsq_lo]
      exact mul_lt_mul hsq hf_lo.le (by norm_num) (le_of_lt (lt_trans (by norm_num) hsq_lo))
    have hsc : (10700000000 : ℝ) * (0.15695 * 0.1847) < oRadRatePref * (dE ^ 2 * ((2 / 3) * dE * dip)) :=
      mul_lt_mul hP_lo hfd.le (by norm_num) (le_of_lt (lt_trans (by norm_num) hP_lo))
    have hnum : (3.101e8 : ℝ) < 10700000000 * (0.15695 * 0.1847) := by norm_num
    have hassoc : oRadRatePref * dE ^ 2 * ((2 / 3) * dE * dip) =
        oRadRatePref * (dE ^ 2 * ((2 / 3) * dE * dip)) := by ring
    unfold A; rw [hassoc]; linarith
  have hA_hi : A < (3.112e8 : ℝ) := by
    have hfd : dE ^ 2 * ((2 / 3) * dE * dip) < (0.15697 : ℝ) * 0.1849 := by
      have hsq : dE ^ 2 < 0.15697 := by nlinarith only [hsq_hi]
      exact mul_lt_mul hsq hf_hi.le (by linarith only [hf_lo]) (by norm_num)
    have hsc : oRadRatePref * (dE ^ 2 * ((2 / 3) * dE * dip)) < (10720000000 : ℝ) * (0.15697 * 0.1849) :=
      mul_lt_mul' hP_hi.le hfd (by nlinarith only [hsq_lo, hf_lo]) (by norm_num)
    have hnum : (10720000000 : ℝ) * (0.15697 * 0.1849) < 3.112e8 := by norm_num
    have hassoc : oRadRatePref * dE ^ 2 * ((2 / 3) * dE * dip) =
        oRadRatePref * (dE ^ 2 * ((2 / 3) * dE * dip)) := by ring
    unfold A; rw [hassoc]; linarith
  have hA_pos : (0 : ℝ) < A := lt_trans (by norm_num) hA_lo
  refine ⟨hd_lo, hd_hi, hf_lo, hf_hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hA_pos]
    have hc : (3.21e-9 : ℝ) * 3.112e8 < 1 := by norm_num
    have hmul : (3.21e-9 : ℝ) * A < (3.21e-9) * 3.112e8 :=
      mul_lt_mul_of_pos_left hA_hi (by norm_num)
    linarith
  · rw [div_lt_iff₀ hA_pos]
    have hc : (1 : ℝ) < (3.23e-9) * 3.101e8 := by norm_num
    have hmul : (3.23e-9 : ℝ) * 3.101e8 < (3.23e-9) * A :=
      mul_lt_mul_of_pos_left hA_lo (by norm_num)
    linarith
  · nlinarith only [h11_lo, h4_hi, hHa_lo]
  · nlinarith only [h11_hi, h4_lo, hHa_hi]
  · nlinarith only [h11_lo, h4d_hi, hHa_lo]
  · nlinarith only [h11_hi, h4d_lo, hHa_hi]
  · nlinarith only [h4_lo, h3_hi, hHa_lo]
  · nlinarith only [h4_hi, h3_lo, hHa_hi]
  · nlinarith only [h4d_lo, h3d_hi, hHa_lo]
  · nlinarith only [h4d_hi, h3d_lo, hHa_hi]
  · nlinarith only [h3_lo, h2s_hi, hHa_lo]
  · have hdiff : (oIIITerm oOrb2sIII oOrb2pIII (-1 / 5) : ℝ) -
        (oIITerm oOrb2sII oOrb2pII (-3 / 5) : ℝ) < 1.22312 := by
      linarith only [h3_hi, h2s_lo]
    have hmul : ((oIIITerm oOrb2sIII oOrb2pIII (-1 / 5) : ℝ) -
        (oIITerm oOrb2sII oOrb2pII (-3 / 5) : ℝ)) * oHa16 < 1.22312 * 27.21046 :=
      mul_lt_mul hdiff hHa_hi.le (lt_trans (by norm_num) hHa_lo) (by norm_num)
    have hnum : (1.22312 : ℝ) * 27.21046 < 33.283 := by norm_num
    linarith
  · nlinarith only [h3d_lo, h2d_hi, hHa_lo]
  · nlinarith only [h3d_hi, h2d_lo, hHa_hi]

end DoubleSpacetimeTheory
