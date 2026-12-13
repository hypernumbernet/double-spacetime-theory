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
noncomputable abbrev oHyll3s1 : ℝ := (112391 / 31250 : ℝ) / (oHyll3S * oHyll3k)
noncomputable abbrev oHyll3b1 : ℝ := (365469 / 50000 : ℝ) / (oHyll3S * 3 * oHyll3k ^ 2)
noncomputable abbrev oHyll3b2 : ℝ := (4773171 / 125000 : ℝ) / (oHyll3S * 6 * oHyll3k ^ 3)

noncomputable abbrev oHyll6S : ℝ := 22025847 / 16000000
noncomputable abbrev oHyll6T : ℝ := 20080269 / 16000000
noncomputable abbrev oHyll6V : ℝ := -323503371 / 16000000
noncomputable abbrev oHyll6MP : ℝ := 340321 / 16000000
noncomputable abbrev oHyll6k : ℝ := -oHyll6V / (2 * oHyll6T)
noncomputable abbrev oHyll6E : ℝ := -(oHyll6V ^ 2) / (4 * oHyll6T * oHyll6S)
noncomputable abbrev oHyll6mpAu : ℝ := oHyll6k ^ 2 * oHyll6MP / oHyll6S
noncomputable abbrev oHyll6r2 : ℝ := (148526691 / 16000000 : ℝ) / (oHyll6S * oHyll6k ^ 2)
noncomputable abbrev oHyll6u2 : ℝ := (150752529 / 16000000 : ℝ) / (oHyll6S * oHyll6k ^ 2)
noncomputable abbrev oHyll6s1 : ℝ := (69823657 / 16000000 : ℝ) / (oHyll6S * oHyll6k)
noncomputable abbrev oHyll6b1 : ℝ := (146300853 / 16000000 : ℝ) / (oHyll6S * 3 * oHyll6k ^ 2)
noncomputable abbrev oHyll6b2 : ℝ := (1568657487 / 32000000 : ℝ) / (oHyll6S * 6 * oHyll6k ^ 3)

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

/-! ### 6. Hylleraas polarizability moments, full `O VI`–`O II` excited spectra, CI & dipole interference -/

/-- Exact rational 3- and 6-term Hylleraas polarizability moments (`wS1`, `wB1`, `wB2`) of `O⁶⁺`. -/
theorem oxygen_ion_hylleraas_pol_moments_exact :
    hyllQuadForm hyllBasis3 oHyllCoeffs3 (hyllWeightedEntry wS1) = 112391 / 31250 ∧
    hyllQuadForm hyllBasis3 oHyllCoeffs3 (hyllWeightedEntry wB1) = 365469 / 50000 ∧
    hyllQuadForm hyllBasis3 oHyllCoeffs3 (hyllWeightedEntry wB2) = 4773171 / 125000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffsZ8 (hyllWeightedEntry wS1) = 69823657 / 16000000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffsZ8 (hyllWeightedEntry wB1) = 146300853 / 16000000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffsZ8 (hyllWeightedEntry wB2) = 1568657487 / 32000000 := by
  decide +kernel

def oOrb3sVI : RadPoly :=
  let raw : RadPoly := [(1, 2, 44 / 25)]
  let s1 := radOverlap oOrb1s raw / radNormSq oOrb1s
  let p1 := raw ++ oOrb1s.map fun (c, n, a) => (-s1 * c, n, a)
  let s2 := radOverlap oOrb2sVI p1 / radNormSq oOrb2sVI
  p1 ++ oOrb2sVI.map fun (c, n, a) => (-s2 * c, n, a)

/-- Hydrogenic-node `3p` orbital `(r - c r²) e^{-(41/20)r}` orthogonalized to `2p(313/100)`. -/
def oOrb3pVI : RadPoly :=
  let p1 : RadPoly := [(1, 1, 41 / 20)]
  let p2 : RadPoly := [(1, 2, 41 / 20)]
  let c := radOverlap oOrb2pVI p1 / radOverlap oOrb2pVI p2
  [(1, 1, 41 / 20), (-c, 2, 41 / 20)]

def oOrb3dVI : RadPoly := [(1, 2, 2)]

/-- Exact rational `O VI` (`O⁵⁺`) `3s`, `3p`, `3d` orthogonality, energies, and `1s`/`2s` radii. -/
theorem oxygen_vi_full_spectrum_exact :
    radOverlap oOrb1s oOrb3sVI = 0 ∧
    radOverlap oOrb2sVI oOrb3sVI = 0 ∧
    radOverlap oOrb2pVI oOrb3pVI = 0 ∧
    (-61.21304 : ℚ) < oDetEnergy oOrb3sVI 0 ∧ oDetEnergy oOrb3sVI 0 < -61.21303 ∧
    (-61.13330 : ℚ) < oDetEnergy oOrb3pVI 1 ∧ oDetEnergy oOrb3pVI 1 < -61.13329 ∧
    (-61.09857 : ℚ) < oDetEnergy oOrb3dVI 2 ∧ oDetEnergy oOrb3dVI 2 < -61.09856 ∧
    (0.1951 : ℚ) < radMoment oOrb1s 1 ∧ radMoment oOrb1s 1 < 0.1952 ∧
    (0.05076 : ℚ) < radMoment oOrb1s 2 ∧ radMoment oOrb1s 2 < 0.05077 ∧
    (0.9300 : ℚ) < radMoment oOrb2sVI 1 ∧ radMoment oOrb2sVI 1 < 0.9301 ∧
    (1.0302 : ℚ) < radMoment oOrb2sVI 2 ∧ radMoment oOrb2sVI 2 < 1.0303 := by
  decide +kernel

/-- Complete `O VI` (`O⁵⁺`) Ritz quantum defects (`Z_eff = 6`), UV/EUV lines
(`115.01, 15.30, 18.21, 17.41 nm`), and `1s`/`2s` rms radii (`11.92 pm`, `53.71 pm`). -/
theorem oxygen_vi_quantum_defects_and_euv_lines :
    let Ec : ℝ := (oFrozenCoreQ : ℝ)
    let E2s : ℝ := (oDetEnergy oOrb2sVI 0 : ℝ)
    let E2p : ℝ := (oDetEnergy oOrb2pVI 1 : ℝ)
    let E3s : ℝ := (oDetEnergy oOrb3sVI 0 : ℝ)
    let E3p : ℝ := (oDetEnergy oOrb3pVI 1 : ℝ)
    let E3d : ℝ := (oDetEnergy oOrb3dVI 2 : ℝ)
    let d2s : ℝ := 2 - 6 / Real.sqrt (2 * (Ec - E2s))
    let d2p : ℝ := 2 - 6 / Real.sqrt (2 * (Ec - E2p))
    let d3s : ℝ := 3 - 6 / Real.sqrt (2 * (Ec - E3s))
    let d3p : ℝ := 3 - 6 / Real.sqrt (2 * (Ec - E3p))
    let d3d : ℝ := 3 - 6 / Real.sqrt (2 * (Ec - E3d))
    E2s < E2p ∧ E2p < E3s ∧ E3s < E3p ∧ E3p < E3d ∧ E3d < Ec ∧
      0.105 < d2s ∧ d2s < 0.106 ∧
      0.025 < d2p ∧ d2p < 0.027 ∧
      0.082 < d3s ∧ d3s < 0.084 ∧
      0.026 < d3p ∧ d3p < 0.027 ∧
      0.0006 < d3d ∧ d3d < 0.0008 ∧
      114.99 < oHcNm / ((E2p - E2s) * oHa16) ∧ oHcNm / ((E2p - E2s) * oHa16) < 115.03 ∧
      15.29 < oHcNm / ((E3p - E2s) * oHa16) ∧ oHcNm / ((E3p - E2s) * oHa16) < 15.31 ∧
      18.20 < oHcNm / ((E3s - E2p) * oHa16) ∧ oHcNm / ((E3s - E2p) * oHa16) < 18.22 ∧
      17.40 < oHcNm / ((E3d - E2p) * oHa16) ∧ oHcNm / ((E3d - E2p) * oHa16) < 17.42 := by
  dsimp only
  obtain ⟨_, _, h2s_lo_q, h2s_hi_q, _⟩ := oxygen_vi_ground_exact
  obtain ⟨h2p_lo_q, h2p_hi_q, _⟩ := oxygen_vi_resonance_and_cation_grounds
  obtain ⟨_, _, _, h3s_lo_q, h3s_hi_q, h3p_lo_q, h3p_hi_q, h3d_lo_q, h3d_hi_q, _⟩ :=
    oxygen_vi_full_spectrum_exact
  set E2s : ℝ := (oDetEnergy oOrb2sVI 0 : ℝ)
  set E2p : ℝ := (oDetEnergy oOrb2pVI 1 : ℝ)
  set E3s : ℝ := (oDetEnergy oOrb3sVI 0 : ℝ)
  set E3p : ℝ := (oDetEnergy oOrb3pVI 1 : ℝ)
  set E3d : ℝ := (oDetEnergy oOrb3dVI 2 : ℝ)
  have h2s_lo : (-64.11200 : ℝ) < E2s := rat_lt_realCast (x := (-64.11200 : ℝ)) (by norm_num) h2s_lo_q
  have h2s_hi : E2s < (-64.11199 : ℝ) := realCast_lt_rat h2s_hi_q (x := (-64.11199 : ℝ)) (by norm_num)
  have h2p_lo : (-63.71582 : ℝ) < E2p := rat_lt_realCast (x := (-63.71582 : ℝ)) (by norm_num) h2p_lo_q
  have h2p_hi : E2p < (-63.71581 : ℝ) := realCast_lt_rat h2p_hi_q (x := (-63.71581 : ℝ)) (by norm_num)
  have h3s_lo : (-61.21304 : ℝ) < E3s := rat_lt_realCast (x := (-61.21304 : ℝ)) (by norm_num) h3s_lo_q
  have h3s_hi : E3s < (-61.21303 : ℝ) := realCast_lt_rat h3s_hi_q (x := (-61.21303 : ℝ)) (by norm_num)
  have h3p_lo : (-61.13330 : ℝ) < E3p := rat_lt_realCast (x := (-61.13330 : ℝ)) (by norm_num) h3p_lo_q
  have h3p_hi : E3p < (-61.13329 : ℝ) := realCast_lt_rat h3p_hi_q (x := (-61.13329 : ℝ)) (by norm_num)
  have h3d_lo : (-61.09857 : ℝ) < E3d := rat_lt_realCast (x := (-61.09857 : ℝ)) (by norm_num) h3d_lo_q
  have h3d_hi : E3d < (-61.09856 : ℝ) := realCast_lt_rat h3d_hi_q (x := (-61.09856 : ℝ)) (by norm_num)
  set Ec : ℝ := (oFrozenCoreQ : ℝ)
  have hc : Ec = -59.09765625 := by dsimp only [Ec]; unfold oFrozenCoreQ; norm_num
  have hsq2s_lo : (3.1667 : ℝ) < Real.sqrt (2 * (Ec - E2s)) :=
    Real.lt_sqrt_of_sq_lt (by rw [hc]; linarith only [h2s_hi])
  have hsq2s_hi : Real.sqrt (2 * (Ec - E2s)) < (3.1670 : ℝ) :=
    sqrt_lt_of_lt_sq (by rw [hc]; linarith only [h2s_hi]) (by norm_num) (by rw [hc]; linarith only [h2s_lo])
  have hsq2p_lo : (3.0390 : ℝ) < Real.sqrt (2 * (Ec - E2p)) :=
    Real.lt_sqrt_of_sq_lt (by rw [hc]; linarith only [h2p_hi])
  have hsq2p_hi : Real.sqrt (2 * (Ec - E2p)) < (3.0393 : ℝ) :=
    sqrt_lt_of_lt_sq (by rw [hc]; linarith only [h2p_hi]) (by norm_num) (by rw [hc]; linarith only [h2p_lo])
  have hsq3s_lo : (2.0568 : ℝ) < Real.sqrt (2 * (Ec - E3s)) :=
    Real.lt_sqrt_of_sq_lt (by rw [hc]; linarith only [h3s_hi])
  have hsq3s_hi : Real.sqrt (2 * (Ec - E3s)) < (2.0570 : ℝ) :=
    sqrt_lt_of_lt_sq (by rw [hc]; linarith only [h3s_hi]) (by norm_num) (by rw [hc]; linarith only [h3s_lo])
  have hsq3p_lo : (2.0177 : ℝ) < Real.sqrt (2 * (Ec - E3p)) :=
    Real.lt_sqrt_of_sq_lt (by rw [hc]; linarith only [h3p_hi])
  have hsq3p_hi : Real.sqrt (2 * (Ec - E3p)) < (2.0179 : ℝ) :=
    sqrt_lt_of_lt_sq (by rw [hc]; linarith only [h3p_hi]) (by norm_num) (by rw [hc]; linarith only [h3p_lo])
  have hsq3d_lo : (2.00043 : ℝ) < Real.sqrt (2 * (Ec - E3d)) :=
    Real.lt_sqrt_of_sq_lt (by rw [hc]; linarith only [h3d_hi])
  have hsq3d_hi : Real.sqrt (2 * (Ec - E3d)) < (2.00050 : ℝ) :=
    sqrt_lt_of_lt_sq (by rw [hc]; linarith only [h3d_hi]) (by norm_num) (by rw [hc]; linarith only [h3d_lo])
  have hlam1 := oWavelength_bounds (dE := E2p - E2s)
    (dE_lo := 0.39617) (dE_hi := 0.39619) (lam_lo := 114.99) (lam_hi := 115.03)
    (by norm_num) (by linarith only [h2p_lo, h2s_hi]) (by linarith only [h2p_hi, h2s_lo])
    (by norm_num) (by norm_num) (by norm_num)
  have hlam2 := oWavelength_bounds (dE := E3p - E2s)
    (dE_lo := 2.97869) (dE_hi := 2.97871) (lam_lo := 15.29) (lam_hi := 15.31)
    (by norm_num) (by linarith only [h3p_lo, h2s_hi]) (by linarith only [h3p_hi, h2s_lo])
    (by norm_num) (by norm_num) (by norm_num)
  have hlam3 := oWavelength_bounds (dE := E3s - E2p)
    (dE_lo := 2.50277) (dE_hi := 2.50279) (lam_lo := 18.20) (lam_hi := 18.22)
    (by norm_num) (by linarith only [h3s_lo, h2p_hi]) (by linarith only [h3s_hi, h2p_lo])
    (by norm_num) (by norm_num) (by norm_num)
  have hlam4 := oWavelength_bounds (dE := E3d - E2p)
    (dE_lo := 2.61724) (dE_hi := 2.61726) (lam_lo := 17.40) (lam_hi := 17.42)
    (by norm_num) (by linarith only [h3d_lo, h2p_hi]) (by linarith only [h3d_hi, h2p_lo])
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by linarith only [h2s_hi, h2p_lo], by linarith only [h2p_hi, h3s_lo],
    by linarith only [h3s_hi, h3p_lo], by linarith only [h3p_hi, h3d_lo],
    by rw [hc]; linarith only [h3d_hi],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hlam1.1, hlam1.2, hlam2.1, hlam2.2, hlam3.1, hlam3.2, hlam4.1, hlam4.2⟩
  · have : (6 : ℝ) / Real.sqrt (2 * (Ec - E2s)) < 1.895 := by
      rw [div_lt_iff₀ (lt_trans (by norm_num) hsq2s_lo)]; linarith only [hsq2s_lo]
    linarith only [this]
  · have : (1.894 : ℝ) < 6 / Real.sqrt (2 * (Ec - E2s)) := by
      rw [lt_div_iff₀ (lt_trans (by norm_num) hsq2s_lo)]; linarith only [hsq2s_hi]
    linarith only [this]
  · have : (6 : ℝ) / Real.sqrt (2 * (Ec - E2p)) < 1.975 := by
      rw [div_lt_iff₀ (lt_trans (by norm_num) hsq2p_lo)]; linarith only [hsq2p_lo]
    linarith only [this]
  · have : (1.973 : ℝ) < 6 / Real.sqrt (2 * (Ec - E2p)) := by
      rw [lt_div_iff₀ (lt_trans (by norm_num) hsq2p_lo)]; linarith only [hsq2p_hi]
    linarith only [this]
  · have : (6 : ℝ) / Real.sqrt (2 * (Ec - E3s)) < 2.918 := by
      rw [div_lt_iff₀ (lt_trans (by norm_num) hsq3s_lo)]; linarith only [hsq3s_lo]
    linarith only [this]
  · have : (2.916 : ℝ) < 6 / Real.sqrt (2 * (Ec - E3s)) := by
      rw [lt_div_iff₀ (lt_trans (by norm_num) hsq3s_lo)]; linarith only [hsq3s_hi]
    linarith only [this]
  · have : (6 : ℝ) / Real.sqrt (2 * (Ec - E3p)) < 2.974 := by
      rw [div_lt_iff₀ (lt_trans (by norm_num) hsq3p_lo)]; linarith only [hsq3p_lo]
    linarith only [this]
  · have : (2.973 : ℝ) < 6 / Real.sqrt (2 * (Ec - E3p)) := by
      rw [lt_div_iff₀ (lt_trans (by norm_num) hsq3p_lo)]; linarith only [hsq3p_hi]
    linarith only [this]
  · have : (6 : ℝ) / Real.sqrt (2 * (Ec - E3d)) < 2.9994 := by
      rw [div_lt_iff₀ (lt_trans (by norm_num) hsq3d_lo)]; linarith only [hsq3d_lo]
    linarith only [this]
  · have : (2.9992 : ℝ) < 6 / Real.sqrt (2 * (Ec - E3d)) := by
      rw [lt_div_iff₀ (lt_trans (by norm_num) hsq3d_lo)]; linarith only [hsq3d_hi]
    linarith only [this]

/-- Shared `O V` (`O⁴⁺`) `2p²` CI admixture weight `w₂ = c₂²` (reused in `OxygenResponse`). -/
noncomputable abbrev oVCI_w2p : ℝ :=
  (oVH12Sq : ℝ) / (((oVH22 : ℝ) - oVCI_E) ^ 2 + (oVH12Sq : ℝ))

def oOrb2sV_1P : RadPoly := wilsonOrb2s oCoreExpQ (11 / 4)
def oOrb2pV_1P : RadPoly := [(1, 1, 11 / 4)]

def o2s2pEnergy (bs bp : ℚ) (singlet : Bool) : ℚ :=
  let R2s := wilsonOrb2s oCoreExpQ bs
  let R2p : RadPoly := [(1, 1, bp)]
  let J := radJ R2s R2p
  let K := radK R2s R2p 1
  oFrozenCoreQ + oValEffH R2s 0 + oValEffH R2p 1 + if singlet then J + K else J - K

def oV1PH11 : ℚ := o2s2pEnergy (11 / 4) (11 / 4) true
def oV1PH22 : ℚ :=
  let Rp : RadPoly := [(1, 1, 11 / 4)]
  let Rd : RadPoly := [(1, 2, 16 / 5)]
  let f0 := radJ Rp Rd
  let f2 := slaterRk (radMul Rp Rp) (radMul Rd Rd) 2 / (radNormSq Rp * radNormSq Rd)
  let g1 := radGk Rp Rd 1
  let g3 := radGk Rp Rd 3
  oFrozenCoreQ + oValEffH Rp 1 + oValEffH Rd 2 +
    f0 + (1 / 5 : ℚ) * f2 + (1 / 15 : ℚ) * g1 + (9 / 35 : ℚ) * g3
def oV1PH12Sq : ℚ :=
  let Rs := oOrb2sV_1P
  let Rp := oOrb2pV_1P
  let Rd : RadPoly := [(1, 2, 16 / 5)]
  let r1 := slaterRk (radMul Rs Rp) (radMul Rp Rd) 1
  let r2 := slaterRk (radMul Rs Rd) (radMul Rp Rp) 2
  let normProd := radNormSq Rs * radNormSq Rp * radNormSq Rp * radNormSq Rd
  2 * ((1 / 3 : ℚ) * r1 + (1 / 5 : ℚ) * r2) ^ 2 / normProd

/-- Exact rational `O V` (`O⁴⁺`) `2¹P` `{2s2p, 2p3d}` CI matrix elements, dipole overlap products,
and `2s`/`2p` second radial moments. -/
theorem oxygen_v_excited_ci_exact :
    (-67.48471 : ℚ) < oV1PH11 ∧ oV1PH11 < -67.48469 ∧
    (-63.83254 : ℚ) < oV1PH22 ∧ oV1PH22 < -63.83252 ∧
    (0.16257 : ℚ) < oV1PH12Sq ∧ oV1PH12Sq < 0.16259 ∧
    (0.85935 : ℚ) < radOvDipSq oOrb2sV oOrb2sV_1P oOrb2pV_1P ∧
      radOvDipSq oOrb2sV oOrb2sV_1P oOrb2pV_1P < 0.85936 ∧
    (0.78587 : ℚ) < radOvDipSq oOrb2pV oOrb2pV_1P oOrb2sV_1P ∧
      radOvDipSq oOrb2pV oOrb2pV_1P oOrb2sV_1P < 0.78588 ∧
    (0.968 : ℚ) < radMoment oOrb2sV 1 ∧ radMoment oOrb2sV 1 < 0.969 ∧
    (1.1160 : ℚ) < radMoment oOrb2sV 2 ∧ radMoment oOrb2sV 2 < 1.1161 ∧
    (0.8917 : ℚ) < radMoment oOrb2pV 2 ∧ radMoment oOrb2pV 2 < 0.8919 := by
  decide +kernel

/-- Shared `O V` `2¹S₀ → 2¹P₁` CI dipole amplitude and NIST-ΔE oscillator strength. -/
noncomputable abbrev oV_D_ci : ℝ :=
  Real.sqrt (1 - oVCI_w2p) * Real.sqrt (radOvDipSq oOrb2sV oOrb2sV_1P oOrb2pV_1P : ℝ) -
    Real.sqrt (oVCI_w2p / 3) * Real.sqrt (radOvDipSq oOrb2pV oOrb2pV_1P oOrb2sV_1P : ℝ)

noncomputable abbrev oV_dE_nist : ℝ := 19.688 / oHa16
noncomputable abbrev oV_f_ci_nist : ℝ := (4 / 3 : ℝ) * oV_dE_nist * oV_D_ci ^ 2

/-- `O V` (`O⁴⁺`) `{2s2p, 2p3d}` `2¹P₁` CI (`20.129 eV`, `61.59 nm`) and destructive dipole
interference (`D_unc = 0.9270 a₀ → D_CI = 0.7549 a₀`, `-33.7%` squared amplitude,
`f_unc = 0.787` at single-determinant `ΔE = H₁₁(¹P) - H₁₁(¹S)` dropping to
`f_CI = 0.562` at CI `ΔE` and `0.550` at NIST `ΔE`, `τ = 0.324 ns`). -/
theorem oxygen_v_excited_ci_and_dipole_interference :
    let E1P_ci : ℝ := ((oV1PH11 : ℝ) + (oV1PH22 : ℝ) -
      Real.sqrt (((oV1PH11 : ℝ) - (oV1PH22 : ℝ)) ^ 2 + 4 * (oV1PH12Sq : ℝ))) / 2
    let dE_ci : ℝ := E1P_ci - oVCI_E
    let dE_det : ℝ := (oV1PH11 : ℝ) - (oVH11 : ℝ)
    let D_unc : ℝ := Real.sqrt (radOvDipSq oOrb2sV oOrb2sV_1P oOrb2pV_1P : ℝ)
    let f_unc : ℝ := (4 / 3 : ℝ) * dE_det * D_unc ^ 2
    let f_ci_ci : ℝ := (4 / 3 : ℝ) * dE_ci * oV_D_ci ^ 2
    let A_nist : ℝ := oRadRatePref * oV_dE_nist ^ 2 * oV_f_ci_nist
    (-67.52875 : ℝ) < E1P_ci ∧ E1P_ci < -67.52862 ∧
      20.12 < dE_ci * oHa16 ∧ dE_ci * oHa16 < 20.14 ∧
      61.55 < oHcNm / (dE_ci * oHa16) ∧ oHcNm / (dE_ci * oHa16) < 61.63 ∧
      0.926 < D_unc ∧ D_unc < 0.928 ∧
      0.754 < oV_D_ci ∧ oV_D_ci < 0.756 ∧
      0.662 < (oV_D_ci / D_unc) ^ 2 ∧ (oV_D_ci / D_unc) ^ 2 < 0.665 ∧
      0.786 < f_unc ∧ f_unc < 0.788 ∧
      0.560 < f_ci_ci ∧ f_ci_ci < 0.564 ∧
      0.548 < oV_f_ci_nist ∧ oV_f_ci_nist < 0.552 ∧
      3.22e-10 < 1 / A_nist ∧ 1 / A_nist < 3.27e-10 := by
  dsimp only
  obtain ⟨_, h11_lo_q, h11_hi_q, _⟩ := oxygen_v_slater_exact
  obtain ⟨hE_lo, hE_hi, _⟩ := oxygen_v_ci_and_ionization
  obtain ⟨hw_lo, hw_hi⟩ := oxygen_v_ci_weight
  obtain ⟨hP11_lo_q, hP11_hi_q, hP22_lo_q, hP22_hi_q, hP12_lo_q, hP12_hi_q,
      hd1_lo_q, hd1_hi_q, hd2_lo_q, hd2_hi_q, _⟩ := oxygen_v_excited_ci_exact
  have h11_lo := rat_lt_realCast (x := (-68.17131 : ℝ)) (by norm_num) h11_lo_q
  have h11_hi := realCast_lt_rat h11_hi_q (x := (-68.17130 : ℝ)) (by norm_num)
  have hP11_lo := rat_lt_realCast (x := (-67.48471 : ℝ)) (by norm_num) hP11_lo_q
  have hP11_hi := realCast_lt_rat hP11_hi_q (x := (-67.48469 : ℝ)) (by norm_num)
  have hP22_lo := rat_lt_realCast (x := (-63.83254 : ℝ)) (by norm_num) hP22_lo_q
  have hP22_hi := realCast_lt_rat hP22_hi_q (x := (-63.83252 : ℝ)) (by norm_num)
  have hP12_lo := rat_lt_realCast (x := (0.16257 : ℝ)) (by norm_num) hP12_lo_q
  have hP12_hi := realCast_lt_rat hP12_hi_q (x := (0.16259 : ℝ)) (by norm_num)
  have hd1_lo := rat_lt_realCast (x := (0.85935 : ℝ)) (by norm_num) hd1_lo_q
  have hd1_hi := realCast_lt_rat hd1_hi_q (x := (0.85936 : ℝ)) (by norm_num)
  have hd2_lo := rat_lt_realCast (x := (0.78587 : ℝ)) (by norm_num) hd2_lo_q
  have hd2_hi := realCast_lt_rat hd2_hi_q (x := (0.78588 : ℝ)) (by norm_num)
  set disc := ((oV1PH11 : ℝ) - (oV1PH22 : ℝ)) ^ 2 + 4 * (oV1PH12Sq : ℝ)
  have hdiff_lo : (-3.65219 : ℝ) < (oV1PH11 : ℝ) - (oV1PH22 : ℝ) := by linarith only [hP11_lo, hP22_hi]
  have hdiff_hi : (oV1PH11 : ℝ) - (oV1PH22 : ℝ) < -3.65215 := by linarith only [hP11_hi, hP22_lo]
  have hsq_lo : (3.74011 : ℝ) < Real.sqrt disc :=
    Real.lt_sqrt_of_sq_lt (by dsimp only [disc]; nlinarith only [hdiff_lo, hdiff_hi, hP12_lo])
  have hsq_hi : Real.sqrt disc < (3.74019 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by dsimp only [disc]; nlinarith only [hdiff_lo, hdiff_hi, hP12_hi])
  set E1P := ((oV1PH11 : ℝ) + (oV1PH22 : ℝ) - Real.sqrt disc) / 2
  have hE1P_lo : (-67.52875 : ℝ) < E1P := by dsimp only [E1P]; linarith only [hP11_lo, hP22_lo, hsq_hi]
  have hE1P_hi : E1P < (-67.52862 : ℝ) := by dsimp only [E1P]; linarith only [hP11_hi, hP22_hi, hsq_lo]
  obtain ⟨hHa_lo, hHa_hi⟩ := oHa16_bounds
  have hdE_ci_lo : (0.73968 : ℝ) < E1P - oVCI_E := by linarith only [hE1P_lo, hE_hi]
  have hdE_ci_hi : E1P - oVCI_E < (0.73985 : ℝ) := by linarith only [hE1P_hi, hE_lo]
  have hlam := oWavelength_bounds (dE := E1P - oVCI_E)
    (dE_lo := 0.73968) (dE_hi := 0.73985) (lam_lo := 61.55) (lam_hi := 61.63)
    (by norm_num) hdE_ci_lo hdE_ci_hi (by norm_num) (by norm_num) (by norm_num)
  -- Dipole amplitudes:
  have hDu_lo : (0.92701 : ℝ) < Real.sqrt (radOvDipSq oOrb2sV oOrb2sV_1P oOrb2pV_1P : ℝ) :=
    Real.lt_sqrt_of_sq_lt (by linarith only [hd1_lo])
  have hDu_hi : Real.sqrt (radOvDipSq oOrb2sV oOrb2sV_1P oOrb2pV_1P : ℝ) < (0.92702 : ℝ) :=
    sqrt_lt_of_lt_sq (by linarith only [hd1_lo]) (by norm_num) (by linarith only [hd1_hi])
  have hD2_lo : (0.88649 : ℝ) < Real.sqrt (radOvDipSq oOrb2pV oOrb2pV_1P oOrb2sV_1P : ℝ) :=
    Real.lt_sqrt_of_sq_lt (by linarith only [hd2_lo])
  have hD2_hi : Real.sqrt (radOvDipSq oOrb2pV oOrb2pV_1P oOrb2sV_1P : ℝ) < (0.88650 : ℝ) :=
    sqrt_lt_of_lt_sq (by linarith only [hd2_lo]) (by norm_num) (by linarith only [hd2_hi])
  have hc1_lo : (0.9629 : ℝ) < Real.sqrt (1 - oVCI_w2p) :=
    Real.lt_sqrt_of_sq_lt (by linarith only [hw_hi])
  have hc1_hi : Real.sqrt (1 - oVCI_w2p) < (0.9631 : ℝ) :=
    sqrt_lt_of_lt_sq (by linarith only [hw_hi]) (by norm_num) (by linarith only [hw_lo])
  have hc2_lo : (0.1554 : ℝ) < Real.sqrt (oVCI_w2p / 3) :=
    Real.lt_sqrt_of_sq_lt (by linarith only [hw_lo])
  have hc2_hi : Real.sqrt (oVCI_w2p / 3) < (0.1557 : ℝ) :=
    sqrt_lt_of_lt_sq (by linarith only [hw_lo]) (by norm_num) (by linarith only [hw_hi])
  have hDci_lo : (0.7545 : ℝ) < oV_D_ci := by
    unfold oV_D_ci; nlinarith only [hc1_lo, hDu_lo, hc2_lo, hc2_hi, hD2_lo, hD2_hi]
  have hDci_hi : oV_D_ci < (0.7553 : ℝ) := by
    unfold oV_D_ci; nlinarith only [hc1_lo, hc1_hi, hDu_lo, hDu_hi, hc2_lo, hD2_lo]
  have hDci_sq_lo : (0.5692 : ℝ) < oV_D_ci ^ 2 := by nlinarith only [hDci_lo]
  have hDci_sq_hi : oV_D_ci ^ 2 < (0.5705 : ℝ) := by nlinarith only [hDci_lo, hDci_hi]
  have hDu_sq : Real.sqrt (radOvDipSq oOrb2sV oOrb2sV_1P oOrb2pV_1P : ℝ) ^ 2 =
      (radOvDipSq oOrb2sV oOrb2sV_1P oOrb2pV_1P : ℝ) := Real.sq_sqrt (by linarith only [hd1_lo])
  have hdE_det_lo : (0.68659 : ℝ) < (oV1PH11 : ℝ) - (oVH11 : ℝ) := by linarith only [hP11_lo, h11_hi]
  have hdE_det_hi : (oV1PH11 : ℝ) - (oVH11 : ℝ) < (0.68662 : ℝ) := by linarith only [hP11_hi, h11_lo]
  have hdEn_lo : (0.72354 : ℝ) < oV_dE_nist := by
    unfold oV_dE_nist; rw [lt_div_iff₀ (lt_trans (by norm_num) hHa_lo)]; nlinarith only [hHa_hi]
  have hdEn_hi : oV_dE_nist < (0.72355 : ℝ) := by
    unfold oV_dE_nist; rw [div_lt_iff₀ (lt_trans (by norm_num) hHa_lo)]; nlinarith only [hHa_lo]
  have hf_nist_lo : (0.5491 : ℝ) < oV_f_ci_nist := by
    unfold oV_f_ci_nist; nlinarith only [hdEn_lo, hDci_sq_lo]
  have hf_nist_hi : oV_f_ci_nist < (0.5505 : ℝ) := by
    unfold oV_f_ci_nist; nlinarith only [hdEn_hi, hDci_sq_hi]
  have hP_lo : (10700000000 : ℝ) < oRadRatePref := by norm_num
  have hP_hi : oRadRatePref < (10720000000 : ℝ) := by norm_num
  have hEn2_lo : (0.5235 : ℝ) < oV_dE_nist ^ 2 := by nlinarith only [hdEn_lo]
  have hEn2_hi : oV_dE_nist ^ 2 < (0.5236 : ℝ) := by nlinarith only [hdEn_lo, hdEn_hi]
  set A := oRadRatePref * oV_dE_nist ^ 2 * oV_f_ci_nist
  have hA_lo : (3.070e9 : ℝ) < A := by
    have h1 : (0.2874 : ℝ) < oV_dE_nist ^ 2 * oV_f_ci_nist := by nlinarith only [hEn2_lo, hf_nist_lo]
    have h2 : (10700000000 : ℝ) * 0.2874 < oRadRatePref * (oV_dE_nist ^ 2 * oV_f_ci_nist) := by
      nlinarith only [hP_lo, h1]
    have hassoc : oRadRatePref * oV_dE_nist ^ 2 * oV_f_ci_nist =
        oRadRatePref * (oV_dE_nist ^ 2 * oV_f_ci_nist) := by ring
    unfold A; rw [hassoc]; linarith
  have hA_hi : A < (3.095e9 : ℝ) := by
    have h1 : oV_dE_nist ^ 2 * oV_f_ci_nist < (0.2883 : ℝ) := by
      nlinarith only [hEn2_lo, hEn2_hi, hf_nist_lo, hf_nist_hi]
    have h2 : oRadRatePref * (oV_dE_nist ^ 2 * oV_f_ci_nist) < (10720000000 : ℝ) * 0.2883 := by
      nlinarith only [hP_lo, hP_hi, h1, hEn2_lo, hf_nist_lo]
    have hassoc : oRadRatePref * oV_dE_nist ^ 2 * oV_f_ci_nist =
        oRadRatePref * (oV_dE_nist ^ 2 * oV_f_ci_nist) := by ring
    unfold A; rw [hassoc]; linarith
  have hA_pos : (0 : ℝ) < A := lt_trans (by norm_num) hA_lo
  have hDu_pos : (0 : ℝ) < Real.sqrt (radOvDipSq oOrb2sV oOrb2sV_1P oOrb2pV_1P : ℝ) :=
    lt_trans (by norm_num) hDu_lo
  refine ⟨hE1P_lo, hE1P_hi,
    by nlinarith only [hdE_ci_lo, hHa_lo], by nlinarith only [hdE_ci_hi, hHa_hi],
    hlam.1, hlam.2,
    by linarith only [hDu_lo], by linarith only [hDu_hi],
    by linarith only [hDci_lo], by linarith only [hDci_hi],
    ?_, ?_,
    by rw [hDu_sq]; nlinarith only [hdE_det_lo, hd1_lo],
    by rw [hDu_sq]; nlinarith only [hdE_det_lo, hdE_det_hi, hd1_lo, hd1_hi],
    by nlinarith only [hdE_ci_lo, hDci_sq_lo],
    by nlinarith only [hdE_ci_lo, hdE_ci_hi, hDci_sq_lo, hDci_sq_hi],
    by linarith only [hf_nist_lo], by linarith only [hf_nist_hi],
    ?_, ?_⟩
  · rw [div_pow, hDu_sq, lt_div_iff₀ (by linarith only [hd1_lo])]; nlinarith only [hDci_sq_lo, hd1_hi]
  · rw [div_pow, hDu_sq, div_lt_iff₀ (by linarith only [hd1_lo])]; nlinarith only [hDci_sq_hi, hd1_lo]
  · rw [lt_div_iff₀ hA_pos]; nlinarith only [hA_hi]
  · rw [div_lt_iff₀ hA_pos]; nlinarith only [hA_lo]

/-! ### 7. `O IV`, `O III`, and `O II` static CI and `2s 2p^k` excited spectra -/

def oIVH22 : ℚ := oFrozenCoreQ + 3 * oValEffH oOrb2pIV 1 + 3 * radJ oOrb2pIV oOrb2pIV
def oIVH12Sq : ℚ := (2 / 9 : ℚ) * (radGk oOrb2sIV oOrb2pIV 1) ^ 2

def oIV_2s2p2_2D : ℚ :=
  let Rs := wilsonOrb2s oCoreExpQ (129 / 50)
  let Rp : RadPoly := [(1, 1, 11 / 4)]
  oFrozenCoreQ + oValEffH Rs 0 + 2 * oValEffH Rp 1 + 2 * radJ Rs Rp + radJ Rp Rp +
    (1 / 25 : ℚ) * radFk Rp 2 - (1 / 3 : ℚ) * radGk Rs Rp 1

def oIII_2p4_3P : ℚ :=
  oFrozenCoreQ + 4 * oValEffH oOrb2pIII 1 + 6 * radJ oOrb2pIII oOrb2pIII -
    (3 / 5 : ℚ) * radFk oOrb2pIII 2
def oIII_H12Sq_3P : ℚ := (1 / 9 : ℚ) * (radGk oOrb2sIII oOrb2pIII 1) ^ 2
def oIII_2p4_1S_DZ : ℚ :=
  oFrozenCoreQ + 4 * oValEffH oOrb2pIII_DZ 1 + 6 * radJ oOrb2pIII_DZ oOrb2pIII_DZ
def oIII_H12Sq_1S_DZ : ℚ := (4 / 9 : ℚ) * (radGk oOrb2sIII oOrb2pIII_DZ 1) ^ 2
def oIII_2s2p3_3D : ℚ :=
  let Rs := wilsonOrb2s oCoreExpQ (123 / 50)
  let Rp : RadPoly := [(1, 1, 13 / 5)]
  oFrozenCoreQ + oValEffH Rs 0 + 3 * oValEffH Rp 1 + 3 * radJ Rs Rp + 3 * radJ Rp Rp -
    (6 / 25 : ℚ) * radFk Rp 2 - (2 / 3 : ℚ) * radGk Rs Rp 1

def oII_2p5_DZ : ℚ :=
  oFrozenCoreQ + 5 * oValEffH oOrb2pII_DZ 1 + 10 * radJ oOrb2pII_DZ oOrb2pII_DZ -
    (4 / 5 : ℚ) * radFk oOrb2pII_DZ 2
def oII_H12Sq_2P_DZ : ℚ := (2 / 9 : ℚ) * (radGk oOrb2sII oOrb2pII_DZ 1) ^ 2
def oII_2s2p4_4P : ℚ :=
  let Rs := wilsonOrb2s oCoreExpQ (59 / 25)
  let Rp : RadPoly := [(1, 1, 12 / 5)]
  oFrozenCoreQ + oValEffH Rs 0 + 4 * oValEffH Rp 1 + 4 * radJ Rs Rp + 6 * radJ Rp Rp -
    (3 / 5 : ℚ) * radFk Rp 2 - radGk Rs Rp 1

/-- Exact rational CI matrix elements and `2s2p^k` excited energies of `O IV`, `O III`, and `O II`. -/
theorem oxygen_iv_iii_ii_ci_and_excited_exact :
    (0.07561 : ℚ) < oIVH12Sq ∧ oIVH12Sq < 0.07562 ∧
    (-69.74424 : ℚ) < oIVH22 ∧ oIVH22 < -69.74422 ∧
    (-70.4696 : ℚ) < oIV_2s2p2_2D ∧ oIV_2s2p2_2D < -70.4695 ∧
    (0.03526 : ℚ) < oIII_H12Sq_3P ∧ oIII_H12Sq_3P < 0.03527 ∧
    (-71.64833 : ℚ) < oIII_2p4_3P ∧ oIII_2p4_3P < -71.64832 ∧
    (-72.9461 : ℚ) < oIIITerm oOrb2sIII oOrb2pIII_DZ (1 / 25) ∧
      oIIITerm oOrb2sIII oOrb2pIII_DZ (1 / 25) < -72.9460 ∧
    (-72.7898 : ℚ) < oIIITerm oOrb2sIII oOrb2pIII_DZ (2 / 5) ∧
      oIIITerm oOrb2sIII oOrb2pIII_DZ (2 / 5) < -72.7897 ∧
    (-71.4952 : ℚ) < oIII_2p4_1S_DZ ∧ oIII_2p4_1S_DZ < -71.4951 ∧
    (0.13161 : ℚ) < oIII_H12Sq_1S_DZ ∧ oIII_H12Sq_1S_DZ < 0.13162 ∧
    (-72.4519 : ℚ) < oIII_2s2p3_3D ∧ oIII_2s2p3_3D < -72.4518 ∧
    (-74.1886 : ℚ) < oIITerm oOrb2sII oOrb2pII_DZ (-6 / 25) ∧
      oIITerm oOrb2sII oOrb2pII_DZ (-6 / 25) < -74.1885 ∧
    (-74.0944 : ℚ) < oIITerm oOrb2sII oOrb2pII_DZ 0 ∧
      oIITerm oOrb2sII oOrb2pII_DZ 0 < -74.0943 ∧
    (-72.7763 : ℚ) < oII_2p5_DZ ∧ oII_2p5_DZ < -72.7762 ∧
    (0.05885 : ℚ) < oII_H12Sq_2P_DZ ∧ oII_H12Sq_2P_DZ < 0.05886 ∧
    (-73.6320 : ℚ) < oII_2s2p4_4P ∧ oII_2s2p4_4P < -73.6319 := by
  decide +kernel

/-- Verified static-correlation CI weights and excited transitions of `O IV`, `O III`, and `O II`:
- `O IV`: `{2s² 2p, 2p³}` CI `c₂² = 4.10%`, `ΔE = 1.547 eV`; `2s2p² ²D` at `14.92 eV` (`83.1 nm`).
- `O III`: `{2s² 2p², 2p⁴}` CI `c₂² = 1.80%`, `ΔE = 0.693 eV` on `³P`; `¹D` at `2.837 eV`;
  `¹S` compressed from `7.09 eV` to `4.51 eV`; `2s2p³ ³D°` at `15.14 eV` (`81.9 nm`).
- `O II`: `²D°` at `3.847 eV`; `0:0:1` `{2s² 2p³, 2p⁵}` CI lowers `²P°` from `6.412 eV` to
  `5.236 eV` (`3.08%` weight); `2s2p⁴ ⁴P` at `16.31 eV` (`76.0 nm`). -/
theorem oxygen_iv_iii_ii_ci_and_excited_brackets :
    let E4_11 : ℝ := (oIVGround oOrb2sIV oOrb2pIV : ℝ)
    let E4_ci : ℝ := (E4_11 + (oIVH22 : ℝ) -
      Real.sqrt ((E4_11 - (oIVH22 : ℝ)) ^ 2 + 4 * (oIVH12Sq : ℝ))) / 2
    let w4 : ℝ := (oIVH12Sq : ℝ) / (((oIVH22 : ℝ) - E4_ci) ^ 2 + (oIVH12Sq : ℝ))
    let E3_11 : ℝ := (oIIITerm oOrb2sIII oOrb2pIII (-1 / 5) : ℝ)
    let E3_ci : ℝ := (E3_11 + (oIII_2p4_3P : ℝ) -
      Real.sqrt ((E3_11 - (oIII_2p4_3P : ℝ)) ^ 2 + 4 * (oIII_H12Sq_3P : ℝ))) / 2
    let w3 : ℝ := (oIII_H12Sq_3P : ℝ) / (((oIII_2p4_3P : ℝ) - E3_ci) ^ 2 + (oIII_H12Sq_3P : ℝ))
    let E3_1S_11 : ℝ := (oIIITerm oOrb2sIII oOrb2pIII_DZ (2 / 5) : ℝ)
    let E3_1S_ci : ℝ := (E3_1S_11 + (oIII_2p4_1S_DZ : ℝ) -
      Real.sqrt ((E3_1S_11 - (oIII_2p4_1S_DZ : ℝ)) ^ 2 + 4 * (oIII_H12Sq_1S_DZ : ℝ))) / 2
    let E2_2P_11 : ℝ := (oIITerm oOrb2sII oOrb2pII_DZ 0 : ℝ)
    let E2_2P_ci : ℝ := (E2_2P_11 + (oII_2p5_DZ : ℝ) -
      Real.sqrt ((E2_2P_11 - (oII_2p5_DZ : ℝ)) ^ 2 + 4 * (oII_H12Sq_2P_DZ : ℝ))) / 2
    let w2_OII : ℝ := (oII_H12Sq_2P_DZ : ℝ) / (((oII_2p5_DZ : ℝ) - E2_2P_ci) ^ 2 + (oII_H12Sq_2P_DZ : ℝ))
    0.0408 < w4 ∧ w4 < 0.0412 ∧
      1.54 < (E4_11 - E4_ci) * oHa16 ∧ (E4_11 - E4_ci) * oHa16 < 1.55 ∧
      14.90 < ((oIV_2s2p2_2D : ℝ) - E4_11) * oHa16 ∧ ((oIV_2s2p2_2D : ℝ) - E4_11) * oHa16 < 14.93 ∧
      0.0179 < w3 ∧ w3 < 0.0182 ∧
      0.69 < (E3_11 - E3_ci) * oHa16 ∧ (E3_11 - E3_ci) * oHa16 < 0.70 ∧
      2.83 < ((oIIITerm oOrb2sIII oOrb2pIII_DZ (1 / 25) : ℝ) -
        (oIIITerm oOrb2sIII oOrb2pIII_DZ (-1 / 5) : ℝ)) * oHa16 ∧
      ((oIIITerm oOrb2sIII oOrb2pIII_DZ (1 / 25) : ℝ) -
        (oIIITerm oOrb2sIII oOrb2pIII_DZ (-1 / 5) : ℝ)) * oHa16 < 2.84 ∧
      4.50 < (E3_1S_ci - (oIIITerm oOrb2sIII oOrb2pIII_DZ (-1 / 5) : ℝ)) * oHa16 ∧
      (E3_1S_ci - (oIIITerm oOrb2sIII oOrb2pIII_DZ (-1 / 5) : ℝ)) * oHa16 < 4.53 ∧
      15.13 < ((oIII_2s2p3_3D : ℝ) - E3_11) * oHa16 ∧ ((oIII_2s2p3_3D : ℝ) - E3_11) * oHa16 < 15.15 ∧
      3.84 < ((oIITerm oOrb2sII oOrb2pII_DZ (-6 / 25) : ℝ) -
        (oIITerm oOrb2sII oOrb2pII_DZ (-3 / 5) : ℝ)) * oHa16 ∧
      ((oIITerm oOrb2sII oOrb2pII_DZ (-6 / 25) : ℝ) -
        (oIITerm oOrb2sII oOrb2pII_DZ (-3 / 5) : ℝ)) * oHa16 < 3.85 ∧
      0.0306 < w2_OII ∧ w2_OII < 0.0310 ∧
      5.22 < (E2_2P_ci - (oIITerm oOrb2sII oOrb2pII_DZ (-3 / 5) : ℝ)) * oHa16 ∧
      (E2_2P_ci - (oIITerm oOrb2sII oOrb2pII_DZ (-3 / 5) : ℝ)) * oHa16 < 5.25 ∧
      16.29 < ((oII_2s2p4_4P : ℝ) - (oIITerm oOrb2sII oOrb2pII (-3 / 5) : ℝ)) * oHa16 ∧
      ((oII_2s2p4_4P : ℝ) - (oIITerm oOrb2sII oOrb2pII (-3 / 5) : ℝ)) * oHa16 < 16.32 := by
  dsimp only
  obtain ⟨_, _, _, _, h4_lo_q, h4_hi_q, _, _, h3_lo_q, h3_hi_q, h3d_lo_q, h3d_hi_q,
      h2_lo_q, h2_hi_q, h2d_lo_q, h2d_hi_q⟩ := oxygen_vi_resonance_and_cation_grounds
  obtain ⟨h4c_lo_q, h4c_hi_q, h42_lo_q, h42_hi_q, h4e_lo_q, h4e_hi_q,
      h3c_lo_q, h3c_hi_q, h32_lo_q, h32_hi_q, h31d_lo_q, h31d_hi_q,
      h31s_lo_q, h31s_hi_q, h31s2_lo_q, h31s2_hi_q, h31sc_lo_q, h31sc_hi_q, h3e_lo_q, h3e_hi_q,
      h22d_lo_q, h22d_hi_q, h22p_lo_q, h22p_hi_q, h22p2_lo_q, h22p2_hi_q,
      h22pc_lo_q, h22pc_hi_q, h2e_lo_q, h2e_hi_q⟩ := oxygen_iv_iii_ii_ci_and_excited_exact
  have h4_lo := rat_lt_realCast (x := (-71.01768 : ℝ)) (by norm_num) h4_lo_q
  have h4_hi := realCast_lt_rat h4_hi_q (x := (-71.01767 : ℝ)) (by norm_num)
  have h4c_lo := rat_lt_realCast (x := (0.07561 : ℝ)) (by norm_num) h4c_lo_q
  have h4c_hi := realCast_lt_rat h4c_hi_q (x := (0.07562 : ℝ)) (by norm_num)
  have h42_lo := rat_lt_realCast (x := (-69.74424 : ℝ)) (by norm_num) h42_lo_q
  have h42_hi := realCast_lt_rat h42_hi_q (x := (-69.74422 : ℝ)) (by norm_num)
  have h4e_lo := rat_lt_realCast (x := (-70.4696 : ℝ)) (by norm_num) h4e_lo_q
  have h4e_hi := realCast_lt_rat h4e_hi_q (x := (-70.4695 : ℝ)) (by norm_num)
  have h3_lo := rat_lt_realCast (x := (-73.00817 : ℝ)) (by norm_num) h3_lo_q
  have h3_hi := realCast_lt_rat h3_hi_q (x := (-73.00816 : ℝ)) (by norm_num)
  have h3d_lo := rat_lt_realCast (x := (-73.05034 : ℝ)) (by norm_num) h3d_lo_q
  have h3d_hi := realCast_lt_rat h3d_hi_q (x := (-73.05033 : ℝ)) (by norm_num)
  have h3c_lo := rat_lt_realCast (x := (0.03526 : ℝ)) (by norm_num) h3c_lo_q
  have h3c_hi := realCast_lt_rat h3c_hi_q (x := (0.03527 : ℝ)) (by norm_num)
  have h32_lo := rat_lt_realCast (x := (-71.64833 : ℝ)) (by norm_num) h32_lo_q
  have h32_hi := realCast_lt_rat h32_hi_q (x := (-71.64832 : ℝ)) (by norm_num)
  have h31d_lo := rat_lt_realCast (x := (-72.9461 : ℝ)) (by norm_num) h31d_lo_q
  have h31d_hi := realCast_lt_rat h31d_hi_q (x := (-72.9460 : ℝ)) (by norm_num)
  have h31s_lo := rat_lt_realCast (x := (-72.7898 : ℝ)) (by norm_num) h31s_lo_q
  have h31s_hi := realCast_lt_rat h31s_hi_q (x := (-72.7897 : ℝ)) (by norm_num)
  have h31s2_lo := rat_lt_realCast (x := (-71.4952 : ℝ)) (by norm_num) h31s2_lo_q
  have h31s2_hi := realCast_lt_rat h31s2_hi_q (x := (-71.4951 : ℝ)) (by norm_num)
  have h31sc_lo := rat_lt_realCast (x := (0.13161 : ℝ)) (by norm_num) h31sc_lo_q
  have h31sc_hi := realCast_lt_rat h31sc_hi_q (x := (0.13162 : ℝ)) (by norm_num)
  have h3e_lo := rat_lt_realCast (x := (-72.4519 : ℝ)) (by norm_num) h3e_lo_q
  have h3e_hi := realCast_lt_rat h3e_hi_q (x := (-72.4518 : ℝ)) (by norm_num)
  have h2_lo := rat_lt_realCast (x := (-74.23128 : ℝ)) (by norm_num) h2_lo_q
  have h2_hi := realCast_lt_rat h2_hi_q (x := (-74.23127 : ℝ)) (by norm_num)
  have h2d_lo := rat_lt_realCast (x := (-74.32996 : ℝ)) (by norm_num) h2d_lo_q
  have h2d_hi := realCast_lt_rat h2d_hi_q (x := (-74.32995 : ℝ)) (by norm_num)
  have h22d_lo := rat_lt_realCast (x := (-74.1886 : ℝ)) (by norm_num) h22d_lo_q
  have h22d_hi := realCast_lt_rat h22d_hi_q (x := (-74.1885 : ℝ)) (by norm_num)
  have h22p_lo := rat_lt_realCast (x := (-74.0944 : ℝ)) (by norm_num) h22p_lo_q
  have h22p_hi := realCast_lt_rat h22p_hi_q (x := (-74.0943 : ℝ)) (by norm_num)
  have h22p2_lo := rat_lt_realCast (x := (-72.7763 : ℝ)) (by norm_num) h22p2_lo_q
  have h22p2_hi := realCast_lt_rat h22p2_hi_q (x := (-72.7762 : ℝ)) (by norm_num)
  have h22pc_lo := rat_lt_realCast (x := (0.05885 : ℝ)) (by norm_num) h22pc_lo_q
  have h22pc_hi := realCast_lt_rat h22pc_hi_q (x := (0.05886 : ℝ)) (by norm_num)
  have h2e_lo := rat_lt_realCast (x := (-73.6320 : ℝ)) (by norm_num) h2e_lo_q
  have h2e_hi := realCast_lt_rat h2e_hi_q (x := (-73.6319 : ℝ)) (by norm_num)
  obtain ⟨hHa_lo, hHa_hi⟩ := oHa16_bounds
  -- O IV CI:
  set d4 := ((oIVGround oOrb2sIV oOrb2pIV : ℝ) - (oIVH22 : ℝ)) ^ 2 + 4 * (oIVH12Sq : ℝ)
  have hd4_lo : (-1.27347 : ℝ) < (oIVGround oOrb2sIV oOrb2pIV : ℝ) - (oIVH22 : ℝ) := by linarith only [h4_lo, h42_hi]
  have hd4_hi : (oIVGround oOrb2sIV oOrb2pIV : ℝ) - (oIVH22 : ℝ) < (-1.27342 : ℝ) := by linarith only [h4_hi, h42_lo]
  have hs4_lo : (1.38707 : ℝ) < Real.sqrt d4 :=
    Real.lt_sqrt_of_sq_lt (by dsimp only [d4]; nlinarith only [hd4_lo, hd4_hi, h4c_lo])
  have hs4_hi : Real.sqrt d4 < (1.38720 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by dsimp only [d4]; nlinarith only [hd4_lo, hd4_hi, h4c_hi])
  set E4c := ((oIVGround oOrb2sIV oOrb2pIV : ℝ) + (oIVH22 : ℝ) - Real.sqrt d4) / 2
  have hE4c_lo : (-71.07457 : ℝ) < E4c := by dsimp only [E4c]; linarith only [h4_lo, h42_lo, hs4_hi]
  have hE4c_hi : E4c < (-71.07447 : ℝ) := by dsimp only [E4c]; linarith only [h4_hi, h42_hi, hs4_lo]
  have hg4_lo : (1.3302 : ℝ) < (oIVH22 : ℝ) - E4c := by linarith only [h42_lo, hE4c_hi]
  have hg4_hi : (oIVH22 : ℝ) - E4c < (1.3304 : ℝ) := by linarith only [h42_hi, hE4c_lo]
  -- O III 3P CI:
  set d3 := ((oIIITerm oOrb2sIII oOrb2pIII (-1 / 5) : ℝ) - (oIII_2p4_3P : ℝ)) ^ 2 + 4 * (oIII_H12Sq_3P : ℝ)
  have hd3_lo : (-1.35986 : ℝ) < (oIIITerm oOrb2sIII oOrb2pIII (-1 / 5) : ℝ) - (oIII_2p4_3P : ℝ) := by linarith only [h3_lo, h32_hi]
  have hd3_hi : (oIIITerm oOrb2sIII oOrb2pIII (-1 / 5) : ℝ) - (oIII_2p4_3P : ℝ) < (-1.35982 : ℝ) := by linarith only [h3_hi, h32_lo]
  have hs3_lo : (1.41071 : ℝ) < Real.sqrt d3 :=
    Real.lt_sqrt_of_sq_lt (by dsimp only [d3]; nlinarith only [hd3_lo, hd3_hi, h3c_lo])
  have hs3_hi : Real.sqrt d3 < (1.41080 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by dsimp only [d3]; nlinarith only [hd3_lo, hd3_hi, h3c_hi])
  set E3c := ((oIIITerm oOrb2sIII oOrb2pIII (-1 / 5) : ℝ) + (oIII_2p4_3P : ℝ) - Real.sqrt d3) / 2
  have hE3c_lo : (-73.03366 : ℝ) < E3c := by dsimp only [E3c]; linarith only [h3_lo, h32_lo, hs3_hi]
  have hE3c_hi : E3c < (-73.03359 : ℝ) := by dsimp only [E3c]; linarith only [h3_hi, h32_hi, hs3_lo]
  have hg3_lo : (1.3852 : ℝ) < (oIII_2p4_3P : ℝ) - E3c := by linarith only [h32_lo, hE3c_hi]
  have hg3_hi : (oIII_2p4_3P : ℝ) - E3c < (1.3854 : ℝ) := by linarith only [h32_hi, hE3c_lo]
  -- O III 1S DZ CI:
  set d3s := ((oIIITerm oOrb2sIII oOrb2pIII_DZ (2 / 5) : ℝ) - (oIII_2p4_1S_DZ : ℝ)) ^ 2 + 4 * (oIII_H12Sq_1S_DZ : ℝ)
  have hd3s_lo : (-1.2947 : ℝ) < (oIIITerm oOrb2sIII oOrb2pIII_DZ (2 / 5) : ℝ) - (oIII_2p4_1S_DZ : ℝ) := by linarith only [h31s_lo, h31s2_hi]
  have hd3s_hi : (oIIITerm oOrb2sIII oOrb2pIII_DZ (2 / 5) : ℝ) - (oIII_2p4_1S_DZ : ℝ) < (-1.2945 : ℝ) := by linarith only [h31s_hi, h31s2_lo]
  have hs3s_lo : (1.4839 : ℝ) < Real.sqrt d3s :=
    Real.lt_sqrt_of_sq_lt (by dsimp only [d3s]; nlinarith only [hd3s_lo, hd3s_hi, h31sc_lo])
  have hs3s_hi : Real.sqrt d3s < (1.4842 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by dsimp only [d3s]; nlinarith only [hd3s_lo, hd3s_hi, h31sc_hi])
  set E3sc := ((oIIITerm oOrb2sIII oOrb2pIII_DZ (2 / 5) : ℝ) + (oIII_2p4_1S_DZ : ℝ) - Real.sqrt d3s) / 2
  have hE3sc_lo : (-72.8846 : ℝ) < E3sc := by dsimp only [E3sc]; linarith only [h31s_lo, h31s2_lo, hs3s_hi]
  have hE3sc_hi : E3sc < (-72.8843 : ℝ) := by dsimp only [E3sc]; linarith only [h31s_hi, h31s2_hi, hs3s_lo]
  -- O II 2P DZ CI:
  set d2p := ((oIITerm oOrb2sII oOrb2pII_DZ 0 : ℝ) - (oII_2p5_DZ : ℝ)) ^ 2 + 4 * (oII_H12Sq_2P_DZ : ℝ)
  have hd2p_lo : (-1.3182 : ℝ) < (oIITerm oOrb2sII oOrb2pII_DZ 0 : ℝ) - (oII_2p5_DZ : ℝ) := by linarith only [h22p_lo, h22p2_hi]
  have hd2p_hi : (oIITerm oOrb2sII oOrb2pII_DZ 0 : ℝ) - (oII_2p5_DZ : ℝ) < (-1.3180 : ℝ) := by linarith only [h22p_hi, h22p2_lo]
  have hs2p_lo : (1.4044 : ℝ) < Real.sqrt d2p :=
    Real.lt_sqrt_of_sq_lt (by dsimp only [d2p]; nlinarith only [hd2p_lo, hd2p_hi, h22pc_lo])
  have hs2p_hi : Real.sqrt d2p < (1.4048 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by dsimp only [d2p]; nlinarith only [hd2p_lo, hd2p_hi, h22pc_hi])
  set E2pc := ((oIITerm oOrb2sII oOrb2pII_DZ 0 : ℝ) + (oII_2p5_DZ : ℝ) - Real.sqrt d2p) / 2
  have hE2pc_lo : (-74.1378 : ℝ) < E2pc := by dsimp only [E2pc]; linarith only [h22p_lo, h22p2_lo, hs2p_hi]
  have hE2pc_hi : E2pc < (-74.1374 : ℝ) := by dsimp only [E2pc]; linarith only [h22p_hi, h22p2_hi, hs2p_lo]
  have hg2p_lo : (1.3611 : ℝ) < (oII_2p5_DZ : ℝ) - E2pc := by linarith only [h22p2_lo, hE2pc_hi]
  have hg2p_hi : (oII_2p5_DZ : ℝ) - E2pc < (1.3616 : ℝ) := by linarith only [h22p2_hi, hE2pc_lo]
  refine ⟨by rw [lt_div_iff₀ (by positivity)]; nlinarith only [h4c_lo, h4c_hi, hg4_lo, hg4_hi],
    by rw [div_lt_iff₀ (by positivity)]; nlinarith only [h4c_lo, h4c_hi, hg4_lo, hg4_hi],
    by nlinarith only [h4_lo, hE4c_hi, hHa_lo], by nlinarith only [h4_hi, hE4c_lo, hHa_hi],
    by nlinarith only [h4e_lo, h4_hi, hHa_lo], by nlinarith only [h4e_hi, h4_lo, hHa_hi],
    by rw [lt_div_iff₀ (by positivity)]; nlinarith only [h3c_lo, h3c_hi, hg3_lo, hg3_hi],
    by rw [div_lt_iff₀ (by positivity)]; nlinarith only [h3c_lo, h3c_hi, hg3_lo, hg3_hi],
    by nlinarith only [h3_lo, hE3c_hi, hHa_lo], by nlinarith only [h3_hi, hE3c_lo, hHa_hi],
    by nlinarith only [h31d_lo, h3d_hi, hHa_lo], by nlinarith only [h31d_hi, h3d_lo, hHa_hi],
    by nlinarith only [hE3sc_lo, h3d_hi, hHa_lo], by nlinarith only [hE3sc_hi, h3d_lo, hHa_hi],
    by nlinarith only [h3e_lo, h3_hi, hHa_lo], by nlinarith only [h3e_hi, h3_lo, hHa_hi],
    by nlinarith only [h22d_lo, h2d_hi, hHa_lo], by nlinarith only [h22d_hi, h2d_lo, hHa_hi],
    by rw [lt_div_iff₀ (by positivity)]; nlinarith only [h22pc_lo, h22pc_hi, hg2p_lo, hg2p_hi],
    by rw [div_lt_iff₀ (by positivity)]; nlinarith only [h22pc_lo, h22pc_hi, hg2p_lo, hg2p_hi],
    by nlinarith only [hE2pc_lo, h2d_hi, hHa_lo], by nlinarith only [hE2pc_hi, h2d_lo, hHa_hi],
    by nlinarith only [h2e_lo, h2_hi, hHa_lo], by nlinarith only [h2e_hi, h2_lo, hHa_hi]⟩

end DoubleSpacetimeTheory
