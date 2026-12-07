import DoubleSpacetimeTheory.ElectronShell.Beryllium
import DoubleSpacetimeTheory.ElectronShell.LithiumExtended

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Beryllium ionic spectra in DST: correlated Hylleraas `Be²⁺` core, `Be III` excited
# para/ortho spectrum, and `Be II` (`Be⁺`) alkali-like spectrum and UV cooling lifetime

This module extends `DoubleSpacetimeTheory.ElectronShell.Beryllium` with:
1. Exact rational 1-, 3-, and 6-term Hylleraas moments (`beHyll3*`, `beHyll6*`) for the closed
   `Be²⁺` (`1s² ¹S₀`) core, virial energies, angular anti-correlation `⟨r₁ · r₂⟩ < 0`, positive
   mass polarization `⟨p₁ · p₂⟩ > 0`, `I₃(⁹Be)`, `¹⁰Be–⁹Be` isotope shift, and rms core radius.
2. Complete `Be III` (`Be²⁺`) excited para/ortho spectrum (`2³S, 2¹S, 2³P, 2¹P`), strict level
   ordering, UV/EUV wavelengths (`371.3 nm`, `10.017 nm`), and electric-dipole metastability.
3. Exact rational Slater evaluation of alkali-like `Be II` (`Be⁺`, `1s² nl`) on the unified
   `a = 59/16` core: 2- and 3-parameter `2s` ground states, `2p, 3s, 3p, 3d` terms, strict
   ordering, Ritz quantum defects (`Z_eff = 2`), UV cooling (`315.9 nm`) and VUV lines,
   `2²P` Dirac fine-structure scale, and `2²P → 2²S` radiative lifetime & Doppler cooling limit.
-/

open Real MeasureTheory

namespace DoubleSpacetimeTheory

/-! ### 1. Correlated Hylleraas `Be²⁺` (`1s² ¹S₀`) ground state (`Z = 4`) -/

/-- Potential weight `-4 Z s u + (s² - t²)` at `Z = 4` (`-16 s u + s² - t²`). -/
def wPotBe : HyllPoly := [(-16, 1, 0, 1), (1, 2, 0, 0), (-1, 0, 2, 0)]

def beHyllCoeffs3 : List ℚ := [1, 70 / 1000, 13 / 1000]
def beHyllCoeffs6 : List ℚ :=
  [1, 95 / 1000, 14 / 1000, -28 / 1000, 4 / 1000, -7 / 1000]

/-- Shared canonical Hylleraas `Be²⁺` core values (certified by the exact rational theorems below
and reused across `BerylliumNeutral` and `BerylliumResponse`). -/
abbrev beCoreExpQ : ℚ := 59 / 16
noncomputable abbrev beCoreEnergy : ℝ := -(3481 / 256 : ℝ)

noncomputable abbrev beHyll3S : ℝ := 5539719 / 4000000
noncomputable abbrev beHyll3T : ℝ := 1030551 / 800000
noncomputable abbrev beHyll3V : ℝ := -157932517 / 16000000
noncomputable abbrev beHyll3k : ℝ := -beHyll3V / (2 * beHyll3T)
noncomputable abbrev beHyll3E : ℝ := -(beHyll3V ^ 2) / (4 * beHyll3T * beHyll3S)
noncomputable abbrev beHyll3r2 : ℝ := (3768333 / 400000 : ℝ) / (beHyll3S * beHyll3k ^ 2)
noncomputable abbrev beHyll3u2 : ℝ := (15619059 / 1600000 : ℝ) / (beHyll3S * beHyll3k ^ 2)
noncomputable abbrev beHyll3s1 : ℝ := (7027991 / 1600000 : ℝ) / (beHyll3S * beHyll3k)
noncomputable abbrev beHyll3b1 : ℝ := (2905521 / 320000 : ℝ) / (beHyll3S * 3 * beHyll3k ^ 2)
noncomputable abbrev beHyll3b2 : ℝ := (79243071 / 1600000 : ℝ) / (beHyll3S * 6 * beHyll3k ^ 3)

noncomputable abbrev beHyll6S : ℝ := 10546997 / 8000000
noncomputable abbrev beHyll6T : ℝ := 9961917 / 8000000
noncomputable abbrev beHyll6V : ℝ := -15150891 / 1600000
noncomputable abbrev beHyll6MP : ℝ := 308757 / 8000000
noncomputable abbrev beHyll6k : ℝ := -beHyll6V / (2 * beHyll6T)
noncomputable abbrev beHyll6E : ℝ := -(beHyll6V ^ 2) / (4 * beHyll6T * beHyll6S)
noncomputable abbrev beHyll6mpAu : ℝ := beHyll6k ^ 2 * beHyll6MP / beHyll6S
noncomputable abbrev beHyll6r2 : ℝ := (8856057 / 1000000 : ℝ) / (beHyll6S * beHyll6k ^ 2)
noncomputable abbrev beHyll6u2 : ℝ := (145553127 / 16000000 : ℝ) / (beHyll6S * beHyll6k ^ 2)
noncomputable abbrev beHyll6s1 : ℝ := (13293411 / 3200000 : ℝ) / (beHyll6S * beHyll6k)
noncomputable abbrev beHyll6b1 : ℝ := (137840697 / 16000000 : ℝ) / (beHyll6S * 3 * beHyll6k ^ 2)
noncomputable abbrev beHyll6b2 : ℝ := (149595987 / 3200000 : ℝ) / (beHyll6S * 6 * beHyll6k ^ 3)

/-- Exact 1-term screened monopole singlet of `Be²⁺` (`Z = 4`):
`ζ_* = 59/16`, `E₁ = -3481/256 Ha`. -/
theorem beryllium_ion_hylleraas_1term_exact :
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wVol) = 1 ∧
    hyllQuadForm hyllBasis1 [1] hyllKinEntry = 1 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wPotBe) = -59 / 8 ∧
    hyllQuadForm hyllBasis1 [1] hyllMPEntry = 0 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wR2) = 6 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wU2) = 6 ∧
    (4 : ℚ) - 5 / 16 = 59 / 16 ∧
    -((4 : ℚ) - 5 / 16) ^ 2 = -3481 / 256 := by
  decide +kernel

/-- Exact rational 3-term Hylleraas (`1, u, t²`) expectation values for `Be²⁺` (`Z = 4`)
at `c = (1, 70/1000, 13/1000)`. -/
theorem beryllium_ion_hylleraas_3term_exact :
    hyllQuadForm hyllBasis3 beHyllCoeffs3 (hyllWeightedEntry wVol) = 5539719 / 4000000 ∧
    hyllQuadForm hyllBasis3 beHyllCoeffs3 hyllKinEntry = 1030551 / 800000 ∧
    hyllQuadForm hyllBasis3 beHyllCoeffs3 (hyllWeightedEntry wPotBe) = -157932517 / 16000000 ∧
    hyllQuadForm hyllBasis3 beHyllCoeffs3 hyllMPEntry = 36687 / 800000 ∧
    hyllQuadForm hyllBasis3 beHyllCoeffs3 (hyllWeightedEntry wR2) = 3768333 / 400000 ∧
    hyllQuadForm hyllBasis3 beHyllCoeffs3 (hyllWeightedEntry wU2) = 15619059 / 1600000 ∧
    hyllQuadForm hyllBasis3 beHyllCoeffs3 (hyllWeightedEntry wS1) = 7027991 / 1600000 ∧
    hyllQuadForm hyllBasis3 beHyllCoeffs3 (hyllWeightedEntry wB1) = 2905521 / 320000 ∧
    hyllQuadForm hyllBasis3 beHyllCoeffs3 (hyllWeightedEntry wB2) = 79243071 / 1600000 := by
  decide +kernel

/-- Exact rational 6-term Hylleraas (`1, u, t², s, s², u²`) expectation values for `Be²⁺` (`Z = 4`)
at `c = (1, 95/1000, 14/1000, -28/1000, 4/1000, -7/1000)`. -/
theorem beryllium_ion_hylleraas_6term_exact :
    hyllQuadForm hyllBasis6 beHyllCoeffs6 (hyllWeightedEntry wVol) = 10546997 / 8000000 ∧
    hyllQuadForm hyllBasis6 beHyllCoeffs6 hyllKinEntry = 9961917 / 8000000 ∧
    hyllQuadForm hyllBasis6 beHyllCoeffs6 (hyllWeightedEntry wPotBe) = -15150891 / 1600000 ∧
    hyllQuadForm hyllBasis6 beHyllCoeffs6 hyllMPEntry = 308757 / 8000000 ∧
    hyllQuadForm hyllBasis6 beHyllCoeffs6 (hyllWeightedEntry wR2) = 8856057 / 1000000 ∧
    hyllQuadForm hyllBasis6 beHyllCoeffs6 (hyllWeightedEntry wU2) = 145553127 / 16000000 ∧
    hyllQuadForm hyllBasis6 beHyllCoeffs6 (hyllWeightedEntry wS1) = 13293411 / 3200000 ∧
    hyllQuadForm hyllBasis6 beHyllCoeffs6 (hyllWeightedEntry wB1) = 137840697 / 16000000 ∧
    hyllQuadForm hyllBasis6 beHyllCoeffs6 (hyllWeightedEntry wB2) = 149595987 / 3200000 := by
  decide +kernel

/-- Virial-optimized Rayleigh–Ritz energies, correlation moments, mass-polarization shifts,
third ionization energies, `¹⁰Be²⁺ – ⁹Be²⁺` isotope shift, and rms core radius of `Be²⁺`. -/
theorem beryllium_ion_hylleraas_ground_brackets :
    let r2_1 : ℝ := 6 / (59 / 16 : ℝ) ^ 2
    let r1r2_3 : ℝ := (beHyll3r2 - beHyll3u2) / 2
    let r1r2_6 : ℝ := (beHyll6r2 - beHyll6u2) / 2
    let E1_9 : ℝ := beCoreEnergy * beHa9
    let E3_9 : ℝ := beHyll3E * beHa9
    let dEmp9 : ℝ := beHyll6mpAu * (beMe / beM9) * beHaInf
    let dEmp10 : ℝ := beHyll6mpAu * (beMe / beM10) * beHaInf
    let E6_9 : ℝ := beHyll6E * beHa9 + dEmp9
    let E6_10 : ℝ := beHyll6E * beHa10 + dEmp10
    let I3_1 : ℝ := -E1_9 - 8 * beHa9
    let I3_3 : ℝ := -E3_9 - 8 * beHa9
    let I3_9 : ℝ := -E6_9 - 8 * beHa9
    let I3_10 : ℝ := -E6_10 - 8 * beHa10
    0.4412 < r2_1 ∧ r2_1 < 0.4413 ∧
      (-369.989 : ℝ) < E1_9 ∧ E1_9 < -369.988 ∧
      152.310 < I3_1 ∧ I3_1 < 152.312 ∧
      (-13.65325 : ℝ) < beHyll3E ∧ beHyll3E < -13.65324 ∧
      3.831 < beHyll3k ∧ beHyll3k < 3.832 ∧
      0.4634 < beHyll3r2 ∧ beHyll3r2 < 0.4635 ∧
      (-0.0084 : ℝ) < r1r2_3 ∧ r1r2_3 < -0.0083 ∧
      153.823 < I3_3 ∧ I3_3 < 153.824 ∧
      (-13.65478 : ℝ) < beHyll6E ∧ beHyll6E < -13.65477 ∧
      beHyll6E < beHyll3E ∧ beHyll3E < beCoreEnergy ∧
      3.802 < beHyll6k ∧ beHyll6k < 3.803 ∧
      0.4646 < beHyll6r2 ∧ beHyll6r2 < 0.4647 ∧
      (-0.0064 : ℝ) < r1r2_6 ∧ r1r2_6 < -0.0063 ∧
      0.423 < beHyll6mpAu ∧ beHyll6mpAu < 0.424 ∧
      0.000700 < dEmp9 ∧ dEmp9 < 0.000702 ∧
      0.000630 < dEmp10 ∧ dEmp10 < 0.000632 ∧
      (-371.543 : ℝ) < E6_9 ∧ E6_9 < -371.542 ∧
      153.864 < I3_9 ∧ I3_9 < 153.865 ∧
      0.001006 < I3_10 - I3_9 ∧ I3_10 - I3_9 < 0.001008 ∧
      25.50 ^ 2 < (beHyll6r2 / 2) * (beA0 * 1e12) ^ 2 ∧
      (beHyll6r2 / 2) * (beA0 * 1e12) ^ 2 < 25.51 ^ 2 := by
  dsimp only
  norm_num

/-! ### 2. Excited para–ortho spectrum and metastability of `Be III` (`Be²⁺`) -/

def beIon1s2sEnergy (a b : ℚ) (singlet : Bool) : ℚ :=
  let h1 := radOneElec (liIonOrb1s a) 0 4
  let h2 := radOneElec (liIonOrb2s a b) 0 4
  let J := liIon1s2sJ a b
  let K := liIon1s2sK a b
  if singlet then h1 + h2 + J + K else h1 + h2 + J - K

def beIon1s2pEnergy (a b : ℚ) (singlet : Bool) : ℚ :=
  let h1 := radOneElec (liIonOrb1s a) 0 4
  let h2 := radOneElec (liIonOrb2p b) 1 4
  let J := liIon1s2pJ a b
  let K := liIon1s2pK a b
  if singlet then h1 + h2 + J + K else h1 + h2 + J - K

def beIon21SH11 : ℚ :=
  let R1 := liIonOrb1s 4
  2 * radOneElec R1 0 4 + radJ R1 R1

def beIon21SH22 : ℚ := beIon1s2sEnergy 4 (3 / 2) true

def beIon21SH12Sq : ℚ :=
  let R1 := liIonOrb1s 4
  let R2 := liIonOrb2s 4 (3 / 2)
  2 * (slaterRk (radMul R1 R1) (radMul R1 R2) 0 ^ 2) / (radNormSq R1 ^ 3 * radNormSq R2)

/-- Exact first-order unscreened `Z = 4` Slater integrals (`68/81`, `64/729`, `236/243`,
`448/6561`) and zero-parameter inner/outer screened `1s(4) 2p(3)` energies of `Be²⁺`. -/
theorem beryllium_iii_first_order_and_zero_param :
    radOverlap (liIonOrb1s 4) (liIonOrb2s 4 2) = 0 ∧
    liIon1s2sJ 4 2 = 68 / 81 ∧
    liIon1s2sK 4 2 = 64 / 729 ∧
    liIon1s2pJ 4 4 = 236 / 243 ∧
    liIon1s2pK 4 4 = 448 / 6561 ∧
    beIon1s2pEnergy 4 3 false = -1428796109 / 155897368 ∧
    beIon1s2pEnergy 4 3 true = -1419506381 / 155897368 := by
  decide +kernel

/-- Exact rational variational witnesses for the four lowest excited states of `Be III` (`Be²⁺`). -/
theorem beryllium_iii_excited_variational_exact :
    radOverlap (liIonOrb1s 4) (liIonOrb2s 4 (17 / 10)) = 0 ∧
    radOverlap (liIonOrb1s 4) (liIonOrb2s 4 (3 / 2)) = 0 ∧
    (-9.29193 : ℚ) < beIon1s2sEnergy 4 (17 / 10) false ∧
    beIon1s2sEnergy 4 (17 / 10) false < -9.29192 ∧
    beIon21SH11 = -27 / 2 ∧
    (-9.20034 : ℚ) < beIon21SH22 ∧ beIon21SH22 < -9.20033 ∧
    (0.09889 : ℚ) < beIon21SH12Sq ∧ beIon21SH12Sq < 0.09890 ∧
    (-9.16922 : ℚ) < beIon1s2pEnergy 4 (16 / 5) false ∧
    beIon1s2pEnergy 4 (16 / 5) false < -9.16921 ∧
    (-9.10591 : ℚ) < beIon1s2pEnergy 4 (29 / 10) true ∧
    beIon1s2pEnergy 4 (29 / 10) true < -9.10590 := by
  decide +kernel

/-- Strict `Be III` (`Be²⁺`) para/ortho level ordering and UV / EUV wavelengths. -/
theorem beryllium_iii_spectrum_ordering_and_wavelengths :
    let E_11S : ℝ := beHyll6E
    let E_23S : ℝ := (beIon1s2sEnergy 4 (17 / 10) false : ℝ)
    let H11 : ℝ := (beIon21SH11 : ℝ)
    let H22 : ℝ := (beIon21SH22 : ℝ)
    let H12sq : ℝ := (beIon21SH12Sq : ℝ)
    let E_21S : ℝ := (H11 + H22 + Real.sqrt ((H11 - H22) ^ 2 + 4 * H12sq)) / 2
    let E_23P : ℝ := (beIon1s2pEnergy 4 (16 / 5) false : ℝ)
    let E_21P : ℝ := (beIon1s2pEnergy 4 (29 / 10) true : ℝ)
    let E_thr : ℝ := -8
    let lam_uv : ℝ := beHcNm / ((E_23P - E_23S) * beHa9)
    let lam_euv : ℝ := beHcNm / ((E_21P - E_11S) * beHa9)
    (-9.1775 : ℝ) < E_21S ∧ E_21S < -9.1774 ∧
      E_11S < E_23S ∧ E_23S < E_21S ∧ E_21S < E_23P ∧ E_23P < E_21P ∧ E_21P < E_thr ∧ E_thr < 0 ∧
      371.2 < lam_uv ∧ lam_uv < 371.5 ∧
      10.01 < lam_euv ∧ lam_euv < 10.02 := by
  dsimp only
  obtain ⟨_, _, h23S_lo_q, h23S_hi_q, hH11_q, hH22_lo_q, hH22_hi_q, h12_lo_q, h12_hi_q,
      h23P_lo_q, h23P_hi_q, h21P_lo_q, h21P_hi_q⟩ := beryllium_iii_excited_variational_exact
  have h23S_lo := rat_lt_realCast (x := (-9.29193 : ℝ)) (by norm_num) h23S_lo_q
  have h23S_hi := realCast_lt_rat h23S_hi_q (x := (-9.29192 : ℝ)) (by norm_num)
  have hH11 : (beIon21SH11 : ℝ) = -27 / 2 := by exact_mod_cast hH11_q
  have hH22_lo := rat_lt_realCast (x := (-9.20034 : ℝ)) (by norm_num) hH22_lo_q
  have hH22_hi := realCast_lt_rat hH22_hi_q (x := (-9.20033 : ℝ)) (by norm_num)
  have h12_lo := rat_lt_realCast (x := (0.09889 : ℝ)) (by norm_num) h12_lo_q
  have h12_hi := realCast_lt_rat h12_hi_q (x := (0.09890 : ℝ)) (by norm_num)
  have h23P_lo := rat_lt_realCast (x := (-9.16922 : ℝ)) (by norm_num) h23P_lo_q
  have h23P_hi := realCast_lt_rat h23P_hi_q (x := (-9.16921 : ℝ)) (by norm_num)
  have h21P_lo := rat_lt_realCast (x := (-9.10591 : ℝ)) (by norm_num) h21P_lo_q
  have h21P_hi := realCast_lt_rat h21P_hi_q (x := (-9.10590 : ℝ)) (by norm_num)
  have h11S_lo : (-13.65478 : ℝ) < beHyll6E := by norm_num
  have h11S_hi : beHyll6E < (-13.65477 : ℝ) := by norm_num
  set Ha9 : ℝ := beHa9
  set hcNm : ℝ := beHcNm
  have hHa_lo : (27.2097 : ℝ) < Ha9 := beHa9_bounds.1
  have hHa_hi : Ha9 < (27.2098 : ℝ) := beHa9_bounds.2
  have hhc_lo : (1239.84 : ℝ) < hcNm := liHcNm_bounds.1
  have hhc_hi : hcNm < (1239.85 : ℝ) := liHcNm_bounds.2
  set disc := ((beIon21SH11 : ℝ) - (beIon21SH22 : ℝ)) ^ 2 + 4 * (beIon21SH12Sq : ℝ)
  have hdisc_lo : (4.3454 : ℝ) ^ 2 < disc := by
    have hd1 : (-4.29968 : ℝ) < (beIon21SH11 : ℝ) - (beIon21SH22 : ℝ) := by linarith
    have hd2 : (beIon21SH11 : ℝ) - (beIon21SH22 : ℝ) < -4.29965 := by linarith
    nlinarith
  have hdisc_hi : disc < (4.3455 : ℝ) ^ 2 := by
    have hd1 : (-4.29968 : ℝ) < (beIon21SH11 : ℝ) - (beIon21SH22 : ℝ) := by linarith
    have hd2 : (beIon21SH11 : ℝ) - (beIon21SH22 : ℝ) < -4.29965 := by linarith
    nlinarith
  have hsqrt_lo : (4.3454 : ℝ) < Real.sqrt disc := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4.3454)]
    exact Real.sqrt_lt_sqrt (by norm_num) hdisc_lo
  have hsqrt_hi : Real.sqrt disc < (4.3455 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4.3455)]
    exact Real.sqrt_lt_sqrt (by linarith [sq_nonneg ((beIon21SH11 : ℝ) - (beIon21SH22 : ℝ))]) hdisc_hi
  have h21S_lo : (-9.1775 : ℝ) < ((beIon21SH11 : ℝ) + (beIon21SH22 : ℝ) + Real.sqrt disc) / 2 := by
    linarith
  have h21S_hi : ((beIon21SH11 : ℝ) + (beIon21SH22 : ℝ) + Real.sqrt disc) / 2 < (-9.1774 : ℝ) := by
    linarith
  have hd_uv_pos : 0 < ((beIon1s2pEnergy 4 (16 / 5) false : ℝ) -
      (beIon1s2sEnergy 4 (17 / 10) false : ℝ)) * beHa9 := by nlinarith
  have hd_euv_pos : 0 < ((beIon1s2pEnergy 4 (29 / 10) true : ℝ) - beHyll6E) * beHa9 := by
    nlinarith
  refine ⟨h21S_lo, h21S_hi, by linarith, by linarith, by linarith, by linarith, by linarith,
    by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hd_uv_pos]; nlinarith
  · rw [div_lt_iff₀ hd_uv_pos]; nlinarith
  · rw [lt_div_iff₀ hd_euv_pos]; nlinarith
  · rw [div_lt_iff₀ hd_euv_pos]; nlinarith

/-- Algebraic electric-dipole metastability of both `Be²⁺ 2³S₁` and `Be²⁺ 2¹S₀`. -/
theorem beryllium_iii_metastability (Ψ : TwoSpinor) (hΨ : Ψ.transpose = Ψ) :
    (sphereIntegral (fun x _y _z => x ^ 1 * _y ^ 0 * _z ^ 0) = 0 ∧
     sphereIntegral (fun _x y _z => _x ^ 0 * y ^ 1 * _z ^ 0) = 0 ∧
     sphereIntegral (fun _x _y z => _x ^ 0 * _y ^ 0 * z ^ 1) = 0) ∧
    spinOverlap singlet Ψ = 0 ∧
    (0 < sphereIntegral (fun x _ _ => x ^ 2) ∧
     0 < sphereIntegral (fun _ y _ => y ^ 2) ∧
     0 < sphereIntegral (fun _ _ z => z ^ 2)) :=
  lithium_ii_metastability Ψ hΨ

/-! ### 3. Alkali-like `Be II` (`Be⁺`, `1s² nl`) on the unified `a = 59/16` core -/

/-- Exact three-electron single-determinant energy `E(1s² nl) = 2 h₁ + h₂ + J₁₁ + 2 J₁₂ - K₁₂`
at nuclear charge `Z = 4`. -/
def beDetEnergy (R1 R2 : RadPoly) (l : ℕ) : ℚ :=
  2 * radOneElec R1 0 4 + radOneElec R2 l 4 + radJ R1 R1 + 2 * radJ R1 R2 - radK R1 R2 l

def beOrb1s : RadPoly := [(1, 0, beCoreExpQ)]
def beOrb2sII : RadPoly := wilsonOrb2s beCoreExpQ (27 / 25)

def beOrb2sII3p : RadPoly :=
  let b : ℚ := 23 / 20
  let d : ℚ := 59 / 20
  let c := radOverlap beOrb1s [(1, 1, b)] / radOverlap beOrb1s [(1, 0, d)]
  [(1, 1, b), (-c, 0, d)]

def beOrb2pII : RadPoly := [(1, 1, 53 / 50)]

def beOrb3pII : RadPoly :=
  let b2p : ℚ := 53 / 50
  let b3p : ℚ := 69 / 100
  [(1, 1, b3p), (-(b2p + b3p) / 5, 2, b3p)]

def beOrb3dII : RadPoly := [(1, 2, 2 / 3)]

def beOrb3sII : RadPoly :=
  let raw : RadPoly := [(1, 2, 13 / 20)]
  let s1 := radOverlap beOrb1s raw / radNormSq beOrb1s
  let s2 := radOverlap beOrb2sII raw / radNormSq beOrb2sII
  raw ++ beOrb1s.map (fun (c, n, a) => (-s1 * c, n, a)) ++
    beOrb2sII.map (fun (c, n, a) => (-s2 * c, n, a))

/-- Exact rational verification of orthogonality, core/valence moments, dipole matrix element,
and single-determinant energies for `Be II` (`Be⁺`: `2s`, 3-param `2s`, `2p`, `3p`, `3d`) on
the unified `1s(59/16)²` core. -/
theorem beryllium_ii_slater_main :
    radOverlap beOrb1s beOrb2sII = 0 ∧
    radOverlap beOrb1s beOrb2sII3p = 0 ∧
    radOverlap beOrb2pII beOrb3pII = 0 ∧
    (-14.25833 : ℚ) < beDetEnergy beOrb1s beOrb2sII 0 ∧
    beDetEnergy beOrb1s beOrb2sII 0 < -14.25832 ∧
    (-14.26342 : ℚ) < beDetEnergy beOrb1s beOrb2sII3p 0 ∧
    beDetEnergy beOrb1s beOrb2sII3p 0 < -14.26340 ∧
    (-14.11411 : ℚ) < beDetEnergy beOrb1s beOrb2pII 1 ∧
    beDetEnergy beOrb1s beOrb2pII 1 < -14.11410 ∧
    (-13.82516 : ℚ) < beDetEnergy beOrb1s beOrb3pII 1 ∧
    beDetEnergy beOrb1s beOrb3pII 1 < -13.82515 ∧
    (-13.81994 : ℚ) < beDetEnergy beOrb1s beOrb3dII 2 ∧
    beDetEnergy beOrb1s beOrb3dII 2 < -13.81993 ∧
    radMoment beOrb1s 1 = 24 / 59 ∧
    (2.373 : ℚ) < radMoment beOrb2sII 1 ∧ radMoment beOrb2sII 1 < 2.374 ∧
    (6.703 : ℚ) < radMoment beOrb2sII 2 ∧ radMoment beOrb2sII 2 < 6.705 ∧
    (5.550 : ℚ) < radDipoleSq beOrb2sII beOrb2pII ∧
    radDipoleSq beOrb2sII beOrb2pII < 5.551 := by
  decide +kernel

/-- Exact rational verification of `Be II` `3s_⊥` orthogonality against both `1s(59/16)` and
`2s_⊥(27/25)` and its single-determinant energy window `E(1s² 3s) ∈ (-13.86049, -13.86048) Ha`. -/
theorem beryllium_ii_slater_3s :
    radOverlap beOrb1s beOrb3sII = 0 ∧
    radOverlap beOrb2sII beOrb3sII = 0 ∧
    (-13.86049 : ℚ) < beDetEnergy beOrb1s beOrb3sII 0 ∧
    beDetEnergy beOrb1s beOrb3sII 0 < -13.86048 := by
  decide +kernel

/-- Strict `Be II` alkali-like term ordering, second ionization energy (`I₂`), Ritz quantum
defects (`Z_eff = 2`), UV cooling (`315.9 nm`) & VUV wavelengths, `2²P` Dirac fine-structure
scale, and `2²P → 2²S` radiative lifetime, linewidth, and Doppler cooling temperature. -/
theorem beryllium_ii_ordering_wavelengths_and_lifetime :
    let E_2s : ℝ := (beDetEnergy beOrb1s beOrb2sII 0 : ℝ)
    let E_2s3 : ℝ := (beDetEnergy beOrb1s beOrb2sII3p 0 : ℝ)
    let E_2p : ℝ := (beDetEnergy beOrb1s beOrb2pII 1 : ℝ)
    let E_3s : ℝ := (beDetEnergy beOrb1s beOrb3sII 0 : ℝ)
    let E_3p : ℝ := (beDetEnergy beOrb1s beOrb3pII 1 : ℝ)
    let E_3d : ℝ := (beDetEnergy beOrb1s beOrb3dII 2 : ℝ)
    let T_2s : ℝ := beCoreEnergy - E_2s
    let T_2p : ℝ := beCoreEnergy - E_2p
    let T_3s : ℝ := beCoreEnergy - E_3s
    let T_3p : ℝ := beCoreEnergy - E_3p
    let T_3d : ℝ := beCoreEnergy - E_3d
    let I2_2p : ℝ := T_2s * beHa9
    let I2_3p : ℝ := (beCoreEnergy - E_2s3) * beHa9
    let dE_2p2s : ℝ := E_2p - E_2s
    let dip2 : ℝ := (radDipoleSq beOrb2sII beOrb2pII : ℝ)
    let f_dst : ℝ := (2 / 3 : ℝ) * dE_2p2s * dip2
    let A_dst : ℝ := (2 / 3 : ℝ) * beAlpha ^ 3 * dE_2p2s ^ 2 * f_dst * (beHaJ / beHbar)
    let dE_nist : ℝ := 31933.13 * (beH * beC * 100 / beE) / beHa9
    let A_corr : ℝ := (2 / 3 : ℝ) * beAlpha ^ 3 * dE_nist ^ 2 * 0.4980 * (beHaJ / beHbar)
    let Ry9_cm : ℝ := beRy9 * beE / (beH * beC * 100)
    let fs2p_hyd_cm : ℝ := beAlpha ^ 2 * Ry9_cm
    E_2s < E_2p ∧ E_2p < E_3s ∧ E_3s < E_3p ∧ E_3p < E_3d ∧ E_3d < beCoreEnergy ∧ beCoreEnergy < 0 ∧
      17.976 < I2_2p ∧ I2_2p < 17.978 ∧
      18.114 < I2_3p ∧ I2_3p < 18.116 ∧
      (4 / (2 - 0.259 : ℝ) ^ 2 < 2 * T_2s ∧ 2 * T_2s < 4 / (2 - 0.261 : ℝ) ^ 2) ∧
      (4 / (2 - 0.031 : ℝ) ^ 2 < 2 * T_2p ∧ 2 * T_2p < 4 / (2 - 0.033 : ℝ) ^ 2) ∧
      (4 / (3 - 0.240 : ℝ) ^ 2 < 2 * T_3s ∧ 2 * T_3s < 4 / (3 - 0.243 : ℝ) ^ 2) ∧
      (4 / (3 - 0.034 : ℝ) ^ 2 < 2 * T_3p ∧ 2 * T_3p < 4 / (3 - 0.036 : ℝ) ^ 2) ∧
      (4 / (3 : ℝ) ^ 2 < 2 * T_3d ∧ 2 * T_3d < 4 / (3 - 0.0006 : ℝ) ^ 2) ∧
      315.9 < beHcNm / ((E_2p - E_2s) * beHa9) ∧ beHcNm / ((E_2p - E_2s) * beHa9) < 316.0 ∧
      105.1 < beHcNm / ((E_3p - E_2s) * beHa9) ∧ beHcNm / ((E_3p - E_2s) * beHa9) < 105.3 ∧
      179.6 < beHcNm / ((E_3s - E_2p) * beHa9) ∧ beHcNm / ((E_3s - E_2p) * beHa9) < 179.8 ∧
      154.8 < beHcNm / ((E_3d - E_2p) * beHa9) ∧ beHcNm / ((E_3d - E_2p) * beHa9) < 155.0 ∧
      5.84 < fs2p_hyd_cm ∧ fs2p_hyd_cm < 5.85 ∧
      0.533 < f_dst ∧ f_dst < 0.534 ∧
      8.38e-9 < 1 / A_dst ∧ 1 / A_dst < 8.44e-9 ∧
      8.84e-9 < 1 / A_corr ∧ 1 / A_corr < 8.88e-9 ∧
      4.30e-4 < beHbar * A_corr / (2 * beKB) ∧ beHbar * A_corr / (2 * beKB) < 4.33e-4 := by
  dsimp only
  obtain ⟨_, _, _, h2s_lo_q, h2s_hi_q, h2s3_lo_q, h2s3_hi_q, h2p_lo_q, h2p_hi_q,
      h3p_lo_q, h3p_hi_q, h3d_lo_q, h3d_hi_q, _, _, _, _, _, hd2_lo_q, hd2_hi_q⟩ :=
    beryllium_ii_slater_main
  obtain ⟨_, _, h3s_lo_q, h3s_hi_q⟩ := beryllium_ii_slater_3s
  have h2s_lo := rat_lt_realCast (x := (-14.25833 : ℝ)) (by norm_num) h2s_lo_q
  have h2s_hi := realCast_lt_rat h2s_hi_q (x := (-14.25832 : ℝ)) (by norm_num)
  have h2s3_lo := rat_lt_realCast (x := (-14.26342 : ℝ)) (by norm_num) h2s3_lo_q
  have h2s3_hi := realCast_lt_rat h2s3_hi_q (x := (-14.26340 : ℝ)) (by norm_num)
  have h2p_lo := rat_lt_realCast (x := (-14.11411 : ℝ)) (by norm_num) h2p_lo_q
  have h2p_hi := realCast_lt_rat h2p_hi_q (x := (-14.11410 : ℝ)) (by norm_num)
  have h3s_lo := rat_lt_realCast (x := (-13.86049 : ℝ)) (by norm_num) h3s_lo_q
  have h3s_hi := realCast_lt_rat h3s_hi_q (x := (-13.86048 : ℝ)) (by norm_num)
  have h3p_lo := rat_lt_realCast (x := (-13.82516 : ℝ)) (by norm_num) h3p_lo_q
  have h3p_hi := realCast_lt_rat h3p_hi_q (x := (-13.82515 : ℝ)) (by norm_num)
  have h3d_lo := rat_lt_realCast (x := (-13.81994 : ℝ)) (by norm_num) h3d_lo_q
  have h3d_hi := realCast_lt_rat h3d_hi_q (x := (-13.81993 : ℝ)) (by norm_num)
  have hd2_lo := rat_lt_realCast (x := (5.550 : ℝ)) (by norm_num) hd2_lo_q
  have hd2_hi := realCast_lt_rat hd2_hi_q (x := (5.551 : ℝ)) (by norm_num)
  set Ha9 : ℝ := beHa9
  set hcNm : ℝ := beHcNm
  have hHa_lo : (27.2097 : ℝ) < Ha9 := beHa9_bounds.1
  have hHa_hi : Ha9 < (27.2098 : ℝ) := beHa9_bounds.2
  have hhc_lo : (1239.84 : ℝ) < hcNm := liHcNm_bounds.1
  have hhc_hi : hcNm < (1239.85 : ℝ) := liHcNm_bounds.2
  set E2s : ℝ := (beDetEnergy beOrb1s beOrb2sII 0 : ℝ)
  set E2p : ℝ := (beDetEnergy beOrb1s beOrb2pII 1 : ℝ)
  set E3s : ℝ := (beDetEnergy beOrb1s beOrb3sII 0 : ℝ)
  set E3p : ℝ := (beDetEnergy beOrb1s beOrb3pII 1 : ℝ)
  set E3d : ℝ := (beDetEnergy beOrb1s beOrb3dII 2 : ℝ)
  set dip2 : ℝ := (radDipoleSq beOrb2sII beOrb2pII : ℝ)
  have hcore : beCoreEnergy = -3481 / 256 := by norm_num
  have hd_2p2s_lo : (0.14421 : ℝ) < E2p - E2s := by linarith
  have hd_2p2s_hi : E2p - E2s < (0.14423 : ℝ) := by linarith
  have hf_lo : (0.533 : ℝ) < (2 / 3 : ℝ) * (E2p - E2s) * dip2 := by nlinarith
  have hf_hi : (2 / 3 : ℝ) * (E2p - E2s) * dip2 < (0.534 : ℝ) := by nlinarith
  have hpref_lo : (1.070e10 : ℝ) < (2 / 3 : ℝ) * beAlpha ^ 3 * (beHaJ / beHbar) := by norm_num
  have hpref_hi : (2 / 3 : ℝ) * beAlpha ^ 3 * (beHaJ / beHbar) < (1.072e10 : ℝ) := by norm_num
  have hAdst_lo : (1.186e8 : ℝ) < (2 / 3 : ℝ) * beAlpha ^ 3 * (E2p - E2s) ^ 2 *
      ((2 / 3 : ℝ) * (E2p - E2s) * dip2) * (beHaJ / beHbar) := by
    have hsq : (0.14421 : ℝ) ^ 2 < (E2p - E2s) ^ 2 := by nlinarith only [hd_2p2s_lo]
    have hprod : (0.14421 : ℝ) ^ 2 * 0.533 < (E2p - E2s) ^ 2 * ((2 / 3 : ℝ) * (E2p - E2s) * dip2) :=
      mul_lt_mul'' hsq hf_lo (by positivity) (by positivity)
    have hrew : (2 / 3 : ℝ) * beAlpha ^ 3 * (E2p - E2s) ^ 2 *
        ((2 / 3 : ℝ) * (E2p - E2s) * dip2) * (beHaJ / beHbar) =
        ((2 / 3 : ℝ) * beAlpha ^ 3 * (beHaJ / beHbar)) *
          ((E2p - E2s) ^ 2 * ((2 / 3 : ℝ) * (E2p - E2s) * dip2)) := by ring
    rw [hrew]; exact lt_trans (by norm_num) (mul_lt_mul'' hpref_lo hprod (by positivity) (by positivity))
  have hAdst_hi : (2 / 3 : ℝ) * beAlpha ^ 3 * (E2p - E2s) ^ 2 *
      ((2 / 3 : ℝ) * (E2p - E2s) * dip2) * (beHaJ / beHbar) < (1.192e8 : ℝ) := by
    have hsq : (E2p - E2s) ^ 2 < (0.14423 : ℝ) ^ 2 := by nlinarith only [hd_2p2s_lo, hd_2p2s_hi]
    have hprod : (E2p - E2s) ^ 2 * ((2 / 3 : ℝ) * (E2p - E2s) * dip2) < (0.14423 : ℝ) ^ 2 * 0.534 :=
      mul_lt_mul'' hsq hf_hi (sq_nonneg _) (by linarith only [hf_lo])
    have hrew : (2 / 3 : ℝ) * beAlpha ^ 3 * (E2p - E2s) ^ 2 *
        ((2 / 3 : ℝ) * (E2p - E2s) * dip2) * (beHaJ / beHbar) =
        ((2 / 3 : ℝ) * beAlpha ^ 3 * (beHaJ / beHbar)) *
          ((E2p - E2s) ^ 2 * ((2 / 3 : ℝ) * (E2p - E2s) * dip2)) := by ring
    rw [hrew]
    exact lt_trans (mul_lt_mul'' hpref_hi hprod (by linarith only [hpref_lo])
      (mul_nonneg (sq_nonneg _) (by linarith only [hf_lo]))) (by norm_num)
  have hAdst_pos : 0 < (2 / 3 : ℝ) * beAlpha ^ 3 * (E2p - E2s) ^ 2 *
      ((2 / 3 : ℝ) * (E2p - E2s) * dip2) * (beHaJ / beHbar) := by linarith only [hAdst_lo]
  set dE_nist_v : ℝ := 31933.13 * (beH * beC * 100 / beE) / beHa9
  have hdEn_lo : (0.14548 : ℝ) < dE_nist_v := by norm_num [dE_nist_v]
  have hdEn_hi : dE_nist_v < (0.14552 : ℝ) := by norm_num [dE_nist_v]
  have hAcorr_rew : (2 / 3 : ℝ) * beAlpha ^ 3 * dE_nist_v ^ 2 * 0.4980 * (beHaJ / beHbar) =
      ((2 / 3 : ℝ) * beAlpha ^ 3 * (beHaJ / beHbar)) * (dE_nist_v ^ 2 * 0.4980) := by ring
  have hAcorr_lo : (1.127e8 : ℝ) <
      (2 / 3 : ℝ) * beAlpha ^ 3 * dE_nist_v ^ 2 * 0.4980 * (beHaJ / beHbar) := by
    rw [hAcorr_rew]
    have hsq : (0.14548 : ℝ) ^ 2 * 0.4980 < dE_nist_v ^ 2 * 0.4980 := by nlinarith only [hdEn_lo]
    nlinarith only [hpref_lo, hsq]
  have hAcorr_hi : (2 / 3 : ℝ) * beAlpha ^ 3 * dE_nist_v ^ 2 * 0.4980 * (beHaJ / beHbar) <
      (1.131e8 : ℝ) := by
    rw [hAcorr_rew]
    have hsq : dE_nist_v ^ 2 * 0.4980 < (0.14552 : ℝ) ^ 2 * 0.4980 := by nlinarith only [hdEn_lo, hdEn_hi]
    nlinarith only [hpref_lo, hpref_hi, hsq, hdEn_lo]
  have hAcorr_pos : 0 < (2 / 3 : ℝ) * beAlpha ^ 3 * dE_nist_v ^ 2 * 0.4980 * (beHaJ / beHbar) := by
    linarith only [hAcorr_lo]
  have hTD_lo : (4.30e-4 : ℝ) < beHbar *
      ((2 / 3 : ℝ) * beAlpha ^ 3 * dE_nist_v ^ 2 * 0.4980 * (beHaJ / beHbar)) / (2 * beKB) := by
    have hrat_lo : (3.818e-12 : ℝ) < beHbar / (2 * beKB) := by norm_num
    have hrew : beHbar * ((2 / 3 : ℝ) * beAlpha ^ 3 * dE_nist_v ^ 2 * 0.4980 * (beHaJ / beHbar)) /
        (2 * beKB) = (beHbar / (2 * beKB)) *
        ((2 / 3 : ℝ) * beAlpha ^ 3 * dE_nist_v ^ 2 * 0.4980 * (beHaJ / beHbar)) := by ring
    rw [hrew]; nlinarith only [hrat_lo, hAcorr_lo]
  have hTD_hi : beHbar *
      ((2 / 3 : ℝ) * beAlpha ^ 3 * dE_nist_v ^ 2 * 0.4980 * (beHaJ / beHbar)) / (2 * beKB) <
      (4.33e-4 : ℝ) := by
    have hrat_hi : beHbar / (2 * beKB) < (3.820e-12 : ℝ) := by norm_num
    have hrew : beHbar * ((2 / 3 : ℝ) * beAlpha ^ 3 * dE_nist_v ^ 2 * 0.4980 * (beHaJ / beHbar)) /
        (2 * beKB) = (beHbar / (2 * beKB)) *
        ((2 / 3 : ℝ) * beAlpha ^ 3 * dE_nist_v ^ 2 * 0.4980 * (beHaJ / beHbar)) := by ring
    rw [hrew]; nlinarith only [hrat_hi, hAcorr_lo, hAcorr_hi]
  have hHa_pos : (0 : ℝ) < Ha9 := lt_trans (by norm_num) hHa_lo
  refine ⟨by linarith only [h2s_hi, h2p_lo], by linarith only [h2p_hi, h3s_lo],
    by linarith only [h3s_hi, h3p_lo], by linarith only [h3p_hi, h3d_lo],
    by rw [hcore]; linarith only [h3d_hi], by norm_num,
    by rw [hcore]; nlinarith only [h2s_hi, hHa_lo], by rw [hcore]; nlinarith only [h2s_lo, hHa_hi],
    by rw [hcore]; nlinarith only [h2s3_hi, hHa_lo], by rw [hcore]; nlinarith only [h2s3_lo, h2s3_hi, hHa_lo, hHa_hi],
    ⟨by rw [hcore]; linarith only [h2s_hi], by rw [hcore]; linarith only [h2s_lo]⟩,
    ⟨by rw [hcore]; linarith only [h2p_hi], by rw [hcore]; linarith only [h2p_lo]⟩,
    ⟨by rw [hcore]; linarith only [h3s_hi], by rw [hcore]; linarith only [h3s_lo]⟩,
    ⟨by rw [hcore]; linarith only [h3p_hi], by rw [hcore]; linarith only [h3p_lo]⟩,
    ⟨by rw [hcore]; linarith only [h3d_hi], by rw [hcore]; linarith only [h3d_lo]⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by norm_num, by norm_num, hf_lo, hf_hi, ?_, ?_, ?_, ?_, hTD_lo, hTD_hi⟩
  · rw [lt_div_iff₀ (mul_pos (by linarith only [h2p_lo, h2s_hi]) hHa_pos)]
    nlinarith only [h2p_hi, h2s_lo, hHa_hi, hhc_lo]
  · rw [div_lt_iff₀ (mul_pos (by linarith only [h2p_lo, h2s_hi]) hHa_pos)]
    nlinarith only [h2p_lo, h2s_hi, hHa_lo, hhc_hi]
  · rw [lt_div_iff₀ (mul_pos (by linarith only [h3p_lo, h2s_hi]) hHa_pos)]
    nlinarith only [h3p_hi, h2s_lo, hHa_hi, hhc_lo]
  · rw [div_lt_iff₀ (mul_pos (by linarith only [h3p_lo, h2s_hi]) hHa_pos)]
    nlinarith only [h3p_lo, h2s_hi, hHa_lo, hhc_hi]
  · rw [lt_div_iff₀ (mul_pos (by linarith only [h3s_lo, h2p_hi]) hHa_pos)]
    nlinarith only [h3s_hi, h2p_lo, hHa_hi, hhc_lo]
  · rw [div_lt_iff₀ (mul_pos (by linarith only [h3s_lo, h2p_hi]) hHa_pos)]
    nlinarith only [h3s_lo, h2p_hi, hHa_lo, hhc_hi]
  · rw [lt_div_iff₀ (mul_pos (by linarith only [h3d_lo, h2p_hi]) hHa_pos)]
    nlinarith only [h3d_hi, h2p_lo, hHa_hi, hhc_lo]
  · rw [div_lt_iff₀ (mul_pos (by linarith only [h3d_lo, h2p_hi]) hHa_pos)]
    nlinarith only [h3d_lo, h2p_hi, hHa_lo, hhc_hi]
  · rw [lt_div_iff₀ hAdst_pos]; linarith only [hAdst_hi]
  · rw [div_lt_iff₀ hAdst_pos]; linarith only [hAdst_lo]
  · rw [lt_div_iff₀ hAcorr_pos]; linarith only [hAcorr_hi]
  · rw [div_lt_iff₀ hAcorr_pos]; linarith only [hAcorr_lo]

end DoubleSpacetimeTheory
