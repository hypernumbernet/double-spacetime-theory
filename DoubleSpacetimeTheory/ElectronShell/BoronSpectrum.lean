import DoubleSpacetimeTheory.ElectronShell.Boron
import DoubleSpacetimeTheory.ElectronShell.LithiumExtended

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Boron ionic spectra in DST: correlated Hylleraas `B³⁺` core, `B IV` excited
# para/ortho spectrum, `B III` (`B²⁺`) alkali-like spectrum & UHF hyperfine polarization,
# and `B II` (`B⁺`) `2×2` `{2s², 2p²}` CI, singlet–triplet spectrum, & dipole interference

This module extends `DoubleSpacetimeTheory.ElectronShell.Boron` with:
1. Exact rational 1-, 3-, and 6-term Hylleraas moments (`bHyll3*`, `bHyll6*`) for the closed
   `B³⁺` (`1s² ¹S₀`) core, virial energies, angular anti-correlation `⟨r₁ · r₂⟩ < 0`, positive
   mass polarization `⟨p₁ · p₂⟩ > 0`, `I₄(¹¹B)`, `¹¹B–¹⁰B` isotope shift, and sub-20 pm core radius.
2. Complete `B IV` (`B³⁺`) excited para/ortho spectrum (`2³S, 2¹S, 2³P, 2¹P`), exact first-order
   Slater integrals and zero-parameter rational energies, strict level ordering, UV/soft-X-ray
   wavelengths (`280.8 nm`, `6.028 nm`), and electric-dipole metastability.
3. Exact rational Slater evaluation of alkali-like `B III` (`B²⁺`, `1s² nl`) on the unified
   `a = 75/16` core: 2- and 3-parameter `2s` ground states, `I₄/I₃` shell cliff, `2p, 3s, 3p, 3d`
   terms, strict ordering, Ritz quantum defects (`Z_eff = 3`), UV doublet (`212.6 nm`) and VUV
   lines, `2²P` radiative lifetime (`5.45 ns`), and `¹¹B²⁺` UHF core spin polarization
   (`E_UHF < E_RHF`, `7.37–8.09 GHz`).
4. Exact rational Slater evaluation of beryllium-like `B II` (`B⁺`, `1s² 2s²`): single determinant
   and `2×2` `{2s², 2p²}` CI (`8.45%` `2p²` weight, `1.554 eV` static correlation, `I₂^CI = 25.055 eV`),
   singlet–triplet excited spectrum (`2³P, 2¹P, 3³S, 3¹S`, `2s2p–2p3d` CI), and destructive CI
   dipole interference (`36%` squared amplitude suppression, `f: 1.800 → 0.979–1.152`, `τ = 0.836 ns`).
-/

open Real MeasureTheory

namespace DoubleSpacetimeTheory

/-! ### 1. Correlated Hylleraas `B³⁺` (`1s² ¹S₀`) ground state (`Z = 5`) -/

/-- Potential weight `-4 Z s u + (s² - t²)` at `Z = 5` (`-20 s u + s² - t²`). -/
def wPotB : HyllPoly := [(-20, 1, 0, 1), (1, 2, 0, 0), (-1, 0, 2, 0)]

def bHyllCoeffs3 : List ℚ := [1, 55 / 1000, 10 / 1000]
def bHyllCoeffs6 : List ℚ :=
  [1, 76 / 1000, 10 / 1000, -18 / 1000, 3 / 1000, -5 / 1000]

/-- Shared canonical Hylleraas `B³⁺` core values (certified by the exact rational theorems below
and reused across `BoronNeutral` and `BoronResponse`). -/
abbrev bCoreExpQ : ℚ := 75 / 16
noncomputable abbrev bCoreEnergy : ℝ := -(5625 / 256 : ℝ)

noncomputable abbrev bHyll3S : ℝ := 41439 / 32000
noncomputable abbrev bHyll3T : ℝ := 195279 / 160000
noncomputable abbrev bHyll3V : ℝ := -7552633 / 640000
noncomputable abbrev bHyll3MP : ℝ := 5709 / 160000
noncomputable abbrev bHyll3k : ℝ := -bHyll3V / (2 * bHyll3T)
noncomputable abbrev bHyll3E : ℝ := -(bHyll3V ^ 2) / (4 * bHyll3T * bHyll3S)
noncomputable abbrev bHyll3mpAu : ℝ := bHyll3k ^ 2 * bHyll3MP / bHyll3S
noncomputable abbrev bHyll3r2 : ℝ := (343923 / 40000 : ℝ) / (bHyll3S * bHyll3k ^ 2)
noncomputable abbrev bHyll3u2 : ℝ := (2833587 / 320000 : ℝ) / (bHyll3S * bHyll3k ^ 2)
noncomputable abbrev bHyll3s1 : ℝ := (260039 / 64000 : ℝ) / (bHyll3S * bHyll3k)
noncomputable abbrev bHyll3b1 : ℝ := (2669181 / 320000 : ℝ) / (bHyll3S * 3 * bHyll3k ^ 2)
noncomputable abbrev bHyll3b2 : ℝ := (14319219 / 320000 : ℝ) / (bHyll3S * 6 * bHyll3k ^ 3)

noncomputable abbrev bHyll6S : ℝ := 159951 / 125000
noncomputable abbrev bHyll6T : ℝ := 604963 / 500000
noncomputable abbrev bHyll6V : ℝ := -37377103 / 3200000
noncomputable abbrev bHyll6MP : ℝ := 32953 / 1000000
noncomputable abbrev bHyll6k : ℝ := -bHyll6V / (2 * bHyll6T)
noncomputable abbrev bHyll6E : ℝ := -(bHyll6V ^ 2) / (4 * bHyll6T * bHyll6S)
noncomputable abbrev bHyll6mpAu : ℝ := bHyll6k ^ 2 * bHyll6MP / bHyll6S
noncomputable abbrev bHyll6r2 : ℝ := (67747809 / 8000000 : ℝ) / (bHyll6S * bHyll6k ^ 2)
noncomputable abbrev bHyll6u2 : ℝ := (17352159 / 2000000 : ℝ) / (bHyll6S * bHyll6k ^ 2)
noncomputable abbrev bHyll6s1 : ℝ := (3207367 / 800000 : ℝ) / (bHyll6S * bHyll6k)
noncomputable abbrev bHyll6b1 : ℝ := (33043491 / 4000000 : ℝ) / (bHyll6S * 3 * bHyll6k ^ 2)
noncomputable abbrev bHyll6b2 : ℝ := (70782573 / 1600000 : ℝ) / (bHyll6S * 6 * bHyll6k ^ 3)

/-- Exact 1-term screened monopole singlet of `B³⁺` (`Z = 5`):
`ζ_* = 75/16`, `E₁ = -5625/256 Ha`, `⟨r₁² + r₂²⟩ = 512/1875 a₀²`. -/
theorem boron_ion_hylleraas_1term_exact :
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wVol) = 1 ∧
    hyllQuadForm hyllBasis1 [1] hyllKinEntry = 1 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wPotB) = -75 / 8 ∧
    hyllQuadForm hyllBasis1 [1] hyllMPEntry = 0 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wR2) = 6 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wU2) = 6 ∧
    (5 : ℚ) - 5 / 16 = 75 / 16 ∧
    -((5 : ℚ) - 5 / 16) ^ 2 = -5625 / 256 ∧
    (6 : ℚ) / (75 / 16) ^ 2 = 512 / 1875 := by
  decide +kernel

/-- Exact rational 3-term Hylleraas (`1, u, t²`) expectation values for `B³⁺` (`Z = 5`)
at `c = (1, 55/1000, 10/1000)`. -/
theorem boron_ion_hylleraas_3term_exact :
    hyllQuadForm hyllBasis3 bHyllCoeffs3 (hyllWeightedEntry wVol) = 41439 / 32000 ∧
    hyllQuadForm hyllBasis3 bHyllCoeffs3 hyllKinEntry = 195279 / 160000 ∧
    hyllQuadForm hyllBasis3 bHyllCoeffs3 (hyllWeightedEntry wPotB) = -7552633 / 640000 ∧
    hyllQuadForm hyllBasis3 bHyllCoeffs3 hyllMPEntry = 5709 / 160000 ∧
    hyllQuadForm hyllBasis3 bHyllCoeffs3 (hyllWeightedEntry wR2) = 343923 / 40000 ∧
    hyllQuadForm hyllBasis3 bHyllCoeffs3 (hyllWeightedEntry wU2) = 2833587 / 320000 ∧
    hyllQuadForm hyllBasis3 bHyllCoeffs3 (hyllWeightedEntry wS1) = 260039 / 64000 ∧
    hyllQuadForm hyllBasis3 bHyllCoeffs3 (hyllWeightedEntry wB1) = 2669181 / 320000 ∧
    hyllQuadForm hyllBasis3 bHyllCoeffs3 (hyllWeightedEntry wB2) = 14319219 / 320000 := by
  decide +kernel

/-- Exact rational 6-term Hylleraas (`1, u, t², s, s², u²`) expectation values for `B³⁺` (`Z = 5`)
at `c = (1, 76/1000, 10/1000, -18/1000, 3/1000, -5/1000)`. -/
theorem boron_ion_hylleraas_6term_exact :
    hyllQuadForm hyllBasis6 bHyllCoeffs6 (hyllWeightedEntry wVol) = 159951 / 125000 ∧
    hyllQuadForm hyllBasis6 bHyllCoeffs6 hyllKinEntry = 604963 / 500000 ∧
    hyllQuadForm hyllBasis6 bHyllCoeffs6 (hyllWeightedEntry wPotB) = -37377103 / 3200000 ∧
    hyllQuadForm hyllBasis6 bHyllCoeffs6 hyllMPEntry = 32953 / 1000000 ∧
    hyllQuadForm hyllBasis6 bHyllCoeffs6 (hyllWeightedEntry wR2) = 67747809 / 8000000 ∧
    hyllQuadForm hyllBasis6 bHyllCoeffs6 (hyllWeightedEntry wU2) = 17352159 / 2000000 ∧
    hyllQuadForm hyllBasis6 bHyllCoeffs6 (hyllWeightedEntry wS1) = 3207367 / 800000 ∧
    hyllQuadForm hyllBasis6 bHyllCoeffs6 (hyllWeightedEntry wB1) = 33043491 / 4000000 ∧
    hyllQuadForm hyllBasis6 bHyllCoeffs6 (hyllWeightedEntry wB2) = 70782573 / 1600000 := by
  decide +kernel

/-- Virial-optimized Rayleigh–Ritz energies, correlation moments, mass-polarization shifts,
fourth ionization energies, `¹¹B³⁺ – ¹⁰B³⁺` isotope shift (NMS + SMS), and sub-20 pm rms core
radius of `B³⁺`. -/
theorem boron_ion_hylleraas_ground_brackets :
    let r2_1 : ℝ := 512 / 1875
    let r1r2_3 : ℝ := (bHyll3r2 - bHyll3u2) / 2
    let r1r2_6 : ℝ := (bHyll6r2 - bHyll6u2) / 2
    let E1_11 : ℝ := bCoreEnergy * bHa11
    let dEmp3_11 : ℝ := bHyll3mpAu * (bMe / bM11) * bHaInf
    let E3_11 : ℝ := bHyll3E * bHa11 + dEmp3_11
    let dEmp11 : ℝ := bHyll6mpAu * (bMe / bM11) * bHaInf
    let dEmp10 : ℝ := bHyll6mpAu * (bMe / bM10) * bHaInf
    let E6_11 : ℝ := bHyll6E * bHa11 + dEmp11
    let E6_10 : ℝ := bHyll6E * bHa10 + dEmp10
    let I4_1 : ℝ := -E1_11 - (25 / 2 : ℝ) * bHa11
    let I4_3 : ℝ := -E3_11 - (25 / 2 : ℝ) * bHa11
    let I4_11 : ℝ := -E6_11 - (25 / 2 : ℝ) * bHa11
    let I4_10 : ℝ := -E6_10 - (25 / 2 : ℝ) * bHa10
    let nms6 : ℝ := (-bHyll6E - (25 / 2 : ℝ)) * (bHa11 - bHa10)
    let sms6 : ℝ := dEmp10 - dEmp11
    0.2730 < r2_1 ∧ r2_1 < 0.2731 ∧
      (-597.877 : ℝ) < E1_11 ∧ E1_11 < -597.876 ∧
      257.751 < I4_1 ∧ I4_1 < 257.752 ∧
      (-22.02836 : ℝ) < bHyll3E ∧ bHyll3E < -22.02835 ∧
      4.834 < bHyll3k ∧ bHyll3k < 4.835 ∧
      0.2840 < bHyll3r2 ∧ bHyll3r2 < 0.2841 ∧
      (-0.0043 : ℝ) < r1r2_3 ∧ r1r2_3 < -0.0042 ∧
      0.000873 < dEmp3_11 ∧ dEmp3_11 < 0.000874 ∧
      (-599.392 : ℝ) < E3_11 ∧ E3_11 < -599.391 ∧
      259.265 < I4_3 ∧ I4_3 < 259.267 ∧
      (-22.03006 : ℝ) < bHyll6E ∧ bHyll6E < -22.03005 ∧
      bHyll6E < bHyll3E ∧ bHyll3E < bCoreEnergy ∧
      4.826 < bHyll6k ∧ bHyll6k < 4.827 ∧
      0.2840 < bHyll6r2 ∧ bHyll6r2 < 0.2841 ∧
      (-0.0035 : ℝ) < r1r2_6 ∧ r1r2_6 < -0.0034 ∧
      0.599 < bHyll6mpAu ∧ bHyll6mpAu < 0.601 ∧
      0.000813 < dEmp11 ∧ dEmp11 < 0.000815 ∧
      0.000894 < dEmp10 ∧ dEmp10 < 0.000896 ∧
      (-599.438 : ℝ) < E6_11 ∧ E6_11 < -599.437 ∧
      259.312 < I4_11 ∧ I4_11 < 259.313 ∧
      0.001286 < nms6 ∧ nms6 < 0.001287 ∧
      0.000080 < sms6 ∧ sms6 < 0.000082 ∧
      0.001366 < I4_11 - I4_10 ∧ I4_11 - I4_10 < 0.001368 ∧
      19.94 ^ 2 < (bHyll6r2 / 2) * (bA0 * 1e12) ^ 2 ∧
      (bHyll6r2 / 2) * (bA0 * 1e12) ^ 2 < 19.95 ^ 2 := by
  dsimp only
  norm_num

/-! ### 2. Excited para–ortho spectrum and metastability of `B IV` (`B³⁺`) -/

def bIon1s2sEnergy (a b : ℚ) (singlet : Bool) : ℚ :=
  let h1 := radOneElec (liIonOrb1s a) 0 5
  let h2 := radOneElec (liIonOrb2s a b) 0 5
  let J := liIon1s2sJ a b
  let K := liIon1s2sK a b
  if singlet then h1 + h2 + J + K else h1 + h2 + J - K

def bIon1s2pEnergy (a b : ℚ) (singlet : Bool) : ℚ :=
  let h1 := radOneElec (liIonOrb1s a) 0 5
  let h2 := radOneElec (liIonOrb2p b) 1 5
  let J := liIon1s2pJ a b
  let K := liIon1s2pK a b
  if singlet then h1 + h2 + J + K else h1 + h2 + J - K

def bIon21SH11 : ℚ :=
  let R1 := liIonOrb1s 5
  2 * radOneElec R1 0 5 + radJ R1 R1

def bIon21SH22 : ℚ := bIon1s2sEnergy 5 (41 / 20) true

def bIon21SH12Sq : ℚ :=
  let R1 := liIonOrb1s 5
  let R2 := liIonOrb2s 5 (41 / 20)
  2 * (slaterRk (radMul R1 R1) (radMul R1 R2) 0 ^ 2) / (radNormSq R1 ^ 3 * radNormSq R2)

/-- Exact first-order unscreened `Z = 5` Slater integrals (`85/81`, `80/729`, `295/243`,
`560/6561`) and zero-parameter inner/outer screened `1s(5) 2p(4)` rational energies of `B³⁺`. -/
theorem boron_iv_first_order_and_zero_param :
    radOverlap (liIonOrb1s 5) (liIonOrb2s 5 (5 / 2)) = 0 ∧
    liIon1s2sJ 5 (5 / 2) = 85 / 81 ∧
    liIon1s2sK 5 (5 / 2) = 80 / 729 ∧
    liIon1s2pJ 5 5 = 295 / 243 ∧
    liIon1s2pK 5 5 = 560 / 6561 ∧
    bIon1s2pEnergy 5 4 false = -10278887 / 705894 ∧
    bIon1s2pEnergy 5 4 true = -10214887 / 705894 := by
  decide +kernel

/-- Exact rational variational witnesses for the four lowest excited states of `B IV` (`B³⁺`). -/
theorem boron_iv_excited_variational_exact :
    radOverlap (liIonOrb1s 5) (liIonOrb2s 5 (9 / 4)) = 0 ∧
    radOverlap (liIonOrb1s 5) (liIonOrb2s 5 (41 / 20)) = 0 ∧
    (-14.72903 : ℚ) < bIon1s2sEnergy 5 (9 / 4) false ∧
    bIon1s2sEnergy 5 (9 / 4) false < -14.72902 ∧
    bIon21SH11 = -175 / 8 ∧
    (-14.59867 : ℚ) < bIon21SH22 ∧ bIon21SH22 < -14.59866 ∧
    (0.21067 : ℚ) < bIon21SH12Sq ∧ bIon21SH12Sq < 0.21068 ∧
    (-14.56675 : ℚ) < bIon1s2pEnergy 5 (21 / 5) false ∧
    bIon1s2pEnergy 5 (21 / 5) false < -14.56674 ∧
    (-14.47149 : ℚ) < bIon1s2pEnergy 5 (39 / 10) true ∧
    bIon1s2pEnergy 5 (39 / 10) true < -14.47148 := by
  decide +kernel

/-- Strict `B IV` (`B³⁺`) para/ortho level ordering and UV / soft-X-ray wavelengths. -/
theorem boron_iv_spectrum_ordering_and_wavelengths :
    let E_11S : ℝ := bHyll6E
    let E_23S : ℝ := (bIon1s2sEnergy 5 (9 / 4) false : ℝ)
    let H11 : ℝ := (bIon21SH11 : ℝ)
    let H22 : ℝ := (bIon21SH22 : ℝ)
    let H12sq : ℝ := (bIon21SH12Sq : ℝ)
    let E_21S : ℝ := (H11 + H22 + Real.sqrt ((H11 - H22) ^ 2 + 4 * H12sq)) / 2
    let E_23P : ℝ := (bIon1s2pEnergy 5 (21 / 5) false : ℝ)
    let E_21P : ℝ := (bIon1s2pEnergy 5 (39 / 10) true : ℝ)
    let E_thr : ℝ := -(25 / 2 : ℝ)
    let lam_uv : ℝ := bHcNm / ((E_23P - E_23S) * bHa11)
    let lam_xuv : ℝ := bHcNm / ((E_21P - E_11S) * bHa11)
    (-14.5699 : ℝ) < E_21S ∧ E_21S < -14.5698 ∧
      E_11S < E_23S ∧ E_23S < E_21S ∧ E_21S < E_23P ∧ E_23P < E_21P ∧ E_21P < E_thr ∧ E_thr < 0 ∧
      280.7 < lam_uv ∧ lam_uv < 280.9 ∧
      6.027 < lam_xuv ∧ lam_xuv < 6.029 := by
  dsimp only
  obtain ⟨_, _, h23S_lo_q, h23S_hi_q, hH11_q, hH22_lo_q, hH22_hi_q, h12_lo_q, h12_hi_q,
      h23P_lo_q, h23P_hi_q, h21P_lo_q, h21P_hi_q⟩ := boron_iv_excited_variational_exact
  have h23S_lo := rat_lt_realCast (x := (-14.72903 : ℝ)) (by norm_num) h23S_lo_q
  have h23S_hi := realCast_lt_rat h23S_hi_q (x := (-14.72902 : ℝ)) (by norm_num)
  have hH11 : (bIon21SH11 : ℝ) = -175 / 8 := by exact_mod_cast hH11_q
  have hH22_lo := rat_lt_realCast (x := (-14.59867 : ℝ)) (by norm_num) hH22_lo_q
  have hH22_hi := realCast_lt_rat hH22_hi_q (x := (-14.59866 : ℝ)) (by norm_num)
  have h12_lo := rat_lt_realCast (x := (0.21067 : ℝ)) (by norm_num) h12_lo_q
  have h12_hi := realCast_lt_rat h12_hi_q (x := (0.21068 : ℝ)) (by norm_num)
  have h23P_lo := rat_lt_realCast (x := (-14.56675 : ℝ)) (by norm_num) h23P_lo_q
  have h23P_hi := realCast_lt_rat h23P_hi_q (x := (-14.56674 : ℝ)) (by norm_num)
  have h21P_lo := rat_lt_realCast (x := (-14.47149 : ℝ)) (by norm_num) h21P_lo_q
  have h21P_hi := realCast_lt_rat h21P_hi_q (x := (-14.47148 : ℝ)) (by norm_num)
  have h11S_lo : (-22.03006 : ℝ) < bHyll6E := by norm_num
  have h11S_hi : bHyll6E < (-22.03005 : ℝ) := by norm_num
  set disc := ((bIon21SH11 : ℝ) - (bIon21SH22 : ℝ)) ^ 2 + 4 * (bIon21SH12Sq : ℝ)
  have hd1 : (-7.27635 : ℝ) < (bIon21SH11 : ℝ) - (bIon21SH22 : ℝ) := by linarith
  have hd2 : (bIon21SH11 : ℝ) - (bIon21SH22 : ℝ) < -7.27632 := by linarith
  have hsqrt_lo : (7.33399 : ℝ) < Real.sqrt disc :=
    lt_sqrt_of_sq_lt (by norm_num) (by dsimp only [disc]; nlinarith only [hd1, hd2, h12_lo])
  have hsqrt_hi : Real.sqrt disc < (7.33405 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by dsimp only [disc]; nlinarith only [hd1, hd2, h12_hi])
  have h21S_lo : (-14.5699 : ℝ) < ((bIon21SH11 : ℝ) + (bIon21SH22 : ℝ) + Real.sqrt disc) / 2 := by
    linarith only [hH11, hH22_lo, hsqrt_lo]
  have h21S_hi : ((bIon21SH11 : ℝ) + (bIon21SH22 : ℝ) + Real.sqrt disc) / 2 < (-14.5698 : ℝ) := by
    linarith only [hH11, hH22_hi, hsqrt_hi]
  have hlam_uv := bWavelength_bounds
    (dE := (bIon1s2pEnergy 5 (21 / 5) false : ℝ) - (bIon1s2sEnergy 5 (9 / 4) false : ℝ))
    (dE_lo := 0.16227) (dE_hi := 0.16229)
    (lam_lo := 280.7) (lam_hi := 280.9) (by norm_num) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num)
  have hlam_xuv := bWavelength_bounds
    (dE := (bIon1s2pEnergy 5 (39 / 10) true : ℝ) - bHyll6E)
    (dE_lo := 7.55856) (dE_hi := 7.55858)
    (lam_lo := 6.027) (lam_hi := 6.029) (by norm_num) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h21S_lo, h21S_hi, by linarith, by linarith, by linarith, by linarith, by linarith,
    by norm_num, hlam_uv.1, hlam_uv.2, hlam_xuv.1, hlam_xuv.2⟩

/-- Algebraic electric-dipole metastability of both `B³⁺ 2³S₁` and `B³⁺ 2¹S₀`. -/
theorem boron_iv_metastability (Ψ : TwoSpinor) (hΨ : Ψ.transpose = Ψ) :
    (sphereIntegral (fun x _y _z => x ^ 1 * _y ^ 0 * _z ^ 0) = 0 ∧
     sphereIntegral (fun _x y _z => _x ^ 0 * y ^ 1 * _z ^ 0) = 0 ∧
     sphereIntegral (fun _x _y z => _x ^ 0 * _y ^ 0 * z ^ 1) = 0) ∧
    spinOverlap singlet Ψ = 0 ∧
    (0 < sphereIntegral (fun x _ _ => x ^ 2) ∧
     0 < sphereIntegral (fun _ y _ => y ^ 2) ∧
     0 < sphereIntegral (fun _ _ z => z ^ 2)) :=
  lithium_ii_metastability Ψ hΨ

/-! ### 3. Alkali-like `B III` (`B²⁺`, `1s² nl`) on the unified `a = 75/16` core -/

def bOrb1s : RadPoly := [(1, 0, bCoreExpQ)]

/-- Unified frozen-core energy `E_core = 2 h_1s + J_1s1s = -5625/256 Ha` at `a = 75/16`. -/
def bFrozenCoreQ : ℚ :=
  2 * radOneElec bOrb1s 0 5 + radJ bOrb1s bOrb1s

/-- Effective one-electron valence energy `h_nl + 2 J(1s, nl) - K_l(1s, nl)` on `1s(75/16)²`. -/
def bValEffH (R : RadPoly) (l : ℕ) : ℚ :=
  radOneElec R l 5 + 2 * radJ bOrb1s R - radK bOrb1s R l

/-- Exact three-electron single-determinant energy `E(1s² nl) = 2 h₁ + h₂ + J₁₁ + 2 J₁₂ - K₁₂`
at nuclear charge `Z = 5`. -/
def bDetEnergy (R1 R2 : RadPoly) (l : ℕ) : ℚ :=
  2 * radOneElec R1 0 5 + radOneElec R2 l 5 + radJ R1 R1 + 2 * radJ R1 R2 - radK R1 R2 l

def bOrb2sIII : RadPoly := wilsonOrb2s bCoreExpQ (38 / 25)

def bOrb2sIII3p : RadPoly :=
  let b : ℚ := 33 / 20
  let d : ℚ := 18 / 5
  let c := radOverlap bOrb1s [(1, 1, b)] / radOverlap bOrb1s [(1, 0, d)]
  [(1, 1, b), (-c, 0, d)]

def bOrb2pIII : RadPoly := [(1, 1, 159 / 100)]

def bOrb3pIII : RadPoly :=
  let raw : RadPoly := [(1, 2, 91 / 100)]
  let s := radOverlap bOrb2pIII raw / radNormSq bOrb2pIII
  raw ++ bOrb2pIII.map (fun (c, n, a) => (-s * c, n, a))

def bOrb3dIII : RadPoly := [(1, 2, 1)]

def bOrb3sIII : RadPoly :=
  let raw : RadPoly := [(1, 2, 93 / 100)]
  let s1 := radOverlap bOrb1s raw / radNormSq bOrb1s
  let s2 := radOverlap bOrb2sIII raw / radNormSq bOrb2sIII
  raw ++ bOrb1s.map (fun (c, n, a) => (-s1 * c, n, a)) ++
    bOrb2sIII.map (fun (c, n, a) => (-s2 * c, n, a))

/-- Exact rational verification of orthogonality, core/valence moments, dipole matrix element,
and single-determinant energies for `B III` (`B²⁺`: `2s`, 3-param `2s`, `2p`, `3p`, `3d`) on
the unified `1s(75/16)²` core. -/
theorem boron_iii_slater_main :
    bFrozenCoreQ = -5625 / 256 ∧
    radOverlap bOrb1s bOrb2sIII = 0 ∧
    radOverlap bOrb1s bOrb2sIII3p = 0 ∧
    radOverlap bOrb2pIII bOrb3pIII = 0 ∧
    (-23.34972 : ℚ) < bDetEnergy bOrb1s bOrb2sIII 0 ∧
    bDetEnergy bOrb1s bOrb2sIII 0 < -23.34971 ∧
    (-23.36165 : ℚ) < bDetEnergy bOrb1s bOrb2sIII3p 0 ∧
    bDetEnergy bOrb1s bOrb2sIII3p 0 < -23.36164 ∧
    (-23.13536 : ℚ) < bDetEnergy bOrb1s bOrb2pIII 1 ∧
    bDetEnergy bOrb1s bOrb2pIII 1 < -23.13535 ∧
    (-22.48418 : ℚ) < bDetEnergy bOrb1s bOrb3pIII 1 ∧
    bDetEnergy bOrb1s bOrb3pIII 1 < -22.48417 ∧
    (-22.47285 : ℚ) < bDetEnergy bOrb1s bOrb3dIII 2 ∧
    bDetEnergy bOrb1s bOrb3dIII 2 < -22.47284 ∧
    radMoment bOrb1s 1 = 8 / 25 ∧
    (1.697 : ℚ) < radMoment bOrb2sIII 1 ∧ radMoment bOrb2sIII 1 < 1.698 ∧
    (3.430 : ℚ) < radMoment bOrb2sIII 2 ∧ radMoment bOrb2sIII 2 < 3.431 ∧
    (2.611 : ℚ) < radDipoleSq bOrb2sIII bOrb2pIII ∧
    radDipoleSq bOrb2sIII bOrb2pIII < 2.612 := by
  decide +kernel

/-- Exact rational verification of `B III` `3s_⊥` orthogonality against both `1s(75/16)` and
`2s_⊥(38/25)` and its single-determinant energy window. -/
theorem boron_iii_slater_3s :
    radOverlap bOrb1s bOrb3sIII = 0 ∧
    radOverlap bOrb2sIII bOrb3sIII = 0 ∧
    (-22.53490 : ℚ) < bDetEnergy bOrb1s bOrb3sIII 0 ∧
    bDetEnergy bOrb1s bOrb3sIII 0 < -22.53489 := by
  decide +kernel

/-- Shared certified `B III` (`B²⁺`) `2²S → 2²P` transition interval and single-determinant
oscillator strength, reused in `BoronResponse` for `α_d(B²⁺)`. -/
noncomputable abbrev bIII_dE_2p2s : ℝ :=
  (bDetEnergy bOrb1s bOrb2pIII 1 : ℝ) - (bDetEnergy bOrb1s bOrb2sIII 0 : ℝ)

noncomputable abbrev bIII_f_dst : ℝ :=
  (2 / 3 : ℝ) * bIII_dE_2p2s * (radDipoleSq bOrb2sIII bOrb2pIII : ℝ)

lemma bIII_2s_bounds :
    (-23.34972 : ℝ) < (bDetEnergy bOrb1s bOrb2sIII 0 : ℝ) ∧
      (bDetEnergy bOrb1s bOrb2sIII 0 : ℝ) < -23.34971 := by
  obtain ⟨_, _, _, _, hlo, hhi, _⟩ := boron_iii_slater_main
  exact ⟨rat_lt_realCast (by norm_num) hlo, realCast_lt_rat hhi (by norm_num)⟩

lemma bIII_2p2s_and_f_bounds :
    (0.21435 : ℝ) < bIII_dE_2p2s ∧ bIII_dE_2p2s < 0.21437 ∧
      0.373 < bIII_f_dst ∧ bIII_f_dst < 0.374 := by
  obtain ⟨_, _, _, _, h2s_lo_q, h2s_hi_q, _, _, h2p_lo_q, h2p_hi_q, _, _, _, _, _, _, _, _, _,
      hd2_lo_q, hd2_hi_q⟩ := boron_iii_slater_main
  have h2s_lo := rat_lt_realCast (x := (-23.34972 : ℝ)) (by norm_num) h2s_lo_q
  have h2s_hi := realCast_lt_rat h2s_hi_q (x := (-23.34971 : ℝ)) (by norm_num)
  have h2p_lo := rat_lt_realCast (x := (-23.13536 : ℝ)) (by norm_num) h2p_lo_q
  have h2p_hi := realCast_lt_rat h2p_hi_q (x := (-23.13535 : ℝ)) (by norm_num)
  have hd2_lo := rat_lt_realCast (x := (2.611 : ℝ)) (by norm_num) hd2_lo_q
  have hd2_hi := realCast_lt_rat hd2_hi_q (x := (2.612 : ℝ)) (by norm_num)
  have hd_lo : (0.21435 : ℝ) < bIII_dE_2p2s := by dsimp only [bIII_dE_2p2s]; linarith
  have hd_hi : bIII_dE_2p2s < (0.21437 : ℝ) := by dsimp only [bIII_dE_2p2s]; linarith
  exact ⟨hd_lo, hd_hi, by dsimp only [bIII_f_dst]; nlinarith, by dsimp only [bIII_f_dst]; nlinarith⟩

/-- Strict `B III` alkali-like term ordering, third ionization energy (`I₃`), `I₄/I₃` shell cliff,
Ritz quantum defects (`Z_eff = 3`), UV doublet (`212.6 nm`) & VUV wavelengths, `2²P` Dirac
fine-structure scale, and `2²P → 2²S` radiative lifetime (`5.45 ns`). -/
theorem boron_iii_ordering_wavelengths_and_lifetime :
    let E_2s : ℝ := (bDetEnergy bOrb1s bOrb2sIII 0 : ℝ)
    let E_2s3 : ℝ := (bDetEnergy bOrb1s bOrb2sIII3p 0 : ℝ)
    let E_2p : ℝ := (bDetEnergy bOrb1s bOrb2pIII 1 : ℝ)
    let E_3s : ℝ := (bDetEnergy bOrb1s bOrb3sIII 0 : ℝ)
    let E_3p : ℝ := (bDetEnergy bOrb1s bOrb3pIII 1 : ℝ)
    let E_3d : ℝ := (bDetEnergy bOrb1s bOrb3dIII 2 : ℝ)
    let T_2s : ℝ := bCoreEnergy - E_2s
    let T_2p : ℝ := bCoreEnergy - E_2p
    let T_3s : ℝ := bCoreEnergy - E_3s
    let T_3p : ℝ := bCoreEnergy - E_3p
    let T_3d : ℝ := bCoreEnergy - E_3d
    let I3_2p : ℝ := T_2s * bHa11
    let I3_3p : ℝ := (bCoreEnergy - E_2s3) * bHa11
    let I4_1 : ℝ := (-bCoreEnergy - (25 / 2 : ℝ)) * bHa11
    let A_dst : ℝ := bRadRatePref * bIII_dE_2p2s ^ 2 * bIII_f_dst
    let Ry11_cm : ℝ := bRy11 / bCmToEv
    let fs2p_hyd_cm : ℝ := (81 / 16 : ℝ) * bAlpha ^ 2 * Ry11_cm
    E_2s < E_2p ∧ E_2p < E_3s ∧ E_3s < E_3p ∧ E_3p < E_3d ∧ E_3d < bCoreEnergy ∧ bCoreEnergy < 0 ∧
      37.469 < I3_2p ∧ I3_2p < 37.471 ∧
      37.793 < I3_3p ∧ I3_3p < 37.795 ∧
      6.87 < I4_1 / I3_2p ∧ I4_1 / I3_2p < 6.89 ∧
      (9 / (2 - 0.191 : ℝ) ^ 2 < 2 * T_2s ∧ 2 * T_2s < 9 / (2 - 0.193 : ℝ) ^ 2) ∧
      (9 / (2 - 0.032 : ℝ) ^ 2 < 2 * T_2p ∧ 2 * T_2p < 9 / (2 - 0.034 : ℝ) ^ 2) ∧
      (9 / (3 - 0.170 : ℝ) ^ 2 < 2 * T_3s ∧ 2 * T_3s < 9 / (3 - 0.172 : ℝ) ^ 2) ∧
      (9 / (3 - 0.033 : ℝ) ^ 2 < 2 * T_3p ∧ 2 * T_3p < 9 / (3 - 0.035 : ℝ) ^ 2) ∧
      (9 / (3 : ℝ) ^ 2 < 2 * T_3d ∧ 2 * T_3d < 9 / (3 - 0.0007 : ℝ) ^ 2) ∧
      212.5 < bHcNm / ((E_2p - E_2s) * bHa11) ∧ bHcNm / ((E_2p - E_2s) * bHa11) < 212.6 ∧
      52.6 < bHcNm / ((E_3p - E_2s) * bHa11) ∧ bHcNm / ((E_3p - E_2s) * bHa11) < 52.7 ∧
      75.8 < bHcNm / ((E_3s - E_2p) * bHa11) ∧ bHcNm / ((E_3s - E_2p) * bHa11) < 76.0 ∧
      68.7 < bHcNm / ((E_3d - E_2p) * bHa11) ∧ bHcNm / ((E_3d - E_2p) * bHa11) < 68.9 ∧
      29.5 < fs2p_hyd_cm ∧ fs2p_hyd_cm < 29.6 ∧
      5.42e-9 < 1 / A_dst ∧ 1 / A_dst < 5.46e-9 := by
  dsimp only
  obtain ⟨_, _, _, _, h2s_lo_q, h2s_hi_q, h2s3_lo_q, h2s3_hi_q, h2p_lo_q, h2p_hi_q,
      h3p_lo_q, h3p_hi_q, h3d_lo_q, h3d_hi_q, _⟩ := boron_iii_slater_main
  obtain ⟨_, _, h3s_lo_q, h3s_hi_q⟩ := boron_iii_slater_3s
  have h2s_lo := rat_lt_realCast (x := (-23.34972 : ℝ)) (by norm_num) h2s_lo_q
  have h2s_hi := realCast_lt_rat h2s_hi_q (x := (-23.34971 : ℝ)) (by norm_num)
  have h2s3_lo := rat_lt_realCast (x := (-23.36165 : ℝ)) (by norm_num) h2s3_lo_q
  have h2s3_hi := realCast_lt_rat h2s3_hi_q (x := (-23.36164 : ℝ)) (by norm_num)
  have h2p_lo := rat_lt_realCast (x := (-23.13536 : ℝ)) (by norm_num) h2p_lo_q
  have h2p_hi := realCast_lt_rat h2p_hi_q (x := (-23.13535 : ℝ)) (by norm_num)
  have h3s_lo := rat_lt_realCast (x := (-22.53490 : ℝ)) (by norm_num) h3s_lo_q
  have h3s_hi := realCast_lt_rat h3s_hi_q (x := (-22.53489 : ℝ)) (by norm_num)
  have h3p_lo := rat_lt_realCast (x := (-22.48418 : ℝ)) (by norm_num) h3p_lo_q
  have h3p_hi := realCast_lt_rat h3p_hi_q (x := (-22.48417 : ℝ)) (by norm_num)
  have h3d_lo := rat_lt_realCast (x := (-22.47285 : ℝ)) (by norm_num) h3d_lo_q
  have h3d_hi := realCast_lt_rat h3d_hi_q (x := (-22.47284 : ℝ)) (by norm_num)
  obtain ⟨hHa_lo, hHa_hi⟩ := bHa11_bounds
  obtain ⟨hdE_lo, hdE_hi, hf_lo, hf_hi⟩ := bIII_2p2s_and_f_bounds
  obtain ⟨hP_lo, hP_hi⟩ := beRadRatePref_bounds
  have hcore_eq : bCoreEnergy = -(5625 / 256 : ℝ) := rfl
  have hT2s_lo : (1.37705 : ℝ) < bCoreEnergy - (bDetEnergy bOrb1s bOrb2sIII 0 : ℝ) := by
    linarith only [hcore_eq, h2s_hi]
  have hT2s_hi : bCoreEnergy - (bDetEnergy bOrb1s bOrb2sIII 0 : ℝ) < (1.37707 : ℝ) := by
    linarith only [hcore_eq, h2s_lo]
  have hT2s3_lo : (1.38898 : ℝ) < bCoreEnergy - (bDetEnergy bOrb1s bOrb2sIII3p 0 : ℝ) := by
    linarith only [hcore_eq, h2s3_hi]
  have hT2s3_hi : bCoreEnergy - (bDetEnergy bOrb1s bOrb2sIII3p 0 : ℝ) < (1.38900 : ℝ) := by
    linarith only [hcore_eq, h2s3_lo]
  have hI3_lo : (37.469 : ℝ) < (bCoreEnergy - (bDetEnergy bOrb1s bOrb2sIII 0 : ℝ)) * bHa11 := by
    nlinarith only [hT2s_lo, hHa_lo]
  have hI3_hi : (bCoreEnergy - (bDetEnergy bOrb1s bOrb2sIII 0 : ℝ)) * bHa11 < (37.471 : ℝ) := by
    nlinarith only [hT2s_lo, hT2s_hi, hHa_lo, hHa_hi]
  have hI4_lo : (257.750 : ℝ) < (-bCoreEnergy - (25 / 2 : ℝ)) * bHa11 := by norm_num
  have hI4_hi : (-bCoreEnergy - (25 / 2 : ℝ)) * bHa11 < (257.752 : ℝ) := by norm_num
  have hI3_pos : 0 < (bCoreEnergy - (bDetEnergy bOrb1s bOrb2sIII 0 : ℝ)) * bHa11 :=
    lt_trans (by norm_num) hI3_lo
  have hlam2p := bWavelength_bounds (dE := (bDetEnergy bOrb1s bOrb2pIII 1 : ℝ) - (bDetEnergy bOrb1s bOrb2sIII 0 : ℝ))
    (dE_lo := 0.21435) (dE_hi := 0.21437) (lam_lo := 212.5) (lam_hi := 212.6)
    (by norm_num) (by linarith only [h2s_hi, h2p_lo]) (by linarith only [h2s_lo, h2p_hi])
    (by norm_num) (by norm_num) (by norm_num)
  have hlam3p := bWavelength_bounds (dE := (bDetEnergy bOrb1s bOrb3pIII 1 : ℝ) - (bDetEnergy bOrb1s bOrb2sIII 0 : ℝ))
    (dE_lo := 0.86553) (dE_hi := 0.86555) (lam_lo := 52.6) (lam_hi := 52.7)
    (by norm_num) (by linarith only [h2s_hi, h3p_lo]) (by linarith only [h2s_lo, h3p_hi])
    (by norm_num) (by norm_num) (by norm_num)
  have hlam3s := bWavelength_bounds (dE := (bDetEnergy bOrb1s bOrb3sIII 0 : ℝ) - (bDetEnergy bOrb1s bOrb2pIII 1 : ℝ))
    (dE_lo := 0.60045) (dE_hi := 0.60047) (lam_lo := 75.8) (lam_hi := 76.0)
    (by norm_num) (by linarith only [h2p_hi, h3s_lo]) (by linarith only [h2p_lo, h3s_hi])
    (by norm_num) (by norm_num) (by norm_num)
  have hlam3d := bWavelength_bounds (dE := (bDetEnergy bOrb1s bOrb3dIII 2 : ℝ) - (bDetEnergy bOrb1s bOrb2pIII 1 : ℝ))
    (dE_lo := 0.66250) (dE_hi := 0.66252) (lam_lo := 68.7) (lam_hi := 68.9)
    (by norm_num) (by linarith only [h2p_hi, h3d_lo]) (by linarith only [h2p_lo, h3d_hi])
    (by norm_num) (by norm_num) (by norm_num)
  have hd2_lo : (0.21435 : ℝ) ^ 2 < bIII_dE_2p2s ^ 2 := by nlinarith only [hdE_lo]
  have hd2_hi : bIII_dE_2p2s ^ 2 < (0.21437 : ℝ) ^ 2 := by nlinarith only [hdE_lo, hdE_hi]
  have hPde_lo : (1.070e10 : ℝ) * (0.21435 : ℝ) ^ 2 < bRadRatePref * bIII_dE_2p2s ^ 2 := by
    nlinarith only [hP_lo, hd2_lo]
  have hPde_hi : bRadRatePref * bIII_dE_2p2s ^ 2 < (1.072e10 : ℝ) * (0.21437 : ℝ) ^ 2 := by
    nlinarith only [hP_lo, hP_hi, hd2_lo, hd2_hi]
  have hA_lo : (1.832e8 : ℝ) < bRadRatePref * bIII_dE_2p2s ^ 2 * bIII_f_dst := by
    nlinarith only [hPde_lo, hf_lo]
  have hA_hi : bRadRatePref * bIII_dE_2p2s ^ 2 * bIII_f_dst < (1.843e8 : ℝ) := by
    nlinarith only [hPde_lo, hPde_hi, hf_lo, hf_hi]
  have hA_pos : 0 < bRadRatePref * bIII_dE_2p2s ^ 2 * bIII_f_dst := lt_trans (by norm_num) hA_lo
  refine ⟨by linarith only [h2s_hi, h2p_lo], by linarith only [h2p_hi, h3s_lo],
    by linarith only [h3s_hi, h3p_lo], by linarith only [h3p_hi, h3d_lo],
    by rw [hcore_eq]; linarith only [h3d_hi], by norm_num,
    hI3_lo, hI3_hi, by nlinarith only [hT2s3_lo, hHa_lo], by nlinarith only [hT2s3_lo, hT2s3_hi, hHa_lo, hHa_hi],
    by rw [lt_div_iff₀ hI3_pos]; nlinarith only [hI4_lo, hI3_hi],
    by rw [div_lt_iff₀ hI3_pos]; nlinarith only [hI4_hi, hI3_lo],
    ⟨by linarith only [hcore_eq, h2s_hi], by linarith only [hcore_eq, h2s_lo]⟩,
    ⟨by linarith only [hcore_eq, h2p_hi], by linarith only [hcore_eq, h2p_lo]⟩,
    ⟨by linarith only [hcore_eq, h3s_hi], by linarith only [hcore_eq, h3s_lo]⟩,
    ⟨by linarith only [hcore_eq, h3p_hi], by linarith only [hcore_eq, h3p_lo]⟩,
    ⟨by linarith only [hcore_eq, h3d_hi], by linarith only [hcore_eq, h3d_lo]⟩,
    hlam2p.1, hlam2p.2, hlam3p.1, hlam3p.2, hlam3s.1, hlam3s.2, hlam3d.1, hlam3d.2,
    by norm_num, by norm_num,
    by rw [lt_div_iff₀ hA_pos]; linarith only [hA_hi],
    by rw [div_lt_iff₀ hA_pos]; linarith only [hA_lo]⟩

/-! ### 3b. `¹¹B²⁺` (`2²S₁/₂`) Fermi-contact hyperfine splitting & UHF core spin polarization -/

def bUHFOrb1u : RadPoly := [(1, 0, 2341 / 500)]   -- a_↑ = 4.682
def bUHFOrb1d : RadPoly := [(1, 0, 467 / 100)]    -- a_↓ = 4.670
def bUHFOrb2u : RadPoly := wilsonOrb2s (2341 / 500) (38 / 25)

def bUHFEnergyQ : ℚ :=
  radOneElec bUHFOrb1u 0 5 + radOneElec bUHFOrb1d 0 5 + radOneElec bUHFOrb2u 0 5 +
    radJ bUHFOrb1u bUHFOrb1d + radJ bUHFOrb1u bUHFOrb2u - radK bUHFOrb1u bUHFOrb2u 0 +
    radJ bUHFOrb1d bUHFOrb2u

/-- Normalized `4π |ψ(0)|² = R(0)² / ‖R‖²` for a radial polynomial `R`. -/
def radOriginFourPiSq (R : RadPoly) : ℚ :=
  let r0 := R.foldl (fun acc (c, n, _) => if n = 0 then acc + c else acc) 0
  r0 ^ 2 / radNormSq R

theorem boron_iii_uhf_hyperfine_exact :
    radOverlap bUHFOrb1u bUHFOrb2u = 0 ∧
    bUHFEnergyQ < bDetEnergy bOrb1s bOrb2sIII 0 ∧
    (-23.34986 : ℚ) < bUHFEnergyQ ∧ bUHFEnergyQ < -23.34985 ∧
    (32.337 : ℚ) < radOriginFourPiSq bOrb2sIII ∧ radOriginFourPiSq bOrb2sIII < 32.338 ∧
    (3.148 : ℚ) < radOriginFourPiSq bUHFOrb1u - radOriginFourPiSq bUHFOrb1d ∧
    radOriginFourPiSq bUHFOrb1u - radOriginFourPiSq bUHFOrb1d < 3.149 ∧
    (32.348 : ℚ) < radOriginFourPiSq bUHFOrb2u ∧ radOriginFourPiSq bUHFOrb2u < 32.349 := by
  decide +kernel

/-- CODATA 2018 Fermi-contact hyperfine brackets for `¹¹B²⁺` (`I = 3/2`, `μ = +2.6886489 μ_N`):
RHF (`7.37 GHz`) lifted by positive core spin polarization (`+0.251 a₀⁻³`) to UHF (`8.09 GHz`). -/
theorem boron_iii_hyperfine_brackets :
    let rho_rhf : ℝ := (radOriginFourPiSq bOrb2sIII : ℝ) / (4 * π)
    let rho_core : ℝ := ((radOriginFourPiSq bUHFOrb1u - radOriginFourPiSq bUHFOrb1d : ℚ) : ℝ) / (4 * π)
    let rho_uhf : ℝ := rho_core + (radOriginFourPiSq bUHFOrb2u : ℝ) / (4 * π)
    let pref : ℝ := 2 * (2 * bMu0 / (3 * bH)) * (2 * bMuB) * (2.6886489 * bMuN / (3 / 2 : ℝ)) / bA0 ^ 3 / 1e9
    2.573 < rho_rhf ∧ rho_rhf < 2.574 ∧
      0.250 < rho_core ∧ rho_core < 0.251 ∧
      2.824 < rho_uhf ∧ rho_uhf < 2.826 ∧
      7.37 < pref * rho_rhf ∧ pref * rho_rhf < 7.38 ∧
      8.09 < pref * rho_uhf ∧ pref * rho_uhf < 8.10 := by
  dsimp only
  obtain ⟨_, _, _, _, hr_lo_q, hr_hi_q, hc_lo_q, hc_hi_q, h2_lo_q, h2_hi_q⟩ := boron_iii_uhf_hyperfine_exact
  have hr_lo := rat_lt_realCast (x := (32.337 : ℝ)) (by norm_num) hr_lo_q
  have hr_hi := realCast_lt_rat hr_hi_q (x := (32.338 : ℝ)) (by norm_num)
  have hc_lo := rat_lt_realCast (x := (3.148 : ℝ)) (by norm_num) hc_lo_q
  have hc_hi := realCast_lt_rat hc_hi_q (x := (3.149 : ℝ)) (by norm_num)
  have h2_lo := rat_lt_realCast (x := (32.348 : ℝ)) (by norm_num) h2_lo_q
  have h2_hi := realCast_lt_rat h2_hi_q (x := (32.349 : ℝ)) (by norm_num)
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have h4pi_pos : (0 : ℝ) < 4 * π := by linarith
  have hrhf_lo : (2.573 : ℝ) < (radOriginFourPiSq bOrb2sIII : ℝ) / (4 * π) := by
    rw [lt_div_iff₀ h4pi_pos]; nlinarith
  have hrhf_hi : (radOriginFourPiSq bOrb2sIII : ℝ) / (4 * π) < (2.574 : ℝ) := by
    rw [div_lt_iff₀ h4pi_pos]; nlinarith
  have hcore_lo : (0.250 : ℝ) < ((radOriginFourPiSq bUHFOrb1u - radOriginFourPiSq bUHFOrb1d : ℚ) : ℝ) / (4 * π) := by
    rw [lt_div_iff₀ h4pi_pos]; nlinarith
  have hcore_hi : ((radOriginFourPiSq bUHFOrb1u - radOriginFourPiSq bUHFOrb1d : ℚ) : ℝ) / (4 * π) < (0.251 : ℝ) := by
    rw [div_lt_iff₀ h4pi_pos]; nlinarith
  have h2u_lo : (2.574 : ℝ) < (radOriginFourPiSq bUHFOrb2u : ℝ) / (4 * π) := by
    rw [lt_div_iff₀ h4pi_pos]; nlinarith
  have h2u_hi : (radOriginFourPiSq bUHFOrb2u : ℝ) / (4 * π) < (2.575 : ℝ) := by
    rw [div_lt_iff₀ h4pi_pos]; nlinarith
  set pref : ℝ := 2 * (2 * bMu0 / (3 * bH)) * (2 * bMuB) * (2.6886489 * bMuN / (3 / 2 : ℝ)) / bA0 ^ 3 / 1e9
  have hpref_lo : (2.865 : ℝ) < pref := by norm_num [pref]
  have hpref_hi : pref < (2.866 : ℝ) := by norm_num [pref]
  exact ⟨hrhf_lo, hrhf_hi, hcore_lo, hcore_hi, by linarith, by linarith,
    by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-! ### 4. Beryllium-like `B II` (`B⁺`, `1s² 2s² ¹S₀`): `2×2` `{2s², 2p²}` CI, spectrum & dipole interference -/

def bOrb2sII : RadPoly := wilsonOrb2s bCoreExpQ (7 / 5)
def bOrb2pII_CI : RadPoly := [(1, 1, 29 / 20)]

def bIIH11 : ℚ :=
  bFrozenCoreQ + 2 * bValEffH bOrb2sII 0 + radJ bOrb2sII bOrb2sII

def bIIH22 : ℚ :=
  bFrozenCoreQ + 2 * bValEffH bOrb2pII_CI 1 + radFk bOrb2pII_CI 0 + (2 / 5 : ℚ) * radFk bOrb2pII_CI 2

def bIIH12Sq : ℚ :=
  (1 / 3 : ℚ) * (radGk bOrb2sII bOrb2pII_CI 1) ^ 2

/-- Exact rational verification of `B⁺` (`1s² 2s² ¹S₀`) single determinant, `{2s², 2p²}` CI matrix,
and valence radial moments on the unified `1s(75/16)²` core. -/
theorem boron_ii_ci_exact :
    radOverlap bOrb1s bOrb2sII = 0 ∧
    (-24.21343 : ℚ) < bIIH11 ∧ bIIH11 < -24.21342 ∧
    (-23.65185 : ℚ) < bIIH22 ∧ bIIH22 < -23.65184 ∧
    (0.03532 : ℚ) < bIIH12Sq ∧ bIIH12Sq < 0.03533 ∧
    (1.832 : ℚ) < radMoment bOrb2sII 1 ∧ radMoment bOrb2sII 1 < 1.834 ∧
    (3.998 : ℚ) < radMoment bOrb2sII 2 ∧ radMoment bOrb2sII 2 < 4.000 ∧
    (3.567 : ℚ) < radMoment bOrb2pII_CI 2 ∧ radMoment bOrb2pII_CI 2 < 3.568 := by
  decide +kernel

noncomputable abbrev bIICI_disc : ℝ :=
  ((bIIH11 : ℝ) - (bIIH22 : ℝ)) ^ 2 + 4 * (bIIH12Sq : ℝ)

noncomputable abbrev bIICI_E : ℝ :=
  ((bIIH11 : ℝ) + (bIIH22 : ℝ) - Real.sqrt bIICI_disc) / 2

noncomputable abbrev bIICI_w2p : ℝ :=
  (1 - ((bIIH22 : ℝ) - (bIIH11 : ℝ)) / Real.sqrt bIICI_disc) / 2

lemma bIICI_E_and_w2p_bounds :
    (0.67572 : ℝ) < Real.sqrt bIICI_disc ∧ Real.sqrt bIICI_disc < 0.67580 ∧
      (-24.27056 : ℝ) < bIICI_E ∧ bIICI_E < -24.27049 ∧
      0.0844 < bIICI_w2p ∧ bIICI_w2p < 0.0846 := by
  obtain ⟨_, h11_lo_q, h11_hi_q, h22_lo_q, h22_hi_q, h12_lo_q, h12_hi_q, _⟩ := boron_ii_ci_exact
  have h11_lo := rat_lt_realCast (x := (-24.21343 : ℝ)) (by norm_num) h11_lo_q
  have h11_hi := realCast_lt_rat h11_hi_q (x := (-24.21342 : ℝ)) (by norm_num)
  have h22_lo := rat_lt_realCast (x := (-23.65185 : ℝ)) (by norm_num) h22_lo_q
  have h22_hi := realCast_lt_rat h22_hi_q (x := (-23.65184 : ℝ)) (by norm_num)
  have h12_lo := rat_lt_realCast (x := (0.03532 : ℝ)) (by norm_num) h12_lo_q
  have h12_hi := realCast_lt_rat h12_hi_q (x := (0.03533 : ℝ)) (by norm_num)
  have hd_lo : (0.56157 : ℝ) < (bIIH22 : ℝ) - (bIIH11 : ℝ) := by linarith only [h11_hi, h22_lo]
  have hd_hi : (bIIH22 : ℝ) - (bIIH11 : ℝ) < 0.56159 := by linarith only [h11_lo, h22_hi]
  have hdisc_lo : (0.67572 : ℝ) ^ 2 < bIICI_disc := by
    dsimp only [bIICI_disc]; nlinarith only [hd_lo, hd_hi, h12_lo]
  have hdisc_hi : bIICI_disc < (0.67580 : ℝ) ^ 2 := by
    dsimp only [bIICI_disc]; nlinarith only [hd_lo, hd_hi, h12_hi]
  have hsq_lo : (0.67572 : ℝ) < Real.sqrt bIICI_disc := lt_sqrt_of_sq_lt (by norm_num) hdisc_lo
  have hsq_hi : Real.sqrt bIICI_disc < (0.67580 : ℝ) :=
    sqrt_lt_of_lt_sq (by dsimp only [bIICI_disc]; positivity) (by norm_num) hdisc_hi
  have hsq_pos : 0 < Real.sqrt bIICI_disc := lt_trans (by norm_num) hsq_lo
  have hrat_lo : (0.8309 : ℝ) < ((bIIH22 : ℝ) - (bIIH11 : ℝ)) / Real.sqrt bIICI_disc := by
    rw [lt_div_iff₀ hsq_pos]; nlinarith only [hd_lo, hsq_hi]
  have hrat_hi : ((bIIH22 : ℝ) - (bIIH11 : ℝ)) / Real.sqrt bIICI_disc < (0.8312 : ℝ) := by
    rw [div_lt_iff₀ hsq_pos]; nlinarith only [hd_hi, hsq_lo]
  exact ⟨hsq_lo, hsq_hi, by dsimp only [bIICI_E]; linarith only [h11_lo, h22_lo, hsq_hi],
    by dsimp only [bIICI_E]; linarith only [h11_hi, h22_hi, hsq_lo],
    by dsimp only [bIICI_w2p]; linarith only [hrat_hi],
    by dsimp only [bIICI_w2p]; linarith only [hrat_lo]⟩

/-- Second ionization energy `I₂` of boron (`B⁺ → B²⁺`): uncorrelated `I₂^det ∈ (23.501, 23.503) eV`
lifted by `+1.554 eV` of `2s²↔2p²` static correlation to `I₂^CI ∈ (25.053, 25.057) eV` (`99.60%` NIST). -/
theorem boron_ii_ionization_brackets :
    let E_B2p : ℝ := (bDetEnergy bOrb1s bOrb2sIII 0 : ℝ)
    let I2_det : ℝ := (E_B2p - (bIIH11 : ℝ)) * bHa11
    let dE_stat : ℝ := ((bIIH11 : ℝ) - bIICI_E) * bHa11
    let I2_ci : ℝ := (E_B2p - bIICI_E) * bHa11
    23.501 < I2_det ∧ I2_det < 23.503 ∧
      1.552 < dE_stat ∧ dE_stat < 1.556 ∧
      25.053 < I2_ci ∧ I2_ci < 25.057 := by
  dsimp only
  obtain ⟨_, h11_lo_q, h11_hi_q, _⟩ := boron_ii_ci_exact
  have h11_lo := rat_lt_realCast (x := (-24.21343 : ℝ)) (by norm_num) h11_lo_q
  have h11_hi := realCast_lt_rat h11_hi_q (x := (-24.21342 : ℝ)) (by norm_num)
  obtain ⟨h2s_lo, h2s_hi⟩ := bIII_2s_bounds
  obtain ⟨_, _, hE_lo, hE_hi, _, _⟩ := bIICI_E_and_w2p_bounds
  obtain ⟨hHa_lo, hHa_hi⟩ := bHa11_bounds
  exact ⟨by nlinarith only [h2s_lo, h11_hi, hHa_lo], by nlinarith only [h2s_hi, h11_lo, hHa_hi],
    by nlinarith only [h11_lo, hE_hi, hHa_lo], by nlinarith only [h11_hi, hE_lo, hHa_hi],
    by nlinarith only [h2s_lo, hE_hi, hHa_lo], by nlinarith only [h2s_hi, hE_lo, hHa_hi]⟩

/-! ### 4b. `B II` singlet–triplet excited spectrum, `2s2p–2p3d` CI, & destructive dipole interference -/

def b2s2pEnergy (bs bp : ℚ) (singlet : Bool) : ℚ :=
  let R2s := wilsonOrb2s bCoreExpQ bs
  let R2p : RadPoly := [(1, 1, bp)]
  let J := radJ R2s R2p
  let K := radK R2s R2p 1
  bFrozenCoreQ + bValEffH R2s 0 + bValEffH R2p 1 + if singlet then J + K else J - K

def b2s3sEnergy (bs b3 : ℚ) (singlet : Bool) : ℚ :=
  let R2s := wilsonOrb2s bCoreExpQ bs
  let raw : RadPoly := [(1, 2, b3)]
  let s1 := radOverlap bOrb1s raw / radNormSq bOrb1s
  let s2 := radOverlap R2s raw / radNormSq R2s
  let R3s := raw ++ bOrb1s.map (fun (c, n, a) => (-s1 * c, n, a)) ++
    R2s.map (fun (c, n, a) => (-s2 * c, n, a))
  let J := radJ R2s R3s
  let K := radK R2s R3s 0
  bFrozenCoreQ + bValEffH R2s 0 + bValEffH R3s 0 + if singlet then J + K else J - K

def b1PH11 : ℚ := b2s2pEnergy (3 / 2) (13 / 10) true

def b1PH22 : ℚ :=
  let Rp : RadPoly := [(1, 1, 13 / 10)]
  let Rd : RadPoly := [(1, 2, 8 / 5)]
  let f0 := radJ Rp Rd
  let f2 := slaterRk (radMul Rp Rp) (radMul Rd Rd) 2 / (radNormSq Rp * radNormSq Rd)
  let g1 := radGk Rp Rd 1
  let g3 := radGk Rp Rd 3
  bFrozenCoreQ + bValEffH Rp 1 + bValEffH Rd 2 +
    f0 + (1 / 5 : ℚ) * f2 + (1 / 15 : ℚ) * g1 + (9 / 35 : ℚ) * g3

def b1PH12Sq : ℚ :=
  let Rs := wilsonOrb2s bCoreExpQ (3 / 2)
  let Rp : RadPoly := [(1, 1, 13 / 10)]
  let Rd : RadPoly := [(1, 2, 8 / 5)]
  let r1 := slaterRk (radMul Rs Rp) (radMul Rp Rd) 1
  let r2 := slaterRk (radMul Rs Rd) (radMul Rp Rp) 2
  let normProd := radNormSq Rs * radNormSq Rp * radNormSq Rp * radNormSq Rd
  2 * ((1 / 3 : ℚ) * r1 + (1 / 5 : ℚ) * r2) ^ 2 / normProd

def bOrb2sII_1P : RadPoly := wilsonOrb2s bCoreExpQ (29 / 20)
def bOrb2pII_1P : RadPoly := [(1, 1, 33 / 25)]

/-- Normalized squared product `⟨R_a | R_b⟩² ⟨R_a | r | R_c⟩²` for dipole transition amplitudes. -/
def radOvDipSq (Ra Rb Rc : RadPoly) : ℚ :=
  let ov := radOverlap Ra Rb
  let dip := radInt ((radMul Ra Rc).map fun (c, n, a) => (c, n + 3, a))
  (ov ^ 2 / (radNormSq Ra * radNormSq Rb)) * (dip ^ 2 / (radNormSq Ra * radNormSq Rc))

theorem boron_ii_excited_and_dipole_exact :
    (-24.09432 : ℚ) < b2s2pEnergy (141 / 100) (143 / 100) false ∧
    b2s2pEnergy (141 / 100) (143 / 100) false < -24.09431 ∧
    (-23.87680 : ℚ) < b2s2pEnergy (29 / 20) (33 / 25) true ∧
    b2s2pEnergy (29 / 20) (33 / 25) true < -23.87679 ∧
    (-23.87179 : ℚ) < b1PH11 ∧ b1PH11 < -23.87178 ∧
    (-22.87737 : ℚ) < b1PH22 ∧ b1PH22 < -22.87736 ∧
    (0.04134 : ℚ) < b1PH12Sq ∧ b1PH12Sq < 0.04135 ∧
    (-23.67153 : ℚ) < b2s3sEnergy (73 / 50) (79 / 100) false ∧
    b2s3sEnergy (73 / 50) (79 / 100) false < -23.67152 ∧
    (-23.63786 : ℚ) < b2s3sEnergy (77 / 50) (33 / 50) true ∧
    b2s3sEnergy (77 / 50) (33 / 50) true < -23.63785 ∧
    (3.4290 : ℚ) < radOvDipSq bOrb2sII bOrb2sII_1P bOrb2pII_1P ∧
    radOvDipSq bOrb2sII bOrb2sII_1P bOrb2pII_1P < 3.4291 ∧
    (2.9900 : ℚ) < radOvDipSq bOrb2pII_CI bOrb2pII_1P bOrb2sII_1P ∧
    radOvDipSq bOrb2pII_CI bOrb2pII_1P bOrb2sII_1P < 2.9901 := by
  decide +kernel

/-- Shared certified `B II` (`B⁺`) CI dipole amplitude and oscillator strength at the NIST
`2¹S₀ → 2¹P₁` (`136.246 nm`) interval, reused in `BoronResponse` for `α_d(B⁺)`. -/
noncomputable abbrev bII_D_unc : ℝ :=
  Real.sqrt (radOvDipSq bOrb2sII bOrb2sII_1P bOrb2pII_1P : ℝ)

noncomputable abbrev bII_D_ci : ℝ :=
  Real.sqrt (1 - bIICI_w2p) * bII_D_unc -
    Real.sqrt (bIICI_w2p / 3) * Real.sqrt (radOvDipSq bOrb2pII_CI bOrb2pII_1P bOrb2sII_1P : ℝ)

noncomputable abbrev bII_dE_nist : ℝ := 73396.51 * bCmToEv / bHa11

noncomputable abbrev bII_f_ci_nist : ℝ := (4 / 3 : ℝ) * bII_dE_nist * bII_D_ci ^ 2

lemma bII_dipole_amplitude_bounds :
    (1.8517 : ℝ) < bII_D_unc ∧ bII_D_unc < 1.8518 ∧
      1.480 < bII_D_ci ∧ bII_D_ci < 1.483 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ht1_lo_q, ht1_hi_q, ht2_lo_q, ht2_hi_q⟩ :=
    boron_ii_excited_and_dipole_exact
  have ht1_lo := rat_lt_realCast (x := (3.4290 : ℝ)) (by norm_num) ht1_lo_q
  have ht1_hi := realCast_lt_rat ht1_hi_q (x := (3.4291 : ℝ)) (by norm_num)
  have ht2_lo := rat_lt_realCast (x := (2.9900 : ℝ)) (by norm_num) ht2_lo_q
  have ht2_hi := realCast_lt_rat ht2_hi_q (x := (2.9901 : ℝ)) (by norm_num)
  obtain ⟨_, _, _, _, hw_lo, hw_hi⟩ := bIICI_E_and_w2p_bounds
  have hd1_lo : (1.8517 : ℝ) < bII_D_unc := lt_sqrt_of_sq_lt (by norm_num) (by linarith)
  have hd1_hi : bII_D_unc < (1.8518 : ℝ) := sqrt_lt_of_lt_sq (by linarith) (by norm_num) (by linarith)
  have hd2_lo : (1.7291 : ℝ) < Real.sqrt (radOvDipSq bOrb2pII_CI bOrb2pII_1P bOrb2sII_1P : ℝ) :=
    lt_sqrt_of_sq_lt (by norm_num) (by linarith)
  have hd2_hi : Real.sqrt (radOvDipSq bOrb2pII_CI bOrb2pII_1P bOrb2sII_1P : ℝ) < (1.7292 : ℝ) :=
    sqrt_lt_of_lt_sq (by linarith) (by norm_num) (by linarith)
  have hc1_lo : (0.9567 : ℝ) < Real.sqrt (1 - bIICI_w2p) := lt_sqrt_of_sq_lt (by norm_num) (by linarith)
  have hc1_hi : Real.sqrt (1 - bIICI_w2p) < (0.9569 : ℝ) :=
    sqrt_lt_of_lt_sq (by linarith) (by norm_num) (by linarith)
  have hc2_lo : (0.1677 : ℝ) < Real.sqrt (bIICI_w2p / 3) := lt_sqrt_of_sq_lt (by norm_num) (by linarith)
  have hc2_hi : Real.sqrt (bIICI_w2p / 3) < (0.1680 : ℝ) :=
    sqrt_lt_of_lt_sq (by linarith) (by norm_num) (by linarith)
  exact ⟨hd1_lo, hd1_hi, by dsimp only [bII_D_ci]; nlinarith, by dsimp only [bII_D_ci]; nlinarith⟩

/-- Strict `B II` singlet–triplet level ordering, `{2s2p, 2p3d}` CI resonance (`127.0 nm`),
destructive `2s²–2p²` CI dipole interference (`36%` squared amplitude suppression,
`f: 1.800 → 0.979–1.152`), and sub-nanosecond radiative lifetime `τ(2¹P₁) ∈ (0.835, 0.855) ns`. -/
theorem boron_ii_spectrum_and_dipole_interference :
    let E_21S : ℝ := bIICI_E
    let E_23P : ℝ := (b2s2pEnergy (141 / 100) (143 / 100) false : ℝ)
    let E_21P_1 : ℝ := (b2s2pEnergy (29 / 20) (33 / 25) true : ℝ)
    let E_21P_CI : ℝ := ((b1PH11 : ℝ) + (b1PH22 : ℝ) -
      Real.sqrt (((b1PH11 : ℝ) - (b1PH22 : ℝ)) ^ 2 + 4 * (b1PH12Sq : ℝ))) / 2
    let E_33S : ℝ := (b2s3sEnergy (73 / 50) (79 / 100) false : ℝ)
    let E_31S : ℝ := (b2s3sEnergy (77 / 50) (33 / 50) true : ℝ)
    let E_thr : ℝ := (bDetEnergy bOrb1s bOrb2sIII 0 : ℝ)
    let dE_dst : ℝ := E_21P_1 - E_21S
    let f_unc : ℝ := (4 / 3 : ℝ) * dE_dst * bII_D_unc ^ 2
    let f_ci_dst : ℝ := (4 / 3 : ℝ) * dE_dst * bII_D_ci ^ 2
    let A_ci : ℝ := bRadRatePref * bII_dE_nist ^ 2 * bII_f_ci_nist
    let A_bm : ℝ := bRadRatePref * bII_dE_nist ^ 2 * 0.999
    (-23.9119 : ℝ) < E_21P_CI ∧ E_21P_CI < -23.9116 ∧
      E_21S < E_23P ∧ E_23P < E_21P_CI ∧ E_21P_CI < E_33S ∧ E_33S < E_31S ∧ E_31S < E_thr ∧ E_thr < 0 ∧
      126.9 < bHcNm / ((E_21P_CI - E_21S) * bHa11) ∧ bHcNm / ((E_21P_CI - E_21S) * bHa11) < 127.2 ∧
      0.638 < (bII_D_ci / bII_D_unc) ^ 2 ∧ (bII_D_ci / bII_D_unc) ^ 2 < 0.642 ∧
      1.798 < f_unc ∧ f_unc < 1.803 ∧
      1.149 < f_ci_dst ∧ f_ci_dst < 1.156 ∧
      0.976 < bII_f_ci_nist ∧ bII_f_ci_nist < 0.982 ∧
      0.848e-9 < 1 / A_ci ∧ 1 / A_ci < 0.858e-9 ∧
      0.834e-9 < 1 / A_bm ∧ 1 / A_bm < 0.839e-9 := by
  dsimp only
  obtain ⟨h3p_lo_q, h3p_hi_q, h1p_lo_q, h1p_hi_q, h11_lo_q, h11_hi_q, h22_lo_q, h22_hi_q,
      h12_lo_q, h12_hi_q, h33_lo_q, h33_hi_q, h31_lo_q, h31_hi_q, _⟩ :=
    boron_ii_excited_and_dipole_exact
  have h3p_lo := rat_lt_realCast (x := (-24.09432 : ℝ)) (by norm_num) h3p_lo_q
  have h3p_hi := realCast_lt_rat h3p_hi_q (x := (-24.09431 : ℝ)) (by norm_num)
  have h1p_lo := rat_lt_realCast (x := (-23.87680 : ℝ)) (by norm_num) h1p_lo_q
  have h1p_hi := realCast_lt_rat h1p_hi_q (x := (-23.87679 : ℝ)) (by norm_num)
  have h11_lo := rat_lt_realCast (x := (-23.87179 : ℝ)) (by norm_num) h11_lo_q
  have h11_hi := realCast_lt_rat h11_hi_q (x := (-23.87178 : ℝ)) (by norm_num)
  have h22_lo := rat_lt_realCast (x := (-22.87737 : ℝ)) (by norm_num) h22_lo_q
  have h22_hi := realCast_lt_rat h22_hi_q (x := (-22.87736 : ℝ)) (by norm_num)
  have h12_lo := rat_lt_realCast (x := (0.04134 : ℝ)) (by norm_num) h12_lo_q
  have h12_hi := realCast_lt_rat h12_hi_q (x := (0.04135 : ℝ)) (by norm_num)
  have h33_lo := rat_lt_realCast (x := (-23.67153 : ℝ)) (by norm_num) h33_lo_q
  have h33_hi := realCast_lt_rat h33_hi_q (x := (-23.67152 : ℝ)) (by norm_num)
  have h31_lo := rat_lt_realCast (x := (-23.63786 : ℝ)) (by norm_num) h31_lo_q
  have h31_hi := realCast_lt_rat h31_hi_q (x := (-23.63785 : ℝ)) (by norm_num)
  obtain ⟨_, _, h21S_lo, h21S_hi, _, _⟩ := bIICI_E_and_w2p_bounds
  obtain ⟨hthr_lo, hthr_hi⟩ := bIII_2s_bounds
  obtain ⟨hDu_lo, hDu_hi, hDc_lo, hDc_hi⟩ := bII_dipole_amplitude_bounds
  obtain ⟨hP_lo, hP_hi⟩ := beRadRatePref_bounds
  set disc := ((b1PH11 : ℝ) - (b1PH22 : ℝ)) ^ 2 + 4 * (b1PH12Sq : ℝ)
  have hd_lo : (-0.99443 : ℝ) < (b1PH11 : ℝ) - (b1PH22 : ℝ) := by linarith only [h11_lo, h22_hi]
  have hd_hi : (b1PH11 : ℝ) - (b1PH22 : ℝ) < -0.99441 := by linarith only [h11_hi, h22_lo]
  have hsq_lo : (1.0743 : ℝ) < Real.sqrt disc :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hd_lo, hd_hi, h12_lo])
  have hsq_hi : Real.sqrt disc < (1.0745 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by nlinarith only [hd_lo, hd_hi, h12_hi])
  set E_1P := ((b1PH11 : ℝ) + (b1PH22 : ℝ) - Real.sqrt disc) / 2
  have hE1P_lo : (-23.9119 : ℝ) < E_1P := by dsimp only [E_1P]; linarith only [h11_lo, h22_lo, hsq_hi]
  have hE1P_hi : E_1P < (-23.9116 : ℝ) := by dsimp only [E_1P]; linarith only [h11_hi, h22_hi, hsq_lo]
  have hlam := bWavelength_bounds (dE := E_1P - bIICI_E) (dE_lo := 0.3585) (dE_hi := 0.3590)
    (lam_lo := 126.9) (lam_hi := 127.2) (by norm_num) (by linarith only [hE1P_lo, h21S_hi])
    (by linarith only [hE1P_hi, h21S_lo]) (by norm_num) (by norm_num) (by norm_num)
  have hDu_pos : 0 < bII_D_unc := lt_trans (by norm_num) hDu_lo
  have hrat_lo : (0.7992 : ℝ) < bII_D_ci / bII_D_unc := by
    rw [lt_div_iff₀ hDu_pos]; nlinarith only [hDc_lo, hDu_hi]
  have hrat_hi : bII_D_ci / bII_D_unc < (0.8010 : ℝ) := by
    rw [div_lt_iff₀ hDu_pos]; nlinarith only [hDc_hi, hDu_lo]
  have hdEdst_lo : (0.3936 : ℝ) < (b2s2pEnergy (29 / 20) (33 / 25) true : ℝ) - bIICI_E := by
    linarith only [h1p_lo, h21S_hi]
  have hdEdst_hi : (b2s2pEnergy (29 / 20) (33 / 25) true : ℝ) - bIICI_E < (0.39382 : ℝ) := by
    linarith only [h1p_hi, h21S_lo]
  have hdEn_lo : (0.33443 : ℝ) < bII_dE_nist := by norm_num [bII_dE_nist]
  have hdEn_hi : bII_dE_nist < (0.33445 : ℝ) := by norm_num [bII_dE_nist]
  have hDc2_lo : (1.480 : ℝ) ^ 2 < bII_D_ci ^ 2 := by nlinarith only [hDc_lo]
  have hDc2_hi : bII_D_ci ^ 2 < (1.483 : ℝ) ^ 2 := by nlinarith only [hDc_lo, hDc_hi]
  have hDu2_lo : (1.8517 : ℝ) ^ 2 < bII_D_unc ^ 2 := by nlinarith only [hDu_lo]
  have hDu2_hi : bII_D_unc ^ 2 < (1.8518 : ℝ) ^ 2 := by nlinarith only [hDu_lo, hDu_hi]
  have hfci_lo : (0.976 : ℝ) < bII_f_ci_nist := by
    dsimp only [bII_f_ci_nist]; nlinarith only [hdEn_lo, hDc2_lo]
  have hfci_hi : bII_f_ci_nist < (0.982 : ℝ) := by
    dsimp only [bII_f_ci_nist]; nlinarith only [hdEn_lo, hdEn_hi, hDc2_lo, hDc2_hi]
  have hdEn2_lo : (0.33443 : ℝ) ^ 2 < bII_dE_nist ^ 2 := by nlinarith only [hdEn_lo]
  have hdEn2_hi : bII_dE_nist ^ 2 < (0.33445 : ℝ) ^ 2 := by nlinarith only [hdEn_lo, hdEn_hi]
  have hPde2_lo : (1.070e10 : ℝ) * (0.33443 : ℝ) ^ 2 < bRadRatePref * bII_dE_nist ^ 2 := by
    nlinarith only [hP_lo, hdEn2_lo]
  have hPde2_hi : bRadRatePref * bII_dE_nist ^ 2 < (1.072e10 : ℝ) * (0.33445 : ℝ) ^ 2 := by
    nlinarith only [hP_lo, hP_hi, hdEn2_lo, hdEn2_hi]
  have hAci_lo : (1.167e9 : ℝ) < bRadRatePref * bII_dE_nist ^ 2 * bII_f_ci_nist := by
    nlinarith only [hPde2_lo, hfci_lo]
  have hAci_hi : bRadRatePref * bII_dE_nist ^ 2 * bII_f_ci_nist < (1.178e9 : ℝ) := by
    nlinarith only [hPde2_lo, hPde2_hi, hfci_lo, hfci_hi]
  have hAbm_lo : (1.193e9 : ℝ) < bRadRatePref * bII_dE_nist ^ 2 * 0.999 := by
    nlinarith only [hPde2_lo]
  have hAbm_hi : bRadRatePref * bII_dE_nist ^ 2 * 0.999 < (1.198e9 : ℝ) := by
    nlinarith only [hPde2_hi]
  have hAci_pos : 0 < bRadRatePref * bII_dE_nist ^ 2 * bII_f_ci_nist := lt_trans (by norm_num) hAci_lo
  have hAbm_pos : 0 < bRadRatePref * bII_dE_nist ^ 2 * 0.999 := lt_trans (by norm_num) hAbm_lo
  refine ⟨hE1P_lo, hE1P_hi, by linarith only [h21S_hi, h3p_lo], by linarith only [h3p_hi, hE1P_lo],
    by linarith only [hE1P_hi, h33_lo], by linarith only [h33_hi, h31_lo],
    by linarith only [h31_hi, hthr_lo], by linarith only [hthr_hi],
    hlam.1, hlam.2, by nlinarith only [hrat_lo], by nlinarith only [hrat_lo, hrat_hi],
    by nlinarith only [hdEdst_lo, hDu2_lo], by nlinarith only [hdEdst_lo, hdEdst_hi, hDu2_lo, hDu2_hi],
    by nlinarith only [hdEdst_lo, hDc2_lo], by nlinarith only [hdEdst_lo, hdEdst_hi, hDc2_lo, hDc2_hi],
    hfci_lo, hfci_hi,
    by rw [lt_div_iff₀ hAci_pos]; linarith only [hAci_hi],
    by rw [div_lt_iff₀ hAci_pos]; linarith only [hAci_lo],
    by rw [lt_div_iff₀ hAbm_pos]; linarith only [hAbm_hi],
    by rw [div_lt_iff₀ hAbm_pos]; linarith only [hAbm_lo]⟩

end DoubleSpacetimeTheory
