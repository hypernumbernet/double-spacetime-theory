import DoubleSpacetimeTheory.ElectronShell.Sodium
import DoubleSpacetimeTheory.ElectronShell.NeonSpectrum

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Sodium core and ionic spectra: `Na X` Hylleraas core and soft X-ray triplet,
# `Na IX` Wilson orbital and resonance lifetime, `Na VIII` `{2s², 2p²}` CI,
# and `Na VII`–`Na IV` common-core cations with selective `Na IV` singlet mixing

This module extends `DoubleSpacetimeTheory.ElectronShell.Sodium` with exact rational and
real-bracket verifications for Sections 4.3, 4.4, and 5.1 of `papers/atoms/dst-011sodium.tex`:

1. **Exact rational 1-, 3-, and 6-term Hylleraas moments for `Na⁹⁺ (1s² ¹S₀)`:**
   virial energies (`-114.222656`, `-114.278470`, `-114.280730 Ha`), core rms radii (`8.576`,
   `8.651`, `8.648 pm`), angular anti-correlation (`⟨r₁ · r₂⟩ = -2.71 × 10⁻⁴ a₀²`), mass
   polarization (`1.3803 a.u.`, `+0.896 meV`), and `I₁₀^{nr}(²³Na) = 1463.412 eV`.
2. **Singly excited `1s 2l` spectrum of `Na X`:**
   exact unscreened `Z = 11` Slater integrals (`187/81`, `176/729`, `649/243`, `1232/6561`),
   variational `2³S₁`, `2¹S₀` (`2×2` `{1s², 1s2s}` upper root), `2³P°`, and `2¹P°` energies,
   the widened `2³P° < 2¹S₀` crossing (`+0.876 eV`), the astrophysical soft X-ray `w, i, f`
   triplet (`1.1014, 1.1094, 1.1200 nm`, all within `0.10%` of NIST), and the UV line `116.40 nm`.
3. **`Na IX` (`1s² 2s`, `1s² 2p`) on the common `1s(171/16)²` core:**
   exact Table 4 `2s` (`I₉ = 298.888 eV`, `K → L` cliff `4.8909` vs NIST `4.8860`), three-parameter
   Wilson `2s` (`-125.21964 Ha`, `I₉ = 299.236 eV`, within `0.21%` of NIST `299.856 eV`), and the
   `2²P° → 2²S` resonance line (`69.85 nm`, within `1.8%` of the coronal centroid `68.58 nm`,
   `f = 0.1343`, `τ = 1.63 ns`).
4. **`Na VIII` (`1s² 2s²`) single determinant and `{2s², 2p²} ¹S₀` CI:**
   `E_CI = -134.87068 Ha`, `+3.820 eV` intravalence correlation, `6.71%` `2p²` admixture,
   raising `I₈` from `259.140` to `262.960 eV` (removing `76%` of the single-determinant error).
5. **Exact Table 4 SZ/DZ common-core cations `Na VII`–`Na IV` and `Na IV` selective CI:**
   all Table 4 energies and Table 5 ionization thresholds `I₇, I₆, I₅, I₄`, plus the `2p⁴`
   multiplet (`Δ_D = 4.005 eV`, `Δ_S = 10.013 eV`, ratio `3/2`), and selective
   `{2s² 2p⁴, 2p⁶} ¹S₀` mixing (`H₁₂ = 12.555 eV`, `Δ_prom = 69.061 eV`, `7.454 eV`,
   `3.99%` `2p⁶` weight, compressed ratio `0.861`).
-/

open Real

namespace DoubleSpacetimeTheory

/-! ### 1. Correlated Hylleraas `Na⁹⁺` (`1s² ¹S₀`) ground state (`Z = 11`) -/

/-- One-term screened monopole exponent and frozen-core energy of `Na⁹⁺`. -/
abbrev naCoreExpQ : ℚ := 171 / 16
def naFrozenCoreQ : ℚ := -29241 / 256

noncomputable abbrev naHyll3S : ℝ := 2233657 / 2000000
noncomputable abbrev naHyll3T : ℝ := 2174141 / 2000000
noncomputable abbrev naHyll3V : ℝ := -376924429 / 16000000
noncomputable abbrev naHyll3MP : ℝ := 2921 / 200000
noncomputable abbrev naHyll3k : ℝ := -naHyll3V / (2 * naHyll3T)
noncomputable abbrev naHyll3E : ℝ := -(naHyll3V ^ 2) / (4 * naHyll3T * naHyll3S)
noncomputable abbrev naHyll3mpAu : ℝ := naHyll3k ^ 2 * naHyll3MP / naHyll3S
noncomputable abbrev naHyll3r2 : ℝ := (14017449 / 2000000 : ℝ) / (naHyll3S * naHyll3k ^ 2)
noncomputable abbrev naHyll3u2 : ℝ := (28425231 / 4000000 : ℝ) / (naHyll3S * naHyll3k ^ 2)

noncomputable abbrev naHyll6S : ℝ := 4766929 / 4000000
noncomputable abbrev naHyll6T : ℝ := 908031 / 800000
noncomputable abbrev naHyll6V : ℝ := -397860819 / 16000000
noncomputable abbrev naHyll6MP : ℝ := 54837 / 4000000
noncomputable abbrev naHyll6k : ℝ := -naHyll6V / (2 * naHyll6T)
noncomputable abbrev naHyll6E : ℝ := -(naHyll6V ^ 2) / (4 * naHyll6T * naHyll6S)
noncomputable abbrev naHyll6mpAu : ℝ := naHyll6k ^ 2 * naHyll6MP / naHyll6S
noncomputable abbrev naHyll6r2 : ℝ := (61098381 / 8000000 : ℝ) / (naHyll6S * naHyll6k ^ 2)
noncomputable abbrev naHyll6u2 : ℝ := (1928709 / 250000 : ℝ) / (naHyll6S * naHyll6k ^ 2)

/-- Exact one-term screened monopole singlet of `Na⁹⁺`: `ζ_* = 171/16`, `E₁ = -29241/256 Ha`,
`⟨r₁² + r₂²⟩ = 1536/29241 a₀²`. -/
theorem sodium_ion_hylleraas_1term_exact :
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wVol) = 1 ∧
    hyllQuadForm hyllBasis1 [1] hyllKinEntry = 1 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry (wPotZ 11)) = -171 / 8 ∧
    hyllQuadForm hyllBasis1 [1] hyllMPEntry = 0 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wR2) = 6 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wU2) = 6 ∧
    (11 : ℚ) - 5 / 16 = 171 / 16 ∧
    -((11 : ℚ) - 5 / 16) ^ 2 = -29241 / 256 ∧
    (6 : ℚ) / (171 / 16) ^ 2 = 1536 / 29241 ∧
    (-171 / 8 : ℚ) = -2 * (171 / 16) := by
  decide +kernel

/-- The screened singlet `E(ζ) = ζ² - 22 ζ + (5/8) ζ` at `Z = 11` is uniquely minimized at
`ζ_* = 171/16`. -/
theorem sodium_screened_singlet_minimum (ζ : ℝ) :
    ζ ^ 2 - 22 * ζ + (5 / 8) * ζ = (ζ - (171 / 16)) ^ 2 - (171 / 16) ^ 2 ∧
    -(171 / 16 : ℝ) ^ 2 ≤ ζ ^ 2 - 22 * ζ + (5 / 8) * ζ := by
  have h := helium_screened_singlet_variational_min (11 : ℝ) ζ
  have hz : (11 : ℝ) - 5 / 16 = 171 / 16 := by norm_num
  have h22 : 2 * (11 : ℝ) = 22 := by norm_num
  constructor
  · simpa [hz, h22] using h.1
  · simpa [hz, h22] using h.2.1

/-- Exact rational 3-term Hylleraas moments of `Na⁹⁺` at `(1, 23/1000, 4/1000)`. -/
theorem sodium_ion_hylleraas_3term_exact :
    hyllQuadForm hyllBasis3 naHyllCoeffs3 (hyllWeightedEntry wVol) = 2233657 / 2000000 ∧
    hyllQuadForm hyllBasis3 naHyllCoeffs3 hyllKinEntry = 2174141 / 2000000 ∧
    hyllQuadForm hyllBasis3 naHyllCoeffs3 (hyllWeightedEntry (wPotZ 11)) = -376924429 / 16000000 ∧
    hyllQuadForm hyllBasis3 naHyllCoeffs3 hyllMPEntry = 2921 / 200000 ∧
    hyllQuadForm hyllBasis3 naHyllCoeffs3 (hyllWeightedEntry wR2) = 14017449 / 2000000 ∧
    hyllQuadForm hyllBasis3 naHyllCoeffs3 (hyllWeightedEntry wU2) = 28425231 / 4000000 := by
  decide +kernel

/-- Exact rational 6-term Hylleraas moments of `Na⁹⁺` at `(1, 36/1000, 4/1000, 1/1000, 2/1000, -3/1000)`. -/
theorem sodium_ion_hylleraas_6term_exact :
    hyllQuadForm hyllBasis6 naHyllCoeffs6 (hyllWeightedEntry wVol) = 4766929 / 4000000 ∧
    hyllQuadForm hyllBasis6 naHyllCoeffs6 hyllKinEntry = 908031 / 800000 ∧
    hyllQuadForm hyllBasis6 naHyllCoeffs6 (hyllWeightedEntry (wPotZ 11)) = -397860819 / 16000000 ∧
    hyllQuadForm hyllBasis6 naHyllCoeffs6 hyllMPEntry = 54837 / 4000000 ∧
    hyllQuadForm hyllBasis6 naHyllCoeffs6 (hyllWeightedEntry wR2) = 61098381 / 8000000 ∧
    hyllQuadForm hyllBasis6 naHyllCoeffs6 (hyllWeightedEntry wU2) = 1928709 / 250000 := by
  decide +kernel

/-- Virial energies, Table 3 `r_rms` and `I₁₀^{nr}`, correlation moment `⟨r₁ · r₂⟩`, mass
polarization (`1.3803 a.u.`, `+0.896 meV`), and `²³Na` finite-mass `I₁₀^{nr} = 1463.412 eV`
(`1.687 eV` below NIST `1465.0992 eV`). -/
theorem sodium_ion_hylleraas_ground_brackets :
    let r_rms_1 : ℝ := Real.sqrt ((1536 / 29241 : ℝ) / 2) * (a0 * 1e12)
    let I10_inf_1 : ℝ := (-(121 / 2 : ℝ) - (-(29241 / 256 : ℝ))) * hartree
    let r_rms_3 : ℝ := Real.sqrt (naHyll3r2 / 2) * (a0 * 1e12)
    let I10_inf_3 : ℝ := (-(121 / 2 : ℝ) - naHyll3E) * hartree
    let r_rms_6 : ℝ := Real.sqrt (naHyll6r2 / 2) * (a0 * 1e12)
    let I10_inf_6 : ℝ := (-(121 / 2 : ℝ) - naHyll6E) * hartree
    let r_dot_6 : ℝ := (naHyll6r2 - naHyll6u2) / 2
    let mp6_meV : ℝ := naHyll6mpAu * (me / naM23) * hartree * 1000
    let I10_23_6 : ℝ := (-(121 / 2 : ℝ) - naHyll6E) * naHa23 - mp6_meV / 1000
    8.575 < r_rms_1 ∧ r_rms_1 < 8.577 ∧
      1461.867 < I10_inf_1 ∧ I10_inf_1 < 1461.869 ∧
      10.8354 < naHyll3k ∧ naHyll3k < 10.8355 ∧
      -114.278471 < naHyll3E ∧ naHyll3E < -114.278469 ∧
      8.650 < r_rms_3 ∧ r_rms_3 < 8.652 ∧
      1463.386 < I10_inf_3 ∧ I10_inf_3 < 1463.388 ∧
      10.9539 < naHyll6k ∧ naHyll6k < 10.9540 ∧
      -114.280731 < naHyll6E ∧ naHyll6E < -114.280729 ∧
      8.647 < r_rms_6 ∧ r_rms_6 < 8.649 ∧
      1463.447 < I10_inf_6 ∧ I10_inf_6 < 1463.449 ∧
      -2.72e-4 < r_dot_6 ∧ r_dot_6 < -2.70e-4 ∧
      1.380 < naHyll6mpAu ∧ naHyll6mpAu < 1.381 ∧
      0.895 < mp6_meV ∧ mp6_meV < 0.897 ∧
      1463.411 < I10_23_6 ∧ I10_23_6 < 1463.413 ∧
      1.686 < 1465.0992 - I10_23_6 ∧ 1465.0992 - I10_23_6 < 1.688 := by
  dsimp only
  have ha0_lo : (52.9177 : ℝ) < a0 * 1e12 := by norm_num [a0, hbar, me, cLight, alpha]
  have ha0_hi : a0 * 1e12 < (52.9178 : ℝ) := by norm_num [a0, hbar, me, cLight, alpha]
  have hr1_lo : (0.16206 : ℝ) < Real.sqrt ((1536 / 29241 : ℝ) / 2) :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hr1_hi : Real.sqrt ((1536 / 29241 : ℝ) / 2) < (0.16208 : ℝ) :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hr3_lo : (0.16347 : ℝ) < Real.sqrt (naHyll3r2 / 2) :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hr3_hi : Real.sqrt (naHyll3r2 / 2) < (0.16349 : ℝ) :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hr6_lo : (0.16341 : ℝ) < Real.sqrt (naHyll6r2 / 2) :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hr6_hi : Real.sqrt (naHyll6r2 / 2) < (0.16343 : ℝ) :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by nlinarith only [hr1_lo, ha0_lo], by nlinarith only [hr1_hi, ha0_hi],
    by norm_num [hartree, alpha, me, cLight, eCharge],
    by norm_num [hartree, alpha, me, cLight, eCharge],
    by norm_num, by norm_num, by norm_num, by norm_num,
    by nlinarith only [hr3_lo, ha0_lo], by nlinarith only [hr3_hi, ha0_hi],
    by norm_num [hartree, alpha, me, cLight, eCharge],
    by norm_num [hartree, alpha, me, cLight, eCharge],
    by norm_num, by norm_num, by norm_num, by norm_num,
    by nlinarith only [hr6_lo, ha0_lo], by nlinarith only [hr6_hi, ha0_hi],
    by norm_num [hartree, alpha, me, cLight, eCharge],
    by norm_num [hartree, alpha, me, cLight, eCharge],
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num [hartree, naM23, naTotalBindEv, me, cLight, alpha, eCharge, uAmu],
    by norm_num [hartree, naM23, naTotalBindEv, me, cLight, alpha, eCharge, uAmu],
    by norm_num [naHa23, hartree, naEta23, naM23, naTotalBindEv, me, cLight, alpha, eCharge, uAmu],
    by norm_num [naHa23, hartree, naEta23, naM23, naTotalBindEv, me, cLight, alpha, eCharge, uAmu],
    by norm_num [naHa23, hartree, naEta23, naM23, naTotalBindEv, me, cLight, alpha, eCharge, uAmu],
    by norm_num [naHa23, hartree, naEta23, naM23, naTotalBindEv, me, cLight, alpha, eCharge, uAmu]⟩

/-! ### 2. Singly excited `1s 2l` spectrum and soft X-ray `w, i, f` triplet of `Na X` -/

def naExc1s : RadPoly := [(1, 0, 11)]
def naExc2sUnscr : RadPoly := [(1, 0, 11 / 2), (-11 / 2, 1, 11 / 2)]
def naExc2pUnscr : RadPoly := [(1, 1, 11 / 2)]

/-- Orthogonalized `2s` amplitude `R(r) = (1 - (11 + b) r / 3) e^{-b r}` on `1s(11)`. -/
def naExc2sOrth (b : ℚ) : RadPoly := [(1, 0, b), (-(11 + b) / 3, 1, b)]

/-- Exact rational one-electron radial Hamiltonian at `Z = 11`. -/
def naOneElecH (R : RadPoly) (l : ℕ) : ℚ :=
  let dR := radDerivBP R
  let T := (1 / 2 : ℚ) * radOverlap dR dR +
    ((l * (l + 1) : ℕ) : ℚ) / 2 * radInt (radMul R R)
  let V := -11 * radInt ((radMul R R).map fun (c, n, a) => (c, n + 1, a))
  (T + V) / radNormSq R

def naExc2SEnergy (b : ℚ) (singlet : Bool) : ℚ :=
  let R2s := naExc2sOrth b
  let J := radJ naExc1s R2s
  let K := radK naExc1s R2s 0
  naOneElecH naExc1s 0 + naOneElecH R2s 0 + if singlet then J + K else J - K

def naExc2PEnergy (b : ℚ) (singlet : Bool) : ℚ :=
  let R2p : RadPoly := [(1, 1, b)]
  let J := radJ naExc1s R2p
  let K := radK naExc1s R2p 1
  naOneElecH naExc1s 0 + naOneElecH R2p 1 + if singlet then J + K else J - K

def naExc21S_H11 : ℚ := 2 * naOneElecH naExc1s 0 + radJ naExc1s naExc1s
def naExc21S_H22 : ℚ := naExc2SEnergy (504165 / 100000) true
def naExc21S_H12Sq : ℚ :=
  let R2s := naExc2sOrth (504165 / 100000)
  let r0 := slaterRk (radMul naExc1s naExc1s) (radMul naExc1s R2s) 0
  2 * r0 ^ 2 / (radNormSq naExc1s ^ 3 * radNormSq R2s)

/-- Exact first-order Slater integrals at `Z = 11` and exact variational excited witnesses of `Na X`. -/
theorem sodium_x_excited_slater_exact :
    radJ naExc1s naExc2sUnscr = 187 / 81 ∧
    radK naExc1s naExc2sUnscr 0 = 176 / 729 ∧
    radJ naExc1s naExc2pUnscr = 649 / 243 ∧
    radK naExc1s naExc2pUnscr 1 = 1232 / 6561 ∧
    radOverlap naExc1s (naExc2sOrth (525119 / 100000)) = 0 ∧
    radOverlap naExc1s (naExc2sOrth (504165 / 100000)) = 0 ∧
    (-73.600415 : ℚ) < naExc2SEnergy (525119 / 100000) false ∧
      naExc2SEnergy (525119 / 100000) false < -73.600405 ∧
    naExc21S_H11 = -913 / 8 ∧
    (-73.212775 : ℚ) < naExc21S_H22 ∧ naExc21S_H22 < -73.212765 ∧
    (1.473535 : ℚ) < naExc21S_H12Sq ∧ naExc21S_H12Sq < 1.473545 ∧
    (-73.208965 : ℚ) < naExc2PEnergy (512674 / 100000) false ∧
      naExc2PEnergy (512674 / 100000) false < -73.208955 ∧
    (-72.912845 : ℚ) < naExc2PEnergy (495917 / 100000) true ∧
      naExc2PEnergy (495917 / 100000) true < -72.912835 := by
  decide +kernel

/-- Tight wavelength bracket helper for `²³Na` transitions: `lam = hcNm / (dE * naHa23)`. -/
private lemma naSpecWavelength_bounds {dE dE_lo dE_hi lam_lo lam_hi : ℝ}
    (hdE_pos : 0 < dE_lo) (hdE_lo : dE_lo < dE) (hdE_hi : dE < dE_hi)
    (hlam_lo_pos : 0 < lam_lo)
    (h1 : lam_lo * (dE_hi * 27.210738) < 1239.8419)
    (h2 : 1239.8420 < lam_hi * (dE_lo * 27.210736)) :
    lam_lo < hcNm / (dE * naHa23) ∧ hcNm / (dE * naHa23) < lam_hi := by
  obtain ⟨hHa_lo, hHa_hi⟩ := naHa23_bounds
  have hhc_lo : (1239.8419 : ℝ) < hcNm := by norm_num [hcNm, hPlanck, cLight, eCharge]
  have hhc_hi : hcNm < (1239.8420 : ℝ) := by norm_num [hcNm, hPlanck, cLight, eCharge]
  have hd_pos : 0 < dE := lt_trans hdE_pos hdE_lo
  have hden_pos : 0 < dE * naHa23 := mul_pos hd_pos (lt_trans (by norm_num) hHa_lo)
  have hden_lo : dE_lo * 27.210736 < dE * naHa23 :=
    mul_lt_mul hdE_lo hHa_lo.le (by norm_num) hd_pos.le
  have hden_hi : dE * naHa23 < dE_hi * 27.210738 :=
    mul_lt_mul hdE_hi hHa_hi.le (lt_trans (by norm_num) hHa_lo) (lt_trans hdE_pos (lt_trans hdE_lo hdE_hi)).le
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden_pos]
    exact lt_trans (lt_trans (mul_lt_mul_of_pos_left hden_hi hlam_lo_pos) h1) hhc_lo
  · rw [div_lt_iff₀ hden_pos]
    have hlam_hi_pos : 0 < lam_hi :=
      pos_of_mul_pos_left (lt_trans (by norm_num) h2) (by nlinarith only [hdE_pos])
    exact lt_trans hhc_hi (lt_trans h2 (mul_lt_mul_of_pos_left hden_lo hlam_hi_pos))

/-- Complete `Na X` excited ordering (`1¹S₀ < 2³S₁ < 2³P° < 2¹S₀ < 2¹P° < -60.5 Ha`),
widened `2³P° < 2¹S₀` crossing (`+0.876 eV`), astrophysical soft X-ray `w, i, f` triplet
(`1.1014, 1.1094, 1.1200 nm`, all within `0.10%` of NIST `1.1003, 1.1083, 1.1192 nm`),
and ultraviolet `2³P° → 2³S₁` transition (`116.40 nm`). -/
theorem sodium_x_soft_xray_triplet_and_crossing :
    let E_gnd : ℝ := naHyll6E
    let E_23S : ℝ := (naExc2SEnergy (525119 / 100000) false : ℝ)
    let H11 : ℝ := (naExc21S_H11 : ℝ)
    let H22 : ℝ := (naExc21S_H22 : ℝ)
    let H12sq : ℝ := (naExc21S_H12Sq : ℝ)
    let E_21S : ℝ := (H11 + H22 + Real.sqrt ((H11 - H22) ^ 2 + 4 * H12sq)) / 2
    let E_23P : ℝ := (naExc2PEnergy (512674 / 100000) false : ℝ)
    let E_21P : ℝ := (naExc2PEnergy (495917 / 100000) true : ℝ)
    let lam_w : ℝ := hcNm / ((E_21P - E_gnd) * naHa23)
    let lam_i : ℝ := hcNm / ((E_23P - E_gnd) * naHa23)
    let lam_f : ℝ := hcNm / ((E_23S - E_gnd) * naHa23)
    let lam_uv : ℝ := hcNm / ((E_23P - E_23S) * naHa23)
    (-73.17680 : ℝ) < E_21S ∧ E_21S < -73.17677 ∧
      E_gnd < E_23S ∧ E_23S < E_23P ∧ E_23P < E_21S ∧ E_21S < E_21P ∧ E_21P < -60.5 ∧
      0.8749 < (E_21S - E_23P) * naHa23 ∧ (E_21S - E_23P) * naHa23 < 0.877 ∧
      1.1013 < lam_w ∧ lam_w < 1.1015 ∧
      1.1093 < lam_i ∧ lam_i < 1.1095 ∧
      1.1199 < lam_f ∧ lam_f < 1.1201 ∧
      116.39 < lam_uv ∧ lam_uv < 116.41 := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, h23S_lo_q, h23S_hi_q, h11_q, h22_lo_q, h22_hi_q,
      h12_lo_q, h12_hi_q, h23P_lo_q, h23P_hi_q, h21P_lo_q, h21P_hi_q⟩ :=
    sodium_x_excited_slater_exact
  have h23S_lo := rat_lt_realCast (x := (-73.600415 : ℝ)) (by norm_num) h23S_lo_q
  have h23S_hi := realCast_lt_rat h23S_hi_q (x := (-73.600405 : ℝ)) (by norm_num)
  have h11_eq : (naExc21S_H11 : ℝ) = -913 / 8 := by exact_mod_cast h11_q
  have h22_lo := rat_lt_realCast (x := (-73.212775 : ℝ)) (by norm_num) h22_lo_q
  have h22_hi := realCast_lt_rat h22_hi_q (x := (-73.212765 : ℝ)) (by norm_num)
  have h12_lo := rat_lt_realCast (x := (1.473535 : ℝ)) (by norm_num) h12_lo_q
  have h12_hi := realCast_lt_rat h12_hi_q (x := (1.473545 : ℝ)) (by norm_num)
  have h23P_lo := rat_lt_realCast (x := (-73.208965 : ℝ)) (by norm_num) h23P_lo_q
  have h23P_hi := realCast_lt_rat h23P_hi_q (x := (-73.208955 : ℝ)) (by norm_num)
  have h21P_lo := rat_lt_realCast (x := (-72.912845 : ℝ)) (by norm_num) h21P_lo_q
  have h21P_hi := realCast_lt_rat h21P_hi_q (x := (-72.912835 : ℝ)) (by norm_num)
  have hgnd_lo : (-114.280731 : ℝ) < naHyll6E := by norm_num
  have hgnd_hi : naHyll6E < (-114.280729 : ℝ) := by norm_num
  set disc := ((naExc21S_H11 : ℝ) - (naExc21S_H22 : ℝ)) ^ 2 + 4 * (naExc21S_H12Sq : ℝ)
  have hdiff_lo : (-40.912236 : ℝ) < (naExc21S_H11 : ℝ) - (naExc21S_H22 : ℝ) := by
    rw [h11_eq]; linarith only [h22_hi]
  have hdiff_hi : (naExc21S_H11 : ℝ) - (naExc21S_H22 : ℝ) < (-40.912224 : ℝ) := by
    rw [h11_eq]; linarith only [h22_lo]
  have hsq_lo : (40.98419 : ℝ) < Real.sqrt disc :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hdiff_lo, hdiff_hi, h12_lo])
  have hsq_hi : Real.sqrt disc < (40.98422 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by nlinarith only [hdiff_lo, hdiff_hi, h12_hi])
  set E_21S := ((naExc21S_H11 : ℝ) + (naExc21S_H22 : ℝ) + Real.sqrt disc) / 2
  have h21S_lo : (-73.17680 : ℝ) < E_21S := by dsimp [E_21S]; rw [h11_eq]; linarith only [h22_lo, hsq_lo]
  have h21S_hi : E_21S < (-73.17677 : ℝ) := by dsimp [E_21S]; rw [h11_eq]; linarith only [h22_hi, hsq_hi]
  obtain ⟨hHa_lo, hHa_hi⟩ := naHa23_bounds
  have hw := naSpecWavelength_bounds (dE := (naExc2PEnergy (495917 / 100000) true : ℝ) - naHyll6E)
    (dE_lo := 41.36788) (dE_hi := 41.36790) (lam_lo := 1.1013) (lam_hi := 1.1015)
    (by norm_num) (by linarith only [h21P_lo, hgnd_hi]) (by linarith only [h21P_hi, hgnd_lo])
    (by norm_num) (by norm_num) (by norm_num)
  have hi := naSpecWavelength_bounds (dE := (naExc2PEnergy (512674 / 100000) false : ℝ) - naHyll6E)
    (dE_lo := 41.07176) (dE_hi := 41.07178) (lam_lo := 1.1093) (lam_hi := 1.1095)
    (by norm_num) (by linarith only [h23P_lo, hgnd_hi]) (by linarith only [h23P_hi, hgnd_lo])
    (by norm_num) (by norm_num) (by norm_num)
  have hf := naSpecWavelength_bounds (dE := (naExc2SEnergy (525119 / 100000) false : ℝ) - naHyll6E)
    (dE_lo := 40.68031) (dE_hi := 40.68033) (lam_lo := 1.1199) (lam_hi := 1.1201)
    (by norm_num) (by linarith only [h23S_lo, hgnd_hi]) (by linarith only [h23S_hi, hgnd_lo])
    (by norm_num) (by norm_num) (by norm_num)
  have huv := naSpecWavelength_bounds
    (dE := (naExc2PEnergy (512674 / 100000) false : ℝ) - (naExc2SEnergy (525119 / 100000) false : ℝ))
    (dE_lo := 0.39144) (dE_hi := 0.39146) (lam_lo := 116.39) (lam_hi := 116.41)
    (by norm_num) (by linarith only [h23P_lo, h23S_hi]) (by linarith only [h23P_hi, h23S_lo])
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h21S_lo, h21S_hi,
    by linarith only [hgnd_hi, h23S_lo], by linarith only [h23S_hi, h23P_lo],
    by linarith only [h23P_hi, h21S_lo], by linarith only [h21S_hi, h21P_lo],
    by linarith only [h21P_hi],
    by nlinarith only [h21S_lo, h23P_hi, hHa_lo], by nlinarith only [h21S_hi, h23P_lo, hHa_hi],
    hw.1, hw.2, hi.1, hi.2, hf.1, hf.2, huv.1, huv.2⟩

/-! ### 3. Lithium-like `Na IX` (`Na⁸⁺`): Table 4 `2s`, Wilson `2s`, `K → L` cliff, and `2²P° → 2²S` -/

def naOrb1s : RadPoly := [(1, 0, naCoreExpQ)]

/-- Orthogonalized `2s` orbital `(r - 3 / (171/16 + b)) e^{-b r}` on the common `1s(171/16)²` core. -/
def naOrb2sOrth (b : ℚ) : RadPoly := [(1, 1, b), (-3 / (naCoreExpQ + b), 0, b)]

/-- Core-screened one-valence Hamiltonian `h'_l = h_l + 2 F⁰_{C,l} - G^l_{C,l}/(2l+1)` at `Z = 11`. -/
def naValEffH (R : RadPoly) (l : ℕ) : ℚ :=
  naOneElecH R l + 2 * radJ naOrb1s R - radK naOrb1s R l

def naDetEnergy (R : RadPoly) (l : ℕ) : ℚ := naFrozenCoreQ + naValEffH R l

def naOrb2sIX : RadPoly := naOrb2sOrth (490969 / 100000)

/-- Three-parameter Wilson `2s` orbital orthogonalized to `1s(171/16)`. -/
def naOrb2sIX_wilson : RadPoly :=
  let b1 : ℚ := 478208 / 100000
  let w : ℚ := 19405 / 100000
  let b2 : ℚ := 1038025 / 100000
  let pr : RadPoly := [(1, 1, b1), (w, 1, b2)]
  let p1 : RadPoly := [(1, 0, b1), (w, 0, b2)]
  let t : ℚ := radOverlap naOrb1s pr / radOverlap naOrb1s p1
  [(1, 1, b1), (w, 1, b2), (-t, 0, b1), (-t * w, 0, b2)]

def naOrb2pIX : RadPoly := [(1, 1, 464979 / 100000)]

theorem sodium_ix_exact :
    radOverlap naOrb1s naOrb2sIX = 0 ∧
    radOverlap naOrb1s naOrb2sIX_wilson = 0 ∧
    (-125.206843 : ℚ) < naDetEnergy naOrb2sIX 0 ∧ naDetEnergy naOrb2sIX 0 < -125.206841 ∧
    (-125.219645 : ℚ) < naDetEnergy naOrb2sIX_wilson 0 ∧
      naDetEnergy naOrb2sIX_wilson 0 < -125.219635 ∧
    (-124.554515 : ℚ) < naDetEnergy naOrb2pIX 1 ∧ naDetEnergy naOrb2pIX 1 < -124.554505 ∧
    (0.30873 : ℚ) < radTransProd naOrb2sIX naOrb2pIX 1 1 ∧
      radTransProd naOrb2sIX naOrb2pIX 1 1 < 0.30874 := by
  decide +kernel

/-- `Na IX` ionization thresholds (`298.888 eV`, Wilson `299.236 eV`, within `0.21%` of NIST
`299.856 eV`), `K → L` shell cliff (`4.8909` vs NIST `4.8860`, within `0.10%`), and `2²P° → 2²S`
resonance wavelength (`69.85 nm`, within `1.85%` of the coronal centroid `68.58 nm`), oscillator
strength (`0.1343`), and radiative lifetime (`1.63 ns`). -/
theorem sodium_ix_cliff_and_resonance :
    let E2 : ℝ := (naDetEnergy naOrb2sIX 0 : ℝ)
    let E3 : ℝ := (naDetEnergy naOrb2sIX_wilson 0 : ℝ)
    let E2p : ℝ := (naDetEnergy naOrb2pIX 1 : ℝ)
    let I9_2 : ℝ := ((naFrozenCoreQ : ℝ) - E2) * naHa23
    let I9_3 : ℝ := ((naFrozenCoreQ : ℝ) - E3) * naHa23
    let I10_1 : ℝ := (-(121 / 2 : ℝ) - (naFrozenCoreQ : ℝ)) * naHa23
    let dE : ℝ := E2p - E2
    let lam : ℝ := hcNm / (dE * naHa23)
    let lam_nist_mean : ℝ := (4 * 68.17 + 2 * 69.41) / 6
    let f : ℝ := (2 / 3 : ℝ) * dE * (radTransProd naOrb2sIX naOrb2pIX 1 1 : ℝ)
    let A : ℝ := radRatePref * dE ^ 2 * f
    298.887 < I9_2 ∧ I9_2 < 298.889 ∧
      299.235 < I9_3 ∧ I9_3 < 299.237 ∧
      |I9_3 - 299.856| / 299.856 < 0.0021 ∧
      4.890 < I10_1 / I9_2 ∧ I10_1 / I9_2 < 4.892 ∧
      4.885 < (1465.0992 : ℝ) / 299.856 ∧ (1465.0992 : ℝ) / 299.856 < 4.887 ∧
      0.65232 < dE ∧ dE < 0.65234 ∧
      69.84 < lam ∧ lam < 69.86 ∧
      68.58 < lam_nist_mean ∧ lam_nist_mean < 68.59 ∧
      |lam - lam_nist_mean| / lam_nist_mean < 0.0187 ∧
      0.1342 < f ∧ f < 0.1344 ∧
      1.62e-9 < 1 / A ∧ 1 / A < 1.64e-9 := by
  dsimp only
  obtain ⟨_, _, h2_lo_q, h2_hi_q, h3_lo_q, h3_hi_q, h2p_lo_q, h2p_hi_q, hdip_lo_q, hdip_hi_q⟩ :=
    sodium_ix_exact
  have h2_lo := rat_lt_realCast (x := (-125.206843 : ℝ)) (by norm_num) h2_lo_q
  have h2_hi := realCast_lt_rat h2_hi_q (x := (-125.206841 : ℝ)) (by norm_num)
  have h3_lo := rat_lt_realCast (x := (-125.219645 : ℝ)) (by norm_num) h3_lo_q
  have h3_hi := realCast_lt_rat h3_hi_q (x := (-125.219635 : ℝ)) (by norm_num)
  have h2p_lo := rat_lt_realCast (x := (-124.554515 : ℝ)) (by norm_num) h2p_lo_q
  have h2p_hi := realCast_lt_rat h2p_hi_q (x := (-124.554505 : ℝ)) (by norm_num)
  have hdip_lo := rat_lt_realCast (x := (0.30873 : ℝ)) (by norm_num) hdip_lo_q
  have hdip_hi := realCast_lt_rat hdip_hi_q (x := (0.30874 : ℝ)) (by norm_num)
  have hcore : (naFrozenCoreQ : ℝ) = -29241 / 256 := by unfold naFrozenCoreQ; norm_num
  obtain ⟨hHa_lo, hHa_hi⟩ := naHa23_bounds
  have hI2_lo : (298.887 : ℝ) < ((naFrozenCoreQ : ℝ) - (naDetEnergy naOrb2sIX 0 : ℝ)) * naHa23 := by
    nlinarith only [h2_hi, hcore, hHa_lo]
  have hI2_hi : ((naFrozenCoreQ : ℝ) - (naDetEnergy naOrb2sIX 0 : ℝ)) * naHa23 < 298.889 := by
    nlinarith only [h2_lo, hcore, hHa_hi]
  have hI3_lo : (299.235 : ℝ) < ((naFrozenCoreQ : ℝ) - (naDetEnergy naOrb2sIX_wilson 0 : ℝ)) * naHa23 := by
    nlinarith only [h3_hi, hcore, hHa_lo]
  have hI3_hi : ((naFrozenCoreQ : ℝ) - (naDetEnergy naOrb2sIX_wilson 0 : ℝ)) * naHa23 < 299.237 := by
    nlinarith only [h3_lo, hcore, hHa_hi]
  have hI10_lo : (1461.832 : ℝ) < (-(121 / 2 : ℝ) - (naFrozenCoreQ : ℝ)) * naHa23 := by
    nlinarith only [hcore, hHa_lo]
  have hI10_hi : (-(121 / 2 : ℝ) - (naFrozenCoreQ : ℝ)) * naHa23 < 1461.835 := by
    nlinarith only [hcore, hHa_hi]
  have hI2_pos : (0 : ℝ) < ((naFrozenCoreQ : ℝ) - (naDetEnergy naOrb2sIX 0 : ℝ)) * naHa23 :=
    lt_trans (by norm_num) hI2_lo
  set dE := (naDetEnergy naOrb2pIX 1 : ℝ) - (naDetEnergy naOrb2sIX 0 : ℝ)
  set dip := (radTransProd naOrb2sIX naOrb2pIX 1 1 : ℝ)
  have hd_lo : (0.65232 : ℝ) < dE := by linarith only [h2p_lo, h2_hi]
  have hd_hi : dE < (0.65234 : ℝ) := by linarith only [h2p_hi, h2_lo]
  have hlam := naSpecWavelength_bounds (dE := dE) (dE_lo := 0.65232) (dE_hi := 0.65234)
    (lam_lo := 69.84) (lam_hi := 69.86) (by norm_num) hd_lo hd_hi
    (by norm_num) (by norm_num) (by norm_num)
  have hf_lo : (0.1342 : ℝ) < (2 / 3 : ℝ) * dE * dip := by nlinarith only [hd_lo, hdip_lo]
  have hf_hi : (2 / 3 : ℝ) * dE * dip < (0.1344 : ℝ) := by nlinarith only [hd_lo, hd_hi, hdip_lo, hdip_hi]
  have hsq_lo : (0.42552 : ℝ) < dE ^ 2 := by nlinarith only [hd_lo]
  have hsq_hi : dE ^ 2 < (0.42555 : ℝ) := by nlinarith only [hd_lo, hd_hi]
  have hP_lo : (1.070e10 : ℝ) < radRatePref := by norm_num [radRatePref, alpha, hartreeJ, hbar, me, cLight]
  have hP_hi : radRatePref < (1.072e10 : ℝ) := by norm_num [radRatePref, alpha, hartreeJ, hbar, me, cLight]
  set A := radRatePref * dE ^ 2 * ((2 / 3 : ℝ) * dE * dip)
  have hA_lo : (6.11e8 : ℝ) < A := by
    have hfd : (0.42552 : ℝ) * 0.1342 < dE ^ 2 * ((2 / 3 : ℝ) * dE * dip) := by nlinarith only [hsq_lo, hf_lo]
    have hassoc : A = radRatePref * (dE ^ 2 * ((2 / 3 : ℝ) * dE * dip)) := by unfold A; ring
    rw [hassoc]; nlinarith only [hP_lo, hfd]
  have hA_hi : A < (6.14e8 : ℝ) := by
    have hfd : dE ^ 2 * ((2 / 3 : ℝ) * dE * dip) < (0.42555 : ℝ) * 0.1344 := by
      nlinarith only [hsq_lo, hsq_hi, hf_lo, hf_hi]
    have hassoc : A = radRatePref * (dE ^ 2 * ((2 / 3 : ℝ) * dE * dip)) := by unfold A; ring
    rw [hassoc]; nlinarith only [hP_lo, hP_hi, hsq_lo, hf_lo, hfd]
  have hA_pos : 0 < A := lt_trans (by norm_num) hA_lo
  refine ⟨hI2_lo, hI2_hi, hI3_lo, hI3_hi, ?_, ?_, ?_, by norm_num, by norm_num,
    hd_lo, hd_hi, hlam.1, hlam.2, by norm_num, by norm_num, ?_, hf_lo, hf_hi, ?_, ?_⟩
  · rw [div_lt_iff₀ (by norm_num), abs_lt]; constructor <;> linarith
  · rw [lt_div_iff₀ hI2_pos]; nlinarith only [hI10_lo, hI2_hi]
  · rw [div_lt_iff₀ hI2_pos]; nlinarith only [hI10_hi, hI2_lo]
  · rw [div_lt_iff₀ (by norm_num), abs_lt]; constructor <;> linarith [hlam.1, hlam.2]
  · rw [lt_div_iff₀ hA_pos]; nlinarith only [hA_hi]
  · rw [div_lt_iff₀ hA_pos]; nlinarith only [hA_lo]

/-! ### 4. Beryllium-like `Na VIII` (`Na⁷⁺`): single determinant and `{2s², 2p²} ¹S₀` CI -/

def naOrb2sVIII : RadPoly := naOrb2sOrth (479110 / 100000)
def naOrb2pVIII : RadPoly := [(1, 1, 439450 / 100000)]

def naVIIIH11 : ℚ := naFrozenCoreQ + 2 * naValEffH naOrb2sVIII 0 + radJ naOrb2sVIII naOrb2sVIII
def naVIIIH22 : ℚ :=
  naFrozenCoreQ + 2 * naValEffH naOrb2pVIII 1 + radJ naOrb2pVIII naOrb2pVIII +
    (2 / 5 : ℚ) * radFk naOrb2pVIII 2
def naVIIIH12Sq : ℚ := (1 / 3 : ℚ) * (radGk naOrb2sVIII naOrb2pVIII 1) ^ 2

theorem sodium_viii_slater_exact :
    radOverlap naOrb1s naOrb2sVIII = 0 ∧
    (-134.730290 : ℚ) < naVIIIH11 ∧ naVIIIH11 < -134.730288 ∧
    (-132.919625 : ℚ) < naVIIIH22 ∧ naVIIIH22 < -132.919615 ∧
    (0.273895 : ℚ) < naVIIIH12Sq ∧ naVIIIH12Sq < 0.273905 := by
  decide +kernel

noncomputable abbrev naVIIICI_E : ℝ :=
  ((naVIIIH11 : ℝ) + (naVIIIH22 : ℝ) -
    Real.sqrt (((naVIIIH11 : ℝ) - (naVIIIH22 : ℝ)) ^ 2 + 4 * (naVIIIH12Sq : ℝ))) / 2

/-- The `{2s², 2p²} ¹S₀` CI ground state of `Na⁷⁺` lies at `-134.87068 Ha`, contributing
`+3.820 eV` of intravalence correlation (`6.71%` `2p²` admixture), raising `I₈` from
`259.140` to `262.960 eV`, and removing `> 75%` (`75.6%`) of the single-determinant error relative
to NIST `264.192 eV`. -/
theorem sodium_viii_ci_and_ionization :
    (-134.87069 : ℝ) < naVIIICI_E ∧ naVIIICI_E < -134.87066 ∧
      let I8_det : ℝ := ((naDetEnergy naOrb2sIX 0 : ℝ) - (naVIIIH11 : ℝ)) * naHa23
      let I8_ci : ℝ := ((naDetEnergy naOrb2sIX 0 : ℝ) - naVIIICI_E) * naHa23
      let dE : ℝ := ((naVIIIH11 : ℝ) - naVIIICI_E) * naHa23
      let w : ℝ := (naVIIIH12Sq : ℝ) / (((naVIIIH22 : ℝ) - naVIIICI_E) ^ 2 + (naVIIIH12Sq : ℝ))
      259.139 < I8_det ∧ I8_det < 259.141 ∧
        262.959 < I8_ci ∧ I8_ci < 262.961 ∧
        3.819 < dE ∧ dE < 3.821 ∧
        0.0670 < w ∧ w < 0.0672 ∧
        0.755 < dE / (264.192 - I8_det) ∧ dE / (264.192 - I8_det) < 0.758 := by
  dsimp only
  obtain ⟨_, h11_lo_q, h11_hi_q, h22_lo_q, h22_hi_q, h12_lo_q, h12_hi_q⟩ := sodium_viii_slater_exact
  obtain ⟨_, _, h9_lo_q, h9_hi_q, _⟩ := sodium_ix_exact
  have h11_lo := rat_lt_realCast (x := (-134.730290 : ℝ)) (by norm_num) h11_lo_q
  have h11_hi := realCast_lt_rat h11_hi_q (x := (-134.730288 : ℝ)) (by norm_num)
  have h22_lo := rat_lt_realCast (x := (-132.919625 : ℝ)) (by norm_num) h22_lo_q
  have h22_hi := realCast_lt_rat h22_hi_q (x := (-132.919615 : ℝ)) (by norm_num)
  have h12_lo := rat_lt_realCast (x := (0.273895 : ℝ)) (by norm_num) h12_lo_q
  have h12_hi := realCast_lt_rat h12_hi_q (x := (0.273905 : ℝ)) (by norm_num)
  have h9_lo := rat_lt_realCast (x := (-125.206843 : ℝ)) (by norm_num) h9_lo_q
  have h9_hi := realCast_lt_rat h9_hi_q (x := (-125.206841 : ℝ)) (by norm_num)
  set disc := ((naVIIIH11 : ℝ) - (naVIIIH22 : ℝ)) ^ 2 + 4 * (naVIIIH12Sq : ℝ)
  have hd_lo : (-1.810676 : ℝ) < (naVIIIH11 : ℝ) - (naVIIIH22 : ℝ) := by linarith only [h11_lo, h22_hi]
  have hd_hi : (naVIIIH11 : ℝ) - (naVIIIH22 : ℝ) < -1.810662 := by linarith only [h11_hi, h22_lo]
  have hsq_lo : (2.09142 : ℝ) < Real.sqrt disc :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hd_lo, hd_hi, h12_lo])
  have hsq_hi : Real.sqrt disc < (2.09146 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by nlinarith only [hd_lo, hd_hi, h12_hi])
  have hE_lo : (-134.87069 : ℝ) < naVIIICI_E := by unfold naVIIICI_E; linarith only [h11_lo, h22_lo, hsq_hi]
  have hE_hi : naVIIICI_E < (-134.87066 : ℝ) := by unfold naVIIICI_E; linarith only [h11_hi, h22_hi, hsq_lo]
  obtain ⟨hHa_lo, hHa_hi⟩ := naHa23_bounds
  have hI8d_lo : (259.139 : ℝ) < ((naDetEnergy naOrb2sIX 0 : ℝ) - (naVIIIH11 : ℝ)) * naHa23 := by
    nlinarith only [h9_lo, h11_hi, hHa_lo]
  have hI8d_hi : ((naDetEnergy naOrb2sIX 0 : ℝ) - (naVIIIH11 : ℝ)) * naHa23 < 259.141 := by
    nlinarith only [h9_hi, h11_lo, hHa_hi]
  have hdE_lo : (3.819 : ℝ) < ((naVIIIH11 : ℝ) - naVIIICI_E) * naHa23 := by
    nlinarith only [h11_lo, hE_hi, hHa_lo]
  have hdE_hi : ((naVIIIH11 : ℝ) - naVIIICI_E) * naHa23 < 3.821 := by
    nlinarith only [h11_hi, hE_lo, hHa_hi]
  have hgap_lo : (1.95103 : ℝ) < (naVIIIH22 : ℝ) - naVIIICI_E := by linarith only [h22_lo, hE_hi]
  have hgap_hi : (naVIIIH22 : ℝ) - naVIIICI_E < (1.95108 : ℝ) := by linarith only [h22_hi, hE_lo]
  have hden_pos : (0 : ℝ) < ((naVIIIH22 : ℝ) - naVIIICI_E) ^ 2 + (naVIIIH12Sq : ℝ) := by positivity
  have herr_pos : (0 : ℝ) < 264.192 - ((naDetEnergy naOrb2sIX 0 : ℝ) - (naVIIIH11 : ℝ)) * naHa23 := by
    linarith only [hI8d_hi]
  refine ⟨hE_lo, hE_hi, hI8d_lo, hI8d_hi,
    by nlinarith only [h9_lo, hE_hi, hHa_lo], by nlinarith only [h9_hi, hE_lo, hHa_hi],
    hdE_lo, hdE_hi, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hden_pos]; nlinarith only [h12_lo, h12_hi, hgap_lo, hgap_hi]
  · rw [div_lt_iff₀ hden_pos]; nlinarith only [h12_lo, h12_hi, hgap_lo, hgap_hi]
  · rw [lt_div_iff₀ herr_pos]; linarith only [hdE_lo, hI8d_lo]
  · rw [div_lt_iff₀ herr_pos]; linarith only [hdE_hi, hI8d_hi]

/-! ### 5. Exact Table 4 SZ/DZ common-core cations `Na VII`–`Na IV` and `Na IV` selective CI -/

/-- General common-core `1s² 2s² 2pⁿ` term energy at `Z = 11` with `F²_{pp}` coefficient `f2c`. -/
def naShell2pnTerm (n : ℕ) (f2c : ℚ) (R2s R2p : RadPoly) : ℚ :=
  naFrozenCoreQ + 2 * naValEffH R2s 0 + radJ R2s R2s +
    (n : ℚ) * naValEffH R2p 1 + (2 * n : ℚ) * radJ R2s R2p -
    ((n : ℚ) / 3) * radGk R2s R2p 1 +
    ((n * (n - 1) / 2 : ℕ) : ℚ) * radJ R2p R2p + f2c * radFk R2p 2

-- Exact Table 4 5-decimal SZ and DZ orbitals for Na VII (Na6+), Na VI (Na5+), Na V (Na4+), Na IV (Na3+)
def naTab4_2sVII_SZ : RadPoly := naOrb2sOrth (466247 / 100000)
def naTab4_2pVII_SZ : RadPoly := [(1, 1, 434632 / 100000)]
def naTab4_2sVII_DZ : RadPoly := naOrb2sOrth (466280 / 100000)
def naTab4_2pVII_DZ : RadPoly := [(1, 1, 411076 / 100000), (41494 / 100000, 1, 766632 / 100000)]

def naTab4_2sVI_SZ : RadPoly := naOrb2sOrth (453450 / 100000)
def naTab4_2pVI_SZ : RadPoly := [(1, 1, 416829 / 100000)]
def naTab4_2sVI_DZ : RadPoly := naOrb2sOrth (453547 / 100000)
def naTab4_2pVI_DZ : RadPoly := [(1, 1, 383275 / 100000), (63969 / 100000, 1, 705377 / 100000)]

def naTab4_2sV_SZ : RadPoly := naOrb2sOrth (440769 / 100000)
def naTab4_2pV_SZ : RadPoly := [(1, 1, 398968 / 100000)]
def naTab4_2sV_DZ : RadPoly := naOrb2sOrth (440987 / 100000)
def naTab4_2pV_DZ : RadPoly := [(1, 1, 355320 / 100000), (92731 / 100000, 1, 660831 / 100000)]

def naTab4_2sIV_SZ : RadPoly := naOrb2sOrth (428825 / 100000)
def naTab4_2pIV_SZ : RadPoly := [(1, 1, 377917 / 100000)]
def naTab4_2sIV_DZ : RadPoly := naOrb2sOrth (429300 / 100000)
def naTab4_2pIV_DZ : RadPoly := [(1, 1, 319530 / 100000), (147021 / 100000, 1, 614798 / 100000)]

def naIV_2p6_E : ℚ :=
  naFrozenCoreQ + 6 * naValEffH naTab4_2pIV_DZ 1 + 15 * radJ naTab4_2pIV_DZ naTab4_2pIV_DZ -
    (6 / 5 : ℚ) * radFk naTab4_2pIV_DZ 2

def naIV_CI_H12Sq : ℚ := (1 / 3 : ℚ) * (radGk naTab4_2sIV_DZ naTab4_2pIV_DZ 1) ^ 2

theorem sodium_table4_cations_and_naiv_exact :
    (-142.344971 : ℚ) < naShell2pnTerm 1 0 naTab4_2sVII_SZ naTab4_2pVII_SZ ∧
      naShell2pnTerm 1 0 naTab4_2sVII_SZ naTab4_2pVII_SZ < -142.344969 ∧
    (-142.358292 : ℚ) < naShell2pnTerm 1 0 naTab4_2sVII_DZ naTab4_2pVII_DZ ∧
      naShell2pnTerm 1 0 naTab4_2sVII_DZ naTab4_2pVII_DZ < -142.358290 ∧
    (-148.601524 : ℚ) < naShell2pnTerm 2 (-1 / 5) naTab4_2sVI_SZ naTab4_2pVI_SZ ∧
      naShell2pnTerm 2 (-1 / 5) naTab4_2sVI_SZ naTab4_2pVI_SZ < -148.601522 ∧
    (-148.646532 : ℚ) < naShell2pnTerm 2 (-1 / 5) naTab4_2sVI_DZ naTab4_2pVI_DZ ∧
      naShell2pnTerm 2 (-1 / 5) naTab4_2sVI_DZ naTab4_2pVI_DZ < -148.646530 ∧
    (-153.586506 : ℚ) < naShell2pnTerm 3 (-3 / 5) naTab4_2sV_SZ naTab4_2pV_SZ ∧
      naShell2pnTerm 3 (-3 / 5) naTab4_2sV_SZ naTab4_2pV_SZ < -153.586504 ∧
    (-153.689732 : ℚ) < naShell2pnTerm 3 (-3 / 5) naTab4_2sV_DZ naTab4_2pV_DZ ∧
      naShell2pnTerm 3 (-3 / 5) naTab4_2sV_DZ naTab4_2pV_DZ < -153.689730 ∧
    (-156.986480 : ℚ) < naShell2pnTerm 4 (-3 / 5) naTab4_2sIV_SZ naTab4_2pIV_SZ ∧
      naShell2pnTerm 4 (-3 / 5) naTab4_2sIV_SZ naTab4_2pIV_SZ < -156.986478 ∧
    (-157.213085 : ℚ) < naShell2pnTerm 4 (-3 / 5) naTab4_2sIV_DZ naTab4_2pIV_DZ ∧
      naShell2pnTerm 4 (-3 / 5) naTab4_2sIV_DZ naTab4_2pIV_DZ < -157.213083 ∧
    (0.613265 : ℚ) < radFk naTab4_2pIV_DZ 2 ∧ radFk naTab4_2pIV_DZ 2 < 0.613275 ∧
    (-154.675087 : ℚ) < naIV_2p6_E ∧ naIV_2p6_E < -154.675083 ∧
    (0.212885 : ℚ) < naIV_CI_H12Sq ∧ naIV_CI_H12Sq < 0.212892 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- Complete Table 5 `I₇, I₆, I₅, I₄` ionization ladder (both SZ and DZ), `Na IV` `2p⁴`
single-configuration ratio `3/2`, and selective `{2s² 2p⁴, 2p⁶} ¹S₀` CI (`Δ_D = 4.005 eV`,
`Δ_S : 10.013 → 7.454 eV`, `H₁₂ = 12.555 eV`, `Δ_prom = 69.061 eV`, `3.99%` `2p⁶` admixture,
compressed ratio `0.861`). -/
theorem sodium_cation_ladder_and_naiv_ci :
    let E_VIII : ℝ := (naVIIIH11 : ℝ)
    let E_VII_sz : ℝ := (naShell2pnTerm 1 0 naTab4_2sVII_SZ naTab4_2pVII_SZ : ℝ)
    let E_VII_dz : ℝ := (naShell2pnTerm 1 0 naTab4_2sVII_DZ naTab4_2pVII_DZ : ℝ)
    let E_VI_sz : ℝ := (naShell2pnTerm 2 (-1 / 5) naTab4_2sVI_SZ naTab4_2pVI_SZ : ℝ)
    let E_VI_dz : ℝ := (naShell2pnTerm 2 (-1 / 5) naTab4_2sVI_DZ naTab4_2pVI_DZ : ℝ)
    let E_V_sz : ℝ := (naShell2pnTerm 3 (-3 / 5) naTab4_2sV_SZ naTab4_2pV_SZ : ℝ)
    let E_V_dz : ℝ := (naShell2pnTerm 3 (-3 / 5) naTab4_2sV_DZ naTab4_2pV_DZ : ℝ)
    let E_IV_sz : ℝ := (naShell2pnTerm 4 (-3 / 5) naTab4_2sIV_SZ naTab4_2pIV_SZ : ℝ)
    let E_IV_dz : ℝ := (naShell2pnTerm 4 (-3 / 5) naTab4_2sIV_DZ naTab4_2pIV_DZ : ℝ)
    let F2 : ℝ := (radFk naTab4_2pIV_DZ 2 : ℝ)
    let dD : ℝ := (6 / 25 : ℝ) * F2 * naHa23
    let dS : ℝ := (3 / 5 : ℝ) * F2 * naHa23
    let dProm : ℝ := ((naIV_2p6_E : ℝ) - E_IV_dz) * naHa23
    let h12sq_eV2 : ℝ := (naIV_CI_H12Sq : ℝ) * naHa23 ^ 2
    let dS_ci : ℝ := (dS + dProm - Real.sqrt ((dS - dProm) ^ 2 + 4 * h12sq_eV2)) / 2
    let w_p6 : ℝ := h12sq_eV2 / ((dProm - dS_ci) ^ 2 + h12sq_eV2)
    ((3 / 5 : ℝ) - 6 / 25) / (6 / 25) = 3 / 2 ∧
      207.200 < (E_VIII - E_VII_sz) * naHa23 ∧ (E_VIII - E_VII_sz) * naHa23 < 207.202 ∧
      207.563 < (E_VIII - E_VII_dz) * naHa23 ∧ (E_VIII - E_VII_dz) * naHa23 < 207.565 ∧
      170.244 < (E_VII_sz - E_VI_sz) * naHa23 ∧ (E_VII_sz - E_VI_sz) * naHa23 < 170.246 ∧
      171.107 < (E_VII_dz - E_VI_dz) * naHa23 ∧ (E_VII_dz - E_VI_dz) * naHa23 < 171.109 ∧
      135.644 < (E_VI_sz - E_V_sz) * naHa23 ∧ (E_VI_sz - E_V_sz) * naHa23 < 135.646 ∧
      137.228 < (E_VI_dz - E_V_dz) * naHa23 ∧ (E_VI_dz - E_V_dz) * naHa23 < 137.230 ∧
      92.515 < (E_V_sz - E_IV_sz) * naHa23 ∧ (E_V_sz - E_IV_sz) * naHa23 < 92.517 ∧
      95.872 < (E_V_dz - E_IV_dz) * naHa23 ∧ (E_V_dz - E_IV_dz) * naHa23 < 95.874 ∧
      4.004 < dD ∧ dD < 4.006 ∧
      10.012 < dS ∧ dS < 10.014 ∧
      12.554 < Real.sqrt h12sq_eV2 ∧ Real.sqrt h12sq_eV2 < 12.556 ∧
      69.060 < dProm ∧ dProm < 69.062 ∧
      7.453 < dS_ci ∧ dS_ci < 7.456 ∧
      0.0398 < w_p6 ∧ w_p6 < 0.0400 ∧
      0.860 < (dS_ci - dD) / dD ∧ (dS_ci - dD) / dD < 0.862 := by
  dsimp only
  obtain ⟨_, h8_lo_q, h8_hi_q, _⟩ := sodium_viii_slater_exact
  obtain ⟨h7s_lo_q, h7s_hi_q, h7d_lo_q, h7d_hi_q, h6s_lo_q, h6s_hi_q, h6d_lo_q, h6d_hi_q,
      h5s_lo_q, h5s_hi_q, h5d_lo_q, h5d_hi_q, h4s_lo_q, h4s_hi_q, h4d_lo_q, h4d_hi_q,
      hf2_lo_q, hf2_hi_q, hp6_lo_q, hp6_hi_q, hc_lo_q, hc_hi_q⟩ :=
    sodium_table4_cations_and_naiv_exact
  have h8_lo := rat_lt_realCast (x := (-134.730290 : ℝ)) (by norm_num) h8_lo_q
  have h8_hi := realCast_lt_rat h8_hi_q (x := (-134.730288 : ℝ)) (by norm_num)
  have h7s_lo := rat_lt_realCast (x := (-142.344971 : ℝ)) (by norm_num) h7s_lo_q
  have h7s_hi := realCast_lt_rat h7s_hi_q (x := (-142.344969 : ℝ)) (by norm_num)
  have h7d_lo := rat_lt_realCast (x := (-142.358292 : ℝ)) (by norm_num) h7d_lo_q
  have h7d_hi := realCast_lt_rat h7d_hi_q (x := (-142.358290 : ℝ)) (by norm_num)
  have h6s_lo := rat_lt_realCast (x := (-148.601524 : ℝ)) (by norm_num) h6s_lo_q
  have h6s_hi := realCast_lt_rat h6s_hi_q (x := (-148.601522 : ℝ)) (by norm_num)
  have h6d_lo := rat_lt_realCast (x := (-148.646532 : ℝ)) (by norm_num) h6d_lo_q
  have h6d_hi := realCast_lt_rat h6d_hi_q (x := (-148.646530 : ℝ)) (by norm_num)
  have h5s_lo := rat_lt_realCast (x := (-153.586506 : ℝ)) (by norm_num) h5s_lo_q
  have h5s_hi := realCast_lt_rat h5s_hi_q (x := (-153.586504 : ℝ)) (by norm_num)
  have h5d_lo := rat_lt_realCast (x := (-153.689732 : ℝ)) (by norm_num) h5d_lo_q
  have h5d_hi := realCast_lt_rat h5d_hi_q (x := (-153.689730 : ℝ)) (by norm_num)
  have h4s_lo := rat_lt_realCast (x := (-156.986480 : ℝ)) (by norm_num) h4s_lo_q
  have h4s_hi := realCast_lt_rat h4s_hi_q (x := (-156.986478 : ℝ)) (by norm_num)
  have h4d_lo := rat_lt_realCast (x := (-157.213085 : ℝ)) (by norm_num) h4d_lo_q
  have h4d_hi := realCast_lt_rat h4d_hi_q (x := (-157.213083 : ℝ)) (by norm_num)
  have hf2_lo := rat_lt_realCast (x := (0.613265 : ℝ)) (by norm_num) hf2_lo_q
  have hf2_hi := realCast_lt_rat hf2_hi_q (x := (0.613275 : ℝ)) (by norm_num)
  have hp6_lo := rat_lt_realCast (x := (-154.675087 : ℝ)) (by norm_num) hp6_lo_q
  have hp6_hi := realCast_lt_rat hp6_hi_q (x := (-154.675083 : ℝ)) (by norm_num)
  have hc_lo := rat_lt_realCast (x := (0.212885 : ℝ)) (by norm_num) hc_lo_q
  have hc_hi := realCast_lt_rat hc_hi_q (x := (0.212892 : ℝ)) (by norm_num)
  obtain ⟨hHa_lo, hHa_hi⟩ := naHa23_bounds
  set dD := (6 / 25 : ℝ) * (radFk naTab4_2pIV_DZ 2 : ℝ) * naHa23
  set dS := (3 / 5 : ℝ) * (radFk naTab4_2pIV_DZ 2 : ℝ) * naHa23
  set dProm := ((naIV_2p6_E : ℝ) - (naShell2pnTerm 4 (-3 / 5) naTab4_2sIV_DZ naTab4_2pIV_DZ : ℝ)) * naHa23
  set h12sq := (naIV_CI_H12Sq : ℝ) * naHa23 ^ 2
  have hdD_lo : (4.0049 : ℝ) < dD := by dsimp [dD]; nlinarith only [hf2_lo, hHa_lo]
  have hdD_hi : dD < (4.0054 : ℝ) := by dsimp [dD]; nlinarith only [hf2_lo, hf2_hi, hHa_lo, hHa_hi]
  have hdS_lo : (10.0124 : ℝ) < dS := by dsimp [dS]; nlinarith only [hf2_lo, hHa_lo]
  have hdS_hi : dS < (10.0133 : ℝ) := by dsimp [dS]; nlinarith only [hf2_lo, hf2_hi, hHa_lo, hHa_hi]
  have hdP_lo : (69.0604 : ℝ) < dProm := by dsimp [dProm]; nlinarith only [hp6_lo, h4d_hi, hHa_lo]
  have hdP_hi : dProm < (69.0613 : ℝ) := by dsimp [dProm]; nlinarith only [hp6_hi, h4d_lo, hHa_hi]
  have hHa2_lo : (740.4241 : ℝ) < naHa23 ^ 2 := by nlinarith only [hHa_lo]
  have hHa2_hi : naHa23 ^ 2 < (740.4243 : ℝ) := by nlinarith only [hHa_lo, hHa_hi]
  have hh12_lo : (157.624 : ℝ) < h12sq := by dsimp [h12sq]; nlinarith only [hc_lo, hHa2_lo]
  have hh12_hi : h12sq < (157.632 : ℝ) := by dsimp [h12sq]; nlinarith only [hc_lo, hc_hi, hHa2_lo, hHa2_hi]
  set disc := (dS - dProm) ^ 2 + 4 * h12sq
  have hdiff_lo : (-59.0489 : ℝ) < dS - dProm := by linarith only [hdS_lo, hdP_hi]
  have hdiff_hi : dS - dProm < (-59.0471 : ℝ) := by linarith only [hdS_hi, hdP_lo]
  have hsq_lo : (64.1642 : ℝ) < Real.sqrt disc :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hdiff_lo, hdiff_hi, hh12_lo])
  have hsq_hi : Real.sqrt disc < (64.1665 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by nlinarith only [hdiff_lo, hdiff_hi, hh12_hi])
  set dS_ci := (dS + dProm - Real.sqrt disc) / 2
  have hci_lo : (7.4531 : ℝ) < dS_ci := by dsimp [dS_ci]; linarith only [hdS_lo, hdP_lo, hsq_hi]
  have hci_hi : dS_ci < (7.4553 : ℝ) := by dsimp [dS_ci]; linarith only [hdS_hi, hdP_hi, hsq_lo]
  have hgap_lo : (61.6050 : ℝ) < dProm - dS_ci := by linarith only [hdP_lo, hci_hi]
  have hgap_hi : dProm - dS_ci < (61.6083 : ℝ) := by linarith only [hdP_hi, hci_lo]
  have hden_pos : (0 : ℝ) < (dProm - dS_ci) ^ 2 + h12sq := by positivity
  refine ⟨by norm_num,
    by nlinarith only [h8_lo, h7s_hi, hHa_lo], by nlinarith only [h8_hi, h7s_lo, hHa_hi],
    by nlinarith only [h8_lo, h7d_hi, hHa_lo], by nlinarith only [h8_hi, h7d_lo, hHa_hi],
    by nlinarith only [h7s_lo, h6s_hi, hHa_lo], by nlinarith only [h7s_hi, h6s_lo, hHa_hi],
    by nlinarith only [h7d_lo, h6d_hi, hHa_lo], by nlinarith only [h7d_hi, h6d_lo, hHa_hi],
    by nlinarith only [h6s_lo, h5s_hi, hHa_lo], by nlinarith only [h6s_hi, h5s_lo, hHa_hi],
    by nlinarith only [h6d_lo, h5d_hi, hHa_lo], by nlinarith only [h6d_hi, h5d_lo, hHa_hi],
    by nlinarith only [h5s_lo, h4s_hi, hHa_lo], by nlinarith only [h5s_hi, h4s_lo, hHa_hi],
    by nlinarith only [h5d_lo, h4d_hi, hHa_lo], by nlinarith only [h5d_hi, h4d_lo, hHa_hi],
    by linarith only [hdD_lo], by linarith only [hdD_hi],
    by linarith only [hdS_lo], by linarith only [hdS_hi],
    by rw [Real.lt_sqrt (by norm_num)]; linarith only [hh12_lo],
    by rw [Real.sqrt_lt' (by norm_num)]; linarith only [hh12_hi],
    by linarith only [hdP_lo], by linarith only [hdP_hi],
    by linarith only [hci_lo], by linarith only [hci_hi], ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hden_pos]; nlinarith only [hh12_lo, hh12_hi, hgap_lo, hgap_hi]
  · rw [div_lt_iff₀ hden_pos]; nlinarith only [hh12_lo, hh12_hi, hgap_lo, hgap_hi]
  · rw [lt_div_iff₀ (by linarith only [hdD_lo])]; nlinarith only [hci_lo, hdD_hi]
  · rw [div_lt_iff₀ (by linarith only [hdD_lo])]; nlinarith only [hci_hi, hdD_lo]

end DoubleSpacetimeTheory
