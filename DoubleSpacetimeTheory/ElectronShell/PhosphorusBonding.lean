import DoubleSpacetimeTheory.ElectronShell.PhosphorusResponse
import DoubleSpacetimeTheory.ElectronShell.SiliconBonding
import DoubleSpacetimeTheory.ElectronShell.NitrogenBonding

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Phosphorus bonding statistics

`³¹P` (`A + Z = 46`) is a composite boson. The cation `³¹P⁺` (`31 + 14 = 45`) is a fermion.
Odd `Z` flips the nuclear exchange parity relative to `(-1)^A`.
The `z = 5` empty-core metal at `r_c = 0.97212 a₀` is unbound at every density.
-/

namespace DoubleSpacetimeTheory

theorem phosphorus_composite_statistics :
    (31 + 15 = 46) ∧ ((-1 : ℤ) ^ (31 + 15) = 1) ∧
      (31 + 14 = 45) ∧ ((-1 : ℤ) ^ (31 + 14) = -1) ∧
      ((-1 : ℤ) ^ 31 = -1) ∧
      (-1 : ℤ) ^ (31 + 15) = -(-1 : ℤ) ^ 31 := by
  norm_num

/-! ### Zero-parameter `z = 5` empty-core metal -/

/-- Stated ten-electron core radius of `P⁵⁺`, `r_c = 0.97212 a₀`. -/
noncomputable abbrev pMetalRc : ℝ := 0.97212

noncomputable def pMetalEnergy (rs : ℝ) : ℝ :=
  nMetalKinCoeff / rs ^ 2 - nMetalExMadCoeff / rs +
    (3 / 2 : ℝ) * pMetalRc ^ 2 / rs ^ 3 - 0.44 / (rs + 7.8)

/-- The printed sum-of-squares identity at `z = 5` and `r_c = 0.97212 a₀`. -/
theorem phosphorus_metal_sos_identity (rs : ℝ) :
    (1.16 : ℝ) * rs ^ 3 - 3.078 * rs ^ 2 + 1.1049 * rs + 1.4175 =
      1.16 * rs * (rs - 1.55) ^ 2 + 0.518 * (rs - 1.64) ^ 2 +
        0.01704 * rs + 0.0242872 := by
  ring

/-- For every `r_s > 0`, the `z = 5` empty-core energy of phosphorus lies above `-1.2165 Ha`,
so five times its magnitude stays below `165.514 eV`, short of `I₁+…+I₅`, and the cohesive
energy stays below `-11.41 eV/atom`. -/
theorem phosphorus_pentavalent_metal_globally_unbound {rs : ℝ} (hrs : 0 < rs) :
    let I12345 : ℝ := nist_P_I1 + nist_P_I2 + nist_P_I3 + nist_P_I4 + nist_P_I5
    (-1.2165 : ℝ) < pMetalEnergy rs ∧
      5 * (1.2165 : ℝ) * hartree < 165.514 ∧
      (165.514 : ℝ) < I12345 ∧
      (-I12345) - 5 * pMetalEnergy rs * hartree < -11.41 := by
  dsimp only
  obtain ⟨_, _, hkin_lo, _, _, hem_hi⟩ := nMetal_coeff_brackets
  have hcorr : 0.44 / (rs + 7.8) < (0.0565 : ℝ) := by
    have hpos : 0 < rs + 7.8 := by linarith
    rw [div_lt_iff₀ hpos]; linarith
  have hpoly : (-1.16 : ℝ) <
      nMetalKinCoeff / rs ^ 2 - nMetalExMadCoeff / rs + (3 / 2 : ℝ) * pMetalRc ^ 2 / rs ^ 3 := by
    have heq : nMetalKinCoeff / rs ^ 2 - nMetalExMadCoeff / rs +
        (3 / 2 : ℝ) * pMetalRc ^ 2 / rs ^ 3 =
        (nMetalKinCoeff * rs - nMetalExMadCoeff * rs ^ 2 + (3 / 2 : ℝ) * pMetalRc ^ 2) / rs ^ 3 := by
      field_simp [hrs.ne']
    rw [heq, lt_div_iff₀ (pow_pos hrs 3)]
    have hsos : (0 : ℝ) < 1.16 * rs * (rs - 1.55) ^ 2 + 0.518 * (rs - 1.64) ^ 2 +
        0.01704 * rs + 0.0242872 := by
      have h1 : 0 ≤ 1.16 * rs * (rs - 1.55) ^ 2 := by positivity
      have h2 : 0 ≤ 0.518 * (rs - 1.64) ^ 2 := by positivity
      linarith
    have hid := phosphorus_metal_sos_identity rs
    have hmono :
        1.1049 * rs - 3.078 * rs ^ 2 + 1.4175 <
          nMetalKinCoeff * rs - nMetalExMadCoeff * rs ^ 2 + (3 / 2 : ℝ) * pMetalRc ^ 2 := by
      have hrc' : (1.4175 : ℝ) < (3 / 2 : ℝ) * pMetalRc ^ 2 := by norm_num [pMetalRc]
      have hem' : nMetalExMadCoeff < (3.078 : ℝ) := by linarith only [hem_hi]
      nlinarith only [hrs, hkin_lo, hem', hrc']
    linarith only [hsos, hid, hmono]
  have hE : (-1.2165 : ℝ) < pMetalEnergy rs := by
    unfold pMetalEnergy; linarith only [hpoly, hcorr]
  have hHa_hi : hartree < (27.21139 : ℝ) := by
    norm_num [hartree, alpha, me, cLight, eCharge]
  have hI : (176.927796 : ℝ) = nist_P_I1 + nist_P_I2 + nist_P_I3 + nist_P_I4 + nist_P_I5 := by
    norm_num [nist_P_I1, nist_P_I2, nist_P_I3, nist_P_I4, nist_P_I5]
  refine ⟨hE, ?_, ?_, ?_⟩
  · nlinarith only [hHa_hi]
  · linarith only [hI]
  · nlinarith only [hE, hHa_hi, hI]

end DoubleSpacetimeTheory
