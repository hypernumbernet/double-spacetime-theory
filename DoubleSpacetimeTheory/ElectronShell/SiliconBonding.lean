import DoubleSpacetimeTheory.ElectronShell.SiliconResponse
import DoubleSpacetimeTheory.ElectronShell.AluminiumBonding
import DoubleSpacetimeTheory.ElectronShell.CarbonBonding

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Silicon bonding: tetrahedral angle and composite statistics

The four vectors `(1,1,1)`, `(1,-1,-1)`, `(-1,1,-1)`, `(-1,-1,1)` have squared length `3`
and mutual dot product `-1`, so `cos θ = -1/3`.
`²⁸Si` and `³⁰Si` are composite bosons; `²⁹Si` is a composite fermion.
-/

namespace DoubleSpacetimeTheory

theorem silicon_tetrahedral_angle :
    ((1 : ℚ) * 1 + 1 * 1 + 1 * 1) = 3 ∧
      ((1 : ℚ) * 1 + 1 * -1 + 1 * -1) = -1 ∧
      ((1 : ℚ) * -1 + 1 * 1 + 1 * -1) = -1 ∧
      ((1 : ℚ) * -1 + 1 * -1 + 1 * 1) = -1 ∧
      ((1 : ℚ) * -1 + -1 * 1 + -1 * -1) = -1 ∧
      ((1 : ℚ) * -1 + -1 * -1 + -1 * 1) = -1 ∧
      (-1 : ℚ) * -1 + -1 * 1 + 1 * -1 = -1 ∧
      (-1 : ℚ) / 3 = -1 / 3 := by
  norm_num

/-! ### Zero-parameter `z = 4` empty-core metal -/

/-- Stated ten-electron core radius of `Si⁴⁺`, `r_c = 1.0776 a₀`. -/
noncomputable abbrev siMetalRc : ℝ := 1.0776

noncomputable def siMetalEnergy (rs : ℝ) : ℝ :=
  cMetalKinCoeff / rs ^ 2 - cMetalExMadCoeff / rs +
    (3 / 2 : ℝ) * siMetalRc ^ 2 / rs ^ 3 - 0.44 / (rs + 7.8)

/-- The printed sum-of-squares identity at `z = 4` and `r_c = 1.0776 a₀`. -/
theorem silicon_metal_sos_identity (rs : ℝ) :
    (0.875 : ℝ) * rs ^ 3 - 2.716 * rs ^ 2 + 1.1049 * rs + 1.7418 =
      0.875 * rs * (rs - 1.85) ^ 2 + 0.5215 * (rs - 1.82) ^ 2 +
        0.0084725 * rs + 0.0143834 := by
  ring

/-- For every `r_s > 0`, the `z = 4` empty-core energy of silicon lies above `-0.9315 Ha`,
so four times its magnitude stays below `101.39 eV`, short of
`I₁+I₂+I₃+I₄`, and the cohesive energy stays below `-1.74 eV/atom`. -/
theorem silicon_tetravalent_metal_globally_unbound {rs : ℝ} (hrs : 0 < rs) :
    let I1234 : ℝ := nist_Si_I1 + nist_Si_I2 + nist_Si_I3 + nist_Si_I4
    (-0.9315 : ℝ) < siMetalEnergy rs ∧
      4 * (0.9315 : ℝ) * hartree < 101.39 ∧
      (101.39 : ℝ) < I1234 ∧
      (-I1234) - 4 * siMetalEnergy rs * hartree < -1.74 := by
  dsimp only
  obtain ⟨_, _, hkin_lo, _, _, hem_hi⟩ := cMetal_coeff_brackets
  have hcorr : 0.44 / (rs + 7.8) < (0.0565 : ℝ) := by
    have hpos : 0 < rs + 7.8 := by linarith
    rw [div_lt_iff₀ hpos]; linarith
  have hpoly : (-0.875 : ℝ) <
      cMetalKinCoeff / rs ^ 2 - cMetalExMadCoeff / rs + (3 / 2 : ℝ) * siMetalRc ^ 2 / rs ^ 3 := by
    have heq : cMetalKinCoeff / rs ^ 2 - cMetalExMadCoeff / rs +
        (3 / 2 : ℝ) * siMetalRc ^ 2 / rs ^ 3 =
        (cMetalKinCoeff * rs - cMetalExMadCoeff * rs ^ 2 + (3 / 2 : ℝ) * siMetalRc ^ 2) / rs ^ 3 := by
      field_simp [hrs.ne']
    rw [heq, lt_div_iff₀ (pow_pos hrs 3)]
    have hsos : (0 : ℝ) < 0.875 * rs * (rs - 1.85) ^ 2 + 0.5215 * (rs - 1.82) ^ 2 +
        0.0084725 * rs + 0.0143834 := by
      have h1 : 0 ≤ 0.875 * rs * (rs - 1.85) ^ 2 := by positivity
      have h2 : 0 ≤ 0.5215 * (rs - 1.82) ^ 2 := by positivity
      linarith
    have hid := silicon_metal_sos_identity rs
    have hmono :
        1.1049 * rs - 2.716 * rs ^ 2 + 1.7418 <
          cMetalKinCoeff * rs - cMetalExMadCoeff * rs ^ 2 + (3 / 2 : ℝ) * siMetalRc ^ 2 := by
      have hrc' : (1.7418 : ℝ) < (3 / 2 : ℝ) * siMetalRc ^ 2 := by
        norm_num [siMetalRc]
      have hem' : cMetalExMadCoeff < (2.716 : ℝ) := by linarith only [hem_hi]
      nlinarith only [hrs, hkin_lo, hem', hrc']
    linarith only [hsos, hid, hmono]
  have hE : (-0.9315 : ℝ) < siMetalEnergy rs := by
    unfold siMetalEnergy; linarith only [hpoly, hcorr]
  have hHa_hi : hartree < (27.2114 : ℝ) := by
    norm_num [hartree, alpha, me, cLight, eCharge]
  have hI : (103.13232 : ℝ) = nist_Si_I1 + nist_Si_I2 + nist_Si_I3 + nist_Si_I4 := by
    norm_num [nist_Si_I1, nist_Si_I2, nist_Si_I3, nist_Si_I4]
  refine ⟨hE, ?_, ?_, ?_⟩
  · nlinarith only [hHa_hi]
  · linarith only [hI]
  · nlinarith only [hE, hHa_hi, hI]

/-- `A + Z` exchange parity. Odd `Z` does not flip these three: `28+14`, `29+14`, `30+14`. -/
theorem silicon_composite_statistics :
    (28 + 14 = 42) ∧ ((-1 : ℤ) ^ (28 + 14) = 1) ∧
      (29 + 14 = 43) ∧ ((-1 : ℤ) ^ (29 + 14) = -1) ∧
      (30 + 14 = 44) ∧ ((-1 : ℤ) ^ (30 + 14) = 1) := by
  norm_num

end DoubleSpacetimeTheory
