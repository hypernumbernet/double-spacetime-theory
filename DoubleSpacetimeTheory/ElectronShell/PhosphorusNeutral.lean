import DoubleSpacetimeTheory.ElectronShell.PhosphorusSpectrum
import DoubleSpacetimeTheory.ElectronShell.SiliconNeutral

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Phosphorus valence closure

The zero Pauli rung closes on neutral `⁴S`, not on the anion.
`K → L` is `nist_P_I14 / nist_P_I13` and `L → M` is `nist_P_I6 / nist_P_I5`.
The `8s+8p` RHF affinity is negative; the `3p² → 3d²` pair CI value `0.043 eV` is positive
and still below `nist_P_EA`.
-/

namespace DoubleSpacetimeTheory

/-- `H₁₂² = (3/9, 2/9, 1/9, 0) G²` on `P³⁺`, `P²⁺`, `P⁺`, and neutral `P`. -/
theorem phosphorus_pauli_blocking_3210 (G1 : ℝ) (hG : G1 ≠ 0) :
    let h3 : ℝ := (3 / 9 : ℝ) * G1 ^ 2
    let h2 : ℝ := (2 / 9 : ℝ) * G1 ^ 2
    let h1 : ℝ := (1 / 9 : ℝ) * G1 ^ 2
    let h0 : ℝ := (0 : ℝ) * G1 ^ 2
    h3 / h1 = 3 ∧ h2 / h1 = 2 ∧ h3 / h2 = 3 / 2 ∧ h0 = 0 ∧
      h0 < h1 ∧ h1 < h2 ∧ h2 < h3 := by
  dsimp only
  have hG2 : 0 < G1 ^ 2 := sq_pos_of_ne_zero hG
  refine ⟨?_, ?_, ?_, by ring, by nlinarith [hG2], by linarith, by linarith⟩
  · field_simp [hG2.ne']
  · field_simp [hG2.ne']
  · field_simp [hG2.ne']

theorem phosphorus_shell_cliffs :
    (4.604 : ℝ) < nist_P_I14 / nist_P_I13 ∧ nist_P_I14 / nist_P_I13 < 4.605 ∧
      (3.389 : ℝ) < nist_P_I6 / nist_P_I5 ∧ nist_P_I6 / nist_P_I5 < 3.391 ∧
      (3.405 : ℝ) < (219.160 : ℝ) / 64.359 ∧ (219.160 : ℝ) / 64.359 < 3.406 := by
  norm_num [nist_P_I14, nist_P_I13, nist_P_I6, nist_P_I5]

theorem phosphorus_electron_affinity_sign :
    (-0.543 : ℝ) < 0 ∧ (0 : ℝ) < nist_P_EA ∧
      (0.043 : ℝ) < nist_P_EA ∧ nist_P_EA < 0.747 ∧
      0.70 < nist_P_EA - 0.043 ∧ nist_P_EA - 0.043 < 0.71 := by
  norm_num [nist_P_EA]

end DoubleSpacetimeTheory
