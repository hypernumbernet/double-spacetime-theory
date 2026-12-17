import DoubleSpacetimeTheory.ElectronShell.SiliconSpectrum
import DoubleSpacetimeTheory.ElectronShell.AluminiumNeutral

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Silicon valence closure: Pauli `3 : 2 : 1 : 0`, the `L → M` cliff, and `Si⁻`

`Si⁻` occupies the fourth orthogonal `3p` rung, so the squared pair coupling is `0`.
Ratios use NIST identifiers or the printed RHF ledger values `165.441 / 44.605`.
-/

namespace DoubleSpacetimeTheory

/-- Eq. `pauli-3210`: `H₁₂² = (3/9, 2/9, 1/9, 0) G²` on `Si²⁺`, `Si⁺`, `Si`, `Si⁻`. -/
theorem silicon_pauli_blocking_3210 (G1 : ℝ) (hG : G1 ≠ 0) :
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

/-- `K → L` and `L → M` cliffs. NIST `I₁₃/I₁₂` and `I₅/I₄`, and the RHF ledger `165.441/44.605`. -/
theorem silicon_shell_cliffs :
    (4.657 : ℝ) < nist_Si_I13 / nist_Si_I12 ∧ nist_Si_I13 / nist_Si_I12 < 4.658 ∧
      (3.694 : ℝ) < nist_Si_I5 / nist_Si_I4 ∧ nist_Si_I5 / nist_Si_I4 < 3.695 ∧
      (3.708 : ℝ) < (165.441 : ℝ) / 44.605 ∧ (165.441 : ℝ) / 44.605 < 3.710 := by
  norm_num [nist_Si_I13, nist_Si_I12, nist_Si_I5, nist_Si_I4]

/-- `Si⁻`: the `{3p³, 3p 3d²}` value `1.398 eV` lies `8.5 meV` above `nist_Si_EA`, and the
`8s+8p` RHF value `0.959 eV` lies below it. -/
theorem silicon_electron_affinity_sign :
    (0.008 : ℝ) < 1.398 - nist_Si_EA ∧ 1.398 - nist_Si_EA < 0.009 ∧
      (0.959 : ℝ) < nist_Si_EA ∧ nist_Si_EA < 1.390 := by
  norm_num [nist_Si_EA]

end DoubleSpacetimeTheory
