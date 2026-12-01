import DoubleSpacetimeTheory.Algebra.DualMap
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Rotors

Boost bivectors square to `+1` and rotation bivectors square to `-1`.
On one axis the closed forms multiply by the addition formulas.
Off an axis, `p\, iΓ_a + q\, Γ_b` squares to `p² - q²`.
-/

set_option linter.unusedSimpArgs false

open Real TensorProduct Algebra.TensorProduct

namespace DoubleSpacetimeTheory

lemma boost_generator_sq : biI * biI = 1 ∧ biJ * biJ = 1 ∧ biK * biK = 1 :=
  ⟨biI_sq, biJ_sq, biK_sq⟩

lemma rotation_generator_sq : bI * bI = -1 ∧ bJ * bJ = -1 ∧ bK * bK = -1 :=
  ⟨bI_sq, bJ_sq, bK_sq⟩

/-- The spatial bivectors are the usual frame products `e3 e2`, `e1 e3`, `e2 e1`. -/
lemma spatial_bivectors : e3 * e2 = bI ∧ e1 * e3 = bJ ∧ e2 * e1 = bK := by
  refine ⟨?_, ?_, ?_⟩
  · simp [e3, e2, bI, pure, tmul_mul_tmul, qK_sq, qK_mul_qJ, neg_tmul, tmul_neg, neg_neg,
      qOne_eq_one, one_def]
  · simp [e1, e3, bJ, pure, tmul_mul_tmul, qK_sq, qI_mul_qK, neg_tmul, tmul_neg, neg_neg,
      qOne_eq_one, one_def]
  · simp [e2, e1, bK, pure, tmul_mul_tmul, qK_sq, qJ_mul_qI, neg_tmul, tmul_neg, neg_neg,
      qOne_eq_one, one_def]

lemma boost_add (p q : ℝ) :
    (cosh p • (1 : Bi) + sinh p • biI) * (cosh q • 1 + sinh q • biI) =
      cosh (p + q) • 1 + sinh (p + q) • biI := by
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, biI_sq, mul_one, one_mul, smul_add,
    smul_smul]
  have hperm :
      (cosh q * cosh p) • (1 : Bi) + (cosh q * sinh p) • biI +
        ((sinh q * cosh p) • biI + (sinh q * sinh p) • 1) =
        ((cosh p * cosh q) • 1 + (sinh p * sinh q) • 1) +
          ((sinh p * cosh q) • biI + (cosh p * sinh q) • biI) := by
    rw [mul_comm (cosh q) (cosh p), mul_comm (cosh q) (sinh p), mul_comm (sinh q) (cosh p),
      mul_comm (sinh q) (sinh p)]
    abel
  rw [hperm, ← add_smul, ← add_smul, ← cosh_add, ← sinh_add]

lemma rotation_add (p q : ℝ) :
    (cos p • (1 : Bi) + sin p • bI) * (cos q • 1 + sin q • bI) =
      cos (p + q) • 1 + sin (p + q) • bI := by
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, bI_sq, mul_one, one_mul, smul_add,
    smul_smul, neg_smul]
  have hperm :
      (cos q * cos p) • (1 : Bi) + (cos q * sin p) • bI +
        ((sin q * cos p) • bI + (sin q * sin p) • -1) =
        ((cos p * cos q) • 1 - (sin p * sin q) • 1) +
          ((sin p * cos q) • bI + (cos p * sin q) • bI) := by
    rw [mul_comm (cos q) (cos p), mul_comm (cos q) (sin p), mul_comm (sin q) (cos p),
      mul_comm (sin q) (sin p), smul_neg, sub_eq_add_neg]
    abel
  rw [hperm, ← sub_smul, ← add_smul, ← cos_add, ← sin_add]

/-- Same-axis boost and rotation rotors commute, so the exponential splits. -/
lemma same_axis_comm (φ θ : ℝ) :
    (cosh φ • (1 : Bi) + sinh φ • biI) * (cos θ • 1 + sin θ • bI) =
      (cos θ • 1 + sin θ • bI) * (cosh φ • 1 + sinh φ • biI) := by
  let A : Bi := cosh φ • 1
  let B : Bi := sinh φ • biI
  let C : Bi := cos θ • 1
  let D : Bi := sin θ • bI
  change (A + B) * (C + D) = (C + D) * (A + B)
  simp only [mul_add, add_mul]
  have hAD : A * D = D * A := by
    simp [A, D, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_smul, mul_comm]
  have hBC : B * C = C * B := by
    simp [B, C, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_smul, mul_comm]
  have hBD : B * D = D * B := by
    simp [B, D, smul_mul_assoc, mul_smul_comm, smul_smul, biI_comm_bI, mul_comm]
  have hAC : A * C = C * A := by
    simp [A, C, smul_smul, mul_one, one_mul, mul_comm]
  rw [hAD, hBC, hBD, hAC]
  abel

lemma offAxis_I_J (p q : ℝ) :
    (p • biI + q • bJ) * (p • biI + q • bJ) = (p * p - q * q) • (1 : Bi) :=
  offAxis_sq p q

lemma biJ_mul_bK : biJ * bK = -(bK * biJ) := by
  simp [biJ, bK, pure, tmul_mul_tmul, qI_mul_qK, qK_mul_qI, qJ_mul_qK, qK_mul_qJ, tmul_neg,
    neg_tmul, neg_neg]

lemma biK_mul_bI : biK * bI = -(bI * biK) := by
  simp [biK, bI, pure, tmul_mul_tmul, qI_sq, qK_mul_qI, qI_mul_qK, tmul_neg, neg_tmul, neg_neg]

lemma offAxis_J_K (p q : ℝ) :
    (p • biJ + q • bK) * (p • biJ + q • bK) = (p * p - q * q) • (1 : Bi) := by
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, biJ_sq, bK_sq, biJ_mul_bK,
    smul_add, smul_smul, smul_neg, mul_comm q p, neg_smul, add_assoc, sub_eq_add_neg]
  abel_nf
  rw [← smul_assoc, ← add_smul]

lemma offAxis_K_I (p q : ℝ) :
    (p • biK + q • bI) * (p • biK + q • bI) = (p * p - q * q) • (1 : Bi) := by
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, biK_sq, bI_sq, biK_mul_bI,
    smul_add, smul_smul, smul_neg, mul_comm q p, neg_smul, add_assoc, sub_eq_add_neg]
  abel_nf
  rw [← smul_assoc, ← add_smul]

/-- `J_ε = iI + √(1+ε²) J` squares to `-ε²`, and `ε = 0` is null. -/
lemma parabolic_sq (ε : ℝ) :
    (biI + Real.sqrt (1 + ε * ε) • bJ) * (biI + Real.sqrt (1 + ε * ε) • bJ) =
      (-(ε * ε)) • (1 : Bi) := by
  have h := offAxis_sq 1 (Real.sqrt (1 + ε * ε))
  simp only [one_smul, one_mul] at h
  have hsq : Real.sqrt (1 + ε * ε) * Real.sqrt (1 + ε * ε) = 1 + ε * ε := by
    rw [← pow_two, Real.sq_sqrt (add_nonneg zero_le_one (mul_self_nonneg ε))]
  rw [hsq] at h
  simpa [sub_eq_add_neg, sub_add_cancel] using h

lemma null_generator_sq : (biI + bJ) * (biI + bJ) = 0 := by
  have h := offAxis_sq 1 1
  simp [one_smul] at h
  simpa [sub_self] using h

lemma commutator_off_axis : biI * bJ ≠ bJ * biI := by
  intro h
  have hz : biI * bJ = 0 := by
    have heq : biI * bJ = -(biI * bJ) := by
      rw [h]
      have hz' : biI * bJ = -(bJ * biI) := biI_mul_bJ
      rw [h] at hz'
      exact hz'
    have hsum : biI * bJ + biI * bJ = 0 := by
      conv_lhs => arg 1; rw [heq]
      exact neg_add_cancel _
    rw [← two_smul ℝ] at hsum
    exact (smul_eq_zero.mp hsum).resolve_left two_ne_zero
  have hprod : biI * bJ = qI ⊗ₜ[ℝ] qK := by
    simp [biI, bJ, pure, tmul_mul_tmul, qI_mul_qJ, qOne_eq_one]
  rw [hprod] at hz
  let f := QuaternionAlgebra.imIₗ (-1 : ℝ) 0 (-1 : ℝ)
  let g := QuaternionAlgebra.imKₗ (-1 : ℝ) 0 (-1 : ℝ)
  have hcoord : (LinearMap.mul' ℝ ℝ ∘ₗ TensorProduct.map f g) (qI ⊗ₜ[ℝ] qK) = 1 := by
    simp [f, g, qI, qK, QuaternionAlgebra.imIₗ, QuaternionAlgebra.imKₗ]
  rw [hz] at hcoord
  simp at hcoord

end DoubleSpacetimeTheory
