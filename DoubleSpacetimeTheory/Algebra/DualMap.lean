import DoubleSpacetimeTheory.Algebra.Cl31

/-!
# The dual map

Right-multiplication by the pseudoscalar reverses the time axis and preserves the
Minkowski square of a grade-one vector.
-/

set_option linter.unusedSimpArgs false

open TensorProduct Algebra.TensorProduct

namespace DoubleSpacetimeTheory

local notation "i" => pseudoscalar

lemma pseudoscalar_sq : i * i = -1 := by
  simp [pseudoscalar, pure, Algebra.TensorProduct.tmul_mul_tmul, qI_sq, neg_tmul, one_def,
    qOne_eq_one]

lemma e0_mul_pseudoscalar : e0 * i = -dual0 := by
  simp [e0, dual0, pseudoscalar, pure, Algebra.TensorProduct.tmul_mul_tmul, qJ_mul_qI, qOne_eq_one,
    neg_tmul]

lemma e1_mul_pseudoscalar : e1 * i = dual1 := by
  simp [e1, dual1, pseudoscalar, pure, Algebra.TensorProduct.tmul_mul_tmul, qK_mul_qI,
    qOne_mul_qI, qOne_eq_one]

lemma e2_mul_pseudoscalar : e2 * i = dual2 := by
  simp [e2, dual2, pseudoscalar, pure, Algebra.TensorProduct.tmul_mul_tmul, qK_mul_qI,
    qOne_mul_qJ, qOne_eq_one]

lemma e3_mul_pseudoscalar : e3 * i = dual3 := by
  simp [e3, dual3, pseudoscalar, pure, Algebra.TensorProduct.tmul_mul_tmul, qK_mul_qI,
    qOne_mul_qK, qOne_eq_one]

/-- `(ct\, j)\, i = -ct\, k`. -/
lemma time_reversal (c t : ℝ) : (c * t) • e0 * i = -((c * t) • dual0) := by
  rw [smul_mul_assoc, e0_mul_pseudoscalar, smul_neg]

lemma pseudoscalar_anticomm_gen :
    i * e0 = -(e0 * i) ∧ i * e1 = -(e1 * i) ∧ i * e2 = -(e2 * i) ∧ i * e3 = -(e3 * i) := by
  simp [e0, e1, e2, e3, pseudoscalar, pure, Algebra.TensorProduct.tmul_mul_tmul, qI_sq, qJ_sq,
    qK_sq, qI_mul_qJ, qJ_mul_qI, qI_mul_qK, qK_mul_qI, qJ_mul_qK, qK_mul_qJ, qOne_eq_one,
    neg_tmul, tmul_neg, neg_neg]

lemma pseudoscalar_anticomm_grade1 (t x y z : ℝ) :
    i * (t • e0 + x • e1 + y • e2 + z • e3) =
      -((t • e0 + x • e1 + y • e2 + z • e3) * i) := by
  have h := pseudoscalar_anticomm_gen
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, h.1, h.2.1, h.2.2.1, h.2.2.2,
    smul_neg, neg_add]

/-- Right-multiplication by `i` preserves the square of anything that anticommutes with it. -/
lemma square_preserved_of_anticomm {X : Bi} (h : i * X = -(X * i)) :
    (X * i) * (X * i) = X * X := by
  calc (X * i) * (X * i)
      = X * ((i * X) * i) := by simp [mul_assoc]
    _ = X * ((-(X * i)) * i) := by rw [h]
    _ = -(X * ((X * i) * i)) := by simp [neg_mul, mul_neg]
    _ = -((X * X) * (i * i)) := by simp [mul_assoc]
    _ = X * X := by rw [pseudoscalar_sq]; simp

/-- The dual image of a grade-one vector has the same Minkowski square. -/
lemma dual_preserves_square (t x y z : ℝ) :
    let X := t • e0 + x • e1 + y • e2 + z • e3
    (X * i) * (X * i) = X * X :=
  square_preserved_of_anticomm (pseudoscalar_anticomm_grade1 t x y z)

lemma dual0_generators : dual0 = e1 * e2 * e3 := k_tmul_one

lemma dual1_generators : dual1 = e0 * (e3 * e2) := by
  simp [dual1, e0, e3, e2, pure, Algebra.TensorProduct.tmul_mul_tmul, qK_sq, qK_mul_qJ,
    qJ_mul_qOne, qOne_eq_one, neg_tmul, tmul_neg, neg_neg]

lemma dual2_generators : dual2 = e0 * (e1 * e3) := by
  simp [dual2, e0, e1, e3, pure, Algebra.TensorProduct.tmul_mul_tmul, qK_sq, qI_mul_qK,
    qJ_mul_qOne, qOne_eq_one, neg_tmul, tmul_neg, neg_neg]

lemma dual3_generators : dual3 = e0 * (e2 * e1) := by
  simp [dual3, e0, e2, e1, pure, Algebra.TensorProduct.tmul_mul_tmul, qK_sq, qJ_mul_qI,
    qJ_mul_qOne, qOne_eq_one, neg_tmul, tmul_neg, neg_neg]

/-- Usual frame: `X^2 = -(ct)^2 + x^2 + y^2 + z^2`. -/
lemma usual_square (t x y z : ℝ) :
    (t • e0 + x • e1 + y • e2 + z • e3) * (t • e0 + x • e1 + y • e2 + z • e3) =
      (-(t * t) + x * x + y * y + z * z) • (1 : Bi) := by
  have h := frameMap_sq ![t, x, y, z]
  simp only [frameMap_expand, Q31_expand, Algebra.algebraMap_eq_smul_one, biGen,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h
  exact h

end DoubleSpacetimeTheory
