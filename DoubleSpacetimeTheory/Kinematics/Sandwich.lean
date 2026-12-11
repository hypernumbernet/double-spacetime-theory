import DoubleSpacetimeTheory.Kinematics.Rotors

/-!
# The boost sandwich

A one-axis boost rotor is unimodular, and its sandwich is the Lorentz transformation
`ct' = γ ct + γ (v/c) x`, `x' = γ x + γ (v/c) ct`, with `γ = cosh φ` and `v/c = tanh φ`.
-/

set_option linter.unusedSimpArgs false

open Real TensorProduct Algebra.TensorProduct

namespace DoubleSpacetimeTheory

lemma biI_mul_e0 : biI * e0 = e1 := by
  simp [biI, e0, e1, pure, tmul_mul_tmul, qI_mul_qJ, qOne_mul_qI, qOne_eq_one]

lemma e0_mul_biI : e0 * biI = -e1 := by
  simp [e0, biI, e1, pure, tmul_mul_tmul, qJ_mul_qI, qOne_mul_qI, qOne_eq_one, neg_tmul]

lemma biI_mul_e1 : biI * e1 = e0 := by
  simp [biI, e1, e0, pure, tmul_mul_tmul, qI_mul_qK, qI_sq, qOne_eq_one, tmul_neg, neg_tmul,
    neg_neg]

lemma e1_mul_biI : e1 * biI = -e0 := by
  simp [e1, biI, e0, pure, tmul_mul_tmul, qK_mul_qI, qI_sq, qOne_eq_one, tmul_neg]

noncomputable def boostRotor (φ : ℝ) : Bi := cosh (φ / 2) • 1 + sinh (φ / 2) • biI

noncomputable def boostDagger (φ : ℝ) : Bi := cosh (φ / 2) • 1 + (-sinh (φ / 2)) • biI

lemma boost_unimodular (φ : ℝ) : boostRotor φ * boostDagger φ = 1 := by
  simp only [boostRotor, boostDagger, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, biI_sq,
    mul_one, one_mul, smul_smul, smul_add]
  set c : ℝ := cosh (φ / 2)
  set s : ℝ := sinh (φ / 2)
  have hsq : c ^ 2 - s ^ 2 = 1 := cosh_sq_sub_sinh_sq (φ / 2)
  have hperm : (c * c) • (1 : Bi) + (c * s) • biI + ((-s * c) • biI + (-s * s) • 1) =
      ((c * c) • 1 + (-s * s) • 1) + ((c * s) • biI + (-s * c) • biI) := by
    abel
  have hbiv : (c * s) • biI + (-s * c) • biI = 0 := by
    rw [show -s * c = -(c * s) by ring, neg_smul]
    abel
  have hsc : (c * c) • (1 : Bi) + (-s * s) • 1 = (c ^ 2 - s ^ 2) • 1 := by
    rw [show -s * s = -(s * s) by ring, pow_two, pow_two, neg_smul, ← sub_eq_add_neg, ← sub_smul]
  rw [hperm, hbiv, hsc, add_zero, hsq, one_smul]

/-- A unimodular sandwich pushes the geometric square through: `(R X S)² = R (X²) S`.
Only `S * R = 1` is required. -/
lemma sandwich_conj_square {R S X : Bi} (hSR : S * R = 1) :
    (R * X * S) * (R * X * S) = R * (X * X) * S := by
  calc (R * X * S) * (R * X * S)
      = R * X * (S * (R * X * S)) := by simp [mul_assoc]
    _ = R * X * ((S * R) * X * S) := by simp [mul_assoc]
    _ = R * X * (X * S) := by rw [hSR]; simp
    _ = R * (X * X) * S := by simp [mul_assoc]

/-- `RR† = 1` and `R†R = 1` make the sandwich preserve a scalar square. -/
lemma sandwich_preserves_square {R S X : Bi} (hRS : R * S = 1) (hSR : S * R = 1) {c : ℝ}
    (hX : X * X = c • (1 : Bi)) : (R * X * S) * (R * X * S) = c • 1 := by
  rw [sandwich_conj_square hSR, hX]
  simp [smul_mul_assoc, mul_smul_comm, hRS]

lemma boost_dagger_unimodular (φ : ℝ) : boostDagger φ * boostRotor φ = 1 := by
  simp only [boostRotor, boostDagger, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, biI_sq,
    mul_one, one_mul, smul_smul, smul_add]
  set c : ℝ := cosh (φ / 2)
  set s : ℝ := sinh (φ / 2)
  have hsq : c ^ 2 - s ^ 2 = 1 := cosh_sq_sub_sinh_sq (φ / 2)
  have hperm : (c * c) • (1 : Bi) + (c * -s) • biI + ((s * c) • biI + (s * -s) • 1) =
      ((c * c) • 1 + (s * -s) • 1) + ((c * -s) • biI + (s * c) • biI) := by
    abel
  have hbiv : (c * -s) • biI + (s * c) • biI = 0 := by
    rw [show c * -s = -(s * c) by ring, neg_smul, neg_add_cancel]
  have hsc : (c * c) • (1 : Bi) + (s * -s) • 1 = (c ^ 2 - s ^ 2) • 1 := by
    rw [show s * -s = -(s * s) by ring, pow_two, pow_two, neg_smul, ← sub_eq_add_neg, ← sub_smul]
  rw [hperm, hbiv, hsc, add_zero, hsq, one_smul]

lemma rapidity_velocity (φ : ℝ) : sinh φ = cosh φ * tanh φ := by
  rw [tanh_eq_sinh_div_cosh, mul_div_cancel₀ _ (cosh_pos φ).ne']

lemma boost_on_time (φ : ℝ) :
    boostRotor φ * e0 * boostDagger φ = cosh φ • e0 + sinh φ • e1 := by
  simp only [boostRotor, boostDagger, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_smul, mul_one, one_mul, mul_neg, biI_mul_e0, e0_mul_biI, e1_mul_biI, neg_smul, smul_neg,
    neg_neg, neg_add]
  set c : ℝ := cosh (φ / 2)
  set s : ℝ := sinh (φ / 2)
  have htime : (c * c) • e0 + (s * s) • e0 = (c ^ 2 + s ^ 2) • e0 := by
    rw [pow_two, pow_two, ← add_smul]
  have hspace : (c * s) • e1 + (s * c) • e1 = (2 * s * c) • e1 := by
    rw [mul_comm c s, ← two_smul ℝ, smul_smul]
    simp [mul_assoc]
  have hhalf : φ / 2 + φ / 2 = φ := by ring
  have hc : cosh (φ / 2 + φ / 2) = c ^ 2 + s ^ 2 := by rw [cosh_add, pow_two, pow_two]
  have hs : sinh (φ / 2 + φ / 2) = 2 * s * c := by
    rw [sinh_add, two_mul, add_mul, mul_comm c s]
  have hperm : (c * c) • e0 + (c * s) • e1 + ((s * c) • e1 + (s * s) • e0) =
      ((c * c) • e0 + (s * s) • e0) + ((c * s) • e1 + (s * c) • e1) := by
    abel
  rw [hperm, htime, hspace, ← hc, ← hs, hhalf]

lemma boost_on_space (φ : ℝ) :
    boostRotor φ * e1 * boostDagger φ = sinh φ • e0 + cosh φ • e1 := by
  simp only [boostRotor, boostDagger, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_smul, mul_one, one_mul, mul_neg, biI_mul_e1, e1_mul_biI, e0_mul_biI, neg_smul, smul_neg,
    neg_neg, neg_add]
  set c : ℝ := cosh (φ / 2)
  set s : ℝ := sinh (φ / 2)
  have hspace : (c * c) • e1 + (s * s) • e1 = (c ^ 2 + s ^ 2) • e1 := by
    rw [pow_two, pow_two, ← add_smul]
  have htime : (c * s) • e0 + (s * c) • e0 = (2 * s * c) • e0 := by
    rw [mul_comm c s, ← two_smul ℝ, smul_smul]
    simp [mul_assoc]
  have hhalf : φ / 2 + φ / 2 = φ := by ring
  have hc : cosh (φ / 2 + φ / 2) = c ^ 2 + s ^ 2 := by rw [cosh_add, pow_two, pow_two]
  have hs : sinh (φ / 2 + φ / 2) = 2 * s * c := by
    rw [sinh_add, two_mul, add_mul, mul_comm c s]
  have hperm : (c * c) • e1 + (c * s) • e0 + ((s * c) • e0 + (s * s) • e1) =
      ((c * s) • e0 + (s * c) • e0) + ((c * c) • e1 + (s * s) • e1) := by
    abel
  rw [hperm, htime, hspace, ← hs, ← hc, hhalf, add_comm]

/-- The sandwich is `ct' = cosh φ \, ct + sinh φ \, x` and `x' = cosh φ \, x + sinh φ \, ct`. -/
lemma boost_sandwich (φ t x : ℝ) :
    boostRotor φ * (t • e0 + x • e1) * boostDagger φ =
      (cosh φ * t + sinh φ * x) • e0 + (cosh φ * x + sinh φ * t) • e1 := by
  have hlin : boostRotor φ * (t • e0 + x • e1) * boostDagger φ =
      t • (boostRotor φ * e0 * boostDagger φ) + x • (boostRotor φ * e1 * boostDagger φ) := by
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm]
  rw [hlin, boost_on_time, boost_on_space]
  simp only [smul_add, smul_smul]
  have hperm :
      (t * cosh φ) • e0 + (t * sinh φ) • e1 + ((x * sinh φ) • e0 + (x * cosh φ) • e1) =
        ((cosh φ * t) • e0 + (sinh φ * x) • e0) + ((sinh φ * t) • e1 + (cosh φ * x) • e1) := by
    rw [mul_comm t (cosh φ), mul_comm t (sinh φ), mul_comm x (sinh φ), mul_comm x (cosh φ)]
    abel
  rw [hperm, ← add_smul, ← add_smul, add_comm (sinh φ * t) (cosh φ * x)]

/-- With `γ = cosh φ` and `v/c = tanh φ`, the coefficients are `γ` and `γ (v/c)`. -/
lemma boost_lorentz (φ t x : ℝ) :
    boostRotor φ * (t • e0 + x • e1) * boostDagger φ =
      (cosh φ * t + (cosh φ * tanh φ) * x) • e0 +
        (cosh φ * x + (cosh φ * tanh φ) * t) • e1 := by
  rw [boost_sandwich, rapidity_velocity]

end DoubleSpacetimeTheory
