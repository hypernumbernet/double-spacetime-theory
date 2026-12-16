import DoubleSpacetimeTheory.Algebra.DualMap
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Parabolic Lorentz null rotor in `Cl(3,1)`

The truncated parabolic null rotor `R_null(t) = 1 + t (iI + J)` lives entirely inside
the sixteen-real-dimensional biquaternion algebra `ℍ ⊗ ℍ ≅ Cl(3,1)`. It is the null
shear in the massless little group and does not adjoin a projective null generator.
-/

set_option linter.unusedSimpArgs false

open TensorProduct Algebra.TensorProduct

namespace DoubleSpacetimeTheory

/-! ### Parabolic Lorentz null rotor `R_null(t) = 1 + t (iI + J)` in `Cl(3,1)` -/

/-- The nilpotent parabolic Lorentz generator `K_null = iI + J = B₁⁺ + B₂⁻`. -/
def nullGen : Bi := biI + bJ

/-- The truncated parabolic Lorentz null rotor `R_null(t) = 1 + t (iI + J)`.
This is the null shear in the massless little group: a null momentum is fixed by a
parabolic copy of `ISO(2)`, not by the compact `SU(2)` that fixes a timelike rest
momentum. The shear does not split off a worldline address; that reconstruction needs
`Q(p) = -m² ≠ 0` (`PoincareMoment.massive_worldline_reconstruction`). -/
def nullRotor (t : ℝ) : Bi := 1 + t • nullGen

/-- Nilpotence `(iI + J)² = 0` and exact additive group law
`R_null(t) R_null(s) = R_null(t + s)` with inverse `R_null(-t)`. -/
theorem nullRotor_group (t s : ℝ) :
    nullGen * nullGen = 0 ∧
    nullRotor t * nullRotor s = nullRotor (t + s) ∧
    nullRotor t * nullRotor (-t) = 1 := by
  have hsq : nullGen * nullGen = 0 := by
    have hcomm : biI * bJ + bJ * biI = 0 := by
      simp [biI, bJ, pure, tmul_mul_tmul, qI_mul_qJ, qJ_mul_qI, qOne_eq_one, tmul_neg]
    calc (biI + bJ) * (biI + bJ)
        = biI * biI + bJ * bJ + (biI * bJ + bJ * biI) := by
            simp only [mul_add, add_mul]; abel
      _ = 1 + (-1) + 0 := by rw [biI_sq, bJ_sq, hcomm]
      _ = 0 := by simp
  have hmul : ∀ u v : ℝ, nullRotor u * nullRotor v = nullRotor (u + v) := fun u v => by
    unfold nullRotor
    calc (1 + u • nullGen) * (1 + v • nullGen)
        = 1 + (u + v) • nullGen + (u * v) • (nullGen * nullGen) := by
            simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
              smul_smul, add_smul, smul_add, mul_comm v u]
            abel
      _ = 1 + (u + v) • nullGen := by rw [hsq, smul_zero, add_zero]
  refine ⟨hsq, hmul t s, ?_⟩
  rw [hmul t (-t), add_neg_cancel, nullRotor, zero_smul, add_zero]

/-- Explicit Minkowski shear of the parabolic null rotor `R_null(t) X R_null(-t)` on any
usual-sector four-vector `X = x₀ e₀ + x₁ e₁ + x₂ e₂ + x₃ e₃`:
- fixes the null line `e₀ - e₃` and the transverse axis `e₂` pointwise,
- shears `e₁ ↦ e₁ + 2 t (e₀ - e₃)` and `e₀ + e₃ ↦ (e₀ + e₃) + 4 t e₁ + 4 t² (e₀ - e₃)`,
- preserves the Minkowski quadratic form `Q31`. -/
theorem nullRotor_minkowski_shear (t x₀ x₁ x₂ x₃ : ℝ) :
    let X := x₀ • e0 + x₁ • e1 + x₂ • e2 + x₃ • e3
    let x₀' := x₀ + 2 * t * x₁ + 2 * t ^ 2 * (x₀ + x₃)
    let x₁' := x₁ + 2 * t * (x₀ + x₃)
    let x₂' := x₂
    let x₃' := x₃ - 2 * t * x₁ - 2 * t ^ 2 * (x₀ + x₃)
    nullRotor t * X * nullRotor (-t) = x₀' • e0 + x₁' • e1 + x₂' • e2 + x₃' • e3 ∧
    Q31 ![x₀', x₁', x₂', x₃'] = Q31 ![x₀, x₁, x₂, x₃] := by
  have he0_l : nullGen * e0 = e1 + dual2 := by
    simp [nullGen, biI, bJ, e0, e1, dual2, pure, add_mul, tmul_mul_tmul, qI_mul_qJ, qOne_eq_one]
  have he0_r : e0 * nullGen = -e1 + dual2 := by
    simp [nullGen, biI, bJ, e0, e1, dual2, pure, mul_add, tmul_mul_tmul, qJ_mul_qI, qOne_eq_one,
      neg_tmul]
  have he1_l : nullGen * e1 = e0 - e3 := by
    simp [nullGen, biI, bJ, e0, e1, e3, pure, add_mul, tmul_mul_tmul, qI_mul_qK, qI_sq, qJ_mul_qI,
      qOne_eq_one, neg_tmul, tmul_neg, sub_eq_add_neg]
  have he1_r : e1 * nullGen = -e0 + e3 := by
    simp [nullGen, biI, bJ, e0, e1, e3, pure, mul_add, tmul_mul_tmul, qK_mul_qI, qI_sq, qI_mul_qJ,
      qOne_eq_one, tmul_neg]
  have he2_l : nullGen * e2 = e2 * nullGen := by
    simp [nullGen, biI, bJ, e2, pure, add_mul, mul_add, tmul_mul_tmul, qI_mul_qK, qK_mul_qI,
      qI_mul_qJ, qJ_mul_qI, qJ_sq, qOne_eq_one, neg_tmul, tmul_neg, neg_neg]
  have he3_l : nullGen * e3 = dual2 + e1 := by
    simp [nullGen, biI, bJ, e1, e3, dual2, pure, add_mul, tmul_mul_tmul, qI_mul_qK, qJ_mul_qK,
      qOne_eq_one, neg_tmul, tmul_neg, neg_neg]
  have he3_r : e3 * nullGen = dual2 - e1 := by
    simp [nullGen, biI, bJ, e1, e3, dual2, pure, mul_add, tmul_mul_tmul, qK_mul_qI, qK_mul_qJ,
      qOne_eq_one, tmul_neg, sub_eq_add_neg]
  have hd : dual2 * nullGen = -e0 + e3 := by
    simp only [nullGen, biI, bJ, dual2, e0, e3, pure, mul_add, tmul_mul_tmul, qJ_mul_qI,
      qJ_sq, qOne_eq_one, mul_one, neg_tmul, tmul_neg]
    abel
  have he0_2 : nullGen * e0 * nullGen = (-2 : ℝ) • (e0 - e3) := by
    rw [he0_l, add_mul, he1_r, hd]
    module
  have he1_2 : nullGen * e1 * nullGen = 0 := by
    rw [he1_l, sub_mul, he0_r, he3_r]
    abel
  have he2_2 : nullGen * e2 * nullGen = 0 := by
    rw [he2_l, mul_assoc, (nullRotor_group 0 0).1, mul_zero]
  have he3_2 : nullGen * e3 * nullGen = (-2 : ℝ) • (e0 - e3) := by
    rw [he3_l, add_mul, he1_r, hd]
    module
  have hsand : ∀ Y : Bi,
      nullRotor t * Y * nullRotor (-t) =
        Y + t • (nullGen * Y - Y * nullGen) - (t ^ 2) • (nullGen * Y * nullGen) := by
    intro Y
    unfold nullRotor
    simp only [mul_add, add_mul, one_mul, mul_one, neg_smul, smul_mul_assoc, mul_smul_comm,
      smul_smul, mul_neg, neg_mul, sq, sub_eq_add_neg, smul_add, smul_neg]
    abel
  constructor
  · rw [hsand]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm]
    rw [he0_2, he1_2, he2_2, he3_2, he0_l, he0_r, he1_l, he1_r, he2_l, he3_l, he3_r]
    module
  · rw [Q31_expand, Q31_expand]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.cons_val, Matrix.head_cons]
    ring

/-- The parabolic null rotor fixes `e₀ - e₃` and `e₂` pointwise and shears `e₁` along `e₀ - e₃`. -/
theorem nullRotor_basis_actions (t : ℝ) :
    nullRotor t * (e0 - e3) * nullRotor (-t) = e0 - e3 ∧
    nullRotor t * e2 * nullRotor (-t) = e2 ∧
    nullRotor t * e1 * nullRotor (-t) = e1 + (2 * t) • (e0 - e3) ∧
    nullRotor t * (e0 + e3) * nullRotor (-t) =
      (e0 + e3) + (4 * t) • e1 + (4 * t ^ 2) • (e0 - e3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (nullRotor_minkowski_shear t 1 0 0 (-1)).1
    have hL : (1 : ℝ) • e0 + (0 : ℝ) • e1 + (0 : ℝ) • e2 + (-1 : ℝ) • e3 = e0 - e3 := by module
    rw [hL] at h
    rw [h]; module
  · have h := (nullRotor_minkowski_shear t 0 0 1 0).1
    have hL : (0 : ℝ) • e0 + (0 : ℝ) • e1 + (1 : ℝ) • e2 + (0 : ℝ) • e3 = e2 := by module
    rw [hL] at h
    rw [h]; module
  · have h := (nullRotor_minkowski_shear t 0 1 0 0).1
    have hL : (0 : ℝ) • e0 + (1 : ℝ) • e1 + (0 : ℝ) • e2 + (0 : ℝ) • e3 = e1 := by module
    rw [hL] at h
    rw [h]; module
  · have h := (nullRotor_minkowski_shear t 1 0 0 1).1
    have hL : (1 : ℝ) • e0 + (0 : ℝ) • e1 + (0 : ℝ) • e2 + (1 : ℝ) • e3 = e0 + e3 := by module
    rw [hL] at h
    rw [h]; module

end DoubleSpacetimeTheory
