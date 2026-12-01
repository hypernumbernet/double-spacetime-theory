import Mathlib.Algebra.Quaternion
import Mathlib.Tactic.Abel
import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Biquaternions

Two commuting copies of Hamilton's quaternions. The carrier is their tensor product,
so the algebra structure is the one already constructed in Mathlib.
-/

set_option linter.unusedSimpArgs false

namespace DoubleSpacetimeTheory

open Quaternion TensorProduct Algebra.TensorProduct

/-- Hamilton's quaternion algebra over `ℝ`. -/
abbrev Quat := Quaternion ℝ

/-- The sixteen-dimensional biquaternion algebra `ℍ ⊗ ℍ`. -/
abbrev Bi := Quat ⊗[ℝ] Quat

def qOne : Quat := ⟨1, 0, 0, 0⟩
def qI : Quat := ⟨0, 1, 0, 0⟩
def qJ : Quat := ⟨0, 0, 1, 0⟩
def qK : Quat := ⟨0, 0, 0, 1⟩

/-- `0 ↦ 1`, `1 ↦ i`, `2 ↦ j`, `3 ↦ k`. -/
def qBasis : Fin 4 → Quat
  | 0 => qOne
  | 1 => qI
  | 2 => qJ
  | 3 => qK

def pure (p s : Quat) : Bi := p ⊗ₜ[ℝ] s

/-- Grade-one generators of the usual Minkowski frame. -/
def e0 : Bi := pure qJ qOne
def e1 : Bi := pure qK qI
def e2 : Bi := pure qK qJ
def e3 : Bi := pure qK qK

/-- Spatial bivectors `I, J, K` and the boost bivectors `iI, iJ, iK`. -/
def bI : Bi := pure qOne qI
def bJ : Bi := pure qOne qJ
def bK : Bi := pure qOne qK
def biI : Bi := pure qI qI
def biJ : Bi := pure qI qJ
def biK : Bi := pure qI qK

/-- Pseudoscalar, written `i` in the paper. -/
def pseudoscalar : Bi := pure qI qOne

def dual0 : Bi := pure qK qOne
def dual1 : Bi := pure qJ qI
def dual2 : Bi := pure qJ qJ
def dual3 : Bi := pure qJ qK

@[simp] lemma qOne_eq_one : qOne = 1 := by
  apply Quaternion.ext <;> rfl

lemma qBasis_zero : qBasis 0 = 1 := by simp [qBasis]

lemma q_neg_one : (-1 : Quat) = -1 := by
  apply Quaternion.ext <;> rfl

@[simp] lemma neg_one_tmul_one : (-1 : Quat) ⊗ₜ[ℝ] (1 : Quat) = -1 := by
  rw [q_neg_one, neg_tmul, one_def]

@[simp] lemma neg_one_tmul_neg_one : (-1 : Quat) ⊗ₜ[ℝ] (-1 : Quat) = 1 := by
  rw [q_neg_one, q_neg_one, neg_tmul, tmul_neg, neg_neg, one_def]

@[simp] lemma one_tmul_neg_one : (1 : Quat) ⊗ₜ[ℝ] (-1 : Quat) = -1 := by
  rw [q_neg_one, tmul_neg, one_def]

lemma qI_sq : qI * qI = -1 := by
  apply Quaternion.ext <;> simp [qI]

lemma qJ_sq : qJ * qJ = -1 := by
  apply Quaternion.ext <;> simp [qJ]

lemma qK_sq : qK * qK = -1 := by
  apply Quaternion.ext <;> simp [qK]

lemma qI_mul_qJ : qI * qJ = qK := by
  apply Quaternion.ext <;> simp [qI, qJ, qK]

lemma qJ_mul_qK : qJ * qK = qI := by
  apply Quaternion.ext <;> simp [qJ, qK, qI]

lemma qK_mul_qI : qK * qI = qJ := by
  apply Quaternion.ext <;> simp [qK, qI, qJ]

lemma qJ_mul_qI : qJ * qI = -qK := by
  apply Quaternion.ext <;> simp [qJ, qI, qK]

lemma qK_mul_qJ : qK * qJ = -qI := by
  apply Quaternion.ext <;> simp [qK, qJ, qI]

lemma qI_mul_qK : qI * qK = -qJ := by
  apply Quaternion.ext <;> simp [qI, qK, qJ]

lemma qI_anticomm_qJ : qI * qJ + qJ * qI = 0 := by
  rw [qI_mul_qJ, qJ_mul_qI, add_neg_cancel]

lemma qI_anticomm_qK : qI * qK + qK * qI = 0 := by
  rw [qI_mul_qK, qK_mul_qI, neg_add_cancel]

lemma qJ_anticomm_qK : qJ * qK + qK * qJ = 0 := by
  rw [qJ_mul_qK, qK_mul_qJ, add_neg_cancel]

/-- Distinct right-hand factors on `k` anticommute, because `k² = -1` on both sides. -/
lemma pure_qK_anticomm (a b : Quat) (h : a * b + b * a = 0) :
    pure qK a * pure qK b + pure qK b * pure qK a = 0 := by
  simp only [pure, Algebra.TensorProduct.tmul_mul_tmul, qK_sq, ← neg_tmul, ← neg_add,
    ← TensorProduct.tmul_add, h, TensorProduct.tmul_zero, neg_zero]

/-- The time generator anticommutes with every `k ⊗ a`. -/
lemma e0_anticomm_pure_qK (a : Quat) : e0 * pure qK a + pure qK a * e0 = 0 := by
  simp only [e0, pure, Algebra.TensorProduct.tmul_mul_tmul, qJ_mul_qK, qK_mul_qJ, qOne_eq_one,
    one_mul, mul_one]
  rw [← TensorProduct.add_tmul, add_neg_cancel, TensorProduct.zero_tmul]

lemma qJ_mul_qOne : qJ * qOne = qJ := by simp [qJ]
lemma qK_mul_qOne : qK * qOne = qK := by simp [qK]
lemma qOne_mul_qI : qOne * qI = qI := by simp [qI]
lemma qOne_mul_qJ : qOne * qJ = qJ := by simp [qJ]
lemma qOne_mul_qK : qOne * qK = qK := by simp [qK]

lemma e0_sq : e0 * e0 = -1 := by
  simp [e0, pure, tmul_mul_tmul, qJ_sq]

lemma e1_sq : e1 * e1 = 1 := by
  simp [e1, pure, tmul_mul_tmul, qK_sq, qI_sq]

lemma e2_sq : e2 * e2 = 1 := by
  simp [e2, pure, tmul_mul_tmul, qK_sq, qJ_sq]

lemma e3_sq : e3 * e3 = 1 := by
  simp [e3, pure, tmul_mul_tmul, qK_sq]

lemma biI_sq : biI * biI = 1 := by
  simp [biI, pure, tmul_mul_tmul, qI_sq]

lemma biJ_sq : biJ * biJ = 1 := by
  simp [biJ, pure, tmul_mul_tmul, qI_sq, qJ_sq]

lemma biK_sq : biK * biK = 1 := by
  simp [biK, pure, tmul_mul_tmul, qI_sq, qK_sq]

lemma bI_sq : bI * bI = -1 := by
  simp [bI, pure, tmul_mul_tmul, qI_sq]

lemma bJ_sq : bJ * bJ = -1 := by
  simp [bJ, pure, tmul_mul_tmul, qJ_sq]

lemma bK_sq : bK * bK = -1 := by
  simp [bK, pure, tmul_mul_tmul, qK_sq]

/-- Same-axis boost and rotation generators commute. -/
lemma biI_comm_bI : biI * bI = bI * biI := by
  simp [biI, bI, pure, tmul_mul_tmul, mul_comm]

lemma biJ_comm_bJ : biJ * bJ = bJ * biJ := by
  simp [biJ, bJ, pure, tmul_mul_tmul, qI_mul_qJ, qJ_mul_qI, neg_neg, tmul_neg, neg_tmul]

lemma biK_comm_bK : biK * bK = bK * biK := by
  simp [biK, bK, pure, tmul_mul_tmul, qI_mul_qK, qK_mul_qI, neg_neg, tmul_neg, neg_tmul]

lemma biI_mul_bJ : biI * bJ = -(bJ * biI) := by
  simp [biI, bJ, pure, tmul_mul_tmul, qI_mul_qJ, qJ_mul_qI, tmul_neg, neg_tmul]

/-- Off-axis pair: `(p\, iI + q\, J)² = p² - q²`. -/
lemma offAxis_sq (p q : ℝ) :
    (p • biI + q • bJ) * (p • biI + q • bJ) = (p * p - q * q) • (1 : Bi) := by
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, biI_sq, bJ_sq, biI_mul_bJ,
    smul_add, smul_smul, smul_neg, mul_comm q p, neg_smul, add_assoc, sub_eq_add_neg]
  abel_nf
  rw [← smul_assoc, ← add_smul]

lemma bI_eq : bI = -(e2 * e3) := by
  simp [bI, e2, e3, pure, tmul_mul_tmul, qK_sq, qJ_mul_qK, neg_tmul]

lemma bJ_eq : bJ = e1 * e3 := by
  simp [bJ, e1, e3, pure, tmul_mul_tmul, qK_sq, qI_mul_qK, neg_tmul, tmul_neg, neg_neg]

lemma bK_eq : bK = -(e1 * e2) := by
  simp [bK, e1, e2, pure, tmul_mul_tmul, qK_sq, qI_mul_qJ, neg_tmul]

lemma k_tmul_one : pure qK qOne = e1 * e2 * e3 := by
  have h12 : e1 * e2 = -bK := by
    simp [e1, e2, bK, pure, tmul_mul_tmul, qK_sq, qI_mul_qJ, neg_tmul]
  rw [h12]
  simp [bK, e3, pure, tmul_mul_tmul, qOne_mul_qK, qK_sq, neg_mul, tmul_neg, neg_neg, qOne_eq_one]

lemma pseudoscalar_eq : pure qI qOne = e0 * (e1 * e2 * e3) := by
  rw [← k_tmul_one]
  simp [e0, pure, tmul_mul_tmul, qJ_mul_qK, qOne_eq_one]

def qCoord (q : Quat) : Fin 4 → ℝ
  | 0 => q.re
  | 1 => q.imI
  | 2 => q.imJ
  | 3 => q.imK

lemma quat_sum (q : Quat) : q = ∑ i : Fin 4, qCoord q i • qBasis i := by
  simp [qCoord, qBasis, Fin.sum_univ_four, qOne, qI, qJ, qK]

lemma pure_sum (p s : Quat) :
    pure p s = ∑ i : Fin 4, ∑ j : Fin 4,
      (qCoord p i * qCoord s j) • pure (qBasis i) (qBasis j) := by
  conv_lhs => rw [pure, quat_sum p, quat_sum s]
  simp_rw [sum_tmul, tmul_sum, smul_tmul, tmul_smul, smul_smul, pure]

end DoubleSpacetimeTheory
