import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Twisted group algebras on a finite basis

Multiplication of basis elements carries an integer sign. Convolution in those
structure constants is the product of the quaternion and biquaternion algebras.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace DoubleSpacetimeTheory

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `mul a b = (sign, product)`. -/
def AssocProp (mul : α → α → ℤ × α) (a b c : α) : Prop :=
  let p := mul a b
  let left := mul p.2 c
  let q := mul b c
  let right := mul a q.2
  p.1 * left.1 = q.1 * right.1 ∧ left.2 = right.2

def structCoeff (mul : α → α → ℤ × α) (a b r : α) : ℝ :=
  if (mul a b).2 = r then ((mul a b).1 : ℝ) else 0

def conv (mul : α → α → ℤ × α) (x y : α → ℝ) : α → ℝ :=
  fun r => ∑ a, ∑ b, structCoeff mul a b r * x a * y b

def basisSingle (a : α) : α → ℝ := fun b => if b = a then 1 else 0

lemma structCoeff_self (mul : α → α → ℤ × α) (a b : α) :
    structCoeff mul a b (mul a b).2 = ((mul a b).1 : ℝ) := by
  simp [structCoeff]

lemma structCoeff_of_ne (mul : α → α → ℤ × α) {a b r : α} (h : (mul a b).2 ≠ r) :
    structCoeff mul a b r = 0 := by
  simp [structCoeff, h]

lemma sum_structCoeff_left (mul : α → α → ℤ × α) (a b c d : α) :
    (∑ p, structCoeff mul p c d * structCoeff mul a b p) =
      structCoeff mul (mul a b).2 c d * ((mul a b).1 : ℝ) := by
  rw [Finset.sum_eq_single (mul a b).2]
  · simp [structCoeff]
  · intro p _ hp
    simp [structCoeff, Ne.symm hp]
  · intro h
    exact (h (Finset.mem_univ _)).elim

lemma sum_structCoeff_right (mul : α → α → ℤ × α) (a b c d : α) :
    (∑ q, structCoeff mul a q d * structCoeff mul b c q) =
      structCoeff mul a (mul b c).2 d * ((mul b c).1 : ℝ) := by
  rw [Finset.sum_eq_single (mul b c).2]
  · simp [structCoeff]
  · intro q _ hq
    simp [structCoeff, Ne.symm hq]
  · intro h
    exact (h (Finset.mem_univ _)).elim

lemma structCoeff_assoc (mul : α → α → ℤ × α) (h : ∀ a b c, AssocProp mul a b c)
    (a b c d : α) :
    (∑ p, structCoeff mul p c d * structCoeff mul a b p) =
      ∑ q, structCoeff mul a q d * structCoeff mul b c q := by
  rw [sum_structCoeff_left, sum_structCoeff_right]
  have hassoc := h a b c
  simp only [AssocProp] at hassoc
  obtain ⟨hsign, hbase⟩ := hassoc
  simp only [structCoeff, hbase]
  split_ifs with hd
  · have hcast : ((mul a b).1 * (mul (mul a b).2 c).1 : ℝ) =
        ((mul b c).1 * (mul a (mul b c).2).1 : ℝ) := by
      exact_mod_cast hsign
    simpa [mul_comm] using hcast
  · simp

lemma conv_add_left (mul : α → α → ℤ × α) (x y z : α → ℝ) :
    conv mul (x + y) z = conv mul x z + conv mul y z := by
  funext r
  simp only [conv, Pi.add_apply]
  have hterm (a b : α) :
      structCoeff mul a b r * (x a + y a) * z b =
        structCoeff mul a b r * x a * z b + structCoeff mul a b r * y a * z b := by
    ring
  simp_rw [hterm, Finset.sum_add_distrib]

lemma conv_add_right (mul : α → α → ℤ × α) (x y z : α → ℝ) :
    conv mul x (y + z) = conv mul x y + conv mul x z := by
  funext r
  simp only [conv, Pi.add_apply]
  have hterm (a b : α) :
      structCoeff mul a b r * x a * (y b + z b) =
        structCoeff mul a b r * x a * y b + structCoeff mul a b r * x a * z b := by
    ring
  simp_rw [hterm, Finset.sum_add_distrib]

lemma conv_zero_left (mul : α → α → ℤ × α) (x : α → ℝ) : conv mul 0 x = 0 := by
  funext r
  simp [conv]

lemma conv_zero_right (mul : α → α → ℤ × α) (x : α → ℝ) : conv mul x 0 = 0 := by
  funext r
  simp [conv]

lemma conv_one_left (mul : α → α → ℤ × α) (o : α) (ho : ∀ a, mul o a = (1, a)) (x : α → ℝ) :
    conv mul (basisSingle o) x = x := by
  funext r
  simp only [conv, basisSingle]
  rw [Finset.sum_eq_single o]
  · rw [Finset.sum_eq_single r]
    · have hmul : mul o r = (1, r) := ho r
      simp [structCoeff, hmul]
    · intro b _ hb
      have hmul : mul o b = (1, b) := ho b
      simp [structCoeff, hmul, hb]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · intro a _ ha
    simp [ha]
  · intro h
    exact (h (Finset.mem_univ _)).elim

lemma conv_one_right (mul : α → α → ℤ × α) (o : α) (ho : ∀ a, mul a o = (1, a)) (x : α → ℝ) :
    conv mul x (basisSingle o) = x := by
  funext r
  simp only [conv, basisSingle]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single o]
    · have hmul : mul r o = (1, r) := ho r
      simp [structCoeff, hmul]
    · intro b _ hb
      simp [hb]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    rcases eq_or_ne b o with hb | hb
    · rw [hb]
      have hmul : mul a o = (1, a) := ho a
      simp [structCoeff, basisSingle, hmul, ha]
    · simp [basisSingle, hb]
  · intro h
    exact (h (Finset.mem_univ _)).elim

lemma single_mul_single (mul : α → α → ℤ × α) (a b : α) :
    conv mul (basisSingle a) (basisSingle b) =
      ((mul a b).1 : ℝ) • basisSingle (mul a b).2 := by
  funext r
  simp only [conv, basisSingle, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · by_cases hr : (mul a b).2 = r
      · simp [structCoeff, hr, basisSingle, Pi.smul_apply, smul_eq_mul]
      · simp [structCoeff, hr, Ne.symm hr, basisSingle, Pi.smul_apply, smul_eq_mul]
    · intro b' _ hb
      simp [hb]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · intro a' _ ha
    simp [ha]
  · intro h
    exact (h (Finset.mem_univ _)).elim

lemma conv_smul_left (mul : α → α → ℤ × α) (c : ℝ) (x y : α → ℝ) :
    conv mul (c • x) y = c • conv mul x y := by
  funext r
  simp only [conv, Pi.smul_apply, smul_eq_mul]
  have hterm (a b : α) :
      structCoeff mul a b r * (c * x a) * y b = c * (structCoeff mul a b r * x a * y b) := by
    ring
  simp_rw [hterm, ← Finset.mul_sum]

lemma conv_smul_right (mul : α → α → ℤ × α) (c : ℝ) (x y : α → ℝ) :
    conv mul x (c • y) = c • conv mul x y := by
  funext r
  simp only [conv, Pi.smul_apply, smul_eq_mul]
  have hterm (a b : α) :
      structCoeff mul a b r * x a * (c * y b) = c * (structCoeff mul a b r * x a * y b) := by
    ring
  simp_rw [hterm, ← Finset.mul_sum]

lemma expand_single (x : α → ℝ) : x = ∑ a, x a • basisSingle a := by
  funext r
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, basisSingle]
  rw [Finset.sum_eq_single r]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · intro h
    exact (h (Finset.mem_univ _)).elim

lemma single_assoc (mul : α → α → ℤ × α) (h : ∀ a b c, AssocProp mul a b c) (a b c : α) :
    conv mul (conv mul (basisSingle a) (basisSingle b)) (basisSingle c) =
      conv mul (basisSingle a) (conv mul (basisSingle b) (basisSingle c)) := by
  rw [single_mul_single, single_mul_single, conv_smul_left, conv_smul_right,
    single_mul_single, single_mul_single]
  have hassoc := h a b c
  simp only [AssocProp] at hassoc
  obtain ⟨hsign, hbase⟩ := hassoc
  rw [hbase]
  have hcast : (((mul a b).1 * (mul (mul a b).2 c).1 : ℤ) : ℝ) =
      (((mul b c).1 * (mul a (mul b c).2).1 : ℤ) : ℝ) := by
    exact_mod_cast hsign
  rw [smul_smul, smul_smul, ← Int.cast_mul, ← Int.cast_mul, hcast]

lemma conv_sum_left {ι : Type*} (mul : α → α → ℤ × α) (y : α → ℝ) (s : Finset ι)
    (f : ι → α → ℝ) :
    conv mul (∑ i ∈ s, f i) y = ∑ i ∈ s, conv mul (f i) y := by
  let g : (α → ℝ) →+ (α → ℝ) :=
    { toFun := fun u => conv mul u y
      map_zero' := conv_zero_left mul y
      map_add' := fun u v => conv_add_left mul u v y }
  change g (∑ i ∈ s, f i) = ∑ i ∈ s, g (f i)
  exact map_sum g f s

lemma conv_sum_right {ι : Type*} (mul : α → α → ℤ × α) (x : α → ℝ) (s : Finset ι)
    (f : ι → α → ℝ) :
    conv mul x (∑ i ∈ s, f i) = ∑ i ∈ s, conv mul x (f i) := by
  let g : (α → ℝ) →+ (α → ℝ) :=
    { toFun := fun u => conv mul x u
      map_zero' := conv_zero_right mul x
      map_add' := fun u v => conv_add_right mul x u v }
  change g (∑ i ∈ s, f i) = ∑ i ∈ s, g (f i)
  exact map_sum g f s

lemma conv_expand_left (mul : α → α → ℤ × α) (x y : α → ℝ) :
    conv mul x y = ∑ a, x a • conv mul (basisSingle a) y := by
  conv_lhs => rw [expand_single x]
  rw [conv_sum_left mul y Finset.univ fun a => x a • basisSingle a]
  refine Finset.sum_congr rfl fun a _ => conv_smul_left mul (x a) (basisSingle a) y

lemma conv_expand_right (mul : α → α → ℤ × α) (x y : α → ℝ) :
    conv mul x y = ∑ b, y b • conv mul x (basisSingle b) := by
  conv_lhs => rw [expand_single y]
  rw [conv_sum_right mul x Finset.univ fun b => y b • basisSingle b]
  refine Finset.sum_congr rfl fun b _ => conv_smul_right mul (y b) x (basisSingle b)

lemma conv_assoc (mul : α → α → ℤ × α) (h : ∀ a b c, AssocProp mul a b c)
    (x y z : α → ℝ) :
    conv mul (conv mul x y) z = conv mul x (conv mul y z) := by
  funext r
  simp only [conv]
  have hpull (a b : α) :
      structCoeff mul a b r * (∑ c, ∑ d, structCoeff mul c d a * x c * y d) * z b =
        ∑ c, ∑ d, structCoeff mul a b r * structCoeff mul c d a * x c * y d * z b := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  simp_rw [hpull]
  have hmove (f : α → α → α → α → ℝ) :
      ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d := by
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext b
      rw [Finset.sum_comm]
      arg 2
      ext c
      rw [Finset.sum_comm]
  rw [hmove]
  have hinner (b c d : α) :
      ∑ a, structCoeff mul a b r * structCoeff mul c d a * x c * y d * z b =
        (∑ a, structCoeff mul a b r * structCoeff mul c d a) * (x c * y d * z b) := by
    have hterm (a : α) :
        structCoeff mul a b r * structCoeff mul c d a * x c * y d * z b =
          (structCoeff mul a b r * structCoeff mul c d a) * (x c * y d * z b) := by
      ring
    simp_rw [hterm, ← Finset.sum_mul]
  simp_rw [hinner, structCoeff_assoc mul h]
  have hpush (b c d : α) :
      (∑ q, structCoeff mul c q r * structCoeff mul d b q) * (x c * y d * z b) =
        ∑ q, structCoeff mul c q r * x c * (structCoeff mul d b q * y d * z b) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  simp_rw [hpush]
  have hgather (c q : α) :
      ∑ d, ∑ b, structCoeff mul c q r * x c * (structCoeff mul d b q * y d * z b) =
        structCoeff mul c q r * x c *
          (∑ d, ∑ b, structCoeff mul d b q * y d * z b) := by
    simp_rw [← Finset.mul_sum]
  have horder (f : α → α → α → α → ℝ) :
      ∑ b, ∑ c, ∑ d, ∑ q, f b c d q = ∑ c, ∑ q, ∑ d, ∑ b, f b c d q := by
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext c
      rw [Finset.sum_comm]
      arg 2
      ext d
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext c
      rw [Finset.sum_comm]
  rw [horder]
  simp_rw [hgather]


/-- A finite basis whose signed multiplication is associative and unital. -/
class SignedMul (α : Type*) [Fintype α] [DecidableEq α] where
  mul : α → α → ℤ × α
  one : α
  one_mul : ∀ a, mul one a = (1, a)
  mul_one : ∀ a, mul a one = (1, a)
  mul_assoc_prop : ∀ a b c, AssocProp mul a b c

namespace SignedMul

variable [SignedMul α]

lemma single_mul (a b : α) :
    conv mul (basisSingle a) (basisSingle b) =
      ((mul a b).1 : ℝ) • basisSingle (mul a b).2 :=
  single_mul_single mul a b

lemma one_conv_left (x : α → ℝ) : conv mul (basisSingle one) x = x :=
  conv_one_left mul one one_mul x

lemma one_conv_right (x : α → ℝ) : conv mul x (basisSingle one) = x :=
  conv_one_right mul one mul_one x

lemma conv_assoc_mul (x y z : α → ℝ) :
    conv mul (conv mul x y) z = conv mul x (conv mul y z) :=
  conv_assoc mul mul_assoc_prop x y z

end SignedMul

end DoubleSpacetimeTheory
