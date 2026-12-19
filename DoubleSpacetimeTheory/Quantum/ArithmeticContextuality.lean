import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NoncommRing

/-! Algebraic steps of the single-axis divisibility CHSH test. The two pairs
need only commute across contexts; no tensor decomposition is assumed. -/

namespace DoubleSpacetimeTheory.ArithmeticContextuality

/-- At one prime, cross compatibility prevents excess on both sides. -/
theorem disjoint_excess {a i j k l : ℕ} (h₀ : i + l ≤ a) (h₁ : k + j ≤ a) :
    i + j ≤ a ∨ k + l ≤ a := by omega

/-- Scaling the position divisor, but not the Fourier divisor, preserves compatibility. -/
theorem refine_compatible {r : ℕ} (hr : 0 < r) (N d e : ℕ) :
    (r * d) * e ∣ r * N ↔ d * e ∣ N := by
  rw [Nat.mul_assoc, Nat.mul_dvd_mul_iff_left hr]

theorem deterministic_score {a b c d : ℝ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) :
    |a * (c + d) + b * (c - d)| = 2 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num

/-- Applies to a global probability law and to signed Wigner weights. -/
theorem signed_score_bound {ι : Type*} [Fintype ι] (w score : ι → ℝ)
    (h : ∀ i, |score i| = 2) :
    |∑ i, w i * score i| ≤ 2 * ∑ i, |w i| := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => by rw [abs_mul, h, mul_comm])

variable {R : Type*} [Ring R]

theorem reflection_square {P : R} (h : P * P = P) :
    (2 * P - 1) * (2 * P - 1) = 1 := by
  calc
    _ = 4 * (P * P) - 4 * P + 1 := by noncomm_ring
    _ = 1 := by rw [h, sub_self, zero_add]

private theorem regroup (a b c d : R) (h : Commute c b) :
    a * c * (b * d) = a * b * (c * d) := by
  rw [mul_assoc, ← mul_assoc c, h.eq, mul_assoc, mul_assoc]

theorem chsh_square (a b c d : R)
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) (hd : d * d = 1)
    (hca : Commute c a) (hcb : Commute c b) (hda : Commute d a) (hdb : Commute d b) :
    (a * (c + d) + b * (c - d)) ^ 2 =
      4 - (a * b - b * a) * (c * d - d * c) := by
  rw [pow_two, add_mul, mul_add (a * _), mul_add (b * _),
    regroup _ _ _ _ (hca.add_left hda), regroup _ _ _ _ (hcb.add_left hdb),
    regroup _ _ _ _ (hca.sub_left hda), regroup _ _ _ _ (hcb.sub_left hdb), ha, hb]
  rw [show (4 : R) = 1 + 1 + 1 + 1 by norm_num]
  simp only [add_mul, sub_mul, mul_add, mul_sub, hc, hd]
  noncomm_ring

end DoubleSpacetimeTheory.ArithmeticContextuality
