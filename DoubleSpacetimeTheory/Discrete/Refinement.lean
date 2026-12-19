import DoubleSpacetimeTheory.Discrete.Resolution
import DoubleSpacetimeTheory.Discrete.Fourier

/-! Finite compatibility results for Problem 3 of `dst-extended-quantum-logic.tex`.
The same ratio refines the odd LCMs and their doubles. Characters pair
same-angle inclusion on one side with reduction on the other. -/

namespace DoubleSpacetimeTheory.Resolution

theorem odd_dvd_stage {u B : ℕ} (hu : Odd u) (hb : u ≤ B) : u ∣ oddLCM B := by
  have h := Nat.odd_iff.mp hu
  exact Finset.dvd_lcm (f := id) (Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, hb⟩, h⟩)

theorem odd_denominator_iff (d : ℕ) : (∃ B, d ∣ oddLCM B) ↔ Odd d :=
  ⟨fun ⟨B, h⟩ => (oddLCM_odd B).of_dvd_nat h, fun h => ⟨d, odd_dvd_stage h le_rfl⟩⟩

theorem doubled_denominator_iff (d : ℕ) : (∃ B, d ∣ 2 * oddLCM B) ↔ ¬ 4 ∣ d := by
  constructor
  · rintro ⟨B, h⟩ h4
    have := dvd_trans h4 h
    have := Nat.odd_iff.mp (oddLCM_odd B)
    omega
  · intro h
    by_cases hd : Odd d
    · exact ⟨d, dvd_mul_of_dvd_right (odd_dvd_stage hd le_rfl) _⟩
    · rw [Nat.odd_iff] at hd
      have hu : Odd (d / 2) := Nat.odd_iff.mpr (by omega)
      refine ⟨d, ?_⟩
      simpa only [show 2 * (d / 2) = d by omega] using
        Nat.mul_dvd_mul_left 2 (odd_dvd_stage hu (Nat.div_le_self d 2))

/-- On every fixed old grid, the ratio eventually absorbs any fixed odd part.
The doubled branch keeps exactly the additional parity condition. -/
theorem stable_angle_tests {B C r u : ℕ} (hu : Odd u) (hc : oddLCM B * u ≤ C)
    (hr : oddLCM C = oddLCM B * r) (m : ℕ) :
    u ∣ r * m ∧ (2 * u ∣ r * m ↔ 2 ∣ m) := by
  have h := odd_dvd_stage ((oddLCM_odd B).mul hu) hc
  rw [hr] at h
  have hp := Nat.odd_iff.mp (oddLCM_odd B)
  have hur := (Nat.mul_dvd_mul_iff_left (by omega : 0 < oddLCM B)).mp h
  have ro := (oddLCM_odd C).of_dvd_nat (show r ∣ oddLCM C by rw [hr]; exact dvd_mul_left _ _)
  have hm := dvd_mul_of_dvd_left hur m
  exact ⟨hm, fun h2 => ro.coprime_two_left.dvd_of_dvd_mul_left
    (dvd_trans (dvd_mul_right 2 u) h2), fun h2 =>
      hu.coprime_two_left.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_right h2 r) hm⟩

open DualFourier
open scoped Real

/-- The finite pairing is independent of the stage at which it is evaluated. -/
theorem character_refinement {N r : ℕ} [NeZero N] [NeZero r]
    (m : ZMod N) (k : ZMod (r * N)) :
    dualCircleChar k ((r * m.val : ℕ) : ZMod (r * N)) =
      dualCircleChar (k.val : ZMod N) m := by
  have hr := Nat.pos_of_ne_zero (NeZero.ne r)
  have split : k.val * m.val + 0 = k.val % N * m.val + N * (k.val / N * m.val) := by
    rw [add_zero, ← Nat.mul_assoc N, ← Nat.add_mul, Nat.mod_add_div]
  have h := expAngle_mul_of_sum split
  simp only [Nat.cast_zero, mul_zero, neg_zero, zero_div, expAngle_zero, mul_one] at h
  rw [dualCircleChar, dualCircleChar, ZMod.val_natCast,
    Nat.mod_eq_of_lt (angle_image_lt hr m.val_lt), ZMod.val_natCast, ← h]
  congr 1
  push_cast
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne r
  have hn' : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp

/-- Cleared labels before reduction: refinement commutes with the half-turn. -/
theorem half_turn_refinement (r n m : ℕ) :
    r * (m + n) = r * m + (r * (2 * n)) / 2 := by
  rw [Nat.mul_add, Nat.mul_left_comm r 2, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- The half-turn acts by the parity character on Fourier labels. -/
theorem half_turn_character {n : ℕ} [NeZero n] (k : ZMod (2 * n)) :
    dualCircleChar k (n : ZMod (2 * n)) = (-1 : ℂ) ^ k.val := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [dualCircleChar, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : n < 2 * n)]
  push_cast
  rw [show -(2 * π * (k.val * (n : ℝ))) / (2 * n) = k.val * (-π) by field_simp,
    expAngle_nat]
  simp [expAngle]

end DoubleSpacetimeTheory.Resolution
