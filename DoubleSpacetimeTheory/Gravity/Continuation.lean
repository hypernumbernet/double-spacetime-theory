import DoubleSpacetimeTheory.Gravity.Constitutive

/-!
# The exact continuation and the truncation

For a point mass `Ω = exp(-r_s/(2r))`. The acceleration has magnitude
`exp(-2 r_s/r) GM/r²`, largest at `r = r_s`, and the coordinate speed of light
stays positive. The truncation `β = √(r_s/r)` produces `β_PPN = 2/3` and a
perihelion factor `10/9`, and it reaches `π/2` at `r = 4 r_s/π²`.
-/

set_option linter.unusedSimpArgs false

open Real

namespace DoubleSpacetimeTheory

noncomputable def pointOmega (rₛ r : ℝ) : ℝ := exp (-rₛ / (2 * r))

lemma point_omega_pos (rₛ r : ℝ) : 0 < pointOmega rₛ r := exp_pos _

lemma point_fourth {rₛ r : ℝ} (hr : r ≠ 0) :
    (pointOmega rₛ r) ^ 4 = exp (-(2 * rₛ) / r) := by
  unfold pointOmega
  rw [← exp_nat_mul]
  congr 1
  field_simp [hr]
  ring

lemma coordinate_light_positive {c rₛ r : ℝ} (hc : 0 < c) :
    0 < c * exp (-rₛ / r) := by
  exact mul_pos hc (exp_pos _)

/-- `2 β_PPN = 4/3` gives `β_PPN = 2/3`, and with `γ = 1` the perihelion factor is `10/9`. -/
lemma truncation_beta : (2 : ℝ) * (2 / 3) = 4 / 3 := by norm_num

lemma truncation_perihelion : (2 - (2 : ℝ) / 3 + 2 * 1) / 3 = 10 / 9 := by norm_num

lemma truncation_square (U : ℝ) :
    (1 - U + U ^ 2 / 6) ^ 2 = 1 - 2 * U + (4 / 3) * U ^ 2 + (-(1 / 3) * U ^ 3 + U ^ 4 / 36) := by
  ring

/-- `√(2U) = π/2` with `U = r_s/(2r)` is the radius `r = 4 r_s/π²`. -/
lemma truncation_radius {rₛ r : ℝ} (hr : r ≠ 0) (h : √(rₛ / r) = π / 2) :
    r = 4 * rₛ / π ^ 2 := by
  have hπ : (π : ℝ) ≠ 0 := pi_ne_zero
  have hrₛ : rₛ ≠ 0 := by
    intro hrs
    have h0 : (0 : ℝ) = π / 2 := by simpa [hrs, Real.sqrt_zero] using h
    linarith [pi_pos, h0]
  have hnn : 0 ≤ rₛ / r := by
    by_contra hlt
    have hneg : rₛ / r < 0 := lt_of_not_ge hlt
    have h0 : √(rₛ / r) = 0 := Real.sqrt_eq_zero_of_nonpos hneg.le
    rw [h0] at h
    linarith [pi_pos]
  have hsq := congrArg (fun t : ℝ => t ^ 2) h
  rw [sq_sqrt hnn, div_pow] at hsq
  field_simp [hr, hrₛ, hπ] at hsq ⊢
  nlinarith [hsq]

/-- The logarithmic derivative of `exp(-2 r_s/r) / r²` vanishes exactly at `r = r_s`. -/
lemma max_at_schwarzschild {rₛ r : ℝ} (hr : r ≠ 0) :
    2 * rₛ / r ^ 2 - 2 / r = 0 ↔ r = rₛ := by
  field_simp [hr]
  constructor <;> intro h <;> linarith

end DoubleSpacetimeTheory
