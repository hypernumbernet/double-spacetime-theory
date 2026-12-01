import DoubleSpacetimeTheory.Gravity.RestFrame

/-!
# The conformal reading, refused

`g = Ω² η` has the same null cone as Minkowski space, so a ray is a straight null
line of the chart and its coordinate speed is `c`. At linear order the shared
factor forces `γ = -1`. Imposing `β²/2 = U` produces `β_PPN = 2/3` and a
perihelion factor `-2/9`.
-/

set_option linter.unusedSimpArgs false

open Real

namespace DoubleSpacetimeTheory

lemma conformal_null {Ω q : ℝ} (hΩ : Ω ≠ 0) : Ω ^ 2 * q = 0 ↔ q = 0 := by
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hΩ)
  · intro h
    simp [h]

/-- A Minkowski-null segment of coordinate time `dt` has spatial length `c|dt|`. -/
lemma coordinate_speed {c dt r : ℝ} (hc : 0 < c) (hdt : dt ≠ 0)
    (h : -((c * dt) * (c * dt)) + r * r = 0) : |r| / |dt| = c := by
  have hr : r * r = (c * dt) * (c * dt) := by linarith
  have habs : |r| = |c * dt| :=
    (sq_eq_sq_iff_abs_eq_abs r (c * dt)).mp (by simpa [pow_two] using hr)
  rw [habs, abs_mul, abs_of_pos hc, mul_div_cancel_right₀ _ (abs_ne_zero.mpr hdt)]

/-- On a null vector the Christoffel contraction is a multiple of the vector. -/
lemma geodesic_reparam {Ω kd kρ q : ℝ} (hΩ : Ω ≠ 0) (hq : q = 0) :
    Ω⁻¹ * (kρ * kd + kρ * kd - q * kρ) = 2 * kρ * (kd / Ω) := by
  rw [hq, zero_mul, sub_zero]
  field_simp [hΩ]
  ring

/-- The two metric legs share one linear factor, so `γ = -1` and `1 + γ = 0`. -/
lemma shared_factor_gamma {U γ : ℝ} (hU : U ≠ 0) (h : 1 - 2 * U = 1 + 2 * γ * U) :
    γ = -1 ∧ 1 + γ = 0 := by
  have h0 : (γ + 1) * U = 0 := by linarith
  have hγ : γ + 1 = 0 := (mul_eq_zero.mp h0).resolve_right hU
  constructor
  · linarith
  · simpa [add_comm] using hγ

lemma truncated_cosine_square (U : ℝ) :
    (1 - U + U ^ 2 / 6) ^ 2 =
      1 - 2 * U + (4 / 3) * U ^ 2 + (-(1 / 3) * U ^ 3 + U ^ 4 / 36) := by
  ring

/-- The `U²` coefficient `4/3` is `2 β_PPN` with `β_PPN = 2/3`. -/
lemma refused_beta_ppn : (2 : ℝ) * (2 / 3) = 4 / 3 := by norm_num

/-- With `γ = -1` and `β_PPN = 2/3` the perihelion factor is `-2/9`. -/
lemma refused_perihelion : (2 - (2 : ℝ) / 3 + 2 * (-1)) / 3 = -2 / 9 := by norm_num

/-- `β²/2 = U` turns the degree-four truncation of the cosine into `1 - U + U²/6`. -/
lemma strict_square_truncation {β U : ℝ} (h : β ^ 2 / 2 = U) :
    1 - β ^ 2 / 2 + β ^ 4 / 24 = 1 - U + U ^ 2 / 6 := by
  have h4 : β ^ 4 = 4 * U ^ 2 := by
    have : β ^ 4 = (β ^ 2) ^ 2 := by ring
    rw [this, show β ^ 2 = 2 * U by linarith, ]
    ring
  rw [h, h4]
  ring

end DoubleSpacetimeTheory
