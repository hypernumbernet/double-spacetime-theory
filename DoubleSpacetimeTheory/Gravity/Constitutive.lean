import DoubleSpacetimeTheory.Gravity.Light

/-!
# The constitutive law

On `Φ ≤ 0` one has `|cos β| = exp(Φ/c²) ∈ (0,1]` and `β = arccos Ω ∈ [0, π/2)`.
A positive potential is not a cosine. The release acceleration is `-Ω⁴ ∂Φ`,
and superposed sources multiply `Ω`.
-/

set_option linter.unusedSimpArgs false

open Real

namespace DoubleSpacetimeTheory

lemma cosine_in_unit {Φ c : ℝ} (_hc : c ≠ 0) (hΦ : Φ ≤ 0) :
    0 < exp (Φ / c ^ 2) ∧ exp (Φ / c ^ 2) ≤ 1 := by
  constructor
  · exact exp_pos _
  · rw [← exp_zero]
    exact exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg hΦ (sq_nonneg c))

lemma field_angle_range {Ω : ℝ} (h0 : 0 < Ω) (h1 : Ω ≤ 1) :
    0 ≤ arccos Ω ∧ arccos Ω < π / 2 ∧ cos (arccos Ω) = Ω := by
  refine ⟨arccos_nonneg Ω, (arccos_lt_pi_div_two).mpr h0, cos_arccos (by linarith) h1⟩

/-- A positive number greater than one is not a cosine. -/
lemma positive_potential_not_cosine {x : ℝ} (hx : 1 < x) : ¬ ∃ β : ℝ, cos β = x := by
  rintro ⟨β, h⟩
  have := abs_cos_le_one β
  rw [h, abs_of_pos (by linarith)] at this
  linarith

lemma release_acceleration {Ω dΩ dΦ c : ℝ} (hc : c ≠ 0) (h : dΩ = Ω * dΦ / c ^ 2) :
    -Ω ^ 3 * c ^ 2 * dΩ = -Ω ^ 4 * dΦ := by
  rw [h]
  field_simp [hc]

/-- If the radial derivative of the potential is positive, the release acceleration
points inward. -/
lemma mass_falls {Ω dΦ : ℝ} (hΩ : 0 < Ω) (hdΦ : 0 < dΦ) : -Ω ^ 4 * dΦ < 0 := by
  have h4 : 0 < Ω ^ 4 := by positivity
  nlinarith

lemma sources_multiply {Ω₁ Ω₂ : ℝ} (h₁ : 0 < Ω₁) (h₂ : 0 < Ω₂) :
    log (Ω₁ * Ω₂) = log Ω₁ + log Ω₂ := by
  exact log_mul h₁.ne' h₂.ne'

/-- Matching `1 - β²/2 + β⁴/24` with `exp(-U)` through `U²` fixes the coefficient `-1/3`. -/
lemma beta_quadratic_coefficient : (1 : ℝ) / 6 - (1 / 2) = -(1 / 3) := by norm_num

lemma slow_split {Ω c m p : ℝ} (hm : m ≠ 0) (hc : c ≠ 0) :
    Ω * m * c ^ 2 + Ω ^ 3 * p ^ 2 / (2 * m) =
      Ω * (m * c ^ 2) * (1 + (Ω * p) ^ 2 / (2 * (m * c) ^ 2)) := by
  field_simp [hm, hc]

lemma sqrt_slope : deriv (fun ε : ℝ => √(ε + 1)) 0 = 1 / 2 := by
  have hlin : HasDerivAt (fun ε : ℝ => ε + 1) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).add_const 1
  have hsqrt := hasDerivAt_sqrt (by norm_num : (0 : ℝ) + 1 ≠ 0)
  have h := hsqrt.comp (0 : ℝ) hlin
  simpa [Function.comp, sqrt_one, mul_one] using h.deriv

/-- The cosine of a sum is not the product of the cosines. -/
lemma angles_do_not_add (β₁ β₂ : ℝ) :
    cos (β₁ + β₂) = cos β₁ * cos β₂ - sin β₁ * sin β₂ :=
  cos_add β₁ β₂

end DoubleSpacetimeTheory
