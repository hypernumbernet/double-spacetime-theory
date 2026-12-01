import DoubleSpacetimeTheory.Gravity.Constitutive

/-!
# The moving clock and the redshift

The proper-time rate is `Ω √(1 - v²/(c² Ω⁴))`, and the local speed is `v/Ω²`.
Along a ray `E = H/Ω`, so a conserved `H` gives the exact frequency ratio
`ν_rec / ν_em = Ω_em / Ω_rec = |cos β_em| / |cos β_rec|` across every layer.
At an antiphase equilibrium shell `β = n π`, `Ω = 1` and the static clock runs
at the vacuum rate.
-/

set_option linter.unusedSimpArgs false

open Real

namespace DoubleSpacetimeTheory

lemma moving_clock_ratio {Ω c v : ℝ} (hΩ : 0 < Ω) (hc : 0 < c) :
    (Ω * √(1 - v ^ 2 / (c ^ 2 * Ω ^ 4))) / Ω =
      √(1 - (v / Ω ^ 2) ^ 2 / c ^ 2) := by
  have harg : 1 - v ^ 2 / (c ^ 2 * Ω ^ 4) = 1 - (v / Ω ^ 2) ^ 2 / c ^ 2 := by
    field_simp [hΩ.ne', hc.ne']
  rw [harg, mul_div_cancel_left₀ _ hΩ.ne']

/-- On the ray `|p| = H/(Ω² c)`, so `E = Ω c |p|` is `H/Ω`. -/
lemma ray_energy {Ω c H : ℝ} (hΩ : 0 < Ω) (hc : 0 < c) :
    Ω * c * (H / (Ω ^ 2 * c)) = H / Ω := by
  field_simp [hΩ.ne', hc.ne']

lemma energy_inverse {Ω H : ℝ} (hΩ : Ω ≠ 0) : H / Ω = H * Ω⁻¹ := by
  field_simp [hΩ]

/-- Conserved `H` gives the exact gravitational redshift ratio
`ν_rec / ν_em = Ω_em / Ω_rec = |cos β_em| / |cos β_rec|`. -/
lemma redshift_ratio {Ωe Ωr H : ℝ} (hΩe : 0 < Ωe) (hΩr : 0 < Ωr) (hH : H ≠ 0) :
    (H / Ωr) / (H / Ωe) = Ωe / Ωr := by
  field_simp [hΩe.ne', hΩr.ne', hH]

/-- At any antiphase equilibrium shell `β = n π`, `|cos β| = 1`, so the static
clock rate returns to the vacuum rate. -/
lemma antiphase_vacuum_clock (n : ℤ) : |cos (n * π)| = 1 := by
  rw [cos_int_mul_pi, abs_zpow, abs_neg, abs_one, one_zpow]

/-- Weak-field first-order redshift: `(1 + Φ_e / c²) / (1 + Φ_r / c²)` has linear
numerator difference `-(Φ_r - Φ_e) / c²`. -/
lemma redshift_weak_first_order (Φe Φr c : ℝ) (hc : c ≠ 0) :
    (1 + Φe / c ^ 2) - (1 + Φr / c ^ 2) = -(Φr - Φe) / c ^ 2 := by
  field_simp [hc]
  ring

end DoubleSpacetimeTheory
