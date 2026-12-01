import DoubleSpacetimeTheory.Gravity.FourMomentum

/-!
# The moving clock and the redshift

The proper-time rate is `Ω √(1 - v²/(c² Ω⁴))`, and the local speed is `v/Ω²`.
Along a ray `E = H/Ω`, so a conserved `H` makes the received frequency
`Ω_em/Ω_rec = exp(-(Φ_rec - Φ_em)/c²)`.
-/

set_option linter.unusedSimpArgs false

open Real

namespace DoubleSpacetimeTheory

lemma moving_clock_ratio {Ω c v : ℝ} (hΩ : 0 < Ω) (hc : 0 < c)
    (hrad : 0 ≤ 1 - v ^ 2 / (c ^ 2 * Ω ^ 4)) :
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

/-- Conserved `H` sends the frequency ratio to `Ω_em/Ω_rec = exp(-ΔΦ/c²)`,
where `ΔΦ` is the potential at reception minus the potential at emission. -/
lemma redshift {Ωe Ωr Φe Φr c H : ℝ} (hΩe : 0 < Ωe) (hΩr : 0 < Ωr) (hc : c ≠ 0)
    (hH : H ≠ 0) (hΩe' : Ωe = exp (Φe / c ^ 2)) (hΩr' : Ωr = exp (Φr / c ^ 2)) :
    (H / Ωr) / (H / Ωe) = Ωe / Ωr ∧ Ωe / Ωr = exp (-(Φr - Φe) / c ^ 2) := by
  constructor
  · field_simp [hΩe.ne', hΩr.ne', hH]
  · rw [hΩe', hΩr', ← exp_sub]
    congr 1
    field_simp [hc]
    ring

end DoubleSpacetimeTheory
