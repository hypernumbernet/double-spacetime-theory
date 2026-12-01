import DoubleSpacetimeTheory.Gravity.Constitutive

/-!
# The moving clock and the redshift

With signed `Ω = cos β`, the static proper-time rate is `dτ_st/dt = Ω = cos β`,
which becomes negative (`dτ_st/dt < 0`) whenever `cos β < 0`. The moving
proper-time rate is `dτ/dt = Ω √(1 - v²/(c² Ω⁴))`, so the ratio to the local
static clock `dτ/dτ_st = √(1 - (v/Ω²)²/c²)` holds for every nonzero signed `Ω`
(both positive-time and negative-time layers). Along a ray `E = H/Ω`, giving
the signed energy ratio `E_rec / E_em = Ω_em / Ω_rec = cos β_em / cos β_rec`
and positive frequency ratio `|cos β_em| / |cos β_rec|`. At the shells
`β = n π`, `Ω = (-1)^n`, alternating between forward (`+1`) and time-reversed
(`-1`) vacuum clock rates.
-/

set_option linter.unusedSimpArgs false

open Real

namespace DoubleSpacetimeTheory

/-- The moving-to-static clock ratio holds for every nonzero signed `Ω`,
whether `Ω > 0` (forward time) or `Ω < 0` (negative time). -/
lemma moving_clock_ratio {Ω c v : ℝ} (hΩ : Ω ≠ 0) (hc : 0 < c) :
    (Ω * √(1 - v ^ 2 / (c ^ 2 * Ω ^ 4))) / Ω =
      √(1 - (v / Ω ^ 2) ^ 2 / c ^ 2) := by
  have harg : 1 - v ^ 2 / (c ^ 2 * Ω ^ 4) = 1 - (v / Ω ^ 2) ^ 2 / c ^ 2 := by
    field_simp [hΩ, hc.ne']
  rw [harg, mul_div_cancel_left₀ _ hΩ]

/-- On the ray with signed `H = Ω |Ω| c |p|`, `|p| = |H|/(Ω² c)`, so
`E = |Ω| c |p| = |H|/|Ω|`. -/
lemma ray_energy {Ω c H : ℝ} (hΩ : Ω ≠ 0) (hc : 0 < c) :
    |Ω| * c * (|H| / (Ω ^ 2 * c)) = |H| / |Ω| := by
  have hsq : Ω ^ 2 = |Ω| ^ 2 := (sq_abs Ω).symm
  rw [hsq]
  have habs : |Ω| ≠ 0 := abs_ne_zero.mpr hΩ
  field_simp [habs, hc.ne']

lemma energy_inverse {Ω H : ℝ} (hΩ : Ω ≠ 0) : H / Ω = H * Ω⁻¹ := by
  field_simp [hΩ]

/-- Conserved `H` gives the exact signed energy ratio
`E_rec / E_em = Ω_em / Ω_rec = cos β_em / cos β_rec` across both positive-time
and negative-time layers. -/
lemma redshift_ratio {Ωe Ωr H : ℝ} (hΩe : Ωe ≠ 0) (hΩr : Ωr ≠ 0) (hH : H ≠ 0) :
    (H / Ωr) / (H / Ωe) = Ωe / Ωr := by
  field_simp [hΩe, hΩr, hH]

/-- At the shells `β = n π`, the signed clock factor is `cos(n π) = (-1)^n`
(antiphase negative vacuum rate `-1` for odd `n`, forward vacuum rate `+1` for
even `n`), with magnitude `1`. -/
lemma antiphase_signed_clock (n : ℤ) : cos (n * π) = (-1 : ℝ) ^ n :=
  cos_int_mul_pi n

lemma antiphase_vacuum_clock (n : ℤ) : |cos (n * π)| = 1 := by
  rw [cos_int_mul_pi, abs_zpow, abs_neg, abs_one, one_zpow]

/-- Weak-field first-order redshift: `(1 + Φ_e / c²) / (1 + Φ_r / c²)` has linear
numerator difference `-(Φ_r - Φ_e) / c²`. -/
lemma redshift_weak_first_order (Φe Φr c : ℝ) (hc : c ≠ 0) :
    (1 + Φe / c ^ 2) - (1 + Φr / c ^ 2) = -(Φr - Φe) / c ^ 2 := by
  field_simp [hc]
  ring

end DoubleSpacetimeTheory
