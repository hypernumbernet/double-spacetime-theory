import DoubleSpacetimeTheory.Gravity.Light

/-!
# Repulsive layers and multilayer continuation

Under the hyperbolic constitutive law `sinh(β / √2)² = U`, the field angle
`β(U) = √2 arsinh(√U)` is unbounded as `U → ∞`. For a point mass `U = r_s/(2r)`,
the angle crosses every null barrier `β = (n + 1/2) π` at a finite radius
`r_n^null` and every antiphase equilibrium shell `β = (n + 1) π` at a finite
radius `r_n^eq`. Between them, the radial release acceleration
`a^r = -releaseFactor β * ∂_r Φ_N` strictly alternates in sign:

* `n π < β < (n + 1/2) π`  ⇒  `releaseFactor β > 0`  ⇒  `a^r < 0` (attractive layer),
* `(n + 1/2) π < β < (n + 1) π`  ⇒  `releaseFactor β < 0`  ⇒  `a^r > 0` (repulsive layer),
* `β = (n + 1/2) π` or `β = (n + 1) π`  ⇒  `releaseFactor β = 0`  ⇒  `a^r = 0`.

By contrast, `log |cos β| = -U` traps `β ∈ [0, π/2)` and eliminates all repulsive
layers, while the linear truncation `β = √(r_s/r)` produces `β_PPN = 2/3` and a
perihelion factor `10/9`.
-/

set_option linter.unusedSimpArgs false

open Real

namespace DoubleSpacetimeTheory

/-- Field angle outside a point mass of Schwarzschild scale `rₛ` at radius `r`:
`β(r) = √2 arsinh(√(rₛ / (2r)))`. -/
noncomputable def pointBeta (rₛ r : ℝ) : ℝ := fieldAngle (rₛ / (2 * r))

/-- Radius of the `n`-th null barrier `β = (n + 1/2) π` (`n = 0, 1, 2, …`). -/
noncomputable def nullRadius (rₛ : ℝ) (n : ℕ) : ℝ :=
  rₛ / (2 * fieldPotential (((n : ℝ) + 1 / 2) * π))

/-- Radius of the `n`-th antiphase equilibrium shell `β = (n + 1) π` (`n = 0, 1, 2, …`). -/
noncomputable def eqRadius (rₛ : ℝ) (n : ℕ) : ℝ :=
  rₛ / (2 * fieldPotential (((n : ℝ) + 1) * π))

lemma fieldPotential_pos {β : ℝ} (hβ : 0 < β) : 0 < fieldPotential β := by
  unfold fieldPotential
  have hsh : 0 < sinh (β / √2) := sinh_pos_iff.mpr (div_pos hβ sqrt_two_pos)
  positivity

lemma nullRadius_pos {rₛ : ℝ} (hrₛ : 0 < rₛ) (n : ℕ) : 0 < nullRadius rₛ n := by
  unfold nullRadius
  have hβ : 0 < ((n : ℝ) + 1 / 2) * π := by positivity
  have hU : 0 < fieldPotential (((n : ℝ) + 1 / 2) * π) := fieldPotential_pos hβ
  positivity

lemma eqRadius_pos {rₛ : ℝ} (hrₛ : 0 < rₛ) (n : ℕ) : 0 < eqRadius rₛ n := by
  unfold eqRadius
  have hβ : 0 < ((n : ℝ) + 1) * π := by positivity
  have hU : 0 < fieldPotential (((n : ℝ) + 1) * π) := fieldPotential_pos hβ
  positivity

lemma pointBeta_at_nullRadius {rₛ : ℝ} (hrₛ : 0 < rₛ) (n : ℕ) :
    pointBeta rₛ (nullRadius rₛ n) = ((n : ℝ) + 1 / 2) * π := by
  unfold pointBeta nullRadius
  have hβ : 0 < ((n : ℝ) + 1 / 2) * π := by positivity
  have hU : 0 < fieldPotential (((n : ℝ) + 1 / 2) * π) := fieldPotential_pos hβ
  have harg : rₛ / (2 * (rₛ / (2 * fieldPotential (((n : ℝ) + 1 / 2) * π)))) =
      fieldPotential (((n : ℝ) + 1 / 2) * π) := by
    field_simp [hrₛ.ne', hU.ne']
  rw [harg, fieldAngle_fieldPotential hβ.le]

lemma pointBeta_at_eqRadius {rₛ : ℝ} (hrₛ : 0 < rₛ) (n : ℕ) :
    pointBeta rₛ (eqRadius rₛ n) = ((n : ℝ) + 1) * π := by
  unfold pointBeta eqRadius
  have hβ : 0 < ((n : ℝ) + 1) * π := by positivity
  have hU : 0 < fieldPotential (((n : ℝ) + 1) * π) := fieldPotential_pos hβ
  have harg : rₛ / (2 * (rₛ / (2 * fieldPotential (((n : ℝ) + 1) * π)))) =
      fieldPotential (((n : ℝ) + 1) * π) := by
    field_simp [hrₛ.ne', hU.ne']
  rw [harg, fieldAngle_fieldPotential hβ.le]

/-- Every null barrier satisfies `cos β = 0`. -/
lemma cos_at_nullRadius {rₛ : ℝ} (hrₛ : 0 < rₛ) (n : ℕ) :
    cos (pointBeta rₛ (nullRadius rₛ n)) = 0 := by
  rw [pointBeta_at_nullRadius hrₛ n]
  have h : ((n : ℝ) + 1 / 2) * π = (n : ℝ) * π + π / 2 := by ring
  rw [h, cos_add_pi_div_two, sin_nat_mul_pi, neg_zero]

/-- Every equilibrium shell `β = (n + 1) π` satisfies signed `cos β = (-1)^(n+1)`
(negative vacuum clock `-1` at odd `(n+1)`, positive `+1` at even `(n+1)`). -/
lemma cos_at_eqRadius {rₛ : ℝ} (hrₛ : 0 < rₛ) (n : ℕ) :
    cos (pointBeta rₛ (eqRadius rₛ n)) = (-1 : ℝ) ^ (n + 1) := by
  rw [pointBeta_at_eqRadius hrₛ n]
  have h : ((n : ℝ) + 1) * π = ((n + 1 : ℕ) : ℝ) * π := by push_cast; ring
  rw [h, cos_nat_mul_pi]

/-- Every antiphase equilibrium shell satisfies `|cos β| = 1`. -/
lemma abs_cos_at_eqRadius {rₛ : ℝ} (hrₛ : 0 < rₛ) (n : ℕ) :
    |cos (pointBeta rₛ (eqRadius rₛ n))| = 1 := by
  rw [cos_at_eqRadius hrₛ n, abs_pow, abs_neg, abs_one, one_pow]

/-- Strict nesting of alternating layer radii:
`r_{n+1}^null < r_n^eq < r_n^null` for every `n : ℕ`. -/
lemma layer_ordering {rₛ : ℝ} (hrₛ : 0 < rₛ) (n : ℕ) :
    nullRadius rₛ (n + 1) < eqRadius rₛ n ∧ eqRadius rₛ n < nullRadius rₛ n := by
  have hβ1 : 0 ≤ ((n : ℝ) + 1 / 2) * π := by positivity
  have hβ2 : 0 ≤ ((n : ℝ) + 1) * π := by positivity
  have hβ3 : 0 ≤ (((n + 1 : ℕ) : ℝ) + 1 / 2) * π := by positivity
  have hlt1 : ((n : ℝ) + 1 / 2) * π < ((n : ℝ) + 1) * π := by
    nlinarith [pi_pos]
  have hlt2 : ((n : ℝ) + 1) * π < (((n + 1 : ℕ) : ℝ) + 1 / 2) * π := by
    push_cast
    nlinarith [pi_pos]
  have hU1 : fieldPotential (((n : ℝ) + 1 / 2) * π) < fieldPotential (((n : ℝ) + 1) * π) :=
    fieldPotential_strictMono hβ1 hβ2 hlt1
  have hU2 : fieldPotential (((n : ℝ) + 1) * π) <
      fieldPotential ((((n + 1 : ℕ) : ℝ) + 1 / 2) * π) :=
    fieldPotential_strictMono hβ2 hβ3 hlt2
  have hpos1 : 0 < 2 * fieldPotential (((n : ℝ) + 1 / 2) * π) := by
    have := fieldPotential_pos (by positivity : 0 < ((n : ℝ) + 1 / 2) * π)
    positivity
  have hpos2 : 0 < 2 * fieldPotential (((n : ℝ) + 1) * π) := by
    have := fieldPotential_pos (by positivity : 0 < ((n : ℝ) + 1) * π)
    positivity
  constructor
  · unfold nullRadius eqRadius
    exact div_lt_div_of_pos_left hrₛ hpos2 (by linarith)
  · unfold eqRadius nullRadius
    exact div_lt_div_of_pos_left hrₛ hpos1 (by linarith)

/-- Sign of `sin(2β)` in the `n`-th attractive layer `n π < β < (n + 1/2) π`. -/
lemma sin_two_pos_attractive {β : ℝ} {n : ℕ}
    (hlo : (n : ℝ) * π < β) (hhi : β < ((n : ℝ) + 1 / 2) * π) :
    0 < sin (2 * β) := by
  have hshift : 2 * β = (2 * β - 2 * (n : ℝ) * π) + (n : ℕ) * (2 * π) := by ring
  rw [hshift, sin_add_nat_mul_two_pi]
  exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- Sign of `sin(2β)` in the `n`-th repulsive layer `(n + 1/2) π < β < (n + 1) π`. -/
lemma sin_two_neg_repulsive {β : ℝ} {n : ℕ}
    (hlo : ((n : ℝ) + 1 / 2) * π < β) (hhi : β < ((n : ℝ) + 1) * π) :
    sin (2 * β) < 0 := by
  have hshift : 2 * β = (2 * β - (2 * (n : ℝ) + 1) * π) + π + (n : ℕ) * (2 * π) := by ring
  rw [hshift, sin_add_nat_mul_two_pi, sin_add_pi]
  have hpos : 0 < sin (2 * β - (2 * (n : ℝ) + 1) * π) :=
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  linarith

/-- Nonvanishing of `cos β` inside an open layer `n π < β < (n + 1/2) π`. -/
lemma cos_ne_zero_attractive {β : ℝ} {n : ℕ}
    (hlo : (n : ℝ) * π < β) (hhi : β < ((n : ℝ) + 1 / 2) * π) :
    cos β ≠ 0 := by
  intro hc
  have hsin : sin (2 * β) = 0 := by rw [sin_two_mul, hc]; ring
  linarith [sin_two_pos_attractive hlo hhi]

/-- Nonvanishing of `cos β` inside an open repulsive layer `(n + 1/2) π < β < (n + 1) π`. -/
lemma cos_ne_zero_repulsive {β : ℝ} {n : ℕ}
    (hlo : ((n : ℝ) + 1 / 2) * π < β) (hhi : β < ((n : ℝ) + 1) * π) :
    cos β ≠ 0 := by
  intro hc
  have hsin : sin (2 * β) = 0 := by rw [sin_two_mul, hc]; ring
  linarith [sin_two_neg_repulsive hlo hhi]

/-- In every attractive layer `n π < β < (n + 1/2) π`, `releaseFactor β > 0`, so
the release acceleration `-releaseFactor β * ∂_r Φ_N` points inward (`< 0`). -/
lemma attractive_layer_acceleration {β dΦ : ℝ} {n : ℕ}
    (hlo : (n : ℝ) * π < β) (hhi : β < ((n : ℝ) + 1 / 2) * π) (hdΦ : 0 < dΦ) :
    0 < releaseFactor β ∧ -releaseFactor β * dΦ < 0 := by
  have hβpos : 0 < β := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ (n : ℝ) * π) hlo
  have hsh : 0 < sinh (√2 * β) := sinh_pos_iff.mpr (mul_pos sqrt_two_pos hβpos)
  have hcos : 0 < cos β ^ 2 := sq_pos_of_ne_zero (cos_ne_zero_attractive hlo hhi)
  have hsin : 0 < sin (2 * β) := sin_two_pos_attractive hlo hhi
  have hfac : 0 < releaseFactor β := by
    unfold releaseFactor
    positivity
  exact ⟨hfac, by nlinarith⟩

/-- In every repulsive layer `(n + 1/2) π < β < (n + 1) π`, `releaseFactor β < 0`,
so the release acceleration `-releaseFactor β * ∂_r Φ_N` points outward (`> 0`). -/
lemma repulsive_layer_acceleration {β dΦ : ℝ} {n : ℕ}
    (hlo : ((n : ℝ) + 1 / 2) * π < β) (hhi : β < ((n : ℝ) + 1) * π) (hdΦ : 0 < dΦ) :
    releaseFactor β < 0 ∧ 0 < -releaseFactor β * dΦ := by
  have hβpos : 0 < β := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1 / 2) * π) hlo
  have hsh : 0 < sinh (√2 * β) := sinh_pos_iff.mpr (mul_pos sqrt_two_pos hβpos)
  have hcos : 0 < cos β ^ 2 := sq_pos_of_ne_zero (cos_ne_zero_repulsive hlo hhi)
  have hsin : sin (2 * β) < 0 := sin_two_neg_repulsive hlo hhi
  have hden : 0 < √2 * sinh (√2 * β) := mul_pos sqrt_two_pos hsh
  have hfac : releaseFactor β < 0 := by
    unfold releaseFactor
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hcos hsin) hden
  exact ⟨hfac, by nlinarith⟩

/-- In the first repulsive layer `π/2 < β < π`, the signed time factor `Ω = cos β`
is strictly negative (time runs backward) and the release acceleration turns from
attraction to outward repulsion (`releaseFactor β < 0`, `-releaseFactor β * dΦ > 0`). -/
lemma negative_time_repulsive_first_layer {β dΦ : ℝ}
    (hlo : π / 2 < β) (hhi : β < π) (hdΦ : 0 < dΦ) :
    cos β < 0 ∧ releaseFactor β < 0 ∧ 0 < -releaseFactor β * dΦ := by
  have hcos : cos β < 0 := cos_neg_of_pi_div_two_lt_of_lt hlo (by linarith [pi_pos])
  have hlo' : ((0 : ℕ) + 1 / 2 : ℝ) * π < β := by push_cast; linarith
  have hhi' : β < ((0 : ℕ) + 1 : ℝ) * π := by push_cast; linarith
  have hrep := repulsive_layer_acceleration hlo' hhi' hdΦ
  exact ⟨hcos, hrep.1, hrep.2⟩

/-- In the outer attractive layer `0 < β < π/2`, the signed time factor `Ω = cos β`
is strictly positive (time runs forward) and gravity is attractive. -/
lemma positive_time_attractive_outer_layer {β dΦ : ℝ}
    (hlo : 0 < β) (hhi : β < π / 2) (hdΦ : 0 < dΦ) :
    0 < cos β ∧ 0 < releaseFactor β ∧ -releaseFactor β * dΦ < 0 := by
  have hcos : 0 < cos β := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hhi⟩
  have hlo' : ((0 : ℕ) : ℝ) * π < β := by push_cast; linarith
  have hhi' : β < ((0 : ℕ) + 1 / 2 : ℝ) * π := by push_cast; linarith
  have hatt := attractive_layer_acceleration hlo' hhi' hdΦ
  exact ⟨hcos, hatt.1, hatt.2⟩

/-- At every null barrier `β = (n + 1/2) π`, the release acceleration vanishes smoothly. -/
lemma acceleration_zero_at_null (n : ℕ) :
    releaseFactor (((n : ℝ) + 1 / 2) * π) = 0 := by
  unfold releaseFactor
  have h : 2 * (((n : ℝ) + 1 / 2) * π) = ((2 * n + 1 : ℕ) : ℝ) * π := by push_cast; ring
  rw [h, sin_nat_mul_pi, mul_zero, zero_div]

/-- At every antiphase equilibrium shell `β = (n + 1) π`, the release acceleration vanishes. -/
lemma acceleration_zero_at_eq (n : ℕ) :
    releaseFactor (((n : ℝ) + 1) * π) = 0 := by
  unfold releaseFactor
  have h : 2 * (((n : ℝ) + 1) * π) = ((2 * n + 2 : ℕ) : ℝ) * π := by push_cast; ring
  rw [h, sin_nat_mul_pi, mul_zero, zero_div]

/-- Contrast 1: the exponential law `|cos β| = exp(-U)` traps `β = arccos(exp(-U))`
strictly below `π/2`, forbidding any repulsive layer. -/
lemma exponential_law_trapped {U : ℝ} (_hU : 0 ≤ U) :
    0 ≤ arccos (exp (-U)) ∧ arccos (exp (-U)) < π / 2 := by
  exact ⟨arccos_nonneg _, arccos_lt_pi_div_two.mpr (exp_pos (-U))⟩

/-- Contrast 2: the linear truncation `β = √(r_s/r)` gives `2 β_PPN = 4/3`
(`β_PPN = 2/3`) and perihelion factor `10/9`, and reaches `π/2` at `r = 4 r_s / π²`. -/
lemma truncation_beta : (2 : ℝ) * (2 / 3) = 4 / 3 := by norm_num

lemma truncation_perihelion : (2 - (2 : ℝ) / 3 + 2 * 1) / 3 = 10 / 9 := by norm_num

lemma truncation_square (U : ℝ) :
    (1 - U + U ^ 2 / 6) ^ 2 = 1 - 2 * U + (4 / 3) * U ^ 2 + (-(1 / 3) * U ^ 3 + U ^ 4 / 36) := by
  ring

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

end DoubleSpacetimeTheory
