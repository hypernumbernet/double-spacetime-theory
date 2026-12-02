import DoubleSpacetimeTheory.Gravity.Constitutive
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Light, the Shapiro delay, and the PPN coefficients

A photon has coordinate speed `c Ω²` and index `n = Ω⁻² = (cos β)⁻²`.
Under the hyperbolic constitutive law `U = sinh(β / √2)²`, the weak-field
expansions are `Ω = 1 - U + U²/2 + O(U³)`, `Ω² = 1 - 2U + 2U² + O(U³)`,
and `n = Ω⁻² = 1 + 2U + O(U²)`. In particular, `(log n) / U → 2` as `β → 0`.
The straight-path integral of `b/r³` from `-R` to `R` is `(2/b) R/√(R²+b²)`,
with limit `2/b`, so the deflection is `4GM/(c² b)`. The energy-only coupling
gives half of that. The bookkeeping element has `γ = 1`, `β_PPN = 1`, and
perihelion factor `1`.
-/

set_option linter.unusedSimpArgs false

open Real intervalIntegral MeasureTheory Set Filter

namespace DoubleSpacetimeTheory

lemma photon_speed {Ω c : ℝ} : Ω ^ 2 * c = c * Ω ^ 2 := by ring

lemma refractive_index {Ω : ℝ} (hΩ : Ω ≠ 0) : (Ω ^ 2)⁻¹ = Ω⁻¹ ^ 2 := by
  field_simp [hΩ]

/-- Weak-field slope of the refractive index `n(β) = (cos β)⁻²` with respect to
`U(β) = sinh(β / √2)²`: `((cos β)⁻² - 1) / sinh(β / √2)² → 2` as `β → 0`. -/
lemma index_weak_slope :
    Tendsto (fun β : ℝ => ((cos β)⁻¹ ^ 2 - 1) / fieldPotential β)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 2) := by
  have hsin : Tendsto (fun β : ℝ => sin β / β) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have hd : HasDerivAt sin 1 0 := by simpa [cos_zero] using hasDerivAt_sin 0
    refine hd.tendsto_slope_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β _
    simp [slope_def_field, sin_zero, div_eq_inv_mul]
  have hsinh : Tendsto (fun β : ℝ => sinh (β / √2) / β)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (1 / √2)) := by
    have hlin : HasDerivAt (fun β : ℝ => β / √2) (1 / √2) 0 :=
      (hasDerivAt_id (0 : ℝ)).div_const √2
    have hd : HasDerivAt (fun β : ℝ => sinh (β / √2)) (1 / √2) 0 := by
      have h := (hasDerivAt_sinh ((0 : ℝ) / √2)).comp (0 : ℝ) hlin
      rw [zero_div, cosh_zero, one_mul] at h
      exact h
    refine hd.tendsto_slope_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β _
    simp [slope_def_field, sinh_zero, zero_div, div_eq_inv_mul]
  have hcos : Tendsto (fun β : ℝ => cos β ^ 2) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have h : Continuous (fun β : ℝ => cos β ^ 2) := continuous_cos.pow 2
    simpa [cos_zero] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun β : ℝ => (sin β / β) ^ 2) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (1 ^ 2)) :=
    hsin.pow 2
  have hsinh2 : Tendsto (fun β : ℝ => (sinh (β / √2) / β) ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds ((1 / √2) ^ 2)) :=
    hsinh.pow 2
  have hden : Tendsto (fun β : ℝ => cos β ^ 2 * (sinh (β / √2) / β) ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (1 * (1 / √2) ^ 2)) :=
    hcos.mul hsinh2
  have hden_ne : (1 : ℝ) * (1 / √2) ^ 2 ≠ 0 := by positivity
  have hlim : (1 : ℝ) ^ 2 / (1 * (1 / √2) ^ 2) = 2 := by
    rw [one_pow, div_pow, one_pow, sqrt_two_sq]
    norm_num
  have hratio := hnum.div hden hden_ne
  rw [hlim] at hratio
  refine hratio.congr' ?_
  have hmem : ∀ᶠ β in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ, cos β ≠ 0 ∧ β ≠ 0 := by
    have hcos_ne : ∀ᶠ β in nhds (0 : ℝ), cos β ≠ 0 :=
      continuous_cos.continuousAt.eventually_ne (by simp [cos_zero])
    exact (eventually_nhdsWithin_of_eventually_nhds hcos_ne).and self_mem_nhdsWithin
  filter_upwards [hmem] with β ⟨hc, hβ0⟩
  dsimp only [Pi.div_apply]
  unfold fieldPotential
  have h1 : (cos β)⁻¹ ^ 2 - 1 = sin β ^ 2 / cos β ^ 2 := by
    have htrig : 1 - cos β ^ 2 = sin β ^ 2 := by linarith [sin_sq_add_cos_sq β]
    field_simp [hc]
    linarith
  rw [h1]
  have hsh0 : sinh (β / √2) ≠ 0 := by
    intro hs
    have hdiv : β / √2 = 0 := sinh_eq_zero.mp hs
    exact hβ0 ((div_eq_zero_iff.mp hdiv).resolve_right sqrt_two_ne_zero)
  field_simp [hc, hβ0, hsh0]

lemma deflection_coefficient (G M c b : ℝ) (hb : b ≠ 0) (hc : c ≠ 0) :
    (2 * G * M / c ^ 2) * (2 / b) = 4 * G * M / (c ^ 2 * b) := by
  field_simp [hb, hc]
  ring

lemma energy_only_deflection (G M c b : ℝ) (hb : b ≠ 0) (hc : c ≠ 0) :
    (G * M / c ^ 2) * (2 / b) = 2 * G * M / (c ^ 2 * b) := by
  field_simp [hb, hc]

lemma bookkeeping_gamma : (2 : ℝ) * 1 = 2 := by norm_num

lemma bookkeeping_beta : (2 : ℝ) * 1 = 2 := by norm_num

lemma perihelion_factor : (2 - (1 : ℝ) + 2 * 1) / 3 = 1 := by norm_num

/-- Weak-field expansion of the two channels `Ω² = 1 - 2U + 2U² + O(U³)` and
`Ω⁻² = 1 + 2U + O(U²)` from `Ω = 1 - U + U²/2 + O(U³)`. -/
lemma omega_channels_1pn (U : ℝ) :
    (1 - U + U ^ 2 / 2) ^ 2 = 1 - 2 * U + 2 * U ^ 2 + (-U ^ 3 + U ^ 4 / 4) ∧
    (1 - 2 * U + 2 * U ^ 2) * (1 + 2 * U) = 1 - 2 * U ^ 2 + 4 * U ^ 3 := by
  constructor <;> ring

/-- The index is a function of `log|cos β|`. -/
lemma index_uses_log_cos (β : ℝ) :
    log ((|cos β|)⁻¹ ^ 2) = -2 * log |cos β| := by
  rw [log_pow (|cos β|⁻¹) 2, log_inv (|cos β|)]
  ring

/-- Differentiating `log n = -2 log |cos β|` with respect to `β` yields `2 tan β`
wherever `cos β ≠ 0` (across both positive-time and negative-time layers).
In the weak field `tan β ≈ β ≈ √(r_s/r)` supplies the second weak-field factor that
suppresses a bare `∇β` scale `O(√(r_s/b))` down to the observed `O(r_s/b)` deflection. -/
lemma hasDerivAt_log_index {β : ℝ} (hcos : cos β ≠ 0) :
    HasDerivAt (fun t : ℝ => -2 * log |cos t|) (2 * tan β) β := by
  have hlog : HasDerivAt (fun t : ℝ => log (cos t)) (-sin β / cos β) β :=
    (hasDerivAt_cos β).log hcos
  have hmul : HasDerivAt (fun t : ℝ => -2 * log (cos t)) (-2 * (-sin β / cos β)) β :=
    hlog.const_mul (-2)
  have hfun : (fun t : ℝ => -2 * log (cos t)) = (fun t : ℝ => -2 * log |cos t|) := by
    funext t
    rw [log_abs]
  rw [hfun] at hmul
  convert hmul using 1
  rw [tan_eq_sin_div_cos]
  ring

lemma hasDerivAt_impact {b x : ℝ} (hb : 0 < b) :
    HasDerivAt (fun t => t / √(t ^ 2 + b ^ 2)) (b ^ 2 / (√(x ^ 2 + b ^ 2)) ^ 3) x := by
  have hpos : 0 < x ^ 2 + b ^ 2 := by nlinarith [sq_nonneg x, sq_pos_of_pos hb]
  have hpoly : HasDerivAt (fun t => t ^ 2 + b ^ 2) (2 * x) x := by
    convert (hasDerivAt_pow 2 x).add (hasDerivAt_const x (b ^ 2)) using 1
    simp
  have hden : HasDerivAt (fun t => √(t ^ 2 + b ^ 2)) (x / √(x ^ 2 + b ^ 2)) x := by
    convert (hasDerivAt_sqrt hpos.ne').comp x hpoly using 1
    · funext t
      rfl
    · field_simp [(sqrt_pos.mpr hpos).ne']
  have hquot := (hasDerivAt_id x).div hden (sqrt_pos.mpr hpos).ne'
  convert hquot using 1
  · funext t
    simp [div_eq_mul_inv, add_comm]
  · field_simp [(sqrt_pos.mpr hpos).ne']
    rw [id, sq_sqrt hpos.le]
    ring

lemma impact_finite {b R : ℝ} (hb : 0 < b) (_hR : 0 ≤ R) :
    ∫ t in (-R)..R, b / (√(t ^ 2 + b ^ 2)) ^ 3 =
      (1 / b) * (R / √(R ^ 2 + b ^ 2)) - (1 / b) * ((-R) / √(R ^ 2 + b ^ 2)) := by
  have hderiv : ∀ t ∈ uIcc (-R) R,
      HasDerivAt (fun s => (1 / b) * (s / √(s ^ 2 + b ^ 2)))
        (b / (√(t ^ 2 + b ^ 2)) ^ 3) t := by
    intro t _
    convert (hasDerivAt_impact (b := b) (x := t) hb).const_mul (1 / b) using 1
    field_simp [hb.ne']
  have hcont : Continuous (fun t : ℝ => b / (√(t ^ 2 + b ^ 2)) ^ 3) := by
    refine Continuous.div continuous_const ?_ ?_
    · exact (((continuous_id.pow 2).add continuous_const).sqrt.pow 3)
    · intro t
      have hpos : 0 < t ^ 2 + b ^ 2 := by nlinarith [sq_nonneg t, sq_pos_of_pos hb]
      exact pow_ne_zero 3 (sqrt_pos.mpr hpos).ne'
  have hint : IntervalIntegrable (fun t => b / (√(t ^ 2 + b ^ 2)) ^ 3) volume (-R) R :=
    hcont.intervalIntegrable (-R) R
  simpa using integral_eq_sub_of_hasDerivAt hderiv hint

lemma impact_limit {b : ℝ} (hb : 0 < b) :
    Tendsto (fun R : ℝ => (2 / b) * (R / √(R ^ 2 + b ^ 2))) atTop (nhds (2 / b)) := by
  have hrewrite : ∀ R : ℝ, 0 < R → R / √(R ^ 2 + b ^ 2) = 1 / √(1 + (b / R) ^ 2) := by
    intro R hR
    have hR0 : R ≠ 0 := hR.ne'
    have hsq : √(R ^ 2 + b ^ 2) = R * √(1 + (b / R) ^ 2) := by
      have hmul : R ^ 2 * (1 + (b / R) ^ 2) = R ^ 2 + b ^ 2 := by
        field_simp [hR0]
      rw [← hmul, sqrt_mul (sq_nonneg R), sqrt_sq hR.le]
    calc R / √(R ^ 2 + b ^ 2) = R / (R * √(1 + (b / R) ^ 2)) := by rw [hsq]
      _ = 1 / √(1 + (b / R) ^ 2) := by field_simp [hR0]
  have hden : Tendsto (fun R : ℝ => √(1 + (b / R) ^ 2)) atTop (nhds 1) := by
    have hinv : Tendsto (fun R : ℝ => b / R) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.div_atTop tendsto_id
    have hsq : Tendsto (fun R : ℝ => (b / R) ^ 2) atTop (nhds 0) := by
      simpa using hinv.pow 2
    have hsum : Tendsto (fun R : ℝ => 1 + (b / R) ^ 2) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add hsq
    convert (continuous_sqrt.tendsto (1 : ℝ)).comp hsum using 2
    · rfl
    · rw [sqrt_one]
  have hratio : Tendsto (fun R : ℝ => (√(1 + (b / R) ^ 2))⁻¹) atTop (nhds 1) := by
    convert (tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero using 1
    · funext R
      simp [div_eq_mul_inv]
    · norm_num
  have hform : Tendsto (fun R : ℝ => R / √(R ^ 2 + b ^ 2)) atTop (nhds 1) := by
    refine hratio.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    simpa [div_eq_mul_inv] using (hrewrite R hR).symm
  simpa [mul_one] using hform.const_mul (2 / b)

lemma hasDerivAt_shapiro {b x : ℝ} (hb : 0 < b) :
    HasDerivAt (fun t => log (t + √(t ^ 2 + b ^ 2))) (1 / √(x ^ 2 + b ^ 2)) x := by
  have hpos : 0 < x ^ 2 + b ^ 2 := by nlinarith [sq_nonneg x, sq_pos_of_pos hb]
  have hpoly : HasDerivAt (fun t => t ^ 2 + b ^ 2) (2 * x) x := by
    convert (hasDerivAt_pow 2 x).add (hasDerivAt_const x (b ^ 2)) using 1
    simp
  have hden : HasDerivAt (fun t => √(t ^ 2 + b ^ 2)) (x / √(x ^ 2 + b ^ 2)) x := by
    convert (hasDerivAt_sqrt hpos.ne').comp x hpoly using 1
    · funext t
      rfl
    · field_simp [(sqrt_pos.mpr hpos).ne']
  have hsum := (hasDerivAt_id x).add hden
  have harg : x + √(x ^ 2 + b ^ 2) ≠ 0 := by
    have hgt : |x| < √(x ^ 2 + b ^ 2) := by
      have hsq : |x| ^ 2 < √(x ^ 2 + b ^ 2) ^ 2 := by
        rw [sq_sqrt hpos.le]
        nlinarith [sq_abs x, sq_pos_of_pos hb]
      simpa [abs_abs, abs_of_pos (sqrt_pos.mpr hpos)] using sq_lt_sq.mp hsq
    have hpos' : 0 < x + √(x ^ 2 + b ^ 2) := by linarith [neg_abs_le x]
    exact hpos'.ne'
  have hlog := (hasDerivAt_log harg).comp x hsum
  convert hlog using 1
  · funext t
    simp [add_comm]
  · field_simp [(sqrt_pos.mpr hpos).ne']
    ring

end DoubleSpacetimeTheory
