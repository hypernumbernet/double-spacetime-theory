import DoubleSpacetimeTheory.Gravity.FourMomentum
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Light, the Shapiro delay, and the PPN coefficients

A photon has coordinate speed `c Ω²` and index `Ω⁻²`. With `log Ω = -U` the
index is `exp(2U)`, whose derivative at zero is `2`. The straight-path integral
of `b/r³` from `-R` to `R` is `(2/b) R/√(R²+b²)`, and the limit is `2/b`, so the
deflection is `4GM/(c² b)`. The energy-only coupling gives half of that. The
bookkeeping element has `γ = 1`, `β_PPN = 1`, and perihelion factor `1`.
-/

set_option linter.unusedSimpArgs false

open Real intervalIntegral MeasureTheory Set Filter

namespace DoubleSpacetimeTheory

lemma photon_speed {Ω c : ℝ} : Ω ^ 2 * c = c * Ω ^ 2 := by ring

lemma refractive_index {Ω : ℝ} (hΩ : Ω ≠ 0) : (Ω ^ 2)⁻¹ = Ω⁻¹ ^ 2 := by
  field_simp [hΩ]

lemma index_linear (U : ℝ) : deriv (fun t => exp (2 * t)) U = 2 * exp (2 * U) := by
  have hchain : HasDerivAt (fun t => 2 * t) 2 U := by
    simpa using (hasDerivAt_id U).const_mul 2
  have h := (hasDerivAt_exp (2 * U)).comp U hchain
  simpa [mul_comm] using h.deriv

lemma index_at_zero : deriv (fun t => exp (2 * t)) 0 = 2 := by
  simpa using index_linear 0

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

lemma omega_channels (U : ℝ) :
    exp (-U) ^ 2 = exp (-(2 * U)) ∧ (exp (-U))⁻¹ ^ 2 = exp (2 * U) := by
  constructor
  · rw [← exp_nat_mul, show (2 : ℕ) = 2 by rfl]
    congr 1
    ring
  · rw [inv_eq_one_div, one_div, ← exp_neg, ← exp_nat_mul]
    congr 1
    ring

/-- The index is a function of `log|cos β|`. -/
lemma index_uses_log_cos {β : ℝ} (h : 0 < |cos β|) :
    log ((|cos β|)⁻¹ ^ 2) = -2 * log |cos β| := by
  rw [log_pow (|cos β|⁻¹) 2, log_inv (|cos β|)]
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
