import DoubleSpacetimeTheory.Algebra.Biquaternion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Dual three-sphere `S³` azimuthal equidistant log chart and intermediate-axis reversal

Every massive particle carries a compact dual sector on the unit-quaternion three-sphere
`S³ ≅ SU(2)`. Projecting `S³` to the tangent chart via the azimuthal equidistant logarithm
`log(cos χ + n sin χ) = χ n` (`0 < χ < π`) establishes purely geometrically (with no
external bilinear form):

1. **Left-translation invariance of relative rotors**: for every unit quaternion `g ∈ S³`,
   the relative rotor `ρ(a, b) = a* b` obeys `ρ(g a, g b) = ρ(a, b)`.
2. **Chart velocity of a left translation**: multiplying `cos χ + J sin χ` (chart vector
   `(0, χ, 0)`) on the left by `cos t + I sin t` induces at `t = 0` the exact chart velocity
   `(χ cot χ, 0, χ) = χ cot χ e₁ + e₁ × (0, χ, 0)`, which reduces purely to the cross product
   `(0, 0, π/2)` at the equator `χ = π/2`.
3. **Equal-distance great-circle chord moment**:
   `M(χ, α) = (1 - cos α) χ (χ - sin χ cos χ) sin α`
   vanishes on a common ray (`α = 0` or `π`) and at the origin (`χ = 0`), is strictly positive
   on `(0, π) × (0, π)`, and is odd in `α` so mirror pairs cancel identically.
4. **Exact intermediate-axis reversal (Dzhanibekov separatrix)**:
   for principal moments `0 < I₁ < I₂ < I₃` and `B > 0`, the explicit hyperbolic profile
   `ω₁(t) = A sech(kt)`, `ω₂(t) = B tanh(kt)`, `ω₃(t) = C sech(kt)`
   solves Euler's torque-free rigid-body equations for all `t ∈ ℝ`, conserves exact kinetic
   energy `E = (1/2) I₂ B²` and squared angular momentum `L² = I₂² B² = 2 E I₂`, reverses
   sign cleanly across `t = 0` (`ω₂ < 0` for `t < 0`, `ω₂ = 0` at `t = 0`, `ω₂ > 0` for
   `t > 0`), and attains half-amplitude `ω₂ = ±B/2` at `t = ±(log 3)/(2 k)`.
-/

set_option linter.unusedSimpArgs false

open Real Quaternion

namespace DoubleSpacetimeTheory

/-! ### Relative unit-quaternion rotor and left-translation invariance on `S³` -/

/-- Relative rotor `ρ(a, b) = a* b` of two unit quaternions on `S³`. -/
def relRotor (a b : Quat) : Quat := star a * b

/-- A common left multiplication by any unit quaternion `g` (`normSq g = 1`) leaves every
relative rotor unchanged: `ρ(g a, g b) = ρ(a, b)`. -/
theorem relRotor_left_invariant (g a b : Quat) (hg : Quaternion.normSq g = 1) :
    relRotor (g * a) (g * b) = relRotor a b := by
  have hgg : star g * g = 1 := by
    apply Quaternion.ext <;> simp [Quaternion.normSq_def] at hg ⊢ <;> linarith
  unfold relRotor
  rw [star_mul, mul_assoc, ← mul_assoc (star g) g b, hgg, one_mul]

/-- The one-parameter subgroup `g(t) = cos t + I sin t` lies on the unit three-sphere `S³`. -/
noncomputable def leftTransI (t : ℝ) : Quat := ⟨Real.cos t, Real.sin t, 0, 0⟩

lemma normSq_leftTransI (t : ℝ) : Quaternion.normSq (leftTransI t) = 1 := by
  simp only [leftTransI, Quaternion.normSq_def, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
    mul_zero, add_zero]
  simpa [sq] using Real.cos_sq_add_sin_sq t

/-! ### Azimuthal equidistant chart velocity of left translation -/

/-- Radial scale factor `α(t) / sin α(t)` for `α(t) = arccos(cos t cos χ)`. -/
noncomputable def s3LogScale (χ t : ℝ) : ℝ :=
  let α := Real.arccos (Real.cos t * Real.cos χ)
  α / Real.sin α

/-- The three chart components of `log((cos t + I sin t)(cos χ + J sin χ))` on `ℝ³`. -/
noncomputable def s3LogCurve (χ t : ℝ) : Fin 3 → ℝ
  | 0 => s3LogScale χ t * (Real.sin t * Real.cos χ)
  | 1 => s3LogScale χ t * (Real.cos t * Real.sin χ)
  | 2 => s3LogScale χ t * (Real.sin t * Real.sin χ)

/-- At `t = 0`, for any `χ ∈ (0, π)`, the azimuthal equidistant chart position is `(0, χ, 0)`
and the chart velocity induced by left multiplication by `cos t + I sin t` is exactly
`(χ cot χ, 0, χ) = χ cot χ e₁ + e₁ × (0, χ, 0)`. -/
theorem s3LogCurve_pos_and_velocity {χ : ℝ} (h0 : 0 < χ) (hπ : χ < π) :
    s3LogCurve χ 0 = ![0, χ, 0] ∧
    HasDerivAt (fun t => s3LogCurve χ t 0) (χ * (Real.cos χ / Real.sin χ)) 0 ∧
    HasDerivAt (fun t => s3LogCurve χ t 1) 0 0 ∧
    HasDerivAt (fun t => s3LogCurve χ t 2) χ 0 := by
  have hsin_pos : 0 < Real.sin χ := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hsin_ne : Real.sin χ ≠ 0 := hsin_pos.ne'
  have hcos_gt : -1 < Real.cos χ := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hπ
    simpa [Real.cos_pi] using this
  have hcos_lt : Real.cos χ < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ.le h0
    simpa [Real.cos_zero] using this
  have hα0 : Real.arccos (Real.cos 0 * Real.cos χ) = χ := by
    rw [Real.cos_zero, one_mul, Real.arccos_cos h0.le hπ.le]
  have hscale0 : s3LogScale χ 0 = χ / Real.sin χ := by
    simp only [s3LogScale, hα0]
  let w : ℝ → ℝ := fun t => Real.cos t * Real.cos χ
  have hw0 : w 0 = Real.cos χ := by simp [w, Real.cos_zero]
  have hw : HasDerivAt w 0 0 := by
    have h := (Real.hasDerivAt_cos 0).mul_const (Real.cos χ)
    simpa [w, Real.sin_zero] using h
  have hα_deriv : HasDerivAt (fun t => Real.arccos (w t)) 0 0 := by
    have ha : HasDerivAt Real.arccos (-(1 / √(1 - (w 0) ^ 2))) (w 0) := by
      rw [hw0]
      exact Real.hasDerivAt_arccos hcos_gt.ne' hcos_lt.ne
    have hcomp := ha.comp 0 hw
    simpa [Function.comp_def] using hcomp
  have hsinα_deriv : HasDerivAt (fun t => Real.sin (Real.arccos (w t))) 0 0 := by
    have hs := hα_deriv.sin
    rw [mul_zero] at hs
    exact hs
  have hscale_deriv : HasDerivAt (s3LogScale χ) 0 0 := by
    have hq := hα_deriv.div hsinα_deriv (by rw [hα0]; exact hsin_ne)
    have hf : s3LogScale χ = fun t =>
        Real.arccos (Real.cos t * Real.cos χ) /
          Real.sin (Real.arccos (Real.cos t * Real.cos χ)) := rfl
    rw [hf]
    convert hq using 1
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext k
    fin_cases k
    · simp [s3LogCurve, Real.sin_zero]
    · simp [s3LogCurve, hscale0, Real.cos_zero]
      field_simp [hsin_ne]
    · simp [s3LogCurve, Real.sin_zero]
  · have hv0 : HasDerivAt (fun t => Real.sin t * Real.cos χ) (Real.cos χ) 0 := by
      have h := (Real.hasDerivAt_sin 0).mul_const (Real.cos χ)
      simpa [Real.cos_zero] using h
    have hm := hscale_deriv.mul hv0
    convert hm using 1
    · rfl
    · rw [hscale0]; ring
  · have hv1 : HasDerivAt (fun t => Real.cos t * Real.sin χ) 0 0 := by
      have h := (Real.hasDerivAt_cos 0).mul_const (Real.sin χ)
      simpa [Real.sin_zero] using h
    have hm := hscale_deriv.mul hv1
    convert hm using 1
    · rfl
    · ring
  · have hv2 : HasDerivAt (fun t => Real.sin t * Real.sin χ) (Real.sin χ) 0 := by
      have h := (Real.hasDerivAt_sin 0).mul_const (Real.sin χ)
      simpa [Real.cos_zero] using h
    have hm := hscale_deriv.mul hv2
    convert hm using 1
    · rfl
    · rw [hscale0]
      field_simp [hsin_ne]
      ring

/-- At the equator `χ = π/2`, `cot(π/2) = 0`, so the left-translation chart velocity is
purely the cross product `(0, 0, π/2)`. -/
lemma s3LogCurve_equator_velocity :
    HasDerivAt (fun t => s3LogCurve (π / 2) t 0) 0 0 ∧
    HasDerivAt (fun t => s3LogCurve (π / 2) t 1) 0 0 ∧
    HasDerivAt (fun t => s3LogCurve (π / 2) t 2) (π / 2) 0 := by
  have h := s3LogCurve_pos_and_velocity (χ := π / 2) (by positivity) (by linarith [pi_pos])
  refine ⟨?_, h.2.2.1, h.2.2.2⟩
  simpa [Real.cos_pi_div_two] using h.2.1

/-! ### Equal-distance great-circle chord moment -/

/-- Equal-distance great-circle chord moment `M(χ, α) = (1 - cos α) χ (χ - sin χ cos χ) sin α`. -/
noncomputable def chordMoment (χ α : ℝ) : ℝ :=
  (1 - Real.cos α) * χ * (χ - Real.sin χ * Real.cos χ) * Real.sin α

/-- The chord moment vanishes on a common ray (`α = 0` or `π`) and at the chart origin
(`χ = 0`), is odd in `α` (so mirror pairs cancel identically), and is strictly positive on
`(0, π) × (0, π)`. -/
theorem chordMoment_properties (χ α : ℝ) :
    chordMoment χ 0 = 0 ∧
    chordMoment χ π = 0 ∧
    chordMoment 0 α = 0 ∧
    chordMoment χ (-α) = -chordMoment χ α ∧
    chordMoment χ α + chordMoment χ (-α) = 0 ∧
    (0 < χ → χ < π → 0 < α → α < π → 0 < chordMoment χ α) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [chordMoment, Real.sin_zero]
  · simp [chordMoment, Real.sin_pi]
  · simp [chordMoment]
  · simp [chordMoment, Real.cos_neg, Real.sin_neg]
  · simp [chordMoment, Real.cos_neg, Real.sin_neg]
  · intro hχ0 _ hα0 hαπ
    unfold chordMoment
    have h1 : 0 < 1 - Real.cos α := by
      have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hαπ.le hα0
      rw [Real.cos_zero] at hlt
      linarith
    have h2 : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαπ
    have h3 : 0 < χ - Real.sin χ * Real.cos χ := by
      have hsin : Real.sin (2 * χ) < 2 * χ := Real.sin_lt (by linarith)
      rw [Real.sin_two_mul] at hsin
      linarith
    positivity

/-! ### Exact intermediate-axis reversal (Dzhanibekov separatrix orbit) -/

/-- Separatrix decay rate `k = B √((I₂ - I₁)(I₃ - I₂) / (I₁ I₃))`. -/
noncomputable def sepRate (I₁ I₂ I₃ B : ℝ) : ℝ :=
  B * Real.sqrt (((I₂ - I₁) * (I₃ - I₂)) / (I₁ * I₃))

/-- Separatrix amplitudes `A` and `C` along the minor and major axes. -/
noncomputable def sepAmp1 (I₁ I₂ I₃ B : ℝ) : ℝ :=
  B * Real.sqrt ((I₂ * (I₃ - I₂)) / (I₁ * (I₃ - I₁)))

noncomputable def sepAmp3 (I₁ I₂ I₃ B : ℝ) : ℝ :=
  B * Real.sqrt ((I₂ * (I₂ - I₁)) / (I₃ * (I₃ - I₁)))

/-- Explicit intermediate-axis reversal orbit `(ω₁, ω₂, ω₃)` on `ℝ`:
`ω₁(t) = A / cosh(kt)`, `ω₂(t) = B tanh(kt)`, `ω₃(t) = C / cosh(kt)`. -/
noncomputable def sepOmega1 (I₁ I₂ I₃ B t : ℝ) : ℝ :=
  sepAmp1 I₁ I₂ I₃ B / Real.cosh (sepRate I₁ I₂ I₃ B * t)

noncomputable def sepOmega2 (I₁ I₂ I₃ B t : ℝ) : ℝ :=
  B * Real.tanh (sepRate I₁ I₂ I₃ B * t)

noncomputable def sepOmega3 (I₁ I₂ I₃ B t : ℝ) : ℝ :=
  sepAmp3 I₁ I₂ I₃ B / Real.cosh (sepRate I₁ I₂ I₃ B * t)

/-- Exact intermediate-axis reversal theorem (Dzhanibekov separatrix):
for principal moments `0 < I₁ < I₂ < I₃` and `B > 0`:
1. `(ω₁, ω₂, ω₃)` solves all three torque-free Euler equations identically for all `t ∈ ℝ`.
2. Kinetic energy `E = (1/2) I₂ B²` and angular momentum squared `L² = I₂² B² = 2 E I₂`
   are exact constants of motion.
3. `ω₂` vanishes iff `t = 0`, is negative for `t < 0` and positive for `t > 0`, and reaches
   half-amplitude `ω₂ = ±B/2` at `t = ±(log 3)/(2 k)`. -/
theorem intermediate_axis_reversal {I₁ I₂ I₃ B : ℝ}
    (hI₁ : 0 < I₁) (h12 : I₁ < I₂) (h23 : I₂ < I₃) (hB : 0 < B) :
    let k := sepRate I₁ I₂ I₃ B
    let ω₁ := sepOmega1 I₁ I₂ I₃ B
    let ω₂ := sepOmega2 I₁ I₂ I₃ B
    let ω₃ := sepOmega3 I₁ I₂ I₃ B
    0 < k ∧
    (∀ t : ℝ,
      HasDerivAt (fun s => I₁ * ω₁ s) ((I₂ - I₃) * ω₂ t * ω₃ t) t ∧
      HasDerivAt (fun s => I₂ * ω₂ s) ((I₃ - I₁) * ω₃ t * ω₁ t) t ∧
      HasDerivAt (fun s => I₃ * ω₃ s) ((I₁ - I₂) * ω₁ t * ω₂ t) t) ∧
    (∀ t : ℝ,
      (1 / 2 : ℝ) * (I₁ * ω₁ t ^ 2 + I₂ * ω₂ t ^ 2 + I₃ * ω₃ t ^ 2) = (1 / 2) * I₂ * B ^ 2 ∧
      I₁ ^ 2 * ω₁ t ^ 2 + I₂ ^ 2 * ω₂ t ^ 2 + I₃ ^ 2 * ω₃ t ^ 2 = I₂ ^ 2 * B ^ 2) ∧
    (∀ t : ℝ, (ω₂ t = 0 ↔ t = 0) ∧ (t < 0 → ω₂ t < 0) ∧ (0 < t → 0 < ω₂ t)) ∧
    ω₂ (Real.log 3 / (2 * k)) = B / 2 ∧
    ω₂ (-(Real.log 3 / (2 * k))) = -(B / 2) := by
  have hI₂ : 0 < I₂ := lt_trans hI₁ h12
  have hI₃ : 0 < I₃ := lt_trans hI₂ h23
  have hd12 : 0 < I₂ - I₁ := sub_pos.mpr h12
  have hd23 : 0 < I₃ - I₂ := sub_pos.mpr h23
  have hd13 : 0 < I₃ - I₁ := sub_pos.mpr (lt_trans h12 h23)
  set k := sepRate I₁ I₂ I₃ B
  set A := sepAmp1 I₁ I₂ I₃ B
  set C := sepAmp3 I₁ I₂ I₃ B
  have hk_pos : 0 < k := mul_pos hB (Real.sqrt_pos.mpr (by positivity))
  have hA_pos : 0 < A := mul_pos hB (Real.sqrt_pos.mpr (by positivity))
  have hC_pos : 0 < C := mul_pos hB (Real.sqrt_pos.mpr (by positivity))
  have hk_sq : k ^ 2 = B ^ 2 * ((I₂ - I₁) * (I₃ - I₂) / (I₁ * I₃)) := by
    simp only [k, sepRate, mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ (I₂ - I₁) * (I₃ - I₂) / (I₁ * I₃))]
  have hA_sq : A ^ 2 = B ^ 2 * (I₂ * (I₃ - I₂) / (I₁ * (I₃ - I₁))) := by
    simp only [A, sepAmp1, mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ I₂ * (I₃ - I₂) / (I₁ * (I₃ - I₁)))]
  have hC_sq : C ^ 2 = B ^ 2 * (I₂ * (I₂ - I₁) / (I₃ * (I₃ - I₁))) := by
    simp only [C, sepAmp3, mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ I₂ * (I₂ - I₁) / (I₃ * (I₃ - I₁)))]
  have hcoef1 : I₁ * k * A = (I₃ - I₂) * B * C := by
    have hsq : (I₁ * k * A) ^ 2 = ((I₃ - I₂) * B * C) ^ 2 := by
      calc (I₁ * k * A) ^ 2 = I₁ ^ 2 * k ^ 2 * A ^ 2 := by ring
        _ = I₁ ^ 2 * (B ^ 2 * ((I₂ - I₁) * (I₃ - I₂) / (I₁ * I₃))) *
              (B ^ 2 * (I₂ * (I₃ - I₂) / (I₁ * (I₃ - I₁)))) := by rw [hk_sq, hA_sq]
        _ = (I₃ - I₂) ^ 2 * B ^ 2 * (B ^ 2 * (I₂ * (I₂ - I₁) / (I₃ * (I₃ - I₁)))) := by
              field_simp [hI₁.ne', hI₃.ne', hd13.ne']
        _ = ((I₃ - I₂) * B * C) ^ 2 := by rw [← hC_sq]; ring
    nlinarith [mul_pos (mul_pos hI₁ hk_pos) hA_pos, mul_pos (mul_pos hd23 hB) hC_pos]
  have hcoef2 : I₂ * k * B = (I₃ - I₁) * C * A := by
    have hsq : (I₂ * k * B) ^ 2 = ((I₃ - I₁) * C * A) ^ 2 := by
      calc (I₂ * k * B) ^ 2 = I₂ ^ 2 * k ^ 2 * B ^ 2 := by ring
        _ = I₂ ^ 2 * (B ^ 2 * ((I₂ - I₁) * (I₃ - I₂) / (I₁ * I₃))) * B ^ 2 := by rw [hk_sq]
        _ = (I₃ - I₁) ^ 2 * (B ^ 2 * (I₂ * (I₂ - I₁) / (I₃ * (I₃ - I₁)))) *
              (B ^ 2 * (I₂ * (I₃ - I₂) / (I₁ * (I₃ - I₁)))) := by
              field_simp [hI₁.ne', hI₃.ne', hd13.ne']
        _ = ((I₃ - I₁) * C * A) ^ 2 := by rw [← hC_sq, ← hA_sq]; ring
    nlinarith [mul_pos (mul_pos hI₂ hk_pos) hB, mul_pos (mul_pos hd13 hC_pos) hA_pos]
  have hcoef3 : I₃ * k * C = (I₂ - I₁) * A * B := by
    have hsq : (I₃ * k * C) ^ 2 = ((I₂ - I₁) * A * B) ^ 2 := by
      calc (I₃ * k * C) ^ 2 = I₃ ^ 2 * k ^ 2 * C ^ 2 := by ring
        _ = I₃ ^ 2 * (B ^ 2 * ((I₂ - I₁) * (I₃ - I₂) / (I₁ * I₃))) *
              (B ^ 2 * (I₂ * (I₂ - I₁) / (I₃ * (I₃ - I₁)))) := by rw [hk_sq, hC_sq]
        _ = (I₂ - I₁) ^ 2 * (B ^ 2 * (I₂ * (I₃ - I₂) / (I₁ * (I₃ - I₁)))) * B ^ 2 := by
              field_simp [hI₁.ne', hI₃.ne', hd13.ne']
        _ = ((I₂ - I₁) * A * B) ^ 2 := by rw [← hA_sq]; ring
    nlinarith [mul_pos (mul_pos hI₃ hk_pos) hC_pos, mul_pos (mul_pos hd12 hA_pos) hB]
  have hsech_tanh : ∀ u : ℝ, (1 / Real.cosh u) ^ 2 + Real.tanh u ^ 2 = 1 := fun u => by
    have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
    have hcs := Real.cosh_sq_sub_sinh_sq u
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hc]
    linarith
  have hderiv_sech : ∀ (t : ℝ),
      HasDerivAt (fun s => (Real.cosh (k * s))⁻¹)
        (-(k * Real.sinh (k * t) / Real.cosh (k * t) ^ 2)) t := fun t => by
    have hlin : HasDerivAt (fun s => k * s) k t := by
      simpa using (hasDerivAt_id t).const_mul k
    have hc : HasDerivAt (fun s => Real.cosh (k * s)) (Real.sinh (k * t) * k) t :=
      (Real.hasDerivAt_cosh (k * t)).comp t hlin
    have hinv := hc.inv (Real.cosh_pos (k * t)).ne'
    convert hinv using 1
    ring
  have hderiv_tanh : ∀ (t : ℝ),
      HasDerivAt (fun s => Real.tanh (k * s)) (k / Real.cosh (k * t) ^ 2) t := fun t => by
    have hlin : HasDerivAt (fun s => k * s) k t := by
      simpa using (hasDerivAt_id t).const_mul k
    have h1 : HasDerivAt Real.tanh (1 / Real.cosh (k * t) ^ 2) (k * t) := by
      have hq := (Real.hasDerivAt_sinh (k * t)).div (Real.hasDerivAt_cosh (k * t))
        (Real.cosh_pos (k * t)).ne'
      have heq : (Real.sinh / Real.cosh : ℝ → ℝ) = Real.tanh := by
        ext x; exact (Real.tanh_eq_sinh_div_cosh x).symm
      rw [heq] at hq
      convert hq using 1
      have hcs := Real.cosh_sq_sub_sinh_sq (k * t)
      have hc := (Real.cosh_pos (k * t)).ne'
      field_simp [hc]; linarith
    have ht := h1.comp t hlin
    have heq2 : (fun s => Real.tanh (k * s)) = Real.tanh ∘ (fun s => k * s) := rfl
    rw [heq2]
    convert ht using 1
    ring
  refine ⟨hk_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have hc : Real.cosh (k * t) ≠ 0 := (Real.cosh_pos (k * t)).ne'
    refine ⟨?_, ?_, ?_⟩
    · have h := (hderiv_sech t).const_mul (I₁ * A)
      have heq : (fun s => I₁ * sepOmega1 I₁ I₂ I₃ B s) =
          (fun s => (I₁ * A) * (Real.cosh (k * s))⁻¹) := by
        ext s; simp only [sepOmega1, A, k, div_eq_mul_inv, mul_assoc]
      rw [heq]
      convert h using 1
      simp only [sepOmega2, sepOmega3, Real.tanh_eq_sinh_div_cosh]
      change (I₂ - I₃) * (B * (Real.sinh (k * t) / Real.cosh (k * t))) * (C / Real.cosh (k * t)) =
        I₁ * A * -(k * Real.sinh (k * t) / Real.cosh (k * t) ^ 2)
      field_simp [hc]
      linear_combination Real.sinh (k * t) * hcoef1
    · have h := (hderiv_tanh t).const_mul (I₂ * B)
      have heq : (fun s => I₂ * sepOmega2 I₁ I₂ I₃ B s) =
          (fun s => (I₂ * B) * Real.tanh (k * s)) := by
        ext s; simp only [sepOmega2, k, mul_assoc]
      rw [heq]
      convert h using 1
      simp only [sepOmega1, sepOmega3]
      change (I₃ - I₁) * (C / Real.cosh (k * t)) * (A / Real.cosh (k * t)) =
        I₂ * B * (k / Real.cosh (k * t) ^ 2)
      field_simp [hc]
      linear_combination -hcoef2
    · have h := (hderiv_sech t).const_mul (I₃ * C)
      have heq : (fun s => I₃ * sepOmega3 I₁ I₂ I₃ B s) =
          (fun s => (I₃ * C) * (Real.cosh (k * s))⁻¹) := by
        ext s; simp only [sepOmega3, C, k, div_eq_mul_inv, mul_assoc]
      rw [heq]
      convert h using 1
      simp only [sepOmega1, sepOmega2, Real.tanh_eq_sinh_div_cosh]
      change (I₁ - I₂) * (A / Real.cosh (k * t)) * (B * (Real.sinh (k * t) / Real.cosh (k * t))) =
        I₃ * C * -(k * Real.sinh (k * t) / Real.cosh (k * t) ^ 2)
      field_simp [hc]
      linear_combination Real.sinh (k * t) * hcoef3
  · intro t
    have hE1 : I₁ * A ^ 2 + I₃ * C ^ 2 = I₂ * B ^ 2 := by
      rw [hA_sq, hC_sq]
      field_simp [hI₁.ne', hI₃.ne', hd13.ne']
      ring
    have hL1 : I₁ ^ 2 * A ^ 2 + I₃ ^ 2 * C ^ 2 = I₂ ^ 2 * B ^ 2 := by
      rw [hA_sq, hC_sq]
      field_simp [hI₁.ne', hI₃.ne', hd13.ne']
      ring
    have hst := hsech_tanh (k * t)
    constructor
    · simp only [sepOmega1, sepOmega2, sepOmega3]
      change (1 / 2 : ℝ) * (I₁ * (A / Real.cosh (k * t)) ^ 2 + I₂ * (B * Real.tanh (k * t)) ^ 2 +
          I₃ * (C / Real.cosh (k * t)) ^ 2) = (1 / 2) * I₂ * B ^ 2
      linear_combination (1 / 2) * (1 / Real.cosh (k * t)) ^ 2 * hE1 +
        (1 / 2) * I₂ * B ^ 2 * hst
    · simp only [sepOmega1, sepOmega2, sepOmega3]
      change I₁ ^ 2 * (A / Real.cosh (k * t)) ^ 2 + I₂ ^ 2 * (B * Real.tanh (k * t)) ^ 2 +
          I₃ ^ 2 * (C / Real.cosh (k * t)) ^ 2 = I₂ ^ 2 * B ^ 2
      linear_combination (1 / Real.cosh (k * t)) ^ 2 * hL1 + I₂ ^ 2 * B ^ 2 * hst
  · intro t
    simp only [sepOmega2, Real.tanh_eq_sinh_div_cosh]
    change (B * (Real.sinh (k * t) / Real.cosh (k * t)) = 0 ↔ t = 0) ∧
      (t < 0 → B * (Real.sinh (k * t) / Real.cosh (k * t)) < 0) ∧
      (0 < t → 0 < B * (Real.sinh (k * t) / Real.cosh (k * t)))
    have hc : 0 < Real.cosh (k * t) := Real.cosh_pos _
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro h
        have hs : Real.sinh (k * t) = 0 := by
          have h1 : Real.sinh (k * t) / Real.cosh (k * t) = 0 :=
            (mul_eq_zero.mp h).resolve_left hB.ne'
          exact (div_eq_zero_iff.mp h1).resolve_right hc.ne'
        have hkt : k * t = 0 := Real.sinh_eq_zero.mp hs
        exact (mul_eq_zero.mp hkt).resolve_left hk_pos.ne'
      · intro ht; subst ht; simp
    · intro ht
      have hs : Real.sinh (k * t) < 0 := Real.sinh_neg_iff.mpr (mul_neg_of_pos_of_neg hk_pos ht)
      exact mul_neg_of_pos_of_neg hB (div_neg_of_neg_of_pos hs hc)
    · intro ht
      have hs : 0 < Real.sinh (k * t) := Real.sinh_pos_iff.mpr (mul_pos hk_pos ht)
      exact mul_pos hB (div_pos hs hc)
  · have harg : k * (Real.log 3 / (2 * k)) = Real.log 3 / 2 := by
      field_simp [hk_pos.ne']
    have hexp : Real.exp (Real.log 3 / 2) ^ 2 = 3 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (Real.log 3 / 2) = Real.log 3 by push_cast; ring,
        Real.exp_log (by norm_num)]
    have htanh : Real.tanh (Real.log 3 / 2) = 1 / 2 := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have he : 0 < Real.exp (Real.log 3 / 2) := Real.exp_pos _
      rw [Real.exp_neg]
      field_simp [he.ne']
      nlinarith [hexp]
    simp only [sepOmega2]
    change B * Real.tanh (k * (Real.log 3 / (2 * k))) = B / 2
    rw [harg, htanh]
    ring
  · have harg : k * (-(Real.log 3 / (2 * k))) = -(Real.log 3 / 2) := by
      field_simp [hk_pos.ne']
    have hexp : Real.exp (Real.log 3 / 2) ^ 2 = 3 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (Real.log 3 / 2) = Real.log 3 by push_cast; ring,
        Real.exp_log (by norm_num)]
    have htanh : Real.tanh (Real.log 3 / 2) = 1 / 2 := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have he : 0 < Real.exp (Real.log 3 / 2) := Real.exp_pos _
      rw [Real.exp_neg]
      field_simp [he.ne']
      nlinarith [hexp]
    simp only [sepOmega2]
    change B * Real.tanh (k * (-(Real.log 3 / (2 * k)))) = -(B / 2)
    rw [harg, Real.tanh_neg, htanh]
    ring

end DoubleSpacetimeTheory
