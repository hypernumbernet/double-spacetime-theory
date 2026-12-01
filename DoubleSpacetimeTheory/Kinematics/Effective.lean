import DoubleSpacetimeTheory.Kinematics.Sandwich

/-!
# The effective Lorentz factor

After the inverse dual map aligns the two rotors, the scalar part `s` and the
bivector coefficient `b` satisfy `s² + b² = cosh α - sinh α sin θ` and
`s² - b² = cos θ`. The time component is at least `e^{-|α|}` and is zero
nowhere. A nonzero boost meets that bound only where the image is null.
-/

set_option linter.unusedSimpArgs false

open Real

namespace DoubleSpacetimeTheory

noncomputable def scalarPart (α θ : ℝ) : ℝ :=
  cosh (α / 2) * cos (θ / 2) - sinh (α / 2) * sin (θ / 2)

noncomputable def bivectorCoeff (α θ : ℝ) : ℝ :=
  -cosh (α / 2) * sin (θ / 2) + sinh (α / 2) * cos (θ / 2)

/-- `coth`, written as the ratio the sign condition uses. -/
noncomputable def coth (x : ℝ) : ℝ := cosh x / sinh x

lemma conjugate_norm (α θ : ℝ) :
    scalarPart α θ ^ 2 - bivectorCoeff α θ ^ 2 = cos θ := by
  simp only [scalarPart, bivectorCoeff]
  set ch : ℝ := cosh (α / 2)
  set sh : ℝ := sinh (α / 2)
  set c : ℝ := cos (θ / 2)
  set s : ℝ := sin (θ / 2)
  have hch : ch ^ 2 - sh ^ 2 = 1 := by
    simpa [ch, sh, pow_two] using cosh_sq_sub_sinh_sq (α / 2)
  have hc : c ^ 2 - s ^ 2 = cos θ := by
    have h := cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    simpa [c, s, pow_two] using h.symm
  have hprod : (ch * c - sh * s) ^ 2 - (-ch * s + sh * c) ^ 2 =
      (ch ^ 2 - sh ^ 2) * (c ^ 2 - s ^ 2) := by
    ring
  rw [hprod, hch, hc, one_mul]

lemma time_component (α θ : ℝ) :
    scalarPart α θ ^ 2 + bivectorCoeff α θ ^ 2 = cosh α - sinh α * sin θ := by
  simp only [scalarPart, bivectorCoeff]
  set ch : ℝ := cosh (α / 2)
  set sh : ℝ := sinh (α / 2)
  set c : ℝ := cos (θ / 2)
  set s : ℝ := sin (θ / 2)
  have hhalf : α / 2 + α / 2 = α := by ring
  have hch : ch ^ 2 + sh ^ 2 = cosh α := by
    have h := cosh_add (α / 2) (α / 2)
    rw [hhalf] at h
    simpa [ch, sh, pow_two] using h.symm
  have hsh : 2 * ch * sh = sinh α := by
    have h := sinh_add (α / 2) (α / 2)
    rw [hhalf] at h
    have hcomm : sh * ch + ch * sh = 2 * ch * sh := by ring
    simpa [ch, sh, hcomm] using h.symm
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have h := sin_sq_add_cos_sq (θ / 2)
    simpa [c, s, pow_two, add_comm] using h
  have hs : 2 * c * s = sin θ := by
    have h := sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    have : 2 * c * s = 2 * s * c := by ring
    rw [this]
    simpa [c, s] using h.symm
  have hprod : (ch * c - sh * s) ^ 2 + (-ch * s + sh * c) ^ 2 =
      (ch ^ 2 + sh ^ 2) * (c ^ 2 + s ^ 2) - (2 * ch * sh) * (2 * c * s) := by
    ring
  rw [hprod, hcs, mul_one, hch, hsh, hs]

lemma image_square_factor (s b : ℝ) :
    (s ^ 2 + b ^ 2) ^ 2 - (2 * s * b) ^ 2 = (s ^ 2 - b ^ 2) ^ 2 := by
  ring

lemma hyp_bound (α : ℝ) : cosh α - |sinh α| = exp (-|α|) := by
  rcases le_total α 0 with hα | hα
  · have hsh : sinh α ≤ 0 := by
      rw [sinh_eq]
      refine div_nonpos_of_nonpos_of_nonneg ?_ zero_le_two
      exact sub_nonpos.mpr (exp_le_exp.mpr (by linarith : α ≤ -α))
    rw [abs_of_nonpos hα, abs_of_nonpos hsh, sub_neg_eq_add, cosh_add_sinh, neg_neg]
  · have hsh : 0 ≤ sinh α := by
      rw [sinh_eq]
      refine div_nonneg ?_ zero_le_two
      exact sub_nonneg.mpr (exp_le_exp.mpr (by linarith : -α ≤ α))
    rw [abs_of_nonneg hα, abs_of_nonneg hsh]
    simpa [sub_eq_add_neg] using cosh_sub_sinh α

lemma time_component_lower_bound (α θ : ℝ) :
    exp (-|α|) ≤ scalarPart α θ ^ 2 + bivectorCoeff α θ ^ 2 := by
  rw [time_component]
  have hmul : sinh α * sin θ ≤ |sinh α| := by
    have habs : |sinh α * sin θ| ≤ |sinh α| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one θ)
    exact le_trans (le_abs_self _) habs
  linarith [hyp_bound α]

lemma time_component_pos (α θ : ℝ) :
    0 < scalarPart α θ ^ 2 + bivectorCoeff α θ ^ 2 :=
  lt_of_lt_of_le (exp_pos _) (time_component_lower_bound α θ)

/-- At `θ = 0` the time component is the special-relativistic factor and the
conjugate norm is `1`. The identification with `dt/dτ` is this case alone. -/
lemma unexcited (α : ℝ) :
    scalarPart α 0 ^ 2 + bivectorCoeff α 0 ^ 2 = cosh α ∧
      scalarPart α 0 ^ 2 - bivectorCoeff α 0 ^ 2 = 1 := by
  constructor
  · simpa using time_component α 0
  · simpa using conjugate_norm α 0

lemma no_boost (θ : ℝ) :
    scalarPart 0 θ ^ 2 + bivectorCoeff 0 θ ^ 2 = 1 := by
  simpa using time_component 0 θ

/-- On the locus `sb = 0` the two readings share one absolute value. -/
lemma readings_agree (α θ : ℝ) (h : scalarPart α θ * bivectorCoeff α θ = 0) :
    scalarPart α θ ^ 2 + bivectorCoeff α θ ^ 2 = |cos θ| := by
  have hsq : (scalarPart α θ ^ 2 + bivectorCoeff α θ ^ 2) ^ 2 =
      (scalarPart α θ ^ 2 - bivectorCoeff α θ ^ 2) ^ 2 := by
    have : (2 * scalarPart α θ * bivectorCoeff α θ) ^ 2 = 0 := by
      rw [show 2 * scalarPart α θ * bivectorCoeff α θ = 2 * (scalarPart α θ * bivectorCoeff α θ) by
        ring, h, mul_zero, zero_pow two_ne_zero]
    linarith [image_square_factor (scalarPart α θ) (bivectorCoeff α θ)]
  rw [conjugate_norm] at hsq
  have hpos := time_component_pos α θ
  have hsq' : (scalarPart α θ ^ 2 + bivectorCoeff α θ ^ 2) ^ 2 = |cos θ| ^ 2 := by
    simpa [sq_abs] using hsq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with heq | heq
  · exact heq
  · rw [heq] at hpos
    exact absurd hpos (not_lt_of_ge (neg_nonpos.mpr (abs_nonneg _)))

lemma versor_on_time (p q : ℝ) :
    (p • (1 : Bi) + q • biI) * e0 * (p • (1 : Bi) + (-q) • biI) =
      (p * p + q * q) • e0 + (2 * p * q) • e1 := by
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, mul_one,
    one_mul, mul_neg, biI_mul_e0, e0_mul_biI, e1_mul_biI, neg_smul, smul_neg, neg_neg, neg_add]
  have htime : (p * p) • e0 + (q * q) • e0 = (p * p + q * q) • e0 := by
    rw [← add_smul]
  have hspace : (p * q) • e1 + (q * p) • e1 = (2 * p * q) • e1 := by
    rw [mul_comm q p, ← two_smul ℝ, smul_smul]
    simp [mul_assoc]
  have hperm : (p * p) • e0 + (p * q) • e1 + ((q * p) • e1 + (q * q) • e0) =
      ((p * p) • e0 + (q * q) • e0) + ((p * q) • e1 + (q * p) • e1) := by
    abel
  rw [hperm, htime, hspace]

lemma versor_on_scaled (p q t : ℝ) :
    (p • (1 : Bi) + q • biI) * (t • e0) * (p • (1 : Bi) + (-q) • biI) =
      (t * (p * p + q * q)) • e0 + (t * (2 * p * q)) • e1 := by
  have hlin : (p • (1 : Bi) + q • biI) * (t • e0) * (p • (1 : Bi) + (-q) • biI) =
      t • ((p • (1 : Bi) + q • biI) * e0 * (p • (1 : Bi) + (-q) • biI)) := by
    simp only [mul_smul_comm, smul_mul_assoc]
  rw [hlin, versor_on_time, smul_add, smul_smul, smul_smul]

/-- The coaxial sandwich of a pure time vector has Minkowski square `-(t cos θ)²`. -/
lemma pure_time_image_square (α θ t : ℝ) :
    ((scalarPart α θ • (1 : Bi) + bivectorCoeff α θ • biI) * (t • e0) *
        (scalarPart α θ • (1 : Bi) + (-bivectorCoeff α θ) • biI)) *
      ((scalarPart α θ • (1 : Bi) + bivectorCoeff α θ • biI) * (t • e0) *
        (scalarPart α θ • (1 : Bi) + (-bivectorCoeff α θ) • biI)) =
      (-((t * cos θ) * (t * cos θ))) • (1 : Bi) := by
  set s : ℝ := scalarPart α θ
  set b : ℝ := bivectorCoeff α θ
  set A : ℝ := t * (s * s + b * b)
  set B : ℝ := t * (2 * s * b)
  have himg : (s • (1 : Bi) + b • biI) * (t • e0) * (s • (1 : Bi) + (-b) • biI) =
      A • e0 + B • e1 + (0 : ℝ) • e2 + (0 : ℝ) • e3 := by
    rw [versor_on_scaled]
    simp [A, B, add_assoc]
  have hsq := usual_square A B 0 0
  rw [himg]
  rw [hsq]
  have hfactor : -(A * A) + B * B + 0 * 0 + 0 * 0 = -((t * cos θ) * (t * cos θ)) := by
    have hdiff : (s ^ 2 + b ^ 2) ^ 2 - (2 * s * b) ^ 2 = cos θ ^ 2 := by
      rw [image_square_factor, conjugate_norm]
    have hA : A = t * (s ^ 2 + b ^ 2) := by simp [A, pow_two]
    have hB : B = t * (2 * s * b) := by rfl
    rw [hA, hB]
    have hmul : (s ^ 2 + b ^ 2) * (s ^ 2 + b ^ 2) - (2 * s * b) * (2 * s * b) =
        cos θ * cos θ := by
      simpa [pow_two] using hdiff
    linear_combination -(t * t) * hmul
  simpa [mul_zero, add_zero] using congrArg (fun r : ℝ => r • (1 : Bi)) hfactor

lemma sinh_eq_zero_iff (α : ℝ) : sinh α = 0 ↔ α = 0 := by
  constructor
  · intro h
    rw [sinh_eq] at h
    have : exp α = exp (-α) :=
      sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right two_ne_zero)
    exact eq_of_sub_eq_zero (by linarith [exp_injective this])
  · rintro rfl
    simp [sinh_zero]

/-- A nonzero boost meets the lower bound only where `sin θ` has the sign of `α`
and the image is null. -/
lemma bound_forces_null {α θ : ℝ} (hα : α ≠ 0)
    (h : scalarPart α θ ^ 2 + bivectorCoeff α θ ^ 2 = exp (-|α|)) :
    sin θ = α / |α| ∧ cos θ = 0 := by
  rw [time_component] at h
  have heq : sinh α * sin θ = |sinh α| := by linarith [hyp_bound α]
  have hsh : sinh α ≠ 0 := fun hz => hα ((sinh_eq_zero_iff α).mp hz)
  have hsin : sin θ = |sinh α| / sinh α :=
    (eq_div_iff hsh).mpr (by simpa [mul_comm] using heq)
  have hsign : |sinh α| / sinh α = α / |α| := by
    rcases lt_trichotomy α 0 with hneg | hzero | hpos
    · have hsinh : sinh α < 0 := by
        rw [sinh_eq]
        refine div_neg_of_neg_of_pos ?_ zero_lt_two
        exact sub_neg.mpr (exp_lt_exp.mpr (by linarith : α < -α))
      rw [abs_of_neg hsinh, abs_of_neg hneg]
      field_simp [hsh]
    · exact absurd hzero hα
    · have hsinh : 0 < sinh α := by
        rw [sinh_eq]
        refine div_pos ?_ zero_lt_two
        exact sub_pos.mpr (exp_lt_exp.mpr (by linarith : -α < α))
      rw [abs_of_pos hsinh, abs_of_pos hpos]
      field_simp [hsh]
  have hsin' : sin θ ^ 2 = 1 := by
    rw [hsin, hsign]
    rcases lt_trichotomy α 0 with hneg | hzero | hpos
    · have : α / |α| = -1 := by rw [abs_of_neg hneg]; field_simp
      rw [this]
      norm_num
    · exact absurd hzero hα
    · have : α / |α| = 1 := by rw [abs_of_pos hpos]; field_simp
      rw [this]
      norm_num
  have hcos : cos θ = 0 := by
    have := sin_sq_add_cos_sq θ
    exact sq_eq_zero_iff.mp (by linarith)
  exact ⟨hsin.trans hsign, hcos⟩

lemma interference_negative {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ / 2) (hθ' : θ / 2 < π / 2) :
    scalarPart α θ < 0 ↔ coth (α / 2) < tan (θ / 2) := by
  have hsh : 0 < sinh (α / 2) := by
    rw [sinh_eq]
    refine div_pos ?_ zero_lt_two
    exact sub_pos.mpr (exp_lt_exp.mpr (by linarith : -(α / 2) < α / 2))
  have hc : 0 < cos (θ / 2) :=
    cos_pos_of_mem_Ioo (Set.mem_Ioo.mpr ⟨by linarith, hθ'⟩)
  have hs : 0 < sin (θ / 2) :=
    sin_pos_of_pos_of_lt_pi hθ (by linarith : θ / 2 < π)
  unfold scalarPart coth
  rw [sub_neg]
  constructor <;> intro h
  · have h1 : cosh (α / 2) / sinh (α / 2) < sin (θ / 2) / cos (θ / 2) := by
      rw [div_lt_div_iff₀ hsh hc]
      linarith
    simpa [tan_eq_sin_div_cos] using h1
  · have h1 : cosh (α / 2) / sinh (α / 2) < sin (θ / 2) / cos (θ / 2) := by
      simpa [tan_eq_sin_div_cos] using h
    rw [div_lt_div_iff₀ hsh hc] at h1
    linarith

end DoubleSpacetimeTheory
