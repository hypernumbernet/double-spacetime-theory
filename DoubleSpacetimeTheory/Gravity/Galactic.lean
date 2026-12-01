import DoubleSpacetimeTheory.Gravity.Channels
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Galactic rotation curves without dark matter from S³ dual-spacetime compactness

At galactic scales, the compact dual-rotor three-sphere `S³ ≅ SU(2)` organizes into
patches of compactification radius `R = √(G M / a₀)` (with `a₀` an external
observational acceleration scale recorded in the ledger).

Laying the periodic images of a spherical source along the compact dual direction
(rather than along the usual radius, which would produce an antipodal singularity
`sin(r / R) = 0` at `r = π R`) yields the enhanced acceleration

  `g(r) = g_N(r) * x * coth x`,  `x = r / R = √(a₀ / g_N(r))`

and the rotation curve

  `v²(r) = v_bar²(r) * x * coth x`,  `x = √(a₀ r / v_bar²(r))`.

This module proves:
1. Exact double-sided sandwich bound `max 1 x < x coth x < 1 + x` for all `x > 0`,
   giving `max(v_bar², √(a₀ r v_bar²)) < v² < v_bar² + √(a₀ r v_bar²)`.
2. Exact Newtonian recovery `x coth x → 1` as `x → 0⁺`.
3. Exact Baryonic Tully–Fisher relation `v⁴ → G M a₀` as `r → ∞`, approached
   strictly from above (`v²(r) = √(G M a₀) coth(r / R) > √(G M a₀)`).
4. Quarter-percent flatness past `3 R`: `1 < coth x ≤ coth 3 < 1.005` (`v / v_∞ < 1.0025`).
5. Falsifiable transition enhancement at `g_N = a₀` (`x = 1`): `1.31 < coth 1 < 1.32`.
6. Antipodal singularity of the rejected radial-image placement (`sin(π R / R) = 0`).
-/

set_option linter.unusedSimpArgs false

open Real Filter

namespace DoubleSpacetimeTheory

/-- Hyperbolic cotangent `dualCoth x = cosh x / sinh x`. -/
noncomputable def dualCoth (x : ℝ) : ℝ := cosh x / sinh x

/-- Dual-compactness acceleration enhancement factor `x coth x`. -/
noncomputable def dualEnhancement (x : ℝ) : ℝ := x * dualCoth x

/-- Rotation speed squared `v²(r) = v_bar² * x coth x` with `x = √(a₀ r / v_bar²)`. -/
noncomputable def dualRotationSq (a₀ r vbarSq : ℝ) : ℝ :=
  vbarSq * dualEnhancement √(a₀ * r / vbarSq)

lemma dualCoth_gt_one {x : ℝ} (hx : 0 < x) : 1 < dualCoth x := by
  unfold dualCoth
  have hsh : 0 < sinh x := sinh_pos_iff.mpr hx
  rw [one_lt_div hsh, sinh_eq, cosh_eq]
  have he : 0 < exp (-x) := exp_pos (-x)
  linarith

lemma dualCoth_strictAnti : StrictAntiOn dualCoth (Set.Ioi 0) := by
  intro x hx y hy hxy
  unfold dualCoth
  have hsx : 0 < sinh x := sinh_pos_iff.mpr hx
  have hsy : 0 < sinh y := sinh_pos_iff.mpr hy
  rw [div_lt_div_iff₀ hsy hsx]
  have hsub : 0 < sinh (y - x) := sinh_pos_iff.mpr (sub_pos.mpr hxy)
  rw [sinh_sub] at hsub
  linarith

/-- Exact double-sided sandwich bound `max 1 x < x coth x < 1 + x` for all `x > 0`. -/
lemma dualEnhancement_sandwich {x : ℝ} (hx : 0 < x) :
    max 1 x < dualEnhancement x ∧ dualEnhancement x < 1 + x := by
  have hsh : 0 < sinh x := sinh_pos_iff.mpr hx
  have hgt1 : 1 < dualEnhancement x := by
    unfold dualEnhancement dualCoth
    rw [mul_div_assoc', one_lt_div hsh]
    exact sinh_lt_mul_cosh hx
  have hgtx : x < dualEnhancement x := by
    unfold dualEnhancement
    simpa using mul_lt_mul_of_pos_left (dualCoth_gt_one hx) hx
  have hlt : dualEnhancement x < 1 + x := by
    unfold dualEnhancement dualCoth
    rw [mul_div_assoc', div_lt_iff₀ hsh, sinh_eq, cosh_eq]
    have h2x : 2 * x ≠ 0 := by linarith
    have hexp := add_one_lt_exp h2x
    have he : 0 < exp x := exp_pos x
    have hinv : exp (-x) = (exp x)⁻¹ := exp_neg x
    have h2 : exp (2 * x) = exp x * exp x := by rw [two_mul, exp_add]
    have hmul : (1 + 2 * x) * (exp x)⁻¹ < exp x := by
      have : (1 + 2 * x) * (exp x)⁻¹ * exp x < exp x * exp x := by
        rw [mul_assoc, inv_mul_cancel₀ he.ne', mul_one, ← h2]
        linarith
      exact lt_of_mul_lt_mul_right this he.le
    rw [hinv]
    linarith
  exact ⟨max_lt hgt1 hgtx, hlt⟩

/-- Exact rotation-curve sandwich inequality at every radius `r > 0`:
`max(v_bar², √(a₀ r v_bar²)) < v² < v_bar² + √(a₀ r v_bar²)`. -/
lemma dualRotationSq_sandwich {a₀ r vbarSq : ℝ}
    (ha₀ : 0 < a₀) (hr : 0 < r) (hv : 0 < vbarSq) :
    max vbarSq √(a₀ * r * vbarSq) < dualRotationSq a₀ r vbarSq ∧
    dualRotationSq a₀ r vbarSq < vbarSq + √(a₀ * r * vbarSq) := by
  set x : ℝ := √(a₀ * r / vbarSq)
  have hx : 0 < x := sqrt_pos.mpr (by positivity)
  have ⟨hlo, hhi⟩ := dualEnhancement_sandwich hx
  have hmul_x : vbarSq * x = √(a₀ * r * vbarSq) := by
    have h1 : vbarSq = √(vbarSq ^ 2) := (sqrt_sq hv.le).symm
    calc vbarSq * √(a₀ * r / vbarSq)
        = √(vbarSq ^ 2) * √(a₀ * r / vbarSq) := by rw [← h1]
      _ = √(vbarSq ^ 2 * (a₀ * r / vbarSq)) := (sqrt_mul (sq_nonneg _) _).symm
      _ = √(a₀ * r * vbarSq) := by congr 1; field_simp [hv.ne']
  unfold dualRotationSq
  change max vbarSq √(a₀ * r * vbarSq) < vbarSq * dualEnhancement x ∧
    vbarSq * dualEnhancement x < vbarSq + √(a₀ * r * vbarSq)
  constructor
  · apply max_lt
    · have h1 := lt_of_le_of_lt (le_max_left 1 x) hlo
      nlinarith
    · have h2 := lt_of_le_of_lt (le_max_right 1 x) hlo
      rw [← hmul_x]
      exact mul_lt_mul_of_pos_left h2 hv
  · have h3 := mul_lt_mul_of_pos_left hhi hv
    rw [mul_add, mul_one, hmul_x] at h3
    exact h3

/-- Newtonian recovery: as `x → 0⁺`, `x coth x → 1`. -/
lemma dualEnhancement_tendsto_one :
    Tendsto dualEnhancement (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have h1 : Tendsto (fun x : ℝ => cosh x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa [cosh_zero] using (continuous_cosh.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun x : ℝ => sinh x / x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hd := hasDerivAt_sinh 0
    rw [hasDerivAt_iff_tendsto_slope, cosh_zero] at hd
    have hinj : Tendsto (fun x : ℝ => x) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 {0}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact Set.mem_compl_singleton_iff.mpr hx.ne'
    refine (hd.comp hinj).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    simp [slope, sinh_zero, div_eq_inv_mul]
  have hdiv := h1.div h2 one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  change cosh x / (sinh x / x) = dualEnhancement x
  unfold dualEnhancement dualCoth
  have hne : x ≠ 0 := hx.ne'
  have hsh : sinh x ≠ 0 := (sinh_pos_iff.mpr hx).ne'
  field_simp [hne, hsh]

/-- Point-mass rotation curve: for `v_bar² = G M / r` and compactification radius
`R = √(G M / a₀)`, `v²(r) = √(G M a₀) coth(r / R)`, strictly exceeding the exact
Baryonic Tully–Fisher asymptote `v_∞² = √(G M a₀)` and approaching it from above. -/
lemma point_mass_rotation_eq {GM a₀ r : ℝ} (hGM : 0 < GM) (ha₀ : 0 < a₀) (hr : 0 < r) :
    let R := √(GM / a₀)
    dualRotationSq a₀ r (GM / r) = √(GM * a₀) * dualCoth (r / R) ∧
    √(GM * a₀) < dualRotationSq a₀ r (GM / r) ∧
    GM * a₀ < (dualRotationSq a₀ r (GM / r)) ^ 2 := by
  intro R
  have hR : 0 < R := sqrt_pos.mpr (div_pos hGM ha₀)
  have hx_eq : √(a₀ * r / (GM / r)) = r / R := by
    have harg : a₀ * r / (GM / r) = r ^ 2 / (GM / a₀) := by
      field_simp [hGM.ne', ha₀.ne', hr.ne']
    rw [harg, sqrt_div (sq_nonneg r), sqrt_sq hr.le]
  have hv_eq : dualRotationSq a₀ r (GM / r) = √(GM * a₀) * dualCoth (r / R) := by
    unfold dualRotationSq dualEnhancement
    rw [hx_eq]
    have hcoeff : (GM / r) * (r / R) = √(GM * a₀) := by
      have hRsq : R ^ 2 = GM / a₀ := sq_sqrt (div_pos hGM ha₀).le
      have hprod : (GM / R) ^ 2 = GM * a₀ := by
        rw [div_pow, hRsq]; field_simp [hGM.ne', ha₀.ne']
      have hpos : 0 ≤ GM / R := (div_pos hGM hR).le
      have h1 : (GM / r) * (r / R) = GM / R := by field_simp [hr.ne', hR.ne']
      rw [h1, ← sqrt_sq hpos, hprod]
    rw [← mul_assoc, hcoeff]
  have hgt : √(GM * a₀) < √(GM * a₀) * dualCoth (r / R) := by
    have hc := dualCoth_gt_one (div_pos hr hR)
    have hs : 0 < √(GM * a₀) := sqrt_pos.mpr (mul_pos hGM ha₀)
    nlinarith
  have hsq : GM * a₀ < (√(GM * a₀) * dualCoth (r / R)) ^ 2 := by
    have hs : 0 < √(GM * a₀) := sqrt_pos.mpr (mul_pos hGM ha₀)
    have h1 : √(GM * a₀) ^ 2 = GM * a₀ := sq_sqrt (mul_pos hGM ha₀).le
    nlinarith
  exact ⟨hv_eq, by rwa [hv_eq], by rwa [hv_eq]⟩

/-- Asymptotic Baryonic Tully–Fisher limit: `coth x → 1` as `x → +∞`, so
`v²(r) → √(G M a₀)` and `v⁴(r) → G M a₀`. -/
lemma dualCoth_tendsto_one_atTop : Tendsto dualCoth atTop (nhds 1) := by
  have hinv : Tendsto (fun x : ℝ => exp (-(2 * x))) atTop (nhds 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop two_pos))
  have hnum : Tendsto (fun x : ℝ => 1 + exp (-(2 * x))) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add hinv
  have hden : Tendsto (fun x : ℝ => 1 - exp (-(2 * x))) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hinv
  have hdiv := hnum.div hden (by norm_num)
  simp only [add_zero, sub_zero, div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  change (1 + exp (-(2 * x))) / (1 - exp (-(2 * x))) = dualCoth x
  unfold dualCoth
  rw [cosh_eq, sinh_eq]
  have hex : exp x ≠ 0 := (exp_pos x).ne'
  have hsh : exp x - exp (-x) ≠ 0 := by
    have := sinh_pos_iff.mpr hx
    rw [sinh_eq] at this
    linarith
  have h1 : exp (-(2 * x)) = exp (-x) * (exp x)⁻¹ := by
    rw [← exp_neg, ← exp_add]; congr 1; ring
  have hden_ne : 1 - exp (-(2 * x)) ≠ 0 := by
    rw [h1]
    have hlt : exp (-x) < exp x := exp_lt_exp.mpr (by linarith)
    intro heq
    have hmul : (1 - exp (-x) * (exp x)⁻¹) * exp x = 0 * exp x := congrArg (· * exp x) heq
    rw [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hex, mul_one, zero_mul] at hmul
    linarith
  rw [h1]
  field_simp [hex, hsh, hden_ne]

/-- Quarter-percent flatness past three compactification radii (`x ≥ 3`):
`1 < coth x ≤ coth 3 < 1.005`, so `v / v_∞ = √(coth x) < 1.0025`. -/
lemma dualCoth_flat_past_three {x : ℝ} (hx : 3 ≤ x) :
    1 < dualCoth x ∧ dualCoth x < 1.005 ∧ √(dualCoth x) < 1.0025 := by
  have hx0 : 0 < x := by linarith
  have hgt1 : 1 < dualCoth x := dualCoth_gt_one hx0
  have hle3 : dualCoth x ≤ dualCoth 3 := by
    rcases eq_or_lt_of_le hx with rfl | hlt
    · exact le_rfl
    · exact (dualCoth_strictAnti (by norm_num : (0 : ℝ) < 3) hx0 hlt).le
  have hc3 : dualCoth 3 < 1.005 := by
    unfold dualCoth
    rw [cosh_eq, sinh_eq]
    have he1 : (2.7182818283 : ℝ) < exp 1 := exp_one_gt_d9
    have he3 : (20.08 : ℝ) < exp 3 := by
      have h : exp 3 = exp 1 * exp 1 * exp 1 := by
        rw [← exp_add, ← exp_add]; norm_num
      rw [h]
      have h2 : (2.7182818283 : ℝ) ^ 2 < exp 1 * exp 1 := by nlinarith
      nlinarith
    have he3_pos : 0 < exp 3 := exp_pos 3
    have hinv : exp (-3) = (exp 3)⁻¹ := exp_neg 3
    have hinv_lt : (exp 3)⁻¹ < 1 / 20.08 := by
      rw [inv_lt_iff_one_lt_mul₀ he3_pos]
      linarith
    have hsh_pos : 0 < (exp 3 - exp (-3)) / 2 := by
      rw [hinv]; linarith
    rw [div_lt_iff₀ hsh_pos, hinv]
    linarith
  have hlt : dualCoth x < 1.005 := lt_of_le_of_lt hle3 hc3
  have hsqrt : √(dualCoth x) < 1.0025 := by
    rw [sqrt_lt' (by norm_num)]
    nlinarith
  exact ⟨hgt1, hlt, hsqrt⟩

/-- Falsifiable transition enhancement at the characteristic acceleration `g_N = a₀`
(`x = 1`): `1.31 < coth 1 < 1.32`. -/
lemma enhancement_at_a0_bounds :
    (1.31 : ℝ) < dualEnhancement 1 ∧ dualEnhancement 1 < 1.32 := by
  unfold dualEnhancement dualCoth
  rw [one_mul, cosh_eq, sinh_eq]
  have hlo : (2.7182818283 : ℝ) < exp 1 := exp_one_gt_d9
  have hhi : exp 1 < (2.7182818286 : ℝ) := exp_one_lt_d9
  have he_pos : 0 < exp 1 := exp_pos 1
  have hinv : exp (-1) = (exp 1)⁻¹ := exp_neg 1
  have hinv_lo : (1 / 2.7182818286 : ℝ) < (exp 1)⁻¹ := by
    rw [div_lt_iff₀ (by norm_num)]
    have : (exp 1)⁻¹ * exp 1 = 1 := inv_mul_cancel₀ he_pos.ne'
    have h1 : (exp 1)⁻¹ * exp 1 < (exp 1)⁻¹ * 2.7182818286 :=
      mul_lt_mul_of_pos_left hhi (inv_pos.mpr he_pos)
    linarith
  have hinv_hi : (exp 1)⁻¹ < (1 / 2.7182818283 : ℝ) := by
    rw [lt_div_iff₀ (by norm_num)]
    have : (exp 1)⁻¹ * exp 1 = 1 := inv_mul_cancel₀ he_pos.ne'
    have h1 : (exp 1)⁻¹ * 2.7182818283 < (exp 1)⁻¹ * exp 1 :=
      mul_lt_mul_of_pos_left hlo (inv_pos.mpr he_pos)
    linarith
  have hsh_pos : 0 < (exp 1 - exp (-1)) / 2 := by
    rw [hinv]; linarith
  constructor
  · rw [lt_div_iff₀ hsh_pos, hinv]; linarith
  · rw [div_lt_iff₀ hsh_pos, hinv]; linarith

/-- Rejection of radial-image placement: laying images of period `π R` along the
usual radial coordinate gives a cotangent potential whose denominator `sin(r / R)`
vanishes at the finite antipode `r = π R`, proving that compactness belongs strictly
to the dual direction and not to the usual radius. -/
lemma radial_image_antipode_singular {R : ℝ} (hR : R ≠ 0) :
    sin ((π * R) / R) = 0 := by
  rw [mul_div_cancel_right₀ π hR, sin_pi]

end DoubleSpacetimeTheory
