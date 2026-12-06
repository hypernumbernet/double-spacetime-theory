import DoubleSpacetimeTheory.ElectronShell.Hydrogen
import DoubleSpacetimeTheory.ElectronShell.MultiBodyAndCovalent
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option linter.unusedSimpArgs false

/-!
# Neutral helium: the restoring diameter and the filled monopole

This module specializes the signed electron-shell channel to one nucleus of
charge `+Z e` and two electrons, and records the facts used by
`papers/atoms/dst-helium.tex`.

1. **Diameter force.** The outward force on each electron of a symmetric
   diameter is `(k e² / R²) (-Z κ(β(R)) + κ(β(2R)) / 4)`. The geometric
   weight `1/4` is exact.
2. **Unique restoring root.** On the outer positive-time well the ratio
   `κ(β(2R)) / κ(β(R))` decreases strictly, from values above every number
   greater than `1` down through the limit `1` at infinity. For every
   `Z > 1/4` there is therefore exactly one radius at which the outward
   force vanishes, the force is outward inside that radius and inward
   outside it, and both the radius and the chord stay in forward time.
   For every `Z ≤ 1/4` the outward force stays positive on the whole
   outer well.
3. **Far field.** `R² F_out(R)` tends to `1/4 - Z`.
4. **One-electron ion.** For every nuclear charge `Z > 0`, a radial
   exponential of decay `a` has no outer-well root when `a ≤ a₀/Z`, and
   exactly one globally restoring root when `a > a₀/Z`. The pure Coulomb
   comparison vanishes at every radius precisely when `a = a₀/Z`.
5. **Formal oscillator.** The identities `ℏ ω = m c² √(K α)` and
   `√(ℏ / (2 m ω)) = ℓ / √(2 √(K α))` are exact consequences of
   `ω² = K k e² / (m ℓ³)`, `k e² = α ℏ c`, and `ℏ = m c ℓ`.
6. **Singlet and triplet.** The antisymmetric spin matrices are exactly the
   scalar multiples of the singlet, and every symmetric spin matrix is a
   combination of the three triplet matrices. The total spin operator
   annihilates the singlet. On a coordinate axis it attains `+2B`, `0`, and
   `-2B` on the triplet, so each adjacent gap equals the one-ray gap `2B`
   and the outer gap is `4B`. The Frobenius product of the singlet with
   every symmetric spin matrix vanishes.
7. **Two-center square.** For `Z = 2` and `ν = 2` a square equilibrium
   forces the modulation to vanish.
8. **CODATA 2018 scales.** With the constants already used for the hydrogen
   account, `ℓ_E` lies strictly between `386.159 fm` and `386.160 fm`,
   `α m_e c²` lies strictly between `3728.93 eV` and `3728.95 eV`, and the
   groove depth `α m_e c² / 4` lies strictly between `932.23 eV` and
   `932.24 eV`. The handbook sum `79.005147 eV` lies strictly below that
   groove depth. The degree-2 truncation `1 + 8α + (152/5) α²` lies
   strictly between `1.059997` and `1.059998`.
9. **He II weak-field shift.** At charge `2` the first-order denominators of
   `1s`, `2s`, and `2p` are `1/2`, `4`, and `12`, and the shifts stand in
   the ratios `24 : 3 : 1`. At the CODATA 2018 constants the `1s` shift lies
   strictly between `6.3542 eV` and `6.3543 eV`. No single `(λ, ε)` cancels
   the fractional shift on any two of those levels.
-/

open Real Filter Topology Matrix

namespace DoubleSpacetimeTheory

/-! ### The angle weight of the release factor -/

/-- `sinh y > y` for `y > 0`. -/
private lemma sinh_gt_id {y : ℝ} (hy : 0 < y) : y < sinh y := by
  have hcont : ContinuousOn (fun t => sinh t - t) (Set.Ici 0) :=
    (continuous_sinh.sub continuous_id).continuousOn
  have hmono : StrictMonoOn (fun t => sinh t - t) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont ?_
    intro t ht
    rw [interior_Ici] at ht
    have hd : HasDerivAt (fun s => sinh s - s) (cosh t - 1) t :=
      (hasDerivAt_sinh t).sub (hasDerivAt_id t)
    rw [hd.deriv]
    exact sub_pos.mpr ((one_lt_cosh).mpr ht.ne')
  have hlt := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hy.le) hy
  simpa [sinh_zero] using hlt

/-- Weight `w(β) = -cot β + 3 tan β + √2 coth(√2 β)`.
On `(0, π/2)` one has `dκ/dβ = -κ w(β)`. -/
noncomputable def kappaAngleWeight (β : ℝ) : ℝ :=
  -(cos β / sin β) + 3 * (sin β / cos β) + √2 * (cosh (√2 * β) / sinh (√2 * β))

/-- Logarithmic radial slope `r (dκ/dr) / κ`, written as a function of the
field angle: `w(β) tanh(β/√2) / √2`. -/
noncomputable def kappaLogSlope (β : ℝ) : ℝ :=
  kappaAngleWeight β * (sinh (β / √2) / cosh (β / √2)) / √2

private lemma releaseFactor_angle_form {β : ℝ} (h0 : 0 < β) (_hhi : β < π / 2) :
    releaseFactor β = √2 * (cos β ^ 3 * sin β) / sinh (√2 * β) := by
  unfold releaseFactor
  have hsh : sinh (√2 * β) ≠ 0 :=
    (sinh_pos_iff.mpr (mul_pos sqrt_two_pos h0)).ne'
  rw [sin_two_mul]
  field_simp [sqrt_two_ne_zero, hsh]
  rw [sqrt_two_sq]
  ac_rfl

private lemma hasDerivAt_log_releaseFactor {β : ℝ} (h0 : 0 < β) (hhi : β < π / 2) :
    HasDerivAt (fun x => log (releaseFactor x)) (-kappaAngleWeight β) β := by
  have hcos : 0 < cos β :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_div_two_pos, h0], hhi⟩
  have hsin : 0 < sin β := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hsh : 0 < sinh (√2 * β) := sinh_pos_iff.mpr (mul_pos sqrt_two_pos h0)
  have hnhds : ∀ᶠ x in nhds β, x ∈ Set.Ioo 0 (π / 2) := Ioo_mem_nhds h0 hhi
  have hform : (fun x => log (releaseFactor x)) =ᶠ[nhds β]
      (fun x => log (√2 * (cos x ^ 3 * sin x) / sinh (√2 * x))) := by
    filter_upwards [hnhds] with x hx
    congr 1
    exact releaseFactor_angle_form hx.1 hx.2
  have hcos_log : HasDerivAt (fun x => log (cos x)) (-sin β / cos β) β :=
    (hasDerivAt_cos β).log hcos.ne'
  have hsin_log : HasDerivAt (fun x => log (sin x)) (cos β / sin β) β :=
    (hasDerivAt_sin β).log hsin.ne'
  have hpow : HasDerivAt (fun x => cos x ^ 3) (3 * cos β ^ 2 * -sin β) β :=
    ((hasDerivAt_cos β).pow 3).congr_deriv (by ring)
  have hcos3 : HasDerivAt (fun x => log (cos x ^ 3))
      ((3 * cos β ^ 2 * -sin β) / cos β ^ 3) β := by
    have hne : cos β ^ 3 ≠ 0 := pow_ne_zero 3 hcos.ne'
    exact hpow.log hne
  have hlin : HasDerivAt (fun x => √2 * x) √2 β :=
    ((hasDerivAt_id β).const_mul √2).congr_deriv (by ring)
  have hsinh : HasDerivAt (fun x => sinh (√2 * x)) (cosh (√2 * β) * √2) β := by
    change HasDerivAt (sinh ∘ fun x => √2 * x) _ β
    exact (hasDerivAt_sinh (√2 * β)).comp β hlin
  have hsh_log : HasDerivAt (fun x => log (sinh (√2 * x)))
      ((cosh (√2 * β) * √2) / sinh (√2 * β)) β :=
    hsinh.log hsh.ne'
  have hconst : HasDerivAt (fun _ : ℝ => log √2) 0 β := hasDerivAt_const β _
  have hnum : HasDerivAt (fun x => log √2 + log (cos x ^ 3) + log (sin x))
      (0 + (3 * cos β ^ 2 * -sin β) / cos β ^ 3 + cos β / sin β) β :=
    (hconst.add hcos3).add hsin_log
  have hquot := hnum.sub hsh_log
  have hrewrite : (fun x => log (√2 * (cos x ^ 3 * sin x) / sinh (√2 * x))) =ᶠ[nhds β]
      ((fun x => log √2 + log (cos x ^ 3) + log (sin x)) -
        fun x => log (sinh (√2 * x))) := by
    filter_upwards [hnhds] with x hx
    have hxcos : 0 < cos x :=
      cos_pos_of_mem_Ioo ⟨by linarith [pi_div_two_pos, hx.1], hx.2⟩
    have hxsin : 0 < sin x :=
      sin_pos_of_pos_of_lt_pi hx.1 (lt_trans hx.2 (half_lt_self pi_pos))
    have hxsh : 0 < sinh (√2 * x) := sinh_pos_iff.mpr (mul_pos sqrt_two_pos hx.1)
    rw [log_div (mul_pos (sqrt_pos.mpr (by norm_num)) (mul_pos (pow_pos hxcos 3) hxsin)).ne'
        hxsh.ne',
      log_mul (sqrt_pos.mpr (by norm_num)).ne' (mul_pos (pow_pos hxcos 3) hxsin).ne',
      log_mul (pow_pos hxcos 3).ne' hxsin.ne', log_pow]
    simp only [Pi.sub_apply]
    rw [← log_pow]
    abel
  have hmid := hquot.congr_of_eventuallyEq hrewrite
  have hgoal := hmid.congr_of_eventuallyEq hform
  convert hgoal using 1
  unfold kappaAngleWeight
  have hcos3eq : (3 * cos β ^ 2 * -sin β) / cos β ^ 3 = -3 * (sin β / cos β) := by
    field_simp [hcos.ne']
  have hsheq : (cosh (√2 * β) * √2) / sinh (√2 * β) =
      √2 * (cosh (√2 * β) / sinh (√2 * β)) := by
    field_simp [hsh.ne']
  rw [hcos3eq, hsheq]
  ring

private lemma hasDerivAt_releaseFactor_weight {β : ℝ} (h0 : 0 < β) (hhi : β < π / 2) :
    HasDerivAt releaseFactor (releaseFactor β * -kappaAngleWeight β) β := by
  have hκ : 0 < releaseFactor β := releaseFactor_pos_outer h0 hhi
  have hlog := hasDerivAt_log_releaseFactor h0 hhi
  have hexp := hlog.exp
  have hpos : ∀ᶠ x in nhds β, 0 < releaseFactor x := by
    have hcont : ContinuousAt releaseFactor β :=
      (hasDerivAt_releaseFactor h0).continuousAt
    exact hcont.eventually (Ioi_mem_nhds hκ)
  have heq : (fun x => exp (log (releaseFactor x))) =ᶠ[nhds β] releaseFactor := by
    filter_upwards [hpos] with x hx
    exact exp_log hx
  have hderiv := hexp.congr_of_eventuallyEq heq.symm
  convert hderiv using 1
  rw [exp_log hκ]

private lemma kappaAngleWeight_pos {β : ℝ} (h0 : 0 < β) (hhi : β < π / 2) :
    0 < kappaAngleWeight β := by
  have hκ : 0 < releaseFactor β := releaseFactor_pos_outer h0 hhi
  have hderiv : deriv releaseFactor β < 0 := deriv_releaseFactor_neg_outer h0 hhi
  rw [(hasDerivAt_releaseFactor_weight h0 hhi).deriv] at hderiv
  nlinarith

private lemma kappaAngleWeight_deriv_pos {β : ℝ} (h0 : 0 < β) (hhi : β < π / 2) :
    HasDerivAt kappaAngleWeight
      (1 / sin β ^ 2 + 3 / cos β ^ 2 - 2 / sinh (√2 * β) ^ 2) β ∧
    0 < 1 / sin β ^ 2 + 3 / cos β ^ 2 - 2 / sinh (√2 * β) ^ 2 := by
  have hcos : 0 < cos β :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_div_two_pos, h0], hhi⟩
  have hsin : 0 < sin β := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hsh : 0 < sinh (√2 * β) := sinh_pos_iff.mpr (mul_pos sqrt_two_pos h0)
  have hcot : HasDerivAt (fun x => -(cos x / sin x)) (1 / sin β ^ 2) β := by
    have hnum : HasDerivAt (fun x => cos x) (-sin β) β := hasDerivAt_cos β
    have hden : HasDerivAt (fun x => sin x) (cos β) β := hasDerivAt_sin β
    have hq := (hnum.div hden hsin.ne').neg
    convert hq using 1
    field_simp [hsin.ne']
    nlinarith [sin_sq_add_cos_sq β]
  have htan : HasDerivAt (fun x => 3 * (sin x / cos x)) (3 / cos β ^ 2) β := by
    have hnum : HasDerivAt (fun x => sin x) (cos β) β := hasDerivAt_sin β
    have hden : HasDerivAt (fun x => cos x) (-sin β) β := hasDerivAt_cos β
    have hq := (hnum.div hden hcos.ne').const_mul 3
    convert hq using 1
    field_simp [hcos.ne']
    nlinarith [sin_sq_add_cos_sq β]
  have hcoth : HasDerivAt (fun x => √2 * (cosh (√2 * x) / sinh (√2 * x)))
      (-(2 / sinh (√2 * β) ^ 2)) β := by
    have hlin : HasDerivAt (fun x => √2 * x) √2 β :=
      ((hasDerivAt_id β).const_mul √2).congr_deriv (by ring)
    have hch : HasDerivAt (fun x => cosh (√2 * x)) (sinh (√2 * β) * √2) β := by
      change HasDerivAt (cosh ∘ fun x => √2 * x) _ β
      exact (hasDerivAt_cosh (√2 * β)).comp β hlin
    have hshd : HasDerivAt (fun x => sinh (√2 * x)) (cosh (√2 * β) * √2) β := by
      change HasDerivAt (sinh ∘ fun x => √2 * x) _ β
      exact (hasDerivAt_sinh (√2 * β)).comp β hlin
    have hq := (hch.div hshd hsh.ne').const_mul √2
    convert hq using 1
    field_simp [hsh.ne']
    nlinarith [sqrt_two_sq, cosh_sq_sub_sinh_sq (√2 * β)]
  have hsum := (hcot.add htan).add hcoth
  refine ⟨hsum.congr_deriv (by ring), ?_⟩
  have hsin_lt : sin β < β := sin_lt h0
  have hsin_sq : sin β ^ 2 < β ^ 2 :=
    pow_lt_pow_left₀ hsin_lt hsin.le (by norm_num)
  have hinv_sin : 1 / β ^ 2 < 1 / sin β ^ 2 := by
    rw [div_lt_div_iff₀ (pow_pos h0 2) (pow_pos hsin 2)]
    simpa using hsin_sq
  have hy : 0 < √2 * β := mul_pos sqrt_two_pos h0
  have hsinh_gt : √2 * β < sinh (√2 * β) := sinh_gt_id hy
  have hsinh_sq : (√2 * β) ^ 2 < sinh (√2 * β) ^ 2 :=
    pow_lt_pow_left₀ hsinh_gt hy.le (by norm_num)
  have htwo : 2 * β ^ 2 < sinh (√2 * β) ^ 2 := by
    have hsq : (√2 * β) ^ 2 = 2 * β ^ 2 := by
      rw [mul_pow, sqrt_two_sq]
    linarith
  have hinv_sh : 2 / sinh (√2 * β) ^ 2 < 1 / β ^ 2 := by
    rw [div_lt_div_iff₀ (pow_pos hsh 2) (pow_pos h0 2)]
    nlinarith
  have hgap : 0 < 1 / sin β ^ 2 - 2 / sinh (√2 * β) ^ 2 := by linarith
  have hsec : 0 < 3 / cos β ^ 2 := by positivity
  linarith

private lemma kappaAngleWeight_strictMono :
    StrictMonoOn kappaAngleWeight (Set.Ioo 0 (π / 2)) := by
  have hcont : ContinuousOn kappaAngleWeight (Set.Ioo 0 (π / 2)) := by
    intro β hβ
    exact (kappaAngleWeight_deriv_pos hβ.1 hβ.2).1.continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (π / 2)) hcont ?_
  intro β hβ
  rw [interior_Ioo] at hβ
  have hd := (kappaAngleWeight_deriv_pos hβ.1 hβ.2).1
  rw [hd.deriv]
  exact (kappaAngleWeight_deriv_pos hβ.1 hβ.2).2

private lemma angleTanh_strictMono :
    StrictMonoOn (fun β : ℝ => sinh (β / √2) / cosh (β / √2)) (Set.Ioo 0 (π / 2)) := by
  have hcont : ContinuousOn (fun β : ℝ => sinh (β / √2) / cosh (β / √2))
      (Set.Ioo 0 (π / 2)) := by
    intro β hβ
    have hlin : HasDerivAt (fun x => x / √2) (1 / √2) β :=
      (hasDerivAt_id β).div_const √2
    have hsh : HasDerivAt (fun x => sinh (x / √2)) (cosh (β / √2) * (1 / √2)) β := by
      change HasDerivAt (sinh ∘ fun x => x / √2) _ β
      exact (hasDerivAt_sinh (β / √2)).comp β hlin
    have hch : HasDerivAt (fun x => cosh (x / √2)) (sinh (β / √2) * (1 / √2)) β := by
      change HasDerivAt (cosh ∘ fun x => x / √2) _ β
      exact (hasDerivAt_cosh (β / √2)).comp β hlin
    exact (hsh.div hch (cosh_pos _).ne').continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (π / 2)) hcont ?_
  intro β hβ
  rw [interior_Ioo] at hβ
  have hlin : HasDerivAt (fun x => x / √2) (1 / √2) β :=
    (hasDerivAt_id β).div_const √2
  have hsh : HasDerivAt (fun x => sinh (x / √2)) (cosh (β / √2) * (1 / √2)) β := by
    change HasDerivAt (sinh ∘ fun x => x / √2) _ β
    exact (hasDerivAt_sinh (β / √2)).comp β hlin
  have hch : HasDerivAt (fun x => cosh (x / √2)) (sinh (β / √2) * (1 / √2)) β := by
    change HasDerivAt (cosh ∘ fun x => x / √2) _ β
    exact (hasDerivAt_cosh (β / √2)).comp β hlin
  have hd := hsh.div hch (cosh_pos _).ne'
  have hd' : HasDerivAt (fun x => sinh (x / √2) / cosh (x / √2))
      ((cosh (β / √2) * (1 / √2) * cosh (β / √2) -
        sinh (β / √2) * (sinh (β / √2) * (1 / √2))) / cosh (β / √2) ^ 2) β := hd
  rw [hd'.deriv]
  have hsq : cosh (β / √2) ^ 2 > 0 := by positivity
  have hden : 0 < 1 / √2 := by positivity
  have hnum : 0 < cosh (β / √2) * (1 / √2) * cosh (β / √2) -
      sinh (β / √2) * (sinh (β / √2) * (1 / √2)) := by
    have hid : cosh (β / √2) ^ 2 - sinh (β / √2) ^ 2 = 1 :=
      cosh_sq_sub_sinh_sq (β / √2)
    have : (cosh (β / √2) ^ 2 - sinh (β / √2) ^ 2) * (1 / √2) > 0 := by
      rw [hid]; positivity
    linarith
  exact div_pos hnum hsq

private lemma mul_strictMonoOn_pos {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : StrictMonoOn f s) (hg : StrictMonoOn g s)
    (hf0 : ∀ x ∈ s, 0 < f x) (hg0 : ∀ x ∈ s, 0 < g x) :
    StrictMonoOn (fun x => f x * g x) s := by
  intro x hx y hy hxy
  have hfx : 0 < f x := hf0 x hx
  have hgy : 0 < g y := hg0 y hy
  have hgx : 0 < g x := hg0 x hx
  have hfy : 0 < f y := hf0 y hy
  have h1 : f x * g x < f y * g x := mul_lt_mul_of_pos_right (hf hx hy hxy) hgx
  have h2 : f y * g x < f y * g y := mul_lt_mul_of_pos_left (hg hx hy hxy) hfy
  exact lt_trans h1 h2

lemma kappaLogSlope_strictMono :
    StrictMonoOn kappaLogSlope (Set.Ioo 0 (π / 2)) := by
  have hw : StrictMonoOn kappaAngleWeight (Set.Ioo 0 (π / 2)) :=
    kappaAngleWeight_strictMono
  have ht : StrictMonoOn (fun β : ℝ => sinh (β / √2) / cosh (β / √2))
      (Set.Ioo 0 (π / 2)) := angleTanh_strictMono
  have hw0 : ∀ β ∈ Set.Ioo 0 (π / 2), 0 < kappaAngleWeight β :=
    fun β hβ => kappaAngleWeight_pos hβ.1 hβ.2
  have ht0 : ∀ β ∈ Set.Ioo 0 (π / 2), 0 < sinh (β / √2) / cosh (β / √2) := by
    intro β hβ
    exact div_pos (sinh_pos_iff.mpr (div_pos hβ.1 sqrt_two_pos)) (cosh_pos _)
  have hprod := mul_strictMonoOn_pos hw ht hw0 ht0
  have hdiv : StrictMonoOn (fun β => kappaAngleWeight β *
      (sinh (β / √2) / cosh (β / √2)) / √2) (Set.Ioo 0 (π / 2)) := by
    intro x hx y hy hxy
    exact div_lt_div_of_pos_right (hprod hx hy hxy) sqrt_two_pos
  intro x hx y hy hxy
  unfold kappaLogSlope
  exact hdiv hx hy hxy

/-! ### Radial slope and the chord-to-radius ratio -/

private lemma radial_log_slope_eq {ℓ r : ℝ} (hℓ : 0 < ℓ) (hr : channelNullRadius ℓ 0 < r) :
    r * deriv (fun t => releaseFactor (channelBeta ℓ t)) r /
      releaseFactor (channelBeta ℓ r) =
    kappaLogSlope (channelBeta ℓ r) := by
  have hr0 : 0 < channelNullRadius ℓ 0 := channelNullRadius_pos hℓ 0
  have hr_pos : 0 < r := lt_trans hr0 hr
  have hβ0 : 0 < channelBeta ℓ r := channelBeta_pos_of_pos hℓ hr_pos
  have hβ1 : channelBeta ℓ r < π / 2 := channelBeta_lt_pi_div_two hℓ hr
  have hκ : 0 < releaseFactor (channelBeta ℓ r) := releaseFactor_pos_outer hβ0 hβ1
  have hweight := hasDerivAt_releaseFactor_weight hβ0 hβ1
  have hchain : HasDerivAt (fun t => releaseFactor (channelBeta ℓ t))
      ((releaseFactor (channelBeta ℓ r) * -kappaAngleWeight (channelBeta ℓ r)) *
        (-(√2 * ℓ) / (r ^ 2 * sinh (√2 * channelBeta ℓ r)))) r :=
    hweight.comp r (hasDerivAt_channelBeta hℓ hr_pos)
  have hd_eq : deriv (fun t => releaseFactor (channelBeta ℓ t)) r =
      (releaseFactor (channelBeta ℓ r) * -kappaAngleWeight (channelBeta ℓ r)) *
        (-(√2 * ℓ) / (r ^ 2 * sinh (√2 * channelBeta ℓ r))) :=
    hchain.deriv
  have hU : ℓ / r = sinh (channelBeta ℓ r / √2) ^ 2 := by
    have hpot : fieldPotential (channelBeta ℓ r) = ℓ / r := by
      unfold channelBeta
      exact fieldPotential_fieldAngle (div_pos hℓ hr_pos).le
    unfold fieldPotential at hpot
    exact hpot.symm
  have hsh : sinh (√2 * channelBeta ℓ r) =
      2 * sinh (channelBeta ℓ r / √2) * cosh (channelBeta ℓ r / √2) := by
    have harg : √2 * channelBeta ℓ r = 2 * (channelBeta ℓ r / √2) := by
      field_simp [sqrt_two_ne_zero]
      rw [sqrt_two_sq]
    rw [harg, sinh_two_mul]
  set θ : ℝ := channelBeta ℓ r / √2
  have hθ : 0 < θ := div_pos hβ0 sqrt_two_pos
  have hch : 0 < cosh θ := cosh_pos _
  have hshθ : 0 < sinh θ := sinh_pos_iff.mpr hθ
  rw [hd_eq]
  unfold kappaLogSlope
  set w : ℝ := kappaAngleWeight (channelBeta ℓ r)
  set sβ : ℝ := sinh (√2 * channelBeta ℓ r)
  have hsβ : 0 < sβ := sinh_pos_iff.mpr (mul_pos sqrt_two_pos hβ0)
  have hden_ne : r ^ 2 * sβ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hr_pos.ne') hsβ.ne'
  have hstep : r * (releaseFactor (channelBeta ℓ r) * -w * (-(√2 * ℓ) / (r ^ 2 * sβ))) /
      releaseFactor (channelBeta ℓ r) =
      w * (√2 * (ℓ / r) / sβ) := by
    field_simp [hκ.ne', hr_pos.ne', hden_ne]
  rw [hstep, hU, hsh]
  rw [show channelBeta ℓ r / √2 = θ from rfl]
  field_simp [hshθ.ne', hch.ne', sqrt_two_ne_zero]
  rw [sqrt_two_sq]

/-- Chord-to-radius modulation ratio `κ(β(2R)) / κ(β(R))`. -/
noncomputable def diameterModulationRatio (ℓ R : ℝ) : ℝ :=
  releaseFactor (channelBeta ℓ (2 * R)) / releaseFactor (channelBeta ℓ R)

lemma diameterModulationRatio_strictAnti {ℓ : ℝ} (hℓ : 0 < ℓ) :
    StrictAntiOn (diameterModulationRatio ℓ) (Set.Ioi (channelNullRadius ℓ 0)) := by
  have hr0 : 0 < channelNullRadius ℓ 0 := channelNullRadius_pos hℓ 0
  have hcont : ContinuousOn (diameterModulationRatio ℓ) (Set.Ioi (channelNullRadius ℓ 0)) := by
    intro R hR
    have hR_pos : 0 < R := lt_trans hr0 hR
    have h2pos : 0 < 2 * R := by positivity
    have h1 := channelKappa_continuousAt hℓ hR_pos
    have h2 := channelKappa_continuousAt hℓ h2pos
    exact ((h2.comp (continuous_const.mul continuous_id).continuousAt).div h1
      (releaseFactor_pos_outer (channelBeta_pos_of_pos hℓ hR_pos)
        (channelBeta_lt_pi_div_two hℓ hR)).ne').continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioi _) hcont ?_
  intro R hR
  rw [interior_Ioi] at hR
  have hltR : channelNullRadius ℓ 0 < R := Set.mem_Ioi.mp hR
  have hR_pos : 0 < R := lt_trans hr0 hltR
  have h2pos : 0 < 2 * R := mul_pos two_pos hR_pos
  have h2R : channelNullRadius ℓ 0 < 2 * R := lt_trans hltR (by linarith [h2pos])
  obtain ⟨hd1, hpos1⟩ := deriv_channelKappa_pos_outer hℓ hR
  obtain ⟨hd2, hpos2⟩ := deriv_channelKappa_pos_outer hℓ h2R
  have hκ1 : 0 < releaseFactor (channelBeta ℓ R) :=
    releaseFactor_pos_outer (channelBeta_pos_of_pos hℓ hR_pos) (channelBeta_lt_pi_div_two hℓ hR)
  have hκ2 : 0 < releaseFactor (channelBeta ℓ (2 * R)) :=
    releaseFactor_pos_outer (channelBeta_pos_of_pos hℓ h2pos)
      (channelBeta_lt_pi_div_two hℓ h2R)
  have hlin : HasDerivAt (fun t : ℝ => 2 * t) 2 R := by
    simpa using (hasDerivAt_id R).const_mul 2
  have hd1' : HasDerivAt (fun t => releaseFactor (channelBeta ℓ t))
      (deriv (fun t => releaseFactor (channelBeta ℓ t)) R) R :=
    hd1.congr_deriv hd1.deriv.symm
  have hd2' : HasDerivAt (fun t => releaseFactor (channelBeta ℓ t))
      (deriv (fun t => releaseFactor (channelBeta ℓ t)) (2 * R)) (2 * R) :=
    hd2.congr_deriv hd2.deriv.symm
  have hcomp : HasDerivAt (fun t => releaseFactor (channelBeta ℓ (2 * t)))
      (deriv (fun t => releaseFactor (channelBeta ℓ t)) (2 * R) * 2) R :=
    hd2'.comp R hlin
  have hquot0 := hcomp.div hd1' hκ1.ne'
  have hfun : diameterModulationRatio ℓ =
      (fun t => releaseFactor (channelBeta ℓ (2 * t))) /
        fun t => releaseFactor (channelBeta ℓ t) := by
    ext t
    unfold diameterModulationRatio
    rfl
  have hquot := hquot0.congr_of_eventuallyEq (EventuallyEq.of_eq hfun)
  rw [hquot.deriv]
  have hβ_anti : channelBeta ℓ (2 * R) < channelBeta ℓ R := by
    have hmono : StrictAntiOn (channelBeta ℓ) (Set.Ioi 0) := by
      have hcontβ : ContinuousOn (channelBeta ℓ) (Set.Ioi 0) :=
        fun t ht => (hasDerivAt_channelBeta hℓ ht).continuousAt.continuousWithinAt
      refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hcontβ ?_
      intro t ht
      rw [interior_Ioi] at ht
      rw [(hasDerivAt_channelBeta hℓ ht).deriv]
      have hsh : 0 < sinh (√2 * channelBeta ℓ t) :=
        sinh_pos_iff.mpr (mul_pos sqrt_two_pos (channelBeta_pos_of_pos hℓ ht))
      exact div_neg_of_neg_of_pos (by linarith [mul_pos sqrt_two_pos hℓ])
        (mul_pos (sq_pos_of_pos ht) hsh)
    exact hmono (Set.mem_Ioi.mpr hR_pos) (Set.mem_Ioi.mpr (by linarith)) (by linarith)
  have hslope : kappaLogSlope (channelBeta ℓ (2 * R)) <
      kappaLogSlope (channelBeta ℓ R) :=
    kappaLogSlope_strictMono
      ⟨channelBeta_pos_of_pos hℓ (by linarith), channelBeta_lt_pi_div_two hℓ h2R⟩
      ⟨channelBeta_pos_of_pos hℓ hR_pos, channelBeta_lt_pi_div_two hℓ hR⟩
      hβ_anti
  have hs : (2 * R) * deriv (fun t => releaseFactor (channelBeta ℓ t)) (2 * R) /
      releaseFactor (channelBeta ℓ (2 * R)) <
      R * deriv (fun t => releaseFactor (channelBeta ℓ t)) R /
        releaseFactor (channelBeta ℓ R) := by
    rwa [← radial_log_slope_eq hℓ h2R, ← radial_log_slope_eq hℓ hR] at hslope
  have hdiv := div_lt_div_of_pos_right hs hR_pos
  have hL : ((2 * R) * deriv (fun t => releaseFactor (channelBeta ℓ t)) (2 * R) /
      releaseFactor (channelBeta ℓ (2 * R))) / R =
      2 * (deriv (fun t => releaseFactor (channelBeta ℓ t)) (2 * R) /
        releaseFactor (channelBeta ℓ (2 * R))) := by
    field_simp [hR_pos.ne', hκ2.ne']
  have hRi : (R * deriv (fun t => releaseFactor (channelBeta ℓ t)) R /
      releaseFactor (channelBeta ℓ R)) / R =
      deriv (fun t => releaseFactor (channelBeta ℓ t)) R /
        releaseFactor (channelBeta ℓ R) := by
    field_simp [hR_pos.ne', hκ1.ne']
  rw [hL, hRi] at hdiv
  have hdiff : 2 * (deriv (fun t => releaseFactor (channelBeta ℓ t)) (2 * R) /
      releaseFactor (channelBeta ℓ (2 * R))) -
      deriv (fun t => releaseFactor (channelBeta ℓ t)) R /
        releaseFactor (channelBeta ℓ R) < 0 := by
    linarith
  have hscaled := mul_neg_of_pos_of_neg (mul_pos hκ1 hκ2) hdiff
  have hnum : deriv (fun t => releaseFactor (channelBeta ℓ t)) (2 * R) * 2 *
      releaseFactor (channelBeta ℓ R) -
      releaseFactor (channelBeta ℓ (2 * R)) *
        deriv (fun t => releaseFactor (channelBeta ℓ t)) R < 0 := by
    have hclear : releaseFactor (channelBeta ℓ R) * releaseFactor (channelBeta ℓ (2 * R)) *
        (2 * (deriv (fun t => releaseFactor (channelBeta ℓ t)) (2 * R) /
          releaseFactor (channelBeta ℓ (2 * R))) -
          deriv (fun t => releaseFactor (channelBeta ℓ t)) R /
            releaseFactor (channelBeta ℓ R)) < 0 := hscaled
    convert hclear using 1
    field_simp [hκ1.ne', hκ2.ne']
  exact div_neg_of_neg_of_pos hnum (pow_pos hκ1 2)

lemma diameterModulationRatio_gt_one {ℓ R : ℝ} (hℓ : 0 < ℓ)
    (hR : channelNullRadius ℓ 0 < R) :
    1 < diameterModulationRatio ℓ R := by
  have hr0 : 0 < channelNullRadius ℓ 0 := channelNullRadius_pos hℓ 0
  have hmono := channelKappa_strictMonoOn hℓ
  have hlt : releaseFactor (channelBeta ℓ R) < releaseFactor (channelBeta ℓ (2 * R)) :=
    hmono (Set.mem_Ici.mpr hR.le) (Set.mem_Ici.mpr (by linarith : channelNullRadius ℓ 0 ≤ 2 * R))
      (by linarith)
  have hκ : 0 < releaseFactor (channelBeta ℓ R) :=
    releaseFactor_pos_outer (channelBeta_pos_of_pos hℓ (lt_trans hr0 hR))
      (channelBeta_lt_pi_div_two hℓ hR)
  unfold diameterModulationRatio
  rw [lt_div_iff₀ hκ]
  linarith

lemma diameterModulationRatio_tendsto_one {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Tendsto (diameterModulationRatio ℓ) atTop (nhds 1) := by
  have hβ : Tendsto (channelBeta ℓ) atTop (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨channelBeta_tendsto_zero ℓ, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact (channelBeta_pos_of_pos hℓ hr).ne'
  have hκ : Tendsto (fun r => releaseFactor (channelBeta ℓ r)) atTop (nhds 1) :=
    releaseFactor_tendsto_one.comp hβ
  have h2 : Tendsto (fun R : ℝ => 2 * R) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hκ2 : Tendsto (fun R => releaseFactor (channelBeta ℓ (2 * R))) atTop (nhds 1) :=
    hκ.comp h2
  have hquot := hκ2.div hκ one_ne_zero
  simp only [div_self one_ne_zero] at hquot
  exact hquot.congr' <| Filter.EventuallyEq.of_eq <| by
    ext R
    rfl

/-! ### The symmetric diameter -/

/-- Outward radial force on each electron of a symmetric diameter, in units of
`k e²`: `F_out(R) = R⁻² (-Z κ(β(R)) + κ(β(2R)) / 4)`. -/
lemma twoElectronRadialForce_eq {Z ℓ R : ℝ} (hR : R ≠ 0) :
    twoElectronRadialForce Z ℓ R =
      (1 / R ^ 2) * (-Z * releaseFactor (channelBeta ℓ R) +
        (1 / 4) * releaseFactor (channelBeta ℓ (2 * R))) := by
  unfold twoElectronRadialForce channelForce
  have hsq : (2 * R) ^ 2 = 4 * R ^ 2 := by ring
  rw [hsq]
  field_simp [hR]

lemma twoElectronRadialForce_eq_polyhedron {Z ℓ R : ℝ} (hR : R ≠ 0) :
    twoElectronRadialForce Z ℓ R = polyhedronOutwardForce [(1, 2)] Z ℓ R := by
  rw [twoElectronRadialForce_eq hR]
  unfold polyhedronOutwardForce
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  field_simp [hR]
  ring

lemma diameter_far_coefficient : polyhedronCfar [(1, 2)] = 1 / 4 := by
  simp [polyhedronCfar]
  ring

/-- On the outer positive-time well the symmetric diameter has the sharp
threshold `1/4`. For `Z ≤ 1/4` the outward force never vanishes. For
`Z > 1/4` there is exactly one root, the force is outward on its inner
side and inward on its outer side, and proper time runs forward on the
radius and on the chord. -/
theorem helium_diameter_outer_well {Z ℓ : ℝ} (hℓ : 0 < ℓ) :
    (Z ≤ 1 / 4 → ∀ R > channelNullRadius ℓ 0, 0 < twoElectronRadialForce Z ℓ R) ∧
    (1 / 4 < Z →
      ∃! R, channelNullRadius ℓ 0 < R ∧
        twoElectronRadialForce Z ℓ R = 0 ∧
        (∀ r, channelNullRadius ℓ 0 < r → r < R → 0 < twoElectronRadialForce Z ℓ r) ∧
        (∀ r, R < r → twoElectronRadialForce Z ℓ r < 0) ∧
        0 < channelOmega ℓ R ∧ 0 < channelOmega ℓ (2 * R)) := by
  have hr0 : 0 < channelNullRadius ℓ 0 := channelNullRadius_pos hℓ 0
  have hch : ∀ p ∈ ([(1, 2)] : List (ℝ × ℝ)), 0 < p.1 ∧ 1 < p.2 := by
    intro p hp
    simp at hp
    simp [hp]
  have hdich := polyhedron_outer_well_dichotomy (Z := Z) (chords := [(1, 2)]) hℓ
    (by simp) hch
  rw [diameter_far_coefficient] at hdich
  have hanti := diameterModulationRatio_strictAnti hℓ
  have hforce : ∀ R, channelNullRadius ℓ 0 < R →
      twoElectronRadialForce Z ℓ R =
        (releaseFactor (channelBeta ℓ R) / R ^ 2) *
          (diameterModulationRatio ℓ R / 4 - Z) := by
    intro R hR
    have hR_pos : 0 < R := lt_trans hr0 hR
    rw [twoElectronRadialForce_eq hR_pos.ne']
    unfold diameterModulationRatio
    field_simp [hR_pos.ne',
      (releaseFactor_pos_outer (channelBeta_pos_of_pos hℓ hR_pos)
        (channelBeta_lt_pi_div_two hℓ hR)).ne']
    ring
  refine ⟨?_, ?_⟩
  · intro hZ R hR
    have hpos := hdich.2 hZ R hR
    have hR_pos : 0 < R := lt_trans hr0 hR
    simpa [twoElectronRadialForce_eq_polyhedron hR_pos.ne'] using hpos
  · intro hZ
    obtain ⟨R0, hR0, hF0⟩ := hdich.1 hZ
    have hR0_pos : 0 < R0 := lt_trans hr0 hR0
    have hF0' : twoElectronRadialForce Z ℓ R0 = 0 := by
      rw [twoElectronRadialForce_eq_polyhedron hR0_pos.ne']
      exact hF0
    have hratio0 : diameterModulationRatio ℓ R0 = 4 * Z := by
      have hF := hforce R0 hR0
      rw [hF0'] at hF
      have hfac : releaseFactor (channelBeta ℓ R0) / R0 ^ 2 ≠ 0 :=
        (div_pos (releaseFactor_pos_outer (channelBeta_pos_of_pos hℓ hR0_pos)
          (channelBeta_lt_pi_div_two hℓ hR0)) (sq_pos_of_pos hR0_pos)).ne'
      have hsub : diameterModulationRatio ℓ R0 / 4 - Z = 0 :=
        (mul_eq_zero.mp hF.symm).resolve_left hfac
      linarith
    have hsign_pos : ∀ r, channelNullRadius ℓ 0 < r → r < R0 →
        0 < twoElectronRadialForce Z ℓ r := by
      intro r hr hrlt
      have hrat : diameterModulationRatio ℓ R0 < diameterModulationRatio ℓ r :=
        hanti (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr hR0) hrlt
      have hκ : 0 < releaseFactor (channelBeta ℓ r) / r ^ 2 :=
        div_pos (releaseFactor_pos_outer (channelBeta_pos_of_pos hℓ (lt_trans hr0 hr))
          (channelBeta_lt_pi_div_two hℓ hr)) (sq_pos_of_pos (lt_trans hr0 hr))
      rw [hforce r hr]
      have hgt : 4 * Z < diameterModulationRatio ℓ r := by rwa [← hratio0]
      have hsub : 0 < diameterModulationRatio ℓ r / 4 - Z := by
        rw [sub_pos]
        exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr (by simpa [mul_comm] using hgt)
      exact mul_pos hκ hsub
    have hsign_neg : ∀ r, R0 < r → twoElectronRadialForce Z ℓ r < 0 := by
      intro r hr
      have hr_null : channelNullRadius ℓ 0 < r := lt_trans hR0 hr
      have hrat : diameterModulationRatio ℓ r < diameterModulationRatio ℓ R0 :=
        hanti (Set.mem_Ioi.mpr hR0) (Set.mem_Ioi.mpr hr_null) hr
      have hκ : 0 < releaseFactor (channelBeta ℓ r) / r ^ 2 :=
        div_pos (releaseFactor_pos_outer (channelBeta_pos_of_pos hℓ (lt_trans hr0 hr_null))
          (channelBeta_lt_pi_div_two hℓ hr_null)) (sq_pos_of_pos (lt_trans hr0 hr_null))
      rw [hforce r hr_null]
      have hlt : diameterModulationRatio ℓ r < 4 * Z := by rwa [hratio0] at hrat
      have hsub : diameterModulationRatio ℓ r / 4 - Z < 0 := by
        rw [sub_neg]
        exact (div_lt_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr (by simpa [mul_comm] using hlt)
      exact mul_neg_of_pos_of_neg hκ hsub
    have hΩ : ∀ r, channelNullRadius ℓ 0 < r → 0 < channelOmega ℓ r := by
      intro r hr
      unfold channelOmega
      exact cos_pos_of_mem_Ioo
        ⟨by linarith [pi_div_two_pos, channelBeta_pos_of_pos hℓ (lt_trans hr0 hr)],
          channelBeta_lt_pi_div_two hℓ hr⟩
    refine ⟨R0, ⟨hR0, hF0', hsign_pos, hsign_neg, hΩ R0 hR0, hΩ (2 * R0) (by linarith)⟩, ?_⟩
    intro R ⟨hR, hFR, _, _, _, _⟩
    rcases lt_trichotomy R R0 with hlt | heq | hgt
    · have hpos := hsign_pos R hR hlt
      linarith [hFR, hpos]
    · exact heq
    · have hneg := hsign_neg R hgt
      linarith [hFR, hneg]

/-- Far-field limit of the diameter: `R² F_out(R) → 1/4 - Z`. -/
theorem helium_diameter_far_field {Z ℓ : ℝ} (hℓ : 0 < ℓ) :
    Tendsto (fun R => R ^ 2 * twoElectronRadialForce Z ℓ R) atTop (nhds (1 / 4 - Z)) := by
  have hβ : Tendsto (channelBeta ℓ) atTop (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨channelBeta_tendsto_zero ℓ, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact (channelBeta_pos_of_pos hℓ hr).ne'
  have hκ : Tendsto (fun r => releaseFactor (channelBeta ℓ r)) atTop (nhds 1) :=
    releaseFactor_tendsto_one.comp hβ
  have h2 : Tendsto (fun R : ℝ => 2 * R) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hκ2 : Tendsto (fun R => releaseFactor (channelBeta ℓ (2 * R))) atTop (nhds 1) :=
    hκ.comp h2
  have hcomb := (hκ.const_mul (-Z)).add (hκ2.const_mul (1 / 4))
  have hnhds : -Z * 1 + (1 / 4) * 1 = 1 / 4 - Z := by ring
  have hrew : (fun R => R ^ 2 * twoElectronRadialForce Z ℓ R) =ᶠ[atTop]
      (fun R => -Z * releaseFactor (channelBeta ℓ R) +
        (1 / 4) * releaseFactor (channelBeta ℓ (2 * R))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [twoElectronRadialForce_eq hR.ne']
    field_simp [hR.ne']
  rw [← hnhds]
  exact hcomb.congr' hrew.symm

/-- The two electrons of a fixed-radius sphere, with the chord in the outer
well, have a strictly decreasing pair potential, so the antipode is the
angular minimum. In the first reversed layer the antipode is an angular
maximum. -/
theorem helium_antipode_angular {k_pair ℓ : ℝ} (hk : 0 < k_pair) (hℓ : 0 < ℓ) :
    StrictAntiOn (channelPotential k_pair ℓ) (Set.Ioi (channelNullRadius ℓ 0)) ∧
    StrictMonoOn (channelPotential k_pair ℓ)
      (Set.Ioo (channelEqRadius ℓ 0) (channelNullRadius ℓ 0)) :=
  two_electron_angular_stability hk hℓ

/-- A classical diameter, electrons at `(R, 0, 0)` and `(-R, 0, 0)`, has
vanishing dipole. -/
theorem helium_diameter_dipole (R : ℝ) :
    (![R, (0 : ℝ), 0] + ![-R, 0, 0]) = 0 := by
  ext i
  fin_cases i <;> simp

/-! ### The one-electron ion -/

/-- Curvature balance of a radial exponential against a nucleus of charge
`Z > 0`, on the outer positive-time well.
If `0 < a ≤ a₀/Z`, the net force stays outward.
If `a₀/Z < a`, there is exactly one root, outward inside it and inward
outside it. -/
theorem helium_ion_curvature_classification {k_e2 ℓ a₀ Z : ℝ}
    (hke2 : 0 < k_e2) (hℓ : 0 < ℓ) (ha₀ : 0 < a₀) (hZ : 0 < Z) :
    (∀ a : ℝ, 0 < a → a ≤ a₀ / Z → ∀ r > channelNullRadius ℓ 0,
      0 < (k_e2 / r ^ 2) * (a₀ / a - Z * releaseFactor (channelBeta ℓ r))) ∧
    (∀ a : ℝ, a₀ / Z < a →
      ∃! r_star, channelNullRadius ℓ 0 < r_star ∧
        (k_e2 / r_star ^ 2) * (a₀ / a - Z * releaseFactor (channelBeta ℓ r_star)) = 0 ∧
        (∀ r, channelNullRadius ℓ 0 < r → r < r_star →
          0 < (k_e2 / r ^ 2) * (a₀ / a - Z * releaseFactor (channelBeta ℓ r))) ∧
        (∀ r, r_star < r →
          (k_e2 / r ^ 2) * (a₀ / a - Z * releaseFactor (channelBeta ℓ r)) < 0)) := by
  have hr0 : 0 < channelNullRadius ℓ 0 := channelNullRadius_pos hℓ 0
  have hmono := channelKappa_strictMonoOn hℓ
  refine ⟨?_, ?_⟩
  · intro a ha ha_le r hr
    have hr_pos : 0 < r := lt_trans hr0 hr
    have hκ : releaseFactor (channelBeta ℓ r) < 1 :=
      (bohr_signed_coulomb_decay_shift hℓ (div_pos ha₀ hZ) hr).2.1
    have hZA : Z * a ≤ a₀ := by
      have := (le_div_iff₀ hZ).mp ha_le
      rwa [mul_comm] at this
    have hge : Z ≤ a₀ / a := (le_div_iff₀ ha).mpr hZA
    have hκZ : Z * releaseFactor (channelBeta ℓ r) < Z := by
      simpa using mul_lt_mul_of_pos_left hκ hZ
    exact mul_pos (div_pos hke2 (sq_pos_of_pos hr_pos)) (by linarith)
  · intro a ha
    have ha_pos : 0 < a := lt_trans (div_pos ha₀ hZ) ha
    have htarget : 0 < a₀ / (a * Z) ∧ a₀ / (a * Z) < 1 := by
      refine ⟨?_, ?_⟩
      · exact div_pos ha₀ (mul_pos ha_pos hZ)
      · rw [div_lt_one (mul_pos ha_pos hZ)]
        exact (div_lt_iff₀ hZ).mp ha
    obtain ⟨R, hR_gt, hR_κ⟩ :=
      releaseFactor_channelBeta_large hℓ (sub_pos.mpr htarget.2)
    have hκR : a₀ / (a * Z) < releaseFactor (channelBeta ℓ R) := by
      have := hR_κ R le_rfl
      linarith
    have hκ0 : releaseFactor (channelBeta ℓ (channelNullRadius ℓ 0)) = 0 := by
      rw [channelBeta_at_firstNull hℓ, releaseFactor_pi_div_two]
    have hcont : ContinuousOn (fun r => releaseFactor (channelBeta ℓ r))
        (Set.Icc (channelNullRadius ℓ 0) R) := fun r hr =>
      (channelKappa_continuousAt hℓ (lt_of_lt_of_le hr0 hr.1)).continuousWithinAt
    have hmem : a₀ / (a * Z) ∈ Set.Ioo
        (releaseFactor (channelBeta ℓ (channelNullRadius ℓ 0)))
        (releaseFactor (channelBeta ℓ R)) := ⟨by linarith, hκR⟩
    obtain ⟨r_star, hr_mem, hr_eq⟩ := intermediate_value_Ioo hR_gt.le hcont hmem
    refine ⟨r_star, ⟨hr_mem.1, ?_, ?_, ?_⟩, ?_⟩
    · have hfac : k_e2 / r_star ^ 2 ≠ 0 :=
        (div_pos hke2 (sq_pos_of_pos (lt_trans hr0 hr_mem.1))).ne'
      have : a₀ / a - Z * releaseFactor (channelBeta ℓ r_star) = 0 := by
        have : releaseFactor (channelBeta ℓ r_star) = a₀ / (a * Z) := hr_eq
        field_simp [ha_pos.ne', hZ.ne'] at this ⊢
        linarith
      rw [this, mul_zero]
    · intro r hr1 hr2
      have hlt : releaseFactor (channelBeta ℓ r) < releaseFactor (channelBeta ℓ r_star) :=
        hmono (Set.mem_Ici.mpr hr1.le) (Set.mem_Ici.mpr hr_mem.1.le) hr2
      have hcmp : Z * releaseFactor (channelBeta ℓ r) < a₀ / a := by
        have heq : Z * releaseFactor (channelBeta ℓ r_star) = a₀ / a := by
          have : releaseFactor (channelBeta ℓ r_star) = a₀ / (a * Z) := hr_eq
          field_simp [ha_pos.ne', hZ.ne'] at this ⊢
          linarith
        have := mul_lt_mul_of_pos_left hlt hZ
        linarith
      exact mul_pos (div_pos hke2 (sq_pos_of_pos (lt_trans hr0 hr1))) (by linarith)
    · intro r hr
      have hlt : releaseFactor (channelBeta ℓ r_star) < releaseFactor (channelBeta ℓ r) :=
        hmono (Set.mem_Ici.mpr hr_mem.1.le)
          (Set.mem_Ici.mpr (lt_trans hr_mem.1 hr).le) hr
      have hcmp : a₀ / a < Z * releaseFactor (channelBeta ℓ r) := by
        have heq : Z * releaseFactor (channelBeta ℓ r_star) = a₀ / a := by
          have : releaseFactor (channelBeta ℓ r_star) = a₀ / (a * Z) := hr_eq
          field_simp [ha_pos.ne', hZ.ne'] at this ⊢
          linarith
        have := mul_lt_mul_of_pos_left hlt hZ
        linarith
      exact mul_neg_of_pos_of_neg
        (div_pos hke2 (sq_pos_of_pos (lt_trans (lt_trans hr0 hr_mem.1) hr))) (by linarith)
    · intro r' ⟨hr', hzero, _, _⟩
      have hfac : k_e2 / r' ^ 2 ≠ 0 :=
        (div_pos hke2 (sq_pos_of_pos (lt_trans hr0 hr'))).ne'
      have hκ : releaseFactor (channelBeta ℓ r') = a₀ / (a * Z) := by
        have hsub : a₀ / a - Z * releaseFactor (channelBeta ℓ r') = 0 :=
          (mul_eq_zero.mp hzero).resolve_left hfac
        field_simp [ha_pos.ne', hZ.ne'] at hsub ⊢
        linarith
      exact hmono.injOn (Set.mem_Ici.mpr hr'.le) (Set.mem_Ici.mpr hr_mem.1.le)
        (hκ.trans hr_eq.symm)

/-- The decay that balances at a prescribed outer-well radius is
`a(r) = a₀ / (Z κ(β(r)))`, and it is strictly longer than `a₀/Z`. -/
theorem helium_ion_balancing_decay {ℓ r a₀ Z : ℝ}
    (hℓ : 0 < ℓ) (ha₀ : 0 < a₀) (hZ : 0 < Z) (hr : channelNullRadius ℓ 0 < r) :
    let κ := releaseFactor (channelBeta ℓ r)
    let a := a₀ / (Z * κ)
    0 < κ ∧ κ < 1 ∧ a₀ / Z < a ∧ a₀ / a = Z * κ := by
  intro κ a
  have hκ := bohr_signed_coulomb_decay_shift hℓ (div_pos ha₀ hZ) hr
  have hpos : 0 < κ := hκ.1
  have hlt : κ < 1 := hκ.2.1
  have ha : a₀ / Z < a₀ / (Z * κ) := by
    refine (div_lt_div_iff_of_pos_left ha₀ hZ (mul_pos hZ hpos)).mpr ?_
    nlinarith
  refine ⟨hpos, hlt, ha, ?_⟩
  change a₀ / (a₀ / (Z * κ)) = Z * κ
  field_simp [hZ.ne', hpos.ne', ha₀.ne']

/-- With the modulation replaced by `1`, the net force vanishes at every
positive radius precisely when `a = a₀/Z`. -/
theorem helium_coulomb_ion_identity {k_e2 a₀ Z a : ℝ}
    (hke2 : 0 < k_e2) (ha₀ : 0 < a₀) (hZ : 0 < Z) (ha : 0 < a) :
    (∀ r : ℝ, 0 < r → (k_e2 / r ^ 2) * (a₀ / a - Z) = 0) ↔ a = a₀ / Z := by
  constructor
  · intro h
    have h1 := h 1 zero_lt_one
    have hfac : k_e2 / (1 : ℝ) ^ 2 ≠ 0 := by positivity
    have hsub : a₀ / a - Z = 0 := (mul_eq_zero.mp h1).resolve_left hfac
    have hdiv : a₀ / a = Z := by linarith
    apply (eq_div_iff hZ.ne').mpr
    have : a₀ = Z * a := (div_eq_iff ha.ne').mp hdiv
    rw [mul_comm]
    exact this.symm
  · intro heq r _hr
    have hz : a₀ / a - Z = 0 := by
      rw [heq]
      field_simp [ha₀.ne', hZ.ne']
      ring
    rw [hz, mul_zero]

/-! ### The formal frequency -/

/-- Exact conversion of a restoring curvature `K` into the formal quantum
`ℏ ω = m c² √(K α)`, under `ω² = K k e² / (m ℓ³)`, `k e² = α ℏ c`, and
`ℏ = m c ℓ`. -/
theorem helium_formal_quantum {K α m c ℓ ℏ ke2 ω : ℝ}
    (hω : ω ^ 2 = K * ke2 / (m * ℓ ^ 3))
    (hke : ke2 = α * ℏ * c) (hℏ : ℏ = m * c * ℓ)
    (hm : 0 < m) (hc : 0 < c) (hℓ : 0 < ℓ) (hω0 : 0 ≤ ω)
    (hKα : 0 ≤ K * α) :
    ℏ * ω = m * c ^ 2 * √(K * α) := by
  have hsq : (ℏ * ω) ^ 2 = (m * c ^ 2 * √(K * α)) ^ 2 := by
    calc (ℏ * ω) ^ 2 = ℏ ^ 2 * ω ^ 2 := by ring
      _ = ℏ ^ 2 * (K * ke2 / (m * ℓ ^ 3)) := by rw [hω]
      _ = ℏ ^ 2 * (K * (α * ℏ * c) / (m * ℓ ^ 3)) := by rw [hke]
      _ = (m * c * ℓ) ^ 2 * (K * (α * (m * c * ℓ) * c) / (m * ℓ ^ 3)) := by rw [hℏ]
      _ = (m * c ^ 2) ^ 2 * (K * α) := by
        field_simp [hm.ne', hℓ.ne']
      _ = (m * c ^ 2) ^ 2 * (√(K * α)) ^ 2 := by
        congr 1
        exact (sq_sqrt hKα).symm
      _ = (m * c ^ 2 * √(K * α)) ^ 2 := by ring
  have hnn : 0 ≤ m * c ^ 2 * √(K * α) := by positivity
  have hleft : 0 ≤ ℏ * ω := by
    have hℏpos : 0 < ℏ := by
      rw [hℏ]; positivity
    exact mul_nonneg hℏpos.le hω0
  exact (sq_eq_sq₀ hleft hnn).mp hsq

/-- Exact zero-point width of the same formal oscillator. -/
theorem helium_formal_width {K α m c ℓ ℏ ke2 ω : ℝ}
    (hω : ω ^ 2 = K * ke2 / (m * ℓ ^ 3))
    (hke : ke2 = α * ℏ * c) (hℏ : ℏ = m * c * ℓ)
    (hm : 0 < m) (hc : 0 < c) (hℓ : 0 < ℓ) (hω0 : 0 < ω)
    (hKα : 0 < K * α) :
    √(ℏ / (2 * m * ω)) = ℓ / √(2 * √(K * α)) := by
  have hquant := helium_formal_quantum hω hke hℏ hm hc hℓ hω0.le hKα.le
  have hℏpos : 0 < ℏ := by rw [hℏ]; positivity
  have hωeq : ω = m * c ^ 2 * √(K * α) / ℏ := by
    have hℏne : ℏ ≠ 0 := hℏpos.ne'
    apply mul_right_cancel₀ hℏne
    field_simp [hℏne]
    linarith
  have hsq : ℏ / (2 * m * ω) = ℓ ^ 2 / (2 * √(K * α)) := by
    rw [hωeq, hℏ]
    have hsqrt : √(K * α) ≠ 0 := (sqrt_pos.mpr hKα).ne'
    field_simp [hm.ne', hc.ne', hℓ.ne', hsqrt, hω0.ne']
  have hleft : 0 ≤ ℏ / (2 * m * ω) := div_nonneg hℏpos.le (mul_pos (mul_pos two_pos hm) hω0).le
  have hsqrt_eq : √(ℏ / (2 * m * ω)) ^ 2 = (ℓ / √(2 * √(K * α))) ^ 2 := by
    rw [sq_sqrt hleft, hsq, div_pow]
    have hsq2 : (√(2 * √(K * α))) ^ 2 = 2 * √(K * α) :=
      sq_sqrt (mul_nonneg (by norm_num) (sqrt_nonneg _))
    rw [hsq2]
  have hnnL : 0 ≤ √(ℏ / (2 * m * ω)) := sqrt_nonneg _
  have hnnR : 0 ≤ ℓ / √(2 * √(K * α)) :=
    div_nonneg hℓ.le (sqrt_nonneg _)
  exact (sq_eq_sq₀ hnnL hnnR).mp hsqrt_eq

/-! ### The filled monopole -/

/-- The total spin operator `(σ·a) ⊗ I + I ⊗ (σ·a)` annihilates the singlet.
On a coefficient matrix the second factor acts by right multiplication with
the transpose. -/
theorem helium_singlet_total_spin (a₁ a₂ a₃ : ℝ) :
    pauliDot a₁ a₂ a₃ * singlet + singlet * (pauliDot a₁ a₂ a₃)ᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
      Fin.sum_univ_two, singlet, pauliDot, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one]
  all_goals push_cast
  all_goals ring_nf

/-- The same cancellation holds for every scalar multiple of the singlet, and
therefore for the filled monopole built from any one ray and its reverse. -/
theorem helium_singlet_span_total_spin (a₁ a₂ a₃ : ℝ) (c : ℂ) :
    pauliDot a₁ a₂ a₃ * (c • singlet) +
      (c • singlet) * (pauliDot a₁ a₂ a₃)ᵀ = 0 := by
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, helium_singlet_total_spin, smul_zero]

/-- Triplet state with both factors up, `|↑↑⟩`. -/
def tripletUp : TwoSpinor := !![1, 0; 0, 0]

/-- Unnormalized triplet state of projection zero, `|↑↓⟩ + |↓↑⟩`.
The normalized state is this matrix divided by `√2`. -/
def tripletSym : TwoSpinor := !![0, 1; 1, 0]

/-- Triplet state with both factors down, `|↓↓⟩`. -/
def tripletDown : TwoSpinor := !![0, 0; 0, 1]

/-- Frobenius pairing of two spin matrices. A spin-independent amplitude
between the two spin states is proportional to this pairing. -/
def spinOverlap (A B : TwoSpinor) : ℂ :=
  star (A 0 0) * B 0 0 + star (A 0 1) * B 0 1 +
    star (A 1 0) * B 1 0 + star (A 1 1) * B 1 1

/-- The singlet is antisymmetric, and each triplet matrix is symmetric. -/
theorem helium_exchange_symmetry :
    singletᵀ = -singlet ∧
      tripletUpᵀ = tripletUp ∧ tripletSymᵀ = tripletSym ∧ tripletDownᵀ = tripletDown := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.transpose_apply, Matrix.neg_apply, singlet]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.transpose_apply, tripletUp]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.transpose_apply, tripletSym]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.transpose_apply, tripletDown]

/-- Every two-electron spin matrix splits into the singlet line and the
triplet span. The coefficient of the singlet is the antisymmetric part of
the off-diagonal entries. -/
theorem helium_spin_decomposition (Ψ : TwoSpinor) :
    Ψ = Ψ 0 0 • tripletUp + Ψ 1 1 • tripletDown +
        ((Ψ 0 1 + Ψ 1 0) / 2) • tripletSym +
        ((Ψ 0 1 - Ψ 1 0) / 2) • singlet := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply, Matrix.smul_apply, tripletUp, tripletDown, tripletSym, singlet]
  all_goals ring_nf

/-- A spin matrix is antisymmetric if and only if it is a scalar multiple of
the singlet. The filled monopole, whose spatial factor is symmetric, uses
this line and no other. -/
theorem helium_antisymmetric_is_singlet (Ψ : TwoSpinor) :
    Ψᵀ = -Ψ ↔ ∃ c : ℂ, Ψ = c • singlet := by
  constructor
  · intro h
    refine ⟨Ψ 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · have h00 : Ψ 0 0 = -Ψ 0 0 := by
        have ht := congr_fun (congr_fun h (0 : Fin 2)) (0 : Fin 2)
        rw [Matrix.transpose_apply, Matrix.neg_apply] at ht
        exact ht
      have hzero : Ψ 0 0 = 0 := by
        have hsum : (2 : ℂ) * Ψ 0 0 = 0 := by linear_combination h00
        exact (mul_eq_zero.mp hsum).resolve_left (by norm_num)
      simp [Matrix.smul_apply, singlet, hzero]
    · simp [Matrix.smul_apply, singlet]
    · have h10 : Ψ 0 1 = -Ψ 1 0 := by
        have ht := congr_fun (congr_fun h (1 : Fin 2)) (0 : Fin 2)
        rw [Matrix.transpose_apply, Matrix.neg_apply] at ht
        exact ht
      simp [Matrix.smul_apply, singlet, h10]
    · have h11 : Ψ 1 1 = -Ψ 1 1 := by
        have ht := congr_fun (congr_fun h (1 : Fin 2)) (1 : Fin 2)
        rw [Matrix.transpose_apply, Matrix.neg_apply] at ht
        exact ht
      have hzero : Ψ 1 1 = 0 := by
        have hsum : (2 : ℂ) * Ψ 1 1 = 0 := by linear_combination h11
        exact (mul_eq_zero.mp hsum).resolve_left (by norm_num)
      simp [Matrix.smul_apply, singlet, hzero]
  · rintro ⟨c, rfl⟩
    ext i j
    rw [Matrix.transpose_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.smul_apply]
    have hs : singlet i j = -singlet j i := by
      have ht := congr_fun (congr_fun helium_exchange_symmetry.1 j) i
      rw [Matrix.transpose_apply, Matrix.neg_apply] at ht
      exact ht
    rw [hs]
    ring_nf

/-- Every symmetric spin matrix lies in the span of the three triplet
matrices. Its singlet coefficient vanishes. -/
theorem helium_symmetric_is_triplet (Ψ : TwoSpinor) (hΨ : Ψᵀ = Ψ) :
    Ψ = Ψ 0 0 • tripletUp + Ψ 1 1 • tripletDown + Ψ 0 1 • tripletSym ∧
      (Ψ 0 1 - Ψ 1 0) / 2 = 0 := by
  have h10 : Ψ 1 0 = Ψ 0 1 := by
    have ht := congr_fun (congr_fun hΨ (0 : Fin 2)) (1 : Fin 2)
    rw [Matrix.transpose_apply] at ht
    exact ht
  refine ⟨?_, ?_⟩
  · have hdec := helium_spin_decomposition Ψ
    rw [h10] at hdec
    have hsym : (Ψ 0 1 + Ψ 0 1) / 2 = Ψ 0 1 := by ring_nf
    have hsing : (Ψ 0 1 - Ψ 0 1) / 2 = 0 := by ring_nf
    rw [hsym, hsing, zero_smul, add_zero] at hdec
    exact hdec
  · rw [h10]
    ring_nf

/-- The three triplet matrices are linearly independent. -/
theorem helium_triplet_independent (a b d : ℂ)
    (h : a • tripletUp + b • tripletSym + d • tripletDown = 0) :
    a = 0 ∧ b = 0 ∧ d = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have ht := congr_fun (congr_fun h (0 : Fin 2)) (0 : Fin 2)
    simpa only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, tripletUp, tripletSym,
      tripletDown, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.head_cons,
      smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] using ht
  · have ht := congr_fun (congr_fun h (0 : Fin 2)) (1 : Fin 2)
    simpa only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, tripletUp, tripletSym,
      tripletDown, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, smul_eq_mul, mul_one, mul_zero, add_zero,
      zero_add] using ht
  · have ht := congr_fun (congr_fun h (1 : Fin 2)) (1 : Fin 2)
    simpa only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, tripletUp, tripletSym,
      tripletDown, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one, smul_eq_mul, mul_one,
      mul_zero, add_zero, zero_add] using ht

/-- The Frobenius product of the singlet with every symmetric spin matrix
vanishes, and the same holds for every scalar multiple of the singlet.
A spin-independent amplitude between the singlet and a triplet state is
this product. -/
theorem helium_dipole_selection (Ψ : TwoSpinor) (c : ℂ) (hΨ : Ψᵀ = Ψ) :
    spinOverlap singlet Ψ = 0 ∧ spinOverlap (c • singlet) Ψ = 0 := by
  have h10 : Ψ 1 0 = Ψ 0 1 := by
    have ht := congr_fun (congr_fun hΨ (0 : Fin 2)) (1 : Fin 2)
    rw [Matrix.transpose_apply] at ht
    exact ht
  have hsing : spinOverlap singlet Ψ = 0 := by
    simp only [spinOverlap, singlet, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_fin_one, star_zero, star_one, star_neg]
    rw [h10]
    ring_nf
  have hspan : spinOverlap (c • singlet) Ψ = 0 := by
    simp only [spinOverlap, Matrix.smul_apply, singlet, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_fin_one, star_zero, star_one, star_neg, star_mul, mul_zero, zero_mul,
      add_zero, zero_add]
    simp only [smul_zero, smul_eq_mul, mul_one, mul_neg_one, star_zero, star_neg, zero_mul,
      mul_zero, add_zero, zero_add]
    rw [h10]
    ring_nf
  exact ⟨hsing, hspan⟩

/-- On a coordinate axis the total spin operator attains `+2B`, `0`, and
`-2B` on the three triplet matrices. -/
theorem helium_triplet_axis (B : ℝ) :
    pauliDot 0 0 B * tripletUp + tripletUp * (pauliDot 0 0 B)ᵀ =
        (↑(2 * B) : ℂ) • tripletUp ∧
      pauliDot 0 0 B * tripletSym + tripletSym * (pauliDot 0 0 B)ᵀ = 0 ∧
      pauliDot 0 0 B * tripletDown + tripletDown * (pauliDot 0 0 B)ᵀ =
        (↑(-(2 * B)) : ℂ) • tripletDown := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.zero_apply, Fin.sum_univ_two, tripletUp, pauliDot,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_fin_one]
    all_goals push_cast
    all_goals ring_nf
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.zero_apply, Fin.sum_univ_two, tripletSym, pauliDot,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_fin_one]
    all_goals push_cast
    all_goals ring_nf
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.zero_apply, Fin.sum_univ_two, tripletDown, pauliDot,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_fin_one]
    all_goals push_cast
    all_goals ring_nf

/-- Every scalar multiple of the zero-projection triplet is still annihilated
on that axis, including the normalized state. -/
theorem helium_triplet_sym_span (B : ℝ) (c : ℂ) :
    pauliDot 0 0 B * (c • tripletSym) + (c • tripletSym) * (pauliDot 0 0 B)ᵀ = 0 := by
  have h0 := (helium_triplet_axis B).2.1
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, h0, smul_zero]

/-- Each adjacent triplet gap equals the gap between the two orientations of
one ray, and the outer triplet gap is twice that one-ray gap. -/
theorem helium_triplet_gaps (B : ℝ) :
    (↑(2 * B) : ℂ) - 0 = (↑B : ℂ) - (-↑B) ∧
      0 - (↑(-(2 * B)) : ℂ) = (↑B : ℂ) - (-↑B) ∧
      (↑(2 * B) : ℂ) - (↑(-(2 * B)) : ℂ) = 2 * ((↑B : ℂ) - (-↑B)) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals push_cast
  all_goals ring

/-- The half-turns about the first and third axes fix only the zero vector, so
the permanent dipole, the orbital moment, and the monopole--monopole dipole
amplitude vanish. -/
theorem helium_monopole_vector_vanishes (v : Fin 3 → ℝ)
    (h3 : halfTurnAxis3 *ᵥ v = v) (h1 : halfTurnAxis1 *ᵥ v = v) : v = 0 :=
  hydrogen_monopole_vector_vanishes v h3 h1

/-! ### The two-center family at charge 2 -/

/-- Neutral helium read as two centers (`Z = 2`, `ν = 2`, hence `λ = 2`) has
no square equilibrium wherever the modulation is nonzero. -/
theorem helium_two_center_no_square {ℓ R ρ : ℝ}
    (hR : 0 < R) (hsq : R = 2 * ρ)
    (heq : midplaneAxialForce 2 2 ℓ R ρ = 0 ∧ midplaneCylForce 2 2 ℓ R ρ = 0) :
    releaseFactor (channelBeta ℓ R) = 0 := by
  have hne : (2 : ℝ) * 2 / 2 ≠ 1 := by norm_num
  exact midplane_no_square_of_scale_ne_one (by norm_num) (by norm_num) hne hR hsq heq

/-! ### Handbook arithmetic and CODATA 2018 scales -/

/-- The two handbook ionization energies sum to `79.005147 eV`. -/
theorem helium_handbook_sum :
    (24.587387 : ℝ) + 54.417760 = 79.005147 := by
  norm_num

/-- Degree-2 reciprocal of the weak-field truncation
`κ = 1 - 4U + (42/5) U²` at `U = 2α`:
`1 / κ = 1 + 8α + (152/5) α²` through order `α²`, and `152/5 = 30.4`. -/
theorem helium_lengthening_coefficient :
    let b1 : ℚ := -4 * 2
    let b2 : ℚ := (42 / 5) * (2 ^ 2)
    b1 = -8 ∧ b2 = 168 / 5 ∧ b1 ^ 2 - b2 = 152 / 5 ∧ (152 : ℚ) / 5 = 304 / 10 := by
  norm_num

/-- At the CODATA 2018 fine-structure constant used in the hydrogen account,
the truncation `1 + 8α + (152/5) α²` lies strictly between `1.059997` and
`1.059998`. -/
theorem helium_lengthening_truncation_bracket :
    let α : ℝ := 7.2973525693e-3
    (1.059997 : ℝ) < 1 + 8 * α + (152 / 5) * α ^ 2 ∧
      1 + 8 * α + (152 / 5) * α ^ 2 < 1.059998 := by
  norm_num

/-- CODATA 2018 scales of the helium account. The elementary charge is the
exact SI value, and `α`, `m_e`, `ℏ`, and `c` are the values already used for
the hydrogen coupling bounds.
`ℓ_E` lies strictly between `386.159 fm` and `386.160 fm`.
`α m_e c²` lies strictly between `3728.93 eV` and `3728.95 eV`.
The groove depth `α m_e c² / 4` lies strictly between `932.23 eV` and
`932.24 eV`. The handbook sum lies strictly below that groove depth. -/
theorem helium_codata_scales :
    let me : ℝ := 9.1093837015e-31
    let hbar : ℝ := 1.054571817e-34
    let c : ℝ := 299792458
    let α : ℝ := 7.2973525693e-3
    let e : ℝ := 1.602176634e-19
    let lE : ℝ := hbar / (me * c)
    let ke2_over_lE : ℝ := α * me * c ^ 2 / e
    let groove : ℝ := ke2_over_lE / 4
    386.159e-15 < lE ∧ lE < 386.160e-15 ∧
      3728.93 < ke2_over_lE ∧ ke2_over_lE < 3728.95 ∧
      932.23 < groove ∧ groove < 932.24 ∧
      (79.005147 : ℝ) < groove := by
  dsimp only
  norm_num

/-! ### The weak-field shift of the one-electron ion -/

/-- At nuclear charge `2`, the first-order denominator
`n³ (ℓ + 1/2)` equals `1/2`, `4`, and `12` on `1s`, `2s`, and `2p`.
The prefactor `4 · (1/2) · Z³` equals `16`, and the three shifts of
`α³ m c²` therefore stand in the ratios `24 : 3 : 1`. -/
theorem helium_ion_shift_coefficients :
    ((4 : ℚ) * (1 / 2) * 2 ^ 3 = 16) ∧
      ((1 : ℚ) ^ 3 * (0 + 1 / 2) = 1 / 2) ∧
      ((2 : ℚ) ^ 3 * (0 + 1 / 2) = 4) ∧
      ((2 : ℚ) ^ 3 * (1 + 1 / 2) = 12) ∧
      ((16 : ℚ) / (1 / 2) = 32) ∧
      ((16 : ℚ) / 4 = 4) ∧
      ((16 : ℚ) / 12 = 4 / 3) ∧
      ((32 : ℚ) / 4 = 8) ∧
      ((32 : ℚ) / (4 / 3) = 24) ∧
      ((4 : ℚ) / (4 / 3) = 3) := by
  norm_num

/-- The three shift coefficients remain in the ratios `8`, `24`, and `3`
after multiplication by the common energy factor. -/
theorem helium_ion_shift_ratios (c : ℝ) :
    32 * c = 8 * (4 * c) ∧
      32 * c = 24 * ((4 / 3) * c) ∧
      4 * c = 3 * ((4 / 3) * c) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals ring_nf

/-- No single ratio and no single common factor cancel the first-order
fractional shift on any two of the `1s`, `2s`, and `2p` levels of the ion.
The weights are the hydrogen weights `1`, `2`, and `6`. -/
theorem helium_ion_shift_obstruction {lam eps : ℚ} :
    (firstOrderCancel 1 0 lam eps → firstOrderCancel 2 0 lam eps → lam = 0 ∧ eps = 0) ∧
      (firstOrderCancel 1 0 lam eps → firstOrderCancel 2 1 lam eps →
        lam = 0 ∧ eps = 0) ∧
      (firstOrderCancel 2 0 lam eps → firstOrderCancel 2 1 lam eps →
        lam = 0 ∧ eps = 0) :=
  hydrogen_1s_2s_2p_shift_obstruction

/-- CODATA 2018 evaluation of the first-order He II shifts at `λ = α`.
`32 α³ m c²`, `4 α³ m c²`, and `(4/3) α³ m c²` are the `1s`, `2s`, and `2p`
shifts in joules per elementary charge. `2 α² m c²` is the infinite-mass
Coulomb term `4 Ry`. The Coulomb term lies strictly above the handbook
ionization `54.417760 eV`, and the Coulomb term minus the `1s` shift lies
strictly below it. -/
theorem helium_ion_first_order_bracket :
    let me : ℝ := 9.1093837015e-31
    let c : ℝ := 299792458
    let α : ℝ := 7.2973525693e-3
    let e : ℝ := 1.602176634e-19
    let shift1 : ℝ := 32 * α ^ 3 * me * c ^ 2 / e
    let shift2 : ℝ := 4 * α ^ 3 * me * c ^ 2 / e
    let shiftp : ℝ := (4 / 3) * α ^ 3 * me * c ^ 2 / e
    let coulomb : ℝ := 2 * α ^ 2 * me * c ^ 2 / e
    let shifted : ℝ := coulomb - shift1
    6.3542 < shift1 ∧ shift1 < 6.3543 ∧
      0.7942 < shift2 ∧ shift2 < 0.7943 ∧
      0.2647 < shiftp ∧ shiftp < 0.2648 ∧
      54.4227 < coulomb ∧ coulomb < 54.4228 ∧
      48.0684 < shifted ∧ shifted < 48.0685 ∧
      (54.417760 : ℝ) < coulomb ∧
      0.0050 < coulomb - 54.417760 ∧
      coulomb - 54.417760 < 0.0051 ∧
      shifted < 54.417760 ∧
      6.349 < 54.417760 - shifted ∧
      54.417760 - shifted < 6.350 := by
  dsimp only
  norm_num

/-! ### Foundational revision: kinetic exclusion, screened singlet, and He II bounds -/

/-- Kinetic-to-groove energy ratio for nuclear charge `Z > 0`:
localizing an electron to scale `ℓ_E` carries kinetic energy `T = ℏ² / (2 m_e ℓ_E²)`,
whereas the signed single-pair groove depth is `|V_groove^(Z)| = Z k e² / (4 ℓ_E)`.
With `a₀ = ℏ² / (m_e k e²)`, the exact ratio is `2 a₀ / (Z ℓ_E)`, which at `Z = 2`
simplifies to `a₀ / ℓ_E`. For every `0 < ℓ_E < a₀`, the kinetic cost strictly exceeds
the groove depth, excluding the classical point-charge diameter as a quantum bound state. -/
theorem helium_kinetic_to_groove_ratio {ℏ me ke2 lE a0 Z : ℝ}
    (hme : 0 < me) (hke : 0 < ke2) (hlE : 0 < lE) (hZ : 0 < Z)
    (ha0 : a0 = ℏ ^ 2 / (me * ke2)) :
    (ℏ ^ 2 / (2 * me * lE ^ 2)) / (Z * ke2 / (4 * lE)) = 2 * a0 / (Z * lE) ∧
      (Z = 2 → (ℏ ^ 2 / (2 * me * lE ^ 2)) / (Z * ke2 / (4 * lE)) = a0 / lE) := by
  rw [ha0]
  constructor
  · field_simp [hme.ne', hke.ne', hlE.ne', hZ.ne']
    ring
  · intro hZ2
    rw [hZ2]
    field_simp [hme.ne', hke.ne', hlE.ne']
    ring

/-- Exact completing-the-square minimum of the one-parameter screened monopole singlet
energy functional `E(ζ) = ζ² - 2 Z ζ + (5 / 8) ζ` (in Hartree units) for two electrons
in the symmetric spatial amplitude `exp(-ζ (r₁ + r₂) / a₀)`. The unique global minimum
stands at `ζ_* = Z - 5 / 16` with energy `-(Z - 5 / 16)²`. At `Z = 2`, `ζ_* = 27 / 16`
and `E(27 / 16) = -729 / 256` Hartree. -/
theorem helium_screened_singlet_variational_min (Z ζ : ℝ) :
    ζ ^ 2 - 2 * Z * ζ + (5 / 8 : ℝ) * ζ =
      (ζ - (Z - 5 / 16)) ^ 2 - (Z - 5 / 16) ^ 2 ∧
    -(Z - 5 / 16) ^ 2 ≤ ζ ^ 2 - 2 * Z * ζ + (5 / 8 : ℝ) * ζ ∧
    ((2 : ℝ) - 5 / 16 = 27 / 16 ∧ -((2 : ℝ) - 5 / 16) ^ 2 = -(729 / 256)) := by
  refine ⟨by ring, ?_, by norm_num⟩
  have hsq : 0 ≤ (ζ - (Z - 5 / 16)) ^ 2 := sq_nonneg _
  linarith [show ζ ^ 2 - 2 * Z * ζ + (5 / 8 : ℝ) * ζ =
      (ζ - (Z - 5 / 16)) ^ 2 - (Z - 5 / 16) ^ 2 by ring]

/-- CODATA 2018 spectroscopic brackets for the revised helium account (`⁴He` nuclear mass
`m_α = 6.6446573357 × 10⁻²⁷ kg`):
- Reduced-mass He II ground energy `4 Ry_He` lies strictly in `(54.4152, 54.4154) eV`
  (within `2.5 meV` of NIST `54.417760 eV`, the remainder being relativistic + Lamb shift).
- Screened monopole singlet binding `(729/256) Ha_He` lies strictly in `(77.47, 77.48) eV`
  (within `2%` of the NIST sum `79.005147 eV`).
- First-order He II `2s–2p` splitting `(16/3) Ry_He λ` exceeds `9000×` the observed
  `58.07 μeV` He II Lamb shift at `λ = α` (`ℓ_C`) and exceeds `66×` it at `λ = α²` (`r_cl`),
  while staying strictly below `10⁻²³ eV` at `λ_Q < 2.62 × 10⁻²⁶` (`ℓ_Q`). -/
theorem helium_revised_spectroscopic_brackets :
    let me : ℝ := 9.1093837015e-31
    let mα : ℝ := 6.6446573357e-27
    let c : ℝ := 299792458
    let α : ℝ := 7.2973525693e-3
    let e : ℝ := 1.602176634e-19
    let HaHe : ℝ := (α ^ 2 * me * c ^ 2 / e) / (1 + me / mα)
    let RyHe : ℝ := HaHe / 2
    let HeII : ℝ := 4 * RyHe
    let Evar : ℝ := (729 / 256 : ℝ) * HaHe
    54.4152 < HeII ∧ HeII < 54.4154 ∧
      77.47 < Evar ∧ Evar < 77.48 ∧
      9000 * 58.07e-6 < (16 / 3 : ℝ) * RyHe * α ∧
      66 * 58.07e-6 < (16 / 3 : ℝ) * RyHe * α ^ 2 ∧
      (16 / 3 : ℝ) * RyHe * 2.62e-26 < 1e-23 := by
  dsimp only
  norm_num

end DoubleSpacetimeTheory
