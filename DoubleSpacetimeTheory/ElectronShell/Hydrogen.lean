import DoubleSpacetimeTheory.ElectronShell.ForceAndGroove

/-!
# Neutral hydrogen: virial defect and the trial well

This module specializes the signed electron-shell channel to one proton and one
electron. On the whole outer positive-time well it records three facts used by
`papers/atoms/dst-hydrogen.tex`:

1. **Strict energy ordering.** At every radius `r > r_{E,0}^null`,
   `0 < κ(β_E(r)) k e² / r < -V_E(r) < k e² / (4 ℓ_E)`.
   The middle gap is the virial defect
   `Δ(r) = -V_E(r) - r V_E'(r) = -V_E(r) - κ(β_E(r)) k e² / r`.
2. **Weak-field opening of the defect.** The coefficients
   `2`, `-28/5`, `339/35` are the degree-3 truncation of `v(U) - κ(U)`,
   already recorded in `weak_field_series_exact`.
3. **Global trial minimum.** For the exponential whose decay balances at a
   prescribed outer-well seat `r_*`, the spatially varying trial function
   `W(r) = V_E(r) + κ(β_E(r_*)) k e² / r` decreases strictly up to `r_*`,
   increases strictly beyond it, and tends to `0` at infinity. The rise from
   the minimum to that asymptote equals `Δ(r_*)`.
-/

open Real Filter Topology

namespace DoubleSpacetimeTheory

/-- Angle function whose strict increase is the cubic gap
`sin β (1 + cos² β) > 2 β cos³ β` on `(0, π/2)`. -/
private noncomputable def virialAux (s : ℝ) : ℝ :=
  (sin s / cos s) * (1 + (cos s)⁻¹ * (cos s)⁻¹) - 2 * s

private lemma hasDerivAt_virialAux {t : ℝ} (ht0 : 0 < t) (ht1 : t < π / 2) :
    HasDerivAt virialAux ((3 - cos t ^ 2 - 2 * cos t ^ 4) / cos t ^ 4) t := by
  have hcos_pos : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ht1⟩
  have hcos_ne : cos t ≠ 0 := hcos_pos.ne'
  have hquot : HasDerivAt (fun s => sin s / cos s) (1 / cos t ^ 2) t := by
    refine ((hasDerivAt_sin t).div (hasDerivAt_cos t) hcos_ne).congr_deriv ?_
    have hsc : sin t ^ 2 + cos t ^ 2 = 1 := sin_sq_add_cos_sq t
    field_simp [hcos_ne]
    nlinarith [hsc]
  have hinv : HasDerivAt (fun s => (cos s)⁻¹) (sin t / cos t ^ 2) t := by
    refine ((hasDerivAt_cos t).inv hcos_ne).congr_deriv (by ring)
  have hsec : HasDerivAt (fun s => (cos s)⁻¹ * (cos s)⁻¹) (2 * sin t / cos t ^ 3) t := by
    refine (hinv.mul hinv).congr_deriv ?_
    field_simp [hcos_ne]
    ring
  have hone : HasDerivAt (fun s => 1 + (cos s)⁻¹ * (cos s)⁻¹) (2 * sin t / cos t ^ 3) t := by
    refine ((hasDerivAt_const t (1 : ℝ)).add hsec).congr_deriv (by ring)
  have hprod : HasDerivAt
      (fun s => (sin s / cos s) * (1 + (cos s)⁻¹ * (cos s)⁻¹))
      ((3 - cos t ^ 2) / cos t ^ 4) t := by
    refine (hquot.mul hone).congr_deriv ?_
    have hsc : sin t ^ 2 + cos t ^ 2 = 1 := sin_sq_add_cos_sq t
    field_simp [hcos_ne]
    nlinarith [hsc]
  have hlin : HasDerivAt (fun s => 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  have hsub := hprod.sub hlin
  convert hsub using 1
  · ext s
    simp [virialAux, Pi.sub_apply]
  · field_simp [hcos_ne]

/-- On `(0, π/2)`, `sin β (1 + cos² β) > 2 β cos³ β`. -/
private lemma virial_cubic_gap {β : ℝ} (h0 : 0 < β) (hhi : β < π / 2) :
    2 * β * cos β ^ 3 < sin β * (1 + cos β ^ 2) := by
  have hcont : ContinuousOn virialAux (Set.Icc 0 β) := by
    have hcos_ne : ∀ s ∈ Set.Icc (0 : ℝ) β, cos s ≠ 0 := by
      intro s hs
      exact (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hs.1], lt_of_le_of_lt hs.2 hhi⟩).ne'
    have hdiv : ContinuousOn (fun s => sin s / cos s) (Set.Icc 0 β) :=
      continuous_sin.continuousOn.div continuous_cos.continuousOn hcos_ne
    have hinv : ContinuousOn (fun s => (cos s)⁻¹) (Set.Icc 0 β) :=
      continuous_cos.continuousOn.inv₀ hcos_ne
    have hsec : ContinuousOn (fun s => (cos s)⁻¹ * (cos s)⁻¹) (Set.Icc 0 β) :=
      hinv.mul hinv
    have hone : ContinuousOn (fun s => 1 + (cos s)⁻¹ * (cos s)⁻¹) (Set.Icc 0 β) :=
      continuousOn_const.add hsec
    have hmul : ContinuousOn (fun s => (sin s / cos s) * (1 + (cos s)⁻¹ * (cos s)⁻¹))
        (Set.Icc 0 β) := hdiv.mul hone
    have hlin : ContinuousOn (fun s => 2 * s) (Set.Icc 0 β) :=
      continuousOn_const.mul continuousOn_id
    exact hmul.sub hlin |>.congr fun s _ => by simp [virialAux]
  have hmono : StrictMonoOn virialAux (Set.Icc 0 β) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 β) hcont ?_
    intro s hs
    rw [interior_Icc] at hs
    have hs0 : 0 < s := hs.1
    have hsβ : s < β := hs.2
    rw [(hasDerivAt_virialAux hs0 (lt_trans hsβ hhi)).deriv]
    have hsin : 0 < sin s := sin_pos_of_pos_of_lt_pi hs0 (by linarith [hsβ, hhi, pi_pos])
    have hcos : 0 < cos s := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], lt_trans hsβ hhi⟩
    have hsq : sin s ^ 2 = 1 - cos s ^ 2 := by
      have := sin_sq_add_cos_sq s
      linarith
    have hnum : 0 < 3 - cos s ^ 2 - 2 * cos s ^ 4 := by
      rw [show 3 - cos s ^ 2 - 2 * cos s ^ 4 = (2 * cos s ^ 2 + 3) * sin s ^ 2 by
        rw [hsq]; ring]
      positivity
    exact div_pos hnum (pow_pos hcos 4)
  have h0ψ : virialAux 0 = 0 := by simp [virialAux, sin_zero, cos_zero]
  have hψ : 0 < virialAux β := by
    have hlt := hmono (Set.left_mem_Icc.mpr h0.le) (Set.right_mem_Icc.mpr h0.le) h0
    simpa [h0ψ] using hlt
  have hcos : 0 < cos β := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hhi⟩
  have hid : cos β ^ 3 * virialAux β =
      sin β * (1 + cos β ^ 2) - 2 * β * cos β ^ 3 := by
    unfold virialAux
    field_simp [hcos.ne']
    ring
  have hpos : 0 < cos β ^ 3 * virialAux β := mul_pos (pow_pos hcos 3) hψ
  linarith

/-- On the open first positive-time angle interval,
`(1 - cos⁴ β) / 4 > κ(β) sinh²(β / √2)`. -/
private lemma coulombFactor_gt_kappa {β : ℝ} (h0 : 0 < β) (hhi : β < π / 2) :
    releaseFactor β * fieldPotential β < (1 - cos β ^ 4) / 4 := by
  have hθ : 0 < β / √2 := div_pos h0 sqrt_two_pos
  have htanh : tanh (β / √2) < β / √2 := by
    rw [tanh_eq_sinh_div_cosh, div_lt_iff₀ (cosh_pos _)]
    exact sinh_lt_mul_cosh hθ
  have hsin : 0 < sin β := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hcos : 0 < cos β := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hhi⟩
  have hgap := virial_cubic_gap h0 hhi
  have h4sqrt : (4 : ℝ) / √2 = 2 * √2 := by
    have hsq : (√2 : ℝ) * √2 = 2 := mul_self_sqrt (by norm_num)
    field_simp [sqrt_two_ne_zero]
    nlinarith [hsq]
  have hchain :
      4 * cos β ^ 3 * tanh (β / √2) < √2 * (sin β * (1 + cos β ^ 2)) := by
    calc
      4 * cos β ^ 3 * tanh (β / √2)
          < 4 * cos β ^ 3 * (β / √2) :=
            mul_lt_mul_of_pos_left htanh (by positivity)
      _ = (4 / √2) * β * cos β ^ 3 := by ring
      _ = (2 * √2) * β * cos β ^ 3 := by rw [h4sqrt]
      _ = √2 * (2 * β * cos β ^ 3) := by ring
      _ < √2 * (sin β * (1 + cos β ^ 2)) :=
            mul_lt_mul_of_pos_left hgap sqrt_two_pos
  have hcoeff : 0 < sin β / (4 * √2) := by positivity
  have hscaled := mul_lt_mul_of_pos_left hchain hcoeff
  have hL : sin β / (4 * √2) * (4 * cos β ^ 3 * tanh (β / √2)) =
      cos β ^ 3 * sin β * tanh (β / √2) / √2 := by
    field_simp [sqrt_two_ne_zero]
  have hR : sin β / (4 * √2) * (√2 * (sin β * (1 + cos β ^ 2))) =
      sin β ^ 2 * (1 + cos β ^ 2) / 4 := by
    field_simp [sqrt_two_ne_zero]
  have hnum : (1 - cos β ^ 4) / 4 = sin β ^ 2 * (1 + cos β ^ 2) / 4 := by
    have hsq : sin β ^ 2 = 1 - cos β ^ 2 := by
      have := sin_sq_add_cos_sq β
      linarith
    calc
      (1 - cos β ^ 4) / 4
          = ((1 - cos β ^ 2) * (1 + cos β ^ 2)) / 4 := by ring
      _ = (sin β ^ 2 * (1 + cos β ^ 2)) / 4 := by rw [hsq]
  have hκ : releaseFactor β * fieldPotential β =
      cos β ^ 3 * sin β * tanh (β / √2) / √2 := by
    unfold releaseFactor fieldPotential
    rw [sin_two_mul, tanh_eq_sinh_div_cosh]
    have hdouble : sinh (√2 * β) = 2 * sinh (β / √2) * cosh (β / √2) := by
      have harg : √2 * β = 2 * (β / √2) := by
        have hsq : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
        field_simp [sqrt_two_ne_zero]
        exact hsq
      rw [harg, sinh_two_mul]
    rw [hdouble]
    have hsh : sinh (β / √2) ≠ 0 := (sinh_pos_iff.mpr hθ).ne'
    have hch : cosh (β / √2) ≠ 0 := (cosh_pos _).ne'
    field_simp [sqrt_two_ne_zero, hsh, hch]
  rw [hL, hR, ← hnum, ← hκ] at hscaled
  exact hscaled

/-! ### Ordering of the three static energies -/

/-- At every radius of the outer positive-time well the local force scale, the
static work, and the groove depth are strictly ordered:
`0 < κ(β(r)) k e² / r < -V_E(r) < k e² / (4 ℓ)`. -/
theorem hydrogen_energy_ordering {k_e2 ℓ r : ℝ}
    (hke2 : 0 < k_e2) (hℓ : 0 < ℓ) (hr : channelNullRadius ℓ 0 < r) :
    let κ := releaseFactor (channelBeta ℓ r)
    let V := channelPotential (-k_e2) ℓ r
    0 < κ * k_e2 / r ∧ κ * k_e2 / r < -V ∧ -V < k_e2 / (4 * ℓ) := by
  intro κ V
  have hr0 : 0 < channelNullRadius ℓ 0 := channelNullRadius_pos hℓ 0
  have hr_pos : 0 < r := lt_trans hr0 hr
  have hβ0 : 0 < channelBeta ℓ r := channelBeta_pos_of_pos hℓ hr_pos
  have hβ1 : channelBeta ℓ r < π / 2 := channelBeta_lt_pi_div_two hℓ hr
  have hκ : 0 < κ := releaseFactor_pos_outer hβ0 hβ1
  have hU : fieldPotential (channelBeta ℓ r) = ℓ / r := by
    unfold channelBeta
    exact fieldPotential_fieldAngle (div_pos hℓ hr_pos).le
  have hcos : 0 < cos (channelBeta ℓ r) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hβ1⟩
  have hforce_pos : 0 < κ * k_e2 / r := by positivity
  have hV : -V = (k_e2 / (4 * ℓ)) * (1 - cos (channelBeta ℓ r) ^ 4) := by
    unfold V channelPotential
    ring
  have hmid : κ * k_e2 / r < -V := by
    have hcmp := coulombFactor_gt_kappa hβ0 hβ1
    have hscale : κ * k_e2 / r = (k_e2 / ℓ) * (κ * fieldPotential (channelBeta ℓ r)) := by
      rw [hU]
      field_simp [hℓ.ne', hr_pos.ne']
    have hwork : -V = (k_e2 / ℓ) * ((1 - cos (channelBeta ℓ r) ^ 4) / 4) := by
      rw [hV]
      field_simp [hℓ.ne']
    rw [hscale, hwork]
    exact mul_lt_mul_of_pos_left hcmp (div_pos hke2 hℓ)
  have hgroove : -V < k_e2 / (4 * ℓ) := by
    rw [hV]
    have hlt : 1 - cos (channelBeta ℓ r) ^ 4 < 1 := by
      have : 0 < cos (channelBeta ℓ r) ^ 4 := pow_pos hcos 4
      linarith
    have hfac : 0 < k_e2 / (4 * ℓ) := by positivity
    calc
      (k_e2 / (4 * ℓ)) * (1 - cos (channelBeta ℓ r) ^ 4)
          < (k_e2 / (4 * ℓ)) * 1 := mul_lt_mul_of_pos_left hlt hfac
      _ = k_e2 / (4 * ℓ) := by ring
  exact ⟨hforce_pos, hmid, hgroove⟩

/-- The virial defect at an outer-well radius is the positive gap between the
static work and the local force scale, and it is strictly smaller than both. -/
theorem hydrogen_virial_defect_pos {k_e2 ℓ r : ℝ}
    (hke2 : 0 < k_e2) (hℓ : 0 < ℓ) (hr : channelNullRadius ℓ 0 < r) :
    let κ := releaseFactor (channelBeta ℓ r)
    let V := channelPotential (-k_e2) ℓ r
    let Δ := -V - κ * k_e2 / r
    0 < Δ ∧ Δ < -V ∧ -V < k_e2 / (4 * ℓ) := by
  intro κ V Δ
  obtain ⟨h0, hmid, hhi⟩ := hydrogen_energy_ordering hke2 hℓ hr
  exact ⟨by dsimp [Δ]; linarith, by dsimp [Δ]; linarith, hhi⟩

/-! ### The trial function and its global minimum -/

/-- Radial derivative of the spatially varying trial function
`W(r) = V_E(r) + κ_* k e² / r`. -/
lemma hasDerivAt_hydrogenTrial {k_e2 ℓ κs r : ℝ} (hℓ : 0 < ℓ) (hr : 0 < r) :
    HasDerivAt (fun t => channelPotential (-k_e2) ℓ t + κs * k_e2 / t)
      (k_e2 / r ^ 2 * (releaseFactor (channelBeta ℓ r) - κs)) r := by
  have hV := hasDerivAt_channelPotential (-k_e2) hℓ hr
  have hQ : HasDerivAt (fun t => κs * k_e2 * t⁻¹) (-(κs * k_e2) / r ^ 2) r := by
    refine ((hasDerivAt_inv hr.ne').const_mul (κs * k_e2)).congr_deriv ?_
    field_simp [hr.ne']
  have hsum := hV.add hQ
  convert hsum using 1
  · ext t
    simp [div_eq_mul_inv, mul_comm]
  · unfold channelForce
    field_simp [hr.ne']
    ring

lemma channelBeta_tendsto_zero (ℓ : ℝ) :
    Tendsto (channelBeta ℓ) atTop (nhds 0) := by
  have hU : Tendsto (fun r : ℝ => ℓ / r) atTop (nhds 0) := by
    have hraw : Tendsto (fun r : ℝ => ℓ * r⁻¹) atTop (nhds 0) := by
      simpa [mul_zero] using tendsto_inv_atTop_zero.const_mul ℓ
    exact hraw.congr fun r => (div_eq_mul_inv ℓ r).symm
  have hsqrt : Tendsto (fun r : ℝ => √(ℓ / r)) atTop (nhds 0) := by
    have h := (continuous_sqrt.tendsto (0 : ℝ)).comp hU
    rw [Real.sqrt_zero] at h
    exact h.congr fun _ => rfl
  have hars : Tendsto (fun r : ℝ => arsinh (√(ℓ / r))) atTop (nhds 0) := by
    have h := (continuous_arsinh.tendsto (0 : ℝ)).comp hsqrt
    rw [arsinh_zero] at h
    exact h.congr fun _ => rfl
  have hmul : Tendsto (fun r : ℝ => √2 * arsinh (√(ℓ / r))) atTop (nhds 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul hars
  exact hmul.congr fun _ => by unfold channelBeta fieldAngle; rfl

lemma channelPotential_tendsto_zero (k_pair ℓ : ℝ) :
    Tendsto (channelPotential k_pair ℓ) atTop (nhds 0) := by
  have hβ := channelBeta_tendsto_zero ℓ
  have hcos : Tendsto (fun r => cos (channelBeta ℓ r) ^ 4) atTop (nhds 1) := by
    have h := (((continuous_cos.tendsto (0 : ℝ)).comp hβ).pow 4)
    simp only [cos_zero, one_pow] at h
    exact h.congr fun _ => rfl
  have hsub : Tendsto (fun r => 1 - cos (channelBeta ℓ r) ^ 4) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hcos
  have hmul : Tendsto (fun r => (k_pair / (4 * ℓ)) * (1 - cos (channelBeta ℓ r) ^ 4))
      atTop (nhds 0) := by
    simpa [mul_zero] using hsub.const_mul (k_pair / (4 * ℓ))
  exact hmul.congr fun _ => by unfold channelPotential; ring

/-- For the decay that balances at an outer-well seat `r_*`, the trial function
`W(r) = V_E(r) + κ(β(r_*)) k e² / r` has a strict global minimum at `r_*` on the
outer well, tends to `0` at infinity, and rises from the minimum to that
asymptote by exactly the virial defect `Δ(r_*)`. The defect itself sits strictly
between `0` and the static work, which sits strictly below the groove depth. -/
theorem hydrogen_trial_minimum {k_e2 ℓ r_star : ℝ}
    (hke2 : 0 < k_e2) (hℓ : 0 < ℓ) (hr : channelNullRadius ℓ 0 < r_star) :
    let κs := releaseFactor (channelBeta ℓ r_star)
    let W := fun r => channelPotential (-k_e2) ℓ r + κs * k_e2 / r
    let Δ := -channelPotential (-k_e2) ℓ r_star - κs * k_e2 / r_star
    (0 < Δ ∧ Δ < -channelPotential (-k_e2) ℓ r_star ∧
      -channelPotential (-k_e2) ℓ r_star < k_e2 / (4 * ℓ)) ∧
    (∀ r, channelNullRadius ℓ 0 < r → r < r_star → W r_star < W r) ∧
    (∀ r, r_star < r → W r_star < W r) ∧
    Tendsto W atTop (nhds 0) ∧
    Tendsto (fun r => W r - W r_star) atTop (nhds Δ) := by
  intro κs W Δ
  have hr0 : 0 < channelNullRadius ℓ 0 := channelNullRadius_pos hℓ 0
  have hr_star_pos : 0 < r_star := lt_trans hr0 hr
  have hΔ : 0 < Δ ∧ Δ < -channelPotential (-k_e2) ℓ r_star ∧
      -channelPotential (-k_e2) ℓ r_star < k_e2 / (4 * ℓ) := by
    simpa [Δ, κs] using hydrogen_virial_defect_pos hke2 hℓ hr
  have hκmono := channelKappa_strictMonoOn hℓ
  have hcont_left : ContinuousOn W (Set.Icc (channelNullRadius ℓ 0) r_star) := by
    intro r hr_mem
    have hr_pos : 0 < r := lt_of_lt_of_le hr0 hr_mem.1
    exact (hasDerivAt_hydrogenTrial (κs := κs) hℓ hr_pos).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn W (Set.Icc (channelNullRadius ℓ 0) r_star) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont_left ?_
    intro r hr_int
    have hr_open : channelNullRadius ℓ 0 < r ∧ r < r_star := by
      simpa [interior_Icc] using hr_int
    have hr_pos : 0 < r := lt_trans hr0 hr_open.1
    rw [(hasDerivAt_hydrogenTrial (κs := κs) hℓ hr_pos).deriv]
    have hκlt : releaseFactor (channelBeta ℓ r) < κs :=
      hκmono (Set.mem_Ici.mpr hr_open.1.le) (Set.mem_Ici.mpr hr.le) hr_open.2
    exact mul_neg_of_pos_of_neg (div_pos hke2 (sq_pos_of_pos hr_pos)) (sub_neg.mpr hκlt)
  have hcont_right : ContinuousOn W (Set.Ici r_star) := by
    intro r hr_mem
    have hr_pos : 0 < r := lt_of_lt_of_le hr_star_pos hr_mem
    exact (hasDerivAt_hydrogenTrial (κs := κs) hℓ hr_pos).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn W (Set.Ici r_star) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) hcont_right ?_
    intro r hr_int
    have hr_gt : r_star < r := by simpa [interior_Ici] using hr_int
    have hr_pos : 0 < r := lt_trans hr_star_pos hr_gt
    rw [(hasDerivAt_hydrogenTrial (κs := κs) hℓ hr_pos).deriv]
    have hκgt : κs < releaseFactor (channelBeta ℓ r) :=
      hκmono (Set.mem_Ici.mpr hr.le) (Set.mem_Ici.mpr (lt_trans hr hr_gt).le) hr_gt
    exact mul_pos (div_pos hke2 (sq_pos_of_pos hr_pos)) (sub_pos.mpr hκgt)
  have hleft : ∀ r, channelNullRadius ℓ 0 < r → r < r_star → W r_star < W r := by
    intro r hr_gt hr_lt
    exact hanti ⟨hr_gt.le, hr_lt.le⟩ ⟨hr.le, le_rfl⟩ hr_lt
  have hright : ∀ r, r_star < r → W r_star < W r := by
    intro r hr_gt
    exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr_gt.le) hr_gt
  have hW : Tendsto W atTop (nhds 0) := by
    have hV := channelPotential_tendsto_zero (-k_e2) ℓ
    have hQ : Tendsto (fun r : ℝ => κs * k_e2 / r) atTop (nhds 0) := by
      have hraw : Tendsto (fun r : ℝ => κs * k_e2 * r⁻¹) atTop (nhds 0) := by
        simpa [mul_zero] using tendsto_inv_atTop_zero.const_mul (κs * k_e2)
      exact hraw.congr fun r => (div_eq_mul_inv (κs * k_e2) r).symm
    have hsum := hV.add hQ
    simpa [W, add_zero] using hsum
  have hrise : Tendsto (fun r => W r - W r_star) atTop (nhds Δ) := by
    have hsub := hW.sub (tendsto_const_nhds (x := W r_star))
    have hΔeq : 0 - W r_star = Δ := by
      simp only [W, Δ]
      ring
    simpa [hΔeq] using hsub
  exact ⟨hΔ, hleft, hright, hW, hrise⟩

end DoubleSpacetimeTheory
