import DoubleSpacetimeTheory.ElectronShell.ForceAndGroove
import DoubleSpacetimeTheory.Quantum.Entanglement
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Neutral hydrogen: virial defect and the trial well

This module specializes the signed electron-shell channel to one proton and one
electron. On the whole outer positive-time well it records six facts used by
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
4. **Shallower than Coulomb.** On the same outer well,
   `-k e² / r < V_E(r)`. The signed well binds less deeply than `-k e² / r`.
5. **No single scale cancels the first-order line shift.** `firstOrderCancel`
   is the condition that one factor `ε` absorb the fractional correction
   `4 λ / (n (ℓ + 1/2))` at a single level. `levelWeight` is the weight
   `n (2 ℓ + 1)`. Two levels of unequal weight force `λ = 0` and `ε = 0`.
   The weights of `1s`, `2s`, and `2p` are `1`, `2`, and `6`.
6. **Monopole response.** A half-turn about any coordinate axis is the diagonal
   of signs `+1` on that axis and `-1` on the other two, and every such matrix
   is a rotation. The half-turns about the first and third axes are the cases
   used in the paper. The only vector fixed by both is zero, so every spatial
   vector locked to the monopole vanishes. `(σ · a)² = |a|² I`, every
   eigenvalue of `σ · a` has that square, and both signs are attained on a
   coordinate axis. The cyclic frequency of the resulting interval `2 μ_B |B|`,
   per tesla, lies strictly between `27.992486 GHz` and `27.992496 GHz` at the
   CODATA 2018 electron mass.
-/

open Real Filter Topology Matrix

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

/-! ### The signed well is strictly shallower than Coulomb -/

/-- A continuous function that vanishes at `0` and has positive derivative on `(0, y)`
is positive at `y`. -/
private lemma pos_of_strictMono_from_zero {g : ℝ → ℝ} {y : ℝ} (hy : 0 < y)
    (hcont : ContinuousOn g (Set.Icc 0 y))
    (hderiv : ∀ t, 0 < t → t < y → 0 < deriv g t) (h0 : g 0 = 0) : 0 < g y := by
  have hmono : StrictMonoOn g (Set.Icc 0 y) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 y) hcont fun t ht => by
      rw [interior_Icc] at ht
      exact hderiv t ht.1 ht.2
  have hlt := hmono (Set.left_mem_Icc.mpr hy.le) (Set.right_mem_Icc.mpr hy.le) hy
  simpa [h0] using hlt

private lemma hasDerivAt_sinh_sub_id (t : ℝ) :
    HasDerivAt (fun s => sinh s - s) (cosh t - 1) t := by
  have h := (hasDerivAt_sinh t).sub (hasDerivAt_id t)
  have hfun : (fun s => sinh s - s) = sinh - id := by
    funext s
    rfl
  rw [hfun]
  simpa using h

private lemma hasDerivAt_sq_div_two (t : ℝ) :
    HasDerivAt (fun s => s ^ 2 / 2) t t := by
  have h := (hasDerivAt_pow 2 t).div_const 2
  simpa using h.congr_deriv (by ring)

private lemma hasDerivAt_cube_div_six (t : ℝ) :
    HasDerivAt (fun s => s ^ 3 / 6) (t ^ 2 / 2) t := by
  have h := (hasDerivAt_pow 3 t).div_const 6
  simpa using h.congr_deriv (by ring)

private lemma hasDerivAt_cosh_minus_sq (t : ℝ) :
    HasDerivAt (fun s => cosh s - 1 - s ^ 2 / 2) (sinh t - t) t := by
  have h := ((hasDerivAt_cosh t).sub (hasDerivAt_const t (1 : ℝ))).sub (hasDerivAt_sq_div_two t)
  convert h using 1
  ring

private lemma hasDerivAt_sinh_cubic (t : ℝ) :
    HasDerivAt (fun s => sinh s - s - s ^ 3 / 6) (cosh t - 1 - t ^ 2 / 2) t := by
  have h := (hasDerivAt_sinh_sub_id t).sub (hasDerivAt_cube_div_six t)
  convert h using 1

private lemma hasDerivAt_cos_plus_sq (t : ℝ) :
    HasDerivAt (fun s => cos s - 1 + s ^ 2 / 2) (-sin t + t) t := by
  have hcos := (hasDerivAt_cos t).sub (hasDerivAt_const t (1 : ℝ))
  have h := hcos.add (hasDerivAt_sq_div_two t)
  convert h using 1
  ring

/-- `sinh y > y` for `y > 0`. -/
private lemma sinh_gt_id {y : ℝ} (hy : 0 < y) : y < sinh y := by
  have hpos : 0 < sinh y - y :=
    pos_of_strictMono_from_zero (g := fun t => sinh t - t) hy
      (continuous_sinh.continuousOn.sub continuousOn_id)
      (fun t ht _ => by
        rw [(hasDerivAt_sinh_sub_id t).deriv]
        exact sub_pos.mpr ((one_lt_cosh).mpr ht.ne'))
      (by simp [sinh_zero])
  linarith

/-- `cosh y > 1 + y²/2` for `y > 0`. -/
private lemma cosh_gt_one_add_sq {y : ℝ} (hy : 0 < y) : 1 + y ^ 2 / 2 < cosh y := by
  have hpos : 0 < cosh y - 1 - y ^ 2 / 2 :=
    pos_of_strictMono_from_zero (g := fun t => cosh t - 1 - t ^ 2 / 2) hy
      ((continuous_cosh.continuousOn.sub continuousOn_const).sub
        ((continuous_pow 2).continuousOn.div_const 2))
      (fun t ht _ => by
        rw [(hasDerivAt_cosh_minus_sq t).deriv]
        exact sub_pos.mpr (sinh_gt_id ht))
      (by simp [cosh_zero])
  linarith

/-- The cubic Taylor lower bound `sinh y > y + y³/6` for `y > 0`. -/
private lemma sinh_gt_taylor_cubic {y : ℝ} (hy : 0 < y) : y + y ^ 3 / 6 < sinh y := by
  have hpos : 0 < sinh y - y - y ^ 3 / 6 :=
    pos_of_strictMono_from_zero (g := fun t => sinh t - t - t ^ 3 / 6) hy
      ((continuous_sinh.continuousOn.sub continuousOn_id).sub
        ((continuous_pow 3).continuousOn.div_const 6))
      (fun t ht _ => by
        rw [(hasDerivAt_sinh_cubic t).deriv]
        linarith [cosh_gt_one_add_sq ht])
      (by simp [sinh_zero])
  linarith

/-- `cos θ > 1 - θ²/2` for `θ > 0`. -/
private lemma cos_gt_one_sub_sq {θ : ℝ} (hθ : 0 < θ) : 1 - θ ^ 2 / 2 < cos θ := by
  have hpos : 0 < cos θ - 1 + θ ^ 2 / 2 :=
    pos_of_strictMono_from_zero (g := fun t => cos t - 1 + t ^ 2 / 2) hθ
      ((continuous_cos.continuousOn.sub continuousOn_const).add
        ((continuous_pow 2).continuousOn.div_const 2))
      (fun t ht _ => by
        rw [(hasDerivAt_cos_plus_sq t).deriv]
        linarith [sin_lt ht])
      (by simp [cos_zero])
  linarith

/-- On `(0, 1/4]` the polynomial gap between the cubic hyperbolic bound and the
quartic cosine bound is positive. -/
private lemma coulomb_poly_gap {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1 / 4) :
    0 < (22 / 3) * z ^ 2 - (35 / 9) * z ^ 3 + z ^ 4 := by
  have hfac : (22 / 3) * z ^ 2 - (35 / 9) * z ^ 3 + z ^ 4
      = z ^ 2 * ((22 / 3) - (35 / 9) * z + z ^ 2) := by ring
  rw [hfac]
  have hz2 : 0 < z ^ 2 := pow_pos hz 2
  have hquad : 0 < 22 / 3 - (35 / 9) * z + z ^ 2 := by
    have hclear : (9 : ℝ) * (22 / 3 - (35 / 9) * z + z ^ 2)
        = 66 - 35 * z + 9 * z ^ 2 := by ring
    have hlow : 0 < 66 - 35 * (1 / 4 : ℝ) := by norm_num
    have hge : 66 - 35 * (1 / 4 : ℝ) ≤ 66 - 35 * z + 9 * z ^ 2 := by
      have hz2_nonneg : 0 ≤ z ^ 2 := sq_nonneg z
      nlinarith
    have hprod : 0 < 9 * (22 / 3 - (35 / 9) * z + z ^ 2) := by
      rw [hclear]
      linarith
    exact (mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 9)).mp hprod
  exact mul_pos hz2 hquad

/-- For `0 < x ≤ 1/2`, the quartic cosine bound sits below the cubic hyperbolic bound. -/
private lemma one_sub_cos_pow_lt_four_sinh_sq_small {x : ℝ} (hx : 0 < x) (hxle : x ≤ 1 / 2) :
    1 - cos (√2 * x) ^ 4 < 4 * sinh x ^ 2 := by
  have hθ : 0 < √2 * x := mul_pos sqrt_two_pos hx
  have hcos_base : 1 - x ^ 2 < cos (√2 * x) := by
    have hcos := cos_gt_one_sub_sq hθ
    have hsq : (√2 * x) ^ 2 / 2 = x ^ 2 := by
      rw [mul_pow, sqrt_two_sq]
      ring
    simpa [hsq] using hcos
  have hone : 0 < 1 - x ^ 2 := by nlinarith [sq_nonneg x, hxle]
  have hpow : (1 - x ^ 2) ^ 4 < cos (√2 * x) ^ 4 :=
    pow_lt_pow_left₀ hcos_base hone.le (by decide : (4 : ℕ) ≠ 0)
  have hupper : 1 - cos (√2 * x) ^ 4 < 1 - (1 - x ^ 2) ^ 4 := by linarith
  have hlower : x + x ^ 3 / 6 < sinh x := sinh_gt_taylor_cubic hx
  have hlow_pos : 0 < x + x ^ 3 / 6 := by positivity
  have hsinh_pos : 0 < sinh x := (sinh_pos_iff).mpr hx
  have hsq : (x + x ^ 3 / 6) ^ 2 < sinh x ^ 2 :=
    (sq_lt_sq₀ hlow_pos.le hsinh_pos.le).mpr hlower
  have h4 : 4 * (x + x ^ 3 / 6) ^ 2 < 4 * sinh x ^ 2 :=
    mul_lt_mul_of_pos_left hsq (by norm_num)
  have hpoly : 1 - (1 - x ^ 2) ^ 4 < 4 * (x + x ^ 3 / 6) ^ 2 := by
    have hgap : 0 < 4 * (x + x ^ 3 / 6) ^ 2 - (1 - (1 - x ^ 2) ^ 4) := by
      have hid : 4 * (x + x ^ 3 / 6) ^ 2 - (1 - (1 - x ^ 2) ^ 4)
          = (22 / 3) * x ^ 4 - (35 / 9) * x ^ 6 + x ^ 8 := by ring
      rw [hid]
      have hz : 0 < x ^ 2 := pow_pos hx 2
      have hz1 : x ^ 2 ≤ 1 / 4 := by nlinarith
      have hpoly_z := coulomb_poly_gap hz hz1
      have hrewrite : (22 / 3) * (x ^ 2) ^ 2 - (35 / 9) * (x ^ 2) ^ 3 + (x ^ 2) ^ 4
          = (22 / 3) * x ^ 4 - (35 / 9) * x ^ 6 + x ^ 8 := by ring
      rw [← hrewrite]
      exact hpoly_z
    linarith
  linarith

/-- For `x > 1/2`, `1 - cos⁴(√2 x) ≤ 1` sits below `4 sinh² x` by the cubic bound at `1/2`. -/
private lemma one_sub_cos_pow_lt_four_sinh_sq_large {x : ℝ} (hx : 1 / 2 < x) :
    1 - cos (√2 * x) ^ 4 < 4 * sinh x ^ 2 := by
  have hx0 : 0 < x := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hx
  have hhalf : (25 : ℝ) / 48 < sinh (1 / 2) := by
    have h := sinh_gt_taylor_cubic (by norm_num : (0 : ℝ) < 1 / 2)
    have heq : (1 : ℝ) / 2 + ((1 / 2) ^ 3) / 6 = 25 / 48 := by norm_num
    linarith
  have hsinh : 25 / 48 < sinh x := lt_trans hhalf (sinh_strictMono hx)
  have hsinh_pos : 0 < sinh x := (sinh_pos_iff).mpr hx0
  have hsq : (25 / 48) ^ 2 < sinh x ^ 2 :=
    (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 25 / 48) hsinh_pos.le).mpr hsinh
  have h4 : 4 * ((25 : ℝ) / 48) ^ 2 < 4 * sinh x ^ 2 :=
    mul_lt_mul_of_pos_left hsq (by norm_num)
  have hnum : (1 : ℝ) < 4 * (25 / 48) ^ 2 := by norm_num
  have hle : 1 - cos (√2 * x) ^ 4 ≤ 1 := by
    have hnn : 0 ≤ (cos (√2 * x) ^ 2) ^ 2 := sq_nonneg _
    have hid : cos (√2 * x) ^ 4 = (cos (√2 * x) ^ 2) ^ 2 := by ring
    linarith
  linarith

/-- For every `x > 0`, `4 sinh² x > 1 - cos⁴(√2 x)`. -/
private lemma one_sub_cos_pow_lt_four_sinh_sq {x : ℝ} (hx : 0 < x) :
    1 - cos (√2 * x) ^ 4 < 4 * sinh x ^ 2 := by
  by_cases hxle : x ≤ 1 / 2
  · exact one_sub_cos_pow_lt_four_sinh_sq_small hx hxle
  · exact one_sub_cos_pow_lt_four_sinh_sq_large (lt_of_not_ge hxle)

/-- On the outer positive-time well the signed potential is strictly shallower than
the attractive Coulomb potential: `-k e² / r < V_E(r) < 0`. The comparison is the
strict inequality `(1 - cos⁴ β) / (4 sinh²(β / √2)) < 1`. -/
theorem hydrogen_outer_shallower_than_coulomb {k_e2 ℓ r : ℝ}
    (hke2 : 0 < k_e2) (hℓ : 0 < ℓ) (hr : channelNullRadius ℓ 0 < r) :
    -k_e2 / r < channelPotential (-k_e2) ℓ r ∧ channelPotential (-k_e2) ℓ r < 0 := by
  have hr0 : 0 < channelNullRadius ℓ 0 := channelNullRadius_pos hℓ 0
  have hr_pos : 0 < r := lt_trans hr0 hr
  have hβ0 : 0 < channelBeta ℓ r := channelBeta_pos_of_pos hℓ hr_pos
  have hβ1 : channelBeta ℓ r < π / 2 := channelBeta_lt_pi_div_two hℓ hr
  set β := channelBeta ℓ r
  have hU : fieldPotential β = ℓ / r := by
    unfold β channelBeta
    exact fieldPotential_fieldAngle (div_pos hℓ hr_pos).le
  have hx : 0 < β / √2 := div_pos hβ0 sqrt_two_pos
  have hcmp : 1 - cos β ^ 4 < 4 * sinh (β / √2) ^ 2 := by
    have h := one_sub_cos_pow_lt_four_sinh_sq hx
    simpa [mul_div_cancel₀ β sqrt_two_ne_zero] using h
  have hcos_pos : 0 < cos β := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hβ1⟩
  have hone : 0 < 1 - cos β ^ 4 := by
    have hcos4 : 0 < cos β ^ 4 := pow_pos hcos_pos 4
    have hlt : cos β ^ 4 < 1 := by
      have hsq : cos β ^ 2 < 1 := by
        have hsin : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ0 (by linarith [pi_pos])
        have hsc : sin β ^ 2 + cos β ^ 2 = 1 := sin_sq_add_cos_sq β
        nlinarith [sq_nonneg (sin β)]
      have hcos2_pos : 0 < cos β ^ 2 := pow_pos hcos_pos 2
      nlinarith [sq_nonneg (cos β)]
    linarith
  have hmag : (k_e2 / (4 * ℓ)) * (1 - cos β ^ 4) < k_e2 / r := by
    have hcoe : 0 < k_e2 / (4 * ℓ) := by positivity
    have hstep : (k_e2 / (4 * ℓ)) * (1 - cos β ^ 4)
        < (k_e2 / (4 * ℓ)) * (4 * sinh (β / √2) ^ 2) :=
      mul_lt_mul_of_pos_left hcmp hcoe
    have hrewrite : (k_e2 / (4 * ℓ)) * (4 * sinh (β / √2) ^ 2)
        = (k_e2 / ℓ) * fieldPotential β := by
      unfold fieldPotential
      ring
    rw [hrewrite] at hstep
    rw [hU] at hstep
    have hid : (k_e2 / ℓ) * (ℓ / r) = k_e2 / r := by field_simp [hℓ.ne']
    simpa [hid] using hstep
  have hV : channelPotential (-k_e2) ℓ r = -((k_e2 / (4 * ℓ)) * (1 - cos β ^ 4)) := by
    unfold channelPotential β
    ring
  have hcoe : 0 < k_e2 / (4 * ℓ) := by positivity
  have hprod : 0 < (k_e2 / (4 * ℓ)) * (1 - cos β ^ 4) := mul_pos hcoe hone
  have hneg : channelPotential (-k_e2) ℓ r < 0 := by
    rw [hV]
    linarith
  have hshallow : -k_e2 / r < channelPotential (-k_e2) ℓ r := by
    rw [hV, neg_div]
    exact neg_lt_neg hmag
  exact ⟨hshallow, hneg⟩

/-! ### One length ratio and one overall factor -/

/-- Weight `n (2 ℓ + 1)` of the level `(n, ℓ)` in the cleared first-order condition. -/
abbrev levelWeight (n ℓ : ℕ) : ℕ := n * (2 * ℓ + 1)

/-- The condition that one common factor `ε` absorb the fractional shift
`4 λ / (n (ℓ + 1/2))` at the single level `(n, ℓ)`. -/
abbrev firstOrderCancel (n ℓ : ℕ) (lam eps : ℚ) : Prop :=
  eps / (n : ℚ) ^ 2 = 4 * lam / ((n : ℚ) ^ 3 * ((ℓ : ℚ) + 1 / 2))

/-- Clearing denominators in `firstOrderCancel`. -/
private lemma shift_equation_cleared {n ℓ : ℕ} {lam eps : ℚ} (hn : 0 < n) :
    firstOrderCancel n ℓ lam eps ↔ eps * (n : ℚ) * (2 * (ℓ : ℚ) + 1) = 8 * lam := by
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hw : (2 * (ℓ : ℚ) + 1) ≠ 0 := by
    have : (0 : ℚ) < 2 * (ℓ : ℚ) + 1 := by positivity
    exact this.ne'
  have hhalf : (ℓ : ℚ) + 1 / 2 = (2 * (ℓ : ℚ) + 1) / 2 := by ring
  unfold firstOrderCancel
  rw [hhalf]
  constructor
  · intro h
    field_simp [hn', hw] at h
    linarith
  · intro h
    field_simp [hn', hw]
    linarith

private lemma levelWeight_cast (n ℓ : ℕ) :
    (levelWeight n ℓ : ℚ) = (n : ℚ) * (2 * (ℓ : ℚ) + 1) := by
  unfold levelWeight
  push_cast
  ring

/-- A single ratio `λ` and a single factor `ε` cannot cancel the first-order
fractional shift on two levels whose weights `levelWeight` differ. The only
solution of the pair of conditions is the Coulomb limit `λ = 0`, `ε = 0`.
A reduced-mass factor is one such common `ε`: it moves every Coulomb term
`-Ry / n²` by the same fraction, while `4 λ / (n (ℓ + 1/2))` does not. -/
theorem no_uniform_factor_cancels_fractional_shift
    {n₁ ℓ₁ n₂ ℓ₂ : ℕ} {lam eps : ℚ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hw : levelWeight n₁ ℓ₁ ≠ levelWeight n₂ ℓ₂)
    (h₁ : firstOrderCancel n₁ ℓ₁ lam eps)
    (h₂ : firstOrderCancel n₂ ℓ₂ lam eps) :
    lam = 0 ∧ eps = 0 := by
  have h₁' : eps * (n₁ : ℚ) * (2 * (ℓ₁ : ℚ) + 1) = 8 * lam :=
    (shift_equation_cleared hn₁).mp h₁
  have h₂' : eps * (n₂ : ℚ) * (2 * (ℓ₂ : ℚ) + 1) = 8 * lam :=
    (shift_equation_cleared hn₂).mp h₂
  have h1m : eps * (levelWeight n₁ ℓ₁ : ℚ) = 8 * lam := by
    rw [levelWeight_cast, ← mul_assoc]
    exact h₁'
  have h2m : eps * (levelWeight n₂ ℓ₂ : ℚ) = 8 * lam := by
    rw [levelWeight_cast, ← mul_assoc]
    exact h₂'
  have hw' : (levelWeight n₁ ℓ₁ : ℚ) ≠ levelWeight n₂ ℓ₂ := by
    exact_mod_cast hw
  have hsub : eps * ((levelWeight n₁ ℓ₁ : ℚ) - (levelWeight n₂ ℓ₂ : ℚ)) = 0 := by
    calc
      eps * ((levelWeight n₁ ℓ₁ : ℚ) - (levelWeight n₂ ℓ₂ : ℚ))
          = eps * (levelWeight n₁ ℓ₁ : ℚ) - eps * (levelWeight n₂ ℓ₂ : ℚ) := by ring
      _ = 8 * lam - 8 * lam := by rw [h1m, h2m]
      _ = 0 := by ring
  have heps : eps = 0 := by
    rcases mul_eq_zero.mp hsub with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) hw'
  have hlam : lam = 0 := by
    rw [heps, zero_mul] at h1m
    linarith
  exact ⟨hlam, heps⟩

/-- The weights `n (2 ℓ + 1)` of `1s`, `2s`, and `2p` are `1`, `2`, and `6`. -/
theorem hydrogen_1s_2s_2p_weights :
    (levelWeight 1 0 = 1 ∧ levelWeight 2 0 = 2 ∧ levelWeight 2 1 = 6) ∧
    (levelWeight 1 0 ≠ levelWeight 2 0 ∧
      levelWeight 1 0 ≠ levelWeight 2 1 ∧
      levelWeight 2 0 ≠ levelWeight 2 1) := by
  decide

/-- No single `(λ, ε)` meets `firstOrderCancel` on any two of
`1s` `(n, ℓ) = (1, 0)`, `2s` `(2, 0)`, and `2p` `(2, 1)`. -/
theorem hydrogen_1s_2s_2p_shift_obstruction {lam eps : ℚ} :
    (firstOrderCancel 1 0 lam eps → firstOrderCancel 2 0 lam eps → lam = 0 ∧ eps = 0) ∧
    (firstOrderCancel 1 0 lam eps → firstOrderCancel 2 1 lam eps → lam = 0 ∧ eps = 0) ∧
    (firstOrderCancel 2 0 lam eps → firstOrderCancel 2 1 lam eps → lam = 0 ∧ eps = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h1 h2
    exact no_uniform_factor_cancels_fractional_shift (n₁ := 1) (ℓ₁ := 0) (n₂ := 2) (ℓ₂ := 0)
      (by decide) (by decide) (by decide) h1 h2
  · intro h1 h2
    exact no_uniform_factor_cancels_fractional_shift (n₁ := 1) (ℓ₁ := 0) (n₂ := 2) (ℓ₂ := 1)
      (by decide) (by decide) (by decide) h1 h2
  · intro h1 h2
    exact no_uniform_factor_cancels_fractional_shift (n₁ := 2) (ℓ₁ := 0) (n₂ := 2) (ℓ₂ := 1)
      (by decide) (by decide) (by decide) h1 h2

/-! ### Vectors locked to the monopole -/

/-- Signs of a half-turn about one coordinate axis: `+1` on that axis and `-1` on the other two.
Axis `0` is `(x, y, z) ↦ (x, -y, -z)`. Axis `2` is `(x, y, z) ↦ (-x, -y, z)`. -/
def halfTurnSigns (axis : Fin 3) : Fin 3 → ℝ :=
  fun i => if i = axis then 1 else -1

/-- The diagonal matrix of `halfTurnSigns`. -/
def monopoleHalfTurn (axis : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  diagonal (halfTurnSigns axis)

/-- Half-turn about the third axis, `(x, y, z) ↦ (-x, -y, z)`. -/
def halfTurnAxis3 : Matrix (Fin 3) (Fin 3) ℝ :=
  monopoleHalfTurn 2

/-- Half-turn about the first axis, `(x, y, z) ↦ (x, -y, -z)`. -/
def halfTurnAxis1 : Matrix (Fin 3) (Fin 3) ℝ :=
  monopoleHalfTurn 0

private lemma halfTurnSigns_sq (axis : Fin 3) (i : Fin 3) : halfTurnSigns axis i ^ 2 = 1 := by
  simp only [halfTurnSigns]
  split_ifs <;> norm_num

private lemma halfTurnSigns_prod (axis : Fin 3) :
    halfTurnSigns axis 0 * halfTurnSigns axis 1 * halfTurnSigns axis 2 = 1 := by
  fin_cases axis <;> simp [halfTurnSigns]

/-- A half-turn about any coordinate axis is a rotation: `Mᵀ M = 1` and `det M = 1`. -/
theorem monopoleHalfTurn_rotation (axis : Fin 3) :
    (monopoleHalfTurn axis).transpose * monopoleHalfTurn axis = 1 ∧
      (monopoleHalfTurn axis).det = 1 := by
  constructor
  · unfold monopoleHalfTurn
    rw [diagonal_transpose, diagonal_mul_diagonal]
    have hs : (fun i => halfTurnSigns axis i * halfTurnSigns axis i) = fun _ => (1 : ℝ) := by
      ext i
      simpa [sq] using halfTurnSigns_sq axis i
    rw [hs, diagonal_one]
  · unfold monopoleHalfTurn
    rw [det_diagonal, Fin.prod_univ_three]
    exact halfTurnSigns_prod axis

/-- Both monopole half-turns named in the hydrogen account are rotations. -/
theorem hydrogen_monopole_halfTurns_are_rotations :
    halfTurnAxis3.transpose * halfTurnAxis3 = 1 ∧ halfTurnAxis3.det = 1 ∧
      halfTurnAxis1.transpose * halfTurnAxis1 = 1 ∧ halfTurnAxis1.det = 1 := by
  unfold halfTurnAxis3 halfTurnAxis1
  exact ⟨(monopoleHalfTurn_rotation 2).1, (monopoleHalfTurn_rotation 2).2,
    (monopoleHalfTurn_rotation 0).1, (monopoleHalfTurn_rotation 0).2⟩

/-- A spatial vector fixed by both monopole half-turns is zero. The permanent
electric dipole, the orbital magnetic moment, and the electric-dipole amplitude
between two monopole seats are vectors of this kind. -/
theorem hydrogen_monopole_vector_vanishes (v : Fin 3 → ℝ)
    (h3 : halfTurnAxis3 *ᵥ v = v) (h1 : halfTurnAxis1 *ᵥ v = v) : v = 0 := by
  have h3' : ∀ i, halfTurnSigns 2 i * v i = v i := by
    intro i
    simpa [halfTurnAxis3, monopoleHalfTurn, mulVec_diagonal] using congrFun h3 i
  have h1' : ∀ i, halfTurnSigns 0 i * v i = v i := by
    intro i
    simpa [halfTurnAxis1, monopoleHalfTurn, mulVec_diagonal] using congrFun h1 i
  have hv0 : v 0 = 0 := by
    have h := h3' 0
    simp [halfTurnSigns] at h
    linarith
  have hv1 : v 1 = 0 := by
    have h := h3' 1
    simp [halfTurnSigns] at h
    linarith
  have hv2 : v 2 = 0 := by
    have h := h1' 2
    simp [halfTurnSigns] at h
    linarith
  ext i
  fin_cases i <;> simp [hv0, hv1, hv2]

/-! ### Spin interval of the occupied ray -/

/-- `(σ · a)² = |a|² I`. -/
theorem pauliDot_sq (a₁ a₂ a₃ : ℝ) :
    pauliDot a₁ a₂ a₃ * pauliDot a₁ a₂ a₃ =
      (↑(a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliDot, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply] <;>
    ring_nf <;> simp [Complex.I_sq]

/-- Every eigenvalue of `σ · a` squares to `|a|²`. -/
theorem pauliDot_eigenvalue_sq {a₁ a₂ a₃ : ℝ} {ev : ℂ} {v : Fin 2 → ℂ}
    (hv : v ≠ 0) (h : pauliDot a₁ a₂ a₃ *ᵥ v = ev • v) :
    ev ^ 2 = ↑(a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) := by
  set M := pauliDot a₁ a₂ a₃
  set s : ℂ := ↑(a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2)
  have hsq : M * M = s • (1 : Matrix (Fin 2) (Fin 2) ℂ) := pauliDot_sq a₁ a₂ a₃
  have hstep : (M * M) *ᵥ v = ev ^ 2 • v := by
    calc
      (M * M) *ᵥ v = M *ᵥ M *ᵥ v := (mulVec_mulVec v M M).symm
      _ = M *ᵥ (ev • v) := by rw [h]
      _ = ev • M *ᵥ v := by rw [mulVec_smul]
      _ = ev • ev • v := by rw [h]
      _ = (ev * ev) • v := by rw [smul_smul]
      _ = ev ^ 2 • v := by rw [pow_two]
  have hs : s • v = ev ^ 2 • v := by
    calc
      s • v = (s • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ v := by
        rw [smul_mulVec, one_mulVec]
      _ = (M * M) *ᵥ v := by rw [hsq]
      _ = ev ^ 2 • v := hstep
  have hdiff : (ev ^ 2 - s) • v = 0 := by
    rw [sub_smul, hs, sub_self]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hi0 : v i ≠ 0 := by simpa using hi
  have hcomp : (ev ^ 2 - s) * v i = 0 := by
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun hdiff i
  exact sub_eq_zero.mp (mul_right_cancel₀ hi0 (by simpa using hcomp))

/-- Along a coordinate axis both orientations are attained, and they differ by `2 B`. -/
theorem hydrogen_spin_axis_orientations (B : ℝ) :
    pauliDot 0 0 B *ᵥ ![1, 0] = (↑B : ℂ) • ![1, 0] ∧
      pauliDot 0 0 B *ᵥ ![0, 1] = (-↑B : ℂ) • ![0, 1] ∧
      (↑B : ℂ) - (-↑B : ℂ) = ↑(2 * B) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i <;>
      simp [pauliDot, mulVec, dotProduct, Fin.sum_univ_two]
  · ext i
    fin_cases i <;>
      simp [pauliDot, mulVec, dotProduct, Fin.sum_univ_two]
  · push_cast
    ring

/-- The cyclic frequency of the interval `2 μ_B |B|` is the cyclotron frequency
over `2 π`. With `μ_B = e ℏ / (2 m)` and `h = 2 π ℏ`,
`2 μ_B |B| / h = e |B| / (2 π m)` at `|B| = 1`. -/
theorem hydrogen_zeeman_frequency_eq (e ℏ m : ℝ) (hm : m ≠ 0) (hℏ : ℏ ≠ 0) :
    2 * (e * ℏ / (2 * m)) / (2 * π * ℏ) = e / (2 * π * m) := by
  field_simp [hm, hℏ]

/-- The quotient `e / (2 π m)` decreases as the stand-in for `π` increases. -/
private lemma zeeman_quot_anti {e m π₀ π₁ : ℝ}
    (he : 0 < e) (hm : 0 < m) (hπ₀ : 0 < π₀) (hπ : π₀ < π₁) :
    e / (2 * π₁ * m) < e / (2 * π₀ * m) := by
  have hden : 0 < 2 * π₀ * m := by positivity
  exact div_lt_div_of_pos_left he hden
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hπ (by norm_num)) hm)

/-- At the CODATA 2018 electron mass, the cyclic frequency per tesla of the
interval `2 μ_B |B|` lies strictly between `27.992486 GHz` and `27.992496 GHz`.
The quotient is `e / (2 π m_e)`. -/
theorem hydrogen_zeeman_frequency_bracket :
    let e : ℝ := 1.602176634e-19
    let me : ℝ := 9.1093837015e-31
    27.992486e9 < e / (2 * π * me) ∧ e / (2 * π * me) < 27.992496e9 := by
  intro e me
  have he : (0 : ℝ) < e := by norm_num
  have hme : (0 : ℝ) < me := by norm_num
  refine ⟨?_, ?_⟩
  · have hcmp := zeeman_quot_anti he hme pi_pos (pi_lt_d6 : π < 3.141593)
    have hrat : 27.992486e9 < e / (2 * 3.141593 * me) := by norm_num
    exact lt_trans hrat hcmp
  · have hπ₀ : (0 : ℝ) < 3.141592 := by norm_num
    have hcmp := zeeman_quot_anti he hme hπ₀ (pi_gt_d6 : 3.141592 < π)
    have hrat : e / (2 * 3.141592 * me) < 27.992496e9 := by norm_num
    exact lt_trans hcmp hrat

end DoubleSpacetimeTheory

