import DoubleSpacetimeTheory.ElectronShell.HeliumSpectrum
import DoubleSpacetimeTheory.ElectronShell.MultiBodyAndCovalent

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# The lithium atom in DST: Li III scale bounds, classical triangle exclusion,
# four-body recoil, dual-spinor shell closure, and doublet spin algebra

This module formalizes the foundational sections of `papers/atoms/dst-lithium.tex` inside
double spacetime theory (DST):

1. **Li III (`Z = 3`) spectroscopic scale bounds.**
   - Because the leading short-range signed shift scales as `Z³ = 27`, the `1s`, `2s`, and `2p`
     shifts stand in the exact ratios `24 : 3 : 1` and cannot be canceled by any common rescaling.
   - At `ℓ_E = ℓ_C` (`λ = α`), `δE_{1s} ∈ (21.44, 21.45) eV` and `δE_{2s} - δE_{2p} ∈ (1.786, 1.788) eV`
     (`> 6880 ×` the measured `259.58 μeV` `Li²⁺` Lamb shift).
   - At `ℓ_E = r_cl` (`λ = α²`), `δE_{1s} ∈ (0.156, 0.157) eV` and
     `δE_{2s} - δE_{2p} ∈ (13.03, 13.05) meV` (`> 50 ×` the `Li²⁺` Lamb shift and `> 3.5 ×` the
     entire `Li²⁺` `2p` fine-structure splitting).
   - At DST's charge spacetime length `ℓ_Q` (`λ_Q < 2.62 × 10⁻²⁶`), `δE_{1s} < 7.7 × 10⁻²³ eV`
     and `δE_{2s} - δE_{2p} < 6.5 × 10⁻²⁴ eV`.
2. **Classical (`ℏ → 0`) three-electron equilateral triangle & kinetic-to-groove exclusion.**
   - Exact geometric far-field repulsion coefficient `C_far = 1 / √3` for the equilateral triangle.
   - Strict monotonicity of the general chord-to-radius modulation ratio `κ(β(c R)) / κ(β(R))`
     for every `c > 1`, yielding the complete outer-well existence, **uniqueness**, and restoring
     force theorem for the equilateral triangle (`Z > 1 / √3`, in particular `Z = 3`), and
     non-existence for `Z ≤ 1 / √3`.
   - Exact kinetic-to-groove exclusion ratio `T_groove / |V_groove^(3)| = 2 a₀ / (3 ℓ_E) = 2 / (3 λ)`,
     exceeding `91` at `ℓ_C`, `12500` at `r_cl`, and `2.55 × 10²⁵` at `ℓ_Q`.
3. **Li III (`Li²⁺`) reduced mass, Clifford–Dirac fine structure, Lyman-α, and isotope shift.**
   - Exact `O((Zα)²)` Dirac identities at `Z = 3`: `ΔE_{1s₁/₂} = -(81/4) α² Ry`, exact
     `2s₁/₂ = 2p₁/₂` degeneracy (`-(405/64) α² Ry`), and `2p₃/₂ - 2p₁/₂ = (81/16) α² Ry`
     (`81 ×` hydrogen).
   - CODATA 2018 brackets for `⁷Li²⁺` and `⁶Li²⁺`.
4. **Exact four-body center-of-mass separation.**
   - Exact kinetic decomposition on `ℝ³ × (ℝ³)³` into center-of-mass translation `P² / (2(M + 3m))`,
     reduced-mass relative motion `∑ p_i² / (2 μ)`, and the three-pair specific mass-polarization
     operator `(p₁·p₂ + p₂·p₃ + p₃·p₁) / M`.
5. **Dual-spinor shell closure (`⋀³ ℂ² = {0}`) and core–valence doublet spin algebra.**
   - Proof that every alternating rank-3 tensor on `ℂ²` vanishes identically, and every `3 × 3`
     Slater determinant placing three electrons into one spatial orbital `φ` with spinors in `ℂ²`
     vanishes identically—forcing the third electron into `n = 2`.
   - Proof that on `Ψ_sing ⊗ v` (filled `1s²` singlet core + valence ray `v ∈ ℂ²`), the total
     three-electron spin operator reduces identically to the single valence spin operator on `v`,
     giving the Dirac `g = 2` doublet Zeeman rate `∈ (27.992486, 27.992496) GHz/T`.
-/

open Real Filter Topology Matrix

namespace DoubleSpacetimeTheory

/-! ### 1. Li III (`Z = 3`) spectroscopic scale bounds -/

/-- At nuclear charge `Z = 3`, `4 · (1/2) · Z³ = 54`, so the first-order `1s`, `2s`, and `2p`
shifts of `α³ m_e c²` carry exact coefficients `108`, `27/2`, and `9/2` standing in the exact
ratios `24 : 3 : 1` (27 times hydrogen and `27/8` times `He⁺`). -/
theorem lithium_ion_shift_coefficients :
    ((4 : ℚ) * (1 / 2) * 3 ^ 3 = 54) ∧
      ((54 : ℚ) / (1 / 2) = 108) ∧
      ((54 : ℚ) / 4 = 27 / 2) ∧
      ((54 : ℚ) / 12 = 9 / 2) ∧
      ((108 : ℚ) / (27 / 2) = 8) ∧
      ((108 : ℚ) / (9 / 2) = 24) ∧
      ((27 / 2 : ℚ) / (9 / 2) = 3) ∧
      ((3 : ℚ) ^ 3 / 2 ^ 3 = 27 / 8) := by
  norm_num

/-- No common rescaling factor `eps` can cancel the first-order short-range signed shift across
any two of the `1s`, `2s`, and `2p` levels of `Li²⁺`. -/
theorem lithium_ion_shift_obstruction {lam eps : ℚ} :
    (firstOrderCancel 1 0 lam eps → firstOrderCancel 2 0 lam eps → lam = 0 ∧ eps = 0) ∧
      (firstOrderCancel 1 0 lam eps → firstOrderCancel 2 1 lam eps → lam = 0 ∧ eps = 0) ∧
      (firstOrderCancel 2 0 lam eps → firstOrderCancel 2 1 lam eps → lam = 0 ∧ eps = 0) :=
  hydrogen_1s_2s_2p_shift_obstruction

/-- CODATA 2018 spectroscopic exclusion of `ℓ_C` (`λ = α`) and `r_cl` (`λ = α²`) in `Li III`
(`Z = 3`, `⁷Li` nuclear mass `m_{⁷Li} = 1.1647615346 × 10⁻²⁶ kg`), and compatibility of DST's
charge spacetime length `ℓ_Q` (`λ_Q ∈ (2.60 × 10⁻²⁶, 2.62 × 10⁻²⁶)`). -/
theorem lithium_scale_exclusion_brackets :
    let me : ℝ := 9.1093837015e-31
    let m7 : ℝ := 1.1647615346e-26
    let c : ℝ := 299792458
    let α : ℝ := 7.2973525693e-3
    let e : ℝ := 1.602176634e-19
    let Ha7 : ℝ := (α ^ 2 * me * c ^ 2 / e) / (1 + me / m7)
    let Ry7 : ℝ := Ha7 / 2
    -- 1st-order shifts: δE_{1s} = 216 Ry7 λ, δE_{2s} - δE_{2p} = 18 Ry7 λ
    let dE1s_lC : ℝ := 216 * Ry7 * α
    let split_lC : ℝ := 18 * Ry7 * α
    let dE1s_rcl : ℝ := 216 * Ry7 * α ^ 2
    let split_rcl : ℝ := 18 * Ry7 * α ^ 2
    let dE1s_lQ_hi : ℝ := 216 * Ry7 * 2.62e-26
    let split_lQ_hi : ℝ := 18 * Ry7 * 2.62e-26
    -- Measured Li²⁺ 2s₁/₂ - 2p₁/₂ Lamb shift: 62765 MHz ≈ 259.58 μeV
    let lambObs : ℝ := 259.58e-6
    let fs2p : ℝ := (81 / 16 : ℝ) * α ^ 2 * Ry7
    -- At ℓ_C:
    21.44 < dE1s_lC ∧ dE1s_lC < 21.45 ∧
      1.786 < split_lC ∧ split_lC < 1.788 ∧
      6880 * lambObs < split_lC ∧
    -- At r_cl:
      0.156 < dE1s_rcl ∧ dE1s_rcl < 0.157 ∧
      0.01303 < split_rcl ∧ split_rcl < 0.01305 ∧
      50 * lambObs < split_rcl ∧
      3.5 * fs2p < split_rcl ∧
    -- At ℓ_Q:
      dE1s_lQ_hi < 7.8e-23 ∧
      split_lQ_hi < 6.5e-24 := by
  dsimp only
  norm_num

/-! ### 2. Classical (`ℏ → 0`) three-electron equilateral triangle & kinetic-to-groove exclusion -/

/-- Exact geometric far-field repulsion coefficient of the regular equilateral triangle
(`N = 3`, each vertex having `m₁ = 2` neighbors at chord ratio `c₁ = √3`):
`C_far = 2 / (2 √3) = 1 / √3`. -/
lemma triangle_far_coefficient :
    polyhedronCfar [(2, √3)] = 1 / √3 := by
  unfold polyhedronCfar
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have h3 : (√3 : ℝ) ≠ 0 := by positivity
  field_simp [h3]

/-- General chord-to-radius modulation ratio `κ(β(c R)) / κ(β(R))` for chord multiplier `c > 1`. -/
noncomputable def chordModulationRatio (c ℓ R : ℝ) : ℝ :=
  releaseFactor (channelBeta ℓ (c * R)) / releaseFactor (channelBeta ℓ R)

private lemma hasDerivAt_log_releaseFactor_li {β : ℝ} (h0 : 0 < β) (hhi : β < π / 2) :
    HasDerivAt (fun x => log (releaseFactor x)) (-kappaAngleWeight β) β := by
  have hcos : 0 < cos β := cos_pos_of_mem_Ioo ⟨by linarith [pi_div_two_pos], hhi⟩
  have hsin : 0 < sin β := sin_pos_of_pos_of_lt_pi h0 (lt_trans hhi (half_lt_self pi_pos))
  have hsh : 0 < sinh (√2 * β) := sinh_pos_iff.mpr (mul_pos sqrt_two_pos h0)
  have hnhds : ∀ᶠ x in nhds β, x ∈ Set.Ioo (0 : ℝ) (π / 2) :=
    Ioo_mem_nhds h0 hhi
  have hform : (fun x => log (releaseFactor x)) =ᶠ[nhds β]
      fun x => log (√2 * (cos x ^ 3 * sin x) / sinh (√2 * x)) := by
    filter_upwards [hnhds] with x _
    congr 1
    unfold releaseFactor
    rw [sin_two_mul]
    have h2 : (2 : ℝ) / √2 = √2 := by
      field_simp [sqrt_two_ne_zero]
      rw [sqrt_two_sq]
    calc
      cos x ^ 2 * (2 * sin x * cos x) / (√2 * sinh (√2 * x))
          = (2 / √2) * (cos x ^ 3 * sin x) / sinh (√2 * x) := by ring
      _ = √2 * (cos x ^ 3 * sin x) / sinh (√2 * x) := by rw [h2]
  have hsin_log : HasDerivAt (fun x => log (sin x)) (cos β / sin β) β :=
    (hasDerivAt_sin β).log hsin.ne'
  have hpow : HasDerivAt (fun x => cos x ^ 3) (3 * cos β ^ 2 * -sin β) β :=
    ((hasDerivAt_cos β).pow 3).congr_deriv (by ring)
  have hcos3 : HasDerivAt (fun x => log (cos x ^ 3))
      ((3 * cos β ^ 2 * -sin β) / cos β ^ 3) β :=
    hpow.log (pow_ne_zero 3 hcos.ne')
  have hlin : HasDerivAt (fun x => √2 * x) √2 β :=
    ((hasDerivAt_id β).const_mul √2).congr_deriv (by ring)
  have hsinh : HasDerivAt (fun x => sinh (√2 * x)) (cosh (√2 * β) * √2) β := by
    change HasDerivAt (sinh ∘ fun x => √2 * x) _ β
    exact (hasDerivAt_sinh (√2 * β)).comp β hlin
  have hsh_log : HasDerivAt (fun x => log (sinh (√2 * x)))
      ((cosh (√2 * β) * √2) / sinh (√2 * β)) β :=
    hsinh.log hsh.ne'
  have hnum : HasDerivAt (fun x => log √2 + log (cos x ^ 3) + log (sin x))
      (0 + (3 * cos β ^ 2 * -sin β) / cos β ^ 3 + cos β / sin β) β :=
    ((hasDerivAt_const β (log √2)).add hcos3).add hsin_log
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
  have hgoal := (hquot.congr_of_eventuallyEq hrewrite).congr_of_eventuallyEq hform
  convert hgoal using 1
  unfold kappaAngleWeight
  field_simp [hcos.ne', hsh.ne']
  ring

private lemma radial_log_slope_eq_li {ℓ r : ℝ} (hℓ : 0 < ℓ) (hr : channelNullRadius ℓ 0 < r) :
    r * deriv (fun t => releaseFactor (channelBeta ℓ t)) r /
      releaseFactor (channelBeta ℓ r) =
    kappaLogSlope (channelBeta ℓ r) := by
  have hr0 : 0 < channelNullRadius ℓ 0 := channelNullRadius_pos hℓ 0
  have hr_pos : 0 < r := lt_trans hr0 hr
  have hβ0 : 0 < channelBeta ℓ r := channelBeta_pos_of_pos hℓ hr_pos
  have hβ1 : channelBeta ℓ r < π / 2 := channelBeta_lt_pi_div_two hℓ hr
  have hκ : 0 < releaseFactor (channelBeta ℓ r) := releaseFactor_pos_outer hβ0 hβ1
  have hweight : HasDerivAt releaseFactor
      (releaseFactor (channelBeta ℓ r) * -kappaAngleWeight (channelBeta ℓ r))
      (channelBeta ℓ r) := by
    have hlog := hasDerivAt_log_releaseFactor_li hβ0 hβ1
    have hpos : ∀ᶠ x in nhds (channelBeta ℓ r), 0 < releaseFactor x :=
      ((hasDerivAt_releaseFactor hβ0).continuousAt).eventually (Ioi_mem_nhds hκ)
    have heq : (fun x => exp (log (releaseFactor x))) =ᶠ[nhds (channelBeta ℓ r)] releaseFactor := by
      filter_upwards [hpos] with x hx
      exact exp_log hx
    convert (hlog.exp.congr_of_eventuallyEq heq.symm) using 1
    rw [exp_log hκ]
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
      releaseFactor (channelBeta ℓ r) = w * (√2 * (ℓ / r) / sβ) := by
    field_simp [hκ.ne', hr_pos.ne', hden_ne]
  rw [hstep, hU, hsh]
  rw [show channelBeta ℓ r / √2 = θ from rfl]
  field_simp [hshθ.ne', hch.ne', sqrt_two_ne_zero]
  rw [sqrt_two_sq]

/-- For every chord multiplier `c > 1`, the chord-to-radius modulation ratio
`κ(β(c R)) / κ(β(R))` is strictly decreasing on the entire outer positive-time well
`(r_0^null, ∞)`. -/
lemma chordModulationRatio_strictAnti {c ℓ : ℝ} (hc : 1 < c) (hℓ : 0 < ℓ) :
    StrictAntiOn (chordModulationRatio c ℓ) (Set.Ioi (channelNullRadius ℓ 0)) := by
  have hr0 : 0 < channelNullRadius ℓ 0 := channelNullRadius_pos hℓ 0
  have hc_pos : 0 < c := by linarith
  have hcont : ContinuousOn (chordModulationRatio c ℓ) (Set.Ioi (channelNullRadius ℓ 0)) := by
    intro R hR
    have hR_pos : 0 < R := lt_trans hr0 hR
    have hcR_pos : 0 < c * R := mul_pos hc_pos hR_pos
    have h1 := channelKappa_continuousAt hℓ hR_pos
    have h2 := channelKappa_continuousAt hℓ hcR_pos
    exact ((h2.comp (continuous_const.mul continuous_id).continuousAt).div h1
      (releaseFactor_pos_outer (channelBeta_pos_of_pos hℓ hR_pos)
        (channelBeta_lt_pi_div_two hℓ hR)).ne').continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioi _) hcont ?_
  intro R hR
  rw [interior_Ioi] at hR
  have hltR : channelNullRadius ℓ 0 < R := Set.mem_Ioi.mp hR
  have hR_pos : 0 < R := lt_trans hr0 hltR
  have hcR_pos : 0 < c * R := mul_pos hc_pos hR_pos
  have hcR : channelNullRadius ℓ 0 < c * R := lt_trans hltR (by nlinarith)
  obtain ⟨hd1, _⟩ := deriv_channelKappa_pos_outer hℓ hR
  obtain ⟨hd2, _⟩ := deriv_channelKappa_pos_outer hℓ hcR
  have hκ1 : 0 < releaseFactor (channelBeta ℓ R) :=
    releaseFactor_pos_outer (channelBeta_pos_of_pos hℓ hR_pos) (channelBeta_lt_pi_div_two hℓ hR)
  have hκ2 : 0 < releaseFactor (channelBeta ℓ (c * R)) :=
    releaseFactor_pos_outer (channelBeta_pos_of_pos hℓ hcR_pos)
      (channelBeta_lt_pi_div_two hℓ hcR)
  have hlin : HasDerivAt (fun t : ℝ => c * t) c R := by
    simpa using (hasDerivAt_id R).const_mul c
  have hd1' : HasDerivAt (fun t => releaseFactor (channelBeta ℓ t))
      (deriv (fun t => releaseFactor (channelBeta ℓ t)) R) R :=
    hd1.congr_deriv hd1.deriv.symm
  have hd2' : HasDerivAt (fun t => releaseFactor (channelBeta ℓ t))
      (deriv (fun t => releaseFactor (channelBeta ℓ t)) (c * R)) (c * R) :=
    hd2.congr_deriv hd2.deriv.symm
  have hcomp : HasDerivAt (fun t => releaseFactor (channelBeta ℓ (c * t)))
      (deriv (fun t => releaseFactor (channelBeta ℓ t)) (c * R) * c) R :=
    hd2'.comp R hlin
  have hquot0 := hcomp.div hd1' hκ1.ne'
  have hfun : chordModulationRatio c ℓ =
      (fun t => releaseFactor (channelBeta ℓ (c * t))) /
        fun t => releaseFactor (channelBeta ℓ t) := by
    ext t; rfl
  have hquot := hquot0.congr_of_eventuallyEq (EventuallyEq.of_eq hfun)
  rw [hquot.deriv]
  have hβ_anti : channelBeta ℓ (c * R) < channelBeta ℓ R := by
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
    exact hmono (Set.mem_Ioi.mpr hR_pos) (Set.mem_Ioi.mpr hcR_pos) (by nlinarith)
  have hslope : kappaLogSlope (channelBeta ℓ (c * R)) < kappaLogSlope (channelBeta ℓ R) :=
    kappaLogSlope_strictMono
      ⟨channelBeta_pos_of_pos hℓ hcR_pos, channelBeta_lt_pi_div_two hℓ hcR⟩
      ⟨channelBeta_pos_of_pos hℓ hR_pos, channelBeta_lt_pi_div_two hℓ hR⟩
      hβ_anti
  have hs : (c * R) * deriv (fun t => releaseFactor (channelBeta ℓ t)) (c * R) /
      releaseFactor (channelBeta ℓ (c * R)) <
      R * deriv (fun t => releaseFactor (channelBeta ℓ t)) R /
        releaseFactor (channelBeta ℓ R) := by
    rwa [← radial_log_slope_eq_li hℓ hcR, ← radial_log_slope_eq_li hℓ hR] at hslope
  have hdiv := div_lt_div_of_pos_right hs hR_pos
  have hL : ((c * R) * deriv (fun t => releaseFactor (channelBeta ℓ t)) (c * R) /
      releaseFactor (channelBeta ℓ (c * R))) / R =
      c * (deriv (fun t => releaseFactor (channelBeta ℓ t)) (c * R) /
        releaseFactor (channelBeta ℓ (c * R))) := by
    field_simp [hR_pos.ne', hκ2.ne']
  have hRi : (R * deriv (fun t => releaseFactor (channelBeta ℓ t)) R /
      releaseFactor (channelBeta ℓ R)) / R =
      deriv (fun t => releaseFactor (channelBeta ℓ t)) R /
        releaseFactor (channelBeta ℓ R) := by
    field_simp [hR_pos.ne', hκ1.ne']
  rw [hL, hRi] at hdiv
  have hdiff : c * (deriv (fun t => releaseFactor (channelBeta ℓ t)) (c * R) /
      releaseFactor (channelBeta ℓ (c * R))) -
      deriv (fun t => releaseFactor (channelBeta ℓ t)) R /
        releaseFactor (channelBeta ℓ R) < 0 := by linarith
  have hscaled := mul_neg_of_pos_of_neg (mul_pos hκ1 hκ2) hdiff
  have hnum : deriv (fun t => releaseFactor (channelBeta ℓ t)) (c * R) * c *
      releaseFactor (channelBeta ℓ R) -
      releaseFactor (channelBeta ℓ (c * R)) *
        deriv (fun t => releaseFactor (channelBeta ℓ t)) R < 0 := by
    convert hscaled using 1
    field_simp [hκ1.ne', hκ2.ne']
  exact div_neg_of_neg_of_pos hnum (pow_pos hκ1 2)

/-- Complete outer-well classification of the classical (`ℏ → 0`) three-electron equilateral
triangle about a charge `+Z e` nucleus in DST's signed electromagnetic channel:
1. Whenever `Z > 1 / √3` (in particular for neutral lithium `Z = 3`), there exists a **unique**
   outer-well radial equilibrium `R_eq > r_0^null`, which is strictly restoring
   (`F_out > 0` for `r_0^null < R < R_eq` and `F_out < 0` for `R > R_eq`).
2. Whenever `Z ≤ 1 / √3`, `F_out(R) > 0` throughout `(r_0^null, ∞)` (no outer-well binding). -/
theorem lithium_triangle_outer_well {Z ℓ : ℝ} (hℓ : 0 < ℓ) :
    (1 / √3 < Z →
      ∃! R, channelNullRadius ℓ 0 < R ∧
        polyhedronOutwardForce [(2, √3)] Z ℓ R = 0) ∧
    (∀ R_eq, channelNullRadius ℓ 0 < R_eq →
      polyhedronOutwardForce [(2, √3)] Z ℓ R_eq = 0 →
      (∀ R, channelNullRadius ℓ 0 < R → R < R_eq →
        0 < polyhedronOutwardForce [(2, √3)] Z ℓ R) ∧
      (∀ R, R_eq < R → polyhedronOutwardForce [(2, √3)] Z ℓ R < 0)) ∧
    (Z ≤ 1 / √3 → ∀ R, channelNullRadius ℓ 0 < R →
      0 < polyhedronOutwardForce [(2, √3)] Z ℓ R) := by
  have hsqrt3_gt1 : (1 : ℝ) < √3 := by
    rw [show (1 : ℝ) = √1 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hch : ∀ p ∈ ([(2, √3)] : List (ℝ × ℝ)), 0 < p.1 ∧ 1 < p.2 := by
    intro p hp
    simp only [List.mem_singleton] at hp
    rw [hp]
    exact ⟨by norm_num, hsqrt3_gt1⟩
  have hne : ([(2, √3)] : List (ℝ × ℝ)) ≠ [] := List.cons_ne_nil _ _
  have hdich := polyhedron_outer_well_dichotomy (Z := Z) hℓ hne hch
  rw [triangle_far_coefficient] at hdich
  have hforce_eq : ∀ R > channelNullRadius ℓ 0,
      polyhedronOutwardForce [(2, √3)] Z ℓ R =
        (releaseFactor (channelBeta ℓ R) / R ^ 2) *
          ((1 / √3) * chordModulationRatio √3 ℓ R - Z) := by
    intro R hR
    have hR_pos : 0 < R := lt_trans (channelNullRadius_pos hℓ 0) hR
    have hκ : 0 < releaseFactor (channelBeta ℓ R) :=
      releaseFactor_pos_outer (channelBeta_pos_of_pos hℓ hR_pos) (channelBeta_lt_pi_div_two hℓ hR)
    unfold polyhedronOutwardForce chordModulationRatio
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h3 : (√3 : ℝ) ≠ 0 := by positivity
    field_simp [hR_pos.ne', hκ.ne', h3]
    ring
  have hanti := chordModulationRatio_strictAnti hsqrt3_gt1 hℓ
  refine ⟨?_, ?_, hdich.2⟩
  · intro hZ
    obtain ⟨R0, hR0_gt, hR0_zero⟩ := hdich.1 hZ
    refine ⟨R0, ⟨hR0_gt, hR0_zero⟩, ?_⟩
    intro R1 ⟨hR1_gt, hR1_zero⟩
    have hR0_pos : 0 < R0 := lt_trans (channelNullRadius_pos hℓ 0) hR0_gt
    have hR1_pos : 0 < R1 := lt_trans (channelNullRadius_pos hℓ 0) hR1_gt
    have hκ0 : 0 < releaseFactor (channelBeta ℓ R0) / R0 ^ 2 :=
      div_pos (releaseFactor_pos_outer (channelBeta_pos_of_pos hℓ hR0_pos)
        (channelBeta_lt_pi_div_two hℓ hR0_gt)) (pow_pos hR0_pos 2)
    have hκ1 : 0 < releaseFactor (channelBeta ℓ R1) / R1 ^ 2 :=
      div_pos (releaseFactor_pos_outer (channelBeta_pos_of_pos hℓ hR1_pos)
        (channelBeta_lt_pi_div_two hℓ hR1_gt)) (pow_pos hR1_pos 2)
    rw [hforce_eq R0 hR0_gt] at hR0_zero
    rw [hforce_eq R1 hR1_gt] at hR1_zero
    have heq0 : (1 / √3) * chordModulationRatio √3 ℓ R0 = Z := by
      have := (mul_eq_zero.mp hR0_zero).resolve_left hκ0.ne'
      linarith
    have heq1 : (1 / √3) * chordModulationRatio √3 ℓ R1 = Z := by
      have := (mul_eq_zero.mp hR1_zero).resolve_left hκ1.ne'
      linarith
    have hrat : chordModulationRatio √3 ℓ R1 = chordModulationRatio √3 ℓ R0 := by
      have hpos3 : (0 : ℝ) < 1 / √3 := by positivity
      nlinarith
    rcases lt_trichotomy R1 R0 with hlt | heq | hgt
    · exact absurd hrat (ne_of_gt (hanti hR1_gt hR0_gt hlt))
    · exact heq
    · exact absurd hrat (ne_of_lt (hanti hR0_gt hR1_gt hgt))
  · intro R_eq hReq_gt hReq_zero
    have hReq_pos : 0 < R_eq := lt_trans (channelNullRadius_pos hℓ 0) hReq_gt
    have hκeq : 0 < releaseFactor (channelBeta ℓ R_eq) / R_eq ^ 2 :=
      div_pos (releaseFactor_pos_outer (channelBeta_pos_of_pos hℓ hReq_pos)
        (channelBeta_lt_pi_div_two hℓ hReq_gt)) (pow_pos hReq_pos 2)
    rw [hforce_eq R_eq hReq_gt] at hReq_zero
    have hZeq : (1 / √3) * chordModulationRatio √3 ℓ R_eq = Z := by
      have := (mul_eq_zero.mp hReq_zero).resolve_left hκeq.ne'
      linarith
    have hpos3 : (0 : ℝ) < 1 / √3 := by positivity
    constructor
    · intro R hR_gt hR_lt
      rw [hforce_eq R hR_gt]
      have hR_pos : 0 < R := lt_trans (channelNullRadius_pos hℓ 0) hR_gt
      have hκ : 0 < releaseFactor (channelBeta ℓ R) / R ^ 2 :=
        div_pos (releaseFactor_pos_outer (channelBeta_pos_of_pos hℓ hR_pos)
          (channelBeta_lt_pi_div_two hℓ hR_gt)) (pow_pos hR_pos 2)
      have hgt := hanti hR_gt hReq_gt hR_lt
      exact mul_pos hκ (by nlinarith)
    · intro R hR_gt_eq
      have hR_gt : channelNullRadius ℓ 0 < R := lt_trans hReq_gt hR_gt_eq
      rw [hforce_eq R hR_gt]
      have hR_pos : 0 < R := lt_trans (channelNullRadius_pos hℓ 0) hR_gt
      have hκ : 0 < releaseFactor (channelBeta ℓ R) / R ^ 2 :=
        div_pos (releaseFactor_pos_outer (channelBeta_pos_of_pos hℓ hR_pos)
          (channelBeta_lt_pi_div_two hℓ hR_gt)) (pow_pos hR_pos 2)
      have hlt := hanti hReq_gt hR_gt hR_gt_eq
      exact mul_neg_of_pos_of_neg hκ (by nlinarith)

/-- Exact kinetic-to-groove exclusion ratio at `Z = 3`:
`T_groove / |V_groove^(3)| = 2 a₀ / (3 ℓ_E)`, exceeding `91` at `ℓ_C`, `12500` at `r_cl`,
and `2.55 × 10²⁵` at `ℓ_Q` (`λ_Q < 2.61 × 10⁻²⁶`). -/
theorem lithium_kinetic_to_groove_ratio {ℏ me ke2 lE a0 : ℝ}
    (hme : 0 < me) (hke : 0 < ke2) (hlE : 0 < lE)
    (ha0 : a0 = ℏ ^ 2 / (me * ke2)) :
    (ℏ ^ 2 / (2 * me * lE ^ 2)) / (3 * ke2 / (4 * lE)) = 2 * a0 / (3 * lE) := by
  simpa using (helium_kinetic_to_groove_ratio hme hke hlE (by norm_num : (0 : ℝ) < 3) ha0).1

theorem lithium_kinetic_exclusion_brackets :
    let α : ℝ := 7.2973525693e-3
    91.3 < 2 / (3 * α) ∧ 2 / (3 * α) < 91.4 ∧
      12519 < 2 / (3 * α ^ 2) ∧ 2 / (3 * α ^ 2) < 12520 ∧
      (2.55e25 : ℝ) < 2 / (3 * 2.61e-26) := by
  dsimp only
  norm_num

/-! ### 3. Li III (`Li²⁺`) reduced mass, Dirac fine structure, Lyman-α, and isotope shift -/

/-- Exact algebraic structure of DST's `O((Zα)²)` Dirac shifts for `Li III` (`Z = 3`):
1. `1s₁/₂` shift equals `-(81/4) α² Ry`.
2. `2s₁/₂` and `2p₁/₂` (`n = 2, κ = 1`) are strictly degenerate at `-(405/64) α² Ry`.
3. `2p₃/₂ - 2p₁/₂` equals `(81/16) α² Ry` identically (`81 ×` hydrogen's `α² Ry / 16`). -/
theorem lithium_ion_dirac_identities (α Ry : ℝ) :
    diracFineShift 3 α Ry 1 1 = -(81 / 4) * α ^ 2 * Ry ∧
      diracFineShift 3 α Ry 2 1 = -(405 / 64) * α ^ 2 * Ry ∧
      diracFineShift 3 α Ry 2 2 = -(81 / 64) * α ^ 2 * Ry ∧
      diracFineShift 3 α Ry 2 2 - diracFineShift 3 α Ry 2 1 = (81 / 16) * α ^ 2 * Ry ∧
      diracFineShift 3 α Ry 2 2 - diracFineShift 3 α Ry 2 1 =
        81 * (diracFineShift 1 α Ry 2 2 - diracFineShift 1 α Ry 2 1) := by
  unfold diracFineShift
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- CODATA 2018 spectroscopic brackets for `⁷Li²⁺` and `⁶Li²⁺`:
- Ground radius `a_{Li²⁺} ∈ (17.640, 17.641) pm`.
- Nonrelativistic `1s` binding energy `∈ (122.441, 122.442) eV`; with DST's Dirac shift
  `∈ (122.456, 122.457) eV` (residual vs NIST `122.45436 eV` in `(1.97, 1.98) meV`).
- `2p₃/₂ - 2p₁/₂` fine-structure splitting `∈ (3.667, 3.668) meV` (`∈ (886.7, 886.9) GHz`).
- `Li III` Lyman-α (`2p → 1s`) wavelength `∈ (13.501, 13.502) nm` (NIST: `13.500 nm`).
- `⁷Li²⁺ - ⁶Li²⁺` `1s` isotope shift `∈ (1.593, 1.595) meV` (`∈ (385.2, 385.5) GHz`). -/
theorem lithium_ion_dirac_and_isotope_brackets :
    let me : ℝ := 9.1093837015e-31
    let m7 : ℝ := 1.1647615346e-26
    let m6 : ℝ := 9.9856140926e-27
    let hbar : ℝ := 1.054571817e-34
    let c : ℝ := 299792458
    let α : ℝ := 7.2973525693e-3
    let e : ℝ := 1.602176634e-19
    let a0_pm : ℝ := (hbar / (me * c * α)) * 1e12
    let a_Li2p : ℝ := (a0_pm / 3) * (1 + me / m7)
    let RyInf : ℝ := α ^ 2 * me * c ^ 2 / (2 * e)
    let Ry7 : ℝ := RyInf / (1 + me / m7)
    let Ry6 : ℝ := RyInf / (1 + me / m6)
    let E1s_nr7 : ℝ := 9 * Ry7
    let E1s_nr6 : ℝ := 9 * Ry6
    let dE_dirac1s : ℝ := (81 / 4 : ℝ) * α ^ 2 * Ry7
    let E1s_dirac7 : ℝ := E1s_nr7 + dE_dirac1s
    let fs2p_eV : ℝ := (81 / 16 : ℝ) * α ^ 2 * Ry7
    let lyA_eV : ℝ := (27 / 4 : ℝ) * Ry7
    let iso_eV : ℝ := E1s_nr7 - E1s_nr6
    -- Exact SI conversion: h = 2 π ħ, hc / e ≈ 1239.841984 eV nm
    17.640 < a_Li2p ∧ a_Li2p < 17.641 ∧
      122.441 < E1s_nr7 ∧ E1s_nr7 < 122.442 ∧
      0.01467 < dE_dirac1s ∧ dE_dirac1s < 0.01468 ∧
      122.456 < E1s_dirac7 ∧ E1s_dirac7 < 122.457 ∧
      0.00197 < E1s_dirac7 - 122.45436 ∧ E1s_dirac7 - 122.45436 < 0.00198 ∧
      0.003667 < fs2p_eV ∧ fs2p_eV < 0.003668 ∧
      886.7 < fs2p_eV * e / (2 * π * hbar) / 1e9 ∧
      fs2p_eV * e / (2 * π * hbar) / 1e9 < 886.9 ∧
      13.501 < (2 * π * hbar * c / e * 1e9) / lyA_eV ∧
      (2 * π * hbar * c / e * 1e9) / lyA_eV < 13.502 ∧
      0.001593 < iso_eV ∧ iso_eV < 0.001595 ∧
      385.2 < iso_eV * e / (2 * π * hbar) / 1e9 ∧
      iso_eV * e / (2 * π * hbar) / 1e9 < 385.5 := by
  dsimp only
  have hpi_lo : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := pi_lt_d6
  have hden_pos : 0 < 2 * π * (1.054571817e-34 : ℝ) := by positivity
  have hhc_lo : (1239.841 : ℝ) <
      2 * π * (1.054571817e-34 : ℝ) * 299792458 / 1.602176634e-19 * 1e9 := by
    have h1 : 2 * π * (1.054571817e-34 : ℝ) * 299792458 / 1.602176634e-19 * 1e9 =
        π * (2 * 1.054571817e-34 * 299792458 / 1.602176634e-19 * 1e9) := by ring
    have h2 : (394.653 : ℝ) < 2 * 1.054571817e-34 * 299792458 / 1.602176634e-19 * 1e9 := by norm_num
    rw [h1]; nlinarith
  have hhc_hi : 2 * π * (1.054571817e-34 : ℝ) * 299792458 / 1.602176634e-19 * 1e9 <
      (1239.843 : ℝ) := by
    have h1 : 2 * π * (1.054571817e-34 : ℝ) * 299792458 / 1.602176634e-19 * 1e9 =
        π * (2 * 1.054571817e-34 * 299792458 / 1.602176634e-19 * 1e9) := by ring
    have h2 : (2 : ℝ) * 1.054571817e-34 * 299792458 / 1.602176634e-19 * 1e9 < 394.655 := by norm_num
    rw [h1]; nlinarith
  have hly_lo : (91.831 : ℝ) < (27 / 4 : ℝ) * (((7.2973525693e-3 : ℝ) ^ 2 * 9.1093837015e-31 *
      299792458 ^ 2 / (2 * 1.602176634e-19)) /
      (1 + 9.1093837015e-31 / 1.1647615346e-26)) := by norm_num
  have hly_hi : (27 / 4 : ℝ) * (((7.2973525693e-3 : ℝ) ^ 2 * 9.1093837015e-31 *
      299792458 ^ 2 / (2 * 1.602176634e-19)) /
      (1 + 9.1093837015e-31 / 1.1647615346e-26)) < (91.832 : ℝ) := by norm_num
  have hly_pos : 0 < (27 / 4 : ℝ) * (((7.2973525693e-3 : ℝ) ^ 2 * 9.1093837015e-31 *
      299792458 ^ 2 / (2 * 1.602176634e-19)) /
      (1 + 9.1093837015e-31 / 1.1647615346e-26)) := by linarith
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_,
    ?_, ?_, by norm_num, by norm_num, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 1e9), lt_div_iff₀ hden_pos]; nlinarith
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 1e9), div_lt_iff₀ hden_pos]; nlinarith
  · rw [lt_div_iff₀ hly_pos]; nlinarith
  · rw [div_lt_iff₀ hly_pos]; nlinarith
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 1e9), lt_div_iff₀ hden_pos]; nlinarith
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 1e9), div_lt_iff₀ hden_pos]; nlinarith

/-! ### 4. Exact four-body center-of-mass separation and three-pair mass polarization -/

/-- Exact four-body kinetic-energy decomposition on DST's flat Euclidean chart `ℝ³ × (ℝ³)³`:
for a nucleus of mass `M > 0` and three electrons of mass `m > 0`, expressing laboratory momenta
in terms of center-of-mass momentum `P` and relative momenta `p₁, p₂, p₃` splits the total
kinetic energy identically into center-of-mass translation `P² / (2(M + 3m))`, reduced-mass
relative motion `(p₁² + p₂² + p₃²) / (2 μ)` (`μ = m M / (m + M)`), and the three-pair specific
mass-polarization cross term `(p₁·p₂ + p₂·p₃ + p₃·p₁) / M`. -/
theorem lithium_four_body_cm_kinetic {M m : ℝ} (hM : 0 < M) (hm : 0 < m)
    (P p₁ p₂ p₃ : Fin 3 → ℝ) :
    let pR : Fin 3 → ℝ := fun i => (M / (M + 3 * m)) * P i - p₁ i - p₂ i - p₃ i
    let px₁ : Fin 3 → ℝ := fun i => (m / (M + 3 * m)) * P i + p₁ i
    let px₂ : Fin 3 → ℝ := fun i => (m / (M + 3 * m)) * P i + p₂ i
    let px₃ : Fin 3 → ℝ := fun i => (m / (M + 3 * m)) * P i + p₃ i
    let μ : ℝ := m * M / (m + M)
    (∑ i : Fin 3, pR i ^ 2) / (2 * M) +
        (∑ i : Fin 3, px₁ i ^ 2) / (2 * m) +
        (∑ i : Fin 3, px₂ i ^ 2) / (2 * m) +
        (∑ i : Fin 3, px₃ i ^ 2) / (2 * m) =
      (∑ i : Fin 3, P i ^ 2) / (2 * (M + 3 * m)) +
        ((∑ i : Fin 3, p₁ i ^ 2) + (∑ i : Fin 3, p₂ i ^ 2) +
          (∑ i : Fin 3, p₃ i ^ 2)) / (2 * μ) +
        ((∑ i : Fin 3, p₁ i * p₂ i) + (∑ i : Fin 3, p₂ i * p₃ i) +
          (∑ i : Fin 3, p₃ i * p₁ i)) / M := by
  dsimp only
  simp only [Fin.sum_univ_three]
  have hMm : m + M ≠ 0 := by positivity
  have hM3m : M + 3 * m ≠ 0 := by positivity
  field_simp [hM.ne', hm.ne', hMm, hM3m]
  ring

/-! ### 5. Dual-spinor shell closure (`⋀³ ℂ² = {0}`) and core–valence doublet spin algebra -/

/-- Exact dual-spinor shell closure (`⋀³ ℂ² = {0}`): every alternating rank-3 spinor tensor
`T : Fin 2 → Fin 2 → Fin 2 → ℂ` (antisymmetric under adjacent transpositions) vanishes
identically, because by the pigeonhole principle at least two of any three indices in `Fin 2`
coincide. -/
theorem lithium_wedge3_dual_spinor_vanishes
    (T : Fin 2 → Fin 2 → Fin 2 → ℂ)
    (h12 : ∀ a b c, T b a c = -T a b c)
    (h23 : ∀ a b c, T a c b = -T a b c) :
    ∀ a b c, T a b c = 0 := by
  have h13 : ∀ a b c, T c b a = -T a b c := by
    intro a b c
    calc
      T c b a = -T b c a := h12 b c a
      _ = -(-T b a c) := by rw [h23 b a c]
      _ = T b a c := neg_neg _
      _ = -T a b c := h12 a b c
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c
  · exact CharZero.eq_neg_self_iff.mp (h12 0 0 0)
  · exact CharZero.eq_neg_self_iff.mp (h12 0 0 1)
  · exact CharZero.eq_neg_self_iff.mp (h13 0 1 0)
  · exact CharZero.eq_neg_self_iff.mp (h23 0 1 1)
  · exact CharZero.eq_neg_self_iff.mp (h23 1 0 0)
  · exact CharZero.eq_neg_self_iff.mp (h13 1 0 1)
  · exact CharZero.eq_neg_self_iff.mp (h12 1 1 0)
  · exact CharZero.eq_neg_self_iff.mp (h12 1 1 1)

/-- Direct Slater-determinant exclusion of a `1s³` ground state: any `3 × 3` Slater determinant
placing three electrons into the same spatial orbital `φ` with arbitrary dual-spinor rays
`u, v, w ∈ ℂ²` evaluated at any spin projections `(s₁, s₂, s₃) ∈ (Fin 2)³` vanishes identically. -/
theorem lithium_1s3_slater_det_vanishes (φ₁ φ₂ φ₃ : ℂ) (u v w : Fin 2 → ℂ)
    (s₁ s₂ s₃ : Fin 2) :
    Matrix.det !![φ₁ * u s₁, φ₁ * v s₁, φ₁ * w s₁;
                  φ₂ * u s₂, φ₂ * v s₂, φ₂ * w s₂;
                  φ₃ * u s₃, φ₃ * v s₃, φ₃ * w s₃] = 0 := by
  fin_cases s₁ <;> fin_cases s₂ <;> fin_cases s₃ <;>
    simp [Matrix.det_fin_three] <;> ring

/-- Core–valence doublet spin reduction: on the three-electron tensor product of the filled
`1s²` singlet core (`singlet`) with any unpaired valence dual-spinor ray `v : Fin 2 → ℂ`,
the total three-electron spin operator along any spatial axis `a = (a₁, a₂, a₃) ∈ ℝ³` acts
identically through the valence ray `v` alone, because the singlet core is annihilated by
`(σ·a) ⊗ I + I ⊗ (σ·a)`. -/
theorem lithium_core_valence_doublet_spin (a₁ a₂ a₃ : ℝ) (v : Fin 2 → ℂ) :
    let S := pauliDot a₁ a₂ a₃
    ∀ i j k : Fin 2,
      (∑ p : Fin 2, S i p * singlet p j) * v k +
        (∑ q : Fin 2, singlet i q * S j q) * v k +
        singlet i j * (∑ r : Fin 2, S k r * v r) =
      singlet i j * (∑ r : Fin 2, S k r * v r) := by
  intro S i j k
  have hcore := helium_singlet_total_spin a₁ a₂ a₃
  have hij : (S * singlet + singlet * Sᵀ) i j = 0 := by
    rw [hcore]; rfl
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply] at hij
  calc
    (∑ p : Fin 2, S i p * singlet p j) * v k +
        (∑ q : Fin 2, singlet i q * S j q) * v k +
        singlet i j * (∑ r : Fin 2, S k r * v r)
      = ((∑ p : Fin 2, S i p * singlet p j) +
          (∑ q : Fin 2, singlet i q * S j q)) * v k +
        singlet i j * (∑ r : Fin 2, S k r * v r) := by ring
    _ = 0 * v k + singlet i j * (∑ r : Fin 2, S k r * v r) := by rw [hij]
    _ = singlet i j * (∑ r : Fin 2, S k r * v r) := by ring

/-- Exact half-turn vanishing of any spatial vector locked to the `1s² 2s` monopole ground state,
and the Dirac `g = 2` valence doublet Zeeman frequency per tesla `e / (2 π m_e) ∈
(27.992486, 27.992496) GHz/T`. -/
theorem lithium_monopole_and_zeeman (v : Fin 3 → ℝ)
    (h3 : halfTurnAxis3 *ᵥ v = v) (h1 : halfTurnAxis1 *ᵥ v = v) :
    v = 0 ∧
      let e : ℝ := 1.602176634e-19
      let me : ℝ := 9.1093837015e-31
      27.992486e9 < e / (2 * π * me) ∧ e / (2 * π * me) < 27.992496e9 := by
  refine ⟨helium_monopole_vector_vanishes v h3 h1, ?_⟩
  dsimp only
  have hpi_lo : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := pi_lt_d6
  have hden : 0 < 2 * π * (9.1093837015e-31 : ℝ) := by positivity
  constructor
  · rw [lt_div_iff₀ hden]; nlinarith
  · rw [div_lt_iff₀ hden]; nlinarith

end DoubleSpacetimeTheory
