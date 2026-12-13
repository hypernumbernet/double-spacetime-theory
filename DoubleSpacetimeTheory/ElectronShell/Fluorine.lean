import DoubleSpacetimeTheory.ElectronShell.Oxygen

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# The fluorine atom in DST: canonical CODATA constants, F IX scale bounds,
# non-perturbative ground-state lower bound, nine-charge geometry,
# ten-body / eleven-body recoil, and ten-stage Landé algebra

This module provides the shared CODATA 2018 / `¹⁹F` constants and foundational theorems
of `papers/atoms/dst-009fluorine.tex` inside double spacetime theory (DST):

1. **Canonical CODATA 2018 & `¹⁹F` constants.**
2. **F IX (`Z = 9`) spectroscopic scale bounds and non-perturbative lower bound.**
   The leading short-range signed shift scales as `Z³ = 729`. The `1s`, `2s`, and `2p`
   shifts of `α³ m_e c²` carry exact coefficients `2916`, `364.5 = 729/2`, and `243/2` in the
   exact ratios `24 : 3 : 1`, amplified by `729` over hydrogen and `729/512` over `O⁷⁺`.
   No common Rydberg rescaling cancels them. Independently of the weak-field expansion, the
   spectral-variance bound `E₀(H_E) + B ≥ B [p w - p(1-p) w² / (3/4 - p w)]` yields
   `> 40.92 eV` at `ℓ_C` and `> 0.341 eV` at `r_cl`, both exceeding the `0.103 eV` Dirac-to-reference
   margin.
3. **Classical (`ℏ → 0`) nine-charge geometries (`D_{3h}` tricapped trigonal prism vs `D_{7h}`
   heptagonal bipyramid) and `Z = 9` kinetic exclusion.**
   Both configurations have `C(9, 2) = 36` electron–electron pairs, with far-field coefficients
   `C_far(D_{3h}) ∈ (2.8622, 2.8623) < C_far(D_{7h}) ∈ (2.9480, 2.9482) < 9`.
   The quadratic asymptotic `ℓ_E ≫ ℓ_C` gives `2 a₀ / (9 ℓ_E)`. The relativistic
   groove ratio is `4 / (9 α)` (`GrooveExclusion`).
4. **F IX reduced mass, exact point-Coulomb Dirac bindings, and Lyman doublet.**
5. **Exact ten-body (`F`, 36 pairs) and eleven-body (`F⁻`, 45 pairs) center-of-mass separation.**
6. **Ten-stage Dirac Landé `g`-factors and electronic Curie moment sequence**
   `(3, 0, 3, 0, 1/3, 0, 15, 27/2, 20/3, 0)` from `F⁸⁺` through `F⁻`.
-/

open Real Filter Topology Matrix

namespace DoubleSpacetimeTheory

/-! ### 0. Canonical CODATA 2018 & `¹⁹F` constants -/

noncomputable abbrev fMe : ℝ := cMe
noncomputable abbrev fMp : ℝ := cMp
/-- Bare nuclear mass of `¹⁹F` in kg (`18.998403163 u - 9 m_e + 2715.89135 eV/c²`). -/
noncomputable abbrev fM19 : ℝ :=
  18.998403163 * cUAmu - 9 * cMe + 2715.89135 * cE / cC ^ 2
noncomputable abbrev fHbar : ℝ := cHbar
noncomputable abbrev fH : ℝ := cH
noncomputable abbrev fC : ℝ := cC
noncomputable abbrev fAlpha : ℝ := cAlpha
noncomputable abbrev fE : ℝ := cE
noncomputable abbrev fKB : ℝ := cKB
noncomputable abbrev fNA : ℝ := cNA
noncomputable abbrev fMu0 : ℝ := cMu0
noncomputable abbrev fUAmu : ℝ := cUAmu

noncomputable abbrev fA0 : ℝ := cA0
noncomputable abbrev fHaJ : ℝ := cHaJ
noncomputable abbrev fHaInf : ℝ := cHaInf
noncomputable abbrev fEta : ℝ := 1 / (1 + fMe / fM19)
noncomputable abbrev fHa19 : ℝ := fHaInf * fEta
noncomputable abbrev fRyInf : ℝ := cRyInf
noncomputable abbrev fRy19 : ℝ := fRyInf * fEta
noncomputable abbrev fHcNm : ℝ := cHcNm
noncomputable abbrev fCmToEv : ℝ := cCmToEv
noncomputable abbrev fRadRatePref : ℝ := cRadRatePref
noncomputable abbrev fMuB : ℝ := cMuB
noncomputable abbrev fMuN : ℝ := cMuN

lemma fMassRatio_bounds :
    (34622.97 : ℝ) < fM19 / fMe ∧ fM19 / fMe < 34622.98 ∧
      (0.99997111 : ℝ) < fEta ∧ fEta < 0.99997112 := by
  norm_num [fM19, fMe, fEta, cUAmu, cMe, cE, cC]

lemma fHa19_bounds : (27.210600 : ℝ) < fHa19 ∧ fHa19 < 27.210601 := by
  norm_num [fHa19, fHaInf, fEta, fM19, fMe, cHaInf, cHaJ, cMe, cC, cAlpha, cE, cUAmu]

lemma fRy19_bounds : (13.605300 : ℝ) < fRy19 ∧ fRy19 < 13.605301 := by
  norm_num [fRy19, fRyInf, fEta, fM19, fMe, cRyInf, cHaInf, cHaJ, cMe, cC, cAlpha, cE, cUAmu]

/-- Wavelength bracket `lam_lo < fHcNm / (dE * fHa19) < lam_hi` from `0 < dE_lo < dE < dE_hi`. -/
lemma fWavelength_bounds {dE dE_lo dE_hi lam_lo lam_hi : ℝ}
    (hpos : 0 < dE_lo) (hlo : dE_lo < dE) (hhi : dE < dE_hi)
    (hlam_lo : 0 ≤ lam_lo)
    (h1 : lam_lo * (dE_hi * 27.210601) < 1239.84)
    (h2 : 1239.85 < lam_hi * (dE_lo * 27.210600)) :
    lam_lo < fHcNm / (dE * fHa19) ∧ fHcNm / (dE * fHa19) < lam_hi := by
  obtain ⟨hHa_lo, hHa_hi⟩ := fHa19_bounds
  obtain ⟨hhc_lo, hhc_hi⟩ := liHcNm_bounds
  have hdE_pos : 0 < dE := lt_trans hpos hlo
  have hHa_pos : 0 < fHa19 := lt_trans (by norm_num) hHa_lo
  have hden : 0 < dE * fHa19 := mul_pos hdE_pos hHa_pos
  have hprod_hi : dE * fHa19 < dE_hi * 27.210601 := by nlinarith only [hhi, hHa_hi, hdE_pos, hHa_pos]
  have hprod_lo : dE_lo * 27.210600 < dE * fHa19 := by nlinarith only [hpos, hlo, hHa_lo]
  have hlam_hi_pos : 0 < lam_hi := by nlinarith only [hpos, h2]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hprod_hi.le hlam_lo) (lt_trans h1 hhc_lo)
  · rw [div_lt_iff₀ hden]
    exact lt_trans hhc_hi (lt_trans h2 (mul_lt_mul_of_pos_left hprod_lo hlam_hi_pos))

/-! ### 1. F IX (`Z = 9`) spectroscopic scale bounds and non-perturbative ground-state lower bound -/

/-- At nuclear charge `Z = 9`, `4 · (1/2) · Z³ = 1458`, so the first-order `1s`, `2s`, and `2p`
shifts of `α³ m_e c²` carry exact coefficients `2916`, `729/2`, and `243/2` in the exact
ratios `24 : 3 : 1` (`729×` hydrogen and `729/512×` `O⁷⁺`). -/
theorem fluorine_ion_shift_coefficients :
    ((4 : ℚ) * (1 / 2) * 9 ^ 3 = 1458) ∧
      ((1458 : ℚ) / (1 / 2) = 2916) ∧
      ((1458 : ℚ) / 4 = 729 / 2) ∧
      ((1458 : ℚ) / 12 = 243 / 2) ∧
      ((2916 : ℚ) / (729 / 2) = 8) ∧
      ((2916 : ℚ) / (243 / 2) = 24) ∧
      ((729 / 2 : ℚ) / (243 / 2) = 3) ∧
      ((9 : ℚ) ^ 3 / 1 ^ 3 = 729) ∧
      ((9 : ℚ) ^ 3 / 8 ^ 3 = 729 / 512) ∧
      (1.42382 < (729 / 512 : ℚ) ∧ (729 / 512 : ℚ) < 1.42383) := by
  norm_num

/-- No common rescaling `1 + ε` of the Rydberg energy can simultaneously absorb the
`(n, ℓ)`-dependent first-order signed shift of `F⁸⁺` across `(2s, 2p)`. -/
theorem fluorine_ion_no_common_rescaling {lam ε : ℝ} (hlam : lam ≠ 0) :
    ¬ (-(81 : ℝ) * (1 + ε) = -81 + 5832 * lam ∧
       -(81 / 4 : ℝ) * (1 + ε) = -(81 / 4) + 729 * lam ∧
       -(81 / 4 : ℝ) * (1 + ε) = -(81 / 4) + 243 * lam) := by
  rintro ⟨_, h2s, h2p⟩
  exact hlam (by linarith)

/-- Quantitative `F⁸⁺` leading signed-channel shifts at `ℓ_C`, `r_cl`, and `ℓ_Q`
(matching Table 1 of `dst-009fluorine.tex`). Note that `ℓ_E / a_μ = η (ℓ_E / a₀)`. -/
theorem fluorine_ion_scale_exclusion_brackets :
    let dE1s_lC : ℝ := 8 * 729 * fRy19 * (fAlpha * fEta)
    let dE2s2p_lC : ℝ := (2 / 3 : ℝ) * 729 * fRy19 * (fAlpha * fEta)
    let dE1s_rcl : ℝ := 8 * 729 * fRy19 * (fAlpha ^ 2 * fEta)
    let dE2s2p_rcl : ℝ := (2 / 3 : ℝ) * 729 * fRy19 * (fAlpha ^ 2 * fEta)
    let dE1s_lQ_ub : ℝ := 8 * 729 * fRy19 * (2.61e-26 : ℝ)
    let dE2s2p_lQ_ub : ℝ := (2 / 3 : ℝ) * 729 * fRy19 * (2.61e-26 : ℝ)
    578.99 < dE1s_lC ∧ dE1s_lC < 579.01 ∧
      48.249 < dE2s2p_lC ∧ dE2s2p_lC < 48.251 ∧
      4.2251 < dE1s_rcl ∧ dE1s_rcl < 4.2253 ∧
      0.35209 < dE2s2p_rcl ∧ dE2s2p_rcl < 0.35211 ∧
      dE1s_lQ_ub < 2.08e-21 ∧
      dE2s2p_lQ_ub < 1.74e-22 := by
  norm_num [fRy19, fRyInf, fHaInf, fHaJ, fEta, fM19, fMe, fAlpha, cAlpha, cMe, cC, cE, cUAmu]

/-- **Spectral-variance (Temple) rearrangement identity for the non-perturbative ground-state
comparison bound.**
Whenever a Hamiltonian has mean `μ = -B + p w B` below the first excited threshold `E₁ ≥ -B/4`
(i.e. `p w < 3/4`) and variance `σ² = p(1 - p) w² B²`, the Temple spectral-variance inequality
`(μ - E₀)(E₁ - μ) ≤ σ²` implies
`E₀ + B ≥ B [p w - p(1 - p) w² / (3/4 - p w)]`. -/
theorem fluorine_temple_ground_lower_bound {B p w E0 E1 : ℝ}
    (hB : 0 < B) (hEdge : -B / 4 ≤ E1) (hgap : p * w < 3 / 4)
    (htemple : ((-B + p * w * B) - E0) * (E1 - (-B + p * w * B)) ≤ p * (1 - p) * w ^ 2 * B ^ 2)
    (hE0_le : E0 ≤ -B + p * w * B) :
    B * (p * w - p * (1 - p) * w ^ 2 / (3 / 4 - p * w)) ≤ E0 + B := by
  have hden_pos : 0 < (3 / 4 - p * w) * B := by nlinarith
  have hE1_ge : (3 / 4 - p * w) * B ≤ E1 - (-B + p * w * B) := by linarith
  have hnonneg : 0 ≤ (-B + p * w * B) - E0 := by linarith
  have hstep : ((-B + p * w * B) - E0) * ((3 / 4 - p * w) * B) ≤ p * (1 - p) * w ^ 2 * B ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_left hE1_ge hnonneg) htemple
  have hdiv : (-B + p * w * B) - E0 ≤ p * (1 - p) * w ^ 2 * B ^ 2 / ((3 / 4 - p * w) * B) :=
    (le_div_iff₀ hden_pos).mpr hstep
  have hcancel : p * (1 - p) * w ^ 2 * B ^ 2 / ((3 / 4 - p * w) * B) =
      B * (p * (1 - p) * w ^ 2 / (3 / 4 - p * w)) := by
    have hBne : B ≠ 0 := hB.ne'
    have hgapne : (3 / 4 - p * w) ≠ 0 := by linarith
    field_simp [hBne, hgapne]
  rw [hcancel] at hdiv
  linarith

/-- Non-perturbative `F⁸⁺` ground-state lower bounds at `ℓ_C` (`> 40.92 eV`) and `r_cl`
(`> 0.341 eV`), both strictly exceeding the `0.103 eV` margin between the reduced-mass Dirac
and reference bindings. -/
theorem fluorine_nonperturbative_exclusion_brackets :
    let B : ℝ := 81 * fRy19
    let p : ℝ := 1 - 5 * Real.exp (-2)
    let wC : ℝ := 18 * fEta * fAlpha
    let wr : ℝ := 18 * fEta * fAlpha ^ 2
    let lbC : ℝ := B * (p * wC - p * (1 - p) * wC ^ 2 / (3 / 4 - p * wC))
    let lbr : ℝ := B * (p * wr - p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr))
    0.3233 < p ∧ p < 0.3234 ∧
      40.92 < lbC ∧ lbC < 40.93 ∧
      0.3411 < lbr ∧ lbr < 0.3413 ∧
      0.103 < lbr := by
  dsimp only
  -- Bound exp(2) via Taylor partial sum and remainder on exp(1)^2
  have hexp1_lo : (2.718281 : ℝ) < Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 11
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have hexp1_hi : Real.exp 1 < (2.718282 : ℝ) := by
    have h := Real.exp_bound (x := (1 : ℝ)) (n := 11) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num at h1; linarith
  have hexp2_eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hexp2_lo : (7.389051 : ℝ) < Real.exp 2 := by rw [hexp2_eq]; nlinarith only [hexp1_lo]
  have hexp2_hi : Real.exp 2 < (7.389058 : ℝ) := by rw [hexp2_eq]; nlinarith only [hexp1_lo, hexp1_hi]
  have hexpm2_lo : (0.1353352 : ℝ) < Real.exp (-2) := by
    rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos 2)]
    nlinarith only [hexp2_hi]
  have hexpm2_hi : Real.exp (-2) < (0.1353354 : ℝ) := by
    rw [Real.exp_neg, ← one_div, div_lt_iff₀ (Real.exp_pos 2)]
    nlinarith only [hexp2_lo]
  set p : ℝ := 1 - 5 * Real.exp (-2)
  have hp_lo : (0.323322 : ℝ) < p := by dsimp [p]; linarith
  have hp_hi : p < (0.323325 : ℝ) := by dsimp [p]; linarith
  have hp_tight_lo : (0.3233 : ℝ) < p := by linarith
  have hp_tight_hi : p < (0.3234 : ℝ) := by linarith
  have hp1p_lo : (0.218784 : ℝ) < p * (1 - p) := by
    have h1 : (0 : ℝ) < (p - 0.323322) * (0.323325 - p) := mul_pos (by linarith) (by linarith)
    nlinarith
  have hp1p_hi : p * (1 - p) < (0.218787 : ℝ) := by
    have h1 : (0 : ℝ) < (p - 0.323322) * (0.323325 - p) := mul_pos (by linarith) (by linarith)
    nlinarith
  obtain ⟨hRy_lo, hRy_hi⟩ := fRy19_bounds
  obtain ⟨_, _, hEta_lo, hEta_hi⟩ := fMassRatio_bounds
  set B : ℝ := 81 * fRy19
  have hB_lo : (1102.029 : ℝ) < B := by dsimp [B]; nlinarith only [hRy_lo]
  have hB_hi : B < (1102.030 : ℝ) := by dsimp [B]; nlinarith only [hRy_hi]
  set wC : ℝ := 18 * fEta * fAlpha
  have hwC_lo : (0.131348 : ℝ) < wC := by
    dsimp [wC, fAlpha, cAlpha]; nlinarith only [hEta_lo]
  have hwC_hi : wC < (0.131350 : ℝ) := by
    dsimp [wC, fAlpha, cAlpha]; nlinarith only [hEta_hi]
  set wr : ℝ := 18 * fEta * fAlpha ^ 2
  have hwr_lo : (0.00095849 : ℝ) < wr := by
    dsimp [wr, fAlpha, cAlpha]; nlinarith only [hEta_lo]
  have hwr_hi : wr < (0.00095851 : ℝ) := by
    dsimp [wr, fAlpha, cAlpha]; nlinarith only [hEta_hi]
  -- Evaluate lbC
  have hdenC_lo : (0.707529 : ℝ) < 3 / 4 - p * wC := by nlinarith only [hp_hi, hwC_hi]
  have hdenC_hi : 3 / 4 - p * wC < (0.707533 : ℝ) := by nlinarith only [hp_lo, hwC_lo]
  have hdenC_pos : (0 : ℝ) < 3 / 4 - p * wC := lt_trans (by norm_num) hdenC_lo
  have hnumC_lo : (0.0037745 : ℝ) < p * (1 - p) * wC ^ 2 := by
    have hw2_lo : (0.0172522 : ℝ) < wC ^ 2 := by nlinarith only [hwC_lo]
    nlinarith only [hp1p_lo, hw2_lo]
  have hnumC_hi : p * (1 - p) * wC ^ 2 < (0.0037749 : ℝ) := by
    have hw2_hi : wC ^ 2 < (0.0172529 : ℝ) := by nlinarith only [hwC_lo, hwC_hi]
    nlinarith only [hp1p_hi, hw2_hi]
  have hqC_lo : (0.0053347 : ℝ) < p * (1 - p) * wC ^ 2 / (3 / 4 - p * wC) := by
    rw [lt_div_iff₀ hdenC_pos]; nlinarith only [hnumC_lo, hdenC_hi]
  have hqC_hi : p * (1 - p) * wC ^ 2 / (3 / 4 - p * wC) < (0.0053354 : ℝ) := by
    rw [div_lt_iff₀ hdenC_pos]; nlinarith only [hnumC_hi, hdenC_lo]
  have hbrC_lo : (0.037132 : ℝ) < p * wC - p * (1 - p) * wC ^ 2 / (3 / 4 - p * wC) := by
    nlinarith only [hp_lo, hwC_lo, hqC_hi]
  have hbrC_hi : p * wC - p * (1 - p) * wC ^ 2 / (3 / 4 - p * wC) < (0.037135 : ℝ) := by
    nlinarith only [hp_hi, hwC_hi, hqC_lo]
  -- Evaluate lbr
  have hdenr_lo : (0.7496 : ℝ) < 3 / 4 - p * wr := by nlinarith only [hp_hi, hwr_hi]
  have hdenr_hi : 3 / 4 - p * wr < (0.7498 : ℝ) := by nlinarith only [hp_lo, hwr_lo]
  have hdenr_pos : (0 : ℝ) < 3 / 4 - p * wr := lt_trans (by norm_num) hdenr_lo
  have hnumr_lo : (2.00e-7 : ℝ) < p * (1 - p) * wr ^ 2 := by
    have hw2_lo : (9.187e-7 : ℝ) < wr ^ 2 := by nlinarith only [hwr_lo]
    nlinarith only [hp1p_lo, hw2_lo]
  have hnumr_hi : p * (1 - p) * wr ^ 2 < (2.02e-7 : ℝ) := by
    have hw2_hi : wr ^ 2 < (9.188e-7 : ℝ) := by nlinarith only [hwr_lo, hwr_hi]
    nlinarith only [hp1p_hi, hw2_hi]
  have hqr_lo : (2.66e-7 : ℝ) < p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr) := by
    rw [lt_div_iff₀ hdenr_pos]; nlinarith only [hnumr_lo, hdenr_hi]
  have hqr_hi : p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr) < (2.70e-7 : ℝ) := by
    rw [div_lt_iff₀ hdenr_pos]; nlinarith only [hnumr_hi, hdenr_lo]
  have hbrr_lo : (0.0003096 : ℝ) < p * wr - p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr) := by
    nlinarith only [hp_lo, hwr_lo, hqr_hi]
  have hbrr_hi : p * wr - p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr) < (0.0003097 : ℝ) := by
    nlinarith only [hp_hi, hwr_hi, hqr_lo]
  have hlbr_lo : (0.3411 : ℝ) < B * (p * wr - p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr)) := by
    nlinarith only [hB_lo, hbrr_lo]
  refine ⟨hp_tight_lo, hp_tight_hi,
    by nlinarith only [hB_lo, hbrC_lo], by nlinarith only [hB_hi, hbrC_hi],
    hlbr_lo, by nlinarith only [hB_hi, hbrr_hi], by linarith⟩

/-! ### 2. Classical nine-charge geometry (`D_{3h}` vs `D_{7h}`) and `Z = 9` kinetic exclusion -/

/-- Tricapped trigonal prism (`D_{3h}`) witness height `h = 0.7036484`, with cylindrical radius
`b = √(1 - h²)`. -/
noncomputable abbrev fPrismH : ℝ := 7036484 / 10000000
noncomputable abbrev fPrismB : ℝ := Real.sqrt (1 - fPrismH ^ 2)

/-- Elementary alternating Taylor bounds for `sin t` on `t ≥ 0` up to degree 9. -/
private lemma sin_taylor_deg9_bounds {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 ≤ Real.sin t ∧
    Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 := by
  have step : ∀ (f f' : ℝ → ℝ), (∀ x, HasDerivAt f (f' x) x) → f 0 = 0 →
      (∀ x ≥ 0, 0 ≤ f' x) → ∀ x ≥ 0, 0 ≤ f x := by
    intro f f' hderiv hf0 hnonneg x hx
    have hcont : ContinuousOn f (Set.Icc 0 x) :=
      (continuous_iff_continuousAt.mpr fun u => (hderiv u).continuousAt).continuousOn
    have hdiff : DifferentiableOn ℝ f (interior (Set.Icc 0 x)) :=
      fun u _ => (hderiv u).differentiableAt.differentiableWithinAt
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hcont hdiff (fun u hu => by
      rw [(hderiv u).deriv]
      rw [interior_Icc] at hu
      exact hnonneg u hu.1.le)
    have := hmono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
    linarith
  have h1 : ∀ x ≥ (0 : ℝ), 0 ≤ x - Real.sin x := fun x hx => by linarith [Real.sin_le hx]
  have h2 : ∀ x ≥ (0 : ℝ), 0 ≤ Real.cos x - (1 - x ^ 2 / 2) :=
    step _ (fun u => u - Real.sin u) (fun u => by
      have := (Real.hasDerivAt_cos u).sub
        ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2))
      convert this using 1; ring) (by simp) h1
  have h3 : ∀ x ≥ (0 : ℝ), 0 ≤ Real.sin x - (x - x ^ 3 / 6) :=
    step _ (fun u => Real.cos u - (1 - u ^ 2 / 2)) (fun u => by
      have := (Real.hasDerivAt_sin u).sub
        ((hasDerivAt_id' u).sub ((hasDerivAt_pow 3 u).div_const 6))
      convert this using 1; ring) (by simp) h2
  have h4 : ∀ x ≥ (0 : ℝ), 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x :=
    step _ (fun u => Real.sin u - (u - u ^ 3 / 6)) (fun u => by
      have := (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
        ((hasDerivAt_pow 4 u).div_const 24)).sub (Real.hasDerivAt_cos u)
      convert this using 1; ring) (by simp) h3
  have h5 : ∀ x ≥ (0 : ℝ), 0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x :=
    step _ (fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u) (fun u => by
      have := (((hasDerivAt_id' u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
        ((hasDerivAt_pow 5 u).div_const 120)).sub (Real.hasDerivAt_sin u)
      convert this using 1; ring) (by simp) h4
  have h6 : ∀ x ≥ (0 : ℝ), 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) :=
    step _ (fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u) (fun u => by
      have := (Real.hasDerivAt_cos u).sub
        ((((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
          ((hasDerivAt_pow 4 u).div_const 24)).sub ((hasDerivAt_pow 6 u).div_const 720))
      convert this using 1; ring) (by simp) h5
  have h7 : ∀ x ≥ (0 : ℝ), 0 ≤ Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) :=
    step _ (fun u => Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)) (fun u => by
      have := (Real.hasDerivAt_sin u).sub
        ((((hasDerivAt_id' u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
          ((hasDerivAt_pow 5 u).div_const 120)).sub ((hasDerivAt_pow 7 u).div_const 5040))
      convert this using 1; ring) (by simp) h6
  have h8 : ∀ x ≥ (0 : ℝ),
      0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x :=
    step _ (fun u => Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)) (fun u => by
      have := (((((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
        ((hasDerivAt_pow 4 u).div_const 24)).sub ((hasDerivAt_pow 6 u).div_const 720)).add
        ((hasDerivAt_pow 8 u).div_const 40320)).sub (Real.hasDerivAt_cos u)
      convert this using 1; ring) (by simp) h7
  have h9 : ∀ x ≥ (0 : ℝ),
      0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) - Real.sin x :=
    step _ (fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320) - Real.cos u)
      (fun u => by
        have := (((((hasDerivAt_id' u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
          ((hasDerivAt_pow 5 u).div_const 120)).sub ((hasDerivAt_pow 7 u).div_const 5040)).add
          ((hasDerivAt_pow 9 u).div_const 362880)).sub (Real.hasDerivAt_sin u)
        convert this using 1; ring) (by simp) h8
  exact ⟨by linarith [h7 t ht], by linarith [h9 t ht]⟩

/-- Pair-count and far-field Coulomb ordering of the nine-charge tricapped trigonal prism (`D_{3h}`)
and heptagonal bipyramid (`D_{7h}`): both have `C(9,2) = 36` pairs, and
`C_far(D_{3h}) ∈ (2.8622, 2.8623) < C_far(D_{7h}) ∈ (2.9480, 2.9482) < 9`. -/
theorem fluorine_nine_charge_far_coefficients :
    let c3h : ℝ := (6 / (Real.sqrt 3 * fPrismB) + 3 / Real.sqrt 3 + 3 / (2 * fPrismH) +
      6 / Real.sqrt (3 + fPrismH ^ 2) + 12 / Real.sqrt (2 - fPrismB) +
      6 / Real.sqrt (2 + 2 * fPrismB)) / 9
    let c7h : ℝ := (1 / 2 + 14 / Real.sqrt 2 +
      7 / (2 * Real.sin (π / 7)) + 7 / (2 * Real.sin (2 * π / 7)) +
      7 / (2 * Real.sin (3 * π / 7))) / 9
    (6 + 3 + 3 + 6 + 12 + 6 = 36) ∧
      (1 + 14 + 7 + 7 + 7 = 36) ∧
      Nat.choose 9 2 = 36 ∧
      (2.8622 : ℝ) < c3h ∧ c3h < 2.8623 ∧
      (2.9480 : ℝ) < c7h ∧ c7h < 2.9482 ∧
      c3h < c7h ∧ c7h < 9 := by
  dsimp only
  -- Bound fPrismB and all six D3h chords
  have hb_lo : (0.710548 : ℝ) < fPrismB := by
    unfold fPrismB fPrismH; rw [lt_sqrt (by norm_num)]; norm_num
  have hb_hi : fPrismB < (0.710549 : ℝ) := by
    unfold fPrismB fPrismH; rw [sqrt_lt' (by norm_num)]; norm_num
  have h3lo : (1.732050 : ℝ) < Real.sqrt 3 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h3hi : Real.sqrt 3 < (1.732051 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have h2lo : (1.414213 : ℝ) < Real.sqrt 2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h2hi : Real.sqrt 2 < (1.414214 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have hd1_lo : (1.230704 : ℝ) < Real.sqrt 3 * fPrismB := by nlinarith only [h3lo, hb_lo]
  have hd1_hi : Real.sqrt 3 * fPrismB < (1.230708 : ℝ) := by nlinarith only [h3hi, hb_hi, hb_lo]
  set d4 : ℝ := Real.sqrt (3 + fPrismH ^ 2)
  have hd4_lo : (1.869524 : ℝ) < d4 := by
    dsimp [d4, fPrismH]; rw [lt_sqrt (by norm_num)]; norm_num
  have hd4_hi : d4 < (1.869525 : ℝ) := by
    dsimp [d4, fPrismH]; rw [sqrt_lt' (by norm_num)]; norm_num
  have hd5_lo : (1.135539 : ℝ) < Real.sqrt (2 - fPrismB) := by
    rw [lt_sqrt (by norm_num)]; nlinarith only [hb_hi]
  have hd5_hi : Real.sqrt (2 - fPrismB) < (1.135541 : ℝ) := by
    rw [sqrt_lt' (by norm_num)]; nlinarith only [hb_lo]
  have hd6_lo : (1.849620 : ℝ) < Real.sqrt (2 + 2 * fPrismB) := by
    rw [lt_sqrt (by norm_num)]; nlinarith only [hb_lo]
  have hd6_hi : Real.sqrt (2 + 2 * fPrismB) < (1.849622 : ℝ) := by
    rw [sqrt_lt' (by norm_num)]; nlinarith only [hb_hi]
  -- Six quotients for D3h
  have t1_lo : (4.87524 : ℝ) < 6 / (Real.sqrt 3 * fPrismB) := by
    rw [lt_div_iff₀ (by linarith only [hd1_lo])]; nlinarith only [hd1_hi]
  have t1_hi : 6 / (Real.sqrt 3 * fPrismB) < (4.87526 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hd1_lo])]; nlinarith only [hd1_lo]
  have t2_lo : (1.73205 : ℝ) < 3 / Real.sqrt 3 := by
    rw [lt_div_iff₀ (by linarith only [h3lo])]; nlinarith only [h3hi]
  have t2_hi : 3 / Real.sqrt 3 < (1.73206 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [h3lo])]; nlinarith only [h3lo]
  have t3_lo : (2.13174 : ℝ) < 3 / (2 * fPrismH) := by unfold fPrismH; norm_num
  have t3_hi : 3 / (2 * fPrismH) < (2.13175 : ℝ) := by unfold fPrismH; norm_num
  have t4_lo : (3.20937 : ℝ) < 6 / d4 := by
    rw [lt_div_iff₀ (by linarith only [hd4_lo])]; nlinarith only [hd4_hi]
  have t4_hi : 6 / d4 < (3.20938 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hd4_lo])]; nlinarith only [hd4_lo]
  have t5_lo : (10.56764 : ℝ) < 12 / Real.sqrt (2 - fPrismB) := by
    rw [lt_div_iff₀ (by linarith only [hd5_lo])]; nlinarith only [hd5_hi]
  have t5_hi : 12 / Real.sqrt (2 - fPrismB) < (10.56768 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hd5_lo])]; nlinarith only [hd5_lo]
  have t6_lo : (3.24390 : ℝ) < 6 / Real.sqrt (2 + 2 * fPrismB) := by
    rw [lt_div_iff₀ (by linarith only [hd6_lo])]; nlinarith only [hd6_hi]
  have t6_hi : 6 / Real.sqrt (2 + 2 * fPrismB) < (3.24392 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hd6_lo])]; nlinarith only [hd6_lo]
  have hc3h_lo : (2.8622 : ℝ) < (6 / (Real.sqrt 3 * fPrismB) + 3 / Real.sqrt 3 + 3 / (2 * fPrismH) +
      6 / d4 + 12 / Real.sqrt (2 - fPrismB) + 6 / Real.sqrt (2 + 2 * fPrismB)) / 9 := by
    linarith only [t1_lo, t2_lo, t3_lo, t4_lo, t5_lo, t6_lo]
  have hc3h_hi : (6 / (Real.sqrt 3 * fPrismB) + 3 / Real.sqrt 3 + 3 / (2 * fPrismH) +
      6 / d4 + 12 / Real.sqrt (2 - fPrismB) + 6 / Real.sqrt (2 + 2 * fPrismB)) / 9 < (2.8623 : ℝ) := by
    linarith only [t1_hi, t2_hi, t3_hi, t4_hi, t5_hi, t6_hi]
  -- Bound sin(k*pi/7) for k = 1, 2, 3 via Real.pi_gt_d6 / Real.pi_lt_d6 and degree-9 Taylor bounds
  have hpi_lo : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := pi_lt_d6
  have hmono : StrictMonoOn Real.sin (Set.Icc (0 : ℝ) (π / 2)) :=
    Real.strictMonoOn_sin.mono (Set.Icc_subset_Icc (by linarith [Real.pi_pos]) le_rfl)
  -- sin(pi/7): pi/7 in (0.448798, 0.448800)
  have hs1_lo : (0.43388 : ℝ) < Real.sin (π / 7) := by
    have h1 := (sin_taylor_deg9_bounds (t := (0.448798 : ℝ)) (by norm_num)).1
    have hnum : (0.43388 : ℝ) < (0.448798 : ℝ) - (0.448798 : ℝ) ^ 3 / 6 +
        (0.448798 : ℝ) ^ 5 / 120 - (0.448798 : ℝ) ^ 7 / 5040 := by norm_num
    exact lt_trans (lt_of_lt_of_le hnum h1)
      (hmono ⟨by norm_num, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith))
  have hs1_hi : Real.sin (π / 7) < (0.43389 : ℝ) := by
    have h1 := (sin_taylor_deg9_bounds (t := (0.448800 : ℝ)) (by norm_num)).2
    have hnum : (0.448800 : ℝ) - (0.448800 : ℝ) ^ 3 / 6 + (0.448800 : ℝ) ^ 5 / 120 -
        (0.448800 : ℝ) ^ 7 / 5040 + (0.448800 : ℝ) ^ 9 / 362880 < (0.43389 : ℝ) := by norm_num
    exact lt_of_lt_of_le (hmono ⟨by linarith, by linarith⟩ ⟨by norm_num, by linarith⟩ (by linarith))
      (le_trans h1 hnum.le)
  -- sin(2*pi/7): 2*pi/7 in (0.897597, 0.897599)
  have hs2_lo : (0.78182 : ℝ) < Real.sin (2 * π / 7) := by
    have h1 := (sin_taylor_deg9_bounds (t := (0.897597 : ℝ)) (by norm_num)).1
    have hnum : (0.78182 : ℝ) < (0.897597 : ℝ) - (0.897597 : ℝ) ^ 3 / 6 +
        (0.897597 : ℝ) ^ 5 / 120 - (0.897597 : ℝ) ^ 7 / 5040 := by norm_num
    exact lt_trans (lt_of_lt_of_le hnum h1)
      (hmono ⟨by norm_num, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith))
  have hs2_hi : Real.sin (2 * π / 7) < (0.78184 : ℝ) := by
    have h1 := (sin_taylor_deg9_bounds (t := (0.897599 : ℝ)) (by norm_num)).2
    have hnum : (0.897599 : ℝ) - (0.897599 : ℝ) ^ 3 / 6 + (0.897599 : ℝ) ^ 5 / 120 -
        (0.897599 : ℝ) ^ 7 / 5040 + (0.897599 : ℝ) ^ 9 / 362880 < (0.78184 : ℝ) := by norm_num
    exact lt_of_lt_of_le (hmono ⟨by linarith, by linarith⟩ ⟨by norm_num, by linarith⟩ (by linarith))
      (le_trans h1 hnum.le)
  -- sin(3*pi/7): 3*pi/7 in (1.346396, 1.346398)
  have hs3_lo : (0.97488 : ℝ) < Real.sin (3 * π / 7) := by
    have h1 := (sin_taylor_deg9_bounds (t := (1.346396 : ℝ)) (by norm_num)).1
    have hnum : (0.97488 : ℝ) < (1.346396 : ℝ) - (1.346396 : ℝ) ^ 3 / 6 +
        (1.346396 : ℝ) ^ 5 / 120 - (1.346396 : ℝ) ^ 7 / 5040 := by norm_num
    exact lt_trans (lt_of_lt_of_le hnum h1)
      (hmono ⟨by norm_num, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith))
  have hs3_hi : Real.sin (3 * π / 7) < (0.97494 : ℝ) := by
    have h1 := (sin_taylor_deg9_bounds (t := (1.346398 : ℝ)) (by norm_num)).2
    have hnum : (1.346398 : ℝ) - (1.346398 : ℝ) ^ 3 / 6 + (1.346398 : ℝ) ^ 5 / 120 -
        (1.346398 : ℝ) ^ 7 / 5040 + (1.346398 : ℝ) ^ 9 / 362880 < (0.97494 : ℝ) := by norm_num
    exact lt_of_lt_of_le (hmono ⟨by linarith, by linarith⟩ ⟨by norm_num, by linarith⟩ (by linarith))
      (le_trans h1 hnum.le)
  -- Five quotients for D7h
  have u2_lo : (9.89948 : ℝ) < 14 / Real.sqrt 2 := by
    rw [lt_div_iff₀ (by linarith only [h2lo])]; nlinarith only [h2hi]
  have u2_hi : 14 / Real.sqrt 2 < (9.89950 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [h2lo])]; nlinarith only [h2lo]
  have u3_lo : (8.06656 : ℝ) < 7 / (2 * Real.sin (π / 7)) := by
    rw [lt_div_iff₀ (by linarith only [hs1_lo])]; nlinarith only [hs1_hi]
  have u3_hi : 7 / (2 * Real.sin (π / 7)) < (8.06675 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hs1_lo])]; nlinarith only [hs1_lo]
  have u4_lo : (4.47661 : ℝ) < 7 / (2 * Real.sin (2 * π / 7)) := by
    rw [lt_div_iff₀ (by linarith only [hs2_lo])]; nlinarith only [hs2_hi]
  have u4_hi : 7 / (2 * Real.sin (2 * π / 7)) < (4.47674 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hs2_lo])]; nlinarith only [hs2_lo]
  have u5_lo : (3.58996 : ℝ) < 7 / (2 * Real.sin (3 * π / 7)) := by
    rw [lt_div_iff₀ (by linarith only [hs3_lo])]; nlinarith only [hs3_hi]
  have u5_hi : 7 / (2 * Real.sin (3 * π / 7)) < (3.59020 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hs3_lo])]; nlinarith only [hs3_lo]
  have hc7h_lo : (2.9480 : ℝ) < (1 / 2 + 14 / Real.sqrt 2 +
      7 / (2 * Real.sin (π / 7)) + 7 / (2 * Real.sin (2 * π / 7)) +
      7 / (2 * Real.sin (3 * π / 7))) / 9 := by
    linarith only [u2_lo, u3_lo, u4_lo, u5_lo]
  have hc7h_hi : (1 / 2 + 14 / Real.sqrt 2 +
      7 / (2 * Real.sin (π / 7)) + 7 / (2 * Real.sin (2 * π / 7)) +
      7 / (2 * Real.sin (3 * π / 7))) / 9 < (2.9482 : ℝ) := by
    linarith only [u2_hi, u3_hi, u4_hi, u5_hi]
  refine ⟨by norm_num, by norm_num, by decide, hc3h_lo, hc3h_hi, hc7h_lo, hc7h_hi,
    by linarith only [hc3h_hi, hc7h_lo], by linarith only [hc7h_hi]⟩

/-- Quadratic kinetic ratio at `Z = 9`, the asymptotic `ℓ_E ≫ ℓ_C`:
`ℏ² / (2 m_e ℓ_E²)` over `9 k e² / (4 ℓ_E)` equals `2 a₀ / (9 ℓ_E)`. -/
theorem fluorine_kinetic_to_groove_ratio {ℏ me ke2 lE a0 : ℝ}
    (hme : 0 < me) (hke2 : 0 < ke2) (hlE : 0 < lE) (ha0 : a0 = ℏ ^ 2 / (me * ke2)) :
    (ℏ ^ 2 / (2 * me * lE ^ 2)) / (9 * ke2 / (4 * lE)) = 2 * a0 / (9 * lE) := by
  rw [ha0]; field_simp [hme.ne', hke2.ne', hlE.ne']; ring

/-- Brackets for the quadratic estimate at `Z = 9` on `ℓ_C`, `r_cl`, and `ℓ_Q`,
together with the relativistic ceiling `4 / (9 α) ≈ 60.9`. -/
theorem fluorine_kinetic_exclusion_brackets :
    let ratio_lC : ℝ := 2 / (9 * fAlpha)
    let ratio_rcl : ℝ := 2 / (9 * fAlpha ^ 2)
    let ratio_lQ_lb : ℝ := 2 / (9 * 2.61e-26)
    let ratio_ur : ℝ := 4 / (9 * fAlpha)
    30.45 < ratio_lC ∧ ratio_lC < 30.46 ∧
      4173 < ratio_rcl ∧ ratio_rcl < 4174 ∧
      8.51e24 < ratio_lQ_lb ∧
      60.90 < ratio_ur ∧ ratio_ur < 60.91 := by
  norm_num [fAlpha, cAlpha]

/-! ### 3. F IX (`F⁸⁺`) reduced mass, exact Dirac fine structure, and Lyman doublet -/

/-- Exact Dirac `O((Zα)²)` identities at `Z = 9` (`Z⁴ = 6561×` hydrogen's `2p` fine structure). -/
theorem fluorine_ion_dirac_identities (α Ry : ℝ) :
    (-(9 * α) ^ 2 / 1 ^ 2 * (1 / 1 - 3 / 4) * (81 * Ry / 1 ^ 2) = -(6561 / 4 : ℝ) * α ^ 2 * Ry) ∧
    (-(9 * α) ^ 2 / 2 ^ 2 * (2 / 1 - 3 / 4) * (81 * Ry / 2 ^ 2) = -(32805 / 64 : ℝ) * α ^ 2 * Ry) ∧
    (-(9 * α) ^ 2 / 2 ^ 2 * (2 / 2 - 3 / 4) * (81 * Ry / 2 ^ 2) = -(6561 / 64 : ℝ) * α ^ 2 * Ry) ∧
    (-(6561 / 64 : ℝ) * α ^ 2 * Ry - (-(32805 / 64 : ℝ) * α ^ 2 * Ry) = (6561 / 16 : ℝ) * α ^ 2 * Ry) ∧
    ((9 : ℝ) ^ 4 = 6561) ∧
    ((6561 / 16 : ℝ) / (1 / 16) = 6561) := by
  refine ⟨by ring, by ring, by ring, by ring, by norm_num, by norm_num⟩

/-- Exact reduced-mass point-Coulomb Dirac binding energy formula (Eq. 14 of `dst-009fluorine.tex`)
in eV for `Z = 9`. -/
noncomputable def fDiracBind (n : ℕ) (j : ℝ) : ℝ :=
  (fMe * fEta * fC ^ 2 / fE) *
    (1 - 1 / Real.sqrt (1 + (9 * fAlpha / ((n : ℝ) - j - 1 / 2 +
      Real.sqrt ((j + 1 / 2) ^ 2 - (9 * fAlpha) ^ 2))) ^ 2))

/-- Quantitative `F⁸⁺` spectroscopic brackets: ground Bohr radius (`5.87992 pm`), nonrelativistic
`1s` energy (`-1102.0293 eV`), exact reduced-mass Dirac bindings (`1103.22025`, `275.87953`,
`275.58164 eV`), `2p` fine structure (`0.29789 eV`), and Lyman doublet (`1.49859 / 1.49805 nm`). -/
theorem fluorine_ion_dirac_exact_brackets :
    let a_F8p_pm : ℝ := (fA0 * 1e12 / 9) / fEta
    let E1s_nr : ℝ := -81 * fRy19
    let B1s : ℝ := fDiracBind 1 (1 / 2)
    let B2p12 : ℝ := fDiracBind 2 (1 / 2)
    let B2p32 : ℝ := fDiracBind 2 (3 / 2)
    let lam1 : ℝ := fHcNm / (B1s - B2p12)
    let lam2 : ℝ := fHcNm / (B1s - B2p32)
    5.87991 < a_F8p_pm ∧ a_F8p_pm < 5.87993 ∧
      -1102.0294 < E1s_nr ∧ E1s_nr < -1102.0292 ∧
      1103.219 < B1s ∧ B1s < 1103.221 ∧
      275.879 < B2p12 ∧ B2p12 < 275.880 ∧
      275.581 < B2p32 ∧ B2p32 < 275.582 ∧
      0.2978 < B2p12 - B2p32 ∧ B2p12 - B2p32 < 0.2980 ∧
      1.49858 < lam1 ∧ lam1 < 1.49860 ∧
      1.49804 < lam2 ∧ lam2 < 1.49806 := by
  dsimp only
  have hmc2_lo : (510984.19 : ℝ) < fMe * fEta * fC ^ 2 / fE := by
    norm_num [fMe, fEta, fM19, fC, fE, cMe, cC, cE, cUAmu]
  have hmc2_hi : fMe * fEta * fC ^ 2 / fE < (510984.20 : ℝ) := by
    norm_num [fMe, fEta, fM19, fC, fE, cMe, cC, cE, cUAmu]
  -- Helper: √(1 - (9α)²) = √(1 - 0.004313359710...)
  have hza2_lo : (0.00431335970 : ℝ) < (9 * fAlpha) ^ 2 := by norm_num [fAlpha, cAlpha]
  have hza2_hi : (9 * fAlpha) ^ 2 < (0.00431335972 : ℝ) := by norm_num [fAlpha, cAlpha]
  have hg1_lo : (0.99784098947 : ℝ) < Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (9 * fAlpha) ^ 2) := by
    rw [lt_sqrt (by norm_num)]; linarith only [hza2_hi]
  have hg1_hi : Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (9 * fAlpha) ^ 2) < (0.99784098950 : ℝ) := by
    rw [sqrt_lt' (by norm_num)]; linarith only [hza2_lo]
  have hg2_lo : (1.99892136920 : ℝ) < Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (9 * fAlpha) ^ 2) := by
    rw [lt_sqrt (by norm_num)]; linarith only [hza2_hi]
  have hg2_hi : Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (9 * fAlpha) ^ 2) < (1.99892136923 : ℝ) := by
    rw [sqrt_lt' (by norm_num)]; linarith only [hza2_lo]
  -- 1s_{1/2}: 1/sqrt(1 + (9α/g1)^2) = g1 since g1^2 + (9α)^2 = 1!
  have h1s_id : fDiracBind 1 (1 / 2) =
      (fMe * fEta * fC ^ 2 / fE) * (1 - Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (9 * fAlpha) ^ 2)) := by
    unfold fDiracBind
    set g1 := Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (9 * fAlpha) ^ 2)
    have hg1_pos : 0 < g1 := lt_trans (by norm_num) hg1_lo
    have hg1_sq : g1 ^ 2 = 1 - (9 * fAlpha) ^ 2 := by
      dsimp [g1]; rw [Real.sq_sqrt (by linarith only [hza2_hi])]; ring
    have hdenom : (1 : ℝ) - 1 / 2 - 1 / 2 + g1 = g1 := by ring
    have hrad : 1 + (9 * fAlpha / g1) ^ 2 = (1 / g1) ^ 2 := by
      have hgne : g1 ≠ 0 := hg1_pos.ne'
      field_simp [hgne]; linarith only [hg1_sq]
    have hsq : Real.sqrt (1 + (9 * fAlpha / g1) ^ 2) = 1 / g1 := by
      rw [hrad, Real.sqrt_sq (by positivity)]
    have hsimp : 1 / (1 / g1) = g1 := by field_simp [hg1_pos.ne']
    simp only [Nat.cast_one]
    rw [hdenom, hsq, hsimp]
  have hB1s_lo : (1103.219 : ℝ) < fDiracBind 1 (1 / 2) := by
    rw [h1s_id]; nlinarith only [hmc2_lo, hg1_hi]
  have hB1s_hi : fDiracBind 1 (1 / 2) < (1103.221 : ℝ) := by
    rw [h1s_id]; nlinarith only [hmc2_hi, hg1_lo]
  -- 2p_{1/2}: denom = 1 + g1, 1 + (9α/(1+g1))^2 = 2/(1+g1) since (9α)^2 = 1 - g1^2 = (1-g1)(1+g1)!
  have h2p12_id : fDiracBind 2 (1 / 2) =
      (fMe * fEta * fC ^ 2 / fE) *
        (1 - Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (9 * fAlpha) ^ 2)) / 2)) := by
    unfold fDiracBind
    set g1 := Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (9 * fAlpha) ^ 2)
    have hg1_pos : 0 < 1 + g1 := by linarith only [hg1_lo]
    have hg1_sq : g1 ^ 2 = 1 - (9 * fAlpha) ^ 2 := by
      dsimp [g1]; rw [Real.sq_sqrt (by linarith only [hza2_hi])]; ring
    have hdenom : (2 : ℝ) - 1 / 2 - 1 / 2 + g1 = 1 + g1 := by ring
    have hrad : 1 + (9 * fAlpha / (1 + g1)) ^ 2 = 2 / (1 + g1) := by
      have hne : 1 + g1 ≠ 0 := hg1_pos.ne'
      field_simp [hne]; nlinarith only [hg1_sq]
    have hinv : 1 / Real.sqrt (2 / (1 + g1)) = Real.sqrt ((1 + g1) / 2) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_div hg1_pos.le]
      have h2ne : Real.sqrt 2 ≠ 0 := by positivity
      have hgne : Real.sqrt (1 + g1) ≠ 0 := by positivity
      field_simp [h2ne, hgne]
    simp only [Nat.cast_ofNat]
    rw [hdenom, hrad, hinv]
  have hs2p12_lo : (0.99946010160 : ℝ) <
      Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (9 * fAlpha) ^ 2)) / 2) := by
    rw [lt_sqrt (by norm_num)]; linarith only [hg1_lo]
  have hs2p12_hi : Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (9 * fAlpha) ^ 2)) / 2) <
      (0.99946010166 : ℝ) := by
    rw [sqrt_lt' (by norm_num)]; linarith only [hg1_hi]
  have hB2p12_lo : (275.879 : ℝ) < fDiracBind 2 (1 / 2) := by
    rw [h2p12_id]; nlinarith only [hmc2_lo, hs2p12_hi]
  have hB2p12_hi : fDiracBind 2 (1 / 2) < (275.880 : ℝ) := by
    rw [h2p12_id]; nlinarith only [hmc2_hi, hs2p12_lo]
  -- 2p_{3/2}: denom = g2, 1 + (9α/g2)^2 = 4/g2^2 since g2^2 + (9α)^2 = 4!
  have h2p32_id : fDiracBind 2 (3 / 2) =
      (fMe * fEta * fC ^ 2 / fE) *
        (1 - Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (9 * fAlpha) ^ 2) / 2) := by
    unfold fDiracBind
    set g2 := Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (9 * fAlpha) ^ 2)
    have hg2_pos : 0 < g2 := lt_trans (by norm_num) hg2_lo
    have hg2_sq : g2 ^ 2 = 4 - (9 * fAlpha) ^ 2 := by
      dsimp [g2]; rw [Real.sq_sqrt (by linarith only [hza2_hi])]; ring
    have hdenom : (2 : ℝ) - 3 / 2 - 1 / 2 + g2 = g2 := by ring
    have hrad : 1 + (9 * fAlpha / g2) ^ 2 = (2 / g2) ^ 2 := by
      have hne : g2 ≠ 0 := hg2_pos.ne'
      field_simp [hne]; linarith only [hg2_sq]
    have hsq : Real.sqrt (1 + (9 * fAlpha / g2) ^ 2) = 2 / g2 := by
      rw [hrad, Real.sqrt_sq (by positivity)]
    have hsimp : 1 / (2 / g2) = g2 / 2 := by field_simp [hg2_pos.ne']
    simp only [Nat.cast_ofNat]
    rw [hdenom, hsq, hsimp]
  have hB2p32_lo : (275.581 : ℝ) < fDiracBind 2 (3 / 2) := by
    rw [h2p32_id]; nlinarith only [hmc2_lo, hg2_hi]
  have hB2p32_hi : fDiracBind 2 (3 / 2) < (275.582 : ℝ) := by
    rw [h2p32_id]; nlinarith only [hmc2_hi, hg2_lo]
  -- Fine structure interval and Lyman wavelengths
  have hfs_lo : (0.2978 : ℝ) < fDiracBind 2 (1 / 2) - fDiracBind 2 (3 / 2) := by
    rw [h2p12_id, h2p32_id]
    have hgap : (0.0000005829 : ℝ) <
        Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (9 * fAlpha) ^ 2) / 2 -
        Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (9 * fAlpha) ^ 2)) / 2) := by
      linarith only [hs2p12_hi, hg2_lo]
    have hfac :
        (fMe * fEta * fC ^ 2 / fE) *
          (1 - Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (9 * fAlpha) ^ 2)) / 2)) -
        (fMe * fEta * fC ^ 2 / fE) *
          (1 - Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (9 * fAlpha) ^ 2) / 2) =
        (fMe * fEta * fC ^ 2 / fE) *
          (Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (9 * fAlpha) ^ 2) / 2 -
           Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (9 * fAlpha) ^ 2)) / 2)) := by
      ring
    rw [hfac]; nlinarith only [hmc2_lo, hgap]
  have hfs_hi : fDiracBind 2 (1 / 2) - fDiracBind 2 (3 / 2) < (0.2980 : ℝ) := by
    rw [h2p12_id, h2p32_id]
    have hgap :
        Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (9 * fAlpha) ^ 2) / 2 -
        Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (9 * fAlpha) ^ 2)) / 2) <
        (0.0000005831 : ℝ) := by
      linarith only [hs2p12_lo, hg2_hi]
    have hfac :
        (fMe * fEta * fC ^ 2 / fE) *
          (1 - Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (9 * fAlpha) ^ 2)) / 2)) -
        (fMe * fEta * fC ^ 2 / fE) *
          (1 - Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (9 * fAlpha) ^ 2) / 2) =
        (fMe * fEta * fC ^ 2 / fE) *
          (Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (9 * fAlpha) ^ 2) / 2 -
           Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (9 * fAlpha) ^ 2)) / 2)) := by
      ring
    rw [hfac]; nlinarith only [hmc2_hi, hgap]
  have hhc_lo : (1239.8419 : ℝ) < fHcNm := by norm_num [fHcNm, cHcNm, cH, cC, cE]
  have hhc_hi : fHcNm < (1239.8420 : ℝ) := by norm_num [fHcNm, cHcNm, cH, cC, cE]
  have hd1_lo : (827.339 : ℝ) < fDiracBind 1 (1 / 2) - fDiracBind 2 (1 / 2) := by
    linarith only [hB1s_lo, hB2p12_hi]
  have hd1_hi : fDiracBind 1 (1 / 2) - fDiracBind 2 (1 / 2) < (827.342 : ℝ) := by
    linarith only [hB1s_hi, hB2p12_lo]
  have hd2_lo : (827.637 : ℝ) < fDiracBind 1 (1 / 2) - fDiracBind 2 (3 / 2) := by
    linarith only [hB1s_lo, hB2p32_hi]
  have hd2_hi : fDiracBind 1 (1 / 2) - fDiracBind 2 (3 / 2) < (827.640 : ℝ) := by
    linarith only [hB1s_hi, hB2p32_lo]
  refine ⟨by norm_num [fA0, cA0, fEta, fM19, fMe, cUAmu, cMe, cE, cC],
    by norm_num [fA0, cA0, fEta, fM19, fMe, cUAmu, cMe, cE, cC],
    by obtain ⟨_, hRy_hi⟩ := fRy19_bounds; linarith,
    by obtain ⟨hRy_lo, _⟩ := fRy19_bounds; linarith,
    hB1s_lo, hB1s_hi, hB2p12_lo, hB2p12_hi, hB2p32_lo, hB2p32_hi, hfs_lo, hfs_hi, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith only [hd1_lo])]; nlinarith only [hhc_lo, hd1_hi]
  · rw [div_lt_iff₀ (by linarith only [hd1_lo])]; nlinarith only [hhc_hi, hd1_lo]
  · rw [lt_div_iff₀ (by linarith only [hd2_lo])]; nlinarith only [hhc_lo, hd2_hi]
  · rw [div_lt_iff₀ (by linarith only [hd2_lo])]; nlinarith only [hhc_hi, hd2_lo]

/-! ### 4. Exact ten-body (`F`) and eleven-body (`F⁻`) center-of-mass separation -/

/-- General exact `(N + 1)`-body center-of-mass kinetic-energy separation on `Fin N → Fin 3 → ℝ`:
`p_R² / (2 M) + ∑_i p_{x_i}² / (2 m) = P² / (2 (M + N m)) + (1 / (2 μ)) ∑_i p_i² + (1 / M) ∑_{i<j} p_i · p_j`.
Applying this at `N = 9` (`C(9, 2) = 36` mass-polarization pairs) and `N = 10` (`C(10, 2) = 45`
pairs) simultaneously certifies neutral `F` and the closed-shell fluoride anion `F⁻`. -/
theorem fluorine_n_body_cm_kinetic {N : ℕ} {M m : ℝ} (hM : 0 < M) (hm : 0 < m)
    (P : Fin 3 → ℝ) (p : Fin N → Fin 3 → ℝ) :
    let Mtot := M + (N : ℝ) * m
    let μ := m * M / (m + M)
    let pR : Fin 3 → ℝ := fun k => (M / Mtot) * P k - ∑ i : Fin N, p i k
    let px : Fin N → Fin 3 → ℝ := fun i k => (m / Mtot) * P k + p i k
    (∑ k : Fin 3, pR k ^ 2) / (2 * M) +
      (∑ i : Fin N, ∑ k : Fin 3, px i k ^ 2) / (2 * m) =
    (∑ k : Fin 3, P k ^ 2) / (2 * Mtot) +
      (∑ i : Fin N, ∑ k : Fin 3, p i k ^ 2) / (2 * μ) +
      (∑ i : Fin N, ∑ j : Fin N, if i < j then ∑ k : Fin 3, p i k * p j k else 0) / M := by
  dsimp only
  have hMtot : 0 < M + (N : ℝ) * m := by positivity
  have hmM : 0 < m + M := by positivity
  -- 1D reduction on each Cartesian axis k ∈ Fin 3
  have h1d : ∀ k : Fin 3,
      ((M / (M + (N : ℝ) * m)) * P k - ∑ i : Fin N, p i k) ^ 2 / (2 * M) +
        (∑ i : Fin N, ((m / (M + (N : ℝ) * m)) * P k + p i k) ^ 2) / (2 * m) =
      P k ^ 2 / (2 * (M + (N : ℝ) * m)) +
        (∑ i : Fin N, p i k ^ 2) / (2 * (m * M / (m + M))) +
        (∑ i : Fin N, ∑ j : Fin N, if i < j then p i k * p j k else 0) / M := by
    intro k
    set S : ℝ := ∑ i : Fin N, p i k
    set Q : ℝ := ∑ i : Fin N, p i k ^ 2
    set C : ℝ := ∑ i : Fin N, ∑ j : Fin N, if i < j then p i k * p j k else 0
    have hS2 : S ^ 2 = Q + 2 * C := by
      have hsq : S ^ 2 = ∑ i : Fin N, ∑ j : Fin N, p i k * p j k := by
        dsimp [S]
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
      rw [hsq]
      have hsplit : ∀ i j : Fin N,
          p i k * p j k =
            (if i = j then p i k ^ 2 else 0) +
            (if i < j then p i k * p j k else 0) +
            (if j < i then p i k * p j k else 0) := by
        intro i j
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · simp [hlt, hlt.ne, not_lt.mpr hlt.le]
        · simp [sq]
        · simp [hgt, hgt.ne', not_lt.mpr hgt.le]
      have hrew : (∑ i : Fin N, ∑ j : Fin N, p i k * p j k) =
          (∑ i : Fin N, ∑ j : Fin N, if i = j then p i k ^ 2 else 0) +
          (∑ i : Fin N, ∑ j : Fin N, if i < j then p i k * p j k else 0) +
          (∑ i : Fin N, ∑ j : Fin N, if j < i then p i k * p j k else 0) := by
        trans (∑ i : Fin N, ∑ j : Fin N,
          ((if i = j then p i k ^ 2 else 0) +
           (if i < j then p i k * p j k else 0) +
           (if j < i then p i k * p j k else 0)))
        · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
        · simp only [Finset.sum_add_distrib]
      rw [hrew]
      have hdiag : (∑ i : Fin N, ∑ j : Fin N, if i = j then p i k ^ 2 else 0) = Q := by
        simp [Q]
      have hsym : (∑ i : Fin N, ∑ j : Fin N, if j < i then p i k * p j k else 0) = C := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      rw [hdiag, hsym]; dsimp [C]; ring
    have hexp : (∑ i : Fin N, ((m / (M + (N : ℝ) * m)) * P k + p i k) ^ 2) =
        (N : ℝ) * ((m / (M + (N : ℝ) * m)) * P k) ^ 2 +
        2 * ((m / (M + (N : ℝ) * m)) * P k) * S + Q := by
      have hterm : ∀ i : Fin N, ((m / (M + (N : ℝ) * m)) * P k + p i k) ^ 2 =
          ((m / (M + (N : ℝ) * m)) * P k) ^ 2 +
          2 * ((m / (M + (N : ℝ) * m)) * P k) * p i k + p i k ^ 2 := fun i => by ring
      trans (∑ i : Fin N,
        (((m / (M + (N : ℝ) * m)) * P k) ^ 2 +
         2 * ((m / (M + (N : ℝ) * m)) * P k) * p i k + p i k ^ 2))
      · exact Finset.sum_congr rfl fun i _ => hterm i
      · simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
        rfl
    rw [hexp]
    have hMne : M ≠ 0 := hM.ne'
    have hmne : m ≠ 0 := hm.ne'
    have hMtne : M + (N : ℝ) * m ≠ 0 := hMtot.ne'
    have hmMne : m + M ≠ 0 := hmM.ne'
    field_simp [hMne, hmne, hMtne, hmMne]
    linear_combination m * (M + (N : ℝ) * m) ^ 2 * hS2
  -- Sum the 1D identity over k : Fin 3
  have hsum := congrArg (fun f : Fin 3 → ℝ => ∑ k : Fin 3, f k) (funext h1d)
  simp only [Finset.sum_add_distrib, ← Finset.sum_div] at hsum
  have hswap1 : (∑ k : Fin 3, ∑ i : Fin N, ((m / (M + (N : ℝ) * m)) * P k + p i k) ^ 2) =
      ∑ i : Fin N, ∑ k : Fin 3, ((m / (M + (N : ℝ) * m)) * P k + p i k) ^ 2 := Finset.sum_comm
  have hswap2 : (∑ k : Fin 3, ∑ i : Fin N, p i k ^ 2) =
      ∑ i : Fin N, ∑ k : Fin 3, p i k ^ 2 := Finset.sum_comm
  have hswap3 : (∑ k : Fin 3, ∑ i : Fin N, ∑ j : Fin N, if i < j then p i k * p j k else 0) =
      ∑ i : Fin N, ∑ j : Fin N, if i < j then ∑ k : Fin 3, p i k * p j k else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hswap1, hswap2, hswap3] at hsum
  exact hsum

/-- Neutral fluorine (`N = 9`) has `C(9, 2) = 36` specific mass-polarization pairs,
and closed-shell fluoride (`N = 10`) has `C(10, 2) = 45` pairs. -/
theorem fluorine_mass_polarization_pair_counts :
    Nat.choose 9 2 = 36 ∧ Nat.choose 10 2 = 45 := by
  decide

/-! ### 5. Ten-stage Dirac Landé `g`-factors and electronic Curie moment sequence -/

/-- Exact Dirac Landé `g`-factors and squared electronic Curie moments
`(3, 0, 3, 0, 1/3, 0, 15, 27/2, 20/3, 0)` across all ten fluorine charge stages
from `F⁸⁺ (1s ²S_{1/2})` through neutral `F (2p⁵ ²P°_{3/2})` to closed-shell `F⁻ (2p⁶ ¹S₀)`. -/
theorem fluorine_ten_stage_lande_and_curie :
    -- Landé g-factors for all J > 0 ground levels
    landeG 0 (1 / 2) (1 / 2) = 2 ∧
      landeG 1 (1 / 2) (1 / 2) = 2 / 3 ∧
      landeG 0 (3 / 2) (3 / 2) = 2 ∧
      landeG 1 1 2 = 3 / 2 ∧
      landeG 1 (1 / 2) (3 / 2) = 4 / 3 ∧
      -- Squared electronic Curie moments g_J^2 J(J+1) for all 10 stages:
      (landeG 0 (1 / 2) (1 / 2)) ^ 2 * ((1 / 2 : ℚ) * (3 / 2)) = 3 ∧
      (0 : ℚ) = 0 ∧
      (landeG 0 (1 / 2) (1 / 2)) ^ 2 * ((1 / 2 : ℚ) * (3 / 2)) = 3 ∧
      (0 : ℚ) = 0 ∧
      (landeG 1 (1 / 2) (1 / 2)) ^ 2 * ((1 / 2 : ℚ) * (3 / 2)) = 1 / 3 ∧
      (0 : ℚ) = 0 ∧
      (landeG 0 (3 / 2) (3 / 2)) ^ 2 * ((3 / 2 : ℚ) * (5 / 2)) = 15 ∧
      (landeG 1 1 2) ^ 2 * ((2 : ℚ) * 3) = 27 / 2 ∧
      (landeG 1 (1 / 2) (3 / 2)) ^ 2 * ((3 / 2 : ℚ) * (5 / 2)) = 20 / 3 ∧
      -- High-temperature free-ion limit of F I (²P°): L(L+1) + 4 S(S+1) = 5
      ((1 : ℚ) * 2 + 4 * ((1 / 2) * (3 / 2)) = 5) ∧
      -- Low-temperature limit √(20/3) ≈ 2.5820 μ_B
      (2.5819 < Real.sqrt (20 / 3) ∧ Real.sqrt (20 / 3) < 2.5820) := by
  refine ⟨by norm_num [landeG], by norm_num [landeG], by norm_num [landeG],
    by norm_num [landeG], by norm_num [landeG], by norm_num [landeG],
    rfl, by norm_num [landeG], rfl, by norm_num [landeG], rfl,
    by norm_num [landeG], by norm_num [landeG], by norm_num [landeG],
    by norm_num,
    Real.lt_sqrt_of_sq_lt (by norm_num),
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)⟩

/-! ### 6. Outermost time zero, exact step-potential domination, signed-kernel geometry reversal,
and relativistic Herbst–Salpeter / groove-depth scales at `Z = 9` -/

/-- Exact signed unit potential in dimensionless radius `u = r / ℓ_E > 0`:
`v(u) = (1 - cos⁴(√2 arsinh(1 / √u))) / 4`. -/
noncomputable def fSignedV (u : ℝ) : ℝ :=
  (1 - Real.cos (Real.sqrt 2 * Real.arsinh (1 / Real.sqrt u)) ^ 4) / 4

/-- Elementary `cos` Taylor bounds of degree 8 on `t ≥ 0`. -/
private lemma cos_taylor_deg8_bounds {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t ∧
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 := by
  have step : ∀ (f f' : ℝ → ℝ), (∀ x, HasDerivAt f (f' x) x) → f 0 = 0 →
      (∀ x ≥ 0, 0 ≤ f' x) → ∀ x ≥ 0, 0 ≤ f x := by
    intro f f' hderiv hf0 hnonneg x hx
    have hcont : ContinuousOn f (Set.Icc 0 x) :=
      (continuous_iff_continuousAt.mpr fun u => (hderiv u).continuousAt).continuousOn
    have hdiff : DifferentiableOn ℝ f (interior (Set.Icc 0 x)) :=
      fun u _ => (hderiv u).differentiableAt.differentiableWithinAt
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hcont hdiff (fun u hu => by
      rw [(hderiv u).deriv]
      rw [interior_Icc] at hu
      exact hnonneg u hu.1.le)
    have := hmono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
    linarith
  have h1 : ∀ x ≥ (0 : ℝ), 0 ≤ x - Real.sin x := fun x hx => by linarith [Real.sin_le hx]
  have h2 : ∀ x ≥ (0 : ℝ), 0 ≤ Real.cos x - (1 - x ^ 2 / 2) :=
    step _ (fun u => u - Real.sin u) (fun u => by
      have := (Real.hasDerivAt_cos u).sub
        ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2))
      convert this using 1; ring) (by simp) h1
  have h3 : ∀ x ≥ (0 : ℝ), 0 ≤ Real.sin x - (x - x ^ 3 / 6) :=
    step _ (fun u => Real.cos u - (1 - u ^ 2 / 2)) (fun u => by
      have := (Real.hasDerivAt_sin u).sub
        ((hasDerivAt_id' u).sub ((hasDerivAt_pow 3 u).div_const 6))
      convert this using 1; ring) (by simp) h2
  have h4 : ∀ x ≥ (0 : ℝ), 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x :=
    step _ (fun u => Real.sin u - (u - u ^ 3 / 6)) (fun u => by
      have := (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
        ((hasDerivAt_pow 4 u).div_const 24)).sub (Real.hasDerivAt_cos u)
      convert this using 1; ring) (by simp) h3
  have h5 : ∀ x ≥ (0 : ℝ), 0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x :=
    step _ (fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u) (fun u => by
      have := (((hasDerivAt_id' u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
        ((hasDerivAt_pow 5 u).div_const 120)).sub (Real.hasDerivAt_sin u)
      convert this using 1; ring) (by simp) h4
  have h6 : ∀ x ≥ (0 : ℝ), 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) :=
    step _ (fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u) (fun u => by
      have := (Real.hasDerivAt_cos u).sub
        ((((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
          ((hasDerivAt_pow 4 u).div_const 24)).sub ((hasDerivAt_pow 6 u).div_const 720))
      convert this using 1; ring) (by simp) h5
  have h7 : ∀ x ≥ (0 : ℝ), 0 ≤ Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) :=
    step _ (fun u => Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)) (fun u => by
      have := (Real.hasDerivAt_sin u).sub
        ((((hasDerivAt_id' u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
          ((hasDerivAt_pow 5 u).div_const 120)).sub ((hasDerivAt_pow 7 u).div_const 5040))
      convert this using 1; ring) (by simp) h6
  have h8 : ∀ x ≥ (0 : ℝ),
      0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x :=
    step _ (fun u => Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)) (fun u => by
      have := (((((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
        ((hasDerivAt_pow 4 u).div_const 24)).sub ((hasDerivAt_pow 6 u).div_const 720)).add
        ((hasDerivAt_pow 8 u).div_const 40320)).sub (Real.hasDerivAt_cos u)
      convert this using 1; ring) (by simp) h7
  exact ⟨by linarith [h6 t ht], by linarith [h8 t ht]⟩

/-- Elementary `sinh` Taylor bounds on `0 ≤ t ≤ 1.3`:
`t + t³/6 + t⁵/120 + t⁷/5040 ≤ sinh t ≤ t + t³/6 + t⁵/120 + t⁷/5040 + (5/2) t⁹/362880`. -/
private lemma sinh_taylor_deg7_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1.3) :
    t + t ^ 3 / 6 + t ^ 5 / 120 + t ^ 7 / 5040 ≤ Real.sinh t ∧
    Real.sinh t ≤ t + t ^ 3 / 6 + t ^ 5 / 120 + t ^ 7 / 5040 + (5 / 2 : ℝ) * t ^ 9 / 362880 := by
  have step : ∀ (f f' : ℝ → ℝ) (B : ℝ), (∀ x, HasDerivAt f (f' x) x) → f 0 = 0 →
      (∀ x, 0 ≤ x → x ≤ B → 0 ≤ f' x) → ∀ x, 0 ≤ x → x ≤ B → 0 ≤ f x := by
    intro f f' B hderiv hf0 hnonneg x hx0 hxB
    have hcont : ContinuousOn f (Set.Icc 0 x) :=
      (continuous_iff_continuousAt.mpr fun u => (hderiv u).continuousAt).continuousOn
    have hdiff : DifferentiableOn ℝ f (interior (Set.Icc 0 x)) :=
      fun u _ => (hderiv u).differentiableAt.differentiableWithinAt
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hcont hdiff (fun u hu => by
      rw [(hderiv u).deriv]
      rw [interior_Icc] at hu
      exact hnonneg u hu.1.le (le_trans hu.2.le hxB))
    have := hmono (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
    linarith
  -- Lower bound chain (valid on [0, 1.3])
  have l0 : ∀ x, 0 ≤ x → x ≤ 1.3 → 0 ≤ Real.cosh x - 1 := fun x _ _ => by
    linarith [Real.one_le_cosh x]
  have l1 := step _ (fun u => Real.cosh u - 1) 1.3 (fun u => by
    have := (Real.hasDerivAt_sinh u).sub (hasDerivAt_id' u); convert this using 1) (by simp) l0
  have l2 := step _ (fun u => Real.sinh u - u) 1.3 (fun u => by
    have := (Real.hasDerivAt_cosh u).sub ((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_pow 2 u).div_const 2))
    convert this using 1; ring) (by simp) l1
  have l3 := step _ (fun u => Real.cosh u - (1 + u ^ 2 / 2)) 1.3 (fun u => by
    have := (Real.hasDerivAt_sinh u).sub ((hasDerivAt_id' u).add ((hasDerivAt_pow 3 u).div_const 6))
    convert this using 1; ring) (by simp) l2
  have l4 := step _ (fun u => Real.sinh u - (u + u ^ 3 / 6)) 1.3 (fun u => by
    have := (Real.hasDerivAt_cosh u).sub
      (((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_pow 2 u).div_const 2)).add ((hasDerivAt_pow 4 u).div_const 24))
    convert this using 1; ring) (by simp) l3
  have l5 := step _ (fun u => Real.cosh u - (1 + u ^ 2 / 2 + u ^ 4 / 24)) 1.3 (fun u => by
    have := (Real.hasDerivAt_sinh u).sub
      (((hasDerivAt_id' u).add ((hasDerivAt_pow 3 u).div_const 6)).add ((hasDerivAt_pow 5 u).div_const 120))
    convert this using 1; ring) (by simp) l4
  have l6 := step _ (fun u => Real.sinh u - (u + u ^ 3 / 6 + u ^ 5 / 120)) 1.3 (fun u => by
    have := (Real.hasDerivAt_cosh u).sub
      ((((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_pow 2 u).div_const 2)).add
        ((hasDerivAt_pow 4 u).div_const 24)).add ((hasDerivAt_pow 6 u).div_const 720))
    convert this using 1; ring) (by simp) l5
  have l7 := step _ (fun u => Real.cosh u - (1 + u ^ 2 / 2 + u ^ 4 / 24 + u ^ 6 / 720)) 1.3 (fun u => by
    have := (Real.hasDerivAt_sinh u).sub
      ((((hasDerivAt_id' u).add ((hasDerivAt_pow 3 u).div_const 6)).add
        ((hasDerivAt_pow 5 u).div_const 120)).add ((hasDerivAt_pow 7 u).div_const 5040))
    convert this using 1; ring) (by simp) l6
  -- Upper bound chain: cosh x ≤ 5/2 on [0, 1.3] since exp(1.3) = exp(1)*exp(0.3) < 2.72*1.4 < 4
  have hexp13 : Real.exp (1.3 : ℝ) < 4 := by
    have h1 : Real.exp (1 : ℝ) < 2.72 := by
      have hb := Real.exp_bound (x := (1 : ℝ)) (n := 8) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
      have h := (abs_le.mp hb).2; norm_num at h; linarith
    have h2 : Real.exp (0.3 : ℝ) < 1.4 := by
      have hb := Real.exp_bound (x := (0.3 : ℝ)) (n := 6) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
      have h := (abs_le.mp hb).2; norm_num at h; linarith
    have hmul : Real.exp (1.3 : ℝ) = Real.exp 1 * Real.exp 0.3 := by rw [← Real.exp_add]; norm_num
    rw [hmul]; nlinarith [Real.exp_pos (1 : ℝ), Real.exp_pos (0.3 : ℝ)]
  have u0 : ∀ x, 0 ≤ x → x ≤ 1.3 → 0 ≤ (5 / 2 : ℝ) - Real.cosh x := fun x hx0 hx1 => by
    rw [Real.cosh_eq]
    have he1 : Real.exp x ≤ Real.exp 1.3 := Real.exp_le_exp.mpr hx1
    have he2 : Real.exp (-x) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    linarith
  have u1 := step _ (fun u => (5 / 2 : ℝ) - Real.cosh u) 1.3 (fun u => by
    have := ((hasDerivAt_id' u).const_mul (5 / 2 : ℝ)).sub (Real.hasDerivAt_sinh u)
    convert this using 1; ring) (by simp) u0
  have u2 := step _ (fun u => (5 / 2 : ℝ) * u - Real.sinh u) 1.3 (fun u => by
    have := ((hasDerivAt_const u (1 : ℝ)).add (((hasDerivAt_pow 2 u).const_mul (5 / 2 : ℝ)).div_const 2)).sub
      (Real.hasDerivAt_cosh u)
    convert this using 1; ring) (by simp) u1
  have u3 := step _ (fun u => 1 + (5 / 2 : ℝ) * u ^ 2 / 2 - Real.cosh u) 1.3 (fun u => by
    have := ((hasDerivAt_id' u).add (((hasDerivAt_pow 3 u).const_mul (5 / 2 : ℝ)).div_const 6)).sub
      (Real.hasDerivAt_sinh u)
    convert this using 1; ring) (by simp) u2
  have u4 := step _ (fun u => u + (5 / 2 : ℝ) * u ^ 3 / 6 - Real.sinh u) 1.3 (fun u => by
    have := (((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_pow 2 u).div_const 2)).add
      (((hasDerivAt_pow 4 u).const_mul (5 / 2 : ℝ)).div_const 24)).sub (Real.hasDerivAt_cosh u)
    convert this using 1; ring) (by simp) u3
  have u5 := step _ (fun u => 1 + u ^ 2 / 2 + (5 / 2 : ℝ) * u ^ 4 / 24 - Real.cosh u) 1.3 (fun u => by
    have := (((hasDerivAt_id' u).add ((hasDerivAt_pow 3 u).div_const 6)).add
      (((hasDerivAt_pow 5 u).const_mul (5 / 2 : ℝ)).div_const 120)).sub (Real.hasDerivAt_sinh u)
    convert this using 1; ring) (by simp) u4
  have u6 := step _ (fun u => u + u ^ 3 / 6 + (5 / 2 : ℝ) * u ^ 5 / 120 - Real.sinh u) 1.3 (fun u => by
    have := ((((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_pow 2 u).div_const 2)).add
      ((hasDerivAt_pow 4 u).div_const 24)).add
      (((hasDerivAt_pow 6 u).const_mul (5 / 2 : ℝ)).div_const 720)).sub (Real.hasDerivAt_cosh u)
    convert this using 1; ring) (by simp) u5
  have u7 := step _ (fun u => 1 + u ^ 2 / 2 + u ^ 4 / 24 + (5 / 2 : ℝ) * u ^ 6 / 720 - Real.cosh u) 1.3
    (fun u => by
      have := ((((hasDerivAt_id' u).add ((hasDerivAt_pow 3 u).div_const 6)).add
        ((hasDerivAt_pow 5 u).div_const 120)).add
        (((hasDerivAt_pow 7 u).const_mul (5 / 2 : ℝ)).div_const 5040)).sub (Real.hasDerivAt_sinh u)
      convert this using 1; ring) (by simp) u6
  have u8 := step _ (fun u => u + u ^ 3 / 6 + u ^ 5 / 120 + (5 / 2 : ℝ) * u ^ 7 / 5040 - Real.sinh u) 1.3
    (fun u => by
      have := (((((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_pow 2 u).div_const 2)).add
        ((hasDerivAt_pow 4 u).div_const 24)).add ((hasDerivAt_pow 6 u).div_const 720)).add
        (((hasDerivAt_pow 8 u).const_mul (5 / 2 : ℝ)).div_const 40320)).sub (Real.hasDerivAt_cosh u)
      convert this using 1; ring) (by simp) u7
  have u9 := step _ (fun u => 1 + u ^ 2 / 2 + u ^ 4 / 24 + u ^ 6 / 720 +
      (5 / 2 : ℝ) * u ^ 8 / 40320 - Real.cosh u) 1.3
    (fun u => by
      have := (((((hasDerivAt_id' u).add ((hasDerivAt_pow 3 u).div_const 6)).add
        ((hasDerivAt_pow 5 u).div_const 120)).add ((hasDerivAt_pow 7 u).div_const 5040)).add
        (((hasDerivAt_pow 9 u).const_mul (5 / 2 : ℝ)).div_const 362880)).sub (Real.hasDerivAt_sinh u)
      convert this using 1; ring) (by simp) u8
  have hl := l7 t ht0 ht1
  have hu := u9 t ht0 ht1
  simp only [Pi.sub_apply, Pi.add_apply] at hl hu
  exact ⟨by linarith, by linarith⟩

/-- Outermost time zero `r_{E,0}^{null} / ℓ_E = 1 / sinh²(π / (2√2)) ∈ (0.54575, 0.54579)`,
DST charge length `ℓ_Q = √(α ℏ G / c³) ∈ (1.3806e-36, 1.3808e-36) m`, ratio
`ℓ_Q / a₀ ∈ (2.608e-26, 2.610e-26)`, and `r_{E,0}^{null}(ℓ_Q) ∈ (7.53e-37, 7.54e-37) m`. -/
theorem fluorine_null_surface_and_lQ_brackets :
    let rNullRatio : ℝ := 1 / Real.sinh (π / (2 * Real.sqrt 2)) ^ 2
    let lQ : ℝ := Real.sqrt (fAlpha * fHbar * (6.67430e-11 : ℝ) / fC ^ 3)
    0.54574 < rNullRatio ∧ rNullRatio < 0.54579 ∧
      1.3806e-36 < lQ ∧ lQ < 1.3808e-36 ∧
      2.608e-26 < lQ / fA0 ∧ lQ / fA0 < 2.610e-26 ∧
      7.53e-37 < rNullRatio * lQ ∧ rNullRatio * lQ < 7.54e-37 := by
  dsimp only
  have hpi_lo : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := pi_lt_d6
  have h2_lo : (1.4142135 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2_hi : Real.sqrt 2 < (1.4142136 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set t0 : ℝ := π / (2 * Real.sqrt 2)
  have ht_lo : (1.110720 : ℝ) < t0 := by
    dsimp only [t0]; rw [lt_div_iff₀ (by positivity)]; nlinarith only [hpi_lo, h2_hi]
  have ht_hi : t0 < (1.110722 : ℝ) := by
    dsimp only [t0]; rw [div_lt_iff₀ (by positivity)]; nlinarith only [hpi_hi, h2_lo]
  have hs_lo : (1.35360 : ℝ) < Real.sinh t0 := by
    have h1 := (sinh_taylor_deg7_bounds (t := (1.110720 : ℝ)) (by norm_num) (by norm_num)).1
    have hnum : (1.35360 : ℝ) < (1.110720 : ℝ) + (1.110720 : ℝ) ^ 3 / 6 +
        (1.110720 : ℝ) ^ 5 / 120 + (1.110720 : ℝ) ^ 7 / 5040 := by norm_num
    exact lt_trans (lt_of_lt_of_le hnum h1) (Real.sinh_strictMono ht_lo)
  have hs_hi : Real.sinh t0 < (1.35364 : ℝ) := by
    have h1 := (sinh_taylor_deg7_bounds (t := (1.110722 : ℝ)) (by norm_num) (by norm_num)).2
    have hnum : (1.110722 : ℝ) + (1.110722 : ℝ) ^ 3 / 6 +
        (1.110722 : ℝ) ^ 5 / 120 + (1.110722 : ℝ) ^ 7 / 5040 +
        (5 / 2 : ℝ) * (1.110722 : ℝ) ^ 9 / 362880 < (1.35364 : ℝ) := by norm_num
    exact lt_of_lt_of_le (Real.sinh_strictMono ht_hi) (le_trans h1 hnum.le)
  have hs2_pos : (0 : ℝ) < Real.sinh t0 ^ 2 := sq_pos_of_pos (lt_trans (by norm_num) hs_lo)
  have hr_lo : (0.54574 : ℝ) < 1 / Real.sinh t0 ^ 2 := by
    rw [lt_div_iff₀ hs2_pos]; nlinarith only [hs_lo, hs_hi]
  have hr_hi : 1 / Real.sinh t0 ^ 2 < (0.54579 : ℝ) := by
    rw [div_lt_iff₀ hs2_pos]; nlinarith only [hs_lo]
  have hlQ_lo : (1.3806e-36 : ℝ) < Real.sqrt (fAlpha * fHbar * (6.67430e-11 : ℝ) / fC ^ 3) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num [fAlpha, fHbar, fC, cAlpha, cHbar, cC]
  have hlQ_hi : Real.sqrt (fAlpha * fHbar * (6.67430e-11 : ℝ) / fC ^ 3) < (1.3808e-36 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num [fAlpha, fHbar, fC, cAlpha, cHbar, cC]
  have ha0_lo : (5.29177e-11 : ℝ) < fA0 := by norm_num [fA0, cA0]
  have ha0_hi : fA0 < (5.29178e-11 : ℝ) := by norm_num [fA0, cA0]
  have ha0_pos : (0 : ℝ) < fA0 := lt_trans (by norm_num) ha0_lo
  refine ⟨hr_lo, hr_hi, hlQ_lo, hlQ_hi, ?_, ?_, by nlinarith only [hr_lo, hlQ_lo],
    by nlinarith only [hr_lo, hr_hi, hlQ_lo, hlQ_hi]⟩
  · rw [lt_div_iff₀ ha0_pos]; nlinarith only [hlQ_lo, ha0_hi]
  · rw [div_lt_iff₀ ha0_pos]; nlinarith only [hlQ_hi, ha0_lo]

/-- One-sided lower bound `v_lo < fSignedV u` for `0.9 < u < u_hi` via pre-scaled `blo ≤ √2 · tlo`. -/
private lemma fSignedV_gt {u u_hi blo tlo v_lo : ℝ}
    (hu9 : 0.9 < u) (huhi : u < u_hi)
    (hblo0 : 0 ≤ blo) (_hblo_ub : blo ≤ 1.35)
    (htlo_ge : blo ≤ 1.4142135 * tlo) (htlo_ub : tlo ≤ 0.95)
    (hs_lo : (tlo + tlo ^ 3 / 6 + tlo ^ 5 / 120 + tlo ^ 7 / 4500) ^ 2 * u_hi < 1)
    (hv_lo : v_lo < (1 - (1 - blo ^ 2 / 2 + blo ^ 4 / 24 - blo ^ 6 / 720 + blo ^ 8 / 40320) ^ 4) / 4) :
    v_lo < fSignedV u := by
  have hu : 0 < u := by linarith
  have h2_lo : (1.4142135 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2_hi : Real.sqrt 2 < (1.4142136 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq2_pos : 0 < Real.sqrt 2 := lt_trans (by norm_num) h2_lo
  set β : ℝ := Real.sqrt 2 * Real.arsinh (1 / Real.sqrt u)
  have hβ_sinh : Real.sinh (β / Real.sqrt 2) = 1 / Real.sqrt u := by
    dsimp only [β]
    rw [mul_div_cancel_left₀ _ hsq2_pos.ne', Real.sinh_arsinh]
  have htlo0 : 0 ≤ tlo := by linarith
  have ht_le : blo / Real.sqrt 2 ≤ tlo := by
    rw [div_le_iff₀ hsq2_pos]; nlinarith only [htlo_ge, h2_lo, htlo0]
  have h1 : Real.sinh (blo / Real.sqrt 2) ≤ Real.sinh tlo := Real.sinh_strictMono.monotone ht_le
  have h2 := (sinh_taylor_deg7_bounds (t := tlo) htlo0 (by linarith)).2
  have hrem : (5 / 2 : ℝ) * tlo ^ 9 / 362880 ≤ tlo ^ 7 * (1 / 4500 - 1 / 5040) := by
    have ht2 : tlo ^ 2 ≤ 0.95 ^ 2 := by nlinarith only [htlo0, htlo_ub]
    have ht7 : 0 ≤ tlo ^ 7 := pow_nonneg htlo0 7
    have hpow : tlo ^ 9 = tlo ^ 7 * tlo ^ 2 := by ring
    rw [hpow]; nlinarith only [ht2, ht7]
  set p_lo : ℝ := tlo + tlo ^ 3 / 6 + tlo ^ 5 / 120 + tlo ^ 7 / 4500
  have hsh_le : Real.sinh (blo / Real.sqrt 2) ≤ p_lo := by dsimp only [p_lo]; linarith
  have hsh_nn : 0 ≤ Real.sinh (blo / Real.sqrt 2) := Real.sinh_nonneg_iff.mpr (by positivity)
  have hsq_le : Real.sinh (blo / Real.sqrt 2) ^ 2 ≤ p_lo ^ 2 :=
    pow_le_pow_left₀ hsh_nn hsh_le 2
  have hsq_lt : Real.sinh (blo / Real.sqrt 2) ^ 2 < 1 / u := by
    rw [lt_div_iff₀ hu]
    have hstep1 := mul_le_mul_of_nonneg_right hsq_le hu.le
    have hstep2 := mul_le_mul_of_nonneg_left huhi.le (sq_nonneg p_lo)
    exact lt_of_le_of_lt (le_trans hstep1 hstep2) hs_lo
  have hsh_lt : Real.sinh (blo / Real.sqrt 2) < 1 / Real.sqrt u := by
    have h1u : (1 / Real.sqrt u) ^ 2 = 1 / u := by rw [div_pow, one_pow, Real.sq_sqrt hu.le]
    have hrhs : 0 < 1 / Real.sqrt u := by positivity
    nlinarith only [hsq_lt, h1u, hsh_nn, hrhs]
  rw [← hβ_sinh] at hsh_lt
  have hblo_lt : blo < β :=
    (div_lt_div_iff_of_pos_right hsq2_pos).mp (Real.sinh_strictMono.lt_iff_lt.mp hsh_lt)
  -- Since u > 0.9, sinh(β/√2) = 1/√u < 1.1 < sinh(1), so β < √2 < π/2
  have hβ_lt_halfpi : β < π / 2 := by
    have hs1 : (1.16 : ℝ) < Real.sinh 1 := by
      have h := (sinh_taylor_deg7_bounds (t := (1 : ℝ)) (by norm_num) (by norm_num)).1
      norm_num at h; linarith
    have hsq_gt : 1 / u < Real.sinh 1 ^ 2 := by
      rw [div_lt_iff₀ hu]; nlinarith only [hs1, hu9]
    have hsh_gt : Real.sinh (β / Real.sqrt 2) < Real.sinh 1 := by
      rw [hβ_sinh]
      have h1u : (1 / Real.sqrt u) ^ 2 = 1 / u := by rw [div_pow, one_pow, Real.sq_sqrt hu.le]
      have hl : 0 < 1 / Real.sqrt u := by positivity
      nlinarith only [hsq_gt, h1u, hs1, hl]
    have hdiv : β / Real.sqrt 2 < 1 := Real.sinh_strictMono.lt_iff_lt.mp hsh_gt
    have hβ_lt2 : β < Real.sqrt 2 := by rwa [div_lt_one hsq2_pos] at hdiv
    have hpi_gt : (3.141592 : ℝ) < π := pi_gt_d6
    linarith
  have hpi_gt : (3.141592 : ℝ) < π := pi_gt_d6
  have hcos_lt_lo : Real.cos β < Real.cos blo :=
    Real.strictAntiOn_cos ⟨hblo0, by linarith⟩ ⟨by linarith, by linarith⟩ hblo_lt
  have hcos_β_nn : 0 ≤ Real.cos β := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hβ_lt_halfpi.le⟩
  have hc_lo_ub := (cos_taylor_deg8_bounds (t := blo) hblo0).2
  have h4_lo : Real.cos β ^ 4 < (1 - blo ^ 2 / 2 + blo ^ 4 / 24 - blo ^ 6 / 720 + blo ^ 8 / 40320) ^ 4 :=
    pow_lt_pow_left₀ (lt_of_lt_of_le hcos_lt_lo hc_lo_ub) hcos_β_nn (by norm_num)
  unfold fSignedV
  change v_lo < (1 - Real.cos β ^ 4) / 4
  linarith

/-- One-sided upper bound `fSignedV u < v_hi` via pre-scaled `√2 · thi ≤ bhi`. -/
private lemma fSignedV_lt {u u_lo bhi thi v_hi : ℝ}
    (hu_pos : 0 < u_lo) (hulo : u_lo < u)
    (hbhi_nn : 0 ≤ bhi) (hbhi_pi : bhi ≤ 1.35)
    (hthi_nn : 0 ≤ thi) (hthi_le : 1.4142136 * thi ≤ bhi)
    (hs_hi : 1 < (thi + thi ^ 3 / 6 + thi ^ 5 / 120 + thi ^ 7 / 5040) ^ 2 * u_lo)
    (hv_hi : (1 - (1 - bhi ^ 2 / 2 + bhi ^ 4 / 24 - bhi ^ 6 / 720) ^ 4) / 4 < v_hi) :
    fSignedV u < v_hi := by
  have hu : 0 < u := lt_trans hu_pos hulo
  have h2_hi : Real.sqrt 2 < (1.4142136 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  set β : ℝ := Real.sqrt 2 * Real.arsinh (1 / Real.sqrt u)
  have hβ_sinh : Real.sinh (β / Real.sqrt 2) = 1 / Real.sqrt u := by
    dsimp only [β]
    rw [mul_div_cancel_left₀ _ hsq2_pos.ne', Real.sinh_arsinh]
  have hβ_pos : 0 < β := mul_pos hsq2_pos (Real.arsinh_pos_iff.mpr (by positivity))
  have ht_le : thi ≤ bhi / Real.sqrt 2 := by
    rw [le_div_iff₀ hsq2_pos]; nlinarith only [hthi_le, h2_hi, hthi_nn]
  have h1 := (sinh_taylor_deg7_bounds (t := thi) hthi_nn (by linarith)).1
  have h2 : Real.sinh thi ≤ Real.sinh (bhi / Real.sqrt 2) := Real.sinh_strictMono.monotone ht_le
  set p_hi : ℝ := thi + thi ^ 3 / 6 + thi ^ 5 / 120 + thi ^ 7 / 5040
  have hsh_ge : p_hi ≤ Real.sinh (bhi / Real.sqrt 2) := le_trans h1 h2
  have hpoly_nn : 0 ≤ p_hi := by dsimp only [p_hi]; positivity
  have hsq_ge : p_hi ^ 2 ≤ Real.sinh (bhi / Real.sqrt 2) ^ 2 :=
    pow_le_pow_left₀ hpoly_nn hsh_ge 2
  have hsq_gt : 1 / u < Real.sinh (bhi / Real.sqrt 2) ^ 2 := by
    rw [div_lt_iff₀ hu]
    have hstep1 := mul_le_mul_of_nonneg_left hulo.le (sq_nonneg p_hi)
    have hstep2 := mul_le_mul_of_nonneg_right hsq_ge hu.le
    exact lt_of_lt_of_le hs_hi (le_trans hstep1 hstep2)
  have hsh_gt : 1 / Real.sqrt u < Real.sinh (bhi / Real.sqrt 2) := by
    have h1u : (1 / Real.sqrt u) ^ 2 = 1 / u := by rw [div_pow, one_pow, Real.sq_sqrt hu.le]
    have hpos_r : 0 ≤ Real.sinh (bhi / Real.sqrt 2) := Real.sinh_nonneg_iff.mpr (by positivity)
    have hpos_l : 0 < 1 / Real.sqrt u := by positivity
    nlinarith only [hsq_gt, h1u, hpos_r, hpos_l]
  rw [← hβ_sinh] at hsh_gt
  have hβ_lt : β < bhi :=
    (div_lt_div_iff_of_pos_right hsq2_pos).mp (Real.sinh_strictMono.lt_iff_lt.mp hsh_gt)
  have hpi_gt : (3.141592 : ℝ) < π := pi_gt_d6
  have hcos_hi_lt : Real.cos bhi < Real.cos β :=
    Real.strictAntiOn_cos ⟨hβ_pos.le, by linarith⟩ ⟨hbhi_nn, by linarith⟩ hβ_lt
  have hc_hi_lb := (cos_taylor_deg8_bounds (t := bhi) hbhi_nn).1
  have hc_hi_pos : 0 ≤ 1 - bhi ^ 2 / 2 + bhi ^ 4 / 24 - bhi ^ 6 / 720 := by
    have hb2 : bhi ^ 2 ≤ 1.35 ^ 2 := by nlinarith only [hbhi_nn, hbhi_pi]
    have h1 : 0 ≤ 1 - bhi ^ 2 / 2 := by nlinarith only [hb2]
    have h2 : 0 ≤ bhi ^ 4 / 24 * (1 - bhi ^ 2 / 30) := by
      have : 0 ≤ 1 - bhi ^ 2 / 30 := by nlinarith only [hb2]
      positivity
    linarith
  have h4_hi : (1 - bhi ^ 2 / 2 + bhi ^ 4 / 24 - bhi ^ 6 / 720) ^ 4 < Real.cos β ^ 4 :=
    pow_lt_pow_left₀ (lt_of_le_of_lt hc_hi_lb hcos_hi_lt) hc_hi_pos (by norm_num)
  unfold fSignedV
  change (1 - Real.cos β ^ 4) / 4 < v_hi
  linarith

/-- Dimensionless nine-charge signed potential for the tricapped trigonal prism (`D_{3h}`). -/
noncomputable def fPolyV3h (x : ℝ) : ℝ :=
  -81 * fSignedV x +
    6 * fSignedV (Real.sqrt 3 * fPrismB * x) +
    3 * fSignedV (Real.sqrt 3 * x) +
    3 * fSignedV (2 * fPrismH * x) +
    6 * fSignedV (Real.sqrt (3 + fPrismH ^ 2) * x) +
    12 * fSignedV (Real.sqrt (2 - fPrismB) * x) +
    6 * fSignedV (Real.sqrt (2 + 2 * fPrismB) * x)

/-- Dimensionless nine-charge signed potential for the heptagonal bipyramid (`D_{7h}`). -/
noncomputable def fPolyV7h (x : ℝ) : ℝ :=
  -81 * fSignedV x +
    1 * fSignedV (2 * x) +
    14 * fSignedV (Real.sqrt 2 * x) +
    7 * fSignedV (2 * Real.sin (π / 7) * x) +
    7 * fSignedV (2 * Real.sin (2 * π / 7) * x) +
    7 * fSignedV (2 * Real.sin (3 * π / 7) * x)

private lemma fPrism_and_heptagon_chord_bounds :
    (1.230704 : ℝ) < Real.sqrt 3 * fPrismB ∧ Real.sqrt 3 * fPrismB < 1.230708 ∧
    (1.732050 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.732051 ∧
    (1.869524 : ℝ) < Real.sqrt (3 + fPrismH ^ 2) ∧ Real.sqrt (3 + fPrismH ^ 2) < 1.869525 ∧
    (1.135539 : ℝ) < Real.sqrt (2 - fPrismB) ∧ Real.sqrt (2 - fPrismB) < 1.135541 ∧
    (1.849620 : ℝ) < Real.sqrt (2 + 2 * fPrismB) ∧ Real.sqrt (2 + 2 * fPrismB) < 1.849622 ∧
    (1.414213 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.414214 ∧
    (0.43388 : ℝ) < Real.sin (π / 7) ∧ Real.sin (π / 7) < 0.43389 ∧
    (0.78182 : ℝ) < Real.sin (2 * π / 7) ∧ Real.sin (2 * π / 7) < 0.78184 ∧
    (0.97488 : ℝ) < Real.sin (3 * π / 7) ∧ Real.sin (3 * π / 7) < 0.97494 := by
  have hb_lo : (0.710548 : ℝ) < fPrismB := by
    unfold fPrismB fPrismH; rw [lt_sqrt (by norm_num)]; norm_num
  have hb_hi : fPrismB < (0.710549 : ℝ) := by
    unfold fPrismB fPrismH; rw [sqrt_lt' (by norm_num)]; norm_num
  have h3_lo : (1.732050 : ℝ) < Real.sqrt 3 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h3_hi : Real.sqrt 3 < (1.732051 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have h2_lo : (1.414213 : ℝ) < Real.sqrt 2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h2_hi : Real.sqrt 2 < (1.414214 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have hpi_lo : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := pi_lt_d6
  have hmono : StrictMonoOn Real.sin (Set.Icc (0 : ℝ) (π / 2)) :=
    Real.strictMonoOn_sin.mono (Set.Icc_subset_Icc (by linarith [Real.pi_pos]) le_rfl)
  refine ⟨by nlinarith only [h3_lo, hb_lo], by nlinarith only [h3_hi, hb_hi, hb_lo],
    h3_lo, h3_hi,
    by unfold fPrismH; rw [lt_sqrt (by norm_num)]; norm_num,
    by unfold fPrismH; rw [sqrt_lt' (by norm_num)]; norm_num,
    by rw [lt_sqrt (by norm_num)]; nlinarith only [hb_hi],
    by rw [sqrt_lt' (by norm_num)]; nlinarith only [hb_lo],
    by rw [lt_sqrt (by norm_num)]; nlinarith only [hb_lo],
    by rw [sqrt_lt' (by norm_num)]; nlinarith only [hb_hi],
    h2_lo, h2_hi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := (sin_taylor_deg9_bounds (t := (0.448798 : ℝ)) (by norm_num)).1
    have hnum : (0.43388 : ℝ) < (0.448798 : ℝ) - (0.448798 : ℝ) ^ 3 / 6 +
        (0.448798 : ℝ) ^ 5 / 120 - (0.448798 : ℝ) ^ 7 / 5040 := by norm_num
    exact lt_trans (lt_of_lt_of_le hnum h1)
      (hmono ⟨by norm_num, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith))
  · have h1 := (sin_taylor_deg9_bounds (t := (0.448800 : ℝ)) (by norm_num)).2
    have hnum : (0.448800 : ℝ) - (0.448800 : ℝ) ^ 3 / 6 + (0.448800 : ℝ) ^ 5 / 120 -
        (0.448800 : ℝ) ^ 7 / 5040 + (0.448800 : ℝ) ^ 9 / 362880 < (0.43389 : ℝ) := by norm_num
    exact lt_of_lt_of_le (hmono ⟨by linarith, by linarith⟩ ⟨by norm_num, by linarith⟩ (by linarith))
      (le_trans h1 hnum.le)
  · have h1 := (sin_taylor_deg9_bounds (t := (0.897597 : ℝ)) (by norm_num)).1
    have hnum : (0.78182 : ℝ) < (0.897597 : ℝ) - (0.897597 : ℝ) ^ 3 / 6 +
        (0.897597 : ℝ) ^ 5 / 120 - (0.897597 : ℝ) ^ 7 / 5040 := by norm_num
    exact lt_trans (lt_of_lt_of_le hnum h1)
      (hmono ⟨by norm_num, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith))
  · have h1 := (sin_taylor_deg9_bounds (t := (0.897599 : ℝ)) (by norm_num)).2
    have hnum : (0.897599 : ℝ) - (0.897599 : ℝ) ^ 3 / 6 + (0.897599 : ℝ) ^ 5 / 120 -
        (0.897599 : ℝ) ^ 7 / 5040 + (0.897599 : ℝ) ^ 9 / 362880 < (0.78184 : ℝ) := by norm_num
    exact lt_of_lt_of_le (hmono ⟨by linarith, by linarith⟩ ⟨by norm_num, by linarith⟩ (by linarith))
      (le_trans h1 hnum.le)
  · have h1 := (sin_taylor_deg9_bounds (t := (1.346396 : ℝ)) (by norm_num)).1
    have hnum : (0.97488 : ℝ) < (1.346396 : ℝ) - (1.346396 : ℝ) ^ 3 / 6 +
        (1.346396 : ℝ) ^ 5 / 120 - (1.346396 : ℝ) ^ 7 / 5040 := by norm_num
    exact lt_trans (lt_of_lt_of_le hnum h1)
      (hmono ⟨by norm_num, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith))
  · have h1 := (sin_taylor_deg9_bounds (t := (1.346398 : ℝ)) (by norm_num)).2
    have hnum : (1.346398 : ℝ) - (1.346398 : ℝ) ^ 3 / 6 + (1.346398 : ℝ) ^ 5 / 120 -
        (1.346398 : ℝ) ^ 7 / 5040 + (1.346398 : ℝ) ^ 9 / 362880 < (0.97494 : ℝ) := by norm_num
    exact lt_of_lt_of_le (hmono ⟨by linarith, by linarith⟩ ⟨by norm_num, by linarith⟩ (by linarith))
      (le_trans h1 hnum.le)

private lemma fluorine_nine_charge_far_x3 : fPolyV3h 3 - fPolyV7h 3 < -0.03 := by
  obtain ⟨hd1_lo, hd1_hi, h3_lo, h3_hi, hd4_lo, hd4_hi, hd5_lo, hd5_hi, hd6_lo, hd6_hi,
    h2_lo, h2_hi, hs1_lo, hs1_hi, hs2_lo, hs2_hi, hs3_lo, hs3_hi⟩ := fPrism_and_heptagon_chord_bounds
  have a3_1 := fSignedV_lt (u := Real.sqrt 3 * fPrismB * 3) (u_lo := 3.6921)
    (bhi := 0.7066) (thi := 0.4996) (v_hi := 0.16638)
    (by norm_num) (by nlinarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have a3_2 := fSignedV_lt (u := Real.sqrt 3 * 3) (u_lo := 5.1961)
    (bhi := 0.6024) (thi := 0.4259) (v_hi := 0.13478)
    (by norm_num) (by nlinarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have a3_3 := fSignedV_lt (u := 2 * fPrismH * 3) (u_lo := 4.2218)
    (bhi := 0.6640) (thi := 0.4695) (v_hi := 0.15386)
    (by norm_num) (by unfold fPrismH; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have a3_4 := fSignedV_lt (u := Real.sqrt (3 + fPrismH ^ 2) * 3) (u_lo := 5.6085)
    (bhi := 0.5811) (thi := 0.4108) (v_hi := 0.12798)
    (by norm_num) (by nlinarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have a3_5 := fSignedV_lt (u := Real.sqrt (2 - fPrismB) * 3) (u_lo := 3.4066)
    (bhi := 0.7333) (thi := 0.5185) (v_hi := 0.17385)
    (by norm_num) (by nlinarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have a3_6 := fSignedV_lt (u := Real.sqrt (2 + 2 * fPrismB) * 3) (u_lo := 5.5488)
    (bhi := 0.5840) (thi := 0.4129) (v_hi := 0.12892)
    (by norm_num) (by nlinarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have b3_1 := fSignedV_gt (u := (2 : ℝ) * 3) (u_hi := 6.001)
    (blo := 0.5620) (tlo := 0.3974) (v_lo := 0.12181)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have b3_2 := fSignedV_gt (u := Real.sqrt 2 * 3) (u_hi := 4.2427)
    (blo := 0.6617) (tlo := 0.4679) (v_lo := 0.15312)
    (by nlinarith) (by nlinarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have b3_3 := fSignedV_gt (u := 2 * Real.sin (π / 7) * 3) (u_hi := 2.6034)
    (blo := 0.8279) (tlo := 0.5855) (v_lo := 0.19762)
    (by nlinarith) (by nlinarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have b3_4 := fSignedV_gt (u := 2 * Real.sin (2 * π / 7) * 3) (u_hi := 4.6911)
    (blo := 0.6313) (tlo := 0.4464) (v_lo := 0.14382)
    (by nlinarith) (by nlinarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have b3_5 := fSignedV_gt (u := 2 * Real.sin (3 * π / 7) * 3) (u_hi := 5.8497)
    (blo := 0.5688) (tlo := 0.4023) (v_lo := 0.12400)
    (by nlinarith) (by nlinarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  unfold fPolyV3h fPolyV7h
  linarith

private lemma fluorine_nine_charge_well_x112 : 0 < fPolyV3h 1.12 - fPolyV7h 1.12 := by
  obtain ⟨hd1_lo, hd1_hi, h3_lo, h3_hi, hd4_lo, hd4_hi, hd5_lo, hd5_hi, hd6_lo, hd6_hi,
    h2_lo, h2_hi, hs1_lo, hs1_hi, hs2_lo, hs2_hi, hs3_lo, hs3_hi⟩ := fPrism_and_heptagon_chord_bounds
  have a1_1 := fSignedV_gt (u := Real.sqrt 3 * fPrismB * 1.12) (u_hi := 1.3785)
    (blo := 1.0921) (tlo := 0.7723) (v_lo := 0.23870)
    (by nlinarith) (by nlinarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have a1_2 := fSignedV_gt (u := Real.sqrt 3 * 1.12) (u_hi := 1.9400)
    (blo := 0.9433) (tlo := 0.6671) (v_lo := 0.22027)
    (by nlinarith) (by nlinarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have a1_3 := fSignedV_gt (u := 2 * fPrismH * 1.12) (u_hi := 1.5762)
    (blo := 1.0319) (tlo := 0.7297) (v_lo := 0.23262)
    (by unfold fPrismH; norm_num) (by unfold fPrismH; norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a1_4 := fSignedV_gt (u := Real.sqrt (3 + fPrismH ^ 2) * 1.12) (u_hi := 2.0939)
    (blo := 0.9122) (tlo := 0.6451) (v_lo := 0.21491)
    (by nlinarith) (by nlinarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have a1_5 := fSignedV_gt (u := Real.sqrt (2 - fPrismB) * 1.12) (u_hi := 1.2719)
    (blo := 1.1294) (tlo := 0.7987) (v_lo := 0.24163)
    (by nlinarith) (by nlinarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have a1_6 := fSignedV_gt (u := Real.sqrt (2 + 2 * fPrismB) * 1.12) (u_hi := 2.0717)
    (blo := 0.9165) (tlo := 0.6481) (v_lo := 0.21569)
    (by nlinarith) (by nlinarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have b1_1 := fSignedV_lt (u := (2 : ℝ) * 1.12) (u_lo := 2.239)
    (bhi := 0.8863) (thi := 0.6267) (v_hi := 0.21008)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have b1_2 := fSignedV_lt (u := Real.sqrt 2 * 1.12) (u_lo := 1.5838)
    (bhi := 1.0306) (thi := 0.7287) (v_hi := 0.23254)
    (by norm_num) (by nlinarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have b1_3 := fSignedV_lt (u := 2 * Real.sin (π / 7) * 1.12) (u_lo := 0.9718)
    (bhi := 1.2614) (thi := 0.8919) (v_hi := 0.24790)
    (by norm_num) (by nlinarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have b1_4 := fSignedV_lt (u := 2 * Real.sin (2 * π / 7) * 1.12) (u_lo := 1.7512)
    (bhi := 0.9871) (thi := 0.6979) (v_hi := 0.22697)
    (by norm_num) (by nlinarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have b1_5 := fSignedV_lt (u := 2 * Real.sin (3 * π / 7) * 1.12) (u_lo := 2.1837)
    (bhi := 0.8963) (thi := 0.6337) (v_hi := 0.21200)
    (by norm_num) (by nlinarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  unfold fPolyV3h fPolyV7h
  linarith

/-- **Signed-kernel ordering reversal of the nine-charge geometries (`D_{3h}` vs `D_{7h}`):**
1. In the far field (`x = 3`), the tricapped trigonal prism (`D_{3h}`) lies strictly below the
   heptagonal bipyramid (`D_{7h}`): `{\cal V}_{3h}(3) < {\cal V}_{7h}(3)`.
2. In the outer signed well (`x = 1.12`), the ordering reverses strictly:
   `{\cal V}_{7h}(1.12) < {\cal V}_{3h}(1.12)`, favoring `D_{7h}`.
3. Every inter-electron chord at the two stationary radii (`x_* = 1.11692` and `1.11025`) lies
   strictly outside the outermost time zero (`r_{E,0}^{null}/ℓ_E ≈ 0.545772`). -/
theorem fluorine_nine_charge_signed_kernel_reversal :
    fPolyV3h 3 < fPolyV7h 3 ∧
      fPolyV7h 1.12 < fPolyV3h 1.12 ∧
      (0.545773 : ℝ) < Real.sqrt (2 - fPrismB) * 1.11692 ∧
      (0.545773 : ℝ) < 2 * Real.sin (π / 7) * 1.11025 := by
  obtain ⟨_, _, _, _, _, _, hd5_lo, _, _, _, _, _, hs1_lo, _⟩ := fPrism_and_heptagon_chord_bounds
  exact ⟨by linarith [fluorine_nine_charge_far_x3], by linarith [fluorine_nine_charge_well_x112],
    by nlinarith only [hd5_lo], by nlinarith only [hs1_lo]⟩

/-- **Exact step-potential domination underlying Eq. (7)–(8) of `dst-009fluorine.tex`:**
For any `ℓ_E > 0`, `r > 0`, and unwrapped angle `β ≥ 0` obeying `sinh²(β / √2) = ℓ_E / r`:
1. If `r ≥ 2 ℓ_E`, then `V₁(r) ≤ 1/r - ℓ_E/r²`, i.e., `1/r - V₁(r) ≥ ℓ_E/r²`.
2. If `0 < r < 2 ℓ_E`, then `1/r - V₁(r) > 1/(4 ℓ_E)`.
3. Consequently, whenever `2 ℓ_E ≤ a` and `0 < r ≤ a`, `1/r - V₁(r) ≥ ℓ_E/a²`, so
   `Z k e² (1/r - V₁(r)) ≥ (2 ℓ_E / a) B` where `B = Z k e² / (2 a)`. -/
theorem fluorine_signed_potential_step_lower_bound {lE r a β : ℝ}
    (hlE : 0 < lE) (hr : 0 < r) (hβ0 : 0 ≤ β)
    (hconst : Real.sinh (β / Real.sqrt 2) ^ 2 = lE / r) :
    let V1 : ℝ := (1 - Real.cos β ^ 4) / (4 * lE)
    (2 * lE ≤ r → lE / r ^ 2 ≤ 1 / r - V1) ∧
    (r < 2 * lE → 1 / (4 * lE) < 1 / r - V1) ∧
    (2 * lE ≤ a → r ≤ a → lE / a ^ 2 ≤ 1 / r - V1) := by
  dsimp only
  have h1 : 2 * lE ≤ r → lE / r ^ 2 ≤ 1 / r - (1 - Real.cos β ^ 4) / (4 * lE) := by
    intro h2l
    set U : ℝ := lE / r
    have hU0 : 0 < U := div_pos hlE hr
    have hU1 : 2 * U ≤ 1 := by
      dsimp only [U]
      rw [mul_div_assoc', div_le_one hr]
      linarith
    -- Since sinh(t) ≥ t for t ≥ 0, (β / √2)² ≤ sinh²(β / √2) = U, so β² ≤ 2 U.
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsinh_ge : β / Real.sqrt 2 ≤ Real.sinh (β / Real.sqrt 2) := by
      have ht : 0 ≤ β / Real.sqrt 2 := div_nonneg hβ0 hsq2_pos.le
      have hstep : ∀ x ≥ (0 : ℝ), x ≤ Real.sinh x := by
        intro x hx
        have hcont : ContinuousOn (fun u => Real.sinh u - u) (Set.Icc 0 x) :=
          (Real.continuous_sinh.sub continuous_id).continuousOn
        have hdiff : DifferentiableOn ℝ (fun u => Real.sinh u - u) (interior (Set.Icc 0 x)) :=
          fun u _ => ((Real.hasDerivAt_sinh u).sub (hasDerivAt_id' u)).differentiableAt.differentiableWithinAt
        have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hcont hdiff (fun u _ => by
          have hd : HasDerivAt (fun s => Real.sinh s - s) (Real.cosh u - 1) u :=
            (Real.hasDerivAt_sinh u).sub (hasDerivAt_id' u)
          rw [hd.deriv]
          linarith [Real.one_le_cosh u])
        have h0 := hmono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
        dsimp only at h0; rw [Real.sinh_zero] at h0; linarith
      exact hstep _ ht
    have hβ2_le : β ^ 2 ≤ 2 * U := by
      have hsq : (β / Real.sqrt 2) ^ 2 ≤ Real.sinh (β / Real.sqrt 2) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hβ0 hsq2_pos.le) hsinh_ge 2
      rw [hconst, div_pow, Real.sq_sqrt (by norm_num)] at hsq
      linarith
    -- sin² β ≤ β² ≤ 2 U ≤ 1, and y ↦ 2y - y² is increasing on [0, 1]
    set y : ℝ := Real.sin β ^ 2
    have hy0 : 0 ≤ y := sq_nonneg _
    have hy_le : y ≤ 2 * U := by
      have habs : |Real.sin β| ≤ |β| := Real.abs_sin_le_abs
      have hsin2 : Real.sin β ^ 2 ≤ β ^ 2 := by
        nlinarith [sq_abs (Real.sin β), sq_abs β, habs, abs_nonneg (Real.sin β), abs_nonneg β]
      exact le_trans hsin2 hβ2_le
    have hquad : 2 * y - y ^ 2 ≤ 2 * (2 * U) - (2 * U) ^ 2 := by
      nlinarith
    have hV1_eq : 1 - Real.cos β ^ 4 = 2 * y - y ^ 2 := by
      have hc2 : Real.cos β ^ 2 = 1 - y := by
        dsimp only [y]; linarith [Real.sin_sq_add_cos_sq β]
      calc 1 - Real.cos β ^ 4 = 1 - (Real.cos β ^ 2) ^ 2 := by ring
        _ = 1 - (1 - y) ^ 2 := by rw [hc2]
        _ = 2 * y - y ^ 2 := by ring
    have hV1_le : (1 - Real.cos β ^ 4) / (4 * lE) ≤ 1 / r - lE / r ^ 2 := by
      rw [hV1_eq]
      have hU_id : (2 * (2 * U) - (2 * U) ^ 2) / (4 * lE) = 1 / r - lE / r ^ 2 := by
        dsimp only [U]
        field_simp [hlE.ne', hr.ne']
        ring
      rw [← hU_id]
      exact div_le_div_of_nonneg_right hquad (by positivity)
    linarith
  have h2 : r < 2 * lE → 1 / (4 * lE) < 1 / r - (1 - Real.cos β ^ 4) / (4 * lE) := by
    intro hlt
    have hinv : 1 / (2 * lE) < 1 / r := one_div_lt_one_div_of_lt hr hlt
    have hcos4 : 0 ≤ Real.cos β ^ 4 := by positivity
    have hV1_le : (1 - Real.cos β ^ 4) / (4 * lE) ≤ 1 / (4 * lE) := by
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hdiff : 1 / (4 * lE) = 1 / (2 * lE) - 1 / (4 * lE) := by
      field_simp [hlE.ne']; ring
    linarith
  refine ⟨h1, h2, ?_⟩
  intro h2a hra
  have ha : 0 < a := lt_of_lt_of_le (by linarith) h2a
  by_cases hcase : 2 * lE ≤ r
  · have hstep := h1 hcase
    have hmono : lE / a ^ 2 ≤ lE / r ^ 2 := by
      exact div_le_div_of_nonneg_left hlE.le (sq_pos_of_pos hr) (pow_le_pow_left₀ hr.le hra 2)
    exact le_trans hmono hstep
  · have hlt : r < 2 * lE := not_le.mp hcase
    have hstep := h2 hlt
    have hcomp : lE / a ^ 2 ≤ 1 / (4 * lE) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos ha) (by positivity)]
      nlinarith
    exact le_trans hcomp hstep.le

/-- **Relativistic Herbst–Salpeter lower bound (`-2726.5 eV` per electron) and `ℓ_Q` groove depth
(`-2.347 × 10²⁷ eV`) at `Z = 9`:** certifies the numerical values in Section 3 of
`dst-009fluorine.tex`. -/
theorem fluorine_herbst_salpeter_and_groove_depth :
    let mc2_eV : ℝ := fMe * fC ^ 2 / fE
    let eta_hs : ℝ := π * 9 * fAlpha / 2
    let hs_eV : ℝ := -mc2_eV * (1 - Real.sqrt (1 - eta_hs ^ 2))
    let lQ : ℝ := Real.sqrt (fAlpha * fHbar * (6.67430e-11 : ℝ) / fC ^ 3)
    let ke2 : ℝ := fAlpha * fHbar * fC
    let groove_eV : ℝ := -(9 * ke2 / (4 * lQ)) / fE
    (-2726.6 : ℝ) < hs_eV ∧ hs_eV < (-2726.4 : ℝ) ∧
      (-2.348e27 : ℝ) < groove_eV ∧ groove_eV < (-2.345e27 : ℝ) := by
  dsimp only
  have hmc2_lo : (510998.94 : ℝ) < fMe * fC ^ 2 / fE := by norm_num [fMe, fC, fE, cMe, cC, cE]
  have hmc2_hi : fMe * fC ^ 2 / fE < (510998.96 : ℝ) := by norm_num [fMe, fC, fE, cMe, cC, cE]
  have hpi_lo : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := pi_lt_d6
  have heta_lo : (0.1031637 : ℝ) < π * 9 * fAlpha / 2 := by
    have : fAlpha = 7.2973525693e-3 := rfl
    rw [this]; nlinarith only [hpi_lo]
  have heta_hi : π * 9 * fAlpha / 2 < (0.1031640 : ℝ) := by
    have : fAlpha = 7.2973525693e-3 := rfl
    rw [this]; nlinarith only [hpi_hi]
  have hsq_lo : (0.9946643 : ℝ) < Real.sqrt (1 - (π * 9 * fAlpha / 2) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith only [heta_lo, heta_hi]
  have hsq_hi : Real.sqrt (1 - (π * 9 * fAlpha / 2) ^ 2) < (0.9946645 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith only [heta_lo, heta_hi]
  have hlQ_lo : (1.3806e-36 : ℝ) < Real.sqrt (fAlpha * fHbar * (6.67430e-11 : ℝ) / fC ^ 3) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num [fAlpha, fHbar, fC, cAlpha, cHbar, cC]
  have hlQ_hi : Real.sqrt (fAlpha * fHbar * (6.67430e-11 : ℝ) / fC ^ 3) < (1.3808e-36 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num [fAlpha, fHbar, fC, cAlpha, cHbar, cC]
  have hke2_lo : (2.30707e-28 : ℝ) < fAlpha * fHbar * fC := by
    norm_num [fAlpha, fHbar, fC, cAlpha, cHbar, cC]
  have hke2_hi : fAlpha * fHbar * fC < (2.30709e-28 : ℝ) := by
    norm_num [fAlpha, fHbar, fC, cAlpha, cHbar, cC]
  have hlQ_pos : 0 < Real.sqrt (fAlpha * fHbar * (6.67430e-11 : ℝ) / fC ^ 3) :=
    lt_trans (by norm_num) hlQ_lo
  have hfE_pos : (0 : ℝ) < fE := by norm_num [fE, cE]
  refine ⟨by nlinarith only [hmc2_hi, hsq_lo], by nlinarith only [hmc2_lo, hsq_hi], ?_, ?_⟩
  · rw [lt_div_iff₀ hfE_pos]
    have hpos : (9 * (fAlpha * fHbar * fC) /
        (4 * Real.sqrt (fAlpha * fHbar * (6.67430e-11 : ℝ) / fC ^ 3))) < 2.348e27 * fE := by
      rw [div_lt_iff₀ (by positivity)]
      have hfE_val : fE = 1.602176634e-19 := rfl
      rw [hfE_val]; nlinarith only [hke2_hi, hlQ_lo]
    linarith
  · rw [div_lt_iff₀ hfE_pos]
    have hpos : 2.345e27 * fE < (9 * (fAlpha * fHbar * fC) /
        (4 * Real.sqrt (fAlpha * fHbar * (6.67430e-11 : ℝ) / fC ^ 3))) := by
      rw [lt_div_iff₀ (by positivity)]
      have hfE_val : fE = 1.602176634e-19 := rfl
      rw [hfE_val]; nlinarith only [hke2_lo, hlQ_hi]
    linarith

end DoubleSpacetimeTheory
