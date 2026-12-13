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

end DoubleSpacetimeTheory
