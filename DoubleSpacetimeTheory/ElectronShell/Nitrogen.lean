import DoubleSpacetimeTheory.ElectronShell.Carbon

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# The nitrogen atom in DST: canonical CODATA constants, N VII scale bounds,
# classical pentagonal bipyramid exclusion, eight-body recoil, and `2p³ ⁴S°` Landé algebra

This module provides the shared CODATA 2018 / nitrogen isotope constants and foundational theorems
of `papers/atoms/dst-007nitrogen.tex` inside double spacetime theory (DST):

1. **Canonical CODATA 2018 & nitrogen (`¹⁴N`, `¹⁵N`) constants (`nMe`, `nM14`, `nM15`, `nHa14`,
   `nHa15`, `nRy14`, `nRy15`, ...).**
2. **N VII (`Z = 7`) spectroscopic scale bounds.**
   - Because the leading short-range signed shift scales as `Z³ = 343`, the `1s`, `2s`, and `2p`
     shifts carry exact coefficients `1372`, `343/2`, and `343/6` of `α³ m_e c²` standing in the
     exact ratios `24 : 3 : 1` (`343×` hydrogen, `343/8×` `He⁺`, `343/27×` `Li²⁺`, `343/64×` `Be³⁺`,
     `343/125×` `B⁴⁺`, `343/216×` `C⁵⁺`) and cannot be canceled by any common rescaling.
   - At `ℓ_E = ℓ_C` (`λ = α`), `δE_{1s} ∈ (272.42, 272.44) eV` and `δE_{2s} - δE_{2p} ∈ (22.70, 22.71) eV`
     (`> 3960 ×` the `≈ 1385 GHz ≈ 5.73 meV` `N⁶⁺` Lamb shift).
   - At `ℓ_E = r_cl` (`λ = α²`), `δE_{1s} ∈ (1.987, 1.989) eV` and
     `δE_{2s} - δE_{2p} ∈ (165.66, 165.68) meV` (`> 28 ×` the `N⁶⁺` Lamb shift and `> 1.52 ×` the
     entire `N⁶⁺` `2p` fine-structure splitting).
   - At DST's charge spacetime length `ℓ_Q` (`λ_Q < 2.61 × 10⁻²⁶`), `δE_{1s} < 9.75 × 10⁻²² eV`
     and `δE_{2s} - δE_{2p} < 8.13 × 10⁻²³ eV`.
3. **Classical (`ℏ → 0`) seven-electron pentagonal bipyramid (`D_{5h}`) & kinetic-to-groove exclusion.**
   - Exact algebraic chord ratios `s₁ = √((5 - √5) / 2) > 1` and `s₂ = √((5 + √5) / 2) > 1` with
     `s₁² + s₂² = 5`, `s₁ s₂ = √5`, and exact common-sphere far-field coefficients
     `C_far^ax = 1/4 + 5√2/4 ∈ (2.0177, 2.0178) < C_far^eq = 1/√2 + 1/s₁ + 1/s₂ ∈ (2.0834, 2.0836) < 7`.
   - Outer-well existence and **uniqueness** for both `D_{5h}` common-sphere orbit classes (`N = 7`)
     and all `Z = 7` sub-polyhedra (`N⁺` octahedron, `N²⁺` TBP, `N³⁺` tetrahedron, `N⁴⁺` triangle,
     `N⁵⁺` diameter).
   - Quadratic asymptotic `ℏ² / (2 m_e ℓ_E²)` gives `2 a₀ / (7 ℓ_E) = 2 / (7 λ)` (`ℓ_E ≫ ℓ_C`).
     The relativistic groove ratio is `4 / (7 α)` (`GrooveExclusion`).
4. **N VII (`N⁶⁺`) reduced mass, Clifford–Dirac fine structure, Lyman-α, and `¹⁵N⁶⁺–¹⁴N⁶⁺` shift.**
5. **Exact eight-body center-of-mass separation and twenty-one-pair mass-polarization operator.**
6. **Dirac Landé `g`-factors (`g(⁴S°_{3/2}) = 2`, `g(³P₁) = g(³P₂) = 3/2`, `g(²P_{1/2,3/2}) = 2/3, 4/3`)
   and exact `L = 0` first-order spin–orbit vanishing for half-filled `N (2p³ ⁴S°_{3/2})`.**
-/

open Real Filter Topology Matrix

namespace DoubleSpacetimeTheory

/-! ### 0. Canonical CODATA 2018 & nitrogen isotope constants -/

noncomputable abbrev nMe : ℝ := cMe
noncomputable abbrev nMp : ℝ := cMp
/-- Bare nuclear mass of `¹⁴N` in kg (`14.00307400443 u - 7 m_e + 1486.057828 eV/c²`). -/
noncomputable abbrev nM14 : ℝ := 2.3246277517e-26
/-- Bare nuclear mass of `¹⁵N` in kg (`15.00010889888 u - 7 m_e + 1486.057828 eV/c²`). -/
noncomputable abbrev nM15 : ℝ := 2.4901892910e-26
noncomputable abbrev nHbar : ℝ := cHbar
noncomputable abbrev nH : ℝ := cH
noncomputable abbrev nC : ℝ := cC
noncomputable abbrev nAlpha : ℝ := cAlpha
noncomputable abbrev nE : ℝ := cE
noncomputable abbrev nKB : ℝ := cKB
noncomputable abbrev nNA : ℝ := cNA
noncomputable abbrev nMu0 : ℝ := cMu0
noncomputable abbrev nUAmu : ℝ := cUAmu

noncomputable abbrev nA0 : ℝ := cA0
noncomputable abbrev nHaJ : ℝ := cHaJ
noncomputable abbrev nHaInf : ℝ := cHaInf
noncomputable abbrev nHa14 : ℝ := nHaInf / (1 + nMe / nM14)
noncomputable abbrev nHa15 : ℝ := nHaInf / (1 + nMe / nM15)
noncomputable abbrev nRyInf : ℝ := cRyInf
noncomputable abbrev nRy14 : ℝ := nRyInf / (1 + nMe / nM14)
noncomputable abbrev nRy15 : ℝ := nRyInf / (1 + nMe / nM15)
noncomputable abbrev nHcNm : ℝ := cHcNm
noncomputable abbrev nCmToEv : ℝ := cCmToEv
noncomputable abbrev nRadRatePref : ℝ := cRadRatePref
noncomputable abbrev nMuB : ℝ := cMuB
noncomputable abbrev nMuN : ℝ := cMuN

lemma nHa14_bounds : (27.2103 : ℝ) < nHa14 ∧ nHa14 < 27.2104 := by norm_num
lemma nHa15_bounds : (27.2103 : ℝ) < nHa15 ∧ nHa15 < 27.2104 := by norm_num
lemma nRy14_bounds : (13.6051 : ℝ) < nRy14 ∧ nRy14 < 13.6052 := by norm_num
lemma nMassRatio_bounds :
    (25519 : ℝ) < nM14 / nMe ∧ nM14 / nMe < 25520 ∧
      (27336 : ℝ) < nM15 / nMe ∧ nM15 / nMe < 27337 := by
  norm_num

/-- Wavelength bracket `lam_lo < nHcNm / (dE * nHa14) < lam_hi` from `0 < dE_lo < dE < dE_hi`. -/
lemma nWavelength_bounds {dE dE_lo dE_hi lam_lo lam_hi : ℝ}
    (hpos : 0 < dE_lo) (hlo : dE_lo < dE) (hhi : dE < dE_hi)
    (hlam_lo : 0 ≤ lam_lo)
    (h1 : lam_lo * (dE_hi * 27.2104) < 1239.84)
    (h2 : 1239.85 < lam_hi * (dE_lo * 27.2103)) :
    lam_lo < nHcNm / (dE * nHa14) ∧ nHcNm / (dE * nHa14) < lam_hi := by
  obtain ⟨hHa_lo, hHa_hi⟩ := nHa14_bounds
  obtain ⟨hhc_lo, hhc_hi⟩ := liHcNm_bounds
  have hdE_pos : 0 < dE := lt_trans hpos hlo
  have hHa_pos : 0 < nHa14 := lt_trans (by norm_num) hHa_lo
  have hden : 0 < dE * nHa14 := mul_pos hdE_pos hHa_pos
  have hprod_hi : dE * nHa14 < dE_hi * 27.2104 := by nlinarith only [hhi, hHa_hi, hdE_pos, hHa_pos]
  have hprod_lo : dE_lo * 27.2103 < dE * nHa14 := by nlinarith only [hpos, hlo, hHa_lo]
  have hlam_hi_pos : 0 < lam_hi := by nlinarith only [hpos, h2]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hprod_hi.le hlam_lo) (lt_trans h1 hhc_lo)
  · rw [div_lt_iff₀ hden]
    exact lt_trans hhc_hi (lt_trans h2 (mul_lt_mul_of_pos_left hprod_lo hlam_hi_pos))

/-! ### 1. N VII (`Z = 7`) spectroscopic scale bounds -/

/-- At nuclear charge `Z = 7`, `4 · (1/2) · Z³ = 686`, so the first-order `1s`, `2s`, and `2p`
shifts of `α³ m_e c²` carry exact coefficients `1372`, `343/2`, and `343/6` standing in the exact
ratios `24 : 3 : 1` (`343×` hydrogen, `343/8×` `He⁺`, `343/27×` `Li²⁺`, `343/64×` `Be³⁺`,
`343/125×` `B⁴⁺`, `343/216×` `C⁵⁺`). -/
theorem nitrogen_ion_shift_coefficients :
    ((4 : ℚ) * (1 / 2) * 7 ^ 3 = 686) ∧
      ((686 : ℚ) / (1 / 2) = 1372) ∧
      ((686 : ℚ) / 4 = 343 / 2) ∧
      ((686 : ℚ) / 12 = 343 / 6) ∧
      ((1372 : ℚ) / (343 / 2) = 8) ∧
      ((1372 : ℚ) / (343 / 6) = 24) ∧
      ((343 / 2 : ℚ) / (343 / 6) = 3) ∧
      ((7 : ℚ) ^ 3 / 2 ^ 3 = 343 / 8) ∧
      ((7 : ℚ) ^ 3 / 3 ^ 3 = 343 / 27) ∧
      ((7 : ℚ) ^ 3 / 4 ^ 3 = 343 / 64) ∧
      ((7 : ℚ) ^ 3 / 5 ^ 3 = 343 / 125) ∧
      ((7 : ℚ) ^ 3 / 6 ^ 3 = 343 / 216) := by
  norm_num

/-- No common rescaling `1 + ε` of the Rydberg energy can simultaneously absorb the
`(n, ℓ)`-dependent first-order signed shift of `N⁶⁺` across `(1s, 2s, 2p)`. -/
theorem nitrogen_ion_no_common_rescaling {lam ε : ℝ} (hlam : lam ≠ 0) :
    ¬ (-(49 : ℝ) * (1 + ε) = -49 + 2744 * lam ∧
       -(49 / 4 : ℝ) * (1 + ε) = -(49 / 4) + 343 * lam ∧
       -(49 / 4 : ℝ) * (1 + ε) = -(49 / 4) + (343 / 3) * lam) := by
  rintro ⟨_, h2s, h2p⟩
  exact hlam (by linarith)

/-- Quantitative `N⁶⁺` spectroscopic exclusion of `ℓ_C` (`> 3960×` Lamb shift) and `r_cl`
(`> 28×` Lamb shift and `> 1.52×` total `2p` fine structure), together with the negligible
signed shift at DST's parameter-free charge spacetime length `ℓ_Q`. -/
theorem nitrogen_ion_scale_exclusion_brackets :
    let dE1s_lC : ℝ := 8 * 343 * nRy14 * nAlpha
    let dE2s2p_lC : ℝ := (2 / 3 : ℝ) * 343 * nRy14 * nAlpha
    let dE1s_rcl : ℝ := 8 * 343 * nRy14 * nAlpha ^ 2
    let dE2s2p_rcl : ℝ := (2 / 3 : ℝ) * 343 * nRy14 * nAlpha ^ 2
    let lamb_N6_eV : ℝ := 5.73e-3
    let fs2p_N6_eV : ℝ := (2401 / 16 : ℝ) * nAlpha ^ 2 * nRy14
    let dE1s_lQ_ub : ℝ := 8 * 343 * nRy14 * (2.61e-26 : ℝ)
    let dE2s2p_lQ_ub : ℝ := (2 / 3 : ℝ) * 343 * nRy14 * (2.61e-26 : ℝ)
    272.42 < dE1s_lC ∧ dE1s_lC < 272.44 ∧
      22.70 < dE2s2p_lC ∧ dE2s2p_lC < 22.71 ∧
      3960 * lamb_N6_eV < dE2s2p_lC ∧
      1.987 < dE1s_rcl ∧ dE1s_rcl < 1.989 ∧
      0.1656 < dE2s2p_rcl ∧ dE2s2p_rcl < 0.1657 ∧
      28 * lamb_N6_eV < dE2s2p_rcl ∧
      1.52 * fs2p_N6_eV < dE2s2p_rcl ∧
      dE1s_lQ_ub < 9.75e-22 ∧
      dE2s2p_lQ_ub < 8.13e-23 := by
  norm_num

/-! ### 2. Classical (`ℏ → 0`) pentagonal bipyramid (`D_{5h}`) & `Z = 7` kinetic exclusion -/

/-- Exact pentagon chord ratios `s₁ = 2 sin(π/5) = √((5 - √5) / 2)` and
`s₂ = 2 sin(2π/5) = √((5 + √5) / 2)` on the unit circle. -/
noncomputable abbrev nPbpS1 : ℝ := √((5 - √5) / 2)
noncomputable abbrev nPbpS2 : ℝ := √((5 + √5) / 2)

/-- Exact algebraic identities and strict numerical brackets for the pentagonal bipyramid (`D_{5h}`)
equatorial chord ratios `s₁, s₂` and common-sphere far-field repulsion coefficients
`C_far^ax = 1/4 + 5√2/4 ∈ (2.0177, 2.0178)` and `C_far^eq = 1/√2 + 1/s₁ + 1/s₂ ∈ (2.0834, 2.0836)`. -/
theorem pentagonal_bipyramid_far_coefficients :
    let chords_ax : List (ℝ × ℝ) := [(1, 2), (5, √2)]
    let chords_eq : List (ℝ × ℝ) := [(2, √2), (2, nPbpS1), (2, nPbpS2)]
    nPbpS1 ^ 2 + nPbpS2 ^ 2 = 5 ∧
      nPbpS1 * nPbpS2 = √5 ∧
      (1 : ℝ) < nPbpS1 ∧ (1.1755 : ℝ) < nPbpS1 ∧ nPbpS1 < 1.1757 ∧
      (1 : ℝ) < nPbpS2 ∧ (1.9020 : ℝ) < nPbpS2 ∧ nPbpS2 < 1.9022 ∧
      polyhedronCfar chords_ax = 1 / 4 + 5 * √2 / 4 ∧
      polyhedronCfar chords_eq = 1 / √2 + 1 / nPbpS1 + 1 / nPbpS2 ∧
      (2.0177 : ℝ) < polyhedronCfar chords_ax ∧ polyhedronCfar chords_ax < 2.0178 ∧
      (2.0834 : ℝ) < polyhedronCfar chords_eq ∧ polyhedronCfar chords_eq < 2.0836 ∧
      polyhedronCfar chords_ax < polyhedronCfar chords_eq ∧
      polyhedronCfar chords_eq < (7 : ℝ) := by
  dsimp only
  have h5lo : (2.23606 : ℝ) < √5 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have h5hi : √5 < (2.23607 : ℝ) := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have h2lo : (1.41421 : ℝ) < √2 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have h2hi : √2 < (1.41422 : ℝ) := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hs1_nonneg : (0 : ℝ) ≤ (5 - √5) / 2 := by linarith
  have hs2_nonneg : (0 : ℝ) ≤ (5 + √5) / 2 := by linarith
  have hs1_sq : nPbpS1 ^ 2 = (5 - √5) / 2 := Real.sq_sqrt hs1_nonneg
  have hs2_sq : nPbpS2 ^ 2 = (5 + √5) / 2 := Real.sq_sqrt hs2_nonneg
  have hs1_lo : (1.17556 : ℝ) < nPbpS1 := lt_sqrt_of_sq_lt (by norm_num) (by linarith)
  have hs1_hi : nPbpS1 < (1.17558 : ℝ) := sqrt_lt_of_lt_sq hs1_nonneg (by norm_num) (by linarith)
  have hs2_lo : (1.90210 : ℝ) < nPbpS2 := lt_sqrt_of_sq_lt (by norm_num) (by linarith)
  have hs2_hi : nPbpS2 < (1.90212 : ℝ) := sqrt_lt_of_lt_sq hs2_nonneg (by norm_num) (by linarith)
  have hprod : nPbpS1 * nPbpS2 = √5 := by
    rw [← Real.sqrt_mul hs1_nonneg]
    congr 1
    have hsq5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith only [hsq5]
  have hcfar_ax : polyhedronCfar [(1, 2), (5, √2)] = 1 / 4 + 5 * √2 / 4 := by
    unfold polyhedronCfar
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2ne : (√2 : ℝ) ≠ 0 := by positivity
    field_simp [h2ne]
    nlinarith only [hsq2]
  have hcfar_eq : polyhedronCfar [(2, √2), (2, nPbpS1), (2, nPbpS2)] =
      1 / √2 + 1 / nPbpS1 + 1 / nPbpS2 := by
    unfold polyhedronCfar
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h2ne : (√2 : ℝ) ≠ 0 := by positivity
    have hs1ne : nPbpS1 ≠ 0 := by linarith
    have hs2ne : nPbpS2 ≠ 0 := by linarith
    field_simp [h2ne, hs1ne, hs2ne]
    ring
  have hinv2_lo : (0.70710 : ℝ) < 1 / √2 := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hinv2_hi : 1 / √2 < (0.70712 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  have hinv1_lo : (0.85064 : ℝ) < 1 / nPbpS1 := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hinv1_hi : 1 / nPbpS1 < (0.85066 : ℝ) := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hinv3_lo : (0.52572 : ℝ) < 1 / nPbpS2 := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hinv3_hi : 1 / nPbpS2 < (0.52574 : ℝ) := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  refine ⟨by linarith, hprod, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    hcfar_ax, hcfar_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private lemma nPolyhedron_unique_outer_root {chords : List (ℝ × ℝ)} {Z ℓ : ℝ}
    (hℓ : 0 < ℓ) (hne : chords ≠ []) (hch : ∀ p ∈ chords, 0 < p.1 ∧ 1 < p.2) :
    (polyhedronCfar chords < Z →
      ∃! R, channelNullRadius ℓ 0 < R ∧ polyhedronOutwardForce chords Z ℓ R = 0) := by
  intro hZ
  have hdich := polyhedron_outer_well_dichotomy (chords := chords) (Z := Z) hℓ hne hch
  obtain ⟨Req, hReq_gt, hReq_zero⟩ := hdich.1 hZ
  have hκ_pos : ∀ R > channelNullRadius ℓ 0, 0 < releaseFactor (channelBeta ℓ R) := fun R hR =>
    releaseFactor_pos_outer (channelBeta_pos_of_pos hℓ (lt_trans (channelNullRadius_pos hℓ 0) hR))
      (channelBeta_lt_pi_div_two hℓ hR)
  let g : ℝ → ℝ := fun R =>
    (chords.map fun p => (p.1 / (2 * p.2)) * chordModulationRatio p.2 ℓ R).sum
  have hforce : ∀ R > channelNullRadius ℓ 0,
      polyhedronOutwardForce chords Z ℓ R =
        (releaseFactor (channelBeta ℓ R) / R ^ 2) * (g R - Z) := by
    intro R hR
    have hR_pos : 0 < R := lt_trans (channelNullRadius_pos hℓ 0) hR
    have hκ := hκ_pos R hR
    have hsum : (chords.map fun p =>
          (p.1 / (2 * p.2)) * releaseFactor (channelBeta ℓ (p.2 * R))).sum =
        releaseFactor (channelBeta ℓ R) * g R := by
      dsimp only [g]
      clear hdich hne hch hZ hReq_zero
      induction chords with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        rw [← ih]
        congr 1
        unfold chordModulationRatio
        field_simp [hκ.ne']
    unfold polyhedronOutwardForce
    rw [hsum]
    field_simp [hR_pos.ne', hκ.ne']
    ring
  have hg_anti : ∀ {R₁ R₂}, channelNullRadius ℓ 0 < R₁ → channelNullRadius ℓ 0 < R₂ →
      R₁ < R₂ → g R₂ < g R₁ := by
    intro R₁ R₂ h1 h2 hlt
    dsimp only [g]
    clear hdich hforce hZ hReq_zero
    induction chords with
    | nil => exact absurd rfl hne
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      have hp := hch p (List.mem_cons_self ..)
      have hcoeff_pos : 0 < p.1 / (2 * p.2) :=
        div_pos hp.1 (mul_pos two_pos (lt_trans zero_lt_one hp.2))
      have hterm : (p.1 / (2 * p.2)) * chordModulationRatio p.2 ℓ R₂ <
          (p.1 / (2 * p.2)) * chordModulationRatio p.2 ℓ R₁ :=
        mul_lt_mul_of_pos_left (chordModulationRatio_strictAnti hp.2 hℓ h1 h2 hlt) hcoeff_pos
      cases ps with
      | nil => simp only [List.map_nil, List.sum_nil, add_zero]; exact hterm
      | cons q qs =>
        have hrest := ih (List.cons_ne_nil _ _) (fun r hr => hch r (List.mem_cons_of_mem _ hr))
        linarith
  have hroot_g : ∀ R > channelNullRadius ℓ 0,
      polyhedronOutwardForce chords Z ℓ R = 0 → g R = Z := by
    intro R hR hz
    rw [hforce R hR] at hz
    have hR_pos : 0 < R := lt_trans (channelNullRadius_pos hℓ 0) hR
    have hfac : 0 < releaseFactor (channelBeta ℓ R) / R ^ 2 :=
      div_pos (hκ_pos R hR) (pow_pos hR_pos 2)
    have hgz : g R - Z = 0 := (mul_eq_zero.mp hz).resolve_left hfac.ne'
    linarith
  refine ⟨Req, ⟨hReq_gt, hReq_zero⟩, fun R' ⟨hR'_gt, hR'_zero⟩ => ?_⟩
  by_contra hneR
  have hg1 := hroot_g Req hReq_gt hReq_zero
  have hg2 := hroot_g R' hR'_gt hR'_zero
  rcases lt_or_gt_of_ne hneR with hlt | hgt
  · linarith [hg_anti hR'_gt hReq_gt hlt]
  · linarith [hg_anti hReq_gt hR'_gt hgt]

/-- Existence and **uniqueness** of classical outer-well equilibria at `Z = 7` across the full
polyhedral hierarchy: `N` pentagonal bipyramid (`D_{5h}`, both axial and equatorial common-sphere
orbits, `N = 7`), `N⁺` regular octahedron (`N = 6`), `N²⁺` TBP (`N = 5`), `N³⁺` regular
tetrahedron (`N = 4`), `N⁴⁺` equilateral triangle (`N = 3`), and `N⁵⁺` diameter (`N = 2`). -/
theorem nitrogen_classical_ion_equilibria_exist {ℓ : ℝ} (hℓ : 0 < ℓ) :
    let r0 := channelNullRadius ℓ 0
    (∃! R, r0 < R ∧ polyhedronOutwardForce [(1, 2), (5, √2)] 7 ℓ R = 0) ∧
    (∃! R, r0 < R ∧ polyhedronOutwardForce [(2, √2), (2, nPbpS1), (2, nPbpS2)] 7 ℓ R = 0) ∧
    (∃! R, r0 < R ∧ polyhedronOutwardForce [(4, √2), (1, 2)] 7 ℓ R = 0) ∧
    (∃! R, r0 < R ∧ polyhedronOutwardForce [(1, 2), (3, √2)] 7 ℓ R = 0) ∧
    (∃! R, r0 < R ∧ polyhedronOutwardForce [(2, √3), (2, √2)] 7 ℓ R = 0) ∧
    (∃! R, r0 < R ∧ polyhedronOutwardForce [(3, √(8 / 3 : ℝ))] 7 ℓ R = 0) ∧
    (∃! R, r0 < R ∧ polyhedronOutwardForce [(2, √3)] 7 ℓ R = 0) ∧
    (∃! R, r0 < R ∧ polyhedronOutwardForce [(1, 2)] 7 ℓ R = 0) := by
  dsimp only
  have hpbp := pentagonal_bipyramid_far_coefficients
  have hsq2 : (1 : ℝ) < √2 := octahedron_far_coefficient.2.1
  have hsq3 : (1 : ℝ) < √3 := trigonal_bipyramid_far_coefficients.2.2.2.1
  have hpbp_ax := nPolyhedron_unique_outer_root (Z := 7) hℓ (List.cons_ne_nil _ _) (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨by norm_num, hsq2⟩) (lt_trans hpbp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpbp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  have hpbp_eq := nPolyhedron_unique_outer_root (Z := 7) hℓ (List.cons_ne_nil _ _) (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by norm_num, hsq2⟩
    · exact ⟨by norm_num, hpbp.2.2.1⟩
    · exact ⟨by norm_num, hpbp.2.2.2.2.2.1⟩) hpbp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hoct := (carbon_octahedron_outer_well (Z := 7) hℓ).1
    (by linarith [octahedron_far_coefficient.2.2.2.2])
  have htbp_all := boron_tbp_common_sphere_outer_well (Z := 7) hℓ
  have hax_lt : (1 / 4 + 3 * √2 / 4 : ℝ) < 7 := by
    have h2 : √2 < (1.4143 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
    linarith
  have heq_lt : (1 / √3 + 1 / √2 : ℝ) < 7 := by
    have hd2 : (1 : ℝ) / √2 < 1 := (div_lt_one (by positivity)).mpr hsq2
    have hd3 : (1 : ℝ) / √3 < 1 := (div_lt_one (by positivity)).mpr hsq3
    linarith
  have htbp_ax := htbp_all.1 hax_lt
  have htbp_eq := htbp_all.2.1 heq_lt
  have htet := (beryllium_tetrahedron_outer_well (Z := 7) hℓ).1
    (by linarith [tetrahedron_far_coefficient.2.2.2])
  have htri_cfar : polyhedronCfar [(2, √3)] < 7 := by
    unfold polyhedronCfar
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have htri := nPolyhedron_unique_outer_root (Z := 7) hℓ (List.cons_ne_nil _ _) (by
    intro p hp; simp only [List.mem_singleton] at hp; rw [hp]; exact ⟨by norm_num, hsq3⟩) htri_cfar
  have hdiam_cfar : polyhedronCfar [(1, 2)] < 7 := by
    unfold polyhedronCfar
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    norm_num
  have hdiam := nPolyhedron_unique_outer_root (Z := 7) hℓ (List.cons_ne_nil _ _) (by
    intro p hp; simp only [List.mem_singleton] at hp; rw [hp]; exact ⟨by norm_num, by norm_num⟩) hdiam_cfar
  exact ⟨hpbp_ax, hpbp_eq, hoct, htbp_ax, htbp_eq, htet, htri, hdiam⟩

/-- Quadratic kinetic ratio at `Z = 7`, the asymptotic `ℓ_E ≫ ℓ_C`:
`ℏ² / (2 m_e ℓ_E²)` over `7 k e² / (4 ℓ_E)` equals `2 a₀ / (7 ℓ_E)`. -/
theorem nitrogen_kinetic_to_groove_ratio {ℏ me ke2 lE a0 : ℝ}
    (hme : 0 < me) (hke2 : 0 < ke2) (hlE : 0 < lE) (ha0 : a0 = ℏ ^ 2 / (me * ke2)) :
    (ℏ ^ 2 / (2 * me * lE ^ 2)) / (7 * ke2 / (4 * lE)) = 2 * a0 / (7 * lE) := by
  rw [ha0]; field_simp [hme.ne', hke2.ne', hlE.ne']; ring

/-- Brackets for the quadratic estimate at `Z = 7` on `ℓ_C`, `r_cl`, and `ℓ_Q`.
The relativistic groove ratio is not this `1 / ℓ_E` family. -/
theorem nitrogen_kinetic_exclusion_brackets :
    let ratio_lC : ℝ := 2 / (7 * nAlpha)
    let ratio_rcl : ℝ := 2 / (7 * nAlpha ^ 2)
    let ratio_lQ_lb : ℝ := 2 / (7 * 2.61e-26)
    39.1 < ratio_lC ∧ ratio_lC < 39.2 ∧
      5364 < ratio_rcl ∧ ratio_rcl < 5366 ∧
      1.09e25 < ratio_lQ_lb := by
  norm_num

/-! ### 3. N VII (`N⁶⁺`) reduced mass, Dirac fine structure, Lyman-α, and isotope shift -/

/-- Exact Dirac `O((Zα)²)` identities at `Z = 7`:
- `1s_{1/2}` shift: `-(2401/4) α² Ry`
- exact `2s_{1/2} = 2p_{1/2}` degeneracy: `-(12005/64) α² Ry`
- `2p_{3/2} - 2p_{1/2}` fine-structure splitting: `(2401/16) α² Ry` (`2401×` hydrogen). -/
theorem nitrogen_ion_dirac_identities (α Ry : ℝ) :
    (-(7 * α) ^ 2 / 1 ^ 2 * (1 / 1 - 3 / 4) * (49 * Ry / 1 ^ 2) = -(2401 / 4) * α ^ 2 * Ry) ∧
    (-(7 * α) ^ 2 / 2 ^ 2 * (2 / 1 - 3 / 4) * (49 * Ry / 2 ^ 2) = -(12005 / 64) * α ^ 2 * Ry) ∧
    (-(7 * α) ^ 2 / 2 ^ 2 * (2 / 2 - 3 / 4) * (49 * Ry / 2 ^ 2) = -(2401 / 64) * α ^ 2 * Ry) ∧
    (-(2401 / 64) * α ^ 2 * Ry - (-(12005 / 64) * α ^ 2 * Ry) = (2401 / 16) * α ^ 2 * Ry) ∧
    ((7 : ℝ) ^ 4 = 2401) := by
  refine ⟨by ring, by ring, by ring, by ring, by norm_num⟩

/-- Quantitative `N⁶⁺` spectroscopic brackets: ground Bohr radius (`7.560 pm`), nonrelativistic
and Dirac `1s_{1/2}` energies (`-666.653 / -667.088 eV`, `41.6 meV` QED `1s` Lamb shift excess),
`2p` fine structure (`108.72 meV`, `26.288 THz`, `876.88 cm⁻¹`), Lyman-α (`2.480 nm`), and
`¹⁵N⁶⁺ – ¹⁴N⁶⁺` `1s` normal mass isotope shift (`1.737 meV`, `420.0 GHz`). -/
theorem nitrogen_ion_dirac_and_isotope_brackets :
    let a_N6p_pm : ℝ := (nA0 * 1e12 / 7) * (1 + nMe / nM14)
    let E1s_nr : ℝ := -49 * nRy14
    let dE_dirac1s : ℝ := -(2401 / 4 : ℝ) * nAlpha ^ 2 * nRy14
    let E1s_dirac : ℝ := E1s_nr + dE_dirac1s
    let dE_dirac2s : ℝ := -(12005 / 64 : ℝ) * nAlpha ^ 2 * nRy14
    let fs2p_eV : ℝ := (2401 / 16 : ℝ) * nAlpha ^ 2 * nRy14
    let lyA_eV : ℝ := (147 / 4 : ℝ) * nRy14
    let iso_eV : ℝ := 49 * (nRy15 - nRy14)
    7.559 < a_N6p_pm ∧ a_N6p_pm < 7.561 ∧
      -666.654 < E1s_nr ∧ E1s_nr < -666.652 ∧
      -0.4349 < dE_dirac1s ∧ dE_dirac1s < -0.4348 ∧
      -667.089 < E1s_dirac ∧ E1s_dirac < -667.087 ∧
      0.0415 < (-E1s_dirac) - 667.04614 ∧ (-E1s_dirac) - 667.04614 < 0.0417 ∧
      -0.1360 < dE_dirac2s ∧ dE_dirac2s < -0.1358 ∧
      0.10871 < fs2p_eV ∧ fs2p_eV < 0.10873 ∧
      26.28 < fs2p_eV * nE / nH / 1e12 ∧ fs2p_eV * nE / nH / 1e12 < 26.30 ∧
      876.85 < fs2p_eV * nE / (nH * nC * 100) ∧ fs2p_eV * nE / (nH * nC * 100) < 876.91 ∧
      2.479 < nHcNm / lyA_eV ∧ nHcNm / lyA_eV < 2.481 ∧
      1.735e-3 < iso_eV ∧ iso_eV < 1.738e-3 ∧
      419.6 < iso_eV * nE / nH / 1e9 ∧ iso_eV * nE / nH / 1e9 < 420.3 := by
  norm_num

/-! ### 4. Exact eight-body center-of-mass separation and twenty-one-pair mass polarization -/

private lemma nitrogen_eight_body_cm_1d {M m : ℝ} (hM : 0 < M) (hm : 0 < m)
    (P p₁ p₂ p₃ p₄ p₅ p₆ p₇ : ℝ) :
    let Mtot := M + 7 * m
    let μ := m * M / (m + M)
    let pR := (M / Mtot) * P - (p₁ + p₂ + p₃ + p₄ + p₅ + p₆ + p₇)
    let px₁ := (m / Mtot) * P + p₁
    let px₂ := (m / Mtot) * P + p₂
    let px₃ := (m / Mtot) * P + p₃
    let px₄ := (m / Mtot) * P + p₄
    let px₅ := (m / Mtot) * P + p₅
    let px₆ := (m / Mtot) * P + p₆
    let px₇ := (m / Mtot) * P + p₇
    pR ^ 2 / (2 * M) +
      (px₁ ^ 2 + px₂ ^ 2 + px₃ ^ 2 + px₄ ^ 2 + px₅ ^ 2 + px₆ ^ 2 + px₇ ^ 2) / (2 * m) =
    P ^ 2 / (2 * Mtot) +
      (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2 + p₆ ^ 2 + p₇ ^ 2) / (2 * μ) +
      (p₁ * p₂ + p₁ * p₃ + p₁ * p₄ + p₁ * p₅ + p₁ * p₆ + p₁ * p₇ +
       p₂ * p₃ + p₂ * p₄ + p₂ * p₅ + p₂ * p₆ + p₂ * p₇ +
       p₃ * p₄ + p₃ * p₅ + p₃ * p₆ + p₃ * p₇ +
       p₄ * p₅ + p₄ * p₆ + p₄ * p₇ +
       p₅ * p₆ + p₅ * p₇ + p₆ * p₇) / M := by
  dsimp only
  have hMtot : M + 7 * m ≠ 0 := by positivity
  have hmM : m + M ≠ 0 := by positivity
  field_simp [hM.ne', hm.ne', hMtot, hmM]
  ring

/-- Exact eight-body center-of-mass kinetic-energy identity for neutral nitrogen (nucleus of mass `M`
plus seven electrons of mass `m`):
`p_R² / (2M) + ∑_{i=1}^7 p_{x_i}² / (2m) = P² / (2(M + 7m)) + (1/(2μ)) ∑ p_i² + (1/M) ∑_{i<j} p_i · p_j`
with `C(7, 2) = 21` electron-pair mass-polarization cross terms. -/
theorem nitrogen_eight_body_cm_kinetic {M m : ℝ} (hM : 0 < M) (hm : 0 < m)
    (P p₁ p₂ p₃ p₄ p₅ p₆ p₇ : Fin 3 → ℝ) :
    let Mtot := M + 7 * m
    let μ := m * M / (m + M)
    let pR : Fin 3 → ℝ := fun k => (M / Mtot) * P k -
      (p₁ k + p₂ k + p₃ k + p₄ k + p₅ k + p₆ k + p₇ k)
    let px₁ : Fin 3 → ℝ := fun k => (m / Mtot) * P k + p₁ k
    let px₂ : Fin 3 → ℝ := fun k => (m / Mtot) * P k + p₂ k
    let px₃ : Fin 3 → ℝ := fun k => (m / Mtot) * P k + p₃ k
    let px₄ : Fin 3 → ℝ := fun k => (m / Mtot) * P k + p₄ k
    let px₅ : Fin 3 → ℝ := fun k => (m / Mtot) * P k + p₅ k
    let px₆ : Fin 3 → ℝ := fun k => (m / Mtot) * P k + p₆ k
    let px₇ : Fin 3 → ℝ := fun k => (m / Mtot) * P k + p₇ k
    (∑ k : Fin 3, pR k ^ 2) / (2 * M) +
      ((∑ k : Fin 3, px₁ k ^ 2) + (∑ k : Fin 3, px₂ k ^ 2) + (∑ k : Fin 3, px₃ k ^ 2) +
       (∑ k : Fin 3, px₄ k ^ 2) + (∑ k : Fin 3, px₅ k ^ 2) + (∑ k : Fin 3, px₆ k ^ 2) +
       (∑ k : Fin 3, px₇ k ^ 2)) / (2 * m) =
    (∑ k : Fin 3, P k ^ 2) / (2 * Mtot) +
      ((∑ k : Fin 3, p₁ k ^ 2) + (∑ k : Fin 3, p₂ k ^ 2) + (∑ k : Fin 3, p₃ k ^ 2) +
       (∑ k : Fin 3, p₄ k ^ 2) + (∑ k : Fin 3, p₅ k ^ 2) + (∑ k : Fin 3, p₆ k ^ 2) +
       (∑ k : Fin 3, p₇ k ^ 2)) / (2 * μ) +
      ((∑ k : Fin 3, p₁ k * p₂ k) + (∑ k : Fin 3, p₁ k * p₃ k) + (∑ k : Fin 3, p₁ k * p₄ k) +
       (∑ k : Fin 3, p₁ k * p₅ k) + (∑ k : Fin 3, p₁ k * p₆ k) + (∑ k : Fin 3, p₁ k * p₇ k) +
       (∑ k : Fin 3, p₂ k * p₃ k) + (∑ k : Fin 3, p₂ k * p₄ k) + (∑ k : Fin 3, p₂ k * p₅ k) +
       (∑ k : Fin 3, p₂ k * p₆ k) + (∑ k : Fin 3, p₂ k * p₇ k) +
       (∑ k : Fin 3, p₃ k * p₄ k) + (∑ k : Fin 3, p₃ k * p₅ k) + (∑ k : Fin 3, p₃ k * p₆ k) +
       (∑ k : Fin 3, p₃ k * p₇ k) +
       (∑ k : Fin 3, p₄ k * p₅ k) + (∑ k : Fin 3, p₄ k * p₆ k) + (∑ k : Fin 3, p₄ k * p₇ k) +
       (∑ k : Fin 3, p₅ k * p₆ k) + (∑ k : Fin 3, p₅ k * p₇ k) +
       (∑ k : Fin 3, p₆ k * p₇ k)) / M := by
  dsimp only
  simp only [Fin.sum_univ_three]
  have h0 := nitrogen_eight_body_cm_1d hM hm (P 0) (p₁ 0) (p₂ 0) (p₃ 0) (p₄ 0) (p₅ 0) (p₆ 0) (p₇ 0)
  have h1 := nitrogen_eight_body_cm_1d hM hm (P 1) (p₁ 1) (p₂ 1) (p₃ 1) (p₄ 1) (p₅ 1) (p₆ 1) (p₇ 1)
  have h2 := nitrogen_eight_body_cm_1d hM hm (P 2) (p₁ 2) (p₂ 2) (p₃ 2) (p₄ 2) (p₅ 2) (p₆ 2) (p₇ 2)
  dsimp only at h0 h1 h2
  linear_combination h0 + h1 + h2

/-! ### 5. Dirac Landé `g`-factors and `L = 0` spin–orbit vanishing of neutral `N (⁴S°_{3/2})` -/

/-- Exact Dirac Landé `g`-factors across nitrogen's open-`2p` charge states and exact vanishing
of the first-order spin–orbit factor `(J(J+1) - L(L+1) - S(S+1))/2` for half-filled `N (⁴S°_{3/2})`. -/
theorem nitrogen_lande_g_and_halfshell_so :
    landeG 0 (3 / 2) (3 / 2) = 2 ∧
      landeG 1 1 1 = 3 / 2 ∧
      landeG 1 1 2 = 3 / 2 ∧
      landeG 1 (1 / 2) (1 / 2) = 2 / 3 ∧
      landeG 1 (1 / 2) (3 / 2) = 4 / 3 ∧
      ((3 / 2 : ℝ) * (5 / 2) - 0 * 1 - (3 / 2) * (5 / 2)) / 2 = 0 ∧
      Nat.choose 7 2 = 21 := by
  refine ⟨by norm_num [landeG], by norm_num [landeG], by norm_num [landeG],
    by norm_num [landeG], by norm_num [landeG], by norm_num, by decide⟩

end DoubleSpacetimeTheory
