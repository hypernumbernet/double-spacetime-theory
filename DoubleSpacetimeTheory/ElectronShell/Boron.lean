import DoubleSpacetimeTheory.ElectronShell.Beryllium

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# The boron atom in DST: canonical CODATA constants, B V scale bounds,
# classical trigonal bipyramid exclusion, six-body recoil, and `2p` spin–orbit algebra

This module provides the shared CODATA 2018 / boron isotope constants and foundational theorems
of `papers/atoms/dst-005boron.tex` inside double spacetime theory (DST):

1. **Canonical CODATA 2018 & boron (`¹¹B`, `¹⁰B`) constants (`bMe`, `bM11`, `bM10`, `bHa11`,
   `bHa10`, `bRy11`, `bRy10`, ...).**
2. **B V (`Z = 5`) spectroscopic scale bounds.**
   - Because the leading short-range signed shift scales as `Z³ = 125`, the `1s`, `2s`, and `2p`
     shifts carry exact coefficients `500`, `125/2`, and `125/6` standing in the exact ratios
     `24 : 3 : 1` (`125×` hydrogen, `125/8×` `He⁺`, `125/27×` `Li²⁺`, `125/64×` `Be³⁺`) and
     cannot be canceled by any common rescaling.
   - At `ℓ_E = ℓ_C` (`λ = α`), `δE_{1s} ∈ (99.28, 99.29) eV` and `δE_{2s} - δE_{2p} ∈ (8.273, 8.274) eV`
     (`> 4860 ×` the `≈ 411 GHz ≈ 1.70 meV` `B⁴⁺` Lamb shift).
   - At `ℓ_E = r_cl` (`λ = α²`), `δE_{1s} ∈ (0.724, 0.725) eV` and
     `δE_{2s} - δE_{2p} ∈ (60.37, 60.38) meV` (`> 35 ×` the `B⁴⁺` Lamb shift and `> 2.13 ×` the
     entire `B⁴⁺` `2p` fine-structure splitting).
   - At DST's charge spacetime length `ℓ_Q` (`λ_Q < 2.61 × 10⁻²⁶`), `δE_{1s} < 3.56 × 10⁻²² eV`
     and `δE_{2s} - δE_{2p} < 2.97 × 10⁻²³ eV`.
3. **Classical (`ℏ → 0`) five-electron trigonal bipyramid (`D₃h`) & kinetic-to-groove exclusion.**
   - Exact far-field repulsion coefficients `C_far^ax = 1/4 + 3 √2 / 4 ∈ (1.3106, 1.3107)` and
     `C_far^eq = 1/√3 + 1/√2 ∈ (1.2844, 1.2845)` (`C_far^eq < C_far^ax < 5`).
   - Outer-well existence, **uniqueness**, and restoring force for both common-sphere orbits
     (`Z > C_far^ax` and `Z > C_far^eq`) and for the `B⁺` tetrahedron, `B²⁺` triangle, and
     `B³⁺` diameter at `Z = 5`, together with the exact orbit-force difference identity showing
     why near-field `κ` suppression drives oblate relaxation (`R_a < R_e`).
   - Quadratic asymptotic `ℏ² / (2 m_e ℓ_E²)` gives `2 a₀ / (5 ℓ_E) = 2 / (5 λ)` (`ℓ_E ≫ ℓ_C`).
     The relativistic groove ratio is `4 / (5 α)` (`GrooveExclusion`).
4. **B V (`B⁴⁺`) reduced mass, Clifford–Dirac fine structure, Lyman-α, and `¹¹B⁴⁺–¹⁰B⁴⁺` shift.**
5. **Exact six-body center-of-mass separation and ten-pair mass-polarization operator.**
6. **Dirac Landé `g`-factors (`g(²P_{1/2}) = 2/3`, `g(²P_{3/2}) = 4/3`) and closed `1s² 2s²`
   singlet spin vanishing in neutral boron.**
-/

open Real Filter Topology Matrix

namespace DoubleSpacetimeTheory

/-! ### 0. Canonical CODATA 2018 & boron isotope constants -/

noncomputable abbrev bMe : ℝ := beMe
noncomputable abbrev bMp : ℝ := beMp
noncomputable abbrev bM11 : ℝ := 1.8276828151e-26
noncomputable abbrev bM10 : ℝ := 1.6622319481e-26
noncomputable abbrev bHbar : ℝ := beHbar
noncomputable abbrev bH : ℝ := beH
noncomputable abbrev bC : ℝ := beC
noncomputable abbrev bAlpha : ℝ := beAlpha
noncomputable abbrev bE : ℝ := beE
noncomputable abbrev bKB : ℝ := beKB
noncomputable abbrev bNA : ℝ := beNA
noncomputable abbrev bMu0 : ℝ := beMu0
noncomputable abbrev bUAmu : ℝ := beUAmu

noncomputable abbrev bA0 : ℝ := beA0
noncomputable abbrev bHaJ : ℝ := beHaJ
noncomputable abbrev bHaInf : ℝ := beHaInf
noncomputable abbrev bHa11 : ℝ := bHaInf / (1 + bMe / bM11)
noncomputable abbrev bHa10 : ℝ := bHaInf / (1 + bMe / bM10)
noncomputable abbrev bRyInf : ℝ := beRyInf
noncomputable abbrev bRy11 : ℝ := bRyInf / (1 + bMe / bM11)
noncomputable abbrev bRy10 : ℝ := bRyInf / (1 + bMe / bM10)
noncomputable abbrev bHcNm : ℝ := beHcNm
noncomputable abbrev bCmToEv : ℝ := beCmToEv
noncomputable abbrev bRadRatePref : ℝ := beRadRatePref
noncomputable abbrev bMuB : ℝ := beMuB
noncomputable abbrev bMuN : ℝ := beMuN

lemma bHa11_bounds : (27.2100 : ℝ) < bHa11 ∧ bHa11 < 27.2101 := by norm_num
lemma bHa10_bounds : (27.2098 : ℝ) < bHa10 ∧ bHa10 < 27.2100 := by norm_num
lemma bRy11_bounds : (13.6050 : ℝ) < bRy11 ∧ bRy11 < 13.6051 := by norm_num
lemma bMassRatio_bounds :
    (20063 : ℝ) < bM11 / bMe ∧ bM11 / bMe < 20064 ∧
      (18247 : ℝ) < bM10 / bMe ∧ bM10 / bMe < 18248 := by
  norm_num

/-- Wavelength bracket `lam_lo < bHcNm / (dE * bHa11) < lam_hi` from `0 < dE_lo < dE < dE_hi`. -/
lemma bWavelength_bounds {dE dE_lo dE_hi lam_lo lam_hi : ℝ}
    (hpos : 0 < dE_lo) (hlo : dE_lo < dE) (hhi : dE < dE_hi)
    (hlam_lo : 0 ≤ lam_lo)
    (h1 : lam_lo * (dE_hi * 27.2101) < 1239.84)
    (h2 : 1239.85 < lam_hi * (dE_lo * 27.2100)) :
    lam_lo < bHcNm / (dE * bHa11) ∧ bHcNm / (dE * bHa11) < lam_hi := by
  obtain ⟨hHa_lo, hHa_hi⟩ := bHa11_bounds
  obtain ⟨hhc_lo, hhc_hi⟩ := liHcNm_bounds
  have hdE_pos : 0 < dE := lt_trans hpos hlo
  have hHa_pos : 0 < bHa11 := lt_trans (by norm_num) hHa_lo
  have hden : 0 < dE * bHa11 := mul_pos hdE_pos hHa_pos
  have hprod_hi : dE * bHa11 < dE_hi * 27.2101 := by nlinarith only [hhi, hHa_hi, hdE_pos, hHa_pos]
  have hprod_lo : dE_lo * 27.2100 < dE * bHa11 := by nlinarith only [hpos, hlo, hHa_lo]
  have hlam_hi_pos : 0 < lam_hi := by nlinarith only [hpos, h2]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hprod_hi.le hlam_lo) (lt_trans h1 hhc_lo)
  · rw [div_lt_iff₀ hden]
    exact lt_trans hhc_hi (lt_trans h2 (mul_lt_mul_of_pos_left hprod_lo hlam_hi_pos))

/-! ### 1. B V (`Z = 5`) spectroscopic scale bounds -/

/-- At nuclear charge `Z = 5`, `4 · (1/2) · Z³ = 250`, so the first-order `1s`, `2s`, and `2p`
shifts of `α³ m_e c²` carry exact coefficients `500`, `125/2`, and `125/6` standing in the exact
ratios `24 : 3 : 1` (`125×` hydrogen, `125/8×` `He⁺`, `125/27×` `Li²⁺`, and `125/64×` `Be³⁺`). -/
theorem boron_ion_shift_coefficients :
    ((4 : ℚ) * (1 / 2) * 5 ^ 3 = 250) ∧
      ((250 : ℚ) / (1 / 2) = 500) ∧
      ((250 : ℚ) / 4 = 125 / 2) ∧
      ((250 : ℚ) / 12 = 125 / 6) ∧
      ((500 : ℚ) / (125 / 2) = 8) ∧
      ((500 : ℚ) / (125 / 6) = 24) ∧
      ((125 / 2 : ℚ) / (125 / 6) = 3) ∧
      ((5 : ℚ) ^ 3 / 2 ^ 3 = 125 / 8) ∧
      ((5 : ℚ) ^ 3 / 3 ^ 3 = 125 / 27) ∧
      ((5 : ℚ) ^ 3 / 4 ^ 3 = 125 / 64) := by
  norm_num

/-- No common rescaling factor `ε` can cancel DST's first-order signed-channel shifts across any
two of the `1s`, `2s`, and `2p` levels of `B⁴⁺`. -/
theorem boron_ion_no_common_rescaling {lam ε : ℝ} (hlam : lam ≠ 0) :
    ¬ (4 * (5 : ℝ) ^ 3 * lam / (1 ^ 3 * (1 / 2 : ℝ)) = ε ∧
        4 * (5 : ℝ) ^ 3 * lam / (2 ^ 3 * (1 / 2 : ℝ)) = ε) ∧
    ¬ (4 * (5 : ℝ) ^ 3 * lam / (2 ^ 3 * (1 / 2 : ℝ)) = ε ∧
        4 * (5 : ℝ) ^ 3 * lam / (2 ^ 3 * (3 / 2 : ℝ)) = ε) ∧
    ¬ (4 * (5 : ℝ) ^ 3 * lam / (1 ^ 3 * (1 / 2 : ℝ)) = ε ∧
        4 * (5 : ℝ) ^ 3 * lam / (2 ^ 3 * (3 / 2 : ℝ)) = ε) :=
  beryllium_ion_no_common_rescaling (Z := 5) (by norm_num) hlam

/-- Quantitative spectroscopic exclusion of `ℓ_E = ℓ_C` (`λ = α`) and `ℓ_E = r_cl` (`λ = α²`)
in `B V` (`B⁴⁺`, `Z = 5`), together with the `< 3.56 × 10⁻²² eV` residual at `ℓ_E = ℓ_Q`. -/
theorem boron_ion_scale_exclusion_brackets :
    let dE1s_lC : ℝ := 8 * 125 * bRy11 * bAlpha
    let dE2s2p_lC : ℝ := (2 / 3 : ℝ) * 125 * bRy11 * bAlpha
    let dE1s_rcl : ℝ := 8 * 125 * bRy11 * bAlpha ^ 2
    let dE2s2p_rcl : ℝ := (2 / 3 : ℝ) * 125 * bRy11 * bAlpha ^ 2
    let lamb_B4_eV : ℝ := 411e9 * bH / bE
    let fs2p_B4_eV : ℝ := (625 / 16 : ℝ) * bAlpha ^ 2 * bRy11
    let lamQ_hi : ℝ := 2.61e-26
    99.28 < dE1s_lC ∧ dE1s_lC < 99.29 ∧
      8.273 < dE2s2p_lC ∧ dE2s2p_lC < 8.274 ∧
      1.69e-3 < lamb_B4_eV ∧ lamb_B4_eV < 1.71e-3 ∧
      4860 * lamb_B4_eV < dE2s2p_lC ∧
      0.724 < dE1s_rcl ∧ dE1s_rcl < 0.725 ∧
      0.06037 < dE2s2p_rcl ∧ dE2s2p_rcl < 0.06038 ∧
      35 * lamb_B4_eV < dE2s2p_rcl ∧
      2.13 * fs2p_B4_eV < dE2s2p_rcl ∧
      8 * 125 * bRy11 * lamQ_hi < 3.56e-22 ∧
      (2 / 3 : ℝ) * 125 * bRy11 * lamQ_hi < 2.97e-23 := by
  dsimp only
  norm_num

/-! ### 2. Classical (`ℏ → 0`) five-electron trigonal bipyramid & kinetic-to-groove exclusion -/

/-- Exact far-field repulsion coefficients of the axial and equatorial orbits of the common-sphere
five-electron trigonal bipyramid (`D₃h`):
`C_far^ax = 1/4 + 3 √2 / 4 ∈ (1.3106, 1.3107)`, `C_far^eq = 1/√3 + 1/√2 ∈ (1.2844, 1.2845)`,
with every chord ratio strictly exceeding `1` and `C_far^eq < C_far^ax < 5`. -/
theorem trigonal_bipyramid_far_coefficients :
    polyhedronCfar [(1, 2), (3, √2)] = 1 / 4 + 3 * √2 / 4 ∧
      polyhedronCfar [(2, √3), (2, √2)] = 1 / √3 + 1 / √2 ∧
      (1 : ℝ) < √2 ∧ (1 : ℝ) < √3 ∧
      (1.3106 : ℝ) < 1 / 4 + 3 * √2 / 4 ∧ 1 / 4 + 3 * √2 / 4 < 1.3107 ∧
      (1.2844 : ℝ) < 1 / √3 + 1 / √2 ∧ 1 / √3 + 1 / √2 < 1.2845 ∧
      (1 / √3 + 1 / √2 : ℝ) < 1 / 4 + 3 * √2 / 4 ∧
      (1 / 4 + 3 * √2 / 4 : ℝ) < 5 := by
  have hsq2_lo : (1.41421 : ℝ) < √2 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hsq2_hi : √2 < (1.41422 : ℝ) := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hsq3_lo : (1.73205 : ℝ) < √3 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hsq3_hi : √3 < (1.73206 : ℝ) := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hinv2_lo : (0.70710 : ℝ) < 1 / √2 := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hinv2_hi : 1 / √2 < (0.70712 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  have hinv3_lo : (0.57734 : ℝ) < 1 / √3 := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hinv3_hi : 1 / √3 < (0.57736 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  refine ⟨?_, ?_, lt_trans (by norm_num) hsq2_lo, lt_trans (by norm_num) hsq3_lo,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · unfold polyhedronCfar
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hsq2_pos : (0 : ℝ) < √2 := by positivity
    have hsq2_sq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hsq2_pos.ne']
    nlinarith [hsq2_sq]
  · unfold polyhedronCfar
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hsq2_pos : (0 : ℝ) < √2 := by positivity
    have hsq3_pos : (0 : ℝ) < √3 := by positivity
    field_simp [hsq2_pos.ne', hsq3_pos.ne']

/-- Helper: unique restoring outer-well equilibrium for any chord list with all chords `c > 1`. -/
private lemma polyhedron_unique_outer_root {chords : List (ℝ × ℝ)} {Z ℓ : ℝ}
    (hℓ : 0 < ℓ) (hne : chords ≠ [])
    (hch : ∀ p ∈ chords, 0 < p.1 ∧ 1 < p.2) :
    (polyhedronCfar chords < Z →
      ∃! R, channelNullRadius ℓ 0 < R ∧ polyhedronOutwardForce chords Z ℓ R = 0) ∧
    (∀ R_eq, channelNullRadius ℓ 0 < R_eq → polyhedronOutwardForce chords Z ℓ R_eq = 0 →
      (∀ R, channelNullRadius ℓ 0 < R → R < R_eq → 0 < polyhedronOutwardForce chords Z ℓ R) ∧
      (∀ R, R_eq < R → polyhedronOutwardForce chords Z ℓ R < 0)) ∧
    (Z ≤ polyhedronCfar chords → ∀ R, channelNullRadius ℓ 0 < R →
      0 < polyhedronOutwardForce chords Z ℓ R) := by
  have hdich := polyhedron_outer_well_dichotomy (Z := Z) hℓ hne hch
  -- Rewrite `polyhedronOutwardForce` using `chordModulationRatio`:
  let g : ℝ → ℝ := fun R =>
    (chords.map fun p => (p.1 / (2 * p.2)) * chordModulationRatio p.2 ℓ R).sum
  have hκ_pos : ∀ R > channelNullRadius ℓ 0, 0 < releaseFactor (channelBeta ℓ R) := fun R hR =>
    releaseFactor_pos_outer (channelBeta_pos_of_pos hℓ (lt_trans (channelNullRadius_pos hℓ 0) hR))
      (channelBeta_lt_pi_div_two hℓ hR)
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
      clear hdich hne hch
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
    -- Strictly decreasing on every element of the nonempty list `chords`.
    clear hdich hforce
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
    linarith [(mul_eq_zero.mp hz).resolve_left hfac.ne']
  refine ⟨?_, ?_, hdich.2⟩
  · intro hZ
    obtain ⟨R0, hR0_gt, hR0_z⟩ := hdich.1 hZ
    refine ⟨R0, ⟨hR0_gt, hR0_z⟩, ?_⟩
    intro R1 ⟨hR1_gt, hR1_z⟩
    have hgeq : g R1 = g R0 := by rw [hroot_g R1 hR1_gt hR1_z, hroot_g R0 hR0_gt hR0_z]
    rcases lt_trichotomy R1 R0 with hlt | heq | hgt
    · exact absurd hgeq (ne_of_gt (hg_anti hR1_gt hR0_gt hlt))
    · exact heq
    · exact absurd hgeq (ne_of_lt (hg_anti hR0_gt hR1_gt hgt))
  · intro R_eq hReq_gt hReq_z
    have hgReq := hroot_g R_eq hReq_gt hReq_z
    constructor
    · intro R hR_gt hR_lt
      rw [hforce R hR_gt]
      have hR_pos : 0 < R := lt_trans (channelNullRadius_pos hℓ 0) hR_gt
      exact mul_pos (div_pos (hκ_pos R hR_gt) (pow_pos hR_pos 2))
        (by linarith [hg_anti hR_gt hReq_gt hR_lt])
    · intro R hR_gt_eq
      have hR_gt : channelNullRadius ℓ 0 < R := lt_trans hReq_gt hR_gt_eq
      rw [hforce R hR_gt]
      have hR_pos : 0 < R := lt_trans (channelNullRadius_pos hℓ 0) hR_gt
      exact mul_neg_of_pos_of_neg (div_pos (hκ_pos R hR_gt) (pow_pos hR_pos 2))
        (by linarith [hg_anti hReq_gt hR_gt hR_gt_eq])

/-- Outer-well existence, uniqueness, and restoring force for both the axial and equatorial orbits
of the common-sphere five-electron trigonal bipyramid, together with the exact orbit-force
difference identity `F_ax(R, R) - F_eq(R, R) = (1/R²) [(1/4) κ(2R) + (√2/4) κ(√2 R) - (1/√3) κ(√3 R)]`.
Notice that as `R → ∞` (`κ → 1`) the bracket approaches `+0.0262 > 0`, whereas near `r₀^null` the
stronger suppression of `κ(√2 R)` relative to `κ(√3 R)` reverses its sign and drives oblate
relaxation (`R_a < R_e`). -/
theorem boron_tbp_common_sphere_outer_well {Z ℓ : ℝ} (hℓ : 0 < ℓ) :
    ((1 / 4 + 3 * √2 / 4 : ℝ) < Z →
      ∃! R, channelNullRadius ℓ 0 < R ∧
        polyhedronOutwardForce [(1, 2), (3, √2)] Z ℓ R = 0) ∧
    ((1 / √3 + 1 / √2 : ℝ) < Z →
      ∃! R, channelNullRadius ℓ 0 < R ∧
        polyhedronOutwardForce [(2, √3), (2, √2)] Z ℓ R = 0) ∧
    (∀ R, R ≠ 0 →
      polyhedronOutwardForce [(1, 2), (3, √2)] Z ℓ R -
          polyhedronOutwardForce [(2, √3), (2, √2)] Z ℓ R =
        ((1 / 4 : ℝ) * releaseFactor (channelBeta ℓ (2 * R)) +
          (√2 / 4 : ℝ) * releaseFactor (channelBeta ℓ (√2 * R)) -
          (1 / √3 : ℝ) * releaseFactor (channelBeta ℓ (√3 * R))) / R ^ 2) := by
  obtain ⟨hax_cfar, heq_cfar, hsq2, hsq3, _⟩ := trigonal_bipyramid_far_coefficients
  have hch_ax : ∀ p ∈ ([(1, 2), (3, √2)] : List (ℝ × ℝ)), 0 < p.1 ∧ 1 < p.2 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨by norm_num, hsq2⟩
  have hch_eq : ∀ p ∈ ([(2, √3), (2, √2)] : List (ℝ × ℝ)), 0 < p.1 ∧ 1 < p.2 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, hsq3⟩
    · exact ⟨by norm_num, hsq2⟩
  have h1 := (polyhedron_unique_outer_root (Z := Z) hℓ (List.cons_ne_nil _ _) hch_ax).1
  have h2 := (polyhedron_unique_outer_root (Z := Z) hℓ (List.cons_ne_nil _ _) hch_eq).1
  rw [hax_cfar] at h1
  rw [heq_cfar] at h2
  refine ⟨h1, h2, ?_⟩
  intro R hR
  unfold polyhedronOutwardForce
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hsq2_pos : (0 : ℝ) < √2 := by positivity
  have hsq3_pos : (0 : ℝ) < √3 := by positivity
  have hsq2_sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_mul : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [hR, hsq2_pos.ne', hsq3_pos.ne']
  set k2 := releaseFactor (channelBeta ℓ (2 * R))
  set ks2 := releaseFactor (channelBeta ℓ (√2 * R))
  set ks3 := releaseFactor (channelBeta ℓ (√3 * R))
  have hgoal :
      ((-(Z * releaseFactor (channelBeta ℓ R) * 2 ^ 2 * √2) +
            (k2 * √2 + 2 * 3 * ks2)) * √3 -
        2 ^ 2 * (-(Z * releaseFactor (channelBeta ℓ R) * √2 * √3) +
            (√2 * ks3 + ks2 * √3))) * 4 =
      2 ^ 2 * √2 * (√3 * (k2 + √2 * ks2) - ks3 * 4) := by
    calc
      ((-(Z * releaseFactor (channelBeta ℓ R) * 2 ^ 2 * √2) +
            (k2 * √2 + 2 * 3 * ks2)) * √3 -
        2 ^ 2 * (-(Z * releaseFactor (channelBeta ℓ R) * √2 * √3) +
            (√2 * ks3 + ks2 * √3))) * 4
        = 4 * √2 * √3 * k2 + 8 * √3 * ks2 - 16 * √2 * ks3 := by ring
      _ = 4 * √2 * √3 * k2 + 4 * (√2 * √2) * √3 * ks2 - 16 * √2 * ks3 := by rw [hsq2_mul]; ring
      _ = 2 ^ 2 * √2 * (√3 * (k2 + √2 * ks2) - ks3 * 4) := by ring
  simpa [k2, ks2, ks3, mul_comm] using hgoal

/-- Exact existence and uniqueness of the classical outer-well equilibria at `Z = 5` for the
`B⁺` regular tetrahedron (`N = 4`), `B²⁺` equilateral triangle (`N = 3`), and `B³⁺` diameter (`N = 2`). -/
theorem boron_classical_ion_equilibria_exist {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∃! R, channelNullRadius ℓ 0 < R ∧
      polyhedronOutwardForce [(3, √(8 / 3 : ℝ))] 5 ℓ R = 0) ∧
    (∃! R, channelNullRadius ℓ 0 < R ∧
      polyhedronOutwardForce [(2, √3)] 5 ℓ R = 0) ∧
    (∃! R, channelNullRadius ℓ 0 < R ∧
      polyhedronOutwardForce [(1, 2)] 5 ℓ R = 0) := by
  have htet := (beryllium_tetrahedron_outer_well (Z := 5) hℓ).1
    (by linarith [tetrahedron_far_coefficient.2.2.2])
  have hsq3 : (1 : ℝ) < √3 := trigonal_bipyramid_far_coefficients.2.2.2.1
  have htri_cfar : polyhedronCfar [(2, √3)] < 5 := by
    unfold polyhedronCfar
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have htri := (polyhedron_unique_outer_root (Z := 5) hℓ (List.cons_ne_nil _ _) (by
    intro p hp; simp only [List.mem_singleton] at hp; rw [hp]; exact ⟨by norm_num, hsq3⟩)).1 htri_cfar
  have hdiam_cfar : polyhedronCfar [(1, 2)] < 5 := by
    unfold polyhedronCfar
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    norm_num
  have hdiam := (polyhedron_unique_outer_root (Z := 5) hℓ (List.cons_ne_nil _ _) (by
    intro p hp; simp only [List.mem_singleton] at hp; rw [hp]; exact ⟨by norm_num, by norm_num⟩)).1 hdiam_cfar
  exact ⟨htet, htri, hdiam⟩

/-- Quadratic kinetic ratio at `Z = 5`, the asymptotic `ℓ_E ≫ ℓ_C`:
`ℏ² / (2 m_e ℓ_E²)` over `5 k e² / (4 ℓ_E)` equals `2 a₀ / (5 ℓ_E)`. -/
theorem boron_kinetic_to_groove_ratio {ℏ me ke2 lE a0 : ℝ}
    (hme : 0 < me) (hke : 0 < ke2) (hlE : 0 < lE)
    (ha0 : a0 = ℏ ^ 2 / (me * ke2)) :
    (ℏ ^ 2 / (2 * me * lE ^ 2)) / (5 * ke2 / (4 * lE)) = 2 * a0 / (5 * lE) :=
  (helium_kinetic_to_groove_ratio hme hke hlE (by norm_num : (0 : ℝ) < 5) ha0).1

theorem boron_kinetic_exclusion_brackets :
    54.8 < 2 / (5 * bAlpha) ∧ 2 / (5 * bAlpha) < 54.9 ∧
      7511 < 2 / (5 * bAlpha ^ 2) ∧ 2 / (5 * bAlpha ^ 2) < 7512 ∧
      (1.53e25 : ℝ) < 2 / (5 * 2.61e-26) := by
  norm_num

/-! ### 3. B V (`B⁴⁺`) reduced mass, Dirac fine structure, Lyman-α, and `¹¹B–¹⁰B` shift -/

/-- Exact algebraic structure of DST's `O((Zα)²)` Dirac shifts for `B V` (`Z = 5`):
1. `1s₁/₂` shift equals `-(625/4) α² Ry`.
2. `2s₁/₂` and `2p₁/₂` (`n = 2, κ = 1`) are strictly degenerate at `-(3125/64) α² Ry`.
3. `2p₃/₂ - 2p₁/₂` equals `(625/16) α² Ry` identically (`625 ×` hydrogen's `α² Ry / 16`). -/
theorem boron_ion_dirac_identities (α Ry : ℝ) :
    diracFineShift 5 α Ry 1 1 = -(625 / 4 : ℝ) * α ^ 2 * Ry ∧
      diracFineShift 5 α Ry 2 1 = -(3125 / 64 : ℝ) * α ^ 2 * Ry ∧
      diracFineShift 5 α Ry 2 2 = -(625 / 64 : ℝ) * α ^ 2 * Ry ∧
      diracFineShift 5 α Ry 2 2 - diracFineShift 5 α Ry 2 1 = (625 / 16 : ℝ) * α ^ 2 * Ry ∧
      diracFineShift 5 α Ry 2 2 - diracFineShift 5 α Ry 2 1 =
        625 * (diracFineShift 1 α Ry 2 2 - diracFineShift 1 α Ry 2 1) := by
  unfold diracFineShift
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- CODATA 2018 spectroscopic brackets for `¹¹B⁴⁺` and `¹⁰B⁴⁺`. -/
theorem boron_ion_dirac_and_isotope_brackets :
    let a_B4p : ℝ := (bA0 * 1e12 / 5) * (1 + bMe / bM11)
    let E1s_nr11 : ℝ := 25 * bRy11
    let E1s_nr10 : ℝ := 25 * bRy10
    let dE_dirac1s : ℝ := (625 / 4 : ℝ) * bAlpha ^ 2 * bRy11
    let E1s_dirac11 : ℝ := E1s_nr11 + dE_dirac1s
    let fs2p_eV : ℝ := (625 / 16 : ℝ) * bAlpha ^ 2 * bRy11
    let lyA_eV : ℝ := (75 / 4 : ℝ) * bRy11
    let iso_eV : ℝ := E1s_nr11 - E1s_nr10
    10.584 < a_B4p ∧ a_B4p < 10.585 ∧
      340.125 < E1s_nr11 ∧ E1s_nr11 < 340.126 ∧
      0.11320 < dE_dirac1s ∧ dE_dirac1s < 0.11321 ∧
      340.238 < E1s_dirac11 ∧ E1s_dirac11 < 340.239 ∧
      0.0125 < E1s_dirac11 - 340.2260225 ∧ E1s_dirac11 - 340.2260225 < 0.0126 ∧
      0.02830 < fs2p_eV ∧ fs2p_eV < 0.02831 ∧
      6842 < fs2p_eV * bE / bH / 1e9 ∧ fs2p_eV * bE / bH / 1e9 < 6844 ∧
      228.25 < fs2p_eV * bE / (bH * bC * 100) ∧ fs2p_eV * bE / (bH * bC * 100) < 228.27 ∧
      4.860 < bHcNm / lyA_eV ∧ bHcNm / lyA_eV < 4.861 ∧
      0.001687 < iso_eV ∧ iso_eV < 0.001688 ∧
      407.9 < iso_eV * bE / bH / 1e9 ∧ iso_eV * bE / bH / 1e9 < 408.1 := by
  dsimp only
  norm_num

/-! ### 4. Exact six-body center-of-mass separation and ten-pair mass polarization -/

/-- Exact six-body kinetic-energy decomposition on DST's flat Euclidean chart `ℝ³ × (ℝ³)⁵`.
Separating the center-of-mass momentum `P` of a nucleus of mass `M` and five electrons of mass `m`
decomposes the total kinetic energy identically into center-of-mass translation, reduced-mass
relative motion (`μ = m M / (m + M)`), and the ten-pair specific mass-polarization operator
`(1/M) ∑_{1≤i<j≤5} p_i · p_j`. -/
theorem boron_six_body_cm_kinetic {M m : ℝ} (hM : 0 < M) (hm : 0 < m)
    (P p₁ p₂ p₃ p₄ p₅ : Fin 3 → ℝ) :
    let pR : Fin 3 → ℝ := fun i => (M / (M + 5 * m)) * P i - p₁ i - p₂ i - p₃ i - p₄ i - p₅ i
    let px₁ : Fin 3 → ℝ := fun i => (m / (M + 5 * m)) * P i + p₁ i
    let px₂ : Fin 3 → ℝ := fun i => (m / (M + 5 * m)) * P i + p₂ i
    let px₃ : Fin 3 → ℝ := fun i => (m / (M + 5 * m)) * P i + p₃ i
    let px₄ : Fin 3 → ℝ := fun i => (m / (M + 5 * m)) * P i + p₄ i
    let px₅ : Fin 3 → ℝ := fun i => (m / (M + 5 * m)) * P i + p₅ i
    let μ : ℝ := m * M / (m + M)
    (∑ i : Fin 3, pR i ^ 2) / (2 * M) +
        (∑ i : Fin 3, px₁ i ^ 2) / (2 * m) +
        (∑ i : Fin 3, px₂ i ^ 2) / (2 * m) +
        (∑ i : Fin 3, px₃ i ^ 2) / (2 * m) +
        (∑ i : Fin 3, px₄ i ^ 2) / (2 * m) +
        (∑ i : Fin 3, px₅ i ^ 2) / (2 * m) =
      (∑ i : Fin 3, P i ^ 2) / (2 * (M + 5 * m)) +
        ((∑ i : Fin 3, p₁ i ^ 2) + (∑ i : Fin 3, p₂ i ^ 2) + (∑ i : Fin 3, p₃ i ^ 2) +
          (∑ i : Fin 3, p₄ i ^ 2) + (∑ i : Fin 3, p₅ i ^ 2)) / (2 * μ) +
        ((∑ i : Fin 3, p₁ i * p₂ i) + (∑ i : Fin 3, p₁ i * p₃ i) + (∑ i : Fin 3, p₁ i * p₄ i) +
          (∑ i : Fin 3, p₁ i * p₅ i) + (∑ i : Fin 3, p₂ i * p₃ i) + (∑ i : Fin 3, p₂ i * p₄ i) +
          (∑ i : Fin 3, p₂ i * p₅ i) + (∑ i : Fin 3, p₃ i * p₄ i) + (∑ i : Fin 3, p₃ i * p₅ i) +
          (∑ i : Fin 3, p₄ i * p₅ i)) / M := by
  dsimp only
  simp only [Fin.sum_univ_three]
  have hMm : m + M ≠ 0 := by positivity
  have hM5m : M + 5 * m ≠ 0 := by positivity
  field_simp [hM.ne', hm.ne', hMm, hM5m]
  ring

/-! ### 5. Dirac Landé `g`-factors of `2p ²P_{1/2,3/2}` and closed `1s² 2s²` core spin -/

/-- Exact Dirac Landé `g`-factor formula `g_J = 1 + (J(J+1) + S(S+1) - L(L+1)) / (2 J(J+1))`
for neutral boron's ground `2p ²P°` doublet (`L = 1`, `S = 1/2`):
`g(²P_{1/2}) = 2/3` (`μ_eff² = 1/3 μ_B²`), `g(²P_{3/2}) = 4/3` (`μ_eff² = 20/3 μ_B²`),
and high-temperature uncoupled limit `L(L+1) + 4 S(S+1) = 5`. -/
def landeG (L S J : ℚ) : ℚ :=
  1 + (J * (J + 1) + S * (S + 1) - L * (L + 1)) / (2 * J * (J + 1))

theorem boron_lande_g_factors :
    landeG 1 (1 / 2) (1 / 2) = 2 / 3 ∧
      landeG 1 (1 / 2) (3 / 2) = 4 / 3 ∧
      (landeG 1 (1 / 2) (1 / 2)) ^ 2 * ((1 / 2 : ℚ) * (3 / 2)) = 1 / 3 ∧
      (landeG 1 (1 / 2) (3 / 2)) ^ 2 * ((3 / 2 : ℚ) * (5 / 2)) = 20 / 3 ∧
      (1 : ℚ) * (1 + 1) + 4 * ((1 / 2 : ℚ) * (3 / 2)) = 5 := by
  unfold landeG
  norm_num

/-- On the doubly closed `1s² 2s²` core of neutral boron (`B⁺` core), the total four-electron spin
operator vanishes identically along every spatial axis `(a₁, a₂, a₃)`, leaving the single `2p`
dual-spinor ray as the sole spin carrier of neutral `B`. -/
theorem boron_closed_core_total_spin_zero (a₁ a₂ a₃ : ℝ) :
    let S := pauliDot a₁ a₂ a₃
    ∀ i j k l : Fin 2,
      (∑ p : Fin 2, S i p * singlet p j) * singlet k l +
        (∑ q : Fin 2, singlet i q * S j q) * singlet k l +
        singlet i j * (∑ r : Fin 2, S k r * singlet r l) +
        singlet i j * (∑ s : Fin 2, singlet k s * S l s) = 0 :=
  beryllium_doubly_closed_singlet_total_spin a₁ a₂ a₃

end DoubleSpacetimeTheory
