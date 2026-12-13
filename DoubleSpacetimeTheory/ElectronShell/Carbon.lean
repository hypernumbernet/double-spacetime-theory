import DoubleSpacetimeTheory.ElectronShell.Boron

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# The carbon atom in DST: canonical CODATA constants, C VI scale bounds,
# classical regular octahedron exclusion, seven-body recoil, and `2p² ³P` Landé algebra

This module provides the shared CODATA 2018 / carbon isotope constants and foundational theorems
of `papers/atoms/dst-006carbon.tex` inside double spacetime theory (DST):

1. **Canonical CODATA 2018 & carbon (`¹²C`, `¹³C`) constants (`cMe`, `cM12`, `cM13`, `cHa12`,
   `cHa13`, `cRy12`, `cRy13`, ...).**
2. **C VI (`Z = 6`) spectroscopic scale bounds.**
   - Because the leading short-range signed shift scales as `Z³ = 216`, the `1s`, `2s`, and `2p`
     shifts carry exact coefficients `864`, `108`, and `36` standing in the exact ratios
     `24 : 3 : 1` (`216×` hydrogen, `27×` `He⁺`, `8×` `Li²⁺`, `27/8×` `Be³⁺`, `216/125×` `B⁴⁺`)
     and cannot be canceled by any common rescaling.
   - At `ℓ_E = ℓ_C` (`λ = α`), `δE_{1s} ∈ (171.55, 171.57) eV` and `δE_{2s} - δE_{2p} ∈ (14.29, 14.30) eV`
     (`> 4430 ×` the `≈ 780.1 GHz ≈ 3.226 meV` `C⁵⁺` Lamb shift).
   - At `ℓ_E = r_cl` (`λ = α²`), `δE_{1s} ∈ (1.251, 1.253) eV` and
     `δE_{2s} - δE_{2p} ∈ (104.32, 104.34) meV` (`> 32 ×` the `C⁵⁺` Lamb shift and `> 1.77 ×` the
     entire `C⁵⁺` `2p` fine-structure splitting).
   - At DST's charge spacetime length `ℓ_Q` (`λ_Q < 2.61 × 10⁻²⁶`), `δE_{1s} < 6.14 × 10⁻²² eV`
     and `δE_{2s} - δE_{2p} < 5.12 × 10⁻²³ eV`.
3. **Classical (`ℏ → 0`) six-electron regular octahedron (`O_h`) & kinetic-to-groove exclusion.**
   - Exact far-field repulsion coefficient `C_far^oct = √2 + 1/4 ∈ (1.6642, 1.6643) < 6`.
   - Outer-well existence, **uniqueness**, and restoring radial force for the `C` regular
     octahedron (`N = 6`) and all `Z = 6` sub-polyhedra (`C⁺` TBP, `C²⁺` tetrahedron,
     `C³⁺` triangle, `C⁴⁺` diameter).
   - Quadratic asymptotic `ℏ² / (2 m_e ℓ_E²)` gives `a₀ / (3 ℓ_E) = 1 / (3 λ)` (`ℓ_E ≫ ℓ_C`).
     The relativistic groove ratio is `2 / (3 α)` (`GrooveExclusion`).
4. **C VI (`C⁵⁺`) reduced mass, Clifford–Dirac fine structure, Lyman-α, and `¹³C⁵⁺–¹²C⁵⁺` shift.**
5. **Exact seven-body center-of-mass separation and fifteen-pair mass-polarization operator.**
6. **Dirac Landé `g`-factors for neutral `C` (`g(³P₁) = g(³P₂) = 3/2`) and `C⁺` (`2/3, 4/3`).**
-/

open Real Filter Topology Matrix

namespace DoubleSpacetimeTheory

/-! ### 0. Canonical CODATA 2018 & carbon isotope constants -/

noncomputable abbrev cMe : ℝ := bMe
noncomputable abbrev cMp : ℝ := bMp
/-- Bare nuclear mass of `¹²C` in kg (`12 u - 6 m_e + 1030.1084 eV/c²`). -/
noncomputable abbrev cM12 : ℝ := 1.9921005005e-26
/-- Bare nuclear mass of `¹³C` in kg (`13.00335483507 u - 6 m_e + 1030.1084 eV/c²`). -/
noncomputable abbrev cM13 : ℝ := 2.1587114907e-26
noncomputable abbrev cHbar : ℝ := bHbar
noncomputable abbrev cH : ℝ := bH
noncomputable abbrev cC : ℝ := bC
noncomputable abbrev cAlpha : ℝ := bAlpha
noncomputable abbrev cE : ℝ := bE
noncomputable abbrev cKB : ℝ := bKB
noncomputable abbrev cNA : ℝ := bNA
noncomputable abbrev cMu0 : ℝ := bMu0
noncomputable abbrev cUAmu : ℝ := bUAmu

noncomputable abbrev cA0 : ℝ := bA0
noncomputable abbrev cHaJ : ℝ := bHaJ
noncomputable abbrev cHaInf : ℝ := bHaInf
noncomputable abbrev cHa12 : ℝ := cHaInf / (1 + cMe / cM12)
noncomputable abbrev cHa13 : ℝ := cHaInf / (1 + cMe / cM13)
noncomputable abbrev cRyInf : ℝ := bRyInf
noncomputable abbrev cRy12 : ℝ := cRyInf / (1 + cMe / cM12)
noncomputable abbrev cRy13 : ℝ := cRyInf / (1 + cMe / cM13)
noncomputable abbrev cHcNm : ℝ := bHcNm
noncomputable abbrev cCmToEv : ℝ := bCmToEv
noncomputable abbrev cRadRatePref : ℝ := bRadRatePref
noncomputable abbrev cMuB : ℝ := bMuB
noncomputable abbrev cMuN : ℝ := bMuN

lemma cHa12_bounds : (27.2101 : ℝ) < cHa12 ∧ cHa12 < 27.2102 := by norm_num
lemma cHa13_bounds : (27.2102 : ℝ) < cHa13 ∧ cHa13 < 27.2103 := by norm_num
lemma cRy12_bounds : (13.6050 : ℝ) < cRy12 ∧ cRy12 < 13.6051 := by norm_num
lemma cMassRatio_bounds :
    (21868 : ℝ) < cM12 / cMe ∧ cM12 / cMe < 21869 ∧
      (23697 : ℝ) < cM13 / cMe ∧ cM13 / cMe < 23698 := by
  norm_num

/-- Wavelength bracket `lam_lo < cHcNm / (dE * cHa12) < lam_hi` from `0 < dE_lo < dE < dE_hi`. -/
lemma cWavelength_bounds {dE dE_lo dE_hi lam_lo lam_hi : ℝ}
    (hpos : 0 < dE_lo) (hlo : dE_lo < dE) (hhi : dE < dE_hi)
    (hlam_lo : 0 ≤ lam_lo)
    (h1 : lam_lo * (dE_hi * 27.2102) < 1239.84)
    (h2 : 1239.85 < lam_hi * (dE_lo * 27.2101)) :
    lam_lo < cHcNm / (dE * cHa12) ∧ cHcNm / (dE * cHa12) < lam_hi := by
  obtain ⟨hHa_lo, hHa_hi⟩ := cHa12_bounds
  obtain ⟨hhc_lo, hhc_hi⟩ := liHcNm_bounds
  have hdE_pos : 0 < dE := lt_trans hpos hlo
  have hHa_pos : 0 < cHa12 := lt_trans (by norm_num) hHa_lo
  have hden : 0 < dE * cHa12 := mul_pos hdE_pos hHa_pos
  have hprod_hi : dE * cHa12 < dE_hi * 27.2102 := by nlinarith only [hhi, hHa_hi, hdE_pos, hHa_pos]
  have hprod_lo : dE_lo * 27.2101 < dE * cHa12 := by nlinarith only [hpos, hlo, hHa_lo]
  have hlam_hi_pos : 0 < lam_hi := by nlinarith only [hpos, h2]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hprod_hi.le hlam_lo) (lt_trans h1 hhc_lo)
  · rw [div_lt_iff₀ hden]
    exact lt_trans hhc_hi (lt_trans h2 (mul_lt_mul_of_pos_left hprod_lo hlam_hi_pos))

/-! ### 1. C VI (`Z = 6`) spectroscopic scale bounds -/

/-- At nuclear charge `Z = 6`, `4 · (1/2) · Z³ = 432`, so the first-order `1s`, `2s`, and `2p`
shifts of `α³ m_e c²` carry exact coefficients `864`, `108`, and `36` standing in the exact
ratios `24 : 3 : 1` (`216×` hydrogen, `27×` `He⁺`, `8×` `Li²⁺`, `27/8×` `Be³⁺`, `216/125×` `B⁴⁺`). -/
theorem carbon_ion_shift_coefficients :
    ((4 : ℚ) * (1 / 2) * 6 ^ 3 = 432) ∧
      ((432 : ℚ) / (1 / 2) = 864) ∧
      ((432 : ℚ) / 4 = 108) ∧
      ((432 : ℚ) / 12 = 36) ∧
      ((864 : ℚ) / 108 = 8) ∧
      ((864 : ℚ) / 36 = 24) ∧
      ((108 : ℚ) / 36 = 3) ∧
      ((6 : ℚ) ^ 3 / 2 ^ 3 = 27) ∧
      ((6 : ℚ) ^ 3 / 3 ^ 3 = 8) ∧
      ((6 : ℚ) ^ 3 / 4 ^ 3 = 27 / 8) ∧
      ((6 : ℚ) ^ 3 / 5 ^ 3 = 216 / 125) := by
  norm_num

/-- No common rescaling `1 + ε` of the Rydberg energy can simultaneously absorb the
`(n, ℓ)`-dependent first-order signed shift of `C⁵⁺` across `(1s, 2s, 2p)`. -/
theorem carbon_ion_no_common_rescaling {lam ε : ℝ} (hlam : lam ≠ 0) :
    ¬ (-(36 : ℝ) * (1 + ε) = -36 + 1728 * lam ∧
       -(9 : ℝ) * (1 + ε) = -9 + 216 * lam ∧
       -(9 : ℝ) * (1 + ε) = -9 + 72 * lam) := by
  rintro ⟨_, h2s, h2p⟩
  exact hlam (by linarith)

/-- Quantitative `C⁵⁺` spectroscopic exclusion of `ℓ_C` (`> 4430×` Lamb shift) and `r_cl`
(`> 32×` Lamb shift and `> 1.77×` total `2p` fine structure), together with the negligible
signed shift at DST's parameter-free charge spacetime length `ℓ_Q`. -/
theorem carbon_ion_scale_exclusion_brackets :
    let dE1s_lC : ℝ := 8 * 216 * cRy12 * cAlpha
    let dE2s2p_lC : ℝ := (2 / 3 : ℝ) * 216 * cRy12 * cAlpha
    let dE1s_rcl : ℝ := 8 * 216 * cRy12 * cAlpha ^ 2
    let dE2s2p_rcl : ℝ := (2 / 3 : ℝ) * 216 * cRy12 * cAlpha ^ 2
    let lamb_C5_eV : ℝ := 3.226e-3
    let fs2p_C5_eV : ℝ := 81 * cAlpha ^ 2 * cRy12
    let dE1s_lQ_ub : ℝ := 8 * 216 * cRy12 * (2.61e-26 : ℝ)
    let dE2s2p_lQ_ub : ℝ := (2 / 3 : ℝ) * 216 * cRy12 * (2.61e-26 : ℝ)
    171.55 < dE1s_lC ∧ dE1s_lC < 171.57 ∧
      14.29 < dE2s2p_lC ∧ dE2s2p_lC < 14.30 ∧
      4430 * lamb_C5_eV < dE2s2p_lC ∧
      1.251 < dE1s_rcl ∧ dE1s_rcl < 1.253 ∧
      0.1043 < dE2s2p_rcl ∧ dE2s2p_rcl < 0.1044 ∧
      32 * lamb_C5_eV < dE2s2p_rcl ∧
      1.77 * fs2p_C5_eV < dE2s2p_rcl ∧
      dE1s_lQ_ub < 6.14e-22 ∧
      dE2s2p_lQ_ub < 5.12e-23 := by
  norm_num

/-! ### 2. Classical (`ℏ → 0`) regular octahedron (`O_h`) & `Z = 6` kinetic exclusion -/

/-- Exact far-field repulsion coefficient of the classical six-electron regular octahedron (`O_h`):
4 nearest neighbors at chord ratio `c₁ = √2 > 1` and 1 antipodal neighbor at `c₂ = 2 > 1`, giving
`C_far^oct = √2 + 1/4 ∈ (1.6642, 1.6643) < 6`. -/
theorem octahedron_far_coefficient :
    polyhedronCfar [(4, √2), (1, 2)] = √2 + 1 / 4 ∧
      (1 : ℝ) < √2 ∧
      (1.6642 : ℝ) < √2 + 1 / 4 ∧ √2 + 1 / 4 < 1.6643 ∧
      √2 + 1 / 4 < (6 : ℝ) := by
  have hplat := platonic_geometric_coefficients.2.2.1
  have h2lo : (1.4142 : ℝ) < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h2hi : √2 < (1.4143 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  refine ⟨hplat.2, hplat.1, by linarith, by linarith, by linarith⟩

private lemma cPolyhedron_unique_outer_root {chords : List (ℝ × ℝ)} {Z ℓ : ℝ}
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

/-- Outer-well existence and **uniqueness** (plus restoring sign) of the classical six-electron
regular octahedron (`O_h`) about a charge `+Z e` nucleus in DST's signed electromagnetic channel
whenever `Z > √2 + 1/4`, and in particular for neutral carbon (`Z = 6`). -/
theorem carbon_octahedron_outer_well {Z ℓ : ℝ} (hℓ : 0 < ℓ) :
    let chords : List (ℝ × ℝ) := [(4, √2), (1, 2)]
    let r0 := channelNullRadius ℓ 0
    (√2 + 1 / 4 < Z →
      ∃! R, r0 < R ∧ polyhedronOutwardForce chords Z ℓ R = 0) ∧
    (Z ≤ √2 + 1 / 4 →
      ∀ R, r0 < R → 0 < polyhedronOutwardForce chords Z ℓ R) := by
  dsimp only
  have hne : ([(4, √2), (1, 2)] : List (ℝ × ℝ)) ≠ [] := by simp
  have hch : ∀ p ∈ ([(4, √2), (1, 2)] : List (ℝ × ℝ)), 0 < p.1 ∧ 1 < p.2 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, octahedron_far_coefficient.2.1⟩
    · exact ⟨by norm_num, by norm_num⟩
  have hcfar : polyhedronCfar [(4, √2), (1, 2)] = √2 + 1 / 4 := octahedron_far_coefficient.1
  have huniq := cPolyhedron_unique_outer_root (chords := [(4, √2), (1, 2)]) (Z := Z) hℓ hne hch
  have hdich := (polyhedron_outer_well_dichotomy (chords := [(4, √2), (1, 2)]) (Z := Z) hℓ hne hch).2
  rw [hcfar] at huniq hdich
  exact ⟨huniq, hdich⟩

/-- Existence and **uniqueness** of classical outer-well equilibria at `Z = 6` across the full
polyhedral hierarchy: `C` regular octahedron (`N = 6`), `C⁺` TBP common-sphere orbits (`N = 5`),
`C²⁺` regular tetrahedron (`N = 4`), `C³⁺` equilateral triangle (`N = 3`), and `C⁴⁺` diameter
(`N = 2`). -/
theorem carbon_classical_ion_equilibria_exist {ℓ : ℝ} (hℓ : 0 < ℓ) :
    let r0 := channelNullRadius ℓ 0
    (∃! R, r0 < R ∧ polyhedronOutwardForce [(4, √2), (1, 2)] 6 ℓ R = 0) ∧
    (∃! R, r0 < R ∧ polyhedronOutwardForce [(1, 2), (3, √2)] 6 ℓ R = 0) ∧
    (∃! R, r0 < R ∧ polyhedronOutwardForce [(2, √3), (2, √2)] 6 ℓ R = 0) ∧
    (∃! R, r0 < R ∧ polyhedronOutwardForce [(3, √(8 / 3 : ℝ))] 6 ℓ R = 0) ∧
    (∃! R, r0 < R ∧ polyhedronOutwardForce [(2, √3)] 6 ℓ R = 0) ∧
    (∃! R, r0 < R ∧ polyhedronOutwardForce [(1, 2)] 6 ℓ R = 0) := by
  dsimp only
  have hoct := (carbon_octahedron_outer_well (Z := 6) hℓ).1 octahedron_far_coefficient.2.2.2.2
  have htbp_all := boron_tbp_common_sphere_outer_well (Z := 6) hℓ
  have hax_lt : (1 / 4 + 3 * √2 / 4 : ℝ) < 6 := by
    have h2 : √2 < (1.4143 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
    linarith
  have heq_lt : (1 / √3 + 1 / √2 : ℝ) < 6 := by
    have h1 : (1 : ℝ) < √2 := octahedron_far_coefficient.2.1
    have h2 : (1 : ℝ) < √3 := trigonal_bipyramid_far_coefficients.2.2.2.1
    have hd2 : (1 : ℝ) / √2 < 1 := (div_lt_one (by positivity)).mpr h1
    have hd3 : (1 : ℝ) / √3 < 1 := (div_lt_one (by positivity)).mpr h2
    linarith
  have htbp_ax := htbp_all.1 hax_lt
  have htbp_eq := htbp_all.2.1 heq_lt
  have htet := (beryllium_tetrahedron_outer_well (Z := 6) hℓ).1
    (by linarith [tetrahedron_far_coefficient.2.2.2])
  have hsq3 : (1 : ℝ) < √3 := trigonal_bipyramid_far_coefficients.2.2.2.1
  have htri_cfar : polyhedronCfar [(2, √3)] < 6 := by
    unfold polyhedronCfar
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have htri := cPolyhedron_unique_outer_root (Z := 6) hℓ (List.cons_ne_nil _ _) (by
    intro p hp; simp only [List.mem_singleton] at hp; rw [hp]; exact ⟨by norm_num, hsq3⟩) htri_cfar
  have hdiam_cfar : polyhedronCfar [(1, 2)] < 6 := by
    unfold polyhedronCfar
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    norm_num
  have hdiam := cPolyhedron_unique_outer_root (Z := 6) hℓ (List.cons_ne_nil _ _) (by
    intro p hp; simp only [List.mem_singleton] at hp; rw [hp]; exact ⟨by norm_num, by norm_num⟩) hdiam_cfar
  exact ⟨hoct, htbp_ax, htbp_eq, htet, htri, hdiam⟩

/-- Quadratic kinetic ratio at `Z = 6`, the asymptotic `ℓ_E ≫ ℓ_C`:
`ℏ² / (2 m_e ℓ_E²)` over `6 k e² / (4 ℓ_E)` equals `a₀ / (3 ℓ_E)`. -/
theorem carbon_kinetic_to_groove_ratio {ℏ me ke2 lE a0 : ℝ}
    (hme : 0 < me) (hke2 : 0 < ke2) (hlE : 0 < lE) (ha0 : a0 = ℏ ^ 2 / (me * ke2)) :
    (ℏ ^ 2 / (2 * me * lE ^ 2)) / (6 * ke2 / (4 * lE)) = a0 / (3 * lE) := by
  rw [ha0]; field_simp [hme.ne', hke2.ne', hlE.ne']; ring

/-- Brackets for the quadratic estimate at `Z = 6` on `ℓ_C`, `r_cl`, and `ℓ_Q`.
The relativistic groove ratio is not this `1 / ℓ_E` family. -/
theorem carbon_kinetic_exclusion_brackets :
    let ratio_lC : ℝ := 1 / (3 * cAlpha)
    let ratio_rcl : ℝ := 1 / (3 * cAlpha ^ 2)
    let ratio_lQ_lb : ℝ := 1 / (3 * 2.61e-26)
    45.6 < ratio_lC ∧ ratio_lC < 45.7 ∧
      6259 < ratio_rcl ∧ ratio_rcl < 6261 ∧
      1.27e25 < ratio_lQ_lb := by
  norm_num

/-! ### 3. C VI (`C⁵⁺`) reduced mass, Dirac fine structure, Lyman-α, and isotope shift -/

/-- Exact Dirac `O((Zα)²)` identities at `Z = 6`:
- `1s_{1/2}` shift: `-324 α² Ry`
- exact `2s_{1/2} = 2p_{1/2}` degeneracy: `-(405/4) α² Ry`
- `2p_{3/2} - 2p_{1/2}` fine-structure splitting: `81 α² Ry` (`1296×` hydrogen). -/
theorem carbon_ion_dirac_identities (α Ry : ℝ) :
    (-(6 * α) ^ 2 / 1 ^ 2 * (1 / 1 - 3 / 4) * (36 * Ry / 1 ^ 2) = -324 * α ^ 2 * Ry) ∧
    (-(6 * α) ^ 2 / 2 ^ 2 * (2 / 1 - 3 / 4) * (36 * Ry / 2 ^ 2) = -(405 / 4) * α ^ 2 * Ry) ∧
    (-(6 * α) ^ 2 / 2 ^ 2 * (2 / 2 - 3 / 4) * (36 * Ry / 2 ^ 2) = -(81 / 4) * α ^ 2 * Ry) ∧
    (-(81 / 4) * α ^ 2 * Ry - (-(405 / 4) * α ^ 2 * Ry) = 81 * α ^ 2 * Ry) ∧
    ((6 : ℝ) ^ 4 = 1296) := by
  refine ⟨by ring, by ring, by ring, by ring, by norm_num⟩

/-- Quantitative `C⁵⁺` spectroscopic brackets: ground Bohr radius (`8.820 pm`), nonrelativistic
and Dirac `1s_{1/2}` energies (`-489.783 / -490.017 eV`, `24.1 meV` QED `1s` Lamb shift excess),
`2p` fine structure (`58.684 meV`, `14.190 THz`, `473.32 cm⁻¹`), Lyman-α (`3.375 nm`), and
`¹³C⁵⁺ – ¹²C⁵⁺` `1s` normal mass isotope shift (`1.729 meV`, `418.0 GHz`). -/
theorem carbon_ion_dirac_and_isotope_brackets :
    let a_C5p_pm : ℝ := (cA0 * 1e12 / 6) * (1 + cMe / cM12)
    let E1s_nr : ℝ := -36 * cRy12
    let dE_dirac1s : ℝ := -324 * cAlpha ^ 2 * cRy12
    let E1s_dirac : ℝ := E1s_nr + dE_dirac1s
    let dE_dirac2s : ℝ := -(405 / 4 : ℝ) * cAlpha ^ 2 * cRy12
    let fs2p_eV : ℝ := 81 * cAlpha ^ 2 * cRy12
    let lyA_eV : ℝ := 27 * cRy12
    let iso_eV : ℝ := 36 * (cRy13 - cRy12)
    8.819 < a_C5p_pm ∧ a_C5p_pm < 8.821 ∧
      -489.784 < E1s_nr ∧ E1s_nr < -489.781 ∧
      -0.2348 < dE_dirac1s ∧ dE_dirac1s < -0.2347 ∧
      -490.018 < E1s_dirac ∧ E1s_dirac < -490.016 ∧
      0.0240 < (-E1s_dirac) - 489.99318 ∧ (-E1s_dirac) - 489.99318 < 0.0242 ∧
      -0.0734 < dE_dirac2s ∧ dE_dirac2s < -0.0733 ∧
      0.05868 < fs2p_eV ∧ fs2p_eV < 0.05869 ∧
      14.18 < fs2p_eV * cE / cH / 1e12 ∧ fs2p_eV * cE / cH / 1e12 < 14.20 ∧
      473.30 < fs2p_eV * cE / (cH * cC * 100) ∧ fs2p_eV * cE / (cH * cC * 100) < 473.33 ∧
      3.374 < cHcNm / lyA_eV ∧ cHcNm / lyA_eV < 3.376 ∧
      1.727e-3 < iso_eV ∧ iso_eV < 1.730e-3 ∧
      417.7 < iso_eV * cE / cH / 1e9 ∧ iso_eV * cE / cH / 1e9 < 418.2 := by
  norm_num

/-! ### 4. Exact seven-body center-of-mass separation and fifteen-pair mass polarization -/

private lemma carbon_seven_body_cm_1d {M m : ℝ} (hM : 0 < M) (hm : 0 < m)
    (P p₁ p₂ p₃ p₄ p₅ p₆ : ℝ) :
    let Mtot := M + 6 * m
    let μ := m * M / (m + M)
    let pR := (M / Mtot) * P - (p₁ + p₂ + p₃ + p₄ + p₅ + p₆)
    let px₁ := (m / Mtot) * P + p₁
    let px₂ := (m / Mtot) * P + p₂
    let px₃ := (m / Mtot) * P + p₃
    let px₄ := (m / Mtot) * P + p₄
    let px₅ := (m / Mtot) * P + p₅
    let px₆ := (m / Mtot) * P + p₆
    pR ^ 2 / (2 * M) +
      (px₁ ^ 2 + px₂ ^ 2 + px₃ ^ 2 + px₄ ^ 2 + px₅ ^ 2 + px₆ ^ 2) / (2 * m) =
    P ^ 2 / (2 * Mtot) +
      (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2 + p₆ ^ 2) / (2 * μ) +
      (p₁ * p₂ + p₁ * p₃ + p₁ * p₄ + p₁ * p₅ + p₁ * p₆ +
       p₂ * p₃ + p₂ * p₄ + p₂ * p₅ + p₂ * p₆ +
       p₃ * p₄ + p₃ * p₅ + p₃ * p₆ +
       p₄ * p₅ + p₄ * p₆ + p₅ * p₆) / M := by
  dsimp only
  have hMtot : M + 6 * m ≠ 0 := by positivity
  have hmM : m + M ≠ 0 := by positivity
  field_simp [hM.ne', hm.ne', hMtot, hmM]
  ring

/-- Exact seven-body center-of-mass kinetic-energy identity for neutral carbon (nucleus of mass `M`
plus six electrons of mass `m`):
`p_R² / (2M) + ∑_{i=1}^6 p_{x_i}² / (2m) = P² / (2(M + 6m)) + (1/(2μ)) ∑ p_i² + (1/M) ∑_{i<j} p_i · p_j`
with `C(6, 2) = 15` electron-pair mass-polarization cross terms. -/
theorem carbon_seven_body_cm_kinetic {M m : ℝ} (hM : 0 < M) (hm : 0 < m)
    (P p₁ p₂ p₃ p₄ p₅ p₆ : Fin 3 → ℝ) :
    let Mtot := M + 6 * m
    let μ := m * M / (m + M)
    let pR : Fin 3 → ℝ := fun k => (M / Mtot) * P k -
      (p₁ k + p₂ k + p₃ k + p₄ k + p₅ k + p₆ k)
    let px₁ : Fin 3 → ℝ := fun k => (m / Mtot) * P k + p₁ k
    let px₂ : Fin 3 → ℝ := fun k => (m / Mtot) * P k + p₂ k
    let px₃ : Fin 3 → ℝ := fun k => (m / Mtot) * P k + p₃ k
    let px₄ : Fin 3 → ℝ := fun k => (m / Mtot) * P k + p₄ k
    let px₅ : Fin 3 → ℝ := fun k => (m / Mtot) * P k + p₅ k
    let px₆ : Fin 3 → ℝ := fun k => (m / Mtot) * P k + p₆ k
    (∑ k : Fin 3, pR k ^ 2) / (2 * M) +
      ((∑ k : Fin 3, px₁ k ^ 2) + (∑ k : Fin 3, px₂ k ^ 2) + (∑ k : Fin 3, px₃ k ^ 2) +
       (∑ k : Fin 3, px₄ k ^ 2) + (∑ k : Fin 3, px₅ k ^ 2) + (∑ k : Fin 3, px₆ k ^ 2)) / (2 * m) =
    (∑ k : Fin 3, P k ^ 2) / (2 * Mtot) +
      ((∑ k : Fin 3, p₁ k ^ 2) + (∑ k : Fin 3, p₂ k ^ 2) + (∑ k : Fin 3, p₃ k ^ 2) +
       (∑ k : Fin 3, p₄ k ^ 2) + (∑ k : Fin 3, p₅ k ^ 2) + (∑ k : Fin 3, p₆ k ^ 2)) / (2 * μ) +
      ((∑ k : Fin 3, p₁ k * p₂ k) + (∑ k : Fin 3, p₁ k * p₃ k) + (∑ k : Fin 3, p₁ k * p₄ k) +
       (∑ k : Fin 3, p₁ k * p₅ k) + (∑ k : Fin 3, p₁ k * p₆ k) +
       (∑ k : Fin 3, p₂ k * p₃ k) + (∑ k : Fin 3, p₂ k * p₄ k) + (∑ k : Fin 3, p₂ k * p₅ k) +
       (∑ k : Fin 3, p₂ k * p₆ k) + (∑ k : Fin 3, p₃ k * p₄ k) + (∑ k : Fin 3, p₃ k * p₅ k) +
       (∑ k : Fin 3, p₃ k * p₆ k) + (∑ k : Fin 3, p₄ k * p₅ k) + (∑ k : Fin 3, p₄ k * p₆ k) +
       (∑ k : Fin 3, p₅ k * p₆ k)) / M := by
  dsimp only
  simp only [Fin.sum_univ_three]
  have h0 := carbon_seven_body_cm_1d hM hm (P 0) (p₁ 0) (p₂ 0) (p₃ 0) (p₄ 0) (p₅ 0) (p₆ 0)
  have h1 := carbon_seven_body_cm_1d hM hm (P 1) (p₁ 1) (p₂ 1) (p₃ 1) (p₄ 1) (p₅ 1) (p₆ 1)
  have h2 := carbon_seven_body_cm_1d hM hm (P 2) (p₁ 2) (p₂ 2) (p₃ 2) (p₄ 2) (p₅ 2) (p₆ 2)
  dsimp only at h0 h1 h2
  linear_combination h0 + h1 + h2

/-! ### 5. Dirac Landé `g`-factors of neutral `C (³P_{1,2})` and `C⁺ (²P°_{1/2,3/2})` -/

/-- Exact Dirac Landé `g`-factors for neutral carbon `2p² ³P` (`g(³P₁) = g(³P₂) = 3/2`),
boron-like `C⁺` (`g(²P_{1/2}) = 2/3, g(²P_{3/2}) = 4/3`), and half-filled `C⁻ ⁴S°_{3/2}` (`g = 2`). -/
theorem carbon_lande_g_factors :
    landeG 1 1 1 = 3 / 2 ∧
      landeG 1 1 2 = 3 / 2 ∧
      landeG 1 (1 / 2) (1 / 2) = 2 / 3 ∧
      landeG 1 (1 / 2) (3 / 2) = 4 / 3 ∧
      landeG 0 (3 / 2) (3 / 2) = 2 := by
  norm_num [landeG]

end DoubleSpacetimeTheory
