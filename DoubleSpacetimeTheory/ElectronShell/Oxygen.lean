import DoubleSpacetimeTheory.ElectronShell.Nitrogen

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# The oxygen atom in DST: canonical CODATA constants, O VIII scale bounds,
# classical cube and square-antiprism exclusion, nine-body recoil, and Landé algebra

This module provides the shared CODATA 2018 / oxygen isotope constants and foundational theorems
of `papers/atoms/dst-008oxygen.tex` inside double spacetime theory (DST):

1. **Canonical CODATA 2018 & oxygen (`¹⁶O`, `¹⁷O`, `¹⁸O`) constants.**
2. **O VIII (`Z = 8`) spectroscopic scale bounds.**
   The leading short-range signed shift scales as `Z³ = 512`. The `1s`, `2s`, and `2p`
   shifts of `α³ m_e c²` carry coefficients `2048`, `256`, and `256/3` in the exact ratios
   `24 : 3 : 1`, amplified by `512`, `64`, `512/27`, `8`, `512/125`, `64/27`, and `512/343`
   relative to `H` through `N⁶⁺`. No common Rydberg rescaling cancels them.
3. **Classical (`ℏ → 0`) eight-electron cube (`O_h`) and square antiprism (`D_{4d}`).**
   `C_far^cube = 3√3/4 + 3√6/8 + 1/4 ∈ (2.46759, 2.46760)`.
   At `cos θ = 14011/25000`, `C_far^sap ∈ (2.4593, 2.4595) < C_far^cube < 8`,
   so both figures have a unique outer-well equilibrium, and the far-field Thomson order
   places the square antiprism strictly below the cube.
4. **Quadratic kinetic asymptotic** `ℏ² / (2 m_e ℓ_E²)` gives `a₀ / (4 ℓ_E)` (`ℓ_E ≫ ℓ_C`).
   The relativistic groove ratio is `1 / (2 α)` (`GrooveExclusion`).
5. **O VIII reduced mass, Clifford–Dirac fine structure, Lyman-α, and isotope shifts.**
6. **Exact nine-body center-of-mass separation and twenty-eight-pair mass polarization.**
7. **Dirac Landé `g`-factors** across oxygen's open-`2p` charge states, including
   `μ_eff²(³P₂) = 27/2` and exact `L = 0` spin–orbit vanishing for half-filled `O⁺`.
-/

open Real Filter Topology Matrix

namespace DoubleSpacetimeTheory

/-! ### 0. Canonical CODATA 2018 & oxygen isotope constants -/

noncomputable abbrev oMe : ℝ := cMe
noncomputable abbrev oMp : ℝ := cMp
/-- Bare nuclear mass of `¹⁶O` in kg (`15.994914619 u - 8 m_e + 2043.843 eV/c²`). -/
noncomputable abbrev oM16 : ℝ := 2.6552897e-26
/-- Bare nuclear mass of `¹⁷O` in kg (`16.999131756 u - 8 m_e + 2043.843 eV/c²`). -/
noncomputable abbrev oM17 : ℝ := 2.8220439e-26
/-- Bare nuclear mass of `¹⁸O` in kg (`17.999159612 u - 8 m_e + 2043.843 eV/c²`). -/
noncomputable abbrev oM18 : ℝ := 2.9881024e-26
noncomputable abbrev oHbar : ℝ := cHbar
noncomputable abbrev oH : ℝ := cH
noncomputable abbrev oC : ℝ := cC
noncomputable abbrev oAlpha : ℝ := cAlpha
noncomputable abbrev oE : ℝ := cE
noncomputable abbrev oKB : ℝ := cKB
noncomputable abbrev oNA : ℝ := cNA
noncomputable abbrev oMu0 : ℝ := cMu0
noncomputable abbrev oUAmu : ℝ := cUAmu

noncomputable abbrev oA0 : ℝ := cA0
noncomputable abbrev oHaJ : ℝ := cHaJ
noncomputable abbrev oHaInf : ℝ := cHaInf
noncomputable abbrev oHa16 : ℝ := oHaInf / (1 + oMe / oM16)
noncomputable abbrev oHa17 : ℝ := oHaInf / (1 + oMe / oM17)
noncomputable abbrev oHa18 : ℝ := oHaInf / (1 + oMe / oM18)
noncomputable abbrev oRyInf : ℝ := cRyInf
noncomputable abbrev oRy16 : ℝ := oRyInf / (1 + oMe / oM16)
noncomputable abbrev oRy17 : ℝ := oRyInf / (1 + oMe / oM17)
noncomputable abbrev oRy18 : ℝ := oRyInf / (1 + oMe / oM18)
noncomputable abbrev oHcNm : ℝ := cHcNm
noncomputable abbrev oCmToEv : ℝ := cCmToEv
noncomputable abbrev oRadRatePref : ℝ := cRadRatePref
noncomputable abbrev oMuB : ℝ := cMuB
noncomputable abbrev oMuN : ℝ := cMuN

/-- Square-antiprism polar cosine at the rational Thomson witness `cos θ = 14011/25000`. -/
noncomputable abbrev oSapCos : ℝ := 14011 / 25000
noncomputable abbrev oSapCosSq : ℝ := oSapCos ^ 2
noncomputable abbrev oSapSinSq : ℝ := 1 - oSapCosSq
noncomputable abbrev oSapSin : ℝ := √oSapSinSq
noncomputable abbrev oSapEdge : ℝ := √2 * oSapSin
noncomputable abbrev oSapDiag : ℝ := 2 * oSapSin
noncomputable abbrev oSapNear : ℝ := √(2 + 2 * oSapCosSq - √2 * oSapSinSq)
noncomputable abbrev oSapFar : ℝ := √(2 + 2 * oSapCosSq + √2 * oSapSinSq)

lemma oHa16_bounds : (27.21045 : ℝ) < oHa16 ∧ oHa16 < 27.21046 := by norm_num
lemma oRy16_bounds : (13.605226 : ℝ) < oRy16 ∧ oRy16 < 13.605227 := by norm_num
lemma oMassRatio_bounds :
    (29148.94 : ℝ) < oM16 / oMe ∧ oM16 / oMe < 29148.96 ∧
      (30979.52 : ℝ) < oM17 / oMe ∧ oM17 / oMe < 30979.53 ∧
      (32802.46 : ℝ) < oM18 / oMe ∧ oM18 / oMe < 32802.47 := by
  norm_num

/-- Wavelength bracket `lam_lo < oHcNm / (dE * oHa16) < lam_hi` from `0 < dE_lo < dE < dE_hi`. -/
lemma oWavelength_bounds {dE dE_lo dE_hi lam_lo lam_hi : ℝ}
    (hpos : 0 < dE_lo) (hlo : dE_lo < dE) (hhi : dE < dE_hi)
    (hlam_lo : 0 ≤ lam_lo)
    (h1 : lam_lo * (dE_hi * 27.21046) < 1239.84)
    (h2 : 1239.85 < lam_hi * (dE_lo * 27.21045)) :
    lam_lo < oHcNm / (dE * oHa16) ∧ oHcNm / (dE * oHa16) < lam_hi := by
  obtain ⟨hHa_lo, hHa_hi⟩ := oHa16_bounds
  obtain ⟨hhc_lo, hhc_hi⟩ := liHcNm_bounds
  have hdE_pos : 0 < dE := lt_trans hpos hlo
  have hHa_pos : 0 < oHa16 := lt_trans (by norm_num) hHa_lo
  have hden : 0 < dE * oHa16 := mul_pos hdE_pos hHa_pos
  have hprod_hi : dE * oHa16 < dE_hi * 27.21046 := by nlinarith only [hhi, hHa_hi, hdE_pos, hHa_pos]
  have hprod_lo : dE_lo * 27.21045 < dE * oHa16 := by nlinarith only [hpos, hlo, hHa_lo]
  have hlam_hi_pos : 0 < lam_hi := by nlinarith only [hpos, h2]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hprod_hi.le hlam_lo) (lt_trans h1 hhc_lo)
  · rw [div_lt_iff₀ hden]
    exact lt_trans hhc_hi (lt_trans h2 (mul_lt_mul_of_pos_left hprod_lo hlam_hi_pos))

/-! ### 1. O VIII (`Z = 8`) spectroscopic scale bounds -/

/-- At nuclear charge `Z = 8`, `4 · (1/2) · Z³ = 1024`, so the first-order `1s`, `2s`, and `2p`
shifts of `α³ m_e c²` carry exact coefficients `2048`, `256`, and `256/3` standing in the exact
ratios `24 : 3 : 1` (`512×` hydrogen, `64×` `He⁺`, `512/27×` `Li²⁺`, `8×` `Be³⁺`,
`512/125×` `B⁴⁺`, `64/27×` `C⁵⁺`, `512/343×` `N⁶⁺`). -/
theorem oxygen_ion_shift_coefficients :
    ((4 : ℚ) * (1 / 2) * 8 ^ 3 = 1024) ∧
      ((1024 : ℚ) / (1 / 2) = 2048) ∧
      ((1024 : ℚ) / 4 = 256) ∧
      ((1024 : ℚ) / 12 = 256 / 3) ∧
      ((2048 : ℚ) / 256 = 8) ∧
      ((2048 : ℚ) / (256 / 3) = 24) ∧
      ((256 : ℚ) / (256 / 3) = 3) ∧
      ((8 : ℚ) ^ 3 / 1 ^ 3 = 512) ∧
      ((8 : ℚ) ^ 3 / 2 ^ 3 = 64) ∧
      ((8 : ℚ) ^ 3 / 3 ^ 3 = 512 / 27) ∧
      ((8 : ℚ) ^ 3 / 4 ^ 3 = 8) ∧
      ((8 : ℚ) ^ 3 / 5 ^ 3 = 512 / 125) ∧
      ((8 : ℚ) ^ 3 / 6 ^ 3 = 64 / 27) ∧
      ((8 : ℚ) ^ 3 / 7 ^ 3 = 512 / 343) := by
  norm_num

/-- No common rescaling `1 + ε` of the Rydberg energy can simultaneously absorb the
`(n, ℓ)`-dependent first-order signed shift of `O⁷⁺` across `(2s, 2p)`. -/
theorem oxygen_ion_no_common_rescaling {lam ε : ℝ} (hlam : lam ≠ 0) :
    ¬ (-(64 : ℝ) * (1 + ε) = -64 + 4096 * lam ∧
       -(16 : ℝ) * (1 + ε) = -16 + 512 * lam ∧
       -(16 : ℝ) * (1 + ε) = -16 + (512 / 3) * lam) := by
  rintro ⟨_, h2s, h2p⟩
  exact hlam (by linarith)

/-- Quantitative `O⁷⁺` spectroscopic exclusion of `ℓ_C` (`> 3730×` the `9.08 meV` Lamb shift)
and `r_cl` (`> 27×` that Lamb shift and `> 1.33×` the `2p` fine structure), together with the
negligible signed shift at DST's parameter-free charge spacetime length `ℓ_Q`. -/
theorem oxygen_ion_scale_exclusion_brackets :
    let dE1s_lC : ℝ := 8 * 512 * oRy16 * oAlpha
    let dE2s2p_lC : ℝ := (2 / 3 : ℝ) * 512 * oRy16 * oAlpha
    let dE1s_rcl : ℝ := 8 * 512 * oRy16 * oAlpha ^ 2
    let dE2s2p_rcl : ℝ := (2 / 3 : ℝ) * 512 * oRy16 * oAlpha ^ 2
    let lamb_O7_eV : ℝ := 9.08e-3
    let fs2p_O7_eV : ℝ := (256 : ℝ) * oAlpha ^ 2 * oRy16
    let dE1s_lQ_ub : ℝ := 8 * 512 * oRy16 * (2.61e-26 : ℝ)
    let dE2s2p_lQ_ub : ℝ := (2 / 3 : ℝ) * 512 * oRy16 * (2.61e-26 : ℝ)
    406.65 < dE1s_lC ∧ dE1s_lC < 406.67 ∧
      33.888 < dE2s2p_lC ∧ dE2s2p_lC < 33.889 ∧
      3730 * lamb_O7_eV < dE2s2p_lC ∧
      2.967 < dE1s_rcl ∧ dE1s_rcl < 2.968 ∧
      0.2472 < dE2s2p_rcl ∧ dE2s2p_rcl < 0.2473 ∧
      27 * lamb_O7_eV < dE2s2p_rcl ∧
      1.33 * fs2p_O7_eV < dE2s2p_rcl ∧
      dE1s_lQ_ub < 1.46e-21 ∧
      dE2s2p_lQ_ub < 1.22e-22 := by
  norm_num

/-! ### 2. Classical cube, square antiprism, and `Z = 8` kinetic exclusion -/

/-- Far-field coefficient of the Platonic cube, and of the square antiprism at the rational
Thomson witness `cos θ = 14011/25000`. Every cube chord exceeds the radius, `C_far^cube`
lies in `(2.46759, 2.46760)`, and `C_far^sap` lies in `(2.4593, 2.4595)`, strictly below the cube
and strictly below `Z = 8`. -/
theorem oxygen_cube_and_antiprism_far_coefficients :
    let chordsCube : List (ℝ × ℝ) := [(3, 2 / √3), (3, 2 * √(2 / 3)), (1, 2)]
    let chordsSap : List (ℝ × ℝ) := [(2, oSapEdge), (1, oSapDiag), (2, oSapNear), (2, oSapFar)]
    polyhedronCfar chordsCube = 3 * √3 / 4 + 3 * √6 / 8 + 1 / 4 ∧
      (1 : ℝ) < 2 / √3 ∧
      (1 : ℝ) < 2 * √(2 / 3) ∧
      (2.46759 : ℝ) < polyhedronCfar chordsCube ∧ polyhedronCfar chordsCube < 2.46760 ∧
      polyhedronCfar chordsCube < (8 : ℝ) ∧
      (1 : ℝ) < oSapEdge ∧ (1 : ℝ) < oSapDiag ∧ (1 : ℝ) < oSapNear ∧ (1 : ℝ) < oSapFar ∧
      (2.4593 : ℝ) < polyhedronCfar chordsSap ∧ polyhedronCfar chordsSap < 2.4595 ∧
      polyhedronCfar chordsSap < polyhedronCfar chordsCube := by
  dsimp only
  have hcube := platonic_geometric_coefficients.2.2.2.1
  have h3lo : (1.7320508 : ℝ) < √3 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h3hi : √3 < (1.7320509 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have h6lo : (2.4494897 : ℝ) < √6 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h6hi : √6 < (2.4494898 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have hcube_lo : (2.46759 : ℝ) < 3 * √3 / 4 + 3 * √6 / 8 + 1 / 4 := by
    have h1 : (1.2990380 : ℝ) < 3 * √3 / 4 := by
      rw [lt_div_iff₀ (by norm_num)]; nlinarith only [h3lo]
    have h2 : (0.9185586 : ℝ) < 3 * √6 / 8 := by
      rw [lt_div_iff₀ (by norm_num)]; nlinarith only [h6lo]
    linarith only [h1, h2]
  have hcube_hi : 3 * √3 / 4 + 3 * √6 / 8 + 1 / 4 < (2.46760 : ℝ) := by
    have h1 : 3 * √3 / 4 < (1.2990382 : ℝ) := by
      rw [div_lt_iff₀ (by norm_num)]; nlinarith only [h3hi]
    have h2 : 3 * √6 / 8 < (0.9185587 : ℝ) := by
      rw [div_lt_iff₀ (by norm_num)]; nlinarith only [h6hi]
    linarith only [h1, h2]
  have hcos : oSapCosSq = 196308121 / 625000000 := by
    unfold oSapCosSq oSapCos; norm_num
  have hsinSq : oSapSinSq = 428691879 / 625000000 := by
    unfold oSapSinSq oSapCosSq oSapCos; norm_num
  have hsin_lo : (0.82819502 : ℝ) < oSapSin := by
    unfold oSapSin; rw [hsinSq, lt_sqrt (by norm_num)]; norm_num
  have hsin_hi : oSapSin < (0.82819503 : ℝ) := by
    unfold oSapSin; rw [hsinSq, sqrt_lt' (by norm_num)]; norm_num
  have h2lo : (1.414213562 : ℝ) < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h2hi : √2 < (1.414213563 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have hedge_lo : (1.17124462 : ℝ) < oSapEdge := by
    unfold oSapEdge; nlinarith only [h2lo, hsin_lo]
  have hedge_hi : oSapEdge < (1.17124465 : ℝ) := by
    unfold oSapEdge; nlinarith only [h2hi, hsin_hi, hsin_lo]
  have hdiag_lo : (1.65639004 : ℝ) < oSapDiag := by
    unfold oSapDiag; linarith only [hsin_lo]
  have hnear_arg_lo : (1.6581665 : ℝ) < 2 + 2 * oSapCosSq - √2 * oSapSinSq := by
    rw [hcos, hsinSq]
    have hprod : √2 * (428691879 / 625000000 : ℝ) <
        2 + 2 * (196308121 / 625000000 : ℝ) - 1.6581665 := by
      have hmul : (1.414213563 : ℝ) * (428691879 / 625000000) <
          2 + 2 * (196308121 / 625000000) - 1.6581665 := by norm_num
      nlinarith only [h2hi, hmul]
    linarith only [hprod]
  have hnear_arg_hi : 2 + 2 * oSapCosSq - √2 * oSapSinSq < (1.658167 : ℝ) := by
    rw [hcos, hsinSq]
    have hprod : 2 + 2 * (196308121 / 625000000 : ℝ) - 1.658167 <
        (1.414213562 : ℝ) * (428691879 / 625000000) := by norm_num
    nlinarith only [h2lo, hprod]
  have hnear_lo : (1.287698 : ℝ) < oSapNear := by
    unfold oSapNear
    refine (lt_sqrt (by norm_num)).mpr ?_
    have hsq : (1.287698 : ℝ) ^ 2 < 1.6581665 := by norm_num
    linarith only [hnear_arg_lo, hsq]
  have hnear_hi : oSapNear < (1.287699 : ℝ) := by
    unfold oSapNear
    refine (sqrt_lt' (by norm_num)).mpr ?_
    have hsq : (1.658167 : ℝ) < (1.287699 : ℝ) ^ 2 := by norm_num
    linarith only [hnear_arg_hi, hsq]
  have hfar_arg_lo : (3.598204 : ℝ) < 2 + 2 * oSapCosSq + √2 * oSapSinSq := by
    rw [hcos, hsinSq]
    have hmul : (3.598204 : ℝ) - (2 + 2 * (196308121 / 625000000 : ℝ)) <
        (1.414213562 : ℝ) * (428691879 / 625000000) := by norm_num
    nlinarith only [h2lo, hmul]
  have hfar_arg_hi : 2 + 2 * oSapCosSq + √2 * oSapSinSq < (3.598205 : ℝ) := by
    rw [hcos, hsinSq]
    have hmul : (1.414213563 : ℝ) * (428691879 / 625000000) <
        (3.598205 : ℝ) - (2 + 2 * (196308121 / 625000000 : ℝ)) := by norm_num
    nlinarith only [h2hi, hmul]
  have hfar_lo : (1.896893 : ℝ) < oSapFar := by
    unfold oSapFar
    refine (lt_sqrt (by norm_num)).mpr ?_
    have hsq : (1.896893 : ℝ) ^ 2 < 3.598204 := by norm_num
    linarith only [hfar_arg_lo, hsq]
  have hfar_hi : oSapFar < (1.896894 : ℝ) := by
    unfold oSapFar
    refine (sqrt_lt' (by norm_num)).mpr ?_
    have hsq : (3.598205 : ℝ) < (1.896894 : ℝ) ^ 2 := by norm_num
    linarith only [hfar_arg_hi, hsq]
  have hCeq : polyhedronCfar [(2, oSapEdge), (1, oSapDiag), (2, oSapNear), (2, oSapFar)] =
      1 / oSapEdge + 1 / (2 * oSapDiag) + 1 / oSapNear + 1 / oSapFar := by
    unfold polyhedronCfar
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hedge_ne : oSapEdge ≠ 0 := by linarith only [hedge_lo]
    have hdiag_ne : oSapDiag ≠ 0 := by linarith only [hdiag_lo]
    have hnear_ne : oSapNear ≠ 0 := by linarith only [hnear_lo]
    have hfar_ne : oSapFar ≠ 0 := by linarith only [hfar_lo]
    field_simp [hedge_ne, hdiag_ne, hnear_ne, hfar_ne]
    ring
  have hinvE_lo : (0.853792 : ℝ) < 1 / oSapEdge := by
    rw [lt_div_iff₀ (by linarith only [hedge_lo])]; nlinarith only [hedge_hi]
  have hinvE_hi : 1 / oSapEdge < (0.853793 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hedge_lo])]; nlinarith only [hedge_lo]
  have hdiag_eq : 1 / (2 * oSapDiag) = 1 / (4 * oSapSin) := by
    unfold oSapDiag
    have hsin_ne : oSapSin ≠ 0 := by linarith only [hsin_lo]
    field_simp [hsin_ne]; ring
  have hinvD_lo : (0.301861 : ℝ) < 1 / (2 * oSapDiag) := by
    rw [hdiag_eq, lt_div_iff₀ (by linarith only [hsin_lo])]; nlinarith only [hsin_hi]
  have hinvD_hi : 1 / (2 * oSapDiag) < (0.301862 : ℝ) := by
    rw [hdiag_eq, div_lt_iff₀ (by linarith only [hsin_lo])]; nlinarith only [hsin_lo]
  have hinvN_lo : (0.77657 : ℝ) < 1 / oSapNear := by
    rw [lt_div_iff₀ (by linarith only [hnear_lo])]; nlinarith only [hnear_hi]
  have hinvN_hi : 1 / oSapNear < (0.77658 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hnear_lo])]; nlinarith only [hnear_lo]
  have hinvF_lo : (0.52717 : ℝ) < 1 / oSapFar := by
    rw [lt_div_iff₀ (by linarith only [hfar_lo])]; nlinarith only [hfar_hi]
  have hinvF_hi : 1 / oSapFar < (0.52718 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hfar_lo])]; nlinarith only [hfar_lo]
  have hsap_lo : (2.4593 : ℝ) < polyhedronCfar
      [(2, oSapEdge), (1, oSapDiag), (2, oSapNear), (2, oSapFar)] := by
    rw [hCeq]; linarith only [hinvE_lo, hinvD_lo, hinvN_lo, hinvF_lo]
  have hsap_hi : polyhedronCfar
      [(2, oSapEdge), (1, oSapDiag), (2, oSapNear), (2, oSapFar)] < (2.4595 : ℝ) := by
    rw [hCeq]; linarith only [hinvE_hi, hinvD_hi, hinvN_hi, hinvF_hi]
  have hedge1 : (1 : ℝ) < oSapEdge := by linarith only [hedge_lo]
  have hdiag1 : (1 : ℝ) < oSapDiag := by linarith only [hdiag_lo]
  have hnear1 : (1 : ℝ) < oSapNear := by linarith only [hnear_lo]
  have hfar1 : (1 : ℝ) < oSapFar := by linarith only [hfar_lo]
  refine ⟨hcube.2.2, hcube.1, hcube.2.1, ?_, ?_, ?_, hedge1, hdiag1, hnear1, hfar1,
    hsap_lo, hsap_hi, ?_⟩
  · rw [hcube.2.2]; exact hcube_lo
  · rw [hcube.2.2]; exact hcube_hi
  · rw [hcube.2.2]; linarith only [hcube_hi]
  · rw [hcube.2.2]; linarith only [hcube_lo, hsap_hi]

private lemma oPolyhedron_unique_outer_root {chords : List (ℝ × ℝ)} {Z ℓ : ℝ}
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

/-- Existence and uniqueness of classical outer-well equilibria at `Z = 8` for the cube,
the Thomson square antiprism, and every oxygen sub-polyhedron from `O⁺` through `O⁶⁺`. -/
theorem oxygen_classical_ion_equilibria_exist {ℓ : ℝ} (hℓ : 0 < ℓ) :
    let r0 := channelNullRadius ℓ 0
    let chordsCube : List (ℝ × ℝ) := [(3, 2 / √3), (3, 2 * √(2 / 3)), (1, 2)]
    let chordsSap : List (ℝ × ℝ) := [(2, oSapEdge), (1, oSapDiag), (2, oSapNear), (2, oSapFar)]
    (∃! R, r0 < R ∧ polyhedronOutwardForce chordsCube 8 ℓ R = 0) ∧
    (∃! R, r0 < R ∧ polyhedronOutwardForce chordsSap 8 ℓ R = 0) ∧
    (∃! R, r0 < R ∧ polyhedronOutwardForce [(1, 2), (5, √2)] 8 ℓ R = 0) ∧
    (∃! R, r0 < R ∧ polyhedronOutwardForce [(2, √2), (2, nPbpS1), (2, nPbpS2)] 8 ℓ R = 0) ∧
    (∃! R, r0 < R ∧ polyhedronOutwardForce [(4, √2), (1, 2)] 8 ℓ R = 0) ∧
    (∃! R, r0 < R ∧ polyhedronOutwardForce [(1, 2), (3, √2)] 8 ℓ R = 0) ∧
    (∃! R, r0 < R ∧ polyhedronOutwardForce [(2, √3), (2, √2)] 8 ℓ R = 0) ∧
    (∃! R, r0 < R ∧ polyhedronOutwardForce [(3, √(8 / 3 : ℝ))] 8 ℓ R = 0) ∧
    (∃! R, r0 < R ∧ polyhedronOutwardForce [(2, √3)] 8 ℓ R = 0) ∧
    (∃! R, r0 < R ∧ polyhedronOutwardForce [(1, 2)] 8 ℓ R = 0) := by
  dsimp only
  obtain ⟨_, hc1, hc2, _, _, hcube8, hedge, hdiag, hnear, hfar, _, hsapHi, _⟩ :=
    oxygen_cube_and_antiprism_far_coefficients
  have hcube := oPolyhedron_unique_outer_root
    (chords := [(3, 2 / √3), (3, 2 * √(2 / 3)), (1, 2)]) (Z := 8) hℓ (by simp) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by norm_num, hc1⟩
    · exact ⟨by norm_num, hc2⟩
    · exact ⟨by norm_num, by norm_num⟩) hcube8
  have hsap8 : polyhedronCfar [(2, oSapEdge), (1, oSapDiag), (2, oSapNear), (2, oSapFar)] < 8 := by
    linarith [hsapHi]
  have hsap := oPolyhedron_unique_outer_root
    (chords := [(2, oSapEdge), (1, oSapDiag), (2, oSapNear), (2, oSapFar)]) (Z := 8) hℓ
    (by simp) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, hedge⟩
    · exact ⟨by norm_num, hdiag⟩
    · exact ⟨by norm_num, hnear⟩
    · exact ⟨by norm_num, hfar⟩) hsap8
  obtain ⟨_, _, hs1, _, _, hs2, _, _, _, _, _, haxHi, _, heqHi, _, _⟩ :=
    pentagonal_bipyramid_far_coefficients
  have hsq2 : (1 : ℝ) < √2 := octahedron_far_coefficient.2.1
  have hsq3 : (1 : ℝ) < √3 := trigonal_bipyramid_far_coefficients.2.2.2.1
  have hpbp_ax := oPolyhedron_unique_outer_root (chords := [(1, 2), (5, √2)]) (Z := 8) hℓ (by simp)
    (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨by norm_num, hsq2⟩) (by linarith [haxHi])
  have hpbp_eq := oPolyhedron_unique_outer_root
    (chords := [(2, √2), (2, nPbpS1), (2, nPbpS2)]) (Z := 8) hℓ (by simp) (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by norm_num, hsq2⟩
    · exact ⟨by norm_num, hs1⟩
    · exact ⟨by norm_num, hs2⟩) (by linarith [heqHi])
  have hoct := (carbon_octahedron_outer_well (Z := 8) hℓ).1
    (by linarith [octahedron_far_coefficient.2.2.2.2])
  have htbp_all := boron_tbp_common_sphere_outer_well (Z := 8) hℓ
  have hax_lt : (1 / 4 + 3 * √2 / 4 : ℝ) < 8 := by
    have h2 : √2 < (1.4143 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
    linarith
  have heq_lt : (1 / √3 + 1 / √2 : ℝ) < 8 := by
    have hd2 : (1 : ℝ) / √2 < 1 := (div_lt_one (by positivity)).mpr hsq2
    have hd3 : (1 : ℝ) / √3 < 1 := (div_lt_one (by positivity)).mpr hsq3
    linarith
  have htet := (beryllium_tetrahedron_outer_well (Z := 8) hℓ).1
    (by linarith [tetrahedron_far_coefficient.2.2.2])
  have htri_cfar : polyhedronCfar [(2, √3)] < 8 := by
    unfold polyhedronCfar
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have htri := oPolyhedron_unique_outer_root (chords := [(2, √3)]) (Z := 8) hℓ (by simp) (by
    intro p hp; simp only [List.mem_singleton] at hp; rw [hp]; exact ⟨by norm_num, hsq3⟩) htri_cfar
  have hdiam_cfar : polyhedronCfar [(1, 2)] < 8 := by
    unfold polyhedronCfar
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    norm_num
  have hdiam := oPolyhedron_unique_outer_root (chords := [(1, 2)]) (Z := 8) hℓ (by simp) (by
    intro p hp; simp only [List.mem_singleton] at hp; rw [hp]; exact ⟨by norm_num, by norm_num⟩)
    hdiam_cfar
  exact ⟨hcube, hsap, hpbp_ax, hpbp_eq, hoct, htbp_all.1 hax_lt, htbp_all.2.1 heq_lt, htet,
    htri, hdiam⟩

/-- Quadratic kinetic ratio at `Z = 8`, the asymptotic `ℓ_E ≫ ℓ_C`:
`ℏ² / (2 m_e ℓ_E²)` over `8 k e² / (4 ℓ_E)` equals `a₀ / (4 ℓ_E)`. -/
theorem oxygen_kinetic_to_groove_ratio {ℏ me ke2 lE a0 : ℝ}
    (hme : 0 < me) (hke2 : 0 < ke2) (hlE : 0 < lE) (ha0 : a0 = ℏ ^ 2 / (me * ke2)) :
    (ℏ ^ 2 / (2 * me * lE ^ 2)) / (8 * ke2 / (4 * lE)) = a0 / (4 * lE) := by
  rw [ha0]; field_simp [hme.ne', hke2.ne', hlE.ne']; ring

/-- Brackets for the quadratic estimate at `Z = 8` on `ℓ_C`, `r_cl`, and `ℓ_Q`.
The relativistic groove ratio is not this `1 / ℓ_E` family. -/
theorem oxygen_kinetic_exclusion_brackets :
    let ratio_lC : ℝ := 1 / (4 * oAlpha)
    let ratio_rcl : ℝ := 1 / (4 * oAlpha ^ 2)
    let ratio_lQ_lb : ℝ := 1 / (4 * 2.61e-26)
    34.25 < ratio_lC ∧ ratio_lC < 34.26 ∧
      4694 < ratio_rcl ∧ ratio_rcl < 4695 ∧
      9.57e24 < ratio_lQ_lb := by
  norm_num

/-! ### 3. O VIII (`O⁷⁺`) reduced mass, Dirac fine structure, Lyman-α, and isotope shifts -/

/-- Exact Dirac `O((Zα)²)` identities at `Z = 8`:
- `1s_{1/2}` shift: `-1024 α² Ry`
- exact `2s_{1/2} = 2p_{1/2}` degeneracy: `-320 α² Ry`
- `2p_{3/2} - 2p_{1/2}` fine-structure splitting: `256 α² Ry` (`4096×` hydrogen's `α² Ry / 16`). -/
theorem oxygen_ion_dirac_identities (α Ry : ℝ) :
    (-(8 * α) ^ 2 / 1 ^ 2 * (1 / 1 - 3 / 4) * (64 * Ry / 1 ^ 2) = -(1024 : ℝ) * α ^ 2 * Ry) ∧
    (-(8 * α) ^ 2 / 2 ^ 2 * (2 / 1 - 3 / 4) * (64 * Ry / 2 ^ 2) = -(320 : ℝ) * α ^ 2 * Ry) ∧
    (-(8 * α) ^ 2 / 2 ^ 2 * (2 / 2 - 3 / 4) * (64 * Ry / 2 ^ 2) = -(64 : ℝ) * α ^ 2 * Ry) ∧
    (-(64 : ℝ) * α ^ 2 * Ry - (-(320 : ℝ) * α ^ 2 * Ry) = 256 * α ^ 2 * Ry) ∧
    ((8 : ℝ) ^ 4 = 4096) ∧
    ((256 : ℝ) / (1 / 16) = 4096) := by
  refine ⟨by ring, by ring, by ring, by ring, by norm_num, by norm_num⟩

/-- Quantitative `O⁷⁺` spectroscopic brackets: ground Bohr radius (`6.6149 pm`), nonrelativistic
and leading Dirac `1s_{1/2}` energies (`-870.7345 / -871.476 eV`), `2p` fine structure
(`185.47 meV`, `44.847 THz`, `1495.93 cm⁻¹`), Lyman-α (`1.8985 nm`), and the
`¹⁷O⁷⁺–¹⁶O⁷⁺` (`1.765 meV`) and `¹⁸O⁷⁺–¹⁶O⁷⁺` (`3.327 meV`) normal mass shifts. -/
theorem oxygen_ion_dirac_and_isotope_brackets :
    let a_O7p_pm : ℝ := (oA0 * 1e12 / 8) * (1 + oMe / oM16)
    let E1s_nr : ℝ := -64 * oRy16
    let dE_dirac1s : ℝ := -(1024 : ℝ) * oAlpha ^ 2 * oRy16
    let E1s_dirac : ℝ := E1s_nr + dE_dirac1s
    let dE_dirac2s : ℝ := -(320 : ℝ) * oAlpha ^ 2 * oRy16
    let fs2p_eV : ℝ := (256 : ℝ) * oAlpha ^ 2 * oRy16
    let lyA_eV : ℝ := 48 * oRy16
    let iso17_eV : ℝ := 64 * (oRy17 - oRy16)
    let iso18_eV : ℝ := 64 * (oRy18 - oRy16)
    6.6149 < a_O7p_pm ∧ a_O7p_pm < 6.6150 ∧
      -870.7345 < E1s_nr ∧ E1s_nr < -870.7344 ∧
      -0.741885 < dE_dirac1s ∧ dE_dirac1s < -0.741884 ∧
      -871.4764 < E1s_dirac ∧ E1s_dirac < -871.4763 ∧
      -0.231840 < dE_dirac2s ∧ dE_dirac2s < -0.231838 ∧
      0.185471 < fs2p_eV ∧ fs2p_eV < 0.185472 ∧
      44.846 < fs2p_eV * oE / oH / 1e12 ∧ fs2p_eV * oE / oH / 1e12 < 44.848 ∧
      1495.92 < fs2p_eV * oE / (oH * oC * 100) ∧ fs2p_eV * oE / (oH * oC * 100) < 1495.93 ∧
      1.8985 < oHcNm / lyA_eV ∧ oHcNm / lyA_eV < 1.8986 ∧
      1.7650e-3 < iso17_eV ∧ iso17_eV < 1.7651e-3 ∧
      3.3270e-3 < iso18_eV ∧ iso18_eV < 3.3271e-3 ∧
      426.7 < iso17_eV * oE / oH / 1e9 ∧ iso17_eV * oE / oH / 1e9 < 426.8 ∧
      804.4 < iso18_eV * oE / oH / 1e9 ∧ iso18_eV * oE / oH / 1e9 < 804.5 := by
  norm_num

/-- Exact Sommerfeld–Dirac `1s_{1/2}` binding energy of `¹⁶O⁷⁺` (`871.4776 eV`, relativistic
shift `-743.152 meV`, excess `+67.73 meV` over NIST `871.40991 eV` matching the `+67.78 meV`
QED `1s` Lamb shift) and relativistic Dirac Lyman-α doublet (`2p_{3/2} → 1s_{1/2}` at
`653.746 eV`, `1.8965 nm`; `2p_{1/2} → 1s_{1/2}` at `653.561 eV`, `1.8971 nm`). -/
theorem oxygen_ion_exact_sommerfeld_dirac_and_lyman_doublet :
    let mu16_c2_eV : ℝ := (oMe / (1 + oMe / oM16)) * oC ^ 2 / oE
    let E1s_SD : ℝ := -mu16_c2_eV * (1 - Real.sqrt (1 - (8 * oAlpha) ^ 2))
    let shift_SD_meV : ℝ := (E1s_SD - (-64 * oRy16)) * 1e3
    let qed_res_meV : ℝ := (-E1s_SD - 871.40991) * 1e3
    let lyA1_eV : ℝ := 48 * oRy16 + (1024 - 64) * oAlpha ^ 2 * oRy16
    let lyA2_eV : ℝ := 48 * oRy16 + (1024 - 320) * oAlpha ^ 2 * oRy16
    (-871.4777 : ℝ) < E1s_SD ∧ E1s_SD < -871.4776 ∧
      (-743.16 : ℝ) < shift_SD_meV ∧ shift_SD_meV < -743.14 ∧
      67.72 < qed_res_meV ∧ qed_res_meV < 67.74 ∧
      653.746 < lyA1_eV ∧ lyA1_eV < 653.747 ∧
      653.560 < lyA2_eV ∧ lyA2_eV < 653.562 ∧
      1.8965 < oHcNm / lyA1_eV ∧ oHcNm / lyA1_eV < 1.8966 ∧
      1.8970 < oHcNm / lyA2_eV ∧ oHcNm / lyA2_eV < 1.8971 := by
  dsimp only
  have hsq_lo : (0.99829450229 : ℝ) < Real.sqrt (1 - (8 * oAlpha) ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsq_hi : Real.sqrt (1 - (8 * oAlpha) ^ 2) < (0.99829450230 : ℝ) :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  set mc2 : ℝ := (oMe / (1 + oMe / oM16)) * oC ^ 2 / oE
  have hmc2_lo : (510981.4195 : ℝ) < mc2 := by norm_num [mc2]
  have hmc2_hi : mc2 < (510981.4205 : ℝ) := by norm_num [mc2]
  have hE_lo : (-871.477644 : ℝ) < -mc2 * (1 - Real.sqrt (1 - (8 * oAlpha) ^ 2)) := by
    nlinarith only [hmc2_lo, hmc2_hi, hsq_lo]
  have hE_hi : -mc2 * (1 - Real.sqrt (1 - (8 * oAlpha) ^ 2)) < (-871.477636 : ℝ) := by
    nlinarith only [hmc2_lo, hmc2_hi, hsq_hi]
  have hnr_lo : (-870.734489 : ℝ) < -64 * oRy16 := by norm_num
  have hnr_hi : -64 * oRy16 < (-870.734487 : ℝ) := by norm_num
  refine ⟨by linarith only [hE_lo], by linarith only [hE_hi],
    by linarith only [hE_lo, hnr_hi], by linarith only [hE_hi, hnr_lo],
    by linarith only [hE_hi], by linarith only [hE_lo],
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### 4. Exact nine-body center-of-mass separation and twenty-eight-pair mass polarization -/

private lemma oxygen_nine_body_cm_1d {M m : ℝ} (hM : 0 < M) (hm : 0 < m)
    (P p1 p2 p3 p4 p5 p6 p7 p8 : ℝ) :
    let Mtot := M + 8 * m
    let μ := m * M / (m + M)
    let pR := (M / Mtot) * P - (p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8)
    let px1 := (m / Mtot) * P + p1
    let px2 := (m / Mtot) * P + p2
    let px3 := (m / Mtot) * P + p3
    let px4 := (m / Mtot) * P + p4
    let px5 := (m / Mtot) * P + p5
    let px6 := (m / Mtot) * P + p6
    let px7 := (m / Mtot) * P + p7
    let px8 := (m / Mtot) * P + p8
    pR ^ 2 / (2 * M) +
      (px1 ^ 2 + px2 ^ 2 + px3 ^ 2 + px4 ^ 2 + px5 ^ 2 + px6 ^ 2 + px7 ^ 2 + px8 ^ 2) / (2 * m) =
    P ^ 2 / (2 * Mtot) +
      (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p4 ^ 2 + p5 ^ 2 + p6 ^ 2 + p7 ^ 2 + p8 ^ 2) / (2 * μ) +
      (p1 * p2 + p1 * p3 + p1 * p4 + p1 * p5 + p1 * p6 + p1 * p7 + p1 * p8 +
        p2 * p3 + p2 * p4 + p2 * p5 + p2 * p6 + p2 * p7 + p2 * p8 +
        p3 * p4 + p3 * p5 + p3 * p6 + p3 * p7 + p3 * p8 +
        p4 * p5 + p4 * p6 + p4 * p7 + p4 * p8 +
        p5 * p6 + p5 * p7 + p5 * p8 +
        p6 * p7 + p6 * p8 +
        p7 * p8) / M := by
  dsimp only
  have hMtot : M + 8 * m ≠ 0 := by positivity
  have hmM : m + M ≠ 0 := by positivity
  field_simp [hM.ne', hm.ne', hMtot, hmM]
  ring

/-- Exact nine-body center-of-mass kinetic-energy identity for neutral oxygen (nucleus of mass `M`
plus eight electrons of mass `m`):
`p_R² / (2M) + ∑_{i=1}^8 p_{x_i}² / (2m) = P² / (2(M + 8m)) + (1/(2μ)) ∑ p_i² + (1/M) ∑_{i<j} p_i · p_j`
with `C(8, 2) = 28` electron-pair mass-polarization cross terms. -/
theorem oxygen_nine_body_cm_kinetic {M m : ℝ} (hM : 0 < M) (hm : 0 < m)
    (P p1 p2 p3 p4 p5 p6 p7 p8 : Fin 3 → ℝ) :
    let Mtot := M + 8 * m
    let μ := m * M / (m + M)
    let pR : Fin 3 → ℝ := fun k => (M / Mtot) * P k -
      (p1 k + p2 k + p3 k + p4 k + p5 k + p6 k + p7 k + p8 k)
    let px1 : Fin 3 → ℝ := fun k => (m / Mtot) * P k + p1 k
    let px2 : Fin 3 → ℝ := fun k => (m / Mtot) * P k + p2 k
    let px3 : Fin 3 → ℝ := fun k => (m / Mtot) * P k + p3 k
    let px4 : Fin 3 → ℝ := fun k => (m / Mtot) * P k + p4 k
    let px5 : Fin 3 → ℝ := fun k => (m / Mtot) * P k + p5 k
    let px6 : Fin 3 → ℝ := fun k => (m / Mtot) * P k + p6 k
    let px7 : Fin 3 → ℝ := fun k => (m / Mtot) * P k + p7 k
    let px8 : Fin 3 → ℝ := fun k => (m / Mtot) * P k + p8 k
    (∑ k : Fin 3, pR k ^ 2) / (2 * M) +
      ((∑ k : Fin 3, px1 k ^ 2) + (∑ k : Fin 3, px2 k ^ 2) + (∑ k : Fin 3, px3 k ^ 2) +
       (∑ k : Fin 3, px4 k ^ 2) + (∑ k : Fin 3, px5 k ^ 2) + (∑ k : Fin 3, px6 k ^ 2) +
       (∑ k : Fin 3, px7 k ^ 2) + (∑ k : Fin 3, px8 k ^ 2)) / (2 * m) =
    (∑ k : Fin 3, P k ^ 2) / (2 * Mtot) +
      ((∑ k : Fin 3, p1 k ^ 2) + (∑ k : Fin 3, p2 k ^ 2) + (∑ k : Fin 3, p3 k ^ 2) +
       (∑ k : Fin 3, p4 k ^ 2) + (∑ k : Fin 3, p5 k ^ 2) + (∑ k : Fin 3, p6 k ^ 2) +
       (∑ k : Fin 3, p7 k ^ 2) + (∑ k : Fin 3, p8 k ^ 2)) / (2 * μ) +
      ((∑ k : Fin 3, p1 k * p2 k) + (∑ k : Fin 3, p1 k * p3 k) + (∑ k : Fin 3, p1 k * p4 k) +
       (∑ k : Fin 3, p1 k * p5 k) + (∑ k : Fin 3, p1 k * p6 k) + (∑ k : Fin 3, p1 k * p7 k) +
       (∑ k : Fin 3, p1 k * p8 k) +
       (∑ k : Fin 3, p2 k * p3 k) + (∑ k : Fin 3, p2 k * p4 k) + (∑ k : Fin 3, p2 k * p5 k) +
       (∑ k : Fin 3, p2 k * p6 k) + (∑ k : Fin 3, p2 k * p7 k) + (∑ k : Fin 3, p2 k * p8 k) +
       (∑ k : Fin 3, p3 k * p4 k) + (∑ k : Fin 3, p3 k * p5 k) + (∑ k : Fin 3, p3 k * p6 k) +
       (∑ k : Fin 3, p3 k * p7 k) + (∑ k : Fin 3, p3 k * p8 k) +
       (∑ k : Fin 3, p4 k * p5 k) + (∑ k : Fin 3, p4 k * p6 k) + (∑ k : Fin 3, p4 k * p7 k) +
       (∑ k : Fin 3, p4 k * p8 k) +
       (∑ k : Fin 3, p5 k * p6 k) + (∑ k : Fin 3, p5 k * p7 k) + (∑ k : Fin 3, p5 k * p8 k) +
       (∑ k : Fin 3, p6 k * p7 k) + (∑ k : Fin 3, p6 k * p8 k) +
       (∑ k : Fin 3, p7 k * p8 k)) / M := by
  dsimp only
  simp only [Fin.sum_univ_three]
  have h0 := oxygen_nine_body_cm_1d hM hm (P 0) (p1 0) (p2 0) (p3 0) (p4 0) (p5 0) (p6 0) (p7 0) (p8 0)
  have h1 := oxygen_nine_body_cm_1d hM hm (P 1) (p1 1) (p2 1) (p3 1) (p4 1) (p5 1) (p6 1) (p7 1) (p8 1)
  have h2 := oxygen_nine_body_cm_1d hM hm (P 2) (p1 2) (p2 2) (p3 2) (p4 2) (p5 2) (p6 2) (p7 2) (p8 2)
  dsimp only at h0 h1 h2
  linear_combination h0 + h1 + h2

/-! ### 5. Dirac Landé `g`-factors and `L = 0` spin–orbit vanishing of half-filled `O⁺` -/

/-- Exact Dirac Landé `g`-factors across oxygen's open-`2p` charge states.
Neutral `O (³P₂)` carries `g = 3/2` and ground Curie weight `g² J(J+1) = 27/2`.
Half-filled `O⁺ (⁴S°_{3/2})` carries `g = 2`, Curie weight `15`, and a vanishing first-order
spin–orbit factor. The high-temperature triplet limit is `L(L+1) + 4 S(S+1) = 10`. -/
theorem oxygen_lande_g_and_halfshell_so :
    landeG 1 1 2 = 3 / 2 ∧
      landeG 1 1 1 = 3 / 2 ∧
      landeG 0 (3 / 2) (3 / 2) = 2 ∧
      landeG 1 (1 / 2) (1 / 2) = 2 / 3 ∧
      landeG 1 (1 / 2) (3 / 2) = 4 / 3 ∧
      (landeG 1 1 2) ^ 2 * (2 * 3) = 27 / 2 ∧
      (landeG 0 (3 / 2) (3 / 2)) ^ 2 * ((3 / 2 : ℚ) * (5 / 2)) = 15 ∧
      (1 : ℚ) * 2 + 4 * (1 * 2) = 10 ∧
      (landeG 1 (1 / 2) (1 / 2)) ^ 2 * ((1 / 2 : ℚ) * (3 / 2)) = 1 / 3 ∧
      ((3 / 2 : ℝ) * (5 / 2) - 0 * 1 - (3 / 2) * (5 / 2)) / 2 = 0 ∧
      Nat.choose 8 2 = 28 := by
  refine ⟨by norm_num [landeG], by norm_num [landeG], by norm_num [landeG],
    by norm_num [landeG], by norm_num [landeG], by norm_num [landeG], by norm_num [landeG],
    by norm_num, by norm_num [landeG], by norm_num, by decide⟩

end DoubleSpacetimeTheory
