import DoubleSpacetimeTheory.ElectronShell.BerylliumNeutral

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Beryllium electromagnetic responses, `Be₂`/`BeH₂` bonding, zero-parameter HCP metallic
# cohesion, Fermi sea, composite quantum statistics, and 27-decade length hierarchy

This module formalizes Sections 6–8 of `papers/atoms/dst-004beryllium.tex` inside double
spacetime theory (DST), reusing the shared CODATA constants (`be*`), certified `Be²⁺` Hylleraas
core moments (`beHyll3*`, `beHyll6*`), certified `Be II` / `Be I` CI quantities
(`beII_f_dst`, `beNeutralCI_w2p`, `beNeutral_f_ci_nist`), and shared helpers (`liTwoParamPol`,
`overlap1s`, `overlap2s`, `lt_exp_of_decomp`, `exp_lt_of_decomp`):

1. **Magnetic trichotomy:** Langevin diamagnetic susceptibility of neutral `Be` (`1s² 2s² + 1s² 2p²`
   CI, computed directly from `beNeutralCI_w2p`, `radMoment beOrb2sI 2`, and `radMoment beOrb2pCI 2`)
   and the tight `Be²⁺` (`1s² ¹S₀`) core versus paramagnetic `Be⁺` (`1s² 2s ²S₁/₂`).
2. **Three-tier static dipole polarizability & dispersion:** 1-, 3-, and 6-term Hylleraas
   `Be²⁺` (`0.0528 a₀³`, via `liTwoParamPol`), `Be⁺` (`25.66` single-det and `23.52 a₀³`
   correlated), neutral `Be` (`33.23` DST CI and `36.55 a₀³` correlated), and London
   `C₆(Be–Be) ∈ (194, 208) E_h a₀⁶`.
3. **Molecular bonding:** `Be₂` core-overlap suppression (`S₁s ∈ (4.2e-6, 4.5e-6)` via
   `overlap1s`), `2s` valence overlap (`S₂s ∈ (0.37, 0.39)` via `overlap2s`), closed-shell Pauli
   antibonding asymmetry `(1 + S₂s)/(1 - S₂s) > 2.17`, and rigid-rotor constants `B_e(⁹Be₂)`
   and `B_e(BeH₂)`.
4. **Zero-parameter HCP metallic beryllium cohesion:** setting `r_c = 2 r_rms(Be²⁺)` yields a
   unique strictly convex divalent equilibrium `r_s* ∈ (2.17, 2.18) a₀` with ideal-HCP lattice
   constant `a_HCP* ∈ (2.61, 2.64) Å`, positive cohesion `E_coh* ∈ (1.81, 1.85) eV`, seven-fold
   bulk-modulus jump `B₀* ∈ (96, 101) GPa`, and `E_F* ∈ (10.5, 10.7) eV`; plus observed
   room-temperature HCP Fermi sea (`n_e`, `ρ`, `r_s`, `k_F`, `E_F`, `T_F`, `χ_P`) computed
   directly from `n_e` and `k_F³`, and the 12-level energy hierarchy.
5. **Even-electron composite quantum statistics (`⁹Be` fermion, `¹⁰Be` boson, `⁹Be⁺` boson)
   and 27-decade length hierarchy.**
-/

open Real

namespace DoubleSpacetimeTheory

/-! ### 1. Magnetic trichotomy: Langevin diamagnetism of `Be²⁺` and neutral `Be` -/

/-- CODATA 2018 molar Langevin diamagnetic susceptibility brackets for the closed-shell `Be²⁺`
core (`1s² ¹S₀`, 6-term Hylleraas) and neutral `Be` (`1s² 2s² + 1s² 2p²` CI, computed directly
from the certified CI weight `beNeutralCI_w2p` and radial second moments). -/
theorem beryllium_diamagnetic_susceptibility_brackets :
    let pref : ℝ := beNA * beMu0 * beE ^ 2 * beA0 ^ 2 / (6 * beMe)
    let chi_Be2p_SI : ℝ := -pref * beHyll6r2
    let chi_Be2p_cgs : ℝ := chi_Be2p_SI * 1e6 / (4 * π)
    let r2_Be_CI : ℝ :=
      beHyll6r2 + 2 * (1 - beNeutralCI_w2p) * (radMoment beOrb2sI 2 : ℝ) +
        2 * beNeutralCI_w2p * (radMoment beOrb2pCI 2 : ℝ)
    let chi_Be_SI : ℝ := -pref * r2_Be_CI
    let chi_Be_cgs : ℝ := chi_Be_SI * 1e6 / (4 * π)
    (-4.63e-12 : ℝ) < chi_Be2p_SI ∧ chi_Be2p_SI < -4.62e-12 ∧
      (-3.69e-7 : ℝ) < chi_Be2p_cgs ∧ chi_Be2p_cgs < -3.67e-7 ∧
      17.0 < r2_Be_CI ∧ r2_Be_CI < 17.1 ∧
      (-1.71e-10 : ℝ) < chi_Be_SI ∧ chi_Be_SI < -1.69e-10 ∧
      (-1.36e-5 : ℝ) < chi_Be_cgs ∧ chi_Be_cgs < -1.34e-5 := by
  dsimp only
  obtain ⟨_, _, _, _, hw_lo, hw_hi⟩ := beNeutralCI_E_and_w2p_bounds
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hr2s_lo_q, hr2s_hi_q, hr2p_q⟩ := beryllium_neutral_ci_exact
  have hr2s_lo := rat_lt_realCast (x := (8.381 : ℝ)) (by norm_num) hr2s_lo_q
  have hr2s_hi := realCast_lt_rat hr2s_hi_q (x := (8.383 : ℝ)) (by norm_num)
  have hr2p : (radMoment beOrb2pCI 2 : ℝ) = 15 / 2 := by rw [hr2p_q]; norm_num
  have hr2core_lo : (0.4646 : ℝ) < beHyll6r2 := by norm_num
  have hr2core_hi : beHyll6r2 < (0.4647 : ℝ) := by norm_num
  set r2_CI : ℝ :=
    beHyll6r2 + 2 * (1 - beNeutralCI_w2p) * (radMoment beOrb2sI 2 : ℝ) +
      2 * beNeutralCI_w2p * (radMoment beOrb2pCI 2 : ℝ)
  have hr2CI_lo : (17.05 : ℝ) < r2_CI := by
    dsimp only [r2_CI]; rw [hr2p]; nlinarith only [hr2core_lo, hw_lo, hw_hi, hr2s_lo]
  have hr2CI_hi : r2_CI < (17.07 : ℝ) := by
    dsimp only [r2_CI]; rw [hr2p]; nlinarith only [hr2core_hi, hw_lo, hw_hi, hr2s_hi]
  set pref : ℝ := beNA * beMu0 * beE ^ 2 * beA0 ^ 2 / (6 * beMe)
  have hpref_lo : (9.952e-12 : ℝ) < pref := by norm_num [pref]
  have hpref_hi : pref < (9.953e-12 : ℝ) := by norm_num [pref]
  have hpi_lo : (3.1415 : ℝ) < π := pi_gt_d4
  have hpi_hi : π < (3.1416 : ℝ) := pi_lt_d4
  have hpi_pos : (0 : ℝ) < 4 * π := by linarith
  have h1 : (-4.63e-12 : ℝ) < -pref * beHyll6r2 := by nlinarith only [hpref_hi, hr2core_hi]
  have h2 : -pref * beHyll6r2 < (-4.62e-12 : ℝ) := by nlinarith only [hpref_lo, hr2core_lo]
  have h3 : (-1.701e-10 : ℝ) < -pref * r2_CI := by nlinarith only [hpref_hi, hr2CI_hi]
  have h4 : -pref * r2_CI < (-1.695e-10 : ℝ) := by nlinarith only [hpref_lo, hr2CI_lo]
  refine ⟨h1, h2, ?_, ?_, by linarith only [hr2CI_lo], by linarith only [hr2CI_hi],
    by linarith only [h3], by linarith only [h4], ?_, ?_⟩
  · rw [lt_div_iff₀ hpi_pos]; linarith only [h1, hpi_lo]
  · rw [div_lt_iff₀ hpi_pos]; linarith only [h2, hpi_hi]
  · rw [lt_div_iff₀ hpi_pos]; linarith only [h3, hpi_lo]
  · rw [div_lt_iff₀ hpi_pos]; linarith only [h4, hpi_hi]

/-! ### 2. Three-tier static electric dipole polarizability & `Be–Be` London dispersion -/

/-- Exact two-parameter variational static electric dipole polarizability of the closed `Be²⁺`
core (1-, 3-, and 6-term Hylleraas via `liTwoParamPol`), two-level resonance polarizabilities
of `Be⁺` (DST single-det and correlated) and neutral `Be` (DST CI via `beNeutral_f_ci_nist`
and correlated), `(43/59)⁴` scaling ratio, and the `Be–Be` London dispersion coefficient `C₆`. -/
theorem beryllium_polarizability_and_dispersion_brackets :
    let pol_1 : ℝ := 9 / (59 / 16 : ℝ) ^ 4
    let pol_3 : ℝ := liTwoParamPol beHyll3r2 beHyll3s1 beHyll3b1 beHyll3b2
    let pol_6 : ℝ := liTwoParamPol beHyll6r2 beHyll6s1 beHyll6b1 beHyll6b2
    let pol_Bp_dst : ℝ := beII_f_dst / beII_dE_2p2s ^ 2
    let dE_Bp_nist : ℝ := 31933.13 * beCmToEv / beHa9
    let pol_Bp_corr : ℝ := 0.4980 / dE_Bp_nist ^ 2
    let pol_Be_ci : ℝ := beNeutral_f_ci_nist / beNeutral_dE_nist ^ 2
    let pol_Be_corr : ℝ := 1.375 / beNeutral_dE_nist ^ 2
    let C6_2lev : ℝ := (3 / 4 : ℝ) * beNeutral_dE_nist * pol_Be_corr ^ 2
    let C6_bench : ℝ := (3 / 4 : ℝ) * beNeutral_dE_nist * 37.755 ^ 2
    0.0486 < pol_1 ∧ pol_1 < 0.0488 ∧
      0.0514 < pol_3 ∧ pol_3 < 0.0516 ∧
      0.0527 < pol_6 ∧ pol_6 < 0.0529 ∧
      0.281 < (43 / 59 : ℝ) ^ 4 ∧ (43 / 59 : ℝ) ^ 4 < 0.283 ∧
      25.6 < pol_Bp_dst ∧ pol_Bp_dst < 25.7 ∧
      23.5 < pol_Bp_corr ∧ pol_Bp_corr < 23.6 ∧
      33.1 < pol_Be_ci ∧ pol_Be_ci < 33.4 ∧
      36.5 < pol_Be_corr ∧ pol_Be_corr < 36.6 ∧
      194 < C6_2lev ∧ C6_2lev < 195 ∧
      207 < C6_bench ∧ C6_bench < 208 := by
  dsimp only
  obtain ⟨hdE_lo, hdE_hi, hf_lo, hf_hi⟩ := beII_2p2s_and_f_bounds
  obtain ⟨_, _, hDci_lo, hDci_hi⟩ := beNeutral_dipole_amplitude_bounds
  have hdE_pos : 0 < beII_dE_2p2s ^ 2 := by nlinarith only [hdE_lo]
  have hBp_dst_lo : (25.6 : ℝ) < beII_f_dst / beII_dE_2p2s ^ 2 := by
    rw [lt_div_iff₀ hdE_pos]; nlinarith only [hdE_lo, hdE_hi, hf_lo]
  have hBp_dst_hi : beII_f_dst / beII_dE_2p2s ^ 2 < (25.7 : ℝ) := by
    rw [div_lt_iff₀ hdE_pos]; nlinarith only [hdE_lo, hf_hi]
  have hdEn_lo : (0.19393 : ℝ) < beNeutral_dE_nist := by norm_num [beNeutral_dE_nist]
  have hdEn_hi : beNeutral_dE_nist < (0.19396 : ℝ) := by norm_num [beNeutral_dE_nist]
  have hdEn_pos : 0 < beNeutral_dE_nist := lt_trans (by norm_num) hdEn_lo
  have hpol_ci_eq : beNeutral_f_ci_nist / beNeutral_dE_nist ^ 2 =
      (4 / 3 : ℝ) * beNeutralD_ci ^ 2 / beNeutral_dE_nist := by
    dsimp only [beNeutral_f_ci_nist]; field_simp [hdEn_pos.ne']
  have hBe_ci_lo : (33.1 : ℝ) < beNeutral_f_ci_nist / beNeutral_dE_nist ^ 2 := by
    rw [hpol_ci_eq, lt_div_iff₀ hdEn_pos]; nlinarith only [hDci_lo, hdEn_hi]
  have hBe_ci_hi : beNeutral_f_ci_nist / beNeutral_dE_nist ^ 2 < (33.4 : ℝ) := by
    rw [hpol_ci_eq, div_lt_iff₀ hdEn_pos]; nlinarith only [hDci_lo, hDci_hi, hdEn_lo]
  refine ⟨by norm_num, by norm_num, by norm_num [liTwoParamPol], by norm_num [liTwoParamPol],
    by norm_num [liTwoParamPol], by norm_num [liTwoParamPol], by norm_num, by norm_num,
    hBp_dst_lo, hBp_dst_hi, by norm_num, by norm_num, hBe_ci_lo, hBe_ci_hi,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### 3. Molecular bonding: `Be₂` Pauli asymmetry & `BeH₂` linear rotor -/

/-- `Be₂` core-overlap suppression (`S₁s ∈ (4.2e-6, 4.5e-6)` via `overlap1s`), `2s` valence
overlap (`S₂s ∈ (0.37, 0.39)` via `overlap2s`), closed-shell Pauli antibonding-to-bonding
asymmetry `(1 + S₂s)/(1 - S₂s) > 2.17`, and rigid-rotor constants `B_e(⁹Be₂)` and `B_e(BeH₂)`. -/
theorem beryllium_dimer_and_hydride_brackets :
    let Re_Be2_a0 : ℝ := 2.454e-10 / beA0
    let x_core : ℝ := (59 / 16 : ℝ) * Re_Be2_a0
    let x_val : ℝ := (24 / 25 : ℝ) * Re_Be2_a0
    let S1s : ℝ := overlap1s x_core
    let S2s : ℝ := overlap2s x_val
    let m9_atom : ℝ := 9.01218307 * beUAmu
    let mH_atom : ℝ := 1.00782503 * beUAmu
    let Be_Be2 : ℝ := beHbar / (4 * π * beC * (m9_atom / 2) * (2.454e-10) ^ 2) / 100
    let Be_BeH2 : ℝ := beHbar / (4 * π * beC * (2 * mH_atom * (1.3264e-10) ^ 2)) / 100
    4.637 < Re_Be2_a0 ∧ Re_Be2_a0 < 4.638 ∧
      17.100 < x_core ∧ x_core < 17.101 ∧
      4.451 < x_val ∧ x_val < 4.453 ∧
      4.2e-6 < S1s ∧ S1s < 4.5e-6 ∧
      0.37 < S2s ∧ S2s < 0.39 ∧
      80000 * S1s < S2s ∧
      2.17 < (1 + S2s) / (1 - S2s) ∧
      0.620 < Be_Be2 ∧ Be_Be2 < 0.622 ∧
      4.75 < Be_BeH2 ∧ Be_BeH2 < 4.76 := by
  dsimp only
  set Re_a0 : ℝ := 2.454e-10 / beA0
  set xc : ℝ := (59 / 16 : ℝ) * Re_a0
  set xv : ℝ := (24 / 25 : ℝ) * Re_a0
  have hRe_lo : (4.637 : ℝ) < Re_a0 := by norm_num [Re_a0]
  have hRe_hi : Re_a0 < (4.638 : ℝ) := by norm_num [Re_a0]
  have hxc_lo : (17.100 : ℝ) < xc := by norm_num [xc, Re_a0]
  have hxc_hi : xc < (17.101 : ℝ) := by norm_num [xc, Re_a0]
  have hxv_lo : (4.451 : ℝ) < xv := by norm_num [xv, Re_a0]
  have hxv_hi : xv < (4.453 : ℝ) := by norm_num [xv, Re_a0]
  have hexp01_lo : (1.105 : ℝ) < Real.exp (0.100 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.100) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have hexp01_hi : Real.exp (0.101 : ℝ) < (1.107 : ℝ) := by
    have h := Real.exp_bound (x := (0.101 : ℝ)) (n := 4) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num at h1; linarith
  have hexp_xc_lo : (2.66e7 : ℝ) < Real.exp xc :=
    lt_exp_of_decomp 17 (by linarith) (by norm_num) hexp01_lo (by norm_num)
  have hexp_xc_hi : Real.exp xc < (2.68e7 : ℝ) :=
    exp_lt_of_decomp 17 (by linarith) hexp01_hi (by norm_num)
  have hexp45_lo : (1.569 : ℝ) < Real.exp (0.451 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.451) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have hexp45_hi : Real.exp (0.453 : ℝ) < (1.574 : ℝ) := by
    have h := Real.exp_bound (x := (0.453 : ℝ)) (n := 6) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num at h1; linarith
  have hexp_xv_lo : (85.6 : ℝ) < Real.exp xv :=
    lt_exp_of_decomp 4 (by linarith) (by norm_num) hexp45_lo (by norm_num)
  have hexp_xv_hi : Real.exp xv < (86.0 : ℝ) :=
    exp_lt_of_decomp 4 (by linarith) hexp45_hi (by norm_num)
  have hS1s_lo : (4.2e-6 : ℝ) < overlap1s xc := by
    unfold overlap1s
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos xc)]
    have hnum : (115.5 : ℝ) < 1 + xc + xc ^ 2 / 3 := by nlinarith
    nlinarith
  have hS1s_hi : overlap1s xc < (4.5e-6 : ℝ) := by
    unfold overlap1s
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos xc)]
    have hnum : 1 + xc + xc ^ 2 / 3 < (115.7 : ℝ) := by nlinarith
    nlinarith
  have hS2s_lo : (0.37 : ℝ) < overlap2s xv := by
    unfold overlap2s
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos xv)]
    have hsq : (4.451 : ℝ) ^ 2 < xv ^ 2 := by nlinarith
    have hcu : (4.451 : ℝ) ^ 3 < xv ^ 3 := by nlinarith
    have h4 : (4.451 : ℝ) ^ 4 < xv ^ 4 := by nlinarith
    have hnum : (32.7 : ℝ) < 1 + xv + (4 / 9 : ℝ) * xv ^ 2 + (1 / 9 : ℝ) * xv ^ 3 +
        (1 / 45 : ℝ) * xv ^ 4 := by linarith
    nlinarith
  have hS2s_hi : overlap2s xv < (0.39 : ℝ) := by
    unfold overlap2s
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos xv)]
    have hsq : xv ^ 2 < (4.453 : ℝ) ^ 2 := by nlinarith
    have hcu : xv ^ 3 < (4.453 : ℝ) ^ 3 := by nlinarith
    have h4 : xv ^ 4 < (4.453 : ℝ) ^ 4 := by nlinarith
    have hnum : 1 + xv + (4 / 9 : ℝ) * xv ^ 2 + (1 / 9 : ℝ) * xv ^ 3 +
        (1 / 45 : ℝ) * xv ^ 4 < (32.9 : ℝ) := by linarith
    nlinarith
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have hden1 : 0 < 4 * π * beC * (9.01218307 * beUAmu / 2) * (2.454e-10) ^ 2 := by positivity
  have hden2 : 0 < 4 * π * beC * (2 * (1.00782503 * beUAmu) * (1.3264e-10) ^ 2) := by positivity
  refine ⟨hRe_lo, hRe_hi, hxc_lo, hxc_hi, hxv_lo, hxv_hi, hS1s_lo, hS1s_hi, hS2s_lo, hS2s_hi,
    lt_trans (lt_trans (mul_lt_mul_of_pos_left hS1s_hi (by norm_num : (0 : ℝ) < 80000)) (by norm_num)) hS2s_lo,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (sub_pos.mpr (lt_trans hS2s_hi (by norm_num)))]
    linarith only [hS2s_lo]
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hden1]; nlinarith only [hpi_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hden1]; nlinarith only [hpi_lo]
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hden2]; nlinarith only [hpi_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hden2]; nlinarith only [hpi_lo]

/-! ### 4. Zero-parameter HCP metallic beryllium cohesion, Fermi sea, and 12-level hierarchy -/

noncomputable abbrev beMetalRcSq : ℝ := 2 * beHyll6r2
noncomputable abbrev beMetalKinCoeff : ℝ := (3 / 10 : ℝ) * (9 * π / 4) ^ ((2 : ℝ) / 3)
noncomputable abbrev beMetalExMadCoeff : ℝ :=
  (3 / (4 * π)) * (9 * π / 4) ^ ((1 : ℝ) / 3) + (1.79168 : ℝ) * (2 : ℝ) ^ ((2 : ℝ) / 3) / 2

noncomputable def beMetalEnergy (rs : ℝ) : ℝ :=
  beMetalKinCoeff / rs ^ 2 - beMetalExMadCoeff / rs +
    (3 / 2 : ℝ) * beMetalRcSq / rs ^ 3 - 0.44 / (rs + 7.8)

noncomputable def beMetalDeriv (rs : ℝ) : ℝ :=
  -2 * beMetalKinCoeff / rs ^ 3 + beMetalExMadCoeff / rs ^ 2 -
    (9 / 2 : ℝ) * beMetalRcSq / rs ^ 4 + 0.44 / (rs + 7.8) ^ 2

noncomputable def beMetalDeriv2 (rs : ℝ) : ℝ :=
  6 * beMetalKinCoeff / rs ^ 4 - 2 * beMetalExMadCoeff / rs ^ 3 +
    18 * beMetalRcSq / rs ^ 5 - 0.88 / (rs + 7.8) ^ 3

private lemma hasDerivAt_const_div_shift_pow {c s rs : ℝ} (n : ℕ) (h : rs + s ≠ 0) :
    HasDerivAt (fun x : ℝ => c / (x + s) ^ n) (-(n : ℝ) * c / (rs + s) ^ (n + 1)) rs := by
  have hb : HasDerivAt (fun x : ℝ => (x + s) ^ n) ((n : ℝ) * (rs + s) ^ (n - 1)) rs := by
    have h1 := ((hasDerivAt_id rs).add_const s).pow n
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
      simp only [Pi.pow_apply, id_eq]) |>.congr_deriv ?_
    simp only [id_eq, mul_one]
  have hinv := (hb.inv (pow_ne_zero n h)).const_mul c
  refine hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
      simp only [Pi.inv_apply, div_eq_mul_inv]) |>.congr_deriv ?_
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    field_simp [h]
    ring

lemma beMetalEnergy_hasDerivAt {rs : ℝ} (hrs : 0 < rs) :
    HasDerivAt beMetalEnergy (beMetalDeriv rs) rs := by
  have h0 : rs + 0 ≠ 0 := by linarith
  have h78 : rs + 7.8 ≠ 0 := by linarith
  have h1 := hasDerivAt_const_div_shift_pow (c := beMetalKinCoeff) (s := 0) (rs := rs) 2 h0
  have h2 := hasDerivAt_const_div_shift_pow (c := beMetalExMadCoeff) (s := 0) (rs := rs) 1 h0
  have h3 := hasDerivAt_const_div_shift_pow (c := (3 / 2 : ℝ) * beMetalRcSq) (s := 0) (rs := rs) 3 h0
  have h4 := hasDerivAt_const_div_shift_pow (c := (0.44 : ℝ)) (s := 7.8) (rs := rs) 1 h78
  refine (((h1.sub h2).add h3).sub h4).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by unfold beMetalEnergy; simp) |>.congr_deriv ?_
  unfold beMetalDeriv
  simp only [add_zero, Nat.cast_ofNat, Nat.cast_one, Nat.reduceAdd]
  ring

lemma beMetalDeriv_hasDerivAt {rs : ℝ} (hrs : 0 < rs) :
    HasDerivAt beMetalDeriv (beMetalDeriv2 rs) rs := by
  have h0 : rs + 0 ≠ 0 := by linarith
  have h78 : rs + 7.8 ≠ 0 := by linarith
  have h1 := hasDerivAt_const_div_shift_pow (c := -2 * beMetalKinCoeff) (s := 0) (rs := rs) 3 h0
  have h2 := hasDerivAt_const_div_shift_pow (c := beMetalExMadCoeff) (s := 0) (rs := rs) 2 h0
  have h3 := hasDerivAt_const_div_shift_pow (c := (9 / 2 : ℝ) * beMetalRcSq) (s := 0) (rs := rs) 4 h0
  have h4 := hasDerivAt_const_div_shift_pow (c := (0.44 : ℝ)) (s := 7.8) (rs := rs) 2 h78
  refine (((h1.add h2).sub h3).add h4).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by unfold beMetalDeriv; simp) |>.congr_deriv ?_
  unfold beMetalDeriv2
  simp only [add_zero, Nat.cast_ofNat, Nat.reduceAdd]
  ring

lemma beMetal_coeff_brackets :
    (0.9292 : ℝ) < beMetalRcSq ∧ beMetalRcSq < 0.9294 ∧
      (1.1049 : ℝ) < beMetalKinCoeff ∧ beMetalKinCoeff < 1.1050 ∧
      (1.8801 : ℝ) < beMetalExMadCoeff ∧ beMetalExMadCoeff < 1.8803 := by
  obtain ⟨_, _, hkin_lo, hkin_hi, _⟩ := liMetal_coeff_brackets
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have h9pi_pos : 0 < 9 * π / 4 := by positivity
  have hc1_lo : (1.9191 : ℝ) < (9 * π / 4) ^ ((1 : ℝ) / 3) := by
    have h1 : ((1.9191 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) < (9 * π / 4) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow (by positivity) (by nlinarith only [hpi_lo]) (by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h1
  have hc1_hi : (9 * π / 4) ^ ((1 : ℝ) / 3) < (1.9192 : ℝ) := by
    have h1 : (9 * π / 4) ^ ((1 : ℝ) / 3) < ((1.9192 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow h9pi_pos.le (by nlinarith only [hpi_hi]) (by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h1
  have h2_lo : (1.5874 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    have h1 : ((1.5874 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) < ((2 : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 3) = (2 : ℝ) / 3 by norm_num] at h1
    exact h1
  have h2_hi : (2 : ℝ) ^ ((2 : ℝ) / 3) < (1.58741 : ℝ) := by
    have h1 : ((2 : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) < ((1.58741 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 3) = (2 : ℝ) / 3 by norm_num] at h1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h1
    exact h1
  have hex_lo : (0.4581 : ℝ) < (3 / (4 * π)) * (9 * π / 4) ^ ((1 : ℝ) / 3) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * π)]
    nlinarith only [hc1_lo, hpi_hi]
  have hex_hi : (3 / (4 * π)) * (9 * π / 4) ^ ((1 : ℝ) / 3) < (0.45820 : ℝ) := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * π)]
    nlinarith only [hc1_hi, hpi_lo]
  refine ⟨by norm_num, by norm_num, hkin_lo, hkin_hi, ?_, ?_⟩
  · unfold beMetalExMadCoeff; linarith only [hex_lo, h2_lo]
  · unfold beMetalExMadCoeff; linarith only [hex_hi, h2_hi]

/-- First-principles divalent HCP metallic beryllium equilibrium from the certified `Be²⁺`
core rms diameter `r_c = 2 r_rms(Be²⁺)`: unique strictly convex minimum `r_s* ∈ (2.17, 2.18) a₀`,
deriving positive cohesion `E_coh* ∈ (1.81, 1.85) eV/atom`, a seven-fold bulk-modulus jump to
`B₀* ∈ (96, 101) GPa`, ideal-HCP lattice constant `a_HCP* ∈ (2.61, 2.64) Å`
(`(a_HCP*)³ = (8 √2 π / 3) (r_s* a₀)³`), and equilibrium Fermi energy `E_F* ∈ (10.5, 10.7) eV`. -/
theorem beryllium_hcp_metallic_cohesion_equilibrium :
    let GPa_au : ℝ := (beHaJ / beA0 ^ 3) / 1e9
    let I1_plus_I2_eV : ℝ := 9.32270 + 18.21114
    ∃! rs : ℝ, rs ∈ Set.Icc (2.17 : ℝ) 2.18 ∧ beMetalDeriv rs = 0 ∧
      0 < beMetalDeriv2 rs ∧
      1.81 < (-I1_plus_I2_eV) - 2 * beMetalEnergy rs * beHa9 ∧
      (-I1_plus_I2_eV) - 2 * beMetalEnergy rs * beHa9 < 1.85 ∧
      96.0 < (beMetalDeriv2 rs / (12 * π * rs)) * GPa_au ∧
      (beMetalDeriv2 rs / (12 * π * rs)) * GPa_au < 101.0 ∧
      (2.61 : ℝ) ^ 3 < (8 * √2 * π / 3) * (rs * (beA0 * 1e10)) ^ 3 ∧
      (8 * √2 * π / 3) * (rs * (beA0 * 1e10)) ^ 3 < (2.64 : ℝ) ^ 3 ∧
      10.5 < ((5 / 3 : ℝ) * beMetalKinCoeff / rs ^ 2) * beHa9 ∧
      ((5 / 3 : ℝ) * beMetalKinCoeff / rs ^ 2) * beHa9 < 10.7 := by
  dsimp only
  obtain ⟨hrc_lo, hrc_hi, hkin_lo, hkin_hi, hem_lo, hem_hi⟩ := beMetal_coeff_brackets
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have hd2_bounds : ∀ rs ∈ Set.Icc (2.17 : ℝ) 2.18,
      (0.2692 : ℝ) < beMetalDeriv2 rs ∧ beMetalDeriv2 rs < 0.2791 := by
    intro rs ⟨hlo, hhi⟩
    unfold beMetalDeriv2
    have hrs_pos : 0 < rs := by linarith only [hlo]
    have h78_pos : 0 < rs + 7.8 := by linarith only [hlo]
    have ht4_lo : (0.00088 : ℝ) < 0.88 / (rs + 7.8) ^ 3 := by
      rw [lt_div_iff₀ (pow_pos h78_pos 3)]
      have hpow : (rs + 7.8) ^ 3 ≤ (2.18 + 7.8 : ℝ) ^ 3 := pow_le_pow_left₀ h78_pos.le (by linarith only [hhi]) 3
      linarith only [hpow, show (0.00088 : ℝ) * (2.18 + 7.8) ^ 3 < 0.88 by norm_num]
    have ht4_hi : 0.88 / (rs + 7.8) ^ 3 < (0.00090 : ℝ) := by
      rw [div_lt_iff₀ (pow_pos h78_pos 3)]
      have hpow : (2.17 + 7.8 : ℝ) ^ 3 ≤ (rs + 7.8) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith only [hlo]) 3
      linarith only [hpow, show (0.88 : ℝ) < 0.00090 * (2.17 + 7.8) ^ 3 by norm_num]
    have hnum_lo : (13.30 : ℝ) <
        6 * beMetalKinCoeff * rs - 2 * beMetalExMadCoeff * rs ^ 2 + 18 * beMetalRcSq := by
      nlinarith only [hlo, hhi, hkin_lo, hem_hi, hrc_lo]
    have hnum_hi :
        6 * beMetalKinCoeff * rs - 2 * beMetalExMadCoeff * rs ^ 2 + 18 * beMetalRcSq < (13.42 : ℝ) := by
      nlinarith only [hlo, hhi, hkin_hi, hem_lo, hrc_hi]
    have hpow_hi : rs ^ 5 ≤ (2.18 : ℝ) ^ 5 := pow_le_pow_left₀ hrs_pos.le hhi 5
    have hpow_lo : (2.17 : ℝ) ^ 5 ≤ rs ^ 5 := pow_le_pow_left₀ (by norm_num) hlo 5
    have hfrac_lo : (0.2701 : ℝ) <
        (6 * beMetalKinCoeff * rs - 2 * beMetalExMadCoeff * rs ^ 2 + 18 * beMetalRcSq) / rs ^ 5 := by
      rw [lt_div_iff₀ (pow_pos hrs_pos 5)]
      have hc : (0.2701 : ℝ) * (2.18 : ℝ) ^ 5 < 13.30 := by norm_num
      nlinarith only [hnum_lo, hpow_hi, hc]
    have hfrac_hi :
        (6 * beMetalKinCoeff * rs - 2 * beMetalExMadCoeff * rs ^ 2 + 18 * beMetalRcSq) / rs ^ 5 <
          (0.2799 : ℝ) := by
      rw [div_lt_iff₀ (pow_pos hrs_pos 5)]
      have hc : (13.42 : ℝ) < 0.2799 * (2.17 : ℝ) ^ 5 := by norm_num
      nlinarith only [hnum_hi, hpow_lo, hc]
    have heq : 6 * beMetalKinCoeff / rs ^ 4 - 2 * beMetalExMadCoeff / rs ^ 3 +
        18 * beMetalRcSq / rs ^ 5 - 0.88 / (rs + 7.8) ^ 3 =
        (6 * beMetalKinCoeff * rs - 2 * beMetalExMadCoeff * rs ^ 2 + 18 * beMetalRcSq) / rs ^ 5 -
          0.88 / (rs + 7.8) ^ 3 := by field_simp [hrs_pos.ne']
    rw [heq]; exact ⟨by linarith only [hfrac_lo, ht4_hi], by linarith only [hfrac_hi, ht4_lo]⟩
  have hd_lo : beMetalDeriv 2.17 < 0 := by
    unfold beMetalDeriv
    have h1 : (-2 : ℝ) * beMetalKinCoeff / 2.17 ^ 3 < -2 * 1.1049 / 2.17 ^ 3 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith only [hkin_lo]
    have h2 : beMetalExMadCoeff / 2.17 ^ 2 < 1.8803 / 2.17 ^ 2 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith only [hem_hi]
    have h3 : (9 / 2 : ℝ) * 0.9292 / 2.17 ^ 4 < (9 / 2 : ℝ) * beMetalRcSq / 2.17 ^ 4 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith only [hrc_lo]
    have hnum : (-2 * 1.1049 / 2.17 ^ 3 + 1.8803 / 2.17 ^ 2 -
        (9 / 2) * 0.9292 / 2.17 ^ 4 + 0.44 / (2.17 + 7.8) ^ 2 : ℝ) < 0 := by norm_num
    linarith only [h1, h2, h3, hnum]
  have hd_hi : 0 < beMetalDeriv 2.18 := by
    unfold beMetalDeriv
    have h1 : (-2 : ℝ) * 1.1050 / 2.18 ^ 3 < -2 * beMetalKinCoeff / 2.18 ^ 3 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith only [hkin_hi]
    have h2 : (1.8801 : ℝ) / 2.18 ^ 2 < beMetalExMadCoeff / 2.18 ^ 2 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith only [hem_lo]
    have h3 : (9 / 2 : ℝ) * beMetalRcSq / 2.18 ^ 4 < (9 / 2 : ℝ) * 0.9294 / 2.18 ^ 4 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith only [hrc_hi]
    have hnum : (0 : ℝ) < -2 * 1.1050 / 2.18 ^ 3 + 1.8801 / 2.18 ^ 2 -
        (9 / 2) * 0.9294 / 2.18 ^ 4 + 0.44 / (2.18 + 7.8) ^ 2 := by norm_num
    linarith only [h1, h2, h3, hnum]
  have hcont : ContinuousOn beMetalDeriv (Set.Icc (2.17 : ℝ) 2.18) :=
    fun x hx => (beMetalDeriv_hasDerivAt (rs := x) (by linarith only [hx.1])).continuousAt.continuousWithinAt
  have hstrict : StrictMonoOn beMetalDeriv (Set.Icc (2.17 : ℝ) 2.18) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
    intro x hx; rw [interior_Icc] at hx
    rw [(beMetalDeriv_hasDerivAt (rs := x) (by linarith only [hx.1])).deriv]
    exact lt_trans (by norm_num) (hd2_bounds x ⟨hx.1.le, hx.2.le⟩).1
  obtain ⟨rs, hrs_mem, hrs_zero⟩ :=
    intermediate_value_Icc (by norm_num : (2.17 : ℝ) ≤ 2.18) hcont ⟨hd_lo.le, hd_hi.le⟩
  have hE_bounds : (-0.5398 : ℝ) < beMetalEnergy rs ∧ beMetalEnergy rs < -0.5393 := by
    obtain ⟨hlo, hhi⟩ := hrs_mem
    have hrs_pos : 0 < rs := by linarith only [hlo]
    have h78_pos : 0 < rs + 7.8 := by linarith only [hlo]
    unfold beMetalEnergy
    have heq : beMetalKinCoeff / rs ^ 2 - beMetalExMadCoeff / rs +
        3 / 2 * beMetalRcSq / rs ^ 3 - 0.44 / (rs + 7.8) =
        (beMetalKinCoeff * rs - beMetalExMadCoeff * rs ^ 2 + 3 / 2 * beMetalRcSq) / rs ^ 3 -
          0.44 / (rs + 7.8) := by field_simp [hrs_pos.ne']
    rw [heq]
    set d : ℝ := rs - 2.175
    have hd_lo' : (-0.005 : ℝ) ≤ d := by dsimp only [d]; linarith only [hlo]
    have hd_hi' : d ≤ (0.005 : ℝ) := by dsimp only [d]; linarith only [hhi]
    have hd2_lo : (0 : ℝ) ≤ d ^ 2 := sq_nonneg d
    have hd2_hi : d ^ 2 ≤ (0.000025 : ℝ) := by nlinarith only [hd_lo', hd_hi']
    have hd3_lo : (-0.000000125 : ℝ) ≤ d ^ 3 := by nlinarith only [hd_lo', hd2_lo, hd2_hi]
    have hd3_hi : d ^ 3 ≤ (0.000000125 : ℝ) := by nlinarith only [hd_hi', hd2_lo, hd2_hi]
    have hrs_eq : rs = 2.175 + d := by dsimp only [d]; ring
    have hpoly_lo : (-0.4956 : ℝ) * rs ^ 3 <
        beMetalKinCoeff * rs - beMetalExMadCoeff * rs ^ 2 + 3 / 2 * beMetalRcSq := by
      have hsub : 1.1049 * rs - 1.8803 * rs ^ 2 + 3 / 2 * 0.9292 <
          beMetalKinCoeff * rs - beMetalExMadCoeff * rs ^ 2 + 3 / 2 * beMetalRcSq := by
        nlinarith only [hrs_pos, hkin_lo, hem_hi, hrc_lo]
      have hcub : (-0.4956 : ℝ) * (2.175 + d) ^ 3 <
          1.1049 * (2.175 + d) - 1.8803 * (2.175 + d) ^ 2 + 3 / 2 * 0.9292 := by
        have hlin : (0.4956 : ℝ) * (2.175 + d) ^ 3 + 1.1049 * (2.175 + d) -
            1.8803 * (2.175 + d) ^ 2 + 3 / 2 * 0.9292 =
            0.4956 * d ^ 3 + (0.4956 * 6.525 - 1.8803) * d ^ 2 +
            (0.4956 * 14.191875 + 1.1049 - 1.8803 * 4.35) * d +
            (0.4956 * 2.175 ^ 3 + 1.1049 * 2.175 - 1.8803 * 2.175 ^ 2 + 3 / 2 * 0.9292) := by ring
        linarith only [hlin, hd_lo', hd_hi', hd2_lo, hd2_hi, hd3_lo, hd3_hi]
      rw [← hrs_eq] at hcub; linarith only [hsub, hcub]
    have hpoly_hi :
        beMetalKinCoeff * rs - beMetalExMadCoeff * rs ^ 2 + 3 / 2 * beMetalRcSq <
          (-0.49525 : ℝ) * rs ^ 3 := by
      have hsub : beMetalKinCoeff * rs - beMetalExMadCoeff * rs ^ 2 + 3 / 2 * beMetalRcSq <
          1.1050 * rs - 1.8801 * rs ^ 2 + 3 / 2 * 0.9294 := by
        nlinarith only [hrs_pos, hkin_hi, hem_lo, hrc_hi]
      have hcub : 1.1050 * (2.175 + d) - 1.8801 * (2.175 + d) ^ 2 + 3 / 2 * 0.9294 <
          (-0.49525 : ℝ) * (2.175 + d) ^ 3 := by
        have hlin : (0.49525 : ℝ) * (2.175 + d) ^ 3 + 1.1050 * (2.175 + d) -
            1.8801 * (2.175 + d) ^ 2 + 3 / 2 * 0.9294 =
            0.49525 * d ^ 3 + (0.49525 * 6.525 - 1.8801) * d ^ 2 +
            (0.49525 * 14.191875 + 1.1050 - 1.8801 * 4.35) * d +
            (0.49525 * 2.175 ^ 3 + 1.1050 * 2.175 - 1.8801 * 2.175 ^ 2 + 3 / 2 * 0.9294) := by ring
        linarith only [hlin, hd_lo', hd_hi', hd2_lo, hd2_hi, hd3_lo, hd3_hi]
      rw [← hrs_eq] at hcub; linarith only [hsub, hcub]
    have hdiv_lo : (-0.4956 : ℝ) <
        (beMetalKinCoeff * rs - beMetalExMadCoeff * rs ^ 2 + 3 / 2 * beMetalRcSq) / rs ^ 3 := by
      rw [lt_div_iff₀ (pow_pos hrs_pos 3)]; linarith only [hpoly_lo]
    have hdiv_hi :
        (beMetalKinCoeff * rs - beMetalExMadCoeff * rs ^ 2 + 3 / 2 * beMetalRcSq) / rs ^ 3 <
          (-0.49525 : ℝ) := by
      rw [div_lt_iff₀ (pow_pos hrs_pos 3)]; linarith only [hpoly_hi]
    have hwig_lo : (0.04408 : ℝ) < 0.44 / (rs + 7.8) := by rw [lt_div_iff₀ h78_pos]; linarith only [hhi]
    have hwig_hi : 0.44 / (rs + 7.8) < (0.04415 : ℝ) := by rw [div_lt_iff₀ h78_pos]; linarith only [hlo]
    exact ⟨by linarith only [hdiv_lo, hwig_hi], by linarith only [hdiv_hi, hwig_lo]⟩
  obtain ⟨hHa_lo, hHa_hi⟩ := beHa9_bounds
  set GPa_val : ℝ := (beHaJ / beA0 ^ 3) / 1e9
  have hGPa_lo : (29420 : ℝ) < GPa_val := by norm_num [GPa_val]
  have hGPa_hi : GPa_val < (29422 : ℝ) := by norm_num [GPa_val]
  have hd2 := hd2_bounds rs hrs_mem
  have hrs_lo := hrs_mem.1
  have hrs_hi := hrs_mem.2
  have hdenB : 0 < 12 * π * rs := by positivity
  have hBfrac_lo : (0.003275 : ℝ) < beMetalDeriv2 rs / (12 * π * rs) := by
    rw [lt_div_iff₀ hdenB]
    have h1 : 12 * π * rs < 12 * 3.14160 * 2.18 := by nlinarith only [hpi_hi, hrs_lo, hrs_hi]
    nlinarith only [hd2.1, h1]
  have hBfrac_hi : beMetalDeriv2 rs / (12 * π * rs) < (0.00342 : ℝ) := by
    rw [div_lt_iff₀ hdenB]
    have h1 : 12 * 3.14159 * 2.17 < 12 * π * rs := by nlinarith only [hpi_lo, hrs_lo, hrs_hi]
    nlinarith only [hd2.2, h1]
  have hsq2_lo : (1.4142 : ℝ) < √2 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hsq2_hi : √2 < (1.4143 : ℝ) := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have ha0_lo : (0.52917 : ℝ) < beA0 * 1e10 := liA0_A_bounds.1
  have ha0_hi : beA0 * 1e10 < (0.52918 : ℝ) := liA0_A_bounds.2
  have hgeom_lo : (11.84 : ℝ) < 8 * √2 * π / 3 := by nlinarith only [hsq2_lo, hpi_lo]
  have hgeom_hi : 8 * √2 * π / 3 < (11.86 : ℝ) := by nlinarith only [hsq2_lo, hsq2_hi, hpi_lo, hpi_hi]
  have hprod_lo : (2.17 * 0.52917 : ℝ) < rs * (beA0 * 1e10) := by nlinarith only [hrs_lo, ha0_lo]
  have hprod_hi : rs * (beA0 * 1e10) < (2.18 * 0.52918 : ℝ) := by nlinarith only [hrs_lo, hrs_hi, ha0_lo, ha0_hi]
  have hprod3_lo : (2.17 * 0.52917 : ℝ) ^ 3 < (rs * (beA0 * 1e10)) ^ 3 :=
    pow_lt_pow_left₀ hprod_lo (by norm_num) (by norm_num)
  have hprod3_hi : (rs * (beA0 * 1e10)) ^ 3 < (2.18 * 0.52918 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hprod_hi (by linarith only [hprod_lo]) (by norm_num)
  have haHCP3_lo : (2.61 : ℝ) ^ 3 < (8 * √2 * π / 3) * (rs * (beA0 * 1e10)) ^ 3 :=
    lt_trans (by norm_num) (mul_lt_mul'' hgeom_lo hprod3_lo (by positivity) (by positivity))
  have haHCP3_hi : (8 * √2 * π / 3) * (rs * (beA0 * 1e10)) ^ 3 < (2.64 : ℝ) ^ 3 :=
    lt_trans (mul_lt_mul'' hgeom_hi hprod3_hi (by linarith only [hgeom_lo]) (by linarith only [hprod3_lo, show (0 : ℝ) < (2.17 * 0.52917 : ℝ) ^ 3 by norm_num])) (by norm_num)
  have hEF_lo : (0.387 : ℝ) < (5 / 3 : ℝ) * beMetalKinCoeff / rs ^ 2 := by
    rw [lt_div_iff₀ (by nlinarith only [hrs_lo] : (0 : ℝ) < rs ^ 2)]
    nlinarith only [hkin_lo, hrs_lo, hrs_hi]
  have hEF_hi : (5 / 3 : ℝ) * beMetalKinCoeff / rs ^ 2 < (0.392 : ℝ) := by
    rw [div_lt_iff₀ (by nlinarith only [hrs_lo] : (0 : ℝ) < rs ^ 2)]
    nlinarith only [hkin_hi, hrs_lo, hrs_hi]
  refine ⟨rs, ⟨hrs_mem, hrs_zero, lt_trans (by norm_num) hd2.1,
    by nlinarith only [hE_bounds.2, hHa_lo, hHa_hi],
    by nlinarith only [hE_bounds.1, hHa_lo, hHa_hi],
    by nlinarith only [hBfrac_lo, hGPa_lo],
    by nlinarith only [hBfrac_hi, hGPa_hi],
    haHCP3_lo, haHCP3_hi,
    by nlinarith only [hEF_lo, hHa_lo],
    by nlinarith only [hEF_hi, hHa_hi]⟩, ?_⟩
  intro rs' ⟨hrs'_mem, hrs'_zero, _⟩
  exact hstrict.injOn hrs'_mem hrs_mem (by rw [hrs'_zero, hrs_zero])

/-- Room-temperature HCP metallic beryllium free-electron Fermi sea (`n_e`, `ρ`, `r_s`, `k_F`,
`E_F`, `T_F`, `χ_P` computed directly from `n_e` and `k_F³`) and the strict 12-level energy
hierarchy spanning six orders of magnitude (using Merritt et al.'s measured fundamental
vibrational interval `ΔG_{1/2}(Be₂) = 222.6 cm⁻¹ ≈ 27.6 meV`). -/
theorem beryllium_hcp_fermi_sea_and_energy_hierarchy :
    let a_m : ℝ := 2.2858e-10
    let c_m : ℝ := 3.5842e-10
    let n_atom : ℝ := 2 / ((√3 / 2) * a_m ^ 2 * c_m)
    let n_e : ℝ := 2 * n_atom
    let rho : ℝ := n_atom * (9.01218307 * beUAmu)
    let kF3 : ℝ := 3 * π ^ 2 * n_e
    let E_rot : ℝ := 2 * 0.609 * beCmToEv
    let E_vib : ℝ := 222.6 * beCmToEv
    let E_D0 : ℝ := 807.4 * beCmToEv
    let E_Debye : ℝ := beKB * 1440 / beE
    let E_melt : ℝ := beKB * 1560 / beE
    let E_boil : ℝ := beKB * 2742 / beE
    2.46e29 < n_e ∧ n_e < 2.47e29 ∧
      1844 < rho ∧ rho < 1847 ∧
      (1.868 * beA0) ^ 3 < 3 / (4 * π * n_e) ∧ 3 / (4 * π * n_e) < (1.871 * beA0) ^ 3 ∧
      (1.939e10 : ℝ) ^ 3 < kF3 ∧ kF3 < (1.941e10 : ℝ) ^ 3 ∧
      (14.32 : ℝ) ^ 3 < (beHbar ^ 2 / (2 * beMe * beE)) ^ 3 * kF3 ^ 2 ∧
      (beHbar ^ 2 / (2 * beMe * beE)) ^ 3 * kF3 ^ 2 < (14.36 : ℝ) ^ 3 ∧
      (1.66e5 : ℝ) ^ 3 < (beHbar ^ 2 / (2 * beMe * beKB)) ^ 3 * kF3 ^ 2 ∧
      (beHbar ^ 2 / (2 * beMe * beKB)) ^ 3 * kF3 ^ 2 < (1.67e5 : ℝ) ^ 3 ∧
      (1.73e-5 : ℝ) ^ 3 < (beMu0 * beMuB ^ 2 * 3 * beMe / beHbar ^ 2) ^ 3 * (n_e ^ 3 / kF3 ^ 2) ∧
      (beMu0 * beMuB ^ 2 * 3 * beMe / beHbar ^ 2) ^ 3 * (n_e ^ 3 / kF3 ^ 2) < (1.75e-5 : ℝ) ^ 3 ∧
      E_rot < E_vib ∧ E_vib < E_D0 ∧ E_D0 < E_Debye ∧ E_Debye < E_melt ∧ E_melt < E_boil ∧
      E_boil < 3.32 ∧ (3.32 : ℝ) < 9.3227 ∧ (9.3227 : ℝ) < 14.34 ∧
      (14.34 : ℝ) < 18.211 ∧ (18.211 : ℝ) < 153.896 ∧ (153.896 : ℝ) < 217.719 := by
  dsimp only
  have hsq3_lo : (1.7320 : ℝ) < √3 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hsq3_hi : √3 < (1.7321 : ℝ) := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have hpi2_lo : (9.86958 : ℝ) < π ^ 2 := by nlinarith only [hpi_lo]
  have hpi2_hi : π ^ 2 < (9.86966 : ℝ) := by nlinarith only [hpi_lo, hpi_hi]
  have hvol_pos : (0 : ℝ) < (√3 / 2) * (2.2858e-10) ^ 2 * 3.5842e-10 := by positivity
  set n_atom : ℝ := 2 / ((√3 / 2) * (2.2858e-10) ^ 2 * 3.5842e-10)
  have hna_lo : (1.2330e29 : ℝ) < n_atom := by
    dsimp only [n_atom]; rw [lt_div_iff₀ hvol_pos]; nlinarith only [hsq3_hi]
  have hna_hi : n_atom < (1.2334e29 : ℝ) := by
    dsimp only [n_atom]; rw [div_lt_iff₀ hvol_pos]; nlinarith only [hsq3_lo]
  set n_e : ℝ := 2 * n_atom
  have hne_lo : (2.4660e29 : ℝ) < n_e := by dsimp only [n_e]; linarith only [hna_lo]
  have hne_hi : n_e < (2.4668e29 : ℝ) := by dsimp only [n_e]; linarith only [hna_hi]
  set kF3 : ℝ := 3 * π ^ 2 * n_e
  have hkF3_lo : (7.301e30 : ℝ) < kF3 := by dsimp only [kF3]; nlinarith only [hpi2_lo, hne_lo]
  have hkF3_hi : kF3 < (7.305e30 : ℝ) := by dsimp only [kF3]; nlinarith only [hpi2_hi, hne_hi]
  have hkF6_lo : (7.301e30 : ℝ) ^ 2 < kF3 ^ 2 := by nlinarith only [hkF3_lo]
  have hkF6_hi : kF3 ^ 2 < (7.305e30 : ℝ) ^ 2 := by nlinarith only [hkF3_lo, hkF3_hi]
  have hEF_pref_lo : (5.530e-59 : ℝ) < (beHbar ^ 2 / (2 * beMe * beE)) ^ 3 := by norm_num
  have hEF_pref_hi : (beHbar ^ 2 / (2 * beMe * beE)) ^ 3 < (5.531e-59 : ℝ) := by norm_num
  have hTF_pref_lo : (8.642e-47 : ℝ) < (beHbar ^ 2 / (2 * beMe * beKB)) ^ 3 := by norm_num
  have hTF_pref_hi : (beHbar ^ 2 / (2 * beMe * beKB)) ^ 3 < (8.643e-47 : ℝ) := by norm_num
  have hchi_pref_lo : (1.873e-41 : ℝ) < (beMu0 * beMuB ^ 2 * 3 * beMe / beHbar ^ 2) ^ 3 := by norm_num
  have hchi_pref_hi : (beMu0 * beMuB ^ 2 * 3 * beMe / beHbar ^ 2) ^ 3 < (1.874e-41 : ℝ) := by norm_num
  have hne3_lo : (2.4660e29 : ℝ) ^ 3 < n_e ^ 3 := pow_lt_pow_left₀ hne_lo (by norm_num) (by norm_num)
  have hne3_hi : n_e ^ 3 < (2.4668e29 : ℝ) ^ 3 := pow_lt_pow_left₀ hne_hi (by linarith only [hne_lo]) (by norm_num)
  have hkF6_pos : 0 < kF3 ^ 2 := by linarith only [hkF6_lo, show (0 : ℝ) < (7.301e30 : ℝ) ^ 2 by norm_num]
  have hrat_lo : (2.807e26 : ℝ) < n_e ^ 3 / kF3 ^ 2 := by
    rw [lt_div_iff₀ hkF6_pos]; nlinarith only [hne3_lo, hkF6_hi]
  have hrat_hi : n_e ^ 3 / kF3 ^ 2 < (2.818e26 : ℝ) := by
    rw [div_lt_iff₀ hkF6_pos]; nlinarith only [hne3_hi, hkF6_lo]
  have hden_rs : (0 : ℝ) < 4 * π * n_e := by positivity
  refine ⟨by linarith only [hne_lo], by linarith only [hne_hi],
    by nlinarith only [hna_lo], by nlinarith only [hna_hi], ?_, ?_,
    by nlinarith only [hkF3_lo], by nlinarith only [hkF3_hi],
    by nlinarith only [hEF_pref_lo, hkF6_lo], by nlinarith only [hEF_pref_hi, hkF6_hi],
    by nlinarith only [hTF_pref_lo, hkF6_lo], by nlinarith only [hTF_pref_hi, hkF6_hi],
    by nlinarith only [hchi_pref_lo, hrat_lo], by nlinarith only [hchi_pref_hi, hrat_hi],
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · rw [lt_div_iff₀ hden_rs]
    have ha3 : (1.868 * beA0) ^ 3 < (9.670e-31 : ℝ) := by norm_num
    have h4pi : 4 * π * n_e < 3.101e30 := by nlinarith only [hpi_lo, hpi_hi, hne_lo, hne_hi]
    nlinarith only [ha3, h4pi]
  · rw [div_lt_iff₀ hden_rs]
    have ha3 : (9.705e-31 : ℝ) < (1.871 * beA0) ^ 3 := by norm_num
    have h4pi : (3.098e30 : ℝ) < 4 * π * n_e := by nlinarith only [hpi_lo, hne_lo]
    nlinarith only [ha3, h4pi]

/-! ### 5. Even-electron composite quantum statistics & 27-decade length hierarchy -/

/-- Even electron count (`Z = 4`) equates atomic and nuclear exchange parity:
`(-1)^(A + 4) = (-1)^A`. Consequently:
- Neutral `⁹Be` (`A = 9`, `4` electrons -> `13` spin-1/2 fermions) is a composite fermion (`-1`).
- Neutral `¹⁰Be` (`A = 10`, `4` electrons -> `14` spin-1/2 fermions) is a composite boson (`+1`).
- Singly ionized `⁹Be⁺` (`A = 9`, `3` electrons -> `12` spin-1/2 fermions) is a composite boson (`+1`). -/
theorem beryllium_composite_quantum_statistics (A : ℕ) :
    ((-1 : ℤ) ^ (A + 4) = (-1 : ℤ) ^ A) ∧
      ((-1 : ℤ) ^ (9 + 4) = -1) ∧
      ((-1 : ℤ) ^ (10 + 4) = 1) ∧
      ((-1 : ℤ) ^ (9 + 3) = 1) := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  rw [pow_add]
  norm_num

/-- Complete 27-decade length hierarchy for beryllium at `ℓ_E = ℓ_Q`:
`r_0^null(ℓ_Q) < ℓ_Q < r_nuc < d_lab < a(Be³⁺) < r_rms(Be²⁺) < r_s(HCP) < R_e(BeH₂) < r_rms(2s) < a_HCP < R_e(Be₂) < c_HCP`. -/
theorem beryllium_length_hierarchy :
    (7.535e-37 : ℝ) < 1.381e-36 ∧
      (1.381e-36 : ℝ) < 5.0e-16 ∧
      (5.0e-16 : ℝ) < 2.95e-14 ∧
      (2.95e-14 : ℝ) < 1.3230e-11 ∧
      (1.3230e-11 : ℝ) < 2.551e-11 ∧
      (2.551e-11 : ℝ) < 9.892e-11 ∧
      (9.892e-11 : ℝ) < 1.3264e-10 ∧
      (1.3264e-10 : ℝ) < 1.532e-10 ∧
      (1.532e-10 : ℝ) < 2.2858e-10 ∧
      (2.2858e-10 : ℝ) < 2.454e-10 ∧
      (2.454e-10 : ℝ) < 3.5842e-10 ∧
      (1e26 : ℝ) < 3.5842e-10 / 7.535e-37 := by
  norm_num

end DoubleSpacetimeTheory
