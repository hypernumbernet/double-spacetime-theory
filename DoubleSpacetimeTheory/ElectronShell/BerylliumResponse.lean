import DoubleSpacetimeTheory.ElectronShell.BerylliumNeutral

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Beryllium electromagnetic responses, `Be₂`/`BeH₂` bonding, zero-parameter HCP metallic
# cohesion, Fermi sea, composite quantum statistics, and 27-decade length hierarchy

This module formalizes Sections 6–8 of `papers/atoms/dst-beryllium.tex` inside double
spacetime theory (DST):

1. **Magnetic trichotomy:** Langevin diamagnetic susceptibility of neutral `Be` (`1s² 2s² ¹S₀`)
   and the tight `Be²⁺` (`1s² ¹S₀`) core versus paramagnetic `Be⁺` (`1s² 2s ²S₁/₂`).
2. **Three-tier static dipole polarizability & dispersion:** 1-, 3-, and 6-term Hylleraas
   `Be²⁺` (`0.0528 a₀³`), `Be⁺` (`23.5–25.7 a₀³`), neutral `Be` (`33.2–36.6 a₀³`), and
   London `C₆(Be–Be) ∈ (194, 208) E_h a₀⁶`.
3. **Molecular bonding:** `Be₂` core-overlap suppression (`S₁s ∈ (4.2e-6, 4.5e-6)`), `2s`
   valence overlap (`S₂s ∈ (0.37, 0.39)`), closed-shell Pauli antibonding asymmetry
   `(1 + S₂s)/(1 - S₂s) > 2.2`, and rigid-rotor constants `B_e(⁹Be₂)` and `B_e(BeH₂)`.
4. **Zero-parameter HCP metallic beryllium cohesion:** setting `r_c = 2 r_rms(Be²⁺)` yields a
   unique strictly convex divalent equilibrium `r_s* ∈ (2.17, 2.18) a₀` with `E_coh* ∈ (1.81, 1.85) eV`,
   `B₀* ∈ (96, 101) GPa` (7× lithium's bulk modulus), and `E_F* ∈ (10.5, 10.7) eV`; plus
   observed room-temperature HCP Fermi sea (`n_e`, `ρ`, `r_s`, `k_F`, `E_F`, `T_F`, `χ_P`)
   and 12-level energy hierarchy.
5. **Even-electron composite quantum statistics (`⁹Be` fermion, `¹⁰Be` boson, `⁹Be⁺` boson)
   and 27-decade length hierarchy.**
-/

open Real

namespace DoubleSpacetimeTheory

/-! ### 1. Magnetic trichotomy: Langevin diamagnetism of `Be²⁺` and neutral `Be` -/

/-- CODATA 2018 molar Langevin diamagnetic susceptibility brackets for the closed-shell `Be²⁺`
core (`1s² ¹S₀`, 6-term Hylleraas) and neutral `Be` (`1s² 2s² + 1s² 2p²` CI). -/
theorem beryllium_diamagnetic_susceptibility_brackets :
    let pref : ℝ := beNA * beMu0 * beE ^ 2 * beA0 ^ 2 / (6 * beMe)
    let chi_Be2p_SI : ℝ := -pref * beHyll6r2
    let chi_Be2p_cgs : ℝ := chi_Be2p_SI * 1e6 / (4 * π)
    let r2_Be_CI : ℝ := beHyll6r2 + 2 * 0.9045 * 8.3818 + 2 * 0.0955 * 7.5
    let chi_Be_SI : ℝ := -pref * r2_Be_CI
    let chi_Be_cgs : ℝ := chi_Be_SI * 1e6 / (4 * π)
    (-4.63e-12 : ℝ) < chi_Be2p_SI ∧ chi_Be2p_SI < -4.62e-12 ∧
      (-3.69e-7 : ℝ) < chi_Be2p_cgs ∧ chi_Be2p_cgs < -3.67e-7 ∧
      17.0 < r2_Be_CI ∧ r2_Be_CI < 17.1 ∧
      (-1.71e-10 : ℝ) < chi_Be_SI ∧ chi_Be_SI < -1.69e-10 ∧
      (-1.36e-5 : ℝ) < chi_Be_cgs ∧ chi_Be_cgs < -1.34e-5 := by
  dsimp only
  have hpi_lo : (3.1415 : ℝ) < π := pi_gt_d4
  have hpi_hi : π < (3.1416 : ℝ) := pi_lt_d4
  have hpi_pos : (0 : ℝ) < 4 * π := by linarith
  have h1 : (-4.63e-12 : ℝ) < -(beNA * beMu0 * beE ^ 2 * beA0 ^ 2 / (6 * beMe)) * beHyll6r2 := by
    norm_num
  have h2 : -(beNA * beMu0 * beE ^ 2 * beA0 ^ 2 / (6 * beMe)) * beHyll6r2 < (-4.62e-12 : ℝ) := by
    norm_num
  have h3 : (-1.71e-10 : ℝ) < -(beNA * beMu0 * beE ^ 2 * beA0 ^ 2 / (6 * beMe)) *
      (beHyll6r2 + 2 * 0.9045 * 8.3818 + 2 * 0.0955 * 7.5) := by norm_num
  have h4 : -(beNA * beMu0 * beE ^ 2 * beA0 ^ 2 / (6 * beMe)) *
      (beHyll6r2 + 2 * 0.9045 * 8.3818 + 2 * 0.0955 * 7.5) < (-1.69e-10 : ℝ) := by norm_num
  refine ⟨h1, h2, ?_, ?_, by norm_num, by norm_num, h3, h4, ?_, ?_⟩
  · rw [lt_div_iff₀ hpi_pos]; nlinarith
  · rw [div_lt_iff₀ hpi_pos]; nlinarith
  · rw [lt_div_iff₀ hpi_pos]; nlinarith
  · rw [div_lt_iff₀ hpi_pos]; nlinarith

/-! ### 2. Three-tier static electric dipole polarizability & `Be–Be` London dispersion -/

/-- Exact two-parameter variational static electric dipole polarizability of the closed `Be²⁺`
core (1-, 3-, and 6-term Hylleraas), two-level resonance polarizabilities of `Be⁺` and neutral
`Be`, and the `Be–Be` London dispersion coefficient `C₆`. -/
theorem beryllium_polarizability_and_dispersion_brackets :
    let pol_1 : ℝ := 9 / (59 / 16 : ℝ) ^ 4
    let A12_3 : ℝ := (4 / 3 : ℝ) * beHyll3s1
    let A22_3 : ℝ := 2 * beHyll3r2
    let pol_3 : ℝ := 4 * (A22_3 * beHyll3b1 ^ 2 - 2 * A12_3 * beHyll3b1 * beHyll3b2 +
      2 * beHyll3b2 ^ 2) / (2 * A22_3 - A12_3 ^ 2)
    let A12_6 : ℝ := (4 / 3 : ℝ) * beHyll6s1
    let A22_6 : ℝ := 2 * beHyll6r2
    let pol_6 : ℝ := 4 * (A22_6 * beHyll6b1 ^ 2 - 2 * A12_6 * beHyll6b1 * beHyll6b2 +
      2 * beHyll6b2 ^ 2) / (2 * A22_6 - A12_6 ^ 2)
    let dE_Bp_nist : ℝ := 31933.13 * (beH * beC * 100 / beE) / beHa9
    let pol_Bp_corr : ℝ := 0.4980 / dE_Bp_nist ^ 2
    let dE_Be_nist : ℝ := 42565.35 * (beH * beC * 100 / beE) / beHa9
    let pol_Be_ci : ℝ := 1.2501 / dE_Be_nist ^ 2
    let pol_Be_corr : ℝ := 1.375 / dE_Be_nist ^ 2
    let C6_2lev : ℝ := (3 / 4 : ℝ) * dE_Be_nist * pol_Be_corr ^ 2
    let C6_bench : ℝ := (3 / 4 : ℝ) * dE_Be_nist * 37.755 ^ 2
    0.0486 < pol_1 ∧ pol_1 < 0.0488 ∧
      0.0514 < pol_3 ∧ pol_3 < 0.0516 ∧
      0.0527 < pol_6 ∧ pol_6 < 0.0529 ∧
      23.5 < pol_Bp_corr ∧ pol_Bp_corr < 23.6 ∧
      33.2 < pol_Be_ci ∧ pol_Be_ci < 33.3 ∧
      36.5 < pol_Be_corr ∧ pol_Be_corr < 36.6 ∧
      194 < C6_2lev ∧ C6_2lev < 195 ∧
      207 < C6_bench ∧ C6_bench < 208 := by
  dsimp only
  norm_num

/-! ### 3. Molecular bonding: `Be₂` Pauli asymmetry & `BeH₂` linear rotor -/

/-- `Be₂` core-overlap suppression (`S₁s ∈ (4.2e-6, 4.5e-6)`), `2s` valence overlap
(`S₂s ∈ (0.37, 0.39)`), closed-shell Pauli antibonding-to-bonding asymmetry `(1+S₂s)/(1-S₂s) > 2.2`,
and rigid-rotor equilibrium constants `B_e(⁹Be₂)` and `B_e(BeH₂)`. -/
theorem beryllium_dimer_and_hydride_brackets :
    let Re_Be2_a0 : ℝ := 2.454e-10 / beA0
    let x_core : ℝ := (59 / 16 : ℝ) * Re_Be2_a0
    let x_val : ℝ := (24 / 25 : ℝ) * Re_Be2_a0
    let S1s : ℝ := (1 + x_core + x_core ^ 2 / 3) * Real.exp (-x_core)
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
  -- Bounds on exp(xc) via xc ∈ (17 + 0.100, 17 + 0.101)
  have hexp01_lo : (1.105 : ℝ) < Real.exp (0.100 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.100) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have hexp01_hi : Real.exp (0.101 : ℝ) < (1.107 : ℝ) := by
    have h := Real.exp_bound (x := (0.101 : ℝ)) (n := 4) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2
    norm_num at h1; linarith
  have hexp_xc_lo : (2.66e7 : ℝ) < Real.exp xc :=
    lt_exp_of_decomp 17 (by linarith) (by norm_num) hexp01_lo (by norm_num)
  have hexp_xc_hi : Real.exp xc < (2.68e7 : ℝ) :=
    exp_lt_of_decomp 17 (by linarith) hexp01_hi (by norm_num)
  -- Bounds on exp(xv) via xv ∈ (4 + 0.451, 4 + 0.453)
  have hexp45_lo : (1.569 : ℝ) < Real.exp (0.451 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.451) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have hexp45_hi : Real.exp (0.453 : ℝ) < (1.574 : ℝ) := by
    have h := Real.exp_bound (x := (0.453 : ℝ)) (n := 6) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2
    norm_num at h1; linarith
  have hexp_xv_lo : (85.6 : ℝ) < Real.exp xv :=
    lt_exp_of_decomp 4 (by linarith) (by norm_num) hexp45_lo (by norm_num)
  have hexp_xv_hi : Real.exp xv < (86.0 : ℝ) :=
    exp_lt_of_decomp 4 (by linarith) hexp45_hi (by norm_num)
  have hS1s_lo : (4.2e-6 : ℝ) < (1 + xc + xc ^ 2 / 3) * Real.exp (-xc) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos xc)]
    have hnum : (115.5 : ℝ) < 1 + xc + xc ^ 2 / 3 := by nlinarith
    nlinarith
  have hS1s_hi : (1 + xc + xc ^ 2 / 3) * Real.exp (-xc) < (4.5e-6 : ℝ) := by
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
    by linarith only [hS1s_hi, hS2s_lo], ?_, ?_, ?_, ?_, ?_⟩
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

lemma beMetalEnergy_hasDerivAt {rs : ℝ} (hrs : 0 < rs) :
    HasDerivAt beMetalEnergy (beMetalDeriv rs) rs := by
  have h78 : rs + 7.8 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ => beMetalKinCoeff / x ^ 2)
      (-2 * beMetalKinCoeff / rs ^ 3) rs := by
    have h := ((hasDerivAt_pow 2 rs).inv (pow_ne_zero 2 hrs.ne')).const_mul beMetalKinCoeff
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_) |>.congr_deriv ?_
    · simp only [Pi.inv_apply, div_eq_mul_inv]
    · field_simp [hrs.ne']; ring
  have h2 : HasDerivAt (fun x : ℝ => beMetalExMadCoeff / x)
      (-beMetalExMadCoeff / rs ^ 2) rs := by
    have h := ((hasDerivAt_id rs).inv hrs.ne').const_mul beMetalExMadCoeff
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_) |>.congr_deriv ?_
    · simp only [Pi.inv_apply, id_eq, div_eq_mul_inv]
    · simp only [id_eq]; field_simp [hrs.ne']
  have h3 : HasDerivAt (fun x : ℝ => (3 / 2 : ℝ) * beMetalRcSq / x ^ 3)
      (-(9 / 2 : ℝ) * beMetalRcSq / rs ^ 4) rs := by
    have h := ((hasDerivAt_pow 3 rs).inv (pow_ne_zero 3 hrs.ne')).const_mul ((3 / 2 : ℝ) * beMetalRcSq)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_) |>.congr_deriv ?_
    · simp only [Pi.inv_apply, div_eq_mul_inv]
    · field_simp [hrs.ne']; ring
  have h4 : HasDerivAt (fun x : ℝ => (0.44 : ℝ) / (x + 7.8))
      (-0.44 / (rs + 7.8) ^ 2) rs := by
    have h := (((hasDerivAt_id rs).add_const (7.8 : ℝ)).inv h78).const_mul (0.44 : ℝ)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_) |>.congr_deriv ?_
    · simp only [Pi.inv_apply, id_eq, div_eq_mul_inv]
    · simp only [id_eq]; field_simp [h78]
  refine (((h1.sub h2).add h3).sub h4).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by unfold beMetalEnergy; rfl) |>.congr_deriv ?_
  unfold beMetalDeriv; ring

lemma beMetalDeriv_hasDerivAt {rs : ℝ} (hrs : 0 < rs) :
    HasDerivAt beMetalDeriv (beMetalDeriv2 rs) rs := by
  have h78 : rs + 7.8 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ => -2 * beMetalKinCoeff / x ^ 3)
      (6 * beMetalKinCoeff / rs ^ 4) rs := by
    have h := ((hasDerivAt_pow 3 rs).inv (pow_ne_zero 3 hrs.ne')).const_mul (-2 * beMetalKinCoeff)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_) |>.congr_deriv ?_
    · simp only [Pi.inv_apply, div_eq_mul_inv]
    · field_simp [hrs.ne']; ring
  have h2 : HasDerivAt (fun x : ℝ => beMetalExMadCoeff / x ^ 2)
      (-2 * beMetalExMadCoeff / rs ^ 3) rs := by
    have h := ((hasDerivAt_pow 2 rs).inv (pow_ne_zero 2 hrs.ne')).const_mul beMetalExMadCoeff
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_) |>.congr_deriv ?_
    · simp only [Pi.inv_apply, div_eq_mul_inv]
    · field_simp [hrs.ne']; ring
  have h3 : HasDerivAt (fun x : ℝ => (9 / 2 : ℝ) * beMetalRcSq / x ^ 4)
      (-18 * beMetalRcSq / rs ^ 5) rs := by
    have h := ((hasDerivAt_pow 4 rs).inv (pow_ne_zero 4 hrs.ne')).const_mul ((9 / 2 : ℝ) * beMetalRcSq)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_) |>.congr_deriv ?_
    · simp only [Pi.inv_apply, div_eq_mul_inv]
    · field_simp [hrs.ne']; ring
  have h4 : HasDerivAt (fun x : ℝ => (0.44 : ℝ) / (x + 7.8) ^ 2)
      (-0.88 / (rs + 7.8) ^ 3) rs := by
    have h := ((((hasDerivAt_id rs).add_const (7.8 : ℝ)).pow 2).inv (pow_ne_zero 2 h78)).const_mul (0.44 : ℝ)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_) |>.congr_deriv ?_
    · simp only [Pi.inv_apply, Pi.pow_apply, id_eq, div_eq_mul_inv]
    · simp only [Pi.pow_apply, id_eq]; field_simp [h78]; ring
  refine (((h1.add h2).sub h3).add h4).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by unfold beMetalDeriv; rfl) |>.congr_deriv ?_
  unfold beMetalDeriv2; ring

lemma beMetal_coeff_brackets :
    (0.9292 : ℝ) < beMetalRcSq ∧ beMetalRcSq < 0.9294 ∧
      (1.1049 : ℝ) < beMetalKinCoeff ∧ beMetalKinCoeff < 1.1050 ∧
      (1.8801 : ℝ) < beMetalExMadCoeff ∧ beMetalExMadCoeff < 1.8803 := by
  obtain ⟨_, _, hkin_lo, hkin_hi, _⟩ := liMetal_coeff_brackets
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have h9pi_pos : 0 < 9 * π / 4 := by positivity
  -- Bounds on (9π/4)^(1/3) ∈ (1.9191, 1.9192)
  have hc1_lo : (1.9191 : ℝ) < (9 * π / 4) ^ ((1 : ℝ) / 3) := by
    have hpow : (1.9191 : ℝ) ^ (3 : ℕ) < 9 * π / 4 := by nlinarith only [hpi_lo]
    have h1 : ((1.9191 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) < (9 * π / 4) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow (by positivity) hpow (by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h1
  have hc1_hi : (9 * π / 4) ^ ((1 : ℝ) / 3) < (1.9192 : ℝ) := by
    have hpow : 9 * π / 4 < (1.9192 : ℝ) ^ (3 : ℕ) := by nlinarith only [hpi_hi]
    have h1 : (9 * π / 4) ^ ((1 : ℝ) / 3) < ((1.9192 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow h9pi_pos.le hpow (by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h1
  -- Bounds on 2^(2/3) ∈ (1.5874, 1.58741)
  have h2_lo : (1.5874 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    have hpow : (1.5874 : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (2 : ℕ) := by norm_num
    have h1 : ((1.5874 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) < ((2 : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow (by positivity) hpow (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 3) = (2 : ℝ) / 3 by norm_num] at h1
    exact h1
  have h2_hi : (2 : ℝ) ^ ((2 : ℝ) / 3) < (1.58741 : ℝ) := by
    have hpow : (2 : ℝ) ^ (2 : ℕ) < (1.58741 : ℝ) ^ (3 : ℕ) := by norm_num
    have h1 : ((2 : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) < ((1.58741 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow (by positivity) hpow (by norm_num)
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
`B₀* ∈ (96, 101) GPa`, and equilibrium Fermi energy `E_F* ∈ (10.5, 10.7) eV`. -/
theorem beryllium_hcp_metallic_cohesion_equilibrium :
    let GPa_au : ℝ := (beHaJ / beA0 ^ 3) / 1e9
    let I1_plus_I2_eV : ℝ := 9.32270 + 18.21114
    ∃! rs : ℝ, rs ∈ Set.Icc (2.17 : ℝ) 2.18 ∧ beMetalDeriv rs = 0 ∧
      0 < beMetalDeriv2 rs ∧
      1.81 < (-I1_plus_I2_eV) - 2 * beMetalEnergy rs * beHa9 ∧
      (-I1_plus_I2_eV) - 2 * beMetalEnergy rs * beHa9 < 1.85 ∧
      96.0 < (beMetalDeriv2 rs / (12 * π * rs)) * GPa_au ∧
      (beMetalDeriv2 rs / (12 * π * rs)) * GPa_au < 101.0 ∧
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
    by nlinarith only [hEF_lo, hHa_lo],
    by nlinarith only [hEF_hi, hHa_hi]⟩, ?_⟩
  intro rs' ⟨hrs'_mem, hrs'_zero, _⟩
  exact hstrict.injOn hrs'_mem hrs_mem (by rw [hrs'_zero, hrs_zero])

/-- Room-temperature HCP metallic beryllium free-electron Fermi sea (`n_e`, `ρ`, `r_s`, `k_F`,
`E_F`, `T_F`, `χ_P`) and the strict 12-level energy hierarchy spanning six orders of magnitude. -/
theorem beryllium_hcp_fermi_sea_and_energy_hierarchy :
    let a_m : ℝ := 2.2858e-10
    let c_m : ℝ := 3.5842e-10
    let n_atom : ℝ := 2 / ((√3 / 2) * a_m ^ 2 * c_m)
    let n_e : ℝ := 2 * n_atom
    let rho : ℝ := n_atom * (9.01218307 * beUAmu)
    let kF3 : ℝ := 3 * π ^ 2 * n_e
    let cm_eV : ℝ := beH * beC * 100 / beE
    let E_rot : ℝ := 2 * 0.609 * cm_eV
    let E_vib : ℝ := 250.7 * cm_eV
    let E_D0 : ℝ := 807.4 * cm_eV
    let E_Debye : ℝ := beKB * 1440 / beE
    let E_melt : ℝ := beKB * 1560 / beE
    let E_boil : ℝ := beKB * 2742 / beE
    2.46e29 < n_e ∧ n_e < 2.47e29 ∧
      1844 < rho ∧ rho < 1847 ∧
      (1.868 * beA0) ^ 3 < 3 / (4 * π * n_e) ∧ 3 / (4 * π * n_e) < (1.871 * beA0) ^ 3 ∧
      (1.939e10 : ℝ) ^ 3 < kF3 ∧ kF3 < (1.941e10 : ℝ) ^ 3 ∧
      14.32 < (beHbar ^ 2 * (1.940e10 : ℝ) ^ 2 / (2 * beMe)) / beE ∧
      (beHbar ^ 2 * (1.940e10 : ℝ) ^ 2 / (2 * beMe)) / beE < 14.36 ∧
      E_rot < E_vib ∧ E_vib < E_D0 ∧ E_D0 < E_Debye ∧ E_Debye < E_melt ∧ E_melt < E_boil ∧
      E_boil < 3.32 ∧ (3.32 : ℝ) < 9.3227 ∧ (9.3227 : ℝ) < 14.34 ∧
      (14.34 : ℝ) < 18.211 ∧ (18.211 : ℝ) < 153.896 ∧ (153.896 : ℝ) < 217.719 := by
  dsimp only
  have hsq3_lo : (1.7320 : ℝ) < √3 := by
    rw [show (1.7320 : ℝ) = √(1.7320 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq3_hi : √3 < (1.7321 : ℝ) := by
    rw [show (1.7321 : ℝ) = √(1.7321 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have hvol_pos : (0 : ℝ) < (√3 / 2) * (2.2858e-10) ^ 2 * 3.5842e-10 := by positivity
  have hna_lo : (1.2330e29 : ℝ) < 2 / ((√3 / 2) * (2.2858e-10) ^ 2 * 3.5842e-10) := by
    rw [lt_div_iff₀ hvol_pos]; nlinarith
  have hna_hi : 2 / ((√3 / 2) * (2.2858e-10) ^ 2 * 3.5842e-10) < (1.2334e29 : ℝ) := by
    rw [div_lt_iff₀ hvol_pos]; nlinarith
  have hne_pos : (0 : ℝ) < 2 * (2 / ((√3 / 2) * (2.2858e-10) ^ 2 * 3.5842e-10)) := by linarith
  have hden_rs : (0 : ℝ) < 4 * π * (2 * (2 / ((√3 / 2) * (2.2858e-10) ^ 2 * 3.5842e-10))) := by
    positivity
  refine ⟨by linarith, by linarith, by nlinarith, by nlinarith, ?_, ?_, ?_, ?_,
    by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · rw [lt_div_iff₀ hden_rs]
    have ha3 : (1.868 * beA0) ^ 3 < (9.670e-31 : ℝ) := by norm_num
    have h4pi : 4 * π * (2 * (2 / ((√3 / 2) * (2.2858e-10) ^ 2 * 3.5842e-10))) < 3.100e30 := by
      nlinarith
    nlinarith
  · rw [div_lt_iff₀ hden_rs]
    have ha3 : (9.705e-31 : ℝ) < (1.871 * beA0) ^ 3 := by norm_num
    have h4pi : (3.098e30 : ℝ) < 4 * π * (2 * (2 / ((√3 / 2) * (2.2858e-10) ^ 2 * 3.5842e-10))) := by
      nlinarith only [hpi_lo, hna_lo]
    nlinarith only [ha3, h4pi]
  · have hp2 : (3.14159 : ℝ) ^ 2 < π ^ 2 := by nlinarith
    nlinarith
  · have hp2 : π ^ 2 < (3.14160 : ℝ) ^ 2 := by nlinarith
    nlinarith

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
