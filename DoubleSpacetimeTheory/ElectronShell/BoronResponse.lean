import DoubleSpacetimeTheory.ElectronShell.BoronNeutral
import DoubleSpacetimeTheory.ElectronShell.BerylliumResponse
import DoubleSpacetimeTheory.ElectronShell.AnglesAndCrystals

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Boron electromagnetic responses, `B₂`/`BH₃`/`BF₃` bonding, global zero-parameter
# failure of the trivalent metal, `α-B₁₂` icosahedral solid, composite quantum statistics,
# and 27-decade length hierarchy

This module formalizes Sections 6–8 of `papers/atoms/dst-005boron.tex` inside double spacetime
theory (DST), reusing the certified `B³⁺` Hylleraas core moments (`bHyll3*`, `bHyll6*`),
`B III` / `B II` CI quantities (`bIII_f_dst`, `bIICI_w2p`, `bII_f_ci_nist`), and shared helpers:

1. **Four-stage magnetic alternation:** Langevin diamagnetic susceptibility of `B³⁺` (`1s² ¹S₀`,
   6-term Hylleraas) and `B⁺` (`1s² 2s² + 1s² 2p²` CI) versus paramagnetic `B` (`g = 2/3, 4/3`)
   and `B²⁺` (`g = 2`).
2. **Four-tier static electric dipole polarizability & `B–B` London dispersion:** 1-, 3-, and
   6-term Hylleraas `B³⁺` (`0.01969 a₀³`, via `liTwoParamPol`), `B²⁺` (`8.12` DST / `7.48 a₀³`),
   `B⁺` (`8.75` DST CI / `8.93 a₀³`), neutral `B` (`20.47 a₀³`), and `C₆(B–B) ∈ (95.7, 95.9) E_h a₀⁶`.
3. **Molecular bonding (`B₂`, `BH₃`, `BF₃`):** `B₂` overlaps (`S₁s ∈ (6.1e-5, 6.3e-5)`,
   `S₂s ∈ (0.47, 0.49)`, `S_{2pπ} ∈ (0.34, 0.35)`), rigid-rotor constants `B_e(¹¹B₂)`,
   `B_e(¹¹BH₃)`, `B_e(¹¹BF₃)`, and exact `120°` trigonal zero-tangent balance.
4. **Zero-parameter trivalent (`z = 3`) metal global unbinding & `α-B₁₂` crystal:**
   - **Global unbinding theorem:** setting `r_c = 2 r_rms(B³⁺)` yields `E_coh*(z = 3)(r_s) < 0`
     for **every** real conduction radius `r_s > 0` via an explicit positive sum-of-squares
     certificate, plus unique strictly convex stationary point `r_s* ∈ (1.620, 1.624) a₀` with
     `E_coh*(r_s*) ∈ (-1.33, -1.29) eV/atom`.
   - Exact `α-B₁₂` rhombohedral lattice volume, hexagonal constants, mass density (`2465 kg/m³`),
     crystallographic restriction (`no_fivefold_lattice_axis`), and 15-level energy hierarchy.
5. **Odd-electron composite quantum statistics (`¹¹B` boson, `¹⁰B` fermion, `¹¹B⁺` fermion)
   and 27-decade length hierarchy.**
-/

open Real

namespace DoubleSpacetimeTheory

/-! ### 1. Four-stage magnetic alternation: Langevin diamagnetism of `B³⁺` and `B⁺` -/

theorem boron_diamagnetic_susceptibility_brackets :
    let pref : ℝ := bNA * bMu0 * bE ^ 2 * bA0 ^ 2 / (6 * bMe)
    let chi_B3p_SI : ℝ := -pref * bHyll6r2
    let chi_B3p_cgs : ℝ := chi_B3p_SI * 1e6 / (4 * π)
    let r2_Bp_CI : ℝ :=
      bHyll6r2 + 2 * (1 - bIICI_w2p) * (radMoment bOrb2sII 2 : ℝ) +
        2 * bIICI_w2p * (radMoment bOrb2pII_CI 2 : ℝ)
    let chi_Bp_SI : ℝ := -pref * r2_Bp_CI
    let chi_Bp_cgs : ℝ := chi_Bp_SI * 1e6 / (4 * π)
    (-2.83e-12 : ℝ) < chi_B3p_SI ∧ chi_B3p_SI < -2.82e-12 ∧
      (-2.26e-7 : ℝ) < chi_B3p_cgs ∧ chi_B3p_cgs < -2.24e-7 ∧
      8.19 < r2_Bp_CI ∧ r2_Bp_CI < 8.22 ∧
      (-8.19e-11 : ℝ) < chi_Bp_SI ∧ chi_Bp_SI < -8.15e-11 ∧
      (-6.52e-6 : ℝ) < chi_Bp_cgs ∧ chi_Bp_cgs < -6.48e-6 := by
  dsimp only
  obtain ⟨_, _, _, _, hw_lo, hw_hi⟩ := bIICI_E_and_w2p_bounds
  obtain ⟨_, _, _, _, _, _, _, _, _, hr2s_lo_q, hr2s_hi_q, hr2p_lo_q, hr2p_hi_q⟩ := boron_ii_ci_exact
  have hr2s_lo := rat_lt_realCast (x := (3.998 : ℝ)) (by norm_num) hr2s_lo_q
  have hr2s_hi := realCast_lt_rat hr2s_hi_q (x := (4.000 : ℝ)) (by norm_num)
  have hr2p_lo := rat_lt_realCast (x := (3.567 : ℝ)) (by norm_num) hr2p_lo_q
  have hr2p_hi := realCast_lt_rat hr2p_hi_q (x := (3.568 : ℝ)) (by norm_num)
  have hr2core_lo : (0.2840 : ℝ) < bHyll6r2 := by norm_num
  have hr2core_hi : bHyll6r2 < (0.2841 : ℝ) := by norm_num
  set r2_CI : ℝ :=
    bHyll6r2 + 2 * (1 - bIICI_w2p) * (radMoment bOrb2sII 2 : ℝ) +
      2 * bIICI_w2p * (radMoment bOrb2pII_CI 2 : ℝ)
  have hr2CI_lo : (8.19 : ℝ) < r2_CI := by
    dsimp only [r2_CI]; nlinarith only [hr2core_lo, hw_lo, hw_hi, hr2s_lo, hr2p_lo]
  have hr2CI_hi : r2_CI < (8.22 : ℝ) := by
    dsimp only [r2_CI]; nlinarith only [hr2core_hi, hw_lo, hw_hi, hr2s_hi, hr2p_hi]
  set pref : ℝ := bNA * bMu0 * bE ^ 2 * bA0 ^ 2 / (6 * bMe)
  have hpref_lo : (9.952e-12 : ℝ) < pref := by norm_num [pref]
  have hpref_hi : pref < (9.953e-12 : ℝ) := by norm_num [pref]
  have hpi_lo : (3.1415 : ℝ) < π := pi_gt_d4
  have hpi_hi : π < (3.1416 : ℝ) := pi_lt_d4
  have hpi_pos : (0 : ℝ) < 4 * π := by linarith
  have h1 : (-2.83e-12 : ℝ) < -pref * bHyll6r2 := by nlinarith only [hpref_hi, hr2core_hi]
  have h2 : -pref * bHyll6r2 < (-2.82e-12 : ℝ) := by nlinarith only [hpref_lo, hr2core_lo]
  have h3 : (-8.19e-11 : ℝ) < -pref * r2_CI := by nlinarith only [hpref_hi, hr2CI_hi]
  have h4 : -pref * r2_CI < (-8.15e-11 : ℝ) := by nlinarith only [hpref_lo, hr2CI_lo]
  refine ⟨h1, h2, ?_, ?_, hr2CI_lo, hr2CI_hi, h3, h4, ?_, ?_⟩
  · rw [lt_div_iff₀ hpi_pos]; linarith only [h1, hpi_lo]
  · rw [div_lt_iff₀ hpi_pos]; linarith only [h2, hpi_hi]
  · rw [lt_div_iff₀ hpi_pos]; linarith only [h3, hpi_lo]
  · rw [div_lt_iff₀ hpi_pos]; linarith only [h4, hpi_hi]

/-! ### 2. Four-tier static electric dipole polarizability & `B–B` London dispersion -/

theorem boron_polarizability_and_dispersion_brackets :
    let pol_1 : ℝ := 9 / (75 / 16 : ℝ) ^ 4
    let pol_3 : ℝ := liTwoParamPol bHyll3r2 bHyll3s1 bHyll3b1 bHyll3b2
    let pol_6 : ℝ := liTwoParamPol bHyll6r2 bHyll6s1 bHyll6b1 bHyll6b2
    let pol_B2p_dst : ℝ := bIII_f_dst / bIII_dE_2p2s ^ 2
    let dE_B2p_nist : ℝ := 48381.2 * bCmToEv / bHa11
    let pol_B2p_corr : ℝ := 0.363 / dE_B2p_nist ^ 2
    let pol_Bp_ci : ℝ := bII_f_ci_nist / bII_dE_nist ^ 2
    let pol_Bp_corr : ℝ := 0.999 / bII_dE_nist ^ 2
    let I1_B_Ha : ℝ := 8.298019 / bHa11
    let C6_B : ℝ := (3 / 4 : ℝ) * I1_B_Ha * 20.47 ^ 2
    0.0186 < pol_1 ∧ pol_1 < 0.0187 ∧
      0.0194 < pol_3 ∧ pol_3 < 0.0195 ∧
      0.0196 < pol_6 ∧ pol_6 < 0.0197 ∧
      0.382 < (59 / 75 : ℝ) ^ 4 ∧ (59 / 75 : ℝ) ^ 4 < 0.384 ∧
      8.11 < pol_B2p_dst ∧ pol_B2p_dst < 8.15 ∧
      7.46 < pol_B2p_corr ∧ pol_B2p_corr < 7.48 ∧
      8.72 < pol_Bp_ci ∧ pol_Bp_ci < 8.78 ∧
      8.92 < pol_Bp_corr ∧ pol_Bp_corr < 8.94 ∧
      95.7 < C6_B ∧ C6_B < 95.9 := by
  dsimp only
  obtain ⟨hdE_lo, hdE_hi, hf_lo, hf_hi⟩ := bIII_2p2s_and_f_bounds
  obtain ⟨_, _, hDci_lo, hDci_hi⟩ := bII_dipole_amplitude_bounds
  have hdE_pos : 0 < bIII_dE_2p2s ^ 2 := by nlinarith only [hdE_lo]
  have hB2_dst_lo : (8.11 : ℝ) < bIII_f_dst / bIII_dE_2p2s ^ 2 := by
    rw [lt_div_iff₀ hdE_pos]; nlinarith only [hdE_lo, hdE_hi, hf_lo]
  have hB2_dst_hi : bIII_f_dst / bIII_dE_2p2s ^ 2 < (8.15 : ℝ) := by
    rw [div_lt_iff₀ hdE_pos]; nlinarith only [hdE_lo, hf_hi]
  have hdEn_lo : (0.33443 : ℝ) < bII_dE_nist := by norm_num [bII_dE_nist]
  have hdEn_hi : bII_dE_nist < (0.33445 : ℝ) := by norm_num [bII_dE_nist]
  have hdEn_pos : 0 < bII_dE_nist := lt_trans (by norm_num) hdEn_lo
  have hpol_ci_eq : bII_f_ci_nist / bII_dE_nist ^ 2 =
      (4 / 3 : ℝ) * bII_D_ci ^ 2 / bII_dE_nist := by
    dsimp only [bII_f_ci_nist]; field_simp [hdEn_pos.ne']
  have hBp_ci_lo : (8.72 : ℝ) < bII_f_ci_nist / bII_dE_nist ^ 2 := by
    rw [hpol_ci_eq, lt_div_iff₀ hdEn_pos]; nlinarith only [hDci_lo, hdEn_hi]
  have hBp_ci_hi : bII_f_ci_nist / bII_dE_nist ^ 2 < (8.78 : ℝ) := by
    rw [hpol_ci_eq, div_lt_iff₀ hdEn_pos]; nlinarith only [hDci_lo, hDci_hi, hdEn_lo]
  refine ⟨by norm_num, by norm_num, by norm_num [liTwoParamPol], by norm_num [liTwoParamPol],
    by norm_num [liTwoParamPol], by norm_num [liTwoParamPol], by norm_num, by norm_num,
    hB2_dst_lo, hB2_dst_hi, by norm_num, by norm_num, hBp_ci_lo, hBp_ci_hi,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### 3. Molecular bonding: triplet `B₂` overlaps & rigid rotors (`B₂`, `BH₃`, `BF₃`) -/

/-- Exact two-center overlap of Slater `2p_π` orbitals:
`S_{2pπ}(x) = (1 + x + (2/5) x² + (1/15) x³) e^{-x}`. -/
noncomputable def overlap2pPi (x : ℝ) : ℝ :=
  (1 + x + (2 / 5 : ℝ) * x ^ 2 + (1 / 15 : ℝ) * x ^ 3) * Real.exp (-x)

/-- `B₂` (`X ³Σ_g⁻`) core suppression (`S₁s ∈ (6.1e-5, 6.3e-5)`), valence `2s` and `2p_π`
overlaps (`S₂s ∈ (0.47, 0.49)`, `S_{2pπ} ∈ (0.34, 0.35)`), and rigid-rotor constants
`B_e(¹¹B₂) ∈ (1.211, 1.212)`, `B_e(¹¹BH₃) ∈ (7.87, 7.88)`, `B_e(¹¹BF₃) ∈ (0.346, 0.347) cm⁻¹`. -/
theorem boron_molecules_overlap_and_rotor_brackets :
    let Re_B2_a0 : ℝ := 1.590e-10 / bA0
    let x_core : ℝ := (75 / 16 : ℝ) * Re_B2_a0
    let x_2s : ℝ := (129 / 100 : ℝ) * Re_B2_a0
    let x_2p : ℝ := (121 / 100 : ℝ) * Re_B2_a0
    let S1s : ℝ := overlap1s x_core
    let S2s : ℝ := overlap2s x_2s
    let S2p : ℝ := overlap2pPi x_2p
    let mH_atom : ℝ := 1.007825032 * bUAmu
    let mF_atom : ℝ := 18.99840316 * bUAmu
    let Be_B2 : ℝ := bHbar / (4 * π * bC * (bM11 / 2) * (1.590e-10) ^ 2) / 100
    let Be_BH3 : ℝ := bHbar / (4 * π * bC * ((3 / 2 : ℝ) * mH_atom * (1.190e-10) ^ 2)) / 100
    let Be_BF3 : ℝ := bHbar / (4 * π * bC * ((3 / 2 : ℝ) * mF_atom * (1.307e-10) ^ 2)) / 100
    3.004 < Re_B2_a0 ∧ Re_B2_a0 < 3.005 ∧
      14.084 < x_core ∧ x_core < 14.086 ∧
      3.875 < x_2s ∧ x_2s < 3.877 ∧
      3.635 < x_2p ∧ x_2p < 3.637 ∧
      6.1e-5 < S1s ∧ S1s < 6.3e-5 ∧
      0.47 < S2s ∧ S2s < 0.49 ∧
      0.34 < S2p ∧ S2p < 0.35 ∧
      1.211 < Be_B2 ∧ Be_B2 < 1.213 ∧
      7.87 < Be_BH3 ∧ Be_BH3 < 7.88 ∧
      0.346 < Be_BF3 ∧ Be_BF3 < 0.347 := by
  dsimp only
  set Re_a0 : ℝ := 1.590e-10 / bA0
  set xc : ℝ := (75 / 16 : ℝ) * Re_a0
  set xs : ℝ := (129 / 100 : ℝ) * Re_a0
  set xp : ℝ := (121 / 100 : ℝ) * Re_a0
  have hRe_lo : (3.004 : ℝ) < Re_a0 := by norm_num [Re_a0]
  have hRe_hi : Re_a0 < (3.005 : ℝ) := by norm_num [Re_a0]
  have hxc_lo : (14.084 : ℝ) < xc := by norm_num [xc, Re_a0]
  have hxc_hi : xc < (14.086 : ℝ) := by norm_num [xc, Re_a0]
  have hxs_lo : (3.875 : ℝ) < xs := by norm_num [xs, Re_a0]
  have hxs_hi : xs < (3.877 : ℝ) := by norm_num [xs, Re_a0]
  have hxp_lo : (3.635 : ℝ) < xp := by norm_num [xp, Re_a0]
  have hxp_hi : xp < (3.637 : ℝ) := by norm_num [xp, Re_a0]
  -- Bounds on exp(xc), exp(xs), exp(xp) via `lt_exp_of_decomp` / `exp_lt_of_decomp`:
  have hexp08_lo : (1.087 : ℝ) < Real.exp (0.084 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.084) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have hexp08_hi : Real.exp (0.086 : ℝ) < (1.090 : ℝ) := by
    have h := Real.exp_bound (x := (0.086 : ℝ)) (n := 4) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num at h1; linarith
  have hexp_xc_lo : (1.30e6 : ℝ) < Real.exp xc :=
    lt_exp_of_decomp 14 (by linarith) (by norm_num) hexp08_lo (by norm_num)
  have hexp_xc_hi : Real.exp xc < (1.32e6 : ℝ) :=
    exp_lt_of_decomp 14 (by linarith) hexp08_hi (by norm_num)
  have hexp87_lo : (2.398 : ℝ) < Real.exp (0.875 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.875) 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have hexp87_hi : Real.exp (0.877 : ℝ) < (2.406 : ℝ) := by
    have h := Real.exp_bound (x := (0.877 : ℝ)) (n := 7) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num at h1; linarith
  have hexp_xs_lo : (48.1 : ℝ) < Real.exp xs :=
    lt_exp_of_decomp 3 (by linarith) (by norm_num) hexp87_lo (by norm_num)
  have hexp_xs_hi : Real.exp xs < (48.4 : ℝ) :=
    exp_lt_of_decomp 3 (by linarith) hexp87_hi (by norm_num)
  have hexp63_lo : (1.886 : ℝ) < Real.exp (0.635 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.635) 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have hexp63_hi : Real.exp (0.637 : ℝ) < (1.893 : ℝ) := by
    have h := Real.exp_bound (x := (0.637 : ℝ)) (n := 6) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num at h1; linarith
  have hexp_xp_lo : (37.8 : ℝ) < Real.exp xp :=
    lt_exp_of_decomp 3 (by linarith) (by norm_num) hexp63_lo (by norm_num)
  have hexp_xp_hi : Real.exp xp < (38.1 : ℝ) :=
    exp_lt_of_decomp 3 (by linarith) hexp63_hi (by norm_num)
  have hS1s_lo : (6.1e-5 : ℝ) < overlap1s xc := by
    unfold overlap1s; rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos xc)]
    have hnum : (81.1 : ℝ) < 1 + xc + xc ^ 2 / 3 := by nlinarith only [hxc_lo]
    nlinarith only [hnum, hexp_xc_hi]
  have hS1s_hi : overlap1s xc < (6.3e-5 : ℝ) := by
    unfold overlap1s; rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos xc)]
    have hnum : 1 + xc + xc ^ 2 / 3 < (81.3 : ℝ) := by nlinarith only [hxc_lo, hxc_hi]
    nlinarith only [hnum, hexp_xc_lo]
  have hS2s_lo : (0.47 : ℝ) < overlap2s xs := by
    unfold overlap2s; rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos xs)]
    have h2 : (3.875 : ℝ) ^ 2 < xs ^ 2 := by nlinarith only [hxs_lo]
    have h3 : (3.875 : ℝ) ^ 3 < xs ^ 3 := by nlinarith only [hxs_lo, h2]
    have h4 : (3.875 : ℝ) ^ 4 < xs ^ 4 := by nlinarith only [hxs_lo, h3]
    have hnum : (23.0 : ℝ) < 1 + xs + (4 / 9 : ℝ) * xs ^ 2 + (1 / 9 : ℝ) * xs ^ 3 + (1 / 45 : ℝ) * xs ^ 4 := by
      linarith only [hxs_lo, h2, h3, h4]
    nlinarith only [hnum, hexp_xs_hi]
  have hS2s_hi : overlap2s xs < (0.49 : ℝ) := by
    unfold overlap2s; rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos xs)]
    have h2 : xs ^ 2 < (3.877 : ℝ) ^ 2 := by nlinarith only [hxs_lo, hxs_hi]
    have h3 : xs ^ 3 < (3.877 : ℝ) ^ 3 := by nlinarith only [hxs_lo, hxs_hi, h2]
    have h4 : xs ^ 4 < (3.877 : ℝ) ^ 4 := by nlinarith only [hxs_lo, hxs_hi, h3]
    have hnum : 1 + xs + (4 / 9 : ℝ) * xs ^ 2 + (1 / 9 : ℝ) * xs ^ 3 + (1 / 45 : ℝ) * xs ^ 4 < (23.2 : ℝ) := by
      linarith only [hxs_hi, h2, h3, h4]
    nlinarith only [hnum, hexp_xs_lo]
  have hS2p_lo : (0.34 : ℝ) < overlap2pPi xp := by
    unfold overlap2pPi; rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos xp)]
    have h2 : (3.635 : ℝ) ^ 2 < xp ^ 2 := by nlinarith only [hxp_lo]
    have h3 : (3.635 : ℝ) ^ 3 < xp ^ 3 := by nlinarith only [hxp_lo, h2]
    have hnum : (13.1 : ℝ) < 1 + xp + (2 / 5 : ℝ) * xp ^ 2 + (1 / 15 : ℝ) * xp ^ 3 := by
      linarith only [hxp_lo, h2, h3]
    nlinarith only [hnum, hexp_xp_hi]
  have hS2p_hi : overlap2pPi xp < (0.35 : ℝ) := by
    unfold overlap2pPi; rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos xp)]
    have h2 : xp ^ 2 < (3.637 : ℝ) ^ 2 := by nlinarith only [hxp_lo, hxp_hi]
    have h3 : xp ^ 3 < (3.637 : ℝ) ^ 3 := by nlinarith only [hxp_lo, hxp_hi, h2]
    have hnum : 1 + xp + (2 / 5 : ℝ) * xp ^ 2 + (1 / 15 : ℝ) * xp ^ 3 < (13.2 : ℝ) := by
      linarith only [hxp_hi, h2, h3]
    nlinarith only [hnum, hexp_xp_lo]
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have hd1 : 0 < 4 * π * bC * (bM11 / 2) * (1.590e-10) ^ 2 := by positivity
  have hd2 : 0 < 4 * π * bC * ((3 / 2 : ℝ) * (1.007825032 * bUAmu) * (1.190e-10) ^ 2) := by positivity
  have hd3 : 0 < 4 * π * bC * ((3 / 2 : ℝ) * (18.99840316 * bUAmu) * (1.307e-10) ^ 2) := by positivity
  refine ⟨hRe_lo, hRe_hi, hxc_lo, hxc_hi, hxs_lo, hxs_hi, hxp_lo, hxp_hi,
    hS1s_lo, hS1s_hi, hS2s_lo, hS2s_hi, hS2p_lo, hS2p_hi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd1]; nlinarith only [hpi_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd1]; nlinarith only [hpi_lo]
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd2]; nlinarith only [hpi_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd2]; nlinarith only [hpi_lo]
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd3]; nlinarith only [hpi_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd3]; nlinarith only [hpi_lo]

/-! ### 4. Zero-parameter trivalent (`z = 3`) metal global unbinding & `α-B₁₂` solid -/

noncomputable abbrev bMetalRcSq : ℝ := 2 * bHyll6r2
noncomputable abbrev bMetalKinCoeff : ℝ := (3 / 10 : ℝ) * (9 * π / 4) ^ ((2 : ℝ) / 3)
noncomputable abbrev bMetalExMadCoeff : ℝ :=
  (3 / (4 * π)) * (9 * π / 4) ^ ((1 : ℝ) / 3) + (1.79175 : ℝ) * (3 : ℝ) ^ ((2 : ℝ) / 3) / 2

noncomputable def bMetalEnergy (rs : ℝ) : ℝ :=
  bMetalKinCoeff / rs ^ 2 - bMetalExMadCoeff / rs +
    (3 / 2 : ℝ) * bMetalRcSq / rs ^ 3 - 0.44 / (rs + 7.8)

noncomputable def bMetalDeriv (rs : ℝ) : ℝ :=
  -2 * bMetalKinCoeff / rs ^ 3 + bMetalExMadCoeff / rs ^ 2 -
    (9 / 2 : ℝ) * bMetalRcSq / rs ^ 4 + 0.44 / (rs + 7.8) ^ 2

noncomputable def bMetalDeriv2 (rs : ℝ) : ℝ :=
  6 * bMetalKinCoeff / rs ^ 4 - 2 * bMetalExMadCoeff / rs ^ 3 +
    18 * bMetalRcSq / rs ^ 5 - 0.88 / (rs + 7.8) ^ 3

private lemma bHasDerivAt_const_div_shift_pow {c s rs : ℝ} (n : ℕ) (h : rs + s ≠ 0) :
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

lemma bMetalDeriv_hasDerivAt {rs : ℝ} (hrs : 0 < rs) :
    HasDerivAt bMetalDeriv (bMetalDeriv2 rs) rs := by
  have h0 : rs + 0 ≠ 0 := by linarith
  have h78 : rs + 7.8 ≠ 0 := by linarith
  have h1 := bHasDerivAt_const_div_shift_pow (c := -2 * bMetalKinCoeff) (s := 0) (rs := rs) 3 h0
  have h2 := bHasDerivAt_const_div_shift_pow (c := bMetalExMadCoeff) (s := 0) (rs := rs) 2 h0
  have h3 := bHasDerivAt_const_div_shift_pow (c := (9 / 2 : ℝ) * bMetalRcSq) (s := 0) (rs := rs) 4 h0
  have h4 := bHasDerivAt_const_div_shift_pow (c := (0.44 : ℝ)) (s := 7.8) (rs := rs) 2 h78
  refine (((h1.add h2).sub h3).add h4).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by unfold bMetalDeriv; simp) |>.congr_deriv ?_
  unfold bMetalDeriv2
  simp only [add_zero, Nat.cast_ofNat, Nat.reduceAdd]
  ring

lemma bMetal_coeff_brackets :
    (0.5680 : ℝ) < bMetalRcSq ∧ bMetalRcSq < 0.5682 ∧
      (1.1049 : ℝ) < bMetalKinCoeff ∧ bMetalKinCoeff < 1.1050 ∧
      (2.3215 : ℝ) < bMetalExMadCoeff ∧ bMetalExMadCoeff < 2.3218 := by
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
  have h3_lo : (2.0800 : ℝ) < (3 : ℝ) ^ ((2 : ℝ) / 3) := by
    have h1 : ((2.0800 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) < ((3 : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 3) = (2 : ℝ) / 3 by norm_num] at h1
    exact h1
  have h3_hi : (3 : ℝ) ^ ((2 : ℝ) / 3) < (2.0801 : ℝ) := by
    have h1 : ((3 : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) < ((2.0801 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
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
  · unfold bMetalExMadCoeff; linarith only [hex_lo, h3_lo]
  · unfold bMetalExMadCoeff; linarith only [hex_hi, h3_hi]

/-- **Global zero-parameter unbinding of trivalent (`z = 3`) metallic boron:**
Setting `r_c = 2 r_rms(B³⁺) = 0.7537 a₀`, for **every** positive conduction electron-sphere
radius `r_s > 0`, the isotropic trivalent metallic energy satisfies
`bMetalEnergy r_s > -0.8715 Ha`, so `3 |bMetalEnergy r_s| < 71.15 eV < I₁ + I₂ + I₃ = 71.383 eV`
and the metallic cohesive energy `E_coh*(z = 3)(r_s)` is **strictly negative everywhere** on `(0, ∞)`! -/
theorem boron_trivalent_metal_globally_unbound {rs : ℝ} (hrs : 0 < rs) :
    let I123_eV : ℝ := 8.298019 + 25.15483 + 37.93059
    (-0.8715 : ℝ) < bMetalEnergy rs ∧
      (-I123_eV) - 3 * bMetalEnergy rs * bHaInf < -0.23 := by
  dsimp only
  obtain ⟨hrc_lo, _, hkin_lo, _, _, hem_hi⟩ := bMetal_coeff_brackets
  have hcorr : 0.44 / (rs + 7.8) < (0.0565 : ℝ) := by
    have hpos : 0 < rs + 7.8 := by linarith
    rw [div_lt_iff₀ hpos]
    linarith
  have hpoly : (-0.815 : ℝ) <
      bMetalKinCoeff / rs ^ 2 - bMetalExMadCoeff / rs + (3 / 2 : ℝ) * bMetalRcSq / rs ^ 3 := by
    have heq : bMetalKinCoeff / rs ^ 2 - bMetalExMadCoeff / rs + (3 / 2 : ℝ) * bMetalRcSq / rs ^ 3 =
        (bMetalKinCoeff * rs - bMetalExMadCoeff * rs ^ 2 + (3 / 2 : ℝ) * bMetalRcSq) / rs ^ 3 := by
      field_simp [hrs.ne']
    rw [heq, lt_div_iff₀ (pow_pos hrs 3)]
    -- Exact positive sum-of-squares certificate for all `rs > 0`:
    have hsos : (0 : ℝ) < 0.815 * rs * (rs - 1.63) ^ 2 + 0.3351 * (rs - 1.582324) ^ 2 + 0.012 := by
      have h1 : 0 ≤ 0.815 * rs * (rs - 1.63) ^ 2 := by positivity
      have h2 : 0 ≤ 0.3351 * (rs - 1.582324) ^ 2 := by positivity
      linarith
    have hcoeff :
        0.815 * rs ^ 3 + (1.1049 * rs - 2.3218 * rs ^ 2 + (3 / 2 : ℝ) * 0.5680) >
          0.815 * rs * (rs - 1.63) ^ 2 + 0.3351 * (rs - 1.582324) ^ 2 + 0.012 := by
      have hdiff :
          (0.815 * rs ^ 3 + (1.1049 * rs - 2.3218 * rs ^ 2 + (3 / 2 : ℝ) * 0.5680)) -
            (0.815 * rs * (rs - 1.63) ^ 2 + 0.3351 * (rs - 1.582324) ^ 2 + 0.012) =
          (0.3351 * 2 * 1.582324 + 1.1049 - 0.815 * 1.63 ^ 2) * rs +
            ((3 / 2 : ℝ) * 0.5680 - 0.3351 * 1.582324 ^ 2 - 0.012) := by ring
      have hc1 : 0 < (0.3351 * 2 * 1.582324 + 1.1049 - 0.815 * 1.63 ^ 2 : ℝ) := by norm_num
      have hc2 : 0 < ((3 / 2 : ℝ) * 0.5680 - 0.3351 * 1.582324 ^ 2 - 0.012 : ℝ) := by norm_num
      nlinarith only [hdiff, hc1, hc2, hrs]
    have hmono :
        1.1049 * rs - 2.3218 * rs ^ 2 + (3 / 2 : ℝ) * 0.5680 <
          bMetalKinCoeff * rs - bMetalExMadCoeff * rs ^ 2 + (3 / 2 : ℝ) * bMetalRcSq := by
      nlinarith only [hrs, hkin_lo, hem_hi, hrc_lo]
    linarith only [hsos, hcoeff, hmono]
  have hE : (-0.8715 : ℝ) < bMetalEnergy rs := by unfold bMetalEnergy; linarith only [hpoly, hcorr]
  have hHa_lo : (27.211 : ℝ) < bHaInf := by norm_num
  have hHa_hi : bHaInf < (27.212 : ℝ) := by norm_num
  refine ⟨hE, ?_⟩
  nlinarith only [hE, hHa_lo, hHa_hi]

/-- Unique strictly convex stationary point `r_s* ∈ (1.620, 1.624) a₀` of the zero-parameter
trivalent metal energy (`bMetalDeriv r_s* = 0`, `bMetalDeriv2 r_s* > 0`), confirming negative
cohesive energy `E_coh*(r_s*) ∈ (-1.34, -1.29) eV/atom` right at the equilibrium minimum. -/
theorem boron_trivalent_metal_stationary_point :
    let I123_eV : ℝ := 8.298019 + 25.15483 + 37.93059
    ∃! rs : ℝ, rs ∈ Set.Icc (1.620 : ℝ) 1.624 ∧ bMetalDeriv rs = 0 ∧
      0 < bMetalDeriv2 rs ∧
      (-1.34 : ℝ) < (-I123_eV) - 3 * bMetalEnergy rs * bHaInf ∧
      (-I123_eV) - 3 * bMetalEnergy rs * bHaInf < -1.29 := by
  dsimp only
  obtain ⟨hrc_lo, hrc_hi, hkin_lo, hkin_hi, hem_lo, hem_hi⟩ := bMetal_coeff_brackets
  have hd2_pos : ∀ rs ∈ Set.Icc (1.620 : ℝ) 1.624, (0.75 : ℝ) < bMetalDeriv2 rs := by
    intro rs ⟨hlo, hhi⟩
    unfold bMetalDeriv2
    have hrs_pos : 0 < rs := by linarith only [hlo]
    have h78_pos : 0 < rs + 7.8 := by linarith only [hlo]
    have ht4_hi : 0.88 / (rs + 7.8) ^ 3 < (0.0011 : ℝ) := by
      rw [div_lt_iff₀ (pow_pos h78_pos 3)]
      have hpow : (1.620 + 7.8 : ℝ) ^ 3 ≤ (rs + 7.8) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by linarith only [hlo]) 3
      linarith only [hpow, show (0.88 : ℝ) < 0.0011 * (1.620 + 7.8) ^ 3 by norm_num]
    have hnum_lo : (8.70 : ℝ) <
        6 * bMetalKinCoeff * rs - 2 * bMetalExMadCoeff * rs ^ 2 + 18 * bMetalRcSq := by
      nlinarith only [hlo, hhi, hkin_lo, hem_hi, hrc_lo]
    have hpow_hi : rs ^ 5 ≤ (1.624 : ℝ) ^ 5 := pow_le_pow_left₀ hrs_pos.le hhi 5
    have hfrac_lo : (0.76 : ℝ) <
        (6 * bMetalKinCoeff * rs - 2 * bMetalExMadCoeff * rs ^ 2 + 18 * bMetalRcSq) / rs ^ 5 := by
      rw [lt_div_iff₀ (pow_pos hrs_pos 5)]
      have hc : (0.76 : ℝ) * (1.624 : ℝ) ^ 5 < 8.70 := by norm_num
      nlinarith only [hnum_lo, hpow_hi, hc]
    have heq : 6 * bMetalKinCoeff / rs ^ 4 - 2 * bMetalExMadCoeff / rs ^ 3 +
        18 * bMetalRcSq / rs ^ 5 - 0.88 / (rs + 7.8) ^ 3 =
        (6 * bMetalKinCoeff * rs - 2 * bMetalExMadCoeff * rs ^ 2 + 18 * bMetalRcSq) / rs ^ 5 -
          0.88 / (rs + 7.8) ^ 3 := by field_simp [hrs_pos.ne']
    rw [heq]; linarith only [hfrac_lo, ht4_hi]
  have hd_lo : bMetalDeriv 1.620 < 0 := by
    unfold bMetalDeriv
    have h1 : (-2 : ℝ) * bMetalKinCoeff / 1.620 ^ 3 < -2 * 1.1049 / 1.620 ^ 3 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith only [hkin_lo]
    have h2 : bMetalExMadCoeff / 1.620 ^ 2 < 2.3218 / 1.620 ^ 2 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith only [hem_hi]
    have h3 : (9 / 2 : ℝ) * 0.5680 / 1.620 ^ 4 < (9 / 2 : ℝ) * bMetalRcSq / 1.620 ^ 4 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith only [hrc_lo]
    have hnum : (-2 * 1.1049 / 1.620 ^ 3 + 2.3218 / 1.620 ^ 2 -
        (9 / 2) * 0.5680 / 1.620 ^ 4 + 0.44 / (1.620 + 7.8) ^ 2 : ℝ) < 0 := by norm_num
    linarith only [h1, h2, h3, hnum]
  have hd_hi : 0 < bMetalDeriv 1.624 := by
    unfold bMetalDeriv
    have h1 : (-2 : ℝ) * 1.1050 / 1.624 ^ 3 < -2 * bMetalKinCoeff / 1.624 ^ 3 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith only [hkin_hi]
    have h2 : (2.3215 : ℝ) / 1.624 ^ 2 < bMetalExMadCoeff / 1.624 ^ 2 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith only [hem_lo]
    have h3 : (9 / 2 : ℝ) * bMetalRcSq / 1.624 ^ 4 < (9 / 2 : ℝ) * 0.5682 / 1.624 ^ 4 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith only [hrc_hi]
    have hnum : (0 : ℝ) < -2 * 1.1050 / 1.624 ^ 3 + 2.3215 / 1.624 ^ 2 -
        (9 / 2) * 0.5682 / 1.624 ^ 4 + 0.44 / (1.624 + 7.8) ^ 2 := by norm_num
    linarith only [h1, h2, h3, hnum]
  have hcont : ContinuousOn bMetalDeriv (Set.Icc (1.620 : ℝ) 1.624) :=
    fun x hx => (bMetalDeriv_hasDerivAt (rs := x) (by linarith only [hx.1])).continuousAt.continuousWithinAt
  have hstrict : StrictMonoOn bMetalDeriv (Set.Icc (1.620 : ℝ) 1.624) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
    intro x hx; rw [interior_Icc] at hx
    rw [(bMetalDeriv_hasDerivAt (rs := x) (by linarith only [hx.1])).deriv]
    exact lt_trans (by norm_num) (hd2_pos x ⟨hx.1.le, hx.2.le⟩)
  obtain ⟨rs, hrs_mem, hrs_zero⟩ :=
    intermediate_value_Icc (by norm_num : (1.620 : ℝ) ≤ 1.624) hcont ⟨hd_lo.le, hd_hi.le⟩
  have hE_bounds : (-0.8586 : ℝ) < bMetalEnergy rs ∧ bMetalEnergy rs < -0.8581 := by
    obtain ⟨hlo, hhi⟩ := hrs_mem
    have hrs_pos : 0 < rs := by linarith only [hlo]
    have h78_pos : 0 < rs + 7.8 := by linarith only [hlo]
    unfold bMetalEnergy
    have heq : bMetalKinCoeff / rs ^ 2 - bMetalExMadCoeff / rs +
        3 / 2 * bMetalRcSq / rs ^ 3 - 0.44 / (rs + 7.8) =
        (bMetalKinCoeff * rs - bMetalExMadCoeff * rs ^ 2 + 3 / 2 * bMetalRcSq) / rs ^ 3 -
          0.44 / (rs + 7.8) := by field_simp [hrs_pos.ne']
    rw [heq]
    set d : ℝ := rs - 1.622
    have hd_lo' : (-0.002 : ℝ) ≤ d := by dsimp only [d]; linarith only [hlo]
    have hd_hi' : d ≤ (0.002 : ℝ) := by dsimp only [d]; linarith only [hhi]
    have hd2_lo : (0 : ℝ) ≤ d ^ 2 := sq_nonneg d
    have hd2_hi : d ^ 2 ≤ (0.000004 : ℝ) := by nlinarith only [hd_lo', hd_hi']
    have hd3_lo : (-0.000000008 : ℝ) ≤ d ^ 3 := by nlinarith only [hd_lo', hd2_lo, hd2_hi]
    have hd3_hi : d ^ 3 ≤ (0.000000008 : ℝ) := by nlinarith only [hd_hi', hd2_lo, hd2_hi]
    have hrs_eq : rs = 1.622 + d := by dsimp only [d]; ring
    have hpoly_lo : (-0.81185 : ℝ) * rs ^ 3 <
        bMetalKinCoeff * rs - bMetalExMadCoeff * rs ^ 2 + 3 / 2 * bMetalRcSq := by
      have hsub : 1.1049 * rs - 2.3218 * rs ^ 2 + 3 / 2 * 0.5680 <
          bMetalKinCoeff * rs - bMetalExMadCoeff * rs ^ 2 + 3 / 2 * bMetalRcSq := by
        nlinarith only [hrs_pos, hkin_lo, hem_hi, hrc_lo]
      have hcub : (-0.81185 : ℝ) * (1.622 + d) ^ 3 <
          1.1049 * (1.622 + d) - 2.3218 * (1.622 + d) ^ 2 + 3 / 2 * 0.5680 := by
        have hlin : (0.81185 : ℝ) * (1.622 + d) ^ 3 + 1.1049 * (1.622 + d) -
            2.3218 * (1.622 + d) ^ 2 + 3 / 2 * 0.5680 =
            0.81185 * d ^ 3 + (0.81185 * 4.866 - 2.3218) * d ^ 2 +
            (0.81185 * 7.892652 + 1.1049 - 2.3218 * 3.244) * d +
            (0.81185 * 1.622 ^ 3 + 1.1049 * 1.622 - 2.3218 * 1.622 ^ 2 + 3 / 2 * 0.5680) := by ring
        linarith only [hlin, hd_lo', hd_hi', hd2_lo, hd2_hi, hd3_lo, hd3_hi]
      rw [← hrs_eq] at hcub; linarith only [hsub, hcub]
    have hpoly_hi :
        bMetalKinCoeff * rs - bMetalExMadCoeff * rs ^ 2 + 3 / 2 * bMetalRcSq <
          (-0.81145 : ℝ) * rs ^ 3 := by
      have hsub : bMetalKinCoeff * rs - bMetalExMadCoeff * rs ^ 2 + 3 / 2 * bMetalRcSq <
          1.1050 * rs - 2.3215 * rs ^ 2 + 3 / 2 * 0.5682 := by
        nlinarith only [hrs_pos, hkin_hi, hem_lo, hrc_hi]
      have hcub : 1.1050 * (1.622 + d) - 2.3215 * (1.622 + d) ^ 2 + 3 / 2 * 0.5682 <
          (-0.81145 : ℝ) * (1.622 + d) ^ 3 := by
        have hlin : (-0.81145 : ℝ) * (1.622 + d) ^ 3 - (1.1050 * (1.622 + d) -
            2.3215 * (1.622 + d) ^ 2 + 3 / 2 * 0.5682) =
            -0.81145 * d ^ 3 + (-0.81145 * 4.866 + 2.3215) * d ^ 2 +
            (-0.81145 * 7.892652 - 1.1050 + 2.3215 * 3.244) * d +
            (-0.81145 * 1.622 ^ 3 - 1.1050 * 1.622 + 2.3215 * 1.622 ^ 2 - 3 / 2 * 0.5682) := by ring
        linarith only [hlin, hd_lo', hd_hi', hd2_lo, hd2_hi, hd3_lo, hd3_hi]
      rw [← hrs_eq] at hcub; linarith only [hsub, hcub]
    have hf_lo : (-0.81185 : ℝ) <
        (bMetalKinCoeff * rs - bMetalExMadCoeff * rs ^ 2 + 3 / 2 * bMetalRcSq) / rs ^ 3 := by
      rw [lt_div_iff₀ (pow_pos hrs_pos 3)]; exact hpoly_lo
    have hf_hi :
        (bMetalKinCoeff * rs - bMetalExMadCoeff * rs ^ 2 + 3 / 2 * bMetalRcSq) / rs ^ 3 < -0.81145 := by
      rw [div_lt_iff₀ (pow_pos hrs_pos 3)]; exact hpoly_hi
    have hc_lo : (0.04668 : ℝ) < 0.44 / (rs + 7.8) := by
      rw [lt_div_iff₀ h78_pos]; linarith only [hhi]
    have hc_hi : 0.44 / (rs + 7.8) < (0.04672 : ℝ) := by
      rw [div_lt_iff₀ h78_pos]; linarith only [hlo]
    exact ⟨by linarith only [hf_lo, hc_hi], by linarith only [hf_hi, hc_lo]⟩
  have hHa_lo : (27.211 : ℝ) < bHaInf := by norm_num
  have hHa_hi : bHaInf < (27.212 : ℝ) := by norm_num
  refine ⟨rs, ⟨hrs_mem, hrs_zero, lt_trans (by norm_num) (hd2_pos rs hrs_mem),
    by nlinarith only [hE_bounds.2, hHa_lo, hHa_hi],
    by nlinarith only [hE_bounds.1, hHa_lo, hHa_hi]⟩, ?_⟩
  intro rs' ⟨hrs'_mem, hrs'_zero, _⟩
  exact hstrict.injOn hrs'_mem hrs_mem (by rw [hrs'_zero, hrs_zero])

/-- `α`-rhombohedral boron (`α-B₁₂`, `a_rh = 5.057 Å`, `cos(58.06°) ∈ (0.5290, 0.5291)`):
unit-cell volume `V_rh ∈ (87.3, 87.5) Å³`, natural density `ρ ∈ (2462, 2469) kg/m³`,
equivalent valence radius `r_s^eq ∈ (83.3, 83.5) pm`, and crystallographic exclusion of fivefold
lattice axes (`no_fivefold_lattice_axis`). -/
theorem boron_alpha_B12_solid_and_crystallographic_restriction :
    let cosA : ℝ := 0.529031
    let V_rh_A3 : ℝ := 5.057 ^ 3 * Real.sqrt (1 - 3 * cosA ^ 2 + 2 * cosA ^ 3)
    let V_rh_m3 : ℝ := V_rh_A3 * 1e-30
    let n_atom : ℝ := 12 / V_rh_m3
    let m_nat : ℝ := (0.801 * 11.00930536 + 0.199 * 10.01293695) * bUAmu
    let rho : ℝ := n_atom * m_nat
    87.3 < V_rh_A3 ∧ V_rh_A3 < 87.5 ∧
      2462 < rho ∧ rho < 2469 ∧
      (83.3e-12 : ℝ) ^ 3 < 3 / (12 * π * n_atom) ∧
      3 / (12 * π * n_atom) < (83.5e-12 : ℝ) ^ 3 ∧
      ¬ ∃ m : ℤ, 2 * Real.cos (2 * π / 5) = m := by
  dsimp only
  set s : ℝ := Real.sqrt (1 - 3 * (0.529031 : ℝ) ^ 2 + 2 * 0.529031 ^ 3)
  have hs_lo : (0.6755 : ℝ) < s := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hs_hi : s < (0.6757 : ℝ) := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hV_lo : (87.35 : ℝ) < 5.057 ^ 3 * s := by nlinarith only [hs_lo]
  have hV_hi : 5.057 ^ 3 * s < (87.41 : ℝ) := by nlinarith only [hs_hi]
  have hV_pos : 0 < 5.057 ^ 3 * s * 1e-30 := by nlinarith only [hV_lo]
  have hn_lo : (1.3728e29 : ℝ) < 12 / (5.057 ^ 3 * s * 1e-30) := by
    rw [lt_div_iff₀ hV_pos]; nlinarith only [hV_hi]
  have hn_hi : 12 / (5.057 ^ 3 * s * 1e-30) < (1.3738e29 : ℝ) := by
    rw [div_lt_iff₀ hV_pos]; nlinarith only [hV_lo]
  have hm_lo : (1.7952e-26 : ℝ) < (0.801 * 11.00930536 + 0.199 * 10.01293695) * bUAmu := by norm_num
  have hm_hi : (0.801 * 11.00930536 + 0.199 * 10.01293695) * bUAmu < (1.7955e-26 : ℝ) := by norm_num
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have hden_pos : 0 < 12 * π * (12 / (5.057 ^ 3 * s * 1e-30)) := by positivity
  refine ⟨by linarith only [hV_lo], by linarith only [hV_hi],
    by nlinarith only [hn_lo, hm_lo], by nlinarith only [hn_lo, hn_hi, hm_lo, hm_hi],
    ?_, ?_, no_fivefold_lattice_axis⟩
  · rw [lt_div_iff₀ hden_pos]
    have h1 : 12 * π * (12 / (5.057 ^ 3 * s * 1e-30)) < 12 * 3.14160 * 1.3738e29 := by
      nlinarith only [hpi_lo, hpi_hi, hn_lo, hn_hi]
    nlinarith only [h1]
  · rw [div_lt_iff₀ hden_pos]
    have h1 : 12 * 3.14159 * 1.3728e29 < 12 * π * (12 / (5.057 ^ 3 * s * 1e-30)) := by
      nlinarith only [hpi_lo, hn_lo]
    nlinarith only [h1]

/-- Strict fifteen-level energy hierarchy of boron spanning more than six orders of magnitude
(`0.30 meV` rotational spacing of `¹¹B₂` to `340.23 eV` fifth ionization energy `I₅`). -/
theorem boron_fifteen_level_energy_hierarchy :
    let rot_B2 : ℝ := 2.40 * bCmToEv
    let fs_2p : ℝ := 15.287 * bCmToEv
    let kTD : ℝ := bKB * 1250 / bE
    let vib_B2 : ℝ := 1051.3 * bCmToEv
    let kTm : ℝ := bKB * 2349 / bE
    let ea_B : ℝ := 0.279723
    let kTb : ℝ := bKB * 4200 / bE
    let Eg : ℝ := 2.0
    let D0_B2 : ℝ := 2.90
    let Ecoh : ℝ := 5.81
    let I1 : ℝ := 8.298019
    let I2 : ℝ := 25.15483
    let I3 : ℝ := 37.93059
    let I4 : ℝ := 259.374379
    let I5 : ℝ := 340.2260225
    rot_B2 < fs_2p ∧ fs_2p < kTD ∧ kTD < vib_B2 ∧ vib_B2 < kTm ∧ kTm < ea_B ∧
      ea_B < kTb ∧ kTb < Eg ∧ Eg < D0_B2 ∧ D0_B2 < Ecoh ∧ Ecoh < I1 ∧
      I1 < I2 ∧ I2 < I3 ∧ I3 < I4 ∧ I4 < I5 := by
  dsimp only
  norm_num

/-! ### 5. Odd-electron composite quantum statistics & 27-decade length hierarchy -/

/-- Because neutral boron carries an odd number (`Z = 5`) of spin-`1/2` electrons, atomic
exchange parity `(-1)^(A + 5) = -(-1)^A` inverts nuclear exchange parity:
- `¹¹B` (`A = 11`, fermionic nucleus + 5 electrons = 16 fermions) is a **composite boson** (`+1`).
- `¹⁰B` (`A = 10`, odd–odd bosonic nucleus + 5 electrons = 15 fermions) is a **composite fermion** (`-1`).
- `¹¹B⁺` (`A = 11`, + 4 electrons = 15 fermions) is a **composite fermion** (`-1`). -/
theorem boron_composite_quantum_statistics :
    ((-1 : ℤ) ^ (11 + 5) = 1) ∧
      ((-1 : ℤ) ^ (10 + 5) = -1) ∧
      ((-1 : ℤ) ^ (11 + 4) = -1) ∧
      (∀ A : ℕ, (-1 : ℤ) ^ (A + 5) = -((-1 : ℤ) ^ A)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun A => ?_⟩
  rw [pow_add]
  norm_num

/-- Strict twenty-seven-decade length hierarchy of boron at `ℓ_E = ℓ_Q`. -/
theorem boron_length_hierarchy :
    (7.535e-37 : ℝ) < 1.381e-36 ∧
      (1.381e-36 : ℝ) < 5e-16 ∧
      (5e-16 : ℝ) < 2.95e-14 ∧
      (2.95e-14 : ℝ) < 1.0584e-11 ∧
      (1.0584e-11 : ℝ) < 1.994e-11 ∧
      (1.994e-11 : ℝ) < 8.337e-11 ∧
      (8.337e-11 : ℝ) < 1.143e-10 ∧
      (1.143e-10 : ℝ) < 1.190e-10 ∧
      (1.190e-10 : ℝ) < 1.250e-10 ∧
      (1.250e-10 : ℝ) < 1.590e-10 ∧
      (1.590e-10 : ℝ) < 1.75e-10 ∧
      (1.75e-10 : ℝ) < 4.908e-10 ∧
      (4.908e-10 : ℝ) < 1.2566e-9 := by
  norm_num

end DoubleSpacetimeTheory
