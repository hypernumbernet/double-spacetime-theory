import DoubleSpacetimeTheory.ElectronShell.LithiumSpectrum
import DoubleSpacetimeTheory.ElectronShell.HeliumResponse
import Mathlib.Analysis.Complex.ExponentialBounds

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Lithium electromagnetic responses, Li₂ dimer bonding, BCC metallic Fermi sea,
# inverted composite quantum statistics, and scale hierarchy

This module formalizes Sections 6–8 of `papers/atoms/dst-lithium.tex` inside double
spacetime theory (DST), reusing the shared CODATA constants (`li*`) and certified
Hylleraas `Li⁺` moments (`liHyll3*`, `liHyll6*`) from `Lithium` and `LithiumSpectrum`:

1. Shared exponential decomposition helpers (`lt_exp_of_decomp`, `exp_lt_of_decomp`)
   for two-center Slater overlap bounds (`overlap1s` and `overlap2s`).
2. Closed-core `Li⁺` Langevin diamagnetic susceptibility (`χ_m`).
3. Core (`Li⁺` 1-, 3-, and 6-term) vs. valence (`Li` `2s → 2p`) static dipole polarizability
   (`α_d`) and London `C₆`.
4. Covalent dimer `Li₂` core-overlap suppression (`S_{1s} ∈ (9.5 × 10⁻⁵, 9.8 × 10⁻⁵)`)
   and spectroscopic constants (`B_e`, `ZPE`, `D₀`).
5. Metallic BCC lithium free-electron Fermi sea (`d_nn`, `n_e`, `ρ`, `r_s`, `k_F`, `E_F`,
   `T_F`, `χ_P`).
6. Inverted composite quantum statistics (`⁷Li` boson vs. `⁶Li` fermion) and 27-decade
   length hierarchy.
-/

open Real

namespace DoubleSpacetimeTheory

/-! ### 0. Shared exponential decomposition helpers for two-center Slater overlaps -/

/-- Lower bound on `exp x` via `x > n + r` (`n : ℕ`), `exp 1 > 2.7182818283`, and a lower bound
`fr < exp r`. -/
lemma lt_exp_of_decomp {x r fr B : ℝ} (n : ℕ)
    (hx : (n : ℝ) + r < x) (hfr_pos : 0 < fr) (hfr : fr < Real.exp r)
    (hB : B < (2.7182818283 : ℝ) ^ n * fr) :
    B < Real.exp x := by
  have hexpn : (2.7182818283 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
    rw [show (n : ℝ) = (n : ℝ) * 1 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le n
  have h1 : Real.exp ((n : ℝ) + r) < Real.exp x := Real.exp_lt_exp.mpr hx
  rw [Real.exp_add] at h1
  have h2 : (2.7182818283 : ℝ) ^ n * fr < Real.exp (n : ℝ) * Real.exp r := by
    have hpow : (0 : ℝ) < (2.7182818283 : ℝ) ^ n := by positivity
    nlinarith [hexpn, hfr, Real.exp_pos (n : ℝ), Real.exp_pos r, hpow, hfr_pos]
  exact lt_trans (lt_trans hB h2) h1

/-- Upper bound on `exp x` via `x < n + r` (`n : ℕ`), `exp 1 < 2.7182818286`, and an upper bound
`exp r < fr`. -/
lemma exp_lt_of_decomp {x r fr B : ℝ} (n : ℕ)
    (hx : x < (n : ℝ) + r) (hfr : Real.exp r < fr)
    (hB : (2.7182818286 : ℝ) ^ n * fr < B) :
    Real.exp x < B := by
  have hexpn : Real.exp (n : ℝ) ≤ (2.7182818286 : ℝ) ^ n := by
    rw [show (n : ℝ) = (n : ℝ) * 1 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le n
  have h1 : Real.exp x < Real.exp ((n : ℝ) + r) := Real.exp_lt_exp.mpr hx
  rw [Real.exp_add] at h1
  have h2 : Real.exp (n : ℝ) * Real.exp r < (2.7182818286 : ℝ) ^ n * fr := by
    have hpow : (0 : ℝ) < (2.7182818286 : ℝ) ^ n := by positivity
    nlinarith [hexpn, hfr, Real.exp_pos (n : ℝ), Real.exp_pos r, hpow]
  exact lt_trans (lt_trans h1 h2) hB

/-! ### 1. Closed-core `Li⁺` Langevin diamagnetic susceptibility -/

/-- CODATA 2018 molar Langevin diamagnetic susceptibility brackets for the closed-shell `Li⁺`
core (`1s² ¹S₀`) from the certified 6-term Hylleraas ground state in SI (`m³/mol`) and cgs
(`cm³/mol`), together with the `2.67 ×` radial-variance contraction relative to neutral `He`. -/
theorem lithium_ion_diamagnetic_susceptibility_brackets :
    let pref : ℝ := liNA * liMu0 * liE ^ 2 * liA0 ^ 2 / (6 * liMe)
    -- Certified 6-term Hylleraas He moment from HeliumSpectrum
    let S6_he : ℝ := 671083 / 400000
    let T6_he : ℝ := 3084893 / 2000000
    let V6_he : ℝ := -87712273 / 16000000
    let k6_he : ℝ := -V6_he / (2 * T6_he)
    let r2_he : ℝ := (25228659 / 2000000 : ℝ) / (S6_he * k6_he ^ 2)
    let chi_SI : ℝ := -pref * liHyll6r2
    let chi_cgs : ℝ := chi_SI * 1e6 / (4 * π)
    (-8.89e-12 : ℝ) < chi_SI ∧ chi_SI < -8.88e-12 ∧
      (-7.08e-7 : ℝ) < chi_cgs ∧ chi_cgs < -7.06e-7 ∧
      2.66 < r2_he / liHyll6r2 ∧ r2_he / liHyll6r2 < 2.67 := by
  dsimp only
  have hpi_lo : (3.1415 : ℝ) < π := pi_gt_d4
  have hpi_hi : π < (3.1416 : ℝ) := pi_lt_d4
  have hpi_pos : (0 : ℝ) < 4 * π := by linarith
  refine ⟨by norm_num, by norm_num, ?_, ?_, by norm_num, by norm_num⟩
  · rw [lt_div_iff₀ hpi_pos]; nlinarith
  · rw [div_lt_iff₀ hpi_pos]; nlinarith

/-! ### 2. Core vs. valence static electric dipole polarizability and London `C₆` -/

/-- Two-parameter variational static dipole polarizability formula for a two-electron `¹S₀` state. -/
noncomputable abbrev liTwoParamPol (r2 s1 b1 b2 : ℝ) : ℝ :=
  let A11 : ℝ := 2
  let A12 : ℝ := (4 / 3 : ℝ) * s1
  let A22 : ℝ := 2 * r2
  4 * (A22 * b1 ^ 2 - 2 * A12 * b1 * b2 + A11 * b2 ^ 2) / (A11 * A22 - A12 ^ 2)

/-- Exact 1-term rational (`9 / (43/16)⁴ = 589824 / 3418801`), 3-term Hylleraas, and 6-term
Hylleraas two-parameter variational static dipole polarizability of `Li⁺` (`1s² ¹S₀`). -/
theorem lithium_ion_polarizability_brackets :
    let alpha1 : ℝ := 9 / (43 / 16 : ℝ) ^ 4
    let D3 : ℝ := 4 * liHyll3r2 - ((4 / 3 : ℝ) * liHyll3s1) ^ 2
    let alpha3 : ℝ := liTwoParamPol liHyll3r2 liHyll3s1 liHyll3b1 liHyll3b2
    let D6 : ℝ := 4 * liHyll6r2 - ((4 / 3 : ℝ) * liHyll6s1) ^ 2
    let alpha6 : ℝ := liTwoParamPol liHyll6r2 liHyll6s1 liHyll6b1 liHyll6b2
    alpha1 = 589824 / 3418801 ∧
      0.1725 < alpha1 ∧ alpha1 < 0.1726 ∧
      0 < D3 ∧ 0.1878 < alpha3 ∧ alpha3 < 0.1879 ∧
      0 < D6 ∧ 0.1939 < alpha6 ∧ alpha6 < 0.1941 ∧
      0.155 < (27 / 43 : ℝ) ^ 4 ∧ (27 / 43 : ℝ) ^ 4 < 0.156 := by
  dsimp only
  norm_num [liTwoParamPol]

/-- Neutral `Li` `2s → 2p` resonance dipole polarizability and London `C₆` dispersion brackets. -/
theorem lithium_valence_polarizability_and_C6 :
    let dE_dst : ℝ := -7.350391 - (-7.417913)
    let dip2_dst : ℝ := 17.820028
    let f_dst : ℝ := (2 / 3 : ℝ) * dE_dst * dip2_dst
    let alpha_dst : ℝ := f_dst / dE_dst ^ 2
    let C6_dst : ℝ := (3 / 4 : ℝ) * dE_dst * alpha_dst ^ 2
    let dE_nist : ℝ := 0.067907
    let alpha_2lvl : ℝ := 0.7470 / dE_nist ^ 2
    let C6_london : ℝ := (3 / 4 : ℝ) * dE_nist * (164.11 : ℝ) ^ 2
    0.802 < f_dst ∧ f_dst < 0.803 ∧
      175.8 < alpha_dst ∧ alpha_dst < 176.1 ∧
      1566 < C6_dst ∧ C6_dst < 1570 ∧
      161.9 < alpha_2lvl ∧ alpha_2lvl < 162.1 ∧
      0.986 < alpha_2lvl / 164.11 ∧
      (845 : ℝ) < 164.11 / 0.1940 ∧
      (118 : ℝ) < 164.11 / 1.3832 ∧
      1371 < C6_london ∧ C6_london < 1372 := by
  dsimp only
  norm_num [liTwoParamPol]

/-! ### 3. Covalent dimer `Li₂`: core-overlap suppression, rigid rotor, and dissociation -/

/-- Exact exponential core-overlap suppression in `Li₂` at `R_e = 2.6729 Å = 5.0510 a₀` with
unified `1s` core exponent `a = 43/16`, together with rigid-rotor constants `B_e(⁷Li₂)` and
`B_e(⁶Li₂)` and dissociation energy `D₀ = D_e - E_ZPE ∈ (1.034, 1.035) eV`. -/
theorem lithium_dimer_core_overlap_and_spectroscopy :
    let m_atom7 : ℝ := 7.0160034366 * liUAmu
    let m_atom6 : ℝ := 6.0151228874 * liUAmu
    let Re_m : ℝ := 2.6729e-10
    let Re_a0 : ℝ := Re_m / liA0
    let x_core : ℝ := (43 / 16 : ℝ) * Re_a0
    let Be7 : ℝ := liHbar / (4 * π * liC * (m_atom7 / 2) * Re_m ^ 2) / 100
    let Be6 : ℝ := liHbar / (4 * π * liC * (m_atom6 / 2) * Re_m ^ 2) / 100
    let ZPE_cm : ℝ := (1 / 2 : ℝ) * 351.43 - (1 / 4 : ℝ) * 2.595
    let D0_cm : ℝ := 8516.6 - ZPE_cm
    let cm_to_eV : ℝ := liH * liC * 100 / liE
    5.050 < Re_a0 ∧ Re_a0 < 5.052 ∧
      13.574 < x_core ∧ x_core < 13.575 ∧
      9.5e-5 < overlap1s x_core ∧ overlap1s x_core < 9.8e-5 ∧
      0.6726 < Be7 ∧ Be7 < 0.6727 ∧
      0.7845 < Be6 ∧ Be6 < 0.7846 ∧
      175.0 < ZPE_cm ∧ ZPE_cm < 175.1 ∧
      0.0217 < ZPE_cm * cm_to_eV ∧ ZPE_cm * cm_to_eV < 0.0218 ∧
      1.034 < D0_cm * cm_to_eV ∧ D0_cm * cm_to_eV < 1.035 := by
  dsimp only
  have hpi_lo : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := pi_lt_d6
  set x := (43 / 16 : ℝ) * (2.6729e-10 / liA0)
  have hx_lo : (13.574 : ℝ) < x := by norm_num [x]
  have hx_hi : x < (13.575 : ℝ) := by norm_num [x]
  have hexp_frac_lo : (1.775 : ℝ) < Real.exp 0.574 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (0.574 : ℝ)) (by norm_num) 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
    norm_num [Nat.factorial] at hsum ⊢; linarith
  have hexp_frac_hi : Real.exp 0.575 < (1.778 : ℝ) := by
    have hb := Real.exp_bound (x := (0.575 : ℝ)) (by norm_num) (n := 5) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hb
    have hle := (abs_le.mp hb).2; norm_num [Nat.factorial] at hle; linarith
  have hexp_x_lo : (785000 : ℝ) < Real.exp x :=
    lt_exp_of_decomp 13 (by linarith) (by norm_num) hexp_frac_lo (by norm_num)
  have hexp_x_hi : Real.exp x < (788000 : ℝ) :=
    exp_lt_of_decomp 13 (by linarith) hexp_frac_hi (by norm_num)
  have hov_lo : (9.5e-5 : ℝ) < overlap1s x := by
    unfold overlap1s
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos x)]
    have hpoly : (75.9 : ℝ) < 1 + x + x ^ 2 / 3 := by nlinarith only [hx_lo]
    have hmul := mul_lt_mul_of_pos_left hexp_x_hi (by norm_num : (0 : ℝ) < 9.5e-5)
    norm_num at hmul; linarith
  have hov_hi : overlap1s x < (9.8e-5 : ℝ) := by
    unfold overlap1s
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos x)]
    have hpoly : 1 + x + x ^ 2 / 3 < (76.1 : ℝ) := by nlinarith only [hx_lo, hx_hi]
    have hmul := mul_lt_mul_of_pos_left hexp_x_lo (by norm_num : (0 : ℝ) < 9.8e-5)
    norm_num at hmul; linarith
  have hden7 : 0 < 4 * π * liC * (7.0160034366 * liUAmu / 2) * (2.6729e-10 : ℝ) ^ 2 := by positivity
  have hden6 : 0 < 4 * π * liC * (6.0151228874 * liUAmu / 2) * (2.6729e-10 : ℝ) ^ 2 := by positivity
  refine ⟨by norm_num, by norm_num, hx_lo, hx_hi, hov_lo, hov_hi, ?_, ?_, ?_, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hden7]
    have : (0.6726 : ℝ) * 100 * (4 * 3.141593 * liC * (7.0160034366 * liUAmu / 2) * (2.6729e-10) ^ 2) < liHbar := by norm_num
    nlinarith
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hden7]
    have : liHbar < (0.6727 : ℝ) * 100 * (4 * 3.141592 * liC * (7.0160034366 * liUAmu / 2) * (2.6729e-10) ^ 2) := by norm_num
    nlinarith
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hden6]
    have : (0.7845 : ℝ) * 100 * (4 * 3.141593 * liC * (6.0151228874 * liUAmu / 2) * (2.6729e-10) ^ 2) < liHbar := by norm_num
    nlinarith
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hden6]
    have : liHbar < (0.7846 : ℝ) * 100 * (4 * 3.141592 * liC * (6.0151228874 * liUAmu / 2) * (2.6729e-10) ^ 2) := by norm_num
    nlinarith

/-! ### 4. Metallic BCC lithium free-electron Fermi sea -/

/-- Free-electron Fermi-sea parameters of room-temperature BCC metallic lithium (`a = 3.510 Å`,
2 atoms per cubic unit cell, natural atomic weight `6.941 u`). -/
theorem lithium_bcc_metal_fermi_brackets :
    let a_bcc : ℝ := 3.510e-10
    let n_e : ℝ := 2 / a_bcc ^ 3
    let rho : ℝ := n_e * (6.941 * liUAmu)
    let rs3 : ℝ := 3 / (4 * π * n_e)
    let kF3 : ℝ := 3 * π ^ 2 * n_e
    (3.039 : ℝ) ^ 2 < (3 / 4 : ℝ) * 3.510 ^ 2 ∧ (3 / 4 : ℝ) * 3.510 ^ 2 < 3.040 ^ 2 ∧
      4.624e28 < n_e ∧ n_e < 4.626e28 ∧
      533 < rho ∧ rho < 534 ∧
      (1.728e-10 : ℝ) ^ 3 < rs3 ∧ rs3 < (1.729e-10 : ℝ) ^ 3 ∧
      (3.265 : ℝ) ^ 3 * liA0 ^ 3 < rs3 ∧ rs3 < (3.267 : ℝ) ^ 3 * liA0 ^ 3 ∧
      (1.110e10 : ℝ) ^ 3 < kF3 ∧ kF3 < (1.111e10 : ℝ) ^ 3 ∧
      (4.697 : ℝ) ^ 3 < (liHbar ^ 2 / (2 * liMe * liE)) ^ 3 * kF3 ^ 2 ∧
      (liHbar ^ 2 / (2 * liMe * liE)) ^ 3 * kF3 ^ 2 < (4.700 : ℝ) ^ 3 ∧
      (54500 : ℝ) ^ 3 < (liHbar ^ 2 / (2 * liMe * liKB)) ^ 3 * kF3 ^ 2 ∧
      (liHbar ^ 2 / (2 * liMe * liKB)) ^ 3 * kF3 ^ 2 < (54600 : ℝ) ^ 3 ∧
      (9.95e-6 : ℝ) ^ 3 < (liMu0 * liMuB ^ 2 * 3 * liMe / liHbar ^ 2) ^ 3 * (n_e ^ 3 / kF3 ^ 2) ∧
      (liMu0 * liMuB ^ 2 * 3 * liMe / liHbar ^ 2) ^ 3 * (n_e ^ 3 / kF3 ^ 2) < (9.97e-6 : ℝ) ^ 3 := by
  dsimp only
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have hpi2_lo : (9.86958 : ℝ) < π ^ 2 := by nlinarith
  have hpi2_hi : π ^ 2 < (9.86966 : ℝ) := by nlinarith
  set ne : ℝ := 2 / (3.510e-10 : ℝ) ^ 3
  have hne_lo : (4.6249e28 : ℝ) < ne := by norm_num [ne]
  have hne_hi : ne < (4.6251e28 : ℝ) := by norm_num [ne]
  have hden_rs : 0 < 4 * π * ne := by positivity
  have hkF3_lo : (1.3693e30 : ℝ) < 3 * π ^ 2 * ne := by nlinarith
  have hkF3_hi : 3 * π ^ 2 * ne < (1.3695e30 : ℝ) := by nlinarith
  have hkF6_lo : (1.3693e30 : ℝ) ^ 2 < (3 * π ^ 2 * ne) ^ 2 := by nlinarith
  have hkF6_hi : (3 * π ^ 2 * ne) ^ 2 < (1.3695e30 : ℝ) ^ 2 := by nlinarith
  have ha03_lo : (1.4818e-31 : ℝ) < liA0 ^ 3 := by norm_num
  have ha03_hi : liA0 ^ 3 < (1.4819e-31 : ℝ) := by norm_num
  have hEF_pref_lo : (5.530e-59 : ℝ) < (liHbar ^ 2 / (2 * liMe * liE)) ^ 3 := by norm_num
  have hEF_pref_hi : (liHbar ^ 2 / (2 * liMe * liE)) ^ 3 < (5.531e-59 : ℝ) := by norm_num
  have hTF_pref_lo : (8.642e-47 : ℝ) < (liHbar ^ 2 / (2 * liMe * liKB)) ^ 3 := by norm_num
  have hTF_pref_hi : (liHbar ^ 2 / (2 * liMe * liKB)) ^ 3 < (8.643e-47 : ℝ) := by norm_num
  have hchi_pref_lo : (1.873e-41 : ℝ) < (liMu0 * liMuB ^ 2 * 3 * liMe / liHbar ^ 2) ^ 3 := by norm_num
  have hchi_pref_hi : (liMu0 * liMuB ^ 2 * 3 * liMe / liHbar ^ 2) ^ 3 < (1.874e-41 : ℝ) := by norm_num
  have hkF6_pos : 0 < (3 * π ^ 2 * ne) ^ 2 := by positivity
  have hne3_lo : (4.6249e28 : ℝ) ^ 3 < ne ^ 3 := by nlinarith
  have hne3_hi : ne ^ 3 < (4.6251e28 : ℝ) ^ 3 := by nlinarith
  have hratio_lo : (5.274e25 : ℝ) < ne ^ 3 / (3 * π ^ 2 * ne) ^ 2 := by
    rw [lt_div_iff₀ hkF6_pos]; nlinarith
  have hratio_hi : ne ^ 3 / (3 * π ^ 2 * ne) ^ 2 < (5.277e25 : ℝ) := by
    rw [div_lt_iff₀ hkF6_pos]; nlinarith
  refine ⟨by norm_num, by norm_num, by norm_num [ne], by norm_num [ne],
    by norm_num [ne], by norm_num [ne], ?_, ?_, ?_, ?_, by linarith, by linarith,
    by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rw [lt_div_iff₀ hden_rs]; nlinarith
  · rw [div_lt_iff₀ hden_rs]; nlinarith
  · rw [lt_div_iff₀ hden_rs]; nlinarith
  · rw [div_lt_iff₀ hden_rs]; nlinarith

/-! ### 5. Inverted composite quantum statistics (`⁷Li` boson vs `⁶Li` fermion) and scale hierarchy -/

/-- Exact composite exchange-parity inversion in neutral lithium (`Z = 3` electrons):
`⁷Li` (`10` fermions) is a composite boson; `⁶Li` (`9` fermions) is a composite fermion. -/
theorem lithium_isotope_exchange_statistics :
    ((-1 : ℤ) ^ (3 + 4) = -1) ∧
    ((-1 : ℤ) ^ (3 + 4 + 3) = 1) ∧
    ((-1 : ℤ) ^ (3 + 3) = 1) ∧
    ((-1 : ℤ) ^ (3 + 3 + 3) = -1) := by
  decide

/-- Strict ten-step monotonic length hierarchy of lithium across twenty-seven orders of magnitude
(in meters). -/
theorem lithium_scale_hierarchy_ordering :
    (7.535e-37 : ℝ) < 1.381e-36 ∧
    (1.381e-36 : ℝ) < 0.5e-15 ∧
    (1.0e-15 : ℝ) < 29.5e-15 ∧
    (29.5e-15 : ℝ) < 17.641e-12 ∧
    (17.641e-12 : ℝ) < 35.35e-12 ∧
    (35.35e-12 : ℝ) < 172.8e-12 ∧
    (172.8e-12 : ℝ) < 229.0e-12 ∧
    (229.0e-12 : ℝ) < 267.3e-12 ∧
    (267.3e-12 : ℝ) < 351.0e-12 := by
  norm_num

end DoubleSpacetimeTheory
