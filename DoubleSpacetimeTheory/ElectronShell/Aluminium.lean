import DoubleSpacetimeTheory.ElectronShell.Magnesium

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# The aluminium atom in DST: canonical CODATA constants, Al XIII scale bounds,
# nonperturbative ground-state lower bound, four thirteen-charge geometries
# with complete four-way signed-kernel reversal, fourteen/fifteen-body recoil,
# exact Dirac spectrum, and thirteen-stage Landé algebra

This module provides the foundational theorems of `papers/atoms/dst-013aluminium.tex` inside
double spacetime theory (DST), using the canonical CODATA 2018 identifiers from `Codata.lean`:

1. **Canonical `²⁷Al` and `²⁶Al` bare nuclear masses and reduced-mass factors
   (`η₂₇, η₂₆`, `Ha₂₇, Ha₂₆`, `Ry₂₇, Ry₂₆`).**
2. **Al XIII (`Z = 13`) spectroscopic scale bounds and nonperturbative lower bound.**
   The leading short-range signed shift scales as `Z³ = 2197` over hydrogen and
   `2197 / 1728 ≈ 1.2714` over `Mg¹¹⁺`, with `1s : 2s : 2p = 24 : 3 : 1` and no common Rydberg
   rescaling. Independently of the weak-field expansion, the Temple–Weinstein spectral-variance
   bound yields `≥ 114.75 eV` at `ℓ_C` and `≥ 1.0280 eV` at `r_cl`, both strictly exceeding the
   `+0.37159 eV` Dirac-to-NIST residual.
3. **Four classical (`ℏ → 0`) thirteen-charge spherical geometries (global Coulomb Thomson
   minimizer `C_{2v}`, capped staggered square-ring polyhedron `C_{4v}`, capped hexagonal
   antiprism `C_{6v}`, and undecagonal bipyramid `D_{11h}`):**
   - Exact pair counts `C(13, 2) = 78` and strict far-field Coulomb ordering
     `C_far(C_{2v}) < C_far(C_{4v}) < C_far(C_{6v}) < C_far(D_{11h}) < 13`.
   - Complete four-way ordering inversion in the outer signed potential well:
     `{\cal V}_{C_{2v}}(3) < {\cal V}_{C_{4v}}(3) < {\cal V}_{C_{6v}}(3) < {\cal V}_{D_{11h}}(3)`
     reverses strictly to
     `{\cal V}_{D_{11h}}(1.10) < {\cal V}_{C_{6v}}(1.10) < {\cal V}_{C_{4v}}(1.10) < {\cal V}_{C_{2v}}(1.10)`,
     certifying all six pairwise energy differences at `x = 3` and `x = 1.10`, while every chord
     at the radial minima remains strictly outside the outermost time zero `r_{E,0}^{null}`.
   - Relativistic kinetic ceiling `4 / (13 α) ∈ (42.16, 42.17)`, Herbst–Salpeter lower bound
     `-5705.30 eV` per electron (`-74.169 keV` for `N = 13`), and `ℓ_Q` groove depth
     `-3.390 × 10²⁷ eV` per electron (`-4.406 × 10²⁸ eV` for thirteen electrons).
4. **Al XIII (`²⁷Al¹²⁺`) exact point-Coulomb Dirac bindings (`1s_{1/2}`, `2p_{1/2}`, `2p_{3/2}`),
   `2p` fine-structure splitting (`1.30061 eV`), Lyman-α doublet (`0.71694`, `0.71748 nm`),
   and `²⁷Al–²⁶Al` normal-mass `1s` isotope shift (`+1.790 meV`).**
5. **Exact fourteen-body (`N = 13`, `78` pairs) and fifteen-body (`N = 14`, `91` pairs for `Al⁻`)
   center-of-mass separation, and the thirteen-stage electronic Curie moment sequence
   `(3, 0, 3, 0, 1/3, 0, 15, 27/2, 20/3, 0, 3, 0, 1/3)`.**
-/

open Real Filter Topology Matrix

namespace DoubleSpacetimeTheory

/-! ### 0. Canonical `²⁷Al` and `²⁶Al` nuclear masses and reduced-mass factors -/

/-- Total NIST electronic binding energy of neutral aluminium `∑_{j=1}^{13} I_j = 6604.95185 eV`. -/
noncomputable abbrev alTotalBindEv : ℝ := 6604.95185

/-- Bare nuclear masses of monoisotopic `²⁷Al` and cosmogenic `²⁶Al` in kg
(`m_at - 13 m_e + 6604.95185 eV/c²`). -/
noncomputable abbrev alM27 : ℝ :=
  26.98153841 * uAmu - 13 * me + alTotalBindEv * eCharge / cLight ^ 2
noncomputable abbrev alM26 : ℝ :=
  25.98689186 * uAmu - 13 * me + alTotalBindEv * eCharge / cLight ^ 2

noncomputable abbrev alEta27 : ℝ := 1 / (1 + me / alM27)
noncomputable abbrev alEta26 : ℝ := 1 / (1 + me / alM26)

noncomputable abbrev alHa27 : ℝ := hartree * alEta27
noncomputable abbrev alHa26 : ℝ := hartree * alEta26

noncomputable abbrev alRy27 : ℝ := rydberg * alEta27
noncomputable abbrev alRy26 : ℝ := rydberg * alEta26

lemma alMassRatio27_bounds :
    (49171.34 : ℝ) < alM27 / me ∧ alM27 / me < 49171.36 ∧
      (0.99997966 : ℝ) < alEta27 ∧ alEta27 < 0.99997967 := by
  norm_num [alM27, alEta27, alTotalBindEv, uAmu, me, eCharge, cLight]

lemma alMassRatio26_bounds :
    (47358.21 : ℝ) < alM26 / me ∧ alM26 / me < 47358.23 ∧
      (0.99997888 : ℝ) < alEta26 ∧ alEta26 < 0.99997889 := by
  norm_num [alM26, alEta26, alTotalBindEv, uAmu, me, eCharge, cLight]

lemma alHa27_bounds : (27.210832 : ℝ) < alHa27 ∧ alHa27 < 27.210834 := by
  norm_num [alHa27, hartree, alEta27, alM27, alTotalBindEv, me, cLight, alpha, eCharge, uAmu]

lemma alHa26_bounds : (27.210811 : ℝ) < alHa26 ∧ alHa26 < 27.210813 := by
  norm_num [alHa26, hartree, alEta26, alM26, alTotalBindEv, me, cLight, alpha, eCharge, uAmu]

lemma alRy27_bounds : (13.605416 : ℝ) < alRy27 ∧ alRy27 < 13.605417 := by
  norm_num [alRy27, rydberg, hartree, alEta27, alM27, alTotalBindEv, me, cLight, alpha, eCharge, uAmu]

/-- Wavelength bracket `lam_lo < hcNm / (dE * alHa27) < lam_hi` from `0 < dE_lo < dE < dE_hi`. -/
lemma alWavelength_bounds {dE dE_lo dE_hi lam_lo lam_hi : ℝ}
    (hpos : 0 < dE_lo) (hlo : dE_lo < dE) (hhi : dE < dE_hi)
    (hlam_lo : 0 ≤ lam_lo)
    (h1 : lam_lo * (dE_hi * 27.210834) < 1239.84)
    (h2 : 1239.85 < lam_hi * (dE_lo * 27.210832)) :
    lam_lo < hcNm / (dE * alHa27) ∧ hcNm / (dE * alHa27) < lam_hi :=
  wavelength_bounds (ha := alHa27) (hc := hcNm) alHa27_bounds hcNm_bounds
    hpos hlo hhi hlam_lo h1 h2 (by norm_num) (by norm_num)

/-! ### 1. Al XIII (`Z = 13`) spectroscopic scale bounds and nonperturbative ground-state bound -/

/-- At nuclear charge `Z = 13`, the first-order signed shifts stand in the exact ratios
`24 : 3 : 1`, amplified by `13³ = 2197` over hydrogen and `2197 / 1728 ≈ 1.2714` over `Mg¹¹⁺`. -/
theorem aluminium_ion_shift_coefficients :
    ionShiftStatement (13 : ℚ) ∧
      (13 : ℚ) ^ 3 = 2197 ∧
      (13 : ℚ) ^ 3 / 12 ^ 3 = 2197 / 1728 ∧
      (1.2713 : ℚ) < (13 : ℚ) ^ 3 / 12 ^ 3 ∧ (13 : ℚ) ^ 3 / 12 ^ 3 < 1.2715 := by
  exact ⟨ionShiftRatios (13 : ℚ) (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- No common rescaling `1 + ε` of the Rydberg energy can simultaneously absorb the
`(n, ℓ)`-dependent first-order signed shift of `Al¹²⁺` across `(2s, 2p)`. -/
theorem aluminium_ion_no_common_rescaling {lam ε : ℝ} (hlam : lam ≠ 0) :
    ¬ (-(169 : ℝ) * (1 + ε) = -169 + 17576 * lam ∧
       -(169 / 4 : ℝ) * (1 + ε) = -(169 / 4) + 2197 * lam ∧
       -(169 / 4 : ℝ) * (1 + ε) = -(169 / 4) + (2197 / 3 : ℝ) * lam) := by
  rintro ⟨_, h2s, h2p⟩
  exact hlam (by linarith)

/-- Quantitative `²⁷Al¹²⁺` leading signed-channel shifts at `ℓ_C`, `r_cl`, and `ℓ_Q`
(matching Table 1 of `dst-013aluminium.tex`). -/
theorem aluminium_ion_scale_exclusion_brackets :
    let dE1s_lC : ℝ := 8 * 2197 * alRy27 * (alpha * alEta27)
    let dE2s2p_lC : ℝ := (2 / 3 : ℝ) * 2197 * alRy27 * (alpha * alEta27)
    let dE1s_rcl : ℝ := 8 * 2197 * alRy27 * (alpha ^ 2 * alEta27)
    let dE2s2p_rcl : ℝ := (2 / 3 : ℝ) * 2197 * alRy27 * (alpha ^ 2 * alEta27)
    let dE1s_lQ : ℝ := 8 * 2197 * alRy27 * (2.609104e-26 * alEta27)
    let dE2s2p_lQ : ℝ := (2 / 3 : ℝ) * 2197 * alRy27 * (2.609104e-26 * alEta27)
    1744.9 < dE1s_lC ∧ dE1s_lC < 1745.1 ∧
      145.40 < dE2s2p_lC ∧ dE2s2p_lC < 145.43 ∧
      12.733 < dE1s_rcl ∧ dE1s_rcl < 12.735 ∧
      1.0610 < dE2s2p_rcl ∧ dE2s2p_rcl < 1.0613 ∧
      6.238e-21 < dE1s_lQ ∧ dE1s_lQ < 6.240e-21 ∧
      5.198e-22 < dE2s2p_lQ ∧ dE2s2p_lQ < 5.201e-22 := by
  norm_num [alRy27, rydberg, hartree, alEta27, alM27, alTotalBindEv, me, cLight, alpha, eCharge, uAmu]

/-- Nonperturbative `²⁷Al¹²⁺` Temple–Weinstein spectral-variance ground-state lower bounds at `ℓ_C`
(`≥ 114.75 eV`, `p w = 0.06134 < 3/4`) and `r_cl` (`≥ 1.0280 eV`, `p w = 4.48 × 10⁻⁴ < 3/4`), both
strictly exceeding the `+0.3716 eV` difference between the reduced-mass Dirac binding energy and
the evaluated NIST reference. -/
theorem aluminium_nonperturbative_exclusion_brackets :
    let B : ℝ := 169 * alRy27
    let p : ℝ := 1 - 5 * Real.exp (-2)
    let wC : ℝ := 26 * alEta27 * alpha
    let wr : ℝ := 26 * alEta27 * alpha ^ 2
    let lbC : ℝ := B * (p * wC - p * (1 - p) * wC ^ 2 / (3 / 4 - p * wC))
    let lbr : ℝ := B * (p * wr - p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr))
    0.32332 < p ∧ p < 0.32333 ∧
      0.06134 < p * wC ∧ p * wC < 0.06135 ∧
      4.47e-4 < p * wr ∧ p * wr < 4.48e-4 ∧
      114.74 < lbC ∧ lbC < 114.77 ∧
      1.0279 < lbr ∧ lbr < 1.0281 ∧
      0.3716 < lbr := by
  dsimp only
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
  have hp1p_lo : (0.218784 : ℝ) < p * (1 - p) := by
    have h1 : (0 : ℝ) < (p - 0.323322) * (0.323325 - p) := mul_pos (by linarith) (by linarith)
    nlinarith
  have hp1p_hi : p * (1 - p) < (0.218787 : ℝ) := by
    have h1 : (0 : ℝ) < (p - 0.323322) * (0.323325 - p) := mul_pos (by linarith) (by linarith)
    nlinarith
  obtain ⟨hRy_lo, hRy_hi⟩ := alRy27_bounds
  obtain ⟨_, _, hEta_lo, hEta_hi⟩ := alMassRatio27_bounds
  set B : ℝ := 169 * alRy27
  have hB_lo : (2299.3152 : ℝ) < B := by dsimp [B]; nlinarith only [hRy_lo]
  have hB_hi : B < (2299.3156 : ℝ) := by dsimp [B]; nlinarith only [hRy_hi]
  set wC : ℝ := 26 * alEta27 * alpha
  have hwC_lo : (0.189727 : ℝ) < wC := by dsimp [wC, alpha]; nlinarith only [hEta_lo]
  have hwC_hi : wC < (0.189728 : ℝ) := by dsimp [wC, alpha]; nlinarith only [hEta_hi]
  set wr : ℝ := 26 * alEta27 * alpha ^ 2
  have hwr_lo : (0.00138450 : ℝ) < wr := by dsimp [wr, alpha]; nlinarith only [hEta_lo]
  have hwr_hi : wr < (0.00138452 : ℝ) := by dsimp [wr, alpha]; nlinarith only [hEta_hi]
  have hpwC_lo : (0.061342 : ℝ) < p * wC := by nlinarith only [hp_lo, hwC_lo]
  have hpwC_hi : p * wC < (0.061345 : ℝ) := by nlinarith only [hp_hi, hwC_hi]
  have hdenC_lo : (0.68865 : ℝ) < 3 / 4 - p * wC := by linarith only [hpwC_hi]
  have hdenC_hi : 3 / 4 - p * wC < (0.68866 : ℝ) := by linarith only [hpwC_lo]
  have hdenC_pos : (0 : ℝ) < 3 / 4 - p * wC := lt_trans (by norm_num) hdenC_lo
  have hnumC_lo : (0.007875 : ℝ) < p * (1 - p) * wC ^ 2 := by
    have hw2_lo : (0.035996 : ℝ) < wC ^ 2 := by nlinarith only [hwC_lo]
    nlinarith only [hp1p_lo, hw2_lo]
  have hnumC_hi : p * (1 - p) * wC ^ 2 < (0.007877 : ℝ) := by
    have hw2_hi : wC ^ 2 < (0.035997 : ℝ) := by nlinarith only [hwC_lo, hwC_hi]
    nlinarith only [hp1p_hi, hw2_hi]
  have hqC_lo : (0.011435 : ℝ) < p * (1 - p) * wC ^ 2 / (3 / 4 - p * wC) := by
    rw [lt_div_iff₀ hdenC_pos]; nlinarith only [hnumC_lo, hdenC_hi]
  have hqC_hi : p * (1 - p) * wC ^ 2 / (3 / 4 - p * wC) < (0.011439 : ℝ) := by
    rw [div_lt_iff₀ hdenC_pos]; nlinarith only [hnumC_hi, hdenC_lo]
  have hbrC_lo : (0.049903 : ℝ) < p * wC - p * (1 - p) * wC ^ 2 / (3 / 4 - p * wC) := by
    linarith only [hpwC_lo, hqC_hi]
  have hbrC_hi : p * wC - p * (1 - p) * wC ^ 2 / (3 / 4 - p * wC) < (0.049910 : ℝ) := by
    linarith only [hpwC_hi, hqC_lo]
  have hpwr_lo : (4.4763e-4 : ℝ) < p * wr := by nlinarith only [hp_lo, hwr_lo]
  have hpwr_hi : p * wr < (4.4766e-4 : ℝ) := by nlinarith only [hp_hi, hwr_hi]
  have hdenr_lo : (0.74955 : ℝ) < 3 / 4 - p * wr := by linarith only [hpwr_hi]
  have hdenr_hi : 3 / 4 - p * wr < (0.74956 : ℝ) := by linarith only [hpwr_lo]
  have hdenr_pos : (0 : ℝ) < 3 / 4 - p * wr := lt_trans (by norm_num) hdenr_lo
  have hnumr_lo : (4.193e-7 : ℝ) < p * (1 - p) * wr ^ 2 := by
    have hw2_lo : (1.9168e-6 : ℝ) < wr ^ 2 := by nlinarith only [hwr_lo]
    nlinarith only [hp1p_lo, hw2_lo]
  have hnumr_hi : p * (1 - p) * wr ^ 2 < (4.195e-7 : ℝ) := by
    have hw2_hi : wr ^ 2 < (1.9170e-6 : ℝ) := by nlinarith only [hwr_lo, hwr_hi]
    nlinarith only [hp1p_hi, hw2_hi]
  have hqr_lo : (5.593e-7 : ℝ) < p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr) := by
    rw [lt_div_iff₀ hdenr_pos]; nlinarith only [hnumr_lo, hdenr_hi]
  have hqr_hi : p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr) < (5.597e-7 : ℝ) := by
    rw [div_lt_iff₀ hdenr_pos]; nlinarith only [hnumr_hi, hdenr_lo]
  have hbrr_lo : (0.00044707 : ℝ) < p * wr - p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr) := by
    linarith only [hpwr_lo, hqr_hi]
  have hbrr_hi : p * wr - p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr) < (0.00044711 : ℝ) := by
    linarith only [hpwr_hi, hqr_lo]
  have hlbr_lo : (1.0279 : ℝ) < B * (p * wr - p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr)) := by
    nlinarith only [hB_lo, hbrr_lo]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by nlinarith only [hB_lo, hbrC_lo], by nlinarith only [hB_hi, hbrC_hi],
    hlbr_lo, by nlinarith only [hB_hi, hbrr_hi], by linarith⟩

/-! ### 2. Classical thirteen-charge polyhedra (`C_{2v}`, `C_{4v}`, `C_{6v}`, `D_{11h}`),
complete four-way signed-kernel reversal, and `Z = 13` relativistic / Herbst–Salpeter exclusion -/

-- Exact unit-sphere parameters for C_{2v} (1+2+2+4+2+2 = 13)
noncomputable def alC2vZ1 : ℝ := 6112933 / 10000000
noncomputable def alC2vZ2 : ℝ := 5006052 / 10000000
noncomputable def alC2vZ3 : ℝ := -1043504 / 10000000
noncomputable def alC2vX3 : ℝ := 5801426 / 10000000
noncomputable def alC2vZ4 : ℝ := -5446309 / 10000000
noncomputable def alC2vZ5 : ℝ := -8629769 / 10000000
noncomputable def alC2vR1 : ℝ := Real.sqrt (1 - alC2vZ1 ^ 2)
noncomputable def alC2vR2 : ℝ := Real.sqrt (1 - alC2vZ2 ^ 2)
noncomputable def alC2vY3 : ℝ := Real.sqrt (1 - alC2vX3 ^ 2 - alC2vZ3 ^ 2)
noncomputable def alC2vR4 : ℝ := Real.sqrt (1 - alC2vZ4 ^ 2)
noncomputable def alC2vR5 : ℝ := Real.sqrt (1 - alC2vZ5 ^ 2)

-- Exact unit-sphere parameters for C_{4v} (1+4+4+4 = 13)
noncomputable def alC4vH1 : ℝ := 5429435 / 10000000
noncomputable def alC4vH2 : ℝ := -619618 / 10000000
noncomputable def alC4vH3 : ℝ := -7306043 / 10000000
noncomputable def alC4vR1 : ℝ := Real.sqrt (1 - alC4vH1 ^ 2)
noncomputable def alC4vR2 : ℝ := Real.sqrt (1 - alC4vH2 ^ 2)
noncomputable def alC4vR3 : ℝ := Real.sqrt (1 - alC4vH3 ^ 2)

-- Exact unit-sphere parameters for C_{6v} (1+6+6 = 13)
noncomputable def alC6vH1 : ℝ := 4104938 / 10000000
noncomputable def alC6vH2 : ℝ := -5690256 / 10000000
noncomputable def alC6vR1 : ℝ := Real.sqrt (1 - alC6vH1 ^ 2)
noncomputable def alC6vR2 : ℝ := Real.sqrt (1 - alC6vH2 ^ 2)

/-- Degree-10 Taylor bounds for `cos t` and degree-9 Taylor bounds for `sin t` on `t ≥ 0`. -/
private lemma al_trig_taylor {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 ≤ Real.cos t ∧
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 ∧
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
      rw [(hderiv u).deriv, interior_Icc] at *; exact hnonneg u hu.1.le)
    have := hmono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
    linarith
  have h1 : ∀ x ≥ (0 : ℝ), 0 ≤ x - Real.sin x := fun x hx => by linarith [Real.sin_le hx]
  have h2 := step _ (fun u => u - Real.sin u) (fun u => by
    have := (Real.hasDerivAt_cos u).sub ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2))
    convert this using 1; ring) (by simp) h1
  have h3 := step _ (fun u => Real.cos u - (1 - u ^ 2 / 2)) (fun u => by
    have := (Real.hasDerivAt_sin u).sub ((hasDerivAt_id' u).sub ((hasDerivAt_pow 3 u).div_const 6))
    convert this using 1; ring) (by simp) h2
  have h4 := step _ (fun u => Real.sin u - (u - u ^ 3 / 6)) (fun u => by
    have := (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
      ((hasDerivAt_pow 4 u).div_const 24)).sub (Real.hasDerivAt_cos u)
    convert this using 1; ring) (by simp) h3
  have h5 := step _ (fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u) (fun u => by
    have := (((hasDerivAt_id' u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
      ((hasDerivAt_pow 5 u).div_const 120)).sub (Real.hasDerivAt_sin u)
    convert this using 1; ring) (by simp) h4
  have h6 := step _ (fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u) (fun u => by
    have := (Real.hasDerivAt_cos u).sub
      ((((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
        ((hasDerivAt_pow 4 u).div_const 24)).sub ((hasDerivAt_pow 6 u).div_const 720))
    convert this using 1; ring) (by simp) h5
  have h7 := step _ (fun u => Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)) (fun u => by
    have := (Real.hasDerivAt_sin u).sub
      ((((hasDerivAt_id' u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
        ((hasDerivAt_pow 5 u).div_const 120)).sub ((hasDerivAt_pow 7 u).div_const 5040))
    convert this using 1; ring) (by simp) h6
  have h8 := step _ (fun u => Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)) (fun u => by
    have := (((((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
      ((hasDerivAt_pow 4 u).div_const 24)).sub ((hasDerivAt_pow 6 u).div_const 720)).add
      ((hasDerivAt_pow 8 u).div_const 40320)).sub (Real.hasDerivAt_cos u)
    convert this using 1; ring) (by simp) h7
  have h9 := step _ (fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320) - Real.cos u) (fun u => by
    have := (((((hasDerivAt_id' u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
      ((hasDerivAt_pow 5 u).div_const 120)).sub ((hasDerivAt_pow 7 u).div_const 5040)).add
      ((hasDerivAt_pow 9 u).div_const 362880)).sub (Real.hasDerivAt_sin u)
    convert this using 1; ring) (by simp) h8
  have h10 := step _ (fun u => (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880) - Real.sin u) (fun u => by
    have := (Real.hasDerivAt_cos u).sub
      ((((((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
        ((hasDerivAt_pow 4 u).div_const 24)).sub ((hasDerivAt_pow 6 u).div_const 720)).add
        ((hasDerivAt_pow 8 u).div_const 40320)).sub ((hasDerivAt_pow 10 u).div_const 3628800))
    convert this using 1; ring) (by simp) h9
  have hcl := h10 t ht; have hcu := h8 t ht; have hsl := h7 t ht; have hsu := h9 t ht
  simp only [Pi.sub_apply, Pi.add_apply] at hcl hcu hsl hsu
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Degree-9 Taylor bounds for `sinh t` on `0 ≤ t ≤ 1.3`. -/
private lemma al_sinh_taylor_deg9 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1.3) :
    t + t ^ 3 / 6 + t ^ 5 / 120 + t ^ 7 / 5040 + t ^ 9 / 362880 ≤ Real.sinh t ∧
    Real.sinh t ≤ t + t ^ 3 / 6 + t ^ 5 / 120 + t ^ 7 / 5040 + t ^ 9 / 362880 +
      (5 / 2 : ℝ) * t ^ 11 / 39916800 := by
  have step : ∀ (f f' : ℝ → ℝ) (B : ℝ), (∀ x, HasDerivAt f (f' x) x) → f 0 = 0 →
      (∀ x, 0 ≤ x → x ≤ B → 0 ≤ f' x) → ∀ x, 0 ≤ x → x ≤ B → 0 ≤ f x := by
    intro f f' B hderiv hf0 hnonneg x hx0 hxB
    have hcont : ContinuousOn f (Set.Icc 0 x) :=
      (continuous_iff_continuousAt.mpr fun u => (hderiv u).continuousAt).continuousOn
    have hdiff : DifferentiableOn ℝ f (interior (Set.Icc 0 x)) :=
      fun u _ => (hderiv u).differentiableAt.differentiableWithinAt
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hcont hdiff (fun u hu => by
      rw [(hderiv u).deriv, interior_Icc] at *; exact hnonneg u hu.1.le (le_trans hu.2.le hxB))
    have := hmono (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
    linarith
  have hcosh_le : ∀ x, 0 ≤ x → x ≤ 1.3 → Real.cosh x ≤ 5 / 2 := by
    intro x hx0 hx1
    have hle : Real.cosh x ≤ Real.cosh 1.3 := by
      have hm := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1.3)
        Real.continuous_cosh.continuousOn Real.differentiable_cosh.differentiableOn
        (fun u hu => by
          rw [Real.deriv_cosh]; exact Real.sinh_nonneg_iff.mpr (interior_subset hu).1)
      exact hm ⟨hx0, hx1⟩ ⟨by norm_num, le_rfl⟩ hx1
    have hexp_pos : Real.exp (1.3 : ℝ) < 4 := by
      have h1 : Real.exp (0.65 : ℝ) < 2 := by
        have hb := Real.exp_bound (x := (0.65 : ℝ)) (n := 7) (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
        have h2 := (abs_le.mp hb).2; norm_num at h2; linarith
      have heq : Real.exp (1.3 : ℝ) = Real.exp 0.65 * Real.exp 0.65 := by
        rw [← Real.exp_add]; norm_num
      rw [heq]; nlinarith [Real.exp_pos (0.65 : ℝ)]
    have hexp_neg : Real.exp (-1.3 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hc13 : Real.cosh (1.3 : ℝ) ≤ 5 / 2 := by rw [Real.cosh_eq]; linarith
    exact le_trans hle hc13
  have h0 : ∀ x, 0 ≤ x → x ≤ 1.3 → 0 ≤ Real.cosh x - 1 := fun x _ _ => by linarith [Real.one_le_cosh x]
  have h1 := step _ (fun u => Real.cosh u - 1) 1.3 (fun u => by
    have := (Real.hasDerivAt_sinh u).sub (hasDerivAt_id' u); convert this using 1) (by simp) h0
  have h2 := step _ (fun u => Real.sinh u - u) 1.3 (fun u => by
    have := (Real.hasDerivAt_cosh u).sub ((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_pow 2 u).div_const 2))
    convert this using 1; ring) (by simp) h1
  have h3 := step _ (fun u => Real.cosh u - (1 + u ^ 2 / 2)) 1.3 (fun u => by
    have := (Real.hasDerivAt_sinh u).sub ((hasDerivAt_id' u).add ((hasDerivAt_pow 3 u).div_const 6))
    convert this using 1; ring) (by simp) h2
  have h4 := step _ (fun u => Real.sinh u - (u + u ^ 3 / 6)) 1.3 (fun u => by
    have := (Real.hasDerivAt_cosh u).sub
      (((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_pow 2 u).div_const 2)).add ((hasDerivAt_pow 4 u).div_const 24))
    convert this using 1; ring) (by simp) h3
  have h5 := step _ (fun u => Real.cosh u - (1 + u ^ 2 / 2 + u ^ 4 / 24)) 1.3 (fun u => by
    have := (Real.hasDerivAt_sinh u).sub
      (((hasDerivAt_id' u).add ((hasDerivAt_pow 3 u).div_const 6)).add ((hasDerivAt_pow 5 u).div_const 120))
    convert this using 1; ring) (by simp) h4
  have h6 := step _ (fun u => Real.sinh u - (u + u ^ 3 / 6 + u ^ 5 / 120)) 1.3 (fun u => by
    have := (Real.hasDerivAt_cosh u).sub
      ((((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_pow 2 u).div_const 2)).add
        ((hasDerivAt_pow 4 u).div_const 24)).add ((hasDerivAt_pow 6 u).div_const 720))
    convert this using 1; ring) (by simp) h5
  have h7 := step _ (fun u => Real.cosh u - (1 + u ^ 2 / 2 + u ^ 4 / 24 + u ^ 6 / 720)) 1.3 (fun u => by
    have := (Real.hasDerivAt_sinh u).sub
      ((((hasDerivAt_id' u).add ((hasDerivAt_pow 3 u).div_const 6)).add
        ((hasDerivAt_pow 5 u).div_const 120)).add ((hasDerivAt_pow 7 u).div_const 5040))
    convert this using 1; ring) (by simp) h6
  have h8 := step _ (fun u => Real.sinh u - (u + u ^ 3 / 6 + u ^ 5 / 120 + u ^ 7 / 5040)) 1.3 (fun u => by
    have := (Real.hasDerivAt_cosh u).sub
      (((((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_pow 2 u).div_const 2)).add
        ((hasDerivAt_pow 4 u).div_const 24)).add ((hasDerivAt_pow 6 u).div_const 720)).add
        ((hasDerivAt_pow 8 u).div_const 40320))
    convert this using 1; ring) (by simp) h7
  have h9 := step _ (fun u => Real.cosh u - (1 + u ^ 2 / 2 + u ^ 4 / 24 + u ^ 6 / 720 + u ^ 8 / 40320)) 1.3 (fun u => by
    have := (Real.hasDerivAt_sinh u).sub
      (((((hasDerivAt_id' u).add ((hasDerivAt_pow 3 u).div_const 6)).add
        ((hasDerivAt_pow 5 u).div_const 120)).add ((hasDerivAt_pow 7 u).div_const 5040)).add
        ((hasDerivAt_pow 9 u).div_const 362880))
    convert this using 1; ring) (by simp) h8
  have u0 : ∀ x, 0 ≤ x → x ≤ 1.3 → 0 ≤ (5 / 2 : ℝ) - Real.cosh x := fun x hx0 hx1 => by linarith [hcosh_le x hx0 hx1]
  have u1 := step _ (fun u => (5 / 2 : ℝ) - Real.cosh u) 1.3 (fun u => by
    have := ((hasDerivAt_id' u).const_mul (5 / 2 : ℝ)).sub (Real.hasDerivAt_sinh u); convert this using 1; ring) (by simp) u0
  have u2 := step _ (fun u => (5 / 2 : ℝ) * u - Real.sinh u) 1.3 (fun u => by
    have := ((hasDerivAt_const u (1 : ℝ)).add (((hasDerivAt_pow 2 u).const_mul (5 / 2 : ℝ)).div_const 2)).sub (Real.hasDerivAt_cosh u)
    convert this using 1; ring) (by simp) u1
  have u3 := step _ (fun u => 1 + (5 / 2 : ℝ) * u ^ 2 / 2 - Real.cosh u) 1.3 (fun u => by
    have := ((hasDerivAt_id' u).add (((hasDerivAt_pow 3 u).const_mul (5 / 2 : ℝ)).div_const 6)).sub (Real.hasDerivAt_sinh u)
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
      ((hasDerivAt_pow 4 u).div_const 24)).add (((hasDerivAt_pow 6 u).const_mul (5 / 2 : ℝ)).div_const 720)).sub
      (Real.hasDerivAt_cosh u)
    convert this using 1; ring) (by simp) u5
  have u7 := step _ (fun u => 1 + u ^ 2 / 2 + u ^ 4 / 24 + (5 / 2 : ℝ) * u ^ 6 / 720 - Real.cosh u) 1.3 (fun u => by
    have := ((((hasDerivAt_id' u).add ((hasDerivAt_pow 3 u).div_const 6)).add
      ((hasDerivAt_pow 5 u).div_const 120)).add (((hasDerivAt_pow 7 u).const_mul (5 / 2 : ℝ)).div_const 5040)).sub
      (Real.hasDerivAt_sinh u)
    convert this using 1; ring) (by simp) u6
  have u8 := step _ (fun u => u + u ^ 3 / 6 + u ^ 5 / 120 + (5 / 2 : ℝ) * u ^ 7 / 5040 - Real.sinh u) 1.3 (fun u => by
    have := (((((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_pow 2 u).div_const 2)).add
      ((hasDerivAt_pow 4 u).div_const 24)).add ((hasDerivAt_pow 6 u).div_const 720)).add
      (((hasDerivAt_pow 8 u).const_mul (5 / 2 : ℝ)).div_const 40320)).sub (Real.hasDerivAt_cosh u)
    convert this using 1; ring) (by simp) u7
  have u9 := step _ (fun u => 1 + u ^ 2 / 2 + u ^ 4 / 24 + u ^ 6 / 720 + (5 / 2 : ℝ) * u ^ 8 / 40320 - Real.cosh u) 1.3 (fun u => by
    have := (((((hasDerivAt_id' u).add ((hasDerivAt_pow 3 u).div_const 6)).add
      ((hasDerivAt_pow 5 u).div_const 120)).add ((hasDerivAt_pow 7 u).div_const 5040)).add
      (((hasDerivAt_pow 9 u).const_mul (5 / 2 : ℝ)).div_const 362880)).sub (Real.hasDerivAt_sinh u)
    convert this using 1; ring) (by simp) u8
  have u10 := step _ (fun u => u + u ^ 3 / 6 + u ^ 5 / 120 + u ^ 7 / 5040 + (5 / 2 : ℝ) * u ^ 9 / 362880 - Real.sinh u) 1.3 (fun u => by
    have := ((((((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_pow 2 u).div_const 2)).add
      ((hasDerivAt_pow 4 u).div_const 24)).add ((hasDerivAt_pow 6 u).div_const 720)).add
      ((hasDerivAt_pow 8 u).div_const 40320)).add
      (((hasDerivAt_pow 10 u).const_mul (5 / 2 : ℝ)).div_const 3628800)).sub (Real.hasDerivAt_cosh u)
    convert this using 1; ring) (by simp) u9
  have u11 := step _ (fun u => 1 + u ^ 2 / 2 + u ^ 4 / 24 + u ^ 6 / 720 + u ^ 8 / 40320 +
      (5 / 2 : ℝ) * u ^ 10 / 3628800 - Real.cosh u) 1.3 (fun u => by
    have := ((((((hasDerivAt_id' u).add ((hasDerivAt_pow 3 u).div_const 6)).add
      ((hasDerivAt_pow 5 u).div_const 120)).add ((hasDerivAt_pow 7 u).div_const 5040)).add
      ((hasDerivAt_pow 9 u).div_const 362880)).add
      (((hasDerivAt_pow 11 u).const_mul (5 / 2 : ℝ)).div_const 39916800)).sub (Real.hasDerivAt_sinh u)
    convert this using 1; ring) (by simp) u10
  have hl := h9 t ht0 ht1
  have hu := u11 t ht0 ht1
  simp only [Pi.sub_apply, Pi.add_apply] at hl hu
  exact ⟨by linarith, by linarith⟩

/-- Upper bound `fSignedV u < v_hi` from `0 < u_lo < u`. -/
private lemma alSignedV_lt {u u_lo bhi thi v_hi : ℝ}
    (hu_lo_pos : 0 < u_lo) (hu : u_lo < u)
    (hbhi_pos : 0 < bhi) (hbhi_lt : bhi < 1.57)
    (hthi_pos : 0 < thi) (hthi_le : thi ≤ 1.3)
    (hbt : 2 * thi ^ 2 < bhi ^ 2)
    (hsinh : 1 < u_lo * (thi + thi ^ 3 / 6 + thi ^ 5 / 120 + thi ^ 7 / 5040 + thi ^ 9 / 362880) ^ 2)
    (hv : (1 - (1 - bhi ^ 2 / 2 + bhi ^ 4 / 24 - bhi ^ 6 / 720 + bhi ^ 8 / 40320 - bhi ^ 10 / 3628800) ^ 4) / 4 < v_hi)
    (hclo_nn : 0 ≤ 1 - bhi ^ 2 / 2 + bhi ^ 4 / 24 - bhi ^ 6 / 720 + bhi ^ 8 / 40320 - bhi ^ 10 / 3628800) :
    fSignedV u < v_hi := by
  have hu_pos : 0 < u := lt_trans hu_lo_pos hu
  have hst := (al_sinh_taylor_deg9 hthi_pos.le hthi_le).1
  have hpoly_pos : 0 < thi + thi ^ 3 / 6 + thi ^ 5 / 120 + thi ^ 7 / 5040 + thi ^ 9 / 362880 := by positivity
  have hsq : (thi + thi ^ 3 / 6 + thi ^ 5 / 120 + thi ^ 7 / 5040 + thi ^ 9 / 362880) ^ 2 ≤
      Real.sinh thi ^ 2 := by nlinarith
  have hinv_lt : 1 / u < Real.sinh thi ^ 2 := by
    rw [div_lt_iff₀ hu_pos]
    have h1 : u_lo * Real.sinh thi ^ 2 < u * Real.sinh thi ^ 2 :=
      mul_lt_mul_of_pos_right hu (lt_of_lt_of_le (sq_pos_of_pos hpoly_pos) hsq)
    nlinarith [mul_le_mul_of_nonneg_left hsq hu_lo_pos.le]
  have hsqrt_lt : Real.sqrt (1 / u) < Real.sinh thi := by
    rw [Real.sqrt_lt' (lt_of_lt_of_le hpoly_pos hst)]; exact hinv_lt
  have hasinh_lt : Real.arsinh (Real.sqrt (1 / u)) < thi := by
    rw [← Real.arsinh_sinh thi]; exact Real.arsinh_strictMono hsqrt_lt
  have hbeta_lt : Real.sqrt 2 * Real.arsinh (Real.sqrt (1 / u)) < bhi := by
    have h1 : Real.sqrt 2 * thi < bhi := by
      have hsq2 : (Real.sqrt 2 * thi) ^ 2 < bhi ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact hbt
      nlinarith [mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)) hthi_pos]
    exact lt_trans (mul_lt_mul_of_pos_left hasinh_lt (Real.sqrt_pos.mpr (by norm_num))) h1
  have hbeta_nn : 0 ≤ Real.sqrt 2 * Real.arsinh (Real.sqrt (1 / u)) := by
    apply mul_nonneg (Real.sqrt_nonneg _)
    rw [← Real.arsinh_zero]
    exact Real.arsinh_strictMono.monotone (Real.sqrt_nonneg _)
  have hbhi_le_pi : bhi ≤ π := by linarith [Real.pi_gt_three]
  have hcos_gt : Real.cos bhi < Real.cos (Real.sqrt 2 * Real.arsinh (Real.sqrt (1 / u))) :=
    Real.strictAntiOn_cos ⟨hbeta_nn, le_trans hbeta_lt.le hbhi_le_pi⟩ ⟨hbhi_pos.le, hbhi_le_pi⟩ hbeta_lt
  have hcos_lo := (al_trig_taylor hbhi_pos.le).1
  have hc_lt : 1 - bhi ^ 2 / 2 + bhi ^ 4 / 24 - bhi ^ 6 / 720 + bhi ^ 8 / 40320 - bhi ^ 10 / 3628800 <
      Real.cos (Real.sqrt 2 * Real.arsinh (Real.sqrt (1 / u))) := lt_of_le_of_lt hcos_lo hcos_gt
  have hpow4 : (1 - bhi ^ 2 / 2 + bhi ^ 4 / 24 - bhi ^ 6 / 720 + bhi ^ 8 / 40320 - bhi ^ 10 / 3628800) ^ 4 <
      Real.cos (Real.sqrt 2 * Real.arsinh (Real.sqrt (1 / u))) ^ 4 :=
    pow_lt_pow_left₀ hc_lt hclo_nn (by norm_num)
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one] at hpow4
  unfold fSignedV; linarith

/-- Lower bound `v_lo < fSignedV u` from `0.6 < u < u_hi`. -/
private lemma alSignedV_gt {u u_hi blo tlo v_lo : ℝ}
    (hu_min : (0.6 : ℝ) < u) (hu : u < u_hi)
    (hblo_pos : 0 < blo) (_hblo_lt : blo < 1.57)
    (htlo_pos : 0 < tlo) (htlo_le : tlo ≤ 1.3)
    (hbt : blo ^ 2 < 2 * tlo ^ 2)
    (hsinh : u_hi * (tlo + tlo ^ 3 / 6 + tlo ^ 5 / 120 + tlo ^ 7 / 5040 + tlo ^ 9 / 362880 +
      (5 / 2 : ℝ) * tlo ^ 11 / 39916800) ^ 2 < 1)
    (hv : v_lo < (1 - (1 - blo ^ 2 / 2 + blo ^ 4 / 24 - blo ^ 6 / 720 + blo ^ 8 / 40320) ^ 4) / 4) :
    v_lo < fSignedV u := by
  have hu_pos : 0 < u := lt_trans (by norm_num) hu_min
  have hu_hi_pos : 0 < u_hi := lt_trans hu_pos hu
  have hst := (al_sinh_taylor_deg9 htlo_pos.le htlo_le).2
  have hsinh_pos : 0 < Real.sinh tlo := Real.sinh_pos_iff.mpr htlo_pos
  have hsq : Real.sinh tlo ^ 2 ≤
      (tlo + tlo ^ 3 / 6 + tlo ^ 5 / 120 + tlo ^ 7 / 5040 + tlo ^ 9 / 362880 +
        (5 / 2 : ℝ) * tlo ^ 11 / 39916800) ^ 2 := by nlinarith
  have hinv_gt : Real.sinh tlo ^ 2 < 1 / u := by
    rw [lt_div_iff₀ hu_pos]
    have h1 : u * Real.sinh tlo ^ 2 < u_hi * Real.sinh tlo ^ 2 :=
      mul_lt_mul_of_pos_right hu (sq_pos_of_pos hsinh_pos)
    nlinarith [mul_le_mul_of_nonneg_left hsq hu_hi_pos.le]
  have hsqrt_gt : Real.sinh tlo < Real.sqrt (1 / u) := by
    rw [Real.lt_sqrt hsinh_pos.le]; exact hinv_gt
  have hasinh_gt : tlo < Real.arsinh (Real.sqrt (1 / u)) := by
    rw [← Real.arsinh_sinh tlo]; exact Real.arsinh_strictMono hsqrt_gt
  have hbeta_gt : blo < Real.sqrt 2 * Real.arsinh (Real.sqrt (1 / u)) := by
    have h1 : blo < Real.sqrt 2 * tlo := by
      have hsq2 : blo ^ 2 < (Real.sqrt 2 * tlo) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact hbt
      nlinarith [mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)) htlo_pos]
    exact lt_trans h1 (mul_lt_mul_of_pos_left hasinh_gt (Real.sqrt_pos.mpr (by norm_num)))
  have hst109 := (al_sinh_taylor_deg9 (t := (1.09 : ℝ)) (by norm_num) (by norm_num)).1
  have hs109 : (1.3 : ℝ) < Real.sinh 1.09 := by norm_num at hst109; linarith
  have hinv_lt : 1 / u < Real.sinh 1.09 ^ 2 := by
    rw [div_lt_iff₀ hu_pos]; nlinarith only [hu_min, hs109]
  have hasinh_lt : Real.arsinh (Real.sqrt (1 / u)) < 1.09 := by
    rw [← Real.arsinh_sinh 1.09]
    exact Real.arsinh_strictMono ((Real.sqrt_lt' (by linarith)).mpr hinv_lt)
  have h2_hi : Real.sqrt 2 < (1.42 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have hbeta_lt_pi2 : Real.sqrt 2 * Real.arsinh (Real.sqrt (1 / u)) ≤ π / 2 := by
    have h1 : Real.sqrt 2 * Real.arsinh (Real.sqrt (1 / u)) < 1.42 * 1.09 := by
      have ha_nn : 0 ≤ Real.arsinh (Real.sqrt (1 / u)) := by
        rw [← Real.arsinh_zero]; exact Real.arsinh_strictMono.monotone (Real.sqrt_nonneg _)
      nlinarith only [h2_hi, hasinh_lt, ha_nn]
    linarith [Real.pi_gt_d2]
  have hbeta_nn : 0 ≤ Real.sqrt 2 * Real.arsinh (Real.sqrt (1 / u)) := by
    apply mul_nonneg (Real.sqrt_nonneg _)
    rw [← Real.arsinh_zero]; exact Real.arsinh_strictMono.monotone (Real.sqrt_nonneg _)
  have hcos_nn : 0 ≤ Real.cos (Real.sqrt 2 * Real.arsinh (Real.sqrt (1 / u))) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hbeta_lt_pi2⟩
  have hcos_lt : Real.cos (Real.sqrt 2 * Real.arsinh (Real.sqrt (1 / u))) < Real.cos blo :=
    Real.strictAntiOn_cos ⟨hblo_pos.le, by linarith [Real.pi_gt_three]⟩
      ⟨hbeta_nn, by linarith [Real.pi_pos]⟩ hbeta_gt
  have hcos_hi := (al_trig_taylor hblo_pos.le).2.1
  have hc_lt : Real.cos (Real.sqrt 2 * Real.arsinh (Real.sqrt (1 / u))) <
      1 - blo ^ 2 / 2 + blo ^ 4 / 24 - blo ^ 6 / 720 + blo ^ 8 / 40320 := lt_of_lt_of_le hcos_lt hcos_hi
  have hpow4 : Real.cos (Real.sqrt 2 * Real.arsinh (Real.sqrt (1 / u))) ^ 4 <
      (1 - blo ^ 2 / 2 + blo ^ 4 / 24 - blo ^ 6 / 720 + blo ^ 8 / 40320) ^ 4 :=
    pow_lt_pow_left₀ hc_lt hcos_nn (by norm_num)
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one] at hpow4
  unfold fSignedV; linarith

private lemma al_c2v_chord_bounds :
    (0.881708 : ℝ) < Real.sqrt (2 - 2 * alC2vZ1) ∧ Real.sqrt (2 - 2 * alC2vZ1) < 0.881713 ∧
    (0.999392 : ℝ) < Real.sqrt (2 - 2 * alC2vZ2) ∧ Real.sqrt (2 - 2 * alC2vZ2) < 0.999397 ∧
    (1.486167 : ℝ) < Real.sqrt (2 - 2 * alC2vZ3) ∧ Real.sqrt (2 - 2 * alC2vZ3) < 1.486172 ∧
    (1.757627 : ℝ) < Real.sqrt (2 - 2 * alC2vZ4) ∧ Real.sqrt (2 - 2 * alC2vZ4) < 1.757632 ∧
    (1.930270 : ℝ) < Real.sqrt (2 - 2 * alC2vZ5) ∧ Real.sqrt (2 - 2 * alC2vZ5) < 1.930275 ∧
    (1.582806 : ℝ) < 2 * alC2vR1 ∧ 2 * alC2vR1 < 1.582811 ∧
    (1.178118 : ℝ) < Real.sqrt (2 - 2 * alC2vZ1 * alC2vZ2) ∧ Real.sqrt (2 - 2 * alC2vZ1 * alC2vZ2) < 1.178123 ∧
    (0.921399 : ℝ) < Real.sqrt (2 - 2 * (alC2vR1 * alC2vY3 + alC2vZ1 * alC2vZ3)) ∧ Real.sqrt (2 - 2 * (alC2vR1 * alC2vY3 + alC2vZ1 * alC2vZ3)) < 0.921404 ∧
    (1.845580 : ℝ) < Real.sqrt (2 - 2 * (-alC2vR1 * alC2vY3 + alC2vZ1 * alC2vZ3)) ∧ Real.sqrt (2 - 2 * (-alC2vR1 * alC2vY3 + alC2vZ1 * alC2vZ3)) < 1.845585 ∧
    (1.632743 : ℝ) < Real.sqrt (2 - 2 * alC2vZ1 * alC2vZ4) ∧ Real.sqrt (2 - 2 * alC2vZ1 * alC2vZ4) < 1.632748 ∧
    (1.501783 : ℝ) < Real.sqrt (2 - 2 * (alC2vR1 * alC2vR5 + alC2vZ1 * alC2vZ5)) ∧ Real.sqrt (2 - 2 * (alC2vR1 * alC2vR5 + alC2vZ1 * alC2vZ5)) < 1.501788 ∧
    (1.963354 : ℝ) < Real.sqrt (2 - 2 * (-alC2vR1 * alC2vR5 + alC2vZ1 * alC2vZ5)) ∧ Real.sqrt (2 - 2 * (-alC2vR1 * alC2vR5 + alC2vZ1 * alC2vZ5)) < 1.963359 ∧
    (1.731349 : ℝ) < 2 * alC2vR2 ∧ 2 * alC2vR2 < 1.731354 ∧
    (1.048828 : ℝ) < Real.sqrt (2 - 2 * (alC2vR2 * alC2vX3 + alC2vZ2 * alC2vZ3)) ∧ Real.sqrt (2 - 2 * (alC2vR2 * alC2vX3 + alC2vZ2 * alC2vZ3)) < 1.048833 ∧
    (1.763207 : ℝ) < Real.sqrt (2 - 2 * (-alC2vR2 * alC2vX3 + alC2vZ2 * alC2vZ3)) ∧ Real.sqrt (2 - 2 * (-alC2vR2 * alC2vX3 + alC2vZ2 * alC2vZ3)) < 1.763212 ∧
    (1.045582 : ℝ) < Real.sqrt (2 - 2 * (alC2vR2 * alC2vR4 + alC2vZ2 * alC2vZ4)) ∧ Real.sqrt (2 - 2 * (alC2vR2 * alC2vR4 + alC2vZ2 * alC2vZ4)) < 1.045587 ∧
    (1.999331 : ℝ) < Real.sqrt (2 - 2 * (-alC2vR2 * alC2vR4 + alC2vZ2 * alC2vZ4)) ∧ Real.sqrt (2 - 2 * (-alC2vR2 * alC2vR4 + alC2vZ2 * alC2vZ4)) < 1.999336 ∧
    (1.692340 : ℝ) < Real.sqrt (2 - 2 * alC2vZ2 * alC2vZ5) ∧ Real.sqrt (2 - 2 * alC2vZ2 * alC2vZ5) < 1.692345 ∧
    (1.160283 : ℝ) < 2 * alC2vX3 ∧ 2 * alC2vX3 < 1.160288 ∧
    (1.615603 : ℝ) < 2 * alC2vY3 ∧ 2 * alC2vY3 < 1.615608 ∧
    (1.989079 : ℝ) < 2 * Real.sqrt (alC2vX3 ^ 2 + alC2vY3 ^ 2) ∧ 2 * Real.sqrt (alC2vX3 ^ 2 + alC2vY3 ^ 2) < 1.989084 ∧
    (0.955629 : ℝ) < Real.sqrt (2 - 2 * (alC2vX3 * alC2vR4 + alC2vZ3 * alC2vZ4)) ∧ Real.sqrt (2 - 2 * (alC2vX3 * alC2vR4 + alC2vZ3 * alC2vZ4)) < 0.955634 ∧
    (1.690985 : ℝ) < Real.sqrt (2 - 2 * (-alC2vX3 * alC2vR4 + alC2vZ3 * alC2vZ4)) ∧ Real.sqrt (2 - 2 * (-alC2vX3 * alC2vR4 + alC2vZ3 * alC2vZ4)) < 1.690990 ∧
    (1.001807 : ℝ) < Real.sqrt (2 - 2 * (alC2vY3 * alC2vR5 + alC2vZ3 * alC2vZ5)) ∧ Real.sqrt (2 - 2 * (alC2vY3 * alC2vR5 + alC2vZ3 * alC2vZ5)) < 1.001812 ∧
    (1.623626 : ℝ) < Real.sqrt (2 - 2 * (-alC2vY3 * alC2vR5 + alC2vZ3 * alC2vZ5)) ∧ Real.sqrt (2 - 2 * (-alC2vY3 * alC2vR5 + alC2vZ3 * alC2vZ5)) < 1.623631 ∧
    (1.677349 : ℝ) < 2 * alC2vR4 ∧ 2 * alC2vR4 < 1.677354 ∧
    (1.029557 : ℝ) < Real.sqrt (2 - 2 * alC2vZ4 * alC2vZ5) ∧ Real.sqrt (2 - 2 * alC2vZ4 * alC2vZ5) < 1.029562 ∧
    (1.010484 : ℝ) < 2 * alC2vR5 ∧ 2 * alC2vR5 < 1.010489 := by
  have hr1_lo : (0.7914040 : ℝ) < alC2vR1 := by unfold alC2vR1 alC2vZ1; rw [lt_sqrt (by norm_num)]; norm_num
  have hr1_hi : alC2vR1 < (0.7914043 : ℝ) := by unfold alC2vR1 alC2vZ1; rw [sqrt_lt' (by norm_num)]; norm_num
  have hr2_lo : (0.8656756 : ℝ) < alC2vR2 := by unfold alC2vR2 alC2vZ2; rw [lt_sqrt (by norm_num)]; norm_num
  have hr2_hi : alC2vR2 < (0.8656759 : ℝ) := by unfold alC2vR2 alC2vZ2; rw [sqrt_lt' (by norm_num)]; norm_num
  have hy3_lo : (0.8078028 : ℝ) < alC2vY3 := by unfold alC2vY3 alC2vX3 alC2vZ3; rw [lt_sqrt (by norm_num)]; norm_num
  have hy3_hi : alC2vY3 < (0.8078031 : ℝ) := by unfold alC2vY3 alC2vX3 alC2vZ3; rw [sqrt_lt' (by norm_num)]; norm_num
  have hr4_lo : (0.8386757 : ℝ) < alC2vR4 := by unfold alC2vR4 alC2vZ4; rw [lt_sqrt (by norm_num)]; norm_num
  have hr4_hi : alC2vR4 < (0.8386760 : ℝ) := by unfold alC2vR4 alC2vZ4; rw [sqrt_lt' (by norm_num)]; norm_num
  have hr5_lo : (0.5052433 : ℝ) < alC2vR5 := by unfold alC2vR5 alC2vZ5; rw [lt_sqrt (by norm_num)]; norm_num
  have hr5_hi : alC2vR5 < (0.5052436 : ℝ) := by unfold alC2vR5 alC2vZ5; rw [sqrt_lt' (by norm_num)]; norm_num
  exact ⟨
    by rw [lt_sqrt (by norm_num)]; norm_num [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5],
    by rw [sqrt_lt' (by norm_num)]; norm_num [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5],
    by rw [lt_sqrt (by norm_num)]; norm_num [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5],
    by rw [sqrt_lt' (by norm_num)]; norm_num [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5],
    by rw [lt_sqrt (by norm_num)]; norm_num [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5],
    by rw [sqrt_lt' (by norm_num)]; norm_num [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5],
    by rw [lt_sqrt (by norm_num)]; norm_num [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5],
    by rw [sqrt_lt' (by norm_num)]; norm_num [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5],
    by rw [lt_sqrt (by norm_num)]; norm_num [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5],
    by rw [sqrt_lt' (by norm_num)]; norm_num [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5],
    by linarith only [hr1_lo, hr2_lo, hy3_lo, hr4_lo, hr5_lo],
    by linarith only [hr1_hi, hr2_hi, hy3_hi, hr4_hi, hr5_hi],
    by rw [lt_sqrt (by norm_num)]; norm_num [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5],
    by rw [sqrt_lt' (by norm_num)]; norm_num [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5],
    by rw [lt_sqrt (by norm_num)]; dsimp [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5]; nlinarith only [hr1_lo, hr1_hi, hr2_lo, hr2_hi, hy3_lo, hy3_hi, hr4_lo, hr4_hi, hr5_lo, hr5_hi],
    by rw [sqrt_lt' (by norm_num)]; dsimp [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5]; nlinarith only [hr1_lo, hr1_hi, hr2_lo, hr2_hi, hy3_lo, hy3_hi, hr4_lo, hr4_hi, hr5_lo, hr5_hi],
    by rw [lt_sqrt (by norm_num)]; dsimp [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5]; nlinarith only [hr1_lo, hr1_hi, hr2_lo, hr2_hi, hy3_lo, hy3_hi, hr4_lo, hr4_hi, hr5_lo, hr5_hi],
    by rw [sqrt_lt' (by norm_num)]; dsimp [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5]; nlinarith only [hr1_lo, hr1_hi, hr2_lo, hr2_hi, hy3_lo, hy3_hi, hr4_lo, hr4_hi, hr5_lo, hr5_hi],
    by rw [lt_sqrt (by norm_num)]; norm_num [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5],
    by rw [sqrt_lt' (by norm_num)]; norm_num [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5],
    by rw [lt_sqrt (by norm_num)]; dsimp [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5]; nlinarith only [hr1_lo, hr1_hi, hr2_lo, hr2_hi, hy3_lo, hy3_hi, hr4_lo, hr4_hi, hr5_lo, hr5_hi],
    by rw [sqrt_lt' (by norm_num)]; dsimp [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5]; nlinarith only [hr1_lo, hr1_hi, hr2_lo, hr2_hi, hy3_lo, hy3_hi, hr4_lo, hr4_hi, hr5_lo, hr5_hi],
    by rw [lt_sqrt (by norm_num)]; dsimp [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5]; nlinarith only [hr1_lo, hr1_hi, hr2_lo, hr2_hi, hy3_lo, hy3_hi, hr4_lo, hr4_hi, hr5_lo, hr5_hi],
    by rw [sqrt_lt' (by norm_num)]; dsimp [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5]; nlinarith only [hr1_lo, hr1_hi, hr2_lo, hr2_hi, hy3_lo, hy3_hi, hr4_lo, hr4_hi, hr5_lo, hr5_hi],
    by linarith only [hr1_lo, hr2_lo, hy3_lo, hr4_lo, hr5_lo],
    by linarith only [hr1_hi, hr2_hi, hy3_hi, hr4_hi, hr5_hi],
    by rw [lt_sqrt (by norm_num)]; dsimp [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5]; nlinarith only [hr1_lo, hr1_hi, hr2_lo, hr2_hi, hy3_lo, hy3_hi, hr4_lo, hr4_hi, hr5_lo, hr5_hi],
    by rw [sqrt_lt' (by norm_num)]; dsimp [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5]; nlinarith only [hr1_lo, hr1_hi, hr2_lo, hr2_hi, hy3_lo, hy3_hi, hr4_lo, hr4_hi, hr5_lo, hr5_hi],
    by rw [lt_sqrt (by norm_num)]; dsimp [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5]; nlinarith only [hr1_lo, hr1_hi, hr2_lo, hr2_hi, hy3_lo, hy3_hi, hr4_lo, hr4_hi, hr5_lo, hr5_hi],
    by rw [sqrt_lt' (by norm_num)]; dsimp [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5]; nlinarith only [hr1_lo, hr1_hi, hr2_lo, hr2_hi, hy3_lo, hy3_hi, hr4_lo, hr4_hi, hr5_lo, hr5_hi],
    by rw [lt_sqrt (by norm_num)]; dsimp [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5]; nlinarith only [hr1_lo, hr1_hi, hr2_lo, hr2_hi, hy3_lo, hy3_hi, hr4_lo, hr4_hi, hr5_lo, hr5_hi],
    by rw [sqrt_lt' (by norm_num)]; dsimp [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5]; nlinarith only [hr1_lo, hr1_hi, hr2_lo, hr2_hi, hy3_lo, hy3_hi, hr4_lo, hr4_hi, hr5_lo, hr5_hi],
    by rw [lt_sqrt (by norm_num)]; dsimp [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5]; nlinarith only [hr1_lo, hr1_hi, hr2_lo, hr2_hi, hy3_lo, hy3_hi, hr4_lo, hr4_hi, hr5_lo, hr5_hi],
    by rw [sqrt_lt' (by norm_num)]; dsimp [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5]; nlinarith only [hr1_lo, hr1_hi, hr2_lo, hr2_hi, hy3_lo, hy3_hi, hr4_lo, hr4_hi, hr5_lo, hr5_hi],
    by rw [lt_sqrt (by norm_num)]; norm_num [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5],
    by rw [sqrt_lt' (by norm_num)]; norm_num [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5],
    by norm_num [alC2vX3],
    by norm_num [alC2vX3],
    by linarith only [hr1_lo, hr2_lo, hy3_lo, hr4_lo, hr5_lo],
    by linarith only [hr1_hi, hr2_hi, hy3_hi, hr4_hi, hr5_hi],
    by
      have h : (0.9945396 : ℝ) < Real.sqrt (alC2vX3 ^ 2 + alC2vY3 ^ 2) := by rw [lt_sqrt (by norm_num)]; dsimp [alC2vX3]; nlinarith only [hy3_lo]
      linarith,
    by
      have h : Real.sqrt (alC2vX3 ^ 2 + alC2vY3 ^ 2) < (0.994542 : ℝ) := by rw [sqrt_lt' (by norm_num)]; dsimp [alC2vX3]; nlinarith only [hy3_lo, hy3_hi]
      linarith,
    by rw [lt_sqrt (by norm_num)]; dsimp [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5]; nlinarith only [hr1_lo, hr1_hi, hr2_lo, hr2_hi, hy3_lo, hy3_hi, hr4_lo, hr4_hi, hr5_lo, hr5_hi],
    by rw [sqrt_lt' (by norm_num)]; dsimp [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5]; nlinarith only [hr1_lo, hr1_hi, hr2_lo, hr2_hi, hy3_lo, hy3_hi, hr4_lo, hr4_hi, hr5_lo, hr5_hi],
    by rw [lt_sqrt (by norm_num)]; dsimp [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5]; nlinarith only [hr1_lo, hr1_hi, hr2_lo, hr2_hi, hy3_lo, hy3_hi, hr4_lo, hr4_hi, hr5_lo, hr5_hi],
    by rw [sqrt_lt' (by norm_num)]; dsimp [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5]; nlinarith only [hr1_lo, hr1_hi, hr2_lo, hr2_hi, hy3_lo, hy3_hi, hr4_lo, hr4_hi, hr5_lo, hr5_hi],
    by rw [lt_sqrt (by norm_num)]; dsimp [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5]; nlinarith only [hr1_lo, hr1_hi, hr2_lo, hr2_hi, hy3_lo, hy3_hi, hr4_lo, hr4_hi, hr5_lo, hr5_hi],
    by rw [sqrt_lt' (by norm_num)]; dsimp [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5]; nlinarith only [hr1_lo, hr1_hi, hr2_lo, hr2_hi, hy3_lo, hy3_hi, hr4_lo, hr4_hi, hr5_lo, hr5_hi],
    by rw [lt_sqrt (by norm_num)]; dsimp [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5]; nlinarith only [hr1_lo, hr1_hi, hr2_lo, hr2_hi, hy3_lo, hy3_hi, hr4_lo, hr4_hi, hr5_lo, hr5_hi],
    by rw [sqrt_lt' (by norm_num)]; dsimp [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5]; nlinarith only [hr1_lo, hr1_hi, hr2_lo, hr2_hi, hy3_lo, hy3_hi, hr4_lo, hr4_hi, hr5_lo, hr5_hi],
    by linarith only [hr1_lo, hr2_lo, hy3_lo, hr4_lo, hr5_lo],
    by linarith only [hr1_hi, hr2_hi, hy3_hi, hr4_hi, hr5_hi],
    by rw [lt_sqrt (by norm_num)]; norm_num [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5],
    by rw [sqrt_lt' (by norm_num)]; norm_num [alC2vZ1, alC2vZ2, alC2vZ3, alC2vX3, alC2vZ4, alC2vZ5],
    by linarith only [hr1_lo, hr2_lo, hy3_lo, hr4_lo, hr5_lo],
    by linarith only [hr1_hi, hr2_hi, hy3_hi, hr4_hi, hr5_hi]⟩

private lemma al_c4v_chord_bounds :
    (0.956090 : ℝ) < Real.sqrt (2 - 2 * alC4vH1) ∧ Real.sqrt (2 - 2 * alC4vH1) < 0.956095 ∧
    (1.457366 : ℝ) < Real.sqrt (2 - 2 * alC4vH2) ∧ Real.sqrt (2 - 2 * alC4vH2) < 1.457371 ∧
    (1.860430 : ℝ) < Real.sqrt (2 - 2 * alC4vH3) ∧ Real.sqrt (2 - 2 * alC4vH3) < 1.860435 ∧
    (1.187611 : ℝ) < Real.sqrt 2 * alC4vR1 ∧ Real.sqrt 2 * alC4vR1 < 1.187616 ∧
    (1.679536 : ℝ) < 2 * alC4vR1 ∧ 2 * alC4vR1 < 1.679541 ∧
    (1.411494 : ℝ) < Real.sqrt 2 * alC4vR2 ∧ Real.sqrt 2 * alC4vR2 < 1.411499 ∧
    (1.996155 : ℝ) < 2 * alC4vR2 ∧ 2 * alC4vR2 < 1.996160 ∧
    (0.965624 : ℝ) < Real.sqrt 2 * alC4vR3 ∧ Real.sqrt 2 * alC4vR3 < 0.965629 ∧
    (1.365600 : ℝ) < 2 * alC4vR3 ∧ 2 * alC4vR3 < 1.365605 ∧
    (0.939121 : ℝ) < Real.sqrt (2 - 2 * (alC4vR1 * alC4vR2 * Real.sqrt 2 / 2 + alC4vH1 * alC4vH2)) ∧ Real.sqrt (2 - 2 * (alC4vR1 * alC4vR2 * Real.sqrt 2 / 2 + alC4vH1 * alC4vH2)) < 0.939126 ∧
    (1.803498 : ℝ) < Real.sqrt (2 - 2 * (-alC4vR1 * alC4vR2 * Real.sqrt 2 / 2 + alC4vH1 * alC4vH2)) ∧ Real.sqrt (2 - 2 * (-alC4vR1 * alC4vR2 * Real.sqrt 2 / 2 + alC4vH1 * alC4vH2)) < 1.803503 ∧
    (0.972463 : ℝ) < Real.sqrt (2 - 2 * (alC4vR2 * alC4vR3 * Real.sqrt 2 / 2 + alC4vH2 * alC4vH3)) ∧ Real.sqrt (2 - 2 * (alC4vR2 * alC4vR3 * Real.sqrt 2 / 2 + alC4vH2 * alC4vH3)) < 0.972468 ∧
    (1.695059 : ℝ) < Real.sqrt (2 - 2 * (-alC4vR2 * alC4vR3 * Real.sqrt 2 / 2 + alC4vH2 * alC4vH3)) ∧ Real.sqrt (2 - 2 * (-alC4vR2 * alC4vR3 * Real.sqrt 2 / 2 + alC4vH2 * alC4vH3)) < 1.695064 ∧
    (1.283182 : ℝ) < Real.sqrt (2 - 2 * (alC4vR1 * alC4vR3 + alC4vH1 * alC4vH3)) ∧ Real.sqrt (2 - 2 * (alC4vR1 * alC4vR3 + alC4vH1 * alC4vH3)) < 1.283187 ∧
    (1.671330 : ℝ) < Real.sqrt (2 - 2 * alC4vH1 * alC4vH3) ∧ Real.sqrt (2 - 2 * alC4vH1 * alC4vH3) < 1.671335 ∧
    (1.984977 : ℝ) < Real.sqrt (2 - 2 * (-alC4vR1 * alC4vR3 + alC4vH1 * alC4vH3)) ∧ Real.sqrt (2 - 2 * (-alC4vR1 * alC4vR3 + alC4vH1 * alC4vH3)) < 1.984982 := by
  have hs2_lo : (1.4142134 : ℝ) < Real.sqrt 2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have hs2_hi : Real.sqrt 2 < (1.4142137 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have hq1_lo : (0.8397691 : ℝ) < alC4vR1 := by unfold alC4vR1 alC4vH1; rw [lt_sqrt (by norm_num)]; norm_num
  have hq1_hi : alC4vR1 < (0.8397694 : ℝ) := by unfold alC4vR1 alC4vH1; rw [sqrt_lt' (by norm_num)]; norm_num
  have hq2_lo : (0.9980784 : ℝ) < alC4vR2 := by unfold alC4vR2 alC4vH2; rw [lt_sqrt (by norm_num)]; norm_num
  have hq2_hi : alC4vR2 < (0.9980787 : ℝ) := by unfold alC4vR2 alC4vH2; rw [sqrt_lt' (by norm_num)]; norm_num
  have hq3_lo : (0.6828009 : ℝ) < alC4vR3 := by unfold alC4vR3 alC4vH3; rw [lt_sqrt (by norm_num)]; norm_num
  have hq3_hi : alC4vR3 < (0.6828013 : ℝ) := by unfold alC4vR3 alC4vH3; rw [sqrt_lt' (by norm_num)]; norm_num
  have hq12_lo : (0.8381552 : ℝ) < alC4vR1 * alC4vR2 := by nlinarith only [hq1_lo, hq2_lo]
  have hq12_hi : alC4vR1 * alC4vR2 < (0.8381562 : ℝ) := by nlinarith only [hq1_lo, hq1_hi, hq2_lo, hq2_hi]
  have hq23_lo : (0.6814888 : ℝ) < alC4vR2 * alC4vR3 := by nlinarith only [hq2_lo, hq3_lo]
  have hq23_hi : alC4vR2 * alC4vR3 < (0.6814896 : ℝ) := by nlinarith only [hq2_lo, hq2_hi, hq3_lo, hq3_hi]
  exact ⟨
    by rw [lt_sqrt (by norm_num)]; norm_num [alC4vH1, alC4vH2, alC4vH3],
    by rw [sqrt_lt' (by norm_num)]; norm_num [alC4vH1, alC4vH2, alC4vH3],
    by rw [lt_sqrt (by norm_num)]; norm_num [alC4vH1, alC4vH2, alC4vH3],
    by rw [sqrt_lt' (by norm_num)]; norm_num [alC4vH1, alC4vH2, alC4vH3],
    by rw [lt_sqrt (by norm_num)]; norm_num [alC4vH1, alC4vH2, alC4vH3],
    by rw [sqrt_lt' (by norm_num)]; norm_num [alC4vH1, alC4vH2, alC4vH3],
    by nlinarith only [hs2_lo, hq1_lo, hq2_lo, hq3_lo],
    by nlinarith only [hs2_lo, hs2_hi, hq1_lo, hq1_hi, hq2_lo, hq2_hi, hq3_lo, hq3_hi],
    by linarith only [hq1_lo, hq2_lo, hq3_lo],
    by linarith only [hq1_hi, hq2_hi, hq3_hi],
    by nlinarith only [hs2_lo, hq1_lo, hq2_lo, hq3_lo],
    by nlinarith only [hs2_lo, hs2_hi, hq1_lo, hq1_hi, hq2_lo, hq2_hi, hq3_lo, hq3_hi],
    by linarith only [hq1_lo, hq2_lo, hq3_lo],
    by linarith only [hq1_hi, hq2_hi, hq3_hi],
    by nlinarith only [hs2_lo, hq1_lo, hq2_lo, hq3_lo],
    by nlinarith only [hs2_lo, hs2_hi, hq1_lo, hq1_hi, hq2_lo, hq2_hi, hq3_lo, hq3_hi],
    by linarith only [hq1_lo, hq2_lo, hq3_lo],
    by linarith only [hq1_hi, hq2_hi, hq3_hi],
    by rw [lt_sqrt (by norm_num)]; dsimp [alC4vH1, alC4vH2, alC4vH3]; nlinarith only [hq12_lo, hq12_hi, hq23_lo, hq23_hi, hs2_lo, hs2_hi],
    by rw [sqrt_lt' (by norm_num)]; dsimp [alC4vH1, alC4vH2, alC4vH3]; nlinarith only [hq12_lo, hq12_hi, hq23_lo, hq23_hi, hs2_lo, hs2_hi],
    by rw [lt_sqrt (by norm_num)]; dsimp [alC4vH1, alC4vH2, alC4vH3]; nlinarith only [hq12_lo, hq12_hi, hq23_lo, hq23_hi, hs2_lo, hs2_hi],
    by rw [sqrt_lt' (by norm_num)]; dsimp [alC4vH1, alC4vH2, alC4vH3]; nlinarith only [hq12_lo, hq12_hi, hq23_lo, hq23_hi, hs2_lo, hs2_hi],
    by rw [lt_sqrt (by norm_num)]; dsimp [alC4vH1, alC4vH2, alC4vH3]; nlinarith only [hq12_lo, hq12_hi, hq23_lo, hq23_hi, hs2_lo, hs2_hi],
    by rw [sqrt_lt' (by norm_num)]; dsimp [alC4vH1, alC4vH2, alC4vH3]; nlinarith only [hq12_lo, hq12_hi, hq23_lo, hq23_hi, hs2_lo, hs2_hi],
    by rw [lt_sqrt (by norm_num)]; dsimp [alC4vH1, alC4vH2, alC4vH3]; nlinarith only [hq12_lo, hq12_hi, hq23_lo, hq23_hi, hs2_lo, hs2_hi],
    by rw [sqrt_lt' (by norm_num)]; dsimp [alC4vH1, alC4vH2, alC4vH3]; nlinarith only [hq12_lo, hq12_hi, hq23_lo, hq23_hi, hs2_lo, hs2_hi],
    by rw [lt_sqrt (by norm_num)]; dsimp [alC4vH1, alC4vH2, alC4vH3]; nlinarith only [hq1_lo, hq1_hi, hq3_lo, hq3_hi],
    by rw [sqrt_lt' (by norm_num)]; dsimp [alC4vH1, alC4vH2, alC4vH3]; nlinarith only [hq1_lo, hq1_hi, hq3_lo, hq3_hi],
    by rw [lt_sqrt (by norm_num)]; norm_num [alC4vH1, alC4vH2, alC4vH3],
    by rw [sqrt_lt' (by norm_num)]; norm_num [alC4vH1, alC4vH2, alC4vH3],
    by rw [lt_sqrt (by norm_num)]; dsimp [alC4vH1, alC4vH2, alC4vH3]; nlinarith only [hq1_lo, hq1_hi, hq3_lo, hq3_hi],
    by rw [sqrt_lt' (by norm_num)]; dsimp [alC4vH1, alC4vH2, alC4vH3]; nlinarith only [hq1_lo, hq1_hi, hq3_lo, hq3_hi]⟩

private lemma al_c6v_chord_bounds :
    (1.085821 : ℝ) < Real.sqrt (2 - 2 * alC6vH1) ∧ Real.sqrt (2 - 2 * alC6vH1) < 1.085826 ∧
    (1.771452 : ℝ) < Real.sqrt (2 - 2 * alC6vH2) ∧ Real.sqrt (2 - 2 * alC6vH2) < 1.771457 ∧
    (0.911861 : ℝ) < alC6vR1 ∧ alC6vR1 < 0.911866 ∧
    (1.579391 : ℝ) < Real.sqrt 3 * alC6vR1 ∧ Real.sqrt 3 * alC6vR1 < 1.579396 ∧
    (1.823724 : ℝ) < 2 * alC6vR1 ∧ 2 * alC6vR1 < 1.823729 ∧
    (0.822317 : ℝ) < alC6vR2 ∧ alC6vR2 < 0.822322 ∧
    (1.424297 : ℝ) < Real.sqrt 3 * alC6vR2 ∧ Real.sqrt 3 * alC6vR2 < 1.424302 ∧
    (1.644637 : ℝ) < 2 * alC6vR2 ∧ 2 * alC6vR2 < 1.644642 ∧
    (1.080921 : ℝ) < Real.sqrt (2 - 2 * (alC6vR1 * alC6vR2 * Real.sqrt 3 / 2 + alC6vH1 * alC6vH2)) ∧ Real.sqrt (2 - 2 * (alC6vR1 * alC6vR2 * Real.sqrt 3 / 2 + alC6vH1 * alC6vH2)) < 1.080926 ∧
    (1.570718 : ℝ) < Real.sqrt (2 - 2 * alC6vH1 * alC6vH2) ∧ Real.sqrt (2 - 2 * alC6vH1 * alC6vH2) < 1.570723 ∧
    (1.940598 : ℝ) < Real.sqrt (2 - 2 * (-alC6vR1 * alC6vR2 * Real.sqrt 3 / 2 + alC6vH1 * alC6vH2)) ∧ Real.sqrt (2 - 2 * (-alC6vR1 * alC6vR2 * Real.sqrt 3 / 2 + alC6vH1 * alC6vH2)) < 1.940603 := by
  have hs3_lo : (1.7320507 : ℝ) < Real.sqrt 3 := by rw [lt_sqrt (by norm_num)]; norm_num
  have hs3_hi : Real.sqrt 3 < (1.7320509 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have hp1_lo : (0.9118633 : ℝ) < alC6vR1 := by unfold alC6vR1 alC6vH1; rw [lt_sqrt (by norm_num)]; norm_num
  have hp1_hi : alC6vR1 < (0.9118636 : ℝ) := by unfold alC6vR1 alC6vH1; rw [sqrt_lt' (by norm_num)]; norm_num
  have hp2_lo : (0.8223197 : ℝ) < alC6vR2 := by unfold alC6vR2 alC6vH2; rw [lt_sqrt (by norm_num)]; norm_num
  have hp2_hi : alC6vR2 < (0.8223200 : ℝ) := by unfold alC6vR2 alC6vH2; rw [sqrt_lt' (by norm_num)]; norm_num
  have hp12_lo : (0.7498431 : ℝ) < alC6vR1 * alC6vR2 := by nlinarith only [hp1_lo, hp2_lo]
  have hp12_hi : alC6vR1 * alC6vR2 < (0.7498438 : ℝ) := by nlinarith only [hp1_lo, hp1_hi, hp2_lo, hp2_hi]
  exact ⟨
    by rw [lt_sqrt (by norm_num)]; norm_num [alC6vH1, alC6vH2],
    by rw [sqrt_lt' (by norm_num)]; norm_num [alC6vH1, alC6vH2],
    by rw [lt_sqrt (by norm_num)]; norm_num [alC6vH1, alC6vH2],
    by rw [sqrt_lt' (by norm_num)]; norm_num [alC6vH1, alC6vH2],
    by linarith only [hp1_lo, hp2_lo],
    by linarith only [hp1_hi, hp2_hi],
    by nlinarith only [hs3_lo, hp1_lo, hp2_lo],
    by nlinarith only [hs3_lo, hs3_hi, hp1_lo, hp1_hi, hp2_lo, hp2_hi],
    by linarith only [hp1_lo, hp2_lo],
    by linarith only [hp1_hi, hp2_hi],
    by linarith only [hp1_lo, hp2_lo],
    by linarith only [hp1_hi, hp2_hi],
    by nlinarith only [hs3_lo, hp1_lo, hp2_lo],
    by nlinarith only [hs3_lo, hs3_hi, hp1_lo, hp1_hi, hp2_lo, hp2_hi],
    by linarith only [hp1_lo, hp2_lo],
    by linarith only [hp1_hi, hp2_hi],
    by rw [lt_sqrt (by norm_num)]; dsimp [alC6vH1, alC6vH2]; nlinarith only [hp12_lo, hp12_hi, hs3_lo, hs3_hi],
    by rw [sqrt_lt' (by norm_num)]; dsimp [alC6vH1, alC6vH2]; nlinarith only [hp12_lo, hp12_hi, hs3_lo, hs3_hi],
    by rw [lt_sqrt (by norm_num)]; norm_num [alC6vH1, alC6vH2],
    by rw [sqrt_lt' (by norm_num)]; norm_num [alC6vH1, alC6vH2],
    by rw [lt_sqrt (by norm_num)]; dsimp [alC6vH1, alC6vH2]; nlinarith only [hp12_lo, hp12_hi, hs3_lo, hs3_hi],
    by rw [sqrt_lt' (by norm_num)]; dsimp [alC6vH1, alC6vH2]; nlinarith only [hp12_lo, hp12_hi, hs3_lo, hs3_hi]⟩

private lemma al_d11h_chord_bounds :
    (1.999998 : ℝ) < (2 : ℝ) ∧ (2 : ℝ) < 2.000002 ∧
    (1.414211 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.414216 ∧
    (0.563463 : ℝ) < 2 * Real.sin (π / 11) ∧ 2 * Real.sin (π / 11) < 0.563468 ∧
    (1.081279 : ℝ) < 2 * Real.sin (2 * π / 11) ∧ 2 * Real.sin (2 * π / 11) < 1.081284 ∧
    (1.511497 : ℝ) < 2 * Real.sin (3 * π / 11) ∧ 2 * Real.sin (3 * π / 11) < 1.511502 ∧
    (1.819261 : ℝ) < 2 * Real.sin (4 * π / 11) ∧ 2 * Real.sin (4 * π / 11) < 1.819266 ∧
    (1.979640 : ℝ) < 2 * Real.sin (5 * π / 11) ∧ 2 * Real.sin (5 * π / 11) < 1.979645 := by
  have hpi_lo : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := pi_lt_d6
  --Helper: sin monotone on [0, pi/2], cos antitone on [0, pi/2]
  have sin_b : ∀ {x lo hi slo shi : ℝ}, 0 ≤ lo → lo < x → x < hi → hi ≤ π / 2 →
      slo < lo - lo ^ 3 / 6 + lo ^ 5 / 120 - lo ^ 7 / 5040 →
      hi - hi ^ 3 / 6 + hi ^ 5 / 120 - hi ^ 7 / 5040 + hi ^ 9 / 362880 < shi →
      slo < Real.sin x ∧ Real.sin x < shi := by
    intro x lo hi slo shi h0 h1 h2 h3 hs1 hs2
    have hml := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith⟩ ⟨by linarith [Real.pi_pos], by linarith⟩ h1
    have hmu := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith⟩ ⟨by linarith [Real.pi_pos], h3⟩ h2
    exact ⟨lt_of_lt_of_le hs1 (le_trans (al_trig_taylor h0).2.2.1 hml.le),
      lt_of_le_of_lt (le_trans hmu.le (al_trig_taylor (by linarith)).2.2.2) hs2⟩
  have cos_b : ∀ {x lo hi clo chi : ℝ}, 0 ≤ lo → lo < x → x < hi → hi ≤ π / 2 →
      clo < 1 - hi ^ 2 / 2 + hi ^ 4 / 24 - hi ^ 6 / 720 + hi ^ 8 / 40320 - hi ^ 10 / 3628800 →
      1 - lo ^ 2 / 2 + lo ^ 4 / 24 - lo ^ 6 / 720 + lo ^ 8 / 40320 < chi →
      clo < Real.cos x ∧ Real.cos x < chi := by
    intro x lo hi clo chi h0 h1 h2 h3 hc1 hc2
    have hml := Real.strictAntiOn_cos ⟨h0, by linarith [Real.pi_pos]⟩ ⟨by linarith, by linarith [Real.pi_pos]⟩ h1
    have hmu := Real.strictAntiOn_cos ⟨by linarith, by linarith [Real.pi_pos]⟩ ⟨by linarith, by linarith [Real.pi_pos]⟩ h2
    exact ⟨lt_of_lt_of_le hc1 (le_trans (al_trig_taylor (by linarith)).1 hmu.le),
      lt_of_le_of_lt (le_trans hml.le (al_trig_taylor h0).2.1) hc2⟩
  have hs1 := sin_b (x := π / 11) (lo := 0.2855992) (hi := 0.2855994) (slo := 0.2817324) (shi := 0.2817327)
    (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
  have hs2 := sin_b (x := 2 * π / 11) (lo := 0.5711985) (hi := 0.5711988) (slo := 0.5406406) (shi := 0.5406410)
    (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
  have hc3 := cos_b (x := 5 * π / 22) (lo := 0.7139981) (hi := 0.7139985) (clo := 0.7557493) (chi := 0.7557498)
    (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
  have hc4 := cos_b (x := 3 * π / 22) (lo := 0.4283989) (hi := 0.4283991) (clo := 0.9096318) (chi := 0.9096322)
    (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
  have hc5 := cos_b (x := π / 22) (lo := 0.1427996) (hi := 0.1427997) (clo := 0.9898213) (chi := 0.9898216)
    (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
  have heq3 : Real.sin (3 * π / 11) = Real.cos (5 * π / 22) := by
    rw [show (3 * π / 11 : ℝ) = π / 2 - 5 * π / 22 by ring, Real.sin_pi_div_two_sub]
  have heq4 : Real.sin (4 * π / 11) = Real.cos (3 * π / 22) := by
    rw [show (4 * π / 11 : ℝ) = π / 2 - 3 * π / 22 by ring, Real.sin_pi_div_two_sub]
  have heq5 : Real.sin (5 * π / 11) = Real.cos (π / 22) := by
    rw [show (5 * π / 11 : ℝ) = π / 2 - π / 22 by ring, Real.sin_pi_div_two_sub]
  exact ⟨by norm_num, by norm_num,
    by rw [lt_sqrt (by norm_num)]; norm_num, by rw [sqrt_lt' (by norm_num)]; norm_num,
    by linarith only [hs1.1], by linarith only [hs1.2],
    by linarith only [hs2.1], by linarith only [hs2.2],
    by rw [heq3]; linarith only [hc3.1], by rw [heq3]; linarith only [hc3.2],
    by rw [heq4]; linarith only [hc4.1], by rw [heq4]; linarith only [hc4.2],
    by rw [heq5]; linarith only [hc5.1], by rw [heq5]; linarith only [hc5.2]⟩

noncomputable def alCfarC2v : ℝ :=
  (2 / (Real.sqrt (2 - 2 * alC2vZ1)) +
    2 / (Real.sqrt (2 - 2 * alC2vZ2)) +
    4 / (Real.sqrt (2 - 2 * alC2vZ3)) +
    2 / (Real.sqrt (2 - 2 * alC2vZ4)) +
    2 / (Real.sqrt (2 - 2 * alC2vZ5)) +
    1 / (2 * alC2vR1) +
    4 / (Real.sqrt (2 - 2 * alC2vZ1 * alC2vZ2)) +
    4 / (Real.sqrt (2 - 2 * (alC2vR1 * alC2vY3 + alC2vZ1 * alC2vZ3))) +
    4 / (Real.sqrt (2 - 2 * (-alC2vR1 * alC2vY3 + alC2vZ1 * alC2vZ3))) +
    4 / (Real.sqrt (2 - 2 * alC2vZ1 * alC2vZ4)) +
    2 / (Real.sqrt (2 - 2 * (alC2vR1 * alC2vR5 + alC2vZ1 * alC2vZ5))) +
    2 / (Real.sqrt (2 - 2 * (-alC2vR1 * alC2vR5 + alC2vZ1 * alC2vZ5))) +
    1 / (2 * alC2vR2) +
    4 / (Real.sqrt (2 - 2 * (alC2vR2 * alC2vX3 + alC2vZ2 * alC2vZ3))) +
    4 / (Real.sqrt (2 - 2 * (-alC2vR2 * alC2vX3 + alC2vZ2 * alC2vZ3))) +
    2 / (Real.sqrt (2 - 2 * (alC2vR2 * alC2vR4 + alC2vZ2 * alC2vZ4))) +
    2 / (Real.sqrt (2 - 2 * (-alC2vR2 * alC2vR4 + alC2vZ2 * alC2vZ4))) +
    4 / (Real.sqrt (2 - 2 * alC2vZ2 * alC2vZ5)) +
    2 / (2 * alC2vX3) +
    2 / (2 * alC2vY3) +
    2 / (2 * Real.sqrt (alC2vX3 ^ 2 + alC2vY3 ^ 2)) +
    4 / (Real.sqrt (2 - 2 * (alC2vX3 * alC2vR4 + alC2vZ3 * alC2vZ4))) +
    4 / (Real.sqrt (2 - 2 * (-alC2vX3 * alC2vR4 + alC2vZ3 * alC2vZ4))) +
    4 / (Real.sqrt (2 - 2 * (alC2vY3 * alC2vR5 + alC2vZ3 * alC2vZ5))) +
    4 / (Real.sqrt (2 - 2 * (-alC2vY3 * alC2vR5 + alC2vZ3 * alC2vZ5))) +
    1 / (2 * alC2vR4) +
    4 / (Real.sqrt (2 - 2 * alC2vZ4 * alC2vZ5)) +
    1 / (2 * alC2vR5)) / 13

noncomputable def alCfarC4v : ℝ :=
  (4 / (Real.sqrt (2 - 2 * alC4vH1)) +
    4 / (Real.sqrt (2 - 2 * alC4vH2)) +
    4 / (Real.sqrt (2 - 2 * alC4vH3)) +
    4 / (Real.sqrt 2 * alC4vR1) +
    2 / (2 * alC4vR1) +
    4 / (Real.sqrt 2 * alC4vR2) +
    2 / (2 * alC4vR2) +
    4 / (Real.sqrt 2 * alC4vR3) +
    2 / (2 * alC4vR3) +
    8 / (Real.sqrt (2 - 2 * (alC4vR1 * alC4vR2 * Real.sqrt 2 / 2 + alC4vH1 * alC4vH2))) +
    8 / (Real.sqrt (2 - 2 * (-alC4vR1 * alC4vR2 * Real.sqrt 2 / 2 + alC4vH1 * alC4vH2))) +
    8 / (Real.sqrt (2 - 2 * (alC4vR2 * alC4vR3 * Real.sqrt 2 / 2 + alC4vH2 * alC4vH3))) +
    8 / (Real.sqrt (2 - 2 * (-alC4vR2 * alC4vR3 * Real.sqrt 2 / 2 + alC4vH2 * alC4vH3))) +
    4 / (Real.sqrt (2 - 2 * (alC4vR1 * alC4vR3 + alC4vH1 * alC4vH3))) +
    8 / (Real.sqrt (2 - 2 * alC4vH1 * alC4vH3)) +
    4 / (Real.sqrt (2 - 2 * (-alC4vR1 * alC4vR3 + alC4vH1 * alC4vH3)))) / 13

noncomputable def alCfarC6v : ℝ :=
  (6 / (Real.sqrt (2 - 2 * alC6vH1)) +
    6 / (Real.sqrt (2 - 2 * alC6vH2)) +
    6 / (alC6vR1) +
    6 / (Real.sqrt 3 * alC6vR1) +
    3 / (2 * alC6vR1) +
    6 / (alC6vR2) +
    6 / (Real.sqrt 3 * alC6vR2) +
    3 / (2 * alC6vR2) +
    12 / (Real.sqrt (2 - 2 * (alC6vR1 * alC6vR2 * Real.sqrt 3 / 2 + alC6vH1 * alC6vH2))) +
    12 / (Real.sqrt (2 - 2 * alC6vH1 * alC6vH2)) +
    12 / (Real.sqrt (2 - 2 * (-alC6vR1 * alC6vR2 * Real.sqrt 3 / 2 + alC6vH1 * alC6vH2)))) / 13

noncomputable def alCfarD11h : ℝ :=
  (1 / ((2 : ℝ)) +
    22 / (Real.sqrt 2) +
    11 / (2 * Real.sin (π / 11)) +
    11 / (2 * Real.sin (2 * π / 11)) +
    11 / (2 * Real.sin (3 * π / 11)) +
    11 / (2 * Real.sin (4 * π / 11)) +
    11 / (2 * Real.sin (5 * π / 11))) / 13

private lemma al_cfar_c2v_bounds :
    (58.8531 : ℝ) < 13 * alCfarC2v ∧ 13 * alCfarC2v < 58.8534 := by
  obtain ⟨hc2v01_lo, hc2v01_hi, hc2v02_lo, hc2v02_hi, hc2v03_lo, hc2v03_hi, hc2v04_lo, hc2v04_hi, hc2v05_lo, hc2v05_hi, hc2v11_lo, hc2v11_hi, hc2v12_lo, hc2v12_hi, hc2v13m_lo, hc2v13m_hi, hc2v13p_lo, hc2v13p_hi, hc2v14_lo, hc2v14_hi, hc2v15m_lo, hc2v15m_hi, hc2v15p_lo, hc2v15p_hi, hc2v22_lo, hc2v22_hi, hc2v23m_lo, hc2v23m_hi, hc2v23p_lo, hc2v23p_hi, hc2v24m_lo, hc2v24m_hi, hc2v24p_lo, hc2v24p_hi, hc2v25_lo, hc2v25_hi, hc2v33x_lo, hc2v33x_hi, hc2v33y_lo, hc2v33y_hi, hc2v33d_lo, hc2v33d_hi, hc2v34m_lo, hc2v34m_hi, hc2v34p_lo, hc2v34p_hi, hc2v35m_lo, hc2v35m_hi, hc2v35p_lo, hc2v35p_hi, hc2v44_lo, hc2v44_hi, hc2v45_lo, hc2v45_hi, hc2v55_lo, hc2v55_hi⟩ := al_c2v_chord_bounds
  have div_b : ∀ {m d dLo dHi : ℝ}, 0 < m → 0 < dLo → dLo < d → d < dHi → m / dHi < m / d ∧ m / d < m / dLo :=
    fun hm hdLo h1 h2 => ⟨div_lt_div_of_pos_left hm (lt_trans hdLo h1) h2, div_lt_div_of_pos_left hm hdLo h1⟩
  have rc2v01 := div_b (by norm_num : (0 : ℝ) < 2) (by norm_num) hc2v01_lo hc2v01_hi
  have rc2v02 := div_b (by norm_num : (0 : ℝ) < 2) (by norm_num) hc2v02_lo hc2v02_hi
  have rc2v03 := div_b (by norm_num : (0 : ℝ) < 4) (by norm_num) hc2v03_lo hc2v03_hi
  have rc2v04 := div_b (by norm_num : (0 : ℝ) < 2) (by norm_num) hc2v04_lo hc2v04_hi
  have rc2v05 := div_b (by norm_num : (0 : ℝ) < 2) (by norm_num) hc2v05_lo hc2v05_hi
  have rc2v11 := div_b (by norm_num : (0 : ℝ) < 1) (by norm_num) hc2v11_lo hc2v11_hi
  have rc2v12 := div_b (by norm_num : (0 : ℝ) < 4) (by norm_num) hc2v12_lo hc2v12_hi
  have rc2v13m := div_b (by norm_num : (0 : ℝ) < 4) (by norm_num) hc2v13m_lo hc2v13m_hi
  have rc2v13p := div_b (by norm_num : (0 : ℝ) < 4) (by norm_num) hc2v13p_lo hc2v13p_hi
  have rc2v14 := div_b (by norm_num : (0 : ℝ) < 4) (by norm_num) hc2v14_lo hc2v14_hi
  have rc2v15m := div_b (by norm_num : (0 : ℝ) < 2) (by norm_num) hc2v15m_lo hc2v15m_hi
  have rc2v15p := div_b (by norm_num : (0 : ℝ) < 2) (by norm_num) hc2v15p_lo hc2v15p_hi
  have rc2v22 := div_b (by norm_num : (0 : ℝ) < 1) (by norm_num) hc2v22_lo hc2v22_hi
  have rc2v23m := div_b (by norm_num : (0 : ℝ) < 4) (by norm_num) hc2v23m_lo hc2v23m_hi
  have rc2v23p := div_b (by norm_num : (0 : ℝ) < 4) (by norm_num) hc2v23p_lo hc2v23p_hi
  have rc2v24m := div_b (by norm_num : (0 : ℝ) < 2) (by norm_num) hc2v24m_lo hc2v24m_hi
  have rc2v24p := div_b (by norm_num : (0 : ℝ) < 2) (by norm_num) hc2v24p_lo hc2v24p_hi
  have rc2v25 := div_b (by norm_num : (0 : ℝ) < 4) (by norm_num) hc2v25_lo hc2v25_hi
  have rc2v33x := div_b (by norm_num : (0 : ℝ) < 2) (by norm_num) hc2v33x_lo hc2v33x_hi
  have rc2v33y := div_b (by norm_num : (0 : ℝ) < 2) (by norm_num) hc2v33y_lo hc2v33y_hi
  have rc2v33d := div_b (by norm_num : (0 : ℝ) < 2) (by norm_num) hc2v33d_lo hc2v33d_hi
  have rc2v34m := div_b (by norm_num : (0 : ℝ) < 4) (by norm_num) hc2v34m_lo hc2v34m_hi
  have rc2v34p := div_b (by norm_num : (0 : ℝ) < 4) (by norm_num) hc2v34p_lo hc2v34p_hi
  have rc2v35m := div_b (by norm_num : (0 : ℝ) < 4) (by norm_num) hc2v35m_lo hc2v35m_hi
  have rc2v35p := div_b (by norm_num : (0 : ℝ) < 4) (by norm_num) hc2v35p_lo hc2v35p_hi
  have rc2v44 := div_b (by norm_num : (0 : ℝ) < 1) (by norm_num) hc2v44_lo hc2v44_hi
  have rc2v45 := div_b (by norm_num : (0 : ℝ) < 4) (by norm_num) hc2v45_lo hc2v45_hi
  have rc2v55 := div_b (by norm_num : (0 : ℝ) < 1) (by norm_num) hc2v55_lo hc2v55_hi
  unfold alCfarC2v
  exact ⟨by linarith only [rc2v01.1, rc2v02.1, rc2v03.1, rc2v04.1, rc2v05.1, rc2v11.1, rc2v12.1, rc2v13m.1, rc2v13p.1, rc2v14.1, rc2v15m.1, rc2v15p.1, rc2v22.1, rc2v23m.1, rc2v23p.1, rc2v24m.1, rc2v24p.1, rc2v25.1, rc2v33x.1, rc2v33y.1, rc2v33d.1, rc2v34m.1, rc2v34p.1, rc2v35m.1, rc2v35p.1, rc2v44.1, rc2v45.1, rc2v55.1], by linarith only [rc2v01.2, rc2v02.2, rc2v03.2, rc2v04.2, rc2v05.2, rc2v11.2, rc2v12.2, rc2v13m.2, rc2v13p.2, rc2v14.2, rc2v15m.2, rc2v15p.2, rc2v22.2, rc2v23m.2, rc2v23p.2, rc2v24m.2, rc2v24p.2, rc2v25.2, rc2v33x.2, rc2v33y.2, rc2v33d.2, rc2v34m.2, rc2v34p.2, rc2v35m.2, rc2v35p.2, rc2v44.2, rc2v45.2, rc2v55.2]⟩

private lemma al_cfar_c4v_bounds :
    (58.8994 : ℝ) < 13 * alCfarC4v ∧ 13 * alCfarC4v < 58.8997 := by
  obtain ⟨hc4v01_lo, hc4v01_hi, hc4v02_lo, hc4v02_hi, hc4v03_lo, hc4v03_hi, hc4v11s_lo, hc4v11s_hi, hc4v11d_lo, hc4v11d_hi, hc4v22s_lo, hc4v22s_hi, hc4v22d_lo, hc4v22d_hi, hc4v33s_lo, hc4v33s_hi, hc4v33d_lo, hc4v33d_hi, hc4v12m_lo, hc4v12m_hi, hc4v12p_lo, hc4v12p_hi, hc4v23m_lo, hc4v23m_hi, hc4v23p_lo, hc4v23p_hi, hc4v13a_lo, hc4v13a_hi, hc4v13b_lo, hc4v13b_hi, hc4v13c_lo, hc4v13c_hi⟩ := al_c4v_chord_bounds
  have div_b : ∀ {m d dLo dHi : ℝ}, 0 < m → 0 < dLo → dLo < d → d < dHi → m / dHi < m / d ∧ m / d < m / dLo :=
    fun hm hdLo h1 h2 => ⟨div_lt_div_of_pos_left hm (lt_trans hdLo h1) h2, div_lt_div_of_pos_left hm hdLo h1⟩
  have rc4v01 := div_b (by norm_num : (0 : ℝ) < 4) (by norm_num) hc4v01_lo hc4v01_hi
  have rc4v02 := div_b (by norm_num : (0 : ℝ) < 4) (by norm_num) hc4v02_lo hc4v02_hi
  have rc4v03 := div_b (by norm_num : (0 : ℝ) < 4) (by norm_num) hc4v03_lo hc4v03_hi
  have rc4v11s := div_b (by norm_num : (0 : ℝ) < 4) (by norm_num) hc4v11s_lo hc4v11s_hi
  have rc4v11d := div_b (by norm_num : (0 : ℝ) < 2) (by norm_num) hc4v11d_lo hc4v11d_hi
  have rc4v22s := div_b (by norm_num : (0 : ℝ) < 4) (by norm_num) hc4v22s_lo hc4v22s_hi
  have rc4v22d := div_b (by norm_num : (0 : ℝ) < 2) (by norm_num) hc4v22d_lo hc4v22d_hi
  have rc4v33s := div_b (by norm_num : (0 : ℝ) < 4) (by norm_num) hc4v33s_lo hc4v33s_hi
  have rc4v33d := div_b (by norm_num : (0 : ℝ) < 2) (by norm_num) hc4v33d_lo hc4v33d_hi
  have rc4v12m := div_b (by norm_num : (0 : ℝ) < 8) (by norm_num) hc4v12m_lo hc4v12m_hi
  have rc4v12p := div_b (by norm_num : (0 : ℝ) < 8) (by norm_num) hc4v12p_lo hc4v12p_hi
  have rc4v23m := div_b (by norm_num : (0 : ℝ) < 8) (by norm_num) hc4v23m_lo hc4v23m_hi
  have rc4v23p := div_b (by norm_num : (0 : ℝ) < 8) (by norm_num) hc4v23p_lo hc4v23p_hi
  have rc4v13a := div_b (by norm_num : (0 : ℝ) < 4) (by norm_num) hc4v13a_lo hc4v13a_hi
  have rc4v13b := div_b (by norm_num : (0 : ℝ) < 8) (by norm_num) hc4v13b_lo hc4v13b_hi
  have rc4v13c := div_b (by norm_num : (0 : ℝ) < 4) (by norm_num) hc4v13c_lo hc4v13c_hi
  unfold alCfarC4v
  exact ⟨by linarith only [rc4v01.1, rc4v02.1, rc4v03.1, rc4v11s.1, rc4v11d.1, rc4v22s.1, rc4v22d.1, rc4v33s.1, rc4v33d.1, rc4v12m.1, rc4v12p.1, rc4v23m.1, rc4v23p.1, rc4v13a.1, rc4v13b.1, rc4v13c.1], by linarith only [rc4v01.2, rc4v02.2, rc4v03.2, rc4v11s.2, rc4v11d.2, rc4v22s.2, rc4v22d.2, rc4v33s.2, rc4v33d.2, rc4v12m.2, rc4v12p.2, rc4v23m.2, rc4v23p.2, rc4v13a.2, rc4v13b.2, rc4v13c.2]⟩

private lemma al_cfar_c6v_bounds :
    (59.1947 : ℝ) < 13 * alCfarC6v ∧ 13 * alCfarC6v < 59.1950 := by
  obtain ⟨hc6v01_lo, hc6v01_hi, hc6v02_lo, hc6v02_hi, hc6v11a_lo, hc6v11a_hi, hc6v11b_lo, hc6v11b_hi, hc6v11c_lo, hc6v11c_hi, hc6v22a_lo, hc6v22a_hi, hc6v22b_lo, hc6v22b_hi, hc6v22c_lo, hc6v22c_hi, hc6v12a_lo, hc6v12a_hi, hc6v12b_lo, hc6v12b_hi, hc6v12c_lo, hc6v12c_hi⟩ := al_c6v_chord_bounds
  have div_b : ∀ {m d dLo dHi : ℝ}, 0 < m → 0 < dLo → dLo < d → d < dHi → m / dHi < m / d ∧ m / d < m / dLo :=
    fun hm hdLo h1 h2 => ⟨div_lt_div_of_pos_left hm (lt_trans hdLo h1) h2, div_lt_div_of_pos_left hm hdLo h1⟩
  have rc6v01 := div_b (by norm_num : (0 : ℝ) < 6) (by norm_num) hc6v01_lo hc6v01_hi
  have rc6v02 := div_b (by norm_num : (0 : ℝ) < 6) (by norm_num) hc6v02_lo hc6v02_hi
  have rc6v11a := div_b (by norm_num : (0 : ℝ) < 6) (by norm_num) hc6v11a_lo hc6v11a_hi
  have rc6v11b := div_b (by norm_num : (0 : ℝ) < 6) (by norm_num) hc6v11b_lo hc6v11b_hi
  have rc6v11c := div_b (by norm_num : (0 : ℝ) < 3) (by norm_num) hc6v11c_lo hc6v11c_hi
  have rc6v22a := div_b (by norm_num : (0 : ℝ) < 6) (by norm_num) hc6v22a_lo hc6v22a_hi
  have rc6v22b := div_b (by norm_num : (0 : ℝ) < 6) (by norm_num) hc6v22b_lo hc6v22b_hi
  have rc6v22c := div_b (by norm_num : (0 : ℝ) < 3) (by norm_num) hc6v22c_lo hc6v22c_hi
  have rc6v12a := div_b (by norm_num : (0 : ℝ) < 12) (by norm_num) hc6v12a_lo hc6v12a_hi
  have rc6v12b := div_b (by norm_num : (0 : ℝ) < 12) (by norm_num) hc6v12b_lo hc6v12b_hi
  have rc6v12c := div_b (by norm_num : (0 : ℝ) < 12) (by norm_num) hc6v12c_lo hc6v12c_hi
  unfold alCfarC6v
  exact ⟨by linarith only [rc6v01.1, rc6v02.1, rc6v11a.1, rc6v11b.1, rc6v11c.1, rc6v22a.1, rc6v22b.1, rc6v22c.1, rc6v12a.1, rc6v12b.1, rc6v12c.1], by linarith only [rc6v01.2, rc6v02.2, rc6v11a.2, rc6v11b.2, rc6v11c.2, rc6v22a.2, rc6v22b.2, rc6v22c.2, rc6v12a.2, rc6v12b.2, rc6v12c.2]⟩

private lemma al_cfar_d11h_bounds :
    (64.6318 : ℝ) < 13 * alCfarD11h ∧ 13 * alCfarD11h < 64.6322 := by
  obtain ⟨hd11_2_lo, hd11_2_hi, hd11_s2_lo, hd11_s2_hi, hd11_1_lo, hd11_1_hi, hd11_2s_lo, hd11_2s_hi, hd11_3_lo, hd11_3_hi, hd11_4_lo, hd11_4_hi, hd11_5_lo, hd11_5_hi⟩ := al_d11h_chord_bounds
  have div_b : ∀ {m d dLo dHi : ℝ}, 0 < m → 0 < dLo → dLo < d → d < dHi → m / dHi < m / d ∧ m / d < m / dLo :=
    fun hm hdLo h1 h2 => ⟨div_lt_div_of_pos_left hm (lt_trans hdLo h1) h2, div_lt_div_of_pos_left hm hdLo h1⟩
  have rd11_2 := div_b (by norm_num : (0 : ℝ) < 1) (by norm_num) hd11_2_lo hd11_2_hi
  have rd11_s2 := div_b (by norm_num : (0 : ℝ) < 22) (by norm_num) hd11_s2_lo hd11_s2_hi
  have rd11_1 := div_b (by norm_num : (0 : ℝ) < 11) (by norm_num) hd11_1_lo hd11_1_hi
  have rd11_2s := div_b (by norm_num : (0 : ℝ) < 11) (by norm_num) hd11_2s_lo hd11_2s_hi
  have rd11_3 := div_b (by norm_num : (0 : ℝ) < 11) (by norm_num) hd11_3_lo hd11_3_hi
  have rd11_4 := div_b (by norm_num : (0 : ℝ) < 11) (by norm_num) hd11_4_lo hd11_4_hi
  have rd11_5 := div_b (by norm_num : (0 : ℝ) < 11) (by norm_num) hd11_5_lo hd11_5_hi
  unfold alCfarD11h
  exact ⟨by linarith only [rd11_2.1, rd11_s2.1, rd11_1.1, rd11_2s.1, rd11_3.1, rd11_4.1, rd11_5.1], by linarith only [rd11_2.2, rd11_s2.2, rd11_1.2, rd11_2s.2, rd11_3.2, rd11_4.2, rd11_5.2]⟩

/-- Exact pair counts (`C(13, 2) = 78` for all four geometries) and strict far-field Coulomb
ordering `C_far(C_{2v}) < C_far(C_{4v}) < C_far(C_{6v}) < C_far(D_{11h}) < 13` matching Section 3
and Table 2 of `dst-013aluminium.tex`. -/
theorem aluminium_polyhedra_far_field_ordering :
    Nat.choose 13 2 = 78 ∧
      (2+2+4+2+2+1+4+4+4+4+2+2+1+4+4+2+2+4+2+2+2+4+4+4+4+1+4+1 : ℕ) = 78 ∧
      (4+4+4+4+2+4+2+4+2+8+8+8+8+4+8+4 : ℕ) = 78 ∧
      (6+6+6+6+3+6+6+3+12+12+12 : ℕ) = 78 ∧
      (1+22+11+11+11+11+11 : ℕ) = 78 ∧
      58.8530 < 13 * alCfarC2v ∧ 13 * alCfarC2v < 58.8535 ∧
      4.52715 < alCfarC2v ∧ alCfarC2v < 4.52720 ∧
      58.8993 < 13 * alCfarC4v ∧ 13 * alCfarC4v < 58.8998 ∧
      4.53071 < alCfarC4v ∧ alCfarC4v < 4.53076 ∧
      59.1946 < 13 * alCfarC6v ∧ 13 * alCfarC6v < 59.1951 ∧
      4.55343 < alCfarC6v ∧ alCfarC6v < 4.55348 ∧
      64.6317 < 13 * alCfarD11h ∧ 13 * alCfarD11h < 64.6324 ∧
      4.97166 < alCfarD11h ∧ alCfarD11h < 4.97173 ∧
      alCfarC2v < alCfarC4v ∧ alCfarC4v < alCfarC6v ∧ alCfarC6v < alCfarD11h ∧ alCfarD11h < 13 := by
  obtain ⟨h2l, h2h⟩ := al_cfar_c2v_bounds
  obtain ⟨h4l, h4h⟩ := al_cfar_c4v_bounds
  obtain ⟨h6l, h6h⟩ := al_cfar_c6v_bounds
  obtain ⟨hdl, hdh⟩ := al_cfar_d11h_bounds
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by linarith only [h2l], by linarith only [h2h], by linarith only [h2l], by linarith only [h2h],
    by linarith only [h4l], by linarith only [h4h], by linarith only [h4l], by linarith only [h4h],
    by linarith only [h6l], by linarith only [h6h], by linarith only [h6l], by linarith only [h6h],
    by linarith only [hdl], by linarith only [hdh], by linarith only [hdl], by linarith only [hdh],
    by linarith only [h2h, h4l], by linarith only [h4h, h6l],
    by linarith only [h6h, hdl], by linarith only [hdh]⟩

noncomputable def alPolyVC2v (x : ℝ) : ℝ :=
  -169 * fSignedV x +
    2 * fSignedV (Real.sqrt (2 - 2 * alC2vZ1) * x) +
    2 * fSignedV (Real.sqrt (2 - 2 * alC2vZ2) * x) +
    4 * fSignedV (Real.sqrt (2 - 2 * alC2vZ3) * x) +
    2 * fSignedV (Real.sqrt (2 - 2 * alC2vZ4) * x) +
    2 * fSignedV (Real.sqrt (2 - 2 * alC2vZ5) * x) +
    1 * fSignedV (2 * alC2vR1 * x) +
    4 * fSignedV (Real.sqrt (2 - 2 * alC2vZ1 * alC2vZ2) * x) +
    4 * fSignedV (Real.sqrt (2 - 2 * (alC2vR1 * alC2vY3 + alC2vZ1 * alC2vZ3)) * x) +
    4 * fSignedV (Real.sqrt (2 - 2 * (-alC2vR1 * alC2vY3 + alC2vZ1 * alC2vZ3)) * x) +
    4 * fSignedV (Real.sqrt (2 - 2 * alC2vZ1 * alC2vZ4) * x) +
    2 * fSignedV (Real.sqrt (2 - 2 * (alC2vR1 * alC2vR5 + alC2vZ1 * alC2vZ5)) * x) +
    2 * fSignedV (Real.sqrt (2 - 2 * (-alC2vR1 * alC2vR5 + alC2vZ1 * alC2vZ5)) * x) +
    1 * fSignedV (2 * alC2vR2 * x) +
    4 * fSignedV (Real.sqrt (2 - 2 * (alC2vR2 * alC2vX3 + alC2vZ2 * alC2vZ3)) * x) +
    4 * fSignedV (Real.sqrt (2 - 2 * (-alC2vR2 * alC2vX3 + alC2vZ2 * alC2vZ3)) * x) +
    2 * fSignedV (Real.sqrt (2 - 2 * (alC2vR2 * alC2vR4 + alC2vZ2 * alC2vZ4)) * x) +
    2 * fSignedV (Real.sqrt (2 - 2 * (-alC2vR2 * alC2vR4 + alC2vZ2 * alC2vZ4)) * x) +
    4 * fSignedV (Real.sqrt (2 - 2 * alC2vZ2 * alC2vZ5) * x) +
    2 * fSignedV (2 * alC2vX3 * x) +
    2 * fSignedV (2 * alC2vY3 * x) +
    2 * fSignedV (2 * Real.sqrt (alC2vX3 ^ 2 + alC2vY3 ^ 2) * x) +
    4 * fSignedV (Real.sqrt (2 - 2 * (alC2vX3 * alC2vR4 + alC2vZ3 * alC2vZ4)) * x) +
    4 * fSignedV (Real.sqrt (2 - 2 * (-alC2vX3 * alC2vR4 + alC2vZ3 * alC2vZ4)) * x) +
    4 * fSignedV (Real.sqrt (2 - 2 * (alC2vY3 * alC2vR5 + alC2vZ3 * alC2vZ5)) * x) +
    4 * fSignedV (Real.sqrt (2 - 2 * (-alC2vY3 * alC2vR5 + alC2vZ3 * alC2vZ5)) * x) +
    1 * fSignedV (2 * alC2vR4 * x) +
    4 * fSignedV (Real.sqrt (2 - 2 * alC2vZ4 * alC2vZ5) * x) +
    1 * fSignedV (2 * alC2vR5 * x)

noncomputable def alPolyVC4v (x : ℝ) : ℝ :=
  -169 * fSignedV x +
    4 * fSignedV (Real.sqrt (2 - 2 * alC4vH1) * x) +
    4 * fSignedV (Real.sqrt (2 - 2 * alC4vH2) * x) +
    4 * fSignedV (Real.sqrt (2 - 2 * alC4vH3) * x) +
    4 * fSignedV (Real.sqrt 2 * alC4vR1 * x) +
    2 * fSignedV (2 * alC4vR1 * x) +
    4 * fSignedV (Real.sqrt 2 * alC4vR2 * x) +
    2 * fSignedV (2 * alC4vR2 * x) +
    4 * fSignedV (Real.sqrt 2 * alC4vR3 * x) +
    2 * fSignedV (2 * alC4vR3 * x) +
    8 * fSignedV (Real.sqrt (2 - 2 * (alC4vR1 * alC4vR2 * Real.sqrt 2 / 2 + alC4vH1 * alC4vH2)) * x) +
    8 * fSignedV (Real.sqrt (2 - 2 * (-alC4vR1 * alC4vR2 * Real.sqrt 2 / 2 + alC4vH1 * alC4vH2)) * x) +
    8 * fSignedV (Real.sqrt (2 - 2 * (alC4vR2 * alC4vR3 * Real.sqrt 2 / 2 + alC4vH2 * alC4vH3)) * x) +
    8 * fSignedV (Real.sqrt (2 - 2 * (-alC4vR2 * alC4vR3 * Real.sqrt 2 / 2 + alC4vH2 * alC4vH3)) * x) +
    4 * fSignedV (Real.sqrt (2 - 2 * (alC4vR1 * alC4vR3 + alC4vH1 * alC4vH3)) * x) +
    8 * fSignedV (Real.sqrt (2 - 2 * alC4vH1 * alC4vH3) * x) +
    4 * fSignedV (Real.sqrt (2 - 2 * (-alC4vR1 * alC4vR3 + alC4vH1 * alC4vH3)) * x)

noncomputable def alPolyVC6v (x : ℝ) : ℝ :=
  -169 * fSignedV x +
    6 * fSignedV (Real.sqrt (2 - 2 * alC6vH1) * x) +
    6 * fSignedV (Real.sqrt (2 - 2 * alC6vH2) * x) +
    6 * fSignedV (alC6vR1 * x) +
    6 * fSignedV (Real.sqrt 3 * alC6vR1 * x) +
    3 * fSignedV (2 * alC6vR1 * x) +
    6 * fSignedV (alC6vR2 * x) +
    6 * fSignedV (Real.sqrt 3 * alC6vR2 * x) +
    3 * fSignedV (2 * alC6vR2 * x) +
    12 * fSignedV (Real.sqrt (2 - 2 * (alC6vR1 * alC6vR2 * Real.sqrt 3 / 2 + alC6vH1 * alC6vH2)) * x) +
    12 * fSignedV (Real.sqrt (2 - 2 * alC6vH1 * alC6vH2) * x) +
    12 * fSignedV (Real.sqrt (2 - 2 * (-alC6vR1 * alC6vR2 * Real.sqrt 3 / 2 + alC6vH1 * alC6vH2)) * x)

noncomputable def alPolyVD11h (x : ℝ) : ℝ :=
  -169 * fSignedV x +
    1 * fSignedV ((2 : ℝ) * x) +
    22 * fSignedV (Real.sqrt 2 * x) +
    11 * fSignedV (2 * Real.sin (π / 11) * x) +
    11 * fSignedV (2 * Real.sin (2 * π / 11) * x) +
    11 * fSignedV (2 * Real.sin (3 * π / 11) * x) +
    11 * fSignedV (2 * Real.sin (4 * π / 11) * x) +
    11 * fSignedV (2 * Real.sin (5 * π / 11) * x)

private lemma al_poly_far_C2v_p0 :
    (4.545294 : ℝ) < 2 * fSignedV (Real.sqrt (2 - 2 * alC2vZ1) * 3) + 2 * fSignedV (Real.sqrt (2 - 2 * alC2vZ2) * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * alC2vZ3) * 3) + 2 * fSignedV (Real.sqrt (2 - 2 * alC2vZ4) * 3) + 2 * fSignedV (Real.sqrt (2 - 2 * alC2vZ5) * 3) + 1 * fSignedV (2 * alC2vR1 * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * alC2vZ1 * alC2vZ2) * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * (alC2vR1 * alC2vY3 + alC2vZ1 * alC2vZ3)) * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * (-alC2vR1 * alC2vY3 + alC2vZ1 * alC2vZ3)) * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * alC2vZ1 * alC2vZ4) * 3) ∧
    2 * fSignedV (Real.sqrt (2 - 2 * alC2vZ1) * 3) + 2 * fSignedV (Real.sqrt (2 - 2 * alC2vZ2) * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * alC2vZ3) * 3) + 2 * fSignedV (Real.sqrt (2 - 2 * alC2vZ4) * 3) + 2 * fSignedV (Real.sqrt (2 - 2 * alC2vZ5) * 3) + 1 * fSignedV (2 * alC2vR1 * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * alC2vZ1 * alC2vZ2) * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * (alC2vR1 * alC2vY3 + alC2vZ1 * alC2vZ3)) * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * (-alC2vR1 * alC2vY3 + alC2vZ1 * alC2vZ3)) * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * alC2vZ1 * alC2vZ4) * 3) < 4.545501 := by
  obtain ⟨hc2v01_lo, hc2v01_hi, hc2v02_lo, hc2v02_hi, hc2v03_lo, hc2v03_hi, hc2v04_lo, hc2v04_hi, hc2v05_lo, hc2v05_hi, hc2v11_lo, hc2v11_hi, hc2v12_lo, hc2v12_hi, hc2v13m_lo, hc2v13m_hi, hc2v13p_lo, hc2v13p_hi, hc2v14_lo, hc2v14_hi, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := al_c2v_chord_bounds
  have vc2v01_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * alC2vZ1) * 3) (u_hi := 2.645140) (blo := 0.822394) (tlo := 0.581522) (v_lo := 0.196397)
    (by linarith only [hc2v01_lo]) (by linarith only [hc2v01_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v01_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * alC2vZ1) * 3) (u_lo := 2.645123) (bhi := 0.822409) (thi := 0.581529) (v_hi := 0.196404)
    (by norm_num) (by linarith only [hc2v01_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v02_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * alC2vZ2) * 3) (u_hi := 2.998192) (blo := 0.777043) (tlo := 0.549454) (v_lo := 0.185392)
    (by linarith only [hc2v02_lo]) (by linarith only [hc2v02_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v02_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * alC2vZ2) * 3) (u_lo := 2.998175) (bhi := 0.777058) (thi := 0.549461) (v_hi := 0.185399)
    (by norm_num) (by linarith only [hc2v02_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v03_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * alC2vZ3) * 3) (u_hi := 4.458517) (blo := 0.646952) (tlo := 0.457466) (v_lo := 0.148657)
    (by linarith only [hc2v03_lo]) (by linarith only [hc2v03_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v03_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * alC2vZ3) * 3) (u_lo := 4.458500) (bhi := 0.646966) (thi := 0.457472) (v_hi := 0.148664)
    (by norm_num) (by linarith only [hc2v03_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v04_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * alC2vZ4) * 3) (u_hi := 5.272897) (blo := 0.597894) (tlo := 0.422777) (v_lo := 0.133328)
    (by linarith only [hc2v04_lo]) (by linarith only [hc2v04_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v04_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * alC2vZ4) * 3) (u_lo := 5.272880) (bhi := 0.597907) (thi := 0.422782) (v_hi := 0.133336)
    (by norm_num) (by linarith only [hc2v04_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v05_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * alC2vZ5) * 3) (u_hi := 5.790826) (blo := 0.571958) (tlo := 0.404437) (v_lo := 0.125030)
    (by linarith only [hc2v05_lo]) (by linarith only [hc2v05_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v05_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * alC2vZ5) * 3) (u_lo := 5.790809) (bhi := 0.571971) (thi := 0.404443) (v_hi := 0.125038)
    (by norm_num) (by linarith only [hc2v05_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v11_lo := alSignedV_gt (u := 2 * alC2vR1 * 3) (u_hi := 4.748434) (blo := 0.628129) (tlo := 0.444156) (v_lo := 0.142844)
    (by linarith only [hc2v11_lo]) (by linarith only [hc2v11_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v11_hi := alSignedV_lt (u := 2 * alC2vR1 * 3) (u_lo := 4.748417) (bhi := 0.628142) (thi := 0.444162) (v_hi := 0.142851)
    (by norm_num) (by linarith only [hc2v11_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v12_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * alC2vZ1 * alC2vZ2) * 3) (u_hi := 3.534370) (blo := 0.720643) (tlo := 0.509573) (v_lo := 0.170312)
    (by linarith only [hc2v12_lo]) (by linarith only [hc2v12_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v12_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * alC2vZ1 * alC2vZ2) * 3) (u_lo := 3.534353) (bhi := 0.720656) (thi := 0.509579) (v_hi := 0.170319)
    (by norm_num) (by linarith only [hc2v12_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v13m_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (alC2vR1 * alC2vY3 + alC2vZ1 * alC2vZ3)) * 3) (u_hi := 2.764213) (blo := 0.806217) (tlo := 0.570083) (v_lo := 0.192593)
    (by linarith only [hc2v13m_lo]) (by linarith only [hc2v13m_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v13m_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (alC2vR1 * alC2vY3 + alC2vZ1 * alC2vZ3)) * 3) (u_lo := 2.764196) (bhi := 0.806230) (thi := 0.570089) (v_hi := 0.192600)
    (by norm_num) (by linarith only [hc2v13m_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v13p_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (-alC2vR1 * alC2vY3 + alC2vZ1 * alC2vZ3)) * 3) (u_hi := 5.536756) (blo := 0.584250) (tlo := 0.413129) (v_lo := 0.128976)
    (by linarith only [hc2v13p_lo]) (by linarith only [hc2v13p_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v13p_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (-alC2vR1 * alC2vY3 + alC2vZ1 * alC2vZ3)) * 3) (u_lo := 5.536739) (bhi := 0.584262) (thi := 0.413134) (v_hi := 0.128983)
    (by norm_num) (by linarith only [hc2v13p_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v14_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * alC2vZ1 * alC2vZ4) * 3) (u_hi := 4.898245) (blo := 0.619027) (tlo := 0.437720) (v_lo := 0.140001)
    (by linarith only [hc2v14_lo]) (by linarith only [hc2v14_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v14_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * alC2vZ1 * alC2vZ4) * 3) (u_lo := 4.898228) (bhi := 0.619041) (thi := 0.437726) (v_hi := 0.140008)
    (by norm_num) (by linarith only [hc2v14_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by linarith only [vc2v01_lo, vc2v02_lo, vc2v03_lo, vc2v04_lo, vc2v05_lo, vc2v11_lo, vc2v12_lo, vc2v13m_lo, vc2v13p_lo, vc2v14_lo], by linarith only [vc2v01_hi, vc2v02_hi, vc2v03_hi, vc2v04_hi, vc2v05_hi, vc2v11_hi, vc2v12_hi, vc2v13m_hi, vc2v13p_hi, vc2v14_hi]⟩

private lemma al_poly_far_C2v_p1 :
    (3.712351 : ℝ) < 2 * fSignedV (Real.sqrt (2 - 2 * (alC2vR1 * alC2vR5 + alC2vZ1 * alC2vZ5)) * 3) + 2 * fSignedV (Real.sqrt (2 - 2 * (-alC2vR1 * alC2vR5 + alC2vZ1 * alC2vZ5)) * 3) + 1 * fSignedV (2 * alC2vR2 * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * (alC2vR2 * alC2vX3 + alC2vZ2 * alC2vZ3)) * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * (-alC2vR2 * alC2vX3 + alC2vZ2 * alC2vZ3)) * 3) + 2 * fSignedV (Real.sqrt (2 - 2 * (alC2vR2 * alC2vR4 + alC2vZ2 * alC2vZ4)) * 3) + 2 * fSignedV (Real.sqrt (2 - 2 * (-alC2vR2 * alC2vR4 + alC2vZ2 * alC2vZ4)) * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * alC2vZ2 * alC2vZ5) * 3) + 2 * fSignedV (2 * alC2vX3 * 3) + 2 * fSignedV (2 * alC2vY3 * 3) ∧
    2 * fSignedV (Real.sqrt (2 - 2 * (alC2vR1 * alC2vR5 + alC2vZ1 * alC2vZ5)) * 3) + 2 * fSignedV (Real.sqrt (2 - 2 * (-alC2vR1 * alC2vR5 + alC2vZ1 * alC2vZ5)) * 3) + 1 * fSignedV (2 * alC2vR2 * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * (alC2vR2 * alC2vX3 + alC2vZ2 * alC2vZ3)) * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * (-alC2vR2 * alC2vX3 + alC2vZ2 * alC2vZ3)) * 3) + 2 * fSignedV (Real.sqrt (2 - 2 * (alC2vR2 * alC2vR4 + alC2vZ2 * alC2vZ4)) * 3) + 2 * fSignedV (Real.sqrt (2 - 2 * (-alC2vR2 * alC2vR4 + alC2vZ2 * alC2vZ4)) * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * alC2vZ2 * alC2vZ5) * 3) + 2 * fSignedV (2 * alC2vX3 * 3) + 2 * fSignedV (2 * alC2vY3 * 3) < 3.712526 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc2v15m_lo, hc2v15m_hi, hc2v15p_lo, hc2v15p_hi, hc2v22_lo, hc2v22_hi, hc2v23m_lo, hc2v23m_hi, hc2v23p_lo, hc2v23p_hi, hc2v24m_lo, hc2v24m_hi, hc2v24p_lo, hc2v24p_hi, hc2v25_lo, hc2v25_hi, hc2v33x_lo, hc2v33x_hi, hc2v33y_lo, hc2v33y_hi, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := al_c2v_chord_bounds
  have vc2v15m_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (alC2vR1 * alC2vR5 + alC2vZ1 * alC2vZ5)) * 3) (u_hi := 4.505365) (blo := 0.643796) (tlo := 0.455234) (v_lo := 0.147689)
    (by linarith only [hc2v15m_lo]) (by linarith only [hc2v15m_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v15m_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (alC2vR1 * alC2vR5 + alC2vZ1 * alC2vZ5)) * 3) (u_lo := 4.505348) (bhi := 0.643808) (thi := 0.455239) (v_hi := 0.147696)
    (by norm_num) (by linarith only [hc2v15m_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v15p_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (-alC2vR1 * alC2vR5 + alC2vZ1 * alC2vZ5)) * 3) (u_hi := 5.890078) (blo := 0.567363) (tlo := 0.401188) (v_lo := 0.123551)
    (by linarith only [hc2v15p_lo]) (by linarith only [hc2v15p_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v15p_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (-alC2vR1 * alC2vR5 + alC2vZ1 * alC2vZ5)) * 3) (u_lo := 5.890061) (bhi := 0.567376) (thi := 0.401194) (v_hi := 0.123558)
    (by norm_num) (by linarith only [hc2v15p_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v22_lo := alSignedV_gt (u := 2 * alC2vR2 * 3) (u_hi := 5.194064) (blo := 0.602161) (tlo := 0.425794) (v_lo := 0.134683)
    (by linarith only [hc2v22_lo]) (by linarith only [hc2v22_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v22_hi := alSignedV_lt (u := 2 * alC2vR2 * 3) (u_lo := 5.194046) (bhi := 0.602173) (thi := 0.425799) (v_hi := 0.134690)
    (by norm_num) (by linarith only [hc2v22_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v23m_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (alC2vR2 * alC2vX3 + alC2vZ2 * alC2vZ3)) * 3) (u_hi := 3.146500) (blo := 0.760123) (tlo := 0.537490) (v_lo := 0.181023)
    (by linarith only [hc2v23m_lo]) (by linarith only [hc2v23m_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v23m_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (alC2vR2 * alC2vX3 + alC2vZ2 * alC2vZ3)) * 3) (u_lo := 3.146483) (bhi := 0.760138) (thi := 0.537497) (v_hi := 0.181030)
    (by norm_num) (by linarith only [hc2v23m_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v23p_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (-alC2vR2 * alC2vX3 + alC2vZ2 * alC2vZ3)) * 3) (u_hi := 5.289637) (blo := 0.596999) (tlo := 0.422144) (v_lo := 0.133044)
    (by linarith only [hc2v23p_lo]) (by linarith only [hc2v23p_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v23p_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (-alC2vR2 * alC2vX3 + alC2vZ2 * alC2vZ3)) * 3) (u_lo := 5.289620) (bhi := 0.597013) (thi := 0.422150) (v_hi := 0.133051)
    (by norm_num) (by linarith only [hc2v23p_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v24m_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (alC2vR2 * alC2vR4 + alC2vZ2 * alC2vZ4)) * 3) (u_hi := 3.136762) (blo := 0.761201) (tlo := 0.538252) (v_lo := 0.181305)
    (by linarith only [hc2v24m_lo]) (by linarith only [hc2v24m_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v24m_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (alC2vR2 * alC2vR4 + alC2vZ2 * alC2vZ4)) * 3) (u_lo := 3.136745) (bhi := 0.761214) (thi := 0.538258) (v_hi := 0.181312)
    (by norm_num) (by linarith only [hc2v24m_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v24p_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (-alC2vR2 * alC2vR4 + alC2vZ2 * alC2vZ4)) * 3) (u_hi := 5.998009) (blo := 0.562491) (tlo := 0.397743) (v_lo := 0.121979)
    (by linarith only [hc2v24p_lo]) (by linarith only [hc2v24p_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v24p_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (-alC2vR2 * alC2vR4 + alC2vZ2 * alC2vZ4)) * 3) (u_lo := 5.997992) (bhi := 0.562503) (thi := 0.397748) (v_hi := 0.121986)
    (by norm_num) (by linarith only [hc2v24p_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v25_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * alC2vZ2 * alC2vZ5) * 3) (u_hi := 5.077036) (blo := 0.608667) (tlo := 0.430394) (v_lo := 0.136741)
    (by linarith only [hc2v25_lo]) (by linarith only [hc2v25_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v25_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * alC2vZ2 * alC2vZ5) * 3) (u_lo := 5.077019) (bhi := 0.608679) (thi := 0.430399) (v_hi := 0.136748)
    (by norm_num) (by linarith only [hc2v25_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v33x_lo := alSignedV_gt (u := 2 * alC2vX3 * 3) (u_hi := 3.480865) (blo := 0.725724) (tlo := 0.513166) (v_lo := 0.171729)
    (by linarith only [hc2v33x_lo]) (by linarith only [hc2v33x_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v33x_hi := alSignedV_lt (u := 2 * alC2vX3 * 3) (u_lo := 3.480848) (bhi := 0.725737) (thi := 0.513172) (v_hi := 0.171736)
    (by norm_num) (by linarith only [hc2v33x_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v33y_lo := alSignedV_gt (u := 2 * alC2vY3 * 3) (u_hi := 4.846825) (blo := 0.622106) (tlo := 0.439897) (v_lo := 0.140965)
    (by linarith only [hc2v33y_lo]) (by linarith only [hc2v33y_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v33y_hi := alSignedV_lt (u := 2 * alC2vY3 * 3) (u_lo := 4.846807) (bhi := 0.622119) (thi := 0.439903) (v_hi := 0.140972)
    (by norm_num) (by linarith only [hc2v33y_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by linarith only [vc2v15m_lo, vc2v15p_lo, vc2v22_lo, vc2v23m_lo, vc2v23p_lo, vc2v24m_lo, vc2v24p_lo, vc2v25_lo, vc2v33x_lo, vc2v33y_lo], by linarith only [vc2v15m_hi, vc2v15p_hi, vc2v22_hi, vc2v23m_hi, vc2v23p_hi, vc2v24m_hi, vc2v24p_hi, vc2v25_hi, vc2v33x_hi, vc2v33y_hi]⟩

private lemma al_poly_far_C2v_p2 :
    (3.905176 : ℝ) < 2 * fSignedV (2 * Real.sqrt (alC2vX3 ^ 2 + alC2vY3 ^ 2) * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * (alC2vX3 * alC2vR4 + alC2vZ3 * alC2vZ4)) * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * (-alC2vX3 * alC2vR4 + alC2vZ3 * alC2vZ4)) * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * (alC2vY3 * alC2vR5 + alC2vZ3 * alC2vZ5)) * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * (-alC2vY3 * alC2vR5 + alC2vZ3 * alC2vZ5)) * 3) + 1 * fSignedV (2 * alC2vR4 * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * alC2vZ4 * alC2vZ5) * 3) + 1 * fSignedV (2 * alC2vR5 * 3) ∧
    2 * fSignedV (2 * Real.sqrt (alC2vX3 ^ 2 + alC2vY3 ^ 2) * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * (alC2vX3 * alC2vR4 + alC2vZ3 * alC2vZ4)) * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * (-alC2vX3 * alC2vR4 + alC2vZ3 * alC2vZ4)) * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * (alC2vY3 * alC2vR5 + alC2vZ3 * alC2vZ5)) * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * (-alC2vY3 * alC2vR5 + alC2vZ3 * alC2vZ5)) * 3) + 1 * fSignedV (2 * alC2vR4 * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * alC2vZ4 * alC2vZ5) * 3) + 1 * fSignedV (2 * alC2vR5 * 3) < 3.905345 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc2v33d_lo, hc2v33d_hi, hc2v34m_lo, hc2v34m_hi, hc2v34p_lo, hc2v34p_hi, hc2v35m_lo, hc2v35m_hi, hc2v35p_lo, hc2v35p_hi, hc2v44_lo, hc2v44_hi, hc2v45_lo, hc2v45_hi, hc2v55_lo, hc2v55_hi⟩ := al_c2v_chord_bounds
  have vc2v33d_lo := alSignedV_gt (u := 2 * Real.sqrt (alC2vX3 ^ 2 + alC2vY3 ^ 2) * 3) (u_hi := 5.967253) (blo := 0.563867) (tlo := 0.398716) (v_lo := 0.122423)
    (by linarith only [hc2v33d_lo]) (by linarith only [hc2v33d_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v33d_hi := alSignedV_lt (u := 2 * Real.sqrt (alC2vX3 ^ 2 + alC2vY3 ^ 2) * 3) (u_lo := 5.967236) (bhi := 0.563879) (thi := 0.398721) (v_hi := 0.122430)
    (by norm_num) (by linarith only [hc2v33d_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v34m_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (alC2vX3 * alC2vR4 + alC2vZ3 * alC2vZ4)) * 3) (u_hi := 2.866903) (blo := 0.793011) (tlo := 0.560745) (v_lo := 0.189387)
    (by linarith only [hc2v34m_lo]) (by linarith only [hc2v34m_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v34m_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (alC2vX3 * alC2vR4 + alC2vZ3 * alC2vZ4)) * 3) (u_lo := 2.866885) (bhi := 0.793026) (thi := 0.560752) (v_hi := 0.189394)
    (by norm_num) (by linarith only [hc2v34m_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v34p_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (-alC2vX3 * alC2vR4 + alC2vZ3 * alC2vZ4)) * 3) (u_hi := 5.072971) (blo := 0.608896) (tlo := 0.430556) (v_lo := 0.136814)
    (by linarith only [hc2v34p_lo]) (by linarith only [hc2v34p_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v34p_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (-alC2vX3 * alC2vR4 + alC2vZ3 * alC2vZ4)) * 3) (u_lo := 5.072954) (bhi := 0.608909) (thi := 0.430562) (v_hi := 0.136821)
    (by norm_num) (by linarith only [hc2v34p_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v35m_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (alC2vY3 * alC2vR5 + alC2vZ3 * alC2vZ5)) * 3) (u_hi := 3.005437) (blo := 0.776190) (tlo := 0.548851) (v_lo := 0.185175)
    (by linarith only [hc2v35m_lo]) (by linarith only [hc2v35m_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v35m_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (alC2vY3 * alC2vR5 + alC2vZ3 * alC2vZ5)) * 3) (u_lo := 3.005419) (bhi := 0.776205) (thi := 0.548858) (v_hi := 0.185182)
    (by norm_num) (by linarith only [hc2v35m_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v35p_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (-alC2vY3 * alC2vR5 + alC2vZ3 * alC2vZ5)) * 3) (u_hi := 4.870895) (blo := 0.620659) (tlo := 0.438874) (v_lo := 0.140512)
    (by linarith only [hc2v35p_lo]) (by linarith only [hc2v35p_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v35p_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (-alC2vY3 * alC2vR5 + alC2vZ3 * alC2vZ5)) * 3) (u_lo := 4.870877) (bhi := 0.620673) (thi := 0.438880) (v_hi := 0.140519)
    (by norm_num) (by linarith only [hc2v35p_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v44_lo := alSignedV_gt (u := 2 * alC2vR4 * 3) (u_hi := 5.032063) (blo := 0.611223) (tlo := 0.432202) (v_lo := 0.137548)
    (by linarith only [hc2v44_lo]) (by linarith only [hc2v44_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v44_hi := alSignedV_lt (u := 2 * alC2vR4 * 3) (u_lo := 5.032046) (bhi := 0.611237) (thi := 0.432208) (v_hi := 0.137555)
    (by norm_num) (by linarith only [hc2v44_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v45_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * alC2vZ4 * alC2vZ5) * 3) (u_hi := 3.088687) (blo := 0.766586) (tlo := 0.542060) (v_lo := 0.182708)
    (by linarith only [hc2v45_lo]) (by linarith only [hc2v45_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v45_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * alC2vZ4 * alC2vZ5) * 3) (u_lo := 3.088670) (bhi := 0.766600) (thi := 0.542066) (v_hi := 0.182715)
    (by norm_num) (by linarith only [hc2v45_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v55_lo := alSignedV_gt (u := 2 * alC2vR5 * 3) (u_hi := 3.031468) (blo := 0.773148) (tlo := 0.546700) (v_lo := 0.184399)
    (by linarith only [hc2v55_lo]) (by linarith only [hc2v55_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v55_hi := alSignedV_lt (u := 2 * alC2vR5 * 3) (u_lo := 3.031451) (bhi := 0.773162) (thi := 0.546706) (v_hi := 0.184405)
    (by norm_num) (by linarith only [hc2v55_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by linarith only [vc2v33d_lo, vc2v34m_lo, vc2v34p_lo, vc2v35m_lo, vc2v35p_lo, vc2v44_lo, vc2v45_lo, vc2v55_lo], by linarith only [vc2v33d_hi, vc2v34m_hi, vc2v34p_hi, vc2v35m_hi, vc2v35p_hi, vc2v44_hi, vc2v45_hi, vc2v55_hi]⟩

private lemma al_poly_far_C2v :
    (12.162821 : ℝ) < alPolyVC2v 3 + 169 * fSignedV 3 ∧
    alPolyVC2v 3 + 169 * fSignedV 3 < 12.163372 := by
  obtain ⟨hp0_lo, hp0_hi⟩ := al_poly_far_C2v_p0
  obtain ⟨hp1_lo, hp1_hi⟩ := al_poly_far_C2v_p1
  obtain ⟨hp2_lo, hp2_hi⟩ := al_poly_far_C2v_p2
  unfold alPolyVC2v
  exact ⟨by linarith only [hp0_lo, hp1_lo, hp2_lo], by linarith only [hp0_hi, hp1_hi, hp2_hi]⟩

private lemma al_poly_far_C4v_p0 :
    (6.277795 : ℝ) < 4 * fSignedV (Real.sqrt (2 - 2 * alC4vH1) * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * alC4vH2) * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * alC4vH3) * 3) + 4 * fSignedV (Real.sqrt 2 * alC4vR1 * 3) + 2 * fSignedV (2 * alC4vR1 * 3) + 4 * fSignedV (Real.sqrt 2 * alC4vR2 * 3) + 2 * fSignedV (2 * alC4vR2 * 3) + 4 * fSignedV (Real.sqrt 2 * alC4vR3 * 3) + 2 * fSignedV (2 * alC4vR3 * 3) + 8 * fSignedV (Real.sqrt (2 - 2 * (alC4vR1 * alC4vR2 * Real.sqrt 2 / 2 + alC4vH1 * alC4vH2)) * 3) ∧
    4 * fSignedV (Real.sqrt (2 - 2 * alC4vH1) * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * alC4vH2) * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * alC4vH3) * 3) + 4 * fSignedV (Real.sqrt 2 * alC4vR1 * 3) + 2 * fSignedV (2 * alC4vR1 * 3) + 4 * fSignedV (Real.sqrt 2 * alC4vR2 * 3) + 2 * fSignedV (2 * alC4vR2 * 3) + 4 * fSignedV (Real.sqrt 2 * alC4vR3 * 3) + 2 * fSignedV (2 * alC4vR3 * 3) + 8 * fSignedV (Real.sqrt (2 - 2 * (alC4vR1 * alC4vR2 * Real.sqrt 2 / 2 + alC4vH1 * alC4vH2)) * 3) < 6.278060 := by
  obtain ⟨hc4v01_lo, hc4v01_hi, hc4v02_lo, hc4v02_hi, hc4v03_lo, hc4v03_hi, hc4v11s_lo, hc4v11s_hi, hc4v11d_lo, hc4v11d_hi, hc4v22s_lo, hc4v22s_hi, hc4v22d_lo, hc4v22d_hi, hc4v33s_lo, hc4v33s_hi, hc4v33d_lo, hc4v33d_hi, hc4v12m_lo, hc4v12m_hi, _, _, _, _, _, _, _, _, _, _, _, _⟩ := al_c4v_chord_bounds
  have vc4v01_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * alC4vH1) * 3) (u_hi := 2.868286) (blo := 0.792838) (tlo := 0.560623) (v_lo := 0.189345)
    (by linarith only [hc4v01_lo]) (by linarith only [hc4v01_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v01_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * alC4vH1) * 3) (u_lo := 2.868269) (bhi := 0.792852) (thi := 0.560629) (v_hi := 0.189351)
    (by norm_num) (by linarith only [hc4v01_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v02_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * alC4vH2) * 3) (u_hi := 4.372114) (blo := 0.652899) (tlo := 0.461671) (v_lo := 0.150473)
    (by linarith only [hc4v02_lo]) (by linarith only [hc4v02_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v02_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * alC4vH2) * 3) (u_lo := 4.372096) (bhi := 0.652912) (thi := 0.461677) (v_hi := 0.150480)
    (by norm_num) (by linarith only [hc4v02_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v03_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * alC4vH3) * 3) (u_hi := 5.581306) (blo := 0.582037) (tlo := 0.411564) (v_lo := 0.128267)
    (by linarith only [hc4v03_lo]) (by linarith only [hc4v03_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v03_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * alC4vH3) * 3) (u_lo := 5.581289) (bhi := 0.582050) (thi := 0.411570) (v_hi := 0.128274)
    (by norm_num) (by linarith only [hc4v03_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v11s_lo := alSignedV_gt (u := Real.sqrt 2 * alC4vR1 * 3) (u_hi := 3.562849) (blo := 0.717982) (tlo := 0.507692) (v_lo := 0.169566)
    (by linarith only [hc4v11s_lo]) (by linarith only [hc4v11s_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v11s_hi := alSignedV_lt (u := Real.sqrt 2 * alC4vR1 * 3) (u_lo := 3.562832) (bhi := 0.717996) (thi := 0.507698) (v_hi := 0.169573)
    (by norm_num) (by linarith only [hc4v11s_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v11d_lo := alSignedV_gt (u := 2 * alC4vR1 * 3) (u_hi := 5.038624) (blo := 0.610849) (tlo := 0.431937) (v_lo := 0.137430)
    (by linarith only [hc4v11d_lo]) (by linarith only [hc4v11d_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v11d_hi := alSignedV_lt (u := 2 * alC4vR1 * 3) (u_lo := 5.038607) (bhi := 0.610861) (thi := 0.431942) (v_hi := 0.137437)
    (by norm_num) (by linarith only [hc4v11d_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v22s_lo := alSignedV_gt (u := Real.sqrt 2 * alC4vR2 * 3) (u_hi := 4.234498) (blo := 0.662719) (tlo := 0.468615) (v_lo := 0.153448)
    (by linarith only [hc4v22s_lo]) (by linarith only [hc4v22s_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v22s_hi := alSignedV_lt (u := Real.sqrt 2 * alC4vR2 * 3) (u_lo := 4.234481) (bhi := 0.662733) (thi := 0.468621) (v_hi := 0.153455)
    (by norm_num) (by linarith only [hc4v22s_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v22d_lo := alSignedV_gt (u := 2 * alC4vR2 * 3) (u_hi := 5.988481) (blo := 0.562917) (tlo := 0.398044) (v_lo := 0.122116)
    (by linarith only [hc4v22d_lo]) (by linarith only [hc4v22d_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v22d_hi := alSignedV_lt (u := 2 * alC4vR2 * 3) (u_lo := 5.988464) (bhi := 0.562929) (thi := 0.398049) (v_hi := 0.122123)
    (by norm_num) (by linarith only [hc4v22d_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v33s_lo := alSignedV_gt (u := Real.sqrt 2 * alC4vR3 * 3) (u_hi := 2.896888) (blo := 0.789277) (tlo := 0.558105) (v_lo := 0.188464)
    (by linarith only [hc4v33s_lo]) (by linarith only [hc4v33s_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v33s_hi := alSignedV_lt (u := Real.sqrt 2 * alC4vR3 * 3) (u_lo := 2.896871) (bhi := 0.789291) (thi := 0.558111) (v_hi := 0.188471)
    (by norm_num) (by linarith only [hc4v33s_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v33d_lo := alSignedV_gt (u := 2 * alC4vR3 * 3) (u_hi := 4.096816) (blo := 0.673003) (tlo := 0.475887) (v_lo := 0.156530)
    (by linarith only [hc4v33d_lo]) (by linarith only [hc4v33d_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v33d_hi := alSignedV_lt (u := 2 * alC4vR3 * 3) (u_lo := 4.096799) (bhi := 0.673017) (thi := 0.475893) (v_hi := 0.156538)
    (by norm_num) (by linarith only [hc4v33d_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v12m_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (alC4vR1 * alC4vR2 * Real.sqrt 2 / 2 + alC4vH1 * alC4vH2)) * 3) (u_hi := 2.817379) (blo := 0.799297) (tlo := 0.565190) (v_lo := 0.190924)
    (by linarith only [hc4v12m_lo]) (by linarith only [hc4v12m_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v12m_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (alC4vR1 * alC4vR2 * Real.sqrt 2 / 2 + alC4vH1 * alC4vH2)) * 3) (u_lo := 2.817362) (bhi := 0.799312) (thi := 0.565197) (v_hi := 0.190931)
    (by norm_num) (by linarith only [hc4v12m_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by linarith only [vc4v01_lo, vc4v02_lo, vc4v03_lo, vc4v11s_lo, vc4v11d_lo, vc4v22s_lo, vc4v22d_lo, vc4v33s_lo, vc4v33d_lo, vc4v12m_lo], by linarith only [vc4v01_hi, vc4v02_hi, vc4v03_hi, vc4v11s_hi, vc4v11d_hi, vc4v22s_hi, vc4v22d_hi, vc4v33s_hi, vc4v33d_hi, vc4v12m_hi]⟩

private lemma al_poly_far_C4v_p1 :
    (5.886432 : ℝ) < 8 * fSignedV (Real.sqrt (2 - 2 * (-alC4vR1 * alC4vR2 * Real.sqrt 2 / 2 + alC4vH1 * alC4vH2)) * 3) + 8 * fSignedV (Real.sqrt (2 - 2 * (alC4vR2 * alC4vR3 * Real.sqrt 2 / 2 + alC4vH2 * alC4vH3)) * 3) + 8 * fSignedV (Real.sqrt (2 - 2 * (-alC4vR2 * alC4vR3 * Real.sqrt 2 / 2 + alC4vH2 * alC4vH3)) * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * (alC4vR1 * alC4vR3 + alC4vH1 * alC4vH3)) * 3) + 8 * fSignedV (Real.sqrt (2 - 2 * alC4vH1 * alC4vH3) * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * (-alC4vR1 * alC4vR3 + alC4vH1 * alC4vH3)) * 3) ∧
    8 * fSignedV (Real.sqrt (2 - 2 * (-alC4vR1 * alC4vR2 * Real.sqrt 2 / 2 + alC4vH1 * alC4vH2)) * 3) + 8 * fSignedV (Real.sqrt (2 - 2 * (alC4vR2 * alC4vR3 * Real.sqrt 2 / 2 + alC4vH2 * alC4vH3)) * 3) + 8 * fSignedV (Real.sqrt (2 - 2 * (-alC4vR2 * alC4vR3 * Real.sqrt 2 / 2 + alC4vH2 * alC4vH3)) * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * (alC4vR1 * alC4vR3 + alC4vH1 * alC4vH3)) * 3) + 8 * fSignedV (Real.sqrt (2 - 2 * alC4vH1 * alC4vH3) * 3) + 4 * fSignedV (Real.sqrt (2 - 2 * (-alC4vR1 * alC4vR3 + alC4vH1 * alC4vH3)) * 3) < 5.886717 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc4v12p_lo, hc4v12p_hi, hc4v23m_lo, hc4v23m_hi, hc4v23p_lo, hc4v23p_hi, hc4v13a_lo, hc4v13a_hi, hc4v13b_lo, hc4v13b_hi, hc4v13c_lo, hc4v13c_hi⟩ := al_c4v_chord_bounds
  have vc4v12p_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (-alC4vR1 * alC4vR2 * Real.sqrt 2 / 2 + alC4vH1 * alC4vH2)) * 3) (u_hi := 5.410510) (blo := 0.590659) (tlo := 0.417661) (v_lo := 0.131024)
    (by linarith only [hc4v12p_lo]) (by linarith only [hc4v12p_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v12p_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (-alC4vR1 * alC4vR2 * Real.sqrt 2 / 2 + alC4vH1 * alC4vH2)) * 3) (u_lo := 5.410493) (bhi := 0.590673) (thi := 0.417667) (v_hi := 0.131032)
    (by norm_num) (by linarith only [hc4v12p_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v23m_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (alC4vR2 * alC4vR3 * Real.sqrt 2 / 2 + alC4vH2 * alC4vH3)) * 3) (u_hi := 2.917405) (blo := 0.786753) (tlo := 0.556320) (v_lo := 0.187837)
    (by linarith only [hc4v23m_lo]) (by linarith only [hc4v23m_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v23m_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (alC4vR2 * alC4vR3 * Real.sqrt 2 / 2 + alC4vH2 * alC4vH3)) * 3) (u_lo := 2.917388) (bhi := 0.786766) (thi := 0.556326) (v_hi := 0.187843)
    (by norm_num) (by linarith only [hc4v23m_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v23p_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (-alC4vR2 * alC4vR3 * Real.sqrt 2 / 2 + alC4vH2 * alC4vH3)) * 3) (u_hi := 5.085193) (blo := 0.608205) (tlo := 0.430068) (v_lo := 0.136595)
    (by linarith only [hc4v23p_lo]) (by linarith only [hc4v23p_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v23p_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (-alC4vR2 * alC4vR3 * Real.sqrt 2 / 2 + alC4vH2 * alC4vH3)) * 3) (u_lo := 5.085176) (bhi := 0.608219) (thi := 0.430074) (v_hi := 0.136603)
    (by norm_num) (by linarith only [hc4v23p_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v13a_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (alC4vR1 * alC4vR3 + alC4vH1 * alC4vH3)) * 3) (u_hi := 3.849563) (blo := 0.692746) (tlo := 0.489847) (v_lo := 0.162346)
    (by linarith only [hc4v13a_lo]) (by linarith only [hc4v13a_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v13a_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (alC4vR1 * alC4vR3 + alC4vH1 * alC4vH3)) * 3) (u_lo := 3.849545) (bhi := 0.692759) (thi := 0.489853) (v_hi := 0.162353)
    (by norm_num) (by linarith only [hc4v13a_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v13b_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * alC4vH1 * alC4vH3) * 3) (u_hi := 5.014006) (blo := 0.612259) (tlo := 0.432934) (v_lo := 0.137874)
    (by linarith only [hc4v13b_lo]) (by linarith only [hc4v13b_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v13b_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * alC4vH1 * alC4vH3) * 3) (u_lo := 5.013989) (bhi := 0.612272) (thi := 0.432940) (v_hi := 0.137881)
    (by norm_num) (by linarith only [hc4v13b_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v13c_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (-alC4vR1 * alC4vR3 + alC4vH1 * alC4vH3)) * 3) (u_hi := 5.954947) (blo := 0.564420) (tlo := 0.399107) (v_lo := 0.122602)
    (by linarith only [hc4v13c_lo]) (by linarith only [hc4v13c_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v13c_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (-alC4vR1 * alC4vR3 + alC4vH1 * alC4vH3)) * 3) (u_lo := 5.954930) (bhi := 0.564432) (thi := 0.399112) (v_hi := 0.122608)
    (by norm_num) (by linarith only [hc4v13c_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by linarith only [vc4v12p_lo, vc4v23m_lo, vc4v23p_lo, vc4v13a_lo, vc4v13b_lo, vc4v13c_lo], by linarith only [vc4v12p_hi, vc4v23m_hi, vc4v23p_hi, vc4v13a_hi, vc4v13b_hi, vc4v13c_hi]⟩

private lemma al_poly_far_C4v :
    (12.164227 : ℝ) < alPolyVC4v 3 + 169 * fSignedV 3 ∧
    alPolyVC4v 3 + 169 * fSignedV 3 < 12.164777 := by
  obtain ⟨hp0_lo, hp0_hi⟩ := al_poly_far_C4v_p0
  obtain ⟨hp1_lo, hp1_hi⟩ := al_poly_far_C4v_p1
  unfold alPolyVC4v
  exact ⟨by linarith only [hp0_lo, hp1_lo], by linarith only [hp0_hi, hp1_hi]⟩

private lemma al_poly_far_C6v_p0 :
    (10.681185 : ℝ) < 6 * fSignedV (Real.sqrt (2 - 2 * alC6vH1) * 3) + 6 * fSignedV (Real.sqrt (2 - 2 * alC6vH2) * 3) + 6 * fSignedV (alC6vR1 * 3) + 6 * fSignedV (Real.sqrt 3 * alC6vR1 * 3) + 3 * fSignedV (2 * alC6vR1 * 3) + 6 * fSignedV (alC6vR2 * 3) + 6 * fSignedV (Real.sqrt 3 * alC6vR2 * 3) + 3 * fSignedV (2 * alC6vR2 * 3) + 12 * fSignedV (Real.sqrt (2 - 2 * (alC6vR1 * alC6vR2 * Real.sqrt 3 / 2 + alC6vH1 * alC6vH2)) * 3) + 12 * fSignedV (Real.sqrt (2 - 2 * alC6vH1 * alC6vH2) * 3) ∧
    6 * fSignedV (Real.sqrt (2 - 2 * alC6vH1) * 3) + 6 * fSignedV (Real.sqrt (2 - 2 * alC6vH2) * 3) + 6 * fSignedV (alC6vR1 * 3) + 6 * fSignedV (Real.sqrt 3 * alC6vR1 * 3) + 3 * fSignedV (2 * alC6vR1 * 3) + 6 * fSignedV (alC6vR2 * 3) + 6 * fSignedV (Real.sqrt 3 * alC6vR2 * 3) + 3 * fSignedV (2 * alC6vR2 * 3) + 12 * fSignedV (Real.sqrt (2 - 2 * (alC6vR1 * alC6vR2 * Real.sqrt 3 / 2 + alC6vH1 * alC6vH2)) * 3) + 12 * fSignedV (Real.sqrt (2 - 2 * alC6vH1 * alC6vH2) * 3) < 10.681653 := by
  obtain ⟨hc6v01_lo, hc6v01_hi, hc6v02_lo, hc6v02_hi, hc6v11a_lo, hc6v11a_hi, hc6v11b_lo, hc6v11b_hi, hc6v11c_lo, hc6v11c_hi, hc6v22a_lo, hc6v22a_hi, hc6v22b_lo, hc6v22b_hi, hc6v22c_lo, hc6v22c_hi, hc6v12a_lo, hc6v12a_hi, hc6v12b_lo, hc6v12b_hi, _, _⟩ := al_c6v_chord_bounds
  have vc6v01_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * alC6vH1) * 3) (u_hi := 3.257479) (blo := 0.748166) (tlo := 0.529035) (v_lo := 0.177853)
    (by linarith only [hc6v01_lo]) (by linarith only [hc6v01_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v01_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * alC6vH1) * 3) (u_lo := 3.257461) (bhi := 0.748179) (thi := 0.529041) (v_hi := 0.177860)
    (by norm_num) (by linarith only [hc6v01_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v02_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * alC6vH2) * 3) (u_hi := 5.314372) (blo := 0.595685) (tlo := 0.421215) (v_lo := 0.132626)
    (by linarith only [hc6v02_lo]) (by linarith only [hc6v02_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v02_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * alC6vH2) * 3) (u_lo := 5.314355) (bhi := 0.595699) (thi := 0.421221) (v_hi := 0.132633)
    (by norm_num) (by linarith only [hc6v02_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v11a_lo := alSignedV_gt (u := alC6vR1 * 3) (u_hi := 2.735599) (blo := 0.810017) (tlo := 0.572770) (v_lo := 0.193499)
    (by linarith only [hc6v11a_lo]) (by linarith only [hc6v11a_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v11a_hi := alSignedV_lt (u := alC6vR1 * 3) (u_lo := 2.735582) (bhi := 0.810030) (thi := 0.572776) (v_hi := 0.193505)
    (by norm_num) (by linarith only [hc6v11a_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v11b_lo := alSignedV_gt (u := Real.sqrt 3 * alC6vR1 * 3) (u_hi := 4.738189) (blo := 0.628767) (tlo := 0.444607) (v_lo := 0.143043)
    (by linarith only [hc6v11b_lo]) (by linarith only [hc6v11b_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v11b_hi := alSignedV_lt (u := Real.sqrt 3 * alC6vR1 * 3) (u_lo := 4.738172) (bhi := 0.628780) (thi := 0.444613) (v_hi := 0.143050)
    (by norm_num) (by linarith only [hc6v11b_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v11c_lo := alSignedV_gt (u := 2 * alC6vR1 * 3) (u_hi := 5.471188) (blo := 0.587552) (tlo := 0.415464) (v_lo := 0.130032)
    (by linarith only [hc6v11c_lo]) (by linarith only [hc6v11c_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v11c_hi := alSignedV_lt (u := 2 * alC6vR1 * 3) (u_lo := 5.471170) (bhi := 0.587566) (thi := 0.415470) (v_hi := 0.130039)
    (by norm_num) (by linarith only [hc6v11c_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v22a_lo := alSignedV_gt (u := alC6vR2 * 3) (u_hi := 2.466967) (blo := 0.848548) (tlo := 0.600016) (v_lo := 0.202252)
    (by linarith only [hc6v22a_lo]) (by linarith only [hc6v22a_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v22a_hi := alSignedV_lt (u := alC6vR2 * 3) (u_lo := 2.466950) (bhi := 0.848563) (thi := 0.600023) (v_hi := 0.202259)
    (by norm_num) (by linarith only [hc6v22a_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v22b_lo := alSignedV_gt (u := Real.sqrt 3 * alC6vR2 * 3) (u_hi := 4.272907) (blo := 0.659933) (tlo := 0.466645) (v_lo := 0.152607)
    (by linarith only [hc6v22b_lo]) (by linarith only [hc6v22b_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v22b_hi := alSignedV_lt (u := Real.sqrt 3 * alC6vR2 * 3) (u_lo := 4.272890) (bhi := 0.659947) (thi := 0.466651) (v_hi := 0.152614)
    (by norm_num) (by linarith only [hc6v22b_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v22c_lo := alSignedV_gt (u := 2 * alC6vR2 * 3) (u_hi := 4.933927) (blo := 0.616917) (tlo := 0.436228) (v_lo := 0.139339)
    (by linarith only [hc6v22c_lo]) (by linarith only [hc6v22c_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v22c_hi := alSignedV_lt (u := 2 * alC6vR2 * 3) (u_lo := 4.933910) (bhi := 0.616931) (thi := 0.436234) (v_hi := 0.139346)
    (by norm_num) (by linarith only [hc6v22c_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v12a_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (alC6vR1 * alC6vR2 * Real.sqrt 3 / 2 + alC6vH1 * alC6vH2)) * 3) (u_hi := 3.242780) (blo := 0.749717) (tlo := 0.530132) (v_lo := 0.178268)
    (by linarith only [hc6v12a_lo]) (by linarith only [hc6v12a_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v12a_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (alC6vR1 * alC6vR2 * Real.sqrt 3 / 2 + alC6vH1 * alC6vH2)) * 3) (u_lo := 3.242762) (bhi := 0.749731) (thi := 0.530138) (v_hi := 0.178275)
    (by norm_num) (by linarith only [hc6v12a_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v12b_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * alC6vH1 * alC6vH2) * 3) (u_hi := 4.712170) (blo := 0.630393) (tlo := 0.445757) (v_lo := 0.143548)
    (by linarith only [hc6v12b_lo]) (by linarith only [hc6v12b_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v12b_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * alC6vH1 * alC6vH2) * 3) (u_lo := 4.712153) (bhi := 0.630407) (thi := 0.445763) (v_hi := 0.143556)
    (by norm_num) (by linarith only [hc6v12b_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by linarith only [vc6v01_lo, vc6v02_lo, vc6v11a_lo, vc6v11b_lo, vc6v11c_lo, vc6v22a_lo, vc6v22b_lo, vc6v22c_lo, vc6v12a_lo, vc6v12b_lo], by linarith only [vc6v01_hi, vc6v02_hi, vc6v11a_hi, vc6v11b_hi, vc6v11c_hi, vc6v22a_hi, vc6v22b_hi, vc6v22c_hi, vc6v12a_hi, vc6v12b_hi]⟩

private lemma al_poly_far_C6v_p1 :
    (1.494780 : ℝ) < 12 * fSignedV (Real.sqrt (2 - 2 * (-alC6vR1 * alC6vR2 * Real.sqrt 3 / 2 + alC6vH1 * alC6vH2)) * 3) ∧
    12 * fSignedV (Real.sqrt (2 - 2 * (-alC6vR1 * alC6vR2 * Real.sqrt 3 / 2 + alC6vH1 * alC6vH2)) * 3) < 1.494864 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc6v12c_lo, hc6v12c_hi⟩ := al_c6v_chord_bounds
  have vc6v12c_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (-alC6vR1 * alC6vR2 * Real.sqrt 3 / 2 + alC6vH1 * alC6vH2)) * 3) (u_hi := 5.821810) (blo := 0.570512) (tlo := 0.403415) (v_lo := 0.124565)
    (by linarith only [hc6v12c_lo]) (by linarith only [hc6v12c_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v12c_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (-alC6vR1 * alC6vR2 * Real.sqrt 3 / 2 + alC6vH1 * alC6vH2)) * 3) (u_lo := 5.821793) (bhi := 0.570525) (thi := 0.403420) (v_hi := 0.124572)
    (by norm_num) (by linarith only [hc6v12c_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by linarith only [vc6v12c_lo], by linarith only [vc6v12c_hi]⟩

private lemma al_poly_far_C6v :
    (12.175965 : ℝ) < alPolyVC6v 3 + 169 * fSignedV 3 ∧
    alPolyVC6v 3 + 169 * fSignedV 3 < 12.176517 := by
  obtain ⟨hp0_lo, hp0_hi⟩ := al_poly_far_C6v_p0
  obtain ⟨hp1_lo, hp1_hi⟩ := al_poly_far_C6v_p1
  unfold alPolyVC6v
  exact ⟨by linarith only [hp0_lo, hp1_lo], by linarith only [hp0_hi, hp1_hi]⟩

private lemma al_poly_far_D11h :
    (12.374685 : ℝ) < alPolyVD11h 3 + 169 * fSignedV 3 ∧
    alPolyVD11h 3 + 169 * fSignedV 3 < 12.375209 := by
  obtain ⟨hd11_2_lo, hd11_2_hi, hd11_s2_lo, hd11_s2_hi, hd11_1_lo, hd11_1_hi, hd11_2s_lo, hd11_2s_hi, hd11_3_lo, hd11_3_hi, hd11_4_lo, hd11_4_hi, hd11_5_lo, hd11_5_hi⟩ := al_d11h_chord_bounds
  have vd11_2_lo := alSignedV_gt (u := (2 : ℝ) * 3) (u_hi := 6.000007) (blo := 0.562402) (tlo := 0.397680) (v_lo := 0.121950)
    (by linarith only [hd11_2_lo]) (by linarith only [hd11_2_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vd11_2_hi := alSignedV_lt (u := (2 : ℝ) * 3) (u_lo := 5.999993) (bhi := 0.562414) (thi := 0.397685) (v_hi := 0.121957)
    (by norm_num) (by linarith only [hd11_2_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vd11_s2_lo := alSignedV_gt (u := Real.sqrt 2 * 3) (u_hi := 4.242649) (blo := 0.662125) (tlo := 0.468195) (v_lo := 0.153269)
    (by linarith only [hd11_s2_lo]) (by linarith only [hd11_s2_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vd11_s2_hi := alSignedV_lt (u := Real.sqrt 2 * 3) (u_lo := 4.242632) (bhi := 0.662139) (thi := 0.468201) (v_hi := 0.153276)
    (by norm_num) (by linarith only [hd11_s2_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vd11_1_lo := alSignedV_gt (u := 2 * Real.sin (π / 11) * 3) (u_hi := 1.690405) (blo := 1.001805) (tlo := 0.708385) (v_lo := 0.228932)
    (by linarith only [hd11_1_lo]) (by linarith only [hd11_1_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vd11_1_hi := alSignedV_lt (u := 2 * Real.sin (π / 11) * 3) (u_lo := 1.690388) (bhi := 1.001821) (thi := 0.708393) (v_hi := 0.228937)
    (by norm_num) (by linarith only [hd11_1_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vd11_2s_lo := alSignedV_gt (u := 2 * Real.sin (2 * π / 11) * 3) (u_hi := 3.243853) (blo := 0.749604) (tlo := 0.530052) (v_lo := 0.178238)
    (by linarith only [hd11_2s_lo]) (by linarith only [hd11_2s_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vd11_2s_hi := alSignedV_lt (u := 2 * Real.sin (2 * π / 11) * 3) (u_lo := 3.243836) (bhi := 0.749618) (thi := 0.530058) (v_hi := 0.178245)
    (by norm_num) (by linarith only [hd11_2s_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vd11_3_lo := alSignedV_gt (u := 2 * Real.sin (3 * π / 11) * 3) (u_hi := 4.534507) (blo := 0.641855) (tlo := 0.453862) (v_lo := 0.147092)
    (by linarith only [hd11_3_lo]) (by linarith only [hd11_3_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vd11_3_hi := alSignedV_lt (u := 2 * Real.sin (3 * π / 11) * 3) (u_lo := 4.534490) (bhi := 0.641867) (thi := 0.453867) (v_hi := 0.147099)
    (by norm_num) (by linarith only [hd11_3_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vd11_4_lo := alSignedV_gt (u := 2 * Real.sin (4 * π / 11) * 3) (u_hi := 5.457799) (blo := 0.588234) (tlo := 0.415946) (v_lo := 0.130250)
    (by linarith only [hd11_4_lo]) (by linarith only [hd11_4_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vd11_4_hi := alSignedV_lt (u := 2 * Real.sin (4 * π / 11) * 3) (u_lo := 5.457782) (bhi := 0.588247) (thi := 0.415952) (v_hi := 0.130257)
    (by norm_num) (by linarith only [hd11_4_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vd11_5_lo := alSignedV_gt (u := 2 * Real.sin (5 * π / 11) * 3) (u_hi := 5.938937) (blo := 0.565143) (tlo := 0.399618) (v_lo := 0.122835)
    (by linarith only [hd11_5_lo]) (by linarith only [hd11_5_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vd11_5_hi := alSignedV_lt (u := 2 * Real.sin (5 * π / 11) * 3) (u_lo := 5.938919) (bhi := 0.565155) (thi := 0.399623) (v_hi := 0.122842)
    (by norm_num) (by linarith only [hd11_5_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold alPolyVD11h
  exact ⟨by linarith only [vd11_2_lo, vd11_s2_lo, vd11_1_lo, vd11_2s_lo, vd11_3_lo, vd11_4_lo, vd11_5_lo], by linarith only [vd11_2_hi, vd11_s2_hi, vd11_1_hi, vd11_2s_hi, vd11_3_hi, vd11_4_hi, vd11_5_hi]⟩

private lemma al_poly_well_C2v_p0 :
    (6.729958 : ℝ) < 2 * fSignedV (Real.sqrt (2 - 2 * alC2vZ1) * 1.10) + 2 * fSignedV (Real.sqrt (2 - 2 * alC2vZ2) * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * alC2vZ3) * 1.10) + 2 * fSignedV (Real.sqrt (2 - 2 * alC2vZ4) * 1.10) + 2 * fSignedV (Real.sqrt (2 - 2 * alC2vZ5) * 1.10) + 1 * fSignedV (2 * alC2vR1 * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * alC2vZ1 * alC2vZ2) * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * (alC2vR1 * alC2vY3 + alC2vZ1 * alC2vZ3)) * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * (-alC2vR1 * alC2vY3 + alC2vZ1 * alC2vZ3)) * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * alC2vZ1 * alC2vZ4) * 1.10) ∧
    2 * fSignedV (Real.sqrt (2 - 2 * alC2vZ1) * 1.10) + 2 * fSignedV (Real.sqrt (2 - 2 * alC2vZ2) * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * alC2vZ3) * 1.10) + 2 * fSignedV (Real.sqrt (2 - 2 * alC2vZ4) * 1.10) + 2 * fSignedV (Real.sqrt (2 - 2 * alC2vZ5) * 1.10) + 1 * fSignedV (2 * alC2vR1 * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * alC2vZ1 * alC2vZ2) * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * (alC2vR1 * alC2vY3 + alC2vZ1 * alC2vZ3)) * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * (-alC2vR1 * alC2vY3 + alC2vZ1 * alC2vZ3)) * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * alC2vZ1 * alC2vZ4) * 1.10) < 6.730095 := by
  obtain ⟨hc2v01_lo, hc2v01_hi, hc2v02_lo, hc2v02_hi, hc2v03_lo, hc2v03_hi, hc2v04_lo, hc2v04_hi, hc2v05_lo, hc2v05_hi, hc2v11_lo, hc2v11_hi, hc2v12_lo, hc2v12_hi, hc2v13m_lo, hc2v13m_hi, hc2v13p_lo, hc2v13p_hi, hc2v14_lo, hc2v14_hi, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := al_c2v_chord_bounds
  have vc2v01_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * alC2vZ1) * 1.10) (u_hi := 0.969886) (blo := 1.261791) (tlo := 0.892223) (v_lo := 0.247860)
    (by linarith only [hc2v01_lo]) (by linarith only [hc2v01_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v01_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * alC2vZ1) * 1.10) (u_lo := 0.969877) (bhi := 1.261808) (thi := 0.892231) (v_hi := 0.247864)
    (by norm_num) (by linarith only [hc2v01_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v02_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * alC2vZ2) * 1.10) (u_hi := 1.099338) (blo := 1.199655) (tlo := 0.848286) (v_lo := 0.245673)
    (by linarith only [hc2v02_lo]) (by linarith only [hc2v02_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v02_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * alC2vZ2) * 1.10) (u_lo := 1.099330) (bhi := 1.199671) (thi := 0.848294) (v_hi := 0.245677)
    (by norm_num) (by linarith only [hc2v02_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v03_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * alC2vZ3) * 1.10) (u_hi := 1.634791) (blo := 1.016302) (tlo := 0.718636) (v_lo := 0.230786)
    (by linarith only [hc2v03_lo]) (by linarith only [hc2v03_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v03_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * alC2vZ3) * 1.10) (u_lo := 1.634782) (bhi := 1.016317) (thi := 0.718643) (v_hi := 0.230791)
    (by norm_num) (by linarith only [hc2v03_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v04_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * alC2vZ4) * 1.10) (u_hi := 1.933397) (blo := 0.945129) (tlo := 0.668309) (v_lo := 0.220591)
    (by linarith only [hc2v04_lo]) (by linarith only [hc2v04_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v04_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * alC2vZ4) * 1.10) (u_lo := 1.933388) (bhi := 0.945143) (thi := 0.668315) (v_hi := 0.220596)
    (by norm_num) (by linarith only [hc2v04_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v05_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * alC2vZ5) * 1.10) (u_hi := 2.123304) (blo := 0.907043) (tlo := 0.641378) (v_lo := 0.213984)
    (by linarith only [hc2v05_lo]) (by linarith only [hc2v05_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v05_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * alC2vZ5) * 1.10) (u_lo := 2.123296) (bhi := 0.907056) (thi := 0.641384) (v_hi := 0.213989)
    (by norm_num) (by linarith only [hc2v05_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v11_lo := alSignedV_gt (u := 2 * alC2vR1 * 1.10) (u_hi := 1.741094) (blo := 0.989128) (tlo := 0.699421) (v_lo := 0.227218)
    (by linarith only [hc2v11_lo]) (by linarith only [hc2v11_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v11_hi := alSignedV_lt (u := 2 * alC2vR1 * 1.10) (u_lo := 1.741085) (bhi := 0.989142) (thi := 0.699427) (v_hi := 0.227223)
    (by norm_num) (by linarith only [hc2v11_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v12_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * alC2vZ1 * alC2vZ2) * 1.10) (u_hi := 1.295937) (blo := 1.121111) (tlo := 0.792747) (v_lo := 0.241073)
    (by linarith only [hc2v12_lo]) (by linarith only [hc2v12_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v12_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * alC2vZ1 * alC2vZ2) * 1.10) (u_lo := 1.295928) (bhi := 1.121126) (thi := 0.792754) (v_hi := 0.241077)
    (by norm_num) (by linarith only [hc2v12_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v13m_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (alC2vR1 * alC2vY3 + alC2vZ1 * alC2vZ3)) * 1.10) (u_hi := 1.013546) (blo := 1.239728) (tlo := 0.876622) (v_lo := 0.247207)
    (by linarith only [hc2v13m_lo]) (by linarith only [hc2v13m_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v13m_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (alC2vR1 * alC2vY3 + alC2vZ1 * alC2vZ3)) * 1.10) (u_lo := 1.013537) (bhi := 1.239745) (thi := 0.876630) (v_hi := 0.247211)
    (by norm_num) (by linarith only [hc2v13m_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v13p_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (-alC2vR1 * alC2vY3 + alC2vZ1 * alC2vZ3)) * 1.10) (u_hi := 2.030145) (blo := 0.925132) (tlo := 0.654169) (v_lo := 0.217223)
    (by linarith only [hc2v13p_lo]) (by linarith only [hc2v13p_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v13p_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (-alC2vR1 * alC2vY3 + alC2vZ1 * alC2vZ3)) * 1.10) (u_lo := 2.030137) (bhi := 0.925146) (thi := 0.654175) (v_hi := 0.217229)
    (by norm_num) (by linarith only [hc2v13p_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v14_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * alC2vZ1 * alC2vZ4) * 1.10) (u_hi := 1.796024) (blo := 0.975926) (tlo := 0.690086) (v_lo := 0.225342)
    (by linarith only [hc2v14_lo]) (by linarith only [hc2v14_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v14_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * alC2vZ1 * alC2vZ4) * 1.10) (u_lo := 1.796016) (bhi := 0.975941) (thi := 0.690093) (v_hi := 0.225347)
    (by norm_num) (by linarith only [hc2v14_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by linarith only [vc2v01_lo, vc2v02_lo, vc2v03_lo, vc2v04_lo, vc2v05_lo, vc2v11_lo, vc2v12_lo, vc2v13m_lo, vc2v13p_lo, vc2v14_lo], by linarith only [vc2v01_hi, vc2v02_hi, vc2v03_hi, vc2v04_hi, vc2v05_hi, vc2v11_hi, vc2v12_hi, vc2v13m_hi, vc2v13p_hi, vc2v14_hi]⟩

private lemma al_poly_well_C2v_p1 :
    (5.706573 : ℝ) < 2 * fSignedV (Real.sqrt (2 - 2 * (alC2vR1 * alC2vR5 + alC2vZ1 * alC2vZ5)) * 1.10) + 2 * fSignedV (Real.sqrt (2 - 2 * (-alC2vR1 * alC2vR5 + alC2vZ1 * alC2vZ5)) * 1.10) + 1 * fSignedV (2 * alC2vR2 * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * (alC2vR2 * alC2vX3 + alC2vZ2 * alC2vZ3)) * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * (-alC2vR2 * alC2vX3 + alC2vZ2 * alC2vZ3)) * 1.10) + 2 * fSignedV (Real.sqrt (2 - 2 * (alC2vR2 * alC2vR4 + alC2vZ2 * alC2vZ4)) * 1.10) + 2 * fSignedV (Real.sqrt (2 - 2 * (-alC2vR2 * alC2vR4 + alC2vZ2 * alC2vZ4)) * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * alC2vZ2 * alC2vZ5) * 1.10) + 2 * fSignedV (2 * alC2vX3 * 1.10) + 2 * fSignedV (2 * alC2vY3 * 1.10) ∧
    2 * fSignedV (Real.sqrt (2 - 2 * (alC2vR1 * alC2vR5 + alC2vZ1 * alC2vZ5)) * 1.10) + 2 * fSignedV (Real.sqrt (2 - 2 * (-alC2vR1 * alC2vR5 + alC2vZ1 * alC2vZ5)) * 1.10) + 1 * fSignedV (2 * alC2vR2 * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * (alC2vR2 * alC2vX3 + alC2vZ2 * alC2vZ3)) * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * (-alC2vR2 * alC2vX3 + alC2vZ2 * alC2vZ3)) * 1.10) + 2 * fSignedV (Real.sqrt (2 - 2 * (alC2vR2 * alC2vR4 + alC2vZ2 * alC2vZ4)) * 1.10) + 2 * fSignedV (Real.sqrt (2 - 2 * (-alC2vR2 * alC2vR4 + alC2vZ2 * alC2vZ4)) * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * alC2vZ2 * alC2vZ5) * 1.10) + 2 * fSignedV (2 * alC2vX3 * 1.10) + 2 * fSignedV (2 * alC2vY3 * 1.10) < 5.706693 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc2v15m_lo, hc2v15m_hi, hc2v15p_lo, hc2v15p_hi, hc2v22_lo, hc2v22_hi, hc2v23m_lo, hc2v23m_hi, hc2v23p_lo, hc2v23p_hi, hc2v24m_lo, hc2v24m_hi, hc2v24p_lo, hc2v24p_hi, hc2v25_lo, hc2v25_hi, hc2v33x_lo, hc2v33x_hi, hc2v33y_lo, hc2v33y_hi, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := al_c2v_chord_bounds
  have vc2v15m_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (alC2vR1 * alC2vR5 + alC2vZ1 * alC2vZ5)) * 1.10) (u_hi := 1.651968) (blo := 1.011757) (tlo := 0.715422) (v_lo := 0.230217)
    (by linarith only [hc2v15m_lo]) (by linarith only [hc2v15m_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v15m_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (alC2vR1 * alC2vR5 + alC2vZ1 * alC2vZ5)) * 1.10) (u_lo := 1.651960) (bhi := 1.011772) (thi := 0.715429) (v_hi := 0.230222)
    (by norm_num) (by linarith only [hc2v15m_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v15p_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (-alC2vR1 * alC2vR5 + alC2vZ1 * alC2vZ5)) * 1.10) (u_hi := 2.159696) (blo := 0.900263) (tlo := 0.636584) (v_lo := 0.212722)
    (by linarith only [hc2v15p_lo]) (by linarith only [hc2v15p_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v15p_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (-alC2vR1 * alC2vR5 + alC2vZ1 * alC2vZ5)) * 1.10) (u_lo := 2.159688) (bhi := 0.900277) (thi := 0.636590) (v_hi := 0.212728)
    (by norm_num) (by linarith only [hc2v15p_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v22_lo := alSignedV_gt (u := 2 * alC2vR2 * 1.10) (u_hi := 1.904491) (blo := 0.951363) (tlo := 0.672717) (v_lo := 0.221595)
    (by linarith only [hc2v22_lo]) (by linarith only [hc2v22_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v22_hi := alSignedV_lt (u := 2 * alC2vR2 * 1.10) (u_lo := 1.904482) (bhi := 0.951378) (thi := 0.672724) (v_hi := 0.221601)
    (by norm_num) (by linarith only [hc2v22_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v23m_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (alC2vR2 * alC2vX3 + alC2vZ2 * alC2vZ3)) * 1.10) (u_hi := 1.153718) (blo := 1.176241) (tlo := 0.831730) (v_lo := 0.244540)
    (by linarith only [hc2v23m_lo]) (by linarith only [hc2v23m_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v23m_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (alC2vR2 * alC2vX3 + alC2vZ2 * alC2vZ3)) * 1.10) (u_lo := 1.153709) (bhi := 1.176258) (thi := 0.831738) (v_hi := 0.244544)
    (by norm_num) (by linarith only [hc2v23m_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v23p_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (-alC2vR2 * alC2vX3 + alC2vZ2 * alC2vZ3)) * 1.10) (u_hi := 1.939535) (blo := 0.943821) (tlo := 0.667384) (v_lo := 0.220378)
    (by linarith only [hc2v23p_lo]) (by linarith only [hc2v23p_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v23p_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (-alC2vR2 * alC2vX3 + alC2vZ2 * alC2vZ3)) * 1.10) (u_lo := 1.939526) (bhi := 0.943834) (thi := 0.667390) (v_hi := 0.220383)
    (by norm_num) (by linarith only [hc2v23p_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v24m_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (alC2vR2 * alC2vR4 + alC2vZ2 * alC2vZ4)) * 1.10) (u_hi := 1.150147) (blo := 1.177736) (tlo := 0.832787) (v_lo := 0.244618)
    (by linarith only [hc2v24m_lo]) (by linarith only [hc2v24m_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v24m_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (alC2vR2 * alC2vR4 + alC2vZ2 * alC2vZ4)) * 1.10) (u_lo := 1.150139) (bhi := 1.177751) (thi := 0.832794) (v_hi := 0.244622)
    (by norm_num) (by linarith only [hc2v24m_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v24p_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (-alC2vR2 * alC2vR4 + alC2vZ2 * alC2vZ4)) * 1.10) (u_hi := 2.199271) (blo := 0.893062) (tlo := 0.631492) (v_lo := 0.211354)
    (by linarith only [hc2v24p_lo]) (by linarith only [hc2v24p_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v24p_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (-alC2vR2 * alC2vR4 + alC2vZ2 * alC2vZ4)) * 1.10) (u_lo := 2.199263) (bhi := 0.893076) (thi := 0.631498) (v_hi := 0.211359)
    (by norm_num) (by linarith only [hc2v24p_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v25_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * alC2vZ2 * alC2vZ5) * 1.10) (u_hi := 1.861581) (blo := 0.960854) (tlo := 0.679428) (v_lo := 0.223082)
    (by linarith only [hc2v25_lo]) (by linarith only [hc2v25_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v25_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * alC2vZ2 * alC2vZ5) * 1.10) (u_lo := 1.861573) (bhi := 0.960867) (thi := 0.679434) (v_hi := 0.223087)
    (by norm_num) (by linarith only [hc2v25_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v33x_lo := alSignedV_gt (u := 2 * alC2vX3 * 1.10) (u_hi := 1.276318) (blo := 1.128244) (tlo := 0.797791) (v_lo := 0.241590)
    (by linarith only [hc2v33x_lo]) (by linarith only [hc2v33x_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v33x_hi := alSignedV_lt (u := 2 * alC2vX3 * 1.10) (u_lo := 1.276310) (bhi := 1.128259) (thi := 0.797798) (v_hi := 0.241594)
    (by norm_num) (by linarith only [hc2v33x_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v33y_lo := alSignedV_gt (u := 2 * alC2vY3 * 1.10) (u_hi := 1.777170) (blo := 0.980397) (tlo := 0.693247) (v_lo := 0.225988)
    (by linarith only [hc2v33y_lo]) (by linarith only [hc2v33y_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v33y_hi := alSignedV_lt (u := 2 * alC2vY3 * 1.10) (u_lo := 1.777162) (bhi := 0.980412) (thi := 0.693254) (v_hi := 0.225993)
    (by norm_num) (by linarith only [hc2v33y_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by linarith only [vc2v15m_lo, vc2v15p_lo, vc2v22_lo, vc2v23m_lo, vc2v23p_lo, vc2v24m_lo, vc2v24p_lo, vc2v25_lo, vc2v33x_lo, vc2v33y_lo], by linarith only [vc2v15m_hi, vc2v15p_hi, vc2v22_hi, vc2v23m_hi, vc2v23p_hi, vc2v24m_hi, vc2v24p_hi, vc2v25_hi, vc2v33x_hi, vc2v33y_hi]⟩

private lemma al_poly_well_C2v_p2 :
    (5.636607 : ℝ) < 2 * fSignedV (2 * Real.sqrt (alC2vX3 ^ 2 + alC2vY3 ^ 2) * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * (alC2vX3 * alC2vR4 + alC2vZ3 * alC2vZ4)) * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * (-alC2vX3 * alC2vR4 + alC2vZ3 * alC2vZ4)) * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * (alC2vY3 * alC2vR5 + alC2vZ3 * alC2vZ5)) * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * (-alC2vY3 * alC2vR5 + alC2vZ3 * alC2vZ5)) * 1.10) + 1 * fSignedV (2 * alC2vR4 * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * alC2vZ4 * alC2vZ5) * 1.10) + 1 * fSignedV (2 * alC2vR5 * 1.10) ∧
    2 * fSignedV (2 * Real.sqrt (alC2vX3 ^ 2 + alC2vY3 ^ 2) * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * (alC2vX3 * alC2vR4 + alC2vZ3 * alC2vZ4)) * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * (-alC2vX3 * alC2vR4 + alC2vZ3 * alC2vZ4)) * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * (alC2vY3 * alC2vR5 + alC2vZ3 * alC2vZ5)) * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * (-alC2vY3 * alC2vR5 + alC2vZ3 * alC2vZ5)) * 1.10) + 1 * fSignedV (2 * alC2vR4 * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * alC2vZ4 * alC2vZ5) * 1.10) + 1 * fSignedV (2 * alC2vR5 * 1.10) < 5.636717 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc2v33d_lo, hc2v33d_hi, hc2v34m_lo, hc2v34m_hi, hc2v34p_lo, hc2v34p_hi, hc2v35m_lo, hc2v35m_hi, hc2v35p_lo, hc2v35p_hi, hc2v44_lo, hc2v44_hi, hc2v45_lo, hc2v45_hi, hc2v55_lo, hc2v55_hi⟩ := al_c2v_chord_bounds
  have vc2v33d_lo := alSignedV_gt (u := 2 * Real.sqrt (alC2vX3 ^ 2 + alC2vY3 ^ 2) * 1.10) (u_hi := 2.187994) (blo := 0.895097) (tlo := 0.632931) (v_lo := 0.211743)
    (by linarith only [hc2v33d_lo]) (by linarith only [hc2v33d_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v33d_hi := alSignedV_lt (u := 2 * Real.sqrt (alC2vX3 ^ 2 + alC2vY3 ^ 2) * 1.10) (u_lo := 2.187985) (bhi := 0.895111) (thi := 0.632937) (v_hi := 0.211749)
    (by norm_num) (by linarith only [hc2v33d_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v34m_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (alC2vX3 * alC2vR4 + alC2vZ3 * alC2vZ4)) * 1.10) (u_hi := 1.051199) (blo := 1.221635) (tlo := 0.863828) (v_lo := 0.246574)
    (by linarith only [hc2v34m_lo]) (by linarith only [hc2v34m_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v34m_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (alC2vX3 * alC2vR4 + alC2vZ3 * alC2vZ4)) * 1.10) (u_lo := 1.051190) (bhi := 1.221651) (thi := 0.863836) (v_hi := 0.246578)
    (by norm_num) (by linarith only [hc2v34m_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v34p_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (-alC2vX3 * alC2vR4 + alC2vZ3 * alC2vZ4)) * 1.10) (u_hi := 1.860090) (blo := 0.961189) (tlo := 0.679665) (v_lo := 0.223134)
    (by linarith only [hc2v34p_lo]) (by linarith only [hc2v34p_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v34p_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (-alC2vX3 * alC2vR4 + alC2vZ3 * alC2vZ4)) * 1.10) (u_lo := 1.860082) (bhi := 0.961202) (thi := 0.679671) (v_hi := 0.223139)
    (by norm_num) (by linarith only [hc2v34p_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v35m_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (alC2vY3 * alC2vR5 + alC2vZ3 * alC2vZ5)) * 1.10) (u_hi := 1.101995) (blo := 1.198477) (tlo := 0.847453) (v_lo := 0.245620)
    (by linarith only [hc2v35m_lo]) (by linarith only [hc2v35m_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v35m_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (alC2vY3 * alC2vR5 + alC2vZ3 * alC2vZ5)) * 1.10) (u_lo := 1.101986) (bhi := 1.198493) (thi := 0.847461) (v_hi := 0.245624)
    (by norm_num) (by linarith only [hc2v35m_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v35p_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (-alC2vY3 * alC2vR5 + alC2vZ3 * alC2vZ5)) * 1.10) (u_hi := 1.785996) (blo := 0.978297) (tlo := 0.691762) (v_lo := 0.225686)
    (by linarith only [hc2v35p_lo]) (by linarith only [hc2v35p_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v35p_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (-alC2vY3 * alC2vR5 + alC2vZ3 * alC2vZ5)) * 1.10) (u_lo := 1.785987) (bhi := 0.978312) (thi := 0.691769) (v_hi := 0.225691)
    (by norm_num) (by linarith only [hc2v35p_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v44_lo := alSignedV_gt (u := 2 * alC2vR4 * 1.10) (u_hi := 1.845091) (blo := 0.964579) (tlo := 0.682062) (v_lo := 0.223652)
    (by linarith only [hc2v44_lo]) (by linarith only [hc2v44_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v44_hi := alSignedV_lt (u := 2 * alC2vR4 * 1.10) (u_lo := 1.845082) (bhi := 0.964592) (thi := 0.682068) (v_hi := 0.223657)
    (by norm_num) (by linarith only [hc2v44_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v45_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * alC2vZ4 * alC2vZ5) * 1.10) (u_hi := 1.132520) (blo := 1.185199) (tlo := 0.838064) (v_lo := 0.244996)
    (by linarith only [hc2v45_lo]) (by linarith only [hc2v45_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v45_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * alC2vZ4 * alC2vZ5) * 1.10) (u_lo := 1.132511) (bhi := 1.185215) (thi := 0.838072) (v_hi := 0.245000)
    (by norm_num) (by linarith only [hc2v45_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v55_lo := alSignedV_gt (u := 2 * alC2vR5 * 1.10) (u_hi := 1.111539) (blo := 1.194277) (tlo := 0.844483) (v_lo := 0.245429)
    (by linarith only [hc2v55_lo]) (by linarith only [hc2v55_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc2v55_hi := alSignedV_lt (u := 2 * alC2vR5 * 1.10) (u_lo := 1.111531) (bhi := 1.194292) (thi := 0.844490) (v_hi := 0.245433)
    (by norm_num) (by linarith only [hc2v55_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by linarith only [vc2v33d_lo, vc2v34m_lo, vc2v34p_lo, vc2v35m_lo, vc2v35p_lo, vc2v44_lo, vc2v45_lo, vc2v55_lo], by linarith only [vc2v33d_hi, vc2v34m_hi, vc2v34p_hi, vc2v35m_hi, vc2v35p_hi, vc2v44_hi, vc2v45_hi, vc2v55_hi]⟩

private lemma al_poly_well_C2v :
    (18.073138 : ℝ) < alPolyVC2v 1.10 + 169 * fSignedV 1.10 ∧
    alPolyVC2v 1.10 + 169 * fSignedV 1.10 < 18.073505 := by
  obtain ⟨hp0_lo, hp0_hi⟩ := al_poly_well_C2v_p0
  obtain ⟨hp1_lo, hp1_hi⟩ := al_poly_well_C2v_p1
  obtain ⟨hp2_lo, hp2_hi⟩ := al_poly_well_C2v_p2
  unfold alPolyVC2v
  exact ⟨by linarith only [hp0_lo, hp1_lo, hp2_lo], by linarith only [hp0_hi, hp1_hi, hp2_hi]⟩

private lemma al_poly_well_C4v_p0 :
    (8.978024 : ℝ) < 4 * fSignedV (Real.sqrt (2 - 2 * alC4vH1) * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * alC4vH2) * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * alC4vH3) * 1.10) + 4 * fSignedV (Real.sqrt 2 * alC4vR1 * 1.10) + 2 * fSignedV (2 * alC4vR1 * 1.10) + 4 * fSignedV (Real.sqrt 2 * alC4vR2 * 1.10) + 2 * fSignedV (2 * alC4vR2 * 1.10) + 4 * fSignedV (Real.sqrt 2 * alC4vR3 * 1.10) + 2 * fSignedV (2 * alC4vR3 * 1.10) + 8 * fSignedV (Real.sqrt (2 - 2 * (alC4vR1 * alC4vR2 * Real.sqrt 2 / 2 + alC4vH1 * alC4vH2)) * 1.10) ∧
    4 * fSignedV (Real.sqrt (2 - 2 * alC4vH1) * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * alC4vH2) * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * alC4vH3) * 1.10) + 4 * fSignedV (Real.sqrt 2 * alC4vR1 * 1.10) + 2 * fSignedV (2 * alC4vR1 * 1.10) + 4 * fSignedV (Real.sqrt 2 * alC4vR2 * 1.10) + 2 * fSignedV (2 * alC4vR2 * 1.10) + 4 * fSignedV (Real.sqrt 2 * alC4vR3 * 1.10) + 2 * fSignedV (2 * alC4vR3 * 1.10) + 8 * fSignedV (Real.sqrt (2 - 2 * (alC4vR1 * alC4vR2 * Real.sqrt 2 / 2 + alC4vH1 * alC4vH2)) * 1.10) < 8.978198 := by
  obtain ⟨hc4v01_lo, hc4v01_hi, hc4v02_lo, hc4v02_hi, hc4v03_lo, hc4v03_hi, hc4v11s_lo, hc4v11s_hi, hc4v11d_lo, hc4v11d_hi, hc4v22s_lo, hc4v22s_hi, hc4v22d_lo, hc4v22d_hi, hc4v33s_lo, hc4v33s_hi, hc4v33d_lo, hc4v33d_hi, hc4v12m_lo, hc4v12m_hi, _, _, _, _, _, _, _, _, _, _, _, _⟩ := al_c4v_chord_bounds
  have vc4v01_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * alC4vH1) * 1.10) (u_hi := 1.051706) (blo := 1.221397) (tlo := 0.863660) (v_lo := 0.246565)
    (by linarith only [hc4v01_lo]) (by linarith only [hc4v01_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v01_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * alC4vH1) * 1.10) (u_lo := 1.051698) (bhi := 1.221413) (thi := 0.863668) (v_hi := 0.246569)
    (by norm_num) (by linarith only [hc4v01_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v02_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * alC4vH2) * 1.10) (u_hi := 1.603110) (blo := 1.024854) (tlo := 0.724683) (v_lo := 0.231828)
    (by linarith only [hc4v02_lo]) (by linarith only [hc4v02_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v02_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * alC4vH2) * 1.10) (u_lo := 1.603101) (bhi := 1.024869) (thi := 0.724690) (v_hi := 0.231833)
    (by norm_num) (by linarith only [hc4v02_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v03_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * alC4vH3) * 1.10) (u_hi := 2.046480) (blo := 0.921881) (tlo := 0.651870) (v_lo := 0.216655)
    (by linarith only [hc4v03_lo]) (by linarith only [hc4v03_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v03_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * alC4vH3) * 1.10) (u_lo := 2.046472) (bhi := 0.921894) (thi := 0.651876) (v_hi := 0.216660)
    (by norm_num) (by linarith only [hc4v03_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v11s_lo := alSignedV_gt (u := Real.sqrt 2 * alC4vR1 * 1.10) (u_hi := 1.306379) (blo := 1.117370) (tlo := 0.790102) (v_lo := 0.240793)
    (by linarith only [hc4v11s_lo]) (by linarith only [hc4v11s_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v11s_hi := alSignedV_lt (u := Real.sqrt 2 * alC4vR1 * 1.10) (u_lo := 1.306371) (bhi := 1.117385) (thi := 0.790109) (v_hi := 0.240798)
    (by norm_num) (by linarith only [hc4v11s_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v11d_lo := alSignedV_gt (u := 2 * alC4vR1 * 1.10) (u_hi := 1.847497) (blo := 0.964032) (tlo := 0.681675) (v_lo := 0.223569)
    (by linarith only [hc4v11d_lo]) (by linarith only [hc4v11d_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v11d_hi := alSignedV_lt (u := 2 * alC4vR1 * 1.10) (u_lo := 1.847488) (bhi := 0.964046) (thi := 0.681682) (v_hi := 0.223574)
    (by norm_num) (by linarith only [hc4v11d_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v22s_lo := alSignedV_gt (u := Real.sqrt 2 * alC4vR2 * 1.10) (u_hi := 1.552650) (blo := 1.038940) (tlo := 0.734643) (v_lo := 0.233462)
    (by linarith only [hc4v22s_lo]) (by linarith only [hc4v22s_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v22s_hi := alSignedV_lt (u := Real.sqrt 2 * alC4vR2 * 1.10) (u_lo := 1.552642) (bhi := 1.038954) (thi := 0.734650) (v_hi := 0.233467)
    (by norm_num) (by linarith only [hc4v22s_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v22d_lo := alSignedV_gt (u := 2 * alC4vR2 * 1.10) (u_hi := 2.195777) (blo := 0.893691) (tlo := 0.631937) (v_lo := 0.211474)
    (by linarith only [hc4v22d_lo]) (by linarith only [hc4v22d_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v22d_hi := alSignedV_lt (u := 2 * alC4vR2 * 1.10) (u_lo := 2.195769) (bhi := 0.893705) (thi := 0.631943) (v_hi := 0.211480)
    (by norm_num) (by linarith only [hc4v22d_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v33s_lo := alSignedV_gt (u := Real.sqrt 2 * alC4vR3 * 1.10) (u_hi := 1.062193) (blo := 1.216505) (tlo := 0.860201) (v_lo := 0.246377)
    (by linarith only [hc4v33s_lo]) (by linarith only [hc4v33s_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v33s_hi := alSignedV_lt (u := Real.sqrt 2 * alC4vR3 * 1.10) (u_lo := 1.062185) (bhi := 1.216522) (thi := 0.860209) (v_hi := 0.246381)
    (by norm_num) (by linarith only [hc4v33s_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v33d_lo := alSignedV_gt (u := 2 * alC4vR3 * 1.10) (u_hi := 1.502167) (blo := 1.053642) (tlo := 0.745039) (v_lo := 0.235061)
    (by linarith only [hc4v33d_lo]) (by linarith only [hc4v33d_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v33d_hi := alSignedV_lt (u := 2 * alC4vR3 * 1.10) (u_lo := 1.502159) (bhi := 1.053657) (thi := 0.745046) (v_hi := 0.235065)
    (by norm_num) (by linarith only [hc4v33d_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v12m_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (alC4vR1 * alC4vR2 * Real.sqrt 2 / 2 + alC4vH1 * alC4vH2)) * 1.10) (u_hi := 1.033040) (blo := 1.230257) (tlo := 0.869925) (v_lo := 0.246887)
    (by linarith only [hc4v12m_lo]) (by linarith only [hc4v12m_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v12m_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (alC4vR1 * alC4vR2 * Real.sqrt 2 / 2 + alC4vH1 * alC4vH2)) * 1.10) (u_lo := 1.033032) (bhi := 1.230274) (thi := 0.869933) (v_hi := 0.246891)
    (by norm_num) (by linarith only [hc4v12m_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by linarith only [vc4v01_lo, vc4v02_lo, vc4v03_lo, vc4v11s_lo, vc4v11d_lo, vc4v22s_lo, vc4v22d_lo, vc4v33s_lo, vc4v33d_lo, vc4v12m_lo], by linarith only [vc4v01_hi, vc4v02_hi, vc4v03_hi, vc4v11s_hi, vc4v11d_hi, vc4v22s_hi, vc4v22d_hi, vc4v33s_hi, vc4v33d_hi, vc4v12m_hi]⟩

private lemma al_poly_well_C4v_p1 :
    (9.094348 : ℝ) < 8 * fSignedV (Real.sqrt (2 - 2 * (-alC4vR1 * alC4vR2 * Real.sqrt 2 / 2 + alC4vH1 * alC4vH2)) * 1.10) + 8 * fSignedV (Real.sqrt (2 - 2 * (alC4vR2 * alC4vR3 * Real.sqrt 2 / 2 + alC4vH2 * alC4vH3)) * 1.10) + 8 * fSignedV (Real.sqrt (2 - 2 * (-alC4vR2 * alC4vR3 * Real.sqrt 2 / 2 + alC4vH2 * alC4vH3)) * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * (alC4vR1 * alC4vR3 + alC4vH1 * alC4vH3)) * 1.10) + 8 * fSignedV (Real.sqrt (2 - 2 * alC4vH1 * alC4vH3) * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * (-alC4vR1 * alC4vR3 + alC4vH1 * alC4vH3)) * 1.10) ∧
    8 * fSignedV (Real.sqrt (2 - 2 * (-alC4vR1 * alC4vR2 * Real.sqrt 2 / 2 + alC4vH1 * alC4vH2)) * 1.10) + 8 * fSignedV (Real.sqrt (2 - 2 * (alC4vR2 * alC4vR3 * Real.sqrt 2 / 2 + alC4vH2 * alC4vH3)) * 1.10) + 8 * fSignedV (Real.sqrt (2 - 2 * (-alC4vR2 * alC4vR3 * Real.sqrt 2 / 2 + alC4vH2 * alC4vH3)) * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * (alC4vR1 * alC4vR3 + alC4vH1 * alC4vH3)) * 1.10) + 8 * fSignedV (Real.sqrt (2 - 2 * alC4vH1 * alC4vH3) * 1.10) + 4 * fSignedV (Real.sqrt (2 - 2 * (-alC4vR1 * alC4vR3 + alC4vH1 * alC4vH3)) * 1.10) < 9.094548 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc4v12p_lo, hc4v12p_hi, hc4v23m_lo, hc4v23m_hi, hc4v23p_lo, hc4v23p_hi, hc4v13a_lo, hc4v13a_hi, hc4v13b_lo, hc4v13b_hi, hc4v13c_lo, hc4v13c_hi⟩ := al_c4v_chord_bounds
  have vc4v12p_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (-alC4vR1 * alC4vR2 * Real.sqrt 2 / 2 + alC4vH1 * alC4vH2)) * 1.10) (u_hi := 1.983855) (blo := 0.934537) (tlo := 0.660819) (v_lo := 0.218835)
    (by linarith only [hc4v12p_lo]) (by linarith only [hc4v12p_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v12p_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (-alC4vR1 * alC4vR2 * Real.sqrt 2 / 2 + alC4vH1 * alC4vH2)) * 1.10) (u_lo := 1.983846) (bhi := 0.934552) (thi := 0.660826) (v_hi := 0.218841)
    (by norm_num) (by linarith only [hc4v12p_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v23m_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (alC4vR2 * alC4vR3 * Real.sqrt 2 / 2 + alC4vH2 * alC4vH3)) * 1.10) (u_hi := 1.069716) (blo := 1.213034) (tlo := 0.857746) (v_lo := 0.246239)
    (by linarith only [hc4v23m_lo]) (by linarith only [hc4v23m_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v23m_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (alC4vR2 * alC4vR3 * Real.sqrt 2 / 2 + alC4vH2 * alC4vH3)) * 1.10) (u_lo := 1.069708) (bhi := 1.213048) (thi := 0.857753) (v_hi := 0.246243)
    (by norm_num) (by linarith only [hc4v23m_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v23p_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (-alC4vR2 * alC4vR3 * Real.sqrt 2 / 2 + alC4vH2 * alC4vH3)) * 1.10) (u_hi := 1.864572) (blo := 0.960183) (tlo := 0.678954) (v_lo := 0.222979)
    (by linarith only [hc4v23p_lo]) (by linarith only [hc4v23p_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v23p_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (-alC4vR2 * alC4vR3 * Real.sqrt 2 / 2 + alC4vH2 * alC4vH3)) * 1.10) (u_lo := 1.864563) (bhi := 0.960197) (thi := 0.678960) (v_hi := 0.222984)
    (by norm_num) (by linarith only [hc4v23p_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v13a_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (alC4vR1 * alC4vR3 + alC4vH1 * alC4vH3)) * 1.10) (u_hi := 1.411507) (blo := 1.081729) (tlo := 0.764900) (v_lo := 0.237820)
    (by linarith only [hc4v13a_lo]) (by linarith only [hc4v13a_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v13a_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (alC4vR1 * alC4vR3 + alC4vH1 * alC4vH3)) * 1.10) (u_lo := 1.411499) (bhi := 1.081743) (thi := 0.764906) (v_hi := 0.237824)
    (by norm_num) (by linarith only [hc4v13a_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v13b_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * alC4vH1 * alC4vH3) * 1.10) (u_hi := 1.838470) (blo := 0.966086) (tlo := 0.683128) (v_lo := 0.223881)
    (by linarith only [hc4v13b_lo]) (by linarith only [hc4v13b_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v13b_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * alC4vH1 * alC4vH3) * 1.10) (u_lo := 1.838462) (bhi := 0.966100) (thi := 0.683134) (v_hi := 0.223886)
    (by norm_num) (by linarith only [hc4v13b_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v13c_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (-alC4vR1 * alC4vR3 + alC4vH1 * alC4vH3)) * 1.10) (u_hi := 2.183482) (blo := 0.895915) (tlo := 0.633509) (v_lo := 0.211899)
    (by linarith only [hc4v13c_lo]) (by linarith only [hc4v13c_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc4v13c_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (-alC4vR1 * alC4vR3 + alC4vH1 * alC4vH3)) * 1.10) (u_lo := 2.183473) (bhi := 0.895928) (thi := 0.633515) (v_hi := 0.211905)
    (by norm_num) (by linarith only [hc4v13c_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by linarith only [vc4v12p_lo, vc4v23m_lo, vc4v23p_lo, vc4v13a_lo, vc4v13b_lo, vc4v13c_lo], by linarith only [vc4v12p_hi, vc4v23m_hi, vc4v23p_hi, vc4v13a_hi, vc4v13b_hi, vc4v13c_hi]⟩

private lemma al_poly_well_C4v :
    (18.072372 : ℝ) < alPolyVC4v 1.10 + 169 * fSignedV 1.10 ∧
    alPolyVC4v 1.10 + 169 * fSignedV 1.10 < 18.072747 := by
  obtain ⟨hp0_lo, hp0_hi⟩ := al_poly_well_C4v_p0
  obtain ⟨hp1_lo, hp1_hi⟩ := al_poly_well_C4v_p1
  unfold alPolyVC4v
  exact ⟨by linarith only [hp0_lo, hp1_lo], by linarith only [hp0_hi, hp1_hi]⟩

private lemma al_poly_well_C6v_p0 :
    (15.506268 : ℝ) < 6 * fSignedV (Real.sqrt (2 - 2 * alC6vH1) * 1.10) + 6 * fSignedV (Real.sqrt (2 - 2 * alC6vH2) * 1.10) + 6 * fSignedV (alC6vR1 * 1.10) + 6 * fSignedV (Real.sqrt 3 * alC6vR1 * 1.10) + 3 * fSignedV (2 * alC6vR1 * 1.10) + 6 * fSignedV (alC6vR2 * 1.10) + 6 * fSignedV (Real.sqrt 3 * alC6vR2 * 1.10) + 3 * fSignedV (2 * alC6vR2 * 1.10) + 12 * fSignedV (Real.sqrt (2 - 2 * (alC6vR1 * alC6vR2 * Real.sqrt 3 / 2 + alC6vH1 * alC6vH2)) * 1.10) + 12 * fSignedV (Real.sqrt (2 - 2 * alC6vH1 * alC6vH2) * 1.10) ∧
    6 * fSignedV (Real.sqrt (2 - 2 * alC6vH1) * 1.10) + 6 * fSignedV (Real.sqrt (2 - 2 * alC6vH2) * 1.10) + 6 * fSignedV (alC6vR1 * 1.10) + 6 * fSignedV (Real.sqrt 3 * alC6vR1 * 1.10) + 3 * fSignedV (2 * alC6vR1 * 1.10) + 6 * fSignedV (alC6vR2 * 1.10) + 6 * fSignedV (Real.sqrt 3 * alC6vR2 * 1.10) + 3 * fSignedV (2 * alC6vR2 * 1.10) + 12 * fSignedV (Real.sqrt (2 - 2 * (alC6vR1 * alC6vR2 * Real.sqrt 3 / 2 + alC6vH1 * alC6vH2)) * 1.10) + 12 * fSignedV (Real.sqrt (2 - 2 * alC6vH1 * alC6vH2) * 1.10) < 15.506577 := by
  obtain ⟨hc6v01_lo, hc6v01_hi, hc6v02_lo, hc6v02_hi, hc6v11a_lo, hc6v11a_hi, hc6v11b_lo, hc6v11b_hi, hc6v11c_lo, hc6v11c_hi, hc6v22a_lo, hc6v22a_hi, hc6v22b_lo, hc6v22b_hi, hc6v22c_lo, hc6v22c_hi, hc6v12a_lo, hc6v12a_hi, hc6v12b_lo, hc6v12b_hi, _, _⟩ := al_c6v_chord_bounds
  have vc6v01_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * alC6vH1) * 1.10) (u_hi := 1.194410) (blo := 1.159619) (tlo := 0.819976) (v_lo := 0.243618)
    (by linarith only [hc6v01_lo]) (by linarith only [hc6v01_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v01_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * alC6vH1) * 1.10) (u_lo := 1.194402) (bhi := 1.159634) (thi := 0.819983) (v_hi := 0.243622)
    (by norm_num) (by linarith only [hc6v01_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v02_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * alC6vH2) * 1.10) (u_hi := 1.948604) (blo := 0.941898) (tlo := 0.666024) (v_lo := 0.220062)
    (by linarith only [hc6v02_lo]) (by linarith only [hc6v02_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v02_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * alC6vH2) * 1.10) (u_lo := 1.948596) (bhi := 0.941913) (thi := 0.666031) (v_hi := 0.220068)
    (by norm_num) (by linarith only [hc6v02_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v11a_lo := alSignedV_gt (u := alC6vR1 * 1.10) (u_hi := 1.003054) (blo := 1.244920) (tlo := 0.880293) (v_lo := 0.247372)
    (by linarith only [hc6v11a_lo]) (by linarith only [hc6v11a_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v11a_hi := alSignedV_lt (u := alC6vR1 * 1.10) (u_lo := 1.003046) (bhi := 1.244936) (thi := 0.880301) (v_hi := 0.247376)
    (by norm_num) (by linarith only [hc6v11a_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v11b_lo := alSignedV_gt (u := Real.sqrt 3 * alC6vR1 * 1.10) (u_hi := 1.737337) (blo := 0.990050) (tlo := 0.700073) (v_lo := 0.227346)
    (by linarith only [hc6v11b_lo]) (by linarith only [hc6v11b_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v11b_hi := alSignedV_lt (u := Real.sqrt 3 * alC6vR1 * 1.10) (u_lo := 1.737329) (bhi := 0.990065) (thi := 0.700080) (v_hi := 0.227351)
    (by norm_num) (by linarith only [hc6v11b_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v11c_lo := alSignedV_gt (u := 2 * alC6vR1 * 1.10) (u_hi := 2.006103) (blo := 0.929980) (tlo := 0.657597) (v_lo := 0.218060)
    (by linarith only [hc6v11c_lo]) (by linarith only [hc6v11c_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v11c_hi := alSignedV_lt (u := 2 * alC6vR1 * 1.10) (u_lo := 2.006095) (bhi := 0.929994) (thi := 0.657603) (v_hi := 0.218066)
    (by norm_num) (by linarith only [hc6v11c_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v22a_lo := alSignedV_gt (u := alC6vR2 * 1.10) (u_hi := 0.904556) (blo := 1.297223) (tlo := 0.917277) (v_lo := 0.248666)
    (by linarith only [hc6v22a_lo]) (by linarith only [hc6v22a_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v22a_hi := alSignedV_lt (u := alC6vR2 * 1.10) (u_lo := 0.904547) (bhi := 1.297241) (thi := 0.917286) (v_hi := 0.248670)
    (by norm_num) (by linarith only [hc6v22a_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v22b_lo := alSignedV_gt (u := Real.sqrt 3 * alC6vR2 * 1.10) (u_hi := 1.566734) (blo := 1.034949) (tlo := 0.731821) (v_lo := 0.233010)
    (by linarith only [hc6v22b_lo]) (by linarith only [hc6v22b_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v22b_hi := alSignedV_lt (u := Real.sqrt 3 * alC6vR2 * 1.10) (u_lo := 1.566725) (bhi := 1.034964) (thi := 0.731828) (v_hi := 0.233015)
    (by norm_num) (by linarith only [hc6v22b_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v22c_lo := alSignedV_gt (u := 2 * alC6vR2 * 1.10) (u_hi := 1.809108) (blo := 0.972860) (tlo := 0.687918) (v_lo := 0.224892)
    (by linarith only [hc6v22c_lo]) (by linarith only [hc6v22c_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v22c_hi := alSignedV_lt (u := 2 * alC6vR2 * 1.10) (u_lo := 1.809099) (bhi := 0.972875) (thi := 0.687925) (v_hi := 0.224897)
    (by norm_num) (by linarith only [hc6v22c_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v12a_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (alC6vR1 * alC6vR2 * Real.sqrt 3 / 2 + alC6vH1 * alC6vH2)) * 1.10) (u_hi := 1.189020) (blo := 1.161778) (tlo := 0.821503) (v_lo := 0.243744)
    (by linarith only [hc6v12a_lo]) (by linarith only [hc6v12a_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v12a_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (alC6vR1 * alC6vR2 * Real.sqrt 3 / 2 + alC6vH1 * alC6vH2)) * 1.10) (u_lo := 1.189012) (bhi := 1.161794) (thi := 0.821511) (v_hi := 0.243748)
    (by norm_num) (by linarith only [hc6v12a_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v12b_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * alC6vH1 * alC6vH2) * 1.10) (u_hi := 1.727797) (blo := 0.992406) (tlo := 0.701739) (v_lo := 0.227670)
    (by linarith only [hc6v12b_lo]) (by linarith only [hc6v12b_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v12b_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * alC6vH1 * alC6vH2) * 1.10) (u_lo := 1.727788) (bhi := 0.992420) (thi := 0.701745) (v_hi := 0.227675)
    (by norm_num) (by linarith only [hc6v12b_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by linarith only [vc6v01_lo, vc6v02_lo, vc6v11a_lo, vc6v11b_lo, vc6v11c_lo, vc6v22a_lo, vc6v22b_lo, vc6v22c_lo, vc6v12a_lo, vc6v12b_lo], by linarith only [vc6v01_hi, vc6v02_hi, vc6v11a_hi, vc6v11b_hi, vc6v11c_hi, vc6v22a_hi, vc6v22b_hi, vc6v22c_hi, vc6v12a_hi, vc6v12b_hi]⟩

private lemma al_poly_well_C6v_p1 :
    (2.563068 : ℝ) < 12 * fSignedV (Real.sqrt (2 - 2 * (-alC6vR1 * alC6vR2 * Real.sqrt 3 / 2 + alC6vH1 * alC6vH2)) * 1.10) ∧
    12 * fSignedV (Real.sqrt (2 - 2 * (-alC6vR1 * alC6vR2 * Real.sqrt 3 / 2 + alC6vH1 * alC6vH2)) * 1.10) < 2.563140 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc6v12c_lo, hc6v12c_hi⟩ := al_c6v_chord_bounds
  have vc6v12c_lo := alSignedV_gt (u := Real.sqrt (2 - 2 * (-alC6vR1 * alC6vR2 * Real.sqrt 3 / 2 + alC6vH1 * alC6vH2)) * 1.10) (u_hi := 2.134665) (blo := 0.904910) (tlo := 0.639870) (v_lo := 0.213589)
    (by linarith only [hc6v12c_lo]) (by linarith only [hc6v12c_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vc6v12c_hi := alSignedV_lt (u := Real.sqrt (2 - 2 * (-alC6vR1 * alC6vR2 * Real.sqrt 3 / 2 + alC6vH1 * alC6vH2)) * 1.10) (u_lo := 2.134656) (bhi := 0.904924) (thi := 0.639876) (v_hi := 0.213595)
    (by norm_num) (by linarith only [hc6v12c_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by linarith only [vc6v12c_lo], by linarith only [vc6v12c_hi]⟩

private lemma al_poly_well_C6v :
    (18.069336 : ℝ) < alPolyVC6v 1.10 + 169 * fSignedV 1.10 ∧
    alPolyVC6v 1.10 + 169 * fSignedV 1.10 < 18.069717 := by
  obtain ⟨hp0_lo, hp0_hi⟩ := al_poly_well_C6v_p0
  obtain ⟨hp1_lo, hp1_hi⟩ := al_poly_well_C6v_p1
  unfold alPolyVC6v
  exact ⟨by linarith only [hp0_lo, hp1_lo], by linarith only [hp0_hi, hp1_hi]⟩

private lemma al_poly_well_D11h :
    (18.038511 : ℝ) < alPolyVD11h 1.10 + 169 * fSignedV 1.10 ∧
    alPolyVD11h 1.10 + 169 * fSignedV 1.10 < 18.038891 := by
  obtain ⟨hd11_2_lo, hd11_2_hi, hd11_s2_lo, hd11_s2_hi, hd11_1_lo, hd11_1_hi, hd11_2s_lo, hd11_2s_hi, hd11_3_lo, hd11_3_hi, hd11_4_lo, hd11_4_hi, hd11_5_lo, hd11_5_hi⟩ := al_d11h_chord_bounds
  have vd11_2_lo := alSignedV_gt (u := (2 : ℝ) * 1.10) (u_hi := 2.200004) (blo := 0.892931) (tlo := 0.631399) (v_lo := 0.211328)
    (by linarith only [hd11_2_lo]) (by linarith only [hd11_2_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vd11_2_hi := alSignedV_lt (u := (2 : ℝ) * 1.10) (u_lo := 2.199996) (bhi := 0.892944) (thi := 0.631405) (v_hi := 0.211334)
    (by norm_num) (by linarith only [hd11_2_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vd11_s2_lo := alSignedV_gt (u := Real.sqrt 2 * 1.10) (u_hi := 1.555639) (blo := 1.038088) (tlo := 0.734041) (v_lo := 0.233366)
    (by linarith only [hd11_s2_lo]) (by linarith only [hd11_s2_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vd11_s2_hi := alSignedV_lt (u := Real.sqrt 2 * 1.10) (u_lo := 1.555631) (bhi := 1.038103) (thi := 0.734048) (v_hi := 0.233371)
    (by norm_num) (by linarith only [hd11_s2_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vd11_1_lo := alSignedV_gt (u := 2 * Real.sin (π / 11) * 1.10) (u_hi := 0.619816) (blo := 1.499263) (tlo := 1.060141) (v_lo := 0.249992)
    (by linarith only [hd11_1_lo]) (by linarith only [hd11_1_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vd11_1_hi := alSignedV_lt (u := 2 * Real.sin (π / 11) * 1.10) (u_lo := 0.619808) (bhi := 1.499282) (thi := 1.060151) (v_hi := 0.249995)
    (by norm_num) (by linarith only [hd11_1_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vd11_2s_lo := alSignedV_gt (u := 2 * Real.sin (2 * π / 11) * 1.10) (u_hi := 1.189414) (blo := 1.161620) (tlo := 0.821391) (v_lo := 0.243735)
    (by linarith only [hd11_2s_lo]) (by linarith only [hd11_2s_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vd11_2s_hi := alSignedV_lt (u := 2 * Real.sin (2 * π / 11) * 1.10) (u_lo := 1.189405) (bhi := 1.161636) (thi := 0.821399) (v_hi := 0.243739)
    (by norm_num) (by linarith only [hd11_2s_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vd11_3_lo := alSignedV_gt (u := 2 * Real.sin (3 * π / 11) * 1.10) (u_hi := 1.662654) (blo := 1.008960) (tlo := 0.713444) (v_lo := 0.229861)
    (by linarith only [hd11_3_lo]) (by linarith only [hd11_3_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vd11_3_hi := alSignedV_lt (u := 2 * Real.sin (3 * π / 11) * 1.10) (u_lo := 1.662645) (bhi := 1.008975) (thi := 0.713451) (v_hi := 0.229866)
    (by norm_num) (by linarith only [hd11_3_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vd11_4_lo := alSignedV_gt (u := 2 * Real.sin (4 * π / 11) * 1.10) (u_hi := 2.001194) (blo := 0.930980) (tlo := 0.658304) (v_lo := 0.218231)
    (by linarith only [hd11_4_lo]) (by linarith only [hd11_4_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vd11_4_hi := alSignedV_lt (u := 2 * Real.sin (4 * π / 11) * 1.10) (u_lo := 2.001186) (bhi := 0.930993) (thi := 0.658310) (v_hi := 0.218237)
    (by norm_num) (by linarith only [hd11_4_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vd11_5_lo := alSignedV_gt (u := 2 * Real.sin (5 * π / 11) * 1.10) (u_hi := 2.177611) (blo := 0.896982) (tlo := 0.634264) (v_lo := 0.212102)
    (by linarith only [hd11_5_lo]) (by linarith only [hd11_5_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vd11_5_hi := alSignedV_lt (u := 2 * Real.sin (5 * π / 11) * 1.10) (u_lo := 2.177603) (bhi := 0.896996) (thi := 0.634270) (v_hi := 0.212108)
    (by norm_num) (by linarith only [hd11_5_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold alPolyVD11h
  exact ⟨by linarith only [vd11_2_lo, vd11_s2_lo, vd11_1_lo, vd11_2s_lo, vd11_3_lo, vd11_4_lo, vd11_5_lo], by linarith only [vd11_2_hi, vd11_s2_hi, vd11_1_hi, vd11_2s_hi, vd11_3_hi, vd11_4_hi, vd11_5_hi]⟩

/-- **Complete four-way signed-kernel energy inversion for thirteen classical charges
(`C_{2v}`, `C_{4v}`, `C_{6v}`, `D_{11h}`):**
- Far field (`x = 3`): `{\cal V}_{C_{2v}}(3) < {\cal V}_{C_{4v}}(3) < {\cal V}_{C_{6v}}(3) < {\cal V}_{D_{11h}}(3)`.
- Outer signed well (`x = 1.10`): complete reversal
  `{\cal V}_{D_{11h}}(1.10) < {\cal V}_{C_{6v}}(1.10) < {\cal V}_{C_{4v}}(1.10) < {\cal V}_{C_{2v}}(1.10)`.
- Certifies all six pairwise energy differences at `x = 3` and `x = 1.10` (Section 3 of
  `dst-013aluminium.tex`) and confirms that every minimal chord at the radial minima stays strictly
  outside the outermost time zero `r_{E,0}^{null} / ℓ_E = 0.545772`. -/
theorem aluminium_polyhedra_complete_four_way_reversal :
    alPolyVC2v 3 < alPolyVC4v 3 ∧ alPolyVC4v 3 < alPolyVC6v 3 ∧ alPolyVC6v 3 < alPolyVD11h 3 ∧
    alPolyVD11h 1.10 < alPolyVC6v 1.10 ∧ alPolyVC6v 1.10 < alPolyVC4v 1.10 ∧ alPolyVC4v 1.10 < alPolyVC2v 1.10 ∧
    (-0.0020 : ℝ) < alPolyVC2v 3 - alPolyVC4v 3 ∧ alPolyVC2v 3 - alPolyVC4v 3 < -0.0008 ∧
    (0.00035 : ℝ) < alPolyVC2v 1.10 - alPolyVC4v 1.10 ∧ alPolyVC2v 1.10 - alPolyVC4v 1.10 < 0.0012 ∧
    (-0.0138 : ℝ) < alPolyVC2v 3 - alPolyVC6v 3 ∧ alPolyVC2v 3 - alPolyVC6v 3 < -0.0125 ∧
    (0.0034 : ℝ) < alPolyVC2v 1.10 - alPolyVC6v 1.10 ∧ alPolyVC2v 1.10 - alPolyVC6v 1.10 < 0.0042 ∧
    (-0.0124 : ℝ) < alPolyVC4v 3 - alPolyVC6v 3 ∧ alPolyVC4v 3 - alPolyVC6v 3 < -0.0111 ∧
    (0.0026 : ℝ) < alPolyVC4v 1.10 - alPolyVC6v 1.10 ∧ alPolyVC4v 1.10 - alPolyVC6v 1.10 < 0.0035 ∧
    (-0.2125 : ℝ) < alPolyVC2v 3 - alPolyVD11h 3 ∧ alPolyVC2v 3 - alPolyVD11h 3 < -0.2112 ∧
    (0.0342 : ℝ) < alPolyVC2v 1.10 - alPolyVD11h 1.10 ∧ alPolyVC2v 1.10 - alPolyVD11h 1.10 < 0.0350 ∧
    (-0.2111 : ℝ) < alPolyVC4v 3 - alPolyVD11h 3 ∧ alPolyVC4v 3 - alPolyVD11h 3 < -0.2098 ∧
    (0.0334 : ℝ) < alPolyVC4v 1.10 - alPolyVD11h 1.10 ∧ alPolyVC4v 1.10 - alPolyVD11h 1.10 < 0.0343 ∧
    (-0.1993 : ℝ) < alPolyVC6v 3 - alPolyVD11h 3 ∧ alPolyVC6v 3 - alPolyVD11h 3 < -0.1981 ∧
    (0.0304 : ℝ) < alPolyVC6v 1.10 - alPolyVD11h 1.10 ∧ alPolyVC6v 1.10 - alPolyVD11h 1.10 < 0.0313 ∧
    (0.545773 : ℝ) < Real.sqrt (2 - 2 * alC2vZ1) * 1.10455 ∧
    (0.545773 : ℝ) < Real.sqrt (2 - 2 * (alC4vR1 * alC4vR2 * Real.sqrt 2 / 2 + alC4vH1 * alC4vH2)) * 1.10472 ∧
    (0.545773 : ℝ) < alC6vR2 * 1.10468 ∧
    (0.545773 : ℝ) < 2 * Real.sin (π / 11) * 1.10172 := by
  obtain ⟨f2l, f2h⟩ := al_poly_far_C2v
  obtain ⟨f4l, f4h⟩ := al_poly_far_C4v
  obtain ⟨f6l, f6h⟩ := al_poly_far_C6v
  obtain ⟨fdl, fdh⟩ := al_poly_far_D11h
  obtain ⟨w2l, w2h⟩ := al_poly_well_C2v
  obtain ⟨w4l, w4h⟩ := al_poly_well_C4v
  obtain ⟨w6l, w6h⟩ := al_poly_well_C6v
  obtain ⟨wdl, wdh⟩ := al_poly_well_D11h
  obtain ⟨hc2_lo, _⟩ := al_c2v_chord_bounds
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc4_lo, _⟩ := al_c4v_chord_bounds
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hc6_lo, _⟩ := al_c6v_chord_bounds
  obtain ⟨_, _, _, _, hcd_lo, _⟩ := al_d11h_chord_bounds
  exact ⟨by linarith only [f2h, f4l], by linarith only [f4h, f6l], by linarith only [f6h, fdl],
    by linarith only [wdh, w6l], by linarith only [w6h, w4l], by linarith only [w4h, w2l],
    by linarith only [f2l, f4h], by linarith only [f2h, f4l],
    by linarith only [w2l, w4h], by linarith only [w2h, w4l],
    by linarith only [f2l, f6h], by linarith only [f2h, f6l],
    by linarith only [w2l, w6h], by linarith only [w2h, w6l],
    by linarith only [f4l, f6h], by linarith only [f4h, f6l],
    by linarith only [w4l, w6h], by linarith only [w4h, w6l],
    by linarith only [f2l, fdh], by linarith only [f2h, fdl],
    by linarith only [w2l, wdh], by linarith only [w2h, wdl],
    by linarith only [f4l, fdh], by linarith only [f4h, fdl],
    by linarith only [w4l, wdh], by linarith only [w4h, wdl],
    by linarith only [f6l, fdh], by linarith only [f6h, fdl],
    by linarith only [w6l, wdh], by linarith only [w6h, wdl],
    by linarith only [hc2_lo], by linarith only [hc4_lo],
    by linarith only [hc6_lo], by linarith only [hcd_lo]⟩

/-- **Relativistic kinetic-to-well ceiling at `Z = 13` (Eq. 9 of `dst-013aluminium.tex`):**
`T_rel(ℏ/ℓ_E) / (13 k e² / (4 ℓ_E)) < 4 / (13 α) ∈ (42.16, 42.17)`, while the nonrelativistic
ratio is strictly larger. -/
theorem aluminium_relativistic_kinetic_exclusion {m c hbar_v ke2 lE : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hh : 0 < hbar_v) (hke2 : 0 < ke2) (hlE : 0 < lE) :
    let Trel := Real.sqrt ((hbar_v * c / lE) ^ 2 + (m * c ^ 2) ^ 2) - m * c ^ 2
    let Vwell := 13 * ke2 / (4 * lE)
    let Tnr := (hbar_v / lE) ^ 2 / (2 * m)
    let a0_v := hbar_v ^ 2 / (m * ke2)
    Trel / Vwell < 4 * hbar_v * c / (13 * ke2) ∧
      Tnr / Vwell = 2 * a0_v / (13 * lE) ∧
      42.164 < 4 / (13 * alpha) ∧ 4 / (13 * alpha) < 42.166 := by
  dsimp only
  have hmc : 0 < m * c ^ 2 := by positivity
  have hpc : 0 < hbar_v * c / lE := by positivity
  have hV : 0 < 13 * ke2 / (4 * lE) := by positivity
  have hsqrt : Real.sqrt ((hbar_v * c / lE) ^ 2 + (m * c ^ 2) ^ 2) < hbar_v * c / lE + m * c ^ 2 := by
    rw [Real.sqrt_lt' (by positivity)]; nlinarith
  have hTrel : Real.sqrt ((hbar_v * c / lE) ^ 2 + (m * c ^ 2) ^ 2) - m * c ^ 2 < hbar_v * c / lE := by
    linarith
  refine ⟨?_, ?_, by norm_num [alpha], by norm_num [alpha]⟩
  · rw [div_lt_iff₀ hV]
    have hEq : (4 * hbar_v * c / (13 * ke2)) * (13 * ke2 / (4 * lE)) = hbar_v * c / lE := by
      field_simp [hke2.ne', hlE.ne']
    linarith
  · field_simp [hm.ne', hke2.ne', hlE.ne']; ring

/-- **Relativistic Herbst–Salpeter lower bound (`-5705.30 eV` per electron, `-74.169 keV` for
`N = 13`) and `ℓ_Q` groove depth (`-3.390 × 10²⁷ eV/e`, `-4.406 × 10²⁸ eV` for `N = 13`) at
`Z = 13`:** certifies the >23-order-of-magnitude gap in Section 3 of `dst-013aluminium.tex`. -/
theorem aluminium_herbst_salpeter_and_groove_depth :
    let mc2_eV : ℝ := me * cLight ^ 2 / eCharge
    let eta_hs : ℝ := π * 13 * alpha / 2
    let hs_eV : ℝ := -mc2_eV * (1 - Real.sqrt (1 - eta_hs ^ 2))
    let lQ : ℝ := Real.sqrt (alpha * hbar * (6.67430e-11 : ℝ) / cLight ^ 3)
    let ke2 : ℝ := alpha * hbar * cLight
    let groove_eV : ℝ := -(13 * ke2 / (4 * lQ)) / eCharge
    (-5705.5 : ℝ) < hs_eV ∧ hs_eV < (-5705.1 : ℝ) ∧
      (-74.172 : ℝ) < 13 * hs_eV / 1000 ∧ 13 * hs_eV / 1000 < (-74.166 : ℝ) ∧
      (-3.391e27 : ℝ) < groove_eV ∧ groove_eV < (-3.388e27 : ℝ) ∧
      (-4.409e28 : ℝ) < 13 * groove_eV ∧ 13 * groove_eV < (-4.404e28 : ℝ) := by
  dsimp only
  have hmc2_lo : (510998.94 : ℝ) < me * cLight ^ 2 / eCharge := by norm_num [me, cLight, eCharge]
  have hmc2_hi : me * cLight ^ 2 / eCharge < (510998.96 : ℝ) := by norm_num [me, cLight, eCharge]
  have hpi_lo : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := pi_lt_d6
  have heta_lo : (0.1490142 : ℝ) < π * 13 * alpha / 2 := by dsimp only [alpha]; nlinarith only [hpi_lo]
  have heta_hi : π * 13 * alpha / 2 < (0.1490147 : ℝ) := by dsimp only [alpha]; nlinarith only [hpi_hi]
  have hsq_lo : (0.9888349 : ℝ) < Real.sqrt (1 - (π * 13 * alpha / 2) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith only [heta_lo, heta_hi]
  have hsq_hi : Real.sqrt (1 - (π * 13 * alpha / 2) ^ 2) < (0.9888352 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith only [heta_lo, heta_hi]
  have hlQ_lo : (1.38067e-36 : ℝ) < Real.sqrt (alpha * hbar * (6.67430e-11 : ℝ) / cLight ^ 3) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num [alpha, hbar, cLight]
  have hlQ_hi : Real.sqrt (alpha * hbar * (6.67430e-11 : ℝ) / cLight ^ 3) < (1.38069e-36 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num [alpha, hbar, cLight]
  have hke2_lo : (2.30707e-28 : ℝ) < alpha * hbar * cLight := by norm_num [alpha, hbar, cLight]
  have hke2_hi : alpha * hbar * cLight < (2.30709e-28 : ℝ) := by norm_num [alpha, hbar, cLight]
  have hlQ_pos : 0 < Real.sqrt (alpha * hbar * (6.67430e-11 : ℝ) / cLight ^ 3) :=
    lt_trans (by norm_num) hlQ_lo
  have he_pos : (0 : ℝ) < eCharge := by norm_num [eCharge]
  have hhs_lo : (-5705.5 : ℝ) < -(me * cLight ^ 2 / eCharge) * (1 - Real.sqrt (1 - (π * 13 * alpha / 2) ^ 2)) := by
    nlinarith only [hmc2_hi, hsq_lo]
  have hhs_hi : -(me * cLight ^ 2 / eCharge) * (1 - Real.sqrt (1 - (π * 13 * alpha / 2) ^ 2)) < (-5705.1 : ℝ) := by
    nlinarith only [hmc2_lo, hsq_hi]
  have hg_lo : (-3.391e27 : ℝ) < -(13 * (alpha * hbar * cLight) /
      (4 * Real.sqrt (alpha * hbar * (6.67430e-11 : ℝ) / cLight ^ 3))) / eCharge := by
    rw [lt_div_iff₀ he_pos]
    have hpos : (13 * (alpha * hbar * cLight) /
        (4 * Real.sqrt (alpha * hbar * (6.67430e-11 : ℝ) / cLight ^ 3))) < 3.391e27 * eCharge := by
      rw [div_lt_iff₀ (by positivity)]
      dsimp only [eCharge]; nlinarith only [hke2_hi, hlQ_lo]
    linarith
  have hg_hi : -(13 * (alpha * hbar * cLight) /
      (4 * Real.sqrt (alpha * hbar * (6.67430e-11 : ℝ) / cLight ^ 3))) / eCharge < (-3.388e27 : ℝ) := by
    rw [div_lt_iff₀ he_pos]
    have hpos : 3.388e27 * eCharge < (13 * (alpha * hbar * cLight) /
        (4 * Real.sqrt (alpha * hbar * (6.67430e-11 : ℝ) / cLight ^ 3))) := by
      rw [lt_div_iff₀ (by positivity)]
      dsimp only [eCharge]; nlinarith only [hke2_lo, hlQ_hi]
    linarith
  exact ⟨hhs_lo, hhs_hi, by linarith only [hhs_lo], by linarith only [hhs_hi],
    hg_lo, hg_hi, by linarith only [hg_lo], by linarith only [hg_hi]⟩

/-! ### 3. Al XIII (`²⁷Al¹²⁺`) exact Dirac spectrum, Lyman-α doublet, and `²⁷Al–²⁶Al` isotope shift -/

/-- Exact reduced-mass point-Coulomb Dirac binding energy formula (Eq. 14 of `dst-013aluminium.tex`)
in eV for `Z = 13` at reduced-mass factor `η`. -/
noncomputable def alDiracBind (η : ℝ) (n : ℕ) (j : ℝ) : ℝ :=
  (me * η * cLight ^ 2 / eCharge) *
    (1 - 1 / Real.sqrt (1 + (13 * alpha / ((n : ℝ) - j - 1 / 2 +
      Real.sqrt ((j + 1 / 2) ^ 2 - (13 * alpha) ^ 2))) ^ 2))

/-- Quantitative `²⁷Al¹²⁺` spectroscopic brackets:
- ground Bohr radius `4.07068 pm`, nonrelativistic `1s` energy `-2299.31538 eV`;
- normal-mass `1s` isotope shift `+1.790 meV` (`²⁷Al - ²⁶Al`);
- reduced-mass Dirac bindings `B_{1,1/2}^D = 2304.511946 eV` (`+0.37159 eV` above NIST
  `2304.140359 eV`), `B_{2,1/2}^D = 576.45314 eV`, `B_{2,3/2}^D = 575.15253 eV`,
  `2p` fine-structure splitting `1.30061 eV`;
- Lyman-α wavelengths `0.71694 nm` (`2p_{3/2} → 1s_{1/2}`) and `0.71748 nm` (`2p_{1/2} → 1s_{1/2}`),
  statistically weighted centroid `0.71712 nm`. -/
theorem aluminium_ion_dirac_exact_brackets :
    let a_Al12p_pm : ℝ := (a0 * 1e12 / 13) / alEta27
    let E1s_nr : ℝ := -169 * alRy27
    let is27_26_meV : ℝ := 169 * (alRy27 - alRy26) * 1000
    let B1s : ℝ := alDiracBind alEta27 1 (1 / 2)
    let B2p12 : ℝ := alDiracBind alEta27 2 (1 / 2)
    let B2p32 : ℝ := alDiracBind alEta27 2 (3 / 2)
    let lam_32 : ℝ := hcNm / (B1s - B2p32)
    let lam_12 : ℝ := hcNm / (B1s - B2p12)
    let lam_wt : ℝ := (2 * lam_32 + lam_12) / 3
    4.07067 < a_Al12p_pm ∧ a_Al12p_pm < 4.07069 ∧
      -2299.3155 < E1s_nr ∧ E1s_nr < -2299.3152 ∧
      1.789 < is27_26_meV ∧ is27_26_meV < 1.791 ∧
      2304.5116 < B1s ∧ B1s < 2304.5123 ∧
      0.3712 < B1s - 2304.140359 ∧ B1s - 2304.140359 < 0.3720 ∧
      576.4529 < B2p12 ∧ B2p12 < 576.4534 ∧
      575.1523 < B2p32 ∧ B2p32 < 575.1528 ∧
      1.3004 < B2p12 - B2p32 ∧ B2p12 - B2p32 < 1.3008 ∧
      0.71693 < lam_32 ∧ lam_32 < 0.71695 ∧
      0.71747 < lam_12 ∧ lam_12 < 0.71749 ∧
      0.71711 < lam_wt ∧ lam_wt < 0.71713 := by
  dsimp only
  have hmc2_27_lo : (510988.55 : ℝ) < me * alEta27 * cLight ^ 2 / eCharge := by
    norm_num [me, alEta27, alM27, alTotalBindEv, cLight, eCharge, uAmu]
  have hmc2_27_hi : me * alEta27 * cLight ^ 2 / eCharge < (510988.57 : ℝ) := by
    norm_num [me, alEta27, alM27, alTotalBindEv, cLight, eCharge, uAmu]
  have hza2_lo : (0.0089994788 : ℝ) < (13 * alpha) ^ 2 := by norm_num [alpha]
  have hza2_hi : (13 * alpha) ^ 2 < (0.0089994790 : ℝ) := by norm_num [alpha]
  have hg1_lo : (0.9954900907 : ℝ) < Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (13 * alpha) ^ 2) := by
    rw [lt_sqrt (by norm_num)]; linarith only [hza2_hi]
  have hg1_hi : Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (13 * alpha) ^ 2) < (0.9954900911 : ℝ) := by
    rw [sqrt_lt' (by norm_num)]; linarith only [hza2_lo]
  have hg2_lo : (1.9977488632 : ℝ) < Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (13 * alpha) ^ 2) := by
    rw [lt_sqrt (by norm_num)]; linarith only [hza2_hi]
  have hg2_hi : Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (13 * alpha) ^ 2) < (1.9977488635 : ℝ) := by
    rw [sqrt_lt' (by norm_num)]; linarith only [hza2_lo]
  have h1s_id : alDiracBind alEta27 1 (1 / 2) =
      (me * alEta27 * cLight ^ 2 / eCharge) * (1 - Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (13 * alpha) ^ 2)) := by
    unfold alDiracBind
    set g1 := Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (13 * alpha) ^ 2)
    have hg1_pos : 0 < g1 := lt_trans (by norm_num) hg1_lo
    have hg1_sq : g1 ^ 2 = 1 - (13 * alpha) ^ 2 := by
      dsimp [g1]; rw [Real.sq_sqrt (by linarith only [hza2_hi])]; ring
    have hdenom : (1 : ℝ) - 1 / 2 - 1 / 2 + g1 = g1 := by ring
    have hrad : 1 + (13 * alpha / g1) ^ 2 = (1 / g1) ^ 2 := by
      field_simp [hg1_pos.ne']; linarith only [hg1_sq]
    have hsq : Real.sqrt (1 + (13 * alpha / g1) ^ 2) = 1 / g1 := by
      rw [hrad, Real.sqrt_sq (by positivity)]
    have hsimp : 1 / (1 / g1) = g1 := by field_simp [hg1_pos.ne']
    simp only [Nat.cast_one]; rw [hdenom, hsq, hsimp]
  have hB1s_lo : (2304.5116 : ℝ) < alDiracBind alEta27 1 (1 / 2) := by
    rw [h1s_id]; nlinarith only [hmc2_27_lo, hg1_hi]
  have hB1s_hi : alDiracBind alEta27 1 (1 / 2) < (2304.5123 : ℝ) := by
    rw [h1s_id]; nlinarith only [hmc2_27_hi, hg1_lo]
  have h2p12_id : alDiracBind alEta27 2 (1 / 2) =
      (me * alEta27 * cLight ^ 2 / eCharge) *
        (1 - Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (13 * alpha) ^ 2)) / 2)) := by
    unfold alDiracBind
    set g1 := Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (13 * alpha) ^ 2)
    have hg1_pos : 0 < 1 + g1 := by linarith only [hg1_lo]
    have hg1_sq : g1 ^ 2 = 1 - (13 * alpha) ^ 2 := by
      dsimp [g1]; rw [Real.sq_sqrt (by linarith only [hza2_hi])]; ring
    have hdenom : (2 : ℝ) - 1 / 2 - 1 / 2 + g1 = 1 + g1 := by ring
    have hrad : 1 + (13 * alpha / (1 + g1)) ^ 2 = 2 / (1 + g1) := by
      field_simp [hg1_pos.ne']; nlinarith only [hg1_sq]
    have hinv : 1 / Real.sqrt (2 / (1 + g1)) = Real.sqrt ((1 + g1) / 2) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_div hg1_pos.le]
      have h2ne : Real.sqrt 2 ≠ 0 := by positivity
      have hgne : Real.sqrt (1 + g1) ≠ 0 := by positivity
      field_simp [h2ne, hgne]
    simp only [Nat.cast_ofNat]; rw [hdenom, hrad, hinv]
  have hs2p12_lo : (0.9988718862 : ℝ) <
      Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (13 * alpha) ^ 2)) / 2) := by
    rw [lt_sqrt (by norm_num)]; linarith only [hg1_lo]
  have hs2p12_hi : Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (13 * alpha) ^ 2)) / 2) <
      (0.9988718866 : ℝ) := by
    rw [sqrt_lt' (by norm_num)]; linarith only [hg1_hi]
  have hB2p12_lo : (576.4529 : ℝ) < alDiracBind alEta27 2 (1 / 2) := by
    rw [h2p12_id]; nlinarith only [hmc2_27_lo, hs2p12_hi]
  have hB2p12_hi : alDiracBind alEta27 2 (1 / 2) < (576.4534 : ℝ) := by
    rw [h2p12_id]; nlinarith only [hmc2_27_hi, hs2p12_lo]
  have h2p32_id : alDiracBind alEta27 2 (3 / 2) =
      (me * alEta27 * cLight ^ 2 / eCharge) *
        (1 - Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (13 * alpha) ^ 2) / 2) := by
    unfold alDiracBind
    set g2 := Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (13 * alpha) ^ 2)
    have hg2_pos : 0 < g2 := lt_trans (by norm_num) hg2_lo
    have hg2_sq : g2 ^ 2 = 4 - (13 * alpha) ^ 2 := by
      dsimp [g2]; rw [Real.sq_sqrt (by linarith only [hza2_hi])]; ring
    have hdenom : (2 : ℝ) - 3 / 2 - 1 / 2 + g2 = g2 := by ring
    have hrad : 1 + (13 * alpha / g2) ^ 2 = (2 / g2) ^ 2 := by
      field_simp [hg2_pos.ne']; linarith only [hg2_sq]
    have hsq : Real.sqrt (1 + (13 * alpha / g2) ^ 2) = 2 / g2 := by
      rw [hrad, Real.sqrt_sq (by positivity)]
    have hsimp : 1 / (2 / g2) = g2 / 2 := by field_simp [hg2_pos.ne']
    simp only [Nat.cast_ofNat]; rw [hdenom, hsq, hsimp]
  have hB2p32_lo : (575.1523 : ℝ) < alDiracBind alEta27 2 (3 / 2) := by
    rw [h2p32_id]; nlinarith only [hmc2_27_lo, hg2_hi]
  have hB2p32_hi : alDiracBind alEta27 2 (3 / 2) < (575.1528 : ℝ) := by
    rw [h2p32_id]; nlinarith only [hmc2_27_hi, hg2_lo]
  have hfs_lo : (1.3004 : ℝ) < alDiracBind alEta27 2 (1 / 2) - alDiracBind alEta27 2 (3 / 2) := by
    rw [h2p12_id, h2p32_id]
    have hgap : (0.0000025449 : ℝ) <
        Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (13 * alpha) ^ 2) / 2 -
        Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (13 * alpha) ^ 2)) / 2) := by
      linarith only [hs2p12_hi, hg2_lo]
    have hfac :
        (me * alEta27 * cLight ^ 2 / eCharge) *
          (1 - Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (13 * alpha) ^ 2)) / 2)) -
        (me * alEta27 * cLight ^ 2 / eCharge) *
          (1 - Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (13 * alpha) ^ 2) / 2) =
        (me * alEta27 * cLight ^ 2 / eCharge) *
          (Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (13 * alpha) ^ 2) / 2 -
           Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (13 * alpha) ^ 2)) / 2)) := by ring
    rw [hfac]; nlinarith only [hmc2_27_lo, hgap]
  have hfs_hi : alDiracBind alEta27 2 (1 / 2) - alDiracBind alEta27 2 (3 / 2) < (1.3008 : ℝ) := by
    rw [h2p12_id, h2p32_id]
    have hgap :
        Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (13 * alpha) ^ 2) / 2 -
        Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (13 * alpha) ^ 2)) / 2) <
        (0.0000025456 : ℝ) := by
      linarith only [hs2p12_lo, hg2_hi]
    have hfac :
        (me * alEta27 * cLight ^ 2 / eCharge) *
          (1 - Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (13 * alpha) ^ 2)) / 2)) -
        (me * alEta27 * cLight ^ 2 / eCharge) *
          (1 - Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (13 * alpha) ^ 2) / 2) =
        (me * alEta27 * cLight ^ 2 / eCharge) *
          (Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (13 * alpha) ^ 2) / 2 -
           Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (13 * alpha) ^ 2)) / 2)) := by ring
    rw [hfac]; nlinarith only [hmc2_27_hi, hgap]
  have hhc_lo : (1239.8419 : ℝ) < hcNm := by norm_num [hcNm, hPlanck, cLight, eCharge]
  have hhc_hi : hcNm < (1239.8420 : ℝ) := by norm_num [hcNm, hPlanck, cLight, eCharge]
  have hd32_lo : (1729.358 : ℝ) < alDiracBind alEta27 1 (1 / 2) - alDiracBind alEta27 2 (3 / 2) := by
    linarith only [hB1s_lo, hB2p32_hi]
  have hd32_hi : alDiracBind alEta27 1 (1 / 2) - alDiracBind alEta27 2 (3 / 2) < (1729.361 : ℝ) := by
    linarith only [hB1s_hi, hB2p32_lo]
  have hd12_lo : (1728.058 : ℝ) < alDiracBind alEta27 1 (1 / 2) - alDiracBind alEta27 2 (1 / 2) := by
    linarith only [hB1s_lo, hB2p12_hi]
  have hd12_hi : alDiracBind alEta27 1 (1 / 2) - alDiracBind alEta27 2 (1 / 2) < (1728.060 : ℝ) := by
    linarith only [hB1s_hi, hB2p12_lo]
  have hlam32_lo : (0.71693 : ℝ) < hcNm / (alDiracBind alEta27 1 (1 / 2) - alDiracBind alEta27 2 (3 / 2)) := by
    rw [lt_div_iff₀ (by linarith only [hd32_lo])]; nlinarith only [hhc_lo, hd32_hi]
  have hlam32_hi : hcNm / (alDiracBind alEta27 1 (1 / 2) - alDiracBind alEta27 2 (3 / 2)) < (0.71695 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hd32_lo])]; nlinarith only [hhc_hi, hd32_lo]
  have hlam12_lo : (0.71747 : ℝ) < hcNm / (alDiracBind alEta27 1 (1 / 2) - alDiracBind alEta27 2 (1 / 2)) := by
    rw [lt_div_iff₀ (by linarith only [hd12_lo])]; nlinarith only [hhc_lo, hd12_hi]
  have hlam12_hi : hcNm / (alDiracBind alEta27 1 (1 / 2) - alDiracBind alEta27 2 (1 / 2)) < (0.71749 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hd12_lo])]; nlinarith only [hhc_hi, hd12_lo]
  exact ⟨by norm_num [a0, hbar, me, cLight, alpha, alEta27, alM27, alTotalBindEv, eCharge, uAmu],
    by norm_num [a0, hbar, me, cLight, alpha, alEta27, alM27, alTotalBindEv, eCharge, uAmu],
    by obtain ⟨_, hRy_hi⟩ := alRy27_bounds; linarith,
    by obtain ⟨hRy_lo, _⟩ := alRy27_bounds; linarith,
    by norm_num [alRy27, alRy26, rydberg, hartree, alEta27, alEta26, alM27, alM26, alTotalBindEv,
      me, cLight, alpha, eCharge, uAmu],
    by norm_num [alRy27, alRy26, rydberg, hartree, alEta27, alEta26, alM27, alM26, alTotalBindEv,
      me, cLight, alpha, eCharge, uAmu],
    hB1s_lo, hB1s_hi, by linarith only [hB1s_lo], by linarith only [hB1s_hi],
    hB2p12_lo, hB2p12_hi, hB2p32_lo, hB2p32_hi, hfs_lo, hfs_hi,
    hlam32_lo, hlam32_hi, hlam12_lo, hlam12_hi,
    by linarith only [hlam32_lo, hlam12_lo], by linarith only [hlam32_hi, hlam12_hi]⟩

/-! ### 4. Fourteen/fifteen-body center-of-mass separation and thirteen-stage Curie sequence -/

/-- Exact fourteen-body (`Z = 13`, `N = 13`, `C(13, 2) = 78` mass-polarization pairs) center-of-mass
kinetic-energy separation for neutral aluminium. -/
theorem aluminium_fourteen_body_cm_kinetic {M m : ℝ} (hM : 0 < M) (hm : 0 < m)
    (P : Fin 3 → ℝ) (p : Fin 13 → Fin 3 → ℝ) :
    Nat.choose 13 2 = 78 ∧
      (let Mtot := M + (13 : ℝ) * m
       let μ := m * M / (m + M)
       let pR : Fin 3 → ℝ := fun k => (M / Mtot) * P k - ∑ i : Fin 13, p i k
       let px : Fin 13 → Fin 3 → ℝ := fun i k => (m / Mtot) * P k + p i k
       (∑ k : Fin 3, pR k ^ 2) / (2 * M) +
         (∑ i : Fin 13, ∑ k : Fin 3, px i k ^ 2) / (2 * m) =
       (∑ k : Fin 3, P k ^ 2) / (2 * Mtot) +
         (∑ i : Fin 13, ∑ k : Fin 3, p i k ^ 2) / (2 * μ) +
         (∑ i : Fin 13, ∑ j : Fin 13, if i < j then ∑ k : Fin 3, p i k * p j k else 0) / M) := by
  exact ⟨by decide, by simpa using fluorine_n_body_cm_kinetic (N := 13) hM hm P p⟩

/-- Exact fifteen-body (`Z = 13`, `N = 14`, `C(14, 2) = 91` mass-polarization pairs) center-of-mass
kinetic-energy separation for the bound aluminium negative ion `Al⁻`. -/
theorem aluminium_anion_fifteen_body_cm_kinetic {M m : ℝ} (hM : 0 < M) (hm : 0 < m)
    (P : Fin 3 → ℝ) (p : Fin 14 → Fin 3 → ℝ) :
    Nat.choose 14 2 = 91 ∧
      (let Mtot := M + (14 : ℝ) * m
       let μ := m * M / (m + M)
       let pR : Fin 3 → ℝ := fun k => (M / Mtot) * P k - ∑ i : Fin 14, p i k
       let px : Fin 14 → Fin 3 → ℝ := fun i k => (m / Mtot) * P k + p i k
       (∑ k : Fin 3, pR k ^ 2) / (2 * M) +
         (∑ i : Fin 14, ∑ k : Fin 3, px i k ^ 2) / (2 * m) =
       (∑ k : Fin 3, P k ^ 2) / (2 * Mtot) +
         (∑ i : Fin 14, ∑ k : Fin 3, p i k ^ 2) / (2 * μ) +
         (∑ i : Fin 14, ∑ j : Fin 14, if i < j then ∑ k : Fin 3, p i k * p j k else 0) / M) := by
  exact ⟨by decide, by simpa using fluorine_n_body_cm_kinetic (N := 14) hM hm P p⟩

/-- Exact thirteen-stage squared electronic Curie moment sequence
`(3, 0, 3, 0, 1/3, 0, 15, 27/2, 20/3, 0, 3, 0, 1/3)` from `Al¹²⁺ (1s ²S_{1/2})` through
closed-core `Al³⁺ (2p⁶ ¹S₀)`, paramagnetic `Al²⁺ ([Ne] 3s ²S_{1/2})`, and diamagnetic
`Al⁺ ([Ne] 3s² ¹S₀)` to spin–orbit paramagnetic neutral `Al ([Ne] 3s² 3p ²P°_{1/2})`. -/
theorem aluminium_thirteen_stage_curie_sequence :
    (landeG 0 (1 / 2) (1 / 2)) ^ 2 * ((1 / 2 : ℚ) * (3 / 2)) = 3 ∧
      (0 : ℚ) = 0 ∧
      (landeG 0 (1 / 2) (1 / 2)) ^ 2 * ((1 / 2 : ℚ) * (3 / 2)) = 3 ∧
      (0 : ℚ) = 0 ∧
      (landeG 1 (1 / 2) (1 / 2)) ^ 2 * ((1 / 2 : ℚ) * (3 / 2)) = 1 / 3 ∧
      (0 : ℚ) = 0 ∧
      (landeG 0 (3 / 2) (3 / 2)) ^ 2 * ((3 / 2 : ℚ) * (5 / 2)) = 15 ∧
      (landeG 1 1 2) ^ 2 * ((2 : ℚ) * 3) = 27 / 2 ∧
      (landeG 1 (1 / 2) (3 / 2)) ^ 2 * ((3 / 2 : ℚ) * (5 / 2)) = 20 / 3 ∧
      (0 : ℚ) = 0 ∧
      (landeG 0 (1 / 2) (1 / 2)) ^ 2 * ((1 / 2 : ℚ) * (3 / 2)) = 3 ∧
      (0 : ℚ) = 0 ∧
      (landeG 1 (1 / 2) (1 / 2)) ^ 2 * ((1 / 2 : ℚ) * (3 / 2)) = 1 / 3 := by
  have h := magnesium_twelve_stage_curie_sequence
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2, h.2.2.2.2.1⟩

end DoubleSpacetimeTheory
