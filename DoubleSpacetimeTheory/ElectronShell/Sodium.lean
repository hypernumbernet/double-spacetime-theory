import DoubleSpacetimeTheory.ElectronShell.Neon

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# The sodium atom in DST: canonical CODATA constants, Na XI scale bounds,
# non-perturbative ground-state lower bound, three eleven-charge geometries
# with complete three-way signed-kernel reversal, twelve/thirteen-body recoil,
# exact Dirac spectrum, and eleven-stage Landé algebra

This module provides the foundational theorems of `papers/atoms/dst-011sodium.tex` inside
double spacetime theory (DST), using the canonical CODATA 2018 identifiers from `Codata.lean`:

1. **Canonical monoisotopic `²³Na` bare nuclear mass and reduced-mass factors (`η₂₃`, `Ha₂₃`).**
2. **Na XI (`Z = 11`) spectroscopic scale bounds and non-perturbative lower bound.**
   The leading short-range signed shift scales as `Z³ = 1331` over hydrogen and `1331/1000 = 1.331`
   over `Ne⁹⁺`, with `1s : 2s : 2p = 24 : 3 : 1` and no common Rydberg rescaling. Independently of
   the weak-field expansion, the Temple spectral-variance bound yields `> 72.15 eV` at `ℓ_C` and
   `> 0.6228 eV` at `r_cl`, both strictly exceeding the `+0.20774 eV` Dirac-to-NIST residual.
3. **Three classical (`ℏ → 0`) eleven-charge spherical geometries (`C_{2v}` Thomson minimizer,
   `C_{5v}` capped pentagonal antiprism, `D_{9h}` nonagonal bipyramid):**
   - Exact pair counts `C(11, 2) = 55` and strict far-field Coulomb ordering
     `C_far(C_{2v}) < C_far(C_{5v}) < C_far(D_{9h}) < 11`.
   - Complete three-way ordering inversion in the outer signed potential well:
     `{\cal V}_{C2v}(3) < {\cal V}_{C5v}(3) < {\cal V}_{D9h}(3)` reverses strictly to
     `{\cal V}_{D9h}(1.12) < {\cal V}_{C5v}(1.12) < {\cal V}_{C2v}(1.12)`, while all chords at the
     radial minima stay strictly outside the outermost time zero `r_{E,0}^{null}`.
   - Relativistic kinetic ceiling `4 / (11 α) ∈ (49.83, 49.84)`, Herbst–Salpeter lower bound
     `-4078.33 eV` per electron (`-44.862 keV` for `N = 11`), and `ℓ_Q` groove depth
     `-2.868 × 10²⁷ eV` per electron (`-3.155 × 10²⁸ eV` for eleven electrons).
4. **Na XI (`²³Na¹⁰⁺`) exact point-Coulomb Dirac bindings (`1s_{1/2}`, `2p_{1/2}`, `2p_{3/2}`),
   `2p` fine-structure splitting (`0.66565 eV`), and Lyman-α doublet (`1.00215`, `1.00269 nm`).**
5. **Exact twelve-body (`N = 11`, `55` pairs) and thirteen-body (`N = 12`, `66` pairs for `Na⁻`)
   center-of-mass separation, and the eleven-stage electronic Curie moment sequence
   `(3, 0, 3, 0, 1/3, 0, 15, 27/2, 20/3, 0, 3)`.**
-/

open Real Filter Topology Matrix

namespace DoubleSpacetimeTheory

/-! ### 0. Canonical `²³Na` nuclear mass and reduced-mass factors -/

/-- Total NIST electronic binding energy of neutral sodium `∑_{j=1}^{11} I_j = 4419.96892 eV`. -/
noncomputable abbrev naTotalBindEv : ℝ := 4419.96892

/-- Bare nuclear mass of monoisotopic `²³Na` in kg
(`22.9897692820 u - 11 m_e + 4419.96892 eV/c²`). -/
noncomputable abbrev naM23 : ℝ :=
  22.9897692820 * uAmu - 11 * me + naTotalBindEv * eCharge / cLight ^ 2

noncomputable abbrev naEta23 : ℝ := 1 / (1 + me / naM23)
noncomputable abbrev naHa23 : ℝ := hartree * naEta23
noncomputable abbrev naRy23 : ℝ := rydberg * naEta23

lemma naMassRatio_bounds :
    (41896.79 : ℝ) < naM23 / me ∧ naM23 / me < 41896.80 ∧
      (0.99997613 : ℝ) < naEta23 ∧ naEta23 < 0.99997614 := by
  norm_num [naM23, naEta23, naTotalBindEv, uAmu, me, eCharge, cLight]

lemma naHa23_bounds : (27.210736 : ℝ) < naHa23 ∧ naHa23 < 27.210738 := by
  norm_num [naHa23, hartree, naEta23, naM23, naTotalBindEv, me, cLight, alpha, eCharge, uAmu]

lemma naRy23_bounds : (13.605368 : ℝ) < naRy23 ∧ naRy23 < 13.605369 := by
  norm_num [naRy23, rydberg, hartree, naEta23, naM23, naTotalBindEv, me, cLight, alpha, eCharge, uAmu]

/-- Wavelength bracket `lam_lo < hcNm / (dE * naHa23) < lam_hi` from `0 < dE_lo < dE < dE_hi`. -/
lemma naWavelength_bounds {dE dE_lo dE_hi lam_lo lam_hi : ℝ}
    (hpos : 0 < dE_lo) (hlo : dE_lo < dE) (hhi : dE < dE_hi)
    (hlam_lo : 0 ≤ lam_lo)
    (h1 : lam_lo * (dE_hi * 27.210738) < 1239.84)
    (h2 : 1239.85 < lam_hi * (dE_lo * 27.210736)) :
    lam_lo < hcNm / (dE * naHa23) ∧ hcNm / (dE * naHa23) < lam_hi :=
  wavelength_bounds (ha := naHa23) (hc := hcNm) naHa23_bounds hcNm_bounds
    hpos hlo hhi hlam_lo h1 h2 (by norm_num) (by norm_num)

/-! ### 1. Na XI (`Z = 11`) spectroscopic scale bounds and non-perturbative ground-state bound -/

/-- At nuclear charge `Z = 11`, the first-order signed shifts of `α³ m_e c²` stand in the exact
ratios `24 : 3 : 1`, amplified by `11³ = 1331` over hydrogen and `1331 / 1000 = 1.331` over
`Ne⁹⁺`. -/
theorem sodium_ion_shift_coefficients :
    ionShiftStatement (11 : ℚ) ∧
      (11 : ℚ) ^ 3 = 1331 ∧
      (11 : ℚ) ^ 3 / 10 ^ 3 = 1331 / 1000 := by
  exact ⟨ionShiftRatios (11 : ℚ) (by norm_num), by norm_num, by norm_num⟩

/-- No common rescaling `1 + ε` of the Rydberg energy can simultaneously absorb the
`(n, ℓ)`-dependent first-order signed shift of `Na¹⁰⁺` across `(2s, 2p)`. -/
theorem sodium_ion_no_common_rescaling {lam ε : ℝ} (hlam : lam ≠ 0) :
    ¬ (-(121 : ℝ) * (1 + ε) = -121 + 10648 * lam ∧
       -(121 / 4 : ℝ) * (1 + ε) = -(121 / 4) + 1331 * lam ∧
       -(121 / 4 : ℝ) * (1 + ε) = -(121 / 4) + (1331 / 3 : ℝ) * lam) := by
  rintro ⟨_, h2s, h2p⟩
  exact hlam (by linarith)

/-- Quantitative `²³Na¹⁰⁺` leading signed-channel shifts at `ℓ_C`, `r_cl`, and `ℓ_Q`
(matching Table 1 of `dst-011sodium.tex`). Note that `ℓ_E / a_μ = η₂₃ (ℓ_E / a₀)`. -/
theorem sodium_ion_scale_exclusion_brackets :
    let dE1s_lC : ℝ := 8 * 1331 * naRy23 * (alpha * naEta23)
    let dE2s2p_lC : ℝ := (2 / 3 : ℝ) * 1331 * naRy23 * (alpha * naEta23)
    let dE1s_rcl : ℝ := 8 * 1331 * naRy23 * (alpha ^ 2 * naEta23)
    let dE2s2p_rcl : ℝ := (2 / 3 : ℝ) * 1331 * naRy23 * (alpha ^ 2 * naEta23)
    let dE1s_lQ : ℝ := 8 * 1331 * naRy23 * (2.609104e-26 * naEta23)
    let dE2s2p_lQ : ℝ := (2 / 3 : ℝ) * 1331 * naRy23 * (2.609104e-26 * naEta23)
    1057.13 < dE1s_lC ∧ dE1s_lC < 1057.15 ∧
      88.094 < dE2s2p_lC ∧ dE2s2p_lC < 88.096 ∧
      7.7142 < dE1s_rcl ∧ dE1s_rcl < 7.7145 ∧
      0.64285 < dE2s2p_rcl ∧ dE2s2p_rcl < 0.64287 ∧
      3.779e-21 < dE1s_lQ ∧ dE1s_lQ < 3.781e-21 ∧
      3.149e-22 < dE2s2p_lQ ∧ dE2s2p_lQ < 3.151e-22 := by
  norm_num [naRy23, rydberg, hartree, naEta23, naM23, naTotalBindEv, me, cLight, alpha, eCharge, uAmu]

/-- Non-perturbative `²³Na¹⁰⁺` Temple spectral-variance ground-state lower bounds at `ℓ_C`
(`72.15 eV`, `p w = 0.05191 < 3/4`) and `r_cl` (`0.6229 eV`, `p w = 3.79 × 10⁻⁴ < 3/4`), both
strictly exceeding the `+0.20774 eV` difference between the reduced-mass Dirac binding energy and
the evaluated NIST reference. -/
theorem sodium_nonperturbative_exclusion_brackets :
    let B : ℝ := 121 * naRy23
    let p : ℝ := 1 - 5 * Real.exp (-2)
    let wC : ℝ := 22 * naEta23 * alpha
    let wr : ℝ := 22 * naEta23 * alpha ^ 2
    let lbC : ℝ := B * (p * wC - p * (1 - p) * wC ^ 2 / (3 / 4 - p * wC))
    let lbr : ℝ := B * (p * wr - p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr))
    0.32332 < p ∧ p < 0.32333 ∧
      0.05190 < p * wC ∧ p * wC < 0.05191 ∧
      3.78e-4 < p * wr ∧ p * wr < 3.79e-4 ∧
      72.14 < lbC ∧ lbC < 72.16 ∧
      0.6228 < lbr ∧ lbr < 0.6230 ∧
      0.20774 < lbr := by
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
  obtain ⟨hRy_lo, hRy_hi⟩ := naRy23_bounds
  obtain ⟨_, _, hEta_lo, hEta_hi⟩ := naMassRatio_bounds
  set B : ℝ := 121 * naRy23
  have hB_lo : (1646.2495 : ℝ) < B := by dsimp [B]; nlinarith only [hRy_lo]
  have hB_hi : B < (1646.2497 : ℝ) := by dsimp [B]; nlinarith only [hRy_hi]
  set wC : ℝ := 22 * naEta23 * alpha
  have hwC_lo : (0.160537 : ℝ) < wC := by dsimp [wC, alpha]; nlinarith only [hEta_lo]
  have hwC_hi : wC < (0.160539 : ℝ) := by dsimp [wC, alpha]; nlinarith only [hEta_hi]
  set wr : ℝ := 22 * naEta23 * alpha ^ 2
  have hwr_lo : (0.00117149 : ℝ) < wr := by dsimp [wr, alpha]; nlinarith only [hEta_lo]
  have hwr_hi : wr < (0.00117151 : ℝ) := by dsimp [wr, alpha]; nlinarith only [hEta_hi]
  have hpwC_lo : (0.051904 : ℝ) < p * wC := by nlinarith only [hp_lo, hwC_lo]
  have hpwC_hi : p * wC < (0.051907 : ℝ) := by nlinarith only [hp_hi, hwC_hi]
  have hdenC_lo : (0.69809 : ℝ) < 3 / 4 - p * wC := by linarith only [hpwC_hi]
  have hdenC_hi : 3 / 4 - p * wC < (0.69810 : ℝ) := by linarith only [hpwC_lo]
  have hdenC_pos : (0 : ℝ) < 3 / 4 - p * wC := lt_trans (by norm_num) hdenC_lo
  have hnumC_lo : (0.005638 : ℝ) < p * (1 - p) * wC ^ 2 := by
    have hw2_lo : (0.025772 : ℝ) < wC ^ 2 := by nlinarith only [hwC_lo]
    nlinarith only [hp1p_lo, hw2_lo]
  have hnumC_hi : p * (1 - p) * wC ^ 2 < (0.005639 : ℝ) := by
    have hw2_hi : wC ^ 2 < (0.025773 : ℝ) := by nlinarith only [hwC_lo, hwC_hi]
    nlinarith only [hp1p_hi, hw2_hi]
  have hqC_lo : (0.008076 : ℝ) < p * (1 - p) * wC ^ 2 / (3 / 4 - p * wC) := by
    rw [lt_div_iff₀ hdenC_pos]; nlinarith only [hnumC_lo, hdenC_hi]
  have hqC_hi : p * (1 - p) * wC ^ 2 / (3 / 4 - p * wC) < (0.008078 : ℝ) := by
    rw [div_lt_iff₀ hdenC_pos]; nlinarith only [hnumC_hi, hdenC_lo]
  have hbrC_lo : (0.043826 : ℝ) < p * wC - p * (1 - p) * wC ^ 2 / (3 / 4 - p * wC) := by
    linarith only [hpwC_lo, hqC_hi]
  have hbrC_hi : p * wC - p * (1 - p) * wC ^ 2 / (3 / 4 - p * wC) < (0.043831 : ℝ) := by
    linarith only [hpwC_hi, hqC_lo]
  have hpwr_lo : (3.7876e-4 : ℝ) < p * wr := by nlinarith only [hp_lo, hwr_lo]
  have hpwr_hi : p * wr < (3.7879e-4 : ℝ) := by nlinarith only [hp_hi, hwr_hi]
  have hdenr_lo : (0.74962 : ℝ) < 3 / 4 - p * wr := by linarith only [hpwr_hi]
  have hdenr_hi : 3 / 4 - p * wr < (0.74963 : ℝ) := by linarith only [hpwr_lo]
  have hdenr_pos : (0 : ℝ) < 3 / 4 - p * wr := lt_trans (by norm_num) hdenr_lo
  have hnumr_lo : (3.002e-7 : ℝ) < p * (1 - p) * wr ^ 2 := by
    have hw2_lo : (1.3723e-6 : ℝ) < wr ^ 2 := by nlinarith only [hwr_lo]
    nlinarith only [hp1p_lo, hw2_lo]
  have hnumr_hi : p * (1 - p) * wr ^ 2 < (3.004e-7 : ℝ) := by
    have hw2_hi : wr ^ 2 < (1.3725e-6 : ℝ) := by nlinarith only [hwr_lo, hwr_hi]
    nlinarith only [hp1p_hi, hw2_hi]
  have hqr_lo : (4.004e-7 : ℝ) < p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr) := by
    rw [lt_div_iff₀ hdenr_pos]; nlinarith only [hnumr_lo, hdenr_hi]
  have hqr_hi : p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr) < (4.008e-7 : ℝ) := by
    rw [div_lt_iff₀ hdenr_pos]; nlinarith only [hnumr_hi, hdenr_lo]
  have hbrr_lo : (0.00037835 : ℝ) < p * wr - p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr) := by
    linarith only [hpwr_lo, hqr_hi]
  have hbrr_hi : p * wr - p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr) < (0.00037839 : ℝ) := by
    linarith only [hpwr_hi, hqr_lo]
  have hlbr_lo : (0.6228 : ℝ) < B * (p * wr - p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr)) := by
    nlinarith only [hB_lo, hbrr_lo]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by nlinarith only [hB_lo, hbrC_lo], by nlinarith only [hB_hi, hbrC_hi],
    hlbr_lo, by nlinarith only [hB_hi, hbrr_hi], by linarith⟩

/-! ### 2. Classical eleven-charge polyhedra (`C_{2v}`, `C_{5v}`, `D_{9h}`), three-way signed-kernel
reversal, and `Z = 11` relativistic / Herbst–Salpeter exclusion -/

noncomputable def naC2vZ1 : ℝ := 5153071 / 10000000
noncomputable def naC2vZ2 : ℝ := -5526815 / 10000000
noncomputable def naC2vZ3 : ℝ := -8059549 / 10000000
noncomputable def naC2vX4 : ℝ := 4889224 / 10000000
noncomputable def naC2vZ4 : ℝ := 1683597 / 10000000
noncomputable def naC2vR1 : ℝ := Real.sqrt (1 - naC2vZ1 ^ 2)
noncomputable def naC2vR2 : ℝ := Real.sqrt (1 - naC2vZ2 ^ 2)
noncomputable def naC2vR3 : ℝ := Real.sqrt (1 - naC2vZ3 ^ 2)
noncomputable def naC2vY4 : ℝ := Real.sqrt (1 - naC2vX4 ^ 2 - naC2vZ4 ^ 2)

noncomputable def naC5vH1 : ℝ := 3942745 / 10000000
noncomputable def naC5vH2 : ℝ := 5889648 / 10000000
noncomputable def naC5vB1 : ℝ := Real.sqrt (1 - naC5vH1 ^ 2)
noncomputable def naC5vB2 : ℝ := Real.sqrt (1 - naC5vH2 ^ 2)

/-- Exact radical and triple-angle bounds for `sin(π/5), sin(2π/5), cos(π/5), cos(3π/5)` and
`sin(π/9), sin(2π/9), sin(3π/9), sin(4π/9)`. -/
private lemma sodium_poly_trig_bounds :
    (0.5877852 : ℝ) < Real.sin (π / 5) ∧ Real.sin (π / 5) < 0.5877853 ∧
    (0.9510564 : ℝ) < Real.sin (2 * π / 5) ∧ Real.sin (2 * π / 5) < 0.9510567 ∧
    (0.8090169 : ℝ) < Real.cos (π / 5) ∧ Real.cos (π / 5) < 0.8090171 ∧
    (-0.3090171 : ℝ) < Real.cos (3 * π / 5) ∧ Real.cos (3 * π / 5) < -0.3090169 ∧
    (0.342020 : ℝ) < Real.sin (π / 9) ∧ Real.sin (π / 9) < 0.342021 ∧
    (0.642787 : ℝ) < Real.sin (2 * π / 9) ∧ Real.sin (2 * π / 9) < 0.642789 ∧
    (0.866025 : ℝ) < Real.sin (3 * π / 9) ∧ Real.sin (3 * π / 9) < 0.866026 ∧
    (0.984806 : ℝ) < Real.sin (4 * π / 9) ∧ Real.sin (4 * π / 9) < 0.984810 := by
  have h5_lo : (2.2360679 : ℝ) < Real.sqrt 5 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h5_hi : Real.sqrt 5 < (2.2360680 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have h3_lo : (1.7320508 : ℝ) < Real.sqrt 3 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h3_hi : Real.sqrt 3 < (1.7320509 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have hcp5 : Real.cos (π / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  have hcp5_lo : (0.80901697 : ℝ) < Real.cos (π / 5) := by rw [hcp5]; linarith
  have hcp5_hi : Real.cos (π / 5) < (0.80901701 : ℝ) := by rw [hcp5]; linarith
  have hc3p5 : Real.cos (3 * π / 5) = (1 - Real.sqrt 5) / 4 := by
    have h3 : 3 * π / 5 = 3 * (π / 5) := by ring
    rw [h3, Real.cos_three_mul, hcp5]
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith [hs5]
  have hc3p5_lo : (-0.30901701 : ℝ) < Real.cos (3 * π / 5) := by rw [hc3p5]; linarith
  have hc3p5_hi : Real.cos (3 * π / 5) < (-0.30901697 : ℝ) := by rw [hc3p5]; linarith
  have hsp5_nn : 0 ≤ Real.sin (π / 5) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hsp5_sq : Real.sin (π / 5) ^ 2 = 1 - Real.cos (π / 5) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (π / 5)]
  have hsp5_lo : (0.5877852 : ℝ) < Real.sin (π / 5) := by
    nlinarith only [hsp5_nn, hsp5_sq, hcp5_lo, hcp5_hi]
  have hsp5_hi : Real.sin (π / 5) < (0.5877853 : ℝ) := by
    nlinarith only [hsp5_nn, hsp5_sq, hcp5_lo, hcp5_hi]
  have hs2p5_eq : Real.sin (2 * π / 5) = 2 * Real.sin (π / 5) * Real.cos (π / 5) := by
    rw [show 2 * π / 5 = 2 * (π / 5) by ring, Real.sin_two_mul]
  have hs2p5_lo : (0.9510564 : ℝ) < Real.sin (2 * π / 5) := by
    rw [hs2p5_eq]; nlinarith only [hsp5_lo, hcp5_lo]
  have hs2p5_hi : Real.sin (2 * π / 5) < (0.9510567 : ℝ) := by
    rw [hs2p5_eq]; nlinarith only [hsp5_lo, hsp5_hi, hcp5_lo, hcp5_hi]
  have hs3p9 : Real.sin (3 * π / 9) = Real.sqrt 3 / 2 := by
    rw [show 3 * π / 9 = π / 3 by ring, Real.sin_pi_div_three]
  have hsp9_cubic : 3 * Real.sin (π / 9) - 4 * Real.sin (π / 9) ^ 3 = Real.sqrt 3 / 2 := by
    have h := Real.sin_three_mul (π / 9)
    rw [show 3 * (π / 9) = 3 * π / 9 by ring, hs3p9] at h
    linarith
  have hsp9_nn : 0 ≤ Real.sin (π / 9) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hsp9_le_half : Real.sin (π / 9) ≤ 1 / 2 := by
    have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(π / 2) ≤ π / 9)
      (by linarith [Real.pi_pos] : π / 6 ≤ π / 2)
      (by linarith [Real.pi_pos] : π / 9 ≤ π / 6)
    simpa [Real.sin_pi_div_six] using hmono
  have hsp9_lo : (0.3420201 : ℝ) < Real.sin (π / 9) := by
    by_contra h; push Not at h
    have hfac : (0.3420201 - Real.sin (π / 9)) *
        (3 - 4 * (Real.sin (π / 9) ^ 2 + Real.sin (π / 9) * 0.3420201 + 0.3420201 ^ 2)) ≥ 0 := by
      have h1 : 0 ≤ 0.3420201 - Real.sin (π / 9) := by linarith
      have h2 : 0 ≤ 3 - 4 * (Real.sin (π / 9) ^ 2 + Real.sin (π / 9) * 0.3420201 + 0.3420201 ^ 2) := by
        nlinarith only [hsp9_nn, h]
      exact mul_nonneg h1 h2
    have hpoly : 3 * 0.3420201 - 4 * (0.3420201 : ℝ) ^ 3 -
        (3 * Real.sin (π / 9) - 4 * Real.sin (π / 9) ^ 3) =
        (0.3420201 - Real.sin (π / 9)) *
          (3 - 4 * (Real.sin (π / 9) ^ 2 + Real.sin (π / 9) * 0.3420201 + 0.3420201 ^ 2)) := by ring
    linarith [hsp9_cubic, h3_lo]
  have hsp9_hi : Real.sin (π / 9) < (0.3420203 : ℝ) := by
    by_contra h; push Not at h
    have hfac : (Real.sin (π / 9) - 0.3420203) *
        (3 - 4 * (0.3420203 ^ 2 + 0.3420203 * Real.sin (π / 9) + Real.sin (π / 9) ^ 2)) ≥ 0 := by
      have h1 : 0 ≤ Real.sin (π / 9) - 0.3420203 := by linarith
      have h2 : 0 ≤ 3 - 4 * (0.3420203 ^ 2 + 0.3420203 * Real.sin (π / 9) + Real.sin (π / 9) ^ 2) := by
        nlinarith only [hsp9_le_half, h]
      exact mul_nonneg h1 h2
    have hpoly : (3 * Real.sin (π / 9) - 4 * Real.sin (π / 9) ^ 3) -
        (3 * 0.3420203 - 4 * (0.3420203 : ℝ) ^ 3) =
        (Real.sin (π / 9) - 0.3420203) *
          (3 - 4 * (0.3420203 ^ 2 + 0.3420203 * Real.sin (π / 9) + Real.sin (π / 9) ^ 2)) := by ring
    linarith [hsp9_cubic, h3_hi]
  have hcp9_nn : 0 ≤ Real.cos (π / 9) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcp9_sq : Real.cos (π / 9) ^ 2 = 1 - Real.sin (π / 9) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (π / 9)]
  have hcp9_lo : (0.9396925 : ℝ) < Real.cos (π / 9) := by
    nlinarith only [hcp9_nn, hcp9_sq, hsp9_lo, hsp9_hi]
  have hcp9_hi : Real.cos (π / 9) < (0.9396927 : ℝ) := by
    nlinarith only [hcp9_nn, hcp9_sq, hsp9_lo, hsp9_hi]
  have hs2p9_eq : Real.sin (2 * π / 9) = 2 * Real.sin (π / 9) * Real.cos (π / 9) := by
    rw [show 2 * π / 9 = 2 * (π / 9) by ring, Real.sin_two_mul]
  have hs2p9_lo : (0.6427873 : ℝ) < Real.sin (2 * π / 9) := by
    rw [hs2p9_eq]; nlinarith only [hsp9_lo, hcp9_lo]
  have hs2p9_hi : Real.sin (2 * π / 9) < (0.6427882 : ℝ) := by
    rw [hs2p9_eq]; nlinarith only [hsp9_lo, hsp9_hi, hcp9_lo, hcp9_hi]
  have hc2p9_eq : Real.cos (2 * π / 9) = 1 - 2 * Real.sin (π / 9) ^ 2 := by
    rw [show 2 * π / 9 = 2 * (π / 9) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (π / 9)]
  have hc2p9_lo : (0.7660442 : ℝ) < Real.cos (2 * π / 9) := by
    rw [hc2p9_eq]; nlinarith only [hsp9_lo, hsp9_hi]
  have hc2p9_hi : Real.cos (2 * π / 9) < (0.7660447 : ℝ) := by
    rw [hc2p9_eq]; nlinarith only [hsp9_lo, hsp9_hi]
  have hs4p9_eq : Real.sin (4 * π / 9) = 2 * Real.sin (2 * π / 9) * Real.cos (2 * π / 9) := by
    rw [show 4 * π / 9 = 2 * (2 * π / 9) by ring, Real.sin_two_mul]
  have hs4p9_lo : (0.984806 : ℝ) < Real.sin (4 * π / 9) := by
    rw [hs4p9_eq]; nlinarith only [hs2p9_lo, hc2p9_lo]
  have hs4p9_hi : Real.sin (4 * π / 9) < (0.984810 : ℝ) := by
    rw [hs4p9_eq]; nlinarith only [hs2p9_lo, hs2p9_hi, hc2p9_lo, hc2p9_hi]
  exact ⟨hsp5_lo, hsp5_hi, hs2p5_lo, hs2p5_hi,
    by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith,
    by rw [hs3p9]; linarith, by rw [hs3p9]; linarith, hs4p9_lo, hs4p9_hi⟩

/-- Tight brackets for all 20 chord classes of the `C_{2v}` Thomson minimizer. -/
private lemma sodium_c2v_chord_bounds :
    (0.9845738 : ℝ) < Real.sqrt (2 * (1 - naC2vZ1)) ∧ Real.sqrt (2 * (1 - naC2vZ1)) < 0.9845740 ∧
    (1.2896823 : ℝ) < Real.sqrt (2 * (1 - naC2vZ4)) ∧ Real.sqrt (2 * (1 - naC2vZ4)) < 1.2896825 ∧
    (1.7622039 : ℝ) < Real.sqrt (2 * (1 - naC2vZ2)) ∧ Real.sqrt (2 * (1 - naC2vZ2)) < 1.7622041 ∧
    (1.9005024 : ℝ) < Real.sqrt (2 * (1 - naC2vZ3)) ∧ Real.sqrt (2 * (1 - naC2vZ3)) < 1.9005026 ∧
    (1.7140111 : ℝ) < 2 * naC2vR1 ∧ 2 * naC2vR1 < 1.7140113 ∧
    (0.9942170 : ℝ) < Real.sqrt (2 - 2 * naC2vR1 * naC2vX4 - 2 * naC2vZ1 * naC2vZ4) ∧
      Real.sqrt (2 - 2 * naC2vR1 * naC2vX4 - 2 * naC2vZ1 * naC2vZ4) < 0.9942172 ∧
    (1.6323309 : ℝ) < Real.sqrt (2 + 2 * naC2vR1 * naC2vX4 - 2 * naC2vZ1 * naC2vZ4) ∧
      Real.sqrt (2 + 2 * naC2vR1 * naC2vX4 - 2 * naC2vZ1 * naC2vZ4) < 1.6323311 ∧
    (1.0682495 : ℝ) < Real.sqrt (2 - 2 * naC2vR1 * naC2vR2 - 2 * naC2vZ1 * naC2vZ2) ∧
      Real.sqrt (2 - 2 * naC2vR1 * naC2vR2 - 2 * naC2vZ1 * naC2vZ2) < 1.0682497 ∧
    (1.9995112 : ℝ) < Real.sqrt (2 + 2 * naC2vR1 * naC2vR2 - 2 * naC2vZ1 * naC2vZ2) ∧
      Real.sqrt (2 + 2 * naC2vR1 * naC2vR2 - 2 * naC2vZ1 * naC2vZ2) < 1.9995114 ∧
    (1.6824471 : ℝ) < Real.sqrt (2 - 2 * naC2vZ1 * naC2vZ3) ∧
      Real.sqrt (2 - 2 * naC2vZ1 * naC2vZ3) < 1.6824473 ∧
    (0.9778447 : ℝ) < 2 * naC2vX4 ∧ 2 * naC2vX4 < 0.9778449 ∧
    (1.7118526 : ℝ) < 2 * naC2vY4 ∧ 2 * naC2vY4 < 1.7118528 ∧
    (1.9714512 : ℝ) < 2 * Real.sqrt (1 - naC2vZ4 ^ 2) ∧
      2 * Real.sqrt (1 - naC2vZ4 ^ 2) < 1.9714514 ∧
    (1.1709696 : ℝ) < Real.sqrt (2 - 2 * naC2vR2 * naC2vX4 - 2 * naC2vZ2 * naC2vZ4) ∧
      Real.sqrt (2 - 2 * naC2vR2 * naC2vX4 - 2 * naC2vZ2 * naC2vZ4) < 1.1709698 ∧
    (1.7323472 : ℝ) < Real.sqrt (2 + 2 * naC2vR2 * naC2vX4 - 2 * naC2vZ2 * naC2vZ4) ∧
      Real.sqrt (2 + 2 * naC2vR2 * naC2vX4 - 2 * naC2vZ2 * naC2vZ4) < 1.7323474 ∧
    (1.1216074 : ℝ) < Real.sqrt (2 - 2 * naC2vR3 * naC2vY4 - 2 * naC2vZ3 * naC2vZ4) ∧
      Real.sqrt (2 - 2 * naC2vR3 * naC2vY4 - 2 * naC2vZ3 * naC2vZ4) < 1.1216076 ∧
    (1.8123900 : ℝ) < Real.sqrt (2 + 2 * naC2vR3 * naC2vY4 - 2 * naC2vZ3 * naC2vZ4) ∧
      Real.sqrt (2 + 2 * naC2vR3 * naC2vY4 - 2 * naC2vZ3 * naC2vZ4) < 1.8123902 ∧
    (1.6667850 : ℝ) < 2 * naC2vR2 ∧ 2 * naC2vR2 < 1.6667852 ∧
    (1.0531510 : ℝ) < Real.sqrt (2 - 2 * naC2vZ2 * naC2vZ3) ∧
      Real.sqrt (2 - 2 * naC2vZ2 * naC2vZ3) < 1.0531512 ∧
    (1.1839538 : ℝ) < 2 * naC2vR3 ∧ 2 * naC2vR3 < 1.1839540 := by
  have hr1_lo : (0.85700556 : ℝ) < naC2vR1 := by
    unfold naC2vR1 naC2vZ1; rw [lt_sqrt (by norm_num)]; norm_num
  have hr1_hi : naC2vR1 < (0.85700561 : ℝ) := by
    unfold naC2vR1 naC2vZ1; rw [sqrt_lt' (by norm_num)]; norm_num
  have hr2_lo : (0.83339254 : ℝ) < naC2vR2 := by
    unfold naC2vR2 naC2vZ2; rw [lt_sqrt (by norm_num)]; norm_num
  have hr2_hi : naC2vR2 < (0.83339259 : ℝ) := by
    unfold naC2vR2 naC2vZ2; rw [sqrt_lt' (by norm_num)]; norm_num
  have hr3_lo : (0.59197693 : ℝ) < naC2vR3 := by
    unfold naC2vR3 naC2vZ3; rw [lt_sqrt (by norm_num)]; norm_num
  have hr3_hi : naC2vR3 < (0.59197698 : ℝ) := by
    unfold naC2vR3 naC2vZ3; rw [sqrt_lt' (by norm_num)]; norm_num
  have hy4_lo : (0.85592632 : ℝ) < naC2vY4 := by
    unfold naC2vY4 naC2vX4 naC2vZ4; rw [lt_sqrt (by norm_num)]; norm_num
  have hy4_hi : naC2vY4 < (0.85592637 : ℝ) := by
    unfold naC2vY4 naC2vX4 naC2vZ4; rw [sqrt_lt' (by norm_num)]; norm_num
  have h13_lo : (0.98572560 : ℝ) < Real.sqrt (1 - naC2vZ4 ^ 2) := by
    unfold naC2vZ4; rw [lt_sqrt (by norm_num)]; norm_num
  have h13_hi : Real.sqrt (1 - naC2vZ4 ^ 2) < (0.98572566 : ℝ) := by
    unfold naC2vZ4; rw [sqrt_lt' (by norm_num)]; norm_num
  refine ⟨by unfold naC2vZ1; rw [lt_sqrt (by norm_num)]; norm_num,
    by unfold naC2vZ1; rw [sqrt_lt' (by norm_num)]; norm_num,
    by unfold naC2vZ4; rw [lt_sqrt (by norm_num)]; norm_num,
    by unfold naC2vZ4; rw [sqrt_lt' (by norm_num)]; norm_num,
    by unfold naC2vZ2; rw [lt_sqrt (by norm_num)]; norm_num,
    by unfold naC2vZ2; rw [sqrt_lt' (by norm_num)]; norm_num,
    by unfold naC2vZ3; rw [lt_sqrt (by norm_num)]; norm_num,
    by unfold naC2vZ3; rw [sqrt_lt' (by norm_num)]; norm_num,
    by linarith only [hr1_lo], by linarith only [hr1_hi],
    by rw [lt_sqrt (by norm_num)]; unfold naC2vX4 naC2vZ1 naC2vZ4; nlinarith only [hr1_hi],
    by rw [sqrt_lt' (by norm_num)]; unfold naC2vX4 naC2vZ1 naC2vZ4; nlinarith only [hr1_lo],
    by rw [lt_sqrt (by norm_num)]; unfold naC2vX4 naC2vZ1 naC2vZ4; nlinarith only [hr1_lo],
    by rw [sqrt_lt' (by norm_num)]; unfold naC2vX4 naC2vZ1 naC2vZ4; nlinarith only [hr1_hi],
    by rw [lt_sqrt (by norm_num)]; unfold naC2vZ1 naC2vZ2; nlinarith only [hr1_lo, hr1_hi, hr2_lo, hr2_hi],
    by rw [sqrt_lt' (by norm_num)]; unfold naC2vZ1 naC2vZ2; nlinarith only [hr1_lo, hr1_hi, hr2_lo, hr2_hi],
    by rw [lt_sqrt (by norm_num)]; unfold naC2vZ1 naC2vZ2; nlinarith only [hr1_lo, hr2_lo],
    by rw [sqrt_lt' (by norm_num)]; unfold naC2vZ1 naC2vZ2; nlinarith only [hr1_lo, hr1_hi, hr2_lo, hr2_hi],
    by unfold naC2vZ1 naC2vZ3; rw [lt_sqrt (by norm_num)]; norm_num,
    by unfold naC2vZ1 naC2vZ3; rw [sqrt_lt' (by norm_num)]; norm_num,
    by unfold naC2vX4; norm_num, by unfold naC2vX4; norm_num,
    by linarith only [hy4_lo], by linarith only [hy4_hi],
    by linarith only [h13_lo], by linarith only [h13_hi],
    by rw [lt_sqrt (by norm_num)]; unfold naC2vX4 naC2vZ2 naC2vZ4; nlinarith only [hr2_hi],
    by rw [sqrt_lt' (by norm_num)]; unfold naC2vX4 naC2vZ2 naC2vZ4; nlinarith only [hr2_lo],
    by rw [lt_sqrt (by norm_num)]; unfold naC2vX4 naC2vZ2 naC2vZ4; nlinarith only [hr2_lo],
    by rw [sqrt_lt' (by norm_num)]; unfold naC2vX4 naC2vZ2 naC2vZ4; nlinarith only [hr2_hi],
    by rw [lt_sqrt (by norm_num)]; unfold naC2vZ3 naC2vZ4; nlinarith only [hr3_lo, hr3_hi, hy4_lo, hy4_hi],
    by rw [sqrt_lt' (by norm_num)]; unfold naC2vZ3 naC2vZ4; nlinarith only [hr3_lo, hr3_hi, hy4_lo, hy4_hi],
    by rw [lt_sqrt (by norm_num)]; unfold naC2vZ3 naC2vZ4; nlinarith only [hr3_lo, hy4_lo],
    by rw [sqrt_lt' (by norm_num)]; unfold naC2vZ3 naC2vZ4; nlinarith only [hr3_lo, hr3_hi, hy4_lo, hy4_hi],
    by linarith only [hr2_lo], by linarith only [hr2_hi],
    by unfold naC2vZ2 naC2vZ3; rw [lt_sqrt (by norm_num)]; norm_num,
    by unfold naC2vZ2 naC2vZ3; rw [sqrt_lt' (by norm_num)]; norm_num,
    by linarith only [hr3_lo], by linarith only [hr3_hi]⟩

/-- Tight brackets for all chords of the `C_{5v}` capped pentagonal antiprism and `D_{9h}`
nonagonal bipyramid. -/
private lemma sodium_c5v_d9h_chord_bounds :
    (0.9189926 : ℝ) < naC5vB1 ∧ naC5vB1 < 0.9189928 ∧
    (0.8081586 : ℝ) < naC5vB2 ∧ naC5vB2 < 0.8081588 ∧
    (1.1006592 : ℝ) < Real.sqrt (2 * (1 - naC5vH1)) ∧ Real.sqrt (2 * (1 - naC5vH1)) < 1.1006595 ∧
    (1.7826747 : ℝ) < Real.sqrt (2 * (1 + naC5vH2)) ∧ Real.sqrt (2 * (1 + naC5vH2)) < 1.7826750 ∧
    (1.0803405 : ℝ) < 2 * naC5vB1 * Real.sin (π / 5) ∧ 2 * naC5vB1 * Real.sin (π / 5) < 1.0803410 ∧
    (1.7480276 : ℝ) < 2 * naC5vB1 * Real.sin (2 * π / 5) ∧ 2 * naC5vB1 * Real.sin (2 * π / 5) < 1.7480284 ∧
    (0.9500473 : ℝ) < 2 * naC5vB2 * Real.sin (π / 5) ∧ 2 * naC5vB2 * Real.sin (π / 5) < 0.9500478 ∧
    (1.5372089 : ℝ) < 2 * naC5vB2 * Real.sin (2 * π / 5) ∧ 2 * naC5vB2 * Real.sin (2 * π / 5) < 1.5372096 ∧
    (1.1237109 : ℝ) < Real.sqrt (2 + 2 * naC5vH1 * naC5vH2 - 2 * naC5vB1 * naC5vB2 * Real.cos (π / 5)) ∧
      Real.sqrt (2 + 2 * naC5vH1 * naC5vH2 - 2 * naC5vB1 * naC5vB2 * Real.cos (π / 5)) < 1.1237115 ∧
    (1.7098057 : ℝ) < Real.sqrt (2 + 2 * naC5vH1 * naC5vH2 - 2 * naC5vB1 * naC5vB2 * Real.cos (3 * π / 5)) ∧
      Real.sqrt (2 + 2 * naC5vH1 * naC5vH2 - 2 * naC5vB1 * naC5vB2 * Real.cos (3 * π / 5)) < 1.7098063 ∧
    (1.9874131 : ℝ) < Real.sqrt (2 + 2 * naC5vH1 * naC5vH2 + 2 * naC5vB1 * naC5vB2) ∧
      Real.sqrt (2 + 2 * naC5vH1 * naC5vH2 + 2 * naC5vB1 * naC5vB2) < 1.9874135 ∧
    (1.414213 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.414214 ∧
    (0.684040 : ℝ) < 2 * Real.sin (π / 9) ∧ 2 * Real.sin (π / 9) < 0.684042 ∧
    (1.285574 : ℝ) < 2 * Real.sin (2 * π / 9) ∧ 2 * Real.sin (2 * π / 9) < 1.285578 ∧
    (1.732050 : ℝ) < 2 * Real.sin (3 * π / 9) ∧ 2 * Real.sin (3 * π / 9) < 1.732052 ∧
    (1.969612 : ℝ) < 2 * Real.sin (4 * π / 9) ∧ 2 * Real.sin (4 * π / 9) < 1.969620 := by
  obtain ⟨hsp5_lo, hsp5_hi, hs2p5_lo, hs2p5_hi, hcp5_lo, hcp5_hi, hc3p5_lo, hc3p5_hi,
    hsp9_lo, hsp9_hi, hs2p9_lo, hs2p9_hi, hs3p9_lo, hs3p9_hi, hs4p9_lo, hs4p9_hi⟩ :=
    sodium_poly_trig_bounds
  have hb1_lo : (0.91899269 : ℝ) < naC5vB1 := by
    unfold naC5vB1 naC5vH1; rw [lt_sqrt (by norm_num)]; norm_num
  have hb1_hi : naC5vB1 < (0.91899273 : ℝ) := by
    unfold naC5vB1 naC5vH1; rw [sqrt_lt' (by norm_num)]; norm_num
  have hb2_lo : (0.80815868 : ℝ) < naC5vB2 := by
    unfold naC5vB2 naC5vH2; rw [lt_sqrt (by norm_num)]; norm_num
  have hb2_hi : naC5vB2 < (0.80815872 : ℝ) := by
    unfold naC5vB2 naC5vH2; rw [sqrt_lt' (by norm_num)]; norm_num
  have hprod_lo : (0.74269185 : ℝ) < naC5vB1 * naC5vB2 := by nlinarith only [hb1_lo, hb2_lo]
  have hprod_hi : naC5vB1 * naC5vB2 < (0.74269205 : ℝ) := by
    nlinarith only [hb1_lo, hb1_hi, hb2_lo, hb2_hi]
  have h2_lo : (1.4142135 : ℝ) < Real.sqrt 2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h2_hi : Real.sqrt 2 < (1.4142136 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  refine ⟨by linarith only [hb1_lo], by linarith only [hb1_hi],
    by linarith only [hb2_lo], by linarith only [hb2_hi],
    by unfold naC5vH1; rw [lt_sqrt (by norm_num)]; norm_num,
    by unfold naC5vH1; rw [sqrt_lt' (by norm_num)]; norm_num,
    by unfold naC5vH2; rw [lt_sqrt (by norm_num)]; norm_num,
    by unfold naC5vH2; rw [sqrt_lt' (by norm_num)]; norm_num,
    by nlinarith only [hb1_lo, hsp5_lo],
    by nlinarith only [hb1_lo, hb1_hi, hsp5_lo, hsp5_hi],
    by nlinarith only [hb1_lo, hs2p5_lo],
    by nlinarith only [hb1_lo, hb1_hi, hs2p5_lo, hs2p5_hi],
    by nlinarith only [hb2_lo, hsp5_lo],
    by nlinarith only [hb2_lo, hb2_hi, hsp5_lo, hsp5_hi],
    by nlinarith only [hb2_lo, hs2p5_lo],
    by nlinarith only [hb2_lo, hb2_hi, hs2p5_lo, hs2p5_hi],
    by rw [lt_sqrt (by norm_num)]; unfold naC5vH1 naC5vH2; nlinarith only [hprod_lo, hprod_hi, hcp5_lo, hcp5_hi],
    by rw [sqrt_lt' (by norm_num)]; unfold naC5vH1 naC5vH2; nlinarith only [hprod_lo, hprod_hi, hcp5_lo, hcp5_hi],
    by rw [lt_sqrt (by norm_num)]; unfold naC5vH1 naC5vH2; nlinarith only [hprod_lo, hprod_hi, hc3p5_lo, hc3p5_hi],
    by rw [sqrt_lt' (by norm_num)]; unfold naC5vH1 naC5vH2; nlinarith only [hprod_lo, hprod_hi, hc3p5_lo, hc3p5_hi],
    by rw [lt_sqrt (by norm_num)]; unfold naC5vH1 naC5vH2; nlinarith only [hprod_lo],
    by rw [sqrt_lt' (by norm_num)]; unfold naC5vH1 naC5vH2; nlinarith only [hprod_hi],
    by linarith only [h2_lo], by linarith only [h2_hi],
    by linarith only [hsp9_lo], by linarith only [hsp9_hi],
    by linarith only [hs2p9_lo], by linarith only [hs2p9_hi],
    by linarith only [hs3p9_lo], by linarith only [hs3p9_hi],
    by linarith only [hs4p9_lo], by linarith only [hs4p9_hi]⟩

private lemma na_div_bounds_of_pos {m d lo hi : ℝ} (hm : 0 < m) (hlo : 0 < lo)
    (h1 : lo < d) (h2 : d < hi) :
    m / hi < m / d ∧ m / d < m / lo := by
  have hd : 0 < d := lt_trans hlo h1
  exact ⟨div_lt_div_of_pos_left hm hd h2, div_lt_div_of_pos_left hm hlo h1⟩

/-- Pair counts (`55 = C(11, 2)`) and strict far-field Coulomb ordering of all three canonical
eleven-charge spherical polyhedra:
`C_far(C_{2v}) ∈ (3.6905, 3.6907) < C_far(C_{5v}) ∈ (3.6922, 3.6924) < C_far(D_{9h}) ∈ (3.9228, 3.9230) < 11`.
Also certifies `∑_{i<j} d_{ij}^{-1}(C_{2v}) ∈ (40.596, 40.597)` and
`∑_{i<j} d_{ij}^{-1}(C_{5v}) ∈ (40.615, 40.616)`. -/
theorem sodium_eleven_charge_far_coefficients :
    let s2v : ℝ :=
      2 / Real.sqrt (2 * (1 - naC2vZ1)) +
      4 / Real.sqrt (2 * (1 - naC2vZ4)) +
      2 / Real.sqrt (2 * (1 - naC2vZ2)) +
      2 / Real.sqrt (2 * (1 - naC2vZ3)) +
      1 / (2 * naC2vR1) +
      4 / Real.sqrt (2 - 2 * naC2vR1 * naC2vX4 - 2 * naC2vZ1 * naC2vZ4) +
      4 / Real.sqrt (2 + 2 * naC2vR1 * naC2vX4 - 2 * naC2vZ1 * naC2vZ4) +
      2 / Real.sqrt (2 - 2 * naC2vR1 * naC2vR2 - 2 * naC2vZ1 * naC2vZ2) +
      2 / Real.sqrt (2 + 2 * naC2vR1 * naC2vR2 - 2 * naC2vZ1 * naC2vZ2) +
      4 / Real.sqrt (2 - 2 * naC2vZ1 * naC2vZ3) +
      2 / (2 * naC2vX4) +
      2 / (2 * naC2vY4) +
      2 / (2 * Real.sqrt (1 - naC2vZ4 ^ 2)) +
      4 / Real.sqrt (2 - 2 * naC2vR2 * naC2vX4 - 2 * naC2vZ2 * naC2vZ4) +
      4 / Real.sqrt (2 + 2 * naC2vR2 * naC2vX4 - 2 * naC2vZ2 * naC2vZ4) +
      4 / Real.sqrt (2 - 2 * naC2vR3 * naC2vY4 - 2 * naC2vZ3 * naC2vZ4) +
      4 / Real.sqrt (2 + 2 * naC2vR3 * naC2vY4 - 2 * naC2vZ3 * naC2vZ4) +
      1 / (2 * naC2vR2) +
      4 / Real.sqrt (2 - 2 * naC2vZ2 * naC2vZ3) +
      1 / (2 * naC2vR3)
    let s5v : ℝ :=
      5 / Real.sqrt (2 * (1 - naC5vH1)) +
      5 / Real.sqrt (2 * (1 + naC5vH2)) +
      5 / (2 * naC5vB1 * Real.sin (π / 5)) +
      5 / (2 * naC5vB1 * Real.sin (2 * π / 5)) +
      5 / (2 * naC5vB2 * Real.sin (π / 5)) +
      5 / (2 * naC5vB2 * Real.sin (2 * π / 5)) +
      10 / Real.sqrt (2 + 2 * naC5vH1 * naC5vH2 - 2 * naC5vB1 * naC5vB2 * Real.cos (π / 5)) +
      10 / Real.sqrt (2 + 2 * naC5vH1 * naC5vH2 - 2 * naC5vB1 * naC5vB2 * Real.cos (3 * π / 5)) +
      5 / Real.sqrt (2 + 2 * naC5vH1 * naC5vH2 + 2 * naC5vB1 * naC5vB2)
    let s9h : ℝ :=
      1 / 2 + 18 / Real.sqrt 2 +
      9 / (2 * Real.sin (π / 9)) + 9 / (2 * Real.sin (2 * π / 9)) +
      9 / (2 * Real.sin (3 * π / 9)) + 9 / (2 * Real.sin (4 * π / 9))
    (2 + 4 + 2 + 2 + 1 + 4 + 4 + 2 + 2 + 4 + 2 + 2 + 2 + 4 + 4 + 4 + 4 + 1 + 4 + 1 = 55) ∧
      (5 + 5 + 5 + 5 + 5 + 5 + 10 + 10 + 5 = 55) ∧
      (1 + 18 + 9 + 9 + 9 + 9 = 55) ∧
      Nat.choose 11 2 = 55 ∧
      (40.596 : ℝ) < s2v ∧ s2v < 40.597 ∧
      (40.615 : ℝ) < s5v ∧ s5v < 40.616 ∧
      (3.6905 : ℝ) < s2v / 11 ∧ s2v / 11 < 3.6907 ∧
      (3.6922 : ℝ) < s5v / 11 ∧ s5v / 11 < 3.6924 ∧
      (3.9228 : ℝ) < s9h / 11 ∧ s9h / 11 < 3.9230 ∧
      s2v / 11 < s5v / 11 ∧ s5v / 11 < s9h / 11 ∧ s9h / 11 < 11 := by
  dsimp only
  obtain ⟨c1l, c1h, c2l, c2h, c3l, c3h, c4l, c4h, c5l, c5h,
    c6l, c6h, c7l, c7h, c8l, c8h, c9l, c9h, c10l, c10h,
    c11l, c11h, c12l, c12h, c13l, c13h, c14l, c14h, c15l, c15h,
    c16l, c16h, c17l, c17h, c18l, c18h, c19l, c19h, c20l, c20h⟩ := sodium_c2v_chord_bounds
  obtain ⟨_, _, _, _, p1l, p1h, p2l, p2h, p3l, p3h, p4l, p4h,
    p5l, p5h, p6l, p6h, p7l, p7h, p8l, p8h, p9l, p9h,
    d2l, d2h, d3l, d3h, d4l, d4h, d5l, d5h, d6l, d6h⟩ := sodium_c5v_d9h_chord_bounds
  have q1 := na_div_bounds_of_pos (m := 2) (by norm_num) (by norm_num) c1l c1h
  have q2 := na_div_bounds_of_pos (m := 4) (by norm_num) (by norm_num) c2l c2h
  have q3 := na_div_bounds_of_pos (m := 2) (by norm_num) (by norm_num) c3l c3h
  have q4 := na_div_bounds_of_pos (m := 2) (by norm_num) (by norm_num) c4l c4h
  have q5 := na_div_bounds_of_pos (m := 1) (by norm_num) (by norm_num) c5l c5h
  have q6 := na_div_bounds_of_pos (m := 4) (by norm_num) (by norm_num) c6l c6h
  have q7 := na_div_bounds_of_pos (m := 4) (by norm_num) (by norm_num) c7l c7h
  have q8 := na_div_bounds_of_pos (m := 2) (by norm_num) (by norm_num) c8l c8h
  have q9 := na_div_bounds_of_pos (m := 2) (by norm_num) (by norm_num) c9l c9h
  have q10 := na_div_bounds_of_pos (m := 4) (by norm_num) (by norm_num) c10l c10h
  have q11 := na_div_bounds_of_pos (m := 2) (by norm_num) (by norm_num) c11l c11h
  have q12 := na_div_bounds_of_pos (m := 2) (by norm_num) (by norm_num) c12l c12h
  have q13 := na_div_bounds_of_pos (m := 2) (by norm_num) (by norm_num) c13l c13h
  have q14 := na_div_bounds_of_pos (m := 4) (by norm_num) (by norm_num) c14l c14h
  have q15 := na_div_bounds_of_pos (m := 4) (by norm_num) (by norm_num) c15l c15h
  have q16 := na_div_bounds_of_pos (m := 4) (by norm_num) (by norm_num) c16l c16h
  have q17 := na_div_bounds_of_pos (m := 4) (by norm_num) (by norm_num) c17l c17h
  have q18 := na_div_bounds_of_pos (m := 1) (by norm_num) (by norm_num) c18l c18h
  have q19 := na_div_bounds_of_pos (m := 4) (by norm_num) (by norm_num) c19l c19h
  have q20 := na_div_bounds_of_pos (m := 1) (by norm_num) (by norm_num) c20l c20h
  have r1 := na_div_bounds_of_pos (m := 5) (by norm_num) (by norm_num) p1l p1h
  have r2 := na_div_bounds_of_pos (m := 5) (by norm_num) (by norm_num) p2l p2h
  have r3 := na_div_bounds_of_pos (m := 5) (by norm_num) (by norm_num) p3l p3h
  have r4 := na_div_bounds_of_pos (m := 5) (by norm_num) (by norm_num) p4l p4h
  have r5 := na_div_bounds_of_pos (m := 5) (by norm_num) (by norm_num) p5l p5h
  have r6 := na_div_bounds_of_pos (m := 5) (by norm_num) (by norm_num) p6l p6h
  have r7 := na_div_bounds_of_pos (m := 10) (by norm_num) (by norm_num) p7l p7h
  have r8 := na_div_bounds_of_pos (m := 10) (by norm_num) (by norm_num) p8l p8h
  have r9 := na_div_bounds_of_pos (m := 5) (by norm_num) (by norm_num) p9l p9h
  have s2 := na_div_bounds_of_pos (m := 18) (by norm_num) (by norm_num) d2l d2h
  have s3 := na_div_bounds_of_pos (m := 9) (by norm_num) (by norm_num) d3l d3h
  have s4 := na_div_bounds_of_pos (m := 9) (by norm_num) (by norm_num) d4l d4h
  have s5 := na_div_bounds_of_pos (m := 9) (by norm_num) (by norm_num) d5l d5h
  have s6 := na_div_bounds_of_pos (m := 9) (by norm_num) (by norm_num) d6l d6h
  have h2v_lo : (40.596 : ℝ) <
      2 / Real.sqrt (2 * (1 - naC2vZ1)) + 4 / Real.sqrt (2 * (1 - naC2vZ4)) +
      2 / Real.sqrt (2 * (1 - naC2vZ2)) + 2 / Real.sqrt (2 * (1 - naC2vZ3)) +
      1 / (2 * naC2vR1) +
      4 / Real.sqrt (2 - 2 * naC2vR1 * naC2vX4 - 2 * naC2vZ1 * naC2vZ4) +
      4 / Real.sqrt (2 + 2 * naC2vR1 * naC2vX4 - 2 * naC2vZ1 * naC2vZ4) +
      2 / Real.sqrt (2 - 2 * naC2vR1 * naC2vR2 - 2 * naC2vZ1 * naC2vZ2) +
      2 / Real.sqrt (2 + 2 * naC2vR1 * naC2vR2 - 2 * naC2vZ1 * naC2vZ2) +
      4 / Real.sqrt (2 - 2 * naC2vZ1 * naC2vZ3) +
      2 / (2 * naC2vX4) + 2 / (2 * naC2vY4) + 2 / (2 * Real.sqrt (1 - naC2vZ4 ^ 2)) +
      4 / Real.sqrt (2 - 2 * naC2vR2 * naC2vX4 - 2 * naC2vZ2 * naC2vZ4) +
      4 / Real.sqrt (2 + 2 * naC2vR2 * naC2vX4 - 2 * naC2vZ2 * naC2vZ4) +
      4 / Real.sqrt (2 - 2 * naC2vR3 * naC2vY4 - 2 * naC2vZ3 * naC2vZ4) +
      4 / Real.sqrt (2 + 2 * naC2vR3 * naC2vY4 - 2 * naC2vZ3 * naC2vZ4) +
      1 / (2 * naC2vR2) + 4 / Real.sqrt (2 - 2 * naC2vZ2 * naC2vZ3) + 1 / (2 * naC2vR3) := by
    linarith only [q1.1, q2.1, q3.1, q4.1, q5.1, q6.1, q7.1, q8.1, q9.1, q10.1,
      q11.1, q12.1, q13.1, q14.1, q15.1, q16.1, q17.1, q18.1, q19.1, q20.1]
  have h2v_hi :
      2 / Real.sqrt (2 * (1 - naC2vZ1)) + 4 / Real.sqrt (2 * (1 - naC2vZ4)) +
      2 / Real.sqrt (2 * (1 - naC2vZ2)) + 2 / Real.sqrt (2 * (1 - naC2vZ3)) +
      1 / (2 * naC2vR1) +
      4 / Real.sqrt (2 - 2 * naC2vR1 * naC2vX4 - 2 * naC2vZ1 * naC2vZ4) +
      4 / Real.sqrt (2 + 2 * naC2vR1 * naC2vX4 - 2 * naC2vZ1 * naC2vZ4) +
      2 / Real.sqrt (2 - 2 * naC2vR1 * naC2vR2 - 2 * naC2vZ1 * naC2vZ2) +
      2 / Real.sqrt (2 + 2 * naC2vR1 * naC2vR2 - 2 * naC2vZ1 * naC2vZ2) +
      4 / Real.sqrt (2 - 2 * naC2vZ1 * naC2vZ3) +
      2 / (2 * naC2vX4) + 2 / (2 * naC2vY4) + 2 / (2 * Real.sqrt (1 - naC2vZ4 ^ 2)) +
      4 / Real.sqrt (2 - 2 * naC2vR2 * naC2vX4 - 2 * naC2vZ2 * naC2vZ4) +
      4 / Real.sqrt (2 + 2 * naC2vR2 * naC2vX4 - 2 * naC2vZ2 * naC2vZ4) +
      4 / Real.sqrt (2 - 2 * naC2vR3 * naC2vY4 - 2 * naC2vZ3 * naC2vZ4) +
      4 / Real.sqrt (2 + 2 * naC2vR3 * naC2vY4 - 2 * naC2vZ3 * naC2vZ4) +
      1 / (2 * naC2vR2) + 4 / Real.sqrt (2 - 2 * naC2vZ2 * naC2vZ3) + 1 / (2 * naC2vR3) < 40.597 := by
    linarith only [q1.2, q2.2, q3.2, q4.2, q5.2, q6.2, q7.2, q8.2, q9.2, q10.2,
      q11.2, q12.2, q13.2, q14.2, q15.2, q16.2, q17.2, q18.2, q19.2, q20.2]
  have h5v_lo : (40.615 : ℝ) <
      5 / Real.sqrt (2 * (1 - naC5vH1)) + 5 / Real.sqrt (2 * (1 + naC5vH2)) +
      5 / (2 * naC5vB1 * Real.sin (π / 5)) + 5 / (2 * naC5vB1 * Real.sin (2 * π / 5)) +
      5 / (2 * naC5vB2 * Real.sin (π / 5)) + 5 / (2 * naC5vB2 * Real.sin (2 * π / 5)) +
      10 / Real.sqrt (2 + 2 * naC5vH1 * naC5vH2 - 2 * naC5vB1 * naC5vB2 * Real.cos (π / 5)) +
      10 / Real.sqrt (2 + 2 * naC5vH1 * naC5vH2 - 2 * naC5vB1 * naC5vB2 * Real.cos (3 * π / 5)) +
      5 / Real.sqrt (2 + 2 * naC5vH1 * naC5vH2 + 2 * naC5vB1 * naC5vB2) := by
    linarith only [r1.1, r2.1, r3.1, r4.1, r5.1, r6.1, r7.1, r8.1, r9.1]
  have h5v_hi :
      5 / Real.sqrt (2 * (1 - naC5vH1)) + 5 / Real.sqrt (2 * (1 + naC5vH2)) +
      5 / (2 * naC5vB1 * Real.sin (π / 5)) + 5 / (2 * naC5vB1 * Real.sin (2 * π / 5)) +
      5 / (2 * naC5vB2 * Real.sin (π / 5)) + 5 / (2 * naC5vB2 * Real.sin (2 * π / 5)) +
      10 / Real.sqrt (2 + 2 * naC5vH1 * naC5vH2 - 2 * naC5vB1 * naC5vB2 * Real.cos (π / 5)) +
      10 / Real.sqrt (2 + 2 * naC5vH1 * naC5vH2 - 2 * naC5vB1 * naC5vB2 * Real.cos (3 * π / 5)) +
      5 / Real.sqrt (2 + 2 * naC5vH1 * naC5vH2 + 2 * naC5vB1 * naC5vB2) < 40.616 := by
    linarith only [r1.2, r2.2, r3.2, r4.2, r5.2, r6.2, r7.2, r8.2, r9.2]
  have h9h_lo : (43.151 : ℝ) <
      1 / 2 + 18 / Real.sqrt 2 +
      9 / (2 * Real.sin (π / 9)) + 9 / (2 * Real.sin (2 * π / 9)) +
      9 / (2 * Real.sin (3 * π / 9)) + 9 / (2 * Real.sin (4 * π / 9)) := by
    linarith only [s2.1, s3.1, s4.1, s5.1, s6.1]
  have h9h_hi :
      1 / 2 + 18 / Real.sqrt 2 +
      9 / (2 * Real.sin (π / 9)) + 9 / (2 * Real.sin (2 * π / 9)) +
      9 / (2 * Real.sin (3 * π / 9)) + 9 / (2 * Real.sin (4 * π / 9)) < 43.152 := by
    linarith only [s2.2, s3.2, s4.2, s5.2, s6.2]
  refine ⟨by norm_num, by norm_num, by norm_num, by decide,
    h2v_lo, h2v_hi, h5v_lo, h5v_hi,
    by linarith only [h2v_lo], by linarith only [h2v_hi],
    by linarith only [h5v_lo], by linarith only [h5v_hi],
    by linarith only [h9h_lo], by linarith only [h9h_hi],
    by linarith only [h2v_hi, h5v_lo], by linarith only [h5v_hi, h9h_lo],
    by linarith only [h9h_hi]⟩

/-- Dimensionless eleven-charge signed potential for the `C_{2v}` Thomson minimizer. -/
noncomputable def naPolyVC2v (x : ℝ) : ℝ :=
  -121 * fSignedV x +
    2 * fSignedV (Real.sqrt (2 * (1 - naC2vZ1)) * x) +
    4 * fSignedV (Real.sqrt (2 * (1 - naC2vZ4)) * x) +
    2 * fSignedV (Real.sqrt (2 * (1 - naC2vZ2)) * x) +
    2 * fSignedV (Real.sqrt (2 * (1 - naC2vZ3)) * x) +
    1 * fSignedV (2 * naC2vR1 * x) +
    4 * fSignedV (Real.sqrt (2 - 2 * naC2vR1 * naC2vX4 - 2 * naC2vZ1 * naC2vZ4) * x) +
    4 * fSignedV (Real.sqrt (2 + 2 * naC2vR1 * naC2vX4 - 2 * naC2vZ1 * naC2vZ4) * x) +
    2 * fSignedV (Real.sqrt (2 - 2 * naC2vR1 * naC2vR2 - 2 * naC2vZ1 * naC2vZ2) * x) +
    2 * fSignedV (Real.sqrt (2 + 2 * naC2vR1 * naC2vR2 - 2 * naC2vZ1 * naC2vZ2) * x) +
    4 * fSignedV (Real.sqrt (2 - 2 * naC2vZ1 * naC2vZ3) * x) +
    2 * fSignedV (2 * naC2vX4 * x) +
    2 * fSignedV (2 * naC2vY4 * x) +
    2 * fSignedV (2 * Real.sqrt (1 - naC2vZ4 ^ 2) * x) +
    4 * fSignedV (Real.sqrt (2 - 2 * naC2vR2 * naC2vX4 - 2 * naC2vZ2 * naC2vZ4) * x) +
    4 * fSignedV (Real.sqrt (2 + 2 * naC2vR2 * naC2vX4 - 2 * naC2vZ2 * naC2vZ4) * x) +
    4 * fSignedV (Real.sqrt (2 - 2 * naC2vR3 * naC2vY4 - 2 * naC2vZ3 * naC2vZ4) * x) +
    4 * fSignedV (Real.sqrt (2 + 2 * naC2vR3 * naC2vY4 - 2 * naC2vZ3 * naC2vZ4) * x) +
    1 * fSignedV (2 * naC2vR2 * x) +
    4 * fSignedV (Real.sqrt (2 - 2 * naC2vZ2 * naC2vZ3) * x) +
    1 * fSignedV (2 * naC2vR3 * x)

/-- Dimensionless eleven-charge signed potential for the `C_{5v}` capped pentagonal antiprism. -/
noncomputable def naPolyVC5v (x : ℝ) : ℝ :=
  -121 * fSignedV x +
    5 * fSignedV (Real.sqrt (2 * (1 - naC5vH1)) * x) +
    5 * fSignedV (Real.sqrt (2 * (1 + naC5vH2)) * x) +
    5 * fSignedV (2 * naC5vB1 * Real.sin (π / 5) * x) +
    5 * fSignedV (2 * naC5vB1 * Real.sin (2 * π / 5) * x) +
    5 * fSignedV (2 * naC5vB2 * Real.sin (π / 5) * x) +
    5 * fSignedV (2 * naC5vB2 * Real.sin (2 * π / 5) * x) +
    10 * fSignedV (Real.sqrt (2 + 2 * naC5vH1 * naC5vH2 - 2 * naC5vB1 * naC5vB2 * Real.cos (π / 5)) * x) +
    10 * fSignedV (Real.sqrt (2 + 2 * naC5vH1 * naC5vH2 - 2 * naC5vB1 * naC5vB2 * Real.cos (3 * π / 5)) * x) +
    5 * fSignedV (Real.sqrt (2 + 2 * naC5vH1 * naC5vH2 + 2 * naC5vB1 * naC5vB2) * x)

/-- Dimensionless eleven-charge signed potential for the `D_{9h}` nonagonal bipyramid. -/
noncomputable def naPolyVD9h (x : ℝ) : ℝ :=
  -121 * fSignedV x +
    1 * fSignedV (2 * x) +
    18 * fSignedV (Real.sqrt 2 * x) +
    9 * fSignedV (2 * Real.sin (π / 9) * x) +
    9 * fSignedV (2 * Real.sin (2 * π / 9) * x) +
    9 * fSignedV (2 * Real.sin (3 * π / 9) * x) +
    9 * fSignedV (2 * Real.sin (4 * π / 9) * x)

/-- Degree-10 Taylor bounds for `cos t` on `t ≥ 0`. -/
private lemma na_cos_taylor_deg10 {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 ≤ Real.cos t ∧
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 := by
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
  have hu := h8 t ht
  have hl := h10 t ht
  simp only [Pi.sub_apply, Pi.add_apply] at hl hu
  exact ⟨by linarith, by linarith⟩

/-- Degree-9 Taylor bounds for `sinh t` on `0 ≤ t ≤ 1.3`. -/
private lemma na_sinh_taylor_deg9 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1.3) :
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

/-- Upper bound `fSignedV u < v_hi` from `0 < u_lo < u` using degree-10 `cos` and degree-9 `sinh`. -/
private lemma naSignedV_lt {u u_lo bhi thi v_hi : ℝ}
    (hu_lo_pos : 0 < u_lo) (hu : u_lo < u)
    (hbhi_pos : 0 < bhi) (hbhi_lt : bhi < 1.57)
    (hthi_pos : 0 < thi) (hthi_le : thi ≤ 1.3)
    (hbt : 2 * thi ^ 2 < bhi ^ 2)
    (hsinh : 1 < u_lo * (thi + thi ^ 3 / 6 + thi ^ 5 / 120 + thi ^ 7 / 5040 + thi ^ 9 / 362880) ^ 2)
    (hv : (1 - (1 - bhi ^ 2 / 2 + bhi ^ 4 / 24 - bhi ^ 6 / 720 + bhi ^ 8 / 40320 - bhi ^ 10 / 3628800) ^ 4) / 4 < v_hi)
    (hclo_nn : 0 ≤ 1 - bhi ^ 2 / 2 + bhi ^ 4 / 24 - bhi ^ 6 / 720 + bhi ^ 8 / 40320 - bhi ^ 10 / 3628800) :
    fSignedV u < v_hi := by
  have hu_pos : 0 < u := lt_trans hu_lo_pos hu
  have hst := (na_sinh_taylor_deg9 hthi_pos.le hthi_le).1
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
  have hcos_lo := (na_cos_taylor_deg10 hbhi_pos.le).1
  have hc_lt : 1 - bhi ^ 2 / 2 + bhi ^ 4 / 24 - bhi ^ 6 / 720 + bhi ^ 8 / 40320 - bhi ^ 10 / 3628800 <
      Real.cos (Real.sqrt 2 * Real.arsinh (Real.sqrt (1 / u))) := lt_of_le_of_lt hcos_lo hcos_gt
  have hpow4 : (1 - bhi ^ 2 / 2 + bhi ^ 4 / 24 - bhi ^ 6 / 720 + bhi ^ 8 / 40320 - bhi ^ 10 / 3628800) ^ 4 <
      Real.cos (Real.sqrt 2 * Real.arsinh (Real.sqrt (1 / u))) ^ 4 :=
    pow_lt_pow_left₀ hc_lt hclo_nn (by norm_num)
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one] at hpow4
  unfold fSignedV; linarith

/-- Lower bound `v_lo < fSignedV u` from `0.6 < u < u_hi` using degree-10 `cos` and degree-9 `sinh`.
The guard `0.6 < u` guarantees `β(u) < π/2` (strictly outside the outermost time zero). -/
private lemma naSignedV_gt {u u_hi blo tlo v_lo : ℝ}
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
  have hst := (na_sinh_taylor_deg9 htlo_pos.le htlo_le).2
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
  -- Prove beta < pi / 2 from 0.6 < u
  have hst109 := (na_sinh_taylor_deg9 (t := (1.09 : ℝ)) (by norm_num) (by norm_num)).1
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
      nlinarith only [h2_hi, hasinh_lt, ha_nn, Real.sqrt_nonneg (2 : ℝ)]
    linarith [Real.pi_gt_d4]
  have hbeta_pos : 0 < Real.sqrt 2 * Real.arsinh (Real.sqrt (1 / u)) := lt_trans hblo_pos hbeta_gt
  have hcos_hi := (na_cos_taylor_deg10 hblo_pos.le).2
  have hcos_lt : Real.cos (Real.sqrt 2 * Real.arsinh (Real.sqrt (1 / u))) < Real.cos blo :=
    Real.strictAntiOn_cos ⟨hblo_pos.le, by linarith [Real.pi_gt_three]⟩
      ⟨hbeta_pos.le, by linarith [Real.pi_gt_three]⟩ hbeta_gt
  have hcos_nn : 0 ≤ Real.cos (Real.sqrt 2 * Real.arsinh (Real.sqrt (1 / u))) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hbeta_lt_pi2⟩
  have hpow4 : Real.cos (Real.sqrt 2 * Real.arsinh (Real.sqrt (1 / u))) ^ 4 <
      (1 - blo ^ 2 / 2 + blo ^ 4 / 24 - blo ^ 6 / 720 + blo ^ 8 / 40320) ^ 4 :=
    pow_lt_pow_left₀ (lt_of_lt_of_le hcos_lt hcos_hi) hcos_nn (by norm_num)
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one] at hpow4
  unfold fSignedV; linarith

/-- Far-field ordering (`x = 3`): `{\cal V}_{C2v}(3) < {\cal V}_{C5v}(3)`. -/
private lemma sodium_poly_far_c2v_c5v : naPolyVC2v 3 < naPolyVC5v 3 := by
  obtain ⟨c1l, _, c2l, _, c3l, _, c4l, _, c5l, _, c6l, _, c7l, _, c8l, _, c9l, _, c10l, _,
    c11l, _, c12l, _, c13l, _, c14l, _, c15l, _, c16l, _, c17l, _, c18l, _, c19l, _, c20l, _⟩ :=
    sodium_c2v_chord_bounds
  obtain ⟨_, _, _, _, p1l, p1h, p2l, p2h, p3l, p3h, p4l, p4h,
    p5l, p5h, p6l, p6h, p7l, p7h, p8l, p8h, p9l, p9h, _⟩ := sodium_c5v_d9h_chord_bounds
  have a1 := naSignedV_lt (u := Real.sqrt (2 * (1 - naC2vZ1)) * 3) (u_lo := 2.9537177) (bhi := 0.7823501) (thi := 0.5532048) (v_hi := 0.1867358)
    (by norm_num) (by linarith only [c1l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a2 := naSignedV_lt (u := Real.sqrt (2 * (1 - naC2vZ4)) * 3) (u_lo := 3.8690430) (bhi := 0.6911337) (thi := 0.4887051) (v_hi := 0.1618781)
    (by norm_num) (by linarith only [c2l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a3 := naSignedV_lt (u := Real.sqrt (2 * (1 - naC2vZ2)) * 3) (u_lo := 5.2866080) (bhi := 0.5971684) (thi := 0.4222616) (v_hi := 0.1330994)
    (by norm_num) (by linarith only [c3l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a4 := naSignedV_lt (u := Real.sqrt (2 * (1 - naC2vZ3)) * 3) (u_lo := 5.7015035) (bhi := 0.5761972) (thi := 0.4074327) (v_hi := 0.1263950)
    (by norm_num) (by linarith only [c4l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a5 := naSignedV_lt (u := 2 * naC2vR1 * 3) (u_lo := 5.1420295) (bhi := 0.6050341) (thi := 0.4278235) (v_hi := 0.1355946)
    (by norm_num) (by linarith only [c5l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a6 := naSignedV_lt (u := Real.sqrt (2 - 2 * naC2vR1 * naC2vX4 - 2 * naC2vZ1 * naC2vZ4) * 3) (u_lo := 2.9826472) (bhi := 0.7788902) (thi := 0.5507583) (v_hi := 0.1858626)
    (by norm_num) (by linarith only [c6l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a7 := naSignedV_lt (u := Real.sqrt (2 + 2 * naC2vR1 * naC2vX4 - 2 * naC2vZ1 * naC2vZ4) * 3) (u_lo := 4.8969890) (bhi := 0.6191084) (thi := 0.4377755) (v_hi := 0.1400279)
    (by norm_num) (by linarith only [c7l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a8 := naSignedV_lt (u := Real.sqrt (2 - 2 * naC2vR1 * naC2vR2 - 2 * naC2vZ1 * naC2vZ2) * 3) (u_lo := 3.2047448) (bhi := 0.7537835) (thi := 0.5330052) (v_hi := 0.1793522)
    (by norm_num) (by linarith only [c8l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a9 := naSignedV_lt (u := Real.sqrt (2 + 2 * naC2vR1 * naC2vR2 - 2 * naC2vZ1 * naC2vZ2) * 3) (u_lo := 5.9985300) (bhi := 0.5624747) (thi := 0.3977294) (v_hi := 0.1219753)
    (by norm_num) (by linarith only [c9l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a10 := naSignedV_lt (u := Real.sqrt (2 - 2 * naC2vZ1 * naC2vZ3) * 3) (u_lo := 5.0473375) (bhi := 0.6103580) (thi := 0.4315880) (v_hi := 0.1372766)
    (by norm_num) (by linarith only [c10l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a11 := naSignedV_lt (u := 2 * naC2vX4 * 3) (u_lo := 2.9335304) (bhi := 0.7847920) (thi := 0.5549315) (v_hi := 0.1873485)
    (by norm_num) (by linarith only [c11l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a12 := naSignedV_lt (u := 2 * naC2vY4 * 3) (u_lo := 5.1355540) (bhi := 0.6053938) (thi := 0.4280778) (v_hi := 0.1357084)
    (by norm_num) (by linarith only [c12l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a13 := naSignedV_lt (u := 2 * Real.sqrt (1 - naC2vZ4 ^ 2) * 3) (u_lo := 5.9143497) (bhi := 0.5662636) (thi := 0.4004086) (v_hi := 0.1231978)
    (by norm_num) (by linarith only [c13l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a14 := naSignedV_lt (u := Real.sqrt (2 - 2 * naC2vR2 * naC2vX4 - 2 * naC2vZ2 * naC2vZ4) * 3) (u_lo := 3.5129050) (bhi := 0.7226749) (thi := 0.5110081) (v_hi := 0.1708820)
    (by norm_num) (by linarith only [c14l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a15 := naSignedV_lt (u := Real.sqrt (2 + 2 * naC2vR2 * naC2vX4 - 2 * naC2vZ2 * naC2vZ4) * 3) (u_lo := 5.1970378) (bhi := 0.6020049) (thi := 0.4256815) (v_hi := 0.1346350)
    (by norm_num) (by linarith only [c15l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a16 := naSignedV_lt (u := Real.sqrt (2 - 2 * naC2vR3 * naC2vY4 - 2 * naC2vZ3 * naC2vZ4) * 3) (u_lo := 3.3648184) (bhi := 0.7371313) (thi := 0.5212303) (v_hi := 0.1748716)
    (by norm_num) (by linarith only [c16l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a17 := naSignedV_lt (u := Real.sqrt (2 + 2 * naC2vR3 * naC2vY4 - 2 * naC2vZ3 * naC2vZ4) * 3) (u_lo := 5.4371663) (bhi := 0.5892956) (thi := 0.4166947) (v_hi := 0.1305907)
    (by norm_num) (by linarith only [c17l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a18 := naSignedV_lt (u := 2 * naC2vR2 * 3) (u_lo := 5.0003513) (bhi := 0.6130526) (thi := 0.4334934) (v_hi := 0.1381256)
    (by norm_num) (by linarith only [c18l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a19 := naSignedV_lt (u := Real.sqrt (2 - 2 * naC2vZ2 * naC2vZ3) * 3) (u_lo := 3.1594493) (bhi := 0.7587056) (thi := 0.5364856) (v_hi := 0.1806522)
    (by norm_num) (by linarith only [c19l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a20 := naSignedV_lt (u := 2 * naC2vR3 * 3) (u_lo := 3.5518576) (bhi := 0.7190123) (thi := 0.5084182) (v_hi := 0.1698571)
    (by norm_num) (by linarith only [c20l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := naSignedV_gt (u := Real.sqrt (2 * (1 - naC5vH1)) * 3) (u_hi := 3.3019821) (blo := 0.7435330) (tlo := 0.5257575) (v_lo := 0.1766086)
    (by linarith only [p1l]) (by linarith only [p1h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2 := naSignedV_gt (u := Real.sqrt (2 * (1 + naC5vH2)) * 3) (u_hi := 5.3480286) (blo := 0.5939169) (tlo := 0.4199629) (v_lo := 0.1320643)
    (by linarith only [p2l]) (by linarith only [p2h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b3 := naSignedV_gt (u := 2 * naC5vB1 * Real.sin (π / 5) * 3) (u_hi := 3.2410263) (blo := 0.7499080) (tlo := 0.5302653) (v_lo := 0.1783204)
    (by linarith only [p3l]) (by linarith only [p3h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b4 := naSignedV_gt (u := 2 * naC5vB1 * Real.sin (2 * π / 5) * 3) (u_hi := 5.2440881) (blo := 0.5994480) (tlo := 0.4238740) (v_lo := 0.1338234)
    (by linarith only [p4l]) (by linarith only [p4h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b5 := naSignedV_gt (u := 2 * naC5vB2 * Real.sin (π / 5) * 3) (u_hi := 2.8501466) (blo := 0.7951265) (tlo := 0.5622396) (v_lo := 0.1899081)
    (by linarith only [p5l]) (by linarith only [p5h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b6 := naSignedV_gt (u := 2 * naC5vB2 * Real.sin (2 * π / 5) * 3) (u_hi := 4.6116316) (blo := 0.6368081) (tlo := 0.4502916) (v_lo := 0.1455376)
    (by linarith only [p6l]) (by linarith only [p6h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b7 := naSignedV_gt (u := Real.sqrt (2 + 2 * naC5vH1 * naC5vH2 - 2 * naC5vB1 * naC5vB2 * Real.cos (π / 5)) * 3) (u_hi := 3.3711375) (blo := 0.7364948) (tlo := 0.5207807) (v_lo := 0.1746975)
    (by linarith only [p7l]) (by linarith only [p7h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b8 := naSignedV_gt (u := Real.sqrt (2 + 2 * naC5vH1 * naC5vH2 - 2 * naC5vB1 * naC5vB2 * Real.cos (3 * π / 5)) * 3) (u_hi := 5.1294220) (blo := 0.6057332) (tlo := 0.4283183) (v_lo := 0.1358155)
    (by linarith only [p8l]) (by linarith only [p8h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b9 := naSignedV_gt (u := Real.sqrt (2 + 2 * naC5vH1 * naC5vH2 + 2 * naC5vB1 * naC5vB2) * 3) (u_hi := 5.9622439) (blo := 0.5640969) (tlo := 0.3988770) (v_lo := 0.1224986)
    (by linarith only [p9l]) (by linarith only [p9h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold naPolyVC2v naPolyVC5v
  linarith only [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10,
    a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    b1, b2, b3, b4, b5, b6, b7, b8, b9]

/-- Far-field ordering (`x = 3`): `{\cal V}_{C5v}(3) < {\cal V}_{D9h}(3)`. -/
private lemma sodium_poly_far_c5v_d9h : naPolyVC5v 3 < naPolyVD9h 3 := by
  obtain ⟨_, _, _, _, p1l, _, p2l, _, p3l, _, p4l, _, p5l, _, p6l, _, p7l, _, p8l, _, p9l, _,
    d2l, d2h, d3l, d3h, d4l, d4h, d5l, d5h, d6l, d6h⟩ := sodium_c5v_d9h_chord_bounds
  have a1 := naSignedV_lt (u := Real.sqrt (2 * (1 - naC5vH1)) * 3) (u_lo := 3.3019280) (bhi := 0.7435404) (thi := 0.5257622) (v_hi := 0.1766109)
    (by norm_num) (by linarith only [p1l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a2 := naSignedV_lt (u := Real.sqrt (2 * (1 + naC5vH2)) * 3) (u_lo := 5.3479745) (bhi := 0.5939215) (thi := 0.4199657) (v_hi := 0.1320660)
    (by norm_num) (by linarith only [p2l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a3 := naSignedV_lt (u := 2 * naC5vB1 * Real.sin (π / 5) * 3) (u_lo := 3.2409722) (bhi := 0.7499155) (thi := 0.5302701) (v_hi := 0.1783227)
    (by norm_num) (by linarith only [p3l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a4 := naSignedV_lt (u := 2 * naC5vB1 * Real.sin (2 * π / 5) * 3) (u_lo := 5.2440340) (bhi := 0.5994525) (thi := 0.4238767) (v_hi := 0.1338252)
    (by norm_num) (by linarith only [p4l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a5 := naSignedV_lt (u := 2 * naC5vB2 * Real.sin (π / 5) * 3) (u_lo := 2.8500925) (bhi := 0.7951350) (thi := 0.5622451) (v_hi := 0.1899105)
    (by norm_num) (by linarith only [p5l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a6 := naSignedV_lt (u := 2 * naC5vB2 * Real.sin (2 * π / 5) * 3) (u_lo := 4.6115775) (bhi := 0.6368134) (thi := 0.4502948) (v_hi := 0.1455395)
    (by norm_num) (by linarith only [p6l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a7 := naSignedV_lt (u := Real.sqrt (2 + 2 * naC5vH1 * naC5vH2 - 2 * naC5vB1 * naC5vB2 * Real.cos (π / 5)) * 3) (u_lo := 3.3710834) (bhi := 0.7365020) (thi := 0.5207853) (v_hi := 0.1746998)
    (by norm_num) (by linarith only [p7l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a8 := naSignedV_lt (u := Real.sqrt (2 + 2 * naC5vH1 * naC5vH2 - 2 * naC5vB1 * naC5vB2 * Real.cos (3 * π / 5)) * 3) (u_lo := 5.1293679) (bhi := 0.6057379) (thi := 0.4283211) (v_hi := 0.1358173)
    (by norm_num) (by linarith only [p8l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a9 := naSignedV_lt (u := Real.sqrt (2 + 2 * naC5vH1 * naC5vH2 + 2 * naC5vB1 * naC5vB2) * 3) (u_lo := 5.9621898) (bhi := 0.5641010) (thi := 0.3988794) (v_hi := 0.1225002)
    (by norm_num) (by linarith only [p9l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := naSignedV_gt (u := 2 * 3) (u_hi := 6.0000500) (blo := 0.5624052) (tlo := 0.3976808) (v_lo := 0.1219526)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2 := naSignedV_gt (u := Real.sqrt 2 * 3) (u_hi := 4.2426907) (blo := 0.6621271) (tlo := 0.4681948) (v_lo := 0.1532707)
    (by linarith only [d2l]) (by linarith only [d2h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b3 := naSignedV_gt (u := 2 * Real.sin (π / 9) * 3) (u_hi := 2.0521709) (blo := 0.9207613) (tlo := 0.6510768) (v_lo := 0.2164588)
    (by linarith only [d3l]) (by linarith only [d3h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b4 := naSignedV_gt (u := 2 * Real.sin (2 * π / 9) * 3) (u_hi := 3.8567757) (blo := 0.6921503) (tlo := 0.4894244) (v_lo := 0.1621741)
    (by linarith only [d4l]) (by linarith only [d4h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b5 := naSignedV_gt (u := 2 * Real.sin (3 * π / 9) * 3) (u_hi := 5.1962025) (blo := 0.6020487) (tlo := 0.4257130) (v_lo := 0.1346486)
    (by linarith only [d5l]) (by linarith only [d5h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b6 := naSignedV_gt (u := 2 * Real.sin (4 * π / 9) * 3) (u_hi := 5.9088966) (blo := 0.5665101) (tlo := 0.4005834) (v_lo := 0.1232770)
    (by linarith only [d6l]) (by linarith only [d6h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold naPolyVC5v naPolyVD9h
  linarith only [a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6]

/-- Outer signed-well inversion (`x = 1.12`): `{\cal V}_{D9h}(1.12) < {\cal V}_{C5v}(1.12)`. -/
private lemma sodium_poly_well_d9h_c5v : naPolyVD9h 1.12 < naPolyVC5v 1.12 := by
  obtain ⟨_, _, _, _, p1l, p1h, p2l, p2h, p3l, p3h, p4l, p4h,
    p5l, p5h, p6l, p6h, p7l, p7h, p8l, p8h, p9l, p9h,
    d2l, _, d3l, _, d4l, _, d5l, _, d6l, _⟩ := sodium_c5v_d9h_chord_bounds
  have a1 := naSignedV_lt (u := 2 * 1.12) (u_lo := 2.2399500) (bhi := 0.8858468) (thi := 0.6263880) (v_hi := 0.2099550)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a2 := naSignedV_lt (u := Real.sqrt 2 * 1.12) (u_lo := 1.5838691) (bhi := 1.0301624) (thi := 0.7284346) (v_hi := 0.2324578)
    (by norm_num) (by linarith only [d2l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a3 := naSignedV_lt (u := 2 * Real.sin (π / 9) * 1.12) (u_lo := 0.7660751) (bhi := 1.3840206) (thi := 0.9786501) (v_hi := 0.2497029)
    (by norm_num) (by linarith only [d3l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a4 := naSignedV_lt (u := 2 * Real.sin (2 * π / 9) * 1.12) (u_lo := 1.4397942) (bhi := 1.0727269) (thi := 0.7585322) (v_hi := 0.2369783)
    (by norm_num) (by linarith only [d4l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a5 := naSignedV_lt (u := 2 * Real.sin (3 * π / 9) * 1.12) (u_lo := 1.9398469) (bhi := 0.9437613) (thi := 0.6673398) (v_hi := 0.2203695)
    (by norm_num) (by linarith only [d5l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a6 := naSignedV_lt (u := 2 * Real.sin (4 * π / 9) * 1.12) (u_lo := 2.2059193) (bhi := 0.8918768) (thi := 0.6306519) (v_hi := 0.2111272)
    (by norm_num) (by linarith only [d6l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := naSignedV_gt (u := Real.sqrt (2 * (1 - naC5vH1)) * 1.12) (u_hi := 1.2327885) (blo := 1.1445921) (tlo := 0.8093491) (v_lo := 0.2426969)
    (by linarith only [p1l]) (by linarith only [p1h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2 := naSignedV_gt (u := Real.sqrt (2 * (1 + naC5vH2)) * 1.12) (u_hi := 1.9966459) (blo := 0.9319145) (tlo := 0.6589633) (v_lo := 0.2183920)
    (by linarith only [p2l]) (by linarith only [p2h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b3 := naSignedV_gt (u := 2 * naC5vB1 * Real.sin (π / 5) * 1.12) (u_hi := 1.2100317) (blo := 1.1534318) (tlo := 0.8155997) (v_lo := 0.2432503)
    (by linarith only [p3l]) (by linarith only [p3h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b4 := naSignedV_gt (u := 2 * naC5vB1 * Real.sin (2 * π / 5) * 1.12) (u_hi := 1.9578414) (blo := 0.9399575) (tlo := 0.6646506) (v_lo := 0.2197429)
    (by linarith only [p4l]) (by linarith only [p4h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b5 := naSignedV_gt (u := 2 * naC5vB2 * Real.sin (π / 5) * 1.12) (u_hi := 1.0641033) (blo := 1.2156259) (tlo := 0.8595776) (v_lo := 0.2463437)
    (by linarith only [p5l]) (by linarith only [p5h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b6 := naSignedV_gt (u := 2 * naC5vB2 * Real.sin (2 * π / 5) * 1.12) (u_hi := 1.7217243) (blo := 0.9939194) (tlo := 0.7028074) (v_lo := 0.2278776)
    (by linarith only [p6l]) (by linarith only [p6h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b7 := naSignedV_gt (u := Real.sqrt (2 + 2 * naC5vH1 * naC5vH2 - 2 * naC5vB1 * naC5vB2 * Real.cos (π / 5)) * 1.12) (u_hi := 1.2586066) (blo := 1.1348121) (tlo := 0.8024336) (v_lo := 0.2420485)
    (by linarith only [p7l]) (by linarith only [p7h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b8 := naSignedV_gt (u := Real.sqrt (2 + 2 * naC5vH1 * naC5vH2 - 2 * naC5vB1 * naC5vB2 * Real.cos (3 * π / 5)) * 1.12) (u_hi := 1.9150327) (blo := 0.9490804) (tlo := 0.6711014) (v_lo := 0.2212313)
    (by linarith only [p8l]) (by linarith only [p8h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b9 := naSignedV_gt (u := Real.sqrt (2 + 2 * naC5vH1 * naC5vH2 + 2 * naC5vB1 * naC5vB2) * 1.12) (u_hi := 2.2259529) (blo := 0.8883103) (tlo := 0.6281305) (v_lo := 0.2104360)
    (by linarith only [p9l]) (by linarith only [p9h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold naPolyVD9h naPolyVC5v
  linarith only [a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6, b7, b8, b9]

/-- Outer signed-well inversion (`x = 1.12`): `{\cal V}_{C5v}(1.12) < {\cal V}_{C2v}(1.12)`. -/
private lemma sodium_poly_well_c5v_c2v : naPolyVC5v 1.12 < naPolyVC2v 1.12 := by
  obtain ⟨c1l, c1h, c2l, c2h, c3l, c3h, c4l, c4h, c5l, c5h,
    c6l, c6h, c7l, c7h, c8l, c8h, c9l, c9h, c10l, c10h,
    c11l, c11h, c12l, c12h, c13l, c13h, c14l, c14h, c15l, c15h,
    c16l, c16h, c17l, c17h, c18l, c18h, c19l, c19h, c20l, c20h⟩ := sodium_c2v_chord_bounds
  obtain ⟨_, _, _, _, p1l, _, p2l, _, p3l, _, p4l, _, p5l, _, p6l, _, p7l, _, p8l, _, p9l, _, _⟩ :=
    sodium_c5v_d9h_chord_bounds
  have a1 := naSignedV_lt (u := Real.sqrt (2 * (1 - naC5vH1)) * 1.12) (u_lo := 1.2327364) (bhi := 1.1446139) (thi := 0.8093640) (v_hi := 0.2426986)
    (by norm_num) (by linarith only [p1l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a2 := naSignedV_lt (u := Real.sqrt (2 * (1 + naC5vH2)) * 1.12) (u_lo := 1.9965938) (bhi := 0.9319268) (thi := 0.6589715) (v_hi := 0.2183945)
    (by norm_num) (by linarith only [p2l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a3 := naSignedV_lt (u := 2 * naC5vB1 * Real.sin (π / 5) * 1.12) (u_lo := 1.2099796) (bhi := 1.1534540) (thi := 0.8156149) (v_hi := 0.2432520)
    (by norm_num) (by linarith only [p3l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a4 := naSignedV_lt (u := 2 * naC5vB1 * Real.sin (2 * π / 5) * 1.12) (u_lo := 1.9577893) (bhi := 0.9399701) (thi := 0.6646590) (v_hi := 0.2197453)
    (by norm_num) (by linarith only [p4l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a5 := naSignedV_lt (u := 2 * naC5vB2 * Real.sin (π / 5) * 1.12) (u_lo := 1.0640512) (bhi := 1.2156517) (thi := 0.8595953) (v_hi := 0.2463451)
    (by norm_num) (by linarith only [p5l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a6 := naSignedV_lt (u := 2 * naC5vB2 * Real.sin (2 * π / 5) * 1.12) (u_lo := 1.7216722) (bhi := 0.9939341) (thi := 0.7028173) (v_hi := 0.2278799)
    (by norm_num) (by linarith only [p6l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a7 := naSignedV_lt (u := Real.sqrt (2 + 2 * naC5vH1 * naC5vH2 - 2 * naC5vB1 * naC5vB2 * Real.cos (π / 5)) * 1.12) (u_lo := 1.2585545) (bhi := 1.1348332) (thi := 0.8024480) (v_hi := 0.2420503)
    (by norm_num) (by linarith only [p7l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a8 := naSignedV_lt (u := Real.sqrt (2 + 2 * naC5vH1 * naC5vH2 - 2 * naC5vB1 * naC5vB2 * Real.cos (3 * π / 5)) * 1.12) (u_lo := 1.9149806) (bhi := 0.9490932) (thi := 0.6711100) (v_hi := 0.2212337)
    (by norm_num) (by linarith only [p8l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a9 := naSignedV_lt (u := Real.sqrt (2 + 2 * naC5vH1 * naC5vH2 + 2 * naC5vB1 * naC5vB2) * 1.12) (u_lo := 2.2259008) (bhi := 0.8883212) (thi := 0.6281377) (v_hi := 0.2104385)
    (by norm_num) (by linarith only [p9l]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := naSignedV_gt (u := Real.sqrt (2 * (1 - naC2vZ1)) * 1.12) (u_hi := 1.1027248) (blo := 1.1981598) (tlo := 0.8472272) (v_lo := 0.2456075)
    (by linarith only [c1l]) (by linarith only [c1h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2 := naSignedV_gt (u := Real.sqrt (2 * (1 - naC2vZ4)) * 1.12) (u_hi := 1.4444463) (blo := 1.0712656) (tlo := 0.7574994) (v_lo := 0.2368375)
    (by linarith only [c2l]) (by linarith only [c2h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b3 := naSignedV_gt (u := Real.sqrt (2 * (1 - naC2vZ2)) * 1.12) (u_hi := 1.9736705) (blo := 0.9366511) (tlo := 0.6623126) (v_lo := 0.2191920)
    (by linarith only [c3l]) (by linarith only [c3h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b4 := naSignedV_gt (u := Real.sqrt (2 * (1 - naC2vZ3)) * 1.12) (u_hi := 2.1285649) (blo := 0.9060588) (tlo := 0.6406806) (v_lo := 0.2138034)
    (by linarith only [c4l]) (by linarith only [c4h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b5 := naSignedV_gt (u := 2 * naC2vR1 * 1.12) (u_hi := 1.9196946) (blo := 0.9480737) (tlo := 0.6703896) (v_lo := 0.2210693)
    (by linarith only [c5l]) (by linarith only [c5h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b6 := naSignedV_gt (u := Real.sqrt (2 - 2 * naC2vR1 * naC2vX4 - 2 * naC2vZ1 * naC2vZ4) * 1.12) (u_hi := 1.1135252) (blo := 1.1934132) (tlo := 0.8438708) (v_lo := 0.2453904)
    (by linarith only [c6l]) (by linarith only [c6h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b7 := naSignedV_gt (u := Real.sqrt (2 + 2 * naC2vR1 * naC2vX4 - 2 * naC2vZ1 * naC2vZ4) * 1.12) (u_hi := 1.8282128) (blo := 0.9684418) (tlo := 0.6847920) (v_lo := 0.2242367)
    (by linarith only [c7l]) (by linarith only [c7h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b8 := naSignedV_gt (u := Real.sqrt (2 - 2 * naC2vR1 * naC2vR2 - 2 * naC2vZ1 * naC2vZ2) * 1.12) (u_hi := 1.1964416) (blo := 1.1588125) (tlo := 0.8194044) (v_lo := 0.2435723)
    (by linarith only [c8l]) (by linarith only [c8h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b9 := naSignedV_gt (u := Real.sqrt (2 + 2 * naC2vR1 * naC2vR2 - 2 * naC2vZ1 * naC2vZ2) * 1.12) (u_hi := 2.2394547) (blo := 0.8859320) (tlo := 0.6264488) (v_lo := 0.2099714)
    (by linarith only [c9l]) (by linarith only [c9h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b10 := naSignedV_gt (u := Real.sqrt (2 - 2 * naC2vZ1 * naC2vZ3) * 1.12) (u_hi := 1.8843429) (blo := 0.9557890) (tlo := 0.6758451) (v_lo := 0.2222962)
    (by linarith only [c10l]) (by linarith only [c10h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b11 := naSignedV_gt (u := 2 * naC2vX4 * 1.12) (u_hi := 1.0951882) (blo := 1.2015070) (tlo := 0.8495940) (v_lo := 0.2457561)
    (by linarith only [c11l]) (by linarith only [c11h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b12 := naSignedV_gt (u := 2 * naC2vY4 * 1.12) (u_hi := 1.9172770) (blo := 0.9485953) (tlo := 0.6707584) (v_lo := 0.2211533)
    (by linarith only [c12l]) (by linarith only [c12h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b13 := naSignedV_gt (u := 2 * Real.sqrt (1 - naC2vZ4 ^ 2) * 1.12) (u_hi := 2.2080275) (blo := 0.8914980) (tlo := 0.6303845) (v_lo := 0.2110539)
    (by linarith only [c13l]) (by linarith only [c13h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b14 := naSignedV_gt (u := Real.sqrt (2 - 2 * naC2vR2 * naC2vX4 - 2 * naC2vZ2 * naC2vZ4) * 1.12) (u_hi := 1.3114881) (blo := 1.1155586) (tlo := 0.7888193) (v_lo := 0.2406571)
    (by linarith only [c14l]) (by linarith only [c14h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b15 := naSignedV_gt (u := Real.sqrt (2 + 2 * naC2vR2 * naC2vX4 - 2 * naC2vZ2 * naC2vZ4) * 1.12) (u_hi := 1.9402310) (blo := 0.9436779) (tlo := 0.6672813) (v_lo := 0.2203555)
    (by linarith only [c15l]) (by linarith only [c15h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b16 := naSignedV_gt (u := Real.sqrt (2 - 2 * naC2vR3 * naC2vY4 - 2 * naC2vZ3 * naC2vZ4) * 1.12) (u_hi := 1.2562024) (blo := 1.1357120) (tlo := 0.8030699) (v_lo := 0.2421098)
    (by linarith only [c16l]) (by linarith only [c16h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b17 := naSignedV_gt (u := Real.sqrt (2 + 2 * naC2vR3 * naC2vY4 - 2 * naC2vZ3 * naC2vZ4) * 1.12) (u_hi := 2.0298790) (blo := 0.9251900) (tlo := 0.6542084) (v_lo := 0.2172348)
    (by linarith only [c17l]) (by linarith only [c17h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b18 := naSignedV_gt (u := 2 * naC2vR2 * 1.12) (u_hi := 1.8668014) (blo := 0.9596889) (tlo := 0.6786028) (v_lo := 0.2229038)
    (by linarith only [c18l]) (by linarith only [c18h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b19 := naSignedV_gt (u := Real.sqrt (2 - 2 * naC2vZ2 * naC2vZ3) * 1.12) (u_hi := 1.1795313) (blo := 1.1656172) (tlo := 0.8242161) (v_lo := 0.2439640)
    (by linarith only [c19l]) (by linarith only [c19h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b20 := naSignedV_gt (u := 2 * naC2vR3 * 1.12) (u_hi := 1.3260304) (blo := 1.1104379) (tlo := 0.7851984) (v_lo := 0.2402605)
    (by linarith only [c20l]) (by linarith only [c20h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold naPolyVC5v naPolyVC2v
  linarith only [a1, a2, a3, a4, a5, a6, a7, a8, a9,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,
    b11, b12, b13, b14, b15, b16, b17, b18, b19, b20]

/-- **Complete three-way signed-kernel ordering inversion for eleven charges (`C_{2v}`, `C_{5v}`, `D_{9h}`):**
1. At `x = 3` (far field), `{\cal V}_{C2v}(3) < {\cal V}_{C5v}(3) < {\cal V}_{D9h}(3)`.
2. At `x = 1.12` (outer signed well), the ordering inverts completely:
   `{\cal V}_{D9h}(1.12) < {\cal V}_{C5v}(1.12) < {\cal V}_{C2v}(1.12)`.
3. Every minimum inter-electron chord at the three stationary radii (`1.10940`, `1.10925`, `1.10370`)
   lies strictly outside the outermost time zero `r_{E,0}^{null}/ℓ_E < 0.54579`. -/
theorem sodium_eleven_charge_signed_kernel_reversal :
    naPolyVC2v 3 < naPolyVC5v 3 ∧ naPolyVC5v 3 < naPolyVD9h 3 ∧
      naPolyVD9h 1.12 < naPolyVC5v 1.12 ∧ naPolyVC5v 1.12 < naPolyVC2v 1.12 ∧
      (1.0848 : ℝ) < (2 * naC2vX4) * 1.10940 ∧
      (1.0538 : ℝ) < (2 * naC5vB2 * Real.sin (π / 5)) * 1.10925 ∧
      (0.7549 : ℝ) < (2 * Real.sin (π / 9)) * 1.10370 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c11l, _, _⟩ :=
    sodium_c2v_chord_bounds
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, p5l, _, _, _, _, _, _, _, _, _, _, _, d3l, _, _⟩ :=
    sodium_c5v_d9h_chord_bounds
  exact ⟨sodium_poly_far_c2v_c5v, sodium_poly_far_c5v_d9h,
    sodium_poly_well_d9h_c5v, sodium_poly_well_c5v_c2v,
    by nlinarith only [c11l], by nlinarith only [p5l], by nlinarith only [d3l]⟩

/-- Quadratic kinetic ratio at `Z = 11` (`ℏ²/(2 m_e ℓ_E²) / (11 k e²/(4 ℓ_E)) = 2 a₀ / (11 ℓ_E)`),
together with the relativistic ceiling `4 / (11 α) ∈ (49.831, 49.832)`. -/
theorem sodium_kinetic_exclusion_and_ceiling {ℏ me_ ke2 lE a0_ : ℝ}
    (hme : 0 < me_) (hke2 : 0 < ke2) (hlE : 0 < lE) (ha0 : a0_ = ℏ ^ 2 / (me_ * ke2)) :
    (ℏ ^ 2 / (2 * me_ * lE ^ 2)) / (11 * ke2 / (4 * lE)) = 2 * a0_ / (11 * lE) ∧
      (49.831 : ℝ) < 4 / (11 * alpha) ∧ 4 / (11 * alpha) < 49.832 := by
  refine ⟨?_, by norm_num [alpha], by norm_num [alpha]⟩
  rw [ha0]; field_simp [hme.ne', hke2.ne', hlE.ne']; ring

/-- **Relativistic Herbst–Salpeter lower bound (`-4078.33 eV` per electron, `-44.862 keV` for
`N = 11`) and `ℓ_Q` groove depth (`-2.868 × 10²⁷ eV/e`, `-3.155 × 10²⁸ eV` for `N = 11`) at
`Z = 11`:** certifies the >23-order-of-magnitude gap in Section 3 of `dst-011sodium.tex`. -/
theorem sodium_herbst_salpeter_and_groove_depth :
    let mc2_eV : ℝ := me * cLight ^ 2 / eCharge
    let eta_hs : ℝ := π * 11 * alpha / 2
    let hs_eV : ℝ := -mc2_eV * (1 - Real.sqrt (1 - eta_hs ^ 2))
    let lQ : ℝ := Real.sqrt (alpha * hbar * (6.67430e-11 : ℝ) / cLight ^ 3)
    let ke2 : ℝ := alpha * hbar * cLight
    let groove_eV : ℝ := -(11 * ke2 / (4 * lQ)) / eCharge
    (-4078.4 : ℝ) < hs_eV ∧ hs_eV < (-4078.2 : ℝ) ∧
      (-44.863 : ℝ) < 11 * hs_eV / 1000 ∧ 11 * hs_eV / 1000 < (-44.860 : ℝ) ∧
      (-2.869e27 : ℝ) < groove_eV ∧ groove_eV < (-2.867e27 : ℝ) ∧
      (-3.156e28 : ℝ) < 11 * groove_eV ∧ 11 * groove_eV < (-3.154e28 : ℝ) := by
  dsimp only
  have hmc2_lo : (510998.94 : ℝ) < me * cLight ^ 2 / eCharge := by norm_num [me, cLight, eCharge]
  have hmc2_hi : me * cLight ^ 2 / eCharge < (510998.96 : ℝ) := by norm_num [me, cLight, eCharge]
  have hpi_lo : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := pi_lt_d6
  have heta_lo : (0.1260890 : ℝ) < π * 11 * alpha / 2 := by dsimp only [alpha]; nlinarith only [hpi_lo]
  have heta_hi : π * 11 * alpha / 2 < (0.1260894 : ℝ) := by dsimp only [alpha]; nlinarith only [hpi_hi]
  have hsq_lo : (0.9920188 : ℝ) < Real.sqrt (1 - (π * 11 * alpha / 2) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith only [heta_lo, heta_hi]
  have hsq_hi : Real.sqrt (1 - (π * 11 * alpha / 2) ^ 2) < (0.9920190 : ℝ) := by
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
  have hhs_lo : (-4078.4 : ℝ) < -(me * cLight ^ 2 / eCharge) * (1 - Real.sqrt (1 - (π * 11 * alpha / 2) ^ 2)) := by
    nlinarith only [hmc2_hi, hsq_lo]
  have hhs_hi : -(me * cLight ^ 2 / eCharge) * (1 - Real.sqrt (1 - (π * 11 * alpha / 2) ^ 2)) < (-4078.2 : ℝ) := by
    nlinarith only [hmc2_lo, hsq_hi]
  have hg_lo : (-2.869e27 : ℝ) < -(11 * (alpha * hbar * cLight) /
      (4 * Real.sqrt (alpha * hbar * (6.67430e-11 : ℝ) / cLight ^ 3))) / eCharge := by
    rw [lt_div_iff₀ he_pos]
    have hpos : (11 * (alpha * hbar * cLight) /
        (4 * Real.sqrt (alpha * hbar * (6.67430e-11 : ℝ) / cLight ^ 3))) < 2.869e27 * eCharge := by
      rw [div_lt_iff₀ (by positivity)]
      dsimp only [eCharge]; nlinarith only [hke2_hi, hlQ_lo]
    linarith
  have hg_hi : -(11 * (alpha * hbar * cLight) /
      (4 * Real.sqrt (alpha * hbar * (6.67430e-11 : ℝ) / cLight ^ 3))) / eCharge < (-2.8675e27 : ℝ) := by
    rw [div_lt_iff₀ he_pos]
    have hpos : 2.8675e27 * eCharge < (11 * (alpha * hbar * cLight) /
        (4 * Real.sqrt (alpha * hbar * (6.67430e-11 : ℝ) / cLight ^ 3))) := by
      rw [lt_div_iff₀ (by positivity)]
      dsimp only [eCharge]; nlinarith only [hke2_lo, hlQ_hi]
    linarith
  exact ⟨hhs_lo, hhs_hi, by linarith only [hhs_lo], by linarith only [hhs_hi],
    hg_lo, by linarith only [hg_hi], by linarith only [hg_lo], by linarith only [hg_hi]⟩

/-! ### 3. Na XI (`²³Na¹⁰⁺`) exact Dirac spectrum and Lyman-α doublet -/

/-- Exact reduced-mass point-Coulomb Dirac binding energy formula (Eq. 13 of `dst-011sodium.tex`)
in eV for `Z = 11` at reduced-mass factor `η`. -/
noncomputable def naDiracBind (η : ℝ) (n : ℕ) (j : ℝ) : ℝ :=
  (me * η * cLight ^ 2 / eCharge) *
    (1 - 1 / Real.sqrt (1 + (11 * alpha / ((n : ℝ) - j - 1 / 2 +
      Real.sqrt ((j + 1 / 2) ^ 2 - (11 * alpha) ^ 2))) ^ 2))

/-- Quantitative `²³Na¹⁰⁺` spectroscopic brackets:
- ground Bohr radius `4.81082 pm`, nonrelativistic `1s` energy `-1646.24957 eV`;
- reduced-mass Dirac bindings `B_{1,1/2}^D = 1648.91002 eV` (`+0.20774 eV` above NIST `1648.702285 eV`),
  `B_{2,1/2}^D = 412.39392 eV`, `B_{2,3/2}^D = 411.72827 eV`, `2p` fine structure `0.66565 eV`;
- Lyman-α wavelengths `1.00215 nm` (`2p_{3/2} → 1s_{1/2}`) and `1.00269 nm` (`2p_{1/2} → 1s_{1/2}`),
  statistically weighted centroid `1.00233 nm`. -/
theorem sodium_ion_dirac_exact_brackets :
    let a_Na10p_pm : ℝ := (a0 * 1e12 / 11) / naEta23
    let E1s_nr : ℝ := -121 * naRy23
    let B1s : ℝ := naDiracBind naEta23 1 (1 / 2)
    let B2p12 : ℝ := naDiracBind naEta23 2 (1 / 2)
    let B2p32 : ℝ := naDiracBind naEta23 2 (3 / 2)
    let lam_32 : ℝ := hcNm / (B1s - B2p32)
    let lam_12 : ℝ := hcNm / (B1s - B2p12)
    let lam_wt : ℝ := (2 * lam_32 + lam_12) / 3
    4.81081 < a_Na10p_pm ∧ a_Na10p_pm < 4.81083 ∧
      -1646.2496 < E1s_nr ∧ E1s_nr < -1646.2495 ∧
      1648.9098 < B1s ∧ B1s < 1648.9103 ∧
      0.2075 < B1s - 1648.702285 ∧ B1s - 1648.702285 < 0.2080 ∧
      412.3937 < B2p12 ∧ B2p12 < 412.3941 ∧
      411.7280 < B2p32 ∧ B2p32 < 411.7285 ∧
      0.6655 < B2p12 - B2p32 ∧ B2p12 - B2p32 < 0.6658 ∧
      1.00214 < lam_32 ∧ lam_32 < 1.00216 ∧
      1.00268 < lam_12 ∧ lam_12 < 1.00270 ∧
      1.00232 < lam_wt ∧ lam_wt < 1.00234 := by
  dsimp only
  have hmc2_23_lo : (510986.74 : ℝ) < me * naEta23 * cLight ^ 2 / eCharge := by
    norm_num [me, naEta23, naM23, naTotalBindEv, cLight, eCharge, uAmu]
  have hmc2_23_hi : me * naEta23 * cLight ^ 2 / eCharge < (510986.76 : ℝ) := by
    norm_num [me, naEta23, naM23, naTotalBindEv, cLight, eCharge, uAmu]
  have hza2_lo : (0.0064434138 : ℝ) < (11 * alpha) ^ 2 := by norm_num [alpha]
  have hza2_hi : (11 * alpha) ^ 2 < (0.00644341395 : ℝ) := by norm_num [alpha]
  have hg1_lo : (0.9967730865 : ℝ) < Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (11 * alpha) ^ 2) := by
    rw [lt_sqrt (by norm_num)]; linarith only [hza2_hi]
  have hg1_hi : Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (11 * alpha) ^ 2) < (0.99677308665 : ℝ) := by
    rw [sqrt_lt' (by norm_num)]; linarith only [hza2_lo]
  have hg2_lo : (1.9983884972 : ℝ) < Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (11 * alpha) ^ 2) := by
    rw [lt_sqrt (by norm_num)]; linarith only [hza2_hi]
  have hg2_hi : Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (11 * alpha) ^ 2) < (1.99838849735 : ℝ) := by
    rw [sqrt_lt' (by norm_num)]; linarith only [hza2_lo]
  have h1s_id : naDiracBind naEta23 1 (1 / 2) =
      (me * naEta23 * cLight ^ 2 / eCharge) * (1 - Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (11 * alpha) ^ 2)) := by
    unfold naDiracBind
    set g1 := Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (11 * alpha) ^ 2)
    have hg1_pos : 0 < g1 := lt_trans (by norm_num) hg1_lo
    have hg1_sq : g1 ^ 2 = 1 - (11 * alpha) ^ 2 := by
      dsimp [g1]; rw [Real.sq_sqrt (by linarith only [hza2_hi])]; ring
    have hdenom : (1 : ℝ) - 1 / 2 - 1 / 2 + g1 = g1 := by ring
    have hrad : 1 + (11 * alpha / g1) ^ 2 = (1 / g1) ^ 2 := by
      field_simp [hg1_pos.ne']; linarith only [hg1_sq]
    have hsq : Real.sqrt (1 + (11 * alpha / g1) ^ 2) = 1 / g1 := by
      rw [hrad, Real.sqrt_sq (by positivity)]
    have hsimp : 1 / (1 / g1) = g1 := by field_simp [hg1_pos.ne']
    simp only [Nat.cast_one]; rw [hdenom, hsq, hsimp]
  have hB1s_lo : (1648.9098 : ℝ) < naDiracBind naEta23 1 (1 / 2) := by
    rw [h1s_id]; nlinarith only [hmc2_23_lo, hg1_hi]
  have hB1s_hi : naDiracBind naEta23 1 (1 / 2) < (1648.9102 : ℝ) := by
    rw [h1s_id]; nlinarith only [hmc2_23_hi, hg1_lo]
  have h2p12_id : naDiracBind naEta23 2 (1 / 2) =
      (me * naEta23 * cLight ^ 2 / eCharge) *
        (1 - Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (11 * alpha) ^ 2)) / 2)) := by
    unfold naDiracBind
    set g1 := Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (11 * alpha) ^ 2)
    have hg1_pos : 0 < 1 + g1 := by linarith only [hg1_lo]
    have hg1_sq : g1 ^ 2 = 1 - (11 * alpha) ^ 2 := by
      dsimp [g1]; rw [Real.sq_sqrt (by linarith only [hza2_hi])]; ring
    have hdenom : (2 : ℝ) - 1 / 2 - 1 / 2 + g1 = 1 + g1 := by ring
    have hrad : 1 + (11 * alpha / (1 + g1)) ^ 2 = 2 / (1 + g1) := by
      field_simp [hg1_pos.ne']; nlinarith only [hg1_sq]
    have hinv : 1 / Real.sqrt (2 / (1 + g1)) = Real.sqrt ((1 + g1) / 2) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_div hg1_pos.le]
      have h2ne : Real.sqrt 2 ≠ 0 := by positivity
      have hgne : Real.sqrt (1 + g1) ≠ 0 := by positivity
      field_simp [h2ne, hgne]
    simp only [Nat.cast_ofNat]; rw [hdenom, hrad, hinv]
  have hs2p12_lo : (0.9991929459 : ℝ) <
      Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (11 * alpha) ^ 2)) / 2) := by
    rw [lt_sqrt (by norm_num)]; linarith only [hg1_lo]
  have hs2p12_hi : Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (11 * alpha) ^ 2)) / 2) <
      (0.99919294605 : ℝ) := by
    rw [sqrt_lt' (by norm_num)]; linarith only [hg1_hi]
  have hB2p12_lo : (412.3937 : ℝ) < naDiracBind naEta23 2 (1 / 2) := by
    rw [h2p12_id]; nlinarith only [hmc2_23_lo, hs2p12_hi]
  have hB2p12_hi : naDiracBind naEta23 2 (1 / 2) < (412.3941 : ℝ) := by
    rw [h2p12_id]; nlinarith only [hmc2_23_hi, hs2p12_lo]
  have h2p32_id : naDiracBind naEta23 2 (3 / 2) =
      (me * naEta23 * cLight ^ 2 / eCharge) *
        (1 - Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (11 * alpha) ^ 2) / 2) := by
    unfold naDiracBind
    set g2 := Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (11 * alpha) ^ 2)
    have hg2_pos : 0 < g2 := lt_trans (by norm_num) hg2_lo
    have hg2_sq : g2 ^ 2 = 4 - (11 * alpha) ^ 2 := by
      dsimp [g2]; rw [Real.sq_sqrt (by linarith only [hza2_hi])]; ring
    have hdenom : (2 : ℝ) - 3 / 2 - 1 / 2 + g2 = g2 := by ring
    have hrad : 1 + (11 * alpha / g2) ^ 2 = (2 / g2) ^ 2 := by
      field_simp [hg2_pos.ne']; linarith only [hg2_sq]
    have hsq : Real.sqrt (1 + (11 * alpha / g2) ^ 2) = 2 / g2 := by
      rw [hrad, Real.sqrt_sq (by positivity)]
    have hsimp : 1 / (2 / g2) = g2 / 2 := by field_simp [hg2_pos.ne']
    simp only [Nat.cast_ofNat]; rw [hdenom, hsq, hsimp]
  have hB2p32_lo : (411.7280 : ℝ) < naDiracBind naEta23 2 (3 / 2) := by
    rw [h2p32_id]; nlinarith only [hmc2_23_lo, hg2_hi]
  have hB2p32_hi : naDiracBind naEta23 2 (3 / 2) < (411.7285 : ℝ) := by
    rw [h2p32_id]; nlinarith only [hmc2_23_hi, hg2_lo]
  have hfs_lo : (0.6655 : ℝ) < naDiracBind naEta23 2 (1 / 2) - naDiracBind naEta23 2 (3 / 2) := by
    rw [h2p12_id, h2p32_id]
    have hgap : (0.0000013025 : ℝ) <
        Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (11 * alpha) ^ 2) / 2 -
        Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (11 * alpha) ^ 2)) / 2) := by
      linarith only [hs2p12_hi, hg2_lo]
    have hfac :
        (me * naEta23 * cLight ^ 2 / eCharge) *
          (1 - Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (11 * alpha) ^ 2)) / 2)) -
        (me * naEta23 * cLight ^ 2 / eCharge) *
          (1 - Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (11 * alpha) ^ 2) / 2) =
        (me * naEta23 * cLight ^ 2 / eCharge) *
          (Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (11 * alpha) ^ 2) / 2 -
           Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (11 * alpha) ^ 2)) / 2)) := by ring
    rw [hfac]; nlinarith only [hmc2_23_lo, hgap]
  have hfs_hi : naDiracBind naEta23 2 (1 / 2) - naDiracBind naEta23 2 (3 / 2) < (0.6658 : ℝ) := by
    rw [h2p12_id, h2p32_id]
    have hgap :
        Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (11 * alpha) ^ 2) / 2 -
        Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (11 * alpha) ^ 2)) / 2) <
        (0.0000013028 : ℝ) := by
      linarith only [hs2p12_lo, hg2_hi]
    have hfac :
        (me * naEta23 * cLight ^ 2 / eCharge) *
          (1 - Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (11 * alpha) ^ 2)) / 2)) -
        (me * naEta23 * cLight ^ 2 / eCharge) *
          (1 - Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (11 * alpha) ^ 2) / 2) =
        (me * naEta23 * cLight ^ 2 / eCharge) *
          (Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (11 * alpha) ^ 2) / 2 -
           Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (11 * alpha) ^ 2)) / 2)) := by ring
    rw [hfac]; nlinarith only [hmc2_23_hi, hgap]
  have hhc_lo : (1239.8419 : ℝ) < hcNm := by norm_num [hcNm, hPlanck, cLight, eCharge]
  have hhc_hi : hcNm < (1239.8420 : ℝ) := by norm_num [hcNm, hPlanck, cLight, eCharge]
  have hd32_lo : (1237.181 : ℝ) < naDiracBind naEta23 1 (1 / 2) - naDiracBind naEta23 2 (3 / 2) := by
    linarith only [hB1s_lo, hB2p32_hi]
  have hd32_hi : naDiracBind naEta23 1 (1 / 2) - naDiracBind naEta23 2 (3 / 2) < (1237.183 : ℝ) := by
    linarith only [hB1s_hi, hB2p32_lo]
  have hd12_lo : (1236.515 : ℝ) < naDiracBind naEta23 1 (1 / 2) - naDiracBind naEta23 2 (1 / 2) := by
    linarith only [hB1s_lo, hB2p12_hi]
  have hd12_hi : naDiracBind naEta23 1 (1 / 2) - naDiracBind naEta23 2 (1 / 2) < (1236.517 : ℝ) := by
    linarith only [hB1s_hi, hB2p12_lo]
  have hlam32_lo : (1.00214 : ℝ) < hcNm / (naDiracBind naEta23 1 (1 / 2) - naDiracBind naEta23 2 (3 / 2)) := by
    rw [lt_div_iff₀ (by linarith only [hd32_lo])]; nlinarith only [hhc_lo, hd32_hi]
  have hlam32_hi : hcNm / (naDiracBind naEta23 1 (1 / 2) - naDiracBind naEta23 2 (3 / 2)) < (1.00216 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hd32_lo])]; nlinarith only [hhc_hi, hd32_lo]
  have hlam12_lo : (1.00268 : ℝ) < hcNm / (naDiracBind naEta23 1 (1 / 2) - naDiracBind naEta23 2 (1 / 2)) := by
    rw [lt_div_iff₀ (by linarith only [hd12_lo])]; nlinarith only [hhc_lo, hd12_hi]
  have hlam12_hi : hcNm / (naDiracBind naEta23 1 (1 / 2) - naDiracBind naEta23 2 (1 / 2)) < (1.00270 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hd12_lo])]; nlinarith only [hhc_hi, hd12_lo]
  exact ⟨by norm_num [a0, hbar, me, cLight, alpha, naEta23, naM23, naTotalBindEv, eCharge, uAmu],
    by norm_num [a0, hbar, me, cLight, alpha, naEta23, naM23, naTotalBindEv, eCharge, uAmu],
    by obtain ⟨_, hRy_hi⟩ := naRy23_bounds; linarith,
    by obtain ⟨hRy_lo, _⟩ := naRy23_bounds; linarith,
    hB1s_lo, by linarith only [hB1s_hi], by linarith only [hB1s_lo], by linarith only [hB1s_hi],
    hB2p12_lo, hB2p12_hi, hB2p32_lo, hB2p32_hi, hfs_lo, hfs_hi,
    hlam32_lo, hlam32_hi, hlam12_lo, hlam12_hi,
    by linarith only [hlam32_lo, hlam12_lo], by linarith only [hlam32_hi, hlam12_hi]⟩

/-! ### 4. Twelve/thirteen-body center-of-mass separation and eleven-stage Curie sequence -/

/-- Exact twelve-body (`Z = 11`, `N = 11`, `C(11, 2) = 55` mass-polarization pairs) center-of-mass
kinetic-energy separation for neutral sodium. -/
theorem sodium_twelve_body_cm_kinetic {M m : ℝ} (hM : 0 < M) (hm : 0 < m)
    (P : Fin 3 → ℝ) (p : Fin 11 → Fin 3 → ℝ) :
    let Mtot := M + (11 : ℝ) * m
    let μ := m * M / (m + M)
    let pR : Fin 3 → ℝ := fun k => (M / Mtot) * P k - ∑ i : Fin 11, p i k
    let px : Fin 11 → Fin 3 → ℝ := fun i k => (m / Mtot) * P k + p i k
    (∑ k : Fin 3, pR k ^ 2) / (2 * M) +
      (∑ i : Fin 11, ∑ k : Fin 3, px i k ^ 2) / (2 * m) =
    (∑ k : Fin 3, P k ^ 2) / (2 * Mtot) +
      (∑ i : Fin 11, ∑ k : Fin 3, p i k ^ 2) / (2 * μ) +
      (∑ i : Fin 11, ∑ j : Fin 11, if i < j then ∑ k : Fin 3, p i k * p j k else 0) / M := by
  simpa using fluorine_n_body_cm_kinetic (N := 11) hM hm P p

/-- Exact thirteen-body (`Z = 11`, `N = 12`, `C(12, 2) = 66` mass-polarization pairs) center-of-mass
kinetic-energy separation for the sodium anion `Na⁻`. -/
theorem sodium_anion_thirteen_body_cm_kinetic {M m : ℝ} (hM : 0 < M) (hm : 0 < m)
    (P : Fin 3 → ℝ) (p : Fin 12 → Fin 3 → ℝ) :
    Nat.choose 12 2 = 66 ∧
      (let Mtot := M + (12 : ℝ) * m
       let μ := m * M / (m + M)
       let pR : Fin 3 → ℝ := fun k => (M / Mtot) * P k - ∑ i : Fin 12, p i k
       let px : Fin 12 → Fin 3 → ℝ := fun i k => (m / Mtot) * P k + p i k
       (∑ k : Fin 3, pR k ^ 2) / (2 * M) +
         (∑ i : Fin 12, ∑ k : Fin 3, px i k ^ 2) / (2 * m) =
       (∑ k : Fin 3, P k ^ 2) / (2 * Mtot) +
         (∑ i : Fin 12, ∑ k : Fin 3, p i k ^ 2) / (2 * μ) +
         (∑ i : Fin 12, ∑ j : Fin 12, if i < j then ∑ k : Fin 3, p i k * p j k else 0) / M) := by
  exact ⟨by decide, by simpa using fluorine_n_body_cm_kinetic (N := 12) hM hm P p⟩

/-- Exact eleven-stage squared electronic Curie moment sequence
`(3, 0, 3, 0, 1/3, 0, 15, 27/2, 20/3, 0, 3)` from `Na¹⁰⁺ (1s ²S_{1/2})` through closed-core
`Na⁺ (2p⁶ ¹S₀)` to neutral `Na ([Ne] 3s ²S_{1/2})`. -/
theorem sodium_eleven_stage_curie_sequence :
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
      (landeG 0 (1 / 2) (1 / 2)) ^ 2 * ((1 / 2 : ℚ) * (3 / 2)) = 3 := by
  have h := neon_ten_stage_curie_sequence
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2, h.1⟩

end DoubleSpacetimeTheory
