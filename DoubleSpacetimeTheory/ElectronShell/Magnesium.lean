import DoubleSpacetimeTheory.ElectronShell.Sodium

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# The magnesium atom in DST: canonical CODATA constants, Mg XII scale bounds,
# non-perturbative ground-state lower bound, four twelve-charge geometries
# with complete four-way signed-kernel reversal, thirteen/fourteen-body recoil,
# exact Dirac spectrum, and twelve-stage Landé algebra

This module provides the foundational theorems of `papers/atoms/dst-012magnesium.tex` inside
double spacetime theory (DST), using the canonical CODATA 2018 identifiers from `Codata.lean`:

1. **Canonical three-isotope `²⁴Mg`, `²⁵Mg`, `²⁶Mg` bare nuclear masses and reduced-mass factors
   (`η₂₄, η₂₅, η₂₆`, `Ha₂₄, Ha₂₅, Ha₂₆`).**
2. **Mg XII (`Z = 12`) spectroscopic scale bounds and non-perturbative lower bound.**
   The leading short-range signed shift scales as `Z³ = 1728` over hydrogen and `1728/1331 ≈ 1.2983`
   over `Na¹⁰⁺`, with `1s : 2s : 2p = 24 : 3 : 1` and no common Rydberg rescaling. Independently of
   the weak-field expansion, the Temple spectral-variance bound yields `> 91.97 eV` at `ℓ_C` and
   `> 0.8086 eV` at `r_cl`, both strictly exceeding the `+0.28140 eV` Dirac-to-NIST residual.
3. **Four classical (`ℏ → 0`) twelve-charge spherical geometries (Platonic regular icosahedron
   `I_h`, Archimedean cuboctahedron `O_h`, optimized hexagonal antiprism `D_{6d}`, and decagonal
   bipyramid `D_{10h}`):**
   - Exact pair counts `C(12, 2) = 66` and strict far-field Coulomb ordering
     `C_far(I_h) < C_far(O_h) < C_far(D_{6d}) < C_far(D_{10h}) < 12`.
   - Complete four-way ordering inversion in the outer signed potential well:
     `{\cal V}_{I_h}(3) < {\cal V}_{O_h}(3) < {\cal V}_{D_{6d}}(3) < {\cal V}_{D_{10h}}(3)`
     reverses strictly to
     `{\cal V}_{D_{10h}}(1.10) < {\cal V}_{D_{6d}}(1.10) < {\cal V}_{O_h}(1.10) < {\cal V}_{I_h}(1.10)`,
     certifying every pairwise difference at `x = 3` and `x = 1.10`, while all chords at the radial
     minima stay strictly outside the outermost time zero `r_{E,0}^{null}`.
   - Relativistic kinetic ceiling `4 / (12 α) = 1 / (3 α) ∈ (45.67, 45.68)`, Herbst–Salpeter lower
     bound `-4857.27 eV` per electron (`-58.287 keV` for `N = 12`), and `ℓ_Q` groove depth
     `-3.129 × 10²⁷ eV` per electron (`-3.755 × 10²⁸ eV` for twelve electrons).
4. **Mg XII (`²⁴Mg¹¹⁺`) exact point-Coulomb Dirac bindings (`1s_{1/2}`, `2p_{1/2}`, `2p_{3/2}`),
   `2p` fine-structure splitting (`0.94348 eV`), Lyman-α doublet (`0.84176`, `0.84230 nm`),
   and normal-mass `1s` isotope shifts (`+1.796`, `+3.447 meV`).**
5. **Exact thirteen-body (`N = 12`, `66` pairs) and fourteen-body (`N = 13`, `78` pairs for `Mg⁻`)
   center-of-mass separation, and the twelve-stage electronic Curie moment sequence
   `(3, 0, 3, 0, 1/3, 0, 15, 27/2, 20/3, 0, 3, 0)`.**
-/

open Real Filter Topology Matrix

namespace DoubleSpacetimeTheory

/-! ### 0. Canonical `²⁴Mg`, `²⁵Mg`, `²⁶Mg` nuclear masses and reduced-mass factors -/

/-- Total NIST electronic binding energy of neutral magnesium `∑_{j=1}^{12} I_j = 5451.07230 eV`. -/
noncomputable abbrev mgTotalBindEv : ℝ := 5451.07230

/-- Bare nuclear masses of the three stable magnesium isotopes in kg
(`m_at - 12 m_e + 5451.07230 eV/c²`). -/
noncomputable abbrev mgM24 : ℝ :=
  23.98504170 * uAmu - 12 * me + mgTotalBindEv * eCharge / cLight ^ 2
noncomputable abbrev mgM25 : ℝ :=
  24.9858370 * uAmu - 12 * me + mgTotalBindEv * eCharge / cLight ^ 2
noncomputable abbrev mgM26 : ℝ :=
  25.9825930 * uAmu - 12 * me + mgTotalBindEv * eCharge / cLight ^ 2

noncomputable abbrev mgEta24 : ℝ := 1 / (1 + me / mgM24)
noncomputable abbrev mgEta25 : ℝ := 1 / (1 + me / mgM25)
noncomputable abbrev mgEta26 : ℝ := 1 / (1 + me / mgM26)

noncomputable abbrev mgHa24 : ℝ := hartree * mgEta24
noncomputable abbrev mgHa25 : ℝ := hartree * mgEta25
noncomputable abbrev mgHa26 : ℝ := hartree * mgEta26

noncomputable abbrev mgRy24 : ℝ := rydberg * mgEta24
noncomputable abbrev mgRy25 : ℝ := rydberg * mgEta25
noncomputable abbrev mgRy26 : ℝ := rydberg * mgEta26

lemma mgMassRatio24_bounds :
    (43710.06 : ℝ) < mgM24 / me ∧ mgM24 / me < 43710.08 ∧
      (0.99997712 : ℝ) < mgEta24 ∧ mgEta24 < 0.99997713 := by
  norm_num [mgM24, mgEta24, mgTotalBindEv, uAmu, me, eCharge, cLight]

lemma mgMassRatio25_26_bounds :
    (45534.40 : ℝ) < mgM25 / me ∧ mgM25 / me < 45534.42 ∧
      (0.99997803 : ℝ) < mgEta25 ∧ mgEta25 < 0.99997805 ∧
      (47351.37 : ℝ) < mgM26 / me ∧ mgM26 / me < 47351.39 ∧
      (0.99997888 : ℝ) < mgEta26 ∧ mgEta26 < 0.99997889 := by
  norm_num [mgM25, mgM26, mgEta25, mgEta26, mgTotalBindEv, uAmu, me, eCharge, cLight]

lemma mgHa24_bounds : (27.210763 : ℝ) < mgHa24 ∧ mgHa24 < 27.210765 := by
  norm_num [mgHa24, hartree, mgEta24, mgM24, mgTotalBindEv, me, cLight, alpha, eCharge, uAmu]

lemma mgHa25_26_bounds :
    (27.210788 : ℝ) < mgHa25 ∧ mgHa25 < 27.210790 ∧
      (27.210811 : ℝ) < mgHa26 ∧ mgHa26 < 27.210813 := by
  norm_num [mgHa25, mgHa26, hartree, mgEta25, mgEta26, mgM25, mgM26, mgTotalBindEv,
    me, cLight, alpha, eCharge, uAmu]

lemma mgRy24_bounds : (13.605381 : ℝ) < mgRy24 ∧ mgRy24 < 13.605383 := by
  norm_num [mgRy24, rydberg, hartree, mgEta24, mgM24, mgTotalBindEv, me, cLight, alpha, eCharge, uAmu]

/-- Wavelength bracket `lam_lo < hcNm / (dE * mgHa24) < lam_hi` from `0 < dE_lo < dE < dE_hi`. -/
lemma mgWavelength_bounds {dE dE_lo dE_hi lam_lo lam_hi : ℝ}
    (hpos : 0 < dE_lo) (hlo : dE_lo < dE) (hhi : dE < dE_hi)
    (hlam_lo : 0 ≤ lam_lo)
    (h1 : lam_lo * (dE_hi * 27.210765) < 1239.84)
    (h2 : 1239.85 < lam_hi * (dE_lo * 27.210763)) :
    lam_lo < hcNm / (dE * mgHa24) ∧ hcNm / (dE * mgHa24) < lam_hi :=
  wavelength_bounds (ha := mgHa24) (hc := hcNm) mgHa24_bounds hcNm_bounds
    hpos hlo hhi hlam_lo h1 h2 (by norm_num) (by norm_num)

/-! ### 1. Mg XII (`Z = 12`) spectroscopic scale bounds and non-perturbative ground-state bound -/

/-- At nuclear charge `Z = 12`, the first-order signed shifts of `α³ m_e c²` stand in the exact
ratios `24 : 3 : 1`, amplified by `12³ = 1728` over hydrogen and `1728 / 1331 ≈ 1.2983` over
`Na¹⁰⁺`. -/
theorem magnesium_ion_shift_coefficients :
    ionShiftStatement (12 : ℚ) ∧
      (12 : ℚ) ^ 3 = 1728 ∧
      (12 : ℚ) ^ 3 / 11 ^ 3 = 1728 / 1331 ∧
      (1.2982 : ℚ) < (12 : ℚ) ^ 3 / 11 ^ 3 ∧ (12 : ℚ) ^ 3 / 11 ^ 3 < 1.2984 := by
  exact ⟨ionShiftRatios (12 : ℚ) (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- No common rescaling `1 + ε` of the Rydberg energy can simultaneously absorb the
`(n, ℓ)`-dependent first-order signed shift of `Mg¹¹⁺` across `(2s, 2p)`. -/
theorem magnesium_ion_no_common_rescaling {lam ε : ℝ} (hlam : lam ≠ 0) :
    ¬ (-(144 : ℝ) * (1 + ε) = -144 + 13824 * lam ∧
       -(144 / 4 : ℝ) * (1 + ε) = -(144 / 4) + 1728 * lam ∧
       -(144 / 4 : ℝ) * (1 + ε) = -(144 / 4) + (1728 / 3 : ℝ) * lam) := by
  rintro ⟨_, h2s, h2p⟩
  exact hlam (by linarith)

/-- Quantitative `²⁴Mg¹¹⁺` leading signed-channel shifts at `ℓ_C`, `r_cl`, and `ℓ_Q`
(matching Table 1 of `dst-012magnesium.tex`). Note that `ℓ_E / a_μ = η₂₄ (ℓ_E / a₀)`. -/
theorem magnesium_ion_scale_exclusion_brackets :
    let dE1s_lC : ℝ := 8 * 1728 * mgRy24 * (alpha * mgEta24)
    let dE2s2p_lC : ℝ := (2 / 3 : ℝ) * 1728 * mgRy24 * (alpha * mgEta24)
    let dE1s_rcl : ℝ := 8 * 1728 * mgRy24 * (alpha ^ 2 * mgEta24)
    let dE2s2p_rcl : ℝ := (2 / 3 : ℝ) * 1728 * mgRy24 * (alpha ^ 2 * mgEta24)
    let dE1s_lQ : ℝ := 8 * 1728 * mgRy24 * (2.609104e-26 * mgEta24)
    let dE2s2p_lQ : ℝ := (2 / 3 : ℝ) * 1728 * mgRy24 * (2.609104e-26 * mgEta24)
    1372.45 < dE1s_lC ∧ dE1s_lC < 1372.47 ∧
      114.371 < dE2s2p_lC ∧ dE2s2p_lC < 114.373 ∧
      10.0152 < dE1s_rcl ∧ dE1s_rcl < 10.0155 ∧
      0.83460 < dE2s2p_rcl ∧ dE2s2p_rcl < 0.83462 ∧
      4.906e-21 < dE1s_lQ ∧ dE1s_lQ < 4.908e-21 ∧
      4.088e-22 < dE2s2p_lQ ∧ dE2s2p_lQ < 4.090e-22 := by
  norm_num [mgRy24, rydberg, hartree, mgEta24, mgM24, mgTotalBindEv, me, cLight, alpha, eCharge, uAmu]

/-- Non-perturbative `²⁴Mg¹¹⁺` Temple spectral-variance ground-state lower bounds at `ℓ_C`
(`91.98 eV`, `p w = 0.05662 < 3/4`) and `r_cl` (`0.8086 eV`, `p w = 4.13 × 10⁻⁴ < 3/4`), both
strictly exceeding the `+0.28140 eV` difference between the reduced-mass Dirac binding energy and
the evaluated NIST reference. -/
theorem magnesium_nonperturbative_exclusion_brackets :
    let B : ℝ := 144 * mgRy24
    let p : ℝ := 1 - 5 * Real.exp (-2)
    let wC : ℝ := 24 * mgEta24 * alpha
    let wr : ℝ := 24 * mgEta24 * alpha ^ 2
    let lbC : ℝ := B * (p * wC - p * (1 - p) * wC ^ 2 / (3 / 4 - p * wC))
    let lbr : ℝ := B * (p * wr - p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr))
    0.32332 < p ∧ p < 0.32333 ∧
      0.05662 < p * wC ∧ p * wC < 0.05663 ∧
      4.13e-4 < p * wr ∧ p * wr < 4.14e-4 ∧
      91.97 < lbC ∧ lbC < 91.99 ∧
      0.8085 < lbr ∧ lbr < 0.8087 ∧
      0.28140 < lbr := by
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
  obtain ⟨hRy_lo, hRy_hi⟩ := mgRy24_bounds
  obtain ⟨_, _, hEta_lo, hEta_hi⟩ := mgMassRatio24_bounds
  set B : ℝ := 144 * mgRy24
  have hB_lo : (1959.1748 : ℝ) < B := by dsimp [B]; nlinarith only [hRy_lo]
  have hB_hi : B < (1959.1752 : ℝ) := by dsimp [B]; nlinarith only [hRy_hi]
  set wC : ℝ := 24 * mgEta24 * alpha
  have hwC_lo : (0.175132 : ℝ) < wC := by dsimp [wC, alpha]; nlinarith only [hEta_lo]
  have hwC_hi : wC < (0.175133 : ℝ) := by dsimp [wC, alpha]; nlinarith only [hEta_hi]
  set wr : ℝ := 24 * mgEta24 * alpha ^ 2
  have hwr_lo : (0.00127800 : ℝ) < wr := by dsimp [wr, alpha]; nlinarith only [hEta_lo]
  have hwr_hi : wr < (0.00127801 : ℝ) := by dsimp [wr, alpha]; nlinarith only [hEta_hi]
  have hpwC_lo : (0.056624 : ℝ) < p * wC := by nlinarith only [hp_lo, hwC_lo]
  have hpwC_hi : p * wC < (0.056625 : ℝ) := by nlinarith only [hp_hi, hwC_hi]
  have hdenC_lo : (0.69337 : ℝ) < 3 / 4 - p * wC := by linarith only [hpwC_hi]
  have hdenC_hi : 3 / 4 - p * wC < (0.69338 : ℝ) := by linarith only [hpwC_lo]
  have hdenC_pos : (0 : ℝ) < 3 / 4 - p * wC := lt_trans (by norm_num) hdenC_lo
  have hnumC_lo : (0.006710 : ℝ) < p * (1 - p) * wC ^ 2 := by
    have hw2_lo : (0.030671 : ℝ) < wC ^ 2 := by nlinarith only [hwC_lo]
    nlinarith only [hp1p_lo, hw2_lo]
  have hnumC_hi : p * (1 - p) * wC ^ 2 < (0.006712 : ℝ) := by
    have hw2_hi : wC ^ 2 < (0.030672 : ℝ) := by nlinarith only [hwC_lo, hwC_hi]
    nlinarith only [hp1p_hi, hw2_hi]
  have hqC_lo : (0.009677 : ℝ) < p * (1 - p) * wC ^ 2 / (3 / 4 - p * wC) := by
    rw [lt_div_iff₀ hdenC_pos]; nlinarith only [hnumC_lo, hdenC_hi]
  have hqC_hi : p * (1 - p) * wC ^ 2 / (3 / 4 - p * wC) < (0.009680 : ℝ) := by
    rw [div_lt_iff₀ hdenC_pos]; nlinarith only [hnumC_hi, hdenC_lo]
  have hbrC_lo : (0.046944 : ℝ) < p * wC - p * (1 - p) * wC ^ 2 / (3 / 4 - p * wC) := by
    linarith only [hpwC_lo, hqC_hi]
  have hbrC_hi : p * wC - p * (1 - p) * wC ^ 2 / (3 / 4 - p * wC) < (0.046948 : ℝ) := by
    linarith only [hpwC_hi, hqC_lo]
  have hpwr_lo : (4.1320e-4 : ℝ) < p * wr := by nlinarith only [hp_lo, hwr_lo]
  have hpwr_hi : p * wr < (4.1322e-4 : ℝ) := by nlinarith only [hp_hi, hwr_hi]
  have hdenr_lo : (0.74958 : ℝ) < 3 / 4 - p * wr := by linarith only [hpwr_hi]
  have hdenr_hi : 3 / 4 - p * wr < (0.74959 : ℝ) := by linarith only [hpwr_lo]
  have hdenr_pos : (0 : ℝ) < 3 / 4 - p * wr := lt_trans (by norm_num) hdenr_lo
  have hnumr_lo : (3.573e-7 : ℝ) < p * (1 - p) * wr ^ 2 := by
    have hw2_lo : (1.6332e-6 : ℝ) < wr ^ 2 := by nlinarith only [hwr_lo]
    nlinarith only [hp1p_lo, hw2_lo]
  have hnumr_hi : p * (1 - p) * wr ^ 2 < (3.575e-7 : ℝ) := by
    have hw2_hi : wr ^ 2 < (1.6334e-6 : ℝ) := by nlinarith only [hwr_lo, hwr_hi]
    nlinarith only [hp1p_hi, hw2_hi]
  have hqr_lo : (4.766e-7 : ℝ) < p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr) := by
    rw [lt_div_iff₀ hdenr_pos]; nlinarith only [hnumr_lo, hdenr_hi]
  have hqr_hi : p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr) < (4.770e-7 : ℝ) := by
    rw [div_lt_iff₀ hdenr_pos]; nlinarith only [hnumr_hi, hdenr_lo]
  have hbrr_lo : (0.00041272 : ℝ) < p * wr - p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr) := by
    linarith only [hpwr_lo, hqr_hi]
  have hbrr_hi : p * wr - p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr) < (0.00041275 : ℝ) := by
    linarith only [hpwr_hi, hqr_lo]
  have hlbr_lo : (0.8085 : ℝ) < B * (p * wr - p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr)) := by
    nlinarith only [hB_lo, hbrr_lo]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by nlinarith only [hB_lo, hbrC_lo], by nlinarith only [hB_hi, hbrC_hi],
    hlbr_lo, by nlinarith only [hB_hi, hbrr_hi], by linarith⟩

/-! ### 2. Classical twelve-charge polyhedra (`I_h`, `O_h`, `D_{6d}`, `D_{10h}`), complete four-way
signed-kernel reversal, and `Z = 12` relativistic / Herbst–Salpeter exclusion -/

noncomputable def mgD6dH : ℝ := 5299164 / 10000000
noncomputable def mgD6dB : ℝ := Real.sqrt (1 - mgD6dH ^ 2)

-- Exact closed-form chord lengths of all four twelve-vertex spherical polyhedra
noncomputable def mgChIh1 : ℝ := Real.sqrt (2 - 2 / Real.sqrt 5)
noncomputable def mgChIh2 : ℝ := Real.sqrt (2 + 2 / Real.sqrt 5)
noncomputable def mgChD6dK1 : ℝ := Real.sqrt (4 * mgD6dH ^ 2 + 2 * mgD6dB ^ 2 * (1 - Real.cos (π / 6)))
noncomputable def mgChD6dK2 : ℝ := Real.sqrt (4 * mgD6dH ^ 2 + 2 * mgD6dB ^ 2 * (1 - Real.cos (3 * π / 6)))
noncomputable def mgChD6dK3 : ℝ := Real.sqrt (4 * mgD6dH ^ 2 + 2 * mgD6dB ^ 2 * (1 - Real.cos (5 * π / 6)))

/-- Exact closed-form radical brackets for all chord lengths of `I_h`, `O_h`, `D_{6d}`, and `D_{10h}`. -/
private lemma magnesium_poly_chord_bounds :
    (1.051461 : ℝ) < mgChIh1 ∧ mgChIh1 < 1.051464 ∧
    (1.701300 : ℝ) < mgChIh2 ∧ mgChIh2 < 1.701303 ∧
    (1.414212 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.414215 ∧
    (1.732049 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.732052 ∧
    (0.848048 : ℝ) < mgD6dB ∧ mgD6dB < 0.848051 ∧
    (1.468864 : ℝ) < Real.sqrt 3 * mgD6dB ∧ Real.sqrt 3 * mgD6dB < 1.468867 ∧
    (1.696098 : ℝ) < 2 * mgD6dB ∧ 2 * mgD6dB < 1.696101 ∧
    (1.147148 : ℝ) < mgChD6dK1 ∧ mgChD6dK1 < 1.147151 ∧
    (1.600506 : ℝ) < mgChD6dK2 ∧ mgChD6dK2 < 1.600509 ∧
    (1.951227 : ℝ) < mgChD6dK3 ∧ mgChD6dK3 < 1.951230 ∧
    (0.618032 : ℝ) < 2 * Real.sin (π / 10) ∧ 2 * Real.sin (π / 10) < 0.618035 ∧
    (1.175569 : ℝ) < 2 * Real.sin (2 * π / 10) ∧ 2 * Real.sin (2 * π / 10) < 1.175572 ∧
    (1.618032 : ℝ) < 2 * Real.sin (3 * π / 10) ∧ 2 * Real.sin (3 * π / 10) < 1.618035 ∧
    (1.902112 : ℝ) < 2 * Real.sin (4 * π / 10) ∧ 2 * Real.sin (4 * π / 10) < 1.902115 := by
  have h5_lo : (2.2360679 : ℝ) < Real.sqrt 5 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h5_hi : Real.sqrt 5 < (2.2360680 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have h5_pos : (0 : ℝ) < Real.sqrt 5 := lt_trans (by norm_num) h5_lo
  have hinv5_lo : (0.8944271 : ℝ) < 2 / Real.sqrt 5 := by
    rw [lt_div_iff₀ h5_pos]; nlinarith only [h5_hi]
  have hinv5_hi : 2 / Real.sqrt 5 < (0.8944273 : ℝ) := by
    rw [div_lt_iff₀ h5_pos]; nlinarith only [h5_lo]
  have hIh1_lo : (1.051461 : ℝ) < mgChIh1 := by
    unfold mgChIh1; rw [lt_sqrt (by norm_num)]; linarith only [hinv5_hi]
  have hIh1_hi : mgChIh1 < (1.051464 : ℝ) := by
    unfold mgChIh1; rw [sqrt_lt' (by norm_num)]; linarith only [hinv5_lo]
  have hIh2_lo : (1.701300 : ℝ) < mgChIh2 := by
    unfold mgChIh2; rw [lt_sqrt (by norm_num)]; linarith only [hinv5_lo]
  have hIh2_hi : mgChIh2 < (1.701303 : ℝ) := by
    unfold mgChIh2; rw [sqrt_lt' (by norm_num)]; linarith only [hinv5_hi]
  have h2_lo : (1.414212 : ℝ) < Real.sqrt 2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h2_hi : Real.sqrt 2 < (1.414215 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have h3_lo : (1.7320507 : ℝ) < Real.sqrt 3 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h3_hi : Real.sqrt 3 < (1.7320509 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have hb_lo : (0.8480495 : ℝ) < mgD6dB := by
    unfold mgD6dB mgD6dH; rw [lt_sqrt (by norm_num)]; norm_num
  have hb_hi : mgD6dB < (0.8480503 : ℝ) := by
    unfold mgD6dB mgD6dH; rw [sqrt_lt' (by norm_num)]; norm_num
  have hb2 : mgD6dB ^ 2 = 1 - mgD6dH ^ 2 := by
    unfold mgD6dB mgD6dH; exact Real.sq_sqrt (by norm_num)
  have hcos1 : Real.cos (π / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
  have hcos2 : Real.cos (3 * π / 6) = 0 := by
    rw [show (3 * π / 6 : ℝ) = π / 2 by ring, Real.cos_pi_div_two]
  have hcos3 : Real.cos (5 * π / 6) = -(Real.sqrt 3 / 2) := by
    rw [show (5 * π / 6 : ℝ) = π - π / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six]
  have hk1_lo : (1.147148 : ℝ) < mgChD6dK1 := by
    unfold mgChD6dK1; rw [hb2, hcos1, lt_sqrt (by norm_num)]; dsimp [mgD6dH]; nlinarith only [h3_hi]
  have hk1_hi : mgChD6dK1 < (1.147151 : ℝ) := by
    unfold mgChD6dK1; rw [hb2, hcos1, sqrt_lt' (by norm_num)]; dsimp [mgD6dH]; nlinarith only [h3_lo]
  have hk2_lo : (1.600506 : ℝ) < mgChD6dK2 := by
    unfold mgChD6dK2; rw [hb2, hcos2, lt_sqrt (by norm_num)]; norm_num [mgD6dH]
  have hk2_hi : mgChD6dK2 < (1.600509 : ℝ) := by
    unfold mgChD6dK2; rw [hb2, hcos2, sqrt_lt' (by norm_num)]; norm_num [mgD6dH]
  have hk3_lo : (1.951227 : ℝ) < mgChD6dK3 := by
    unfold mgChD6dK3; rw [hb2, hcos3, lt_sqrt (by norm_num)]; dsimp [mgD6dH]; nlinarith only [h3_lo]
  have hk3_hi : mgChD6dK3 < (1.951230 : ℝ) := by
    unfold mgChD6dK3; rw [hb2, hcos3, sqrt_lt' (by norm_num)]; dsimp [mgD6dH]; nlinarith only [h3_hi]
  -- Exact D_{10h} sines: 2 sin(j π / 10) for j = 1, 2, 3, 4
  have hcp5 : Real.cos (π / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  have hcp5_lo : (0.80901697 : ℝ) < Real.cos (π / 5) := by rw [hcp5]; linarith only [h5_lo]
  have hcp5_hi : Real.cos (π / 5) < (0.80901701 : ℝ) := by rw [hcp5]; linarith only [h5_hi]
  -- 2 sin(3π/10) = 2 cos(π/5) = (1 + √5)/2
  have hs3_eq : 2 * Real.sin (3 * π / 10) = 2 * Real.cos (π / 5) := by
    rw [show (3 * π / 10 : ℝ) = π / 2 - π / 5 by ring, Real.sin_pi_div_two_sub]
  -- 2 sin(π/10) = 2 cos(2π/5) = 2 (2 cos²(π/5) - 1) = (√5 - 1)/2
  have hs1_eq : 2 * Real.sin (π / 10) = 2 * (2 * Real.cos (π / 5) ^ 2 - 1) := by
    rw [show (π / 10 : ℝ) = π / 2 - 2 * (π / 5) by ring, Real.sin_pi_div_two_sub, Real.cos_two_mul]
  -- (2 sin(2π/10))² = (2 sin(π/5))² = 4 (1 - cos²(π/5))
  have hs2_nn : 0 ≤ Real.sin (2 * π / 10) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hs2_sq : (2 * Real.sin (2 * π / 10)) ^ 2 = 4 * (1 - Real.cos (π / 5) ^ 2) := by
    rw [show (2 * π / 10 : ℝ) = π / 5 by ring]
    have h := Real.sin_sq_add_cos_sq (π / 5); nlinarith
  -- (2 sin(4π/10))² = (2 sin(2π/5))² = 16 sin²(π/5) cos²(π/5)
  have hs4_nn : 0 ≤ Real.sin (4 * π / 10) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hs4_sq : (2 * Real.sin (4 * π / 10)) ^ 2 =
      16 * (1 - Real.cos (π / 5) ^ 2) * Real.cos (π / 5) ^ 2 := by
    rw [show (4 * π / 10 : ℝ) = 2 * (π / 5) by ring, Real.sin_two_mul]
    have h := Real.sin_sq_add_cos_sq (π / 5); nlinarith
  have hs2_lo : (1.175569 : ℝ) < 2 * Real.sin (2 * π / 10) := by
    nlinarith only [hs2_nn, hs2_sq, hcp5_lo, hcp5_hi]
  have hs2_hi : 2 * Real.sin (2 * π / 10) < (1.175572 : ℝ) := by
    nlinarith only [hs2_nn, hs2_sq, hcp5_lo, hcp5_hi]
  have hs4_lo : (1.902112 : ℝ) < 2 * Real.sin (4 * π / 10) := by
    have hc2_lo : (0.6545084 : ℝ) < Real.cos (π / 5) ^ 2 := by nlinarith only [hcp5_lo]
    have hc2_hi : Real.cos (π / 5) ^ 2 < (0.6545086 : ℝ) := by nlinarith only [hcp5_lo, hcp5_hi]
    nlinarith only [hs4_nn, hs4_sq, hc2_lo, hc2_hi]
  have hs4_hi : 2 * Real.sin (4 * π / 10) < (1.902115 : ℝ) := by
    have hc2_lo : (0.6545084 : ℝ) < Real.cos (π / 5) ^ 2 := by nlinarith only [hcp5_lo]
    have hc2_hi : Real.cos (π / 5) ^ 2 < (0.6545086 : ℝ) := by nlinarith only [hcp5_lo, hcp5_hi]
    nlinarith only [hs4_nn, hs4_sq, hc2_lo, hc2_hi]
  refine ⟨hIh1_lo, hIh1_hi, hIh2_lo, hIh2_hi, h2_lo, h2_hi,
    by linarith only [h3_lo], by linarith only [h3_hi],
    by linarith only [hb_lo], by linarith only [hb_hi],
    by nlinarith only [h3_lo, hb_lo], by nlinarith only [h3_lo, h3_hi, hb_lo, hb_hi],
    by linarith only [hb_lo], by linarith only [hb_hi],
    hk1_lo, hk1_hi, hk2_lo, hk2_hi, hk3_lo, hk3_hi,
    by rw [hs1_eq]; nlinarith only [hcp5_lo],
    by rw [hs1_eq]; nlinarith only [hcp5_lo, hcp5_hi],
    hs2_lo, hs2_hi,
    by rw [hs3_eq]; linarith only [hcp5_lo],
    by rw [hs3_eq]; linarith only [hcp5_hi],
    hs4_lo, hs4_hi⟩

/-- Far-field Coulomb repulsion per electron `C_far = (1/12) ∑ m_d / d` for the four twelve-charge
geometries (`I_h`, `O_h`, `D_{6d}`, `D_{10h}`). -/
noncomputable def mgCfarIh : ℝ :=
  (30 / mgChIh1 + 30 / mgChIh2 + 6 / 2) / 12

noncomputable def mgCfarOh : ℝ :=
  (24 / 1 + 12 / Real.sqrt 2 + 24 / Real.sqrt 3 + 6 / 2) / 12

noncomputable def mgCfarD6d : ℝ :=
  (12 / mgD6dB + 12 / (Real.sqrt 3 * mgD6dB) + 6 / (2 * mgD6dB) +
    12 / mgChD6dK1 + 12 / mgChD6dK2 + 12 / mgChD6dK3) / 12

noncomputable def mgCfarD10h : ℝ :=
  (6 / 2 + 20 / Real.sqrt 2 +
    10 / (2 * Real.sin (π / 10)) + 10 / (2 * Real.sin (2 * π / 10)) +
    10 / (2 * Real.sin (3 * π / 10)) + 10 / (2 * Real.sin (4 * π / 10))) / 12

/-- Exact pair counts (`C(12, 2) = 66` for all four geometries) and strict far-field Coulomb
ordering `C_far(I_h) < C_far(O_h) < C_far(D_{6d}) < C_far(D_{10h}) < 12` matching Table 2 of
`dst-012magnesium.tex`. -/
theorem magnesium_polyhedra_far_field_ordering :
    Nat.choose 12 2 = 66 ∧
      (30 + 30 + 6 : ℕ) = 66 ∧
      (24 + 12 + 24 + 6 : ℕ) = 66 ∧
      (12 + 12 + 6 + 12 + 12 + 12 : ℕ) = 66 ∧
      (6 + 20 + 10 + 10 + 10 + 10 : ℕ) = 66 ∧
      49.1650 < 12 * mgCfarIh ∧ 12 * mgCfarIh < 49.1655 ∧
      4.09708 < mgCfarIh ∧ mgCfarIh < 4.09713 ∧
      49.3414 < 12 * mgCfarOh ∧ 12 * mgCfarOh < 49.3420 ∧
      4.11178 < mgCfarOh ∧ mgCfarOh < 4.11184 ∧
      49.9652 < 12 * mgCfarD6d ∧ 12 * mgCfarD6d < 49.9658 ∧
      4.16376 < mgCfarD6d ∧ mgCfarD6d < 4.16382 ∧
      53.2663 < 12 * mgCfarD10h ∧ 12 * mgCfarD10h < 53.2670 ∧
      4.43885 < mgCfarD10h ∧ mgCfarD10h < 4.43892 ∧
      mgCfarIh < mgCfarOh ∧ mgCfarOh < mgCfarD6d ∧ mgCfarD6d < mgCfarD10h ∧ mgCfarD10h < 12 := by
  obtain ⟨hIh1_lo, hIh1_hi, hIh2_lo, hIh2_hi, h2_lo, h2_hi, h3_lo, h3_hi,
    hb_lo, hb_hi, hsb_lo, hsb_hi, h2b_lo, h2b_hi,
    hk1_lo, hk1_hi, hk2_lo, hk2_hi, hk3_lo, hk3_hi,
    hs1_lo, hs1_hi, hs2_lo, hs2_hi, hs3_lo, hs3_hi, hs4_lo, hs4_hi⟩ := magnesium_poly_chord_bounds
  have div_b : ∀ {m d dLo dHi : ℝ}, 0 < m → 0 < dLo → dLo < d → d < dHi →
      m / dHi < m / d ∧ m / d < m / dLo := fun hm hdLo h1 h2 =>
    ⟨div_lt_div_of_pos_left hm (lt_trans hdLo h1) h2, div_lt_div_of_pos_left hm hdLo h1⟩
  have rIh1 := div_b (by norm_num : (0 : ℝ) < 30) (by norm_num) hIh1_lo hIh1_hi
  have rIh2 := div_b (by norm_num : (0 : ℝ) < 30) (by norm_num) hIh2_lo hIh2_hi
  have r2_12 := div_b (by norm_num : (0 : ℝ) < 12) (by norm_num) h2_lo h2_hi
  have r3_24 := div_b (by norm_num : (0 : ℝ) < 24) (by norm_num) h3_lo h3_hi
  have rb := div_b (by norm_num : (0 : ℝ) < 12) (by norm_num) hb_lo hb_hi
  have rsb := div_b (by norm_num : (0 : ℝ) < 12) (by norm_num) hsb_lo hsb_hi
  have r2b := div_b (by norm_num : (0 : ℝ) < 6) (by norm_num) h2b_lo h2b_hi
  have rk1 := div_b (by norm_num : (0 : ℝ) < 12) (by norm_num) hk1_lo hk1_hi
  have rk2 := div_b (by norm_num : (0 : ℝ) < 12) (by norm_num) hk2_lo hk2_hi
  have rk3 := div_b (by norm_num : (0 : ℝ) < 12) (by norm_num) hk3_lo hk3_hi
  have r2_20 := div_b (by norm_num : (0 : ℝ) < 20) (by norm_num) h2_lo h2_hi
  have rs1 := div_b (by norm_num : (0 : ℝ) < 10) (by norm_num) hs1_lo hs1_hi
  have rs2 := div_b (by norm_num : (0 : ℝ) < 10) (by norm_num) hs2_lo hs2_hi
  have rs3 := div_b (by norm_num : (0 : ℝ) < 10) (by norm_num) hs3_lo hs3_hi
  have rs4 := div_b (by norm_num : (0 : ℝ) < 10) (by norm_num) hs4_lo hs4_hi
  have hIh_lo : (49.1650 : ℝ) < 12 * mgCfarIh := by unfold mgCfarIh; linarith [rIh1.1, rIh2.1]
  have hIh_hi : 12 * mgCfarIh < (49.1655 : ℝ) := by unfold mgCfarIh; linarith [rIh1.2, rIh2.2]
  have hOh_lo : (49.3414 : ℝ) < 12 * mgCfarOh := by unfold mgCfarOh; linarith [r2_12.1, r3_24.1]
  have hOh_hi : 12 * mgCfarOh < (49.3420 : ℝ) := by unfold mgCfarOh; linarith [r2_12.2, r3_24.2]
  have hD6d_lo : (49.9652 : ℝ) < 12 * mgCfarD6d := by
    unfold mgCfarD6d; linarith [rb.1, rsb.1, r2b.1, rk1.1, rk2.1, rk3.1]
  have hD6d_hi : 12 * mgCfarD6d < (49.9658 : ℝ) := by
    unfold mgCfarD6d; linarith [rb.2, rsb.2, r2b.2, rk1.2, rk2.2, rk3.2]
  have hD10h_lo : (53.2663 : ℝ) < 12 * mgCfarD10h := by
    unfold mgCfarD10h; linarith [r2_20.1, rs1.1, rs2.1, rs3.1, rs4.1]
  have hD10h_hi : 12 * mgCfarD10h < (53.2670 : ℝ) := by
    unfold mgCfarD10h; linarith [r2_20.2, rs1.2, rs2.2, rs3.2, rs4.2]
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    hIh_lo, hIh_hi, by linarith, by linarith,
    hOh_lo, hOh_hi, by linarith, by linarith,
    hD6d_lo, hD6d_hi, by linarith, by linarith,
    hD10h_lo, hD10h_hi, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

/-- Dimensionless twelve-charge signed potential for the regular icosahedron (`I_h`). -/
noncomputable def mgPolyVIh (x : ℝ) : ℝ :=
  -144 * fSignedV x + 30 * fSignedV (mgChIh1 * x) + 30 * fSignedV (mgChIh2 * x) + 6 * fSignedV (2 * x)

/-- Dimensionless twelve-charge signed potential for the cuboctahedron (`O_h`). -/
noncomputable def mgPolyVOh (x : ℝ) : ℝ :=
  -144 * fSignedV x + 24 * fSignedV x + 12 * fSignedV (Real.sqrt 2 * x) +
    24 * fSignedV (Real.sqrt 3 * x) + 6 * fSignedV (2 * x)

/-- Dimensionless twelve-charge signed potential for the hexagonal antiprism (`D_{6d}`). -/
noncomputable def mgPolyVD6d (x : ℝ) : ℝ :=
  -144 * fSignedV x + 12 * fSignedV (mgD6dB * x) + 12 * fSignedV (Real.sqrt 3 * mgD6dB * x) +
    6 * fSignedV (2 * mgD6dB * x) + 12 * fSignedV (mgChD6dK1 * x) +
    12 * fSignedV (mgChD6dK2 * x) + 12 * fSignedV (mgChD6dK3 * x)

/-- Dimensionless twelve-charge signed potential for the decagonal bipyramid (`D_{10h}`). -/
noncomputable def mgPolyVD10h (x : ℝ) : ℝ :=
  -144 * fSignedV x + 6 * fSignedV (2 * x) + 20 * fSignedV (Real.sqrt 2 * x) +
    10 * fSignedV (2 * Real.sin (π / 10) * x) + 10 * fSignedV (2 * Real.sin (2 * π / 10) * x) +
    10 * fSignedV (2 * Real.sin (3 * π / 10) * x) + 10 * fSignedV (2 * Real.sin (4 * π / 10) * x)

/-- Degree-10 Taylor bounds for `cos t` on `t ≥ 0`. -/
private lemma mg_cos_taylor_deg10 {t : ℝ} (ht : 0 ≤ t) :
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
private lemma mg_sinh_taylor_deg9 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1.3) :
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
private lemma mgSignedV_lt {u u_lo bhi thi v_hi : ℝ}
    (hu_lo_pos : 0 < u_lo) (hu : u_lo < u)
    (hbhi_pos : 0 < bhi) (hbhi_lt : bhi < 1.57)
    (hthi_pos : 0 < thi) (hthi_le : thi ≤ 1.3)
    (hbt : 2 * thi ^ 2 < bhi ^ 2)
    (hsinh : 1 < u_lo * (thi + thi ^ 3 / 6 + thi ^ 5 / 120 + thi ^ 7 / 5040 + thi ^ 9 / 362880) ^ 2)
    (hv : (1 - (1 - bhi ^ 2 / 2 + bhi ^ 4 / 24 - bhi ^ 6 / 720 + bhi ^ 8 / 40320 - bhi ^ 10 / 3628800) ^ 4) / 4 < v_hi)
    (hclo_nn : 0 ≤ 1 - bhi ^ 2 / 2 + bhi ^ 4 / 24 - bhi ^ 6 / 720 + bhi ^ 8 / 40320 - bhi ^ 10 / 3628800) :
    fSignedV u < v_hi := by
  have hu_pos : 0 < u := lt_trans hu_lo_pos hu
  have hst := (mg_sinh_taylor_deg9 hthi_pos.le hthi_le).1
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
  have hcos_lo := (mg_cos_taylor_deg10 hbhi_pos.le).1
  have hc_lt : 1 - bhi ^ 2 / 2 + bhi ^ 4 / 24 - bhi ^ 6 / 720 + bhi ^ 8 / 40320 - bhi ^ 10 / 3628800 <
      Real.cos (Real.sqrt 2 * Real.arsinh (Real.sqrt (1 / u))) := lt_of_le_of_lt hcos_lo hcos_gt
  have hpow4 : (1 - bhi ^ 2 / 2 + bhi ^ 4 / 24 - bhi ^ 6 / 720 + bhi ^ 8 / 40320 - bhi ^ 10 / 3628800) ^ 4 <
      Real.cos (Real.sqrt 2 * Real.arsinh (Real.sqrt (1 / u))) ^ 4 :=
    pow_lt_pow_left₀ hc_lt hclo_nn (by norm_num)
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one] at hpow4
  unfold fSignedV; linarith

/-- Lower bound `v_lo < fSignedV u` from `0.6 < u < u_hi`. -/
private lemma mgSignedV_gt {u u_hi blo tlo v_lo : ℝ}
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
  have hst := (mg_sinh_taylor_deg9 htlo_pos.le htlo_le).2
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
  have hst109 := (mg_sinh_taylor_deg9 (t := (1.09 : ℝ)) (by norm_num) (by norm_num)).1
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
  have hcos_hi := (mg_cos_taylor_deg10 hblo_pos.le).2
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

/-- Far-field signed-kernel sum for `I_h` and `O_h` at `x = 3`. -/
private lemma magnesium_poly_far_Ih_Oh :
    (10.243506 : ℝ) < mgPolyVIh 3 + 144 * fSignedV 3 ∧ mgPolyVIh 3 + 144 * fSignedV 3 < 10.243836 ∧
    (10.250634 : ℝ) < mgPolyVOh 3 + 144 * fSignedV 3 ∧ mgPolyVOh 3 + 144 * fSignedV 3 < 10.250964 := by
  obtain ⟨hIh1_lo, hIh1_hi, hIh2_lo, hIh2_hi, h2_lo, h2_hi, h3_lo, h3_hi, _⟩ := magnesium_poly_chord_bounds
  have vIh1_lo := mgSignedV_gt (u := mgChIh1 * 3) (u_hi := 3.154392) (blo := 0.759255) (tlo := 0.536876) (v_lo := 0.180796)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vIh1_hi := mgSignedV_lt (u := mgChIh1 * 3) (u_lo := 3.154383) (bhi := 0.759267) (thi := 0.536881) (v_hi := 0.180800)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vIh2_lo := mgSignedV_gt (u := mgChIh2 * 3) (u_hi := 5.103909) (blo := 0.607153) (tlo := 0.429324) (v_lo := 0.136264)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vIh2_hi := mgSignedV_lt (u := mgChIh2 * 3) (u_lo := 5.103900) (bhi := 0.607167) (thi := 0.429330) (v_hi := 0.136270)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v6_lo := mgSignedV_gt (u := 2 * 3) (u_hi := 6.000001) (blo := 0.562402) (tlo := 0.397680) (v_lo := 0.121951)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v6_hi := mgSignedV_lt (u := 2 * 3) (u_lo := 5.999999) (bhi := 0.562414) (thi := 0.397685) (v_hi := 0.121956)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v3_lo := mgSignedV_gt (u := 3) (u_hi := 3.000001) (blo := 0.776831) (tlo := 0.549304) (v_lo := 0.185339)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v3_hi := mgSignedV_lt (u := 3) (u_lo := 2.999999) (bhi := 0.776843) (thi := 0.549309) (v_hi := 0.185344)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vsq2_lo := mgSignedV_gt (u := Real.sqrt 2 * 3) (u_hi := 4.242645) (blo := 0.662125) (tlo := 0.468195) (v_lo := 0.153270)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vsq2_hi := mgSignedV_lt (u := Real.sqrt 2 * 3) (u_lo := 4.242636) (bhi := 0.662139) (thi := 0.468201) (v_hi := 0.153275)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vsq3_lo := mgSignedV_gt (u := Real.sqrt 3 * 3) (u_hi := 5.196156) (blo := 0.602047) (tlo := 0.425713) (v_lo := 0.134648)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vsq3_hi := mgSignedV_lt (u := Real.sqrt 3 * 3) (u_lo := 5.196147) (bhi := 0.602059) (thi := 0.425718) (v_hi := 0.134653)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold mgPolyVIh mgPolyVOh
  exact ⟨by linarith only [vIh1_lo, vIh2_lo, v6_lo], by linarith only [vIh1_hi, vIh2_hi, v6_hi],
    by linarith only [v3_lo, vsq2_lo, vsq3_lo, v6_lo], by linarith only [v3_hi, vsq2_hi, vsq3_hi, v6_hi]⟩

/-- Far-field signed-kernel sum for `D_{6d}` at `x = 3`. -/
private lemma magnesium_poly_far_D6d :
    (10.276926 : ℝ) < mgPolyVD6d 3 + 144 * fSignedV 3 ∧ mgPolyVD6d 3 + 144 * fSignedV 3 < 10.277250 := by
  obtain ⟨_, _, _, _, _, _, _, _, hb_lo, hb_hi, hsb_lo, hsb_hi, h2b_lo, h2b_hi,
    hk1_lo, hk1_hi, hk2_lo, hk2_hi, hk3_lo, hk3_hi, _⟩ := magnesium_poly_chord_bounds
  have vb_lo := mgSignedV_gt (u := mgD6dB * 3) (u_hi := 2.544153) (blo := 0.836914) (tlo := 0.591789) (v_lo := 0.199694)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vb_hi := mgSignedV_lt (u := mgD6dB * 3) (u_lo := 2.544144) (bhi := 0.836926) (thi := 0.591794) (v_hi := 0.199698)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vsb_lo := mgSignedV_gt (u := Real.sqrt 3 * mgD6dB * 3) (u_hi := 4.406601) (blo := 0.650505) (tlo := 0.459978) (v_lo := 0.149744)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vsb_hi := mgSignedV_lt (u := Real.sqrt 3 * mgD6dB * 3) (u_lo := 4.406592) (bhi := 0.650518) (thi := 0.459984) (v_hi := 0.149749)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v2b_lo := mgSignedV_gt (u := 2 * mgD6dB * 3) (u_hi := 5.088303) (blo := 0.608030) (tlo := 0.429944) (v_lo := 0.136541)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v2b_hi := mgSignedV_lt (u := 2 * mgD6dB * 3) (u_lo := 5.088294) (bhi := 0.608044) (thi := 0.429950) (v_hi := 0.136547)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vk1_lo := mgSignedV_gt (u := mgChD6dK1 * 3) (u_hi := 3.441453) (blo := 0.729535) (tlo := 0.515861) (v_lo := 0.172786)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vk1_hi := mgSignedV_lt (u := mgChD6dK1 * 3) (u_lo := 3.441444) (bhi := 0.729549) (thi := 0.515867) (v_hi := 0.172791)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vk2_lo := mgSignedV_gt (u := mgChD6dK2 * 3) (u_hi := 4.801527) (blo := 0.624858) (tlo := 0.441843) (v_lo := 0.141826)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vk2_hi := mgSignedV_lt (u := mgChD6dK2 * 3) (u_lo := 4.801518) (bhi := 0.624870) (thi := 0.441848) (v_hi := 0.141830)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vk3_lo := mgSignedV_gt (u := mgChD6dK3 * 3) (u_hi := 5.853690) (blo := 0.569035) (tlo := 0.402370) (v_lo := 0.124090)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vk3_hi := mgSignedV_lt (u := mgChD6dK3 * 3) (u_lo := 5.853681) (bhi := 0.569048) (thi := 0.402376) (v_hi := 0.124096)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold mgPolyVD6d
  exact ⟨by linarith only [vb_lo, vsb_lo, v2b_lo, vk1_lo, vk2_lo, vk3_lo],
    by linarith only [vb_hi, vsb_hi, v2b_hi, vk1_hi, vk2_hi, vk3_hi]⟩

/-- Far-field signed-kernel sum for `D_{10h}` at `x = 3`. -/
private lemma magnesium_poly_far_D10h :
    (10.407136 : ℝ) < mgPolyVD10h 3 + 144 * fSignedV 3 ∧ mgPolyVD10h 3 + 144 * fSignedV 3 < 10.407446 := by
  obtain ⟨_, _, _, _, h2_lo, h2_hi, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hs1_lo, hs1_hi, hs2_lo, hs2_hi, hs3_lo, hs3_hi, hs4_lo, hs4_hi⟩ := magnesium_poly_chord_bounds
  have v6_lo := mgSignedV_gt (u := 2 * 3) (u_hi := 6.000001) (blo := 0.562402) (tlo := 0.397680) (v_lo := 0.121951)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v6_hi := mgSignedV_lt (u := 2 * 3) (u_lo := 5.999999) (bhi := 0.562414) (thi := 0.397685) (v_hi := 0.121956)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vsq2_lo := mgSignedV_gt (u := Real.sqrt 2 * 3) (u_hi := 4.242645) (blo := 0.662125) (tlo := 0.468195) (v_lo := 0.153270)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vsq2_hi := mgSignedV_lt (u := Real.sqrt 2 * 3) (u_lo := 4.242636) (bhi := 0.662139) (thi := 0.468201) (v_hi := 0.153275)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vs1_lo := mgSignedV_gt (u := 2 * Real.sin (π / 10) * 3) (u_hi := 1.854105) (blo := 0.962537) (tlo := 0.680618) (v_lo := 0.223342)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vs1_hi := mgSignedV_lt (u := 2 * Real.sin (π / 10) * 3) (u_lo := 1.854096) (bhi := 0.962552) (thi := 0.680625) (v_hi := 0.223345)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vs2_lo := mgSignedV_gt (u := 2 * Real.sin (2 * π / 10) * 3) (u_hi := 3.526716) (blo := 0.721362) (tlo := 0.510082) (v_lo := 0.170515)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vs2_hi := mgSignedV_lt (u := 2 * Real.sin (2 * π / 10) * 3) (u_lo := 3.526707) (bhi := 0.721376) (thi := 0.510088) (v_hi := 0.170520)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vs3_lo := mgSignedV_gt (u := 2 * Real.sin (3 * π / 10) * 3) (u_hi := 4.854105) (blo := 0.621667) (tlo := 0.439587) (v_lo := 0.140828)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vs3_hi := mgSignedV_lt (u := 2 * Real.sin (3 * π / 10) * 3) (u_lo := 4.854096) (bhi := 0.621679) (thi := 0.439592) (v_hi := 0.140833)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vs4_lo := mgSignedV_gt (u := 2 * Real.sin (4 * π / 10) * 3) (u_hi := 5.706345) (blo := 0.575959) (tlo := 0.407266) (v_lo := 0.126318)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vs4_hi := mgSignedV_lt (u := 2 * Real.sin (4 * π / 10) * 3) (u_lo := 5.706336) (bhi := 0.575971) (thi := 0.407271) (v_hi := 0.126323)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold mgPolyVD10h
  exact ⟨by linarith only [v6_lo, vsq2_lo, vs1_lo, vs2_lo, vs3_lo, vs4_lo],
    by linarith only [v6_hi, vsq2_hi, vs1_hi, vs2_hi, vs3_hi, vs4_hi]⟩

private lemma magnesium_poly_far_brackets :
    (10.243506 : ℝ) < mgPolyVIh 3 + 144 * fSignedV 3 ∧ mgPolyVIh 3 + 144 * fSignedV 3 < 10.243836 ∧
    (10.250634 : ℝ) < mgPolyVOh 3 + 144 * fSignedV 3 ∧ mgPolyVOh 3 + 144 * fSignedV 3 < 10.250964 ∧
    (10.276926 : ℝ) < mgPolyVD6d 3 + 144 * fSignedV 3 ∧ mgPolyVD6d 3 + 144 * fSignedV 3 < 10.277250 ∧
    (10.407136 : ℝ) < mgPolyVD10h 3 + 144 * fSignedV 3 ∧ mgPolyVD10h 3 + 144 * fSignedV 3 < 10.407446 := by
  obtain ⟨h1, h2, h3, h4⟩ := magnesium_poly_far_Ih_Oh
  obtain ⟨h5, h6⟩ := magnesium_poly_far_D6d
  obtain ⟨h7, h8⟩ := magnesium_poly_far_D10h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Outer-well signed-kernel sum for `I_h` and `O_h` at `x = 1.10`. -/
private lemma magnesium_poly_well_Ih_Oh :
    (15.284574 : ℝ) < mgPolyVIh 1.10 + 144 * fSignedV 1.10 ∧ mgPolyVIh 1.10 + 144 * fSignedV 1.10 < 15.284778 ∧
    (15.281910 : ℝ) < mgPolyVOh 1.10 + 144 * fSignedV 1.10 ∧ mgPolyVOh 1.10 + 144 * fSignedV 1.10 < 15.282102 := by
  obtain ⟨hIh1_lo, hIh1_hi, hIh2_lo, hIh2_hi, h2_lo, h2_hi, h3_lo, h3_hi, _⟩ := magnesium_poly_chord_bounds
  have vIh1_lo := mgSignedV_gt (u := mgChIh1 * 1.10) (u_hi := 1.156611) (blo := 1.175036) (tlo := 0.830878) (v_lo := 0.244478)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vIh1_hi := mgSignedV_lt (u := mgChIh1 * 1.10) (u_lo := 1.156607) (bhi := 1.175050) (thi := 0.830884) (v_hi := 0.244480)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vIh2_lo := mgSignedV_gt (u := mgChIh2 * 1.10) (u_hi := 1.871434) (blo := 0.958649) (tlo := 0.677869) (v_lo := 0.222742)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vIh2_hi := mgSignedV_lt (u := mgChIh2 * 1.10) (u_lo := 1.871430) (bhi := 0.958663) (thi := 0.677875) (v_hi := 0.222746)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v22_lo := mgSignedV_gt (u := 2 * 1.10) (u_hi := 2.200001) (blo := 0.892932) (tlo := 0.631400) (v_lo := 0.211329)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v22_hi := mgSignedV_lt (u := 2 * 1.10) (u_lo := 2.199999) (bhi := 0.892944) (thi := 0.631405) (v_hi := 0.211333)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v11_lo := mgSignedV_gt (u := 1.10) (u_hi := 1.100001) (blo := 1.199361) (tlo := 0.848078) (v_lo := 0.245661)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v11_hi := mgSignedV_lt (u := 1.10) (u_lo := 1.099999) (bhi := 1.199374) (thi := 0.848084) (v_hi := 0.245663)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vsq2_lo := mgSignedV_gt (u := Real.sqrt 2 * 1.10) (u_hi := 1.555637) (blo := 1.038090) (tlo := 0.734042) (v_lo := 0.233368)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vsq2_hi := mgSignedV_lt (u := Real.sqrt 2 * 1.10) (u_lo := 1.555633) (bhi := 1.038102) (thi := 0.734047) (v_hi := 0.233370)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vsq3_lo := mgSignedV_gt (u := Real.sqrt 3 * 1.10) (u_hi := 1.905258) (blo := 0.951196) (tlo := 0.672599) (v_lo := 0.221569)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vsq3_hi := mgSignedV_lt (u := Real.sqrt 3 * 1.10) (u_lo := 1.905253) (bhi := 0.951210) (thi := 0.672605) (v_hi := 0.221573)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold mgPolyVIh mgPolyVOh
  exact ⟨by linarith only [vIh1_lo, vIh2_lo, v22_lo], by linarith only [vIh1_hi, vIh2_hi, v22_hi],
    by linarith only [v11_lo, vsq2_lo, vsq3_lo, v22_lo], by linarith only [v11_hi, vsq2_hi, vsq3_hi, v22_hi]⟩

/-- Outer-well signed-kernel sum for `D_{6d}` at `x = 1.10`. -/
private lemma magnesium_poly_well_D6d :
    (15.275196 : ℝ) < mgPolyVD6d 1.10 + 144 * fSignedV 1.10 ∧ mgPolyVD6d 1.10 + 144 * fSignedV 1.10 < 15.275400 := by
  obtain ⟨_, _, _, _, _, _, _, _, hb_lo, hb_hi, hsb_lo, hsb_hi, h2b_lo, h2b_hi,
    hk1_lo, hk1_hi, hk2_lo, hk2_hi, hk3_lo, hk3_hi, _⟩ := magnesium_poly_chord_bounds
  have vb_lo := mgSignedV_gt (u := mgD6dB * 1.10) (u_hi := 0.932857) (blo := 1.281497) (tlo := 0.906157) (v_lo := 0.248343)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vb_hi := mgSignedV_lt (u := mgD6dB * 1.10) (u_lo := 0.932852) (bhi := 1.281511) (thi := 0.906163) (v_hi := 0.248345)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vsb_lo := mgSignedV_gt (u := Real.sqrt 3 * mgD6dB * 1.10) (u_hi := 1.615754) (blo := 1.021415) (tlo := 0.722251) (v_lo := 0.231415)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vsb_hi := mgSignedV_lt (u := Real.sqrt 3 * mgD6dB * 1.10) (u_lo := 1.615750) (bhi := 1.021428) (thi := 0.722257) (v_hi := 0.231418)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v2b_lo := mgSignedV_gt (u := 2 * mgD6dB * 1.10) (u_hi := 1.865712) (blo := 0.959927) (tlo := 0.678773) (v_lo := 0.222940)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v2b_hi := mgSignedV_lt (u := 2 * mgD6dB * 1.10) (u_lo := 1.865707) (bhi := 0.959941) (thi := 0.678779) (v_hi := 0.222944)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vk1_lo := mgSignedV_gt (u := mgChD6dK1 * 1.10) (u_hi := 1.261867) (blo := 1.133590) (tlo := 0.801571) (v_lo := 0.241964)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vk1_hi := mgSignedV_lt (u := mgChD6dK1 * 1.10) (u_lo := 1.261862) (bhi := 1.133604) (thi := 0.801577) (v_hi := 0.241967)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vk2_lo := mgSignedV_gt (u := mgChD6dK2 * 1.10) (u_hi := 1.760560) (blo := 0.984388) (tlo := 0.696069) (v_lo := 0.226556)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vk2_hi := mgSignedV_lt (u := mgChD6dK2 * 1.10) (u_lo := 1.760556) (bhi := 0.984400) (thi := 0.696074) (v_hi := 0.226559)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vk3_lo := mgSignedV_gt (u := mgChD6dK3 * 1.10) (u_hi := 2.146354) (blo := 0.902731) (tlo := 0.638329) (v_lo := 0.213185)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vk3_hi := mgSignedV_lt (u := mgChD6dK3 * 1.10) (u_lo := 2.146349) (bhi := 0.902745) (thi := 0.638335) (v_hi := 0.213189)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold mgPolyVD6d
  exact ⟨by linarith only [vb_lo, vsb_lo, v2b_lo, vk1_lo, vk2_lo, vk3_lo],
    by linarith only [vb_hi, vsb_hi, v2b_hi, vk1_hi, vk2_hi, vk3_hi]⟩

/-- Outer-well signed-kernel sum for `D_{10h}` at `x = 1.10`. -/
private lemma magnesium_poly_well_D10h :
    (15.255844 : ℝ) < mgPolyVD10h 1.10 + 144 * fSignedV 1.10 ∧ mgPolyVD10h 1.10 + 144 * fSignedV 1.10 < 15.256008 := by
  obtain ⟨_, _, _, _, h2_lo, h2_hi, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hs1_lo, hs1_hi, hs2_lo, hs2_hi, hs3_lo, hs3_hi, hs4_lo, hs4_hi⟩ := magnesium_poly_chord_bounds
  have v22_lo := mgSignedV_gt (u := 2 * 1.10) (u_hi := 2.200001) (blo := 0.892932) (tlo := 0.631400) (v_lo := 0.211329)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v22_hi := mgSignedV_lt (u := 2 * 1.10) (u_lo := 2.199999) (bhi := 0.892944) (thi := 0.631405) (v_hi := 0.211333)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vsq2_lo := mgSignedV_gt (u := Real.sqrt 2 * 1.10) (u_hi := 1.555637) (blo := 1.038090) (tlo := 0.734042) (v_lo := 0.233368)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vsq2_hi := mgSignedV_lt (u := Real.sqrt 2 * 1.10) (u_lo := 1.555633) (bhi := 1.038102) (thi := 0.734047) (v_hi := 0.233370)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vs1_lo := mgSignedV_gt (u := 2 * Real.sin (π / 10) * 1.10) (u_hi := 0.679839) (blo := 1.448369) (tlo := 1.024153) (v_lo := 0.249944)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vs1_hi := mgSignedV_lt (u := 2 * Real.sin (π / 10) * 1.10) (u_lo := 0.679835) (bhi := 1.448383) (thi := 1.024160) (v_hi := 0.249945)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vs2_lo := mgSignedV_gt (u := 2 * Real.sin (2 * π / 10) * 1.10) (u_hi := 1.293130) (blo := 1.122124) (tlo := 0.793463) (v_lo := 0.241149)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vs2_hi := mgSignedV_lt (u := 2 * Real.sin (2 * π / 10) * 1.10) (u_lo := 1.293125) (bhi := 1.122137) (thi := 0.793469) (v_hi := 0.241151)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vs3_lo := mgSignedV_gt (u := 2 * Real.sin (3 * π / 10) * 1.10) (u_hi := 1.779839) (blo := 0.979760) (tlo := 0.692797) (v_lo := 0.225897)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vs3_hi := mgSignedV_lt (u := 2 * Real.sin (3 * π / 10) * 1.10) (u_lo := 1.779835) (bhi := 0.979774) (thi := 0.692803) (v_hi := 0.225901)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vs4_lo := mgSignedV_gt (u := 2 * Real.sin (4 * π / 10) * 1.10) (u_hi := 2.092327) (blo := 0.912939) (tlo := 0.645547) (v_lo := 0.215061)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have vs4_hi := mgSignedV_lt (u := 2 * Real.sin (4 * π / 10) * 1.10) (u_lo := 2.092323) (bhi := 0.912951) (thi := 0.645552) (v_hi := 0.215064)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold mgPolyVD10h
  exact ⟨by linarith only [v22_lo, vsq2_lo, vs1_lo, vs2_lo, vs3_lo, vs4_lo],
    by linarith only [v22_hi, vsq2_hi, vs1_hi, vs2_hi, vs3_hi, vs4_hi]⟩

private lemma magnesium_poly_well_brackets :
    (15.284574 : ℝ) < mgPolyVIh 1.10 + 144 * fSignedV 1.10 ∧ mgPolyVIh 1.10 + 144 * fSignedV 1.10 < 15.284778 ∧
    (15.281910 : ℝ) < mgPolyVOh 1.10 + 144 * fSignedV 1.10 ∧ mgPolyVOh 1.10 + 144 * fSignedV 1.10 < 15.282102 ∧
    (15.275196 : ℝ) < mgPolyVD6d 1.10 + 144 * fSignedV 1.10 ∧ mgPolyVD6d 1.10 + 144 * fSignedV 1.10 < 15.275400 ∧
    (15.255844 : ℝ) < mgPolyVD10h 1.10 + 144 * fSignedV 1.10 ∧ mgPolyVD10h 1.10 + 144 * fSignedV 1.10 < 15.256008 := by
  obtain ⟨h1, h2, h3, h4⟩ := magnesium_poly_well_Ih_Oh
  obtain ⟨h5, h6⟩ := magnesium_poly_well_D6d
  obtain ⟨h7, h8⟩ := magnesium_poly_well_D10h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **Complete four-way signed-kernel energy inversion for twelve classical charges (`I_h`, `O_h`,
`D_{6d}`, `D_{10h}`):**
- Far field (`x = 3`): `{\cal V}_{I_h}(3) < {\cal V}_{O_h}(3) < {\cal V}_{D_{6d}}(3) < {\cal V}_{D_{10h}}(3)`.
- Outer signed well (`x = 1.10`): complete reversal
  `{\cal V}_{D_{10h}}(1.10) < {\cal V}_{D_{6d}}(1.10) < {\cal V}_{O_h}(1.10) < {\cal V}_{I_h}(1.10)`.
- Certifies every pairwise difference at `x = 3` and `x = 1.10` (Section 3 of `dst-012magnesium.tex`)
  and confirms that all minimal chords at the radial minima remain strictly outside the outermost
  time zero `r_{E,0}^{null} / ℓ_E = 0.545772`. -/
theorem magnesium_polyhedra_complete_four_way_reversal :
    mgPolyVIh 3 < mgPolyVOh 3 ∧ mgPolyVOh 3 < mgPolyVD6d 3 ∧ mgPolyVD6d 3 < mgPolyVD10h 3 ∧
    mgPolyVD10h 1.10 < mgPolyVD6d 1.10 ∧ mgPolyVD6d 1.10 < mgPolyVOh 1.10 ∧ mgPolyVOh 1.10 < mgPolyVIh 1.10 ∧
    (-0.0075 : ℝ) < mgPolyVIh 3 - mgPolyVOh 3 ∧ mgPolyVIh 3 - mgPolyVOh 3 < -0.0067 ∧
    (0.0024 : ℝ) < mgPolyVIh 1.10 - mgPolyVOh 1.10 ∧ mgPolyVIh 1.10 - mgPolyVOh 1.10 < 0.0029 ∧
    (-0.0338 : ℝ) < mgPolyVIh 3 - mgPolyVD6d 3 ∧ mgPolyVIh 3 - mgPolyVD6d 3 < -0.0330 ∧
    (0.0091 : ℝ) < mgPolyVIh 1.10 - mgPolyVD6d 1.10 ∧ mgPolyVIh 1.10 - mgPolyVD6d 1.10 < 0.0096 ∧
    (-0.1640 : ℝ) < mgPolyVIh 3 - mgPolyVD10h 3 ∧ mgPolyVIh 3 - mgPolyVD10h 3 < -0.1632 ∧
    (0.0285 : ℝ) < mgPolyVIh 1.10 - mgPolyVD10h 1.10 ∧ mgPolyVIh 1.10 - mgPolyVD10h 1.10 < 0.0290 ∧
    (-0.1569 : ℝ) < mgPolyVOh 3 - mgPolyVD10h 3 ∧ mgPolyVOh 3 - mgPolyVD10h 3 < -0.1561 ∧
    (0.0259 : ℝ) < mgPolyVOh 1.10 - mgPolyVD10h 1.10 ∧ mgPolyVOh 1.10 - mgPolyVD10h 1.10 < 0.0263 ∧
    (-0.0267 : ℝ) < mgPolyVOh 3 - mgPolyVD6d 3 ∧ mgPolyVOh 3 - mgPolyVD6d 3 < -0.0259 ∧
    (0.0065 : ℝ) < mgPolyVOh 1.10 - mgPolyVD6d 1.10 ∧ mgPolyVOh 1.10 - mgPolyVD6d 1.10 < 0.0070 ∧
    (-0.1306 : ℝ) < mgPolyVD6d 3 - mgPolyVD10h 3 ∧ mgPolyVD6d 3 - mgPolyVD10h 3 < -0.1298 ∧
    (0.0191 : ℝ) < mgPolyVD6d 1.10 - mgPolyVD10h 1.10 ∧ mgPolyVD6d 1.10 - mgPolyVD10h 1.10 < 0.0196 ∧
    (0.545773 : ℝ) < mgChIh1 * 1.10661 ∧
    (0.545773 : ℝ) < 1 * 1.10665 ∧
    (0.545773 : ℝ) < mgD6dB * 1.10617 ∧
    (0.545773 : ℝ) < 2 * Real.sin (π / 10) * 1.10248 := by
  obtain ⟨fIh_lo, fIh_hi, fOh_lo, fOh_hi, f6_lo, f6_hi, f10_lo, f10_hi⟩ := magnesium_poly_far_brackets
  obtain ⟨wIh_lo, wIh_hi, wOh_lo, wOh_hi, w6_lo, w6_hi, w10_lo, w10_hi⟩ := magnesium_poly_well_brackets
  obtain ⟨hIh1_lo, _, _, _, _, _, _, _, hb_lo, _, _, _, _, _, _, _, _, _, _, _, hs1_lo, _⟩ :=
    magnesium_poly_chord_bounds
  refine ⟨by linarith only [fIh_hi, fOh_lo], by linarith only [fOh_hi, f6_lo],
    by linarith only [f6_hi, f10_lo],
    by linarith only [w10_hi, w6_lo], by linarith only [w6_hi, wOh_lo],
    by linarith only [wOh_hi, wIh_lo],
    by linarith only [fIh_lo, fOh_hi], by linarith only [fIh_hi, fOh_lo],
    by linarith only [wIh_lo, wOh_hi], by linarith only [wIh_hi, wOh_lo],
    by linarith only [fIh_lo, f6_hi], by linarith only [fIh_hi, f6_lo],
    by linarith only [wIh_lo, w6_hi], by linarith only [wIh_hi, w6_lo],
    by linarith only [fIh_lo, f10_hi], by linarith only [fIh_hi, f10_lo],
    by linarith only [wIh_lo, w10_hi], by linarith only [wIh_hi, w10_lo],
    by linarith only [fOh_lo, f10_hi], by linarith only [fOh_hi, f10_lo],
    by linarith only [wOh_lo, w10_hi], by linarith only [wOh_hi, w10_lo],
    by linarith only [fOh_lo, f6_hi], by linarith only [fOh_hi, f6_lo],
    by linarith only [wOh_lo, w6_hi], by linarith only [wOh_hi, w6_lo],
    by linarith only [f6_lo, f10_hi], by linarith only [f6_hi, f10_lo],
    by linarith only [w6_lo, w10_hi], by linarith only [w6_hi, w10_lo],
    by linarith only [hIh1_lo], by norm_num, by linarith only [hb_lo], by linarith only [hs1_lo]⟩

/-- **Relativistic kinetic-to-well ceiling at `Z = 12` (Eq. 9 of `dst-012magnesium.tex`):**
`T_rel(ℏ/ℓ_E) / (12 k e² / (4 ℓ_E)) < 4 / (12 α) = 1 / (3 α) ∈ (45.67, 45.68)`, while the
nonrelativistic ratio is strictly larger. -/
theorem magnesium_relativistic_kinetic_exclusion {m c hbar_v ke2 lE : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hh : 0 < hbar_v) (hke2 : 0 < ke2) (hlE : 0 < lE) :
    let Trel := Real.sqrt ((hbar_v * c / lE) ^ 2 + (m * c ^ 2) ^ 2) - m * c ^ 2
    let Vwell := 12 * ke2 / (4 * lE)
    let Tnr := (hbar_v / lE) ^ 2 / (2 * m)
    let a0_v := hbar_v ^ 2 / (m * ke2)
    Trel / Vwell < hbar_v * c / (3 * ke2) ∧
      Tnr / Vwell = a0_v / (6 * lE) ∧
      45.678 < 1 / (3 * alpha) ∧ 1 / (3 * alpha) < 45.679 := by
  dsimp only
  have hmc : 0 < m * c ^ 2 := by positivity
  have hpc : 0 < hbar_v * c / lE := by positivity
  have hV : 0 < 12 * ke2 / (4 * lE) := by positivity
  have hsqrt : Real.sqrt ((hbar_v * c / lE) ^ 2 + (m * c ^ 2) ^ 2) < hbar_v * c / lE + m * c ^ 2 := by
    rw [Real.sqrt_lt' (by positivity)]; nlinarith
  have hTrel : Real.sqrt ((hbar_v * c / lE) ^ 2 + (m * c ^ 2) ^ 2) - m * c ^ 2 < hbar_v * c / lE := by
    linarith
  refine ⟨?_, ?_, by norm_num [alpha], by norm_num [alpha]⟩
  · rw [div_lt_iff₀ hV]
    have hEq : (hbar_v * c / (3 * ke2)) * (12 * ke2 / (4 * lE)) = hbar_v * c / lE := by
      field_simp [hke2.ne', hlE.ne']; ring
    linarith
  · field_simp [hm.ne', hke2.ne', hlE.ne']; ring

/-- **Relativistic Herbst–Salpeter lower bound (`-4857.27 eV` per electron, `-58.287 keV` for
`N = 12`) and `ℓ_Q` groove depth (`-3.129 × 10²⁷ eV/e`, `-3.755 × 10²⁸ eV` for `N = 12`) at
`Z = 12`:** certifies the >23-order-of-magnitude gap in Section 3 of `dst-012magnesium.tex`. -/
theorem magnesium_herbst_salpeter_and_groove_depth :
    let mc2_eV : ℝ := me * cLight ^ 2 / eCharge
    let eta_hs : ℝ := π * 12 * alpha / 2
    let hs_eV : ℝ := -mc2_eV * (1 - Real.sqrt (1 - eta_hs ^ 2))
    let lQ : ℝ := Real.sqrt (alpha * hbar * (6.67430e-11 : ℝ) / cLight ^ 3)
    let ke2 : ℝ := alpha * hbar * cLight
    let groove_eV : ℝ := -(12 * ke2 / (4 * lQ)) / eCharge
    (-4857.4 : ℝ) < hs_eV ∧ hs_eV < (-4857.1 : ℝ) ∧
      (-58.289 : ℝ) < 12 * hs_eV / 1000 ∧ 12 * hs_eV / 1000 < (-58.285 : ℝ) ∧
      (-3.130e27 : ℝ) < groove_eV ∧ groove_eV < (-3.128e27 : ℝ) ∧
      (-3.756e28 : ℝ) < 12 * groove_eV ∧ 12 * groove_eV < (-3.753e28 : ℝ) := by
  dsimp only
  have hmc2_lo : (510998.94 : ℝ) < me * cLight ^ 2 / eCharge := by norm_num [me, cLight, eCharge]
  have hmc2_hi : me * cLight ^ 2 / eCharge < (510998.96 : ℝ) := by norm_num [me, cLight, eCharge]
  have hpi_lo : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := pi_lt_d6
  have heta_lo : (0.1375516 : ℝ) < π * 12 * alpha / 2 := by dsimp only [alpha]; nlinarith only [hpi_lo]
  have heta_hi : π * 12 * alpha / 2 < (0.1375520 : ℝ) := by dsimp only [alpha]; nlinarith only [hpi_hi]
  have hsq_lo : (0.9904945 : ℝ) < Real.sqrt (1 - (π * 12 * alpha / 2) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith only [heta_lo, heta_hi]
  have hsq_hi : Real.sqrt (1 - (π * 12 * alpha / 2) ^ 2) < (0.9904947 : ℝ) := by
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
  have hhs_lo : (-4857.4 : ℝ) < -(me * cLight ^ 2 / eCharge) * (1 - Real.sqrt (1 - (π * 12 * alpha / 2) ^ 2)) := by
    nlinarith only [hmc2_hi, hsq_lo]
  have hhs_hi : -(me * cLight ^ 2 / eCharge) * (1 - Real.sqrt (1 - (π * 12 * alpha / 2) ^ 2)) < (-4857.1 : ℝ) := by
    nlinarith only [hmc2_lo, hsq_hi]
  have hg_lo : (-3.130e27 : ℝ) < -(12 * (alpha * hbar * cLight) /
      (4 * Real.sqrt (alpha * hbar * (6.67430e-11 : ℝ) / cLight ^ 3))) / eCharge := by
    rw [lt_div_iff₀ he_pos]
    have hpos : (12 * (alpha * hbar * cLight) /
        (4 * Real.sqrt (alpha * hbar * (6.67430e-11 : ℝ) / cLight ^ 3))) < 3.130e27 * eCharge := by
      rw [div_lt_iff₀ (by positivity)]
      dsimp only [eCharge]; nlinarith only [hke2_hi, hlQ_lo]
    linarith
  have hg_hi : -(12 * (alpha * hbar * cLight) /
      (4 * Real.sqrt (alpha * hbar * (6.67430e-11 : ℝ) / cLight ^ 3))) / eCharge < (-3.128e27 : ℝ) := by
    rw [div_lt_iff₀ he_pos]
    have hpos : 3.128e27 * eCharge < (12 * (alpha * hbar * cLight) /
        (4 * Real.sqrt (alpha * hbar * (6.67430e-11 : ℝ) / cLight ^ 3))) := by
      rw [lt_div_iff₀ (by positivity)]
      dsimp only [eCharge]; nlinarith only [hke2_lo, hlQ_hi]
    linarith
  exact ⟨hhs_lo, hhs_hi, by linarith only [hhs_lo], by linarith only [hhs_hi],
    hg_lo, hg_hi, by linarith only [hg_lo], by linarith only [hg_hi]⟩

/-! ### 3. Mg XII (`²⁴Mg¹¹⁺`) exact Dirac spectrum, Lyman-α doublet, and normal-mass isotope shifts -/

/-- Exact reduced-mass point-Coulomb Dirac binding energy formula (Eq. 14 of `dst-012magnesium.tex`)
in eV for `Z = 12` at reduced-mass factor `η`. -/
noncomputable def mgDiracBind (η : ℝ) (n : ℕ) (j : ℝ) : ℝ :=
  (me * η * cLight ^ 2 / eCharge) *
    (1 - 1 / Real.sqrt (1 + (12 * alpha / ((n : ℝ) - j - 1 / 2 +
      Real.sqrt ((j + 1 / 2) ^ 2 - (12 * alpha) ^ 2))) ^ 2))

/-- Quantitative `²⁴Mg¹¹⁺` spectroscopic brackets:
- ground Bohr radius `4.40991 pm`, nonrelativistic `1s` energy `-1959.17499 eV`;
- normal-mass `1s` isotope shifts `+1.796 meV` (`²⁵Mg-²⁴Mg`) and `+3.447 meV` (`²⁶Mg-²⁴Mg`);
- reduced-mass Dirac bindings `B_{1,1/2}^D = 1962.94529 eV` (`+0.28140 eV` above NIST `1962.663889 eV`),
  `B_{2,1/2}^D = 490.97219 eV`, `B_{2,3/2}^D = 490.02871 eV`, `2p` fine structure `0.94348 eV`;
- Lyman-α wavelengths `0.84176 nm` (`2p_{3/2} → 1s_{1/2}`) and `0.84230 nm` (`2p_{1/2} → 1s_{1/2}`),
  statistically weighted centroid `0.84194 nm`. -/
theorem magnesium_ion_dirac_exact_brackets :
    let a_Mg11p_pm : ℝ := (a0 * 1e12 / 12) / mgEta24
    let E1s_nr : ℝ := -144 * mgRy24
    let is25_meV : ℝ := 144 * (mgRy25 - mgRy24) * 1000
    let is26_meV : ℝ := 144 * (mgRy26 - mgRy24) * 1000
    let B1s : ℝ := mgDiracBind mgEta24 1 (1 / 2)
    let B2p12 : ℝ := mgDiracBind mgEta24 2 (1 / 2)
    let B2p32 : ℝ := mgDiracBind mgEta24 2 (3 / 2)
    let lam_32 : ℝ := hcNm / (B1s - B2p32)
    let lam_12 : ℝ := hcNm / (B1s - B2p12)
    let lam_wt : ℝ := (2 * lam_32 + lam_12) / 3
    4.40990 < a_Mg11p_pm ∧ a_Mg11p_pm < 4.40992 ∧
      -1959.1751 < E1s_nr ∧ E1s_nr < -1959.1749 ∧
      1.795 < is25_meV ∧ is25_meV < 1.797 ∧
      3.446 < is26_meV ∧ is26_meV < 3.448 ∧
      1962.9450 < B1s ∧ B1s < 1962.9456 ∧
      0.2811 < B1s - 1962.663889 ∧ B1s - 1962.663889 < 0.2817 ∧
      490.9720 < B2p12 ∧ B2p12 < 490.9724 ∧
      490.0285 < B2p32 ∧ B2p32 < 490.0290 ∧
      0.9433 < B2p12 - B2p32 ∧ B2p12 - B2p32 < 0.9437 ∧
      0.84175 < lam_32 ∧ lam_32 < 0.84177 ∧
      0.84229 < lam_12 ∧ lam_12 < 0.84231 ∧
      0.84193 < lam_wt ∧ lam_wt < 0.84195 := by
  dsimp only
  have hmc2_24_lo : (510987.25 : ℝ) < me * mgEta24 * cLight ^ 2 / eCharge := by
    norm_num [me, mgEta24, mgM24, mgTotalBindEv, cLight, eCharge, uAmu]
  have hmc2_24_hi : me * mgEta24 * cLight ^ 2 / eCharge < (510987.27 : ℝ) := by
    norm_num [me, mgEta24, mgM24, mgTotalBindEv, cLight, eCharge, uAmu]
  have hza2_lo : (0.0076681950 : ℝ) < (12 * alpha) ^ 2 := by norm_num [alpha]
  have hza2_hi : (12 * alpha) ^ 2 < (0.0076681952 : ℝ) := by norm_num [alpha]
  have hg1_lo : (0.9961585239 : ℝ) < Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (12 * alpha) ^ 2) := by
    rw [lt_sqrt (by norm_num)]; linarith only [hza2_hi]
  have hg1_hi : Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (12 * alpha) ^ 2) < (0.9961585242 : ℝ) := by
    rw [sqrt_lt' (by norm_num)]; linarith only [hza2_lo]
  have hg2_lo : (1.9980820315 : ℝ) < Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (12 * alpha) ^ 2) := by
    rw [lt_sqrt (by norm_num)]; linarith only [hza2_hi]
  have hg2_hi : Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (12 * alpha) ^ 2) < (1.9980820317 : ℝ) := by
    rw [sqrt_lt' (by norm_num)]; linarith only [hza2_lo]
  have h1s_id : mgDiracBind mgEta24 1 (1 / 2) =
      (me * mgEta24 * cLight ^ 2 / eCharge) * (1 - Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (12 * alpha) ^ 2)) := by
    unfold mgDiracBind
    set g1 := Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (12 * alpha) ^ 2)
    have hg1_pos : 0 < g1 := lt_trans (by norm_num) hg1_lo
    have hg1_sq : g1 ^ 2 = 1 - (12 * alpha) ^ 2 := by
      dsimp [g1]; rw [Real.sq_sqrt (by linarith only [hza2_hi])]; ring
    have hdenom : (1 : ℝ) - 1 / 2 - 1 / 2 + g1 = g1 := by ring
    have hrad : 1 + (12 * alpha / g1) ^ 2 = (1 / g1) ^ 2 := by
      field_simp [hg1_pos.ne']; linarith only [hg1_sq]
    have hsq : Real.sqrt (1 + (12 * alpha / g1) ^ 2) = 1 / g1 := by
      rw [hrad, Real.sqrt_sq (by positivity)]
    have hsimp : 1 / (1 / g1) = g1 := by field_simp [hg1_pos.ne']
    simp only [Nat.cast_one]; rw [hdenom, hsq, hsimp]
  have hB1s_lo : (1962.9450 : ℝ) < mgDiracBind mgEta24 1 (1 / 2) := by
    rw [h1s_id]; nlinarith only [hmc2_24_lo, hg1_hi]
  have hB1s_hi : mgDiracBind mgEta24 1 (1 / 2) < (1962.9455 : ℝ) := by
    rw [h1s_id]; nlinarith only [hmc2_24_hi, hg1_lo]
  have h2p12_id : mgDiracBind mgEta24 2 (1 / 2) =
      (me * mgEta24 * cLight ^ 2 / eCharge) *
        (1 - Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (12 * alpha) ^ 2)) / 2)) := by
    unfold mgDiracBind
    set g1 := Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (12 * alpha) ^ 2)
    have hg1_pos : 0 < 1 + g1 := by linarith only [hg1_lo]
    have hg1_sq : g1 ^ 2 = 1 - (12 * alpha) ^ 2 := by
      dsimp [g1]; rw [Real.sq_sqrt (by linarith only [hza2_hi])]; ring
    have hdenom : (2 : ℝ) - 1 / 2 - 1 / 2 + g1 = 1 + g1 := by ring
    have hrad : 1 + (12 * alpha / (1 + g1)) ^ 2 = 2 / (1 + g1) := by
      field_simp [hg1_pos.ne']; nlinarith only [hg1_sq]
    have hinv : 1 / Real.sqrt (2 / (1 + g1)) = Real.sqrt ((1 + g1) / 2) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_div hg1_pos.le]
      have h2ne : Real.sqrt 2 ≠ 0 := by positivity
      have hgne : Real.sqrt (1 + g1) ≠ 0 := by positivity
      field_simp [h2ne, hgne]
    simp only [Nat.cast_ofNat]; rw [hdenom, hrad, hinv]
  have hs2p12_lo : (0.9990391693 : ℝ) <
      Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (12 * alpha) ^ 2)) / 2) := by
    rw [lt_sqrt (by norm_num)]; linarith only [hg1_lo]
  have hs2p12_hi : Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (12 * alpha) ^ 2)) / 2) <
      (0.9990391695 : ℝ) := by
    rw [sqrt_lt' (by norm_num)]; linarith only [hg1_hi]
  have hB2p12_lo : (490.9720 : ℝ) < mgDiracBind mgEta24 2 (1 / 2) := by
    rw [h2p12_id]; nlinarith only [hmc2_24_lo, hs2p12_hi]
  have hB2p12_hi : mgDiracBind mgEta24 2 (1 / 2) < (490.9724 : ℝ) := by
    rw [h2p12_id]; nlinarith only [hmc2_24_hi, hs2p12_lo]
  have h2p32_id : mgDiracBind mgEta24 2 (3 / 2) =
      (me * mgEta24 * cLight ^ 2 / eCharge) *
        (1 - Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (12 * alpha) ^ 2) / 2) := by
    unfold mgDiracBind
    set g2 := Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (12 * alpha) ^ 2)
    have hg2_pos : 0 < g2 := lt_trans (by norm_num) hg2_lo
    have hg2_sq : g2 ^ 2 = 4 - (12 * alpha) ^ 2 := by
      dsimp [g2]; rw [Real.sq_sqrt (by linarith only [hza2_hi])]; ring
    have hdenom : (2 : ℝ) - 3 / 2 - 1 / 2 + g2 = g2 := by ring
    have hrad : 1 + (12 * alpha / g2) ^ 2 = (2 / g2) ^ 2 := by
      field_simp [hg2_pos.ne']; linarith only [hg2_sq]
    have hsq : Real.sqrt (1 + (12 * alpha / g2) ^ 2) = 2 / g2 := by
      rw [hrad, Real.sqrt_sq (by positivity)]
    have hsimp : 1 / (2 / g2) = g2 / 2 := by field_simp [hg2_pos.ne']
    simp only [Nat.cast_ofNat]; rw [hdenom, hsq, hsimp]
  have hB2p32_lo : (490.0285 : ℝ) < mgDiracBind mgEta24 2 (3 / 2) := by
    rw [h2p32_id]; nlinarith only [hmc2_24_lo, hg2_hi]
  have hB2p32_hi : mgDiracBind mgEta24 2 (3 / 2) < (490.0290 : ℝ) := by
    rw [h2p32_id]; nlinarith only [hmc2_24_hi, hg2_lo]
  have hfs_lo : (0.9433 : ℝ) < mgDiracBind mgEta24 2 (1 / 2) - mgDiracBind mgEta24 2 (3 / 2) := by
    rw [h2p12_id, h2p32_id]
    have hgap : (0.0000018462 : ℝ) <
        Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (12 * alpha) ^ 2) / 2 -
        Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (12 * alpha) ^ 2)) / 2) := by
      linarith only [hs2p12_hi, hg2_lo]
    have hfac :
        (me * mgEta24 * cLight ^ 2 / eCharge) *
          (1 - Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (12 * alpha) ^ 2)) / 2)) -
        (me * mgEta24 * cLight ^ 2 / eCharge) *
          (1 - Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (12 * alpha) ^ 2) / 2) =
        (me * mgEta24 * cLight ^ 2 / eCharge) *
          (Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (12 * alpha) ^ 2) / 2 -
           Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (12 * alpha) ^ 2)) / 2)) := by ring
    rw [hfac]; nlinarith only [hmc2_24_lo, hgap]
  have hfs_hi : mgDiracBind mgEta24 2 (1 / 2) - mgDiracBind mgEta24 2 (3 / 2) < (0.9437 : ℝ) := by
    rw [h2p12_id, h2p32_id]
    have hgap :
        Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (12 * alpha) ^ 2) / 2 -
        Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (12 * alpha) ^ 2)) / 2) <
        (0.0000018468 : ℝ) := by
      linarith only [hs2p12_lo, hg2_hi]
    have hfac :
        (me * mgEta24 * cLight ^ 2 / eCharge) *
          (1 - Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (12 * alpha) ^ 2)) / 2)) -
        (me * mgEta24 * cLight ^ 2 / eCharge) *
          (1 - Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (12 * alpha) ^ 2) / 2) =
        (me * mgEta24 * cLight ^ 2 / eCharge) *
          (Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (12 * alpha) ^ 2) / 2 -
           Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (12 * alpha) ^ 2)) / 2)) := by ring
    rw [hfac]; nlinarith only [hmc2_24_hi, hgap]
  have hhc_lo : (1239.8419 : ℝ) < hcNm := by norm_num [hcNm, hPlanck, cLight, eCharge]
  have hhc_hi : hcNm < (1239.8420 : ℝ) := by norm_num [hcNm, hPlanck, cLight, eCharge]
  have hd32_lo : (1472.916 : ℝ) < mgDiracBind mgEta24 1 (1 / 2) - mgDiracBind mgEta24 2 (3 / 2) := by
    linarith only [hB1s_lo, hB2p32_hi]
  have hd32_hi : mgDiracBind mgEta24 1 (1 / 2) - mgDiracBind mgEta24 2 (3 / 2) < (1472.918 : ℝ) := by
    linarith only [hB1s_hi, hB2p32_lo]
  have hd12_lo : (1471.972 : ℝ) < mgDiracBind mgEta24 1 (1 / 2) - mgDiracBind mgEta24 2 (1 / 2) := by
    linarith only [hB1s_lo, hB2p12_hi]
  have hd12_hi : mgDiracBind mgEta24 1 (1 / 2) - mgDiracBind mgEta24 2 (1 / 2) < (1471.974 : ℝ) := by
    linarith only [hB1s_hi, hB2p12_lo]
  have hlam32_lo : (0.84175 : ℝ) < hcNm / (mgDiracBind mgEta24 1 (1 / 2) - mgDiracBind mgEta24 2 (3 / 2)) := by
    rw [lt_div_iff₀ (by linarith only [hd32_lo])]; nlinarith only [hhc_lo, hd32_hi]
  have hlam32_hi : hcNm / (mgDiracBind mgEta24 1 (1 / 2) - mgDiracBind mgEta24 2 (3 / 2)) < (0.84177 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hd32_lo])]; nlinarith only [hhc_hi, hd32_lo]
  have hlam12_lo : (0.84229 : ℝ) < hcNm / (mgDiracBind mgEta24 1 (1 / 2) - mgDiracBind mgEta24 2 (1 / 2)) := by
    rw [lt_div_iff₀ (by linarith only [hd12_lo])]; nlinarith only [hhc_lo, hd12_hi]
  have hlam12_hi : hcNm / (mgDiracBind mgEta24 1 (1 / 2) - mgDiracBind mgEta24 2 (1 / 2)) < (0.84231 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hd12_lo])]; nlinarith only [hhc_hi, hd12_lo]
  exact ⟨by norm_num [a0, hbar, me, cLight, alpha, mgEta24, mgM24, mgTotalBindEv, eCharge, uAmu],
    by norm_num [a0, hbar, me, cLight, alpha, mgEta24, mgM24, mgTotalBindEv, eCharge, uAmu],
    by obtain ⟨_, hRy_hi⟩ := mgRy24_bounds; linarith,
    by obtain ⟨hRy_lo, _⟩ := mgRy24_bounds; linarith,
    by norm_num [mgRy25, mgRy24, rydberg, hartree, mgEta25, mgEta24, mgM25, mgM24, mgTotalBindEv,
      me, cLight, alpha, eCharge, uAmu],
    by norm_num [mgRy25, mgRy24, rydberg, hartree, mgEta25, mgEta24, mgM25, mgM24, mgTotalBindEv,
      me, cLight, alpha, eCharge, uAmu],
    by norm_num [mgRy26, mgRy24, rydberg, hartree, mgEta26, mgEta24, mgM26, mgM24, mgTotalBindEv,
      me, cLight, alpha, eCharge, uAmu],
    by norm_num [mgRy26, mgRy24, rydberg, hartree, mgEta26, mgEta24, mgM26, mgM24, mgTotalBindEv,
      me, cLight, alpha, eCharge, uAmu],
    hB1s_lo, by linarith only [hB1s_hi], by linarith only [hB1s_lo], by linarith only [hB1s_hi],
    hB2p12_lo, hB2p12_hi, hB2p32_lo, hB2p32_hi, hfs_lo, hfs_hi,
    hlam32_lo, hlam32_hi, hlam12_lo, hlam12_hi,
    by linarith only [hlam32_lo, hlam12_lo], by linarith only [hlam32_hi, hlam12_hi]⟩

/-! ### 4. Thirteen/fourteen-body center-of-mass separation and twelve-stage Curie sequence -/

/-- Exact thirteen-body (`Z = 12`, `N = 12`, `C(12, 2) = 66` mass-polarization pairs) center-of-mass
kinetic-energy separation for neutral magnesium. -/
theorem magnesium_thirteen_body_cm_kinetic {M m : ℝ} (hM : 0 < M) (hm : 0 < m)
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

/-- Exact fourteen-body (`Z = 12`, `N = 13`, `C(13, 2) = 78` mass-polarization pairs) center-of-mass
kinetic-energy separation for the magnesium negative-ion channel `Mg⁻`. -/
theorem magnesium_anion_fourteen_body_cm_kinetic {M m : ℝ} (hM : 0 < M) (hm : 0 < m)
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

/-- Exact twelve-stage squared electronic Curie moment sequence
`(3, 0, 3, 0, 1/3, 0, 15, 27/2, 20/3, 0, 3, 0)` from `Mg¹¹⁺ (1s ²S_{1/2})` through closed-core
`Mg²⁺ (2p⁶ ¹S₀)` and paramagnetic `Mg⁺ ([Ne] 3s ²S_{1/2})` to closed-subshell diamagnetic neutral
`Mg ([Ne] 3s² ¹S₀)`. -/
theorem magnesium_twelve_stage_curie_sequence :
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
      (0 : ℚ) = 0 := by
  have h := sodium_eleven_stage_curie_sequence
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2, rfl⟩

end DoubleSpacetimeTheory
