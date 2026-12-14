import DoubleSpacetimeTheory.ElectronShell.Fluorine

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# The neon atom in DST: canonical CODATA constants, Ne X scale bounds,
# non-perturbative ground-state lower bound, three ten-charge geometries
# with complete three-way signed-kernel reversal, eleven-body recoil,
# exact Dirac spectrum / isotope shift, and ten-stage Landé algebra

This module provides the foundational theorems of `papers/atoms/dst-010neon.tex` inside
double spacetime theory (DST), using the canonical CODATA 2018 identifiers from `Codata.lean`:

1. **Canonical `²⁰Ne`, `²¹Ne`, and `²²Ne` bare nuclear masses and reduced-mass factors.**
2. **Ne X (`Z = 10`) spectroscopic scale bounds and non-perturbative lower bound.**
   The leading short-range signed shift scales as `Z³ = 1000` over hydrogen and `1000/729` over
   `F⁸⁺`, with `1s : 2s : 2p = 24 : 3 : 1` and no common Rydberg rescaling. Independently of the
   weak-field expansion, the Temple spectral-variance bound yields `> 55.17 eV` at `ℓ_C` and
   `> 0.4679 eV` at `r_cl`, both strictly exceeding the `0.1488 eV` Dirac-to-NIST margin.
3. **Three classical (`ℏ → 0`) ten-charge spherical geometries (`D_{4d}` gyroelongated square
   bipyramid, `D_{5d}` pentagonal antiprism, `D_{8h}` octagonal bipyramid):**
   - Exact pair counts `C(10, 2) = 45` and strict far-field Coulomb ordering
     `C_far(D_{4d}) < C_far(D_{5d}) < C_far(D_{8h}) < 10`.
   - Complete three-way ordering inversion in the outer signed potential well:
     `{\cal V}_{4d}(3) < {\cal V}_{5d}(3) < {\cal V}_{8h}(3)` reverses strictly to
     `{\cal V}_{8h}(1.12) < {\cal V}_{5d}(1.12) < {\cal V}_{4d}(1.12)`, while all chords at the
     radial minima stay strictly outside the outermost time zero `r_{E,0}^{null}`.
   - Relativistic kinetic ceiling `2 / (5 α) ∈ (54.814, 54.815)`, Herbst–Salpeter lower bound
     `-3368.2 eV` per electron (`-33.68 keV` for `N = 10`), and `ℓ_Q` groove depth
     `-2.607 × 10²⁷ eV`.
4. **Ne X reduced mass, exact point-Coulomb Dirac bindings, Lyman-α doublet, and
   `²²Ne⁹⁺ - ²⁰Ne⁹⁺` normal mass isotope shift (`+3.400 meV`).**
5. **Exact eleven-body (`N = 10`, `45` pairs) center-of-mass separation and ten-stage Landé /
   electronic Curie moment sequence `(3, 0, 3, 0, 1/3, 0, 15, 27/2, 20/3, 0)`.**
-/

open Real Filter Topology Matrix

namespace DoubleSpacetimeTheory

/-! ### 0. Canonical `²⁰Ne`, `²¹Ne`, `²²Ne` nuclear masses and reduced-mass factors -/

/-- Total NIST electronic binding energy of neutral neon `∑_{j=1}^{10} I_j = 3511.69727 eV`. -/
noncomputable abbrev neTotalBindEv : ℝ := 3511.69727

/-- Bare nuclear mass of `²⁰Ne` in kg (`19.9924401753 u - 10 m_e + 3511.69727 eV/c²`). -/
noncomputable abbrev neM20 : ℝ :=
  19.9924401753 * uAmu - 10 * me + neTotalBindEv * eCharge / cLight ^ 2

/-- Bare nuclear mass of `²¹Ne` in kg (`20.99384669 u - 10 m_e + 3511.69727 eV/c²`). -/
noncomputable abbrev neM21 : ℝ :=
  20.99384669 * uAmu - 10 * me + neTotalBindEv * eCharge / cLight ^ 2

/-- Bare nuclear mass of `²²Ne` in kg (`21.991385114 u - 10 m_e + 3511.69727 eV/c²`). -/
noncomputable abbrev neM22 : ℝ :=
  21.991385114 * uAmu - 10 * me + neTotalBindEv * eCharge / cLight ^ 2

noncomputable abbrev neEta20 : ℝ := 1 / (1 + me / neM20)
noncomputable abbrev neEta21 : ℝ := 1 / (1 + me / neM21)
noncomputable abbrev neEta22 : ℝ := 1 / (1 + me / neM22)

noncomputable abbrev neHa20 : ℝ := hartree * neEta20
noncomputable abbrev neRy20 : ℝ := rydberg * neEta20

lemma neMassRatio_bounds :
    (36433.99 : ℝ) < neM20 / me ∧ neM20 / me < 36434.01 ∧
      (0.99997255 : ℝ) < neEta20 ∧ neEta20 < 0.99997256 ∧
      (38259.44 : ℝ) < neM21 / me ∧ neM21 / me < 38259.46 ∧
      (0.99997386 : ℝ) < neEta21 ∧ neEta21 < 0.99997387 ∧
      (40077.84 : ℝ) < neM22 / me ∧ neM22 / me < 40077.86 ∧
      (0.99997504 : ℝ) < neEta22 ∧ neEta22 < 0.99997505 := by
  norm_num [neM20, neM21, neM22, neEta20, neEta21, neEta22, neTotalBindEv, uAmu, me, eCharge, cLight]

lemma neHa20_bounds : (27.210639 : ℝ) < neHa20 ∧ neHa20 < 27.210640 := by
  norm_num [neHa20, hartree, neEta20, neM20, neTotalBindEv, me, cLight, alpha, eCharge, uAmu]

lemma neRy20_bounds : (13.605319 : ℝ) < neRy20 ∧ neRy20 < 13.605320 := by
  norm_num [neRy20, rydberg, hartree, neEta20, neM20, neTotalBindEv, me, cLight, alpha, eCharge, uAmu]

/-- Wavelength bracket `lam_lo < hcNm / (dE * neHa20) < lam_hi` from `0 < dE_lo < dE < dE_hi`. -/
lemma neWavelength_bounds {dE dE_lo dE_hi lam_lo lam_hi : ℝ}
    (hpos : 0 < dE_lo) (hlo : dE_lo < dE) (hhi : dE < dE_hi)
    (hlam_lo : 0 ≤ lam_lo)
    (h1 : lam_lo * (dE_hi * 27.210640) < 1239.84)
    (h2 : 1239.85 < lam_hi * (dE_lo * 27.210639)) :
    lam_lo < hcNm / (dE * neHa20) ∧ hcNm / (dE * neHa20) < lam_hi :=
  wavelength_bounds (ha := neHa20) (hc := hcNm) neHa20_bounds hcNm_bounds
    hpos hlo hhi hlam_lo h1 h2 (by norm_num) (by norm_num)

/-! ### 1. Ne X (`Z = 10`) spectroscopic scale bounds and non-perturbative ground-state bound -/

/-- At nuclear charge `Z = 10`, the first-order signed shifts of `α³ m_e c²` stand in the exact
ratios `24 : 3 : 1`, amplified by `10³ = 1000` over hydrogen and `1000 / 729 ∈ (1.37174, 1.37175)`
over `F⁸⁺`. -/
theorem neon_ion_shift_coefficients :
    ionShiftStatement (10 : ℚ) ∧
      (10 : ℚ) ^ 3 = 1000 ∧
      (1.37174 : ℚ) < (10 : ℚ) ^ 3 / 9 ^ 3 ∧ (10 : ℚ) ^ 3 / 9 ^ 3 < 1.37175 := by
  exact ⟨ionShiftRatios (10 : ℚ) (by norm_num), by norm_num, by norm_num, by norm_num⟩

/-- No common rescaling `1 + ε` of the Rydberg energy can simultaneously absorb the
`(n, ℓ)`-dependent first-order signed shift of `Ne⁹⁺` across `(2s, 2p)`. -/
theorem neon_ion_no_common_rescaling {lam ε : ℝ} (hlam : lam ≠ 0) :
    ¬ (-(100 : ℝ) * (1 + ε) = -100 + 8000 * lam ∧
       -(25 : ℝ) * (1 + ε) = -25 + 1000 * lam ∧
       -(25 : ℝ) * (1 + ε) = -25 + (1000 / 3 : ℝ) * lam) := by
  rintro ⟨_, h2s, h2p⟩
  exact hlam (by linarith)

/-- Quantitative `²⁰Ne⁹⁺` leading signed-channel shifts at `ℓ_C`, `r_cl`, and `ℓ_Q`
(matching Table 1 of `dst-010neon.tex`). Note that `ℓ_E / a_μ = η₂₀ (ℓ_E / a₀)`. -/
theorem neon_ion_scale_exclusion_brackets :
    let dE1s_lC : ℝ := 8 * 1000 * neRy20 * (alpha * neEta20)
    let dE2s2p_lC : ℝ := (2 / 3 : ℝ) * 1000 * neRy20 * (alpha * neEta20)
    let dE1s_rcl : ℝ := 8 * 1000 * neRy20 * (alpha ^ 2 * neEta20)
    let dE2s2p_rcl : ℝ := (2 / 3 : ℝ) * 1000 * neRy20 * (alpha ^ 2 * neEta20)
    let dE1s_lQ : ℝ := 8 * 1000 * neRy20 * (2.609104e-26 * neEta20)
    let dE2s2p_lQ : ℝ := (2 / 3 : ℝ) * 1000 * neRy20 * (2.609104e-26 * neEta20)
    794.23 < dE1s_lC ∧ dE1s_lC < 794.25 ∧
      66.186 < dE2s2p_lC ∧ dE2s2p_lC < 66.188 ∧
      5.7958 < dE1s_rcl ∧ dE1s_rcl < 5.7960 ∧
      0.48298 < dE2s2p_rcl ∧ dE2s2p_rcl < 0.48300 ∧
      2.839e-21 < dE1s_lQ ∧ dE1s_lQ < 2.841e-21 ∧
      2.365e-22 < dE2s2p_lQ ∧ dE2s2p_lQ < 2.368e-22 := by
  norm_num [neRy20, rydberg, hartree, neEta20, neM20, neTotalBindEv, me, cLight, alpha, eCharge, uAmu]

/-- Non-perturbative `²⁰Ne⁹⁺` Temple spectral-variance ground-state lower bounds at `ℓ_C`
(`55.18 eV`, `p w = 0.04719 < 3/4`) and `r_cl` (`0.4680 eV`, `p w = 3.44 × 10⁻⁴ < 3/4`), both
strictly exceeding the `0.1488 eV` difference between the reduced-mass Dirac binding energy and
the evaluated NIST reference. -/
theorem neon_nonperturbative_exclusion_brackets :
    let B : ℝ := 100 * neRy20
    let p : ℝ := 1 - 5 * Real.exp (-2)
    let wC : ℝ := 20 * neEta20 * alpha
    let wr : ℝ := 20 * neEta20 * alpha ^ 2
    let lbC : ℝ := B * (p * wC - p * (1 - p) * wC ^ 2 / (3 / 4 - p * wC))
    let lbr : ℝ := B * (p * wr - p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr))
    0.32332 < p ∧ p < 0.32333 ∧
      0.04718 < p * wC ∧ p * wC < 0.04720 ∧
      3.44e-4 < p * wr ∧ p * wr < 3.45e-4 ∧
      55.17 < lbC ∧ lbC < 55.19 ∧
      0.4679 < lbr ∧ lbr < 0.4682 ∧
      0.14881 < lbr := by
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
  obtain ⟨hRy_lo, hRy_hi⟩ := neRy20_bounds
  obtain ⟨_, _, hEta_lo, hEta_hi, _⟩ := neMassRatio_bounds
  set B : ℝ := 100 * neRy20
  have hB_lo : (1360.5319 : ℝ) < B := by dsimp [B]; nlinarith only [hRy_lo]
  have hB_hi : B < (1360.5320 : ℝ) := by dsimp [B]; nlinarith only [hRy_hi]
  set wC : ℝ := 20 * neEta20 * alpha
  have hwC_lo : (0.145942 : ℝ) < wC := by dsimp [wC, alpha]; nlinarith only [hEta_lo]
  have hwC_hi : wC < (0.145944 : ℝ) := by dsimp [wC, alpha]; nlinarith only [hEta_hi]
  set wr : ℝ := 20 * neEta20 * alpha ^ 2
  have hwr_lo : (0.00106499 : ℝ) < wr := by dsimp [wr, alpha]; nlinarith only [hEta_lo]
  have hwr_hi : wr < (0.00106501 : ℝ) := by dsimp [wr, alpha]; nlinarith only [hEta_hi]
  -- Evaluate lbC
  have hpwC_lo : (0.04718 : ℝ) < p * wC := by nlinarith only [hp_lo, hwC_lo]
  have hpwC_hi : p * wC < (0.04720 : ℝ) := by nlinarith only [hp_hi, hwC_hi]
  have hdenC_lo : (0.70280 : ℝ) < 3 / 4 - p * wC := by linarith only [hpwC_hi]
  have hdenC_hi : 3 / 4 - p * wC < (0.70282 : ℝ) := by linarith only [hpwC_lo]
  have hdenC_pos : (0 : ℝ) < 3 / 4 - p * wC := lt_trans (by norm_num) hdenC_lo
  have hnumC_lo : (0.0046598 : ℝ) < p * (1 - p) * wC ^ 2 := by
    have hw2_lo : (0.021299 : ℝ) < wC ^ 2 := by nlinarith only [hwC_lo]
    nlinarith only [hp1p_lo, hw2_lo]
  have hnumC_hi : p * (1 - p) * wC ^ 2 < (0.0046602 : ℝ) := by
    have hw2_hi : wC ^ 2 < (0.021300 : ℝ) := by nlinarith only [hwC_lo, hwC_hi]
    nlinarith only [hp1p_hi, hw2_hi]
  have hqC_lo : (0.006630 : ℝ) < p * (1 - p) * wC ^ 2 / (3 / 4 - p * wC) := by
    rw [lt_div_iff₀ hdenC_pos]; nlinarith only [hnumC_lo, hdenC_hi]
  have hqC_hi : p * (1 - p) * wC ^ 2 / (3 / 4 - p * wC) < (0.006632 : ℝ) := by
    rw [div_lt_iff₀ hdenC_pos]; nlinarith only [hnumC_hi, hdenC_lo]
  have hbrC_lo : (0.040553 : ℝ) < p * wC - p * (1 - p) * wC ^ 2 / (3 / 4 - p * wC) := by
    nlinarith only [hp_lo, hwC_lo, hqC_hi]
  have hbrC_hi : p * wC - p * (1 - p) * wC ^ 2 / (3 / 4 - p * wC) < (0.040560 : ℝ) := by
    nlinarith only [hp_hi, hwC_hi, hqC_lo]
  -- Evaluate lbr
  have hpwr_lo : (3.44e-4 : ℝ) < p * wr := by nlinarith only [hp_lo, hwr_lo]
  have hpwr_hi : p * wr < (3.45e-4 : ℝ) := by nlinarith only [hp_hi, hwr_hi]
  have hdenr_lo : (0.74965 : ℝ) < 3 / 4 - p * wr := by linarith only [hpwr_hi]
  have hdenr_hi : 3 / 4 - p * wr < (0.74966 : ℝ) := by linarith only [hpwr_lo]
  have hdenr_pos : (0 : ℝ) < 3 / 4 - p * wr := lt_trans (by norm_num) hdenr_lo
  have hnumr_lo : (2.48e-7 : ℝ) < p * (1 - p) * wr ^ 2 := by
    have hw2_lo : (1.134e-6 : ℝ) < wr ^ 2 := by nlinarith only [hwr_lo]
    nlinarith only [hp1p_lo, hw2_lo]
  have hnumr_hi : p * (1 - p) * wr ^ 2 < (2.49e-7 : ℝ) := by
    have hw2_hi : wr ^ 2 < (1.135e-6 : ℝ) := by nlinarith only [hwr_lo, hwr_hi]
    nlinarith only [hp1p_hi, hw2_hi]
  have hqr_lo : (3.30e-7 : ℝ) < p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr) := by
    rw [lt_div_iff₀ hdenr_pos]; nlinarith only [hnumr_lo, hdenr_hi]
  have hqr_hi : p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr) < (3.33e-7 : ℝ) := by
    rw [div_lt_iff₀ hdenr_pos]; nlinarith only [hnumr_hi, hdenr_lo]
  have hbrr_lo : (0.00034399 : ℝ) < p * wr - p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr) := by
    nlinarith only [hp_lo, hwr_lo, hqr_hi]
  have hbrr_hi : p * wr - p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr) < (0.00034403 : ℝ) := by
    nlinarith only [hp_hi, hwr_hi, hqr_lo]
  have hlbr_lo : (0.4679 : ℝ) < B * (p * wr - p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr)) := by
    nlinarith only [hB_lo, hbrr_lo]
  refine ⟨by linarith, by linarith, hpwC_lo, hpwC_hi, hpwr_lo, hpwr_hi,
    by nlinarith only [hB_lo, hbrC_lo], by nlinarith only [hB_hi, hbrC_hi],
    hlbr_lo, by nlinarith only [hB_hi, hbrr_hi], by linarith⟩

/-! ### 2. Classical ten-charge polyhedra (`D_{4d}`, `D_{5d}`, `D_{8h}`), three-way signed-kernel
reversal, and `Z = 10` relativistic / Herbst–Salpeter exclusion -/

/-- Height and cylindrical radius of the `D_{4d}` gyroelongated square bipyramid witness. -/
noncomputable def neD4dH : ℝ := 4226874 / 10000000
noncomputable def neD4dB : ℝ := Real.sqrt (1 - neD4dH ^ 2)

/-- Height and cylindrical radius of the `D_{5d}` pentagonal antiprism witness. -/
noncomputable def neD5dH : ℝ := 5439306 / 10000000
noncomputable def neD5dB : ℝ := Real.sqrt (1 - neD5dH ^ 2)

/-- Exact radical identities for `cos(π/5)`, `cos(3π/5)`, `sin(π/5)`, `sin(2π/5)`, `sin(π/8)`,
and `sin(3π/8)` used in the `D_{5d}` and `D_{8h}` chord lists. -/
private lemma neon_poly_trig_bounds :
    (0.587785 : ℝ) < Real.sin (π / 5) ∧ Real.sin (π / 5) < 0.587786 ∧
    (0.951056 : ℝ) < Real.sin (2 * π / 5) ∧ Real.sin (2 * π / 5) < 0.951057 ∧
    (0.8090169 : ℝ) < Real.cos (π / 5) ∧ Real.cos (π / 5) < 0.8090171 ∧
    (-0.3090171 : ℝ) < Real.cos (3 * π / 5) ∧ Real.cos (3 * π / 5) < -0.3090169 ∧
    (0.382683 : ℝ) < Real.sin (π / 8) ∧ Real.sin (π / 8) < 0.382684 ∧
    (0.923879 : ℝ) < Real.sin (3 * π / 8) ∧ Real.sin (3 * π / 8) < 0.923880 := by
  have h5_lo : (2.2360679 : ℝ) < Real.sqrt 5 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h5_hi : Real.sqrt 5 < (2.2360680 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have h2_lo : (1.4142135 : ℝ) < Real.sqrt 2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h2_hi : Real.sqrt 2 < (1.4142136 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have hcp5 : Real.cos (π / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  have hcp5_lo : (0.8090169 : ℝ) < Real.cos (π / 5) := by rw [hcp5]; linarith
  have hcp5_hi : Real.cos (π / 5) < (0.8090171 : ℝ) := by rw [hcp5]; linarith
  -- cos(3π/5) = 4 cos³(π/5) - 3 cos(π/5) = (1 - √5)/4
  have hc3p5 : Real.cos (3 * π / 5) = (1 - Real.sqrt 5) / 4 := by
    have h3 : 3 * π / 5 = 3 * (π / 5) := by ring
    rw [h3, Real.cos_three_mul, hcp5]
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith [hs5]
  have hc3p5_lo : (-0.3090171 : ℝ) < Real.cos (3 * π / 5) := by rw [hc3p5]; linarith
  have hc3p5_hi : Real.cos (3 * π / 5) < (-0.3090169 : ℝ) := by rw [hc3p5]; linarith
  -- sin(π/5) > 0 and sin²(π/5) = 1 - cos²(π/5)
  have hsp5_nn : 0 ≤ Real.sin (π / 5) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hsp5_sq : Real.sin (π / 5) ^ 2 = 1 - Real.cos (π / 5) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (π / 5)]
  have hsp5_lo : (0.5877851 : ℝ) < Real.sin (π / 5) := by nlinarith only [hsp5_nn, hsp5_sq, hcp5_lo, hcp5_hi]
  have hsp5_hi : Real.sin (π / 5) < (0.5877854 : ℝ) := by nlinarith only [hsp5_nn, hsp5_sq, hcp5_lo, hcp5_hi]
  -- sin(2π/5) = 2 sin(π/5) cos(π/5)
  have hs2p5_eq : Real.sin (2 * π / 5) = 2 * Real.sin (π / 5) * Real.cos (π / 5) := by
    have h2 : 2 * π / 5 = 2 * (π / 5) := by ring
    rw [h2, Real.sin_two_mul]
  have hs2p5_lo : (0.951056 : ℝ) < Real.sin (2 * π / 5) := by
    rw [hs2p5_eq]; nlinarith only [hsp5_lo, hcp5_lo]
  have hs2p5_hi : Real.sin (2 * π / 5) < (0.951057 : ℝ) := by
    rw [hs2p5_eq]; nlinarith only [hsp5_lo, hsp5_hi, hcp5_lo, hcp5_hi]
  -- sin(π/8): cos(π/4) = 1 - 2 sin²(π/8) = √2/2
  have hsp8_nn : 0 ≤ Real.sin (π / 8) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hsp8_sq : 1 - 2 * Real.sin (π / 8) ^ 2 = Real.sqrt 2 / 2 := by
    have h := Real.cos_two_mul' (π / 8)
    have h2 : 2 * (π / 8) = π / 4 := by ring
    rw [h2, Real.cos_pi_div_four] at h
    linarith [Real.sin_sq_add_cos_sq (π / 8)]
  have hsp8_lo : (0.382683 : ℝ) < Real.sin (π / 8) := by nlinarith only [hsp8_nn, hsp8_sq, h2_hi]
  have hsp8_hi : Real.sin (π / 8) < (0.382684 : ℝ) := by nlinarith only [hsp8_nn, hsp8_sq, h2_lo]
  -- sin(3π/8) = cos(π/8) > 0, cos²(π/8) = 1 - sin²(π/8)
  have hs3p8_eq : Real.sin (3 * π / 8) = Real.cos (π / 8) := by
    have h : 3 * π / 8 = π / 2 - π / 8 := by ring
    rw [h, Real.sin_pi_div_two_sub]
  have hcp8_nn : 0 ≤ Real.cos (π / 8) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcp8_sq : Real.cos (π / 8) ^ 2 = 1 - Real.sin (π / 8) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (π / 8)]
  have hs3p8_lo : (0.923879 : ℝ) < Real.sin (3 * π / 8) := by
    rw [hs3p8_eq]; nlinarith only [hcp8_nn, hcp8_sq, hsp8_lo, hsp8_hi]
  have hs3p8_hi : Real.sin (3 * π / 8) < (0.923880 : ℝ) := by
    rw [hs3p8_eq]; nlinarith only [hcp8_nn, hcp8_sq, hsp8_lo, hsp8_hi]
  exact ⟨by linarith only [hsp5_lo], by linarith only [hsp5_hi], hs2p5_lo, hs2p5_hi, hcp5_lo, hcp5_hi, hc3p5_lo, hc3p5_hi,
    hsp8_lo, hsp8_hi, hs3p8_lo, hs3p8_hi⟩

/-- Tight numerical brackets for all non-diametric chords of `D_{4d}`, `D_{5d}`, and `D_{8h}`. -/
private lemma neon_poly_chord_bounds :
    (0.906275 : ℝ) < neD4dB ∧ neD4dB < 0.906276 ∧
    (0.839130 : ℝ) < neD5dB ∧ neD5dB < 0.839131 ∧
    (1.074534 : ℝ) < Real.sqrt (2 * (1 - neD4dH)) ∧ Real.sqrt (2 * (1 - neD4dH)) < 1.074536 ∧
    (1.686823 : ℝ) < Real.sqrt (2 * (1 + neD4dH)) ∧ Real.sqrt (2 * (1 + neD4dH)) < 1.686825 ∧
    (1.281666 : ℝ) < Real.sqrt 2 * neD4dB ∧ Real.sqrt 2 * neD4dB < 1.281669 ∧
    (1.093518 : ℝ) < Real.sqrt (2 + 2 * neD4dH ^ 2 - Real.sqrt 2 * neD4dB ^ 2) ∧
      Real.sqrt (2 + 2 * neD4dH ^ 2 - Real.sqrt 2 * neD4dB ^ 2) < 1.093521 ∧
    (1.875865 : ℝ) < Real.sqrt (2 + 2 * neD4dH ^ 2 + Real.sqrt 2 * neD4dB ^ 2) ∧
      Real.sqrt (2 + 2 * neD4dH ^ 2 + Real.sqrt 2 * neD4dB ^ 2) < 1.875867 ∧
    (0.986455 : ℝ) < 2 * neD5dB * Real.sin (π / 5) ∧ 2 * neD5dB * Real.sin (π / 5) < 0.986459 ∧
    (1.596119 : ℝ) < 2 * neD5dB * Real.sin (2 * π / 5) ∧ 2 * neD5dB * Real.sin (2 * π / 5) < 1.596123 ∧
    (1.205153 : ℝ) < Real.sqrt (2 + 2 * neD5dH ^ 2 - 2 * neD5dB ^ 2 * Real.cos (π / 5)) ∧
      Real.sqrt (2 + 2 * neD5dH ^ 2 - 2 * neD5dB ^ 2 * Real.cos (π / 5)) < 1.205157 ∧
    (1.739798 : ℝ) < Real.sqrt (2 + 2 * neD5dH ^ 2 - 2 * neD5dB ^ 2 * Real.cos (3 * π / 5)) ∧
      Real.sqrt (2 + 2 * neD5dH ^ 2 - 2 * neD5dB ^ 2 * Real.cos (3 * π / 5)) < 1.739802 ∧
    (1.414213 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.414214 ∧
    (0.765366 : ℝ) < 2 * Real.sin (π / 8) ∧ 2 * Real.sin (π / 8) < 0.765368 ∧
    (1.847758 : ℝ) < 2 * Real.sin (3 * π / 8) ∧ 2 * Real.sin (3 * π / 8) < 1.847760 := by
  obtain ⟨hsp5_lo, hsp5_hi, hs2p5_lo, hs2p5_hi, hcp5_lo, hcp5_hi, hc3p5_lo, hc3p5_hi,
    hsp8_lo, hsp8_hi, hs3p8_lo, hs3p8_hi⟩ := neon_poly_trig_bounds
  have h2_lo : (1.4142135 : ℝ) < Real.sqrt 2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h2_hi : Real.sqrt 2 < (1.4142136 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have hb4_lo : (0.906275 : ℝ) < neD4dB := by unfold neD4dB neD4dH; rw [lt_sqrt (by norm_num)]; norm_num
  have hb4_hi : neD4dB < (0.906276 : ℝ) := by unfold neD4dB neD4dH; rw [sqrt_lt' (by norm_num)]; norm_num
  have hb5_lo : (0.839130 : ℝ) < neD5dB := by unfold neD5dB neD5dH; rw [lt_sqrt (by norm_num)]; norm_num
  have hb5_hi : neD5dB < (0.839131 : ℝ) := by unfold neD5dB neD5dH; rw [sqrt_lt' (by norm_num)]; norm_num
  have hb4_sq : neD4dB ^ 2 = 1 - neD4dH ^ 2 := Real.sq_sqrt (by unfold neD4dH; norm_num)
  have hb5_sq : neD5dB ^ 2 = 1 - neD5dH ^ 2 := Real.sq_sqrt (by unfold neD5dH; norm_num)
  refine ⟨hb4_lo, hb4_hi, hb5_lo, hb5_hi,
    by unfold neD4dH; rw [lt_sqrt (by norm_num)]; norm_num,
    by unfold neD4dH; rw [sqrt_lt' (by norm_num)]; norm_num,
    by unfold neD4dH; rw [lt_sqrt (by norm_num)]; norm_num,
    by unfold neD4dH; rw [sqrt_lt' (by norm_num)]; norm_num,
    by nlinarith only [h2_lo, hb4_lo],
    by nlinarith only [h2_hi, hb4_lo, hb4_hi],
    by rw [lt_sqrt (by norm_num), hb4_sq]; unfold neD4dH; nlinarith only [h2_hi],
    by rw [sqrt_lt' (by norm_num), hb4_sq]; unfold neD4dH; nlinarith only [h2_lo],
    by rw [lt_sqrt (by norm_num), hb4_sq]; unfold neD4dH; nlinarith only [h2_lo],
    by rw [sqrt_lt' (by norm_num), hb4_sq]; unfold neD4dH; nlinarith only [h2_hi],
    by nlinarith only [hb5_lo, hsp5_lo],
    by nlinarith only [hb5_lo, hb5_hi, hsp5_lo, hsp5_hi],
    by nlinarith only [hb5_lo, hs2p5_lo],
    by nlinarith only [hb5_lo, hb5_hi, hs2p5_lo, hs2p5_hi],
    by rw [lt_sqrt (by norm_num), hb5_sq]; unfold neD5dH; nlinarith only [hcp5_hi],
    by rw [sqrt_lt' (by norm_num), hb5_sq]; unfold neD5dH; nlinarith only [hcp5_lo],
    by rw [lt_sqrt (by norm_num), hb5_sq]; unfold neD5dH; nlinarith only [hc3p5_hi],
    by rw [sqrt_lt' (by norm_num), hb5_sq]; unfold neD5dH; nlinarith only [hc3p5_lo],
    by linarith only [h2_lo], by linarith only [h2_hi],
    by linarith only [hsp8_lo], by linarith only [hsp8_hi],
    by linarith only [hs3p8_lo], by linarith only [hs3p8_hi]⟩

/-- Pair counts (`45 = C(10, 2)`) and strict far-field Coulomb ordering of all three canonical
ten-charge spherical polyhedra:
`C_far(D_{4d}) ∈ (3.2716, 3.2718) < C_far(D_{5d}) ∈ (3.2947, 3.2949) < C_far(D_{8h}) ∈ (3.4252, 3.4254) < 10`. -/
theorem neon_ten_charge_far_coefficients :
    let c4d : ℝ := (1 / 2 + 8 / Real.sqrt (2 * (1 - neD4dH)) + 8 / Real.sqrt (2 * (1 + neD4dH)) +
      8 / (Real.sqrt 2 * neD4dB) + 4 / (2 * neD4dB) +
      8 / Real.sqrt (2 + 2 * neD4dH ^ 2 - Real.sqrt 2 * neD4dB ^ 2) +
      8 / Real.sqrt (2 + 2 * neD4dH ^ 2 + Real.sqrt 2 * neD4dB ^ 2)) / 10
    let c5d : ℝ := (5 / 2 + 10 / (2 * neD5dB * Real.sin (π / 5)) +
      10 / (2 * neD5dB * Real.sin (2 * π / 5)) +
      10 / Real.sqrt (2 + 2 * neD5dH ^ 2 - 2 * neD5dB ^ 2 * Real.cos (π / 5)) +
      10 / Real.sqrt (2 + 2 * neD5dH ^ 2 - 2 * neD5dB ^ 2 * Real.cos (3 * π / 5))) / 10
    let c8h : ℝ := (5 / 2 + 24 / Real.sqrt 2 +
      8 / (2 * Real.sin (π / 8)) + 8 / (2 * Real.sin (3 * π / 8))) / 10
    (1 + 8 + 8 + 8 + 4 + 8 + 8 = 45) ∧
      (5 + 10 + 10 + 10 + 10 = 45) ∧
      (5 + 24 + 8 + 8 = 45) ∧
      Nat.choose 10 2 = 45 ∧
      (3.2716 : ℝ) < c4d ∧ c4d < 3.2718 ∧
      (3.2947 : ℝ) < c5d ∧ c5d < 3.2949 ∧
      (3.4252 : ℝ) < c8h ∧ c8h < 3.4254 ∧
      c4d < c5d ∧ c5d < c8h ∧ c8h < 10 := by
  dsimp only
  obtain ⟨hb4_lo, hb4_hi, hb5_lo, hb5_hi, hd41_lo, hd41_hi, hd42_lo, hd42_hi,
    hd43_lo, hd43_hi, hd45_lo, hd45_hi, hd46_lo, hd46_hi,
    hd51_lo, hd51_hi, hd52_lo, hd52_hi, hd53_lo, hd53_hi, hd54_lo, hd54_hi,
    h2_lo, h2_hi, hd82_lo, hd82_hi, hd83_lo, hd83_hi⟩ := neon_poly_chord_bounds
  -- Quotients for D4d
  have q41_lo : (7.4450 : ℝ) < 8 / Real.sqrt (2 * (1 - neD4dH)) := by
    rw [lt_div_iff₀ (by linarith only [hd41_lo])]; nlinarith only [hd41_hi]
  have q41_hi : 8 / Real.sqrt (2 * (1 - neD4dH)) < (7.4452 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hd41_lo])]; nlinarith only [hd41_lo]
  have q42_lo : (4.7426 : ℝ) < 8 / Real.sqrt (2 * (1 + neD4dH)) := by
    rw [lt_div_iff₀ (by linarith only [hd42_lo])]; nlinarith only [hd42_hi]
  have q42_hi : 8 / Real.sqrt (2 * (1 + neD4dH)) < (4.7427 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hd42_lo])]; nlinarith only [hd42_lo]
  have q43_lo : (6.2418 : ℝ) < 8 / (Real.sqrt 2 * neD4dB) := by
    rw [lt_div_iff₀ (by linarith only [hd43_lo])]; nlinarith only [hd43_hi]
  have q43_hi : 8 / (Real.sqrt 2 * neD4dB) < (6.2420 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hd43_lo])]; nlinarith only [hd43_lo]
  have q44_lo : (2.2068 : ℝ) < 4 / (2 * neD4dB) := by
    rw [lt_div_iff₀ (by linarith only [hb4_lo])]; nlinarith only [hb4_hi]
  have q44_hi : 4 / (2 * neD4dB) < (2.2069 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hb4_lo])]; nlinarith only [hb4_lo]
  have q45_lo : (7.3157 : ℝ) < 8 / Real.sqrt (2 + 2 * neD4dH ^ 2 - Real.sqrt 2 * neD4dB ^ 2) := by
    rw [lt_div_iff₀ (by linarith only [hd45_lo])]; nlinarith only [hd45_hi]
  have q45_hi : 8 / Real.sqrt (2 + 2 * neD4dH ^ 2 - Real.sqrt 2 * neD4dB ^ 2) < (7.3160 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hd45_lo])]; nlinarith only [hd45_lo]
  have q46_lo : (4.2646 : ℝ) < 8 / Real.sqrt (2 + 2 * neD4dH ^ 2 + Real.sqrt 2 * neD4dB ^ 2) := by
    rw [lt_div_iff₀ (by linarith only [hd46_lo])]; nlinarith only [hd46_hi]
  have q46_hi : 8 / Real.sqrt (2 + 2 * neD4dH ^ 2 + Real.sqrt 2 * neD4dB ^ 2) < (4.2648 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hd46_lo])]; nlinarith only [hd46_lo]
  -- Quotients for D5d
  have q51_lo : (10.1372 : ℝ) < 10 / (2 * neD5dB * Real.sin (π / 5)) := by
    rw [lt_div_iff₀ (by linarith only [hd51_lo])]; nlinarith only [hd51_hi]
  have q51_hi : 10 / (2 * neD5dB * Real.sin (π / 5)) < (10.1374 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hd51_lo])]; nlinarith only [hd51_lo]
  have q52_lo : (6.2651 : ℝ) < 10 / (2 * neD5dB * Real.sin (2 * π / 5)) := by
    rw [lt_div_iff₀ (by linarith only [hd52_lo])]; nlinarith only [hd52_hi]
  have q52_hi : 10 / (2 * neD5dB * Real.sin (2 * π / 5)) < (6.2653 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hd52_lo])]; nlinarith only [hd52_lo]
  have q53_lo : (8.2976 : ℝ) < 10 / Real.sqrt (2 + 2 * neD5dH ^ 2 - 2 * neD5dB ^ 2 * Real.cos (π / 5)) := by
    rw [lt_div_iff₀ (by linarith only [hd53_lo])]; nlinarith only [hd53_hi]
  have q53_hi : 10 / Real.sqrt (2 + 2 * neD5dH ^ 2 - 2 * neD5dB ^ 2 * Real.cos (π / 5)) < (8.2978 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hd53_lo])]; nlinarith only [hd53_lo]
  have q54_lo : (5.7477 : ℝ) < 10 / Real.sqrt (2 + 2 * neD5dH ^ 2 - 2 * neD5dB ^ 2 * Real.cos (3 * π / 5)) := by
    rw [lt_div_iff₀ (by linarith only [hd54_lo])]; nlinarith only [hd54_hi]
  have q54_hi : 10 / Real.sqrt (2 + 2 * neD5dH ^ 2 - 2 * neD5dB ^ 2 * Real.cos (3 * π / 5)) < (5.7479 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hd54_lo])]; nlinarith only [hd54_lo]
  -- Quotients for D8h
  have q81_lo : (16.9705 : ℝ) < 24 / Real.sqrt 2 := by
    rw [lt_div_iff₀ (by linarith only [h2_lo])]; nlinarith only [h2_hi]
  have q81_hi : 24 / Real.sqrt 2 < (16.9707 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [h2_lo])]; nlinarith only [h2_lo]
  have q82_lo : (10.4524 : ℝ) < 8 / (2 * Real.sin (π / 8)) := by
    rw [lt_div_iff₀ (by linarith only [hd82_lo])]; nlinarith only [hd82_hi]
  have q82_hi : 8 / (2 * Real.sin (π / 8)) < (10.4526 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hd82_lo])]; nlinarith only [hd82_lo]
  have q83_lo : (4.3295 : ℝ) < 8 / (2 * Real.sin (3 * π / 8)) := by
    rw [lt_div_iff₀ (by linarith only [hd83_lo])]; nlinarith only [hd83_hi]
  have q83_hi : 8 / (2 * Real.sin (3 * π / 8)) < (4.3297 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hd83_lo])]; nlinarith only [hd83_lo]
  have hc4_lo : (3.2716 : ℝ) < (1 / 2 + 8 / Real.sqrt (2 * (1 - neD4dH)) +
      8 / Real.sqrt (2 * (1 + neD4dH)) + 8 / (Real.sqrt 2 * neD4dB) + 4 / (2 * neD4dB) +
      8 / Real.sqrt (2 + 2 * neD4dH ^ 2 - Real.sqrt 2 * neD4dB ^ 2) +
      8 / Real.sqrt (2 + 2 * neD4dH ^ 2 + Real.sqrt 2 * neD4dB ^ 2)) / 10 := by
    linarith only [q41_lo, q42_lo, q43_lo, q44_lo, q45_lo, q46_lo]
  have hc4_hi : (1 / 2 + 8 / Real.sqrt (2 * (1 - neD4dH)) +
      8 / Real.sqrt (2 * (1 + neD4dH)) + 8 / (Real.sqrt 2 * neD4dB) + 4 / (2 * neD4dB) +
      8 / Real.sqrt (2 + 2 * neD4dH ^ 2 - Real.sqrt 2 * neD4dB ^ 2) +
      8 / Real.sqrt (2 + 2 * neD4dH ^ 2 + Real.sqrt 2 * neD4dB ^ 2)) / 10 < (3.2718 : ℝ) := by
    linarith only [q41_hi, q42_hi, q43_hi, q44_hi, q45_hi, q46_hi]
  have hc5_lo : (3.2947 : ℝ) < (5 / 2 + 10 / (2 * neD5dB * Real.sin (π / 5)) +
      10 / (2 * neD5dB * Real.sin (2 * π / 5)) +
      10 / Real.sqrt (2 + 2 * neD5dH ^ 2 - 2 * neD5dB ^ 2 * Real.cos (π / 5)) +
      10 / Real.sqrt (2 + 2 * neD5dH ^ 2 - 2 * neD5dB ^ 2 * Real.cos (3 * π / 5))) / 10 := by
    linarith only [q51_lo, q52_lo, q53_lo, q54_lo]
  have hc5_hi : (5 / 2 + 10 / (2 * neD5dB * Real.sin (π / 5)) +
      10 / (2 * neD5dB * Real.sin (2 * π / 5)) +
      10 / Real.sqrt (2 + 2 * neD5dH ^ 2 - 2 * neD5dB ^ 2 * Real.cos (π / 5)) +
      10 / Real.sqrt (2 + 2 * neD5dH ^ 2 - 2 * neD5dB ^ 2 * Real.cos (3 * π / 5))) / 10 < (3.2949 : ℝ) := by
    linarith only [q51_hi, q52_hi, q53_hi, q54_hi]
  have hc8_lo : (3.4252 : ℝ) < (5 / 2 + 24 / Real.sqrt 2 +
      8 / (2 * Real.sin (π / 8)) + 8 / (2 * Real.sin (3 * π / 8))) / 10 := by
    linarith only [q81_lo, q82_lo, q83_lo]
  have hc8_hi : (5 / 2 + 24 / Real.sqrt 2 +
      8 / (2 * Real.sin (π / 8)) + 8 / (2 * Real.sin (3 * π / 8))) / 10 < (3.4254 : ℝ) := by
    linarith only [q81_hi, q82_hi, q83_hi]
  refine ⟨by norm_num, by norm_num, by norm_num, by decide,
    hc4_lo, hc4_hi, hc5_lo, hc5_hi, hc8_lo, hc8_hi,
    by linarith only [hc4_hi, hc5_lo],
    by linarith only [hc5_hi, hc8_lo],
    by linarith only [hc8_hi]⟩

/-- Dimensionless ten-charge signed potential for the gyroelongated square bipyramid (`D_{4d}`). -/
noncomputable def nePolyV4d (x : ℝ) : ℝ :=
  -100 * fSignedV x +
    1 * fSignedV (2 * x) +
    8 * fSignedV (Real.sqrt (2 * (1 - neD4dH)) * x) +
    8 * fSignedV (Real.sqrt (2 * (1 + neD4dH)) * x) +
    8 * fSignedV (Real.sqrt 2 * neD4dB * x) +
    4 * fSignedV (2 * neD4dB * x) +
    8 * fSignedV (Real.sqrt (2 + 2 * neD4dH ^ 2 - Real.sqrt 2 * neD4dB ^ 2) * x) +
    8 * fSignedV (Real.sqrt (2 + 2 * neD4dH ^ 2 + Real.sqrt 2 * neD4dB ^ 2) * x)

/-- Dimensionless ten-charge signed potential for the pentagonal antiprism (`D_{5d}`). -/
noncomputable def nePolyV5d (x : ℝ) : ℝ :=
  -100 * fSignedV x +
    5 * fSignedV (2 * x) +
    10 * fSignedV (2 * neD5dB * Real.sin (π / 5) * x) +
    10 * fSignedV (2 * neD5dB * Real.sin (2 * π / 5) * x) +
    10 * fSignedV (Real.sqrt (2 + 2 * neD5dH ^ 2 - 2 * neD5dB ^ 2 * Real.cos (π / 5)) * x) +
    10 * fSignedV (Real.sqrt (2 + 2 * neD5dH ^ 2 - 2 * neD5dB ^ 2 * Real.cos (3 * π / 5)) * x)

/-- Dimensionless ten-charge signed potential for the octagonal bipyramid (`D_{8h}`). -/
noncomputable def nePolyV8h (x : ℝ) : ℝ :=
  -100 * fSignedV x +
    5 * fSignedV (2 * x) +
    24 * fSignedV (Real.sqrt 2 * x) +
    8 * fSignedV (2 * Real.sin (π / 8) * x) +
    8 * fSignedV (2 * Real.sin (3 * π / 8) * x)

/-- Degree-8 Taylor bounds for `cos t` on `t ≥ 0` (local copy for signed-kernel intervals). -/
private lemma ne_cos_taylor_deg8 {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t ∧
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
  have hl := h6 t ht
  have hu := h8 t ht
  simp only [Pi.sub_apply, Pi.add_apply] at hl hu
  exact ⟨by linarith, by linarith⟩

/-- Degree-7 Taylor bounds for `sinh t` on `0 ≤ t ≤ 1.3`. -/
private lemma ne_sinh_taylor_deg7 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1.3) :
    t + t ^ 3 / 6 + t ^ 5 / 120 + t ^ 7 / 5040 ≤ Real.sinh t ∧
    Real.sinh t ≤ t + t ^ 3 / 6 + t ^ 5 / 120 + t ^ 7 / 5040 + (5 / 2 : ℝ) * t ^ 9 / 362880 := by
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
  have l0 : ∀ x, 0 ≤ x → x ≤ 1.3 → 0 ≤ Real.cosh x - 1 := fun x _ _ => by linarith [Real.one_le_cosh x]
  have l1 := step _ (fun u => Real.cosh u - 1) 1.3 (fun u => by
    have := (Real.hasDerivAt_sinh u).sub (hasDerivAt_id' u); convert this using 1) (by simp) l0
  have l2 := step _ (fun u => Real.sinh u - u) 1.3 (fun u => by
    have := (Real.hasDerivAt_cosh u).sub ((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_pow 2 u).div_const 2))
    convert this using 1; ring) (by simp) l1
  have l3 := step _ (fun u => Real.cosh u - (1 + u ^ 2 / 2)) 1.3 (fun u => by
    have := (Real.hasDerivAt_sinh u).sub ((hasDerivAt_id' u).add ((hasDerivAt_pow 3 u).div_const 6))
    convert this using 1; ring) (by simp) l2
  have l4 := step _ (fun u => Real.sinh u - (u + u ^ 3 / 6)) 1.3 (fun u => by
    have := (Real.hasDerivAt_cosh u).sub
      (((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_pow 2 u).div_const 2)).add ((hasDerivAt_pow 4 u).div_const 24))
    convert this using 1; ring) (by simp) l3
  have l5 := step _ (fun u => Real.cosh u - (1 + u ^ 2 / 2 + u ^ 4 / 24)) 1.3 (fun u => by
    have := (Real.hasDerivAt_sinh u).sub
      (((hasDerivAt_id' u).add ((hasDerivAt_pow 3 u).div_const 6)).add ((hasDerivAt_pow 5 u).div_const 120))
    convert this using 1; ring) (by simp) l4
  have l6 := step _ (fun u => Real.sinh u - (u + u ^ 3 / 6 + u ^ 5 / 120)) 1.3 (fun u => by
    have := (Real.hasDerivAt_cosh u).sub
      ((((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_pow 2 u).div_const 2)).add
        ((hasDerivAt_pow 4 u).div_const 24)).add ((hasDerivAt_pow 6 u).div_const 720))
    convert this using 1; ring) (by simp) l5
  have l7 := step _ (fun u => Real.cosh u - (1 + u ^ 2 / 2 + u ^ 4 / 24 + u ^ 6 / 720)) 1.3 (fun u => by
    have := (Real.hasDerivAt_sinh u).sub
      ((((hasDerivAt_id' u).add ((hasDerivAt_pow 3 u).div_const 6)).add
        ((hasDerivAt_pow 5 u).div_const 120)).add ((hasDerivAt_pow 7 u).div_const 5040))
    convert this using 1; ring) (by simp) l6
  have hexp13 : Real.exp (1.3 : ℝ) < 4 := by
    have h1 : Real.exp (1 : ℝ) < 2.72 := by
      have hb := Real.exp_bound (x := (1 : ℝ)) (n := 8) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
      have h := (abs_le.mp hb).2; norm_num at h; linarith
    have h2 : Real.exp (0.3 : ℝ) < 1.4 := by
      have hb := Real.exp_bound (x := (0.3 : ℝ)) (n := 6) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
      have h := (abs_le.mp hb).2; norm_num at h; linarith
    have hmul : Real.exp (1.3 : ℝ) = Real.exp 1 * Real.exp 0.3 := by rw [← Real.exp_add]; norm_num
    rw [hmul]; nlinarith [Real.exp_pos (1 : ℝ), Real.exp_pos (0.3 : ℝ)]
  have u0 : ∀ x, 0 ≤ x → x ≤ 1.3 → 0 ≤ (5 / 2 : ℝ) - Real.cosh x := fun x hx0 hx1 => by
    rw [Real.cosh_eq]
    have he1 : Real.exp x ≤ Real.exp 1.3 := Real.exp_le_exp.mpr hx1
    have he2 : Real.exp (-x) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    linarith
  have u1 := step _ (fun u => (5 / 2 : ℝ) - Real.cosh u) 1.3 (fun u => by
    have := ((hasDerivAt_id' u).const_mul (5 / 2 : ℝ)).sub (Real.hasDerivAt_sinh u)
    convert this using 1; ring) (by simp) u0
  have u2 := step _ (fun u => (5 / 2 : ℝ) * u - Real.sinh u) 1.3 (fun u => by
    have := ((hasDerivAt_const u (1 : ℝ)).add (((hasDerivAt_pow 2 u).const_mul (5 / 2 : ℝ)).div_const 2)).sub
      (Real.hasDerivAt_cosh u)
    convert this using 1; ring) (by simp) u1
  have u3 := step _ (fun u => 1 + (5 / 2 : ℝ) * u ^ 2 / 2 - Real.cosh u) 1.3 (fun u => by
    have := ((hasDerivAt_id' u).add (((hasDerivAt_pow 3 u).const_mul (5 / 2 : ℝ)).div_const 6)).sub
      (Real.hasDerivAt_sinh u)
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
      ((hasDerivAt_pow 4 u).div_const 24)).add
      (((hasDerivAt_pow 6 u).const_mul (5 / 2 : ℝ)).div_const 720)).sub (Real.hasDerivAt_cosh u)
    convert this using 1; ring) (by simp) u5
  have u7 := step _ (fun u => 1 + u ^ 2 / 2 + u ^ 4 / 24 + (5 / 2 : ℝ) * u ^ 6 / 720 - Real.cosh u) 1.3
    (fun u => by
      have := ((((hasDerivAt_id' u).add ((hasDerivAt_pow 3 u).div_const 6)).add
        ((hasDerivAt_pow 5 u).div_const 120)).add
        (((hasDerivAt_pow 7 u).const_mul (5 / 2 : ℝ)).div_const 5040)).sub (Real.hasDerivAt_sinh u)
      convert this using 1; ring) (by simp) u6
  have u8 := step _ (fun u => u + u ^ 3 / 6 + u ^ 5 / 120 + (5 / 2 : ℝ) * u ^ 7 / 5040 - Real.sinh u) 1.3
    (fun u => by
      have := (((((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_pow 2 u).div_const 2)).add
        ((hasDerivAt_pow 4 u).div_const 24)).add ((hasDerivAt_pow 6 u).div_const 720)).add
        (((hasDerivAt_pow 8 u).const_mul (5 / 2 : ℝ)).div_const 40320)).sub (Real.hasDerivAt_cosh u)
      convert this using 1; ring) (by simp) u7
  have u9 := step _ (fun u => 1 + u ^ 2 / 2 + u ^ 4 / 24 + u ^ 6 / 720 +
      (5 / 2 : ℝ) * u ^ 8 / 40320 - Real.cosh u) 1.3
    (fun u => by
      have := (((((hasDerivAt_id' u).add ((hasDerivAt_pow 3 u).div_const 6)).add
        ((hasDerivAt_pow 5 u).div_const 120)).add ((hasDerivAt_pow 7 u).div_const 5040)).add
        (((hasDerivAt_pow 9 u).const_mul (5 / 2 : ℝ)).div_const 362880)).sub (Real.hasDerivAt_sinh u)
      convert this using 1; ring) (by simp) u8
  have hl := l7 t ht0 ht1
  have hu := u9 t ht0 ht1
  simp only [Pi.sub_apply, Pi.add_apply] at hl hu
  exact ⟨by linarith, by linarith⟩

/-- One-sided lower bound `v_lo < fSignedV u` valid for all `0.6 < u < u_hi`. -/
private lemma neSignedV_gt {u u_hi blo tlo v_lo : ℝ}
    (hu6 : 0.6 < u) (huhi : u < u_hi)
    (hblo0 : 0 ≤ blo) (hblo_ub : blo ≤ 1.40)
    (htlo_ge : blo ≤ 1.4142135 * tlo) (htlo_ub : tlo ≤ 0.99)
    (hs_lo : (tlo + tlo ^ 3 / 6 + tlo ^ 5 / 120 + tlo ^ 7 / 4500) ^ 2 * u_hi < 1)
    (hv_lo : v_lo < (1 - (1 - blo ^ 2 / 2 + blo ^ 4 / 24 - blo ^ 6 / 720 + blo ^ 8 / 40320) ^ 4) / 4) :
    v_lo < fSignedV u := by
  have hu : 0 < u := by linarith
  have h2_lo : (1.4142135 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2_hi : Real.sqrt 2 < (1.4142136 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq2_pos : 0 < Real.sqrt 2 := lt_trans (by norm_num) h2_lo
  set β : ℝ := Real.sqrt 2 * Real.arsinh (1 / Real.sqrt u)
  have hβ_sinh : Real.sinh (β / Real.sqrt 2) = 1 / Real.sqrt u := by
    dsimp only [β]
    rw [mul_div_cancel_left₀ _ hsq2_pos.ne', Real.sinh_arsinh]
  have htlo0 : 0 ≤ tlo := by linarith
  have ht_le : blo / Real.sqrt 2 ≤ tlo := by
    rw [div_le_iff₀ hsq2_pos]; nlinarith only [htlo_ge, h2_lo, htlo0]
  have h1 : Real.sinh (blo / Real.sqrt 2) ≤ Real.sinh tlo := Real.sinh_strictMono.monotone ht_le
  have h2 := (ne_sinh_taylor_deg7 (t := tlo) htlo0 (by linarith)).2
  have hrem : (5 / 2 : ℝ) * tlo ^ 9 / 362880 ≤ tlo ^ 7 * (1 / 4500 - 1 / 5040) := by
    have ht2 : tlo ^ 2 ≤ 0.99 ^ 2 := by nlinarith only [htlo0, htlo_ub]
    have ht7 : 0 ≤ tlo ^ 7 := pow_nonneg htlo0 7
    have hpow : tlo ^ 9 = tlo ^ 7 * tlo ^ 2 := by ring
    rw [hpow]; nlinarith only [ht2, ht7]
  set p_lo : ℝ := tlo + tlo ^ 3 / 6 + tlo ^ 5 / 120 + tlo ^ 7 / 4500
  have hsh_le : Real.sinh (blo / Real.sqrt 2) ≤ p_lo := by dsimp only [p_lo]; linarith
  have hsh_nn : 0 ≤ Real.sinh (blo / Real.sqrt 2) := Real.sinh_nonneg_iff.mpr (by positivity)
  have hsq_le : Real.sinh (blo / Real.sqrt 2) ^ 2 ≤ p_lo ^ 2 :=
    pow_le_pow_left₀ hsh_nn hsh_le 2
  have hsq_lt : Real.sinh (blo / Real.sqrt 2) ^ 2 < 1 / u := by
    rw [lt_div_iff₀ hu]
    have hstep1 := mul_le_mul_of_nonneg_right hsq_le hu.le
    have hstep2 := mul_le_mul_of_nonneg_left huhi.le (sq_nonneg p_lo)
    exact lt_of_le_of_lt (le_trans hstep1 hstep2) hs_lo
  have hsh_lt : Real.sinh (blo / Real.sqrt 2) < 1 / Real.sqrt u := by
    have h1u : (1 / Real.sqrt u) ^ 2 = 1 / u := by rw [div_pow, one_pow, Real.sq_sqrt hu.le]
    have hrhs : 0 < 1 / Real.sqrt u := by positivity
    nlinarith only [hsq_lt, h1u, hsh_nn, hrhs]
  rw [← hβ_sinh] at hsh_lt
  have hblo_lt : blo < β :=
    (div_lt_div_iff_of_pos_right hsq2_pos).mp (Real.sinh_strictMono.lt_iff_lt.mp hsh_lt)
  -- Since u > 0.6, sinh(β/√2) = 1/√u < 1.291 < sinh(1.1) = 1.3356, so β < 1.1 √2 < π/2
  have hβ_lt_halfpi : β < π / 2 := by
    have hs1 : (1.33 : ℝ) < Real.sinh 1.1 := by
      have h := (ne_sinh_taylor_deg7 (t := (1.1 : ℝ)) (by norm_num) (by norm_num)).1
      norm_num at h; linarith
    have hsq_gt : 1 / u < Real.sinh 1.1 ^ 2 := by
      rw [div_lt_iff₀ hu]; nlinarith only [hs1, hu6]
    have hsh_gt : Real.sinh (β / Real.sqrt 2) < Real.sinh 1.1 := by
      rw [hβ_sinh]
      have h1u : (1 / Real.sqrt u) ^ 2 = 1 / u := by rw [div_pow, one_pow, Real.sq_sqrt hu.le]
      have hl : 0 < 1 / Real.sqrt u := by positivity
      nlinarith only [hsq_gt, h1u, hs1, hl]
    have hdiv : β / Real.sqrt 2 < 1.1 := Real.sinh_strictMono.lt_iff_lt.mp hsh_gt
    have hβ_lt2 : β < 1.1 * Real.sqrt 2 := by rwa [div_lt_iff₀ hsq2_pos] at hdiv
    have hpi_gt : (3.141592 : ℝ) < π := pi_gt_d6
    nlinarith only [hβ_lt2, h2_hi, hpi_gt]
  have hpi_gt : (3.141592 : ℝ) < π := pi_gt_d6
  have hcos_lt_lo : Real.cos β < Real.cos blo :=
    Real.strictAntiOn_cos ⟨hblo0, by linarith⟩ ⟨by linarith, by linarith⟩ hblo_lt
  have hcos_β_nn : 0 ≤ Real.cos β := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hβ_lt_halfpi.le⟩
  have hc_lo_ub := (ne_cos_taylor_deg8 (t := blo) hblo0).2
  have h4_lo : Real.cos β ^ 4 < (1 - blo ^ 2 / 2 + blo ^ 4 / 24 - blo ^ 6 / 720 + blo ^ 8 / 40320) ^ 4 :=
    pow_lt_pow_left₀ (lt_of_lt_of_le hcos_lt_lo hc_lo_ub) hcos_β_nn (by norm_num)
  unfold fSignedV
  change v_lo < (1 - Real.cos β ^ 4) / 4
  linarith

/-- One-sided upper bound `fSignedV u < v_hi`. -/
private lemma neSignedV_lt {u u_lo bhi thi v_hi : ℝ}
    (hu_pos : 0 < u_lo) (hulo : u_lo < u)
    (hbhi_nn : 0 ≤ bhi) (hbhi_pi : bhi ≤ 1.40)
    (hthi_nn : 0 ≤ thi) (hthi_le : 1.4142136 * thi ≤ bhi)
    (hs_hi : 1 < (thi + thi ^ 3 / 6 + thi ^ 5 / 120 + thi ^ 7 / 5040) ^ 2 * u_lo)
    (hv_hi : (1 - (1 - bhi ^ 2 / 2 + bhi ^ 4 / 24 - bhi ^ 6 / 720) ^ 4) / 4 < v_hi) :
    fSignedV u < v_hi := by
  have hu : 0 < u := lt_trans hu_pos hulo
  have h2_hi : Real.sqrt 2 < (1.4142136 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  set β : ℝ := Real.sqrt 2 * Real.arsinh (1 / Real.sqrt u)
  have hβ_sinh : Real.sinh (β / Real.sqrt 2) = 1 / Real.sqrt u := by
    dsimp only [β]
    rw [mul_div_cancel_left₀ _ hsq2_pos.ne', Real.sinh_arsinh]
  have hβ_pos : 0 < β := mul_pos hsq2_pos (Real.arsinh_pos_iff.mpr (by positivity))
  have ht_le : thi ≤ bhi / Real.sqrt 2 := by
    rw [le_div_iff₀ hsq2_pos]; nlinarith only [hthi_le, h2_hi, hthi_nn]
  have h1 := (ne_sinh_taylor_deg7 (t := thi) hthi_nn (by linarith)).1
  have h2 : Real.sinh thi ≤ Real.sinh (bhi / Real.sqrt 2) := Real.sinh_strictMono.monotone ht_le
  set p_hi : ℝ := thi + thi ^ 3 / 6 + thi ^ 5 / 120 + thi ^ 7 / 5040
  have hsh_ge : p_hi ≤ Real.sinh (bhi / Real.sqrt 2) := le_trans h1 h2
  have hpoly_nn : 0 ≤ p_hi := by dsimp only [p_hi]; positivity
  have hsq_ge : p_hi ^ 2 ≤ Real.sinh (bhi / Real.sqrt 2) ^ 2 :=
    pow_le_pow_left₀ hpoly_nn hsh_ge 2
  have hsq_gt : 1 / u < Real.sinh (bhi / Real.sqrt 2) ^ 2 := by
    rw [div_lt_iff₀ hu]
    have hstep1 := mul_le_mul_of_nonneg_left hulo.le (sq_nonneg p_hi)
    have hstep2 := mul_le_mul_of_nonneg_right hsq_ge hu.le
    exact lt_of_lt_of_le hs_hi (le_trans hstep1 hstep2)
  have hsh_gt : 1 / Real.sqrt u < Real.sinh (bhi / Real.sqrt 2) := by
    have h1u : (1 / Real.sqrt u) ^ 2 = 1 / u := by rw [div_pow, one_pow, Real.sq_sqrt hu.le]
    have hpos_r : 0 ≤ Real.sinh (bhi / Real.sqrt 2) := Real.sinh_nonneg_iff.mpr (by positivity)
    have hpos_l : 0 < 1 / Real.sqrt u := by positivity
    nlinarith only [hsq_gt, h1u, hpos_r, hpos_l]
  rw [← hβ_sinh] at hsh_gt
  have hβ_lt : β < bhi :=
    (div_lt_div_iff_of_pos_right hsq2_pos).mp (Real.sinh_strictMono.lt_iff_lt.mp hsh_gt)
  have hpi_gt : (3.141592 : ℝ) < π := pi_gt_d6
  have hcos_hi_lt : Real.cos bhi < Real.cos β :=
    Real.strictAntiOn_cos ⟨hβ_pos.le, by linarith⟩ ⟨hbhi_nn, by linarith⟩ hβ_lt
  have hc_hi_lb := (ne_cos_taylor_deg8 (t := bhi) hbhi_nn).1
  have hc_hi_pos : 0 ≤ 1 - bhi ^ 2 / 2 + bhi ^ 4 / 24 - bhi ^ 6 / 720 := by
    have hb2 : bhi ^ 2 ≤ 1.40 ^ 2 := by nlinarith only [hbhi_nn, hbhi_pi]
    have h1 : 0 ≤ 1 - bhi ^ 2 / 2 := by nlinarith only [hb2]
    have h2 : 0 ≤ bhi ^ 4 / 24 * (1 - bhi ^ 2 / 30) := by
      have : 0 ≤ 1 - bhi ^ 2 / 30 := by nlinarith only [hb2]
      positivity
    linarith
  have h4_hi : (1 - bhi ^ 2 / 2 + bhi ^ 4 / 24 - bhi ^ 6 / 720) ^ 4 < Real.cos β ^ 4 :=
    pow_lt_pow_left₀ (lt_of_le_of_lt hc_hi_lb hcos_hi_lt) hc_hi_pos (by norm_num)
  unfold fSignedV
  change (1 - Real.cos β ^ 4) / 4 < v_hi
  linarith

private lemma neon_poly_far_4d_5d : nePolyV4d 3 < nePolyV5d 3 := by
  obtain ⟨hb4_lo, _, _, _, hd41_lo, _, hd42_lo, _, hd43_lo, _, hd45_lo, _, hd46_lo, _,
    hd51_lo, hd51_hi, hd52_lo, hd52_hi, hd53_lo, hd53_hi, hd54_lo, hd54_hi, _⟩ := neon_poly_chord_bounds
  have a0 := neSignedV_lt (u := (2 : ℝ) * 3) (u_lo := 5.9999)
    (bhi := 0.5625) (thi := 0.3977) (v_hi := 0.12199)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a1 := neSignedV_lt (u := Real.sqrt (2 * (1 - neD4dH)) * 3) (u_lo := 3.2235)
    (bhi := 0.7518) (thi := 0.5316) (v_hi := 0.17883)
    (by norm_num) (by linarith only [hd41_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a2 := neSignedV_lt (u := Real.sqrt (2 * (1 + neD4dH)) * 3) (u_lo := 5.0604)
    (bhi := 0.6097) (thi := 0.4311) (v_hi := 0.13707)
    (by norm_num) (by linarith only [hd42_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a3 := neSignedV_lt (u := Real.sqrt 2 * neD4dB * 3) (u_lo := 3.8449)
    (bhi := 0.6933) (thi := 0.4902) (v_hi := 0.16251)
    (by norm_num) (by linarith only [hd43_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a4 := neSignedV_lt (u := 2 * neD4dB * 3) (u_lo := 5.4376)
    (bhi := 0.5894) (thi := 0.4167) (v_hi := 0.13063)
    (by norm_num) (by linarith only [hb4_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a5 := neSignedV_lt (u := Real.sqrt (2 + 2 * neD4dH ^ 2 - Real.sqrt 2 * neD4dB ^ 2) * 3) (u_lo := 3.2805)
    (bhi := 0.7459) (thi := 0.5274) (v_hi := 0.17725)
    (by norm_num) (by linarith only [hd45_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a6 := neSignedV_lt (u := Real.sqrt (2 + 2 * neD4dH ^ 2 + Real.sqrt 2 * neD4dB ^ 2) * 3) (u_lo := 5.6275)
    (bhi := 0.5799) (thi := 0.4100) (v_hi := 0.12759)
    (by norm_num) (by linarith only [hd46_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b0_lo := neSignedV_gt (u := (2 : ℝ) * 3) (u_hi := 6.0001)
    (blo := 0.5622) (tlo := 0.3976) (v_lo := 0.12188)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1_lo := neSignedV_gt (u := 2 * neD5dB * Real.sin (π / 5) * 3) (u_hi := 2.9594)
    (blo := 0.7816) (tlo := 0.5527) (v_lo := 0.18654)
    (by linarith only [hd51_lo]) (by linarith only [hd51_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2_lo := neSignedV_gt (u := 2 * neD5dB * Real.sin (2 * π / 5) * 3) (u_hi := 4.7884)
    (blo := 0.6256) (tlo := 0.4424) (v_lo := 0.14205)
    (by linarith only [hd52_lo]) (by linarith only [hd52_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b3_lo := neSignedV_gt (u := Real.sqrt (2 + 2 * neD5dH ^ 2 - 2 * neD5dB ^ 2 * Real.cos (π / 5)) * 3) (u_hi := 3.6155)
    (blo := 0.7130) (tlo := 0.5042) (v_lo := 0.16816)
    (by linarith only [hd53_lo]) (by linarith only [hd53_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b4_lo := neSignedV_gt (u := Real.sqrt (2 + 2 * neD5dH ^ 2 - 2 * neD5dB ^ 2 * Real.cos (3 * π / 5)) * 3) (u_hi := 5.2195)
    (blo := 0.6007) (tlo := 0.4248) (v_lo := 0.13422)
    (by linarith only [hd54_lo]) (by linarith only [hd54_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold nePolyV4d nePolyV5d
  linarith only [a0, a1, a2, a3, a4, a5, a6, b0_lo, b1_lo, b2_lo, b3_lo, b4_lo]

private lemma neon_poly_far_5d_8h : nePolyV5d 3 < nePolyV8h 3 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hd51_lo, _, hd52_lo, _, hd53_lo, _, hd54_lo, _,
    h2_lo, h2_hi, hd82_lo, hd82_hi, hd83_lo, hd83_hi⟩ := neon_poly_chord_bounds
  have b1_hi := neSignedV_lt (u := 2 * neD5dB * Real.sin (π / 5) * 3) (u_lo := 2.9593)
    (bhi := 0.7818) (thi := 0.5528) (v_hi := 0.18660)
    (by norm_num) (by linarith only [hd51_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2_hi := neSignedV_lt (u := 2 * neD5dB * Real.sin (2 * π / 5) * 3) (u_lo := 4.7883)
    (bhi := 0.6258) (thi := 0.4425) (v_hi := 0.14213)
    (by norm_num) (by linarith only [hd52_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b3_hi := neSignedV_lt (u := Real.sqrt (2 + 2 * neD5dH ^ 2 - 2 * neD5dB ^ 2 * Real.cos (π / 5)) * 3) (u_lo := 3.6154)
    (bhi := 0.7132) (thi := 0.5043) (v_hi := 0.16822)
    (by norm_num) (by linarith only [hd53_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b4_hi := neSignedV_lt (u := Real.sqrt (2 + 2 * neD5dH ^ 2 - 2 * neD5dB ^ 2 * Real.cos (3 * π / 5)) * 3) (u_lo := 5.2193)
    (bhi := 0.6009) (thi := 0.4249) (v_hi := 0.13429)
    (by norm_num) (by linarith only [hd54_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c1_lo := neSignedV_gt (u := Real.sqrt 2 * 3) (u_hi := 4.2427)
    (blo := 0.6619) (tlo := 0.4681) (v_lo := 0.15320)
    (by linarith only [h2_lo]) (by linarith only [h2_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c2_lo := neSignedV_gt (u := 2 * Real.sin (π / 8) * 3) (u_hi := 2.2962)
    (blo := 0.8761) (tlo := 0.6195) (v_lo := 0.20801)
    (by linarith only [hd82_lo]) (by linarith only [hd82_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c3_lo := neSignedV_gt (u := 2 * Real.sin (3 * π / 8) * 3) (u_hi := 5.5433)
    (blo := 0.5839) (tlo := 0.4129) (v_lo := 0.12886)
    (by linarith only [hd83_lo]) (by linarith only [hd83_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold nePolyV5d nePolyV8h
  linarith only [b1_hi, b2_hi, b3_hi, b4_hi, c1_lo, c2_lo, c3_lo]

private lemma neon_poly_well_5d_4d : nePolyV5d 1.12 < nePolyV4d 1.12 := by
  obtain ⟨hb4_lo, hb4_hi, _, _, hd41_lo, hd41_hi, hd42_lo, hd42_hi, hd43_lo, hd43_hi,
    hd45_lo, hd45_hi, hd46_lo, hd46_hi,
    hd51_lo, _, hd52_lo, _, hd53_lo, _, hd54_lo, _, _⟩ := neon_poly_chord_bounds
  have a0_lo := neSignedV_gt (u := (2 : ℝ) * 1.12) (u_hi := 2.2401)
    (blo := 0.8857) (tlo := 0.6263) (v_lo := 0.20992)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a1_lo := neSignedV_gt (u := Real.sqrt (2 * (1 - neD4dH)) * 1.12) (u_hi := 1.2035)
    (blo := 1.1559) (tlo := 0.8174) (v_lo := 0.24339)
    (by linarith only [hd41_lo]) (by linarith only [hd41_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a2_lo := neSignedV_gt (u := Real.sqrt (2 * (1 + neD4dH)) * 1.12) (u_hi := 1.8893)
    (blo := 0.9545) (tlo := 0.6750) (v_lo := 0.22209)
    (by linarith only [hd42_lo]) (by linarith only [hd42_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a3_lo := neSignedV_gt (u := Real.sqrt 2 * neD4dB * 1.12) (u_hi := 1.4355)
    (blo := 1.0739) (tlo := 0.7594) (v_lo := 0.23709)
    (by linarith only [hd43_lo]) (by linarith only [hd43_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a4_lo := neSignedV_gt (u := 2 * neD4dB * 1.12) (u_hi := 2.0301)
    (blo := 0.9250) (tlo := 0.6541) (v_lo := 0.21720)
    (by linarith only [hb4_lo]) (by linarith only [hb4_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a5_lo := neSignedV_gt (u := Real.sqrt (2 + 2 * neD4dH ^ 2 - Real.sqrt 2 * neD4dB ^ 2) * 1.12) (u_hi := 1.2248)
    (blo := 1.1476) (tlo := 0.8115) (v_lo := 0.24288)
    (by linarith only [hd45_lo]) (by linarith only [hd45_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a6_lo := neSignedV_gt (u := Real.sqrt (2 + 2 * neD4dH ^ 2 + Real.sqrt 2 * neD4dB ^ 2) * 1.12) (u_hi := 2.1010)
    (blo := 0.9111) (tlo := 0.6443) (v_lo := 0.21472)
    (by linarith only [hd46_lo]) (by linarith only [hd46_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b0_hi := neSignedV_lt (u := (2 : ℝ) * 1.12) (u_lo := 2.2399)
    (bhi := 0.8859) (thi := 0.6264) (v_hi := 0.20997)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1_hi := neSignedV_lt (u := 2 * neD5dB * Real.sin (π / 5) * 1.12) (u_lo := 1.1048)
    (bhi := 1.1973) (thi := 0.8466) (v_hi := 0.24558)
    (by norm_num) (by linarith only [hd51_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2_hi := neSignedV_lt (u := 2 * neD5dB * Real.sin (2 * π / 5) * 1.12) (u_lo := 1.7876)
    (bhi := 0.9780) (thi := 0.6915) (v_hi := 0.22565)
    (by norm_num) (by linarith only [hd52_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b3_hi := neSignedV_lt (u := Real.sqrt (2 + 2 * neD5dH ^ 2 - 2 * neD5dB ^ 2 * Real.cos (π / 5)) * 1.12) (u_lo := 1.3497)
    (bhi := 1.1024) (thi := 0.7795) (v_hi := 0.23963)
    (by norm_num) (by linarith only [hd53_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b4_hi := neSignedV_lt (u := Real.sqrt (2 + 2 * neD5dH ^ 2 - 2 * neD5dB ^ 2 * Real.cos (3 * π / 5)) * 1.12) (u_lo := 1.9485)
    (bhi := 0.9421) (thi := 0.6661) (v_hi := 0.22010)
    (by norm_num) (by linarith only [hd54_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold nePolyV5d nePolyV4d
  linarith only [a0_lo, a1_lo, a2_lo, a3_lo, a4_lo, a5_lo, a6_lo, b0_hi, b1_hi, b2_hi, b3_hi, b4_hi]

private lemma neon_poly_well_8h_5d : nePolyV8h 1.12 < nePolyV5d 1.12 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hd51_lo, hd51_hi, hd52_lo, hd52_hi, hd53_lo, hd53_hi, hd54_lo, hd54_hi,
    h2_lo, _, hd82_lo, _, hd83_lo, _⟩ := neon_poly_chord_bounds
  have b1_lo := neSignedV_gt (u := 2 * neD5dB * Real.sin (π / 5) * 1.12) (u_hi := 1.1049)
    (blo := 1.1971) (tlo := 0.8465) (v_lo := 0.24555)
    (by linarith only [hd51_lo]) (by linarith only [hd51_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2_lo := neSignedV_gt (u := 2 * neD5dB * Real.sin (2 * π / 5) * 1.12) (u_hi := 1.7877)
    (blo := 0.9777) (tlo := 0.6914) (v_lo := 0.22560)
    (by linarith only [hd52_lo]) (by linarith only [hd52_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b3_lo := neSignedV_gt (u := Real.sqrt (2 + 2 * neD5dH ^ 2 - 2 * neD5dB ^ 2 * Real.cos (π / 5)) * 1.12) (u_hi := 1.3498)
    (blo := 1.1020) (tlo := 0.7793) (v_lo := 0.23958)
    (by linarith only [hd53_lo]) (by linarith only [hd53_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b4_lo := neSignedV_gt (u := Real.sqrt (2 + 2 * neD5dH ^ 2 - 2 * neD5dB ^ 2 * Real.cos (3 * π / 5)) * 1.12) (u_hi := 1.9486)
    (blo := 0.9418) (tlo := 0.6660) (v_lo := 0.22004)
    (by linarith only [hd54_lo]) (by linarith only [hd54_hi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c1_hi := neSignedV_lt (u := Real.sqrt 2 * 1.12) (u_lo := 1.5838)
    (bhi := 1.0303) (thi := 0.7285) (v_hi := 0.23248)
    (by norm_num) (by linarith only [h2_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c2_hi := neSignedV_lt (u := 2 * Real.sin (π / 8) * 1.12) (u_lo := 0.8571)
    (bhi := 1.3252) (thi := 0.9370) (v_hi := 0.24913)
    (by norm_num) (by linarith only [hd82_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c3_hi := neSignedV_lt (u := 2 * Real.sin (3 * π / 8) * 1.12) (u_lo := 2.0694)
    (bhi := 0.9175) (thi := 0.6487) (v_hi := 0.21589)
    (by norm_num) (by linarith only [hd83_lo]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold nePolyV8h nePolyV5d
  linarith only [b1_lo, b2_lo, b3_lo, b4_lo, c1_hi, c2_hi, c3_hi]

/-- **Complete three-way signed-kernel ordering inversion for ten charges (`D_{4d}`, `D_{5d}`, `D_{8h}`):**
1. At `x = 3` (far field), `{\cal V}_{4d}(3) < {\cal V}_{5d}(3) < {\cal V}_{8h}(3)`.
2. At `x = 1.12` (outer signed well), the ordering inverts completely:
   `{\cal V}_{8h}(1.12) < {\cal V}_{5d}(1.12) < {\cal V}_{4d}(1.12)`.
3. Every minimum inter-electron chord at the three stationary radii (`1.11300`, `1.11166`, `1.10603`)
   lies strictly outside the outermost time zero `r_{E,0}^{null}/ℓ_E < 0.54579`. -/
theorem neon_ten_charge_signed_kernel_reversal :
    nePolyV4d 3 < nePolyV5d 3 ∧ nePolyV5d 3 < nePolyV8h 3 ∧
      nePolyV8h 1.12 < nePolyV5d 1.12 ∧ nePolyV5d 1.12 < nePolyV4d 1.12 ∧
      (1.1959 : ℝ) < Real.sqrt (2 * (1 - neD4dH)) * 1.11300 ∧
      (1.0965 : ℝ) < 2 * neD5dB * Real.sin (π / 5) * 1.11166 ∧
      (0.8465 : ℝ) < 2 * Real.sin (π / 8) * 1.10603 := by
  obtain ⟨_, _, _, _, hd41_lo, _, _, _, _, _, _, _, _, _, hd51_lo, _, _, _, _, _, _, _,
    _, _, hd82_lo, _⟩ := neon_poly_chord_bounds
  exact ⟨neon_poly_far_4d_5d, neon_poly_far_5d_8h,
    neon_poly_well_8h_5d, neon_poly_well_5d_4d,
    by nlinarith only [hd41_lo], by nlinarith only [hd51_lo], by nlinarith only [hd82_lo]⟩

/-- Quadratic kinetic ratio at `Z = 10` (`ℏ²/(2 m_e ℓ_E²) / (10 k e²/(4 ℓ_E)) = a₀ / (5 ℓ_E)`),
together with the relativistic ceiling `4 / (10 α) = 2 / (5 α) ∈ (54.814, 54.815)`. -/
theorem neon_kinetic_exclusion_and_ceiling {ℏ me_ ke2 lE a0_ : ℝ}
    (hme : 0 < me_) (hke2 : 0 < ke2) (hlE : 0 < lE) (ha0 : a0_ = ℏ ^ 2 / (me_ * ke2)) :
    (ℏ ^ 2 / (2 * me_ * lE ^ 2)) / (10 * ke2 / (4 * lE)) = a0_ / (5 * lE) ∧
      (54.814 : ℝ) < 2 / (5 * alpha) ∧ 2 / (5 * alpha) < 54.815 := by
  refine ⟨?_, by norm_num [alpha], by norm_num [alpha]⟩
  rw [ha0]; field_simp [hme.ne', hke2.ne', hlE.ne']; ring

/-- **Relativistic Herbst–Salpeter lower bound (`-3368.2 eV` per electron, `-33.68 keV` for `N = 10`)
and `ℓ_Q` groove depth (`-2.607 × 10²⁷ eV`) at `Z = 10`:** certifies the 24-order-of-magnitude gap
in Section 3 of `dst-010neon.tex`. -/
theorem neon_herbst_salpeter_and_groove_depth :
    let mc2_eV : ℝ := me * cLight ^ 2 / eCharge
    let eta_hs : ℝ := π * 10 * alpha / 2
    let hs_eV : ℝ := -mc2_eV * (1 - Real.sqrt (1 - eta_hs ^ 2))
    let lQ : ℝ := Real.sqrt (alpha * hbar * (6.67430e-11 : ℝ) / cLight ^ 3)
    let ke2 : ℝ := alpha * hbar * cLight
    let groove_eV : ℝ := -(10 * ke2 / (4 * lQ)) / eCharge
    (-3368.3 : ℝ) < hs_eV ∧ hs_eV < (-3368.1 : ℝ) ∧
      (-33.683 : ℝ) < 10 * hs_eV / 1000 ∧ 10 * hs_eV / 1000 < (-33.681 : ℝ) ∧
      (-2.608e27 : ℝ) < groove_eV ∧ groove_eV < (-2.606e27 : ℝ) := by
  dsimp only
  have hmc2_lo : (510998.94 : ℝ) < me * cLight ^ 2 / eCharge := by norm_num [me, cLight, eCharge]
  have hmc2_hi : me * cLight ^ 2 / eCharge < (510998.96 : ℝ) := by norm_num [me, cLight, eCharge]
  have hpi_lo : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := pi_lt_d6
  have heta_lo : (0.1146264 : ℝ) < π * 10 * alpha / 2 := by dsimp only [alpha]; nlinarith only [hpi_lo]
  have heta_hi : π * 10 * alpha / 2 < (0.1146267 : ℝ) := by dsimp only [alpha]; nlinarith only [hpi_hi]
  have hsq_lo : (0.9934086 : ℝ) < Real.sqrt (1 - (π * 10 * alpha / 2) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith only [heta_lo, heta_hi]
  have hsq_hi : Real.sqrt (1 - (π * 10 * alpha / 2) ^ 2) < (0.9934087 : ℝ) := by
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
  have hhs_lo : (-3368.3 : ℝ) < -(me * cLight ^ 2 / eCharge) * (1 - Real.sqrt (1 - (π * 10 * alpha / 2) ^ 2)) := by
    nlinarith only [hmc2_hi, hsq_lo]
  have hhs_hi : -(me * cLight ^ 2 / eCharge) * (1 - Real.sqrt (1 - (π * 10 * alpha / 2) ^ 2)) < (-3368.1 : ℝ) := by
    nlinarith only [hmc2_lo, hsq_hi]
  refine ⟨hhs_lo, hhs_hi, by linarith only [hhs_lo], by linarith only [hhs_hi], ?_, ?_⟩
  · rw [lt_div_iff₀ he_pos]
    have hpos : (10 * (alpha * hbar * cLight) /
        (4 * Real.sqrt (alpha * hbar * (6.67430e-11 : ℝ) / cLight ^ 3))) < 2.608e27 * eCharge := by
      rw [div_lt_iff₀ (by positivity)]
      dsimp only [eCharge]; nlinarith only [hke2_hi, hlQ_lo]
    linarith
  · rw [div_lt_iff₀ he_pos]
    have hpos : 2.606e27 * eCharge < (10 * (alpha * hbar * cLight) /
        (4 * Real.sqrt (alpha * hbar * (6.67430e-11 : ℝ) / cLight ^ 3))) := by
      rw [lt_div_iff₀ (by positivity)]
      dsimp only [eCharge]; nlinarith only [hke2_lo, hlQ_hi]
    linarith

/-! ### 3. Ne X (`Ne⁹⁺`) exact Dirac spectrum, Lyman-α doublet, and `²²Ne - ²⁰Ne` isotope shift -/

/-- Exact reduced-mass point-Coulomb Dirac binding energy formula (Eq. 14 of `dst-010neon.tex`)
in eV for `Z = 10` at reduced-mass factor `η`. -/
noncomputable def neDiracBind (η : ℝ) (n : ℕ) (j : ℝ) : ℝ :=
  (me * η * cLight ^ 2 / eCharge) *
    (1 - 1 / Real.sqrt (1 + (10 * alpha / ((n : ℝ) - j - 1 / 2 +
      Real.sqrt ((j + 1 / 2) ^ 2 - (10 * alpha) ^ 2))) ^ 2))

/-- Quantitative `²⁰Ne⁹⁺` and `²²Ne⁹⁺` spectroscopic brackets:
- ground Bohr radius `5.29192 pm`, nonrelativistic `1s` energy `-1360.53197 eV`;
- reduced-mass Dirac bindings `B_{1,1/2}^D = 1362.34806 eV` (`+0.1488 eV` above NIST `1362.19926 eV`),
  `B_{2,1/2}^D = 340.70060 eV`, `B_{2,3/2}^D = 340.24627 eV`, `2p` fine structure `0.45433 eV`;
- Lyman-α wavelengths `1.21303 nm` (`2p_{3/2} → 1s_{1/2}`) and `1.21357 nm` (`2p_{1/2} → 1s_{1/2}`);
- normal mass isotope shift `B_{1,1/2}^D(²²Ne⁹⁺) - B_{1,1/2}^D(²⁰Ne⁹⁺) ∈ (3.399, 3.401) meV`. -/
theorem neon_ion_dirac_exact_brackets :
    let a_Ne9p_pm : ℝ := (a0 * 1e12 / 10) / neEta20
    let E1s_nr : ℝ := -100 * neRy20
    let B1s : ℝ := neDiracBind neEta20 1 (1 / 2)
    let B2p12 : ℝ := neDiracBind neEta20 2 (1 / 2)
    let B2p32 : ℝ := neDiracBind neEta20 2 (3 / 2)
    let B1s_22 : ℝ := neDiracBind neEta22 1 (1 / 2)
    let lam_32 : ℝ := hcNm / (B1s - B2p32)
    let lam_12 : ℝ := hcNm / (B1s - B2p12)
    5.29191 < a_Ne9p_pm ∧ a_Ne9p_pm < 5.29193 ∧
      -1360.5320 < E1s_nr ∧ E1s_nr < -1360.5319 ∧
      1362.3478 < B1s ∧ B1s < 1362.3483 ∧
      0.1485 < B1s - 1362.19926 ∧ B1s - 1362.19926 < 0.1491 ∧
      340.7004 < B2p12 ∧ B2p12 < 340.7008 ∧
      340.2460 < B2p32 ∧ B2p32 < 340.2465 ∧
      0.4542 < B2p12 - B2p32 ∧ B2p12 - B2p32 < 0.4545 ∧
      1.21302 < lam_32 ∧ lam_32 < 1.21304 ∧
      1.21356 < lam_12 ∧ lam_12 < 1.21358 ∧
      3.398 < (B1s_22 - B1s) * 1000 ∧ (B1s_22 - B1s) * 1000 < 3.402 := by
  dsimp only
  have hmc2_20_lo : (510984.92 : ℝ) < me * neEta20 * cLight ^ 2 / eCharge := by
    norm_num [me, neEta20, neM20, neTotalBindEv, cLight, eCharge, uAmu]
  have hmc2_20_hi : me * neEta20 * cLight ^ 2 / eCharge < (510984.94 : ℝ) := by
    norm_num [me, neEta20, neM20, neTotalBindEv, cLight, eCharge, uAmu]
  have hmc2_diff_lo : (1.2750 : ℝ) < me * (neEta22 - neEta20) * cLight ^ 2 / eCharge := by
    norm_num [me, neEta22, neEta20, neM22, neM20, neTotalBindEv, cLight, eCharge, uAmu]
  have hmc2_diff_hi : me * (neEta22 - neEta20) * cLight ^ 2 / eCharge < (1.2755 : ℝ) := by
    norm_num [me, neEta22, neEta20, neM22, neM20, neTotalBindEv, cLight, eCharge, uAmu]
  have hza2_lo : (0.0053251354 : ℝ) < (10 * alpha) ^ 2 := by norm_num [alpha]
  have hza2_hi : (10 * alpha) ^ 2 < (0.0053251355 : ℝ) := by norm_num [alpha]
  have hg1_lo : (0.9973338781 : ℝ) < Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (10 * alpha) ^ 2) := by
    rw [lt_sqrt (by norm_num)]; linarith only [hza2_hi]
  have hg1_hi : Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (10 * alpha) ^ 2) < (0.9973338783 : ℝ) := by
    rw [sqrt_lt' (by norm_num)]; linarith only [hza2_lo]
  have hg2_lo : (1.9986682726 : ℝ) < Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (10 * alpha) ^ 2) := by
    rw [lt_sqrt (by norm_num)]; linarith only [hza2_hi]
  have hg2_hi : Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (10 * alpha) ^ 2) < (1.9986682728 : ℝ) := by
    rw [sqrt_lt' (by norm_num)]; linarith only [hza2_lo]
  -- Algebraic simplification for 1s_{1/2} (for any η)
  have h1s_id : ∀ η : ℝ, neDiracBind η 1 (1 / 2) =
      (me * η * cLight ^ 2 / eCharge) * (1 - Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (10 * alpha) ^ 2)) := by
    intro η; unfold neDiracBind
    set g1 := Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (10 * alpha) ^ 2)
    have hg1_pos : 0 < g1 := lt_trans (by norm_num) hg1_lo
    have hg1_sq : g1 ^ 2 = 1 - (10 * alpha) ^ 2 := by
      dsimp [g1]; rw [Real.sq_sqrt (by linarith only [hza2_hi])]; ring
    have hdenom : (1 : ℝ) - 1 / 2 - 1 / 2 + g1 = g1 := by ring
    have hrad : 1 + (10 * alpha / g1) ^ 2 = (1 / g1) ^ 2 := by
      field_simp [hg1_pos.ne']; linarith only [hg1_sq]
    have hsq : Real.sqrt (1 + (10 * alpha / g1) ^ 2) = 1 / g1 := by
      rw [hrad, Real.sqrt_sq (by positivity)]
    have hsimp : 1 / (1 / g1) = g1 := by field_simp [hg1_pos.ne']
    simp only [Nat.cast_one]; rw [hdenom, hsq, hsimp]
  have hB1s_lo : (1362.3478 : ℝ) < neDiracBind neEta20 1 (1 / 2) := by
    rw [h1s_id]; nlinarith only [hmc2_20_lo, hg1_hi]
  have hB1s_hi : neDiracBind neEta20 1 (1 / 2) < (1362.3483 : ℝ) := by
    rw [h1s_id]; nlinarith only [hmc2_20_hi, hg1_lo]
  -- 2p_{1/2}
  have h2p12_id : neDiracBind neEta20 2 (1 / 2) =
      (me * neEta20 * cLight ^ 2 / eCharge) *
        (1 - Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (10 * alpha) ^ 2)) / 2)) := by
    unfold neDiracBind
    set g1 := Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (10 * alpha) ^ 2)
    have hg1_pos : 0 < 1 + g1 := by linarith only [hg1_lo]
    have hg1_sq : g1 ^ 2 = 1 - (10 * alpha) ^ 2 := by
      dsimp [g1]; rw [Real.sq_sqrt (by linarith only [hza2_hi])]; ring
    have hdenom : (2 : ℝ) - 1 / 2 - 1 / 2 + g1 = 1 + g1 := by ring
    have hrad : 1 + (10 * alpha / (1 + g1)) ^ 2 = 2 / (1 + g1) := by
      field_simp [hg1_pos.ne']; nlinarith only [hg1_sq]
    have hinv : 1 / Real.sqrt (2 / (1 + g1)) = Real.sqrt ((1 + g1) / 2) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_div hg1_pos.le]
      have h2ne : Real.sqrt 2 ≠ 0 := by positivity
      have hgne : Real.sqrt (1 + g1) ≠ 0 := by positivity
      field_simp [h2ne, hgne]
    simp only [Nat.cast_ofNat]; rw [hdenom, hrad, hinv]
  have hs2p12_lo : (0.9993332471 : ℝ) <
      Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (10 * alpha) ^ 2)) / 2) := by
    rw [lt_sqrt (by norm_num)]; linarith only [hg1_lo]
  have hs2p12_hi : Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (10 * alpha) ^ 2)) / 2) <
      (0.9993332474 : ℝ) := by
    rw [sqrt_lt' (by norm_num)]; linarith only [hg1_hi]
  have hB2p12_lo : (340.7004 : ℝ) < neDiracBind neEta20 2 (1 / 2) := by
    rw [h2p12_id]; nlinarith only [hmc2_20_lo, hs2p12_hi]
  have hB2p12_hi : neDiracBind neEta20 2 (1 / 2) < (340.7008 : ℝ) := by
    rw [h2p12_id]; nlinarith only [hmc2_20_hi, hs2p12_lo]
  -- 2p_{3/2}
  have h2p32_id : neDiracBind neEta20 2 (3 / 2) =
      (me * neEta20 * cLight ^ 2 / eCharge) *
        (1 - Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (10 * alpha) ^ 2) / 2) := by
    unfold neDiracBind
    set g2 := Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (10 * alpha) ^ 2)
    have hg2_pos : 0 < g2 := lt_trans (by norm_num) hg2_lo
    have hg2_sq : g2 ^ 2 = 4 - (10 * alpha) ^ 2 := by
      dsimp [g2]; rw [Real.sq_sqrt (by linarith only [hza2_hi])]; ring
    have hdenom : (2 : ℝ) - 3 / 2 - 1 / 2 + g2 = g2 := by ring
    have hrad : 1 + (10 * alpha / g2) ^ 2 = (2 / g2) ^ 2 := by
      field_simp [hg2_pos.ne']; linarith only [hg2_sq]
    have hsq : Real.sqrt (1 + (10 * alpha / g2) ^ 2) = 2 / g2 := by
      rw [hrad, Real.sqrt_sq (by positivity)]
    have hsimp : 1 / (2 / g2) = g2 / 2 := by field_simp [hg2_pos.ne']
    simp only [Nat.cast_ofNat]; rw [hdenom, hsq, hsimp]
  have hB2p32_lo : (340.2460 : ℝ) < neDiracBind neEta20 2 (3 / 2) := by
    rw [h2p32_id]; nlinarith only [hmc2_20_lo, hg2_hi]
  have hB2p32_hi : neDiracBind neEta20 2 (3 / 2) < (340.2465 : ℝ) := by
    rw [h2p32_id]; nlinarith only [hmc2_20_hi, hg2_lo]
  -- Fine structure interval
  have hfs_lo : (0.4542 : ℝ) < neDiracBind neEta20 2 (1 / 2) - neDiracBind neEta20 2 (3 / 2) := by
    rw [h2p12_id, h2p32_id]
    have hgap : (0.0000008889 : ℝ) <
        Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (10 * alpha) ^ 2) / 2 -
        Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (10 * alpha) ^ 2)) / 2) := by
      linarith only [hs2p12_hi, hg2_lo]
    have hfac :
        (me * neEta20 * cLight ^ 2 / eCharge) *
          (1 - Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (10 * alpha) ^ 2)) / 2)) -
        (me * neEta20 * cLight ^ 2 / eCharge) *
          (1 - Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (10 * alpha) ^ 2) / 2) =
        (me * neEta20 * cLight ^ 2 / eCharge) *
          (Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (10 * alpha) ^ 2) / 2 -
           Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (10 * alpha) ^ 2)) / 2)) := by ring
    rw [hfac]; nlinarith only [hmc2_20_lo, hgap]
  have hfs_hi : neDiracBind neEta20 2 (1 / 2) - neDiracBind neEta20 2 (3 / 2) < (0.4545 : ℝ) := by
    rw [h2p12_id, h2p32_id]
    have hgap :
        Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (10 * alpha) ^ 2) / 2 -
        Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (10 * alpha) ^ 2)) / 2) <
        (0.0000008894 : ℝ) := by
      linarith only [hs2p12_lo, hg2_hi]
    have hfac :
        (me * neEta20 * cLight ^ 2 / eCharge) *
          (1 - Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (10 * alpha) ^ 2)) / 2)) -
        (me * neEta20 * cLight ^ 2 / eCharge) *
          (1 - Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (10 * alpha) ^ 2) / 2) =
        (me * neEta20 * cLight ^ 2 / eCharge) *
          (Real.sqrt ((3 / 2 + 1 / 2 : ℝ) ^ 2 - (10 * alpha) ^ 2) / 2 -
           Real.sqrt ((1 + Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (10 * alpha) ^ 2)) / 2)) := by ring
    rw [hfac]; nlinarith only [hmc2_20_hi, hgap]
  -- Lyman-alpha wavelengths
  have hhc_lo : (1239.8419 : ℝ) < hcNm := by norm_num [hcNm, hPlanck, cLight, eCharge]
  have hhc_hi : hcNm < (1239.8420 : ℝ) := by norm_num [hcNm, hPlanck, cLight, eCharge]
  have hd32_lo : (1022.101 : ℝ) < neDiracBind neEta20 1 (1 / 2) - neDiracBind neEta20 2 (3 / 2) := by
    linarith only [hB1s_lo, hB2p32_hi]
  have hd32_hi : neDiracBind neEta20 1 (1 / 2) - neDiracBind neEta20 2 (3 / 2) < (1022.103 : ℝ) := by
    linarith only [hB1s_hi, hB2p32_lo]
  have hd12_lo : (1021.646 : ℝ) < neDiracBind neEta20 1 (1 / 2) - neDiracBind neEta20 2 (1 / 2) := by
    linarith only [hB1s_lo, hB2p12_hi]
  have hd12_hi : neDiracBind neEta20 1 (1 / 2) - neDiracBind neEta20 2 (1 / 2) < (1021.648 : ℝ) := by
    linarith only [hB1s_hi, hB2p12_lo]
  -- Isotope shift 22Ne9+ - 20Ne9+
  have hiso_id : neDiracBind neEta22 1 (1 / 2) - neDiracBind neEta20 1 (1 / 2) =
      (me * (neEta22 - neEta20) * cLight ^ 2 / eCharge) *
        (1 - Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (10 * alpha) ^ 2)) := by
    rw [h1s_id neEta22, h1s_id neEta20]; ring
  refine ⟨by norm_num [a0, hbar, me, cLight, alpha, neEta20, neM20, neTotalBindEv, eCharge, uAmu],
    by norm_num [a0, hbar, me, cLight, alpha, neEta20, neM20, neTotalBindEv, eCharge, uAmu],
    by obtain ⟨_, hRy_hi⟩ := neRy20_bounds; linarith,
    by obtain ⟨hRy_lo, _⟩ := neRy20_bounds; linarith,
    hB1s_lo, hB1s_hi, by linarith only [hB1s_lo], by linarith only [hB1s_hi],
    hB2p12_lo, hB2p12_hi, hB2p32_lo, hB2p32_hi, hfs_lo, hfs_hi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith only [hd32_lo])]; nlinarith only [hhc_lo, hd32_hi]
  · rw [div_lt_iff₀ (by linarith only [hd32_lo])]; nlinarith only [hhc_hi, hd32_lo]
  · rw [lt_div_iff₀ (by linarith only [hd12_lo])]; nlinarith only [hhc_lo, hd12_hi]
  · rw [div_lt_iff₀ (by linarith only [hd12_lo])]; nlinarith only [hhc_hi, hd12_lo]
  · rw [hiso_id]; nlinarith only [hmc2_diff_lo, hg1_hi]
  · rw [hiso_id]; nlinarith only [hmc2_diff_hi, hg1_lo]

/-! ### 4. Eleven-body (`N = 10`) center-of-mass separation and ten-stage Curie sequence -/

/-- Exact eleven-body (`Z = 10`, `N = 10`, `C(10, 2) = 45` mass-polarization pairs) center-of-mass
kinetic-energy separation for neutral neon. -/
theorem neon_eleven_body_cm_kinetic {M m : ℝ} (hM : 0 < M) (hm : 0 < m)
    (P : Fin 3 → ℝ) (p : Fin 10 → Fin 3 → ℝ) :
    let Mtot := M + (10 : ℝ) * m
    let μ := m * M / (m + M)
    let pR : Fin 3 → ℝ := fun k => (M / Mtot) * P k - ∑ i : Fin 10, p i k
    let px : Fin 10 → Fin 3 → ℝ := fun i k => (m / Mtot) * P k + p i k
    (∑ k : Fin 3, pR k ^ 2) / (2 * M) +
      (∑ i : Fin 10, ∑ k : Fin 3, px i k ^ 2) / (2 * m) =
    (∑ k : Fin 3, P k ^ 2) / (2 * Mtot) +
      (∑ i : Fin 10, ∑ k : Fin 3, p i k ^ 2) / (2 * μ) +
      (∑ i : Fin 10, ∑ j : Fin 10, if i < j then ∑ k : Fin 3, p i k * p j k else 0) / M := by
  simpa using fluorine_n_body_cm_kinetic (N := 10) hM hm P p

/-- Exact ten-stage squared electronic Curie moment sequence
`(3, 0, 3, 0, 1/3, 0, 15, 27/2, 20/3, 0)` from `Ne⁹⁺ (1s ²S_{1/2})` to neutral `Ne (2p⁶ ¹S₀)`. -/
theorem neon_ten_stage_curie_sequence :
    (landeG 0 (1 / 2) (1 / 2)) ^ 2 * ((1 / 2 : ℚ) * (3 / 2)) = 3 ∧
      (0 : ℚ) = 0 ∧
      (landeG 0 (1 / 2) (1 / 2)) ^ 2 * ((1 / 2 : ℚ) * (3 / 2)) = 3 ∧
      (0 : ℚ) = 0 ∧
      (landeG 1 (1 / 2) (1 / 2)) ^ 2 * ((1 / 2 : ℚ) * (3 / 2)) = 1 / 3 ∧
      (0 : ℚ) = 0 ∧
      (landeG 0 (3 / 2) (3 / 2)) ^ 2 * ((3 / 2 : ℚ) * (5 / 2)) = 15 ∧
      (landeG 1 1 2) ^ 2 * ((2 : ℚ) * 3) = 27 / 2 ∧
      (landeG 1 (1 / 2) (3 / 2)) ^ 2 * ((3 / 2 : ℚ) * (5 / 2)) = 20 / 3 ∧
      (0 : ℚ) = 0 := by
  have h := fluorine_ten_stage_lande_and_curie
  exact ⟨h.2.2.2.2.2.1, rfl, h.2.2.2.2.2.2.2.1, rfl, h.2.2.2.2.2.2.2.2.2.1, rfl,
    h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, rfl⟩

end DoubleSpacetimeTheory
