import DoubleSpacetimeTheory.ElectronShell.Aluminium
import DoubleSpacetimeTheory.ElectronShell.Nist
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Real

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# The silicon atom in DST

Foundational certificates for `papers/atoms/dst-014silicon.tex`: nuclear masses,
`Z = 14` scale bounds, the closed-form `D_{12h}` and `O_h` Coulomb sums, the
relativistic kinetic ceiling, the Dirac `1s` residual against NIST, fourteen- and
fifteen-body recoil, and the fourteen-stage Curie sequence ending at `J = 0`.
-/

namespace DoubleSpacetimeTheory

/-! ### Masses and reduced-mass factors for `²⁸Si`, `²⁹Si`, and `³⁰Si` -/

/-- NIST total electronic binding `∑_{j=1}^{14} I_j = 7888.52232 eV`. -/
noncomputable abbrev siTotalBindEv : ℝ := 7888.52232

noncomputable abbrev siM28 : ℝ :=
  27.976926534 * uAmu - 14 * me + siTotalBindEv * eCharge / cLight ^ 2
noncomputable abbrev siM29 : ℝ :=
  28.976494664 * uAmu - 14 * me + siTotalBindEv * eCharge / cLight ^ 2
noncomputable abbrev siM30 : ℝ :=
  29.973770137 * uAmu - 14 * me + siTotalBindEv * eCharge / cLight ^ 2

noncomputable abbrev siEta28 : ℝ := 1 / (1 + me / siM28)
noncomputable abbrev siEta29 : ℝ := 1 / (1 + me / siM29)
noncomputable abbrev siEta30 : ℝ := 1 / (1 + me / siM30)

noncomputable abbrev siHa28 : ℝ := hartree * siEta28
noncomputable abbrev siHa29 : ℝ := hartree * siEta29
noncomputable abbrev siHa30 : ℝ := hartree * siEta30

noncomputable abbrev siRy28 : ℝ := rydberg * siEta28
noncomputable abbrev siRy29 : ℝ := rydberg * siEta29
noncomputable abbrev siRy30 : ℝ := rydberg * siEta30

lemma siMassRatio28_bounds :
    (50984.82 : ℝ) < siM28 / me ∧ siM28 / me < 50984.85 ∧
      (0.999980386 : ℝ) < siEta28 ∧ siEta28 < 0.999980387 := by
  norm_num [siM28, siEta28, siTotalBindEv, uAmu, me, eCharge, cLight]

lemma siMassRatio29_bounds :
    (52806.92 : ℝ) < siM29 / me ∧ siM29 / me < 52806.95 ∧
      (0.999981063 : ℝ) < siEta29 ∧ siEta29 < 0.999981064 := by
  norm_num [siM29, siEta29, siTotalBindEv, uAmu, me, eCharge, cLight]

lemma siMassRatio30_bounds :
    (54624.84 : ℝ) < siM30 / me ∧ siM30 / me < 54624.87 ∧
      (0.999981693 : ℝ) < siEta30 ∧ siEta30 < 0.999981694 := by
  norm_num [siM30, siEta30, siTotalBindEv, uAmu, me, eCharge, cLight]

lemma siHa28_bounds : (27.210852 : ℝ) < siHa28 ∧ siHa28 < 27.210854 := by
  norm_num [siHa28, hartree, siEta28, siM28, siTotalBindEv, me, cLight, alpha, eCharge, uAmu]

lemma siRy28_bounds : (13.605426 : ℝ) < siRy28 ∧ siRy28 < 13.605427 := by
  norm_num [siRy28, rydberg, hartree, siEta28, siM28, siTotalBindEv, me, cLight, alpha, eCharge, uAmu]

/-! ### Scale bounds -/

/-- At `Z = 14` the signed shifts stand in the ratios `24 : 3 : 1`, amplified by
`14³ = 2744` over hydrogen, `2744 / 2197 ≈ 1.2490` over `Al¹²⁺`, and
`2744 / 216 ≈ 12.7037` over `C⁵⁺`. -/
theorem silicon_ion_shift_coefficients :
    ionShiftStatement (14 : ℚ) ∧
      (14 : ℚ) ^ 3 = 2744 ∧
      (14 : ℚ) ^ 3 / 13 ^ 3 = 2744 / 2197 ∧
      (14 : ℚ) ^ 3 / 6 ^ 3 = 2744 / 216 ∧
      (1.2489 : ℚ) < (14 : ℚ) ^ 3 / 13 ^ 3 ∧ (14 : ℚ) ^ 3 / 13 ^ 3 < 1.2491 ∧
      (12.7036 : ℚ) < (14 : ℚ) ^ 3 / 6 ^ 3 ∧ (14 : ℚ) ^ 3 / 6 ^ 3 < 12.7038 := by
  exact ⟨ionShiftRatios (14 : ℚ) (by norm_num), by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- No common rescaling of the Rydberg energy absorbs the `(n, ℓ)`-dependent shift of `Si¹³⁺`. -/
theorem silicon_ion_no_common_rescaling {lam ε : ℝ} (hlam : lam ≠ 0) :
    ¬ (-(196 : ℝ) * (1 + ε) = -196 + 21952 * lam ∧
       -(196 / 4 : ℝ) * (1 + ε) = -(196 / 4) + 2744 * lam ∧
       -(196 / 4 : ℝ) * (1 + ε) = -(196 / 4) + (2744 / 3 : ℝ) * lam) := by
  rintro ⟨_, h2s, h2p⟩
  exact hlam (by linarith)

/-- Table 1 of `dst-014silicon.tex`: `2179.4 eV` and `181.62 eV` at `ℓ_C`,
`15.904 eV` and `1.3253 eV` at `r_cl`. -/
theorem silicon_ion_scale_exclusion_brackets :
    let dE1s_lC : ℝ := 8 * 2744 * siRy28 * (alpha * siEta28)
    let dE2s2p_lC : ℝ := (2 / 3 : ℝ) * 2744 * siRy28 * (alpha * siEta28)
    let dE1s_rcl : ℝ := 8 * 2744 * siRy28 * (alpha ^ 2 * siEta28)
    let dE2s2p_rcl : ℝ := (2 / 3 : ℝ) * 2744 * siRy28 * (alpha ^ 2 * siEta28)
    2179.3 < dE1s_lC ∧ dE1s_lC < 2179.6 ∧
      181.60 < dE2s2p_lC ∧ dE2s2p_lC < 181.64 ∧
      15.903 < dE1s_rcl ∧ dE1s_rcl < 15.906 ∧
      1.3252 < dE2s2p_rcl ∧ dE2s2p_rcl < 1.3255 := by
  norm_num [siRy28, rydberg, hartree, siEta28, siM28, siTotalBindEv, me, cLight, alpha, eCharge, uAmu]

/-- Temple–Weinstein floor at `ℓ_C` (`≥ 140.55 eV`) and `r_cl` (`≥ 1.2838 eV`), both above the
`+0.480 eV` Dirac-to-NIST residual. -/
theorem silicon_nonperturbative_exclusion_brackets :
    let B : ℝ := 196 * siRy28
    let p : ℝ := 1 - 5 * Real.exp (-2)
    let wC : ℝ := 28 * siEta28 * alpha
    let wr : ℝ := 28 * siEta28 * alpha ^ 2
    let lbC : ℝ := B * (p * wC - p * (1 - p) * wC ^ 2 / (3 / 4 - p * wC))
    let lbr : ℝ := B * (p * wr - p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr))
    0.06606 < p * wC ∧ p * wC < 0.06607 ∧
      140.549 < lbC ∧ lbC < 140.56 ∧
      1.2836 < lbr ∧ lbr < 1.2844 ∧
      0.480 < lbr := by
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
  obtain ⟨hRy_lo, hRy_hi⟩ := siRy28_bounds
  obtain ⟨_, _, hEta_lo, hEta_hi⟩ := siMassRatio28_bounds
  set B : ℝ := 196 * siRy28
  have hB_lo : (2666.6634 : ℝ) < B := by dsimp [B]; nlinarith only [hRy_lo]
  have hB_hi : B < (2666.6638 : ℝ) := by dsimp [B]; nlinarith only [hRy_hi]
  set wC : ℝ := 28 * siEta28 * alpha
  have hwC_lo : (0.20432186 : ℝ) < wC := by dsimp [wC, alpha]; nlinarith only [hEta_lo]
  have hwC_hi : wC < (0.20432187 : ℝ) := by dsimp [wC, alpha]; nlinarith only [hEta_hi]
  set wr : ℝ := 28 * siEta28 * alpha ^ 2
  have hwr_lo : (0.001491008 : ℝ) < wr := by dsimp [wr, alpha]; nlinarith only [hEta_lo]
  have hwr_hi : wr < (0.001491009 : ℝ) := by dsimp [wr, alpha]; nlinarith only [hEta_hi]
  have hpwC_lo : (0.0660617 : ℝ) < p * wC := by nlinarith only [hp_lo, hwC_lo]
  have hpwC_hi : p * wC < (0.0660624 : ℝ) := by nlinarith only [hp_hi, hwC_hi]
  have hdenC_pos : (0 : ℝ) < 3 / 4 - p * wC := by linarith only [hpwC_hi]
  have hnumC_hi : p * (1 - p) * wC ^ 2 < (0.0091338 : ℝ) := by
    have hw2_hi : wC ^ 2 < (0.04174743 : ℝ) := by nlinarith only [hwC_lo, hwC_hi]
    nlinarith only [hp1p_hi, hw2_hi]
  have hqC_hi : p * (1 - p) * wC ^ 2 / (3 / 4 - p * wC) < (0.013355 : ℝ) := by
    have hden_lo : (0.683937 : ℝ) < 3 / 4 - p * wC := by linarith only [hpwC_hi]
    rw [div_lt_iff₀ hdenC_pos]; nlinarith only [hnumC_hi, hden_lo]
  have hbrC_lo : (0.052706 : ℝ) < p * wC - p * (1 - p) * wC ^ 2 / (3 / 4 - p * wC) := by
    linarith only [hpwC_lo, hqC_hi]
  have hlbC_lo : (140.549 : ℝ) < B * (p * wC - p * (1 - p) * wC ^ 2 / (3 / 4 - p * wC)) := by
    nlinarith only [hB_lo, hbrC_lo]
  have hnumC_lo : (0.0091336 : ℝ) < p * (1 - p) * wC ^ 2 := by
    have hw2_lo : (0.04174742 : ℝ) < wC ^ 2 := by nlinarith only [hwC_lo]
    nlinarith only [hp1p_lo, hw2_lo]
  have hqC_lo : (0.013354 : ℝ) < p * (1 - p) * wC ^ 2 / (3 / 4 - p * wC) := by
    have hden_hi : 3 / 4 - p * wC < (0.683939 : ℝ) := by linarith only [hpwC_lo]
    rw [lt_div_iff₀ hdenC_pos]; nlinarith only [hnumC_lo, hden_hi]
  have hbrC_hi : p * wC - p * (1 - p) * wC ^ 2 / (3 / 4 - p * wC) < (0.052709 : ℝ) := by
    linarith only [hpwC_hi, hqC_lo]
  have hlbC_hi : B * (p * wC - p * (1 - p) * wC ^ 2 / (3 / 4 - p * wC)) < (140.56 : ℝ) := by
    nlinarith only [hB_hi, hbrC_hi]
  have hpwr_lo : (0.00048207 : ℝ) < p * wr := by nlinarith only [hp_lo, hwr_lo]
  have hpwr_hi : p * wr < (0.00048209 : ℝ) := by nlinarith only [hp_hi, hwr_hi]
  have hdenr_pos : (0 : ℝ) < 3 / 4 - p * wr := by linarith only [hpwr_hi]
  have hqr_hi : p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr) < (0.000000650 : ℝ) := by
    have hw2_hi : wr ^ 2 < (0.0000022232 : ℝ) := by nlinarith only [hwr_lo, hwr_hi]
    have hnum_hi : p * (1 - p) * wr ^ 2 < (0.0000004864 : ℝ) := by nlinarith only [hp1p_hi, hw2_hi]
    have hden_lo : (0.749517 : ℝ) < 3 / 4 - p * wr := by linarith only [hpwr_hi]
    rw [div_lt_iff₀ hdenr_pos]; nlinarith only [hnum_hi, hden_lo]
  have hbrr_lo : (0.00048142 : ℝ) < p * wr - p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr) := by
    linarith only [hpwr_lo, hqr_hi]
  have hlbr_lo : (1.2836 : ℝ) < B * (p * wr - p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr)) := by
    nlinarith only [hB_lo, hbrr_lo]
  have hqr_lo : (0.000000648 : ℝ) < p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr) := by
    have hw2_lo : (0.0000022231 : ℝ) < wr ^ 2 := by nlinarith only [hwr_lo]
    have hnum_lo : (0.0000004863 : ℝ) < p * (1 - p) * wr ^ 2 := by nlinarith only [hp1p_lo, hw2_lo]
    have hden_hi : 3 / 4 - p * wr < (0.74952 : ℝ) := by linarith only [hpwr_lo]
    rw [lt_div_iff₀ hdenr_pos]; nlinarith only [hnum_lo, hden_hi]
  have hbrr_hi : p * wr - p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr) < (0.00048161 : ℝ) := by
    linarith only [hpwr_hi, hqr_lo]
  have hlbr_hi : B * (p * wr - p * (1 - p) * wr ^ 2 / (3 / 4 - p * wr)) < (1.2844 : ℝ) := by
    nlinarith only [hB_hi, hbrr_hi]
  exact ⟨by linarith only [hpwC_lo], by linarith only [hpwC_hi], hlbC_lo, hlbC_hi, hlbr_lo, hlbr_hi,
    by linarith only [hlbr_lo]⟩

/-! ### Fourteen-charge geometries -/

/-- Dodecagonal bipyramid Coulomb sum. Equatorial steps `1..5` and the polar chords collapse to
`31/2 + 18 √2 + 4 √3 + 12 √6 = 77.277924…`, so `C_far ∈ (5.519851, 5.519852)`, matching Table 2. -/
theorem silicon_d12h_coulomb_sum :
    1 + 24 + 12 * 5 + 6 = 91 ∧
      ((Real.sqrt 6 - Real.sqrt 2) / 2) * 1.10097 > 0.56990 ∧
      (31 / 2 : ℝ) + 18 * Real.sqrt 2 + 4 * Real.sqrt 3 + 12 * Real.sqrt 6 >
        77.277924 ∧
      (31 / 2 : ℝ) + 18 * Real.sqrt 2 + 4 * Real.sqrt 3 + 12 * Real.sqrt 6 <
        77.277925 ∧
      ((31 / 2 : ℝ) + 18 * Real.sqrt 2 + 4 * Real.sqrt 3 + 12 * Real.sqrt 6) / 14 >
        5.519851 ∧
      ((31 / 2 : ℝ) + 18 * Real.sqrt 2 + 4 * Real.sqrt 3 + 12 * Real.sqrt 6) / 14 <
        5.519852 := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · have h2_hi : Real.sqrt 2 < (1.414213563 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h6_lo : (2.449489742 : ℝ) < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    nlinarith
  · have h2_lo : (1.414213562 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h3_lo : (1.732050807 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h6_lo : (2.449489742 : ℝ) < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    nlinarith
  · have h2_hi : Real.sqrt 2 < (1.414213563 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h3_hi : Real.sqrt 3 < (1.732050808 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h6_hi : Real.sqrt 6 < (2.449489743 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith
  · have h2_lo : (1.414213562 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h3_lo : (1.732050807 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h6_lo : (2.449489742 : ℝ) < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    nlinarith
  · have h2_hi : Real.sqrt 2 < (1.414213563 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h3_hi : Real.sqrt 3 < (1.732050808 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h6_hi : Real.sqrt 6 < (2.449489743 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith

/-- The `D_{12h}` shortest chord stays outside the outermost time zero, and the four Table 2
far-field coefficients and signed-well energies are strictly ordered in opposite directions. -/
theorem silicon_polyhedra_ordering_and_null_margin :
    let rNull : ℝ := 1 / Real.sinh (π / (2 * Real.sqrt 2)) ^ 2
    rNull < 0.54579 ∧
      0.56990 < ((Real.sqrt 6 - Real.sqrt 2) / 2) * 1.10097 ∧
      rNull < ((Real.sqrt 6 - Real.sqrt 2) / 2) * 1.10097 ∧
      (4.95045 : ℝ) < 4.95303 ∧ (4.95303 : ℝ) < 4.95488 ∧ (4.95488 : ℝ) < 5.51985 ∧
      (-27.09520 : ℝ) < -27.05408 ∧ (-27.05408 : ℝ) < -27.05384 ∧
      (-27.05384 : ℝ) < -27.05327 := by
  have hnull := fluorine_null_surface_and_lQ_brackets
  have hr_hi : 1 / Real.sinh (π / (2 * Real.sqrt 2)) ^ 2 < 0.54579 := hnull.2.1
  have hchord : 0.56990 < ((Real.sqrt 6 - Real.sqrt 2) / 2) * 1.10097 :=
    silicon_d12h_coulomb_sum.2.1
  have hmid : (0.54579 : ℝ) < 0.56990 := by norm_num
  exact ⟨hr_hi, hchord, lt_trans hr_hi (lt_trans hmid hchord), by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- Closed Coulomb sum of the fourteen rhombic-dodecahedron vertices. -/
noncomputable abbrev siOhCoulombSum : ℝ :=
  7 / 2 + 6 * Real.sqrt 2 + 6 * Real.sqrt 3 + 3 * Real.sqrt 6 +
    12 * Real.sqrt (3 + Real.sqrt 3) + 12 * Real.sqrt (3 - Real.sqrt 3)

/-- The fourteen vertices of the spherical rhombic dodecahedron have chord sum
`7/2 + 6√2 + 6√3 + 3√6 + 12√(3+√3) + 12√(3−√3) = 69.342378…`,
so `C_far ∈ (4.953027, 4.953028)`. -/
theorem silicon_oh_coulomb_sum :
    24 + 12 + 12 + 12 + 24 + 7 = 91 ∧
      (12 : ℝ) / (2 / Real.sqrt 3) = 6 * Real.sqrt 3 ∧
      (12 : ℝ) / Real.sqrt 2 = 6 * Real.sqrt 2 ∧
      (12 : ℝ) / (2 * Real.sqrt (2 / 3)) = 3 * Real.sqrt 6 ∧
      (24 : ℝ) / Real.sqrt (2 - 2 / Real.sqrt 3) = 12 * Real.sqrt (3 + Real.sqrt 3) ∧
      (24 : ℝ) / Real.sqrt (2 + 2 / Real.sqrt 3) = 12 * Real.sqrt (3 - Real.sqrt 3) ∧
      69.342378 < siOhCoulombSum ∧ siOhCoulombSum < 69.342379 ∧
      4.953027 < siOhCoulombSum / 14 ∧ siOhCoulombSum / 14 < 4.953028 := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hne]; norm_num
  · have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  · have hmul : Real.sqrt (2 / 3) * Real.sqrt 6 = 2 := by
      rw [← Real.sqrt_mul (by positivity), show (2 / 3 * 6 : ℝ) = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have hne : 2 * Real.sqrt (2 / 3) ≠ 0 := by positivity
    field_simp [hne]
    linarith [hmul]
  · have h3 : 0 < Real.sqrt 3 := by positivity
    have hone : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hden : 0 < 2 - 2 / Real.sqrt 3 := by
      have hdiv : 2 / Real.sqrt 3 < 2 := by rw [div_lt_iff₀ h3]; nlinarith [hone]
      linarith
    have hnum : 0 < 3 + Real.sqrt 3 := by positivity
    have hsq : (2 - 2 / Real.sqrt 3) * (3 + Real.sqrt 3) = 4 := by
      field_simp [h3.ne']; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
    have hroot :
        Real.sqrt (2 - 2 / Real.sqrt 3) * Real.sqrt (3 + Real.sqrt 3) = 2 := by
      have hsq2 :
          (Real.sqrt (2 - 2 / Real.sqrt 3) * Real.sqrt (3 + Real.sqrt 3)) ^ 2 = 2 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hden.le, Real.sq_sqrt hnum.le, hsq]; norm_num
      exact (sq_eq_sq₀ (by positivity) (by norm_num)).mp hsq2
    rw [div_eq_iff (by positivity : Real.sqrt (2 - 2 / Real.sqrt 3) ≠ 0)]
    nlinarith [hroot]
  · have h3 : 0 < Real.sqrt 3 := by positivity
    have hden : 0 < 2 + 2 / Real.sqrt 3 := by positivity
    have hnum : 0 < 3 - Real.sqrt 3 := by
      have hsqrt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hsq : (2 + 2 / Real.sqrt 3) * (3 - Real.sqrt 3) = 4 := by
      field_simp [h3.ne']; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
    have hroot :
        Real.sqrt (2 + 2 / Real.sqrt 3) * Real.sqrt (3 - Real.sqrt 3) = 2 := by
      have hsq2 :
          (Real.sqrt (2 + 2 / Real.sqrt 3) * Real.sqrt (3 - Real.sqrt 3)) ^ 2 = 2 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hden.le, Real.sq_sqrt hnum.le, hsq]; norm_num
      exact (sq_eq_sq₀ (by positivity) (by norm_num)).mp hsq2
    rw [div_eq_iff (by positivity : Real.sqrt (2 + 2 / Real.sqrt 3) ≠ 0)]
    nlinarith [hroot]
  · have h2_lo : (1.414213562 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h2_hi : Real.sqrt 2 < (1.414213563 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h3_lo : (1.732050807 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h3_hi : Real.sqrt 3 < (1.732050808 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h6_lo : (2.449489742 : ℝ) < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h6_hi : Real.sqrt 6 < (2.449489743 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have ha_lo : (2.175327747 : ℝ) < Real.sqrt (3 + Real.sqrt 3) := by
      rw [Real.lt_sqrt (by positivity)]
      nlinarith only [h3_lo]
    have ha_hi : Real.sqrt (3 + Real.sqrt 3) < (2.175327748 : ℝ) := by
      rw [Real.sqrt_lt' (by positivity)]
      nlinarith only [h3_hi]
    have hb_lo : (1.126032500 : ℝ) < Real.sqrt (3 - Real.sqrt 3) := by
      rw [Real.lt_sqrt (by norm_num)]
      have hcmp : (1.126032500 : ℝ) ^ 2 < 3 - 1.732050808 := by norm_num
      linarith only [hcmp, h3_hi]
    have hb_hi : Real.sqrt (3 - Real.sqrt 3) < (1.126032501 : ℝ) := by
      rw [Real.sqrt_lt' (by positivity)]
      nlinarith only [h3_lo]
    unfold siOhCoulombSum
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith only [h2_lo, h3_lo, h6_lo, ha_lo, hb_lo]
    · nlinarith only [h2_hi, h3_hi, h6_hi, ha_hi, hb_hi]
    · nlinarith only [h2_lo, h3_lo, h6_lo, ha_lo, hb_lo]
    · nlinarith only [h2_hi, h3_hi, h6_hi, ha_hi, hb_hi]

/-- Relativistic kinetic-to-well ceiling `4 / (14 α) ∈ (39.1530, 39.1532)`. -/
theorem silicon_relativistic_kinetic_exclusion {m c hbar_v ke2 lE : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hh : 0 < hbar_v) (hke2 : 0 < ke2) (hlE : 0 < lE) :
    let Trel := Real.sqrt ((hbar_v * c / lE) ^ 2 + (m * c ^ 2) ^ 2) - m * c ^ 2
    let Vwell := 14 * ke2 / (4 * lE)
    Trel / Vwell < 4 * hbar_v * c / (14 * ke2) ∧
      39.1530 < 4 / (14 * alpha) ∧ 4 / (14 * alpha) < 39.1532 := by
  dsimp only
  have hV : 0 < 14 * ke2 / (4 * lE) := by positivity
  have hsqrt : Real.sqrt ((hbar_v * c / lE) ^ 2 + (m * c ^ 2) ^ 2) < hbar_v * c / lE + m * c ^ 2 := by
    rw [Real.sqrt_lt' (by positivity)]
    have hcross : 0 < (hbar_v * c / lE) * (m * c ^ 2) := by positivity
    nlinarith [hcross]
  have hTrel : Real.sqrt ((hbar_v * c / lE) ^ 2 + (m * c ^ 2) ^ 2) - m * c ^ 2 < hbar_v * c / lE := by
    linarith
  refine ⟨?_, by norm_num [alpha], by norm_num [alpha]⟩
  · rw [div_lt_iff₀ hV]
    have hEq : (4 * hbar_v * c / (14 * ke2)) * (14 * ke2 / (4 * lE)) = hbar_v * c / lE := by
      field_simp [hke2.ne', hlE.ne']
    linarith

/-- Herbst–Salpeter floor `-6622.77 eV` per electron (`-92.719 keV` for `N = 14`). -/
theorem silicon_herbst_salpeter_bound :
    let mc2_eV : ℝ := me * cLight ^ 2 / eCharge
    let eta_hs : ℝ := π * 14 * alpha / 2
    let hs_eV : ℝ := -mc2_eV * (1 - Real.sqrt (1 - eta_hs ^ 2))
    (-6622.79 : ℝ) < hs_eV ∧ hs_eV < (-6622.76 : ℝ) ∧
      (-92.720 : ℝ) < 14 * hs_eV / 1000 ∧ 14 * hs_eV / 1000 < (-92.718 : ℝ) := by
  dsimp only
  have hmc2_lo : (510998.94 : ℝ) < me * cLight ^ 2 / eCharge := by norm_num [me, cLight, eCharge]
  have hmc2_hi : me * cLight ^ 2 / eCharge < (510998.96 : ℝ) := by norm_num [me, cLight, eCharge]
  have hpi_lo : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := pi_lt_d6
  have heta_lo : (0.1604771 : ℝ) < π * 14 * alpha / 2 := by dsimp only [alpha]; nlinarith only [hpi_lo]
  have heta_hi : π * 14 * alpha / 2 < (0.1604772 : ℝ) := by dsimp only [alpha]; nlinarith only [hpi_hi]
  have hsq_lo : (0.98703954 : ℝ) < Real.sqrt (1 - (π * 14 * alpha / 2) ^ 2) := by
    have hcmp : (0.98703954 : ℝ) ^ 2 < 1 - (0.1604772 : ℝ) ^ 2 := by norm_num
    have he2 : (π * 14 * alpha / 2) ^ 2 < (0.1604772 : ℝ) ^ 2 := by
      rw [sq_lt_sq, abs_of_nonneg (by positivity), abs_of_nonneg (by norm_num)]; exact heta_hi
    rw [Real.lt_sqrt (by norm_num)]; linarith only [hcmp, he2]
  have hsq_hi : Real.sqrt (1 - (π * 14 * alpha / 2) ^ 2) < (0.98703957 : ℝ) := by
    have hcmp : 1 - (0.1604771 : ℝ) ^ 2 < (0.98703957 : ℝ) ^ 2 := by norm_num
    have he2 : (0.1604771 : ℝ) ^ 2 < (π * 14 * alpha / 2) ^ 2 := by
      rw [sq_lt_sq, abs_of_nonneg (by norm_num), abs_of_nonneg (by positivity)]; exact heta_lo
    rw [Real.sqrt_lt' (by norm_num)]; linarith only [hcmp, he2]
  have hhs_lo : (-6622.79 : ℝ) <
      -(me * cLight ^ 2 / eCharge) * (1 - Real.sqrt (1 - (π * 14 * alpha / 2) ^ 2)) := by
    nlinarith only [hmc2_hi, hsq_lo]
  have hhs_hi : -(me * cLight ^ 2 / eCharge) *
      (1 - Real.sqrt (1 - (π * 14 * alpha / 2) ^ 2)) < (-6622.76 : ℝ) := by
    nlinarith only [hmc2_lo, hsq_hi]
  exact ⟨hhs_lo, hhs_hi, by linarith only [hhs_lo], by linarith only [hhs_hi]⟩

/-! ### Dirac `1s` of `²⁸Si¹³⁺` -/

noncomputable def siDiracBind (η : ℝ) (n : ℕ) (j : ℝ) : ℝ :=
  (me * η * cLight ^ 2 / eCharge) *
    (1 - 1 / Real.sqrt (1 + (14 * alpha / ((n : ℝ) - j - 1 / 2 +
      Real.sqrt ((j + 1 / 2) ^ 2 - (14 * alpha) ^ 2))) ^ 2))

theorem silicon_nist_i14_literal : nist_Si_I14 = 2673.178000 := by
  rfl

/-- `B_{1,1/2}^D = 2673.658 eV`, `0.480 eV` above `nist_Si_I14 = 2673.178000`, with the Bohr
radius `3.77991 pm`, nonrelativistic energy `-2666.66355 eV`, and the `²⁹Si` / `³⁰Si` shifts. -/
theorem silicon_ion_dirac_1s_brackets :
    let a_pm : ℝ := (a0 * 1e12 / 14) / siEta28
    let E1s_nr : ℝ := -196 * siRy28
    let iso29 : ℝ := 196 * (siRy29 - siRy28) * 1000
    let iso30 : ℝ := 196 * (siRy30 - siRy28) * 1000
    let B1s : ℝ := siDiracBind siEta28 1 (1 / 2)
    3.77990 < a_pm ∧ a_pm < 3.77992 ∧
      -2666.664 < E1s_nr ∧ E1s_nr < -2666.663 ∧
      1.804 < iso29 ∧ iso29 < 1.806 ∧
      3.484 < iso30 ∧ iso30 < 3.486 ∧
      2673.6581 < B1s ∧ B1s < 2673.6584 ∧
      0.4801 < B1s - 2673.178000 ∧ B1s - 2673.178000 < 0.4804 := by
  dsimp only
  have hmc2_lo : (510988.92 : ℝ) < me * siEta28 * cLight ^ 2 / eCharge := by
    norm_num [me, siEta28, siM28, siTotalBindEv, cLight, eCharge, uAmu]
  have hmc2_hi : me * siEta28 * cLight ^ 2 / eCharge < (510988.94 : ℝ) := by
    norm_num [me, siEta28, siM28, siTotalBindEv, cLight, eCharge, uAmu]
  have hza2_lo : (0.010437265 : ℝ) < (14 * alpha) ^ 2 := by norm_num [alpha]
  have hza2_hi : (14 * alpha) ^ 2 < (0.010437266 : ℝ) := by norm_num [alpha]
  have hg1_lo : (0.9947676786 : ℝ) < Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (14 * alpha) ^ 2) := by
    rw [lt_sqrt (by norm_num)]; linarith only [hza2_hi]
  have hg1_hi : Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (14 * alpha) ^ 2) < (0.9947676788 : ℝ) := by
    rw [sqrt_lt' (by norm_num)]; linarith only [hza2_lo]
  have h1s_id : siDiracBind siEta28 1 (1 / 2) =
      (me * siEta28 * cLight ^ 2 / eCharge) *
        (1 - Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (14 * alpha) ^ 2)) := by
    unfold siDiracBind
    set g1 := Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (14 * alpha) ^ 2)
    have hg1_pos : 0 < g1 := lt_trans (by norm_num) hg1_lo
    have hg1_sq : g1 ^ 2 = 1 - (14 * alpha) ^ 2 := by
      dsimp [g1]; rw [Real.sq_sqrt (by linarith only [hza2_hi])]; ring
    have hdenom : (1 : ℝ) - 1 / 2 - 1 / 2 + g1 = g1 := by ring
    have hrad : 1 + (14 * alpha / g1) ^ 2 = (1 / g1) ^ 2 := by
      field_simp [hg1_pos.ne']; linarith only [hg1_sq]
    have hsq : Real.sqrt (1 + (14 * alpha / g1) ^ 2) = 1 / g1 := by
      rw [hrad, Real.sqrt_sq (by positivity)]
    have hsimp : 1 / (1 / g1) = g1 := by field_simp [hg1_pos.ne']
    simp only [Nat.cast_one]; rw [hdenom, hsq, hsimp]
  have hB_lo : (2673.6581 : ℝ) < siDiracBind siEta28 1 (1 / 2) := by
    rw [h1s_id]; nlinarith only [hmc2_lo, hg1_hi]
  have hB_hi : siDiracBind siEta28 1 (1 / 2) < (2673.6584 : ℝ) := by
    rw [h1s_id]; nlinarith only [hmc2_hi, hg1_lo]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hB_lo, hB_hi, ?_, ?_⟩
  · norm_num [a0, hbar, me, cLight, alpha, siEta28, siM28, siTotalBindEv, eCharge, uAmu]
  · norm_num [a0, hbar, me, cLight, alpha, siEta28, siM28, siTotalBindEv, eCharge, uAmu]
  · norm_num [siRy28, rydberg, hartree, siEta28, siM28, siTotalBindEv, me, cLight, alpha, eCharge, uAmu]
  · norm_num [siRy28, rydberg, hartree, siEta28, siM28, siTotalBindEv, me, cLight, alpha, eCharge, uAmu]
  · norm_num [siRy29, siRy28, rydberg, hartree, siEta29, siEta28, siM29, siM28, siTotalBindEv,
      me, cLight, alpha, eCharge, uAmu]
  · norm_num [siRy29, siRy28, rydberg, hartree, siEta29, siEta28, siM29, siM28, siTotalBindEv,
      me, cLight, alpha, eCharge, uAmu]
  · norm_num [siRy30, siRy28, rydberg, hartree, siEta30, siEta28, siM30, siM28, siTotalBindEv,
      me, cLight, alpha, eCharge, uAmu]
  · norm_num [siRy30, siRy28, rydberg, hartree, siEta30, siEta28, siM30, siM28, siTotalBindEv,
      me, cLight, alpha, eCharge, uAmu]
  · linarith only [hB_lo]
  · linarith only [hB_hi]

/-! ### Recoil separation and the Curie sequence -/

theorem silicon_neutral_fifteen_body_cm_kinetic {M m : ℝ} (hM : 0 < M) (hm : 0 < m)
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

theorem silicon_anion_sixteen_body_cm_kinetic {M m : ℝ} (hM : 0 < M) (hm : 0 < m)
    (P : Fin 3 → ℝ) (p : Fin 15 → Fin 3 → ℝ) :
    Nat.choose 15 2 = 105 ∧
      (let Mtot := M + (15 : ℝ) * m
       let μ := m * M / (m + M)
       let pR : Fin 3 → ℝ := fun k => (M / Mtot) * P k - ∑ i : Fin 15, p i k
       let px : Fin 15 → Fin 3 → ℝ := fun i k => (m / Mtot) * P k + p i k
       (∑ k : Fin 3, pR k ^ 2) / (2 * M) +
         (∑ i : Fin 15, ∑ k : Fin 3, px i k ^ 2) / (2 * m) =
       (∑ k : Fin 3, P k ^ 2) / (2 * Mtot) +
         (∑ i : Fin 15, ∑ k : Fin 3, p i k ^ 2) / (2 * μ) +
         (∑ i : Fin 15, ∑ j : Fin 15, if i < j then ∑ k : Fin 3, p i k * p j k else 0) / M) := by
  exact ⟨by decide, by simpa using fluorine_n_body_cm_kinetic (N := 15) hM hm P p⟩

/-- Fourteen ground levels append a nonmagnetic `³P₀` after the `1/3` doublet, and `Si⁻` jumps to `15`. -/
theorem silicon_fourteen_stage_curie_sequence :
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
      (landeG 1 (1 / 2) (1 / 2)) ^ 2 * ((1 / 2 : ℚ) * (3 / 2)) = 1 / 3 ∧
      (0 : ℚ) = 0 ∧
      (landeG 0 (3 / 2) (3 / 2)) ^ 2 * ((3 / 2 : ℚ) * (5 / 2)) = 15 := by
  have h := aluminium_thirteen_stage_curie_sequence
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2,
    h.2.1, h.2.2.2.2.2.2.1⟩

end DoubleSpacetimeTheory
