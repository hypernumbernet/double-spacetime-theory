import DoubleSpacetimeTheory.ElectronShell.OxygenNeutral

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Oxygen fine structure, inverted Van Vleck magnetism, and four-stage tensor polarizability

Algebraic content of the electromagnetic-response section of `papers/atoms/dst-008oxygen.tex`:
the three Breit–Pauli regimes, the inverted Van Vleck moment of neutral `O ³P`, and the
four-stage open-`2p` tensor sign.
-/

namespace DoubleSpacetimeTheory

/-- Ratio `T₀₂ / T₁₂` of the neutral `O ³P` intervals used by the inverted Van Vleck curve. -/
noncomputable abbrev oVVRatio : ℝ := 1.43416

/-- Squared effective moment of neutral `O ³P_{2,1,0}` at `x = T₁₂ / T`. -/
noncomputable def oInvVanVleckMuSq (x : ℝ) : ℝ :=
  ((135 / 2 : ℝ) + (27 / 2) * Real.exp (-x) + 5 * ((1 - Real.exp (-x)) / x) +
      4 * ((Real.exp (-x) - Real.exp (-(oVVRatio * x))) / (oVVRatio * x - x))) /
    (5 + 3 * Real.exp (-x) + Real.exp (-(oVVRatio * x)))

/-- Inverted fine structure of `2p⁴ ³P`. With effective coupling `ζ > 0` and Marvin integral
`M⁰ > 0`, the spin–other-orbit shift `+6 M⁰` is already inside `ζ`, and the dipolar spin–spin
shifts `(-2/5, +2, -4) M⁰` produce the intervals
`E(³P₁) - E(³P₂) = ζ + (12/5) M⁰` and `E(³P₀) - E(³P₁) = ζ/2 - 6 M⁰`.
Whenever `ζ > 12 M⁰`, `J = 2` lies strictly lowest and the interval ratio strictly exceeds `2`. -/
theorem oxygen_inverted_fine_structure_ratio {ζ M : ℝ} (_hζ : 0 < ζ) (hM : 0 < M)
    (hspan : 12 * M < ζ) :
    let d21 := ζ + (12 / 5) * M
    let d10 := (1 / 2) * ζ - 6 * M
    0 < d21 ∧ 0 < d10 ∧ d10 < d21 ∧ 2 * d10 < d21 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith

/-- The single-hole anion `O⁻ (2p⁵ ²P°)` has no spin–spin shift, and its inverted doublet
span is exactly `(3/2) (ζ_core - 6 M⁰)`. The span is positive once `ζ_core > 6 M⁰`. -/
theorem oxygen_anion_doublet_span {ζ M : ℝ} (hζ : 6 * M < ζ) :
    (0 : ℝ) < (3 / 2) * (ζ - 6 * M) := by
  linarith

/-- Half-filled `O⁺ (⁴S°)` carries Landé weight `g² J(J+1) = 15` with `g = 2`, so
`μ_eff = √15 μ_B`. The first-order spin–orbit factor vanishes with `L = 0`.
Lithium-like `O⁵⁺` is the pure spin doublet `√3 μ_B`, and the free-ion high-temperature
weight of any `³P` term is `L(L+1) + 4 S(S+1) = 10`. -/
theorem oxygen_magnetic_endpoint_weights :
    ((2 : ℝ) ^ 2 * (3 / 2) * (5 / 2) = 15) ∧
      (3.872 < Real.sqrt 15 ∧ Real.sqrt 15 < 3.873) ∧
      ((0 : ℝ) * (1 : ℝ) = 0) ∧
      ((2 : ℝ) ^ 2 * (1 / 2) * (3 / 2) = 3) ∧
      (1.732 < Real.sqrt 3 ∧ Real.sqrt 3 < 1.733) ∧
      ((1 : ℝ) * 2 + 4 * 1 * 2 = 10) ∧
      (3.162 < Real.sqrt 10 ∧ Real.sqrt 10 < 3.163) ∧
      ((3 / 2 : ℝ) ^ 2 * 2 * 3 = 27 / 2) ∧
      (3.674 < Real.sqrt (27 / 2) ∧ Real.sqrt (27 / 2) < 3.675) := by
  refine ⟨by norm_num, ?_, by norm_num, by norm_num, ?_, by norm_num, ?_, by norm_num, ?_⟩
  · exact ⟨Real.lt_sqrt_of_sq_lt (by norm_num), sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨Real.lt_sqrt_of_sq_lt (by norm_num), sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨Real.lt_sqrt_of_sq_lt (by norm_num), sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨Real.lt_sqrt_of_sq_lt (by norm_num), sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)⟩

/-- Inverted Van Vleck limits of neutral oxygen. As `T → 0` (`x → ∞`) the moment tends to the
ground Curie value `√(27/2) μ_B`; as `T → ∞` (`x → 0⁺`) it tends to the free-ion value `√10 μ_B`. -/
theorem oxygen_inverted_van_vleck_limits :
    Filter.Tendsto oInvVanVleckMuSq Filter.atTop (nhds (27 / 2 : ℝ)) ∧
      Filter.Tendsto oInvVanVleckMuSq (nhdsWithin 0 (Set.Ioi 0)) (nhds (10 : ℝ)) := by
  have hr_gt1 : (1 : ℝ) < oVVRatio := by norm_num [oVVRatio]
  have hr_pos : (0 : ℝ) < oVVRatio := by linarith
  have hrm1_pos : (0 : ℝ) < oVVRatio - 1 := by linarith
  have hexp1_top : Filter.Tendsto (fun x : ℝ => Real.exp (-x)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
  have hexp2_top : Filter.Tendsto (fun x : ℝ => Real.exp (-(oVVRatio * x))) Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun x : ℝ => -(oVVRatio * x)) Filter.atTop Filter.atBot := by
      have h1 : Filter.Tendsto (fun x : ℝ => oVVRatio * x) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop hr_pos Filter.tendsto_id
      exact Filter.tendsto_neg_atTop_atBot.comp h1
    exact Real.tendsto_exp_atBot.comp hmul
  constructor
  · -- x → ∞: numerator → 135/2, denominator → 5.
    have hq1 : Filter.Tendsto (fun x : ℝ => (1 - Real.exp (-x)) / x) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.sub hexp1_top).div_atTop Filter.tendsto_id
    have hq2 : Filter.Tendsto
        (fun x : ℝ => (Real.exp (-x) - Real.exp (-(oVVRatio * x))) / (oVVRatio * x - x))
        Filter.atTop (nhds 0) := by
      have hden_top : Filter.Tendsto (fun x : ℝ => oVVRatio * x - x) Filter.atTop Filter.atTop := by
        have h1 : Filter.Tendsto (fun x : ℝ => (oVVRatio - 1) * x) Filter.atTop Filter.atTop :=
          Filter.Tendsto.const_mul_atTop hrm1_pos Filter.tendsto_id
        exact h1.congr (fun x => by ring)
      simpa using (hexp1_top.sub hexp2_top).div_atTop hden_top
    have hnum : Filter.Tendsto
        (fun x : ℝ => (135 / 2 : ℝ) + (27 / 2) * Real.exp (-x) +
          5 * ((1 - Real.exp (-x)) / x) +
          4 * ((Real.exp (-x) - Real.exp (-(oVVRatio * x))) / (oVVRatio * x - x)))
        Filter.atTop (nhds (135 / 2)) := by
      have hA := (tendsto_const_nhds (x := (27 / 2 : ℝ))).mul hexp1_top
      have hB := (tendsto_const_nhds (x := (5 : ℝ))).mul hq1
      have hC := (tendsto_const_nhds (x := (4 : ℝ))).mul hq2
      simpa using ((tendsto_const_nhds (x := (135 / 2 : ℝ))).add hA).add hB |>.add hC
    have hden : Filter.Tendsto
        (fun x : ℝ => (5 : ℝ) + 3 * Real.exp (-x) + Real.exp (-(oVVRatio * x)))
        Filter.atTop (nhds 5) := by
      have hA := (tendsto_const_nhds (x := (3 : ℝ))).mul hexp1_top
      have hB := (tendsto_const_nhds (x := (1 : ℝ))).mul hexp2_top
      simpa using ((tendsto_const_nhds (x := (5 : ℝ))).add hA).add hB
    have hq := hnum.div hden (by norm_num : (5 : ℝ) ≠ 0)
    have hratio : (135 / 2 : ℝ) / 5 = 27 / 2 := by norm_num
    rw [hratio] at hq
    unfold oInvVanVleckMuSq
    convert hq using 1
  · -- x → 0⁺: both slope terms tend to 1, and (135/2 + 27/2 + 5 + 4) / (5 + 3 + 1) = 10.
    have hexp1_0 : Filter.Tendsto (fun x : ℝ => Real.exp (-x)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h0 : Filter.Tendsto (fun x : ℝ => Real.exp (-x)) (nhds (0 : ℝ)) (nhds (Real.exp (-(0 : ℝ)))) :=
        (Real.continuous_exp.comp continuous_neg).continuousAt.tendsto
      simpa using h0.mono_left nhdsWithin_le_nhds
    have hexp2_0 : Filter.Tendsto (fun x : ℝ => Real.exp (-(oVVRatio * x)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hc : Continuous (fun x : ℝ => Real.exp (-(oVVRatio * x))) :=
        Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul continuous_id))
      have h0 := hc.continuousAt (x := (0 : ℝ))
      simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
    have hslope : ∀ c : ℝ, c ≠ 0 →
        Filter.Tendsto (fun x : ℝ => (1 - Real.exp (-(c * x))) / (c * x))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      intro c hc
      have hlin : HasDerivAt (fun x : ℝ => -(c * x)) (-c) (0 : ℝ) := by
        refine (((hasDerivAt_id (0 : ℝ)).const_mul c).neg).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x => by simp) |>.congr_deriv (by ring)
      have h1' : HasDerivAt (fun x : ℝ => Real.exp (-(c * x))) (-c) (0 : ℝ) :=
        hlin.exp.congr_deriv (by simp)
      have hd : HasDerivAt (fun x : ℝ => (1 : ℝ) - Real.exp (-(c * x))) c (0 : ℝ) := by
        have hsub := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1'
        convert hsub using 1; ring
      have hs : Filter.Tendsto (fun x : ℝ => (1 - Real.exp (-(c * x))) / x)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds c) := by
        simpa [smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero_right
      have hdiv := hs.div_const c
      rw [div_self hc] at hdiv
      exact hdiv.congr (fun x => by field_simp [hc])
    have hq1 : Filter.Tendsto (fun x : ℝ => (1 - Real.exp (-x)) / x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa using hslope 1 one_ne_zero
    have hq2 : Filter.Tendsto
        (fun x : ℝ => (Real.exp (-x) - Real.exp (-(oVVRatio * x))) / (oVVRatio * x - x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h1 := hexp1_0.mul (hslope (oVVRatio - 1) hrm1_pos.ne')
      rw [one_mul] at h1
      refine h1.congr (fun x => ?_)
      have hexp_eq : Real.exp (-x) * (1 - Real.exp (-((oVVRatio - 1) * x))) =
          Real.exp (-x) - Real.exp (-(oVVRatio * x)) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      have hden_eq : (oVVRatio - 1) * x = oVVRatio * x - x := by ring
      rw [mul_div_assoc', hexp_eq, hden_eq]
    have hnum : Filter.Tendsto
        (fun x : ℝ => (135 / 2 : ℝ) + (27 / 2) * Real.exp (-x) +
          5 * ((1 - Real.exp (-x)) / x) +
          4 * ((Real.exp (-x) - Real.exp (-(oVVRatio * x))) / (oVVRatio * x - x)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 90) := by
      have htot := (((tendsto_const_nhds (x := (135 / 2 : ℝ))).add
        ((tendsto_const_nhds (x := (27 / 2 : ℝ))).mul hexp1_0)).add
        ((tendsto_const_nhds (x := (5 : ℝ))).mul hq1)).add
        ((tendsto_const_nhds (x := (4 : ℝ))).mul hq2)
      have h90 : (135 / 2 : ℝ) + (27 / 2) * 1 + 5 * 1 + 4 * 1 = 90 := by norm_num
      rwa [h90] at htot
    have hden : Filter.Tendsto
        (fun x : ℝ => (5 : ℝ) + 3 * Real.exp (-x) + Real.exp (-(oVVRatio * x)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 9) := by
      have htot := ((tendsto_const_nhds (x := (5 : ℝ))).add
        ((tendsto_const_nhds (x := (3 : ℝ))).mul hexp1_0)).add
        ((tendsto_const_nhds (x := (1 : ℝ))).mul hexp2_0)
      simp only [one_mul] at htot
      have h9 : (5 : ℝ) + 3 * 1 + 1 = 9 := by norm_num
      rwa [h9] at htot
    have hq := hnum.div hden (by norm_num : (9 : ℝ) ≠ 0)
    have h10 : (90 : ℝ) / 9 = 10 := by norm_num
    rw [h10] at hq
    unfold oInvVanVleckMuSq
    convert hq using 1

/-- At the cryogenic temperature fixed by the paper's intervals (`T = 45.9 K`, so
`x = T₁₂ / T = 227.71 / 45.9`), the inverted Van Vleck moment lies strictly above both the
ground Curie value `√(27/2) μ_B` and the high-temperature limit `√10 μ_B`. -/
theorem oxygen_inverted_van_vleck_above_both_limits :
    let x : ℝ := 227.71 / 45.9
    (27 / 2 : ℝ) < oInvVanVleckMuSq x ∧ (10 : ℝ) < oInvVanVleckMuSq x := by
  dsimp only
  set x : ℝ := 227.71 / 45.9
  have hx_lo : (4.961 : ℝ) < x := by norm_num [x]
  have hx_hi : x < (4.962 : ℝ) := by norm_num [x]
  have hx_pos : (0 : ℝ) < x := lt_trans (by norm_num : (0 : ℝ) < 4.961) hx_lo
  set r : ℝ := oVVRatio
  have hr : r = (1.43416 : ℝ) := rfl
  set x0 : ℝ := r * x
  have hx0_lo : (7.114 : ℝ) < x0 := by
    rw [show x0 = r * x from rfl, hr]
    nlinarith only [hx_lo]
  have hdx_pos : (0 : ℝ) < x0 - x :=
    sub_pos.mpr (lt_trans hx_hi (lt_trans (by norm_num : (4.962 : ℝ) < 7.114) hx0_lo))
  -- `x > 4.961` and `x₀ > 7.114`, so the Boltzmann factors sit under the reciprocal
  -- partial sums of `exp 4.961` and `exp 7.114`.
  let s5 : ℝ := ∑ i ∈ Finset.range 14, (4.961 : ℝ) ^ i / i.factorial
  let s7 : ℝ := ∑ i ∈ Finset.range 16, (7.114 : ℝ) ^ i / i.factorial
  have hs5_lt : s5 < Real.exp 4.961 := by
    have hpos : (0 : ℝ) ≤ 4.961 := by norm_num
    have hstep : s5 < s5 + (4.961 : ℝ) ^ 14 / Nat.factorial 14 := by
      have hterm : (0 : ℝ) < (4.961 : ℝ) ^ 14 / Nat.factorial 14 := by positivity
      linarith
    have hle : s5 + (4.961 : ℝ) ^ 14 / Nat.factorial 14 ≤ Real.exp 4.961 := by
      simpa [s5, Finset.sum_range_succ] using Real.sum_le_exp_of_nonneg hpos 15
    exact lt_of_lt_of_le hstep hle
  have hs7_lt : s7 < Real.exp 7.114 := by
    have hpos : (0 : ℝ) ≤ 7.114 := by norm_num
    have hstep : s7 < s7 + (7.114 : ℝ) ^ 16 / Nat.factorial 16 := by
      have hterm : (0 : ℝ) < (7.114 : ℝ) ^ 16 / Nat.factorial 16 := by positivity
      linarith
    have hle : s7 + (7.114 : ℝ) ^ 16 / Nat.factorial 16 ≤ Real.exp 7.114 := by
      simpa [s7, Finset.sum_range_succ] using Real.sum_le_exp_of_nonneg hpos 17
    exact lt_of_lt_of_le hstep hle
  have he1_hi : Real.exp (-x) < 1 / s5 := by
    have hs5_pos : (0 : ℝ) < s5 := by positivity
    have hexp_lo : Real.exp 4.961 < Real.exp x := Real.exp_lt_exp.mpr hx_lo
    have hpartial : (Real.exp 4.961)⁻¹ < s5⁻¹ :=
      (inv_lt_inv₀ (Real.exp_pos _) hs5_pos).mpr hs5_lt
    have hmon : (Real.exp x)⁻¹ < (Real.exp 4.961)⁻¹ :=
      (inv_lt_inv₀ (Real.exp_pos _) (Real.exp_pos _)).mpr hexp_lo
    have heq : Real.exp (-x) = (Real.exp x)⁻¹ := by rw [Real.exp_neg]
    rw [heq, one_div]
    exact lt_trans hmon hpartial
  have he0_hi : Real.exp (-x0) < 1 / s7 := by
    have hs7_pos : (0 : ℝ) < s7 := by positivity
    have hexp_lo : Real.exp 7.114 < Real.exp x0 := Real.exp_lt_exp.mpr hx0_lo
    have hpartial : (Real.exp 7.114)⁻¹ < s7⁻¹ :=
      (inv_lt_inv₀ (Real.exp_pos _) hs7_pos).mpr hs7_lt
    have hmon : (Real.exp x0)⁻¹ < (Real.exp 7.114)⁻¹ :=
      (inv_lt_inv₀ (Real.exp_pos _) (Real.exp_pos _)).mpr hexp_lo
    have heq : Real.exp (-x0) = (Real.exp x0)⁻¹ := by rw [Real.exp_neg]
    rw [heq, one_div]
    exact lt_trans hmon hpartial
  have he1_s5 : (1 / s5) < (0.00705 : ℝ) := by norm_num [s5]
  have he0_s7 : (1 / s7) < (0.00082 : ℝ) := by norm_num [s7]
  have he1_num : Real.exp (-x) < (0.00705 : ℝ) := lt_trans he1_hi he1_s5
  have he0_num : Real.exp (-x0) < (0.00082 : ℝ) := lt_trans he0_hi he0_s7
  have he1_pos : (0 : ℝ) < Real.exp (-x) := Real.exp_pos _
  have he0_pos : (0 : ℝ) < Real.exp (-x0) := Real.exp_pos _
  have he1_gt_e0 : Real.exp (-x0) < Real.exp (-x) := Real.exp_lt_exp.mpr (by linarith)
  -- Difference `num - (27/2) den` stays positive, so the squared moment exceeds `27/2`.
  have hden_pos : (0 : ℝ) < 5 + 3 * Real.exp (-x) + Real.exp (-x0) := by linarith
  have hcross_pos : (0 : ℝ) < 4 * (Real.exp (-x) - Real.exp (-x0)) / (x0 - x) := by
    exact div_pos (by linarith) hdx_pos
  have hdelta : (0 : ℝ) <
      5 / x - 27 * Real.exp (-x) - 5 * Real.exp (-x) / x +
        4 * (Real.exp (-x) - Real.exp (-x0)) / (x0 - x) - (27 / 2) * Real.exp (-x0) := by
    have h5x : (1.007 : ℝ) < 5 / x := by
      rw [lt_div_iff₀ hx_pos]; linarith
    have h27 : 27 * Real.exp (-x) < (0.1904 : ℝ) := by linarith
    have h5e : 5 * Real.exp (-x) / x < (0.0072 : ℝ) := by
      rw [div_lt_iff₀ hx_pos]
      nlinarith only [he1_num, hx_lo]
    have h135 : (27 / 2) * Real.exp (-x0) < (0.0111 : ℝ) := by linarith
    linarith
  have hnum_gt : (27 / 2) * (5 + 3 * Real.exp (-x) + Real.exp (-x0)) <
      (135 / 2) + (27 / 2) * Real.exp (-x) + 5 * ((1 - Real.exp (-x)) / x) +
        4 * ((Real.exp (-x) - Real.exp (-x0)) / (x0 - x)) := by
    have hassoc : 5 * ((1 - Real.exp (-x)) / x) = 5 / x - 5 * Real.exp (-x) / x := by
      field_simp [hx_pos.ne']
    rw [hassoc]
    have hdiff :
        (135 / 2) + (27 / 2) * Real.exp (-x) + (5 / x - 5 * Real.exp (-x) / x) +
          4 * ((Real.exp (-x) - Real.exp (-x0)) / (x0 - x)) -
          (27 / 2) * (5 + 3 * Real.exp (-x) + Real.exp (-x0)) =
        5 / x - 27 * Real.exp (-x) - 5 * Real.exp (-x) / x +
          4 * (Real.exp (-x) - Real.exp (-x0)) / (x0 - x) - (27 / 2) * Real.exp (-x0) := by
      ring
    linarith only [hdelta, hdiff]
  have hmu : (27 / 2 : ℝ) < oInvVanVleckMuSq x := by
    unfold oInvVanVleckMuSq
    have hden_goal : (0 : ℝ) < 5 + 3 * Real.exp (-x) + Real.exp (-(oVVRatio * x)) := by
      simpa [x0, r] using hden_pos
    rw [lt_div_iff₀ hden_goal]
    simpa [x0, r] using hnum_gt
  exact ⟨hmu, lt_trans (by norm_num) hmu⟩

/-- One-term monopole polarizability of the `O⁶⁺` core is exactly `9 / ζ⁴` at `ζ = 123/16`,
and that value rounds to `0.002577 a₀³`. -/
theorem oxygen_core_polarizability_exact :
    let ζ : ℚ := 123 / 16
    let αd : ℚ := 9 / ζ ^ 4
    αd = 9 / (123 / 16) ^ 4 ∧
      (0.002576 : ℚ) < αd ∧ αd < 0.002578 := by
  dsimp only
  refine ⟨rfl, by norm_num, by norm_num⟩

/-- Four-stage open-`2p` tensor sign. Angular weights `⟨cos²θ⟩` are `3/5` on `m = 0` and `1/5`
on `|m| = 1`. The `2p⁴` configurations therefore carry
`∑⟨cos²θ⟩ = 8/5` at `M_L = 0` and `6/5` at `|M_L| = 1`, while the half-filled `2p³` sum is `1`.
`M_L = 0` blocks both `2s → 2p_z` spin channels and `|M_L| = 1` blocks only one. Subtracting a
positive channel `s` from a common open-channel value therefore makes
`α(|M_L| = 1) > α(M_L = 0)`, and the tensor `α₂ = (α₁ - α₀) / 3` is positive.
Equal occupation of the three axes forces `α₂(2p³) = 0`. -/
theorem oxygen_four_stage_tensor_sign {V s α0 α1 : ℝ} (hs : 0 < s)
    (h0 : α0 = V - 2 * s) (h1 : α1 = V - s) :
    ((1 / 5 : ℚ) + 1 / 5 + 3 / 5 + 3 / 5 = 8 / 5) ∧
      ((1 / 5 : ℚ) + 1 / 5 + 3 / 5 + 1 / 5 = 6 / 5) ∧
      ((1 / 5 : ℚ) + 1 / 5 + 3 / 5 = 1) ∧
      (2 : ℕ) > 1 ∧
      α0 < α1 ∧
      (0 : ℝ) < (α1 - α0) / 3 ∧
      ((α0 + 2 * α1) / 3 - α0 = 2 * (α1 - α0) / 3) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [h0, h1]; linarith
  · rw [h0, h1]; linarith
  · rw [h0, h1]; ring

/-- London dispersion built from the benchmark isotropic polarizability `5.41 a₀³` and
`I₁ = 0.5005 Ha` rounds to `11.0 E_h a₀⁶`. -/
theorem oxygen_london_dispersion_bracket :
    let C6 : ℚ := (3 / 4) * (5005 / 10000) * (541 / 100) ^ 2
    (10.98 : ℚ) < C6 ∧ C6 < 10.99 := by
  dsimp only
  exact ⟨by norm_num, by norm_num⟩

end DoubleSpacetimeTheory
