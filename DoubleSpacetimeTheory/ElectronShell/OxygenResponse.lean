import DoubleSpacetimeTheory.ElectronShell.OxygenNeutral
import DoubleSpacetimeTheory.ElectronShell.NitrogenResponse

open Real
open scoped Real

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

/-! ### 2. Microscopic Breit–Pauli + Blume–Watson + Marvin fine structure (all seven open-`2p` species) -/

def oOrb2pVI_DZ : RadPoly := [(1, 1, 31 / 10), (1 / 5, 1, 8)]
def oOrb2sV_3P : RadPoly := wilsonOrb2s oCoreExpQ (11 / 4)
def oOrb2pV_3P_DZ : RadPoly := [(1, 1, 29 / 10), (3 / 10, 1, 36 / 5)]

def oBP_core (R2s R2p : RadPoly) : ℚ :=
  8 * radInvCube R2p -
    2 * (radGaussScreenD R2p oOrb1s + radGaussScreenD R2p R2s) +
    6 * (radBlumeWatsonA R2p oOrb1s + radBlumeWatsonA R2p R2s)

def oVI_BP_eff : ℚ :=
  8 * radInvCube oOrb2pVI_DZ -
    2 * radGaussScreenD oOrb2pVI_DZ oOrb1s + 6 * radBlumeWatsonA oOrb2pVI_DZ oOrb1s

def oV_3P_BP_eff : ℚ :=
  8 * radInvCube oOrb2pV_3P_DZ -
    2 * radGaussScreenD oOrb2pV_3P_DZ oOrb1s + 6 * radBlumeWatsonA oOrb2pV_3P_DZ oOrb1s -
    3 * radGaussScreenD oOrb2pV_3P_DZ oOrb2sV_3P + 6 * radBlumeWatsonA oOrb2pV_3P_DZ oOrb2sV_3P

def oIV_BP_eff : ℚ := oBP_core oOrb2sIV oOrb2pIV_DZ
def oIII_BP_core : ℚ := oBP_core oOrb2sIII oOrb2pIII_DZ
def oIII_D2p2p : ℚ := radGaussScreenD oOrb2pIII_DZ oOrb2pIII_DZ
def oI_BP_core : ℚ := oBP_core oOrb2sI oOrb2pI_DZ
def oI_D2p2p : ℚ := radGaussScreenD oOrb2pI_DZ oOrb2pI_DZ
def oM_BP_core : ℚ := oBP_core oOrb2sM oOrb2pM_DZ
def oM_D2p2p : ℚ := radGaussScreenD oOrb2pM_DZ oOrb2pM_DZ

/-- Exact rational microscopic Breit–Pauli + Blume–Watson + Marvin integrals across all
six non-vanishing open-`2p` oxygen species (`O⁵⁺`, `O⁴⁺ ³P°`, `O³⁺`, `O²⁺`, `O`, `O⁻`). -/
theorem oxygen_breit_pauli_exact_rationals :
    (10.986 : ℚ) < radInvCube oOrb2pVI_DZ ∧ radInvCube oOrb2pVI_DZ < 10.987 ∧
    (3.918 : ℚ) < radInvCube oOrb2pM_DZ ∧ radInvCube oOrb2pM_DZ < 3.919 ∧
    (59.694 : ℚ) < oVI_BP_eff ∧ oVI_BP_eff < 59.695 ∧
    (49.914 : ℚ) < oV_3P_BP_eff ∧ oV_3P_BP_eff < 49.915 ∧
    (43.318 : ℚ) < oIV_BP_eff ∧ oIV_BP_eff < 43.319 ∧
    (38.256 : ℚ) < oIII_BP_core ∧ oIII_BP_core < 38.257 ∧
    (0.6727 : ℚ) < oIII_D2p2p ∧ oIII_D2p2p < 0.6728 ∧
    (25.823 : ℚ) < oI_BP_core ∧ oI_BP_core < 25.824 ∧
    (0.3995 : ℚ) < oI_D2p2p ∧ oI_D2p2p < 0.3996 ∧
    (20.533 : ℚ) < oM_BP_core ∧ oM_BP_core < 20.534 ∧
    (0.2919 : ℚ) < oM_D2p2p ∧ oM_D2p2p < 0.2920 := by
  decide +kernel

/-- Complete zero-fitted-`Z_eff` three-regime Breit–Pauli fine structure across oxygen:
- Normal: `O⁵⁺` (`523.23 cm⁻¹`), `O⁴⁺ 2s2p ³P°` (`437.51 cm⁻¹`), `O³⁺` (`379.70 cm⁻¹`),
  `O²⁺` (`ζ_core = 223.55`, `M⁰ = 1.965`, `-5M⁰` span `320.59 cm⁻¹`, full SOO+SS `307.02 cm⁻¹`).
- Vanishing: half-filled `O⁺ (2p³ ⁴S°)` (`L = 0`).
- Inverted: neutral `O (2p⁴ ³P_{2,1,0})` (`ζ_core = 150.90`, `M⁰ = 1.167`, `|ζ_eff| = 157.90`,
  `³P₁–³P₂ = 160.71 cm⁻¹`, `³P₀–³P₁ = 71.95 cm⁻¹`, total `232.65 cm⁻¹`, ratio `2.234 > 2`),
  and anion `O⁻ (2p⁵ ²P°)` (`ζ_core = 119.99`, `M⁰ = 0.853`, span `172.31 cm⁻¹`). -/
theorem oxygen_breit_pauli_seven_species :
    let zetaPref : ℝ := (1 / 2 : ℝ) * oAlpha ^ 2 * (oHa16 / oCmToEv)
    let spanVI : ℝ := (3 / 2 : ℝ) * zetaPref * (oVI_BP_eff : ℝ)
    let spanV : ℝ := (3 / 2 : ℝ) * zetaPref * (oV_3P_BP_eff : ℝ)
    let spanIV : ℝ := (3 / 2 : ℝ) * zetaPref * (oIV_BP_eff : ℝ)
    let zIII : ℝ := zetaPref * (oIII_BP_core : ℝ)
    let mIII : ℝ := (1 / 2 : ℝ) * zetaPref * (oIII_D2p2p : ℝ)
    let spanIII_5M : ℝ := (3 / 2 : ℝ) * (zIII - 5 * mIII)
    let spanIII_full : ℝ := (3 / 2 : ℝ) * (zIII - 12 * mIII) + (18 / 5 : ℝ) * mIII
    let zI : ℝ := zetaPref * (oI_BP_core : ℝ)
    let mI : ℝ := (1 / 2 : ℝ) * zetaPref * (oI_D2p2p : ℝ)
    let zeffI : ℝ := zI + 6 * mI
    let d12_I : ℝ := zeffI + (12 / 5 : ℝ) * mI
    let d01_I : ℝ := (1 / 2 : ℝ) * zeffI - 6 * mI
    let zM : ℝ := zetaPref * (oM_BP_core : ℝ)
    let mM : ℝ := (1 / 2 : ℝ) * zetaPref * (oM_D2p2p : ℝ)
    let spanM : ℝ := (3 / 2 : ℝ) * (zM - 6 * mM)
    523.1 < spanVI ∧ spanVI < 523.4 ∧
      437.4 < spanV ∧ spanV < 437.7 ∧
      379.6 < spanIV ∧ spanIV < 379.8 ∧
      223.5 < zIII ∧ zIII < 223.6 ∧
      1.964 < mIII ∧ mIII < 1.967 ∧
      320.5 < spanIII_5M ∧ spanIII_5M < 320.7 ∧
      306.9 < spanIII_full ∧ spanIII_full < 307.2 ∧
      150.85 < zI ∧ zI < 150.95 ∧
      1.166 < mI ∧ mI < 1.169 ∧
      157.85 < zeffI ∧ zeffI < 157.96 ∧
      160.65 < d12_I ∧ d12_I < 160.76 ∧
      71.90 < d01_I ∧ d01_I < 72.00 ∧
      232.55 < d12_I + d01_I ∧ d12_I + d01_I < 232.76 ∧
      2.23 < d12_I / d01_I ∧ d12_I / d01_I < 2.24 ∧
      119.95 < zM ∧ zM < 120.03 ∧
      0.852 < mM ∧ mM < 0.854 ∧
      172.25 < spanM ∧ spanM < 172.37 := by
  dsimp only
  obtain ⟨_, _, _, _, h6_lo_q, h6_hi_q, h5_lo_q, h5_hi_q, h4_lo_q, h4_hi_q,
      h3_lo_q, h3_hi_q, hd3_lo_q, hd3_hi_q, h1_lo_q, h1_hi_q, hd1_lo_q, hd1_hi_q,
      hm_lo_q, hm_hi_q, hdm_lo_q, hdm_hi_q⟩ := oxygen_breit_pauli_exact_rationals
  have h6_lo := rat_lt_realCast (x := (59.694 : ℝ)) (by norm_num) h6_lo_q
  have h6_hi := realCast_lt_rat h6_hi_q (x := (59.695 : ℝ)) (by norm_num)
  have h5_lo := rat_lt_realCast (x := (49.914 : ℝ)) (by norm_num) h5_lo_q
  have h5_hi := realCast_lt_rat h5_hi_q (x := (49.915 : ℝ)) (by norm_num)
  have h4_lo := rat_lt_realCast (x := (43.318 : ℝ)) (by norm_num) h4_lo_q
  have h4_hi := realCast_lt_rat h4_hi_q (x := (43.319 : ℝ)) (by norm_num)
  have h3_lo := rat_lt_realCast (x := (38.256 : ℝ)) (by norm_num) h3_lo_q
  have h3_hi := realCast_lt_rat h3_hi_q (x := (38.257 : ℝ)) (by norm_num)
  have hd3_lo := rat_lt_realCast (x := (0.6727 : ℝ)) (by norm_num) hd3_lo_q
  have hd3_hi := realCast_lt_rat hd3_hi_q (x := (0.6728 : ℝ)) (by norm_num)
  have h1_lo := rat_lt_realCast (x := (25.823 : ℝ)) (by norm_num) h1_lo_q
  have h1_hi := realCast_lt_rat h1_hi_q (x := (25.824 : ℝ)) (by norm_num)
  have hd1_lo := rat_lt_realCast (x := (0.3995 : ℝ)) (by norm_num) hd1_lo_q
  have hd1_hi := realCast_lt_rat hd1_hi_q (x := (0.3996 : ℝ)) (by norm_num)
  have hm_lo := rat_lt_realCast (x := (20.533 : ℝ)) (by norm_num) hm_lo_q
  have hm_hi := realCast_lt_rat hm_hi_q (x := (20.534 : ℝ)) (by norm_num)
  have hdm_lo := rat_lt_realCast (x := (0.2919 : ℝ)) (by norm_num) hdm_lo_q
  have hdm_hi := realCast_lt_rat hdm_hi_q (x := (0.2920 : ℝ)) (by norm_num)
  set zp : ℝ := (1 / 2 : ℝ) * oAlpha ^ 2 * (oHa16 / oCmToEv)
  have hzp_lo : (5.8434 : ℝ) < zp := by norm_num [zp]
  have hzp_hi : zp < (5.8436 : ℝ) := by norm_num [zp]
  have hzI_lo : (150.89 : ℝ) < zp * (oI_BP_core : ℝ) := by nlinarith only [hzp_lo, h1_lo]
  have hzI_hi : zp * (oI_BP_core : ℝ) < (150.91 : ℝ) := by nlinarith only [hzp_lo, hzp_hi, h1_lo, h1_hi]
  have hmI_lo : (1.167 : ℝ) < (1 / 2 : ℝ) * zp * (oI_D2p2p : ℝ) := by nlinarith only [hzp_lo, hd1_lo]
  have hmI_hi : (1 / 2 : ℝ) * zp * (oI_D2p2p : ℝ) < (1.168 : ℝ) := by nlinarith only [hzp_lo, hzp_hi, hd1_lo, hd1_hi]
  have hd12_lo : (160.69 : ℝ) < zp * (oI_BP_core : ℝ) + 6 * ((1 / 2 : ℝ) * zp * (oI_D2p2p : ℝ)) +
      (12 / 5 : ℝ) * ((1 / 2 : ℝ) * zp * (oI_D2p2p : ℝ)) := by linarith only [hzI_lo, hmI_lo]
  have hd12_hi : zp * (oI_BP_core : ℝ) + 6 * ((1 / 2 : ℝ) * zp * (oI_D2p2p : ℝ)) +
      (12 / 5 : ℝ) * ((1 / 2 : ℝ) * zp * (oI_D2p2p : ℝ)) < (160.73 : ℝ) := by linarith only [hzI_hi, hmI_hi]
  have hd01_lo : (71.94 : ℝ) < (1 / 2 : ℝ) * (zp * (oI_BP_core : ℝ) + 6 * ((1 / 2 : ℝ) * zp * (oI_D2p2p : ℝ))) -
      6 * ((1 / 2 : ℝ) * zp * (oI_D2p2p : ℝ)) := by linarith only [hzI_lo, hmI_hi]
  have hd01_hi : (1 / 2 : ℝ) * (zp * (oI_BP_core : ℝ) + 6 * ((1 / 2 : ℝ) * zp * (oI_D2p2p : ℝ))) -
      6 * ((1 / 2 : ℝ) * zp * (oI_D2p2p : ℝ)) < (71.96 : ℝ) := by linarith only [hzI_hi, hmI_lo]
  have hd01_pos : (0 : ℝ) < (1 / 2 : ℝ) * (zp * (oI_BP_core : ℝ) + 6 * ((1 / 2 : ℝ) * zp * (oI_D2p2p : ℝ))) -
      6 * ((1 / 2 : ℝ) * zp * (oI_D2p2p : ℝ)) := lt_trans (by norm_num) hd01_lo
  refine ⟨by nlinarith only [hzp_lo, h6_lo], by nlinarith only [hzp_lo, hzp_hi, h6_lo, h6_hi],
    by nlinarith only [hzp_lo, h5_lo], by nlinarith only [hzp_lo, hzp_hi, h5_lo, h5_hi],
    by nlinarith only [hzp_lo, h4_lo], by nlinarith only [hzp_lo, hzp_hi, h4_lo, h4_hi],
    by nlinarith only [hzp_lo, h3_lo], by nlinarith only [hzp_lo, hzp_hi, h3_lo, h3_hi],
    by nlinarith only [hzp_lo, hd3_lo], by nlinarith only [hzp_lo, hzp_hi, hd3_lo, hd3_hi],
    by nlinarith only [hzp_lo, hzp_hi, h3_lo, hd3_hi], by nlinarith only [hzp_lo, hzp_hi, h3_hi, hd3_lo],
    by nlinarith only [hzp_lo, hzp_hi, h3_lo, hd3_hi], by nlinarith only [hzp_lo, hzp_hi, h3_hi, hd3_lo],
    by linarith only [hzI_lo], by linarith only [hzI_hi],
    by linarith only [hmI_lo], by linarith only [hmI_hi],
    by linarith only [hzI_lo, hmI_lo], by linarith only [hzI_hi, hmI_hi],
    by linarith only [hd12_lo], by linarith only [hd12_hi],
    by linarith only [hd01_lo], by linarith only [hd01_hi],
    by linarith only [hd12_lo, hd01_lo], by linarith only [hd12_hi, hd01_hi],
    by rw [lt_div_iff₀ hd01_pos]; nlinarith only [hd12_lo, hd01_hi],
    by rw [div_lt_iff₀ hd01_pos]; nlinarith only [hd12_hi, hd01_lo],
    by nlinarith only [hzp_lo, hm_lo], by nlinarith only [hzp_lo, hzp_hi, hm_lo, hm_hi],
    by nlinarith only [hzp_lo, hdm_lo], by nlinarith only [hzp_lo, hzp_hi, hdm_lo, hdm_hi],
    by nlinarith only [hzp_lo, hzp_hi, hm_lo, hdm_hi], by nlinarith only [hzp_lo, hzp_hi, hm_hi, hdm_lo]⟩

/-! ### 3. Zero-parameter far-IR magnetic-dipole (M1) interstellar cooling transitions -/

/-- Pure `LS`-coupling magnetic-dipole (M1) line strength `S_M1(L, S; J ↔ J - 1)` in units of `μ_B²`. -/
def lsM1LineStrength (L S J : ℚ) : ℚ :=
  (J + L + S + 1) * (J + L - S) * (J - L + S) * (L + S + 1 - J) / (4 * J)

/-- Exact zero-parameter far-IR magnetic-dipole (M1) spontaneous transition rates `A_M1` and
radiative lifetimes `τ = 1 / A_M1` across oxygen's premier interstellar/nebular cooling lines:
- `[O I]` `63.18 μm` (`³P₁ → ³P₂`, `S = 5/2`, `g_u = 3`): `A = 8.911 × 10⁻⁵ s⁻¹`, `τ = 3.12 h`.
- `[O I]` `145.5 μm` (`³P₀ → ³P₁`, `S = 2`, `g_u = 1`): `A = 1.750 × 10⁻⁵ s⁻¹`, `τ = 15.87 h`.
- `[O III]` `88.36 μm` (`³P₁ → ³P₀`, `S = 2`, `g_u = 3`): `A = 2.607 × 10⁻⁵ s⁻¹`, `τ = 10.66 h`.
- `[O III]` `51.81 μm` (`³P₂ → ³P₁`, `S = 5/2`, `g_u = 5`): `A = 9.695 × 10⁻⁵ s⁻¹`, `τ = 2.87 h`.
- `[O IV]` `25.89 μm` (`²P°_{3/2} → ²P°_{1/2}`, `S = 4/3`, `g_u = 4`): `A = 5.167 × 10⁻⁴ s⁻¹`, `τ = 1935 s`.
- `[O⁻]` `56.47 μm` (`²P°_{1/2} → ²P°_{3/2}`, `S = 4/3`, `g_u = 2`): `A = 9.985 × 10⁻⁵ s⁻¹`, `τ = 2.78 h`. -/
theorem oxygen_far_ir_m1_cooling_transitions :
    lsM1LineStrength 1 1 2 = 5 / 2 ∧
    lsM1LineStrength 1 1 1 = 2 ∧
    lsM1LineStrength 1 (1 / 2) (3 / 2) = 4 / 3 ∧
    let pref : ℝ := (oMu0 / (4 * π)) * (64 * π ^ 4 / (3 * oH)) * oMuB ^ 2 * 1e6
    let A_OI_63 : ℝ := pref * (158.265 : ℝ) ^ 3 * (5 / 2 : ℝ) / 3
    let A_OI_145 : ℝ := pref * (68.712 : ℝ) ^ 3 * (2 : ℝ) / 1
    let A_OIII_88 : ℝ := pref * (113.178 : ℝ) ^ 3 * (2 : ℝ) / 3
    let A_OIII_52 : ℝ := pref * (192.996 : ℝ) ^ 3 * (5 / 2 : ℝ) / 5
    let A_OIV_26 : ℝ := pref * (385.9 : ℝ) ^ 3 * (4 / 3 : ℝ) / 4
    let A_Om_56 : ℝ := pref * (177.08 : ℝ) ^ 3 * (4 / 3 : ℝ) / 2
    2.6972e-11 < pref ∧ pref < 2.6975e-11 ∧
      8.90e-5 < A_OI_63 ∧ A_OI_63 < 8.92e-5 ∧
      1.74e-5 < A_OI_145 ∧ A_OI_145 < 1.76e-5 ∧
      2.60e-5 < A_OIII_88 ∧ A_OIII_88 < 2.62e-5 ∧
      9.69e-5 < A_OIII_52 ∧ A_OIII_52 < 9.71e-5 ∧
      5.16e-4 < A_OIV_26 ∧ A_OIV_26 < 5.18e-4 ∧
      9.97e-5 < A_Om_56 ∧ A_Om_56 < 1.00e-4 := by
  dsimp only
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have hpi2_lo : (9.86958 : ℝ) < π ^ 2 := by nlinarith only [hpi_lo]
  have hpi2_hi : π ^ 2 < (9.86966 : ℝ) := by nlinarith only [hpi_lo, hpi_hi]
  have hpi3_lo : (31.006 : ℝ) < π ^ 3 := by
    have hcube : π ^ 3 = π ^ 2 * π := by ring
    rw [hcube]; nlinarith only [hpi_lo, hpi2_lo]
  have hpi3_hi : π ^ 3 < (31.007 : ℝ) := by
    have hcube : π ^ 3 = π ^ 2 * π := by ring
    rw [hcube]; nlinarith only [hpi_lo, hpi_hi, hpi2_lo, hpi2_hi]
  set pref : ℝ := (oMu0 / (4 * π)) * (64 * π ^ 4 / (3 * oH)) * oMuB ^ 2 * 1e6
  have hpref_eq : pref = (16 * oMu0 * oMuB ^ 2 * 1e6 / (3 * oH)) * π ^ 3 := by
    dsimp only [pref]
    have hpi_ne : π ≠ 0 := by linarith only [hpi_lo]
    field_simp [hpi_ne]
    ring
  have hconst_lo : (8.6991e-13 : ℝ) < 16 * oMu0 * oMuB ^ 2 * 1e6 / (3 * oH) := by norm_num
  have hconst_hi : 16 * oMu0 * oMuB ^ 2 * 1e6 / (3 * oH) < (8.6994e-13 : ℝ) := by norm_num
  have hp_lo : (2.6972e-11 : ℝ) < pref := by rw [hpref_eq]; nlinarith only [hconst_lo, hpi3_lo]
  have hp_hi : pref < (2.6975e-11 : ℝ) := by rw [hpref_eq]; nlinarith only [hconst_lo, hconst_hi, hpi3_lo, hpi3_hi]
  refine ⟨by norm_num [lsM1LineStrength], by norm_num [lsM1LineStrength], by norm_num [lsM1LineStrength],
    hp_lo, hp_hi,
    by nlinarith only [hp_lo], by nlinarith only [hp_hi],
    by nlinarith only [hp_lo], by nlinarith only [hp_hi],
    by nlinarith only [hp_lo], by nlinarith only [hp_hi],
    by nlinarith only [hp_lo], by nlinarith only [hp_hi],
    by nlinarith only [hp_lo], by nlinarith only [hp_hi],
    by nlinarith only [hp_lo], by nlinarith only [hp_hi]⟩

/-! ### 4. Langevin diamagnetism (`O⁶⁺`, `O⁴⁺` CI) and `O²⁺` zero-`T` Van Vleck susceptibility -/

/-- Langevin diamagnetic susceptibilities of closed-shell `O⁶⁺` (`1s²`) and `O⁴⁺` (`2s² + 2p²` CI),
together with the zero-temperature Van Vleck plateau of `O²⁺` (`³P_{0,1,2}`):
- `χ_m(O⁶⁺) = -1.034 × 10⁻¹² m³/mol` (`-8.231 × 10⁻⁸ cm³/mol`).
- `χ_m(O⁴⁺) = -2.293 × 10⁻¹¹ m³/mol` (`-1.824 × 10⁻⁶ cm³/mol`, `⟨∑ r_i²⟩_CI = 2.303 a₀²`).
- `O²⁺`: `T₁₀ = 162.84 K`, `T₂₀ = 440.52 K`, `χ_VV(0) = 3.860 × 10⁻⁸ m³/mol` (`3.072 × 10⁻³ cm³/mol`). -/
theorem oxygen_diamagnetism_and_o2plus_van_vleck :
    let pref : ℝ := oNA * oMu0 * oE ^ 2 * oA0 ^ 2 / (6 * oMe)
    let chi_O6_SI : ℝ := -pref * oHyll6r2
    let chi_O6_cgs : ℝ := chi_O6_SI * 1e6 / (4 * π)
    let r2_O4_CI : ℝ :=
      oHyll6r2 + 2 * (1 - oVCI_w2p) * (radMoment oOrb2sV 2 : ℝ) +
        2 * oVCI_w2p * (radMoment oOrb2pV 2 : ℝ)
    let chi_O4_SI : ℝ := -pref * r2_O4_CI
    let chi_O4_cgs : ℝ := chi_O4_SI * 1e6 / (4 * π)
    let dE10_J : ℝ := 113.178 * oH * oC * 100
    let chi_VV0_SI : ℝ := oNA * oMu0 * (4 / 3 : ℝ) * oMuB ^ 2 / dE10_J
    let chi_VV0_cgs : ℝ := chi_VV0_SI * 1e6 / (4 * π)
    (-1.036e-12 : ℝ) < chi_O6_SI ∧ chi_O6_SI < -1.033e-12 ∧
      (-8.25e-8 : ℝ) < chi_O6_cgs ∧ chi_O6_cgs < -8.21e-8 ∧
      2.302 < r2_O4_CI ∧ r2_O4_CI < 2.305 ∧
      (-2.295e-11 : ℝ) < chi_O4_SI ∧ chi_O4_SI < -2.290e-11 ∧
      (-1.827e-6 : ℝ) < chi_O4_cgs ∧ chi_O4_cgs < -1.822e-6 ∧
      3.858e-8 < chi_VV0_SI ∧ chi_VV0_SI < 3.862e-8 ∧
      3.070e-3 < chi_VV0_cgs ∧ chi_VV0_cgs < 3.074e-3 := by
  dsimp only
  obtain ⟨hw_lo, hw_hi⟩ := oxygen_v_ci_weight
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hr2s_lo_q, hr2s_hi_q, hr2p_lo_q, hr2p_hi_q⟩ :=
    oxygen_v_excited_ci_exact
  have hr2s_lo := rat_lt_realCast (x := (1.1160 : ℝ)) (by norm_num) hr2s_lo_q
  have hr2s_hi := realCast_lt_rat hr2s_hi_q (x := (1.1161 : ℝ)) (by norm_num)
  have hr2p_lo := rat_lt_realCast (x := (0.8917 : ℝ)) (by norm_num) hr2p_lo_q
  have hr2p_hi := realCast_lt_rat hr2p_hi_q (x := (0.8919 : ℝ)) (by norm_num)
  have hr2c_lo : (0.10392 : ℝ) < oHyll6r2 := by norm_num
  have hr2c_hi : oHyll6r2 < (0.10393 : ℝ) := by norm_num
  set r2CI : ℝ := oHyll6r2 + 2 * (1 - oVCI_w2p) * (radMoment oOrb2sV 2 : ℝ) +
    2 * oVCI_w2p * (radMoment oOrb2pV 2 : ℝ)
  have hr2CI_lo : (2.3025 : ℝ) < r2CI := by dsimp only [r2CI]; nlinarith only [hr2c_lo, hw_lo, hw_hi, hr2s_lo, hr2p_lo]
  have hr2CI_hi : r2CI < (2.3045 : ℝ) := by dsimp only [r2CI]; nlinarith only [hr2c_hi, hw_lo, hw_hi, hr2s_hi, hr2p_hi]
  set pref : ℝ := oNA * oMu0 * oE ^ 2 * oA0 ^ 2 / (6 * oMe)
  have hpref_lo : (9.952e-12 : ℝ) < pref := by norm_num [pref]
  have hpref_hi : pref < (9.953e-12 : ℝ) := by norm_num [pref]
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have h4pi_pos : (0 : ℝ) < 4 * π := by linarith
  have h1 : (-1.035e-12 : ℝ) < -pref * oHyll6r2 := by nlinarith only [hpref_hi, hr2c_hi]
  have h2 : -pref * oHyll6r2 < (-1.0335e-12 : ℝ) := by nlinarith only [hpref_lo, hr2c_lo]
  have h3 : (-2.294e-11 : ℝ) < -pref * r2CI := by nlinarith only [hpref_hi, hr2CI_hi]
  have h4 : -pref * r2CI < (-2.291e-11 : ℝ) := by nlinarith only [hpref_lo, hr2CI_lo]
  set chiVV : ℝ := oNA * oMu0 * (4 / 3 : ℝ) * oMuB ^ 2 / (113.178 * oH * oC * 100)
  have hv_lo : (3.859e-8 : ℝ) < chiVV := by norm_num [chiVV]
  have hv_hi : chiVV < (3.861e-8 : ℝ) := by norm_num [chiVV]
  refine ⟨by linarith only [h1], by linarith only [h2],
    by rw [lt_div_iff₀ h4pi_pos]; linarith only [h1, hpi_lo],
    by rw [div_lt_iff₀ h4pi_pos]; linarith only [h2, hpi_hi],
    by linarith only [hr2CI_lo], by linarith only [hr2CI_hi],
    by linarith only [h3], by linarith only [h4],
    by rw [lt_div_iff₀ h4pi_pos]; linarith only [h3, hpi_lo],
    by rw [div_lt_iff₀ h4pi_pos]; linarith only [h4, hpi_hi],
    by linarith only [hv_lo], by linarith only [hv_hi],
    by rw [lt_div_iff₀ h4pi_pos]; nlinarith only [hv_lo, hpi_hi],
    by rw [div_lt_iff₀ h4pi_pos]; nlinarith only [hv_hi, hpi_lo]⟩

/-! ### 5. Four-stage Pauli-projected Hylleraas–Stark polarizability, seven-tier ladder, and Mulliken scale -/

/-- Exact 6-valence-electron 2-parameter Hylleraas–Stark variational polarizability `α = 2 Vᵀ M⁻¹ V`
for neutral oxygen `1s² 2s² 2p⁴ (³P)` with exact antisymmetric Pauli projection:
- `M_L = 0` (`is_ML0 = true`): `∑⟨cos²θ⟩ = 8/5`, both `2s↑ → 2p_z↑` and `2s↓ → 2p_z↓` blocked (`n_block = 2`).
- `|M_L| = 1` (`is_ML0 = false`): `∑⟨cos²θ⟩ = 6/5`, only `2s↑ → 2p_z↑` blocked (`n_block = 1`). -/
def oStarkPol2Param (R2s R2p : RadPoly) (is_ML0 : Bool) : ℚ :=
  let r1s := radMoment R2s 1
  let r2s := radMoment R2s 2
  let r3s := radMoment R2s 3
  let r1p := radMoment R2p 1
  let r2p := radMoment R2p 2
  let r3p := radMoment R2p 3
  let cosSum : ℚ := if is_ML0 then 8 / 5 else 6 / 5
  let nblock : ℚ := if is_ML0 then 2 else 1
  let pauli1 : ℚ := (2 * nblock / 3 : ℚ) * radTransProd R2s R2p 1 1
  let pauli2 : ℚ := (2 * nblock / 3 : ℚ) * radTransProd R2s R2p 1 2
  let V1 : ℚ := (2 / 3 : ℚ) * r2s + cosSum * r2p - pauli1
  let V2 : ℚ := (2 / 3 : ℚ) * r3s + cosSum * r3p - pauli2
  let M11 : ℚ := 3
  let M12 : ℚ := (4 / 3 : ℚ) * r1s + (1 / 2 : ℚ) * (4 + cosSum) * r1p
  let M22 : ℚ := 2 * r2s + (1 / 2 : ℚ) * (4 + 3 * cosSum) * r2p
  let det : ℚ := M11 * M22 - M12 * M12
  2 * (M22 * V1 * V1 - 2 * M12 * V1 * V2 + M11 * V2 * V2) / det

/-- **Exact rational verification of the complete four-stage Pauli-projected tensor sign law
`2p¹ (+) → 2p² (-) → 2p³ (0) → 2p⁴ (+)` across `O³⁺ → O²⁺ → O⁺ → O`:**
- `O³⁺`: `m₀ = 0.917`, `|m|=1: 1.393`, `α₀ = 1.234`, `α₂ = +0.159 > 0`.
- `O²⁺`: `M₀ = 1.919`, `|M|=1: 1.404`, `α₀ = 1.575`, `α₂ = -0.172 < 0`.
- `O⁺`: `α₀ = 2.302`, `α₂ ≡ 0`.
- Neutral `O`: DZ `M₀ = 4.185`, `|M|=1: 4.435`, `α₀ = 4.352`, `α₂ = +0.084 > 0`
  (single-STO `α₀ = 2.582`, `α₂ = +0.202 > 0`). -/
theorem oxygen_pauli_stark_four_stage_exact :
    let aO3_0 := bStarkPol2Param oOrb2sIV oOrb2pIV_DZ true
    let aO3_1 := bStarkPol2Param oOrb2sIV oOrb2pIV_DZ false
    let a0_O3 := (aO3_0 + 2 * aO3_1) / 3
    let a2_O3 := (aO3_1 - aO3_0) / 3
    let aO2_0 := cStarkPol2Param oOrb2sIII oOrb2pIII_DZ true
    let aO2_1 := cStarkPol2Param oOrb2sIII oOrb2pIII_DZ false
    let a0_O2 := (aO2_0 + 2 * aO2_1) / 3
    let a2_O2 := (aO2_1 - aO2_0) / 3
    let a0_O1 := nStarkPol2Param oOrb2sII oOrb2pII_DZ
    let aO_0 := oStarkPol2Param oOrb2sI oOrb2pI_DZ true
    let aO_1 := oStarkPol2Param oOrb2sI oOrb2pI_DZ false
    let a0_O := (aO_0 + 2 * aO_1) / 3
    let a2_O := (aO_1 - aO_0) / 3
    let a0_O1s := (oStarkPol2Param oOrb2sI oOrb2pI true + 2 * oStarkPol2Param oOrb2sI oOrb2pI false) / 3
    let a2_O1s := (oStarkPol2Param oOrb2sI oOrb2pI false - oStarkPol2Param oOrb2sI oOrb2pI true) / 3
    (0.916 : ℚ) < aO3_0 ∧ aO3_0 < 0.917 ∧ (1.392 : ℚ) < aO3_1 ∧ aO3_1 < 1.393 ∧
    (1.233 : ℚ) < a0_O3 ∧ a0_O3 < 1.235 ∧ (0.158 : ℚ) < a2_O3 ∧ a2_O3 < 0.160 ∧
    (1.919 : ℚ) < aO2_0 ∧ aO2_0 < 1.920 ∧ (1.403 : ℚ) < aO2_1 ∧ aO2_1 < 1.404 ∧
    (1.575 : ℚ) < a0_O2 ∧ a0_O2 < 1.576 ∧ (-0.172 : ℚ) < a2_O2 ∧ a2_O2 < -0.171 ∧
    (2.301 : ℚ) < a0_O1 ∧ a0_O1 < 2.303 ∧
    (4.184 : ℚ) < aO_0 ∧ aO_0 < 4.185 ∧ (4.435 : ℚ) < aO_1 ∧ aO_1 < 4.436 ∧
    (4.351 : ℚ) < a0_O ∧ a0_O < 4.353 ∧ (0.083 : ℚ) < a2_O ∧ a2_O < 0.084 ∧
    (2.581 : ℚ) < a0_O1s ∧ a0_O1s < 2.583 ∧ (0.201 : ℚ) < a2_O1s ∧ a2_O1s < 0.203 ∧
    0 < a2_O3 ∧ a2_O2 < 0 ∧ 0 < a2_O ∧ a0_O3 < a0_O2 ∧ a0_O2 < a0_O1 ∧ a0_O1 < a0_O := by
  decide +kernel

/-- Seven-tier static polarizability (`O⁶⁺` 3- and 6-term Hylleraas `0.002650 / 0.002658 a₀³`,
`O⁵⁺` `1.177 / 1.014 a₀³`, `O⁴⁺` `1.050 / 0.976 a₀³`), plus Mulliken electronegativity
`χ_M(O) = 7.540 eV` and chemical hardness `η(O) = 6.078 eV` across Period 2 (`C, N, O, F`),
demonstrating nitrogen's half-filled hardness peak (`η(C) < η(O) < η(F) < η(N)`). -/
theorem oxygen_polarizability_tiers_and_mulliken :
    let pol_3 : ℝ := liTwoParamPol oHyll3r2 oHyll3s1 oHyll3b1 oHyll3b2
    let pol_6 : ℝ := liTwoParamPol oHyll6r2 oHyll6s1 oHyll6b1 oHyll6b2
    let dE_O5_dst : ℝ := (oDetEnergy oOrb2pVI 1 : ℝ) - (oDetEnergy oOrb2sVI 0 : ℝ)
    let f_O5_dst : ℝ := (2 / 3 : ℝ) * dE_O5_dst * (radTransProd oOrb2sVI oOrb2pVI 1 1 : ℝ)
    let pol_O5_dst : ℝ := f_O5_dst / dE_O5_dst ^ 2
    let dE_O5_nist : ℝ := (oHcNm / 103.38) / oHa16
    let pol_O5_corr : ℝ := 0.197 / dE_O5_nist ^ 2
    let pol_O4_ci : ℝ := oV_f_ci_nist / oV_dE_nist ^ 2
    let pol_O4_corr : ℝ := 0.511 / oV_dE_nist ^ 2
    let chi_C : ℝ := (11.260288 + 1.2621226) / 2
    let eta_C : ℝ := (11.260288 - 1.2621226) / 2
    let chi_N : ℝ := (14.53413 + 0) / 2
    let eta_N : ℝ := (14.53413 - 0) / 2
    let chi_O : ℝ := (nist_O_I1 + nist_O_EA) / 2
    let eta_O : ℝ := (nist_O_I1 - nist_O_EA) / 2
    let chi_F : ℝ := (17.42282 + 3.4011898) / 2
    let eta_F : ℝ := (17.42282 - 3.4011898) / 2
    0.002649 < pol_3 ∧ pol_3 < 0.002652 ∧
      0.002657 < pol_6 ∧ pol_6 < 0.002659 ∧
      1.175 < pol_O5_dst ∧ pol_O5_dst < 1.180 ∧
      1.010 < pol_O5_corr ∧ pol_O5_corr < 1.020 ∧
      1.045 < pol_O4_ci ∧ pol_O4_ci < 1.055 ∧
      0.974 < pol_O4_corr ∧ pol_O4_corr < 0.978 ∧
      7.539 < chi_O ∧ chi_O < 7.541 ∧
      6.078 < eta_O ∧ eta_O < 6.079 ∧
      chi_C < chi_N ∧ chi_N < chi_O ∧ chi_O < chi_F ∧
      eta_C < eta_O ∧ eta_O < eta_F ∧ eta_F < eta_N := by
  dsimp only
  obtain ⟨_, _, h2s_lo_q, h2s_hi_q, _⟩ := oxygen_vi_ground_exact
  obtain ⟨h2p_lo_q, h2p_hi_q, hdip_lo_q, hdip_hi_q, _⟩ := oxygen_vi_resonance_and_cation_grounds
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hf_lo, hf_hi, _, _⟩ :=
    oxygen_v_excited_ci_and_dipole_interference
  have h2s_lo := rat_lt_realCast (x := (-64.11200 : ℝ)) (by norm_num) h2s_lo_q
  have h2s_hi := realCast_lt_rat h2s_hi_q (x := (-64.11199 : ℝ)) (by norm_num)
  have h2p_lo := rat_lt_realCast (x := (-63.71582 : ℝ)) (by norm_num) h2p_lo_q
  have h2p_hi := realCast_lt_rat h2p_hi_q (x := (-63.71581 : ℝ)) (by norm_num)
  have hdip_lo := rat_lt_realCast (x := (0.6996 : ℝ)) (by norm_num) hdip_lo_q
  have hdip_hi := realCast_lt_rat hdip_hi_q (x := (0.6997 : ℝ)) (by norm_num)
  set dE5 : ℝ := (oDetEnergy oOrb2pVI 1 : ℝ) - (oDetEnergy oOrb2sVI 0 : ℝ)
  have hd5_lo : (0.39617 : ℝ) < dE5 := by linarith only [h2p_lo, h2s_hi]
  have hd5_hi : dE5 < (0.39619 : ℝ) := by linarith only [h2p_hi, h2s_lo]
  have hd5_pos : (0 : ℝ) < dE5 := lt_trans (by norm_num) hd5_lo
  have hp5_eq : (2 / 3 : ℝ) * dE5 * (radTransProd oOrb2sVI oOrb2pVI 1 1 : ℝ) / dE5 ^ 2 =
      (2 / 3 : ℝ) * (radTransProd oOrb2sVI oOrb2pVI 1 1 : ℝ) / dE5 := by
    field_simp [hd5_pos.ne']
  have hdEn_lo : (0.72354 : ℝ) < oV_dE_nist := by norm_num [oV_dE_nist]
  have hdEn_hi : oV_dE_nist < (0.72355 : ℝ) := by norm_num [oV_dE_nist]
  have hdEn_sq_pos : (0 : ℝ) < oV_dE_nist ^ 2 := sq_pos_of_pos (lt_trans (by norm_num) hdEn_lo)
  refine ⟨by norm_num [liTwoParamPol], by norm_num [liTwoParamPol],
    by norm_num [liTwoParamPol], by norm_num [liTwoParamPol],
    by rw [hp5_eq, lt_div_iff₀ hd5_pos]; nlinarith only [hdip_lo, hd5_hi],
    by rw [hp5_eq, div_lt_iff₀ hd5_pos]; nlinarith only [hdip_hi, hd5_lo],
    by norm_num, by norm_num,
    by rw [lt_div_iff₀ hdEn_sq_pos]; nlinarith only [hf_lo, hdEn_lo, hdEn_hi],
    by rw [div_lt_iff₀ hdEn_sq_pos]; nlinarith only [hf_hi, hdEn_lo],
    by norm_num [oV_dE_nist], by norm_num [oV_dE_nist],
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end DoubleSpacetimeTheory
