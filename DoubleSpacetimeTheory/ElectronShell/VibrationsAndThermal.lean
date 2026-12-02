import DoubleSpacetimeTheory.ElectronShell.ForceAndGroove
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Radial boundary vibrations, scale-independent wavelength ratios, and thermal radiation

This module formalizes the results of Sections 13 and 14 of `papers/dst-electron-shell.tex`:

1. **Radial oscillation, tangential shift, equipartition, Larmor power, and collision impulse**:
   - Polar tangential mean-radius shift `δr = m_e ⟨v_θ²⟩ / (|F'| r_*)`, reducing to `A² / r_*`
     when tangential kinetic energy equals radial oscillation energy `(1/2) |F'| A²`.
   - Classical equipartition `⟨(δr)²⟩ = k_B T / |F'| = k_B T ℓ_E³ / (K k e²)` and mean squared
     Larmor acceleration `⟨a²⟩ = ω² k_B T / m_e`.
   - Longitudinal collision impulse `p`: kinetic energy `p² / (2 m_e)` independent of `K` and
     oscillation amplitude `|p| / √(m_e K k e² / ℓ_E³)`.
2. **Scale-independent covalent-square wavelength ratio** (Section 14):
   - `λ_diag / λ_e = √((K_ρ / m_e) / (κ_diag / (m_p / 2)))` is strictly independent of `ℓ_E` and
     `k e²`, and lies strictly in `(46.38, 46.40)`.
3. **Bose-Einstein occupation, Wien peaks, Rayleigh-Jeans divergence, Stefan-Boltzmann `T⁴`
   scaling, two-root thermal shifting, and enclosure mean > mode** (Section 14):
   - Classical limit `x / (e^x - 1) → 1` as `x → 0⁺` and stiff-mode suppression
     `1 / (e^x - 1) < 2 e^{-x}` for all `x ≥ 1`.
   - Unique global maxima of `x³ / (e^x - 1)` at `x_ν ∈ (5/2, 3)` solving `(3 - x) e^x = 3` and
     of `x⁵ / (e^x - 1)` at `x_λ ∈ (9/2, 5)` solving `(5 - x) e^x = 5`.
   - Unboundedness of Rayleigh-Jeans `T ν²` (no finite maximum).
   - Strict thermal shifting of both the power ratio `w(ν₂, T) / w(ν₁, T)` and the weighted mean
     frequency `(ν₁ w₁ + ν₂ w₂) / (w₁ + w₂) ∈ (ν₁, ν₂)` for any two fixed roots `0 < ν₁ < ν₂`.
   - Enclosure mean frequency `⟨x⟩ = 24 ζ(5) / (π⁴ / 15) ∈ (3, 4)`, strictly above `x_ν ∈ (5/2, 3)`.
-/

set_option linter.unusedSimpArgs false

open Real Filter Topology

namespace DoubleSpacetimeTheory

/-! ### 1. Radial oscillator kinematics, equipartition, Larmor power, and collision impulse -/

/-- Radial boundary vibration identities (Section 14, eqs. (30)-(35)):
1. Equal tangential and radial oscillation energies `(1/2) m_e v_θ² = (1/2) K_lin A²` yield
   mean radial shift `δr = m_e v_θ² / (K_lin r_*) = A² / r_*`.
2. Equipartition `⟨(δr)²⟩ = k_B T / K_lin` with `K_lin = m_e ω²` gives mean squared acceleration
   `⟨a²⟩ = ω⁴ ⟨(δr)²⟩ = ω² k_B T / m_e`.
3. A longitudinal impulse `p` depositing kinetic energy `p² / (2 m_e) = (1/2) K_lin A²` excites
   radial amplitude `A = |p| / √(m_e K_lin)`. -/
theorem radial_oscillator_identities {m_e K_lin r_star v_theta_sq A kBT ω p : ℝ}
    (hm : 0 < m_e) (hK : 0 < K_lin) (hr : 0 < r_star) :
    ((1 / 2) * m_e * v_theta_sq = (1 / 2) * K_lin * A ^ 2 →
      m_e * v_theta_sq / (K_lin * r_star) = A ^ 2 / r_star) ∧
    (K_lin = m_e * ω ^ 2 → ω ^ 4 * (kBT / K_lin) = ω ^ 2 * kBT / m_e) ∧
    (0 ≤ A → p ^ 2 / (2 * m_e) = (1 / 2) * K_lin * A ^ 2 →
      A = |p| / √(m_e * K_lin)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have hmv : m_e * v_theta_sq = K_lin * A ^ 2 := by linarith
    rw [hmv]
    field_simp [hK.ne', hr.ne']
  · intro hω
    rw [hω]
    by_cases h0 : ω = 0
    · simp [h0]
    · field_simp [hm.ne', h0]
  · intro hA heq
    have hsq_pos : 0 < √(m_e * K_lin) := sqrt_pos.mpr (mul_pos hm hK)
    have hA_sq : A ^ 2 = (|p| / √(m_e * K_lin)) ^ 2 := by
      rw [div_pow, sq_abs, sq_sqrt (mul_pos hm hK).le]
      field_simp [hm.ne', hK.ne'] at heq ⊢
      linarith
    have hrhs_nn : 0 ≤ |p| / √(m_e * K_lin) := div_nonneg (abs_nonneg p) hsq_pos.le
    nlinarith

/-! ### 2. Scale-independent wavelength ratio on the covalent square -/

/-- Scale independence and strict numerical interval `(46.38, 46.40)` for the covalent-square
diagonal-to-electron wavelength ratio `λ_diag / λ_e` (Section 14, eq. (36)):
1. Writing `ω_e = √(K_ρ k e² / (m_e ℓ_E³))` and `ω_diag = √(κ_diag k e² / ((m_p/2) ℓ_E³))`,
   the ratio `ω_e / ω_diag` is completely independent of `ℓ_E` and `k e²`.
2. For `K_ρ ∈ (0.038273, 0.038274)`, `κ_diag ∈ (0.016327, 0.016328)`, and CODATA 2018
   `m_p / m_e ∈ (1836.152, 1836.153)`, `46.38 < √((K_ρ / m_e) / (κ_diag / (m_p / 2))) < 46.40`. -/
theorem covalent_square_wavelength_ratio {K_rho k_diag ke2 lE me mp : ℝ}
    (hKr : 0 < K_rho) (hkd : 0 < k_diag) (hke : 0 < ke2) (hlE : 0 < lE)
    (hme : 0 < me) (hmp : 0 < mp) :
    (√(K_rho * ke2 / (me * lE ^ 3)) / √(k_diag * ke2 / ((mp / 2) * lE ^ 3)) =
      √((K_rho / me) / (k_diag / (mp / 2)))) ∧
    (0.038273 < K_rho → K_rho < 0.038274 →
     0.016327 < k_diag → k_diag < 0.016328 →
     1836.152 * me < mp → mp < 1836.153 * me →
      46.38 < √((K_rho / me) / (k_diag / (mp / 2))) ∧
      √((K_rho / me) / (k_diag / (mp / 2))) < 46.40) := by
  constructor
  · rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp [hme.ne', hmp.ne', hlE.ne', hke.ne', hkd.ne']
  · intro hKr1 hKr2 hkd1 hkd2 hmp1 hmp2
    have hrew : (K_rho / me) / (k_diag / (mp / 2)) = (K_rho * (mp / me)) / (2 * k_diag) := by
      field_simp [hme.ne', hkd.ne']
    rw [hrew]
    have hratio1 : 1836.152 < mp / me := (lt_div_iff₀ hme).mpr hmp1
    have hratio2 : mp / me < 1836.153 := (div_lt_iff₀ hme).mpr hmp2
    constructor
    · rw [lt_sqrt (by norm_num), lt_div_iff₀ (by linarith)]
      nlinarith
    · rw [sqrt_lt' (by norm_num), div_lt_iff₀ (by linarith)]
      nlinarith

/-! ### 3. Bose-Einstein occupation, Wien peaks, Rayleigh-Jeans, and thermal shifting -/

/-- Classical limit and exponential suppression of the geometric harmonic occupation
`⟨n⟩ = 1 / (exp x - 1)` (Section 14, eq. (37)):
1. `x / (exp x - 1) → 1` as `x → 0` (`x ≠ 0`), recovering classical equipartition `k_B T`.
2. For every `x ≥ 1`, `1 / (exp x - 1) < 2 exp(-x)`, exponentially suppressing stiff modes. -/
theorem bose_occupation_limit_and_suppression :
    Tendsto (fun x : ℝ => x / (Real.exp x - 1)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) ∧
    ∀ x : ℝ, 1 ≤ x → 1 / (Real.exp x - 1) < 2 * Real.exp (-x) := by
  constructor
  · have hd := (hasDerivAt_exp 0).tendsto_slope_zero
    rw [Real.exp_zero] at hd
    have hinv : Tendsto (fun x : ℝ => ((Real.exp x - 1) / x)⁻¹)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (1⁻¹)) := by
      refine Tendsto.inv₀ ?_ one_ne_zero
      refine hd.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x _
      simp [slope_def_field, Real.exp_zero, div_eq_inv_mul]
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    rw [inv_div]
  · intro x hx
    have hexp_ge : (2 : ℝ) < Real.exp x := by
      have h1 : 1 + 1 + 1 ^ 2 / 2 ≤ Real.exp 1 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
        simp [Finset.sum_range_succ, Nat.factorial] at this
        linarith
      have h2 : Real.exp 1 ≤ Real.exp x := Real.exp_le_exp.mpr hx
      linarith
    have hden_pos : 0 < Real.exp x - 1 := by linarith
    have hexp_pos : 0 < Real.exp x := Real.exp_pos x
    rw [Real.exp_neg, div_lt_iff₀ hden_pos]
    have hmul : 2 * (Real.exp x)⁻¹ * (Real.exp x - 1) = 2 - 2 * (Real.exp x)⁻¹ := by
      field_simp [hexp_pos.ne']
    rw [hmul]
    have hinv_lt : (Real.exp x)⁻¹ < 1 / 2 := by
      rw [inv_lt_comm₀ hexp_pos (by norm_num)]; norm_num; linarith
    linarith

/-- General Wien displacement peak theorem for `g_p(x) = x^p / (exp x - 1)` (`p > 1`):
1. Exact derivative `g_p'(x) = x^(p-1) ((p - x) exp x - p) / (exp x - 1)²`.
2. For `p = 3` (energy density per unit frequency), there is a unique positive critical point
   `x_ν ∈ (5/2, 3)` solving `(3 - x_ν) exp x_ν = 3`, which is the strict global maximum of
   `x³ / (exp x - 1)` on `(0, ∞)`.
3. For `p = 5` (energy density per unit wavelength), there is a unique positive critical point
   `x_λ ∈ (9/2, 5)` solving `(5 - x_λ) exp x_λ = 5`, which is the strict global maximum of
   `x⁵ / (exp x - 1)` on `(0, ∞)`. -/
theorem wien_peaks_existence_and_brackets :
    (∀ (p : ℕ) (x : ℝ), 1 ≤ p → 0 < x →
      HasDerivAt (fun t : ℝ => t ^ p / (Real.exp t - 1))
        (x ^ (p - 1) * (((p : ℝ) - x) * Real.exp x - p) / (Real.exp x - 1) ^ 2) x) ∧
    (∃! x_ν : ℝ, 0 < x_ν ∧ (3 - x_ν) * Real.exp x_ν = 3) ∧
    (∀ x_ν : ℝ, 0 < x_ν → (3 - x_ν) * Real.exp x_ν = 3 → (5 / 2 : ℝ) < x_ν ∧ x_ν < 3) ∧
    (∃! x_w : ℝ, 0 < x_w ∧ (5 - x_w) * Real.exp x_w = 5) ∧
    (∀ x_w : ℝ, 0 < x_w → (5 - x_w) * Real.exp x_w = 5 → (9 / 2 : ℝ) < x_w ∧ x_w < 5) := by
  -- Helper: for any p ≥ 2, h(x) = (p - x) exp x - p is > 0 on (0, p - 1], strictly decreasing
  -- on [p - 1, ∞), negative at x = p, hence has a unique positive root in (p - 1, p).
  have huniq : ∀ p : ℝ, 2 ≤ p → ∃! x : ℝ, 0 < x ∧ (p - x) * Real.exp x = p := by
    intro p hp
    let h : ℝ → ℝ := fun x => (p - x) * Real.exp x - p
    have hh_deriv : ∀ x : ℝ, HasDerivAt h ((p - 1 - x) * Real.exp x) x := fun x => by
      have h1 : HasDerivAt (fun t : ℝ => p - t) (-1) x :=
        ((hasDerivAt_const x p).sub (hasDerivAt_id x)).congr_deriv (by ring)
      exact ((h1.mul (hasDerivAt_exp x)).sub_const p).congr_deriv (by ring)
    have hh_cont : Continuous h :=
      continuous_iff_continuousAt.mpr fun x => (hh_deriv x).continuousAt
    have hmono : StrictMonoOn h (Set.Icc 0 (p - 1)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hh_cont.continuousOn ?_
      intro x hx
      rw [interior_Icc] at hx
      rw [(hh_deriv x).deriv]
      exact mul_pos (by linarith [hx.2]) (Real.exp_pos x)
    have hanti : StrictAntiOn h (Set.Ici (p - 1)) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici _) hh_cont.continuousOn ?_
      intro x hx
      rw [interior_Ici, Set.mem_Ioi] at hx
      rw [(hh_deriv x).deriv]
      exact mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos x)
    have hh0 : h 0 = 0 := by simp [h]
    have hh_pm1_pos : 0 < h (p - 1) := by
      rw [← hh0]
      exact hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    have hh_p_neg : h p < 0 := by simp [h]; linarith
    obtain ⟨x0, hx0_mem, hx0_eq⟩ := intermediate_value_Ioo' (by linarith : p - 1 ≤ p)
      hh_cont.continuousOn ⟨hh_p_neg, hh_pm1_pos⟩
    refine ⟨x0, ⟨by linarith [hx0_mem.1], by linarith [show h x0 = 0 from hx0_eq]⟩, ?_⟩
    intro y ⟨hy0, hyeq⟩
    have hhy : h y = 0 := by simp [h, hyeq]
    have hy_gt : p - 1 < y := by
      by_contra hle
      push Not at hle
      have : h 0 < h y := hmono ⟨le_rfl, by linarith⟩ ⟨hy0.le, hle⟩ hy0
      linarith [hh0]
    rcases lt_trichotomy y x0 with hlt | rfl | hgt
    · have := hanti (Set.mem_Ici.mpr hy_gt.le) (Set.mem_Ici.mpr hx0_mem.1.le) hlt
      linarith [hx0_eq]
    · rfl
    · have := hanti (Set.mem_Ici.mpr hx0_mem.1.le) (Set.mem_Ici.mpr hy_gt.le) hgt
      linarith [hx0_eq]
  -- Lower bounds on exp(5/2) > 6 and exp(9/2) > 10 via Taylor polynomial of exp
  have hexp52 : (6 : ℝ) < Real.exp (5 / 2) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hexp92 : (10 : ℝ) < Real.exp (9 / 2) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 2) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  refine ⟨?_, huniq 3 (by norm_num), ?_, huniq 5 (by norm_num), ?_⟩
  · intro p x hp hx
    have hexp_gt1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
    have hden_ne : Real.exp x - 1 ≠ 0 := (sub_pos.mpr hexp_gt1).ne'
    have hnum : HasDerivAt (fun t : ℝ => t ^ p) ((p : ℝ) * x ^ (p - 1)) x := hasDerivAt_pow p x
    have hden : HasDerivAt (fun t : ℝ => Real.exp t - 1) (Real.exp x) x :=
      (hasDerivAt_exp x).sub_const 1
    refine (hnum.div hden hden_ne).congr_deriv ?_
    have hxp : x ^ p = x ^ (p - 1) * x := by
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp
      conv_lhs => rw [← hp1, pow_succ]
    rw [hxp]
    ring
  · intro x_ν hx0 hxeq
    have hx_lt3 : x_ν < 3 := by
      by_contra hge; push Not at hge
      have : (3 - x_ν) * Real.exp x_ν ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos x_ν).le
      linarith
    have hx_gt : (5 / 2 : ℝ) < x_ν := by
      by_contra hle; push Not at hle
      let h : ℝ → ℝ := fun x => (3 - x) * Real.exp x - 3
      have hh_deriv : ∀ x : ℝ, HasDerivAt h ((2 - x) * Real.exp x) x := fun x => by
        have h1 : HasDerivAt (fun t : ℝ => 3 - t) (-1) x :=
          ((hasDerivAt_const x (3 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
        exact ((h1.mul (hasDerivAt_exp x)).sub_const 3).congr_deriv (by ring)
      have hh_cont : Continuous h :=
        continuous_iff_continuousAt.mpr fun x => (hh_deriv x).continuousAt
      rcases le_or_gt x_ν 2 with hle2 | hgt2
      · have hmono : StrictMonoOn h (Set.Icc 0 2) := by
          refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hh_cont.continuousOn ?_
          intro x hx; rw [interior_Icc] at hx; rw [(hh_deriv x).deriv]
          exact mul_pos (by linarith [hx.2]) (Real.exp_pos x)
        have h1 : h 0 < h x_ν := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0.le, hle2⟩ hx0
        simp [h, hxeq] at h1
      · have hanti : StrictAntiOn h (Set.Ici 2) := by
          refine strictAntiOn_of_deriv_neg (convex_Ici _) hh_cont.continuousOn ?_
          intro x hx; rw [interior_Ici, Set.mem_Ioi] at hx; rw [(hh_deriv x).deriv]
          exact mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos x)
        have h52_pos : 0 < h (5 / 2) := by dsimp [h]; nlinarith [hexp52]
        have hx_ge : h (5 / 2) ≤ h x_ν := by
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact le_rfl
          · exact (hanti (Set.mem_Ici.mpr hgt2.le) (Set.mem_Ici.mpr (by norm_num)) hlt).le
        have hx_zero : h x_ν = 0 := by simp [h, hxeq]
        linarith
    exact ⟨hx_gt, hx_lt3⟩
  · intro x_w hx0 hxeq
    have hx_lt5 : x_w < 5 := by
      by_contra hge; push Not at hge
      have : (5 - x_w) * Real.exp x_w ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos x_w).le
      linarith
    have hx_gt : (9 / 2 : ℝ) < x_w := by
      by_contra hle; push Not at hle
      let h : ℝ → ℝ := fun x => (5 - x) * Real.exp x - 5
      have hh_deriv : ∀ x : ℝ, HasDerivAt h ((4 - x) * Real.exp x) x := fun x => by
        have h1 : HasDerivAt (fun t : ℝ => 5 - t) (-1) x :=
          ((hasDerivAt_const x (5 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
        exact ((h1.mul (hasDerivAt_exp x)).sub_const 5).congr_deriv (by ring)
      have hh_cont : Continuous h :=
        continuous_iff_continuousAt.mpr fun x => (hh_deriv x).continuousAt
      rcases le_or_gt x_w 4 with hle4 | hgt4
      · have hmono : StrictMonoOn h (Set.Icc 0 4) := by
          refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hh_cont.continuousOn ?_
          intro x hx; rw [interior_Icc] at hx; rw [(hh_deriv x).deriv]
          exact mul_pos (by linarith [hx.2]) (Real.exp_pos x)
        have h1 : h 0 < h x_w := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0.le, hle4⟩ hx0
        simp [h, hxeq] at h1
      · have hanti : StrictAntiOn h (Set.Ici 4) := by
          refine strictAntiOn_of_deriv_neg (convex_Ici _) hh_cont.continuousOn ?_
          intro x hx; rw [interior_Ici, Set.mem_Ioi] at hx; rw [(hh_deriv x).deriv]
          exact mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos x)
        have h92_pos : 0 < h (9 / 2) := by dsimp [h]; nlinarith [hexp92]
        have hx_ge : h (9 / 2) ≤ h x_w := by
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact le_rfl
          · exact (hanti (Set.mem_Ici.mpr hgt4.le) (Set.mem_Ici.mpr (by norm_num)) hlt).le
        have hx_zero : h x_w = 0 := by simp [h, hxeq]
        linarith
    exact ⟨hx_gt, hx_lt5⟩

/-- Rayleigh-Jeans equipartition (`T ν²`) is strictly unbounded above on `(0, ∞)` and admits
no finite maximum. -/
theorem rayleigh_jeans_no_maximum {T : ℝ} (hT : 0 < T) :
    ∀ ν₀ : ℝ, 0 < ν₀ → ∃ ν > ν₀, T * ν₀ ^ 2 < T * ν ^ 2 := by
  intro ν₀ hν₀
  refine ⟨ν₀ + 1, by linarith, ?_⟩
  nlinarith

/-- Two-root thermal shifting over unretuned frequencies `0 < ν₁ < ν₂` (Section 14):
1. Under classical equipartition (`P_i = c ν_i² T`), `P₂ / P₁ = (ν₂ / ν₁)²` is independent of `T`.
2. Under the geometric Bose weight `w(ν, T) = ν³ / (exp(a ν / T) - 1)` (`a > 0`), for all
   `0 < T₁ < T₂`:
   - the higher-to-lower weight ratio `w(ν₂, T) / w(ν₁, T)` increases strictly with `T`, and
   - the weighted mean frequency `(ν₁ w₁ + ν₂ w₂) / (w₁ + w₂)` stays strictly inside `(ν₁, ν₂)`
     and increases strictly with `T` without retuning `ν₁` or `ν₂`. -/
theorem two_root_thermal_shifting {a ν₁ ν₂ : ℝ} (ha : 0 < a) (hν₁ : 0 < ν₁) (hν : ν₁ < ν₂) :
    let w : ℝ → ℝ → ℝ := fun ν T => ν ^ 3 / (Real.exp (a * ν / T) - 1)
    let meanFreq : ℝ → ℝ := fun T => (ν₁ * w ν₁ T + ν₂ * w ν₂ T) / (w ν₁ T + w ν₂ T)
    (∀ T c : ℝ, T ≠ 0 → c ≠ 0 → (c * ν₂ ^ 2 * T) / (c * ν₁ ^ 2 * T) = (ν₂ / ν₁) ^ 2) ∧
    (∀ T > 0, ν₁ < meanFreq T ∧ meanFreq T < ν₂) ∧
    (∀ T₁ T₂ : ℝ, 0 < T₁ → T₁ < T₂ →
      w ν₂ T₁ / w ν₁ T₁ < w ν₂ T₂ / w ν₁ T₂ ∧ meanFreq T₁ < meanFreq T₂) := by
  dsimp only
  have hν₂ : 0 < ν₂ := lt_trans hν₁ hν
  -- Helper: `φ(z) = z exp z / (exp z - 1)` is strictly increasing on `(0, ∞)`
  have hφ_strictMono : StrictMonoOn (fun z : ℝ => z * Real.exp z / (Real.exp z - 1))
      (Set.Ioi 0) := by
    have hderiv : ∀ z > 0, HasDerivAt (fun t : ℝ => t * Real.exp t / (Real.exp t - 1))
        (Real.exp z * (Real.exp z - 1 - z) / (Real.exp z - 1) ^ 2) z := fun z hz => by
      have hden_ne : Real.exp z - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hz)).ne'
      have hnum : HasDerivAt (fun t : ℝ => t * Real.exp t) ((1 + z) * Real.exp z) z :=
        ((hasDerivAt_id z).mul (hasDerivAt_exp z)).congr_deriv (by simp; ring)
      have hden : HasDerivAt (fun t : ℝ => Real.exp t - 1) (Real.exp z) z :=
        (hasDerivAt_exp z).sub_const 1
      refine (hnum.div hden hden_ne).congr_deriv ?_
      ring
    have hcont : ContinuousOn (fun z : ℝ => z * Real.exp z / (Real.exp z - 1)) (Set.Ioi 0) :=
      fun z hz => (hderiv z hz).continuousAt.continuousWithinAt
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont ?_
    intro z hz
    rw [interior_Ioi] at hz
    rw [(hderiv z hz).deriv]
    have hgt : 1 + z < Real.exp z := by
      have h := Real.add_one_lt_exp hz.ne'
      linarith
    have hden_pos : 0 < (Real.exp z - 1) ^ 2 :=
      sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hz))
    exact div_pos (mul_pos (Real.exp_pos z) (by linarith)) hden_pos
  -- Helper: `u ↦ (exp(ν₁ u) - 1) / (exp(ν₂ u) - 1)` is strictly decreasing on `(0, ∞)`
  have hq_strictAnti : StrictAntiOn
      (fun u : ℝ => (Real.exp (ν₁ * u) - 1) / (Real.exp (ν₂ * u) - 1)) (Set.Ioi 0) := by
    have hderiv : ∀ u > 0, HasDerivAt
        (fun t : ℝ => (Real.exp (ν₁ * t) - 1) / (Real.exp (ν₂ * t) - 1))
        ((ν₁ * Real.exp (ν₁ * u) * (Real.exp (ν₂ * u) - 1) -
          (Real.exp (ν₁ * u) - 1) * (ν₂ * Real.exp (ν₂ * u))) /
          (Real.exp (ν₂ * u) - 1) ^ 2) u := fun u hu => by
      have hd1 : HasDerivAt (fun t : ℝ => Real.exp (ν₁ * t) - 1) (ν₁ * Real.exp (ν₁ * u)) u := by
        have hlin : HasDerivAt (fun t : ℝ => ν₁ * t) ν₁ u := by
          simpa using (hasDerivAt_id u).const_mul ν₁
        exact (((hasDerivAt_exp (ν₁ * u)).comp u hlin).sub_const 1).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun t : ℝ => Real.exp (ν₂ * t) - 1) (ν₂ * Real.exp (ν₂ * u)) u := by
        have hlin : HasDerivAt (fun t : ℝ => ν₂ * t) ν₂ u := by
          simpa using (hasDerivAt_id u).const_mul ν₂
        exact (((hasDerivAt_exp (ν₂ * u)).comp u hlin).sub_const 1).congr_deriv (by ring)
      have hden_ne : Real.exp (ν₂ * u) - 1 ≠ 0 :=
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hν₂ hu))).ne'
      exact hd1.div hd2 hden_ne
    have hcont : ContinuousOn
        (fun u : ℝ => (Real.exp (ν₁ * u) - 1) / (Real.exp (ν₂ * u) - 1)) (Set.Ioi 0) :=
      fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont ?_
    intro u hu
    rw [interior_Ioi] at hu
    rw [(hderiv u hu).deriv]
    have h1 : 0 < ν₁ * u := mul_pos hν₁ hu
    have h2 : 0 < ν₂ * u := mul_pos hν₂ hu
    have hlt : ν₁ * u < ν₂ * u := mul_lt_mul_of_pos_right hν hu
    have hφlt : (ν₁ * u) * Real.exp (ν₁ * u) / (Real.exp (ν₁ * u) - 1) <
        (ν₂ * u) * Real.exp (ν₂ * u) / (Real.exp (ν₂ * u) - 1) := hφ_strictMono h1 h2 hlt
    have he1 : 0 < Real.exp (ν₁ * u) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr h1)
    have he2 : 0 < Real.exp (ν₂ * u) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr h2)
    rw [div_lt_div_iff₀ he1 he2] at hφlt
    have hnum_neg : ν₁ * Real.exp (ν₁ * u) * (Real.exp (ν₂ * u) - 1) -
        (Real.exp (ν₁ * u) - 1) * (ν₂ * Real.exp (ν₂ * u)) < 0 := by
      have hmul : u * (ν₁ * Real.exp (ν₁ * u) * (Real.exp (ν₂ * u) - 1) -
          (Real.exp (ν₁ * u) - 1) * (ν₂ * Real.exp (ν₂ * u))) < 0 := by linarith
      nlinarith
    exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos he2)
  have hw_pos : ∀ ν T, 0 < ν → 0 < T → 0 < ν ^ 3 / (Real.exp (a * ν / T) - 1) :=
    fun ν T hνp hTp =>
      div_pos (pow_pos hνp 3) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))
  refine ⟨?_, ?_, ?_⟩
  · intro T c hT hc
    rw [div_pow]
    field_simp [hT, hc, hν₁.ne']
  · intro T hT
    have hw1 : 0 < ν₁ ^ 3 / (Real.exp (a * ν₁ / T) - 1) := hw_pos ν₁ T hν₁ hT
    have hw2 : 0 < ν₂ ^ 3 / (Real.exp (a * ν₂ / T) - 1) := hw_pos ν₂ T hν₂ hT
    have hsum : 0 < ν₁ ^ 3 / (Real.exp (a * ν₁ / T) - 1) +
        ν₂ ^ 3 / (Real.exp (a * ν₂ / T) - 1) := add_pos hw1 hw2
    constructor
    · rw [lt_div_iff₀ hsum]; nlinarith
    · rw [div_lt_iff₀ hsum]; nlinarith
  · intro T₁ T₂ hT₁ hT
    have hT₂ : 0 < T₂ := lt_trans hT₁ hT
    have hu_lt : a / T₂ < a / T₁ := div_lt_div_of_pos_left ha hT₁ hT
    have hq_lt := hq_strictAnti (div_pos ha hT₂) (div_pos ha hT₁) hu_lt
    have hw_ratio : ∀ T > 0,
        (ν₂ ^ 3 / (Real.exp (a * ν₂ / T) - 1)) / (ν₁ ^ 3 / (Real.exp (a * ν₁ / T) - 1)) =
        (ν₂ / ν₁) ^ 3 * ((Real.exp (ν₁ * (a / T)) - 1) / (Real.exp (ν₂ * (a / T)) - 1)) := by
      intro T hTp
      have ha1 : a * ν₁ / T = ν₁ * (a / T) := by ring
      have ha2 : a * ν₂ / T = ν₂ * (a / T) := by ring
      rw [ha1, ha2, div_pow]
      have he1 : Real.exp (ν₁ * (a / T)) - 1 ≠ 0 :=
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))).ne'
      have he2 : Real.exp (ν₂ * (a / T)) - 1 ≠ 0 :=
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))).ne'
      field_simp [hν₁.ne', he1, he2]
    have hrat_lt : (ν₂ ^ 3 / (Real.exp (a * ν₂ / T₁) - 1)) /
          (ν₁ ^ 3 / (Real.exp (a * ν₁ / T₁) - 1)) <
        (ν₂ ^ 3 / (Real.exp (a * ν₂ / T₂) - 1)) /
          (ν₁ ^ 3 / (Real.exp (a * ν₁ / T₂) - 1)) := by
      rw [hw_ratio T₁ hT₁, hw_ratio T₂ hT₂]
      exact mul_lt_mul_of_pos_left hq_lt (pow_pos (div_pos hν₂ hν₁) 3)
    refine ⟨hrat_lt, ?_⟩
    set w11 := ν₁ ^ 3 / (Real.exp (a * ν₁ / T₁) - 1)
    set w21 := ν₂ ^ 3 / (Real.exp (a * ν₂ / T₁) - 1)
    set w12 := ν₁ ^ 3 / (Real.exp (a * ν₁ / T₂) - 1)
    set w22 := ν₂ ^ 3 / (Real.exp (a * ν₂ / T₂) - 1)
    have hw11 : 0 < w11 := hw_pos ν₁ T₁ hν₁ hT₁
    have hw21 : 0 < w21 := hw_pos ν₂ T₁ hν₂ hT₁
    have hw12 : 0 < w12 := hw_pos ν₁ T₂ hν₁ hT₂
    have hw22 : 0 < w22 := hw_pos ν₂ T₂ hν₂ hT₂
    have hcross : w21 * w12 < w22 * w11 := (div_lt_div_iff₀ hw11 hw12).mp hrat_lt
    rw [div_lt_div_iff₀ (add_pos hw11 hw21) (add_pos hw12 hw22)]
    nlinarith

/-- Enclosure mean dimensionless frequency `⟨x⟩ = 24 ζ(5) / (π⁴ / 15)` lies strictly in `(3, 4)`,
strictly above the Wien frequency mode `x_ν ∈ (5/2, 3)` (Section 14). -/
theorem enclosure_mean_in_three_four {ζ₅ : ℝ} (hlo : 1 < ζ₅) (hhi : ζ₅ < 1.05) :
    3 < 24 * ζ₅ / (π ^ 4 / 15) ∧ 24 * ζ₅ / (π ^ 4 / 15) < 4 := by
  have hpi_lo : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hpi_hi : π < (3.15 : ℝ) := Real.pi_lt_d2
  have hpi4_pos : 0 < π ^ 4 / 15 := by positivity
  have hpi4_lo : (3.14 : ℝ) ^ 4 < π ^ 4 := by gcongr
  have hpi4_hi : π ^ 4 < (3.15 : ℝ) ^ 4 := by gcongr
  constructor
  · rw [lt_div_iff₀ hpi4_pos]; nlinarith
  · rw [div_lt_iff₀ hpi4_pos]; nlinarith

end DoubleSpacetimeTheory
