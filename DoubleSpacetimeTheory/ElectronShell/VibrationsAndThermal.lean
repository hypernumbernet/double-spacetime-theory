import DoubleSpacetimeTheory.ElectronShell.ForceAndGroove
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Radial boundary vibrations, scale-independent wavelength ratios, and thermal radiation

This module formalizes the boundary-vibration, wavelength-ratio, and thermal-spectrum results
of `papers/dst-electron-shell.tex`:

1. **Radial oscillation, tangential shift, equipartition, Larmor power, and collision impulse**:
   - Polar tangential mean-radius shift `δr = m_e ⟨v_θ²⟩ / (|F'| r_*)`, reducing to `A² / r_*`
     when tangential kinetic energy equals radial oscillation energy `(1/2) |F'| A²`.
   - Classical equipartition `⟨(δr)²⟩ = k_B T / |F'| = k_B T ℓ_E³ / (K k e²)` and mean squared
     Larmor acceleration `⟨a²⟩ = ω² k_B T / m_e`.
   - Longitudinal collision impulse `p`: kinetic energy `p² / (2 m_e)` independent of `K` and
     oscillation amplitude `|p| / √(m_e K k e² / ℓ_E³)`.
2. **Scale-independent covalent-square wavelength ratio**:
   - `λ_diag / λ_e = √((K_ρ / m_e) / (κ_diag / (m_p / 2)))` is strictly independent of `ℓ_E` and
     `k e²`, and lies strictly in `(46.38, 46.40)`.
3. **Bose-Einstein occupation, Wien peaks, Rayleigh-Jeans divergence, two-root thermal shifting,
   and enclosure mean > mode**:
   - Classical limit `x / (e^x - 1) → 1` as `x → 0⁺` and stiff-mode suppression
     `1 / (e^x - 1) < 2 e^{-x}` for all `x ≥ 1`.
   - Unified Wien peak theorem for any `p ≥ 2`: unique positive critical point `x_p` of
     `g_p(x) = x^p / (e^x - 1)`, which is the strict global maximum on `(0, ∞)` with
     `x_ν ∈ (5/2, 3)` (`p = 3`) and `x_λ ∈ (9/2, 5)` (`p = 5`).
   - Unboundedness of Rayleigh-Jeans `T ν²` (no finite maximum).
   - Strict thermal shifting of both the power ratio `w(ν₂, T) / w(ν₁, T)` and the weighted mean
     frequency `(ν₁ w₁ + ν₂ w₂) / (w₁ + w₂) ∈ (ν₁, ν₂)` for any two fixed roots `0 < ν₁ < ν₂`.
   - Enclosure mean frequency `⟨x⟩ = 24 ζ(5) / (π⁴ / 15) ∈ (3, 4)`, strictly above `x_ν ∈ (5/2, 3)`.
4. **Blackbody prefactor.** `∫_0^∞ x³ / (eˣ − 1) dx = π⁴ / 15`. The outward
   hemisphere projects an isotropic energy density `u` to the exitance `c u / 4`.
   One polarization of the cavity measure `d³k / (2π)³` is `4π ν² / c³`; two
   polarizations give `8π ν² / c³`. The resulting energy density is `(4σ / c) T⁴`
   and the exitance is `σ T⁴`, with `σ = 2 π⁵ k_B⁴ / (15 h³ c²)`.
-/

open Real Filter Topology MeasureTheory Set intervalIntegral

namespace DoubleSpacetimeTheory

/-! ### 1. Radial oscillator kinematics, equipartition, Larmor power, and collision impulse -/

/-- Radial boundary vibration identities:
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
    rw [show m_e * v_theta_sq = K_lin * A ^ 2 by linarith]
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
diagonal-to-electron wavelength ratio `λ_diag / λ_e`:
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
    rw [show (K_rho / me) / (k_diag / (mp / 2)) = (K_rho * (mp / me)) / (2 * k_diag) by
      field_simp [hme.ne', hkd.ne']]
    have hratio1 : 1836.152 < mp / me := (lt_div_iff₀ hme).mpr hmp1
    have hratio2 : mp / me < 1836.153 := (div_lt_iff₀ hme).mpr hmp2
    constructor
    · rw [lt_sqrt (by norm_num), lt_div_iff₀ (by linarith)]; nlinarith
    · rw [sqrt_lt' (by norm_num), div_lt_iff₀ (by linarith)]; nlinarith

/-! ### 3. Bose-Einstein occupation, Wien peaks, Rayleigh-Jeans, and thermal shifting -/

/-- Classical limit and exponential suppression of the geometric harmonic occupation
`⟨n⟩ = 1 / (exp x - 1)`:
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
      refine Tendsto.inv₀ (hd.congr' ?_) one_ne_zero
      filter_upwards [self_mem_nhdsWithin] with x _
      simp [div_eq_inv_mul]
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    rw [inv_div]
  · intro x hx
    have hexp_ge : (2 : ℝ) < Real.exp x := by
      have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h1
      linarith [Real.exp_le_exp.mpr hx]
    have hexp_pos : 0 < Real.exp x := Real.exp_pos x
    rw [Real.exp_neg, div_lt_iff₀ (by linarith)]
    rw [show 2 * (Real.exp x)⁻¹ * (Real.exp x - 1) = 2 - 2 * (Real.exp x)⁻¹ by
      field_simp [hexp_pos.ne']]
    have hinv_lt : (Real.exp x)⁻¹ < 1 / 2 := by
      rw [inv_lt_comm₀ hexp_pos (by norm_num)]; norm_num; linarith
    linarith

/-- Unified analysis of the Wien auxiliary function `h_p(x) = (p - x) e^x - p` for any `p ≥ 2`:
`h_p` rises strictly on `[0, p - 1]` from `0` and falls strictly on `[p - 1, ∞)` through a unique
positive root `x_p ∈ (p - 1, p)`, staying strictly positive on `(0, x_p)` and strictly negative on
`(x_p, ∞)`. Moreover, any lower witness `a ∈ [p - 1, p)` with `p < (p - a) e^a` strictly brackets
`a < x_p < p`. -/
lemma wien_aux_root_and_sign {p : ℝ} (hp : 2 ≤ p) :
    let h : ℝ → ℝ := fun x => (p - x) * Real.exp x - p
    (∃! x₀ : ℝ, 0 < x₀ ∧ (p - x₀) * Real.exp x₀ = p) ∧
    (∀ x₀ : ℝ, 0 < x₀ → (p - x₀) * Real.exp x₀ = p →
      (p - 1 < x₀ ∧ x₀ < p) ∧
      (∀ t, 0 < t → t < x₀ → 0 < h t) ∧
      (∀ t, x₀ < t → h t < 0) ∧
      (∀ a, p - 1 ≤ a → p < (p - a) * Real.exp a → a < x₀)) := by
  let h : ℝ → ℝ := fun x => (p - x) * Real.exp x - p
  have hh_deriv : ∀ x : ℝ, HasDerivAt h ((p - 1 - x) * Real.exp x) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => p - t) (-1) x :=
      ((hasDerivAt_const x p).sub (hasDerivAt_id x)).congr_deriv (by ring)
    exact ((h1.mul (hasDerivAt_exp x)).sub_const p).congr_deriv (by ring)
  have hh_cont : Continuous h :=
    continuous_iff_continuousAt.mpr fun x => (hh_deriv x).continuousAt
  have hmono : StrictMonoOn h (Set.Icc 0 (p - 1)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hh_cont.continuousOn ?_
    intro x hx; rw [interior_Icc] at hx; rw [(hh_deriv x).deriv]
    exact mul_pos (by linarith [hx.2]) (Real.exp_pos x)
  have hanti : StrictAntiOn h (Set.Ici (p - 1)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici _) hh_cont.continuousOn ?_
    intro x hx; rw [interior_Ici, Set.mem_Ioi] at hx; rw [(hh_deriv x).deriv]
    exact mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos x)
  have hh0 : h 0 = 0 := by simp [h]
  have hh_pm1_pos : 0 < h (p - 1) := by
    rw [← hh0]; exact hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hh_p_neg : h p < 0 := by simp [h]; linarith
  have hroot_bounds : ∀ x₀ : ℝ, 0 < x₀ → (p - x₀) * Real.exp x₀ = p → p - 1 < x₀ ∧ x₀ < p := by
    intro x₀ hx0 hxeq
    have hhx0 : h x₀ = 0 := by simp [h, hxeq]
    refine ⟨?_, ?_⟩
    · by_contra hle; push Not at hle
      have := hmono ⟨le_rfl, by linarith⟩ ⟨hx0.le, hle⟩ hx0
      linarith [hh0, hhx0]
    · by_contra hge; push Not at hge
      have : (p - x₀) * Real.exp x₀ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos x₀).le
      linarith
  constructor
  · obtain ⟨x₀, hx0_mem, hx0_eq⟩ :=
      intermediate_value_Ioo' (by linarith : p - 1 ≤ p) hh_cont.continuousOn ⟨hh_p_neg, hh_pm1_pos⟩
    refine ⟨x₀, ⟨by linarith [hx0_mem.1], by linarith [show h x₀ = 0 from hx0_eq]⟩, ?_⟩
    intro y ⟨hy0, hyeq⟩
    have hy_gt := (hroot_bounds y hy0 hyeq).1
    exact hanti.injOn (Set.mem_Ici.mpr hy_gt.le) (Set.mem_Ici.mpr hx0_mem.1.le)
      (by simp [h, hyeq, hx0_eq])
  · intro x₀ hx0 hxeq
    obtain ⟨hx_lo, hx_hi⟩ := hroot_bounds x₀ hx0 hxeq
    have hhx0 : h x₀ = 0 := by simp [h, hxeq]
    refine ⟨⟨hx_lo, hx_hi⟩, ?_, ?_, ?_⟩
    · intro t ht0 ht_lt
      rcases le_or_gt t (p - 1) with hle | hgt
      · have := hmono ⟨le_rfl, by linarith⟩ ⟨ht0.le, hle⟩ ht0; linarith [hh0]
      · have := hanti (Set.mem_Ici.mpr hgt.le) (Set.mem_Ici.mpr hx_lo.le) ht_lt; linarith [hhx0]
    · intro t ht_gt
      have ht_ge : p - 1 ≤ t := le_trans hx_lo.le ht_gt.le
      have := hanti (Set.mem_Ici.mpr hx_lo.le) (Set.mem_Ici.mpr ht_ge) ht_gt
      linarith [hhx0]
    · intro a ha hval
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · linarith
      · have := hanti (Set.mem_Ici.mpr hx_lo.le) (Set.mem_Ici.mpr ha) hlt
        dsimp [h] at this; linarith

/-- Exact derivative of the Planck shape `g_p(x) = x^p / (e^x - 1)` for `p ≥ 1`, `x > 0`. -/
lemma hasDerivAt_planckShape {p : ℕ} {x : ℝ} (hp : 1 ≤ p) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t ^ p / (Real.exp t - 1))
      (x ^ (p - 1) * (((p : ℝ) - x) * Real.exp x - p) / (Real.exp x - 1) ^ 2) x := by
  have hden_ne : Real.exp x - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)).ne'
  refine ((hasDerivAt_pow p x).div ((hasDerivAt_exp x).sub_const 1) hden_ne).congr_deriv ?_
  have hxp : x ^ p = x ^ (p - 1) * x := by
    conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ]
  rw [hxp]; ring

/-- Strict global maximality of the Wien peak: for any integer `p ≥ 2`, the unique positive root
`x_p` of `(p - x) e^x = p` is the strict global maximum of `x^p / (e^x - 1)` on `(0, ∞)`. -/
theorem wien_peak_is_strict_global_max {p : ℕ} (hp : 2 ≤ p) {x_p : ℝ}
    (hxp_pos : 0 < x_p) (hxp_eq : ((p : ℝ) - x_p) * Real.exp x_p = p) :
    ∀ x : ℝ, 0 < x → x ≠ x_p →
      x ^ p / (Real.exp x - 1) < x_p ^ p / (Real.exp x_p - 1) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : 1 ≤ p := by omega
  obtain ⟨_, hpos_left, hneg_right, _⟩ := (wien_aux_root_and_sign hpR).2 x_p hxp_pos hxp_eq
  let g : ℝ → ℝ := fun t => t ^ p / (Real.exp t - 1)
  have hg_cont : ContinuousOn g (Set.Ioi 0) :=
    fun t ht => (hasDerivAt_planckShape hp1 ht).continuousAt.continuousWithinAt
  have hg_mono : StrictMonoOn g (Set.Ioc 0 x_p) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 x_p)
      (hg_cont.mono (fun _ ht => ht.1)) ?_
    intro t ht
    rw [interior_Ioc] at ht
    rw [(hasDerivAt_planckShape hp1 ht.1).deriv]
    exact div_pos (mul_pos (pow_pos ht.1 _) (hpos_left t ht.1 ht.2))
      (sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht.1)))
  have hg_anti : StrictAntiOn g (Set.Ici x_p) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici x_p)
      (hg_cont.mono (fun _ ht => lt_of_lt_of_le hxp_pos ht)) ?_
    intro t ht
    rw [interior_Ici, Set.mem_Ioi] at ht
    have ht_pos : 0 < t := lt_trans hxp_pos ht
    rw [(hasDerivAt_planckShape hp1 ht_pos).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos ht_pos _) (hneg_right t ht))
      (sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht_pos)))
  intro x hx hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hg_mono ⟨hx, hlt.le⟩ ⟨hxp_pos, le_rfl⟩ hlt
  · exact hg_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hgt.le) hgt

/-- General Wien displacement peak theorem for `g_p(x) = x^p / (exp x - 1)` (`p > 1`):
1. Exact derivative `g_p'(x) = x^(p-1) ((p - x) exp x - p) / (exp x - 1)²`.
2. For `p = 3` (energy density per unit frequency), there is a unique positive critical point
   `x_ν ∈ (5/2, 3)` solving `(3 - x_ν) exp x_ν = 3` (strict global maximum by
   `wien_peak_is_strict_global_max`).
3. For `p = 5` (energy density per unit wavelength), there is a unique positive critical point
   `x_λ ∈ (9/2, 5)` solving `(5 - x_λ) exp x_λ = 5` (strict global maximum by
   `wien_peak_is_strict_global_max`). -/
theorem wien_peaks_existence_and_brackets :
    (∀ (p : ℕ) (x : ℝ), 1 ≤ p → 0 < x →
      HasDerivAt (fun t : ℝ => t ^ p / (Real.exp t - 1))
        (x ^ (p - 1) * (((p : ℝ) - x) * Real.exp x - p) / (Real.exp x - 1) ^ 2) x) ∧
    (∃! x_ν : ℝ, 0 < x_ν ∧ (3 - x_ν) * Real.exp x_ν = 3) ∧
    (∀ x_ν : ℝ, 0 < x_ν → (3 - x_ν) * Real.exp x_ν = 3 → (5 / 2 : ℝ) < x_ν ∧ x_ν < 3) ∧
    (∃! x_w : ℝ, 0 < x_w ∧ (5 - x_w) * Real.exp x_w = 5) ∧
    (∀ x_w : ℝ, 0 < x_w → (5 - x_w) * Real.exp x_w = 5 → (9 / 2 : ℝ) < x_w ∧ x_w < 5) := by
  have h3 := wien_aux_root_and_sign (p := 3) (by norm_num)
  have h5 := wien_aux_root_and_sign (p := 5) (by norm_num)
  have hexp52 : (6 : ℝ) < Real.exp (5 / 2) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have hexp92 : (10 : ℝ) < Real.exp (9 / 2) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 2) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
  refine ⟨fun _ _ hp hx => hasDerivAt_planckShape hp hx, h3.1, ?_, h5.1, ?_⟩
  · intro x_ν hx0 hxeq
    obtain ⟨⟨_, hhi⟩, _, _, hlo⟩ := h3.2 x_ν hx0 hxeq
    exact ⟨hlo (5 / 2) (by norm_num) (by linarith), hhi⟩
  · intro x_w hx0 hxeq
    obtain ⟨⟨_, hhi⟩, _, _, hlo⟩ := h5.2 x_w hx0 hxeq
    exact ⟨hlo (9 / 2) (by norm_num) (by linarith), hhi⟩

/-- Rayleigh-Jeans equipartition (`T ν²`) is strictly unbounded above on `(0, ∞)` and admits
no finite maximum. -/
theorem rayleigh_jeans_no_maximum {T : ℝ} (hT : 0 < T) :
    ∀ ν₀ : ℝ, 0 < ν₀ → ∃ ν > ν₀, T * ν₀ ^ 2 < T * ν ^ 2 := fun ν₀ hν₀ =>
  ⟨ν₀ + 1, by linarith, by nlinarith⟩

/-- Helper: `z ↦ z e^z / (e^z - 1)` is strictly increasing on `(0, ∞)`. -/
private lemma bose_log_deriv_strictMono :
    StrictMonoOn (fun z : ℝ => z * Real.exp z / (Real.exp z - 1)) (Set.Ioi 0) := by
  have hderiv : ∀ z > 0, HasDerivAt (fun t : ℝ => t * Real.exp t / (Real.exp t - 1))
      (Real.exp z * (Real.exp z - 1 - z) / (Real.exp z - 1) ^ 2) z := fun z hz => by
    have hden_ne : Real.exp z - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hz)).ne'
    have hnum : HasDerivAt (fun t : ℝ => t * Real.exp t) ((1 + z) * Real.exp z) z :=
      ((hasDerivAt_id z).mul (hasDerivAt_exp z)).congr_deriv (by simp; ring)
    exact (hnum.div ((hasDerivAt_exp z).sub_const 1) hden_ne).congr_deriv (by ring)
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun z hz => (hderiv z hz).continuousAt.continuousWithinAt) ?_
  intro z hz
  rw [interior_Ioi] at hz
  rw [(hderiv z hz).deriv]
  have hgt : 1 + z < Real.exp z := by linarith [Real.add_one_lt_exp hz.ne']
  exact div_pos (mul_pos (Real.exp_pos z) (by linarith))
    (sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hz)))

/-- Two-root thermal shifting over unretuned frequencies `0 < ν₁ < ν₂`:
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
  have hq_strictAnti : StrictAntiOn
      (fun u : ℝ => (Real.exp (ν₁ * u) - 1) / (Real.exp (ν₂ * u) - 1)) (Set.Ioi 0) := by
    have hderiv : ∀ u > 0, HasDerivAt
        (fun t : ℝ => (Real.exp (ν₁ * t) - 1) / (Real.exp (ν₂ * t) - 1))
        ((ν₁ * Real.exp (ν₁ * u) * (Real.exp (ν₂ * u) - 1) -
          (Real.exp (ν₁ * u) - 1) * (ν₂ * Real.exp (ν₂ * u))) /
          (Real.exp (ν₂ * u) - 1) ^ 2) u := fun u hu => by
      have hd : ∀ ν : ℝ, HasDerivAt (fun t : ℝ => Real.exp (ν * t) - 1) (ν * Real.exp (ν * u)) u :=
        fun ν => (((hasDerivAt_exp (ν * u)).comp u
          (by simpa using (hasDerivAt_id u).const_mul ν)).sub_const 1).congr_deriv (by ring)
      exact (hd ν₁).div (hd ν₂) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hν₂ hu))).ne'
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt) ?_
    intro u hu
    rw [interior_Ioi] at hu
    rw [(hderiv u hu).deriv]
    have h1 : 0 < ν₁ * u := mul_pos hν₁ hu
    have h2 : 0 < ν₂ * u := mul_pos hν₂ hu
    have he1 : 0 < Real.exp (ν₁ * u) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr h1)
    have he2 : 0 < Real.exp (ν₂ * u) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr h2)
    have hφlt : (ν₁ * u) * Real.exp (ν₁ * u) * (Real.exp (ν₂ * u) - 1) <
        (ν₂ * u) * Real.exp (ν₂ * u) * (Real.exp (ν₁ * u) - 1) :=
      (div_lt_div_iff₀ he1 he2).mp
        (bose_log_deriv_strictMono h1 h2 (mul_lt_mul_of_pos_right hν hu))
    have hmul : u * (ν₁ * Real.exp (ν₁ * u) * (Real.exp (ν₂ * u) - 1) -
        (Real.exp (ν₁ * u) - 1) * (ν₂ * Real.exp (ν₂ * u))) < 0 := by linarith
    exact div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos he2)
  have hw_pos : ∀ ν T, 0 < ν → 0 < T → 0 < ν ^ 3 / (Real.exp (a * ν / T) - 1) :=
    fun ν T hνp hTp =>
      div_pos (pow_pos hνp 3) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))
  refine ⟨?_, ?_, ?_⟩
  · intro T c hT hc; rw [div_pow]; field_simp [hT, hc, hν₁.ne']
  · intro T hT
    have hw1 := hw_pos ν₁ T hν₁ hT
    have hw2 := hw_pos ν₂ T hν₂ hT
    have hsum : 0 < ν₁ ^ 3 / (Real.exp (a * ν₁ / T) - 1) +
        ν₂ ^ 3 / (Real.exp (a * ν₂ / T) - 1) := add_pos hw1 hw2
    exact ⟨(lt_div_iff₀ hsum).mpr (by nlinarith), (div_lt_iff₀ hsum).mpr (by nlinarith)⟩
  · intro T₁ T₂ hT₁ hT
    have hT₂ : 0 < T₂ := lt_trans hT₁ hT
    have hq_lt := hq_strictAnti (div_pos ha hT₂) (div_pos ha hT₁)
      (div_lt_div_of_pos_left ha hT₁ hT)
    have hw_ratio : ∀ T > 0,
        (ν₂ ^ 3 / (Real.exp (a * ν₂ / T) - 1)) / (ν₁ ^ 3 / (Real.exp (a * ν₁ / T) - 1)) =
        (ν₂ / ν₁) ^ 3 * ((Real.exp (ν₁ * (a / T)) - 1) / (Real.exp (ν₂ * (a / T)) - 1)) := by
      intro T hTp
      rw [show a * ν₁ / T = ν₁ * (a / T) by ring, show a * ν₂ / T = ν₂ * (a / T) by ring, div_pow]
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
    have hw11 := hw_pos ν₁ T₁ hν₁ hT₁
    have hw21 := hw_pos ν₂ T₁ hν₂ hT₁
    have hw12 := hw_pos ν₁ T₂ hν₁ hT₂
    have hw22 := hw_pos ν₂ T₂ hν₂ hT₂
    have hcross : w21 * w12 < w22 * w11 := (div_lt_div_iff₀ hw11 hw12).mp hrat_lt
    rw [div_lt_div_iff₀ (add_pos hw11 hw21) (add_pos hw12 hw22)]
    nlinarith

/-- Enclosure mean dimensionless frequency `⟨x⟩ = 24 ζ(5) / (π⁴ / 15)` lies strictly in `(3, 4)`,
strictly above the Wien frequency mode `x_ν ∈ (5/2, 3)`. -/
theorem enclosure_mean_in_three_four {ζ₅ : ℝ} (hlo : 1 < ζ₅) (hhi : ζ₅ < 1.05) :
    3 < 24 * ζ₅ / (π ^ 4 / 15) ∧ 24 * ζ₅ / (π ^ 4 / 15) < 4 := by
  have hpi4_pos : 0 < π ^ 4 / 15 := by positivity
  have hpi4_lo : (3.14 : ℝ) ^ 4 < π ^ 4 := by gcongr; exact Real.pi_gt_d2
  have hpi4_hi : π ^ 4 < (3.15 : ℝ) ^ 4 := by gcongr; exact Real.pi_lt_d2
  exact ⟨(lt_div_iff₀ hpi4_pos).mpr (by nlinarith), (div_lt_iff₀ hpi4_pos).mpr (by nlinarith)⟩

/-! ### 4. Blackbody prefactor: Bose integral, hemisphere, mode density, Stefan constant -/

/-- Geometric series for the Bose factor: `1 / (exp x − 1) = ∑_{n ≥ 1} exp(−n x)`. -/
lemma bose_geometric_series {x : ℝ} (hx : 0 < x) :
    ∑' n : ℕ, Real.exp (-((n : ℝ) + 1) * x) = 1 / (Real.exp x - 1) := by
  set r : ℝ := Real.exp (-x)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    change Real.exp (-x) < 1
    rw [Real.exp_lt_one_iff]
    linarith
  have hterm : ∀ n : ℕ, Real.exp (-((n : ℝ) + 1) * x) = r ^ (n + 1) := by
    intro n
    have hmul : -((n : ℝ) + 1) * x = ((n + 1 : ℕ) : ℝ) * (-x) := by
      rw [Nat.cast_add, Nat.cast_one]
      ring
    rw [hmul, Real.exp_nat_mul (-x) (n + 1)]
  have hgeom : ∑' n : ℕ, r ^ n = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0 hr1
  have htail : ∑' n : ℕ, r ^ (n + 1) = r * ∑' n : ℕ, r ^ n := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [pow_succ, mul_comm]
  have hclosed : r / (1 - r) = 1 / (Real.exp x - 1) := by
    have hrinv : r = (Real.exp x)⁻¹ := by
      rw [show r = Real.exp (-x) by rfl, Real.exp_neg]
    rw [hrinv]
    field_simp
  calc ∑' n : ℕ, Real.exp (-((n : ℝ) + 1) * x)
      = ∑' n : ℕ, r ^ (n + 1) := tsum_congr hterm
    _ = r * ∑' n : ℕ, r ^ n := htail
    _ = r * (1 - r)⁻¹ := by rw [hgeom]
    _ = r / (1 - r) := by rw [div_eq_mul_inv]
    _ = 1 / (Real.exp x - 1) := hclosed

/-- `∫_0^∞ x³ / (exp x − 1) dx = π⁴ / 15`. -/
theorem bose_third_moment :
    ∫ x in Ioi (0 : ℝ), x ^ 3 / (Real.exp x - 1) = π ^ 4 / 15 := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℕ → ℝ → ℝ := fun n x => x ^ 3 * Real.exp (-((n : ℝ) + 1) * x)
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := by
    intro n
    have hb : 0 < (n : ℝ) + 1 := by positivity
    have hint := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 3) (p := 1)
      (b := (n : ℝ) + 1) (by norm_num) (by norm_num) hb
    refine hint.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp [F]
  have hterm (n : ℕ) :
      ∫ x in Ioi (0 : ℝ), F n x = 6 / ((n : ℝ) + 1) ^ 4 := by
    set r : ℝ := (n : ℝ) + 1
    have hr : 0 < r := by positivity
    have hgamma := integral_rpow_mul_exp_neg_mul_Ioi (a := (4 : ℝ)) (r := r) (by norm_num) hr
    have hG : Real.Gamma 4 = 6 := by
      have hfac := Real.Gamma_nat_eq_factorial 3
      rw [show ((3 : ℕ) : ℝ) + 1 = 4 by norm_num] at hfac
      rw [hfac]
      simp [Nat.factorial]
    have hint_eq : ∫ t in Ioi (0 : ℝ), t ^ ((4 : ℝ) - 1) * Real.exp (-(r * t)) =
        ∫ x in Ioi (0 : ℝ), F n x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have hpow : t ^ ((4 : ℝ) - 1) = t ^ 3 := by
        rw [show (4 : ℝ) - 1 = (3 : ℕ) by norm_num]
        exact Real.rpow_natCast t 3
      rw [hpow]
      dsimp [F]
      rw [neg_mul]
    have hcoeff : (1 / r) ^ (4 : ℝ) * 6 = 6 / r ^ 4 := by
      rw [one_div, Real.inv_rpow (le_of_lt hr), mul_comm, ← div_eq_mul_inv]
      exact congrArg (fun a => (6 : ℝ) / a) (Real.rpow_natCast r 4)
    rw [← hint_eq, hgamma, hG, hcoeff]
  have hnorm (n : ℕ) : ∫ x, ‖F n x‖ ∂μ = ∫ x in Ioi (0 : ℝ), F n x := by
    have hnn : ∀ᵐ x ∂μ, 0 ≤ F n x := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi ?_
      intro x hx
      have hx0 : 0 ≤ x := hx.le
      exact mul_nonneg (pow_nonneg hx0 3) (Real.exp_pos _).le
    refine integral_congr_ae ?_
    filter_upwards [hnn] with x hx
    exact Real.norm_of_nonneg hx
  have hsummable : Summable fun n : ℕ => ∫ x, ‖F n x‖ ∂μ := by
    have hshift : Summable fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 4 :=
      (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 4) 1).mpr
        hasSum_zeta_four.summable
    have heq : (fun n : ℕ => ∫ x, ‖F n x‖ ∂μ) =
        fun n : ℕ => (6 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) ^ 4) := by
      funext n
      rw [hnorm n, hterm n]
      have hcast : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]
      rw [hcast, mul_one_div]
    rw [heq]
    exact hshift.mul_left 6
  have hinterchange := integral_tsum_of_summable_integral_norm (μ := μ) hF_int hsummable
  have hsum_integrals : ∑' n : ℕ, ∫ x, F n x ∂μ = π ^ 4 / 15 := by
    have heq' : ∀ n, ∫ x, F n x ∂μ = 6 / ((n : ℝ) + 1) ^ 4 := hterm
    simp_rw [heq']
    have hzeta : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 4 = π ^ 4 / 90 := hasSum_zeta_four.tsum_eq
    have hzero : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ 4 = 0 := by simp
    rw [hasSum_zeta_four.summable.tsum_eq_zero_add, hzero, zero_add] at hzeta
    have htail : ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 4 = π ^ 4 / 90 := by
      have hfun : (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 4) =
          fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 4 := by
        funext n
        rw [Nat.cast_add, Nat.cast_one]
      rw [hfun]
      exact hzeta
    have hscale : ∑' n : ℕ, (6 : ℝ) / ((n : ℝ) + 1) ^ 4 =
        6 * ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 4 := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      rw [mul_one_div]
    rw [hscale, htail]
    ring
  have hpoint : ∀ x ∈ Ioi (0 : ℝ), ∑' n : ℕ, F n x = x ^ 3 / (Real.exp x - 1) := by
    intro x hx
    dsimp [F]
    rw [tsum_mul_left, bose_geometric_series hx, mul_one_div]
  have htsum_eq : ∫ x, (∑' n : ℕ, F n x) ∂μ =
      ∫ x in Ioi (0 : ℝ), x ^ 3 / (Real.exp x - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro x hx
    exact hpoint x hx
  rw [← htsum_eq, ← hinterchange, hsum_integrals]

/-- `∫_0^{π/2} cosθ sinθ dθ = 1/2`, the polar weight of the outward hemisphere. -/
theorem hemisphere_cosine_moment :
    ∫ θ in (0 : ℝ)..(π / 2), Real.cos θ * Real.sin θ = 1 / 2 := by
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (π / 2),
      HasDerivAt (fun t => (1 / 2) * Real.sin t ^ 2) (Real.cos θ * Real.sin θ) θ := by
    intro θ _
    have hpow := (Real.hasDerivAt_sin θ).pow 2
    have hmul := hpow.const_mul (1 / 2 : ℝ)
    convert hmul using 1
    ring
  have hint : IntervalIntegrable (fun θ : ℝ => Real.cos θ * Real.sin θ) volume 0 (π / 2) :=
    (Real.continuous_cos.mul Real.continuous_sin).intervalIntegrable _ _
  rw [integral_eq_sub_of_hasDerivAt hderiv hint, Real.sin_pi_div_two, Real.sin_zero]
  ring

/-- A full turn in azimuth contributes `2π`. -/
theorem azimuth_full_turn : ∫ _ in (0 : ℝ)..(2 * π), (1 : ℝ) = 2 * π := by
  simp [intervalIntegral.integral_const]

/-- Isotropic radiation of energy density `u` exits a surface at rate `c u / 4`. -/
theorem isotropic_exitance {c u : ℝ} :
    (c * u / (4 * π)) *
        (∫ _ in (0 : ℝ)..(2 * π), (1 : ℝ)) *
        (∫ θ in (0 : ℝ)..(π / 2), Real.cos θ * Real.sin θ)
      = c * u / 4 := by
  rw [azimuth_full_turn, hemisphere_cosine_moment]
  field_simp

/-- One polarization of `d³k / (2π)³`, with `k = 2π ν / c`, is `4π ν² / c³`. -/
theorem cavity_mode_density_one_polarization {ν c : ℝ} (hc : c ≠ 0) :
    (1 / (2 * π) ^ 3) * (4 * π * (2 * π * ν / c) ^ 2 * (2 * π / c)) =
      4 * π * ν ^ 2 / c ^ 3 := by
  field_simp [hc]

/-- Two transverse polarizations give the mode density `8π ν² / c³`. -/
theorem cavity_mode_density_two_polarizations {ν c : ℝ} (hc : c ≠ 0) :
    2 * ((1 / (2 * π) ^ 3) * (4 * π * (2 * π * ν / c) ^ 2 * (2 * π / c))) =
      8 * π * ν ^ 2 / c ^ 3 := by
  rw [cavity_mode_density_one_polarization hc]
  ring

/-- Cavity energy density `(8π h / c³) (k_B T / h)⁴ ∫ x³/(eˣ−1) dx` equals
`(4σ / c) T⁴`, and the hemisphere exitance equals `σ T⁴`, where
`σ = 2 π⁵ k_B⁴ / (15 h³ c²)`. -/
theorem blackbody_energy_density_and_exitance {h c kB T : ℝ} (hh : h ≠ 0) (hc : c ≠ 0) :
    let σ := 2 * π ^ 5 * kB ^ 4 / (15 * h ^ 3 * c ^ 2)
    let u := (8 * π * h / c ^ 3) * (kB * T / h) ^ 4 *
      (∫ x in Ioi (0 : ℝ), x ^ 3 / (Real.exp x - 1))
    u = (4 / c) * σ * T ^ 4 ∧ (c / 4) * u = σ * T ^ 4 := by
  intro σ u
  have hinteg : ∫ x in Ioi (0 : ℝ), x ^ 3 / (Real.exp x - 1) = π ^ 4 / 15 :=
    bose_third_moment
  have hu : u = (8 * π * h / c ^ 3) * (kB * T / h) ^ 4 * (π ^ 4 / 15) := by
    dsimp [u]; rw [hinteg]
  refine ⟨?_, ?_⟩
  · rw [hu]
    dsimp [σ]
    field_simp [hh, hc]
    ring
  · rw [hu]
    dsimp [σ]
    field_simp [hh, hc]
    ring

end DoubleSpacetimeTheory
