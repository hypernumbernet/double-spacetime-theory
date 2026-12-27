import DoubleSpacetimeTheory.Gravity.MhdPulsar
import DoubleSpacetimeTheory.Gravity.Channels
import DoubleSpacetimeTheory.Gravity.Clock
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Supernova Explosions, Outer-Shell Repulsive Emergence, and Twin Chaotic Torsion Stars

This module formally verifies the mathematical structure underlying
`papers/dst-supernova.tex`:

1. **Two-stage bounce scaling crossing and bounded effective energy ceiling**:
   - Exact nuclear-saturation vs gravitational-barrier crossing relation
     `(3 M_c / (4 π ρ₀))^(1/3) = (1 / U_crit) (G M_c / c²) ↔ M_c² = (3 / (4 π ρ₀)) (U_crit c² / G)³`
     and strict ordering above and below the crossing mass.
   - Universal energy ceiling `0 ≤ -M_c Φ_eff(β) ≤ (1/4) M_c c²`, with saturation if and only if
     `cos β = 0` (at a time-reversal barrier).

2. **Cubic flattening immediately after the barrier, first repulsive peak, and exponential decay**:
   - Exact offset form `κ(π/2 + ε) = -2 sin³ ε cos ε / (√2 sinh(√2 (π/2 + ε)))`.
   - Exact cubic-flattening limit `lim_{ε → 0} κ(π/2 + ε) / ε³ = -√2 / sinh(π / √2)`.
   - Existence of a stationary first repulsive peak `β_peak ∈ (π/2, π)` with `κ'(β_peak) = 0`
     and `κ(β_peak) < 0`.
   - Exact layer-to-layer ratio `κ(β + π) = (sinh(√2 β) / sinh(√2 (β + π))) κ(β)` and strict
     exponential suppression `|κ(β + π)| < exp(-√2 π) |κ(β)|` for every `β > 0`, plus global
     decay `κ(β) → 0` as `β → ∞`.

3. **Plummer-sphere many-body collapse profile**:
   - Exact radial derivative `d/dr (ℓ_G / √(r² + a²)) = -ℓ_G r / (r² + a²)^(3/2)`
     vanishing at `r = 0`.
   - Exact barrier radius `r₀(a) = √((ℓ_G / U_crit)² - a²)` whenever `0 < a < ℓ_G / U_crit`,
     and strictly outward repulsive acceleration throughout `(0, r₀(a))` whenever
     `ℓ_G / U₁ ≤ a < ℓ_G / U_crit`.

4. **Twin chaotic spheres: exact saddle point, bridging factor, and barrier-to-merger ratio**:
   - Exact global minimum (saddle point) of `U(x) = ℓ₁ / x + ℓ₂ / (d - x)` on `(0, d)` at
     `x_s = √ℓ₁ / (√ℓ₁ + √ℓ₂) · d` with `U_s = (√ℓ₁ + √ℓ₂)² / d`.
   - Strict saddle shift toward the smaller sphere (`d - x_s < x_s`) and exact companion
     background-potential asymmetry ratio `ℓ₁ / ℓ₂` when `ℓ₂ < ℓ₁`.
   - Exact bridging enhancement factor `d_bridge / d_iso = 1 + 2 √(ℓ₁ ℓ₂) / (ℓ₁ + ℓ₂) ∈ (1, 2]`,
     attaining `2` if and only if `ℓ₁ = ℓ₂`.
   - Exact mass-ratio-independent barrier-to-merger ratio
     `d_bridge / d_merge = U₁ / U_crit = 4 cosh²(π / (2 √2))`, with rigorous bounds
     `20.5 < U₁ < 21.0` and `11.0 < U₁ / U_crit < 11.7`.

5. **Exact nonlinear barrier-crossing integral, two-sided log cancellation, and redshift law**:
   - Exact derivative `g'(β) = -(3 + 2 U(β)) / U(β)² < 0` of the radial measure
     `g(β) = sinh(√2 β) / (√2 U(β)²) = |dr/dβ| / ℓ_G`, with `g(π/2) = 1 / α₀`.
   - Exact two-sided cancellation of the `O(ln(1/δ))` subleading logarithmic term in the symmetric
     round-trip barrier crossing integral.
   - Exact linearized barrier-crossing integral, linear-in-`N` scaling vs `N²` worst-case bound
     `T_upper / Δt_echo = α₀ / (2 U_crit sin δ_N)`, exact inverse-time spectral softening law
     `(ν_∞ / ν_em) · t_delay = ℓ_G / (c α₀)`, and relativistic recoil kick momentum balance.

6. **Finite-layer integration: supranuclear compression law, post-merger Layer-4 barrier, and
   single-fundamental-period echo cavity**:
   - Minimum supranuclear compression law from the bathtub rearrangement bound:
     reaching `U_crit` with core mass `M_c < M_cross,c(ρ₀)` requires
     `ρ_max / ρ₀ ≥ (M_cross,c / M_c)²`.
   - Exact mass-ratio-independent Layer-3 to Layer-4 breakthrough ratio
     `d_merge / d_L4 = U_3 / U_2 = (4 cosh² a - 1)² / (4 cosh² a) = 4 cosh² a - 2 + 1 / (4 cosh² a)`
     (`a = π / (2 √2)`), strictly exceeding `exp(π / √2)`, and exact Layer-2 to Layer-4 density
     hurdle `(U_3 / U_1)³ = (4 cosh² a - 1)⁶`.
   - Post-merger static potential ceiling: merging two spheres (`M₂ ≤ M₁`) at fixed peak density
     raises the bathtub potential upper bound by at most `(1 + q)^(2/3) ≤ 2^(2/3) < exp(π / √2)`,
     ruling out a static runaway cascade into deeper layers.
   - Closed-form radial measure `g(β) = √2 cosh(β / √2) / sinh(β / √2)³` and strict exponential
     decay `g(β + π) / g(β) < exp(-√2 π)` across successive null barriers, quantifying the
     incommensurate deep-barrier sub-echoes erased by finite-layer truncation.
-/

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

open Real Set Filter intervalIntegral MeasureTheory

namespace DoubleSpacetimeTheory

/-! ### 1. Two-stage bounce scaling crossing and bounded effective energy ceiling -/

/-- Exact algebraic equivalence for the crossing mass where the nuclear saturation radius
`R_nuc = (3 M_c / (4 π ρ₀))^(1/3)` meets the gravitational barrier radius
`r_{G,0}^null = (1 / U_crit) (G M_c / c²)`:
`(3 M_c / (4 π ρ₀)) = ((1 / U_crit) (G M_c / c²))³ ↔ M_c² = (3 / (4 π ρ₀)) (U_crit c² / G)³`. -/
theorem nuclear_gravitational_crossing_mass {M_c ρ₀ G c U_crit : ℝ}
    (hM : 0 < M_c) (hρ : 0 < ρ₀) (hG : 0 < G) (hc : 0 < c) (hU : 0 < U_crit) :
    3 * M_c / (4 * π * ρ₀) = (G * M_c / (U_crit * c ^ 2)) ^ 3 ↔
      M_c ^ 2 = (3 / (4 * π * ρ₀)) * (U_crit * c ^ 2 / G) ^ 3 := by
  have hpi : 0 < π := pi_pos
  constructor
  · intro h
    field_simp [hM.ne', hρ.ne', hG.ne', hc.ne', hU.ne', hpi.ne'] at h ⊢
    nlinarith
  · intro h
    field_simp [hM.ne', hρ.ne', hG.ne', hc.ne', hU.ne', hpi.ne'] at h ⊢
    nlinarith

/-- Below the crossing mass (`M_c² < M_cross²`), the gravitational barrier radius lies strictly
inside the nuclear saturation radius; above it (`M_cross² < M_c²`), the ordering reverses. -/
theorem crossing_ordering_below_and_above {M_c ρ₀ G c U_crit : ℝ}
    (hM : 0 < M_c) (hρ : 0 < ρ₀) (hG : 0 < G) (hc : 0 < c) (hU : 0 < U_crit) :
    let M_cross_sq := (3 / (4 * π * ρ₀)) * (U_crit * c ^ 2 / G) ^ 3
    (M_c ^ 2 < M_cross_sq → (G * M_c / (U_crit * c ^ 2)) ^ 3 < 3 * M_c / (4 * π * ρ₀)) ∧
    (M_cross_sq < M_c ^ 2 → 3 * M_c / (4 * π * ρ₀) < (G * M_c / (U_crit * c ^ 2)) ^ 3) := by
  dsimp only
  have hpi : 0 < π := pi_pos
  have hpos_fac : 0 < M_c * (G / (U_crit * c ^ 2)) ^ 3 := by positivity
  have hid : (G * M_c / (U_crit * c ^ 2)) ^ 3 - 3 * M_c / (4 * π * ρ₀) =
      M_c * (G / (U_crit * c ^ 2)) ^ 3 *
        (M_c ^ 2 - (3 / (4 * π * ρ₀)) * (U_crit * c ^ 2 / G) ^ 3) := by
    field_simp [hρ.ne', hG.ne', hc.ne', hU.ne', hpi.ne']
  constructor
  · intro hlt
    have hneg : (G * M_c / (U_crit * c ^ 2)) ^ 3 - 3 * M_c / (4 * π * ρ₀) < 0 := by
      rw [hid]
      exact mul_neg_of_pos_of_neg hpos_fac (by linarith)
    linarith
  · intro hgt
    have hpos : 0 < (G * M_c / (U_crit * c ^ 2)) ^ 3 - 3 * M_c / (4 * π * ρ₀) := by
      rw [hid]
      exact mul_pos hpos_fac (by linarith)
    linarith

/-- Universal DST collapse energy ceiling: for any core mass `M_c > 0`, the effective
potential drop `-M_c Φ_eff(β)` lies in `[0, (1/4) M_c c²]`, attaining the theoretical
maximum `(1/4) M_c c²` if and only if `cos β = 0` (at a time-reversal barrier). -/
theorem supernova_energy_ceiling {M_c c : ℝ} (hM : 0 < M_c) (hc : c ≠ 0) (β : ℝ) :
    0 ≤ -M_c * grooveEffectivePotential c β ∧
    -M_c * grooveEffectivePotential c β ≤ (1 / 4 : ℝ) * M_c * c ^ 2 ∧
    (-M_c * grooveEffectivePotential c β = (1 / 4 : ℝ) * M_c * c ^ 2 ↔ cos β = 0) := by
  have hb := grooveEffectivePotential_bounds_and_min hc β
  refine ⟨by nlinarith [hb.2.1], by nlinarith [hb.1], ?_⟩
  constructor
  · intro heq
    have hphi : grooveEffectivePotential c β = -(c ^ 2 / 4) := by nlinarith
    exact hb.2.2.mp hphi
  · intro hcos
    have hphi := hb.2.2.mpr hcos
    rw [hphi]
    ring

/-! ### 2. Cubic flattening after the barrier, first repulsive peak, and exponential decay -/

/-- Exact offset identity for the release modulation factor immediately past the outermost
time-reversal barrier `β = π / 2 + ε`:
`κ(π / 2 + ε) = -2 sin³ ε cos ε / (√2 sinh(√2 (π / 2 + ε)))`. -/
theorem releaseFactor_at_barrier_offset (ε : ℝ) :
    releaseFactor (π / 2 + ε) =
      -(2 * sin ε ^ 3 * cos ε) / (√2 * sinh (√2 * (π / 2 + ε))) := by
  unfold releaseFactor
  have hcos : cos (π / 2 + ε) = -sin ε := by
    rw [add_comm, cos_add_pi_div_two]
  have hsin2 : sin (2 * (π / 2 + ε)) = -(2 * sin ε * cos ε) := by
    have harg : 2 * (π / 2 + ε) = 2 * ε + π := by ring
    rw [harg, sin_add_pi, sin_two_mul]
  rw [hcos, hsin2]
  ring

/-- **Cubic-Flattening Theorem**: immediately past the outermost time-reversal barrier `β = π/2`,
`κ(π/2 + ε)` vanishes to exact third order with leading coefficient `-√2 / sinh(π / √2)`:
`lim_{ε → 0} κ(π/2 + ε) / ε³ = -√2 / sinh(π / √2)`. -/
theorem releaseFactor_cubic_flattening_limit :
    Tendsto (fun ε : ℝ => releaseFactor (π / 2 + ε) / ε ^ 3)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (-(√2 / sinh (π / √2)))) := by
  have hsin : Tendsto (fun ε : ℝ => sin ε / ε) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have hd : HasDerivAt sin 1 0 := by simpa [cos_zero] using hasDerivAt_sin 0
    refine hd.tendsto_slope_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    simp [slope_def_field, sin_zero, div_eq_inv_mul]
  have hsin3 : Tendsto (fun ε : ℝ => (sin ε / ε) ^ 3) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (1 ^ 3)) :=
    hsin.pow 3
  have hcos : Tendsto cos (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    simpa [cos_zero] using (continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds
  have harg0 : √2 * (π / 2 + (0 : ℝ)) = π / √2 := by
    rw [add_zero]
    field_simp [sqrt_two_ne_zero]
    rw [sqrt_two_sq]
  have hsh : Tendsto (fun ε : ℝ => √2 * sinh (√2 * (π / 2 + ε)))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (√2 * sinh (π / √2))) := by
    have hc : Continuous (fun ε : ℝ => √2 * sinh (√2 * (π / 2 + ε))) := by fun_prop
    have ht : Tendsto (fun ε : ℝ => √2 * sinh (√2 * (π / 2 + ε)))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (√2 * sinh (√2 * (π / 2 + 0)))) :=
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    rwa [harg0] at ht
  have hsh_pos : 0 < sinh (π / √2) := sinh_pos_iff.mpr (by positivity)
  have hden_ne : √2 * sinh (π / √2) ≠ 0 := (mul_pos sqrt_two_pos hsh_pos).ne'
  have hnum : Tendsto (fun ε : ℝ => -(2 * (sin ε / ε) ^ 3 * cos ε))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (-(2 * 1 ^ 3 * 1))) :=
    ((tendsto_const_nhds.mul hsin3).mul hcos).neg
  have hquot := hnum.div hsh hden_ne
  have hlim : -(2 * (1 : ℝ) ^ 3 * 1) / (√2 * sinh (π / √2)) = -(√2 / sinh (π / √2)) := by
    field_simp [sqrt_two_ne_zero, hsh_pos.ne']
    rw [sqrt_two_sq]
  rw [hlim] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : ε ≠ 0 := by simpa using hε
  dsimp only [Pi.div_apply]
  rw [releaseFactor_at_barrier_offset]
  field_simp [hε0]

/-- Existence of a stationary first repulsive peak: there exists `β_peak ∈ (π/2, π)` at which
`deriv releaseFactor β_peak = 0` and `releaseFactor β_peak < 0`. -/
theorem releaseFactor_first_repulsive_peak_exists :
    ∃ β_peak ∈ Ioo (π / 2) π,
      deriv releaseFactor β_peak = 0 ∧ releaseFactor β_peak < 0 := by
  have hle : π / 2 ≤ π := by linarith [pi_pos]
  have hcont : ContinuousOn releaseFactor (Icc (π / 2) π) := fun β hβ => by
    have hβpos : 0 < β := lt_of_lt_of_le (by positivity) hβ.1
    exact (hasDerivAt_releaseFactor hβpos).continuousAt.continuousWithinAt
  obtain ⟨β_min, hβ_mem, hβ_isMin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hle) hcont
  have hmid_mem : 3 * π / 4 ∈ Icc (π / 2) π := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hmid_neg : releaseFactor (3 * π / 4) < 0 :=
    (negative_time_repulsive_first_layer (by linarith [pi_pos]) (by linarith [pi_pos]) zero_lt_one).2.1
  have hmin_neg : releaseFactor β_min < 0 := lt_of_le_of_lt (hβ_isMin hmid_mem) hmid_neg
  have hne_lo : β_min ≠ π / 2 := by
    intro h
    rw [h, releaseFactor_pi_div_two] at hmin_neg
    exact lt_irrefl 0 hmin_neg
  have hne_hi : β_min ≠ π := by
    intro h
    have hpi0 : releaseFactor π = 0 := by
      have := acceleration_zero_at_eq 0
      simpa using this
    rw [h, hpi0] at hmin_neg
    exact lt_irrefl 0 hmin_neg
  have hopen : β_min ∈ Ioo (π / 2) π :=
    ⟨lt_of_le_of_ne hβ_mem.1 hne_lo.symm, lt_of_le_of_ne hβ_mem.2 hne_hi⟩
  have hloc : IsLocalMin releaseFactor β_min :=
    hβ_isMin.isLocalMin (Icc_mem_nhds hopen.1 hopen.2)
  exact ⟨β_min, hopen, hloc.deriv_eq_zero, hmin_neg⟩

/-- **Exact Layer-to-Layer Exponential Decay Theorem**:
Advancing by one full period `π` in the frame angle multiplies the modulation factor `κ(β)`
by the strictly positive ratio `sinh(√2 β) / sinh(√2 (β + π))`, which is strictly bounded
above by `exp(-√2 π) ≈ 0.011762` for every `β > 0`. -/
theorem releaseFactor_layer_exponential_decay {β : ℝ} (hβ : 0 < β) :
    releaseFactor (β + π) =
      (sinh (√2 * β) / sinh (√2 * (β + π))) * releaseFactor β ∧
    0 < sinh (√2 * β) / sinh (√2 * (β + π)) ∧
    sinh (√2 * β) / sinh (√2 * (β + π)) < exp (-(√2 * π)) ∧
    |releaseFactor (β + π)| ≤ exp (-(√2 * π)) * |releaseFactor β| := by
  have hsh1_pos : 0 < sinh (√2 * β) := sinh_pos_iff.mpr (mul_pos sqrt_two_pos hβ)
  have hsh2_pos : 0 < sinh (√2 * (β + π)) :=
    sinh_pos_iff.mpr (mul_pos sqrt_two_pos (by linarith [pi_pos]))
  have hratio_eq : releaseFactor (β + π) =
      (sinh (√2 * β) / sinh (√2 * (β + π))) * releaseFactor β := by
    unfold releaseFactor
    have hcos : cos (β + π) ^ 2 = cos β ^ 2 := by rw [cos_add_pi]; ring
    have hsin : sin (2 * (β + π)) = sin (2 * β) := by
      rw [show 2 * (β + π) = 2 * β + 2 * π by ring, sin_add_two_pi]
    rw [hcos, hsin]
    field_simp [hsh1_pos.ne', hsh2_pos.ne', sqrt_two_ne_zero]
  have hratio_pos : 0 < sinh (√2 * β) / sinh (√2 * (β + π)) := div_pos hsh1_pos hsh2_pos
  have hexp_bound : sinh (√2 * β) / sinh (√2 * (β + π)) < exp (-(√2 * π)) := by
    rw [div_lt_iff₀ hsh2_pos]
    set x : ℝ := √2 * β
    set a : ℝ := √2 * π
    have hx : 0 < x := mul_pos sqrt_two_pos hβ
    have ha : 0 < a := mul_pos sqrt_two_pos pi_pos
    have harg : √2 * (β + π) = x + a := by dsimp only [x, a]; ring
    rw [harg, sinh_eq, sinh_eq]
    have hmul1 : exp (-a) * exp (x + a) = exp x := by
      rw [← exp_add]; congr 1; ring
    have hmul2 : exp (-a) * exp (-(x + a)) = exp (-x - 2 * a) := by
      rw [← exp_add]; congr 1; ring
    have hlt_exp : exp (-x - 2 * a) < exp (-x) := exp_lt_exp.mpr (by linarith)
    have hrhs : exp (-a) * ((exp (x + a) - exp (-(x + a))) / 2) =
        (exp x - exp (-x - 2 * a)) / 2 := by
      calc exp (-a) * ((exp (x + a) - exp (-(x + a))) / 2)
          = (exp (-a) * exp (x + a) - exp (-a) * exp (-(x + a))) / 2 := by ring
        _ = (exp x - exp (-x - 2 * a)) / 2 := by rw [hmul1, hmul2]
    linarith
  have habs_bound : |releaseFactor (β + π)| ≤ exp (-(√2 * π)) * |releaseFactor β| := by
    rw [hratio_eq, abs_mul, abs_of_pos hratio_pos]
    exact mul_le_mul_of_nonneg_right hexp_bound.le (abs_nonneg _)
  exact ⟨hratio_eq, hratio_pos, hexp_bound, habs_bound⟩

/-- Global exponential envelope bound `|κ(β)| ≤ 1 / (√2 sinh(√2 β))` for every `β > 0`,
establishing `κ(β) → 0` as `β → ∞`. -/
theorem releaseFactor_abs_le_inv_sinh {β : ℝ} (hβ : 0 < β) :
    |releaseFactor β| ≤ 1 / (√2 * sinh (√2 * β)) := by
  unfold releaseFactor
  have hden_pos : 0 < √2 * sinh (√2 * β) :=
    mul_pos sqrt_two_pos (sinh_pos_iff.mpr (mul_pos sqrt_two_pos hβ))
  rw [abs_div, abs_of_pos hden_pos, abs_mul, abs_pow]
  have h1 : |cos β| ^ 2 ≤ 1 := by
    rw [sq_abs]
    exact cos_sq_le_one β
  have h2 : |sin (2 * β)| ≤ 1 := abs_sin_le_one (2 * β)
  have hnum : |cos β| ^ 2 * |sin (2 * β)| ≤ 1 := by
    have hnn1 : 0 ≤ |cos β| ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ |sin (2 * β)| := abs_nonneg _
    nlinarith
  exact div_le_div_of_nonneg_right hnum hden_pos.le

/-! ### 3. Plummer-sphere many-body collapse profile -/

/-- Dimensionless Plummer-sphere potential `U(r) = ℓ_G / √(r² + a²)`. -/
noncomputable def plummerU (ℓ_G a r : ℝ) : ℝ :=
  ℓ_G / √(r ^ 2 + a ^ 2)

/-- Exact radial derivative of the Plummer potential:
`d/dr (ℓ_G / √(r² + a²)) = -ℓ_G r / (r² + a²)^(3/2)`, which vanishes at `r = 0`
(no central Newtonian force divergence for any positive core radius `a > 0`). -/
theorem hasDerivAt_plummerU {ℓ_G a : ℝ} (ha : 0 < a) (r : ℝ) :
    HasDerivAt (plummerU ℓ_G a) (-(ℓ_G * r) / (√(r ^ 2 + a ^ 2)) ^ 3) r := by
  have hpos : 0 < r ^ 2 + a ^ 2 := by positivity
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2 + a ^ 2) (2 * r) r := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r :=
      (hasDerivAt_pow 2 r).congr_deriv (by ring)
    exact (h1.add_const (a ^ 2)).congr_deriv (by ring)
  have hrt : HasDerivAt (fun t : ℝ => √(t ^ 2 + a ^ 2)) (r / √(r ^ 2 + a ^ 2)) r := by
    refine (hsq.sqrt hpos.ne').congr_deriv ?_
    have hrt_pos : 0 < √(r ^ 2 + a ^ 2) := sqrt_pos.mpr hpos
    field_simp [hrt_pos.ne']
  have hrt_pos : 0 < √(r ^ 2 + a ^ 2) := sqrt_pos.mpr hpos
  have hdiv := (hasDerivAt_const r ℓ_G).div hrt hrt_pos.ne'
  refine hdiv.congr_deriv ?_
  have hsq_rt : √(r ^ 2 + a ^ 2) ^ 2 = r ^ 2 + a ^ 2 := sq_sqrt hpos.le
  field_simp [hrt_pos.ne']
  ring

/-- Exact Plummer barrier radius and interior repulsion theorem:
for any core radius `0 < a < ℓ_G / U_crit`, the outermost time-reversal barrier lies at
`r₀ = √((ℓ_G / U_crit)² - a²)`, where `U(r₀) = U_crit` and `β(r₀) = π / 2`.
Moreover, if `ℓ_G / U₁ ≤ a < ℓ_G / U_crit`, then every radius `r ∈ (0, r₀)` lies strictly
inside the first repulsive layer (`π/2 < β(r) < π`, `κ(β(r)) < 0`). -/
theorem plummer_barrier_and_first_repulsive_shell {ℓ_G a : ℝ}
    (hℓ : 0 < ℓ_G) (ha : 0 < a)
    (hcompact : a < ℓ_G / fieldPotential (π / 2)) :
    let U₀ := fieldPotential (π / 2)
    let r₀ := √((ℓ_G / U₀) ^ 2 - a ^ 2)
    0 < r₀ ∧ r₀ < ℓ_G / U₀ ∧
    plummerU ℓ_G a r₀ = U₀ ∧
    fieldAngle (plummerU ℓ_G a r₀) = π / 2 ∧
    (ℓ_G / fieldPotential π ≤ a →
      ∀ r ∈ Ioo (0 : ℝ) r₀,
        π / 2 < fieldAngle (plummerU ℓ_G a r) ∧
        fieldAngle (plummerU ℓ_G a r) < π ∧
        releaseFactor (fieldAngle (plummerU ℓ_G a r)) < 0) := by
  dsimp only
  set U₀ : ℝ := fieldPotential (π / 2)
  set U₁ : ℝ := fieldPotential π
  have hU₀ : 0 < U₀ := fieldPotential_pos (by positivity)
  have hU₁ : 0 < U₁ := fieldPotential_pos (by positivity)
  have hrad_pos : 0 < (ℓ_G / U₀) ^ 2 - a ^ 2 := by
    have h1 : 0 < ℓ_G / U₀ := div_pos hℓ hU₀
    nlinarith
  set r₀ : ℝ := √((ℓ_G / U₀) ^ 2 - a ^ 2)
  have hr₀_pos : 0 < r₀ := sqrt_pos.mpr hrad_pos
  have hr₀_sq : r₀ ^ 2 = (ℓ_G / U₀) ^ 2 - a ^ 2 := sq_sqrt hrad_pos.le
  have hr₀_lt : r₀ < ℓ_G / U₀ := by
    have h1 : 0 < ℓ_G / U₀ := div_pos hℓ hU₀
    have hsq : r₀ ^ 2 < (ℓ_G / U₀) ^ 2 := by nlinarith
    nlinarith
  have hpl_r₀ : plummerU ℓ_G a r₀ = U₀ := by
    unfold plummerU
    have hsum : r₀ ^ 2 + a ^ 2 = (ℓ_G / U₀) ^ 2 := by linarith
    rw [hsum, sqrt_sq (div_pos hℓ hU₀).le]
    field_simp [hℓ.ne', hU₀.ne']
  have hβ_r₀ : fieldAngle (plummerU ℓ_G a r₀) = π / 2 := by
    rw [hpl_r₀]
    exact fieldAngle_fieldPotential (by positivity)
  refine ⟨hr₀_pos, hr₀_lt, hpl_r₀, hβ_r₀, ?_⟩
  intro hge r hr
  have hU_pos : 0 < plummerU ℓ_G a r := by
    unfold plummerU
    exact div_pos hℓ (sqrt_pos.mpr (by positivity))
  have hrt_lt : √(r ^ 2 + a ^ 2) < ℓ_G / U₀ := by
    have hsq : r ^ 2 + a ^ 2 < (ℓ_G / U₀) ^ 2 := by
      have : r ^ 2 < r₀ ^ 2 := by nlinarith [hr.1, hr.2]
      linarith
    have h1 : 0 < ℓ_G / U₀ := div_pos hℓ hU₀
    have hrt_nn : 0 ≤ √(r ^ 2 + a ^ 2) := sqrt_nonneg _
    have hsq' : √(r ^ 2 + a ^ 2) ^ 2 < (ℓ_G / U₀) ^ 2 := by rwa [sq_sqrt (by positivity)]
    nlinarith
  have hU_gt : U₀ < plummerU ℓ_G a r := by
    unfold plummerU
    have hrt_pos : 0 < √(r ^ 2 + a ^ 2) := sqrt_pos.mpr (by positivity)
    rw [lt_div_iff₀ hrt_pos]
    have := (lt_div_iff₀ hU₀).mp hrt_lt
    linarith
  have hrt_gt : a < √(r ^ 2 + a ^ 2) := by
    have hsq : a ^ 2 < r ^ 2 + a ^ 2 := by nlinarith [hr.1]
    have hrt_nn : 0 ≤ √(r ^ 2 + a ^ 2) := sqrt_nonneg _
    have hsq' : a ^ 2 < √(r ^ 2 + a ^ 2) ^ 2 := by rwa [sq_sqrt (by positivity)]
    nlinarith
  have hU_lt : plummerU ℓ_G a r < U₁ := by
    unfold plummerU
    have hrt_pos : 0 < √(r ^ 2 + a ^ 2) := sqrt_pos.mpr (by positivity)
    rw [div_lt_iff₀ hrt_pos]
    have h1 : ℓ_G ≤ a * U₁ := (div_le_iff₀ hU₁).mp hge
    nlinarith
  have hβ_gt : π / 2 < fieldAngle (plummerU ℓ_G a r) := by
    have h1 := fieldAngle_strictMono (Set.mem_Ici.mpr hU₀.le) (Set.mem_Ici.mpr hU_pos.le) hU_gt
    rwa [fieldAngle_fieldPotential (by positivity)] at h1
  have hβ_lt : fieldAngle (plummerU ℓ_G a r) < π := by
    have h1 := fieldAngle_strictMono (Set.mem_Ici.mpr hU_pos.le) (Set.mem_Ici.mpr hU₁.le) hU_lt
    rwa [fieldAngle_fieldPotential (by positivity)] at h1
  exact ⟨hβ_gt, hβ_lt, (negative_time_repulsive_first_layer hβ_gt hβ_lt zero_lt_one).2.1⟩

/-! ### 4. Twin chaotic spheres: saddle point, bridging factor, and barrier-to-merger ratio -/

/-- Superposed dimensionless potential on the axis connecting two spheres of gravitational
lengths `ℓ₁, ℓ₂` separated by distance `d`: `U(x) = ℓ₁ / x + ℓ₂ / (d - x)`. -/
noncomputable def twoSphereU (ℓ₁ ℓ₂ d x : ℝ) : ℝ :=
  ℓ₁ / x + ℓ₂ / (d - x)

/-- Exact Cauchy–Schwarz identity for the two-sphere axial potential, establishing the unique
global minimum (saddle point) on `(0, d)` at `x_s = √ℓ₁ / (√ℓ₁ + √ℓ₂) · d` with saddle potential
`U_s = (√ℓ₁ + √ℓ₂)² / d`. -/
theorem twoSphere_saddle_unique_min {ℓ₁ ℓ₂ d : ℝ}
    (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) (hd : 0 < d) :
    let x_s := (√ℓ₁ / (√ℓ₁ + √ℓ₂)) * d
    let U_s := (√ℓ₁ + √ℓ₂) ^ 2 / d
    0 < x_s ∧ x_s < d ∧
    twoSphereU ℓ₁ ℓ₂ d x_s = U_s ∧
    ∀ x ∈ Ioo (0 : ℝ) d,
      U_s ≤ twoSphereU ℓ₁ ℓ₂ d x ∧
      (twoSphereU ℓ₁ ℓ₂ d x = U_s ↔ x = x_s) := by
  dsimp only
  have hs1 : 0 < √ℓ₁ := sqrt_pos.mpr h₁
  have hs2 : 0 < √ℓ₂ := sqrt_pos.mpr h₂
  have hsum : 0 < √ℓ₁ + √ℓ₂ := by linarith
  set x_s : ℝ := (√ℓ₁ / (√ℓ₁ + √ℓ₂)) * d
  set U_s : ℝ := (√ℓ₁ + √ℓ₂) ^ 2 / d
  have hxs_pos : 0 < x_s := by positivity
  have hd_sub : d - x_s = (√ℓ₂ / (√ℓ₁ + √ℓ₂)) * d := by
    dsimp only [x_s]
    field_simp [hsum.ne']
    ring
  have hxs_lt : x_s < d := by
    have : 0 < d - x_s := by rw [hd_sub]; positivity
    linarith
  have hdiff_id : ∀ x : ℝ, 0 < x → x < d →
      twoSphereU ℓ₁ ℓ₂ d x - U_s =
        (√ℓ₁ * (d - x) - √ℓ₂ * x) ^ 2 / (d * x * (d - x)) := by
    intro x hx0 hxd
    have hdx : 0 < d - x := by linarith
    unfold twoSphereU
    dsimp only [U_s]
    field_simp [hd.ne', hx0.ne', hdx.ne']
    have hs1sq : √ℓ₁ ^ 2 = ℓ₁ := sq_sqrt h₁.le
    have hs2sq : √ℓ₂ ^ 2 = ℓ₂ := sq_sqrt h₂.le
    calc d * (ℓ₁ * (d - x) + x * ℓ₂) - x * (d - x) * (√ℓ₁ + √ℓ₂) ^ 2
        = d * (√ℓ₁ ^ 2 * (d - x) + x * √ℓ₂ ^ 2) - x * (d - x) * (√ℓ₁ + √ℓ₂) ^ 2 := by
          rw [hs1sq, hs2sq]
      _ = ((d - x) * √ℓ₁ - x * √ℓ₂) ^ 2 := by ring
  have hlin_zero : ∀ x : ℝ, √ℓ₁ * (d - x) - √ℓ₂ * x = 0 ↔ x = x_s := by
    intro x
    dsimp only [x_s]
    constructor
    · intro h
      have h1 : (√ℓ₁ + √ℓ₂) * x = √ℓ₁ * d := by linarith
      field_simp [hsum.ne']
      linarith
    · intro h
      rw [h]
      field_simp [hsum.ne']
      ring
  have hU_at_xs : twoSphereU ℓ₁ ℓ₂ d x_s = U_s := by
    have h1 := hdiff_id x_s hxs_pos hxs_lt
    rw [(hlin_zero x_s).mpr rfl] at h1
    simp at h1
    linarith
  refine ⟨hxs_pos, hxs_lt, hU_at_xs, ?_⟩
  intro x hx
  have hdx : 0 < d - x := by linarith [hx.2]
  have hden : 0 < d * x * (d - x) := mul_pos (mul_pos hd hx.1) hdx
  have hid := hdiff_id x hx.1 hx.2
  constructor
  · have hnn : 0 ≤ (√ℓ₁ * (d - x) - √ℓ₂ * x) ^ 2 / (d * x * (d - x)) :=
      div_nonneg (sq_nonneg _) hden.le
    linarith
  · constructor
    · intro heq
      have hq : (√ℓ₁ * (d - x) - √ℓ₂ * x) ^ 2 / (d * x * (d - x)) = 0 := by linarith
      have hsq : (√ℓ₁ * (d - x) - √ℓ₂ * x) ^ 2 = 0 := (div_eq_zero_iff.mp hq).resolve_right hden.ne'
      exact (hlin_zero x).mp (sq_eq_zero_iff.mp hsq)
    · intro hxeq
      rw [hxeq, hU_at_xs]

/-- Saddle-point shift and companion background-potential asymmetry for unequal twin spheres
(`ℓ₂ < ℓ₁`): the saddle sits strictly closer to the smaller sphere (`d - x_s < x_s`) with
distance ratio `(d - x_s) / x_s = √(ℓ₂ / ℓ₁)`, and the companion background potential at the
smaller sphere exceeds that at the larger sphere by the exact factor `ℓ₁ / ℓ₂ > 1`. -/
theorem twoSphere_saddle_asymmetry {ℓ₁ ℓ₂ d : ℝ}
    (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) (hlt : ℓ₂ < ℓ₁) (hd : 0 < d) :
    let x_s := (√ℓ₁ / (√ℓ₁ + √ℓ₂)) * d
    d - x_s < x_s ∧
    (d - x_s) / x_s = √(ℓ₂ / ℓ₁) ∧
    (ℓ₁ / d) / (ℓ₂ / d) = ℓ₁ / ℓ₂ ∧
    1 < ℓ₁ / ℓ₂ := by
  dsimp only
  have hs1 : 0 < √ℓ₁ := sqrt_pos.mpr h₁
  have hs2 : 0 < √ℓ₂ := sqrt_pos.mpr h₂
  have hsum : 0 < √ℓ₁ + √ℓ₂ := by linarith
  have hslt : √ℓ₂ < √ℓ₁ := sqrt_lt_sqrt h₂.le hlt
  have hd_sub : d - (√ℓ₁ / (√ℓ₁ + √ℓ₂)) * d = (√ℓ₂ / (√ℓ₁ + √ℓ₂)) * d := by
    field_simp [hsum.ne']
    ring
  refine ⟨?_, ?_, ?_, (one_lt_div h₂).mpr hlt⟩
  · rw [hd_sub]
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hslt hsum) hd
  · rw [hd_sub, sqrt_div h₂.le]
    field_simp [hsum.ne', hd.ne', hs1.ne']
  · field_simp [hd.ne', h₂.ne']

/-- **Exact Bridging Enhancement Theorem**:
Comparing the outer-barrier bridging separation `d_bridge = (√ℓ₁ + √ℓ₂)² / U_crit` against
the sum of isolated barrier radii `d_iso = (ℓ₁ + ℓ₂) / U_crit`, nonlinear superposition
yields `d_bridge / d_iso = 1 + 2 √(ℓ₁ ℓ₂) / (ℓ₁ + ℓ₂) ∈ (1, 2]`, attaining the exact factor
`2` if and only if the twin spheres have equal mass (`ℓ₁ = ℓ₂`). -/
theorem twoSphere_bridging_enhancement {ℓ₁ ℓ₂ U_crit : ℝ}
    (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) (hU : 0 < U_crit) :
    let d_iso := (ℓ₁ + ℓ₂) / U_crit
    let d_bridge := (√ℓ₁ + √ℓ₂) ^ 2 / U_crit
    d_bridge / d_iso = 1 + 2 * √(ℓ₁ * ℓ₂) / (ℓ₁ + ℓ₂) ∧
    1 < d_bridge / d_iso ∧
    d_bridge / d_iso ≤ 2 ∧
    (d_bridge / d_iso = 2 ↔ ℓ₁ = ℓ₂) := by
  dsimp only
  have hs1 : 0 < √ℓ₁ := sqrt_pos.mpr h₁
  have hs2 : 0 < √ℓ₂ := sqrt_pos.mpr h₂
  have hsum : 0 < ℓ₁ + ℓ₂ := by linarith
  have hsq : (√ℓ₁ + √ℓ₂) ^ 2 = ℓ₁ + ℓ₂ + 2 * √(ℓ₁ * ℓ₂) := by
    rw [show (√ℓ₁ + √ℓ₂) ^ 2 = (√ℓ₁) ^ 2 + (√ℓ₂) ^ 2 + 2 * (√ℓ₁ * √ℓ₂) by ring,
      sq_sqrt h₁.le, sq_sqrt h₂.le, sqrt_mul h₁.le]
  have hrat : (√ℓ₁ + √ℓ₂) ^ 2 / U_crit / ((ℓ₁ + ℓ₂) / U_crit) =
      1 + 2 * √(ℓ₁ * ℓ₂) / (ℓ₁ + ℓ₂) := by
    rw [hsq]
    field_simp [hU.ne', hsum.ne']
  have hgt1 : 1 < 1 + 2 * √(ℓ₁ * ℓ₂) / (ℓ₁ + ℓ₂) := by
    have : 0 < 2 * √(ℓ₁ * ℓ₂) / (ℓ₁ + ℓ₂) := by positivity
    linarith
  have hamgm : 2 * √(ℓ₁ * ℓ₂) ≤ ℓ₁ + ℓ₂ := by
    have hdiff : 0 ≤ (√ℓ₁ - √ℓ₂) ^ 2 := sq_nonneg _
    have hexp : (√ℓ₁ - √ℓ₂) ^ 2 = ℓ₁ + ℓ₂ - 2 * √(ℓ₁ * ℓ₂) := by
      rw [show (√ℓ₁ - √ℓ₂) ^ 2 = (√ℓ₁) ^ 2 + (√ℓ₂) ^ 2 - 2 * (√ℓ₁ * √ℓ₂) by ring,
        sq_sqrt h₁.le, sq_sqrt h₂.le, sqrt_mul h₁.le]
    linarith
  have hle2 : 1 + 2 * √(ℓ₁ * ℓ₂) / (ℓ₁ + ℓ₂) ≤ 2 := by
    have : 2 * √(ℓ₁ * ℓ₂) / (ℓ₁ + ℓ₂) ≤ 1 := (div_le_one hsum).mpr hamgm
    linarith
  refine ⟨hrat, by rw [hrat]; exact hgt1, by rw [hrat]; exact hle2, ?_⟩
  rw [hrat]
  constructor
  · intro heq
    have h1 : 2 * √(ℓ₁ * ℓ₂) / (ℓ₁ + ℓ₂) = 1 := by linarith
    have h2 : 2 * √(ℓ₁ * ℓ₂) = ℓ₁ + ℓ₂ := (div_eq_one_iff_eq hsum.ne').mp h1
    have hzero : (√ℓ₁ - √ℓ₂) ^ 2 = 0 := by
      have hexp : (√ℓ₁ - √ℓ₂) ^ 2 = ℓ₁ + ℓ₂ - 2 * √(ℓ₁ * ℓ₂) := by
        rw [show (√ℓ₁ - √ℓ₂) ^ 2 = (√ℓ₁) ^ 2 + (√ℓ₂) ^ 2 - 2 * (√ℓ₁ * √ℓ₂) by ring,
          sq_sqrt h₁.le, sq_sqrt h₂.le, sqrt_mul h₁.le]
      linarith
    have hrt_eq : √ℓ₁ = √ℓ₂ := sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)
    have hsq_eq := congrArg (fun t => t ^ 2) hrt_eq
    simpa [sq_sqrt h₁.le, sq_sqrt h₂.le] using hsq_eq
  · intro h12
    subst h12
    have hmul : √(ℓ₁ * ℓ₁) = ℓ₁ := by rw [← sq, sqrt_sq h₁.le]
    rw [hmul]
    field_simp [h₁.ne']
    ring

/-- **Exact Mass-Ratio-Independent Barrier-to-Merger Ratio**:
`d_bridge / d_merge = U₁ / U_crit = 4 cosh²(π / (2 √2)) ≈ 11.329`, with rigorous numerical
bounds `20.5 < U₁ < 21.0` and `11.0 < U₁ / U_crit < 11.7`. -/
theorem twoSphere_barrier_to_merger_ratio {ℓ₁ ℓ₂ : ℝ} (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) :
    let U₀ := fieldPotential (π / 2)
    let U₁ := fieldPotential π
    let d_bridge := (√ℓ₁ + √ℓ₂) ^ 2 / U₀
    let d_merge := (√ℓ₁ + √ℓ₂) ^ 2 / U₁
    d_bridge / d_merge = U₁ / U₀ ∧
    U₁ / U₀ = 4 * cosh (π / (2 * √2)) ^ 2 ∧
    (20.5 : ℝ) < U₁ ∧ U₁ < 21.0 ∧
    (11.0 : ℝ) < U₁ / U₀ ∧ U₁ / U₀ < 11.7 := by
  dsimp only
  set U₀ : ℝ := fieldPotential (π / 2)
  set U₁ : ℝ := fieldPotential π
  have hU₀ : 0 < U₀ := fieldPotential_pos (by positivity)
  have hU₁ : 0 < U₁ := fieldPotential_pos (by positivity)
  have hsum : 0 < (√ℓ₁ + √ℓ₂) ^ 2 := by positivity
  have hdm : ((√ℓ₁ + √ℓ₂) ^ 2 / U₀) / ((√ℓ₁ + √ℓ₂) ^ 2 / U₁) = U₁ / U₀ := by
    field_simp [hU₀.ne', hU₁.ne', hsum.ne']
  set x : ℝ := π / (2 * √2)
  have hU₀_eq : U₀ = sinh x ^ 2 := by
    unfold U₀ fieldPotential
    dsimp only [x]; ring_nf
  have hU₁_eq : U₁ = 4 * sinh x ^ 2 * cosh x ^ 2 := by
    unfold U₁ fieldPotential
    have harg : π / √2 = 2 * x := by dsimp only [x]; ring
    rw [harg, sinh_two_mul]
    ring
  have hsh_pos : 0 < sinh x := sinh_pos_iff.mpr (by positivity)
  have hratio_exact : U₁ / U₀ = 4 * cosh x ^ 2 := by
    rw [hU₁_eq, hU₀_eq]
    field_simp [hsh_pos.ne']
  -- Tight numerical bounds on U₀, cosh² x = 1 + U₀, and U₁ = 4 U₀ (1 + U₀)
  have hU₁_from_U₀ : U₁ = 4 * U₀ * (1 + U₀) := by
    rw [hU₁_eq, hU₀_eq]
    have hid := cosh_sq_sub_sinh_sq x
    nlinarith
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := pi_lt_d6.trans (by norm_num)
  have hsq2_lo : (1.41421 : ℝ) < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have hsq2_hi : √2 < (1.41422 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have hx_lo : (1.1107 : ℝ) < x := by
    dsimp only [x]; rw [lt_div_iff₀ (by positivity)]
    nlinarith only [hpi_lo, hsq2_hi]
  have hx_hi : x < (1.1108 : ℝ) := by
    dsimp only [x]; rw [div_lt_iff₀ (by positivity)]
    nlinarith only [hpi_hi, hsq2_lo]
  have he1_lo : (2.718281 : ℝ) < exp 1 := lt_trans (by norm_num) exp_one_gt_d9
  have he1_hi : exp 1 < (2.718282 : ℝ) := lt_trans exp_one_lt_d9 (by norm_num)
  have hexp_lo : (3.0355 : ℝ) < exp x := by
    have hsplit : exp x = exp 1 * exp (x - 1) := by rw [← exp_add]; congr 1; ring
    have htaylor : 1 + (x - 1) + (x - 1) ^ 2 / 2 ≤ exp (x - 1) := by
      have hq := Real.sum_le_exp_of_nonneg (show 0 ≤ x - 1 by linarith only [hx_lo]) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hq
      linarith only [hq]
    have hrem : (1.1168 : ℝ) < exp (x - 1) := by nlinarith only [hx_lo, htaylor]
    rw [hsplit]
    nlinarith only [he1_lo, hrem]
  have hexp_hi : exp x < (3.042 : ℝ) := by
    have hsplit : exp x = exp 1 * exp ((x - 1) / 4) ^ 4 := by
      rw [← Real.exp_nat_mul, ← exp_add]
      congr 1; push_cast; ring
    have hneg : 1 - (x - 1) / 4 ≤ exp (-((x - 1) / 4)) := by
      have h := add_one_le_exp (-((x - 1) / 4))
      linarith only [h]
    have hq_pos : 0 < exp ((x - 1) / 4) := exp_pos _
    have hq_hi : exp ((x - 1) / 4) < (1 / 0.9723 : ℝ) := by
      have hinv : (exp ((x - 1) / 4))⁻¹ = exp (-((x - 1) / 4)) := (exp_neg _).symm
      have hgt : (0.9723 : ℝ) < (exp ((x - 1) / 4))⁻¹ := by linarith only [hx_hi, hneg, hinv]
      have hmul : (0.9723 : ℝ) * exp ((x - 1) / 4) < 1 := by
        have := mul_lt_mul_of_pos_right hgt hq_pos
        rwa [inv_mul_cancel₀ hq_pos.ne'] at this
      linarith only [hmul]
    have hq2 : exp ((x - 1) / 4) ^ 2 < (1 / 0.9723 : ℝ) ^ 2 := by
      nlinarith only [hq_pos, hq_hi]
    have hq4 : exp ((x - 1) / 4) ^ 4 < (1 / 0.9723 : ℝ) ^ 4 := by
      have hnn : 0 ≤ exp ((x - 1) / 4) ^ 2 := sq_nonneg _
      nlinarith only [hnn, hq2]
    rw [hsplit]
    have he1_nn : 0 ≤ exp 1 := (exp_pos 1).le
    have hq4_nn : 0 ≤ exp ((x - 1) / 4) ^ 4 := by positivity
    nlinarith only [he1_hi, he1_nn, hq4, hq4_nn]
  have hepos : 0 < exp x := exp_pos x
  have hinv_lo : (1 / 3.042 : ℝ) < (exp x)⁻¹ := by
    rw [one_div]; exact (inv_lt_inv₀ (by norm_num) hepos).mpr hexp_hi
  have hinv_hi : (exp x)⁻¹ < (1 / 3.0355 : ℝ) := by
    rw [one_div]; exact (inv_lt_inv₀ hepos (by norm_num)).mpr hexp_lo
  have hsh_lo : (1.353 : ℝ) < sinh x := by rw [sinh_eq, exp_neg]; linarith only [hexp_lo, hinv_hi]
  have hsh_hi : sinh x < (1.357 : ℝ) := by rw [sinh_eq, exp_neg]; linarith only [hexp_hi, hinv_lo]
  have hU₀_lo' : (1.830 : ℝ) < U₀ := by rw [hU₀_eq]; nlinarith only [hsh_lo]
  have hU₀_hi' : U₀ < (1.842 : ℝ) := by rw [hU₀_eq]; nlinarith only [hsh_lo, hsh_hi]
  have hU₁_lo : (20.5 : ℝ) < U₁ := by rw [hU₁_from_U₀]; nlinarith only [hU₀_lo']
  have hU₁_hi : U₁ < (21.0 : ℝ) := by rw [hU₁_from_U₀]; nlinarith only [hU₀_lo', hU₀_hi']
  have hrat_eq' : U₁ / U₀ = 4 * (1 + U₀) := by
    rw [hU₁_from_U₀]
    field_simp [hU₀.ne']
  have hrat_lo : (11.0 : ℝ) < U₁ / U₀ := by rw [hrat_eq']; linarith only [hU₀_lo']
  have hrat_hi : U₁ / U₀ < (11.7 : ℝ) := by rw [hrat_eq']; linarith only [hU₀_hi']
  exact ⟨hdm, hratio_exact, hU₁_lo, hU₁_hi, hrat_lo, hrat_hi⟩

/-! ### 5. Exact nonlinear barrier-crossing measure, two-sided log cancellation, and redshift law -/

/-- Dimensionless radial coordinate measure `g(β) = |dr / dβ| / ℓ_G = sinh(√2 β) / (√2 U(β)²)`. -/
noncomputable def radialMeasure (β : ℝ) : ℝ :=
  sinh (√2 * β) / (√2 * fieldPotential β ^ 2)

/-- At the outermost time-reversal barrier `β = π / 2`, `g(π / 2) = 1 / α₀`. -/
theorem radialMeasure_at_barrier :
    radialMeasure (π / 2) = 1 / alphaZero := by
  unfold radialMeasure alphaZero
  have harg : √2 * (π / 2) = π / √2 := by
    field_simp [sqrt_two_ne_zero]; rw [sqrt_two_sq]
  rw [harg]
  have hU : fieldPotential (π / 2) ≠ 0 := (fieldPotential_pos (by positivity)).ne'
  have hsh : sinh (π / √2) ≠ 0 := (sinh_pos_iff.mpr (by positivity)).ne'
  field_simp [sqrt_two_ne_zero, hU, hsh]

/-- **Exact Analytic Derivative of the Radial Measure**:
for every `β > 0`, `g'(β) = -(3 + 2 U(β)) / U(β)² < 0`. -/
theorem hasDerivAt_radialMeasure {β : ℝ} (hβ : 0 < β) :
    HasDerivAt radialMeasure (-(3 + 2 * fieldPotential β) / fieldPotential β ^ 2) β ∧
    -(3 + 2 * fieldPotential β) / fieldPotential β ^ 2 < 0 := by
  set U : ℝ := fieldPotential β
  have hU_pos : 0 < U := fieldPotential_pos hβ
  have hlin : HasDerivAt (fun t : ℝ => √2 * t) √2 β := by
    simpa using (hasDerivAt_id β).const_mul √2
  have hsh_deriv : HasDerivAt (fun t : ℝ => sinh (√2 * t)) (cosh (√2 * β) * √2) β :=
    (hasDerivAt_sinh (√2 * β)).comp β hlin
  have hU_deriv : HasDerivAt fieldPotential (sinh (√2 * β) / √2) β :=
    hasDerivAt_fieldPotential β
  have hden_deriv : HasDerivAt (fun t : ℝ => √2 * fieldPotential t ^ 2)
      (√2 * (2 * U * (sinh (√2 * β) / √2))) β := by
    have hpow := hU_deriv.pow 2
    refine (hpow.const_mul √2).congr_deriv ?_
    change √2 * (2 * U ^ (2 - 1) * (sinh (√2 * β) / √2)) = √2 * (2 * U * (sinh (√2 * β) / √2))
    simp only [Nat.reduceSub, pow_one]
  have hden_ne : √2 * U ^ 2 ≠ 0 := by positivity
  have hq := hsh_deriv.div hden_deriv hden_ne
  have hcosh : cosh (√2 * β) = 1 + 2 * U := cosh_constitutive (rfl : fieldPotential β = U)
  have hsinh_sq : sinh (√2 * β) ^ 2 = 4 * U * (1 + U) := by
    have h1 := sinh_sqrt2_eq_two_sqrt_U hβ.le
    have hnn : 0 ≤ U * (1 + U) := by positivity
    rw [h1, mul_pow, sq_sqrt hnn]
    ring
  have hderiv_eq :
      (cosh (√2 * β) * √2 * (√2 * U ^ 2) -
        sinh (√2 * β) * (√2 * (2 * U * (sinh (√2 * β) / √2)))) / (√2 * U ^ 2) ^ 2 =
        -(3 + 2 * U) / U ^ 2 := by
    have hsq2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
    field_simp [sqrt_two_ne_zero, hU_pos.ne']
    rw [hcosh, hsinh_sq, show (√2 : ℝ) ^ 2 = 2 from sqrt_two_sq]
    ring
  have hneg : -(3 + 2 * U) / U ^ 2 < 0 :=
    div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hU_pos)
  exact ⟨hq.congr_deriv hderiv_eq, hneg⟩

/-- **Exact Two-Sided Logarithmic Cancellation Theorem**:
In the symmetric two-sided barrier crossing integral with linear expansion
`g(π/2 ± ε) = g₀ ± g₁ ε` on `[δ, Δ]`, the exterior integral has `-g₁ ln(Δ/δ)` and the interior
integral has `+g₁ ln(Δ/δ)`, which cancel identically in the two-sided sum:
`∫_δ^Δ (g₀ - g₁ ε) / ε² dε + ∫_δ^Δ (g₀ + g₁ ε) / ε² dε = 2 g₀ (1/δ - 1/Δ)`. -/
theorem two_sided_log_cancellation {g₀ g₁ δ Δ : ℝ} (hδ : 0 < δ) (hΔ : δ < Δ) :
    (∫ ε in δ..Δ, (g₀ - g₁ * ε) / ε ^ 2) + (∫ ε in δ..Δ, (g₀ + g₁ * ε) / ε ^ 2) =
      2 * g₀ * (1 / δ - 1 / Δ) := by
  have hint1 : IntervalIntegrable (fun ε : ℝ => (g₀ - g₁ * ε) / ε ^ 2) volume δ Δ := by
    refine ContinuousOn.intervalIntegrable ?_
    intro ε hε
    rw [uIcc_of_le hΔ.le] at hε
    have hεpos : 0 < ε := lt_of_lt_of_le hδ hε.1
    exact ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div
      (continuousAt_id.pow 2) (pow_ne_zero 2 hεpos.ne')).continuousWithinAt
  have hint2 : IntervalIntegrable (fun ε : ℝ => (g₀ + g₁ * ε) / ε ^ 2) volume δ Δ := by
    refine ContinuousOn.intervalIntegrable ?_
    intro ε hε
    rw [uIcc_of_le hΔ.le] at hε
    have hεpos : 0 < ε := lt_of_lt_of_le hδ hε.1
    exact ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div
      (continuousAt_id.pow 2) (pow_ne_zero 2 hεpos.ne')).continuousWithinAt
  rw [← integral_add hint1 hint2]
  have hcongr : EqOn (fun ε : ℝ => (g₀ - g₁ * ε) / ε ^ 2 + (g₀ + g₁ * ε) / ε ^ 2)
      (fun ε : ℝ => (2 * g₀) / ε ^ 2) (uIcc δ Δ) := by
    intro ε hε
    rw [uIcc_of_le hΔ.le] at hε
    have hεne : ε ≠ 0 := (lt_of_lt_of_le hδ hε.1).ne'
    field_simp [hεne]
    ring
  rw [integral_congr hcongr]
  have hftc : ∀ ε ∈ uIcc δ Δ,
      HasDerivAt (fun t : ℝ => -(2 * g₀) / t) ((2 * g₀) / ε ^ 2) ε := by
    intro ε hε
    rw [uIcc_of_le hΔ.le] at hε
    have hεne : ε ≠ 0 := (lt_of_lt_of_le hδ hε.1).ne'
    have hinv := (hasDerivAt_inv hεne).const_mul (-(2 * g₀))
    convert hinv using 1
    · funext t; rw [div_eq_mul_inv]
    · field_simp [hεne]
  have hint3 : IntervalIntegrable (fun ε : ℝ => (2 * g₀) / ε ^ 2) volume δ Δ := by
    refine ContinuousOn.intervalIntegrable ?_
    intro ε hε
    rw [uIcc_of_le hΔ.le] at hε
    have hεpos : 0 < ε := lt_of_lt_of_le hδ hε.1
    exact (continuousAt_const.div (continuousAt_id.pow 2)
      (pow_ne_zero 2 hεpos.ne')).continuousWithinAt
  rw [integral_eq_sub_of_hasDerivAt hftc hint3]
  field_simp [hδ.ne', (lt_trans hδ hΔ).ne']
  ring

/-- Exact linearized barrier-crossing integral, finite discrete-lattice cutoff, and exact
comparison with the `O(N²)` worst-case bound `T_upper = 2 r₀ / (c sin² δ_N)`:
1. `∫_{x_min}^{Δr} ℓ_G² / (c α₀² x²) dx = (ℓ_G² / (c α₀²)) (1 / x_min - 1 / Δr)`.
2. With `x_min = (ℓ_G / α₀) sin δ_N`, the leading one-way time is `ℓ_G / (c α₀ sin δ_N)`.
3. With `r₀ = ℓ_G / U_crit` and `Δt_echo = 4 t_cross`, the worst-case to echo ratio is
   `T_upper / Δt_echo = α₀ / (2 U_crit sin δ_N)` (linear in `N`). -/
theorem linearized_barrier_crossing_and_ratio {ℓ_G c α₀ U_crit s x_min Δr : ℝ}
    (hℓ : 0 < ℓ_G) (hc : 0 < c) (hα : 0 < α₀) (hU : 0 < U_crit) (hs : 0 < s)
    (hx : x_min = (ℓ_G / α₀) * s) (hΔ : x_min < Δr) :
    let t_cross := ℓ_G / (c * α₀ * s)
    let Δt_echo := 4 * t_cross
    let T_upper := 2 * (ℓ_G / U_crit) / (c * s ^ 2)
    (∫ x in x_min..Δr, ℓ_G ^ 2 / (c * α₀ ^ 2 * x ^ 2)) =
      (ℓ_G ^ 2 / (c * α₀ ^ 2)) * (1 / x_min - 1 / Δr) ∧
    (ℓ_G ^ 2 / (c * α₀ ^ 2)) * (1 / x_min) = t_cross ∧
    T_upper / Δt_echo = α₀ / (2 * U_crit * s) := by
  dsimp only
  have hxmin_pos : 0 < x_min := by rw [hx]; positivity
  have hΔ_pos : 0 < Δr := lt_trans hxmin_pos hΔ
  have hftc : ∀ x ∈ uIcc x_min Δr,
      HasDerivAt (fun t : ℝ => -(ℓ_G ^ 2 / (c * α₀ ^ 2)) / t)
        (ℓ_G ^ 2 / (c * α₀ ^ 2 * x ^ 2)) x := by
    intro x hxm
    rw [uIcc_of_le hΔ.le] at hxm
    have hxne : x ≠ 0 := (lt_of_lt_of_le hxmin_pos hxm.1).ne'
    have hinv := (hasDerivAt_inv hxne).const_mul (-(ℓ_G ^ 2 / (c * α₀ ^ 2)))
    convert hinv using 1
    · funext t; rw [div_eq_mul_inv]
    · field_simp [hxne, hc.ne', hα.ne']
  have hint : IntervalIntegrable (fun x : ℝ => ℓ_G ^ 2 / (c * α₀ ^ 2 * x ^ 2)) volume x_min Δr := by
    refine ContinuousOn.intervalIntegrable ?_
    intro x hxm
    rw [uIcc_of_le hΔ.le] at hxm
    have hxpos : 0 < x := lt_of_lt_of_le hxmin_pos hxm.1
    have hden_ne : c * α₀ ^ 2 * x ^ 2 ≠ 0 :=
      (mul_pos (mul_pos hc (sq_pos_of_pos hα)) (sq_pos_of_pos hxpos)).ne'
    exact (continuousAt_const.div
      ((continuousAt_const.mul (continuousAt_id.pow 2))) hden_ne).continuousWithinAt
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_eq_sub_of_hasDerivAt hftc hint]
    field_simp [hc.ne', hα.ne', hxmin_pos.ne', hΔ_pos.ne']
    ring
  · rw [hx]
    field_simp [hℓ.ne', hc.ne', hα.ne', hs.ne']
  · field_simp [hℓ.ne', hc.ne', hα.ne', hU.ne', hs.ne']
    ring

/-- **Exact Inverse-Time Spectral Softening Law**:
A signal emitted at a barrier offset where the local signed time factor has magnitude `|Ω_em| > 0`
is gravitationally redshifted to infinity by `ν_∞ / ν_em = |Ω_em|` and experiences a coordinate
escape delay `t_delay = ℓ_G / (c α₀ |Ω_em|)`. Their product is invariant:
`(ν_∞ / ν_em) · t_delay = ℓ_G / (c α₀)`, so the observed frequency softens as `t_delay⁻¹`,
terminating at the discrete-lattice floor `sin δ_N` at `t_delay = t_cross`. -/
theorem redshift_delay_inverse_time_law {ℓ_G c α₀ Ω_em : ℝ}
    (hℓ : 0 < ℓ_G) (hc : 0 < c) (hα : 0 < α₀) (hΩ : Ω_em ≠ 0) :
    let freq_ratio := |Ω_em|
    let t_delay := ℓ_G / (c * α₀ * |Ω_em|)
    freq_ratio * t_delay = ℓ_G / (c * α₀) ∧
    freq_ratio = (ℓ_G / (c * α₀)) / t_delay := by
  dsimp only
  have habs : |Ω_em| ≠ 0 := abs_ne_zero.mpr hΩ
  have ht_ne : ℓ_G / (c * α₀ * |Ω_em|) ≠ 0 := by positivity
  constructor
  · field_simp [hc.ne', hα.ne', habs]
  · field_simp [hℓ.ne', hc.ne', hα.ne', habs]

/-- Exact relativistic momentum balance for a unidirectional jet and remnant recoil kick:
if `M_rem v_kick = γ_jet M_jet v_jet`, then `v_kick = γ_jet (M_jet / M_rem) v_jet`. -/
theorem recoil_kick_momentum_balance {M_rem M_jet v_kick v_jet γ_jet : ℝ}
    (hM : M_rem ≠ 0) (hbal : M_rem * v_kick = γ_jet * M_jet * v_jet) :
    v_kick = γ_jet * (M_jet / M_rem) * v_jet := by
  field_simp [hM]
  linarith

/-! ### 6. Finite-layer integration: supranuclear compression, post-merger Layer-4 barrier,
and single-fundamental-period echo cavity -/

/-- **Minimum Supranuclear Compression Law**:
By the shape-independent bathtub rearrangement bound, a core of mass `M_c > 0` and peak density
`ρ_max > 0` has central potential bounded above by `U_unif(M_c, ρ_max)` obeying
`U_unif³ = K ρ_max M_c²` with `K = (3 G / (2 c²))³ (4 π / 3) > 0`. If `M_cross,c > 0` is the
central nuclear-saturation crossing mass (`U_crit³ = K ρ₀ M_cross,c²`), then:
1. `(U_crit / U_unif(M_c, ρ₀))³ = (M_cross,c / M_c)²`;
2. Reaching the gravitational time-reversal barrier (`U_crit ≤ U_unif(M_c, ρ_max)`) strictly
   requires peak density compression `ρ_max / ρ₀ ≥ (M_cross,c / M_c)²`.
In particular, non-uniform density concentration alone cannot breach `U_crit` without exceeding
the nuclear saturation density by at least `(M_cross,c / M_c)²` whenever `M_c < M_cross,c`. -/
theorem supranuclear_compression_ratio_for_barrier
    {K ρ₀ ρ_max M_c M_cross_c U_crit U₀ U_max : ℝ}
    (hK : 0 < K) (hρ₀ : 0 < ρ₀) (hM : 0 < M_c)
    (hUcrit : 0 < U_crit)
    (hcross : U_crit ^ 3 = K * ρ₀ * M_cross_c ^ 2)
    (hstat : U₀ ^ 3 = K * ρ₀ * M_c ^ 2)
    (hcomp : U_max ^ 3 = K * ρ_max * M_c ^ 2) :
    (U_crit / U₀) ^ 3 = (M_cross_c / M_c) ^ 2 ∧
    (U_crit ≤ U_max → (M_cross_c / M_c) ^ 2 ≤ ρ_max / ρ₀) := by
  have h1 : (U_crit / U₀) ^ 3 = (M_cross_c / M_c) ^ 2 := by
    rw [div_pow, div_pow, hcross, hstat]
    field_simp [hK.ne', hρ₀.ne', hM.ne']
  refine ⟨h1, ?_⟩
  intro hle
  have hcube : U_crit ^ 3 ≤ U_max ^ 3 := by
    have hsq : U_crit ^ 2 ≤ U_max ^ 2 := by nlinarith
    nlinarith
  rw [hcross, hcomp] at hcube
  have hKM : 0 < K * M_c ^ 2 := by positivity
  have hdiv : ρ₀ * M_cross_c ^ 2 ≤ ρ_max * M_c ^ 2 := by nlinarith
  rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hM) hρ₀]
  linarith

/-- **Exact Mass-Ratio-Independent Layer-3 to Layer-4 Breakthrough Ratio**:
When twin chaotic spheres of gravitational lengths `ℓ₁, ℓ₂ > 0` cross the Layer-2/Layer-3 merger
threshold `U₂ = sinh²(π / √2)` at separation `d_merge = (√ℓ₁ + √ℓ₂)² / U₂`, penetrating into the
next repulsive barrier `U₃ = sinh²(3 π / (2 √2))` (Layer 4) at `d_L4 = (√ℓ₁ + √ℓ₂)² / U₃`
requires contracting the separation by the exact mass-ratio-independent factor
`d_merge / d_L4 = U₃ / U₂ = (4 cosh² a - 1)² / (4 cosh² a) = 4 cosh² a - 2 + 1 / (4 cosh² a)`
(with `a = π / (2 √2)`), which strictly exceeds `exp(π / √2) ≈ 9.2206`. Moreover, the cumulative
Layer-2 to Layer-4 potential and uniform-sphere density hurdles satisfy
`U₃ / U₁ = (4 cosh² a - 1)²` and `(U₃ / U₁)³ = (4 cosh² a - 1)⁶` (`≈ 1.214 × 10⁶`). -/
theorem twoSphere_merger_to_layer4_ratio {ℓ₁ ℓ₂ : ℝ} (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) :
    let a := π / (2 * √2)
    let U₁ := fieldPotential (π / 2)
    let U₂ := fieldPotential π
    let U₃ := fieldPotential (3 * π / 2)
    let d_merge := (√ℓ₁ + √ℓ₂) ^ 2 / U₂
    let d_L4 := (√ℓ₁ + √ℓ₂) ^ 2 / U₃
    d_merge / d_L4 = U₃ / U₂ ∧
    U₃ / U₂ = (4 * cosh a ^ 2 - 1) ^ 2 / (4 * cosh a ^ 2) ∧
    U₃ / U₂ = 4 * cosh a ^ 2 - 2 + 1 / (4 * cosh a ^ 2) ∧
    U₃ / U₁ = (4 * cosh a ^ 2 - 1) ^ 2 ∧
    (U₃ / U₁) ^ 3 = (4 * cosh a ^ 2 - 1) ^ 6 ∧
    exp (π / √2) < U₃ / U₂ := by
  dsimp only
  set a : ℝ := π / (2 * √2)
  set U₁ : ℝ := fieldPotential (π / 2)
  set U₂ : ℝ := fieldPotential π
  set U₃ : ℝ := fieldPotential (3 * π / 2)
  have ha : 0 < a := by positivity
  have hsh : 0 < sinh a := sinh_pos_iff.mpr ha
  have hch : 0 < cosh a := cosh_pos a
  have hU₁ : 0 < U₁ := fieldPotential_pos (by positivity)
  have hU₂ : 0 < U₂ := fieldPotential_pos (by positivity)
  have hU₃ : 0 < U₃ := fieldPotential_pos (by positivity)
  have hsum : 0 < (√ℓ₁ + √ℓ₂) ^ 2 := by positivity
  have hd : ((√ℓ₁ + √ℓ₂) ^ 2 / U₂) / ((√ℓ₁ + √ℓ₂) ^ 2 / U₃) = U₃ / U₂ := by
    field_simp [hU₂.ne', hU₃.ne', hsum.ne']
  have hsh2 : sinh (2 * a) = 2 * sinh a * cosh a := sinh_two_mul a
  have hsh3 : sinh (3 * a) = sinh a * (4 * cosh a ^ 2 - 1) := by
    have h3 : 3 * a = 2 * a + a := by ring
    have hcs : sinh a ^ 2 = cosh a ^ 2 - 1 := by linarith [cosh_sq_sub_sinh_sq a]
    rw [h3, sinh_add, sinh_two_mul, cosh_two_mul]
    calc 2 * sinh a * cosh a * cosh a + (cosh a ^ 2 + sinh a ^ 2) * sinh a
        = 2 * sinh a * cosh a * cosh a + (cosh a ^ 2 + (cosh a ^ 2 - 1)) * sinh a := by rw [hcs]
      _ = sinh a * (4 * cosh a ^ 2 - 1) := by ring
  have hU₁_eq : U₁ = sinh a ^ 2 := by
    unfold U₁ fieldPotential
    dsimp only [a]; ring_nf
  have hU₂_eq : U₂ = 4 * sinh a ^ 2 * cosh a ^ 2 := by
    unfold U₂ fieldPotential
    have harg : π / √2 = 2 * a := by dsimp only [a]; ring
    rw [harg, hsh2]; ring
  have hU₃_eq : U₃ = sinh a ^ 2 * (4 * cosh a ^ 2 - 1) ^ 2 := by
    unfold U₃ fieldPotential
    have harg : (3 * π / 2) / √2 = 3 * a := by dsimp only [a]; ring
    rw [harg, hsh3]; ring
  have h32_a : U₃ / U₂ = (4 * cosh a ^ 2 - 1) ^ 2 / (4 * cosh a ^ 2) := by
    rw [hU₃_eq, hU₂_eq]
    field_simp [hsh.ne', hch.ne']
  have h32_b : U₃ / U₂ = 4 * cosh a ^ 2 - 2 + 1 / (4 * cosh a ^ 2) := by
    rw [h32_a]
    field_simp [hch.ne']
    ring
  have h31 : U₃ / U₁ = (4 * cosh a ^ 2 - 1) ^ 2 := by
    rw [hU₃_eq, hU₁_eq]
    field_simp [hsh.ne']
  have h31_cube : (U₃ / U₁) ^ 3 = (4 * cosh a ^ 2 - 1) ^ 6 := by
    rw [h31]; ring
  have hexp_lt : exp (π / √2) < U₃ / U₂ := by
    have hsh2_pos : 0 < sinh (2 * a) := sinh_pos_iff.mpr (by positivity)
    have hstep : exp a < sinh (2 * a + a) / sinh (2 * a) := by
      rw [lt_div_iff₀ hsh2_pos, sinh_eq, sinh_eq]
      have h1 : exp a * exp (2 * a) = exp (2 * a + a) := by rw [← exp_add]; congr 1; ring
      have h2 : exp a * exp (-(2 * a)) = exp (-a) := by rw [← exp_add]; congr 1; ring
      have hlt : exp (-(2 * a + a)) < exp (-a) := exp_lt_exp.mpr (by linarith)
      have hlhs : exp a * ((exp (2 * a) - exp (-(2 * a))) / 2) =
          (exp (2 * a + a) - exp (-a)) / 2 := by
        calc exp a * ((exp (2 * a) - exp (-(2 * a))) / 2)
            = (exp a * exp (2 * a) - exp a * exp (-(2 * a))) / 2 := by ring
          _ = (exp (2 * a + a) - exp (-a)) / 2 := by rw [h1, h2]
      linarith
    have hsq : exp a ^ 2 < (sinh (3 * a) / sinh (2 * a)) ^ 2 := by
      have h3 : 2 * a + a = 3 * a := by ring
      rw [h3] at hstep
      have hnn : 0 ≤ exp a := (exp_pos a).le
      nlinarith
    have hexp2 : exp a ^ 2 = exp (π / √2) := by
      rw [sq, ← exp_add]; congr 1; dsimp only [a]; ring
    have hUrat : (sinh (3 * a) / sinh (2 * a)) ^ 2 = U₃ / U₂ := by
      rw [div_pow, hsh3, hsh2, hU₃_eq, hU₂_eq]
      ring
    rwa [hexp2, hUrat] at hsq
  exact ⟨hd, h32_a, h32_b, h31, h31_cube, hexp_lt⟩

/-- **Post-Merger Static Potential Ceiling**:
When two spheres of masses `M₁ ≥ M₂ > 0` (`q = M₂ / M₁ ∈ (0, 1]`) merge into a single remnant
of mass `M₁ + M₂` at the same peak density cap `ρ_max`, the bathtub central-potential upper
bound grows by `(U_tot / U₁)³ = (1 + M₂ / M₁)² ≤ 4 < exp(3 π / √2)` (i.e., `U_tot / U₁ ≤ 2^(2/3)
≈ 1.5874 < exp(π / √2) ≈ 9.2206`). Thus merging two equal-mass torsion stars cannot even cross a
single additional layer threshold at fixed peak density. -/
theorem post_merger_static_potential_bound
    {C M₁ M₂ U₁ U_tot : ℝ}
    (hC : 0 < C) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hle : M₂ ≤ M₁)
    (hU₁_pos : 0 < U₁) (hUtot_pos : 0 < U_tot)
    (h1 : U₁ ^ 3 = C * M₁ ^ 2)
    (htot : U_tot ^ 3 = C * (M₁ + M₂) ^ 2) :
    (U_tot / U₁) ^ 3 = (1 + M₂ / M₁) ^ 2 ∧
    (U_tot / U₁) ^ 3 ≤ 4 ∧
    (U_tot / U₁) ^ 3 < exp (3 * π / √2) ∧
    U_tot / U₁ < exp (π / √2) := by
  have hrat : (U_tot / U₁) ^ 3 = (1 + M₂ / M₁) ^ 2 := by
    rw [div_pow, htot, h1]
    field_simp [hC.ne', hM₁.ne']
  have hq_le : M₂ / M₁ ≤ 1 := (div_le_one hM₁).mpr hle
  have hq_pos : 0 < M₂ / M₁ := div_pos hM₂ hM₁
  have hle4 : (U_tot / U₁) ^ 3 ≤ 4 := by
    rw [hrat]
    nlinarith
  have h3pi_gt : (4 : ℝ) < 3 * π / √2 := by
    have hpi : (3 : ℝ) < π := pi_gt_three
    have hsq2 : √2 < (2 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
    rw [lt_div_iff₀ sqrt_two_pos]
    nlinarith
  have h4lt : (4 : ℝ) < exp (3 * π / √2) := by
    have h1 := add_one_le_exp (3 * π / √2)
    linarith
  have hcube_lt : (U_tot / U₁) ^ 3 < exp (3 * π / √2) := lt_of_le_of_lt hle4 h4lt
  have hlin_lt : U_tot / U₁ < exp (π / √2) := by
    have hexp3 : exp (π / √2) ^ 3 = exp (3 * π / √2) := by
      rw [pow_three, ← exp_add, ← exp_add]; congr 1; ring
    have hcube_lt' : (U_tot / U₁) ^ 3 < exp (π / √2) ^ 3 := by rwa [hexp3]
    have hnn1 : 0 ≤ U_tot / U₁ := (div_pos hUtot_pos hU₁_pos).le
    have hnn2 : 0 ≤ exp (π / √2) := (exp_pos _).le
    by_contra hge
    push Not at hge
    have hsq : exp (π / √2) ^ 2 ≤ (U_tot / U₁) ^ 2 := by nlinarith
    have h3 : exp (π / √2) ^ 3 ≤ (U_tot / U₁) ^ 3 := by nlinarith
    linarith
  exact ⟨hrat, hle4, hcube_lt, hlin_lt⟩

/-- **Closed-Form Radial Measure and Exponential Null-Barrier Echo Decay**:
For every `β > 0`, the dimensionless radial measure `g(β) = |dr / dβ| / ℓ_G` simplifies to
`g(β) = √2 cosh(β / √2) / sinh(β / √2)³ > 0`. Across consecutive null barriers separated by
`π` (two layers), the barrier-crossing time scale drops strictly faster than `exp(-√2 π)`:
`g(β + π) / g(β) < exp(-√2 π) ≈ 0.01176`. Consequently, deep coherent null barriers (if they
existed) would inject strongly incommensurate high-frequency sub-echoes (`≲ 1/132` of the
fundamental echo period at Layer 3/4), which finite-layer truncation eliminates cleanly. -/
theorem radialMeasure_closed_form_and_barrier_decay {β : ℝ} (hβ : 0 < β) :
    radialMeasure β = √2 * cosh (β / √2) / sinh (β / √2) ^ 3 ∧
    0 < radialMeasure β ∧
    radialMeasure (β + π) / radialMeasure β < exp (-(√2 * π)) := by
  set x : ℝ := β / √2
  set b : ℝ := π / √2
  have hx : 0 < x := by positivity
  have hb : 0 < b := by positivity
  have hshx : 0 < sinh x := sinh_pos_iff.mpr hx
  have hchx : 0 < cosh x := cosh_pos x
  have hclosed : ∀ t : ℝ, 0 < t →
      radialMeasure t = √2 * cosh (t / √2) / sinh (t / √2) ^ 3 := by
    intro t ht
    have hsht : 0 < sinh (t / √2) := sinh_pos_iff.mpr (by positivity)
    unfold radialMeasure fieldPotential
    have harg : √2 * t = 2 * (t / √2) := by
      field_simp [sqrt_two_ne_zero]; rw [sqrt_two_sq]
    rw [harg, sinh_two_mul]
    field_simp [sqrt_two_ne_zero, hsht.ne']
    rw [show (√2 : ℝ) ^ 2 = 2 from sqrt_two_sq]
  have hg_β : radialMeasure β = √2 * cosh x / sinh x ^ 3 := hclosed β hβ
  have hg_pos : 0 < radialMeasure β := by rw [hg_β]; positivity
  have hβpi : 0 < β + π := by linarith [pi_pos]
  have hg_βpi : radialMeasure (β + π) = √2 * cosh (x + b) / sinh (x + b) ^ 3 := by
    have h1 := hclosed (β + π) hβpi
    have harg : (β + π) / √2 = x + b := by dsimp only [x, b]; ring
    rwa [harg] at h1
  have hsh_xb : 0 < sinh (x + b) := sinh_pos_iff.mpr (by linarith)
  have hch_xb : 0 < cosh (x + b) := cosh_pos (x + b)
  have hch_lt : cosh (x + b) / cosh x < exp b := by
    rw [div_lt_iff₀ hchx, cosh_eq, cosh_eq]
    have h1 : exp b * exp x = exp (x + b) := by rw [← exp_add, add_comm]
    have h2 : exp b * exp (-x) = exp (b - x) := by rw [← exp_add, sub_eq_add_neg]
    have hlt : exp (-(x + b)) < exp (b - x) := exp_lt_exp.mpr (by linarith)
    have hrhs : exp b * ((exp x + exp (-x)) / 2) = (exp (x + b) + exp (b - x)) / 2 := by
      calc exp b * ((exp x + exp (-x)) / 2)
          = (exp b * exp x + exp b * exp (-x)) / 2 := by ring
        _ = (exp (x + b) + exp (b - x)) / 2 := by rw [h1, h2]
    linarith
  have hsh_gt : exp b < sinh (x + b) / sinh x := by
    rw [lt_div_iff₀ hshx, sinh_eq, sinh_eq]
    have h1 : exp b * exp x = exp (x + b) := by rw [← exp_add, add_comm]
    have h2 : exp b * exp (-x) = exp (b - x) := by rw [← exp_add, sub_eq_add_neg]
    have hlt : exp (-(x + b)) < exp (b - x) := exp_lt_exp.mpr (by linarith)
    have hlhs : exp b * ((exp x - exp (-x)) / 2) = (exp (x + b) - exp (b - x)) / 2 := by
      calc exp b * ((exp x - exp (-x)) / 2)
          = (exp b * exp x - exp b * exp (-x)) / 2 := by ring
        _ = (exp (x + b) - exp (b - x)) / 2 := by rw [h1, h2]
    linarith
  have hsh_inv_lt : sinh x / sinh (x + b) < exp (-b) := by
    have h1 : exp b * sinh x < sinh (x + b) := (lt_div_iff₀ hshx).mp hsh_gt
    rw [div_lt_iff₀ hsh_xb, exp_neg]
    have hmul := mul_lt_mul_of_pos_left h1 (inv_pos.mpr (exp_pos b))
    rw [← mul_assoc, inv_mul_cancel₀ (exp_pos b).ne', one_mul] at hmul
    linarith
  have hsh3_lt : (sinh x / sinh (x + b)) ^ 3 < exp (-b) ^ 3 := by
    have hnn : 0 ≤ sinh x / sinh (x + b) := (div_pos hshx hsh_xb).le
    have h2 : (sinh x / sinh (x + b)) ^ 2 < exp (-b) ^ 2 := by nlinarith
    nlinarith
  have hprod : (cosh (x + b) / cosh x) * (sinh x / sinh (x + b)) ^ 3 <
      exp b * exp (-b) ^ 3 := by
    have hpos1 : 0 < cosh (x + b) / cosh x := div_pos hch_xb hchx
    have hpos2 : 0 < (sinh x / sinh (x + b)) ^ 3 := by positivity
    have hpos3 : 0 < exp b := exp_pos b
    exact mul_lt_mul'' hch_lt hsh3_lt hpos1.le hpos2.le
  have hexp_simp : exp b * exp (-b) ^ 3 = exp (-(√2 * π)) := by
    rw [pow_three, ← exp_add, ← exp_add, ← exp_add]
    congr 1
    dsimp only [b]
    field_simp [sqrt_two_ne_zero]
    rw [sqrt_two_sq]
    ring
  have hrat_eq : radialMeasure (β + π) / radialMeasure β =
      (cosh (x + b) / cosh x) * (sinh x / sinh (x + b)) ^ 3 := by
    rw [hg_βpi, hg_β]
    field_simp [sqrt_two_ne_zero, hshx.ne', hchx.ne', hsh_xb.ne']
  rw [hrat_eq, ← hexp_simp]
  exact ⟨hg_β, hg_pos, hprod⟩

end DoubleSpacetimeTheory
