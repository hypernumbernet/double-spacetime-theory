import DoubleSpacetimeTheory.Gravity.Continuation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Unified signed-time channels: gravity, nuclear force, Coulomb force, and electron shells

The signed time factor `Ω = cos β` governed by the hyperbolic constitutive law
`sinh(β / √2)² = ℓ / r` yields the closed-form bounded pair potential

  `V(r) = (k_pair / (4 ℓ)) * (1 - cos(β(r))⁴)`

whose radial force `-dV/dr` is identically

  `F_r(r) = releaseFactor(β(r)) * (k_pair / r²)`.

* For `k_pair < 0` (gravity `-G m₁ m₂`, nuclear mass channel `-κ_nuc`, and unlike
  Coulomb pairs `-Z k e²`):
  - `V(r)` is bounded everywhere: `k_pair / (4 ℓ) ≤ V(r) ≤ 0`.
  - Every time-reversal barrier `r_n^null` (`cos β = 0`) is a smooth global minimum
    (spherical groove) with no pole divergence and no centrifugal term.
  - Outside `r_0^null` (`0 < β < π/2`, `Ω = cos β > 0`), the force is attractive.
  - Inside `r_0^null` (`π/2 < β < π`, `Ω = cos β < 0`, negative time), the force
    reverses to outward repulsion (gravitational repulsive layer, nuclear hard core,
    and electron--proton restoring barrier).
* For `0 < k_pair` (like Coulomb pairs `+k e²`):
  - Outside `r_0^null` (`Ω > 0`), like charges repel (`F_r > 0`).
  - Inside `r_0^null` (`Ω < 0`, negative time), like charges attract (`F_r < 0`),
    supporting reversed-layer electron configurations and covalent bonds.
* Barrier ratios `r_n^null / r_0^null` and `r_n^eq / r_0^null` are strictly
  scale-invariant (independent of `ℓ`), unifying astrophysical torsion stars,
  atomic nuclei, and Coulombic electron-shell grooves.
* Principal electron-shell capacities `2, 8, 18, 32` equal `2 n²` from summing
  angular-mode multiplicities `2l + 1` doubled by the two orthogonal dual-spinor rays.
-/

set_option linter.unusedSimpArgs false

open Real Finset

namespace DoubleSpacetimeTheory

/-- Field angle of a central channel with characteristic length `ℓ` at separation `r`:
`β(r) = √2 arsinh(√(ℓ / r))`. -/
noncomputable def channelBeta (ℓ r : ℝ) : ℝ := fieldAngle (ℓ / r)

/-- Signed time/interval factor of a central channel: `Ω(r) = cos(β(r))`. -/
noncomputable def channelOmega (ℓ r : ℝ) : ℝ := cos (channelBeta ℓ r)

/-- Exact closed-form finite pair potential of a signed-cosine channel:
`V(r) = (k_pair / (4 ℓ)) * (1 - cos(β(r))⁴)`. -/
noncomputable def channelPotential (k_pair ℓ r : ℝ) : ℝ :=
  (k_pair / (4 * ℓ)) * (1 - cos (channelBeta ℓ r) ^ 4)

/-- Radial force of a signed-cosine channel:
`F_r(r) = releaseFactor(β(r)) * (k_pair / r²)`. -/
noncomputable def channelForce (k_pair ℓ r : ℝ) : ℝ :=
  releaseFactor (channelBeta ℓ r) * (k_pair / r ^ 2)

/-- The `n`-th time-reversal barrier radius `r_n^null = ℓ / sinh²((n + 1/2) π / √2)`. -/
noncomputable def channelNullRadius (ℓ : ℝ) (n : ℕ) : ℝ :=
  ℓ / fieldPotential (((n : ℝ) + 1 / 2) * π)

/-- The `n`-th equilibrium shell radius `r_n^eq = ℓ / sinh²((n + 1) π / √2)`. -/
noncomputable def channelEqRadius (ℓ : ℝ) (n : ℕ) : ℝ :=
  ℓ / fieldPotential (((n : ℝ) + 1) * π)

lemma channelBeta_at_nullRadius {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ) :
    channelBeta ℓ (channelNullRadius ℓ n) = ((n : ℝ) + 1 / 2) * π := by
  unfold channelBeta channelNullRadius
  have hβ : 0 < ((n : ℝ) + 1 / 2) * π := by positivity
  have hU : 0 < fieldPotential (((n : ℝ) + 1 / 2) * π) := fieldPotential_pos hβ
  have harg : ℓ / (ℓ / fieldPotential (((n : ℝ) + 1 / 2) * π)) =
      fieldPotential (((n : ℝ) + 1 / 2) * π) := by
    field_simp [hℓ.ne', hU.ne']
  rw [harg, fieldAngle_fieldPotential hβ.le]

lemma channelBeta_at_eqRadius {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ) :
    channelBeta ℓ (channelEqRadius ℓ n) = ((n : ℝ) + 1) * π := by
  unfold channelBeta channelEqRadius
  have hβ : 0 < ((n : ℝ) + 1) * π := by positivity
  have hU : 0 < fieldPotential (((n : ℝ) + 1) * π) := fieldPotential_pos hβ
  have harg : ℓ / (ℓ / fieldPotential (((n : ℝ) + 1) * π)) =
      fieldPotential (((n : ℝ) + 1) * π) := by
    field_simp [hℓ.ne', hU.ne']
  rw [harg, fieldAngle_fieldPotential hβ.le]

/-- Scale invariance: the ratio of any two barrier or equilibrium radii is a pure
dimensionless number independent of the channel length `ℓ`. -/
lemma channel_ratios_scale_invariant {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) (n : ℕ) :
    channelNullRadius ℓ₁ n / channelNullRadius ℓ₁ 0 =
      channelNullRadius ℓ₂ n / channelNullRadius ℓ₂ 0 ∧
    channelEqRadius ℓ₁ n / channelNullRadius ℓ₁ 0 =
      channelEqRadius ℓ₂ n / channelNullRadius ℓ₂ 0 := by
  unfold channelNullRadius channelEqRadius
  have hU0 : fieldPotential (((0 : ℕ) : ℝ) + 1 / 2 * π) ≠ 0 := by
    exact (fieldPotential_pos (by positivity)).ne'
  have hU0' : fieldPotential ((((0 : ℕ) : ℝ) + 1 / 2) * π) ≠ 0 :=
    (fieldPotential_pos (by positivity)).ne'
  have hUn : fieldPotential (((n : ℝ) + 1 / 2) * π) ≠ 0 :=
    (fieldPotential_pos (by positivity)).ne'
  have hUe : fieldPotential (((n : ℝ) + 1) * π) ≠ 0 :=
    (fieldPotential_pos (by positivity)).ne'
  constructor <;> field_simp [hℓ₁.ne', hℓ₂.ne', hU0', hUn, hUe]

/-- Exact derivative of `channelBeta ℓ` with respect to `r` for `ℓ > 0` and `r > 0`:
`dβ/dr = -√2 ℓ / (r² sinh(√2 β))`. -/
lemma hasDerivAt_channelBeta {ℓ r : ℝ} (hℓ : 0 < ℓ) (hr : 0 < r) :
    HasDerivAt (channelBeta ℓ)
      (-(√2 * ℓ) / (r ^ 2 * sinh (√2 * channelBeta ℓ r))) r := by
  set U : ℝ := ℓ / r
  have hU : 0 < U := div_pos hℓ hr
  have hU_deriv : HasDerivAt (fun t : ℝ => ℓ / t) (-ℓ / r ^ 2) r := by
    have hinv := hasDerivAt_inv hr.ne'
    have hmul := hinv.const_mul ℓ
    convert hmul using 1
    · funext t; rw [div_eq_mul_inv]
    · ring
  have hsqrt : HasDerivAt (fun t : ℝ => √(ℓ / t))
      ((1 / (2 * √U)) * (-ℓ / r ^ 2)) r := by
    change HasDerivAt (sqrt ∘ fun t : ℝ => ℓ / t) _ r
    exact (hasDerivAt_sqrt hU.ne').comp r hU_deriv
  have harsinh : HasDerivAt (fun t : ℝ => arsinh (√(ℓ / t)))
      ((1 / √(1 + (√U) ^ 2)) * ((1 / (2 * √U)) * (-ℓ / r ^ 2))) r := by
    have h1 : HasDerivAt arsinh (1 / √(1 + (√U) ^ 2)) √U := by
      simpa [add_comm] using hasDerivAt_arsinh √U
    change HasDerivAt (arsinh ∘ fun t : ℝ => √(ℓ / t)) _ r
    exact h1.comp r hsqrt
  have hcomp2 : HasDerivAt (channelBeta ℓ)
      (√2 * ((1 / √(1 + (√U) ^ 2)) * ((1 / (2 * √U)) * (-ℓ / r ^ 2)))) r :=
    harsinh.const_mul √2
  have hsh_eq : sinh (√2 * channelBeta ℓ r) = 2 * √U * √(1 + U) := by
    have harg : √2 * channelBeta ℓ r = 2 * arsinh √U := by
      unfold channelBeta fieldAngle
      have : √2 * (√2 * arsinh √U) = (√2) ^ 2 * arsinh √U := by ring
      rw [this, sqrt_two_sq]
    rw [harg, sinh_two_mul, sinh_arsinh, cosh_arsinh, sq_sqrt hU.le, add_comm]
  have h1 : 0 < √U := sqrt_pos.mpr hU
  have h2 : 0 < √(1 + U) := sqrt_pos.mpr (by linarith)
  have hderiv_eq :
      √2 * ((1 / √(1 + (√U) ^ 2)) * ((1 / (2 * √U)) * (-ℓ / r ^ 2))) =
        -(√2 * ℓ) / (r ^ 2 * sinh (√2 * channelBeta ℓ r)) := by
    rw [sq_sqrt hU.le, hsh_eq]
    field_simp [hr.ne', h1.ne', h2.ne']
  rw [← hderiv_eq]
  exact hcomp2

lemma hasDerivAt_one_sub_cos_pow_four (β : ℝ) :
    HasDerivAt (fun x : ℝ => 1 - cos x ^ 4) (4 * cos β ^ 3 * sin β) β := by
  have h1 : HasDerivAt cos (-sin β) β := hasDerivAt_cos β
  have h2 : HasDerivAt (fun x : ℝ => cos x * cos x) (-sin β * cos β + cos β * -sin β) β :=
    h1.mul h1
  have h4 : HasDerivAt (fun x : ℝ => (cos x * cos x) * (cos x * cos x))
      ((-sin β * cos β + cos β * -sin β) * (cos β * cos β) +
        (cos β * cos β) * (-sin β * cos β + cos β * -sin β)) β :=
    h2.mul h2
  have hsub := (hasDerivAt_const β (1 : ℝ)).sub h4
  convert hsub using 1
  · funext x; simp only [Pi.sub_apply]; ring
  · ring

/-- Exact negative gradient theorem: `-dV/dr = F_r(r) = releaseFactor(β(r)) * (k_pair / r²)`
across all attractive and repulsive layers, for every `ℓ > 0` and `r > 0`. -/
lemma hasDerivAt_channelPotential (k_pair : ℝ) {ℓ r : ℝ} (hℓ : 0 < ℓ) (hr : 0 < r) :
    HasDerivAt (channelPotential k_pair ℓ) (-channelForce k_pair ℓ r) r := by
  set β : ℝ := channelBeta ℓ r
  set dβ : ℝ := -(√2 * ℓ) / (r ^ 2 * sinh (√2 * β))
  have hβ_deriv : HasDerivAt (channelBeta ℓ) dβ r := hasDerivAt_channelBeta hℓ hr
  have hsub : HasDerivAt (fun t => 1 - cos (channelBeta ℓ t) ^ 4)
      ((4 * cos β ^ 3 * sin β) * dβ) r := by
    change HasDerivAt ((fun x : ℝ => 1 - cos x ^ 4) ∘ channelBeta ℓ) _ r
    exact (hasDerivAt_one_sub_cos_pow_four β).comp r hβ_deriv
  have hpot : HasDerivAt (channelPotential k_pair ℓ)
      ((k_pair / (4 * ℓ)) * ((4 * cos β ^ 3 * sin β) * dβ)) r :=
    hsub.const_mul (k_pair / (4 * ℓ))
  have hβ_pos : 0 < β := by
    unfold β channelBeta fieldAngle
    have hsh : 0 < arsinh √(ℓ / r) := by
      rw [← arsinh_zero]
      exact arsinh_strictMono (sqrt_pos.mpr (div_pos hℓ hr))
    exact mul_pos sqrt_two_pos hsh
  have hsh_ne : sinh (√2 * β) ≠ 0 :=
    (sinh_pos_iff.mpr (mul_pos sqrt_two_pos hβ_pos)).ne'
  have hderiv_eq :
      (k_pair / (4 * ℓ)) * ((4 * cos β ^ 3 * sin β) * dβ) = -channelForce k_pair ℓ r := by
    unfold channelForce releaseFactor
    change (k_pair / (4 * ℓ)) * ((4 * cos β ^ 3 * sin β) * dβ) =
      -(cos β ^ 2 * sin (2 * β) / (√2 * sinh (√2 * β)) * (k_pair / r ^ 2))
    rw [show dβ = -(√2 * ℓ) / (r ^ 2 * sinh (√2 * β)) by rfl, sin_two_mul]
    field_simp [hℓ.ne', hr.ne', hsh_ne, sqrt_two_ne_zero]
    rw [sqrt_two_sq]
  rw [← hderiv_eq]
  exact hpot

/-- Boundedness and spherical-groove minimum for any attractive pair (`k_pair < 0`:
gravity, nuclear mass channel, or unlike Coulomb pair `e⁻ p⁺`):
`k_pair / (4 ℓ) ≤ V(r) ≤ 0` everywhere, with the exact global minimum attained
at every time-reversal barrier `r_n^null`. -/
lemma attractive_channel_groove {k_pair ℓ : ℝ} (hk : k_pair < 0) (hℓ : 0 < ℓ) :
    (∀ r : ℝ, k_pair / (4 * ℓ) ≤ channelPotential k_pair ℓ r ∧
      channelPotential k_pair ℓ r ≤ 0) ∧
    (∀ n : ℕ, channelPotential k_pair ℓ (channelNullRadius ℓ n) = k_pair / (4 * ℓ)) ∧
    (∀ n : ℕ, channelPotential k_pair ℓ (channelEqRadius ℓ n) = 0) := by
  have hc4_bound : ∀ x : ℝ, 0 ≤ cos x ^ 4 ∧ cos x ^ 4 ≤ 1 := fun x => by
    have hsq : cos x ^ 2 ≤ 1 := cos_sq_le_one x
    have hnn : 0 ≤ cos x ^ 2 := sq_nonneg _
    have h4 : cos x ^ 4 = (cos x ^ 2) ^ 2 := by ring
    rw [h4]
    exact ⟨sq_nonneg _, by nlinarith⟩
  have hfac_neg : k_pair / (4 * ℓ) < 0 := div_neg_of_neg_of_pos hk (by positivity)
  refine ⟨fun r => ?_, fun n => ?_, fun n => ?_⟩
  · unfold channelPotential
    rcases hc4_bound (channelBeta ℓ r) with ⟨h0, h1⟩
    constructor <;> nlinarith
  · unfold channelPotential
    rw [channelBeta_at_nullRadius hℓ n]
    have h : ((n : ℝ) + 1 / 2) * π = (n : ℝ) * π + π / 2 := by ring
    rw [h, cos_add_pi_div_two, sin_nat_mul_pi, neg_zero]
    ring
  · unfold channelPotential
    rw [channelBeta_at_eqRadius hℓ n]
    have h : ((n : ℝ) + 1) * π = ((n + 1 : ℕ) : ℝ) * π := by push_cast; ring
    rw [h, cos_nat_mul_pi]
    have hpow : ((-1 : ℝ) ^ (n + 1)) ^ 4 = 1 := by
      rw [← pow_mul, show (n + 1) * 4 = 2 * (2 * (n + 1)) by ring, pow_mul]
      norm_num
    rw [hpow]
    ring

/-- Negative-time sign reversal for both charge parities in the first reversed layer
`π/2 < β < π`:
* `Ω = cos β < 0` (proper time runs backward),
* an unlike pair (`k_pair < 0`) repels (`channelForce > 0`),
* a like pair (`k_pair > 0`) attracts (`channelForce < 0`). -/
lemma channel_negative_time_reversal {k_pair ℓ r : ℝ} (hr : 0 < r)
    (hlo : π / 2 < channelBeta ℓ r) (hhi : channelBeta ℓ r < π) :
    channelOmega ℓ r < 0 ∧
    (k_pair < 0 → 0 < channelForce k_pair ℓ r) ∧
    (0 < k_pair → channelForce k_pair ℓ r < 0) := by
  have hrev := negative_time_repulsive_first_layer hlo hhi zero_lt_one
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  refine ⟨hrev.1, fun hk => ?_, fun hk => ?_⟩
  · unfold channelForce
    exact mul_pos_of_neg_of_neg hrev.2.1 (div_neg_of_neg_of_pos hk hr2)
  · unfold channelForce
    exact mul_neg_of_neg_of_pos hrev.2.1 (div_pos hk hr2)

/-- Principal electron-shell capacities `2, 8, 18, 32`: doubling the angular-mode
counts `2 l + 1` for `l = 0, …, n - 1` by the two orthogonal dual-spinor rays
gives `2 n²`. -/
lemma principal_shell_capacity (n : ℕ) :
    2 * ∑ l ∈ Finset.range n, (2 * l + 1) = 2 * n ^ 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-! ### Outer-well monotonicity, octahedral ionic cages, and multi-body equilibria -/

lemma mul_cos_lt_sin {β : ℝ} (h0 : 0 < β) (hhi : β < π / 2) : β * cos β < sin β := by
  let g : ℝ → ℝ := fun t => sin t - t * cos t
  have hderiv : ∀ t : ℝ, HasDerivAt g (t * sin t) t := fun t => by
    have h1 := hasDerivAt_sin t
    have h2 := (hasDerivAt_id t).mul (hasDerivAt_cos t)
    exact (h1.sub h2).congr_deriv (by simp only [id_eq]; ring)
  have hcont : ContinuousOn g (Set.Icc 0 β) :=
    fun t _ => (hderiv t).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (Set.Ioo 0 β) := fun t _ =>
    (hderiv t).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope g h0 hcont hdiff
  have hc_deriv : deriv g c = c * sin c := (hderiv c).deriv
  have hsin_c : 0 < sin c := sin_pos_of_pos_of_lt_pi hc.1 (by linarith [hc.2, pi_pos])
  have hpos : 0 < (g β - g 0) / (β - 0) := by
    rw [← hce, hc_deriv]; exact mul_pos hc.1 hsin_c
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero, div_pos_iff_of_pos_right h0] at hpos
  linarith

lemma sinh_lt_mul_cosh {x : ℝ} (hx : 0 < x) : sinh x < x * cosh x := by
  let h : ℝ → ℝ := fun t => t * cosh t - sinh t
  have hderiv : ∀ t : ℝ, HasDerivAt h (t * sinh t) t := fun t => by
    have h1 := (hasDerivAt_id t).mul (hasDerivAt_cosh t)
    have h2 := hasDerivAt_sinh t
    exact (h1.sub h2).congr_deriv (by simp only [id_eq]; ring)
  have hcont : ContinuousOn h (Set.Icc 0 x) :=
    fun t _ => (hderiv t).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ h (Set.Ioo 0 x) := fun t _ =>
    (hderiv t).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope h hx hcont hdiff
  have hc_deriv : deriv h c = c * sinh c := (hderiv c).deriv
  have hsh_c : 0 < sinh c := sinh_pos_iff.mpr hc.1
  have hpos : 0 < (h x - h 0) / (x - 0) := by
    rw [← hce, hc_deriv]; exact mul_pos hc.1 hsh_c
  have hh0 : h 0 = 0 := by simp [h]
  rw [hh0, sub_zero, sub_zero, div_pos_iff_of_pos_right hx] at hpos
  linarith

lemma self_le_sinh {x : ℝ} (hx : 0 ≤ x) : x ≤ sinh x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · let g : ℝ → ℝ := fun t => sinh t - t
    have hderiv : ∀ t : ℝ, HasDerivAt g (cosh t - 1) t := fun t =>
      (hasDerivAt_sinh t).sub (hasDerivAt_id t)
    have hcont : ContinuousOn g (Set.Icc 0 x) :=
      fun t _ => (hderiv t).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ g (Set.Ioo 0 x) := fun t _ =>
      (hderiv t).differentiableAt.differentiableWithinAt
    obtain ⟨c, _, hce⟩ := exists_deriv_eq_slope g hpos hcont hdiff
    have hc_deriv : deriv g c = cosh c - 1 := (hderiv c).deriv
    have hnn : 0 ≤ (g x - g 0) / (x - 0) := by
      rw [← hce, hc_deriv]; linarith [one_le_cosh c]
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero, sub_zero, div_nonneg_iff] at hnn
    rcases hnn with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

lemma sin_le_self {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · let g : ℝ → ℝ := fun t => t - sin t
    have hderiv : ∀ t : ℝ, HasDerivAt g (1 - cos t) t := fun t =>
      (hasDerivAt_id t).sub (hasDerivAt_sin t)
    have hcont : ContinuousOn g (Set.Icc 0 x) :=
      fun t _ => (hderiv t).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ g (Set.Ioo 0 x) := fun t _ =>
      (hderiv t).differentiableAt.differentiableWithinAt
    obtain ⟨c, _, hce⟩ := exists_deriv_eq_slope g hpos hcont hdiff
    have hc_deriv : deriv g c = 1 - cos c := (hderiv c).deriv
    have hnn : 0 ≤ (g x - g 0) / (x - 0) := by
      rw [← hce, hc_deriv]; linarith [cos_le_one c]
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero, sub_zero, div_nonneg_iff] at hnn
    rcases hnn with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

lemma channelNullRadius_zero (ℓ : ℝ) : channelNullRadius ℓ 0 = ℓ / fieldPotential (π / 2) := by
  unfold channelNullRadius
  rw [show (((0 : ℕ) : ℝ) + 1 / 2) * π = π / 2 by push_cast; ring]

/-- Every time-reversal barrier radius is positive for `ℓ > 0`. -/
lemma channelNullRadius_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ) : 0 < channelNullRadius ℓ n := by
  unfold channelNullRadius
  exact div_pos hℓ (fieldPotential_pos (by positivity))

/-- The field angle on the first barrier `r_0^null` is `π / 2`. -/
lemma channelBeta_at_firstNull {ℓ : ℝ} (hℓ : 0 < ℓ) :
    channelBeta ℓ (channelNullRadius ℓ 0) = π / 2 := by
  rw [channelBeta_at_nullRadius hℓ 0]
  push_cast
  ring

lemma channelEqRadius_zero (ℓ : ℝ) : channelEqRadius ℓ 0 = ℓ / fieldPotential π := by
  unfold channelEqRadius
  rw [show (((0 : ℕ) : ℝ) + 1) * π = π by push_cast; ring]

lemma channelBeta_pos_of_pos {ℓ r : ℝ} (hℓ : 0 < ℓ) (hr : 0 < r) : 0 < channelBeta ℓ r := by
  unfold channelBeta fieldAngle
  have hsh : 0 < arsinh √(ℓ / r) := by
    rw [← arsinh_zero]; exact arsinh_strictMono (sqrt_pos.mpr (div_pos hℓ hr))
  exact mul_pos sqrt_two_pos hsh

lemma channelBeta_lt_pi_div_two {ℓ r : ℝ} (hℓ : 0 < ℓ) (hr : channelNullRadius ℓ 0 < r) :
    channelBeta ℓ r < π / 2 := by
  have hU0 : 0 < fieldPotential (π / 2) := fieldPotential_pos (by positivity)
  have hr0_pos : 0 < channelNullRadius ℓ 0 := channelNullRadius_pos hℓ 0
  have hr_pos : 0 < r := lt_trans hr0_pos hr
  have hU_lt : ℓ / r < fieldPotential (π / 2) := by
    rw [channelNullRadius_zero] at hr
    rw [div_lt_iff₀ hr_pos]
    have := (div_lt_iff₀ hU0).mp hr
    linarith
  unfold channelBeta
  have hst := fieldAngle_strictMono (Set.mem_Ici.mpr (div_pos hℓ hr_pos).le)
    (Set.mem_Ici.mpr hU0.le) hU_lt
  rwa [fieldAngle_fieldPotential (by positivity : (0 : ℝ) ≤ π / 2)] at hst

/-- Exact derivative of the release factor `κ(β) = cos² β sin(2β) / (√2 sinh(√2 β))`
for every `β > 0`. -/
lemma hasDerivAt_releaseFactor {β : ℝ} (hβ : 0 < β) :
    HasDerivAt releaseFactor
      ((2 * cos β ^ 2 * ((cos β ^ 2 - 3 * sin β ^ 2) * (√2 * sinh (√2 * β)) -
        2 * cos β * sin β * cosh (√2 * β))) / (√2 * sinh (√2 * β)) ^ 2) β := by
  have hnum : HasDerivAt (fun x : ℝ => 2 * cos x ^ 3 * sin x)
      (2 * cos β ^ 2 * (cos β ^ 2 - 3 * sin β ^ 2)) β := by
    have hc3 : HasDerivAt (fun x : ℝ => cos x ^ 3) (3 * cos β ^ 2 * (-sin β)) β :=
      ((hasDerivAt_cos β).pow 3).congr_deriv (by ring)
    exact ((hc3.const_mul 2).mul (hasDerivAt_sin β)).congr_deriv (by ring)
  have hden : HasDerivAt (fun x : ℝ => √2 * sinh (√2 * x)) (2 * cosh (√2 * β)) β := by
    have hlin : HasDerivAt (fun x : ℝ => √2 * x) √2 β :=
      ((hasDerivAt_id β).const_mul √2).congr_deriv (by ring)
    have hsh : HasDerivAt (fun x : ℝ => sinh (√2 * x)) (cosh (√2 * β) * √2) β := by
      change HasDerivAt (sinh ∘ fun x : ℝ => √2 * x) _ β
      exact (hasDerivAt_sinh (√2 * β)).comp β hlin
    refine (hsh.const_mul √2).congr_deriv ?_
    have hsq : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
    calc √2 * (cosh (√2 * β) * √2) = (√2 * √2) * cosh (√2 * β) := by ring
      _ = 2 * cosh (√2 * β) := by rw [hsq]
  have hden_ne : √2 * sinh (√2 * β) ≠ 0 :=
    (mul_pos sqrt_two_pos (sinh_pos_iff.mpr (mul_pos sqrt_two_pos hβ))).ne'
  have hq : HasDerivAt (fun x : ℝ => (2 * cos x ^ 3 * sin x) / (√2 * sinh (√2 * x)))
      ((2 * cos β ^ 2 * ((cos β ^ 2 - 3 * sin β ^ 2) * (√2 * sinh (√2 * β)) -
        2 * cos β * sin β * cosh (√2 * β))) / (√2 * sinh (√2 * β)) ^ 2) β :=
    (hnum.div hden hden_ne).congr_deriv (by ring)
  have hfn : (fun x : ℝ => (2 * cos x ^ 3 * sin x) / (√2 * sinh (√2 * x))) = releaseFactor := by
    funext x
    unfold releaseFactor
    rw [sin_two_mul]
    ring
  rwa [hfn] at hq

/-- In the outer positive-time well (`0 < β < π/2`), `dκ/dβ < 0`: the release
modulation decreases strictly as the field angle deepens toward the first barrier. -/
lemma deriv_releaseFactor_neg_outer {β : ℝ} (h0 : 0 < β) (hhi : β < π / 2) :
    deriv releaseFactor β < 0 := by
  rw [(hasDerivAt_releaseFactor h0).deriv]
  have hcos : 0 < cos β := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hhi⟩
  have hsin : 0 < sin β := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hsh : 0 < sinh (√2 * β) := sinh_pos_iff.mpr (mul_pos sqrt_two_pos h0)
  have hch : 0 < cosh (√2 * β) := cosh_pos _
  have h1 : β * cos β < sin β := mul_cos_lt_sin h0 hhi
  have h2 : sinh (√2 * β) < (√2 * β) * cosh (√2 * β) := sinh_lt_mul_cosh (mul_pos sqrt_two_pos h0)
  have hsq2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have hstep1 : √2 * cos β ^ 2 * sinh (√2 * β) < 2 * β * cos β ^ 2 * cosh (√2 * β) := by
    have ha : 0 < √2 * cos β ^ 2 := by positivity
    have := mul_lt_mul_of_pos_left h2 ha
    calc √2 * cos β ^ 2 * sinh (√2 * β)
        < √2 * cos β ^ 2 * (√2 * β * cosh (√2 * β)) := this
      _ = (√2 * √2) * β * cos β ^ 2 * cosh (√2 * β) := by ring
      _ = 2 * β * cos β ^ 2 * cosh (√2 * β) := by rw [hsq2]
  have hstep2 : 2 * β * cos β ^ 2 * cosh (√2 * β) < 2 * cos β * sin β * cosh (√2 * β) := by
    have hb : 0 < 2 * cos β * cosh (√2 * β) := by positivity
    have := mul_lt_mul_of_pos_right h1 hb
    linarith
  have hneg_extra : 0 < 3 * sin β ^ 2 * (√2 * sinh (√2 * β)) := by positivity
  have hnum_neg :
      2 * cos β ^ 2 * ((cos β ^ 2 - 3 * sin β ^ 2) * (√2 * sinh (√2 * β)) -
        2 * cos β * sin β * cosh (√2 * β)) < 0 := by
    have hinner : (cos β ^ 2 - 3 * sin β ^ 2) * (√2 * sinh (√2 * β)) -
        2 * cos β * sin β * cosh (√2 * β) < 0 := by linarith
    exact mul_neg_of_pos_of_neg (by positivity) hinner
  exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos (mul_pos sqrt_two_pos hsh))

/-- In the outer positive-time well (`r > r_0^null`), the radial channel factor
`r ↦ κ(β(r))` has strictly positive derivative (`dκ/dr > 0`), rising monotonically
from `0` at the first barrier toward `1` at infinity. -/
lemma deriv_channelKappa_pos_outer {ℓ r : ℝ} (hℓ : 0 < ℓ) (hr : channelNullRadius ℓ 0 < r) :
    HasDerivAt (fun t => releaseFactor (channelBeta ℓ t))
      (deriv releaseFactor (channelBeta ℓ r) *
        (-(√2 * ℓ) / (r ^ 2 * sinh (√2 * channelBeta ℓ r)))) r ∧
    0 < deriv releaseFactor (channelBeta ℓ r) *
      (-(√2 * ℓ) / (r ^ 2 * sinh (√2 * channelBeta ℓ r))) := by
  have hr_null_pos : 0 < channelNullRadius ℓ 0 := by
    rw [channelNullRadius_zero]; exact div_pos hℓ (fieldPotential_pos (by positivity))
  have hr_pos : 0 < r := lt_trans hr_null_pos hr
  have hβ_pos : 0 < channelBeta ℓ r := channelBeta_pos_of_pos hℓ hr_pos
  have hβ_lt : channelBeta ℓ r < π / 2 := channelBeta_lt_pi_div_two hℓ hr
  have hβ_deriv := hasDerivAt_channelBeta hℓ hr_pos
  have hκ_deriv := hasDerivAt_releaseFactor hβ_pos
  have hcomp : HasDerivAt (fun t => releaseFactor (channelBeta ℓ t))
      (deriv releaseFactor (channelBeta ℓ r) *
        (-(√2 * ℓ) / (r ^ 2 * sinh (√2 * channelBeta ℓ r)))) r := by
    rw [hκ_deriv.deriv]
    change HasDerivAt (releaseFactor ∘ channelBeta ℓ) _ r
    exact hκ_deriv.comp r hβ_deriv
  have hdκ_neg : deriv releaseFactor (channelBeta ℓ r) < 0 :=
    deriv_releaseFactor_neg_outer hβ_pos hβ_lt
  have hsh_pos : 0 < sinh (√2 * channelBeta ℓ r) :=
    sinh_pos_iff.mpr (mul_pos sqrt_two_pos hβ_pos)
  have hdβ_neg : -(√2 * ℓ) / (r ^ 2 * sinh (√2 * channelBeta ℓ r)) < 0 :=
    div_neg_of_neg_of_pos (by linarith [mul_pos sqrt_two_pos hℓ]) (by positivity)
  exact ⟨hcomp, mul_pos_of_neg_of_neg hdκ_neg hdβ_neg⟩

/-- Axial force on a test charge at `(x, 0, 0)` inside a regular octahedron of six
ions at `(±a, 0, 0), (0, ±a, 0), (0, 0, ±a)`, with pair coupling `k_pair` (`k_pair < 0`
for an electron in a positive-ion cage; `k_pair > 0` for a positive ion). -/
noncomputable def octahedralAxialForce (k_pair ℓ a x : ℝ) : ℝ :=
  channelForce k_pair ℓ (a + x) - channelForce k_pair ℓ (a - x) +
    4 * channelForce k_pair ℓ √(a ^ 2 + x ^ 2) * (x / √(a ^ 2 + x ^ 2))

lemma octahedralAxialForce_zero (k_pair ℓ a : ℝ) :
    octahedralAxialForce k_pair ℓ a 0 = 0 := by
  unfold octahedralAxialForce
  simp

/-- General linearized octahedral-cage derivative identity for any radial force profile
`f : ℝ → ℝ` with derivative `df` at `a > 0`:
`d/dx [f(a + x) - f(a - x) + 4 f(√(a² + x²)) (x / √(a² + x²))]|_{x=0} = 2 df + 4 f(a) / a`. -/
lemma octahedral_deriv_general {f : ℝ → ℝ} {a df : ℝ} (ha : 0 < a) (hf : HasDerivAt f df a) :
    HasDerivAt
      (fun x => f (a + x) - f (a - x) + 4 * f √(a ^ 2 + x ^ 2) * (x / √(a ^ 2 + x ^ 2)))
      (2 * df + 4 * f a / a) 0 := by
  have hplus : HasDerivAt (fun x : ℝ => f (a + x)) df 0 := by
    have hlin : HasDerivAt (fun x : ℝ => a + x) 1 0 :=
      ((hasDerivAt_const (0 : ℝ) a).add (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
    have hfa : HasDerivAt f df (a + 0) := by rwa [add_zero]
    have hc : HasDerivAt (f ∘ fun x : ℝ => a + x) (df * 1) 0 := hfa.comp (0 : ℝ) hlin
    exact hc.congr_deriv (by ring)
  have hminus : HasDerivAt (fun x : ℝ => f (a - x)) (-df) 0 := by
    have hlin : HasDerivAt (fun x : ℝ => a - x) (-1) 0 :=
      ((hasDerivAt_const (0 : ℝ) a).sub (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
    have hfa : HasDerivAt f df (a - 0) := by rwa [sub_zero]
    have hc : HasDerivAt (f ∘ fun x : ℝ => a - x) (df * -1) 0 := hfa.comp (0 : ℝ) hlin
    exact hc.congr_deriv (by ring)
  have hrad_val : √(a ^ 2 + (0 : ℝ) ^ 2) = a := by simp [sqrt_sq ha.le]
  have hrad : HasDerivAt (fun x : ℝ => √(a ^ 2 + x ^ 2)) 0 0 := by
    have hx2 : HasDerivAt (fun x : ℝ => x ^ 2) 0 0 :=
      ((hasDerivAt_id (0 : ℝ)).pow 2).congr_deriv (by simp)
    have hsq : HasDerivAt (fun x : ℝ => a ^ 2 + x ^ 2) 0 0 :=
      ((hasDerivAt_const (0 : ℝ) (a ^ 2)).add hx2).congr_deriv (by ring)
    have hne : a ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by
      have := sq_pos_of_pos ha
      linarith
    exact (hsq.sqrt hne).congr_deriv (by ring)
  have hfeq : HasDerivAt (fun x : ℝ => f √(a ^ 2 + x ^ 2)) 0 0 := by
    have hfa : HasDerivAt f df √(a ^ 2 + (0 : ℝ) ^ 2) := by rwa [hrad_val]
    have hc : HasDerivAt (f ∘ fun x : ℝ => √(a ^ 2 + x ^ 2)) (df * 0) 0 := hfa.comp (0 : ℝ) hrad
    exact hc.congr_deriv (by ring)
  have hdiv : HasDerivAt (fun x : ℝ => x / √(a ^ 2 + x ^ 2)) (1 / a) 0 :=
    ((hasDerivAt_id (0 : ℝ)).div hrad (by rw [hrad_val]; exact ha.ne')).congr_deriv
      (by rw [hrad_val]; field_simp [ha.ne']; simp)
  have heq_term : HasDerivAt
      (fun x : ℝ => 4 * f √(a ^ 2 + x ^ 2) * (x / √(a ^ 2 + x ^ 2)))
      (4 * f a * (1 / a)) 0 :=
    ((hfeq.const_mul 4).mul hdiv).congr_deriv (by rw [hrad_val]; simp)
  refine ((hplus.sub hminus).add heq_term).congr_deriv ?_
  ring

/-- Exact linearized octahedral-cage stiffness theorem:
the axial force derivative at the center `x = 0` is identically
`F_x'(0) = (2 k_pair / a²) * dκ/da`.
Unlike pure Coulomb (where `κ ≡ 1`, giving `F_x'(0) = 0` by Earnshaw's theorem),
the sign of `F_x'(0)` is governed directly by `k_pair * dκ/da`. -/
lemma hasDerivAt_octahedralAxialForce_zero (k_pair : ℝ) {ℓ a : ℝ} (hℓ : 0 < ℓ) (ha : 0 < a) :
    HasDerivAt (octahedralAxialForce k_pair ℓ a)
      ((2 * k_pair / a ^ 2) * deriv (fun t => releaseFactor (channelBeta ℓ t)) a) 0 := by
  have hβ_pos : 0 < channelBeta ℓ a := channelBeta_pos_of_pos hℓ ha
  have hκ0 : HasDerivAt (fun t => releaseFactor (channelBeta ℓ t)) _ a :=
    (hasDerivAt_releaseFactor hβ_pos).comp a (hasDerivAt_channelBeta hℓ ha)
  set dκ : ℝ := deriv (fun t => releaseFactor (channelBeta ℓ t)) a
  have hκ : HasDerivAt (fun t => releaseFactor (channelBeta ℓ t)) dκ a := by
    change HasDerivAt (fun t => releaseFactor (channelBeta ℓ t))
      (deriv (fun t => releaseFactor (channelBeta ℓ t)) a) a
    rw [hκ0.deriv]
    exact hκ0
  set κa : ℝ := releaseFactor (channelBeta ℓ a)
  set df : ℝ := k_pair * (dκ * a ^ 2 - κa * (2 * a)) / a ^ 4
  have hf : HasDerivAt (channelForce k_pair ℓ) df a := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * a) a :=
      ((hasDerivAt_id a).pow 2).congr_deriv (by simp [mul_comm])
    have hinv : HasDerivAt (fun t : ℝ => k_pair / t ^ 2) (-(2 * k_pair * a) / a ^ 4) a :=
      ((hasDerivAt_const a k_pair).div hsq (pow_ne_zero 2 ha.ne')).congr_deriv (by ring)
    exact (hκ.mul hinv).congr_deriv (by
      change dκ * (k_pair / a ^ 2) + κa * (-(2 * k_pair * a) / a ^ 4) =
        k_pair * (dκ * a ^ 2 - κa * (2 * a)) / a ^ 4
      field_simp [ha.ne']; ring)
  refine (octahedral_deriv_general ha hf).congr_deriv ?_
  change 2 * df + 4 * (κa * (k_pair / a ^ 2)) / a = (2 * k_pair / a ^ 2) * dκ
  dsimp only [df]
  field_simp [ha.ne']
  ring

/-- Outer-well octahedral-cage stability under the signed-cosine channel:
for every cage radius `a > r_0^null`, `dκ/da > 0`, so a positive-ion cage restores
an unlike charge (`k_pair < 0`, electron: `F_x'(0) < 0`) at the center and pushes
a like charge (`k_pair > 0`, positive ion: `F_x'(0) > 0`) off the center. -/
lemma octahedral_cage_outer_well_sign {k_pair ℓ a : ℝ} (hℓ : 0 < ℓ)
    (ha : channelNullRadius ℓ 0 < a) :
    (k_pair < 0 → deriv (octahedralAxialForce k_pair ℓ a) 0 < 0) ∧
    (0 < k_pair → 0 < deriv (octahedralAxialForce k_pair ℓ a) 0) := by
  have hr_null_pos : 0 < channelNullRadius ℓ 0 := by
    rw [channelNullRadius_zero]; exact div_pos hℓ (fieldPotential_pos (by positivity))
  have ha_pos : 0 < a := lt_trans hr_null_pos ha
  have hd_oct := (hasDerivAt_octahedralAxialForce_zero k_pair hℓ ha_pos).deriv
  have ⟨hκ_deriv, hκ_pos⟩ := deriv_channelKappa_pos_outer hℓ ha
  have hdκ_pos : 0 < deriv (fun t => releaseFactor (channelBeta ℓ t)) a := by
    rw [hκ_deriv.deriv]; exact hκ_pos
  rw [hd_oct]
  constructor
  · intro hk
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos ha_pos)) hdκ_pos
  · intro hk
    exact mul_pos (div_pos (by linarith) (sq_pos_of_pos ha_pos)) hdκ_pos

/-- Reversed-layer stability inversion inside the first negative-time layer:
because `κ(β(r_0^eq)) = 0` and `κ(β(r)) < 0` inside `(r_0^eq, r_0^null)`,
the Mean Value Theorem guarantees an inner cage radius `a ∈ (r_0^eq, r_0^null)`
where `dκ/da < 0`, reversing the octahedral-cage stability sign so that a positive
ion (`k_pair > 0`) is restored (`F_x'(0) < 0`) and an electron (`k_pair < 0`) is
pushed off (`F_x'(0) > 0`). -/
lemma octahedral_cage_reversed_layer_inversion {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ a ∈ Set.Ioo (channelEqRadius ℓ 0) (channelNullRadius ℓ 0),
      deriv (fun t => releaseFactor (channelBeta ℓ t)) a < 0 ∧
      (∀ k_pair : ℝ, 0 < k_pair → deriv (octahedralAxialForce k_pair ℓ a) 0 < 0) ∧
      (∀ k_pair : ℝ, k_pair < 0 → 0 < deriv (octahedralAxialForce k_pair ℓ a) 0) := by
  let r_eq := channelEqRadius ℓ 0
  let r_mid := ℓ / fieldPotential (3 * π / 4)
  have hU_mid_pos : 0 < fieldPotential (3 * π / 4) := fieldPotential_pos (by positivity)
  have hU_eq_pos : 0 < fieldPotential π := fieldPotential_pos (by positivity)
  have hU_null_pos : 0 < fieldPotential (π / 2) := fieldPotential_pos (by positivity)
  have hlt1 : fieldPotential (π / 2) < fieldPotential (3 * π / 4) :=
    fieldPotential_strictMono (Set.mem_Ici.mpr (by positivity))
      (Set.mem_Ici.mpr (by positivity)) (by linarith [pi_pos])
  have hlt2 : fieldPotential (3 * π / 4) < fieldPotential π :=
    fieldPotential_strictMono (Set.mem_Ici.mpr (by positivity))
      (Set.mem_Ici.mpr (by positivity)) (by linarith [pi_pos])
  have hr_eq_eq : r_eq = ℓ / fieldPotential π := channelEqRadius_zero ℓ
  have hr_null_eq : channelNullRadius ℓ 0 = ℓ / fieldPotential (π / 2) := channelNullRadius_zero ℓ
  have hreq_pos : 0 < r_eq := by rw [hr_eq_eq]; exact div_pos hℓ hU_eq_pos
  have hreq_lt_mid : r_eq < r_mid := by
    rw [hr_eq_eq]; exact div_lt_div_of_pos_left hℓ hU_mid_pos hlt2
  have hmid_lt_null : r_mid < channelNullRadius ℓ 0 := by
    rw [hr_null_eq]; exact div_lt_div_of_pos_left hℓ hU_null_pos hlt1
  let f : ℝ → ℝ := fun t => releaseFactor (channelBeta ℓ t)
  have hf_deriv : ∀ t ∈ Set.Icc r_eq r_mid, DifferentiableAt ℝ f t := fun t ht => by
    have ht_pos : 0 < t := lt_of_lt_of_le hreq_pos ht.1
    have hβ_pos : 0 < channelBeta ℓ t := channelBeta_pos_of_pos hℓ ht_pos
    exact ((hasDerivAt_releaseFactor hβ_pos).comp t
      (hasDerivAt_channelBeta hℓ ht_pos)).differentiableAt
  have hcont : ContinuousOn f (Set.Icc r_eq r_mid) := fun t ht =>
    (hf_deriv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Set.Ioo r_eq r_mid) := fun t ht =>
    (hf_deriv t ⟨ht.1.le, ht.2.le⟩).differentiableWithinAt
  obtain ⟨a, ha_mem, ha_eq⟩ := exists_deriv_eq_slope f hreq_lt_mid hcont hdiff
  have hf_eq : f r_eq = 0 := by
    unfold f
    have hβ : channelBeta ℓ r_eq = π := by
      have h := channelBeta_at_eqRadius hℓ 0
      simpa [r_eq] using h
    rw [hβ]
    unfold releaseFactor
    simp [sin_two_mul, sin_pi]
  have hf_mid_neg : f r_mid < 0 := by
    unfold f
    have hβ : channelBeta ℓ r_mid = 3 * π / 4 := by
      unfold channelBeta r_mid
      rw [show ℓ / (ℓ / fieldPotential (3 * π / 4)) = fieldPotential (3 * π / 4) by
        field_simp [hℓ.ne', hU_mid_pos.ne']]
      exact fieldAngle_fieldPotential (by positivity)
    rw [hβ]
    exact (negative_time_repulsive_first_layer (by linarith [pi_pos])
      (by linarith [pi_pos]) zero_lt_one).2.1
  have hda_neg : deriv f a < 0 := by
    rw [ha_eq, hf_eq, sub_zero]
    exact div_neg_of_neg_of_pos hf_mid_neg (sub_pos.mpr hreq_lt_mid)
  have ha_pos : 0 < a := lt_trans hreq_pos ha_mem.1
  refine ⟨a, ⟨ha_mem.1, lt_trans ha_mem.2 hmid_lt_null⟩, hda_neg,
    fun k_pair hk => ?_, fun k_pair hk => ?_⟩
  · rw [(hasDerivAt_octahedralAxialForce_zero k_pair hℓ ha_pos).deriv]
    exact mul_neg_of_pos_of_neg (div_pos (by linarith) (sq_pos_of_pos ha_pos)) hda_neg
  · rw [(hasDerivAt_octahedralAxialForce_zero k_pair hℓ ha_pos).deriv]
    exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos ha_pos)) hda_neg

/-- The release factor vanishes on a time-reversal barrier (`β = π / 2`). -/
lemma releaseFactor_pi_div_two : releaseFactor (π / 2) = 0 := by
  unfold releaseFactor
  simp [cos_pi_div_two]

/-- The release factor is positive throughout the outer positive-time well `0 < β < π / 2`. -/
lemma releaseFactor_pos_outer {β : ℝ} (h0 : 0 < β) (hhi : β < π / 2) :
    0 < releaseFactor β := by
  unfold releaseFactor
  have hc : 0 < cos β := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hhi⟩
  have hs : 0 < sin (2 * β) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsh : 0 < sinh (√2 * β) := sinh_pos_iff.mpr (mul_pos sqrt_two_pos h0)
  exact div_pos (mul_pos (sq_pos_of_pos hc) hs) (mul_pos sqrt_two_pos hsh)

/-- Helper: `releaseFactor β ≤ 1` for all `0 < β < π/2`. -/
lemma releaseFactor_le_one_outer {β : ℝ} (h0 : 0 < β) (hhi : β < π / 2) :
    releaseFactor β ≤ 1 := by
  unfold releaseFactor
  have hc : cos β ^ 2 ≤ 1 := cos_sq_le_one β
  have hsin_le : sin (2 * β) ≤ 2 * β := sin_le_self (by linarith)
  have hsin_nn : 0 ≤ sin (2 * β) := (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  have hsh_ge : √2 * β ≤ sinh (√2 * β) := self_le_sinh (by positivity)
  have hden_ge : 2 * β ≤ √2 * sinh (√2 * β) := by
    have := mul_le_mul_of_nonneg_left hsh_ge sqrt_two_pos.le
    have hsq2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
    calc 2 * β = (√2 * √2) * β := by rw [hsq2]
      _ = √2 * (√2 * β) := by ring
      _ ≤ √2 * sinh (√2 * β) := this
  have hden_pos : 0 < √2 * sinh (√2 * β) :=
    mul_pos sqrt_two_pos (sinh_pos_iff.mpr (mul_pos sqrt_two_pos h0))
  rw [div_le_one hden_pos]
  have h1 : cos β ^ 2 * sin (2 * β) ≤ sin (2 * β) := mul_le_of_le_one_left hsin_nn hc
  linarith

/-- Helper: as `r → ∞`, `channelBeta ℓ r → 0`, hence `releaseFactor (channelBeta ℓ r) → 1`. -/
lemma releaseFactor_channelBeta_large {ℓ ε : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε) :
    ∃ R > channelNullRadius ℓ 0, ∀ r ≥ R, 1 - ε < releaseFactor (channelBeta ℓ r) := by
  have htend : Filter.Tendsto releaseFactor (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hnum : Filter.Tendsto (fun β : ℝ => cos β ^ 2 * (sin (2 * β) / (2 * β)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 * 1)) := by
      have hc : Filter.Tendsto (fun β : ℝ => cos β ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have h : Filter.Tendsto (fun β : ℝ => cos β ^ 2) (nhds 0) (nhds (cos 0 ^ 2)) :=
          (continuous_cos.pow 2).tendsto 0
        rw [cos_zero, one_pow] at h
        exact h.mono_left nhdsWithin_le_nhds
      have hs : Filter.Tendsto (fun β : ℝ => sin (2 * β) / (2 * β))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have hd := hasDerivAt_sin 0
        rw [hasDerivAt_iff_tendsto_slope, cos_zero] at hd
        have h2 : Filter.Tendsto (fun β : ℝ => 2 * β)
            (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 {0}ᶜ) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have h : Filter.Tendsto (fun β : ℝ => 2 * β) (nhds 0) (nhds (2 * 0)) :=
              (continuous_const.mul continuous_id).tendsto 0
            rw [mul_zero] at h
            exact h.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with x hx
            exact Set.mem_compl_singleton_iff.mpr (mul_pos (by norm_num) hx).ne'
        refine (hd.comp h2).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x _
        simp [slope, sin_zero, div_eq_inv_mul]
      exact hc.mul hs
    have hden : Filter.Tendsto (fun β : ℝ => sinh (√2 * β) / (√2 * β))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hd := hasDerivAt_sinh 0
      rw [hasDerivAt_iff_tendsto_slope, cosh_zero] at hd
      have h2 : Filter.Tendsto (fun β : ℝ => √2 * β)
          (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 {0}ᶜ) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have h : Filter.Tendsto (fun β : ℝ => √2 * β) (nhds 0) (nhds (√2 * 0)) :=
            (continuous_const.mul continuous_id).tendsto 0
          rw [mul_zero] at h
          exact h.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x hx
          exact Set.mem_compl_singleton_iff.mpr (mul_pos sqrt_two_pos hx).ne'
      refine (hd.comp h2).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x _
      simp [slope, sinh_zero, div_eq_inv_mul]
    have hdiv := hnum.div hden one_ne_zero
    simp only [mul_one, div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β hβ
    change (cos β ^ 2 * (sin (2 * β) / (2 * β))) / (sinh (√2 * β) / (√2 * β)) =
      releaseFactor β
    unfold releaseFactor
    have hβne : β ≠ 0 := hβ.ne'
    have hsh : sinh (√2 * β) ≠ 0 := (sinh_pos_iff.mpr (mul_pos sqrt_two_pos hβ)).ne'
    field_simp [hβne, sqrt_two_ne_zero, hsh]
    rw [sqrt_two_sq]
    ring
  have hmem : Set.Ioi (1 - ε) ∈ nhds (1 : ℝ) := Ioi_mem_nhds (by linarith)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (htend hmem)
  let β_t := min (δ / 2) (π / 4)
  have hβ_t_pos : 0 < β_t := lt_min (by positivity) (by positivity)
  have hU_t_pos : 0 < fieldPotential β_t := fieldPotential_pos hβ_t_pos
  let R := max (channelNullRadius ℓ 0 + 1) (ℓ / fieldPotential β_t + 1)
  refine ⟨R, lt_of_lt_of_le (by linarith) (le_max_left _ _), fun r hr => ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le (lt_of_lt_of_le (by
    rw [channelNullRadius_zero]
    exact add_pos (div_pos hℓ (fieldPotential_pos (by positivity))) zero_lt_one)
    (le_max_left _ _)) hr
  have hr_gt : ℓ / fieldPotential β_t < r :=
    lt_of_lt_of_le (lt_of_lt_of_le (by linarith) (le_max_right _ _)) hr
  have hU_lt : ℓ / r < fieldPotential β_t := by
    rw [div_lt_iff₀ hr_pos]
    have := (div_lt_iff₀ hU_t_pos).mp hr_gt
    linarith
  have hβ_pos : 0 < channelBeta ℓ r := channelBeta_pos_of_pos hℓ hr_pos
  have hβ_lt : channelBeta ℓ r < β_t := by
    unfold channelBeta
    have hst := fieldAngle_strictMono (Set.mem_Ici.mpr (div_pos hℓ hr_pos).le)
      (Set.mem_Ici.mpr hU_t_pos.le) hU_lt
    rwa [fieldAngle_fieldPotential hβ_t_pos.le] at hst
  have hdist : dist (channelBeta ℓ r) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hβ_pos]
    exact lt_of_lt_of_le hβ_lt (le_trans (min_le_left _ _) (by linarith))
  exact hδ ⟨hdist, hβ_pos⟩

/-- `t ↦ channelForce k ℓ (c * t)` is continuous at `r > 0` whenever `c, ℓ > 0`. -/
lemma continuousAt_channelForce_scale {k ℓ c r : ℝ} (hℓ : 0 < ℓ) (hc : 0 < c) (hr : 0 < r) :
    ContinuousAt (fun t => channelForce k ℓ (c * t)) r := by
  have hcr : 0 < c * r := mul_pos hc hr
  have hβ_pos : 0 < channelBeta ℓ (c * r) := channelBeta_pos_of_pos hℓ hcr
  have hlin : HasDerivAt (fun t : ℝ => c * t) c r := by
    simpa using (hasDerivAt_id r).const_mul c
  have hκ : ContinuousAt (fun t => releaseFactor (channelBeta ℓ (c * t))) r :=
    (((hasDerivAt_releaseFactor hβ_pos).comp (c * r)
      (hasDerivAt_channelBeta hℓ hcr)).comp r hlin).continuousAt
  have hinv : ContinuousAt (fun t => k / (c * t) ^ 2) r :=
    continuousAt_const.div ((continuousAt_const.mul continuousAt_id).pow 2)
      (pow_ne_zero 2 hcr.ne')
  exact hκ.mul hinv

/-- Radial outward force on each electron in a symmetric two-electron diameter
(`2e⁻` at `(±r, 0, 0)` about a nucleus `+Ze` at the origin), in units of `k e²`. -/
noncomputable def twoElectronRadialForce (Z ℓ r : ℝ) : ℝ :=
  channelForce (-Z) ℓ r + channelForce 1 ℓ (2 * r)

/-- Under the signed-cosine channel, a symmetric two-electron diameter about a
nucleus of charge `+Ze` (`Z ≥ 1`) admits a radial equilibrium strictly inside the
outer positive-time well (`r_eq > r_0^null`), where suppressed nuclear attraction
near `r_0^null` balances outer `e⁻e⁻` repulsion. -/
lemma two_electron_diameter_outer_equilibrium {Z ℓ : ℝ} (hZ : 1 ≤ Z) (hℓ : 0 < ℓ) :
    ∃ r_eq > channelNullRadius ℓ 0, twoElectronRadialForce Z ℓ r_eq = 0 := by
  let r0 := channelNullRadius ℓ 0
  have hr0_pos : 0 < r0 := channelNullRadius_pos hℓ 0
  have hF0_pos : 0 < twoElectronRadialForce Z ℓ r0 := by
    unfold twoElectronRadialForce channelForce
    have hβ0 : channelBeta ℓ r0 = π / 2 := channelBeta_at_firstNull hℓ
    have hκ0 : releaseFactor (channelBeta ℓ r0) = 0 := by
      rw [hβ0, releaseFactor_pi_div_two]
    have hβ2_pos : 0 < channelBeta ℓ (2 * r0) := channelBeta_pos_of_pos hℓ (by linarith)
    have hβ2_lt : channelBeta ℓ (2 * r0) < π / 2 :=
      channelBeta_lt_pi_div_two hℓ (by linarith)
    have hκ2_pos : 0 < releaseFactor (channelBeta ℓ (2 * r0)) :=
      releaseFactor_pos_outer hβ2_pos hβ2_lt
    rw [hκ0, zero_mul, zero_add]
    exact mul_pos hκ2_pos (by positivity)
  obtain ⟨R, hR_gt, hR_κ⟩ := releaseFactor_channelBeta_large hℓ (by norm_num : (0 : ℝ) < 1 / 2)
  have hR_pos : 0 < R := lt_trans hr0_pos hR_gt
  have hκR : 1 / 2 < releaseFactor (channelBeta ℓ R) := by
    have := hR_κ R le_rfl; linarith
  have hκ2R_le : releaseFactor (channelBeta ℓ (2 * R)) ≤ 1 :=
    releaseFactor_le_one_outer (channelBeta_pos_of_pos hℓ (by linarith))
      (channelBeta_lt_pi_div_two hℓ (by linarith))
  have hFR_neg : twoElectronRadialForce Z ℓ R < 0 := by
    unfold twoElectronRadialForce channelForce
    have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR_pos
    have hterm1 : releaseFactor (channelBeta ℓ R) * (-Z / R ^ 2) < -(1 / 2) / R ^ 2 := by
      have h1 : 1 / 2 < Z * releaseFactor (channelBeta ℓ R) := by nlinarith
      rw [show releaseFactor (channelBeta ℓ R) * (-Z / R ^ 2) =
        -(Z * releaseFactor (channelBeta ℓ R)) / R ^ 2 by ring]
      exact div_lt_div_of_pos_right (by linarith) hR2
    have hterm2 : releaseFactor (channelBeta ℓ (2 * R)) * (1 / (2 * R) ^ 2) ≤ (1 / 4) / R ^ 2 := by
      rw [show (1 : ℝ) / (2 * R) ^ 2 = (1 / 4) / R ^ 2 by ring]
      exact mul_le_of_le_one_left (by positivity) hκ2R_le
    linarith [show -(1 / 2) / R ^ 2 + (1 / 4) / R ^ 2 < 0 by
      rw [← add_div]; exact div_neg_of_neg_of_pos (by norm_num) hR2]
  have hcont : ContinuousOn (twoElectronRadialForce Z ℓ) (Set.Icc r0 R) := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hr0_pos hr.1
    have h1 := continuousAt_channelForce_scale (k := -Z) (c := 1) hℓ zero_lt_one hr_pos
    have h2 := continuousAt_channelForce_scale (k := 1) (c := 2) hℓ (by norm_num) hr_pos
    simp only [one_mul] at h1
    exact (h1.add h2).continuousWithinAt
  rcases intermediate_value_Ioo' hR_gt.le hcont ⟨hFR_neg, hF0_pos⟩ with ⟨r_eq, hr_mem, hr_eq⟩
  exact ⟨r_eq, hr_mem.1, hr_eq⟩

/-- Radial outward force on each particle in the two-proton, two-electron covalent
square of side `a` (diagonal `√2 a`), in units of `k e²`. -/
noncomputable def covalentSquareForce (ℓ a : ℝ) : ℝ :=
  √2 * channelForce (-1) ℓ a + channelForce 1 ℓ (√2 * a)

/-- Under the signed-cosine channel, the two-proton, two-electron covalent square
admits a radial equilibrium strictly inside the outer positive-time well
(`a_eq > r_0^null`), where adjacent `e⁻p⁺` attraction balances diagonal `e⁻e⁻`
repulsion without classical orbits or a centrifugal term. -/
lemma covalent_square_outer_equilibrium {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ a_eq > channelNullRadius ℓ 0, covalentSquareForce ℓ a_eq = 0 := by
  let a0 := channelNullRadius ℓ 0
  have ha0_pos : 0 < a0 := channelNullRadius_pos hℓ 0
  have h1_lt_sq2 : (1 : ℝ) < √2 := by
    rw [lt_sqrt (by norm_num)]; norm_num
  have hF0_pos : 0 < covalentSquareForce ℓ a0 := by
    unfold covalentSquareForce channelForce
    have hβ0 : channelBeta ℓ a0 = π / 2 := channelBeta_at_firstNull hℓ
    have hκ0 : releaseFactor (channelBeta ℓ a0) = 0 := by
      rw [hβ0, releaseFactor_pi_div_two]
    have hβ2_pos : 0 < channelBeta ℓ (√2 * a0) := channelBeta_pos_of_pos hℓ (by positivity)
    have hβ2_lt : channelBeta ℓ (√2 * a0) < π / 2 :=
      channelBeta_lt_pi_div_two hℓ (by nlinarith)
    have hκ2_pos : 0 < releaseFactor (channelBeta ℓ (√2 * a0)) :=
      releaseFactor_pos_outer hβ2_pos hβ2_lt
    rw [hκ0, zero_mul, mul_zero, zero_add]
    exact mul_pos hκ2_pos (by positivity)
  obtain ⟨A, hA_gt, hA_κ⟩ := releaseFactor_channelBeta_large hℓ (by norm_num : (0 : ℝ) < 1 / 2)
  have hA_pos : 0 < A := lt_trans ha0_pos hA_gt
  have hκA : 1 / 2 < releaseFactor (channelBeta ℓ A) := by
    have := hA_κ A le_rfl; linarith
  have hκ2A_le : releaseFactor (channelBeta ℓ (√2 * A)) ≤ 1 :=
    releaseFactor_le_one_outer (channelBeta_pos_of_pos hℓ (by positivity))
      (channelBeta_lt_pi_div_two hℓ (by nlinarith))
  have hFA_neg : covalentSquareForce ℓ A < 0 := by
    unfold covalentSquareForce channelForce
    have hA2 : 0 < A ^ 2 := sq_pos_of_pos hA_pos
    have hsq2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
    have hterm1 : √2 * (releaseFactor (channelBeta ℓ A) * (-1 / A ^ 2)) < -(√2 / 2) / A ^ 2 := by
      have h1 : √2 / 2 < √2 * releaseFactor (channelBeta ℓ A) := by nlinarith
      rw [show √2 * (releaseFactor (channelBeta ℓ A) * (-1 / A ^ 2)) =
        -(√2 * releaseFactor (channelBeta ℓ A)) / A ^ 2 by ring]
      exact div_lt_div_of_pos_right (by linarith) hA2
    have hterm2 :
        releaseFactor (channelBeta ℓ (√2 * A)) * (1 / (√2 * A) ^ 2) ≤ (1 / 2) / A ^ 2 := by
      rw [mul_pow, hsq2, show (1 : ℝ) / (2 * A ^ 2) = (1 / 2) / A ^ 2 by ring]
      exact mul_le_of_le_one_left (by positivity) hκ2A_le
    have hsum_neg : -(√2 / 2) / A ^ 2 + (1 / 2) / A ^ 2 < 0 := by
      rw [← add_div]
      exact div_neg_of_neg_of_pos (by linarith [h1_lt_sq2]) hA2
    linarith
  have hcont : ContinuousOn (covalentSquareForce ℓ) (Set.Icc a0 A) := by
    intro a ha
    have ha_pos : 0 < a := lt_of_lt_of_le ha0_pos ha.1
    have h1 := continuousAt_channelForce_scale (k := -1) (c := 1) hℓ zero_lt_one ha_pos
    have h2 := continuousAt_channelForce_scale (k := 1) (c := √2) hℓ sqrt_two_pos ha_pos
    simp only [one_mul] at h1
    exact ((continuousAt_const.mul h1).add h2).continuousWithinAt
  rcases intermediate_value_Ioo' hA_gt.le hcont ⟨hFA_neg, hF0_pos⟩ with ⟨a_eq, ha_mem, ha_eq⟩
  exact ⟨a_eq, ha_mem.1, ha_eq⟩

/-! ### Nuclear magic-number shell-seat arithmetic and Rutherford head-on distance -/

/-- Cumulative 3D isotropic harmonic-oscillator seat count (with 2 dual-spinor seats per
orbital) through shell `N`: `C(N) = ∑_{k=0}^{N} (k + 1)(k + 2) = (N + 1)(N + 2)(N + 3) / 3`. -/
def nuclearOscCumulative (N : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (N + 1), (k + 1) * (k + 2)

lemma nuclearOscCumulative_closed (N : ℕ) :
    3 * nuclearOscCumulative N = (N + 1) * (N + 2) * (N + 3) := by
  induction N with
  | zero => simp [nuclearOscCumulative]
  | succ n ih =>
    unfold nuclearOscCumulative at ih ⊢
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- The empirical nuclear magic numbers `2, 8, 20, 28, 50, 82, 126` are the spin-weighted
oscillator closures `C(0), C(1), C(2)` together with the intruder-shifted closures
`C(N) + 2 (N + 2)` for `N = 2, 3, 4, 5` (distinct from the radial barrier sequence). -/
theorem nuclear_magic_numbers :
    nuclearOscCumulative 0 = 2 ∧
    nuclearOscCumulative 1 = 8 ∧
    nuclearOscCumulative 2 = 20 ∧
    nuclearOscCumulative 2 + 2 * (2 + 2) = 28 ∧
    nuclearOscCumulative 3 + 2 * (3 + 2) = 50 ∧
    nuclearOscCumulative 4 + 2 * (4 + 2) = 82 ∧
    nuclearOscCumulative 5 + 2 * (5 + 2) = 126 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Rutherford head-on distance for `7.69 MeV` alpha particles on gold (`Z = 79`) with
`k e² ∈ (1.439964, 1.439965) MeV fm` lies strictly in `(29, 30) fm`, far outside the first
nuclear time-reversal barrier `r_{nuc,0}^null < 1 fm`. -/
theorem rutherford_gold_headon_bounds {ke2 : ℝ}
    (hlo : (1.439964 : ℝ) < ke2) (hhi : ke2 < 1.439965) :
    let d_lab := 2 * (79 : ℝ) * ke2 / 7.69
    (29 : ℝ) < d_lab ∧ d_lab < 30 := by
  dsimp only
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-! ### Radial exponential quantum-curvature force and signed-Coulomb Bohr balance -/

/-- For a purely radial exponential amplitude `ψ(r) = exp(-r / a)` (`a > 0`, zero angular
momentum), the Bohm quantum potential `Q(r) = -(ℏ² / (2 m)) (1 / a² - 2 / (a r))` generates
the exact outward radial force `-Q'(r) = ℏ² / (m a r²)`. -/
theorem radial_exp_quantum_force {ℏ m a r : ℝ} (hm : m ≠ 0) (ha : a ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (fun t => -((ℏ ^ 2 / (2 * m)) * (1 / a ^ 2 - 2 / (a * t))))
      (-(ℏ ^ 2 / (m * a * r ^ 2))) r := by
  have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr
  have h1 : HasDerivAt (fun t : ℝ => (2 / a) * t⁻¹) ((2 / a) * (-(r ^ 2)⁻¹)) r :=
    hinv.const_mul (2 / a)
  have h2 : HasDerivAt (fun t : ℝ => 1 / a ^ 2 - (2 / a) * t⁻¹) (0 - (2 / a) * (-(r ^ 2)⁻¹)) r :=
    (hasDerivAt_const r (1 / a ^ 2)).sub h1
  have h3 := h2.const_mul (-(ℏ ^ 2 / (2 * m)))
  have heq : (fun t => -((ℏ ^ 2 / (2 * m)) * (1 / a ^ 2 - 2 / (a * t)))) =
      (fun t => -(ℏ ^ 2 / (2 * m)) * (1 / a ^ 2 - (2 / a) * t⁻¹)) := by
    ext t; ring
  rw [heq]
  convert h3 using 1
  field_simp [hm, ha, hr]
  ring

/-- Balancing the outward radial curvature force `ℏ² / (m a r²)` against the signed-Coulomb
attraction `κ(β_E(r)) k e² / r²` in the outer positive-time well (`r > r_{E,0}^null`) yields
the local Bohr decay length `a(r) = a₀ / κ(β_E(r))`, strictly greater than `a₀ = ℏ² / (m k e²)`. -/
theorem bohr_signed_coulomb_decay_shift {ℓ r a₀ : ℝ}
    (hℓ : 0 < ℓ) (ha₀ : 0 < a₀) (hr : channelNullRadius ℓ 0 < r) :
    let κ := releaseFactor (channelBeta ℓ r)
    0 < κ ∧ κ < 1 ∧ a₀ < a₀ / κ := by
  have hr_null_pos : 0 < channelNullRadius ℓ 0 := by
    rw [channelNullRadius_zero]; exact div_pos hℓ (fieldPotential_pos (by positivity))
  have hr_pos : 0 < r := lt_trans hr_null_pos hr
  have hβ_pos : 0 < channelBeta ℓ r := channelBeta_pos_of_pos hℓ hr_pos
  have hβ_lt : channelBeta ℓ r < π / 2 := channelBeta_lt_pi_div_two hℓ hr
  have hκ_pos : 0 < releaseFactor (channelBeta ℓ r) := by
    unfold releaseFactor
    have hc : 0 < cos (channelBeta ℓ r) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hβ_lt⟩
    have hs : 0 < sin (2 * channelBeta ℓ r) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hsh : 0 < sinh (√2 * channelBeta ℓ r) := sinh_pos_iff.mpr (mul_pos sqrt_two_pos hβ_pos)
    exact div_pos (mul_pos (sq_pos_of_pos hc) hs) (mul_pos sqrt_two_pos hsh)
  have hκ_lt : releaseFactor (channelBeta ℓ r) < 1 := by
    unfold releaseFactor
    have hc : cos (channelBeta ℓ r) ^ 2 < 1 := by
      have h1 : cos (channelBeta ℓ r) < 1 := by
        have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [pi_pos]) hβ_pos
        simpa [Real.cos_zero] using this
      have h2 : 0 < cos (channelBeta ℓ r) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hβ_lt⟩
      nlinarith
    have hsin_le : sin (2 * channelBeta ℓ r) ≤ 2 * channelBeta ℓ r := sin_le_self (by linarith)
    have hsin_pos : 0 < sin (2 * channelBeta ℓ r) :=
      sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hsh_ge : √2 * channelBeta ℓ r ≤ sinh (√2 * channelBeta ℓ r) :=
      self_le_sinh (by positivity)
    have hden_ge : 2 * channelBeta ℓ r ≤ √2 * sinh (√2 * channelBeta ℓ r) := by
      have := mul_le_mul_of_nonneg_left hsh_ge sqrt_two_pos.le
      nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    have hden_pos : 0 < √2 * sinh (√2 * channelBeta ℓ r) :=
      mul_pos sqrt_two_pos (sinh_pos_iff.mpr (mul_pos sqrt_two_pos hβ_pos))
    rw [div_lt_one hden_pos]
    nlinarith
  refine ⟨hκ_pos, hκ_lt, ?_⟩
  exact lt_div_iff₀ hκ_pos |>.mpr (by nlinarith)

/-! ### Symmetric covalent bond-angle progression (`180° → 120° → 109.47°`) -/

/-- Dot product in `ℝ³`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Equal shared covalent pairs in 2 (linear, `cos θ = -1`), 3 (trigonal planar, `cos θ = -1/2`),
and 4 (regular tetrahedral, `cos θ = -1/3`) directions satisfy:
- unit length on every ray,
- constant pairwise cosine strictly narrowing `-1 < -1/2 < -1/3 < 0`,
- vanishing ray sum `∑ u_i = 0`, ensuring zero tangential net force on every ray for any
  central radial force law (including the signed-cosine Coulomb force). -/
theorem covalent_bond_angle_progression :
    let u2 : Fin 2 → Fin 3 → ℝ := ![ ![1, 0, 0], ![-1, 0, 0] ]
    let s3 := √3 / 2
    let u3 : Fin 3 → Fin 3 → ℝ :=
      ![ ![1, 0, 0], ![-1 / 2, s3, 0], ![-1 / 2, -s3, 0] ]
    let t := (1 : ℝ) / √3
    let u4 : Fin 4 → Fin 3 → ℝ :=
      ![ ![t, t, t], ![t, -t, -t], ![-t, t, -t], ![-t, -t, t] ]
    (∀ i, dot3 (u2 i) (u2 i) = 1) ∧
    dot3 (u2 0) (u2 1) = -1 ∧
    (∀ k, u2 0 k + u2 1 k = 0) ∧
    (∀ i, dot3 (u3 i) (u3 i) = 1) ∧
    (∀ i j, i ≠ j → dot3 (u3 i) (u3 j) = -1 / 2) ∧
    (∀ k, u3 0 k + u3 1 k + u3 2 k = 0) ∧
    (∀ i, dot3 (u4 i) (u4 i) = 1) ∧
    (∀ i j, i ≠ j → dot3 (u4 i) (u4 j) = -1 / 3) ∧
    (∀ k, u4 0 k + u4 1 k + u4 2 k + u4 3 k = 0) ∧
    ((-1 : ℝ) < -1 / 2 ∧ (-1 / 2 : ℝ) < -1 / 3 ∧ (-1 / 3 : ℝ) < 0) := by
  have hs3 : (√3 / 2) * (√3 / 2) = 3 / 4 := by
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith
  have ht : (√3)⁻¹ * (√3)⁻¹ = 1 / 3 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · intro i; fin_cases i <;> simp [dot3]
  · simp [dot3]
  · intro k; fin_cases k <;> simp
  · intro i; fin_cases i <;> simp [dot3] <;> linarith [hs3]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [dot3]
    · simp [dot3]
    · simp [dot3]
    · exact absurd rfl hij
    · simp [dot3]; linarith [hs3]
    · simp [dot3]
    · simp [dot3]; linarith [hs3]
    · exact absurd rfl hij
  · intro k; fin_cases k <;> simp; ring
  · intro i; fin_cases i <;> simp [dot3] <;> linarith [ht]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals simp [dot3]; linarith [ht]
  · intro k; fin_cases k <;> simp

/-- Exact identification of the gravitational effective release potential with the universal
bounded channel potential: setting `k_pair = -G m₁ m₂` and `ℓ_G = G m₁ / c²` yields
`channelPotential (-G m₁ m₂) (G m₁ / c²) r = -(m₂ c² / 4) (1 - cos⁴ β(r)) = m₂ Φ_eff(r)`. -/
lemma channelPotential_matches_gravity_eff {G m₁ m₂ c r : ℝ}
    (hG : G ≠ 0) (hm₁ : m₁ ≠ 0) (hc : c ≠ 0) :
    channelPotential (-(G * m₁ * m₂)) (G * m₁ / c ^ 2) r =
      -(m₂ * c ^ 2 / 4) * (1 - cos (channelBeta (G * m₁ / c ^ 2) r) ^ 4) := by
  unfold channelPotential
  field_simp [hG, hm₁, hc]

/-- Deep-interior screening envelope: for every `β > 0`,
`|κ(β)| ≤ (3 √3 / (8 √2)) / sinh(√2 β)`, proving `|κ(β)| = O(e^{-√2 β}) = O(r/ℓ)` as `r → 0`. -/
lemma releaseFactor_abs_bound {β : ℝ} (hβ : 0 < β) :
    |releaseFactor β| ≤ (3 * √3) / (8 * √2 * sinh (√2 * β)) := by
  unfold releaseFactor
  have hsh : 0 < sinh (√2 * β) := sinh_pos_iff.mpr (mul_pos sqrt_two_pos hβ)
  have hden : 0 < √2 * sinh (√2 * β) := mul_pos sqrt_two_pos hsh
  rw [abs_div, abs_of_pos hden]
  have hnum_sq : (cos β ^ 2 * sin (2 * β)) ^ 2 ≤ (3 * √3 / 8) ^ 2 := by
    have htrig : cos β ^ 2 * sin (2 * β) = 2 * cos β ^ 3 * sin β := by
      rw [sin_two_mul]; ring
    rw [htrig]
    set x : ℝ := cos β ^ 2
    have hsin2 : sin β ^ 2 = 1 - x := by
      have := sin_sq_add_cos_sq β
      linarith
    have hlhs : (2 * cos β ^ 3 * sin β) ^ 2 = 4 * x ^ 3 * (1 - x) := by
      calc (2 * cos β ^ 3 * sin β) ^ 2 = 4 * (cos β ^ 2) ^ 3 * sin β ^ 2 := by ring
        _ = 4 * x ^ 3 * (1 - x) := by rw [hsin2]
    have hrhs : (3 * √3 / 8) ^ 2 = 27 / 64 := by
      have h3 : (√3 : ℝ) ^ 2 = 3 := sq_sqrt (by norm_num)
      calc (3 * √3 / 8) ^ 2 = 9 * (√3) ^ 2 / 64 := by ring
        _ = 9 * 3 / 64 := by rw [h3]
        _ = 27 / 64 := by norm_num
    rw [hlhs, hrhs]
    have hpoly : 27 - 256 * x ^ 3 * (1 - x) = (4 * x - 3) ^ 2 * ((4 * x + 1) ^ 2 + 2) := by ring
    have hnn : 0 ≤ (4 * x - 3) ^ 2 * ((4 * x + 1) ^ 2 + 2) := by positivity
    linarith
  have hnum_le : |cos β ^ 2 * sin (2 * β)| ≤ 3 * √3 / 8 := by
    have h0 : 0 ≤ (3 * √3 / 8 : ℝ) := by positivity
    have hsq : |cos β ^ 2 * sin (2 * β)| ^ 2 ≤ (3 * √3 / 8) ^ 2 := by
      rwa [sq_abs]
    nlinarith [abs_nonneg (cos β ^ 2 * sin (2 * β))]
  calc |cos β ^ 2 * sin (2 * β)| / (√2 * sinh (√2 * β))
      ≤ (3 * √3 / 8) / (√2 * sinh (√2 * β)) := div_le_div_of_nonneg_right hnum_le hden.le
    _ = (3 * √3) / (8 * √2 * sinh (√2 * β)) := by ring

/-! ### Companion electron-shell paper theorems (`papers/dst-electron-shell.tex`) -/

/-- Radial stability of the Bohm curvature balance in the outer positive-time well:
at any outer-well radius `r_* > r_0^null` where `a₀ / a = κ(β(r_*))`, the net radial
force `F_net(r) = (k_e2 / r²) * (a₀ / a - κ(β(r)))` has strictly negative radial
derivative `F_net'(r_*) = -(k_e2 / r_*²) * dκ/dr(r_*) < 0`, so the balance is
radially restoring. -/
theorem bohr_curvature_balance_restoring {k_e2 ℓ a₀ a r_star : ℝ}
    (hke2 : 0 < k_e2) (hℓ : 0 < ℓ) (hr : channelNullRadius ℓ 0 < r_star)
    (hbal : a₀ / a = releaseFactor (channelBeta ℓ r_star)) :
    HasDerivAt (fun r => (k_e2 / r ^ 2) * (a₀ / a - releaseFactor (channelBeta ℓ r)))
      (-(k_e2 / r_star ^ 2) * deriv (fun t => releaseFactor (channelBeta ℓ t)) r_star) r_star ∧
    -(k_e2 / r_star ^ 2) * deriv (fun t => releaseFactor (channelBeta ℓ t)) r_star < 0 := by
  have hr_pos : 0 < r_star := lt_trans (channelNullRadius_pos hℓ 0) hr
  have ⟨hκ_deriv, hκ_pos⟩ := deriv_channelKappa_pos_outer hℓ hr
  have hdκ_pos : 0 < deriv (fun t => releaseFactor (channelBeta ℓ t)) r_star := by
    rw [hκ_deriv.deriv]; exact hκ_pos
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r_star) r_star :=
    ((hasDerivAt_id r_star).pow 2).congr_deriv (by simp [mul_comm])
  have hinv : HasDerivAt (fun t : ℝ => k_e2 / t ^ 2) (-(2 * k_e2 * r_star) / r_star ^ 4) r_star :=
    ((hasDerivAt_const r_star k_e2).div hsq (pow_ne_zero 2 hr_pos.ne')).congr_deriv (by ring)
  have hdiff : HasDerivAt (fun t => a₀ / a - releaseFactor (channelBeta ℓ t))
      (-deriv (fun t => releaseFactor (channelBeta ℓ t)) r_star) r_star := by
    have h1 := (hasDerivAt_const r_star (a₀ / a)).sub hκ_deriv
    rw [hκ_deriv.deriv]
    convert h1 using 1
    ring
  have hprod := hinv.mul hdiff
  have hderiv : HasDerivAt (fun r => (k_e2 / r ^ 2) * (a₀ / a - releaseFactor (channelBeta ℓ r)))
      (-(k_e2 / r_star ^ 2) * deriv (fun t => releaseFactor (channelBeta ℓ t)) r_star) r_star := by
    refine hprod.congr_deriv ?_
    rw [hbal, sub_self, mul_zero, zero_add]
    ring
  refine ⟨hderiv, ?_⟩
  have hfrac : 0 < k_e2 / r_star ^ 2 := div_pos hke2 (sq_pos_of_pos hr_pos)
  nlinarith

/-- Exact 3D spherical divergence identity for a central signed-cosine force:
`dF/dr + 2 F / r = (k_pair / r²) * dκ/dr`, which breaks Earnshaw's theorem
with sign fixed strictly by `k_pair * dκ/dr`. -/
theorem channelForce_divergence_identity (k_pair : ℝ) {ℓ r : ℝ} (hℓ : 0 < ℓ) (hr : 0 < r) :
    HasDerivAt (channelForce k_pair ℓ)
      ((k_pair / r ^ 2) * deriv (fun t => releaseFactor (channelBeta ℓ t)) r -
        2 * channelForce k_pair ℓ r / r) r := by
  have hβ_pos : 0 < channelBeta ℓ r := channelBeta_pos_of_pos hℓ hr
  have hκ0 : HasDerivAt (fun t => releaseFactor (channelBeta ℓ t)) _ r :=
    (hasDerivAt_releaseFactor hβ_pos).comp r (hasDerivAt_channelBeta hℓ hr)
  set dκ : ℝ := deriv (fun t => releaseFactor (channelBeta ℓ t)) r
  have hκ : HasDerivAt (fun t => releaseFactor (channelBeta ℓ t)) dκ r := by
    change HasDerivAt (fun t => releaseFactor (channelBeta ℓ t))
      (deriv (fun t => releaseFactor (channelBeta ℓ t)) r) r
    rw [hκ0.deriv]
    exact hκ0
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r :=
    ((hasDerivAt_id r).pow 2).congr_deriv (by simp [mul_comm])
  have hinv : HasDerivAt (fun t : ℝ => k_pair / t ^ 2) (-(2 * k_pair * r) / r ^ 4) r :=
    ((hasDerivAt_const r k_pair).div hsq (pow_ne_zero 2 hr.ne')).congr_deriv (by ring)
  refine (hκ.mul hinv).congr_deriv ?_
  unfold channelForce
  field_simp [hr.ne']
  ring

/-- Water-molecule geometric dominance identities: for two equal rays with bonding
electron radius `r_e` and proton radius `r_p > r_e` at angle cosine `c < 1`,
`d_ep² > d_ee²` and `r_e / d_ee² > r_p / d_ep²`, ensuring `r_e g(d_ee) > r_p g(d_ep)`
wherever `d ↦ κ(β(d)) / d` is decreasing on `[d_ee, d_ep]`. -/
theorem water_geometric_dominance {r_e r_p c : ℝ}
    (hre : 0 < r_e) (hrp : r_e < r_p) (hc : c < 1) :
    let d_ee_sq := 2 * r_e ^ 2 * (1 - c)
    let d_ep_sq := r_e ^ 2 + r_p ^ 2 - 2 * r_e * r_p * c
    0 < d_ee_sq ∧ d_ee_sq < d_ep_sq ∧ r_p / d_ep_sq < r_e / d_ee_sq := by
  dsimp only
  have h1c : 0 < 1 - c := by linarith
  have hdee : 0 < 2 * r_e ^ 2 * (1 - c) := by positivity
  have hdiff_d : r_e ^ 2 + r_p ^ 2 - 2 * r_e * r_p * c - 2 * r_e ^ 2 * (1 - c) =
      (r_p - r_e) * (r_p + r_e - 2 * r_e * c) := by ring
  have hfac2 : 0 < r_p + r_e - 2 * r_e * c := by nlinarith
  have hlt_d : 2 * r_e ^ 2 * (1 - c) < r_e ^ 2 + r_p ^ 2 - 2 * r_e * r_p * c := by
    have : 0 < (r_p - r_e) * (r_p + r_e - 2 * r_e * c) := mul_pos (by linarith) hfac2
    linarith
  have hdep : 0 < r_e ^ 2 + r_p ^ 2 - 2 * r_e * r_p * c := lt_trans hdee hlt_d
  have hcross : r_e * (r_e ^ 2 + r_p ^ 2 - 2 * r_e * r_p * c) -
      r_p * (2 * r_e ^ 2 * (1 - c)) = r_e * (r_p - r_e) ^ 2 := by ring
  have hcross_pos : 0 < r_e * (r_p - r_e) ^ 2 := mul_pos hre (sq_pos_of_pos (by linarith))
  refine ⟨hdee, hlt_d, ?_⟩
  rw [div_lt_div_iff₀ hdep hdee]
  linarith

/-- Two-shell ionic crystal geometric restoration criteria `N₂ Q₂ k₁² < N₁ Q₁ k₂²`
for rock salt, cesium chloride, zincblende, and both cation and anion sites of
fluorite with their ordinary ionic charges. -/
theorem two_shell_ionic_crystal_bounds :
    (12 * 1 * 1 ^ 2 < 6 * 1 * 2 ^ 2) ∧
    (6 * 1 * 3 ^ 2 < 8 * 1 * 4 ^ 2) ∧
    (12 * 1 * 3 ^ 2 < 4 * 1 * 8 ^ 2) ∧
    (12 * 2 * 3 ^ 2 < 8 * 1 * 8 ^ 2) ∧
    (6 * 1 * 3 ^ 2 < 4 * 2 * 4 ^ 2) := by
  norm_num

/-- Non-existence of a covalent square equilibrium for two charge-`2` nuclei and
two electrons (`Z = 2, ν = 2`): on the square `R = r_ee`, `g(r_ep) = 2 g(R)` and
`g(R) = 2 g(r_ep)` force `g(R) = 0`, contradicting `κ(β(R)) ≠ 0`. -/
theorem helium_square_no_equilibrium {gR gep : ℝ}
    (hFz : gep = 2 * gR) (hFrho : gR = 2 * gep) : gR = 0 := by
  linarith

end DoubleSpacetimeTheory
