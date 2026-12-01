import DoubleSpacetimeTheory.Gravity.Continuation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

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

end DoubleSpacetimeTheory
