import DoubleSpacetimeTheory.Gravity.Supernova
import DoubleSpacetimeTheory.Gravity.TorsionStar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Finite-Layer Ceilings and Self-Shielding Collapse of Multilayer Torsion Stars

This module formally verifies the algebraic, analytic, and rearrangement theorems
underlying `papers/dst-finite-layer-torsion-stars.tex`:

1. **Exponential Layer-Boundary Scaling and Layer Parity**:
   - `layerBoundaryU k = fieldPotential (k π / 2) = sinh(k π / (2 √2))²` obeys the
     strict per-layer ratio lower bound `exp(π / √2) < layerBoundaryU (k + 1) / layerBoundaryU k`
     for every `k ≥ 1`, giving a uniform-sphere density wall
     `exp(3 π / √2) < (layerBoundaryU (k + 1) / layerBoundaryU k)³` (`≈ 783.93`) at every layer.
   - Exact first-step transition `layerBoundaryU 2 / layerBoundaryU 1 = 4 cosh²(π / (2 √2))`.
   - Complete sign classification separating force parity (`κ(β) > 0` on odd layers,
     `κ(β) < 0` on even layers, flipping at every `k π / 2`) from signed-time parity
     (`Ω = cos β` flips only at odd multiples `(2 n + 1) π / 2` — null barriers — and
     keeps its sign across even multiples `(n + 1) π` — antiphase equilibrium shells).

2. **Bound-State Layer-2 Confinement and Canonical Velocity Reversal**:
   - From the quadratic mass shell `H² = Ω² (Ω² c² p² + m² c⁴)`, every trajectory
     satisfies `|cos β| · m c² ≤ |H|`.
   - **Bound-State Layer-2 Confinement Theorem**: any gravitationally bound massive
     particle (`|H| < m c²`) starting in Layer 1 (`0 < β(0) < π/2`) obeys `|cos β(t)| < 1`
     and therefore `0 < β(t) < π` for all `t` — it can never cross the antiphase
     equilibrium shell `β = π` into Layer 3.
   - Exact turning point `β_turn = π - β₀ ∈ (π/2, π)` for rest infall from `β₀ ∈ (0, π/2)`.
   - On the canonical `σ_E = +1` branch, `v = Ω³ c² p / √(Ω² c² p² + m² c⁴)` obeys the
     coordinate-speed ceiling `|v| < c Ω²` (`m > 0`) and flips strictly outward (`v > 0`)
     as soon as an infalling shell (`p < 0`) steps across the discrete lattice into `Ω < 0`.

3. **Shape-Independent Bathtub Rearrangement Bound and Fixed-Density Mass Scaling**:
   - Pointwise and finite-shell bathtub rearrangement inequality: among all radial
     configurations with `0 ≤ ρ_i ≤ ρ_max` and fixed total mass, the uniform sphere
     of density `ρ_max` maximizes the central Newtonian potential `U(0)`.
   - Exact algebraic scaling `U₀³ = (3 G / (2 c²))³ (4 π ρ / 3) M²` and strict
     fixed-density threshold-mass ratio `(M_{k+1} / M_k)² = (U_{k+1} / U_k)³ > exp(3 π / √2)`
     (`M_{k+1} / M_k > exp(3 π / (2 √2)) ≈ 28.00` per layer).

4. **Strict Logarithmic Ceilings from Turbulent Mixing**:
   - Exact point-mass boundary radius `r_k = ℓ_G / U_k` obeys
     `r_k < r_null · exp(-(k - 1) π / √2)` for every `k ≥ 2`, yielding the strict
     core-resolution ceiling `k < 1 + (√2 / π) ln(r_null / L_turb)` whenever `r_k ≥ L_turb`,
     and the strict shell-thickness ceiling `k < 2 + (√2 / π) ln(r_null / L_turb)` whenever
     `Δr_k = r_{k-1} - r_k ≥ L_turb` (`k ≥ 3`).
-/

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

open Real Set Finset

namespace DoubleSpacetimeTheory

/-! ### 1. Exponential Layer-Boundary Scaling and Layer Parity -/

/-- Boundary dimensionless potential `U_k = sinh²(k π / (2 √2))` separating Layer `k`
from Layer `k + 1` (`k ≥ 1`; `U_0 = 0`). -/
noncomputable def layerBoundaryU (k : ℕ) : ℝ :=
  fieldPotential ((k : ℝ) * π / 2)

lemma layerBoundaryU_zero : layerBoundaryU 0 = 0 := by
  simp [layerBoundaryU, fieldPotential_zero]

lemma layerBoundaryU_one : layerBoundaryU 1 = fieldPotential (π / 2) := by
  simp [layerBoundaryU]

lemma layerBoundaryU_two : layerBoundaryU 2 = fieldPotential π := by
  unfold layerBoundaryU
  congr 1
  push_cast
  ring

lemma layerBoundaryU_pos {k : ℕ} (hk : 1 ≤ k) : 0 < layerBoundaryU k := by
  unfold layerBoundaryU
  apply fieldPotential_pos
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  positivity

/-- Core hyperbolic inequality: for every `x > 0` and `a > 0`,
`sinh(x + a) / sinh(x) > exp a`. -/
lemma sinh_shift_div_gt_exp {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    exp a < sinh (x + a) / sinh x := by
  have hshx : 0 < sinh x := sinh_pos_iff.mpr hx
  rw [lt_div_iff₀ hshx, sinh_eq, sinh_eq]
  have h1 : exp a * exp x = exp (x + a) := by rw [← exp_add, add_comm]
  have h2 : exp a * exp (-x) = exp (a - x) := by rw [← exp_add, sub_eq_add_neg]
  have hlt : exp (-(x + a)) < exp (a - x) := exp_lt_exp.mpr (by linarith)
  have hlhs : exp a * ((exp x - exp (-x)) / 2) = (exp (x + a) - exp (a - x)) / 2 := by
    calc exp a * ((exp x - exp (-x)) / 2)
        = (exp a * exp x - exp a * exp (-x)) / 2 := by ring
      _ = (exp (x + a) - exp (a - x)) / 2 := by rw [h1, h2]
  linarith

/-- **Strict Per-Layer Potential Ratio Bound**:
for every `k ≥ 1`, `U_{k+1} / U_k > exp(π / √2) ≈ 9.2206`. -/
theorem layerBoundaryU_ratio_gt_exp {k : ℕ} (hk : 1 ≤ k) :
    exp (π / √2) < layerBoundaryU (k + 1) / layerBoundaryU k := by
  set a : ℝ := π / (2 * √2)
  set x : ℝ := (k : ℝ) * a
  have ha : 0 < a := by positivity
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hx : 0 < x := mul_pos hk' ha
  have harg_k : ((k : ℝ) * π / 2) / √2 = x := by
    dsimp only [x, a]
    ring
  have harg_k1 : (((k + 1 : ℕ) : ℝ) * π / 2) / √2 = x + a := by
    dsimp only [x, a]
    push_cast
    ring
  have hratio : exp a < sinh (x + a) / sinh x := sinh_shift_div_gt_exp hx ha
  have hsq : exp a ^ 2 < (sinh (x + a) / sinh x) ^ 2 := by
    have hnn : 0 ≤ exp a := (exp_pos a).le
    nlinarith
  have hexp2 : exp a ^ 2 = exp (π / √2) := by
    rw [sq, ← exp_add]
    congr 1
    dsimp only [a]
    ring
  have hUratio : (sinh (x + a) / sinh x) ^ 2 = layerBoundaryU (k + 1) / layerBoundaryU k := by
    unfold layerBoundaryU fieldPotential
    rw [harg_k, harg_k1, div_pow]
  rwa [hexp2, hUratio] at hsq

/-- **Strict Per-Layer Uniform-Sphere Density Wall**:
for every `k ≥ 1`, `(U_{k+1} / U_k)³ > exp(3 π / √2) ≈ 783.93`. -/
theorem layerBoundaryU_density_ratio_gt_exp {k : ℕ} (hk : 1 ≤ k) :
    exp (3 * π / √2) < (layerBoundaryU (k + 1) / layerBoundaryU k) ^ 3 := by
  have h1 := layerBoundaryU_ratio_gt_exp hk
  have hpos : 0 < exp (π / √2) := exp_pos _
  have hcube : exp (π / √2) ^ 3 < (layerBoundaryU (k + 1) / layerBoundaryU k) ^ 3 := by
    have h2 : exp (π / √2) ^ 2 < (layerBoundaryU (k + 1) / layerBoundaryU k) ^ 2 := by nlinarith
    nlinarith
  have hexp3 : exp (π / √2) ^ 3 = exp (3 * π / √2) := by
    rw [pow_three, ← exp_add, ← exp_add]
    congr 1
    ring
  rwa [hexp3] at hcube

/-- Exact first-step transition `U_2 / U_1 = 4 cosh²(π / (2 √2)) ≈ 11.3315`. -/
theorem layerBoundaryU_two_div_one :
    layerBoundaryU 2 / layerBoundaryU 1 = 4 * cosh (π / (2 * √2)) ^ 2 := by
  rw [layerBoundaryU_two, layerBoundaryU_one]
  unfold fieldPotential
  have hsh : 0 < sinh (π / (2 * √2)) := sinh_pos_iff.mpr (by positivity)
  have harg1 : (π / 2) / √2 = π / (2 * √2) := by ring
  have harg2 : π / √2 = 2 * (π / (2 * √2)) := by ring
  rw [harg1, harg2, sinh_two_mul]
  field_simp [hsh.ne']
  ring

/-- Telescoping exponential lower bound: for every `k ≥ 2`,
`exp((k - 1) π / √2) · U_1 < U_k`. -/
theorem layerBoundaryU_gt_exp_mul_one :
    ∀ {k : ℕ}, 2 ≤ k →
      exp (((k - 1 : ℕ) : ℝ) * (π / √2)) * layerBoundaryU 1 < layerBoundaryU k := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm
      have h1 := layerBoundaryU_ratio_gt_exp (k := 1) le_rfl
      have hU1 : 0 < layerBoundaryU 1 := layerBoundaryU_pos le_rfl
      have hlt : exp (π / √2) * layerBoundaryU 1 < layerBoundaryU 2 :=
        (lt_div_iff₀ hU1).mp h1
      simpa using hlt
    · have hm2 : 2 ≤ m := by omega
      have hstep := layerBoundaryU_ratio_gt_exp (k := m) (by omega)
      have hUm : 0 < layerBoundaryU m := layerBoundaryU_pos (by omega)
      have hmul : exp (π / √2) * layerBoundaryU m < layerBoundaryU (m + 1) :=
        (lt_div_iff₀ hUm).mp hstep
      have hprev := ih hm2
      have h1 : exp (π / √2) * (exp (((m - 1 : ℕ) : ℝ) * (π / √2)) * layerBoundaryU 1) <
          exp (π / √2) * layerBoundaryU m :=
        mul_lt_mul_of_pos_left hprev (exp_pos _)
      have hcomb : exp (π / √2) * (exp (((m - 1 : ℕ) : ℝ) * (π / √2)) * layerBoundaryU 1) =
          exp ((((m + 1) - 1 : ℕ) : ℝ) * (π / √2)) * layerBoundaryU 1 := by
        rw [← mul_assoc, ← exp_add]
        congr 2
        have hcast : (((m + 1 - 1 : ℕ) : ℝ)) = ((m - 1 : ℕ) : ℝ) + 1 := by
          have : m + 1 - 1 = (m - 1) + 1 := by omega
          rw [this]
          push_cast
          ring
        rw [hcast]
        ring
      linarith

/-- Complete sign classification of DST layers:
- In odd Layer `2n + 1` (`n π < β < (n + 1/2) π`), the force is attractive (`κ(β) > 0`)
  and the signed time factor has sign `(-1)^n` (`(-1)^n cos β > 0`).
- In even Layer `2n + 2` (`(n + 1/2) π < β < (n + 1) π`), the force is repulsive (`κ(β) < 0`)
  and the signed time factor has sign `(-1)^(n+1)` (`(-1)^(n+1) cos β > 0`). -/
theorem layer_force_and_time_sign_classification (n : ℕ) {β : ℝ} :
    ((n : ℝ) * π < β ∧ β < ((n : ℝ) + 1 / 2) * π →
      0 < releaseFactor β ∧ 0 < (-1 : ℝ) ^ n * cos β) ∧
    (((n : ℝ) + 1 / 2) * π < β ∧ β < ((n : ℝ) + 1) * π →
      releaseFactor β < 0 ∧ 0 < (-1 : ℝ) ^ (n + 1) * cos β) := by
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨(attractive_layer_acceleration hlo hhi zero_lt_one).1, ?_⟩
    set θ : ℝ := β - (n : ℝ) * π
    have hθ_pos : 0 < θ := by linarith
    have hθ_lt : θ < π / 2 := by linarith
    have hβ : β = θ + (n : ℕ) * π := by dsimp only [θ]; ring
    have hcos_θ : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ_lt⟩
    rw [hβ, cos_add_nat_mul_pi]
    have hsq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    calc (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * cos θ)
        = ((-1 : ℝ) ^ n) ^ 2 * cos θ := by ring
      _ = 1 * cos θ := by rw [hsq]
      _ = cos θ := one_mul _
      _ > 0 := hcos_θ
  · rintro ⟨hlo, hhi⟩
    refine ⟨(repulsive_layer_acceleration hlo hhi zero_lt_one).1, ?_⟩
    set θ : ℝ := β - ((n : ℝ) + 1 / 2) * π
    have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
    have hθ_lt : θ < π / 2 := by dsimp only [θ]; linarith
    have hβ : β = (θ + π / 2) + (n : ℕ) * π := by dsimp only [θ]; ring
    have hsin_θ : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [pi_pos])
    rw [hβ, cos_add_nat_mul_pi, cos_add_pi_div_two]
    have hsq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    calc (-1 : ℝ) ^ (n + 1) * ((-1 : ℝ) ^ n * -sin θ)
        = ((-1 : ℝ) ^ n) ^ 2 * sin θ := by rw [pow_succ]; ring
      _ = 1 * sin θ := by rw [hsq]
      _ = sin θ := one_mul _
      _ > 0 := hsin_θ

/-! ### 2. Bound-State Layer-2 Confinement and Canonical Velocity Reversal -/

/-- From the quadratic mass shell `H² = Ω² (Ω² c² p² + m² c⁴)` (for any sign of `Ω` and `H`),
the coordinate energy always bounds the local rest energy: `|Ω| · m c² ≤ |H|`. -/
theorem mass_shell_energy_ge_rest {H Ω c p m : ℝ}
    (hm : 0 ≤ m)
    (hshell : H ^ 2 = Ω ^ 2 * (Ω ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4)) :
    |Ω| * (m * c ^ 2) ≤ |H| := by
  have hkin : 0 ≤ Ω ^ 2 * (Ω ^ 2 * c ^ 2 * p ^ 2) := by positivity
  have hsq : (|Ω| * (m * c ^ 2)) ^ 2 ≤ |H| ^ 2 := by
    rw [mul_pow, sq_abs, sq_abs, hshell]
    nlinarith
  have hnn1 : 0 ≤ |Ω| * (m * c ^ 2) := by positivity
  have hnn2 : 0 ≤ |H| := abs_nonneg H
  nlinarith

/-- For any gravitationally bound massive particle (`|H| < m c²`), the signed time factor
obeys `|cos β| < 1` everywhere on its trajectory, forbidding `β = π` (or any `k π`). -/
theorem bound_state_forbids_pi {H β c p m : ℝ}
    (hm : 0 < m) (hc : 0 < c)
    (hshell : H ^ 2 = cos β ^ 2 * (cos β ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4))
    (hbound : |H| < m * c ^ 2) :
    |cos β| < 1 ∧ β ≠ π := by
  have hle := mass_shell_energy_ge_rest hm.le hshell
  have hmc2 : 0 < m * c ^ 2 := by positivity
  have hcos_lt : |cos β| < 1 := by
    have : |cos β| * (m * c ^ 2) < 1 * (m * c ^ 2) := by linarith
    exact lt_of_mul_lt_mul_right this hmc2.le
  refine ⟨hcos_lt, ?_⟩
  intro hpi
  rw [hpi, cos_pi, abs_neg, abs_one] at hcos_lt
  exact lt_irrefl 1 hcos_lt

/-- **Bound-State Layer-2 Confinement Theorem**:
Any continuous trajectory `β : ℝ → ℝ` starting in Layers 1–2 (`0 < β 0 < π`) along which
a massive particle remains gravitationally bound (`|cos (β t)| · m c² ≤ |H| < m c²`)
is strictly confined to `(0, π)` (Layers 1 and 2) for all `t ∈ ℝ` and can never enter Layer 3. -/
theorem bound_state_layer2_confinement {β : ℝ → ℝ} {H m c : ℝ}
    (hcont : Continuous β) (hm : 0 < m) (hc : 0 < c)
    (hbound : |H| < m * c ^ 2)
    (h0_lo : 0 < β 0) (h0_hi : β 0 < π)
    (hrest : ∀ t : ℝ, |cos (β t)| * (m * c ^ 2) ≤ |H|) :
    ∀ t : ℝ, 0 < β t ∧ β t < π := by
  have hmc2 : 0 < m * c ^ 2 := by positivity
  have hcos_lt : ∀ t : ℝ, |cos (β t)| < 1 := fun t => by
    have : |cos (β t)| * (m * c ^ 2) < 1 * (m * c ^ 2) := by linarith [hrest t, hbound]
    exact lt_of_mul_lt_mul_right this hmc2.le
  have hne0 : ∀ t : ℝ, β t ≠ 0 := fun t h0 => by
    have := hcos_lt t
    rw [h0, cos_zero, abs_one] at this
    exact lt_irrefl 1 this
  have hnepi : ∀ t : ℝ, β t ≠ π := fun t hpi => by
    have := hcos_lt t
    rw [hpi, cos_pi, abs_neg, abs_one] at this
    exact lt_irrefl 1 this
  intro t
  constructor
  · by_contra hle
    push Not at hle
    have hlt : β t < 0 := lt_of_le_of_ne hle (hne0 t)
    rcases le_total 0 t with ht | ht
    · have hmem : (0 : ℝ) ∈ Icc (β t) (β 0) := ⟨hlt.le, h0_lo.le⟩
      rcases intermediate_value_Icc' ht hcont.continuousOn hmem with ⟨s, _, hs⟩
      exact hne0 s hs
    · have hmem : (0 : ℝ) ∈ Icc (β t) (β 0) := ⟨hlt.le, h0_lo.le⟩
      rcases intermediate_value_Icc ht hcont.continuousOn hmem with ⟨s, _, hs⟩
      exact hne0 s hs
  · by_contra hge
    push Not at hge
    have hgt : π < β t := lt_of_le_of_ne hge (hnepi t).symm
    rcases le_total 0 t with ht | ht
    · have hmem : π ∈ Icc (β 0) (β t) := ⟨h0_hi.le, hgt.le⟩
      rcases intermediate_value_Icc ht hcont.continuousOn hmem with ⟨s, _, hs⟩
      exact hnepi s hs
    · have hmem : π ∈ Icc (β 0) (β t) := ⟨h0_hi.le, hgt.le⟩
      rcases intermediate_value_Icc' ht hcont.continuousOn hmem with ⟨s, _, hs⟩
      exact hnepi s hs

/-- Exact interior turning point for rest infall from Layer 1 (`0 < β₀ < π/2`):
the conserved rest-energy level `|cos β| = cos β₀` is attained in Layer 2 at
`β_turn = π - β₀ ∈ (π/2, π)` with `U(β_turn) < U_2 = fieldPotential π`. -/
theorem rest_infall_turning_point {β₀ : ℝ} (hlo : 0 < β₀) (hhi : β₀ < π / 2) :
    π / 2 < π - β₀ ∧
    π - β₀ < π ∧
    |cos (π - β₀)| = cos β₀ ∧
    fieldPotential (π - β₀) < layerBoundaryU 2 := by
  have hcos_pos : 0 < cos β₀ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hhi⟩
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rw [cos_pi_sub, abs_neg, abs_of_pos hcos_pos]
  · rw [layerBoundaryU_two]
    exact fieldPotential_strictMono (show (0 : ℝ) ≤ π - β₀ by linarith [pi_pos]) pi_pos.le (by linarith)

/-- Canonical `σ_E = +1` branch coordinate velocity `v = ∂H/∂p = Ω³ c² p / √(Ω² c² p² + m² c⁴)`:
(1) obeys the strict coordinate-speed ceiling `|v| < c Ω²` for `m > 0`, `Ω ≠ 0`, `c > 0`;
(2) reverses strictly outward (`v > 0`) as soon as an infalling shell (`p < 0`) crosses into
negative time (`Ω < 0`). -/
theorem canonical_velocity_ceiling_and_reversal {Ω c p m : ℝ}
    (hΩ : Ω ≠ 0) (hc : 0 < c) (hm : 0 < m) :
    let v := Ω ^ 3 * c ^ 2 * p / √(Ω ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4)
    |v| < c * Ω ^ 2 ∧ (Ω < 0 → p < 0 → 0 < v) := by
  intro v
  have hrad_pos : 0 < Ω ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4 := by positivity
  have hsq_pos : 0 < √(Ω ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4) := sqrt_pos.mpr hrad_pos
  constructor
  · dsimp only [v]
    rw [abs_div, abs_of_pos hsq_pos, div_lt_iff₀ hsq_pos]
    have hlt_sq : (|Ω ^ 3 * c ^ 2 * p|) ^ 2 < (c * Ω ^ 2 * √(Ω ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4)) ^ 2 := by
      have hlhs : (|Ω ^ 3 * c ^ 2 * p|) ^ 2 = Ω ^ 6 * c ^ 4 * p ^ 2 := by rw [sq_abs]; ring
      have hrhs : (c * Ω ^ 2 * √(Ω ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4)) ^ 2 =
          c ^ 2 * Ω ^ 4 * (Ω ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4) := by
        rw [mul_pow, sq_sqrt hrad_pos.le]
        ring
      have hpos_m : 0 < c ^ 2 * Ω ^ 4 * (m ^ 2 * c ^ 4) := by positivity
      linarith
    have hnn1 : 0 ≤ |Ω ^ 3 * c ^ 2 * p| := abs_nonneg _
    have hnn2 : 0 ≤ c * Ω ^ 2 * √(Ω ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4) := by positivity
    nlinarith
  · intro hΩneg hpneg
    dsimp only [v]
    have hΩ3 : Ω ^ 3 < 0 := by nlinarith [sq_pos_of_neg hΩneg]
    have hnum : 0 < Ω ^ 3 * c ^ 2 * p :=
      mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hΩ3 (sq_pos_of_pos hc)) hpneg
    exact div_pos hnum hsq_pos

/-! ### 3. Shape-Independent Bathtub Rearrangement Bound and Mass Scaling -/

/-- Pointwise bathtub rearrangement inequality: for any density cap `0 ≤ ρ ≤ ρ_max` and
uniform ball radius `R > 0`, `(ρ_unif - ρ) (1/r - 1/R) ≥ 0` both inside (`r ≤ R`,
`ρ_unif = ρ_max`) and outside (`R ≤ r`, `ρ_unif = 0`). -/
theorem bathtub_pointwise_nonneg {ρ ρ_max R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hρ0 : 0 ≤ ρ) (hρmax : ρ ≤ ρ_max) :
    (r ≤ R → 0 ≤ (ρ_max - ρ) * (1 / r - 1 / R)) ∧
    (R ≤ r → 0 ≤ (0 - ρ) * (1 / r - 1 / R)) := by
  constructor
  · intro hle
    have h1 : 0 ≤ ρ_max - ρ := by linarith
    have h2 : 0 ≤ 1 / r - 1 / R := by
      have : 1 / R ≤ 1 / r := one_div_le_one_div_of_le hr hle
      linarith
    exact mul_nonneg h1 h2
  · intro hge
    have h1 : 0 - ρ ≤ 0 := by linarith
    have h2 : 1 / r - 1 / R ≤ 0 := by
      have : 1 / r ≤ 1 / R := one_div_le_one_div_of_le hR hge
      linarith
    exact mul_nonneg_of_nonpos_of_nonpos h1 h2

/-- Finite-shell Bathtub Rearrangement Theorem:
for any finite set of volume elements `i ∈ s` with nonnegative weights `w i ≥ 0`,
positive radii `r i > 0`, bounded densities `0 ≤ ρ i ≤ ρ_max`, and equal total mass
to the uniform cutoff density `ρ_unif i = if r i ≤ R then ρ_max else 0`, the central
potential weight `∑ w i ρ i / r i` is maximized by the uniform ball `ρ_unif`. -/
theorem bathtub_finite_shell_bound {ι : Type*} (s : Finset ι)
    (w r ρ : ι → ℝ) (ρ_max R : ℝ)
    (hR : 0 < R)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hr : ∀ i ∈ s, 0 < r i)
    (hρ0 : ∀ i ∈ s, 0 ≤ ρ i)
    (hρmax : ∀ i ∈ s, ρ i ≤ ρ_max)
    (hmass : ∑ i ∈ s, w i * ρ i =
      ∑ i ∈ s, w i * (if r i ≤ R then ρ_max else 0)) :
    ∑ i ∈ s, w i * ρ i / r i ≤
      ∑ i ∈ s, w i * (if r i ≤ R then ρ_max else 0) / r i := by
  let ρ_unif : ι → ℝ := fun i => if r i ≤ R then ρ_max else 0
  have hterm : ∀ i ∈ s, 0 ≤ w i * (ρ_unif i - ρ i) * (1 / r i - 1 / R) := by
    intro i hi
    have hpt := bathtub_pointwise_nonneg hR (hr i hi) (hρ0 i hi) (hρmax i hi)
    by_cases hle : r i ≤ R
    · have hsub : 0 ≤ (ρ_unif i - ρ i) * (1 / r i - 1 / R) := by
        simpa [ρ_unif, hle] using hpt.1 hle
      simpa [mul_assoc] using mul_nonneg (hw i hi) hsub
    · have hge : R ≤ r i := le_of_not_ge hle
      have hsub : 0 ≤ (ρ_unif i - ρ i) * (1 / r i - 1 / R) := by
        simpa [ρ_unif, hle] using hpt.2 hge
      simpa [mul_assoc] using mul_nonneg (hw i hi) hsub
  have hsum_nonneg : 0 ≤ ∑ i ∈ s, w i * (ρ_unif i - ρ i) * (1 / r i - 1 / R) :=
    Finset.sum_nonneg hterm
  have hexpand : ∑ i ∈ s, w i * (ρ_unif i - ρ i) * (1 / r i - 1 / R) =
      (∑ i ∈ s, w i * ρ_unif i / r i - ∑ i ∈ s, w i * ρ i / r i) -
      (1 / R) * (∑ i ∈ s, w i * ρ_unif i - ∑ i ∈ s, w i * ρ i) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hexpand] at hsum_nonneg
  have hzero : ∑ i ∈ s, w i * ρ_unif i - ∑ i ∈ s, w i * ρ i = 0 := by
    dsimp only [ρ_unif]
    linarith [hmass]
  rw [hzero, mul_zero, sub_zero] at hsum_nonneg
  linarith

/-- Exact algebraic relation for a uniform sphere of mass `M = (4/3) π R³ ρ` and central
dimensionless potential `U₀ = 3 G M / (2 c² R)`:
`U₀³ = (3 G / (2 c²))³ · (4 π ρ / 3) · M²`. -/
theorem uniform_center_potential_cube {G c M R ρ : ℝ}
    (hc : c ≠ 0) (hR : R ≠ 0)
    (hM : M = (4 / 3 : ℝ) * π * R ^ 3 * ρ) :
    (3 * G * M / (2 * c ^ 2 * R)) ^ 3 =
      (3 * G / (2 * c ^ 2)) ^ 3 * (4 * π * ρ / 3) * M ^ 2 := by
  have hR3 : (4 * π * ρ / 3) * R ^ 3 = M := by linarith
  field_simp [hc, hR]
  calc 3 * G ^ 3 * M ^ 3
      = 3 * G ^ 3 * M ^ 2 * M := by ring
    _ = 3 * G ^ 3 * M ^ 2 * ((4 * π * ρ / 3) * R ^ 3) := by rw [← hR3]
    _ = G ^ 3 * M ^ 2 * R ^ 3 * 4 * π * ρ := by ring

/-- **Fixed-Density Layer Mass-Threshold Scaling**:
At fixed saturation density `ρ > 0`, the masses `M_k, M_{k+1} > 0` whose uniform-sphere
central potentials equal `U_k` and `U_{k+1}` satisfy `(M_{k+1} / M_k)² = (U_{k+1} / U_k)³`,
which strictly exceeds `exp(3 π / √2)` (so `M_{k+1} / M_k > exp(3 π / (2 √2)) ≈ 28.00`
for every `k ≥ 1`). -/
theorem fixed_density_mass_threshold_scaling {k : ℕ} (hk : 1 ≤ k)
    {C M₁ M₂ : ℝ} (hC : 0 < C)
    (h1 : layerBoundaryU k ^ 3 = C * M₁ ^ 2)
    (h2 : layerBoundaryU (k + 1) ^ 3 = C * M₂ ^ 2) :
    (M₂ / M₁) ^ 2 = (layerBoundaryU (k + 1) / layerBoundaryU k) ^ 3 ∧
    exp (3 * π / √2) < (M₂ / M₁) ^ 2 := by
  have hUk : 0 < layerBoundaryU k := layerBoundaryU_pos hk
  have hrat : (M₂ / M₁) ^ 2 = (layerBoundaryU (k + 1) / layerBoundaryU k) ^ 3 := by
    rw [div_pow, div_pow]
    have hM₁_sq : M₁ ^ 2 = layerBoundaryU k ^ 3 / C := by
      field_simp [hC.ne']
      linarith
    have hM₂_sq : M₂ ^ 2 = layerBoundaryU (k + 1) ^ 3 / C := by
      field_simp [hC.ne']
      linarith
    rw [hM₁_sq, hM₂_sq]
    field_simp [hC.ne', hUk.ne']
  exact ⟨hrat, by rw [hrat]; exact layerBoundaryU_density_ratio_gt_exp hk⟩

/-! ### 4. Turbulent Mixing Scale and Strict Logarithmic Layer Ceilings -/

/-- Exact point-mass radius `r_k = ℓ_G / U_k` of the `k`-th layer boundary (`k ≥ 1`).
For `k = 1`, `r_1 = r_null = ℓ_G / U_1 ≈ 0.54577 ℓ_G`. -/
noncomputable def pointLayerRadius (ℓ_G : ℝ) (k : ℕ) : ℝ :=
  ℓ_G / layerBoundaryU k

/-- Exact point-mass radial thickness `Δr_k = r_{k-1} - r_k` of Layer `k` (`k ≥ 2`). -/
noncomputable def pointLayerThickness (ℓ_G : ℝ) (k : ℕ) : ℝ :=
  pointLayerRadius ℓ_G (k - 1) - pointLayerRadius ℓ_G k

/-- Strict exponential decay of point-mass boundary radii: for every `k ≥ 2` and `ℓ_G > 0`,
`r_k < r_1 · exp(-(k - 1) π / √2)`. -/
theorem pointLayerRadius_lt_exp {ℓ_G : ℝ} (hℓ : 0 < ℓ_G) {k : ℕ} (hk : 2 ≤ k) :
    pointLayerRadius ℓ_G k <
      pointLayerRadius ℓ_G 1 * exp (-(((k - 1 : ℕ) : ℝ) * (π / √2))) := by
  unfold pointLayerRadius
  have hU1 : 0 < layerBoundaryU 1 := layerBoundaryU_pos le_rfl
  have hUk : 0 < layerBoundaryU k := layerBoundaryU_pos (by omega)
  have hgt := layerBoundaryU_gt_exp_mul_one hk
  have hexp_neg : exp (-(((k - 1 : ℕ) : ℝ) * (π / √2))) =
      (exp (((k - 1 : ℕ) : ℝ) * (π / √2)))⁻¹ := exp_neg _
  rw [hexp_neg, div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, div_lt_div_iff₀ hUk
    (mul_pos (exp_pos _) hU1)]
  have hmul : ℓ_G * (exp (((k - 1 : ℕ) : ℝ) * (π / √2)) * layerBoundaryU 1) <
      ℓ_G * layerBoundaryU k :=
    mul_lt_mul_of_pos_left hgt hℓ
  nlinarith

/-- **Strict Core-Resolution Turbulence Ceiling**:
Whenever the `k`-th boundary radius (`k ≥ 2`) is not yet swallowed by turbulent eddies
of scale `L_turb > 0` (`L_turb ≤ r_k`), the layer index satisfies the strict logarithmic ceiling
`k < 1 + (√2 / π) ln(r_null / L_turb)`. -/
theorem turbulence_core_resolution_bound {ℓ_G L_turb : ℝ} {k : ℕ}
    (hℓ : 0 < ℓ_G) (hL : 0 < L_turb) (hk : 2 ≤ k)
    (hres : L_turb ≤ pointLayerRadius ℓ_G k) :
    (k : ℝ) < 1 + (√2 / π) * log (pointLayerRadius ℓ_G 1 / L_turb) := by
  have hlt := lt_of_le_of_lt hres (pointLayerRadius_lt_exp hℓ hk)
  have hr1 : 0 < pointLayerRadius ℓ_G 1 := div_pos hℓ (layerBoundaryU_pos le_rfl)
  have hexp_lt : exp (((k - 1 : ℕ) : ℝ) * (π / √2)) < pointLayerRadius ℓ_G 1 / L_turb := by
    rw [lt_div_iff₀ hL]
    have hmul := mul_lt_mul_of_pos_left hlt (exp_pos (((k - 1 : ℕ) : ℝ) * (π / √2)))
    have hcancel : exp (((k - 1 : ℕ) : ℝ) * (π / √2)) *
        (pointLayerRadius ℓ_G 1 * exp (-(((k - 1 : ℕ) : ℝ) * (π / √2)))) =
        pointLayerRadius ℓ_G 1 := by
      rw [mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    linarith
  have hlog := (Real.lt_log_iff_exp_lt (div_pos hr1 hL)).mpr hexp_lt
  have hcoeff : 0 < √2 / π := div_pos sqrt_two_pos pi_pos
  have hmul_log := mul_lt_mul_of_pos_left hlog hcoeff
  have hsimp : (√2 / π) * (((k - 1 : ℕ) : ℝ) * (π / √2)) = ((k - 1 : ℕ) : ℝ) := by
    field_simp [sqrt_two_ne_zero, pi_ne_zero]
  rw [hsimp] at hmul_log
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  linarith

/-- **Strict Shell-Thickness Turbulence Ceiling**:
Whenever the radial thickness `Δr_k = r_{k-1} - r_k` of Layer `k` (`k ≥ 3`) exceeds
`L_turb > 0` (`L_turb ≤ Δr_k`), the layer index satisfies the strict logarithmic ceiling
`k < 2 + (√2 / π) ln(r_null / L_turb)`. -/
theorem turbulence_shell_thickness_bound {ℓ_G L_turb : ℝ} {k : ℕ}
    (hℓ : 0 < ℓ_G) (hL : 0 < L_turb) (hk : 3 ≤ k)
    (hres : L_turb ≤ pointLayerThickness ℓ_G k) :
    (k : ℝ) < 2 + (√2 / π) * log (pointLayerRadius ℓ_G 1 / L_turb) := by
  have hrk_pos : 0 < pointLayerRadius ℓ_G k := div_pos hℓ (layerBoundaryU_pos (by omega))
  have hle_outer : L_turb ≤ pointLayerRadius ℓ_G (k - 1) := by
    unfold pointLayerThickness at hres
    linarith
  have hkm1 : 2 ≤ k - 1 := by omega
  have hbd := turbulence_core_resolution_bound hℓ hL hkm1 hle_outer
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  linarith

end DoubleSpacetimeTheory
