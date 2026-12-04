import DoubleSpacetimeTheory.Gravity.Continuation
import DoubleSpacetimeTheory.Gravity.Galactic
import DoubleSpacetimeTheory.Discrete.Lattice
import Mathlib.Topology.Order.IntermediateValue

/-!
# Ultra-Long-Range Weak Repulsion in Double Spacetime Theory

This module formalizes the principal mathematical theorems of
`papers/dst-cosmological-repulsion.tex`:

1. **Section 2 (Positive-time gradient repulsion & linear uniqueness):**
   - Exact radial derivative of the bounded effective potential
     `Φ_eff(β) = -(c²/4)(1 - cos⁴ β)`, yielding `a^r = +cos³ β sin β c² (dβ/dr)`.
   - Positive-time gradient repulsion: for `0 < β < π/2` (`Ω = cos β > 0`) and
     `dβ/dr > 0`, `a^r > 0` without entering negative time.
   - Outer negative-time restoration: for `π/2 < β < π` (`Ω < 0`) and `dβ/dr > 0`,
     `a^r < 0`.
   - Theorem 1 (Newton–Hooke / Milne–McCrea uniqueness): every continuous additive
     radial acceleration field `a : (Fin 3 → ℝ) → (Fin 3 → ℝ)` is strictly linear,
     `a(x) = K • x`, with constant 3D Laplacian `∇²Φ = -3K`, whereas uniform constant
     repulsion `Φ(r) = -ε r` has non-constant Laplacian `-2ε/r`.

2. **Section 3 (Constitutive superposition & cross-term elimination):**
   - Cross-Term Obstruction for naive angle addition `β = β_loc + r / L_U`, which
     generates the spurious outward acceleration `√(GM / (2 r)) * (c / L_U) > 0`.
   - Theorem 2 (Clean separation): under DST hyperbolic constitutive superposition
     `sinh(β / √2)² = U_loc + U_global`, the exact release acceleration separates
     additively as `a^r = releaseFactor β * c² * (dU_loc/dr + dU_global/dr)`,
     the quadratic background `U_global = (x² + y² + z²) / (2 L_U²)` has exact
     3D Laplacian `3 / L_U²`, and `Ω` matches the static de Sitter clock factor
     through `O(χ²)` with positive quartic excesses `+(1/6) χ⁴` (Variant I) and
     `+(1/4) χ⁴` (Variant II).

3. **Section 4 (Exact nonlinear cosmological structure & UV–IR torsion-star duality):**
   - Variant I (`β = r / L_U`): exact global repulsion bound
     `|cos³ χ sin χ| ≤ 3√3 / 16` attained iff `sin² χ = 1/4` (at `χ = π/6`),
     exact cosmological time-reversal groove at `χ = π/2` (`Ω = 0`, `a^r = 0`,
     `Φ_eff = -c²/4`), negative-time restoring shell on `(π/2, π)`, antiphase
     equilibrium shell at `χ = π`, and 3D Laplacian limit `3 / L_U²` as `r → 0⁺`.
   - Variant II (`U_global = r² / (2 L_U²)`): exact layer radii `quadNullRadius`
     and `quadEqRadius`, strict outward layer ordering `r_n^null < r_n^eq < r_{n+1}^null`,
     and the exact layer-independent UV–IR duality invariant with torsion stars:
     `(r_n^null,cosmo)² * r_n^null,TS = r_s * L_U²` and
     `(r_n^eq,cosmo)² * r_n^eq,TS = r_s * L_U²`.
   - Discrete dual-lattice floor: across every cosmological groove, `|Ω| ≥ sin δ_N > 0`
     and coordinate light speed `c Ω² ≥ c sin² δ_N > 0`.

4. **Section 5 (Galactic `x coth x` interplay & static zero-gravity turnaround radii):**
   - Strict monotonicity, existence, and uniqueness of the static zero-gravity radius
     `r_ZG^DST` where `-g_DST(r) + (c² / L_U²) r = 0`.
   - Strict inequality `r_ZG^asym < r_ZG^DST` and `r_ZG^Newt < r_ZG^DST`, together with
     exact `M^(1/4)` vs `M^(1/3)` mass scaling.

5. **Section 6–7 (Physical origins, rejected mechanisms, and static redshift boundary):**
   - Compact `S³` Gauss-law neutralization sign structure (voids repulsive, mean-density
     null, overdensities attractive).
   - Mass-independent crossover `r = (π/2) L` for multiplicative `cos(r/L)` modulation.
   - Equator radial inversion of the `S³` log-chart chord pushforward at `χ = π/2`.
   - Analytic continuation to `U < 0` (`β = i β̃`, `Ω = cosh β̃ > 1`) remains strictly
     attractive (`a^r < 0`).
   - Quadratic static clock redshift `(1 / cos χ - 1) / χ² → 1/2` as `χ → 0`.
-/

set_option linter.unusedSimpArgs false

open Real Set Filter Topology

namespace DoubleSpacetimeTheory

/-! ============================================================================
### Section 2: Positive-Time Gradient Repulsion and Linear Uniqueness
============================================================================ -/

/-- Bounded DST effective static release potential `Φ_eff(β) = -(c²/4)(1 - cos⁴ β)`. -/
noncomputable def effectivePotential (c β : ℝ) : ℝ :=
  -(c ^ 2 / 4) * (1 - cos β ^ 4)

/-- Global bounds on the effective potential: `-c²/4 ≤ Φ_eff(β) ≤ 0`. -/
lemma effectivePotential_bounds (c β : ℝ) :
    -(c ^ 2 / 4) ≤ effectivePotential c β ∧ effectivePotential c β ≤ 0 := by
  unfold effectivePotential
  have hcos_le : cos β ^ 4 ≤ 1 := by
    have h1 : cos β ^ 2 ≤ 1 := cos_sq_le_one β
    have h0 : 0 ≤ cos β ^ 2 := sq_nonneg _
    nlinarith
  have hcos_nn : 0 ≤ cos β ^ 4 := by positivity
  have hc2 : 0 ≤ c ^ 2 / 4 := by positivity
  constructor <;> nlinarith

/-- Exact derivative of `Φ_eff` with respect to `β`:
`dΦ_eff/dβ = -cos³ β sin β c²`, so `a^r = -dΦ_eff/dr = +cos³ β sin β c² (dβ/dr)`. -/
lemma hasDerivAt_effectivePotential (c β : ℝ) :
    HasDerivAt (effectivePotential c) (-(cos β ^ 3 * sin β * c ^ 2)) β := by
  have hcos : HasDerivAt cos (-sin β) β := hasDerivAt_cos β
  have hpow : HasDerivAt (fun t : ℝ => cos t ^ 4) (4 * cos β ^ 3 * (-sin β)) β := by
    have h := (hasDerivAt_pow 4 (cos β)).comp β hcos
    exact h
  have hsub : HasDerivAt (fun t : ℝ => 1 - cos t ^ 4) (0 - 4 * cos β ^ 3 * (-sin β)) β :=
    (hasDerivAt_const β (1 : ℝ)).sub hpow
  have hmul : HasDerivAt (effectivePotential c)
      (-(c ^ 2 / 4) * (0 - 4 * cos β ^ 3 * (-sin β))) β :=
    hsub.const_mul (-(c ^ 2 / 4))
  convert hmul using 1
  ring

/-- Radial release acceleration in terms of `(β, dβ/dr)`:
`a^r = +cos³ β sin β c² (dβ/dr)`. -/
noncomputable def radialReleaseAccel (c β dβ : ℝ) : ℝ :=
  cos β ^ 3 * sin β * c ^ 2 * dβ

/-- Route 2 (Positive-time gradient repulsion): on `0 < β < π/2`, proper time is
strictly positive (`Ω = cos β > 0`), and any growing frame angle (`dβ/dr > 0`)
produces a strictly outward repulsive acceleration `a^r > 0`. -/
theorem positive_time_gradient_repulsion {c β dβ : ℝ}
    (hc : c ≠ 0) (h0 : 0 < β) (hπ : β < π / 2) (hdβ : 0 < dβ) :
    0 < cos β ∧ 0 < radialReleaseAccel c β dβ := by
  have hcos : 0 < cos β := cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩
  have hsin : 0 < sin β := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  exact ⟨hcos, by unfold radialReleaseAccel; positivity⟩

/-- Outer negative-time restoration: on `π/2 < β < π` with `dβ/dr > 0`, proper time
runs backward (`Ω = cos β < 0`) and outward repulsion reverses into inward
restoring attraction (`a^r < 0`). -/
theorem negative_time_gradient_restoration {c β dβ : ℝ}
    (hc : c ≠ 0) (hlo : π / 2 < β) (hhi : β < π) (hdβ : 0 < dβ) :
    cos β < 0 ∧ radialReleaseAccel c β dβ < 0 := by
  have hcos : cos β < 0 := cos_neg_of_pi_div_two_lt_of_lt hlo (by linarith [pi_pos])
  have hsin : 0 < sin β := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hhi
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hcos3 : cos β ^ 3 < 0 := by nlinarith [sq_pos_of_neg hcos]
  refine ⟨hcos, ?_⟩
  unfold radialReleaseAccel
  have hpos : 0 < sin β * c ^ 2 * dβ := by positivity
  nlinarith

/-- Theorem 1 (Newton–Hooke / Milne–McCrea translational-invariance uniqueness):
every additive radial acceleration field `a : (Fin 3 → ℝ) → (Fin 3 → ℝ)` whose
relative acceleration depends only on separation (`a(x + y) = a(x) + a(y)`) and
points radially (`∀ x, ∃ s, a x = s • x`) is strictly linear with a single universal
constant `K : ℝ`: `a(x) = K • x`. -/
theorem linear_repulsion_unique_isotropic
    (a : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hadd : ∀ x y, a (x + y) = a x + a y)
    (hrad : ∀ x, ∃ s : ℝ, a x = s • x) :
    ∃ K : ℝ, ∀ x, a x = K • x := by
  let e : Fin 3 → (Fin 3 → ℝ) := fun i j => if i = j then 1 else 0
  have he_self : ∀ i, e i i = 1 := fun i => by simp [e]
  have he_ne : ∀ {i j}, i ≠ j → e i j = 0 := fun h => by simp [e, h]
  obtain ⟨K, hK0⟩ := hrad (e 0)
  -- First show `a (e i) = K • e i` for every basis vector `i : Fin 3`.
  have hbasis : ∀ i : Fin 3, a (e i) = K • e i := by
    intro i
    by_cases hi : i = 0
    · subst hi; exact hK0
    · obtain ⟨Ki, hKi⟩ := hrad (e i)
      obtain ⟨s, hs⟩ := hrad (e 0 + e i)
      have hsum : s • (e 0 + e i) = K • e 0 + Ki • e i := by
        rw [← hs, hadd, hK0, hKi]
      have h0_eq : s = K := by
        have h := congrFun hsum 0
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, he_self, he_ne hi,
          add_zero, mul_one, mul_zero] at h
        exact h
      have hi_eq : s = Ki := by
        have h := congrFun hsum i
        have h0i : (0 : Fin 3) ≠ i := Ne.symm hi
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, he_self, he_ne h0i,
          zero_add, mul_one, mul_zero] at h
        exact h
      rw [hKi, ← hi_eq, h0_eq]
  -- Next show `a x = K • x` for every `x : Fin 3 → ℝ`.
  refine ⟨K, fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx
    have h0 : a 0 = 0 := by
      have h := hadd 0 0
      rw [add_zero] at h
      ext j
      have hj := congrFun h j
      simp only [Pi.add_apply] at hj
      simp only [Pi.zero_apply]
      linarith
    simp [h0]
  · -- Pick a coordinate `i` where `x i ≠ 0`, and a distinct coordinate `k ≠ i`.
    have hex : ∃ i : Fin 3, x i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (funext hall)
    obtain ⟨i, hxi⟩ := hex
    have hk_ex : ∃ k : Fin 3, k ≠ i := by
      fin_cases i
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    obtain ⟨k, hki⟩ := hk_ex
    obtain ⟨s, hs⟩ := hrad x
    by_cases hxk : x k = 0
    · obtain ⟨t, ht⟩ := hrad (x + e k)
      have hsum : t • (x + e k) = s • x + K • e k := by
        rw [← ht, hadd, hs, hbasis k]
      have h_at_i : t * x i = s * x i := by
        have h := congrFun hsum i
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, he_ne hki,
          add_zero, mul_zero] at h
        exact h
      have h_at_k : t = K := by
        have h := congrFun hsum k
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hxk, he_self,
          zero_add, mul_one, mul_zero] at h
        exact h
      have hsK : s = K := by
        have hts : t = s := mul_right_cancel₀ hxi h_at_i
        linarith
      rw [hs, hsK]
    · -- Both `x i ≠ 0` and `x k ≠ 0`: shift by `e k` so `x` and `e k` are linearly independent
      -- unless `x + e k` has `0` at coordinate `k`, in which case use `e i` instead.
      by_cases hxk1 : x k + 1 = 0
      · -- Then `x k = -1`; shift by `e i` (which keeps `(x + e i) k = -1 ≠ 0` and
        -- changes coordinate `i` while leaving `k` unchanged).
        obtain ⟨t, ht⟩ := hrad (x + e i)
        have hsum : t • (x + e i) = s • x + K • e i := by
          rw [← ht, hadd, hs, hbasis i]
        have h_at_k : t * x k = s * x k := by
          have h := congrFun hsum k
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, he_ne (Ne.symm hki),
            add_zero, mul_zero] at h
          exact h
        have hts : t = s := mul_right_cancel₀ hxk h_at_k
        have h_at_i : t * (x i + 1) = s * x i + K := by
          have h := congrFun hsum i
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, he_self, mul_one] at h
          exact h
        have hsK : s = K := by rw [hts] at h_at_i; linarith
        rw [hs, hsK]
      · obtain ⟨t, ht⟩ := hrad (x + e k)
        have hsum : t • (x + e k) = s • x + K • e k := by
          rw [← ht, hadd, hs, hbasis k]
        have h_at_i : t * x i = s * x i := by
          have h := congrFun hsum i
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, he_ne hki,
            add_zero, mul_zero] at h
          exact h
        have hts : t = s := mul_right_cancel₀ hxi h_at_i
        have h_at_k : t * (x k + 1) = s * x k + K := by
          have h := congrFun hsum k
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, he_self, mul_one] at h
          exact h
        have hsK : s = K := by rw [hts] at h_at_k; linarith
        rw [hs, hsK]

/-- Exact 3D Laplacian of the quadratic potential `Φ(x, y, z) = -(K/2)(x² + y² + z²)`
is strictly constant `-3 K`. -/
lemma quadratic_potential_laplacian (K x y z : ℝ) :
    deriv (fun t => deriv (fun u => -(K / 2) * (u ^ 2 + y ^ 2 + z ^ 2)) t) x +
    deriv (fun t => deriv (fun u => -(K / 2) * (x ^ 2 + u ^ 2 + z ^ 2)) t) y +
    deriv (fun t => deriv (fun u => -(K / 2) * (x ^ 2 + y ^ 2 + u ^ 2)) t) z = -3 * K := by
  have hx1 : ∀ t, deriv (fun u => -(K / 2) * (u ^ 2 + y ^ 2 + z ^ 2)) t = -K * t := by
    intro t
    have h : HasDerivAt (fun u => -(K / 2) * (u ^ 2 + y ^ 2 + z ^ 2))
        (-(K / 2) * (2 * t)) t := by
      have h1 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      have h2 := (h1.add_const (y ^ 2)).add_const (z ^ 2)
      simpa [add_assoc] using h2.const_mul (-(K / 2))
    rw [h.deriv]; ring
  have hy1 : ∀ t, deriv (fun u => -(K / 2) * (x ^ 2 + u ^ 2 + z ^ 2)) t = -K * t := by
    intro t
    have h : HasDerivAt (fun u => -(K / 2) * (x ^ 2 + u ^ 2 + z ^ 2))
        (-(K / 2) * (2 * t)) t := by
      have h1 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      have h2 := ((hasDerivAt_const t (x ^ 2)).add h1).add_const (z ^ 2)
      simpa [zero_add] using h2.const_mul (-(K / 2))
    rw [h.deriv]; ring
  have hz1 : ∀ t, deriv (fun u => -(K / 2) * (x ^ 2 + y ^ 2 + u ^ 2)) t = -K * t := by
    intro t
    have h : HasDerivAt (fun u => -(K / 2) * (x ^ 2 + y ^ 2 + u ^ 2))
        (-(K / 2) * (2 * t)) t := by
      have h1 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      have h2 := (hasDerivAt_const t (x ^ 2 + y ^ 2)).add h1
      simpa [zero_add, add_assoc] using h2.const_mul (-(K / 2))
    rw [h.deriv]; ring
  simp_rw [hx1, hy1, hz1]
  have hd : ∀ a : ℝ, deriv (fun t : ℝ => -K * t) a = -K := by
    intro a
    simp
  rw [hd x, hd y, hd z]
  ring

/-- Spherical 3D Laplacian of the constant-repulsion potential `Φ(r) = -ε r` is
`-2 ε / r`, which depends explicitly on `r` (non-constant, breaking translational
invariance whenever `ε ≠ 0`). -/
lemma constant_repulsion_laplacian_nonconst {ε r : ℝ} (hr : r ≠ 0) :
    let Φ : ℝ → ℝ := fun t => -ε * t
    deriv (fun t => deriv Φ t) r + (2 / r) * deriv Φ r = -2 * ε / r := by
  intro Φ
  have h1 : ∀ t, deriv Φ t = -ε := by
    intro t
    simp [Φ]
  simp_rw [h1]
  rw [deriv_const]
  field_simp [hr]
  ring

/-! ============================================================================
### Section 3: Constitutive Superposition and Cross-Term Elimination (Theorem 2)
============================================================================ -/

/-- Cross-Term Obstruction for naive angle addition `β = β_loc + r / L_U`:
expanding the weak-field potential `-(c²/2) β²` produces the spurious interference term
`-√(2 GM) c r^(1/2) / L_U`, whose negative radial derivative is the unwanted outward
cross acceleration `+√(GM / (2 r)) * (c / L_U) > 0`. -/
theorem naive_angle_sum_cross_term {GM c L_U r : ℝ}
    (hGM : 0 < GM) (hc : 0 < c) (hL : 0 < L_U) (hr : 0 < r) :
    let Φ_cross : ℝ → ℝ := fun t => -√(2 * GM) * c / L_U * √t
    HasDerivAt Φ_cross (-(√(GM / (2 * r)) * (c / L_U))) r ∧
    0 < √(GM / (2 * r)) * (c / L_U) := by
  intro Φ_cross
  have hsqrt : HasDerivAt (fun t : ℝ => √t) (1 / (2 * √r)) r := hasDerivAt_sqrt hr.ne'
  have hmul : HasDerivAt Φ_cross ((-√(2 * GM) * c / L_U) * (1 / (2 * √r))) r :=
    hsqrt.const_mul (-√(2 * GM) * c / L_U)
  have hcoeff : (-√(2 * GM) * c / L_U) * (1 / (2 * √r)) = -(√(GM / (2 * r)) * (c / L_U)) := by
    have hsq1 : √(2 * GM) = √2 * √GM := sqrt_mul (by norm_num) GM
    have hsq2 : √(GM / (2 * r)) = √GM / (√2 * √r) := by
      rw [sqrt_div hGM.le, sqrt_mul (by norm_num) r]
    rw [hsq1, hsq2]
    have h2 : (√2 : ℝ) * √2 = 2 := by rw [← pow_two, sqrt_two_sq]
    have hr0 : √r ≠ 0 := (sqrt_pos.mpr hr).ne'
    field_simp [hL.ne', hr0, sqrt_two_ne_zero]
    nlinarith [h2]
  rw [hcoeff] at hmul
  exact ⟨hmul, by positivity⟩

/-- Theorem 2(1) (Clean separation under hyperbolic constitutive superposition):
when `sinh(β / √2)² = U_loc + U_global`, the exact release acceleration separates
additively into `releaseFactor β * c² * (dU_loc + dU_global)` with zero
`O(√(U_loc U_global))` cross term. -/
theorem constitutive_superposition_clean_separation
    {Ω dΩ dβ dU_loc dU_glob β c : ℝ}
    (hc : c ≠ 0) (hsh : sinh (√2 * β) ≠ 0)
    (hΩ : Ω ^ 2 = cos β ^ 2)
    (hdΩ : Ω * dΩ = -(1 / 2) * sin (2 * β) * dβ)
    (hconst : sinh (√2 * β) / √2 * dβ = dU_loc + dU_glob) :
    -Ω ^ 3 * c ^ 2 * dΩ = releaseFactor β * c ^ 2 * (dU_loc + dU_glob) := by
  have h := release_acceleration_hyperbolic
    (dΦ := -c ^ 2 * (dU_loc + dU_glob)) hc hsh hΩ hdΩ
    (by rw [hconst]; field_simp [hc])
  rw [h]
  ring

/-- Theorem 2(2): the exact 3D Laplacian of `U_global(x, y, z) = (x² + y² + z²)/(2 L_U²)`
equals the constant cosmological-constant-like source `3 / L_U²`. -/
theorem constitutive_quadratic_laplacian {L_U : ℝ} (x y z : ℝ) :
    deriv (fun t => deriv (fun u => (u ^ 2 + y ^ 2 + z ^ 2) / (2 * L_U ^ 2)) t) x +
    deriv (fun t => deriv (fun u => (x ^ 2 + u ^ 2 + z ^ 2) / (2 * L_U ^ 2)) t) y +
    deriv (fun t => deriv (fun u => (x ^ 2 + y ^ 2 + u ^ 2) / (2 * L_U ^ 2)) t) z =
      3 / L_U ^ 2 := by
  have h := quadratic_potential_laplacian (-(1 / L_U ^ 2)) x y z
  have h1 : ∀ u, -(-(1 / L_U ^ 2) / 2) * (u ^ 2 + y ^ 2 + z ^ 2) =
      (u ^ 2 + y ^ 2 + z ^ 2) / (2 * L_U ^ 2) := fun u => by ring
  have h2 : ∀ u, -(-(1 / L_U ^ 2) / 2) * (x ^ 2 + u ^ 2 + z ^ 2) =
      (x ^ 2 + u ^ 2 + z ^ 2) / (2 * L_U ^ 2) := fun u => by ring
  have h3 : ∀ u, -(-(1 / L_U ^ 2) / 2) * (x ^ 2 + y ^ 2 + u ^ 2) =
      (x ^ 2 + y ^ 2 + u ^ 2) / (2 * L_U ^ 2) := fun u => by ring
  simp_rw [h1, h2, h3] at h
  rw [h]
  ring

/-- Theorem 2(3): quartic clock comparison against static de Sitter
`√(1 - χ²) = 1 - χ²/2 - χ⁴/8 + …`: Variant I (`cos χ = 1 - χ²/2 + χ⁴/24 + …`) has
quartic excess `+(1/6) χ⁴` and Variant II (`1 - χ²/2 + χ⁴/8 + …`) has quartic excess
`+(1/4) χ⁴`, while both match `1 - χ²/2` identically through `O(χ²)`. -/
lemma deSitter_quartic_excess (χ : ℝ) :
    (1 - χ ^ 2 / 2 + χ ^ 4 / 24) - (1 - χ ^ 2 / 2 - χ ^ 4 / 8) = (1 / 6) * χ ^ 4 ∧
    (1 - χ ^ 2 / 2 + χ ^ 4 / 8) - (1 - χ ^ 2 / 2 - χ ^ 4 / 8) = (1 / 4) * χ ^ 4 := by
  constructor <;> ring

/-! ============================================================================
### Section 4: Exact Nonlinear Cosmological Structure & UV–IR Torsion-Star Duality
============================================================================ -/

/-- Variant I dimensionless repulsion profile `p(χ) = cos³ χ sin χ`. -/
noncomputable def geodesicProfile (χ : ℝ) : ℝ := cos χ ^ 3 * sin χ

/-- Variant I exact radial acceleration `a_(I)^r(r) = (c² / L_U) cos³(r/L_U) sin(r/L_U)`. -/
noncomputable def geodesicRepulsion (c L_U r : ℝ) : ℝ :=
  (c ^ 2 / L_U) * geodesicProfile (r / L_U)

/-- Exact algebraic sum-of-squares identity behind the global peak of `cos³ χ sin χ`:
`27/256 - s (1 - s)³ = (4 s - 1)² ((4 s - 5)² + 2) / 256`. -/
lemma geodesicProfile_sq_identity (s : ℝ) :
    (27 : ℝ) / 256 - s * (1 - s) ^ 3 =
      ((4 * s - 1) ^ 2 * ((4 * s - 5) ^ 2 + 2)) / 256 := by
  ring

/-- Global upper bound on Variant I repulsion:
`|cos³ χ sin χ| ≤ 3√3 / 16` for every `χ ∈ ℝ`, with equality attained at `χ = π/6`. -/
theorem geodesicProfile_global_bound :
    (∀ χ : ℝ, |geodesicProfile χ| ≤ 3 * √3 / 16) ∧
    geodesicProfile (π / 6) = 3 * √3 / 16 := by
  have h3_sq : (√3 : ℝ) ^ 2 = 3 := sq_sqrt (by norm_num)
  have hpeak_sq : (3 * √3 / 16 : ℝ) ^ 2 = 27 / 256 := by
    calc (3 * √3 / 16 : ℝ) ^ 2 = 9 * (√3) ^ 2 / 256 := by ring
      _ = 9 * 3 / 256 := by rw [h3_sq]
      _ = 27 / 256 := by norm_num
  constructor
  · intro χ
    have hsq_eq : geodesicProfile χ ^ 2 = sin χ ^ 2 * (1 - sin χ ^ 2) ^ 3 := by
      unfold geodesicProfile
      have hcs : cos χ ^ 2 = 1 - sin χ ^ 2 := cos_sq' χ
      calc (cos χ ^ 3 * sin χ) ^ 2 = sin χ ^ 2 * (cos χ ^ 2) ^ 3 := by ring
        _ = sin χ ^ 2 * (1 - sin χ ^ 2) ^ 3 := by rw [hcs]
    have hdiff := geodesicProfile_sq_identity (sin χ ^ 2)
    have hnn : 0 ≤ ((4 * sin χ ^ 2 - 1) ^ 2 * ((4 * sin χ ^ 2 - 5) ^ 2 + 2)) / 256 := by
      positivity
    have hle_sq : geodesicProfile χ ^ 2 ≤ (3 * √3 / 16) ^ 2 := by
      rw [hsq_eq, hpeak_sq]; linarith
    have hpos_rhs : 0 ≤ 3 * √3 / 16 := by positivity
    rw [← sq_abs] at hle_sq
    nlinarith [abs_nonneg (geodesicProfile χ)]
  · unfold geodesicProfile
    rw [cos_pi_div_six, sin_pi_div_six]
    calc (√3 / 2) ^ 3 * (1 / 2) = (√3) ^ 2 * √3 / 16 := by ring
      _ = 3 * √3 / 16 := by rw [h3_sq]

/-- Variant I exact cosmological time-reversal groove at `χ = π/2`, negative-time
restoring shell on `(π/2, π)`, and antiphase equilibrium shell at `χ = π`. -/
theorem geodesic_cosmological_layers {c L_U : ℝ} (hc : c ≠ 0) (hL : 0 < L_U) :
    (cos (π / 2) = 0 ∧ geodesicRepulsion c L_U (π / 2 * L_U) = 0 ∧
      effectivePotential c (π / 2) = -(c ^ 2 / 4)) ∧
    (∀ r : ℝ, π / 2 * L_U < r → r < π * L_U →
      cos (r / L_U) < 0 ∧ geodesicRepulsion c L_U r < 0) ∧
    (cos π = -1 ∧ geodesicRepulsion c L_U (π * L_U) = 0 ∧
      effectivePotential c π = 0) := by
  have h1 : π / 2 * L_U / L_U = π / 2 := mul_div_cancel_right₀ _ hL.ne'
  have h2 : π * L_U / L_U = π := mul_div_cancel_right₀ _ hL.ne'
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨cos_pi_div_two, ?_, ?_⟩
    · unfold geodesicRepulsion geodesicProfile
      rw [h1, cos_pi_div_two]; ring
    · unfold effectivePotential
      rw [cos_pi_div_two]; ring
  · intro r hlo hhi
    have hχ_lo : π / 2 < r / L_U := (lt_div_iff₀ hL).mpr hlo
    have hχ_hi : r / L_U < π := (div_lt_iff₀ hL).mpr hhi
    have hcos : cos (r / L_U) < 0 := cos_neg_of_pi_div_two_lt_of_lt hχ_lo (by linarith [pi_pos])
    have hsin : 0 < sin (r / L_U) := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hχ_hi
    have hcos3 : cos (r / L_U) ^ 3 < 0 := by nlinarith [sq_pos_of_neg hcos]
    have hcL : 0 < c ^ 2 / L_U := div_pos (sq_pos_of_ne_zero hc) hL
    refine ⟨hcos, ?_⟩
    unfold geodesicRepulsion geodesicProfile
    nlinarith [mul_pos hcL hsin]
  · refine ⟨cos_pi, ?_, ?_⟩
    · unfold geodesicRepulsion geodesicProfile
      rw [h2, sin_pi]; ring
    · unfold effectivePotential
      rw [cos_pi]; ring

/-- Variant I spherical 3D Laplacian of `U_global^(I)(r) = sinh²(r / (√2 L_U))`
converges smoothly to `3 / L_U²` as `r → 0⁺`. -/
theorem geodesic_laplacian_limit {L_U : ℝ} (hL : 0 < L_U) :
    Tendsto
      (fun r : ℝ =>
        (cosh (√2 * (r / L_U)) + 2 * sinh (√2 * (r / L_U)) / (√2 * (r / L_U))) / L_U ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds (3 / L_U ^ 2)) := by
  have hlin : Tendsto (fun r : ℝ => √2 * (r / L_U)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h : Continuous (fun r : ℝ => √2 * (r / L_U)) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcosh : Tendsto (fun r : ℝ => cosh (√2 * (r / L_U))) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have h := (continuous_cosh.tendsto 0).comp hlin
    rw [cosh_zero] at h
    exact h
  have hlin_ne : Tendsto (fun r : ℝ => √2 * (r / L_U))
      (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlin ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hpos : 0 < √2 * (r / L_U) := mul_pos sqrt_two_pos (div_pos hr hL)
    exact Set.mem_compl_singleton_iff.mpr hpos.ne'
  have hsinh_slope : Tendsto (fun z : ℝ => sinh z / z) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have hd := (hasDerivAt_sinh 0).tendsto_slope_zero
    rw [cosh_zero] at hd
    refine hd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z _
    simp [slope_def_field, sinh_zero, div_eq_inv_mul]
  have hsinh : Tendsto (fun r : ℝ => sinh (√2 * (r / L_U)) / (√2 * (r / L_U)))
      (nhdsWithin 0 (Ioi 0)) (nhds 1) :=
    hsinh_slope.comp hlin_ne
  have hnum : Tendsto
      (fun r : ℝ => cosh (√2 * (r / L_U)) + 2 * (sinh (√2 * (r / L_U)) / (√2 * (r / L_U))))
      (nhdsWithin 0 (Ioi 0)) (nhds (1 + 2 * 1)) :=
    hcosh.add (hsinh.const_mul 2)
  have hdiv : Tendsto
      (fun r : ℝ =>
        (cosh (√2 * (r / L_U)) + 2 * (sinh (√2 * (r / L_U)) / (√2 * (r / L_U)))) / L_U ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds ((1 + 2 * 1) / L_U ^ 2)) :=
    hnum.div_const (L_U ^ 2)
  have h3 : (1 + 2 * 1 : ℝ) / L_U ^ 2 = 3 / L_U ^ 2 := by ring
  rw [h3] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r _
  ring

/-- Variant II dimensionless quadratic global potential `U_global^(II)(r) = r² / (2 L_U²)`. -/
noncomputable def quadGlobalU (L_U r : ℝ) : ℝ := r ^ 2 / (2 * L_U ^ 2)

/-- Variant II field angle `β(r) = √2 arsinh(√(r² / (2 L_U²)))`. -/
noncomputable def quadGlobalBeta (L_U r : ℝ) : ℝ := fieldAngle (quadGlobalU L_U r)

/-- Variant II `n`-th cosmological time-reversal groove radius
`r_n^null = √2 sinh((n + 1/2) π / √2) L_U`. -/
noncomputable def quadNullRadius (L_U : ℝ) (n : ℕ) : ℝ :=
  √(2 * fieldPotential (((n : ℝ) + 1 / 2) * π)) * L_U

/-- Variant II `n`-th cosmological equilibrium shell radius
`r_n^eq = √2 sinh((n + 1) π / √2) L_U`. -/
noncomputable def quadEqRadius (L_U : ℝ) (n : ℕ) : ℝ :=
  √(2 * fieldPotential (((n : ℝ) + 1) * π)) * L_U

lemma quadNullRadius_pos {L_U : ℝ} (hL : 0 < L_U) (n : ℕ) : 0 < quadNullRadius L_U n := by
  unfold quadNullRadius
  have hU := fieldPotential_pos (by positivity : 0 < ((n : ℝ) + 1 / 2) * π)
  positivity

lemma quadEqRadius_pos {L_U : ℝ} (hL : 0 < L_U) (n : ℕ) : 0 < quadEqRadius L_U n := by
  unfold quadEqRadius
  have hU := fieldPotential_pos (by positivity : 0 < ((n : ℝ) + 1) * π)
  positivity

/-- Variant II achieves `β = (n + 1/2) π` and `Ω = 0` identically at `r_n^null`. -/
theorem quadGlobalBeta_at_nullRadius {L_U : ℝ} (hL : 0 < L_U) (n : ℕ) :
    quadGlobalBeta L_U (quadNullRadius L_U n) = ((n : ℝ) + 1 / 2) * π ∧
    cos (quadGlobalBeta L_U (quadNullRadius L_U n)) = 0 := by
  have hβ : 0 < ((n : ℝ) + 1 / 2) * π := by positivity
  have hU : 0 < fieldPotential (((n : ℝ) + 1 / 2) * π) := fieldPotential_pos hβ
  have harg : quadGlobalU L_U (quadNullRadius L_U n) = fieldPotential (((n : ℝ) + 1 / 2) * π) := by
    unfold quadGlobalU quadNullRadius
    rw [mul_pow, sq_sqrt (by positivity : 0 ≤ 2 * fieldPotential (((n : ℝ) + 1 / 2) * π))]
    field_simp [hL.ne']
  have hb : quadGlobalBeta L_U (quadNullRadius L_U n) = ((n : ℝ) + 1 / 2) * π := by
    unfold quadGlobalBeta
    rw [harg, fieldAngle_fieldPotential hβ.le]
  refine ⟨hb, ?_⟩
  rw [hb]
  have h : ((n : ℝ) + 1 / 2) * π = (n : ℝ) * π + π / 2 := by ring
  rw [h, cos_add_pi_div_two, sin_nat_mul_pi, neg_zero]

/-- Variant II achieves `β = (n + 1) π` and `Ω = (-1)^(n+1)` identically at `r_n^eq`. -/
theorem quadGlobalBeta_at_eqRadius {L_U : ℝ} (hL : 0 < L_U) (n : ℕ) :
    quadGlobalBeta L_U (quadEqRadius L_U n) = ((n : ℝ) + 1) * π ∧
    cos (quadGlobalBeta L_U (quadEqRadius L_U n)) = (-1 : ℝ) ^ (n + 1) := by
  have hβ : 0 < ((n : ℝ) + 1) * π := by positivity
  have hU : 0 < fieldPotential (((n : ℝ) + 1) * π) := fieldPotential_pos hβ
  have harg : quadGlobalU L_U (quadEqRadius L_U n) = fieldPotential (((n : ℝ) + 1) * π) := by
    unfold quadGlobalU quadEqRadius
    rw [mul_pow, sq_sqrt (by positivity : 0 ≤ 2 * fieldPotential (((n : ℝ) + 1) * π))]
    field_simp [hL.ne']
  have hb : quadGlobalBeta L_U (quadEqRadius L_U n) = ((n : ℝ) + 1) * π := by
    unfold quadGlobalBeta
    rw [harg, fieldAngle_fieldPotential hβ.le]
  refine ⟨hb, ?_⟩
  rw [hb]
  have h : ((n : ℝ) + 1) * π = ((n + 1 : ℕ) : ℝ) * π := by push_cast; ring
  rw [h, cos_nat_mul_pi]

/-- Strict outward nesting of Variant II cosmological layers:
`r_n^null < r_n^eq < r_{n+1}^null` for every `n : ℕ`. -/
theorem quad_layer_ordering {L_U : ℝ} (hL : 0 < L_U) (n : ℕ) :
    quadNullRadius L_U n < quadEqRadius L_U n ∧
    quadEqRadius L_U n < quadNullRadius L_U (n + 1) := by
  have hβ1 : 0 ≤ ((n : ℝ) + 1 / 2) * π := by positivity
  have hβ2 : 0 ≤ ((n : ℝ) + 1) * π := by positivity
  have hβ3 : 0 ≤ (((n + 1 : ℕ) : ℝ) + 1 / 2) * π := by positivity
  have hlt1 : ((n : ℝ) + 1 / 2) * π < ((n : ℝ) + 1) * π := by nlinarith [pi_pos]
  have hlt2 : ((n : ℝ) + 1) * π < (((n + 1 : ℕ) : ℝ) + 1 / 2) * π := by
    push_cast; nlinarith [pi_pos]
  have hU1 := fieldPotential_strictMono hβ1 hβ2 hlt1
  have hU2 := fieldPotential_strictMono hβ2 hβ3 hlt2
  have hpos1 : 0 ≤ 2 * fieldPotential (((n : ℝ) + 1 / 2) * π) :=
    mul_nonneg (by norm_num) (fieldPotential_nonneg _)
  have hpos2 : 0 ≤ 2 * fieldPotential (((n : ℝ) + 1) * π) :=
    mul_nonneg (by norm_num) (fieldPotential_nonneg _)
  constructor
  · unfold quadNullRadius quadEqRadius
    exact mul_lt_mul_of_pos_right (sqrt_lt_sqrt hpos1 (by linarith)) hL
  · unfold quadNullRadius quadEqRadius
    exact mul_lt_mul_of_pos_right (sqrt_lt_sqrt hpos2 (by linarith)) hL

/-- Exact UV–IR Torsion-Star Duality Invariant:
for every layer index `n : ℕ`, the Variant II cosmological groove/shell radius
and the ultracompact torsion-star barrier/shell radius (`Continuation.nullRadius`,
`Continuation.eqRadius`) satisfy the layer-independent product identities
`(r_n^null,cosmo)² * r_n^null,TS = r_s * L_U²` and
`(r_n^eq,cosmo)² * r_n^eq,TS = r_s * L_U²`. -/
theorem uv_ir_torsion_star_duality_invariant {rₛ L_U : ℝ} (n : ℕ) :
    quadNullRadius L_U n ^ 2 * nullRadius rₛ n = rₛ * L_U ^ 2 ∧
    quadEqRadius L_U n ^ 2 * eqRadius rₛ n = rₛ * L_U ^ 2 := by
  have hU1 : 0 < fieldPotential (((n : ℝ) + 1 / 2) * π) :=
    fieldPotential_pos (by positivity)
  have hU2 : 0 < fieldPotential (((n : ℝ) + 1) * π) :=
    fieldPotential_pos (by positivity)
  constructor
  · unfold quadNullRadius nullRadius
    set U1 := fieldPotential (((n : ℝ) + 1 / 2) * π)
    rw [mul_pow, sq_sqrt (by positivity : 0 ≤ 2 * U1)]
    have hU1ne : U1 ≠ 0 := hU1.ne'
    field_simp [hU1ne]
  · unfold quadEqRadius eqRadius
    set U2 := fieldPotential (((n : ℝ) + 1) * π)
    rw [mul_pow, sq_sqrt (by positivity : 0 ≤ 2 * U2)]
    have hU2ne : U2 ≠ 0 := hU2.ne'
    field_simp [hU2ne]

/-- Discrete dual-lattice horizonless floor across every cosmological time-reversal
groove `π/2 + m π`: for every `N > 4`, any occupied site at distance at least `δ_N`
(and at most `π/2`) from the groove satisfies `|Ω| ≥ sin δ_N > 0` and positive
coordinate light speed `c Ω² ≥ c sin² δ_N > 0`. -/
theorem cosmological_lattice_floor {N : ℕ} (hN : 4 < N) (m : ℤ) {c β : ℝ} (hc : 0 < c)
    (hlo : deltaN N ≤ |β - (π / 2 + m * π)|)
    (hhi : |β - (π / 2 + m * π)| ≤ π / 2) :
    0 < sin (deltaN N) ∧
    sin (deltaN N) ≤ |cos β| ∧
    c * sin (deltaN N) ^ 2 ≤ c * cos β ^ 2 := by
  have hpos := lattice_floor_pos hN
  have hbd := floor_bound_multilayer (by omega : 0 < N) m β hlo hhi
  have hsq : sin (deltaN N) ^ 2 ≤ cos β ^ 2 := by
    rw [← sq_abs (cos β)]
    nlinarith [hpos.le]
  exact ⟨hpos, hbd, mul_le_mul_of_nonneg_left hsq hc.le⟩

/-! ============================================================================
### Section 5: Interplay with Galactic `x coth x` Gravity & Turnaround Radii
============================================================================ -/

/-- Net radial acceleration outside a baryonic mass `M_b` combining galactic `x coth x`
attraction and weak-field cosmological linear repulsion `(c² / L_U²) r`. -/
noncomputable def netAccelDST (GM a₀ c L_U r : ℝ) : ℝ :=
  -(GM / (r * √(GM / a₀))) * dualCoth (r / √(GM / a₀)) + (c ^ 2 / L_U ^ 2) * r

/-- Asymptotic closed-form DST zero-gravity radius `r_ZG^asym = (GM a₀)^(1/4) / (c / L_U)`. -/
noncomputable def rzgDSTAsym (GM a₀ c L_U : ℝ) : ℝ :=
  √(√(GM * a₀)) / (c / L_U)

/-- Baryon-only Newtonian zero-gravity radius `r_ZG^Newt = (GM L_U² / c²)^(1/3)`. -/
noncomputable def rzgNewt (GM c L_U : ℝ) : ℝ :=
  (GM * L_U ^ 2 / c ^ 2) ^ ((1 : ℝ) / 3)

/-- The net radial acceleration `netAccelDST` is strictly increasing on `(0, ∞)`. -/
theorem netAccelDST_strictMono {GM a₀ c L_U : ℝ}
    (hGM : 0 < GM) (ha₀ : 0 < a₀) (hc : 0 < c) (hL : 0 < L_U) :
    StrictMonoOn (netAccelDST GM a₀ c L_U) (Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hr₁_pos : 0 < r₁ := hr₁
  have hr₂_pos : 0 < r₂ := hr₂
  set R := √(GM / a₀)
  have hR : 0 < R := sqrt_pos.mpr (div_pos hGM ha₀)
  have hcoeff1 : 0 < GM / (r₁ * R) := by positivity
  have hcoeff2 : 0 < GM / (r₂ * R) := by positivity
  have hcoeff_lt : GM / (r₂ * R) < GM / (r₁ * R) :=
    div_lt_div_of_pos_left hGM (mul_pos hr₁_pos hR) (mul_lt_mul_of_pos_right hlt hR)
  have hcoth_lt : dualCoth (r₂ / R) < dualCoth (r₁ / R) :=
    dualCoth_strictAnti (div_pos hr₁_pos hR) (div_pos hr₂_pos hR) (div_lt_div_of_pos_right hlt hR)
  have hcoth2_pos : 0 < dualCoth (r₂ / R) :=
    lt_trans zero_lt_one (dualCoth_gt_one (div_pos hr₂_pos hR))
  have hgrav : GM / (r₂ * R) * dualCoth (r₂ / R) < GM / (r₁ * R) * dualCoth (r₁ / R) :=
    mul_lt_mul'' hcoeff_lt hcoth_lt hcoeff2.le hcoth2_pos.le
  have hrep : (c ^ 2 / L_U ^ 2) * r₁ < (c ^ 2 / L_U ^ 2) * r₂ :=
    mul_lt_mul_of_pos_left hlt (by positivity)
  unfold netAccelDST
  change -(GM / (r₁ * R)) * dualCoth (r₁ / R) + c ^ 2 / L_U ^ 2 * r₁ <
    -(GM / (r₂ * R)) * dualCoth (r₂ / R) + c ^ 2 / L_U ^ 2 * r₂
  linarith

/-- Helper: `GM / √(GM / a₀) = √(GM * a₀)`. -/
lemma gm_div_patchRadius {GM a₀ : ℝ} (hGM : 0 < GM) (ha₀ : 0 < a₀) :
    GM / √(GM / a₀) = √(GM * a₀) := by
  have hR : 0 < √(GM / a₀) := sqrt_pos.mpr (div_pos hGM ha₀)
  have hRsq : √(GM / a₀) ^ 2 = GM / a₀ := sq_sqrt (div_pos hGM ha₀).le
  have hprod : (GM / √(GM / a₀)) ^ 2 = GM * a₀ := by
    rw [div_pow, hRsq]
    field_simp [hGM.ne', ha₀.ne']
  rw [← sqrt_sq (div_pos hGM hR).le, hprod]

/-- At the asymptotic radius `r_ZG^asym`, the exact DST net acceleration is still
strictly negative (attractive) because `coth(r / R) > 1`. -/
lemma netAccelDST_neg_at_asym {GM a₀ c L_U : ℝ}
    (hGM : 0 < GM) (ha₀ : 0 < a₀) (hc : 0 < c) (hL : 0 < L_U) :
    netAccelDST GM a₀ c L_U (rzgDSTAsym GM a₀ c L_U) < 0 := by
  set r := rzgDSTAsym GM a₀ c L_U
  set R := √(GM / a₀)
  have hR : 0 < R := sqrt_pos.mpr (div_pos hGM ha₀)
  have hr : 0 < r := by unfold r rzgDSTAsym; positivity
  have hbal : √(GM * a₀) / r = (c ^ 2 / L_U ^ 2) * r := by
    have hsq : r ^ 2 = √(GM * a₀) / (c ^ 2 / L_U ^ 2) := by
      unfold r rzgDSTAsym
      rw [div_pow, sq_sqrt (sqrt_nonneg _), div_pow]
    have hcL : c ^ 2 / L_U ^ 2 ≠ 0 := by positivity
    have h1 : √(GM * a₀) = (c ^ 2 / L_U ^ 2) * r ^ 2 := by
      rw [hsq]; field_simp [hcL]
    rw [h1]
    field_simp [hr.ne']
  have hterm : GM / (r * R) = √(GM * a₀) / r := by
    have h := gm_div_patchRadius hGM ha₀
    calc GM / (r * R) = (GM / R) / r := by ring
      _ = √(GM * a₀) / r := by rw [h]
  have hcoth : 1 < dualCoth (r / R) := dualCoth_gt_one (div_pos hr hR)
  have hpos : 0 < √(GM * a₀) / r := by positivity
  unfold netAccelDST
  change -(GM / (r * R)) * dualCoth (r / R) + c ^ 2 / L_U ^ 2 * r < 0
  rw [hterm, ← hbal]
  nlinarith

/-- Existence and uniqueness of the static zero-gravity (turnaround) radius `r_ZG^DST`,
which strictly exceeds both the closed-form asymptote `r_ZG^asym` and the baryon-only
Newtonian zero-gravity radius `r_ZG^Newt`. -/
theorem unique_zero_gravity_radius {GM a₀ c L_U : ℝ}
    (hGM : 0 < GM) (ha₀ : 0 < a₀) (hc : 0 < c) (hL : 0 < L_U) :
    ∃! r_zg : ℝ, 0 < r_zg ∧ netAccelDST GM a₀ c L_U r_zg = 0 ∧
      rzgDSTAsym GM a₀ c L_U < r_zg ∧ rzgNewt GM c L_U < r_zg := by
  set f := netAccelDST GM a₀ c L_U
  set R := √(GM / a₀)
  have hR : 0 < R := sqrt_pos.mpr (div_pos hGM ha₀)
  have hmono := netAccelDST_strictMono hGM ha₀ hc hL
  -- Left endpoint: `r₁ = rzgDSTAsym`, where `f(r₁) < 0`.
  set r₁ := rzgDSTAsym GM a₀ c L_U
  have hr₁ : 0 < r₁ := by unfold r₁ rzgDSTAsym; positivity
  have hf₁ : f r₁ < 0 := netAccelDST_neg_at_asym hGM ha₀ hc hL
  -- Right endpoint: pick `r₂ > max r₁ (max R (2 * r₁))` so `r₂ / R > 1` (hence `coth < 2`)
  -- and `(c²/L_U²) r₂ > 2 √(GM a₀) / r₂`.
  set r₂ := max (2 * r₁) (2 * R)
  have hr₂_ge1 : 2 * r₁ ≤ r₂ := le_max_left _ _
  have hr₂_geR : 2 * R ≤ r₂ := le_max_right _ _
  have hr₂ : 0 < r₂ := by linarith
  have hle12 : r₁ ≤ r₂ := by linarith
  have hcoth2_lt : dualCoth (r₂ / R) < 2 := by
    have hx1 : 1 < r₂ / R := (one_lt_div hR).mpr (by linarith)
    have hanti := dualCoth_strictAnti (show (1 : ℝ) ∈ Ioi 0 by norm_num)
      (show r₂ / R ∈ Ioi 0 from div_pos hr₂ hR) hx1
    have h1 := enhancement_at_a0_bounds.2
    unfold dualEnhancement at h1
    linarith
  have hf₂ : 0 < f r₂ := by
    have hterm : GM / (r₂ * R) = √(GM * a₀) / r₂ := by
      have h := gm_div_patchRadius hGM ha₀
      calc GM / (r₂ * R) = (GM / R) / r₂ := by ring
        _ = √(GM * a₀) / r₂ := by rw [h]
    have hsq1 : r₁ ^ 2 * (c ^ 2 / L_U ^ 2) = √(GM * a₀) := by
      unfold r₁ rzgDSTAsym
      rw [div_pow, sq_sqrt (sqrt_nonneg _), div_pow]
      have hcL : c ^ 2 / L_U ^ 2 ≠ 0 := by positivity
      field_simp [hcL]
    have hsq2 : 2 * √(GM * a₀) < r₂ ^ 2 * (c ^ 2 / L_U ^ 2) := by
      have hlt : 2 * r₁ ^ 2 < r₂ ^ 2 := by nlinarith
      have hcL : 0 < c ^ 2 / L_U ^ 2 := by positivity
      have := mul_lt_mul_of_pos_right hlt hcL
      linarith
    have hdiv2 : 2 * (√(GM * a₀) / r₂) < (c ^ 2 / L_U ^ 2) * r₂ := by
      rw [← mul_div_assoc]
      exact (div_lt_iff₀ hr₂).mpr (by linarith)
    unfold f netAccelDST
    change 0 < -(GM / (r₂ * R)) * dualCoth (r₂ / R) + c ^ 2 / L_U ^ 2 * r₂
    rw [hterm]
    have hpos : 0 < √(GM * a₀) / r₂ := by positivity
    nlinarith
  -- Continuity of `f` on `[r₁, r₂]`
  have hcont : ContinuousOn f (Icc r₁ r₂) := by
    intro r hr
    have hrpos : 0 < r := lt_of_lt_of_le hr₁ hr.1
    have hsh_ne : sinh (r / R) ≠ 0 := (sinh_pos_iff.mpr (div_pos hrpos hR)).ne'
    have h1 : ContinuousAt (fun t : ℝ => -(GM / (t * R))) r := by
      have hden : r * R ≠ 0 := (mul_pos hrpos hR).ne'
      fun_prop (disch := assumption)
    have h2 : ContinuousAt (fun t : ℝ => dualCoth (t / R)) r := by
      unfold dualCoth
      have hdiv : ContinuousAt (fun t : ℝ => t / R) r := by fun_prop
      exact (continuous_cosh.continuousAt.comp hdiv).div
        (continuous_sinh.continuousAt.comp hdiv) hsh_ne
    have h3 : ContinuousAt (fun t : ℝ => (c ^ 2 / L_U ^ 2) * t) r := by fun_prop
    exact ((h1.mul h2).add h3).continuousWithinAt
  -- Apply Intermediate Value Theorem on `[r₁, r₂]`.
  have hmem : (0 : ℝ) ∈ Icc (f r₁) (f r₂) := ⟨hf₁.le, hf₂.le⟩
  obtain ⟨r_zg, hr_zg_mem, hfz⟩ := intermediate_value_Icc hle12 hcont hmem
  have hr_zg_pos : 0 < r_zg := lt_of_lt_of_le hr₁ hr_zg_mem.1
  have hr_gt_asym : r₁ < r_zg := by
    rcases eq_or_lt_of_le hr_zg_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  -- Also prove `r_ZG^Newt < r_zg`: at `r_N = rzgNewt`, `g_N(r_N) = (c²/L_U²) r_N`,
  -- so `f(r_N) = -g_DST(r_N) + g_N(r_N) < 0 = f(r_zg)`.
  have hr_gt_newt : rzgNewt GM c L_U < r_zg := by
    set rN := rzgNewt GM c L_U
    have hbase : 0 < GM * L_U ^ 2 / c ^ 2 := by positivity
    have hrN : 0 < rN := rpow_pos_of_pos hbase _
    have hrN_cube : rN ^ 3 = GM * L_U ^ 2 / c ^ 2 := by
      unfold rN rzgNewt
      rw [← rpow_natCast, ← rpow_mul hbase.le]
      norm_num
    have hnewt_bal : GM / rN ^ 2 = (c ^ 2 / L_U ^ 2) * rN := by
      have hc2 : c ^ 2 ≠ 0 := by positivity
      have hL2 : L_U ^ 2 ≠ 0 := by positivity
      field_simp [hrN.ne', hc2, hL2]
      have : rN ^ 3 * c ^ 2 = GM * L_U ^ 2 := by
        rw [hrN_cube]; field_simp [hc2]
      linarith
    have hgt1 : 1 < (rN / R) * dualCoth (rN / R) :=
      lt_of_le_of_lt (le_max_left 1 _) (dualEnhancement_sandwich (div_pos hrN hR)).1
    have hdst_gt : GM / rN ^ 2 < GM / (rN * R) * dualCoth (rN / R) := by
      have hrew : GM / (rN * R) * dualCoth (rN / R) =
          (GM / rN ^ 2) * ((rN / R) * dualCoth (rN / R)) := by
        field_simp [hrN.ne', hR.ne']
      rw [hrew]
      have hposN : 0 < GM / rN ^ 2 := by positivity
      nlinarith
    have hfN : f rN < 0 := by
      unfold f netAccelDST
      change -(GM / (rN * R)) * dualCoth (rN / R) + c ^ 2 / L_U ^ 2 * rN < 0
      linarith
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hfz; linarith
    · have hlt_f : f r_zg < f rN := hmono hr_zg_pos hrN hlt
      linarith
  refine ⟨r_zg, ⟨hr_zg_pos, hfz, hr_gt_asym, hr_gt_newt⟩, ?_⟩
  intro y ⟨hy_pos, hfy, _, _⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hmono hy_pos hr_zg_pos hlt; linarith
  · have := hmono hr_zg_pos hy_pos hgt; linarith

/-- Exact mass-scaling powers: `r_ZG^asym ∝ M^(1/4)` vs `r_ZG^Newt ∝ M^(1/3)`. -/
theorem zero_gravity_mass_scaling {GM a₀ c L_U k : ℝ}
    (hGM : 0 < GM) (ha₀ : 0 < a₀) (hc : 0 < c) (hL : 0 < L_U) (hk : 0 < k) :
    (rzgDSTAsym (k * GM) a₀ c L_U / rzgDSTAsym GM a₀ c L_U) ^ 4 = k ∧
    (rzgNewt (k * GM) c L_U / rzgNewt GM c L_U) ^ 3 = k := by
  constructor
  · unfold rzgDSTAsym
    have hcL : c / L_U ≠ 0 := (div_pos hc hL).ne'
    have hden : √(√(GM * a₀)) ≠ 0 := (sqrt_pos.mpr (sqrt_pos.mpr (mul_pos hGM ha₀))).ne'
    rw [div_div_div_cancel_right₀ hcL, div_pow]
    have hpow4 : ∀ u : ℝ, 0 ≤ u → √(√u) ^ 4 = u := fun u hu => by
      calc √(√u) ^ 4 = (√(√u) ^ 2) ^ 2 := by ring
        _ = (√u) ^ 2 := by rw [sq_sqrt (sqrt_nonneg u)]
        _ = u := sq_sqrt hu
    rw [hpow4 (k * GM * a₀) (by positivity), hpow4 (GM * a₀) (by positivity)]
    field_simp [hGM.ne', ha₀.ne']
  · unfold rzgNewt
    have hb1 : 0 < k * GM * L_U ^ 2 / c ^ 2 := by positivity
    have hb2 : 0 < GM * L_U ^ 2 / c ^ 2 := by positivity
    have hcube : ∀ u : ℝ, 0 < u → (u ^ ((1 : ℝ) / 3)) ^ 3 = u := fun u hu => by
      rw [← rpow_natCast, ← rpow_mul hu.le]
      norm_num
    rw [div_pow, hcube _ hb1, hcube _ hb2]
    field_simp [hGM.ne', hL.ne', hc.ne']

/-! ============================================================================
### Section 6–7: Physical Origins, Rejected Mechanisms, and Static Redshift
============================================================================ -/

/-- Mechanism A (Compact `S³` Gauss-law neutralization): net radial acceleration
`(4πG/3)(ρ_eff - ρ_loc) r` vanishes at mean density, is strictly repulsive inside
underdense cosmic voids (`ρ_loc < ρ_eff`), and is strictly attractive in overdense
regions (`ρ_loc > ρ_eff`). -/
theorem s3_gauss_neutralization_sign {G ρ_eff ρ_loc r : ℝ} (hG : 0 < G) (hr : 0 < r) :
    let a := (4 * π * G / 3) * (ρ_eff - ρ_loc) * r
    (ρ_loc = ρ_eff → a = 0) ∧
    (ρ_loc < ρ_eff → 0 < a) ∧
    (ρ_eff < ρ_loc → a < 0) := by
  intro a
  have hpref : 0 < (4 * π * G / 3) * r := by positivity
  refine ⟨fun h => by subst h; simp [a], fun h => ?_, fun h => ?_⟩
  · have : 0 < ρ_eff - ρ_loc := sub_pos.mpr h
    dsimp only [a]; nlinarith
  · have : ρ_eff - ρ_loc < 0 := sub_neg.mpr h
    dsimp only [a]; nlinarith

/-- Mechanism B (Multiplicative cosine modulation `g_cos(r) = g_DST(r) cos(r/L)`):
the first zero-crossing sits at `r = (π/2) L` independently of the central mass `GM`,
and `g_cos(r) < 0` throughout `((π/2) L, π L)`. -/
theorem multiplicative_cos_mass_independent {GM a₀ L : ℝ}
    (hGM : 0 < GM) (ha₀ : 0 < a₀) (hL : 0 < L) :
    let R := √(GM / a₀)
    let g_cos := fun r => (GM / (r * R)) * dualCoth (r / R) * cos (r / L)
    g_cos (π / 2 * L) = 0 ∧
    ∀ r : ℝ, π / 2 * L < r → r < π * L → g_cos r < 0 := by
  intro R g_cos
  have hR : 0 < R := sqrt_pos.mpr (div_pos hGM ha₀)
  constructor
  · dsimp only [g_cos]
    rw [mul_div_cancel_right₀ _ hL.ne', cos_pi_div_two, mul_zero]
  · intro r hlo hhi
    have hr : 0 < r := lt_trans (by positivity) hlo
    have hcoth : 0 < dualCoth (r / R) := lt_trans zero_lt_one (dualCoth_gt_one (div_pos hr hR))
    have hcos : cos (r / L) < 0 :=
      cos_neg_of_pi_div_two_lt_of_lt ((lt_div_iff₀ hL).mpr hlo)
        (lt_trans ((div_lt_iff₀ hL).mpr hhi) (by linarith [pi_pos]))
    have hpos : 0 < (GM / (r * R)) * dualCoth (r / R) := by positivity
    dsimp only [g_cos]
    nlinarith

/-- Mechanism C (`S³` log-chart off-center geodesic radial inversion):
the radial component `-sin χ cos χ (1 - cos α)` of the equal-distance chord
pushforward is strictly inward (`< 0`) on `(0, π/2)`, vanishes at the equator
`χ = π/2`, and reverses strictly outward (`> 0`) on `(π/2, π)` for any `α ∈ (0, 2π)`. -/
theorem log_chart_radial_inversion {α : ℝ} (hα0 : 0 < α) (hα2π : α < 2 * π) :
    let v_r := fun χ => -sin χ * cos χ * (1 - cos α)
    (∀ χ, 0 < χ → χ < π / 2 → v_r χ < 0) ∧
    v_r (π / 2) = 0 ∧
    (∀ χ, π / 2 < χ → χ < π → 0 < v_r χ) := by
  intro v_r
  have h1mc : 0 < 1 - cos α := by
    have hlt : cos α < 1 := by
      have hle := cos_le_one α
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exfalso
        -- `cos α = 1` implies `∃ k : ℤ, α = 2 π k`, impossible for `α ∈ (0, 2π)`.
        have hsin0 : sin α = 0 := by
          have := sin_sq_add_cos_sq α
          rw [h] at this
          nlinarith [sq_nonneg (sin α)]
        rw [sin_eq_zero_iff] at hsin0
        obtain ⟨k, hk⟩ := hsin0
        have hk_pos : (0 : ℤ) < k := by
          have : (0 : ℝ) < k := by nlinarith [pi_pos]
          exact_mod_cast this
        have hk_lt : k < 2 := by
          have : (k : ℝ) < 2 := by nlinarith [pi_pos]
          exact_mod_cast this
        have hk1 : k = 1 := by omega
        subst hk1
        simp only [Int.cast_one, one_mul] at hk
        rw [← hk, cos_pi] at h
        linarith
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro χ h0 hπ
    have hsin : 0 < sin χ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
    have hcos : 0 < cos χ := cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩
    dsimp only [v_r]; nlinarith [mul_pos hsin hcos]
  · dsimp only [v_r]; rw [cos_pi_div_two]; ring
  · intro χ hlo hhi
    have hsin : 0 < sin χ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hhi
    have hcos : cos χ < 0 := cos_neg_of_pi_div_two_lt_of_lt hlo (by linarith [pi_pos])
    dsimp only [v_r]; nlinarith [mul_neg_of_pos_of_neg hsin hcos]

/-- Mechanism D (Rejection of `U < 0` analytic continuation):
setting `β = i βt` yields `Ω = cos(i βt) = cosh βt > 1` and release acceleration
`a^r = -Ω³ c² ∂_r Ω = -cosh³ βt sinh βt c² (dβt/dr)`, which remains strictly
attractive (`a^r < 0`) for every `βt > 0` with `dβt/dr > 0`. -/
theorem analytic_continuation_negative_U_attractive {c βt dβt : ℝ}
    (hc : c ≠ 0) (hβ : 0 < βt) (hdβ : 0 < dβt) :
    1 < cosh βt ∧
    -(cosh βt ^ 3 * c ^ 2 * (sinh βt * dβt)) < 0 := by
  have hch : 1 < cosh βt := one_lt_cosh.mpr hβ.ne'
  have hsh : 0 < sinh βt := sinh_pos_iff.mpr hβ
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hpos : 0 < cosh βt ^ 3 * c ^ 2 * (sinh βt * dβt) := by positivity
  exact ⟨hch, by linarith⟩

/-- Explicit redshift boundary (Section 7): the static clock ratio
`1 + z_static(χ) = 1 / cos χ` satisfies `z_static(χ) / χ² → 1/2` as `χ → 0`,
proving that static clock slowing alone is strictly quadratic (`O(χ²)`) rather
than the linear Hubble–Lemaître law (`z ∝ χ`). -/
theorem static_clock_redshift_quadratic :
    Tendsto (fun χ : ℝ => (1 / cos χ - 1) / χ ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (1 / 2)) := by
  have hsin_slope : Tendsto (fun t : ℝ => sin t / t) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have hd := (hasDerivAt_sin 0).tendsto_slope_zero
    rw [cos_zero] at hd
    refine hd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [slope_def_field, sin_zero, div_eq_inv_mul]
  have hhalf : Tendsto (fun χ : ℝ => χ / 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Continuous (fun χ : ℝ => χ / 2) := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with χ hχ
      have h0 : χ ≠ 0 := by simpa using hχ
      exact Set.mem_compl_singleton_iff.mpr (div_ne_zero h0 two_ne_zero)
  have hsin2 : Tendsto (fun χ : ℝ => (sin (χ / 2) / (χ / 2)) ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    simpa using (hsin_slope.comp hhalf).pow 2
  have hcos : Tendsto (fun χ : ℝ => cos χ) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    simpa [cos_zero] using (continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto
      (fun χ : ℝ => ((1 / 2 : ℝ) * (sin (χ / 2) / (χ / 2)) ^ 2) / cos χ)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds ((1 / 2 * 1) / 1)) :=
    (hsin2.const_mul (1 / 2)).div hcos one_ne_zero
  simp only [mul_one, div_one] at hlim
  refine hlim.congr' ?_
  have hopen : IsOpen {χ : ℝ | cos χ ≠ 0} := isOpen_ne.preimage continuous_cos
  have hmem : {χ : ℝ | cos χ ≠ 0} ∈ nhds (0 : ℝ) := hopen.mem_nhds (by simp [cos_zero])
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with χ hcos_ne hχ_ne
  have h0 : χ ≠ 0 := by simpa using hχ_ne
  have hcos_id : 1 - cos χ = 2 * sin (χ / 2) ^ 2 := by
    have h := cos_two_mul (χ / 2)
    have harg : 2 * (χ / 2) = χ := by ring
    rw [harg] at h
    have hsc := sin_sq_add_cos_sq (χ / 2)
    linarith
  field_simp [hcos_ne, h0]
  linarith

end DoubleSpacetimeTheory
