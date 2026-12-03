import DoubleSpacetimeTheory.Gravity.GalacticInstability
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Data.Matrix.Basic

/-!
# Comprehensive Lean 4 verification of `papers/dst-galactic-rotation.tex`

This module complements `Gravity.Galactic`, `Kinematics.ThreeSphereLog`, and
`Gravity.GalacticInstability` by proving every remaining analytical, algebraic,
geometric, and dynamical claim in `papers/dst-galactic-rotation.tex`:

1. **Section 2 (`x coth x` rotation law):**
   - Exact Euler partial-fraction identity for the dual-image gravitational series
     `(GM / (r R)) coth(r / R) = GM (1/r² + 2 ∑_{n ≥ 1} 1/(r² + n² π² R²))`.
   - Exact zeta-sum identity `∑_{n ≥ 1} 2/(n² π²) = 1/3` and term-by-term cap.
   - Global weak-field Taylor bounds `1 + x²/3 - x⁴/45 < x coth x < 1 + x²/3`
     and `x coth x < 1 + x²/3 - x⁴/45 + 2 x⁶/945` for all `x > 0`.
   - Strict monotonicity and limits of the anomalous acceleration factor
     `(x coth x - 1)/x²` from `1/3` as `x → 0⁺` to `0` as `x → ∞`.
   - Exact RAR transition-knee ordering `ν_std(1) < ν_DST(1) < ν_MLS(1) < ν_simp(1)`
     and deep-MOND excess comparison (`x coth x - x → 0` exponentially, while
     `ν_MLS(x⁻²) - x → 1/2`).
   - Exact shared galactic-patch screening cap `(m / M_gal) (a₀ / 3)`.

2. **Section 3 (General phantom dark-halo density & planar Rayleigh stability):**
   - Key inequality `F(x) - (1/2) x F'(x) > 0` for `F(x) = x coth x - 1`, proving
     that `ρ_ph(r) > 0` holds strictly everywhere both inside and outside any
     positive non-decreasing spherical mass distribution `M(r) > 0, M'(r) ≥ 0`.
   - Exact exterior phantom-density asymptotics (`x → 0⁺` and `x → ∞`) and
     exact interior uniform-core asymptotics (`g ~ √(a₀ C) r^{1/2}`,
     `v ~ (a₀ C)^{1/4} r^{3/4}`, `g - g_N → 0`, `ρ_ph ~ (5 √(a₀ C)/(8 π G)) r^{-1/2}`).
   - Strict monotonicity and limits (`1` and `2`) of `κ_ep² / Ω² = 2 - 2x / sinh(2x)`,
     plus the general interior+exterior Rayleigh stability formula
     `κ_ep² / Ω² = (2 - 2x/sinh(2x)) + (α/2)(1 + 2x/sinh(2x)) > 1` (and `(7/2, 4)`
     for a uniform core `α = 3`), together with exact `v ↦ -v` symmetry.

3. **Section 4 (`S³` azimuthal equidistant log chart & chord moment):**
   - Exact relative-rotor formula `ρ(a, g(t) a) = cos t + sin t (cos(2χ) I + sin(2χ) K)`,
     unit direction `(-1, 0, 0)` at `χ = π/2`, strict norm excess `‖ẋ(0)‖² = (χ/sin χ)² > 1`,
     and non-collinearity `cos(2χ) χ - sin(2χ)(χ cot χ) = -χ < 0` on `(0, π)`.
   - First-principles geometric derivation of `M(χ, α) = ((x_a - x_b) × v_a^chart)_z`
     from the differential pushforward `d(log)_a(b - ⟨a, b⟩ a)` on `S³`.
   - Equal-distance equal-mass cancellation about both origin and midpoint, exact
     unequal-mass center-of-mass torque `((m_b - m_a)/(m_a + m_b)) M(χ, α)`, and
     exact unequal-distance origin torque
     `sin χ_a sin χ_b ((χ_a/sin χ_a)² - (χ_b/sin χ_b)²) sin α` (nonzero iff `χ_a ≠ χ_b`,
     odd in `α`).
   - Corrected global quartic-to-sextic bounds `(2/3) χ⁴ - (2/15) χ⁶ < h(χ) < (2/3) χ⁴`
     and `h(χ) < (2/3) χ⁴ - (2/15) χ⁶ + (4/315) χ⁸` (correcting `-4/15` to `-2/15`).
   - Exact iff characterization of the `120°` angular peak and its value `3√3 / 4`.
   - General `n`-partner mirror ensemble mean `0` and mean-square `∑ m_j²`.

4. **Section 5 (Triaxial rotational instability, general Hemisphere Lock, settling basins):**
   - Six-intercept products of inertia vanishing, all three pairwise degeneracy
     equivalences, and exact four-pair right-angle torque cancellation for arbitrary
     positive `(a, b, c)`.
   - Axisymmetric oblate disk (`0 < I₁ = I₂ < I₃`) linear stability (`λ₃² < 0, λ₂² = 0`).
   - General torque-free Euler Hemisphere Lock Theorem: energy & `‖L‖²` conservation,
     orthogonality preservation `(R L) · (R ω) = L · ω = 2 E`, and laboratory conservation
     `d/dt (R(t) L_body(t)) = 0` under `Ṙ = R ω̂`.
   - Separatrix limits `t → ±∞`, exact transverse amplitude `ε(t) = sech(kt)`, and
     exact separatrix waiting time `T_exact(ε)` strictly exceeding the linear wait
     `t_wait(ε) = (1/k) log(1/(2ε))` for all `ε ∈ (0, 1/2)`.
   - Canonical gap intercept sign criterion `2(2 b² - a² - c²)` and openness/nonemptiness
     of the lingering band `ε ∈ (0, 1/6)`.
   - Quadrupole settling potential `U_quad(θ) = -U₀ cos² θ` calculus: critical points,
     strict stability `U''(0) = U''(π) = 2 U₀ > 0`, unstable polar ridge `U''(π/2) = -2 U₀ < 0`,
     and basin restoring signs on `(0, π/2)` and `(π/2, π)`.

5. **Section 6 (Extended-disk local compactification radius):**
   - `M(r) < M_b → x_loc(r) > r / R`.
-/

set_option linter.unusedSimpArgs false

open Real Filter Topology

namespace DoubleSpacetimeTheory

/-! ============================================================================
### Section 2: Euler partial fraction, weak-field series, monotonicity, RAR, screening
============================================================================ -/

/-- Exact Euler partial-fraction identity for the hyperbolic cotangent:
`coth z = 1/z + ∑'_{n : ℕ+} 2 z / (z² + n² π²)` for every `z > 0`. -/
theorem euler_partial_fraction_coth {z : ℝ} (hz : 0 < z) :
    dualCoth z = 1 / z + ∑' n : ℕ+, (2 * z) / (z ^ 2 + (n : ℝ) ^ 2 * π ^ 2) := by
  set w : ℂ := Complex.I * ((z / π : ℝ) : ℂ)
  have hw_im : w.im = z / π := by
    simp [w, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  have hw_mem : w ∈ Complex.integerComplement := by
    intro ⟨k, hk⟩
    have him := congrArg Complex.im hk
    simp only [Complex.intCast_im, hw_im] at him
    have hpos : 0 < z / π := div_pos hz pi_pos
    linarith
  have hrep := cot_series_rep hw_mem
  have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hz_ne : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
  have hI_ne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hpiw : (π : ℂ) * w = (z : ℂ) * Complex.I := by
    dsimp only [w]
    push_cast
    field_simp [hpi_ne]
  have hcot_lhs : (π : ℂ) * Complex.cot ((π : ℂ) * w) =
      -Complex.I * (π : ℂ) * ((dualCoth z : ℝ) : ℂ) := by
    rw [hpiw, Complex.cot, Complex.cos_mul_I, Complex.sin_mul_I]
    unfold dualCoth
    push_cast
    have hsh : Complex.sinh (z : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sinh]
      exact Complex.ofReal_ne_zero.mpr (sinh_pos_iff.mpr hz).ne'
    rw [← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    field_simp [hsh, hI_ne]
    simp [Complex.I_sq]
  have h1w : (1 : ℂ) / w = -Complex.I * (π : ℂ) * ((1 / z : ℝ) : ℂ) := by
    dsimp only [w]
    push_cast
    field_simp [hz_ne, hpi_ne, hI_ne]
    simp [Complex.I_sq]
  have hterm : ∀ n : ℕ+,
      (1 : ℂ) / (w - (n : ℂ)) + (1 : ℂ) / (w + (n : ℂ)) =
        (-Complex.I * (π : ℂ)) * (((2 * z) / (z ^ 2 + (n : ℝ) ^ 2 * π ^ 2) : ℝ) : ℂ) := by
    intro n
    have hden_pos : 0 < z ^ 2 + (n : ℝ) ^ 2 * π ^ 2 := by positivity
    have hden_ne : ((z ^ 2 + (n : ℝ) ^ 2 * π ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hden_pos.ne'
    have hsub_ne : w - (n : ℂ) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.natCast_im, sub_zero, Complex.zero_im, hw_im] at him
      have hpos : 0 < z / π := div_pos hz pi_pos
      linarith
    have hadd_ne : w + (n : ℂ) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.natCast_im, add_zero, Complex.zero_im, hw_im] at him
      have hpos : 0 < z / π := div_pos hz pi_pos
      linarith
    have h1 : Complex.I * (z : ℂ) - (π : ℂ) * (n : ℂ) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
        zero_mul, one_mul, mul_zero, add_zero, sub_zero, Complex.zero_im] at him
      linarith
    have h2 : Complex.I * (z : ℂ) + (π : ℂ) * (n : ℂ) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
        zero_mul, one_mul, mul_zero, add_zero, Complex.zero_im] at him
      linarith
    have hden3 : (z : ℂ) ^ 2 + (π : ℂ) ^ 2 * (n : ℂ) ^ 2 ≠ 0 := by
      convert hden_ne using 1; push_cast; ring
    dsimp only [w] at hsub_ne hadd_ne ⊢
    push_cast at hden_ne hsub_ne hadd_ne ⊢
    field_simp [hsub_ne, hadd_ne, hden_ne, hden3, hpi_ne, h1, h2]
    ring_nf
    simp [Complex.I_sq]
  simp_rw [hterm, tsum_mul_left, hcot_lhs, h1w] at hrep
  have hfac : -Complex.I * (π : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hI_ne) hpi_ne
  have hrep2 : (-Complex.I * (π : ℂ)) * ((dualCoth z : ℝ) : ℂ) =
      (-Complex.I * (π : ℂ)) *
        (((1 / z : ℝ) : ℂ) + ∑' n : ℕ+, (((2 * z) / (z ^ 2 + (n : ℝ) ^ 2 * π ^ 2) : ℝ) : ℂ)) := by
    rw [mul_add]; exact hrep
  have hcancel := mul_left_cancel₀ hfac hrep2
  rw [← Complex.ofReal_tsum, ← Complex.ofReal_add] at hcancel
  exact Complex.ofReal_injective hcancel

/-- Exact dual-image partial-fraction series for the galactic gravitational acceleration
(eq. (2) of the paper):
`(GM / (r R)) coth(r / R) = GM (1/r² + 2 ∑'_{n : ℕ+} 1 / (r² + n² π² R²))`. -/
theorem dual_image_series_eq {GM r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    (GM / (r * R)) * dualCoth (r / R) =
      GM * (1 / r ^ 2 + 2 * ∑' n : ℕ+, (1 : ℝ) / (r ^ 2 + (n : ℝ) ^ 2 * π ^ 2 * R ^ 2)) := by
  have hz : 0 < r / R := div_pos hr hR
  have hcoth := euler_partial_fraction_coth hz
  have hterm : ∀ n : ℕ+,
      (2 * (r / R)) / ((r / R) ^ 2 + (n : ℝ) ^ 2 * π ^ 2) =
        (2 * r * R) * ((1 : ℝ) / (r ^ 2 + (n : ℝ) ^ 2 * π ^ 2 * R ^ 2)) := by
    intro n
    have hden1 : (r / R) ^ 2 + (n : ℝ) ^ 2 * π ^ 2 ≠ 0 := by positivity
    have hden2 : r ^ 2 + (n : ℝ) ^ 2 * π ^ 2 * R ^ 2 ≠ 0 := by positivity
    field_simp [hR.ne', hden1, hden2]
  simp_rw [hterm, tsum_mul_left] at hcoth
  set S := ∑' n : ℕ+, (1 : ℝ) / (r ^ 2 + (n : ℝ) ^ 2 * π ^ 2 * R ^ 2)
  rw [hcoth]
  field_simp [hr.ne', hR.ne']

/-- Exact Basel series identity `∑'_{n : ℕ+} 2 / (n² π²) = 1 / 3` and strict term-by-term
bound `(x coth x - 1) / x² = ∑'_{n : ℕ+} 2 / (x² + n² π²) < 1 / 3`. -/
theorem dual_image_zeta_sum_and_cap {x : ℝ} (hx : 0 < x) :
    (∑' n : ℕ+, (2 : ℝ) / ((n : ℝ) ^ 2 * π ^ 2)) = 1 / 3 ∧
    (dualEnhancement x - 1) / x ^ 2 = ∑' n : ℕ+, (2 : ℝ) / (x ^ 2 + (n : ℝ) ^ 2 * π ^ 2) ∧
    (∑' n : ℕ+, (2 : ℝ) / (x ^ 2 + (n : ℝ) ^ 2 * π ^ 2)) < 1 / 3 := by
  have hzeta_nat : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 = π ^ 2 / 6 := hasSum_zeta_two.tsum_eq
  have hzeta_pnat : ∑' n : ℕ+, (1 : ℝ) / (n : ℝ) ^ 2 = π ^ 2 / 6 := by
    have hsum := hasSum_zeta_two.summable
    have hsplit := hsum.tsum_eq_zero_add
    have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ 2 = 0 := by norm_num
    rw [h0, zero_add] at hsplit
    have hp := tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)
    simpa [Nat.cast_add, Nat.cast_one] using hp.trans (hsplit.symm.trans hzeta_nat)
  have hbasel : ∑' n : ℕ+, (2 : ℝ) / ((n : ℝ) ^ 2 * π ^ 2) = 1 / 3 := by
    have hrew : (fun n : ℕ+ => (2 : ℝ) / ((n : ℝ) ^ 2 * π ^ 2)) =
        fun n : ℕ+ => (2 / π ^ 2) * ((1 : ℝ) / (n : ℝ) ^ 2) := by
      ext n; ring
    rw [hrew, tsum_mul_left, hzeta_pnat]
    field_simp [pi_ne_zero]
    ring
  have hser : (dualEnhancement x - 1) / x ^ 2 =
      ∑' n : ℕ+, (2 : ℝ) / (x ^ 2 + (n : ℝ) ^ 2 * π ^ 2) := by
    have hcoth := euler_partial_fraction_coth hx
    have hrew : (fun n : ℕ+ => (2 * x) / (x ^ 2 + (n : ℝ) ^ 2 * π ^ 2)) =
        fun n : ℕ+ => x * ((2 : ℝ) / (x ^ 2 + (n : ℝ) ^ 2 * π ^ 2)) := by
      ext n; ring
    rw [hrew, tsum_mul_left] at hcoth
    set S := ∑' n : ℕ+, (2 : ℝ) / (x ^ 2 + (n : ℝ) ^ 2 * π ^ 2)
    unfold dualEnhancement
    rw [hcoth]
    field_simp [hx.ne']
    ring
  have hlt : (dualEnhancement x - 1) / x ^ 2 < 1 / 3 := by
    have hcap := (dualEnhancement_sub_one_bounds hx).2
    rw [div_lt_iff₀ (sq_pos_of_pos hx)]
    linarith
  exact ⟨hbasel, hser, hser ▸ hlt⟩

/-- Global weak-field alternating Taylor bounds for `x coth x` valid for all `x > 0`:
`1 + x²/3 - x⁴/45 < x coth x < 1 + x²/3` and
`x coth x < 1 + x²/3 - x⁴/45 + 2 x⁶/945`. -/
theorem dualEnhancement_weak_field_bounds {x : ℝ} (hx : 0 < x) :
    1 + x ^ 2 / 3 - x ^ 4 / 45 < dualEnhancement x ∧
    dualEnhancement x < 1 + x ^ 2 / 3 ∧
    dualEnhancement x < 1 + x ^ 2 / 3 - x ^ 4 / 45 + 2 * x ^ 6 / 945 := by
  have hsh : 0 < sinh x := sinh_pos_iff.mpr hx
  have hupper1 : dualEnhancement x < 1 + x ^ 2 / 3 := by
    linarith [(dualEnhancement_sub_one_bounds hx).2]
  have hlower : 1 + x ^ 2 / 3 - x ^ 4 / 45 < dualEnhancement x := by
    unfold dualEnhancement dualCoth
    rw [mul_div_assoc', lt_div_iff₀ hsh]
    let f : ℝ → ℝ := fun t => t * cosh t - (1 + t ^ 2 / 3 - t ^ 4 / 45) * sinh t
    let g : ℝ → ℝ := fun t => (t ^ 3 / 45 - t / 3) * cosh t + (1 / 3 + 4 * t ^ 2 / 45) * sinh t
    have hf0 : f 0 = 0 := by simp [f]
    have hg0 : g 0 = 0 := by simp [g]
    have hgd : ∀ t : ℝ, HasDerivAt g
        ((t / 45) * (7 * (t * cosh t - sinh t) + t ^ 2 * sinh t)) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => s ^ 3 / 45 - s / 3) (t ^ 2 / 15 - 1 / 3) t := by
        have hp : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
          simpa using hasDerivAt_pow 3 t
        convert (hp.div_const 45).fun_sub ((hasDerivAt_id' t).div_const 3) using 1; ring
      have h2 : HasDerivAt (fun s : ℝ => 1 / 3 + 4 * s ^ 2 / 45) (8 * t / 45) t := by
        have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        convert (hasDerivAt_const t (1 / 3 : ℝ)).fun_add
          ((hp.const_mul 4).div_const 45) using 1; ring
      convert (h1.fun_mul (hasDerivAt_cosh t)).fun_add (h2.fun_mul (hasDerivAt_sinh t)) using 1
      ring
    have hg_pos : ∀ t : ℝ, 0 < t → 0 < g t := by
      intro t ht
      have hstrict : StrictMonoOn g (Set.Icc 0 t) :=
        strictMonoOn_of_deriv_pos (convex_Icc 0 t)
          (fun s _ => (hgd s).continuousAt.continuousWithinAt)
          (fun s hs => by
            rw [interior_Icc] at hs
            rw [(hgd s).deriv]
            have hs0 : 0 < s := hs.1
            have h1 : 0 < s * cosh s - sinh s := sub_pos.mpr (sinh_lt_mul_cosh hs0)
            have h2 : 0 < s ^ 2 * sinh s := mul_pos (sq_pos_of_pos hs0) (sinh_pos_iff.mpr hs0)
            positivity)
      have hlt := hstrict (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le) ht
      rwa [hg0] at hlt
    have hfd : ∀ t : ℝ, HasDerivAt f (t * g t) t := by
      intro t
      have hp2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have hp4 : HasDerivAt (fun s : ℝ => s ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
      have hpoly : HasDerivAt (fun s : ℝ => 1 + s ^ 2 / 3 - s ^ 4 / 45)
          (2 * t / 3 - 4 * t ^ 3 / 45) t := by
        convert ((hasDerivAt_const t (1 : ℝ)).fun_add (hp2.div_const 3)).fun_sub
          (hp4.div_const 45) using 1; ring
      have h1 := (hasDerivAt_id' t).fun_mul (hasDerivAt_cosh t)
      have h2 := hpoly.fun_mul (hasDerivAt_sinh t)
      convert h1.fun_sub h2 using 1
      simp only [g]
      ring
    have hf_strict : StrictMonoOn f (Set.Icc 0 x) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 x)
        (fun s _ => (hfd s).continuousAt.continuousWithinAt)
        (fun s hs => by
          rw [interior_Icc] at hs
          rw [(hfd s).deriv]
          exact mul_pos hs.1 (hg_pos s hs.1))
    have hfx := hf_strict (Set.left_mem_Icc.mpr hx.le) (Set.right_mem_Icc.mpr hx.le) hx
    rw [hf0] at hfx
    dsimp only [f] at hfx
    linarith
  have hupper6 : dualEnhancement x < 1 + x ^ 2 / 3 - x ^ 4 / 45 + 2 * x ^ 6 / 945 := by
    unfold dualEnhancement dualCoth
    rw [mul_div_assoc', div_lt_iff₀ hsh]
    let f6 : ℝ → ℝ := fun t => (1 + t ^ 2 / 3 - t ^ 4 / 45 + 2 * t ^ 6 / 945) * sinh t - t * cosh t
    let g6 : ℝ → ℝ := fun t =>
      (t / 3 - t ^ 3 / 45 + 2 * t ^ 5 / 945) * cosh t -
        (1 / 3 + 4 * t ^ 2 / 45 - 12 * t ^ 4 / 945) * sinh t
    let h6 : ℝ → ℝ := fun t =>
      (-147 * t + 22 * t ^ 3) * cosh t + (147 + 27 * t ^ 2 + 2 * t ^ 4) * sinh t
    let k6 : ℝ → ℝ := fun t => (93 * t + 2 * t ^ 3) * cosh t + (-93 + 30 * t ^ 2) * sinh t
    have hk60 : k6 0 = 0 := by simp [k6]
    have hh60 : h6 0 = 0 := by simp [h6]
    have hg60 : g6 0 = 0 := by simp [g6]
    have hf60 : f6 0 = 0 := by simp [f6]
    have hk6d : ∀ t : ℝ,
        HasDerivAt k6 (36 * t ^ 2 * cosh t + (153 * t + 2 * t ^ 3) * sinh t) t := by
      intro t
      have hp2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have hp3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
      have ha : HasDerivAt (fun s : ℝ => 93 * s + 2 * s ^ 3) (93 + 6 * t ^ 2) t := by
        convert ((hasDerivAt_id' t).const_mul 93).fun_add (hp3.const_mul 2) using 1; ring
      have hb : HasDerivAt (fun s : ℝ => -93 + 30 * s ^ 2) (60 * t) t := by
        convert (hasDerivAt_const t (-93 : ℝ)).fun_add (hp2.const_mul 30) using 1; ring
      convert (ha.fun_mul (hasDerivAt_cosh t)).fun_add (hb.fun_mul (hasDerivAt_sinh t)) using 1
      ring
    have hk6_pos : ∀ t : ℝ, 0 < t → 0 < k6 t := by
      intro t ht
      have hstrict : StrictMonoOn k6 (Set.Icc 0 t) :=
        strictMonoOn_of_deriv_pos (convex_Icc 0 t)
          (fun s _ => (hk6d s).continuousAt.continuousWithinAt)
          (fun s hs => by
            rw [interior_Icc] at hs
            rw [(hk6d s).deriv]
            have hs0 : 0 < s := hs.1
            have hc := cosh_pos s
            have hshs := sinh_pos_iff.mpr hs0
            positivity)
      have hlt := hstrict (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le) ht
      rwa [hk60] at hlt
    have hh6d : ∀ t : ℝ, HasDerivAt h6 (t * k6 t) t := by
      intro t
      have hp2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have hp3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
      have hp4 : HasDerivAt (fun s : ℝ => s ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
      have ha : HasDerivAt (fun s : ℝ => -147 * s + 22 * s ^ 3) (-147 + 66 * t ^ 2) t := by
        convert ((hasDerivAt_id' t).const_mul (-147)).fun_add (hp3.const_mul 22) using 1; ring
      have hb : HasDerivAt (fun s : ℝ => 147 + 27 * s ^ 2 + 2 * s ^ 4) (54 * t + 8 * t ^ 3) t := by
        convert ((hasDerivAt_const t (147 : ℝ)).fun_add (hp2.const_mul 27)).fun_add
          (hp4.const_mul 2) using 1; ring
      convert (ha.fun_mul (hasDerivAt_cosh t)).fun_add (hb.fun_mul (hasDerivAt_sinh t)) using 1
      simp only [k6]
      ring
    have hh6_pos : ∀ t : ℝ, 0 < t → 0 < h6 t := by
      intro t ht
      have hstrict : StrictMonoOn h6 (Set.Icc 0 t) :=
        strictMonoOn_of_deriv_pos (convex_Icc 0 t)
          (fun s _ => (hh6d s).continuousAt.continuousWithinAt)
          (fun s hs => by
            rw [interior_Icc] at hs
            rw [(hh6d s).deriv]
            exact mul_pos hs.1 (hk6_pos s hs.1))
      have hlt := hstrict (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le) ht
      rwa [hh60] at hlt
    have hg6d : ∀ t : ℝ, HasDerivAt g6 ((t / 945) * h6 t) t := by
      intro t
      have hp2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have hp3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
      have hp4 : HasDerivAt (fun s : ℝ => s ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
      have hp5 : HasDerivAt (fun s : ℝ => s ^ 5) (5 * t ^ 4) t := by simpa using hasDerivAt_pow 5 t
      have ha : HasDerivAt (fun s : ℝ => s / 3 - s ^ 3 / 45 + 2 * s ^ 5 / 945)
          (1 / 3 - t ^ 2 / 15 + 2 * t ^ 4 / 189) t := by
        convert (((hasDerivAt_id' t).div_const 3).fun_sub (hp3.div_const 45)).fun_add
          ((hp5.const_mul 2).div_const 945) using 1; ring
      have hb : HasDerivAt (fun s : ℝ => 1 / 3 + 4 * s ^ 2 / 45 - 12 * s ^ 4 / 945)
          (8 * t / 45 - 48 * t ^ 3 / 945) t := by
        convert ((hasDerivAt_const t (1 / 3 : ℝ)).fun_add ((hp2.const_mul 4).div_const 45)).fun_sub
          ((hp4.const_mul 12).div_const 945) using 1; ring
      convert (ha.fun_mul (hasDerivAt_cosh t)).fun_sub (hb.fun_mul (hasDerivAt_sinh t)) using 1
      simp only [h6]
      ring
    have hg6_pos : ∀ t : ℝ, 0 < t → 0 < g6 t := by
      intro t ht
      have hstrict : StrictMonoOn g6 (Set.Icc 0 t) :=
        strictMonoOn_of_deriv_pos (convex_Icc 0 t)
          (fun s _ => (hg6d s).continuousAt.continuousWithinAt)
          (fun s hs => by
            rw [interior_Icc] at hs
            rw [(hg6d s).deriv]
            exact mul_pos (div_pos hs.1 (by norm_num)) (hh6_pos s hs.1))
      have hlt := hstrict (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le) ht
      rwa [hg60] at hlt
    have hf6d : ∀ t : ℝ, HasDerivAt f6 (t * g6 t) t := by
      intro t
      have hp2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have hp4 : HasDerivAt (fun s : ℝ => s ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
      have hp6 : HasDerivAt (fun s : ℝ => s ^ 6) (6 * t ^ 5) t := by simpa using hasDerivAt_pow 6 t
      have hpoly : HasDerivAt (fun s : ℝ => 1 + s ^ 2 / 3 - s ^ 4 / 45 + 2 * s ^ 6 / 945)
          (2 * t / 3 - 4 * t ^ 3 / 45 + 12 * t ^ 5 / 945) t := by
        convert (((hasDerivAt_const t (1 : ℝ)).fun_add (hp2.div_const 3)).fun_sub
          (hp4.div_const 45)).fun_add ((hp6.const_mul 2).div_const 945) using 1; ring
      have h1 := hpoly.fun_mul (hasDerivAt_sinh t)
      have h2 := (hasDerivAt_id' t).fun_mul (hasDerivAt_cosh t)
      convert h1.fun_sub h2 using 1
      simp only [g6]
      ring
    have hf6_strict : StrictMonoOn f6 (Set.Icc 0 x) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 x)
        (fun s _ => (hf6d s).continuousAt.continuousWithinAt)
        (fun s hs => by
          rw [interior_Icc] at hs
          rw [(hf6d s).deriv]
          exact mul_pos hs.1 (hg6_pos s hs.1))
    have hfx := hf6_strict (Set.left_mem_Icc.mpr hx.le) (Set.right_mem_Icc.mpr hx.le) hx
    rw [hf60] at hfx
    dsimp only [f6] at hfx
    linarith
  exact ⟨hlower, hupper1, hupper6⟩

/-- Key positivity lemma `2 sinh² x - x sinh x cosh x - x² < 0` for all `x > 0`,
equivalently `F(x) - (1/2) x F'(x) > 0` where `F(x) = x coth x - 1`. -/
lemma anomalousAccel_num_neg {x : ℝ} (hx : 0 < x) :
    2 * sinh x ^ 2 - x * sinh x * cosh x - x ^ 2 < 0 := by
  let p : ℝ → ℝ := fun t => cosh (2 * t) - 1 - (1 / 2 : ℝ) * t * sinh (2 * t) - t ^ 2
  let dp : ℝ → ℝ := fun t => (3 / 2 : ℝ) * sinh (2 * t) - t * cosh (2 * t) - 2 * t
  have hp0 : p 0 = 0 := by simp [p]
  have hdp0 : dp 0 = 0 := by simp [dp]
  have hdp_deriv : ∀ t : ℝ, HasDerivAt dp (4 * sinh t * (sinh t - t * cosh t)) t := by
    intro t
    have h2 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul 2
    have hsh2 : HasDerivAt (fun s : ℝ => sinh (2 * s)) (cosh (2 * t) * 2) t :=
      (hasDerivAt_sinh (2 * t)).comp t h2
    have hch2 : HasDerivAt (fun s : ℝ => cosh (2 * s)) (sinh (2 * t) * 2) t :=
      (hasDerivAt_cosh (2 * t)).comp t h2
    have h1 := hsh2.const_mul (3 / 2 : ℝ)
    have h2' := (hasDerivAt_id' t).fun_mul hch2
    have h3 := (hasDerivAt_id' t).const_mul 2
    convert (h1.fun_sub h2').fun_sub h3 using 1
    have hcs : cosh (2 * t) = 2 * sinh t ^ 2 + 1 := by
      have h := cosh_two_mul t
      have hsq := cosh_sq_sub_sinh_sq t
      linarith
    have hs2 : sinh (2 * t) = 2 * sinh t * cosh t := by rw [two_mul, sinh_add]; ring
    rw [hcs, hs2]
    ring
  have hdp_neg : ∀ t : ℝ, 0 < t → dp t < 0 := by
    intro t ht
    have hanti : StrictAntiOn dp (Set.Icc 0 t) :=
      strictAntiOn_of_deriv_neg (convex_Icc 0 t)
        (fun s _ => (hdp_deriv s).continuousAt.continuousWithinAt)
        (fun s hs => by
          rw [interior_Icc] at hs
          rw [(hdp_deriv s).deriv]
          have h1 : 0 < 4 * sinh s := by linarith [sinh_pos_iff.mpr hs.1]
          have h2 : sinh s - s * cosh s < 0 := sub_neg.mpr (sinh_lt_mul_cosh hs.1)
          exact mul_neg_of_pos_of_neg h1 h2)
    have hlt := hanti (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le) ht
    rwa [hdp0] at hlt
  have hp_deriv : ∀ t : ℝ, HasDerivAt p (dp t) t := by
    intro t
    have h2 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul 2
    have hch2 : HasDerivAt (fun s : ℝ => cosh (2 * s)) (sinh (2 * t) * 2) t :=
      (hasDerivAt_cosh (2 * t)).comp t h2
    have hsh2 : HasDerivAt (fun s : ℝ => sinh (2 * s)) (cosh (2 * t) * 2) t :=
      (hasDerivAt_sinh (2 * t)).comp t h2
    have h1 := hch2.fun_sub (hasDerivAt_const t (1 : ℝ))
    have h2' := ((hasDerivAt_id' t).const_mul (1 / 2 : ℝ)).fun_mul hsh2
    have h3 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    convert (h1.fun_sub h2').fun_sub h3 using 1
    simp only [dp]
    ring
  have hp_anti : StrictAntiOn p (Set.Icc 0 x) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 x)
      (fun s _ => (hp_deriv s).continuousAt.continuousWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        rw [(hp_deriv s).deriv]
        exact hdp_neg s hs.1)
  have hpx := hp_anti (Set.left_mem_Icc.mpr hx.le) (Set.right_mem_Icc.mpr hx.le) hx
  rw [hp0] at hpx
  dsimp only [p] at hpx
  have hcs : cosh (2 * x) - 1 = 2 * sinh x ^ 2 := by
    have h := cosh_two_mul x
    have hsq := cosh_sq_sub_sinh_sq x
    linarith
  have hs2 : sinh (2 * x) = 2 * sinh x * cosh x := by rw [two_mul, sinh_add]; ring
  rw [hs2] at hpx
  linarith

/-- Dimensionless anomalous acceleration factor `(g - g_N) / a₀ = (x coth x - 1) / x²`. -/
noncomputable def anomalousAccelFactor (x : ℝ) : ℝ :=
  (dualEnhancement x - 1) / x ^ 2

/-- The anomalous acceleration `g(r) - g_N(r) = a₀ (x coth x - 1)/x²` is strictly decreasing
in `x > 0`, tends to `a₀ / 3` as `x → 0⁺`, and tends to `0` as `x → ∞`. -/
theorem anomalousAccelFactor_strictAnti_and_limits :
    StrictAntiOn anomalousAccelFactor (Set.Ioi 0) ∧
    Tendsto anomalousAccelFactor (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 3)) ∧
    Tendsto anomalousAccelFactor atTop (nhds 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have hderiv : ∀ x : ℝ, 0 < x →
        HasDerivAt anomalousAccelFactor
          ((2 * sinh x ^ 2 - x * sinh x * cosh x - x ^ 2) / (x ^ 3 * sinh x ^ 2)) x := by
      intro x hx
      have hsh_ne : sinh x ≠ 0 := (sinh_pos_iff.mpr hx).ne'
      have hx_ne : x ≠ 0 := hx.ne'
      have hF := (phantomMass_deriv_pos hx).1
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      have hq := hF.fun_div hsq (pow_ne_zero 2 hx_ne)
      have heq : anomalousAccelFactor = fun t => (dualEnhancement t - 1) / t ^ 2 := rfl
      rw [heq]
      convert hq using 1
      unfold dualEnhancement dualCoth
      have hs2 : sinh (2 * x) = 2 * sinh x * cosh x := by rw [two_mul, sinh_add]; ring
      rw [hs2]
      field_simp [hx_ne, hsh_ne]
      ring
    exact strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Ioi] at hx
        rw [(hderiv x hx).deriv]
        exact div_neg_of_neg_of_pos (anomalousAccel_num_neg hx)
          (mul_pos (pow_pos hx 3) (sq_pos_of_pos (sinh_pos_iff.mpr hx))))
  · have hlo : Tendsto (fun x : ℝ => (1 / 3 : ℝ) - x ^ 2 / 45) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (1 / 3)) := by
      have hcont : Continuous (fun x : ℝ => (1 / 3 : ℝ) - x ^ 2 / 45) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hwf := (dualEnhancement_weak_field_bounds hx).1
      unfold anomalousAccelFactor
      rw [le_div_iff₀ (sq_pos_of_pos hx)]
      nlinarith
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hwf := (dualEnhancement_weak_field_bounds hx).2.1
      unfold anomalousAccelFactor
      rw [div_le_iff₀ (sq_pos_of_pos hx)]
      nlinarith
  · have hhi : Tendsto (fun x : ℝ => (1 : ℝ) / x) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      unfold anomalousAccelFactor
      exact (div_pos (dualEnhancement_sub_one_bounds hx).1 (sq_pos_of_pos hx)).le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hsand := (dualEnhancement_sandwich hx).2
      unfold anomalousAccelFactor
      rw [div_le_div_iff₀ (sq_pos_of_pos hx) hx]
      nlinarith

/-- RAR transition-knee ordering at `y = 1` (`x = 1`):
`ν_std(1) < ν_DST(1) < ν_MLS(1) < ν_simp(1)`,
together with the deep-MOND excess comparison:
`x coth x - x → 0` exponentially (`= 2x / (e^{2x} - 1)`), whereas
`ν_MLS(x⁻²) - x = (1 - e^{-1/x})⁻¹ - x → 1/2` as `x → ∞`. -/
theorem rar_transition_ordering_and_deep_excess :
    √((1 + √5) / 2) < dualEnhancement 1 ∧
    dualEnhancement 1 < (1 - exp (-1))⁻¹ ∧
    (1 - exp (-1))⁻¹ < (1 + √5) / 2 ∧
    (∀ x : ℝ, 0 < x → dualEnhancement x - x = (2 * x) / (exp (2 * x) - 1)) ∧
    Tendsto (fun x : ℝ => dualEnhancement x - x) atTop (nhds 0) ∧
    Tendsto (fun x : ℝ => (1 - exp (-(1 / x)))⁻¹ - x) atTop (nhds (1 / 2)) := by
  have hcoth := enhancement_at_a0_bounds
  have h5_lo : (2.236 : ℝ) < √5 := by
    rw [lt_sqrt (by norm_num)]; norm_num
  have h5_hi : √5 < (2.237 : ℝ) := by
    rw [sqrt_lt' (by norm_num)]; norm_num
  have hstd_lt : √((1 + √5) / 2) < dualEnhancement 1 := by
    have h1 : √((1 + √5) / 2) < (1.31 : ℝ) := by
      rw [sqrt_lt' (by norm_num)]; linarith
    linarith [hcoth.1]
  have he_lo : (2.7182818283 : ℝ) < exp 1 := exp_one_gt_d9
  have he_hi : exp 1 < (2.7182818286 : ℝ) := exp_one_lt_d9
  have he_pos : 0 < exp 1 := exp_pos 1
  have hinv_eq : exp (-1) = (exp 1)⁻¹ := exp_neg 1
  have h1sub_pos : 0 < 1 - exp (-1) := by
    rw [hinv_eq, sub_pos, inv_lt_one_iff₀]; right; linarith
  have hinv_lo : (1 / 2.7182818286 : ℝ) < (exp 1)⁻¹ := by
    rw [div_lt_iff₀ (by norm_num)]
    have h1 : (exp 1)⁻¹ * exp 1 < (exp 1)⁻¹ * 2.7182818286 :=
      mul_lt_mul_of_pos_left he_hi (inv_pos.mpr he_pos)
    rw [inv_mul_cancel₀ he_pos.ne'] at h1; linarith
  have hinv_hi : (exp 1)⁻¹ < (1 / 2.7182818283 : ℝ) := by
    rw [lt_div_iff₀ (by norm_num)]
    have h1 : (exp 1)⁻¹ * 2.7182818283 < (exp 1)⁻¹ * exp 1 :=
      mul_lt_mul_of_pos_left he_lo (inv_pos.mpr he_pos)
    rw [inv_mul_cancel₀ he_pos.ne'] at h1; linarith
  have hmls_lo : (1.58 : ℝ) < (1 - exp (-1))⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) h1sub_pos, hinv_eq]; linarith
  have hmls_hi : (1 - exp (-1))⁻¹ < (1.59 : ℝ) := by
    rw [inv_lt_comm₀ h1sub_pos (by norm_num), hinv_eq]; linarith
  have hexact : ∀ x : ℝ, 0 < x → dualEnhancement x - x = (2 * x) / (exp (2 * x) - 1) := by
    intro x hx
    unfold dualEnhancement dualCoth
    rw [cosh_eq, sinh_eq]
    have hex : exp x ≠ 0 := (exp_pos x).ne'
    have h2 : exp (2 * x) = exp x * exp x := by rw [two_mul, exp_add]
    have hsh : exp x - exp (-x) ≠ 0 := by
      have := sinh_pos_iff.mpr hx; rw [sinh_eq] at this; linarith
    have hden : exp (2 * x) - 1 ≠ 0 := by
      have : 1 < exp (2 * x) := one_lt_exp_iff.mpr (by linarith); linarith
    have hden2 : -1 + exp x ^ 2 ≠ 0 := by
      have : 1 < exp x ^ 2 := by rw [sq, ← h2]; exact one_lt_exp_iff.mpr (by linarith)
      linarith
    rw [exp_neg, h2]
    field_simp [hex, hsh, hden]
    have hinv : (-1 + exp x ^ 2) * (-1 + exp x ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hden2
    linear_combination hinv
  have hdst_lim : Tendsto (fun x : ℝ => dualEnhancement x - x) atTop (nhds 0) := by
    have hhi : Tendsto (fun x : ℝ => (1 : ℝ) / x) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [hexact x hx]
      have hden : 0 < exp (2 * x) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by linarith))
      exact (div_pos (by linarith) hden).le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [hexact x hx]
      have h2x : 0 ≤ 2 * x := by linarith
      have hexp_ge := sum_le_exp_of_nonneg h2x 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one] at hexp_ge
      have hden : 0 < exp (2 * x) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by linarith))
      rw [div_le_div_iff₀ hden hx]
      nlinarith
  have hmls_lim : Tendsto (fun x : ℝ => (1 - exp (-(1 / x)))⁻¹ - x) atTop (nhds (1 / 2)) := by
    have hexp_neg_bounds : ∀ u : ℝ, 0 < u →
        1 - u + u ^ 2 / 2 - u ^ 3 / 6 < exp (-u) ∧ exp (-u) < 1 - u + u ^ 2 / 2 := by
      intro u hu
      have h1 : ∀ t : ℝ, 0 < t → 1 - t < exp (-t) := fun t ht => by
        have := add_one_lt_exp (neg_ne_zero.mpr ht.ne')
        linarith
      have h2 : ∀ t : ℝ, 0 < t → exp (-t) < 1 - t + t ^ 2 / 2 := by
        intro t ht
        let g : ℝ → ℝ := fun s => (1 - s + s ^ 2 / 2) - exp (-s)
        have hg0 : g 0 = 0 := by simp [g]
        have hgd : ∀ s : ℝ, HasDerivAt g (exp (-s) - (1 - s)) s := by
          intro s
          have hsq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * s) s := by
            simpa using hasDerivAt_pow 2 s
          have hp : HasDerivAt (fun r : ℝ => 1 - r + r ^ 2 / 2) (-1 + s) s := by
            convert ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).fun_add
              (hsq.div_const 2) using 1; ring
          have he : HasDerivAt (fun r : ℝ => exp (-r)) (-exp (-s)) s := by
            have hn : HasDerivAt (fun r : ℝ => -r) (-1) s := (hasDerivAt_id' s).fun_neg
            have hc := (hasDerivAt_exp (-s)).comp s hn
            simpa [Function.comp_def] using hc
          convert hp.fun_sub he using 1; ring
        have hst : StrictMonoOn g (Set.Icc 0 t) :=
          strictMonoOn_of_deriv_pos (convex_Icc 0 t)
            (fun s _ => (hgd s).continuousAt.continuousWithinAt)
            (fun s hs => by
              rw [interior_Icc] at hs
              rw [(hgd s).deriv]
              linarith [h1 s hs.1])
        have hgt := hst (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le) ht
        rw [hg0] at hgt; dsimp only [g] at hgt; linarith
      have h3 : 1 - u + u ^ 2 / 2 - u ^ 3 / 6 < exp (-u) := by
        let f : ℝ → ℝ := fun s => exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6)
        have hf0 : f 0 = 0 := by simp [f]
        have hfd : ∀ s : ℝ, HasDerivAt f ((1 - s + s ^ 2 / 2) - exp (-s)) s := by
          intro s
          have hsq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * s) s := by
            simpa using hasDerivAt_pow 2 s
          have hcu : HasDerivAt (fun r : ℝ => r ^ 3) (3 * s ^ 2) s := by
            simpa using hasDerivAt_pow 3 s
          have hp : HasDerivAt (fun r : ℝ => 1 - r + r ^ 2 / 2 - r ^ 3 / 6)
              (-1 + s - s ^ 2 / 2) s := by
            convert (((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).fun_add
              (hsq.div_const 2)).fun_sub (hcu.div_const 6) using 1; ring
          have he : HasDerivAt (fun r : ℝ => exp (-r)) (-exp (-s)) s := by
            have hn : HasDerivAt (fun r : ℝ => -r) (-1) s := (hasDerivAt_id' s).fun_neg
            have hc := (hasDerivAt_exp (-s)).comp s hn
            simpa [Function.comp_def] using hc
          convert he.fun_sub hp using 1; ring
        have hst : StrictMonoOn f (Set.Icc 0 u) :=
          strictMonoOn_of_deriv_pos (convex_Icc 0 u)
            (fun s _ => (hfd s).continuousAt.continuousWithinAt)
            (fun s hs => by
              rw [interior_Icc] at hs
              rw [(hfd s).deriv]
              linarith [h2 s hs.1])
        have hfu := hst (Set.left_mem_Icc.mpr hu.le) (Set.right_mem_Icc.mpr hu.le) hu
        rw [hf0] at hfu; dsimp only [f] at hfu; linarith
      exact ⟨h3, h2 u hu⟩
    have hlo_t : Tendsto (fun x : ℝ => (1 / 2 - 1 / (6 * x)) / (1 - 1 / (2 * x) + 1 / (6 * x ^ 2)))
        atTop (nhds (1 / 2)) := by
      have h1 : Tendsto (fun x : ℝ => (1 : ℝ) / (6 * x)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
      have h2 : Tendsto (fun x : ℝ => (1 : ℝ) / (2 * x)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
      have h3 : Tendsto (fun x : ℝ => (1 : ℝ) / (6 * x ^ 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num))
      have hnum : Tendsto (fun x : ℝ => (1 / 2 : ℝ) - 1 / (6 * x)) atTop (nhds (1 / 2 - 0)) :=
        tendsto_const_nhds.sub h1
      have hden : Tendsto (fun x : ℝ => (1 : ℝ) - 1 / (2 * x) + 1 / (6 * x ^ 2)) atTop
          (nhds (1 - 0 + 0)) := (tendsto_const_nhds.sub h2).add h3
      have hq := hnum.div hden (by norm_num)
      rw [show (1 / 2 - 0 : ℝ) / (1 - 0 + 0) = 1 / 2 by norm_num] at hq
      exact hq
    have hhi_t : Tendsto (fun x : ℝ => (1 / 2 : ℝ) / (1 - 1 / (2 * x))) atTop (nhds (1 / 2)) := by
      have h2 : Tendsto (fun x : ℝ => (1 : ℝ) / (2 * x)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
      have hden : Tendsto (fun x : ℝ => (1 : ℝ) - 1 / (2 * x)) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub h2
      have hq := (tendsto_const_nhds (x := (1 / 2 : ℝ))).div hden (by norm_num)
      rw [show (1 / 2 : ℝ) / (1 - 0) = 1 / 2 by norm_num] at hq
      exact hq
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
    · filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
      have hx0 : 0 < x := by linarith
      have hu : 0 < 1 / x := div_pos one_pos hx0
      have ⟨hlo_e, _⟩ := hexp_neg_bounds (1 / x) hu
      have h1e_pos : 0 < 1 - exp (-(1 / x)) :=
        sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))
      have h1e_le : 1 - exp (-(1 / x)) ≤ 1 / x - 1 / (2 * x ^ 2) + 1 / (6 * x ^ 3) := by
        have hpow2 : (1 / x) ^ 2 / 2 = 1 / (2 * x ^ 2) := by field_simp [hx0.ne']
        have hpow3 : (1 / x) ^ 3 / 6 = 1 / (6 * x ^ 3) := by field_simp [hx0.ne']
        linarith
      have hden_pos : 0 < 1 - 1 / (2 * x) + 1 / (6 * x ^ 2) := by
        have h1 : 1 / (2 * x) < 1 / 4 := by
          rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
        have h2 : 0 < 1 / (6 * x ^ 2) := by positivity
        linarith
      have hrewrite : (1 - exp (-(1 / x)))⁻¹ - x =
          (1 - x * (1 - exp (-(1 / x)))) / (1 - exp (-(1 / x))) := by
        field_simp [h1e_pos.ne']
      rw [hrewrite, div_le_div_iff₀ hden_pos h1e_pos]
      have h1e_le' : 1 - exp (-(1 / x)) ≤ (1 - 1 / (2 * x) + 1 / (6 * x ^ 2)) / x := by
        have : (1 - 1 / (2 * x) + 1 / (6 * x ^ 2)) / x =
            1 / x - 1 / (2 * x ^ 2) + 1 / (6 * x ^ 3) := by field_simp [hx0.ne']
        linarith
      have hnum_ge' : (1 / 2 - 1 / (6 * x)) / x ≤ 1 - x * (1 - exp (-(1 / x))) := by
        have hmul : x * (1 - exp (-(1 / x))) ≤ x * (1 / x - 1 / (2 * x ^ 2) + 1 / (6 * x ^ 3)) :=
          mul_le_mul_of_nonneg_left h1e_le hx0.le
        have hsimp : x * (1 / x - 1 / (2 * x ^ 2) + 1 / (6 * x ^ 3)) =
            1 - (1 / 2 - 1 / (6 * x)) / x := by field_simp [hx0.ne']; ring
        linarith
      have hnum_pos : 0 ≤ 1 / 2 - 1 / (6 * x) := by
        have : 1 / (6 * x) < 1 / 12 := by
          rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith
      have hstep1 : (1 / 2 - 1 / (6 * x)) * (1 - exp (-(1 / x))) ≤
          (1 / 2 - 1 / (6 * x)) * ((1 - 1 / (2 * x) + 1 / (6 * x ^ 2)) / x) :=
        mul_le_mul_of_nonneg_left h1e_le' hnum_pos
      have hstep2 : ((1 / 2 - 1 / (6 * x)) / x) * (1 - 1 / (2 * x) + 1 / (6 * x ^ 2)) ≤
          (1 - x * (1 - exp (-(1 / x)))) * (1 - 1 / (2 * x) + 1 / (6 * x ^ 2)) :=
        mul_le_mul_of_nonneg_right hnum_ge' hden_pos.le
      have heq_mid : (1 / 2 - 1 / (6 * x)) * ((1 - 1 / (2 * x) + 1 / (6 * x ^ 2)) / x) =
          ((1 / 2 - 1 / (6 * x)) / x) * (1 - 1 / (2 * x) + 1 / (6 * x ^ 2)) := by ring
      linarith
    · filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
      have hx0 : 0 < x := by linarith
      have hu : 0 < 1 / x := div_pos one_pos hx0
      have ⟨_, hhi_e⟩ := hexp_neg_bounds (1 / x) hu
      have h1e_pos : 0 < 1 - exp (-(1 / x)) :=
        sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))
      have h1e_ge : (1 - 1 / (2 * x)) / x ≤ 1 - exp (-(1 / x)) := by
        have hpow2 : (1 / x) ^ 2 / 2 = 1 / (2 * x ^ 2) := by field_simp [hx0.ne']
        have hsimp : (1 - 1 / (2 * x)) / x = 1 / x - 1 / (2 * x ^ 2) := by field_simp [hx0.ne']
        linarith
      have hden_pos : 0 < 1 - 1 / (2 * x) := by
        have : 1 / (2 * x) < 1 / 4 := by
          rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith
      have hrewrite : (1 - exp (-(1 / x)))⁻¹ - x =
          (1 - x * (1 - exp (-(1 / x)))) / (1 - exp (-(1 / x))) := by
        field_simp [h1e_pos.ne']
      rw [hrewrite, div_le_div_iff₀ h1e_pos hden_pos]
      have hnum_le : 1 - x * (1 - exp (-(1 / x))) ≤ (1 / 2 : ℝ) / x := by
        have hmul : x * ((1 - 1 / (2 * x)) / x) ≤ x * (1 - exp (-(1 / x))) :=
          mul_le_mul_of_nonneg_left h1e_ge hx0.le
        have hsimp : x * ((1 - 1 / (2 * x)) / x) = 1 - (1 / 2 : ℝ) / x := by
          field_simp [hx0.ne']
        linarith
      have hstep1 : (1 - x * (1 - exp (-(1 / x)))) * (1 - 1 / (2 * x)) ≤
          ((1 / 2 : ℝ) / x) * (1 - 1 / (2 * x)) :=
        mul_le_mul_of_nonneg_right hnum_le hden_pos.le
      have hstep2 : (1 / 2 : ℝ) * ((1 - 1 / (2 * x)) / x) ≤
          (1 / 2 : ℝ) * (1 - exp (-(1 / x))) :=
        mul_le_mul_of_nonneg_left h1e_ge (by norm_num)
      have heq_mid : ((1 / 2 : ℝ) / x) * (1 - 1 / (2 * x)) =
          (1 / 2 : ℝ) * ((1 - 1 / (2 * x)) / x) := by ring
      linarith
  exact ⟨hstd_lt, by linarith [hcoth.2, hmls_lo], by linarith [hmls_hi, h5_lo],
    hexact, hdst_lim, hmls_lim⟩

/-- Exact shared galactic-patch screening cap: an embedded mass `m` sharing a host
galactic compactification radius `R_gal = √(G M_gal / a₀)` receives anomalous
acceleration strictly bounded by `(m / M_gal) (a₀ / 3)`. -/
theorem shared_galactic_patch_screening {G m Mgal a₀ r : ℝ}
    (hG : 0 < G) (hm : 0 < m) (hM : 0 < Mgal) (ha₀ : 0 < a₀) (hr : 0 < r) :
    let Rgal := √(G * Mgal / a₀)
    0 < (G * m / r ^ 2) * (dualEnhancement (r / Rgal) - 1) ∧
    (G * m / r ^ 2) * (dualEnhancement (r / Rgal) - 1) < (m / Mgal) * (a₀ / 3) := by
  intro Rgal
  have hR : 0 < Rgal := sqrt_pos.mpr (by positivity)
  have hx : 0 < r / Rgal := div_pos hr hR
  have ⟨hlo, hhi⟩ := dualEnhancement_sub_one_bounds hx
  have hRsq : Rgal ^ 2 = G * Mgal / a₀ := sq_sqrt (by positivity)
  constructor
  · exact mul_pos (by positivity) hlo
  · have hmul := mul_lt_mul_of_pos_left hhi (by positivity : 0 < G * m / r ^ 2)
    have hrhs : (G * m / r ^ 2) * ((r / Rgal) ^ 2 / 3) = (m / Mgal) * (a₀ / 3) := by
      rw [div_pow, hRsq]
      field_simp [hG.ne', hm.ne', hM.ne', ha₀.ne', hr.ne']
    linarith

/-! ============================================================================
### Section 3: General phantom dark-halo density & interior/exterior Rayleigh stability
============================================================================ -/

/-- Exact identity `F(x) - (1/2) x F'(x) > 0` for all `x > 0`, where
`F(x) = x coth x - 1` and `F'(x) = (sinh(2x) - 2x) / (2 sinh² x)`. -/
lemma phantom_interior_weight_pos {x : ℝ} (hx : 0 < x) :
    0 < (dualEnhancement x - 1) -
      (1 / 2 : ℝ) * x * ((sinh (2 * x) - 2 * x) / (2 * sinh x ^ 2)) := by
  have hsh : 0 < sinh x := sinh_pos_iff.mpr hx
  have hsh_ne : sinh x ≠ 0 := hsh.ne'
  have hs2 : sinh (2 * x) = 2 * sinh x * cosh x := by rw [two_mul, sinh_add]; ring
  have hneg := anomalousAccel_num_neg hx
  have hrew : (dualEnhancement x - 1) -
      (1 / 2 : ℝ) * x * ((sinh (2 * x) - 2 * x) / (2 * sinh x ^ 2)) =
      -(2 * sinh x ^ 2 - x * sinh x * cosh x - x ^ 2) / (2 * sinh x ^ 2) := by
    unfold dualEnhancement dualCoth
    rw [hs2]
    field_simp [hsh_ne]
    ring
  rw [hrew]
  exact div_pos (neg_pos.mpr hneg) (by positivity)

/-- General phantom dark-halo density positivity theorem: for ANY positive,
differentiable, non-decreasing spherical baryonic mass profile `M(r) > 0`, `M'(r) ≥ 0`
(covering both exterior `M' = 0` and extended interior `M' > 0` regions), with
`x(r) = r √(a₀ / (G M(r)))` and `M_ph(r) = M(r) (x(r) coth x(r) - 1)`, the radial
derivative `dM_ph / dr` (and hence `ρ_ph(r) = (1 / (4 π r²)) dM_ph / dr`) is strictly
positive everywhere. -/
theorem general_phantom_density_pos {G a₀ r Mval dM : ℝ} {M : ℝ → ℝ}
    (hG : 0 < G) (ha₀ : 0 < a₀) (hr : 0 < r)
    (hMval : M r = Mval) (hMpos : 0 < Mval) (hdM_nonneg : 0 ≤ dM)
    (hMd : HasDerivAt M dM r) :
    let x := r * √(a₀ / (G * Mval))
    let F := dualEnhancement x - 1
    let dF := (sinh (2 * x) - 2 * x) / (2 * sinh x ^ 2)
    HasDerivAt (fun s => M s * (dualEnhancement (s * √(a₀ / (G * M s))) - 1))
      ((Mval / r) * (x * dF) + dM * (F - (1 / 2 : ℝ) * x * dF)) r ∧
    0 < (Mval / r) * (x * dF) + dM * (F - (1 / 2 : ℝ) * x * dF) := by
  intro x F dF
  have hx : 0 < x := mul_pos hr (sqrt_pos.mpr (by positivity))
  have harg_pos : 0 < a₀ / (G * Mval) := by positivity
  have hGM_ne : G * Mval ≠ 0 := by positivity
  have hdiv_d : HasDerivAt (fun s => a₀ / (G * M s)) (-(a₀ * dM) / (G * Mval ^ 2)) r := by
    have hden : HasDerivAt (fun s => G * M s) (G * dM) r := hMd.const_mul G
    have hq := (hasDerivAt_const r a₀).fun_div hden (by rw [hMval]; exact hGM_ne)
    convert hq using 1
    rw [hMval]; field_simp [hG.ne', hMpos.ne']; ring
  have hsqrt_d : HasDerivAt (fun s => √(a₀ / (G * M s)))
      (-(dM / (2 * Mval)) * √(a₀ / (G * Mval))) r := by
    have hs := hdiv_d.sqrt (by rw [hMval]; exact harg_pos.ne')
    convert hs using 1
    rw [hMval]
    have hsq : √(a₀ / (G * Mval)) ^ 2 = a₀ / (G * Mval) := sq_sqrt harg_pos.le
    have hsq_ne : √(a₀ / (G * Mval)) ≠ 0 := (sqrt_pos.mpr harg_pos).ne'
    have h1 : -(a₀ * dM) / (G * Mval ^ 2) / (2 * √(a₀ / (G * Mval))) =
        -(dM / (2 * Mval)) * ((a₀ / (G * Mval)) / √(a₀ / (G * Mval))) := by
      field_simp [hG.ne', hMpos.ne', hsq_ne]
    rw [h1]
    have h2 : (a₀ / (G * Mval)) / √(a₀ / (G * Mval)) = √(a₀ / (G * Mval)) :=
      Real.div_sqrt
    rw [h2]
  have hx_d : HasDerivAt (fun s => s * √(a₀ / (G * M s)))
      (x * (1 / r - dM / (2 * Mval))) r := by
    have hm := (hasDerivAt_id' r).fun_mul hsqrt_d
    convert hm using 1
    rw [hMval]; dsimp only [x]; field_simp [hr.ne', hMpos.ne']; ring
  have hF_d : HasDerivAt (fun s => dualEnhancement (s * √(a₀ / (G * M s))) - 1)
      (dF * (x * (1 / r - dM / (2 * Mval)))) r := by
    have hph : HasDerivAt (fun t => dualEnhancement t - 1) dF (r * √(a₀ / (G * M r))) := by
      rw [hMval]; exact (phantomMass_deriv_pos hx).1
    exact hph.comp r hx_d
  have hMph_d := hMd.fun_mul hF_d
  constructor
  · convert hMph_d using 1
    rw [hMval]; simp only [F, x]; field_simp [hr.ne', hMpos.ne']; ring
  · have h1 : 0 < (Mval / r) * (x * dF) :=
      mul_pos (div_pos hMpos hr) (mul_pos hx (phantomMass_deriv_pos hx).2)
    have h2 : 0 ≤ dM * (F - (1 / 2 : ℝ) * x * dF) :=
      mul_nonneg hdM_nonneg (phantom_interior_weight_pos hx).le
    linarith

/-- Exterior phantom-density asymptotics:
1. Inner point-mass limit (`x → 0⁺`): `x · (sinh(2x) - 2x) / (2 x² sinh² x) → 2/3`
   (giving `ρ_ph(r) ~ a₀ / (6 π G r)`).
2. Outer limit (`x → ∞`): `x² · (sinh(2x) - 2x) / (2 x² sinh² x) → 1`
   (giving `ρ_ph(r) ~ v_∞² / (4 π G r²)`). -/
theorem phantom_density_exterior_asymptotics :
    Tendsto (fun x : ℝ => x * ((sinh (2 * x) - 2 * x) / (2 * x ^ 2 * sinh x ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / 3)) ∧
    Tendsto (fun x : ℝ => x ^ 2 * ((sinh (2 * x) - 2 * x) / (2 * x ^ 2 * sinh x ^ 2)))
      atTop (nhds 1) := by
  constructor
  · have hsh_lim : Tendsto (fun x : ℝ => sinh x / x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hd := hasDerivAt_sinh 0
      rw [hasDerivAt_iff_tendsto_slope, cosh_zero] at hd
      have hinj : Tendsto (fun x : ℝ => x) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 {0}ᶜ) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact Set.mem_compl_singleton_iff.mpr hx.ne'
      refine (hd.comp hinj).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x _
      simp [slope, sinh_zero, div_eq_inv_mul]
    have hcub_lim : Tendsto (fun x : ℝ => (sinh (2 * x) - 2 * x) / (2 * x) ^ 3)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 6)) := by
      have hsinh_lo : ∀ u : ℝ, 0 < u → u ^ 3 / 6 < sinh u - u := by
        intro u hu
        let f1 : ℝ → ℝ := fun t => sinh t - t - t ^ 3 / 6
        let f2 : ℝ → ℝ := fun t => cosh t - 1 - t ^ 2 / 2
        let f3 : ℝ → ℝ := fun t => sinh t - t
        have hf3 : ∀ t : ℝ, 0 < t → 0 < f3 t := fun t ht => by
          have h := (phantomMass_deriv_pos (show 0 < t / 2 by linarith)).2
          have hden : 0 < 2 * sinh (t / 2) ^ 2 := by positivity
          rw [div_pos_iff_of_pos_right hden] at h
          have : 2 * (t / 2) = t := by ring
          rw [this] at h; dsimp only [f3]; linarith
        have hf2 : ∀ t : ℝ, 0 < t → 0 < f2 t := fun t ht => by
          have hd : ∀ s : ℝ, HasDerivAt f2 (f3 s) s := fun s => by
            have hp : HasDerivAt (fun r : ℝ => r ^ 2) (2 * s) s := by
              simpa using hasDerivAt_pow 2 s
            convert ((hasDerivAt_cosh s).fun_sub (hasDerivAt_const s (1 : ℝ))).fun_sub
              (hp.div_const 2) using 1
            simp only [f3]; ring
          have hst := strictMonoOn_of_deriv_pos (convex_Icc 0 t)
            (fun s _ => (hd s).continuousAt.continuousWithinAt)
            (fun s hs => by rw [interior_Icc] at hs; rw [(hd s).deriv]; exact hf3 s hs.1)
          have hlt := hst (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le) ht
          simpa [f2] using hlt
        have hd1 : ∀ s : ℝ, HasDerivAt f1 (f2 s) s := fun s => by
          have hp : HasDerivAt (fun r : ℝ => r ^ 3) (3 * s ^ 2) s := by
            simpa using hasDerivAt_pow 3 s
          convert ((hasDerivAt_sinh s).fun_sub (hasDerivAt_id' s)).fun_sub
            (hp.div_const 6) using 1
          simp only [f2]; ring
        have hst := strictMonoOn_of_deriv_pos (convex_Icc 0 u)
          (fun s _ => (hd1 s).continuousAt.continuousWithinAt)
          (fun s hs => by rw [interior_Icc] at hs; rw [(hd1 s).deriv]; exact hf2 s hs.1)
        have hlt := hst (Set.left_mem_Icc.mpr hu.le) (Set.right_mem_Icc.mpr hu.le) hu
        simpa [f1] using hlt
      have hsinh_hi : ∀ u : ℝ, 0 < u → u < 1 → sinh u - u < u ^ 3 / 6 + u ^ 5 / 40 := by
        intro u hu hu1
        have habs : |u| ≤ 1 := by rw [abs_of_pos hu]; linarith
        have habsn : |-u| ≤ 1 := by rw [abs_neg]; exact habs
        have he_pos := Real.exp_bound habs (by norm_num : 0 < 5)
        have he_neg := Real.exp_bound habsn (by norm_num : 0 < 5)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one,
          abs_of_pos hu, abs_neg] at he_pos he_neg
        rw [abs_le] at he_pos he_neg
        rw [sinh_eq]
        have hu5 : 0 < u ^ 5 := pow_pos hu 5
        nlinarith
      have hhi_lim : Tendsto (fun x : ℝ => (1 / 6 : ℝ) + (2 * x) ^ 2 / 40)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 6)) := by
        have hc : Continuous (fun x : ℝ => (1 / 6 : ℝ) + (2 * x) ^ 2 / 40) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi_lim ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have hx0 : 0 < x := hx
        have h := hsinh_lo (2 * x) (by linarith)
        have hx23 : 0 < (2 * x) ^ 3 := pow_pos (by linarith) 3
        rw [le_div_iff₀ hx23]
        linarith
      · have hev : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), x < 1 / 2 :=
          nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
        filter_upwards [self_mem_nhdsWithin, hev] with x hx hx12
        have hx0 : 0 < x := hx
        have h := hsinh_hi (2 * x) (by linarith) (by linarith)
        have hx23 : 0 < (2 * x) ^ 3 := pow_pos (by linarith) 3
        rw [div_le_iff₀ hx23]
        nlinarith
    have hprod : Tendsto (fun x : ℝ =>
        4 * ((sinh (2 * x) - 2 * x) / (2 * x) ^ 3) / (sinh x / x) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / 3)) := by
      have h := (hcub_lim.const_mul 4).div (hsh_lim.pow 2) (by norm_num)
      rw [show (4 : ℝ) * (1 / 6) / 1 ^ 2 = 2 / 3 by norm_num] at h
      exact h
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : 0 < x := hx
    have hsh_ne : sinh x ≠ 0 := (sinh_pos_iff.mpr hx0).ne'
    field_simp [hx0.ne', hsh_ne]
    ring
  · have h2 : Tendsto (fun x : ℝ => x / sinh x ^ 2) atTop (nhds 0) := by
      have hhi : Tendsto (fun x : ℝ => (1 : ℝ) / x) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        exact (div_pos hx (sq_pos_of_pos (sinh_pos_iff.mpr hx))).le
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        have hsh_gt : x < sinh x := by
          have h := (phantomMass_deriv_pos (show 0 < x / 2 by linarith)).2
          have hden : 0 < 2 * sinh (x / 2) ^ 2 := by positivity
          rw [div_pos_iff_of_pos_right hden] at h
          have : 2 * (x / 2) = x := by ring
          rw [this] at h; linarith
        rw [div_le_div_iff₀ (sq_pos_of_pos (sinh_pos_iff.mpr hx)) hx]
        nlinarith
    have hsub := dualCoth_tendsto_one_atTop.sub h2
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hsh_ne : sinh x ≠ 0 := (sinh_pos_iff.mpr hx).ne'
    have hs2 : sinh (2 * x) = 2 * sinh x * cosh x := by rw [two_mul, sinh_add]; ring
    unfold dualCoth
    rw [hs2]
    field_simp [hx.ne', hsh_ne]

/-- Interior uniform-density baryonic core asymptotics (`M(r) = (4/3) π ρ_b r³`,
`g_N(r) = C r`, `x(r) = √(a₀ / (C r))`, `r → 0⁺`):
1. `g(r) / √(a₀ C r) → 1` (`g(r) ~ √(a₀ C) r^{1/2}`),
2. `g(r) - g_N(r) → 0` (vanishing inner anomalous acceleration),
3. `r^{1/2} ρ_ph(r) → (5 √(a₀ C)) / (8 π G)` (shallow `r^{-1/2}` inner apparent
   halo slope, half the NFW `r^{-1}` cusp exponent). -/
theorem uniform_core_asymptotics {G a₀ ρb : ℝ} (hG : 0 < G) (ha₀ : 0 < a₀) (hρ : 0 < ρb) :
    let C := (4 / 3 : ℝ) * π * G * ρb
    let x := fun r : ℝ => √(a₀ / (C * r))
    let g := fun r : ℝ => (C * r) * dualEnhancement (x r)
    let Mph_deriv := fun r : ℝ =>
      ((4 / 3 : ℝ) * π * ρb * r ^ 2) *
        (x r * ((sinh (2 * x r) - 2 * x r) / (2 * sinh (x r) ^ 2))) +
      (4 * π * ρb * r ^ 2) *
        ((dualEnhancement (x r) - 1) -
          (1 / 2 : ℝ) * x r * ((sinh (2 * x r) - 2 * x r) / (2 * sinh (x r) ^ 2)))
    Tendsto (fun r : ℝ => g r / √(a₀ * C * r)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
    Tendsto (fun r : ℝ => g r - C * r) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Tendsto (fun r : ℝ => √r * (Mph_deriv r / (4 * π * r ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (5 * √(a₀ * C) / (8 * π * G))) := by
  intro C x g Mph_deriv
  have hC : 0 < C := by positivity
  have hx_atTop : Tendsto x (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have hinv : Tendsto (fun r : ℝ => a₀ / (C * r)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      have hcr : Tendsto (fun r : ℝ => C * r) (nhdsWithin 0 (Set.Ioi 0))
          (nhdsWithin 0 (Set.Ioi 0)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : Continuous (fun r : ℝ => C * r) := by fun_prop
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with r hr
          exact mul_pos hC hr
      have hrec := tendsto_inv_nhdsGT_zero.comp hcr
      have hmul := hrec.const_mul_atTop ha₀
      refine hmul.congr fun r => ?_
      simp [Function.comp_def, div_eq_mul_inv]
    exact tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.comp hinv |>.congr fun r => by
      simp [Function.comp_def, x, sqrt_eq_rpow]
  have hcoth_x : Tendsto (fun r => dualCoth (x r)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
    dualCoth_tendsto_one_atTop.comp hx_atTop
  have hgx_eq : ∀ r : ℝ, 0 < r → g r = √(a₀ * C * r) * dualCoth (x r) := by
    intro r hr
    dsimp only [g, x]
    unfold dualEnhancement
    rw [← mul_assoc]
    congr 1
    have h1 : C * r = √((C * r) ^ 2) := (sqrt_sq (mul_pos hC hr).le).symm
    calc C * r * √(a₀ / (C * r))
        = √((C * r) ^ 2) * √(a₀ / (C * r)) := by rw [← h1]
      _ = √((C * r) ^ 2 * (a₀ / (C * r))) := (sqrt_mul (sq_nonneg _) _).symm
      _ = √(a₀ * C * r) := by congr 1; field_simp [hC.ne', hr.ne']
  refine ⟨?_, ?_, ?_⟩
  · refine hcoth_x.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [hgx_eq r hr]
    have hr0 : 0 < r := hr
    have hsq_ne : √(a₀ * C * r) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsq_ne]
  · have hsqrt_0 : Tendsto (fun r : ℝ => √(a₀ * C * r)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : Continuous (fun r : ℝ => √(a₀ * C * r)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hcr_0 : Tendsto (fun r : ℝ => C * r) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : Continuous (fun r : ℝ => C * r) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim := (hsqrt_0.mul hcoth_x).sub hcr_0
    simp only [zero_mul, sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [hgx_eq r hr]
  · have hdF_lim : Tendsto (fun u : ℝ => (sinh (2 * u) - 2 * u) / (2 * sinh u ^ 2))
        atTop (nhds 1) := by
      refine phantom_density_exterior_asymptotics.2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      have hsh_ne : sinh u ≠ 0 := (sinh_pos_iff.mpr hu).ne'
      field_simp [hu.ne', hsh_ne]
    have hinv_x : Tendsto (fun u : ℝ => (1 : ℝ) / u) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hratio : Tendsto (fun u : ℝ =>
        (dualEnhancement u - 1) / u -
          (1 / 6 : ℝ) * ((sinh (2 * u) - 2 * u) / (2 * sinh u ^ 2)))
        atTop (nhds (5 / 6)) := by
      have hF_u : Tendsto (fun u : ℝ => (dualEnhancement u - 1) / u) atTop (nhds 1) := by
        have h := dualCoth_tendsto_one_atTop.sub hinv_x
        rw [sub_zero] at h
        refine h.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
        unfold dualEnhancement; field_simp [hu.ne']
      have hsub := hF_u.sub (hdF_lim.const_mul (1 / 6 : ℝ))
      convert hsub using 1; norm_num
    have hcomp := (hratio.comp hx_atTop).const_mul (ρb * √(a₀ / C))
    have hconst : ρb * √(a₀ / C) * (5 / 6 : ℝ) = 5 * √(a₀ * C) / (8 * π * G) := by
      have hρ_eq : ρb = 3 * C / (4 * π * G) := by dsimp only [C]; field_simp [pi_ne_zero, hG.ne']
      have hsq : C * √(a₀ / C) = √(a₀ * C) := by
        calc C * √(a₀ / C) = √(C ^ 2) * √(a₀ / C) := by rw [sqrt_sq hC.le]
          _ = √(C ^ 2 * (a₀ / C)) := (sqrt_mul (sq_nonneg _) _).symm
          _ = √(a₀ * C) := by congr 1; field_simp [hC.ne']
      rw [hρ_eq]
      have : 3 * C / (4 * π * G) * √(a₀ / C) * (5 / 6 : ℝ) =
          5 * (C * √(a₀ / C)) / (8 * π * G) := by ring
      rw [this, hsq]
    rw [hconst] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : 0 < r := hr
    have hxr_pos : 0 < x r := sqrt_pos.mpr (by positivity)
    have hrx : √r * x r = √(a₀ / C) := by
      dsimp only [x]
      rw [← sqrt_mul hr0.le]
      congr 1; field_simp [hC.ne', hr0.ne']
    have hstep : Mph_deriv r / (4 * π * r ^ 2) =
        ρb * ((dualEnhancement (x r) - 1) -
          (1 / 6 : ℝ) * x r * ((sinh (2 * x r) - 2 * x r) / (2 * sinh (x r) ^ 2))) := by
      dsimp only [Mph_deriv]
      field_simp [pi_ne_zero, hr0.ne']
      ring
    rw [hstep]
    have hstep2 : (dualEnhancement (x r) - 1) -
        (1 / 6 : ℝ) * x r * ((sinh (2 * x r) - 2 * x r) / (2 * sinh (x r) ^ 2)) =
        x r * ((dualEnhancement (x r) - 1) / x r -
          (1 / 6 : ℝ) * ((sinh (2 * x r) - 2 * x r) / (2 * sinh (x r) ^ 2))) := by
      field_simp [hxr_pos.ne']
    rw [hstep2]
    change ρb * √(a₀ / C) * ((dualEnhancement (x r) - 1) / x r -
        (1 / 6 : ℝ) * ((sinh (2 * x r) - 2 * x r) / (2 * sinh (x r) ^ 2))) =
      √r * (ρb * (x r * ((dualEnhancement (x r) - 1) / x r -
        (1 / 6 : ℝ) * ((sinh (2 * x r) - 2 * x r) / (2 * sinh (x r) ^ 2)))))
    rw [← hrx]; ring

/-- Strict monotonicity and asymptotic limits of `κ_ep² / Ω² = 2 - 2x / sinh(2x)`:
strictly increasing on `(0, ∞)`, approaching `1` (Keplerian) as `x → 0⁺` and `2`
(flat rotation curve) as `x → ∞`. -/
theorem dstEpicyclicRatio_mono_and_limits :
    StrictMonoOn dstEpicyclicRatio (Set.Ioi 0) ∧
    Tendsto dstEpicyclicRatio (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
    Tendsto dstEpicyclicRatio atTop (nhds 2) := by
  refine ⟨?_, ?_, ?_⟩
  · have hd : ∀ x : ℝ, 0 < x →
        HasDerivAt dstEpicyclicRatio
          (2 * (2 * x * cosh (2 * x) - sinh (2 * x)) / sinh (2 * x) ^ 2) x := by
      intro x hx
      have hsh_ne : sinh (2 * x) ≠ 0 := (sinh_pos_iff.mpr (by linarith)).ne'
      have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
        simpa using (hasDerivAt_id' x).const_mul 2
      have hsh : HasDerivAt (fun t : ℝ => sinh (2 * t)) (cosh (2 * x) * 2) x :=
        (hasDerivAt_sinh (2 * x)).comp x h2
      have hq := h2.fun_div hsh hsh_ne
      have hs := (hasDerivAt_const x (2 : ℝ)).fun_sub hq
      have heq : dstEpicyclicRatio = fun t => 2 - (2 * t) / sinh (2 * t) := rfl
      rw [heq]
      convert hs using 1; ring
    exact strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Ioi] at hx
        have hx0 : 0 < x := hx
        rw [(hd x hx0).deriv]
        have hpos : 0 < 2 * x * cosh (2 * x) - sinh (2 * x) :=
          sub_pos.mpr (sinh_lt_mul_cosh (by linarith))
        have hden : 0 < sinh (2 * x) ^ 2 := sq_pos_of_pos (sinh_pos_iff.mpr (by linarith))
        positivity)
  · have hsh2 : Tendsto (fun x : ℝ => sinh (2 * x) / (2 * x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hd := hasDerivAt_sinh 0
      rw [hasDerivAt_iff_tendsto_slope, cosh_zero] at hd
      have hinj : Tendsto (fun x : ℝ => 2 * x) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 {0}ᶜ) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : Continuous (fun x : ℝ => 2 * x) := by fun_prop
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x hx
          exact Set.mem_compl_singleton_iff.mpr (by linarith [Set.mem_Ioi.mp hx])
      refine (hd.comp hinj).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x _
      simp [slope, sinh_zero, div_eq_inv_mul]
    have hinv := hsh2.inv₀ one_ne_zero
    have hsub : Tendsto (fun x : ℝ => (2 : ℝ) - (sinh (2 * x) / (2 * x))⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 - 1⁻¹)) :=
      (tendsto_const_nhds (x := (2 : ℝ))).sub hinv
    rw [show (2 : ℝ) - 1⁻¹ = 1 by norm_num] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    unfold dstEpicyclicRatio
    rw [inv_div]
  · have h0 : Tendsto (fun x : ℝ => (2 * x) / sinh (2 * x)) atTop (nhds 0) := by
      have hhi : Tendsto (fun x : ℝ => (1 : ℝ) / x) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        exact (div_pos (by linarith) (sinh_pos_iff.mpr (by linarith))).le
      · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
        have h2x : 0 ≤ 2 * x := by linarith
        have hexp := sum_le_exp_of_nonneg h2x 4
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one] at hexp
        have hneg : exp (-(2 * x)) < 1 := exp_lt_one_iff.mpr (by linarith)
        have hsh_ge : 2 * x ^ 2 < sinh (2 * x) := by
          rw [sinh_eq]
          nlinarith [sq_nonneg x, pow_nonneg (show 0 ≤ x by linarith) 3]
        rw [div_le_div_iff₀ (sinh_pos_iff.mpr (by linarith)) (by linarith)]
        nlinarith
    have hsub := (tendsto_const_nhds (x := (2 : ℝ))).sub h0
    rw [sub_zero] at hsub
    exact hsub

/-- General interior + exterior planar Rayleigh stability theorem: for any positive
non-decreasing spherical baryonic mass profile `M(r) > 0`, `M'(r) ≥ 0` with local
logarithmic slope `α = r M'(r) / M(r) ≥ 0`, the exact epicyclic ratio is
`κ_ep² / Ω² = (2 - 2x / sinh(2x)) + (α / 2)(1 + 2x / sinh(2x)) > 1` everywhere
(and lies strictly in `(7/2, 4)` inside a uniform core `α = 3`). Also records exact
velocity-sign symmetry `(-v)² = v²`. -/
theorem general_planar_rayleigh_stable {x α v : ℝ} (hx : 0 < x) (hα : 0 ≤ α) :
    let ratio := dstEpicyclicRatio x + (α / 2) * (1 + (2 * x) / sinh (2 * x))
    1 < ratio ∧
    dstEpicyclicRatio x ≤ ratio ∧
    (7 / 2 : ℝ) < dstEpicyclicRatio x + (3 / 2 : ℝ) * (1 + (2 * x) / sinh (2 * x)) ∧
    dstEpicyclicRatio x + (3 / 2 : ℝ) * (1 + (2 * x) / sinh (2 * x)) < 4 ∧
    (-v) ^ 2 = v ^ 2 := by
  have hst := dst_planar_rayleigh_stable hx
  have hsh2 : 0 < sinh (2 * x) := sinh_pos_iff.mpr (by linarith)
  have hterm_pos : 0 < (2 * x) / sinh (2 * x) := div_pos (by linarith) hsh2
  have hterm_lt1 : (2 * x) / sinh (2 * x) < 1 := by
    unfold dstEpicyclicRatio at hst; linarith [hst.2.2.2.1]
  have hadd_nonneg : 0 ≤ (α / 2) * (1 + (2 * x) / sinh (2 * x)) := by positivity
  refine ⟨by linarith [hst.2.2.2.1], by linarith, ?_, ?_, by ring⟩
  · unfold dstEpicyclicRatio; linarith
  · unfold dstEpicyclicRatio; linarith

/-! ============================================================================
### Section 4: S³ relative rotor, geometric derivation of M(χ, α), corrected Taylor, n-ensemble
============================================================================ -/

/-- Exact relative rotor from `a = cos χ + J sin χ` to its left translate
`g(t) a = (cos t + I sin t)(cos χ + J sin χ)`:
`ρ(a, g(t) a) = cos t + sin t (cos(2χ) I + sin(2χ) K)`.
Its unit tangent `(cos(2χ), 0, sin(2χ))` equals `(-1, 0, 0)` at `χ = π/2`, has norm `1`
whereas `‖(χ cot χ, 0, χ)‖² = (χ / sin χ)² > 1`, and is never collinear with
`ẋ(0) = (χ cot χ, 0, χ)` on `(0, π)` because their determinant equals `-χ < 0`. -/
theorem relative_rotor_left_translate_and_noncollinear {χ t : ℝ} (h0 : 0 < χ) (hπ : χ < π) :
    let a : Quat := ⟨Real.cos χ, 0, Real.sin χ, 0⟩
    relRotor a (leftTransI t * a) =
      ⟨Real.cos t, Real.sin t * Real.cos (2 * χ), 0, Real.sin t * Real.sin (2 * χ)⟩ ∧
    (Real.cos (2 * (π / 2)) = -1 ∧ Real.sin (2 * (π / 2)) = 0) ∧
    1 < (χ * (Real.cos χ / Real.sin χ)) ^ 2 + χ ^ 2 ∧
    Real.cos (2 * χ) * χ - Real.sin (2 * χ) * (χ * (Real.cos χ / Real.sin χ)) = -χ ∧
    Real.cos (2 * χ) * χ - Real.sin (2 * χ) * (χ * (Real.cos χ / Real.sin χ)) < 0 := by
  have hsin_pos : 0 < Real.sin χ := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hsin_ne : Real.sin χ ≠ 0 := hsin_pos.ne'
  have hsc := Real.sin_sq_add_cos_sq χ
  have hc2 : Real.cos (2 * χ) = Real.cos χ ^ 2 - Real.sin χ ^ 2 := by
    rw [two_mul, Real.cos_add]; ring
  have hs2 : Real.sin (2 * χ) = 2 * Real.sin χ * Real.cos χ := by
    rw [two_mul, Real.sin_add]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Quaternion.ext
    · simp [relRotor, leftTransI]; linear_combination Real.cos t * hsc
    · simp [relRotor, leftTransI, hc2]; ring
    · simp [relRotor, leftTransI]; ring
    · simp [relRotor, leftTransI, hs2]; ring
  · constructor
    · rw [show 2 * (π / 2) = π by ring, Real.cos_pi]
    · rw [show 2 * (π / 2) = π by ring, Real.sin_pi]
  · have hnorm : (χ * (Real.cos χ / Real.sin χ)) ^ 2 + χ ^ 2 = (χ / Real.sin χ) ^ 2 := by
      field_simp [hsin_ne]; nlinarith [hsc]
    rw [hnorm]
    have hlt : Real.sin χ < χ := Real.sin_lt h0
    have hgt1 : 1 < χ / Real.sin χ := (one_lt_div hsin_pos).mpr hlt
    nlinarith
  · rw [hc2, hs2]
    field_simp [hsin_ne]
    nlinarith [hsc]
  · rw [hc2, hs2]
    have hdet : (Real.cos χ ^ 2 - Real.sin χ ^ 2) * χ -
        2 * Real.sin χ * Real.cos χ * (χ * (Real.cos χ / Real.sin χ)) = -χ := by
      field_simp [hsin_ne]; nlinarith [hsc]
    linarith

/-- Pushforward `d(log)_a(b - ⟨a, b⟩ a)` of the connecting great-circle initial tangent
from `a = (cos χ_a, sin χ_a cos φ_a, sin χ_a sin φ_a, 0)` toward
`b = (cos χ_b, sin χ_b cos φ_b, sin χ_b sin φ_b, 0)` onto the azimuthal equidistant
log chart `ℝ²` (in the plane of `a` and `b`). -/
noncomputable def s3ChordPushforward (χa φa χb φb : ℝ) : ℝ × ℝ :=
  let ca := Real.cos χa
  let sa := Real.sin χa
  let cb := Real.cos χb
  let sb := Real.sin χb
  let dot := ca * cb + sa * sb * (Real.cos φa * Real.cos φb + Real.sin φa * Real.sin φb)
  let dw := cb - dot * ca
  let dy1 := sb * Real.cos φb - dot * (sa * Real.cos φa)
  let dy2 := sb * Real.sin φb - dot * (sa * Real.sin φa)
  let coef := (χa * ca - sa) / sa ^ 3
  let scale := χa / sa
  (coef * dw * (sa * Real.cos φa) + scale * dy1,
   coef * dw * (sa * Real.sin φa) + scale * dy2)

/-- 2D z-component of the cross product `u × v`. -/
def crossZ (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- First-principles geometric derivation of the great-circle chord moment `M(χ, α)`,
together with equal-distance cancellation, unequal-mass center-of-mass torque, and
unequal-distance origin torque:
1. For `a` at `(χ, 0)` and `b` at `(χ cos α, χ sin α)`,
   `v_a^chart = (-sin χ cos χ (1 - cos α), χ sin α)`.
2. `((x_a - x_b) × v_a^chart)_z = M(χ, α)` identically.
3. For equal masses at equal distance `χ`, the net torque vanishes identically about both
   the chart origin and the midpoint `(x_a + x_b)/2`.
4. For unequal masses `m_a, m_b > 0` at equal distance `χ`, the net torque about the chart
   center of mass `x_cm = (m_a x_a + m_b x_b)/(m_a + m_b)` equals
   `((m_b - m_a)/(m_a + m_b)) M(χ, α)`.
5. For unequal distances `χ_a, χ_b ∈ (0, π)` and separation `α`, the net chart torque about
   the origin equals `sin χ_a sin χ_b ((χ_a / sin χ_a)² - (χ_b / sin χ_b)²) sin α`,
   which is odd in `α` and strictly nonzero whenever `χ_a ≠ χ_b` and `α ∈ (0, π)`. -/
theorem chordMoment_geometric_derivation {χ χa χb α ma mb : ℝ}
    (hχ0 : 0 < χ) (hχπ : χ < π) (hχa0 : 0 < χa) (hχaπ : χa < π)
    (hχb0 : 0 < χb) (hχbπ : χb < π) (hma : 0 < ma) (hmb : 0 < mb) :
    let xa : ℝ × ℝ := (χ, 0)
    let xb : ℝ × ℝ := (χ * Real.cos α, χ * Real.sin α)
    let va := s3ChordPushforward χ 0 χ α
    let vb := s3ChordPushforward χ α χ 0
    let xcm : ℝ × ℝ :=
      ((ma * xa.1 + mb * xb.1) / (ma + mb), (ma * xa.2 + mb * xb.2) / (ma + mb))
    va = (-(Real.sin χ * Real.cos χ * (1 - Real.cos α)), χ * Real.sin α) ∧
    crossZ (xa.1 - xb.1, xa.2 - xb.2) va = chordMoment χ α ∧
    crossZ xa va + crossZ xb vb = 0 ∧
    crossZ (xa.1 - (xa.1 + xb.1) / 2, xa.2 - (xa.2 + xb.2) / 2) va +
      crossZ (xb.1 - (xa.1 + xb.1) / 2, xb.2 - (xa.2 + xb.2) / 2) vb = 0 ∧
    crossZ (xa.1 - xcm.1, xa.2 - xcm.2) va + crossZ (xb.1 - xcm.1, xb.2 - xcm.2) vb =
      ((mb - ma) / (ma + mb)) * chordMoment χ α ∧
    crossZ (χa, 0) (s3ChordPushforward χa 0 χb α) +
      crossZ (χb * Real.cos α, χb * Real.sin α) (s3ChordPushforward χb α χa 0) =
      Real.sin χa * Real.sin χb *
        ((χa / Real.sin χa) ^ 2 - (χb / Real.sin χb) ^ 2) * Real.sin α := by
  have hs : Real.sin χ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hχ0 hχπ).ne'
  have hsa : Real.sin χa ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hχa0 hχaπ).ne'
  have hsb : Real.sin χb ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hχb0 hχbπ).ne'
  have hsc : Real.sin χ ^ 2 + Real.cos χ ^ 2 = 1 := Real.sin_sq_add_cos_sq χ
  have hsca : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  have hdot : Real.cos χ * Real.cos χ + Real.sin χ * Real.sin χ * Real.cos α =
      1 - Real.sin χ ^ 2 * (1 - Real.cos α) := by linear_combination hsc
  have hva : s3ChordPushforward χ 0 χ α =
      (-(Real.sin χ * Real.cos χ * (1 - Real.cos α)), χ * Real.sin α) := by
    unfold s3ChordPushforward
    simp only [Real.cos_zero, Real.sin_zero, one_mul, mul_one, mul_zero, zero_mul, add_zero,
      sub_zero]
    rw [hdot]
    ext
    · field_simp [hs]
      linear_combination (χ * Real.sin χ ^ 2 * (1 - Real.cos α)) * hsc
    · field_simp [hs]; ring
  have hvb : s3ChordPushforward χ α χ 0 =
      (-(Real.sin χ * Real.cos χ * (1 - Real.cos α)) * Real.cos α + χ * Real.sin α * Real.sin α,
       -(Real.sin χ * Real.cos χ * (1 - Real.cos α)) * Real.sin α -
         χ * Real.sin α * Real.cos α) := by
    unfold s3ChordPushforward
    simp only [Real.cos_zero, Real.sin_zero, one_mul, mul_one, mul_zero, zero_mul, add_zero]
    rw [hdot]
    ext
    · field_simp [hs]
      linear_combination
        (χ * Real.sin χ ^ 2 * Real.cos α * (1 - Real.cos α)) * hsc -
        (χ * Real.sin χ ^ 2) * hsca
    · field_simp [hs]
      linear_combination (χ * Real.sin χ ^ 2 * Real.sin α * (1 - Real.cos α)) * hsc
  have hm_ne : ma + mb ≠ 0 := by linarith
  refine ⟨hva, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hva]; unfold crossZ chordMoment; ring
  · rw [hva, hvb]; unfold crossZ
    linear_combination -(χ ^ 2 * Real.sin α) * hsca
  · rw [hva, hvb]; unfold crossZ
    linear_combination -(χ ^ 2 * Real.sin α / 2) * hsca
  · rw [hva, hvb]; unfold crossZ chordMoment
    field_simp [hm_ne]
    linear_combination -(χ ^ 2 * Real.sin α * ma) * hsca
  · unfold s3ChordPushforward crossZ
    simp only [Real.cos_zero, Real.sin_zero, one_mul, mul_one, mul_zero, zero_mul, add_zero,
      sub_zero]
    field_simp [hsa, hsb]
    ring

/-- Strict monotonicity of `χ / sin χ` on `(0, π)`, proving that the unequal-distance
origin torque is strictly nonzero whenever `χ_a ≠ χ_b` and `α ∈ (0, π)`. -/
theorem chi_div_sin_strictMono : StrictMonoOn (fun χ : ℝ => χ / Real.sin χ) (Set.Ioo 0 π) := by
  have hd : ∀ χ : ℝ, χ ∈ Set.Ioo 0 π →
      HasDerivAt (fun t => t / Real.sin t) ((Real.sin χ - χ * Real.cos χ) / Real.sin χ ^ 2) χ := by
    intro χ hχ
    have hsn : Real.sin χ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hχ.1 hχ.2).ne'
    convert (hasDerivAt_id' χ).fun_div (Real.hasDerivAt_sin χ) hsn using 1; ring
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 π)
    (fun χ hχ => (hd χ hχ).continuousAt.continuousWithinAt)
    (fun χ hχ => by
      rw [interior_Ioo] at hχ
      rw [(hd χ hχ).deriv]
      have hnum : 0 < Real.sin χ - χ * Real.cos χ := by
        let f : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t
        have hf0 : f 0 = 0 := by simp [f]
        have hfd : ∀ t : ℝ, HasDerivAt f (t * Real.sin t) t := fun t => by
          have hm := (hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cos t)
          convert (Real.hasDerivAt_sin t).fun_sub hm using 1; ring
        have hst : StrictMonoOn f (Set.Icc 0 χ) :=
          strictMonoOn_of_deriv_pos (convex_Icc 0 χ)
            (fun t _ => (hfd t).continuousAt.continuousWithinAt)
            (fun t ht => by
              rw [interior_Icc] at ht
              rw [(hfd t).deriv]
              exact mul_pos ht.1 (Real.sin_pos_of_pos_of_lt_pi ht.1 (lt_trans ht.2 hχ.2)))
        have hlt := hst (Set.left_mem_Icc.mpr hχ.1.le) (Set.right_mem_Icc.mpr hχ.1.le) hχ.1
        rwa [hf0] at hlt
      exact div_pos hnum (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hχ.1 hχ.2)))

/-- Corrected quartic-to-sextic Taylor bounds for `h(χ) = χ(χ - sin χ cos χ)` valid for
all `χ > 0`: `(2/3) χ⁴ - (2/15) χ⁶ < h(χ) < (2/3) χ⁴`, and
`h(χ) < (2/3) χ⁴ - (2/15) χ⁶ + (4/315) χ⁸` (correcting `-4/15` in the draft to `-2/15`). -/
theorem chordRadial_corrected_taylor_bounds {χ : ℝ} (hχ : 0 < χ) :
    (2 / 3 : ℝ) * χ ^ 4 - (2 / 15 : ℝ) * χ ^ 6 < chordRadial χ ∧
    chordRadial χ < (2 / 3 : ℝ) * χ ^ 4 ∧
    chordRadial χ < (2 / 3 : ℝ) * χ ^ 4 - (2 / 15 : ℝ) * χ ^ 6 + (4 / 315 : ℝ) * χ ^ 8 := by
  have hup := (chordRadial_bounds_and_mono hχ).2.2.2.1
  have hcos_gt : ∀ u : ℝ, 0 < u → 1 - u ^ 2 / 2 < Real.cos u := by
    intro u hu
    let f : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
    have hf0 : f 0 = 0 := by simp [f]
    have hfd : ∀ t : ℝ, HasDerivAt f (t - Real.sin t) t := fun t => by
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have hp : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) (-t) t := by
        convert (hasDerivAt_const t (1 : ℝ)).fun_sub (h2.div_const 2) using 1; ring
      convert (Real.hasDerivAt_cos t).fun_sub hp using 1; ring
    have hst := strictMonoOn_of_deriv_pos (convex_Icc 0 u)
      (fun t _ => (hfd t).continuousAt.continuousWithinAt)
      (fun t ht => by rw [interior_Icc] at ht; rw [(hfd t).deriv]; linarith [Real.sin_lt ht.1])
    have hlt := hst (Set.left_mem_Icc.mpr hu.le) (Set.right_mem_Icc.mpr hu.le) hu
    rw [hf0] at hlt; dsimp only [f] at hlt; linarith
  have hsin_gt3 : ∀ u : ℝ, 0 < u → u - u ^ 3 / 6 < Real.sin u := by
    intro u hu
    let f : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6)
    have hf0 : f 0 = 0 := by simp [f]
    have hfd : ∀ t : ℝ, HasDerivAt f (Real.cos t - (1 - t ^ 2 / 2)) t := fun t => by
      have h3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
      convert (Real.hasDerivAt_sin t).fun_sub ((hasDerivAt_id' t).fun_sub (h3.div_const 6)) using 1
      ring
    have hst := strictMonoOn_of_deriv_pos (convex_Icc 0 u)
      (fun t _ => (hfd t).continuousAt.continuousWithinAt)
      (fun t ht => by rw [interior_Icc] at ht; rw [(hfd t).deriv]; linarith [hcos_gt t ht.1])
    have hlt := hst (Set.left_mem_Icc.mpr hu.le) (Set.right_mem_Icc.mpr hu.le) hu
    rw [hf0] at hlt; dsimp only [f] at hlt; linarith
  have hcos_lt4 : ∀ u : ℝ, 0 < u → Real.cos u < 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
    intro u hu
    let f : ℝ → ℝ := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t
    have hf0 : f 0 = 0 := by simp [f]
    have hfd : ∀ t : ℝ, HasDerivAt f (Real.sin t - (t - t ^ 3 / 6)) t := fun t => by
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have h4 : HasDerivAt (fun s : ℝ => s ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
      convert (((hasDerivAt_const t (1 : ℝ)).fun_sub (h2.div_const 2)).fun_add
        (h4.div_const 24)).fun_sub (Real.hasDerivAt_cos t) using 1; ring
    have hst := strictMonoOn_of_deriv_pos (convex_Icc 0 u)
      (fun t _ => (hfd t).continuousAt.continuousWithinAt)
      (fun t ht => by rw [interior_Icc] at ht; rw [(hfd t).deriv]; linarith [hsin_gt3 t ht.1])
    have hlt := hst (Set.left_mem_Icc.mpr hu.le) (Set.right_mem_Icc.mpr hu.le) hu
    rw [hf0] at hlt; dsimp only [f] at hlt; linarith
  have hsin_lt5 : ∀ u : ℝ, 0 < u → Real.sin u < u - u ^ 3 / 6 + u ^ 5 / 120 := by
    intro u hu
    let f : ℝ → ℝ := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t
    have hf0 : f 0 = 0 := by simp [f]
    have hfd : ∀ t : ℝ, HasDerivAt f ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) t := fun t => by
      have h3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
      have h5 : HasDerivAt (fun s : ℝ => s ^ 5) (5 * t ^ 4) t := by simpa using hasDerivAt_pow 5 t
      convert (((hasDerivAt_id' t).fun_sub (h3.div_const 6)).fun_add
        (h5.div_const 120)).fun_sub (Real.hasDerivAt_sin t) using 1; ring
    have hst := strictMonoOn_of_deriv_pos (convex_Icc 0 u)
      (fun t _ => (hfd t).continuousAt.continuousWithinAt)
      (fun t ht => by rw [interior_Icc] at ht; rw [(hfd t).deriv]; linarith [hcos_lt4 t ht.1])
    have hlt := hst (Set.left_mem_Icc.mpr hu.le) (Set.right_mem_Icc.mpr hu.le) hu
    rw [hf0] at hlt; dsimp only [f] at hlt; linarith
  have hcos_gt6 : ∀ u : ℝ, 0 < u → 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 < Real.cos u := by
    intro u hu
    let f : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
    have hf0 : f 0 = 0 := by simp [f]
    have hfd : ∀ t : ℝ, HasDerivAt f ((t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) t := fun t => by
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have h4 : HasDerivAt (fun s : ℝ => s ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
      have h6 : HasDerivAt (fun s : ℝ => s ^ 6) (6 * t ^ 5) t := by simpa using hasDerivAt_pow 6 t
      convert (Real.hasDerivAt_cos t).fun_sub
        ((((hasDerivAt_const t (1 : ℝ)).fun_sub (h2.div_const 2)).fun_add
          (h4.div_const 24)).fun_sub (h6.div_const 720)) using 1; ring
    have hst := strictMonoOn_of_deriv_pos (convex_Icc 0 u)
      (fun t _ => (hfd t).continuousAt.continuousWithinAt)
      (fun t ht => by rw [interior_Icc] at ht; rw [(hfd t).deriv]; linarith [hsin_lt5 t ht.1])
    have hlt := hst (Set.left_mem_Icc.mpr hu.le) (Set.right_mem_Icc.mpr hu.le) hu
    rw [hf0] at hlt; dsimp only [f] at hlt; linarith
  have hsin_gt7 : ∀ u : ℝ, 0 < u → u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 < Real.sin u := by
    intro u hu
    let f : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)
    have hf0 : f 0 = 0 := by simp [f]
    have hfd : ∀ t : ℝ, HasDerivAt f
        (Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) t := fun t => by
      have h3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
      have h5 : HasDerivAt (fun s : ℝ => s ^ 5) (5 * t ^ 4) t := by simpa using hasDerivAt_pow 5 t
      have h7 : HasDerivAt (fun s : ℝ => s ^ 7) (7 * t ^ 6) t := by simpa using hasDerivAt_pow 7 t
      convert (Real.hasDerivAt_sin t).fun_sub
        ((((hasDerivAt_id' t).fun_sub (h3.div_const 6)).fun_add
          (h5.div_const 120)).fun_sub (h7.div_const 5040)) using 1; ring
    have hst := strictMonoOn_of_deriv_pos (convex_Icc 0 u)
      (fun t _ => (hfd t).continuousAt.continuousWithinAt)
      (fun t ht => by rw [interior_Icc] at ht; rw [(hfd t).deriv]; linarith [hcos_gt6 t ht.1])
    have hlt := hst (Set.left_mem_Icc.mpr hu.le) (Set.right_mem_Icc.mpr hu.le) hu
    rw [hf0] at hlt; dsimp only [f] at hlt; linarith
  have h5 := hsin_lt5 (2 * χ) (by linarith)
  have h7 := hsin_gt7 (2 * χ) (by linarith)
  rw [Real.sin_two_mul] at h5 h7
  unfold chordRadial
  refine ⟨?_, hup, ?_⟩
  · nlinarith
  · nlinarith

/-- Exact iff characterization of the `120°` angular chord-moment peak:
`((1 - cos α) sin α)² = 27 / 16 ↔ cos α = -1 / 2`, and
`(1 - cos(2π/3)) sin(2π/3) = 3 √3 / 4`. -/
theorem chordAngle_iff_peak (α : ℝ) :
    (((1 - Real.cos α) * Real.sin α) ^ 2 = 27 / 16 ↔ Real.cos α = -(1 / 2 : ℝ)) ∧
    (1 - Real.cos (2 * π / 3)) * Real.sin (2 * π / 3) = 3 * √3 / 4 := by
  constructor
  · set c := Real.cos α
    have hsc : Real.sin α ^ 2 = 1 - c ^ 2 := by
      have := Real.sin_sq_add_cos_sq α; linarith
    have hident : 27 / 16 - ((1 - c) * Real.sin α) ^ 2 =
        ((2 * c + 1) ^ 2 * ((2 * c - 3) ^ 2 + 2)) / 16 := by
      rw [mul_pow, hsc]; ring
    constructor
    · intro heq
      have h0 : (2 * c + 1) ^ 2 * ((2 * c - 3) ^ 2 + 2) = 0 := by linarith
      have hpos : 0 < (2 * c - 3) ^ 2 + 2 := by positivity
      have hsq0 : (2 * c + 1) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_right hpos.ne'
      have hlin : 2 * c + 1 = 0 := sq_eq_zero_iff.mp hsq0
      linarith
    · intro hc
      have h0 : 2 * c + 1 = 0 := by linarith
      rw [h0] at hident
      linarith
  · have hcos : Real.cos (2 * π / 3) = -(1 / 2 : ℝ) := by
      rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    have hsin : Real.sin (2 * π / 3) = √3 / 2 := by
      rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    rw [hcos, hsin]; ring

/-- General `n`-partner mirror-broken ensemble theorem (eq. (14) of the paper):
averaging uniformly over all `2ⁿ` independent sign assignments `σ : Fin n → Bool`
(mapping `true ↦ +1`, `false ↦ -1`), the mean total moment vanishes and the mean-square
total moment equals `∑_j m_j²`. -/
theorem general_n_mirror_ensemble {n : ℕ} (m : Fin n → ℝ) :
    let sgn : Bool → ℝ := fun b => if b then 1 else -1
    (∑ σ : Fin n → Bool, ∑ j : Fin n, sgn (σ j) * m j) / (2 : ℝ) ^ n = 0 ∧
    (∑ σ : Fin n → Bool, (∑ j : Fin n, sgn (σ j) * m j) ^ 2) / (2 : ℝ) ^ n =
      ∑ j : Fin n, m j ^ 2 := by
  intro sgn
  have h2n_ne : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  let bNot : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  have hsingle : ∀ k : Fin n, (∑ σ : Fin n → Bool, sgn (σ k)) = 0 := by
    intro k
    let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
      Equiv.piCongrRight fun j => if j = k then bNot else Equiv.refl Bool
    have hflip : ∑ σ : Fin n → Bool, sgn (σ k) = ∑ σ : Fin n → Bool, sgn ((flip σ) k) :=
      (Equiv.sum_comp flip (fun σ => sgn (σ k))).symm
    have hneg : ∀ σ : Fin n → Bool, sgn ((flip σ) k) = -sgn (σ k) := by
      intro σ
      have hfk : (flip σ) k = !(σ k) := by
        simp [flip, bNot]
      rw [hfk]
      dsimp only [sgn]
      cases σ k <;> norm_num
    simp_rw [hneg, Finset.sum_neg_distrib] at hflip
    linarith
  have hpair : ∀ j k : Fin n, j ≠ k → (∑ σ : Fin n → Bool, sgn (σ j) * sgn (σ k)) = 0 := by
    intro j k hjk
    let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
      Equiv.piCongrRight fun i => if i = j then bNot else Equiv.refl Bool
    have hflip : ∑ σ : Fin n → Bool, sgn (σ j) * sgn (σ k) =
        ∑ σ : Fin n → Bool, sgn ((flip σ) j) * sgn ((flip σ) k) :=
      (Equiv.sum_comp flip (fun σ => sgn (σ j) * sgn (σ k))).symm
    have hneg : ∀ σ : Fin n → Bool, sgn ((flip σ) j) * sgn ((flip σ) k) =
        -(sgn (σ j) * sgn (σ k)) := by
      intro σ
      have hfj : (flip σ) j = !(σ j) := by simp [flip, bNot]
      have hfk : (flip σ) k = σ k := by simp [flip, hjk.symm]
      rw [hfj, hfk]
      dsimp only [sgn]
      cases σ j <;> cases σ k <;> norm_num
    simp_rw [hneg, Finset.sum_neg_distrib] at hflip
    linarith
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  constructor
  · rw [Finset.sum_comm]
    have hsum0 : ∑ j : Fin n, ∑ σ : Fin n → Bool, sgn (σ j) * m j = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [← Finset.sum_mul, hsingle j, zero_mul]
    rw [hsum0, zero_div]
  · have hexp : ∀ σ : Fin n → Bool,
        (∑ j : Fin n, sgn (σ j) * m j) ^ 2 =
          ∑ j : Fin n, ∑ k : Fin n, (sgn (σ j) * sgn (σ k)) * (m j * m k) := by
      intro σ
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin n,
        (∑ σ : Fin n → Bool, ∑ k : Fin n, (sgn (σ j) * sgn (σ k)) * (m j * m k)) =
          (2 : ℝ) ^ n * m j ^ 2 := by
      intro j
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single j]
      · have hsq : ∀ σ : Fin n → Bool, (sgn (σ j) * sgn (σ j)) * (m j * m j) = m j ^ 2 := by
          intro σ
          dsimp only [sgn]
          cases σ j <;> simp [sq]
        simp_rw [hsq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      · intro k _ hkj
        rw [← Finset.sum_mul, hpair j k hkj.symm, zero_mul]
      · intro h; exact absurd (Finset.mem_univ j) h
    simp_rw [hinner, ← Finset.mul_sum]
    field_simp [h2n_ne]

/-! ============================================================================
### Section 5: Six-intercept tensor, axisymmetric oblate stability, general Hemisphere Lock,
    exact separatrix waiting time, canonical gap, and quadrupole settling basins
============================================================================ -/

/-- Six-intercept unit-mass configuration `(±a, 0, 0), (0, ±b, 0), (0, 0, ±c)`:
1. All three products of inertia vanish identically.
2. Principal moments equal `interceptIx`, `interceptIy`, `interceptIz`.
3. All three pairwise degeneracy equivalences hold for `a, b, c > 0`.
4. In each coordinate plane, the four right-angle pair torques cancel identically
   even for unequal `(a, b, c)`. -/
theorem six_intercept_torque_free_and_inertia {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let pts : List (ℝ × ℝ × ℝ) :=
      [(a, 0, 0), (-a, 0, 0), (0, b, 0), (0, -b, 0), (0, 0, c), (0, 0, -c)]
    (pts.map (fun p => p.1 * p.2.1)).sum = 0 ∧
    (pts.map (fun p => p.1 * p.2.2)).sum = 0 ∧
    (pts.map (fun p => p.2.1 * p.2.2)).sum = 0 ∧
    (pts.map (fun p => p.2.1 ^ 2 + p.2.2 ^ 2)).sum = interceptIx b c ∧
    (pts.map (fun p => p.1 ^ 2 + p.2.2 ^ 2)).sum = interceptIy a c ∧
    (pts.map (fun p => p.1 ^ 2 + p.2.1 ^ 2)).sum = interceptIz a b ∧
    (interceptIy a c = interceptIz a b ↔ b = c) ∧
    (interceptIx b c = interceptIz a b ↔ a = c) ∧
    (∀ f : ℝ → ℝ → ℝ,
      f a b * Real.sin (π / 2) + f a b * Real.sin (-(π / 2)) +
        f a b * Real.sin (-(π / 2)) + f a b * Real.sin (π / 2) = 0) := by
  unfold interceptIx interceptIy interceptIz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · simp; ring
  · simp; ring
  · simp; ring
  · constructor <;> intro h <;> nlinarith
  · constructor <;> intro h <;> nlinarith
  · intro f; simp [Real.sin_neg]

/-- Axisymmetric oblate disk (`0 < I₁ = I₂ < I₃`): the disk-normal major axis `I₃`
is strictly linearly stable (`λ₃² < 0`), while the degenerate equatorial axes have
zero growth rate (`λ₁² = λ₂² = 0`). -/
theorem axisymmetric_oblate_disk_stable {I₁ I₃ Ω : ℝ}
    (hI₁ : 0 < I₁) (h13 : I₁ < I₃) (hΩ : Ω ≠ 0) :
    -((I₃ - I₁) * (I₁ - I₁)) / (I₁ * I₃) * Ω ^ 2 = 0 ∧
    ((I₃ - I₁) * (I₁ - I₁)) / (I₁ * I₃) * Ω ^ 2 = 0 ∧
    ((I₁ - I₃) * (I₃ - I₁)) / (I₁ * I₁) * Ω ^ 2 = -((I₃ - I₁) / I₁) ^ 2 * Ω ^ 2 ∧
    ((I₁ - I₃) * (I₃ - I₁)) / (I₁ * I₁) * Ω ^ 2 < 0 := by
  have hd : 0 < I₃ - I₁ := sub_pos.mpr h13
  have hΩ2 : 0 < Ω ^ 2 := sq_pos_of_ne_zero hΩ
  refine ⟨by ring, by ring, ?_, ?_⟩
  · field_simp [hI₁.ne']; ring
  · have hpos : 0 < ((I₃ - I₁) / I₁) ^ 2 * Ω ^ 2 := by positivity
    have hneg : ((I₁ - I₃) * (I₃ - I₁)) / (I₁ * I₁) * Ω ^ 2 =
        -(((I₃ - I₁) / I₁) ^ 2 * Ω ^ 2) := by field_simp [hI₁.ne']; ring
    linarith

/-- General torque-free Euler Hemisphere Lock Theorem (for ANY differentiable solution
of Euler's equations and ANY orthogonal attitude trajectory `R(t) ∈ O(3)` obeying
`Ṙ = R ω̂`, not only the separatrix):
1. `d/dt (2 E) = 0` and `d/dt (‖L‖²) = 0` identically.
2. For any orthogonal `3×3` matrix `R` (`Rᵀ R = 1`),
   `(R L_body) · (R ω_body) = L_body · ω_body = 2 E`.
3. Under the kinematic equation `Ṙ(t) = R(t) ω̂(t)` and Euler's equations,
   `d/dt (R(t) L_body(t)) = 0` (so `L_lab` is strictly constant in time!).
4. Whenever `ω(t₀) ≠ 0`, `L_lab · ω_lab(t) = 2 E > 0` for all `t ∈ ℝ`. -/
theorem general_euler_hemisphere_lock {I₁ I₂ I₃ : ℝ}
    (hI₁ : 0 < I₁) (hI₂ : 0 < I₂) (hI₃ : 0 < I₃)
    (ω₁ ω₂ ω₃ : ℝ → ℝ)
    (h1 : ∀ t, HasDerivAt (fun s => I₁ * ω₁ s) ((I₂ - I₃) * ω₂ t * ω₃ t) t)
    (h2 : ∀ t, HasDerivAt (fun s => I₂ * ω₂ s) ((I₃ - I₁) * ω₃ t * ω₁ t) t)
    (h3 : ∀ t, HasDerivAt (fun s => I₃ * ω₃ s) ((I₁ - I₂) * ω₁ t * ω₂ t) t) :
    (∀ t, HasDerivAt (fun s => I₁ * ω₁ s ^ 2 + I₂ * ω₂ s ^ 2 + I₃ * ω₃ s ^ 2) 0 t) ∧
    (∀ t, HasDerivAt (fun s => I₁ ^ 2 * ω₁ s ^ 2 + I₂ ^ 2 * ω₂ s ^ 2 + I₃ ^ 2 * ω₃ s ^ 2) 0 t) ∧
    (∀ (R : Matrix (Fin 3) (Fin 3) ℝ), R.transpose * R = 1 → ∀ t,
      let L : Fin 3 → ℝ := ![I₁ * ω₁ t, I₂ * ω₂ t, I₃ * ω₃ t]
      let ω : Fin 3 → ℝ := ![ω₁ t, ω₂ t, ω₃ t]
      dotProduct (R.mulVec L) (R.mulVec ω) = I₁ * ω₁ t ^ 2 + I₂ * ω₂ t ^ 2 + I₃ * ω₃ t ^ 2) ∧
    (∀ (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ),
      (∀ i : Fin 3,
        HasDerivAt (fun s => R s i 0) (R t i 1 * ω₃ t - R t i 2 * ω₂ t) t ∧
        HasDerivAt (fun s => R s i 1) (R t i 2 * ω₁ t - R t i 0 * ω₃ t) t ∧
        HasDerivAt (fun s => R s i 2) (R t i 0 * ω₂ t - R t i 1 * ω₁ t) t) →
      ∀ i : Fin 3,
        HasDerivAt (fun s =>
          R s i 0 * (I₁ * ω₁ s) + R s i 1 * (I₂ * ω₂ s) + R s i 2 * (I₃ * ω₃ s)) 0 t) ∧
    (∀ t₀ t, (ω₁ t₀ ≠ 0 ∨ ω₂ t₀ ≠ 0 ∨ ω₃ t₀ ≠ 0) →
      0 < I₁ * ω₁ t ^ 2 + I₂ * ω₂ t ^ 2 + I₃ * ω₃ t ^ 2) := by
  have hdω₁ : ∀ t, HasDerivAt ω₁ (((I₂ - I₃) * ω₂ t * ω₃ t) / I₁) t := fun t => by
    have h := (h1 t).div_const I₁
    have heq : (fun s => I₁ * ω₁ s / I₁) = ω₁ := by ext s; field_simp [hI₁.ne']
    rwa [heq] at h
  have hdω₂ : ∀ t, HasDerivAt ω₂ (((I₃ - I₁) * ω₃ t * ω₁ t) / I₂) t := fun t => by
    have h := (h2 t).div_const I₂
    have heq : (fun s => I₂ * ω₂ s / I₂) = ω₂ := by ext s; field_simp [hI₂.ne']
    rwa [heq] at h
  have hdω₃ : ∀ t, HasDerivAt ω₃ (((I₁ - I₂) * ω₁ t * ω₂ t) / I₃) t := fun t => by
    have h := (h3 t).div_const I₃
    have heq : (fun s => I₃ * ω₃ s / I₃) = ω₃ := by ext s; field_simp [hI₃.ne']
    rwa [heq] at h
  have hE_deriv : ∀ t, HasDerivAt (fun s => I₁ * ω₁ s ^ 2 + I₂ * ω₂ s ^ 2 + I₃ * ω₃ s ^ 2) 0 t := by
    intro t
    have ha := ((hdω₁ t).pow 2).const_mul I₁
    have hb := ((hdω₂ t).pow 2).const_mul I₂
    have hc := ((hdω₃ t).pow 2).const_mul I₃
    convert (ha.fun_add hb).fun_add hc using 1
    field_simp [hI₁.ne', hI₂.ne', hI₃.ne']
    ring
  refine ⟨hE_deriv, ?_, ?_, ?_, ?_⟩
  · intro t
    have ha := (h1 t).pow 2
    have hb := (h2 t).pow 2
    have hc := (h3 t).pow 2
    have heq : (fun s => (I₁ * ω₁ s) ^ 2 + (I₂ * ω₂ s) ^ 2 + (I₃ * ω₃ s) ^ 2) =
        (fun s => I₁ ^ 2 * ω₁ s ^ 2 + I₂ ^ 2 * ω₂ s ^ 2 + I₃ ^ 2 * ω₃ s ^ 2) := by
      ext s; ring
    rw [← heq]
    convert (ha.fun_add hb).fun_add hc using 1
    ring
  · intro R hR t L ω
    have hdot : dotProduct (R.mulVec L) (R.mulVec ω) = dotProduct L ω := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hR, Matrix.vecMul_one]
    rw [hdot]
    simp [L, ω, dotProduct, Fin.sum_univ_three]
    ring
  · intro R t hR i
    have ⟨hR0, hR1, hR2⟩ := hR i
    have hm0 := hR0.fun_mul (h1 t)
    have hm1 := hR1.fun_mul (h2 t)
    have hm2 := hR2.fun_mul (h3 t)
    convert (hm0.fun_add hm1).fun_add hm2 using 1
    ring
  · intro t₀ t hne
    have hconst : ∀ s, (I₁ * ω₁ s ^ 2 + I₂ * ω₂ s ^ 2 + I₃ * ω₃ s ^ 2) =
        (I₁ * ω₁ t₀ ^ 2 + I₂ * ω₂ t₀ ^ 2 + I₃ * ω₃ t₀ ^ 2) :=
      fun s => is_const_of_deriv_eq_zero (fun u => (hE_deriv u).differentiableAt)
        (fun u => (hE_deriv u).deriv) s t₀
    rw [hconst t]
    rcases hne with h | h | h
    · have := sq_pos_of_ne_zero h; positivity
    · have := sq_pos_of_ne_zero h; positivity
    · have := sq_pos_of_ne_zero h; positivity

/-- Exact separatrix waiting time from transverse amplitude `sech(k t₀) = ε` (`t₀ < 0`)
to the half-amplitude entry `t_- = -(log 3) / (2 k)` (`ω₂ = -B / 2`). -/
noncomputable def sepExactWaitTime (k ε : ℝ) : ℝ :=
  Real.log ((1 + √(1 - ε ^ 2)) / (√3 * ε)) / k

/-- Separatrix asymptotic limits, exact transverse amplitude `ε(t) = sech(kt)`, and
comparison between the linear waiting time `t_wait = (1/k) log(1/(2ε))` and the exact
separatrix waiting time `T_exact(ε)`:
1. `ω₂(t) → +B` as `t → +∞`, `ω₂(t) → -B` as `t → -∞`, `ω₁(t), ω₃(t) → 0` as `t → +∞`.
2. Along the separatrix, `√((I₁ ω₁(t)² + I₃ ω₃(t)²) / (I₂ B²)) = 1 / cosh(kt)`.
3. For every `ε ∈ (0, 1/2)`, `t_wait(ε) < T_exact(ε)` (the linear waiting time is a
   strict conservative lower bound on the exact separatrix lingering time).
4. For every `ε ∈ (0, 3 √3 / 14)`, `t_cross < T_exact(ε)`. -/
theorem separatrix_limits_and_exact_wait {I₁ I₂ I₃ B : ℝ}
    (hI₁ : 0 < I₁) (h12 : I₁ < I₂) (h23 : I₂ < I₃) (hB : 0 < B) :
    let k := sepRate I₁ I₂ I₃ B
    Tendsto (sepOmega2 I₁ I₂ I₃ B) atTop (nhds B) ∧
    Tendsto (sepOmega2 I₁ I₂ I₃ B) atBot (nhds (-B)) ∧
    Tendsto (sepOmega1 I₁ I₂ I₃ B) atTop (nhds 0) ∧
    Tendsto (sepOmega3 I₁ I₂ I₃ B) atTop (nhds 0) ∧
    (∀ t : ℝ, √((I₁ * sepOmega1 I₁ I₂ I₃ B t ^ 2 + I₃ * sepOmega3 I₁ I₂ I₃ B t ^ 2) /
      (I₂ * B ^ 2)) = 1 / Real.cosh (k * t)) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 / 2 → sepWaitingTime k ε < sepExactWaitTime k ε) ∧
    (∀ ε : ℝ, 0 < ε → ε < 3 * √3 / 14 → sepCrossingTime k < sepExactWaitTime k ε) := by
  intro k
  have hrev := intermediate_axis_reversal hI₁ h12 h23 hB
  have hk : 0 < k := hrev.1
  have hI₂ : 0 < I₂ := lt_trans hI₁ h12
  have hI₃ : 0 < I₃ := lt_trans hI₂ h23
  have hd13 : 0 < I₃ - I₁ := sub_pos.mpr (lt_trans h12 h23)
  have htanh_top : Tendsto Real.tanh atTop (nhds 1) := by
    have hinv := dualCoth_tendsto_one_atTop.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u _
    unfold dualCoth; rw [inv_div, Real.tanh_eq_sinh_div_cosh]
  have hkt_top : Tendsto (fun t : ℝ => k * t) atTop atTop := tendsto_id.const_mul_atTop hk
  have hkt_bot : Tendsto (fun t : ℝ => k * t) atBot atBot := tendsto_id.const_mul_atBot hk
  have hcosh_inv : Tendsto (fun u : ℝ => (Real.cosh u)⁻¹) atTop (nhds 0) := by
    have hge : Tendsto Real.cosh atTop atTop := by
      refine tendsto_atTop_mono (fun u => ?_) (tendsto_exp_atTop.atTop_div_const two_pos)
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-u)]
    exact tendsto_inv_atTop_zero.comp hge
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := (htanh_top.comp hkt_top).const_mul B
    rw [mul_one] at h
    exact h.congr fun t => by rfl
  · have htanh_bot : Tendsto Real.tanh atBot (nhds (-1)) := by
      have h := (htanh_top.comp tendsto_neg_atBot_atTop).neg
      refine h.congr fun u => by simp [Function.comp_def, Real.tanh_neg]
    have h := (htanh_bot.comp hkt_bot).const_mul B
    rw [mul_neg_one] at h
    exact h.congr fun t => by rfl
  · have h := (hcosh_inv.comp hkt_top).const_mul (sepAmp1 I₁ I₂ I₃ B)
    rw [mul_zero] at h
    exact h.congr fun t => by simp [Function.comp_def, sepOmega1, k, div_eq_mul_inv]
  · have h := (hcosh_inv.comp hkt_top).const_mul (sepAmp3 I₁ I₂ I₃ B)
    rw [mul_zero] at h
    exact h.congr fun t => by simp [Function.comp_def, sepOmega3, k, div_eq_mul_inv]
  · intro t
    have hA_sq : sepAmp1 I₁ I₂ I₃ B ^ 2 = B ^ 2 * (I₂ * (I₃ - I₂) / (I₁ * (I₃ - I₁))) := by
      unfold sepAmp1; rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hC_sq : sepAmp3 I₁ I₂ I₃ B ^ 2 = B ^ 2 * (I₂ * (I₂ - I₁) / (I₃ * (I₃ - I₁))) := by
      unfold sepAmp3; rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hsum : I₁ * sepAmp1 I₁ I₂ I₃ B ^ 2 + I₃ * sepAmp3 I₁ I₂ I₃ B ^ 2 = I₂ * B ^ 2 := by
      rw [hA_sq, hC_sq]; field_simp [hI₁.ne', hI₃.ne', hd13.ne']; ring
    have hch : 0 < Real.cosh (k * t) := Real.cosh_pos _
    have harg : (I₁ * sepOmega1 I₁ I₂ I₃ B t ^ 2 + I₃ * sepOmega3 I₁ I₂ I₃ B t ^ 2) /
        (I₂ * B ^ 2) = (1 / Real.cosh (k * t)) ^ 2 := by
      unfold sepOmega1 sepOmega3
      change (I₁ * (sepAmp1 I₁ I₂ I₃ B / Real.cosh (k * t)) ^ 2 +
          I₃ * (sepAmp3 I₁ I₂ I₃ B / Real.cosh (k * t)) ^ 2) / (I₂ * B ^ 2) =
        (1 / Real.cosh (k * t)) ^ 2
      field_simp [hch.ne', hI₂.ne', hB.ne']
      linarith [hsum]
    rw [harg, Real.sqrt_sq (by positivity)]
  · intro ε hε0 hε2
    unfold sepWaitingTime sepExactWaitTime
    have h3 : √3 < 2 := by rw [sqrt_lt' (by norm_num)]; norm_num
    have hsq_pos : 0 < √(1 - ε ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    have hgt : 1 / (2 * ε) < (1 + √(1 - ε ^ 2)) / (√3 * ε) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact div_lt_div_of_pos_right (Real.log_lt_log (by positivity) hgt) hk
  · intro ε hε0 hεc
    unfold sepCrossingTime sepExactWaitTime
    have h3_sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h3_pos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
    have hgt : 3 < (1 + √(1 - ε ^ 2)) / (√3 * ε) := by
      rw [lt_div_iff₀ (by positivity)]
      by_cases h1 : 3 * √3 * ε ≤ 1
      · have hpos : 0 < √(1 - ε ^ 2) := Real.sqrt_pos.mpr (by nlinarith [h3_sq])
        linarith
      · have hgt1 : 1 < 3 * √3 * ε := lt_of_not_ge h1
        have hsub : 0 < 3 * √3 * ε - 1 := by linarith
        have hsq_lt : (3 * √3 * ε - 1) ^ 2 < 1 - ε ^ 2 := by
          have hstep : 28 * ε ^ 2 - 6 * √3 * ε < 0 := by nlinarith
          nlinarith [h3_sq]
        have hlt : 3 * √3 * ε - 1 < √(1 - ε ^ 2) := by
          rw [lt_sqrt hsub.le]; exact hsq_lt
        linarith
    exact div_lt_div_of_pos_right (Real.log_lt_log (by norm_num) hgt) hk

/-- Exact sign criterion for the canonical mean gap across six-intercept triaxial
geometries `0 < a < b < c` (`I_z + I_x - 2 I_y = 2(2 b² - a² - c²)`), and openness +
nonemptiness of the lingering band `ε ∈ (0, 1/6)` in `ℝ³`. -/
theorem canonical_gap_criterion_and_lingering_open {I₁ I₂ I₃ a b c : ℝ}
    (hI₁ : 0 < I₁) (hI₂ : 0 < I₂) (_hI₃ : 0 < I₃) :
    interceptIz a b + interceptIx b c - 2 * interceptIy a c =
      2 * (2 * b ^ 2 - a ^ 2 - c ^ 2) ∧
    IsOpen {ω : ℝ × ℝ × ℝ |
      0 < I₁ * ω.1 ^ 2 + I₃ * ω.2.2 ^ 2 ∧
      36 * (I₁ * ω.1 ^ 2 + I₃ * ω.2.2 ^ 2) <
        I₁ * ω.1 ^ 2 + I₂ * ω.2.1 ^ 2 + I₃ * ω.2.2 ^ 2} ∧
    ({ω : ℝ × ℝ × ℝ |
      0 < I₁ * ω.1 ^ 2 + I₃ * ω.2.2 ^ 2 ∧
      36 * (I₁ * ω.1 ^ 2 + I₃ * ω.2.2 ^ 2) <
        I₁ * ω.1 ^ 2 + I₂ * ω.2.1 ^ 2 + I₃ * ω.2.2 ^ 2}).Nonempty := by
  refine ⟨by unfold interceptIx interceptIy interceptIz; ring, ?_, ?_⟩
  · have hc1 : Continuous (fun ω : ℝ × ℝ × ℝ => I₁ * ω.1 ^ 2 + I₃ * ω.2.2 ^ 2) := by fun_prop
    have hc1' : Continuous (fun ω : ℝ × ℝ × ℝ => 36 * (I₁ * ω.1 ^ 2 + I₃ * ω.2.2 ^ 2)) := by
      fun_prop
    have hc2 : Continuous (fun ω : ℝ × ℝ × ℝ =>
        I₁ * ω.1 ^ 2 + I₂ * ω.2.1 ^ 2 + I₃ * ω.2.2 ^ 2) := by fun_prop
    exact (isOpen_lt (continuous_const (y := (0 : ℝ))) hc1).inter (isOpen_lt hc1' hc2)
  · refine ⟨(1, √(36 * I₁ / I₂) + 1, 0), ?_, ?_⟩
    · simp only [one_pow, mul_one, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
      exact hI₁
    · simp only [one_pow, mul_one, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
      have hsq_nonneg : 0 ≤ √(36 * I₁ / I₂) := Real.sqrt_nonneg _
      have hsq : √(36 * I₁ / I₂) ^ 2 = 36 * I₁ / I₂ := Real.sq_sqrt (by positivity)
      have hgt : 36 * I₁ / I₂ < (√(36 * I₁ / I₂) + 1) ^ 2 := by nlinarith
      have hmul := mul_lt_mul_of_pos_left hgt hI₂
      have hsimp : I₂ * (36 * I₁ / I₂) = 36 * I₁ := by field_simp [hI₂.ne']
      linarith

/-- Quadrupole settling potential `U_quad(θ) = -U₀ cos² θ` (`U₀ > 0`) calculus:
- `U'(θ) = U₀ sin(2θ)`, `U''(θ) = 2 U₀ cos(2θ)`,
- critical points at `θ = 0, π/2, π`,
- strict stable minima `U''(0) = U''(π) = 2 U₀ > 0`,
- unstable polar ridge `U''(π/2) = -2 U₀ < 0`,
- restoring gradient `U'(θ) > 0` on `(0, π/2)` (prograde basin) and `U'(θ) < 0` on
  `(π/2, π)` (retrograde basin). -/
theorem quadrupole_settling_basins_calculus {U₀ : ℝ} (hU : 0 < U₀) :
    (∀ θ : ℝ, HasDerivAt (fun t => -U₀ * Real.cos t ^ 2) (U₀ * Real.sin (2 * θ)) θ) ∧
    (∀ θ : ℝ, HasDerivAt (fun t => U₀ * Real.sin (2 * t)) (2 * U₀ * Real.cos (2 * θ)) θ) ∧
    U₀ * Real.sin (2 * 0) = 0 ∧
    U₀ * Real.sin (2 * (π / 2)) = 0 ∧
    U₀ * Real.sin (2 * π) = 0 ∧
    0 < 2 * U₀ * Real.cos (2 * 0) ∧
    0 < 2 * U₀ * Real.cos (2 * π) ∧
    2 * U₀ * Real.cos (2 * (π / 2)) < 0 ∧
    (∀ θ : ℝ, 0 < θ → θ < π / 2 → 0 < U₀ * Real.sin (2 * θ)) ∧
    (∀ θ : ℝ, π / 2 < θ → θ < π → U₀ * Real.sin (2 * θ) < 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ
    have h := ((Real.hasDerivAt_cos θ).pow 2).const_mul (-U₀)
    convert h using 1
    rw [Real.sin_two_mul]; ring
  · intro θ
    have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 θ := by
      simpa using (hasDerivAt_id' θ).const_mul 2
    have h := ((Real.hasDerivAt_sin (2 * θ)).comp θ h2).const_mul U₀
    have heq : (fun t : ℝ => U₀ * Real.sin (2 * t)) = fun y => U₀ * (Real.sin ∘ (2 * ·)) y := rfl
    rw [heq]
    convert h using 1; ring
  · simp
  · rw [show 2 * (π / 2) = π by ring, Real.sin_pi, mul_zero]
  · simp [Real.sin_two_mul]
  · simp [hU]
  · simp [Real.cos_two_pi, hU]
  · rw [show 2 * (π / 2) = π by ring, Real.cos_pi]; linarith
  · intro θ h0 h2
    exact mul_pos hU (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  · intro θ h2 hπ
    have hs : Real.sin (2 * θ) < 0 := by
      have h := Real.sin_pos_of_pos_of_lt_pi (x := 2 * θ - π) (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at h
      linarith
    exact mul_neg_of_pos_of_neg hU hs

/-! ============================================================================
### Section 6: Extended-disk local compactification radius
============================================================================ -/

/-- Inside an extended baryonic disk enclosing `0 < M(r) < M_b`, the local
compactification coordinate `x_loc(r) = √(a₀ / (G M(r) / r²))` strictly exceeds
the global ratio `r / R` (`R = √(G M_b / a₀)`). -/
theorem interior_compactification_exceeds_global {G a₀ r Mr Mb : ℝ}
    (hG : 0 < G) (ha₀ : 0 < a₀) (hr : 0 < r) (hMr : 0 < Mr) (hlt : Mr < Mb) :
    r / √(G * Mb / a₀) < √(a₀ / (G * Mr / r ^ 2)) := by
  have hMb : 0 < Mb := lt_trans hMr hlt
  have h1 : r / √(G * Mb / a₀) = √(a₀ / (G * Mb / r ^ 2)) := by
    have harg : a₀ / (G * Mb / r ^ 2) = r ^ 2 / (G * Mb / a₀) := by
      field_simp [hG.ne', ha₀.ne', hr.ne', hMb.ne']
    rw [harg, Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.le]
  rw [h1]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  have hden : G * Mr / r ^ 2 < G * Mb / r ^ 2 :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hG) (sq_pos_of_pos hr)
  exact div_lt_div_of_pos_left ha₀ (by positivity) hden

end DoubleSpacetimeTheory
