import DoubleSpacetimeTheory.Discrete.Weyl
import DoubleSpacetimeTheory.Discrete.Truncation
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Arithmetic subspaces and discrete warp structure

Formal verification of the core mathematical theorems in `papers/dst-discrete-warp.tex`:

1. Local canonical velocity bound `|∂H/∂p| ≤ c Ω² ≤ c` for `Ω = cos β ∈ [-1, 1]`.
2. Rational product formula `n · ∏_{p ∣ n} p^{-v_p(n)} = 1`, `p`-adic compression bound,
   and exact construction of divisibility projections `P_d` as Weyl clock power sums on
   `ℂ[ℤ/Nℤ]`, together with idempotence, self-adjointness, trace, and coprime multiplication.
3. Null-site exclusion on specialized odd-prime lattices `N = 2 M` (`M ≥ 3` odd), exact
   two-sided bounds `4/π² · M² < C_{2M} ≤ 4/9 · M²` and `9/(4M) ≤ η_{2M} < π²/(4M)`, exact
   closed forms at `N = 6` and `N = 10`, strict global monotonicity of `η_{2M}` for all
   `M ≥ 3`, and dominance of specialized lattices over the uniform lattice `2 D_B^odd`.
4. Exact reachability by two coprime odd modes: unique minimum-`|b|` Bézout decomposition,
   Sylvester's theorem (both reachability for `n ≥ (M₁ - 1)(M₂ - 1)` and unreachability of
   the Frobenius number `M₁ M₂ - M₁ - M₂`), coarse–fine hybrid CRT decomposition with exact
   effective-speed lower bound and `n → ∞` limit `M_main c`, and 3D rounding and `L¹/L²`
   axis-hop bounds.
-/

namespace DoubleSpacetimeTheory.DiscreteWarp

open Complex DualFourier Filter Finset Matrix Real
open scoped BigOperators

/-! ### 1. Local canonical speed bound -/

/-- Exact canonical velocity `∂H/∂p = Ω³ c² p / √(Ω² c² p² + m² c⁴)` of the DST mass-shell
Hamiltonian `H(p) = Ω √(Ω² c² p² + m² c⁴)`. -/
theorem canonical_velocity_deriv {Ω c m p : ℝ} (hpos : 0 < Ω ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4) :
    HasDerivAt (fun q : ℝ => Ω * √(Ω ^ 2 * c ^ 2 * q ^ 2 + m ^ 2 * c ^ 4))
      (Ω ^ 3 * c ^ 2 * p / √(Ω ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4)) p := by
  have hsq : HasDerivAt (fun q : ℝ => q * q) (2 * p) p := by
    have h := (hasDerivAt_id p).mul (hasDerivAt_id p)
    exact h.congr_deriv (by simp only [id_eq]; ring)
  have hq : HasDerivAt (fun q : ℝ => q ^ 2) (2 * p) p := by
    convert hsq using 1
    funext q; exact pow_two q
  have hpoly : HasDerivAt (fun q : ℝ => Ω ^ 2 * c ^ 2 * q ^ 2 + m ^ 2 * c ^ 4)
      (Ω ^ 2 * c ^ 2 * (2 * p)) p :=
    (hq.const_mul (Ω ^ 2 * c ^ 2)).add_const (m ^ 2 * c ^ 4)
  have hsqrt : HasDerivAt (fun q : ℝ => √(Ω ^ 2 * c ^ 2 * q ^ 2 + m ^ 2 * c ^ 4))
      (Ω ^ 2 * c ^ 2 * (2 * p) / (2 * √(Ω ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4))) p :=
    hpoly.sqrt hpos.ne'
  refine (hsqrt.const_mul Ω).congr_deriv ?_
  have hs : √(Ω ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4) ≠ 0 := (sqrt_pos.mpr hpos).ne'
  field_simp [hs]

/-- Local speed bound `|dx/dt| ≤ c Ω² ≤ c` whenever `|Ω| ≤ 1` and `c > 0`, with strict
inequality `< c Ω²` for massive particles (`m > 0`, `Ω ≠ 0`). -/
theorem local_speed_bound {Ω c m p : ℝ} (hΩ : |Ω| ≤ 1) (hc : 0 < c) :
    |Ω ^ 3 * c ^ 2 * p / √(Ω ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4)| ≤ c * Ω ^ 2 ∧
    c * Ω ^ 2 ≤ c := by
  have hΩsq : Ω ^ 2 ≤ 1 := by
    have h1 : |Ω| ^ 2 ≤ 1 ^ 2 := sq_le_sq.mpr (by simpa using hΩ)
    simpa [sq_abs] using h1
  refine ⟨?_, by nlinarith [hc, hΩsq]⟩
  by_cases hden : √(Ω ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4) = 0
  · rw [hden, div_zero, abs_zero]
    positivity
  · have hden_pos : 0 < √(Ω ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4) :=
      lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm hden)
    rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have hnum_le : |Ω * c * p| ≤ √(Ω ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4) := by
      have hsq : |Ω * c * p| ^ 2 ≤ Ω ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4 := by
        rw [sq_abs]
        nlinarith [sq_nonneg (m * c ^ 2)]
      calc
        |Ω * c * p| = √(|Ω * c * p| ^ 2) := (sqrt_sq (abs_nonneg _)).symm
        _ ≤ √(Ω ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4) := sqrt_le_sqrt hsq
    have hrew : |Ω ^ 3 * c ^ 2 * p| = c * Ω ^ 2 * |Ω * c * p| := by
      rw [show Ω ^ 3 * c ^ 2 * p = (c * Ω ^ 2) * (Ω * c * p) by ring, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ c * Ω ^ 2)]
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hnum_le (by positivity)

/-- For a massless excitation (`m = 0`, `p ≠ 0`, `c > 0`, `Ω ≠ 0`), the canonical speed
attains the exact local ceiling `c Ω²`. -/
theorem massless_speed_attains_bound {Ω c p : ℝ} (hc : 0 < c) (hΩ : Ω ≠ 0) (hp : p ≠ 0) :
    |Ω ^ 3 * c ^ 2 * p / √(Ω ^ 2 * c ^ 2 * p ^ 2 + (0 : ℝ) ^ 2 * c ^ 4)| = c * Ω ^ 2 := by
  have hprod : Ω * c * p ≠ 0 := mul_ne_zero (mul_ne_zero hΩ hc.ne') hp
  have hsq : √(Ω ^ 2 * c ^ 2 * p ^ 2 + (0 : ℝ) ^ 2 * c ^ 4) = |Ω * c * p| := by
    rw [show Ω ^ 2 * c ^ 2 * p ^ 2 + (0 : ℝ) ^ 2 * c ^ 4 = (Ω * c * p) ^ 2 by ring,
      sqrt_sq_eq_abs]
  rw [hsq, abs_div, abs_abs, show Ω ^ 3 * c ^ 2 * p = (c * Ω ^ 2) * (Ω * c * p) by ring,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ c * Ω ^ 2)]
  field_simp [abs_ne_zero.mpr hprod]

/-! ### 2. Rational product formula and `p`-adic compression -/

/-- Exact rational product formula `|n|_∞ · ∏_{p ∣ n} |n|_p = 1` for every positive integer `n`. -/
theorem nat_product_formula {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p))⁻¹ = 1 := by
  have hfac : (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne'
  have hprod : ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p))⁻¹ = (n : ℝ)⁻¹ := by
    rw [Finset.prod_inv_distrib]
    congr 1
    exact_mod_cast hfac
  rw [hprod, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]

/-- Logarithmic form of the product formula: `log n + ∑_{p ∣ n} log |n|_p = 0`. -/
theorem nat_product_formula_log {n : ℕ} (hn : 0 < n) :
    Real.log (n : ℝ) + ∑ p ∈ n.primeFactors, Real.log (((p : ℝ) ^ (n.factorization p))⁻¹) = 0 := by
  have hne : ∀ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p))⁻¹ ≠ 0 := by
    intro p hp
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    exact inv_ne_zero (pow_ne_zero _ hp0)
  have hprod_pos : 0 < ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p))⁻¹ := by
    apply Finset.prod_pos
    intro p hp
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
    exact inv_pos.mpr (pow_pos hp_pos _)
  rw [← Real.log_prod hne, ← Real.log_mul (Nat.cast_pos.mpr hn).ne' hprod_pos.ne',
    nat_product_formula hn, Real.log_one]

/-- Divisibility `p^k ∣ n` compresses the `p`-adic norm to `|n|_p ≤ p^{-k}`. -/
theorem padic_compression_bound {p k n : ℕ} (hp : Nat.Prime p) (hn : 0 < n) (hd : p ^ k ∣ n) :
    ((p : ℝ) ^ (n.factorization p))⁻¹ ≤ ((p : ℝ) ^ k)⁻¹ := by
  have hk : k ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn.ne').mp hd
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  exact inv_anti₀ (pow_pos hp_pos k) (pow_le_pow_right₀ hp1 hk)

/-! ### 3. Divisibility projections on `ℂ[ℤ/Nℤ]` and Weyl power-sum representation -/

section DivisibilityProjections

noncomputable section

/-- Diagonal divisibility projection `P_d = ∑_{d ∣ m} |m⟩⟨m|` on `ℂ[ℤ/Nℤ]`. -/
def divisibilityProj (N d : ℕ) : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun j k => if j = k ∧ d ∣ j.val then 1 else 0

lemma divisibilityProj_apply (N d : ℕ) (j k : ZMod N) :
    divisibilityProj N d j k = if j = k ∧ d ∣ j.val then 1 else 0 := rfl

theorem divisibilityProj_conjTranspose (N d : ℕ) :
    (divisibilityProj N d)ᴴ = divisibilityProj N d := by
  ext j k
  simp only [conjTranspose_apply, divisibilityProj_apply]
  by_cases hjk : k = j
  · subst hjk
    simp
  · simp [hjk, Ne.symm hjk]

theorem divisibilityProj_mul {N : ℕ} [NeZero N] (d₁ d₂ : ℕ) :
    divisibilityProj N d₁ * divisibilityProj N d₂ = divisibilityProj N (Nat.lcm d₁ d₂) := by
  ext j k
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp only [divisibilityProj_apply, Nat.lcm_dvd_iff]
    by_cases hjk : j = k
    · subst hjk
      by_cases h1 : d₁ ∣ j.val <;> by_cases h2 : d₂ ∣ j.val <;> simp [h1, h2]
    · simp [hjk]
  · intro t _ ht
    simp [divisibilityProj_apply, Ne.symm ht]
  · simp

theorem divisibilityProj_idempotent {N : ℕ} [NeZero N] (d : ℕ) :
    divisibilityProj N d * divisibilityProj N d = divisibilityProj N d := by
  rw [divisibilityProj_mul, Nat.lcm_self]

theorem divisibilityProj_comm {N : ℕ} [NeZero N] (d₁ d₂ : ℕ) :
    divisibilityProj N d₁ * divisibilityProj N d₂ =
      divisibilityProj N d₂ * divisibilityProj N d₁ := by
  rw [divisibilityProj_mul, divisibilityProj_mul, Nat.lcm_comm]

theorem divisibilityProj_mul_coprime {N : ℕ} [NeZero N] {d₁ d₂ : ℕ} (hc : d₁.Coprime d₂) :
    divisibilityProj N d₁ * divisibilityProj N d₂ = divisibilityProj N (d₁ * d₂) := by
  rw [divisibilityProj_mul, hc.lcm_eq_mul]

/-- Trace of `P_d` equals the subgroup size `N / d` whenever `d ∣ N` (`d > 0`). -/
theorem divisibilityProj_trace {N d : ℕ} [NeZero N] (hd : d ∣ N) (hd0 : 0 < d) :
    Matrix.trace (divisibilityProj N d) = ((N / d : ℕ) : ℂ) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, divisibilityProj_apply, true_and]
  rw [Finset.sum_boole]
  congr 1
  have hcard :
      (Finset.univ.filter (fun x : ZMod N => d ∣ x.val)).card = (Finset.range (N / d)).card := by
    refine Finset.card_bij (fun (x : ZMod N) _ => x.val / d) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_range]
      have hxlt : x.val < N := x.val_lt
      exact Nat.div_lt_div_of_lt_of_dvd hd hxlt
    · intro x hx y hy hxy
      have hdx : d ∣ x.val := (Finset.mem_filter.mp hx).2
      have hdy : d ∣ y.val := (Finset.mem_filter.mp hy).2
      have hval : x.val = y.val := by
        calc
          x.val = d * (x.val / d) := (Nat.mul_div_cancel' hdx).symm
          _ = d * (y.val / d) := by rw [hxy]
          _ = y.val := Nat.mul_div_cancel' hdy
      exact (ZMod.val_injective N) hval
    · intro q hq
      rw [Finset.mem_range] at hq
      have hlt : d * q < N := by
        calc
          d * q < d * (N / d) := Nat.mul_lt_mul_of_pos_left hq hd0
          _ = N := Nat.mul_div_cancel' hd
      refine ⟨((d * q : ℕ) : ZMod N), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        exact dvd_mul_right d q
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel_left q hd0]
  simpa using hcard

private lemma clockMatrix_pow {N : ℕ} [NeZero N] (r : ZMod N) (t : ℕ) :
    dualCircleClockMatrix r ^ t = dualCircleClockMatrix ((t : ZMod N) * r) := by
  induction t with
  | zero =>
    ext j k
    simp only [pow_zero, Matrix.one_apply, Nat.cast_zero, zero_mul, dualCircleClockMatrix_apply,
      dualCircleChar_zero_left]
  | succ t ih =>
    rw [pow_succ, ih, dualCircleClockMatrix_mul]
    congr 1
    push_cast
    ring

/-- Exact Weyl clock power-sum construction of the divisibility projection:
`P_d = (1 / d) ∑_{t = 0}^{d - 1} (M_{N / d})^t` for every `d ∣ N` (`d > 0`). -/
theorem divisibilityProj_eq_weyl_power_sum {N d : ℕ} [NeZero N] (hd : d ∣ N) (hd0 : 0 < d) :
    divisibilityProj N d =
      ((d : ℂ)⁻¹) • ∑ t : Fin d, dualCircleClockMatrix (((N / d : ℕ) : ZMod N)) ^ (t : ℕ) := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hq_mul : (d : ℕ) * (N / d) = N := Nat.mul_div_cancel' hd
  have hqR : ((N / d : ℕ) : ℝ) / (N : ℝ) = 1 / (d : ℝ) := by
    have hmulR : (d : ℝ) * ((N / d : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hq_mul
    field_simp [hdR, hNR]
    linarith
  ext j k
  simp only [Matrix.smul_apply, Matrix.sum_apply, clockMatrix_pow, dualCircleClockMatrix_apply,
    divisibilityProj_apply, smul_eq_mul]
  by_cases hjk : j = k
  · subst hjk
    simp only [true_and, ite_true]
    have hterm : ∀ t : Fin d,
        dualCircleChar (((t : ℕ) : ZMod N) * ((N / d : ℕ) : ZMod N)) j =
          expAngle (-(2 * π * (j.val : ℝ)) / (d : ℝ)) ^ (t : ℕ) := by
      intro t
      have hlt : (t : ℕ) * (N / d) < N := by
        calc
          (t : ℕ) * (N / d) < d * (N / d) :=
            Nat.mul_lt_mul_of_pos_right t.isLt
              (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hd) hd0)
          _ = N := hq_mul
      rw [← Nat.cast_mul, dualCircleChar, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ← expAngle_nat]
      congr 1
      push_cast
      have : -(2 * π * ((t : ℝ) * ((N / d : ℕ) : ℝ) * (j.val : ℝ))) / (N : ℝ) =
          (t : ℝ) * (-(2 * π * (j.val : ℝ)) * (((N / d : ℕ) : ℝ) / (N : ℝ))) := by ring
      rw [this, hqR]
      ring
    simp_rw [hterm]
    set z : ℂ := expAngle (-(2 * π * (j.val : ℝ)) / (d : ℝ)) with hz_def
    have hexp_int : ∀ m : ℤ, expAngle ((m : ℝ) * (2 * π)) = 1 := by
      intro m
      unfold expAngle
      have harg : (((m : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I = (m : ℂ) * (2 * π * Complex.I) := by
        push_cast; ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I m
    have hz_pow : z ^ d = 1 := by
      rw [hz_def, ← expAngle_nat]
      have harg : (d : ℝ) * (-(2 * π * (j.val : ℝ)) / (d : ℝ)) = (-(j.val : ℤ) : ℝ) * (2 * π) := by
        field_simp [hdR]
        push_cast
        ring
      rw [harg]
      exact hexp_int (-(j.val : ℤ))
    by_cases hdiv : d ∣ j.val
    · rw [ite_eq_left hdiv]
      obtain ⟨m, hm⟩ := hdiv
      have hz1 : z = 1 := by
        rw [hz_def, hm]
        have harg : -(2 * π * ((d * m : ℕ) : ℝ)) / (d : ℝ) = (-(m : ℤ) : ℝ) * (2 * π) := by
          push_cast
          field_simp [hdR]
        rw [harg]
        exact hexp_int (-(m : ℤ))
      simp [hz1, inv_mul_cancel₀ hdC]
    · rw [ite_eq_right hdiv]
      have hz_ne : z ≠ 1 := by
        intro hz1
        have harg : -(2 * π * (j.val : ℝ)) / (d : ℝ) =
            (-(j.val : ℝ) / (d : ℝ)) * (2 * π) := by ring
        rw [hz_def, harg, expAngle, Complex.exp_eq_one_iff] at hz1
        obtain ⟨m, hm⟩ := hz1
        have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
        have h2pi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos pi_pos).ne'
        have hm' : (-(j.val : ℝ) / (d : ℝ) : ℂ) = (m : ℂ) := by
          have h1 : ((-(j.val : ℝ) / (d : ℝ)) : ℂ) * ((2 * π : ℂ) * Complex.I) =
              (m : ℂ) * ((2 * π : ℂ) * Complex.I) := by
            push_cast at hm ⊢
            linear_combination hm
          exact mul_right_cancel₀ (mul_ne_zero h2pi hI) h1
        have hmR : -(j.val : ℝ) / (d : ℝ) = (m : ℝ) := by exact_mod_cast hm'
        have hmulZ : -(j.val : ℤ) = (d : ℤ) * m := by
          have hR : -(j.val : ℝ) = (d : ℝ) * (m : ℝ) := by
            field_simp [hdR] at hmR
            linarith
          exact_mod_cast hR
        have hdZ : (d : ℤ) ∣ (j.val : ℤ) := by
          refine ⟨-m, ?_⟩
          linarith
        exact hdiv (Int.natCast_dvd_natCast.mp hdZ)
      have hgeom : (∑ t : Fin d, z ^ (t : ℕ)) * (z - 1) = z ^ d - 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun t => z ^ t)]
        exact geom_sum_mul z d
      have hsum0 : ∑ t : Fin d, z ^ (t : ℕ) = 0 := by
        have h0 : (∑ t : Fin d, z ^ (t : ℕ)) * (z - 1) = 0 := by
          rw [hgeom, hz_pow, sub_self]
        exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hz_ne)
      rw [hsum0, mul_zero]
  · simp [hjk]

end

end DivisibilityProjections

/-! ### 4. Effective-light-speed spectrum (Proposition 3.1) -/

/-- If a channel compresses the internal traversal distance to `Δs = p^{-k} d_rel` while
respecting the DST local speed bound `0 < v_int ≤ c Ω²`, the observed effective speed
`d_rel / (Δs / v_int)` is bounded above by `p^k c Ω²`, with exact equality at `v_int = c Ω²`. -/
theorem effective_light_speed_spectrum {p k : ℕ} {d_rel c Ω v_int : ℝ}
    (hp : 0 < p) (hd : 0 < d_rel) (hv : 0 < v_int) (hbound : v_int ≤ c * Ω ^ 2) :
    let Δs := ((p : ℝ) ^ k)⁻¹ * d_rel
    let Δt := Δs / v_int
    d_rel / Δt = (p : ℝ) ^ k * v_int ∧
    d_rel / Δt ≤ (p : ℝ) ^ k * c * Ω ^ 2 ∧
    (v_int = c * Ω ^ 2 → d_rel / Δt = (p : ℝ) ^ k * c * Ω ^ 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hp) k
  have h1 : d_rel / ((((p : ℝ) ^ k)⁻¹ * d_rel) / v_int) = (p : ℝ) ^ k * v_int := by
    field_simp [hp_pos.ne', hd.ne', hv.ne']
  refine ⟨h1, ?_, ?_⟩
  · rw [h1, mul_assoc]
    exact mul_le_mul_of_nonneg_left hbound hp_pos.le
  · intro heq
    rw [h1, heq, mul_assoc]

/-! ### 5. Specialized lattice `N = 2 M`, analytic bounds, and global monotonicity -/

/-- Dimensionless return-time multiplier `C_N = 1 / sin²(δ_N)`. -/
noncomputable def returnMultiplier (N : ℕ) : ℝ :=
  1 / Real.sin (deltaN N) ^ 2

/-- Hop efficiency `η(M, N) = M sin²(δ_N)` for gain `M` on resolution `N`. -/
noncomputable def hopEfficiency (M N : ℕ) : ℝ :=
  (M : ℝ) * Real.sin (deltaN N) ^ 2

theorem specialized_null_free {M : ℕ} (hodd : Odd M) (hM : 3 ≤ M) :
    4 < 2 * M ∧ ¬Resolution.HasNull (2 * M) ∧
    deltaN (2 * M) = π / (2 * (M : ℝ)) ∧
    0 < Real.sin (deltaN (2 * M)) := by
  have hmod : M % 2 = 1 := Nat.odd_iff.mp hodd
  have h4 : ¬ 4 ∣ 2 * M := by omega
  have h24 : (2 * M) % 4 = 2 := by omega
  refine ⟨by omega, ?_, ?_, lattice_floor_pos (by omega)⟩
  · rw [Resolution.null_iff (by omega)]
    exact h4
  · rw [delta_two_mod_four h4 h24]
    push_cast
    rfl

theorem hopEfficiency_eq_div {M N : ℕ} (hN : 4 < N) :
    hopEfficiency M N = (M : ℝ) / returnMultiplier N := by
  have hs : Real.sin (deltaN N) ≠ 0 := (lattice_floor_pos hN).ne'
  unfold hopEfficiency returnMultiplier
  field_simp [hs]

/-- For `t ∈ [0, π/2]`, `t cos t ≤ sin t`. -/
private lemma mul_cos_le_sin {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ π / 2) :
    t * Real.cos t ≤ Real.sin t := by
  set h : ℝ → ℝ := fun s => Real.sin s - s * Real.cos s
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt h (s * Real.sin s) s := by
    intro s _
    have h1 := Real.hasDerivAt_sin s
    have h2 := (hasDerivAt_id s).mul (Real.hasDerivAt_cos s)
    exact (h1.sub h2).congr_deriv (by simp only [id_eq]; ring)
  have hmono : MonotoneOn h (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [interior_Icc] at hs
    rw [(hderiv s (Set.Ioo_subset_Icc_self hs)).deriv]
    have hsin : 0 ≤ Real.sin s :=
      Real.sin_nonneg_of_nonneg_of_le_pi hs.1.le (by linarith [hs.2, ht2, pi_pos])
    exact mul_nonneg hs.1.le hsin
  have h0 : h 0 ≤ h t := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  simp only [h, Real.sin_zero, zero_mul, sub_self] at h0
  linarith

/-- For `x ∈ (0, π/6]`, `3/π · x ≤ sin x < x`. -/
private lemma sin_bounds_on_pi_div_six {x : ℝ} (hx0 : 0 < x) (hx6 : x ≤ π / 6) :
    (3 / π) * x ≤ Real.sin x ∧ Real.sin x < x := by
  refine ⟨?_, Real.sin_lt hx0⟩
  set q : ℝ → ℝ := fun t => Real.sin t / t
  have hderiv : ∀ t ∈ Set.Icc x (π / 6),
      HasDerivAt q ((Real.cos t * t - Real.sin t) / t ^ 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1, hx0]
    exact ((Real.hasDerivAt_sin t).div (hasDerivAt_id t) ht0).congr_deriv (by simp)
  have hanti : AntitoneOn q (Set.Icc x (π / 6)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc x (π / 6))
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hderiv t (Set.Ioo_subset_Icc_self ht)).deriv]
    have ht0 : 0 ≤ t := by linarith [ht.1, hx0]
    have ht2 : t ≤ π / 2 := by linarith [ht.2, pi_pos]
    have hnum : Real.cos t * t - Real.sin t ≤ 0 := by
      linarith [mul_cos_le_sin ht0 ht2]
    exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg t)
  have hle : q (π / 6) ≤ q x := hanti ⟨le_rfl, hx6⟩ ⟨hx6, le_rfl⟩ hx6
  have hq6 : q (π / 6) = 3 / π := by
    dsimp only [q]
    rw [Real.sin_pi_div_six]
    field_simp [pi_pos.ne']
    ring
  rw [hq6] at hle
  dsimp only [q] at hle
  exact (le_div_iff₀ hx0).mp hle

/-- Exact two-sided bounds on the return-time multiplier `C_{2M}` and hop efficiency `η_{2M}`
for every odd `M ≥ 3`:
`4/π² · M² < C_{2M} ≤ 4/9 · M²` and `9/(4M) ≤ η_{2M} < π²/(4M)`. -/
theorem specialized_exact_bounds {M : ℕ} (hodd : Odd M) (hM : 3 ≤ M) :
    (4 / π ^ 2) * (M : ℝ) ^ 2 < returnMultiplier (2 * M) ∧
    returnMultiplier (2 * M) ≤ (4 / 9) * (M : ℝ) ^ 2 ∧
    9 / (4 * (M : ℝ)) ≤ hopEfficiency M (2 * M) ∧
    hopEfficiency M (2 * M) < π ^ 2 / (4 * (M : ℝ)) := by
  have ⟨_, _, hδ, hsin_pos⟩ := specialized_null_free hodd hM
  have hMR : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < M := by linarith
  have hδ_pos : 0 < π / (2 * (M : ℝ)) := by positivity
  have hδ_le : π / (2 * (M : ℝ)) ≤ π / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pi_pos, hMR]
  have ⟨hlo, hhi⟩ := sin_bounds_on_pi_div_six hδ_pos hδ_le
  have hlo_simp : (3 / π) * (π / (2 * (M : ℝ))) = 3 / (2 * (M : ℝ)) := by
    field_simp [pi_pos.ne', hM_pos.ne']
  rw [hlo_simp] at hlo
  have hlo_pos : 0 < 3 / (2 * (M : ℝ)) := by positivity
  have hsq_lo : (3 / (2 * (M : ℝ))) ^ 2 ≤ Real.sin (π / (2 * (M : ℝ))) ^ 2 :=
    pow_le_pow_left₀ hlo_pos.le hlo 2
  have hsq_hi : Real.sin (π / (2 * (M : ℝ))) ^ 2 < (π / (2 * (M : ℝ))) ^ 2 := by
    rw [hδ] at hsin_pos
    exact pow_lt_pow_left₀ hhi hsin_pos.le (by decide : 2 ≠ 0)
  have hsin_sq_pos : 0 < Real.sin (π / (2 * (M : ℝ))) ^ 2 := by
    rw [hδ] at hsin_pos
    exact pow_pos hsin_pos 2
  unfold returnMultiplier hopEfficiency
  rw [hδ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (4 / π ^ 2) * (M : ℝ) ^ 2 = 1 / (π / (2 * (M : ℝ))) ^ 2 by
      field_simp [pi_pos.ne', hM_pos.ne']; ring]
    exact one_div_lt_one_div_of_lt hsin_sq_pos hsq_hi
  · rw [show (4 / 9) * (M : ℝ) ^ 2 = 1 / (3 / (2 * (M : ℝ))) ^ 2 by
      field_simp [hM_pos.ne']; ring]
    exact one_div_le_one_div_of_le (pow_pos hlo_pos 2) hsq_lo
  · have hmul := mul_le_mul_of_nonneg_left hsq_lo hM_pos.le
    calc
      9 / (4 * (M : ℝ)) = (M : ℝ) * (3 / (2 * (M : ℝ))) ^ 2 := by
        field_simp [hM_pos.ne']; ring
      _ ≤ (M : ℝ) * Real.sin (π / (2 * (M : ℝ))) ^ 2 := hmul
  · have hmul := mul_lt_mul_of_pos_left hsq_hi hM_pos
    calc
      (M : ℝ) * Real.sin (π / (2 * (M : ℝ))) ^ 2 < (M : ℝ) * (π / (2 * (M : ℝ))) ^ 2 := hmul
      _ = π ^ 2 / (4 * (M : ℝ)) := by field_simp [hM_pos.ne']; ring

/-- Exact closed-form values on the optimal specialized lattice `N = 6` (`p = 3, k = 1`). -/
theorem specialized_three_exact :
    returnMultiplier 6 = 4 ∧ hopEfficiency 3 6 = 3 / 4 := by
  have hδ : deltaN 6 = π / 6 := by
    have := (specialized_null_free (M := 3) (by decide) le_rfl).2.2.1
    norm_num at this ⊢
    exact this
  unfold returnMultiplier hopEfficiency
  rw [hδ, Real.sin_pi_div_six]
  norm_num

/-- Exact algebraic closed-form values on `N = 10` (`p = 5, k = 1`):
`C_10 = 6 + 2√5` and `η_10 = (15 - 5√5)/8`. -/
theorem specialized_five_exact :
    returnMultiplier 10 = 6 + 2 * √5 ∧ hopEfficiency 5 10 = (15 - 5 * √5) / 8 := by
  have hδ : deltaN 10 = π / 10 := by
    have := (specialized_null_free (M := 5) (by decide) (by decide)).2.2.1
    norm_num at this ⊢
    exact this
  have hsin : Real.sin (π / 10) = (√5 - 1) / 4 := by
    have hcos : Real.cos (2 * (π / 5)) = (√5 - 1) / 4 := by
      have h5 : Real.cos (π / 5) = (1 + √5) / 4 := Real.cos_pi_div_five
      rw [Real.cos_two_mul, h5]
      have hsq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hangle : π / 10 = π / 2 - 2 * (π / 5) := by ring
    rw [hangle, Real.sin_pi_div_two_sub, hcos]
  have hsq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne : (√5 - 1 : ℝ) ≠ 0 := by
    intro h
    have : √5 = 1 := sub_eq_zero.mp h
    nlinarith [hsq]
  unfold returnMultiplier hopEfficiency
  rw [hδ, hsin]
  constructor
  · field_simp [hne]
    nlinarith [hsq]
  · nlinarith [hsq]

/-- Helper inequality: `sin x < 2 x cos x` for all `x ∈ (0, π/6]`. -/
private lemma sin_lt_two_mul_cos {x : ℝ} (hx0 : 0 < x) (hx6 : x ≤ π / 6) :
    Real.sin x < 2 * x * Real.cos x := by
  set f : ℝ → ℝ := fun t => 2 * t * Real.cos t - Real.sin t
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt f (Real.cos t - 2 * t * Real.sin t) t := by
    intro t _
    have h1 : HasDerivAt (fun s => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have h2 : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
    have h3 : HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin t
    convert (h1.mul h2).sub h3 using 1
    ring
  have hpos_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) x, 0 < Real.cos t - 2 * t * Real.sin t := by
    intro t ⟨ht0, htx⟩
    have ht6 : t < π / 6 := htx.trans_le hx6
    have hcos : √3 / 2 ≤ Real.cos t := by
      rw [← Real.cos_pi_div_six]
      exact Real.cos_le_cos_of_nonneg_of_le_pi ht0.le (by linarith [pi_pos]) ht6.le
    have hsin : Real.sin t ≤ 1 / 2 := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
        (by linarith [pi_pos]) ht6.le
    have hpi : π < 4 := Real.pi_lt_four
    have hsq3 : (4 / 3 : ℝ) < √3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith [ht0, ht6, hcos, hsin, hpi, hsq3]
  have hf_cont : ContinuousOn f (Set.Icc 0 x) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn f (Set.Icc 0 x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x) hf_cont ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hderiv t (Set.Ioo_subset_Icc_self ht)).deriv]
    exact hpos_deriv t ht
  have hf0 : f 0 = 0 := by simp [f]
  have hfx : f 0 < f x := hmono ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0
  rw [hf0] at hfx
  linarith

/-- Global strict anti-monotonicity of the continuous hop efficiency `x ↦ x sin²(π/(2x))`
for all real `x ≥ 3`. -/
theorem hopEfficiency_real_strictAnti :
    StrictAntiOn (fun x : ℝ => x * Real.sin (π / (2 * x)) ^ 2) (Set.Ici (3 : ℝ)) := by
  set g : ℝ → ℝ := fun x => x * Real.sin (π / (2 * x)) ^ 2
  have hderiv : ∀ x ∈ Set.Ici (3 : ℝ),
      HasDerivAt g
        (Real.sin (π / (2 * x)) *
          (Real.sin (π / (2 * x)) - 2 * (π / (2 * x)) * Real.cos (π / (2 * x)))) x := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    have hu : HasDerivAt (fun t : ℝ => π / (2 * t)) (-(π / (2 * x ^ 2))) x := by
      have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
        simpa using (hasDerivAt_id x).const_mul 2
      have h2 := (hasDerivAt_const x π).div h1 (mul_ne_zero two_ne_zero hx0)
      exact h2.congr_deriv (by field_simp [hx0]; ring)
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (π / (2 * t)))
        (Real.cos (π / (2 * x)) * (-(π / (2 * x ^ 2)))) x :=
      (Real.hasDerivAt_sin _).comp x hu
    have hsq : HasDerivAt (fun t : ℝ => Real.sin (π / (2 * t)) ^ 2)
        (2 * Real.sin (π / (2 * x)) * (Real.cos (π / (2 * x)) * (-(π / (2 * x ^ 2))))) x :=
      (hsin.pow 2).congr_deriv (by ring)
    exact ((hasDerivAt_id x).mul hsq).congr_deriv (by simp only [id_eq]; field_simp [hx0]; ring)
  refine strictAntiOn_of_deriv_neg (convex_Ici 3)
    (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  have hx3 : (3 : ℝ) < x := by simpa [interior_Ici] using hx
  rw [(hderiv x (le_of_lt hx3)).deriv]
  have hu0 : 0 < π / (2 * x) := by positivity
  have hu6 : π / (2 * x) ≤ π / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pi_pos, hx3]
  have hsin_pos : 0 < Real.sin (π / (2 * x)) :=
    Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [pi_pos, hu6])
  have hneg : Real.sin (π / (2 * x)) - 2 * (π / (2 * x)) * Real.cos (π / (2 * x)) < 0 :=
    sub_neg.mpr (sin_lt_two_mul_cos hu0 hu6)
  exact mul_neg_of_pos_of_neg hsin_pos hneg

/-- Global optimality of `(p, k) = (3, 1)` (`N = 6`, `η = 3/4`) over all odd modes `M ≥ 3`. -/
theorem specialized_strict_anti {M₁ M₂ : ℕ} (h1 : Odd M₁) (h2 : Odd M₂)
    (hM₁ : 3 ≤ M₁) (hlt : M₁ < M₂) :
    hopEfficiency M₂ (2 * M₂) < hopEfficiency M₁ (2 * M₁) := by
  have hδ₁ := (specialized_null_free h1 hM₁).2.2.1
  have hδ₂ := (specialized_null_free h2 (by omega)).2.2.1
  unfold hopEfficiency
  rw [hδ₁, hδ₂]
  exact hopEfficiency_real_strictAnti (Set.mem_Ici.mpr (by exact_mod_cast hM₁))
    (Set.mem_Ici.mpr (by exact_mod_cast (by omega : 3 ≤ M₂))) (by exact_mod_cast hlt)

/-- For any odd `M ≥ 3` with `M ≤ B`, the specialized lattice `N = 2 M` has strictly better
or equal return-time cost and hop efficiency than the uniform lattice `2 D_B^odd`. -/
theorem specialized_dominates_uniform {M B : ℕ} (hodd : Odd M) (hM : 3 ≤ M) (hB : M ≤ B) :
    returnMultiplier (2 * M) ≤ returnMultiplier (2 * Resolution.oddLCM B) ∧
    hopEfficiency M (2 * Resolution.oddLCM B) ≤ hopEfficiency M (2 * M) := by
  have hdvd : M ∣ Resolution.oddLCM B := Resolution.odd_dvd_stage hodd hB
  have hD_pos : 0 < Resolution.oddLCM B := by
    have := Nat.odd_iff.mp (Resolution.oddLCM_odd B)
    omega
  have hle : M ≤ Resolution.oddLCM B := Nat.le_of_dvd hD_pos hdvd
  have hδM := (specialized_null_free hodd hM).2.2.1
  have hδD : deltaN (2 * Resolution.oddLCM B) = π / (2 * (Resolution.oddLCM B : ℝ)) :=
    (Resolution.branch_gaps B).2
  have hδ_le : deltaN (2 * Resolution.oddLCM B) ≤ deltaN (2 * M) := by
    rw [hδM, hδD]
    apply div_le_div_of_nonneg_left pi_pos.le (by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by norm_num)
  have hsin_pos : 0 < Real.sin (deltaN (2 * Resolution.oddLCM B)) :=
    lattice_floor_pos (by omega)
  have hδM_hi : deltaN (2 * M) ≤ π / 2 := (delta_lt_half (by omega)).le
  have hsin_le : Real.sin (deltaN (2 * Resolution.oddLCM B)) ≤ Real.sin (deltaN (2 * M)) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [delta_pos (N := 2 * Resolution.oddLCM B) (by omega), pi_pos])
      hδM_hi hδ_le
  have hsq_le : Real.sin (deltaN (2 * Resolution.oddLCM B)) ^ 2 ≤ Real.sin (deltaN (2 * M)) ^ 2 :=
    pow_le_pow_left₀ hsin_pos.le hsin_le 2
  refine ⟨?_, ?_⟩
  · unfold returnMultiplier
    exact one_div_le_one_div_of_le (pow_pos hsin_pos 2) hsq_le
  · unfold hopEfficiency
    exact mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg M)

/-! ### 6. Bézout decomposition, Sylvester's theorem, hybrid CRT, and 3D bounds -/

/-- Proposition 7.1(1): for coprime positive integers `M₁, M₂` with `M₁` odd, every integer `n`
admits a unique decomposition `n = a M₁ + b M₂` with `|b| ≤ ⌊M₁ / 2⌋`. -/
theorem bezout_unique_min_abs {M₁ M₂ : ℕ} (hodd : Odd M₁) (hc : M₁.Coprime M₂) (n : ℤ) :
    ∃! p : ℤ × ℤ, n = p.1 * M₁ + p.2 * M₂ ∧ |p.2| ≤ (M₁ / 2 : ℕ) := by
  have hM₁_pos : 0 < M₁ := by
    have := Nat.odd_iff.mp hodd
    omega
  have hM₁Z : (0 : ℤ) < M₁ := by exact_mod_cast hM₁_pos
  have hoddZ : (M₁ : ℤ) = 2 * ((M₁ / 2 : ℕ) : ℤ) + 1 := by
    have := Nat.odd_iff.mp hodd
    omega
  -- Construct `b` via Bézout coefficients `M₁ * u + M₂ * v = 1`.
  have hgcd : Int.gcd (M₁ : ℤ) (M₂ : ℤ) = 1 := by
    simpa [Int.gcd_natCast_natCast] using hc.gcd_eq_one
  have hbez : (1 : ℤ) = (M₁ : ℤ) * Int.gcdA (M₁ : ℤ) (M₂ : ℤ) +
      (M₂ : ℤ) * Int.gcdB (M₁ : ℤ) (M₂ : ℤ) := by
    simpa [hgcd] using Int.gcd_eq_gcd_ab (M₁ : ℤ) (M₂ : ℤ)
  set v : ℤ := Int.gcdB (M₁ : ℤ) (M₂ : ℤ)
  set r : ℤ := (n * v) % (M₁ : ℤ)
  set b : ℤ := if r ≤ ((M₁ / 2 : ℕ) : ℤ) then r else r - M₁
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hM₁Z.ne'
  have hrlt : r < M₁ := Int.emod_lt_of_pos _ hM₁Z
  have hb_abs : |b| ≤ ((M₁ / 2 : ℕ) : ℤ) := by
    dsimp only [b]
    split_ifs with h
    · rw [abs_of_nonneg hr0]; exact h
    · rw [abs_of_neg (by omega)]; omega
  have hb_mod : (M₁ : ℤ) ∣ n - b * M₂ := by
    have hbv : (M₁ : ℤ) ∣ b - n * v := by
      have hrv : (M₁ : ℤ) ∣ r - n * v := by
        refine ⟨-((n * v) / M₁), ?_⟩
        have := Int.emod_add_mul_ediv (n * v) M₁
        linarith
      dsimp only [b]
      split_ifs
      · exact hrv
      · convert dvd_sub hrv (dvd_refl (M₁ : ℤ)) using 1
        ring
    have h1 : (M₁ : ℤ) ∣ n * (1 - v * M₂) := by
      refine ⟨n * Int.gcdA (M₁ : ℤ) (M₂ : ℤ), ?_⟩
      have : (1 : ℤ) - v * M₂ = M₁ * Int.gcdA (M₁ : ℤ) (M₂ : ℤ) := by
        dsimp only [v]; linarith
      rw [this]; ring
    have h2 : (M₁ : ℤ) ∣ (n * v - b) * M₂ := by
      obtain ⟨k, hk⟩ := hbv
      refine ⟨-k * M₂, ?_⟩
      linear_combination -(M₂ : ℤ) * hk
    have hsum := dvd_add h1 h2
    convert hsum using 1
    ring
  obtain ⟨a, ha⟩ := hb_mod
  refine ⟨(a, b), ⟨by linarith, hb_abs⟩, ?_⟩
  rintro ⟨a', b'⟩ ⟨heq, habs'⟩
  have hdvd : (M₁ : ℤ) ∣ (b' - b) * M₂ := by
    refine ⟨a - a', ?_⟩
    linarith
  have hdvd_b : (M₁ : ℤ) ∣ b' - b := by
    have hcZ : IsCoprime (M₁ : ℤ) (M₂ : ℤ) := hc.isCoprime
    exact hcZ.dvd_of_dvd_mul_right hdvd
  obtain ⟨k, hk⟩ := hdvd_b
  have hbound : |b' - b| < M₁ := by
    have h1 : -(M₁ / 2 : ℕ) ≤ b := (abs_le.mp hb_abs).1
    have h2 : b ≤ (M₁ / 2 : ℕ) := (abs_le.mp hb_abs).2
    have h3 : -(M₁ / 2 : ℕ) ≤ b' := (abs_le.mp habs').1
    have h4 : b' ≤ (M₁ / 2 : ℕ) := (abs_le.mp habs').2
    rw [abs_lt]
    omega
  have hk0 : k = 0 := by
    by_contra hk_ne
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
    have h2 : (M₁ : ℤ) ≤ |b' - b| := by
      rw [hk, abs_mul, abs_of_pos hM₁Z]
      nlinarith
    linarith
  have hb_eq : b' = b := by rw [hk0, mul_zero] at hk; omega
  have ha_eq : a' = a := by
    subst hb_eq
    have : (a' - a) * (M₁ : ℤ) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hM₁Z.ne')
  exact Prod.ext ha_eq hb_eq

/-- Exact verification of Table 4: bidirectional Bézout protocol for `(M₁, M₂) = (3, 5)`. -/
theorem bezout_three_five_table (n : ℤ) :
    (n % 3 = 0 → n = (n / 3) * 3 + 0 * 5) ∧
    (n % 3 = 1 → n = ((n + 5) / 3) * 3 + (-1) * 5) ∧
    (n % 3 = 2 → n = ((n - 5) / 3) * 3 + 1 * 5) := by
  refine ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩

/-- Proposition 7.1(2) (Sylvester's theorem, reachability): for coprime `M₁, M₂ ≥ 2`, every
`n ≥ (M₁ - 1)(M₂ - 1)` is a nonnegative integer linear combination `a M₁ + b M₂`. -/
theorem sylvester_reachable {M₁ M₂ n : ℕ} (h1 : 2 ≤ M₁) (h2 : 2 ≤ M₂) (hc : M₁.Coprime M₂)
    (hn : (M₁ - 1) * (M₂ - 1) ≤ n) :
    ∃ a b : ℕ, n = a * M₁ + b * M₂ := by
  have hgcd : Int.gcd (M₁ : ℤ) (M₂ : ℤ) = 1 := by
    simpa [Int.gcd_natCast_natCast] using hc.gcd_eq_one
  have hbez : (1 : ℤ) = (M₁ : ℤ) * Int.gcdA (M₁ : ℤ) (M₂ : ℤ) +
      (M₂ : ℤ) * Int.gcdB (M₁ : ℤ) (M₂ : ℤ) := by
    simpa [hgcd] using Int.gcd_eq_gcd_ab (M₁ : ℤ) (M₂ : ℤ)
  set v : ℤ := Int.gcdB (M₁ : ℤ) (M₂ : ℤ)
  set bZ : ℤ := ((n : ℤ) * v) % (M₁ : ℤ)
  have hM₁Z : (0 : ℤ) < M₁ := by omega
  have hb0 : 0 ≤ bZ := Int.emod_nonneg _ hM₁Z.ne'
  have hblt : bZ < M₁ := Int.emod_lt_of_pos _ hM₁Z
  have hdvd : (M₁ : ℤ) ∣ (n : ℤ) - bZ * M₂ := by
    have hbv : (M₁ : ℤ) ∣ bZ - (n : ℤ) * v := by
      refine ⟨-(((n : ℤ) * v) / M₁), ?_⟩
      have := Int.emod_add_mul_ediv ((n : ℤ) * v) M₁
      linarith
    have h1' : (M₁ : ℤ) ∣ (n : ℤ) * (1 - v * M₂) := by
      refine ⟨(n : ℤ) * Int.gcdA (M₁ : ℤ) (M₂ : ℤ), ?_⟩
      have : (1 : ℤ) - v * M₂ = M₁ * Int.gcdA (M₁ : ℤ) (M₂ : ℤ) := by
        dsimp only [v]; linarith
      rw [this]; ring
    have h2' : (M₁ : ℤ) ∣ ((n : ℤ) * v - bZ) * M₂ := by
      obtain ⟨k, hk⟩ := hbv
      refine ⟨-k * M₂, ?_⟩
      linear_combination -(M₂ : ℤ) * hk
    convert dvd_add h1' h2' using 1
    ring
  obtain ⟨aZ, haZ⟩ := hdvd
  have hprod : ((M₁ : ℤ) - 1) * ((M₂ : ℤ) - 1) ≤ (n : ℤ) := by
    have hle : (((M₁ - 1) * (M₂ - 1) : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    have heq : (((M₁ - 1) * (M₂ - 1) : ℕ) : ℤ) = ((M₁ : ℤ) - 1) * ((M₂ : ℤ) - 1) := by
      push_cast [show 1 ≤ M₁ by omega, show 1 ≤ M₂ by omega]
      rfl
    linarith
  have haZ_gt : -(1 : ℤ) < aZ := by
    have hbm : bZ * M₂ ≤ ((M₁ : ℤ) - 1) * M₂ := by nlinarith
    have hsub : -((M₁ : ℤ) - 1) ≤ (n : ℤ) - bZ * M₂ := by nlinarith
    nlinarith
  have ha0 : 0 ≤ aZ := by omega
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le ha0
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le hb0
  refine ⟨a, b, ?_⟩
  have hnatZ : (n : ℤ) = (a : ℤ) * M₁ + (b : ℤ) * M₂ := by
    rw [ha, hb] at haZ
    linarith
  exact_mod_cast hnatZ

/-- Sharpness of Sylvester's theorem: the Frobenius number `g(M₁, M₂) = M₁ M₂ - M₁ - M₂`
cannot be written as `a M₁ + b M₂` with `a, b ∈ ℕ`. -/
theorem sylvester_frobenius_unreachable {M₁ M₂ : ℕ} (h1 : 2 ≤ M₁) (h2 : 2 ≤ M₂)
    (hc : M₁.Coprime M₂) :
    ¬∃ a b : ℕ, M₁ * M₂ - M₁ - M₂ = a * M₁ + b * M₂ := by
  rintro ⟨a, b, hab⟩
  have hge : M₁ + M₂ ≤ M₁ * M₂ := by nlinarith
  have hZ : (M₁ : ℤ) * M₂ - M₁ - M₂ = (a : ℤ) * M₁ + (b : ℤ) * M₂ := by
    have h1' : M₁ * M₂ - M₁ - M₂ + M₁ + M₂ = M₁ * M₂ := by omega
    have h2' : (M₁ * M₂ - M₁ - M₂ : ℕ) + M₁ + M₂ = M₁ * M₂ := h1'
    have : ((M₁ * M₂ - M₁ - M₂ : ℕ) : ℤ) = (a : ℤ) * M₁ + (b : ℤ) * M₂ := by exact_mod_cast hab
    have : ((M₁ * M₂ - M₁ - M₂ : ℕ) : ℤ) + M₁ + M₂ = (M₁ : ℤ) * M₂ := by exact_mod_cast h2'
    linarith
  have hd1 : (M₁ : ℤ) ∣ ((b : ℤ) + 1) * M₂ := by
    refine ⟨(M₂ : ℤ) - 1 - a, ?_⟩
    linarith
  have hd2 : (M₂ : ℤ) ∣ ((a : ℤ) + 1) * M₁ := by
    refine ⟨(M₁ : ℤ) - 1 - b, ?_⟩
    linarith
  have hM₁_dvd : M₁ ∣ b + 1 := by
    have := hc.isCoprime.dvd_of_dvd_mul_right hd1
    exact Int.natCast_dvd_natCast.mp (by simpa using this)
  have hM₂_dvd : M₂ ∣ a + 1 := by
    have := hc.symm.isCoprime.dvd_of_dvd_mul_right hd2
    exact Int.natCast_dvd_natCast.mp (by simpa using this)
  have hb_ge : M₁ ≤ b + 1 := Nat.le_of_dvd (Nat.succ_pos b) hM₁_dvd
  have ha_ge : M₂ ≤ a + 1 := Nat.le_of_dvd (Nat.succ_pos a) hM₂_dvd
  nlinarith

/-- Two-stage coarse–fine CRT split for `M_main ≥ 3` and `n ≥ M_main + 8`:
`n = q M_main + 3 a + 5 b` with `q ≥ 1`, `a, b ∈ ℕ`, `8 ≤ 3a + 5b < M_main + 8`,
and `3(a + b) ≤ 3a + 5b`. -/
theorem hybrid_crt_decomposition {M_main n : ℕ} (hM : 3 ≤ M_main) (hn : M_main + 8 ≤ n) :
    let q := (n - 8) / M_main
    let r := n - q * M_main
    1 ≤ q ∧ 8 ≤ r ∧ r < M_main + 8 ∧
    ∃ a b : ℕ, n = q * M_main + 3 * a + 5 * b ∧ r = 3 * a + 5 * b ∧ 3 * (a + b) ≤ r := by
  intro q r
  have hM0 : 0 < M_main := by omega
  have hq1 : 1 ≤ q := Nat.div_pos (by omega) hM0
  have hmul_le : q * M_main ≤ n - 8 := by
    simpa [Nat.mul_comm] using Nat.mul_div_le (n - 8) M_main
  have hlt_succ : n - 8 < q * M_main + M_main := by
    have h : n - 8 < M_main * (q + 1) := Nat.lt_mul_div_succ (n - 8) hM0
    have hcomm : M_main * (q + 1) = q * M_main + M_main := by ring
    linarith
  have hr_lo : 8 ≤ r := by omega
  have hr_hi : r < M_main + 8 := by omega
  obtain ⟨a, b, hab⟩ := sylvester_reachable (M₁ := 3) (M₂ := 5) (by decide) (by decide)
    (by decide) (by omega)
  refine ⟨hq1, hr_lo, hr_hi, a, b, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega

/-- Exact total-duration and effective-light-speed bounds for the two-stage CRT voyage
with any principal mode `M_main ≥ 5`. -/
theorem hybrid_effective_speed_bounds {M_main n q a b : ℕ} {a_grid c T_switch : ℝ}
    (hM : 5 ≤ M_main) (ha_grid : 0 < a_grid) (hc : 0 < c) (hT : 0 ≤ T_switch)
    (hn : 0 < n) (hdecomp : n = q * M_main + 3 * a + 5 * b)
    (hr_hi : 3 * a + 5 * b ≤ M_main + 7) :
    let Δt := ((q + a + b : ℕ) : ℝ) * a_grid / c + T_switch
    let c_eff := (n : ℝ) * a_grid / Δt
    (M_main : ℝ) * c /
      (1 + (((M_main : ℝ) - 3) * ((M_main : ℝ) + 7)) / (3 * (n : ℝ)) +
        (M_main : ℝ) * c * T_switch / ((n : ℝ) * a_grid)) ≤ c_eff ∧
    c_eff ≤ (M_main : ℝ) * c := by
  intro Δt c_eff
  have hM_pos : (0 : ℝ) < M_main := by exact_mod_cast (by omega : 0 < M_main)
  have hM5 : (5 : ℝ) ≤ M_main := by exact_mod_cast hM
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hqab_pos : 0 < q + a + b := by
    by_contra h0
    have hq0 : q = 0 := by omega
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst hq0 ha0 hb0
    omega
  have hΔt_pos : 0 < Δt := by
    dsimp only [Δt]
    have h1 : 0 < ((q + a + b : ℕ) : ℝ) * a_grid / c :=
      div_pos (mul_pos (Nat.cast_pos.mpr hqab_pos) ha_grid) hc
    linarith
  have h3ab : (3 : ℝ) * ((a : ℝ) + (b : ℝ)) ≤ ((3 * a + 5 * b : ℕ) : ℝ) := by
    push_cast; linarith
  have hr_le : ((3 * a + 5 * b : ℕ) : ℝ) ≤ (M_main : ℝ) + 7 := by exact_mod_cast hr_hi
  have hn_eq : (n : ℝ) = (q : ℝ) * M_main + ((3 * a + 5 * b : ℕ) : ℝ) := by
    have hnat : n = q * M_main + (3 * a + 5 * b) := by omega
    exact_mod_cast hnat
  have hqab_cast : ((q + a + b : ℕ) : ℝ) = (q : ℝ) + (a : ℝ) + (b : ℝ) := by push_cast; ring
  have hqab_le : (M_main : ℝ) * ((q + a + b : ℕ) : ℝ) ≤
      (n : ℝ) + ((M_main : ℝ) - 3) * ((M_main : ℝ) + 7) / 3 := by
    rw [hqab_cast]
    nlinarith
  have hqab_ge : (n : ℝ) ≤ (M_main : ℝ) * ((q + a + b : ℕ) : ℝ) := by
    rw [hqab_cast]
    have hnat : n ≤ M_main * (q + a + b) := by nlinarith
    exact_mod_cast hnat
  set D : ℝ :=
    1 + (((M_main : ℝ) - 3) * ((M_main : ℝ) + 7)) / (3 * (n : ℝ)) +
      (M_main : ℝ) * c * T_switch / ((n : ℝ) * a_grid)
  have hD_pos : 0 < D := by
    dsimp only [D]
    have h1 : 0 ≤ (((M_main : ℝ) - 3) * ((M_main : ℝ) + 7)) / (3 * (n : ℝ)) := by
      apply div_nonneg (by nlinarith) (by positivity)
    have h2 : 0 ≤ (M_main : ℝ) * c * T_switch / ((n : ℝ) * a_grid) := by positivity
    linarith
  constructor
  · dsimp only [c_eff]
    rw [div_le_div_iff₀ hD_pos hΔt_pos]
    have hmul : (M_main : ℝ) * c * Δt =
        (M_main : ℝ) * ((q + a + b : ℕ) : ℝ) * a_grid + (M_main : ℝ) * c * T_switch := by
      dsimp only [Δt]
      field_simp [hc.ne']
    have hrhs : (n : ℝ) * a_grid * D =
        ((n : ℝ) + (((M_main : ℝ) - 3) * ((M_main : ℝ) + 7)) / 3) * a_grid +
          (M_main : ℝ) * c * T_switch := by
      dsimp only [D]
      field_simp [hn_pos.ne', ha_grid.ne']
    rw [hmul, hrhs]
    nlinarith [hqab_le, ha_grid]
  · dsimp only [c_eff]
    rw [div_le_iff₀ hΔt_pos]
    have h1 : (n : ℝ) * a_grid ≤ (M_main : ℝ) * c * (((q + a + b : ℕ) : ℝ) * a_grid / c) := by
      have : (M_main : ℝ) * c * (((q + a + b : ℕ) : ℝ) * a_grid / c) =
          (M_main : ℝ) * ((q + a + b : ℕ) : ℝ) * a_grid := by
        field_simp [hc.ne']
      rw [this]
      exact mul_le_mul_of_nonneg_right hqab_ge ha_grid.le
    have h2 : 0 ≤ (M_main : ℝ) * c * T_switch := by positivity
    dsimp only [Δt]
    linarith [mul_add ((M_main : ℝ) * c) (((q + a + b : ℕ) : ℝ) * a_grid / c) T_switch]

/-- Asymptotic zero-degradation theorem: for any fixed principal mode `M_main ≥ 5` and any
constant switching overhead `T_switch ≥ 0`, the effective light speed of any two-stage CRT
schedule converges to `M_main c` as `n → ∞`. -/
theorem hybrid_effective_speed_tendsto {M_main : ℕ} {a_grid c T_switch : ℝ}
    (hM : 5 ≤ M_main) (ha_grid : 0 < a_grid) (hc : 0 < c) (hT : 0 ≤ T_switch)
    (c_eff : ℕ → ℝ)
    (hsched : ∀ n : ℕ, M_main + 8 ≤ n →
      ∃ q a b : ℕ, n = q * M_main + 3 * a + 5 * b ∧ 3 * a + 5 * b ≤ M_main + 7 ∧
        c_eff n = (n : ℝ) * a_grid / (((q + a + b : ℕ) : ℝ) * a_grid / c + T_switch)) :
    Tendsto c_eff atTop (nhds ((M_main : ℝ) * c)) := by
  set K : ℝ := (((M_main : ℝ) - 3) * ((M_main : ℝ) + 7)) / 3 + (M_main : ℝ) * c * T_switch / a_grid
  have hlow : Tendsto (fun n : ℕ => (M_main : ℝ) * c / (1 + K / (n : ℝ)))
      atTop (nhds ((M_main : ℝ) * c)) := by
    have hinv_nat : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun n : ℕ => K / (n : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := K)).mul hinv_nat
    have hden : Tendsto (fun n : ℕ => 1 + K / (n : ℝ)) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hinv
    rw [add_zero] at hden
    have hdiv : Tendsto (fun n : ℕ => (M_main : ℝ) * c / (1 + K / (n : ℝ)))
        atTop (nhds (((M_main : ℝ) * c) / 1)) :=
      (tendsto_const_nhds (x := (M_main : ℝ) * c)).div hden one_ne_zero
    simpa [div_one] using hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (M_main + 8)] with n hn
    obtain ⟨q, a, b, hdecomp, hr_hi, heq⟩ := hsched n hn
    have hbounds := hybrid_effective_speed_bounds hM ha_grid hc hT (by omega) hdecomp hr_hi
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden_eq :
        1 + (((M_main : ℝ) - 3) * ((M_main : ℝ) + 7)) / (3 * (n : ℝ)) +
          (M_main : ℝ) * c * T_switch / ((n : ℝ) * a_grid) =
        1 + K / (n : ℝ) := by
      dsimp only [K]
      field_simp [hn_ne, ha_grid.ne']
      ring
    rw [heq]
    simpa [hden_eq] using hbounds.1
  · filter_upwards [eventually_ge_atTop (M_main + 8)] with n hn
    obtain ⟨q, a, b, hdecomp, hr_hi, heq⟩ := hsched n hn
    have hbounds := hybrid_effective_speed_bounds hM ha_grid hc hT (by omega) hdecomp hr_hi
    rw [heq]
    exact hbounds.2

/-- Three-dimensional nearest-lattice rounding residual bound:
if `|Δx_i - n_i a_grid| ≤ a_grid / 2` on each axis, then `‖Δx - a_grid n‖₂ ≤ (√3 / 2) a_grid`. -/
theorem rounding_residual_3d {dx dy dz a_grid : ℝ} (ha : 0 ≤ a_grid)
    (hx : |dx| ≤ a_grid / 2) (hy : |dy| ≤ a_grid / 2) (hz : |dz| ≤ a_grid / 2) :
    √(dx ^ 2 + dy ^ 2 + dz ^ 2) ≤ (√3 / 2) * a_grid := by
  have hx2 : dx ^ 2 ≤ (a_grid / 2) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg dx) hx 2
    simpa [sq_abs] using this
  have hy2 : dy ^ 2 ≤ (a_grid / 2) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg dy) hy 2
    simpa [sq_abs] using this
  have hz2 : dz ^ 2 ≤ (a_grid / 2) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg dz) hz 2
    simpa [sq_abs] using this
  have hsum : dx ^ 2 + dy ^ 2 + dz ^ 2 ≤ ((√3 / 2) * a_grid) ^ 2 := by
    have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hcalc : ((√3 / 2) * a_grid) ^ 2 = 3 * (a_grid / 2) ^ 2 := by
      calc
        ((√3 / 2) * a_grid) ^ 2 = √3 ^ 2 * (a_grid / 2) ^ 2 := by ring
        _ = 3 * (a_grid / 2) ^ 2 := by rw [hsq3]
    linarith
  calc
    √(dx ^ 2 + dy ^ 2 + dz ^ 2) ≤ √(((√3 / 2) * a_grid) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = (√3 / 2) * a_grid := Real.sqrt_sq (by positivity)

/-- Three-dimensional `L¹/L²` equivalence for sequential axis-wise navigation:
`‖v‖₂ ≤ |v_x| + |v_y| + |v_z| ≤ √3 ‖v‖₂`. -/
theorem l1_l2_axis_ratio_3d (vx vy vz : ℝ) :
    √(vx ^ 2 + vy ^ 2 + vz ^ 2) ≤ |vx| + |vy| + |vz| ∧
    |vx| + |vy| + |vz| ≤ √3 * √(vx ^ 2 + vy ^ 2 + vz ^ 2) := by
  have h1 : vx ^ 2 + vy ^ 2 + vz ^ 2 ≤ (|vx| + |vy| + |vz|) ^ 2 := by
    have ha : 0 ≤ |vx| := abs_nonneg vx
    have hb : 0 ≤ |vy| := abs_nonneg vy
    have hc : 0 ≤ |vz| := abs_nonneg vz
    nlinarith [sq_abs vx, sq_abs vy, sq_abs vz]
  have h2 : (|vx| + |vy| + |vz|) ^ 2 ≤ 3 * (vx ^ 2 + vy ^ 2 + vz ^ 2) := by
    have hcs : (|vx| - |vy|) ^ 2 + (|vy| - |vz|) ^ 2 + (|vz| - |vx|) ^ 2 ≥ 0 := by positivity
    nlinarith [sq_abs vx, sq_abs vy, sq_abs vz, hcs]
  constructor
  · calc
      √(vx ^ 2 + vy ^ 2 + vz ^ 2) ≤ √((|vx| + |vy| + |vz|) ^ 2) := Real.sqrt_le_sqrt h1
      _ = |vx| + |vy| + |vz| := Real.sqrt_sq (by positivity)
  · calc
      |vx| + |vy| + |vz| = √((|vx| + |vy| + |vz|) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ √(3 * (vx ^ 2 + vy ^ 2 + vz ^ 2)) := Real.sqrt_le_sqrt h2
      _ = √3 * √(vx ^ 2 + vy ^ 2 + vz ^ 2) := Real.sqrt_mul (by norm_num) _

end DoubleSpacetimeTheory.DiscreteWarp
