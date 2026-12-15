import DoubleSpacetimeTheory.Discrete.Fourier
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Finite Weyl pair as matrices on the discrete dual circle

Shift `S_s` and clock `M_r` act on `ℂ[ℤ/Nℤ]` by
`(S_s f)(j) = f(j - s)` and `(M_r f)(j) = χ_r(j) f(j)`.
Their matrices satisfy the Weyl relation `M_r S_s = χ_r(s) S_s M_r` of
`dualCircle_weyl`, are Hilbert–Schmidt orthonormal, and therefore form a basis of
`End(ℂ^N) ≅ M_N(ℂ)`.
-/

namespace DoubleSpacetimeTheory

open DualFourier Complex Finset Matrix
open scoped BigOperators Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

variable {N : ℕ} [NeZero N]

/-- Matrix of the dual-circle shift `(S_s f)(j) = f(j - s)`. -/
def dualCircleShiftMatrix (s : ZMod N) : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun j k => if k = j - s then 1 else 0

/-- Matrix of the dual-circle clock `(M_r f)(j) = χ_r(j) f(j)`. -/
def dualCircleClockMatrix (r : ZMod N) : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun j k => if j = k then dualCircleChar r j else 0

/-- Finite Weyl operator `W(r, s) = M_r S_s`. -/
def dualCircleWeylMatrix (r s : ZMod N) : Matrix (ZMod N) (ZMod N) ℂ :=
  dualCircleClockMatrix r * dualCircleShiftMatrix s

lemma dualCircleShiftMatrix_apply (s j k : ZMod N) :
    dualCircleShiftMatrix s j k = if k = j - s then 1 else 0 := by
  simp [dualCircleShiftMatrix]

lemma dualCircleClockMatrix_apply (r j k : ZMod N) :
    dualCircleClockMatrix r j k = if j = k then dualCircleChar r j else 0 := by
  simp [dualCircleClockMatrix]

lemma dualCircleWeylMatrix_apply (r s j k : ZMod N) :
    dualCircleWeylMatrix r s j k = if k = j - s then dualCircleChar r j else 0 := by
  rw [dualCircleWeylMatrix, Matrix.mul_apply]
  simp only [dualCircleClockMatrix_apply, dualCircleShiftMatrix_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro t _ ht
    simp [show j ≠ t from ht.symm]
  · intro h
    exact (h (mem_univ _)).elim

lemma dualCircleChar_conj_mul (k j : ZMod N) :
    star (dualCircleChar k j) * dualCircleChar k j = 1 := by
  have hnorm : ‖dualCircleChar k j‖ ^ 2 = 1 := by
    rw [norm_dualCircleChar, one_pow]
  rw [star_def, ← normSq_eq_conj_mul_self, normSq_eq_norm_sq]
  exact_mod_cast hnorm

lemma dualCircleChar_sub (k j s : ZMod N) :
    dualCircleChar k (j - s) = dualCircleChar k j * star (dualCircleChar k s) := by
  have hadd := dualCircleChar_add_right k (j - s) s
  rw [sub_add_cancel] at hadd
  calc
    dualCircleChar k (j - s)
        = dualCircleChar k (j - s) * (star (dualCircleChar k s) * dualCircleChar k s) := by
          rw [dualCircleChar_conj_mul, mul_one]
    _ = (dualCircleChar k (j - s) * dualCircleChar k s) * star (dualCircleChar k s) := by
          ring
    _ = dualCircleChar k j * star (dualCircleChar k s) := by
          rw [hadd]

/-- The matrix of `S_s` implements `dualCircleShift`. -/
theorem dualCircleShiftMatrix_mulVec (s : ZMod N) (f : ZMod N → ℂ) :
    dualCircleShiftMatrix s *ᵥ f = dualCircleShift s f := by
  ext j
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [dualCircleShiftMatrix_apply, dualCircleShift]
  rw [Finset.sum_eq_single (j - s)]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact (h (mem_univ _)).elim

/-- The matrix of `M_r` implements `dualCircleClock`. -/
theorem dualCircleClockMatrix_mulVec (r : ZMod N) (f : ZMod N → ℂ) :
    dualCircleClockMatrix r *ᵥ f = dualCircleClock r f := by
  ext j
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [dualCircleClockMatrix_apply, dualCircleClock]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [show j ≠ k from hk.symm]
  · intro h
    exact (h (mem_univ _)).elim

/-- `W(r, s)` implements the composed operator `M_r ∘ S_s`. -/
theorem dualCircleWeylMatrix_mulVec (r s : ZMod N) (f : ZMod N → ℂ) :
    dualCircleWeylMatrix r s *ᵥ f = dualCircleClock r (dualCircleShift s f) := by
  rw [dualCircleWeylMatrix, ← Matrix.mulVec_mulVec, dualCircleShiftMatrix_mulVec,
    dualCircleClockMatrix_mulVec]

lemma dualCircle_shift_clock_apply (s r j k : ZMod N) :
    (dualCircleShiftMatrix s * dualCircleClockMatrix r) j k =
      if k = j - s then dualCircleChar r (j - s) else 0 := by
  rw [Matrix.mul_apply]
  simp only [dualCircleShiftMatrix_apply, dualCircleClockMatrix_apply]
  rw [Finset.sum_eq_single (j - s)]
  · rw [ite_eq_left rfl, one_mul]
    by_cases hk : k = j - s
    · rw [hk, ite_eq_left rfl]
    · rw [ite_eq_right (Ne.symm hk), ite_eq_right hk]
  · intro t _ ht
    rw [ite_eq_right ht, zero_mul]
  · intro h
    exact (h (mem_univ _)).elim

/-- Matrix form of `dualCircle_weyl`: `M_r S_s = χ_r(s) S_s M_r`. -/
theorem dualCircle_weyl_matrix (r s : ZMod N) :
    dualCircleClockMatrix r * dualCircleShiftMatrix s =
      dualCircleChar r s • (dualCircleShiftMatrix s * dualCircleClockMatrix r) := by
  ext j k
  have hL : (dualCircleClockMatrix r * dualCircleShiftMatrix s) j k =
      if k = j - s then dualCircleChar r j else 0 :=
    dualCircleWeylMatrix_apply r s j k
  rw [hL, Matrix.smul_apply, smul_eq_mul, dualCircle_shift_clock_apply]
  by_cases hk : k = j - s
  · rw [ite_eq_left hk, ite_eq_left hk]
    have hadd := dualCircleChar_add_right r (j - s) s
    rw [sub_add_cancel] at hadd
    rw [mul_comm (dualCircleChar r (j - s))] at hadd
    exact hadd
  · rw [ite_eq_right hk, ite_eq_right hk, mul_zero]

/-- Weyl cocycle consistent with `dualCircle_weyl_matrix`:
`W(r₁, s₁) W(r₂, s₂) = star(χ_{r₂}(s₁)) W(r₁ + r₂, s₁ + s₂)`. -/
theorem dualCircleWeylMatrix_mul (r₁ s₁ r₂ s₂ : ZMod N) :
    dualCircleWeylMatrix r₁ s₁ * dualCircleWeylMatrix r₂ s₂ =
      star (dualCircleChar r₂ s₁) • dualCircleWeylMatrix (r₁ + r₂) (s₁ + s₂) := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.smul_apply, dualCircleWeylMatrix_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (j - s₁)]
  · rw [ite_eq_left rfl]
    have hidx : (j - s₁) - s₂ = j - (s₁ + s₂) := by ring
    by_cases hk : k = (j - s₁) - s₂
    · rw [ite_eq_left hk, ite_eq_left (hk.trans hidx)]
      rw [dualCircleChar_sub r₂ j s₁, dualCircleChar_add_left]
      ring
    · rw [ite_eq_right hk, ite_eq_right (by rwa [← hidx])]
      ring
  · intro t _ ht
    rw [ite_eq_right ht, zero_mul]
  · intro h
    exact (h (mem_univ _)).elim

lemma dualCircleShiftMatrix_mul (a b : ZMod N) :
    dualCircleShiftMatrix a * dualCircleShiftMatrix b = dualCircleShiftMatrix (a + b) := by
  ext j k
  simp only [Matrix.mul_apply, dualCircleShiftMatrix_apply]
  rw [Finset.sum_eq_single (j - a)]
  · rw [ite_eq_left rfl, one_mul]
    have hsub : (j - a) - b = j - (a + b) := by ring
    by_cases hk : k = (j - a) - b
    · rw [ite_eq_left hk, ite_eq_left (hk.trans hsub)]
    · rw [ite_eq_right hk, ite_eq_right (by rwa [← hsub])]
  · intro t _ ht
    rw [ite_eq_right ht, zero_mul]
  · intro h
    exact (h (mem_univ _)).elim

lemma dualCircleClockMatrix_mul (a b : ZMod N) :
    dualCircleClockMatrix a * dualCircleClockMatrix b = dualCircleClockMatrix (a + b) := by
  ext j k
  simp only [Matrix.mul_apply, dualCircleClockMatrix_apply]
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left rfl]
    by_cases hjk : j = k
    · rw [hjk, ite_eq_left rfl, ite_eq_left rfl, dualCircleChar_add_left]
    · rw [ite_eq_right hjk, ite_eq_right hjk, mul_zero]
  · intro t _ ht
    rw [ite_eq_right (Ne.symm ht), zero_mul]
  · intro h
    exact (h (mem_univ _)).elim

lemma dualCircleShiftMatrix_zero : dualCircleShiftMatrix (0 : ZMod N) = 1 := by
  ext j k
  simp only [dualCircleShiftMatrix, Matrix.of_apply, sub_zero, Matrix.one_apply]
  by_cases hjk : j = k
  · simp [hjk]
  · simp [hjk, Ne.symm hjk]

lemma dualCircleClockMatrix_zero : dualCircleClockMatrix (0 : ZMod N) = 1 := by
  ext j k
  by_cases h : j = k
  · subst h
    simp [dualCircleClockMatrix, dualCircleChar_zero_left]
  · simp [dualCircleClockMatrix, h]

theorem dualCircleShiftMatrix_pow (n : ℕ) :
    dualCircleShiftMatrix (1 : ZMod N) ^ n = dualCircleShiftMatrix (n : ZMod N) := by
  induction n with
  | zero =>
      simp [pow_zero, Nat.cast_zero, dualCircleShiftMatrix_zero]
  | succ n ih =>
      rw [pow_succ, ih, dualCircleShiftMatrix_mul]
      congr 1
      exact (Nat.cast_succ (R := ZMod N) n).symm

theorem dualCircleClockMatrix_pow (n : ℕ) :
    dualCircleClockMatrix (1 : ZMod N) ^ n = dualCircleClockMatrix (n : ZMod N) := by
  induction n with
  | zero =>
      simp [pow_zero, Nat.cast_zero, dualCircleClockMatrix_zero]
  | succ n ih =>
      rw [pow_succ, ih, dualCircleClockMatrix_mul]
      congr 1
      exact (Nat.cast_succ (R := ZMod N) n).symm

/-- `S_1` has order `N` as a matrix: `S_1 ^ N = I`. -/
theorem dualCircleShiftMatrix_order :
    dualCircleShiftMatrix (1 : ZMod N) ^ N = 1 := by
  rw [dualCircleShiftMatrix_pow, ZMod.natCast_self, dualCircleShiftMatrix_zero]

/-- `M_1` has order `N` as a matrix: `M_1 ^ N = I`. -/
theorem dualCircleClockMatrix_order :
    dualCircleClockMatrix (1 : ZMod N) ^ N = 1 := by
  rw [dualCircleClockMatrix_pow, ZMod.natCast_self, dualCircleClockMatrix_zero]

theorem dualCircleShiftMatrix_mulVec_pow (n : ℕ) (f : ZMod N → ℂ) :
    (dualCircleShiftMatrix (1 : ZMod N) ^ n) *ᵥ f =
      (dualCircleShift (1 : ZMod N))^[n] f := by
  rw [dualCircleShiftMatrix_pow, dualCircleShiftMatrix_mulVec, dualCircleShift_iterate]

theorem dualCircleClockMatrix_mulVec_pow (n : ℕ) (f : ZMod N → ℂ) :
    (dualCircleClockMatrix (1 : ZMod N) ^ n) *ᵥ f =
      (dualCircleClock (1 : ZMod N))^[n] f := by
  rw [dualCircleClockMatrix_pow, dualCircleClockMatrix_mulVec, dualCircleClock_iterate]
  rfl

/-- Un-normalised Hilbert–Schmidt overlap of two Weyl matrices. -/
theorem dualCircleWeylMatrix_trace (r s r' s' : ZMod N) :
    Matrix.trace ((dualCircleWeylMatrix r s)ᴴ * dualCircleWeylMatrix r' s') =
      if r = r' ∧ s = s' then (N : ℂ) else 0 := by
  classical
  have hreindex (r r' s : ZMod N) :
      ∑ i : ZMod N, star (dualCircleChar r (i + s)) * dualCircleChar r' (i + s) =
        ∑ j : ZMod N, star (dualCircleChar r j) * dualCircleChar r' j := by
    refine Fintype.sum_equiv (dualCircleTranslate s)
      (fun i => star (dualCircleChar r (i + s)) * dualCircleChar r' (i + s))
      (fun j => star (dualCircleChar r j) * dualCircleChar r' j) ?_
    intro i
    simp [dualCircleTranslate]
  have horth (r r' : ZMod N) :
      ∑ j : ZMod N, star (dualCircleChar r j) * dualCircleChar r' j =
        if r = r' then (N : ℂ) else 0 := by
    simpa [mul_comm, eq_comm] using dualCircle_orthogonality r' r
  have hdiag :
      Matrix.trace ((dualCircleWeylMatrix r s)ᴴ * dualCircleWeylMatrix r' s') =
        if s = s' then
          ∑ i : ZMod N, star (dualCircleChar r (i + s)) * dualCircleChar r' (i + s)
        else 0 := by
    simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    by_cases hs : s = s'
    · subst hs
      rw [ite_eq_left rfl]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (i + s)]
      · have hcancel : (i + s) - s = i := add_sub_cancel_right i s
        simp [dualCircleWeylMatrix_apply, hcancel]
      · intro k _ hk
        have hne : i ≠ k - s := by
          intro h
          apply hk
          rw [h, sub_add_cancel]
        rw [dualCircleWeylMatrix_apply, ite_eq_right hne, star_zero, zero_mul]
      · intro h
        exact (h (mem_univ _)).elim
    · rw [ite_eq_right hs]
      refine Finset.sum_eq_zero fun i _ => ?_
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : i = k - s
      · by_cases h2 : i = k - s'
        · have hsEq : s = s' := by
            have heq : k - s = k - s' := h1.symm.trans h2
            have hsub := congrArg (fun t => k - t) heq
            simpa [sub_sub_self] using hsub
          exact (hs hsEq).elim
        · rw [dualCircleWeylMatrix_apply, dualCircleWeylMatrix_apply, ite_eq_right h2, mul_zero]
      · rw [dualCircleWeylMatrix_apply, ite_eq_right h1, star_zero, zero_mul]
  rw [hdiag]
  by_cases hs : s = s'
  · subst hs
    rw [ite_eq_left rfl, hreindex, horth]
    by_cases hr : r = r'
    · simp [hr]
    · simp [hr]
  · rw [ite_eq_right hs]
    have hnot : ¬ (r = r' ∧ s = s') := fun h => hs h.2
    simp [hnot]

/-- Hilbert–Schmidt orthonormality
`(1 / N) Tr(W(r, s)ᴴ W(r', s')) = δ_{r r'} δ_{s s'}`. -/
theorem dualCircleWeylMatrix_hs (r s r' s' : ZMod N) :
    (1 / (N : ℂ)) * Matrix.trace ((dualCircleWeylMatrix r s)ᴴ * dualCircleWeylMatrix r' s') =
      if r = r' ∧ s = s' then 1 else 0 := by
  rw [dualCircleWeylMatrix_trace]
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  by_cases h : r = r' ∧ s = s'
  · simp [h, one_div, inv_mul_cancel₀ hN]
  · simp [h]

/-- The `N²` Weyl matrices are linearly independent in `M_N(ℂ)`. -/
theorem dualCircleWeylMatrix_linearIndependent :
    LinearIndependent ℂ (fun p : ZMod N × ZMod N => dualCircleWeylMatrix p.1 p.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  let A : Matrix (ZMod N) (ZMod N) ℂ := (dualCircleWeylMatrix p.1 p.2)ᴴ
  have htr : Matrix.trace (A * ∑ q : ZMod N × ZMod N, g q • dualCircleWeylMatrix q.1 q.2) = 0 := by
    rw [hg, Matrix.mul_zero, Matrix.trace_zero]
  rw [Matrix.mul_sum, Matrix.trace_sum] at htr
  simp_rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at htr
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hdiag : Matrix.trace (A * dualCircleWeylMatrix p.1 p.2) = (N : ℂ) := by
    simpa [A] using dualCircleWeylMatrix_trace p.1 p.2 p.1 p.2
  have hsingle :
      (∑ q : ZMod N × ZMod N, g q * Matrix.trace (A * dualCircleWeylMatrix q.1 q.2)) =
        g p * Matrix.trace (A * dualCircleWeylMatrix p.1 p.2) := by
    refine Fintype.sum_eq_single p ?_
    intro q hq
    have hne : ¬ (p.1 = q.1 ∧ p.2 = q.2) := by
      intro h
      exact hq (Prod.ext h.1.symm h.2.symm)
    have hzero : Matrix.trace (A * dualCircleWeylMatrix q.1 q.2) = 0 := by
      simpa [A, hne] using dualCircleWeylMatrix_trace p.1 p.2 q.1 q.2
    rw [hzero, mul_zero]
  rw [hsingle, hdiag] at htr
  exact (mul_eq_zero.mp htr).resolve_right hN

/-- `dim M_N(ℂ) = N²`, matching the number of Weyl labels `(r, s)`. -/
theorem dualCircleMatrix_finrank :
    Module.finrank ℂ (Matrix (ZMod N) (ZMod N) ℂ) = N ^ 2 := by
  rw [Module.finrank_matrix (R := ℂ) (M := ℂ) (ZMod N) (ZMod N), ZMod.card N,
    Module.finrank_self ℂ, mul_one]
  exact (pow_two N).symm

theorem dualCircleWeyl_card_eq_finrank :
    Fintype.card (ZMod N × ZMod N) = Module.finrank ℂ (Matrix (ZMod N) (ZMod N) ℂ) := by
  rw [Fintype.card_prod, ZMod.card N, dualCircleMatrix_finrank]
  exact (pow_two N).symm

/-- The Weyl matrices are a basis of `End(ℂ^{ℤ/Nℤ})`: the finite Weyl algebra is the full
matrix algebra. -/
noncomputable def dualCircleWeylBasis :
    Module.Basis (ZMod N × ZMod N) ℂ (Matrix (ZMod N) (ZMod N) ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank dualCircleWeylMatrix_linearIndependent
    dualCircleWeyl_card_eq_finrank

end

end DoubleSpacetimeTheory
