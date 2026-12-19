import DoubleSpacetimeTheory.Discrete.Weyl
import DoubleSpacetimeTheory.Quantum.ExtendedLogic

/-! Algebra of the two spin arms. The environment index κ need not have the
same dimension as the lattice ι. In an eigenbasis of W, the diagonal of
(A W)† B gives the phase-matched calibration amplitudes. -/

namespace DoubleSpacetimeTheory.WeylChannel

open Matrix

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem weyl_isometry {N : ℕ} [NeZero N] (r s : ZMod N) :
    (dualCircleWeylMatrix r s)ᴴ * dualCircleWeylMatrix r s = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (i + s)]
  · simp only [conjTranspose_apply, dualCircleWeylMatrix_apply, add_sub_cancel_right,
      Matrix.one_apply]
    by_cases h : i = j
    · subst j
      simp only [ite_true, dualCircleChar_conj_mul]
    · simp [h, Ne.symm h]
  · intro k _ hk
    have h : i ≠ k - s := fun e => hk (eq_sub_iff_add_eq.mp e).symm
    simp [dualCircleWeylMatrix_apply, h]
  · simp

/-- The two isometries send the lattice to the same discarded environment. -/
def arm (A B : Matrix κ ι ℂ) (b : Fin 2) := if b = 0 then A else B

def kraus (A B : Matrix κ ι ℂ) (j : κ) : Matrix (Fin 2) (Fin 2 × ι) ℂ :=
  Matrix.of fun b p => if b = p.1 then arm A B b j p.2 else 0

omit [Fintype ι] in
theorem complete {A B : Matrix κ ι ℂ} (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) :
    ∑ j, (kraus A B j)ᴴ * kraus A B j = 1 := by
  ext ⟨b, i⟩ ⟨c, k⟩
  have h₀ := congrArg (fun M : Matrix ι ι ℂ => M i k) ha
  have h₁ := congrArg (fun M : Matrix ι ι ℂ => M i k) hb
  simp [Matrix.mul_apply, Matrix.one_apply] at h₀ h₁
  fin_cases b <;> fin_cases c <;>
    simp [Matrix.sum_apply, Matrix.mul_apply, kraus, arm, Matrix.one_apply, h₀, h₁]

omit [DecidableEq ι] in
/-- All four entries depend on the environment only through arm overlaps. -/
theorem output_entry (A B : Matrix κ ι ℂ) (R : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ)
    (b c : Fin 2) :
    (∑ j, kraus A B j * R * (kraus A B j)ᴴ) b c =
      trace ((arm A B c)ᴴ * arm A B b * Matrix.of (fun i k => R (b,i) (c,k))) := by
  simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, kraus,
    Matrix.of_apply, conjTranspose_apply, ite_mul, mul_ite, apply_ite star, star_zero,
    zero_mul, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, trace, diag_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The lower off-diagonal entry is half the complex fringe X + iY. -/
theorem fringe (W : Matrix ι ι ℂ) (R : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ) :
    (∑ j, kraus 1 W j * R * (kraus 1 W j)ᴴ) 1 0 =
      trace (W * Matrix.of (fun i k => R (1,i) (0,k))) := by
  rw [output_entry]
  simp [arm]

omit [Fintype ι] in
/-- With unit columns, the deficit in the matched quadrature is half
the squared column distance. -/
theorem calibration_deficit {C B : Matrix κ ι ℂ} (hc : Cᴴ * C = 1)
    (hb : Bᴴ * B = 1) (i : ι) :
    ∑ j, Complex.normSq (B j i - C j i) = 2 * (1 - ((Cᴴ * B) i i).re) := by
  have aux (D : Matrix κ ι ℂ) (h : Dᴴ * D = 1) :
      ∑ j, (star (D j i) * D j i).re = 1 := by
    simpa [Matrix.mul_apply, Complex.re_sum] using
      congrArg (fun M : Matrix ι ι ℂ => (M i i).re) h
  rw [Matrix.mul_apply, Complex.re_sum]
  simp only [conjTranspose_apply]
  calc
    _ = ∑ j, ((star (B j i) * B j i).re + (star (C j i) * C j i).re -
        2 * (star (C j i) * B j i).re) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Complex.normSq_apply, Complex.mul_re]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        aux B hb, aux C hc]
      ring

theorem calibrated_arms {A B : Matrix κ ι ℂ} {W : Matrix ι ι ℂ}
    (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) (hw : Wᴴ * W = 1)
    (h : ∀ i, (((A * W)ᴴ * B) i i).re = 1) : B = A * W := by
  have hc : (A * W)ᴴ * (A * W) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, ha, one_mul, hw]
  ext j i
  have hd := calibration_deficit hc hb i
  rw [h, sub_self, mul_zero] at hd
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => Complex.normSq_nonneg (B k i - (A * W) k i))).mp hd j (Finset.mem_univ _)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hz)

/-- Calibration fixes the channel on all joint inputs, not just products. -/
theorem unique_output {A B : Matrix κ ι ℂ} {W : Matrix ι ι ℂ}
    (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) (hw : Wᴴ * W = 1)
    (h : ∀ i, (((A * W)ᴴ * B) i i).re = 1) (R : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ) :
    ∑ j, kraus A B j * R * (kraus A B j)ᴴ =
      ∑ i, kraus 1 W i * R * (kraus 1 W i)ᴴ := by
  rw [calibrated_arms ha hb hw h]
  have factor (b : Fin 2) : arm A (A * W) b = A * arm 1 W b := by
    fin_cases b <;> simp [arm]
  ext b c
  rw [output_entry, output_entry, factor, factor, conjTranspose_mul, Matrix.mul_assoc
    (arm 1 W c)ᴴ Aᴴ, ← Matrix.mul_assoc Aᴴ, ha, one_mul]

end

end DoubleSpacetimeTheory.WeylChannel
