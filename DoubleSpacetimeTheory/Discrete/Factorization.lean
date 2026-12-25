import DoubleSpacetimeTheory.Discrete.Fourier
import DoubleSpacetimeTheory.Discrete.Weyl
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Coprime factorization of the discrete dual circle

When `N = m n` with `m` coprime to `n`, the function space `ℂ[ℤ/Nℤ]` is the tensor product of the
function spaces on `ℤ/mℤ` and `ℤ/nℤ`, and the discrete Weyl operators factor accordingly using the
modular inverses of `n mod m` and `m mod n`.
-/

namespace DoubleSpacetimeTheory

open DualFourier
open scoped TensorProduct

noncomputable section

variable {m n : ℕ} [NeZero m] [NeZero n]

private lemma neZero_mul : NeZero (m * n) :=
  ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩

local instance : NeZero (m * n) := neZero_mul

/-- Precomposition with a bijection of the underlying index set, as a `ℂ`-linear equivalence of
function spaces. -/
def functionPrecomp {α β : Type*} (e : α ≃ β) : (β → ℂ) ≃ₗ[ℂ] (α → ℂ) where
  toFun f := f ∘ e
  invFun g := g ∘ e.symm
  left_inv f := by
    ext x
    exact congrArg f (e.apply_symm_apply x)
  right_inv g := by
    ext x
    exact congrArg g (e.symm_apply_apply x)
  map_add' f g := by ext x; rfl
  map_smul' r f := by ext x; rfl

/-- Coprime Chinese-remainder decomposition of one discrete dual-circle Hilbert space:
`ℂ[ℤ/(mn)ℤ] ≃ ℂ[ℤ/mℤ] ⊗ ℂ[ℤ/nℤ]`. -/
def dualCircleCRTLinearEquiv (h : m.Coprime n) :
    (ZMod (m * n) → ℂ) ≃ₗ[ℂ] (ZMod m → ℂ) ⊗[ℂ] (ZMod n → ℂ) :=
  (functionPrecomp (ZMod.chineseRemainder h).toEquiv).symm.trans <|
    (Pi.basisFun ℂ (ZMod m × ZMod n)).equiv
      ((Pi.basisFun ℂ (ZMod m)).tensorProduct (Pi.basisFun ℂ (ZMod n)))
      (Equiv.refl _)

/-- Under the Chinese-remainder isomorphism `ℤ/(mn)ℤ ≃ ℤ/mℤ × ℤ/nℤ`, the character splits using
the modular inverse cofactors `u = n⁻¹ mod m` and `v = m⁻¹ mod n`. -/
theorem dualCircleChar_crt (h : m.Coprime n) (r j : ZMod (m * n))
    (u : ZMod m) (hu : u * (n : ZMod m) = 1)
    (v : ZMod n) (hv : v * (m : ZMod n) = 1) :
    let e := ZMod.chineseRemainder h
    dualCircleChar r j =
      dualCircleChar (u * (e r).1) (e j).1 * dualCircleChar (v * (e r).2) (e j).2 := by
  intro e
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  set a : ZMod m := u * (e r).1
  set b : ZMod n := v * (e r).2
  have hmod_m : ((a.val * (e j).1.val * n + b.val * (e j).2.val * m : ℕ) : ZMod m) =
      ((r.val * j.val : ℕ) : ZMod m) := by
    have hrm : (r.val : ZMod m) = (e r).1 := by
      have := congrArg Prod.fst (map_natCast e r.val)
      simpa [ZMod.natCast_zmod_val] using this.symm
    have hjm : (j.val : ZMod m) = (e j).1 := by
      have := congrArg Prod.fst (map_natCast e j.val)
      simpa [ZMod.natCast_zmod_val] using this.symm
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, add_zero,
      hrm, hjm]
    dsimp [a]
    calc
      u * (e r).1 * (e j).1 * (n : ZMod m)
          = (u * (n : ZMod m)) * ((e r).1 * (e j).1) := by ring
      _ = (e r).1 * (e j).1 := by rw [hu, one_mul]
  have hmod_n : ((a.val * (e j).1.val * n + b.val * (e j).2.val * m : ℕ) : ZMod n) =
      ((r.val * j.val : ℕ) : ZMod n) := by
    have hrn : (r.val : ZMod n) = (e r).2 := by
      have := congrArg Prod.snd (map_natCast e r.val)
      simpa [ZMod.natCast_zmod_val] using this.symm
    have hjn : (j.val : ZMod n) = (e j).2 := by
      have := congrArg Prod.snd (map_natCast e j.val)
      simpa [ZMod.natCast_zmod_val] using this.symm
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, zero_add,
      hrn, hjn]
    dsimp [b]
    calc
      v * (e r).2 * (e j).2 * (m : ZMod n)
          = (v * (m : ZMod n)) * ((e r).2 * (e j).2) := by ring
      _ = (e r).2 * (e j).2 := by rw [hv, one_mul]
  have hmod_mn : ((a.val * (e j).1.val * n + b.val * (e j).2.val * m : ℕ) : ZMod (m * n)) =
      ((r.val * j.val : ℕ) : ZMod (m * n)) := by
    apply e.injective
    rw [map_natCast e, map_natCast e]
    exact Prod.ext hmod_m hmod_n
  have hdvd : ((m * n : ℕ) : ℤ) ∣
      ((a.val * (e j).1.val * n + b.val * (e j).2.val * m : ℕ) : ℤ) - (r.val * j.val : ℕ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    exact sub_eq_zero.mpr hmod_mn
  rcases hdvd with ⟨q, hq⟩
  rw [dualCircleChar, dualCircleChar, dualCircleChar, ← expAngle_add]
  have hdiff : -(2 * Real.pi * ((r.val * j.val : ℕ) : ℝ)) / (m * n : ℕ) =
      (-(2 * Real.pi * ((a.val * (e j).1.val : ℕ) : ℝ)) / m +
       -(2 * Real.pi * ((b.val * (e j).2.val : ℕ) : ℝ)) / n) +
      (q : ℝ) * (2 * Real.pi) := by
    have hqR : ((a.val * (e j).1.val * n + b.val * (e j).2.val * m : ℕ) : ℝ) -
        ((r.val * j.val : ℕ) : ℝ) = ((m * n : ℕ) : ℝ) * q := by
      exact_mod_cast hq
    push_cast at hqR ⊢
    field_simp [hm0, hn0]
    linarith
  rw [hdiff, expAngle_add_int_two_pi]

/-- CRT factorization of the finite Weyl matrix `W_{mn}(r, s) ≅ W_m(ur, s) ⊗ W_n(vr, s)`. -/
theorem dualCircleWeylMatrix_crt (h : m.Coprime n) (r s j k : ZMod (m * n))
    (u : ZMod m) (hu : u * (n : ZMod m) = 1)
    (v : ZMod n) (hv : v * (m : ZMod n) = 1) :
    let e := ZMod.chineseRemainder h
    dualCircleWeylMatrix r s j k =
      dualCircleWeylMatrix (u * (e r).1) (e s).1 (e j).1 (e k).1 *
      dualCircleWeylMatrix (v * (e r).2) (e s).2 (e j).2 (e k).2 := by
  intro e
  rw [dualCircleWeylMatrix_apply, dualCircleWeylMatrix_apply, dualCircleWeylMatrix_apply]
  have hsub : k = j - s ↔ (e k).1 = (e j).1 - (e s).1 ∧ (e k).2 = (e j).2 - (e s).2 := by
    constructor
    · intro hk
      subst hk
      simp [map_sub]
    · rintro ⟨h1, h2⟩
      apply e.injective
      apply Prod.ext <;> simpa [map_sub] using ‹_›
  by_cases hk : k = j - s
  · obtain ⟨h1, h2⟩ := hsub.mp hk
    rw [ite_eq_left hk, ite_eq_left h1, ite_eq_left h2]
    exact dualCircleChar_crt h r j u hu v hv
  · rw [ite_eq_right hk]
    have hnot : ¬ ((e k).1 = (e j).1 - (e s).1 ∧ (e k).2 = (e j).2 - (e s).2) :=
      fun h' => hk (hsub.mpr h')
    by_cases h1 : (e k).1 = (e j).1 - (e s).1
    · have h2 : (e k).2 ≠ (e j).2 - (e s).2 := fun h2 => hnot ⟨h1, h2⟩
      simp [h1, h2]
    · simp [h1]

end

end DoubleSpacetimeTheory
