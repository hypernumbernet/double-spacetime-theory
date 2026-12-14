import DoubleSpacetimeTheory.Discrete.Fourier
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Coprime factorization of the discrete dual circle

When `N = m n` with `m` coprime to `n`, the function space `ℂ[ℤ/Nℤ]` is the tensor product of the
function spaces on `ℤ/mℤ` and `ℤ/nℤ`.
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

end

end DoubleSpacetimeTheory
