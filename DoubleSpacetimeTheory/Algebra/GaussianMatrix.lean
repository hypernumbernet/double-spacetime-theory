import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Ring

/-!
# Gaussian-integer 4×4 matrix lift for fast kernel `rfl` proofs

Provides a minimal computable Gaussian integer ring `GInt ≅ ℤ[i]`, a `*`-ring
homomorphism `castG4 : Matrix (Fin 4) (Fin 4) GInt →+* Matrix (Fin 4) (Fin 4) ℂ`,
and `Finset`-free 4×4 matrix operations (`add4G`, `mul4G`, `conjTrans4G`, `eq4G`, …).
Explicit constant 4×4 complex matrix identities (Dirac `γ^μ`, `γ⁵`, `α^k`, `β_D`, `Σ_l`,
`ω`, `currentMat`, etc.) reduce to `castG4_eq_of_eq4G rfl`, avoiding thousands of
componentwise `simp` expansions and shrinking `.olean` proof terms dramatically.
-/

namespace DoubleSpacetimeTheory

/-- Minimal computable Gaussian integer `re + im * i`. -/
@[ext]
structure GInt where
  re : ℤ
  im : ℤ
  deriving DecidableEq

namespace GInt

def zero : GInt := ⟨0, 0⟩
def one : GInt := ⟨1, 0⟩
def I : GInt := ⟨0, 1⟩
def neg (a : GInt) : GInt := ⟨-a.re, -a.im⟩
def add (a b : GInt) : GInt := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : GInt) : GInt := ⟨a.re - b.re, a.im - b.im⟩
def mul (a b : GInt) : GInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : GInt) : GInt := ⟨a.re, -a.im⟩

instance : Zero GInt := ⟨zero⟩
instance : One GInt := ⟨one⟩
instance : Neg GInt := ⟨neg⟩
instance : Add GInt := ⟨add⟩
instance : Sub GInt := ⟨sub⟩
instance : Mul GInt := ⟨mul⟩
instance : Star GInt := ⟨conj⟩
instance : NatCast GInt := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast GInt := ⟨fun n => ⟨n, 0⟩⟩

@[simp] lemma zero_re : (0 : GInt).re = 0 := rfl
@[simp] lemma zero_im : (0 : GInt).im = 0 := rfl
@[simp] lemma one_re : (1 : GInt).re = 1 := rfl
@[simp] lemma one_im : (1 : GInt).im = 0 := rfl
@[simp] lemma I_re : I.re = 0 := rfl
@[simp] lemma I_im : I.im = 1 := rfl
@[simp] lemma neg_re (a : GInt) : (-a).re = -a.re := rfl
@[simp] lemma neg_im (a : GInt) : (-a).im = -a.im := rfl
@[simp] lemma add_re (a b : GInt) : (a + b).re = a.re + b.re := rfl
@[simp] lemma add_im (a b : GInt) : (a + b).im = a.im + b.im := rfl
@[simp] lemma sub_re (a b : GInt) : (a - b).re = a.re - b.re := rfl
@[simp] lemma sub_im (a b : GInt) : (a - b).im = a.im - b.im := rfl
@[simp] lemma mul_re (a b : GInt) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] lemma mul_im (a b : GInt) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] lemma star_re (a : GInt) : (star a).re = a.re := rfl
@[simp] lemma star_im (a : GInt) : (star a).im = -a.im := rfl

instance : CommRing GInt where
  add_assoc a b c := by ext <;> simp only [add_re, add_im] <;> ring
  zero_add a := by ext <;> simp only [add_re, add_im, zero_re, zero_im, Int.zero_add]
  add_zero a := by ext <;> simp only [add_re, add_im, zero_re, zero_im, Int.add_zero]
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp only [add_re, add_im] <;> ring
  zsmul := zsmulRec
  neg_add_cancel a := by
    ext <;> simp only [add_re, add_im, neg_re, neg_im, zero_re, zero_im] <;> ring
  sub_eq_add_neg a b := by
    ext <;> simp only [sub_re, sub_im, add_re, add_im, neg_re, neg_im] <;> ring
  mul_assoc a b c := by ext <;> simp only [mul_re, mul_im] <;> ring
  one_mul a := by ext <;> simp only [mul_re, mul_im, one_re, one_im] <;> ring
  mul_one a := by ext <;> simp only [mul_re, mul_im, one_re, one_im] <;> ring
  left_distrib a b c := by ext <;> simp only [mul_re, mul_im, add_re, add_im] <;> ring
  right_distrib a b c := by ext <;> simp only [mul_re, mul_im, add_re, add_im] <;> ring
  zero_mul a := by ext <;> simp only [mul_re, mul_im, zero_re, zero_im] <;> ring
  mul_zero a := by ext <;> simp only [mul_re, mul_im, zero_re, zero_im] <;> ring
  mul_comm a b := by ext <;> simp only [mul_re, mul_im] <;> ring
  natCast_zero := rfl
  natCast_succ n := by
    ext
    · change ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1; omega
    · change (0 : ℤ) = 0 + 0; rfl
  intCast_ofNat _ := rfl
  intCast_negSucc n := by
    ext
    · change Int.negSucc n = -(n + 1 : ℤ); omega
    · change (0 : ℤ) = -0; rfl

/-- Canonical embedding `GInt →+* ℂ`. -/
noncomputable def toComplex (a : GInt) : ℂ := ⟨(a.re : ℝ), (a.im : ℝ)⟩

noncomputable def toComplexHom : GInt →+* ℂ where
  toFun := toComplex
  map_one' := by apply Complex.ext <;> simp [toComplex]
  map_mul' a b := by
    apply Complex.ext
    · simp only [toComplex, mul_re, Complex.mul_re, Int.cast_sub, Int.cast_mul]
    · simp only [toComplex, mul_im, Complex.mul_im, Int.cast_add, Int.cast_mul]
  map_zero' := by apply Complex.ext <;> simp [toComplex]
  map_add' a b := by
    apply Complex.ext
    · simp only [toComplex, add_re, Complex.add_re, Int.cast_add]
    · simp only [toComplex, add_im, Complex.add_im, Int.cast_add]

lemma toComplexHom_I : toComplexHom I = Complex.I := by
  apply Complex.ext <;> simp [toComplexHom, toComplex]

lemma toComplexHom_neg_I : toComplexHom (-I) = -Complex.I := by
  rw [map_neg, toComplexHom_I]

lemma toComplexHom_neg_one : toComplexHom (-1) = (-1 : ℂ) := by
  rw [map_neg, map_one]

lemma toComplexHom_star (a : GInt) : star (toComplexHom a) = toComplexHom (star a) := by
  apply Complex.ext
  · simp [toComplexHom, toComplex, Complex.star_def]
  · simp [toComplexHom, toComplex, Complex.star_def]

end GInt

/-- Fast 16-component extensionality for 4×4 matrices with literal `0, 1, 2, 3` indices. -/
lemma mat4_ext {α : Type*} {A B : Matrix (Fin 4) (Fin 4) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2) (h03 : A 0 3 = B 0 3)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2) (h13 : A 1 3 = B 1 3)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) (h23 : A 2 3 = B 2 3)
    (h30 : A 3 0 = B 3 0) (h31 : A 3 1 = B 3 1) (h32 : A 3 2 = B 3 2) (h33 : A 3 3 = B 3 3) :
    A = B := by
  ext i j
  match i, j with
  | 0, 0 => exact h00 | 0, 1 => exact h01 | 0, 2 => exact h02 | 0, 3 => exact h03
  | 1, 0 => exact h10 | 1, 1 => exact h11 | 1, 2 => exact h12 | 1, 3 => exact h13
  | 2, 0 => exact h20 | 2, 1 => exact h21 | 2, 2 => exact h22 | 2, 3 => exact h23
  | 3, 0 => exact h30 | 3, 1 => exact h31 | 3, 2 => exact h32 | 3, 3 => exact h33

/-- Computable 4×4 Gaussian-integer matrices for `Finset`-free kernel `rfl` proofs. -/
abbrev Mat4G := Matrix (Fin 4) (Fin 4) GInt

/-- Canonical ring homomorphism lifting 4×4 Gaussian-integer matrices into `M₄(ℂ)`. -/
noncomputable def castG4 : Mat4G →+* Matrix (Fin 4) (Fin 4) ℂ :=
  RingHom.mapMatrix GInt.toComplexHom

/-- Direct 4×4 Gaussian-integer matrix operations without `Finset.univ` or generic `Mul`/`Add`,
so `simp only` never recurses into `Mat4G` and kernel `rfl` closes identities instantly. -/
def zero4G : Mat4G := Matrix.of fun _ _ => 0
def one4G : Mat4G := Matrix.of fun i j => if i = j then 1 else 0
def neg4G (A : Mat4G) : Mat4G := Matrix.of fun i j => -A i j
def add4G (A B : Mat4G) : Mat4G := Matrix.of fun i j => A i j + B i j
def sub4G (A B : Mat4G) : Mat4G := Matrix.of fun i j => A i j - B i j
def mul4G (A B : Mat4G) : Mat4G := Matrix.of fun i j =>
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j
def conjTrans4G (A : Mat4G) : Mat4G := Matrix.of fun i j => star (A j i)
def smul4G (c : GInt) (A : Mat4G) : Mat4G := Matrix.of fun i j => c * A i j

def eq4G (A B : Mat4G) : Bool :=
  A 0 0 == B 0 0 && A 0 1 == B 0 1 && A 0 2 == B 0 2 && A 0 3 == B 0 3 &&
  A 1 0 == B 1 0 && A 1 1 == B 1 1 && A 1 2 == B 1 2 && A 1 3 == B 1 3 &&
  A 2 0 == B 2 0 && A 2 1 == B 2 1 && A 2 2 == B 2 2 && A 2 3 == B 2 3 &&
  A 3 0 == B 3 0 && A 3 1 == B 3 1 && A 3 2 == B 3 2 && A 3 3 == B 3 3

lemma eq_of_eq4G {A B : Mat4G} (h : eq4G A B = true) : A = B := by
  simp only [eq4G, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h00, h01⟩, h02⟩, h03⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h20⟩, h21⟩, h22⟩, h23⟩, h30⟩, h31⟩, h32⟩, h33⟩
  exact mat4_ext h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23 h30 h31 h32 h33

lemma castG4_eq_of_eq4G {A B : Mat4G} (h : eq4G A B = true) : castG4 A = castG4 B :=
  congrArg castG4 (eq_of_eq4G h)

lemma zero_eq_castG4 : (0 : Matrix (Fin 4) (Fin 4) ℂ) = castG4 zero4G := by
  ext i j; simp [zero4G, castG4, RingHom.mapMatrix_apply]

lemma one_eq_castG4 : (1 : Matrix (Fin 4) (Fin 4) ℂ) = castG4 one4G := by
  ext i j
  by_cases h : i = j <;> simp [one4G, castG4, RingHom.mapMatrix_apply, Matrix.one_apply, h]

lemma castG4_neg (A : Mat4G) : -castG4 A = castG4 (neg4G A) := by
  ext i j; simp [neg4G, castG4, RingHom.mapMatrix_apply]

lemma castG4_add (A B : Mat4G) : castG4 A + castG4 B = castG4 (add4G A B) := by
  ext i j; simp [add4G, castG4, RingHom.mapMatrix_apply]

lemma castG4_sub (A B : Mat4G) : castG4 A - castG4 B = castG4 (sub4G A B) := by
  ext i j; simp [sub4G, castG4, RingHom.mapMatrix_apply]

lemma castG4_mul (A B : Mat4G) : castG4 A * castG4 B = castG4 (mul4G A B) := by
  ext i j
  simp only [mul4G, castG4, RingHom.mapMatrix_apply, Matrix.mul_apply, Matrix.map_apply,
    Matrix.of_apply, Fin.sum_univ_four, map_add, map_mul]

lemma castG4_conjTranspose (A : Mat4G) :
    Matrix.conjTranspose (castG4 A) = castG4 (conjTrans4G A) := by
  ext i j
  simp only [conjTrans4G, castG4, RingHom.mapMatrix_apply, Matrix.conjTranspose_apply,
    Matrix.map_apply, Matrix.of_apply, GInt.toComplexHom_star]

lemma castG4_smul_I (A : Mat4G) : Complex.I • castG4 A = castG4 (smul4G GInt.I A) := by
  ext i j
  simp only [smul4G, castG4, RingHom.mapMatrix_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.of_apply, smul_eq_mul, ← GInt.toComplexHom_I, ← map_mul]

lemma castG4_smul_neg_I (A : Mat4G) : (-Complex.I) • castG4 A = castG4 (smul4G (-GInt.I) A) := by
  ext i j
  simp only [smul4G, castG4, RingHom.mapMatrix_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.of_apply, smul_eq_mul, ← GInt.toComplexHom_I, ← map_neg, ← map_mul]

lemma castG4_smul_neg_one (A : Mat4G) : (-1 : ℂ) • castG4 A = castG4 (neg4G A) := by
  ext i j
  simp only [neg4G, castG4, RingHom.mapMatrix_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.of_apply, smul_eq_mul, neg_one_mul, map_neg]

lemma castG4_smul_one (A : Mat4G) : (1 : ℂ) • castG4 A = castG4 A := one_smul _ _

lemma castG4_smul_two (A : Mat4G) : (2 : ℂ) • castG4 A = castG4 (smul4G 2 A) := by
  ext i j
  simp only [smul4G, castG4, RingHom.mapMatrix_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.of_apply, smul_eq_mul, map_mul, map_ofNat]

lemma castG4_smul_zero (A : Mat4G) : (0 : ℂ) • castG4 A = castG4 zero4G := by
  rw [zero_smul, zero_eq_castG4]

/-- Prove `M = castG4 G` for explicit 4×4 `{0, 1, -1, I, -I}` matrices without `simp`. -/
macro "gmat4_lift" : tactic =>
  `(tactic| (
    apply mat4_ext <;>
    first
    | exact (map_zero GInt.toComplexHom).symm
    | exact (map_one GInt.toComplexHom).symm
    | exact GInt.toComplexHom_neg_one.symm
    | exact GInt.toComplexHom_I.symm
    | exact GInt.toComplexHom_neg_I.symm))

end DoubleSpacetimeTheory
