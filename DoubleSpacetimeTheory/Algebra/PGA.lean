import DoubleSpacetimeTheory.Algebra.DualMap
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Projective Geometric Algebra `G(3,1,1)`

Null extension, Poincaré algebra, translators, motors, and scale automorphisms.

Adjoining a single null vector `e₄` (`e₄² = 0`, `{e₄, e_μ} = 0`) to the 16-dimensional
biquaternion algebra `ℍ ⊗ ℍ ≅ Cl(3,1)` produces the 32-dimensional projective geometric
algebra `G(3,1,1)`.

Because the pseudoscalar `i = e₀ e₁ e₂ e₃` obeys `i² = -1`, commutes with every even-grade
element of `Cl(3,1)`, and anticommutes with every odd-grade element, the grade involution
of `Cl(3,1)` is simply conjugation `gradeInv x = -i * x * i`. We therefore realize
`G(3,1,1)` directly as `Bi × Bi` representing `a + b e₄` with multiplication

  `(a + b e₄)(c + d e₄) = a c + (a d + b · gradeInv c) e₄`.
-/

set_option linter.unusedSimpArgs false

open TensorProduct Algebra.TensorProduct

namespace DoubleSpacetimeTheory

/-! ### Grade involution on `Bi ≅ Cl(3,1)` via pseudoscalar conjugation -/

/-- Grade involution `x̂ = (-i) x i` on `Bi ≅ Cl(3,1)`: fixes even grades and negates odd grades. -/
def gradeInv (x : Bi) : Bi :=
  -pseudoscalar * x * pseudoscalar

@[simp] lemma gradeInv_one : gradeInv 1 = 1 := by
  simp [gradeInv, neg_mul, pseudoscalar_sq]

@[simp] lemma gradeInv_zero : gradeInv 0 = 0 := by
  simp [gradeInv]

lemma gradeInv_add (x y : Bi) : gradeInv (x + y) = gradeInv x + gradeInv y := by
  simp [gradeInv, mul_add, add_mul]

lemma gradeInv_neg (x : Bi) : gradeInv (-x) = -gradeInv x := by
  simp [gradeInv]

lemma gradeInv_smul (r : ℝ) (x : Bi) : gradeInv (r • x) = r • gradeInv x := by
  simp [gradeInv, mul_smul_comm, smul_mul_assoc]

lemma gradeInv_mul (x y : Bi) : gradeInv (x * y) = gradeInv x * gradeInv y := by
  unfold gradeInv
  have hi : pseudoscalar * (-pseudoscalar) = (1 : Bi) := by
    rw [mul_neg, pseudoscalar_sq, neg_neg]
  calc -pseudoscalar * (x * y) * pseudoscalar
      = -pseudoscalar * x * (1 * (y * pseudoscalar)) := by simp [mul_assoc]
    _ = -pseudoscalar * x * ((pseudoscalar * (-pseudoscalar)) * (y * pseudoscalar)) := by rw [hi]
    _ = (-pseudoscalar * x * pseudoscalar) * (-pseudoscalar * y * pseudoscalar) := by
        simp [mul_assoc]

lemma gradeInv_invol (x : Bi) : gradeInv (gradeInv x) = x := by
  unfold gradeInv
  have h1 : -pseudoscalar * (-pseudoscalar) = (-1 : Bi) := by
    rw [neg_mul_neg, pseudoscalar_sq]
  calc -pseudoscalar * (-pseudoscalar * x * pseudoscalar) * pseudoscalar
      = (-pseudoscalar * (-pseudoscalar)) * x * (pseudoscalar * pseudoscalar) := by
          simp [mul_assoc]
    _ = (-1 : Bi) * x * (-1 : Bi) := by rw [h1, pseudoscalar_sq]
    _ = x := by simp

@[simp] lemma gradeInv_pseudoscalar : gradeInv pseudoscalar = pseudoscalar := by
  unfold gradeInv
  rw [neg_mul, pseudoscalar_sq]
  simp

@[simp] lemma gradeInv_e0 : gradeInv e0 = -e0 := by
  unfold gradeInv
  have h := pseudoscalar_anticomm_gen.1
  calc -pseudoscalar * e0 * pseudoscalar
      = -(pseudoscalar * e0) * pseudoscalar := by rw [neg_mul]
    _ = -(-(e0 * pseudoscalar)) * pseudoscalar := by rw [h]
    _ = e0 * (pseudoscalar * pseudoscalar) := by simp [mul_assoc]
    _ = -e0 := by rw [pseudoscalar_sq]; simp

@[simp] lemma gradeInv_e1 : gradeInv e1 = -e1 := by
  unfold gradeInv
  have h := pseudoscalar_anticomm_gen.2.1
  calc -pseudoscalar * e1 * pseudoscalar
      = -(pseudoscalar * e1) * pseudoscalar := by rw [neg_mul]
    _ = -(-(e1 * pseudoscalar)) * pseudoscalar := by rw [h]
    _ = e1 * (pseudoscalar * pseudoscalar) := by simp [mul_assoc]
    _ = -e1 := by rw [pseudoscalar_sq]; simp

@[simp] lemma gradeInv_e2 : gradeInv e2 = -e2 := by
  unfold gradeInv
  have h := pseudoscalar_anticomm_gen.2.2.1
  calc -pseudoscalar * e2 * pseudoscalar
      = -(pseudoscalar * e2) * pseudoscalar := by rw [neg_mul]
    _ = -(-(e2 * pseudoscalar)) * pseudoscalar := by rw [h]
    _ = e2 * (pseudoscalar * pseudoscalar) := by simp [mul_assoc]
    _ = -e2 := by rw [pseudoscalar_sq]; simp

@[simp] lemma gradeInv_e3 : gradeInv e3 = -e3 := by
  unfold gradeInv
  have h := pseudoscalar_anticomm_gen.2.2.2
  calc -pseudoscalar * e3 * pseudoscalar
      = -(pseudoscalar * e3) * pseudoscalar := by rw [neg_mul]
    _ = -(-(e3 * pseudoscalar)) * pseudoscalar := by rw [h]
    _ = e3 * (pseudoscalar * pseudoscalar) := by simp [mul_assoc]
    _ = -e3 := by rw [pseudoscalar_sq]; simp

@[simp] lemma gradeInv_biI : gradeInv biI = biI := by
  simp [gradeInv, biI, pseudoscalar, pure, neg_mul, tmul_mul_tmul, qI_sq, qOne_eq_one, neg_tmul]

@[simp] lemma gradeInv_biJ : gradeInv biJ = biJ := by
  simp [gradeInv, biJ, pseudoscalar, pure, neg_mul, tmul_mul_tmul, qI_sq, qOne_eq_one, neg_tmul]

@[simp] lemma gradeInv_biK : gradeInv biK = biK := by
  simp [gradeInv, biK, pseudoscalar, pure, neg_mul, tmul_mul_tmul, qI_sq, qOne_eq_one, neg_tmul]

@[simp] lemma gradeInv_bI : gradeInv bI = bI := by
  simp [gradeInv, bI, pseudoscalar, pure, neg_mul, tmul_mul_tmul, qI_sq, qOne_eq_one, neg_tmul]

@[simp] lemma gradeInv_bJ : gradeInv bJ = bJ := by
  simp [gradeInv, bJ, pseudoscalar, pure, neg_mul, tmul_mul_tmul, qI_sq, qOne_eq_one, neg_tmul]

@[simp] lemma gradeInv_bK : gradeInv bK = bK := by
  simp [gradeInv, bK, pseudoscalar, pure, neg_mul, tmul_mul_tmul, qI_sq, qOne_eq_one, neg_tmul]

/-! ### The 32-dimensional projective geometric algebra `G(3,1,1)` -/

/-- Elements of `G(3,1,1) = Cl(3,1) ⊕ Cl(3,1) e₄`, written `⟨a, b⟩` for `a + b e₄`. -/
@[ext]
structure PGA where
  re : Bi
  eps : Bi

namespace PGA

instance : Zero PGA := ⟨⟨0, 0⟩⟩
instance : One PGA := ⟨⟨1, 0⟩⟩
instance : Add PGA := ⟨fun x y => ⟨x.re + y.re, x.eps + y.eps⟩⟩
instance : Neg PGA := ⟨fun x => ⟨-x.re, -x.eps⟩⟩
instance : Sub PGA := ⟨fun x y => ⟨x.re - y.re, x.eps - y.eps⟩⟩
instance : SMul ℝ PGA := ⟨fun r x => ⟨r • x.re, r • x.eps⟩⟩
instance : Mul PGA := ⟨fun x y => ⟨x.re * y.re, x.re * y.eps + x.eps * gradeInv y.re⟩⟩

@[simp] lemma zero_re : (0 : PGA).re = 0 := rfl
@[simp] lemma zero_eps : (0 : PGA).eps = 0 := rfl
@[simp] lemma one_re : (1 : PGA).re = 1 := rfl
@[simp] lemma one_eps : (1 : PGA).eps = 0 := rfl
@[simp] lemma add_re (x y : PGA) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_eps (x y : PGA) : (x + y).eps = x.eps + y.eps := rfl
@[simp] lemma neg_re (x : PGA) : (-x).re = -x.re := rfl
@[simp] lemma neg_eps (x : PGA) : (-x).eps = -x.eps := rfl
@[simp] lemma sub_re (x y : PGA) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_eps (x y : PGA) : (x - y).eps = x.eps - y.eps := rfl
@[simp] lemma smul_re (r : ℝ) (x : PGA) : (r • x).re = r • x.re := rfl
@[simp] lemma smul_eps (r : ℝ) (x : PGA) : (r • x).eps = r • x.eps := rfl
@[simp] lemma mul_re (x y : PGA) : (x * y).re = x.re * y.re := rfl
@[simp] lemma mul_eps (x y : PGA) :
    (x * y).eps = x.re * y.eps + x.eps * gradeInv y.re := rfl

lemma mul_assoc' (x y z : PGA) : (x * y) * z = x * (y * z) := by
  ext
  · simp [mul_assoc]
  · simp only [mul_eps, mul_re, add_mul, mul_add, gradeInv_mul, mul_assoc]
    abel

lemma one_mul' (x : PGA) : 1 * x = x := by
  ext <;> simp

lemma mul_one' (x : PGA) : x * 1 = x := by
  ext <;> simp

/-- Natural algebra embedding `Cl(3,1) ↪ G(3,1,1)`. -/
def emb (a : Bi) : PGA := ⟨a, 0⟩

lemma emb_mul (a b : Bi) : emb (a * b) = emb a * emb b := by
  ext <;> simp [emb]

lemma emb_add (a b : Bi) : emb (a + b) = emb a + emb b := by
  ext <;> simp [emb]

lemma emb_smul (r : ℝ) (a : Bi) : emb (r • a) = r • emb a := by
  ext <;> simp [emb]

/-- The adjoined null vector `e₄` (`e₄² = 0`, `{e₄, e_μ} = 0`). -/
def e4 : PGA := ⟨0, 1⟩

/-- The lifted pseudoscalar `i = e₀ e₁ e₂ e₃`. -/
def ps : PGA := emb pseudoscalar

/-- The four Minkowski basis vectors lifted to `G(3,1,1)`. -/
def pe0 : PGA := emb e0
def pe1 : PGA := emb e1
def pe2 : PGA := emb e2
def pe3 : PGA := emb e3

/-- The three Lorentz boost bivectors `B₁⁺, B₂⁺, B₃⁺`. -/
def Bp1 : PGA := emb biI
def Bp2 : PGA := emb biJ
def Bp3 : PGA := emb biK

/-- The three Lorentz rotation bivectors `B₁⁻, B₂⁻, B₃⁻`. -/
def Bm1 : PGA := emb bI
def Bm2 : PGA := emb bJ
def Bm3 : PGA := emb bK

/-- The four null translation bivectors `N_μ = e₄ e_μ`. -/
def N0 : PGA := e4 * pe0
def N1 : PGA := e4 * pe1
def N2 : PGA := e4 * pe2
def N3 : PGA := e4 * pe3

/-- Lie bracket (commutator) `[X, Y] = X Y - Y X` in `G(3,1,1)`. -/
def comm (X Y : PGA) : PGA := X * Y - Y * X

/-- Fundamental relations of the adjoined null vector `e₄`:
`e₄² = 0`, `{e₄, e_μ} = 0` for `μ = 0, 1, 2, 3`, and `e₄ i = i e₄`
(so the dual map `X ↦ X i` lifts unchanged). -/
theorem e4_relations :
    e4 * e4 = 0 ∧
    e4 * pe0 + pe0 * e4 = 0 ∧
    e4 * pe1 + pe1 * e4 = 0 ∧
    e4 * pe2 + pe2 * e4 = 0 ∧
    e4 * pe3 + pe3 * e4 = 0 ∧
    e4 * ps = ps * e4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext <;> simp [e4, pe0, pe1, pe2, pe3, ps, emb])

/-- Explicit form of the four null translation bivectors: `N_μ = ⟨0, -e_μ⟩`. -/
lemma N_eq :
    N0 = ⟨0, -e0⟩ ∧ N1 = ⟨0, -e1⟩ ∧ N2 = ⟨0, -e2⟩ ∧ N3 = ⟨0, -e3⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext <;> simp [N0, N1, N2, N3, e4, pe0, pe1, pe2, pe3, emb])

/-- Strong null vanishing: every product of any two null translation bivectors vanishes,
`N_μ N_ν = 0` (in particular `[N_μ, N_ν] = 0`). -/
theorem null_strong_vanishing :
    ∀ X ∈ ({N0, N1, N2, N3} : Set PGA), ∀ Y ∈ ({N0, N1, N2, N3} : Set PGA), X * Y = 0 := by
  intro X hX Y hY
  have hX0 : X.re = 0 := by
    rcases hX with rfl | rfl | rfl | rfl <;> simp [N0, N1, N2, N3, e4, pe0, pe1, pe2, pe3, emb]
  have hY0 : Y.re = 0 := by
    rcases hY with rfl | rfl | rfl | rfl <;> simp [N0, N1, N2, N3, e4, pe0, pe1, pe2, pe3, emb]
  ext <;> simp [hX0, hY0]

/-! ### Poincaré Lie algebra `so(3,1) ⋉ ℝ^{3,1}` on the ten bivectors -/

private lemma biI_mul_e0 : biI * e0 = e1 := by
  simp [biI, e0, e1, pure, tmul_mul_tmul, qI_mul_qJ, qOne_eq_one]

private lemma e0_mul_biI : e0 * biI = -e1 := by
  simp [biI, e0, e1, pure, tmul_mul_tmul, qJ_mul_qI, qOne_eq_one, neg_tmul]

private lemma biI_mul_e1 : biI * e1 = e0 := by
  simp [biI, e0, e1, pure, tmul_mul_tmul, qI_mul_qK, qI_sq, qOne_eq_one, neg_tmul, tmul_neg]

private lemma e1_mul_biI : e1 * biI = -e0 := by
  simp [biI, e0, e1, pure, tmul_mul_tmul, qK_mul_qI, qI_sq, qOne_eq_one, tmul_neg]

private lemma biI_mul_e2 : biI * e2 = e2 * biI := by
  simp [biI, e2, pure, tmul_mul_tmul, qI_mul_qK, qK_mul_qI, qI_mul_qJ, qJ_mul_qI,
    neg_tmul, tmul_neg, neg_neg]

private lemma biI_mul_e3 : biI * e3 = e3 * biI := by
  simp [biI, e3, pure, tmul_mul_tmul, qI_mul_qK, qK_mul_qI, qI_mul_qK, qK_mul_qI,
    neg_tmul, tmul_neg, neg_neg]

private lemma bI_mul_e0 : bI * e0 = e0 * bI := by
  simp [bI, e0, pure, tmul_mul_tmul, qOne_eq_one]

private lemma bI_mul_e1 : bI * e1 = e1 * bI := by
  simp [bI, e1, pure, tmul_mul_tmul, qOne_eq_one]

private lemma bI_mul_e2 : bI * e2 = e3 := by
  simp [bI, e2, e3, pure, tmul_mul_tmul, qI_mul_qJ, qOne_eq_one]

private lemma e2_mul_bI : e2 * bI = -e3 := by
  simp [bI, e2, e3, pure, tmul_mul_tmul, qJ_mul_qI, qOne_eq_one, tmul_neg]

private lemma bI_mul_e3 : bI * e3 = -e2 := by
  simp [bI, e2, e3, pure, tmul_mul_tmul, qI_mul_qK, qOne_eq_one, tmul_neg]

private lemma e3_mul_bI : e3 * bI = e2 := by
  simp [bI, e2, e3, pure, tmul_mul_tmul, qK_mul_qI, qOne_eq_one]

/-- Lorentz algebra `so(3,1)` structure constants on `{B_a⁺, B_a⁻}`:
`[B_a⁻, B_{a+1}⁻] = 2 B_{a+2}⁻`, `[B_a⁺, B_{a+1}⁻] = 2 B_{a+2}⁺`,
and `[B_a⁺, B_{a+1}⁺] = -2 B_{a+2}⁻` (the sign separating `so(3,1)` from `so(4)`). -/
theorem lorentz_lie_brackets :
    comm Bm1 Bm2 = (2 : ℝ) • Bm3 ∧
    comm Bp1 Bm2 = (2 : ℝ) • Bp3 ∧
    comm Bp1 Bp2 = (-2 : ℝ) • Bm3 ∧
    comm Bp1 Bm1 = 0 := by
  have h1 : bI * bJ - bJ * bI = (2 : ℝ) • bK := by
    simp [bI, bJ, bK, pure, tmul_mul_tmul, qI_mul_qJ, qJ_mul_qI, tmul_neg, sub_neg_eq_add,
      two_smul]
  have h2 : biI * bJ - bJ * biI = (2 : ℝ) • biK := by
    simp [biI, bJ, biK, pure, tmul_mul_tmul, qI_mul_qJ, qJ_mul_qI, qOne_eq_one, tmul_neg,
      sub_neg_eq_add, two_smul]
  have h3 : biI * biJ - biJ * biI = (-2 : ℝ) • bK := by
    simp [biI, biJ, bK, pure, tmul_mul_tmul, qI_sq, qI_mul_qJ, qJ_mul_qI, neg_tmul, tmul_neg,
      neg_neg, sub_eq_add_neg, neg_smul, two_smul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext <;> simp [comm, Bm1, Bm2, Bm3, emb, h1]
  · ext <;> simp [comm, Bp1, Bm2, Bp3, emb, h2]
  · ext <;> simp [comm, Bp1, Bp2, Bm3, emb, h3]
  · ext <;> simp [comm, Bp1, Bm1, emb, biI_comm_bI]

/-- Faithful vector action of the Lorentz generators on the abelian translation ideal `𝔫`:
a boost mixes `N₀` and `N₁` while fixing `N₂, N₃`; a rotation turns `N₂, N₃` while fixing
`N₀, N₁`. -/
theorem poincare_translation_action :
    comm Bp1 N0 = (2 : ℝ) • N1 ∧
    comm Bp1 N1 = (2 : ℝ) • N0 ∧
    comm Bp1 N2 = 0 ∧
    comm Bp1 N3 = 0 ∧
    comm Bm1 N2 = (2 : ℝ) • N3 ∧
    comm Bm1 N3 = (-2 : ℝ) • N2 ∧
    comm Bm1 N0 = 0 ∧
    comm Bm1 N1 = 0 := by
  obtain ⟨hN0, hN1, hN2, hN3⟩ := N_eq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext
    · simp [comm, Bp1, hN0, hN1, emb]
    · simp [comm, Bp1, hN0, hN1, emb, biI_mul_e0, e0_mul_biI, two_smul]; abel
  · ext
    · simp [comm, Bp1, hN0, hN1, emb]
    · simp [comm, Bp1, hN0, hN1, emb, biI_mul_e1, e1_mul_biI, two_smul]; abel
  · ext
    · simp [comm, Bp1, hN2, emb]
    · simp [comm, Bp1, hN2, emb, biI_mul_e2]
  · ext
    · simp [comm, Bp1, hN3, emb]
    · simp [comm, Bp1, hN3, emb, biI_mul_e3]
  · ext
    · simp [comm, Bm1, hN2, hN3, emb]
    · simp [comm, Bm1, hN2, hN3, emb, bI_mul_e2, e2_mul_bI, two_smul]; abel
  · ext
    · simp [comm, Bm1, hN2, hN3, emb]
    · simp [comm, Bm1, hN2, hN3, emb, bI_mul_e3, e3_mul_bI, two_smul]
  · ext
    · simp [comm, Bm1, hN0, emb]
    · simp [comm, Bm1, hN0, emb, bI_mul_e0]
  · ext
    · simp [comm, Bm1, hN1, emb]
    · simp [comm, Bm1, hN1, emb, bI_mul_e1]

/-- Duality `X ↦ X i` is a complex structure on the Lorentz span
(`B_a⁻ i = B_a⁺`, `B_a⁺ i = -B_a⁻`). -/
theorem duality_complex_structure_lorentz :
    Bm1 * ps = Bp1 ∧ Bm2 * ps = Bp2 ∧ Bm3 * ps = Bp3 ∧
    Bp1 * ps = -Bm1 ∧ Bp2 * ps = -Bm2 ∧ Bp3 * ps = -Bm3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext <;> simp [Bm1, Bm2, Bm3, Bp1, Bp2, Bp3, ps, emb, bI, bJ, bK, biI, biJ, biK,
      pseudoscalar, pure, tmul_mul_tmul, qI_sq, qOne_eq_one, neg_tmul])

/-! ### Null translators `T(a) = 1 + (1/2) ∑ a^μ N_μ` -/

/-- Translational bivector `Ω_trans(a) = (1/2) (a₀ N₀ + a₁ N₁ + a₂ N₂ + a₃ N₃)`. -/
noncomputable def transBiv (a₀ a₁ a₂ a₃ : ℝ) : PGA :=
  (a₀ / 2) • N0 + (a₁ / 2) • N1 + (a₂ / 2) • N2 + (a₃ / 2) • N3

/-- Exact truncated exponential of a translational bivector: `T(a) = 1 + Ω_trans(a)`. -/
noncomputable def translator (a₀ a₁ a₂ a₃ : ℝ) : PGA :=
  1 + transBiv a₀ a₁ a₂ a₃

/-- Every translational bivector is nilpotent (`Ω_trans² = 0`), and translators form an
abelian group `T(a) T(b) = T(a + b)` with inverse `T(-a)`. -/
theorem translator_group_law (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    transBiv a₀ a₁ a₂ a₃ * transBiv b₀ b₁ b₂ b₃ = 0 ∧
    translator a₀ a₁ a₂ a₃ * translator b₀ b₁ b₂ b₃ =
      translator (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) ∧
    translator a₀ a₁ a₂ a₃ * translator (-a₀) (-a₁) (-a₂) (-a₃) = 1 := by
  obtain ⟨hN0, hN1, hN2, hN3⟩ := N_eq
  have hre : ∀ c₀ c₁ c₂ c₃, (transBiv c₀ c₁ c₂ c₃).re = 0 := fun c₀ c₁ c₂ c₃ => by
    simp [transBiv, hN0, hN1, hN2, hN3]
  have hnil : transBiv a₀ a₁ a₂ a₃ * transBiv b₀ b₁ b₂ b₃ = 0 := by
    ext <;> simp [hre]
  have hmul : ∀ c₀ c₁ c₂ c₃ d₀ d₁ d₂ d₃ : ℝ,
      translator c₀ c₁ c₂ c₃ * translator d₀ d₁ d₂ d₃ =
        translator (c₀ + d₀) (c₁ + d₁) (c₂ + d₂) (c₃ + d₃) := fun c₀ c₁ c₂ c₃ d₀ d₁ d₂ d₃ => by
    ext
    · simp [translator, hre]
    · simp only [translator, mul_eps, add_re, add_eps, one_re, one_eps, hre, add_zero, zero_add,
        one_mul, gradeInv_one, mul_one]
      simp only [transBiv, add_eps, smul_eps, hN0, hN1, hN2, hN3, add_div, add_smul]
      abel
  refine ⟨hnil, hmul a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃, ?_⟩
  rw [hmul a₀ a₁ a₂ a₃ (-a₀) (-a₁) (-a₂) (-a₃)]
  ext
  · simp [translator, hre]
  · simp [translator, transBiv, hN0, hN1, hN2, hN3]

/-! ### Clifford reversion, motor unitarity, and relational two-particle space -/

/-- Anti-automorphism `(a, b, c, d) ↦ (a, b, c, -d)` on the primary quaternion factor. -/
private def qPrimaryRev : Quat →ₗ[ℝ] Quat where
  toFun q := ⟨q.re, q.imI, q.imJ, -q.imK⟩
  map_add' x y := by ext <;> simp; ring
  map_smul' r x := by ext <;> simp

/-- Standard quaternion conjugation `(a, b, c, d) ↦ (a, -b, -c, -d)` on the secondary factor. -/
private def qSecondaryConj : Quat →ₗ[ℝ] Quat where
  toFun q := ⟨q.re, -q.imI, -q.imJ, -q.imK⟩
  map_add' x y := by ext <;> simp <;> ring
  map_smul' r x := by ext <;> simp

private lemma qPrimaryRev_mul (x y : Quat) :
    qPrimaryRev (x * y) = qPrimaryRev y * qPrimaryRev x := by
  ext <;> simp [qPrimaryRev] <;> ring

private lemma qSecondaryConj_mul (x y : Quat) :
    qSecondaryConj (x * y) = qSecondaryConj y * qSecondaryConj x := by
  ext <;> simp [qSecondaryConj] <;> ring

/-- Exact Clifford reversion `x ↦ x̃` on `Bi ≅ Cl(3,1)`, reversing grade-2 and grade-3
elements while fixing grade-0, grade-1, and grade-4 elements. -/
noncomputable def biRev : Bi →ₗ[ℝ] Bi :=
  TensorProduct.map qPrimaryRev qSecondaryConj

lemma biRev_tmul (p s : Quat) : biRev (p ⊗ₜ[ℝ] s) = qPrimaryRev p ⊗ₜ[ℝ] qSecondaryConj s := rfl

lemma biRev_one : biRev 1 = 1 := by
  change biRev ((1 : Quat) ⊗ₜ[ℝ] (1 : Quat)) = (1 : Quat) ⊗ₜ[ℝ] (1 : Quat)
  rw [biRev_tmul]
  have h1 : qPrimaryRev 1 = 1 := by ext <;> simp [qPrimaryRev]
  have h2 : qSecondaryConj 1 = 1 := by ext <;> simp [qSecondaryConj]
  rw [h1, h2]

lemma biRev_mul (x y : Bi) : biRev (x * y) = biRev y * biRev x := by
  induction x using TensorProduct.inductionOn with
  | tmul p₁ s₁ =>
    induction y using TensorProduct.inductionOn with
    | tmul p₂ s₂ =>
      rw [tmul_mul_tmul, biRev_tmul, biRev_tmul, biRev_tmul,
        qPrimaryRev_mul, qSecondaryConj_mul, tmul_mul_tmul]
    | add y₁ y₂ hy₁ hy₂ =>
      rw [mul_add, map_add, hy₁, hy₂, map_add, add_mul]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [add_mul, map_add, hx₁, hx₂, map_add, mul_add]

lemma biRev_invol (x : Bi) : biRev (biRev x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul p s =>
    rw [biRev_tmul, biRev_tmul]
    have hp : qPrimaryRev (qPrimaryRev p) = p := by ext <;> simp [qPrimaryRev]
    have hs : qSecondaryConj (qSecondaryConj s) = s := by ext <;> simp [qSecondaryConj]
    rw [hp, hs]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add, map_add, hx₁, hx₂]

lemma biRev_gradeInv_comm (x : Bi) : biRev (gradeInv x) = gradeInv (biRev x) := by
  have hps : biRev pseudoscalar = pseudoscalar := by
    unfold pseudoscalar pure
    rw [biRev_tmul]
    have h1 : qPrimaryRev qI = qI := by ext <;> simp [qPrimaryRev, qI]
    have h2 : qSecondaryConj qOne = qOne := by ext <;> simp [qSecondaryConj, qOne]
    rw [h1, h2]
  have hneg : biRev (-pseudoscalar) = -pseudoscalar := by rw [map_neg, hps]
  unfold gradeInv
  rw [biRev_mul, biRev_mul, hps, hneg]
  simp only [neg_mul, mul_neg, mul_assoc]

lemma biRev_e0 : biRev e0 = e0 := by
  unfold e0 pure; rw [biRev_tmul]
  have h1 : qPrimaryRev qJ = qJ := by ext <;> simp [qPrimaryRev, qJ]
  have h2 : qSecondaryConj qOne = qOne := by ext <;> simp [qSecondaryConj, qOne]
  rw [h1, h2]

lemma biRev_e1 : biRev e1 = e1 := by
  unfold e1 pure; rw [biRev_tmul]
  have h1 : qPrimaryRev qK = -qK := by ext <;> simp [qPrimaryRev, qK]
  have h2 : qSecondaryConj qI = -qI := by ext <;> simp [qSecondaryConj, qI]
  rw [h1, h2, neg_tmul, tmul_neg, neg_neg]

lemma biRev_e2 : biRev e2 = e2 := by
  unfold e2 pure; rw [biRev_tmul]
  have h1 : qPrimaryRev qK = -qK := by ext <;> simp [qPrimaryRev, qK]
  have h2 : qSecondaryConj qJ = -qJ := by ext <;> simp [qSecondaryConj, qJ]
  rw [h1, h2, neg_tmul, tmul_neg, neg_neg]

lemma biRev_e3 : biRev e3 = e3 := by
  unfold e3 pure; rw [biRev_tmul]
  have h1 : qPrimaryRev qK = -qK := by ext <;> simp [qPrimaryRev, qK]
  have h2 : qSecondaryConj qK = -qK := by ext <;> simp [qSecondaryConj, qK]
  rw [h1, h2, neg_tmul, tmul_neg, neg_neg]

/-- Clifford reversion `M ↦ M̃` lifted to `G(3,1,1)`: `(a + b e₄)~ = ã + (b̃)̂ e₄`. -/
noncomputable def rev (x : PGA) : PGA :=
  ⟨biRev x.re, gradeInv (biRev x.eps)⟩

lemma rev_mul (x y : PGA) : rev (x * y) = rev y * rev x := by
  ext
  · simp [rev, biRev_mul]
  · simp only [rev, mul_eps, mul_re, map_add, biRev_mul, gradeInv_add, gradeInv_mul,
      biRev_gradeInv_comm, gradeInv_invol]
    abel

/-- Reversion negates every null translation bivector (`Ñ_μ = -N_μ`), so
`T̃(a) = T(-a)` and every translator is unimodular (`T(a) T̃(a) = 1`). -/
theorem translator_rev_and_unitary (a₀ a₁ a₂ a₃ : ℝ) :
    rev N0 = -N0 ∧ rev N1 = -N1 ∧ rev N2 = -N2 ∧ rev N3 = -N3 ∧
    rev (translator a₀ a₁ a₂ a₃) = translator (-a₀) (-a₁) (-a₂) (-a₃) ∧
    translator a₀ a₁ a₂ a₃ * rev (translator a₀ a₁ a₂ a₃) = 1 ∧
    rev (translator a₀ a₁ a₂ a₃) * translator a₀ a₁ a₂ a₃ = 1 := by
  obtain ⟨hN0, hN1, hN2, hN3⟩ := N_eq
  have hrN0 : rev N0 = -N0 := by
    ext <;> simp [rev, hN0, biRev_e0, gradeInv_neg]
  have hrN1 : rev N1 = -N1 := by
    ext <;> simp [rev, hN1, biRev_e1, gradeInv_neg]
  have hrN2 : rev N2 = -N2 := by
    ext <;> simp [rev, hN2, biRev_e2, gradeInv_neg]
  have hrN3 : rev N3 = -N3 := by
    ext <;> simp [rev, hN3, biRev_e3, gradeInv_neg]
  have hrT : rev (translator a₀ a₁ a₂ a₃) = translator (-a₀) (-a₁) (-a₂) (-a₃) := by
    ext
    · simp [rev, translator, transBiv, hN0, hN1, hN2, hN3, biRev_one]
    · simp only [rev, translator, transBiv, add_eps, one_eps, zero_add, smul_eps,
        hN0, hN1, hN2, hN3, map_add, map_smul, map_neg, biRev_e0, biRev_e1, biRev_e2, biRev_e3,
        gradeInv_add, gradeInv_smul, gradeInv_neg, gradeInv_e0, gradeInv_e1, gradeInv_e2,
        gradeInv_e3, neg_neg, neg_div, neg_smul, smul_neg]
  refine ⟨hrN0, hrN1, hrN2, hrN3, hrT, ?_, ?_⟩
  · rw [hrT]; exact (translator_group_law a₀ a₁ a₂ a₃ 0 0 0 0).2.2
  · rw [hrT]
    have h := (translator_group_law (-a₀) (-a₁) (-a₂) (-a₃) a₀ a₁ a₂ a₃).2.1
    rw [h]
    ext
    · simp [translator, transBiv, hN0, hN1, hN2, hN3]
    · simp [translator, transBiv, hN0, hN1, hN2, hN3]

/-- Geometric motor `M = R T(a)` uniting a unimodular Lorentz rotor `R` with a null translator. -/
noncomputable def motor (R : PGA) (a₀ a₁ a₂ a₃ : ℝ) : PGA :=
  R * translator a₀ a₁ a₂ a₃

/-- Motor unitarity and relational two-particle space without a background continuum:
1. If `R R̃ = 1` and `R̃ R = 1`, every motor `M = R T(a)` is unimodular (`M M̃ = 1`, `M̃ M = 1`).
2. Between two particles sharing a rotor `R`, the relative motor `M̃_a M_b` cancels `R` and
   equals the pure displacement translator `T(b - a)`.
3. Relative motors compose transitively through a third particle:
   `(M̃_a M_b)(M̃_b M_c) = M̃_a M_c`. -/
theorem motor_unitary_and_relational_space (R : PGA)
    (hR1 : R * rev R = 1) (hR2 : rev R * R = 1)
    (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ : ℝ) :
    let Ma := motor R a₀ a₁ a₂ a₃
    let Mb := motor R b₀ b₁ b₂ b₃
    let Mc := motor R c₀ c₁ c₂ c₃
    Ma * rev Ma = 1 ∧
    rev Ma * Ma = 1 ∧
    rev Ma * Mb = translator (b₀ - a₀) (b₁ - a₁) (b₂ - a₂) (b₃ - a₃) ∧
    (rev Ma * Mb) * (rev Mb * Mc) = rev Ma * Mc := by
  intro Ma Mb Mc
  have hTa := translator_rev_and_unitary a₀ a₁ a₂ a₃
  have hTb := translator_rev_and_unitary b₀ b₁ b₂ b₃
  have hMa1 : Ma * rev Ma = 1 := by
    dsimp only [Ma, motor]
    rw [rev_mul, mul_assoc', ← mul_assoc' (translator a₀ a₁ a₂ a₃),
      hTa.2.2.2.2.2.1, one_mul', hR1]
  have hMa2 : rev Ma * Ma = 1 := by
    dsimp only [Ma, motor]
    rw [rev_mul, mul_assoc', ← mul_assoc' (rev R), hR2, one_mul', hTa.2.2.2.2.2.2]
  have hMb1 : Mb * rev Mb = 1 := by
    dsimp only [Mb, motor]
    rw [rev_mul, mul_assoc', ← mul_assoc' (translator b₀ b₁ b₂ b₃),
      hTb.2.2.2.2.2.1, one_mul', hR1]
  have hrel : rev Ma * Mb = translator (b₀ - a₀) (b₁ - a₁) (b₂ - a₂) (b₃ - a₃) := by
    dsimp only [Ma, Mb, motor]
    rw [rev_mul, mul_assoc', ← mul_assoc' (rev R), hR2, one_mul', hTa.2.2.2.2.1]
    have hmul := (translator_group_law (-a₀) (-a₁) (-a₂) (-a₃) b₀ b₁ b₂ b₃).2.1
    rw [hmul]
    congr 1 <;> ring
  have hcomp : (rev Ma * Mb) * (rev Mb * Mc) = rev Ma * Mc := by
    rw [mul_assoc', ← mul_assoc' Mb, hMb1, one_mul']
  exact ⟨hMa1, hMa2, hrel, hcomp⟩

/-! ### Scale automorphisms of the null ideal -/

/-- One-parameter null-ideal endomorphism `Σ_λ(a + b e₄) = a + (λ b) e₄`.
It is an algebra automorphism for every `λ ≠ 0` (`pga_scale_automorphism`); at `λ = 0`
it collapses the translation ideal and is not invertible. -/
def scaleAut (lam : ℝ) (x : PGA) : PGA :=
  ⟨x.re, lam • x.eps⟩

/-- `Σ_λ` rescales displacement translators linearly, including at `λ = 0`:
`Σ_λ(T(a)) = T(λ a)`. -/
lemma scaleAut_translator (lam a₀ a₁ a₂ a₃ : ℝ) :
    scaleAut lam (translator a₀ a₁ a₂ a₃) =
      translator (lam * a₀) (lam * a₁) (lam * a₂) (lam * a₃) := by
  obtain ⟨hN0, hN1, hN2, hN3⟩ := N_eq
  ext
  · simp [scaleAut, translator, transBiv, hN0, hN1, hN2, hN3]
  · simp only [scaleAut, translator, transBiv, add_eps, one_eps, zero_add,
      smul_eps, hN0, hN1, hN2, hN3, smul_add, smul_smul]
    have h0 : lam * (a₀ / 2) = lam * a₀ / 2 := by ring
    have h1 : lam * (a₁ / 2) = lam * a₁ / 2 := by ring
    have h2 : lam * (a₂ / 2) = lam * a₂ / 2 := by ring
    have h3 : lam * (a₃ / 2) = lam * a₃ / 2 := by ring
    rw [h0, h1, h2, h3]

/-- Algebraic scale-freedom of `G(3,1,1)`: for every `λ ≠ 0`, `Σ_λ` is an exact
reversion-preserving `ℝ`-algebra automorphism, fixing `Cl(3,1)` pointwise and sending
`T(a)` to `T(λ a)`. No purely algebraic invariant of `G(3,1,1)` therefore fixes a
dimensionful length. A nonzero rest mass selects one scale; see `MassCondition`. -/
theorem pga_scale_automorphism {lam : ℝ} (hlam : lam ≠ 0) :
    (∀ x y : PGA, scaleAut lam (x + y) = scaleAut lam x + scaleAut lam y) ∧
    (∀ x y : PGA, scaleAut lam (x * y) = scaleAut lam x * scaleAut lam y) ∧
    (∀ r : ℝ, ∀ x : PGA, scaleAut lam (r • x) = r • scaleAut lam x) ∧
    (∀ x : PGA, scaleAut lam⁻¹ (scaleAut lam x) = x) ∧
    (∀ a : Bi, scaleAut lam (emb a) = emb a) ∧
    (∀ x : PGA, rev (scaleAut lam x) = scaleAut lam (rev x)) ∧
    (∀ a₀ a₁ a₂ a₃ : ℝ,
      scaleAut lam (translator a₀ a₁ a₂ a₃) =
        translator (lam * a₀) (lam * a₁) (lam * a₂) (lam * a₃)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y; ext <;> simp [scaleAut, smul_add]
  · intro x y; ext
    · simp [scaleAut]
    · simp [scaleAut, smul_add, mul_smul_comm, smul_mul_assoc]
  · intro r x; ext
    · simp [scaleAut]
    · simp [scaleAut, smul_smul, mul_comm]
  · intro x; ext
    · simp [scaleAut]
    · simp [scaleAut, smul_smul, inv_mul_cancel₀ hlam]
  · intro a; ext <;> simp [scaleAut, emb]
  · intro x; ext
    · simp [scaleAut, rev]
    · simp [scaleAut, rev, map_smul, gradeInv_smul]
  · intro a₀ a₁ a₂ a₃
    exact scaleAut_translator lam a₀ a₁ a₂ a₃

/-- At `λ = 0`, `Σ_0` kills `e₄` and is not injective, so it is not an inverse scaling. -/
theorem scaleAut_zero_not_injective :
    scaleAut 0 e4 = 0 ∧ e4 ≠ 0 := by
  refine ⟨?_, ?_⟩
  · ext <;> simp [scaleAut, e4]
  · intro h
    have h1 : (1 : Bi) = 0 := by simpa [e4] using congrArg eps h
    let reLm : Quat →ₗ[ℝ] ℝ :=
      { toFun := fun q => q.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let f : Bi →ₗ[ℝ] ℝ :=
      (TensorProduct.lid ℝ ℝ).toLinearMap.comp (TensorProduct.map reLm reLm)
    have hone : f 1 = 1 := by
      rw [Algebra.TensorProduct.one_def]
      simp [f, reLm, TensorProduct.map_tmul, TensorProduct.lid_tmul]
    have hzero : f 1 = 0 := by simp [h1]
    exact one_ne_zero (hone.symm.trans hzero)

end PGA

/-! ### Parabolic Lorentz null rotor `R_null(t) = 1 + t (iI + J)` in `Cl(3,1)` -/

/-- The nilpotent parabolic Lorentz generator `K_null = iI + J = B₁⁺ + B₂⁻`. -/
def nullGen : Bi := biI + bJ

/-- The truncated parabolic Lorentz null rotor `R_null(t) = 1 + t (iI + J)`.
This is the null shear in the massless little group: a null momentum is fixed by a
parabolic copy of `ISO(2)`, not by the compact `SU(2)` that fixes a timelike rest
momentum. The shear does not split off a worldline address; that reconstruction needs
`Q(p) = -m² ≠ 0` (`PoincareMoment.massive_worldline_reconstruction`). -/
def nullRotor (t : ℝ) : Bi := 1 + t • nullGen

/-- Nilpotence `(iI + J)² = 0` and exact additive group law
`R_null(t) R_null(s) = R_null(t + s)` with inverse `R_null(-t)`. -/
theorem nullRotor_group (t s : ℝ) :
    nullGen * nullGen = 0 ∧
    nullRotor t * nullRotor s = nullRotor (t + s) ∧
    nullRotor t * nullRotor (-t) = 1 := by
  have hsq : nullGen * nullGen = 0 := by
    have hcomm : biI * bJ + bJ * biI = 0 := by
      simp [biI, bJ, pure, tmul_mul_tmul, qI_mul_qJ, qJ_mul_qI, qOne_eq_one, tmul_neg]
    calc (biI + bJ) * (biI + bJ)
        = biI * biI + bJ * bJ + (biI * bJ + bJ * biI) := by
            simp only [mul_add, add_mul]; abel
      _ = 1 + (-1) + 0 := by rw [biI_sq, bJ_sq, hcomm]
      _ = 0 := by simp
  have hmul : ∀ u v : ℝ, nullRotor u * nullRotor v = nullRotor (u + v) := fun u v => by
    unfold nullRotor
    calc (1 + u • nullGen) * (1 + v • nullGen)
        = 1 + (u + v) • nullGen + (u * v) • (nullGen * nullGen) := by
            simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
              smul_smul, add_smul, smul_add, mul_comm v u]
            abel
      _ = 1 + (u + v) • nullGen := by rw [hsq, smul_zero, add_zero]
  refine ⟨hsq, hmul t s, ?_⟩
  rw [hmul t (-t), add_neg_cancel, nullRotor, zero_smul, add_zero]

/-- Explicit Minkowski shear of the parabolic null rotor `R_null(t) X R_null(-t)` on any
usual-sector four-vector `X = x₀ e₀ + x₁ e₁ + x₂ e₂ + x₃ e₃`:
- fixes the null line `e₀ - e₃` and the transverse axis `e₂` pointwise,
- shears `e₁ ↦ e₁ + 2 t (e₀ - e₃)` and `e₀ + e₃ ↦ (e₀ + e₃) + 4 t e₁ + 4 t² (e₀ - e₃)`,
- preserves the Minkowski quadratic form `Q31`. -/
theorem nullRotor_minkowski_shear (t x₀ x₁ x₂ x₃ : ℝ) :
    let X := x₀ • e0 + x₁ • e1 + x₂ • e2 + x₃ • e3
    let x₀' := x₀ + 2 * t * x₁ + 2 * t ^ 2 * (x₀ + x₃)
    let x₁' := x₁ + 2 * t * (x₀ + x₃)
    let x₂' := x₂
    let x₃' := x₃ - 2 * t * x₁ - 2 * t ^ 2 * (x₀ + x₃)
    nullRotor t * X * nullRotor (-t) = x₀' • e0 + x₁' • e1 + x₂' • e2 + x₃' • e3 ∧
    Q31 ![x₀', x₁', x₂', x₃'] = Q31 ![x₀, x₁, x₂, x₃] := by
  have he0_l : nullGen * e0 = e1 + dual2 := by
    simp [nullGen, biI, bJ, e0, e1, dual2, pure, add_mul, tmul_mul_tmul, qI_mul_qJ, qOne_eq_one]
  have he0_r : e0 * nullGen = -e1 + dual2 := by
    simp [nullGen, biI, bJ, e0, e1, dual2, pure, mul_add, tmul_mul_tmul, qJ_mul_qI, qOne_eq_one,
      neg_tmul]
  have he1_l : nullGen * e1 = e0 - e3 := by
    simp [nullGen, biI, bJ, e0, e1, e3, pure, add_mul, tmul_mul_tmul, qI_mul_qK, qI_sq, qJ_mul_qI,
      qOne_eq_one, neg_tmul, tmul_neg, sub_eq_add_neg]
  have he1_r : e1 * nullGen = -e0 + e3 := by
    simp [nullGen, biI, bJ, e0, e1, e3, pure, mul_add, tmul_mul_tmul, qK_mul_qI, qI_sq, qI_mul_qJ,
      qOne_eq_one, tmul_neg]
  have he2_l : nullGen * e2 = e2 * nullGen := by
    simp [nullGen, biI, bJ, e2, pure, add_mul, mul_add, tmul_mul_tmul, qI_mul_qK, qK_mul_qI,
      qI_mul_qJ, qJ_mul_qI, qJ_sq, qOne_eq_one, neg_tmul, tmul_neg, neg_neg]
  have he3_l : nullGen * e3 = dual2 + e1 := by
    simp [nullGen, biI, bJ, e1, e3, dual2, pure, add_mul, tmul_mul_tmul, qI_mul_qK, qJ_mul_qK,
      qOne_eq_one, neg_tmul, tmul_neg, neg_neg]
  have he3_r : e3 * nullGen = dual2 - e1 := by
    simp [nullGen, biI, bJ, e1, e3, dual2, pure, mul_add, tmul_mul_tmul, qK_mul_qI, qK_mul_qJ,
      qOne_eq_one, tmul_neg, sub_eq_add_neg]
  have hd : dual2 * nullGen = -e0 + e3 := by
    simp only [nullGen, biI, bJ, dual2, e0, e3, pure, mul_add, tmul_mul_tmul, qJ_mul_qI,
      qJ_sq, qOne_eq_one, mul_one, neg_tmul, tmul_neg]
    abel
  have he0_2 : nullGen * e0 * nullGen = (-2 : ℝ) • (e0 - e3) := by
    rw [he0_l, add_mul, he1_r, hd]
    module
  have he1_2 : nullGen * e1 * nullGen = 0 := by
    rw [he1_l, sub_mul, he0_r, he3_r]
    abel
  have he2_2 : nullGen * e2 * nullGen = 0 := by
    rw [he2_l, mul_assoc, (nullRotor_group 0 0).1, mul_zero]
  have he3_2 : nullGen * e3 * nullGen = (-2 : ℝ) • (e0 - e3) := by
    rw [he3_l, add_mul, he1_r, hd]
    module
  have hsand : ∀ Y : Bi,
      nullRotor t * Y * nullRotor (-t) =
        Y + t • (nullGen * Y - Y * nullGen) - (t ^ 2) • (nullGen * Y * nullGen) := by
    intro Y
    unfold nullRotor
    simp only [mul_add, add_mul, one_mul, mul_one, neg_smul, smul_mul_assoc, mul_smul_comm,
      smul_smul, mul_neg, neg_mul, sq, sub_eq_add_neg, smul_add, smul_neg]
    abel
  constructor
  · rw [hsand]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm]
    rw [he0_2, he1_2, he2_2, he3_2, he0_l, he0_r, he1_l, he1_r, he2_l, he3_l, he3_r]
    module
  · rw [Q31_expand, Q31_expand]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.cons_val, Matrix.head_cons]
    ring

/-- The parabolic null rotor fixes `e₀ - e₃` and `e₂` pointwise and shears `e₁` along `e₀ - e₃`. -/
theorem nullRotor_basis_actions (t : ℝ) :
    nullRotor t * (e0 - e3) * nullRotor (-t) = e0 - e3 ∧
    nullRotor t * e2 * nullRotor (-t) = e2 ∧
    nullRotor t * e1 * nullRotor (-t) = e1 + (2 * t) • (e0 - e3) ∧
    nullRotor t * (e0 + e3) * nullRotor (-t) =
      (e0 + e3) + (4 * t) • e1 + (4 * t ^ 2) • (e0 - e3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (nullRotor_minkowski_shear t 1 0 0 (-1)).1
    have hL : (1 : ℝ) • e0 + (0 : ℝ) • e1 + (0 : ℝ) • e2 + (-1 : ℝ) • e3 = e0 - e3 := by module
    rw [hL] at h
    rw [h]; module
  · have h := (nullRotor_minkowski_shear t 0 0 1 0).1
    have hL : (0 : ℝ) • e0 + (0 : ℝ) • e1 + (1 : ℝ) • e2 + (0 : ℝ) • e3 = e2 := by module
    rw [hL] at h
    rw [h]; module
  · have h := (nullRotor_minkowski_shear t 0 1 0 0).1
    have hL : (0 : ℝ) • e0 + (1 : ℝ) • e1 + (0 : ℝ) • e2 + (0 : ℝ) • e3 = e1 := by module
    rw [hL] at h
    rw [h]; module
  · have h := (nullRotor_minkowski_shear t 1 0 0 1).1
    have hL : (1 : ℝ) • e0 + (0 : ℝ) • e1 + (0 : ℝ) • e2 + (1 : ℝ) • e3 = e0 + e3 := by module
    rw [hL] at h
    rw [h]; module

end DoubleSpacetimeTheory
