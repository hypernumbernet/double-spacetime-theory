import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DoubleSpacetimeTheory.WeakAlgebra

Formalizes the algebraic skeleton of the weak interaction in Double Spacetime Theory (DST)
on the left--right bimodule of the 16-dimensional real Clifford algebra
`Cl(3,1) ≅ Matrix (Fin 4) (Fin 4) ℝ` and on the null-excluding discrete dual lattice (`4 ∤ N`).

## Main Theorems
1. **Left-action centralizer No-Go theorem** (`lorentz_centralizer_eq_span_one_I`,
   `one_I_vol_linear_indep`):
   Every element of `Cl(3,1)` commuting with `so(3,1)` lies in `span_ℝ {1, I_vol}` (2D).
2. **Real idempotent chirality and V-A coupling** (`Gamma5_invol`, `L_vec_P_L_VA`):
   `Gamma5 X = I_vol * X * B_dual` is a Lorentz-covariant real involution whose left projector
   `P_L = (1 - Gamma5)/2` produces the grade-1 + grade-3 V-A decomposition.
3. **Exact `ℝ`-`*`-algebra isomorphism `M₂(ℂ) ≃ Z_{Cl(3,1)}(B)`** (`phiM2C_mul`,
   `phiM2C_conjTranspose`, `comm_B_iff_mem_range_phiM2C`, `centralizer_B_skew_traceless_eq_su2`):
   Hermitian conjugation maps identically to real matrix transposition, isolating
   `u(2) = su(2) ⊕ u(1)`.
4. **Spin-commuting `su(2) ⊕ u(1)`, nilpotent ladder operators `J_±`, and 4-sector rules**
   (`r1_r2_comm`, `J_plus_sq`, `J_plus_J_minus_comm`, `charge_parity_preserving`,
   `four_sector_completeness`, `VA_charged_current_target`).
5. **Discrete symmetries (`P, T_arrow, C_dual, CP`) and causal-polarity switch**
   (`Gamma5_CP`, `P_weak_flip`).
6. **Null exclusion and half-turn polarity flip** (`four_not_dvd_null_exclusion`,
   `half_turn_flips_omega`): `4 ∤ N` excludes `cos β = 0`, and the half-turn `T_{1/2}`
   flips `Ω ↦ -Ω`, separating weak flavor transitions into `J_±`.
-/

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

noncomputable section

namespace DoubleSpacetimeTheory.WeakAlgebra

open Matrix

/-- Faithful real 4×4 matrix representation of `Cl(3,1) ≅ M₄(ℝ)`. -/
abbrev Cl31 := Matrix (Fin 4) (Fin 4) ℝ

-- ============================================================================
-- 1. Cl(3,1) basis generators (signature (-, +, +, +): e0² = -1, ek² = +1)
-- ============================================================================

def e0 : Cl31 := Matrix.of fun i j =>
  match i, j with
  | 0, 2 => -1 | 1, 3 => -1
  | 2, 0 =>  1 | 3, 1 =>  1
  | _, _ =>  0

def e1 : Cl31 := Matrix.of fun i j =>
  match i, j with
  | 0, 2 =>  1 | 1, 3 =>  1
  | 2, 0 =>  1 | 3, 1 =>  1
  | _, _ =>  0

def e2 : Cl31 := Matrix.of fun i j =>
  match i, j with
  | 0, 1 =>  1 | 1, 0 =>  1
  | 2, 3 => -1 | 3, 2 => -1
  | _, _ =>  0

def e3 : Cl31 := Matrix.of fun i j =>
  match i, j with
  | 0, 0 =>  1 | 1, 1 => -1
  | 2, 2 => -1 | 3, 3 =>  1
  | _, _ =>  0

/-- Pseudoscalar volume element `I = e0 e1 e2 e3`. -/
def I_vol : Cl31 := e0 * e1 * e2 * e3

/-- Spatial bivector `B = e1 e2` realizing DST's dual involution `X ↦ X i`. -/
def B_dual : Cl31 := e1 * e2

/-- Compact `u(2) = su(2) ⊕ u(1)` generators in the right centralizer `Z_{Cl(3,1)}(B)`. -/
def T0 : Cl31 := e1 * e2
def T1 : Cl31 := e1 * e2 * e3
def T2 : Cl31 := e1 * e2 * e3 * e0
def T3 : Cl31 := e0

/-- Realization elements of discrete transformations `P`, `T_arrow`, `C_dual`. -/
def U_P : Cl31 := e0
def U_P_inv : Cl31 := -e0
def U_T : Cl31 := e1 * e2 * e3
def U_T_inv : Cl31 := -(e1 * e2 * e3)
def U_C : Cl31 := e1
def U_C_inv : Cl31 := e1

-- Fast integer lift `castZ : Matrix (Fin 4) (Fin 4) ℤ →+* Cl31` with `Finset`-free
-- direct 4×4 arithmetic so `simp only` never recurses into `Cl31Z` and kernel `rfl` closes goals.

abbrev Cl31Z := Matrix (Fin 4) (Fin 4) ℤ

def castZ : Cl31Z →+* Cl31 :=
  RingHom.mapMatrix (Int.castRingHom ℝ)

def zero4Z : Cl31Z := Matrix.of fun _ _ => 0
def one4Z : Cl31Z := Matrix.of fun i j => if i = j then 1 else 0
def neg4Z (A : Cl31Z) : Cl31Z := Matrix.of fun i j => -A i j
def add4Z (A B : Cl31Z) : Cl31Z := Matrix.of fun i j => A i j + B i j
def sub4Z (A B : Cl31Z) : Cl31Z := Matrix.of fun i j => A i j - B i j
def mul4Z (A B : Cl31Z) : Cl31Z := Matrix.of fun i j =>
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j
def trans4Z (A : Cl31Z) : Cl31Z := Matrix.of fun i j => A j i
def smul4Z (k : ℤ) (A : Cl31Z) : Cl31Z := Matrix.of fun i j => k * A i j

def eq4Z (A B : Cl31Z) : Bool :=
  A 0 0 == B 0 0 && A 0 1 == B 0 1 && A 0 2 == B 0 2 && A 0 3 == B 0 3 &&
  A 1 0 == B 1 0 && A 1 1 == B 1 1 && A 1 2 == B 1 2 && A 1 3 == B 1 3 &&
  A 2 0 == B 2 0 && A 2 1 == B 2 1 && A 2 2 == B 2 2 && A 2 3 == B 2 3 &&
  A 3 0 == B 3 0 && A 3 1 == B 3 1 && A 3 2 == B 3 2 && A 3 3 == B 3 3

private lemma fin4_ext_lemma {α : Type*} {A B : Matrix (Fin 4) (Fin 4) α}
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

private lemma fin2_ext_lemma {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  ext i j
  match i, j with
  | 0, 0 => exact h00 | 0, 1 => exact h01
  | 1, 0 => exact h10 | 1, 1 => exact h11

local macro "fin4_ext" : tactic => `(tactic| apply fin4_ext_lemma)
local macro "fin2_ext" : tactic => `(tactic| apply fin2_ext_lemma)

lemma eq_of_eq4Z {A B : Cl31Z} (h : eq4Z A B = true) : A = B := by
  simp only [eq4Z, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h00, h01⟩, h02⟩, h03⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h20⟩, h21⟩, h22⟩, h23⟩, h30⟩, h31⟩, h32⟩, h33⟩
  exact fin4_ext_lemma h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23 h30 h31 h32 h33

lemma castZ_eq_of_eq4Z {A B : Cl31Z} (h : eq4Z A B = true) : castZ A = castZ B :=
  congrArg castZ (eq_of_eq4Z h)

def e0Z : Cl31Z := Matrix.of fun i j =>
  match i, j with
  | 0, 2 => -1 | 1, 3 => -1
  | 2, 0 =>  1 | 3, 1 =>  1
  | _, _ =>  0

def e1Z : Cl31Z := Matrix.of fun i j =>
  match i, j with
  | 0, 2 =>  1 | 1, 3 =>  1
  | 2, 0 =>  1 | 3, 1 =>  1
  | _, _ =>  0

def e2Z : Cl31Z := Matrix.of fun i j =>
  match i, j with
  | 0, 1 =>  1 | 1, 0 =>  1
  | 2, 3 => -1 | 3, 2 => -1
  | _, _ =>  0

def e3Z : Cl31Z := Matrix.of fun i j =>
  match i, j with
  | 0, 0 =>  1 | 1, 1 => -1
  | 2, 2 => -1 | 3, 3 =>  1
  | _, _ =>  0

def I_volZ : Cl31Z := Matrix.of fun i j =>
  match i, j with
  | 0, 1 =>  1 | 1, 0 => -1
  | 2, 3 => -1 | 3, 2 =>  1
  | _, _ =>  0

def B_dualZ : Cl31Z := Matrix.of fun i j =>
  match i, j with
  | 0, 3 => -1 | 1, 2 => -1
  | 2, 1 =>  1 | 3, 0 =>  1
  | _, _ =>  0

def T1Z : Cl31Z := Matrix.of fun i j =>
  match i, j with
  | 0, 3 => -1 | 1, 2 =>  1
  | 2, 1 => -1 | 3, 0 =>  1
  | _, _ =>  0

def T2Z : Cl31Z := neg4Z I_volZ

lemma zero_eq_castZ : (0 : Cl31) = castZ zero4Z := by
  ext i j; simp [zero4Z, castZ, RingHom.mapMatrix_apply]

lemma one_eq_castZ : (1 : Cl31) = castZ one4Z := by
  ext i j; by_cases h : i = j <;> simp [one4Z, castZ, RingHom.mapMatrix_apply, Matrix.one_apply, h]

lemma castZ_neg (A : Cl31Z) : -castZ A = castZ (neg4Z A) := by
  ext i j; simp [neg4Z, castZ, RingHom.mapMatrix_apply]

lemma castZ_add (A B : Cl31Z) : castZ A + castZ B = castZ (add4Z A B) := by
  ext i j; simp [add4Z, castZ, RingHom.mapMatrix_apply]

lemma castZ_sub (A B : Cl31Z) : castZ A - castZ B = castZ (sub4Z A B) := by
  ext i j; simp [sub4Z, castZ, RingHom.mapMatrix_apply]

lemma castZ_mul (A B : Cl31Z) : castZ A * castZ B = castZ (mul4Z A B) := by
  ext i j
  simp only [mul4Z, castZ, RingHom.mapMatrix_apply, Matrix.mul_apply, Matrix.map_apply,
    Matrix.of_apply, Fin.sum_univ_four, eq_intCast, Int.cast_add, Int.cast_mul]

lemma castZ_transpose (A : Cl31Z) : (castZ A)ᵀ = castZ (trans4Z A) := by
  ext i j; rfl

lemma castZ_smul_two (A : Cl31Z) : (2 : ℝ) • castZ A = castZ (smul4Z 2 A) := by
  ext i j
  simp only [smul4Z, castZ, RingHom.mapMatrix_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.of_apply, eq_intCast, smul_eq_mul, Int.cast_mul, Int.cast_ofNat]

lemma castZ_smul_four (A : Cl31Z) : (4 : ℝ) • castZ A = castZ (smul4Z 4 A) := by
  ext i j
  simp only [smul4Z, castZ, RingHom.mapMatrix_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.of_apply, eq_intCast, smul_eq_mul, Int.cast_mul, Int.cast_ofNat]

lemma e0_eq_castZ : e0 = castZ e0Z := by
  fin4_ext <;>
    simp only [e0, e0Z, castZ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
               eq_intCast, Int.cast_neg, Int.cast_one, Int.cast_zero]

lemma e1_eq_castZ : e1 = castZ e1Z := by
  fin4_ext <;>
    simp only [e1, e1Z, castZ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
               eq_intCast, Int.cast_neg, Int.cast_one, Int.cast_zero]

lemma e2_eq_castZ : e2 = castZ e2Z := by
  fin4_ext <;>
    simp only [e2, e2Z, castZ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
               eq_intCast, Int.cast_neg, Int.cast_one, Int.cast_zero]

lemma e3_eq_castZ : e3 = castZ e3Z := by
  fin4_ext <;>
    simp only [e3, e3Z, castZ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
               eq_intCast, Int.cast_neg, Int.cast_one, Int.cast_zero]

lemma I_vol_eq_castZ : I_vol = castZ I_volZ := by
  simp only [I_vol, e0_eq_castZ, e1_eq_castZ, e2_eq_castZ, e3_eq_castZ, castZ_mul]
  exact castZ_eq_of_eq4Z rfl

lemma B_dual_eq_castZ : B_dual = castZ B_dualZ := by
  simp only [B_dual, e1_eq_castZ, e2_eq_castZ, castZ_mul]
  exact castZ_eq_of_eq4Z rfl

lemma T0_eq_castZ : T0 = castZ B_dualZ := B_dual_eq_castZ

lemma T1_eq_castZ : T1 = castZ T1Z := by
  simp only [T1, e1_eq_castZ, e2_eq_castZ, e3_eq_castZ, castZ_mul]
  exact castZ_eq_of_eq4Z rfl

lemma T2_eq_castZ : T2 = castZ T2Z := by
  simp only [T2, e0_eq_castZ, e1_eq_castZ, e2_eq_castZ, e3_eq_castZ, castZ_mul]
  exact castZ_eq_of_eq4Z rfl

lemma T3_eq_castZ : T3 = castZ e0Z := e0_eq_castZ
lemma U_P_eq_castZ : U_P = castZ e0Z := e0_eq_castZ
lemma U_P_inv_eq_castZ : U_P_inv = castZ (neg4Z e0Z) := by
  simp only [U_P_inv, e0_eq_castZ, castZ_neg]
lemma U_T_eq_castZ : U_T = castZ T1Z := T1_eq_castZ
lemma U_T_inv_eq_castZ : U_T_inv = castZ (neg4Z T1Z) := by
  change -T1 = _; rw [T1_eq_castZ, castZ_neg]
lemma U_C_eq_castZ : U_C = castZ e1Z := e1_eq_castZ
lemma U_C_inv_eq_castZ : U_C_inv = castZ e1Z := e1_eq_castZ

-- Explicit reduced matrix forms used in symbolic proofs (Sections 2, 7, 8).

private def m_e01 : Cl31 := Matrix.of fun i j =>
  match i, j with
  | 0, 0 => -1 | 1, 1 => -1
  | 2, 2 =>  1 | 3, 3 =>  1
  | _, _ =>  0

private def m_B : Cl31 := Matrix.of fun i j =>
  match i, j with
  | 0, 3 => -1 | 1, 2 => -1
  | 2, 1 =>  1 | 3, 0 =>  1
  | _, _ =>  0

private def m_e012 : Cl31 := Matrix.of fun i j =>
  match i, j with
  | 0, 1 => -1 | 1, 0 => -1
  | 2, 3 => -1 | 3, 2 => -1
  | _, _ =>  0

private def m_I : Cl31 := Matrix.of fun i j =>
  match i, j with
  | 0, 1 =>  1 | 1, 0 => -1
  | 2, 3 => -1 | 3, 2 =>  1
  | _, _ =>  0

private def m_T1 : Cl31 := Matrix.of fun i j =>
  match i, j with
  | 0, 3 => -1 | 1, 2 =>  1
  | 2, 1 => -1 | 3, 0 =>  1
  | _, _ =>  0

/-- Fast decision tactic for explicit 4×4 identities in `Cl(3,1)` via `Finset`-free kernel `rfl`. -/
macro "cl31_decide" : tactic =>
  `(tactic| (
    simp only [I_vol_eq_castZ, B_dual_eq_castZ, T0_eq_castZ, T1_eq_castZ, T2_eq_castZ, T3_eq_castZ,
               U_P_eq_castZ, U_P_inv_eq_castZ, U_T_eq_castZ, U_T_inv_eq_castZ,
               U_C_eq_castZ, U_C_inv_eq_castZ,
               e0_eq_castZ, e1_eq_castZ, e2_eq_castZ, e3_eq_castZ,
               zero_eq_castZ, one_eq_castZ, castZ_neg, castZ_add, castZ_sub, castZ_mul,
               castZ_transpose, castZ_smul_two, castZ_smul_four]
    try exact castZ_eq_of_eq4Z rfl))

/-- Fast componentwise ring closure for `Cl(3,1)` matrix linear combinations (avoids full `simp`). -/
macro "cl31_ring" : tactic =>
  `(tactic| (
    ext _i _j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
               Matrix.zero_apply, Matrix.one_apply, smul_eq_mul]
    ring))

private lemma e0_mul_e1_eq : e0 * e1 = m_e01 := by
  have hm : m_e01 = castZ (Matrix.of fun i j => match i, j with
      | 0, 0 => -1 | 1, 1 => -1 | 2, 2 => 1 | 3, 3 => 1 | _, _ => 0) := by
    fin4_ext <;>
      simp only [m_e01, castZ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
                 eq_intCast, Int.cast_neg, Int.cast_one, Int.cast_zero]
  rw [hm]; cl31_decide

private lemma B_dual_eq_m : B_dual = m_B := by
  have hm : m_B = castZ (Matrix.of fun i j => match i, j with
      | 0, 3 => -1 | 1, 2 => -1 | 2, 1 => 1 | 3, 0 => 1 | _, _ => 0) := by
    fin4_ext <;>
      simp only [m_B, castZ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
                 eq_intCast, Int.cast_neg, Int.cast_one, Int.cast_zero]
  rw [hm]; cl31_decide

private lemma e012_eq_m : e0 * e1 * e2 = m_e012 := by
  have hm : m_e012 = castZ (Matrix.of fun i j => match i, j with
      | 0, 1 => -1 | 1, 0 => -1 | 2, 3 => -1 | 3, 2 => -1 | _, _ => 0) := by
    fin4_ext <;>
      simp only [m_e012, castZ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
                 eq_intCast, Int.cast_neg, Int.cast_one, Int.cast_zero]
  rw [hm]; cl31_decide

private lemma I_vol_eq_m : I_vol = m_I := by
  have hm : m_I = castZ (Matrix.of fun i j => match i, j with
      | 0, 1 => 1 | 1, 0 => -1 | 2, 3 => -1 | 3, 2 => 1 | _, _ => 0) := by
    fin4_ext <;>
      simp only [m_I, castZ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
                 eq_intCast, Int.cast_neg, Int.cast_one, Int.cast_zero]
  rw [hm]; cl31_decide

private lemma T0_eq_m : T0 = m_B := B_dual_eq_m

private lemma T1_eq_m : T1 = m_T1 := by
  have hm : m_T1 = castZ (Matrix.of fun i j => match i, j with
      | 0, 3 => -1 | 1, 2 => 1 | 2, 1 => -1 | 3, 0 => 1 | _, _ => 0) := by
    fin4_ext <;>
      simp only [m_T1, castZ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
                 eq_intCast, Int.cast_neg, Int.cast_one, Int.cast_zero]
  rw [hm]; cl31_decide

/-! ### Metric, anticommutation relations, and `I_vol`, `B_dual` identities -/

theorem e0_sq : e0 * e0 = -(1 : Cl31) := by cl31_decide
theorem e1_sq : e1 * e1 = (1 : Cl31) := by cl31_decide
theorem e2_sq : e2 * e2 = (1 : Cl31) := by cl31_decide
theorem e3_sq : e3 * e3 = (1 : Cl31) := by cl31_decide

theorem e0_e1_acomm : e0 * e1 + e1 * e0 = 0 := by cl31_decide
theorem e0_e2_acomm : e0 * e2 + e2 * e0 = 0 := by cl31_decide
theorem e0_e3_acomm : e0 * e3 + e3 * e0 = 0 := by cl31_decide
theorem e1_e2_acomm : e1 * e2 + e2 * e1 = 0 := by cl31_decide
theorem e1_e3_acomm : e1 * e3 + e3 * e1 = 0 := by cl31_decide
theorem e2_e3_acomm : e2 * e3 + e3 * e2 = 0 := by cl31_decide

theorem I_vol_sq : I_vol * I_vol = -(1 : Cl31) := by cl31_decide
theorem B_dual_sq : B_dual * B_dual = -(1 : Cl31) := by cl31_decide
theorem I_vol_comm_B : I_vol * B_dual = B_dual * I_vol := by cl31_decide

theorem I_vol_acomm_e0 : I_vol * e0 = -(e0 * I_vol) := by cl31_decide
theorem I_vol_acomm_e1 : I_vol * e1 = -(e1 * I_vol) := by cl31_decide
theorem I_vol_acomm_e2 : I_vol * e2 = -(e2 * I_vol) := by cl31_decide
theorem I_vol_acomm_e3 : I_vol * e3 = -(e3 * I_vol) := by cl31_decide

theorem I_vol_comm_bv01 : I_vol * (e0 * e1) = (e0 * e1) * I_vol := by cl31_decide
theorem I_vol_comm_bv02 : I_vol * (e0 * e2) = (e0 * e2) * I_vol := by cl31_decide
theorem I_vol_comm_bv03 : I_vol * (e0 * e3) = (e0 * e3) * I_vol := by cl31_decide
theorem I_vol_comm_bv12 : I_vol * (e1 * e2) = (e1 * e2) * I_vol := by cl31_decide
theorem I_vol_comm_bv13 : I_vol * (e1 * e3) = (e1 * e3) * I_vol := by cl31_decide
theorem I_vol_comm_bv23 : I_vol * (e2 * e3) = (e2 * e3) * I_vol := by cl31_decide

-- ============================================================================
-- 2. Left-action No-Go theorem: Z_{Cl(3,1)}(so(3,1)) = span_ℝ {1, I_vol} (2D)
-- ============================================================================

/--
Every element of `Cl(3,1)` commuting with the left Lorentz bivectors `so(3,1)` lies in
`span_ℝ {1, I_vol}` (in fact, commutation with `e0*e1`, `e1*e2`, and `e2*e3` suffices).
-/
theorem lorentz_centralizer_eq_span_one_I (X : Cl31)
    (h01 : X * (e0 * e1) = (e0 * e1) * X)
    (h12 : X * (e1 * e2) = (e1 * e2) * X)
    (h23 : X * (e2 * e3) = (e2 * e3) * X) :
    ∃ a b : ℝ, X = a • (1 : Cl31) + b • I_vol := by
  refine ⟨X 0 0, X 0 1, ?_⟩
  rw [e0_mul_e1_eq] at h01
  change X * B_dual = B_dual * X at h12
  rw [B_dual_eq_m] at h12
  have c01 : ∀ i j : Fin 4, (X * m_e01) i j = (m_e01 * X) i j :=
    fun i j => congr_fun (congr_fun h01 i) j
  have c12 : ∀ i j : Fin 4, (X * m_B) i j = (m_B * X) i j :=
    fun i j => congr_fun (congr_fun h12 i) j
  have c23 : ∀ i j : Fin 4, (X * (e2 * e3)) i j = ((e2 * e3) * X) i j :=
    fun i j => congr_fun (congr_fun h23 i) j
  -- Off-diagonal 2×2 blocks vanish (commutation with e0 * e1)
  have x02 : X 0 2 = 0 := by
    have h := c01 0 2
    simp only [m_e01, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four,
      mul_zero, zero_mul, mul_one, one_mul, mul_neg, neg_mul, add_zero, zero_add] at h; linarith
  have x03 : X 0 3 = 0 := by
    have h := c01 0 3
    simp only [m_e01, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four,
      mul_zero, zero_mul, mul_one, one_mul, mul_neg, neg_mul, add_zero, zero_add] at h; linarith
  have x12 : X 1 2 = 0 := by
    have h := c01 1 2
    simp only [m_e01, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four,
      mul_zero, zero_mul, mul_one, one_mul, mul_neg, neg_mul, add_zero, zero_add] at h; linarith
  have x13 : X 1 3 = 0 := by
    have h := c01 1 3
    simp only [m_e01, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four,
      mul_zero, zero_mul, mul_one, one_mul, mul_neg, neg_mul, add_zero, zero_add] at h; linarith
  have x20 : X 2 0 = 0 := by
    have h := c01 2 0
    simp only [m_e01, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four,
      mul_zero, zero_mul, mul_one, one_mul, mul_neg, neg_mul, add_zero, zero_add] at h; linarith
  have x21 : X 2 1 = 0 := by
    have h := c01 2 1
    simp only [m_e01, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four,
      mul_zero, zero_mul, mul_one, one_mul, mul_neg, neg_mul, add_zero, zero_add] at h; linarith
  have x30 : X 3 0 = 0 := by
    have h := c01 3 0
    simp only [m_e01, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four,
      mul_zero, zero_mul, mul_one, one_mul, mul_neg, neg_mul, add_zero, zero_add] at h; linarith
  have x31 : X 3 1 = 0 := by
    have h := c01 3 1
    simp only [m_e01, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four,
      mul_zero, zero_mul, mul_one, one_mul, mul_neg, neg_mul, add_zero, zero_add] at h; linarith
  -- Complex-structure constraint inside diagonal 2×2 blocks (commutation with e2 * e3)
  have x10 : X 1 0 = -X 0 1 := by
    have h := c23 0 0
    simp only [e2, e3, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four,
      mul_zero, zero_mul, mul_one, one_mul, mul_neg, neg_mul, add_zero, zero_add] at h; linarith
  have x11 : X 1 1 = X 0 0 := by
    have h := c23 0 1
    simp only [e2, e3, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four,
      mul_zero, zero_mul, mul_one, one_mul, mul_neg, neg_mul, add_zero, zero_add] at h; linarith
  have x23' : X 2 3 = -X 3 2 := by
    have h := c23 2 2
    simp only [e2, e3, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four,
      mul_zero, zero_mul, mul_one, one_mul, mul_neg, neg_mul, add_zero, zero_add] at h; linarith
  have x22 : X 2 2 = X 3 3 := by
    have h := c23 2 3
    simp only [e2, e3, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four,
      mul_zero, zero_mul, mul_one, one_mul, mul_neg, neg_mul, add_zero, zero_add] at h; linarith
  -- Locking upper and lower 2×2 blocks (commutation with e1 * e2)
  have x32 : X 3 2 = X 0 1 := by
    have h := c12 0 2
    simp only [m_B, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four,
      mul_zero, zero_mul, mul_one, one_mul, mul_neg, neg_mul, add_zero, zero_add] at h; linarith
  have x33 : X 3 3 = X 0 0 := by
    have h := c12 0 3
    simp only [m_B, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four,
      mul_zero, zero_mul, mul_one, one_mul, mul_neg, neg_mul, add_zero, zero_add] at h; linarith
  rw [I_vol_eq_m]
  fin4_ext <;>
    simp only [m_I, Matrix.of_apply, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, mul_neg,
      add_zero, zero_add] <;>
    linarith

/-- `{1, I_vol}` is `ℝ`-linearly independent, so `dim_ℝ Z_{Cl(3,1)}(so(3,1)) = 2`. -/
theorem one_I_vol_linear_indep (a b : ℝ) (h : a • (1 : Cl31) + b • I_vol = 0) :
    a = 0 ∧ b = 0 := by
  rw [I_vol_eq_m] at h
  have h00 : a = 0 := by
    have := congr_fun (congr_fun h 0) 0
    simpa [m_I, Matrix.of_apply, Matrix.one_apply, Matrix.add_apply,
           Matrix.smul_apply, Matrix.zero_apply] using this
  have h01 : b = 0 := by
    have := congr_fun (congr_fun h 0) 1
    simpa [m_I, Matrix.of_apply, Matrix.one_apply, Matrix.add_apply,
           Matrix.smul_apply, Matrix.zero_apply] using this
  exact ⟨h00, h01⟩

-- ============================================================================
-- 3. Left-right bimodule action, real idempotent chirality Gamma5, and V-A
-- ============================================================================

/-- Left multiplication `L_A(X) = A X` (spacetime / Lorentz sector). -/
def L (A X : Cl31) : Cl31 := A * X

/-- Right multiplication `R_B(X) = X B` (internal symmetry sector). -/
def R (B X : Cl31) : Cl31 := X * B

/-- Every left action commutes identically with every right action by associativity. -/
theorem L_R_comm (A B X : Cl31) : L A (R B X) = R B (L A X) := by
  simp [L, R, Matrix.mul_assoc]

/-- Right multiplication is an anti-homomorphism: `R_A ∘ R_B = R_{B A}`. -/
theorem R_comp (A B X : Cl31) : R A (R B X) = R (B * A) X := by
  simp [R, Matrix.mul_assoc]

/-- Real idempotent chirality operator `Γ₅ = L_I ∘ R_B : X ↦ I X B`. -/
def Gamma5 (X : Cl31) : Cl31 := L I_vol (R B_dual X)

/-- Left- and right-handed chiral projectors `P_L = (1 - Γ₅)/2`, `P_R = (1 + Γ₅)/2`. -/
def P_L (X : Cl31) : Cl31 := (1 / 2 : ℝ) • (X - Gamma5 X)
def P_R (X : Cl31) : Cl31 := (1 / 2 : ℝ) • (X + Gamma5 X)

theorem Gamma5_add (X Y : Cl31) : Gamma5 (X + Y) = Gamma5 X + Gamma5 Y := by
  simp [Gamma5, L, R, Matrix.mul_add, Matrix.add_mul]

theorem Gamma5_sub (X Y : Cl31) : Gamma5 (X - Y) = Gamma5 X - Gamma5 Y := by
  simp [Gamma5, L, R, Matrix.mul_sub, Matrix.sub_mul]

theorem Gamma5_smul (c : ℝ) (X : Cl31) : Gamma5 (c • X) = c • Gamma5 X := by
  simp [Gamma5, L, R, Matrix.mul_smul, Matrix.smul_mul]

private lemma Gamma5_eq (X : Cl31) : Gamma5 X = I_vol * X * B_dual := by
  simp only [Gamma5, L, R, Matrix.mul_assoc]

/-- Over `ℝ` alone, `Γ₅² = +id` without external complexification. -/
theorem Gamma5_invol (X : Cl31) : Gamma5 (Gamma5 X) = X := by
  rw [Gamma5_eq, Gamma5_eq]
  calc
    I_vol * (I_vol * X * B_dual) * B_dual
        = (I_vol * I_vol) * X * (B_dual * B_dual) := by simp only [Matrix.mul_assoc]
    _ = (-(1 : Cl31)) * X * (-(1 : Cl31)) := by rw [I_vol_sq, B_dual_sq]
    _ = X := by simp

theorem P_L_idem (X : Cl31) : P_L (P_L X) = P_L X := by
  unfold P_L
  rw [Gamma5_smul, Gamma5_sub, Gamma5_invol]
  cl31_ring

theorem P_R_idem (X : Cl31) : P_R (P_R X) = P_R X := by
  unfold P_R
  rw [Gamma5_smul, Gamma5_add, Gamma5_invol]
  cl31_ring

theorem P_L_P_R (X : Cl31) : P_L (P_R X) = 0 := by
  unfold P_L P_R
  rw [Gamma5_smul, Gamma5_add, Gamma5_invol]
  cl31_ring

theorem P_R_P_L (X : Cl31) : P_R (P_L X) = 0 := by
  unfold P_L P_R
  rw [Gamma5_smul, Gamma5_sub, Gamma5_invol]
  cl31_ring

theorem P_L_add_P_R (X : Cl31) : P_L X + P_R X = X := by
  unfold P_L P_R
  cl31_ring

/-- `Γ₅` commutes with every left Lorentz bivector `bv`. -/
theorem Gamma5_comm_L_bivector (bv X : Cl31) (h : I_vol * bv = bv * I_vol) :
    Gamma5 (L bv X) = L bv (Gamma5 X) := by
  rw [Gamma5_eq, Gamma5_eq]
  unfold L
  calc
    I_vol * (bv * X) * B_dual = (I_vol * bv) * X * B_dual := by simp only [Matrix.mul_assoc]
    _ = (bv * I_vol) * X * B_dual := by rw [h]
    _ = bv * (I_vol * X * B_dual) := by simp only [Matrix.mul_assoc]

/-- `Γ₅` anticommutes with every left 1-vector `v`, yielding V-A coupling. -/
theorem Gamma5_acomm_L_vec (v X : Cl31) (h : I_vol * v = -(v * I_vol)) :
    Gamma5 (L v X) + L v (Gamma5 X) = 0 := by
  rw [Gamma5_eq, Gamma5_eq]
  unfold L
  have h' : I_vol * (v * X) * B_dual = -(v * (I_vol * X * B_dual)) := by
    calc
      I_vol * (v * X) * B_dual = (I_vol * v) * X * B_dual := by simp only [Matrix.mul_assoc]
      _ = (-(v * I_vol)) * X * B_dual := by rw [h]
      _ = -(v * (I_vol * X * B_dual)) := by simp [Matrix.mul_assoc]
  rw [h', neg_add_cancel]

theorem L_vec_P_L_VA (v X : Cl31) (h : I_vol * v = -(v * I_vol)) :
    L v (P_L X) = (1 / 2 : ℝ) • (L v X + L (I_vol * v) (R B_dual X)) := by
  have hvI : v * I_vol = -(I_vol * v) := by
    have := congrArg Neg.neg h
    simpa using this.symm
  unfold P_L L R
  rw [Gamma5_eq, Matrix.mul_smul, Matrix.mul_sub]
  have hterm : v * (I_vol * X * B_dual) = -((I_vol * v) * (X * B_dual)) := by
    calc
      v * (I_vol * X * B_dual) = (v * I_vol) * (X * B_dual) := by simp only [Matrix.mul_assoc]
      _ = (-(I_vol * v)) * (X * B_dual) := by rw [hvI]
      _ = -((I_vol * v) * (X * B_dual)) := by simp
  rw [hterm, sub_neg_eq_add]

-- ============================================================================
-- 4. Right centralizer u(2) = su(2) ⊕ u(1) and nilpotent ladder operators J_±
-- ============================================================================

theorem T0_sq : T0 * T0 = -(1 : Cl31) := by cl31_decide
theorem T1_sq : T1 * T1 = -(1 : Cl31) := by cl31_decide
theorem T2_sq : T2 * T2 = -(1 : Cl31) := by cl31_decide
theorem T3_sq : T3 * T3 = -(1 : Cl31) := by cl31_decide
theorem T2_eq_neg_I : T2 = -I_vol := by cl31_decide

theorem T0_comm_B : B_dual * T0 = T0 * B_dual := by cl31_decide
theorem T1_comm_B : B_dual * T1 = T1 * B_dual := by cl31_decide
theorem T2_comm_B : B_dual * T2 = T2 * B_dual := by cl31_decide
theorem T3_comm_B : B_dual * T3 = T3 * B_dual := by cl31_decide

theorem T1_T2_bracket : T2 * T1 - T1 * T2 = (2 : ℝ) • T3 := by cl31_decide
theorem T2_T3_bracket : T3 * T2 - T2 * T3 = (2 : ℝ) • T1 := by cl31_decide
theorem T3_T1_bracket : T1 * T3 - T3 * T1 = (2 : ℝ) • T2 := by cl31_decide

theorem T0_T1_comm : T0 * T1 = T1 * T0 := by cl31_decide
theorem T0_T2_comm : T0 * T2 = T2 * T0 := by cl31_decide
theorem T0_T3_comm : T0 * T3 = T3 * T0 := by cl31_decide

/-- Right-action compact generators `r_α = (1/2) R_{T_α}`. -/
def r0 (X : Cl31) : Cl31 := (1 / 2 : ℝ) • R T0 X
def r1 (X : Cl31) : Cl31 := (1 / 2 : ℝ) • R T1 X
def r2 (X : Cl31) : Cl31 := (1 / 2 : ℝ) • R T2 X
def r3 (X : Cl31) : Cl31 := (1 / 2 : ℝ) • R T3 X

theorem r1_r2_comm (X : Cl31) : r1 (r2 X) - r2 (r1 X) = r3 X := by
  unfold r1 r2 r3 R
  have h : (1 / 2 : ℝ) • (((1 / 2 : ℝ) • (X * T2)) * T1) -
           (1 / 2 : ℝ) • (((1 / 2 : ℝ) • (X * T1)) * T2) =
           (1 / 4 : ℝ) • (X * (T2 * T1 - T1 * T2)) := by
    simp only [Matrix.smul_mul, smul_smul, Matrix.mul_sub, Matrix.mul_assoc]
    cl31_ring
  rw [h, T1_T2_bracket, Matrix.mul_smul, smul_smul]
  norm_num

theorem r2_r3_comm (X : Cl31) : r2 (r3 X) - r3 (r2 X) = r1 X := by
  unfold r1 r2 r3 R
  have h : (1 / 2 : ℝ) • (((1 / 2 : ℝ) • (X * T3)) * T2) -
           (1 / 2 : ℝ) • (((1 / 2 : ℝ) • (X * T2)) * T3) =
           (1 / 4 : ℝ) • (X * (T3 * T2 - T2 * T3)) := by
    simp only [Matrix.smul_mul, smul_smul, Matrix.mul_sub, Matrix.mul_assoc]
    cl31_ring
  rw [h, T2_T3_bracket, Matrix.mul_smul, smul_smul]
  norm_num

theorem r3_r1_comm (X : Cl31) : r3 (r1 X) - r1 (r3 X) = r2 X := by
  unfold r1 r2 r3 R
  have h : (1 / 2 : ℝ) • (((1 / 2 : ℝ) • (X * T1)) * T3) -
           (1 / 2 : ℝ) • (((1 / 2 : ℝ) • (X * T3)) * T1) =
           (1 / 4 : ℝ) • (X * (T1 * T3 - T3 * T1)) := by
    simp only [Matrix.smul_mul, smul_smul, Matrix.mul_sub, Matrix.mul_assoc]
    cl31_ring
  rw [h, T3_T1_bracket, Matrix.mul_smul, smul_smul]
  norm_num

theorem r0_r1_comm (X : Cl31) : r0 (r1 X) = r1 (r0 X) := by
  unfold r0 r1 R
  simp only [Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  rw [T0_T1_comm]

theorem r0_r2_comm (X : Cl31) : r0 (r2 X) = r2 (r0 X) := by
  unfold r0 r2 R
  simp only [Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  rw [T0_T2_comm]

theorem r0_r3_comm (X : Cl31) : r0 (r3 X) = r3 (r0 X) := by
  unfold r0 r3 R
  simp only [Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  rw [T0_T3_comm]

/-- Every right-action generator commutes strictly with left Lorentz / spin actions. -/
theorem r_comm_L (T A X : Cl31) :
    (1 / 2 : ℝ) • R T (L A X) = L A ((1 / 2 : ℝ) • R T X) := by
  simp [L, R, Matrix.mul_smul, Matrix.mul_assoc]

/-! ### Hermitian weak isospin `J_a` and nilpotent ladder operators `J_±` -/

/-- Effective imaginary unit `i_eff = R_B` on the real algebra. -/
def i_eff (X : Cl31) : Cl31 := R B_dual X

theorem i_eff_sq (X : Cl31) : i_eff (i_eff X) = -X := by
  unfold i_eff R
  rw [Matrix.mul_assoc, B_dual_sq, Matrix.mul_neg, Matrix.mul_one]

def J1 (X : Cl31) : Cl31 := i_eff (r1 X)
def J2 (X : Cl31) : Cl31 := i_eff (r2 X)
def J3 (X : Cl31) : Cl31 := i_eff (r3 X)

def J_plus (X : Cl31) : Cl31 := J1 X + i_eff (J2 X)
def J_minus (X : Cl31) : Cl31 := J1 X - i_eff (J2 X)

private theorem T1_mul_B : T1 * B_dual = -e3 := by cl31_decide
private theorem T2_mul_B : T2 * B_dual = e0 * e3 := by cl31_decide
private theorem T3_mul_B : T3 * B_dual = e0 * e1 * e2 := by cl31_decide
private theorem T2_mul_B_sq : (e0 * e3) * B_dual = I_vol := by cl31_decide
private theorem e012_sq : (e0 * e1 * e2) * (e0 * e1 * e2) = (1 : Cl31) := by cl31_decide
private theorem e012_comm_B : (e0 * e1 * e2) * B_dual = B_dual * (e0 * e1 * e2) := by cl31_decide

private theorem elem_Jp_sq : (e3 - I_vol) * (e3 - I_vol) = 0 := by cl31_decide
private theorem elem_Jm_sq : (e3 + I_vol) * (e3 + I_vol) = 0 := by cl31_decide
private theorem elem_J3_Jp :
    (e3 - I_vol) * (e0 * e1 * e2) - (e0 * e1 * e2) * (e3 - I_vol) =
    (2 : ℝ) • (e3 - I_vol) := by cl31_decide
private theorem elem_J3_Jm :
    (e3 + I_vol) * (e0 * e1 * e2) - (e0 * e1 * e2) * (e3 + I_vol) =
    -((2 : ℝ) • (e3 + I_vol)) := by cl31_decide
private theorem elem_Jp_Jm_comm :
    (e3 + I_vol) * (e3 - I_vol) - (e3 - I_vol) * (e3 + I_vol) =
    (4 : ℝ) • (e0 * e1 * e2) := by cl31_decide
private theorem elem_Jp_Jm_acomm :
    (e3 + I_vol) * (e3 - I_vol) + (e3 - I_vol) * (e3 + I_vol) =
    (4 : ℝ) • (1 : Cl31) := by cl31_decide

theorem J1_eq (X : Cl31) : J1 X = -(1 / 2 : ℝ) • R e3 X := by
  unfold J1 i_eff r1 R
  rw [Matrix.smul_mul, Matrix.mul_assoc, T1_mul_B, Matrix.mul_neg, smul_neg, neg_smul]

theorem J2_eq (X : Cl31) : J2 X = (1 / 2 : ℝ) • R (e0 * e3) X := by
  unfold J2 i_eff r2 R
  rw [Matrix.smul_mul, Matrix.mul_assoc, T2_mul_B]

theorem J3_eq (X : Cl31) : J3 X = (1 / 2 : ℝ) • R (e0 * e1 * e2) X := by
  unfold J3 i_eff r3 R
  rw [Matrix.smul_mul, Matrix.mul_assoc, T3_mul_B]

/-- `J₃² = (1/4) id` (weak-isospin doublet eigenvalues `±1/2`). -/
theorem J3_sq (X : Cl31) : J3 (J3 X) = (1 / 4 : ℝ) • X := by
  rw [J3_eq, J3_eq]
  unfold R
  rw [Matrix.smul_mul, smul_smul, Matrix.mul_assoc, e012_sq, Matrix.mul_one]
  norm_num

/-- Closed form of the charged-current ladder operators: `J_± = -(1/2) R_{e3 ∓ I}`. -/
theorem J_plus_eq (X : Cl31) : J_plus X = -(1 / 2 : ℝ) • R (e3 - I_vol) X := by
  unfold J_plus
  rw [J1_eq, J2_eq]
  unfold i_eff R
  rw [Matrix.smul_mul, Matrix.mul_assoc, T2_mul_B_sq, Matrix.mul_sub]
  cl31_ring

theorem J_minus_eq (X : Cl31) : J_minus X = -(1 / 2 : ℝ) • R (e3 + I_vol) X := by
  unfold J_minus
  rw [J1_eq, J2_eq]
  unfold i_eff R
  rw [Matrix.smul_mul, Matrix.mul_assoc, T2_mul_B_sq, Matrix.mul_add]
  cl31_ring

/-- Nilpotence: `J_+² = 0` and `J_-² = 0`. -/
theorem J_plus_sq (X : Cl31) : J_plus (J_plus X) = 0 := by
  rw [J_plus_eq, J_plus_eq]
  unfold R
  simp only [Matrix.smul_mul, Matrix.mul_assoc, elem_Jp_sq, Matrix.mul_zero, smul_zero]

theorem J_minus_sq (X : Cl31) : J_minus (J_minus X) = 0 := by
  rw [J_minus_eq, J_minus_eq]
  unfold R
  simp only [Matrix.smul_mul, Matrix.mul_assoc, elem_Jm_sq, Matrix.mul_zero, smul_zero]

/-- Ladder commutation relations: `[J₃, J_+] = +J_+` and `[J₃, J_-] = -J_-`. -/
theorem J3_J_plus_comm (X : Cl31) : J3 (J_plus X) - J_plus (J3 X) = J_plus X := by
  rw [J3_eq, J_plus_eq, J_plus_eq, J3_eq]
  unfold R
  have h : (1 / 2 : ℝ) • ((-(1 / 2 : ℝ) • (X * (e3 - I_vol))) * (e0 * e1 * e2)) -
           -(1 / 2 : ℝ) • (((1 / 2 : ℝ) • (X * (e0 * e1 * e2))) * (e3 - I_vol)) =
           -(1 / 4 : ℝ) • (X * ((e3 - I_vol) * (e0 * e1 * e2) - (e0 * e1 * e2) * (e3 - I_vol))) := by
    generalize (e3 - I_vol) = A
    generalize (e0 * e1 * e2) = B
    rw [Matrix.mul_sub]
    simp only [Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h, elem_J3_Jp, Matrix.mul_smul, smul_smul]
  norm_num

theorem J3_J_minus_comm (X : Cl31) : J3 (J_minus X) - J_minus (J3 X) = -J_minus X := by
  rw [J3_eq, J_minus_eq, J_minus_eq, J3_eq]
  unfold R
  have h : (1 / 2 : ℝ) • ((-(1 / 2 : ℝ) • (X * (e3 + I_vol))) * (e0 * e1 * e2)) -
           -(1 / 2 : ℝ) • (((1 / 2 : ℝ) • (X * (e0 * e1 * e2))) * (e3 + I_vol)) =
           -(1 / 4 : ℝ) • (X * ((e3 + I_vol) * (e0 * e1 * e2) - (e0 * e1 * e2) * (e3 + I_vol))) := by
    generalize (e3 + I_vol) = A
    generalize (e0 * e1 * e2) = B
    rw [Matrix.mul_sub]
    simp only [Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h, elem_J3_Jm, Matrix.mul_neg, Matrix.mul_smul, smul_neg, smul_smul]
  ext i j
  simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- `[J_+, J_-] = 2 J₃` and `{J_+, J_-} = id`. -/
theorem J_plus_J_minus_comm (X : Cl31) : J_plus (J_minus X) - J_minus (J_plus X) = (2 : ℝ) • J3 X := by
  rw [J_plus_eq, J_minus_eq, J_minus_eq, J_plus_eq, J3_eq]
  unfold R
  have h : -(1 / 2 : ℝ) • ((-(1 / 2 : ℝ) • (X * (e3 + I_vol))) * (e3 - I_vol)) -
           -(1 / 2 : ℝ) • ((-(1 / 2 : ℝ) • (X * (e3 - I_vol))) * (e3 + I_vol)) =
           (1 / 4 : ℝ) • (X * ((e3 + I_vol) * (e3 - I_vol) - (e3 - I_vol) * (e3 + I_vol))) := by
    generalize (e3 + I_vol) = A
    generalize (e3 - I_vol) = B
    rw [Matrix.mul_sub]
    simp only [Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h, elem_Jp_Jm_comm, Matrix.mul_smul, smul_smul, smul_smul]
  norm_num

theorem J_plus_J_minus_acomm (X : Cl31) : J_plus (J_minus X) + J_minus (J_plus X) = X := by
  rw [J_plus_eq, J_minus_eq, J_minus_eq, J_plus_eq]
  unfold R
  have h : -(1 / 2 : ℝ) • ((-(1 / 2 : ℝ) • (X * (e3 + I_vol))) * (e3 - I_vol)) +
           -(1 / 2 : ℝ) • ((-(1 / 2 : ℝ) • (X * (e3 - I_vol))) * (e3 + I_vol)) =
           (1 / 4 : ℝ) • (X * ((e3 + I_vol) * (e3 - I_vol) + (e3 - I_vol) * (e3 + I_vol))) := by
    generalize (e3 + I_vol) = A
    generalize (e3 - I_vol) = B
    rw [Matrix.mul_add]
    simp only [Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h, elem_Jp_Jm_acomm, Matrix.mul_smul, smul_smul, Matrix.mul_one]
  norm_num

/-- Parity-preserving vector charge backbone: `P_L J₃ + P_R J₃ = J₃` and `[Γ₅, J₃] = 0`. -/
theorem charge_parity_preserving (X : Cl31) :
    P_L (J3 X) + P_R (J3 X) = J3 X ∧ Gamma5 (J3 X) = J3 (Gamma5 X) := by
  refine ⟨P_L_add_P_R (J3 X), ?_⟩
  rw [J3_eq, J3_eq, Gamma5_eq, Gamma5_eq]
  unfold R
  rw [Matrix.mul_smul, Matrix.smul_mul]
  refine congrArg ((1 / 2 : ℝ) • ·) ?_
  calc
    I_vol * (X * (e0 * e1 * e2)) * B_dual
        = I_vol * X * ((e0 * e1 * e2) * B_dual) := by simp only [Matrix.mul_assoc]
    _ = I_vol * X * (B_dual * (e0 * e1 * e2)) := by rw [e012_comm_B]
    _ = (I_vol * X * B_dual) * (e0 * e1 * e2) := by simp only [Matrix.mul_assoc]

-- ============================================================================
-- 5. Discrete transformations (P, T_arrow, C_dual, CP) and switch P_weak(Ω)
-- ============================================================================

/-- Bilateral conjugation of a bimodule operator `M : Cl31 → Cl31`. -/
def conjLR (UL UL_inv UR UR_inv : Cl31) (M : Cl31 → Cl31) (X : Cl31) : Cl31 :=
  UL * M (UL_inv * X * UR_inv) * UR

private theorem P_on_I : U_P * I_vol * U_P_inv = -I_vol := by cl31_decide
private theorem P_on_B : U_P_inv * B_dual * U_P = B_dual := by cl31_decide
private theorem T_on_I : U_T * I_vol * U_T_inv = -I_vol := by cl31_decide
private theorem T_on_B : U_T_inv * B_dual * U_T = B_dual := by cl31_decide
private theorem C_on_B : U_C_inv * B_dual * U_C = -B_dual := by cl31_decide

/-- Under spatial inversion `P`, `Γ₅ ↦ -Γ₅`. -/
theorem Gamma5_P (X : Cl31) :
    conjLR U_P U_P_inv U_P U_P_inv Gamma5 X = -Gamma5 X := by
  unfold conjLR
  rw [Gamma5_eq, Gamma5_eq]
  calc
    U_P * (I_vol * (U_P_inv * X * U_P_inv) * B_dual) * U_P
        = (U_P * I_vol * U_P_inv) * X * (U_P_inv * B_dual * U_P) := by simp only [Matrix.mul_assoc]
    _ = (-I_vol) * X * B_dual := by rw [P_on_I, P_on_B]
    _ = -(I_vol * X * B_dual) := by simp

/-- Under time-arrow reversal `T_arrow` (`e0 ↦ -e0`), `Γ₅ ↦ -Γ₅`. -/
theorem Gamma5_T_arrow (X : Cl31) :
    conjLR U_T U_T_inv U_T U_T_inv Gamma5 X = -Gamma5 X := by
  unfold conjLR
  rw [Gamma5_eq, Gamma5_eq]
  calc
    U_T * (I_vol * (U_T_inv * X * U_T_inv) * B_dual) * U_T
        = (U_T * I_vol * U_T_inv) * X * (U_T_inv * B_dual * U_T) := by simp only [Matrix.mul_assoc]
    _ = (-I_vol) * X * B_dual := by rw [T_on_I, T_on_B]
    _ = -(I_vol * X * B_dual) := by simp

/-- Under dual conjugation `C_dual` (`B ↦ -B`), `Γ₅ ↦ -Γ₅`. -/
theorem Gamma5_C_dual (X : Cl31) :
    conjLR 1 1 U_C U_C_inv Gamma5 X = -Gamma5 X := by
  unfold conjLR
  rw [Gamma5_eq, Gamma5_eq]
  calc
    (1 : Cl31) * (I_vol * ((1 : Cl31) * X * U_C_inv) * B_dual) * U_C
        = I_vol * X * (U_C_inv * B_dual * U_C) := by simp [Matrix.mul_assoc]
    _ = I_vol * X * (-B_dual) := by rw [C_on_B]
    _ = -(I_vol * X * B_dual) := by simp

/-- Under combined `CP`, `Γ₅` is strictly invariant. -/
theorem Gamma5_CP (X : Cl31) :
    conjLR 1 1 U_C U_C_inv (conjLR U_P U_P_inv U_P U_P_inv Gamma5) X = Gamma5 X := by
  have hP : conjLR U_P U_P_inv U_P U_P_inv Gamma5 = fun Y => -Gamma5 Y :=
    funext Gamma5_P
  rw [hP]
  unfold conjLR
  have hneg : (1 : Cl31) * (-Gamma5 ((1 : Cl31) * X * U_C_inv)) * U_C =
              -(conjLR 1 1 U_C U_C_inv Gamma5 X) := by
    simp [conjLR]
  rw [hneg, Gamma5_C_dual, neg_neg]

/-- Step-like causal-polarity chiral projector coupled to `sgn(Ω)`. -/
def P_weak (Omega : ℝ) (X : Cl31) : Cl31 :=
  if 0 ≤ Omega then P_L X else P_R X

theorem P_weak_pos {Omega : ℝ} (h : 0 < Omega) (X : Cl31) :
    P_weak Omega X = P_L X := by
  simp [P_weak, le_of_lt h]

theorem P_weak_neg {Omega : ℝ} (h : Omega < 0) (X : Cl31) :
    P_weak Omega X = P_R X := by
  simp [P_weak, not_le.mpr h]

theorem P_weak_idem (Omega : ℝ) (X : Cl31) :
    P_weak Omega (P_weak Omega X) = P_weak Omega X := by
  by_cases h : 0 ≤ Omega
  · simp [P_weak, h, P_L_idem]
  · simp [P_weak, h, P_R_idem]

/-- Away from null points (`Ω ≠ 0`), polarity inversion `Ω ↦ -Ω` switches `P_L ↔ P_R`. -/
theorem P_weak_flip {Omega : ℝ} (h : Omega ≠ 0) (X : Cl31) :
    P_weak (-Omega) X + P_weak Omega X = X := by
  rcases lt_or_gt_of_ne h with hneg | hpos
  · rw [P_weak_neg hneg, P_weak_pos (neg_pos.mpr hneg)]
    exact P_L_add_P_R X
  · rw [P_weak_pos hpos, P_weak_neg (neg_lt_zero.mpr hpos), add_comm]
    exact P_L_add_P_R X

-- ============================================================================
-- 6. Discrete dual lattice (4 ∤ N) null exclusion and half-turn T_{1/2} flip
-- ============================================================================

/-- Frame angle `β_k = 2πk / N` and signed time factor `Ω_k = cos β_k` on `ℤ/Nℤ`. -/
def frameAngle (N : ℕ) (k : ℤ) : ℝ :=
  2 * Real.pi * (k : ℝ) / (N : ℝ)

def omegaFactor (N : ℕ) (k : ℤ) : ℝ :=
  Real.cos (frameAngle N k)

/--
Null-exclusion rule: when `4 ∤ N`, no integers `k, m` satisfy `4k = N(2m + 1)`.
Hence `β_k = 2πk/N` never hits a time-reversal null barrier `(m + 1/2)π` (`cos β = 0`).
-/
theorem four_not_dvd_null_exclusion (N : ℕ) (hN : ¬ (4 ∣ N)) (k m : ℤ) :
    4 * k ≠ (N : ℤ) * (2 * m + 1) := by
  intro h
  have hr : N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 := by omega
  set q : ℤ := ((N / 4 : ℕ) : ℤ)
  have hNdecomp : (N : ℤ) = 4 * q + ((N % 4 : ℕ) : ℤ) := by
    have hdiv := Nat.div_add_mod N 4
    omega
  rw [hNdecomp] at h
  rcases hr with hr1 | hr2 | hr3
  · rw [hr1] at h
    have h1 : (4 * q + ((1 : ℕ) : ℤ)) * (2 * m + 1) =
              2 * (4 * q * m + 2 * q + m) + 1 := by push_cast; ring
    rw [h1] at h; omega
  · rw [hr2] at h
    have h2 : (4 * q + ((2 : ℕ) : ℤ)) * (2 * m + 1) =
              4 * (2 * q * m + q + m) + 2 := by push_cast; ring
    rw [h2] at h; omega
  · rw [hr3] at h
    have h3 : (4 * q + ((3 : ℕ) : ℤ)) * (2 * m + 1) =
              2 * (4 * q * m + 2 * q + 3 * m + 1) + 1 := by push_cast; ring
    rw [h3] at h; omega

/--
On the even-odd branch `N = 2M` (`M ≠ 0`), the half-turn shift `T_{1/2} : k ↦ k + M`
flips the signed time factor strictly (`Ω_{k+M} = -Ω_k`) at every lattice site.
Weak flavor transitions `W±` must therefore reside in `J_±` rather than `T_{1/2}`.
-/
theorem half_turn_flips_omega (M : ℕ) (hM : M ≠ 0) (k : ℤ) :
    omegaFactor (2 * M) (k + (M : ℤ)) = -omegaFactor (2 * M) k := by
  unfold omegaFactor frameAngle
  have hM_real : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hangle :
      2 * Real.pi * ((k + (M : ℤ) : ℤ) : ℝ) / ((2 * M : ℕ) : ℝ) =
      2 * Real.pi * (k : ℝ) / ((2 * M : ℕ) : ℝ) + Real.pi := by
    push_cast
    field_simp [hM_real]
  rw [hangle, Real.cos_add_pi]

-- ============================================================================
-- 7. Exact ℝ-*-algebra isomorphism Z_{Cl(3,1)}(B) ≅ M₂(ℂ)
-- ============================================================================

/--
Embedding `Φ : M₂(ℂ) → Cl(3,1)` defined by `Φ(A + i Y) = [[A, -Y s₁], [s₁ Y, s₁ A s₁]]`,
intertwining Hermitian conjugation `Mᴴ` with real matrix transposition `Φ(M)ᵀ`.
-/
def phiM2C (M : Matrix (Fin 2) (Fin 2) ℂ) : Cl31 :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 =>  (M 0 0).re | 0, 1 =>  (M 0 1).re | 0, 2 => -(M 0 1).im | 0, 3 => -(M 0 0).im
    | 1, 0 =>  (M 1 0).re | 1, 1 =>  (M 1 1).re | 1, 2 => -(M 1 1).im | 1, 3 => -(M 1 0).im
    | 2, 0 =>  (M 1 0).im | 2, 1 =>  (M 1 1).im | 2, 2 =>  (M 1 1).re | 2, 3 =>  (M 1 0).re
    | 3, 0 =>  (M 0 0).im | 3, 1 =>  (M 0 1).im | 3, 2 =>  (M 0 1).re | 3, 3 =>  (M 0 0).re

/-- Left inverse `Ψ : Cl(3,1) → M₂(ℂ)` (exact two-sided inverse on `Z_{Cl(3,1)}(B)`). -/
def psiCl31 (X : Cl31) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => ⟨X 0 0, -X 0 3⟩
    | 0, 1 => ⟨X 0 1, -X 0 2⟩
    | 1, 0 => ⟨X 1 0, -X 1 3⟩
    | 1, 1 => ⟨X 1 1, -X 1 2⟩

theorem phiM2C_one : phiM2C (1 : Matrix (Fin 2) (Fin 2) ℂ) = (1 : Cl31) := by
  fin4_ext <;>
    simp only [phiM2C, Matrix.of_apply, Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, neg_zero]

theorem phiM2C_add (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    phiM2C (M + N) = phiM2C M + phiM2C N := by
  fin4_ext <;>
    simp only [phiM2C, Matrix.of_apply, Matrix.add_apply, Complex.add_re, Complex.add_im] <;>
    ring

theorem phiM2C_smul_real (c : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    phiM2C ((c : ℂ) • M) = c • phiM2C M := by
  fin4_ext <;>
    simp only [phiM2C, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, mul_neg]

/-- Multiplicative homomorphism: `Φ(M N) = Φ(M) Φ(N)`. -/
theorem phiM2C_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    phiM2C (M * N) = phiM2C M * phiM2C N := by
  fin4_ext <;>
    simp only [phiM2C, Matrix.of_apply, Matrix.mul_apply,
      Fin.sum_univ_four, Fin.sum_univ_two,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;>
    ring

/-- `*-`structure preservation: `Φ(Mᴴ) = (Φ(M))ᵀ`. -/
theorem phiM2C_conjTranspose (M : Matrix (Fin 2) (Fin 2) ℂ) :
    phiM2C Mᴴ = (phiM2C M)ᵀ := by
  fin4_ext <;>
    simp only [phiM2C, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      Complex.star_def, Complex.conj_re, Complex.conj_im, neg_neg]

/-- The image of `Φ` commutes with `B_dual = e1 e2`, i.e., lands inside `Z_{Cl(3,1)}(B)`. -/
theorem phiM2C_comm_B (M : Matrix (Fin 2) (Fin 2) ℂ) :
    phiM2C M * B_dual = B_dual * phiM2C M := by
  rw [B_dual_eq_m]
  fin4_ext <;>
    simp only [phiM2C, m_B, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring

theorem psiCl31_phiM2C (M : Matrix (Fin 2) (Fin 2) ℂ) :
    psiCl31 (phiM2C M) = M := by
  fin2_ext <;>
    apply Complex.ext <;>
    simp only [psiCl31, phiM2C, Matrix.of_apply, neg_neg]

theorem phiM2C_injective : Function.Injective phiM2C := by
  intro M N h
  have := congrArg psiCl31 h
  simpa [psiCl31_phiM2C] using this

/-- Exact characterization of the centralizer: `X * B = B * X ↔ X = Φ(Ψ(X))`. -/
theorem comm_B_iff_eq_phiM2C_psiCl31 (X : Cl31) :
    X * B_dual = B_dual * X ↔ X = phiM2C (psiCl31 X) := by
  constructor
  · intro hB
    rw [B_dual_eq_m] at hB
    have c : ∀ i j : Fin 4, (X * m_B) i j = (m_B * X) i j :=
      fun i j => congr_fun (congr_fun hB i) j
    have h30 : X 3 0 = -X 0 3 := by
      have h := c 0 0
      simp only [m_B, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four,
        mul_zero, zero_mul, mul_one, one_mul, mul_neg, neg_mul, add_zero, zero_add] at h; linarith
    have h31 : X 3 1 = -X 0 2 := by
      have h := c 0 1
      simp only [m_B, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four,
        mul_zero, zero_mul, mul_one, one_mul, mul_neg, neg_mul, add_zero, zero_add] at h; linarith
    have h32 : X 3 2 = X 0 1 := by
      have h := c 0 2
      simp only [m_B, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four,
        mul_zero, zero_mul, mul_one, one_mul, mul_neg, neg_mul, add_zero, zero_add] at h; linarith
    have h33 : X 3 3 = X 0 0 := by
      have h := c 0 3
      simp only [m_B, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four,
        mul_zero, zero_mul, mul_one, one_mul, mul_neg, neg_mul, add_zero, zero_add] at h; linarith
    have h20 : X 2 0 = -X 1 3 := by
      have h := c 1 0
      simp only [m_B, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four,
        mul_zero, zero_mul, mul_one, one_mul, mul_neg, neg_mul, add_zero, zero_add] at h; linarith
    have h21 : X 2 1 = -X 1 2 := by
      have h := c 1 1
      simp only [m_B, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four,
        mul_zero, zero_mul, mul_one, one_mul, mul_neg, neg_mul, add_zero, zero_add] at h; linarith
    have h22 : X 2 2 = X 1 1 := by
      have h := c 1 2
      simp only [m_B, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four,
        mul_zero, zero_mul, mul_one, one_mul, mul_neg, neg_mul, add_zero, zero_add] at h; linarith
    have h23 : X 2 3 = X 1 0 := by
      have h := c 1 3
      simp only [m_B, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four,
        mul_zero, zero_mul, mul_one, one_mul, mul_neg, neg_mul, add_zero, zero_add] at h; linarith
    fin4_ext <;>
      simp only [phiM2C, psiCl31, Matrix.of_apply] <;>
      linarith
  · intro hX
    rw [hX]
    exact phiM2C_comm_B (psiCl31 X)

/-- Surjectivity onto `Z_{Cl(3,1)}(B)`: the centralizer equals the exact range of `Φ`. -/
theorem comm_B_iff_mem_range_phiM2C (X : Cl31) :
    X * B_dual = B_dual * X ↔ ∃ M : Matrix (Fin 2) (Fin 2) ℂ, X = phiM2C M := by
  constructor
  · intro hB
    exact ⟨psiCl31 X, (comm_B_iff_eq_phiM2C_psiCl31 X).mp hB⟩
  · rintro ⟨M, rfl⟩
    exact phiM2C_comm_B M

/-- Complex trace real and imaginary parts recovered via real traces in `Cl(3,1)`. -/
theorem trace_phiM2C_re (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (phiM2C M) = 2 * (Matrix.trace M).re := by
  simp [Matrix.trace, Matrix.diag_apply, phiM2C, Matrix.of_apply,
        Fin.sum_univ_four, Fin.sum_univ_two, Complex.add_re]
  ring

theorem trace_B_phiM2C_im (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (B_dual * phiM2C M) = -2 * (Matrix.trace M).im := by
  rw [B_dual_eq_m]
  simp [Matrix.trace, Matrix.diag_apply, m_B, phiM2C,
        Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two,
        Complex.add_im]
  ring

-- ============================================================================
-- 8. Complete 8D basis expansion and characterization of u(2) / su(2)
-- ============================================================================

/-- Standard Pauli basis `{σ₀, σ₁, σ₂, σ₃}` of `M₂(ℂ)`. -/
def pauli0 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => match i, j with | 0, 0 => 1 | 1, 1 => 1 | _, _ => 0

def pauli1 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => match i, j with | 0, 1 => 1 | 1, 0 => 1 | _, _ => 0

def pauli2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => match i, j with | 0, 1 => -Complex.I | 1, 0 => Complex.I | _, _ => 0

def pauli3 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => match i, j with | 0, 0 => 1 | 1, 1 => -1 | _, _ => 0

/-- Four symmetric (Hermitian) basis elements of `Z_{Cl(3,1)}(B)`. -/
def H0 : Cl31 := 1
def H1 : Cl31 := -(e0 * e1 * e2)
def H2 : Cl31 := e0 * e3
def H3 : Cl31 := e3

private def m_H2 : Cl31 := Matrix.of fun i j =>
  match i, j with
  | 0, 2 =>  1 | 1, 3 => -1
  | 2, 0 =>  1 | 3, 1 => -1
  | _, _ =>  0

private lemma H1_eq_m : H1 = -m_e012 := by
  unfold H1; rw [e012_eq_m]

private lemma H2_eq_m : H2 = m_H2 := by
  have hm : m_H2 = castZ (Matrix.of fun i j => match i, j with
      | 0, 2 => 1 | 1, 3 => -1 | 2, 0 => 1 | 3, 1 => -1 | _, _ => 0) := by
    fin4_ext <;>
      simp only [m_H2, castZ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        eq_intCast, Int.cast_neg, Int.cast_one, Int.cast_zero]
  unfold H2; rw [hm]; cl31_decide

theorem phiM2C_pauli0 : phiM2C pauli0 = H0 := by
  fin4_ext <;>
    simp only [phiM2C, pauli0, H0, Matrix.of_apply, Matrix.one_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, neg_zero]

theorem phiM2C_pauli1 : phiM2C pauli1 = H1 := by
  rw [H1_eq_m]
  fin4_ext <;>
    simp only [phiM2C, pauli1, m_e012, Matrix.of_apply, Matrix.neg_apply,
      Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, neg_zero, neg_neg]

theorem phiM2C_pauli2 : phiM2C pauli2 = H2 := by
  rw [H2_eq_m]
  fin4_ext <;>
    simp only [phiM2C, pauli2, m_H2, Matrix.of_apply,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im, neg_zero, neg_neg]

theorem phiM2C_pauli3 : phiM2C pauli3 = H3 := by
  fin4_ext <;>
    simp only [phiM2C, pauli3, H3, e3, Matrix.of_apply,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
      Complex.zero_re, Complex.zero_im, neg_zero]

theorem phiM2C_I_pauli0 : phiM2C (Complex.I • pauli0) = T0 := by
  rw [T0_eq_m]
  fin4_ext <;>
    simp only [phiM2C, pauli0, m_B, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      mul_one, mul_zero, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, neg_zero]

theorem phiM2C_I_pauli1 : phiM2C (Complex.I • pauli1) = T3 := by
  fin4_ext <;>
    simp only [phiM2C, pauli1, T3, e0, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      mul_one, mul_zero, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, neg_zero]

theorem phiM2C_I_pauli2 : phiM2C (Complex.I • pauli2) = I_vol := by
  rw [I_vol_eq_m]
  fin4_ext <;>
    simp only [phiM2C, pauli2, m_I, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      mul_neg, mul_zero, Complex.I_mul_I, neg_neg,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
      Complex.zero_re, Complex.zero_im, neg_zero]

theorem phiM2C_I_pauli3 : phiM2C (Complex.I • pauli3) = T1 := by
  rw [T1_eq_m]
  fin4_ext <;>
    simp only [phiM2C, pauli3, m_T1, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      mul_neg, mul_one, mul_zero,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im, neg_zero, neg_neg]

/--
Every element of `Z_{Cl(3,1)}(B)` expands explicitly as an `ℝ`-linear combination of
the 8 basis matrices `{H0, H1, H2, H3, T0, T3, I_vol, T1}`.
-/
theorem centralizer_B_basis_expansion (X : Cl31) (hB : X * B_dual = B_dual * X) :
    X = ((X 0 0 + X 1 1) / 2) • H0 +
        ((X 0 1 + X 1 0) / 2) • H1 +
        ((X 0 2 - X 1 3) / 2) • H2 +
        ((X 0 0 - X 1 1) / 2) • H3 +
        (-(X 0 3 + X 1 2) / 2) • T0 +
        (-(X 0 2 + X 1 3) / 2) • T3 +
        ((X 0 1 - X 1 0) / 2) • I_vol +
        (-(X 0 3 - X 1 2) / 2) • T1 := by
  have hphi := (comm_B_iff_eq_phiM2C_psiCl31 X).mp hB
  conv_lhs => rw [hphi]
  rw [H1_eq_m, H2_eq_m, T0_eq_m, T1_eq_m, I_vol_eq_m]
  fin4_ext <;>
    simp only [phiM2C, psiCl31, H0, H3, T3, e0, e3, m_e012, m_H2, m_B, m_T1, m_I,
      Matrix.of_apply, Matrix.one_apply, Matrix.add_apply,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
    ring

/-- `ℝ`-linear independence of `{H0, H1, H2, H3, T0, T3, I_vol, T1}` (`dim_ℝ Z(B) = 8`). -/
theorem centralizer_B_basis_linear_indep
    (c0 c1 c2 c3 d0 d1 d2 d3 : ℝ)
    (h : c0 • H0 + c1 • H1 + c2 • H2 + c3 • H3 +
         d0 • T0 + d1 • T3 + d2 • I_vol + d3 • T1 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧
    d0 = 0 ∧ d1 = 0 ∧ d2 = 0 ∧ d3 = 0 := by
  rw [H1_eq_m, H2_eq_m, T0_eq_m, T1_eq_m, I_vol_eq_m] at h
  have entry : ∀ i j : Fin 4,
      (c0 • H0 + c1 • (-m_e012) + c2 • m_H2 + c3 • H3 +
       d0 • m_B + d1 • T3 + d2 • m_I + d3 • m_T1) i j = 0 :=
    fun i j => by rw [h]; rfl
  have h00 := entry 0 0; have h11 := entry 1 1
  have h01 := entry 0 1; have h10 := entry 1 0
  have h02 := entry 0 2; have h13 := entry 1 3
  have h03 := entry 0 3; have h12 := entry 1 2
  simp only [H0, H3, T3, e0, e3, m_e012, m_H2, m_B, m_T1, m_I,
    Matrix.of_apply, Matrix.one_apply, Matrix.add_apply,
    Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_zero, mul_one, mul_neg, neg_zero, neg_neg, add_zero, zero_add]
    at h00 h11 h01 h10 h02 h13 h03 h12
  refine ⟨by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith⟩

/-- Skew-symmetry `Xᵀ = -X` isolates the exact 4D algebra `u(2)` inside `Z_{Cl(3,1)}(B)`. -/
theorem centralizer_B_skew_eq_u2 (X : Cl31)
    (hB : X * B_dual = B_dual * X) (hskew : Xᵀ = -X) :
    ∃ d0 d1 d2 d3 : ℝ, X = d0 • T0 + d1 • T3 + d2 • I_vol + d3 • T1 := by
  have hphi := (comm_B_iff_eq_phiM2C_psiCl31 X).mp hB
  have hsk : ∀ i j : Fin 4, X j i = -X i j :=
    fun i j => congr_fun (congr_fun hskew i) j
  have h00 : X 0 0 = 0 := by have := hsk 0 0; linarith
  have h11 : X 1 1 = 0 := by have := hsk 1 1; linarith
  have h10 : X 1 0 = -X 0 1 := hsk 0 1
  have h20_eq : X 2 0 = -X 1 3 := by
    have := congr_fun (congr_fun hphi 2) 0
    simpa [phiM2C, psiCl31, Matrix.of_apply] using this
  have h02_eq : X 0 2 = X 1 3 := by
    have := hsk 0 2; linarith
  refine ⟨-(X 0 3 + X 1 2) / 2, -X 1 3, X 0 1, -(X 0 3 - X 1 2) / 2, ?_⟩
  have hexp := centralizer_B_basis_expansion X hB
  rw [h00, h11, h10, h02_eq] at hexp
  simpa [sub_self, add_neg_cancel, zero_div, zero_smul, zero_add] using hexp

/-- Imposing `tr(B X) = 0` (vanishing complex trace) isolates the exact 3D algebra `su(2)`. -/
theorem centralizer_B_skew_traceless_eq_su2 (X : Cl31)
    (hB : X * B_dual = B_dual * X) (hskew : Xᵀ = -X)
    (htr : Matrix.trace (B_dual * X) = 0) :
    ∃ d1 d2 d3 : ℝ, X = d1 • T3 + d2 • I_vol + d3 • T1 := by
  rcases centralizer_B_skew_eq_u2 X hB hskew with ⟨d0, d1, d2, d3, hX⟩
  have hd0 : d0 = 0 := by
    rw [hX, B_dual_eq_m, T0_eq_m, T1_eq_m, I_vol_eq_m] at htr
    simp [Matrix.trace, Matrix.diag_apply, T3, e0, m_B, m_T1, m_I,
          Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
          Fin.sum_univ_four] at htr
    linarith
  refine ⟨d1, d2, d3, ?_⟩
  simpa [hd0, zero_smul, zero_add] using hX

-- ============================================================================
-- 9. Four-sector orthogonal decomposition and V-A charged-current selection rules
-- ============================================================================

/-- Weak-isospin up/down projectors `P_↑ = 1/2 + J₃` and `P_↓ = 1/2 - J₃`. -/
def P_up (X : Cl31) : Cl31 := (1 / 2 : ℝ) • X + J3 X
def P_dn (X : Cl31) : Cl31 := (1 / 2 : ℝ) • X - J3 X

/-- Four orthogonal chiral × weak-isospin sector projectors. -/
def P_Lu (X : Cl31) : Cl31 := P_L (P_up X)
def P_Ld (X : Cl31) : Cl31 := P_L (P_dn X)
def P_Ru (X : Cl31) : Cl31 := P_R (P_up X)
def P_Rd (X : Cl31) : Cl31 := P_R (P_dn X)

private theorem Jp_comm_B : (e3 - I_vol) * B_dual = B_dual * (e3 - I_vol) := by cl31_decide
private theorem Jm_comm_B : (e3 + I_vol) * B_dual = B_dual * (e3 + I_vol) := by cl31_decide
private theorem elem_Jp_abs_R : (e3 - I_vol) * (e0 * e1 * e2) = e3 - I_vol := by cl31_decide
private theorem elem_Jp_abs_L : (e0 * e1 * e2) * (e3 - I_vol) = -(e3 - I_vol) := by cl31_decide
private theorem elem_Jm_abs_R : (e3 + I_vol) * (e0 * e1 * e2) = -(e3 + I_vol) := by cl31_decide
private theorem elem_Jm_abs_L : (e0 * e1 * e2) * (e3 + I_vol) = e3 + I_vol := by cl31_decide

/-- `P_↑ = J_+ J_-` and `P_↓ = J_- J_+`. -/
theorem J_plus_J_minus_eq_P_up (X : Cl31) : J_plus (J_minus X) = P_up X := by
  have hc := J_plus_J_minus_comm X
  have ha := J_plus_J_minus_acomm X
  unfold P_up
  ext i j
  have h1 := congr_fun (congr_fun hc i) j
  have h2 := congr_fun (congr_fun ha i) j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
  linarith

theorem J_minus_J_plus_eq_P_dn (X : Cl31) : J_minus (J_plus X) = P_dn X := by
  have hc := J_plus_J_minus_comm X
  have ha := J_plus_J_minus_acomm X
  unfold P_dn
  ext i j
  have h1 := congr_fun (congr_fun hc i) j
  have h2 := congr_fun (congr_fun ha i) j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
  linarith

theorem P_up_add_P_dn (X : Cl31) : P_up X + P_dn X = X := by
  unfold P_up P_dn
  cl31_ring

theorem P_up_idem (X : Cl31) : P_up (P_up X) = P_up X := by
  rw [← J_plus_J_minus_eq_P_up, ← J_plus_J_minus_eq_P_up]
  have h' : J_minus (J_plus (J_minus X)) = J_minus X := by
    have ha := J_plus_J_minus_acomm (J_minus X)
    have hz : J_plus (J_minus (J_minus X)) = 0 := by
      rw [J_minus_sq, J_plus_eq]; unfold R; simp
    rw [hz, zero_add] at ha
    exact ha
  rw [h']

theorem P_dn_idem (X : Cl31) : P_dn (P_dn X) = P_dn X := by
  rw [← J_minus_J_plus_eq_P_dn, ← J_minus_J_plus_eq_P_dn]
  have h' : J_plus (J_minus (J_plus X)) = J_plus X := by
    have ha := J_plus_J_minus_acomm (J_plus X)
    have hz : J_minus (J_plus (J_plus X)) = 0 := by
      rw [J_plus_sq, J_minus_eq]; unfold R; simp
    rw [hz, add_zero] at ha
    exact ha
  rw [h']

theorem P_up_P_dn (X : Cl31) : P_up (P_dn X) = 0 := by
  rw [← J_plus_J_minus_eq_P_up, ← J_minus_J_plus_eq_P_dn, J_minus_sq, J_plus_eq]
  unfold R; simp

theorem P_dn_P_up (X : Cl31) : P_dn (P_up X) = 0 := by
  rw [← J_minus_J_plus_eq_P_dn, ← J_plus_J_minus_eq_P_up, J_plus_sq, J_minus_eq]
  unfold R; simp

/-- Charged-current ladder operators `J_±` commute strictly with `Γ₅` (and `P_L`, `P_R`). -/
theorem Gamma5_comm_J_plus (X : Cl31) : Gamma5 (J_plus X) = J_plus (Gamma5 X) := by
  rw [J_plus_eq, J_plus_eq, Gamma5_eq, Gamma5_eq]
  unfold R
  rw [Matrix.mul_smul, Matrix.smul_mul]
  refine congrArg ((-(1 / 2 : ℝ)) • ·) ?_
  calc
    I_vol * (X * (e3 - I_vol)) * B_dual
        = I_vol * X * ((e3 - I_vol) * B_dual) := by simp only [Matrix.mul_assoc]
    _ = I_vol * X * (B_dual * (e3 - I_vol)) := by rw [Jp_comm_B]
    _ = (I_vol * X * B_dual) * (e3 - I_vol) := by simp only [Matrix.mul_assoc]

theorem Gamma5_comm_J_minus (X : Cl31) : Gamma5 (J_minus X) = J_minus (Gamma5 X) := by
  rw [J_minus_eq, J_minus_eq, Gamma5_eq, Gamma5_eq]
  unfold R
  rw [Matrix.mul_smul, Matrix.smul_mul]
  refine congrArg ((-(1 / 2 : ℝ)) • ·) ?_
  calc
    I_vol * (X * (e3 + I_vol)) * B_dual
        = I_vol * X * ((e3 + I_vol) * B_dual) := by simp only [Matrix.mul_assoc]
    _ = I_vol * X * (B_dual * (e3 + I_vol)) := by rw [Jm_comm_B]
    _ = (I_vol * X * B_dual) * (e3 + I_vol) := by simp only [Matrix.mul_assoc]

theorem P_L_comm_J_plus (X : Cl31) : P_L (J_plus X) = J_plus (P_L X) := by
  unfold P_L
  rw [Gamma5_comm_J_plus, J_plus_eq, J_plus_eq, J_plus_eq]
  unfold R
  rw [Matrix.smul_mul, Matrix.sub_mul]
  cl31_ring

theorem P_R_comm_J_plus (X : Cl31) : P_R (J_plus X) = J_plus (P_R X) := by
  unfold P_R
  rw [Gamma5_comm_J_plus, J_plus_eq, J_plus_eq, J_plus_eq]
  unfold R
  rw [Matrix.smul_mul, Matrix.add_mul]
  cl31_ring

theorem P_L_comm_P_up (X : Cl31) : P_L (P_up X) = P_up (P_L X) := by
  have hG := (charge_parity_preserving X).2
  unfold P_L P_up
  rw [Gamma5_add, Gamma5_smul, hG, J3_eq, J3_eq, J3_eq]
  unfold R
  rw [Matrix.smul_mul, Matrix.sub_mul]
  cl31_ring

theorem P_R_comm_P_up (X : Cl31) : P_R (P_up X) = P_up (P_R X) := by
  have hG := (charge_parity_preserving X).2
  unfold P_R P_up
  rw [Gamma5_add, Gamma5_smul, hG, J3_eq, J3_eq, J3_eq]
  unfold R
  rw [Matrix.smul_mul, Matrix.add_mul]
  cl31_ring

/-- Four-sector completeness: `Cl(3,1) = V_{L,↑} ⊕ V_{L,↓} ⊕ V_{R,↑} ⊕ V_{R,↓}`. -/
theorem four_sector_completeness (X : Cl31) :
    P_Lu X + P_Ld X + P_Ru X + P_Rd X = X := by
  unfold P_Lu P_Ld P_Ru P_Rd
  have hL : P_L (P_up X) + P_L (P_dn X) = P_L X := by
    unfold P_L
    rw [← smul_add, ← add_sub_add_comm, ← Gamma5_add, P_up_add_P_dn]
  have hR : P_R (P_up X) + P_R (P_dn X) = P_R X := by
    unfold P_R
    rw [← smul_add, ← add_add_add_comm, ← Gamma5_add, P_up_add_P_dn]
  calc
    P_L (P_up X) + P_L (P_dn X) + P_R (P_up X) + P_R (P_dn X)
        = (P_L (P_up X) + P_L (P_dn X)) + (P_R (P_up X) + P_R (P_dn X)) := by abel
    _ = P_L X + P_R X := by rw [hL, hR]
    _ = X := P_L_add_P_R X

/-! ### Charged-current `J_±` absorption and selection rules -/

theorem J3_J_plus_eq (X : Cl31) : J3 (J_plus X) = (1 / 2 : ℝ) • J_plus X := by
  rw [J3_eq, J_plus_eq]
  unfold R
  rw [Matrix.smul_mul, smul_smul, Matrix.mul_assoc, elem_Jp_abs_R]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

theorem J_plus_J3_eq (X : Cl31) : J_plus (J3 X) = -(1 / 2 : ℝ) • J_plus X := by
  rw [J_plus_eq (J3 X), J_plus_eq X, J3_eq]
  unfold R
  rw [Matrix.smul_mul, smul_smul, Matrix.mul_assoc, elem_Jp_abs_L,
      Matrix.mul_neg, smul_neg]
  ext i j
  simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem J3_J_minus_eq (X : Cl31) : J3 (J_minus X) = -(1 / 2 : ℝ) • J_minus X := by
  rw [J3_eq, J_minus_eq]
  unfold R
  rw [Matrix.smul_mul, smul_smul, Matrix.mul_assoc, elem_Jm_abs_R,
      Matrix.mul_neg, smul_neg]
  ext i j
  simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem J_minus_J3_eq (X : Cl31) : J_minus (J3 X) = (1 / 2 : ℝ) • J_minus X := by
  rw [J_minus_eq (J3 X), J_minus_eq X, J3_eq]
  unfold R
  rw [Matrix.smul_mul, smul_smul, Matrix.mul_assoc, elem_Jm_abs_L]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

/-- `J_+` raises the down component into the up sector and annihilates the up sector. -/
theorem P_up_J_plus (X : Cl31) : P_up (J_plus X) = J_plus X := by
  unfold P_up; rw [J3_J_plus_eq]; cl31_ring

theorem P_dn_J_plus (X : Cl31) : P_dn (J_plus X) = 0 := by
  unfold P_dn; rw [J3_J_plus_eq]; ext i j; simp

theorem J_plus_P_up (X : Cl31) : J_plus (P_up X) = 0 := by
  have hj := J_plus_J3_eq X
  rw [J_plus_eq] at hj
  unfold P_up
  rw [J_plus_eq]
  unfold R at hj ⊢
  rw [Matrix.add_mul, Matrix.smul_mul, smul_add, hj, J_plus_eq]
  unfold R
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  ring

theorem J_plus_P_dn (X : Cl31) : J_plus (P_dn X) = J_plus X := by
  have hj := J_plus_J3_eq X
  rw [J_plus_eq] at hj
  unfold P_dn
  rw [J_plus_eq]
  unfold R at hj ⊢
  rw [Matrix.sub_mul, Matrix.smul_mul, smul_sub, hj, J_plus_eq]
  unfold R
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Left-handed charged current `P_L J_+` annihilates both the right-handed and up sectors. -/
theorem W_plus_L_annihilates_right (X : Cl31) : P_L (J_plus (P_R X)) = 0 := by
  rw [← P_R_comm_J_plus, P_L_P_R]

theorem W_plus_L_annihilates_up (X : Cl31) : P_L (J_plus (P_up X)) = 0 := by
  rw [J_plus_P_up]
  unfold P_L Gamma5 L R; simp

/-- Any vector-coupled V-A charged current `L_v P_L J_+` lands strictly in `V_{R,↑}`. -/
theorem VA_charged_current_target (v X : Cl31) (hv : I_vol * v = -(v * I_vol)) :
    P_Ru (L v (P_L (J_plus X))) = L v (P_L (J_plus X)) := by
  have hPL_Lv : P_R (L v (P_L (J_plus X))) = L v (P_L (J_plus X)) := by
    have hG : Gamma5 (L v (P_L (J_plus X))) = -L v (Gamma5 (P_L (J_plus X))) := by
      have h := Gamma5_acomm_L_vec v (P_L (J_plus X)) hv
      exact eq_neg_of_add_eq_zero_left h
    have hG_PL : Gamma5 (P_L (J_plus X)) = -P_L (J_plus X) := by
      unfold P_L; rw [Gamma5_smul, Gamma5_sub, Gamma5_invol]; cl31_ring
    unfold P_R
    rw [hG, hG_PL]
    unfold L
    rw [Matrix.mul_neg, neg_neg]
    cl31_ring
  have hPup_Lv : P_up (L v (P_L (J_plus X))) = L v (P_L (J_plus X)) := by
    have hcomm : P_up (L v (P_L (J_plus X))) = L v (P_up (P_L (J_plus X))) := by
      unfold P_up; rw [J3_eq, J3_eq]; unfold L R
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]
    rw [hcomm, ← P_L_comm_P_up, P_up_J_plus]
  unfold P_Ru
  rw [hPup_Lv, hPL_Lv]

-- ============================================================================
-- 10. Chiral electroweak algebra su(2)_L ⊕ u(1)_Y, sterile ν_R, and anomalies
-- ============================================================================

/-- Left-handed weak-isospin generators `T_L^a = P_L J_a` and right-handed isospin `Y_R = P_R J_3`. -/
def T_L1 (X : Cl31) : Cl31 := P_L (J1 X)
def T_L2 (X : Cl31) : Cl31 := P_L (J2 X)
def T_L3 (X : Cl31) : Cl31 := P_L (J3 X)
def Y_R (X : Cl31) : Cl31 := P_R (J3 X)

/-- Weak hypercharge `Y(y₀) = P_R J₃ + y₀ id`, electric charge `Q(y₀) = J₃ + y₀ id`,
and neutral-current operator `Q_Z(s_W², y₀) = T_L³ - s_W² Q(y₀)`. -/
def Y_op (y0 : ℝ) (X : Cl31) : Cl31 := Y_R X + y0 • X
def Q_op (y0 : ℝ) (X : Cl31) : Cl31 := J3 X + y0 • X
def Q_Z (sw2 y0 : ℝ) (X : Cl31) : Cl31 := T_L3 X - sw2 • Q_op y0 X

private theorem e3_comm_B : e3 * B_dual = B_dual * e3 := by cl31_decide
private theorem e03_comm_B : (e0 * e3) * B_dual = B_dual * (e0 * e3) := by cl31_decide
private theorem elem_J1_J2_comm :
    (e0 * e3) * e3 - e3 * (e0 * e3) = (2 : ℝ) • e0 := by cl31_decide
private theorem elem_J2_J3_comm :
    (e0 * e1 * e2) * (e0 * e3) - (e0 * e3) * (e0 * e1 * e2) = -((2 : ℝ) • (e1 * e2 * e3)) := by
  cl31_decide
private theorem elem_J3_J1_comm :
    e3 * (e0 * e1 * e2) - (e0 * e1 * e2) * e3 = -((2 : ℝ) • (e0 * e1 * e2 * e3)) := by
  cl31_decide
private theorem e0_mul_B : e0 * B_dual = e0 * e1 * e2 := by cl31_decide
private theorem e123_mul_B : (e1 * e2 * e3) * B_dual = -e3 := by cl31_decide
private theorem I_mul_B : I_vol * B_dual = -(e0 * e3) := by cl31_decide

theorem Gamma5_comm_J1 (X : Cl31) : Gamma5 (J1 X) = J1 (Gamma5 X) := by
  rw [J1_eq, J1_eq, Gamma5_eq, Gamma5_eq]; unfold R
  rw [Matrix.mul_smul, Matrix.smul_mul]
  refine congrArg ((-(1 / 2 : ℝ)) • ·) ?_
  calc I_vol * (X * e3) * B_dual = I_vol * X * (e3 * B_dual) := by simp only [Matrix.mul_assoc]
    _ = I_vol * X * (B_dual * e3) := by rw [e3_comm_B]
    _ = (I_vol * X * B_dual) * e3 := by simp only [Matrix.mul_assoc]

theorem Gamma5_comm_J2 (X : Cl31) : Gamma5 (J2 X) = J2 (Gamma5 X) := by
  rw [J2_eq, J2_eq, Gamma5_eq, Gamma5_eq]; unfold R
  rw [Matrix.mul_smul, Matrix.smul_mul]
  refine congrArg ((1 / 2 : ℝ) • ·) ?_
  calc I_vol * (X * (e0 * e3)) * B_dual
      = I_vol * X * ((e0 * e3) * B_dual) := by simp only [Matrix.mul_assoc]
    _ = I_vol * X * (B_dual * (e0 * e3)) := by rw [e03_comm_B]
    _ = (I_vol * X * B_dual) * (e0 * e3) := by simp only [Matrix.mul_assoc]

theorem P_L_comm_J1 (X : Cl31) : P_L (J1 X) = J1 (P_L X) := by
  unfold P_L; rw [Gamma5_comm_J1, J1_eq, J1_eq, J1_eq]; unfold R
  rw [Matrix.smul_mul, Matrix.sub_mul]; cl31_ring

theorem P_L_comm_J2 (X : Cl31) : P_L (J2 X) = J2 (P_L X) := by
  unfold P_L; rw [Gamma5_comm_J2, J2_eq, J2_eq, J2_eq]; unfold R
  rw [Matrix.smul_mul, Matrix.sub_mul]; cl31_ring

theorem P_L_comm_J3 (X : Cl31) : P_L (J3 X) = J3 (P_L X) := by
  have hG := (charge_parity_preserving X).2
  unfold P_L; rw [hG, J3_eq, J3_eq, J3_eq]; unfold R
  rw [Matrix.smul_mul, Matrix.sub_mul]; cl31_ring

theorem P_R_comm_J1 (X : Cl31) : P_R (J1 X) = J1 (P_R X) := by
  unfold P_R; rw [Gamma5_comm_J1, J1_eq, J1_eq, J1_eq]; unfold R
  rw [Matrix.smul_mul, Matrix.add_mul]; cl31_ring

theorem P_R_comm_J2 (X : Cl31) : P_R (J2 X) = J2 (P_R X) := by
  unfold P_R; rw [Gamma5_comm_J2, J2_eq, J2_eq, J2_eq]; unfold R
  rw [Matrix.smul_mul, Matrix.add_mul]; ext i j; simp

theorem P_R_comm_J3 (X : Cl31) : P_R (J3 X) = J3 (P_R X) := by
  have hG := (charge_parity_preserving X).2
  unfold P_R; rw [hG, J3_eq, J3_eq, J3_eq]; unfold R
  rw [Matrix.smul_mul, Matrix.add_mul]; ext i j; simp

/-- Right-handed states are strict `SU(2)_L` singlets: `T_L^a P_R = 0`. -/
theorem T_L_annihilates_R (X : Cl31) :
    T_L1 (P_R X) = 0 ∧ T_L2 (P_R X) = 0 ∧ T_L3 (P_R X) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold T_L1; rw [← P_R_comm_J1, P_L_P_R]
  · unfold T_L2; rw [← P_R_comm_J2, P_L_P_R]
  · unfold T_L3; rw [← P_R_comm_J3, P_L_P_R]

/-- Exact commutation `[su(2)_L, u(1)_Y] = 0` inside `End(Cl(3,1))`. -/
theorem T_L_comm_Y_R (X : Cl31) :
    T_L1 (Y_R X) = Y_R (T_L1 X) ∧
    T_L2 (Y_R X) = Y_R (T_L2 X) ∧
    T_L3 (Y_R X) = Y_R (T_L3 X) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold T_L1 Y_R; rw [← P_R_comm_J1, P_L_P_R, ← P_L_comm_J3, P_R_P_L]
  · unfold T_L2 Y_R; rw [← P_R_comm_J2, P_L_P_R, ← P_L_comm_J3, P_R_P_L]
  · unfold T_L3 Y_R; rw [← P_R_comm_J3, P_L_P_R, ← P_L_comm_J3, P_R_P_L]

/-- Exact Gell-Mann--Nishijima relation `T_L³ + Y(y₀) = Q(y₀)` (pure vector charge). -/
theorem gell_mann_nishijima (y0 : ℝ) (X : Cl31) :
    T_L3 X + Y_op y0 X = Q_op y0 X := by
  unfold T_L3 Y_op Y_R Q_op
  rw [← add_assoc, P_L_add_P_R]

/-- Exact `su(2)_L` Lie brackets `[T_L^a, T_L^b] = i_eff ε_{abc} T_L^c`. -/
theorem J1_J2_comm (X : Cl31) : J1 (J2 X) - J2 (J1 X) = i_eff (J3 X) := by
  rw [J1_eq, J2_eq, J2_eq, J1_eq, J3_eq]; unfold i_eff R
  have h : -(1 / 2 : ℝ) • (((1 / 2 : ℝ) • (X * (e0 * e3))) * e3) -
           (1 / 2 : ℝ) • ((-(1 / 2 : ℝ) • (X * e3)) * (e0 * e3)) =
           -(1 / 4 : ℝ) • (X * ((e0 * e3) * e3 - e3 * (e0 * e3))) := by
    generalize (e0 * e3) = A
    rw [Matrix.mul_sub]; simp only [Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have h2 : (e0 * e1 * e2) * B_dual = -e0 := by cl31_decide
  rw [h, elem_J1_J2_comm, Matrix.mul_smul, smul_smul, Matrix.smul_mul, Matrix.mul_assoc, h2,
      Matrix.mul_neg, smul_neg]
  ext i j; simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring

theorem T_L1_T_L2_comm (X : Cl31) :
    T_L1 (T_L2 X) - T_L2 (T_L1 X) = i_eff (T_L3 X) := by
  have hi_G5 : ∀ Y : Cl31, i_eff (Gamma5 Y) = Gamma5 (i_eff Y) := by
    intro Y; unfold i_eff R; rw [Gamma5_eq, Gamma5_eq]; simp only [Matrix.mul_assoc]
  have hi_PL : ∀ Y : Cl31, i_eff (P_L Y) = P_L (i_eff Y) := by
    intro Y; unfold P_L i_eff R
    rw [Matrix.smul_mul, Matrix.sub_mul]
    have h := hi_G5 Y; unfold i_eff R at h; rw [h]
  unfold T_L1 T_L2 T_L3
  rw [← P_L_comm_J1, ← P_L_comm_J2, P_L_idem, P_L_idem, hi_PL, ← J1_J2_comm]
  unfold P_L; rw [Gamma5_sub]; cl31_ring

/-- Exact sterility of the right-handed neutrino `V_{R,↑}` in the lepton sector (`y₀ = -1/2`):
`T_L^a = Y = Q = Q_Z = 0` identically on `P_Ru X`. -/
theorem nu_R_sterile (sw2 : ℝ) (X : Cl31) :
    T_L1 (P_Ru X) = 0 ∧ T_L2 (P_Ru X) = 0 ∧ T_L3 (P_Ru X) = 0 ∧
    Y_op (-(1 / 2 : ℝ)) (P_Ru X) = 0 ∧
    Q_op (-(1 / 2 : ℝ)) (P_Ru X) = 0 ∧
    Q_Z sw2 (-(1 / 2 : ℝ)) (P_Ru X) = 0 := by
  have hJ3_up : J3 (P_up X) = (1 / 2 : ℝ) • P_up X := by
    have hadd : J3 ((1 / 2 : ℝ) • X + J3 X) = (1 / 2 : ℝ) • J3 X + J3 (J3 X) := by
      rw [J3_eq, J3_eq, J3_eq]; unfold R
      rw [Matrix.add_mul, Matrix.smul_mul, smul_add]
    unfold P_up
    rw [hadd, J3_sq]
    cl31_ring
  have hJ3_Ru : J3 (P_Ru X) = (1 / 2 : ℝ) • P_Ru X := by
    unfold P_Ru; rw [← P_R_comm_J3, hJ3_up]; unfold P_R
    rw [Gamma5_smul, ← smul_add]
  have hTL : T_L1 (P_Ru X) = 0 ∧ T_L2 (P_Ru X) = 0 ∧ T_L3 (P_Ru X) = 0 := by
    unfold P_Ru; exact T_L_annihilates_R (P_up X)
  have hQ : Q_op (-(1 / 2 : ℝ)) (P_Ru X) = 0 := by
    unfold Q_op; rw [hJ3_Ru]; ext i j; simp
  have hY : Y_op (-(1 / 2 : ℝ)) (P_Ru X) = 0 := by
    have hgn := gell_mann_nishijima (-(1 / 2 : ℝ)) (P_Ru X)
    rw [hTL.2.2, zero_add, hQ] at hgn; exact hgn
  have hQZ : Q_Z sw2 (-(1 / 2 : ℝ)) (P_Ru X) = 0 := by
    unfold Q_Z; rw [hTL.2.2, hQ, smul_zero, sub_zero]
  exact ⟨hTL.1, hTL.2.1, hTL.2.2, hY, hQ, hQZ⟩

/-- Generation gauge-anomaly cancellation for `N_c` quark doublets (`y_q = (B-L)_q / 2`) plus
one lepton doublet (`y_l = -1/2`) in the 4-sector bimodule:
- `[grav]² U(1)_Y` and `[SU(N_c)]² U(1)_Y` vanish identically for all `(N_c, y_q)`;
- `[SU(2)_L]² U(1)_Y = 0` and `[U(1)_Y]³ = 0` both hold iff `2 N_c y_q = 1`;
- Substituting DST's quark hypercharge `y_q = 1/6` forces `N_c = 3` and gives `sin²θ_W^alg = 3/8`. -/
theorem anomaly_cancellation_and_weinberg_trace (Nc yq : ℝ) :
    (Nc * (2 * yq - ((yq + 1 / 2) + (yq - 1 / 2))) + (2 * (-1 / 2) - (0 + (-1))) = 0) ∧
    (2 * yq - ((yq + 1 / 2) + (yq - 1 / 2)) = 0) ∧
    (Nc * (2 * yq ^ 3 - ((yq + 1 / 2) ^ 3 + (yq - 1 / 2) ^ 3)) +
      (2 * (-1 / 2) ^ 3 - (0 ^ 3 + (-1) ^ 3)) = -(3 / 4 : ℝ) * (2 * Nc * yq - 1)) ∧
    ((2 * Nc * (1 / 6 : ℝ) - 1 = 0 ↔ Nc = 3)) ∧
    (((3 + 1 : ℝ) / 2) / (2 * (3 * ((1 / 6 + 1 / 2 : ℝ) ^ 2 + (1 / 6 - 1 / 2 : ℝ) ^ 2) + 1)) = 3 / 8) := by
  refine ⟨by ring, by ring, by ring, ?_, by norm_num⟩
  constructor <;> intro h <;> linarith

-- ============================================================================
-- 11. Full 16D decomposition Cl(3,1) = Z(B) ⊕ A(B), W³-B mixing No-Go,
--     and exact tree-level ρ = 1 electroweak mass matrix
-- ============================================================================

/-- Every element `X ∈ Cl(3,1)` decomposes uniquely into `Z ∈ Z(B)` (`Z B = B Z`) and
`A ∈ A(B)` (`A B = -B A`), explicitly `Z = (X - B X B)/2` and `A = (X + B X B)/2`. -/
theorem cl31_decomp_Z_A (X : Cl31) :
    let Z : Cl31 := (1 / 2 : ℝ) • (X - B_dual * X * B_dual)
    let A : Cl31 := (1 / 2 : ℝ) • (X + B_dual * X * B_dual)
    X = Z + A ∧ Z * B_dual = B_dual * Z ∧ A * B_dual = -(B_dual * A) := by
  dsimp only
  have h1 : B_dual * X * B_dual * B_dual = -(B_dual * X) := by
    calc B_dual * X * B_dual * B_dual
        = B_dual * X * (B_dual * B_dual) := by simp only [Matrix.mul_assoc]
      _ = B_dual * X * (-(1 : Cl31)) := by rw [B_dual_sq]
      _ = -(B_dual * X) := by simp only [Matrix.mul_neg, Matrix.mul_one]
  have h2 : B_dual * (B_dual * X * B_dual) = -(X * B_dual) := by
    calc B_dual * (B_dual * X * B_dual)
        = (B_dual * B_dual) * X * B_dual := by simp only [Matrix.mul_assoc]
      _ = (-(1 : Cl31)) * X * B_dual := by rw [B_dual_sq]
      _ = -(X * B_dual) := by simp only [Matrix.neg_mul, Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · cl31_ring
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub]
    refine congrArg ((1 / 2 : ℝ) • ·) ?_
    rw [h1, h2]; cl31_ring
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, ← smul_neg]
    refine congrArg ((1 / 2 : ℝ) • ·) ?_
    rw [h1, h2]; cl31_ring

/-- Every `A ∈ A_{Cl(3,1)}(B)` (`A B = -B A`) generates a chirality-flipping Lorentz scalar `R_A`. -/
theorem anticentralizer_B_chirality_flip_and_scalar (A v X : Cl31)
    (hA : A * B_dual = -(B_dual * A)) :
    Gamma5 (R A X) = -R A (Gamma5 X) ∧ R A (L v X) = L v (R A X) := by
  refine ⟨?_, (L_R_comm v A X).symm⟩
  rw [Gamma5_eq, Gamma5_eq]; unfold R
  calc I_vol * (X * A) * B_dual
      = I_vol * X * (A * B_dual) := by simp only [Matrix.mul_assoc]
    _ = I_vol * X * (-(B_dual * A)) := by rw [hA]
    _ = -((I_vol * X * B_dual) * A) := by simp [Matrix.mul_assoc]

/-- General neutral Higgs / Dirac-mass element in the 4D subspace `A₀(B) = span{e1, e2, e0e1, e0e2}`. -/
def A0_elem (c1 c2 c3 c4 : ℝ) : Cl31 :=
  c1 • e1 + c2 • e2 + c3 • (e0 * e1) + c4 • (e0 * e2)

private theorem e1_acomm_B : e1 * B_dual = -(B_dual * e1) := by cl31_decide
private theorem e2_acomm_B : e2 * B_dual = -(B_dual * e2) := by cl31_decide
private theorem e01_acomm_B : (e0 * e1) * B_dual = -(B_dual * (e0 * e1)) := by cl31_decide
private theorem e02_acomm_B : (e0 * e2) * B_dual = -(B_dual * (e0 * e2)) := by cl31_decide
private theorem e1_comm_e012 : e1 * (e0 * e1 * e2) = (e0 * e1 * e2) * e1 := by cl31_decide
private theorem e2_comm_e012 : e2 * (e0 * e1 * e2) = (e0 * e1 * e2) * e2 := by cl31_decide
private theorem e01_comm_e012 : (e0 * e1) * (e0 * e1 * e2) = (e0 * e1 * e2) * (e0 * e1) := by cl31_decide
private theorem e02_comm_e012 : (e0 * e2) * (e0 * e1 * e2) = (e0 * e1 * e2) * (e0 * e2) := by cl31_decide

/-- Every `A₀ ∈ A₀(B)` anticommutes with `B` and commutes with `J₃` (and hence preserves `Q`). -/
theorem A0_elem_properties (c1 c2 c3 c4 y0 : ℝ) (X : Cl31) :
    A0_elem c1 c2 c3 c4 * B_dual = -(B_dual * A0_elem c1 c2 c3 c4) ∧
    Q_op y0 (R (A0_elem c1 c2 c3 c4) X) = R (A0_elem c1 c2 c3 c4) (Q_op y0 X) := by
  have hAB : A0_elem c1 c2 c3 c4 * B_dual = -(B_dual * A0_elem c1 c2 c3 c4) := by
    unfold A0_elem
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
               e1_acomm_B, e2_acomm_B, e01_acomm_B, e02_acomm_B, smul_neg]
    abel
  have hAe : A0_elem c1 c2 c3 c4 * (e0 * e1 * e2) = (e0 * e1 * e2) * A0_elem c1 c2 c3 c4 := by
    unfold A0_elem
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
               e1_comm_e012, e2_comm_e012, e01_comm_e012, e02_comm_e012]
  refine ⟨hAB, ?_⟩
  unfold Q_op; rw [J3_eq, J3_eq]; unfold R
  have hmul : X * A0_elem c1 c2 c3 c4 * (e0 * e1 * e2) =
      X * (e0 * e1 * e2) * A0_elem c1 c2 c3 c4 := by
    calc X * A0_elem c1 c2 c3 c4 * (e0 * e1 * e2)
        = X * (A0_elem c1 c2 c3 c4 * (e0 * e1 * e2)) := by simp only [Matrix.mul_assoc]
      _ = X * ((e0 * e1 * e2) * A0_elem c1 c2 c3 c4) := by rw [hAe]
      _ = X * (e0 * e1 * e2) * A0_elem c1 c2 c3 c4 := by simp only [Matrix.mul_assoc]
  simp only [Matrix.add_mul, Matrix.smul_mul, hmul]

/-- **Chirality-Preserving `W³`–`B` Mixing No-Go**:
For every `Z ∈ Z_{Cl(3,1)}(B)`, `[T_L³, R_Z]` lands strictly in `V_L` and `[Y_R, R_Z]` lands
strictly in `V_R`, so their orthogonal chiral projections vanish identically (`P_R[T_L³, R_Z] = 0`
and `P_L[Y_R, R_Z] = 0`), forbidding electroweak `W³`–`B` mixing inside `Z(B)`. -/
theorem centralizer_B_no_W3_B_mixing (Z X : Cl31) (hZ : Z * B_dual = B_dual * Z) :
    P_R (T_L3 (R Z X) - R Z (T_L3 X)) = 0 ∧
    P_L (Y_R (R Z X) - R Z (Y_R X)) = 0 := by
  have hG5 : ∀ Y : Cl31, Gamma5 (R Z Y) = R Z (Gamma5 Y) := by
    intro Y; rw [Gamma5_eq, Gamma5_eq]; unfold R
    calc I_vol * (Y * Z) * B_dual = I_vol * Y * (Z * B_dual) := by simp only [Matrix.mul_assoc]
      _ = I_vol * Y * (B_dual * Z) := by rw [hZ]
      _ = (I_vol * Y * B_dual) * Z := by simp only [Matrix.mul_assoc]
  have hPL : ∀ Y : Cl31, P_L (R Z Y) = R Z (P_L Y) := by
    intro Y; unfold P_L; rw [hG5]; unfold R; rw [Matrix.smul_mul, Matrix.sub_mul]
  have hPR : ∀ Y : Cl31, P_R (R Z Y) = R Z (P_R Y) := by
    intro Y; unfold P_R; rw [hG5]; unfold R; rw [Matrix.smul_mul, Matrix.add_mul]
  refine ⟨?_, ?_⟩
  · unfold T_L3
    have hPR_sub : ∀ A B : Cl31, P_R (A - B) = P_R A - P_R B := by
      intro A B; unfold P_R; rw [Gamma5_sub]; cl31_ring
    rw [hPR_sub, P_R_P_L, hPR, P_R_P_L]; unfold R; simp
  · unfold Y_R
    have hPL_sub : ∀ A B : Cl31, P_L (A - B) = P_L A - P_L B := by
      intro A B; unfold P_L; rw [Gamma5_sub]; cl31_ring
    rw [hPL_sub, P_L_P_R, hPL, P_L_P_R]; unfold R; simp

/-- Hilbert--Schmidt inner product of two `Cl(3,1)` bimodule operators over the 16D Frobenius basis. -/
def opInner (M N : Cl31 → Cl31) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4,
    let E : Cl31 := Matrix.of fun i j => if i = a ∧ j = b then (1 : ℝ) else 0
    Matrix.trace ((M E)ᵀ * (N E))

private lemma A0_explicit (c1 c2 c3 c4 : ℝ) :
    A0_elem c1 c2 c3 c4 = Matrix.of fun i j =>
      match i, j with
      | 0, 0 => -c3 | 0, 1 =>  c2 | 0, 2 =>  c1 | 0, 3 =>  c4
      | 1, 0 =>  c2 | 1, 1 => -c3 | 1, 2 =>  c4 | 1, 3 =>  c1
      | 2, 0 =>  c1 | 2, 1 =>  c4 | 2, 2 =>  c3 | 2, 3 => -c2
      | 3, 0 =>  c4 | 3, 1 =>  c1 | 3, 2 => -c2 | 3, 3 =>  c3 := by
  have he02 : e0 * e2 = Matrix.of fun i j =>
      match i, j with
      | 0, 3 =>  1 | 1, 2 =>  1
      | 2, 1 =>  1 | 3, 0 =>  1
      | _, _ =>  0 := by
    have hm : (Matrix.of fun i j => match i, j with
        | 0, 3 => (1 : ℝ) | 1, 2 => 1 | 2, 1 => 1 | 3, 0 => 1 | _, _ => 0) =
        castZ (Matrix.of fun i j => match i, j with
        | 0, 3 => 1 | 1, 2 => 1 | 2, 1 => 1 | 3, 0 => 1 | _, _ => 0) := by
      fin4_ext <;>
        simp only [castZ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
          eq_intCast, Int.cast_one, Int.cast_zero]
    rw [hm]; cl31_decide
  unfold A0_elem
  rw [e0_mul_e1_eq, he02]
  fin4_ext <;>
    simp only [e1, e2, m_e01, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      mul_zero, mul_one, mul_neg, add_zero, zero_add]

private lemma comm_G_A0_formulas (c1 c2 c3 c4 : ℝ) (X : Cl31) :
    let A := A0_elem c1 c2 c3 c4
    T_L1 (R A X) - R A (T_L1 X) = P_L (J1 (R A X)) - R A (P_L (J1 X)) ∧
    T_L3 (R A X) - R A (T_L3 X) = -Gamma5 (J3 (R A X)) ∧
    Y_R (R A X) - R A (Y_R X) = Gamma5 (J3 (R A X)) := by
  dsimp only
  have hAB := (A0_elem_properties c1 c2 c3 c4 0 X).1
  have hQ := (A0_elem_properties c1 c2 c3 c4 0 X).2
  have hJ3 : J3 (R (A0_elem c1 c2 c3 c4) X) = R (A0_elem c1 c2 c3 c4) (J3 X) := by
    simpa [Q_op] using hQ
  have hG5 : ∀ Y : Cl31, Gamma5 (R (A0_elem c1 c2 c3 c4) Y) = -R (A0_elem c1 c2 c3 c4) (Gamma5 Y) :=
    fun Y => (anticentralizer_B_chirality_flip_and_scalar _ 1 Y hAB).1
  have hPR_R : ∀ Y : Cl31, R (A0_elem c1 c2 c3 c4) (P_L Y) = P_R (R (A0_elem c1 c2 c3 c4) Y) := by
    intro Y; unfold P_L P_R
    rw [hG5 Y]; unfold R; rw [Matrix.smul_mul, Matrix.sub_mul]; cl31_ring
  have hPL_R : ∀ Y : Cl31, R (A0_elem c1 c2 c3 c4) (P_R Y) = P_L (R (A0_elem c1 c2 c3 c4) Y) := by
    intro Y; unfold P_L P_R
    rw [hG5 Y]; unfold R; rw [Matrix.smul_mul, Matrix.add_mul]; ext i j; simp
  refine ⟨rfl, ?_, ?_⟩
  · unfold T_L3; rw [hPR_R, ← hJ3]; unfold P_L P_R; cl31_ring
  · unfold Y_R; rw [hPL_R, ← hJ3]; unfold P_L P_R; cl31_ring

/-- Key Frobenius-basis factorization: `∑_{a,b} tr((E_{ab} M)ᵀ (L E_{ab} N)) = tr(L) · tr(Mᵀ N)`. -/
private lemma trace_Eab_bilinear (Lmat M N : Cl31) :
    (∑ a : Fin 4, ∑ b : Fin 4,
      let E : Cl31 := Matrix.of fun i j => if i = a ∧ j = b then (1 : ℝ) else 0
      Matrix.trace ((E * M)ᵀ * (Lmat * E * N))) =
    Matrix.trace Lmat * Matrix.trace (Mᵀ * N) := by
  have hsingle : ∀ (a b : Fin 4),
      let E : Cl31 := Matrix.of fun i j => if i = a ∧ j = b then (1 : ℝ) else 0
      Matrix.trace ((E * M)ᵀ * (Lmat * E * N)) =
      Lmat a a * ∑ i : Fin 4, M b i * N b i := by
    intro a b
    dsimp only
    set E : Cl31 := Matrix.of fun r s => if r = a ∧ s = b then (1 : ℝ) else 0
    have hEM : ∀ (A : Cl31) (k i : Fin 4), (E * A) k i = if k = a then A b i else 0 := by
      intro A k i
      simp only [E, Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single b]
      · by_cases hk : k = a <;> simp [hk]
      · intro j _ hjb; simp [hjb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    have hLEN : ∀ k i : Fin 4, (Lmat * E * N) k i = Lmat k a * N b i := by
      intro k i
      rw [Matrix.mul_assoc]
      change (Lmat * (E * N)) k i = Lmat k a * N b i
      rw [Matrix.mul_apply]
      simp_rw [hEM N]
      rw [Finset.sum_eq_single a]
      · simp
      · intro j _ hja; simp [hja]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    simp only [Matrix.trace, Matrix.diag_apply]
    have hprod : ∀ i : Fin 4,
        ((E * M)ᵀ * (Lmat * E * N)) i i = Lmat a a * (M b i * N b i) := by
      intro i
      rw [Matrix.mul_apply]
      simp_rw [Matrix.transpose_apply, hEM M, hLEN]
      rw [Finset.sum_eq_single a]
      · simp; ring
      · intro k _ hka; simp [hka]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    simp_rw [hprod, ← Finset.mul_sum]
  simp_rw [hsingle, ← Finset.mul_sum, ← Finset.sum_mul]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

private lemma I_vol_transpose : I_volᵀ = -I_vol := by cl31_decide
private lemma B_dual_transpose : B_dualᵀ = -B_dual := by cl31_decide
private lemma e012_transpose : (e0 * e1 * e2)ᵀ = e0 * e1 * e2 := by cl31_decide
private lemma e3_transpose : e3ᵀ = e3 := by cl31_decide
private lemma e03_transpose : (e0 * e3)ᵀ = e0 * e3 := by cl31_decide

private lemma e03_sq : (e0 * e3) * (e0 * e3) = 1 := by cl31_decide

private lemma trace_Gamma5_sym (Y Z : Cl31) :
    Matrix.trace ((Gamma5 Y)ᵀ * Z) = Matrix.trace (Yᵀ * Gamma5 Z) := by
  rw [Gamma5_eq, Gamma5_eq]
  calc Matrix.trace ((I_vol * Y * B_dual)ᵀ * Z)
      = Matrix.trace (B_dualᵀ * Yᵀ * I_volᵀ * Z) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Matrix.trace ((-B_dual) * Yᵀ * (-I_vol) * Z) := by rw [I_vol_transpose, B_dual_transpose]
    _ = Matrix.trace (B_dual * (Yᵀ * I_vol * Z)) := by
          simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    _ = Matrix.trace ((Yᵀ * I_vol * Z) * B_dual) := by rw [Matrix.trace_mul_comm]
    _ = Matrix.trace (Yᵀ * (I_vol * Z * B_dual)) := by simp only [Matrix.mul_assoc]

private lemma trace_Gamma5_norm (Y : Cl31) :
    Matrix.trace ((Gamma5 Y)ᵀ * Gamma5 Y) = Matrix.trace (Yᵀ * Y) := by
  rw [trace_Gamma5_sym, Gamma5_invol]

private lemma trace_PL_PR_orth (Y Z : Cl31) :
    Matrix.trace ((P_L Y)ᵀ * P_R Z) = 0 := by
  have h1 : Matrix.trace ((P_L Y)ᵀ * P_R Z) = Matrix.trace (Yᵀ * P_L (P_R Z)) := by
    unfold P_L
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.smul_mul, Matrix.sub_mul,
        Matrix.trace_smul, Matrix.trace_sub, trace_Gamma5_sym,
        Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub]
  rw [h1, P_L_P_R, Matrix.mul_zero, Matrix.trace_zero]

private lemma opInner_R_norm (M : Cl31) :
    opInner (R M) (R M) = 4 * Matrix.trace (Mᵀ * M) := by
  have h := trace_Eab_bilinear (1 : Cl31) M M
  have htr1 : Matrix.trace (1 : Cl31) = 4 := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.one_apply, Fin.sum_univ_four]
  rw [htr1] at h
  simpa [opInner, R] using h

private lemma opInner_PL_R_half (M : Cl31) :
    opInner (fun X => P_L (R M X)) (fun X => P_L (R M X)) = 2 * Matrix.trace (Mᵀ * M) := by
  have hcross : (∑ a : Fin 4, ∑ b : Fin 4,
      let E : Cl31 := Matrix.of fun i j => if i = a ∧ j = b then (1 : ℝ) else 0
      Matrix.trace ((E * M)ᵀ * Gamma5 (E * M))) = 0 := by
    have h := trace_Eab_bilinear I_vol M (M * B_dual)
    have htrI : Matrix.trace I_vol = 0 := by
      rw [I_vol_eq_m]
      simp [Matrix.trace, Matrix.diag_apply, m_I, Matrix.of_apply, Fin.sum_univ_four]
    rw [htrI, zero_mul] at h
    simpa [Gamma5_eq, Matrix.mul_assoc] using h
  have hstep : ∀ E : Cl31,
      Matrix.trace ((P_L (E * M))ᵀ * P_L (E * M)) =
      (1 / 2 : ℝ) * Matrix.trace ((E * M)ᵀ * (E * M)) -
      (1 / 2 : ℝ) * Matrix.trace ((E * M)ᵀ * Gamma5 (E * M)) := by
    intro E
    have hPL_sym : ∀ Y Z : Cl31, Matrix.trace ((P_L Y)ᵀ * Z) = Matrix.trace (Yᵀ * P_L Z) := by
      intro Y Z; unfold P_L
      rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.smul_mul, Matrix.sub_mul,
          Matrix.trace_smul, Matrix.trace_sub, trace_Gamma5_sym,
          Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub]
    rw [hPL_sym (E * M) (P_L (E * M)), P_L_idem]
    unfold P_L
    rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul]; ring
  unfold opInner R
  simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hRn := opInner_R_norm M
  unfold opInner R at hRn
  rw [hRn, hcross]; ring

private lemma opInner_PR_R_half (M : Cl31) :
    opInner (fun X => P_R (R M X)) (fun X => P_R (R M X)) = 2 * Matrix.trace (Mᵀ * M) := by
  have hnorm : ∀ Y : Cl31,
      Matrix.trace ((P_L Y)ᵀ * P_L Y) + Matrix.trace ((P_R Y)ᵀ * P_R Y) = Matrix.trace (Yᵀ * Y) := by
    intro Y
    have hsub : Y = P_L Y + P_R Y := (P_L_add_P_R Y).symm
    conv_rhs => rw [hsub]
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, trace_PL_PR_orth]
    have hsym : Matrix.trace ((P_R Y)ᵀ * P_L Y) = 0 := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
      exact trace_PL_PR_orth Y Y
    rw [hsym]; ring
  have hsum : opInner (fun X => P_L (R M X)) (fun X => P_L (R M X)) +
              opInner (fun X => P_R (R M X)) (fun X => P_R (R M X)) =
              opInner (R M) (R M) := by
    unfold opInner
    simp_rw [← Finset.sum_add_distrib, hnorm]
  rw [opInner_PL_R_half M, opInner_R_norm M] at hsum; linarith

/-- **Exact Neutral-Vacuum Electroweak Breaking and Tree-Level `ρ = 1`**:
For every neutral condensate `A₀ = c₁ e₁ + c₂ e₂ + c₃ e₀e₁ + c₄ e₀e₂ ∈ A₀(B)` with
`v₀² = c₁² + c₂² + c₃² + c₄²` and couplings `g, g' > 0`, the Hilbert--Schmidt mass-squared
matrix `M_{AB} = ⟨[G_A, R_{A₀}], [G_B, R_{A₀}]⟩` of `(g T_L¹, g T_L², g T_L³, g' Y_R)` satisfies:
- `M_{33} = 4 g² v₀²`, `M_{44} = 4 g'² v₀²`, `M_{34} = -4 g g' v₀²`,
- `M_{11} = M_{22} = 4 g² v₀²` (hence exact tree-level `M_W² = 4 g² v₀²`, `M_Z² = 4(g²+g'²)v₀²`,
  `M_γ² = 0`, and `ρ = M_W² / (M_Z² cos²θ_W) = 1`). -/
theorem electroweak_neutral_A0_mass_matrix (c1 c2 c3 c4 g gp : ℝ) :
    let A := A0_elem c1 c2 c3 c4
    let v0sq := c1 ^ 2 + c2 ^ 2 + c3 ^ 2 + c4 ^ 2
    let C1 (X : Cl31) := g • (T_L1 (R A X) - R A (T_L1 X))
    let C2 (X : Cl31) := g • (T_L2 (R A X) - R A (T_L2 X))
    let C3 (X : Cl31) := g • (T_L3 (R A X) - R A (T_L3 X))
    let C4 (X : Cl31) := gp • (Y_R (R A X) - R A (Y_R X))
    opInner C3 C3 = 4 * g ^ 2 * v0sq ∧
    opInner C4 C4 = 4 * gp ^ 2 * v0sq ∧
    opInner C3 C4 = -(4 * g * gp * v0sq) ∧
    opInner C1 C1 = 4 * g ^ 2 * v0sq ∧
    opInner C2 C2 = 4 * g ^ 2 * v0sq ∧
    (∀ X : Cl31, gp • C3 X + g • C4 X = 0) := by
  dsimp only
  have hC3 : ∀ X : Cl31, T_L3 (R (A0_elem c1 c2 c3 c4) X) - R (A0_elem c1 c2 c3 c4) (T_L3 X) =
      -Gamma5 (J3 (R (A0_elem c1 c2 c3 c4) X)) :=
    fun X => (comm_G_A0_formulas c1 c2 c3 c4 X).2.1
  have hC4 : ∀ X : Cl31, Y_R (R (A0_elem c1 c2 c3 c4) X) - R (A0_elem c1 c2 c3 c4) (Y_R X) =
      Gamma5 (J3 (R (A0_elem c1 c2 c3 c4) X)) :=
    fun X => (comm_G_A0_formulas c1 c2 c3 c4 X).2.2
  have hphot : ∀ X : Cl31,
      gp • (g • (T_L3 (R (A0_elem c1 c2 c3 c4) X) - R (A0_elem c1 c2 c3 c4) (T_L3 X))) +
      g • (gp • (Y_R (R (A0_elem c1 c2 c3 c4) X) - R (A0_elem c1 c2 c3 c4) (Y_R X))) = 0 := by
    intro X; rw [hC3, hC4]; cl31_ring
  have hA_tr : Matrix.trace ((A0_elem c1 c2 c3 c4)ᵀ * A0_elem c1 c2 c3 c4) =
      4 * (c1 ^ 2 + c2 ^ 2 + c3 ^ 2 + c4 ^ 2) := by
    rw [A0_explicit]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, Fin.sum_univ_four]
    ring
  have hM3_norm : opInner (fun X => Gamma5 (J3 (R (A0_elem c1 c2 c3 c4) X)))
                          (fun X => Gamma5 (J3 (R (A0_elem c1 c2 c3 c4) X))) =
                  4 * (c1 ^ 2 + c2 ^ 2 + c3 ^ 2 + c4 ^ 2) := by
    have hgen : ∀ A : Cl31,
        opInner (fun X => Gamma5 (J3 (R A X))) (fun X => Gamma5 (J3 (R A X))) =
        Matrix.trace (Aᵀ * A) := by
      intro A
      have he012_orth : (e0 * e1 * e2) * (e0 * e1 * e2)ᵀ = 1 := by rw [e012_transpose, e012_sq]
      have h1 : ∀ X : Cl31,
          Matrix.trace ((Gamma5 (J3 (R A X)))ᵀ * Gamma5 (J3 (R A X))) =
          (1 / 4 : ℝ) * Matrix.trace ((R A X)ᵀ * R A X) := by
        intro X
        rw [trace_Gamma5_norm, J3_eq]; unfold R
        have hsc : ((1 / 2 : ℝ) • (X * A * (e0 * e1 * e2)))ᵀ *
                   ((1 / 2 : ℝ) • (X * A * (e0 * e1 * e2))) =
                   (1 / 4 : ℝ) • ((X * A * (e0 * e1 * e2))ᵀ * (X * A * (e0 * e1 * e2))) := by
          rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
        rw [hsc, Matrix.trace_smul, smul_eq_mul]
        refine congrArg ((1 / 4 : ℝ) * ·) ?_
        calc Matrix.trace ((X * A * (e0 * e1 * e2))ᵀ * (X * A * (e0 * e1 * e2)))
            = Matrix.trace ((e0 * e1 * e2)ᵀ * (((X * A)ᵀ * (X * A)) * (e0 * e1 * e2))) := by
                simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = Matrix.trace (((X * A)ᵀ * (X * A)) * ((e0 * e1 * e2) * (e0 * e1 * e2)ᵀ)) := by
                have hc := Matrix.trace_mul_comm (e0 * e1 * e2)ᵀ (((X * A)ᵀ * (X * A)) * (e0 * e1 * e2))
                simpa only [Matrix.mul_assoc] using hc
          _ = Matrix.trace ((X * A)ᵀ * (X * A)) := by rw [he012_orth, Matrix.mul_one]
      unfold opInner
      simp_rw [h1, ← Finset.mul_sum]
      have hRn := opInner_R_norm A
      unfold opInner at hRn
      rw [hRn]; ring
    rw [hgen, hA_tr]
  have h33 : opInner (fun X => g • (T_L3 (R (A0_elem c1 c2 c3 c4) X) - R (A0_elem c1 c2 c3 c4) (T_L3 X)))
                     (fun X => g • (T_L3 (R (A0_elem c1 c2 c3 c4) X) - R (A0_elem c1 c2 c3 c4) (T_L3 X))) =
             4 * g ^ 2 * (c1 ^ 2 + c2 ^ 2 + c3 ^ 2 + c4 ^ 2) := by
    simp_rw [hC3]
    unfold opInner
    have hterm : ∀ E : Cl31,
        Matrix.trace ((g • -Gamma5 (J3 (R (A0_elem c1 c2 c3 c4) E)))ᵀ *
                      (g • -Gamma5 (J3 (R (A0_elem c1 c2 c3 c4) E)))) =
        g ^ 2 * Matrix.trace ((Gamma5 (J3 (R (A0_elem c1 c2 c3 c4) E)))ᵀ *
                              Gamma5 (J3 (R (A0_elem c1 c2 c3 c4) E))) := by
      intro E
      rw [Matrix.transpose_smul, Matrix.transpose_neg, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.trace_smul, smul_eq_mul, sq]
    simp_rw [hterm, ← Finset.mul_sum]
    unfold opInner at hM3_norm
    rw [hM3_norm]; ring
  have h44 : opInner (fun X => gp • (Y_R (R (A0_elem c1 c2 c3 c4) X) - R (A0_elem c1 c2 c3 c4) (Y_R X)))
                     (fun X => gp • (Y_R (R (A0_elem c1 c2 c3 c4) X) - R (A0_elem c1 c2 c3 c4) (Y_R X))) =
             4 * gp ^ 2 * (c1 ^ 2 + c2 ^ 2 + c3 ^ 2 + c4 ^ 2) := by
    simp_rw [hC4]
    unfold opInner
    have hterm : ∀ E : Cl31,
        Matrix.trace ((gp • Gamma5 (J3 (R (A0_elem c1 c2 c3 c4) E)))ᵀ *
                      (gp • Gamma5 (J3 (R (A0_elem c1 c2 c3 c4) E)))) =
        gp ^ 2 * Matrix.trace ((Gamma5 (J3 (R (A0_elem c1 c2 c3 c4) E)))ᵀ *
                               Gamma5 (J3 (R (A0_elem c1 c2 c3 c4) E))) := by
      intro E
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.trace_smul, smul_eq_mul, sq]
    simp_rw [hterm, ← Finset.mul_sum]
    unfold opInner at hM3_norm
    rw [hM3_norm]; ring
  have h34 : opInner (fun X => g • (T_L3 (R (A0_elem c1 c2 c3 c4) X) - R (A0_elem c1 c2 c3 c4) (T_L3 X)))
                     (fun X => gp • (Y_R (R (A0_elem c1 c2 c3 c4) X) - R (A0_elem c1 c2 c3 c4) (Y_R X))) =
             -(4 * g * gp * (c1 ^ 2 + c2 ^ 2 + c3 ^ 2 + c4 ^ 2)) := by
    simp_rw [hC3, hC4]
    unfold opInner
    have hterm : ∀ E : Cl31,
        Matrix.trace ((g • -Gamma5 (J3 (R (A0_elem c1 c2 c3 c4) E)))ᵀ *
                      (gp • Gamma5 (J3 (R (A0_elem c1 c2 c3 c4) E)))) =
        -(g * gp) * Matrix.trace ((Gamma5 (J3 (R (A0_elem c1 c2 c3 c4) E)))ᵀ *
                                  Gamma5 (J3 (R (A0_elem c1 c2 c3 c4) E))) := by
      intro E
      rw [Matrix.transpose_smul, Matrix.transpose_neg, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, Matrix.neg_mul, Matrix.trace_smul, Matrix.trace_neg, smul_eq_mul]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    unfold opInner at hM3_norm
    rw [hM3_norm]; ring
  have hPR_A0 : ∀ Y : Cl31, R (A0_elem c1 c2 c3 c4) (P_L Y) = P_R (R (A0_elem c1 c2 c3 c4) Y) := by
    intro Y; unfold P_L P_R
    have h1 := (anticentralizer_B_chirality_flip_and_scalar _ 1 Y
      (A0_elem_properties c1 c2 c3 c4 0 Y).1).1
    rw [h1]; unfold R; rw [Matrix.smul_mul, Matrix.sub_mul]; cl31_ring
  have hCa : ∀ (S : Cl31) (sgn : ℝ), sgn ^ 2 = 1 → Sᵀ = S → S * S = 1 →
      opInner (fun X => g • (P_L (sgn • ((1 / 2 : ℝ) • R S (R (A0_elem c1 c2 c3 c4) X))) -
                             R (A0_elem c1 c2 c3 c4) (P_L (sgn • ((1 / 2 : ℝ) • R S X)))))
              (fun X => g • (P_L (sgn • ((1 / 2 : ℝ) • R S (R (A0_elem c1 c2 c3 c4) X))) -
                             R (A0_elem c1 c2 c3 c4) (P_L (sgn • ((1 / 2 : ℝ) • R S X))))) =
      4 * g ^ 2 * (c1 ^ 2 + c2 ^ 2 + c3 ^ 2 + c4 ^ 2) := by
    intro S sgn hsgn hST hSsq
    set A := A0_elem c1 c2 c3 c4
    have hterm : ∀ E : Cl31,
        Matrix.trace ((g • (P_L (sgn • ((1 / 2 : ℝ) • R S (R A E))) -
                            R A (P_L (sgn • ((1 / 2 : ℝ) • R S E)))))ᵀ *
                      (g • (P_L (sgn • ((1 / 2 : ℝ) • R S (R A E))) -
                            R A (P_L (sgn • ((1 / 2 : ℝ) • R S E)))))) =
        (g ^ 2 / 4) * (Matrix.trace ((P_L (R (A * S) E))ᵀ * P_L (R (A * S) E)) +
                       Matrix.trace ((P_R (R (S * A) E))ᵀ * P_R (R (S * A) E))) := by
      intro E
      rw [hPR_A0]
      have hL_eq : P_L (sgn • ((1 / 2 : ℝ) • R S (R A E))) = (sgn / 2) • P_L (R (A * S) E) := by
        unfold P_L R; rw [Gamma5_smul, Gamma5_smul]; simp only [Matrix.mul_assoc]
        cl31_ring
      have hR_eq : P_R (R A (sgn • ((1 / 2 : ℝ) • R S E))) = (sgn / 2) • P_R (R (S * A) E) := by
        unfold P_R R; simp only [Matrix.smul_mul, Matrix.mul_assoc, Gamma5_smul]
        cl31_ring
      rw [hL_eq, hR_eq]
      set U := P_L (R (A * S) E)
      set V := P_R (R (S * A) E)
      have hUV : Matrix.trace (Uᵀ * V) = 0 := trace_PL_PR_orth (R (A * S) E) (R (S * A) E)
      have hVU : Matrix.trace (Vᵀ * U) = 0 := by
        rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]; exact hUV
      have hfac : g • ((sgn / 2) • U - (sgn / 2) • V) = (g * sgn / 2) • (U - V) := by
        cl31_ring
      rw [hfac, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.trace_smul, smul_eq_mul,
          Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
          Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, hUV, hVU]
      have hcoeff : (g * sgn / 2) * (g * sgn / 2) = g ^ 2 / 4 := by nlinarith [hsgn]
      rw [hcoeff]; ring
    unfold opInner
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hL_sum := opInner_PL_R_half (A * S)
    have hR_sum := opInner_PR_R_half (S * A)
    unfold opInner at hL_sum hR_sum
    rw [hL_sum, hR_sum]
    have hAS : Matrix.trace ((A * S)ᵀ * (A * S)) = Matrix.trace (Aᵀ * A) := by
      calc Matrix.trace ((A * S)ᵀ * (A * S))
          = Matrix.trace (Sᵀ * ((Aᵀ * A) * S)) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Matrix.trace ((Aᵀ * A) * (S * Sᵀ)) := by
              have hc := Matrix.trace_mul_comm Sᵀ ((Aᵀ * A) * S)
              simpa only [Matrix.mul_assoc] using hc
        _ = Matrix.trace (Aᵀ * A) := by rw [hST, hSsq, Matrix.mul_one]
    have hSA : Matrix.trace ((S * A)ᵀ * (S * A)) = Matrix.trace (Aᵀ * A) := by
      calc Matrix.trace ((S * A)ᵀ * (S * A))
          = Matrix.trace (Aᵀ * (Sᵀ * S) * A) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Matrix.trace (Aᵀ * A) := by rw [hST, hSsq, Matrix.mul_one]
    rw [hAS, hSA, hA_tr]; ring
  have h11 : opInner (fun X => g • (T_L1 (R (A0_elem c1 c2 c3 c4) X) - R (A0_elem c1 c2 c3 c4) (T_L1 X)))
                     (fun X => g • (T_L1 (R (A0_elem c1 c2 c3 c4) X) - R (A0_elem c1 c2 c3 c4) (T_L1 X))) =
             4 * g ^ 2 * (c1 ^ 2 + c2 ^ 2 + c3 ^ 2 + c4 ^ 2) := by
    have h := hCa e3 (-1) (by norm_num) e3_transpose e3_sq
    simpa [T_L1, J1_eq, smul_smul] using h
  have h22 : opInner (fun X => g • (T_L2 (R (A0_elem c1 c2 c3 c4) X) - R (A0_elem c1 c2 c3 c4) (T_L2 X)))
                     (fun X => g • (T_L2 (R (A0_elem c1 c2 c3 c4) X) - R (A0_elem c1 c2 c3 c4) (T_L2 X))) =
             4 * g ^ 2 * (c1 ^ 2 + c2 ^ 2 + c3 ^ 2 + c4 ^ 2) := by
    have h := hCa (e0 * e3) 1 (by norm_num) e03_transpose e03_sq
    simpa [T_L2, J2_eq] using h
  exact ⟨h33, h44, h34, h11, h22, hphot⟩

-- ============================================================================
-- 12. Extended discrete symmetries on the full weak multiplet
-- ============================================================================

/-- Weak charge-conjugation element `U_{Cw} = e1 e3 ∈ A_±(B)` (inverse `-(e1 e3)`). -/
def U_Cw : Cl31 := e1 * e3
def U_Cw_inv : Cl31 := -(e1 * e3)

private theorem U_Cw_on_B : U_Cw_inv * B_dual * U_Cw = -B_dual := by
  unfold U_Cw U_Cw_inv; cl31_decide
private theorem U_Cw_on_e012 : U_Cw_inv * (e0 * e1 * e2) * U_Cw = -(e0 * e1 * e2) := by
  unfold U_Cw U_Cw_inv; cl31_decide
private theorem U_Cw_on_Jp : U_Cw_inv * (e3 - I_vol) * U_Cw = -(e3 + I_vol) := by
  unfold U_Cw U_Cw_inv; cl31_decide
private theorem U_C_on_e012 : U_C_inv * (e0 * e1 * e2) * U_C = e0 * e1 * e2 := by cl31_decide

/-- Dual conjugation `C_dual` (`U_C = e1`) flips `Γ₅` and `i_eff`, while fixing `J₃`. -/
theorem C_dual_fixes_J3 (X : Cl31) :
    conjLR 1 1 U_C U_C_inv J3 X = J3 X := by
  unfold conjLR; rw [J3_eq, J3_eq]; unfold R
  rw [Matrix.one_mul, Matrix.one_mul, Matrix.smul_mul]
  refine congrArg ((1 / 2 : ℝ) • ·) ?_
  calc X * U_C_inv * (e0 * e1 * e2) * U_C
      = X * (U_C_inv * (e0 * e1 * e2) * U_C) := by simp only [Matrix.mul_assoc]
    _ = X * (e0 * e1 * e2) := by rw [U_C_on_e012]

/-- Weak charge conjugation `C_weak` (`U_{Cw} = e1 e3`) flips `Γ₅`, `i_eff`, `J₃ ↦ -J₃`,
and swaps `J_+ ↦ -J_-`. -/
theorem C_weak_multiplet_action (X : Cl31) :
    conjLR 1 1 U_Cw U_Cw_inv Gamma5 X = -Gamma5 X ∧
    conjLR 1 1 U_Cw U_Cw_inv i_eff X = -i_eff X ∧
    conjLR 1 1 U_Cw U_Cw_inv J3 X = -J3 X ∧
    conjLR 1 1 U_Cw U_Cw_inv J_plus X = -J_minus X := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold conjLR; rw [Gamma5_eq, Gamma5_eq]
    calc (1 : Cl31) * (I_vol * ((1 : Cl31) * X * U_Cw_inv) * B_dual) * U_Cw
        = I_vol * X * (U_Cw_inv * B_dual * U_Cw) := by simp [Matrix.mul_assoc]
      _ = -(I_vol * X * B_dual) := by rw [U_Cw_on_B]; simp
  · unfold conjLR i_eff R
    calc (1 : Cl31) * ((1 : Cl31) * X * U_Cw_inv * B_dual) * U_Cw
        = X * (U_Cw_inv * B_dual * U_Cw) := by simp [Matrix.mul_assoc]
      _ = -(X * B_dual) := by rw [U_Cw_on_B]; simp
  · unfold conjLR; rw [J3_eq, J3_eq]; unfold R
    rw [Matrix.one_mul, Matrix.one_mul, Matrix.smul_mul]
    calc (1 / 2 : ℝ) • (X * U_Cw_inv * (e0 * e1 * e2) * U_Cw)
        = (1 / 2 : ℝ) • (X * (U_Cw_inv * (e0 * e1 * e2) * U_Cw)) := by simp only [Matrix.mul_assoc]
      _ = -((1 / 2 : ℝ) • (X * (e0 * e1 * e2))) := by rw [U_Cw_on_e012]; simp
  · unfold conjLR; rw [J_plus_eq, J_minus_eq]; unfold R
    rw [Matrix.one_mul, Matrix.one_mul, Matrix.smul_mul]
    calc -(1 / 2 : ℝ) • (X * U_Cw_inv * (e3 - I_vol) * U_Cw)
        = -(1 / 2 : ℝ) • (X * (U_Cw_inv * (e3 - I_vol) * U_Cw)) := by simp only [Matrix.mul_assoc]
      _ = -(1 / 2 : ℝ) • (X * (-(e3 + I_vol))) := by rw [U_Cw_on_Jp]
      _ = -(-(1 / 2 : ℝ) • (X * (e3 + I_vol))) := by rw [Matrix.mul_neg, smul_neg]

/-- Combined `C_weak P` preserves `Γ₅` (`P_L ↦ P_L`), conjugates `i_eff ↦ -i_eff`, inverts
`J₃ ↦ -J₃`, and swaps the left-handed charged current `P_L J_+ ↦ P_L J_-`. -/
theorem C_weak_P_action (X : Cl31) :
    conjLR U_P U_P_inv (U_P * U_Cw) (U_Cw_inv * U_P_inv) Gamma5 X = Gamma5 X ∧
    conjLR U_P U_P_inv (U_P * U_Cw) (U_Cw_inv * U_P_inv) i_eff X = -i_eff X ∧
    conjLR U_P U_P_inv (U_P * U_Cw) (U_Cw_inv * U_P_inv) J3 X = -J3 X ∧
    conjLR U_P U_P_inv (U_P * U_Cw) (U_Cw_inv * U_P_inv) (fun Y => P_L (J_plus Y)) X =
      P_L (J_minus X) := by
  have h1 : (U_Cw_inv * U_P_inv) * B_dual * (U_P * U_Cw) = -B_dual := by
    unfold U_Cw U_Cw_inv; cl31_decide
  have h2 : (U_Cw_inv * U_P_inv) * (e0 * e1 * e2) * (U_P * U_Cw) = -(e0 * e1 * e2) := by
    unfold U_Cw U_Cw_inv; cl31_decide
  have h3 : (U_Cw_inv * U_P_inv) * (e3 - I_vol) * (U_P * U_Cw) = e3 + I_vol := by
    unfold U_Cw U_Cw_inv; cl31_decide
  have h3B : (U_Cw_inv * U_P_inv) * (e3 - I_vol) * B_dual * (U_P * U_Cw) = -((e3 + I_vol) * B_dual) := by
    unfold U_Cw U_Cw_inv; cl31_decide
  have hP_id : U_P * U_P_inv = 1 := by cl31_decide
  have hG5 : ∀ Y : Cl31,
      conjLR U_P U_P_inv (U_P * U_Cw) (U_Cw_inv * U_P_inv) Gamma5 Y = Gamma5 Y := by
    intro Y; unfold conjLR; rw [Gamma5_eq, Gamma5_eq]
    calc U_P * (I_vol * (U_P_inv * Y * (U_Cw_inv * U_P_inv)) * B_dual) * (U_P * U_Cw)
        = (U_P * I_vol * U_P_inv) * Y * ((U_Cw_inv * U_P_inv) * B_dual * (U_P * U_Cw)) := by
            simp only [Matrix.mul_assoc]
      _ = (-I_vol) * Y * (-B_dual) := by rw [P_on_I, h1]
      _ = I_vol * Y * B_dual := by simp
  refine ⟨hG5 X, ?_, ?_, ?_⟩
  · unfold conjLR i_eff R
    calc U_P * (U_P_inv * X * (U_Cw_inv * U_P_inv) * B_dual) * (U_P * U_Cw)
        = (U_P * U_P_inv) * X * ((U_Cw_inv * U_P_inv) * B_dual * (U_P * U_Cw)) := by
            simp only [Matrix.mul_assoc]
      _ = -(X * B_dual) := by rw [hP_id, h1]; simp
  · unfold conjLR; rw [J3_eq, J3_eq]; unfold R
    rw [Matrix.mul_smul, Matrix.smul_mul]
    calc (1 / 2 : ℝ) • (U_P * (U_P_inv * X * (U_Cw_inv * U_P_inv) * (e0 * e1 * e2)) * (U_P * U_Cw))
        = (1 / 2 : ℝ) • ((U_P * U_P_inv) * X * ((U_Cw_inv * U_P_inv) * (e0 * e1 * e2) * (U_P * U_Cw))) := by
            simp only [Matrix.mul_assoc]
      _ = -((1 / 2 : ℝ) • (X * (e0 * e1 * e2))) := by rw [hP_id, h2]; simp
  · unfold conjLR P_L
    dsimp only
    rw [J_plus_eq, J_minus_eq]; unfold R
    rw [Gamma5_smul, Gamma5_smul, Gamma5_eq, Gamma5_eq]
    have hL : U_P * ((1 / 2 : ℝ) • (-(1 / 2 : ℝ) • (U_P_inv * X * (U_Cw_inv * U_P_inv) * (e3 - I_vol)) -
              -(1 / 2 : ℝ) • (I_vol * (U_P_inv * X * (U_Cw_inv * U_P_inv) * (e3 - I_vol)) * B_dual))) * (U_P * U_Cw) =
              (1 / 2 : ℝ) • (-(1 / 2 : ℝ) • ((U_P * U_P_inv) * X * ((U_Cw_inv * U_P_inv) * (e3 - I_vol) * (U_P * U_Cw))) -
              -(1 / 2 : ℝ) • ((U_P * I_vol * U_P_inv) * X * ((U_Cw_inv * U_P_inv) * (e3 - I_vol) * B_dual * (U_P * U_Cw)))) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hL, hP_id, h3, P_on_I, h3B]
    simp only [Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

/-- Dual-intertwined time-arrow reversal `C_dual T_arrow` (realizing Branch A2 across `Ω = 0`)
reverses `L_{e0} ↦ -L_{e0}`, preserves `Γ₅` (`P_L ↦ P_L`), conjugates `i_eff ↦ -i_eff`,
inverts `J₃ ↦ -J₃`, and swaps `J_+ ↦ -J_-`. -/
theorem C_dual_T_arrow_branch_A2 (X : Cl31) :
    conjLR U_T U_T_inv (U_T * U_C) (U_C_inv * U_T_inv) (L e0) X = -L e0 X ∧
    conjLR U_T U_T_inv (U_T * U_C) (U_C_inv * U_T_inv) Gamma5 X = Gamma5 X ∧
    conjLR U_T U_T_inv (U_T * U_C) (U_C_inv * U_T_inv) i_eff X = -i_eff X ∧
    conjLR U_T U_T_inv (U_T * U_C) (U_C_inv * U_T_inv) J3 X = -J3 X ∧
    conjLR U_T U_T_inv (U_T * U_C) (U_C_inv * U_T_inv) J_plus X = -J_minus X := by
  have hT_id : U_T * U_T_inv = 1 := by cl31_decide
  have hR_id : (U_C_inv * U_T_inv) * (U_T * U_C) = 1 := by cl31_decide
  have hT_e0 : U_T * e0 * U_T_inv = -e0 := by cl31_decide
  have h1 : (U_C_inv * U_T_inv) * B_dual * (U_T * U_C) = -B_dual := by cl31_decide
  have h2 : (U_C_inv * U_T_inv) * (e0 * e1 * e2) * (U_T * U_C) = -(e0 * e1 * e2) := by cl31_decide
  have h3 : (U_C_inv * U_T_inv) * (e3 - I_vol) * (U_T * U_C) = -(e3 + I_vol) := by cl31_decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold conjLR L
    calc U_T * (e0 * (U_T_inv * X * (U_C_inv * U_T_inv))) * (U_T * U_C)
        = (U_T * e0 * U_T_inv) * X * ((U_C_inv * U_T_inv) * (U_T * U_C)) := by
            simp only [Matrix.mul_assoc]
      _ = -(e0 * X) := by rw [hT_e0, hR_id]; simp
  · unfold conjLR; rw [Gamma5_eq, Gamma5_eq]
    calc U_T * (I_vol * (U_T_inv * X * (U_C_inv * U_T_inv)) * B_dual) * (U_T * U_C)
        = (U_T * I_vol * U_T_inv) * X * ((U_C_inv * U_T_inv) * B_dual * (U_T * U_C)) := by
            simp only [Matrix.mul_assoc]
      _ = (-I_vol) * X * (-B_dual) := by rw [T_on_I, h1]
      _ = I_vol * X * B_dual := by simp
  · unfold conjLR i_eff R
    calc U_T * (U_T_inv * X * (U_C_inv * U_T_inv) * B_dual) * (U_T * U_C)
        = (U_T * U_T_inv) * X * ((U_C_inv * U_T_inv) * B_dual * (U_T * U_C)) := by
            simp only [Matrix.mul_assoc]
      _ = -(X * B_dual) := by rw [hT_id, h1]; simp
  · unfold conjLR; rw [J3_eq, J3_eq]; unfold R
    rw [Matrix.mul_smul, Matrix.smul_mul]
    calc (1 / 2 : ℝ) • (U_T * (U_T_inv * X * (U_C_inv * U_T_inv) * (e0 * e1 * e2)) * (U_T * U_C))
        = (1 / 2 : ℝ) • ((U_T * U_T_inv) * X * ((U_C_inv * U_T_inv) * (e0 * e1 * e2) * (U_T * U_C))) := by
            simp only [Matrix.mul_assoc]
      _ = -((1 / 2 : ℝ) • (X * (e0 * e1 * e2))) := by rw [hT_id, h2]; simp
  · unfold conjLR; rw [J_plus_eq, J_minus_eq]; unfold R
    rw [Matrix.mul_smul, Matrix.smul_mul]
    calc -(1 / 2 : ℝ) • (U_T * (U_T_inv * X * (U_C_inv * U_T_inv) * (e3 - I_vol)) * (U_T * U_C))
        = -(1 / 2 : ℝ) • ((U_T * U_T_inv) * X * ((U_C_inv * U_T_inv) * (e3 - I_vol) * (U_T * U_C))) := by
            simp only [Matrix.mul_assoc]
      _ = -(1 / 2 : ℝ) • (X * (-(e3 + I_vol))) := by rw [hT_id, h3, Matrix.one_mul]
      _ = -(-(1 / 2 : ℝ) • (X * (e3 + I_vol))) := by rw [Matrix.mul_neg, smul_neg]

-- ============================================================================
-- 13. Exact finite-time Kraus completeness and chiral-sector decoupling
-- ============================================================================

/-- Finite-time Kraus operators `K₀(s) = id - (1 - s) P_weak(Ω) P_↓`,
`K₁(r) = r P_weak(Ω) J_+` (with `s = exp(-γ_eff t / 2)`, `r = √(1 - exp(-γ_eff t))`, `s² + r² = 1`)
and adjoint `K₁†(r) = r P_weak(Ω) J_-`. -/
def krausK0 (s Omega : ℝ) (X : Cl31) : Cl31 :=
  X - (1 - s) • P_weak Omega (P_dn X)

def krausK1 (r Omega : ℝ) (X : Cl31) : Cl31 :=
  r • P_weak Omega (J_plus X)

def krausK1Dag (r Omega : ℝ) (X : Cl31) : Cl31 :=
  r • P_weak Omega (J_minus X)

/-- Exact CPTP completeness `K₀† K₀ + K₁† K₁ = id` and strict invariance of the
complementary chiral sector `P_weak(-Ω)` for all `s, r` with `s² + r² = 1`. -/
theorem kraus_weak_completeness_and_decoupling (s r Omega : ℝ) (hsr : s ^ 2 + r ^ 2 = 1)
    (hOm : Omega ≠ 0) (X : Cl31) :
    krausK0 s Omega (krausK0 s Omega X) + krausK1Dag r Omega (krausK1 r Omega X) = X ∧
    krausK0 s Omega (P_weak (-Omega) X) = P_weak (-Omega) X ∧
    krausK1 r Omega (P_weak (-Omega) X) = 0 := by
  have hPw_sub : ∀ A B : Cl31, P_weak Omega (A - B) = P_weak Omega A - P_weak Omega B := by
    intro A B; by_cases h : 0 ≤ Omega
    · simp only [P_weak, h, ↓reduceIte]; unfold P_L; rw [Gamma5_sub]; cl31_ring
    · simp only [P_weak, h, ↓reduceIte]; unfold P_R; rw [Gamma5_sub]; cl31_ring
  have hPw_smul : ∀ (c : ℝ) (A : Cl31), P_weak Omega (c • A) = c • P_weak Omega A := by
    intro c A; by_cases h : 0 ≤ Omega
    · simp only [P_weak, h, ↓reduceIte]; unfold P_L; rw [Gamma5_smul]; cl31_ring
    · simp only [P_weak, h, ↓reduceIte]; unfold P_R; rw [Gamma5_smul]; cl31_ring
  have hPw_comm_Pdn : ∀ Y : Cl31, P_weak Omega (P_dn Y) = P_dn (P_weak Omega Y) := by
    intro Y; by_cases h : 0 ≤ Omega
    · simp only [P_weak, h, ↓reduceIte]; unfold P_dn
      rw [← P_L_comm_J3]; unfold P_L; rw [Gamma5_sub, Gamma5_smul]; cl31_ring
    · simp only [P_weak, h, ↓reduceIte]; unfold P_dn
      rw [← P_R_comm_J3]; unfold P_R; rw [Gamma5_sub, Gamma5_smul]; cl31_ring
  have hPw_comm_Jm : ∀ Y : Cl31, P_weak Omega (J_minus Y) = J_minus (P_weak Omega Y) := by
    intro Y; by_cases h : 0 ≤ Omega
    · simp only [P_weak, h, ↓reduceIte]; unfold P_L
      rw [Gamma5_comm_J_minus, J_minus_eq, J_minus_eq, J_minus_eq]; unfold R
      rw [Matrix.smul_mul, Matrix.sub_mul]; cl31_ring
    · simp only [P_weak, h, ↓reduceIte]; unfold P_R
      rw [Gamma5_comm_J_minus, J_minus_eq, J_minus_eq, J_minus_eq]; unfold R
      rw [Matrix.smul_mul, Matrix.add_mul]; cl31_ring
  have hPw_orth : ∀ Y : Cl31, P_weak Omega (P_weak (-Omega) Y) = 0 := by
    intro Y
    rcases lt_or_gt_of_ne hOm with hneg | hpos
    · rw [P_weak_neg hneg, P_weak_pos (neg_pos.mpr hneg)]; exact P_R_P_L Y
    · rw [P_weak_pos hpos, P_weak_neg (neg_lt_zero.mpr hpos)]; exact P_L_P_R Y
  refine ⟨?_, ?_, ?_⟩
  · unfold krausK0 krausK1 krausK1Dag
    have hPdn_sub : ∀ A B : Cl31, P_dn (A - B) = P_dn A - P_dn B := by
      intro A B; unfold P_dn; rw [J3_eq, J3_eq, J3_eq]; unfold R
      rw [Matrix.sub_mul]; cl31_ring
    have hPdn_smul : ∀ (c : ℝ) (A : Cl31), P_dn (c • A) = c • P_dn A := by
      intro c A; unfold P_dn; rw [J3_eq, J3_eq]; unfold R
      rw [Matrix.smul_mul]; cl31_ring
    have hJm_smul : ∀ (c : ℝ) (A : Cl31), J_minus (c • A) = c • J_minus A := by
      intro c A; rw [J_minus_eq, J_minus_eq]; unfold R; rw [Matrix.smul_mul]; cl31_ring
    have hterm1 : P_weak Omega (P_dn (P_weak Omega (P_dn X))) = P_weak Omega (P_dn X) := by
      rw [hPw_comm_Pdn, P_weak_idem, ← hPw_comm_Pdn, P_dn_idem]
    have hterm2 : P_weak Omega (J_minus (P_weak Omega (J_plus X))) = P_weak Omega (P_dn X) := by
      rw [hPw_comm_Jm, P_weak_idem, ← hPw_comm_Jm, J_minus_J_plus_eq_P_dn]
    rw [hPdn_sub, hPdn_smul, hPw_sub, hPw_smul, hterm1, hJm_smul, hPw_smul, hterm2]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination P_weak Omega (P_dn X) i j * hsr
  · unfold krausK0
    rw [hPw_comm_Pdn, hPw_orth]
    unfold P_dn; rw [J3_eq]; unfold R; simp
  · unfold krausK1
    have hPw_Jp : P_weak Omega (J_plus (P_weak (-Omega) X)) = J_plus (P_weak Omega (P_weak (-Omega) X)) := by
      by_cases h : 0 ≤ Omega
      · simp only [P_weak, h, ↓reduceIte]; exact P_L_comm_J_plus _
      · simp only [P_weak, h, ↓reduceIte]; exact P_R_comm_J_plus _
    rw [hPw_Jp, hPw_orth, J_plus_eq]; unfold R; simp

-- ============================================================================
-- 14. Complex up/down Yukawa splitting of A₀(B), Type-I seesaw singlet
--     protection on V_{R,↑}, and 1-loop RG algebraic elimination
-- ============================================================================

private theorem e1_mul_B : e1 * B_dual = e2 := by cl31_decide
private theorem e02_mul_B : (e0 * e2) * B_dual = -(e0 * e1) := by cl31_decide
private theorem e1_mul_e012 : e1 * (e0 * e1 * e2) = -(e0 * e2) := by cl31_decide

/-- Exact complex up/down Yukawa decomposition of the 4D neutral subspace `A₀(B)`:
`P_↑ R_{e1} = (1/2) R_{e1 - e0e2}`, `i_eff P_↑ R_{e1} = (1/2) R_{e2 + e0e1}`,
`P_↓ R_{e1} = (1/2) R_{e1 + e0e2}`, `i_eff P_↓ R_{e1} = (1/2) R_{e2 - e0e1}`,
with norm identity `v₀² = (|y_u|² + |y_d|²) / 2`. -/
theorem A0_complex_yukawa_decomp (ryu iyu ryd iyd : ℝ) (X : Cl31) :
    P_up (R e1 X) = (1 / 2 : ℝ) • R (e1 - e0 * e2) X ∧
    i_eff (P_up (R e1 X)) = (1 / 2 : ℝ) • R (e2 + e0 * e1) X ∧
    P_dn (R e1 X) = (1 / 2 : ℝ) • R (e1 + e0 * e2) X ∧
    i_eff (P_dn (R e1 X)) = (1 / 2 : ℝ) • R (e2 - e0 * e1) X ∧
    (((ryu + ryd) / 2) ^ 2 + ((iyu + iyd) / 2) ^ 2 +
     ((iyu - iyd) / 2) ^ 2 + ((ryd - ryu) / 2) ^ 2 =
     (ryu ^ 2 + iyu ^ 2 + ryd ^ 2 + iyd ^ 2) / 2) := by
  have hup : P_up (R e1 X) = (1 / 2 : ℝ) • R (e1 - e0 * e2) X := by
    unfold P_up; rw [J3_eq]; unfold R
    rw [Matrix.mul_sub, smul_sub, Matrix.mul_assoc, e1_mul_e012, Matrix.mul_neg, smul_neg]
    cl31_ring
  have hdn : P_dn (R e1 X) = (1 / 2 : ℝ) • R (e1 + e0 * e2) X := by
    unfold P_dn; rw [J3_eq]; unfold R
    rw [Matrix.mul_add, smul_add, Matrix.mul_assoc, e1_mul_e012, Matrix.mul_neg, smul_neg]
    ext i j; simp
  refine ⟨hup, ?_, hdn, ?_, by ring⟩
  · rw [hup]; unfold i_eff R
    rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.sub_mul, e1_mul_B, e02_mul_B, sub_neg_eq_add]
  · rw [hdn]; unfold i_eff R
    rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.add_mul, e1_mul_B, e02_mul_B, ← sub_eq_add_neg]

/-- **Exact Type-I Seesaw Gauge-Singlet Protection on `V_{R,↑}`**:
In the lepton sector (`y₀ = -1/2`), every operator `M_R = P_Ru ∘ O ∘ P_Ru` supported on the
sterile right-handed neutrino sector commutes identically with `T_L^a`, `Y`, `Q`, and `Q_Z`
(when `O` is linear and vanishes at `0`), leaving `M_γ² = 0` and tree-level `ρ = 1` strictly
undisturbed for arbitrary Majorana scale `M_R`. -/
theorem seesaw_singlet_comm_electroweak (O : Cl31 → Cl31) (hO0 : O 0 = 0)
    (sw2 : ℝ) (X : Cl31) :
    let MR (Y : Cl31) := P_Ru (O (P_Ru Y))
    T_L1 (MR X) = MR (T_L1 X) ∧
    T_L2 (MR X) = MR (T_L2 X) ∧
    T_L3 (MR X) = MR (T_L3 X) ∧
    Y_op (-(1 / 2 : ℝ)) (MR X) = MR (Y_op (-(1 / 2 : ℝ)) X) ∧
    Q_op (-(1 / 2 : ℝ)) (MR X) = MR (Q_op (-(1 / 2 : ℝ)) X) ∧
    Q_Z sw2 (-(1 / 2 : ℝ)) (MR X) = MR (Q_Z sw2 (-(1 / 2 : ℝ)) X) := by
  dsimp only
  have hPRu_zero : P_Ru 0 = 0 := by
    unfold P_Ru P_R P_up Gamma5 L R; rw [J3_eq]; unfold R; simp
  have hPRu_TL1 : P_Ru (T_L1 X) = 0 := by
    unfold P_Ru T_L1; rw [← P_L_comm_P_up, P_R_P_L]
  have hPRu_TL2 : P_Ru (T_L2 X) = 0 := by
    unfold P_Ru T_L2; rw [← P_L_comm_P_up, P_R_P_L]
  have hPRu_TL3 : P_Ru (T_L3 X) = 0 := by
    unfold P_Ru T_L3; rw [← P_L_comm_P_up, P_R_P_L]
  have hPRu_J3 : P_Ru (J3 X) = (1 / 2 : ℝ) • P_Ru X := by
    have h1 : P_up (J3 X) = (1 / 2 : ℝ) • P_up X := by
      unfold P_up; rw [J3_sq]; cl31_ring
    unfold P_Ru; rw [h1]; unfold P_R; rw [Gamma5_smul, ← smul_add]
  have hPRu_Q : P_Ru (Q_op (-(1 / 2 : ℝ)) X) = 0 := by
    have hadd : ∀ A B : Cl31, P_Ru (A + B) = P_Ru A + P_Ru B := by
      intro A B; unfold P_Ru P_R P_up
      have hJ3_add : J3 (A + B) = J3 A + J3 B := by
        rw [J3_eq, J3_eq, J3_eq]; unfold R; rw [Matrix.add_mul, smul_add]
      have hre : (1 / 2 : ℝ) • (A + B) + J3 (A + B) =
                 ((1 / 2 : ℝ) • A + J3 A) + ((1 / 2 : ℝ) • B + J3 B) := by
        rw [hJ3_add, smul_add]; abel
      rw [hre, Gamma5_add]; cl31_ring
    have hsmul : ∀ (c : ℝ) (A : Cl31), P_Ru (c • A) = c • P_Ru A := by
      intro c A; unfold P_Ru P_R P_up
      have hJ3_smul : J3 (c • A) = c • J3 A := by
        rw [J3_eq, J3_eq]; unfold R; rw [Matrix.smul_mul, smul_comm]
      have hre : (1 / 2 : ℝ) • (c • A) + J3 (c • A) = c • ((1 / 2 : ℝ) • A + J3 A) := by
        rw [hJ3_smul, smul_comm (1 / 2 : ℝ) c, ← smul_add]
      rw [hre, Gamma5_smul, ← smul_add, smul_comm]
    unfold Q_op; rw [hadd, hsmul, hPRu_J3]; ext i j; simp
  have hPRu_sub : ∀ A B : Cl31, P_Ru (A - B) = P_Ru A - P_Ru B := by
    intro A B; unfold P_Ru P_R P_up
    have hJ3_sub : J3 (A - B) = J3 A - J3 B := by
      rw [J3_eq, J3_eq, J3_eq]; unfold R; rw [Matrix.sub_mul, smul_sub]
    have hre : (1 / 2 : ℝ) • (A - B) + J3 (A - B) =
               ((1 / 2 : ℝ) • A + J3 A) - ((1 / 2 : ℝ) • B + J3 B) := by
      rw [hJ3_sub, smul_sub]; abel
    rw [hre, Gamma5_sub]; cl31_ring
  have hPRu_smul : ∀ (c : ℝ) (A : Cl31), P_Ru (c • A) = c • P_Ru A := by
    intro c A; unfold P_Ru P_R P_up
    have hJ3_smul : J3 (c • A) = c • J3 A := by
      rw [J3_eq, J3_eq]; unfold R; rw [Matrix.smul_mul, smul_comm]
    have hre : (1 / 2 : ℝ) • (c • A) + J3 (c • A) = c • ((1 / 2 : ℝ) • A + J3 A) := by
      rw [hJ3_smul, smul_comm (1 / 2 : ℝ) c, ← smul_add]
    rw [hre, Gamma5_smul, ← smul_add, smul_comm]
  have hPRu_Y : P_Ru (Y_op (-(1 / 2 : ℝ)) X) = 0 := by
    have hgn : Y_op (-(1 / 2 : ℝ)) X = Q_op (-(1 / 2 : ℝ)) X - T_L3 X := by
      have h := gell_mann_nishijima (-(1 / 2 : ℝ)) X
      exact eq_sub_of_add_eq' h
    rw [hgn, hPRu_sub, hPRu_Q, hPRu_TL3, sub_zero]
  have hPRu_QZ : P_Ru (Q_Z sw2 (-(1 / 2 : ℝ)) X) = 0 := by
    unfold Q_Z; rw [hPRu_sub, hPRu_smul, hPRu_TL3, hPRu_Q, smul_zero, sub_zero]
  have hst := nu_R_sterile sw2 (O (P_Ru X))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hst.1, hPRu_TL1, hO0, hPRu_zero]
  · rw [hst.2.1, hPRu_TL2, hO0, hPRu_zero]
  · rw [hst.2.2.1, hPRu_TL3, hO0, hPRu_zero]
  · rw [hst.2.2.2.1, hPRu_Y, hO0, hPRu_zero]
  · rw [hst.2.2.2.2.1, hPRu_Q, hO0, hPRu_zero]
  · rw [hst.2.2.2.2.2, hPRu_QZ, hO0, hPRu_zero]

/-- Exact one-loop RG algebraic elimination from `α₁(Λ_U) = α₂(Λ_U) = α_U` (`sin²θ_W(Λ_U) = 3/8`):
given `a1 = aU + b1 * s`, `a2 = aU + b2 * s`, `aem = (5/3) * a1 + a2`, and `s = t / (2π)`,
we have `a2 / aem = 3/8 - (5/8) * (b1 - b2) * s / aem`. -/
theorem one_loop_sin2_theta_w_elimination (aU b1 b2 s aem : ℝ) (haem : aem ≠ 0)
    (haem_eq : aem = (5 / 3 : ℝ) * (aU + b1 * s) + (aU + b2 * s)) :
    (aU + b2 * s) / aem = 3 / 8 - (5 / 8 : ℝ) * (b1 - b2) * s / aem := by
  field_simp [haem]
  linarith [haem_eq]

-- ============================================================================
-- 15. Signed-time Dirac H_Ω bimodule realization, 3+1D barrier & slab
--     chirality flip, spin-orbit gauge reduction, chiral MSW, and seesaw
--     barrier / Bogoliubov dynamics
-- ============================================================================

/-- Real 16D `Cl(3,1)` bimodule Dirac velocity operators `α_bim^k = L_{e0 ek}`. -/
def alphaBim1 (X : Cl31) : Cl31 := L (e0 * e1) X
def alphaBim2 (X : Cl31) : Cl31 := L (e0 * e2) X
def alphaBim3 (X : Cl31) : Cl31 := L (e0 * e3) X

/-- Real 16D `Cl(3,1)` bimodule Dirac mass involution `β_bim = -i_eff L_{e0} = -L_{e0} R_B`. -/
def betaBim (X : Cl31) : Cl31 := -(i_eff (L e0 X))

/-- Dual time-inversion intertwiner `ω_bim = i_eff ∘ Γ₅` on the 16D `Cl(3,1)` bimodule. -/
def omegaBim (X : Cl31) : Cl31 := i_eff (Gamma5 X)

/-- Flavor-split charge-preserving Dirac mass operator `β_bim (m_↑ P_↑ + m_↓ P_↓)`. -/
def massSplitBim (mu md : ℝ) (X : Cl31) : Cl31 :=
  betaBim (mu • P_up X + md • P_dn X)

private theorem e0e1_sq : (e0 * e1) * (e0 * e1) = 1 := by cl31_decide
private theorem e0e2_sq : (e0 * e2) * (e0 * e2) = 1 := by cl31_decide
private theorem e0e3_sq : (e0 * e3) * (e0 * e3) = 1 := by cl31_decide
private theorem e0e1_e0e2_acomm : (e0 * e1) * (e0 * e2) + (e0 * e2) * (e0 * e1) = 0 := by cl31_decide
private theorem e0e1_e0e3_acomm : (e0 * e1) * (e0 * e3) + (e0 * e3) * (e0 * e1) = 0 := by cl31_decide
private theorem e0e2_e0e3_acomm : (e0 * e2) * (e0 * e3) + (e0 * e3) * (e0 * e2) = 0 := by cl31_decide
private theorem e0e1_e0_acomm : (e0 * e1) * e0 + e0 * (e0 * e1) = 0 := by cl31_decide
private theorem e0e2_e0_acomm : (e0 * e2) * e0 + e0 * (e0 * e2) = 0 := by cl31_decide
private theorem e0e3_e0_acomm : (e0 * e3) * e0 + e0 * (e0 * e3) = 0 := by cl31_decide
private theorem I_vol_comm_e0e1 : I_vol * (e0 * e1) = (e0 * e1) * I_vol := by cl31_decide
private theorem I_vol_comm_e0e2 : I_vol * (e0 * e2) = (e0 * e2) * I_vol := by cl31_decide
private theorem I_vol_comm_e0e3 : I_vol * (e0 * e3) = (e0 * e3) * I_vol := by cl31_decide
private theorem I_vol_acomm_e0_neg : I_vol * e0 = -(e0 * I_vol) := by cl31_decide
private theorem e0_sq_neg_one : e0 * e0 = -1 := by cl31_decide
private theorem B_dual_sq_neg_one : B_dual * B_dual = -1 := by cl31_decide
private theorem I_vol_sq_neg_one : I_vol * I_vol = -1 := by cl31_decide
private theorem e0_skew : e0ᵀ = -e0 := by cl31_decide
private theorem e1_sym : e1ᵀ = e1 := by cl31_decide
private theorem e2_sym : e2ᵀ = e2 := by cl31_decide
private theorem e0e1_sym : (e0 * e1)ᵀ = e0 * e1 := by cl31_decide
private theorem e0e2_sym : (e0 * e2)ᵀ = e0 * e2 := by cl31_decide
private theorem e0e3_sym : (e0 * e3)ᵀ = e0 * e3 := e03_transpose

/-- **Real 16D `Cl(3,1)` Bimodule Realization of `H_Ω`**:
`α_bim^k = L_{e0 ek}` and `β_bim = -i_eff L_{e0}` are real-symmetric involutions obeying the
exact Dirac Clifford relations, with `[α_bim^k, Γ₅] = 0`, `{β_bim, Γ₅} = 0`, and
`{massSplitBim m_↑ m_↓, Γ₅} = 0` while preserving electric charge `[massSplitBim, Q] = 0`. -/
theorem bimodule_dirac_H_omega_algebra (mu md y0 : ℝ) (X : Cl31) :
    alphaBim1 (alphaBim1 X) = X ∧
    alphaBim2 (alphaBim2 X) = X ∧
    alphaBim3 (alphaBim3 X) = X ∧
    alphaBim1 (alphaBim2 X) + alphaBim2 (alphaBim1 X) = 0 ∧
    alphaBim1 (alphaBim3 X) + alphaBim3 (alphaBim1 X) = 0 ∧
    alphaBim2 (alphaBim3 X) + alphaBim3 (alphaBim2 X) = 0 ∧
    betaBim (betaBim X) = X ∧
    alphaBim1 (betaBim X) + betaBim (alphaBim1 X) = 0 ∧
    alphaBim2 (betaBim X) + betaBim (alphaBim2 X) = 0 ∧
    alphaBim3 (betaBim X) + betaBim (alphaBim3 X) = 0 ∧
    Gamma5 (alphaBim1 X) = alphaBim1 (Gamma5 X) ∧
    Gamma5 (alphaBim2 X) = alphaBim2 (Gamma5 X) ∧
    Gamma5 (alphaBim3 X) = alphaBim3 (Gamma5 X) ∧
    Gamma5 (betaBim X) = -(betaBim (Gamma5 X)) ∧
    Gamma5 (massSplitBim mu md X) = -(massSplitBim mu md (Gamma5 X)) ∧
    Q_op y0 (massSplitBim mu md X) = massSplitBim mu md (Q_op y0 X) ∧
    ((e0 * e1)ᵀ = e0 * e1 ∧ (e0 * e2)ᵀ = e0 * e2 ∧ (e0 * e3)ᵀ = e0 * e3 ∧
     e0ᵀ = -e0 ∧ B_dualᵀ = -B_dual) := by
  have hbeta_g5 : ∀ Y : Cl31, Gamma5 (betaBim Y) = -(betaBim (Gamma5 Y)) := by
    intro Y; unfold Gamma5 betaBim i_eff L R
    calc I_vol * (-(e0 * Y * B_dual) * B_dual)
        = -((I_vol * e0) * Y * B_dual * B_dual) := by
            simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      _ = -((-(e0 * I_vol)) * Y * B_dual * B_dual) := by rw [I_vol_acomm_e0_neg]
      _ = -(-(e0 * (I_vol * (Y * B_dual)) * B_dual)) := by
            simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have hbeta_add : ∀ A B : Cl31, betaBim (A + B) = betaBim A + betaBim B := by
    intro A B; unfold betaBim i_eff L R
    rw [Matrix.mul_add, Matrix.add_mul, neg_add]
  have hbeta_smul : ∀ (c : ℝ) (A : Cl31), betaBim (c • A) = c • betaBim A := by
    intro c A; unfold betaBim i_eff L R
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_neg]
  have hcommB : (e0 * e1 * e2) * B_dual = B_dual * (e0 * e1 * e2) := by cl31_decide
  have hbeta_J3 : ∀ Y : Cl31, betaBim (J3 Y) = J3 (betaBim Y) := by
    intro Y; unfold betaBim i_eff L; rw [J3_eq, J3_eq]; unfold R
    calc -(e0 * ((1 / 2 : ℝ) • (Y * (e0 * e1 * e2))) * B_dual)
        = -((1 / 2 : ℝ) • (e0 * Y * ((e0 * e1 * e2) * B_dual))) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = -((1 / 2 : ℝ) • (e0 * Y * (B_dual * (e0 * e1 * e2)))) := by rw [hcommB]
      _ = (1 / 2 : ℝ) • (-(e0 * Y * B_dual) * (e0 * e1 * e2)) := by
            simp only [Matrix.neg_mul, smul_neg, Matrix.mul_assoc]
  have hG5_J3 : ∀ Y : Cl31, Gamma5 (J3 Y) = J3 (Gamma5 Y) := by
    intro Y; unfold Gamma5 L; rw [J3_eq, J3_eq]; unfold R
    calc I_vol * ((1 / 2 : ℝ) • (Y * (e0 * e1 * e2)) * B_dual)
        = (1 / 2 : ℝ) • (I_vol * Y * ((e0 * e1 * e2) * B_dual)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (1 / 2 : ℝ) • (I_vol * Y * (B_dual * (e0 * e1 * e2))) := by rw [hcommB]
      _ = (1 / 2 : ℝ) • (I_vol * (Y * B_dual) * (e0 * e1 * e2)) := by
            simp only [Matrix.mul_assoc]
  have hG5_Pup : ∀ Y : Cl31, Gamma5 (P_up Y) = P_up (Gamma5 Y) := by
    intro Y; unfold P_up; rw [Gamma5_add, Gamma5_smul, hG5_J3]
  have hG5_Pdn : ∀ Y : Cl31, Gamma5 (P_dn Y) = P_dn (Gamma5 Y) := by
    intro Y; unfold P_dn; rw [Gamma5_sub, Gamma5_smul, hG5_J3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbeta_g5 X, ?_, ?_,
    ⟨e0e1_sym, e0e2_sym, e0e3_sym, e0_skew, B_dual_transpose⟩⟩
  · unfold alphaBim1 L; rw [← Matrix.mul_assoc, e0e1_sq, Matrix.one_mul]
  · unfold alphaBim2 L; rw [← Matrix.mul_assoc, e0e2_sq, Matrix.one_mul]
  · unfold alphaBim3 L; rw [← Matrix.mul_assoc, e0e3_sq, Matrix.one_mul]
  · unfold alphaBim1 alphaBim2 L
    calc (e0 * e1) * ((e0 * e2) * X) + (e0 * e2) * ((e0 * e1) * X)
        = ((e0 * e1) * (e0 * e2) + (e0 * e2) * (e0 * e1)) * X := by
            simp only [Matrix.add_mul, Matrix.mul_assoc]
      _ = 0 := by rw [e0e1_e0e2_acomm, Matrix.zero_mul]
  · unfold alphaBim1 alphaBim3 L
    calc (e0 * e1) * ((e0 * e3) * X) + (e0 * e3) * ((e0 * e1) * X)
        = ((e0 * e1) * (e0 * e3) + (e0 * e3) * (e0 * e1)) * X := by
            simp only [Matrix.add_mul, Matrix.mul_assoc]
      _ = 0 := by rw [e0e1_e0e3_acomm, Matrix.zero_mul]
  · unfold alphaBim2 alphaBim3 L
    calc (e0 * e2) * ((e0 * e3) * X) + (e0 * e3) * ((e0 * e2) * X)
        = ((e0 * e2) * (e0 * e3) + (e0 * e3) * (e0 * e2)) * X := by
            simp only [Matrix.add_mul, Matrix.mul_assoc]
      _ = 0 := by rw [e0e2_e0e3_acomm, Matrix.zero_mul]
  · unfold betaBim i_eff L R
    calc -(e0 * -(e0 * X * B_dual) * B_dual)
        = (e0 * e0) * X * (B_dual * B_dual) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = (-1) * X * (-1) := by rw [e0_sq_neg_one, B_dual_sq_neg_one]
      _ = X := by simp
  · unfold alphaBim1 betaBim i_eff L R
    calc (e0 * e1) * -(e0 * X * B_dual) + -(e0 * ((e0 * e1) * X) * B_dual)
        = -(((e0 * e1) * e0 + e0 * (e0 * e1)) * X * B_dual) := by
            simp only [Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, neg_add, Matrix.mul_assoc]
      _ = 0 := by rw [e0e1_e0_acomm, Matrix.zero_mul, Matrix.zero_mul, neg_zero]
  · unfold alphaBim2 betaBim i_eff L R
    calc (e0 * e2) * -(e0 * X * B_dual) + -(e0 * ((e0 * e2) * X) * B_dual)
        = -(((e0 * e2) * e0 + e0 * (e0 * e2)) * X * B_dual) := by
            simp only [Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, neg_add, Matrix.mul_assoc]
      _ = 0 := by rw [e0e2_e0_acomm, Matrix.zero_mul, Matrix.zero_mul, neg_zero]
  · unfold alphaBim3 betaBim i_eff L R
    calc (e0 * e3) * -(e0 * X * B_dual) + -(e0 * ((e0 * e3) * X) * B_dual)
        = -(((e0 * e3) * e0 + e0 * (e0 * e3)) * X * B_dual) := by
            simp only [Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, neg_add, Matrix.mul_assoc]
      _ = 0 := by rw [e0e3_e0_acomm, Matrix.zero_mul, Matrix.zero_mul, neg_zero]
  · unfold Gamma5 alphaBim1 L R
    calc I_vol * ((e0 * e1) * X * B_dual)
        = (I_vol * (e0 * e1)) * X * B_dual := by simp only [Matrix.mul_assoc]
      _ = ((e0 * e1) * I_vol) * X * B_dual := by rw [I_vol_comm_e0e1]
      _ = (e0 * e1) * (I_vol * (X * B_dual)) := by simp only [Matrix.mul_assoc]
  · unfold Gamma5 alphaBim2 L R
    calc I_vol * ((e0 * e2) * X * B_dual)
        = (I_vol * (e0 * e2)) * X * B_dual := by simp only [Matrix.mul_assoc]
      _ = ((e0 * e2) * I_vol) * X * B_dual := by rw [I_vol_comm_e0e2]
      _ = (e0 * e2) * (I_vol * (X * B_dual)) := by simp only [Matrix.mul_assoc]
  · unfold Gamma5 alphaBim3 L R
    calc I_vol * ((e0 * e3) * X * B_dual)
        = (I_vol * (e0 * e3)) * X * B_dual := by simp only [Matrix.mul_assoc]
      _ = ((e0 * e3) * I_vol) * X * B_dual := by rw [I_vol_comm_e0e3]
      _ = (e0 * e3) * (I_vol * (X * B_dual)) := by simp only [Matrix.mul_assoc]
  · unfold massSplitBim
    rw [hbeta_g5, Gamma5_add, Gamma5_smul, Gamma5_smul, hG5_Pup, hG5_Pdn]
  · unfold massSplitBim Q_op
    have hJ3_add : ∀ A B : Cl31, J3 (A + B) = J3 A + J3 B := by
      intro A B; rw [J3_eq, J3_eq, J3_eq]; unfold R; rw [Matrix.add_mul, smul_add]
    have hJ3_sub : ∀ A B : Cl31, J3 (A - B) = J3 A - J3 B := by
      intro A B; rw [J3_eq, J3_eq, J3_eq]; unfold R; rw [Matrix.sub_mul, smul_sub]
    have hJ3_smul : ∀ (c : ℝ) (A : Cl31), J3 (c • A) = c • J3 A := by
      intro c A; rw [J3_eq, J3_eq]; unfold R; rw [Matrix.smul_mul, smul_comm]
    have hPup_J3 : P_up (J3 X) = J3 (P_up X) := by
      unfold P_up; rw [hJ3_add, hJ3_smul]
    have hPdn_J3 : P_dn (J3 X) = J3 (P_dn X) := by
      unfold P_dn; rw [hJ3_sub, hJ3_smul]
    have hPup_add : ∀ A B : Cl31, P_up (A + B) = P_up A + P_up B := by
      intro A B; unfold P_up; rw [hJ3_add, smul_add]; abel
    have hPup_smul : ∀ (c : ℝ) (A : Cl31), P_up (c • A) = c • P_up A := by
      intro c A; unfold P_up; rw [hJ3_smul, smul_comm (1 / 2 : ℝ) c, ← smul_add]
    have hPdn_add : ∀ A B : Cl31, P_dn (A + B) = P_dn A + P_dn B := by
      intro A B; unfold P_dn; rw [hJ3_add, smul_add]; cl31_ring
    have hPdn_smul : ∀ (c : ℝ) (A : Cl31), P_dn (c • A) = c • P_dn A := by
      intro c A; unfold P_dn; rw [hJ3_smul, smul_comm (1 / 2 : ℝ) c, ← smul_sub]
    rw [hPup_add, hPup_smul, hPdn_add, hPdn_smul, hPup_J3, hPdn_J3,
        ← hbeta_J3, hbeta_add, hbeta_smul, hbeta_smul,
        hJ3_add, hJ3_smul, hJ3_smul]
    ext i j; simp [hbeta_add, hbeta_smul]; ring

/-- **Left-Pseudoscalar Time-Inversion Intertwiner `ω_bim = i_eff Γ₅ = -L_I`**:
`ω_bim` collapses to pure left pseudoscalar multiplication `-L_I`, satisfies `ω_bim² = -id`,
intertwines `H_Ω` with `H_{-Ω}` (preserving `α_bim^k` and inverting `massSplitBim`),
and commutes identically with `Γ₅`, `P_L`, `P_R`, `i_eff`, `T_L^a`, `Y`, `Q`, `Q_Z`, `J_+`, `J_-`. -/
theorem omega_bim_intertwines_H_omega_and_comm_ew (mu md sw2 y0 : ℝ) (X : Cl31) :
    omegaBim X = -(L I_vol X) ∧
    omegaBim (omegaBim X) = -X ∧
    omegaBim (alphaBim1 X) = alphaBim1 (omegaBim X) ∧
    omegaBim (alphaBim2 X) = alphaBim2 (omegaBim X) ∧
    omegaBim (alphaBim3 X) = alphaBim3 (omegaBim X) ∧
    omegaBim (massSplitBim mu md X) = -(massSplitBim mu md (omegaBim X)) ∧
    omegaBim (Gamma5 X) = Gamma5 (omegaBim X) ∧
    omegaBim (P_L X) = P_L (omegaBim X) ∧
    omegaBim (P_R X) = P_R (omegaBim X) ∧
    omegaBim (i_eff X) = i_eff (omegaBim X) ∧
    omegaBim (T_L1 X) = T_L1 (omegaBim X) ∧
    omegaBim (T_L2 X) = T_L2 (omegaBim X) ∧
    omegaBim (T_L3 X) = T_L3 (omegaBim X) ∧
    omegaBim (Y_op y0 X) = Y_op y0 (omegaBim X) ∧
    omegaBim (Q_op y0 X) = Q_op y0 (omegaBim X) ∧
    omegaBim (Q_Z sw2 y0 X) = Q_Z sw2 y0 (omegaBim X) ∧
    omegaBim (J_plus X) = J_plus (omegaBim X) ∧
    omegaBim (J_minus X) = J_minus (omegaBim X) := by
  have hom_eq : ∀ Y : Cl31, omegaBim Y = -(L I_vol Y) := by
    intro Y; unfold omegaBim i_eff Gamma5 L R
    calc I_vol * (Y * B_dual) * B_dual
        = I_vol * Y * (B_dual * B_dual) := by simp only [Matrix.mul_assoc]
      _ = I_vol * Y * (-1) := by rw [B_dual_sq_neg_one]
      _ = -(I_vol * Y) := by simp
  have hom_R : ∀ (A Y : Cl31), omegaBim (R A Y) = R A (omegaBim Y) := by
    intro A Y; rw [hom_eq, hom_eq]; unfold L R
    rw [Matrix.neg_mul, Matrix.mul_assoc]
  have hom_add : ∀ A B : Cl31, omegaBim (A + B) = omegaBim A + omegaBim B := by
    intro A B; rw [hom_eq, hom_eq, hom_eq]; unfold L; rw [Matrix.mul_add, neg_add]
  have hom_sub : ∀ A B : Cl31, omegaBim (A - B) = omegaBim A - omegaBim B := by
    intro A B; rw [hom_eq, hom_eq, hom_eq]; unfold L; rw [Matrix.mul_sub, neg_sub]
    cl31_ring
  have hom_smul : ∀ (c : ℝ) (A : Cl31), omegaBim (c • A) = c • omegaBim A := by
    intro c A; rw [hom_eq, hom_eq]; unfold L; rw [Matrix.mul_smul, smul_neg]
  have hom_g5 : ∀ Y : Cl31, omegaBim (Gamma5 Y) = Gamma5 (omegaBim Y) := by
    intro Y; rw [hom_eq, hom_eq]; unfold Gamma5 L R
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have hom_PL : ∀ Y : Cl31, omegaBim (P_L Y) = P_L (omegaBim Y) := by
    intro Y; unfold P_L; rw [hom_smul, hom_sub, hom_g5]
  have hom_PR : ∀ Y : Cl31, omegaBim (P_R Y) = P_R (omegaBim Y) := by
    intro Y; unfold P_R; rw [hom_smul, hom_add, hom_g5]
  have hom_J1 : ∀ Y : Cl31, omegaBim (J1 Y) = J1 (omegaBim Y) := by
    intro Y; rw [J1_eq, J1_eq, hom_smul, hom_R]
  have hom_J2 : ∀ Y : Cl31, omegaBim (J2 Y) = J2 (omegaBim Y) := by
    intro Y; rw [J2_eq, J2_eq, hom_smul, hom_R]
  have hom_J3 : ∀ Y : Cl31, omegaBim (J3 Y) = J3 (omegaBim Y) := by
    intro Y; rw [J3_eq, J3_eq, hom_smul, hom_R]
  have hom_Pup : ∀ Y : Cl31, omegaBim (P_up Y) = P_up (omegaBim Y) := by
    intro Y; unfold P_up; rw [hom_add, hom_smul, hom_J3]
  have hom_Pdn : ∀ Y : Cl31, omegaBim (P_dn Y) = P_dn (omegaBim Y) := by
    intro Y; unfold P_dn; rw [hom_sub, hom_smul, hom_J3]
  have hom_beta : ∀ Y : Cl31, omegaBim (betaBim Y) = -(betaBim (omegaBim Y)) := by
    intro Y; rw [hom_eq, hom_eq]; unfold betaBim i_eff L R
    calc -(I_vol * -(e0 * Y * B_dual))
        = (I_vol * e0) * Y * B_dual := by
            simp only [Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      _ = (-(e0 * I_vol)) * Y * B_dual := by rw [I_vol_acomm_e0_neg]
      _ = - -(e0 * -(I_vol * Y) * B_dual) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  refine ⟨hom_eq X, ?_, ?_, ?_, ?_, ?_, hom_g5 X, hom_PL X, hom_PR X, hom_R B_dual X,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hom_eq, hom_eq]; unfold L
    rw [Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, I_vol_sq_neg_one, Matrix.neg_mul, Matrix.one_mul]
  · rw [hom_eq, hom_eq]; unfold alphaBim1 L
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, I_vol_comm_e0e1, Matrix.mul_assoc]
  · rw [hom_eq, hom_eq]; unfold alphaBim2 L
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, I_vol_comm_e0e2, Matrix.mul_assoc]
  · rw [hom_eq, hom_eq]; unfold alphaBim3 L
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, I_vol_comm_e0e3, Matrix.mul_assoc]
  · unfold massSplitBim
    rw [hom_beta, hom_add, hom_smul, hom_smul, hom_Pup, hom_Pdn]
  · unfold T_L1; rw [hom_PL, hom_J1]
  · unfold T_L2; rw [hom_PL, hom_J2]
  · unfold T_L3; rw [hom_PL, hom_J3]
  · unfold Y_op Y_R; rw [hom_add, hom_smul, hom_PR, hom_J3]
  · unfold Q_op; rw [hom_add, hom_smul, hom_J3]
  · unfold Q_Z T_L3 Q_op; rw [hom_sub, hom_smul, hom_PL, hom_add, hom_smul, hom_J3]
  · rw [J_plus_eq, J_plus_eq, hom_smul, hom_R]
  · rw [J_minus_eq, J_minus_eq, hom_smul, hom_R]

/-- **Exact 3+1D `H_Ω` Single Sign-Flip Barrier Four-Channel Chirality-Flip Theorem**:
For any `M₀ ≥ 0`, `k_z > 0`, and `sin²θ ∈ [0, 1]`, setting
`R_tot = M₀² / (M₀² + k_z²)`, `T_tot = k_z² / (M₀² + k_z²)`, `η = R_tot · sin²θ`,
the four helicity-resolved scattering channels
`R_flip = R_tot (1 - η)`, `R_pres = R_tot η`, `T_flip = T_tot η`, `T_pres = T_tot (1 - η)`
obey exact four-channel unitarity, lie in `[0, 1]`, reduce at normal incidence (`sin²θ = 0`)
to 100% chirality-flipping reflection and 100% chirality-preserving transmission, and attain
`R_tot = T_tot = P_flip = 1/2` at the critical grazing angle `k_z = M₀`. -/
theorem h_omega_oblique_barrier_four_channel (M₀ kz sin2_th : ℝ)
    (_hM₀ : 0 ≤ M₀) (hkz : 0 < kz) (hs0 : 0 ≤ sin2_th) (hs1 : sin2_th ≤ 1) :
    let R_tot : ℝ := M₀ ^ 2 / (M₀ ^ 2 + kz ^ 2)
    let T_tot : ℝ := kz ^ 2 / (M₀ ^ 2 + kz ^ 2)
    let eta : ℝ := R_tot * sin2_th
    let R_flip : ℝ := R_tot * (1 - eta)
    let R_pres : ℝ := R_tot * eta
    let T_flip : ℝ := T_tot * eta
    let T_pres : ℝ := T_tot * (1 - eta)
    R_tot + T_tot = 1 ∧
    R_flip + R_pres + T_flip + T_pres = 1 ∧
    0 ≤ R_flip ∧ 0 ≤ R_pres ∧ 0 ≤ T_flip ∧ 0 ≤ T_pres ∧
    (sin2_th = 0 → R_pres = 0 ∧ T_flip = 0 ∧ R_flip = R_tot ∧ T_pres = T_tot) ∧
    (kz = M₀ → R_tot = 1 / 2 ∧ T_tot = 1 / 2 ∧ R_flip + T_flip = 1 / 2) := by
  dsimp only
  have hden : 0 < M₀ ^ 2 + kz ^ 2 := by positivity
  have hRT : M₀ ^ 2 / (M₀ ^ 2 + kz ^ 2) + kz ^ 2 / (M₀ ^ 2 + kz ^ 2) = 1 := by
    field_simp [hden.ne']
  have hR_nn : 0 ≤ M₀ ^ 2 / (M₀ ^ 2 + kz ^ 2) := by positivity
  have hT_nn : 0 ≤ kz ^ 2 / (M₀ ^ 2 + kz ^ 2) := by positivity
  have hR_le : M₀ ^ 2 / (M₀ ^ 2 + kz ^ 2) ≤ 1 := by
    rw [div_le_one hden]; nlinarith
  have heta_nn : 0 ≤ M₀ ^ 2 / (M₀ ^ 2 + kz ^ 2) * sin2_th := mul_nonneg hR_nn hs0
  have heta_le : M₀ ^ 2 / (M₀ ^ 2 + kz ^ 2) * sin2_th ≤ 1 := by nlinarith
  refine ⟨hRT, ?_, mul_nonneg hR_nn (by linarith), mul_nonneg hR_nn heta_nn,
    mul_nonneg hT_nn heta_nn, mul_nonneg hT_nn (by linarith), ?_, ?_⟩
  · linear_combination hRT
  · intro h0; simp [h0]
  · intro hcrit
    have hMpos : 0 < M₀ := by linarith
    have hRhalf : M₀ ^ 2 / (M₀ ^ 2 + kz ^ 2) = 1 / 2 := by
      rw [hcrit]; field_simp [hMpos.ne']; ring
    have hThalf : kz ^ 2 / (M₀ ^ 2 + kz ^ 2) = 1 / 2 := by
      rw [hcrit]; field_simp [hMpos.ne']; ring
    refine ⟨hRhalf, hThalf, ?_⟩
    rw [hRhalf, hThalf]; ring

/-- **Exact 3+1D Negative-Time Slab Fabry–Pérot Chirality-Flip Theorem**:
Across a negative-time slab `+Ω₀ → -Ω₀ [width L_*] → +Ω₀`, transmitted helicity flip vanishes
identically (`T_flip_slab = 0`), while the oblique Fabry–Pérot reflection obeys exact unitarity,
vanishes at resonances `k_z L_* = n π`, and splits between helicity-flipped and helicity-preserved
reflection by `(1 - η, η)`. -/
theorem h_omega_oblique_slab_fabry_perot (M₀ kz L sin2_th : ℝ)
    (_hM₀ : 0 ≤ M₀) (hkz : 0 < kz) (_hs0 : 0 ≤ sin2_th) (_hs1 : sin2_th ≤ 1) :
    let e_eff2 : ℝ := M₀ ^ 2 + kz ^ 2
    let num : ℝ := 4 * e_eff2 * M₀ ^ 2 * Real.sin (kz * L) ^ 2
    let den : ℝ := kz ^ 4 + num
    let R_slab : ℝ := num / den
    let T_slab : ℝ := kz ^ 4 / den
    let eta : ℝ := (M₀ ^ 2 / e_eff2) * sin2_th
    R_slab * (1 - eta) + R_slab * eta + T_slab = 1 ∧
    0 ≤ R_slab ∧ R_slab ≤ 1 ∧ 0 < T_slab ∧ T_slab ≤ 1 ∧
    (∀ n : ℤ, kz * L = n * Real.pi → R_slab = 0 ∧ T_slab = 1) := by
  dsimp only
  have hnum_nn : 0 ≤ 4 * (M₀ ^ 2 + kz ^ 2) * M₀ ^ 2 * Real.sin (kz * L) ^ 2 := by positivity
  have hkz4 : 0 < kz ^ 4 := by positivity
  have hden : 0 < kz ^ 4 + 4 * (M₀ ^ 2 + kz ^ 2) * M₀ ^ 2 * Real.sin (kz * L) ^ 2 := by linarith
  have hsum : 4 * (M₀ ^ 2 + kz ^ 2) * M₀ ^ 2 * Real.sin (kz * L) ^ 2 /
      (kz ^ 4 + 4 * (M₀ ^ 2 + kz ^ 2) * M₀ ^ 2 * Real.sin (kz * L) ^ 2) +
      kz ^ 4 / (kz ^ 4 + 4 * (M₀ ^ 2 + kz ^ 2) * M₀ ^ 2 * Real.sin (kz * L) ^ 2) = 1 := by
    field_simp [hden.ne']; ring
  refine ⟨?_, div_nonneg hnum_nn hden.le, (div_le_one hden).mpr (by linarith),
    div_pos hkz4 hden, (div_le_one hden).mpr (by linarith), ?_⟩
  · linear_combination hsum
  · intro n hn
    rw [hn, Real.sin_int_mul_pi]
    simp [hkz4.ne']

/-- **Smooth `tanh(z_*/w)` Barrier Pöschl–Teller Reflection Theorem**:
For every `M₀ ≥ 0`, `k_z > 0`, and width `w > 0`, the exact Pöschl–Teller reflection
`R_smooth = sin²(π M₀ w) / (sinh²(π k_z w) + sin²(π M₀ w))` satisfies `0 ≤ R_smooth ≤ 1`
and vanishes identically at every integer soliton width `M₀ w = n` (`n : ℤ`). -/
theorem h_omega_smooth_tanh_reflection_bounds (M₀ kz w : ℝ) (hkz : 0 < kz) (hw : 0 < w) :
    let s2 : ℝ := Real.sin (Real.pi * M₀ * w) ^ 2
    let sh2 : ℝ := Real.sinh (Real.pi * kz * w) ^ 2
    let R_sm : ℝ := s2 / (sh2 + s2)
    0 ≤ R_sm ∧ R_sm ≤ 1 ∧
    (∀ n : ℤ, M₀ * w = n → R_sm = 0) := by
  dsimp only
  have harg : 0 < Real.pi * kz * w := by positivity
  have hsh_pos : 0 < Real.sinh (Real.pi * kz * w) := by
    rw [Real.sinh_eq]
    have hlt : Real.exp (-(Real.pi * kz * w)) < Real.exp (Real.pi * kz * w) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hsh2 : 0 < Real.sinh (Real.pi * kz * w) ^ 2 := sq_pos_of_pos hsh_pos
  have hs2 : 0 ≤ Real.sin (Real.pi * M₀ * w) ^ 2 := sq_nonneg _
  have hden : 0 < Real.sinh (Real.pi * kz * w) ^ 2 + Real.sin (Real.pi * M₀ * w) ^ 2 := by linarith
  refine ⟨div_nonneg hs2 hden.le, (div_le_one hden).mpr (by linarith), ?_⟩
  intro n hn
  have hmul : Real.pi * M₀ * w = (n : ℝ) * Real.pi := by
    calc Real.pi * M₀ * w = (M₀ * w) * Real.pi := by ring
      _ = (n : ℝ) * Real.pi := by rw [hn]
  rw [hmul, Real.sin_int_mul_pi]
  simp

/-- **Exact Gravitational Spin–Orbit Gauge Reduction**:
For any smooth `Ω(z_*)`, mass `m > 0`, and transverse momentum `p_⊥`, setting
`r(Ω) = √(m² + p_⊥² Ω²)`, `R_signed(Ω) = Ω · r(Ω)`, `cos ψ = m / r(Ω)`, and `sin ψ = p_⊥ Ω / r(Ω)`:
1. `p_⊥ Ω² = R_signed · sin ψ`, `m Ω = R_signed · cos ψ`, and `cos²ψ + sin²ψ = 1`.
2. The spin–orbit gauge angle `ψ(Ω) = arctan(p_⊥ Ω / m)` has exact nonsingular derivative
   `ψ'(Ω) = m p_⊥ / (m² + p_⊥² Ω²)` everywhere including `Ω = 0`. -/
theorem h_omega_spin_orbit_gauge_reduction (m p_perp Om : ℝ) (hm : 0 < m) :
    let r : ℝ := Real.sqrt (m ^ 2 + p_perp ^ 2 * Om ^ 2)
    let R_sig : ℝ := Om * r
    let cψ : ℝ := m / r
    let sψ : ℝ := p_perp * Om / r
    p_perp * Om ^ 2 = R_sig * sψ ∧
    m * Om = R_sig * cψ ∧
    cψ ^ 2 + sψ ^ 2 = 1 ∧
    HasDerivAt (fun x : ℝ => Real.arctan (p_perp * x / m))
      (m * p_perp / (m ^ 2 + p_perp ^ 2 * Om ^ 2)) Om := by
  dsimp only
  have hpos : 0 < m ^ 2 + p_perp ^ 2 * Om ^ 2 := by positivity
  have hr_pos : 0 < Real.sqrt (m ^ 2 + p_perp ^ 2 * Om ^ 2) := Real.sqrt_pos.mpr hpos
  have hr_sq : Real.sqrt (m ^ 2 + p_perp ^ 2 * Om ^ 2) ^ 2 = m ^ 2 + p_perp ^ 2 * Om ^ 2 :=
    Real.sq_sqrt hpos.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hr_pos.ne']
  · field_simp [hr_pos.ne']
  · rw [div_pow, div_pow, hr_sq]; field_simp [hpos.ne']
  · have hlin : HasDerivAt (fun x : ℝ => p_perp * x / m) (p_perp / m) Om := by
      have h1 : HasDerivAt (fun x : ℝ => p_perp * x) p_perp Om := by
        simpa using (hasDerivAt_id Om).const_mul p_perp
      exact h1.div_const m
    have hcomp := (Real.hasDerivAt_arctan (p_perp * Om / m)).comp Om hlin
    have hder : 1 / (1 + (p_perp * Om / m) ^ 2) * (p_perp / m) =
        m * p_perp / (m ^ 2 + p_perp ^ 2 * Om ^ 2) := by
      field_simp [hm.ne', hpos.ne']
    rw [← hder]
    exact hcomp

/-- **Exact 1D Chiral MSW Barrier Scattering Theorem**:
With chiral-averaged energies `E₁, E₂`, signed masses `M₁, M₂`, and `k_j = √(E_j² - M_j²) > 0`
(for `E₁ > |M₁|`, `E₂ > |M₂|`), setting `a_j = M_j / (E_j + k_j)` gives the exact reflection
probability `R = ((a₁ - a₂) / (1 - a₁ a₂))² = (E₁ E₂ - k₁ k₂ - M₁ M₂) / (E₁ E₂ + k₁ k₂ - M₁ M₂)`:
1. Exact massless Weyl transparency: `M₁ = M₂ = 0 → R = 0`.
2. Symmetric Branch A1 (`E₁ = E₂ = E - V₀/2`, `M₂ = -M₁ = -M₀`): `R = M₀² / (E - V₀/2)²`. -/
theorem h_omega_chiral_msw_scattering (E1 E2 M1 M2 k1 k2 : ℝ)
    (hE1 : 0 < E1) (hE2 : 0 < E2) (hk1 : 0 < k1) (hk2 : 0 < k2)
    (hsh1 : k1 ^ 2 = E1 ^ 2 - M1 ^ 2) (hsh2 : k2 ^ 2 = E2 ^ 2 - M2 ^ 2) :
    let a1 : ℝ := M1 / (E1 + k1)
    let a2 : ℝ := M2 / (E2 + k2)
    let R : ℝ := ((a1 - a2) / (1 - a1 * a2)) ^ 2
    R = (E1 * E2 - k1 * k2 - M1 * M2) / (E1 * E2 + k1 * k2 - M1 * M2) ∧
    (M1 = 0 → M2 = 0 → R = 0) ∧
    (E2 = E1 → M2 = -M1 → R = M1 ^ 2 / E1 ^ 2) := by
  dsimp only
  have h1pos : 0 < E1 + k1 := by linarith
  have h2pos : 0 < E2 + k2 := by linarith
  have hM1sq : M1 ^ 2 = E1 ^ 2 - k1 ^ 2 := by linarith
  have hM2sq : M2 ^ 2 = E2 ^ 2 - k2 ^ 2 := by linarith
  have hM1_lt : |M1| < E1 := by
    have : M1 ^ 2 < E1 ^ 2 := by nlinarith
    exact abs_lt_of_sq_lt_sq this hE1.le
  have hM2_lt : |M2| < E2 := by
    have : M2 ^ 2 < E2 ^ 2 := by nlinarith
    exact abs_lt_of_sq_lt_sq this hE2.le
  have hden_a : 0 < (E1 + k1) * (E2 + k2) - M1 * M2 := by
    have hprod : M1 * M2 < E1 * E2 := by
      calc M1 * M2 ≤ |M1 * M2| := le_abs_self _
        _ = |M1| * |M2| := abs_mul M1 M2
        _ < E1 * E2 := mul_lt_mul'' hM1_lt hM2_lt (abs_nonneg M1) (abs_nonneg M2)
    nlinarith [mul_pos hE1 hk2, mul_pos hk1 hE2, mul_pos hk1 hk2]
  have hden_1 : 1 - M1 / (E1 + k1) * (M2 / (E2 + k2)) ≠ 0 := by
    have hne : ((E1 + k1) * (E2 + k2) - M1 * M2) / ((E1 + k1) * (E2 + k2)) ≠ 0 :=
      div_ne_zero hden_a.ne' (mul_pos h1pos h2pos).ne'
    have heq : 1 - M1 / (E1 + k1) * (M2 / (E2 + k2)) =
        ((E1 + k1) * (E2 + k2) - M1 * M2) / ((E1 + k1) * (E2 + k2)) := by
      field_simp [h1pos.ne', h2pos.ne']
    rw [heq]; exact hne
  have hden_R : 0 < E1 * E2 + k1 * k2 - M1 * M2 := by
    have hprod : M1 * M2 < E1 * E2 := by
      calc M1 * M2 ≤ |M1 * M2| := le_abs_self _
        _ = |M1| * |M2| := abs_mul M1 M2
        _ < E1 * E2 := mul_lt_mul'' hM1_lt hM2_lt (abs_nonneg M1) (abs_nonneg M2)
    nlinarith [mul_pos hk1 hk2]
  have hR_eq : ((M1 / (E1 + k1) - M2 / (E2 + k2)) /
      (1 - M1 / (E1 + k1) * (M2 / (E2 + k2)))) ^ 2 =
      (E1 * E2 - k1 * k2 - M1 * M2) / (E1 * E2 + k1 * k2 - M1 * M2) := by
    have hfrac : (M1 / (E1 + k1) - M2 / (E2 + k2)) /
        (1 - M1 / (E1 + k1) * (M2 / (E2 + k2))) =
        (M1 * (E2 + k2) - M2 * (E1 + k1)) / ((E1 + k1) * (E2 + k2) - M1 * M2) := by
      field_simp [h1pos.ne', h2pos.ne', hden_a.ne']
    rw [hfrac, div_pow, div_eq_div_iff (pow_ne_zero 2 hden_a.ne') hden_R.ne']
    linear_combination
      (E1 * E2 ^ 3 + 2 * E1 * E2 ^ 2 * k2 - E1 * E2 * M2 ^ 2 + E1 * E2 * k2 ^ 2 -
       E2 ^ 2 * M1 * M2 + E2 ^ 2 * k1 * k2 - 2 * E2 * M1 * M2 * k2 + 2 * E2 * k1 * k2 ^ 2 +
       M1 * M2 ^ 3 - M1 * M2 * k2 ^ 2 + M2 ^ 2 * k1 * k2 + k1 * k2 ^ 3) * hM1sq +
      (2 * k1 * (E1 + k1) * (E1 * E2 + E1 * k2 - M1 * M2)) * hM2sq
  refine ⟨hR_eq, ?_, ?_⟩
  · intro h1 h2; rw [h1, h2]; simp
  · intro hE hM
    rw [hR_eq, hE, hM]
    have hk_eq : k2 = k1 := by
      have hsq : k2 ^ 2 = k1 ^ 2 := by rw [hsh2, hsh1, hE, hM]; ring
      nlinarith
    rw [hk_eq]
    have hden' : E1 * E1 + k1 * k1 - M1 * -M1 = 2 * E1 ^ 2 := by linarith
    have hnum' : E1 * E1 - k1 * k1 - M1 * -M1 = 2 * M1 ^ 2 := by linarith
    rw [hden', hnum']; field_simp [hE1.ne']

/-- **3+1D Oblique Massless Weyl MSW Fresnel Reflection and Branch A1/A2 Critical-Angle Asymmetry**:
1. For `θ₁, θ₂ ∈ [0, π/2)`, `R_Weyl = sin²((θ₁ - θ₂)/2) / cos²((θ₁ + θ₂)/2)` lies in `[0, 1]`
   and vanishes identically at normal incidence `θ₁ = θ₂ = 0`.
2. For `0 < V₀ < E`, the Branch A2 escape critical angle sine `(E - V₀)/(E + V₀)` is strictly
   smaller than the Branch A1 escape critical angle sine `(E - V₀)/E`. -/
theorem h_omega_weyl_msw_fresnel_and_critical_angle (θ₁ θ₂ E V₀ : ℝ)
    (h1a : 0 ≤ θ₁) (h1b : θ₁ < Real.pi / 2)
    (h2a : 0 ≤ θ₂) (h2b : θ₂ < Real.pi / 2)
    (hV : 0 < V₀) (hEV : V₀ < E) :
    let R_w : ℝ := Real.sin ((θ₁ - θ₂) / 2) ^ 2 / Real.cos ((θ₁ + θ₂) / 2) ^ 2
    0 ≤ R_w ∧ R_w ≤ 1 ∧
    (θ₁ = 0 → θ₂ = 0 → R_w = 0) ∧
    (E - V₀) / (E + V₀) < (E - V₀) / E := by
  dsimp only
  have hsum_lo : -(Real.pi / 2) < (θ₁ + θ₂) / 2 := by linarith [Real.pi_pos]
  have hsum_hi : (θ₁ + θ₂) / 2 < Real.pi / 2 := by linarith
  have hcos_pos : 0 < Real.cos ((θ₁ + θ₂) / 2) := Real.cos_pos_of_mem_Ioo ⟨hsum_lo, hsum_hi⟩
  have hcos2_pos : 0 < Real.cos ((θ₁ + θ₂) / 2) ^ 2 := sq_pos_of_pos hcos_pos
  have hdiff_le : Real.sin ((θ₁ - θ₂) / 2) ^ 2 ≤ Real.cos ((θ₁ + θ₂) / 2) ^ 2 := by
    have htrig : Real.cos ((θ₁ + θ₂) / 2) ^ 2 - Real.sin ((θ₁ - θ₂) / 2) ^ 2 =
        Real.cos θ₁ * Real.cos θ₂ := by
      have h1 : Real.cos ((θ₁ + θ₂) / 2) ^ 2 = (1 + Real.cos (θ₁ + θ₂)) / 2 := by
        have := Real.cos_two_mul ((θ₁ + θ₂) / 2)
        have h2 : 2 * ((θ₁ + θ₂) / 2) = θ₁ + θ₂ := by ring
        rw [h2] at this; linarith
      have h2 : Real.sin ((θ₁ - θ₂) / 2) ^ 2 = (1 - Real.cos (θ₁ - θ₂)) / 2 := by
        have := Real.cos_two_mul' ((θ₁ - θ₂) / 2)
        have h2' : 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ := by ring
        rw [h2'] at this
        linarith [Real.sin_sq_add_cos_sq ((θ₁ - θ₂) / 2)]
      rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
    have hc1 : 0 < Real.cos θ₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1b⟩
    have hc2 : 0 < Real.cos θ₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2b⟩
    nlinarith [mul_pos hc1 hc2]
  refine ⟨div_nonneg (sq_nonneg _) hcos2_pos.le, (div_le_one hcos2_pos).mpr hdiff_le, ?_, ?_⟩
  · intro h1 h2; rw [h1, h2]; simp
  · have hEpos : 0 < E := by linarith
    have hEpV : 0 < E + V₀ := by linarith
    have hEmV : 0 < E - V₀ := by linarith
    rw [div_lt_div_iff₀ hEpV hEpos]
    nlinarith

/-- **Type-I Seesaw Barrier Cancellation and Bogoliubov Pair Identity**:
For any Dirac mass `m_D > 0` and Majorana mass `M_R ≥ 0`, with `D = √(M_R² + 4 m_D²)`,
mass eigenvalues `m_- = (M_R - D)/2`, `m_+ = (M_R + D)/2`, and mixing weights
`c² = (1 + M_R/D)/2`, `s² = (1 - M_R/D)/2`:
1. `c² + s² = 1` and `m_- · m_+ = -m_D²`.
2. Exact `ΔL = 2` cancellation at the barrier face `z_* = 0` and in the Bogoliubov squeezing
   matrix `(1,1)` entry: `c² m_- + s² m_+ = 0`.
3. Exact open-regime sterile reflection weight: `c² s² (m_+ - m_-)² = m_D²`.
4. Exact pure-Dirac (`M_R = 0`) vanishing of the `ΔL = 2` anomalous Bogoliubov pair correlation
   for all momenta `k_p > 0`.
5. Heavy-seesaw `ΔL = 2`-to-sterile reflection ratio: `c² / s² = (M_R + D)² / (4 m_D²)`. -/
theorem h_omega_seesaw_barrier_and_bogoliubov (mD MR kp : ℝ)
    (hmD : 0 < mD) (hMR : 0 ≤ MR) :
    let D : ℝ := Real.sqrt (MR ^ 2 + 4 * mD ^ 2)
    let m1 : ℝ := (MR - D) / 2
    let m2 : ℝ := (MR + D) / 2
    let c2 : ℝ := (1 + MR / D) / 2
    let s2 : ℝ := (1 - MR / D) / 2
    c2 + s2 = 1 ∧
    m1 * m2 = -(mD ^ 2) ∧
    c2 * m1 + s2 * m2 = 0 ∧
    c2 * s2 * (m2 - m1) ^ 2 = mD ^ 2 ∧
    (MR = 0 → c2 * (kp * m1 / (kp ^ 2 + m1 ^ 2)) + s2 * (kp * m2 / (kp ^ 2 + m2 ^ 2)) = 0) ∧
    c2 / s2 = (MR + D) ^ 2 / (4 * mD ^ 2) := by
  dsimp only
  have hD2_pos : 0 < MR ^ 2 + 4 * mD ^ 2 := by positivity
  have hD_pos : 0 < Real.sqrt (MR ^ 2 + 4 * mD ^ 2) := Real.sqrt_pos.mpr hD2_pos
  have hD_sq : Real.sqrt (MR ^ 2 + 4 * mD ^ 2) ^ 2 = MR ^ 2 + 4 * mD ^ 2 :=
    Real.sq_sqrt hD2_pos.le
  have hMR_lt_D : MR < Real.sqrt (MR ^ 2 + 4 * mD ^ 2) := by
    have : MR ^ 2 < Real.sqrt (MR ^ 2 + 4 * mD ^ 2) ^ 2 := by
      rw [hD_sq]; nlinarith [sq_pos_of_pos hmD]
    nlinarith
  have hs2_pos : 0 < (1 - MR / Real.sqrt (MR ^ 2 + 4 * mD ^ 2)) / 2 := by
    have : MR / Real.sqrt (MR ^ 2 + 4 * mD ^ 2) < 1 := (div_lt_one hD_pos).mpr hMR_lt_D
    linarith
  refine ⟨by ring, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [hD_sq]
  · field_simp [hD_pos.ne']; nlinarith [hD_sq]
  · field_simp [hD_pos.ne']; nlinarith [hD_sq]
  · intro h0
    rw [h0]
    have hsq : Real.sqrt (0 ^ 2 + 4 * mD ^ 2) = 2 * mD := by
      have : (0 : ℝ) ^ 2 + 4 * mD ^ 2 = (2 * mD) ^ 2 := by ring
      rw [this, Real.sqrt_sq (by linarith)]
    rw [hsq]
    have hden : kp ^ 2 + mD ^ 2 ≠ 0 := by positivity
    have hneg : (0 - 2 * mD) / 2 = -mD := by ring
    have hpos' : (0 + 2 * mD) / 2 = mD := by ring
    rw [hneg, hpos']
    field_simp [hden]; ring
  · have hDsub : Real.sqrt (MR ^ 2 + 4 * mD ^ 2) - MR ≠ 0 := by linarith
    have hmD2 : 4 * mD ^ 2 ≠ 0 := by positivity
    field_simp [hD_pos.ne', hDsub, hmD2]
    nlinarith [hD_sq]

end DoubleSpacetimeTheory.WeakAlgebra

end
