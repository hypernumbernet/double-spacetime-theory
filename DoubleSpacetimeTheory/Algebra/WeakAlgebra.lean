import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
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

-- Integer lift `castZ : Matrix (Fin 4) (Fin 4) ℤ →+* Cl31` for instant `decide` proofs.

private abbrev Cl31Z := Matrix (Fin 4) (Fin 4) ℤ

private def castZ : Cl31Z →+* Cl31 :=
  RingHom.mapMatrix (Int.castRingHom ℝ)

private def zeroZ : Cl31Z := 0
private def oneZ : Cl31Z := 1

private def e0Z : Cl31Z := Matrix.of fun i j =>
  match i, j with
  | 0, 2 => -1 | 1, 3 => -1
  | 2, 0 =>  1 | 3, 1 =>  1
  | _, _ =>  0

private def e1Z : Cl31Z := Matrix.of fun i j =>
  match i, j with
  | 0, 2 =>  1 | 1, 3 =>  1
  | 2, 0 =>  1 | 3, 1 =>  1
  | _, _ =>  0

private def e2Z : Cl31Z := Matrix.of fun i j =>
  match i, j with
  | 0, 1 =>  1 | 1, 0 =>  1
  | 2, 3 => -1 | 3, 2 => -1
  | _, _ =>  0

private def e3Z : Cl31Z := Matrix.of fun i j =>
  match i, j with
  | 0, 0 =>  1 | 1, 1 => -1
  | 2, 2 => -1 | 3, 3 =>  1
  | _, _ =>  0

private lemma zero_eq_castZ : (0 : Cl31) = castZ zeroZ := (map_zero castZ).symm
private lemma one_eq_castZ : (1 : Cl31) = castZ oneZ := (map_one castZ).symm
private lemma castZ_neg (A : Cl31Z) : -castZ A = castZ (-A) := (map_neg castZ A).symm
private lemma castZ_add (A B : Cl31Z) : castZ A + castZ B = castZ (A + B) := (map_add castZ A B).symm
private lemma castZ_sub (A B : Cl31Z) : castZ A - castZ B = castZ (A - B) := (map_sub castZ A B).symm
private lemma castZ_mul (A B : Cl31Z) : castZ A * castZ B = castZ (A * B) := (map_mul castZ A B).symm
private lemma castZ_smul_two (A : Cl31Z) : (2 : ℝ) • castZ A = castZ ((2 : ℤ) • A) := by
  ext i j
  simp only [castZ, RingHom.mapMatrix_apply, Matrix.smul_apply, Matrix.map_apply,
             eq_intCast, smul_eq_mul, Int.cast_mul, Int.cast_ofNat]
private lemma castZ_smul_four (A : Cl31Z) : (4 : ℝ) • castZ A = castZ ((4 : ℤ) • A) := by
  ext i j
  simp only [castZ, RingHom.mapMatrix_apply, Matrix.smul_apply, Matrix.map_apply,
             eq_intCast, smul_eq_mul, Int.cast_mul, Int.cast_ofNat]

private lemma e0_eq_castZ : e0 = castZ e0Z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e0, e0Z, castZ, RingHom.mapMatrix_apply]

private lemma e1_eq_castZ : e1 = castZ e1Z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e1, e1Z, castZ, RingHom.mapMatrix_apply]

private lemma e2_eq_castZ : e2 = castZ e2Z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e2, e2Z, castZ, RingHom.mapMatrix_apply]

private lemma e3_eq_castZ : e3 = castZ e3Z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e3, e3Z, castZ, RingHom.mapMatrix_apply]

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

/-- Fast decision tactic for explicit 4×4 identities in `Cl(3,1)` via `ℤ`-matrix `decide`. -/
macro "cl31_decide" : tactic =>
  `(tactic| (
    simp only [I_vol, B_dual, T0, T1, T2, T3, U_P, U_P_inv, U_T, U_T_inv, U_C, U_C_inv,
               e0_eq_castZ, e1_eq_castZ, e2_eq_castZ, e3_eq_castZ,
               zero_eq_castZ, one_eq_castZ, castZ_neg, castZ_add, castZ_sub, castZ_mul,
               castZ_smul_two, castZ_smul_four]
    try exact congrArg castZ (by decide)))

private lemma e0_mul_e1_eq : e0 * e1 = m_e01 := by
  have hm : m_e01 = castZ (Matrix.of fun i j => match i, j with
      | 0, 0 => -1 | 1, 1 => -1 | 2, 2 => 1 | 3, 3 => 1 | _, _ => 0) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [m_e01, castZ, RingHom.mapMatrix_apply]
  rw [hm]; cl31_decide

private lemma B_dual_eq_m : B_dual = m_B := by
  have hm : m_B = castZ (Matrix.of fun i j => match i, j with
      | 0, 3 => -1 | 1, 2 => -1 | 2, 1 => 1 | 3, 0 => 1 | _, _ => 0) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [m_B, castZ, RingHom.mapMatrix_apply]
  rw [hm]; cl31_decide

private lemma e012_eq_m : e0 * e1 * e2 = m_e012 := by
  have hm : m_e012 = castZ (Matrix.of fun i j => match i, j with
      | 0, 1 => -1 | 1, 0 => -1 | 2, 3 => -1 | 3, 2 => -1 | _, _ => 0) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [m_e012, castZ, RingHom.mapMatrix_apply]
  rw [hm]; cl31_decide

private lemma I_vol_eq_m : I_vol = m_I := by
  have hm : m_I = castZ (Matrix.of fun i j => match i, j with
      | 0, 1 => 1 | 1, 0 => -1 | 2, 3 => -1 | 3, 2 => 1 | _, _ => 0) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [m_I, castZ, RingHom.mapMatrix_apply]
  rw [hm]; cl31_decide

private lemma T0_eq_m : T0 = m_B := B_dual_eq_m

private lemma T1_eq_m : T1 = m_T1 := by
  have hm : m_T1 = castZ (Matrix.of fun i j => match i, j with
      | 0, 3 => -1 | 1, 2 => 1 | 2, 1 => -1 | 3, 0 => 1 | _, _ => 0) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [m_T1, castZ, RingHom.mapMatrix_apply]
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
    simp [m_e01, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
  have x03 : X 0 3 = 0 := by
    have h := c01 0 3
    simp [m_e01, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
  have x12 : X 1 2 = 0 := by
    have h := c01 1 2
    simp [m_e01, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
  have x13 : X 1 3 = 0 := by
    have h := c01 1 3
    simp [m_e01, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
  have x20 : X 2 0 = 0 := by
    have h := c01 2 0
    simp [m_e01, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
  have x21 : X 2 1 = 0 := by
    have h := c01 2 1
    simp [m_e01, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
  have x30 : X 3 0 = 0 := by
    have h := c01 3 0
    simp [m_e01, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
  have x31 : X 3 1 = 0 := by
    have h := c01 3 1
    simp [m_e01, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
  -- Complex-structure constraint inside diagonal 2×2 blocks (commutation with e2 * e3)
  have x10 : X 1 0 = -X 0 1 := by
    have h := c23 0 0
    simp [e2, e3, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
  have x11 : X 1 1 = X 0 0 := by
    have h := c23 0 1
    simp [e2, e3, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
  have x23' : X 2 3 = -X 3 2 := by
    have h := c23 2 2
    simp [e2, e3, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
  have x22 : X 2 2 = X 3 3 := by
    have h := c23 2 3
    simp [e2, e3, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
  -- Locking upper and lower 2×2 blocks (commutation with e1 * e2)
  have x32 : X 3 2 = X 0 1 := by
    have h := c12 0 2
    simp [m_B, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
  have x33 : X 3 3 = X 0 0 := by
    have h := c12 0 3
    simp [m_B, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
  rw [I_vol_eq_m]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [m_I, Matrix.of_apply, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply] <;>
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
  ext i j; simp; ring

theorem P_R_idem (X : Cl31) : P_R (P_R X) = P_R X := by
  unfold P_R
  rw [Gamma5_smul, Gamma5_add, Gamma5_invol]
  ext i j; simp; ring

theorem P_L_P_R (X : Cl31) : P_L (P_R X) = 0 := by
  unfold P_L P_R
  rw [Gamma5_smul, Gamma5_add, Gamma5_invol]
  ext i j; simp; ring

theorem P_R_P_L (X : Cl31) : P_R (P_L X) = 0 := by
  unfold P_L P_R
  rw [Gamma5_smul, Gamma5_sub, Gamma5_invol]
  ext i j; simp; ring

theorem P_L_add_P_R (X : Cl31) : P_L X + P_R X = X := by
  unfold P_L P_R
  ext i j; simp; ring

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
    ext i j; simp; ring
  rw [h, T1_T2_bracket, Matrix.mul_smul, smul_smul]
  norm_num

theorem r2_r3_comm (X : Cl31) : r2 (r3 X) - r3 (r2 X) = r1 X := by
  unfold r1 r2 r3 R
  have h : (1 / 2 : ℝ) • (((1 / 2 : ℝ) • (X * T3)) * T2) -
           (1 / 2 : ℝ) • (((1 / 2 : ℝ) • (X * T2)) * T3) =
           (1 / 4 : ℝ) • (X * (T3 * T2 - T2 * T3)) := by
    simp only [Matrix.smul_mul, smul_smul, Matrix.mul_sub, Matrix.mul_assoc]
    ext i j; simp; ring
  rw [h, T2_T3_bracket, Matrix.mul_smul, smul_smul]
  norm_num

theorem r3_r1_comm (X : Cl31) : r3 (r1 X) - r1 (r3 X) = r2 X := by
  unfold r1 r2 r3 R
  have h : (1 / 2 : ℝ) • (((1 / 2 : ℝ) • (X * T1)) * T3) -
           (1 / 2 : ℝ) • (((1 / 2 : ℝ) • (X * T3)) * T1) =
           (1 / 4 : ℝ) • (X * (T1 * T3 - T3 * T1)) := by
    simp only [Matrix.smul_mul, smul_smul, Matrix.mul_sub, Matrix.mul_assoc]
    ext i j; simp; ring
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
  ext i j; simp; ring

theorem J_minus_eq (X : Cl31) : J_minus X = -(1 / 2 : ℝ) • R (e3 + I_vol) X := by
  unfold J_minus
  rw [J1_eq, J2_eq]
  unfold i_eff R
  rw [Matrix.smul_mul, Matrix.mul_assoc, T2_mul_B_sq, Matrix.mul_add]
  ext i j; simp; ring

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
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phiM2C, Matrix.of_apply, Matrix.one_apply]

theorem phiM2C_add (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    phiM2C (M + N) = phiM2C M + phiM2C N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phiM2C, Matrix.of_apply, Matrix.add_apply, Complex.add_re, Complex.add_im] <;>
    ring

theorem phiM2C_smul_real (c : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    phiM2C ((c : ℂ) • M) = c • phiM2C M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phiM2C, Matrix.of_apply, Matrix.smul_apply, Complex.mul_re, Complex.mul_im]

/-- Multiplicative homomorphism: `Φ(M N) = Φ(M) Φ(N)`. -/
theorem phiM2C_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    phiM2C (M * N) = phiM2C M * phiM2C N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phiM2C, Matrix.of_apply, Matrix.mul_apply,
          Fin.sum_univ_four, Fin.sum_univ_two,
          Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;>
    ring

/-- `*-`structure preservation: `Φ(Mᴴ) = (Φ(M))ᵀ`. -/
theorem phiM2C_conjTranspose (M : Matrix (Fin 2) (Fin 2) ℂ) :
    phiM2C Mᴴ = (phiM2C M)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phiM2C, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
          Complex.star_def]

/-- The image of `Φ` commutes with `B_dual = e1 e2`, i.e., lands inside `Z_{Cl(3,1)}(B)`. -/
theorem phiM2C_comm_B (M : Matrix (Fin 2) (Fin 2) ℂ) :
    phiM2C M * B_dual = B_dual * phiM2C M := by
  rw [B_dual_eq_m]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phiM2C, m_B, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four]

theorem psiCl31_phiM2C (M : Matrix (Fin 2) (Fin 2) ℂ) :
    psiCl31 (phiM2C M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [psiCl31, phiM2C, Matrix.of_apply]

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
      have h := c 0 0; simp [m_B, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
    have h31 : X 3 1 = -X 0 2 := by
      have h := c 0 1; simp [m_B, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
    have h32 : X 3 2 = X 0 1 := by
      have h := c 0 2; simp [m_B, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
    have h33 : X 3 3 = X 0 0 := by
      have h := c 0 3; simp [m_B, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
    have h20 : X 2 0 = -X 1 3 := by
      have h := c 1 0; simp [m_B, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
    have h21 : X 2 1 = -X 1 2 := by
      have h := c 1 1; simp [m_B, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
    have h22 : X 2 2 = X 1 1 := by
      have h := c 1 2; simp [m_B, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
    have h23 : X 2 3 = X 1 0 := by
      have h := c 1 3; simp [m_B, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [phiM2C, psiCl31, Matrix.of_apply] <;>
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
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [H2, e0, e3, m_H2, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four]

theorem phiM2C_pauli0 : phiM2C pauli0 = H0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [phiM2C, pauli0, H0, Matrix.of_apply, Matrix.one_apply]

theorem phiM2C_pauli1 : phiM2C pauli1 = H1 := by
  rw [H1_eq_m]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [phiM2C, pauli1, m_e012, Matrix.of_apply, Matrix.neg_apply]

theorem phiM2C_pauli2 : phiM2C pauli2 = H2 := by
  rw [H2_eq_m]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [phiM2C, pauli2, m_H2, Matrix.of_apply]

theorem phiM2C_pauli3 : phiM2C pauli3 = H3 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [phiM2C, pauli3, H3, e3, Matrix.of_apply]

theorem phiM2C_I_pauli0 : phiM2C (Complex.I • pauli0) = T0 := by
  rw [T0_eq_m]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [phiM2C, pauli0, m_B, Matrix.of_apply, Matrix.smul_apply]

theorem phiM2C_I_pauli1 : phiM2C (Complex.I • pauli1) = T3 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [phiM2C, pauli1, T3, e0, Matrix.of_apply, Matrix.smul_apply]

theorem phiM2C_I_pauli2 : phiM2C (Complex.I • pauli2) = I_vol := by
  rw [I_vol_eq_m]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [phiM2C, pauli2, m_I, Matrix.of_apply, Matrix.smul_apply]

theorem phiM2C_I_pauli3 : phiM2C (Complex.I • pauli3) = T1 := by
  rw [T1_eq_m]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [phiM2C, pauli3, m_T1, Matrix.of_apply, Matrix.smul_apply]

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
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phiM2C, psiCl31, H0, H3, T3, e0, e3, m_e012, m_H2, m_B, m_T1, m_I,
          Matrix.of_apply, Matrix.one_apply, Matrix.add_apply,
          Matrix.neg_apply, Matrix.smul_apply] <;>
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
  simp [H0, H3, T3, e0, e3, m_e012, m_H2, m_B, m_T1, m_I,
        Matrix.of_apply, Matrix.one_apply, Matrix.add_apply,
        Matrix.neg_apply, Matrix.smul_apply]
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
  ext i j; simp; ring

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
  ext i j; simp; ring

theorem P_R_comm_J_plus (X : Cl31) : P_R (J_plus X) = J_plus (P_R X) := by
  unfold P_R
  rw [Gamma5_comm_J_plus, J_plus_eq, J_plus_eq, J_plus_eq]
  unfold R
  rw [Matrix.smul_mul, Matrix.add_mul]
  ext i j; simp; ring

theorem P_L_comm_P_up (X : Cl31) : P_L (P_up X) = P_up (P_L X) := by
  have hG := (charge_parity_preserving X).2
  unfold P_L P_up
  rw [Gamma5_add, Gamma5_smul, hG, J3_eq, J3_eq, J3_eq]
  unfold R
  rw [Matrix.smul_mul, Matrix.sub_mul]
  ext i j; simp; ring

theorem P_R_comm_P_up (X : Cl31) : P_R (P_up X) = P_up (P_R X) := by
  have hG := (charge_parity_preserving X).2
  unfold P_R P_up
  rw [Gamma5_add, Gamma5_smul, hG, J3_eq, J3_eq, J3_eq]
  unfold R
  rw [Matrix.smul_mul, Matrix.add_mul]
  ext i j; simp; ring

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
  unfold P_up; rw [J3_J_plus_eq]; ext i j; simp; ring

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
      unfold P_L; rw [Gamma5_smul, Gamma5_sub, Gamma5_invol]; ext i j; simp; ring
    unfold P_R
    rw [hG, hG_PL]
    unfold L
    rw [Matrix.mul_neg, neg_neg]
    ext i j; simp; ring
  have hPup_Lv : P_up (L v (P_L (J_plus X))) = L v (P_L (J_plus X)) := by
    have hcomm : P_up (L v (P_L (J_plus X))) = L v (P_up (P_L (J_plus X))) := by
      unfold P_up; rw [J3_eq, J3_eq]; unfold L R
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]
    rw [hcomm, ← P_L_comm_P_up, P_up_J_plus]
  unfold P_Ru
  rw [hPup_Lv, hPL_Lv]

end DoubleSpacetimeTheory.WeakAlgebra

end
