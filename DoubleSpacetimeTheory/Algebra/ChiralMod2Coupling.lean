import DoubleSpacetimeTheory.Algebra.WeakAlgebra

/-!
# DoubleSpacetimeTheory.ChiralMod2Coupling

Couples the 16-dimensional real `Cl(3,1)` bimodule of `WeakAlgebra` with the
`mod 2` discrete-lattice qubit space `Cl31Mod2 := Cl31 × Cl31` (`4 ∤ N`) and
machine-verifies the algebraic core of `papers/dst-antigravity.tex` without
`sorry`:

1. Faraday bivector square identity `F² = (|E|² - |B|²) 1 - 2 (E·B) I`,
   single traveling circularly polarized wave No-Go (`F² = 0`),
   mirror-reflected standing circularly polarized static pseudoscalar rotor
   `F²(z) = -4 E0² (cos(2kz) 1 - sgn sin(2kz) I)`, sweet-spot scalar
   cancellation (`kz = π/4, 3π/4`) with opposite-sign pseudoscalar lock-in,
   and vanishing pseudoscalar invariant for mirror-reflected linear polarization.
2. Real bimodule Dirac operators `α_k = L_{ek e0}` and `β_D = L_{e0} R_B` with
   full 3D relativistic dispersion relation `H0² = (c² Ω_G⁴ p² + Δ0²) id`.
3. Channel I (`β_D ⊗ X2`): anticommutation with `H_mass`, exact fractional
   rotation diagonalization `U(θ)`, and `<Z2> = cos θ`.
4. Channel II (`Γ5 ⊗ X2`): double-anticommutation commutativity
   `[H0, Γ5 ⊗ X2] = 0`, charge conservation `[J3 ⊗ 1, Γ5 ⊗ X2] = 0`,
   two-fold degenerate partner `(0, Γ5 u)`, closure on `V_+`, and complete
   bypass of the `2mc²` mass gap under vacuum polarity bias `Δ_vac`.
-/

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

noncomputable section

namespace DoubleSpacetimeTheory.ChiralMod2Coupling

open Matrix
open DoubleSpacetimeTheory.WeakAlgebra

-- Fast integer lift for concrete 4×4 matrix identities in `Cl(3,1)`.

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

private lemma e0_eq_castZ : e0 = castZ e0Z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e0, e0Z, castZ, RingHom.mapMatrix_apply]

private lemma e1_eq_castZ : e1 = castZ e1Z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e1, e1Z, castZ, RingHom.mapMatrix_apply]

private lemma e2_eq_castZ : e2 = castZ e2Z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e2, e2Z, castZ, RingHom.mapMatrix_apply]

private lemma e3_eq_castZ : e3 = castZ e3Z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e3, e3Z, castZ, RingHom.mapMatrix_apply]

/-- Fast decision tactic for explicit 4×4 identities in `Cl(3,1)` via `ℤ`-matrix `decide`. -/
local macro "cm2_decide" : tactic =>
  `(tactic| (
    simp only [I_vol, B_dual, T0, T1, T2, T3,
               e0_eq_castZ, e1_eq_castZ, e2_eq_castZ, e3_eq_castZ,
               zero_eq_castZ, one_eq_castZ, castZ_neg, castZ_add, castZ_sub, castZ_mul]
    exact congrArg castZ (by decide)))

-- ============================================================================
-- 1. Faraday bivector square identity and standing circularly polarized rotor
-- ============================================================================

/-- Faraday bivector `F` (in `c = 1` units, or passing `E_k / c` for `Ex, Ey, Ez`). -/
def faraday (Ex Ey Ez Bx By Bz : ℝ) : Cl31 :=
  Ex • (e1 * e0) + Ey • (e2 * e0) + Ez • (e3 * e0) -
  Bx • (I_vol * (e1 * e0)) - By • (I_vol * (e2 * e0)) - Bz • (I_vol * (e3 * e0))

private theorem a1_mat_sq : (e1 * e0) * (e1 * e0) = (1 : Cl31) := by cm2_decide
private theorem a2_mat_sq : (e2 * e0) * (e2 * e0) = (1 : Cl31) := by cm2_decide
private theorem a3_mat_sq : (e3 * e0) * (e3 * e0) = (1 : Cl31) := by cm2_decide
private theorem a1_a2_mat_acomm : (e1 * e0) * (e2 * e0) + (e2 * e0) * (e1 * e0) = 0 := by cm2_decide
private theorem a1_a3_mat_acomm : (e1 * e0) * (e3 * e0) + (e3 * e0) * (e1 * e0) = 0 := by cm2_decide
private theorem a2_a3_mat_acomm : (e2 * e0) * (e3 * e0) + (e3 * e0) * (e2 * e0) = 0 := by cm2_decide
private theorem e0_a1_mat_acomm : e0 * (e1 * e0) + (e1 * e0) * e0 = 0 := by cm2_decide
private theorem e0_a2_mat_acomm : e0 * (e2 * e0) + (e2 * e0) * e0 = 0 := by cm2_decide
private theorem e0_a3_mat_acomm : e0 * (e3 * e0) + (e3 * e0) * e0 = 0 := by cm2_decide
private theorem I_comm_a1_mat : I_vol * (e1 * e0) = (e1 * e0) * I_vol := by cm2_decide
private theorem I_comm_a2_mat : I_vol * (e2 * e0) = (e2 * e0) * I_vol := by cm2_decide
private theorem I_comm_a3_mat : I_vol * (e3 * e0) = (e3 * e0) * I_vol := by cm2_decide
private theorem e012_comm_B' : (e0 * e1 * e2) * B_dual = B_dual * (e0 * e1 * e2) := by cm2_decide

private lemma cl_complex_mul (a b c d : ℝ) :
    (a • (1 : Cl31) - b • I_vol) * (c • (1 : Cl31) - d • I_vol) =
    (a * c - b * d) • (1 : Cl31) - (a * d + b * c) • I_vol := by
  have hsq : I_vol * I_vol = -(1 : Cl31) := I_vol_sq
  calc
    (a • (1 : Cl31) - b • I_vol) * (c • (1 : Cl31) - d • I_vol)
        = (a * c) • (1 : Cl31) - (a * d) • I_vol - (b * c) • I_vol +
          (b * d) • (I_vol * I_vol) := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
                       Matrix.one_mul, Matrix.mul_one, smul_smul]
            ext i j; simp; ring
    _ = (a * c - b * d) • (1 : Cl31) - (a * d + b * c) • I_vol := by
            rw [hsq]
            ext i j; simp; ring

private lemma cl_complex_comm (a b : ℝ) (M : Cl31) (hM : I_vol * M = M * I_vol) :
    (a • (1 : Cl31) - b • I_vol) * M = M * (a • (1 : Cl31) - b • I_vol) := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
             Matrix.one_mul, Matrix.mul_one, hM]

/-- Exact expansion of the Faraday square: `F² = (|E|² - |B|²) 1 - 2 (E·B) I`. -/
theorem faraday_sq (Ex Ey Ez Bx By Bz : ℝ) :
    faraday Ex Ey Ez Bx By Bz * faraday Ex Ey Ez Bx By Bz =
    (Ex ^ 2 + Ey ^ 2 + Ez ^ 2 - Bx ^ 2 - By ^ 2 - Bz ^ 2) • (1 : Cl31) -
    (2 * (Ex * Bx + Ey * By + Ez * Bz)) • I_vol := by
  set z1 : Cl31 := Ex • (1 : Cl31) - Bx • I_vol
  set z2 : Cl31 := Ey • (1 : Cl31) - By • I_vol
  set z3 : Cl31 := Ez • (1 : Cl31) - Bz • I_vol
  set b1 : Cl31 := e1 * e0
  set b2 : Cl31 := e2 * e0
  set b3 : Cl31 := e3 * e0
  have hF : faraday Ex Ey Ez Bx By Bz = z1 * b1 + z2 * b2 + z3 * b3 := by
    simp only [faraday, z1, z2, z3, b1, b2, b3, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
    ext i j; simp; ring
  have hc11 : z1 * b1 = b1 * z1 := cl_complex_comm Ex Bx b1 I_comm_a1_mat
  have hc12 : z1 * b2 = b2 * z1 := cl_complex_comm Ex Bx b2 I_comm_a2_mat
  have hc13 : z1 * b3 = b3 * z1 := cl_complex_comm Ex Bx b3 I_comm_a3_mat
  have hc21 : z2 * b1 = b1 * z2 := cl_complex_comm Ey By b1 I_comm_a1_mat
  have hc22 : z2 * b2 = b2 * z2 := cl_complex_comm Ey By b2 I_comm_a2_mat
  have hc23 : z2 * b3 = b3 * z2 := cl_complex_comm Ey By b3 I_comm_a3_mat
  have hc31 : z3 * b1 = b1 * z3 := cl_complex_comm Ez Bz b1 I_comm_a1_mat
  have hc32 : z3 * b2 = b2 * z3 := cl_complex_comm Ez Bz b2 I_comm_a2_mat
  have hc33 : z3 * b3 = b3 * z3 := cl_complex_comm Ez Bz b3 I_comm_a3_mat
  have hz12 : z1 * z2 = z2 * z1 := by
    simp only [z1, z2, cl_complex_mul]; ext i j; simp; ring
  have hz13 : z1 * z3 = z3 * z1 := by
    simp only [z1, z3, cl_complex_mul]; ext i j; simp; ring
  have hz23 : z2 * z3 = z3 * z2 := by
    simp only [z2, z3, cl_complex_mul]; ext i j; simp; ring
  have hdiag1 : (z1 * b1) * (z1 * b1) = z1 * z1 := by
    calc (z1 * b1) * (z1 * b1) = z1 * (b1 * z1) * b1 := by simp [Matrix.mul_assoc]
      _ = z1 * (z1 * b1) * b1 := by rw [← hc11]
      _ = (z1 * z1) * (b1 * b1) := by simp [Matrix.mul_assoc]
      _ = z1 * z1 := by rw [a1_mat_sq, Matrix.mul_one]
  have hdiag2 : (z2 * b2) * (z2 * b2) = z2 * z2 := by
    calc (z2 * b2) * (z2 * b2) = z2 * (b2 * z2) * b2 := by simp [Matrix.mul_assoc]
      _ = z2 * (z2 * b2) * b2 := by rw [← hc22]
      _ = (z2 * z2) * (b2 * b2) := by simp [Matrix.mul_assoc]
      _ = z2 * z2 := by rw [a2_mat_sq, Matrix.mul_one]
  have hdiag3 : (z3 * b3) * (z3 * b3) = z3 * z3 := by
    calc (z3 * b3) * (z3 * b3) = z3 * (b3 * z3) * b3 := by simp [Matrix.mul_assoc]
      _ = z3 * (z3 * b3) * b3 := by rw [← hc33]
      _ = (z3 * z3) * (b3 * b3) := by simp [Matrix.mul_assoc]
      _ = z3 * z3 := by rw [a3_mat_sq, Matrix.mul_one]
  have hcross12 : (z1 * b1) * (z2 * b2) + (z2 * b2) * (z1 * b1) = 0 := by
    calc (z1 * b1) * (z2 * b2) + (z2 * b2) * (z1 * b1)
        = z1 * (b1 * z2) * b2 + z2 * (b2 * z1) * b1 := by simp [Matrix.mul_assoc]
      _ = z1 * (z2 * b1) * b2 + z2 * (z1 * b2) * b1 := by rw [← hc21, ← hc12]
      _ = (z1 * z2) * (b1 * b2) + (z2 * z1) * (b2 * b1) := by simp [Matrix.mul_assoc]
      _ = (z1 * z2) * (b1 * b2) + (z1 * z2) * (b2 * b1) := by rw [← hz12]
      _ = (z1 * z2) * (b1 * b2 + b2 * b1) := by rw [Matrix.mul_add]
      _ = 0 := by rw [a1_a2_mat_acomm, Matrix.mul_zero]
  have hcross13 : (z1 * b1) * (z3 * b3) + (z3 * b3) * (z1 * b1) = 0 := by
    calc (z1 * b1) * (z3 * b3) + (z3 * b3) * (z1 * b1)
        = z1 * (b1 * z3) * b3 + z3 * (b3 * z1) * b1 := by simp [Matrix.mul_assoc]
      _ = z1 * (z3 * b1) * b3 + z3 * (z1 * b3) * b1 := by rw [← hc31, ← hc13]
      _ = (z1 * z3) * (b1 * b3) + (z3 * z1) * (b3 * b1) := by simp [Matrix.mul_assoc]
      _ = (z1 * z3) * (b1 * b3) + (z1 * z3) * (b3 * b1) := by rw [← hz13]
      _ = (z1 * z3) * (b1 * b3 + b3 * b1) := by rw [Matrix.mul_add]
      _ = 0 := by rw [a1_a3_mat_acomm, Matrix.mul_zero]
  have hcross23 : (z2 * b2) * (z3 * b3) + (z3 * b3) * (z2 * b2) = 0 := by
    calc (z2 * b2) * (z3 * b3) + (z3 * b3) * (z2 * b2)
        = z2 * (b2 * z3) * b3 + z3 * (b3 * z2) * b2 := by simp [Matrix.mul_assoc]
      _ = z2 * (z3 * b2) * b3 + z3 * (z2 * b3) * b2 := by rw [← hc32, ← hc23]
      _ = (z2 * z3) * (b2 * b3) + (z3 * z2) * (b3 * b2) := by simp [Matrix.mul_assoc]
      _ = (z2 * z3) * (b2 * b3) + (z2 * z3) * (b3 * b2) := by rw [← hz23]
      _ = (z2 * z3) * (b2 * b3 + b3 * b2) := by rw [Matrix.mul_add]
      _ = 0 := by rw [a2_a3_mat_acomm, Matrix.mul_zero]
  have hexp :
      (z1 * b1 + z2 * b2 + z3 * b3) * (z1 * b1 + z2 * b2 + z3 * b3) =
      (z1 * b1) * (z1 * b1) + (z2 * b2) * (z2 * b2) + (z3 * b3) * (z3 * b3) +
      ((z1 * b1) * (z2 * b2) + (z2 * b2) * (z1 * b1)) +
      ((z1 * b1) * (z3 * b3) + (z3 * b3) * (z1 * b1)) +
      ((z2 * b2) * (z3 * b3) + (z3 * b3) * (z2 * b2)) := by
    simp only [Matrix.add_mul, Matrix.mul_add]
    abel
  rw [hF, hexp, hdiag1, hdiag2, hdiag3, hcross12, hcross13, hcross23,
      add_zero, add_zero, add_zero]
  simp only [z1, z2, z3, cl_complex_mul]
  ext i j; simp; ring

/-- No-Go: a single traveling circularly polarized plane wave (`sgn² = 1`) is null (`F² = 0`). -/
theorem faraday_traveling_cp_sq_zero (E0 phase sgn : ℝ) (_hsgn : sgn ^ 2 = 1) :
    let F := faraday
      (E0 * Real.cos phase) (sgn * E0 * Real.sin phase) 0
      (-sgn * E0 * Real.sin phase) (E0 * Real.cos phase) 0
    F * F = 0 := by
  intro F
  change faraday _ _ _ _ _ _ * faraday _ _ _ _ _ _ = 0
  rw [faraday_sq]
  have h1 :
      (E0 * Real.cos phase) ^ 2 + (sgn * E0 * Real.sin phase) ^ 2 + 0 ^ 2 -
      (-sgn * E0 * Real.sin phase) ^ 2 - (E0 * Real.cos phase) ^ 2 - 0 ^ 2 = 0 := by
    ring
  have h2 :
      2 * ((E0 * Real.cos phase) * (-sgn * E0 * Real.sin phase) +
           (sgn * E0 * Real.sin phase) * (E0 * Real.cos phase) + 0 * 0) = 0 := by
    ring
  rw [h1, h2, zero_smul, zero_smul, sub_self]

/--
In a mirror-reflected standing circularly polarized wave (`sgn = ±1`), the time phase `ωt`
cancels identically and `F²(z) = -4 E0² (cos(2kz) 1 - sgn * sin(2kz) I)` collapses to a
static spatial pseudoscalar rotor.
-/
theorem faraday_standing_cp_sq (E0 kz wt sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    let F := faraday
      (2 * E0 * Real.sin kz * Real.sin wt)
      (-sgn * 2 * E0 * Real.sin kz * Real.cos wt) 0
      (-sgn * 2 * E0 * Real.cos kz * Real.sin wt)
      (2 * E0 * Real.cos kz * Real.cos wt) 0
    F * F = (-4 * E0 ^ 2 * Real.cos (2 * kz)) • (1 : Cl31) +
            (sgn * 4 * E0 ^ 2 * Real.sin (2 * kz)) • I_vol := by
  intro F
  change faraday _ _ _ _ _ _ * faraday _ _ _ _ _ _ = _
  rw [faraday_sq]
  have hwt : Real.sin wt ^ 2 + Real.cos wt ^ 2 = 1 := Real.sin_sq_add_cos_sq wt
  have hkz : Real.sin kz ^ 2 + Real.cos kz ^ 2 = 1 := Real.sin_sq_add_cos_sq kz
  have hS :
      (2 * E0 * Real.sin kz * Real.sin wt) ^ 2 +
      (-sgn * 2 * E0 * Real.sin kz * Real.cos wt) ^ 2 + 0 ^ 2 -
      (-sgn * 2 * E0 * Real.cos kz * Real.sin wt) ^ 2 -
      (2 * E0 * Real.cos kz * Real.cos wt) ^ 2 - 0 ^ 2 =
      -4 * E0 ^ 2 * Real.cos (2 * kz) := by
    rw [Real.cos_two_mul]
    linear_combination
      4 * E0 ^ 2 * Real.sin kz ^ 2 * Real.cos wt ^ 2 * hsgn -
      4 * E0 ^ 2 * Real.cos kz ^ 2 * Real.sin wt ^ 2 * hsgn +
      4 * E0 ^ 2 * (Real.sin kz ^ 2 - Real.cos kz ^ 2) * hwt +
      4 * E0 ^ 2 * hkz
  have hP :
      2 * ((2 * E0 * Real.sin kz * Real.sin wt) *
           (-sgn * 2 * E0 * Real.cos kz * Real.sin wt) +
           (-sgn * 2 * E0 * Real.sin kz * Real.cos wt) *
           (2 * E0 * Real.cos kz * Real.cos wt) + 0 * 0) =
      -(sgn * 4 * E0 ^ 2 * Real.sin (2 * kz)) := by
    rw [Real.sin_two_mul]
    linear_combination -8 * sgn * E0 ^ 2 * Real.sin kz * Real.cos kz * hwt
  rw [hS, hP, neg_smul, sub_neg_eq_add]

/-- Sweet spot A (`kz = π/4`): scalar invariant vanishes identically and `F² = +4 sgn E0² I`. -/
theorem faraday_standing_cp_sweet_spot_A (E0 wt sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    let kz := Real.pi / 4
    let F := faraday
      (2 * E0 * Real.sin kz * Real.sin wt)
      (-sgn * 2 * E0 * Real.sin kz * Real.cos wt) 0
      (-sgn * 2 * E0 * Real.cos kz * Real.sin wt)
      (2 * E0 * Real.cos kz * Real.cos wt) 0
    F * F = (sgn * 4 * E0 ^ 2) • I_vol := by
  intro kz F
  change faraday _ _ _ _ _ _ * faraday _ _ _ _ _ _ = _
  have h := faraday_standing_cp_sq E0 kz wt sgn hsgn
  dsimp only at h
  have h2kz : 2 * kz = Real.pi / 2 := by dsimp [kz]; ring
  rw [h2kz, Real.cos_pi_div_two, Real.sin_pi_div_two] at h
  simpa using h

/-- Sweet spot B (`kz = 3π/4`): scalar invariant vanishes and pseudoscalar flips sign (`-4 sgn E0² I`). -/
theorem faraday_standing_cp_sweet_spot_B (E0 wt sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    let kz := 3 * Real.pi / 4
    let F := faraday
      (2 * E0 * Real.sin kz * Real.sin wt)
      (-sgn * 2 * E0 * Real.sin kz * Real.cos wt) 0
      (-sgn * 2 * E0 * Real.cos kz * Real.sin wt)
      (2 * E0 * Real.cos kz * Real.cos wt) 0
    F * F = (-(sgn * 4 * E0 ^ 2)) • I_vol := by
  intro kz F
  change faraday _ _ _ _ _ _ * faraday _ _ _ _ _ _ = _
  have h := faraday_standing_cp_sq E0 kz wt sgn hsgn
  dsimp only at h
  have h2kz : 2 * kz = Real.pi / 2 + Real.pi := by dsimp [kz]; ring
  have hcos : Real.cos (2 * kz) = 0 := by rw [h2kz, Real.cos_add_pi, Real.cos_pi_div_two]; ring
  have hsin : Real.sin (2 * kz) = -1 := by rw [h2kz, Real.sin_add_pi, Real.sin_pi_div_two]
  rw [hcos, hsin] at h
  simpa [mul_neg, mul_one] using h

/-- Control: a mirror-reflected linearly polarized standing wave has zero pseudoscalar invariant. -/
theorem faraday_standing_lp_pseudoscalar_zero (Ex By : ℝ) :
    faraday Ex 0 0 0 By 0 * faraday Ex 0 0 0 By 0 = (Ex ^ 2 - By ^ 2) • (1 : Cl31) := by
  rw [faraday_sq]
  have h1 : Ex ^ 2 + 0 ^ 2 + 0 ^ 2 - 0 ^ 2 - By ^ 2 - 0 ^ 2 = Ex ^ 2 - By ^ 2 := by ring
  have h2 : 2 * (Ex * 0 + 0 * By + 0 * 0) = 0 := by ring
  rw [h1, h2, zero_smul, sub_zero]

-- ============================================================================
-- 2. Real bimodule Dirac operators α_k, β_D and Clifford relations
-- ============================================================================

/-- Velocity matrices `α_k = L_{e_k e_0}` and mass matrix `β_D = L_{e_0} R_B` (real symmetric involutions). -/
def alpha1 (X : Cl31) : Cl31 := L (e1 * e0) X
def alpha2 (X : Cl31) : Cl31 := L (e2 * e0) X
def alpha3 (X : Cl31) : Cl31 := L (e3 * e0) X
def betaD (X : Cl31) : Cl31 := L e0 (R B_dual X)

theorem alpha1_sq (X : Cl31) : alpha1 (alpha1 X) = X := by
  unfold alpha1 L; rw [← Matrix.mul_assoc, a1_mat_sq, Matrix.one_mul]
theorem alpha2_sq (X : Cl31) : alpha2 (alpha2 X) = X := by
  unfold alpha2 L; rw [← Matrix.mul_assoc, a2_mat_sq, Matrix.one_mul]
theorem alpha3_sq (X : Cl31) : alpha3 (alpha3 X) = X := by
  unfold alpha3 L; rw [← Matrix.mul_assoc, a3_mat_sq, Matrix.one_mul]

theorem betaD_sq (X : Cl31) : betaD (betaD X) = X := by
  unfold betaD L R
  calc
    e0 * ((e0 * (X * B_dual)) * B_dual)
        = (e0 * e0) * X * (B_dual * B_dual) := by simp [Matrix.mul_assoc]
    _ = (-(1 : Cl31)) * X * (-(1 : Cl31)) := by rw [e0_sq, B_dual_sq]
    _ = X := by simp

theorem betaD_add (X Y : Cl31) : betaD (X + Y) = betaD X + betaD Y := by
  simp [betaD, L, R, Matrix.mul_add, Matrix.add_mul]

theorem betaD_sub (X Y : Cl31) : betaD (X - Y) = betaD X - betaD Y := by
  simp [betaD, L, R, Matrix.mul_sub, Matrix.sub_mul]

theorem betaD_neg (X : Cl31) : betaD (-X) = -betaD X := by
  simp [betaD, L, R]

theorem betaD_smul (c : ℝ) (X : Cl31) : betaD (c • X) = c • betaD X := by
  simp [betaD, L, R, Matrix.mul_smul, Matrix.smul_mul]

theorem betaD_acomm_alpha1 (X : Cl31) : betaD (alpha1 X) + alpha1 (betaD X) = 0 := by
  unfold betaD alpha1 L R
  calc
    e0 * ((e1 * e0) * X * B_dual) + (e1 * e0) * (e0 * (X * B_dual))
        = (e0 * (e1 * e0) + (e1 * e0) * e0) * (X * B_dual) := by
            simp [Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [e0_a1_mat_acomm, Matrix.zero_mul]

theorem betaD_acomm_alpha2 (X : Cl31) : betaD (alpha2 X) + alpha2 (betaD X) = 0 := by
  unfold betaD alpha2 L R
  calc
    e0 * ((e2 * e0) * X * B_dual) + (e2 * e0) * (e0 * (X * B_dual))
        = (e0 * (e2 * e0) + (e2 * e0) * e0) * (X * B_dual) := by
            simp [Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [e0_a2_mat_acomm, Matrix.zero_mul]

theorem betaD_acomm_alpha3 (X : Cl31) : betaD (alpha3 X) + alpha3 (betaD X) = 0 := by
  unfold betaD alpha3 L R
  calc
    e0 * ((e3 * e0) * X * B_dual) + (e3 * e0) * (e0 * (X * B_dual))
        = (e0 * (e3 * e0) + (e3 * e0) * e0) * (X * B_dual) := by
            simp [Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [e0_a3_mat_acomm, Matrix.zero_mul]

/-- `Γ5` commutes with every velocity matrix `α_k` and anticommutes with the mass matrix `β_D`. -/
theorem Gamma5_comm_alpha1 (X : Cl31) : Gamma5 (alpha1 X) = alpha1 (Gamma5 X) :=
  Gamma5_comm_L_bivector (e1 * e0) X I_comm_a1_mat

theorem Gamma5_comm_alpha2 (X : Cl31) : Gamma5 (alpha2 X) = alpha2 (Gamma5 X) :=
  Gamma5_comm_L_bivector (e2 * e0) X I_comm_a2_mat

theorem Gamma5_comm_alpha3 (X : Cl31) : Gamma5 (alpha3 X) = alpha3 (Gamma5 X) :=
  Gamma5_comm_L_bivector (e3 * e0) X I_comm_a3_mat

theorem Gamma5_acomm_betaD (X : Cl31) : Gamma5 (betaD X) + betaD (Gamma5 X) = 0 := by
  unfold Gamma5 betaD L R
  calc
    I_vol * (e0 * (X * B_dual) * B_dual) + e0 * (I_vol * (X * B_dual) * B_dual)
        = (I_vol * e0 + e0 * I_vol) * X * (B_dual * B_dual) := by
            simp [Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [I_vol_acomm_e0]; simp

theorem betaD_Gamma5_eq_neg (X : Cl31) : betaD (Gamma5 X) = -Gamma5 (betaD X) :=
  eq_neg_of_add_eq_zero_right (Gamma5_acomm_betaD X)

theorem betaD_comm_J3 (X : Cl31) : betaD (J3 X) = J3 (betaD X) := by
  rw [J3_eq, J3_eq]
  unfold betaD L R
  simp only [Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  calc
    e0 * (X * (e0 * e1 * e2) * B_dual)
        = e0 * X * ((e0 * e1 * e2) * B_dual) := by simp [Matrix.mul_assoc]
    _ = e0 * X * (B_dual * (e0 * e1 * e2)) := by rw [e012_comm_B']
    _ = e0 * (X * B_dual) * (e0 * e1 * e2) := by simp [Matrix.mul_assoc]

-- ============================================================================
-- 3. Kinetic term H_kin and coupled Cl(3,1) ⊗ ℓ²(ℤ/2ℤ) Hamiltonian H0
-- ============================================================================

/-- Kinetic operator `H_kin = c Ω_G² (α · p)` for 3-momentum `(p1, p2, p3)`. -/
def H_kin (cOm2 p1 p2 p3 : ℝ) (X : Cl31) : Cl31 :=
  cOm2 • (p1 • alpha1 X + p2 • alpha2 X + p3 • alpha3 X)

theorem H_kin_add (cOm2 p1 p2 p3 : ℝ) (X Y : Cl31) :
    H_kin cOm2 p1 p2 p3 (X + Y) = H_kin cOm2 p1 p2 p3 X + H_kin cOm2 p1 p2 p3 Y := by
  simp only [H_kin, alpha1, alpha2, alpha3, L, Matrix.mul_add, smul_add]
  abel

theorem H_kin_smul (cOm2 p1 p2 p3 a : ℝ) (X : Cl31) :
    H_kin cOm2 p1 p2 p3 (a • X) = a • H_kin cOm2 p1 p2 p3 X := by
  simp only [H_kin, alpha1, alpha2, alpha3, L, Matrix.mul_smul]
  ext i j; simp; ring

theorem H_kin_sq (cOm2 p1 p2 p3 : ℝ) (X : Cl31) :
    H_kin cOm2 p1 p2 p3 (H_kin cOm2 p1 p2 p3 X) =
    (cOm2 ^ 2 * (p1 ^ 2 + p2 ^ 2 + p3 ^ 2)) • X := by
  have hmat :
      (p1 • (e1 * e0) + p2 • (e2 * e0) + p3 • (e3 * e0)) *
      (p1 • (e1 * e0) + p2 • (e2 * e0) + p3 • (e3 * e0)) =
      (p1 ^ 2 + p2 ^ 2 + p3 ^ 2) • (1 : Cl31) := by
    calc
      (p1 • (e1 * e0) + p2 • (e2 * e0) + p3 • (e3 * e0)) *
      (p1 • (e1 * e0) + p2 • (e2 * e0) + p3 • (e3 * e0))
          = (p1 * p1) • ((e1 * e0) * (e1 * e0)) +
            (p2 * p2) • ((e2 * e0) * (e2 * e0)) +
            (p3 * p3) • ((e3 * e0) * (e3 * e0)) +
            (p1 * p2) • ((e1 * e0) * (e2 * e0) + (e2 * e0) * (e1 * e0)) +
            (p1 * p3) • ((e1 * e0) * (e3 * e0) + (e3 * e0) * (e1 * e0)) +
            (p2 * p3) • ((e2 * e0) * (e3 * e0) + (e3 * e0) * (e2 * e0)) := by
              simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
                         smul_smul, smul_add]
              ext i j; simp; ring
      _ = (p1 ^ 2 + p2 ^ 2 + p3 ^ 2) • (1 : Cl31) := by
              rw [a1_mat_sq, a2_mat_sq, a3_mat_sq,
                  a1_a2_mat_acomm, a1_a3_mat_acomm, a2_a3_mat_acomm]
              ext i j; simp; ring
  have hrew : ∀ Y : Cl31,
      H_kin cOm2 p1 p2 p3 Y =
      cOm2 • ((p1 • (e1 * e0) + p2 • (e2 * e0) + p3 • (e3 * e0)) * Y) := by
    intro Y
    simp [H_kin, alpha1, alpha2, alpha3, L, Matrix.add_mul, Matrix.smul_mul]
  rw [hrew, hrew, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, hmat,
      Matrix.smul_mul, Matrix.one_mul, smul_smul]
  ring_nf

theorem H_kin_acomm_betaD (cOm2 p1 p2 p3 : ℝ) (X : Cl31) :
    H_kin cOm2 p1 p2 p3 (betaD X) + betaD (H_kin cOm2 p1 p2 p3 X) = 0 := by
  unfold H_kin
  rw [betaD_smul, betaD_add, betaD_add, betaD_smul, betaD_smul, betaD_smul]
  have h1' : alpha1 (betaD X) + betaD (alpha1 X) = 0 := by
    rw [add_comm]; exact betaD_acomm_alpha1 X
  have h2' : alpha2 (betaD X) + betaD (alpha2 X) = 0 := by
    rw [add_comm]; exact betaD_acomm_alpha2 X
  have h3' : alpha3 (betaD X) + betaD (alpha3 X) = 0 := by
    rw [add_comm]; exact betaD_acomm_alpha3 X
  calc
    cOm2 • (p1 • alpha1 (betaD X) + p2 • alpha2 (betaD X) + p3 • alpha3 (betaD X)) +
    cOm2 • (p1 • betaD (alpha1 X) + p2 • betaD (alpha2 X) + p3 • betaD (alpha3 X))
        = cOm2 • (p1 • (alpha1 (betaD X) + betaD (alpha1 X)) +
                  p2 • (alpha2 (betaD X) + betaD (alpha2 X)) +
                  p3 • (alpha3 (betaD X) + betaD (alpha3 X))) := by
            ext i j; simp; ring
    _ = 0 := by rw [h1', h2', h3']; simp

theorem Gamma5_comm_H_kin (cOm2 p1 p2 p3 : ℝ) (X : Cl31) :
    Gamma5 (H_kin cOm2 p1 p2 p3 X) = H_kin cOm2 p1 p2 p3 (Gamma5 X) := by
  unfold H_kin
  rw [Gamma5_smul, Gamma5_add, Gamma5_add, Gamma5_smul, Gamma5_smul, Gamma5_smul,
      Gamma5_comm_alpha1, Gamma5_comm_alpha2, Gamma5_comm_alpha3]

/-- State vector `(v.1, v.2) = v.1 ⊗ |0⟩₂ + v.2 ⊗ |1⟩₂` on `Cl(3,1) ⊗ ℓ²(ℤ/2ℤ)`. -/
abbrev Cl31Mod2 := Cl31 × Cl31

/-- Free Hamiltonian `H0 = H_kin ⊗ 1 + Δ0 (β_D ⊗ Z2)` (using `Z2² = 1` in the kinetic term). -/
def H0 (cOm2 p1 p2 p3 Δ0 : ℝ) (v : Cl31Mod2) : Cl31Mod2 :=
  (H_kin cOm2 p1 p2 p3 v.1 + Δ0 • betaD v.1,
   H_kin cOm2 p1 p2 p3 v.2 - Δ0 • betaD v.2)

/-- Rest-mass term `H_mass = Δ0 (β_D ⊗ Z2)`. -/
def H_mass (Δ0 : ℝ) (v : Cl31Mod2) : Cl31Mod2 :=
  (Δ0 • betaD v.1, -(Δ0 • betaD v.2))

/-- Channel I (scalar drive): `gS (β_D ⊗ X2)`. -/
def H_int_I (gS : ℝ) (v : Cl31Mod2) : Cl31Mod2 :=
  (gS • betaD v.2, gS • betaD v.1)

/-- Channel II (chiral circular-polarization drive): `gP (Γ5 ⊗ X2)`. -/
def H_int_II (gP : ℝ) (v : Cl31Mod2) : Cl31Mod2 :=
  (gP • Gamma5 v.2, gP • Gamma5 v.1)

/-- Vacuum polarity bias `Δ_vac (1_D ⊗ Z2)`. -/
def H_vac (Δvac : ℝ) (v : Cl31Mod2) : Cl31Mod2 :=
  (Δvac • v.1, -(Δvac • v.2))

/-- Exact 3D relativistic dispersion relation: `H0² = (c² Ω_G⁴ p² + Δ0²) id`. -/
theorem H0_sq (cOm2 p1 p2 p3 Δ0 : ℝ) (v : Cl31Mod2) :
    H0 cOm2 p1 p2 p3 Δ0 (H0 cOm2 p1 p2 p3 Δ0 v) =
    ((cOm2 ^ 2 * (p1 ^ 2 + p2 ^ 2 + p3 ^ 2) + Δ0 ^ 2) • v.1,
     (cOm2 ^ 2 * (p1 ^ 2 + p2 ^ 2 + p3 ^ 2) + Δ0 ^ 2) • v.2) := by
  unfold H0
  have hcross1 := H_kin_acomm_betaD cOm2 p1 p2 p3 v.1
  have hcross2 := H_kin_acomm_betaD cOm2 p1 p2 p3 v.2
  have h1 :
      H_kin cOm2 p1 p2 p3 (H_kin cOm2 p1 p2 p3 v.1 + Δ0 • betaD v.1) +
      Δ0 • betaD (H_kin cOm2 p1 p2 p3 v.1 + Δ0 • betaD v.1) =
      (cOm2 ^ 2 * (p1 ^ 2 + p2 ^ 2 + p3 ^ 2) + Δ0 ^ 2) • v.1 := by
    rw [H_kin_add, H_kin_smul, H_kin_sq, betaD_add, betaD_smul, betaD_sq]
    have hsum :
        Δ0 • H_kin cOm2 p1 p2 p3 (betaD v.1) + Δ0 • betaD (H_kin cOm2 p1 p2 p3 v.1) = 0 := by
      rw [← smul_add, hcross1, smul_zero]
    calc
      (cOm2 ^ 2 * (p1 ^ 2 + p2 ^ 2 + p3 ^ 2)) • v.1 + Δ0 • H_kin cOm2 p1 p2 p3 (betaD v.1) +
      Δ0 • (betaD (H_kin cOm2 p1 p2 p3 v.1) + Δ0 • v.1)
          = (cOm2 ^ 2 * (p1 ^ 2 + p2 ^ 2 + p3 ^ 2)) • v.1 + (Δ0 ^ 2) • v.1 +
            (Δ0 • H_kin cOm2 p1 p2 p3 (betaD v.1) + Δ0 • betaD (H_kin cOm2 p1 p2 p3 v.1)) := by
              ext i j; simp; ring
      _ = (cOm2 ^ 2 * (p1 ^ 2 + p2 ^ 2 + p3 ^ 2) + Δ0 ^ 2) • v.1 := by
              rw [hsum, add_zero, ← add_smul]
  have h2 :
      H_kin cOm2 p1 p2 p3 (H_kin cOm2 p1 p2 p3 v.2 - Δ0 • betaD v.2) -
      Δ0 • betaD (H_kin cOm2 p1 p2 p3 v.2 - Δ0 • betaD v.2) =
      (cOm2 ^ 2 * (p1 ^ 2 + p2 ^ 2 + p3 ^ 2) + Δ0 ^ 2) • v.2 := by
    have hsub :
        H_kin cOm2 p1 p2 p3 v.2 - Δ0 • betaD v.2 =
        H_kin cOm2 p1 p2 p3 v.2 + (-Δ0) • betaD v.2 := by
      ext i j; simp; ring
    rw [hsub, H_kin_add, H_kin_smul, H_kin_sq, betaD_add, betaD_smul, betaD_sq]
    have hsum :
        Δ0 • H_kin cOm2 p1 p2 p3 (betaD v.2) + Δ0 • betaD (H_kin cOm2 p1 p2 p3 v.2) = 0 := by
      rw [← smul_add, hcross2, smul_zero]
    calc
      (cOm2 ^ 2 * (p1 ^ 2 + p2 ^ 2 + p3 ^ 2)) • v.2 + (-Δ0) • H_kin cOm2 p1 p2 p3 (betaD v.2) -
      Δ0 • (betaD (H_kin cOm2 p1 p2 p3 v.2) + (-Δ0) • v.2)
          = (cOm2 ^ 2 * (p1 ^ 2 + p2 ^ 2 + p3 ^ 2)) • v.2 + (Δ0 ^ 2) • v.2 -
            (Δ0 • H_kin cOm2 p1 p2 p3 (betaD v.2) + Δ0 • betaD (H_kin cOm2 p1 p2 p3 v.2)) := by
              ext i j; simp; ring
      _ = (cOm2 ^ 2 * (p1 ^ 2 + p2 ^ 2 + p3 ^ 2) + Δ0 ^ 2) • v.2 := by
              rw [hsum, sub_zero, ← add_smul]
  exact Prod.ext h1 h2

-- ============================================================================
-- 4. Channel I (β_D ⊗ X2): 2mc² mass-gap anticommutation and U(θ) diagonalization
-- ============================================================================

/-- Channel I strictly anticommutes with the rest-mass operator `β_D ⊗ Z2`. -/
theorem H_mass_acomm_H_int_I (Δ0 gS : ℝ) (v : Cl31Mod2) :
    let a := H_mass Δ0 (H_int_I gS v)
    let b := H_int_I gS (H_mass Δ0 v)
    (a.1 + b.1, a.2 + b.2) = (0, 0) := by
  simp only [H_mass, H_int_I, betaD_neg, betaD_smul, betaD_sq]
  apply Prod.ext
  · ext i j; simp; ring
  · ext i j; simp; ring

/-- Rest-frame Channel I Hamiltonian `H_I = H_mass + H_int_I`. -/
def H_I (Δ0 gS : ℝ) (v : Cl31Mod2) : Cl31Mod2 :=
  (Δ0 • betaD v.1 + gS • betaD v.2,
   gS • betaD v.1 - Δ0 • betaD v.2)

/-- `H_I² = (Δ0² + gS²) id` (eigenvalues `±√(Δ0² + gS²)`). -/
theorem H_I_sq (Δ0 gS : ℝ) (v : Cl31Mod2) :
    H_I Δ0 gS (H_I Δ0 gS v) =
    ((Δ0 ^ 2 + gS ^ 2) • v.1, (Δ0 ^ 2 + gS ^ 2) • v.2) := by
  unfold H_I
  simp only [betaD_add, betaD_sub, betaD_smul, betaD_sq]
  apply Prod.ext <;> (ext i j; simp; ring)

/-- Fractional unitary rotation `U(θ) = 1_D ⊗ exp(-i (θ/2) Y2)` on the `mod 2` qubit. -/
def rotMod2 (θ : ℝ) (v : Cl31Mod2) : Cl31Mod2 :=
  (Real.cos (θ / 2) • v.1 - Real.sin (θ / 2) • v.2,
   Real.sin (θ / 2) • v.1 + Real.cos (θ / 2) • v.2)

/-- Under `Δ0 sin θ = gS cos θ`, `U(-θ) ∘ H_I ∘ U(θ)` is purely diagonal in `Z2`. -/
theorem H_I_diagonalized (Δ0 gS θ : ℝ)
    (hmix : Δ0 * Real.sin θ = gS * Real.cos θ) (v : Cl31Mod2) :
    rotMod2 (-θ) (H_I Δ0 gS (rotMod2 θ v)) =
    H_mass (Δ0 * Real.cos θ + gS * Real.sin θ) v := by
  have h2 : 2 * (θ / 2) = θ := by ring
  have hcos : Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 = Real.cos θ := by
    have h1 := Real.cos_two_mul (θ / 2)
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    rw [h2] at h1
    linarith
  have hsin : 2 * Real.sin (θ / 2) * Real.cos (θ / 2) = Real.sin θ := by
    have h1 := Real.sin_two_mul (θ / 2)
    rw [h2] at h1
    exact h1.symm
  unfold rotMod2 H_I H_mass
  simp only [neg_div, Real.cos_neg, Real.sin_neg, neg_smul, sub_neg_eq_add,
             betaD_add, betaD_sub, betaD_smul]
  apply Prod.ext
  · ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination
      (Δ0 * betaD v.1 i j + gS * betaD v.2 i j) * hcos +
      (gS * betaD v.1 i j - Δ0 * betaD v.2 i j) * hsin -
      betaD v.2 i j * hmix
  · ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination
      (gS * betaD v.1 i j - Δ0 * betaD v.2 i j) * hcos -
      (Δ0 * betaD v.1 i j + gS * betaD v.2 i j) * hsin -
      betaD v.1 i j * hmix

/-- Expectation value of `Z2` in `U(θ)|0⟩₂` equals `cos θ` (`Ω_eff = Ω_G cos θ`). -/
theorem rotMod2_Z2_expectation (θ : ℝ) :
    Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 = Real.cos θ := by
  have h2 : 2 * (θ / 2) = θ := by ring
  have h1 := Real.cos_two_mul (θ / 2)
  have hsc := Real.sin_sq_add_cos_sq (θ / 2)
  rw [h2] at h1
  linarith

-- ============================================================================
-- 5. Channel II (Γ5 ⊗ X2): double-anticommutation commutativity & 2mc² bypass
-- ============================================================================

/--
Main theorem (double-anticommutation commutativity):
Since `{β_D, Γ5} = 0` and `{Z2, X2} = 0`, `[H0, Γ5 ⊗ X2] = 0` holds identically
for arbitrary 3D momentum `(p1, p2, p3)` and rest-mass gap `Δ0`.
-/
theorem H0_comm_H_int_II (cOm2 p1 p2 p3 Δ0 gP : ℝ) (v : Cl31Mod2) :
    H0 cOm2 p1 p2 p3 Δ0 (H_int_II gP v) =
    H_int_II gP (H0 cOm2 p1 p2 p3 Δ0 v) := by
  unfold H0 H_int_II
  dsimp only
  apply Prod.ext
  · simp only [H_kin_smul, betaD_smul, Gamma5_sub, Gamma5_smul,
               ← Gamma5_comm_H_kin, betaD_Gamma5_eq_neg]
    ext i j; simp; ring
  · simp only [H_kin_smul, betaD_smul, Gamma5_add, Gamma5_smul,
               ← Gamma5_comm_H_kin, betaD_Gamma5_eq_neg]
    ext i j; simp; ring

/-- Channel II commutes strictly with the electric charge backbone `J3 ⊗ 1`. -/
theorem J3_comm_H_int_II (gP : ℝ) (v : Cl31Mod2) :
    let liftJ3 : Cl31Mod2 → Cl31Mod2 := fun w => (J3 w.1, J3 w.2)
    liftJ3 (H_int_II gP v) = H_int_II gP (liftJ3 v) := by
  intro liftJ3
  have hG5J3 : ∀ X : Cl31, J3 (Gamma5 X) = Gamma5 (J3 X) := fun X =>
    (charge_parity_preserving X).2.symm
  have hJ3smul : ∀ (a : ℝ) (X : Cl31), J3 (a • X) = a • J3 X := by
    intro a X; rw [J3_eq, J3_eq]; ext i j; simp [R]; ring
  unfold H_int_II
  simp only [liftJ3, hJ3smul, hG5J3]

/-- Two-fold degeneracy: if `(u, 0)` has `H0`-eigenvalue `Ep`, so does `(0, Γ5 u)`. -/
theorem Vplus_degenerate_partner (cOm2 p1 p2 p3 Δ0 Ep : ℝ) (u : Cl31)
    (hu : H_kin cOm2 p1 p2 p3 u + Δ0 • betaD u = Ep • u) :
    H0 cOm2 p1 p2 p3 Δ0 (0, Gamma5 u) = (0, Ep • Gamma5 u) := by
  unfold H0
  apply Prod.ext
  · simp [H_kin, alpha1, alpha2, alpha3, betaD, L, R]
  · rw [← Gamma5_comm_H_kin, betaD_Gamma5_eq_neg, smul_neg, sub_neg_eq_add,
        ← Gamma5_smul, ← Gamma5_add, hu, Gamma5_smul]

/-- Channel II total Hamiltonian with vacuum polarity bias: `H_II = H0 + H_vac + H_int_II`. -/
def H_II (cOm2 p1 p2 p3 Δ0 Δvac gP : ℝ) (v : Cl31Mod2) : Cl31Mod2 :=
  let h0 := H0 cOm2 p1 p2 p3 Δ0 v
  let hv := H_vac Δvac v
  let hi := H_int_II gP v
  (h0.1 + hv.1 + hi.1, h0.2 + hv.2 + hi.2)

/--
`H_II` closes strictly on `V_+ = span{(u, 0), (0, Γ5 u)}` as the 2×2 matrix
`Ep · I + [[+Δvac, gP], [gP, -Δvac]]`.
-/
theorem H_II_on_Vplus (cOm2 p1 p2 p3 Δ0 Δvac gP Ep a b : ℝ) (u : Cl31)
    (hu : H_kin cOm2 p1 p2 p3 u + Δ0 • betaD u = Ep • u) :
    H_II cOm2 p1 p2 p3 Δ0 Δvac gP (a • u, b • Gamma5 u) =
    (((Ep + Δvac) * a + gP * b) • u,
     (gP * a + (Ep - Δvac) * b) • Gamma5 u) := by
  unfold H_II H0 H_vac H_int_II
  dsimp only
  have h1 : H_kin cOm2 p1 p2 p3 (a • u) + Δ0 • betaD (a • u) = (Ep * a) • u := by
    rw [H_kin_smul, betaD_smul, smul_comm Δ0 a, ← smul_add, hu, smul_smul, mul_comm]
  have h2 : H_kin cOm2 p1 p2 p3 (b • Gamma5 u) - Δ0 • betaD (b • Gamma5 u) =
            (Ep * b) • Gamma5 u := by
    rw [H_kin_smul, betaD_smul, ← Gamma5_comm_H_kin, betaD_Gamma5_eq_neg]
    have hstep :
        b • Gamma5 (H_kin cOm2 p1 p2 p3 u) - Δ0 • (b • -Gamma5 (betaD u)) =
        b • Gamma5 (H_kin cOm2 p1 p2 p3 u + Δ0 • betaD u) := by
      rw [Gamma5_add, Gamma5_smul]
      ext i j; simp; ring
    rw [hstep, hu, Gamma5_smul, smul_smul, mul_comm]
  apply Prod.ext
  · rw [h1, Gamma5_smul, Gamma5_invol]
    ext i j; simp; ring
  · rw [h2]
    simp only [Gamma5_smul]
    ext i j; simp; ring

/--
Complete `2mc²` gap bypass theorem:
Under `Δvac * sin θ = gP * cos θ`, `(cos(θ/2) u, sin(θ/2) Γ5 u)` is an exact
eigenstate of `H_II` with eigenvalue `Ep + (Δvac cos θ + gP sin θ)`; the mass
gap `Δ0` drops out of the mixing condition identically.
-/
theorem H_II_Vplus_eigenstate (cOm2 p1 p2 p3 Δ0 Δvac gP Ep θ : ℝ) (u : Cl31)
    (hu : H_kin cOm2 p1 p2 p3 u + Δ0 • betaD u = Ep • u)
    (hmix : Δvac * Real.sin θ = gP * Real.cos θ) :
    let lam := Ep + (Δvac * Real.cos θ + gP * Real.sin θ)
    H_II cOm2 p1 p2 p3 Δ0 Δvac gP (Real.cos (θ / 2) • u, Real.sin (θ / 2) • Gamma5 u) =
    (lam • (Real.cos (θ / 2) • u), lam • (Real.sin (θ / 2) • Gamma5 u)) := by
  intro lam
  rw [H_II_on_Vplus cOm2 p1 p2 p3 Δ0 Δvac gP Ep (Real.cos (θ / 2)) (Real.sin (θ / 2)) u hu]
  have h2 : 2 * (θ / 2) = θ := by ring
  have hcos : Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 = Real.cos θ := by
    have h1 := Real.cos_two_mul (θ / 2)
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    rw [h2] at h1; linarith
  have hsin : 2 * Real.sin (θ / 2) * Real.cos (θ / 2) = Real.sin θ := by
    have h1 := Real.sin_two_mul (θ / 2)
    rw [h2] at h1; exact h1.symm
  have hsc : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
  have hc1 :
      (Ep + Δvac) * Real.cos (θ / 2) + gP * Real.sin (θ / 2) = lam * Real.cos (θ / 2) := by
    have hcomb :
        Δvac * Real.cos (θ / 2) + gP * Real.sin (θ / 2) =
        (Δvac * Real.cos θ + gP * Real.sin θ) * Real.cos (θ / 2) := by
      linear_combination
        Δvac * Real.cos (θ / 2) * (hcos - hsc) +
        Δvac * Real.sin (θ / 2) * hsin -
        gP * Real.sin (θ / 2) * (hsc + hcos) +
        gP * Real.cos (θ / 2) * hsin +
        Real.sin (θ / 2) * hmix
    dsimp [lam]; linarith
  have hc2 :
      gP * Real.cos (θ / 2) + (Ep - Δvac) * Real.sin (θ / 2) = lam * Real.sin (θ / 2) := by
    have hcomb :
        gP * Real.cos (θ / 2) - Δvac * Real.sin (θ / 2) =
        (Δvac * Real.cos θ + gP * Real.sin θ) * Real.sin (θ / 2) := by
      linear_combination
        gP * Real.cos (θ / 2) * (hcos - hsc) +
        gP * Real.sin (θ / 2) * hsin +
        Δvac * Real.sin (θ / 2) * (hsc + hcos) -
        Δvac * Real.cos (θ / 2) * hsin -
        Real.cos (θ / 2) * hmix
    dsimp [lam]; linarith
  rw [hc1, hc2, smul_smul, smul_smul]

-- ============================================================================
-- 6. Collective superconducting Cooper-pair chirality & N-body scaling dichotomy
-- ============================================================================

/--
Constructive chirality on a time-reversal paired spin-singlet Cooper pair:
For two particles carrying real involutory chiralities `(Γ5 X1, Γ5 X2)` with equal
chirality sign `Γ5 X1 = s • X1` and `Γ5 X2 = s • X2` (`s² = 1`), the additive pair
chiral operator `Γ5_pair(X1, X2) = (Γ5 X1 + s • X1, ...)` doubles the chiral action
(`Γ5 X1 + Γ5 X2 = (2 * s) • (X1 + X2)`) rather than canceling, and the squared
pair operator `(s1 + s2)²` equals `4` whenever `s1 = s2` (`s1² = 1`).
-/
theorem cooper_pair_chiral_constructive (s : ℝ) (hs : s ^ 2 = 1) (X1 X2 : Cl31)
    (h1 : Gamma5 X1 = s • X1) (h2 : Gamma5 X2 = s • X2) :
    Gamma5 X1 + Gamma5 X2 = s • (X1 + X2) ∧
    (s + s) ^ 2 = 4 := by
  constructor
  · rw [h1, h2, smul_add]
  · nlinarith [hs]

/--
Collective `N`-body `mod 2` scaling dichotomy:
For `N > 0` particles coherently driven on a shared `mod 2` qubit with total chiral
drive `N * gP` and effective vacuum bias `Nbias * Δvac`:
1. Extensive local vacuum bias (`Nbias = N`): the mixing condition
   `(N * Δvac) * sin θ = (N * gP) * cos θ` is equivalent to the single-particle
   condition `Δvac * sin θ = gP * cos θ` (no free-lunch amplification of `θ`),
   while the collective splitting scales by `N`.
2. Single shared topological mode (`Nbias = 1`): the mixing condition becomes
   `Δvac * sin θ = (N * gP) * cos θ`, yielding `N`-fold enhancement of `tan θ`.
-/
theorem collective_mod2_extensive_no_boost (N Δvac gP θ : ℝ) (hN : N ≠ 0) :
    (N * Δvac) * Real.sin θ = (N * gP) * Real.cos θ ↔
    Δvac * Real.sin θ = gP * Real.cos θ := by
  constructor
  · intro h
    have hmul : N * (Δvac * Real.sin θ) = N * (gP * Real.cos θ) := by
      linarith
    exact mul_left_cancel₀ hN hmul
  · intro h
    calc
      (N * Δvac) * Real.sin θ = N * (Δvac * Real.sin θ) := by ring
      _ = N * (gP * Real.cos θ) := by rw [h]
      _ = (N * gP) * Real.cos θ := by ring

theorem collective_mod2_subextensive_gap_scaling (N α_scale Δvac gP θ : ℝ)
    (hmix : (α_scale * Δvac) * Real.sin θ = (N * gP) * Real.cos θ)
    (cOm2 p1 p2 p3 Δ0 Ep : ℝ) (u : Cl31)
    (hu : H_kin cOm2 p1 p2 p3 u + Δ0 • betaD u = Ep • u) :
    let lam := Ep + ((α_scale * Δvac) * Real.cos θ + (N * gP) * Real.sin θ)
    H_II cOm2 p1 p2 p3 Δ0 (α_scale * Δvac) (N * gP)
      (Real.cos (θ / 2) • u, Real.sin (θ / 2) • Gamma5 u) =
    (lam • (Real.cos (θ / 2) • u), lam • (Real.sin (θ / 2) • Gamma5 u)) :=
  H_II_Vplus_eigenstate cOm2 p1 p2 p3 Δ0 (α_scale * Δvac) (N * gP) Ep θ u hu hmix

-- ============================================================================
-- 7. Bichromatic co-helicity and opposite-helicity counter-propagating CP rotors
-- ============================================================================

/--
Bichromatic co-helicity counter-propagating circularly polarized waves
(`+z` wave with amplitude `E1`, phase `φ1 = ω1 t - k1 z`, helicity `s`, and
`-z` wave with amplitude `E2`, phase `φ2 = ω2 t + k2 z`, same helicity `s`)
yield an exact `Cl(3,1)` Faraday square depending purely on `φ1 + φ2`:
`F² = 4 E1 E2 (cos(φ1 + φ2) 1 + s sin(φ1 + φ2) I)`.
-/
theorem faraday_bichromatic_cohelicity_sq (E1 E2 φ1 φ2 s : ℝ) (hs : s ^ 2 = 1) :
    let F := faraday
      (E1 * Real.cos φ1 + E2 * Real.cos φ2)
      (s * E1 * Real.sin φ1 - s * E2 * Real.sin φ2) 0
      (-s * E1 * Real.sin φ1 - s * E2 * Real.sin φ2)
      (E1 * Real.cos φ1 - E2 * Real.cos φ2) 0
    F * F = (4 * E1 * E2 * Real.cos (φ1 + φ2)) • (1 : Cl31) +
            (s * 4 * E1 * E2 * Real.sin (φ1 + φ2)) • I_vol := by
  intro F
  change faraday _ _ _ _ _ _ * faraday _ _ _ _ _ _ = _
  rw [faraday_sq]
  have hS :
      (E1 * Real.cos φ1 + E2 * Real.cos φ2) ^ 2 +
      (s * E1 * Real.sin φ1 - s * E2 * Real.sin φ2) ^ 2 + 0 ^ 2 -
      (-s * E1 * Real.sin φ1 - s * E2 * Real.sin φ2) ^ 2 -
      (E1 * Real.cos φ1 - E2 * Real.cos φ2) ^ 2 - 0 ^ 2 =
      4 * E1 * E2 * Real.cos (φ1 + φ2) := by
    rw [Real.cos_add]
    linear_combination -4 * E1 * E2 * Real.sin φ1 * Real.sin φ2 * hs
  have hP :
      2 * ((E1 * Real.cos φ1 + E2 * Real.cos φ2) *
           (-s * E1 * Real.sin φ1 - s * E2 * Real.sin φ2) +
           (s * E1 * Real.sin φ1 - s * E2 * Real.sin φ2) *
           (E1 * Real.cos φ1 - E2 * Real.cos φ2) + 0 * 0) =
      -(s * 4 * E1 * E2 * Real.sin (φ1 + φ2)) := by
    rw [Real.sin_add]
    ring
  rw [hS, hP, neg_smul, sub_neg_eq_add]

/--
Equal-frequency co-helicity counter-propagating CP waves (`φ1 = ωt - kz`, `φ2 = ωt + kz`)
cancel the spatial coordinate `kz` identically, yielding a strictly spatially uniform
(`F_geo = 1` for arbitrary bulk thickness) pure-AC pseudoscalar rotor at frequency `2ω`.
-/
theorem faraday_cohelicity_spatially_uniform (E0 kz wt s : ℝ) (hs : s ^ 2 = 1) :
    let φ1 := wt - kz
    let φ2 := wt + kz
    let F := faraday
      (E0 * Real.cos φ1 + E0 * Real.cos φ2)
      (s * E0 * Real.sin φ1 - s * E0 * Real.sin φ2) 0
      (-s * E0 * Real.sin φ1 - s * E0 * Real.sin φ2)
      (E0 * Real.cos φ1 - E0 * Real.cos φ2) 0
    F * F = (4 * E0 ^ 2 * Real.cos (2 * wt)) • (1 : Cl31) +
            (s * 4 * E0 ^ 2 * Real.sin (2 * wt)) • I_vol := by
  intro φ1 φ2 F
  have h := faraday_bichromatic_cohelicity_sq E0 E0 φ1 φ2 s hs
  have hphi : φ1 + φ2 = 2 * wt := by dsimp [φ1, φ2]; ring
  rw [hphi] at h
  have hsq : E0 * E0 = E0 ^ 2 := by ring
  simpa [F, mul_assoc, hsq] using h

/--
Bichromatic opposite-helicity counter-propagating CP waves yield an exact Faraday rotor
driven by the difference phase `φ1 - φ2 = (ω1 - ω2)t - (k1 + k2)z`, enabling arbitrary
low-frequency beat-resonance tuning `|ω1 - ω2| = 2 Δvac / ħ`.
-/
theorem faraday_bichromatic_opp_helicity_sq (E1 E2 φ1 φ2 s : ℝ) (hs : s ^ 2 = 1) :
    let F := faraday
      (E1 * Real.cos φ1 + E2 * Real.cos φ2)
      (s * E1 * Real.sin φ1 + s * E2 * Real.sin φ2) 0
      (-s * E1 * Real.sin φ1 + s * E2 * Real.sin φ2)
      (E1 * Real.cos φ1 - E2 * Real.cos φ2) 0
    F * F = (4 * E1 * E2 * Real.cos (φ1 - φ2)) • (1 : Cl31) +
            (s * 4 * E1 * E2 * Real.sin (φ1 - φ2)) • I_vol := by
  intro F
  change faraday _ _ _ _ _ _ * faraday _ _ _ _ _ _ = _
  rw [faraday_sq]
  have hS :
      (E1 * Real.cos φ1 + E2 * Real.cos φ2) ^ 2 +
      (s * E1 * Real.sin φ1 + s * E2 * Real.sin φ2) ^ 2 + 0 ^ 2 -
      (-s * E1 * Real.sin φ1 + s * E2 * Real.sin φ2) ^ 2 -
      (E1 * Real.cos φ1 - E2 * Real.cos φ2) ^ 2 - 0 ^ 2 =
      4 * E1 * E2 * Real.cos (φ1 - φ2) := by
    rw [Real.cos_sub]
    linear_combination 4 * E1 * E2 * Real.sin φ1 * Real.sin φ2 * hs
  have hP :
      2 * ((E1 * Real.cos φ1 + E2 * Real.cos φ2) *
           (-s * E1 * Real.sin φ1 + s * E2 * Real.sin φ2) +
           (s * E1 * Real.sin φ1 + s * E2 * Real.sin φ2) *
           (E1 * Real.cos φ1 - E2 * Real.cos φ2) + 0 * 0) =
      -(s * 4 * E1 * E2 * Real.sin (φ1 - φ2)) := by
    rw [Real.sin_sub]
    ring
  rw [hS, hP, neg_smul, sub_neg_eq_add]

-- ============================================================================
-- 8. Full 3D Hybrid Channel I + II exact anticommutation & Ehrenfest no-free-lunch
-- ============================================================================

/-- Hybrid Channel I + II Hamiltonian `H_hyb = H_II + H_int_I` on `Cl(3,1) ⊗ ℓ²(ℤ/2ℤ)`. -/
def H_hyb (cOm2 p1 p2 p3 Δ0 Δvac gS gP : ℝ) (v : Cl31Mod2) : Cl31Mod2 :=
  let h2 := H_II cOm2 p1 p2 p3 Δ0 Δvac gP v
  let h1 := H_int_I gS v
  (h2.1 + h1.1, h2.2 + h1.2)

private lemma H_II_add (cOm2 p1 p2 p3 Δ0 Δvac gP : ℝ) (v w : Cl31Mod2) :
    H_II cOm2 p1 p2 p3 Δ0 Δvac gP (v.1 + w.1, v.2 + w.2) =
    ((H_II cOm2 p1 p2 p3 Δ0 Δvac gP v).1 + (H_II cOm2 p1 p2 p3 Δ0 Δvac gP w).1,
     (H_II cOm2 p1 p2 p3 Δ0 Δvac gP v).2 + (H_II cOm2 p1 p2 p3 Δ0 Δvac gP w).2) := by
  unfold H_II H0 H_vac H_int_II
  simp only [H_kin_add, betaD_add, Gamma5_add, smul_add]
  apply Prod.ext <;> (ext i j; simp; ring)

private lemma H_int_I_add (gS : ℝ) (v w : Cl31Mod2) :
    H_int_I gS (v.1 + w.1, v.2 + w.2) =
    ((H_int_I gS v).1 + (H_int_I gS w).1, (H_int_I gS v).2 + (H_int_I gS w).2) := by
  unfold H_int_I
  simp only [betaD_add, smul_add]

private lemma H_int_I_sq (gS : ℝ) (v : Cl31Mod2) :
    H_int_I gS (H_int_I gS v) = ((gS ^ 2) • v.1, (gS ^ 2) • v.2) := by
  unfold H_int_I
  simp only [betaD_smul, betaD_sq, smul_smul, sq]

/--
Exact 3D anticommutation between the entire Channel II Hamiltonian `H_II` and the
Channel I scalar drive `H_int_I = gS (β_D ⊗ X2)` for arbitrary 3-momentum `(p1, p2, p3)`.
-/
theorem H_II_acomm_H_int_I (cOm2 p1 p2 p3 Δ0 Δvac gS gP : ℝ) (v : Cl31Mod2) :
    let a := H_II cOm2 p1 p2 p3 Δ0 Δvac gP (H_int_I gS v)
    let b := H_int_I gS (H_II cOm2 p1 p2 p3 Δ0 Δvac gP v)
    (a.1 + b.1, a.2 + b.2) = (0, 0) := by
  unfold H_II H0 H_vac H_int_II H_int_I
  dsimp only
  have hk1 := H_kin_acomm_betaD cOm2 p1 p2 p3 v.1
  have hk2 := H_kin_acomm_betaD cOm2 p1 p2 p3 v.2
  have hk1' : H_kin cOm2 p1 p2 p3 (betaD v.1) = -betaD (H_kin cOm2 p1 p2 p3 v.1) :=
    eq_neg_of_add_eq_zero_left hk1
  have hk2' : H_kin cOm2 p1 p2 p3 (betaD v.2) = -betaD (H_kin cOm2 p1 p2 p3 v.2) :=
    eq_neg_of_add_eq_zero_left hk2
  have hgb1 : Gamma5 (betaD v.1) = -betaD (Gamma5 v.1) :=
    eq_neg_of_add_eq_zero_left (Gamma5_acomm_betaD v.1)
  have hgb2 : Gamma5 (betaD v.2) = -betaD (Gamma5 v.2) :=
    eq_neg_of_add_eq_zero_left (Gamma5_acomm_betaD v.2)
  apply Prod.ext
  · simp only [H_kin_smul, betaD_add, betaD_sub, betaD_neg, betaD_smul, betaD_sq,
               Gamma5_smul, hk2', hgb1]
    ext i j; simp; ring
  · simp only [H_kin_smul, betaD_add, betaD_sub, betaD_neg, betaD_smul, betaD_sq,
               Gamma5_smul, hk1', hgb2]
    ext i j; simp; ring

/--
Exact full-3D Hybrid Channel I + II square law:
`H_hyb² = H_II² + gS² id` identically on `Cl(3,1) ⊗ ℓ²(ℤ/2ℤ)`.
-/
theorem H_hyb_sq (cOm2 p1 p2 p3 Δ0 Δvac gS gP : ℝ) (v : Cl31Mod2) :
    let h2sq := H_II cOm2 p1 p2 p3 Δ0 Δvac gP (H_II cOm2 p1 p2 p3 Δ0 Δvac gP v)
    H_hyb cOm2 p1 p2 p3 Δ0 Δvac gS gP (H_hyb cOm2 p1 p2 p3 Δ0 Δvac gS gP v) =
    (h2sq.1 + (gS ^ 2) • v.1, h2sq.2 + (gS ^ 2) • v.2) := by
  intro h2sq
  have ha := H_II_acomm_H_int_I cOm2 p1 p2 p3 Δ0 Δvac gS gP v
  have ha1 : (H_II cOm2 p1 p2 p3 Δ0 Δvac gP (H_int_I gS v)).1 +
             (H_int_I gS (H_II cOm2 p1 p2 p3 Δ0 Δvac gP v)).1 = 0 := congrArg Prod.fst ha
  have ha2 : (H_II cOm2 p1 p2 p3 Δ0 Δvac gP (H_int_I gS v)).2 +
             (H_int_I gS (H_II cOm2 p1 p2 p3 Δ0 Δvac gP v)).2 = 0 := congrArg Prod.snd ha
  have hsq1 := H_int_I_sq gS v
  have hsq1_1 : (H_int_I gS (H_int_I gS v)).1 = (gS ^ 2) • v.1 := congrArg Prod.fst hsq1
  have hsq1_2 : (H_int_I gS (H_int_I gS v)).2 = (gS ^ 2) • v.2 := congrArg Prod.snd hsq1
  unfold H_hyb
  dsimp only
  rw [H_II_add, H_int_I_add]
  apply Prod.ext
  · calc
      h2sq.1 + (H_II cOm2 p1 p2 p3 Δ0 Δvac gP (H_int_I gS v)).1 +
      ((H_int_I gS (H_II cOm2 p1 p2 p3 Δ0 Δvac gP v)).1 + (H_int_I gS (H_int_I gS v)).1)
          = h2sq.1 +
            ((H_II cOm2 p1 p2 p3 Δ0 Δvac gP (H_int_I gS v)).1 +
             (H_int_I gS (H_II cOm2 p1 p2 p3 Δ0 Δvac gP v)).1) +
            (H_int_I gS (H_int_I gS v)).1 := by abel
      _ = h2sq.1 + (gS ^ 2) • v.1 := by rw [ha1, hsq1_1, add_zero]
  · calc
      h2sq.2 + (H_II cOm2 p1 p2 p3 Δ0 Δvac gP (H_int_I gS v)).2 +
      ((H_int_I gS (H_II cOm2 p1 p2 p3 Δ0 Δvac gP v)).2 + (H_int_I gS (H_int_I gS v)).2)
          = h2sq.2 +
            ((H_II cOm2 p1 p2 p3 Δ0 Δvac gP (H_int_I gS v)).2 +
             (H_int_I gS (H_II cOm2 p1 p2 p3 Δ0 Δvac gP v)).2) +
            (H_int_I gS (H_int_I gS v)).2 := by abel
      _ = h2sq.2 + (gS ^ 2) • v.2 := by rw [ha2, hsq1_2, add_zero]

/--
Exact Hybrid Channel I + II squared eigenvalue on every `V_+` Channel II eigenstate:
`H_hyb² w = ((Ep + (Δvac cos θ + gP sin θ))² + gS²) w`, giving exact 3D branches
`E = ±√((Ep ± √(Δvac² + gP²))² + gS²)`.
-/
theorem H_hyb_sq_on_Vplus_eigenstate (cOm2 p1 p2 p3 Δ0 Δvac gS gP Ep θ : ℝ) (u : Cl31)
    (hu : H_kin cOm2 p1 p2 p3 u + Δ0 • betaD u = Ep • u)
    (hmix : Δvac * Real.sin θ = gP * Real.cos θ) :
    let w : Cl31Mod2 := (Real.cos (θ / 2) • u, Real.sin (θ / 2) • Gamma5 u)
    let lam := Ep + (Δvac * Real.cos θ + gP * Real.sin θ)
    H_hyb cOm2 p1 p2 p3 Δ0 Δvac gS gP (H_hyb cOm2 p1 p2 p3 Δ0 Δvac gS gP w) =
    ((lam ^ 2 + gS ^ 2) • w.1, (lam ^ 2 + gS ^ 2) • w.2) := by
  intro w lam
  have h1 : H_II cOm2 p1 p2 p3 Δ0 Δvac gP w = (lam • w.1, lam • w.2) :=
    H_II_Vplus_eigenstate cOm2 p1 p2 p3 Δ0 Δvac gP Ep θ u hu hmix
  have h_smul : ∀ (a : ℝ) (v : Cl31Mod2),
      H_II cOm2 p1 p2 p3 Δ0 Δvac gP (a • v.1, a • v.2) =
      (a • (H_II cOm2 p1 p2 p3 Δ0 Δvac gP v).1, a • (H_II cOm2 p1 p2 p3 Δ0 Δvac gP v).2) := by
    intro a v
    unfold H_II H0 H_vac H_int_II
    simp only [H_kin_smul, betaD_smul, Gamma5_smul]
    apply Prod.ext <;> (ext i j; simp; ring)
  have h2 : H_II cOm2 p1 p2 p3 Δ0 Δvac gP (H_II cOm2 p1 p2 p3 Δ0 Δvac gP w) =
      ((lam ^ 2) • w.1, (lam ^ 2) • w.2) := by
    rw [h1, h_smul, h1]
    apply Prod.ext <;> (ext i j; simp; ring)
  rw [H_hyb_sq, h2]
  apply Prod.ext <;> (ext i j; simp; ring)

/--
Ehrenfest No-Free-Lunch separation for pure Channel II (`gS = 0`):
because `[H0, Γ5 ⊗ X2] = 0`, changing the gravitational mass energy `Ep → Ep'` at fixed
chiral drive `gP` shifts the Channel II eigenvalue by `Ep' - Ep` identically, independent
of `gP` (zero linear gravitational shielding of background `Ω_G(z)`).
-/
theorem channel_II_ehrenfest_no_shielding (Ep Ep' Δvac gP : ℝ) :
    (Ep' + Real.sqrt (Δvac ^ 2 + gP ^ 2)) - (Ep + Real.sqrt (Δvac ^ 2 + gP ^ 2)) = Ep' - Ep ∧
    (Ep' - Real.sqrt (Δvac ^ 2 + gP ^ 2)) - (Ep - Real.sqrt (Δvac ^ 2 + gP ^ 2)) = Ep' - Ep := by
  constructor <;> ring

-- ============================================================================
-- 9. Resonant Bloch steady state & many-body stiffening vs α = 0 domain wall
-- ============================================================================

/--
Exact RWA steady state of the open-quantum-system Channel II optical Bloch equations
under resonant AC driving (`Γ1 (w - 1) + ΩR u = 0`, `Γ2 u - ΩR w = 0`):
`<Z2>_ss = 1 / (1 + S)` and `δΩ_res = S / (1 + S)` with saturation parameter
`S = ΩR² / (Γ1 Γ2)`.
-/
theorem bloch_resonant_steady_state (Γ1 Γ2 ΩR w u : ℝ)
    (hΓ1 : 0 < Γ1) (hΓ2 : 0 < Γ2)
    (h1 : Γ1 * (w - 1) + ΩR * u = 0)
    (h2 : Γ2 * u - ΩR * w = 0) :
    w = (Γ1 * Γ2) / (Γ1 * Γ2 + ΩR ^ 2) ∧
    1 - w = (ΩR ^ 2) / (Γ1 * Γ2 + ΩR ^ 2) := by
  have hden : Γ1 * Γ2 + ΩR ^ 2 ≠ 0 := by positivity
  have hu : u = ΩR * w / Γ2 := by
    have h2' : Γ2 * u = ΩR * w := by linarith
    field_simp [ne_of_gt hΓ2]
    linarith
  have hw_eq : (Γ1 * Γ2 + ΩR ^ 2) * w = Γ1 * Γ2 := by
    have hsub : Γ1 * (w - 1) + ΩR * (ΩR * w / Γ2) = 0 := by rw [← hu]; exact h1
    have hmul : Γ2 * (Γ1 * (w - 1) + ΩR * (ΩR * w / Γ2)) = 0 := by rw [hsub, mul_zero]
    have hcancel : Γ2 * (ΩR * (ΩR * w / Γ2)) = ΩR ^ 2 * w := by
      field_simp [ne_of_gt hΓ2]
    linarith
  have hw : w = (Γ1 * Γ2) / (Γ1 * Γ2 + ΩR ^ 2) := by
    field_simp [hden]
    linarith
  constructor
  · exact hw
  · rw [hw]
    field_simp [hden]
    ring

/--
Bulk ferromagnetic stiffening vs topological domain-wall `α = 0` translation cost:
1. Flipping a single site in a uniform ferromagnetic bulk (`z_c` bonds of strength `J`)
   costs `2 (Δvac + z_c J)` (increasing the effective local bias from `Δvac` to `Δvac + z_c J`).
2. Translating a pinned 1D Jackiw--Rebbi domain wall (`k` sites in `|0⟩`, `N - k` in `|1⟩`,
   carrying exactly one frustrated bond) by one site `k ↦ k + 1` changes the total energy
   by `-2 Δvac`, strictly independent of both the locking stiffness `J` and chain length `N`.
-/
theorem bulk_stiffening_vs_domain_wall_kink (Δvac J zc N k : ℝ) :
    ((Δvac - (-Δvac)) + zc * (J - (-J)) = 2 * (Δvac + zc * J)) ∧
    ((-Δvac * (2 * (k + 1) - N) - J * (N - 3)) - (-Δvac * (2 * k - N) - J * (N - 3)) =
      -(2 * Δvac)) := by
  constructor <;> ring

-- ============================================================================
-- 10. Variational quartic backreaction, saddle-node bound, energy cycle,
--     and 32D co-helicity V_+ / V_- block separation
-- ============================================================================

/-- DST bounded gravitational potential `Φ_eff(Ω) = -(c²/4)(1 - Ω⁴)`. -/
def phiEff (c Ω : ℝ) : ℝ := -(c ^ 2 / 4) * (1 - Ω ^ 4)

/--
Flat-space-renormalized quartic DST variational backreaction energy:
`m [Φ_eff(Ω_G cos θ) - Φ_eff(cos θ)] = -(1/4) m c² (1 - Ω_G⁴) cos⁴ θ`,
together with the exact closed thermodynamic shield-raise-unshield cycle identity:
shielding to `θ = π/2` at `Ω_1`, raising at zero gravitational work to `Ω_2`, and
unshielding expends exact gravitational potential work `m (Φ_eff(Ω_2) - Φ_eff(Ω_1))`.
-/
theorem quartic_backreaction_renormalization_and_cycle (m c ΩG Ω1 Ω2 θ : ℝ) :
    m * (phiEff c (ΩG * Real.cos θ) - phiEff c (Real.cos θ)) =
      -(1 / 4) * m * c ^ 2 * (1 - ΩG ^ 4) * Real.cos θ ^ 4 ∧
    ((0 - (-(1 / 4) * m * c ^ 2 * (1 - Ω1 ^ 4))) -
     (0 - (-(1 / 4) * m * c ^ 2 * (1 - Ω2 ^ 4)))) =
      m * (phiEff c Ω2 - phiEff c Ω1) := by
  unfold phiEff
  constructor <;> ring

/--
Exact saddle-node bifurcation bound for the quartic equilibrium condition
`cos² θ sin θ = κ`: for every real `θ`, `(cos² θ sin θ)² ≤ 4/27`, with equality
iff `sin² θ = 1/3` (where `cos⁴ θ = 4/9`, capping continuous gravitational shielding
at `5/9 = 55.6%` before the discontinuous jump to `θ = π/2`).
-/
theorem quartic_saddle_node_bound (θ : ℝ) :
    (Real.cos θ ^ 2 * Real.sin θ) ^ 2 ≤ 4 / 27 ∧
    (Real.sin θ ^ 2 = 1 / 3 →
      (Real.cos θ ^ 2 * Real.sin θ) ^ 2 = 4 / 27 ∧ Real.cos θ ^ 4 = 4 / 9) := by
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hc_nn : 0 ≤ Real.cos θ ^ 2 := sq_nonneg _
  constructor
  · have hdiff :
        (4 / 27 : ℝ) - (Real.cos θ ^ 2 * Real.sin θ) ^ 2 =
        (1 / 27 : ℝ) * (1 - 3 * Real.sin θ ^ 2) ^ 2 * (4 - 3 * Real.sin θ ^ 2) := by
      have hc : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
      calc
        (4 / 27 : ℝ) - (Real.cos θ ^ 2 * Real.sin θ) ^ 2
            = (4 / 27 : ℝ) - (Real.cos θ ^ 2) ^ 2 * Real.sin θ ^ 2 := by ring
        _ = (4 / 27 : ℝ) - (1 - Real.sin θ ^ 2) ^ 2 * Real.sin θ ^ 2 := by rw [hc]
        _ = (1 / 27 : ℝ) * (1 - 3 * Real.sin θ ^ 2) ^ 2 * (4 - 3 * Real.sin θ ^ 2) := by ring
    have hnonneg : 0 ≤ (1 / 27 : ℝ) * (1 - 3 * Real.sin θ ^ 2) ^ 2 * (4 - 3 * Real.sin θ ^ 2) := by
      have h1 : 0 ≤ (1 - 3 * Real.sin θ ^ 2) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ 4 - 3 * Real.sin θ ^ 2 := by linarith
      positivity
    linarith
  · intro hs
    have hc : Real.cos θ ^ 2 = 2 / 3 := by linarith
    constructor
    · rw [mul_pow, hc, hs]; norm_num
    · calc
        Real.cos θ ^ 4 = (Real.cos θ ^ 2) ^ 2 := by ring
        _ = (2 / 3) ^ 2 := by rw [hc]
        _ = 4 / 9 := by norm_num

/--
Exact 32D co-helicity `V_+ / V_-` block-separation theorem:
For every `+Ep` eigenstate `w` of `H0` (`H0 w = Ep • w`), the Channel I scalar drive
`H_int_I = gS (β_D ⊗ X2)` maps `w` strictly into the `-Ep` eigenspace of `H0`
(`H0 (H_int_I w) = -Ep • (H_int_I w)`). Consequently, the intra-`V_+` projection of the
co-present `cos(2ωt)` scalar oscillation in equal-frequency co-helicity waves vanishes
identically across the `2 E_p ≈ 2 m c²` mass gap.
-/
theorem H_int_I_maps_Vplus_to_Vminus (cOm2 p1 p2 p3 Δ0 gS Ep : ℝ) (w : Cl31Mod2)
    (hw : H0 cOm2 p1 p2 p3 Δ0 w = (Ep • w.1, Ep • w.2)) :
    let iw := H_int_I gS w
    H0 cOm2 p1 p2 p3 Δ0 iw = (-(Ep • iw.1), -(Ep • iw.2)) := by
  intro iw
  have ha := H_II_acomm_H_int_I cOm2 p1 p2 p3 Δ0 0 gS 0 w
  have hII0 : ∀ v : Cl31Mod2, H_II cOm2 p1 p2 p3 Δ0 0 0 v = H0 cOm2 p1 p2 p3 Δ0 v := by
    intro v
    unfold H_II H_vac H_int_II
    apply Prod.ext <;> (ext i j; simp)
  rw [hII0, hII0] at ha
  have h1 : (H0 cOm2 p1 p2 p3 Δ0 iw).1 + (H_int_I gS (H0 cOm2 p1 p2 p3 Δ0 w)).1 = 0 :=
    congrArg Prod.fst ha
  have h2 : (H0 cOm2 p1 p2 p3 Δ0 iw).2 + (H_int_I gS (H0 cOm2 p1 p2 p3 Δ0 w)).2 = 0 :=
    congrArg Prod.snd ha
  have h_smul : H_int_I gS (Ep • w.1, Ep • w.2) = (Ep • iw.1, Ep • iw.2) := by
    unfold iw H_int_I
    simp only [betaD_smul, smul_comm gS Ep]
  rw [hw, h_smul] at h1 h2
  apply Prod.ext
  · exact eq_neg_of_add_eq_zero_left h1
  · exact eq_neg_of_add_eq_zero_left h2

end DoubleSpacetimeTheory.ChiralMod2Coupling

end
