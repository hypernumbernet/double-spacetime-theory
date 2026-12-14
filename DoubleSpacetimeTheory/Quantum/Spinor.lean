import DoubleSpacetimeTheory.Algebra.Cl31
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Quantum sector: dual spinors, SU(2) dual rotors, the future light-cone filter, and Dirac current

The dual-sector rotation group is `SU(2)` acting unitarily on `ℂ²` with `4π`
periodicity (`R(2π) = -I`, `R(4π) = I`). While quantum states live in this
compact dual spinor space `ℂ²`, their appearance on the usual Minkowski chart
passes through the future light-cone filter

  `m(u) = (|u₀|² + |u₁|², 2 Re(u₀* u₁), 2 Im(u₀* u₁), |u₀|² - |u₁|²)`.

This module establishes purely algebraically (with no Killing form):
1. **Unitary `SU(2)` dual rotor** on `ℂ²`: `R† R = I`, `det R = 1`, `R(2π) = -I`,
   and `R(4π) = I`.
2. **Future light-cone filter**:
   - `Q31 (m u) = 0` identically: every dual spinor appears strictly on the
     future light cone (`m u 0 ≥ 0`, vanishing iff `u = 0`).
   - `U(1)` phase invariance: `m(e^{iα} u) = m(u)`.
   - `SU(2)` preserves the time component `m(R u) 0 = m(u) 0`.
   - Superposition non-additivity: for `e_↑ = (1, 0)` and `e_↓ = (0, 1)`,
     `m(e_↑) + m(e_↓)` is strictly timelike (`Q31 = -4`), `m(e_↑ + e_↓)` is null
     (`Q31 = 0`), and the discrepancy `m(e_↑ + e_↓) - (m(e_↑) + m(e_↓))` is
     strictly spacelike (`Q31 = +4`).
   - Exact parallelogram law: `m(u + v) + m(u - v) = 2 (m(u) + m(v))`.
3. **Dirac bispinor current and rest mass**:
   - For a chiral pair `(u_L, u_R) ∈ ℂ² × ℂ²`, the probability current
     `J(u_L, u_R) = m(u_R) + spaceReverse(m(u_L))` satisfies the exact identity
     `Q31 (J u_L u_R) = -4 ‖⟨u_L, u_R⟩‖² ≤ 0`.
   - A single chiral block (`u_L = 0` or `u_R = 0`) is strictly null (massless).
   - On the rest-frame pair `(u, i u)`, spatial components cancel identically,
     yielding the purely timelike current `(2 ‖u‖², 0, 0, 0)` with
     `Q31 = -4 ‖u‖⁴ < 0` whenever `u ≠ 0`.
4. **Wintner finite-dimensional no-go**: for every `n ≥ 1` and `A, B ∈ M_n(ℂ)`,
   `tr(AB - BA) = 0 ≠ n i = tr(i I_n)`, so canonical `[x, p] = i` cannot live
   on the finite-dimensional dual spinor space `ℂ²`.
-/

set_option linter.unusedSimpArgs false

open Complex Matrix Real

namespace DoubleSpacetimeTheory

/-- Dual spinor space `ℂ²`. -/
abbrev DualSpinor := Fin 2 → ℂ

/-- Squared Euclidean norm `‖u‖² = |u₀|² + |u₁|²` of a dual spinor. -/
def spinorNormSq (u : DualSpinor) : ℝ :=
  Complex.normSq (u 0) + Complex.normSq (u 1)

/-- Hermitian inner product `⟨u, v⟩ = u₀* v₀ + u₁* v₁` on `ℂ²`. -/
def spinorInner (u v : DualSpinor) : ℂ :=
  star (u 0) * v 0 + star (u 1) * v 1

/-- The `SU(2)` dual rotor matrix `cos(θ/2) I - i sin(θ/2) (n₁ σ₁ + n₂ σ₂ + n₃ σ₃)`
for a unit axis `(n₁, n₂, n₃)`. -/
noncomputable def su2Rotor (θ n₁ n₂ n₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![↑(Real.cos (θ / 2)) - Complex.I * ↑(n₃ * Real.sin (θ / 2)),
     -Complex.I * ↑(n₁ * Real.sin (θ / 2)) - ↑(n₂ * Real.sin (θ / 2));
     -Complex.I * ↑(n₁ * Real.sin (θ / 2)) + ↑(n₂ * Real.sin (θ / 2)),
     ↑(Real.cos (θ / 2)) + Complex.I * ↑(n₃ * Real.sin (θ / 2))]

/-- Unitarity and determinant-one theorem for the dual rotor `su2Rotor` on any unit
axis `n₁² + n₂² + n₃² = 1`, together with exact spin-1/2 `4π` periodicity
(`R(2π) = -I`, `R(4π) = I`). -/
lemma su2Rotor_unitary_det_period (θ n₁ n₂ n₃ : ℝ) (hn : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1) :
    (su2Rotor θ n₁ n₂ n₃)ᴴ * su2Rotor θ n₁ n₂ n₃ = 1 ∧
    Matrix.det (su2Rotor θ n₁ n₂ n₃) = 1 ∧
    su2Rotor (2 * π) n₁ n₂ n₃ = -(1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    su2Rotor (4 * π) n₁ n₂ n₃ = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  set c : ℝ := Real.cos (θ / 2)
  set s : ℝ := Real.sin (θ / 2)
  have hsc : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hcomb : c ^ 2 + (n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2) * s ^ 2 = 1 := by
    rw [hn, one_mul, hsc]
  have hcombC :
      (↑c : ℂ) ^ 2 + ((↑n₁ : ℂ) ^ 2 + (↑n₂ : ℂ) ^ 2 + (↑n₃ : ℂ) ^ 2) * (↑s : ℂ) ^ 2 = 1 := by
    exact_mod_cast hcomb
  have hsu2 : su2Rotor θ n₁ n₂ n₃ =
      !![(↑c : ℂ) - Complex.I * (↑n₃ * ↑s),
         -Complex.I * (↑n₁ * ↑s) - ↑n₂ * ↑s;
         -Complex.I * (↑n₁ * ↑s) + ↑n₂ * ↑s,
         (↑c : ℂ) + Complex.I * (↑n₃ * ↑s)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [su2Rotor, c, s]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsu2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · linear_combination hcombC - (↑n₁ ^ 2 + ↑n₃ ^ 2) * ↑s ^ 2 * Complex.I_sq
    · ring
    · ring
    · linear_combination hcombC - (↑n₁ ^ 2 + ↑n₃ ^ 2) * ↑s ^ 2 * Complex.I_sq
  · rw [hsu2]
    simp [Matrix.det_fin_two]
    linear_combination hcombC - (↑n₁ ^ 2 + ↑n₃ ^ 2) * ↑s ^ 2 * Complex.I_sq
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [su2Rotor, show (2 * π) / 2 = π by ring, Real.cos_pi, Real.sin_pi]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [su2Rotor, show (4 * π) / 2 = 2 * π by ring, Real.cos_two_pi, Real.sin_two_pi]

/-- Future light-cone filter `m : ℂ² → ℝ^{1,3}` mapping a dual spinor `u` to the
Minkowski 4-vector `(‖u‖², 2 Re(u₀* u₁), 2 Im(u₀* u₁), |u₀|² - |u₁|²)`. -/
def lightConeFilter (u : DualSpinor) : Fin 4 → ℝ
  | 0 => Complex.normSq (u 0) + Complex.normSq (u 1)
  | 1 => 2 * (star (u 0) * u 1).re
  | 2 => 2 * (star (u 0) * u 1).im
  | 3 => Complex.normSq (u 0) - Complex.normSq (u 1)

/-- Spatial reversal `(t, x, y, z) ↦ (t, -x, -y, -z)` of a Minkowski 4-vector. -/
def spaceReverse (v : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => v 0
  | 1 => -v 1
  | 2 => -v 2
  | 3 => -v 3

/-- Every dual spinor maps strictly onto the future light cone:
`Q31 (m u) = 0`, `m u 0 ≥ 0`, and `m u = 0 ↔ u = 0`. -/
lemma lightConeFilter_future_null (u : DualSpinor) :
    Q31 (lightConeFilter u) = 0 ∧
    0 ≤ lightConeFilter u 0 ∧
    (lightConeFilter u = 0 ↔ u = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Q31_expand]
    simp only [lightConeFilter, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  · simp only [lightConeFilter]
    exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  · constructor
    · intro h
      have h0 : lightConeFilter u 0 = 0 := congrFun h 0
      simp only [lightConeFilter] at h0
      have ha : 0 ≤ Complex.normSq (u 0) := Complex.normSq_nonneg _
      have hb : 0 ≤ Complex.normSq (u 1) := Complex.normSq_nonneg _
      have hu0 : u 0 = 0 := Complex.normSq_eq_zero.mp (by linarith)
      have hu1 : u 1 = 0 := Complex.normSq_eq_zero.mp (by linarith)
      ext k; fin_cases k <;> assumption
    · intro h
      subst h
      ext k; fin_cases k <;> simp [lightConeFilter]

/-- `U(1)` phase invariance of the light-cone filter: multiplying `u` by any unit
complex scalar `z` (`|z|² = 1`) leaves `m(z • u) = m(u)` unchanged. -/
lemma lightConeFilter_phase_invariant (z : ℂ) (hz : Complex.normSq z = 1) (u : DualSpinor) :
    lightConeFilter (fun k => z * u k) = lightConeFilter u := by
  have hzz : star z * z = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, hz, Complex.ofReal_one]
  have hmul : star (u 0) * star z * (z * u 1) = star (u 0) * u 1 := by
    calc star (u 0) * star z * (z * u 1)
        = (star z * z) * (star (u 0) * u 1) := by ring
      _ = star (u 0) * u 1 := by rw [hzz, one_mul]
  ext k
  fin_cases k
  · simp only [lightConeFilter, map_mul, hz, one_mul]
  · simp only [lightConeFilter, star_mul, hmul]
  · simp only [lightConeFilter, star_mul, hmul]
  · simp only [lightConeFilter, map_mul, hz, one_mul]

/-- Any `SU(2)` dual rotor preserves the time component `m(R u) 0 = ‖u‖²`. -/
lemma lightConeFilter_su2_time_invariant (θ n₁ n₂ n₃ : ℝ)
    (hn : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1) (u : DualSpinor) :
    lightConeFilter (su2Rotor θ n₁ n₂ n₃ *ᵥ u) 0 = lightConeFilter u 0 := by
  have hunit := (su2Rotor_unitary_det_period θ n₁ n₂ n₃ hn).1
  have hinner :
      (star (su2Rotor θ n₁ n₂ n₃ *ᵥ u)) ⬝ᵥ (su2Rotor θ n₁ n₂ n₃ *ᵥ u) =
      (star u) ⬝ᵥ u := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hunit,
      Matrix.vecMul_one]
  have hre := congrArg Complex.re hinner
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
    Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im] at hre
  simp only [lightConeFilter, Complex.normSq_apply]
  linarith

/-- Computational basis spinors `e_↑ = (1, 0)` and `e_↓ = (0, 1)`. -/
def spinUp : DualSpinor := ![1, 0]
def spinDown : DualSpinor := ![0, 1]

/-- Superposition non-additivity through the light-cone filter:
- `m(e_↑) + m(e_↓)` is strictly timelike (`Q31 = -4`),
- `m(e_↑ + e_↓)` is null (`Q31 = 0`),
- the discrepancy `m(e_↑ + e_↓) - (m(e_↑) + m(e_↓))` is strictly spacelike (`Q31 = +4`). -/
lemma lightConeFilter_superposition_nonadditive :
    Q31 (lightConeFilter spinUp + lightConeFilter spinDown) = -4 ∧
    Q31 (lightConeFilter (spinUp + spinDown)) = 0 ∧
    Q31 (lightConeFilter (spinUp + spinDown) -
      (lightConeFilter spinUp + lightConeFilter spinDown)) = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Q31_expand]
    simp [lightConeFilter, spinUp, spinDown]
    norm_num
  · exact (lightConeFilter_future_null (spinUp + spinDown)).1
  · rw [Q31_expand]
    simp [lightConeFilter, spinUp, spinDown]
    norm_num

/-- Hermitian pairing `u† σ^μ v` for the Minkowski Pauli matrices
`σ⁰ = I`, `σ¹`, `σ²`, `σ³`. -/
def spinorPauliForm : Fin 4 → DualSpinor → DualSpinor → ℂ
  | 0, u, v => spinorInner u v
  | 1, u, v => star (u 0) * v 1 + star (u 1) * v 0
  | 2, u, v => -Complex.I * star (u 0) * v 1 + Complex.I * star (u 1) * v 0
  | 3, u, v => star (u 0) * v 0 - star (u 1) * v 1

/-- Interference law for the future light-cone filter: for every pair of dual spinors
`u, v ∈ ℂ²` and every Minkowski index `μ`,
`m^μ(u + v) = m^μ(u) + m^μ(v) + 2 Re(u† σ^μ v)`. -/
theorem lightConeFilter_interference (u v : DualSpinor) (μ : Fin 4) :
    lightConeFilter (u + v) μ =
      lightConeFilter u μ + lightConeFilter v μ + 2 * (spinorPauliForm μ u v).re := by
  fin_cases μ <;>
    simp only [lightConeFilter, spinorPauliForm, spinorInner, Pi.add_apply,
      Complex.normSq_apply, Complex.star_def, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im] <;>
    ring_nf

/-- Exact parallelogram law for the light-cone filter:
`m(u + v) + m(u - v) = 2 (m(u) + m(v))` for all `u, v ∈ ℂ²`. -/
lemma lightConeFilter_parallelogram (u v : DualSpinor) :
    lightConeFilter (u + v) + lightConeFilter (u - v) =
      (2 : ℝ) • (lightConeFilter u + lightConeFilter v) := by
  ext k
  fin_cases k <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lightConeFilter,
      Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im] <;>
    ring

/-- Dirac bispinor probability current `J(u_L, u_R) = m(u_R) + spaceReverse(m(u_L))`. -/
def diracCurrent (uL uR : DualSpinor) : Fin 4 → ℝ :=
  lightConeFilter uR + spaceReverse (lightConeFilter uL)

/-- Exact Minkowski square of the Dirac probability current:
`Q31 (J(u_L, u_R)) = -4 ‖⟨u_L, u_R⟩‖² ≤ 0`.
Single chirality (`u_L = 0` or `u_R = 0`) is null; pairing two chiral blocks with
nonzero overlap produces a strictly timelike current. -/
lemma diracCurrent_square (uL uR : DualSpinor) :
    Q31 (diracCurrent uL uR) = -4 * Complex.normSq (spinorInner uL uR) ∧
    Q31 (diracCurrent uL uR) ≤ 0 := by
  have heq : Q31 (diracCurrent uL uR) = -4 * Complex.normSq (spinorInner uL uR) := by
    rw [Q31_expand]
    simp only [diracCurrent, Pi.add_apply, spaceReverse, lightConeFilter, spinorInner,
      Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hnn := Complex.normSq_nonneg (spinorInner uL uR)
  linarith

/-- Rest-frame Dirac pair `(u, i u)`: the spatial parts cancel identically,
leaving the purely timelike current `(2 ‖u‖², 0, 0, 0)` with Minkowski square
`-4 ‖u‖⁴` (strictly timelike whenever `u ≠ 0`). -/
lemma diracCurrent_rest_pair (u : DualSpinor) :
    diracCurrent u (fun k => Complex.I * u k) = ![2 * spinorNormSq u, 0, 0, 0] ∧
    Q31 (diracCurrent u (fun k => Complex.I * u k)) = -4 * (spinorNormSq u) ^ 2 := by
  have hI : Complex.normSq Complex.I = 1 := Complex.normSq_I
  have hph := lightConeFilter_phase_invariant Complex.I hI u
  have hvec : diracCurrent u (fun k => Complex.I * u k) = ![2 * spinorNormSq u, 0, 0, 0] := by
    ext k
    fin_cases k <;>
      simp [diracCurrent, hph, spaceReverse, lightConeFilter, spinorNormSq]
    ring
  refine ⟨hvec, ?_⟩
  rw [hvec, Q31_expand]
  simp
  ring

/-- Wintner's trace no-go theorem on any finite-dimensional complex space `ℂ^n` (`n ≥ 1`),
in particular the dual spinor space `ℂ²`:
no pair of `n × n` matrices `A, B` satisfies `[A, B] = i I_n`, because `tr(AB - BA) = 0`
while `tr(i I_n) = n i ≠ 0`. -/
lemma wintner_no_finite_ccr {n : ℕ} (hn : 0 < n) (A B : Matrix (Fin n) (Fin n) ℂ) :
    A * B - B * A ≠ Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  intro h
  have htr := congrArg Matrix.trace h
  rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at htr
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [smul_eq_mul] at htr
  exact mul_ne_zero hI hnC htr.symm

end DoubleSpacetimeTheory
