import DoubleSpacetimeTheory.Algebra.PGA
import DoubleSpacetimeTheory.Discrete.Factorization
import DoubleSpacetimeTheory.Discrete.Weyl
import DoubleSpacetimeTheory.Gravity.Constitutive
import DoubleSpacetimeTheory.Kinematics.EllipticLevel
import DoubleSpacetimeTheory.Quantum.Entanglement
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Machine-checked DST claims for dual-Hilbert arithmetic tensor geometry

Paper ledger for `papers/japanese/dst-arithmetic-tensor-geometry-ja.tex`.
The dual Hilbert space is positive definite; Wintner's trace obstruction keeps the
canonical commutation relation on the usual chart; circular convolution diagonalizes
under the finite Fourier transform; the finite Weyl pair is a Hilbert–Schmidt basis of
`M_N(ℂ)`; support uncertainty is `AB ≥ N` (and `N³` on the 3-torus); and the future
light-cone filter carries transverse spinor steps onto the usual chart.

The mod-`4` / mod-`8` null truncation and concurrence are retained only as a short
appendix.
-/

namespace DoubleSpacetimeTheory

open Complex DirichletKernel DualFourier Matrix Real

/-! ### Dual Hilbert positivity, Plancherel, Bloch, and Wintner role separation -/

/-- Bloch identity: the spatial spin vector of a dual spinor has squared Euclidean
length `‖r(u)‖² = ‖u‖⁴`. This is the light-cone identity `Q31(m(u)) = 0` with time
component `m(u)₀ = ‖u‖²`. -/
theorem spinVec_norm_sq (u : DualSpinor) :
    spinVec u 0 ^ 2 + spinVec u 1 ^ 2 + spinVec u 2 ^ 2 = spinorNormSq u ^ 2 := by
  have hnull := (lightConeFilter_future_null u).1
  rw [Q31_expand] at hnull
  have h0 : lightConeFilter u 0 = spinorNormSq u := by
    simp [lightConeFilter, spinorNormSq]
  have hsq (i : Fin 4) :
      lightConeFilter u i ^ 2 = lightConeFilter u i * lightConeFilter u i := by ring
  simp only [spinVec]
  rw [hsq 1, hsq 2, hsq 3, ← h0, hsq 0]
  linarith [hnull]

theorem spinVec_norm_sq_unit (u : DualSpinor) (hu : spinorNormSq u = 1) :
    spinVec u 0 ^ 2 + spinVec u 1 ^ 2 + spinVec u 2 ^ 2 = 1 := by
  rw [spinVec_norm_sq, hu, one_pow]

theorem dst_circle_parseval {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    ∑ k : ZMod N, ‖dualCircleFourier f k‖ ^ 2 = (N : ℝ) * ∑ j : ZMod N, ‖f j‖ ^ 2 :=
  dualCircleFourier_parseval f

theorem dst_angle_parseval {N : ℕ} [NeZero N] (f : (Fin 3 → ZMod N) → ℂ) :
    ∑ k, ‖dualAngleFourier f k‖ ^ 2 = (N : ℝ) ^ 3 * ∑ j, ‖f j‖ ^ 2 :=
  dualAngleFourier_parseval f

/-- Wintner on `ℂⁿ`: `tr(AB - BA) = 0 ≠ n i = tr(i I)`. -/
theorem dst_wintner {n : ℕ} (hn : 0 < n) (A B : Matrix (Fin n) (Fin n) ℂ) :
    A * B - B * A ≠ Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ) :=
  wintner_no_finite_ccr hn A B

/-- The same trace obstruction on the dual-circle matrix algebra `M_N(ℂ)`. -/
theorem dst_wintner_dual_circle {N : ℕ} [NeZero N]
    (A B : Matrix (ZMod N) (ZMod N) ℂ) :
    A * B - B * A ≠ Complex.I • (1 : Matrix (ZMod N) (ZMod N) ℂ) := by
  intro h
  have htr := congrArg Matrix.trace h
  rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self, Matrix.trace_smul,
    Matrix.trace_one, ZMod.card N] at htr
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hnC : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [smul_eq_mul] at htr
  exact mul_ne_zero hI hnC htr.symm

/-- Signed interaction-layer time factor `Ω(U) = cos β(U)` lies in `[-1, 1]`,
while the dual Hilbert space itself stays positive definite. -/
theorem dst_fieldOmega (U : ℝ) : -1 ≤ fieldOmega U ∧ fieldOmega U ≤ 1 := by
  unfold fieldOmega
  exact ⟨neg_one_le_cos _, cos_le_one _⟩

/-! ### Cyclic convolution, finite Fourier, and CRT factorization -/

/-- Finite Fourier turns circular convolution into a pointwise product. -/
theorem dst_fourier_diagonalizes_conv {N : ℕ} [NeZero N] (f g : ZMod N → ℂ) (k : ZMod N) :
    dualCircleFourier (dualCircleConv f g) k =
      dualCircleFourier f k * dualCircleFourier g k :=
  dualCircleFourier_conv f g k

/-- Position-basis structure constant of the group algebra: `(δ_a ∗ δ_b)(c) = 1`
exactly when `c = a + b`. -/
theorem dualCircleConv_delta {N : ℕ} [NeZero N] (a b c : ZMod N) :
    dualCircleConv (fun j => if j = a then (1 : ℂ) else 0)
        (fun j => if j = b then 1 else 0) c =
      if c = a + b then 1 else 0 := by
  unfold dualCircleConv
  rw [Finset.sum_eq_single a]
  · have hiff : c - a = b ↔ c = a + b := by
      rw [sub_eq_iff_eq_add, add_comm]
    simp [hiff]
  · intro t _ ht
    simp [ht]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Characters diagonalize the group-algebra product over `ℂ`. The summed structure
constant is `N²` on the diagonal `k₁ = k₂ = k₃` and vanishes off it, which is the
concrete content of `T_{ℤ/Nℤ} ↦ ⟨N⟩` (no auxiliary tensor API). -/
theorem dualCircle_conv_frequency_diagonal {N : ℕ} [NeZero N] (k₁ k₂ k₃ : ZMod N) :
    ∑ a : ZMod N, ∑ b : ZMod N,
        dualCircleChar k₁ a * dualCircleChar k₂ b * star (dualCircleChar k₃ (a + b)) =
      if k₁ = k₃ ∧ k₂ = k₃ then (N : ℂ) ^ 2 else 0 := by
  have hstar : ∀ a b,
      star (dualCircleChar k₃ (a + b)) =
        star (dualCircleChar k₃ a) * star (dualCircleChar k₃ b) := by
    intro a b
    rw [dualCircleChar_add_right, star_mul, mul_comm]
  have hsummand : ∀ a b,
      dualCircleChar k₁ a * dualCircleChar k₂ b * star (dualCircleChar k₃ (a + b)) =
        (dualCircleChar k₁ a * star (dualCircleChar k₃ a)) *
          (dualCircleChar k₂ b * star (dualCircleChar k₃ b)) := by
    intro a b
    rw [hstar]
    calc
      dualCircleChar k₁ a * dualCircleChar k₂ b *
          (star (dualCircleChar k₃ a) * star (dualCircleChar k₃ b))
        = dualCircleChar k₁ a * (dualCircleChar k₂ b *
            (star (dualCircleChar k₃ a) * star (dualCircleChar k₃ b))) := by
          rw [mul_assoc]
      _ = dualCircleChar k₁ a * ((dualCircleChar k₂ b * star (dualCircleChar k₃ a)) *
            star (dualCircleChar k₃ b)) := by
          rw [← mul_assoc (dualCircleChar k₂ b)]
      _ = dualCircleChar k₁ a * ((star (dualCircleChar k₃ a) * dualCircleChar k₂ b) *
            star (dualCircleChar k₃ b)) := by
          rw [mul_comm (dualCircleChar k₂ b) (star (dualCircleChar k₃ a))]
      _ = dualCircleChar k₁ a * (star (dualCircleChar k₃ a) *
            (dualCircleChar k₂ b * star (dualCircleChar k₃ b))) := by
          rw [mul_assoc (star (dualCircleChar k₃ a))]
      _ = (dualCircleChar k₁ a * star (dualCircleChar k₃ a)) *
            (dualCircleChar k₂ b * star (dualCircleChar k₃ b)) := by
          rw [← mul_assoc]
  simp_rw [hsummand, ← Fintype.sum_mul_sum, dualCircle_orthogonality]
  by_cases h₁ : k₁ = k₃ <;> by_cases h₂ : k₂ = k₃
  · subst h₁
    subst h₂
    simp [pow_two]
  · simp [h₁, h₂]
  · simp [h₁, h₂]
  · simp [h₁, h₂]

/-- Separable amplitudes on the dual 3-torus factor as a product of three circle
transforms, so the Plancherel weight is `N³`. -/
theorem dst_three_axis_fourier {N : ℕ} [NeZero N]
    (f0 f1 f2 : ZMod N → ℂ) (k : Fin 3 → ZMod N) :
    dualAngleFourier (fun j => f0 (j 0) * f1 (j 1) * f2 (j 2)) k =
      dualCircleFourier f0 (k 0) * dualCircleFourier f1 (k 1) *
        dualCircleFourier f2 (k 2) :=
  dualAngleFourier_separable f0 f1 f2 k

/-- Coprime factorization `ℂ[ℤ/(mn)ℤ] ≃ ℂ[ℤ/mℤ] ⊗ ℂ[ℤ/nℤ]`. -/
noncomputable def dst_crt_factorization {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) :=
  dualCircleCRTLinearEquiv h

/-! ### Finite Weyl pair, Hilbert–Schmidt orthonormality, and the matrix-algebra basis -/

theorem dst_weyl {N : ℕ} [NeZero N] (r s : ZMod N) (f : ZMod N → ℂ) (j : ZMod N) :
    dualCircleClock r (dualCircleShift s f) j =
      dualCircleChar r s * dualCircleShift s (dualCircleClock r f) j :=
  dualCircle_weyl r s f j

theorem dst_weyl_matrix {N : ℕ} [NeZero N] (r s : ZMod N) :
    dualCircleClockMatrix r * dualCircleShiftMatrix s =
      dualCircleChar r s • (dualCircleShiftMatrix s * dualCircleClockMatrix r) :=
  dualCircle_weyl_matrix r s

theorem dst_weyl_cocycle {N : ℕ} [NeZero N] (r₁ s₁ r₂ s₂ : ZMod N) :
    dualCircleWeylMatrix r₁ s₁ * dualCircleWeylMatrix r₂ s₂ =
      star (dualCircleChar r₂ s₁) • dualCircleWeylMatrix (r₁ + r₂) (s₁ + s₂) :=
  dualCircleWeylMatrix_mul r₁ s₁ r₂ s₂

theorem dst_shift_order {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    (dualCircleShift (1 : ZMod N))^[N] f = f :=
  dualCircleShift_order f

theorem dst_clock_order {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    (dualCircleClock (1 : ZMod N))^[N] f = f :=
  dualCircleClock_order f

theorem dst_shift_matrix_order {N : ℕ} [NeZero N] :
    dualCircleShiftMatrix (1 : ZMod N) ^ N = 1 :=
  dualCircleShiftMatrix_order

theorem dst_clock_matrix_order {N : ℕ} [NeZero N] :
    dualCircleClockMatrix (1 : ZMod N) ^ N = 1 :=
  dualCircleClockMatrix_order

theorem dst_weyl_hs {N : ℕ} [NeZero N] (r s r' s' : ZMod N) :
    (1 / (N : ℂ)) * Matrix.trace ((dualCircleWeylMatrix r s)ᴴ * dualCircleWeylMatrix r' s') =
      if r = r' ∧ s = s' then 1 else 0 :=
  dualCircleWeylMatrix_hs r s r' s'

theorem dst_weyl_linearIndependent {N : ℕ} [NeZero N] :
    LinearIndependent ℂ (fun p : ZMod N × ZMod N => dualCircleWeylMatrix p.1 p.2) :=
  dualCircleWeylMatrix_linearIndependent

theorem dst_matrix_finrank {N : ℕ} [NeZero N] :
    Module.finrank ℂ (Matrix (ZMod N) (ZMod N) ℂ) = N ^ 2 :=
  dualCircleMatrix_finrank

/-- `N²` Hilbert–Schmidt-independent Weyl matrices fill `M_N(ℂ)`. -/
theorem dst_weyl_basis_card {N : ℕ} [NeZero N] :
    LinearIndependent ℂ (fun p : ZMod N × ZMod N => dualCircleWeylMatrix p.1 p.2) ∧
      Fintype.card (ZMod N × ZMod N) =
        Module.finrank ℂ (Matrix (ZMod N) (ZMod N) ℂ) :=
  ⟨dualCircleWeylMatrix_linearIndependent, dualCircleWeyl_card_eq_finrank⟩

noncomputable def dst_weyl_basis {N : ℕ} [NeZero N] :=
  dualCircleWeylBasis (N := N)

/-! ### Dirichlet kernel and support uncertainty `AB ≥ N` (3-axis `N³`) -/

theorem dst_dirichlet_bound {N : ℕ} (hN : N ≠ 0) (θ : ℝ) :
    |dirichletKernel N θ| ≤ 1 :=
  abs_dirichletKernel_le_one hN θ

theorem dst_dirichlet_lattice {N k : ℕ} :
    |dirichletKernel N (2 * π * k)| = 1 :=
  abs_dirichletKernel_lattice

theorem dst_support_uncertainty {N : ℕ} [NeZero N] {f : ZMod N → ℂ} (hf : ∃ j, f j ≠ 0) :
    N ≤ f.support.ncard * (dualCircleFourier f).support.ncard :=
  dualCircle_support_uncertainty hf

theorem dst_support_uncertainty_angle {N : ℕ} [NeZero N] {f : (Fin 3 → ZMod N) → ℂ}
    (hf : ∃ j, f j ≠ 0) :
    N ^ 3 ≤ f.support.ncard * (dualAngleFourier f).support.ncard :=
  dualAngle_support_uncertainty hf

theorem dst_support_eq_site {N : ℕ} [NeZero N] :
    (dualCircleDelta (N := N)).support.ncard *
      (dualCircleFourier (N := N) (dualCircleDelta (N := N))).support.ncard = N :=
  dualCircle_support_eq_site

theorem dst_support_eq_winding {N : ℕ} [NeZero N] (m : ZMod N) :
    (fun j => dualCircleChar m j).support.ncard *
      (dualCircleFourier (fun j => dualCircleChar m j)).support.ncard = N :=
  dualCircle_support_eq_winding m

theorem dst_support_eq_site_angle {N : ℕ} [NeZero N] :
    (dualAngleDelta (N := N)).support.ncard *
      (dualAngleFourier (N := N) (dualAngleDelta (N := N))).support.ncard = N ^ 3 :=
  dualAngle_support_eq_site

theorem dst_support_eq_winding_angle {N : ℕ} [NeZero N] (m : Fin 3 → ZMod N) :
    (fun j => dualAngleChar m j).support.ncard *
      (dualAngleFourier (fun j => dualAngleChar m j)).support.ncard = N ^ 3 :=
  dualAngle_support_eq_winding m

/-! ### `p ≡ 3 (mod 4)` circle / hyperbola and elliptic 2-torsion -/

theorem dst_neg_one_square {p : ℕ} [Fact p.Prime] :
    IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3 :=
  sqrt_neg_one_iff p

theorem dst_circle_hyperbola (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    Fintype.card {q : ZMod p × ZMod p // q.1 ^ 2 - q.2 ^ 2 = 1} = p - 1 ∧
      Fintype.card {q : ZMod p × ZMod p // q.1 ^ 2 + q.2 ^ 2 = 1} = p + 1 := by
  have hp2 : p ≠ 2 := by omega
  exact ⟨hyperbola_card p hp2, circle_card_three_mod_four p hp⟩

theorem dst_gammaEff (α θ : ℝ) :
    gammaEff α θ = Real.cosh α - Real.sinh α * Real.sin θ := rfl

/-- The `2`-torsion of an elliptic level curve is the Klein group. -/
noncomputable def dst_two_torsion {F : Type*} [Field F] [DecidableEq F] (g : F)
    [hE : (levelCurve g).IsElliptic] (hg : g ≠ 0) (hg1 : g ^ 2 ≠ 1) (h2 : (2 : F) ≠ 0) :=
  levelTwoTorsionEquiv g hg hg1 h2

/-- For the checked primes `7, 11, 19, 23`, every admissible level has point count
divisible by `4`. -/
theorem dst_egCount_four_small :
    (∀ g : ZMod 7, g ≠ 0 → g ≠ 1 → g ≠ -1 → 4 ∣ egCount 7 g) ∧
      (∀ g : ZMod 11, g ≠ 0 → g ≠ 1 → g ≠ -1 → 4 ∣ egCount 11 g) ∧
      (∀ g : ZMod 19, g ≠ 0 → g ≠ 1 → g ≠ -1 → 4 ∣ egCount 19 g) ∧
      (∀ g : ZMod 23, g ≠ 0 → g ≠ 1 → g ≠ -1 → 4 ∣ egCount 23 g) :=
  ⟨egCount_four_p7, egCount_four_p11, egCount_four_p19, egCount_four_p23⟩

/-! ### Transverse dual-spinor steps, light-cone filter, parallelogram, rest current -/

lemma half_sin_two_mul_sq (θ : ℝ) :
    (1 / 2) * Real.sin (2 * θ) ^ 2 = 2 * Real.sin θ ^ 2 * Real.cos θ ^ 2 := by
  rw [Real.sin_two_mul]
  ring

/-- One transverse step `θ = 2π/N` from `e_↑` flips with probability `sin²(π/N)`. -/
theorem dual_spinor_transverse_one_step {N : ℕ} (hN : 2 ≤ N) (n₁ n₂ n₃ : ℝ)
    (hn₃ : n₃ = 0) (hn : n₁ ^ 2 + n₂ ^ 2 = 1) :
    1 - Complex.normSq (spinorInner spinUp
        (su2Rotor (2 * Real.pi / N) n₁ n₂ n₃ *ᵥ spinUp)) =
      Real.sin (Real.pi / N) ^ 2 := by
  have haxis : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1 := by
    rw [hn₃]
    simp [hn]
  have hdiag := (su2Rotor_diag_matrix_element (2 * Real.pi / N) n₁ n₂ n₃ haxis).2
  have hhalf : (2 * Real.pi / N) / 2 = Real.pi / N := by
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    field_simp [hN0]
  calc
    1 - Complex.normSq (spinorInner spinUp
          (su2Rotor (2 * Real.pi / N) n₁ n₂ n₃ *ᵥ spinUp))
        = 1 - (1 - (n₁ ^ 2 + n₂ ^ 2) * Real.sin ((2 * Real.pi / N) / 2) ^ 2) := by
          rw [hdiag]
    _ = (n₁ ^ 2 + n₂ ^ 2) * Real.sin ((2 * Real.pi / N) / 2) ^ 2 := by ring
    _ = Real.sin (Real.pi / N) ^ 2 := by rw [hn, hhalf, one_mul]

/-- Transverse two-axis bound: `(1/2) sin²(2π/N) = 2 sin²(π/N) cos²(π/N) < 2 sin²(π/N)`. -/
theorem dual_spinor_transverse_two_step_bound {N : ℕ} (hN : 2 < N) :
    (1 / 2) * Real.sin (2 * Real.pi / N) ^ 2 < 2 * Real.sin (Real.pi / N) ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hθ0 : 0 < Real.pi / N := div_pos Real.pi_pos hNpos
  have hθπ : Real.pi / N < Real.pi := by
    rw [div_lt_iff₀ hNpos]
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    nlinarith [Real.pi_pos]
  have hspos : 0 < Real.sin (Real.pi / N) := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hsc := Real.sin_sq_add_cos_sq (Real.pi / N)
  have hcos : Real.cos (Real.pi / N) ^ 2 < 1 := by
    have hss : 0 < Real.sin (Real.pi / N) ^ 2 := sq_pos_of_pos hspos
    linarith
  rw [show 2 * Real.pi / N = 2 * (Real.pi / N) by ring, half_sin_two_mul_sq]
  set s := Real.sin (Real.pi / N)
  set c := Real.cos (Real.pi / N)
  have hpos : 0 < 2 * s ^ 2 := by nlinarith [sq_pos_of_pos hspos]
  calc
    2 * s ^ 2 * c ^ 2 < 2 * s ^ 2 * 1 := mul_lt_mul_of_pos_left hcos hpos
    _ = 2 * s ^ 2 := by ring

theorem dst_lightCone_future_null (u : DualSpinor) :
    Q31 (lightConeFilter u) = 0 ∧ 0 ≤ lightConeFilter u 0 ∧
      (lightConeFilter u = 0 ↔ u = 0) :=
  lightConeFilter_future_null u

theorem dst_lightCone_parallelogram (u v : DualSpinor) :
    lightConeFilter (u + v) + lightConeFilter (u - v) =
      (2 : ℝ) • (lightConeFilter u + lightConeFilter v) :=
  lightConeFilter_parallelogram u v

theorem dst_lightCone_interference (u v : DualSpinor) (μ : Fin 4) :
    lightConeFilter (u + v) μ =
      lightConeFilter u μ + lightConeFilter v μ + 2 * (spinorPauliForm μ u v).re :=
  lightConeFilter_interference u v μ

theorem dst_rest_current (u : DualSpinor) :
    diracCurrent u (fun k => Complex.I * u k) = ![2 * spinorNormSq u, 0, 0, 0] ∧
      Q31 (diracCurrent u (fun k => Complex.I * u k)) = -4 * spinorNormSq u ^ 2 :=
  diracCurrent_rest_pair u

/-! ### Retained mod-4 / mod-8 truncation -/

theorem translator_commutes (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    PGA.translator a₀ a₁ a₂ a₃ * PGA.translator b₀ b₁ b₂ b₃ =
      PGA.translator b₀ b₁ b₂ b₃ * PGA.translator a₀ a₁ a₂ a₃ ∧
      PGA.transBiv a₀ a₁ a₂ a₃ * PGA.transBiv b₀ b₁ b₂ b₃ = 0 := by
  constructor
  · rw [(PGA.translator_group_law a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃).2.1,
      (PGA.translator_group_law b₀ b₁ b₂ b₃ a₀ a₁ a₂ a₃).2.1]
    congr 1 <;> ring
  · exact (PGA.translator_group_law a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃).1

/-- Mod-`4` matrix truncation: `(I + 2X)(I + 2Y) = I + 2(X + Y)` in `M₂(ℤ/4ℤ)`. -/
theorem mod4_commutative_truncation (X Y : Matrix (Fin 2) (Fin 2) (ZMod 4)) :
    (1 + (2 : ZMod 4) • X) * (1 + (2 : ZMod 4) • Y) = 1 + (2 : ZMod 4) • (X + Y) := by
  have h4 : (2 : ZMod 4) * 2 = 0 := by decide
  calc
    (1 + (2 : ZMod 4) • X) * (1 + (2 : ZMod 4) • Y)
      = (1 + (2 : ZMod 4) • X) * 1 +
          (1 + (2 : ZMod 4) • X) * ((2 : ZMod 4) • Y) := by
        rw [mul_add]
    _ = 1 + (2 : ZMod 4) • X +
          (1 * ((2 : ZMod 4) • Y) + ((2 : ZMod 4) • X) * ((2 : ZMod 4) • Y)) := by
        rw [mul_one, add_mul]
    _ = 1 + (2 : ZMod 4) • X +
          ((2 : ZMod 4) • Y + ((2 : ZMod 4) * 2) • (X * Y)) := by
        rw [one_mul, smul_mul_smul]
    _ = 1 + (2 : ZMod 4) • (X + Y) := by
        rw [h4, zero_smul, add_zero, add_assoc, ← smul_add]

/-- The same linear ansatz over `ℤ/8ℤ` has commutator `4(XY - YX)`. -/
theorem mod8_commutator (X Y : Matrix (Fin 2) (Fin 2) (ZMod 8)) :
    (1 + (2 : ZMod 8) • X) * (1 + (2 : ZMod 8) • Y) -
        ((1 + (2 : ZMod 8) • Y) * (1 + (2 : ZMod 8) • X)) =
      (4 : ZMod 8) • (X * Y - Y * X) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply] <;>
    rw [Matrix.mul_apply, Matrix.mul_apply] <;>
    simp [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.mul_apply] <;>
    ring_nf

def shearX : Matrix (Fin 2) (Fin 2) (ZMod 8) := !![0, 1; 0, 0]

def shearY : Matrix (Fin 2) (Fin 2) (ZMod 8) := !![0, 0; 1, 0]

theorem shear_commutator_nonzero_mod8 :
    (1 + (2 : ZMod 8) • shearX) * (1 + (2 : ZMod 8) • shearY) -
        ((1 + (2 : ZMod 8) • shearY) * (1 + (2 : ZMod 8) • shearX)) ≠ 0 := by
  rw [mod8_commutator]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  exact absurd h00 (by decide : (4 : ZMod 8) ≠ 0)

theorem null_translation_blocks_mod8 (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    PGA.translator a₀ a₁ a₂ a₃ * PGA.translator b₀ b₁ b₂ b₃ =
      PGA.translator b₀ b₁ b₂ b₃ * PGA.translator a₀ a₁ a₂ a₃ ∧
      (1 + (2 : ZMod 8) • shearX) * (1 + (2 : ZMod 8) • shearY) -
          ((1 + (2 : ZMod 8) • shearY) * (1 + (2 : ZMod 8) • shearX)) ≠ 0 :=
  ⟨(translator_commutes a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃).1, shear_commutator_nonzero_mod8⟩

end DoubleSpacetimeTheory
