import DoubleSpacetimeTheory.Quantum.Spinor
import Mathlib.Analysis.Real.Sqrt

/-!
# Quantum sector extensions: dual-rotor invariants, `4π` interference, Bloch rotation,
# Robertson–Schrödinger equality, two-spinor entanglement, and Dirac factorization

Continuing `DoubleSpacetimeTheory.Quantum.Spinor` purely from `SU(2)` dual rotors on `ℂ²`
and the Clifford square of `Cl(3,1)` (with no external bilinear form):

1. **Three distinct invariants and relative dual-rotor alignment**:
   - The character `tr R(θ, n̂) = 2 cos(θ/2)` is strictly real.
   - The diagonal spinor matrix element `⟨e_↑, R(θ, n̂) e_↑⟩ = cos(θ/2) - i n₃ sin(θ/2)`
     has squared modulus `1 - (n₁² + n₂²) sin²(θ/2)` (pure phase along `±ẑ`, real cosine
     in the equatorial plane `n₃ = 0`).
   - For two dual rotors `R₁, R₂ ∈ SU(2)`, the relative rotor `R₁ᴴ R₂` has real trace
     `2 (cos(θ₁/2) cos(θ₂/2) + (n̂₁ · n̂₂) sin(θ₁/2) sin(θ₂/2))`.
2. **Universal `4π` spinor interference**:
   - For every dual spinor `u ∈ ℂ²` and every unit axis `n̂`,
     `‖u + R(θ, n̂) u‖² = 4 cos²(θ/4) ‖u‖²`,
     vanishing at `θ = 2π` and recovering `4 ‖u‖²` only at `θ = 4π`.
3. **Full-angle Bloch/spin rotation and Robertson–Schrödinger equality**:
   - `R(θ, n̂)` rotates the spatial spin vector `r(u)` by the full angle `θ` via Rodrigues'
     formula `cos θ r + sin θ (n̂ × r) + (1 - cos θ)(n̂ · r) n̂`.
   - On any unit dual spinor (`‖u‖² = 1`) and any two unit axes `â, b̂`,
     `Var(σ·â) Var(σ·b̂) = (â·b̂ - (â·r)(b̂·r))² + ((â × b̂)·r)²`,
     and the three orthogonal-axis variances sum identically to `2`.
4. **Two-spinor entanglement, singlet invariance, concurrence, and Bell–CHSH violation**:
   - Under local `SL(2,ℂ)` / `SU(2)` rotors `Ψ ↦ A Ψ Bᵀ`, `det Ψ` is strictly invariant,
     vanishes on every product state `u ⊗ v`, and satisfies `4 |det Ψ|² ≤ ‖Ψ‖_F⁴`.
   - The singlet `ε = [[0, 1], [-1, 0]]` is fixed by every common rotor `M ε Mᵀ = (det M) ε`,
     saturates `4 |det ε|² = ‖ε‖_F⁴`, and satisfies the basis-independent quaternionic
     identity `J(u) ⊗ u - u ⊗ J(u) = ‖u‖² ε` with `J(u₀, u₁) = (u₁*, -u₀*)`.
   - On the normalized singlet `ε / √2`, the spin correlation is `E(â, b̂) = -(â · b̂)`,
     attaining the CHSH value `2 √2 > 2`.
5. **Momentum-space Weyl/Dirac Clifford factorization**:
   - The `4 × 4` Weyl slash matrix `γ(p)` obeys `γ(p)² = Q31(p) I₄` and
     `(γ(p) - i m I₄)(γ(p) + i m I₄) = (Q31(p) + m²) I₄`, with rest-frame solutions
     `γ(m, 0, 0, 0) (u_L, u_R) = i m (u_L, u_R)` characterized by `u_R = i u_L`.
-/

set_option linter.unusedSimpArgs false

open Complex Matrix Real

namespace DoubleSpacetimeTheory

/-! ### Three invariants and relative dual-rotor alignment -/

/-- The trace (character) of an `SU(2)` dual rotor is strictly real: `tr R(θ, n̂) = 2 cos(θ/2)`. -/
lemma su2Rotor_trace (θ n₁ n₂ n₃ : ℝ) :
    Matrix.trace (su2Rotor θ n₁ n₂ n₃) = (2 * Real.cos (θ / 2) : ℝ) := by
  simp [su2Rotor, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  ring

/-- Complex diagonal matrix element `⟨e_↑, R(θ, n̂) e_↑⟩ = cos(θ/2) - i n₃ sin(θ/2)`
and its squared modulus `1 - (n₁² + n₂²) sin²(θ/2)` recording the polar tilt of `n̂`. -/
lemma su2Rotor_diag_matrix_element (θ n₁ n₂ n₃ : ℝ) (hn : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1) :
    spinorInner spinUp (su2Rotor θ n₁ n₂ n₃ *ᵥ spinUp) =
      ↑(Real.cos (θ / 2)) - Complex.I * ↑(n₃ * Real.sin (θ / 2)) ∧
    Complex.normSq (spinorInner spinUp (su2Rotor θ n₁ n₂ n₃ *ᵥ spinUp)) =
      1 - (n₁ ^ 2 + n₂ ^ 2) * Real.sin (θ / 2) ^ 2 := by
  have hval : spinorInner spinUp (su2Rotor θ n₁ n₂ n₃ *ᵥ spinUp) =
      ↑(Real.cos (θ / 2)) - Complex.I * ↑(n₃ * Real.sin (θ / 2)) := by
    simp [spinorInner, spinUp, su2Rotor, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨hval, ?_⟩
  rw [hval]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  have hsc := Real.cos_sq_add_sin_sq (θ / 2)
  nlinarith [hn, hsc]

/-- Relative dual-rotor alignment trace:
`tr(R(θ₁, â)ᴴ R(θ₂, b̂)) = 2 (cos(θ₁/2) cos(θ₂/2) + (â · b̂) sin(θ₁/2) sin(θ₂/2))`. -/
lemma su2Rotor_relative_trace (θ₁ θ₂ a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    Matrix.trace ((su2Rotor θ₁ a₁ a₂ a₃)ᴴ * su2Rotor θ₂ b₁ b₂ b₃) =
      ↑(2 * (Real.cos (θ₁ / 2) * Real.cos (θ₂ / 2) +
        (a₁ * b₁ + a₂ * b₂ + a₃ * b₃) * Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2))) := by
  set c₁ : ℝ := Real.cos (θ₁ / 2)
  set s₁ : ℝ := Real.sin (θ₁ / 2)
  set c₂ : ℝ := Real.cos (θ₂ / 2)
  set s₂ : ℝ := Real.sin (θ₂ / 2)
  have hR1 : su2Rotor θ₁ a₁ a₂ a₃ =
      !![(↑c₁ : ℂ) - Complex.I * (↑a₃ * ↑s₁), -Complex.I * (↑a₁ * ↑s₁) - ↑a₂ * ↑s₁;
         -Complex.I * (↑a₁ * ↑s₁) + ↑a₂ * ↑s₁, (↑c₁ : ℂ) + Complex.I * (↑a₃ * ↑s₁)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [su2Rotor, c₁, s₁]
  have hR2 : su2Rotor θ₂ b₁ b₂ b₃ =
      !![(↑c₂ : ℂ) - Complex.I * (↑b₃ * ↑s₂), -Complex.I * (↑b₁ * ↑s₂) - ↑b₂ * ↑s₂;
         -Complex.I * (↑b₁ * ↑s₂) + ↑b₂ * ↑s₂, (↑c₂ : ℂ) + Complex.I * (↑b₃ * ↑s₂)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [su2Rotor, c₂, s₂]
  rw [hR1, hR2]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one, Complex.star_def,
    map_sub, map_add, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat]
  linear_combination
    -2 * (↑a₁ * ↑b₁ + ↑a₃ * ↑b₃) * ↑s₁ * ↑s₂ * Complex.I_sq

/-! ### Universal `4π` spinor interference law -/

/-- Universal `4π` spinor interference: for every dual spinor `u ∈ ℂ²` and every unit axis `n̂`,
`‖u + R(θ, n̂) u‖² = 4 cos²(θ/4) ‖u‖²`. -/
theorem su2Rotor_interference_4pi (θ n₁ n₂ n₃ : ℝ) (hn : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1)
    (u : DualSpinor) :
    spinorNormSq (u + su2Rotor θ n₁ n₂ n₃ *ᵥ u) =
      4 * Real.cos (θ / 4) ^ 2 * spinorNormSq u := by
  have hnorm_eq : spinorNormSq (su2Rotor θ n₁ n₂ n₃ *ᵥ u) = spinorNormSq u :=
    lightConeFilter_su2_time_invariant θ n₁ n₂ n₃ hn u
  have hre : (spinorInner u (su2Rotor θ n₁ n₂ n₃ *ᵥ u)).re =
      Real.cos (θ / 2) * spinorNormSq u := by
    simp only [spinorInner, spinorNormSq, su2Rotor, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_fin_one, Complex.star_def, Complex.normSq_apply,
      Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.mul_im,
      Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
    ring
  have hexpand : spinorNormSq (u + su2Rotor θ n₁ n₂ n₃ *ᵥ u) =
      spinorNormSq u + spinorNormSq (su2Rotor θ n₁ n₂ n₃ *ᵥ u) +
      2 * (spinorInner u (su2Rotor θ n₁ n₂ n₃ *ᵥ u)).re := by
    simp only [spinorNormSq, spinorInner, Pi.add_apply, Complex.normSq_apply, Complex.star_def,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hcos : Real.cos (θ / 2) = 2 * Real.cos (θ / 4) ^ 2 - 1 := by
    have h := Real.cos_two_mul (θ / 4)
    have harg : 2 * (θ / 4) = θ / 2 := by ring
    rwa [harg] at h
  rw [hexpand, hnorm_eq, hre, hcos]
  ring

/-! ### Full-angle Bloch/spin rotation (Rodrigues) and Robertson–Schrödinger equality -/

/-- Spatial spin vector `r(u) = (2 Re(u₀* u₁), 2 Im(u₀* u₁), |u₀|² - |u₁|²)` of a dual spinor. -/
def spinVec (u : DualSpinor) : Fin 3 → ℝ
  | 0 => lightConeFilter u 1
  | 1 => lightConeFilter u 2
  | 2 => lightConeFilter u 3

/-- A dual rotor `R(θ, n̂)` rotates the spatial spin vector `r(u)` by the full angle `θ`
about `n̂` (Rodrigues' rotation formula). -/
theorem su2Rotor_rodrigues_spinVec (θ n₁ n₂ n₃ : ℝ) (hn : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1)
    (u : DualSpinor) :
    let r₁ := spinVec u 0
    let r₂ := spinVec u 1
    let r₃ := spinVec u 2
    let nr := n₁ * r₁ + n₂ * r₂ + n₃ * r₃
    spinVec (su2Rotor θ n₁ n₂ n₃ *ᵥ u) 0 =
      Real.cos θ * r₁ + Real.sin θ * (n₂ * r₃ - n₃ * r₂) + (1 - Real.cos θ) * nr * n₁ ∧
    spinVec (su2Rotor θ n₁ n₂ n₃ *ᵥ u) 1 =
      Real.cos θ * r₂ + Real.sin θ * (n₃ * r₁ - n₁ * r₃) + (1 - Real.cos θ) * nr * n₂ ∧
    spinVec (su2Rotor θ n₁ n₂ n₃ *ᵥ u) 2 =
      Real.cos θ * r₃ + Real.sin θ * (n₁ * r₂ - n₂ * r₁) + (1 - Real.cos θ) * nr * n₃ := by
  set c := Real.cos (θ / 2)
  set s := Real.sin (θ / 2)
  have hcos : Real.cos θ = c ^ 2 - s ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at h
  have hsin : Real.sin θ = 2 * s * c := by
    have h := Real.sin_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at h
  have hsc : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have h1 : c ^ 2 = 1 - s ^ 2 := by linarith
  have h2 : n₃ ^ 2 = 1 - n₁ ^ 2 - n₂ ^ 2 := by linarith
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [spinVec, lightConeFilter, su2Rotor, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_fin_one, Complex.star_def, Complex.normSq_apply,
      Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.mul_im,
      Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
     rw [hcos, hsin]
     ring_nf
     rw [show Real.cos (θ * (1 / 2)) = c by rw [show θ * (1 / 2) = θ / 2 by ring],
       show Real.sin (θ * (1 / 2)) = s by rw [show θ * (1 / 2) = θ / 2 by ring]]
     ring_nf
     rw [h1, h2]
     ring)

/-- On any unit dual spinor (`‖u‖² = 1`), the spin vector `r(u)` lies on the unit sphere `S²`,
the Robertson–Schrödinger uncertainty relation for any two unit spin axes `â, b̂` is an exact
equality, and the three orthogonal-axis spin variances sum identically to `2`. -/
theorem bloch_robertson_schrodinger_equality (u : DualSpinor) (hu : spinorNormSq u = 1)
    (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ)
    (ha : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 = 1) (hb : b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 = 1) :
    let r₁ := spinVec u 0
    let r₂ := spinVec u 1
    let r₃ := spinVec u 2
    let ar := a₁ * r₁ + a₂ * r₂ + a₃ * r₃
    let br := b₁ * r₁ + b₂ * r₂ + b₃ * r₃
    let ab := a₁ * b₁ + a₂ * b₂ + a₃ * b₃
    let cx := (a₂ * b₃ - a₃ * b₂) * r₁ + (a₃ * b₁ - a₁ * b₃) * r₂ + (a₁ * b₂ - a₂ * b₁) * r₃
    r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 = 1 ∧
    (1 - ar ^ 2) * (1 - br ^ 2) = (ab - ar * br) ^ 2 + cx ^ 2 ∧
    (1 - r₁ ^ 2) + (1 - r₂ ^ 2) + (1 - r₃ ^ 2) = 2 := by
  have hr : spinVec u 0 ^ 2 + spinVec u 1 ^ 2 + spinVec u 2 ^ 2 = 1 := by
    have hnull := (lightConeFilter_future_null u).1
    rw [Q31_expand] at hnull
    have h0 : lightConeFilter u 0 = 1 := hu
    simp only [spinVec]
    nlinarith [hnull, h0]
  dsimp only
  refine ⟨hr, ?_, by linarith⟩
  set r₁ := spinVec u 0
  set r₂ := spinVec u 1
  set r₃ := spinVec u 2
  set ar := a₁ * r₁ + a₂ * r₂ + a₃ * r₃
  set br := b₁ * r₁ + b₂ * r₂ + b₃ * r₃
  set ab := a₁ * b₁ + a₂ * b₂ + a₃ * b₃
  linear_combination
    -((b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2) * (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2) - br ^ 2) * ha
    - ((r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2) - ar ^ 2) * hb
    - (1 - ab ^ 2) * hr

/-! ### Two-spinor entanglement, singlet invariance, concurrence, and Bell–CHSH violation -/

/-- A two-particle dual-spinor state `Ψ ∈ ℂ² ⊗ ℂ² ≅ M₂(ℂ)`. -/
abbrev TwoSpinor := Matrix (Fin 2) (Fin 2) ℂ

/-- Product (separable) state `u ⊗ v` represented as the rank-1 matrix `(u ⊗ v)_{ij} = u_i v_j`. -/
def prodState (u v : DualSpinor) : TwoSpinor :=
  Matrix.of fun i j => u i * v j

/-- Frobenius norm squared `‖Ψ‖_F² = ∑_{i,j} |Ψ_{ij}|²`. -/
def frobNormSq (Ψ : TwoSpinor) : ℝ :=
  Complex.normSq (Ψ 0 0) + Complex.normSq (Ψ 0 1) +
  Complex.normSq (Ψ 1 0) + Complex.normSq (Ψ 1 1)

/-- The spin-singlet state `ε = [[0, 1], [-1, 0]] = e_↑ ⊗ e_↓ - e_↓ ⊗ e_↑`. -/
def singlet : TwoSpinor := !![0, 1; -1, 0]

/-- Quaternionic spin-flip `J(u₀, u₁) = (u₁*, -u₀*)` on `ℂ²`. -/
def spinFlip (u : DualSpinor) : DualSpinor := ![star (u 1), -star (u 0)]

/-- Local rotor action `Ψ ↦ A Ψ Bᵀ` leaves `det Ψ` invariant whenever `det A = det B = 1`,
every product state has `det (u ⊗ v) = 0`, and every two-spinor state satisfies the exact
concurrence bound `4 |det Ψ|² ≤ ‖Ψ‖_F⁴`. -/
theorem twoSpinor_concurrence_and_local_invariance (A B Ψ : TwoSpinor) (u v : DualSpinor) :
    Matrix.det (A * Ψ * Bᵀ) = Matrix.det A * Matrix.det Ψ * Matrix.det B ∧
    Matrix.det (prodState u v) = 0 ∧
    4 * Complex.normSq (Matrix.det Ψ) ≤ frobNormSq Ψ ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  · simp [prodState, Matrix.det_fin_two]; ring
  · have hident :
        frobNormSq Ψ ^ 2 - 4 * Complex.normSq (Matrix.det Ψ) =
          (Complex.normSq (Ψ 0 0) + Complex.normSq (Ψ 0 1) -
            Complex.normSq (Ψ 1 0) - Complex.normSq (Ψ 1 1)) ^ 2 +
          4 * Complex.normSq (Ψ 0 0 * star (Ψ 1 0) + Ψ 0 1 * star (Ψ 1 1)) := by
      simp only [frobNormSq, Matrix.det_fin_two, Complex.normSq_apply, Complex.star_def,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have hnn : 0 ≤ frobNormSq Ψ ^ 2 - 4 * Complex.normSq (Matrix.det Ψ) := by
      rw [hident]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
    linarith

/-- Quaternionic spin-flip properties: `J² = -I`, `‖J u‖² = ‖u‖²`, `⟨u, J u⟩ = 0`,
`m(J u) = spaceReverse(m(u))`, and the basis-independent singlet construction
`J(u) ⊗ u - u ⊗ J(u) = ‖u‖² ε`. -/
theorem spinFlip_and_singlet_invariance (M : TwoSpinor) (u : DualSpinor) :
    spinFlip (spinFlip u) = -u ∧
    spinorNormSq (spinFlip u) = spinorNormSq u ∧
    spinorInner u (spinFlip u) = 0 ∧
    lightConeFilter (spinFlip u) = spaceReverse (lightConeFilter u) ∧
    prodState (spinFlip u) u - prodState u (spinFlip u) = (↑(spinorNormSq u) : ℂ) • singlet ∧
    M * singlet * Mᵀ = Matrix.det M • singlet ∧
    4 * Complex.normSq (Matrix.det singlet) = frobNormSq singlet ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext k; fin_cases k <;> simp [spinFlip]
  · simp [spinorNormSq, spinFlip]; ring
  · simp [spinorInner, spinFlip]; ring
  · ext k
    fin_cases k
    · simp [lightConeFilter, spaceReverse, spinFlip]; ring
    · simp [lightConeFilter, spaceReverse, spinFlip, Complex.star_def, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]; ring
    · simp [lightConeFilter, spaceReverse, spinFlip, Complex.star_def, Complex.mul_im,
        Complex.conj_re, Complex.conj_im]; ring
    · simp [lightConeFilter, spaceReverse, spinFlip]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      simp [prodState, spinFlip, singlet, spinorNormSq, Complex.normSq_apply, Complex.star_def,
        Complex.conj_re, Complex.conj_im] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [singlet, Matrix.mul_apply, Matrix.transpose_apply, Matrix.det_fin_two,
        Fin.sum_univ_two] <;> ring
  · simp [singlet, frobNormSq, Matrix.det_fin_two]
    norm_num

/-- Concurrence `C(Ψ) = 2 |det Ψ| / ‖Ψ‖_F²` of a two-spinor state, with the zero state sent to `0`.
Here `|det Ψ| = √(‖det Ψ‖²)` and `‖Ψ‖_F²` is `frobNormSq`. -/
noncomputable def concurrence (Ψ : TwoSpinor) : ℝ :=
  if frobNormSq Ψ = 0 then 0
  else 2 * Real.sqrt (Complex.normSq (Matrix.det Ψ)) / frobNormSq Ψ

/-- The concurrence of every two-spinor state lies in the unit interval `[0, 1]`.
It vanishes on every product state `u ⊗ v`, and the singlet `ε` saturates `C(ε) = 1`. -/
theorem concurrence_unitInterval_product_singlet (Ψ : TwoSpinor) (u v : DualSpinor) :
    0 ≤ concurrence Ψ ∧ concurrence Ψ ≤ 1 ∧
      concurrence (prodState u v) = 0 ∧
      concurrence singlet = 1 := by
  have hbound : ∀ Φ : TwoSpinor, 4 * Complex.normSq (Matrix.det Φ) ≤ frobNormSq Φ ^ 2 :=
    fun Φ => (twoSpinor_concurrence_and_local_invariance 1 1 Φ u v).2.2
  have hprod : Matrix.det (prodState u v) = 0 :=
    (twoSpinor_concurrence_and_local_invariance 1 1 Ψ u v).2.1
  have hrange : ∀ Φ : TwoSpinor, 0 ≤ concurrence Φ ∧ concurrence Φ ≤ 1 := by
    intro Φ
    by_cases hf : frobNormSq Φ = 0
    · unfold concurrence
      simp [hf, zero_le_one]
    · have hfpos : 0 < frobNormSq Φ :=
        lt_of_le_of_ne
          (add_nonneg (add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
            (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _))
          (Ne.symm hf)
      unfold concurrence
      simp only [hf, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · positivity
      · rw [div_le_one₀ hfpos]
        have hsq :
            (2 * Real.sqrt (Complex.normSq (Matrix.det Φ))) ^ 2 ≤ frobNormSq Φ ^ 2 := by
          calc
            (2 * Real.sqrt (Complex.normSq (Matrix.det Φ))) ^ 2
                = 4 * (Real.sqrt (Complex.normSq (Matrix.det Φ))) ^ 2 := by ring
            _ = 4 * Complex.normSq (Matrix.det Φ) := by
                rw [Real.sq_sqrt (Complex.normSq_nonneg _)]
            _ ≤ frobNormSq Φ ^ 2 := hbound Φ
        have ha : 0 ≤ 2 * Real.sqrt (Complex.normSq (Matrix.det Φ)) := by positivity
        have hb : 0 ≤ frobNormSq Φ := hfpos.le
        have habs := (sq_le_sq).mp hsq
        simpa [abs_of_nonneg ha, abs_of_nonneg hb] using habs
  refine ⟨(hrange Ψ).1, (hrange Ψ).2, ?_, ?_⟩
  · by_cases hf : frobNormSq (prodState u v) = 0
    · simp [concurrence, hf]
    · simp [concurrence, hf, hprod, Complex.normSq_zero, Real.sqrt_zero, zero_div]
  · have hf : frobNormSq singlet ≠ 0 := by
      simp [frobNormSq, singlet]
    simp only [concurrence, hf, ↓reduceIte]
    have hdet : Complex.normSq (Matrix.det singlet) = 1 := by
      simp [singlet, Matrix.det_fin_two, Complex.normSq_one]
    have hfrob : frobNormSq singlet = 2 := by
      simp [frobNormSq, singlet]
      norm_num
    rw [hdet, hfrob, Real.sqrt_one]
    norm_num

/-- Hermitian Pauli directional matrix `σ · a = a₁ σ₁ + a₂ σ₂ + a₃ σ₃`. -/
def pauliDot (a₁ a₂ a₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(↑a₃ : ℂ), (↑a₁ : ℂ) - Complex.I * ↑a₂;
     (↑a₁ : ℂ) + Complex.I * ↑a₂, -(↑a₃ : ℂ)]

/-- Singlet spin correlation `E(â, b̂) = (1/2) tr(εᴴ (σ·â) ε (σ·b̂)ᵀ) = -(â · b̂)`
and exact CHSH Bell violation `2 √2 > 2`. -/
theorem singlet_correlation_and_chsh (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    (1 / 2 : ℂ) * Matrix.trace (singletᴴ * pauliDot a₁ a₂ a₃ * singlet * (pauliDot b₁ b₂ b₃)ᵀ) =
      ↑(-(a₁ * b₁ + a₂ * b₂ + a₃ * b₃)) ∧
    let s := (1 : ℝ) / Real.sqrt 2
    let E : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ :=
      fun a b => -(a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2)
    E (1, 0, 0) (-s, -s, 0) + E (1, 0, 0) (-s, s, 0) +
      E (0, 1, 0) (-s, -s, 0) - E (0, 1, 0) (-s, s, 0) = 2 * Real.sqrt 2 ∧
    (2 : ℝ) < 2 * Real.sqrt 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, singlet, pauliDot, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_fin_one, star_zero, star_one, star_neg]
    push_cast
    linear_combination ↑a₂ * ↑b₂ * Complex.I_sq
  · dsimp only
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hne]
    nlinarith [hsq]
  · have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by positivity)]
      norm_num
    linarith

/-! ### Momentum-space Weyl/Dirac Clifford-square factorization -/

/-- `4 × 4` Weyl-representation Dirac slash matrix `γ(p)` for four-momentum `p = (p₀, p₁, p₂, p₃)`:
top-right block is `p₀ I₂ + p · σ`, bottom-left block is `-p₀ I₂ + p · σ`. -/
def weylSlash (p₀ p₁ p₂ p₃ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, ↑p₀ + ↑p₃, ↑p₁ - Complex.I * ↑p₂;
     0, 0, ↑p₁ + Complex.I * ↑p₂, ↑p₀ - ↑p₃;
     -↑p₀ + ↑p₃, ↑p₁ - Complex.I * ↑p₂, 0, 0;
     ↑p₁ + Complex.I * ↑p₂, -↑p₀ - ↑p₃, 0, 0]

/-- Momentum-space Dirac factorization from the Clifford square:
1. `γ(p)² = Q31(p) I₄ = (-p₀² + p₁² + p₂² + p₃²) I₄`.
2. `(γ(p) - i m I₄)(γ(p) + i m I₄) = (Q31(p) + m²) I₄`, so every solution of `γ(p) Ψ = i m Ψ`
   lies on the mass shell `Q31(p) + m² = 0`.
3. At rest `p = (m, 0, 0, 0)` (`m ≠ 0`), `γ(m, 0, 0, 0) (u_L, u_R) = i m (u_L, u_R)` holds
   if and only if `u_R = i u_L`, matching the timelike rest-frame pair `(u, i u)` of
   `Spinor.lean`. -/
theorem weylSlash_dirac_factorization (p₀ p₁ p₂ p₃ m : ℝ) (uL uR : DualSpinor) :
    weylSlash p₀ p₁ p₂ p₃ * weylSlash p₀ p₁ p₂ p₃ =
      (↑(Q31 ![p₀, p₁, p₂, p₃]) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
    (weylSlash p₀ p₁ p₂ p₃ - (Complex.I * ↑m) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *
      (weylSlash p₀ p₁ p₂ p₃ + (Complex.I * ↑m) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) =
      (↑(Q31 ![p₀, p₁, p₂, p₃] + m ^ 2) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
    (m ≠ 0 →
      (weylSlash m 0 0 0 *ᵥ ![uL 0, uL 1, uR 0, uR 1] =
        (Complex.I * ↑m) • ![uL 0, uL 1, uR 0, uR 1] ↔
        uR = fun k => Complex.I * uL k)) := by
  have hsq : weylSlash p₀ p₁ p₂ p₃ * weylSlash p₀ p₁ p₂ p₃ =
      (↑(Q31 ![p₀, p₁, p₂, p₃]) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [Q31_expand]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [weylSlash, Matrix.mul_apply, Fin.sum_univ_four]
    all_goals ring_nf
    all_goals rw [Complex.I_sq]
    all_goals ring
  have hfac :
      (weylSlash p₀ p₁ p₂ p₃ - (Complex.I * ↑m) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *
        (weylSlash p₀ p₁ p₂ p₃ + (Complex.I * ↑m) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) =
        (↑(Q31 ![p₀, p₁, p₂, p₃] + m ^ 2) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    calc (weylSlash p₀ p₁ p₂ p₃ - (Complex.I * ↑m) • 1) *
            (weylSlash p₀ p₁ p₂ p₃ + (Complex.I * ↑m) • 1)
        = weylSlash p₀ p₁ p₂ p₃ * weylSlash p₀ p₁ p₂ p₃ -
            ((Complex.I * ↑m) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
            rw [sub_mul, mul_add, mul_add]
            simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, sq]
            abel
      _ = (↑(Q31 ![p₀, p₁, p₂, p₃]) : ℂ) • 1 - (-(↑m : ℂ) ^ 2) • 1 := by
            rw [hsq]
            have hIm : (Complex.I * ↑m) ^ 2 = -(↑m : ℂ) ^ 2 := by
              rw [mul_pow, Complex.I_sq]; ring
            rw [hIm]
      _ = (↑(Q31 ![p₀, p₁, p₂, p₃] + m ^ 2) : ℂ) • 1 := by
            rw [neg_smul, sub_neg_eq_add, ← add_smul]
            push_cast
            rfl
  refine ⟨hsq, hfac, ?_⟩
  intro hm
  have hmC : (↑m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  constructor
  · intro h
    have h0 : ↑m * uR 0 = Complex.I * ↑m * uL 0 := by
      simpa [weylSlash, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun h 0
    have h1 : ↑m * uR 1 = Complex.I * ↑m * uL 1 := by
      simpa [weylSlash, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun h 1
    ext k
    fin_cases k
    · exact mul_left_cancel₀ hmC <| by
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
        linear_combination h0
    · exact mul_left_cancel₀ hmC <| by
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
        linear_combination h1
  · intro h
    subst h
    ext k
    fin_cases k <;>
      simp [weylSlash, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    all_goals ring_nf
    all_goals rw [Complex.I_sq]
    all_goals ring

end DoubleSpacetimeTheory
