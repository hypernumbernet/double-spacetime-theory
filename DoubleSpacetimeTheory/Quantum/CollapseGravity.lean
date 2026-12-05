import DoubleSpacetimeTheory.Quantum.DiracGravity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Biased Wave-Function Collapse as Emergent Gravity:
# No-Signalling Obstructions, Force–Decoherence–Heating Bounds,
# Coherent Hamiltonian Limit, and Signed-Time DST Realizations

This module formalizes the mathematical analysis of the hypothesis that a spatial
or directional bias in wave-function collapse generates gravity, within the
algebraic architecture of Double Spacetime Theory (DST):

1. **No-signalling obstruction for Born-biased collapse vs. exact CPTP no-signalling**:
   - On the two-spinor singlet `ε / √2`, reweighting Alice's projective outcomes `s = ±1`
     along `â` by unequal positive bias weights `w₊ ≠ w₋` shifts Bob's reduced expectation
     along `b̂` from `0` to `-((w₊ - w₋) / (w₊ + w₋)) (â · b̂)`, enabling superluminal
     signalling.
   - By contrast, every completely positive trace-preserving (Kraus) channel `∑ K_rᴴ K_r = I₂`
     acting locally on particle 1 leaves particle 2's reduced statistics identically invariant.

2. **Exact operator algebra of spatial-collapse Lindblad dissipators**:
   - For arbitrary complex smooth jump functions `L_g = g(x̂)`:
     * `D_g†(x̂) = 0` (zero anomalous position drift).
     * `D_g†(p̂) = ℏ Im(g*(x̂) g'(x̂))` (emergent force from phase current alone).
     * In particular, every Hermitian/real spatial-localization dissipator (`g` real, even with
       an arbitrary spatially varying collapse rate `Γ(x)`) produces **identically zero force**.
     * `D_g†(p̂²) = {F_g(x̂), p̂} + ℏ² |g'(x̂)|²` (exact classical work plus momentum diffusion).
   - **Universal force–decoherence–heating bound**: for any finite family `{g_k}`,
     `F_diss² ≤ Γ_tot · D_p`, yielding the heating floor `D_p / (2m) ≥ F_diss² / (2m Γ_tot)`,
     saturated iff `g_k' = i κ g_k` (pure phase bias), and realized with bias `ε ∈ [-1, 1]`
     by asymmetric recoil channels `L_± = √γ_± exp(±i φ(x̂))`.

3. **Exact coherent gravity limit, interferometric decoherence, and Compton-rate WEP**:
   - For the optimal phase-biased channel `L = √Γ exp(-i V(x̂) / (ℏ Γ))`, off-diagonal
     coherences decay at rate `2 Γ sin²(ΔV / (2 ℏ Γ)) ≤ (ΔV)² / (2 ℏ² Γ)` while accumulating
     coherent phase at rate `Γ sin(ΔV / (ℏ Γ)) = ΔV / ℏ + O((ΔV)³ / (ℏ³ Γ²))`.
   - Over flight time `T` with gravitational phase `Θ = ΔV · T / ℏ`, the decoherence exponent
     is bounded by `Θ² / (2 Γ T)`, converging smoothly to unitary gravity as `Γ → ∞`.
   - Under DST's Compton step rate `Γ(m) = λ m c² / ℏ` and geometric DST phase
     `φ(x) = (1 - Ω(x)⁴) / (4 λ)`, both `m` and `ℏ` cancel from the acceleration
     `a = -Ω³ c² Ω' = -∂Φ_eff` (exact WEP and exact signed-time sign reversal),
     while the heating power per particle `ℏ a² / (2 λ c²)` is mass-independent.

4. **Exponentially tilted spatial collapse on a spreading Gaussian wavepacket**:
   - Tilting `ρ(x)` by `exp(α x)` shifts the mean by `Δx = α σ(t)²` and, via the free
     spreading phase chirp `γ(t) = ℏ² t / (4 m σ₀² σ(t)²)`, shifts mean momentum by
     `Δp = α ℏ² t / (4 m σ₀²)` (cancelling `σ(t)²` identically), giving
     `a_tilt = Var(v₀) α = (ℏ² / (4 m² σ₀²)) α`.
   - This violates WEP for fixed width `σ₀`, and restores WEP iff `σ₀ ∝ ℏ / (m c)`.

5. **Signed-time DST dwell-weight law & Dirac velocity-collapse Kraus = Lorentz boost**:
   - On every rest-frame Dirac spinor `Ψ_rest(u) = (u, i u)`, the signed-time velocity
     operator `v̂^k = c Ω² α^k` has equal chiral-branch probabilities `(1/2, 1/2)`, zero mean,
     and universal mass- and spin-independent variance `Var(v̂^k) = c² Ω⁴`.
   - Combining `Var(v̂^k) = c² Ω⁴` with the inverse proper-clock dwell weight `w(x) = |Ω(x)|⁻¹`
     (the unique detailed-balance stationary weight of a uniform proper-time collapse rate
     `Γ_t(x) = Γ_τ |Ω(x)|`) recovers the exact DST acceleration
     `(c² Ω⁴) ∂_x ln(|Ω|⁻¹) = -Ω³ c² Ω'` across every positive- and negative-time layer.
   - The Hermitian velocity-branch Kraus operator `K_z(α) = cosh(α/2) I₄ + sinh(α/2) α³`
     coincides identically with the usual-sector Lorentz boost `S(V_z(α))`, preserves the
     mass bilinear `Ψ̄ Ψ`, produces velocity `-c Ω² tanh α` independent of `m` and `u`, and
     under proper-time rapidity bias `dα/dτ = c Ω'` reproduces `a^3 = -Ω³ c² Ω'`.
-/

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

open Complex Matrix Real BigOperators

namespace DoubleSpacetimeTheory

/-! ### 1. No-Signalling Obstruction for Born-Biased Collapse vs. Exact CPTP No-Signalling -/

/-- Orthogonal spin projector `P_s(â) = (1/2)(I₂ + s (â · σ))` on `ℂ²` (`s = ±1`). -/
noncomputable def spinProj (s a₁ a₂ a₃ : ℝ) : TwoSpinor :=
  ((1 / 2 : ℝ) : ℂ) • ((1 : TwoSpinor) + (s : ℂ) • pauliDot a₁ a₂ a₃)

/-- On the two-spinor singlet `ε` (norm² = 2), Alice's projective outcome `s = ±1` along unit
axis `â` carries equal unnormalized Born weight `1` (normalized `1/2`) and leaves Bob with
unnormalized spin expectation `-s (â · b̂)` along `b̂`. -/
lemma singlet_conditional_outcome_weights (s a₁ a₂ a₃ b₁ b₂ b₃ : ℝ)
    (hs : s ^ 2 = 1) (ha : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 = 1) :
    Matrix.trace ((spinProj s a₁ a₂ a₃ * singlet)ᴴ * (spinProj s a₁ a₂ a₃ * singlet)) = 1 ∧
    Matrix.trace ((spinProj s a₁ a₂ a₃ * singlet)ᴴ * (spinProj s a₁ a₂ a₃ * singlet) *
      (pauliDot b₁ b₂ b₃)ᵀ) = ↑(-(s * (a₁ * b₁ + a₂ * b₂ + a₃ * b₃))) := by
  have hP_herm : (spinProj s a₁ a₂ a₃)ᴴ = spinProj s a₁ a₂ a₃ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spinProj, pauliDot, Matrix.conjTranspose_apply, sub_eq_add_neg] <;>
      ring
  have hP_idem : spinProj s a₁ a₂ a₃ * spinProj s a₁ a₂ a₃ = spinProj s a₁ a₂ a₃ := by
    have hha : ((a₁ : ℂ) ^ 2 + (a₂ : ℂ) ^ 2 + (a₃ : ℂ) ^ 2) = 1 := by exact_mod_cast ha
    have hhs : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spinProj, pauliDot, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (1 / 4 : ℂ) * (s : ℂ) ^ 2 * hha + (1 / 4 : ℂ) * hhs
        - (1 / 4 : ℂ) * (s : ℂ) ^ 2 * (a₂ : ℂ) ^ 2 * Complex.I_sq
    · ring
    · ring
    · linear_combination (1 / 4 : ℂ) * (s : ℂ) ^ 2 * hha + (1 / 4 : ℂ) * hhs
        - (1 / 4 : ℂ) * (s : ℂ) ^ 2 * (a₂ : ℂ) ^ 2 * Complex.I_sq
  have hred : (spinProj s a₁ a₂ a₃ * singlet)ᴴ * (spinProj s a₁ a₂ a₃ * singlet) =
      singletᴴ * spinProj s a₁ a₂ a₃ * singlet := by
    calc (spinProj s a₁ a₂ a₃ * singlet)ᴴ * (spinProj s a₁ a₂ a₃ * singlet)
        = singletᴴ * ((spinProj s a₁ a₂ a₃)ᴴ * spinProj s a₁ a₂ a₃) * singlet := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = singletᴴ * spinProj s a₁ a₂ a₃ * singlet := by rw [hP_herm, hP_idem]
  rw [hred]
  constructor
  · simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, singlet, spinProj, pauliDot]
    ring
  · simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, singlet, spinProj, pauliDot]
    linear_combination (s : ℂ) * (a₂ : ℂ) * (b₂ : ℂ) * Complex.I_sq

/-- **No-Signalling Obstruction for Born-Biased Collapse**:
If Alice's projective collapse along unit axis `â` on the singlet reweights the two equal
Born probabilities `(1/2, 1/2)` by positive bias weights `(w₊, w₋)`, Bob's post-collapse
spin expectation along `b̂` becomes `-((w₊ - w₋) / (w₊ + w₋)) (â · b̂)`.
Whenever `w₊ ≠ w₋`, Bob's reduced expectation depends on Alice's measurement axis `â`
(taking opposite nonzero values for `â = b̂` vs. `â = -b̂`), violating no-signalling;
no-signalling holds for all axes iff `w₊ = w₋`. -/
theorem biased_singlet_collapse_signalling {wPlus wMinus : ℝ}
    (hwP : 0 < wPlus) (hwM : 0 < wMinus)
    (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) (ha : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 = 1) :
    let ePlus := Matrix.trace ((spinProj 1 a₁ a₂ a₃ * singlet)ᴴ *
      (spinProj 1 a₁ a₂ a₃ * singlet) * (pauliDot b₁ b₂ b₃)ᵀ)
    let eMinus := Matrix.trace ((spinProj (-1) a₁ a₂ a₃ * singlet)ᴴ *
      (spinProj (-1) a₁ a₂ a₃ * singlet) * (pauliDot b₁ b₂ b₃)ᵀ)
    let biasedExp : ℂ := ((wPlus : ℂ) * ePlus + (wMinus : ℂ) * eMinus) /
      ((wPlus : ℂ) + (wMinus : ℂ))
    biasedExp = ↑(-((wPlus - wMinus) / (wPlus + wMinus)) *
      (a₁ * b₁ + a₂ * b₂ + a₃ * b₃)) ∧
    (wPlus ≠ wMinus → a₁ * b₁ + a₂ * b₂ + a₃ * b₃ ≠ 0 → biasedExp ≠ 0) := by
  have hp := (singlet_conditional_outcome_weights 1 a₁ a₂ a₃ b₁ b₂ b₃ (by norm_num) ha).2
  have hm := (singlet_conditional_outcome_weights (-1) a₁ a₂ a₃ b₁ b₂ b₃ (by norm_num) ha).2
  dsimp only
  rw [hp, hm]
  have hdenR : wPlus + wMinus ≠ 0 := by linarith
  have hdenC : (wPlus : ℂ) + (wMinus : ℂ) ≠ 0 := by exact_mod_cast hdenR
  have hval : ((wPlus : ℂ) * ↑(-(1 * (a₁ * b₁ + a₂ * b₂ + a₃ * b₃))) +
      (wMinus : ℂ) * ↑(-(-1 * (a₁ * b₁ + a₂ * b₂ + a₃ * b₃)))) /
      ((wPlus : ℂ) + (wMinus : ℂ)) =
      ↑(-((wPlus - wMinus) / (wPlus + wMinus)) * (a₁ * b₁ + a₂ * b₂ + a₃ * b₃)) := by
    push_cast
    field_simp [hdenC]
    ring
  refine ⟨hval, ?_⟩
  intro hne hdot
  rw [hval]
  intro h0
  have h0R : -((wPlus - wMinus) / (wPlus + wMinus)) * (a₁ * b₁ + a₂ * b₂ + a₃ * b₃) = 0 := by
    exact_mod_cast h0
  rcases mul_eq_zero.mp h0R with hfrac | hdot0
  · have hsub : wPlus - wMinus = 0 := by
      have h1 : (wPlus - wMinus) / (wPlus + wMinus) = 0 := by linarith
      exact (div_eq_zero_iff.mp h1).resolve_right hdenR
    exact hne (sub_eq_zero.mp hsub)
  · exact hdot hdot0

/-- **Exact CPTP No-Signalling Theorem**:
Any finite local completely positive trace-preserving (Kraus) channel `{K_r}` on particle 1
obeying `∑_r K_rᴴ K_r = I₂` leaves particle 2's expectation value of every observable `B`
identically unchanged on every two-spinor state `Ψ ∈ ℂ² ⊗ ℂ²`. -/
theorem cptp_channel_exact_no_signalling {n : ℕ} (K : Fin n → TwoSpinor)
    (hCPTP : ∑ r : Fin n, (K r)ᴴ * K r = (1 : TwoSpinor))
    (Ψ B : TwoSpinor) :
    ∑ r : Fin n, Matrix.trace ((K r * Ψ)ᴴ * (K r * Ψ) * Bᵀ) =
      Matrix.trace (Ψᴴ * Ψ * Bᵀ) := by
  have hterm : ∀ r : Fin n,
      (K r * Ψ)ᴴ * (K r * Ψ) * Bᵀ = Ψᴴ * ((K r)ᴴ * K r) * (Ψ * Bᵀ) := by
    intro r
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp_rw [hterm]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, hCPTP, Matrix.mul_one, Matrix.mul_assoc]

/-! ### 2. Operator Algebra of Spatial-Collapse Lindblad Dissipators -/

/-- Position multiplication operator `(x̂ ψ)(x) = x ψ(x)` on `ℝ → ℂ`. -/
def posOp (ψ : ℝ → ℂ) (x : ℝ) : ℂ := (x : ℂ) * ψ x

/-- Canonical momentum operator `(p̂ ψ)(x) = -i ℏ ψ'(x)` on `ℝ → ℂ`. -/
noncomputable def momOp (ℏ : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(Complex.I * (ℏ : ℂ)) * deriv ψ x

/-- Multiplication operator `(g ψ)(x) = g(x) ψ(x)`. -/
def mulOp (g ψ : ℝ → ℂ) (x : ℝ) : ℂ := g x * ψ x

/-- Heisenberg-picture Lindblad adjoint dissipator for a spatial jump operator `L_g = g(x̂)`:
`D_g†(A) ψ = g* A(g ψ) - (1/2) |g|² A(ψ) - (1/2) A(|g|² ψ)`. -/
noncomputable def lindbladAdj (g : ℝ → ℂ) (A : (ℝ → ℂ) → (ℝ → ℂ)) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  star (g x) * A (mulOp g ψ) x -
    (1 / 2 : ℂ) * (star (g x) * g x) * A ψ x -
    (1 / 2 : ℂ) * A (fun y => star (g y) * g y * ψ y) x

/-- Helper: real-derivative of `y ↦ star (g y)` is `star g'`. -/
private lemma hasDerivAt_star_complex {g : ℝ → ℂ} {g' : ℂ} {x : ℝ}
    (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => star (g y)) (star g') x := by
  simpa [Function.comp_def, Complex.conjCLE_apply] using
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hg

/-- **Zero Position Drift**: every spatial-collapse Lindblad dissipator `L_g = g(x̂)` produces
identically zero position drift `D_g†(x̂) = 0`. -/
theorem lindblad_posOp_zero (g ψ : ℝ → ℂ) (x : ℝ) :
    lindbladAdj g posOp ψ x = 0 := by
  simp [lindbladAdj, posOp, mulOp]
  ring

/-- **Exact Emergent Force Formula**: for any differentiable complex jump function `g(x)` and
wavefunction `ψ(x)`, the Heisenberg momentum rate is purely multiplicative:
`D_g†(p̂) ψ(x) = ℏ Im(g*(x) g'(x)) ψ(x)`. -/
theorem lindblad_momOp_force {ℏ : ℝ} {g ψ : ℝ → ℂ} {g' ψ' : ℂ} {x : ℝ}
    (hg : HasDerivAt g g' x) (hψ : HasDerivAt ψ ψ' x) :
    lindbladAdj g (momOp ℏ) ψ x = ↑(ℏ * (star (g x) * g').im) * ψ x := by
  have hg_star : HasDerivAt (fun y => star (g y)) (star g') x := hasDerivAt_star_complex hg
  have hd_gψ : HasDerivAt (mulOp g ψ) (g' * ψ x + g x * ψ') x := hg.mul hψ
  have hd_norm : HasDerivAt (fun y => star (g y) * g y)
      (star g' * g x + star (g x) * g') x := hg_star.mul hg
  have hd_normψ : HasDerivAt (fun y => star (g y) * g y * ψ y)
      ((star g' * g x + star (g x) * g') * ψ x + (star (g x) * g x) * ψ') x :=
    hd_norm.mul hψ
  unfold lindbladAdj momOp
  rw [hd_gψ.deriv, hψ.deriv, hd_normψ.deriv]
  have him : (↑(star (g x) * g').im : ℂ) =
      (star (g x) * g' - star (star (g x) * g')) / (2 * Complex.I) := by
    have h := Complex.sub_conj (star (g x) * g')
    have h2 : star (g x) * g' - (starRingEnd ℂ) (star (g x) * g') =
        2 * ↑(star (g x) * g').im * Complex.I := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using h
    rw [show star (star (g x) * g') = (starRingEnd ℂ) (star (g x) * g') from rfl, h2]
    field_simp [Complex.I_ne_zero]
  have hstar_prod : star (star (g x) * g') = star g' * g x := by
    simp [mul_comm]
  rw [Complex.ofReal_mul, him, hstar_prod]
  field_simp [Complex.I_ne_zero]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Zero-Force Theorem for Purely Real/Hermitian Spatial Collapse**:
If `g(x) = r(x)` is real-valued (Hermitian `L_g = L_g†`), including any purely spatial
localization collapse with an arbitrary spatially varying collapse rate `Γ(x) = ∑ r_k(x)²`,
the emergent force vanishes identically: `D_g†(p̂) = 0`. -/
theorem hermitian_spatial_collapse_zero_force {ℏ : ℝ} {r : ℝ → ℝ} {r' : ℝ}
    {ψ : ℝ → ℂ} {ψ' : ℂ} {x : ℝ}
    (hr : HasDerivAt r r' x) (hψ : HasDerivAt ψ ψ' x) :
    lindbladAdj (fun y => (r y : ℂ)) (momOp ℏ) ψ x = 0 := by
  have hg : HasDerivAt (fun y => (r y : ℂ)) (r' : ℂ) x := hr.ofReal_comp
  rw [lindblad_momOp_force hg hψ]
  have him0 : (star (r x : ℂ) * (r' : ℂ)).im = 0 := by
    simp
  rw [him0]
  simp

/-- **Exact Work-Plus-Heating Identity for `p̂²`**:
For twice-differentiable complex jump function `g` and wavefunction `ψ`, letting
`F_g(y) = ℏ Im(g*(y) g'(y))` be the emergent collapse-bias force:
`D_g†(p̂²) ψ(x) = (F_g(x̂) p̂ + p̂ F_g(x̂)) ψ(x) + ℏ² |g'(x)|² ψ(x)`.
Thus the dissipator automatically supplies the exact classical work anticommutator `{F_g, p̂}`
plus the strictly nonnegative momentum-diffusion (heating) term `D_p(x) = ℏ² |g'(x)|²`. -/
theorem lindblad_momOp_sq_work_plus_heating {ℏ : ℝ} {g g' ψ ψ' : ℝ → ℂ} {g'' ψ'' : ℂ} {x : ℝ}
    (hg : ∀ y, HasDerivAt g (g' y) y) (hg' : HasDerivAt g' g'' x)
    (hψ : ∀ y, HasDerivAt ψ (ψ' y) y) (hψ' : HasDerivAt ψ' ψ'' x) :
    let Fg : ℝ → ℂ := fun y => ↑(ℏ * (star (g y) * g' y).im)
    lindbladAdj g (fun φ => momOp ℏ (momOp ℏ φ)) ψ x =
      (Fg x * momOp ℏ ψ x + momOp ℏ (fun y => Fg y * ψ y) x) +
      ↑(ℏ ^ 2 * Complex.normSq (g' x)) * ψ x := by
  intro Fg
  -- Step 1: First-order derivative functions
  have hderiv_ψ : deriv ψ = ψ' := funext fun y => (hψ y).deriv
  have hd_gψ : ∀ y, HasDerivAt (mulOp g ψ) (g' y * ψ y + g y * ψ' y) y :=
    fun y => (hg y).mul (hψ y)
  have hderiv_gψ : deriv (mulOp g ψ) = fun y => g' y * ψ y + g y * ψ' y :=
    funext fun y => (hd_gψ y).deriv
  have hd_gstar : ∀ y, HasDerivAt (fun z => star (g z)) (star (g' y)) y :=
    fun y => hasDerivAt_star_complex (hg y)
  have hd_normψ : ∀ y, HasDerivAt (fun z => star (g z) * g z * ψ z)
      ((star (g' y) * g y + star (g y) * g' y) * ψ y + (star (g y) * g y) * ψ' y) y :=
    fun y => ((hd_gstar y).mul (hg y)).mul (hψ y)
  have hderiv_normψ : deriv (fun z => star (g z) * g z * ψ z) =
      fun y => (star (g' y) * g y + star (g y) * g' y) * ψ y + (star (g y) * g y) * ψ' y :=
    funext fun y => (hd_normψ y).deriv
  -- Step 2: Second derivatives at `x`
  have hd2_ψ : HasDerivAt (momOp ℏ ψ) (-(Complex.I * ↑ℏ) * ψ'') x := by
    have heq : momOp ℏ ψ = fun y => -(Complex.I * ↑ℏ) * ψ' y := by
      ext y; unfold momOp; rw [hderiv_ψ]
    rw [heq]
    exact hψ'.const_mul _
  have hd2_gψ : HasDerivAt (momOp ℏ (mulOp g ψ))
      (-(Complex.I * ↑ℏ) * (g'' * ψ x + 2 * g' x * ψ' x + g x * ψ'')) x := by
    have heq : momOp ℏ (mulOp g ψ) = fun y => -(Complex.I * ↑ℏ) * (g' y * ψ y + g y * ψ' y) := by
      ext y; unfold momOp; rw [hderiv_gψ]
    rw [heq]
    have h1 := ((hg'.mul (hψ x)).add ((hg x).mul hψ')).const_mul (-(Complex.I * ↑ℏ))
    convert h1 using 1
    ring
  have hd_g'star : HasDerivAt (fun y => star (g' y)) (star g'') x :=
    hasDerivAt_star_complex hg'
  have hd2_normψ : HasDerivAt (momOp ℏ (fun z => star (g z) * g z * ψ z))
      (-(Complex.I * ↑ℏ) *
        ((star g'' * g x + 2 * star (g' x) * g' x + star (g x) * g'') * ψ x +
          2 * (star (g' x) * g x + star (g x) * g' x) * ψ' x +
          (star (g x) * g x) * ψ'')) x := by
    have heq : momOp ℏ (fun z => star (g z) * g z * ψ z) =
        fun y => -(Complex.I * ↑ℏ) *
          ((star (g' y) * g y + star (g y) * g' y) * ψ y + (star (g y) * g y) * ψ' y) := by
      ext y; unfold momOp; rw [hderiv_normψ]
    rw [heq]
    have ha := (hd_g'star.mul (hg x)).add ((hd_gstar x).mul hg')
    have hb := ha.mul (hψ x)
    have hc := ((hd_gstar x).mul (hg x)).mul hψ'
    have hsum := (hb.add hc).const_mul (-(Complex.I * ↑ℏ))
    convert hsum using 1
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  -- Step 3: Derivative of `Fg(y) = -(I * (ℏ / 2)) * (g*(y) g'(y) - g'*(y) g(y))`
  have hFg_eq : ∀ y, Fg y = -(Complex.I * (↑ℏ / 2)) * (star (g y) * g' y - star (g' y) * g y) := by
    intro y
    dsimp only [Fg]
    have hsub := Complex.sub_conj (star (g y) * g' y)
    have h2 : star (g y) * g' y - star (g' y) * g y =
        2 * ↑(star (g y) * g' y).im * Complex.I := by
      have hconj : (starRingEnd ℂ) (star (g y) * g' y) = star (g' y) * g y := by
        simp [mul_comm]
      rw [← hconj]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hsub
    rw [h2, Complex.ofReal_mul]
    linear_combination ↑ℏ * ↑(star (g y) * g' y).im * Complex.I_sq
  have hd_Fg : HasDerivAt Fg
      (-(Complex.I * (↑ℏ / 2)) * (star (g x) * g'' - star g'' * g x)) x := by
    have heq : Fg = fun y => -(Complex.I * (↑ℏ / 2)) * (star (g y) * g' y - star (g' y) * g y) :=
      funext hFg_eq
    rw [heq]
    have h1 := (((hd_gstar x).mul hg').sub (hd_g'star.mul (hg x))).const_mul (-(Complex.I * (↑ℏ / 2)))
    convert h1 using 1
    ring
  have hd_Fgψ : HasDerivAt (fun y => Fg y * ψ y)
      ((-(Complex.I * (↑ℏ / 2)) * (star (g x) * g'' - star g'' * g x)) * ψ x +
        Fg x * ψ' x) x := hd_Fg.mul (hψ x)
  -- Step 4: Assemble both sides and verify algebraic identity
  have hnormSq : (↑(Complex.normSq (g' x)) : ℂ) = star (g' x) * g' x := by
    rw [Complex.normSq_eq_conj_mul_self]
    simp
  have hL1 : momOp ℏ (momOp ℏ (mulOp g ψ)) x =
      -(Complex.I * ↑ℏ) * (-(Complex.I * ↑ℏ) * (g'' * ψ x + 2 * g' x * ψ' x + g x * ψ'')) := by
    change -(Complex.I * ↑ℏ) * deriv (momOp ℏ (mulOp g ψ)) x = _
    rw [hd2_gψ.deriv]
  have hL2 : momOp ℏ (momOp ℏ ψ) x = -(Complex.I * ↑ℏ) * (-(Complex.I * ↑ℏ) * ψ'') := by
    change -(Complex.I * ↑ℏ) * deriv (momOp ℏ ψ) x = _
    rw [hd2_ψ.deriv]
  have hL3 : momOp ℏ (momOp ℏ (fun z => star (g z) * g z * ψ z)) x =
      -(Complex.I * ↑ℏ) * (-(Complex.I * ↑ℏ) *
        ((star g'' * g x + 2 * star (g' x) * g' x + star (g x) * g'') * ψ x +
          2 * (star (g' x) * g x + star (g x) * g' x) * ψ' x +
          (star (g x) * g x) * ψ'')) := by
    change -(Complex.I * ↑ℏ) * deriv (momOp ℏ (fun z => star (g z) * g z * ψ z)) x = _
    rw [hd2_normψ.deriv]
  have hR1 : momOp ℏ ψ x = -(Complex.I * ↑ℏ) * ψ' x := by
    unfold momOp; rw [hderiv_ψ]
  have hR2 : momOp ℏ (fun y => Fg y * ψ y) x =
      -(Complex.I * ↑ℏ) * ((-(Complex.I * (↑ℏ / 2)) * (star (g x) * g'' - star g'' * g x)) * ψ x +
        Fg x * ψ' x) := by
    unfold momOp; rw [hd_Fgψ.deriv]
  dsimp only [lindbladAdj]
  rw [hL1, hL2, hL3, hR1, hR2, hFg_eq x, Complex.ofReal_mul, Complex.ofReal_pow, hnormSq]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Universal Force–Decoherence–Heating Inequality**:
For any finite family of spatial collapse channels `g_k` (`k : Fin n`) with total collapse
rate `Γ_tot = ∑_k |g_k|²`, emergent force `F_diss = ℏ ∑_k Im(g_k* g_k')`, and momentum
diffusion coefficient `D_p = ℏ² ∑_k |g_k'|²`:
1. `F_diss² ≤ Γ_tot · D_p` (exact Cauchy–Schwarz trade-off).
2. For `m > 0` and `Γ_tot > 0`, the heating power satisfies `D_p / (2 m) ≥ F_diss² / (2 m Γ_tot)`.
3. Equality `F_diss² = Γ_tot · D_p` holds identically for pure phase-gradient bias `g_k' = i κ g_k`. -/
theorem force_decoherence_heating_bound {n : ℕ} (ℏ : ℝ) (g g' : Fin n → ℂ) :
    let Γ_tot : ℝ := ∑ k : Fin n, Complex.normSq (g k)
    let F_diss : ℝ := ℏ * ∑ k : Fin n, (star (g k) * g' k).im
    let D_p : ℝ := ℏ ^ 2 * ∑ k : Fin n, Complex.normSq (g' k)
    F_diss ^ 2 ≤ Γ_tot * D_p ∧
    (∀ m : ℝ, 0 < m → 0 < Γ_tot → F_diss ^ 2 / (2 * m * Γ_tot) ≤ D_p / (2 * m)) ∧
    (∀ κ : ℝ, (∀ k, g' k = Complex.I * (κ : ℂ) * g k) →
      F_diss = ℏ * κ * Γ_tot ∧ D_p = ℏ ^ 2 * κ ^ 2 * Γ_tot ∧ F_diss ^ 2 = Γ_tot * D_p) := by
  dsimp only
  set Γ_tot : ℝ := ∑ k : Fin n, Complex.normSq (g k)
  set S_im : ℝ := ∑ k : Fin n, (star (g k) * g' k).im
  set S_dp : ℝ := ∑ k : Fin n, Complex.normSq (g' k)
  have hpt : ∀ k : Fin n,
      |(star (g k) * g' k).im| ≤ √(Complex.normSq (g k)) * √(Complex.normSq (g' k)) := by
    intro k
    have hprod : Complex.normSq (star (g k) * g' k) =
        Complex.normSq (g k) * Complex.normSq (g' k) := by
      rw [map_mul, show star (g k) = (starRingEnd ℂ) (g k) from rfl, Complex.normSq_conj]
    have him_sq : ((star (g k) * g' k).im) ^ 2 ≤
        Complex.normSq (g k) * Complex.normSq (g' k) := by
      rw [← hprod, Complex.normSq_apply]
      nlinarith [sq_nonneg (star (g k) * g' k).re]
    have hsqrt_prod : (√(Complex.normSq (g k)) * √(Complex.normSq (g' k))) ^ 2 =
        Complex.normSq (g k) * Complex.normSq (g' k) := by
      rw [mul_pow, Real.sq_sqrt (Complex.normSq_nonneg _), Real.sq_sqrt (Complex.normSq_nonneg _)]
    have hrhs_nn : 0 ≤ √(Complex.normSq (g k)) * √(Complex.normSq (g' k)) := by positivity
    nlinarith [sq_abs ((star (g k) * g' k).im)]
  have hsum_abs : |S_im| ≤ ∑ k : Fin n, √(Complex.normSq (g k)) * √(Complex.normSq (g' k)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hpt k)
  have hcs : (∑ k : Fin n, √(Complex.normSq (g k)) * √(Complex.normSq (g' k))) ^ 2 ≤
      (∑ k : Fin n, (√(Complex.normSq (g k))) ^ 2) *
      (∑ k : Fin n, (√(Complex.normSq (g' k))) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k => √(Complex.normSq (g k))) (fun k => √(Complex.normSq (g' k)))
  have hsq1 : ∑ k : Fin n, (√(Complex.normSq (g k))) ^ 2 = Γ_tot :=
    Finset.sum_congr rfl fun k _ => Real.sq_sqrt (Complex.normSq_nonneg _)
  have hsq2 : ∑ k : Fin n, (√(Complex.normSq (g' k))) ^ 2 = S_dp :=
    Finset.sum_congr rfl fun k _ => Real.sq_sqrt (Complex.normSq_nonneg _)
  rw [hsq1, hsq2] at hcs
  have hS_sq : S_im ^ 2 ≤ Γ_tot * S_dp := by
    have hnn : 0 ≤ |S_im| := abs_nonneg _
    have h1 : |S_im| ^ 2 ≤ (∑ k : Fin n, √(Complex.normSq (g k)) * √(Complex.normSq (g' k))) ^ 2 :=
      pow_le_pow_left₀ hnn hsum_abs 2
    rw [sq_abs] at h1
    exact h1.trans hcs
  have hmain : (ℏ * S_im) ^ 2 ≤ Γ_tot * (ℏ ^ 2 * S_dp) := by
    have h1 : (ℏ * S_im) ^ 2 = ℏ ^ 2 * S_im ^ 2 := by ring
    have h2 : Γ_tot * (ℏ ^ 2 * S_dp) = ℏ ^ 2 * (Γ_tot * S_dp) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hS_sq (sq_nonneg ℏ)
  refine ⟨hmain, ?_, ?_⟩
  · intro m hm hΓ
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · intro κ hκ
    have hF : S_im = κ * Γ_tot := by
      dsimp only [S_im, Γ_tot]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hκ k]
      have hmul : star (g k) * (Complex.I * ↑κ * g k) =
          Complex.I * ↑(κ * Complex.normSq (g k)) := by
        have hns : (↑(Complex.normSq (g k)) : ℂ) = star (g k) * g k := by
          rw [Complex.normSq_eq_conj_mul_self]; simp
        rw [Complex.ofReal_mul, hns]; ring
      rw [hmul]
      simp
    have hD : S_dp = κ ^ 2 * Γ_tot := by
      dsimp only [S_dp, Γ_tot]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hκ k, map_mul, map_mul, Complex.normSq_I, Complex.normSq_ofReal]
      ring
    refine ⟨by rw [hF]; ring, by rw [hD]; ring, ?_⟩
    rw [hF, hD]; ring

/-- **Asymmetric Two-Channel Recoil Realization**:
For opposite phase-recoil channels `L_± = √γ_± exp(±i φ(x̂))` (`γ_± ≥ 0`, `Γ = γ_+ + γ_- > 0`,
bias `ε = (γ_+ - γ_-) / Γ ∈ [-1, 1]`):
- `F_diss = ε Γ ℏ φ'`,
- `D_p = Γ ℏ² (φ')²`,
- and when `ε ≠ 0`, `D_p = F_diss² / (ε² Γ) ≥ F_diss² / Γ`, minimized at maximal bias `|ε| = 1`. -/
theorem asymmetric_recoil_collapse_channel {γPlus γMinus ℏ φ φ' : ℝ}
    (hP : 0 ≤ γPlus) (hM : 0 ≤ γMinus) (hΓ : 0 < γPlus + γMinus) :
    let Γ : ℝ := γPlus + γMinus
    let ε : ℝ := (γPlus - γMinus) / Γ
    let g : Fin 2 → ℂ := ![↑(√γPlus) * Complex.exp (Complex.I * ↑φ),
                           ↑(√γMinus) * Complex.exp (-(Complex.I * ↑φ))]
    let g' : Fin 2 → ℂ := ![Complex.I * ↑φ' * g 0, -(Complex.I * ↑φ') * g 1]
    (∑ k : Fin 2, Complex.normSq (g k)) = Γ ∧
    (ℏ * ∑ k : Fin 2, (star (g k) * g' k).im) = ε * Γ * ℏ * φ' ∧
    (ℏ ^ 2 * ∑ k : Fin 2, Complex.normSq (g' k)) = Γ * ℏ ^ 2 * φ' ^ 2 ∧
    |ε| ≤ 1 ∧
    (ε ≠ 0 → Γ * ℏ ^ 2 * φ' ^ 2 = (ε * Γ * ℏ * φ') ^ 2 / (ε ^ 2 * Γ)) := by
  dsimp only
  have hexp1 : Complex.normSq (Complex.exp (Complex.I * ↑φ)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]; simp
  have hexp2 : Complex.normSq (Complex.exp (-(Complex.I * ↑φ))) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]; simp
  have hns0 : Complex.normSq (↑(√γPlus) * Complex.exp (Complex.I * ↑φ)) = γPlus := by
    rw [map_mul, Complex.normSq_ofReal, hexp1, mul_one, ← sq, Real.sq_sqrt hP]
  have hns1 : Complex.normSq (↑(√γMinus) * Complex.exp (-(Complex.I * ↑φ))) = γMinus := by
    rw [map_mul, Complex.normSq_ofReal, hexp2, mul_one, ← sq, Real.sq_sqrt hM]
  have hΓeq : (∑ k : Fin 2, Complex.normSq (![↑(√γPlus) * Complex.exp (Complex.I * ↑φ),
      ↑(√γMinus) * Complex.exp (-(Complex.I * ↑φ))] k)) = γPlus + γMinus := by
    simp [Fin.sum_univ_two, hns0, hns1]
  have him0 : (star (↑(√γPlus) * Complex.exp (Complex.I * ↑φ)) *
      (Complex.I * ↑φ' * (↑(√γPlus) * Complex.exp (Complex.I * ↑φ)))).im = φ' * γPlus := by
    set z : ℂ := ↑(√γPlus) * Complex.exp (Complex.I * ↑φ)
    have hmul : star z * (Complex.I * ↑φ' * z) = Complex.I * ↑(φ' * γPlus) := by
      have hns : star z * z = (↑γPlus : ℂ) := by
        rw [← hns0, Complex.normSq_eq_conj_mul_self]; simp
      rw [Complex.ofReal_mul, ← hns]; ring
    rw [hmul]; simp
  have him1 : (star (↑(√γMinus) * Complex.exp (-(Complex.I * ↑φ))) *
      (-(Complex.I * ↑φ') * (↑(√γMinus) * Complex.exp (-(Complex.I * ↑φ))))).im =
      -(φ' * γMinus) := by
    set z : ℂ := ↑(√γMinus) * Complex.exp (-(Complex.I * ↑φ))
    have hmul : star z * (-(Complex.I * ↑φ') * z) = Complex.I * ↑(-(φ' * γMinus)) := by
      have hns : star z * z = (↑γMinus : ℂ) := by
        rw [← hns1, Complex.normSq_eq_conj_mul_self]; simp
      rw [Complex.ofReal_neg, Complex.ofReal_mul, ← hns]; ring
    rw [hmul]; simp
  have hFeq : ℏ * (∑ k : Fin 2,
      (star (![↑(√γPlus) * Complex.exp (Complex.I * ↑φ),
               ↑(√γMinus) * Complex.exp (-(Complex.I * ↑φ))] k) *
       (![Complex.I * ↑φ' * (↑(√γPlus) * Complex.exp (Complex.I * ↑φ)),
          -(Complex.I * ↑φ') * (↑(√γMinus) * Complex.exp (-(Complex.I * ↑φ)))] k)).im) =
      (γPlus - γMinus) / (γPlus + γMinus) * (γPlus + γMinus) * ℏ * φ' := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [him0, him1]
    field_simp [hΓ.ne']
    ring
  have hDeq : ℏ ^ 2 * (∑ k : Fin 2, Complex.normSq
      (![Complex.I * ↑φ' * (↑(√γPlus) * Complex.exp (Complex.I * ↑φ)),
         -(Complex.I * ↑φ') * (↑(√γMinus) * Complex.exp (-(Complex.I * ↑φ)))] k)) =
      (γPlus + γMinus) * ℏ ^ 2 * φ' ^ 2 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      map_mul, Complex.normSq_neg, Complex.normSq_I, Complex.normSq_ofReal, hns0, hns1]
    ring
  have hε_le : |(γPlus - γMinus) / (γPlus + γMinus)| ≤ 1 := by
    rw [abs_div, abs_of_pos hΓ, div_le_one hΓ, abs_le]
    constructor <;> linarith
  refine ⟨hΓeq, hFeq, hDeq, hε_le, ?_⟩
  intro hε
  have hdiff : γPlus - γMinus ≠ 0 := by
    intro h0; apply hε; rw [h0, zero_div]
  field_simp [hε, hdiff, hΓ.ne']

/-! ### 3. Coherent Gravity Limit, Interferometric Decoherence, and Compton-Rate WEP -/

/-- Elementary cubic bound `|sin θ - θ| ≤ |θ|³ / 6` for all `θ ∈ ℝ`. -/
lemma abs_sin_sub_le_cube_div_six (θ : ℝ) :
    |Real.sin θ - θ| ≤ |θ| ^ 3 / 6 := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → x - Real.sin x ≤ x ^ 3 / 6 := by
    intro x hx
    set f : ℝ → ℝ := fun t => t ^ 3 / 6 - (t - Real.sin t)
    have hf_deriv : ∀ t : ℝ, HasDerivAt f (t ^ 2 / 2 - (1 - Real.cos t)) t := by
      intro t
      have h1 : HasDerivAt (fun u : ℝ => u ^ 3 / 6) (3 * t ^ 2 / 6) t :=
        (hasDerivAt_pow 3 t).div_const 6
      have h2 : HasDerivAt (fun u : ℝ => u - Real.sin u) (1 - Real.cos t) t :=
        (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
      have h3 := h1.sub h2
      convert h3 using 1; ring
    have hf_mono : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (fun t _ => (hf_deriv t).differentiableAt.continuousAt.continuousWithinAt)
      · exact (fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt)
      · intro t ht
        rw [(hf_deriv t).deriv]
        have hcos : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
          have h := Real.cos_two_mul (t / 2)
          rw [show 2 * (t / 2) = t by ring] at h
          have hsc := Real.cos_sq_add_sin_sq (t / 2)
          nlinarith
        rw [hcos]
        have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
        have hsq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
          have h1 : |Real.sin (t / 2)| ^ 2 ≤ |t / 2| ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hsin 2
          rwa [sq_abs, sq_abs] at h1
        linarith
    have h0 : f 0 ≤ f x := hf_mono (Set.mem_Ici.mpr le_rfl) hx hx
    dsimp only [f] at h0
    simp only [zero_pow (by norm_num : 3 ≠ 0), zero_div, Real.sin_zero, sub_zero, sub_self] at h0
    linarith
  rcases le_or_gt 0 θ with hge | hlt
  · rw [abs_of_nonneg hge]
    have hle : Real.sin θ ≤ θ := Real.sin_le hge
    rw [abs_of_nonpos (by linarith)]
    linarith [hnonneg θ hge]
  · have hpos : 0 ≤ -θ := by linarith
    rw [abs_of_neg hlt]
    have hle : Real.sin (-θ) ≤ -θ := Real.sin_le hpos
    rw [Real.sin_neg] at hle
    rw [abs_of_nonneg (by linarith)]
    have h := hnonneg (-θ) hpos
    rw [Real.sin_neg] at h
    linarith

/-- **Coherent Gravity Limit and Interferometric Decoherence Bound**:
For the optimal phase-biased CPTP collapse channel `L = √Γ exp(-i V(x̂) / (ℏ Γ))` (`Γ, ℏ > 0`),
an off-diagonal density element between locations with potential difference `ΔV = V(x₁) - V(x₂)`
evolves with exact Lindblad eigenvalue `Γ (exp(-i θ) - 1) = -2 Γ sin²(θ/2) - i Γ sin θ`
where `θ = ΔV / (ℏ Γ)`, satisfying:
1. Exact decoherence rate `0 ≤ 2 Γ sin²(θ/2) ≤ (ΔV)² / (2 ℏ² Γ)`.
2. Exact coherent phase-frequency error `|Γ sin θ - ΔV / ℏ| ≤ |ΔV|³ / (6 ℏ³ Γ²)`.
3. Over interferometer flight time `T > 0` with gravitational phase `Θ = ΔV · T / ℏ`,
   the decoherence-exponent upper bound equals `Θ² / (2 Γ T)`. -/
theorem phase_bias_coherent_limit_and_decoherence {Γ ℏ ΔV T : ℝ}
    (hΓ : 0 < Γ) (hℏ : 0 < ℏ) (hT : 0 < T) :
    let θ : ℝ := ΔV / (ℏ * Γ)
    let γ_dec : ℝ := 2 * Γ * Real.sin (θ / 2) ^ 2
    let ω_eff : ℝ := Γ * Real.sin θ
    (↑Γ : ℂ) * (Complex.exp (-(Complex.I * ↑θ)) - 1) =
      -(↑γ_dec : ℂ) - Complex.I * (↑ω_eff : ℂ) ∧
    0 ≤ γ_dec ∧
    γ_dec ≤ ΔV ^ 2 / (2 * ℏ ^ 2 * Γ) ∧
    |ω_eff - ΔV / ℏ| ≤ |ΔV| ^ 3 / (6 * ℏ ^ 3 * Γ ^ 2) ∧
    (ΔV ^ 2 / (2 * ℏ ^ 2 * Γ)) * T = (ΔV * T / ℏ) ^ 2 / (2 * (Γ * T)) := by
  dsimp only
  set θ : ℝ := ΔV / (ℏ * Γ)
  have heig : (↑Γ : ℂ) * (Complex.exp (-(Complex.I * ↑θ)) - 1) =
      -((2 * Γ * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) - Complex.I * ((Γ * Real.sin θ : ℝ) : ℂ) := by
    have hexp : Complex.exp (-(Complex.I * ↑θ)) =
        ↑(Real.cos θ) - Complex.I * ↑(Real.sin θ) := by
      have h := Complex.exp_mul_I (↑(-θ) : ℂ)
      rw [show (↑(-θ) : ℂ) * Complex.I = -(Complex.I * ↑θ) by push_cast; ring] at h
      rw [h, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have hcos : Real.cos θ - 1 = -(2 * Real.sin (θ / 2) ^ 2) := by
      have h := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      have hsc := Real.cos_sq_add_sin_sq (θ / 2)
      nlinarith
    rw [hexp]
    have hsplit : (↑(Real.cos θ) - Complex.I * ↑(Real.sin θ) - 1 : ℂ) =
        ↑(Real.cos θ - 1) - Complex.I * ↑(Real.sin θ) := by push_cast; ring
    rw [hsplit, hcos]
    simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  have hdec_nn : 0 ≤ 2 * Γ * Real.sin (θ / 2) ^ 2 := by positivity
  have hdec_le : 2 * Γ * Real.sin (θ / 2) ^ 2 ≤ ΔV ^ 2 / (2 * ℏ ^ 2 * Γ) := by
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      have h1 : |Real.sin (θ / 2)| ^ 2 ≤ |θ / 2| ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hsin 2
      rwa [sq_abs, sq_abs] at h1
    have hrhs : 2 * Γ * (θ / 2) ^ 2 = ΔV ^ 2 / (2 * ℏ ^ 2 * Γ) := by
      dsimp only [θ]; field_simp [hΓ.ne', hℏ.ne']
    nlinarith
  have herr : |Γ * Real.sin θ - ΔV / ℏ| ≤ |ΔV| ^ 3 / (6 * ℏ ^ 3 * Γ ^ 2) := by
    have hfac : Γ * Real.sin θ - ΔV / ℏ = Γ * (Real.sin θ - θ) := by
      dsimp only [θ]; field_simp [hΓ.ne', hℏ.ne']
    rw [hfac, abs_mul, abs_of_pos hΓ]
    have hcb := abs_sin_sub_le_cube_div_six θ
    have hmul : Γ * |Real.sin θ - θ| ≤ Γ * (|θ| ^ 3 / 6) :=
      mul_le_mul_of_nonneg_left hcb hΓ.le
    have heq_rhs : Γ * (|θ| ^ 3 / 6) = |ΔV| ^ 3 / (6 * ℏ ^ 3 * Γ ^ 2) := by
      dsimp only [θ]
      rw [abs_div, abs_mul, abs_of_pos hℏ, abs_of_pos hΓ]
      field_simp [hΓ.ne', hℏ.ne']
    rwa [heq_rhs] at hmul
  have hcow : (ΔV ^ 2 / (2 * ℏ ^ 2 * Γ)) * T = (ΔV * T / ℏ) ^ 2 / (2 * (Γ * T)) := by
    field_simp [hΓ.ne', hℏ.ne', hT.ne']
  exact ⟨heig, hdec_nn, hdec_le, herr, hcow⟩

/-- **Compton-Rate DST Phase-Bias Realization (Exact WEP & Signed-Time Polarity)**:
When the microscopic collapse rate scales with the particle's Compton frequency
`Γ(m) = lam m c² / ℏ` (`lam, m, c, ℏ > 0`) and the geometric phase per step is
`φ(x) = (1 - Ω(x)⁴) / (4 lam)` (so `φ'(x) = -Ω³ Ω' / lam`):
1. Both `m` and `ℏ` cancel from the acceleration `a = F_diss / m = -Ω³ c² Ω'`, reproducing
   the exact DST release law in every positive- and negative-time layer.
2. The heating power per particle `D_p / (2 m) = ℏ a² / (2 lam c²)` is independent of `m`.
3. The interferometric decoherence bound `(m ΔΦ_eff)² / (2 ℏ² Γ(m)) = m (ΔΦ_eff)² / (2 lam ℏ c²)`
   scales linearly with `m` and vanishes as `lam → ∞`. -/
theorem compton_rate_dst_phase_bias_wep {lam m c ℏ Ω dΩ ΔΦ_eff : ℝ}
    (hlam : 0 < lam) (hm : 0 < m) (hc : 0 < c) (hℏ : 0 < ℏ) :
    let Γ : ℝ := lam * m * c ^ 2 / ℏ
    let φ' : ℝ := -(Ω ^ 3 * dΩ) / lam
    let F_diss : ℝ := Γ * ℏ * φ'
    let D_p : ℝ := Γ * ℏ ^ 2 * φ' ^ 2
    let a : ℝ := -(Ω ^ 3 * c ^ 2 * dΩ)
    F_diss / m = a ∧
    D_p / (2 * m) = ℏ * a ^ 2 / (2 * lam * c ^ 2) ∧
    (m * ΔΦ_eff) ^ 2 / (2 * ℏ ^ 2 * Γ) = m * ΔΦ_eff ^ 2 / (2 * lam * ℏ * c ^ 2) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hlam.ne', hm.ne', hℏ.ne']
  · field_simp [hlam.ne', hm.ne', hc.ne', hℏ.ne']
  · field_simp [hlam.ne', hm.ne', hc.ne', hℏ.ne']

/-! ### 4. Exponentially Tilted Spatial Collapse on a Spreading Gaussian Wavepacket -/

/-- **Gaussian Exponential Tilting & Chirp Acceleration (WEP Dichotomy)**:
For a free minimum-uncertainty Gaussian wavepacket of mass `m > 0`, initial width `σ₀ > 0`,
evolved for time `t > 0` (variance `σ(t)² = σ₀² + (ℏ t / (2 m σ₀))²`, phase-gradient chirp
`γ(t) = ℏ² t / (4 m σ₀² σ(t)²)`), an exponential spatial bias `w(x) = exp(α x)`:
1. Completes the square exactly to a shifted Gaussian of unchanged width `σ(t)` and mean shift
   `Δx = α σ(t)²`.
2. Evaluates the local phase momentum `p_loc(x) = p₀ + γ(t)(x - x_c)` at `x_c + Δx` with
   `σ(t)²` cancelling identically: `Δp = γ(t) Δx = α ℏ² t / (4 m σ₀²)`.
3. Yields effective acceleration `a_tilt = Δp / (m t) = (ℏ² / (4 m² σ₀²)) α = Var(v₀) α`.
4. **WEP violation** for fixed `σ₀`: distinct positive masses `m₁ ≠ m₂` experience strictly
   different accelerations when `α ≠ 0`.
5. **Compton-width WEP recovery**: when `σ₀ = κ ℏ / (m c)` (`κ, c > 0`), `a_tilt = c² α / (4 κ²)`
   is strictly independent of `m` and `ℏ`. -/
theorem gaussian_tilt_chirp_and_wep_dichotomy {m σ₀ ℏ t α x x_c : ℝ}
    (hm : 0 < m) (hσ₀ : 0 < σ₀) (hℏ : 0 < ℏ) (ht : 0 < t) :
    let σsq : ℝ := σ₀ ^ 2 + (ℏ * t / (2 * m * σ₀)) ^ 2
    let γ : ℝ := ℏ ^ 2 * t / (4 * m * σ₀ ^ 2 * σsq)
    let Δx : ℝ := α * σsq
    let Δp : ℝ := γ * Δx
    (-(x - x_c) ^ 2 / (2 * σsq) + α * x =
      -(x - (x_c + Δx)) ^ 2 / (2 * σsq) + α * x_c + α ^ 2 * σsq / 2) ∧
    Δp = α * ℏ ^ 2 * t / (4 * m * σ₀ ^ 2) ∧
    Δp / (m * t) = (ℏ ^ 2 / (4 * m ^ 2 * σ₀ ^ 2)) * α ∧
    (∀ m₁ m₂ : ℝ, 0 < m₁ → 0 < m₂ → m₁ ≠ m₂ → α ≠ 0 →
      (ℏ ^ 2 / (4 * m₁ ^ 2 * σ₀ ^ 2)) * α ≠ (ℏ ^ 2 / (4 * m₂ ^ 2 * σ₀ ^ 2)) * α) ∧
    (∀ κ c : ℝ, 0 < κ → 0 < c → σ₀ = κ * ℏ / (m * c) →
      (ℏ ^ 2 / (4 * m ^ 2 * σ₀ ^ 2)) * α = (c ^ 2 / (4 * κ ^ 2)) * α) := by
  dsimp only
  set σsq : ℝ := σ₀ ^ 2 + (ℏ * t / (2 * m * σ₀)) ^ 2
  have hσsq_pos : 0 < σsq := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · field_simp [hσsq_pos.ne']; ring
  · field_simp [hm.ne', hσ₀.ne', hσsq_pos.ne']
  · field_simp [hm.ne', hσ₀.ne', hσsq_pos.ne', ht.ne']
  · intro m₁ m₂ hm₁ hm₂ hne hα heq
    have h1 : ℏ ^ 2 / (4 * m₁ ^ 2 * σ₀ ^ 2) = ℏ ^ 2 / (4 * m₂ ^ 2 * σ₀ ^ 2) :=
      mul_right_cancel₀ hα heq
    have hℏ2 : ℏ ^ 2 ≠ 0 := by positivity
    have hd1 : 4 * m₁ ^ 2 * σ₀ ^ 2 ≠ 0 := by positivity
    have hd2 : 4 * m₂ ^ 2 * σ₀ ^ 2 ≠ 0 := by positivity
    have hsq : m₁ ^ 2 = m₂ ^ 2 := by
      field_simp [hℏ2, hd1, hd2] at h1
      exact h1.symm
    have hmul : (m₁ - m₂) * (m₁ + m₂) = 0 := by nlinarith
    rcases mul_eq_zero.mp hmul with hsub | hadd
    · exact hne (sub_eq_zero.mp hsub)
    · linarith
  · intro κ c hκ hc hσ_eq
    rw [hσ_eq]
    field_simp [hm.ne', hκ.ne', hc.ne', hℏ.ne']

/-! ### 5. Signed-Time DST Dwell-Weight Law & Dirac Velocity-Collapse Boost Identity -/

/-- Orthogonal velocity-branch projector `P_s^(k) = (1/2)(I₄ + s α^k)` on `ℂ⁴` (`s = ±1`). -/
noncomputable def diracVelProj (s : ℝ) (k : Fin 3) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + (s : ℂ) • diracAlpha k)

/-- **Universal Dirac Rest-Frame Velocity Variance**:
On every rest-frame Dirac spinor `Ψ_rest(u) = (u, i u)` and every spatial axis `k : Fin 3`,
for the signed-time Dirac velocity operator `v̂^k = c Ω² α^k`:
1. The `+c Ω²` and `-c Ω²` chiral velocity branches carry equal Born weight `‖u‖²`
   (each exactly half of `‖Ψ_rest(u)‖² = 2 ‖u‖²`).
2. Mean velocity vanishes identically: `⟨Ψ_rest(u), (c Ω² α^k) Ψ_rest(u)⟩ = 0`.
3. Squared velocity expectation is `c² Ω⁴ ‖Ψ_rest(u)‖²`, giving universal velocity variance
   `Var(v̂^k) = c² Ω⁴` strictly independent of rest mass `m` and spin `u`. -/
theorem dirac_rest_velocity_variance_universal (c Ω : ℝ) (k : Fin 3) (u : DualSpinor) :
    let Ψ := restDirac u
    let vOp : Matrix (Fin 4) (Fin 4) ℂ := (↑(c * Ω ^ 2) : ℂ) • diracAlpha k
    diracEuclidInner (diracVelProj 1 k *ᵥ Ψ) (diracVelProj 1 k *ᵥ Ψ) =
      (1 / 2 : ℂ) * diracEuclidInner Ψ Ψ ∧
    diracEuclidInner (diracVelProj (-1) k *ᵥ Ψ) (diracVelProj (-1) k *ᵥ Ψ) =
      (1 / 2 : ℂ) * diracEuclidInner Ψ Ψ ∧
    diracEuclidInner Ψ (vOp *ᵥ Ψ) = 0 ∧
    diracEuclidInner Ψ ((vOp * vOp) *ᵥ Ψ) = ↑(c ^ 2 * Ω ^ 4) * diracEuclidInner Ψ Ψ := by
  dsimp only
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -1 * Complex.I := by rw [Complex.I_sq]
      _ = -Complex.I := by ring
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by ring
  have h1 : diracEuclidInner (diracVelProj 1 k *ᵥ restDirac u)
      (diracVelProj 1 k *ᵥ restDirac u) =
      (1 / 2 : ℂ) * diracEuclidInner (restDirac u) (restDirac u) := by
    fin_cases k <;>
      (simp [diracEuclidInner, diracVelProj, diracAlpha, restDirac, mkDirac,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four]
       ring_nf; simp only [Complex.I_sq, hI3, hI4]; ring)
  have h2 : diracEuclidInner (diracVelProj (-1) k *ᵥ restDirac u)
      (diracVelProj (-1) k *ᵥ restDirac u) =
      (1 / 2 : ℂ) * diracEuclidInner (restDirac u) (restDirac u) := by
    fin_cases k <;>
      (simp [diracEuclidInner, diracVelProj, diracAlpha, restDirac, mkDirac,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four]
       ring_nf; simp only [Complex.I_sq, hI3, hI4]; ring)
  have hmean : diracEuclidInner (restDirac u)
      (((↑(c * Ω ^ 2) : ℂ) • diracAlpha k) *ᵥ restDirac u) = 0 := by
    fin_cases k <;>
      (simp [diracEuclidInner, diracAlpha, restDirac, mkDirac,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four]
       ring_nf; simp only [Complex.I_sq, hI3, hI4]; ring)
  have hsq : diracEuclidInner (restDirac u)
      ((((↑(c * Ω ^ 2) : ℂ) • diracAlpha k) * ((↑(c * Ω ^ 2) : ℂ) • diracAlpha k)) *ᵥ
        restDirac u) =
      ↑(c ^ 2 * Ω ^ 4) * diracEuclidInner (restDirac u) (restDirac u) := by
    have hα2 : diracAlpha k * diracAlpha k = (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      have h := diracAlpha_anticomm k k
      simp only [↓reduceIte] at h
      ext i j
      have hij := congrFun (congrFun h i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
      linear_combination (1 / 2 : ℂ) * hij
    rw [Matrix.smul_mul, Matrix.mul_smul, hα2, smul_smul, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [diracEuclidInner, Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  exact ⟨h1, h2, hmean, hsq⟩

/-- **Signed-Time Dwell-Weight Identity Across All Positive- and Negative-Time Layers**:
1. For any smooth `Ω(x) ≠ 0` with derivative `Ω'`, the inverse proper-clock dwell weight
   `w(x) = |Ω(x)|⁻¹` satisfies `d/dx ln(|Ω(x)|⁻¹) = -Ω'/Ω`.
2. Multiplying by the universal Dirac rest velocity variance `c² Ω⁴` reproduces the exact
   DST gravitational release acceleration `(c² Ω⁴)(-Ω'/Ω) = -Ω³ c² Ω'` in every layer.
3. Polarity inversion: when `Ω' > 0`, `-Ω'/Ω < 0` (attraction) in positive time (`Ω > 0`)
   and `-Ω'/Ω > 0` (repulsion) in negative time (`Ω < 0`).
4. Lattice boundedness: on the occupied dual lattice (`N > 4`, `sin δ_N ≤ |Ω| ≤ 1`),
   `1 ≤ |Ω|⁻¹ ≤ (sin δ_N)⁻¹`.
5. Detailed-balance origin: if two sites have uniform proper-time collapse rate `Γ_τ > 0`
   (so coordinate-time rates `Γ_i = Γ_τ |Ω_i|`), the unique stationary occupation weights
   obeying `Γ₁ π₁ = Γ₂ π₂` and `π₁ + π₂ = 1` are `π_i = |Ω_i|⁻¹ / (|Ω₁|⁻¹ + |Ω₂|⁻¹)`. -/
theorem signed_time_dwell_weight_exact_gravity {Ωf : ℝ → ℝ} {Ω' x c : ℝ}
    (hΩf : HasDerivAt Ωf Ω' x) (hΩ : Ωf x ≠ 0) :
    HasDerivAt (fun y => Real.log (|Ωf y|⁻¹)) (-(Ω' / Ωf x)) x ∧
    (c ^ 2 * Ωf x ^ 4) * (-(Ω' / Ωf x)) = -(Ωf x ^ 3 * c ^ 2 * Ω') ∧
    (0 < Ω' → 0 < Ωf x → -(Ω' / Ωf x) < 0) ∧
    (0 < Ω' → Ωf x < 0 → 0 < -(Ω' / Ωf x)) ∧
    (∀ N : ℕ, 4 < N → Real.sin (deltaN N) ≤ |Ωf x| → |Ωf x| ≤ 1 →
      1 ≤ |Ωf x|⁻¹ ∧ |Ωf x|⁻¹ ≤ (Real.sin (deltaN N))⁻¹) ∧
    (∀ Γ_τ Ω₁ Ω₂ : ℝ, 0 < Γ_τ → Ω₁ ≠ 0 → Ω₂ ≠ 0 →
      let π₁ := |Ω₁|⁻¹ / (|Ω₁|⁻¹ + |Ω₂|⁻¹)
      let π₂ := |Ω₂|⁻¹ / (|Ω₁|⁻¹ + |Ω₂|⁻¹)
      π₁ + π₂ = 1 ∧ (Γ_τ * |Ω₁|) * π₁ = (Γ_τ * |Ω₂|) * π₂) := by
  have hd_log : HasDerivAt (fun y => Real.log (|Ωf y|⁻¹)) (-(Ω' / Ωf x)) x := by
    have heq : (fun y => Real.log (|Ωf y|⁻¹)) = (fun y => -Real.log (Ωf y)) := by
      ext y; rw [Real.log_inv, Real.log_abs]
    rw [heq]
    exact (hΩf.log hΩ).neg
  refine ⟨hd_log, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp [hΩ]
  · intro hΩ' hpos
    linarith [div_pos hΩ' hpos]
  · intro hΩ' hneg
    have hdiv : Ω' / Ωf x < 0 := div_neg_of_pos_of_neg hΩ' hneg
    linarith
  · intro N hN hlo hhi
    have hfl : 0 < Real.sin (deltaN N) := lattice_floor_pos hN
    have habs : 0 < |Ωf x| := lt_of_lt_of_le hfl hlo
    exact ⟨(one_le_inv₀ habs).mpr hhi, inv_anti₀ hfl hlo⟩
  · intro Γ_τ Ω₁ Ω₂ hΓτ h1 h2
    have ha1 : 0 < |Ω₁| := abs_pos.mpr h1
    have ha2 : 0 < |Ω₂| := abs_pos.mpr h2
    have hsum : 0 < |Ω₁|⁻¹ + |Ω₂|⁻¹ := by positivity
    refine ⟨?_, ?_⟩
    · field_simp [hsum.ne']
    · field_simp [ha1.ne', ha2.ne', hsum.ne']

/-- Hermitian positive-definite Dirac velocity-branch collapse-bias Kraus operator along `z`:
`K_z(α) = cosh(α/2) I₄ + sinh(α/2) α³`. -/
noncomputable def diracVelBiasKraus (α : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (↑(Real.cosh (α / 2)) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
    (↑(Real.sinh (α / 2)) : ℂ) • diracAlpha 2

/-- **Dirac Velocity-Collapse Kraus = Usual-Sector Lorentz Boost Identity & Exact DST Gravity**:
1. `K_z(α)` is Hermitian, coincides identically with the usual-sector boost spinor matrix
   `diag(V_z(α), V_z(-α))`, and acts on the rest spinor `Ψ_rest(u)` to produce the exact
   boosted on-shell Dirac spinor `Ψ_α(u)` while preserving the mass bilinear `Ψ̄ Ψ = 2 ‖u‖²`.
2. On `Ψ_α(u)` (`u ≠ 0`), the `α³ = ±1` branch probabilities shift from `(1/2, 1/2)` to
   `(1 ± tanh α) / 2`, yielding the exact signed-time probability velocity
   `v³(α) = Ω² (Ψ_α† (-α³) Ψ_α) / (Ψ_α† Ψ_α) = -Ω² tanh α` (independent of `m` and `u`).
3. Under proper-time rapidity bias `dα/dτ = c Ω'` (coordinate rate `dα/dt = c Ω Ω'`), the
   rest release acceleration of `-c Ω² tanh α(t)` equals `-Ω³ c² Ω'` identically in every
   positive- and negative-time layer. -/
theorem dirac_velocity_kraus_eq_boost_and_accel (α Ω c dΩ : ℝ) (u : DualSpinor) :
    (diracVelBiasKraus α)ᴴ = diracVelBiasKraus α ∧
    diracVelBiasKraus α *ᵥ restDirac u = boostedDirac α u ∧
    diracMassBilinear (diracVelBiasKraus α *ᵥ restDirac u)
      (diracVelBiasKraus α *ᵥ restDirac u) = (2 : ℂ) * spinorInner u u ∧
    diracEuclidInner (diracVelProj 1 2 *ᵥ boostedDirac α u)
      (diracVelProj 1 2 *ᵥ boostedDirac α u) =
      ↑((1 + Real.tanh α) / 2) * diracEuclidInner (boostedDirac α u) (boostedDirac α u) ∧
    diracEuclidInner (diracVelProj (-1) 2 *ᵥ boostedDirac α u)
      (diracVelProj (-1) 2 *ᵥ boostedDirac α u) =
      ↑((1 - Real.tanh α) / 2) * diracEuclidInner (boostedDirac α u) (boostedDirac α u) ∧
    ↑(Ω ^ 2) * diracEuclidInner (boostedDirac α u) ((-(diracAlpha 2)) *ᵥ boostedDirac α u) =
      ↑(-(Ω ^ 2 * Real.tanh α)) * diracEuclidInner (boostedDirac α u) (boostedDirac α u) ∧
    HasDerivAt (fun t => -(c * Ω ^ 2 * Real.tanh (c * Ω * dΩ * t)))
      (-(Ω ^ 3 * c ^ 2 * dΩ)) 0 := by
  set ch : ℝ := Real.cosh (α / 2)
  set sh : ℝ := Real.sinh (α / 2)
  set ap : ℝ := ch + sh
  set am : ℝ := ch - sh
  have hneg : (-α) / 2 = -(α / 2) := by ring
  have hboost_vec : boostedDirac α u =
      ![(↑ap : ℂ) * u 0, (↑am : ℂ) * u 1,
        Complex.I * ((↑am : ℂ) * u 0), Complex.I * ((↑ap : ℂ) * u 1)] := by
    ext k
    fin_cases k <;>
      (simp only [boostedDirac, longBoost2, mkDirac, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        hneg, Real.cosh_neg, Real.sinh_neg, ch, sh, ap, am]
       push_cast; ring)
  have hact : diracVelBiasKraus α *ᵥ restDirac u = boostedDirac α u := by
    rw [hboost_vec]
    ext k
    fin_cases k <;>
      (simp only [diracVelBiasKraus, diracAlpha, restDirac, mkDirac, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        ch, sh, ap, am]
       push_cast; ring)
  have hch_pos : 0 < Real.cosh α := Real.cosh_pos α
  have hcosh2 : Real.cosh α = ch ^ 2 + sh ^ 2 := by
    have h := Real.cosh_two_mul (α / 2)
    rw [show 2 * (α / 2) = α by ring] at h
    nlinarith [Real.cosh_sq_sub_sinh_sq (α / 2)]
  have hsinh2 : Real.sinh α = 2 * sh * ch := by
    have h := Real.sinh_two_mul (α / 2)
    rw [show 2 * (α / 2) = α by ring] at h
    linarith
  have hadd_sq : ap ^ 2 = Real.cosh α + Real.sinh α := by dsimp only [ap]; nlinarith [hcosh2, hsinh2]
  have hsub_sq : am ^ 2 = Real.cosh α - Real.sinh α := by dsimp only [am]; nlinarith [hcosh2, hsinh2]
  have hnorm_boost : diracEuclidInner (boostedDirac α u) (boostedDirac α u) =
      ↑(2 * Real.cosh α) * spinorInner u u :=
    (longitudinalBoost_dirac_solution_and_invariance α 1 u u).2.2.2.1
  have hproj_plus : diracVelProj 1 2 *ᵥ boostedDirac α u =
      ![(↑ap : ℂ) * u 0, 0, 0, Complex.I * ((↑ap : ℂ) * u 1)] := by
    rw [hboost_vec]
    ext k
    fin_cases k <;>
      simp [diracVelProj, diracAlpha, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    all_goals ring
  have hproj_minus : diracVelProj (-1) 2 *ᵥ boostedDirac α u =
      ![0, (↑am : ℂ) * u 1, Complex.I * ((↑am : ℂ) * u 0), 0] := by
    rw [hboost_vec]
    ext k
    fin_cases k <;>
      simp [diracVelProj, diracAlpha, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    all_goals ring
  have hneg_alpha : (-(diracAlpha 2)) *ᵥ boostedDirac α u =
      ![-((↑ap : ℂ) * u 0), (↑am : ℂ) * u 1,
        Complex.I * ((↑am : ℂ) * u 0), -(Complex.I * ((↑ap : ℂ) * u 1))] := by
    rw [hboost_vec]
    ext k
    fin_cases k <;>
      simp [diracAlpha, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hplus_inner : diracEuclidInner (diracVelProj 1 2 *ᵥ boostedDirac α u)
      (diracVelProj 1 2 *ᵥ boostedDirac α u) =
      ↑(Real.cosh α + Real.sinh α) * spinorInner u u := by
    rw [hproj_plus]
    have heq : (↑ap : ℂ) ^ 2 = ↑(Real.cosh α + Real.sinh α) := by exact_mod_cast hadd_sq
    simp only [diracEuclidInner, spinorInner, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, map_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I, star_zero, mul_zero, add_zero, zero_add]
    linear_combination (starRingEnd ℂ (u 0) * u 0 + starRingEnd ℂ (u 1) * u 1) * heq
      - (↑ap : ℂ) ^ 2 * (starRingEnd ℂ (u 1) * u 1) * Complex.I_sq
  have hminus_inner : diracEuclidInner (diracVelProj (-1) 2 *ᵥ boostedDirac α u)
      (diracVelProj (-1) 2 *ᵥ boostedDirac α u) =
      ↑(Real.cosh α - Real.sinh α) * spinorInner u u := by
    rw [hproj_minus]
    have heq : (↑am : ℂ) ^ 2 = ↑(Real.cosh α - Real.sinh α) := by exact_mod_cast hsub_sq
    simp only [diracEuclidInner, spinorInner, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, map_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I, star_zero, mul_zero, add_zero, zero_add]
    linear_combination (starRingEnd ℂ (u 0) * u 0 + starRingEnd ℂ (u 1) * u 1) * heq
      - (↑am : ℂ) ^ 2 * (starRingEnd ℂ (u 0) * u 0) * Complex.I_sq
  have hvel_inner : diracEuclidInner (boostedDirac α u)
      ((-(diracAlpha 2)) *ᵥ boostedDirac α u) =
      ↑(-(2 * Real.sinh α)) * spinorInner u u := by
    rw [hneg_alpha, hboost_vec]
    have heq1 : (↑ap : ℂ) ^ 2 = ↑(Real.cosh α + Real.sinh α) := by exact_mod_cast hadd_sq
    have heq2 : (↑am : ℂ) ^ 2 = ↑(Real.cosh α - Real.sinh α) := by exact_mod_cast hsub_sq
    have hdiff_C : (↑(Real.cosh α + Real.sinh α) : ℂ) - ↑(Real.cosh α - Real.sinh α) =
        -(↑(-(2 * Real.sinh α)) : ℂ) := by push_cast; ring
    simp only [diracEuclidInner, spinorInner, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    linear_combination
      -(starRingEnd ℂ (u 0) * u 0 + starRingEnd ℂ (u 1) * u 1) * heq1
      + (starRingEnd ℂ (u 0) * u 0 + starRingEnd ℂ (u 1) * u 1) * heq2
      - (starRingEnd ℂ (u 0) * u 0 + starRingEnd ℂ (u 1) * u 1) * hdiff_C
      + (↑ap : ℂ) ^ 2 * (starRingEnd ℂ (u 1) * u 1) * Complex.I_sq
      - (↑am : ℂ) ^ 2 * (starRingEnd ℂ (u 0) * u 0) * Complex.I_sq
  refine ⟨?_, hact, ?_, ?_, ?_, ?_, ?_⟩
  · rw [diracVelBiasKraus, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, diracAlpha_hermitian]
    simp only [Complex.star_def, Complex.conj_ofReal]
  · rw [hact]
    exact (longitudinalBoost_dirac_solution_and_invariance α 1 u u).2.2.2.2
  · rw [hplus_inner, hnorm_boost, ← mul_assoc]
    have hR : Real.cosh α + Real.sinh α = (1 + Real.tanh α) / 2 * (2 * Real.cosh α) := by
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hch_pos.ne']
    have hC : (↑(Real.cosh α + Real.sinh α) : ℂ) =
        ↑((1 + Real.tanh α) / 2) * ↑(2 * Real.cosh α) := by exact_mod_cast hR
    rw [hC]
  · rw [hminus_inner, hnorm_boost, ← mul_assoc]
    have hR : Real.cosh α - Real.sinh α = (1 - Real.tanh α) / 2 * (2 * Real.cosh α) := by
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hch_pos.ne']
    have hC : (↑(Real.cosh α - Real.sinh α) : ℂ) =
        ↑((1 - Real.tanh α) / 2) * ↑(2 * Real.cosh α) := by exact_mod_cast hR
    rw [hC]
  · rw [hvel_inner, hnorm_boost, ← mul_assoc, ← mul_assoc]
    have hR : Ω ^ 2 * -(2 * Real.sinh α) = -(Ω ^ 2 * Real.tanh α) * (2 * Real.cosh α) := by
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hch_pos.ne']
    have hC : (↑(Ω ^ 2) : ℂ) * ↑(-(2 * Real.sinh α)) =
        ↑(-(Ω ^ 2 * Real.tanh α)) * ↑(2 * Real.cosh α) := by exact_mod_cast hR
    rw [hC]
  · have hlin : HasDerivAt (fun t : ℝ => c * Ω * dΩ * t) (c * Ω * dΩ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (c * Ω * dΩ)
    have htanh : HasDerivAt Real.tanh (1 / Real.cosh 0 ^ 2) 0 := by
      have h := (Real.hasDerivAt_sinh 0).div (Real.hasDerivAt_cosh 0) (Real.cosh_pos 0).ne'
      have heq : Real.sinh / Real.cosh = Real.tanh :=
        funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm
      rw [heq] at h
      convert h using 1
      simp
    have htanh' : HasDerivAt Real.tanh (1 / Real.cosh 0 ^ 2) (c * Ω * dΩ * 0) := by
      simpa using htanh
    have hcomp := htanh'.comp (0 : ℝ) hlin
    have hscaled := (hcomp.const_mul (c * Ω ^ 2)).neg
    convert hscaled using 1
    · rfl
    · simp [Real.cosh_zero]; ring

end DoubleSpacetimeTheory
