import DoubleSpacetimeTheory.Quantum.Entanglement
import DoubleSpacetimeTheory.Electromagnetism.Faraday
import DoubleSpacetimeTheory.Gravity.TorsionStar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Quantum gravity sector: projectors, Dirac covariance & antiparticle, no-signalling,
# discrete dual-step spinor errors, candidate particle-rotor action, and interior clocks

This module formalizes the core mathematical theorems of `papers/dst-quantum-gravity.tex`
and `papers/japanese/dst-quantum-gravity-ja.tex` beyond `Quantum.Spinor` and
`Quantum.Entanglement`:

1. **Square-+1 projectors in `Cl(3,1) ≅ ℍ ⊗ ℍ`**:
   - `P_spin = (1 + e₀ e₁) / 2 = (1 + iI) / 2` is idempotent.
   - `e₀ e₁` and `e₁` anticommute, so `(P_spin P_R)² = (1/2) P_spin P_R`.
   - `e₁` and the off-axis boost `e₀ e₂ = iJ` commute and square to `+1`, so
     `P = ((1 + e₁)/2) * ((1 + e₀ e₂)/2)` is idempotent.
   - The bare pseudoscalar candidate `(1 - i) / 2` satisfies `((1 - i)/2)² = -(1/2) i`.
2. **Dirac dual map, longitudinal boost, mass bilinear, and antiparticle**:
   - `ω = diag(i I₂, -i I₂)` obeys `ω² = -I₄` and `ω γ(p) = -γ(p) ω = γ(-p) ω`.
   - Longitudinal boost `V_z(α) = cosh(α/2) I₂ + sinh(α/2) σ_z` has `det = 1`,
     `V_z(α) V_z(-α) = I₂`, maps the rest solution `(u, i u)` to an exact on-shell
     Dirac solution at `p = (m cosh α, 0, 0, m sinh α)`, scales the Euclidean `ℂ⁴`
     overlap by `cosh α`, and leaves the mass bilinear `Ψ̄ Φ = Ψ† (-i γ⁰) Φ` invariant.
   - Charge conjugation `Ψ^c = (-J u_R, J u_L)` is an involution, and the antiparticle
     `ω (Ψ_rest(u))^c = -Ψ_rest(J u)` preserves density while reversing spin.
3. **Two-spinor no-signalling and Pauli exchange split**:
   - Any local unitary `U` (`Uᴴ U = I₂`) on particle 1 leaves particle 2's spin
     expectation `tr((U Ψ)ᴴ (U Ψ) (σ·b)ᵀ)` identically unchanged.
   - Exchange `Ψ ↦ Ψᵀ` satisfies `εᵀ = -ε`, `(u ⊗ u)ᵀ = u ⊗ u`, and the singlet overlap
     with a repeated ray `u ⊗ u` vanishes identically.
4. **Discrete dual-step spinor transition probabilities**:
   - An axial step `R_z(θ)` leaves `e_↑` with orthogonal error `0`.
   - A transverse step `R_x(θ)` gives computational weight `cos²(θ/2)` and orthogonal
     error `sin²(θ/2)`.
   - Two perpendicular transverse steps `R_x(θ) R_y(θ) e_↑` and `R_y(θ) R_x(θ) e_↑`
     both yield exact orthogonal error `(1/2) sin² θ` — strictly half the aligned
     two-step error `sin² θ` of `R_x(2θ) e_↑` and strictly below `2 sin²(θ/2)` for
     `0 < θ < π` — while failing to commute for `0 < θ < π`.
5. **Candidate particle-rotor action and Jacobi integral**:
   - Opposite-sign Lagrangian `L = (1/2) φ̇² - (1/2) θ̇² - (m/2)(φ - θ)²` equals
     `(1/2) σ̇ δ̇ - (m/2) δ²`.
   - Along the exact solution `δ(t) = δ₀ + ν t`, `σ(t) = σ₀ + σ̇₀ t - m δ₀ t² - (m ν / 3) t³`,
     the Jacobi integral `E(t) = (1/2) σ̇ δ̇ + (m/2) δ²` is conserved at
     `(1/2) ν σ̇₀ + (m/2) δ₀²` and is indefinite.
   - The same-sign oscillator frequency `√(2m)` matches the Compton frequency `m`
     (for `m ≥ 0`) if and only if `m = 0` or `m = 2`.
6. **Weak-field uniform-sphere interior clock**:
   - Under `U(0) = (3/2) U(R)`, the weak-field center-to-surface clock difference is
     `-(1/2) U(R) = -G M / (2 R c²) < 0`, matching general relativity.
-/

set_option linter.unusedSimpArgs false

open Complex Matrix Real TensorProduct Algebra.TensorProduct

namespace DoubleSpacetimeTheory

/-! ### 1. Square-+1 projectors in `Cl(3,1) ≅ ℍ ⊗ ℍ` -/

/-- Spin projector `P_spin = (1 + e₀ e₁) / 2 = (1 + iI) / 2` in `Bi ≅ Cl(3,1)`. -/
noncomputable def projSpin : Bi := (1 / 2 : ℝ) • (1 + biI)

/-- Right spatial chirality projector `P_R(e₁) = (1 + e₁) / 2` in `Bi ≅ Cl(3,1)`. -/
noncomputable def projRightE1 : Bi := (1 / 2 : ℝ) • (1 + e1)

/-- Commuting off-axis projector `P = ((1 + e₁) / 2) * ((1 + e₀ e₂) / 2)`. -/
noncomputable def projComm : Bi := ((1 / 2 : ℝ) • (1 + e1)) * ((1 / 2 : ℝ) • (1 + biJ))

private lemma e0_mul_e1_eq_biI : e0 * e1 = biI := by
  simp [e0, e1, biI, pure, tmul_mul_tmul, qJ_mul_qK, one_mul]

private lemma e0_mul_e2_eq_biJ : e0 * e2 = biJ := by
  simp [e0, e2, biJ, pure, tmul_mul_tmul, qJ_mul_qK, one_mul]

private lemma biI_anticomm_e1 : biI * e1 = -(e1 * biI) := by
  simp [biI, e1, pure, tmul_mul_tmul, qI_mul_qK, qK_mul_qI, qI_sq, neg_tmul, tmul_neg]

private lemma e1_comm_biJ : e1 * biJ = biJ * e1 := by
  simp [e1, biJ, pure, tmul_mul_tmul, qK_mul_qI, qI_mul_qK, qI_mul_qJ, qJ_mul_qI,
    neg_tmul, tmul_neg, neg_neg]

/-- `P_spin = (1 + e₀ e₁) / 2` is idempotent. -/
theorem projSpin_idempotent :
    e0 * e1 = biI ∧ projSpin * projSpin = projSpin := by
  refine ⟨e0_mul_e1_eq_biI, ?_⟩
  unfold projSpin
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have h : (1 + biI) * (1 + biI) = (2 : ℝ) • (1 + biI) := by
    calc (1 + biI) * (1 + biI)
        = 1 + biI + biI + biI * biI := by noncomm_ring
      _ = 1 + biI + biI + 1 := by rw [biI_sq]
      _ = (2 : ℝ) • (1 + biI) := by rw [two_smul]; abel
  rw [h, smul_smul]
  norm_num

/-- `(P_spin P_R)² = (1/2) (P_spin P_R)` because `e₀ e₁ = iI` and `e₁` anticommute. -/
theorem projSpin_projRightE1_sq_half :
    (projSpin * projRightE1) * (projSpin * projRightE1) =
      (1 / 2 : ℝ) • (projSpin * projRightE1) := by
  unfold projSpin projRightE1
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  have hmid : (1 + biI) * (1 + e1) * ((1 + biI) * (1 + e1)) =
      (2 : ℝ) • ((1 + biI) * (1 + e1)) := by
    have h1 : (1 + biI) * (1 + e1) = 1 + e1 + biI + biI * e1 := by noncomm_ring
    have h2 : e1 * biI = -(biI * e1) := by
      have := congrArg Neg.neg biI_anticomm_e1
      simpa using this.symm
    have h3 : (biI * e1) * (biI * e1) = (-1 : Bi) := by
      calc (biI * e1) * (biI * e1)
          = biI * (e1 * biI) * e1 := by simp only [mul_assoc]
        _ = biI * (-(biI * e1)) * e1 := by rw [h2]
        _ = -((biI * biI) * (e1 * e1)) := by simp only [mul_neg, neg_mul, mul_assoc]
        _ = -1 := by rw [biI_sq, e1_sq]; simp
    have h4 : e1 * (biI * e1) = -biI := by
      calc e1 * (biI * e1)
          = (e1 * biI) * e1 := by simp only [mul_assoc]
        _ = (-(biI * e1)) * e1 := by rw [h2]
        _ = -(biI * (e1 * e1)) := by simp only [neg_mul, mul_assoc]
        _ = -biI := by rw [e1_sq]; simp
    have h5 : (biI * e1) * biI = -e1 := by
      calc (biI * e1) * biI
          = biI * (e1 * biI) := by simp only [mul_assoc]
        _ = biI * (-(biI * e1)) := by rw [h2]
        _ = -((biI * biI) * e1) := by simp only [mul_neg, mul_assoc]
        _ = -e1 := by rw [biI_sq]; simp
    have h6 : biI * (biI * e1) = e1 := by
      rw [← mul_assoc, biI_sq, one_mul]
    have h7 : (biI * e1) * e1 = biI := by
      rw [mul_assoc, e1_sq, mul_one]
    calc (1 + biI) * (1 + e1) * ((1 + biI) * (1 + e1))
        = (1 + e1 + biI + biI * e1) * (1 + e1 + biI + biI * e1) := by rw [h1]
      _ = 1 + e1 + biI + biI * e1 +
          (e1 + e1 * e1 + e1 * biI + e1 * (biI * e1)) +
          (biI + biI * e1 + biI * biI + biI * (biI * e1)) +
          (biI * e1 + (biI * e1) * e1 + (biI * e1) * biI + (biI * e1) * (biI * e1)) := by
            noncomm_ring
      _ = 1 + e1 + biI + biI * e1 +
          (e1 + 1 + -(biI * e1) + -biI) +
          (biI + biI * e1 + 1 + e1) +
          (biI * e1 + biI + -e1 + -1) := by
            rw [e1_sq, biI_sq, h2, h3, h4, h5, h6, h7]
      _ = (2 : ℝ) • (1 + e1 + biI + biI * e1) := by
            rw [two_smul]; abel
      _ = (2 : ℝ) • ((1 + biI) * (1 + e1)) := by rw [h1]
  rw [hmid, smul_smul]
  norm_num

/-- `e₁` and the off-axis boost `e₀ e₂ = iJ` commute and both square to `+1`, so
`P = ((1 + e₁) / 2) * ((1 + e₀ e₂) / 2)` is a genuine idempotent. -/
theorem commuting_projector_idempotent :
    e0 * e2 = biJ ∧ e1 * biJ = biJ * e1 ∧ projComm * projComm = projComm := by
  refine ⟨e0_mul_e2_eq_biJ, e1_comm_biJ, ?_⟩
  unfold projComm
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  have hcomm : (1 + biJ) * (1 + e1) = (1 + e1) * (1 + biJ) := by
    calc (1 + biJ) * (1 + e1)
        = 1 + e1 + biJ + biJ * e1 := by noncomm_ring
      _ = 1 + e1 + biJ + e1 * biJ := by rw [e1_comm_biJ]
      _ = (1 + e1) * (1 + biJ) := by noncomm_ring
  have he1 : (1 + e1) * (1 + e1) = (2 : ℝ) • (1 + e1) := by
    calc (1 + e1) * (1 + e1)
        = 1 + e1 + e1 + e1 * e1 := by noncomm_ring
      _ = 1 + e1 + e1 + 1 := by rw [e1_sq]
      _ = (2 : ℝ) • (1 + e1) := by rw [two_smul]; abel
  have hbiJ : (1 + biJ) * (1 + biJ) = (2 : ℝ) • (1 + biJ) := by
    calc (1 + biJ) * (1 + biJ)
        = 1 + biJ + biJ + biJ * biJ := by noncomm_ring
      _ = 1 + biJ + biJ + 1 := by rw [biJ_sq]
      _ = (2 : ℝ) • (1 + biJ) := by rw [two_smul]; abel
  have hprod : (1 + e1) * (1 + biJ) * ((1 + e1) * (1 + biJ)) =
      (4 : ℝ) • ((1 + e1) * (1 + biJ)) := by
    calc (1 + e1) * (1 + biJ) * ((1 + e1) * (1 + biJ))
        = (1 + e1) * ((1 + biJ) * (1 + e1)) * (1 + biJ) := by simp only [mul_assoc]
      _ = (1 + e1) * ((1 + e1) * (1 + biJ)) * (1 + biJ) := by rw [hcomm]
      _ = ((1 + e1) * (1 + e1)) * ((1 + biJ) * (1 + biJ)) := by simp only [mul_assoc]
      _ = ((2 : ℝ) • (1 + e1)) * ((2 : ℝ) • (1 + biJ)) := by rw [he1, hbiJ]
      _ = (4 : ℝ) • ((1 + e1) * (1 + biJ)) := by
            rw [smul_mul_assoc, mul_smul_comm, smul_smul]; norm_num
  rw [hprod, smul_smul]
  norm_num

/-- The bare pseudoscalar combination `(1 - i) / 2` is not idempotent: `((1 - i)/2)² = -(1/2) i`. -/
theorem pseudoscalar_half_sq :
    ((1 / 2 : ℝ) • ((1 : Bi) - pseudoscalar)) * ((1 / 2 : ℝ) • ((1 : Bi) - pseudoscalar)) =
      (-(1 / 2 : ℝ)) • pseudoscalar := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have h : ((1 : Bi) - pseudoscalar) * ((1 : Bi) - pseudoscalar) = (-2 : ℝ) • pseudoscalar := by
    calc ((1 : Bi) - pseudoscalar) * ((1 : Bi) - pseudoscalar)
        = 1 - pseudoscalar - pseudoscalar + pseudoscalar * pseudoscalar := by noncomm_ring
      _ = 1 - pseudoscalar - pseudoscalar + (-1) := by rw [pseudoscalar_sq]
      _ = -(pseudoscalar + pseudoscalar) := by abel
      _ = (-2 : ℝ) • pseudoscalar := by rw [neg_smul, two_smul]
  rw [h, smul_smul]
  norm_num

/-! ### 2. Dirac dual map `ω = i γ⁵`, longitudinal boost, mass bilinear, and antiparticle -/

/-- The pseudoscalar dual-map matrix `ω = i γ⁵ = diag(i I₂, -i I₂)` on Dirac spinors `ℂ⁴`. -/
def weylOmega : Matrix (Fin 4) (Fin 4) ℂ :=
  !![Complex.I, 0, 0, 0;
     0, Complex.I, 0, 0;
     0, 0, -Complex.I, 0;
     0, 0, 0, -Complex.I]

/-- The Hermitian Dirac adjoint matrix `-i γ⁰` in the Weyl representation. -/
def diracAdjointMat : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, -Complex.I, 0;
     0, 0, 0, -Complex.I;
     Complex.I, 0, 0, 0;
     0, Complex.I, 0, 0]

/-- Assemble a `ℂ⁴` Dirac spinor from upper and lower Weyl blocks `(uL, uR)`. -/
def mkDirac (uL uR : DualSpinor) : Fin 4 → ℂ :=
  ![uL 0, uL 1, uR 0, uR 1]

/-- Rest-frame Dirac solution `Ψ_rest(u) = (u, i u)`. -/
def restDirac (u : DualSpinor) : Fin 4 → ℂ :=
  mkDirac u (fun k => Complex.I * u k)

/-- Longitudinal boost matrix `V_z(α) = cosh(α/2) I₂ + sinh(α/2) σ_z` on `ℂ²`. -/
noncomputable def longBoost2 (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![↑(Real.cosh (α / 2) + Real.sinh (α / 2)), 0;
     0, ↑(Real.cosh (α / 2) - Real.sinh (α / 2))]

/-- Boosted Dirac spinor `Ψ_α(u) = (V_z(α) u, i V_z(-α) u)`. -/
noncomputable def boostedDirac (α : ℝ) (u : DualSpinor) : Fin 4 → ℂ :=
  mkDirac (longBoost2 α *ᵥ u) (fun k => Complex.I * (longBoost2 (-α) *ᵥ u) k)

/-- Dirac Euclidean inner product `Ψ† Φ` on `ℂ⁴`. -/
def diracEuclidInner (Ψ Φ : Fin 4 → ℂ) : ℂ :=
  star (Ψ 0) * Φ 0 + star (Ψ 1) * Φ 1 + star (Ψ 2) * Φ 2 + star (Ψ 3) * Φ 3

/-- Lorentz-invariant Dirac mass bilinear `Ψ̄ Φ = Ψ† (-i γ⁰) Φ`. -/
def diracMassBilinear (Ψ Φ : Fin 4 → ℂ) : ℂ :=
  diracEuclidInner Ψ (diracAdjointMat *ᵥ Φ)

/-- Charge conjugation `Ψ^c = (-J u_R, J u_L)` on `ℂ⁴`. -/
def diracChargeConj (uL uR : DualSpinor) : Fin 4 → ℂ :=
  mkDirac (fun k => -spinFlip uR k) (spinFlip uL)

/-- `ω² = -I₄` and `ω γ(p) = γ(-p) ω = -γ(p) ω`, so the dual map reverses four-momentum
on Dirac spinors. -/
theorem weylOmega_sq_and_reverses_momentum (p₀ p₁ p₂ p₃ : ℝ) :
    weylOmega * weylOmega = -(1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
    weylOmega * weylSlash p₀ p₁ p₂ p₃ = weylSlash (-p₀) (-p₁) (-p₂) (-p₃) * weylOmega ∧
    weylOmega * weylSlash p₀ p₁ p₂ p₃ = -(weylSlash p₀ p₁ p₂ p₃ * weylOmega) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [weylOmega, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [weylOmega, weylSlash, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [weylOmega, weylSlash, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Longitudinal boost properties:
1. `det V_z(α) = 1` and `V_z(α) V_z(-α) = I₂`.
2. `Ψ_α(u)` solves the momentum-space Dirac equation at `p = (m cosh α, 0, 0, m sinh α)`.
3. The Euclidean overlap `Ψ_α(u)† Ψ_α(v)` scales by `cosh α`: `2 cosh α ⟨u, v⟩`.
4. The invariant mass bilinear `Ψ̄_α(u) Ψ_α(v) = 2 ⟨u, v⟩` is independent of `α`. -/
theorem longitudinalBoost_dirac_solution_and_invariance (α m : ℝ) (u v : DualSpinor) :
    Matrix.det (longBoost2 α) = 1 ∧
    longBoost2 α * longBoost2 (-α) = 1 ∧
    weylSlash (m * Real.cosh α) 0 0 (m * Real.sinh α) *ᵥ boostedDirac α u =
      (Complex.I * ↑m) • boostedDirac α u ∧
    diracEuclidInner (boostedDirac α u) (boostedDirac α v) =
      ↑(2 * Real.cosh α) * spinorInner u v ∧
    diracMassBilinear (boostedDirac α u) (boostedDirac α v) =
      (2 : ℂ) * spinorInner u v := by
  set ch := Real.cosh (α / 2)
  set sh := Real.sinh (α / 2)
  have hhyp : ch ^ 2 - sh ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (α / 2)
  have hneg : (-α) / 2 = -(α / 2) := by ring
  have hcosh2 : Real.cosh α = ch ^ 2 + sh ^ 2 := by
    have h := Real.cosh_two_mul (α / 2)
    have harg : 2 * (α / 2) = α := by ring
    rw [harg] at h
    nlinarith [h, hhyp]
  have hsinh2 : Real.sinh α = 2 * sh * ch := by
    have h := Real.sinh_two_mul (α / 2)
    have harg : 2 * (α / 2) = α := by ring
    rw [harg] at h
    linarith
  set a : ℂ := ↑(ch + sh)
  set b : ℂ := ↑(ch - sh)
  set c2 : ℂ := ↑(2 * Real.cosh α)
  set mc : ℂ := ↑(m * Real.cosh α)
  set ms : ℂ := ↑(m * Real.sinh α)
  have haddC : a * b = 1 := by
    have hR : (ch + sh) * (ch - sh) = 1 := by nlinarith [hhyp]
    dsimp only [a, b]; exact_mod_cast hR
  have hsumC : a ^ 2 + b ^ 2 = c2 := by
    have hR : (ch + sh) ^ 2 + (ch - sh) ^ 2 = 2 * Real.cosh α := by nlinarith [hcosh2]
    dsimp only [a, b, c2]; exact_mod_cast hR
  have hplusC : (mc + ms) * b = ↑m * a := by
    have hR : (m * Real.cosh α + m * Real.sinh α) * (ch - sh) = m * (ch + sh) := by
      have h1 : Real.cosh α + Real.sinh α = (ch + sh) ^ 2 := by nlinarith [hcosh2, hsinh2]
      have h2 : (ch + sh) * (ch - sh) = 1 := by nlinarith [hhyp]
      calc (m * Real.cosh α + m * Real.sinh α) * (ch - sh)
          = m * ((Real.cosh α + Real.sinh α) * (ch - sh)) := by ring
        _ = m * ((ch + sh) ^ 2 * (ch - sh)) := by rw [h1]
        _ = m * ((ch + sh) * ((ch + sh) * (ch - sh))) := by ring
        _ = m * (ch + sh) := by rw [h2, mul_one]
    dsimp only [a, b, mc, ms]; exact_mod_cast hR
  have hminusC : (mc - ms) * a = ↑m * b := by
    have hR : (m * Real.cosh α - m * Real.sinh α) * (ch + sh) = m * (ch - sh) := by
      have h1 : Real.cosh α - Real.sinh α = (ch - sh) ^ 2 := by nlinarith [hcosh2, hsinh2]
      have h2 : (ch + sh) * (ch - sh) = 1 := by nlinarith [hhyp]
      calc (m * Real.cosh α - m * Real.sinh α) * (ch + sh)
          = m * ((Real.cosh α - Real.sinh α) * (ch + sh)) := by ring
        _ = m * ((ch - sh) ^ 2 * (ch + sh)) := by rw [h1]
        _ = m * ((ch - sh) * ((ch + sh) * (ch - sh))) := by ring
        _ = m * (ch - sh) := by rw [h2, mul_one]
    dsimp only [a, b, mc, ms]; exact_mod_cast hR
  have ha_star : star a = a := Complex.conj_ofReal _
  have hb_star : star b = b := Complex.conj_ofReal _
  have hbp : longBoost2 α = !![a, 0; 0, b] := rfl
  have hbm : longBoost2 (-α) = !![b, 0; 0, a] := by
    have h00 : Real.cosh ((-α) / 2) + Real.sinh ((-α) / 2) = ch - sh := by
      rw [hneg, Real.cosh_neg, Real.sinh_neg]; ring
    have h11 : Real.cosh ((-α) / 2) - Real.sinh ((-α) / 2) = ch + sh := by
      rw [hneg, Real.cosh_neg, Real.sinh_neg]; ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [longBoost2, h00, h11, a, b, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one]
  have hslash : weylSlash (m * Real.cosh α) 0 0 (m * Real.sinh α) =
      !![0, 0, mc + ms, 0;
         0, 0, 0, mc - ms;
         -mc + ms, 0, 0, 0;
         0, -mc - ms, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [weylSlash, mc, ms]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hbp]
    simp [Matrix.det_fin_two, haddC]
  · rw [hbp, hbm]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, haddC, mul_comm]
  · rw [hslash]
    ext k
    fin_cases k <;>
      simp [boostedDirac, mkDirac, hbp, hbm, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, Fin.sum_univ_two]
    · linear_combination Complex.I * u 0 * hplusC
    · linear_combination Complex.I * u 1 * hminusC
    · linear_combination -u 0 * hminusC - ↑m * b * u 0 * Complex.I_sq
    · linear_combination -u 1 * hplusC - ↑m * a * u 1 * Complex.I_sq
  · simp [diracEuclidInner, boostedDirac, mkDirac, hbp, hbm, spinorInner, ha_star, hb_star,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination
      ((starRingEnd ℂ) (u 0) * v 0 + (starRingEnd ℂ) (u 1) * v 1) * hsumC
      - (b ^ 2 * (starRingEnd ℂ) (u 0) * v 0 + a ^ 2 * (starRingEnd ℂ) (u 1) * v 1) * Complex.I_sq
  · simp [diracMassBilinear, diracEuclidInner, diracAdjointMat, boostedDirac, mkDirac,
      hbp, hbm, spinorInner, ha_star, hb_star, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Fin.sum_univ_two]
    linear_combination
      2 * ((starRingEnd ℂ) (u 0) * v 0 + (starRingEnd ℂ) (u 1) * v 1) * haddC
      - 2 * a * b * ((starRingEnd ℂ) (u 0) * v 0 + (starRingEnd ℂ) (u 1) * v 1) * Complex.I_sq

/-- Charge conjugation is an involution, and the antiparticle map `Ψ ↦ ω Ψ^c` carries the
rest solution `Ψ_rest(u)` to `-Ψ_rest(J u)`, preserving the Born density `Ψ† Ψ`. -/
theorem chargeConj_invol_and_antiparticle_rest (uL uR u : DualSpinor) :
    diracChargeConj (fun k => -spinFlip uR k) (spinFlip uL) = mkDirac uL uR ∧
    weylOmega *ᵥ diracChargeConj u (fun k => Complex.I * u k) = -restDirac (spinFlip u) ∧
    diracEuclidInner (weylOmega *ᵥ diracChargeConj u (fun k => Complex.I * u k))
      (weylOmega *ᵥ diracChargeConj u (fun k => Complex.I * u k)) =
      diracEuclidInner (restDirac u) (restDirac u) := by
  have hanti : weylOmega *ᵥ diracChargeConj u (fun k => Complex.I * u k) =
      -restDirac (spinFlip u) := by
    ext k
    fin_cases k <;>
      simp [weylOmega, diracChargeConj, restDirac, mkDirac, spinFlip, Matrix.mulVec,
        dotProduct, Fin.sum_univ_four]
    all_goals ring_nf
    all_goals rw [Complex.I_sq]
    all_goals ring
  refine ⟨?_, hanti, ?_⟩
  · ext k
    fin_cases k <;> simp [diracChargeConj, mkDirac, spinFlip]
  · rw [hanti]
    simp [diracEuclidInner, restDirac, mkDirac, spinFlip]
    ring

/-! ### 3. Two-spinor no-signalling and Pauli exchange split -/

/-- Exact no-signalling theorem: applying any local unitary rotor `U` (`Uᴴ U = 1`) on
particle 1 leaves every spin expectation of particle 2 identically unchanged. -/
theorem twoSpinor_no_signalling (U Ψ : TwoSpinor) (hU : Uᴴ * U = 1) (b₁ b₂ b₃ : ℝ) :
    Matrix.trace ((U * Ψ)ᴴ * (U * Ψ) * (pauliDot b₁ b₂ b₃)ᵀ) =
      Matrix.trace (Ψᴴ * Ψ * (pauliDot b₁ b₂ b₃)ᵀ) := by
  have h1 : (U * Ψ)ᴴ * (U * Ψ) = Ψᴴ * Ψ := by
    calc (U * Ψ)ᴴ * (U * Ψ)
        = (Ψᴴ * Uᴴ) * (U * Ψ) := by rw [Matrix.conjTranspose_mul]
      _ = Ψᴴ * (Uᴴ * U) * Ψ := by simp only [Matrix.mul_assoc]
      _ = Ψᴴ * 1 * Ψ := by rw [hU]
      _ = Ψᴴ * Ψ := by simp
  rw [h1]

/-- Exchange `Ψ ↦ Ψᵀ` splits the two-spinor space: the singlet is antisymmetric
(`εᵀ = -ε`), every repeated-ray product `u ⊗ u` is symmetric (`(u ⊗ u)ᵀ = u ⊗ u`),
and the Frobenius inner product `tr(εᴴ (u ⊗ u))` vanishes identically. -/
theorem twoSpinor_exchange_pauli_exclusion (u : DualSpinor) :
    singletᵀ = -singlet ∧
    (prodState u u)ᵀ = prodState u u ∧
    Matrix.trace (singletᴴ * prodState u u) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [singlet]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [prodState, mul_comm]
  · simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, singlet, prodState]
    ring

/-! ### 4. Discrete dual-step spinor transition probabilities -/

/-- Elementary axial step `R_z(θ) e_↑` preserves computational weight `1` with zero
orthogonal flip probability, while a transverse step `R_x(θ) e_↑` gives computational
weight `cos²(θ/2)` and orthogonal flip probability `sin²(θ/2)`. -/
theorem discreteStep_axial_and_transverse (θ : ℝ) :
    Complex.normSq ((su2Rotor θ 0 0 1 *ᵥ spinUp) 0) = 1 ∧
    Complex.normSq ((su2Rotor θ 0 0 1 *ᵥ spinUp) 1) = 0 ∧
    Complex.normSq ((su2Rotor θ 1 0 0 *ᵥ spinUp) 0) = Real.cos (θ / 2) ^ 2 ∧
    Complex.normSq ((su2Rotor θ 1 0 0 *ᵥ spinUp) 1) = Real.sin (θ / 2) ^ 2 := by
  set c := Real.cos (θ / 2)
  set s := Real.sin (θ / 2)
  have hsc : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
  have hRz : su2Rotor θ 0 0 1 = !![(↑c : ℂ) - Complex.I * ↑s, 0; 0, (↑c : ℂ) + Complex.I * ↑s] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [su2Rotor, c, s]
  have hRx : su2Rotor θ 1 0 0 = !![(↑c : ℂ), -Complex.I * ↑s; -Complex.I * ↑s, (↑c : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [su2Rotor, c, s]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hRz]
    simp only [spinUp, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    nlinarith [hsc]
  · rw [hRz]
    simp [spinUp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [hRx]
    simp only [spinUp, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  · rw [hRx]
    simp only [spinUp, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero, Complex.normSq_apply,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

/-- Two perpendicular transverse steps `R_x(θ) R_y(θ) e_↑` and `R_y(θ) R_x(θ) e_↑`:
1. Both yield exact orthogonal error `(1/2) sin² θ`.
2. That error is strictly half the aligned two-step error `sin² θ` of `R_x(2θ) e_↑`.
3. For `0 < θ < π`, it is strictly below `2 sin²(θ/2)` (twice one step) and the two
   orders do not commute (`R_x(θ) R_y(θ) e_↑ ≠ R_y(θ) R_x(θ) e_↑`). -/
theorem discreteStep_perp_vs_aligned_half_error (θ : ℝ) :
    Complex.normSq ((su2Rotor θ 1 0 0 *ᵥ (su2Rotor θ 0 1 0 *ᵥ spinUp)) 1) =
      (1 / 2 : ℝ) * Real.sin θ ^ 2 ∧
    Complex.normSq ((su2Rotor θ 0 1 0 *ᵥ (su2Rotor θ 1 0 0 *ᵥ spinUp)) 1) =
      (1 / 2 : ℝ) * Real.sin θ ^ 2 ∧
    Complex.normSq ((su2Rotor (2 * θ) 1 0 0 *ᵥ spinUp) 1) = Real.sin θ ^ 2 ∧
    (0 < θ → θ < π →
      (1 / 2 : ℝ) * Real.sin θ ^ 2 < 2 * Real.sin (θ / 2) ^ 2 ∧
      su2Rotor θ 1 0 0 *ᵥ (su2Rotor θ 0 1 0 *ᵥ spinUp) ≠
        su2Rotor θ 0 1 0 *ᵥ (su2Rotor θ 1 0 0 *ᵥ spinUp)) := by
  set c := Real.cos (θ / 2)
  set s := Real.sin (θ / 2)
  have hsin : Real.sin θ = 2 * s * c := by
    have h := Real.sin_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at h
  have hRx : su2Rotor θ 1 0 0 = !![(↑c : ℂ), -Complex.I * ↑s; -Complex.I * ↑s, (↑c : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [su2Rotor, c, s]
  have hRy : su2Rotor θ 0 1 0 = !![(↑c : ℂ), -(↑s : ℂ); (↑s : ℂ), (↑c : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [su2Rotor, c, s]
  have hRx2 : su2Rotor (2 * θ) 1 0 0 =
      !![(↑(Real.cos θ) : ℂ), -Complex.I * ↑(Real.sin θ);
         -Complex.I * ↑(Real.sin θ), (↑(Real.cos θ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [su2Rotor, show 2 * θ / 2 = θ by ring]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hRx, hRy]
    simp only [spinUp, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    rw [hsin]; ring
  · rw [hRx, hRy]
    simp only [spinUp, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    rw [hsin]; ring
  · rw [hRx2]
    simp only [spinUp, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero, Complex.normSq_apply,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · intro h0 hpi
    have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hs_sq : 0 < s ^ 2 := sq_pos_of_pos hs_pos
    have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
    refine ⟨?_, ?_⟩
    · rw [hsin]
      have : (1 / 2 : ℝ) * (2 * s * c) ^ 2 = 2 * s ^ 2 * c ^ 2 := by ring
      rw [this]
      nlinarith
    · intro heq
      rw [hRx, hRy] at heq
      have h0eq := congrArg Complex.im (congrFun heq 0)
      simp only [spinUp, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero, Complex.add_im,
        Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im] at h0eq
      nlinarith [hs_sq]

/-! ### 5. Candidate particle-rotor action and Jacobi integral -/

/-- Opposite-sign single-axis Lagrangian in `(φ̇, θ̇)` equals the mixed form
`(1/2) σ̇ δ̇ - (m/2) δ²` with `σ = φ + θ` and `δ = φ - θ`. -/
theorem oppositeSign_lagrangian_mixed (φd θd φ θ m : ℝ) :
    (1 / 2 : ℝ) * φd ^ 2 - (1 / 2 : ℝ) * θd ^ 2 - (m / 2) * (φ - θ) ^ 2 =
      (1 / 2 : ℝ) * (φd + θd) * (φd - θd) - (m / 2) * (φ - θ) ^ 2 := by
  ring

/-- Along the exact Euler–Lagrange solution `δ(t) = δ₀ + ν t`,
`σ(t) = σ₀ + σd₀ t - m δ₀ t² - (m ν / 3) t³` (with velocities `δ̇(t) = ν` and
`σ̇(t) = σd₀ - 2 m δ₀ t - m ν t²`), the Jacobi integral `E(t) = (1/2) σ̇ δ̇ + (m/2) δ²`
is strictly conserved at `(1/2) ν σd₀ + (m/2) δ₀²` for every `t`, and is indefinite. -/
theorem oppositeSign_jacobi_conserved_and_indefinite (δ₀ ν σd₀ m t : ℝ) :
    let δ := δ₀ + ν * t
    let σd := σd₀ - 2 * m * δ₀ * t - m * ν * t ^ 2
    (1 / 2 : ℝ) * σd * ν + (m / 2) * δ ^ 2 = (1 / 2 : ℝ) * ν * σd₀ + (m / 2) * δ₀ ^ 2 ∧
    ((1 / 2 : ℝ) * (0 : ℝ) ^ 2 - (1 / 2 : ℝ) * (1 : ℝ) ^ 2 + (m / 2) * (0 : ℝ) ^ 2 < 0) ∧
    (0 < m →
      0 < (1 / 2 : ℝ) * (0 : ℝ) ^ 2 - (1 / 2 : ℝ) * (0 : ℝ) ^ 2 + (m / 2) * (1 : ℝ) ^ 2) := by
  refine ⟨by ring, by norm_num, fun hm => by linarith⟩

/-- In the same-sign working oscillator `L₊ = (1/2)(φ̇² + θ̇²) - (m/2)(φ - θ)²`,
the oscillation frequency `√(2 m)` meets the Compton frequency `m` (for `m ≥ 0`)
if and only if `m = 0` or `m = 2`. -/
theorem sameSign_oscillator_freq_eq_compton_iff {m : ℝ} (hm : 0 ≤ m) :
    Real.sqrt (2 * m) = m ↔ m = 0 ∨ m = 2 := by
  constructor
  · intro h
    have hsq : Real.sqrt (2 * m) ^ 2 = m ^ 2 := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (by linarith)] at hsq
    have hfac : m * (m - 2) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with rfl | h2
    · exact Or.inl rfl
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl)
    · simp
    · rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-! ### 6. Weak-field uniform-sphere interior clock comparison -/

/-- For a uniform sphere with surface potential `U_R = G M / (R c²)`, `U(0) = (3/2) U_R`,
so the weak-field center-to-surface clock difference `(1 - U(0)) - (1 - U_R)` equals
`-(1/2) U_R`, agreeing with general relativity through first post-Newtonian order. -/
theorem uniform_interior_weak_clock_retardation {rₛ R : ℝ} (hrₛ : 0 < rₛ) (hR : 0 < R) :
    (1 - uniformU rₛ R 0) - (1 - uniformU rₛ R R) = -(rₛ / (4 * R)) ∧
    (1 - uniformU rₛ R 0) - (1 - uniformU rₛ R R) < 0 := by
  rw [uniformU_at_center, uniformU_at_surface hR.ne']
  have heq : (1 - 3 * rₛ / (4 * R)) - (1 - rₛ / (2 * R)) = -(rₛ / (4 * R)) := by ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos : 0 < rₛ / (4 * R) := by positivity
  linarith

end DoubleSpacetimeTheory
