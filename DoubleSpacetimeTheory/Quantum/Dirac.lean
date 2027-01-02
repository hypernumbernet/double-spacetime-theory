import DoubleSpacetimeTheory.Quantum.QuantumGravity
import DoubleSpacetimeTheory.Algebra.GaussianMatrix
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Full Dirac sector verification: Weyl matrices, SL(2,ℂ) covariance, polar decomposition,
# Gordon identity, spacetime Dirac equation, chart CCR, minimal EM coupling, and antiparticle

This module verifies every mathematical theorem in Section 4 (`The Dirac Equation from the
Clifford Square`) of `papers/dst-quantum-gravity.tex`.
-/

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

open Complex Matrix Real

namespace DoubleSpacetimeTheory

/-! ### 1. Grade-1 Weyl matrices, Clifford relations, and general on-shell solutions -/

/-- The four grade-1 Weyl Dirac matrices `γ⁰, γ¹, γ², γ³` of signature `(-,+,+,+)`. -/
def weylGamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => !![0, 0, 1, 0;
            0, 0, 0, 1;
            -1, 0, 0, 0;
            0, -1, 0, 0]
  | 1 => !![0, 0, 0, 1;
            0, 0, 1, 0;
            0, 1, 0, 0;
            1, 0, 0, 0]
  | 2 => !![0, 0, 0, -Complex.I;
            0, 0, Complex.I, 0;
            0, -Complex.I, 0, 0;
            Complex.I, 0, 0, 0]
  | 3 => !![0, 0, 1, 0;
            0, 0, 0, -1;
            1, 0, 0, 0;
            0, -1, 0, 0]

/-- Minkowski metric `η = diag(-1, +1, +1, +1)`. -/
def minkEta : Fin 4 → Fin 4 → ℝ
  | 0, 0 => -1
  | 1, 1 => 1
  | 2, 2 => 1
  | 3, 3 => 1
  | _, _ => 0

/-- Chirality operator `γ⁵ = diag(I₂, -I₂)` in the Weyl representation. -/
def weylGamma5 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, -1, 0;
     0, 0, 0, -1]

/-- Explicit closed forms of the four anti-Hermitian current matrices `(-i γ⁰) γ^μ`. -/
private def currentMat : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => !![Complex.I, 0, 0, 0; 0, Complex.I, 0, 0; 0, 0, Complex.I, 0; 0, 0, 0, Complex.I]
  | 1 => !![0, -Complex.I, 0, 0; -Complex.I, 0, 0, 0; 0, 0, 0, Complex.I; 0, 0, Complex.I, 0]
  | 2 => !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]
  | 3 => !![-Complex.I, 0, 0, 0; 0, Complex.I, 0, 0; 0, 0, Complex.I, 0; 0, 0, 0, -Complex.I]

/-- Gaussian-integer lifts of the Weyl/Dirac constant matrices for fast kernel `decide`. -/
def weylGammaG : Fin 4 → Mat4G
  | 0 => Matrix.of fun i j => match i, j with
      | 0, 2 => 1 | 1, 3 => 1 | 2, 0 => -1 | 3, 1 => -1 | _, _ => 0
  | 1 => Matrix.of fun i j => match i, j with
      | 0, 3 => 1 | 1, 2 => 1 | 2, 1 => 1 | 3, 0 => 1 | _, _ => 0
  | 2 => Matrix.of fun i j => match i, j with
      | 0, 3 => -GInt.I | 1, 2 => GInt.I | 2, 1 => -GInt.I | 3, 0 => GInt.I | _, _ => 0
  | 3 => Matrix.of fun i j => match i, j with
      | 0, 2 => 1 | 1, 3 => -1 | 2, 0 => 1 | 3, 1 => -1 | _, _ => 0

def weylGamma5G : Mat4G := Matrix.of fun i j => match i, j with
  | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => -1 | 3, 3 => -1 | _, _ => 0

def diracAdjointMatG : Mat4G := Matrix.of fun i j => match i, j with
  | 0, 2 => -GInt.I | 1, 3 => -GInt.I | 2, 0 => GInt.I | 3, 1 => GInt.I | _, _ => 0

def weylOmegaG : Mat4G := Matrix.of fun i j => match i, j with
  | 0, 0 => GInt.I | 1, 1 => GInt.I | 2, 2 => -GInt.I | 3, 3 => -GInt.I | _, _ => 0

private def currentMatG : Fin 4 → Mat4G
  | 0 => Matrix.of fun i j => match i, j with
      | 0, 0 => GInt.I | 1, 1 => GInt.I | 2, 2 => GInt.I | 3, 3 => GInt.I | _, _ => 0
  | 1 => Matrix.of fun i j => match i, j with
      | 0, 1 => -GInt.I | 1, 0 => -GInt.I | 2, 3 => GInt.I | 3, 2 => GInt.I | _, _ => 0
  | 2 => Matrix.of fun i j => match i, j with
      | 0, 1 => -1 | 1, 0 => 1 | 2, 3 => 1 | 3, 2 => -1 | _, _ => 0
  | 3 => Matrix.of fun i j => match i, j with
      | 0, 0 => -GInt.I | 1, 1 => GInt.I | 2, 2 => GInt.I | 3, 3 => -GInt.I | _, _ => 0

lemma weylGamma_eq_castG4 (μ : Fin 4) : weylGamma μ = castG4 (weylGammaG μ) := by
  fin_cases μ <;> gmat4_lift

lemma weylGamma5_eq_castG4 : weylGamma5 = castG4 weylGamma5G := by gmat4_lift

lemma diracAdjointMat_eq_castG4 : diracAdjointMat = castG4 diracAdjointMatG := by gmat4_lift

lemma weylOmega_eq_castG4 : weylOmega = castG4 weylOmegaG := by gmat4_lift

private lemma currentMat_eq_castG4 (μ : Fin 4) : currentMat μ = castG4 (currentMatG μ) := by
  fin_cases μ <;> gmat4_lift

/-- Fast `Finset`-free kernel `rfl` tactic for constant 4×4 Weyl/Dirac matrix identities. -/
local macro "dirac_gmat_decide" : tactic =>
  `(tactic| (
    simp only [weylGamma_eq_castG4, weylGamma5_eq_castG4, diracAdjointMat_eq_castG4,
      currentMat_eq_castG4, weylOmega_eq_castG4,
      zero_eq_castG4, one_eq_castG4, castG4_neg, castG4_add, castG4_sub, castG4_mul,
      castG4_conjTranspose, castG4_smul_I, castG4_smul_neg_I, castG4_smul_neg_one,
      castG4_smul_one, castG4_smul_two, castG4_smul_zero]
    exact castG4_eq_of_eq4G rfl))

private lemma diracAdjointMat_mul_weylGamma_eq (μ : Fin 4) :
    diracAdjointMat * weylGamma μ = currentMat μ := by
  fin_cases μ <;> dirac_gmat_decide

/-- `γ(p) = p₀ γ⁰ + p₁ γ¹ + p₂ γ² + p₃ γ³`. -/
lemma weylSlash_eq_sum_gamma' (p₀ p₁ p₂ p₃ : ℝ) :
    weylSlash p₀ p₁ p₂ p₃ =
      (p₀ : ℂ) • weylGamma 0 + (p₁ : ℂ) • weylGamma 1 +
      (p₂ : ℂ) • weylGamma 2 + (p₃ : ℂ) • weylGamma 3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weylSlash, weylGamma] <;> ring

lemma weylSlash_eq_sum_gamma (p : Fin 4 → ℝ) :
    weylSlash (p 0) (p 1) (p 2) (p 3) =
      (p 0 : ℂ) • weylGamma 0 + (p 1 : ℂ) • weylGamma 1 +
      (p 2 : ℂ) • weylGamma 2 + (p 3 : ℂ) • weylGamma 3 :=
  weylSlash_eq_sum_gamma' (p 0) (p 1) (p 2) (p 3)

private lemma weylGamma_sq (μ : Fin 4) :
    weylGamma μ * weylGamma μ = ((minkEta μ μ : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  match μ with
  | 0 => simp only [minkEta, Complex.ofReal_neg, Complex.ofReal_one]; dirac_gmat_decide
  | 1 => simp only [minkEta, Complex.ofReal_one]; dirac_gmat_decide
  | 2 => simp only [minkEta, Complex.ofReal_one]; dirac_gmat_decide
  | 3 => simp only [minkEta, Complex.ofReal_one]; dirac_gmat_decide

private lemma weylGamma_anticomm_lt {μ ν : Fin 4} (h : μ < ν) :
    weylGamma μ * weylGamma ν + weylGamma ν * weylGamma μ = 0 := by
  fin_cases μ <;> fin_cases ν <;> simp at h <;> dirac_gmat_decide

/-- Exact Clifford anticommutator `{γ^μ, γ^ν} = 2 η^{μν} I₄` in signature `(-,+,+,+)`. -/
theorem weylGamma_clifford (μ ν : Fin 4) :
    weylGamma μ * weylGamma ν + weylGamma ν * weylGamma μ =
      ((2 * minkEta μ ν : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rcases lt_trichotomy μ ν with hlt | rfl | hgt
  · rw [weylGamma_anticomm_lt hlt]
    have hne : μ ≠ ν := ne_of_lt hlt
    have h0 : minkEta μ ν = 0 := by fin_cases μ <;> fin_cases ν <;> simp_all [minkEta]
    rw [h0]; simp
  · rw [weylGamma_sq μ, ← two_smul ℂ, smul_smul]; push_cast; rfl
  · rw [add_comm, weylGamma_anticomm_lt hgt]
    have h0 : minkEta μ ν = 0 := by fin_cases μ <;> fin_cases ν <;> simp_all [minkEta]
    rw [h0]; simp

/-- `γ⁵` squares to `I₄`, anticommutes with `γ(p)`, and maps mass-`m` solutions to mass-`(-m)`. -/
theorem weylGamma5_properties (p₀ p₁ p₂ p₃ m : ℝ) (Ψ : Fin 4 → ℂ) :
    weylGamma5 * weylGamma5 = 1 ∧
    weylGamma5 * weylSlash p₀ p₁ p₂ p₃ = -(weylSlash p₀ p₁ p₂ p₃ * weylGamma5) ∧
    (weylSlash p₀ p₁ p₂ p₃ *ᵥ Ψ = (Complex.I * ↑m) • Ψ →
      weylSlash p₀ p₁ p₂ p₃ *ᵥ (weylGamma5 *ᵥ Ψ) = (Complex.I * ↑(-m)) • (weylGamma5 *ᵥ Ψ)) := by
  have hsq : weylGamma5 * weylGamma5 = 1 := by dirac_gmat_decide
  have hanti : weylGamma5 * weylSlash p₀ p₁ p₂ p₃ = -(weylSlash p₀ p₁ p₂ p₃ * weylGamma5) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [weylGamma5, weylSlash, Matrix.mul_apply, Fin.sum_univ_four]
  refine ⟨hsq, hanti, ?_⟩
  intro hsol
  have hcomm : weylSlash p₀ p₁ p₂ p₃ * weylGamma5 = -(weylGamma5 * weylSlash p₀ p₁ p₂ p₃) := by
    rw [hanti, neg_neg]
  rw [Matrix.mulVec_mulVec, hcomm, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hsol,
    Matrix.mulVec_smul, ← neg_smul]
  congr 1; push_cast; ring

/-- Every nonzero solution of `γ(p) Ψ = i m Ψ` lies automatically on the mass shell `Q31(p) = -m²`. -/
theorem dirac_nonzero_on_shell (p₀ p₁ p₂ p₃ m : ℝ) (Ψ : Fin 4 → ℂ)
    (hΨ : Ψ ≠ 0) (hsol : weylSlash p₀ p₁ p₂ p₃ *ᵥ Ψ = (Complex.I * ↑m) • Ψ) :
    Q31 ![p₀, p₁, p₂, p₃] = -(m ^ 2) := by
  have hsq := (weylSlash_dirac_factorization p₀ p₁ p₂ p₃ m 0 0).1
  have h1 : (↑(Q31 ![p₀, p₁, p₂, p₃]) : ℂ) • Ψ = (-(↑m : ℂ) ^ 2) • Ψ := by
    have hL : (weylSlash p₀ p₁ p₂ p₃ * weylSlash p₀ p₁ p₂ p₃) *ᵥ Ψ =
        (↑(Q31 ![p₀, p₁, p₂, p₃]) : ℂ) • Ψ := by
      rw [hsq, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hR : (weylSlash p₀ p₁ p₂ p₃ * weylSlash p₀ p₁ p₂ p₃) *ᵥ Ψ =
        (-(↑m : ℂ) ^ 2) • Ψ := by
      rw [← Matrix.mulVec_mulVec, hsol, Matrix.mulVec_smul, hsol, smul_smul]
      congr 1; linear_combination (↑m : ℂ) ^ 2 * Complex.I_sq
    exact hL.symm.trans hR
  have hsub : ((↑(Q31 ![p₀, p₁, p₂, p₃]) : ℂ) - (-(↑m : ℂ) ^ 2)) • Ψ = 0 := by
    rw [sub_smul, h1, sub_self]
  rcases smul_eq_zero.mp hsub with hcoeff | hzero
  · have heqC : (↑(Q31 ![p₀, p₁, p₂, p₃]) : ℂ) = ↑(-(m ^ 2)) := by
      push_cast; exact sub_eq_zero.mp hcoeff
    exact Complex.ofReal_injective heqC
  · exact (hΨ hzero).elim

/-- Upper and lower `2 × 2` momentum slash blocks `p̂ = p₀ I + p·σ` and `p̃ = -p₀ I + p·σ`. -/
def momHat (p₀ p₁ p₂ p₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![↑p₀ + ↑p₃, ↑p₁ - Complex.I * ↑p₂;
     ↑p₁ + Complex.I * ↑p₂, ↑p₀ - ↑p₃]

def momTilde (p₀ p₁ p₂ p₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-↑p₀ + ↑p₃, ↑p₁ - Complex.I * ↑p₂;
     ↑p₁ + Complex.I * ↑p₂, -↑p₀ - ↑p₃]

/-- `p̂ p̃ = p̃ p̂ = Q31(p) I₂` and `det p̂ = -Q31(p)`. -/
theorem momHat_momTilde_identities (p₀ p₁ p₂ p₃ : ℝ) :
    momHat p₀ p₁ p₂ p₃ * momTilde p₀ p₁ p₂ p₃ = (↑(Q31 ![p₀, p₁, p₂, p₃]) : ℂ) • 1 ∧
    momTilde p₀ p₁ p₂ p₃ * momHat p₀ p₁ p₂ p₃ = (↑(Q31 ![p₀, p₁, p₂, p₃]) : ℂ) • 1 ∧
    Matrix.det (momHat p₀ p₁ p₂ p₃) = -(↑(Q31 ![p₀, p₁, p₂, p₃]) : ℂ) := by
  rw [Q31_expand]
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [momHat, momTilde, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [momHat, momTilde, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq]
  · simp [momHat, Matrix.det_fin_two]
    ring_nf; simp [Complex.I_sq]; ring

/-- General on-shell Dirac solution: for `Q31(p) = -m²` (`m ≠ 0`), `(u, l)` solves
`γ(p)(u, l) = i m (u, l)` if and only if `l = (i m)⁻¹ p̃ u`. -/
theorem dirac_general_onshell_iff (p₀ p₁ p₂ p₃ m : ℝ) (hm : m ≠ 0)
    (hshell : Q31 ![p₀, p₁, p₂, p₃] = -(m ^ 2)) (u l : DualSpinor) :
    weylSlash p₀ p₁ p₂ p₃ *ᵥ mkDirac u l = (Complex.I * ↑m) • mkDirac u l ↔
      l = (Complex.I * ↑m)⁻¹ • (momTilde p₀ p₁ p₂ p₃ *ᵥ u) := by
  have him : (Complex.I * ↑m : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hm)
  have hblock : weylSlash p₀ p₁ p₂ p₃ *ᵥ mkDirac u l =
      mkDirac (momHat p₀ p₁ p₂ p₃ *ᵥ l) (momTilde p₀ p₁ p₂ p₃ *ᵥ u) := by
    ext k; fin_cases k <;>
      simp [weylSlash, mkDirac, momHat, momTilde, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, Fin.sum_univ_two]
  have hsmul : (Complex.I * ↑m) • mkDirac u l =
      mkDirac ((Complex.I * ↑m) • u) ((Complex.I * ↑m) • l) := by
    ext k; fin_cases k <;> simp [mkDirac]
  constructor
  · intro h
    rw [hblock, hsmul] at h
    have hlow : momTilde p₀ p₁ p₂ p₃ *ᵥ u = (Complex.I * ↑m) • l := by
      ext k; fin_cases k
      · simpa [mkDirac] using congrFun h 2
      · simpa [mkDirac] using congrFun h 3
    rw [hlow, smul_smul, inv_mul_cancel₀ him, one_smul]
  · intro hl
    subst hl
    rw [hblock, hsmul]
    have hprod := (momHat_momTilde_identities p₀ p₁ p₂ p₃).1
    rw [hshell] at hprod
    have hup : momHat p₀ p₁ p₂ p₃ *ᵥ ((Complex.I * ↑m)⁻¹ • (momTilde p₀ p₁ p₂ p₃ *ᵥ u)) =
        (Complex.I * ↑m) • u := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hprod, Matrix.smul_mulVec, Matrix.one_mulVec,
        smul_smul]
      congr 1
      have hsq : (Complex.I * ↑m) * (Complex.I * ↑m) = (↑(-(m ^ 2)) : ℂ) := by
        push_cast; linear_combination (↑m : ℂ) ^ 2 * Complex.I_sq
      rw [← hsq, inv_mul_cancel_left₀ him]
    have hlo : momTilde p₀ p₁ p₂ p₃ *ᵥ u =
        (Complex.I * ↑m) • ((Complex.I * ↑m)⁻¹ • (momTilde p₀ p₁ p₂ p₃ *ᵥ u)) := by
      rw [smul_smul, mul_inv_cancel₀ him, one_smul]
    rw [hup, ← hlo]

/-! ### 2. Dirac current, boosted current, and corrected Clifford contraction `p_μ j^μ = +i m Ψ̄ Φ` -/

/-- Dirac four-current `j^μ(Ψ, Φ) = Ψ̄ γ^μ Φ = Ψ† (-i γ⁰) γ^μ Φ`. -/
def diracFourCurrent (Ψ Φ : Fin 4 → ℂ) (μ : Fin 4) : ℂ :=
  diracEuclidInner Ψ ((diracAdjointMat * weylGamma μ) *ᵥ Φ)

/-- Explicit components of the boosted Dirac current `j^μ(Ψ_α(u), Ψ_α(v))`:
`j^μ = i (Ψ̄ Φ) (cosh α, 0, 0, -sinh α)`, and the Clifford contraction equals
`p_μ j^μ = +i m (Ψ̄ Φ)`. -/
theorem boostedDirac_current_and_contraction (α m : ℝ) (u v : DualSpinor) :
    let Ψ := boostedDirac α u
    let Φ := boostedDirac α v
    let S := diracMassBilinear Ψ Φ
    diracFourCurrent Ψ Φ 0 = Complex.I * S * ↑(Real.cosh α) ∧
    diracFourCurrent Ψ Φ 1 = 0 ∧
    diracFourCurrent Ψ Φ 2 = 0 ∧
    diracFourCurrent Ψ Φ 3 = -(Complex.I * S * ↑(Real.sinh α)) ∧
    ↑(m * Real.cosh α) * diracFourCurrent Ψ Φ 0 +
      ↑(m * Real.sinh α) * diracFourCurrent Ψ Φ 3 = Complex.I * ↑m * S := by
  have hS := (longitudinalBoost_dirac_solution_and_invariance α m u v).2.2.2.2
  set ch := Real.cosh (α / 2)
  set sh := Real.sinh (α / 2)
  have hhyp : ch ^ 2 - sh ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (α / 2)
  have hcosh2 : Real.cosh α = ch ^ 2 + sh ^ 2 := by
    have h := Real.cosh_two_mul (α / 2)
    rw [show 2 * (α / 2) = α by ring] at h; nlinarith [h, hhyp]
  have hsinh2 : Real.sinh α = 2 * sh * ch := by
    have h := Real.sinh_two_mul (α / 2)
    rw [show 2 * (α / 2) = α by ring] at h; linarith
  have hch_sh : Real.cosh α ^ 2 - Real.sinh α ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq α
  set a : ℂ := ↑(ch + sh)
  set b : ℂ := ↑(ch - sh)
  have hbp : longBoost2 α = !![a, 0; 0, b] := rfl
  have hbm : longBoost2 (-α) = !![b, 0; 0, a] := by
    have hneg : (-α) / 2 = -(α / 2) := by ring
    have h00 : Real.cosh ((-α) / 2) + Real.sinh ((-α) / 2) = ch - sh := by
      rw [hneg, Real.cosh_neg, Real.sinh_neg]; ring
    have h11 : Real.cosh ((-α) / 2) - Real.sinh ((-α) / 2) = ch + sh := by
      rw [hneg, Real.cosh_neg, Real.sinh_neg]; ring
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [longBoost2, h00, h11, a, b, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one]
  have ha_star : star a = a := Complex.conj_ofReal _
  have hb_star : star b = b := Complex.conj_ofReal _
  set cα : ℂ := ↑(Real.cosh α)
  set sα : ℂ := ↑(Real.sinh α)
  have ha2_add_b2 : a ^ 2 + b ^ 2 = (2 : ℂ) * cα := by
    have hR : (ch + sh) ^ 2 + (ch - sh) ^ 2 = 2 * Real.cosh α := by nlinarith [hcosh2]
    dsimp only [a, b, cα]; exact_mod_cast hR
  have ha2_sub_b2 : a ^ 2 - b ^ 2 = (2 : ℂ) * sα := by
    have hR : (ch + sh) ^ 2 - (ch - sh) ^ 2 = 2 * Real.sinh α := by nlinarith [hsinh2]
    dsimp only [a, b, sα]; exact_mod_cast hR
  have hj0 : diracFourCurrent (boostedDirac α u) (boostedDirac α v) 0 =
      Complex.I * diracMassBilinear (boostedDirac α u) (boostedDirac α v) * cα := by
    rw [diracFourCurrent, diracAdjointMat_mul_weylGamma_eq 0, hS]
    simp [diracEuclidInner, currentMat, boostedDirac, mkDirac, hbp, hbm, spinorInner,
      ha_star, hb_star, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
    linear_combination
      Complex.I * (starRingEnd ℂ (u 0) * v 0 + starRingEnd ℂ (u 1) * v 1) * ha2_add_b2
      - Complex.I * (b ^ 2 * starRingEnd ℂ (u 0) * v 0 + a ^ 2 * starRingEnd ℂ (u 1) * v 1) *
        Complex.I_sq
  have hj1 : diracFourCurrent (boostedDirac α u) (boostedDirac α v) 1 = 0 := by
    rw [diracFourCurrent, diracAdjointMat_mul_weylGamma_eq 1]
    simp [diracEuclidInner, currentMat, boostedDirac, mkDirac, hbp, hbm,
      ha_star, hb_star, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
    linear_combination
      -Complex.I * a * b * (starRingEnd ℂ (u 0) * v 1 + starRingEnd ℂ (u 1) * v 0) *
        Complex.I_sq
  have hj2 : diracFourCurrent (boostedDirac α u) (boostedDirac α v) 2 = 0 := by
    rw [diracFourCurrent, diracAdjointMat_mul_weylGamma_eq 2]
    simp [diracEuclidInner, currentMat, boostedDirac, mkDirac, hbp, hbm,
      ha_star, hb_star, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
    linear_combination
      a * b * (starRingEnd ℂ (u 1) * v 0 - starRingEnd ℂ (u 0) * v 1) * Complex.I_sq
  have hj3 : diracFourCurrent (boostedDirac α u) (boostedDirac α v) 3 =
      -(Complex.I * diracMassBilinear (boostedDirac α u) (boostedDirac α v) * sα) := by
    rw [diracFourCurrent, diracAdjointMat_mul_weylGamma_eq 3, hS]
    simp [diracEuclidInner, currentMat, boostedDirac, mkDirac, hbp, hbm, spinorInner,
      ha_star, hb_star, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
    linear_combination
      -Complex.I * (starRingEnd ℂ (u 0) * v 0 + starRingEnd ℂ (u 1) * v 1) * ha2_sub_b2
      + Complex.I * (a ^ 2 * starRingEnd ℂ (u 1) * v 1 - b ^ 2 * starRingEnd ℂ (u 0) * v 0) *
        Complex.I_sq
  refine ⟨hj0, hj1, hj2, hj3, ?_⟩
  rw [hj0, hj3]
  have hhypC : cα ^ 2 - sα ^ 2 = 1 := by dsimp only [cα, sα]; exact_mod_cast hch_sh
  have hmc : (↑(m * Real.cosh α) : ℂ) = ↑m * cα := by dsimp only [cα]; push_cast; rfl
  have hms : (↑(m * Real.sinh α) : ℂ) = ↑m * sα := by dsimp only [sα]; push_cast; rfl
  rw [hmc, hms]
  linear_combination Complex.I * ↑m * diracMassBilinear (boostedDirac α u) (boostedDirac α v) * hhypC

/-- Longitudinal boost commutes with axial `z`-dual rotation and does NOT commute with a
perpendicular `x`-dual rotation when `α ≠ 0` and `sin(θ/2) ≠ 0`. -/
theorem longBoost2_comm_axial_noncomm_perp (α θ : ℝ) :
    longBoost2 α * su2Rotor θ 0 0 1 = su2Rotor θ 0 0 1 * longBoost2 α ∧
    (α ≠ 0 → Real.sin (θ / 2) ≠ 0 →
      longBoost2 α * su2Rotor θ 1 0 0 ≠ su2Rotor θ 1 0 0 * longBoost2 α) := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [longBoost2, su2Rotor, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · intro hα hsin heq
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).im) heq
    simp only [longBoost2, su2Rotor, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, sub_zero,
      Complex.sub_im, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im] at h01
    have hsh : Real.sinh (α / 2) ≠ 0 := fun h0 => hα (by linarith [Real.sinh_eq_zero.mp h0])
    have : Real.sinh (α / 2) * Real.sin (θ / 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · exact hsh h1
    · exact hsin h2

/-! ### 3. Total-rotor `SL(2,ℂ)` covariance, polar decomposition, little group, and Thomas–Wigner -/

/-- Spinor block-diagonal action `S(M) = diag(M, (Mᴴ)⁻¹)` for `M ∈ SL(2,ℂ)`. -/
def spinorRep (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![M 0 0, M 0 1, 0, 0;
     M 1 0, M 1 1, 0, 0;
     0, 0, star (M 1 1), -star (M 1 0);
     0, 0, -star (M 0 1), star (M 0 0)]

/-- Explicit adjugate inverse `M⁻¹ = [[M₁₁, -M₀₁], [-M₁₀, M₀₀]]` for `M ∈ SL(2,ℂ)`. -/
def sl2Inv (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![M 1 1, -M 0 1;
     -M 1 0, M 0 0]

lemma sl2Inv_eq_adjugate (M : Matrix (Fin 2) (Fin 2) ℂ) : sl2Inv M = adjugate M := by
  simp [sl2Inv, adjugate_fin_two]

lemma sl2Inv_mul {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : Matrix.det M = 1) :
    M * sl2Inv M = 1 ∧ sl2Inv M * M = 1 := by
  rw [sl2Inv_eq_adjugate]
  constructor
  · rw [mul_adjugate, hM, one_smul]
  · rw [adjugate_mul, hM, one_smul]

/-- For any `2 × 2` unitary matrix (`Uᴴ U = 1`), also `U Uᴴ = 1`. -/
lemma unitary2_mul_conjTranspose {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1) :
    U * Uᴴ = 1 := by
  have hdet_ne : Matrix.det U ≠ 0 := by
    intro h0
    have h1 : Matrix.det (Uᴴ * U) = 1 := by rw [hU, Matrix.det_one]
    rw [Matrix.det_mul, h0, mul_zero] at h1
    exact zero_ne_one h1
  let Uinv : Matrix (Fin 2) (Fin 2) ℂ := (Matrix.det U)⁻¹ • adjugate U
  have hright : U * Uinv = 1 := by
    simp only [Uinv, Matrix.mul_smul, mul_adjugate, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
  have hUH : Uᴴ = Uinv := by
    calc Uᴴ = Uᴴ * 1 := (Matrix.mul_one _).symm
      _ = Uᴴ * (U * Uinv) := by rw [hright]
      _ = (Uᴴ * U) * Uinv := (Matrix.mul_assoc _ _ _).symm
      _ = Uinv := by rw [hU, Matrix.one_mul]
  rw [hUH, hright]

/-- Explicit proper orthochronous Lorentz action `p' = Λ(M) p` defined by `p̂' = M p̂ Mᴴ`. -/
noncomputable def lorentzAction (M : Matrix (Fin 2) (Fin 2) ℂ) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let H := M * momHat (p 0) (p 1) (p 2) (p 3) * Mᴴ
  ![((H 0 0 + H 1 1) / 2).re,
    ((H 0 1 + H 1 0) / 2).re,
    ((H 1 0 - H 0 1) / (2 * Complex.I)).re,
    ((H 0 0 - H 1 1) / 2).re]

/-- `M p̂ Mᴴ` is Hermitian whenever `p ∈ ℝ⁴`, reconstructing `momHat (Λ(M) p)` identically. -/
lemma momHat_lorentzAction (M : Matrix (Fin 2) (Fin 2) ℂ) (p : Fin 4 → ℝ) :
    let p' := lorentzAction M p
    momHat (p' 0) (p' 1) (p' 2) (p' 3) = M * momHat (p 0) (p 1) (p 2) (p 3) * Mᴴ := by
  have hpH : (momHat (p 0) (p 1) (p 2) (p 3))ᴴ = momHat (p 0) (p 1) (p 2) (p 3) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [momHat, Matrix.conjTranspose_apply, sub_eq_add_neg]
  have hH : (M * momHat (p 0) (p 1) (p 2) (p 3) * Mᴴ)ᴴ =
      M * momHat (p 0) (p 1) (p 2) (p 3) * Mᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hpH, Matrix.mul_assoc]
  set H := M * momHat (p 0) (p 1) (p 2) (p 3) * Mᴴ
  have h00 : (H 0 0).im = 0 := by
    have := congrArg Complex.im (congrFun (congrFun hH 0) 0)
    simp [Matrix.conjTranspose_apply, H] at this; linarith
  have h11 : (H 1 1).im = 0 := by
    have := congrArg Complex.im (congrFun (congrFun hH 1) 1)
    simp [Matrix.conjTranspose_apply, H] at this; linarith
  have h01 : H 0 1 = star (H 1 0) := by
    have := congrFun (congrFun hH 0) 1
    simpa [Matrix.conjTranspose_apply, H] using this.symm
  have h10_re : (H 0 1).re = (H 1 0).re := by rw [h01]; simp
  have h10_im : (H 0 1).im = -(H 1 0).im := by rw [h01]; simp
  have hre0 : ((H 0 0 + H 1 1) / 2).re = ((H 0 0).re + (H 1 1).re) / 2 := by
    simp [Complex.div_re, Complex.normSq_apply]
  have hre1 : ((H 0 1 + H 1 0) / 2).re = (H 1 0).re := by
    simp [Complex.div_re, Complex.normSq_apply, h10_re]
  have hre2 : ((H 1 0 - H 0 1) / (2 * Complex.I)).re = (H 1 0).im := by
    simp [Complex.div_re, Complex.normSq_apply, h10_re, h10_im]; ring
  have hre3 : ((H 0 0 - H 1 1) / 2).re = ((H 0 0).re - (H 1 1).re) / 2 := by
    simp [Complex.div_re, Complex.normSq_apply]
  change momHat ((H 0 0 + H 1 1) / 2).re ((H 0 1 + H 1 0) / 2).re
      ((H 1 0 - H 0 1) / (2 * Complex.I)).re ((H 0 0 - H 1 1) / 2).re = H
  rw [hre0, hre1, hre2, hre3]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [momHat, h00, h11, h10_re, h10_im] <;> ring

/-- Full `SL(2,ℂ)` covariance of the Dirac equation:
1. `Q31 (Λ(M) p) = Q31 p` (Lorentz invariance of the Minkowski form).
2. `S(M) γ(p) = γ(Λ(M) p) S(M)` (i.e. `S(M) γ(p) S(M)⁻¹ = γ(Λ(M) p)`).
3. `S(M)ᴴ (-i γ⁰) S(M) = -i γ⁰` (invariance of the Dirac mass bilinear `Ψ̄ Φ`). -/
theorem sl2_dirac_covariance {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : Matrix.det M = 1)
    (p : Fin 4 → ℝ) :
    let p' := lorentzAction M p
    Q31 p' = Q31 p ∧
    spinorRep M * weylSlash (p 0) (p 1) (p 2) (p 3) =
      weylSlash (p' 0) (p' 1) (p' 2) (p' 3) * spinorRep M ∧
    (spinorRep M)ᴴ * diracAdjointMat * spinorRep M = diracAdjointMat := by
  have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by simpa [Matrix.det_fin_two] using hM
  have hd_star : star (M 0 0) * star (M 1 1) - star (M 0 1) * star (M 1 0) = 1 := by
    have := congrArg star hd
    simp only [star_sub, star_mul, star_one] at this
    linear_combination this
  set p' := lorentzAction M p
  have hhat : momHat (p' 0) (p' 1) (p' 2) (p' 3) = M * momHat (p 0) (p 1) (p 2) (p 3) * Mᴴ :=
    momHat_lorentzAction M p
  have hQ : Q31 p' = Q31 p := by
    have hdet : Matrix.det (momHat (p' 0) (p' 1) (p' 2) (p' 3)) =
        Matrix.det (momHat (p 0) (p 1) (p 2) (p 3)) := by
      rw [hhat, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hM]; simp
    rw [(momHat_momTilde_identities (p' 0) (p' 1) (p' 2) (p' 3)).2.2,
        (momHat_momTilde_identities (p 0) (p 1) (p 2) (p 3)).2.2] at hdet
    have heq : (↑(Q31 ![p' 0, p' 1, p' 2, p' 3]) : ℂ) = ↑(Q31 ![p 0, p 1, p 2, p 3]) :=
      neg_inj.mp hdet
    have hp' : ![p' 0, p' 1, p' 2, p' 3] = p' := by ext k; fin_cases k <;> rfl
    have hp : ![p 0, p 1, p 2, p 3] = p := by ext k; fin_cases k <;> rfl
    rw [hp', hp] at heq
    exact Complex.ofReal_injective heq
  have htilde : (sl2Inv M)ᴴ * momTilde (p 0) (p 1) (p 2) (p 3) =
      momTilde (p' 0) (p' 1) (p' 2) (p' 3) * M := by
    have hmt : ∀ q₀ q₁ q₂ q₃ : ℝ,
        momTilde q₀ q₁ q₂ q₃ = singlet * (momHat q₀ q₁ q₂ q₃)ᵀ * singlet := by
      intro q₀ q₁ q₂ q₃
      ext i j
      match i, j with
      | 0, 0 | 1, 1 =>
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
        simp [momTilde, momHat, singlet]
        ring
      | 0, 1 | 1, 0 =>
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
        simp [momTilde, momHat, singlet]
    have hsing_sq : singlet * singlet = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [singlet, Matrix.mul_apply, Fin.sum_univ_two]
    have hsing_M : singlet * Mᵀ * singlet = -sl2Inv M := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [singlet, sl2Inv, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
          Matrix.vecMul, dotProduct]
    have hsing_MH : singlet * (Mᴴ)ᵀ * singlet = -(sl2Inv M)ᴴ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [singlet, sl2Inv, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.transpose_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    have hstep : momTilde (p' 0) (p' 1) (p' 2) (p' 3) =
        (sl2Inv M)ᴴ * momTilde (p 0) (p 1) (p 2) (p 3) * sl2Inv M := by
      rw [hmt, hhat, Matrix.transpose_mul, Matrix.transpose_mul]
      have hI : -(singlet * singlet) = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [hsing_sq, neg_neg]
      have hmid : singlet * ((Mᴴ)ᵀ * (momHat (p 0) (p 1) (p 2) (p 3))ᵀ * Mᵀ) * singlet =
          (-(singlet * (Mᴴ)ᵀ * singlet)) *
            (singlet * (momHat (p 0) (p 1) (p 2) (p 3))ᵀ * singlet) *
            (-(singlet * Mᵀ * singlet)) := by
        calc singlet * ((Mᴴ)ᵀ * (momHat (p 0) (p 1) (p 2) (p 3))ᵀ * Mᵀ) * singlet
            = singlet * (Mᴴ)ᵀ * 1 * (momHat (p 0) (p 1) (p 2) (p 3))ᵀ * 1 * Mᵀ * singlet := by
                simp only [Matrix.mul_one, Matrix.mul_assoc]
          _ = singlet * (Mᴴ)ᵀ * (-(singlet * singlet)) *
                (momHat (p 0) (p 1) (p 2) (p 3))ᵀ * (-(singlet * singlet)) * Mᵀ * singlet := by
                rw [hI]
          _ = (-(singlet * (Mᴴ)ᵀ * singlet)) *
                (singlet * (momHat (p 0) (p 1) (p 2) (p 3))ᵀ * singlet) *
                (-(singlet * Mᵀ * singlet)) := by
                simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Mᴴ)ᵀ, hmid, hsing_MH, hsing_M, ← hmt, neg_neg, neg_neg]
    rw [hstep, Matrix.mul_assoc, (sl2Inv_mul hM).2, Matrix.mul_one]
  have hhat_right : M * momHat (p 0) (p 1) (p 2) (p 3) =
      momHat (p' 0) (p' 1) (p' 2) (p' 3) * (sl2Inv M)ᴴ := by
    have hMH : Mᴴ * (sl2Inv M)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, (sl2Inv_mul hM).2, Matrix.conjTranspose_one]
    rw [hhat, Matrix.mul_assoc, hMH, Matrix.mul_one]
  refine ⟨hQ, ?_, ?_⟩
  · have hh00 := congrFun (congrFun hhat_right 0) 0
    have hh01 := congrFun (congrFun hhat_right 0) 1
    have hh10 := congrFun (congrFun hhat_right 1) 0
    have hh11 := congrFun (congrFun hhat_right 1) 1
    have ht00 := congrFun (congrFun htilde 0) 0
    have ht01 := congrFun (congrFun htilde 0) 1
    have ht10 := congrFun (congrFun htilde 1) 0
    have ht11 := congrFun (congrFun htilde 1) 1
    simp only [momHat, Fin.isValue, Matrix.mul_apply, of_apply, cons_val', cons_val_zero,
      cons_val_fin_one, Fin.sum_univ_two, cons_val_one, sl2Inv, conjTranspose_apply,
      RCLike.star_def, map_neg, mul_neg, momTilde, neg_mul]
      at hh00 hh01 hh10 hh11 ht00 ht01 ht10 ht11
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [spinorRep, Fin.isValue, RCLike.star_def, weylSlash, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_zero,
        cons_val_one, cons_val, Fin.sum_univ_four, mul_zero, add_zero, zero_mul, zero_add, mul_neg,
        neg_mul, neg_zero]
    · exact hh00
    · exact hh01
    · exact hh10
    · exact hh11
    · exact ht00
    · exact ht01
    · exact ht10
    · exact ht11
  · simp only [Complex.star_def] at hd_star
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spinorRep, diracAdjointMat, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_four]
    · linear_combination -Complex.I * hd_star
    · ring
    · ring
    · linear_combination -Complex.I * hd_star
    · linear_combination Complex.I * hd
    · ring
    · ring
    · linear_combination Complex.I * hd

/-- Massive little group theorem: for `m ≠ 0`, a total rotor `M ∈ SL(2,ℂ)` fixes the rest
momentum `p̂_rest = m I₂` if and only if `M ∈ SU(2)` (`Mᴴ M = 1`). -/
theorem massive_little_group_iff {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : Matrix.det M = 1)
    {m : ℝ} (hm : m ≠ 0) :
    M * momHat m 0 0 0 * Mᴴ = momHat m 0 0 0 ↔ Mᴴ * M = 1 := by
  have hrest : momHat m 0 0 0 = (↑m : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [momHat]
  have hmC : (↑m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  rw [hrest, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  constructor
  · intro h
    have hMMH : M * Mᴴ = 1 := by
      have hsub : (↑m : ℂ) • (M * Mᴴ - 1) = 0 := by rw [smul_sub, h, sub_self]
      rcases smul_eq_zero.mp hsub with hc | h0
      · exact (hmC hc).elim
      · exact sub_eq_zero.mp h0
    have hMH_eq : Mᴴ = sl2Inv M := by
      calc Mᴴ = 1 * Mᴴ := (Matrix.one_mul _).symm
        _ = (sl2Inv M * M) * Mᴴ := by rw [(sl2Inv_mul hM).2]
        _ = sl2Inv M * (M * Mᴴ) := Matrix.mul_assoc _ _ _
        _ = sl2Inv M := by rw [hMMH, Matrix.mul_one]
    rw [hMH_eq, (sl2Inv_mul hM).2]
  · intro hU
    have hMH_eq : Mᴴ = sl2Inv M := by
      calc Mᴴ = Mᴴ * 1 := (Matrix.mul_one _).symm
        _ = Mᴴ * (M * sl2Inv M) := by rw [(sl2Inv_mul hM).1]
        _ = (Mᴴ * M) * sl2Inv M := (Matrix.mul_assoc _ _ _).symm
        _ = sl2Inv M := by rw [hU, Matrix.one_mul]
    rw [hMH_eq, (sl2Inv_mul hM).1]

/-- Polar decomposition in `SL(2,ℂ)`: every `M ∈ SL(2,ℂ)` factors uniquely as `M = V U`,
where `V` is Hermitian (`Vᴴ = V`), positive-definite (`(tr V).re > 0`, `det V = 1`), and
`U ∈ SU(2)` (`Uᴴ U = 1`, `det U = 1`). -/
theorem sl2_polar_decomposition_exists_unique {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : Matrix.det M = 1) :
    (∃ V U : Matrix (Fin 2) (Fin 2) ℂ,
      Vᴴ = V ∧ Matrix.det V = 1 ∧ 0 < (Matrix.trace V).re ∧
      Uᴴ * U = 1 ∧ Matrix.det U = 1 ∧ M = V * U) ∧
    (∀ V₁ U₁ V₂ U₂ : Matrix (Fin 2) (Fin 2) ℂ,
      V₁ᴴ = V₁ → Matrix.det V₁ = 1 → 0 < (Matrix.trace V₁).re → U₁ᴴ * U₁ = 1 →
      V₂ᴴ = V₂ → Matrix.det V₂ = 1 → 0 < (Matrix.trace V₂).re → U₂ᴴ * U₂ = 1 →
      V₁ * U₁ = V₂ * U₂ → V₁ = V₂ ∧ U₁ = U₂) := by
  set P := M * Mᴴ
  have hP_herm : Pᴴ = P := by simp [P, Matrix.conjTranspose_mul]
  have hP_det : Matrix.det P = 1 := by simp [P, Matrix.det_mul, Matrix.det_conjTranspose, hM]
  have htrP_eq : Matrix.trace P = ↑(frobNormSq M) := by
    apply Complex.ext
    · simp [P, frobNormSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Complex.normSq_apply]; ring
    · simp [P, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two]; ring
  have hfrob_nn : 0 ≤ frobNormSq M := by
    unfold frobNormSq
    exact add_nonneg (add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
  have hfrob_ge : (2 : ℝ) ≤ frobNormSq M := by
    have hconc := (twoSpinor_concurrence_and_local_invariance 1 1 M 0 0).2.2
    rw [hM, Complex.normSq_one, mul_one] at hconc
    nlinarith
  set τ : ℝ := Real.sqrt (frobNormSq M + 2)
  have hτ_pos : 0 < τ := Real.sqrt_pos.mpr (by linarith)
  have hτ_sq : τ ^ 2 = frobNormSq M + 2 := Real.sq_sqrt (by linarith)
  have hτC_ne : (↑τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ_pos.ne'
  have hCH : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      A * A = Matrix.trace A • A - Matrix.det A • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro A
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.trace, Matrix.diag, Matrix.det_fin_two, Fin.sum_univ_two] <;>
      ring
  constructor
  · let V : Matrix (Fin 2) (Fin 2) ℂ := (↑τ : ℂ)⁻¹ • (P + 1)
    have hV_sq : V * V = P := by
      dsimp only [V]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hP1sq : (P + 1) * (P + 1) = (↑(frobNormSq M + 2) : ℂ) • P := by
        have h1 : (P + 1) * (P + 1) = P * P + P + P + 1 := by
          rw [add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]; abel
        rw [h1, hCH P, hP_det, htrP_eq]
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
      rw [hP1sq, smul_smul]
      have hinv : (↑τ : ℂ)⁻¹ * (↑τ : ℂ)⁻¹ * ↑(frobNormSq M + 2) = 1 := by
        have hsqC : (↑τ : ℂ) * (↑τ : ℂ) = ↑(frobNormSq M + 2) := by
          have : τ * τ = frobNormSq M + 2 := by rw [← sq]; exact hτ_sq
          exact_mod_cast this
        rw [← hsqC]; field_simp [hτC_ne]
      rw [hinv, one_smul]
    have hV_herm : Vᴴ = V := by
      dsimp only [V]
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, hP_herm, Matrix.conjTranspose_one]
      congr 1; simp
    have hV_tr : (Matrix.trace V).re = τ := by
      have htrV : Matrix.trace V = ↑τ := by
        dsimp only [V]
        rw [Matrix.trace_smul, Matrix.trace_add, htrP_eq, Matrix.trace_one, Fintype.card_fin]
        simp only [smul_eq_mul, Nat.cast_ofNat]
        have hsqC : (↑τ : ℂ) * (↑τ : ℂ) = ↑(frobNormSq M) + 2 := by
          have : τ * τ = frobNormSq M + 2 := by rw [← sq]; exact hτ_sq
          exact_mod_cast this
        rw [← hsqC]; field_simp [hτC_ne]
      rw [htrV]; simp
    have hV_det : Matrix.det V = 1 := by
      have hdet_V_val : Matrix.det V =
          (↑τ : ℂ)⁻¹ ^ 2 * (Matrix.det P + Matrix.trace P + 1) := by
        dsimp only [V]
        rw [Matrix.det_smul, Fintype.card_fin]
        simp only [Matrix.det_fin_two, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
          Matrix.add_apply, Matrix.one_apply, Fin.reduceEq, ↓reduceIte]
        ring
      rw [hdet_V_val, hP_det, htrP_eq]
      have hsqC : (↑τ : ℂ) ^ 2 = ↑(frobNormSq M) + 2 := by exact_mod_cast hτ_sq
      have hnum : (1 : ℂ) + ↑(frobNormSq M) + 1 = (↑τ : ℂ) ^ 2 := by rw [hsqC]; ring
      rw [hnum]; field_simp [hτC_ne]
    let U := sl2Inv V * M
    have hVU : V * U = M := by
      dsimp only [U]; rw [← Matrix.mul_assoc, (sl2Inv_mul hV_det).1, Matrix.one_mul]
    have hU_det : Matrix.det U = 1 := by
      dsimp only [U]
      rw [Matrix.det_mul, hM, mul_one]
      have h1 : Matrix.det (V * sl2Inv V) = 1 := by rw [(sl2Inv_mul hV_det).1, Matrix.det_one]
      rw [Matrix.det_mul, hV_det, one_mul] at h1
      exact h1
    have hU_unit : Uᴴ * U = 1 := by
      have hUUH : U * Uᴴ = 1 := by
        dsimp only [U]
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc M,
          show M * Mᴴ = P from rfl, ← hV_sq, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          (sl2Inv_mul hV_det).2, Matrix.one_mul]
        have := congrArg Matrix.conjTranspose (sl2Inv_mul hV_det).2
        rw [Matrix.conjTranspose_mul, hV_herm, Matrix.conjTranspose_one] at this
        exact this
      have hUH : Uᴴ = sl2Inv U := by
        calc Uᴴ = 1 * Uᴴ := (Matrix.one_mul _).symm
          _ = (sl2Inv U * U) * Uᴴ := by rw [(sl2Inv_mul hU_det).2]
          _ = sl2Inv U * (U * Uᴴ) := Matrix.mul_assoc _ _ _
          _ = sl2Inv U := by rw [hUUH, Matrix.mul_one]
      rw [hUH, (sl2Inv_mul hU_det).2]
    exact ⟨V, U, hV_herm, hV_det, by rw [hV_tr]; exact hτ_pos, hU_unit, hU_det, hVU.symm⟩
  · intro V₁ U₁ V₂ U₂ hV1h hV1d hV1t hU1 hV2h hV2d hV2t hU2 heq
    have hU1r : U₁ * U₁ᴴ = 1 := unitary2_mul_conjTranspose hU1
    have hU2r : U₂ * U₂ᴴ = 1 := unitary2_mul_conjTranspose hU2
    have hsq_eq : V₁ * V₁ = V₂ * V₂ := by
      have h1 : (V₁ * U₁) * (V₁ * U₁)ᴴ = V₁ * V₁ := by
        rw [Matrix.conjTranspose_mul, hV1h, Matrix.mul_assoc, ← Matrix.mul_assoc U₁,
          hU1r, Matrix.one_mul]
      have h2 : (V₂ * U₂) * (V₂ * U₂)ᴴ = V₂ * V₂ := by
        rw [Matrix.conjTranspose_mul, hV2h, Matrix.mul_assoc, ← Matrix.mul_assoc U₂,
          hU2r, Matrix.one_mul]
      rw [← h1, ← h2, heq]
    have him0 : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ = V → (Matrix.trace V).im = 0 := by
      intro V hVh
      have h00 := congrArg Complex.im (congrFun (congrFun hVh 0) 0)
      have h11 := congrArg Complex.im (congrFun (congrFun hVh 1) 1)
      simp [Matrix.conjTranspose_apply] at h00 h11
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]; linarith
    have htr_sq : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, Matrix.det V = 1 →
        (Matrix.trace V) ^ 2 = Matrix.trace (V * V) + 2 := by
      intro V hVd
      have h := congrArg Matrix.trace (hCH V)
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, hVd, Matrix.trace_one,
        Fintype.card_fin] at h
      simp only [smul_eq_mul, Nat.cast_ofNat] at h
      linear_combination -h
    have htr_eq : Matrix.trace V₁ = Matrix.trace V₂ := by
      have hsqC : (Matrix.trace V₁) ^ 2 = (Matrix.trace V₂) ^ 2 := by
        rw [htr_sq V₁ hV1d, htr_sq V₂ hV2d, hsq_eq]
      have hre1 : Matrix.trace V₁ = ↑(Matrix.trace V₁).re :=
        Complex.ext rfl (by simp [him0 V₁ hV1h])
      have hre2 : Matrix.trace V₂ = ↑(Matrix.trace V₂).re :=
        Complex.ext rfl (by simp [him0 V₂ hV2h])
      rw [hre1, hre2] at hsqC ⊢
      have hsqR : (Matrix.trace V₁).re ^ 2 = (Matrix.trace V₂).re ^ 2 := by exact_mod_cast hsqC
      have hre_eq : (Matrix.trace V₁).re = (Matrix.trace V₂).re := by nlinarith
      rw [hre_eq]
    have htr_ne : Matrix.trace V₁ ≠ 0 := by
      intro h0; rw [h0] at hV1t; simp at hV1t
    have hV_eq : V₁ = V₂ := by
      have h1 : Matrix.trace V₁ • V₁ = V₁ * V₁ + 1 := by
        have := hCH V₁; rw [hV1d, one_smul] at this; exact eq_add_of_sub_eq this.symm
      have h2 : Matrix.trace V₂ • V₂ = V₂ * V₂ + 1 := by
        have := hCH V₂; rw [hV2d, one_smul] at this; exact eq_add_of_sub_eq this.symm
      have hsm : Matrix.trace V₁ • V₁ = Matrix.trace V₁ • V₂ := by
        rw [h1, htr_eq, h2, hsq_eq]
      exact smul_right_injective _ htr_ne hsm
    refine ⟨hV_eq, ?_⟩
    subst hV_eq
    calc U₁ = (sl2Inv V₁ * V₁) * U₁ := by rw [(sl2Inv_mul hV1d).2, Matrix.one_mul]
      _ = sl2Inv V₁ * (V₁ * U₁) := Matrix.mul_assoc _ _ _
      _ = sl2Inv V₁ * (V₁ * U₂) := by rw [heq]
      _ = (sl2Inv V₁ * V₁) * U₂ := (Matrix.mul_assoc _ _ _).symm
      _ = U₂ := by rw [(sl2Inv_mul hV1d).2, Matrix.one_mul]

/-- Usual boost rotor along the `x`-axis: `V_x(α) = cosh(α/2) I₂ + sinh(α/2) σ_x`. -/
noncomputable def boostX (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![↑(Real.cosh (α / 2)), ↑(Real.sinh (α / 2));
     ↑(Real.sinh (α / 2)), ↑(Real.cosh (α / 2))]

/-- Thomas–Wigner rotation: composing perpendicular boosts `V_x(α₁) V_z(α₂)` (`α₁ ≠ 0, α₂ ≠ 0`)
produces a non-Hermitian matrix in `SL(2,ℂ)` whose polar decomposition has a strictly nontrivial
dual rotation (`U ≠ ±I₂`). -/
theorem thomas_wigner_perpendicular_boosts {α₁ α₂ : ℝ} (h1 : α₁ ≠ 0) (h2 : α₂ ≠ 0) :
    let M := boostX α₁ * longBoost2 α₂
    Matrix.det M = 1 ∧
    Mᴴ ≠ M ∧
    (∀ V U : Matrix (Fin 2) (Fin 2) ℂ,
      Vᴴ = V → Matrix.det V = 1 → 0 < (Matrix.trace V).re →
      Uᴴ * U = 1 → M = V * U →
      U ≠ 1 ∧ U ≠ -(1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  intro M
  have hdetX : Matrix.det (boostX α₁) = 1 := by
    simp only [boostX, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one]
    have hC : (↑(Real.cosh (α₁ / 2)) : ℂ) ^ 2 - (↑(Real.sinh (α₁ / 2)) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cosh_sq_sub_sinh_sq (α₁ / 2)
    linear_combination hC
  have hdetZ : Matrix.det (longBoost2 α₂) = 1 :=
    (longitudinalBoost_dirac_solution_and_invariance α₂ 0 0 0).1
  have hdetM : Matrix.det M = 1 := by
    dsimp only [M]; rw [Matrix.det_mul, hdetX, hdetZ, mul_one]
  have hM_nonHerm : Mᴴ ≠ M := by
    intro heq
    have h01 := congrArg Complex.re (congrFun (congrFun heq 0) 1)
    simp only [M, boostX, longBoost2, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one,
      mul_zero, zero_mul, add_zero, zero_add, Complex.star_def, map_mul, Complex.conj_ofReal,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at h01
    have hsh1 : Real.sinh (α₁ / 2) ≠ 0 := fun h0 => h1 (by linarith [Real.sinh_eq_zero.mp h0])
    have hsh2 : Real.sinh (α₂ / 2) ≠ 0 := fun h0 => h2 (by linarith [Real.sinh_eq_zero.mp h0])
    have hprod : Real.sinh (α₁ / 2) * Real.sinh (α₂ / 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp hprod with ha | hb
    · exact hsh1 ha
    · exact hsh2 hb
  refine ⟨hdetM, hM_nonHerm, ?_⟩
  intro V U hVh _ _ _ hMVU
  constructor
  · intro hU1; rw [hU1, Matrix.mul_one] at hMVU; exact hM_nonHerm (by rw [hMVU, hVh])
  · intro hUm1; rw [hUm1, Matrix.mul_neg, Matrix.mul_one] at hMVU
    exact hM_nonHerm (by rw [hMVU, Matrix.conjTranspose_neg, hVh])

/-! ### 4. General on-shell Gordon identity, Born density, and unique momentum -/

private lemma diracAdjointMat_mul_weylGamma_anti (μ : Fin 4) :
    (diracAdjointMat * weylGamma μ)ᴴ = -(diracAdjointMat * weylGamma μ) := by
  fin_cases μ <;> dirac_gmat_decide

private lemma diracEuclidInner_mulVec (u v : Fin 4 → ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    diracEuclidInner u (M *ᵥ v) = diracEuclidInner (Mᴴ *ᵥ u) v := by
  simp only [diracEuclidInner, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    Fin.sum_univ_four, star_add, star_mul, star_star]; ring

/-- Anti-Hermiticity of `(-i γ⁰) γ^μ`, general on-shell Gordon identity `m j^μ = -i p^μ (Ψ̄ Φ)`,
time component `m Ψ† Φ = p₀ (Ψ̄ Φ)`, and Clifford contraction `p_μ j^μ = +i m (Ψ̄ Φ)`. -/
theorem dirac_gordon_identity (p₀ p₁ p₂ p₃ m : ℝ) (Ψ Φ : Fin 4 → ℂ)
    (hΨ : weylSlash p₀ p₁ p₂ p₃ *ᵥ Ψ = (Complex.I * ↑m) • Ψ)
    (hΦ : weylSlash p₀ p₁ p₂ p₃ *ᵥ Φ = (Complex.I * ↑m) • Φ) :
    (∀ μ : Fin 4, (diracAdjointMat * weylGamma μ)ᴴ = -(diracAdjointMat * weylGamma μ)) ∧
    (∀ μ : Fin 4,
      (↑m : ℂ) * diracFourCurrent Ψ Φ μ =
        -Complex.I * (↑(if μ = 0 then -p₀ else ![p₀, p₁, p₂, p₃] μ) : ℂ) *
          diracMassBilinear Ψ Φ) ∧
    (↑m : ℂ) * diracEuclidInner Ψ Φ = (↑p₀ : ℂ) * diracMassBilinear Ψ Φ ∧
    (↑p₀ : ℂ) * diracFourCurrent Ψ Φ 0 + (↑p₁ : ℂ) * diracFourCurrent Ψ Φ 1 +
      (↑p₂ : ℂ) * diracFourCurrent Ψ Φ 2 + (↑p₃ : ℂ) * diracFourCurrent Ψ Φ 3 =
      Complex.I * ↑m * diracMassBilinear Ψ Φ := by
  have hanti := diracAdjointMat_mul_weylGamma_anti
  have hA_herm : diracAdjointMatᴴ = diracAdjointMat := by dirac_gmat_decide
  have hslash_anti : (diracAdjointMat * weylSlash p₀ p₁ p₂ p₃)ᴴ =
      -(diracAdjointMat * weylSlash p₀ p₁ p₂ p₃) := by
    rw [weylSlash_eq_sum_gamma' p₀ p₁ p₂ p₃]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, hanti 0, hanti 1, hanti 2, hanti 3,
      Complex.star_def, Complex.conj_ofReal, smul_neg]
    abel
  have hleft : ∀ X : Fin 4 → ℂ,
      diracEuclidInner Ψ ((diracAdjointMat * weylSlash p₀ p₁ p₂ p₃) *ᵥ X) =
        Complex.I * ↑m * diracEuclidInner Ψ (diracAdjointMat *ᵥ X) := by
    intro X
    rw [diracEuclidInner_mulVec, hslash_anti, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hΨ,
      Matrix.mulVec_smul]
    have hsm : diracEuclidInner (-((Complex.I * ↑m) • (diracAdjointMat *ᵥ Ψ))) X =
        Complex.I * ↑m * diracEuclidInner (diracAdjointMat *ᵥ Ψ) X := by
      simp [diracEuclidInner, Complex.star_def]; ring
    rw [hsm]
    have hadj : diracEuclidInner (diracAdjointMat *ᵥ Ψ) X =
        diracEuclidInner Ψ (diracAdjointMat *ᵥ X) := by
      rw [diracEuclidInner_mulVec, hA_herm]
    rw [hadj]
  have hac : ∀ μ : Fin 4,
      weylSlash p₀ p₁ p₂ p₃ * weylGamma μ + weylGamma μ * weylSlash p₀ p₁ p₂ p₃ =
        ((2 * (if μ = 0 then -p₀ else ![p₀, p₁, p₂, p₃] μ) : ℝ) : ℂ) •
          (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    intro μ
    rw [weylSlash_eq_sum_gamma' p₀ p₁ p₂ p₃]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
    have hreg : (↑p₀ : ℂ) • (weylGamma 0 * weylGamma μ) + (↑p₁ : ℂ) • (weylGamma 1 * weylGamma μ) +
        (↑p₂ : ℂ) • (weylGamma 2 * weylGamma μ) + (↑p₃ : ℂ) • (weylGamma 3 * weylGamma μ) +
        ((↑p₀ : ℂ) • (weylGamma μ * weylGamma 0) + (↑p₁ : ℂ) • (weylGamma μ * weylGamma 1) +
        (↑p₂ : ℂ) • (weylGamma μ * weylGamma 2) + (↑p₃ : ℂ) • (weylGamma μ * weylGamma 3)) =
        (↑p₀ : ℂ) • (weylGamma 0 * weylGamma μ + weylGamma μ * weylGamma 0) +
        (↑p₁ : ℂ) • (weylGamma 1 * weylGamma μ + weylGamma μ * weylGamma 1) +
        (↑p₂ : ℂ) • (weylGamma 2 * weylGamma μ + weylGamma μ * weylGamma 2) +
        (↑p₃ : ℂ) • (weylGamma 3 * weylGamma μ + weylGamma μ * weylGamma 3) := by
      simp only [smul_add]; abel
    rw [hreg, weylGamma_clifford 0 μ, weylGamma_clifford 1 μ, weylGamma_clifford 2 μ,
      weylGamma_clifford 3 μ]
    fin_cases μ <;> simp [minkEta, smul_smul] <;> ring_nf
  have hgordon : ∀ μ : Fin 4,
      (↑m : ℂ) * diracFourCurrent Ψ Φ μ =
        -Complex.I * (↑(if μ = 0 then -p₀ else ![p₀, p₁, p₂, p₃] μ) : ℂ) *
          diracMassBilinear Ψ Φ := by
    intro μ
    have h1 := hleft (weylGamma μ *ᵥ Φ)
    have h2 : diracEuclidInner Ψ ((diracAdjointMat * (weylGamma μ * weylSlash p₀ p₁ p₂ p₃)) *ᵥ Φ) =
        Complex.I * ↑m * diracFourCurrent Ψ Φ μ := by
      rw [← Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hΦ, Matrix.mulVec_smul]
      simp [diracFourCurrent, diracEuclidInner]; ring
    have hsum : diracEuclidInner Ψ
        ((diracAdjointMat * (weylSlash p₀ p₁ p₂ p₃ * weylGamma μ +
          weylGamma μ * weylSlash p₀ p₁ p₂ p₃)) *ᵥ Φ) =
        2 * Complex.I * ↑m * diracFourCurrent Ψ Φ μ := by
      rw [Matrix.mul_add, Matrix.add_mulVec]
      have hadd : ∀ a b : Fin 4 → ℂ,
          diracEuclidInner Ψ (a + b) = diracEuclidInner Ψ a + diracEuclidInner Ψ b := fun a b => by
        simp [diracEuclidInner]; ring
      rw [hadd, ← Matrix.mul_assoc diracAdjointMat (weylSlash p₀ p₁ p₂ p₃),
        ← Matrix.mulVec_mulVec Φ, h1, h2]
      have hcur : diracEuclidInner Ψ (diracAdjointMat *ᵥ (weylGamma μ *ᵥ Φ)) =
          diracFourCurrent Ψ Φ μ := by
        rw [diracFourCurrent, Matrix.mulVec_mulVec]
      rw [hcur]; ring
    rw [hac μ, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec] at hsum
    have hsmR : diracEuclidInner Ψ
        (((2 * (if μ = 0 then -p₀ else ![p₀, p₁, p₂, p₃] μ) : ℝ) : ℂ) • (diracAdjointMat *ᵥ Φ)) =
        (2 : ℂ) * (↑(if μ = 0 then -p₀ else ![p₀, p₁, p₂, p₃] μ) : ℂ) *
          diracMassBilinear Ψ Φ := by
      have hcast : ((2 * (if μ = 0 then -p₀ else ![p₀, p₁, p₂, p₃] μ) : ℝ) : ℂ) =
          (2 : ℂ) * ↑(if μ = 0 then -p₀ else ![p₀, p₁, p₂, p₃] μ) := by push_cast; rfl
      rw [hcast]
      simp [diracMassBilinear, diracEuclidInner]; ring
    rw [hsmR] at hsum
    have hmulI := congrArg (fun z => (-Complex.I / 2) * z) hsum
    linear_combination -hmulI + (↑m : ℂ) * diracFourCurrent Ψ Φ μ * Complex.I_sq
  have htime : (↑m : ℂ) * diracEuclidInner Ψ Φ = (↑p₀ : ℂ) * diracMassBilinear Ψ Φ := by
    have h0 := hgordon 0
    have hj0 : diracFourCurrent Ψ Φ 0 = Complex.I * diracEuclidInner Ψ Φ := by
      rw [diracFourCurrent, diracAdjointMat_mul_weylGamma_eq 0]
      simp [diracEuclidInner, currentMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    rw [hj0] at h0
    simp only [↓reduceIte, Complex.ofReal_neg] at h0
    have hmul := congrArg (fun z => (-Complex.I) * z) h0
    linear_combination hmul + (↑m : ℂ) * diracEuclidInner Ψ Φ * Complex.I_sq
      - (↑p₀ : ℂ) * diracMassBilinear Ψ Φ * Complex.I_sq
  have hcontr : (↑p₀ : ℂ) * diracFourCurrent Ψ Φ 0 + (↑p₁ : ℂ) * diracFourCurrent Ψ Φ 1 +
      (↑p₂ : ℂ) * diracFourCurrent Ψ Φ 2 + (↑p₃ : ℂ) * diracFourCurrent Ψ Φ 3 =
      Complex.I * ↑m * diracMassBilinear Ψ Φ := by
    have hcomb :
        (↑p₀ : ℂ) * diracFourCurrent Ψ Φ 0 + (↑p₁ : ℂ) * diracFourCurrent Ψ Φ 1 +
        (↑p₂ : ℂ) * diracFourCurrent Ψ Φ 2 + (↑p₃ : ℂ) * diracFourCurrent Ψ Φ 3 =
        diracEuclidInner Ψ ((diracAdjointMat * weylSlash p₀ p₁ p₂ p₃) *ᵥ Φ) := by
      rw [weylSlash_eq_sum_gamma' p₀ p₁ p₂ p₃]
      simp only [diracFourCurrent, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mulVec,
        Matrix.smul_mulVec]
      simp [diracEuclidInner]; ring
    rw [hcomb, ← Matrix.mulVec_mulVec, hΦ, Matrix.mulVec_smul]
    simp [diracMassBilinear, diracEuclidInner]; ring
  exact ⟨hanti, hgordon, htime, hcontr⟩

/-- Single-spinor real current `J^μ = -i j^μ` matches `diracCurrent u_L u_R`, satisfies
`Q31(J) = -(Ψ̄ Ψ)²`, and for `m > 0, p₀ > 0, Ψ ≠ 0` obeys `0 < (Ψ̄ Ψ).re ≤ (Ψ† Ψ).re`. -/
theorem dirac_real_current_and_born_bounds (p₀ p₁ p₂ p₃ m : ℝ) (uL uR : DualSpinor)
    (hsol : weylSlash p₀ p₁ p₂ p₃ *ᵥ mkDirac uL uR = (Complex.I * ↑m) • mkDirac uL uR) :
    (∀ μ : Fin 4, -Complex.I * diracFourCurrent (mkDirac uL uR) (mkDirac uL uR) μ =
      ↑(diracCurrent uL uR μ)) ∧
    (diracMassBilinear (mkDirac uL uR) (mkDirac uL uR)).im = 0 ∧
    (m > 0 → p₀ > 0 → mkDirac uL uR ≠ 0 →
      0 < (diracMassBilinear (mkDirac uL uR) (mkDirac uL uR)).re ∧
      (diracMassBilinear (mkDirac uL uR) (mkDirac uL uR)).re ≤
        (diracEuclidInner (mkDirac uL uR) (mkDirac uL uR)).re ∧
      Q31 (diracCurrent uL uR) =
        -((diracMassBilinear (mkDirac uL uR) (mkDirac uL uR)).re ^ 2)) := by
  have hrealJ : ∀ μ : Fin 4,
      -Complex.I * diracFourCurrent (mkDirac uL uR) (mkDirac uL uR) μ =
        ↑(diracCurrent uL uR μ) := by
    intro μ
    rw [diracFourCurrent, diracAdjointMat_mul_weylGamma_eq μ]
    fin_cases μ <;>
      apply Complex.ext <;>
      simp [diracEuclidInner, currentMat, mkDirac, diracCurrent, lightConeFilter, spaceReverse,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four, Complex.normSq_apply, Complex.star_def] <;> ring
  have hbilin_im : (diracMassBilinear (mkDirac uL uR) (mkDirac uL uR)).im = 0 := by
    simp [diracMassBilinear, diracEuclidInner, diracAdjointMat, mkDirac, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four, Complex.star_def]; ring
  refine ⟨hrealJ, hbilin_im, ?_⟩
  intro hm hp0 hne
  have htime := (dirac_gordon_identity p₀ p₁ p₂ p₃ m _ _ hsol hsol).2.2.1
  have htime_re := congrArg Complex.re htime
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at htime_re
  have hdens_eq : (diracEuclidInner (mkDirac uL uR) (mkDirac uL uR)).re =
      spinorNormSq uL + spinorNormSq uR := by
    simp [diracEuclidInner, mkDirac, spinorNormSq, Complex.normSq_apply, Complex.star_def]; ring
  have hdens_pos : 0 < (diracEuclidInner (mkDirac uL uR) (mkDirac uL uR)).re := by
    rw [hdens_eq]
    by_contra hle
    push Not at hle
    have hnnL0 := Complex.normSq_nonneg (uL 0)
    have hnnL1 := Complex.normSq_nonneg (uL 1)
    have hnnR0 := Complex.normSq_nonneg (uR 0)
    have hnnR1 := Complex.normSq_nonneg (uR 1)
    unfold spinorNormSq at hle
    have h0 : uL 0 = 0 := Complex.normSq_eq_zero.mp (by linarith)
    have h1 : uL 1 = 0 := Complex.normSq_eq_zero.mp (by linarith)
    have h2 : uR 0 = 0 := Complex.normSq_eq_zero.mp (by linarith)
    have h3 : uR 1 = 0 := Complex.normSq_eq_zero.mp (by linarith)
    apply hne; ext k; fin_cases k <;> simp [mkDirac, h0, h1, h2, h3]
  have hshell := dirac_nonzero_on_shell p₀ p₁ p₂ p₃ m _ hne hsol
  rw [Q31_expand] at hshell
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons] at hshell
  have hp0_ge_m : m ≤ p₀ := by nlinarith [sq_nonneg p₁, sq_nonneg p₂, sq_nonneg p₃]
  have hbilin_pos : 0 < (diracMassBilinear (mkDirac uL uR) (mkDirac uL uR)).re := by nlinarith
  have hbilin_le : (diracMassBilinear (mkDirac uL uR) (mkDirac uL uR)).re ≤
      (diracEuclidInner (mkDirac uL uR) (mkDirac uL uR)).re := by nlinarith
  have hQJ : Q31 (diracCurrent uL uR) =
      -((diracMassBilinear (mkDirac uL uR) (mkDirac uL uR)).re ^ 2) := by
    have hg := (dirac_gordon_identity p₀ p₁ p₂ p₃ m _ _ hsol hsol).2.1
    have hJcomp : ∀ μ : Fin 4,
        m * diracCurrent uL uR μ =
          -(if μ = 0 then -p₀ else ![p₀, p₁, p₂, p₃] μ) *
            (diracMassBilinear (mkDirac uL uR) (mkDirac uL uR)).re := by
      intro μ
      have hμ := congrArg (fun z => (-Complex.I) * z) (hg μ)
      have hL : -Complex.I * ((↑m : ℂ) * diracFourCurrent (mkDirac uL uR) (mkDirac uL uR) μ) =
          ↑(m * diracCurrent uL uR μ) := by
        rw [show -Complex.I * ((↑m : ℂ) * diracFourCurrent (mkDirac uL uR) (mkDirac uL uR) μ) =
            (↑m : ℂ) * (-Complex.I * diracFourCurrent (mkDirac uL uR) (mkDirac uL uR) μ) by ring,
          hrealJ μ]; push_cast; rfl
      rw [hL] at hμ
      have hre := congrArg Complex.re hμ
      simp only [Complex.ofReal_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, hbilin_im] at hre
      linarith
    have h0 := hJcomp 0; have h1 := hJcomp 1; have h2 := hJcomp 2; have h3 := hJcomp 3
    simp only [↓reduceIte, Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 h3
    have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm.ne'
    apply mul_left_cancel₀ hm2
    rw [Q31_expand]
    have hkey : m ^ 2 * (-(diracCurrent uL uR 0 * diracCurrent uL uR 0) +
        diracCurrent uL uR 1 * diracCurrent uL uR 1 +
        diracCurrent uL uR 2 * diracCurrent uL uR 2 +
        diracCurrent uL uR 3 * diracCurrent uL uR 3) =
        -(m * diracCurrent uL uR 0) ^ 2 + (m * diracCurrent uL uR 1) ^ 2 +
        (m * diracCurrent uL uR 2) ^ 2 + (m * diracCurrent uL uR 3) ^ 2 := by ring
    rw [hkey, h0, h1, h2, h3]
    nlinarith [hshell]
  exact ⟨hbilin_pos, hbilin_le, hQJ⟩

/-- For `m ≠ 0`, a nonzero on-shell Dirac amplitude `w` uniquely determines its four-momentum `p`. -/
theorem dirac_amplitude_fixes_momentum {m : ℝ} (hm : m ≠ 0) {w : Fin 4 → ℂ} (hw : w ≠ 0)
    (p q : Fin 4 → ℝ)
    (hp : weylSlash (p 0) (p 1) (p 2) (p 3) *ᵥ w = (Complex.I * ↑m) • w)
    (hq : weylSlash (q 0) (q 1) (q 2) (q 3) *ᵥ w = (Complex.I * ↑m) • w) :
    p = q := by
  have hgp := dirac_gordon_identity (p 0) (p 1) (p 2) (p 3) m w w hp hp
  have hgq := dirac_gordon_identity (q 0) (q 1) (q 2) (q 3) m w w hq hq
  have hww_ne : diracEuclidInner w w ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have hnorm : (diracEuclidInner w w).re =
        Complex.normSq (w 0) + Complex.normSq (w 1) +
        Complex.normSq (w 2) + Complex.normSq (w 3) := by
      simp [diracEuclidInner, Complex.normSq_apply, Complex.star_def]
    rw [hnorm, Complex.zero_re] at hre
    have hnn0 := Complex.normSq_nonneg (w 0)
    have hnn1 := Complex.normSq_nonneg (w 1)
    have hnn2 := Complex.normSq_nonneg (w 2)
    have hnn3 := Complex.normSq_nonneg (w 3)
    have hz0 : w 0 = 0 := Complex.normSq_eq_zero.mp (by linarith)
    have hz1 : w 1 = 0 := Complex.normSq_eq_zero.mp (by linarith)
    have hz2 : w 2 = 0 := Complex.normSq_eq_zero.mp (by linarith)
    have hz3 : w 3 = 0 := Complex.normSq_eq_zero.mp (by linarith)
    apply hw; ext k; fin_cases k <;> assumption
  have hbilin_ne : diracMassBilinear w w ≠ 0 := by
    intro h0
    have ht := hgp.2.2.1
    rw [h0, mul_zero] at ht
    rcases mul_eq_zero.mp ht with hm0 | hw0
    · exact hm (Complex.ofReal_eq_zero.mp hm0)
    · exact hww_ne hw0
  ext μ
  have h1 := hgp.2.1 μ
  have h2 := hgq.2.1 μ
  have heq : (-Complex.I * (↑(if μ = 0 then -p 0 else ![p 0, p 1, p 2, p 3] μ) : ℂ)) *
      diracMassBilinear w w =
      (-Complex.I * (↑(if μ = 0 then -q 0 else ![q 0, q 1, q 2, q 3] μ) : ℂ)) *
      diracMassBilinear w w := h1.symm.trans h2
  have hcancel := mul_right_cancel₀ hbilin_ne heq
  have hcancel2 := mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) hcancel
  have hR := Complex.ofReal_injective hcancel2
  fin_cases μ <;> simpa using hR

/-! ### 5. Minimal EM coupling, Weyl block decomposition, and Pauli square (`g = 2`) -/

private lemma weylGamma_prod_blocks :
    weylGamma 2 * weylGamma 3 = !![0, Complex.I, 0, 0; Complex.I, 0, 0, 0; 0, 0, 0, Complex.I; 0, 0, Complex.I, 0] ∧
    weylGamma 3 * weylGamma 1 = !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0] ∧
    weylGamma 1 * weylGamma 2 = !![Complex.I, 0, 0, 0; 0, -Complex.I, 0, 0; 0, 0, Complex.I, 0; 0, 0, 0, -Complex.I] ∧
    weylGamma 1 * weylGamma 0 = !![0, -1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] ∧
    weylGamma 2 * weylGamma 0 = !![0, Complex.I, 0, 0; -Complex.I, 0, 0, 0; 0, 0, 0, -Complex.I; 0, 0, Complex.I, 0] ∧
    weylGamma 3 * weylGamma 0 = !![-1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show !![0, Complex.I, 0, 0; Complex.I, 0, 0, 0; 0, 0, 0, Complex.I; 0, 0, Complex.I, 0] =
        castG4 (Matrix.of fun i j => match i, j with
          | 0, 1 => GInt.I | 1, 0 => GInt.I | 2, 3 => GInt.I | 3, 2 => GInt.I | _, _ => 0)
        by gmat4_lift]
    dirac_gmat_decide
  · rw [show (!![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0] : Matrix (Fin 4) (Fin 4) ℂ) =
        castG4 (Matrix.of fun i j => match i, j with
          | 0, 1 => 1 | 1, 0 => -1 | 2, 3 => 1 | 3, 2 => -1 | _, _ => 0)
        by gmat4_lift]
    dirac_gmat_decide
  · rw [show !![Complex.I, 0, 0, 0; 0, -Complex.I, 0, 0; 0, 0, Complex.I, 0; 0, 0, 0, -Complex.I] =
        castG4 (Matrix.of fun i j => match i, j with
          | 0, 0 => GInt.I | 1, 1 => -GInt.I | 2, 2 => GInt.I | 3, 3 => -GInt.I | _, _ => 0)
        by gmat4_lift]
    dirac_gmat_decide
  · rw [show (!![0, -1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] : Matrix (Fin 4) (Fin 4) ℂ) =
        castG4 (Matrix.of fun i j => match i, j with
          | 0, 1 => -1 | 1, 0 => -1 | 2, 3 => 1 | 3, 2 => 1 | _, _ => 0)
        by gmat4_lift]
    dirac_gmat_decide
  · rw [show !![0, Complex.I, 0, 0; -Complex.I, 0, 0, 0; 0, 0, 0, -Complex.I; 0, 0, Complex.I, 0] =
        castG4 (Matrix.of fun i j => match i, j with
          | 0, 1 => GInt.I | 1, 0 => -GInt.I | 2, 3 => -GInt.I | 3, 2 => GInt.I | _, _ => 0)
        by gmat4_lift]
    dirac_gmat_decide
  · rw [show (!![-1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1] : Matrix (Fin 4) (Fin 4) ℂ) =
        castG4 (Matrix.of fun i j => match i, j with
          | 0, 0 => -1 | 1, 1 => 1 | 2, 2 => 1 | 3, 3 => -1 | _, _ => 0)
        by gmat4_lift]
    dirac_gmat_decide

/-- Exact Weyl block-diagonal field-strength matrix:
`-(i e / 2) ∑_{μ,ν} F_{μν} γ^μ γ^ν = diag(e σ·(B + i E), e σ·(B - i E))`
with `B = (F₂₃, F₃₁, F₁₂)` and `E_k = F_{k0}`. -/
theorem weyl_em_field_strength_blocks (e E₁ E₂ E₃ B₁ B₂ B₃ : ℝ) :
    let M : Matrix (Fin 4) (Fin 4) ℂ :=
      (-(Complex.I * ↑e)) •
        ((↑B₁ : ℂ) • (weylGamma 2 * weylGamma 3) +
         (↑B₂ : ℂ) • (weylGamma 3 * weylGamma 1) +
         (↑B₃ : ℂ) • (weylGamma 1 * weylGamma 2) +
         (↑E₁ : ℂ) • (weylGamma 1 * weylGamma 0) +
         (↑E₂ : ℂ) • (weylGamma 2 * weylGamma 0) +
         (↑E₃ : ℂ) • (weylGamma 3 * weylGamma 0))
    let U : Matrix (Fin 2) (Fin 2) ℂ :=
      (↑e : ℂ) • (pauliDot B₁ B₂ B₃ + Complex.I • pauliDot E₁ E₂ E₃)
    let L : Matrix (Fin 2) (Fin 2) ℂ :=
      (↑e : ℂ) • (pauliDot B₁ B₂ B₃ - Complex.I • pauliDot E₁ E₂ E₃)
    M = !![U 0 0, U 0 1, 0, 0;
           U 1 0, U 1 1, 0, 0;
           0, 0, L 0 0, L 0 1;
           0, 0, L 1 0, L 1 1] := by
  dsimp only
  obtain ⟨h23, h31, h12, h10, h20, h30⟩ := weylGamma_prod_blocks
  rw [h23, h31, h12, h10, h20, h30]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliDot] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Exact Pauli square `(σ · Π)² = Π² - e σ · B` on any three operators `P₁, P₂, P₃`
satisfying `[P₁, P₂] = i e B₃`, `[P₂, P₃] = i e B₁`, `[P₃, P₁] = i e B₂`, fixing `g = 2`. -/
theorem pauli_square_gyromagnetic_two {R : Type*} [Ring R] [Algebra ℂ R]
    (P₁ P₂ P₃ : R) (e B₁ B₂ B₃ : ℝ)
    (h12 : P₁ * P₂ - P₂ * P₁ = (Complex.I * ↑(e * B₃)) • (1 : R))
    (h23 : P₂ * P₃ - P₃ * P₂ = (Complex.I * ↑(e * B₁)) • (1 : R))
    (h31 : P₃ * P₁ - P₁ * P₃ = (Complex.I * ↑(e * B₂)) • (1 : R)) :
    let σP : Matrix (Fin 2) (Fin 2) R :=
      !![P₃, P₁ - Complex.I • P₂;
         P₁ + Complex.I • P₂, -P₃]
    let σB : Matrix (Fin 2) (Fin 2) R :=
      !![(↑(e * B₃) : ℂ) • 1, (↑(e * B₁) - Complex.I * ↑(e * B₂)) • 1;
         (↑(e * B₁) + Complex.I * ↑(e * B₂)) • 1, -(↑(e * B₃) : ℂ) • 1]
    σP * σP = (P₁ * P₁ + P₂ * P₂ + P₃ * P₃) • (1 : Matrix (Fin 2) (Fin 2) R) - σB := by
  dsimp only
  have hI2 : ∀ x : R, Complex.I • (Complex.I • x) = -x := fun x => by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hI2_1 : (Complex.I * (Complex.I * ↑(e * B₃))) • (1 : R) = -((↑(e * B₃) : ℂ) • 1) := by
    rw [← mul_assoc, Complex.I_mul_I]; simp [neg_smul]
  have hI2_3 : (Complex.I * (Complex.I * ↑(e * B₁))) • (1 : R) = -((↑(e * B₁) : ℂ) • 1) := by
    rw [← mul_assoc, Complex.I_mul_I]; simp [neg_smul]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one,
      cons_val_zero, Fin.sum_univ_two, cons_val_one, mul_add, sub_mul, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_sub, hI2, sub_neg_eq_add, ofReal_mul, neg_smul, Matrix.sub_apply,
      Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
    have hstep : P₃ * P₃ + (P₁ * P₁ - Complex.I • (P₂ * P₁) + (Complex.I • (P₁ * P₂) + P₂ * P₂)) =
        P₁ * P₁ + P₂ * P₂ + P₃ * P₃ + Complex.I • (P₁ * P₂ - P₂ * P₁) := by
      rw [smul_sub]; abel
    rw [hstep, h12, smul_smul, hI2_1, sub_eq_add_neg]; push_cast; rfl
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply, of_apply, cons_val',
      cons_val_fin_one, cons_val_zero, cons_val_one, Fin.sum_univ_two, mul_sub, Algebra.mul_smul_comm,
      mul_neg, sub_mul, Algebra.smul_mul_assoc, neg_sub, ofReal_mul, neg_smul, Matrix.sub_apply,
      Matrix.smul_apply, Nat.reduceAdd, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne,
      smul_eq_mul, mul_zero, zero_sub]
    have hstep : P₃ * P₁ - Complex.I • (P₃ * P₂) + (Complex.I • (P₂ * P₃) - P₁ * P₃) =
        (P₃ * P₁ - P₁ * P₃) + Complex.I • (P₂ * P₃ - P₃ * P₂) := by
      rw [smul_sub]; abel
    rw [hstep, h31, h23, smul_smul, hI2_3, sub_smul, neg_sub]
    push_cast; abel
  · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, Matrix.mul_apply, of_apply, cons_val',
      cons_val_fin_one, cons_val_one, cons_val_zero, Fin.sum_univ_two, add_mul, Algebra.smul_mul_assoc,
      mul_add, neg_mul, Algebra.mul_smul_comm, smul_neg, ofReal_mul, neg_smul, Matrix.sub_apply,
      Matrix.smul_apply, Nat.reduceAdd, ne_eq, one_ne_zero, not_false_eq_true, one_apply_ne,
      smul_eq_mul, mul_zero, zero_sub]
    have hstep : P₁ * P₃ + Complex.I • (P₂ * P₃) + (-(P₃ * P₁) + -(Complex.I • (P₃ * P₂))) =
        -(P₃ * P₁ - P₁ * P₃) + Complex.I • (P₂ * P₃ - P₃ * P₂) := by
      rw [smul_sub]; abel
    rw [hstep, h31, h23, smul_smul, hI2_3, add_smul, neg_add]
    push_cast; abel
  · simp only [Fin.mk_one, Fin.isValue, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one,
      cons_val_one, Fin.sum_univ_two, cons_val_zero, mul_sub, add_mul, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_add, hI2, mul_neg, neg_mul, neg_neg, ofReal_mul, neg_smul,
      Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, sub_neg_eq_add]
    have hstep : P₁ * P₁ + Complex.I • (P₂ * P₁) - (Complex.I • (P₁ * P₂) + -(P₂ * P₂)) + P₃ * P₃ =
        P₁ * P₁ + P₂ * P₂ + P₃ * P₃ - Complex.I • (P₁ * P₂ - P₂ * P₁) := by
      rw [smul_sub]; abel
    rw [hstep, h12, smul_smul, hI2_1, sub_neg_eq_add]; push_cast; rfl

/-! ### 6. Dual map `ω = γ⁰ γ¹ γ² γ³ = i γ⁵`, charge conjugation `Ψ^c`, and antiparticle `ω Ψ^c` -/

/-- `ω = γ⁰ γ¹ γ² γ³ = i γ⁵`, commutes with every total rotor `S(M)`, preserves `J^μ` and `ρ`,
and negates `Ψ̄ Ψ`. -/
theorem weylOmega_full_properties (M : Matrix (Fin 2) (Fin 2) ℂ) (uL uR : DualSpinor) :
    weylGamma 0 * weylGamma 1 * weylGamma 2 * weylGamma 3 = weylOmega ∧
    Complex.I • weylGamma5 = weylOmega ∧
    weylOmega * spinorRep M = spinorRep M * weylOmega ∧
    diracEuclidInner (weylOmega *ᵥ mkDirac uL uR) (weylOmega *ᵥ mkDirac uL uR) =
      diracEuclidInner (mkDirac uL uR) (mkDirac uL uR) ∧
    (∀ μ, diracFourCurrent (weylOmega *ᵥ mkDirac uL uR) (weylOmega *ᵥ mkDirac uL uR) μ =
      diracFourCurrent (mkDirac uL uR) (mkDirac uL uR) μ) ∧
    diracMassBilinear (weylOmega *ᵥ mkDirac uL uR) (weylOmega *ᵥ mkDirac uL uR) =
      -diracMassBilinear (mkDirac uL uR) (mkDirac uL uR) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dirac_gmat_decide
  · dirac_gmat_decide
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [weylOmega, spinorRep, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  · simp [diracEuclidInner, weylOmega, mkDirac, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Complex.star_def]
    ring_nf; simp [Complex.I_sq]
  · intro μ
    rw [diracFourCurrent, diracFourCurrent, diracAdjointMat_mul_weylGamma_eq μ]
    fin_cases μ <;>
      simp [diracEuclidInner, currentMat, weylOmega, mkDirac, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, Complex.star_def] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · simp [diracMassBilinear, diracEuclidInner, diracAdjointMat, weylOmega, mkDirac,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, Complex.star_def]
    ring_nf; simp [Complex.I_sq]; ring

/-- Quaternionic spin-flip `J` transforms under any `M ∈ SL(2,ℂ)` as `J(M u) = (Mᴴ)⁻¹ J u`,
and in particular commutes with every dual rotor `U ∈ SU(2)`. -/
theorem spinFlip_sl2_and_su2 {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : Matrix.det M = 1)
    (u : DualSpinor) :
    spinFlip (M *ᵥ u) = (sl2Inv M)ᴴ *ᵥ spinFlip u ∧
    (Mᴴ * M = 1 → spinFlip (M *ᵥ u) = M *ᵥ spinFlip u) := by
  have h1 : spinFlip (M *ᵥ u) = (sl2Inv M)ᴴ *ᵥ spinFlip u := by
    ext k; fin_cases k <;>
      simp [spinFlip, sl2Inv, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        Fin.sum_univ_two]; ring
  refine ⟨h1, ?_⟩
  intro hU
  have hMH : Mᴴ = sl2Inv M := by
    calc Mᴴ = Mᴴ * 1 := (Matrix.mul_one _).symm
      _ = Mᴴ * (M * sl2Inv M) := by rw [(sl2Inv_mul hM).1]
      _ = (Mᴴ * M) * sl2Inv M := (Matrix.mul_assoc _ _ _).symm
      _ = sl2Inv M := by rw [hU, Matrix.one_mul]
  rw [h1, ← hMH, Matrix.conjTranspose_conjTranspose]

/-- Charge conjugation on `ℂ⁴` directly as a function `(Fin 4 → ℂ) → (Fin 4 → ℂ)`. -/
def diracChargeConjVec (Ψ : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![-star (Ψ 3), star (Ψ 2), star (Ψ 1), -star (Ψ 0)]

/-- Charge conjugation `Ψ^c = (-J u_R, J u_L)` commutes with every `γ^μ` and every `S(M)`,
reverses `p ↦ -p`, preserves `ρ` and `J^μ`, and negates `Ψ̄ Ψ`; the antiparticle `ω Ψ^c`
commutes with `S(M)` and preserves `p`, `ρ`, `J^μ`, and `Ψ̄ Ψ`. -/
theorem chargeConj_and_antiparticle_full (p₀ p₁ p₂ p₃ m : ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (uL uR : DualSpinor) :
    let Ψ := mkDirac uL uR
    let Ψc := diracChargeConj uL uR
    let Ψa := weylOmega *ᵥ Ψc
    (∀ μ : Fin 4, weylGamma μ *ᵥ Ψc = diracChargeConjVec (weylGamma μ *ᵥ Ψ)) ∧
    spinorRep M *ᵥ Ψc = diracChargeConj (M *ᵥ uL) ((sl2Inv M)ᴴ *ᵥ uR) ∧
    diracEuclidInner Ψc Ψc = diracEuclidInner Ψ Ψ ∧
    (∀ μ, diracFourCurrent Ψc Ψc μ = diracFourCurrent Ψ Ψ μ) ∧
    diracMassBilinear Ψc Ψc = -diracMassBilinear Ψ Ψ ∧
    diracEuclidInner Ψa Ψa = diracEuclidInner Ψ Ψ ∧
    (∀ μ, diracFourCurrent Ψa Ψa μ = diracFourCurrent Ψ Ψ μ) ∧
    diracMassBilinear Ψa Ψa = diracMassBilinear Ψ Ψ ∧
    (weylSlash p₀ p₁ p₂ p₃ *ᵥ Ψ = (Complex.I * ↑m) • Ψ →
      weylSlash (-p₀) (-p₁) (-p₂) (-p₃) *ᵥ Ψc = (Complex.I * ↑m) • Ψc ∧
      weylSlash p₀ p₁ p₂ p₃ *ᵥ Ψa = (Complex.I * ↑m) • Ψa) := by
  dsimp only
  have hγ : ∀ μ : Fin 4, weylGamma μ *ᵥ diracChargeConj uL uR =
      diracChargeConjVec (weylGamma μ *ᵥ mkDirac uL uR) := by
    intro μ
    fin_cases μ <;>
      (ext k; fin_cases k <;>
        simp [weylGamma, diracChargeConj, diracChargeConjVec, mkDirac, spinFlip, Matrix.mulVec,
          dotProduct, Fin.sum_univ_four, Complex.star_def])
  have hSM : spinorRep M *ᵥ diracChargeConj uL uR =
      diracChargeConj (M *ᵥ uL) ((sl2Inv M)ᴴ *ᵥ uR) := by
    ext k; fin_cases k <;>
      simp [spinorRep, diracChargeConj, mkDirac, spinFlip, sl2Inv, Matrix.mulVec, dotProduct,
        Matrix.conjTranspose_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring
  have hrhoC : diracEuclidInner (diracChargeConj uL uR) (diracChargeConj uL uR) =
      diracEuclidInner (mkDirac uL uR) (mkDirac uL uR) := by
    simp [diracEuclidInner, diracChargeConj, mkDirac, spinFlip]; ring
  have hJC : ∀ μ, diracFourCurrent (diracChargeConj uL uR) (diracChargeConj uL uR) μ =
      diracFourCurrent (mkDirac uL uR) (mkDirac uL uR) μ := by
    intro μ
    rw [diracFourCurrent, diracFourCurrent, diracAdjointMat_mul_weylGamma_eq μ]
    fin_cases μ <;>
      (simp [diracEuclidInner, currentMat, diracChargeConj, mkDirac, spinFlip, Matrix.mulVec,
        dotProduct, Fin.sum_univ_four]; ring)
  have hbilinC : diracMassBilinear (diracChargeConj uL uR) (diracChargeConj uL uR) =
      -diracMassBilinear (mkDirac uL uR) (mkDirac uL uR) := by
    simp [diracMassBilinear, diracEuclidInner, diracAdjointMat, diracChargeConj, mkDirac,
      spinFlip, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Complex.star_def]; ring
  have hω := weylOmega_full_properties M (fun k => -spinFlip uR k) (spinFlip uL)
  have hrhoA : diracEuclidInner (weylOmega *ᵥ diracChargeConj uL uR)
      (weylOmega *ᵥ diracChargeConj uL uR) = diracEuclidInner (mkDirac uL uR) (mkDirac uL uR) :=
    hω.2.2.2.1.trans hrhoC
  have hJA : ∀ μ, diracFourCurrent (weylOmega *ᵥ diracChargeConj uL uR)
      (weylOmega *ᵥ diracChargeConj uL uR) μ = diracFourCurrent (mkDirac uL uR) (mkDirac uL uR) μ :=
    fun μ => (hω.2.2.2.2.1 μ).trans (hJC μ)
  have hbilinA : diracMassBilinear (weylOmega *ᵥ diracChargeConj uL uR)
      (weylOmega *ᵥ diracChargeConj uL uR) = diracMassBilinear (mkDirac uL uR) (mkDirac uL uR) := by
    change diracMassBilinear (weylOmega *ᵥ mkDirac (fun k => -spinFlip uR k) (spinFlip uL))
      (weylOmega *ᵥ mkDirac (fun k => -spinFlip uR k) (spinFlip uL)) = _
    rw [hω.2.2.2.2.2]
    change -diracMassBilinear (diracChargeConj uL uR) (diracChargeConj uL uR) = _
    rw [hbilinC, neg_neg]
  refine ⟨hγ, hSM, hrhoC, hJC, hbilinC, hrhoA, hJA, hbilinA, ?_⟩
  intro hsol
  have hsolC : weylSlash (-p₀) (-p₁) (-p₂) (-p₃) *ᵥ diracChargeConj uL uR =
      (Complex.I * ↑m) • diracChargeConj uL uR := by
    have h0 := congrArg star (congrFun hsol 0)
    have h1 := congrArg star (congrFun hsol 1)
    have h2 := congrArg star (congrFun hsol 2)
    have h3 := congrArg star (congrFun hsol 3)
    simp [weylSlash, mkDirac, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Complex.star_def] at h0 h1 h2 h3
    ext k
    fin_cases k <;>
      simp [weylSlash, diracChargeConj, mkDirac, spinFlip, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, Complex.star_def]
    · linear_combination h3
    · linear_combination -h2
    · linear_combination -h1
    · linear_combination h0
  have hsolA : weylSlash p₀ p₁ p₂ p₃ *ᵥ (weylOmega *ᵥ diracChargeConj uL uR) =
      (Complex.I * ↑m) • (weylOmega *ᵥ diracChargeConj uL uR) := by
    have hrev := (weylOmega_sq_and_reverses_momentum (-p₀) (-p₁) (-p₂) (-p₃)).2.1
    simp only [neg_neg] at hrev
    rw [Matrix.mulVec_mulVec, ← hrev, ← Matrix.mulVec_mulVec, hsolC, Matrix.mulVec_smul]
  exact ⟨hsolC, hsolA⟩

/-! ### 7. Spacetime Dirac equation, chart CCR, gauge covariance, and current conservation -/

/-- Partial derivative along coordinate `μ` of a field `f : (Fin 4 → ℝ) → E` over `ℝ⁴`. -/
noncomputable def partialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Fin 4) (f : (Fin 4 → ℝ) → E) (x : Fin 4 → ℝ) : E :=
  deriv (fun t : ℝ => f (Function.update x μ t)) (x μ)

/-- Plane wave `Ψ(x) = exp(i (p · x)) w` on `ℝ⁴`. -/
noncomputable def planeWave (p : Fin 4 → ℝ) (w : Fin 4 → ℂ) (x : Fin 4 → ℝ) : Fin 4 → ℂ :=
  Complex.exp (Complex.I * ↑(∑ μ : Fin 4, p μ * x μ)) • w

/-- Exact partial derivative of a plane wave: `∂_μ (e^{i p·x} w) = i p_μ (e^{i p·x} w)`. -/
lemma partialDeriv_planeWave (p : Fin 4 → ℝ) (w : Fin 4 → ℂ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ (planeWave p w) x = (Complex.I * ↑(p μ)) • planeWave p w x := by
  unfold partialDeriv planeWave
  have hfn : (fun t : ℝ => Complex.exp (Complex.I * ↑(∑ ν : Fin 4, p ν * Function.update x μ t ν)) • w) =
      (fun t : ℝ => Complex.exp (Complex.I * ↑(∑ ν : Fin 4, p ν * x ν) +
        (Complex.I * ↑(p μ)) * ((t : ℂ) - ↑(x μ))) • w) := by
    funext t
    congr 2
    have hsum : ∑ ν : Fin 4, p ν * Function.update x μ t ν =
        (∑ ν : Fin 4, p ν * x ν) + p μ * (t - x μ) := by
      fin_cases μ <;> simp [Fin.sum_univ_four, Function.update] <;> ring
    rw [hsum]; push_cast; ring
  rw [hfn]
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) - ↑(x μ)) 1 (x μ) := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x μ)).sub_const (↑(x μ) : ℂ)
  have h2 : HasDerivAt (fun t : ℝ => Complex.I * ↑(∑ ν : Fin 4, p ν * x ν) +
      (Complex.I * ↑(p μ)) * ((t : ℂ) - ↑(x μ))) (Complex.I * ↑(p μ)) (x μ) := by
    simpa using (h1.const_mul (Complex.I * ↑(p μ))).const_add
      (Complex.I * ↑(∑ ν : Fin 4, p ν * x ν))
  have h3 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ↑(∑ ν : Fin 4, p ν * x ν) +
      (Complex.I * ↑(p μ)) * ((t : ℂ) - ↑(x μ))))
      (Complex.exp (Complex.I * ↑(∑ ν : Fin 4, p ν * x ν)) * (Complex.I * ↑(p μ))) (x μ) := by
    simpa [sub_self, mul_zero, add_zero] using h2.cexp
  have h4 : HasDerivAt (fun t : ℝ =>
      Complex.exp (Complex.I * ↑(∑ ν : Fin 4, p ν * x ν) +
        (Complex.I * ↑(p μ)) * ((t : ℂ) - ↑(x μ))) • w)
      ((Complex.exp (Complex.I * ↑(∑ ν : Fin 4, p ν * x ν)) * (Complex.I * ↑(p μ))) • w) (x μ) :=
    h3.smul_const w
  rw [h4.deriv, mul_comm, smul_smul]

/-- Plane wave `e^{i p·x} w` solves the spacetime Dirac equation `∑_μ γ^μ ∂_μ Ψ = -m Ψ`
if and only if `γ(p) w = i m w`. -/
theorem planeWave_dirac_iff (p : Fin 4 → ℝ) (w : Fin 4 → ℂ) (m : ℝ) (x : Fin 4 → ℝ) :
    (∑ μ : Fin 4, weylGamma μ *ᵥ partialDeriv μ (planeWave p w) x) =
      (-(↑m : ℂ)) • planeWave p w x ↔
    weylSlash (p 0) (p 1) (p 2) (p 3) *ᵥ w = (Complex.I * ↑m) • w := by
  simp_rw [partialDeriv_planeWave, Matrix.mulVec_smul]
  set φ : ℂ := Complex.exp (Complex.I * ↑(∑ ν : Fin 4, p ν * x ν))
  have hφ : φ ≠ 0 := Complex.exp_ne_zero _
  have hLHS : (∑ μ : Fin 4, (Complex.I * ↑(p μ)) • (weylGamma μ *ᵥ (φ • w))) =
      (Complex.I * φ) • (weylSlash (p 0) (p 1) (p 2) (p 3) *ᵥ w) := by
    rw [weylSlash_eq_sum_gamma p]
    simp only [Fin.sum_univ_four, Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.smul_mulVec]
    ext k; simp; ring
  have hRHS : (-(↑m : ℂ)) • (φ • w) = (Complex.I * φ) • ((Complex.I * ↑m) • w) := by
    ext k; simp; linear_combination -(↑m : ℂ) * φ * w k * Complex.I_sq
  change (∑ μ : Fin 4, (Complex.I * ↑(p μ)) • (weylGamma μ *ᵥ (φ • w))) =
      (-(↑m : ℂ)) • (φ • w) ↔ _
  rw [hLHS, hRHS]
  have hIφ : Complex.I * φ ≠ 0 := mul_ne_zero Complex.I_ne_zero hφ
  constructor
  · intro heq
    ext k
    exact mul_left_cancel₀ hIφ (by simpa using congrFun heq k)
  · intro h; rw [h]

private lemma hasDerivAt_fin4 {f : ℝ → Fin 4 → ℂ} {f' : Fin 4 → ℂ} {t : ℝ}
    (h : ∀ k : Fin 4, HasDerivAt (fun s => f s k) (f' k) t) : HasDerivAt f f' t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  exact hasFDerivAt_pi.mpr fun k => (h k).hasFDerivAt

/-- Canonical chart position–momentum commutator `[X^ν, P_μ] = i δ^ν_μ` on differentiable
fields `Ψ : (Fin 4 → ℝ) → (Fin 4 → ℂ)`. -/
theorem chart_ccr_exact (Ψ : (Fin 4 → ℝ) → (Fin 4 → ℂ)) (ν μ : Fin 4) (x : Fin 4 → ℝ)
    (hdiff : DifferentiableAt ℝ (fun t : ℝ => Ψ (Function.update x μ t)) (x μ)) :
    let X : Fin 4 → ((Fin 4 → ℝ) → (Fin 4 → ℂ)) → (Fin 4 → ℝ) → (Fin 4 → ℂ) :=
      fun α f y => (↑(y α) : ℂ) • f y
    let P : Fin 4 → ((Fin 4 → ℝ) → (Fin 4 → ℂ)) → (Fin 4 → ℝ) → (Fin 4 → ℂ) :=
      fun β f y => (-Complex.I) • partialDeriv β f y
    X ν (P μ Ψ) x - P μ (X ν Ψ) x =
      (if ν = μ then Complex.I else 0) • Ψ x := by
  dsimp only
  unfold partialDeriv
  have hcomp : ∀ k : Fin 4,
      HasDerivAt (fun t : ℝ => Ψ (Function.update x μ t) k)
        (deriv (fun t : ℝ => Ψ (Function.update x μ t)) (x μ) k) (x μ) := fun k =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) k).hasFDerivAt.comp_hasDerivAt
      (x μ) hdiff.hasDerivAt
  by_cases hνμ : ν = μ
  · subst hνμ
    have hfun : (fun t : ℝ => (↑(Function.update x ν t ν) : ℂ) • Ψ (Function.update x ν t)) =
        (fun t : ℝ => (↑t : ℂ) • Ψ (Function.update x ν t)) := by
      funext t; simp
    rw [hfun, ite_eq_left rfl]
    have hc : HasDerivAt (fun t : ℝ => (↑t : ℂ)) (1 : ℂ) (x ν) :=
      Complex.ofRealCLM.hasDerivAt (x := x ν)
    have hpi : HasDerivAt (fun t : ℝ => (↑t : ℂ) • Ψ (Function.update x ν t))
        ((1 : ℂ) • Ψ (Function.update x ν (x ν)) +
          (↑(x ν) : ℂ) • deriv (fun t : ℝ => Ψ (Function.update x ν t)) (x ν)) (x ν) := by
      apply hasDerivAt_fin4
      intro k
      have hmul : HasDerivAt (fun s : ℝ => (↑s : ℂ) * Ψ (Function.update x ν s) k)
          ((1 : ℂ) * Ψ (Function.update x ν (x ν)) k +
            (↑(x ν) : ℂ) * deriv (fun t : ℝ => Ψ (Function.update x ν t)) (x ν) k) (x ν) :=
        hc.mul (hcomp k)
      exact hmul
    rw [hpi.deriv, Function.update_eq_self]
    ext k; simp; ring
  · rw [ite_eq_right hνμ, zero_smul]
    have hfun : (fun t : ℝ => (↑(Function.update x μ t ν) : ℂ) • Ψ (Function.update x μ t)) =
        (fun t : ℝ => (↑(x ν) : ℂ) • Ψ (Function.update x μ t)) := by
      funext t; simp [Function.update_of_ne hνμ]
    rw [hfun]
    have hpi : HasDerivAt (fun t : ℝ => (↑(x ν) : ℂ) • Ψ (Function.update x μ t))
        ((↑(x ν) : ℂ) • deriv (fun t : ℝ => Ψ (Function.update x μ t)) (x μ)) (x μ) := by
      apply hasDerivAt_fin4
      intro k
      exact (hcomp k).const_mul (↑(x ν) : ℂ)
    rw [hpi.deriv]
    ext k; simp; ring

/-- No continuous nonzero field `Ψ : (Fin 4 → ℝ) → (Fin 4 → ℂ)` is an eigenfield of `X^ν`. -/
theorem no_continuous_position_eigenfield (Ψ : (Fin 4 → ℝ) → (Fin 4 → ℂ)) (ν : Fin 4) (lam : ℂ)
    (hcont : Continuous Ψ)
    (heig : ∀ x : Fin 4 → ℝ, (↑(x ν) : ℂ) • Ψ x = lam • Ψ x) :
    ∀ x : Fin 4 → ℝ, Ψ x = 0 := by
  have hvanish : ∀ x : Fin 4 → ℝ, (↑(x ν) : ℂ) ≠ lam → Ψ x = 0 := by
    intro x hne
    have hsub : ((↑(x ν) : ℂ) - lam) • Ψ x = 0 := by rw [sub_smul, heig x, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
  intro x
  by_cases hne : (↑(x ν) : ℂ) ≠ lam
  · exact hvanish x hne
  · push Not at hne
    have h1 : Filter.Tendsto (fun n : ℕ => x ν + (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds (x ν)) := by
      have hz : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (tendsto_const_nhds (x := x ν)).add hz
    have hupd : Continuous (fun t : ℝ => Function.update x ν t) :=
      continuous_pi fun i => by
        by_cases hi : i = ν
        · subst hi; simp only [Function.update_self]; exact continuous_id
        · simp only [Function.update_of_ne hi]; exact continuous_const
    have htend : Filter.Tendsto (fun n : ℕ => Function.update x ν (x ν + (1 : ℝ) / ((n : ℝ) + 1)))
        Filter.atTop (nhds x) := by
      have hc := (hupd.tendsto (x ν)).comp h1
      simpa [Function.comp_def, Function.update_eq_self] using hc
    have hzero : Filter.Tendsto (fun n : ℕ => Ψ (Function.update x ν (x ν + (1 : ℝ) / ((n : ℝ) + 1))))
        Filter.atTop (nhds 0) := by
      have hconst : (fun n : ℕ => Ψ (Function.update x ν (x ν + (1 : ℝ) / ((n : ℝ) + 1)))) = fun _ => 0 := by
        funext n
        apply hvanish
        simp only [Function.update_self, ← hne]
        intro heq
        have hR := Complex.ofReal_injective heq
        have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
        linarith
      rw [hconst]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique ((hcont.tendsto x).comp htend) hzero

/-- Local `U(1)` gauge covariance of the minimal-coupling covariant derivative `D_μ = ∂_μ - i e A_μ`:
under `Ψ' = e^{i e χ} Ψ`, `A'_μ = A_μ + ∂_μ χ`, we have `D'_μ Ψ' = e^{i e χ} (D_μ Ψ)`. -/
theorem minimal_em_gauge_covariance (e : ℝ) (χ : (Fin 4 → ℝ) → ℝ)
    (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (Ψ : (Fin 4 → ℝ) → (Fin 4 → ℂ)) (μ : Fin 4) (x : Fin 4 → ℝ)
    (hχ : DifferentiableAt ℝ (fun t : ℝ => χ (Function.update x μ t)) (x μ))
    (hΨ : DifferentiableAt ℝ (fun t : ℝ => Ψ (Function.update x μ t)) (x μ)) :
    let g : (Fin 4 → ℝ) → ℂ := fun y => Complex.exp (Complex.I * ↑(e * χ y))
    let Ψ' : (Fin 4 → ℝ) → (Fin 4 → ℂ) := fun y => g y • Ψ y
    let A' : Fin 4 → (Fin 4 → ℝ) → ℝ := fun ν y => A ν y + partialDeriv ν χ y
    partialDeriv μ Ψ' x - (Complex.I * ↑(e * A' μ x)) • Ψ' x =
      g x • (partialDeriv μ Ψ x - (Complex.I * ↑(e * A μ x)) • Ψ x) := by
  dsimp only
  unfold partialDeriv
  have hphase : HasDerivAt (fun t : ℝ => Complex.I * ↑(e * χ (Function.update x μ t)))
      (Complex.I * ↑(e * deriv (fun t : ℝ => χ (Function.update x μ t)) (x μ))) (x μ) := by
    have h1 : HasDerivAt (fun t : ℝ => e * χ (Function.update x μ t))
        (e * deriv (fun t : ℝ => χ (Function.update x μ t)) (x μ)) (x μ) :=
      hχ.hasDerivAt.const_mul e
    have h2 : HasDerivAt (fun t : ℝ => (↑(e * χ (Function.update x μ t)) : ℂ))
        (↑(e * deriv (fun t : ℝ => χ (Function.update x μ t)) (x μ))) (x μ) :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (x μ) h1
    simpa using h2.const_mul Complex.I
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ↑(e * χ (Function.update x μ t))))
      (Complex.exp (Complex.I * ↑(e * χ x)) *
        (Complex.I * ↑(e * deriv (fun t : ℝ => χ (Function.update x μ t)) (x μ)))) (x μ) := by
    simpa [Function.update_eq_self] using hphase.cexp
  have hcomp : ∀ k : Fin 4,
      HasDerivAt (fun t : ℝ => Ψ (Function.update x μ t) k)
        (deriv (fun t : ℝ => Ψ (Function.update x μ t)) (x μ) k) (x μ) := fun k =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) k).hasFDerivAt.comp_hasDerivAt
      (x μ) hΨ.hasDerivAt
  have hprod : HasDerivAt
      (fun t : ℝ => Complex.exp (Complex.I * ↑(e * χ (Function.update x μ t))) • Ψ (Function.update x μ t))
      ((Complex.exp (Complex.I * ↑(e * χ x)) *
          (Complex.I * ↑(e * deriv (fun t : ℝ => χ (Function.update x μ t)) (x μ)))) • Ψ (Function.update x μ (x μ)) +
        Complex.exp (Complex.I * ↑(e * χ x)) • deriv (fun t : ℝ => Ψ (Function.update x μ t)) (x μ)) (x μ) := by
    apply hasDerivAt_fin4
    intro k
    have hm := hexp.mul (hcomp k)
    rw [Function.update_eq_self] at hm ⊢
    exact hm
  rw [hprod.deriv, Function.update_eq_self]
  ext k; simp; ring

/-- Local current conservation `∑_μ ∂_μ (Ψ̄ γ^μ Φ) = 0` for differentiable solutions `Ψ, Φ`
of the minimal-coupling Dirac equation `∑_μ γ^μ (∂_μ - i e A_μ) Ψ = -m Ψ` (real `m, e, A_μ`). -/
theorem dirac_current_conservation (m e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (Ψ Φ : (Fin 4 → ℝ) → (Fin 4 → ℂ)) (x : Fin 4 → ℝ)
    (hΨd : ∀ μ : Fin 4, DifferentiableAt ℝ (fun t : ℝ => Ψ (Function.update x μ t)) (x μ))
    (hΦd : ∀ μ : Fin 4, DifferentiableAt ℝ (fun t : ℝ => Φ (Function.update x μ t)) (x μ))
    (hΨ : ∑ μ : Fin 4, weylGamma μ *ᵥ
        (partialDeriv μ Ψ x - (Complex.I * ↑(e * A μ x)) • Ψ x) = (-(↑m : ℂ)) • Ψ x)
    (hΦ : ∑ μ : Fin 4, weylGamma μ *ᵥ
        (partialDeriv μ Φ x - (Complex.I * ↑(e * A μ x)) • Φ x) = (-(↑m : ℂ)) • Φ x) :
    ∑ μ : Fin 4, partialDeriv μ (fun y => diracFourCurrent (Ψ y) (Φ y) μ) x = 0 := by
  have hanti := diracAdjointMat_mul_weylGamma_anti
  have hA_herm : diracAdjointMatᴴ = diracAdjointMat := by dirac_gmat_decide
  have hterm : ∀ μ : Fin 4,
      partialDeriv μ (fun y => diracFourCurrent (Ψ y) (Φ y) μ) x =
        diracEuclidInner (partialDeriv μ Ψ x) ((diracAdjointMat * weylGamma μ) *ᵥ Φ x) +
        diracEuclidInner (Ψ x) ((diracAdjointMat * weylGamma μ) *ᵥ partialDeriv μ Φ x) := by
    intro μ
    unfold partialDeriv diracFourCurrent diracEuclidInner
    set B := diracAdjointMat * weylGamma μ
    have hcomp : ∀ k : Fin 4,
        HasDerivAt (fun t : ℝ => Ψ (Function.update x μ t) k)
          (deriv (fun t : ℝ => Ψ (Function.update x μ t)) (x μ) k) (x μ) := fun k =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) k).hasFDerivAt.comp_hasDerivAt
        (x μ) (hΨd μ).hasDerivAt
    have hcompΦ : ∀ k : Fin 4,
        HasDerivAt (fun t : ℝ => Φ (Function.update x μ t) k)
          (deriv (fun t : ℝ => Φ (Function.update x μ t)) (x μ) k) (x μ) := fun k =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) k).hasFDerivAt.comp_hasDerivAt
        (x μ) (hΦd μ).hasDerivAt
    have hstar : ∀ k : Fin 4,
        HasDerivAt (fun t : ℝ => star (Ψ (Function.update x μ t) k))
          (star (deriv (fun t : ℝ => Ψ (Function.update x μ t)) (x μ) k)) (x μ) := fun k =>
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt (x μ) (hcomp k)
    have hBΦ : ∀ k : Fin 4,
        HasDerivAt (fun t : ℝ => (B *ᵥ Φ (Function.update x μ t)) k)
          ((B *ᵥ deriv (fun t : ℝ => Φ (Function.update x μ t)) (x μ)) k) (x μ) := fun k => by
      have hd0 := (hcompΦ 0).const_mul (B k 0)
      have hd1 := (hcompΦ 1).const_mul (B k 1)
      have hd2 := (hcompΦ 2).const_mul (B k 2)
      have hd3 := (hcompΦ 3).const_mul (B k 3)
      have hd : HasDerivAt
          (fun t : ℝ => ((B k 0 * Φ (Function.update x μ t) 0 + B k 1 * Φ (Function.update x μ t) 1) +
            B k 2 * Φ (Function.update x μ t) 2) + B k 3 * Φ (Function.update x μ t) 3)
          (((B k 0 * deriv (fun t : ℝ => Φ (Function.update x μ t)) (x μ) 0 +
            B k 1 * deriv (fun t : ℝ => Φ (Function.update x μ t)) (x μ) 1) +
            B k 2 * deriv (fun t : ℝ => Φ (Function.update x μ t)) (x μ) 2) +
            B k 3 * deriv (fun t : ℝ => Φ (Function.update x μ t)) (x μ) 3) (x μ) :=
        ((hd0.add hd1).add hd2).add hd3
      convert hd using 1
      · funext t; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hpair : ∀ k : Fin 4,
        HasDerivAt (fun t : ℝ => star (Ψ (Function.update x μ t) k) *
            (B *ᵥ Φ (Function.update x μ t)) k)
          (star (deriv (fun t : ℝ => Ψ (Function.update x μ t)) (x μ) k) * (B *ᵥ Φ x) k +
            star (Ψ x k) * (B *ᵥ deriv (fun t : ℝ => Φ (Function.update x μ t)) (x μ)) k) (x μ) :=
      fun k => by
        have hm := (hstar k).mul (hBΦ k)
        rw [Function.update_eq_self] at hm
        exact hm
    have htot : HasDerivAt
        (fun t : ℝ =>
          ((star (Ψ (Function.update x μ t) 0) * (B *ᵥ Φ (Function.update x μ t)) 0 +
            star (Ψ (Function.update x μ t) 1) * (B *ᵥ Φ (Function.update x μ t)) 1) +
            star (Ψ (Function.update x μ t) 2) * (B *ᵥ Φ (Function.update x μ t)) 2) +
            star (Ψ (Function.update x μ t) 3) * (B *ᵥ Φ (Function.update x μ t)) 3)
        (((star (deriv (fun t : ℝ => Ψ (Function.update x μ t)) (x μ) 0) * (B *ᵥ Φ x) 0 +
            star (Ψ x 0) * (B *ᵥ deriv (fun t : ℝ => Φ (Function.update x μ t)) (x μ)) 0) +
          (star (deriv (fun t : ℝ => Ψ (Function.update x μ t)) (x μ) 1) * (B *ᵥ Φ x) 1 +
            star (Ψ x 1) * (B *ᵥ deriv (fun t : ℝ => Φ (Function.update x μ t)) (x μ)) 1)) +
          (star (deriv (fun t : ℝ => Ψ (Function.update x μ t)) (x μ) 2) * (B *ᵥ Φ x) 2 +
            star (Ψ x 2) * (B *ᵥ deriv (fun t : ℝ => Φ (Function.update x μ t)) (x μ)) 2) +
          (star (deriv (fun t : ℝ => Ψ (Function.update x μ t)) (x μ) 3) * (B *ᵥ Φ x) 3 +
            star (Ψ x 3) * (B *ᵥ deriv (fun t : ℝ => Φ (Function.update x μ t)) (x μ)) 3)) (x μ) :=
      (((hpair 0).add (hpair 1)).add (hpair 2)).add (hpair 3)
    rw [htot.deriv]; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  have hL : ∀ μ : Fin 4,
      diracEuclidInner (partialDeriv μ Ψ x) ((diracAdjointMat * weylGamma μ) *ᵥ Φ x) =
        -diracEuclidInner (weylGamma μ *ᵥ (partialDeriv μ Ψ x -
          (Complex.I * ↑(e * A μ x)) • Ψ x)) (diracAdjointMat *ᵥ Φ x) -
        (Complex.I * ↑(e * A μ x)) * diracFourCurrent (Ψ x) (Φ x) μ := by
    intro μ
    have h1 : diracEuclidInner (partialDeriv μ Ψ x) ((diracAdjointMat * weylGamma μ) *ᵥ Φ x) =
        -diracEuclidInner (diracAdjointMat *ᵥ (weylGamma μ *ᵥ partialDeriv μ Ψ x)) (Φ x) := by
      rw [diracEuclidInner_mulVec, hanti μ, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
      simp [diracEuclidInner]; ring
    have h2 : diracFourCurrent (Ψ x) (Φ x) μ =
        -diracEuclidInner (diracAdjointMat *ᵥ (weylGamma μ *ᵥ Ψ x)) (Φ x) := by
      unfold diracFourCurrent
      rw [diracEuclidInner_mulVec, hanti μ, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
      simp [diracEuclidInner]; ring
    have h3 : diracEuclidInner (weylGamma μ *ᵥ (partialDeriv μ Ψ x -
        (Complex.I * ↑(e * A μ x)) • Ψ x)) (diracAdjointMat *ᵥ Φ x) =
        diracEuclidInner (diracAdjointMat *ᵥ (weylGamma μ *ᵥ partialDeriv μ Ψ x)) (Φ x) +
        (Complex.I * ↑(e * A μ x)) * diracEuclidInner (diracAdjointMat *ᵥ (weylGamma μ *ᵥ Ψ x)) (Φ x) := by
      rw [diracEuclidInner_mulVec, hA_herm, Matrix.mulVec_sub, Matrix.mulVec_smul,
        Matrix.mulVec_sub, Matrix.mulVec_smul]
      simp [diracEuclidInner, Complex.star_def]; ring
    rw [h1, h2, h3]; ring
  have hR : ∀ μ : Fin 4,
      diracEuclidInner (Ψ x) ((diracAdjointMat * weylGamma μ) *ᵥ partialDeriv μ Φ x) =
        diracEuclidInner (Ψ x) (diracAdjointMat *ᵥ (weylGamma μ *ᵥ
          (partialDeriv μ Φ x - (Complex.I * ↑(e * A μ x)) • Φ x))) +
        (Complex.I * ↑(e * A μ x)) * diracFourCurrent (Ψ x) (Φ x) μ := by
    intro μ
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul,
      ← Matrix.mulVec_mulVec]
    simp [diracFourCurrent, diracEuclidInner]; ring
  simp_rw [hL, hR]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hsumL : (∑ μ : Fin 4, diracEuclidInner
      (weylGamma μ *ᵥ (partialDeriv μ Ψ x - (Complex.I * ↑(e * A μ x)) • Ψ x))
      (diracAdjointMat *ᵥ Φ x)) =
      diracEuclidInner ((-(↑m : ℂ)) • Ψ x) (diracAdjointMat *ᵥ Φ x) := by
    rw [← hΨ]
    simp [diracEuclidInner, Fin.sum_univ_four]; ring
  have hsumR : (∑ μ : Fin 4, diracEuclidInner (Ψ x)
      (diracAdjointMat *ᵥ (weylGamma μ *ᵥ
        (partialDeriv μ Φ x - (Complex.I * ↑(e * A μ x)) • Φ x)))) =
      diracEuclidInner (Ψ x) (diracAdjointMat *ᵥ ((-(↑m : ℂ)) • Φ x)) := by
    rw [← hΦ, Matrix.mulVec_sum]
    simp [diracEuclidInner, Fin.sum_univ_four]; ring
  rw [hsumL, hsumR, Matrix.mulVec_smul]
  simp [diracEuclidInner, Complex.star_def]; ring

/-! ## Section 4.6 (Addendum): Orbital Angular Momentum & Spacetime `SL(2,ℂ)` Covariance -/

/-- From the canonical chart commutators `[X^ν, P_μ] = i δ^ν_μ`, `[X^ν, X^λ] = 0`,
`[P_μ, P_ν] = 0` in any associative `ℂ`-algebra of operators, the orbital angular momentum
`L₃ = X¹ P₂ - X² P₁` obeys:
- `[L₃, X¹] = i X²`, `[L₃, X²] = -i X¹`, `[L₃, X³] = 0`
- `[L₃, P₁] = i P₂`, `[L₃, P₂] = -i P₁`, `[L₃, P₃] = 0`, `[L₃, P₀] = 0`. -/
theorem orbital_L3_commutators {A : Type*} [Ring A] [Algebra ℂ A]
    (X P : Fin 4 → A)
    (hXP : ∀ ν μ, X ν * P μ - P μ * X ν =
      if ν = μ then algebraMap ℂ A Complex.I else 0)
    (hXX : ∀ ν σ, X ν * X σ - X σ * X ν = 0)
    (hPP : ∀ μ ν, P μ * P ν - P ν * P μ = 0) :
    let L₃ := X 1 * P 2 - X 2 * P 1
    (L₃ * X 1 - X 1 * L₃ = Complex.I • X 2) ∧
    (L₃ * X 2 - X 2 * L₃ = (-Complex.I) • X 1) ∧
    (L₃ * X 3 - X 3 * L₃ = 0) ∧
    (L₃ * P 1 - P 1 * L₃ = Complex.I • P 2) ∧
    (L₃ * P 2 - P 2 * L₃ = (-Complex.I) • P 1) ∧
    (L₃ * P 3 - P 3 * L₃ = 0) ∧
    (L₃ * P 0 - P 0 * L₃ = 0) := by
  dsimp only
  have hcmX : ∀ a b, X a * X b = X b * X a := fun a b => sub_eq_zero.mp (hXX a b)
  have hcmP : ∀ a b, P a * P b = P b * P a := fun a b => sub_eq_zero.mp (hPP a b)
  have hcmXP_ne : ∀ a b, a ≠ b → X a * P b = P b * X a := fun a b h => by
    have := hXP a b; rw [ite_eq_right h] at this; exact sub_eq_zero.mp this
  have hcmXP_eq : ∀ a, P a * X a = X a * P a - algebraMap ℂ A Complex.I := fun a => by
    have := hXP a a; rw [ite_eq_left rfl] at this
    calc P a * X a = X a * P a - (X a * P a - P a * X a) := by abel
      _ = X a * P a - algebraMap ℂ A Complex.I := by rw [this]
  have hPX_eq : ∀ a, X a * P a = P a * X a + algebraMap ℂ A Complex.I := fun a => by
    have := hXP a a; rw [ite_eq_left rfl] at this
    calc X a * P a = (X a * P a - P a * X a) + P a * X a := by abel
      _ = P a * X a + algebraMap ℂ A Complex.I := by rw [this, add_comm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- [L₃, X¹] = i X²
    calc (X 1 * P 2 - X 2 * P 1) * X 1 - X 1 * (X 1 * P 2 - X 2 * P 1)
        = X 1 * (P 2 * X 1) - X 2 * (P 1 * X 1) - (X 1 * X 1) * P 2 + (X 1 * X 2) * P 1 := by
          noncomm_ring
      _ = X 1 * (X 1 * P 2) - X 2 * (X 1 * P 1 - algebraMap ℂ A Complex.I)
            - (X 1 * X 1) * P 2 + (X 2 * X 1) * P 1 := by
          rw [← hcmXP_ne 1 2 (by decide), hcmXP_eq 1, hcmX 1 2]
      _ = X 2 * algebraMap ℂ A Complex.I := by noncomm_ring
      _ = Complex.I • X 2 := by rw [← Algebra.commutes, Algebra.smul_def]
  · -- [L₃, X²] = -i X¹
    calc (X 1 * P 2 - X 2 * P 1) * X 2 - X 2 * (X 1 * P 2 - X 2 * P 1)
        = X 1 * (P 2 * X 2) - X 2 * (P 1 * X 2) - (X 2 * X 1) * P 2 + (X 2 * X 2) * P 1 := by
          noncomm_ring
      _ = X 1 * (X 2 * P 2 - algebraMap ℂ A Complex.I) - X 2 * (X 2 * P 1)
            - (X 1 * X 2) * P 2 + (X 2 * X 2) * P 1 := by
          rw [hcmXP_eq 2, ← hcmXP_ne 2 1 (by decide), hcmX 2 1]
      _ = -(X 1 * algebraMap ℂ A Complex.I) := by noncomm_ring
      _ = (-Complex.I) • X 1 := by rw [← Algebra.commutes, neg_smul, Algebra.smul_def]
  · -- [L₃, X³] = 0
    calc (X 1 * P 2 - X 2 * P 1) * X 3 - X 3 * (X 1 * P 2 - X 2 * P 1)
        = X 1 * (P 2 * X 3) - X 2 * (P 1 * X 3) - (X 3 * X 1) * P 2 + (X 3 * X 2) * P 1 := by
          noncomm_ring
      _ = X 1 * (X 3 * P 2) - X 2 * (X 3 * P 1) - (X 1 * X 3) * P 2 + (X 2 * X 3) * P 1 := by
          rw [← hcmXP_ne 3 2 (by decide), ← hcmXP_ne 3 1 (by decide), hcmX 3 1, hcmX 3 2]
      _ = 0 := by noncomm_ring
  · -- [L₃, P₁] = i P₂
    calc (X 1 * P 2 - X 2 * P 1) * P 1 - P 1 * (X 1 * P 2 - X 2 * P 1)
        = X 1 * (P 2 * P 1) - X 2 * (P 1 * P 1) - (P 1 * X 1) * P 2 + (P 1 * X 2) * P 1 := by
          noncomm_ring
      _ = X 1 * (P 1 * P 2) - X 2 * (P 1 * P 1)
            - (X 1 * P 1 - algebraMap ℂ A Complex.I) * P 2 + (X 2 * P 1) * P 1 := by
          rw [hcmP 2 1, hcmXP_eq 1, ← hcmXP_ne 2 1 (by decide)]
      _ = algebraMap ℂ A Complex.I * P 2 := by noncomm_ring
      _ = Complex.I • P 2 := by rw [Algebra.smul_def]
  · -- [L₃, P₂] = -i P₁
    calc (X 1 * P 2 - X 2 * P 1) * P 2 - P 2 * (X 1 * P 2 - X 2 * P 1)
        = X 1 * (P 2 * P 2) - X 2 * (P 1 * P 2) - (P 2 * X 1) * P 2 + (P 2 * X 2) * P 1 := by
          noncomm_ring
      _ = X 1 * (P 2 * P 2) - X 2 * (P 2 * P 1)
            - (X 1 * P 2) * P 2 + (X 2 * P 2 - algebraMap ℂ A Complex.I) * P 1 := by
          rw [hcmP 1 2, ← hcmXP_ne 1 2 (by decide), hcmXP_eq 2]
      _ = -(algebraMap ℂ A Complex.I * P 1) := by noncomm_ring
      _ = (-Complex.I) • P 1 := by rw [neg_smul, Algebra.smul_def]
  · -- [L₃, P₃] = 0
    calc (X 1 * P 2 - X 2 * P 1) * P 3 - P 3 * (X 1 * P 2 - X 2 * P 1)
        = X 1 * (P 2 * P 3) - X 2 * (P 1 * P 3) - (P 3 * X 1) * P 2 + (P 3 * X 2) * P 1 := by
          noncomm_ring
      _ = X 1 * (P 3 * P 2) - X 2 * (P 3 * P 1) - (X 1 * P 3) * P 2 + (X 2 * P 3) * P 1 := by
          rw [hcmP 2 3, hcmP 1 3, ← hcmXP_ne 1 3 (by decide), ← hcmXP_ne 2 3 (by decide)]
      _ = 0 := by noncomm_ring
  · -- [L₃, P₀] = 0
    calc (X 1 * P 2 - X 2 * P 1) * P 0 - P 0 * (X 1 * P 2 - X 2 * P 1)
        = X 1 * (P 2 * P 0) - X 2 * (P 1 * P 0) - (P 0 * X 1) * P 2 + (P 0 * X 2) * P 1 := by
          noncomm_ring
      _ = X 1 * (P 0 * P 2) - X 2 * (P 0 * P 1) - (X 1 * P 0) * P 2 + (X 2 * P 0) * P 1 := by
          rw [hcmP 2 0, hcmP 1 0, ← hcmXP_ne 1 0 (by decide), ← hcmXP_ne 2 0 (by decide)]
      _ = 0 := by noncomm_ring

/-- Matrix entries `Λ(M)` of the real linear Lorentz transformation `lorentzAction M : ℝ⁴ → ℝ⁴`. -/
noncomputable def lorentzMatrix (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ α => lorentzAction M (Pi.single α (1 : ℝ)) μ

private lemma lorentzAction_add (M : Matrix (Fin 2) (Fin 2) ℂ) (p q : Fin 4 → ℝ) :
    lorentzAction M (p + q) = lorentzAction M p + lorentzAction M q := by
  have hmom : momHat (p 0 + q 0) (p 1 + q 1) (p 2 + q 2) (p 3 + q 3) =
      momHat (p 0) (p 1) (p 2) (p 3) + momHat (q 0) (q 1) (q 2) (q 3) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [momHat] <;> ring
  have hH : M * momHat ((p + q) 0) ((p + q) 1) ((p + q) 2) ((p + q) 3) * Mᴴ =
      M * momHat (p 0) (p 1) (p 2) (p 3) * Mᴴ + M * momHat (q 0) (q 1) (q 2) (q 3) * Mᴴ := by
    simp only [Pi.add_apply, hmom, Matrix.mul_add, Matrix.add_mul]
  unfold lorentzAction
  rw [hH]
  set A := M * momHat (p 0) (p 1) (p 2) (p 3) * Mᴴ
  set B := M * momHat (q 0) (q 1) (q 2) (q 3) * Mᴴ
  ext μ
  match μ with
  | 0 =>
    change (((A + B) 0 0 + (A + B) 1 1) / 2).re = ((A 0 0 + A 1 1) / 2).re + ((B 0 0 + B 1 1) / 2).re
    rw [← Complex.add_re]; apply congrArg Complex.re; simp only [Matrix.add_apply]; ring
  | 1 =>
    change (((A + B) 0 1 + (A + B) 1 0) / 2).re = ((A 0 1 + A 1 0) / 2).re + ((B 0 1 + B 1 0) / 2).re
    rw [← Complex.add_re]; apply congrArg Complex.re; simp only [Matrix.add_apply]; ring
  | 2 =>
    change (((A + B) 1 0 - (A + B) 0 1) / (2 * Complex.I)).re =
      ((A 1 0 - A 0 1) / (2 * Complex.I)).re + ((B 1 0 - B 0 1) / (2 * Complex.I)).re
    rw [← Complex.add_re]; apply congrArg Complex.re; simp only [Matrix.add_apply]; ring
  | 3 =>
    change (((A + B) 0 0 - (A + B) 1 1) / 2).re = ((A 0 0 - A 1 1) / 2).re + ((B 0 0 - B 1 1) / 2).re
    rw [← Complex.add_re]; apply congrArg Complex.re; simp only [Matrix.add_apply]; ring

private lemma lorentzAction_smul (M : Matrix (Fin 2) (Fin 2) ℂ) (c : ℝ) (p : Fin 4 → ℝ) :
    lorentzAction M (c • p) = c • lorentzAction M p := by
  have hmom : momHat (c * p 0) (c * p 1) (c * p 2) (c * p 3) =
      (↑c : ℂ) • momHat (p 0) (p 1) (p 2) (p 3) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [momHat] <;> ring
  have hH : M * momHat ((c • p) 0) ((c • p) 1) ((c • p) 2) ((c • p) 3) * Mᴴ =
      (↑c : ℂ) • (M * momHat (p 0) (p 1) (p 2) (p 3) * Mᴴ) := by
    simp only [Pi.smul_apply, smul_eq_mul, hmom, Matrix.mul_smul, Matrix.smul_mul]
  have hre : ∀ z : ℂ, ((↑c : ℂ) * z).re = c * z.re := fun z => by simp [Complex.mul_re]
  unfold lorentzAction
  rw [hH]
  set A := M * momHat (p 0) (p 1) (p 2) (p 3) * Mᴴ
  ext μ
  match μ with
  | 0 =>
    change ((((↑c : ℂ) • A) 0 0 + ((↑c : ℂ) • A) 1 1) / 2).re = c * ((A 0 0 + A 1 1) / 2).re
    rw [← hre]; apply congrArg Complex.re; simp only [Matrix.smul_apply, smul_eq_mul]; ring
  | 1 =>
    change ((((↑c : ℂ) • A) 0 1 + ((↑c : ℂ) • A) 1 0) / 2).re = c * ((A 0 1 + A 1 0) / 2).re
    rw [← hre]; apply congrArg Complex.re; simp only [Matrix.smul_apply, smul_eq_mul]; ring
  | 2 =>
    change ((((↑c : ℂ) • A) 1 0 - ((↑c : ℂ) • A) 0 1) / (2 * Complex.I)).re =
      c * ((A 1 0 - A 0 1) / (2 * Complex.I)).re
    rw [← hre]; apply congrArg Complex.re; simp only [Matrix.smul_apply, smul_eq_mul]; ring
  | 3 =>
    change ((((↑c : ℂ) • A) 0 0 - ((↑c : ℂ) • A) 1 1) / 2).re = c * ((A 0 0 - A 1 1) / 2).re
    rw [← hre]; apply congrArg Complex.re; simp only [Matrix.smul_apply, smul_eq_mul]; ring

/-- Linearity of `lorentzAction M`: `lorentzAction M p = lorentzMatrix M *ᵥ p`. -/
lemma lorentzAction_eq_mulVec (M : Matrix (Fin 2) (Fin 2) ℂ) (p : Fin 4 → ℝ) :
    lorentzAction M p = lorentzMatrix M *ᵥ p := by
  have hp : p = p 0 • Pi.single (0 : Fin 4) (1 : ℝ) + p 1 • Pi.single 1 1 +
      p 2 • Pi.single 2 1 + p 3 • Pi.single 3 1 := by
    ext μ; fin_cases μ <;> simp [Pi.single_apply]
  conv_lhs => rw [hp]
  simp only [lorentzAction_add, lorentzAction_smul]
  ext μ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    lorentzMatrix, Matrix.of_apply, Fin.sum_univ_four]
  ring

/-- Spacetime `SL(2,ℂ)` plane-wave covariance (Section 4.6):
Under `Ψ'(x) = S(M) Ψ(Λ(M)ᵀ x)`, the plane wave `e^{i p_μ x^μ} w` transforms into
the plane wave `e^{i (Λ(M)p)_μ x^μ} (S(M) w)` of boosted momentum `Λ(M)p` and amplitude `S(M)w`,
which solves the free spacetime Dirac equation `γ^μ ∂_μ Ψ' = -m Ψ'` whenever `w` solves
`γ(p) w = i m w`. -/
theorem spacetime_dirac_sl2c_planeWave_covariance (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : M.det = 1) (p : Fin 4 → ℝ) (m : ℝ) (w : Fin 4 → ℂ)
    (hw : weylSlash (p 0) (p 1) (p 2) (p 3) *ᵥ w = (Complex.I * ↑m) • w) :
    (∀ x : Fin 4 → ℝ,
      spinorRep M *ᵥ planeWave p w ((lorentzMatrix M)ᵀ *ᵥ x) =
        planeWave (lorentzAction M p) (spinorRep M *ᵥ w) x) ∧
    (∀ x : Fin 4 → ℝ,
      ∑ μ : Fin 4, weylGamma μ *ᵥ
        partialDeriv μ (fun y => spinorRep M *ᵥ planeWave p w ((lorentzMatrix M)ᵀ *ᵥ y)) x =
      (-(↑m : ℂ)) • (spinorRep M *ᵥ planeWave p w ((lorentzMatrix M)ᵀ *ᵥ x))) := by
  have hpw : ∀ x : Fin 4 → ℝ,
      spinorRep M *ᵥ planeWave p w ((lorentzMatrix M)ᵀ *ᵥ x) =
        planeWave (lorentzAction M p) (spinorRep M *ᵥ w) x := by
    intro x
    have hdot : ∑ μ : Fin 4, p μ * ((lorentzMatrix M)ᵀ *ᵥ x) μ =
        ∑ μ : Fin 4, lorentzAction M p μ * x μ := by
      rw [lorentzAction_eq_mulVec]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_four]
      ring
    unfold planeWave
    rw [Matrix.mulVec_smul, hdot]
  refine ⟨hpw, ?_⟩
  have hcov : weylSlash (lorentzAction M p 0) (lorentzAction M p 1)
      (lorentzAction M p 2) (lorentzAction M p 3) *ᵥ (spinorRep M *ᵥ w) =
      (Complex.I * ↑m) • (spinorRep M *ᵥ w) := by
    have hc := (sl2_dirac_covariance hM p).2.1
    rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul]
  intro x
  have hfun : (fun y => spinorRep M *ᵥ planeWave p w ((lorentzMatrix M)ᵀ *ᵥ y)) =
      planeWave (lorentzAction M p) (spinorRep M *ᵥ w) := funext hpw
  rw [hfun, hpw x]
  exact (planeWave_dirac_iff (lorentzAction M p) (spinorRep M *ᵥ w) m x).mpr hcov

end DoubleSpacetimeTheory
