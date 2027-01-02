import DoubleSpacetimeTheory.Quantum.Dirac
import DoubleSpacetimeTheory.Gravity.TorsionStar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Dynamical coupling of spatially varying `Ω(x) = cos β(x)` to the Dirac field:
# exact symmetries, spin-orbit precession, topological area-law surface modes,
# unitary barrier scattering, and signed-time Bogoliubov pair creation

This module develops and formally verifies the dynamical coupling between a spatially
(and temporally) varying signed gravitational frame-angle factor `Ω(t, x) = cos β(t, x)`
and the four-component Dirac field `Φ(t, x)` on the flat usual chart `ℝ³`:

  `(-i ∂_t) Φ = H_Ω Φ`,    `H_Ω = Ω (α · P) Ω + m Ω β_D`
                            `= (1/2) {Ω², α · P} + m Ω β_D`,

where `α^k = γ⁰ γ^k = diag(σ_k, -σ_k)` (`k = 1, 2, 3`), `β_D = -i γ⁰`, and `P_k = -i ∂_k`.
-/

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

open Complex Matrix Real

namespace DoubleSpacetimeTheory

/-! ### 1. Signed-time Dirac matrices `α^k`, `β_D`, spin `Σ_l`, and internal symmetry triad -/

/-- The three Hermitian Dirac velocity matrices `α^k = γ⁰ γ^k = diag(σ_k, -σ_k)` (`k = 1, 2, 3`)
in the Weyl representation. -/
def diracAlpha : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => !![0, 1, 0, 0;
            1, 0, 0, 0;
            0, 0, 0, -1;
            0, 0, -1, 0]
  | 1 => !![0, -Complex.I, 0, 0;
            Complex.I, 0, 0, 0;
            0, 0, 0, Complex.I;
            0, 0, -Complex.I, 0]
  | 2 => !![1, 0, 0, 0;
            0, -1, 0, 0;
            0, 0, -1, 0;
            0, 0, 0, 1]

/-- The three Hermitian dual-sector spin matrices `Σ_l = diag(σ_l, σ_l)` on `ℂ⁴`. -/
def diracSigma : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => !![0, 1, 0, 0;
            1, 0, 0, 0;
            0, 0, 0, 1;
            0, 0, 1, 0]
  | 1 => !![0, -Complex.I, 0, 0;
            Complex.I, 0, 0, 0;
            0, 0, 0, -Complex.I;
            0, 0, Complex.I, 0]
  | 2 => !![1, 0, 0, 0;
            0, -1, 0, 0;
            0, 0, 1, 0;
            0, 0, 0, -1]

/-- Gaussian-integer lifts of `diracAlpha` and `diracSigma` for fast kernel `decide`. -/
def diracAlphaG : Fin 3 → Mat4G
  | 0 => Matrix.of fun i j => match i, j with
      | 0, 1 => 1 | 1, 0 => 1 | 2, 3 => -1 | 3, 2 => -1 | _, _ => 0
  | 1 => Matrix.of fun i j => match i, j with
      | 0, 1 => -GInt.I | 1, 0 => GInt.I | 2, 3 => GInt.I | 3, 2 => -GInt.I | _, _ => 0
  | 2 => Matrix.of fun i j => match i, j with
      | 0, 0 => 1 | 1, 1 => -1 | 2, 2 => -1 | 3, 3 => 1 | _, _ => 0

def diracSigmaG : Fin 3 → Mat4G
  | 0 => Matrix.of fun i j => match i, j with
      | 0, 1 => 1 | 1, 0 => 1 | 2, 3 => 1 | 3, 2 => 1 | _, _ => 0
  | 1 => Matrix.of fun i j => match i, j with
      | 0, 1 => -GInt.I | 1, 0 => GInt.I | 2, 3 => -GInt.I | 3, 2 => GInt.I | _, _ => 0
  | 2 => Matrix.of fun i j => match i, j with
      | 0, 0 => 1 | 1, 1 => -1 | 2, 2 => 1 | 3, 3 => -1 | _, _ => 0

lemma diracAlpha_eq_castG4 (k : Fin 3) : diracAlpha k = castG4 (diracAlphaG k) := by
  fin_cases k <;> gmat4_lift

lemma diracSigma_eq_castG4 (k : Fin 3) : diracSigma k = castG4 (diracSigmaG k) := by
  fin_cases k <;> gmat4_lift

/-- Fast `Finset`-free kernel `rfl` tactic for constant 4×4 Dirac/Pauli/Weyl matrix identities. -/
macro "dirac_grav_gmat_decide" : tactic =>
  `(tactic| (
    simp only [diracAlpha_eq_castG4, diracSigma_eq_castG4,
      weylGamma_eq_castG4, weylGamma5_eq_castG4, diracAdjointMat_eq_castG4,
      weylOmega_eq_castG4,
      zero_eq_castG4, one_eq_castG4, castG4_neg, castG4_add, castG4_sub, castG4_mul,
      castG4_conjTranspose, castG4_smul_I, castG4_smul_neg_I, castG4_smul_neg_one,
      castG4_smul_one, castG4_smul_two, castG4_smul_zero]
    exact castG4_eq_of_eq4G rfl))

/-- Spatial coordinate index `k : Fin 3 ↦ (k + 1) : Fin 4`. -/
def spatialIdx (k : Fin 3) : Fin 4 := k.succ

lemma diracAlpha_eq_gamma (k : Fin 3) :
    diracAlpha k = weylGamma 0 * weylGamma (spatialIdx k) := by
  fin_cases k <;> (simp only [spatialIdx]; dirac_grav_gmat_decide)

lemma diracAlpha_hermitian (k : Fin 3) : (diracAlpha k)ᴴ = diracAlpha k := by
  fin_cases k <;> dirac_grav_gmat_decide

lemma diracBeta_hermitian_sq :
    diracAdjointMatᴴ = diracAdjointMat ∧ diracAdjointMat * diracAdjointMat = 1 :=
  ⟨by dirac_grav_gmat_decide, by dirac_grav_gmat_decide⟩

private lemma diracAlpha_sq (k : Fin 3) :
    diracAlpha k * diracAlpha k = (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  fin_cases k <;> dirac_grav_gmat_decide

private lemma diracAlpha_anticomm_lt {j k : Fin 3} (h : j < k) :
    diracAlpha j * diracAlpha k + diracAlpha k * diracAlpha j = 0 := by
  fin_cases j <;> fin_cases k <;> simp at h <;> dirac_grav_gmat_decide

lemma diracAlpha_anticomm (j k : Fin 3) :
    diracAlpha j * diracAlpha k + diracAlpha k * diracAlpha j =
      (if j = k then (2 : ℂ) else 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · rw [diracAlpha_anticomm_lt hlt]; simp [ne_of_lt hlt]
  · rw [diracAlpha_sq j]; simp [two_smul]
  · rw [add_comm, diracAlpha_anticomm_lt hgt]; simp [ne_of_gt hgt]

lemma diracAlpha_beta_anticomm (k : Fin 3) :
    diracAlpha k * diracAdjointMat + diracAdjointMat * diracAlpha k = 0 := by
  fin_cases k <;> dirac_grav_gmat_decide

lemma diracAlpha_beta_eq_neg_gamma (k : Fin 3) :
    (-Complex.I) • (diracAlpha k * diracAdjointMat) = -weylGamma (spatialIdx k) := by
  fin_cases k <;> (simp only [spatialIdx]; dirac_grav_gmat_decide)

lemma diracAlpha_mul_sigma :
    diracAlpha 0 * diracAlpha 1 = Complex.I • diracSigma 2 ∧
    diracAlpha 1 * diracAlpha 2 = Complex.I • diracSigma 0 ∧
    diracAlpha 2 * diracAlpha 0 = Complex.I • diracSigma 1 :=
  ⟨by dirac_grav_gmat_decide, by dirac_grav_gmat_decide, by dirac_grav_gmat_decide⟩

lemma weylOmega_diracAlpha_beta :
    (∀ k : Fin 3, weylOmega * diracAlpha k = diracAlpha k * weylOmega) ∧
    weylOmega * diracAdjointMat = -(diracAdjointMat * weylOmega) :=
  ⟨fun k => by fin_cases k <;> dirac_grav_gmat_decide, by dirac_grav_gmat_decide⟩

/-- Combined algebraic identities for `α^k = γ⁰ γ^k`, `β_D = -i γ⁰`, `Σ_l`, and `ω = i γ⁵`. -/
theorem diracAlpha_beta_algebra :
    (∀ k : Fin 3, diracAlpha k = weylGamma 0 * weylGamma (spatialIdx k)) ∧
    (∀ k : Fin 3, (diracAlpha k)ᴴ = diracAlpha k) ∧
    (diracAdjointMatᴴ = diracAdjointMat ∧ diracAdjointMat * diracAdjointMat = 1) ∧
    (∀ j k : Fin 3,
      diracAlpha j * diracAlpha k + diracAlpha k * diracAlpha j =
        (if j = k then (2 : ℂ) else 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ∧
    (∀ k : Fin 3, diracAlpha k * diracAdjointMat + diracAdjointMat * diracAlpha k = 0) ∧
    (∀ k : Fin 3, (-Complex.I) • (diracAlpha k * diracAdjointMat) = -weylGamma (spatialIdx k)) ∧
    (diracAlpha 0 * diracAlpha 1 = Complex.I • diracSigma 2 ∧
     diracAlpha 1 * diracAlpha 2 = Complex.I • diracSigma 0 ∧
     diracAlpha 2 * diracAlpha 0 = Complex.I • diracSigma 1) ∧
    (∀ k : Fin 3, weylOmega * diracAlpha k = diracAlpha k * weylOmega) ∧
    (weylOmega * diracAdjointMat = -(diracAdjointMat * weylOmega)) :=
  ⟨diracAlpha_eq_gamma, diracAlpha_hermitian, diracBeta_hermitian_sq, diracAlpha_anticomm,
   diracAlpha_beta_anticomm, diracAlpha_beta_eq_neg_gamma, diracAlpha_mul_sigma,
   weylOmega_diracAlpha_beta.1, weylOmega_diracAlpha_beta.2⟩

/-- The flat-chart signed-time Dirac Hamiltonian with minimal EM coupling:
`H_{Ω,A} Φ(x) = ∑_{k=1}^3 Ω(x) α^k (-i ∂_k (Ω Φ) - e A_k Ω Φ)(x) + m Ω(x) β_D Φ(x) + e A_0(x) Φ(x)`.
Note that `Ω⁻¹` never appears anywhere in `H_{Ω,A}`. -/
noncomputable def signedDiracHamEM (m e : ℝ) (Ω : (Fin 4 → ℝ) → ℝ)
    (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (Φ : (Fin 4 → ℝ) → (Fin 4 → ℂ)) (x : Fin 4 → ℝ) :
    Fin 4 → ℂ :=
  (∑ k : Fin 3,
    (↑(Ω x) : ℂ) • (diracAlpha k *ᵥ
      ((-Complex.I) • partialDeriv (spatialIdx k) (fun y => (↑(Ω y) : ℂ) • Φ y) x -
       (↑(e * A (spatialIdx k) x * Ω x) : ℂ) • Φ x))) +
  (↑(m * Ω x) : ℂ) • (diracAdjointMat *ᵥ Φ x) +
  (↑(e * A 0 x) : ℂ) • Φ x

/-- Pure gravitational signed-time Dirac Hamiltonian (`e = 0`). -/
noncomputable def signedDiracHam (m : ℝ) (Ω : (Fin 4 → ℝ) → ℝ)
    (Φ : (Fin 4 → ℝ) → (Fin 4 → ℂ)) (x : Fin 4 → ℝ) : Fin 4 → ℂ :=
  signedDiracHamEM m 0 Ω (fun _ _ => 0) Φ x

private lemma hasDerivAt_fin4' {f : ℝ → Fin 4 → ℂ} {f' : Fin 4 → ℂ} {t : ℝ}
    (h : ∀ k : Fin 4, HasDerivAt (fun s => f s k) (f' k) t) : HasDerivAt f f' t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  exact hasFDerivAt_pi.mpr fun k => (h k).hasFDerivAt

private lemma hasDerivAt_mulVec_const (M : Matrix (Fin 4) (Fin 4) ℂ)
    (f : ℝ → Fin 4 → ℂ) (f' : Fin 4 → ℂ) (t : ℝ)
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => M *ᵥ f s) (M *ᵥ f') t := by
  have hcomp : ∀ k : Fin 4, HasDerivAt (fun s => f s k) (f' k) t := fun k =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) k).hasFDerivAt.comp_hasDerivAt t hf
  apply hasDerivAt_fin4'
  intro i
  have hd0 := (hcomp 0).const_mul (M i 0)
  have hd1 := (hcomp 1).const_mul (M i 1)
  have hd2 := (hcomp 2).const_mul (M i 2)
  have hd3 := (hcomp 3).const_mul (M i 3)
  have hsum := ((hd0.add hd1).add hd2).add hd3
  convert hsum using 1
  · funext s; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma partialDeriv_mulVec_const (M : Matrix (Fin 4) (Fin 4) ℂ)
    (μ : Fin 4) (f : (Fin 4 → ℝ) → (Fin 4 → ℂ)) (x : Fin 4 → ℝ)
    (hf : DifferentiableAt ℝ (fun t : ℝ => f (Function.update x μ t)) (x μ)) :
    partialDeriv μ (fun y => M *ᵥ f y) x = M *ᵥ partialDeriv μ f x :=
  (hasDerivAt_mulVec_const M _ _ (x μ) hf.hasDerivAt).deriv

private lemma hasDerivAt_real_smul_vec (s : ℝ → ℝ) (s' : ℝ) (f : ℝ → Fin 4 → ℂ) (f' : Fin 4 → ℂ) (t : ℝ)
    (hs : HasDerivAt s s' t) (hf : HasDerivAt f f' t) :
    HasDerivAt (fun r => (↑(s r) : ℂ) • f r) ((↑s' : ℂ) • f t + (↑(s t) : ℂ) • f') t := by
  have hsC : HasDerivAt (fun r => (↑(s r) : ℂ)) (↑s') t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hs
  have hcomp : ∀ k : Fin 4, HasDerivAt (fun r => f r k) (f' k) t := fun k =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) k).hasFDerivAt.comp_hasDerivAt t hf
  apply hasDerivAt_fin4'
  intro k
  exact hsC.mul (hcomp k)

private lemma partialDeriv_smul_real (s : (Fin 4 → ℝ) → ℝ) (f : (Fin 4 → ℝ) → (Fin 4 → ℂ))
    (μ : Fin 4) (x : Fin 4 → ℝ)
    (hs : DifferentiableAt ℝ (fun t : ℝ => s (Function.update x μ t)) (x μ))
    (hf : DifferentiableAt ℝ (fun t : ℝ => f (Function.update x μ t)) (x μ)) :
    partialDeriv μ (fun y => (↑(s y) : ℂ) • f y) x =
      (↑(partialDeriv μ s x) : ℂ) • f x + (↑(s x) : ℂ) • partialDeriv μ f x := by
  unfold partialDeriv
  have h := hasDerivAt_real_smul_vec _ _ _ _ (x μ) hs.hasDerivAt hf.hasDerivAt
  rw [Function.update_eq_self] at h
  exact h.deriv

private lemma partialDeriv_neg_smul (Ω : (Fin 4 → ℝ) → ℝ) (Φ : (Fin 4 → ℝ) → (Fin 4 → ℂ))
    (μ : Fin 4) (x : Fin 4 → ℝ)
    (hΩ : DifferentiableAt ℝ (fun t : ℝ => Ω (Function.update x μ t)) (x μ))
    (hΦ : DifferentiableAt ℝ (fun t : ℝ => Φ (Function.update x μ t)) (x μ)) :
    partialDeriv μ (fun y => (↑(-Ω y) : ℂ) • Φ y) x =
      -(partialDeriv μ (fun y => (↑(Ω y) : ℂ) • Φ y) x) := by
  have h1 := partialDeriv_smul_real (fun y => -Ω y) Φ μ x hΩ.neg hΦ
  have h2 := partialDeriv_smul_real Ω Φ μ x hΩ hΦ
  have hd : partialDeriv μ (fun y => -Ω y) x = -partialDeriv μ Ω x := by
    unfold partialDeriv
    exact (hΩ.hasDerivAt.neg).deriv
  rw [h1, h2, hd]
  ext k; simp; ring

/-- **Exact Dual-Map Time-Inversion Intertwining Theorem**:
For every real mass `m`, real charge `e`, differentiable signed gravitational field `Ω(x)`,
electromagnetic potential `A_μ(x)`, and differentiable spinor field `Φ(x)`, applying the
internal `Cl(3,1)` pseudoscalar dual map `ω = i γ⁵` intertwines `H_{Ω, A}` with `H_{-Ω, A}`:

  `ω (H_{Ω, A} Φ)(x) = H_{-Ω, A} (ω Φ)(x)`.

Reversing the sign of gravitational proper time (`Ω ↦ -Ω`) across a time-reversal barrier is
unitarily equivalent to the internal biquaternion dual automorphism `X ↦ X i`. -/
theorem signedDiracHam_dual_intertwining (m e : ℝ) (Ω : (Fin 4 → ℝ) → ℝ)
    (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (Φ : (Fin 4 → ℝ) → (Fin 4 → ℂ)) (x : Fin 4 → ℝ)
    (hΩ : ∀ k : Fin 3, DifferentiableAt ℝ (fun t : ℝ => Ω (Function.update x (spatialIdx k) t)) (x (spatialIdx k)))
    (hΦ : ∀ k : Fin 3, DifferentiableAt ℝ (fun t : ℝ => Φ (Function.update x (spatialIdx k) t)) (x (spatialIdx k))) :
    weylOmega *ᵥ signedDiracHamEM m e Ω A Φ x =
      signedDiracHamEM m e (fun y => -Ω y) A (fun y => weylOmega *ᵥ Φ y) x := by
  have hωα := weylOmega_diracAlpha_beta.1
  have hωβ := weylOmega_diracAlpha_beta.2
  unfold signedDiracHamEM
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sum]
  have hterm : ∀ k : Fin 3,
      (↑(Ω x) : ℂ) • (weylOmega *ᵥ (diracAlpha k *ᵥ
        ((-Complex.I) • partialDeriv (spatialIdx k) (fun y => (↑(Ω y) : ℂ) • Φ y) x -
          (↑(e * A (spatialIdx k) x * Ω x) : ℂ) • Φ x))) =
      (↑(-Ω x) : ℂ) • (diracAlpha k *ᵥ
        ((-Complex.I) • partialDeriv (spatialIdx k)
            (fun y => (↑(-Ω y) : ℂ) • (weylOmega *ᵥ Φ y)) x -
          (↑(e * A (spatialIdx k) x * -Ω x) : ℂ) • (weylOmega *ᵥ Φ x))) := by
    intro k
    have hΩΦ : DifferentiableAt ℝ
        (fun t : ℝ => (↑(Ω (Function.update x (spatialIdx k) t)) : ℂ) • Φ (Function.update x (spatialIdx k) t))
        (x (spatialIdx k)) :=
      (hasDerivAt_real_smul_vec _ _ _ _ (x (spatialIdx k)) (hΩ k).hasDerivAt (hΦ k).hasDerivAt).differentiableAt
    have hωΦ : DifferentiableAt ℝ (fun t : ℝ => weylOmega *ᵥ Φ (Function.update x (spatialIdx k) t))
        (x (spatialIdx k)) :=
      (hasDerivAt_mulVec_const weylOmega _ _ (x (spatialIdx k)) (hΦ k).hasDerivAt).differentiableAt
    have hnegd : partialDeriv (spatialIdx k) (fun y => (↑(-Ω y) : ℂ) • (weylOmega *ᵥ Φ y)) x =
        -(weylOmega *ᵥ partialDeriv (spatialIdx k) (fun y => (↑(Ω y) : ℂ) • Φ y) x) := by
      rw [partialDeriv_neg_smul Ω (fun y => weylOmega *ᵥ Φ y) (spatialIdx k) x (hΩ k) hωΦ]
      have heq : (fun y => (↑(Ω y) : ℂ) • (weylOmega *ᵥ Φ y)) =
          (fun y => weylOmega *ᵥ ((↑(Ω y) : ℂ) • Φ y)) := by
        funext y; rw [Matrix.mulVec_smul]
      rw [heq, partialDeriv_mulVec_const weylOmega (spatialIdx k) (fun y => (↑(Ω y) : ℂ) • Φ y) x hΩΦ]
    rw [hnegd, Matrix.mulVec_mulVec, hωα k, ← Matrix.mulVec_mulVec]
    simp only [smul_neg, Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_smul]
    ext i; simp; ring
  have hmass : (↑(m * Ω x) : ℂ) • (weylOmega *ᵥ (diracAdjointMat *ᵥ Φ x)) =
      (↑(m * -Ω x) : ℂ) • (diracAdjointMat *ᵥ (weylOmega *ᵥ Φ x)) := by
    rw [Matrix.mulVec_mulVec, hωβ, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
    ext i; simp
  simp_rw [hterm]
  rw [hmass]

private lemma hasDerivAt_chargeConjVec (f : ℝ → Fin 4 → ℂ) (f' : Fin 4 → ℂ) (t : ℝ)
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => diracChargeConjVec (f s)) (diracChargeConjVec f') t := by
  have hcomp : ∀ k : Fin 4, HasDerivAt (fun s => f s k) (f' k) t := fun k =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) k).hasFDerivAt.comp_hasDerivAt t hf
  have hstar : ∀ k : Fin 4, HasDerivAt (fun s => star (f s k)) (star (f' k)) t := fun k =>
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hcomp k)
  apply hasDerivAt_fin4'
  intro k
  fin_cases k
  · simpa [diracChargeConjVec] using (hstar 3).const_mul (-1 : ℂ)
  · simpa [diracChargeConjVec] using (hstar 2)
  · simpa [diracChargeConjVec] using (hstar 1)
  · simpa [diracChargeConjVec] using (hstar 0).const_mul (-1 : ℂ)

private lemma partialDeriv_chargeConjVec (μ : Fin 4) (f : (Fin 4 → ℝ) → (Fin 4 → ℂ)) (x : Fin 4 → ℝ)
    (hf : DifferentiableAt ℝ (fun t : ℝ => f (Function.update x μ t)) (x μ)) :
    partialDeriv μ (fun y => diracChargeConjVec (f y)) x =
      diracChargeConjVec (partialDeriv μ f x) :=
  (hasDerivAt_chargeConjVec _ _ (x μ) hf.hasDerivAt).deriv

/-- **Exact Charge-Conjugation and Antiparticle Intertwining**:
For arbitrary spatially varying `Ω(x)`:
1. `C (H_Ω Φ)(x) = -H_Ω (C Φ)(x)` (exact particle–hole spectral symmetry `E ↦ -E`).
2. `A (H_Ω Φ)(x) = -H_{-Ω} (A Φ)(x)` for the internal antiparticle map `A = ω ∘ C`. -/
theorem signedDiracHam_chargeConj_and_antiparticle (m : ℝ) (Ω : (Fin 4 → ℝ) → ℝ)
    (Φ : (Fin 4 → ℝ) → (Fin 4 → ℂ)) (x : Fin 4 → ℝ)
    (hΩ : ∀ k : Fin 3, DifferentiableAt ℝ (fun t : ℝ => Ω (Function.update x (spatialIdx k) t)) (x (spatialIdx k)))
    (hΦ : ∀ k : Fin 3, DifferentiableAt ℝ (fun t : ℝ => Φ (Function.update x (spatialIdx k) t)) (x (spatialIdx k))) :
    diracChargeConjVec (signedDiracHam m Ω Φ x) =
      -(signedDiracHam m Ω (fun y => diracChargeConjVec (Φ y)) x) ∧
    weylOmega *ᵥ diracChargeConjVec (signedDiracHam m Ω Φ x) =
      -(signedDiracHam m (fun y => -Ω y) (fun y => weylOmega *ᵥ diracChargeConjVec (Φ y)) x) := by
  have hCadd : ∀ u v : Fin 4 → ℂ, diracChargeConjVec (u + v) = diracChargeConjVec u + diracChargeConjVec v := by
    intro u v; ext k; fin_cases k <;> simp [diracChargeConjVec, add_comm]
  have hCsmul : ∀ (c : ℂ) (u : Fin 4 → ℂ), diracChargeConjVec (c • u) = star c • diracChargeConjVec u := by
    intro c u; ext k; fin_cases k <;> simp [diracChargeConjVec]
  have hCα : ∀ (k : Fin 3) (u : Fin 4 → ℂ),
      diracChargeConjVec (diracAlpha k *ᵥ u) = diracAlpha k *ᵥ diracChargeConjVec u := by
    intro k u; fin_cases k <;>
      (ext i; fin_cases i <;>
        simp [diracChargeConjVec, diracAlpha, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          Complex.star_def])
  have hCβ : ∀ u : Fin 4 → ℂ,
      diracChargeConjVec (diracAdjointMat *ᵥ u) = -(diracAdjointMat *ᵥ diracChargeConjVec u) := by
    intro u; ext i; fin_cases i <;>
      simp [diracChargeConjVec, diracAdjointMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Complex.star_def] <;> ring
  have hC1 : diracChargeConjVec (signedDiracHam m Ω Φ x) =
      -(signedDiracHam m Ω (fun y => diracChargeConjVec (Φ y)) x) := by
    unfold signedDiracHam signedDiracHamEM
    simp only [zero_mul, Complex.ofReal_zero, zero_smul, sub_zero, add_zero, Fin.sum_univ_three]
    rw [hCadd, hCadd, hCadd]
    have hCterm : ∀ k : Fin 3,
        diracChargeConjVec ((↑(Ω x) : ℂ) • (diracAlpha k *ᵥ
          ((-Complex.I) • partialDeriv (spatialIdx k) (fun y => (↑(Ω y) : ℂ) • Φ y) x))) =
        -((↑(Ω x) : ℂ) • (diracAlpha k *ᵥ
          ((-Complex.I) • partialDeriv (spatialIdx k)
            (fun y => (↑(Ω y) : ℂ) • diracChargeConjVec (Φ y)) x))) := by
      intro k
      have hΩΦ : DifferentiableAt ℝ
          (fun t : ℝ => (↑(Ω (Function.update x (spatialIdx k) t)) : ℂ) • Φ (Function.update x (spatialIdx k) t))
          (x (spatialIdx k)) :=
        (hasDerivAt_real_smul_vec _ _ _ _ (x (spatialIdx k)) (hΩ k).hasDerivAt (hΦ k).hasDerivAt).differentiableAt
      have heq : (fun y => (↑(Ω y) : ℂ) • diracChargeConjVec (Φ y)) =
          (fun y => diracChargeConjVec ((↑(Ω y) : ℂ) • Φ y)) := by
        funext y; rw [hCsmul]; simp
      rw [hCsmul, hCα k, hCsmul, ← partialDeriv_chargeConjVec (spatialIdx k) _ x hΩΦ, ← heq]
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
      ext i; simp [Complex.star_def]
    rw [hCterm 0, hCterm 1, hCterm 2, hCsmul, hCβ]
    ext i; simp; ring
  refine ⟨hC1, ?_⟩
  have hCΦd : ∀ k : Fin 3,
      DifferentiableAt ℝ (fun t : ℝ => diracChargeConjVec (Φ (Function.update x (spatialIdx k) t)))
        (x (spatialIdx k)) := fun k =>
    (hasDerivAt_chargeConjVec _ _ (x (spatialIdx k)) (hΦ k).hasDerivAt).differentiableAt
  rw [hC1, Matrix.mulVec_neg]
  exact congrArg Neg.neg
    (signedDiracHam_dual_intertwining m 0 Ω (fun _ _ => 0)
      (fun y => diracChargeConjVec (Φ y)) x hΩ hCΦd)

/-- **Exact Flat-Chart Born Current Conservation** for the signed-time Dirac equation
`(-i ∂_t) Φ = H_{Ω, A} Φ` with arbitrary (possibly time-dependent) `Ω(t, x)` and real EM
potential `A_μ(t, x)`:

  `∂_t (Φ† Ψ) + ∑_{k=1}^3 ∂_k (Ω(t, x)² Φ† (-α^k) Ψ) = 0`.

In particular, setting `Ψ = Φ`, the flat-chart Born probability density `ρ = Φ† Φ ≥ 0` is
locally conserved with spatial probability current `J_Ω^k = Ω² Φ† (-α^k) Φ`. -/
theorem signedDirac_current_conservation (m e : ℝ) (Ω : (Fin 4 → ℝ) → ℝ)
    (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (Φ Ψ : (Fin 4 → ℝ) → (Fin 4 → ℂ)) (x : Fin 4 → ℝ)
    (hΩd : ∀ k : Fin 3, DifferentiableAt ℝ (fun t : ℝ => Ω (Function.update x (spatialIdx k) t)) (x (spatialIdx k)))
    (hΦd : ∀ μ : Fin 4, DifferentiableAt ℝ (fun t : ℝ => Φ (Function.update x μ t)) (x μ))
    (hΨd : ∀ μ : Fin 4, DifferentiableAt ℝ (fun t : ℝ => Ψ (Function.update x μ t)) (x μ))
    (hΦ : (-Complex.I) • partialDeriv 0 Φ x = signedDiracHamEM m e Ω A Φ x)
    (hΨ : (-Complex.I) • partialDeriv 0 Ψ x = signedDiracHamEM m e Ω A Ψ x) :
    partialDeriv 0 (fun y => diracEuclidInner (Φ y) (Ψ y)) x +
      ∑ k : Fin 3, partialDeriv (spatialIdx k)
        (fun y => (↑(Ω y ^ 2) : ℂ) * diracEuclidInner (Φ y) ((-diracAlpha k) *ᵥ Ψ y)) x = 0 := by
  have hαH := diracAlpha_hermitian
  have hβH := diracBeta_hermitian_sq.1
  have hdtΦ : partialDeriv 0 Φ x = Complex.I • signedDiracHamEM m e Ω A Φ x := by
    have := congrArg (fun v => Complex.I • v) hΦ
    simpa [smul_smul] using this
  have hdtΨ : partialDeriv 0 Ψ x = Complex.I • signedDiracHamEM m e Ω A Ψ x := by
    have := congrArg (fun v => Complex.I • v) hΨ
    simpa [smul_smul] using this
  have hinner_deriv : ∀ (μ : Fin 4) (F G : (Fin 4 → ℝ) → (Fin 4 → ℂ)) (M : Matrix (Fin 4) (Fin 4) ℂ),
      DifferentiableAt ℝ (fun t : ℝ => F (Function.update x μ t)) (x μ) →
      DifferentiableAt ℝ (fun t : ℝ => G (Function.update x μ t)) (x μ) →
      partialDeriv μ (fun y => diracEuclidInner (F y) (M *ᵥ G y)) x =
        diracEuclidInner (partialDeriv μ F x) (M *ᵥ G x) +
        diracEuclidInner (F x) (M *ᵥ partialDeriv μ G x) := by
    intro μ F G M hF hG
    unfold partialDeriv diracEuclidInner
    have hcF : ∀ i : Fin 4,
        HasDerivAt (fun t : ℝ => F (Function.update x μ t) i)
          (deriv (fun t : ℝ => F (Function.update x μ t)) (x μ) i) (x μ) := fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) i).hasFDerivAt.comp_hasDerivAt
        (x μ) hF.hasDerivAt
    have hMG_vec := hasDerivAt_mulVec_const M _ _ (x μ) hG.hasDerivAt
    have hMG : ∀ i : Fin 4,
        HasDerivAt (fun t : ℝ => (M *ᵥ G (Function.update x μ t)) i)
          ((M *ᵥ deriv (fun t : ℝ => G (Function.update x μ t)) (x μ)) i) (x μ) := fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) i).hasFDerivAt.comp_hasDerivAt
        (x μ) hMG_vec
    have hsF : ∀ i : Fin 4,
        HasDerivAt (fun t : ℝ => star (F (Function.update x μ t) i))
          (star (deriv (fun t : ℝ => F (Function.update x μ t)) (x μ) i)) (x μ) := fun i =>
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt (x μ) (hcF i)
    have hp : ∀ i : Fin 4,
        HasDerivAt (fun t : ℝ => star (F (Function.update x μ t) i) * (M *ᵥ G (Function.update x μ t)) i)
          (star (deriv (fun t : ℝ => F (Function.update x μ t)) (x μ) i) * (M *ᵥ G x) i +
            star (F x i) * (M *ᵥ deriv (fun t : ℝ => G (Function.update x μ t)) (x μ)) i) (x μ) := fun i => by
      have hm := (hsF i).mul (hMG i)
      rw [Function.update_eq_self] at hm
      exact hm
    have htot : HasDerivAt
        (fun t : ℝ =>
          star (F (Function.update x μ t) 0) * (M *ᵥ G (Function.update x μ t)) 0 +
          star (F (Function.update x μ t) 1) * (M *ᵥ G (Function.update x μ t)) 1 +
          star (F (Function.update x μ t) 2) * (M *ᵥ G (Function.update x μ t)) 2 +
          star (F (Function.update x μ t) 3) * (M *ᵥ G (Function.update x μ t)) 3)
        ((star (deriv (fun t : ℝ => F (Function.update x μ t)) (x μ) 0) * (M *ᵥ G x) 0 +
            star (F x 0) * (M *ᵥ deriv (fun t : ℝ => G (Function.update x μ t)) (x μ)) 0) +
          (star (deriv (fun t : ℝ => F (Function.update x μ t)) (x μ) 1) * (M *ᵥ G x) 1 +
            star (F x 1) * (M *ᵥ deriv (fun t : ℝ => G (Function.update x μ t)) (x μ)) 1) +
          (star (deriv (fun t : ℝ => F (Function.update x μ t)) (x μ) 2) * (M *ᵥ G x) 2 +
            star (F x 2) * (M *ᵥ deriv (fun t : ℝ => G (Function.update x μ t)) (x μ)) 2) +
          (star (deriv (fun t : ℝ => F (Function.update x μ t)) (x μ) 3) * (M *ᵥ G x) 3 +
            star (F x 3) * (M *ᵥ deriv (fun t : ℝ => G (Function.update x μ t)) (x μ)) 3)) (x μ) :=
      (((hp 0).add (hp 1)).add (hp 2)).add (hp 3)
    rw [htot.deriv]; ring
  have htime : partialDeriv 0 (fun y => diracEuclidInner (Φ y) (Ψ y)) x =
      diracEuclidInner (partialDeriv 0 Φ x) (Ψ x) + diracEuclidInner (Φ x) (partialDeriv 0 Ψ x) := by
    have h1 := hinner_deriv 0 Φ Ψ (1 : Matrix (Fin 4) (Fin 4) ℂ) (hΦd 0) (hΨd 0)
    simpa [Matrix.one_mulVec] using h1
  have hspace : ∀ k : Fin 3,
      partialDeriv (spatialIdx k)
        (fun y => (↑(Ω y ^ 2) : ℂ) * diracEuclidInner (Φ y) ((-diracAlpha k) *ᵥ Ψ y)) x =
      -(diracEuclidInner (partialDeriv (spatialIdx k) (fun y => (↑(Ω y) : ℂ) • Φ y) x)
          (diracAlpha k *ᵥ ((↑(Ω x) : ℂ) • Ψ x)) +
        diracEuclidInner ((↑(Ω x) : ℂ) • Φ x)
          (diracAlpha k *ᵥ partialDeriv (spatialIdx k) (fun y => (↑(Ω y) : ℂ) • Ψ y) x)) := by
    intro k
    have hΩΦ : DifferentiableAt ℝ
        (fun t : ℝ => (↑(Ω (Function.update x (spatialIdx k) t)) : ℂ) • Φ (Function.update x (spatialIdx k) t))
        (x (spatialIdx k)) :=
      (hasDerivAt_real_smul_vec _ _ _ _ (x (spatialIdx k)) (hΩd k).hasDerivAt (hΦd (spatialIdx k)).hasDerivAt).differentiableAt
    have hΩΨ : DifferentiableAt ℝ
        (fun t : ℝ => (↑(Ω (Function.update x (spatialIdx k) t)) : ℂ) • Ψ (Function.update x (spatialIdx k) t))
        (x (spatialIdx k)) :=
      (hasDerivAt_real_smul_vec _ _ _ _ (x (spatialIdx k)) (hΩd k).hasDerivAt (hΨd (spatialIdx k)).hasDerivAt).differentiableAt
    have heq : (fun y => (↑(Ω y ^ 2) : ℂ) * diracEuclidInner (Φ y) ((-diracAlpha k) *ᵥ Ψ y)) =
        (fun y => diracEuclidInner ((↑(Ω y) : ℂ) • Φ y) ((-diracAlpha k) *ᵥ ((↑(Ω y) : ℂ) • Ψ y))) := by
      funext y
      simp only [diracEuclidInner, Matrix.neg_mulVec, Matrix.mulVec_smul, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    rw [heq, hinner_deriv (spatialIdx k) _ _ (-diracAlpha k) hΩΦ hΩΨ]
    simp only [diracEuclidInner, Matrix.neg_mulVec, Pi.neg_apply]
    ring
  rw [htime, hdtΦ, hdtΨ]
  simp_rw [hspace]
  have hmulVec_adj : ∀ (u v : Fin 4 → ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ),
      diracEuclidInner u (M *ᵥ v) = diracEuclidInner (Mᴴ *ᵥ u) v := by
    intro u v M
    simp only [diracEuclidInner, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      Fin.sum_univ_four, star_add, star_mul, star_star]; ring
  have hlinL : ∀ (a b : Fin 4 → ℂ) (v : Fin 4 → ℂ),
      diracEuclidInner (a + b) v = diracEuclidInner a v + diracEuclidInner b v := by
    intro a b v; simp [diracEuclidInner]; ring
  have hlinR : ∀ (u : Fin 4 → ℂ) (a b : Fin 4 → ℂ),
      diracEuclidInner u (a + b) = diracEuclidInner u a + diracEuclidInner u b := by
    intro u a b; simp [diracEuclidInner]; ring
  have hsmL : ∀ (c : ℂ) (u v : Fin 4 → ℂ),
      diracEuclidInner (c • u) v = star c * diracEuclidInner u v := by
    intro c u v; simp [diracEuclidInner]; ring
  have hsmR : ∀ (c : ℂ) (u v : Fin 4 → ℂ),
      diracEuclidInner u (c • v) = c * diracEuclidInner u v := by
    intro c u v; simp [diracEuclidInner]; ring
  have hsubL : ∀ (a b v : Fin 4 → ℂ),
      diracEuclidInner (a - b) v = diracEuclidInner a v - diracEuclidInner b v := by
    intro a b v; simp [diracEuclidInner]; ring
  have hsubR : ∀ (u a b : Fin 4 → ℂ),
      diracEuclidInner u (a - b) = diracEuclidInner u a - diracEuclidInner u b := by
    intro u a b; simp [diracEuclidInner]; ring
  unfold signedDiracHamEM
  simp only [Fin.sum_univ_three, hsmL, hsmR, hlinL, hlinR, hsubL, hsubR, Complex.star_def,
    map_neg, Complex.conj_I, Complex.conj_ofReal, Matrix.mulVec_sub, Matrix.mulVec_smul]
  have hβ_eq : diracEuclidInner (diracAdjointMat *ᵥ Φ x) (Ψ x) =
      diracEuclidInner (Φ x) (diracAdjointMat *ᵥ Ψ x) := by
    rw [hmulVec_adj, hβH]
  have hα_eq : ∀ k : Fin 3, ∀ u v : Fin 4 → ℂ,
      diracEuclidInner (diracAlpha k *ᵥ u) v = diracEuclidInner u (diracAlpha k *ᵥ v) := by
    intro k u v; rw [hmulVec_adj, hαH k]
  rw [hβ_eq, hα_eq 0, hα_eq 0, hα_eq 1, hα_eq 1, hα_eq 2, hα_eq 2]
  ring_nf
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination
    (↑(Ω x) : ℂ) * (diracEuclidInner (partialDeriv (spatialIdx 0) (fun y => (↑(Ω y) : ℂ) • Φ y) x)
        (diracAlpha 0 *ᵥ Ψ x) +
      diracEuclidInner (Φ x)
        (diracAlpha 0 *ᵥ partialDeriv (spatialIdx 0) (fun y => (↑(Ω y) : ℂ) • Ψ y) x) +
      diracEuclidInner (partialDeriv (spatialIdx 1) (fun y => (↑(Ω y) : ℂ) • Φ y) x)
        (diracAlpha 1 *ᵥ Ψ x) +
      diracEuclidInner (Φ x)
        (diracAlpha 1 *ᵥ partialDeriv (spatialIdx 1) (fun y => (↑(Ω y) : ℂ) • Ψ y) x) +
      diracEuclidInner (partialDeriv (spatialIdx 2) (fun y => (↑(Ω y) : ℂ) • Φ y) x)
        (diracAlpha 2 *ᵥ Ψ x) +
      diracEuclidInner (Φ x)
        (diracAlpha 2 *ᵥ partialDeriv (spatialIdx 2) (fun y => (↑(Ω y) : ℂ) • Ψ y) x)) * (-hI2)

/-- **Local probability speed bound**: on any Dirac spinor `(u_L, u_R)`, the signed-time spatial
probability current `J_Ω = Ω² (r(u_R) - r(u_L))` obeys `|J_Ω|² ≤ Ω⁴ ρ²` (i.e. probability speed
`|J_Ω| / ρ ≤ c Ω²`), matching the exact DST coordinate speed of light `c Ω²`. -/
theorem signedDirac_probability_speed_bound (Ω : ℝ) (uL uR : DualSpinor) :
    let J := diracCurrent uL uR
    (Ω ^ 2 * J 1) ^ 2 + (Ω ^ 2 * J 2) ^ 2 + (Ω ^ 2 * J 3) ^ 2 ≤
      Ω ^ 4 * (J 0) ^ 2 := by
  intro J
  have hQ := (diracCurrent_square uL uR).2
  rw [Q31_expand] at hQ
  have hJ : J 1 ^ 2 + J 2 ^ 2 + J 3 ^ 2 ≤ J 0 ^ 2 := by
    dsimp only [J]
    nlinarith [hQ]
  have hΩ4 : 0 ≤ Ω ^ 4 := by positivity
  calc (Ω ^ 2 * J 1) ^ 2 + (Ω ^ 2 * J 2) ^ 2 + (Ω ^ 2 * J 3) ^ 2
      = Ω ^ 4 * (J 1 ^ 2 + J 2 ^ 2 + J 3 ^ 2) := by ring
    _ ≤ Ω ^ 4 * J 0 ^ 2 := mul_le_mul_of_nonneg_left hJ hΩ4

/-- **Exact Local U(1) Gauge Covariance** of the signed-time Dirac equation:
under `Φ' = e^{i e χ} Φ`, `A'_μ = A_μ + ∂_μ χ`,
`((-i ∂_0) - H_{Ω, A'}) Φ' = e^{i e χ} ((-i ∂_0) - H_{Ω, A}) Φ`. -/
theorem signedDiracHam_gauge_covariance (m e : ℝ) (Ω : (Fin 4 → ℝ) → ℝ)
    (χ : (Fin 4 → ℝ) → ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (Φ : (Fin 4 → ℝ) → (Fin 4 → ℂ)) (x : Fin 4 → ℝ)
    (hΩ : ∀ k : Fin 3, DifferentiableAt ℝ (fun t : ℝ => Ω (Function.update x (spatialIdx k) t)) (x (spatialIdx k)))
    (hχ : ∀ μ : Fin 4, DifferentiableAt ℝ (fun t : ℝ => χ (Function.update x μ t)) (x μ))
    (hΦ : ∀ μ : Fin 4, DifferentiableAt ℝ (fun t : ℝ => Φ (Function.update x μ t)) (x μ)) :
    let g : (Fin 4 → ℝ) → ℂ := fun y => Complex.exp (Complex.I * ↑(e * χ y))
    let Φ' : (Fin 4 → ℝ) → (Fin 4 → ℂ) := fun y => g y • Φ y
    let A' : Fin 4 → (Fin 4 → ℝ) → ℝ := fun ν y => A ν y + partialDeriv ν χ y
    (-Complex.I) • partialDeriv 0 Φ' x - signedDiracHamEM m e Ω A' Φ' x =
      g x • ((-Complex.I) • partialDeriv 0 Φ x - signedDiracHamEM m e Ω A Φ x) := by
  dsimp only
  set g : (Fin 4 → ℝ) → ℂ := fun y => Complex.exp (Complex.I * ↑(e * χ y))
  have hcov0 := minimal_em_gauge_covariance e χ A Φ 0 x (hχ 0) (hΦ 0)
  have htime : (-Complex.I) • partialDeriv 0 (fun y => g y • Φ y) x -
      (↑(e * (A 0 x + partialDeriv 0 χ x)) : ℂ) • (g x • Φ x) =
      g x • ((-Complex.I) • partialDeriv 0 Φ x - (↑(e * A 0 x) : ℂ) • Φ x) := by
    have hmul := congrArg (fun v => (-Complex.I) • v) hcov0
    ext i
    have hi := congrFun hmul i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi ⊢
    linear_combination hi -
      (↑(e * (A 0 x + partialDeriv 0 χ x)) : ℂ) * g x * Φ x i * Complex.I_sq +
      g x * (↑(e * A 0 x) : ℂ) * Φ x i * Complex.I_sq
  have hsp : ∀ k : Fin 3,
      (-Complex.I) • partialDeriv (spatialIdx k) (fun y => (↑(Ω y) : ℂ) • (g y • Φ y)) x -
        (↑(e * (A (spatialIdx k) x + partialDeriv (spatialIdx k) χ x) * Ω x) : ℂ) • (g x • Φ x) =
      g x • ((-Complex.I) • partialDeriv (spatialIdx k) (fun y => (↑(Ω y) : ℂ) • Φ y) x -
        (↑(e * A (spatialIdx k) x * Ω x) : ℂ) • Φ x) := by
    intro k
    have hΩΦ : DifferentiableAt ℝ
        (fun t : ℝ => (↑(Ω (Function.update x (spatialIdx k) t)) : ℂ) • Φ (Function.update x (spatialIdx k) t))
        (x (spatialIdx k)) :=
      (hasDerivAt_real_smul_vec _ _ _ _ (x (spatialIdx k)) (hΩ k).hasDerivAt (hΦ (spatialIdx k)).hasDerivAt).differentiableAt
    have hcovk := minimal_em_gauge_covariance e χ A (fun y => (↑(Ω y) : ℂ) • Φ y) (spatialIdx k) x
      (hχ (spatialIdx k)) hΩΦ
    have heq : (fun y => (↑(Ω y) : ℂ) • (g y • Φ y)) = (fun y => g y • ((↑(Ω y) : ℂ) • Φ y)) := by
      funext y; rw [smul_comm]
    rw [heq]
    have hmul := congrArg (fun v => (-Complex.I) • v) hcovk
    ext i
    have hi := congrFun hmul i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi ⊢
    have hcast1 : (↑(e * (A (spatialIdx k) x + partialDeriv (spatialIdx k) χ x) * Ω x) : ℂ) =
        (↑(e * (A (spatialIdx k) x + partialDeriv (spatialIdx k) χ x)) : ℂ) * (↑(Ω x) : ℂ) := by
      push_cast; ring
    have hcast2 : (↑(e * A (spatialIdx k) x * Ω x) : ℂ) =
        (↑(e * A (spatialIdx k) x) : ℂ) * (↑(Ω x) : ℂ) := by
      push_cast; ring
    rw [hcast1, hcast2]
    linear_combination hi -
      (↑(e * (A (spatialIdx k) x + partialDeriv (spatialIdx k) χ x)) : ℂ) * g x * (↑(Ω x) : ℂ) * Φ x i * Complex.I_sq +
      g x * (↑(e * A (spatialIdx k) x) : ℂ) * (↑(Ω x) : ℂ) * Φ x i * Complex.I_sq
  unfold signedDiracHamEM
  simp only [Fin.sum_univ_three]
  change (-Complex.I) • partialDeriv 0 (fun y => g y • Φ y) x -
      (((↑(Ω x) : ℂ) • (diracAlpha 0 *ᵥ
          ((-Complex.I) • partialDeriv (spatialIdx 0) (fun y => (↑(Ω y) : ℂ) • (g y • Φ y)) x -
            (↑(e * (A (spatialIdx 0) x + partialDeriv (spatialIdx 0) χ x) * Ω x) : ℂ) • (g x • Φ x))) +
        (↑(Ω x) : ℂ) • (diracAlpha 1 *ᵥ
          ((-Complex.I) • partialDeriv (spatialIdx 1) (fun y => (↑(Ω y) : ℂ) • (g y • Φ y)) x -
            (↑(e * (A (spatialIdx 1) x + partialDeriv (spatialIdx 1) χ x) * Ω x) : ℂ) • (g x • Φ x))) +
        (↑(Ω x) : ℂ) • (diracAlpha 2 *ᵥ
          ((-Complex.I) • partialDeriv (spatialIdx 2) (fun y => (↑(Ω y) : ℂ) • (g y • Φ y)) x -
            (↑(e * (A (spatialIdx 2) x + partialDeriv (spatialIdx 2) χ x) * Ω x) : ℂ) • (g x • Φ x)))) +
      (↑(m * Ω x) : ℂ) • (diracAdjointMat *ᵥ (g x • Φ x)) +
      (↑(e * (A 0 x + partialDeriv 0 χ x)) : ℂ) • (g x • Φ x)) = _
  rw [hsp 0, hsp 1, hsp 2]
  simp only [Matrix.mulVec_smul]
  ext i
  have ht := congrFun htime i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ht ⊢
  linear_combination ht

/-! ### 2. Curved-tetrad rescaling, Pauli–Dirac–DST square, geodetic spin-orbit `3/2`, and `g = 2` -/

/-- **Curved-Tetrad to Flat-Chart Born Rescaling Identity**:
For the DST bookkeeping metric `ds² = -Ω² dt² + Ω⁻² dx²`, transforming the curved-tetrad
spinor `Ψ = |Ω|^{3/2} Φ` to the flat-chart Born spinor `Φ` (so `|Ω|⁻³ Ψ† Ψ = Φ† Φ`) maps
the spin-connection derivative `Ω² ∂_k Ψ - (1/2) Ω (∂_k Ω) Ψ` identically to
`|Ω|^{3/2} (Ω² ∂_k Φ + Ω (∂_k Ω) Φ) = |Ω|^{3/2} Ω ∂_k (Ω Φ)` for every `Ω ≠ 0`
(across BOTH positive-time `Ω > 0` and negative-time `Ω < 0` layers). -/
theorem tetrad_to_chart_born_rescaling (Ω dΩ : ℝ) (Φ dΦ : ℂ) (hΩ : Ω ≠ 0) :
    let w : ℝ := |Ω| ^ (3 / 2 : ℝ)
    let dw : ℝ := (3 / 2 : ℝ) * w * (dΩ / Ω)
    (↑(Ω ^ 2) : ℂ) * ((↑dw : ℂ) * Φ + (↑w : ℂ) * dΦ) -
      (↑((1 / 2 : ℝ) * Ω * dΩ) : ℂ) * ((↑w : ℂ) * Φ) =
    (↑w : ℂ) * ((↑(Ω ^ 2) : ℂ) * dΦ + (↑(Ω * dΩ) : ℂ) * Φ) := by
  dsimp only
  have h1 : Ω ^ 2 * ((3 / 2 : ℝ) * |Ω| ^ (3 / 2 : ℝ) * (dΩ / Ω)) -
      (1 / 2 : ℝ) * Ω * dΩ * |Ω| ^ (3 / 2 : ℝ) =
      |Ω| ^ (3 / 2 : ℝ) * (Ω * dΩ) := by
    field_simp [hΩ]; ring
  have h1C : (↑(Ω ^ 2) : ℂ) * ↑((3 / 2 : ℝ) * |Ω| ^ (3 / 2 : ℝ) * (dΩ / Ω)) -
      ↑((1 / 2 : ℝ) * Ω * dΩ) * ↑(|Ω| ^ (3 / 2 : ℝ)) =
      ↑(|Ω| ^ (3 / 2 : ℝ)) * ↑(Ω * dΩ) := by
    exact_mod_cast h1
  linear_combination Φ * h1C

/-- Constant-`Ω` momentum-space signed-time Dirac Hamiltonian
`H_Ω(p) = Ω² (α · p) + m Ω β_D`. -/
def signedDiracMom (Ω m p₁ p₂ p₃ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (↑(Ω ^ 2 * p₁) : ℂ) • diracAlpha 0 +
  (↑(Ω ^ 2 * p₂) : ℂ) • diracAlpha 1 +
  (↑(Ω ^ 2 * p₃) : ℂ) • diracAlpha 2 +
  (↑(m * Ω) : ℂ) • diracAdjointMat

/-- **Exact DST Mass-Shell Recovery and Rest-State Dual Flip**:
1. `H_Ω(p)² = (Ω⁴ (p₁² + p₂² + p₃²) + m² Ω²) I₄` for every signed `Ω ∈ ℝ`.
2. At rest (`p = 0`), `Ψ_rest(u) = (u, i u)` has energy eigenvalue `+m Ω` (positive for `Ω > 0`,
   negative for `Ω < 0`), while its dual image `ω Ψ_rest(u)` has energy eigenvalue `-m Ω`
   (becoming the positive-energy state inside a negative-time layer `Ω < 0`). -/
theorem signedDiracMom_shell_and_rest_flip (Ω m p₁ p₂ p₃ : ℝ) (u : DualSpinor) :
    signedDiracMom Ω m p₁ p₂ p₃ * signedDiracMom Ω m p₁ p₂ p₃ =
      (↑(Ω ^ 4 * (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2) + m ^ 2 * Ω ^ 2) : ℂ) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
    signedDiracMom Ω m 0 0 0 *ᵥ restDirac u = (↑(m * Ω) : ℂ) • restDirac u ∧
    signedDiracMom Ω m 0 0 0 *ᵥ (weylOmega *ᵥ restDirac u) =
      (↑(-(m * Ω)) : ℂ) • (weylOmega *ᵥ restDirac u) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [signedDiracMom, diracAlpha, diracAdjointMat, Matrix.mul_apply, Fin.sum_univ_four] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  · ext k; fin_cases k <;>
      simp [signedDiracMom, diracAlpha, diracAdjointMat, restDirac, mkDirac, Matrix.mulVec,
        dotProduct, Fin.sum_univ_four] <;> ring_nf <;> simp [Complex.I_sq]
  · ext k; fin_cases k <;>
      simp [signedDiracMom, diracAlpha, diracAdjointMat, weylOmega, restDirac, mkDirac,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring_nf <;> simp [Complex.I_sq]

/-- **Exact Operator Commutator & Pauli–Dirac–DST Square**:
In any associative `ℂ`-algebra of operators containing commuting scalar field `Ω`, spatial
derivatives `Ω_k = ∂_k Ω`, covariant momenta `P_k` obeying `[P_j, Ω] = -i Ω_j` and
`[P_j, P_k] = i e F_{jk}` (with `F_{23} = B₁, F_{31} = B₂, F_{12} = B₃`), the symmetrized
signed-time momenta `D_k = Ω P_k Ω` satisfy:
1. `D_j Ω - Ω D_j = -i Ω² Ω_j`.
2. `[D_j, D_k] = -2i Ω³ (Ω_j P_k - Ω_k P_j) + i e Ω⁴ F_{jk}` (manifestly gauge-invariant!).
Consequently, for `H = ∑_k α^k D_k + m Ω β_D`,
`H² = (D₁² + D₂² + D₃² + m² Ω²) I₄ + 2 Ω³ Σ · (∇Ω × P) - e Ω⁴ Σ · B - m Ω² (∇Ω · γ)`,
preserving `g = 2` identically across all positive- and negative-time layers. -/
theorem signedDirac_commutator_algebra {R : Type*} [Ring R] [Algebra ℂ R]
    (Ω Ωj Ωk Pj Pk Fjk : R) (e : ℝ)
    (hΩΩj : Ω * Ωj = Ωj * Ω) (hΩΩk : Ω * Ωk = Ωk * Ω)
    (hΩjΩk : Ωj * Ωk = Ωk * Ωj)
    (hPjΩ : Pj * Ω - Ω * Pj = (-Complex.I) • Ωj)
    (hPkΩ : Pk * Ω - Ω * Pk = (-Complex.I) • Ωk)
    (hPjPk : Pj * Pk - Pk * Pj = (Complex.I * ↑e) • Fjk)
    (hFcomm : Ω * Fjk = Fjk * Ω) :
    let Dj := Ω * Pj * Ω
    let Dk := Ω * Pk * Ω
    Dj * Ω - Ω * Dj = (-Complex.I) • (Ω * Ω * Ωj) ∧
    Dj * Dk - Dk * Dj =
      ((-2 * Complex.I) • (Ω * Ω * Ω * (Ωj * Pk - Ωk * Pj))) +
      (Complex.I * ↑e) • (Ω * Ω * Ω * Ω * Fjk) := by
  dsimp only
  have hPjΩ' : Pj * Ω = Ω * Pj + (-Complex.I) • Ωj := (eq_add_of_sub_eq hPjΩ).trans (add_comm _ _)
  have hPkΩ' : Pk * Ω = Ω * Pk + (-Complex.I) • Ωk := (eq_add_of_sub_eq hPkΩ).trans (add_comm _ _)
  have hPjΩ2 : Pj * (Ω * Ω) = Ω * Ω * Pj + (-2 * Complex.I) • (Ω * Ωj) := by
    calc Pj * (Ω * Ω) = (Pj * Ω) * Ω := (mul_assoc _ _ _).symm
      _ = (Ω * Pj + (-Complex.I) • Ωj) * Ω := by rw [hPjΩ']
      _ = Ω * (Pj * Ω) + (-Complex.I) • (Ωj * Ω) := by
            rw [add_mul, mul_assoc, smul_mul_assoc]
      _ = Ω * (Ω * Pj + (-Complex.I) • Ωj) + (-Complex.I) • (Ω * Ωj) := by
            rw [hPjΩ', hΩΩj]
      _ = Ω * Ω * Pj + ((-Complex.I) • (Ω * Ωj) + (-Complex.I) • (Ω * Ωj)) := by
            rw [mul_add, mul_smul_comm, ← mul_assoc, add_assoc]
      _ = Ω * Ω * Pj + (-2 * Complex.I) • (Ω * Ωj) := by
            rw [← add_smul]; congr 2; ring
  have hPkΩ2 : Pk * (Ω * Ω) = Ω * Ω * Pk + (-2 * Complex.I) • (Ω * Ωk) := by
    calc Pk * (Ω * Ω) = (Pk * Ω) * Ω := (mul_assoc _ _ _).symm
      _ = (Ω * Pk + (-Complex.I) • Ωk) * Ω := by rw [hPkΩ']
      _ = Ω * (Pk * Ω) + (-Complex.I) • (Ωk * Ω) := by
            rw [add_mul, mul_assoc, smul_mul_assoc]
      _ = Ω * (Ω * Pk + (-Complex.I) • Ωk) + (-Complex.I) • (Ω * Ωk) := by
            rw [hPkΩ', hΩΩk]
      _ = Ω * Ω * Pk + ((-Complex.I) • (Ω * Ωk) + (-Complex.I) • (Ω * Ωk)) := by
            rw [mul_add, mul_smul_comm, ← mul_assoc, add_assoc]
      _ = Ω * Ω * Pk + (-2 * Complex.I) • (Ω * Ωk) := by
            rw [← add_smul]; congr 2; ring
  refine ⟨?_, ?_⟩
  · calc Ω * Pj * Ω * Ω - Ω * (Ω * Pj * Ω)
        = Ω * (Pj * Ω - Ω * Pj) * Ω := by noncomm_ring
      _ = Ω * ((-Complex.I) • Ωj) * Ω := by rw [hPjΩ]
      _ = (-Complex.I) • (Ω * (Ωj * Ω)) := by
            rw [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = (-Complex.I) • (Ω * Ω * Ωj) := by rw [← hΩΩj, mul_assoc]
  · have h1 : (Ω * Pj * Ω) * (Ω * Pk * Ω) =
        Ω * (Ω * Ω * Pj + (-2 * Complex.I) • (Ω * Ωj)) * Pk * Ω := by
      calc (Ω * Pj * Ω) * (Ω * Pk * Ω)
          = Ω * (Pj * (Ω * Ω)) * Pk * Ω := by simp only [mul_assoc]
        _ = Ω * (Ω * Ω * Pj + (-2 * Complex.I) • (Ω * Ωj)) * Pk * Ω := by rw [hPjΩ2]
    have h2 : (Ω * Pk * Ω) * (Ω * Pj * Ω) =
        Ω * (Ω * Ω * Pk + (-2 * Complex.I) • (Ω * Ωk)) * Pj * Ω := by
      calc (Ω * Pk * Ω) * (Ω * Pj * Ω)
          = Ω * (Pk * (Ω * Ω)) * Pj * Ω := by simp only [mul_assoc]
        _ = Ω * (Ω * Ω * Pk + (-2 * Complex.I) • (Ω * Ωk)) * Pj * Ω := by rw [hPkΩ2]
    have hcomm_diff : Ωj * (Pk * Ω) - Ωk * (Pj * Ω) =
        Ω * (Ωj * Pk - Ωk * Pj) := by
      rw [hPkΩ', hPjΩ']
      calc Ωj * (Ω * Pk + (-Complex.I) • Ωk) - Ωk * (Ω * Pj + (-Complex.I) • Ωj)
          = (Ωj * Ω) * Pk - (Ωk * Ω) * Pj + (-Complex.I) • (Ωj * Ωk - Ωk * Ωj) := by
              rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm, smul_sub]
              noncomm_ring
        _ = (Ω * Ωj) * Pk - (Ω * Ωk) * Pj + (-Complex.I) • 0 := by
              rw [← hΩΩj, ← hΩΩk, hΩjΩk, sub_self]
        _ = Ω * (Ωj * Pk - Ωk * Pj) := by rw [smul_zero, add_zero]; noncomm_ring
    rw [h1, h2]
    calc Ω * (Ω * Ω * Pj + (-2 * Complex.I) • (Ω * Ωj)) * Pk * Ω -
          Ω * (Ω * Ω * Pk + (-2 * Complex.I) • (Ω * Ωk)) * Pj * Ω
        = Ω * Ω * Ω * (Pj * Pk - Pk * Pj) * Ω +
          (-2 * Complex.I) • (Ω * Ω * (Ωj * (Pk * Ω) - Ωk * (Pj * Ω))) := by
            simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub, mul_sub, sub_mul,
              mul_assoc]
            abel
      _ = Ω * Ω * Ω * ((Complex.I * ↑e) • Fjk) * Ω +
          (-2 * Complex.I) • (Ω * Ω * (Ω * (Ωj * Pk - Ωk * Pj))) := by
            rw [hPjPk, hcomm_diff]
      _ = (Complex.I * ↑e) • (Ω * Ω * Ω * (Fjk * Ω)) +
          (-2 * Complex.I) • (Ω * Ω * Ω * (Ωj * Pk - Ωk * Pj)) := by
            simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = ((-2 * Complex.I) • (Ω * Ω * Ω * (Ωj * Pk - Ωk * Pj))) +
          (Complex.I * ↑e) • (Ω * Ω * Ω * Ω * Fjk) := by
            rw [← hFcomm, add_comm]; simp only [mul_assoc]

/-- **Exact Geodetic Spin-Orbit Precession Coefficient (`3/2` GR Factor & Negative-Time Reversal)**:
From the Foldy–Wouthuysen / large-component reduction of `H_Ω Φ = E Φ`:
- In a positive-time layer (`Ω > 0`, large upper component `ψ_+`), the spin-orbit coupling is
  `g_SO⁺(Ω, E) = Ω² d/dΩ (Ω² / (E + m Ω)) = Ω³ (2E + mΩ) / (E + mΩ)²`.
- In a negative-time layer (`Ω < 0`, large `ω`-rotated lower component `ψ_-` at `E > 0`), the
  spin-orbit coupling is `g_SO⁻(Ω, E) = Ω² d/dΩ (Ω² / (E - m Ω)) = Ω³ (2E - mΩ) / (E - mΩ)²`.
1. Exact derivative identity for `g_SO⁺`.
2. In the weak-field rest limit `Ω = 1, E = m` (`m ≠ 0`), `g_SO⁺(1, m) = +3 / (4 m)`, yielding
   `H_SO = (3 / (4 m)) σ · (∇Ω × P) = (3 / (2 m)) S · (∇Ω × P)` — the exact general-relativistic
   de Sitter / Gravity Probe B geodetic precession factor `3/2`.
3. Across a time-reversal barrier (`Ω ↦ -Ω` at fixed coordinate energy `E`),
   `g_SO⁻(-Ω, E) = -g_SO⁺(Ω, E)` (in particular `g_SO⁻(-1, m) = -3 / (4 m)`): gravitational
   spin-orbit precession reverses sense inside negative-time layers! -/
theorem geodetic_spin_orbit_three_halves (Ω E m : ℝ) (hden : E + m * Ω ≠ 0) :
    HasDerivAt (fun x : ℝ => x ^ 2 / (E + m * x))
      (Ω * (2 * E + m * Ω) / (E + m * Ω) ^ 2) Ω ∧
    (m ≠ 0 → (1 : ℝ) ^ 3 * (2 * m + m * 1) / (m + m * 1) ^ 2 = 3 / (4 * m)) ∧
    (-Ω) ^ 3 * (2 * E - m * (-Ω)) / (E - m * (-Ω)) ^ 2 =
      -(Ω ^ 3 * (2 * E + m * Ω) / (E + m * Ω) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · have hnum : HasDerivAt (fun x : ℝ => x ^ 2) (2 * Ω) Ω := by
      simpa using hasDerivAt_pow 2 Ω
    have hden' : HasDerivAt (fun x : ℝ => E + m * x) m Ω := by
      have h1 : HasDerivAt (fun x : ℝ => m * x) m Ω := by
        simpa using (hasDerivAt_id Ω).const_mul m
      simpa using h1.const_add E
    convert hnum.div hden' hden using 1
    field_simp [hden]; ring
  · intro hm
    field_simp [hm]; ring
  · have hneg : E - m * (-Ω) = E + m * Ω := by ring
    rw [hneg]
    ring

/-! ### 3. Radial tortoise reduction, double-zero extremality, and SUSY partner factorization -/

/-- **Continuum Double-Zero Extremality Theorem**:
Because DST's effective temporal metric component is `f(r) = Ω(r)² = cos² β(r)`, at any
continuum time-reversal barrier `Ω(r₀) = 0` its derivative `f'(r₀) = 2 Ω(r₀) Ω'(r₀)` vanishes
identically — the Killing surface gravity `κ_surf = (1/2) |f'(r₀)|` is strictly ZERO,
excluding a Schwarzschild-like simple-zero stationary thermal horizon. -/
theorem continuum_double_zero_surface_gravity {Ω : ℝ → ℝ} {r₀ κΩ : ℝ}
    (hderiv : HasDerivAt Ω κΩ r₀) (hzero : Ω r₀ = 0) :
    HasDerivAt (fun r => Ω r ^ 2) 0 r₀ := by
  have hsq : HasDerivAt (fun r => Ω r ^ 2) (2 * Ω r₀ * κΩ) r₀ := by
    have hp := hderiv.pow 2
    convert hp using 1
    ring
  simpa [hzero] using hsq

/-- Exact radial probability current conservation for the spherical tortoise Dirac system:
if `v' - κ_eff v + M u = E u` and `-u' - κ_eff u - M v = E v` with real `E, κ_eff, M`, then
`∂_{r_*} (u* v - v* u) = 0` identically. -/
theorem radial_dirac_current_conserved (E κ_eff M : ℝ)
    (u v : ℝ → ℂ) (x : ℝ)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (heq1 : deriv v x - (↑κ_eff : ℂ) * v x + (↑M : ℂ) * u x = (↑E : ℂ) * u x)
    (heq2 : -deriv u x - (↑κ_eff : ℂ) * u x - (↑M : ℂ) * v x = (↑E : ℂ) * v x) :
    deriv (fun s => star (u s) * v s - star (v s) * u s) x = 0 := by
  have hsu : HasDerivAt (fun s => star (u s)) (star (deriv u x)) x :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hu.hasDerivAt
  have hsv : HasDerivAt (fun s => star (v s)) (star (deriv v x)) x :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hv.hasDerivAt
  have hd : HasDerivAt (fun s => star (u s) * v s - star (v s) * u s)
      ((star (deriv u x) * v x + star (u x) * deriv v x) -
       (star (deriv v x) * u x + star (v x) * deriv u x)) x :=
    (hsu.mul hv.hasDerivAt).sub (hsv.mul hu.hasDerivAt)
  rw [hd.deriv]
  have hv' : deriv v x = (↑(E - M) : ℂ) * u x + (↑κ_eff : ℂ) * v x := by
    push_cast; linear_combination heq1
  have hu' : deriv u x = -((↑(E + M) : ℂ) * v x + (↑κ_eff : ℂ) * u x) := by
    push_cast; linear_combination -heq2
  rw [hv', hu']
  simp only [star_add, star_neg, star_mul, Complex.star_def, Complex.conj_ofReal]
  ring

/-- **Exact Near-Barrier Supersymmetric Partner Factorization**:
Near a linear continuum zero `Ω(r) = κ_Ω (r - r₀)`, the tortoise coordinate satisfies
`r_* = -1 / (κ_Ω² (r - r₀))` and `Ω(r_*) = -1 / (κ_Ω r_*)`. Letting `μ = m / κ_Ω`, the
squared radial Dirac operator `(i σ₂ ∂_{r_*} - (μ / r_*) σ₃)²` on twice-differentiable
spinors in the `σ₁ = ±1` eigenbasis `ψ_± = u ± v` decouples identically into the
supersymmetric inverse-square conformal-QM partner pair:
  `-ψ_+'' + μ (μ - 1) / r_*² · ψ_+ = E² ψ_+`,
  `-ψ_-'' + μ (μ + 1) / r_*² · ψ_- = E² ψ_-`. -/
theorem near_barrier_susy_partner_factorization (μ E r : ℝ) (hr : r ≠ 0)
    (u v u' v' u'' v'' : ℂ)
    (h1 : v' = (↑(E + μ / r) : ℂ) * u)
    (h2 : u' = -((↑(E - μ / r) : ℂ) * v))
    (h1' : v'' = (↑(-μ / r ^ 2) : ℂ) * u + (↑(E + μ / r) : ℂ) * u')
    (h2' : u'' = -((↑(μ / r ^ 2) : ℂ) * v + (↑(E - μ / r) : ℂ) * v')) :
    -(u'' + v'') + ((μ * (μ - 1) / r ^ 2 : ℝ) : ℂ) * (u + v) = ((E ^ 2 : ℝ) : ℂ) * (u + v) ∧
    -(u'' - v'') + ((μ * (μ + 1) / r ^ 2 : ℝ) : ℂ) * (u - v) = ((E ^ 2 : ℝ) : ℂ) * (u - v) := by
  have hrC : (↑r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [h1', h2', h1, h2]
  constructor
  · push_cast; field_simp [hrC]; ring
  · push_cast; field_simp [hrC]; ring

/-- Point-mass barrier slope `r_s κ_Ω = √2 sinh³(π / (2√2)) / cosh(π / (2√2))` at the first
time-reversal barrier `β = π / 2` (`r = r_0^null`), numerically `≈ 2.0842`. -/
noncomputable def barrierSlopeCoeff : ℝ :=
  √2 * Real.sinh (π / (2 * √2)) ^ 3 / Real.cosh (π / (2 * √2))

/-- Exact algebraic identity linking the derivative of `cos(fieldAngle(r_s / (2r)))` at
`r = nullRadius r_s 0` to `barrierSlopeCoeff / r_s`. -/
theorem barrier_slope_exact_formula {rₛ : ℝ} (hrₛ : 0 < rₛ) :
    let U₀ := fieldPotential (π / 2)
    2 * √2 * U₀ ^ 2 / (rₛ * Real.sinh (√2 * (π / 2))) = barrierSlopeCoeff / rₛ := by
  dsimp only [fieldPotential, barrierSlopeCoeff]
  have harg : √2 * (π / 2) = 2 * (π / (2 * √2)) := by
    field_simp [sqrt_two_ne_zero]; rw [sqrt_two_sq]
  have hdiv : π / 2 / √2 = π / (2 * √2) := by ring
  rw [harg, hdiv, Real.sinh_two_mul]
  have hsh : Real.sinh (π / (2 * √2)) ≠ 0 := by
    have hpos : 0 < π / (2 * √2) := by positivity
    exact (Real.sinh_pos_iff.mpr hpos).ne'
  have hch : Real.cosh (π / (2 * √2)) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp [hrₛ.ne', hsh, hch]

/-- Rigorous numerical bounds `2 < barrierSlopeCoeff < 2.2` (actual value `≈ 2.0842`),
establishing `2.0 / r_s < κ_Ω < 2.2 / r_s` at the first time-reversal barrier `r_0^null`. -/
theorem barrier_slope_bounds : 2 < barrierSlopeCoeff ∧ barrierSlopeCoeff < 2.2 := by
  set x : ℝ := π / (2 * √2)
  have hpi_lo : (3.1415 : ℝ) < π := pi_gt_d4
  have hpi_hi : π < (3.1416 : ℝ) := pi_lt_d4
  have hsq2_lo : (1.4142 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq2_hi : √2 < (1.4143 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hx_lo : (1.110 : ℝ) < x := by
    dsimp only [x]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hx_hi : x < (1.111 : ℝ) := by
    dsimp only [x]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have he1_lo : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he1_hi : Real.exp 1 < (2.71829 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_lo : (3.017 : ℝ) < Real.exp x := by
    have hsplit : Real.exp x = Real.exp 1 * Real.exp (x - 1) := by
      rw [← Real.exp_add]; congr 1; ring
    have hrem : (1.110 : ℝ) < Real.exp (x - 1) := by
      have h1 := Real.add_one_le_exp (x - 1)
      linarith
    rw [hsplit]
    nlinarith
  have hexp_hi : Real.exp x < (3.058 : ℝ) := by
    have hsplit : Real.exp x = Real.exp 1 * Real.exp ((x - 1) / 2) ^ 2 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hneg : 1 - (x - 1) / 2 ≤ Real.exp (-((x - 1) / 2)) := by
      linarith [Real.add_one_le_exp (-((x - 1) / 2))]
    have hpos_lhs : (0.944 : ℝ) < 1 - (x - 1) / 2 := by linarith
    have hhalf : Real.exp ((x - 1) / 2) < (1 / 0.944 : ℝ) := by
      have hinv : (Real.exp ((x - 1) / 2))⁻¹ = Real.exp (-((x - 1) / 2)) := (Real.exp_neg _).symm
      have hgt : (0.944 : ℝ) < (Real.exp ((x - 1) / 2))⁻¹ := by linarith
      have hepos : 0 < Real.exp ((x - 1) / 2) := Real.exp_pos _
      have hmul : (0.944 : ℝ) * Real.exp ((x - 1) / 2) < 1 := by
        have := mul_lt_mul_of_pos_right hgt hepos
        rwa [inv_mul_cancel₀ hepos.ne'] at this
      linarith
    have hhalf_nn : 0 ≤ Real.exp ((x - 1) / 2) := (Real.exp_pos _).le
    have hsq : Real.exp ((x - 1) / 2) ^ 2 < (1 / 0.944 : ℝ) ^ 2 := by nlinarith
    rw [hsplit]
    nlinarith
  have hepos : 0 < Real.exp x := Real.exp_pos x
  have hinv_lo : (1 / 3.058 : ℝ) < (Real.exp x)⁻¹ := by
    rw [one_div]; exact (inv_lt_inv₀ (by norm_num) hepos).mpr hexp_hi
  have hinv_hi : (Real.exp x)⁻¹ < (1 / 3.017 : ℝ) := by
    rw [one_div]; exact (inv_lt_inv₀ hepos (by norm_num)).mpr hexp_lo
  have hsh_lo : (1.342 : ℝ) < Real.sinh x := by
    rw [Real.sinh_eq, Real.exp_neg]; linarith
  have hsh_hi : Real.sinh x < (1.366 : ℝ) := by
    rw [Real.sinh_eq, Real.exp_neg]; linarith
  have hch_lo : (1.671 : ℝ) < Real.cosh x := by
    rw [Real.cosh_eq, Real.exp_neg]; linarith
  have hch_hi : Real.cosh x < (1.695 : ℝ) := by
    rw [Real.cosh_eq, Real.exp_neg]; linarith
  have hch_pos : 0 < Real.cosh x := Real.cosh_pos x
  have hsh3_lo : (1.342 : ℝ) ^ 3 < Real.sinh x ^ 3 :=
    pow_lt_pow_left₀ hsh_lo (by norm_num) (by norm_num)
  have hsh3_hi : Real.sinh x ^ 3 < (1.366 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hsh_hi (by linarith) (by norm_num)
  unfold barrierSlopeCoeff
  change 2 < √2 * Real.sinh x ^ 3 / Real.cosh x ∧ √2 * Real.sinh x ^ 3 / Real.cosh x < 2.2
  constructor
  · rw [lt_div_iff₀ hch_pos]
    nlinarith
  · rw [div_lt_iff₀ hch_pos]
    nlinarith

/-! ### 4. Topological Jackiw–Rebbi (2+1)D surface modes, area-law count, and slab hybridization -/

/-- **Exact Topological Jackiw–Rebbi (2+1)D Surface Eigenstate Theorem**:
Across a discrete sign-flip barrier `Ω(r_*) = s · Ω₀ · sgn(r_*)` (`s ∈ {+1, -1}`, `Ω₀ > 0`,
`m > 0`, `M₀ = m Ω₀`), the exponentially localized surface mode
`Ψ_{κ_j}(r_*) = exp(-M₀ |r_*|) (1, s)ᵀ` satisfies:
1. Exact radial Dirac equation on BOTH sides `r_* > 0` and `r_* < 0` with exact massless
   (2+1)D eigenvalue `E_{κ_j} = -s · κ_j Ω₀² / r₀`.
2. Exact zero radial current `u* v - v* u = 0` everywhere (trapped surface mode). -/
theorem jackiw_rebbi_surface_mode_exact (m Ω₀ r₀ κ_j s : ℝ)
    (hs : s ^ 2 = 1) (hr₀ : r₀ ≠ 0) :
    let M₀ : ℝ := m * Ω₀
    let E : ℝ := -s * κ_j * Ω₀ ^ 2 / r₀
    let amp : ℝ → ℝ := fun y => Real.exp (-M₀ * |y|)
    (∀ y > 0,
      HasDerivAt amp (-M₀ * amp y) y ∧
      (-M₀ * amp y) * s - (κ_j * Ω₀ ^ 2 / r₀) * (s * amp y) + (s * M₀) * amp y = E * amp y ∧
      -(-M₀ * amp y) - (κ_j * Ω₀ ^ 2 / r₀) * amp y - (s * M₀) * (s * amp y) = E * (s * amp y)) ∧
    (∀ y < 0,
      HasDerivAt amp (M₀ * amp y) y ∧
      (M₀ * amp y) * s - (κ_j * Ω₀ ^ 2 / r₀) * (s * amp y) + (-s * M₀) * amp y = E * amp y ∧
      -(M₀ * amp y) - (κ_j * Ω₀ ^ 2 / r₀) * amp y - (-s * M₀) * (s * amp y) = E * (s * amp y)) ∧
    (∀ y : ℝ,
      star ((↑(amp y) : ℂ)) * (↑(s * amp y) : ℂ) -
        star ((↑(s * amp y) : ℂ)) * (↑(amp y) : ℂ) = 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    have hderiv : HasDerivAt (fun t : ℝ => Real.exp (-(m * Ω₀) * |t|))
        (-(m * Ω₀) * Real.exp (-(m * Ω₀) * |y|)) y := by
      have hloc : (fun t : ℝ => Real.exp (-(m * Ω₀) * |t|)) =ᶠ[nhds y]
          (fun t : ℝ => Real.exp (-(m * Ω₀) * t)) := by
        filter_upwards [lt_mem_nhds hy] with t ht
        rw [abs_of_pos ht]
      have hd : HasDerivAt (fun t : ℝ => Real.exp (-(m * Ω₀) * t))
          (Real.exp (-(m * Ω₀) * y) * (-(m * Ω₀))) y := by
        simpa using ((hasDerivAt_id y).const_mul (-(m * Ω₀))).exp
      rw [abs_of_pos hy]
      simpa [mul_comm] using hd.congr_of_eventuallyEq hloc
    refine ⟨hderiv, ?_, ?_⟩
    · field_simp [hr₀]; ring
    · field_simp [hr₀]
      ring_nf; rw [hs]; ring
  · intro y hy
    have hderiv : HasDerivAt (fun t : ℝ => Real.exp (-(m * Ω₀) * |t|))
        ((m * Ω₀) * Real.exp (-(m * Ω₀) * |y|)) y := by
      have hloc : (fun t : ℝ => Real.exp (-(m * Ω₀) * |t|)) =ᶠ[nhds y]
          (fun t : ℝ => Real.exp ((m * Ω₀) * t)) := by
        filter_upwards [gt_mem_nhds hy] with t ht
        rw [abs_of_neg ht]; ring_nf
      have hd : HasDerivAt (fun t : ℝ => Real.exp ((m * Ω₀) * t))
          (Real.exp ((m * Ω₀) * y) * (m * Ω₀)) y := by
        simpa using ((hasDerivAt_id y).const_mul (m * Ω₀)).exp
      rw [abs_of_neg hy]
      have heq : -(m * Ω₀) * -y = (m * Ω₀) * y := by ring
      rw [heq]
      simpa [mul_comm] using hd.congr_of_eventuallyEq hloc
    refine ⟨hderiv, ?_, ?_⟩
    · field_simp [hr₀]; ring
    · field_simp [hr₀]
      ring_nf; rw [hs]; ring
  · intro y; simp; ring

/-- **Exact Area-Law Surface Mode Count Theorem**:
Summing the Dirac angular degeneracies `2 (2 j + 1) = 4 k` (for `κ_j = ±k`, `k = 1, …, K`)
yields the exact closed form `N_surf(K) = ∑_{k=1}^K 4 k = 2 K (K + 1)`. -/
theorem surface_mode_count_area_law (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, 4 * k) = 2 * K * (K + 1) := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih]
    ring

/-- Strict two-sided **area-law sandwich** for the sub-gap surface mode count `N_surf(K)`
with `K = ⌊m r₀ / Ω₀⌋` on a barrier sphere of radius `r₀ > 0` and area `A₀ = 4 π r₀²`:
`(m² / (2 π Ω₀²)) A₀ - (2 m / Ω₀) r₀ < N_surf(K) ≤ (m² / (2 π Ω₀²)) A₀ + (2 m / Ω₀) r₀`. -/
theorem surface_mode_area_law_sandwich (m Ω₀ r₀ : ℝ) (hΩ₀ : 0 < Ω₀) (hm : 0 < m) (hr₀ : 0 < r₀) :
    let X : ℝ := m * r₀ / Ω₀
    let K : ℕ := Nat.floor X
    let A₀ : ℝ := 4 * π * r₀ ^ 2
    let N_surf : ℝ := (2 * K * (K + 1) : ℕ)
    m ^ 2 / (2 * π * Ω₀ ^ 2) * A₀ - 2 * m * r₀ / Ω₀ < N_surf ∧
    N_surf ≤ m ^ 2 / (2 * π * Ω₀ ^ 2) * A₀ + 2 * m * r₀ / Ω₀ := by
  dsimp only
  set X : ℝ := m * r₀ / Ω₀
  have hXpos : 0 < X := by positivity
  set K : ℕ := Nat.floor X
  have hKle : (K : ℝ) ≤ X := Nat.floor_le hXpos.le
  have hXlt : X < (K : ℝ) + 1 := Nat.lt_floor_add_one X
  have hKnn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have harea : m ^ 2 / (2 * π * Ω₀ ^ 2) * (4 * π * r₀ ^ 2) = 2 * X ^ 2 := by
    have hπ : (π : ℝ) ≠ 0 := pi_ne_zero
    dsimp only [X]
    field_simp [hΩ₀.ne', hπ]; ring
  have hN : ((2 * K * (K + 1) : ℕ) : ℝ) = 2 * (K : ℝ) ^ 2 + 2 * (K : ℝ) := by
    push_cast; ring
  rw [harea, hN]
  have hX2 : 2 * m * r₀ / Ω₀ = 2 * X := by dsimp only [X]; ring
  rw [hX2]
  constructor
  · have hprod : 0 < ((K : ℝ) + X) * ((K : ℝ) + 1 - X) := mul_pos (by linarith) (by linarith)
    nlinarith
  · nlinarith

/-- **Exact Finite-Slab Surface-Mode Hybridization Equivalence**:
Across a finite negative-time layer of tortoise width `L_* > 0` (`M₀ = m Ω₀ > 0`),
for any `|E| < M₀` with `κ = √(M₀² - E²) > 0`, the bound-state pole condition
`coth(κ L_*) = (M₀² + E²) / (M₀² - E²)` is algebraically equivalent to
`E² = M₀² exp(-2 κ L_*)`. -/
theorem slab_hybridization_equivalence {M₀ E κ L : ℝ}
    (hκ : 0 < κ) (hL : 0 < L) (hrel : κ ^ 2 = M₀ ^ 2 - E ^ 2) :
    (Real.cosh (κ * L) / Real.sinh (κ * L) = (M₀ ^ 2 + E ^ 2) / (M₀ ^ 2 - E ^ 2)) ↔
      E ^ 2 = M₀ ^ 2 * Real.exp (-2 * κ * L) := by
  have hκL : 0 < κ * L := mul_pos hκ hL
  have hsh : Real.sinh (κ * L) ≠ 0 := (Real.sinh_pos_iff.mpr hκL).ne'
  have hdiff : M₀ ^ 2 - E ^ 2 ≠ 0 := by rw [← hrel]; exact pow_ne_zero 2 hκ.ne'
  have he : Real.exp (κ * L) ≠ 0 := (Real.exp_pos _).ne'
  have he2 : Real.exp (-2 * κ * L) = (Real.exp (κ * L) ^ 2)⁻¹ := by
    rw [show -2 * κ * L = -(2 * (κ * L)) by ring, Real.exp_neg, two_mul, Real.exp_add, sq]
  rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, he2]
  have hsub_ne : Real.exp (κ * L) ^ 2 - 1 ≠ 0 := by
    have hgt : 1 < Real.exp (κ * L) := Real.one_lt_exp_iff.mpr hκL
    nlinarith
  have hratio : ((Real.exp (κ * L) + (Real.exp (κ * L))⁻¹) / 2) /
      ((Real.exp (κ * L) - (Real.exp (κ * L))⁻¹) / 2) =
      (Real.exp (κ * L) ^ 2 + 1) / (Real.exp (κ * L) ^ 2 - 1) := by
    field_simp [he, hsub_ne]
  rw [hratio]
  constructor
  · intro h
    rw [div_eq_div_iff hsub_ne hdiff] at h
    have hkey : E ^ 2 * Real.exp (κ * L) ^ 2 = M₀ ^ 2 := by nlinarith
    have hesq : Real.exp (κ * L) ^ 2 ≠ 0 := pow_ne_zero 2 he
    field_simp [hesq]
    linarith
  · intro h
    have hesq : Real.exp (κ * L) ^ 2 ≠ 0 := pow_ne_zero 2 he
    have hkey : E ^ 2 * Real.exp (κ * L) ^ 2 = M₀ ^ 2 := by
      field_simp [hesq] at h; linarith
    rw [div_eq_div_iff hsub_ne hdiff]
    nlinarith

/-- **Existence and Uniqueness of Hybridized Sub-Gap Bound States**:
For EVERY `M₀ > 0` and `L_* > 0`, there exists a UNIQUE `κ_* ∈ (0, M₀)` solving
`M₀² - κ_*² = M₀² exp(-2 κ_* L_*)`, yielding a unique symmetric pair of hybridized
surface modes `E = ±E_b` with `E_b = M₀ exp(-κ_* L_*) ∈ (0, M₀)`. -/
theorem slab_hybridized_bound_state_exists_unique {M₀ L : ℝ} (hM₀ : 0 < M₀) (hL : 0 < L) :
    ∃! κ : ℝ, κ ∈ Set.Ioo 0 M₀ ∧ M₀ ^ 2 - κ ^ 2 = M₀ ^ 2 * Real.exp (-2 * κ * L) := by
  let g : ℝ → ℝ := fun y => 1 - y ^ 2 - Real.exp (-2 * M₀ * L * y)
  have hcont : Continuous g := by
    unfold g; fun_prop
  have hg1 : g 1 < 0 := by
    dsimp only [g]
    have hexp : 0 < Real.exp (-2 * M₀ * L * 1) := Real.exp_pos _
    linarith
  have hpos_pt : ∃ y₀ ∈ Set.Ioo (0 : ℝ) 1, 0 < g y₀ := by
    let α : ℝ := 2 * M₀ * L
    have hα : 0 < α := by positivity
    let y₀ : ℝ := min (1 / 2) (α / (2 * (1 + α)))
    have hy0_pos : 0 < y₀ := lt_min (by norm_num) (by positivity)
    have hy0_lt1 : y₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hy0_le_α : y₀ ≤ α / (2 * (1 + α)) := min_le_right _ _
    have hexp_le : Real.exp (-α * y₀) ≤ 1 / (1 + α * y₀) := by
      have h1 : 1 + α * y₀ ≤ Real.exp (α * y₀) := by
        linarith [Real.add_one_le_exp (α * y₀)]
      have hpos1 : 0 < 1 + α * y₀ := by positivity
      rw [show -α * y₀ = -(α * y₀) by ring, Real.exp_neg, one_div]
      exact inv_anti₀ hpos1 h1
    have hg_pos : 0 < g y₀ := by
      dsimp only [g]
      have harg : -2 * M₀ * L * y₀ = -α * y₀ := by dsimp only [α]; ring
      rw [harg]
      have hden : 0 < 1 + α * y₀ := by positivity
      have hbound : y₀ ^ 2 < α * y₀ / (1 + α * y₀) := by
        rw [lt_div_iff₀ hden]
        have h1 : 1 + α * y₀ ≤ 1 + α := by nlinarith
        have h2 : y₀ * (1 + α) ≤ α / 2 := by
          have := mul_le_mul_of_nonneg_right hy0_le_α (by linarith : 0 ≤ 1 + α)
          have hne : (1 + α : ℝ) ≠ 0 := by linarith
          field_simp [hne] at this ⊢
          linarith
        nlinarith
      have hdiff : 1 - 1 / (1 + α * y₀) = α * y₀ / (1 + α * y₀) := by
        field_simp [hden.ne']; ring
      linarith
    exact ⟨y₀, ⟨hy0_pos, hy0_lt1⟩, hg_pos⟩
  rcases hpos_pt with ⟨y₀, hy₀, hgy₀⟩
  have hmem : (0 : ℝ) ∈ Set.Ioo (g 1) (g y₀) := ⟨hg1, hgy₀⟩
  rcases intermediate_value_Ioo' hy₀.2.le hcont.continuousOn hmem with ⟨y, hy, hgy⟩
  have hy_mem : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hy₀.1 hy.1, hy.2⟩
  have hderiv : ∀ t : ℝ, HasDerivAt g (-2 * t + 2 * M₀ * L * Real.exp (-2 * M₀ * L * t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * t) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      convert hp.const_sub 1 using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-2 * M₀ * L * s))
        (Real.exp (-2 * M₀ * L * t) * (-2 * M₀ * L)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-2 * M₀ * L)).exp
    convert h1.sub h2 using 1
    ring
  have hderiv_anti : StrictAnti (fun t : ℝ => -2 * t + 2 * M₀ * L * Real.exp (-2 * M₀ * L * t)) := by
    intro a b hab
    have hc : 0 < 2 * M₀ * L := by positivity
    have harg : -2 * M₀ * L * b < -2 * M₀ * L * a := by nlinarith
    have hexp : Real.exp (-2 * M₀ * L * b) < Real.exp (-2 * M₀ * L * a) :=
      Real.exp_lt_exp.mpr harg
    nlinarith
  have hg_uniq : ∀ y₁ y₂ : ℝ, 0 < y₁ → 0 < y₂ → g y₁ = 0 → g y₂ = 0 → y₁ = y₂ := by
    intro y₁ y₂ h1 h2 hg1' hg2'
    by_contra hne
    wlog hlt : y₁ < y₂ generalizing y₁ y₂
    · exact this y₂ y₁ h2 h1 hg2' hg1' (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
    have hg0 : g 0 = 0 := by simp [g]
    rcases exists_deriv_eq_zero h1 hcont.continuousOn (by rw [hg0, hg1']) with ⟨c₁, hc₁, hdc₁⟩
    rcases exists_deriv_eq_zero hlt hcont.continuousOn (by rw [hg1', hg2']) with ⟨c₂, hc₂, hdc₂⟩
    rw [(hderiv c₁).deriv] at hdc₁
    rw [(hderiv c₂).deriv] at hdc₂
    have hltc : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
    linarith [hderiv_anti hltc]
  refine ⟨M₀ * y, ⟨⟨mul_pos hM₀ hy_mem.1, by nlinarith [hy_mem.2]⟩, ?_⟩, ?_⟩
  · have hgy' : 1 - y ^ 2 = Real.exp (-2 * M₀ * L * y) := by dsimp only [g] at hgy; linarith
    have harg : -2 * (M₀ * y) * L = -2 * M₀ * L * y := by ring
    rw [harg, ← hgy']; ring
  · rintro κ ⟨hκmem, hκeq⟩
    let y' : ℝ := κ / M₀
    have hy'pos : 0 < y' := div_pos hκmem.1 hM₀
    have hgy' : g y' = 0 := by
      dsimp only [g, y']
      have harg : -2 * M₀ * L * (κ / M₀) = -2 * κ * L := by field_simp [hM₀.ne']
      rw [harg]
      have hM2 : M₀ ^ 2 ≠ 0 := pow_ne_zero 2 hM₀.ne'
      have h1 : 1 - (κ / M₀) ^ 2 = (M₀ ^ 2 - κ ^ 2) / M₀ ^ 2 := by field_simp [hM₀.ne']
      rw [h1, hκeq]; field_simp [hM2]; ring
    have heqy : y' = y := hg_uniq y' y hy'pos hy_mem.1 hgy' hgy
    dsimp only [y'] at heqy
    calc κ = M₀ * (κ / M₀) := by field_simp [hM₀.ne']
      _ = M₀ * y := by rw [heqy]

/-! ### 5. Exact unitary barrier scattering, Fabry–Pérot resonances, and Bogoliubov pair creation -/

/-- **Single Sign-Flip Barrier Scattering Theorem (`|E| > M₀ = m Ω₀`)**:
Across a discrete time-reversal barrier where `Ω` flips from `+Ω₀` to `-Ω₀`:
1. Exact reflection amplitude `r_refl = -M₀ / |E|`.
2. Exact probabilities `R(E) = M₀² / E²` and `T(E) = 1 - M₀² / E²`, obeying exact unitarity
   `R(E) + T(E) = 1` with `0 ≤ R(E), T(E) ≤ 1` (no Klein paradox).
3. Massless fermions (`M₀ = 0`) are 100% transparent (`T = 1`, `R = 0`).
4. Exact sign reversal of the current-normalized Dirac mass bilinear `Ψ̄ Ψ / |J|` across the
   barrier: exterior `+M₀ / k` maps to interior `-M₀ / k`. -/
theorem single_barrier_scattering_unitary (E M₀ : ℝ) (hE : M₀ < |E|) (hM₀ : 0 ≤ M₀) :
    let ρ : ℝ := √((|E| - M₀) / (|E| + M₀))
    let r_refl : ℝ := (ρ ^ 2 - 1) / (ρ ^ 2 + 1)
    let t_trans : ℝ := 2 * ρ ^ 2 / (1 + ρ ^ 2)
    let R_prob : ℝ := r_refl ^ 2
    let T_prob : ℝ := (t_trans ^ 2) / ρ ^ 2
    let k : ℝ := √(E ^ 2 - M₀ ^ 2)
    r_refl = -(M₀ / |E|) ∧
    R_prob = M₀ ^ 2 / E ^ 2 ∧
    T_prob = 1 - M₀ ^ 2 / E ^ 2 ∧
    R_prob + T_prob = 1 ∧
    0 ≤ R_prob ∧ R_prob ≤ 1 ∧ 0 ≤ T_prob ∧ T_prob ≤ 1 ∧
    (M₀ = 0 → T_prob = 1 ∧ R_prob = 0) ∧
    (1 - ρ ^ 2) / (2 * ρ) = M₀ / k ∧
    (1 - (ρ ^ 2)⁻¹) / (2 * ρ⁻¹) = -(M₀ / k) := by
  dsimp only
  have hEpos : 0 < |E| := lt_of_le_of_lt hM₀ hE
  have hEne : E ≠ 0 := abs_pos.mp hEpos
  have hsub : 0 < |E| - M₀ := by linarith
  have hadd : 0 < |E| + M₀ := by linarith
  have hE2 : E ^ 2 = |E| ^ 2 := (sq_abs E).symm
  have hρsq : √((|E| - M₀) / (|E| + M₀)) ^ 2 = (|E| - M₀) / (|E| + M₀) :=
    Real.sq_sqrt (div_nonneg hsub.le hadd.le)
  have hρpos : 0 < √((|E| - M₀) / (|E| + M₀)) := Real.sqrt_pos.mpr (div_pos hsub hadd)
  have hr : (√((|E| - M₀) / (|E| + M₀)) ^ 2 - 1) / (√((|E| - M₀) / (|E| + M₀)) ^ 2 + 1) =
      -(M₀ / |E|) := by
    rw [hρsq]; field_simp [hadd.ne', hEpos.ne']; ring
  have hR : ((√((|E| - M₀) / (|E| + M₀)) ^ 2 - 1) / (√((|E| - M₀) / (|E| + M₀)) ^ 2 + 1)) ^ 2 =
      M₀ ^ 2 / E ^ 2 := by
    rw [hr, neg_sq, div_pow, hE2]
  have hT : (2 * √((|E| - M₀) / (|E| + M₀)) ^ 2 / (1 + √((|E| - M₀) / (|E| + M₀)) ^ 2)) ^ 2 /
      √((|E| - M₀) / (|E| + M₀)) ^ 2 = 1 - M₀ ^ 2 / E ^ 2 := by
    rw [hρsq, hE2]
    field_simp [hsub.ne', hadd.ne', hEpos.ne']; ring
  have hsum : M₀ ^ 2 / E ^ 2 + (1 - M₀ ^ 2 / E ^ 2) = 1 := by ring
  have hMleE : M₀ ^ 2 ≤ E ^ 2 := by rw [hE2]; nlinarith
  have hR_le : M₀ ^ 2 / E ^ 2 ≤ 1 := (div_le_one (sq_pos_of_ne_zero hEne)).mpr hMleE
  have hR_nn : 0 ≤ M₀ ^ 2 / E ^ 2 := by positivity
  have hT_nn : 0 ≤ 1 - M₀ ^ 2 / E ^ 2 := by linarith
  have hT_le : 1 - M₀ ^ 2 / E ^ 2 ≤ 1 := by linarith
  have hk_eq : √(E ^ 2 - M₀ ^ 2) = (|E| + M₀) * √((|E| - M₀) / (|E| + M₀)) := by
    have hfac : E ^ 2 - M₀ ^ 2 = (|E| + M₀) ^ 2 * ((|E| - M₀) / (|E| + M₀)) := by
      rw [hE2]; field_simp [hadd.ne']; ring
    rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hadd.le]
  refine ⟨hr, hR, hT, by rw [hR, hT]; exact hsum,
    by rw [hR]; exact hR_nn, by rw [hR]; exact hR_le,
    by rw [hT]; exact hT_nn, by rw [hT]; exact hT_le,
    fun h0 => by rw [hT, hR, h0]; simp, ?_, ?_⟩
  · rw [hρsq, hk_eq]
    field_simp [hadd.ne', hρpos.ne']; ring
  · have hsimp : (1 - (√((|E| - M₀) / (|E| + M₀)) ^ 2)⁻¹) /
        (2 * (√((|E| - M₀) / (|E| + M₀)))⁻¹) =
        -((1 - √((|E| - M₀) / (|E| + M₀)) ^ 2) / (2 * √((|E| - M₀) / (|E| + M₀)))) := by
      field_simp [hρpos.ne']; ring
    rw [hsimp, hρsq, hk_eq]
    field_simp [hadd.ne', hρpos.ne']; ring

/-- Transfer matrix across a negative-time layer (`M = -M₀`) of tortoise width `L_*`
at energy `|E| > M₀` (`k = √(E² - M₀²)`). -/
noncomputable def negativeTimeTransfer (E M₀ k L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos (k * L), -(Real.sin (k * L) / k) * (E - M₀);
     (Real.sin (k * L) / k) * (E + M₀), Real.cos (k * L)]

/-- **Negative-Time Slab Fabry–Pérot Transmission & Resonance Theorem**:
For a negative-time layer of tortoise thickness `L_*` bounded by positive-time layers:
1. The transfer matrix is strictly unimodular: `det(T_slab(L_*)) = 1`.
2. The exact Fabry–Pérot transmission and reflection probabilities
   `T_slab(E) = (1 + (4 E² M₀² / (E² - M₀²)²) sin²(k L_*))⁻¹` and `R_slab = 1 - T_slab`
   satisfy exact unitarity `T_slab + R_slab = 1` with `0 < T_slab ≤ 1`.
3. At every Fabry–Pérot resonance `k L_* = n π` (`n ∈ ℤ`), the negative-time layer is
   **100% transparent** (`T_slab = 1`, `R_slab = 0`). -/
theorem negative_time_slab_fabry_perot (E M₀ k L : ℝ)
    (hk : k > 0) (hshell : k ^ 2 = E ^ 2 - M₀ ^ 2) :
    let den : ℝ := 1 + 4 * E ^ 2 * M₀ ^ 2 / (E ^ 2 - M₀ ^ 2) ^ 2 * Real.sin (k * L) ^ 2
    let T_slab : ℝ := 1 / den
    let R_slab : ℝ := (den - 1) / den
    Matrix.det (negativeTimeTransfer E M₀ k L) = 1 ∧
    Real.cos (k * L) ^ 2 + ((E ^ 2 + M₀ ^ 2) / k ^ 2) ^ 2 * Real.sin (k * L) ^ 2 = den ∧
    0 < T_slab ∧ T_slab ≤ 1 ∧ T_slab + R_slab = 1 ∧
    (∀ n : ℤ, k * L = n * π → T_slab = 1 ∧ R_slab = 0) := by
  dsimp only
  have hk2 : E ^ 2 - M₀ ^ 2 ≠ 0 := by rw [← hshell]; exact pow_ne_zero 2 hk.ne'
  have hden_ge : 1 ≤ 1 + 4 * E ^ 2 * M₀ ^ 2 / (E ^ 2 - M₀ ^ 2) ^ 2 * Real.sin (k * L) ^ 2 := by
    have hnn : 0 ≤ 4 * E ^ 2 * M₀ ^ 2 / (E ^ 2 - M₀ ^ 2) ^ 2 * Real.sin (k * L) ^ 2 := by positivity
    linarith
  have hden_pos : 0 < 1 + 4 * E ^ 2 * M₀ ^ 2 / (E ^ 2 - M₀ ^ 2) ^ 2 * Real.sin (k * L) ^ 2 := by
    linarith
  refine ⟨?_, ?_, div_pos one_pos hden_pos, (div_le_one hden_pos).mpr hden_ge, ?_, ?_⟩
  · simp only [negativeTimeTransfer, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one,
      neg_mul, sub_neg_eq_add]
    have hprod : Real.sin (k * L) / k * (E - M₀) * (Real.sin (k * L) / k * (E + M₀)) =
        Real.sin (k * L) ^ 2 * ((E ^ 2 - M₀ ^ 2) / k ^ 2) := by field_simp [hk.ne']; ring
    rw [hprod, ← hshell, div_self (pow_ne_zero 2 hk.ne'), mul_one]
    have htrig := Real.cos_sq_add_sin_sq (k * L)
    linarith
  · rw [hshell]
    have htrig : Real.cos (k * L) ^ 2 = 1 - Real.sin (k * L) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (k * L)]
    rw [htrig]
    field_simp [hk2]; ring
  · field_simp [hden_pos.ne']; ring
  · intro n hn
    rw [hn, Real.sin_int_mul_pi]
    simp

/-- Binary Shannon / von Neumann entanglement entropy `h_2(x) = -x log x - (1 - x) log (1 - x)`. -/
noncomputable def binaryEntropy (x : ℝ) : ℝ :=
  -x * Real.log x - (1 - x) * Real.log (1 - x)

/-- **Signed-Time Bogoliubov Pair Creation & Entanglement Entropy Theorem**:
When a dynamical collapse drives `Ω(t)` across zero from `+Ω₀` to `-Ω₀` (`Ω₀ > 0`), the
instantaneous Dirac eigenstates of `H_+ = Ω₀² p σ₁ + m Ω₀ σ₃` and `H_- = Ω₀² p σ₁ - m Ω₀ σ₃`
are linked by the exact fermionic Bogoliubov coefficients
`α_p = Ω₀ p / √(Ω₀² p² + m²)` and `β_p = m / √(Ω₀² p² + m²)` obeying:
1. Exact fermionic Bogoliubov unitarity `α_p² + β_p² = 1`.
2. Exact space–time duality identity `β_p² = M₀² / E_p² = R(E_p)`.
3. Exact Parker conformal invariance: `β_p = 0` when `m = 0`.
4. Single-mode entanglement entropy `S_EE(p) = binaryEntropy (β_p²)` obeys `0 ≤ S_EE(p) ≤ log 2`
   and attains its exact maximum `log 2` at the resonance `Ω₀ p = m` (`E_p = √2 m Ω₀`). -/
theorem signed_time_bogoliubov_and_entropy (Ω₀ p m : ℝ)
    (hΩ₀ : 0 < Ω₀) (hp : 0 < p) (_hm : 0 ≤ m) :
    let rad : ℝ := √(Ω₀ ^ 2 * p ^ 2 + m ^ 2)
    let α_p : ℝ := Ω₀ * p / rad
    let β_p : ℝ := m / rad
    let E_p : ℝ := Ω₀ * rad
    α_p ^ 2 + β_p ^ 2 = 1 ∧
    β_p ^ 2 = (m * Ω₀) ^ 2 / E_p ^ 2 ∧
    (m = 0 → β_p = 0) ∧
    0 ≤ binaryEntropy (β_p ^ 2) ∧
    binaryEntropy (β_p ^ 2) ≤ Real.log 2 ∧
    (Ω₀ * p = m → binaryEntropy (β_p ^ 2) = Real.log 2) := by
  dsimp only
  have hrad_pos : 0 < √(Ω₀ ^ 2 * p ^ 2 + m ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hrad_sq : √(Ω₀ ^ 2 * p ^ 2 + m ^ 2) ^ 2 = Ω₀ ^ 2 * p ^ 2 + m ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hsum : (Ω₀ * p / √(Ω₀ ^ 2 * p ^ 2 + m ^ 2)) ^ 2 +
      (m / √(Ω₀ ^ 2 * p ^ 2 + m ^ 2)) ^ 2 = 1 := by
    rw [div_pow, div_pow, hrad_sq]
    have hden : Ω₀ ^ 2 * p ^ 2 + m ^ 2 ≠ 0 := by positivity
    field_simp [hden]
  have hdual : (m / √(Ω₀ ^ 2 * p ^ 2 + m ^ 2)) ^ 2 =
      (m * Ω₀) ^ 2 / (Ω₀ * √(Ω₀ ^ 2 * p ^ 2 + m ^ 2)) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow]
    field_simp [hΩ₀.ne', hrad_pos.ne']
  set x : ℝ := (m / √(Ω₀ ^ 2 * p ^ 2 + m ^ 2)) ^ 2
  have hx_nn : 0 ≤ x := by positivity
  have hx_lt1 : x < 1 := by
    have hαpos : 0 < (Ω₀ * p / √(Ω₀ ^ 2 * p ^ 2 + m ^ 2)) ^ 2 := by positivity
    linarith
  have h1mx_pos : 0 < 1 - x := by linarith
  have hent_nn : 0 ≤ binaryEntropy x := by
    unfold binaryEntropy
    have ht1 : 0 ≤ -x * Real.log x := by
      rcases eq_or_lt_of_le hx_nn with hx0 | hxpos
      · rw [← hx0]; simp
      · have hlog : Real.log x ≤ 0 := Real.log_nonpos hxpos.le hx_lt1.le
        nlinarith
    have ht2 : 0 ≤ -(1 - x) * Real.log (1 - x) := by
      have hlog : Real.log (1 - x) ≤ 0 := Real.log_nonpos h1mx_pos.le (by linarith)
      nlinarith
    linarith
  have hent_le : binaryEntropy x ≤ Real.log 2 := by
    unfold binaryEntropy
    rcases eq_or_lt_of_le hx_nn with hx0 | hxpos
    · rw [← hx0]
      simp only [neg_zero, Real.log_zero, mul_zero, sub_zero, Real.log_one, sub_self]
      exact le_of_lt (Real.log_pos (by norm_num))
    · have h1 : Real.log (1 / (2 * x)) ≤ 1 / (2 * x) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h2 : Real.log (1 / (2 * (1 - x))) ≤ 1 / (2 * (1 - x)) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hlog1 : Real.log (1 / (2 * x)) = -Real.log 2 - Real.log x := by
        rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hxpos.ne']; ring
      have hlog2 : Real.log (1 / (2 * (1 - x))) = -Real.log 2 - Real.log (1 - x) := by
        rw [one_div, Real.log_inv, Real.log_mul (by norm_num) h1mx_pos.ne']; ring
      rw [hlog1] at h1
      rw [hlog2] at h2
      have hm1 : x * (-Real.log 2 - Real.log x) ≤ x * (1 / (2 * x) - 1) :=
        mul_le_mul_of_nonneg_left h1 hxpos.le
      have hm2 : (1 - x) * (-Real.log 2 - Real.log (1 - x)) ≤
          (1 - x) * (1 / (2 * (1 - x)) - 1) :=
        mul_le_mul_of_nonneg_left h2 h1mx_pos.le
      have hr1 : x * (1 / (2 * x) - 1) = 1 / 2 - x := by field_simp [hxpos.ne']
      have hr2 : (1 - x) * (1 / (2 * (1 - x)) - 1) = x - 1 / 2 := by
        field_simp [h1mx_pos.ne']; ring
      rw [hr1] at hm1; rw [hr2] at hm2
      linarith
  refine ⟨hsum, hdual, fun h0 => by simp [h0], hent_nn, hent_le, ?_⟩
  intro hres
  have hx_half : x = 1 / 2 := by
    dsimp only [x]
    rw [div_pow, hrad_sq, show Ω₀ ^ 2 * p ^ 2 = (Ω₀ * p) ^ 2 by ring, hres]
    have hm_pos : 0 < m := by linarith [mul_pos hΩ₀ hp]
    field_simp [hm_pos.ne']; norm_num
  rw [hx_half]
  unfold binaryEntropy
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, one_div, Real.log_inv]
  ring

/-- **Finite-Time Unitary Information Return Ceiling on the Occupied Dual Lattice**:
For a horizonless torsion star of radius `R > 0` on the discrete dual lattice (`N > 4`),
every occupied site satisfies `|Ω| ≥ sin δ_N > 0`, so:
1. The round-trip coordinate return time across diameter `2 R` is strictly bounded above by
   `2 R / (c sin² δ_N) < ∞`.
2. Every propagating mode with energy `|E| > m sin δ_N` (`m ≥ 0`) has strictly positive
   barrier escape transmission `T(E) = 1 - (m sin δ_N)² / E² > 0`. -/
theorem torsion_star_unitary_return_ceiling {N : ℕ} {c R m E Ω : ℝ}
    (hN : 4 < N) (hc : 0 < c) (hR : 0 < R) (hm : 0 ≤ m)
    (hΩ : Real.sin (deltaN N) ≤ |Ω|)
    (hE : m * Real.sin (deltaN N) < |E|) :
    2 * R / (c * Ω ^ 2) ≤ 2 * R / (c * Real.sin (deltaN N) ^ 2) ∧
    0 < 1 - (m * Real.sin (deltaN N)) ^ 2 / E ^ 2 := by
  refine ⟨lattice_coordinate_delay_finite hN hc (by linarith) hΩ, ?_⟩
  have hfl : 0 < Real.sin (deltaN N) := lattice_floor_pos hN
  have hEpos : 0 < |E| := lt_of_le_of_lt (mul_nonneg hm hfl.le) hE
  have hsq : (m * Real.sin (deltaN N)) ^ 2 < E ^ 2 := by
    rw [← sq_abs E]
    have hnn : 0 ≤ m * Real.sin (deltaN N) := mul_nonneg hm hfl.le
    nlinarith
  have hlt1 : (m * Real.sin (deltaN N)) ^ 2 / E ^ 2 < 1 :=
    (div_lt_one (sq_pos_of_ne_zero (abs_pos.mp hEpos))).mpr hsq
  linarith

end DoubleSpacetimeTheory
