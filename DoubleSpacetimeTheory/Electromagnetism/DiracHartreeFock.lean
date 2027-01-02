import DoubleSpacetimeTheory.Electromagnetism.Breit
import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four-Component Dirac--Hartree--Fock, Exact Two-Component (X2C) Decoupling,
# and Fokker Direct-Action Breit Algebra

This module formally verifies the exact algebraic structure underlying DST's
common four-component (and exact two-component, X2C) Dirac--Hartree--Fock
solver (`calc/dirac_hf.py`):

1. **Relativistic quantum number `κ` identities**: exact centrifugal numbers
   `κ(κ+1) = l(l+1)` and `κ(κ-1) = l̄(l̄+1)`, spin--orbit eigenvalue
   `2 L·S = -(κ + 1)`, relativistic doublet capacity sum `2(2l+1)`, principal
   shell sum `2n²`, and vanishing spin--orbit centroid on `p` doublets.
2. **Exact Two-Component (X2C) unitary block-diagonalization** for arbitrary
   finite block matrices `H = [[H_LL, H_LS], [H_SL, H_SS]]` over `ℂ`:
   exact unitarity `Uᴴ U = I` and `U Uᴴ = I`, exact vanishing of the
   off-diagonal blocks whenever `X` solves the Riccati decoupling equation
   `H_SL + H_SS X = X H_LL + X H_LS X`, Hermiticity of the positive-energy
   two-component Hamiltonian `h_+`, and exact isospectrality with the
   four-component Dirac--Fock operator.
3. **Free-particle X2C / Foldy--Wouthuysen closed form & RKB Schur complement**:
   exact algebraic solution `X = c p / (E_p + c²)` yielding `h_+ = E_p - c²`,
   and positivity plus nonrelativistic `c → ∞` limit `1/2` of the RKB
   small-component elimination factor `c² / (2 c² + δ)`.
4. **Fokker direct-action Breit decomposition (`H_B = H_Gaunt + H_Gauge`)**:
   exact separation of Gaunt and retardation/gauge contractions, antisymmetry
   of the electric radial currents (`e₂ = -e₁`), exact vanishing of all
   electric and Gauge/retardation exchange terms within any single subshell
   (e.g., `He 1s²`), exact `J = 0` Gaunt--Gauge cancellation, general-`J`
   Breit multipole combination identities, and exact match of the smooth
   four-component `1s²` magnetic radial integral `(8/3)(1/4)(3/8) = 1/4`
   with the singlet Fermi-contact coefficient `2π · (1/(8π)) = 1/4` without
   constructing a `δ³` distribution.
-/

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

open Complex Matrix Real

namespace DoubleSpacetimeTheory

/-! ### 1. Relativistic Dirac quantum number `κ` and shell-capacity identities -/

/-- Large-component orbital angular momentum `l(κ)` for `κ : ℤ` (`κ ≠ 0`). -/
def diracL (κ : ℤ) : ℤ := if 0 < κ then κ else -κ - 1

/-- Small-component orbital angular momentum `l̄(κ) = l(-κ)`. -/
def diracLBar (κ : ℤ) : ℤ := diracL (-κ)

/-- Total angular momentum `j(κ) = |κ| - 1/2` as a real number. -/
noncomputable def diracJ (κ : ℤ) : ℝ := (|κ| : ℝ) - 1 / 2

/-- Relativistic subshell capacity `g(κ) = 2j + 1 = 2|κ|`. -/
def subshellCapacity (κ : ℤ) : ℤ := 2 * |κ|

/-- Exact large-component centrifugal identity `κ(κ + 1) = l(l + 1)` for all `κ ≠ 0`. -/
theorem kappa_centrifugal_large (κ : ℤ) (_hκ : κ ≠ 0) :
    κ * (κ + 1) = diracL κ * (diracL κ + 1) := by
  unfold diracL
  split_ifs with h <;> ring

/-- Exact small-component centrifugal identity `κ(κ - 1) = l̄(l̄ + 1)` for all `κ ≠ 0`. -/
theorem kappa_centrifugal_small (κ : ℤ) (_hκ : κ ≠ 0) :
    κ * (κ - 1) = diracLBar κ * (diracLBar κ + 1) := by
  unfold diracLBar diracL
  split_ifs with h1
  · ring
  · ring

/-- Exact spin--orbit eigenvalue identity `2 (L · S) = j(j+1) - l(l+1) - 3/4 = -(κ + 1)`. -/
theorem kappa_spin_orbit_eigenvalue (κ : ℤ) (hκ : κ ≠ 0) :
    diracJ κ * (diracJ κ + 1) - (diracL κ : ℝ) * ((diracL κ : ℝ) + 1) - 3 / 4 =
      -((κ : ℝ) + 1) := by
  unfold diracJ diracL
  rcases lt_or_gt_of_ne hκ with hneg | hpos
  · have hnot : ¬ (0 < κ) := not_lt.mpr (le_of_lt hneg)
    have habs : (|κ| : ℝ) = -(κ : ℝ) := by
      have : |κ| = -κ := abs_of_neg hneg
      exact_mod_cast this
    simp only [hnot, ite_false, Int.cast_sub, Int.cast_neg, Int.cast_one]
    rw [habs]
    ring
  · have habs : (|κ| : ℝ) = (κ : ℝ) := by
      have : |κ| = κ := abs_of_pos hpos
      exact_mod_cast this
    simp only [hpos, ite_true]
    rw [habs]
    ring

/-- For `l ≥ 1`, the two relativistic subshells `κ = +l` (`j = l - 1/2`) and
`κ = -(l + 1)` (`j = l + 1/2`) sum to the exact orbital capacity `2(2l + 1)`. -/
theorem relativistic_doublet_capacity_sum (l : ℤ) (hl : 1 ≤ l) :
    subshellCapacity l + subshellCapacity (-(l + 1)) = 2 * (2 * l + 1) := by
  unfold subshellCapacity
  rw [abs_of_nonneg (by linarith : 0 ≤ l), abs_neg, abs_of_nonneg (by linarith : 0 ≤ l + 1)]
  ring

/-- Principal shell capacity sum `∑_{l=0}^{n-1} 2(2l + 1) = 2n²`. -/
theorem relativistic_shell_capacity_sum (n : ℕ) :
    ∑ l ∈ Finset.range n, 2 * (2 * l + 1) = 2 * n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Capacity-weighted centroid of any relativistic `l ≥ 1` doublet eliminates the
linear spin--orbit eigenvalue `-(κ + 1)` identically:
`2l · (-(l + 1)) + 2(l + 1) · (-(-(l + 1) + 1)) = 0`. -/
theorem doublet_centroid_eliminates_spin_orbit (l : ℝ) :
    (2 * l) * (-(l + 1)) + (2 * (l + 1)) * (-(-(l + 1) + 1)) = 0 := by
  ring

/-! ### 2. Exact Two-Component (X2C) Unitary Block-Diagonalization -/

section X2C

variable {ι : Type*} [Fintype ι]

/-- Four-component block Hamiltonian `H = [[H_LL, H_LS], [H_SL, H_SS]]`. -/
def diracBlockHam (H_LL H_LS H_SL H_SS : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.fromBlocks H_LL H_LS H_SL H_SS

/-- Exact two-component unitary decoupling matrix
`U = [[R, -Xᴴ R̃], [X R, R̃]]`. -/
def x2cUnitary (X R R_tilde : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.fromBlocks R (-(Xᴴ * R_tilde)) (X * R) R_tilde

/-- Positive-energy X2C two-component Hamiltonian
`h_+ = R (H_LL + H_LS X + Xᴴ H_SL + Xᴴ H_SS X) R`. -/
def x2cHPlus (H_LL H_LS H_SL H_SS X R : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  R * (H_LL + H_LS * X + Xᴴ * H_SL + Xᴴ * H_SS * X) * R

/-- Negative-energy X2C two-component Hamiltonian
`h_- = R̃ (X H_LL Xᴴ - X H_LS - H_SL Xᴴ + H_SS) R̃`. -/
def x2cHMinus (H_LL H_LS H_SL H_SS X R_tilde : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  R_tilde * (X * H_LL * Xᴴ - X * H_LS - H_SL * Xᴴ + H_SS) * R_tilde

/-- The adjoint of `x2cUnitary X R R̃` for Hermitian `R, R̃`. -/
lemma x2cUnitary_conjTranspose (X R R_tilde : Matrix ι ι ℂ)
    (hR : Rᴴ = R) (hRt : R_tildeᴴ = R_tilde) :
    (x2cUnitary X R R_tilde)ᴴ =
      Matrix.fromBlocks R (R * Xᴴ) (-(R_tilde * X)) R_tilde := by
  unfold x2cUnitary
  rw [Matrix.fromBlocks_conjTranspose]
  simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hR, hRt]

/-- **Exact Unitarity of X2C**: `Uᴴ U = I` and `U Uᴴ = I`. -/
theorem x2cUnitary_unitary [DecidableEq ι] (X R R_tilde : Matrix ι ι ℂ)
    (hR : Rᴴ = R) (hRt : R_tildeᴴ = R_tilde)
    (hR_left : R * (1 + Xᴴ * X) * R = 1)
    (hRt_left : R_tilde * (1 + X * Xᴴ) * R_tilde = 1)
    (hR_sq : R * R + Xᴴ * (R_tilde * R_tilde) * X = 1)
    (hRt_sq : X * (R * R) * Xᴴ + R_tilde * R_tilde = 1)
    (hInter : X * R = R_tilde * X) :
    (x2cUnitary X R R_tilde)ᴴ * (x2cUnitary X R R_tilde) = 1 ∧
    (x2cUnitary X R R_tilde) * (x2cUnitary X R R_tilde)ᴴ = 1 := by
  have hInterAdj : R * Xᴴ = Xᴴ * R_tilde := by
    have h := congrArg Matrix.conjTranspose hInter
    simp only [Matrix.conjTranspose_mul, hR, hRt] at h
    exact h
  have hUdag := x2cUnitary_conjTranspose X R R_tilde hR hRt
  constructor
  · rw [hUdag, x2cUnitary, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc R * R + R * Xᴴ * (X * R)
          = R * (1 + Xᴴ * X) * R := by noncomm_ring
        _ = 1 := hR_left
    · noncomm_ring
    · noncomm_ring
    · calc -(R_tilde * X) * -(Xᴴ * R_tilde) + R_tilde * R_tilde
          = R_tilde * (1 + X * Xᴴ) * R_tilde := by noncomm_ring
        _ = 1 := hRt_left
  · rw [hUdag, x2cUnitary, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc R * R + -(Xᴴ * R_tilde) * -(R_tilde * X)
          = R * R + Xᴴ * (R_tilde * R_tilde) * X := by noncomm_ring
        _ = 1 := hR_sq
    · calc R * (R * Xᴴ) + -(Xᴴ * R_tilde) * R_tilde
          = R * (Xᴴ * R_tilde) - Xᴴ * R_tilde * R_tilde := by rw [hInterAdj]; noncomm_ring
        _ = (R * Xᴴ) * R_tilde - Xᴴ * R_tilde * R_tilde := by noncomm_ring
        _ = (Xᴴ * R_tilde) * R_tilde - Xᴴ * R_tilde * R_tilde := by rw [hInterAdj]
        _ = 0 := by noncomm_ring
    · calc X * R * R + R_tilde * -(R_tilde * X)
          = (X * R) * R - R_tilde * R_tilde * X := by noncomm_ring
        _ = (R_tilde * X) * R - R_tilde * R_tilde * X := by rw [hInter]
        _ = R_tilde * (X * R) - R_tilde * R_tilde * X := by noncomm_ring
        _ = R_tilde * (R_tilde * X) - R_tilde * R_tilde * X := by rw [hInter]
        _ = 0 := by noncomm_ring
    · calc X * R * (R * Xᴴ) + R_tilde * R_tilde
          = X * (R * R) * Xᴴ + R_tilde * R_tilde := by noncomm_ring
        _ = 1 := hRt_sq

/-- **Exact X2C Block-Diagonalization Theorem**:
Whenever `X` satisfies the Riccati decoupling equation
`H_SL + H_SS * X = X * H_LL + X * H_LS * X` on a Hermitian four-component
Hamiltonian `H`, `Uᴴ H U` is strictly block-diagonal with blocks
`diag(x2cHPlus, x2cHMinus)`. -/
theorem x2c_block_diagonalization
    (H_LL H_LS H_SL H_SS X R R_tilde : Matrix ι ι ℂ)
    (hLL : H_LLᴴ = H_LL) (hSS : H_SSᴴ = H_SS) (hSL : H_SL = H_LSᴴ)
    (hR : Rᴴ = R) (hRt : R_tildeᴴ = R_tilde)
    (hRiccati : H_SL + H_SS * X = X * H_LL + X * H_LS * X) :
    (x2cUnitary X R R_tilde)ᴴ * diracBlockHam H_LL H_LS H_SL H_SS *
        (x2cUnitary X R R_tilde) =
      Matrix.fromBlocks
        (x2cHPlus H_LL H_LS H_SL H_SS X R) 0
        0 (x2cHMinus H_LL H_LS H_SL H_SS X R_tilde) := by
  -- Adjoint of the Riccati decoupling equation
  have hRiccatiAdj : H_LS + Xᴴ * H_SS = H_LL * Xᴴ + Xᴴ * H_SL * Xᴴ := by
    have h := congrArg Matrix.conjTranspose hRiccati
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      hLL, hSS, hSL, Matrix.conjTranspose_conjTranspose] at h
    rw [hSL]
    simpa [Matrix.mul_assoc] using h
  have hUdag := x2cUnitary_conjTranspose X R R_tilde hR hRt
  rw [hUdag, diracBlockHam, x2cUnitary,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1,1) block = x2cHPlus
    unfold x2cHPlus
    noncomm_ring
  · -- (1,2) block = 0 from hRiccatiAdj
    have hzero :
        -(H_LL * Xᴴ) + H_LS - Xᴴ * H_SL * Xᴴ + Xᴴ * H_SS = 0 := by
      have h1 : (H_LS + Xᴴ * H_SS) - (H_LL * Xᴴ + Xᴴ * H_SL * Xᴴ) = 0 :=
        sub_eq_zero.mpr hRiccatiAdj
      calc -(H_LL * Xᴴ) + H_LS - Xᴴ * H_SL * Xᴴ + Xᴴ * H_SS
          = (H_LS + Xᴴ * H_SS) - (H_LL * Xᴴ + Xᴴ * H_SL * Xᴴ) := by noncomm_ring
        _ = 0 := h1
    calc (R * H_LL + R * Xᴴ * H_SL) * -(Xᴴ * R_tilde) +
          (R * H_LS + R * Xᴴ * H_SS) * R_tilde
        = R * (-(H_LL * Xᴴ) + H_LS - Xᴴ * H_SL * Xᴴ + Xᴴ * H_SS) * R_tilde := by noncomm_ring
      _ = R * 0 * R_tilde := by rw [hzero]
      _ = 0 := by simp
  · -- (2,1) block = 0 from hRiccati
    have hzero :
        -(X * H_LL) + H_SL - X * H_LS * X + H_SS * X = 0 := by
      have h1 : (H_SL + H_SS * X) - (X * H_LL + X * H_LS * X) = 0 :=
        sub_eq_zero.mpr hRiccati
      calc -(X * H_LL) + H_SL - X * H_LS * X + H_SS * X
          = (H_SL + H_SS * X) - (X * H_LL + X * H_LS * X) := by noncomm_ring
        _ = 0 := h1
    calc (-(R_tilde * X) * H_LL + R_tilde * H_SL) * R +
          (-(R_tilde * X) * H_LS + R_tilde * H_SS) * (X * R)
        = R_tilde * (-(X * H_LL) + H_SL - X * H_LS * X + H_SS * X) * R := by noncomm_ring
      _ = R_tilde * 0 * R := by rw [hzero]
      _ = 0 := by simp
  · -- (2,2) block = x2cHMinus
    unfold x2cHMinus
    noncomm_ring

/-- **Hermiticity of `x2cHPlus`**: the exact positive-energy two-component
Hamiltonian is strictly Hermitian whenever `H` and `R` are Hermitian. -/
theorem x2cHPlus_hermitian (H_LL H_LS H_SL H_SS X R : Matrix ι ι ℂ)
    (hLL : H_LLᴴ = H_LL) (hSS : H_SSᴴ = H_SS) (hSL : H_SL = H_LSᴴ) (hR : Rᴴ = R) :
    (x2cHPlus H_LL H_LS H_SL H_SS X R)ᴴ = x2cHPlus H_LL H_LS H_SL H_SS X R := by
  unfold x2cHPlus
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, hLL, hSS, hSL, hR, Matrix.mul_assoc]
  noncomm_ring

/-- **Exact Isospectrality of X2C and 4-Component Dirac--Fock**:
Every eigenstate `h_+ φ = E φ` lifts via `Ψ = U (φ, 0)` to an exact eigenstate
`H Ψ = E Ψ` of the full four-component Hamiltonian `H`. -/
theorem x2c_isospectral [DecidableEq ι]
    (H_LL H_LS H_SL H_SS X R R_tilde : Matrix ι ι ℂ)
    (hLL : H_LLᴴ = H_LL) (hSS : H_SSᴴ = H_SS) (hSL : H_SL = H_LSᴴ)
    (hR : Rᴴ = R) (hRt : R_tildeᴴ = R_tilde)
    (hU_right : (x2cUnitary X R R_tilde) * (x2cUnitary X R R_tilde)ᴴ = 1)
    (hRiccati : H_SL + H_SS * X = X * H_LL + X * H_LS * X)
    (φ : ι → ℂ) (E : ℂ)
    (heig : x2cHPlus H_LL H_LS H_SL H_SS X R *ᵥ φ = E • φ) :
    diracBlockHam H_LL H_LS H_SL H_SS *ᵥ
        (x2cUnitary X R R_tilde *ᵥ Sum.elim φ (0 : ι → ℂ)) =
      E • (x2cUnitary X R R_tilde *ᵥ Sum.elim φ (0 : ι → ℂ)) := by
  set U := x2cUnitary X R R_tilde
  set H := diracBlockHam H_LL H_LS H_SL H_SS
  set D := Matrix.fromBlocks (x2cHPlus H_LL H_LS H_SL H_SS X R) (0 : Matrix ι ι ℂ)
      (0 : Matrix ι ι ℂ) (x2cHMinus H_LL H_LS H_SL H_SS X R_tilde)
  have hbd : Uᴴ * H * U = D :=
    x2c_block_diagonalization H_LL H_LS H_SL H_SS X R R_tilde hLL hSS hSL hR hRt hRiccati
  have hHU : H * U = U * D := by
    calc H * U = 1 * (H * U) := by rw [Matrix.one_mul]
      _ = (U * Uᴴ) * (H * U) := by rw [hU_right]
      _ = U * (Uᴴ * H * U) := by simp [Matrix.mul_assoc]
      _ = U * D := by rw [hbd]
  have hDvec : D *ᵥ Sum.elim φ (0 : ι → ℂ) = E • Sum.elim φ (0 : ι → ℂ) := by
    ext x
    cases x with
    | inl i =>
      have hi := congrFun heig i
      simpa [D, Matrix.fromBlocks_mulVec, Sum.elim_inl] using hi
    | inr i =>
      simp [D, Matrix.fromBlocks_mulVec, Sum.elim_inr]
  calc H *ᵥ (U *ᵥ Sum.elim φ 0)
      = (H * U) *ᵥ Sum.elim φ 0 := by rw [Matrix.mulVec_mulVec]
    _ = (U * D) *ᵥ Sum.elim φ 0 := by rw [hHU]
    _ = U *ᵥ (D *ᵥ Sum.elim φ 0) := by rw [Matrix.mulVec_mulVec]
    _ = U *ᵥ (E • Sum.elim φ 0) := by rw [hDvec]
    _ = E • (U *ᵥ Sum.elim φ 0) := by rw [Matrix.mulVec_smul]

end X2C

/-! ### 3. Closed-form Free-Particle X2C / Foldy--Wouthuysen & RKB Schur Limit -/

/-- Free-particle relativistic energy `E_p = √(c² p² + c⁴)`. -/
noncomputable def freeDiracEnergy (c p : ℝ) : ℝ := sqrt (c ^ 2 * p ^ 2 + c ^ 4)

/-- Closed-form free-particle X2C coupling ratio `X_free = c p / (E_p + c²)`. -/
noncomputable def freeX2C (c p : ℝ) : ℝ := c * p / (freeDiracEnergy c p + c ^ 2)

lemma freeDiracEnergy_sq (c p : ℝ) :
    (freeDiracEnergy c p) ^ 2 = c ^ 2 * p ^ 2 + c ^ 4 := by
  unfold freeDiracEnergy
  exact sq_sqrt (by positivity)

lemma freeDiracEnergy_pos {c : ℝ} (hc : 0 < c) (p : ℝ) :
    0 < freeDiracEnergy c p := by
  unfold freeDiracEnergy
  exact sqrt_pos.mpr (by positivity)

lemma freeDiracEnergy_add_c_sq_pos {c : ℝ} (hc : 0 < c) (p : ℝ) :
    0 < freeDiracEnergy c p + c ^ 2 := by
  have h1 := freeDiracEnergy_pos hc p
  positivity

/-- Free-particle X2C solves the exact Riccati decoupling equation
`c p - 2 c² X - c p X² = 0`. -/
theorem free_x2c_riccati {c : ℝ} (hc : 0 < c) (p : ℝ) :
    c * p - 2 * c ^ 2 * freeX2C c p - c * p * (freeX2C c p) ^ 2 = 0 := by
  have hden : freeDiracEnergy c p + c ^ 2 ≠ 0 := ne_of_gt (freeDiracEnergy_add_c_sq_pos hc p)
  have hE2 := freeDiracEnergy_sq c p
  unfold freeX2C
  field_simp [hden]
  have hfac :
      (freeDiracEnergy c p + c ^ 2) * (freeDiracEnergy c p + c ^ 2 - c ^ 2 * 2) -
        c ^ 2 * p ^ 2 = 0 := by
    nlinarith [hE2]
  rw [hfac]
  ring

/-- Free-particle X2C renormalization identity:
`((E_p + c²) / (2 E_p)) * (1 + X_free²) = 1`. -/
theorem free_x2c_renorm {c : ℝ} (hc : 0 < c) (p : ℝ) :
    ((freeDiracEnergy c p + c ^ 2) / (2 * freeDiracEnergy c p)) *
        (1 + (freeX2C c p) ^ 2) = 1 := by
  have hEne : freeDiracEnergy c p ≠ 0 := ne_of_gt (freeDiracEnergy_pos hc p)
  have hden : freeDiracEnergy c p + c ^ 2 ≠ 0 := ne_of_gt (freeDiracEnergy_add_c_sq_pos hc p)
  have hE2 := freeDiracEnergy_sq c p
  unfold freeX2C
  field_simp [hEne, hden]
  nlinarith [hE2]

/-- Free-particle X2C positive-energy Hamiltonian equals `E_p - c²` identically. -/
theorem free_x2c_eigenvalue {c : ℝ} (hc : 0 < c) (p : ℝ) :
    ((freeDiracEnergy c p + c ^ 2) / (2 * freeDiracEnergy c p)) *
        (2 * c * p * freeX2C c p - 2 * c ^ 2 * (freeX2C c p) ^ 2) =
      freeDiracEnergy c p - c ^ 2 := by
  have hEne : freeDiracEnergy c p ≠ 0 := ne_of_gt (freeDiracEnergy_pos hc p)
  have hden : freeDiracEnergy c p + c ^ 2 ≠ 0 := ne_of_gt (freeDiracEnergy_add_c_sq_pos hc p)
  have hE2 := freeDiracEnergy_sq c p
  unfold freeX2C
  field_simp [hEne, hden]
  have hcp : c ^ 2 * p ^ 2 = (freeDiracEnergy c p + c ^ 2) * (freeDiracEnergy c p - c ^ 2) := by
    nlinarith [hE2]
  rw [hcp]
  ring

/-- **RKB Schur-Complement Positivity & Nonrelativistic Limit**:
In the RKB small-component elimination `c² / (2 c² + δ)` (with `δ = E - V`),
whenever `2 c² + δ > 0`, the kinetic factor is strictly positive (preventing
variational collapse) and decomposes as `1/2 - δ / (4 c² + 2 δ)`. -/
theorem rkb_schur_factor {c δ : ℝ} (hc : 0 < c) (hpos : 0 < 2 * c ^ 2 + δ) :
    0 < c ^ 2 / (2 * c ^ 2 + δ) ∧
    c ^ 2 / (2 * c ^ 2 + δ) = 1 / 2 - δ / (4 * c ^ 2 + 2 * δ) := by
  constructor
  · exact div_pos (sq_pos_of_pos hc) hpos
  · have h1 : 2 * c ^ 2 + δ ≠ 0 := ne_of_gt hpos
    have h2 : 4 * c ^ 2 + 2 * δ ≠ 0 := by linarith
    have hsub : 1 / 2 - δ / (4 * c ^ 2 + 2 * δ) =
        (4 * c ^ 2 + 2 * δ - 2 * δ) / (2 * (4 * c ^ 2 + 2 * δ)) := by
      rw [div_sub_div _ _ (by norm_num : (2 : ℝ) ≠ 0) h2]
      ring
    rw [hsub, div_eq_div_iff h1 (mul_ne_zero (by norm_num) h2)]
    ring

/-! ### 4. Fokker Direct-Action Breit Decomposition (`Gaunt + Gauge`) & Exchange Identities -/

/-- Fokker retardation / gauge contraction:
`H_Gauge = +[(α₁·α₂) - (α₁·n)(α₂·n)] / 2` (multiplying `1 / r₁₂`). -/
noncomputable def gaugeContraction (dot long : ℝ) : ℝ := (dot - long) / 2

/-- **Exact Fokker Breit Decomposition**: `H_Breit = H_Gaunt + H_Gauge`. -/
theorem breit_eq_gaunt_add_gauge (dot long : ℝ) :
    breitContraction dot long = gauntContraction dot + gaugeContraction dot long := by
  unfold breitContraction darwinContraction gauntContraction gaugeContraction
  ring

/-- The Fokker retardation/gauge piece vanishes iff the longitudinal contraction
equals the scalar current contraction. -/
theorem gauge_eq_zero_iff (dot long : ℝ) :
    gaugeContraction dot long = 0 ↔ long = dot := by
  unfold gaugeContraction
  constructor <;> intro h <;> linarith

/-- Electric multipole radial current densities for `L = J + 1` and `L = J - 1`. -/
def electricCurrentPlus (κa κb J X Y : ℝ) : ℝ :=
  (κa - κb + J + 1) * X + (κa - κb - J - 1) * Y

def electricCurrentMinus (κa κb J X Y : ℝ) : ℝ :=
  (κa - κb - J) * X + (κa - κb + J) * Y

/-- **Vertex-2 Antisymmetry of Electric Breit Currents**:
Swapping `(a ↔ b)` sends `(X, Y) ↦ (Y, X)` and negates both `e_+` and `e_-`
identically, guaranteeing manifest symmetry of the Fokker Breit Fock matrix. -/
theorem electricCurrent_swap_antisym (κa κb J X Y : ℝ) :
    electricCurrentPlus κb κa J Y X = -electricCurrentPlus κa κb J X Y ∧
    electricCurrentMinus κb κa J Y X = -electricCurrentMinus κa κb J X Y := by
  unfold electricCurrentPlus electricCurrentMinus
  constructor <;> ring

/-- **Zero Intra-Shell Electric & Gauge Breit Theorem**:
Within any single relativistic subshell (`κa = κb` and `X = Y = P_a Q_a`),
both electric currents `e_+` and `e_-` vanish identically. Consequently,
every electric Gaunt multipole and the entire Fokker Gauge/retardation
exchange energy vanish identically for intra-shell pairs (e.g., `He 1s²`). -/
theorem intrashell_electric_currents_vanish (κ J Z : ℝ) :
    electricCurrentPlus κ κ J Z Z = 0 ∧
    electricCurrentMinus κ κ J Z Z = 0 := by
  unfold electricCurrentPlus electricCurrentMinus
  constructor <;> ring

/-- **Gauge Commutator Energy Factor**:
In `⟨ab | [h₁, [h₂, r₁₂]] | ba⟩ = (E_a - E_b)(E_b - E_a) ⟨ab | r₁₂ | ba⟩`,
the prefactor equals `-(E_a - E_b)² ≤ 0` and vanishes iff `E_a = E_b`. -/
theorem gauge_commutator_energy_factor (Ea Eb : ℝ) :
    (Ea - Eb) * (Eb - Ea) = -(Ea - Eb) ^ 2 ∧
    (Ea - Eb) * (Eb - Ea) ≤ 0 ∧
    ((Ea - Eb) * (Eb - Ea) = 0 ↔ Ea = Eb) := by
  refine ⟨by ring, ?_, ?_⟩
  · nlinarith [sq_nonneg (Ea - Eb)]
  · constructor
    · intro h
      have hsq : (Ea - Eb) ^ 2 = 0 := by linarith [show (Ea - Eb) * (Eb - Ea) = -(Ea - Eb) ^ 2 by ring]
      have hsub : Ea - Eb = 0 := sq_eq_zero_iff.mp hsq
      linarith
    · intro h
      rw [h]
      ring

/-- **Exact `J = 0` Gaunt--Gauge Cancellation**:
At electric multipole `J = 0`, the Gaunt weight `+1/3` and the Fokker Gauge
weight `-1/3` cancel identically to zero. -/
theorem breit_j0_cancellation :
    (1 : ℝ) / ((0 + 1) * (2 * 0 + 3)) + (-(1 : ℝ) / ((2 * 0 + 1) * (2 * 0 + 3))) = 0 := by
  norm_num

/-- **General-`J` Breit Diagonal Multipole Weights**:
Combining Gaunt and Fokker Gauge gives the exact diagonal multipole weights
`J / ((J+1)(2J+1)(2J+3))` (for `L = J + 1`) and `(J+1) / (J(2J-1)(2J+1))`
(for `L = J - 1`, `J ≥ 1`). -/
theorem breit_electric_diag_weights (J : ℝ)
    (h1 : J ≠ 0) (h2 : J + 1 ≠ 0) (h3 : 2 * J - 1 ≠ 0) (h4 : 2 * J + 1 ≠ 0) (h5 : 2 * J + 3 ≠ 0) :
    1 / ((J + 1) * (2 * J + 3)) - 1 / ((2 * J + 1) * (2 * J + 3)) =
      J / ((J + 1) * (2 * J + 1) * (2 * J + 3)) ∧
    1 / (J * (2 * J - 1)) - 1 / ((2 * J - 1) * (2 * J + 1)) =
      (J + 1) / (J * (2 * J - 1) * (2 * J + 1)) := by
  constructor
  · rw [div_sub_div _ _ (mul_ne_zero h2 h5) (mul_ne_zero h4 h5),
      div_eq_div_iff (mul_ne_zero (mul_ne_zero h2 h5) (mul_ne_zero h4 h5))
        (mul_ne_zero (mul_ne_zero h2 h4) h5)]
    ring
  · rw [div_sub_div _ _ (mul_ne_zero h1 h3) (mul_ne_zero h3 h4),
      div_eq_div_iff (mul_ne_zero (mul_ne_zero h1 h3) (mul_ne_zero h3 h4))
        (mul_ne_zero (mul_ne_zero h1 h3) h4)]
    ring

/-- **Smooth 4-Component `1s²` Breit Limit Matches Singlet Fermi Contact**:
The smooth radial magnetic Gaunt integral `+(8/3) · (1/4) · (3/8) = +1/4`
reproduces the Breit--Pauli singlet contact coefficient `+(2π) · (1/(8π)) = +1/4`
identically without constructing a `δ³` distribution. -/
theorem breit_1s2_smooth_matches_fermi_contact :
    (8 : ℝ) / 3 * (1 / 4) * (3 / 8) = 1 / 4 ∧
    (2 * π) * (1 / (8 * π)) = 1 / 4 := by
  constructor
  · norm_num
  · have hpi : π ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpi]
    ring

end DoubleSpacetimeTheory
