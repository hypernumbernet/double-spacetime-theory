import DoubleSpacetimeTheory.Algebra.DualMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Electromagnetic bivector algebra, Lorentz 4-force, chirality split, and quark-charge chart

The six bivectors `{iI, iJ, iK, I, J, K}` of `ℍ ⊗ ℍ ≅ Cl(3,1)` accommodate the
Faraday electromagnetic bivector

  `F(E, B) = E₁ iI + E₂ iJ + E₃ iK + B₁ I + B₂ J + B₃ K`.

This module establishes purely within `Cl(3,1)` (with no external bilinear form):
1. **Clifford geometric square**: `F(E, B)² = (E² - B²) • 1 - 2 (E · B) • i`,
   recovering both Lorentz invariants directly from the geometric product.
2. **Hodge duality**: right-multiplication by the pseudoscalar `i` sends
   `F(E, B) ↦ F(B, -E)` with period 4 (`(F i) i = -F`), reversing both invariants.
3. **Lorentz 4-force**: the first-order sandwich commutator `(1/2)(F X - X F)` on
   `X = e₀ + v₁ e₁ + v₂ e₂ + v₃ e₃` yields `(E · v) e₀ + (E - v × B) · e` — the
   Lorentz 4-force of `(E, -B)`. In particular, a pure magnetic field exerts zero
   force on a body at rest (`[F(0, B), e₀] = 0`).
4. **Chirality and the `so(2,1)` stabilizer**:
   - `(1 ± i) / 2` are not idempotent (`i² = -1`), so Hodge duality is not chirality.
   - `P_L = (1 - e₁) / 2` and `P_R = (1 + e₁) / 2` are complementary orthogonal
     idempotents.
   - Relative to `e₁`, `{I, iJ, iK}` commutes with `e₁` (preserving `P_L, P_R`,
     closing as `so(2,1)` with one compact generator `I`), while `{iI, J, K}`
     anticommutes with `e₁` (exchanging `P_L ↔ P_R`).
   - Projectors of distinct spatial axes do not commute (`P_R(e₁) P_R(e₂) ≠ P_R(e₂) P_R(e₁)`).
   - In the parallel plane `c_B I + c_E iI`, commutation with `e₁` forces `c_E = 0`.
5. **Quark-charge chart and nucleon magnetic-moment ratios**:
   - `(q_u, q_d) = (2/3, -1/3)` is the unique rational solution to
     `2 q_u + q_d = 1 ∧ q_u + 2 q_d = 0`.
   - Under `μ_p = (4/3) μ_u - (1/3) μ_d`, `μ_n = (4/3) μ_d - (1/3) μ_u`, and
     `μ_u = -2 μ_d` (`μ_d ≠ 0`), we obtain `μ_n / μ_p = -2/3` and
     `(μ_p + μ_n) / (μ_p - μ_n) = 1/5`.
6. **Two transverse polarizations.** A plane wave traveling along `+z` with
   `B = ẑ × E` is Clifford-null if and only if its longitudinal electric
   component vanishes, and the surviving wave is parametrized exactly by the
   pair `(E₁, E₂)`.
-/

set_option linter.unusedSimpArgs false

open TensorProduct Algebra.TensorProduct

namespace DoubleSpacetimeTheory

/-- Faraday bivector `F(E, B) = E₁ iI + E₂ iJ + E₃ iK + B₁ I + B₂ J + B₃ K` in `Bi`. -/
def faraday (E₁ E₂ E₃ B₁ B₂ B₃ : ℝ) : Bi :=
  E₁ • biI + E₂ • biJ + E₃ • biK + B₁ • bI + B₂ • bJ + B₃ • bK

/-- Usual-sector 4-velocity vector `X(v) = e₀ + v₁ e₁ + v₂ e₂ + v₃ e₃` in `Bi`. -/
def fourVel (v₁ v₂ v₃ : ℝ) : Bi :=
  e0 + v₁ • e1 + v₂ • e2 + v₃ • e3

/-! ### Elementary biquaternion multiplication lemmas for the six bivectors -/

lemma biI_mul_biJ : biI * biJ = -bK := by
  simp [biI, biJ, bK, pure, tmul_mul_tmul, qI_sq, qI_mul_qJ, neg_tmul]

lemma biJ_mul_biI : biJ * biI = bK := by
  simp [biI, biJ, bK, pure, tmul_mul_tmul, qI_sq, qJ_mul_qI, neg_tmul, tmul_neg, neg_neg]

lemma biI_mul_biK : biI * biK = bJ := by
  simp [biI, biK, bJ, pure, tmul_mul_tmul, qI_sq, qI_mul_qK, neg_tmul, tmul_neg, neg_neg]

lemma biK_mul_biI : biK * biI = -bJ := by
  simp [biI, biK, bJ, pure, tmul_mul_tmul, qI_sq, qK_mul_qI, neg_tmul]

lemma bK_mul_biI : bK * biI = biJ := by
  simp [bK, biI, biJ, pure, tmul_mul_tmul, qI_sq, qK_mul_qI, neg_tmul, tmul_neg, neg_neg]

lemma bJ_mul_biI : bJ * biI = -biK := by
  simp [bJ, biI, biK, pure, tmul_mul_tmul, qI_sq, qJ_mul_qI, neg_tmul, tmul_neg, neg_neg]

private lemma biJ_mul_biK : biJ * biK = -bI := by
  simp [biJ, biK, bI, pure, tmul_mul_tmul, qI_sq, qJ_mul_qK, neg_tmul]

private lemma biK_mul_biJ : biK * biJ = bI := by
  simp [biJ, biK, bI, pure, tmul_mul_tmul, qI_sq, qK_mul_qJ, neg_tmul, tmul_neg, neg_neg]

private lemma bI_mul_bJ : bI * bJ = bK := by
  simp [bI, bJ, bK, pure, tmul_mul_tmul, qI_mul_qJ]

private lemma bJ_mul_bI : bJ * bI = -bK := by
  simp [bI, bJ, bK, pure, tmul_mul_tmul, qJ_mul_qI, tmul_neg]

private lemma bI_mul_bK : bI * bK = -bJ := by
  simp [bI, bK, bJ, pure, tmul_mul_tmul, qI_mul_qK, tmul_neg]

private lemma bK_mul_bI : bK * bI = bJ := by
  simp [bI, bK, bJ, pure, tmul_mul_tmul, qK_mul_qI]

private lemma bJ_mul_bK : bJ * bK = bI := by
  simp [bJ, bK, bI, pure, tmul_mul_tmul, qJ_mul_qK]

private lemma bK_mul_bJ : bK * bJ = -bI := by
  simp [bJ, bK, bI, pure, tmul_mul_tmul, qK_mul_qJ, tmul_neg]

private lemma biI_mul_bI : biI * bI = -pseudoscalar := by
  simp [biI, bI, pseudoscalar, pure, tmul_mul_tmul, qI_sq, tmul_neg]

private lemma bI_mul_biI : bI * biI = -pseudoscalar := by
  rw [← biI_comm_bI, biI_mul_bI]

private lemma biJ_mul_bJ : biJ * bJ = -pseudoscalar := by
  simp [biJ, bJ, pseudoscalar, pure, tmul_mul_tmul, qJ_sq, tmul_neg]

private lemma bJ_mul_biJ : bJ * biJ = -pseudoscalar := by
  rw [← biJ_comm_bJ, biJ_mul_bJ]

private lemma biK_mul_bK : biK * bK = -pseudoscalar := by
  simp [biK, bK, pseudoscalar, pure, tmul_mul_tmul, qK_sq, tmul_neg]

private lemma bK_mul_biK : bK * biK = -pseudoscalar := by
  rw [← biK_comm_bK, biK_mul_bK]

private lemma biI_mul_bK : biI * bK = -(bK * biI) := by
  simp [biI, bK, pure, tmul_mul_tmul, qI_mul_qK, qK_mul_qI, tmul_neg, neg_tmul]

private lemma biJ_mul_bI : biJ * bI = -(bI * biJ) := by
  simp [biJ, bI, pure, tmul_mul_tmul, qJ_mul_qI, qI_mul_qJ, tmul_neg, neg_tmul]

private lemma biJ_mul_bK : biJ * bK = -(bK * biJ) := by
  simp [biJ, bK, pure, tmul_mul_tmul, qJ_mul_qK, qK_mul_qJ, tmul_neg, neg_tmul]

private lemma biK_mul_bI : biK * bI = -(bI * biK) := by
  simp [biK, bI, pure, tmul_mul_tmul, qK_mul_qI, qI_mul_qK, tmul_neg, neg_tmul]

private lemma biK_mul_bJ : biK * bJ = -(bJ * biK) := by
  simp [biK, bJ, pure, tmul_mul_tmul, qK_mul_qJ, qJ_mul_qK, tmul_neg, neg_tmul]

/-- Clifford geometric square of the Faraday bivector:
`F(E, B)² = (E² - B²) • 1 - 2 (E · B) • i`.
Both Lorentz electromagnetic invariants arise directly from the geometric product. -/
lemma faraday_sq (E₁ E₂ E₃ B₁ B₂ B₃ : ℝ) :
    faraday E₁ E₂ E₃ B₁ B₂ B₃ * faraday E₁ E₂ E₃ B₁ B₂ B₃ =
      (E₁ ^ 2 + E₂ ^ 2 + E₃ ^ 2 - (B₁ ^ 2 + B₂ ^ 2 + B₃ ^ 2)) • (1 : Bi) -
      (2 * (E₁ * B₁ + E₂ * B₂ + E₃ * B₃)) • pseudoscalar := by
  unfold faraday
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
    biI_sq, biJ_sq, biK_sq, bI_sq, bJ_sq, bK_sq,
    biI_mul_biJ, biJ_mul_biI, biI_mul_biK, biK_mul_biI, biJ_mul_biK, biK_mul_biJ,
    bI_mul_bJ, bJ_mul_bI, bI_mul_bK, bK_mul_bI, bJ_mul_bK, bK_mul_bJ,
    biI_mul_bI, bI_mul_biI, biJ_mul_bJ, bJ_mul_biJ, biK_mul_bK, bK_mul_biK,
    biI_mul_bJ, biI_mul_bK, biJ_mul_bI, biJ_mul_bK, biK_mul_bI, biK_mul_bJ,
    smul_neg, neg_smul, sub_eq_add_neg]
  module

/-- Hodge duality via right-multiplication by the pseudoscalar `i`:
`F(E, B) * i = F(B, -E)`, with period 4 (`(F * i) * i = -F`). -/
lemma faraday_dual (E₁ E₂ E₃ B₁ B₂ B₃ : ℝ) :
    faraday E₁ E₂ E₃ B₁ B₂ B₃ * pseudoscalar = faraday B₁ B₂ B₃ (-E₁) (-E₂) (-E₃) ∧
    (faraday E₁ E₂ E₃ B₁ B₂ B₃ * pseudoscalar) * pseudoscalar =
      -faraday E₁ E₂ E₃ B₁ B₂ B₃ := by
  have h1 : biI * pseudoscalar = -bI := by
    simp [biI, bI, pseudoscalar, pure, tmul_mul_tmul, qI_sq, neg_tmul]
  have h2 : biJ * pseudoscalar = -bJ := by
    simp [biJ, bJ, pseudoscalar, pure, tmul_mul_tmul, qI_sq, neg_tmul]
  have h3 : biK * pseudoscalar = -bK := by
    simp [biK, bK, pseudoscalar, pure, tmul_mul_tmul, qI_sq, neg_tmul]
  have h4 : bI * pseudoscalar = biI := by
    simp [biI, bI, pseudoscalar, pure, tmul_mul_tmul]
  have h5 : bJ * pseudoscalar = biJ := by
    simp [biJ, bJ, pseudoscalar, pure, tmul_mul_tmul]
  have h6 : bK * pseudoscalar = biK := by
    simp [biK, bK, pseudoscalar, pure, tmul_mul_tmul]
  constructor
  · unfold faraday
    simp only [add_mul, smul_mul_assoc, h1, h2, h3, h4, h5, h6, smul_neg, neg_smul]
    abel
  · rw [mul_assoc, pseudoscalar_sq, mul_neg, mul_one]

/-! ### Commutator Lorentz 4-force -/

private lemma comm_biI_e0 : biI * e0 - e0 * biI = (2 : ℝ) • e1 := by
  simp [biI, e0, e1, pure, tmul_mul_tmul, qI_mul_qJ, qJ_mul_qI, neg_tmul, sub_neg_eq_add, two_smul]

private lemma comm_biJ_e0 : biJ * e0 - e0 * biJ = (2 : ℝ) • e2 := by
  simp [biJ, e0, e2, pure, tmul_mul_tmul, qI_mul_qJ, qJ_mul_qI, neg_tmul, sub_neg_eq_add, two_smul]

private lemma comm_biK_e0 : biK * e0 - e0 * biK = (2 : ℝ) • e3 := by
  simp [biK, e0, e3, pure, tmul_mul_tmul, qI_mul_qJ, qJ_mul_qI, neg_tmul, sub_neg_eq_add, two_smul]

private lemma comm_biI_e1 : biI * e1 - e1 * biI = (2 : ℝ) • e0 := by
  simp [biI, e1, e0, pure, tmul_mul_tmul, qI_mul_qK, qK_mul_qI, qI_sq, neg_tmul, tmul_neg, neg_neg,
    sub_neg_eq_add, two_smul]

private lemma comm_biI_e2 : biI * e2 - e2 * biI = 0 := by
  simp [biI, e2, pure, tmul_mul_tmul, qI_mul_qK, qK_mul_qI, qI_mul_qJ, qJ_mul_qI,
    neg_tmul, tmul_neg, neg_neg]

private lemma comm_biI_e3 : biI * e3 - e3 * biI = 0 := by
  simp [biI, e3, pure, tmul_mul_tmul, qI_mul_qK, qK_mul_qI, neg_tmul, tmul_neg, neg_neg]

private lemma comm_biJ_e1 : biJ * e1 - e1 * biJ = 0 := by
  simp [biJ, e1, pure, tmul_mul_tmul, qI_mul_qK, qK_mul_qI, qJ_mul_qI, qI_mul_qJ,
    neg_tmul, tmul_neg, neg_neg]

private lemma comm_biJ_e2 : biJ * e2 - e2 * biJ = (2 : ℝ) • e0 := by
  simp [biJ, e2, e0, pure, tmul_mul_tmul, qI_mul_qK, qK_mul_qI, qJ_sq, neg_tmul, tmul_neg, neg_neg,
    sub_neg_eq_add, two_smul]

private lemma comm_biJ_e3 : biJ * e3 - e3 * biJ = 0 := by
  simp [biJ, e3, pure, tmul_mul_tmul, qI_mul_qK, qK_mul_qI, qJ_mul_qK, qK_mul_qJ,
    neg_tmul, tmul_neg, neg_neg]

private lemma comm_biK_e1 : biK * e1 - e1 * biK = 0 := by
  simp [biK, e1, pure, tmul_mul_tmul, qI_mul_qK, qK_mul_qI, neg_tmul, tmul_neg, neg_neg]

private lemma comm_biK_e2 : biK * e2 - e2 * biK = 0 := by
  simp [biK, e2, pure, tmul_mul_tmul, qI_mul_qK, qK_mul_qI, qK_mul_qJ, qJ_mul_qK,
    neg_tmul, tmul_neg, neg_neg]

private lemma comm_biK_e3 : biK * e3 - e3 * biK = (2 : ℝ) • e0 := by
  simp [biK, e3, e0, pure, tmul_mul_tmul, qI_mul_qK, qK_mul_qI, qK_sq, neg_tmul, tmul_neg, neg_neg,
    sub_neg_eq_add, two_smul]

private lemma comm_bI_e0 : bI * e0 - e0 * bI = 0 := by
  simp [bI, e0, pure, tmul_mul_tmul]

private lemma comm_bJ_e0 : bJ * e0 - e0 * bJ = 0 := by
  simp [bJ, e0, pure, tmul_mul_tmul]

private lemma comm_bK_e0 : bK * e0 - e0 * bK = 0 := by
  simp [bK, e0, pure, tmul_mul_tmul]

private lemma comm_bI_e1 : bI * e1 - e1 * bI = 0 := by
  simp [bI, e1, pure, tmul_mul_tmul]

private lemma comm_bI_e2 : bI * e2 - e2 * bI = (2 : ℝ) • e3 := by
  simp [bI, e2, e3, pure, tmul_mul_tmul, qI_mul_qJ, qJ_mul_qI, tmul_neg, sub_neg_eq_add, two_smul]

private lemma comm_bI_e3 : bI * e3 - e3 * bI = (-2 : ℝ) • e2 := by
  simp [bI, e3, e2, pure, tmul_mul_tmul, qI_mul_qK, qK_mul_qI, tmul_neg, neg_smul, two_smul]
  abel

private lemma comm_bJ_e1 : bJ * e1 - e1 * bJ = (-2 : ℝ) • e3 := by
  simp [bJ, e1, e3, pure, tmul_mul_tmul, qJ_mul_qI, qI_mul_qJ, tmul_neg, neg_smul, two_smul]
  abel

private lemma comm_bJ_e2 : bJ * e2 - e2 * bJ = 0 := by
  simp [bJ, e2, pure, tmul_mul_tmul]

private lemma comm_bJ_e3 : bJ * e3 - e3 * bJ = (2 : ℝ) • e1 := by
  simp [bJ, e3, e1, pure, tmul_mul_tmul, qJ_mul_qK, qK_mul_qJ, tmul_neg, sub_neg_eq_add, two_smul]

private lemma comm_bK_e1 : bK * e1 - e1 * bK = (2 : ℝ) • e2 := by
  simp [bK, e1, e2, pure, tmul_mul_tmul, qK_mul_qI, qI_mul_qK, tmul_neg, sub_neg_eq_add, two_smul]

private lemma comm_bK_e2 : bK * e2 - e2 * bK = (-2 : ℝ) • e1 := by
  simp [bK, e2, e1, pure, tmul_mul_tmul, qK_mul_qJ, qJ_mul_qK, tmul_neg, neg_smul, two_smul]
  abel

private lemma comm_bK_e3 : bK * e3 - e3 * bK = 0 := by
  simp [bK, e3, pure, tmul_mul_tmul]

/-- Exact Lorentz 4-force from the first-order sandwich commutator in `Cl(3,1)`:
`(1/2)(F X - X F) = (E · v) e₀ + (E - v × B) · e`. -/
lemma faraday_lorentz_force (E₁ E₂ E₃ B₁ B₂ B₃ v₁ v₂ v₃ : ℝ) :
    ((1 / 2 : ℝ) • (faraday E₁ E₂ E₃ B₁ B₂ B₃ * fourVel v₁ v₂ v₃ -
      fourVel v₁ v₂ v₃ * faraday E₁ E₂ E₃ B₁ B₂ B₃)) =
    (E₁ * v₁ + E₂ * v₂ + E₃ * v₃) • e0 +
    (E₁ - (v₂ * B₃ - v₃ * B₂)) • e1 +
    (E₂ - (v₃ * B₁ - v₁ * B₃)) • e2 +
    (E₃ - (v₁ * B₂ - v₂ * B₁)) • e3 := by
  let F := faraday E₁ E₂ E₃ B₁ B₂ B₃
  let X := fourVel v₁ v₂ v₃
  have hexp : F * X - X * F =
      E₁ • (biI * e0 - e0 * biI) + E₂ • (biJ * e0 - e0 * biJ) +
        E₃ • (biK * e0 - e0 * biK) +
      B₁ • (bI * e0 - e0 * bI) + B₂ • (bJ * e0 - e0 * bJ) +
        B₃ • (bK * e0 - e0 * bK) +
      (E₁ * v₁) • (biI * e1 - e1 * biI) + (E₂ * v₁) • (biJ * e1 - e1 * biJ) +
        (E₃ * v₁) • (biK * e1 - e1 * biK) +
      (B₁ * v₁) • (bI * e1 - e1 * bI) + (B₂ * v₁) • (bJ * e1 - e1 * bJ) +
        (B₃ * v₁) • (bK * e1 - e1 * bK) +
      (E₁ * v₂) • (biI * e2 - e2 * biI) + (E₂ * v₂) • (biJ * e2 - e2 * biJ) +
        (E₃ * v₂) • (biK * e2 - e2 * biK) +
      (B₁ * v₂) • (bI * e2 - e2 * bI) + (B₂ * v₂) • (bJ * e2 - e2 * bJ) +
        (B₃ * v₂) • (bK * e2 - e2 * bK) +
      (E₁ * v₃) • (biI * e3 - e3 * biI) + (E₂ * v₃) • (biJ * e3 - e3 * biJ) +
        (E₃ * v₃) • (biK * e3 - e3 * biK) +
      (B₁ * v₃) • (bI * e3 - e3 * bI) + (B₂ * v₃) • (bJ * e3 - e3 * bJ) +
        (B₃ * v₃) • (bK * e3 - e3 * bK) := by
    dsimp only [F, X, faraday, fourVel]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
    module
  change (1 / 2 : ℝ) • (F * X - X * F) = _
  rw [hexp, comm_biI_e0, comm_biJ_e0, comm_biK_e0, comm_bI_e0, comm_bJ_e0, comm_bK_e0,
    comm_biI_e1, comm_biJ_e1, comm_biK_e1, comm_bI_e1, comm_bJ_e1, comm_bK_e1,
    comm_biI_e2, comm_biJ_e2, comm_biK_e2, comm_bI_e2, comm_bJ_e2, comm_bK_e2,
    comm_biI_e3, comm_biJ_e3, comm_biK_e3, comm_bI_e3, comm_bJ_e3, comm_bK_e3]
  module

/-- A purely magnetic Faraday field exerts zero first-order force on a body at rest. -/
lemma magnetic_rest_force_zero (B₁ B₂ B₃ : ℝ) :
    faraday 0 0 0 B₁ B₂ B₃ * e0 - e0 * faraday 0 0 0 B₁ B₂ B₃ = 0 := by
  have h := faraday_lorentz_force 0 0 0 B₁ B₂ B₃ 0 0 0
  simp only [fourVel, zero_smul, add_zero, mul_zero, sub_zero] at h
  have h2 := congrArg ((2 : ℝ) • ·) h
  simp only [smul_smul, smul_zero] at h2
  norm_num at h2
  exact h2

/-! ### Chirality projectors and the `so(2,1)` stabilizer -/

/-- Pseudoscalar combinations `(1 ± i) / 2` are NOT idempotent because `i² = -1`:
Hodge duality is not a chirality projector. -/
lemma pseudoscalar_not_idempotent :
    let q := (1 / 2 : ℝ) • ((1 : Bi) + pseudoscalar)
    q * q = (1 / 2 : ℝ) • pseudoscalar ∧ q * q ≠ q := by
  intro q
  have hsq : q * q = (1 / 2 : ℝ) • pseudoscalar := by
    dsimp only [q]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_add, add_mul,
      one_mul, mul_one, pseudoscalar_sq, smul_add, smul_neg]
    module
  refine ⟨hsq, fun heq => ?_⟩
  rw [hsq] at heq
  dsimp only [q] at heq
  have h1 : (1 / 2 : ℝ) • (1 : Bi) = 0 := by
    have := sub_eq_zero.mpr heq
    rw [smul_add] at this
    have hsub : (1 / 2 : ℝ) • pseudoscalar - ((1 / 2 : ℝ) • (1 : Bi) + (1 / 2 : ℝ) • pseudoscalar) =
        -((1 / 2 : ℝ) • (1 : Bi)) := by abel
    rw [hsub, neg_eq_zero] at this
    exact this
  have h0 : (1 : Bi) = 0 := by
    have := congrArg ((2 : ℝ) • ·) h1
    simpa [smul_smul] using this
  have hne : (1 : Bi) ≠ 0 := by
    intro hzero
    have hf : Module.finrank ℝ Bi = 16 := finrank_bi
    have : Subsingleton Bi := subsingleton_of_zero_eq_one hzero.symm
    have h0' : Module.finrank ℝ Bi = 0 := Module.finrank_zero_of_subsingleton
    omega
  exact hne h0

/-- Left and right chirality projectors on a spatial unit axis `e_a` (`e_a² = +1`). -/
noncomputable def projL (a : Bi) : Bi := (1 / 2 : ℝ) • ((1 : Bi) - a)
noncomputable def projR (a : Bi) : Bi := (1 / 2 : ℝ) • ((1 : Bi) + a)

/-- Spatial-axis chirality projectors are complementary orthogonal idempotents. -/
lemma projLR_idempotent {a : Bi} (ha : a * a = 1) :
    projL a * projL a = projL a ∧
    projR a * projR a = projR a ∧
    projL a + projR a = 1 ∧
    projL a * projR a = 0 ∧
    projR a * projL a = 0 := by
  unfold projL projR
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_sub, sub_mul,
      one_mul, mul_one, ha, smul_sub, smul_add]; module
  · simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_add, add_mul,
      one_mul, mul_one, ha, smul_add]; module
  · simp only [smul_sub, smul_add]; module
  · simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_add, sub_mul,
      one_mul, mul_one, ha, smul_add, smul_sub]; module
  · simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_sub, add_mul,
      one_mul, mul_one, ha, smul_sub, smul_add]; module

/-- Relative to `e₁`, the six bivectors split into the commuting stabilizer triple
`(I, iJ, iK)` (closing as `so(2,1)`) and the anticommuting triple `(iI, J, K)`. -/
lemma e1_chirality_split :
    (bI * e1 = e1 * bI ∧ biJ * e1 = e1 * biJ ∧ biK * e1 = e1 * biK) ∧
    (biI * e1 = -(e1 * biI) ∧ bJ * e1 = -(e1 * bJ) ∧ bK * e1 = -(e1 * bK)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact sub_eq_zero.mp comm_bI_e1
  · exact sub_eq_zero.mp comm_biJ_e1
  · exact sub_eq_zero.mp comm_biK_e1
  · simp [biI, e1, pure, tmul_mul_tmul, qI_mul_qK, qK_mul_qI, qI_sq, neg_tmul, tmul_neg, neg_neg]
  · simp [bJ, e1, pure, tmul_mul_tmul, qJ_mul_qI, qI_mul_qJ, tmul_neg]
  · simp [bK, e1, pure, tmul_mul_tmul, qK_mul_qI, qI_mul_qK, tmul_neg]

/-- An element commuting with `e₁` preserves `P_R` (`P_L X P_R = 0`), while an
element anticommuting with `e₁` exchanges `P_L ↔ P_R` (`P_R X P_R = 0`). -/
lemma proj_sandwich_comm_anticomm {X : Bi} :
    (X * e1 = e1 * X → projL e1 * X * projR e1 = 0) ∧
    (X * e1 = -(e1 * X) → projR e1 * X * projR e1 = 0) := by
  have ⟨_, _, _, hLR, _⟩ := projLR_idempotent e1_sq
  constructor
  · intro hcomm
    have hX : projL e1 * X = X * projL e1 := by
      unfold projL
      rw [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, hcomm]
    rw [hX, mul_assoc, hLR, mul_zero]
  · intro hanti
    have hX : projR e1 * X = X * projL e1 := by
      unfold projR projL
      rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_sub, one_mul, mul_one, hanti]
      simp [sub_eq_add_neg]
    rw [hX, mul_assoc, hLR, mul_zero]

/-- Distinct spatial-axis chirality projectors do NOT commute
(`P_R(e₁) P_R(e₂) ≠ P_R(e₂) P_R(e₁)`). -/
lemma distinct_axis_projectors_noncomm :
    projR e1 * projR e2 ≠ projR e2 * projR e1 := by
  intro heq
  have h12 : e1 * e2 = -bK := by
    simp [e1, e2, bK, pure, tmul_mul_tmul, qK_sq, qI_mul_qJ, neg_tmul]
  have h21 : e2 * e1 = bK := by
    simp [e1, e2, bK, pure, tmul_mul_tmul, qK_sq, qJ_mul_qI, neg_tmul, tmul_neg, neg_neg]
  have hdiff : projR e1 * projR e2 - projR e2 * projR e1 = (-1 / 2 : ℝ) • bK := by
    unfold projR
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_add, add_mul,
      one_mul, mul_one, h12, h21, smul_add, smul_neg]
    module
  rw [heq, sub_self] at hdiff
  have hbK0 : bK = 0 := by
    have := congrArg ((-2 : ℝ) • ·) hdiff.symm
    simpa [smul_smul] using this
  have h10 : (1 : Bi) = 0 := by
    have h := bK_sq
    rw [hbK0, mul_zero] at h
    exact neg_eq_zero.mp h.symm
  have : Subsingleton Bi := subsingleton_of_zero_eq_one h10.symm
  have hf := finrank_bi
  have h0' : Module.finrank ℝ Bi = 0 := Module.finrank_zero_of_subsingleton
  omega

/-- No chirality-preserving mixing angle inside a single axis:
`c_B I + c_E iI` commutes with `e₁` if and only if `c_E = 0`. -/
lemma parallel_plane_stabilizer_iff (cB cE : ℝ) :
    (cB • bI + cE • biI) * e1 = e1 * (cB • bI + cE • biI) ↔ cE = 0 := by
  constructor
  · intro hcomm
    have hsub : (cB • bI + cE • biI) * e1 - e1 * (cB • bI + cE • biI) = (2 * cE) • e0 := by
      rw [add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm]
      have hB := comm_bI_e1
      have hE := comm_biI_e1
      calc cB • (bI * e1) + cE • (biI * e1) - (cB • (e1 * bI) + cE • (e1 * biI))
          = cB • (bI * e1 - e1 * bI) + cE • (biI * e1 - e1 * biI) := by
            simp only [smul_sub]; abel
        _ = cB • 0 + cE • ((2 : ℝ) • e0) := by rw [hB, hE]
        _ = (2 * cE) • e0 := by simp [smul_smul, mul_comm]
    rw [hcomm, sub_self] at hsub
    by_contra hcE
    have he0_zero : e0 = 0 := by
      have := congrArg ((2 * cE)⁻¹ • ·) hsub.symm
      rw [smul_zero, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hcE), one_smul] at this
      exact this
    have h10 : (1 : Bi) = 0 := by
      have h := e0_sq
      rw [he0_zero, mul_zero] at h
      exact neg_eq_zero.mp h.symm
    have : Subsingleton Bi := subsingleton_of_zero_eq_one h10.symm
    have hf := finrank_bi
    have h0' : Module.finrank ℝ Bi = 0 := Module.finrank_zero_of_subsingleton
    omega
  · intro hcE
    subst hcE
    simp only [zero_smul, add_zero, smul_mul_assoc, mul_smul_comm, e1_chirality_split.1.1]

/-! ### Quark-charge chart and nucleon magnetic-moment ratios -/

/-- Uniqueness of the rational quark charges `(+2/3, -1/3)` reproducing the proton
charge `+1` (`uud`) and neutron charge `0` (`udd`) with two additive charge labels. -/
lemma quark_charges_unique (q_u q_d : ℝ) :
    (2 * q_u + q_d = 1 ∧ q_u + 2 * q_d = 0) ↔ (q_u = 2 / 3 ∧ q_d = -1 / 3) := by
  constructor
  · rintro ⟨hp, hn⟩
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    constructor <;> norm_num

/-- Nucleon magnetic-moment ratios on the quark-charge chart:
with `μ_p = (4/3) μ_u - (1/3) μ_d`, `μ_n = (4/3) μ_d - (1/3) μ_u`, and
`μ_u = -2 μ_d` (`μ_d ≠ 0`), we obtain `μ_n / μ_p = -2/3` and
`(μ_p + μ_n) / (μ_p - μ_n) = 1/5`. -/
lemma nucleon_moment_ratios {μ_u μ_d : ℝ} (hd : μ_d ≠ 0) (hrel : μ_u = -2 * μ_d) :
    let μ_p := (4 / 3 : ℝ) * μ_u - (1 / 3 : ℝ) * μ_d
    let μ_n := (4 / 3 : ℝ) * μ_d - (1 / 3 : ℝ) * μ_u
    μ_n / μ_p = -2 / 3 ∧ (μ_p + μ_n) / (μ_p - μ_n) = 1 / 5 := by
  intro μ_p μ_n
  have hp : μ_p = -3 * μ_d := by dsimp only [μ_p]; rw [hrel]; ring
  have hn : μ_n = 2 * μ_d := by dsimp only [μ_n]; rw [hrel]; ring
  rw [hp, hn]
  constructor
  · field_simp [hd]
  · field_simp [hd]
    ring

/-! ### Circularly polarized wave non-drive boundary -/

/-- Circularly polarized electromagnetic plane wave propagating along `+z` with amplitude
`E₀`, helicity `σ ∈ {-1, +1}`, and phase `φ`:
`E(φ) = E₀ (cos φ, σ sin φ, 0)`, `B(φ) = E₀ (-σ sin φ, cos φ, 0)`. -/
noncomputable def circularWave (E₀ σ φ : ℝ) : Bi :=
  faraday (E₀ * Real.cos φ) (E₀ * σ * Real.sin φ) 0
          (-(E₀ * σ * Real.sin φ)) (E₀ * Real.cos φ) 0

/-- A circularly polarized electromagnetic wave (`σ² = 1`) does not drive a local scalar
field invariant or a helicity-switched longitudinal kick:
1. It is Clifford-null (`F(φ)² = 0`) at every phase `φ`.
2. Its four-phase average over `{0, π/2, π, 3π/2}` vanishes identically.
3. The four-phase average of its rest-frame Lorentz kick `(1/2)[F(φ), e₀]` vanishes identically.
4. For a velocity `(0, 0, v_z)` along the beam axis, the Lorentz 4-force is purely transverse
   (zero `e₀` power component and zero `e₃` longitudinal component).
5. The Poynting flux `(E × B)_z = E₀²` is helicity-even (fixed by the beam direction `+z`),
   while the optical rotation helicity `(E × ∂_φ E)_z = σ E₀²` is helicity-odd and lies outside
   the local Clifford square `F² = 0`. -/
theorem circularWave_non_drive (E₀ σ φ v_z : ℝ) (hσ : σ ^ 2 = 1) :
    circularWave E₀ σ φ * circularWave E₀ σ φ = 0 ∧
    circularWave E₀ σ 0 + circularWave E₀ σ (Real.pi / 2) +
      circularWave E₀ σ Real.pi + circularWave E₀ σ (3 * Real.pi / 2) = 0 ∧
    (1 / 2 : ℝ) • (circularWave E₀ σ 0 * e0 - e0 * circularWave E₀ σ 0) +
      (1 / 2 : ℝ) • (circularWave E₀ σ (Real.pi / 2) * e0 - e0 * circularWave E₀ σ (Real.pi / 2)) +
      (1 / 2 : ℝ) • (circularWave E₀ σ Real.pi * e0 - e0 * circularWave E₀ σ Real.pi) +
      (1 / 2 : ℝ) • (circularWave E₀ σ (3 * Real.pi / 2) * e0 -
        e0 * circularWave E₀ σ (3 * Real.pi / 2)) = 0 ∧
    (1 / 2 : ℝ) • (circularWave E₀ σ φ * fourVel 0 0 v_z -
        fourVel 0 0 v_z * circularWave E₀ σ φ) =
      ((1 + v_z) * E₀ * Real.cos φ) • e1 + ((1 + v_z) * E₀ * σ * Real.sin φ) • e2 ∧
    (E₀ * Real.cos φ) * (E₀ * Real.cos φ) -
      (E₀ * σ * Real.sin φ) * (-(E₀ * σ * Real.sin φ)) = E₀ ^ 2 ∧
    (E₀ * Real.cos φ) * (E₀ * σ * Real.cos φ) -
      (E₀ * σ * Real.sin φ) * (-(E₀ * Real.sin φ)) = σ * E₀ ^ 2 := by
  have hsq : circularWave E₀ σ φ * circularWave E₀ σ φ = 0 := by
    unfold circularWave
    rw [faraday_sq]
    have h1 : (E₀ * Real.cos φ) ^ 2 + (E₀ * σ * Real.sin φ) ^ 2 + 0 ^ 2 -
        ((-(E₀ * σ * Real.sin φ)) ^ 2 + (E₀ * Real.cos φ) ^ 2 + 0 ^ 2) = 0 := by ring
    have h2 : 2 * ((E₀ * Real.cos φ) * (-(E₀ * σ * Real.sin φ)) +
        (E₀ * σ * Real.sin φ) * (E₀ * Real.cos φ) + 0 * 0) = 0 := by ring
    rw [h1, h2, zero_smul, zero_smul, sub_zero]
  have hmean : circularWave E₀ σ 0 + circularWave E₀ σ (Real.pi / 2) +
      circularWave E₀ σ Real.pi + circularWave E₀ σ (3 * Real.pi / 2) = 0 := by
    have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero]
    have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    have hadd : ∀ a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ,
        faraday a₁ a₂ a₃ b₁ b₂ b₃ + faraday c₁ c₂ c₃ d₁ d₂ d₃ =
          faraday (a₁ + c₁) (a₂ + c₂) (a₃ + c₃) (b₁ + d₁) (b₂ + d₂) (b₃ + d₃) := by
      intros; unfold faraday; simp only [add_smul]; abel
    have hzero : faraday 0 0 0 0 0 0 = 0 := by
      unfold faraday; simp
    unfold circularWave
    rw [hadd, hadd, hadd]
    simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.cos_pi, Real.sin_pi, hcos3, hsin3]
    convert hzero using 1; ring_nf
  have hkick :
      (1 / 2 : ℝ) • (circularWave E₀ σ 0 * e0 - e0 * circularWave E₀ σ 0) +
      (1 / 2 : ℝ) • (circularWave E₀ σ (Real.pi / 2) * e0 - e0 * circularWave E₀ σ (Real.pi / 2)) +
      (1 / 2 : ℝ) • (circularWave E₀ σ Real.pi * e0 - e0 * circularWave E₀ σ Real.pi) +
      (1 / 2 : ℝ) • (circularWave E₀ σ (3 * Real.pi / 2) * e0 -
        e0 * circularWave E₀ σ (3 * Real.pi / 2)) = 0 := by
    have hlin : ∀ A B C D : Bi,
        (1 / 2 : ℝ) • (A * e0 - e0 * A) + (1 / 2 : ℝ) • (B * e0 - e0 * B) +
        (1 / 2 : ℝ) • (C * e0 - e0 * C) + (1 / 2 : ℝ) • (D * e0 - e0 * D) =
        (1 / 2 : ℝ) • ((A + B + C + D) * e0 - e0 * (A + B + C + D)) := by
      intro A B C D
      simp only [add_mul, mul_add, ← smul_add, sub_eq_add_neg, neg_add]
      congr 1
      abel
    rw [hlin, hmean, zero_mul, mul_zero, sub_self, smul_zero]
  have hbeam :
      (1 / 2 : ℝ) • (circularWave E₀ σ φ * fourVel 0 0 v_z -
          fourVel 0 0 v_z * circularWave E₀ σ φ) =
        ((1 + v_z) * E₀ * Real.cos φ) • e1 + ((1 + v_z) * E₀ * σ * Real.sin φ) • e2 := by
    unfold circularWave
    rw [faraday_lorentz_force]
    have h0 : E₀ * Real.cos φ * 0 + E₀ * σ * Real.sin φ * 0 + 0 * v_z = 0 := by ring
    have h1 : E₀ * Real.cos φ - (0 * 0 - v_z * (E₀ * Real.cos φ)) =
        (1 + v_z) * E₀ * Real.cos φ := by ring
    have h2 : E₀ * σ * Real.sin φ - (v_z * -(E₀ * σ * Real.sin φ) - 0 * 0) =
        (1 + v_z) * E₀ * σ * Real.sin φ := by ring
    have h3 : (0 : ℝ) - (0 * (E₀ * Real.cos φ) - 0 * -(E₀ * σ * Real.sin φ)) = 0 := by ring
    rw [h0, h1, h2, h3]
    simp only [zero_smul, zero_add, add_zero]
  have hpoynt1 :
      (E₀ * Real.cos φ) * (E₀ * Real.cos φ) -
        (E₀ * σ * Real.sin φ) * (-(E₀ * σ * Real.sin φ)) = E₀ ^ 2 := by
    have hsc := Real.cos_sq_add_sin_sq φ
    calc (E₀ * Real.cos φ) * (E₀ * Real.cos φ) -
          (E₀ * σ * Real.sin φ) * (-(E₀ * σ * Real.sin φ))
        = E₀ ^ 2 * (Real.cos φ ^ 2 + σ ^ 2 * Real.sin φ ^ 2) := by ring
      _ = E₀ ^ 2 * (Real.cos φ ^ 2 + 1 * Real.sin φ ^ 2) := by rw [hσ]
      _ = E₀ ^ 2 := by rw [one_mul, hsc, mul_one]
  have hpoynt2 :
      (E₀ * Real.cos φ) * (E₀ * σ * Real.cos φ) -
        (E₀ * σ * Real.sin φ) * (-(E₀ * Real.sin φ)) = σ * E₀ ^ 2 := by
    have hsc := Real.cos_sq_add_sin_sq φ
    calc (E₀ * Real.cos φ) * (E₀ * σ * Real.cos φ) -
          (E₀ * σ * Real.sin φ) * (-(E₀ * Real.sin φ))
        = σ * E₀ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = σ * E₀ ^ 2 := by rw [hsc, mul_one]
  exact ⟨hsq, hmean, hkick, hbeam, hpoynt1, hpoynt2⟩

/-! ### Two transverse polarizations of a null plane wave -/

/-- The spatial frame vectors `e₁` and `e₂` are linearly independent. -/
lemma e1_e2_linearIndependent {a b : ℝ} (h : a • e1 + b • e2 = 0) : a = 0 ∧ b = 0 := by
  let cK : Quat →ₗ[ℝ] ℝ :=
    { toFun := fun q => q.imK, map_add' := fun x y => by simp, map_smul' := fun r x => by simp }
  let cI : Quat →ₗ[ℝ] ℝ :=
    { toFun := fun q => q.imI, map_add' := fun x y => by simp, map_smul' := fun r x => by simp }
  let cJ : Quat →ₗ[ℝ] ℝ :=
    { toFun := fun q => q.imJ, map_add' := fun x y => by simp, map_smul' := fun r x => by simp }
  have hpack : qK ⊗ₜ[ℝ] (a • qI + b • qJ) = 0 := by
    have h1 : a • e1 = qK ⊗ₜ[ℝ] (a • qI) := by
      simp [e1, pure, ← TensorProduct.tmul_smul]
    have h2 : b • e2 = qK ⊗ₜ[ℝ] (b • qJ) := by
      simp [e2, pure, ← TensorProduct.tmul_smul]
    rw [h1, h2, ← TensorProduct.tmul_add] at h
    exact h
  let read (c : Quat →ₗ[ℝ] ℝ) :=
    (TensorProduct.lid ℝ ℝ).toLinearMap ∘ₗ TensorProduct.map cK c
  have hread (c : Quat →ₗ[ℝ] ℝ) :
      read c (qK ⊗ₜ[ℝ] (a • qI + b • qJ)) = c (a • qI + b • qJ) := by
    simp [read, cK, qK, TensorProduct.map_tmul, TensorProduct.lid_tmul]
  have ha : a = 0 := by
    have h0 := congrArg (read cI) hpack
    rw [hread cI] at h0
    simpa [cI, qI, qJ] using h0
  have hb : b = 0 := by
    have h0 := congrArg (read cJ) hpack
    rw [hread cJ] at h0
    simpa [cJ, qI, qJ] using h0
  exact ⟨ha, hb⟩

/-- A `+z` plane wave with `B = ẑ × E` is Clifford-null exactly when `E₃ = 0`.
The null waves are the real span of the two linear polarizations
`(E, B) = (E₁, 0, 0, 0, E₁, 0)` and `(0, E₂, 0, -E₂, 0, 0)`, and the map
`(E₁, E₂) ↦ F` is injective. -/
theorem transverse_plusZ_two_polarizations (E₁ E₂ E₃ : ℝ) :
    (faraday E₁ E₂ E₃ (-E₂) E₁ 0 * faraday E₁ E₂ E₃ (-E₂) E₁ 0 = 0 ↔ E₃ = 0) ∧
    (E₃ = 0 →
      faraday E₁ E₂ E₃ (-E₂) E₁ 0 =
        E₁ • faraday 1 0 0 0 1 0 + E₂ • faraday 0 1 0 (-1) 0 0) ∧
    (∀ E₁' E₂' : ℝ,
      faraday E₁ E₂ 0 (-E₂) E₁ 0 = faraday E₁' E₂' 0 (-E₂') E₁' 0 →
        E₁ = E₁' ∧ E₂ = E₂') := by
  have hone : (1 : Bi) ≠ 0 := by
    intro h1
    let cRe : Quat →ₗ[ℝ] ℝ :=
      { toFun := fun q => q.re, map_add' := fun x y => by simp, map_smul' := fun r x => by simp }
    have h0 := congrArg ((TensorProduct.lid ℝ ℝ).toLinearMap ∘ₗ TensorProduct.map cRe cRe) h1
    rw [one_def] at h0
    simp [TensorProduct.map_tmul, TensorProduct.lid_tmul, cRe] at h0
  have hsq := faraday_sq E₁ E₂ E₃ (-E₂) E₁ 0
  have hcoeff : E₁ ^ 2 + E₂ ^ 2 + E₃ ^ 2 - ((-E₂) ^ 2 + E₁ ^ 2 + 0 ^ 2) = E₃ ^ 2 := by ring
  have hdot : 2 * (E₁ * -E₂ + E₂ * E₁ + E₃ * 0) = 0 := by ring
  rw [hcoeff, hdot, zero_smul, sub_zero] at hsq
  refine ⟨?_, ?_, ?_⟩
  · rw [hsq, smul_eq_zero, or_iff_left hone, sq_eq_zero_iff]
  · intro hE3
    rw [hE3]
    unfold faraday
    module
  · intro E₁' E₂' hEq
    have hkick := faraday_lorentz_force E₁ E₂ 0 (-E₂) E₁ 0 0 0 0
    have hkick' := faraday_lorentz_force E₁' E₂' 0 (-E₂') E₁' 0 0 0 0
    have hsame : (1 / 2 : ℝ) • (faraday E₁ E₂ 0 (-E₂) E₁ 0 * fourVel 0 0 0 -
        fourVel 0 0 0 * faraday E₁ E₂ 0 (-E₂) E₁ 0) =
        (1 / 2 : ℝ) • (faraday E₁' E₂' 0 (-E₂') E₁' 0 * fourVel 0 0 0 -
          fourVel 0 0 0 * faraday E₁' E₂' 0 (-E₂') E₁' 0) := by
      rw [hEq]
    rw [hkick, hkick'] at hsame
    simp only [mul_zero, zero_mul, sub_zero, add_zero, zero_smul, zero_add] at hsame
    have hdiff : (E₁ - E₁') • e1 + (E₂ - E₂') • e2 = 0 := by
      rw [sub_smul, sub_smul]
      have hsub : E₁ • e1 + E₂ • e2 - (E₁' • e1 + E₂' • e2) = 0 := sub_eq_zero.mpr hsame
      convert hsub using 1
      abel
    obtain ⟨hE₁, hE₂⟩ := e1_e2_linearIndependent hdiff
    exact ⟨eq_of_sub_eq_zero hE₁, eq_of_sub_eq_zero hE₂⟩

end DoubleSpacetimeTheory
