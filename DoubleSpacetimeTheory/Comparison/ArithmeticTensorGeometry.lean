import DoubleSpacetimeTheory.Algebra.PGA
import DoubleSpacetimeTheory.Discrete.Factorization
import DoubleSpacetimeTheory.Gravity.Constitutive
import DoubleSpacetimeTheory.Kinematics.EllipticLevel
import DoubleSpacetimeTheory.Kinematics.ThreeSphereLog
import DoubleSpacetimeTheory.Quantum.DiracGravity
import DoubleSpacetimeTheory.Quantum.Entanglement
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Machine-checked DST claims in the arithmetic-tensor comparison

This module gathers the DST identities used in
`papers/japanese/dst-arithmetic-tensor-geometry-ja.tex` and records the comparisons that are
proved here rather than only cited:

* concurrence lies in `[0, 1]`, vanishes on product states, and equals `1` on the singlet;
* the future light-cone filter has the cross term `2 Re(u† σ^μ v)`;
* `E_g[2] ≃ ℤ/2ℤ × ℤ/2ℤ`;
* null translators are strictly commutative, while the matrix model `(I + 2X)(I + 2Y)` is the
  mod-`4` truncation and its commutator can be nonzero mod `8`;
* for coprime `m, n`, the function space `ℂ[ℤ/(mn)ℤ]` is the tensor product
  `ℂ[ℤ/mℤ] ⊗ ℂ[ℤ/nℤ]`.
-/

namespace DoubleSpacetimeTheory

open DualFourier Matrix Real

/-! ### Section 2: fixed-dimension algebra, dual map, relative motors -/

theorem dst_frame_sectors_and_dimension :
    e0 * e0 = -1 ∧ e1 * e1 = 1 ∧ e2 * e2 = 1 ∧ e3 * e3 = 1 ∧
      biI * biI = 1 ∧ biJ * biJ = 1 ∧ biK * biK = 1 ∧
      bI * bI = -1 ∧ bJ * bJ = -1 ∧ bK * bK = -1 ∧
      pseudoscalar * pseudoscalar = -1 ∧
      Module.finrank ℝ Bi = 16 ∧
      Module.finrank ℝ (Bi × Bi) = 32 := by
  refine ⟨e0_sq, e1_sq, e2_sq, e3_sq, biI_sq, biJ_sq, biK_sq, bI_sq, bJ_sq, bK_sq,
    pseudoscalar_sq, finrank_bi, ?_⟩
  rw [Module.finrank_prod, finrank_bi]

/-- `G(3,1,1)` is additively the product of two copies of `Cl(3,1)`. -/
def pgaAddEquiv : PGA ≃ Bi × Bi where
  toFun x := (x.re, x.eps)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem dst_dual_square (t x y z : ℝ) :
    let X := t • e0 + x • e1 + y • e2 + z • e3
    (X * pseudoscalar) * (X * pseudoscalar) = X * X :=
  dual_preserves_square t x y z

theorem dst_relational_cocycle (R : PGA) (hR1 : R * PGA.rev R = 1) (hR2 : PGA.rev R * R = 1)
    (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ : ℝ) :
    let Ma := PGA.motor R a₀ a₁ a₂ a₃
    let Mb := PGA.motor R b₀ b₁ b₂ b₃
    let Mc := PGA.motor R c₀ c₁ c₂ c₃
    PGA.rev Ma * Mb = PGA.translator (b₀ - a₀) (b₁ - a₁) (b₂ - a₂) (b₃ - a₃) ∧
      (PGA.rev Ma * Mb) * (PGA.rev Mb * Mc) = PGA.rev Ma * Mc := by
  have h := PGA.motor_unitary_and_relational_space R hR1 hR2 a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃
    c₀ c₁ c₂ c₃
  exact ⟨h.2.2.1, h.2.2.2⟩

/-! ### Section 3.1: concurrence -/

theorem dst_concurrence (Ψ : TwoSpinor) (u v : DualSpinor) :
    0 ≤ concurrence Ψ ∧ concurrence Ψ ≤ 1 ∧
      concurrence (prodState u v) = 0 ∧
      concurrence singlet = 1 :=
  concurrence_unitInterval_product_singlet Ψ u v

/-! ### Section 3.2: light-cone interference, rest current, chord, cocycle -/

theorem dst_lightCone_interference (u v : DualSpinor) (μ : Fin 4) :
    lightConeFilter (u + v) μ =
      lightConeFilter u μ + lightConeFilter v μ + 2 * (spinorPauliForm μ u v).re :=
  lightConeFilter_interference u v μ

theorem dst_rest_current (u : DualSpinor) :
    diracCurrent u (fun k => Complex.I * u k) = ![2 * spinorNormSq u, 0, 0, 0] ∧
      Q31 (diracCurrent u (fun k => Complex.I * u k)) = -4 * spinorNormSq u ^ 2 :=
  diracCurrent_rest_pair u

theorem dst_chord (χ α : ℝ) :
    chordMoment χ 0 = 0 ∧ chordMoment χ π = 0 ∧ chordMoment 0 α = 0 ∧
      chordMoment χ (-α) = -chordMoment χ α :=
  ⟨(chordMoment_properties χ α).1, (chordMoment_properties χ α).2.1,
    (chordMoment_properties χ α).2.2.1, (chordMoment_properties χ α).2.2.2.1⟩

/-! ### Section 3.3: Weyl phase, circle/hyperbola, level curve, 2-torsion -/

theorem dst_weyl {N : ℕ} [NeZero N] (r s : ZMod N) (f : ZMod N → ℂ) (j : ZMod N) :
    dualCircleClock r (dualCircleShift s f) j =
      dualCircleChar r s * dualCircleShift s (dualCircleClock r f) j :=
  dualCircle_weyl r s f j

theorem dst_support_uncertainty {N : ℕ} [NeZero N] {f : ZMod N → ℂ} (hf : ∃ j, f j ≠ 0) :
    N ≤ f.support.ncard * (dualCircleFourier f).support.ncard :=
  dualCircle_support_uncertainty hf

theorem dst_gammaEff (α θ : ℝ) : gammaEff α θ = Real.cosh α - Real.sinh α * Real.sin θ := rfl

theorem dst_circle_hyperbola (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    Fintype.card {q : ZMod p × ZMod p // q.1 ^ 2 - q.2 ^ 2 = 1} = p - 1 ∧
      Fintype.card {q : ZMod p × ZMod p // q.1 ^ 2 + q.2 ^ 2 = 1} = p + 1 := by
  have hp2 : p ≠ 2 := by omega
  exact ⟨hyperbola_card p hp2, circle_card_three_mod_four p hp⟩

/-! ### Section 4: signed time, and the mod-4 / mod-8 null cutoff -/

theorem dst_signed_time (U : ℝ) : -1 ≤ fieldOmega U ∧ fieldOmega U ≤ 1 := by
  unfold fieldOmega
  exact ⟨neg_one_le_cos _, cos_le_one _⟩

theorem dst_angles_do_not_add (β₁ β₂ : ℝ) :
    cos (β₁ + β₂) = cos β₁ * cos β₂ - sin β₁ * sin β₂ :=
  angles_do_not_add β₁ β₂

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

/-- Null translation inside `G(3,1,1)` records the commutative mod-`4` truncation and cannot
retain a mod-`8` commutator: the translators commute exactly, while there exist integer matrices
whose commutator is nonzero in `ℤ/8ℤ`. -/
theorem null_translation_blocks_mod8
    (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    PGA.translator a₀ a₁ a₂ a₃ * PGA.translator b₀ b₁ b₂ b₃ =
      PGA.translator b₀ b₁ b₂ b₃ * PGA.translator a₀ a₁ a₂ a₃ ∧
      (1 + (2 : ZMod 8) • shearX) * (1 + (2 : ZMod 8) • shearY) -
          ((1 + (2 : ZMod 8) • shearY) * (1 + (2 : ZMod 8) • shearX)) ≠ 0 :=
  ⟨(translator_commutes a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃).1, shear_commutator_nonzero_mod8⟩

/-! ### Section 5: coprime lattice factorization, area law, finite return -/

/-- Coprime factorization `ℂ[ℤ/(mn)ℤ] ≃ ℂ[ℤ/mℤ] ⊗ ℂ[ℤ/nℤ]`. -/
noncomputable def dst_crt_factorization {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) :=
  dualCircleCRTLinearEquiv h

/-- The `2`-torsion of an elliptic level curve is the Klein group. -/
noncomputable def dst_two_torsion {F : Type*} [Field F] [DecidableEq F] (g : F)
    [hE : (levelCurve g).IsElliptic] (hg : g ≠ 0) (hg1 : g ^ 2 ≠ 1) (h2 : (2 : F) ≠ 0) :=
  levelTwoTorsionEquiv g hg hg1 h2

theorem dst_area_law (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, 4 * k) = 2 * K * (K + 1) :=
  surface_mode_count_area_law K

end DoubleSpacetimeTheory
