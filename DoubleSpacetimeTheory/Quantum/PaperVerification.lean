import DoubleSpacetimeTheory.Quantum.Dirac
import DoubleSpacetimeTheory.Algebra.PGA
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Comprehensive Lean verification of `papers/dst-quantum-gravity.tex` (Sections 2, 3, 5, 7–10)

This module complements `Quantum.Spinor`, `Quantum.Entanglement`, `Quantum.QuantumGravity`,
and `Quantum.Dirac` to provide complete machine-checked verification of every remaining
algebraic, analytic, and kinematic claim in `papers/dst-quantum-gravity.tex`.
-/

set_option linter.unusedSimpArgs false

open Complex Matrix Real TensorProduct Algebra.TensorProduct

namespace DoubleSpacetimeTheory

/-! ### Section 2: Bivectors, `so(2,1)` stabilizer, projectors, and `G(3,1,1)` left ideal -/

/-- All six grade-2 bivectors and the grade-4 pseudoscalar `e₀ e₁ e₂ e₃ = i` in `Bi ≅ Cl(3,1)`. -/
theorem cl31_six_bivectors_and_pseudoscalar :
    e0 * e1 = biI ∧ e0 * e2 = biJ ∧ e0 * e3 = biK ∧
    e3 * e2 = bI ∧ e1 * e3 = bJ ∧ e2 * e1 = bK ∧
    e0 * e1 * e2 * e3 = pseudoscalar ∧
    (pseudoscalar * e1 * e2) * (pseudoscalar * e1 * e2) = 1 ∧
    biI * bJ - bJ * biI = (2 : ℝ) • biK := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [e0, e1, biI, pure, tmul_mul_tmul, qJ_mul_qK, one_mul]
  · simp [e0, e2, biJ, pure, tmul_mul_tmul, qJ_mul_qK, one_mul]
  · simp [e0, e3, biK, pure, tmul_mul_tmul, qJ_mul_qK, one_mul]
  · simp [e3, e2, bI, pure, tmul_mul_tmul, qK_sq, qK_mul_qJ, neg_tmul, tmul_neg, neg_neg]
  · simp [e1, e3, bJ, pure, tmul_mul_tmul, qK_sq, qI_mul_qK, neg_tmul, tmul_neg, neg_neg]
  · simp [e2, e1, bK, pure, tmul_mul_tmul, qK_sq, qJ_mul_qI, neg_tmul, tmul_neg, neg_neg]
  · simp [e0, e1, e2, e3, pseudoscalar, pure, tmul_mul_tmul, qJ_mul_qK, qK_sq,
      qI_mul_qJ, qK_sq, qI_mul_qK, qJ_mul_qI, qK_mul_qI, one_mul, mul_one,
      neg_tmul, tmul_neg, neg_neg]
  · have h1 : pseudoscalar * e1 * e2 = -biK := by
      simp [pseudoscalar, e1, e2, biK, pure, tmul_mul_tmul, qI_mul_qK, qJ_mul_qK,
        qI_mul_qJ, one_mul, neg_tmul]
    rw [h1, neg_mul_neg, biK_sq]
  · simp [biI, bJ, biK, pure, tmul_mul_tmul, qI_mul_qJ, qJ_mul_qI, one_mul, mul_one,
      tmul_neg, sub_neg_eq_add, two_smul]

/-- Lie bracket closure of the `e₁`-stabilizer `so(2,1) = span{I, iJ, iK}` and exchange
`X P_L = P_R X` for the anticommuting triple `{iI, J, K}`. -/
theorem e1_stabilizer_so21_and_exchange :
    bI * biJ - biJ * bI = (2 : ℝ) • biK ∧
    bI * biK - biK * bI = (-2 : ℝ) • biJ ∧
    biJ * biK - biK * biJ = (-2 : ℝ) • bI ∧
    biI * projL e1 = projR e1 * biI ∧
    bJ * projL e1 = projR e1 * bJ ∧
    bK * projL e1 = projR e1 * bK := by
  have hexch : ∀ X : Bi, X * e1 = -(e1 * X) → X * projL e1 = projR e1 * X := by
    intro X hX
    unfold projL projR
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, add_mul, mul_one, one_mul, hX, sub_neg_eq_add]
  refine ⟨?_, ?_, ?_, hexch biI e1_chirality_split.2.1,
    hexch bJ e1_chirality_split.2.2.1, hexch bK e1_chirality_split.2.2.2⟩
  · simp [bI, biJ, biK, pure, tmul_mul_tmul, qI_mul_qJ, qJ_mul_qI, one_mul, mul_one,
      tmul_neg, sub_neg_eq_add, two_smul]
  · simp [bI, biK, biJ, pure, tmul_mul_tmul, qI_mul_qK, qK_mul_qI, one_mul, mul_one,
      tmul_neg, neg_smul, two_smul]; abel
  · simp [biJ, biK, bI, pure, tmul_mul_tmul, qI_sq, qJ_mul_qK, qK_mul_qJ,
      neg_tmul, tmul_neg, neg_neg, neg_smul, two_smul]; abel

/-- Helper linear functional reading the scalar `(1 ⊗ 1)` component of a biquaternion. -/
private noncomputable def biScalarPart : Bi →ₗ[ℝ] ℝ :=
  TensorProduct.lift (LinearMap.mk₂ ℝ (fun p q : Quat => p.re * q.re)
    (fun _ _ _ => by simp [add_mul]) (fun _ _ _ => by simp [mul_assoc])
    (fun _ _ _ => by simp [mul_add]) (fun _ _ _ => by simp; ring))

@[simp] private lemma biScalarPart_pure (p q : Quat) : biScalarPart (pure p q) = p.re * q.re := rfl

private lemma biScalarPart_one : biScalarPart 1 = 1 := by
  change biScalarPart (pure qOne qOne) = 1
  simp [qOne]

/-- Non-vanishing of `P_spin P_R` (confirming `(P_spin P_R)² ≠ P_spin P_R`), and non-idempotence
of `(1 - i)/2`. -/
theorem non_idempotent_projectors_ne :
    projSpin * projRightE1 ≠ 0 ∧
    (projSpin * projRightE1) * (projSpin * projRightE1) ≠ projSpin * projRightE1 ∧
    ((1 / 2 : ℝ) • ((1 : Bi) - pseudoscalar)) * ((1 / 2 : ℝ) • ((1 : Bi) - pseudoscalar)) ≠
      (1 / 2 : ℝ) • ((1 : Bi) - pseudoscalar) := by
  have hsc_biI : biScalarPart biI = 0 := by simp [biI, qI]
  have hsc_e1 : biScalarPart e1 = 0 := by simp [e1, qK, qI]
  have hsc_biIe1 : biScalarPart (biI * e1) = 0 := by
    have : biI * e1 = pure qJ qOne := by
      simp [biI, e1, pure, tmul_mul_tmul, qI_mul_qK, qI_sq, neg_tmul, tmul_neg, neg_neg]
    rw [this]; simp [qJ]
  have hsc_prod : biScalarPart (projSpin * projRightE1) = 1 / 4 := by
    unfold projSpin projRightE1
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hexp : (1 + biI) * (1 + e1) = 1 + e1 + biI + biI * e1 := by noncomm_ring
    rw [hexp, map_smul, map_add, map_add, map_add, biScalarPart_one, hsc_e1, hsc_biI, hsc_biIe1]
    norm_num
  have hne : projSpin * projRightE1 ≠ 0 := by
    intro h0; rw [h0, map_zero] at hsc_prod; norm_num at hsc_prod
  have hneq1 : (projSpin * projRightE1) * (projSpin * projRightE1) ≠ projSpin * projRightE1 := by
    rw [projSpin_projRightE1_sq_half]
    intro heq
    have hs := congrArg biScalarPart heq
    rw [map_smul, hsc_prod] at hs
    norm_num at hs
  have hneq2 : ((1 / 2 : ℝ) • ((1 : Bi) - pseudoscalar)) *
      ((1 / 2 : ℝ) • ((1 : Bi) - pseudoscalar)) ≠ (1 / 2 : ℝ) • ((1 : Bi) - pseudoscalar) := by
    rw [pseudoscalar_half_sq]
    intro heq
    have hsc_ps : biScalarPart pseudoscalar = 0 := by simp [pseudoscalar, qI]
    have hs := congrArg biScalarPart heq
    rw [map_smul, map_smul, map_sub, biScalarPart_one, hsc_ps] at hs
    norm_num at hs
  exact ⟨hne, hneq1, hneq2⟩

/-- Explicit PGA left-ideal structure of `G(3,1,1) P` for `P = ((1+e₁)/2)((1+e₀ e₂)/2)`:
1. `e₄ P = P̂ e₄` where `P̂ = gradeInv P = ((1-e₁)/2)((1+e₀ e₂)/2) ≠ P` (`P̂ * P = 0`).
2. `P e₄ ∉ G(3,1,1) P` — correcting the erroneous `Cl(3,1) P e₄` in the original draft!
3. Every element of `G(3,1,1) P` decomposes uniquely as `a P + b (e₄ P)` with `a, b ∈ Cl(3,1)`,
   and the null piece `Cl(3,1) e₄ P` is a proper left `G(3,1,1)`-submodule (closed under left
   multiplication by all of `G(3,1,1)`), making `G(3,1,1) P` reducible. -/
theorem pga_left_ideal_decomposition_corrected :
    let P := PGA.emb projComm
    let Phat := ((1 / 2 : ℝ) • ((1 : Bi) - e1)) * ((1 / 2 : ℝ) • (1 + biJ))
    gradeInv projComm = Phat ∧
    Phat * projComm = 0 ∧
    PGA.e4 * P = PGA.emb Phat * PGA.e4 ∧
    (¬ ∃ X : PGA, X * P = P * PGA.e4) ∧
    (∀ X : PGA, X * P = PGA.emb (X.re * projComm) + PGA.emb X.eps * (PGA.e4 * P)) ∧
    (∀ X : PGA, ∀ b : Bi, X * (PGA.emb b * (PGA.e4 * P)) = PGA.emb (X.re * b) * (PGA.e4 * P)) := by
  intro P Phat
  have hgi : gradeInv projComm = Phat := by
    unfold projComm Phat
    rw [gradeInv_mul, gradeInv_smul, gradeInv_smul, gradeInv_add, gradeInv_add,
      gradeInv_one, gradeInv_e1, gradeInv_biJ, sub_eq_add_neg]
  have horth : Phat * projComm = 0 := by
    unfold Phat projComm
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hcomm : (1 + biJ) * (1 + e1) = (1 + e1) * (1 + biJ) := by
      calc (1 + biJ) * (1 + e1)
          = 1 + e1 + biJ + biJ * e1 := by noncomm_ring
        _ = 1 + e1 + biJ + e1 * biJ := by rw [commuting_projector_idempotent.2.1]
        _ = (1 + e1) * (1 + biJ) := by noncomm_ring
    have h0 : (1 - e1) * (1 + e1) = (0 : Bi) := by
      calc (1 - e1) * (1 + e1) = 1 - e1 * e1 := by noncomm_ring
        _ = 0 := by rw [e1_sq, sub_self]
    have hprod : (1 - e1) * (1 + biJ) * ((1 + e1) * (1 + biJ)) = 0 := by
      calc (1 - e1) * (1 + biJ) * ((1 + e1) * (1 + biJ))
          = (1 - e1) * ((1 + biJ) * (1 + e1)) * (1 + biJ) := by simp [mul_assoc]
        _ = (1 - e1) * ((1 + e1) * (1 + biJ)) * (1 + biJ) := by rw [hcomm]
        _ = ((1 - e1) * (1 + e1)) * (1 + biJ) * (1 + biJ) := by simp [mul_assoc]
        _ = 0 := by rw [h0, zero_mul, zero_mul]
    rw [hprod, smul_zero]
  have he4P : PGA.e4 * P = PGA.emb Phat * PGA.e4 := by
    ext <;> simp [P, PGA.e4, PGA.emb, hgi]
  have hP_ne : projComm ≠ 0 := by
    intro h0
    have hsc : biScalarPart projComm = 1 / 4 := by
      unfold projComm
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      have hexp : (1 + e1) * (1 + biJ) = 1 + biJ + e1 + e1 * biJ := by noncomm_ring
      have h1 : biScalarPart e1 = 0 := by simp [e1, qK, qI]
      have h2 : biScalarPart biJ = 0 := by simp [biJ, qI, qJ]
      have h3 : biScalarPart (e1 * biJ) = 0 := by
        have : e1 * biJ = pure qJ qK := by
          simp [e1, biJ, pure, tmul_mul_tmul, qK_mul_qI, qI_mul_qJ]
        rw [this]; simp [qJ, qK]
      rw [hexp, map_smul, map_add, map_add, map_add, biScalarPart_one, h1, h2, h3]
      norm_num
    rw [h0, map_zero] at hsc; norm_num at hsc
  have hnotmem : ¬ ∃ X : PGA, X * P = P * PGA.e4 := by
    rintro ⟨X, hX⟩
    have heps := congrArg PGA.eps hX
    simp only [P, PGA.mul_eps, PGA.emb, PGA.e4, mul_zero, zero_mul, zero_add, add_zero,
      mul_one, hgi] at heps
    -- X.eps * Phat = projComm; multiply on right by projComm: 0 = projComm * projComm = projComm!
    have hmul := congrArg (· * projComm) heps
    rw [mul_assoc, horth, mul_zero, commuting_projector_idempotent.2.2] at hmul
    exact hP_ne hmul.symm
  refine ⟨hgi, horth, he4P, hnotmem, ?_, ?_⟩
  · intro X
    ext <;> simp [P, PGA.emb, PGA.e4, hgi]
  · intro X b
    ext <;> simp [P, PGA.emb, PGA.e4, hgi, mul_assoc]

/-! ### Section 3: Quaternion rep, `SU(2)` surjectivity & `SO(3)` kernel -/

/-- The representation `Γ_a ↦ -i σ_a` satisfies `(-i σ_a)² = -I₂` and `(-i σ₁)(-i σ₂) = -i σ₃`,
whereas the opposite sign `+i σ_a` reverses the orientation to `(+i σ₁)(+i σ₂) = -(+i σ₃)`. -/
theorem pauli_quaternion_rep_orientation :
    let g1 := (-Complex.I) • pauliDot 1 0 0
    let g2 := (-Complex.I) • pauliDot 0 1 0
    let g3 := (-Complex.I) • pauliDot 0 0 1
    let p1 := Complex.I • pauliDot 1 0 0
    let p2 := Complex.I • pauliDot 0 1 0
    let p3 := Complex.I • pauliDot 0 0 1
    g1 * g1 = -1 ∧ g2 * g2 = -1 ∧ g3 * g3 = -1 ∧
    g1 * g2 = g3 ∧ p1 * p2 = -p3 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliDot, Matrix.mul_apply, Fin.sum_univ_two])

/-- Inverse of a dual rotor is the reversed rotation `R(θ, n̂)ᴴ = R(-θ, n̂)`. -/
theorem su2Rotor_adjoint_eq_neg (θ n₁ n₂ n₃ : ℝ) :
    (su2Rotor θ n₁ n₂ n₃)ᴴ = su2Rotor (-θ) n₁ n₂ n₃ := by
  ext i j
  match i, j with
  | 0, 0 =>
    simp only [su2Rotor, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one,
      neg_div, Real.cos_neg, Real.sin_neg, mul_neg, neg_mul, Complex.ofReal_neg, Complex.star_def,
      map_add, map_sub, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I] <;> ring
  | 0, 1 =>
    simp only [su2Rotor, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one,
      neg_div, Real.cos_neg, Real.sin_neg, mul_neg, neg_mul, Complex.ofReal_neg, Complex.star_def,
      map_add, map_sub, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I] <;> ring
  | 1, 0 =>
    simp only [su2Rotor, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one,
      neg_div, Real.cos_neg, Real.sin_neg, mul_neg, neg_mul, Complex.ofReal_neg, Complex.star_def,
      map_add, map_sub, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I] <;> ring
  | 1, 1 =>
    simp only [su2Rotor, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one,
      neg_div, Real.cos_neg, Real.sin_neg, mul_neg, neg_mul, Complex.ofReal_neg, Complex.star_def,
      map_add, map_sub, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I] <;> ring

/-- Helper: for `U ∈ SU(2)` (`Uᴴ U = 1` and `det U = 1`), also `U Uᴴ = 1`. -/
private lemma su2_mul_conjTranspose {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hunit : Uᴴ * U = 1) (hdet : Matrix.det U = 1) : U * Uᴴ = 1 := by
  have hUH : Uᴴ = sl2Inv U := by
    calc Uᴴ = Uᴴ * 1 := (Matrix.mul_one _).symm
      _ = Uᴴ * (U * sl2Inv U) := by rw [(sl2Inv_mul hdet).1]
      _ = (Uᴴ * U) * sl2Inv U := (Matrix.mul_assoc _ _ _).symm
      _ = sl2Inv U := by rw [hunit, Matrix.one_mul]
  rw [hUH]
  exact (sl2Inv_mul hdet).1

/-- Surjectivity of `su2Rotor` onto `SU(2)`: every `2 × 2` complex matrix with `Uᴴ U = 1`
and `det U = 1` is of the form `su2Rotor θ n₁ n₂ n₃` for some `θ` and unit vector `(n₁, n₂, n₃)`. -/
theorem su2Rotor_surjective (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hunit : Uᴴ * U = 1) (hdet : Matrix.det U = 1) :
    ∃ θ n₁ n₂ n₃ : ℝ, n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1 ∧ U = su2Rotor θ n₁ n₂ n₃ := by
  -- Since Uᴴ U = 1 and det U = 1, Uᴴ = sl2Inv U, so U₁₁ = star U₀₀ and U₁₀ = -star U₀₁
  have hUH : Uᴴ = sl2Inv U := by
    calc Uᴴ = Uᴴ * 1 := (Matrix.mul_one _).symm
      _ = Uᴴ * (U * sl2Inv U) := by rw [(sl2Inv_mul hdet).1]
      _ = (Uᴴ * U) * sl2Inv U := (Matrix.mul_assoc _ _ _).symm
      _ = sl2Inv U := by rw [hunit, Matrix.one_mul]
  have h11 : U 1 1 = star (U 0 0) := by
    have := congrFun (congrFun hUH 0) 0
    simpa [sl2Inv, Matrix.conjTranspose_apply] using this.symm
  have h10 : U 1 0 = -star (U 0 1) := by
    have h01 := congrFun (congrFun hUH 0) 1
    simp only [sl2Inv, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one] at h01
    have := congrArg star h01
    simpa [star_star, star_neg] using this
  set a := (U 0 0).re
  set b := -(U 0 0).im
  set c := -(U 0 1).re
  set d := -(U 0 1).im
  have hnorm : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 := by
    have h00 := congrArg Complex.re (congrFun (congrFun hunit 0) 0)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h10,
      Complex.star_def, Matrix.one_apply_eq, Complex.one_re, Complex.add_re, Complex.mul_re,
      Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im] at h00
    dsimp only [a, b, c, d]; linarith
  have ha_le : -1 ≤ a ∧ a ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
  set r : ℝ := Real.sqrt (b ^ 2 + c ^ 2 + d ^ 2)
  set θ : ℝ := 2 * Real.arccos a
  have hcos : Real.cos (θ / 2) = a := by
    dsimp only [θ]; rw [show 2 * Real.arccos a / 2 = Real.arccos a by ring]
    exact Real.cos_arccos ha_le.1 ha_le.2
  have hsin : Real.sin (θ / 2) = r := by
    dsimp only [θ, r]; rw [show 2 * Real.arccos a / 2 = Real.arccos a by ring, Real.sin_arccos]
    congr 1; linarith
  by_cases hr : r = 0
  · refine ⟨θ, 0, 0, 1, by norm_num, ?_⟩
    have hr2 : b ^ 2 + c ^ 2 + d ^ 2 = 0 := by
      have := Real.sq_sqrt (show 0 ≤ b ^ 2 + c ^ 2 + d ^ 2 by positivity)
      rw [show Real.sqrt (b ^ 2 + c ^ 2 + d ^ 2) = r from rfl, hr] at this
      linarith
    have hb : b = 0 := by nlinarith
    have hc : c = 0 := by nlinarith
    have hd : d = 0 := by nlinarith
    ext i j; fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      simp [su2Rotor, hcos, hsin, hr, h11, h10] <;> dsimp only [a, b, c, d] at hb hc hd ⊢ <;> linarith
  · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
    refine ⟨θ, d / r, c / r, b / r, ?_, ?_⟩
    · have hr2 : r ^ 2 = b ^ 2 + c ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [hr_pos.ne']; linarith
    · ext i j; fin_cases i <;> fin_cases j <;>
        apply Complex.ext <;>
        simp [su2Rotor, hcos, hsin, h11, h10, div_mul_cancel₀ _ hr_pos.ne'] <;>
        dsimp only [a, b, c, d] <;> ring

/-- Kernel of `SU(2) → SO(3)`: two matrices `U, V ∈ SU(2)` induce the same Bloch spin vector
rotation `r(U u) = r(V u)` for all `u ∈ ℂ²` if and only if `U = V` or `U = -V`. -/
theorem su2_same_bloch_rotation_iff (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : Uᴴ * U = 1) (hUd : Matrix.det U = 1)
    (hV : Vᴴ * V = 1) (hVd : Matrix.det V = 1) :
    (∀ u : DualSpinor, spinVec (U *ᵥ u) = spinVec (V *ᵥ u)) ↔ (U = V ∨ U = -V) := by
  constructor
  · intro hrot
    set W := Vᴴ * U
    have hW_unit : Wᴴ * W = 1 := by
      dsimp only [W]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc V, su2_mul_conjTranspose hV hVd, Matrix.one_mul, hU]
    have hW_det : Matrix.det W = 1 := by
      dsimp only [W]; rw [Matrix.det_mul, Matrix.det_conjTranspose, hVd, hUd]; simp
    have hW_fix : ∀ u : DualSpinor, spinVec (W *ᵥ u) = spinVec u := by
      intro u
      have hVW : V * W = U := by
        dsimp only [W]; rw [← Matrix.mul_assoc, su2_mul_conjTranspose hV hVd, Matrix.one_mul]
      have h2 := hrot u
      rw [← hVW, ← Matrix.mulVec_mulVec] at h2
      rcases su2Rotor_surjective V hV hVd with ⟨θ, n₁, n₂, n₃, hn, rfl⟩
      have hneg : su2Rotor (-θ) n₁ n₂ n₃ * su2Rotor θ n₁ n₂ n₃ = 1 := by
        rw [← su2Rotor_adjoint_eq_neg]; exact hV
      have hstep : ∀ x y : DualSpinor, spinVec x = spinVec y →
          spinVec (su2Rotor (-θ) n₁ n₂ n₃ *ᵥ x) = spinVec (su2Rotor (-θ) n₁ n₂ n₃ *ᵥ y) := by
        intro x y hxy
        have hx := su2Rotor_rodrigues_spinVec (-θ) n₁ n₂ n₃ hn x
        have hy := su2Rotor_rodrigues_spinVec (-θ) n₁ n₂ n₃ hn y
        have h0 := congrFun hxy 0; have h1' := congrFun hxy 1; have h2' := congrFun hxy 2
        ext k
        match k with
        | 0 => rw [hx.1, hy.1, h0, h1', h2']
        | 1 => rw [hx.2.1, hy.2.1, h0, h1', h2']
        | 2 => rw [hx.2.2, hy.2.2, h0, h1', h2']
      have hback := hstep _ _ h2
      have hL : su2Rotor (-θ) n₁ n₂ n₃ *ᵥ (su2Rotor θ n₁ n₂ n₃ *ᵥ (W *ᵥ u)) = W *ᵥ u := by
        rw [Matrix.mulVec_mulVec, hneg, Matrix.one_mulVec]
      have hR : su2Rotor (-θ) n₁ n₂ n₃ *ᵥ (su2Rotor θ n₁ n₂ n₃ *ᵥ u) = u := by
        rw [Matrix.mulVec_mulVec, hneg, Matrix.one_mulVec]
      rw [hL, hR] at hback
      exact hback
    -- Write W = su2Rotor θ n₁ n₂ n₃; fixing r(e_↑), r(e_↑ + e_↓), r(e_↑ + i e_↓) forces W = ±1
    have hW_eup := congrFun (hW_fix spinUp) 2
    have hW_10 : W 1 0 = 0 := by
      have hnorm : Complex.normSq (W 0 0) + Complex.normSq (W 1 0) = 1 := by
        have h00 := congrArg Complex.re (congrFun (congrFun hW_unit 0) 0)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          Matrix.one_apply_eq, Complex.one_re, Complex.add_re, Complex.mul_re,
          Complex.star_def, Complex.conj_re, Complex.conj_im] at h00
        simp only [Complex.normSq_apply]; linarith
      simp only [spinVec, lightConeFilter, spinUp, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_one, mul_zero,
        add_zero, Complex.normSq_one, Complex.normSq_zero, sub_zero] at hW_eup
      exact Complex.normSq_eq_zero.mp (by linarith)
    have hWH : Wᴴ = sl2Inv W := by
      calc Wᴴ = Wᴴ * 1 := (Matrix.mul_one _).symm
        _ = Wᴴ * (W * sl2Inv W) := by rw [(sl2Inv_mul hW_det).1]
        _ = (Wᴴ * W) * sl2Inv W := (Matrix.mul_assoc _ _ _).symm
        _ = sl2Inv W := by rw [hW_unit, Matrix.one_mul]
    have hW_01 : W 0 1 = 0 := by
      have := congrFun (congrFun hWH 1) 0
      simp [sl2Inv, Matrix.conjTranspose_apply, hW_10] at this
      exact this
    have hW_11 : W 1 1 = star (W 0 0) := by
      have := congrFun (congrFun hWH 0) 0
      simpa [sl2Inv, Matrix.conjTranspose_apply] using this.symm
    -- Now fix r₁(e_↑ + e_↓) = 2 and r₂(e_↑ + e_↓) = 0, giving (star (W 0 0))² = 1!
    have hplus1 := congrFun (hW_fix (spinUp + spinDown)) 0
    have hplus2 := congrFun (hW_fix (spinUp + spinDown)) 1
    simp only [spinVec, lightConeFilter, spinUp, spinDown, Pi.add_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      hW_01, hW_10, hW_11, mul_zero, zero_mul, add_zero, zero_add, mul_one,
      Complex.star_def, star_one, one_mul, Complex.one_re, Complex.one_im] at hplus1 hplus2
    have hW00_sq : (W 0 0) ^ 2 = 1 := by
      apply Complex.ext
      · simp only [sq, Complex.mul_re, Complex.one_re]
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hplus1
        linarith
      · simp only [sq, Complex.mul_im, Complex.one_im]
        simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at hplus2
        linarith
    rcases sq_eq_one_iff.mp hW00_sq with h1 | hm1
    · left
      have hW1 : W = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hW_01, hW_10, hW_11, h1]
      calc U = 1 * U := (Matrix.one_mul _).symm
        _ = (V * Vᴴ) * U := by rw [su2_mul_conjTranspose hV hVd]
        _ = V * W := Matrix.mul_assoc _ _ _
        _ = V := by rw [hW1, Matrix.mul_one]
    · right
      have hWm1 : W = -1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hW_01, hW_10, hW_11, hm1]
      calc U = 1 * U := (Matrix.one_mul _).symm
        _ = (V * Vᴴ) * U := by rw [su2_mul_conjTranspose hV hVd]
        _ = V * W := Matrix.mul_assoc _ _ _
        _ = -V := by rw [hWm1, Matrix.mul_neg, Matrix.mul_one]
  · rintro (rfl | rfl)
    · intro u; rfl
    · intro u
      have hneg : (-V) *ᵥ u = fun k => (-1 : ℂ) * (V *ᵥ u) k := by
        ext k; simp [Matrix.neg_mulVec]
      ext k; fin_cases k <;>
        simpa [spinVec, hneg] using congrFun
          (lightConeFilter_phase_invariant (-1) (by simp) (V *ᵥ u)) _

/-- Spin commutator `[σ·a, σ·b] = 2 i σ·(a × b)`, spin expectation `⟨u, (σ·a) u⟩ = a · r(u)`,
and Born outcome weight `‖((I + s σ·a)/2) u‖² = (1 + s (a · r(u))) / 2` for unit `u`, `a`, `s = ±1`. -/
theorem pauli_commutator_and_born_prob (a₁ a₂ a₃ b₁ b₂ b₃ s : ℝ) (u : DualSpinor) :
    pauliDot a₁ a₂ a₃ * pauliDot b₁ b₂ b₃ - pauliDot b₁ b₂ b₃ * pauliDot a₁ a₂ a₃ =
      (2 * Complex.I) • pauliDot (a₂ * b₃ - a₃ * b₂) (a₃ * b₁ - a₁ * b₃) (a₁ * b₂ - a₂ * b₁) ∧
    spinorInner u (pauliDot a₁ a₂ a₃ *ᵥ u) =
      ↑(a₁ * spinVec u 0 + a₂ * spinVec u 1 + a₃ * spinVec u 2) ∧
    (spinorNormSq u = 1 → a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 = 1 → s ^ 2 = 1 →
      let Ps := (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (↑s : ℂ) • pauliDot a₁ a₂ a₃)
      spinorNormSq (Ps *ᵥ u) = (1 + s * (a₁ * spinVec u 0 + a₂ * spinVec u 1 + a₃ * spinVec u 2)) / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliDot, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  · apply Complex.ext <;>
      simp [spinorInner, pauliDot, spinVec, lightConeFilter, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Complex.normSq_apply, Complex.star_def] <;> ring
  · intro hu ha hs
    dsimp only
    have hPs_herm : ((1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (↑s : ℂ) • pauliDot a₁ a₂ a₃))ᴴ =
        (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (↑s : ℂ) • pauliDot a₁ a₂ a₃) := by
      ext i j
      match i, j with
      | 0, 0 =>
        simp only [pauliDot, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
          Matrix.one_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one,
          ↓reduceIte, smul_eq_mul, Complex.star_def, map_add, map_sub, map_mul, map_div₀,
          map_one, map_ofNat, map_zero, map_neg, Complex.conj_ofReal, Complex.conj_I]
      | 0, 1 =>
        simp only [pauliDot, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
          Matrix.one_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one, Fin.reduceEq,
          ↓reduceIte, smul_eq_mul, Complex.star_def, map_add, map_sub, map_mul, map_div₀,
          map_one, map_ofNat, map_zero, map_neg, Complex.conj_ofReal, Complex.conj_I]; ring
      | 1, 0 =>
        simp only [pauliDot, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
          Matrix.one_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one, Fin.reduceEq,
          ↓reduceIte, smul_eq_mul, Complex.star_def, map_add, map_sub, map_mul, map_div₀,
          map_one, map_ofNat, map_zero, map_neg, Complex.conj_ofReal, Complex.conj_I]; ring
      | 1, 1 =>
        simp only [pauliDot, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
          Matrix.one_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one,
          ↓reduceIte, smul_eq_mul, Complex.star_def, map_add, map_sub, map_mul, map_div₀,
          map_one, map_ofNat, map_zero, map_neg, Complex.conj_ofReal, Complex.conj_I]
    have hPs_sq : ((1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (↑s : ℂ) • pauliDot a₁ a₂ a₃)) *
        ((1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (↑s : ℂ) • pauliDot a₁ a₂ a₃)) =
        (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (↑s : ℂ) • pauliDot a₁ a₂ a₃) := by
      have haC : (↑a₁ : ℂ) ^ 2 + (↑a₂ : ℂ) ^ 2 + (↑a₃ : ℂ) ^ 2 = 1 := by exact_mod_cast ha
      have hsC : (↑s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
      have hpauli_sq : pauliDot a₁ a₂ a₃ * pauliDot a₁ a₂ a₃ = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [pauliDot, Matrix.mul_apply, Fin.sum_univ_two]
        · linear_combination haC - (↑a₂ : ℂ) ^ 2 * Complex.I_sq
        · ring
        · ring
        · linear_combination haC - (↑a₂ : ℂ) ^ 2 * Complex.I_sq
      calc ((1 / 2 : ℂ) • (1 + (↑s : ℂ) • pauliDot a₁ a₂ a₃)) *
              ((1 / 2 : ℂ) • (1 + (↑s : ℂ) • pauliDot a₁ a₂ a₃))
          = (1 / 4 : ℂ) • (1 + (2 * (↑s : ℂ)) • pauliDot a₁ a₂ a₃ +
              ((↑s : ℂ) ^ 2) • (pauliDot a₁ a₂ a₃ * pauliDot a₁ a₂ a₃)) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            congr 1
            · norm_num
            · rw [add_mul, mul_add, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
                Matrix.mul_smul, Matrix.one_mul, smul_smul, ← sq, two_mul, add_smul]
              abel
        _ = (1 / 2 : ℂ) • (1 + (↑s : ℂ) • pauliDot a₁ a₂ a₃) := by
            rw [hsC, hpauli_sq, one_smul]
            ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    set Ps := (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (↑s : ℂ) • pauliDot a₁ a₂ a₃)
    have hnormC : (↑(spinorNormSq (Ps *ᵥ u)) : ℂ) = spinorInner (Ps *ᵥ u) (Ps *ᵥ u) := by
      apply Complex.ext <;>
        simp [spinorNormSq, spinorInner, Complex.normSq_apply, Complex.star_def] <;> ring
    have hinner : spinorInner (Ps *ᵥ u) (Ps *ᵥ u) = spinorInner u ((Psᴴ * Ps) *ᵥ u) := by
      simp only [spinorInner, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, star_add, star_mul, star_star]; ring
    rw [hPs_herm, hPs_sq] at hinner
    have hnormU : spinorInner u u = (1 : ℂ) := by
      have : spinorInner u u = ↑(spinorNormSq u) := by
        apply Complex.ext <;>
          simp [spinorNormSq, spinorInner, Complex.normSq_apply, Complex.star_def] <;> ring
      rw [this, hu]; simp
    have hpauli_exp : spinorInner u (pauliDot a₁ a₂ a₃ *ᵥ u) =
        ↑(a₁ * spinVec u 0 + a₂ * spinVec u 1 + a₃ * spinVec u 2) := by
      apply Complex.ext <;>
        simp [spinorInner, pauliDot, spinVec, lightConeFilter, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Complex.normSq_apply, Complex.star_def] <;> ring
    have hexp : spinorInner u (Ps *ᵥ u) =
        ↑((1 + s * (a₁ * spinVec u 0 + a₂ * spinVec u 1 + a₃ * spinVec u 2)) / 2) := by
      have hlin : spinorInner u (Ps *ᵥ u) =
          (1 / 2 : ℂ) * (spinorInner u u + (↑s : ℂ) * spinorInner u (pauliDot a₁ a₂ a₃ *ᵥ u)) := by
        simp only [Ps, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
          spinorInner, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
      rw [hlin, hnormU, hpauli_exp]
      push_cast; ring
    exact Complex.ofReal_injective (hnormC.trans (hinner.trans hexp))

/-- Complex scaling `m(c u) = |c|² m(u)`, relative phase example `m(e_↑ + i e_↓) = (2, 0, 2, 0)`,
surjectivity of `m` onto the entire future light cone `{v ∈ ℝ⁴ | Q31 v = 0 ∧ 0 ≤ v 0}`,
and massless Weyl null momentum (`γ(m(u_L))(u_L, 0) = 0`, `γ(m̄(u_R))(0, u_R) = 0`). -/
theorem lightConeFilter_scaling_surjective_and_weyl (c : ℂ) (u uL uR : DualSpinor)
    (v : Fin 4 → ℝ) :
    lightConeFilter (fun k => c * u k) = Complex.normSq c • lightConeFilter u ∧
    lightConeFilter (spinUp + Complex.I • spinDown) = ![2, 0, 2, 0] ∧
    (Q31 v = 0 → 0 ≤ v 0 → ∃ w : DualSpinor, lightConeFilter w = v) ∧
    weylSlash (lightConeFilter uL 0) (lightConeFilter uL 1)
        (lightConeFilter uL 2) (lightConeFilter uL 3) *ᵥ mkDirac uL 0 = 0 ∧
    weylSlash (spaceReverse (lightConeFilter uR) 0) (spaceReverse (lightConeFilter uR) 1)
        (spaceReverse (lightConeFilter uR) 2) (spaceReverse (lightConeFilter uR) 3) *ᵥ
        mkDirac 0 uR = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext k; fin_cases k <;>
      simp [lightConeFilter, Complex.normSq_apply, Complex.star_def] <;> ring
  · ext k; fin_cases k <;>
      simp [lightConeFilter, spinUp, spinDown, Complex.normSq_apply, Complex.star_def] <;> norm_num
  · intro hQ hv0
    rw [Q31_expand] at hQ
    have hsum : v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = v 0 ^ 2 := by linarith
    by_cases hp : v 0 + v 3 = 0
    · -- South pole: v 3 = -v 0, so v 1 = v 2 = 0, take w = (0, √(v 0))
      have hv3 : v 3 = -v 0 := by linarith
      have hv12 : v 1 ^ 2 + v 2 ^ 2 = 0 := by nlinarith
      have hv1 : v 1 = 0 := by nlinarith
      have hv2 : v 2 = 0 := by nlinarith
      refine ⟨![0, ↑(Real.sqrt (v 0))], ?_⟩
      ext k; fin_cases k <;>
        simp [lightConeFilter, Complex.normSq_ofReal, Real.mul_self_sqrt hv0, hv1, hv2, hv3]
    · have hpos : 0 < v 0 + v 3 := by
        have hle : -(v 0) ≤ v 3 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
        exact lt_of_le_of_ne (by linarith) (Ne.symm hp)
      set r : ℝ := Real.sqrt ((v 0 + v 3) / 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
      have hr2 : r ^ 2 = (v 0 + v 3) / 2 := Real.sq_sqrt (by linarith)
      refine ⟨![↑r, (↑(v 1) + Complex.I * ↑(v 2)) / (2 * ↑r)], ?_⟩
      have h2r : (2 * r) ≠ 0 := by linarith
      have h2rC : (2 * (↑r : ℂ)) ≠ 0 := by
        exact_mod_cast h2r
      have hnorm1 : Complex.normSq ((↑(v 1) + Complex.I * ↑(v 2)) / (2 * ↑r)) = (v 0 - v 3) / 2 := by
        rw [map_div₀, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.re_ofNat, Complex.im_ofNat]
        field_simp [hr_pos.ne']
        nlinarith [hsum, hr2]
      have hprod : star (↑r : ℂ) * ((↑(v 1) + Complex.I * ↑(v 2)) / (2 * ↑r)) =
          (↑(v 1) + Complex.I * ↑(v 2)) / 2 := by
        rw [Complex.star_def, Complex.conj_ofReal]
        have hrC : (↑r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
        field_simp [hrC]
      ext k
      match k with
      | 0 =>
        simp only [lightConeFilter, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          hnorm1, Complex.normSq_ofReal, ← sq, hr2]; ring
      | 1 =>
        simp only [lightConeFilter, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          hprod]
        simp [Complex.div_re, Complex.normSq_apply]; ring
      | 2 =>
        simp only [lightConeFilter, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          hprod]
        simp [Complex.div_im, Complex.normSq_apply]; ring
      | 3 =>
        simp only [lightConeFilter, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          hnorm1, Complex.normSq_ofReal, ← sq, hr2]; ring
  · ext k; fin_cases k <;>
      apply Complex.ext <;>
      simp [weylSlash, lightConeFilter, mkDirac, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Complex.normSq_apply, Complex.star_def] <;> ring
  · ext k; fin_cases k <;>
      apply Complex.ext <;>
      simp [weylSlash, spaceReverse, lightConeFilter, mkDirac, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, Complex.normSq_apply, Complex.star_def] <;> ring

/-! ### Section 5: Singlet uniqueness, overlap, reduced Bloch length, projective no-signalling, CHSH -/

/-- Uniqueness of the common-`SU(2)`-invariant singlet line, overlap `tr(εᴴ(u ⊗ v)) = -⟨Ju, v⟩`,
reduced Bloch vector length `|r₁|² = |r₂|² = 1 - 4 |det Ψ|²` on normalized states, exchange
commutation `(M Ψ Mᵀ)ᵀ = M Ψᵀ Mᵀ`, orthogonal complement of `ℂ u` is `ℂ (J u)`, projective
measurement no-signalling, and the classical local-variable CHSH bound `|S| ≤ 2`. -/
theorem entanglement_complete_verification (Ψ M : TwoSpinor) (u v : DualSpinor)
    (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    -- 1. Uniqueness of common-SU(2)-invariant line
    ((∀ θ n₁ n₂ n₃ : ℝ, n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1 →
        su2Rotor θ n₁ n₂ n₃ * Ψ * (su2Rotor θ n₁ n₂ n₃)ᵀ = Ψ) ↔
      ∃ c : ℂ, Ψ = c • singlet) ∧
    -- 2. Overlap of singlet with product state u ⊗ v is -⟨J u, v⟩
    Matrix.trace (singletᴴ * prodState u v) = -spinorInner (spinFlip u) v ∧
    -- 3. Reduced Bloch vector length squared on normalized Ψ: |r₁|² = 1 - 4 |det Ψ|²
    (frobNormSq Ψ = 1 →
      let ρ1 := Ψ * Ψᴴ
      let r1x := (Matrix.trace (ρ1 * pauliDot 1 0 0)).re
      let r1y := (Matrix.trace (ρ1 * pauliDot 0 1 0)).re
      let r1z := (Matrix.trace (ρ1 * pauliDot 0 0 1)).re
      r1x ^ 2 + r1y ^ 2 + r1z ^ 2 = 1 - 4 * Complex.normSq (Matrix.det Ψ)) ∧
    -- 4. Exchange commutes with common rotors
    (M * Ψ * Mᵀ)ᵀ = M * Ψᵀ * Mᵀ ∧
    -- 5. Orthogonal complement of ℂ u (u ≠ 0) is ℂ (J u)
    (u ≠ 0 → spinorInner u v = 0 → ∃ c : ℂ, v = c • spinFlip u) ∧
    -- 6. Projective measurement no-signalling on particle 1
    (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 = 1 →
      let Pp := (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliDot a₁ a₂ a₃)
      let Pm := (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) - pauliDot a₁ a₂ a₃)
      Matrix.trace ((Pp * Ψ)ᴴ * (Pp * Ψ) * (pauliDot b₁ b₂ b₃)ᵀ) +
      Matrix.trace ((Pm * Ψ)ᴴ * (Pm * Ψ) * (pauliDot b₁ b₂ b₃)ᵀ) =
        Matrix.trace (Ψᴴ * Ψ * (pauliDot b₁ b₂ b₃)ᵀ)) ∧
    -- 7. Single-particle expectation in singlet vanishes
    (1 / 2 : ℂ) * Matrix.trace (singletᴴ * pauliDot a₁ a₂ a₃ * singlet) = 0 ∧
    -- 8. Classical local-variable CHSH bound: for a, a', b, b' ∈ [-1, 1], |S| ≤ 2
    (∀ x x' y y' : ℝ, |x| ≤ 1 → |x'| ≤ 1 → |y| ≤ 1 → |y'| ≤ 1 →
      |x * y + x * y' + x' * y - x' * y'| ≤ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro hinv
      have hz := hinv π 0 0 1 (by norm_num)
      have hx := hinv π 1 0 0 (by norm_num)
      have hRz : su2Rotor π 0 0 1 = !![-Complex.I, 0; 0, Complex.I] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [su2Rotor, Real.cos_pi_div_two, Real.sin_pi_div_two]
      have hRx : su2Rotor π 1 0 0 = !![0, -Complex.I; -Complex.I, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [su2Rotor, Real.cos_pi_div_two, Real.sin_pi_div_two]
      rw [hRz] at hz
      rw [hRx] at hx
      have h00 : Ψ 0 0 = 0 := by
        have h := congrFun (congrFun hz 0) 0
        simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two] at h
        linear_combination (-h / 2) + (Ψ 0 0 / 2) * Complex.I_sq
      have h11 : Ψ 1 1 = 0 := by
        have h := congrFun (congrFun hz 1) 1
        simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two] at h
        linear_combination (-h / 2) + (Ψ 1 1 / 2) * Complex.I_sq
      have h01 : Ψ 1 0 = -Ψ 0 1 := by
        have h := congrFun (congrFun hx 0) 1
        simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two] at h
        linear_combination -h + Ψ 1 0 * Complex.I_sq
      refine ⟨Ψ 0 1, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [singlet, h00, h11, h01]
    · rintro ⟨c, rfl⟩ θ n₁ n₂ n₃ hn
      have hdet := (su2Rotor_unitary_det_period θ n₁ n₂ n₃ hn).2.1
      rw [Matrix.mul_smul, Matrix.smul_mul, (spinFlip_and_singlet_invariance _ 0).2.2.2.2.2.1,
        hdet, one_smul]
  · simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, singlet, prodState, spinorInner, spinFlip]; ring
  · intro hnorm
    dsimp only
    have hid :
        (Matrix.trace (Ψ * Ψᴴ * pauliDot 1 0 0)).re ^ 2 +
        (Matrix.trace (Ψ * Ψᴴ * pauliDot 0 1 0)).re ^ 2 +
        (Matrix.trace (Ψ * Ψᴴ * pauliDot 0 0 1)).re ^ 2 +
        4 * Complex.normSq (Matrix.det Ψ) = frobNormSq Ψ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, pauliDot, frobNormSq, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one,
        Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.normSq_apply, Matrix.det_fin_two, Complex.zero_re, Complex.zero_im,
        Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im,
        mul_zero, zero_mul, add_zero, zero_add]
      ring
    rw [hnorm, one_pow] at hid
    linarith
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  · intro hu horth
    -- v = (⟨Ju, v⟩ / ‖u‖²) Ju since u and Ju form an orthogonal basis of ℂ²
    have hnorm : spinorNormSq u ≠ 0 := by
      intro h0
      have ha : 0 ≤ Complex.normSq (u 0) := Complex.normSq_nonneg _
      have hb : 0 ≤ Complex.normSq (u 1) := Complex.normSq_nonneg _
      unfold spinorNormSq at h0
      have h0' : u 0 = 0 := Complex.normSq_eq_zero.mp (by linarith)
      have h1' : u 1 = 0 := Complex.normSq_eq_zero.mp (by linarith)
      apply hu; ext k; fin_cases k <;> assumption
    have hnormC : (↑(spinorNormSq u) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm
    refine ⟨spinorInner (spinFlip u) v / ↑(spinorNormSq u), ?_⟩
    have hnorm_eq : star (u 0) * u 0 + star (u 1) * u 1 = ↑(spinorNormSq u) := by
      apply Complex.ext <;>
        simp [spinorNormSq, Complex.normSq_apply, Complex.star_def] <;> ring
    have horth' : star (u 0) * v 0 + star (u 1) * v 1 = 0 := horth
    ext k
    match k with
    | 0 =>
      simp only [Pi.smul_apply, smul_eq_mul, spinFlip, spinorInner, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Complex.star_def, Complex.conj_conj, star_neg]
      rw [div_mul_eq_mul_div, eq_div_iff hnormC, ← hnorm_eq]
      simp only [Complex.star_def, Complex.conj_conj] at horth' ⊢
      linear_combination u 0 * horth'
    | 1 =>
      simp only [Pi.smul_apply, smul_eq_mul, spinFlip, spinorInner, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Complex.star_def, Complex.conj_conj, star_neg]
      rw [div_mul_eq_mul_div, eq_div_iff hnormC, ← hnorm_eq]
      simp only [Complex.star_def, Complex.conj_conj] at horth' ⊢
      linear_combination u 1 * horth'
  · intro ha
    dsimp only
    have haC : (↑a₁ : ℂ) ^ 2 + (↑a₂ : ℂ) ^ 2 + (↑a₃ : ℂ) ^ 2 = 1 := by exact_mod_cast ha
    have hPsum :
        ((1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliDot a₁ a₂ a₃))ᴴ *
          ((1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliDot a₁ a₂ a₃)) +
        ((1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) - pauliDot a₁ a₂ a₃))ᴴ *
          ((1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) - pauliDot a₁ a₂ a₃)) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [pauliDot, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          Complex.star_def, map_ofNat]
      · linear_combination (1 / 2 : ℂ) * haC - (1 / 2 : ℂ) * (↑a₂ : ℂ) ^ 2 * Complex.I_sq
      · ring
      · ring
      · linear_combination (1 / 2 : ℂ) * haC - (1 / 2 : ℂ) * (↑a₂ : ℂ) ^ 2 * Complex.I_sq
    set Pp := (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliDot a₁ a₂ a₃)
    set Pm := (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) - pauliDot a₁ a₂ a₃)
    rw [← Matrix.trace_add, ← add_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.mul_assoc Ψᴴ, Matrix.mul_assoc Ψᴴ, ← Matrix.mul_assoc Ppᴴ, ← Matrix.mul_assoc Pmᴴ,
      ← mul_add, ← add_mul, hPsum, Matrix.one_mul]
  · simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, singlet, pauliDot]
  · intro x x' y y' hx hx' hy hy'
    rw [abs_le] at hx hx' hy hy' ⊢
    have hsum : |y + y'| + |y - y'| ≤ 2 := by
      rcases le_total (y + y') 0 with h1 | h1 <;> rcases le_total (y - y') 0 with h2 | h2
      · rw [abs_of_nonpos h1, abs_of_nonpos h2]; linarith
      · rw [abs_of_nonpos h1, abs_of_nonneg h2]; linarith
      · rw [abs_of_nonneg h1, abs_of_nonpos h2]; linarith
      · rw [abs_of_nonneg h1, abs_of_nonneg h2]; linarith
    have htri : |x * y + x * y' + x' * y - x' * y'| ≤ |x| * |y + y'| + |x'| * |y - y'| := by
      have heq : x * y + x * y' + x' * y - x' * y' = x * (y + y') + x' * (y - y') := by ring
      rw [heq]
      calc |x * (y + y') + x' * (y - y')|
          ≤ |x * (y + y')| + |x' * (y - y')| := abs_add_le _ _
        _ = |x| * |y + y'| + |x'| * |y - y'| := by rw [abs_mul, abs_mul]
    have hxabs : |x| ≤ 1 := abs_le.mpr hx
    have hx'abs : |x'| ≤ 1 := abs_le.mpr hx'
    have hle : |x| * |y + y'| + |x'| * |y - y'| ≤ 1 * |y + y'| + 1 * |y - y'| := by
      gcongr
    have hbound : |x * y + x * y' + x' * y - x' * y'| ≤ 2 := by linarith
    exact abs_le.mp hbound

/-! ### Sections 7–8: Rotor-angle dynamics, spin Schrödinger equation, and chart phase separation -/

/-- Exact derivative verification of the candidate opposite-sign rotor action, its runaway and
same-sign oscillator neighbours, and kinetic Hessian determinants `-1`, `-1/4`, `+1`. -/
theorem particle_rotor_action_dynamics (δ₀ ν σ₀ σd₀ A B m t : ℝ) :
    -- 1. Opposite-sign exact solution solves δ̈ = 0, σ̈ = -2 m δ
    let δ : ℝ → ℝ := fun s => δ₀ + ν * s
    let σ : ℝ → ℝ := fun s => σ₀ + σd₀ * s - m * δ₀ * s ^ 2 - (m * ν / 3) * s ^ 3
    HasDerivAt δ ν t ∧
    HasDerivAt (fun _ : ℝ => ν) 0 t ∧
    HasDerivAt σ (σd₀ - 2 * m * δ₀ * t - m * ν * t ^ 2) t ∧
    HasDerivAt (fun s => σd₀ - 2 * m * δ₀ * s - m * ν * s ^ 2) (-2 * m * δ t) t ∧
    -- 2. Kinetic Hessian determinants in (φ̇, θ̇), (σ̇, δ̇), and same-sign L₊
    Matrix.det !![(1 : ℝ), 0; 0, -1] = -1 ∧
    Matrix.det !![(0 : ℝ), 1 / 2; 1 / 2, 0] = -(1 / 4) ∧
    Matrix.det !![(1 : ℝ), 0; 0, 1] = 1 ∧
    -- 3. Same-sign oscillator δ₊(t) = A cos(√(2m) t) + B sin(√(2m) t) satisfies δ̈₊ = -2m δ₊
    --    with conserved nonnegative Jacobi integral E₊ = (1/4) σd₀² + (m/2)(A² + B²)
    (0 ≤ m →
      let ω := Real.sqrt (2 * m)
      let δp : ℝ → ℝ := fun s => A * Real.cos (ω * s) + B * Real.sin (ω * s)
      let δp' : ℝ → ℝ := fun s => -A * ω * Real.sin (ω * s) + B * ω * Real.cos (ω * s)
      HasDerivAt δp (δp' t) t ∧
      HasDerivAt δp' (-2 * m * δp t) t ∧
      (1 / 4 : ℝ) * σd₀ ^ 2 + (1 / 4 : ℝ) * (δp' t) ^ 2 + (m / 2) * (δp t) ^ 2 =
        (1 / 4 : ℝ) * σd₀ ^ 2 + (m / 2) * (A ^ 2 + B ^ 2)) := by
  dsimp only
  refine ⟨?_, hasDerivAt_const t ν, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using ((hasDerivAt_id t).const_mul ν).const_add δ₀
  · have h1 := (hasDerivAt_const t σ₀).add ((hasDerivAt_id t).const_mul σd₀)
    have h2 := ((hasDerivAt_pow 2 t).const_mul (m * δ₀))
    have h3 := ((hasDerivAt_pow 3 t).const_mul (m * ν / 3))
    convert (h1.sub h2).sub h3 using 1
    · funext s; simp only [Pi.sub_apply, Pi.add_apply, id_eq]
    · norm_num; ring
  · have h1 := (hasDerivAt_const t σd₀).sub ((hasDerivAt_id t).const_mul (2 * m * δ₀))
    have h2 := ((hasDerivAt_pow 2 t).const_mul (m * ν))
    convert h1.sub h2 using 1
    · funext s; simp only [Pi.sub_apply, id_eq]
    · norm_num; ring
  · simp [Matrix.det_fin_two]
  · simp [Matrix.det_fin_two]; norm_num
  · simp [Matrix.det_fin_two]
  · intro hm
    set ω := Real.sqrt (2 * m)
    have hω2 : ω ^ 2 = 2 * m := Real.sq_sqrt (by linarith)
    have hlin : HasDerivAt (fun s : ℝ => ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have hcos : HasDerivAt (fun s => Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
      (Real.hasDerivAt_cos (ω * t)).comp t hlin
    have hsin : HasDerivAt (fun s => Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
      (Real.hasDerivAt_sin (ω * t)).comp t hlin
    refine ⟨?_, ?_, ?_⟩
    · convert (hcos.const_mul A).add (hsin.const_mul B) using 1; ring
    · have hd := (hsin.const_mul (-A * ω)).add (hcos.const_mul (B * ω))
      convert hd using 1
      have : -A * ω * (Real.cos (ω * t) * ω) + B * ω * (-Real.sin (ω * t) * ω) =
          -(ω ^ 2) * (A * Real.cos (ω * t) + B * Real.sin (ω * t)) := by ring
      rw [this, hω2]; ring
    · have hsc := Real.cos_sq_add_sin_sq (ω * t)
      have hmid : (1 / 4 : ℝ) * (-A * ω * Real.sin (ω * t) + B * ω * Real.cos (ω * t)) ^ 2 +
          (m / 2) * (A * Real.cos (ω * t) + B * Real.sin (ω * t)) ^ 2 =
          (m / 2) * (A ^ 2 + B ^ 2) * (Real.cos (ω * t) ^ 2 + Real.sin (ω * t) ^ 2) +
          ((ω ^ 2 - 2 * m) / 4) * (-A * Real.sin (ω * t) + B * Real.cos (ω * t)) ^ 2 := by ring
      rw [add_assoc, hmid, hsc, hω2]; ring

/-- Dual-rotor spin Schrödinger equation `i u̇ = (1/2)(ω · σ) u`, scalar phase membership in
`SU(2)` (`e^{i α} I₂ ∈ SU(2) ↔ e^{i α} = ±1`), and separation of `H_spin = -(e/2m) σ · B`
from scalar chart phases `V I₂` whenever `e B ≠ 0`. -/
theorem spin_schrodinger_and_chart_phase_separation (ω₁ ω₂ ω₃ e m V α : ℝ)
    (u₀ : DualSpinor) (t : ℝ) (hn : ω₁ ^ 2 + ω₂ ^ 2 + ω₃ ^ 2 = 1) (ω : ℝ) :
    -- 1. u(t) = su2Rotor(ω t, ω̂) u₀ obeys i u̇(t) = (1/2) (ω (ω̂ · σ)) u(t)
    (∀ k : Fin 2,
      HasDerivAt (fun s : ℝ => (su2Rotor (ω * s) ω₁ ω₂ ω₃ *ᵥ u₀) k)
        ((-Complex.I / 2) * (((↑ω : ℂ) • pauliDot ω₁ ω₂ ω₃) *ᵥ
          (su2Rotor (ω * t) ω₁ ω₂ ω₃ *ᵥ u₀)) k) t) ∧
    -- 2. Scalar phase e^{i α} I₂ ∈ SU(2) iff e^{i α} = 1 ∨ e^{i α} = -1
    (Matrix.det (Complex.exp (Complex.I * ↑α) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 ↔
      Complex.exp (Complex.I * ↑α) = 1 ∨ Complex.exp (Complex.I * ↑α) = -1) ∧
    -- 3. Constant potential V supplies a dual rotor e^{-i V s} I₂ for all s iff V = 0
    ((∀ s : ℝ, Matrix.det (Complex.exp (-Complex.I * ↑(V * s)) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1) ↔ V = 0) ∧
    -- 4. Magnetic spin Hamiltonian -(e/(2m)) σ · B equals scalar V I₂ iff e B = 0 ∧ V = 0 (m ≠ 0)
    (m ≠ 0 →
      ((-(↑e / (2 * ↑m) : ℂ)) • pauliDot ω₁ ω₂ ω₃ = (↑V : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ↔
        e * ω₁ = 0 ∧ e * ω₂ = 0 ∧ e * ω₃ = 0 ∧ V = 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    have hlin : HasDerivAt (fun s : ℝ => ω * s / 2) (ω / 2) t := by
      convert (hasDerivAt_id t).const_mul (ω / 2) using 1
      · funext s; dsimp only [id]; ring
      · ring
    have hc : HasDerivAt (fun s : ℝ => (↑(Real.cos (ω * s / 2)) : ℂ))
        (↑(-Real.sin (ω * t / 2) * (ω / 2))) t :=
      (hlin.cos).ofReal_comp
    have hs : HasDerivAt (fun s : ℝ => (↑(Real.sin (ω * s / 2)) : ℂ))
        (↑(Real.cos (ω * t / 2) * (ω / 2))) t :=
      (hlin.sin).ofReal_comp
    have hnC : (↑ω₁ : ℂ) ^ 2 + (↑ω₂ : ℂ) ^ 2 + (↑ω₃ : ℂ) ^ 2 = 1 := by exact_mod_cast hn
    have hω1_sq : (↑ω₁ : ℂ) ^ 2 = 1 - (↑ω₂ : ℂ) ^ 2 - (↑ω₃ : ℂ) ^ 2 := by linear_combination hnC
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    match k with
    | 0 =>
      have hfn : (fun s : ℝ => (su2Rotor (ω * s) ω₁ ω₂ ω₃ *ᵥ u₀) 0) =
          fun s => ((↑(Real.cos (ω * s / 2)) : ℂ) - Complex.I * ↑ω₃ * ↑(Real.sin (ω * s / 2))) * u₀ 0 +
            ((-Complex.I * ↑ω₁ - ↑ω₂) * ↑(Real.sin (ω * s / 2))) * u₀ 1 := by
        funext s
        simp [su2Rotor, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      rw [hfn]
      have hd := ((hc.sub (hs.const_mul (Complex.I * ↑ω₃))).mul_const (u₀ 0)).add
        ((hs.const_mul (-Complex.I * ↑ω₁ - ↑ω₂)).mul_const (u₀ 1))
      convert hd using 1
      simp only [su2Rotor, pauliDot, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one, smul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring_nf
      rw [hI3, Complex.I_sq, hω1_sq]
      ring
    | 1 =>
      have hfn : (fun s : ℝ => (su2Rotor (ω * s) ω₁ ω₂ ω₃ *ᵥ u₀) 1) =
          fun s => ((-Complex.I * ↑ω₁ + ↑ω₂) * ↑(Real.sin (ω * s / 2))) * u₀ 0 +
            ((↑(Real.cos (ω * s / 2)) : ℂ) + Complex.I * ↑ω₃ * ↑(Real.sin (ω * s / 2))) * u₀ 1 := by
        funext s
        simp [su2Rotor, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      rw [hfn]
      have hd := ((hs.const_mul (-Complex.I * ↑ω₁ + ↑ω₂)).mul_const (u₀ 0)).add
        ((hc.add (hs.const_mul (Complex.I * ↑ω₃))).mul_const (u₀ 1))
      convert hd using 1
      simp only [su2Rotor, pauliDot, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one, smul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring_nf
      rw [hI3, Complex.I_sq, hω1_sq]
      ring
  · have hdet : Matrix.det (Complex.exp (Complex.I * ↑α) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        Complex.exp (Complex.I * ↑α) ^ 2 := by
      simp [Matrix.det_fin_two, sq]
    rw [hdet, sq_eq_one_iff]
  · constructor
    · intro hall
      by_contra hV
      have h := hall (π / (2 * V))
      have hdet : Matrix.det (Complex.exp (-Complex.I * ↑(V * (π / (2 * V)))) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
          Complex.exp (-Complex.I * ↑(V * (π / (2 * V)))) ^ 2 := by
        simp [Matrix.det_fin_two, sq]
      rw [hdet, show V * (π / (2 * V)) = π / 2 by field_simp [hV], sq,
        ← Complex.exp_add] at h
      have harg : -Complex.I * ↑(π / 2) + -Complex.I * ↑(π / 2) = -(↑π * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I] at h
      norm_num at h
    · intro hV s; subst hV; simp [Matrix.det_fin_two]
  · intro hm
    have hmC : (↑m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
    constructor
    · intro heq
      have htr := congrArg Matrix.trace heq
      rw [Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at htr
      have htrP : Matrix.trace (pauliDot ω₁ ω₂ ω₃) = 0 := by
        simp [pauliDot, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      rw [htrP, smul_zero] at htr
      have hV0 : V = 0 := by
        have : (↑V : ℂ) = 0 := by
          simp only [smul_eq_mul] at htr
          exact (mul_eq_zero.mp htr.symm).resolve_right (by norm_num)
        exact Complex.ofReal_eq_zero.mp this
      rw [hV0, Complex.ofReal_zero, zero_smul] at heq
      have h00 := congrFun (congrFun heq 0) 0
      have h01 := congrFun (congrFun heq 0) 1
      simp only [pauliDot, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_fin_one] at h00 h01
      have h3 : e * ω₃ = 0 := by
        have h' := congrArg (· * (-(2 * (↑m : ℂ)))) h00
        have : (↑e : ℂ) * ↑ω₃ = 0 := by
          have hmul : (-(↑e / (2 * ↑m) : ℂ)) * ↑ω₃ * -(2 * ↑m) = ↑e * ↑ω₃ := by
            field_simp [hmC]
          rw [hmul, zero_mul] at h'; exact h'
        exact Complex.ofReal_eq_zero.mp (by push_cast; exact this)
      have h12 : (↑e : ℂ) * (↑ω₁ - Complex.I * ↑ω₂) = 0 := by
        have h' := congrArg (· * (-(2 * (↑m : ℂ)))) h01
        have hmul : (-(↑e / (2 * ↑m) : ℂ)) * (↑ω₁ - Complex.I * ↑ω₂) * -(2 * ↑m) =
            ↑e * (↑ω₁ - Complex.I * ↑ω₂) := by field_simp [hmC]
        rw [hmul, zero_mul] at h'; exact h'
      have h1 : e * ω₁ = 0 := by
        have := congrArg Complex.re h12; simpa using this
      have h2 : e * ω₂ = 0 := by
        have := congrArg Complex.im h12; simp at this
        exact mul_eq_zero.mpr this
      exact ⟨h1, h2, h3, hV0⟩
    · rintro ⟨h1, h2, h3, hV0⟩
      rw [hV0, Complex.ofReal_zero, zero_smul]
      have h1C : (↑e : ℂ) * ↑ω₁ = 0 := by exact_mod_cast h1
      have h2C : (↑e : ℂ) * ↑ω₂ = 0 := by exact_mod_cast h2
      have h3C : (↑e : ℂ) * ↑ω₃ = 0 := by exact_mod_cast h3
      ext i j
      match i, j with
      | 0, 0 =>
        simp only [pauliDot, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_fin_one]
        rw [neg_mul, div_mul_eq_mul_div, h3C, zero_div, neg_zero]
      | 0, 1 =>
        simp only [pauliDot, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_fin_one]
        rw [neg_mul, mul_sub, div_mul_eq_mul_div, h1C, zero_div, zero_sub,
          show (↑e / (2 * ↑m) : ℂ) * (Complex.I * ↑ω₂) = Complex.I * ((↑e * ↑ω₂) / (2 * ↑m)) by ring,
          h2C, zero_div, mul_zero, neg_zero, neg_zero]
      | 1, 0 =>
        simp only [pauliDot, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_fin_one]
        rw [neg_mul, mul_add, div_mul_eq_mul_div, h1C, zero_div, zero_add,
          show (↑e / (2 * ↑m) : ℂ) * (Complex.I * ↑ω₂) = Complex.I * ((↑e * ↑ω₂) / (2 * ↑m)) by ring,
          h2C, zero_div, mul_zero, neg_zero]
      | 1, 1 =>
        simp only [pauliDot, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_fin_one]
        rw [neg_mul, mul_neg, neg_neg, div_mul_eq_mul_div, h3C, zero_div]

/-! ### Section 10: Discrete spinor step rays, exact multilayer shell count, and captured-ray return -/

/-- Elementary discrete dual-step ray properties:
1. For `N ≥ 5`, `0 < sin²(π/N) < 1/2`.
2. Aligned `n`-step sub-quadratic bound: for `2 ≤ n` and `4 n ≤ N`, `sin²(n π / N) < n² sin²(π / N)`.
3. For every `0 < θ < π`, the two perpendicular-step outcomes `R_x(θ) R_y(θ) e_↑` and
   `R_y(θ) R_x(θ) e_↑` lie on strictly distinct complex RAYS (not merely distinct vectors). -/
theorem discreteStep_rays_and_subquadratic :
    (∀ N : ℕ, 5 ≤ N → 0 < Real.sin (π / N) ^ 2 ∧ Real.sin (π / N) ^ 2 < 1 / 2) ∧
    (∀ n N : ℕ, 2 ≤ n → 4 * n ≤ N →
      Real.sin (n * π / N) ^ 2 < (n : ℝ) ^ 2 * Real.sin (π / N) ^ 2) ∧
    (∀ θ : ℝ, 0 < θ → θ < π →
      ∀ lam : ℂ, su2Rotor θ 1 0 0 *ᵥ (su2Rotor θ 0 1 0 *ᵥ spinUp) ≠
        lam • (su2Rotor θ 0 1 0 *ᵥ (su2Rotor θ 1 0 0 *ᵥ spinUp))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N hN
    have hNpos : (0 : ℝ) < N := by positivity
    have hN5 : (5 : ℝ) ≤ N := by exact_mod_cast hN
    have hlt_pi4 : π / N < π / 4 := by
      rw [div_lt_div_iff₀ hNpos (by norm_num)]
      nlinarith [Real.pi_pos]
    have hpiN_pos : 0 < π / N := div_pos Real.pi_pos hNpos
    have hpos : 0 < Real.sin (π / N) :=
      Real.sin_pos_of_pos_of_lt_pi hpiN_pos (by linarith [Real.pi_pos])
    have hlt : Real.sin (π / N) < Real.sin (π / 4) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hlt_pi4
    rw [Real.sin_pi_div_four] at hlt
    have hsq : (√2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    refine ⟨sq_pos_of_pos hpos, ?_⟩
    nlinarith
  · intro n N hn h4n
    have hNpos : (0 : ℝ) < N := by
      have : 0 < N := by omega
      exact_mod_cast this
    set x := π / N
    have hx_pos : 0 < x := div_pos Real.pi_pos hNpos
    have hnx_le : (n : ℝ) * x ≤ π / 4 := by
      dsimp only [x]
      rw [mul_div_assoc', div_le_div_iff₀ hNpos (by norm_num)]
      have h4nR : (4 * n : ℝ) ≤ N := by exact_mod_cast h4n
      nlinarith [Real.pi_pos]
    -- Prove by induction on k ≥ 2 (with k * x ≤ π / 2) that sin(k x) < k sin x
    have hsin_lt : ∀ k : ℕ, 2 ≤ k → (k : ℝ) * x ≤ π / 2 →
        Real.sin ((k : ℝ) * x) < (k : ℝ) * Real.sin x := by
      intro k hk
      induction k with
      | zero => omega
      | succ m ih =>
        intro hmx
        have hmx' : (m : ℝ) * x + x ≤ π / 2 := by push_cast at hmx; linarith
        have hmx_pos : 0 < (m : ℝ) * x := by
          have hm1 : 1 ≤ m := by omega
          have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
          nlinarith
        have hmx_lt_pi2 : (m : ℝ) * x < π / 2 := by linarith
        have hx_lt_pi2 : x < π / 2 := by linarith
        have hcosx : Real.cos x < 1 := by
          have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith [Real.pi_pos]) hx_pos
          simpa [Real.cos_zero] using this
        have hsinx : 0 < Real.sin x :=
          Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith [Real.pi_pos])
        have hadd : Real.sin (((m + 1 : ℕ) : ℝ) * x) =
            Real.sin ((m : ℝ) * x) * Real.cos x + Real.cos ((m : ℝ) * x) * Real.sin x := by
          push_cast; rw [add_mul, one_mul, Real.sin_add]
        have hcosm : Real.cos ((m : ℝ) * x) < 1 := by
          have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith [Real.pi_pos]) hmx_pos
          simpa [Real.cos_zero] using this
        have hsinm : 0 < Real.sin ((m : ℝ) * x) :=
          Real.sin_pos_of_pos_of_lt_pi hmx_pos (by linarith [Real.pi_pos])
        rw [hadd]
        by_cases hm2 : 2 ≤ m
        · have hprev := ih hm2 (by push_cast at hmx; linarith)
          have h1 : Real.sin ((m : ℝ) * x) * Real.cos x < (m : ℝ) * Real.sin x := by nlinarith
          have h2 : Real.cos ((m : ℝ) * x) * Real.sin x < Real.sin x := by nlinarith
          push_cast; linarith
        · have hm1 : m = 1 := by omega
          subst hm1
          simp only [Nat.cast_one, one_mul, Nat.cast_add]
          nlinarith
    have hlt := hsin_lt n hn (by linarith [Real.pi_pos])
    have hpos : 0 < Real.sin ((n : ℝ) * x) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hrew : (n : ℝ) * π / N = (n : ℝ) * x := by dsimp only [x]; ring
    rw [hrew]
    nlinarith
  · intro θ h0 hpi lam heq
    set c := Real.cos (θ / 2)
    set s := Real.sin (θ / 2)
    have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hRx : su2Rotor θ 1 0 0 = !![(↑c : ℂ), -Complex.I * ↑s; -Complex.I * ↑s, (↑c : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [su2Rotor, c, s]
    have hRy : su2Rotor θ 0 1 0 = !![(↑c : ℂ), -(↑s : ℂ); (↑s : ℂ), (↑c : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [su2Rotor, c, s]
    rw [hRx, hRy] at heq
    have hcomp0 := congrFun heq 0
    have hcomp1 := congrFun heq 1
    simp only [spinUp, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero, zero_add] at hcomp0 hcomp1
    -- Second components are both nonzero and equal: cs(1-i) = lam * cs(1-i) ⟹ lam = 1!
    have hcs1i : ((↑c : ℂ) * ↑s * (1 - Complex.I)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne')
        (Complex.ofReal_ne_zero.mpr hs.ne')) ?_
      intro h; have := congrArg Complex.re h; simp at this
    have h1_simp : (↑c : ℂ) * ↑s * (1 - Complex.I) = lam * ((↑c : ℂ) * ↑s * (1 - Complex.I)) := by
      linear_combination hcomp1
    have hlam : lam = 1 :=
      mul_right_cancel₀ hcs1i (by rw [one_mul]; exact h1_simp.symm)
    rw [hlam, one_mul] at hcomp0
    have him := congrArg Complex.im hcomp0
    simp only [Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at him
    nlinarith [sq_pos_of_pos hs]

/-- Exact multilayer shell count for a uniform torsion star with central angle `β₀ > 0`:
the number of open shells `((k - 1) π / 2, k π / 2)` (`k ≥ 1`) intersecting `(0, β₀)` is
`⌈2 β₀ / π⌉` for EVERY `β₀ > 0`. By contrast, `⌊2 β₀ / π⌋ + 1` overcounts by `1` at every
exact boundary `β₀ = k π / 2` (for instance `β₀ = π / 2` gives `⌊1⌋ + 1 = 2` despite only
`1` open shell, and `β₀ = π` gives `⌊2⌋ + 1 = 3` despite only `2` open shells). -/
theorem torsion_star_exact_shell_count :
    (∀ β₀ : ℝ, 0 < β₀ → ∀ k : ℕ,
      (1 ≤ k ∧ ((k - 1 : ℕ) : ℝ) * (π / 2) < β₀) ↔ (1 ≤ k ∧ k ≤ Nat.ceil (2 * β₀ / π))) ∧
    (Nat.ceil (2 * (π / 2) / π) = 1 ∧ Nat.floor (2 * (π / 2) / π) + 1 = 2) ∧
    (Nat.ceil (2 * π / π) = 2 ∧ Nat.floor (2 * π / π) + 1 = 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro β₀ hβ₀ k
    have hpi : 0 < π := Real.pi_pos
    have hiff : ((k - 1 : ℕ) : ℝ) * (π / 2) < β₀ ↔ ((k - 1 : ℕ) : ℝ) < 2 * β₀ / π := by
      rw [lt_div_iff₀ hpi]; constructor <;> intro h <;> linarith
    constructor
    · rintro ⟨hk1, hlt⟩
      refine ⟨hk1, ?_⟩
      rw [hiff] at hlt
      by_contra hgt
      push_neg at hgt
      have hle : Nat.ceil (2 * β₀ / π) ≤ k - 1 := by omega
      have hceil : 2 * β₀ / π ≤ (Nat.ceil (2 * β₀ / π) : ℝ) := Nat.le_ceil _
      have hcast : (Nat.ceil (2 * β₀ / π) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hle
      linarith
    · rintro ⟨hk1, hle⟩
      refine ⟨hk1, ?_⟩
      rw [hiff]
      have hlt_nat : k - 1 < Nat.ceil (2 * β₀ / π) := by omega
      exact (Nat.lt_ceil).mp hlt_nat
  · have h1 : 2 * (π / 2) / π = 1 := by field_simp [Real.pi_ne_zero]
    rw [h1]; norm_num
  · have h2 : 2 * π / π = 2 := by field_simp [Real.pi_ne_zero]
    rw [h2]; norm_num

/-- Captured-ray turning point and finite-time return bounds on the occupied dual lattice:
if `sin δ_N ≤ |Ω| ≤ 1` and `r_turn = b Ω²` (`b > 0`), then `b sin² δ_N ≤ r_turn ≤ b`,
and with `|dx/dt| = c Ω² ≥ c sin² δ_N > 0`, Euclidean path length `L ≥ 0` is traversed in
finite coordinate time `T ≤ L / (c sin² δ_N)`. -/
theorem captured_ray_turning_and_time_bound {b Ω δ c L : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hL : 0 ≤ L) (hsin_pos : 0 < Real.sin δ)
    (hlo : Real.sin δ ≤ |Ω|) (hhi : |Ω| ≤ 1) :
    b * Real.sin δ ^ 2 ≤ b * Ω ^ 2 ∧
    b * Ω ^ 2 ≤ b ∧
    L / (c * Ω ^ 2) ≤ L / (c * Real.sin δ ^ 2) := by
  have hsq_lo : Real.sin δ ^ 2 ≤ Ω ^ 2 := by
    have : |Ω| ^ 2 = Ω ^ 2 := sq_abs Ω
    nlinarith
  have hsq_hi : Ω ^ 2 ≤ 1 := by
    have : |Ω| ^ 2 = Ω ^ 2 := sq_abs Ω
    nlinarith [abs_nonneg Ω]
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  have hden1 : 0 < c * Real.sin δ ^ 2 := by positivity
  have hden2 : c * Real.sin δ ^ 2 ≤ c * Ω ^ 2 := by nlinarith
  exact div_le_div_of_nonneg_left hL hden1 hden2

end DoubleSpacetimeTheory
