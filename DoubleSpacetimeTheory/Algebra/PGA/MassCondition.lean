import DoubleSpacetimeTheory.Algebra.PGA
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Mass condition for projective translators

`G(3,1,1)` by itself does not fix a length: `Σ_λ` rescales every translator.
A rest mass `m` selects the Compton wavenumber `λ_m = m c / ℏ` and opens two layers.

* Dynamical layer `T_m(x) = T(λ_m x)`. Products give the centre of mass and, after
  mass weights, the reduced-mass motor. Heterogeneous bare relative products break
  translation invariance, and reduced-mass motors break the three-body cocycle.
* Geometric layer `T_geom(x) = Σ_{1/λ_m}(T_m(x))`, defined only for `λ_m ≠ 0`.
  It is the ordinary translator `T(x)`, so the mass-independent relational cocycle
  of `motor_unitary_and_relational_space` is recovered.

Adding two translators collapses a superposition to the midpoint. That is why a
path superposition is not an element of the translator line.
-/

set_option linter.unusedSimpArgs false

open TensorProduct

namespace DoubleSpacetimeTheory
namespace PGA

/-- Compton wavenumber `λ_m = m c / ℏ`. -/
noncomputable def comptonWavenumber (m c hbar : ℝ) : ℝ :=
  m * c / hbar

lemma comptonWavenumber_massless (c hbar : ℝ) : comptonWavenumber 0 c hbar = 0 := by
  simp [comptonWavenumber]

lemma comptonWavenumber_ne_zero {m c hbar : ℝ} (hm : m ≠ 0) (hc : c ≠ 0) (hh : hbar ≠ 0) :
    comptonWavenumber m c hbar ≠ 0 := by
  unfold comptonWavenumber
  exact div_ne_zero (mul_ne_zero hm hc) hh

lemma comptonWavenumber_sub (ma mb c hbar : ℝ) :
    comptonWavenumber mb c hbar - comptonWavenumber ma c hbar = (mb - ma) * c / hbar := by
  unfold comptonWavenumber
  ring

/-- Dynamical translator `T_m(x) = 1 + (λ_m / 2) x^μ N_μ = T(λ_m x)`. -/
noncomputable def translatorMass (m c hbar a₀ a₁ a₂ a₃ : ℝ) : PGA :=
  translator (comptonWavenumber m c hbar * a₀) (comptonWavenumber m c hbar * a₁)
    (comptonWavenumber m c hbar * a₂) (comptonWavenumber m c hbar * a₃)

/-- Geometric translator `T_geom(x) = Σ_{1/λ_m}(T_m(x))`.
Needs `λ_m ≠ 0` to be an inverse scaling. -/
noncomputable def translatorGeom (m c hbar a₀ a₁ a₂ a₃ : ℝ) : PGA :=
  scaleAut (comptonWavenumber m c hbar)⁻¹ (translatorMass m c hbar a₀ a₁ a₂ a₃)

/-- Two-body reduced mass `μ_ab = m_a m_b / (m_a + m_b)`. -/
noncomputable def reducedMass (ma mb : ℝ) : ℝ :=
  ma * mb / (ma + mb)

/-- Weight `w_a = m_b / (m_a + m_b)` on particle `a` in the symmetrized relative motor. -/
noncomputable def massWeightLeft (ma mb : ℝ) : ℝ :=
  mb / (ma + mb)

/-- Weight `w_b = m_a / (m_a + m_b)` on particle `b`. -/
noncomputable def massWeightRight (ma mb : ℝ) : ℝ :=
  ma / (ma + mb)

lemma reducedMass_zero_left (mb : ℝ) : reducedMass 0 mb = 0 := by
  simp [reducedMass]

lemma reducedMass_zero_right (ma : ℝ) : reducedMass ma 0 = 0 := by
  simp [reducedMass]

private noncomputable def quatReLm : Quat →ₗ[ℝ] ℝ where
  toFun q := q.re
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def quatImJLm : Quat →ₗ[ℝ] ℝ where
  toFun q := q.imJ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coefficient of `e₀ = j ⊗ 1` along the `(imJ, re)` slot of `ℍ ⊗ ℍ`. -/
private noncomputable def coeffE0 : Bi →ₗ[ℝ] ℝ :=
  (TensorProduct.lid ℝ ℝ).toLinearMap.comp (TensorProduct.map quatImJLm quatReLm)

private lemma coeffE0_e0 : coeffE0 e0 = 1 := by
  simp [coeffE0, e0, pure, quatImJLm, quatReLm, qJ, qOne, TensorProduct.map_tmul,
    TensorProduct.lid_tmul]

private lemma smul_e0_eq_zero {r : ℝ} (h : r • e0 = 0) : r = 0 := by
  have hr : coeffE0 (r • e0) = r := by
    rw [LinearMap.map_smul, coeffE0_e0, smul_eq_mul, mul_one]
  rw [h, map_zero] at hr
  exact hr.symm

lemma translator_zero : translator 0 0 0 0 = 1 := by
  ext <;> simp [translator, transBiv, zero_div, zero_smul]

/-- `m = 0` collapses the dynamical translator to the unit of `Cl(3,1)`. -/
theorem translatorMass_zero (c hbar a₀ a₁ a₂ a₃ : ℝ) :
    translatorMass 0 c hbar a₀ a₁ a₂ a₃ = 1 := by
  unfold translatorMass
  rw [comptonWavenumber_massless]
  simp only [zero_mul]
  exact translator_zero

private lemma half_sub_smul (a b : ℝ) (v : Bi) :
    (a / 2) • v - (b / 2) • v = ((a - b) / 2) • v := by
  rw [← sub_smul]
  congr 1
  ring

private lemma sum4_sub (a0 a1 a2 a3 b0 b1 b2 b3 : Bi) :
    a0 + a1 + a2 + a3 - (b0 + b1 + b2 + b3) =
      (a0 - b0) + (a1 - b1) + (a2 - b2) + (a3 - b3) := by
  abel

lemma translator_sub (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    translator a₀ a₁ a₂ a₃ - translator b₀ b₁ b₂ b₃ =
      transBiv (a₀ - b₀) (a₁ - b₁) (a₂ - b₂) (a₃ - b₃) := by
  obtain ⟨hN0, hN1, hN2, hN3⟩ := N_eq
  ext
  · simp [translator, transBiv, hN0, hN1, hN2, hN3]
  · simp only [translator, transBiv, sub_eps, add_eps, one_eps, smul_eps, zero_add,
      hN0, hN1, hN2, hN3]
    rw [sum4_sub]
    rw [half_sub_smul, half_sub_smul, half_sub_smul, half_sub_smul]

/-- Distinct time-coordinates give distinct translators. -/
lemma translator_ne_of_coord0 {a₀ b₀ a₁ a₂ a₃ : ℝ} (h : a₀ ≠ b₀) :
    translator a₀ a₁ a₂ a₃ ≠ translator b₀ a₁ a₂ a₃ := by
  intro heq
  obtain ⟨hN0, hN1, hN2, hN3⟩ := N_eq
  have hzero : transBiv (a₀ - b₀) 0 0 0 = 0 := by
    have hsub := translator_sub a₀ a₁ a₂ a₃ b₀ a₁ a₂ a₃
    rw [heq] at hsub
    have hself : translator b₀ a₁ a₂ a₃ - translator b₀ a₁ a₂ a₃ = 0 := by
      ext <;> simp
    rw [hself] at hsub
    simp only [sub_self] at hsub
    exact hsub.symm
  have heps := congrArg eps hzero
  simp only [transBiv, add_eps, smul_eps, hN0, hN1, hN2, hN3, zero_div, zero_smul,
    add_zero] at heps
  have hsmul : ((a₀ - b₀) / 2) • e0 = 0 := by
    have : ((a₀ - b₀) / 2) • (-e0) = 0 := heps
    rwa [smul_neg, neg_eq_zero] at this
  have hhalf : (a₀ - b₀) / 2 = 0 := smul_e0_eq_zero hsmul
  have hsub : a₀ - b₀ = 0 := (div_eq_zero_iff.mp hhalf).resolve_right (by norm_num)
  exact h (sub_eq_zero.mp hsub)

/-- Midpoint collapse: the translator line is not a superposition space.
`T(x_A) + T(x_B) = 2 T((x_A + x_B) / 2)`. -/
theorem translator_midpoint_collapse (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    translator a₀ a₁ a₂ a₃ + translator b₀ b₁ b₂ b₃ =
      (2 : ℝ) • translator ((a₀ + b₀) / 2) ((a₁ + b₁) / 2) ((a₂ + b₂) / 2)
        ((a₃ + b₃) / 2) := by
  obtain ⟨hN0, hN1, hN2, hN3⟩ := N_eq
  ext
  · simp only [translator, transBiv, add_re, one_re, smul_re, add_zero, zero_re,
      hN0, hN1, hN2, hN3, smul_zero]
    have htwo : (2 : ℝ) • (1 : Bi) = 1 + 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
    rw [htwo]
  · simp only [translator, transBiv, add_eps, smul_eps, one_eps, zero_add, hN0, hN1, hN2, hN3,
      smul_add, smul_smul]
    have h0 : (2 : ℝ) * (((a₀ + b₀) / 2) / 2) = a₀ / 2 + b₀ / 2 := by ring
    have h1 : (2 : ℝ) * (((a₁ + b₁) / 2) / 2) = a₁ / 2 + b₁ / 2 := by ring
    have h2 : (2 : ℝ) * (((a₂ + b₂) / 2) / 2) = a₂ / 2 + b₂ / 2 := by ring
    have h3 : (2 : ℝ) * (((a₃ + b₃) / 2) / 2) = a₃ / 2 + b₃ / 2 := by ring
    rw [h0, h1, h2, h3, add_smul, add_smul, add_smul, add_smul]
    abel_nf

/-- For `λ_m ≠ 0`, inverse scaling returns the universal geometric translator `T(x)`. -/
theorem translatorGeom_eq_translator {m c hbar : ℝ} (hlam : comptonWavenumber m c hbar ≠ 0)
    (a₀ a₁ a₂ a₃ : ℝ) :
    translatorGeom m c hbar a₀ a₁ a₂ a₃ = translator a₀ a₁ a₂ a₃ := by
  unfold translatorGeom translatorMass
  rw [scaleAut_translator]
  congr 1
  · exact inv_mul_cancel_left₀ hlam a₀
  · exact inv_mul_cancel_left₀ hlam a₁
  · exact inv_mul_cancel_left₀ hlam a₂
  · exact inv_mul_cancel_left₀ hlam a₃

/-- On the geometric layer the motor is the ordinary massless motor `M = T(x)`. -/
theorem geom_layer_is_massless_motor {m c hbar : ℝ} (hlam : comptonWavenumber m c hbar ≠ 0)
    (a₀ a₁ a₂ a₃ : ℝ) :
    translatorGeom m c hbar a₀ a₁ a₂ a₃ = motor 1 a₀ a₁ a₂ a₃ := by
  rw [translatorGeom_eq_translator hlam, motor, one_mul']

/-- Bare dynamical relative product: `T̃_{m_a}(x_a) T_{m_b}(x_b) = T(λ_b x_b - λ_a x_a)`. -/
theorem mass_relative_product (ma mb c hbar a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    rev (translatorMass ma c hbar a₀ a₁ a₂ a₃) * translatorMass mb c hbar b₀ b₁ b₂ b₃ =
      translator
        (comptonWavenumber mb c hbar * b₀ - comptonWavenumber ma c hbar * a₀)
        (comptonWavenumber mb c hbar * b₁ - comptonWavenumber ma c hbar * a₁)
        (comptonWavenumber mb c hbar * b₂ - comptonWavenumber ma c hbar * a₂)
        (comptonWavenumber mb c hbar * b₃ - comptonWavenumber ma c hbar * a₃) := by
  unfold translatorMass
  have hrev :=
    (translator_rev_and_unitary (comptonWavenumber ma c hbar * a₀)
        (comptonWavenumber ma c hbar * a₁) (comptonWavenumber ma c hbar * a₂)
        (comptonWavenumber ma c hbar * a₃)).2.2.2.2.1
  rw [hrev]
  have hmul :=
    (translator_group_law (-(comptonWavenumber ma c hbar * a₀))
        (-(comptonWavenumber ma c hbar * a₁)) (-(comptonWavenumber ma c hbar * a₂))
        (-(comptonWavenumber ma c hbar * a₃)) (comptonWavenumber mb c hbar * b₀)
        (comptonWavenumber mb c hbar * b₁) (comptonWavenumber mb c hbar * b₂)
        (comptonWavenumber mb c hbar * b₃)).2.1
  rw [hmul]
  congr 1 <;> ring

/-- Equal masses: the bare relative motor depends only on `x_b - x_a`. -/
theorem translation_invariant_homogeneous (m c hbar d₀ d₁ d₂ d₃ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    rev (translatorMass m c hbar (a₀ + d₀) (a₁ + d₁) (a₂ + d₂) (a₃ + d₃)) *
        translatorMass m c hbar (b₀ + d₀) (b₁ + d₁) (b₂ + d₂) (b₃ + d₃) =
      rev (translatorMass m c hbar a₀ a₁ a₂ a₃) * translatorMass m c hbar b₀ b₁ b₂ b₃ := by
  rw [mass_relative_product, mass_relative_product]
  congr 1 <;> ring

/-- Unequal masses: a uniform shift `d` leaves a dipole `(λ_b - λ_a) d`. -/
theorem translation_breaking_heterogeneous
    {ma mb c hbar d₀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ}
    (hm : ma ≠ mb) (hc : c ≠ 0) (hh : hbar ≠ 0) (hd : d₀ ≠ 0) :
    rev (translatorMass ma c hbar (a₀ + d₀) a₁ a₂ a₃) *
        translatorMass mb c hbar (b₀ + d₀) b₁ b₂ b₃ ≠
      rev (translatorMass ma c hbar a₀ a₁ a₂ a₃) *
        translatorMass mb c hbar b₀ b₁ b₂ b₃ := by
  rw [mass_relative_product, mass_relative_product]
  apply translator_ne_of_coord0
  intro heq
  have hdiff :
      (comptonWavenumber mb c hbar * (b₀ + d₀) - comptonWavenumber ma c hbar * (a₀ + d₀)) -
          (comptonWavenumber mb c hbar * b₀ - comptonWavenumber ma c hbar * a₀) =
        (comptonWavenumber mb c hbar - comptonWavenumber ma c hbar) * d₀ := by
    ring
  rw [heq, sub_self] at hdiff
  rw [comptonWavenumber_sub] at hdiff
  have hfac : (mb - ma) * c / hbar * d₀ = 0 := hdiff.symm
  have hmb : mb - ma ≠ 0 := sub_ne_zero.mpr hm.symm
  exact hd (by
    have hnum : (mb - ma) * c ≠ 0 := mul_ne_zero hmb hc
    have hquot : (mb - ma) * c / hbar ≠ 0 := div_ne_zero hnum hh
    exact (mul_eq_zero.mp hfac).resolve_left hquot)

/-- Centre-of-mass closure: `T_{m_a}(x_a) T_{m_b}(x_b) = T_M(X_CM)`. -/
theorem center_of_mass_product {ma mb c hbar : ℝ} (hsum : ma + mb ≠ 0)
    (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    translatorMass ma c hbar a₀ a₁ a₂ a₃ * translatorMass mb c hbar b₀ b₁ b₂ b₃ =
      translatorMass (ma + mb) c hbar
        ((ma * a₀ + mb * b₀) / (ma + mb)) ((ma * a₁ + mb * b₁) / (ma + mb))
        ((ma * a₂ + mb * b₂) / (ma + mb)) ((ma * a₃ + mb * b₃) / (ma + mb)) := by
  unfold translatorMass
  have hmul :=
    (translator_group_law (comptonWavenumber ma c hbar * a₀) (comptonWavenumber ma c hbar * a₁)
        (comptonWavenumber ma c hbar * a₂) (comptonWavenumber ma c hbar * a₃)
        (comptonWavenumber mb c hbar * b₀) (comptonWavenumber mb c hbar * b₁)
        (comptonWavenumber mb c hbar * b₂) (comptonWavenumber mb c hbar * b₃)).2.1
  rw [hmul]
  congr 1
  · unfold comptonWavenumber
    field_simp [hsum]
  · unfold comptonWavenumber
    field_simp [hsum]
  · unfold comptonWavenumber
    field_simp [hsum]
  · unfold comptonWavenumber
    field_simp [hsum]

private lemma weighted_coord (wL wR lamL lamR mu a b : ℝ)
    (hL : wL * lamL = mu) (hR : wR * lamR = mu) :
    wL * (lamL * -a) + wR * (lamR * b) = mu * (b - a) := by
  have h1 : wL * (lamL * -a) = -(wL * lamL) * a := by ring
  have h2 : wR * (lamR * b) = (wR * lamR) * b := by ring
  rw [h1, h2, hL, hR]
  ring

private lemma weight_compton_left {ma mb c hbar : ℝ} (hsum : ma + mb ≠ 0) :
    massWeightLeft ma mb * comptonWavenumber ma c hbar =
      comptonWavenumber (reducedMass ma mb) c hbar := by
  unfold massWeightLeft reducedMass comptonWavenumber
  field_simp [hsum]

private lemma weight_compton_right {ma mb c hbar : ℝ} (hsum : ma + mb ≠ 0) :
    massWeightRight ma mb * comptonWavenumber mb c hbar =
      comptonWavenumber (reducedMass ma mb) c hbar := by
  unfold massWeightRight reducedMass comptonWavenumber
  field_simp [hsum]

lemma rev_translatorMass (m c hbar a₀ a₁ a₂ a₃ : ℝ) :
    rev (translatorMass m c hbar a₀ a₁ a₂ a₃) =
      translatorMass m c hbar (-a₀) (-a₁) (-a₂) (-a₃) := by
  unfold translatorMass
  have hrev :=
    (translator_rev_and_unitary (comptonWavenumber m c hbar * a₀) (comptonWavenumber m c hbar * a₁)
        (comptonWavenumber m c hbar * a₂) (comptonWavenumber m c hbar * a₃)).2.2.2.2.1
  rw [hrev]
  congr 1 <;> ring

/-- Symmetrized relative motor: mass weights produce `T_{μ_ab}(x_b - x_a)`. -/
theorem reduced_relative_motor {ma mb c hbar : ℝ} (hsum : ma + mb ≠ 0)
    (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    scaleAut (massWeightLeft ma mb) (rev (translatorMass ma c hbar a₀ a₁ a₂ a₃)) *
        scaleAut (massWeightRight ma mb) (translatorMass mb c hbar b₀ b₁ b₂ b₃) =
      translatorMass (reducedMass ma mb) c hbar (b₀ - a₀) (b₁ - a₁) (b₂ - a₂) (b₃ - a₃) := by
  rw [rev_translatorMass]
  unfold translatorMass
  rw [scaleAut_translator, scaleAut_translator]
  have hmul :=
    (translator_group_law
        (massWeightLeft ma mb * (comptonWavenumber ma c hbar * -a₀))
        (massWeightLeft ma mb * (comptonWavenumber ma c hbar * -a₁))
        (massWeightLeft ma mb * (comptonWavenumber ma c hbar * -a₂))
        (massWeightLeft ma mb * (comptonWavenumber ma c hbar * -a₃))
        (massWeightRight ma mb * (comptonWavenumber mb c hbar * b₀))
        (massWeightRight ma mb * (comptonWavenumber mb c hbar * b₁))
        (massWeightRight ma mb * (comptonWavenumber mb c hbar * b₂))
        (massWeightRight ma mb * (comptonWavenumber mb c hbar * b₃))).2.1
  rw [hmul]
  have hL := weight_compton_left (ma := ma) (mb := mb) (c := c) (hbar := hbar) hsum
  have hR := weight_compton_right (ma := ma) (mb := mb) (c := c) (hbar := hbar) hsum
  congr 1
  · exact weighted_coord _ _ _ _ _ a₀ b₀ hL hR
  · exact weighted_coord _ _ _ _ _ a₁ b₁ hL hR
  · exact weighted_coord _ _ _ _ _ a₂ b₂ hL hR
  · exact weighted_coord _ _ _ _ _ a₃ b₃ hL hR

/-- The reduced-mass motor is invariant under a uniform translation. -/
theorem reduced_relative_translation_invariant {ma mb c hbar : ℝ}
    (d₀ d₁ d₂ d₃ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    translatorMass (reducedMass ma mb) c hbar
        ((b₀ + d₀) - (a₀ + d₀)) ((b₁ + d₁) - (a₁ + d₁))
        ((b₂ + d₂) - (a₂ + d₂)) ((b₃ + d₃) - (a₃ + d₃)) =
      translatorMass (reducedMass ma mb) c hbar (b₀ - a₀) (b₁ - a₁) (b₂ - a₂) (b₃ - a₃) := by
  congr 1 <;> ring

/-- A vanishing mass sends the reduced motor to `1`: no PGA displacement is shared with a photon. -/
theorem reduced_motor_vanishes_if_either_massless
    {mb c hbar : ℝ} (hmb : mb ≠ 0) (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    scaleAut (massWeightLeft 0 mb) (rev (translatorMass 0 c hbar a₀ a₁ a₂ a₃)) *
        scaleAut (massWeightRight 0 mb) (translatorMass mb c hbar b₀ b₁ b₂ b₃) = 1 := by
  have hsum : (0 : ℝ) + mb ≠ 0 := by simpa using hmb
  rw [reduced_relative_motor hsum]
  rw [reducedMass_zero_left, translatorMass_zero]

/-- Reduced-mass motors do not satisfy the three-body cocycle.
Counterexample: masses `1, 1, 3`, displacements `2` then `0`, against the direct step `2`. -/
theorem three_body_reduced_cocycle_failure :
    translatorMass (reducedMass 1 1) 1 1 2 0 0 0 *
        translatorMass (reducedMass 1 3) 1 1 0 0 0 0 ≠
      translatorMass (reducedMass 1 3) 1 1 2 0 0 0 := by
  unfold translatorMass reducedMass comptonWavenumber
  have hab : (1 : ℝ) * 1 / (1 + 1) * 1 / 1 * 2 = 1 := by norm_num
  have hbc0 : (1 : ℝ) * 3 / (1 + 3) * 1 / 1 * 0 = 0 := by norm_num
  have hac : (1 : ℝ) * 3 / (1 + 3) * 1 / 1 * 2 = 3 / 2 := by norm_num
  rw [hab, hbc0, hac]
  simp only [mul_zero]
  have hmul := (translator_group_law 1 0 0 0 0 0 0 0).2.1
  rw [hmul]
  simp only [add_zero]
  exact translator_ne_of_coord0 (by norm_num)

/-- Geometric-layer relative motors are ordinary displacements, hence cocycle and
translation invariant. This is `motor_unitary_and_relational_space` at rotor `1`,
via `geom_layer_is_massless_motor`. -/
theorem geom_relative_cocycle {m c hbar : ℝ} (hlam : comptonWavenumber m c hbar ≠ 0)
    (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ : ℝ) :
    rev (translatorGeom m c hbar a₀ a₁ a₂ a₃) * translatorGeom m c hbar b₀ b₁ b₂ b₃ =
      translator (b₀ - a₀) (b₁ - a₁) (b₂ - a₂) (b₃ - a₃) ∧
    (rev (translatorGeom m c hbar a₀ a₁ a₂ a₃) * translatorGeom m c hbar b₀ b₁ b₂ b₃) *
        (rev (translatorGeom m c hbar b₀ b₁ b₂ b₃) *
          translatorGeom m c hbar c₀ c₁ c₂ c₃) =
      rev (translatorGeom m c hbar a₀ a₁ a₂ a₃) *
        translatorGeom m c hbar c₀ c₁ c₂ c₃ := by
  have hga := translatorGeom_eq_translator hlam a₀ a₁ a₂ a₃
  have hgb := translatorGeom_eq_translator hlam b₀ b₁ b₂ b₃
  have hgc := translatorGeom_eq_translator hlam c₀ c₁ c₂ c₃
  rw [hga, hgb, hgc]
  have hrev := (translator_rev_and_unitary a₀ a₁ a₂ a₃).2.2.2.2.1
  have hmul := (translator_group_law (-a₀) (-a₁) (-a₂) (-a₃) b₀ b₁ b₂ b₃).2.1
  have hUb := (translator_rev_and_unitary b₀ b₁ b₂ b₃).2.2.2.2.2.1
  refine ⟨?_, ?_⟩
  · rw [hrev, hmul]
    congr 1 <;> ring
  · rw [mul_assoc', ← mul_assoc' (translator b₀ b₁ b₂ b₃), hUb, one_mul']

/-- A uniform shift cancels in the geometric relative translator. -/
theorem geom_relative_translation_invariant {m c hbar : ℝ} (hlam : comptonWavenumber m c hbar ≠ 0)
    (d₀ d₁ d₂ d₃ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    rev (translatorGeom m c hbar (a₀ + d₀) (a₁ + d₁) (a₂ + d₂) (a₃ + d₃)) *
        translatorGeom m c hbar (b₀ + d₀) (b₁ + d₁) (b₂ + d₂) (b₃ + d₃) =
      rev (translatorGeom m c hbar a₀ a₁ a₂ a₃) *
        translatorGeom m c hbar b₀ b₁ b₂ b₃ := by
  rw [translatorGeom_eq_translator hlam, translatorGeom_eq_translator hlam,
    translatorGeom_eq_translator hlam, translatorGeom_eq_translator hlam]
  have hrev1 := (translator_rev_and_unitary (a₀ + d₀) (a₁ + d₁) (a₂ + d₂) (a₃ + d₃)).2.2.2.2.1
  have hrev0 := (translator_rev_and_unitary a₀ a₁ a₂ a₃).2.2.2.2.1
  rw [hrev1, hrev0]
  have hmul1 :=
    (translator_group_law (-(a₀ + d₀)) (-(a₁ + d₁)) (-(a₂ + d₂)) (-(a₃ + d₃))
        (b₀ + d₀) (b₁ + d₁) (b₂ + d₂) (b₃ + d₃)).2.1
  have hmul0 := (translator_group_law (-a₀) (-a₁) (-a₂) (-a₃) b₀ b₁ b₂ b₃).2.1
  rw [hmul1, hmul0]
  congr 1 <;> ring

end PGA
end DoubleSpacetimeTheory
