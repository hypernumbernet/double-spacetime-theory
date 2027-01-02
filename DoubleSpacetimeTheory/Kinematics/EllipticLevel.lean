import DoubleSpacetimeTheory.Kinematics.Effective
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elliptic level sets of the effective Lorentz factor

Algebraic verification of the bridge quartic, the level curve
`s² = t (t - g) (g t - 1)`, its real branches, the order-2 translation
`(t, s) ↦ (t⁻¹, -s / t²)`, and the point counts over `𝔽ₚ`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

open Polynomial Real WeierstrassCurve WeierstrassCurve.Affine

namespace DoubleSpacetimeTheory

/-! ## Bridge quartic -/

/-- `t² - 2(k+1)t + 1`. -/
noncomputable def quadPlus (k : R) [CommRing R] : R[X] :=
  X ^ 2 - C (2 * (k + 1)) * X + C 1

/-- `t² - 2(k-1)t + 1`. -/
noncomputable def quadMinus (k : R) [CommRing R] : R[X] :=
  X ^ 2 - C (2 * (k - 1)) * X + C 1

/-- Right-hand side of the bridged curve, as a degree-4 polynomial. -/
noncomputable def bridgePoly (k : R) [CommRing R] : R[X] :=
  -(quadPlus k * quadMinus k)

variable {R : Type*} [CommRing R]

lemma bridge_identity (k t : R) :
    4 * t ^ 2 - (t ^ 2 - 2 * k * t + 1) ^ 2 =
      -((t ^ 2 - 2 * (k + 1) * t + 1) * (t ^ 2 - 2 * (k - 1) * t + 1)) := by
  ring

lemma quadPlus_quadratic (k : R) :
    quadPlus k = C 1 * X ^ 2 + C (-(2 * (k + 1))) * X + C 1 := by
  rw [quadPlus, ← one_mul (X ^ 2), ← C_1, sub_eq_add_neg, ← neg_mul, ← map_neg]
  ac_rfl

lemma quadMinus_quadratic (k : R) :
    quadMinus k = C 1 * X ^ 2 + C (-(2 * (k - 1))) * X + C 1 := by
  rw [quadMinus, ← one_mul (X ^ 2), ← C_1, sub_eq_add_neg, ← neg_mul, ← map_neg]
  ac_rfl

lemma quadPlus_degree (k : R) [Nontrivial R] : (quadPlus k).degree = 2 := by
  rw [quadPlus_quadratic]
  simpa using degree_quadratic (a := (1 : R)) (b := -(2 * (k + 1))) (c := (1 : R)) one_ne_zero

lemma quadMinus_degree (k : R) [Nontrivial R] : (quadMinus k).degree = 2 := by
  rw [quadMinus_quadratic]
  simpa using degree_quadratic (a := (1 : R)) (b := -(2 * (k - 1))) (c := (1 : R)) one_ne_zero

lemma quadPlus_natDegree (k : R) [Nontrivial R] : (quadPlus k).natDegree = 2 :=
  natDegree_eq_of_degree_eq_some (quadPlus_degree k)

lemma quadMinus_natDegree (k : R) [Nontrivial R] : (quadMinus k).natDegree = 2 :=
  natDegree_eq_of_degree_eq_some (quadMinus_degree k)

lemma quadPlus_monic (k : R) [Nontrivial R] : (quadPlus k).Monic := by
  rw [Monic, quadPlus_quadratic]
  simpa using leadingCoeff_quadratic (a := (1 : R)) (b := -(2 * (k + 1))) (c := (1 : R)) one_ne_zero

lemma quadMinus_monic (k : R) [Nontrivial R] : (quadMinus k).Monic := by
  rw [Monic, quadMinus_quadratic]
  simpa using leadingCoeff_quadratic (a := (1 : R)) (b := -(2 * (k - 1))) (c := (1 : R)) one_ne_zero

lemma quadPlus_coeff_zero (k : R) : (quadPlus k).coeff 0 = 1 := by
  rw [quadPlus_quadratic]
  simp [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_one]

lemma quadMinus_coeff_zero (k : R) : (quadMinus k).coeff 0 = 1 := by
  rw [quadMinus_quadratic]
  simp [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_one]

lemma quadPlus_coeff_two (k : R) : (quadPlus k).coeff 2 = 1 := by
  rw [quadPlus_quadratic]
  simp [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_one]

lemma quadMinus_coeff_two (k : R) : (quadMinus k).coeff 2 = 1 := by
  rw [quadMinus_quadratic]
  simp [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_one]

lemma quadMinus_eq_add (k : R) : quadMinus k = quadPlus k + C 4 * X := by
  rw [quadPlus_quadratic, quadMinus_quadratic]
  have hcoef : C (-(2 * (k - 1))) = C (-(2 * (k + 1))) + C 4 := by
    rw [← map_add]
    exact congr_arg C (by ring)
  rw [hcoef, add_mul]
  ac_rfl

lemma quadPlus_deriv_natDegree (k : R) [Nontrivial R] (h2 : (2 : R) ≠ 0) :
    (quadPlus k).derivative.natDegree = 1 := by
  have hle : (quadPlus k).derivative.natDegree ≤ 1 := by
    have h := natDegree_derivative_le (quadPlus k)
    rw [quadPlus_natDegree] at h
    simpa using h
  have hge : 1 ≤ (quadPlus k).derivative.natDegree := by
    apply le_natDegree_of_ne_zero
    rw [coeff_derivative, quadPlus_coeff_two]
    norm_num
    exact h2
  exact le_antisymm hle hge

lemma quadMinus_deriv_natDegree (k : R) [Nontrivial R] (h2 : (2 : R) ≠ 0) :
    (quadMinus k).derivative.natDegree = 1 := by
  have hle : (quadMinus k).derivative.natDegree ≤ 1 := by
    have h := natDegree_derivative_le (quadMinus k)
    rw [quadMinus_natDegree] at h
    simpa using h
  have hge : 1 ≤ (quadMinus k).derivative.natDegree := by
    apply le_natDegree_of_ne_zero
    rw [coeff_derivative, quadMinus_coeff_two]
    norm_num
    exact h2
  exact le_antisymm hle hge

lemma resultant_quadPlus_quadMinus (k : R) [Nontrivial R] :
    resultant (quadPlus k) (quadMinus k) = 16 := by
  have hnat : (quadPlus k).natDegree = 2 := quadPlus_natDegree k
  have hsub : quadMinus k = (C 4 * X) + quadPlus k * 1 := by
    rw [mul_one, add_comm]
    exact quadMinus_eq_add k
  have hres : resultant (quadPlus k) (quadMinus k) 2 2 =
      resultant (quadPlus k) (C 4 * X) 2 2 := by
    rw [hsub]
    exact resultant_add_mul_right (f := quadPlus k) (g := C 4 * X) (p := 1) (m := 2) (n := 2)
      (by simp) (by simp [hnat])
  have hscale : resultant (quadPlus k) (C 4 * X) 2 2 =
      4 ^ 2 * resultant (quadPlus k) X 2 2 := by
    simpa using
      (resultant_C_mul_right (f := quadPlus k) (g := X) (r := (4 : R)) (m := 2) (n := 2))
  have hpad : resultant (quadPlus k) X 2 2 =
      (quadPlus k).coeff 2 * resultant (quadPlus k) X 2 1 := by
    have hdegX : (X : R[X]).natDegree ≤ 1 := by simp
    simpa using
      (resultant_add_right_deg (f := quadPlus k) (g := (X : R[X])) (m := 2) (n := 1) 1 hdegX)
  have hX : resultant (quadPlus k) (X ^ 1) 2 1 = (quadPlus k).coeff 0 := by
    simpa using
      (resultant_X_pow_right (quadPlus k) 2 1 (by simp [hnat]))
  have hdef : resultant (quadPlus k) (quadMinus k) =
      resultant (quadPlus k) (quadMinus k) 2 2 := by
    unfold resultant
    rw [hnat, quadMinus_natDegree]
  rw [hdef, hres, hscale, hpad, quadPlus_coeff_two, one_mul]
  rw [show (X : R[X]) = X ^ 1 by simp, hX, quadPlus_coeff_zero]
  norm_num

lemma quadPlus_discr (k : R) [Nontrivial R] : (quadPlus k).discr = 4 * k * (k + 2) := by
  have hd := discr_of_degree_eq_two (quadPlus_degree k)
  rw [hd]
  have h1 : (quadPlus k).coeff 1 = -(2 * (k + 1)) := by
    rw [quadPlus_quadratic]
    simp [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_one]
  have h0 : (quadPlus k).coeff 0 = 1 := quadPlus_coeff_zero k
  have h2 : (quadPlus k).coeff 2 = 1 := quadPlus_coeff_two k
  rw [h1, h0, h2]
  ring

lemma quadMinus_discr (k : R) [Nontrivial R] : (quadMinus k).discr = 4 * k * (k - 2) := by
  have hd := discr_of_degree_eq_two (quadMinus_degree k)
  rw [hd]
  have h1 : (quadMinus k).coeff 1 = -(2 * (k - 1)) := by
    rw [quadMinus_quadratic]
    simp [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_one]
  have h0 : (quadMinus k).coeff 0 = 1 := quadMinus_coeff_zero k
  have h2 : (quadMinus k).coeff 2 = 1 := quadMinus_coeff_two k
  rw [h1, h0, h2]
  ring

lemma product_natDegree (k : R) [Nontrivial R] :
    (quadPlus k * quadMinus k).natDegree = 4 := by
  rw [(quadPlus_monic k).natDegree_mul (quadMinus_monic k), quadPlus_natDegree, quadMinus_natDegree]

lemma product_monic (k : R) [Nontrivial R] : (quadPlus k * quadMinus k).Monic :=
  (quadPlus_monic k).mul (quadMinus_monic k)

lemma product_deriv_degree (k : R) [Nontrivial R] :
    (quadPlus k * quadMinus k).derivative.natDegree ≤ 3 := by
  have h := natDegree_derivative_le (quadPlus k * quadMinus k)
  rw [product_natDegree] at h
  simpa using h

/-- Discriminant of the monic product of the two bridge quadratics. -/
lemma product_discr (k : R) [Nontrivial R] (h2 : (2 : R) ≠ 0) :
    (quadPlus k * quadMinus k).discr = 4096 * k ^ 2 * (k - 2) * (k + 2) := by
  let q1 : R[X] := quadPlus k
  let q2 : R[X] := quadMinus k
  let h : R[X] := q1 * q2
  have hq1 : q1.natDegree = 2 := quadPlus_natDegree k
  have hq2 : q2.natDegree = 2 := quadMinus_natDegree k
  have hd1 : q1.derivative.natDegree = 1 := quadPlus_deriv_natDegree k h2
  have hd2 : q2.derivative.natDegree = 1 := quadMinus_deriv_natDegree k h2
  have hnat : h.natDegree = 4 := product_natDegree k
  have hder : h.derivative = q1.derivative * q2 + q1 * q2.derivative := by
    simp [h, q1, q2, derivative_mul]
  have hdisc : resultant h h.derivative 4 3 = h.discr := by
    have hdeg : 0 < h.degree := by
      rw [degree_eq_natDegree (product_monic k).ne_zero, hnat]
      decide
    have hres := resultant_deriv (f := h) hdeg
    rw [hnat] at hres
    have hsign : (-1 : R) ^ (4 * (4 - 1) / 2) = 1 := by norm_num
    have hlead : h.leadingCoeff = 1 := (product_monic k).leadingCoeff
    rw [hsign, hlead] at hres
    simpa [show (4 - 1 : ℕ) = 3 by decide, one_mul] using hres
  have hsplit : resultant h h.derivative 4 3 =
      resultant q1 h.derivative 2 3 * resultant q2 h.derivative 2 3 := by
    have hle : h.derivative.natDegree ≤ 3 := product_deriv_degree k
    have hmul := resultant_mul_left (f₁ := q1) (f₂ := q2) (g := h.derivative) 3 hle
    rw [hq1, hq2] at hmul
    simpa [h] using hmul
  have hsub1 : resultant q1 h.derivative 2 3 = resultant q1 (q1.derivative * q2) 2 3 := by
    have hform : h.derivative = q1.derivative * q2 + q1 * q2.derivative := hder
    rw [hform]
    have hp : q2.derivative.natDegree + 2 ≤ 3 := by rw [hd2]
    have hf : q1.natDegree ≤ 2 := by rw [hq1]
    simpa [add_comm] using
      (resultant_add_mul_right (f := q1) (g := q1.derivative * q2) (p := q2.derivative)
        (m := 2) (n := 3) hp hf)
  have hsub2 : resultant q2 h.derivative 2 3 = resultant q2 (q2.derivative * q1) 2 3 := by
    have hform : h.derivative = q2.derivative * q1 + q2 * q1.derivative := by
      rw [hder]
      ring
    rw [hform]
    have hp : q1.derivative.natDegree + 2 ≤ 3 := by rw [hd1]
    have hf : q2.natDegree ≤ 2 := by rw [hq2]
    simpa [add_comm] using
      (resultant_add_mul_right (f := q2) (g := q2.derivative * q1) (p := q1.derivative)
        (m := 2) (n := 3) hp hf)
  have hmul1 : resultant q1 (q1.derivative * q2) 2 3 =
      resultant q1 q1.derivative 2 1 * resultant q1 q2 2 2 := by
    have hm : q1.natDegree ≤ 2 := by rw [hq1]
    have hmul := resultant_mul_right (f := q1) (g₁ := q1.derivative) (g₂ := q2) 2 hm
    rw [hd1, hq2] at hmul
    exact hmul
  have hmul2 : resultant q2 (q2.derivative * q1) 2 3 =
      resultant q2 q2.derivative 2 1 * resultant q2 q1 2 2 := by
    have hm : q2.natDegree ≤ 2 := by rw [hq2]
    have hmul := resultant_mul_right (f := q2) (g₁ := q2.derivative) (g₂ := q1) 2 hm
    rw [hd2, hq1] at hmul
    exact hmul
  have hcomm : resultant q2 q1 2 2 = resultant q1 q2 2 2 := by
    have h := resultant_comm (f := q2) (g := q1) (m := 2) (n := 2)
    have hsign : (-1 : R) ^ (2 * 2) = 1 := by norm_num
    rw [h, hsign, one_mul]
  have hdres1 : resultant q1 q1.derivative 2 1 = -q1.discr := by
    have hdeg : 0 < q1.degree := by
      rw [quadPlus_degree]
      decide
    have hres := resultant_deriv (f := q1) hdeg
    rw [hq1] at hres
    have hsign : (-1 : R) ^ (2 * (2 - 1) / 2) = -1 := by norm_num
    have hlead : q1.leadingCoeff = 1 := (quadPlus_monic k).leadingCoeff
    rw [hsign, hlead, mul_one, neg_one_mul] at hres
    simpa using hres
  have hdres2 : resultant q2 q2.derivative 2 1 = -q2.discr := by
    have hdeg : 0 < q2.degree := by
      rw [quadMinus_degree]
      decide
    have hres := resultant_deriv (f := q2) hdeg
    rw [hq2] at hres
    have hsign : (-1 : R) ^ (2 * (2 - 1) / 2) = -1 := by norm_num
    have hlead : q2.leadingCoeff = 1 := (quadMinus_monic k).leadingCoeff
    rw [hsign, hlead, mul_one, neg_one_mul] at hres
    simpa using hres
  have hdef1 : resultant q1 q1.derivative 2 = resultant q1 q1.derivative 2 1 := by
    unfold resultant
    rw [hd1]
  have hdef2 : resultant q2 q2.derivative 2 = resultant q2 q2.derivative 2 1 := by
    unfold resultant
    rw [hd2]
  have hdef12 : resultant q1 q2 2 = resultant q1 q2 2 2 := by
    unfold resultant
    rw [hq2]
  have h16 : resultant q1 q2 2 2 = 16 := by
    have hslot : resultant q1 q2 = resultant q1 q2 2 2 := by
      unfold resultant
      rw [hq1, hq2]
    rw [← hslot]
    exact resultant_quadPlus_quadMinus k
  calc
    h.discr = resultant h h.derivative 4 3 := hdisc.symm
    _ = resultant q1 h.derivative 2 3 * resultant q2 h.derivative 2 3 := hsplit
    _ = resultant q1 (q1.derivative * q2) 2 3 * resultant q2 (q2.derivative * q1) 2 3 := by
      rw [hsub1, hsub2]
    _ = (resultant q1 q1.derivative 2 1 * resultant q1 q2 2 2) *
          (resultant q2 q2.derivative 2 1 * resultant q2 q1 2 2) := by
      rw [hmul1, hmul2]
    _ = (-q1.discr) * 16 * ((-q2.discr) * 16) := by
      rw [hdres1, h16, hdres2, hcomm, h16]
    _ = 4096 * k ^ 2 * (k - 2) * (k + 2) := by
      rw [quadPlus_discr, quadMinus_discr]
      ring

lemma bridgePoly_eq_neg (k : R) : bridgePoly k = C (-1) * (quadPlus k * quadMinus k) := by
  simp [bridgePoly]

lemma bridge_discr (k : R) [Nontrivial R] [NoZeroDivisors R] (h2 : (2 : R) ≠ 0) :
    (bridgePoly k).discr = 4096 * k ^ 2 * (k - 2) * (k + 2) := by
  let h : R[X] := quadPlus k * quadMinus k
  have hprod : h.discr = 4096 * k ^ 2 * (k - 2) * (k + 2) := product_discr k h2
  have hf : bridgePoly k = C (-1) * h := bridgePoly_eq_neg k
  have hnatH : h.natDegree = 4 := product_natDegree k
  have hnat : (bridgePoly k).natDegree = 4 := by
    rw [hf]
    rw [natDegree_C_mul (by simp : (-1 : R) ≠ 0)]
    exact hnatH
  have hder : (bridgePoly k).derivative = C (-1) * h.derivative := by
    rw [hf]
    exact derivative_C_mul (-1) h
  have hlead : (bridgePoly k).leadingCoeff = -1 := by
    rw [hf, leadingCoeff_mul, leadingCoeff_C, (product_monic k).leadingCoeff]
    ring
  have hdeg : 0 < (bridgePoly k).degree := by
    rw [degree_eq_natDegree
      (by rw [hf]; exact mul_ne_zero (by simp) (product_monic k).ne_zero), hnat]
    decide
  have hres := resultant_deriv (f := bridgePoly k) hdeg
  rw [hnat] at hres
  have hsign : (-1 : R) ^ (4 * (4 - 1) / 2) = 1 := by norm_num
  rw [hsign, hlead] at hres
  -- `resultant = 1 * (-1) * discr = -discr`
  have hres' : resultant (bridgePoly k) (bridgePoly k).derivative 4 3 = -(bridgePoly k).discr := by
    simpa [show (4 - 1 : ℕ) = 3 by decide, one_mul, neg_mul] using hres
  have hscale : resultant (bridgePoly k) (C (-1) * h.derivative) 4 3 =
      (-1) ^ 4 * resultant (bridgePoly k) h.derivative 4 3 := by
    simpa using (resultant_C_mul_right (f := bridgePoly k) (g := h.derivative)
      (r := (-1 : R)) (m := 4) (n := 3))
  have hscale' : resultant (C (-1) * h) h.derivative 4 3 =
      (-1) ^ 3 * resultant h h.derivative 4 3 := by
    simpa using
      (resultant_C_mul_left (f := h) (g := h.derivative) (r := (-1 : R)) (m := 4) (n := 3))
  have hdiscH : resultant h h.derivative 4 3 = h.discr := by
    have hdegH : 0 < h.degree := by
      rw [degree_eq_natDegree (product_monic k).ne_zero, hnatH]
      decide
    have hresH := resultant_deriv (f := h) hdegH
    rw [hnatH] at hresH
    have hsignH : (-1 : R) ^ (4 * (4 - 1) / 2) = 1 := by norm_num
    rw [hsignH, (product_monic k).leadingCoeff] at hresH
    simpa [show (4 - 1 : ℕ) = 3 by decide, one_mul] using hresH
  calc
    (bridgePoly k).discr = -resultant (bridgePoly k) (bridgePoly k).derivative 4 3 := by
      rw [hres']; ring
    _ = -resultant (bridgePoly k) (C (-1) * h.derivative) 4 3 := by rw [hder]
    _ = -((-1) ^ 4 * resultant (bridgePoly k) h.derivative 4 3) := by rw [hscale]
    _ = -resultant (C (-1) * h) h.derivative 4 3 := by rw [hf]; ring
    _ = -((-1) ^ 3 * resultant h h.derivative 4 3) := by rw [hscale']
    _ = h.discr := by rw [hdiscH]; ring
    _ = 4096 * k ^ 2 * (k - 2) * (k + 2) := hprod

lemma X_sub_one_sq : (X - C (1 : R)) ^ 2 = C 1 * X ^ 2 + C (-(2 : R)) * X + C 1 := by
  ring_nf
  rw [mul_two, C_1, one_pow, mul_one]
  have h : (X : R[X]) * C (-(2 : R)) = -(X + X) := by
    rw [map_neg, mul_neg, neg_inj]
    have htwo : C (2 : R) = (1 : R[X]) + 1 := by
      rw [← C_1, ← map_add]
      norm_num
    rw [htwo, mul_add, mul_one]
  rw [← h]
  ac_rfl

lemma quadMinus_two_sq : quadMinus (2 : R) = (X - C 1) ^ 2 := by
  rw [quadMinus_quadratic, X_sub_one_sq]
  congr 2
  ring_nf

lemma quadPlus_zero_sq : quadPlus (0 : R) = (X - C 1) ^ 2 := by
  rw [quadPlus_quadratic, X_sub_one_sq]
  congr 2
  ring_nf

lemma X_add_one_sq : (X + C (1 : R)) ^ 2 = C 1 * X ^ 2 + C (2 : R) * X + C 1 := by
  ring_nf
  rw [C_1, one_pow, mul_one]
  have h : (X : R[X]) * C (2 : R) = X + X := by
    have htwo : C (2 : R) = (1 : R[X]) + 1 := by
      rw [← C_1, ← map_add]
      norm_num
    rw [htwo, mul_add, mul_one]
  -- `X * 1 * 2` is `X * 2` after `mul_one` fails to see the left factor; rewrite `* 2` directly.
  rw [mul_one] at *
  conv_lhs =>
    arg 1
    rw [mul_two]
  rw [← h, ← one_mul (X ^ 2), ← C_1]

lemma quadMinus_zero_sq : quadMinus (0 : R) = (X + C 1) ^ 2 := by
  rw [quadMinus_quadratic, X_add_one_sq]
  congr 2
  ring_nf

lemma quadPlus_neg_two_sq : quadPlus (-(2 : R)) = (X + C 1) ^ 2 := by
  rw [quadPlus_quadratic, X_add_one_sq]
  congr 2
  ring_nf

/-- The bridge quartic is separable exactly away from the three degenerate moduli. -/
lemma bridge_discr_eq_zero_iff (k : R) [Nontrivial R] [NoZeroDivisors R] (h2 : (2 : R) ≠ 0) :
    (bridgePoly k).discr = 0 ↔ k = 0 ∨ k = 2 ∨ k = -2 := by
  rw [bridge_discr k h2]
  have hpow : (4096 : R) = (2 : R) ^ 12 := by norm_num
  have h4096 : (4096 : R) ≠ 0 := by
    rw [hpow]
    exact pow_ne_zero 12 h2
  rw [show 4096 * k ^ 2 * (k - 2) * (k + 2) = ((4096 * k ^ 2) * (k - 2)) * (k + 2) by ring]
  simp [mul_eq_zero, h4096, sq_eq_zero_iff, sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]

/-- Coaxial hyperboloid and sphere split into a pair of circles. -/
lemma alignedQuadrics_split {t x y rad : ℝ}
    (hH : t ^ 2 - x ^ 2 - y ^ 2 = 1) (hS : t ^ 2 + x ^ 2 + y ^ 2 = rad ^ 2) :
    (t = Real.sqrt ((rad ^ 2 + 1) / 2) ∨ t = -Real.sqrt ((rad ^ 2 + 1) / 2)) ∧
      x ^ 2 + y ^ 2 = (rad ^ 2 - 1) / 2 := by
  have ht : t ^ 2 = (rad ^ 2 + 1) / 2 := by
    linear_combination (hH + hS) / 2
  have hxy : x ^ 2 + y ^ 2 = (rad ^ 2 - 1) / 2 := by
    linear_combination (hS - hH) / 2
  refine ⟨?_, hxy⟩
  have hnonneg : 0 ≤ (rad ^ 2 + 1) / 2 := by positivity
  have hsq : t ^ 2 = (Real.sqrt ((rad ^ 2 + 1) / 2)) ^ 2 := by
    rw [Real.sq_sqrt hnonneg, ht]
  exact (sq_eq_sq_iff_eq_or_eq_neg).1 hsq

/-! ## The level curve of `γ_eff` -/

noncomputable def levelCurve (g : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := -(1 + g ^ 2)
  a₃ := 0
  a₄ := g ^ 2
  a₆ := 0

noncomputable def levelCubic (g : R) : R[X] :=
  C g * X ^ 3 + C (-(1 + g ^ 2)) * X ^ 2 + C g * X + C 0

lemma level_cubic_eval (g t : R) :
    t * (t - g) * (g * t - 1) = g * t ^ 3 - (1 + g ^ 2) * t ^ 2 + g * t := by
  ring

lemma levelCubic_discr (g : R) [Nontrivial R] (hg : g ≠ 0) :
    (levelCubic g).discr = g ^ 2 * (g - 1) ^ 2 * (g + 1) ^ 2 := by
  have hdeg : (levelCubic g).degree = 3 := by
    simpa only [levelCubic] using
      (degree_cubic (b := -(1 + g ^ 2)) (c := g) (d := (0 : R)) hg)
  rw [discr_of_degree_eq_three hdeg]
  have hc0 : (levelCubic g).coeff 0 = 0 := by
    simp only [levelCubic, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hc1 : (levelCubic g).coeff 1 = g := by
    simp only [levelCubic, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hc2 : (levelCubic g).coeff 2 = -(1 + g ^ 2) := by
    simp only [levelCubic, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hc3 : (levelCubic g).coeff 3 = g := by
    simp only [levelCubic, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  rw [hc0, hc1, hc2, hc3]
  ring

lemma levelCurve_Δ (g : R) : (levelCurve g).Δ = 16 * g ^ 4 * (g ^ 2 - 1) ^ 2 := by
  simp only [levelCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma levelCurve_isElliptic {F : Type*} [Field F] (g : F) (h2 : (2 : F) ≠ 0)
    (hg0 : g ≠ 0) (hg1 : g ≠ 1) (hgm : g ≠ -1) : (levelCurve g).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, levelCurve_Δ]
  have h16 : (16 : F) ≠ 0 := by
    have : (16 : F) = (2 : F) ^ 4 := by norm_num
    rw [this]
    exact pow_ne_zero 4 h2
  have hsq : g ^ 2 - 1 ≠ 0 := by
    rw [sub_ne_zero, sq_ne_one_iff]
    exact ⟨hg1, hgm⟩
  exact mul_ne_zero (mul_ne_zero h16 (pow_ne_zero 4 hg0)) (pow_ne_zero 2 hsq)

lemma level_weierstrass_iff {F : Type*} [Field F] (g x y : F) (hg : g ≠ 0) :
    y ^ 2 = x ^ 3 + (levelCurve g).a₂ * x ^ 2 + (levelCurve g).a₄ * x + (levelCurve g).a₆ ↔
      (y / g) ^ 2 = (x / g) * (x / g - g) * (g * (x / g) - 1) := by
  simp only [levelCurve]
  field_simp [hg]
  constructor <;> intro h <;> linear_combination h

noncomputable def gammaEff (α θ : ℝ) : ℝ :=
  Real.cosh α - Real.sinh α * Real.sin θ

lemma gammaEff_eq_time (α θ : ℝ) :
    gammaEff α θ = scalarPart α θ ^ 2 + bivectorCoeff α θ ^ 2 :=
  (time_component α θ).symm

lemma gammaEff_lower_bound (α θ : ℝ) : Real.exp (-|α|) ≤ gammaEff α θ := by
  rw [gammaEff_eq_time]
  exact time_component_lower_bound α θ

lemma gammaEff_pos (α θ : ℝ) : 0 < gammaEff α θ := by
  rw [gammaEff_eq_time]
  exact time_component_pos α θ

lemma cosh_of_exp (α : ℝ) :
    Real.cosh α = (Real.exp α + Real.exp (-α)) / 2 :=
  Real.cosh_eq α

lemma sinh_of_exp (α : ℝ) :
    Real.sinh α = (Real.exp α - Real.exp (-α)) / 2 :=
  Real.sinh_eq α

lemma sin_of_level {α θ g : ℝ} (ht : Real.exp α ≠ 1) (hg : gammaEff α θ = g) :
    Real.sin θ =
      ((Real.exp α) ^ 2 - 2 * g * Real.exp α + 1) / ((Real.exp α) ^ 2 - 1) := by
  have hα : α ≠ 0 := by
    intro h0
    exact ht (by simp [h0])
  have hsh : Real.sinh α ≠ 0 := by simpa [sinh_eq_zero_iff] using hα
  have hg' : Real.cosh α - Real.sinh α * Real.sin θ = g := by simpa [gammaEff] using hg
  have hs : Real.sin θ = (Real.cosh α - g) / Real.sinh α := by
    rw [eq_div_iff hsh]
    linear_combination -hg'
  set t : ℝ := Real.exp α
  have hcosh : Real.cosh α = (t + t⁻¹) / 2 := by
    rw [cosh_of_exp, Real.exp_neg]
  have hsinh : Real.sinh α = (t - t⁻¹) / 2 := by
    rw [sinh_of_exp, Real.exp_neg]
  have ht2 : t ^ 2 ≠ 1 := by
    intro hsq
    rcases (sq_eq_one_iff).mp hsq with ht1 | ht1
    · exact ht ht1
    · have hpos : 0 < t := Real.exp_pos α
      linarith
  rw [hs, hcosh, hsinh]
  have ht0 : t ≠ 0 := ne_of_gt (Real.exp_pos α)
  field_simp [hsh, ht2, ht0]
  ring

lemma cos_sq_of_level (t g : ℝ) (ht : t ^ 2 ≠ 1) :
    1 - ((t ^ 2 - 2 * g * t + 1) / (t ^ 2 - 1)) ^ 2 =
      4 * t * (t - g) * (g * t - 1) / (t ^ 2 - 1) ^ 2 := by
  field_simp [ht]
  ring

lemma s_on_level (t g c : ℝ) (ht : t ^ 2 ≠ 1)
    (hc : c ^ 2 = 4 * t * (t - g) * (g * t - 1) / (t ^ 2 - 1) ^ 2) :
    ((t ^ 2 - 1) / 2 * c) ^ 2 = t * (t - g) * (g * t - 1) := by
  have hpow : ((t ^ 2 - 1) / 2 * c) ^ 2 = ((t ^ 2 - 1) / 2) ^ 2 * c ^ 2 := by ring
  rw [hpow, hc]
  field_simp [ht]
  ring

lemma level_factor (g t : ℝ) (hg : g ≠ 0) :
    t * (t - g) * (g * t - 1) = g * t * (t - g) * (t - g⁻¹) := by
  field_simp [hg]

lemma modulus_cases {g : ℝ} (hg : 0 < g) :
    (g ≤ 1 → min g g⁻¹ = g ∧ (min g g⁻¹)⁻¹ = g⁻¹) ∧
      (1 ≤ g → min g g⁻¹ = g⁻¹ ∧ (min g g⁻¹)⁻¹ = g) := by
  constructor
  · intro hg1
    have hle : g ≤ g⁻¹ := by
      rw [← mul_le_mul_iff_of_pos_left hg, mul_inv_cancel₀ (ne_of_gt hg), ← sq]
      nlinarith
    exact ⟨min_eq_left hle, by rw [min_eq_left hle]⟩
  · intro hg1
    have hle : g⁻¹ ≤ g := by
      rw [← mul_le_mul_iff_of_pos_left hg, mul_inv_cancel₀ (ne_of_gt hg), ← sq]
      nlinarith
    have hinv : (g⁻¹)⁻¹ = g := inv_inv g
    exact ⟨min_eq_right hle, by rw [min_eq_right hle, hinv]⟩

lemma real_nonneg_gt {g t : ℝ} (hg : 1 < g) (ht : 0 < t) :
    0 ≤ t * (t - g) * (g * t - 1) ↔ t ≤ g⁻¹ ∨ g ≤ t := by
  have hg0 : 0 < g := by linarith
  have hfac : t * (t - g) * (g * t - 1) = g * t * (t - g⁻¹) * (t - g) := by
    rw [level_factor g t (ne_of_gt hg0)]
    ring
  rw [hfac]
  have hpos : 0 < g * t := mul_pos hg0 ht
  rw [mul_assoc]
  simp only [mul_nonneg_iff_of_pos_left hpos]
  -- `(t - g⁻¹) * (t - g) ≥ 0` for `t ≤ g⁻¹ < g` or `g ≤ t`.
  have hord : g⁻¹ < g := by
    rw [← mul_lt_mul_iff_of_pos_left hg0, mul_inv_cancel₀ (ne_of_gt hg0), ← sq]
    nlinarith
  constructor
  · intro h
    rcases le_or_gt t g⁻¹ with hle | hgt
    · exact Or.inl hle
    · have htg : 0 < t - g⁻¹ := sub_pos.mpr hgt
      have : 0 ≤ t - g :=
        nonneg_of_mul_nonneg_right (by simpa [mul_comm] using h) htg
      exact Or.inr (sub_nonneg.mp this)
  · intro h
    rcases h with hle | hge
    · have h1 : t - g⁻¹ ≤ 0 := sub_nonpos.mpr hle
      have h2 : t - g < 0 := by linarith
      exact mul_nonneg_of_nonpos_of_nonpos h1 (le_of_lt h2)
    · have h1 : 0 ≤ t - g⁻¹ := by linarith
      have h2 : 0 ≤ t - g := sub_nonneg.mpr hge
      exact mul_nonneg h1 h2

lemma real_nonneg_lt {g t : ℝ} (hg0 : 0 < g) (hg1 : g < 1) (ht : 0 < t) :
    0 ≤ t * (t - g) * (g * t - 1) ↔ t ≤ g ∨ g⁻¹ ≤ t := by
  have hfac : t * (t - g) * (g * t - 1) = g * t * (t - g) * (t - g⁻¹) :=
    level_factor g t (ne_of_gt hg0)
  rw [hfac, mul_assoc]
  have hpos : 0 < g * t := mul_pos hg0 ht
  simp only [mul_nonneg_iff_of_pos_left hpos]
  have hord : g < g⁻¹ := by
    rw [← mul_lt_mul_iff_of_pos_left hg0, ← sq, mul_inv_cancel₀ (ne_of_gt hg0)]
    nlinarith
  constructor
  · intro h
    rcases le_or_gt t g with hle | hgt
    · exact Or.inl hle
    · have htg : 0 < t - g := sub_pos.mpr hgt
      have : 0 ≤ t - g⁻¹ := nonneg_of_mul_nonneg_right h htg
      exact Or.inr (sub_nonneg.mp this)
  · intro h
    rcases h with hle | hge
    · have h1 : t - g ≤ 0 := sub_nonpos.mpr hle
      have h2 : t - g⁻¹ < 0 := by linarith
      exact mul_nonneg_of_nonpos_of_nonpos h1 (le_of_lt h2)
    · exact mul_nonneg (by linarith) (sub_nonneg.mpr hge)

lemma turning_sin_gt {g : ℝ} (hg : 1 < g) :
    ((g⁻¹) ^ 2 - 2 * g * g⁻¹ + 1) / ((g⁻¹) ^ 2 - 1) = 1 := by
  have hg0 : g ≠ 0 := by linarith
  have hden : (g⁻¹) ^ 2 - 1 ≠ 0 := by
    intro h
    field_simp [hg0] at h
    nlinarith
  have hnum : (g⁻¹) ^ 2 - 2 * g * g⁻¹ + 1 = (g⁻¹) ^ 2 - 1 := by
    field_simp [hg0]
    ring
  rw [hnum, div_self hden]

lemma turning_sin_lt {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1) :
    (g ^ 2 - 2 * g * g + 1) / (g ^ 2 - 1) = -1 := by
  have hne : g ^ 2 ≠ 1 := by nlinarith
  have hnum : g ^ 2 - 2 * g * g + 1 = 1 - g ^ 2 := by ring
  rw [hnum]
  field_simp [hne]
  ring

lemma turning_cos_zero_gt {g : ℝ} (hg : 1 < g) :
    4 * g⁻¹ * (g⁻¹ - g) * (g * g⁻¹ - 1) = 0 := by
  have hg0 : g ≠ 0 := by linarith
  have : g * g⁻¹ - 1 = 0 := by
    field_simp [hg0]
    ring
  rw [this, mul_zero]

lemma turning_cos_zero_lt (g : ℝ) :
    4 * g * (g - g) * (g * g - 1) = 0 := by
  ring

lemma neg_branch_sin_neg {g t : ℝ} (hg0 : 0 < g) (hg1 : g < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    (t ^ 2 - 2 * g * t + 1) / (t ^ 2 - 1) < 0 := by
  have hnum : 0 < t ^ 2 - 2 * g * t + 1 := by
    nlinarith [sq_nonneg (t - g)]
  have hden : t ^ 2 - 1 < 0 := by nlinarith
  exact div_neg_of_pos_of_neg hnum hden

lemma sin_zero_impossible {g t : ℝ} (hg0 : 0 < g) (hg1 : g < 1) :
    t ^ 2 - 2 * g * t + 1 ≠ 0 := by
  nlinarith [sq_nonneg (t - g)]

lemma sr_point (g : ℝ) (hg : 1 < g) :
    let sroot := Real.sqrt (g ^ 2 - 1)
    let t := g - sroot
    0 < t ∧ t < 1 ∧ t * (g + sroot) = 1 ∧ (t + t⁻¹) / 2 = g ∧
      t ^ 2 - 2 * g * t + 1 = 0 := by
  intro sroot t
  have hnn : 0 ≤ g ^ 2 - 1 := by nlinarith
  have hsq : sroot ^ 2 = g ^ 2 - 1 := Real.sq_sqrt hnn
  have hpos : 0 < t := by
    have : sroot < g := by
      rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) (by linarith : 0 ≤ g), hsq]
      nlinarith
    linarith
  have hlt : t < 1 := by
    have : g - 1 < sroot := by
      have h1 : 0 ≤ g - 1 := by linarith
      rw [← sq_lt_sq₀ h1 (Real.sqrt_nonneg _), hsq]
      nlinarith
    linarith
  have hprod : t * (g + sroot) = 1 := by
    change (g - sroot) * (g + sroot) = 1
    have : (g - sroot) * (g + sroot) = g ^ 2 - sroot ^ 2 := by ring
    rw [this, hsq]
    ring
  have hinv : t⁻¹ = g + sroot := by
    apply mul_left_cancel₀ (ne_of_gt hpos)
    rw [mul_inv_cancel₀ (ne_of_gt hpos)]
    exact hprod.symm
  have hcosh : (t + t⁻¹) / 2 = g := by
    rw [hinv]
    ring
  have hsin : t ^ 2 - 2 * g * t + 1 = 0 := by
    have hsum : t + t⁻¹ = 2 * g := by linear_combination 2 * hcosh
    calc
      t ^ 2 - 2 * g * t + 1 = t * (t + t⁻¹) - 2 * g * t := by
        field_simp [ne_of_gt hpos]
        ring
      _ = t * (2 * g) - 2 * g * t := by rw [hsum]
      _ = 0 := by ring
  exact ⟨hpos, hlt, hprod, hcosh, hsin⟩

lemma positive_s_gives_cos_neg {t c s : ℝ} (ht : t ^ 2 < 1) (hc : c ^ 2 = 1)
    (hs : s = (t ^ 2 - 1) / 2 * c) (hs0 : 0 < s) : c = -1 := by
  have hden : (t ^ 2 - 1) / 2 < 0 := by
    refine div_neg_of_neg_of_pos ?_ two_pos
    linarith
  have hc' : c = 1 ∨ c = -1 := (sq_eq_one_iff).1 hc
  rcases hc' with rfl | rfl
  · rw [hs, mul_one] at hs0
    linarith
  · rfl

lemma jacobi_on_curve {sn cn dn k g : ℝ}
    (hsc : sn ^ 2 + cn ^ 2 = 1) (hkd : k ^ 2 * sn ^ 2 + dn ^ 2 = 1)
    (_hk : 0 < k) (hg : 0 < g) (hmin : k = min g g⁻¹) :
    (Real.sqrt (g * k) * sn * cn * dn) ^ 2 =
      (k * sn ^ 2) * (k * sn ^ 2 - g) * (g * (k * sn ^ 2) - 1) := by
  have hcases := modulus_cases hg
  have hcn : cn ^ 2 = 1 - sn ^ 2 := by linear_combination hsc
  rcases le_total g 1 with hgle | hge
  · have hk' : k = g := by rw [hmin, (hcases.1 hgle).1]
    have hdn : dn ^ 2 = 1 - g ^ 2 * sn ^ 2 := by
      rw [← hk']
      linear_combination hkd
    rw [hk']
    rw [show Real.sqrt (g * g) = g by rw [← sq, Real.sqrt_sq (le_of_lt hg)]]
    calc
      (g * sn * cn * dn) ^ 2 = g ^ 2 * sn ^ 2 * cn ^ 2 * dn ^ 2 := by ring
      _ = g ^ 2 * sn ^ 2 * (1 - sn ^ 2) * (1 - g ^ 2 * sn ^ 2) := by rw [hcn, hdn]
      _ = (g * sn ^ 2) * (g * sn ^ 2 - g) * (g * (g * sn ^ 2) - 1) := by ring
  · have hge' : 1 ≤ g := hge
    have hk' : k = g⁻¹ := by rw [hmin, (hcases.2 hge).1]
    have hsqrt : Real.sqrt (g * k) = 1 := by
      rw [hk', mul_inv_cancel₀ (ne_of_gt hg), Real.sqrt_one]
    have hdn : dn ^ 2 = 1 - k ^ 2 * sn ^ 2 := by linear_combination hkd
    rw [hsqrt, one_mul]
    rw [hk'] at hdn ⊢
    calc
      (sn * cn * dn) ^ 2 = sn ^ 2 * cn ^ 2 * dn ^ 2 := by ring
      _ = sn ^ 2 * (1 - sn ^ 2) * (1 - (g⁻¹) ^ 2 * sn ^ 2) := by rw [hcn, hdn]
      _ = (g⁻¹ * sn ^ 2) * (g⁻¹ * sn ^ 2 - g) * (g * (g⁻¹ * sn ^ 2) - 1) := by
        field_simp [ne_of_gt hg]
        ring

lemma sech_sq_eq (u : ℝ) : (1 / Real.cosh u) ^ 2 = 1 - Real.tanh u ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [Real.cosh_pos u]
  linear_combination -(Real.cosh_sq_sub_sinh_sq u)

lemma tanh_on_singular (u : ℝ) :
    (Real.tanh u / Real.cosh u ^ 2) ^ 2 =
      Real.tanh u ^ 2 * (Real.tanh u ^ 2 - 1) ^ 2 := by
  have h := sech_sq_eq u
  have h4 : (1 / Real.cosh u) ^ 4 = (Real.tanh u ^ 2 - 1) ^ 2 := by
    have h2 : (1 / Real.cosh u) ^ 2 = -(Real.tanh u ^ 2 - 1) := by
      linear_combination h
    calc
      (1 / Real.cosh u) ^ 4 = ((1 / Real.cosh u) ^ 2) ^ 2 := by ring
      _ = (-(Real.tanh u ^ 2 - 1)) ^ 2 := by rw [h2]
      _ = (Real.tanh u ^ 2 - 1) ^ 2 := by ring
  calc
    (Real.tanh u / Real.cosh u ^ 2) ^ 2 =
        Real.tanh u ^ 2 * (1 / Real.cosh u) ^ 4 := by
      field_simp [Real.cosh_pos u]
    _ = Real.tanh u ^ 2 * (Real.tanh u ^ 2 - 1) ^ 2 := by rw [h4]

lemma singular_at_one (t s : ℝ) :
    s ^ 2 = t * (t - 1) * ((1 : ℝ) * t - 1) ↔ s ^ 2 = t * (t - 1) ^ 2 := by
  constructor <;> intro h <;> linarith

lemma singular_at_zero (t s : ℝ) :
    s ^ 2 = t * (t - 0) * ((0 : ℝ) * t - 1) ↔ s ^ 2 + t ^ 2 = 0 := by
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

lemma sum_sq_zero_iff {t s : ℝ} : s ^ 2 + t ^ 2 = 0 ↔ s = 0 ∧ t = 0 := by
  constructor
  · intro h
    have hs : s ^ 2 = 0 := by nlinarith [sq_nonneg t]
    have ht : t ^ 2 = 0 := by nlinarith [sq_nonneg s]
    exact ⟨sq_eq_zero_iff.mp hs, sq_eq_zero_iff.mp ht⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-! ## Translation by the 2-torsion point `(0, 0)` -/

lemma exchange_preserves {F : Type*} [Field F] {t s g : F} (ht : t ≠ 0)
    (hs : s ^ 2 = t * (t - g) * (g * t - 1)) :
    (-s / t ^ 2) ^ 2 = t⁻¹ * (t⁻¹ - g) * (g * t⁻¹ - 1) := by
  field_simp [ht]
  rw [hs]
  ring

lemma exchange_sin {F : Type*} [Field F] {t g : F} (ht : t ≠ 0) (ht1 : t ^ 2 ≠ 1) :
    (t⁻¹ ^ 2 - 2 * g * t⁻¹ + 1) / (t⁻¹ ^ 2 - 1) =
      -((t ^ 2 - 2 * g * t + 1) / (t ^ 2 - 1)) := by
  field_simp [ht, ht1]
  ring

lemma exchange_cos {F : Type*} [Field F] {t s : F} (ht : t ≠ 0) (ht1 : t ^ 2 ≠ 1) :
    2 * (-s / t ^ 2) / (t⁻¹ ^ 2 - 1) = 2 * s / (t ^ 2 - 1) := by
  field_simp [ht, ht1]
  ring

lemma exchange_twice {F : Type*} [Field F] {t s : F} (ht : t ≠ 0) :
    (t⁻¹)⁻¹ = t ∧ -(-s / t ^ 2) / (t⁻¹) ^ 2 = s := by
  constructor <;> field_simp [ht]

lemma exchange_rapidity (α : ℝ) : (Real.exp α)⁻¹ = Real.exp (-α) :=
  (Real.exp_neg α).symm

section GroupLaw

variable {F : Type*} [Field F] [DecidableEq F]

lemma origin_equation (g : F) : Equation (levelCurve g) 0 0 := by
  rw [equation_iff (W := levelCurve g)]
  simp [levelCurve]

lemma unit_equation (g : F) : Equation (levelCurve g) 1 0 := by
  rw [equation_iff (W := levelCurve g)]
  simp [levelCurve]

lemma square_equation (g : F) : Equation (levelCurve g) (g ^ 2) 0 := by
  rw [equation_iff (W := levelCurve g)]
  simp [levelCurve]
  ring

lemma weierstrass_from_level {g x y : F} (hg : g ≠ 0)
    (hs : (y / g) ^ 2 = (x / g) * (x / g - g) * (g * (x / g) - 1)) :
    Equation (levelCurve g) x y := by
  rw [equation_iff (W := levelCurve g)]
  have h := (level_weierstrass_iff g x y hg).mpr hs
  simpa [levelCurve] using h

lemma addX_by_origin {g x y : F} (hx : x ≠ 0)
    (heq : y ^ 2 = x ^ 3 - (1 + g ^ 2) * x ^ 2 + g ^ 2 * x) :
    addX (W' := levelCurve g) x 0 (slope (W := levelCurve g) x 0 y 0) = g ^ 2 / x := by
  rw [addX, slope_of_X_ne hx]
  simp only [levelCurve]
  field_simp [hx]
  linear_combination x * heq

lemma addY_by_origin {g x y : F} (hx : x ≠ 0)
    (heq : y ^ 2 = x ^ 3 - (1 + g ^ 2) * x ^ 2 + g ^ 2 * x) :
    addY (W' := levelCurve g) x 0 y (slope (W := levelCurve g) x 0 y 0) =
      -(g ^ 2) * y / x ^ 2 := by
  rw [addY, negY, negAddY, addX, slope_of_X_ne hx]
  simp only [levelCurve]
  apply mul_right_cancel₀ (pow_ne_zero 3 hx)
  field_simp [hx]
  linear_combination -(y * x ^ 2) * heq

lemma translate_point {g x y : F} [hE : (levelCurve g).IsElliptic]
    (hxy : Equation (levelCurve g) x y) (hx : x ≠ 0) :
    Point.mk (W' := levelCurve g) hxy + Point.mk (W' := levelCurve g) (origin_equation g) =
      Point.mk (W' := levelCurve g)
        ((equation_iff (W := levelCurve g) (g ^ 2 / x) (-(g ^ 2) * y / x ^ 2)).mpr (by
          have heq := (equation_iff (W := levelCurve g) x y).mp hxy
          simp only [levelCurve] at heq ⊢
          field_simp [hx]
          linear_combination (g ^ 4) * heq)) := by
  rw [Point.mk, Point.mk, Point.mk, Point.add_of_X_ne hx]
  simp only [Point.some.injEq]
  refine ⟨addX_by_origin hx ?_, addY_by_origin hx ?_⟩
  · have heq := (equation_iff (W := levelCurve g) x y).mp hxy
    simp only [levelCurve] at heq
    linear_combination heq
  · have heq := (equation_iff (W := levelCurve g) x y).mp hxy
    simp only [levelCurve] at heq
    linear_combination heq

lemma origin_order_two (g : F) [hE : (levelCurve g).IsElliptic] :
    Point.mk (W' := levelCurve g) (origin_equation g) +
      Point.mk (W' := levelCurve g) (origin_equation g) = 0 := by
  rw [Point.mk]
  exact Point.add_self_of_Y_eq (by simp [negY, levelCurve])

lemma unit_order_two (g : F) [hE : (levelCurve g).IsElliptic] :
    Point.mk (W' := levelCurve g) (unit_equation g) +
      Point.mk (W' := levelCurve g) (unit_equation g) = 0 := by
  rw [Point.mk]
  exact Point.add_self_of_Y_eq (by simp [negY, levelCurve])

lemma square_order_two (g : F) [hE : (levelCurve g).IsElliptic] :
    Point.mk (W' := levelCurve g) (square_equation g) +
      Point.mk (W' := levelCurve g) (square_equation g) = 0 := by
  rw [Point.mk]
  exact Point.add_self_of_Y_eq (by simp [negY, levelCurve])

lemma origin_add_unit (g : F) [hE : (levelCurve g).IsElliptic] :
    Point.mk (W' := levelCurve g) (origin_equation g) +
      Point.mk (W' := levelCurve g) (unit_equation g) =
        Point.mk (W' := levelCurve g) (square_equation g) := by
  rw [Point.mk, Point.mk, Point.mk, Point.add_of_X_ne (by norm_num : (0 : F) ≠ 1)]
  simp only [Point.some.injEq]
  constructor
  · simp only [slope_of_X_ne (by norm_num : (0 : F) ≠ 1), addX, levelCurve]
    ring
  · simp only [slope_of_X_ne (by norm_num : (0 : F) ≠ 1), addY, negY, negAddY, addX,
      levelCurve]
    ring

lemma two_torsion_distinct (g : F) [hE : (levelCurve g).IsElliptic]
    (hg : g ≠ 0) (hg1 : g ^ 2 ≠ 1) :
    Point.mk (W' := levelCurve g) (origin_equation g) ≠ 0 ∧
      Point.mk (W' := levelCurve g) (unit_equation g) ≠ 0 ∧
      Point.mk (W' := levelCurve g) (square_equation g) ≠ 0 ∧
      Point.mk (W' := levelCurve g) (origin_equation g) ≠
        Point.mk (W' := levelCurve g) (unit_equation g) ∧
      Point.mk (W' := levelCurve g) (origin_equation g) ≠
        Point.mk (W' := levelCurve g) (square_equation g) ∧
      Point.mk (W' := levelCurve g) (unit_equation g) ≠
        Point.mk (W' := levelCurve g) (square_equation g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Point.mk]
  · simp [Point.mk]
  · simp [Point.mk]
  · intro h
    simp only [Point.mk, Point.some.injEq] at h
    exact absurd h.1 (by norm_num : (0 : F) ≠ 1)
  · intro h
    simp only [Point.mk, Point.some.injEq] at h
    exact absurd h.1.symm (pow_ne_zero 2 hg)
  · intro h
    simp only [Point.mk, Point.some.injEq] at h
    exact hg1 h.1.symm

/-- The coordinate formula of translation by `(0, 0)`, written in `(t, s)`. -/
lemma translate_branch {g t s : F} (hg : g ≠ 0) (ht : t ≠ 0) :
    g ^ 2 / (g * t) = g * t⁻¹ ∧
      -(g ^ 2) * (g * s) / (g * t) ^ 2 = g * (-s / t ^ 2) := by
  constructor <;> field_simp [hg, ht]

/-- The subgroup of points of order dividing `2` on the level curve `E_g`. -/
def levelTwoTorsion (g : F) [_hE : (levelCurve g).IsElliptic] :
    AddSubgroup (Affine.Point (levelCurve g)) where
  carrier := {P | (2 : ℕ) • P = 0}
  add_mem' := by
    intro P Q hP hQ
    simp only [Set.mem_ofPred_eq] at hP hQ ⊢
    rw [nsmul_add, hP, hQ, add_zero]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, nsmul_zero]
  neg_mem' := by
    intro P hP
    simp only [Set.mem_ofPred_eq] at hP ⊢
    have hsum : (2 : ℕ) • P + (2 : ℕ) • (-P) = 0 := by
      rw [← nsmul_add, add_neg_cancel, nsmul_zero]
    rw [hP, zero_add] at hsum
    exact hsum

/-- The four points `O`, `(0,0)`, `(1,0)`, and `(g², 0)` are exactly the `2`-torsion of `E_g`,
and `(i, j) ↦ i·(0,0) + j·(1,0)` is a group isomorphism
`ℤ/2ℤ × ℤ/2ℤ ≃ E_g[2]`. -/
noncomputable def levelTwoTorsionEquiv (g : F) [hE : (levelCurve g).IsElliptic]
    (hg : g ≠ 0) (hg1 : g ^ 2 ≠ 1) (h2 : (2 : F) ≠ 0) :
    ZMod 2 × ZMod 2 ≃+ levelTwoTorsion g := by
  let A : Affine.Point (levelCurve g) := Point.mk (origin_equation g)
  let B : Affine.Point (levelCurve g) := Point.mk (unit_equation g)
  let C : Affine.Point (levelCurve g) := Point.mk (square_equation g)
  have hA2 : (2 : ℕ) • A = 0 := by
    simpa [A, two_nsmul] using origin_order_two g
  have hB2 : (2 : ℕ) • B = 0 := by
    simpa [B, two_nsmul] using unit_order_two g
  have hAB : A + B = C := by
    simpa [A, B, C] using origin_add_unit g
  rcases two_torsion_distinct g hg hg1 with ⟨hA0, hB0, hC0, hAnB, hAnC, hBnC⟩
  let bit : ZMod 2 → Affine.Point (levelCurve g) → Affine.Point (levelCurve g) :=
    fun i P => i.val • P
  let toFun : ZMod 2 × ZMod 2 → Affine.Point (levelCurve g) :=
    fun p => bit p.1 A + bit p.2 B
  have hbit_add (P : Affine.Point (levelCurve g)) (hP : (2 : ℕ) • P = 0) (i j : ZMod 2) :
      bit (i + j) P = bit i P + bit j P := by
    simp only [bit]
    have hval : (i + j).val = (i.val + j.val) % 2 := ZMod.val_add i j
    have hdiv := Nat.mod_add_div (i.val + j.val) 2
    have hq : ((i.val + j.val) / 2) • ((2 : ℕ) • P) = 0 := by
      rw [hP, nsmul_zero]
    calc
      (i + j).val • P = ((i.val + j.val) % 2) • P := by rw [hval]
      _ = (i.val + j.val) • P := by
        conv_rhs => rw [← hdiv]
        rw [add_nsmul, mul_nsmul, hq, add_zero]
      _ = i.val • P + j.val • P := by rw [add_nsmul]
  have hto_torsion (p : ZMod 2 × ZMod 2) : (2 : ℕ) • toFun p = 0 := by
    simp only [toFun, bit, nsmul_add]
    have hAt : (2 : ℕ) • (p.1.val • A) = 0 := by
      rw [← mul_nsmul, mul_comm, mul_nsmul, hA2, nsmul_zero]
    have hBt : (2 : ℕ) • (p.2.val • B) = 0 := by
      rw [← mul_nsmul, mul_comm, mul_nsmul, hB2, nsmul_zero]
    simp [hAt, hBt]
  have hto_add (p q : ZMod 2 × ZMod 2) : toFun (p + q) = toFun p + toFun q := by
    simp only [toFun, Prod.fst_add, Prod.snd_add]
    rw [hbit_add A hA2 p.1 q.1, hbit_add B hB2 p.2 q.2]
    abel
  have hpoly (x : F) :
      x * (x - 1) * (x - g ^ 2) = x ^ 3 - (1 + g ^ 2) * x ^ 2 + g ^ 2 * x := by
    ring
  let f : ZMod 2 × ZMod 2 →+ Affine.Point (levelCurve g) :=
    { toFun := toFun
      map_zero' := by simp [toFun, bit, zero_nsmul]
      map_add' := hto_add }
  have hmem (p : ZMod 2 × ZMod 2) : f p ∈ levelTwoTorsion g := by
    simp only [levelTwoTorsion, AddSubgroup.mem_mk, Set.mem_ofPred_eq, f]
    exact hto_torsion p
  let fS : ZMod 2 × ZMod 2 →+ levelTwoTorsion g := f.codRestrict (levelTwoTorsion g) hmem
  have hinj : Function.Injective fS := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have hp' : f p = 0 := by
      simpa [fS, AddMonoidHom.codRestrict_apply] using congrArg Subtype.val hp
    have hv (i : ZMod 2) : i.val = 0 ∨ i.val = 1 := by
      have hi := ZMod.val_lt i
      interval_cases i.val <;> simp
    rcases hv p.1 with h1 | h1 <;> rcases hv p.2 with h2 | h2
    · apply Prod.ext
      · apply ZMod.val_injective
        rw [h1, Prod.fst_zero, ZMod.val_zero]
      · apply ZMod.val_injective
        rw [h2, Prod.snd_zero, ZMod.val_zero]
    · have hB : B = 0 := by
        simpa [f, toFun, bit, AddMonoidHom.coe_mk, h1, h2, zero_nsmul, ZMod.val_one,
          one_nsmul] using hp'
      exact absurd hB hB0
    · have hA : A = 0 := by
        simpa [f, toFun, bit, AddMonoidHom.coe_mk, h1, h2, zero_nsmul, ZMod.val_one,
          one_nsmul] using hp'
      exact absurd hA hA0
    · have hC : C = 0 := by
        simpa [f, toFun, bit, AddMonoidHom.coe_mk, h1, h2, ZMod.val_one, one_nsmul, hAB] using hp'
      exact absurd hC hC0
  have hsurj : Function.Surjective fS := by
    intro ⟨P, hP⟩
    have hP' : (2 : ℕ) • P = 0 := by
      simpa [levelTwoTorsion, Set.mem_ofPred_eq] using hP
    cases P with
    | zero =>
        exact ⟨(0, 0), by
          ext
          simp [fS, f, toFun, bit, zero_nsmul]
          rfl⟩
    | some x y hns =>
        have hsum : Point.some x y hns + Point.some x y hns = 0 := by
          simpa [two_nsmul] using hP'
        have hy_neg : y = -y := by
          by_contra hne
          have hyne : y ≠ -y - (levelCurve g).a₁ * x - (levelCurve g).a₃ := by
            intro heq
            apply hne
            simp only [levelCurve] at heq
            linear_combination heq
          rw [Point.add_self_of_Y_ne hyne] at hsum
          exact Point.some_ne_zero _ hsum
        have hy0 : y = 0 := by
          have h2y : (2 : F) * y = 0 := by linear_combination hy_neg
          exact (mul_eq_zero.mp h2y).resolve_left h2
        have heq : Equation (levelCurve g) x y :=
          (equation_iff_nonsingular (W := levelCurve g)).mpr hns
        have hroot : x * (x - 1) * (x - g ^ 2) = 0 := by
          rw [equation_iff (W := levelCurve g)] at heq
          simp only [levelCurve, hy0, zero_mul, mul_zero, add_zero, zero_add] at heq
          linear_combination hpoly x - heq
        rcases mul_eq_zero.mp hroot with hleft | hxg
        · rcases mul_eq_zero.mp hleft with hx0 | hx1
          · refine ⟨(1, 0), ?_⟩
            ext
            simp only [fS, f, toFun, bit, one_nsmul, zero_nsmul, A]
            subst hx0 hy0
            rfl
          · refine ⟨(0, 1), ?_⟩
            ext
            simp only [fS, f, toFun, bit, one_nsmul, zero_nsmul, B]
            have hx1' : x = 1 := sub_eq_zero.mp hx1
            subst hx1' hy0
            rfl
        · have hxsq : x = g ^ 2 := sub_eq_zero.mp hxg
          refine ⟨(1, 1), ?_⟩
          ext
          subst hxsq hy0
          change f (1, 1) = Point.some (g ^ 2) 0 hns
          have hpt : f (1, 1) = C := by
            simp [f, toFun, bit, AddMonoidHom.coe_mk, ZMod.val_one, one_nsmul, hAB]
          rw [hpt]
          simp [C, Point.mk]
  exact AddEquiv.ofBijective fS ⟨hinj, hsurj⟩

end GroupLaw

/-! ## Points over a prime field

The eight counting lemmas below are finite checks on `ZMod p` for `p ≤ 23`.
They use the kernel tactic `decide`, which evaluates the `Finset.filter`
cardinality inside the trusted kernel.
-/

def egAffineCount (n : ℕ) [NeZero n] (g : ZMod n) : ℕ :=
  (Finset.univ.filter fun p : ZMod n × ZMod n =>
    p.2 ^ 2 = p.1 * (p.1 - g) * (g * p.1 - 1)).card

def egCount (n : ℕ) [NeZero n] (g : ZMod n) : ℕ :=
  egAffineCount n g + 1

lemma egCount_p7 : ∀ g : ZMod 7, g ≠ 0 → g ≠ 1 → g ≠ -1 → egCount 7 g = 8 := by
  decide +kernel

lemma egCount_image_p11 :
    (Finset.univ.filter fun g : ZMod 11 => g ≠ 0 ∧ g ≠ 1 ∧ g ≠ -1).image (egCount 11) =
      ({8, 16} : Finset ℕ) := by
  decide +kernel

lemma egCount_image_p19 :
    (Finset.univ.filter fun g : ZMod 19 => g ≠ 0 ∧ g ≠ 1 ∧ g ≠ -1).image (egCount 19) =
      ({16, 24} : Finset ℕ) := by
  decide +kernel

lemma egCount_image_p23 :
    (Finset.univ.filter fun g : ZMod 23 => g ≠ 0 ∧ g ≠ 1 ∧ g ≠ -1).image (egCount 23) =
      ({16, 24, 32} : Finset ℕ) := by
  decide +kernel

lemma egCount_four_p7 : ∀ g : ZMod 7, g ≠ 0 → g ≠ 1 → g ≠ -1 → 4 ∣ egCount 7 g := by
  intro g h0 h1 hm
  rw [egCount_p7 g h0 h1 hm]
  decide

lemma egCount_four_p11 : ∀ g : ZMod 11, g ≠ 0 → g ≠ 1 → g ≠ -1 → 4 ∣ egCount 11 g := by
  intro g h0 h1 hm
  have hmem : egCount 11 g ∈ ({8, 16} : Finset ℕ) := by
    rw [← egCount_image_p11]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h1, hm⟩)
  rcases by simpa using hmem with h | h <;> rw [h] <;> decide

lemma egCount_four_p19 : ∀ g : ZMod 19, g ≠ 0 → g ≠ 1 → g ≠ -1 → 4 ∣ egCount 19 g := by
  intro g h0 h1 hm
  have hmem : egCount 19 g ∈ ({16, 24} : Finset ℕ) := by
    rw [← egCount_image_p19]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h1, hm⟩)
  rcases by simpa using hmem with h | h <;> rw [h] <;> decide

lemma egCount_four_p23 : ∀ g : ZMod 23, g ≠ 0 → g ≠ 1 → g ≠ -1 → 4 ∣ egCount 23 g := by
  intro g h0 h1 hm
  have hmem : egCount 23 g ∈ ({16, 24, 32} : Finset ℕ) := by
    rw [← egCount_image_p23]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h1, hm⟩)
  rcases by simpa using hmem with h | h | h <;> rw [h] <;> decide

lemma sqrt_neg_one_iff (p : ℕ) [Fact p.Prime] :
    IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3 :=
  ZMod.exists_sq_eq_neg_one_iff

lemma hyperbola_card (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    Fintype.card {q : ZMod p × ZMod p // q.1 ^ 2 - q.2 ^ 2 = 1} = p - 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have : p = 2 := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hdiv
    exact hp this
  let e : {q : ZMod p × ZMod p // q.1 ^ 2 - q.2 ^ 2 = 1} ≃ (ZMod p)ˣ :=
    { toFun := fun q =>
        Units.mk0 (q.1.1 - q.1.2) (by
          have hmul : (q.1.1 - q.1.2) * (q.1.1 + q.1.2) = 1 := by
            rw [mul_comm, ← sq_sub_sq]
            exact q.2
          exact left_ne_zero_of_mul_eq_one hmul)
      invFun := fun a =>
        ⟨((a.val + a.val⁻¹) / 2, (a.val⁻¹ - a.val) / 2), by
          field_simp [h2]
          ring⟩
      left_inv := fun q => by
        have hmul : (q.1.1 - q.1.2) * (q.1.1 + q.1.2) = 1 := by
          rw [mul_comm, ← sq_sub_sq]
          exact q.2
        have hinv : (q.1.1 - q.1.2)⁻¹ = q.1.1 + q.1.2 :=
          inv_eq_of_mul_eq_one_right hmul
        ext
        · simp only [Units.val_mk0]
          rw [hinv]
          field_simp [h2]
          ring
        · simp only [Units.val_mk0]
          rw [hinv]
          field_simp [h2]
          ring
      right_inv := fun a => by
        ext
        simp only [Units.val_mk0]
        field_simp [h2]
        ring }
  have hcard : Fintype.card ((ZMod p)ˣ) = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]
  simpa [hcard] using Fintype.card_congr e

lemma circle_card_one_mod_four (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    Fintype.card {q : ZMod p × ZMod p // q.1 ^ 2 + q.2 ^ 2 = 1} = p - 1 := by
  have hsq : IsSquare (-1 : ZMod p) :=
    ZMod.exists_sq_eq_neg_one_iff.mpr (by rw [hp]; decide)
  obtain ⟨i, hi⟩ := hsq
  have hi' : i ^ 2 = -1 := by rw [pow_two]; exact hi.symm
  have hp2 : p ≠ 2 := by omega
  let e : {q : ZMod p × ZMod p // q.1 ^ 2 + q.2 ^ 2 = 1} ≃
      {q : ZMod p × ZMod p // q.1 ^ 2 - q.2 ^ 2 = 1} :=
    { toFun := fun q => ⟨(q.1.1, i * q.1.2), by
        have := q.2
        linear_combination this - q.1.2 ^ 2 * hi'⟩
      invFun := fun q => ⟨(q.1.1, -i * q.1.2), by
        have := q.2
        linear_combination this + q.1.2 ^ 2 * hi'⟩
      left_inv := fun q => by
        ext
        · rfl
        · change -i * (i * q.1.2) = q.1.2
          calc
            -i * (i * q.1.2) = -(i ^ 2) * q.1.2 := by ring
            _ = -(-1) * q.1.2 := by rw [hi']
            _ = q.1.2 := by ring
      right_inv := fun q => by
        ext
        · rfl
        · dsimp
          calc
            i * (-i * q.1.2) = -(i ^ 2) * q.1.2 := by ring
            _ = -(-1) * q.1.2 := by rw [hi']
            _ = q.1.2 := by ring }
  rw [Fintype.card_congr e, hyperbola_card p hp2]

lemma circle_card_three_mod_four (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    Fintype.card {q : ZMod p × ZMod p // q.1 ^ 2 + q.2 ^ 2 = 1} = p + 1 := by
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have : p = 2 := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hdiv
    exact hp2 this
  have hsq : ∀ t : ZMod p, 1 + t ^ 2 ≠ 0 := by
    intro t ht
    have : t ^ 2 = -1 := by linear_combination ht
    have ht2 : -1 = t * t := by rw [← pow_two]; exact this.symm
    exact absurd hp (ZMod.exists_sq_eq_neg_one_iff.mp ⟨t, ht2⟩)
  let stereo : ZMod p → ZMod p × ZMod p :=
    fun t => ((1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2))
  let e : Option (ZMod p) ≃ {q : ZMod p × ZMod p // q.1 ^ 2 + q.2 ^ 2 = 1} :=
    { toFun := fun
        | none => ⟨(-1, 0), by ring⟩
        | some t => ⟨stereo t, by
            simp only [stereo]
            field_simp [hsq t]
            ring⟩
      invFun := fun q =>
        if q.1.1 = -1 then none else some (q.1.2 / (q.1.1 + 1))
      left_inv := by
        intro t
        cases t with
        | none =>
          simp [stereo]
        | some t =>
          have hne : (1 - t ^ 2) / (1 + t ^ 2) ≠ -1 := by
            intro h
            have hden : 1 + t ^ 2 ≠ 0 := hsq t
            field_simp [hden] at h
            have : (2 : ZMod p) = 0 := by linear_combination h
            exact h2 this
          simp only [stereo, hne, ite_false]
          congr 1
          field_simp [hsq t]
          have hsum : 1 - t ^ 2 + (1 + t ^ 2) = 2 := by ring
          rw [hsum]
          field_simp [h2]
      right_inv := by
        intro q
        have hq := q.2
        by_cases hu : q.1.1 = -1
        · have hv : q.1.2 = 0 := by
            rw [hu] at hq
            have hsq0 : q.1.2 ^ 2 = 0 := by linear_combination hq
            have hmul : q.1.2 * q.1.2 = 0 := by rw [← pow_two]; exact hsq0
            exact (mul_eq_zero.mp hmul).elim id id
          simp only [ite_eq_left hu]
          apply Subtype.ext
          ext
          · exact hu.symm
          · exact hv.symm
        · have hden : q.1.1 + 1 ≠ 0 := by
            intro h
            exact hu (by linear_combination h)
          have hv2 : q.1.2 ^ 2 = 1 - q.1.1 ^ 2 := by linear_combination hq
          have ht2 : (q.1.2 / (q.1.1 + 1)) ^ 2 = (1 - q.1.1) / (q.1.1 + 1) := by
            field_simp [hden]
            rw [hv2]
            ring
          have hsub : 1 - (q.1.2 / (q.1.1 + 1)) ^ 2 = 2 * q.1.1 / (q.1.1 + 1) := by
            rw [ht2]
            field_simp [hden]
            ring
          have hadd : 1 + (q.1.2 / (q.1.1 + 1)) ^ 2 = 2 / (q.1.1 + 1) := by
            rw [ht2]
            field_simp [hden]
            ring
          have h1 : (1 - (q.1.2 / (q.1.1 + 1)) ^ 2) /
              (1 + (q.1.2 / (q.1.1 + 1)) ^ 2) = q.1.1 := by
            rw [hsub, hadd]
            field_simp [hden, h2]
          have h2c : 2 * (q.1.2 / (q.1.1 + 1)) /
              (1 + (q.1.2 / (q.1.1 + 1)) ^ 2) = q.1.2 := by
            rw [hadd]
            field_simp [hden, h2]
          simp only [ite_eq_right hu, stereo, h1, h2c] }
  have hcard : Fintype.card (Option (ZMod p)) = p + 1 := by
    simp [Fintype.card_option, ZMod.card]
  exact (Fintype.card_congr e).symm.trans hcard

/-! ## Additional verified structures: real ovals, offset quadrics, Klein-four symmetry,
sharp conjugate-norm bound, quarter-period extrema, full 2-torsion action, and separatrix angles -/

/-- Value of the bridge quartic right-hand side at `t = 1` (`α = 0`). -/
lemma bridge_eval_at_one (k : ℝ) :
    4 * (1 : ℝ) ^ 2 - (1 ^ 2 - 2 * k * 1 + 1) ^ 2 = 4 * k * (2 - k) := by
  ring

/-- For `0 < k < 2`, the bridge quartic is strictly positive at `t = 1` (`α = 0`), yielding a
single connected real oval on the physical sheet `t > 0`. -/
lemma bridge_pos_at_one_of_lt_two {k : ℝ} (hk0 : 0 < k) (hk2 : k < 2) :
    0 < 4 * (1 : ℝ) ^ 2 - (1 ^ 2 - 2 * k * 1 + 1) ^ 2 := by
  rw [bridge_eval_at_one]
  nlinarith

/-- For `k > 2`, the bridge quartic is strictly negative at `t = 1` (`α = 0`), separating the
real locus on `t > 0` into two disjoint boost ovals. -/
lemma bridge_neg_at_one_of_gt_two {k : ℝ} (hk2 : 2 < k) :
    4 * (1 : ℝ) ^ 2 - (1 ^ 2 - 2 * k * 1 + 1) ^ 2 < 0 := by
  rw [bridge_eval_at_one]
  nlinarith

/-- For `k < 0`, the bridge quartic is strictly negative for every `t > 0`, so no real solution
lies on the physical `x = cosh α ≥ 1` sheet. -/
lemma bridge_neg_no_pos_real {k t : ℝ} (hk : k < 0) (ht : 0 < t) :
    4 * t ^ 2 - (t ^ 2 - 2 * k * t + 1) ^ 2 < 0 := by
  have h1 : 2 * t < t ^ 2 - 2 * k * t + 1 := by
    nlinarith [sq_nonneg (t - 1)]
  have h2 : 0 < t ^ 2 - 2 * k * t + 1 + 2 * t := by nlinarith
  nlinarith

/-- At `k = 0`, the bridge quartic collapses to `-(t² - 1)² ≤ 0`, with real solutions only at
`t = ±1`. -/
lemma bridge_zero_real_pts (t : ℝ) :
    4 * t ^ 2 - (t ^ 2 - 2 * 0 * t + 1) ^ 2 = -(t ^ 2 - 1) ^ 2 ∧
      (0 ≤ 4 * t ^ 2 - (t ^ 2 - 2 * 0 * t + 1) ^ 2 ↔ t = 1 ∨ t = -1) := by
  have heq : 4 * t ^ 2 - (t ^ 2 - 2 * 0 * t + 1) ^ 2 = -(t ^ 2 - 1) ^ 2 := by ring
  refine ⟨heq, ?_⟩
  rw [heq]
  constructor
  · intro h
    have h0 : (t ^ 2 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (t ^ 2 - 1)]
    exact sq_eq_one_iff.mp (sub_eq_zero.mp (sq_eq_zero_iff.mp h0))
  · rintro (rfl | rfl) <;> norm_num

/-- Transverse offset `a ≠ 0` between a hyperboloid `t² - x² - y² = 1` and a sphere
`t² + (x - a)² + y² = R²` eliminates `x` into a degree-4 curve in `t`. -/
lemma offsetQuadrics_eliminate {t x y R a : ℝ} (ha : a ≠ 0)
    (hH : t ^ 2 - x ^ 2 - y ^ 2 = 1) (hS : t ^ 2 + (x - a) ^ 2 + y ^ 2 = R ^ 2) :
    x = (2 * t ^ 2 + a ^ 2 - R ^ 2 - 1) / (2 * a) ∧
      (2 * a * y) ^ 2 = 4 * a ^ 2 * (t ^ 2 - 1) - (2 * t ^ 2 + a ^ 2 - R ^ 2 - 1) ^ 2 := by
  have hxlin : 2 * a * x = 2 * t ^ 2 + a ^ 2 - R ^ 2 - 1 := by
    linear_combination -(hH + hS)
  have hx : x = (2 * t ^ 2 + a ^ 2 - R ^ 2 - 1) / (2 * a) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero ha)]
    linarith
  refine ⟨hx, ?_⟩
  have hy : y ^ 2 = t ^ 2 - 1 - x ^ 2 := by linear_combination -hH
  calc
    (2 * a * y) ^ 2 = 4 * a ^ 2 * y ^ 2 := by ring
    _ = 4 * a ^ 2 * (t ^ 2 - 1) - (2 * a * x) ^ 2 := by rw [hy]; ring
    _ = 4 * a ^ 2 * (t ^ 2 - 1) - (2 * t ^ 2 + a ^ 2 - R ^ 2 - 1) ^ 2 := by rw [hxlin]

/-- The `c₄` invariant of `levelCurve g`. -/
lemma levelCurve_c4 (g : R) : (levelCurve g).c₄ = 16 * (g ^ 4 - g ^ 2 + 1) := by
  simp only [levelCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

/-- Exact `j`-invariant of `levelCurve g`: `j(E_g) = 256 (g⁴ - g² + 1)³ / (g⁴ (g² - 1)²)`. -/
lemma levelCurve_j {F : Type*} [Field F] (g : F) [hE : (levelCurve g).IsElliptic] :
    (levelCurve g).j = 256 * (g ^ 4 - g ^ 2 + 1) ^ 3 / (g ^ 4 * (g ^ 2 - 1) ^ 2) := by
  have hΔ : (levelCurve g).Δ ≠ 0 := by
    have hu := (WeierstrassCurve.isElliptic_iff (W := levelCurve g)).mp hE
    exact isUnit_iff_ne_zero.mp hu
  rw [levelCurve_Δ] at hΔ
  have h16 : (16 : F) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hΔ)
  have hden : g ^ 4 * (g ^ 2 - 1) ^ 2 ≠ 0 := by
    have hg4 : g ^ 4 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hΔ)
    have hgsq : (g ^ 2 - 1) ^ 2 ≠ 0 := right_ne_zero_of_mul hΔ
    exact mul_ne_zero hg4 hgsq
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ',
    levelCurve_Δ, levelCurve_c4]
  field_simp [h16, hden]
  ring

/-- Field isomorphism `E_g ≅ E_{1/g}` via `(t, s) ↦ (t, s / g)`. -/
lemma level_iso_inv {F : Type*} [Field F] {g t s : F} (hg : g ≠ 0) :
    s ^ 2 = t * (t - g) * (g * t - 1) ↔ (s / g) ^ 2 = t * (t - g⁻¹) * (g⁻¹ * t - 1) := by
  field_simp [hg]

/-- Field isomorphism `E_g ≅ E_{-g}` via `(t, s) ↦ (-t, s)`. -/
lemma level_iso_neg (g t s : R) :
    s ^ 2 = t * (t - g) * (g * t - 1) ↔ s ^ 2 = (-t) * (-t - -g) * (-g * -t - 1) := by
  have hr : (-t) * (-t - -g) * (-g * -t - 1) = t * (t - g) * (g * t - 1) := by ring
  rw [hr]

/-- Exact finite-field point-count invariance under `g ↦ g⁻¹`. -/
lemma egCount_inv (p : ℕ) [Fact p.Prime] (g : ZMod p) (hg : g ≠ 0) :
    egCount p g⁻¹ = egCount p g := by
  unfold egCount egAffineCount
  congr 1
  let e : ZMod p × ZMod p ≃ ZMod p × ZMod p :=
    { toFun := fun q => (q.1, q.2 * g)
      invFun := fun q => (q.1, q.2 / g)
      left_inv := fun q => by ext <;> simp [mul_div_cancel_right₀ _ hg]
      right_inv := fun q => by ext <;> simp [div_mul_cancel₀ _ hg] }
  refine Finset.card_bij (fun q _ => e q) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact (level_iso_inv hg).mpr (by simpa [e, mul_div_cancel_right₀ _ hg] using hq)
  · intro q₁ _ q₂ _ h
    exact e.injective h
  · intro q hq
    refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact (level_iso_inv hg).mp hq

/-- Exact finite-field point-count invariance under `g ↦ -g`. -/
lemma egCount_neg (p : ℕ) [Fact p.Prime] (g : ZMod p) :
    egCount p (-g) = egCount p g := by
  unfold egCount egAffineCount
  congr 1
  let e : ZMod p × ZMod p ≃ ZMod p × ZMod p :=
    { toFun := fun q => (-q.1, q.2)
      invFun := fun q => (-q.1, q.2)
      left_inv := fun q => by ext <;> simp
      right_inv := fun q => by ext <;> simp }
  refine Finset.card_bij (fun q _ => e q) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    simpa [e] using (level_iso_neg g (-q.1) q.2).mpr (by simpa using hq)
  · intro q₁ _ q₂ _ h
    exact e.injective h
  · intro q hq
    refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    simpa [e] using (level_iso_neg g q.1 q.2).mp hq

/-- At the singular boundary `g = 1`, the contour `γ_eff(α, θ) = 1` splits into the rest line
`α = 0` and the separatrix branch `sin θ = tanh(α / 2)`. -/
lemma gammaEff_eq_one_iff (α θ : ℝ) :
    gammaEff α θ = 1 ↔ α = 0 ∨ Real.sin θ = Real.tanh (α / 2) := by
  have hcosh : Real.cosh α - 1 = 2 * Real.sinh (α / 2) ^ 2 := by
    have hc := Real.cosh_add (α / 2) (α / 2)
    have hsq := Real.cosh_sq_sub_sinh_sq (α / 2)
    rw [show α / 2 + α / 2 = α by ring] at hc
    nlinarith
  have hsinh : Real.sinh α = 2 * Real.sinh (α / 2) * Real.cosh (α / 2) := by
    have hs := Real.sinh_add (α / 2) (α / 2)
    rw [show α / 2 + α / 2 = α by ring] at hs
    linarith
  have hfac : gammaEff α θ - 1 =
      2 * Real.sinh (α / 2) * (Real.sinh (α / 2) - Real.cosh (α / 2) * Real.sin θ) := by
    unfold gammaEff
    linear_combination hcosh - Real.sin θ * hsinh
  have hch : Real.cosh (α / 2) ≠ 0 := (Real.cosh_pos (α / 2)).ne'
  rw [← sub_eq_zero, hfac, mul_eq_zero, mul_eq_zero, or_iff_right (two_ne_zero)]
  constructor
  · rintro (hsh | hbr)
    · left
      have h0 : α / 2 = 0 := (sinh_eq_zero_iff (α / 2)).mp hsh
      linarith
    · right
      rw [Real.tanh_eq_sinh_div_cosh, eq_div_iff hch]
      linarith
  · rintro (rfl | hth)
    · left; simp
    · right
      rw [Real.tanh_eq_sinh_div_cosh, eq_div_iff hch] at hth
      linarith

/-- Exact algebraic sum-of-squares identity behind the sharp bound `|cos θ| ≤ g`. -/
lemma cos_sq_sos_identity (t g : ℝ) :
    g ^ 2 * (t ^ 2 - 1) ^ 2 - 4 * t * (t - g) * (g * t - 1) = (g * t ^ 2 - 2 * t + g) ^ 2 := by
  ring

/-- Universal sharp conjugate-norm bound `|cos θ| ≤ γ_eff(α, θ)` for every `(α, θ) ∈ ℝ²`,
strictly nontrivial (`|cos θ| ≤ g < 1`) throughout the time-contraction regime `0 < g < 1`. -/
lemma abs_cos_le_gammaEff (α θ : ℝ) : |Real.cos θ| ≤ gammaEff α θ := by
  have hsq : gammaEff α θ ^ 2 - Real.cos θ ^ 2 = (2 * scalarPart α θ * bivectorCoeff α θ) ^ 2 := by
    rw [gammaEff_eq_time, ← conjugate_norm α θ]
    linear_combination image_square_factor (scalarPart α θ) (bivectorCoeff α θ)
  have hge : Real.cos θ ^ 2 ≤ gammaEff α θ ^ 2 := by
    nlinarith [sq_nonneg (2 * scalarPart α θ * bivectorCoeff α θ)]
  have hpos : 0 ≤ gammaEff α θ := (gammaEff_pos α θ).le
  rw [← sq_abs (Real.cos θ)] at hge
  exact (sq_le_sq₀ (abs_nonneg _) hpos).mp hge

/-- Exact quarter-period point `t = g / (1 + √(1 - g²))` (`u = K/2, 3K/2`) in the time-contraction
regime `0 < g < 1`: `cosh α = 1/g`, `sin θ = -√(1 - g²)`, and `cos² θ = g²` (attaining the sharp
bound `|cos θ| = g` with vanishing spatial component `g t² - 2 t + g = 0`). -/
lemma quarter_point_lt (g : ℝ) (hg0 : 0 < g) (hg1 : g < 1) :
    let kp := Real.sqrt (1 - g ^ 2)
    let t := g / (1 + kp)
    0 < t ∧ t < g ∧ t < 1 ∧
      g * t ^ 2 - 2 * t + g = 0 ∧
      (t + t⁻¹) / 2 = g⁻¹ ∧
      (t ^ 2 - 2 * g * t + 1) / (t ^ 2 - 1) = -kp ∧
      4 * t * (t - g) * (g * t - 1) / (t ^ 2 - 1) ^ 2 = g ^ 2 := by
  intro kp t
  have hnn : 0 < 1 - g ^ 2 := by nlinarith
  have hkp_pos : 0 < kp := Real.sqrt_pos.mpr hnn
  have hkp_sq : kp ^ 2 = 1 - g ^ 2 := Real.sq_sqrt hnn.le
  have hden_pos : 0 < 1 + kp := by linarith
  have hden_ne : 1 + kp ≠ 0 := hden_pos.ne'
  have ht_pos : 0 < t := div_pos hg0 hden_pos
  have ht_lt_g : t < g := by
    rw [div_lt_iff₀ hden_pos]
    nlinarith
  have ht_lt_1 : t < 1 := lt_trans ht_lt_g hg1
  have ht2_ne : t ^ 2 - 1 ≠ 0 := by nlinarith
  have hquad : g * t ^ 2 - 2 * t + g = 0 := by
    change g * (g / (1 + kp)) ^ 2 - 2 * (g / (1 + kp)) + g = 0
    field_simp [hden_ne]
    nlinarith [hkp_sq]
  have htinv : t⁻¹ = (1 + kp) / g := by
    change (g / (1 + kp))⁻¹ = (1 + kp) / g
    rw [inv_div]
  have hcosh : (t + t⁻¹) / 2 = g⁻¹ := by
    rw [htinv]
    change (g / (1 + kp) + (1 + kp) / g) / 2 = g⁻¹
    field_simp [hg0.ne', hden_ne]
    nlinarith [hkp_sq]
  have hsin : (t ^ 2 - 2 * g * t + 1) / (t ^ 2 - 1) = -kp := by
    rw [div_eq_iff ht2_ne]
    have htsq : t ^ 2 = (1 - kp) / (1 + kp) := by
      change (g / (1 + kp)) ^ 2 = (1 - kp) / (1 + kp)
      field_simp [hden_ne]
      nlinarith [hkp_sq]
    change t ^ 2 - 2 * g * t + 1 = -kp * (t ^ 2 - 1)
    rw [htsq]
    change (1 - kp) / (1 + kp) - 2 * g * (g / (1 + kp)) + 1 = -kp * ((1 - kp) / (1 + kp) - 1)
    field_simp [hden_ne]
    nlinarith [hkp_sq]
  have hcos : 4 * t * (t - g) * (g * t - 1) / (t ^ 2 - 1) ^ 2 = g ^ 2 := by
    rw [div_eq_iff (pow_ne_zero 2 ht2_ne)]
    have hsos := cos_sq_sos_identity t g
    rw [hquad] at hsos
    linarith
  exact ⟨ht_pos, ht_lt_g, ht_lt_1, hquad, hcosh, hsin, hcos⟩

/-- Exact dual-angle separatrix identities at the special-relativistic limit `g = 1`:
for `t = tanh² u` and `s = tanh u / cosh² u` (for every `u ∈ ℝ`),
`sin θ = -sech(2u)` and `cos θ = -tanh(2u)`. -/
lemma separatrix_dual_angles (u : ℝ) :
    let t := Real.tanh u ^ 2
    let s := Real.tanh u / Real.cosh u ^ 2
    t ^ 2 - 1 ≠ 0 ∧
      (t ^ 2 - 2 * t + 1) / (t ^ 2 - 1) = -(1 / Real.cosh (2 * u)) ∧
      2 * s / (t ^ 2 - 1) = -Real.tanh (2 * u) := by
  intro t s
  have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hc2 : Real.cosh (2 * u) ≠ 0 := (Real.cosh_pos (2 * u)).ne'
  have hcs := Real.cosh_sq_sub_sinh_sq u
  have hcosh2 : Real.cosh (2 * u) = Real.cosh u ^ 2 + Real.sinh u ^ 2 := by
    have h := Real.cosh_add u u
    rw [show u + u = 2 * u by ring] at h
    nlinarith
  have hsinh2 : Real.sinh (2 * u) = 2 * Real.sinh u * Real.cosh u := by
    have h := Real.sinh_add u u
    rw [show u + u = 2 * u by ring] at h
    linarith
  have ht_lt : t < 1 := by
    have hsech := sech_sq_eq u
    have hpos : 0 < (1 / Real.cosh u) ^ 2 := by positivity
    linarith
  have ht_nonneg : 0 ≤ t := sq_nonneg _
  have ht2_ne : t ^ 2 - 1 ≠ 0 := by nlinarith
  have ht_sub : t - 1 = -(1 / Real.cosh u ^ 2) := by
    have hsech := sech_sq_eq u
    change Real.tanh u ^ 2 - 1 = -(1 / Real.cosh u ^ 2)
    field_simp [hc] at hsech ⊢
    linarith
  have ht_add : t + 1 = Real.cosh (2 * u) / Real.cosh u ^ 2 := by
    change Real.tanh u ^ 2 + 1 = Real.cosh (2 * u) / Real.cosh u ^ 2
    rw [Real.tanh_eq_sinh_div_cosh, hcosh2]
    field_simp [hc]
    ring
  have hden : t ^ 2 - 1 = -(Real.cosh (2 * u) / Real.cosh u ^ 4) := by
    calc
      t ^ 2 - 1 = (t - 1) * (t + 1) := by ring
      _ = -(1 / Real.cosh u ^ 2) * (Real.cosh (2 * u) / Real.cosh u ^ 2) := by
        rw [ht_sub, ht_add]
      _ = -(Real.cosh (2 * u) / Real.cosh u ^ 4) := by ring
  refine ⟨ht2_ne, ?_, ?_⟩
  · have hnum : t ^ 2 - 2 * t + 1 = 1 / Real.cosh u ^ 4 := by
      calc
        t ^ 2 - 2 * t + 1 = (t - 1) ^ 2 := by ring
        _ = (-(1 / Real.cosh u ^ 2)) ^ 2 := by rw [ht_sub]
        _ = 1 / Real.cosh u ^ 4 := by ring
    rw [hnum, hden]
    field_simp [hc, hc2]
  · rw [hden, Real.tanh_eq_sinh_div_cosh, hsinh2]
    change 2 * (Real.tanh u / Real.cosh u ^ 2) / -(Real.cosh (2 * u) / Real.cosh u ^ 4) =
      -(2 * Real.sinh u * Real.cosh u / Real.cosh (2 * u))
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hc, hc2]

section AdditionalTwoTorsion

variable {F : Type*} [Field F] [DecidableEq F]

/-- Group-law translation by `(1, 0)` (corresponding to `(g⁻¹, 0)` in `(t, s)` coordinates):
`P + (1, 0) = ((x - g²) / (x - 1), -(1 - g²) y / (x - 1)²)`. -/
lemma translate_unit_point {g x y : F} [hE : (levelCurve g).IsElliptic]
    (hxy : Equation (levelCurve g) x y) (hx1 : x ≠ 1) :
    Point.mk (W' := levelCurve g) hxy + Point.mk (W' := levelCurve g) (unit_equation g) =
      Point.mk (W' := levelCurve g)
        ((equation_iff (W := levelCurve g) ((x - g ^ 2) / (x - 1))
            (-((1 - g ^ 2) * y) / (x - 1) ^ 2)).mpr (by
          have heq := (equation_iff (W := levelCurve g) x y).mp hxy
          simp only [levelCurve] at heq ⊢
          have hxm1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
          field_simp [hxm1]
          linear_combination (1 - g ^ 2) ^ 2 * heq)) := by
  have hxm1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have heq := (equation_iff (W := levelCurve g) x y).mp hxy
  simp only [levelCurve] at heq
  rw [Point.mk, Point.mk, Point.mk, Point.add_of_X_ne hx1]
  simp only [Point.some.injEq]
  constructor
  · rw [addX, slope_of_X_ne hx1]
    simp only [levelCurve]
    field_simp [hxm1]
    linear_combination heq
  · rw [addY, negY, negAddY, addX, slope_of_X_ne hx1]
    simp only [levelCurve]
    field_simp [hxm1]
    linear_combination -y * heq

/-- Coordinate formula of `P + (g⁻¹, 0)` in `(t, s)` coordinates: `t ↦ (g - t) / (1 - g t)`. -/
lemma translate_unit_branch {g t s : F} (hg : g ≠ 0) (hgt : g * t ≠ 1) :
    (g * t - g ^ 2) / (g * t - 1) = g * ((g - t) / (1 - g * t)) ∧
      -((1 - g ^ 2) * (g * s)) / (g * t - 1) ^ 2 =
        g * (-(1 - g ^ 2) * s / (1 - g * t) ^ 2) := by
  have h1 : g * t - 1 ≠ 0 := sub_ne_zero.mpr hgt
  have h2 : 1 - g * t ≠ 0 := sub_ne_zero.mpr hgt.symm
  constructor <;> field_simp [hg, h1, h2] <;> ring

/-- Group-law translation by `(g², 0)` (corresponding to `(g, 0)` in `(t, s)` coordinates):
`P + (g², 0) = (g² (x - 1) / (x - g²), -g² (g² - 1) y / (x - g²)²)`. -/
lemma translate_square_point {g x y : F} [hE : (levelCurve g).IsElliptic]
    (hxy : Equation (levelCurve g) x y) (hxg : x ≠ g ^ 2) :
    Point.mk (W' := levelCurve g) hxy + Point.mk (W' := levelCurve g) (square_equation g) =
      Point.mk (W' := levelCurve g)
        ((equation_iff (W := levelCurve g) (g ^ 2 * (x - 1) / (x - g ^ 2))
            (-(g ^ 2 * (g ^ 2 - 1) * y) / (x - g ^ 2) ^ 2)).mpr (by
          have heq := (equation_iff (W := levelCurve g) x y).mp hxy
          simp only [levelCurve] at heq ⊢
          have hxmg : x - g ^ 2 ≠ 0 := sub_ne_zero.mpr hxg
          field_simp [hxmg]
          linear_combination g ^ 4 * (g ^ 2 - 1) ^ 2 * heq)) := by
  have hxmg : x - g ^ 2 ≠ 0 := sub_ne_zero.mpr hxg
  have heq := (equation_iff (W := levelCurve g) x y).mp hxy
  simp only [levelCurve] at heq
  rw [Point.mk, Point.mk, Point.mk, Point.add_of_X_ne hxg]
  simp only [Point.some.injEq]
  constructor
  · rw [addX, slope_of_X_ne hxg]
    simp only [levelCurve]
    field_simp [hxmg]
    linear_combination heq
  · rw [addY, negY, negAddY, addX, slope_of_X_ne hxg]
    simp only [levelCurve]
    field_simp [hxmg]
    linear_combination -y * heq

/-- Coordinate formula of `P + (g, 0)` in `(t, s)` coordinates: `t ↦ (1 - g t) / (g - t)`. -/
lemma translate_square_branch {g t s : F} (hg : g ≠ 0) (htg : t ≠ g) :
    g ^ 2 * (g * t - 1) / (g * t - g ^ 2) = g * ((1 - g * t) / (g - t)) ∧
      -(g ^ 2 * (g ^ 2 - 1) * (g * s)) / (g * t - g ^ 2) ^ 2 =
        g * (-(g ^ 2 - 1) * s / (g - t) ^ 2) := by
  have h1 : g * t - g ^ 2 ≠ 0 := by
    intro h
    have : g * (t - g) = 0 := by linear_combination h
    exact sub_ne_zero.mpr htg ((mul_eq_zero.mp this).resolve_left hg)
  have h2 : g - t ≠ 0 := sub_ne_zero.mpr htg.symm
  constructor <;> field_simp [hg, h1, h2] <;> ring

end AdditionalTwoTorsion

end DoubleSpacetimeTheory
