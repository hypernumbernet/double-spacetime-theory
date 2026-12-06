import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Angular dipole selection from the hydrogen ground seat

The angular integral is the surface integral on the unit sphere. A monomial with
an odd exponent integrates to zero, so a coordinate times every homogeneous
monomial of even degree integrates to zero. The coordinate squares integrate to
`4π/3`. The fourth powers integrate to `4π/5`, and the products of two distinct
squared coordinates integrate to `4π/15`. For a homogeneous cubic, those three
moments are the ones that survive against a coordinate, and the linear relation
expressing a vanishing Laplacian makes each of the three combinations zero.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Real intervalIntegral MeasureTheory Finset

namespace DoubleSpacetimeTheory

noncomputable def phiIntegrand (a b : ℕ) : ℝ → ℝ :=
  fun φ => (cos φ) ^ a * (sin φ) ^ b

noncomputable def thetaIntegrand (p c : ℕ) : ℝ → ℝ :=
  fun θ => (sin θ) ^ p * (cos θ) ^ c

noncomputable def phiPow (a b : ℕ) : ℝ :=
  ∫ φ in (0 : ℝ)..(2 * π), phiIntegrand a b φ

noncomputable def thetaPow (p c : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..π, thetaIntegrand p c θ

/-- Separated angular integral of the monomial `x^a y^b z^c`. -/
noncomputable def monomialAng (a b c : ℕ) : ℝ :=
  phiPow a b * thetaPow (a + b + 1) c

/-- Surface integral of a directional function on the unit sphere. -/
noncomputable def sphereIntegral (F : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..π,
    ∫ φ in (0 : ℝ)..(2 * π),
      F (sin θ * cos φ) (sin θ * sin φ) (cos θ) * sin θ

private lemma phiIntegrand_cont (a b : ℕ) : Continuous (phiIntegrand a b) :=
  (continuous_cos.pow a).mul (continuous_sin.pow b)

private lemma thetaIntegrand_cont (p c : ℕ) : Continuous (thetaIntegrand p c) :=
  (continuous_sin.pow p).mul (continuous_cos.pow c)

private lemma phiIntegrand_neg {a b : ℕ} (hb : Odd b) (φ : ℝ) :
    phiIntegrand a b (-φ) = -phiIntegrand a b φ := by
  unfold phiIntegrand
  rw [cos_neg, sin_neg, hb.neg_pow]
  ring

private lemma phiIntegrand_periodic (a b : ℕ) (φ : ℝ) :
    phiIntegrand a b (φ + 2 * π) = phiIntegrand a b φ := by
  unfold phiIntegrand
  rw [cos_add_two_pi, sin_add_two_pi]

private lemma phiIntegrand_shift_pi {a b : ℕ} (hab : Odd (a + b)) (φ : ℝ) :
    phiIntegrand a b (φ + π) = -phiIntegrand a b φ := by
  unfold phiIntegrand
  rw [cos_add_pi, sin_add_pi]
  rcases Nat.even_or_odd a with ha | ha
  · rcases Nat.even_or_odd b with hb | hb
    · have hsum : Even (a + b) := Nat.even_add.mpr (iff_of_true ha hb)
      exact absurd hab (Nat.not_odd_iff_even.mpr hsum)
    · rw [ha.neg_pow, hb.neg_pow]
      ring
  · rcases Nat.even_or_odd b with hb | hb
    · rw [ha.neg_pow, hb.neg_pow]
      ring
    · have hsum : Even (a + b) := ha.add_odd hb
      exact absurd hab (Nat.not_odd_iff_even.mpr hsum)

private lemma twice_zero {x : ℝ} (h : x = -x) : x = 0 := by
  linarith

private lemma phiPow_from_negative (a b : ℕ) :
    (∫ φ in (-(2 * π))..0, phiIntegrand a b φ) = phiPow a b := by
  have hshift :
      (∫ φ in (-(2 * π))..0, phiIntegrand a b (φ + 2 * π)) =
        ∫ φ in (-(2 * π) + 2 * π)..(0 + 2 * π), phiIntegrand a b φ :=
    integral_comp_add_right (a := -(2 * π)) (b := 0) (f := phiIntegrand a b) (2 * π)
  simp only [neg_add_cancel, zero_add] at hshift
  have hsame :
      (∫ φ in (-(2 * π))..0, phiIntegrand a b φ) =
        ∫ φ in (-(2 * π))..0, phiIntegrand a b (φ + 2 * π) := by
    refine integral_congr ?_
    intro φ _
    exact (phiIntegrand_periodic a b φ).symm
  unfold phiPow
  rw [hsame, hshift]

private lemma phiPow_odd_b {a b : ℕ} (hb : Odd b) : phiPow a b = 0 := by
  have hflip :
      (∫ φ in (0 : ℝ)..(2 * π), phiIntegrand a b (-φ)) =
        ∫ φ in (-(2 * π))..(-(0 : ℝ)), phiIntegrand a b φ :=
    integral_comp_neg (a := (0 : ℝ)) (b := 2 * π) (f := phiIntegrand a b)
  simp only [neg_zero] at hflip
  have hsign :
      (∫ φ in (0 : ℝ)..(2 * π), phiIntegrand a b (-φ)) = -phiPow a b := by
    have heq : (fun φ => phiIntegrand a b (-φ)) = fun φ => -phiIntegrand a b φ := by
      ext φ
      exact phiIntegrand_neg hb φ
    rw [heq, intervalIntegral.integral_neg]
    rfl
  have hfrom := phiPow_from_negative a b
  exact twice_zero (hfrom.symm.trans (hflip.symm.trans hsign))

private lemma phiPow_odd_sum {a b : ℕ} (hab : Odd (a + b)) : phiPow a b = 0 := by
  set f := phiIntegrand a b
  have hper : Function.Periodic f (2 * π) := fun φ => phiIntegrand_periodic a b φ
  have hfull : (∫ φ in π..(π + 2 * π), f φ) = phiPow a b := by
    simpa [phiPow, zero_add] using hper.intervalIntegral_add_eq π 0
  have hshift : (∫ φ in (0 : ℝ)..(2 * π), f (φ + π)) =
      ∫ φ in (0 + π)..(2 * π + π), f φ :=
    integral_comp_add_right (a := (0 : ℝ)) (b := 2 * π) (f := f) π
  simp only [zero_add] at hshift
  have hbounds : (2 : ℝ) * π + π = π + 2 * π := by ring
  rw [hbounds] at hshift
  have hsign : (∫ φ in (0 : ℝ)..(2 * π), f (φ + π)) = -phiPow a b := by
    have heq : (fun φ => f (φ + π)) = fun φ => -f φ := by
      ext φ
      exact phiIntegrand_shift_pi hab φ
    rw [heq, intervalIntegral.integral_neg]
    rfl
  exact twice_zero ((hshift.trans hfull).symm.trans hsign)

private lemma thetaIntegrand_reflect {p c : ℕ} (hc : Odd c) (θ : ℝ) :
    thetaIntegrand p c (π - θ) = -thetaIntegrand p c θ := by
  unfold thetaIntegrand
  rw [sin_pi_sub, cos_pi_sub, hc.neg_pow]
  ring

private lemma thetaPow_odd_c {p c : ℕ} (hc : Odd c) : thetaPow p c = 0 := by
  have hsub : (∫ θ in (0 : ℝ)..π, thetaIntegrand p c (π - θ)) = thetaPow p c := by
    unfold thetaPow
    simp [sub_self, sub_zero]
  have hsign : (∫ θ in (0 : ℝ)..π, thetaIntegrand p c (π - θ)) = -thetaPow p c := by
    have heq : (fun θ => thetaIntegrand p c (π - θ)) =
        fun θ => -thetaIntegrand p c θ := by
      ext θ
      exact thetaIntegrand_reflect hc θ
    rw [heq, intervalIntegral.integral_neg]
    rfl
  exact twice_zero (hsub.symm.trans hsign)

private lemma odd_sum_has_odd_factor {a b c : ℕ} (h : Odd (a + b + c)) :
    Odd a ∨ Odd b ∨ Odd c := by
  by_contra hn
  rw [not_or, not_or] at hn
  have ha : Even a := Nat.not_odd_iff_even.mp hn.1
  have hb : Even b := Nat.not_odd_iff_even.mp hn.2.1
  have hc : Even c := Nat.not_odd_iff_even.mp hn.2.2
  have he : Even (a + b + c) := by
    have hab : Even (a + b) := Nat.even_add.mpr (iff_of_true ha hb)
    exact Nat.even_add.mpr (iff_of_true hab hc)
  exact Nat.not_odd_iff_even.mpr he h

private lemma monomialAng_odd_exp {a b c : ℕ} (h : Odd a ∨ Odd b ∨ Odd c) :
    monomialAng a b c = 0 := by
  rcases h with ha | hb | hc
  · by_cases hb : Odd b
    · unfold monomialAng
      rw [phiPow_odd_b hb, zero_mul]
    · have hab : Odd (a + b) := Odd.add_even ha (Nat.not_odd_iff_even.mp hb)
      unfold monomialAng
      rw [phiPow_odd_sum hab, zero_mul]
  · unfold monomialAng
    rw [phiPow_odd_b hb, zero_mul]
  · unfold monomialAng
    rw [thetaPow_odd_c hc, mul_zero]

theorem monomialAng_odd_degree {a b c : ℕ} (h : Odd (a + b + c)) :
    monomialAng a b c = 0 :=
  monomialAng_odd_exp (odd_sum_has_odd_factor h)

private lemma sphereMonomial_sep {a b c : ℕ} (θ φ : ℝ) :
    (sin θ * cos φ) ^ a * (sin θ * sin φ) ^ b * (cos θ) ^ c * sin θ =
      ((sin θ) ^ (a + b + 1) * (cos θ) ^ c) * phiIntegrand a b φ := by
  unfold phiIntegrand
  have hsin : (sin θ) ^ a * (sin θ) ^ b * sin θ = (sin θ) ^ (a + b + 1) := by
    rw [← pow_add]
    rw [pow_succ]
  calc
    (sin θ * cos φ) ^ a * (sin θ * sin φ) ^ b * (cos θ) ^ c * sin θ
        = ((sin θ) ^ a * (cos φ) ^ a) * ((sin θ) ^ b * (sin φ) ^ b) *
            (cos θ) ^ c * sin θ := by rw [mul_pow, mul_pow]
    _ = ((sin θ) ^ a * (sin θ) ^ b * sin θ) *
          ((cos φ) ^ a * (sin φ) ^ b) * (cos θ) ^ c := by ring
    _ = (sin θ) ^ (a + b + 1) * ((cos φ) ^ a * (sin φ) ^ b) * (cos θ) ^ c := by rw [hsin]
    _ = ((sin θ) ^ (a + b + 1) * (cos θ) ^ c) * ((cos φ) ^ a * (sin φ) ^ b) := by ring

private lemma ang_iter_eq (a b c : ℕ) :
    (∫ θ in (0 : ℝ)..π,
        ∫ φ in (0 : ℝ)..(2 * π),
          (sin θ * cos φ) ^ a * (sin θ * sin φ) ^ b * (cos θ) ^ c * sin θ) =
      monomialAng a b c := by
  have hinner : ∀ θ,
      (∫ φ in (0 : ℝ)..(2 * π),
          ((sin θ) ^ (a + b + 1) * (cos θ) ^ c) * phiIntegrand a b φ) =
        ((sin θ) ^ (a + b + 1) * (cos θ) ^ c) * phiPow a b := by
    intro θ
    simp [phiPow]
  have hpoint : ∀ θ φ,
      (sin θ * cos φ) ^ a * (sin θ * sin φ) ^ b * (cos θ) ^ c * sin θ =
        ((sin θ) ^ (a + b + 1) * (cos θ) ^ c) * phiIntegrand a b φ :=
    fun θ φ => sphereMonomial_sep θ φ
  simp_rw [hpoint, hinner]
  unfold monomialAng thetaPow thetaIntegrand
  rw [intervalIntegral.integral_mul_const, mul_comm]

theorem sphereIntegral_monomial (a b c : ℕ) :
    sphereIntegral (fun x y z => x ^ a * y ^ b * z ^ c) = monomialAng a b c := by
  simpa [sphereIntegral] using ang_iter_eq a b c

theorem sphereIntegral_odd_monomial {a b c : ℕ} (h : Odd (a + b + c)) :
    sphereIntegral (fun x y z => x ^ a * y ^ b * z ^ c) = 0 := by
  rw [sphereIntegral_monomial, monomialAng_odd_degree h]

/-- A monomial with an odd exponent has vanishing angular integral. -/
theorem sphereIntegral_odd_exp {a b c : ℕ} (h : Odd a ∨ Odd b ∨ Odd c) :
    sphereIntegral (fun x y z => x ^ a * y ^ b * z ^ c) = 0 := by
  rw [sphereIntegral_monomial]
  exact monomialAng_odd_exp h

private lemma odd_succ_of_even {n : ℕ} (h : Even n) : Odd (n + 1) := by
  rw [← Nat.not_even_iff_odd, Nat.even_add_one]
  exact not_not.mpr h

/-- A coordinate times a homogeneous monomial of even degree integrates to zero. -/
theorem hydrogen_even_monomial_dipole {a b c : ℕ} (h : Even (a + b + c)) :
    sphereIntegral (fun x y z => x ^ (a + 1) * y ^ b * z ^ c) = 0 ∧
      sphereIntegral (fun x y z => x ^ a * y ^ (b + 1) * z ^ c) = 0 ∧
        sphereIntegral (fun x y z => x ^ a * y ^ b * z ^ (c + 1)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have hdeg : Odd ((a + 1) + b + c) := by
      have hsum : (a + 1) + b + c = a + b + c + 1 := by ac_rfl
      rw [hsum]
      exact odd_succ_of_even h
    exact sphereIntegral_odd_monomial hdeg
  · have hdeg : Odd (a + (b + 1) + c) := by
      have hsum : a + (b + 1) + c = a + b + c + 1 := by ac_rfl
      rw [hsum]
      exact odd_succ_of_even h
    exact sphereIntegral_odd_monomial hdeg
  · have hdeg : Odd (a + b + (c + 1)) := by
      have hsum : a + b + (c + 1) = a + b + c + 1 := by ac_rfl
      rw [hsum]
      exact odd_succ_of_even h
    exact sphereIntegral_odd_monomial hdeg

/-! ### Moments -/

private lemma phiPow_const : phiPow 0 0 = 2 * π := by
  unfold phiPow phiIntegrand
  simp only [pow_zero, mul_one]
  rw [integral_one]
  ring

private lemma phiPow_cos_sq : phiPow 2 0 = π := by
  unfold phiPow phiIntegrand
  simp only [pow_zero, mul_one]
  rw [integral_cos_sq]
  simp [sin_zero, sin_two_pi, cos_zero, cos_two_pi]

private lemma phiPow_sin_sq : phiPow 0 2 = π := by
  unfold phiPow phiIntegrand
  simp only [pow_zero, one_mul]
  rw [integral_sin_sq]
  simp [sin_zero, sin_two_pi, cos_zero, cos_two_pi]

private lemma phiPow_cos_four : phiPow 4 0 = 3 * π / 4 := by
  unfold phiPow phiIntegrand
  simp only [pow_zero, mul_one]
  rw [integral_cos_pow 2, integral_cos_sq]
  simp [sin_zero, sin_two_pi, cos_zero, cos_two_pi]
  ring

private lemma phiPow_sin_four : phiPow 0 4 = 3 * π / 4 := by
  unfold phiPow phiIntegrand
  simp only [pow_zero, one_mul]
  rw [integral_sin_pow 2, integral_sin_sq]
  simp [sin_zero, sin_two_pi, cos_zero, cos_two_pi]
  ring

private lemma phiPow_cos_sin : phiPow 2 2 = π / 4 := by
  unfold phiPow phiIntegrand
  have hord : (fun φ => (cos φ) ^ 2 * (sin φ) ^ 2) =
      fun φ => (sin φ) ^ 2 * (cos φ) ^ 2 := by
    ext φ
    ring
  rw [hord, integral_sin_sq_mul_cos_sq]
  have h8 : sin (4 * (2 * π)) = 0 := by
    simpa [sub_zero, sin_zero] using sin_nat_mul_two_pi_sub (0 : ℝ) 4
  simp [h8, sin_zero, sub_zero]
  ring

private lemma thetaPow_sin_cube : thetaPow 3 0 = 4 / 3 := by
  unfold thetaPow thetaIntegrand
  simp only [pow_zero, mul_one]
  rw [integral_sin_pow_odd 1]
  simp [prod_range_one]
  norm_num

private lemma thetaPow_sin_five : thetaPow 5 0 = 16 / 15 := by
  unfold thetaPow thetaIntegrand
  simp only [pow_zero, mul_one]
  rw [integral_sin_pow_odd 2]
  simp [prod_range_succ, prod_range_one]
  norm_num

private lemma theta_poly_sub (n m : ℕ)
    (i1 : IntervalIntegrable (fun u : ℝ => u ^ n) volume (-1) 1)
    (i2 : IntervalIntegrable (fun u : ℝ => u ^ m) volume (-1) 1) :
    (∫ u in (-1 : ℝ)..1, u ^ n - u ^ m) =
      (1 ^ (n + 1) - (-1) ^ (n + 1)) / (n + 1) -
        (1 ^ (m + 1) - (-1) ^ (m + 1)) / (m + 1) := by
  rw [intervalIntegral.integral_sub i1 i2, integral_pow, integral_pow]

private lemma thetaPow_sin3_cos2 : thetaPow 3 2 = 4 / 15 := by
  unfold thetaPow thetaIntegrand
  rw [integral_sin_pow_odd_mul_cos_pow 1 2]
  simp only [cos_zero, cos_pi]
  have hpow : (fun u : ℝ => u ^ 2 * (1 - u ^ 2) ^ 1) = fun u => u ^ 2 - u ^ 4 := by
    ext u
    ring
  rw [hpow]
  have i2 : IntervalIntegrable (fun u : ℝ => u ^ 2) volume (-1) 1 :=
    (continuous_id.pow 2).intervalIntegrable _ _
  have i4 : IntervalIntegrable (fun u : ℝ => u ^ 4) volume (-1) 1 :=
    (continuous_id.pow 4).intervalIntegrable _ _
  rw [theta_poly_sub 2 4 i2 i4]
  norm_num

private lemma thetaPow_sin_cos2 : thetaPow 1 2 = 2 / 3 := by
  unfold thetaPow thetaIntegrand
  rw [integral_sin_pow_odd_mul_cos_pow 0 2]
  simp only [cos_zero, cos_pi]
  have hpow : (fun u : ℝ => u ^ 2 * (1 - u ^ 2) ^ 0) = fun u => u ^ 2 := by
    ext u
    simp
  rw [hpow, integral_pow]
  norm_num

private lemma thetaPow_sin_cos4 : thetaPow 1 4 = 2 / 5 := by
  unfold thetaPow thetaIntegrand
  rw [integral_sin_pow_odd_mul_cos_pow 0 4]
  simp only [cos_zero, cos_pi]
  have hpow : (fun u : ℝ => u ^ 4 * (1 - u ^ 2) ^ 0) = fun u => u ^ 4 := by
    ext u
    simp
  rw [hpow, integral_pow]
  norm_num

theorem hydrogen_degree1_angular :
    sphereIntegral (fun x y z => x ^ 2) = 4 * π / 3 ∧
      sphereIntegral (fun x y z => y ^ 2) = 4 * π / 3 ∧
        sphereIntegral (fun x y z => z ^ 2) = 4 * π / 3 ∧
          sphereIntegral (fun x y z => x * y) = 0 ∧
            sphereIntegral (fun x y z => x * z) = 0 ∧
              sphereIntegral (fun x y z => y * z) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hfun : (fun x y z : ℝ => x ^ 2) = fun x y z => x ^ 2 * y ^ 0 * z ^ 0 := by
      funext x y z
      simp [pow_zero]
    rw [hfun, sphereIntegral_monomial]
    unfold monomialAng
    rw [phiPow_cos_sq, thetaPow_sin_cube]
    ring
  · have hfun : (fun x y z : ℝ => y ^ 2) = fun x y z => x ^ 0 * y ^ 2 * z ^ 0 := by
      funext x y z
      simp [pow_zero]
    rw [hfun, sphereIntegral_monomial]
    unfold monomialAng
    rw [phiPow_sin_sq, thetaPow_sin_cube]
    ring
  · have hfun : (fun x y z : ℝ => z ^ 2) = fun x y z => x ^ 0 * y ^ 0 * z ^ 2 := by
      funext x y z
      simp [pow_zero]
    rw [hfun, sphereIntegral_monomial]
    unfold monomialAng
    rw [phiPow_const, thetaPow_sin_cos2]
    ring
  · have hfun : (fun x y z : ℝ => x * y) = fun x y z => x ^ 1 * y ^ 1 * z ^ 0 := by
      funext x y z
      simp [pow_one, pow_zero]
    rw [hfun]
    exact sphereIntegral_odd_exp (Or.inl (by decide : Odd 1))
  · have hfun : (fun x y z : ℝ => x * z) = fun x y z => x ^ 1 * y ^ 0 * z ^ 1 := by
      funext x y z
      simp [pow_one, pow_zero]
    rw [hfun]
    exact sphereIntegral_odd_exp (Or.inl (by decide : Odd 1))
  · have hfun : (fun x y z : ℝ => y * z) = fun x y z => x ^ 0 * y ^ 1 * z ^ 1 := by
      funext x y z
      simp [pow_one, pow_zero]
    rw [hfun]
    exact sphereIntegral_odd_exp (Or.inr (Or.inl (by decide : Odd 1)))

theorem hydrogen_degree1_angular_pos :
    0 < sphereIntegral (fun x y z => x ^ 2) ∧
      0 < sphereIntegral (fun x y z => y ^ 2) ∧
        0 < sphereIntegral (fun x y z => z ^ 2) := by
  have h := hydrogen_degree1_angular
  have hpos : (0 : ℝ) < 4 * π / 3 :=
    div_pos (mul_pos (by norm_num : (0 : ℝ) < 4) pi_pos) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [h.1]
    exact hpos
  · rw [h.2.1]
    exact hpos
  · rw [h.2.2.1]
    exact hpos

theorem hydrogen_degree4_moments :
    sphereIntegral (fun x y z => x ^ 4) = 4 * π / 5 ∧
      sphereIntegral (fun x y z => y ^ 4) = 4 * π / 5 ∧
        sphereIntegral (fun x y z => z ^ 4) = 4 * π / 5 ∧
          sphereIntegral (fun x y z => x ^ 2 * y ^ 2) = 4 * π / 15 ∧
            sphereIntegral (fun x y z => x ^ 2 * z ^ 2) = 4 * π / 15 ∧
              sphereIntegral (fun x y z => y ^ 2 * z ^ 2) = 4 * π / 15 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hfun : (fun x y z : ℝ => x ^ 4) = fun x y z => x ^ 4 * y ^ 0 * z ^ 0 := by
      funext x y z
      simp [pow_zero]
    rw [hfun, sphereIntegral_monomial]
    unfold monomialAng
    rw [phiPow_cos_four, thetaPow_sin_five]
    ring
  · have hfun : (fun x y z : ℝ => y ^ 4) = fun x y z => x ^ 0 * y ^ 4 * z ^ 0 := by
      funext x y z
      simp [pow_zero]
    rw [hfun, sphereIntegral_monomial]
    unfold monomialAng
    rw [phiPow_sin_four, thetaPow_sin_five]
    ring
  · have hfun : (fun x y z : ℝ => z ^ 4) = fun x y z => x ^ 0 * y ^ 0 * z ^ 4 := by
      funext x y z
      simp [pow_zero]
    rw [hfun, sphereIntegral_monomial]
    unfold monomialAng
    rw [phiPow_const, thetaPow_sin_cos4]
    ring
  · have hfun : (fun x y z : ℝ => x ^ 2 * y ^ 2) =
        fun x y z => x ^ 2 * y ^ 2 * z ^ 0 := by
      funext x y z
      simp [pow_zero]
    rw [hfun, sphereIntegral_monomial]
    unfold monomialAng
    rw [phiPow_cos_sin, thetaPow_sin_five]
    ring
  · have hfun : (fun x y z : ℝ => x ^ 2 * z ^ 2) =
        fun x y z => x ^ 2 * y ^ 0 * z ^ 2 := by
      funext x y z
      simp [pow_zero]
    rw [hfun, sphereIntegral_monomial]
    unfold monomialAng
    rw [phiPow_cos_sq, thetaPow_sin3_cos2]
    ring
  · have hfun : (fun x y z : ℝ => y ^ 2 * z ^ 2) =
        fun x y z => x ^ 0 * y ^ 2 * z ^ 2 := by
      funext x y z
      simp [pow_zero]
    rw [hfun, sphereIntegral_monomial]
    unfold monomialAng
    rw [phiPow_sin_sq, thetaPow_sin3_cos2]
    ring

/-- Homogeneous cubic in the monomial order
`x^3, y^3, z^3, x^2 y, x^2 z, x y^2, y^2 z, x z^2, y z^2, x y z`.
The coefficient of `x y z` does not appear in the three even-exponent moments. -/
def cubicMonomial (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 x y z : ℝ) : ℝ :=
  c0 * x ^ 3 + c1 * y ^ 3 + c2 * z ^ 3 + c3 * x ^ 2 * y + c4 * x ^ 2 * z +
    c5 * x * y ^ 2 + c6 * y ^ 2 * z + c7 * x * z ^ 2 + c8 * y * z ^ 2 +
    c9 * x * y * z

/-- Vanishing of the Laplacian of that cubic is the three linear relations
`6 c0 + 2 c5 + 2 c7 = 0`, `2 c3 + 6 c1 + 2 c8 = 0`, and
`2 c4 + 2 c6 + 6 c2 = 0`. Each relation makes the corresponding combination of
degree-four moments zero. The products that still carry an odd exponent are
covered by `sphereIntegral_odd_exp`. -/
theorem hydrogen_cubic_dipole
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℝ)
    (hx : 6 * c0 + 2 * c5 + 2 * c7 = 0)
    (hy : 2 * c3 + 6 * c1 + 2 * c8 = 0)
    (hz : 2 * c4 + 2 * c6 + 6 * c2 = 0) :
    c0 * sphereIntegral (fun x y z => x ^ 4) +
        c5 * sphereIntegral (fun x y z => x ^ 2 * y ^ 2) +
          c7 * sphereIntegral (fun x y z => x ^ 2 * z ^ 2) = 0 ∧
      c1 * sphereIntegral (fun x y z => y ^ 4) +
          c3 * sphereIntegral (fun x y z => x ^ 2 * y ^ 2) +
            c8 * sphereIntegral (fun x y z => y ^ 2 * z ^ 2) = 0 ∧
        c2 * sphereIntegral (fun x y z => z ^ 4) +
            c4 * sphereIntegral (fun x y z => x ^ 2 * z ^ 2) +
              c6 * sphereIntegral (fun x y z => y ^ 2 * z ^ 2) = 0 := by
  have hm := hydrogen_degree4_moments
  have hx4 := hm.1
  have hy4 := hm.2.1
  have hz4 := hm.2.2.1
  have hxy := hm.2.2.2.1
  have hxz := hm.2.2.2.2.1
  have hyz := hm.2.2.2.2.2
  have hLx : 3 * c0 + c5 + c7 = 0 := by linarith
  have hLy : 3 * c1 + c3 + c8 = 0 := by linarith
  have hLz : 3 * c2 + c4 + c6 = 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hx4, hxy, hxz]
    have hfac : c0 * (4 * π / 5) + c5 * (4 * π / 15) + c7 * (4 * π / 15) =
        (4 * π / 15) * (3 * c0 + c5 + c7) := by ring
    rw [hfac, hLx]
    ring
  · rw [hy4, hxy, hyz]
    have hfac : c1 * (4 * π / 5) + c3 * (4 * π / 15) + c8 * (4 * π / 15) =
        (4 * π / 15) * (3 * c1 + c3 + c8) := by ring
    rw [hfac, hLy]
    ring
  · rw [hz4, hxz, hyz]
    have hfac : c2 * (4 * π / 5) + c4 * (4 * π / 15) + c6 * (4 * π / 15) =
        (4 * π / 15) * (3 * c2 + c4 + c6) := by ring
    rw [hfac, hLz]
    ring

end DoubleSpacetimeTheory
