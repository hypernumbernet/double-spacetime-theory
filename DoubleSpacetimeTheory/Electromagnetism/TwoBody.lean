import DoubleSpacetimeTheory.Algebra.NullRotor
import DoubleSpacetimeTheory.Electromagnetism.Faraday
import DoubleSpacetimeTheory.Kinematics.Sandwich

/-!
# Equal-time two-body Faraday boost

A rest-frame signed-Coulomb field is the pure electric bivector `F = E · (iΓ)`.
The usual-sector boost of rapidity `φ` along `e₁` (`v/c = tanh φ`) sandwiches it to

  `E'∥ = E∥`, `E'⊥ = γ E⊥`, `B' = -(v/c) × E'`,

with cross-product coefficient exactly `1` in this module's `(E, B)` convention
(the commutator force is that of the laboratory pair `(E, -B)`).

The parabolic null rotor is unimodular and fixes both Faraday invariants `F²`.
It therefore Lorentz-transforms the field at a point and does not insert the
orbit--orbit factor `1/2` or a transverse projector. Pairwise relational distances
on the flat usual chart likewise do not determine the retardation coefficient.
That factor is the channel average in `DirectAction`, not a consequence of the
boost or null rotor.
-/

set_option linter.unusedSimpArgs false

open Real TensorProduct Algebra.TensorProduct

namespace DoubleSpacetimeTheory

lemma boostDagger_sum (φ : ℝ) :
    boostDagger φ = cosh (φ / 2) • (1 : Bi) + (-sinh (φ / 2)) • biI := rfl

/-- `(r • a) * (s • b) = (r * s) • (a * b)`. -/
lemma smul_mul_smul_bi (a b : Bi) (r s : ℝ) : (r • a) * (s • b) = (r * s) • (a * b) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

lemma boost_sandwich_expand (X : Bi) (φ : ℝ) :
    boostRotor φ * X * boostDagger φ =
      (cosh (φ / 2) * cosh (φ / 2)) • X +
        (cosh (φ / 2) * -sinh (φ / 2)) • (X * biI) +
          (sinh (φ / 2) * cosh (φ / 2)) • (biI * X) +
            (sinh (φ / 2) * -sinh (φ / 2)) • ((biI * X) * biI) := by
  rw [boostRotor, boostDagger_sum]
  have hL : (cosh (φ / 2) • (1 : Bi) + sinh (φ / 2) • biI) * X =
      cosh (φ / 2) • X + sinh (φ / 2) • (biI * X) := by
    simp only [add_mul, smul_mul_assoc, one_mul]
  rw [hL, add_mul]
  simp only [mul_add, smul_mul_smul_bi, mul_one, mul_assoc]
  abel_nf

lemma boost_on_biI (φ : ℝ) : boostRotor φ * biI * boostDagger φ = biI := by
  rw [boost_sandwich_expand]
  simp only [biI_sq, one_mul, smul_eq_mul]
  set c : ℝ := cosh (φ / 2)
  set s : ℝ := sinh (φ / 2)
  have hregroup :
      (c * c) • biI + (c * -s) • (1 : Bi) + (s * c) • 1 + (s * -s) • biI =
        (c * c + s * -s) • biI + (c * -s + s * c) • 1 := by
    module
  rw [hregroup, show c * -s + s * c = 0 by ring, zero_smul, add_zero,
    show c * c + s * -s = 1 by
      rw [show s * -s = -(s * s) by ring, ← sub_eq_add_neg, ← pow_two, ← pow_two,
        cosh_sq_sub_sinh_sq],
    one_smul]

lemma neg_bK_mul_biI : (-bK) * biI = -biJ :=
  (neg_mul bK biI).trans (by rw [bK_mul_biI])

/-- Double-angle formulae for the boost rapidity, shared by the transverse sandwiches. -/
private lemma half_angle (φ : ℝ) :
    cosh φ = cosh (φ / 2) ^ 2 + sinh (φ / 2) ^ 2 ∧
      sinh φ = 2 * sinh (φ / 2) * cosh (φ / 2) := by
  set c : ℝ := cosh (φ / 2)
  set s : ℝ := sinh (φ / 2)
  have hhalf : φ / 2 + φ / 2 = φ := by ring
  constructor
  · rw [← hhalf, cosh_add, pow_two, pow_two]
  · rw [← hhalf, sinh_add, two_mul, add_mul, mul_comm c s]

lemma boost_on_biJ (φ : ℝ) :
    boostRotor φ * biJ * boostDagger φ = cosh φ • biJ + (-sinh φ) • bK := by
  rw [boost_sandwich_expand, biJ_mul_biI, biI_mul_biJ, neg_bK_mul_biI, smul_neg]
  set c : ℝ := cosh (φ / 2)
  set s : ℝ := sinh (φ / 2)
  obtain ⟨hc, hs⟩ := half_angle φ
  rw [hc, hs]
  module

lemma boost_on_biK (φ : ℝ) :
    boostRotor φ * biK * boostDagger φ = cosh φ • biK + sinh φ • bJ := by
  rw [boost_sandwich_expand]
  simp only [biK_mul_biI, biI_mul_biK, neg_mul, bJ_mul_biI, smul_neg, neg_neg,
    smul_eq_mul]
  set c : ℝ := cosh (φ / 2)
  set s : ℝ := sinh (φ / 2)
  obtain ⟨hc, hs⟩ := half_angle φ
  rw [hc, hs]
  module

/-- Equal-time boost of a pure electric Faraday field along `+e₁`.
`γ = cosh φ`, `v/c = tanh φ`, and `B' = -(v/c) × E'` with coefficient `1`. -/
theorem boost_pure_electric_faraday (φ E₁ E₂ E₃ : ℝ) :
    boostRotor φ * faraday E₁ E₂ E₃ 0 0 0 * boostDagger φ =
      faraday E₁ (cosh φ * E₂) (cosh φ * E₃) 0 (sinh φ * E₃) (-(sinh φ * E₂)) ∧
    sinh φ * E₂ = tanh φ * (cosh φ * E₂) ∧
    sinh φ * E₃ = tanh φ * (cosh φ * E₃) := by
  have hlin :
      boostRotor φ * faraday E₁ E₂ E₃ 0 0 0 * boostDagger φ =
        E₁ • (boostRotor φ * biI * boostDagger φ) +
          E₂ • (boostRotor φ * biJ * boostDagger φ) +
            E₃ • (boostRotor φ * biK * boostDagger φ) := by
    unfold faraday
    simp only [zero_smul, add_zero, mul_add, add_mul, smul_mul_assoc, mul_smul_comm]
  constructor
  · rw [hlin, boost_on_biI, boost_on_biJ, boost_on_biK]
    unfold faraday
    simp only [smul_add, smul_smul, neg_smul]
    module
  · constructor <;> (rw [rapidity_velocity]; ring)

/-- The induced magnetic component is exactly `-(v/c)` times the boosted electric field. -/
theorem boost_magnetic_coefficient_one (φ E₂ : ℝ) :
    boostRotor φ * faraday 0 E₂ 0 0 0 0 * boostDagger φ =
      faraday 0 (cosh φ * E₂) 0 0 0 (-(tanh φ * (cosh φ * E₂))) := by
  obtain ⟨h, hv, _⟩ := boost_pure_electric_faraday φ 0 E₂ 0
  simpa [hv] using h

private lemma nullGen_comm_pseudoscalar : nullGen * pseudoscalar = pseudoscalar * nullGen := by
  have hI : biI * pseudoscalar = pseudoscalar * biI := by
    simp [biI, pseudoscalar, pure, tmul_mul_tmul, qI_sq]
  have hJ : bJ * pseudoscalar = pseudoscalar * bJ := by
    simp [bJ, pseudoscalar, pure, tmul_mul_tmul, qOne_eq_one]
  simp only [nullGen, add_mul, mul_add, hI, hJ]

/-- The null rotor preserves `F²`. It is a Lorentz isometry of the field at one
event, not a retarded propagator and not a factor `1/2`. -/
theorem nullRotor_fixes_faraday_square (t E₁ E₂ E₃ B₁ B₂ B₃ : ℝ) :
    let F := faraday E₁ E₂ E₃ B₁ B₂ B₃
    (nullRotor t * F * nullRotor (-t)) * (nullRotor t * F * nullRotor (-t)) = F * F := by
  intro F
  have hR : nullRotor t * nullRotor (-t) = 1 := (nullRotor_group t (-t)).2.2
  have hL : nullRotor (-t) * nullRotor t = 1 := by
    simpa [add_comm] using (nullRotor_group (-t) t).2.2
  rw [sandwich_conj_square hL, faraday_sq]
  set κ : ℝ := E₁ ^ 2 + E₂ ^ 2 + E₃ ^ 2 - (B₁ ^ 2 + B₂ ^ 2 + B₃ ^ 2)
  set eb : ℝ := 2 * (E₁ * B₁ + E₂ * B₂ + E₃ * B₃)
  have hscal : nullRotor t * (κ • (1 : Bi)) * nullRotor (-t) = κ • 1 := by
    simp only [smul_mul_assoc, mul_smul_comm, mul_one, one_mul, hR]
  have hpscomm : nullRotor t * pseudoscalar = pseudoscalar * nullRotor t := by
    unfold nullRotor
    simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      nullGen_comm_pseudoscalar]
  have hpseudo : nullRotor t * (eb • pseudoscalar) * nullRotor (-t) = eb • pseudoscalar := by
    calc nullRotor t * (eb • pseudoscalar) * nullRotor (-t)
        = eb • (nullRotor t * pseudoscalar * nullRotor (-t)) := by
          simp only [smul_mul_assoc, mul_smul_comm]
      _ = eb • (pseudoscalar * (nullRotor t * nullRotor (-t))) := by
          rw [hpscomm]; simp [mul_assoc]
      _ = eb • pseudoscalar := by rw [hR, mul_one]
  rw [mul_sub, sub_mul, hscal, hpseudo]

end DoubleSpacetimeTheory
