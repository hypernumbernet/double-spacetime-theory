import DoubleSpacetimeTheory.Kinematics.Effective

/-!
# The rest-frame quadratic form

At vanishing rapidity the field versor has scalar part `cos(β/2)` and bivector
coefficient `-sin(β/2)`. Every image carries the factor `cos² β`, the planar
cross term vanishes, and the pure-time interval is `ct|cos β|`. That interval
is not the kinematic time component, which is `1` at vanishing rapidity.
-/

set_option linter.unusedSimpArgs false

open Real TensorProduct Algebra.TensorProduct

namespace DoubleSpacetimeTheory

noncomputable def restScalar (β : ℝ) : ℝ := cos (β / 2)

noncomputable def restBivector (β : ℝ) : ℝ := -sin (β / 2)

lemma rest_is_effective (β : ℝ) :
    scalarPart 0 β = restScalar β ∧ bivectorCoeff 0 β = restBivector β := by
  simp [scalarPart, bivectorCoeff, restScalar, restBivector, cosh_zero, sinh_zero]

lemma rest_norm_one (β : ℝ) : restScalar β ^ 2 + restBivector β ^ 2 = 1 := by
  have h := sin_sq_add_cos_sq (β / 2)
  simpa [restScalar, restBivector, neg_sq, pow_two, add_comm] using h

lemma rest_conjugate (β : ℝ) : restScalar β ^ 2 - restBivector β ^ 2 = cos β := by
  have h := cos_two_mul' (β / 2)
  rw [show 2 * (β / 2) = β by ring] at h
  simpa [restScalar, restBivector, neg_sq, pow_two] using h.symm

lemma rest_shear (β : ℝ) : 2 * restScalar β * restBivector β = -sin β := by
  have h := sin_two_mul (β / 2)
  rw [show 2 * (β / 2) = β by ring] at h
  have : 2 * restScalar β * restBivector β = -(2 * sin (β / 2) * cos (β / 2)) := by
    simp [restScalar, restBivector]
    ring
  rw [this, ← h]

/-- The kinematic time component at vanishing rapidity stays `1`. -/
lemma rest_time_component (β : ℝ) :
    scalarPart 0 β ^ 2 + bivectorCoeff 0 β ^ 2 = 1 := no_boost β

lemma versor_conjugate (s b : ℝ) :
    (s • (1 : Bi) + b • biI) * (s • (1 : Bi) + (-b) • biI) = (s * s - b * b) • (1 : Bi) := by
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, biI_sq, mul_one, one_mul, smul_smul,
    smul_add]
  have hperm : (s * s) • (1 : Bi) + (s * b) • biI + ((-b * s) • biI + (-b * b) • 1) =
      ((s * s) • 1 + (-b * b) • 1) + ((s * b) • biI + (-b * s) • biI) := by
    abel
  have hbiv : (s * b) • biI + (-b * s) • biI = 0 := by
    rw [show -b * s = -(s * b) by ring, neg_smul]
    abel
  have hsc : (s * s) • (1 : Bi) + (-b * b) • 1 = (s * s - b * b) • 1 := by
    rw [show -b * b = -(b * b) by ring, neg_smul, ← sub_eq_add_neg, ← sub_smul]
  rw [hperm, hbiv, hsc, add_zero]

lemma rest_on_time (β : ℝ) :
    (restScalar β • (1 : Bi) + restBivector β • biI) * e0 *
        (restScalar β • (1 : Bi) + (-restBivector β) • biI) =
      (1 : ℝ) • e0 + (-sin β) • e1 := by
  rw [versor_on_time]
  have hp : restScalar β * restScalar β + restBivector β * restBivector β = 1 := by
    simpa [pow_two] using rest_norm_one β
  rw [hp, rest_shear, one_smul]

lemma versor_on_space (p q : ℝ) :
    (p • (1 : Bi) + q • biI) * e1 * (p • (1 : Bi) + (-q) • biI) =
      (2 * p * q) • e0 + (p * p + q * q) • e1 := by
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, mul_one, one_mul,
    mul_neg, biI_mul_e1, e1_mul_biI, e0_mul_biI, neg_smul, smul_neg, neg_neg, neg_add]
  have hspace : (p * p) • e1 + (q * q) • e1 = (p * p + q * q) • e1 := by
    rw [← add_smul]
  have htime : (p * q) • e0 + (q * p) • e0 = (2 * p * q) • e0 := by
    rw [mul_comm q p, ← two_smul ℝ, smul_smul]
    simp [mul_assoc]
  have hperm : (p * p) • e1 + (p * q) • e0 + ((q * p) • e0 + (q * q) • e1) =
      ((p * q) • e0 + (q * p) • e0) + ((p * p) • e1 + (q * q) • e1) := by
    abel
  rw [hperm, htime, hspace]

lemma rest_on_space (β : ℝ) :
    (restScalar β • (1 : Bi) + restBivector β • biI) * e1 *
        (restScalar β • (1 : Bi) + (-restBivector β) • biI) =
      (-sin β) • e0 + (1 : ℝ) • e1 := by
  rw [versor_on_space]
  have hp : restScalar β * restScalar β + restBivector β * restBivector β = 1 := by
    simpa [pow_two] using rest_norm_one β
  rw [rest_shear, hp, one_smul]

lemma biI_comm_e2 : biI * e2 = e2 * biI := by
  simp [biI, e2, pure, tmul_mul_tmul, qI_mul_qK, qK_mul_qI, qI_mul_qJ, qJ_mul_qI, neg_tmul,
    tmul_neg, neg_neg]

lemma biI_comm_e3 : biI * e3 = e3 * biI := by
  simp [biI, e3, pure, tmul_mul_tmul, qI_mul_qK, qK_mul_qI, neg_tmul, tmul_neg, neg_neg, mul_one,
    one_mul]

lemma transverse_scale {v : Bi} (s b : ℝ) (h : v * biI = biI * v) :
    (s • (1 : Bi) + b • biI) * v * (s • (1 : Bi) + (-b) • biI) = (s * s - b * b) • v := by
  have hdag : v * (s • (1 : Bi) + (-b) • biI) = (s • (1 : Bi) + (-b) • biI) * v := by
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
    rw [h]
  calc (s • (1 : Bi) + b • biI) * v * (s • (1 : Bi) + (-b) • biI)
      = (s • (1 : Bi) + b • biI) * (v * (s • (1 : Bi) + (-b) • biI)) := by simp [mul_assoc]
    _ = (s • (1 : Bi) + b • biI) * ((s • (1 : Bi) + (-b) • biI) * v) := by rw [hdag]
    _ = ((s • (1 : Bi) + b • biI) * (s • (1 : Bi) + (-b) • biI)) * v := by simp [mul_assoc]
    _ = (s * s - b * b) • v := by rw [versor_conjugate]; simp [smul_mul_assoc]

lemma rest_on_e2 (β : ℝ) :
    (restScalar β • (1 : Bi) + restBivector β • biI) * e2 *
        (restScalar β • (1 : Bi) + (-restBivector β) • biI) = cos β • e2 := by
  rw [transverse_scale _ _ biI_comm_e2.symm]
  have : restScalar β * restScalar β - restBivector β * restBivector β = cos β := by
    simpa [pow_two] using rest_conjugate β
  rw [this]

lemma rest_on_e3 (β : ℝ) :
    (restScalar β • (1 : Bi) + restBivector β • biI) * e3 *
        (restScalar β • (1 : Bi) + (-restBivector β) • biI) = cos β • e3 := by
  rw [transverse_scale _ _ biI_comm_e3.symm]
  have : restScalar β * restScalar β - restBivector β * restBivector β = cos β := by
    simpa [pow_two] using rest_conjugate β
  rw [this]

/-- The four image squares are `cos² β` times the Minkowski signs. -/
lemma rest_quadratic (β t x y z : ℝ) :
    (-((t - x * sin β) ^ 2) + (-(t * sin β) + x) ^ 2 + (y * cos β) ^ 2 + (z * cos β) ^ 2) =
      cos β ^ 2 * (-(t * t) + x * x + y * y + z * z) := by
  nlinarith [sin_sq_add_cos_sq β]

/-- The planar cross term drops out: the square depends on `t` and `x` only through
`-t² + x²`, so the symmetric product of the two planar images does not contribute. -/
lemma planar_cross_vanishes (β t x : ℝ) :
    (-((t - x * sin β) ^ 2) + (-(t * sin β) + x) ^ 2) =
      cos β ^ 2 * (-(t * t) + x * x) := by
  simpa using rest_quadratic β t x 0 0

/-- The static clock is the field interval `ct|cos β|`, read from the image square. -/
lemma static_interval (c t β : ℝ) :
    ((scalarPart 0 β • (1 : Bi) + bivectorCoeff 0 β • biI) * ((c * t) • e0) *
        (scalarPart 0 β • (1 : Bi) + (-bivectorCoeff 0 β) • biI)) *
      ((scalarPart 0 β • (1 : Bi) + bivectorCoeff 0 β • biI) * ((c * t) • e0) *
        (scalarPart 0 β • (1 : Bi) + (-bivectorCoeff 0 β) • biI)) =
      (-((c * t * cos β) * (c * t * cos β))) • (1 : Bi) := by
  simpa [mul_assoc] using pure_time_image_square 0 β (c * t)

end DoubleSpacetimeTheory
