import DoubleSpacetimeTheory.Gravity.RestFrame
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# The usual-sector four-momentum

For `cos β > 0` and `tanh u = sin β`, the rest-frame map on the gauge axis is
`cos β` times the boost of rapidity `u`. The two scalar readings are `H = Ω E`
and `π = Ω p`, and the mass shell is `H = Ω √(Ω² c² p² + m² c⁴)`. Imposing the
shell on the image itself returns the conformal shell.
-/

set_option linter.unusedSimpArgs false

open Real Set

namespace DoubleSpacetimeTheory

lemma artanh_mem {β : ℝ} (hβ : 0 < cos β) : sin β ∈ Ioo (-1) 1 := by
  refine mem_Ioo.mpr ?_
  constructor
  · nlinarith [sin_sq_add_cos_sq β, sq_pos_of_pos hβ]
  · nlinarith [sin_sq_add_cos_sq β, sq_pos_of_pos hβ]

lemma cos_of_sin_sq {β : ℝ} (hβ : 0 < cos β) : √(1 - sin β ^ 2) = cos β := by
  have h : 1 - sin β ^ 2 = cos β ^ 2 := by
    have := sin_sq_add_cos_sq β
    linarith
  rw [h, sqrt_sq (le_of_lt hβ)]

/-- `e₀ - sin β e₁ = cos β` times the boost whose rapidity satisfies `tanh u = sin β`. -/
lemma boost_factor {β : ℝ} (hβ : 0 < cos β) :
    let u := artanh (sin β)
    (1 : ℝ) • e0 + (-sin β) • e1 =
      cos β • (cosh u • e0 + (-sinh u) • e1) := by
  intro u
  have hmem := artanh_mem hβ
  rw [show u = artanh (sin β) by rfl, cosh_artanh hmem, sinh_artanh hmem, cos_of_sin_sq hβ]
  have hc : cos β ≠ 0 := hβ.ne'
  simp only [smul_add, smul_smul, neg_smul]
  have h1 : cos β * (1 / cos β) = 1 := by field_simp [hc]
  have h2 : cos β * (sin β / cos β) = sin β := by field_simp [hc]
  have hspace : cos β • -((sin β / cos β) • e1) = -(sin β • e1) := by
    rw [smul_neg, smul_smul, h2]
  rw [hspace, h1]

lemma field_factorization {β : ℝ} (hβ : 0 < cos β) :
    let u := artanh (sin β)
    (restScalar β • (1 : Bi) + restBivector β • biI) * e0 *
        (restScalar β • (1 : Bi) + (-restBivector β) • biI) =
      cos β • (cosh u • e0 + (-sinh u) • e1) := by
  intro u
  rw [rest_on_time]
  simpa [u] using boost_factor hβ

/-- `H = Ω E` and `π = Ω p` put the mass shell in coordinate-time variables. -/
lemma hamiltonian_shell {Ω c p m : ℝ} (hΩ : 0 < Ω) (hc : c ≠ 0) :
    let H := Ω * √(Ω ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4)
    (H / (Ω * c)) ^ 2 - (Ω * p) ^ 2 = (m * c) ^ 2 := by
  intro H
  have hH : H = Ω * √(Ω ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4) := rfl
  rw [hH]
  have hrad : 0 ≤ Ω ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4 := by positivity
  field_simp [hΩ.ne', hc]
  have hsq : √(c ^ 2 * (Ω ^ 2 * p ^ 2 + c ^ 2 * m ^ 2)) ^ 2 =
      c ^ 2 * (Ω ^ 2 * p ^ 2 + c ^ 2 * m ^ 2) := by
    rw [sq_sqrt]
    positivity
  rw [hsq]
  ring

/-- A static `Ω` enters the coordinate energy only as a number. There is no time argument. -/
noncomputable def coordinateEnergy (Ω p m c : ℝ) : ℝ :=
  Ω * √(Ω ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4)

lemma photon_reduced {Ω c p : ℝ} (hΩ : 0 ≤ Ω) (hp : 0 ≤ p) :
    Ω * √(Ω ^ 2 * c ^ 2 * p ^ 2) = Ω ^ 2 * |c| * p := by
  rw [show Ω ^ 2 * c ^ 2 * p ^ 2 = Ω ^ 2 * (c ^ 2 * p ^ 2) by ring,
    sqrt_mul (sq_nonneg Ω), sqrt_sq hΩ, sqrt_mul (sq_nonneg c), sqrt_sq_eq_abs, sqrt_sq hp]
  ring

lemma energy_only_photon {Ω c p : ℝ} (_hΩ : 0 ≤ Ω) (hp : 0 ≤ p) :
    Ω * √(c ^ 2 * p ^ 2) = Ω * |c| * p := by
  rw [sqrt_mul (sq_nonneg c), sqrt_sq_eq_abs, sqrt_sq hp]
  ring

/-- The image square is `cos² β` times the Minkowski square, which is the conformal shell. -/
lemma image_is_conformal (β t x y z : ℝ) :
    (-((t - x * sin β) ^ 2) + (-(t * sin β) + x) ^ 2 + (y * cos β) ^ 2 + (z * cos β) ^ 2) =
      cos β ^ 2 * (-(t * t) + x * x + y * y + z * z) :=
  rest_quadratic β t x y z

end DoubleSpacetimeTheory
