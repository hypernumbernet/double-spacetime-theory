import DoubleSpacetimeTheory.Gravity.RestFrame
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# The usual-sector four-momentum

For any `β` with `cos β ≠ 0` and `tanh u = sin β`, the rest-frame map factors as
`Ω = cos β` (the signed conjugate norm of the rest-frame field versor) times a
proper Lorentz transformation `L_β ∈ SO(3,1)`: a proper orthochronous boost
`Λ_u ∈ SO⁺(3,1)` when `cos β > 0`, and the time-and-axis-reversed boost
`Λ_u ∘ (-I₀₁) ∈ SO(3,1) \ SO⁺(3,1)` when `cos β < 0`. On the transverse plane
it acts directly by `cos β = Ω` without any extra rotation. Thus the signed
gravitational reading is `Ω = cos β`, the two scalar readings are `H = Ω E` and
`π = Ω p`, and the mass shell is `H = Ω √(Ω² c² p² + m² c⁴)`. When `cos β < 0`,
proper time runs backward (`dτ/dt = Ω < 0`), while `Ω² = cos² β > 0` keeps the
quadratic mass shell intact. Imposing the shell on the image itself returns the
conformal shell.
-/

set_option linter.unusedSimpArgs false

open Real Set

namespace DoubleSpacetimeTheory

lemma artanh_mem_of_ne_zero {β : ℝ} (hβ : cos β ≠ 0) : sin β ∈ Ioo (-1) 1 := by
  refine mem_Ioo.mpr ?_
  have hpos : 0 < cos β ^ 2 := sq_pos_of_ne_zero hβ
  constructor
  · nlinarith [sin_sq_add_cos_sq β, hpos]
  · nlinarith [sin_sq_add_cos_sq β, hpos]

lemma artanh_mem {β : ℝ} (hβ : 0 < cos β) : sin β ∈ Ioo (-1) 1 :=
  artanh_mem_of_ne_zero hβ.ne'

lemma abs_cos_of_sin_sq (β : ℝ) : √(1 - sin β ^ 2) = |cos β| := by
  have h : 1 - sin β ^ 2 = cos β ^ 2 := by
    have := sin_sq_add_cos_sq β
    linarith
  rw [h, sqrt_sq_eq_abs]

lemma cos_of_sin_sq {β : ℝ} (hβ : 0 < cos β) : √(1 - sin β ^ 2) = cos β := by
  rw [abs_cos_of_sin_sq, abs_of_pos hβ]

/-- For every `β` with `cos β ≠ 0` (both `cos β > 0` and `cos β < 0`),
`e₀ - sin β e₁ = |cos β|` times the boost whose rapidity satisfies `tanh u = sin β`. -/
lemma boost_factor_general {β : ℝ} (hβ : cos β ≠ 0) :
    let u := artanh (sin β)
    (1 : ℝ) • e0 + (-sin β) • e1 =
      |cos β| • (cosh u • e0 + (-sinh u) • e1) := by
  intro u
  have hmem := artanh_mem_of_ne_zero hβ
  rw [show u = artanh (sin β) by rfl, cosh_artanh hmem, sinh_artanh hmem, abs_cos_of_sin_sq β]
  have hc : |cos β| ≠ 0 := abs_ne_zero.mpr hβ
  simp only [smul_add, smul_smul, neg_smul]
  have h1 : |cos β| * (1 / |cos β|) = 1 := by field_simp [hc]
  have h2 : |cos β| * (sin β / |cos β|) = sin β := by field_simp [hc]
  have hspace : |cos β| • -((sin β / |cos β|) • e1) = -(sin β • e1) := by
    rw [smul_neg, smul_smul, h2]
  rw [hspace, h1]

/-- `e₀ - sin β e₁ = cos β` times the boost when `cos β > 0`. -/
lemma boost_factor {β : ℝ} (hβ : 0 < cos β) :
    let u := artanh (sin β)
    (1 : ℝ) • e0 + (-sin β) • e1 =
      cos β • (cosh u • e0 + (-sinh u) • e1) := by
  simpa [abs_of_pos hβ] using boost_factor_general hβ.ne'

/-- On the gauge plane, the rest-frame field action factors as `|cos β|` times a
proper boost in both attractive (`cos β > 0`) and repulsive (`cos β < 0`) layers. -/
lemma field_factorization_general {β : ℝ} (hβ : cos β ≠ 0) :
    let u := artanh (sin β)
    (restScalar β • (1 : Bi) + restBivector β • biI) * e0 *
        (restScalar β • (1 : Bi) + (-restBivector β) • biI) =
      |cos β| • (cosh u • e0 + (-sinh u) • e1) := by
  intro u
  rw [rest_on_time]
  simpa [u] using boost_factor_general hβ

lemma field_factorization {β : ℝ} (hβ : 0 < cos β) :
    let u := artanh (sin β)
    (restScalar β • (1 : Bi) + restBivector β • biI) * e0 *
        (restScalar β • (1 : Bi) + (-restBivector β) • biI) =
      cos β • (cosh u • e0 + (-sinh u) • e1) := by
  simpa [abs_of_pos hβ] using field_factorization_general hβ.ne'

/-- In a negative-time layer (`cos β < 0`), factoring out the signed conjugate norm
`Ω = cos β` leaves the time-and-axis-reversed boost `-(cosh u • e₀ + (-sinh u) • e₁)`
on the gauge plane, while the transverse axes scale directly by `cos β` with no rotation. -/
lemma field_factorization_negative_time {β : ℝ} (hβ : cos β < 0) :
    let u := artanh (sin β)
    (restScalar β • (1 : Bi) + restBivector β • biI) * e0 *
        (restScalar β • (1 : Bi) + (-restBivector β) • biI) =
      cos β • (-(cosh u • e0 + (-sinh u) • e1)) ∧
    (restScalar β • (1 : Bi) + restBivector β • biI) * e1 *
        (restScalar β • (1 : Bi) + (-restBivector β) • biI) =
      cos β • (-((-sinh u) • e0 + cosh u • e1)) ∧
    (restScalar β • (1 : Bi) + restBivector β • biI) * e2 *
        (restScalar β • (1 : Bi) + (-restBivector β) • biI) = cos β • e2 ∧
    (restScalar β • (1 : Bi) + restBivector β • biI) * e3 *
        (restScalar β • (1 : Bi) + (-restBivector β) • biI) = cos β • e3 := by
  intro u
  have hmem := artanh_mem_of_ne_zero hβ.ne
  have habs : |cos β| = -cos β := abs_of_neg hβ
  have hc : cos β ≠ 0 := hβ.ne
  refine ⟨?_, ?_, rest_on_e2 β, rest_on_e3 β⟩
  · rw [field_factorization_general hβ.ne, habs, neg_smul, smul_neg]
  · rw [rest_on_space, show u = artanh (sin β) by rfl, cosh_artanh hmem, sinh_artanh hmem,
      abs_cos_of_sin_sq β, habs]
    simp only [smul_neg, neg_add, smul_add, smul_smul, neg_smul, neg_neg]
    have h1 : cos β * (1 / -cos β) = -1 := by field_simp [hc]
    have h2 : cos β * (sin β / -cos β) = -sin β := by field_simp [hc]
    rw [h1, h2]
    simp [neg_smul, one_smul]

/-- `H = Ω E` and `π = Ω p` put the mass shell in coordinate-time variables for
every nonzero signed `Ω` (both `Ω > 0` and `Ω < 0`). -/
lemma hamiltonian_shell {Ω c p m : ℝ} (hΩ : Ω ≠ 0) (hc : c ≠ 0) :
    let H := Ω * √(Ω ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4)
    (H / (Ω * c)) ^ 2 - (Ω * p) ^ 2 = (m * c) ^ 2 := by
  intro H
  have hH : H = Ω * √(Ω ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4) := rfl
  rw [hH]
  have hrad : 0 ≤ Ω ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4 := by positivity
  field_simp [hΩ, hc]
  have hsq : √(c ^ 2 * (Ω ^ 2 * p ^ 2 + c ^ 2 * m ^ 2)) ^ 2 =
      c ^ 2 * (Ω ^ 2 * p ^ 2 + c ^ 2 * m ^ 2) := by
    rw [sq_sqrt]
    positivity
  rw [hsq]
  ring

/-- A static `Ω` enters the coordinate energy only as a number. There is no time argument. -/
noncomputable def coordinateEnergy (Ω p m c : ℝ) : ℝ :=
  Ω * √(Ω ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4)

/-- For a photon (`m = 0`), the signed Hamiltonian is `Ω |Ω| |c| p` for any signed `Ω`. -/
lemma photon_reduced_signed {Ω c p : ℝ} (hp : 0 ≤ p) :
    Ω * √(Ω ^ 2 * c ^ 2 * p ^ 2) = Ω * |Ω| * |c| * p := by
  rw [show Ω ^ 2 * c ^ 2 * p ^ 2 = Ω ^ 2 * (c ^ 2 * p ^ 2) by ring,
    sqrt_mul (sq_nonneg Ω), sqrt_sq_eq_abs, sqrt_mul (sq_nonneg c), sqrt_sq_eq_abs, sqrt_sq hp]
  ring

lemma photon_reduced {Ω c p : ℝ} (hΩ : 0 ≤ Ω) (hp : 0 ≤ p) :
    Ω * √(Ω ^ 2 * c ^ 2 * p ^ 2) = Ω ^ 2 * |c| * p := by
  rw [photon_reduced_signed hp, abs_of_nonneg hΩ]
  ring

lemma energy_only_photon {Ω c p : ℝ} (_hΩ : 0 ≤ Ω) (hp : 0 ≤ p) :
    Ω * √(c ^ 2 * p ^ 2) = Ω * |c| * p := by
  rw [sqrt_mul (sq_nonneg c), sqrt_sq_eq_abs, sqrt_sq hp]
  ring

/-- Both inertial-energy branches `H_{σ_E} = σ_E Ω √(Ω² c² p² + m² c⁴)` (`σ_E² = 1`)
satisfy the exact same quadratic mass shell `(H/(Ω c))² - (Ω p)² = (m c)²` for every
nonzero signed `Ω`. In particular, a trajectory crossing a time-reversal barrier with
conserved coordinate-time energy `H` flips its inertial-energy sign `σ_E = sgn(H/Ω)`
while staying on the exact same mass shell. -/
lemma hamiltonian_shell_both_branches {σ_E Ω c p m : ℝ}
    (hσ : σ_E ^ 2 = 1) (hΩ : Ω ≠ 0) (hc : c ≠ 0) :
    let H := σ_E * Ω * √(Ω ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4)
    (H / (Ω * c)) ^ 2 - (Ω * p) ^ 2 = (m * c) ^ 2 := by
  intro H
  dsimp only [H]
  have hsq : √(c ^ 2 * (Ω ^ 2 * p ^ 2 + c ^ 2 * m ^ 2)) ^ 2 =
      c ^ 2 * (Ω ^ 2 * p ^ 2 + c ^ 2 * m ^ 2) := by
    rw [sq_sqrt]
    positivity
  field_simp [hΩ, hc]
  rw [hσ, hsq]
  ring

/-- A photon (`m = 0`) crossing time-reversal layers with conserved coordinate-time energy
`H = σ_H Ω² c p` (`σ_H² = 1`, `c > 0`, `p ≥ 0`) obeys the null mass shell `H² = Ω⁴ c² p²`
across both positive-time (`Ω > 0`) and negative-time (`Ω < 0`) layers, with `|H| = Ω² c p`
and inertial energy `E = H / Ω` reversing sign whenever `Ω` changes sign. -/
lemma photon_conserved_H_shell {σ_H Ω c p : ℝ}
    (hσ : σ_H ^ 2 = 1) (hc : 0 < c) (hp : 0 ≤ p) :
    let H := σ_H * Ω ^ 2 * c * p
    H ^ 2 = Ω ^ 4 * c ^ 2 * p ^ 2 ∧ |H| = Ω ^ 2 * c * p := by
  intro H
  dsimp only [H]
  have hσabs : |σ_H| = 1 := by
    have : |σ_H| ^ 2 = 1 ^ 2 := by rw [sq_abs, hσ]; norm_num
    have hnn : 0 ≤ |σ_H| := abs_nonneg _
    nlinarith
  constructor
  · calc (σ_H * Ω ^ 2 * c * p) ^ 2
        = σ_H ^ 2 * (Ω ^ 4 * c ^ 2 * p ^ 2) := by ring
      _ = 1 * (Ω ^ 4 * c ^ 2 * p ^ 2) := by rw [hσ]
      _ = Ω ^ 4 * c ^ 2 * p ^ 2 := by ring
  · rw [abs_mul, abs_mul, abs_mul, hσabs, abs_of_nonneg (sq_nonneg Ω),
      abs_of_pos hc, abs_of_nonneg hp]
    ring

/-- The image square is `cos² β` times the Minkowski square, which is the conformal shell. -/
lemma image_is_conformal (β t x y z : ℝ) :
    (-((t - x * sin β) ^ 2) + (-(t * sin β) + x) ^ 2 + (y * cos β) ^ 2 + (z * cos β) ^ 2) =
      cos β ^ 2 * (-(t * t) + x * x + y * y + z * z) :=
  rest_quadratic β t x y z

end DoubleSpacetimeTheory
