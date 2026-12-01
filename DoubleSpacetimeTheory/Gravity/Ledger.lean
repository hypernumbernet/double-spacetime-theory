import DoubleSpacetimeTheory.Gravity.Constitutive
import DoubleSpacetimeTheory.Kinematics.Effective
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# What the ledger depends on

The coordinate energy is a function of `Ω`, the momentum, the mass and `c`.
It reads `|p|`. It does not read a pressure, a null-energy density, or a vector
potential. The scalar part of the relative rotor depends on `α` and `θ`, and it
is not the field cosine `cos β`.
-/

set_option linter.unusedSimpArgs false

open Real

namespace DoubleSpacetimeTheory

lemma energy_of_speed {Ω p m c : ℝ} :
    coordinateEnergy Ω p m c = coordinateEnergy Ω |p| m c := by
  simp [coordinateEnergy, sq_abs]

/-- The rotor scalar at vanishing rapidity is `cos(θ/2)`, not the field cosine `cos θ`. -/
lemma rotor_scalar_not_field : scalarPart 0 π ≠ cos π := by
  simp [scalarPart, cosh_zero, sinh_zero, cos_pi_div_two, cos_pi]

/-- The same scalar depends on the rapidity as well as on the angle. -/
lemma rotor_scalar_depends_on_rapidity : scalarPart 0 0 ≠ scalarPart 1 0 := by
  simp [scalarPart, cosh_zero, sinh_zero, cos_zero, sin_zero]
  have h : (1 : ℝ) < cosh ((1 : ℝ) / 2) :=
    (one_lt_cosh (x := (1 : ℝ) / 2)).mpr (by norm_num)
  linarith

end DoubleSpacetimeTheory
