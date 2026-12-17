import DoubleSpacetimeTheory.ElectronShell.SiliconResponse
import DoubleSpacetimeTheory.ElectronShell.AluminiumBonding

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Silicon bonding: tetrahedral angle and composite statistics

The four vectors `(1,1,1)`, `(1,-1,-1)`, `(-1,1,-1)`, `(-1,-1,1)` have squared length `3`
and mutual dot product `-1`, so `cos θ = -1/3`.
`²⁸Si` and `³⁰Si` are composite bosons; `²⁹Si` is a composite fermion.
-/

namespace DoubleSpacetimeTheory

theorem silicon_tetrahedral_angle :
    ((1 : ℚ) * 1 + 1 * 1 + 1 * 1) = 3 ∧
      ((1 : ℚ) * 1 + 1 * -1 + 1 * -1) = -1 ∧
      ((1 : ℚ) * -1 + 1 * 1 + 1 * -1) = -1 ∧
      ((1 : ℚ) * -1 + 1 * -1 + 1 * 1) = -1 ∧
      ((1 : ℚ) * -1 + -1 * 1 + -1 * -1) = -1 ∧
      ((1 : ℚ) * -1 + -1 * -1 + -1 * 1) = -1 ∧
      (-1 : ℚ) * -1 + -1 * 1 + 1 * -1 = -1 ∧
      (-1 : ℚ) / 3 = -1 / 3 := by
  norm_num

/-- `A + Z` exchange parity. Odd `Z` does not flip these three: `28+14`, `29+14`, `30+14`. -/
theorem silicon_composite_statistics :
    (28 + 14 = 42) ∧ ((-1 : ℤ) ^ (28 + 14) = 1) ∧
      (29 + 14 = 43) ∧ ((-1 : ℤ) ^ (29 + 14) = -1) ∧
      (30 + 14 = 44) ∧ ((-1 : ℤ) ^ (30 + 14) = 1) := by
  norm_num

end DoubleSpacetimeTheory
