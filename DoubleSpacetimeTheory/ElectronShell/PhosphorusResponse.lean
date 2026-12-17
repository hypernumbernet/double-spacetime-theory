import DoubleSpacetimeTheory.ElectronShell.PhosphorusNeutral
import DoubleSpacetimeTheory.ElectronShell.SiliconResponse

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Phosphorus response

`α_h = 9 / (2 · 15⁴)` and the screened core `9 / ζ_*⁴` at `ζ_* = 235/16`.
Neutral `⁴S₃/₂` has Curie moment `15`. `P⁻` `³P₂` has `27/2`.
-/

namespace DoubleSpacetimeTheory

theorem phosphorus_polarizability_ladder :
    (9 : ℚ) / (2 * (15 : ℚ) ^ 4) = 9 / 101250 ∧
      (9 : ℚ) / (235 / 16) ^ 4 = 9 * 65536 / 235 ^ 4 ∧
      (9 : ℚ) / 101250 < 9 * 65536 / 235 ^ 4 := by
  norm_num

theorem phosphorus_neutral_and_anion_moments :
    (landeG 0 (3 / 2) (3 / 2)) ^ 2 * ((3 / 2 : ℚ) * (5 / 2)) = 15 ∧
      (landeG 1 1 2) ^ 2 * ((2 : ℚ) * 3) = 27 / 2 ∧
      (0 : ℚ) * ((0 : ℚ) + 1) + 4 * ((3 / 2) * (5 / 2)) = 15 := by
  unfold landeG
  norm_num

end DoubleSpacetimeTheory
