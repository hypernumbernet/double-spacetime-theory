import DoubleSpacetimeTheory.ElectronShell.SiliconNeutral
import DoubleSpacetimeTheory.ElectronShell.AluminiumResponse

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Silicon response: polarizability ladder and the uncoupled `³P` limit

`α_h = 9 / (2 Z⁴)` and the screened core `9 / ζ_*⁴` at `ζ_* = 219/16`.
The uncoupled high-temperature limit of `³P` is `L(L+1) + 4 S(S+1) = 10`;
`Si⁻` `⁴S₃/₂` is the Curie value `15`. The `2/3` Zeeman matrix element is not derived here.
-/

namespace DoubleSpacetimeTheory

theorem silicon_polarizability_ladder :
    (9 : ℚ) / (2 * (14 : ℚ) ^ 4) = 9 / 76832 ∧
      (9 : ℚ) / (219 / 16) ^ 4 = 9 * 65536 / 219 ^ 4 ∧
      (9 : ℚ) / 76832 < 9 * 65536 / 219 ^ 4 := by
  norm_num

/-- Uncoupled `³P` (`L = 1`, `S = 1`) is `10`. `J = 0` has moment `0`. `Si⁻` `⁴S` is `15`. -/
theorem silicon_uncoupled_and_anion_moments :
    (1 : ℚ) * (1 + 1) + 4 * (1 * (1 + 1)) = 10 ∧
      (0 : ℚ) = 0 ∧
      (landeG 0 (3 / 2) (3 / 2)) ^ 2 * ((3 / 2 : ℚ) * (5 / 2)) = 15 ∧
      (0 : ℚ) * ((0 : ℚ) + 1) + 4 * ((3 / 2) * (5 / 2)) = 15 := by
  refine ⟨by norm_num, rfl, ?_, by norm_num⟩
  unfold landeG
  norm_num

end DoubleSpacetimeTheory
