import DoubleSpacetimeTheory.ElectronShell.PhosphorusResponse
import DoubleSpacetimeTheory.ElectronShell.SiliconBonding

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Phosphorus bonding statistics

`³¹P` (`A + Z = 46`) is a composite boson. The cation `³¹P⁺` (`31 + 14 = 45`) is a fermion.
Odd `Z` flips the nuclear exchange parity relative to `(-1)^A`.
-/

namespace DoubleSpacetimeTheory

theorem phosphorus_composite_statistics :
    (31 + 15 = 46) ∧ ((-1 : ℤ) ^ (31 + 15) = 1) ∧
      (31 + 14 = 45) ∧ ((-1 : ℤ) ^ (31 + 14) = -1) ∧
      ((-1 : ℤ) ^ 31 = -1) ∧
      (-1 : ℤ) ^ (31 + 15) = -(-1 : ℤ) ^ 31 := by
  norm_num

end DoubleSpacetimeTheory
