import DoubleSpacetimeTheory.ElectronShell.Codata
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Shared shell arithmetic

Ionization-shift ratios and wavelength brackets used by every element.
Element files supply `Z` and the isotope mass; the identities live here.
-/

namespace DoubleSpacetimeTheory

/-- The seven rational identities for the first-order signed shifts at charge `Z`. -/
def ionShiftStatement (Z : ℚ) : Prop :=
  (4 : ℚ) * (1 / 2) * Z ^ 3 = 2 * Z ^ 3 ∧
    (2 * Z ^ 3) / (1 / 2) = 4 * Z ^ 3 ∧
    (2 * Z ^ 3) / 4 = Z ^ 3 / 2 ∧
    (2 * Z ^ 3) / 12 = Z ^ 3 / 6 ∧
    (4 * Z ^ 3) / (Z ^ 3 / 2) = 8 ∧
    (4 * Z ^ 3) / (Z ^ 3 / 6) = 24 ∧
    (Z ^ 3 / 2) / (Z ^ 3 / 6) = 3

/-- First-order signed shifts of `α³ m c²` at charge `Z` stand in the ratios `24 : 3 : 1`. -/
theorem ionShiftRatios (Z : ℚ) (hZ : Z ≠ 0) : ionShiftStatement Z := by
  have hZ3 : Z ^ 3 ≠ 0 := pow_ne_zero 3 hZ
  unfold ionShiftStatement
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ring
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · field_simp [hZ3]; ring
  · field_simp [hZ3]; ring
  · field_simp [hZ3]; ring

/-- Denominators `n³ (ℓ + 1/2)` on `1s`, `2s`, and `2p`, independent of `Z`. -/
theorem ionShiftLevelDenominators :
    ((1 : ℚ) ^ 3 * (1 / 2) = 1 / 2) ∧
      ((2 : ℚ) ^ 3 * (1 / 2) = 4) ∧
      ((2 : ℚ) ^ 3 * (3 / 2) = 12) := by
  norm_num

/-- `lam_lo < hc / (dE * ha) < lam_hi` from a Hartree bracket and an `hc` bracket.
`h1` and `h2` must use the same endpoint numerals as those brackets. -/
lemma wavelength_bounds
    {hc ha dE dE_lo dE_hi lam_lo lam_hi haLo haHi hcLo hcHi : ℝ}
    (hHa : haLo < ha ∧ ha < haHi) (hhc : hcLo < hc ∧ hc < hcHi)
    (hpos : 0 < dE_lo) (hlo : dE_lo < dE) (hhi : dE < dE_hi)
    (hlam_lo : 0 ≤ lam_lo)
    (h1 : lam_lo * (dE_hi * haHi) < hcLo)
    (h2 : hcHi < lam_hi * (dE_lo * haLo))
    (hHaLo : 0 < haLo) (hHcLo : 0 < hcLo) :
    lam_lo < hc / (dE * ha) ∧ hc / (dE * ha) < lam_hi := by
  obtain ⟨hHa_lo, hHa_hi⟩ := hHa
  obtain ⟨hhc_lo, hhc_hi⟩ := hhc
  have hdE_pos : 0 < dE := lt_trans hpos hlo
  have hHa_pos : 0 < ha := lt_trans hHaLo hHa_lo
  have hden : 0 < dE * ha := mul_pos hdE_pos hHa_pos
  have hprod_hi : dE * ha < dE_hi * haHi := by
    nlinarith [hhi, hHa_hi, hdE_pos, hHa_pos]
  have hprod_lo : dE_lo * haLo < dE * ha := by
    nlinarith [hpos, hlo, hHa_lo, hHaLo, hdE_pos]
  have hHcHi : 0 < hcHi := lt_trans hHcLo (lt_trans hhc_lo hhc_hi)
  have hlam_hi_pos : 0 < lam_hi :=
    pos_of_mul_pos_left (lt_trans hHcHi h2) (le_of_lt (mul_pos hpos hHaLo))
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hprod_hi.le hlam_lo) (lt_trans h1 hhc_lo)
  · rw [div_lt_iff₀ hden]
    exact lt_trans hhc_hi (lt_trans h2 (mul_lt_mul_of_pos_left hprod_lo hlam_hi_pos))

end DoubleSpacetimeTheory
