import DoubleSpacetimeTheory.ElectronShell.Silicon
import DoubleSpacetimeTheory.ElectronShell.AluminiumSpectrum

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Silicon core spectrum: `Si XII` Hylleraas `1s²`

Exact rational moments of the screened 1-term monopole and of the paper's 3- and 6-term
Hylleraas witnesses for `Si¹²⁺` (`Z = 14`). Infinite-mass ionization brackets use `hartree`.
The paper's reduced-mass value `2432.795 eV` is the ledger entry; the gap proved here is the
infinite-mass 6-term deficit against `nist_Si_I13`.
-/

open Real

namespace DoubleSpacetimeTheory

noncomputable abbrev siHyll3S : ℝ := 4361179 / 4000000
noncomputable abbrev siHyll3T : ℝ := 853739 / 800000
noncomputable abbrev siHyll3V : ℝ := -472528869 / 16000000
noncomputable abbrev siHyll3E : ℝ := -(siHyll3V ^ 2) / (4 * siHyll3T * siHyll3S)

noncomputable abbrev siHyll6S : ℝ := 19049179 / 16000000
noncomputable abbrev siHyll6T : ℝ := 18109737 / 16000000
noncomputable abbrev siHyll6V : ℝ := -50852837 / 1600000
noncomputable abbrev siHyll6E : ℝ := -(siHyll6V ^ 2) / (4 * siHyll6T * siHyll6S)

/-- One-term screened monopole of `Si¹²⁺`: `ζ_* = 219/16`, `E₁ = -47961/256 Ha`. -/
theorem silicon_ion_hylleraas_1term_exact :
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wVol) = 1 ∧
    hyllQuadForm hyllBasis1 [1] hyllKinEntry = 1 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry (wPotZ 14)) = -219 / 8 ∧
    hyllQuadForm hyllBasis1 [1] hyllMPEntry = 0 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wR2) = 6 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wU2) = 6 ∧
    (14 : ℚ) - 5 / 16 = 219 / 16 ∧
    -((14 : ℚ) - 5 / 16) ^ 2 = -47961 / 256 ∧
    (6 : ℚ) / (219 / 16) ^ 2 = 1536 / 47961 ∧
    (-219 / 8 : ℚ) = -2 * (219 / 16) := by
  decide +kernel

/-- The screened singlet `E(ζ) = ζ² - 28 ζ + (5/8) ζ` at `Z = 14` is minimized at `ζ_* = 219/16`. -/
theorem silicon_screened_singlet_minimum (ζ : ℝ) :
    ζ ^ 2 - 28 * ζ + (5 / 8) * ζ = (ζ - (219 / 16)) ^ 2 - (219 / 16) ^ 2 ∧
    -(219 / 16 : ℝ) ^ 2 ≤ ζ ^ 2 - 28 * ζ + (5 / 8) * ζ := by
  have h := helium_screened_singlet_variational_min (14 : ℝ) ζ
  have hz : (14 : ℝ) - 5 / 16 = 219 / 16 := by norm_num
  have h28 : 2 * (14 : ℝ) = 28 := by norm_num
  constructor
  · simpa [hz, h28] using h.1
  · simpa [hz, h28] using h.2.1

/-- 3-term moments at `(1, 18/1000, 3/1000)`. -/
theorem silicon_ion_hylleraas_3term_exact :
    hyllQuadForm hyllBasis3 siHyllCoeffs3 (hyllWeightedEntry wVol) = 4361179 / 4000000 ∧
    hyllQuadForm hyllBasis3 siHyllCoeffs3 hyllKinEntry = 853739 / 800000 ∧
    hyllQuadForm hyllBasis3 siHyllCoeffs3 (hyllWeightedEntry (wPotZ 14)) = -472528869 / 16000000 := by
  decide +kernel

/-- 6-term moments at `(1, 31/1000, 3/1000, 5/1000, 2/1000, -3/1000)`. -/
theorem silicon_ion_hylleraas_6term_exact :
    hyllQuadForm hyllBasis6 siHyllCoeffs6 (hyllWeightedEntry wVol) = 19049179 / 16000000 ∧
    hyllQuadForm hyllBasis6 siHyllCoeffs6 hyllKinEntry = 18109737 / 16000000 ∧
    hyllQuadForm hyllBasis6 siHyllCoeffs6 (hyllWeightedEntry (wPotZ 14)) = -50852837 / 1600000 := by
  decide +kernel

/-- Virial energies and infinite-mass ionization. The 6-term value sits `4.81 eV` below
`nist_Si_I13`; the ledger's `+ recoil` entry is `2432.795 eV`. -/
theorem silicon_ion_hylleraas_ground_brackets :
    let I1 : ℝ := (22873 / 256 : ℝ) * hartree
    let I6 : ℝ := (-(196 / 2 : ℝ) - siHyll6E) * hartree
    (-187.40350 : ℝ) < siHyll3E ∧ siHyll3E < (-187.40349 : ℝ) ∧
      (-187.40535 : ℝ) < siHyll6E ∧ siHyll6E < (-187.40534 : ℝ) ∧
      2431.2 < I1 ∧ I1 < 2431.4 ∧
      2432.83 < I6 ∧ I6 < 2432.86 ∧
      4.79 < nist_Si_I13 - I6 ∧ nist_Si_I13 - I6 < 4.83 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [siHyll3E, siHyll3V, siHyll3T, siHyll3S]
  · norm_num [siHyll3E, siHyll3V, siHyll3T, siHyll3S]
  · norm_num [siHyll6E, siHyll6V, siHyll6T, siHyll6S]
  · norm_num [siHyll6E, siHyll6V, siHyll6T, siHyll6S]
  · norm_num [hartree, alpha, me, cLight, eCharge]
  · norm_num [hartree, alpha, me, cLight, eCharge]
  · norm_num [siHyll6E, siHyll6V, siHyll6T, siHyll6S, hartree, alpha, me, cLight, eCharge]
  · norm_num [siHyll6E, siHyll6V, siHyll6T, siHyll6S, hartree, alpha, me, cLight, eCharge]
  · norm_num [nist_Si_I13, siHyll6E, siHyll6V, siHyll6T, siHyll6S, hartree, alpha, me, cLight, eCharge]
  · norm_num [nist_Si_I13, siHyll6E, siHyll6V, siHyll6T, siHyll6S, hartree, alpha, me, cLight, eCharge]

end DoubleSpacetimeTheory
