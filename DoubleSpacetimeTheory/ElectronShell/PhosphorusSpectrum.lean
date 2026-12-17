import DoubleSpacetimeTheory.ElectronShell.Phosphorus
import DoubleSpacetimeTheory.ElectronShell.SiliconSpectrum

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Phosphorus core spectrum: `P XIII` Hylleraas `1s²`

Exact moments of the 1-, 3-, and 6-term witnesses at `Z = 15`. The infinite-mass 6-term
ionization is about `2810.42 eV`. The ledger's `+ recoil` entry is `2810.367 eV`.
-/

open Real

namespace DoubleSpacetimeTheory

noncomputable abbrev pHyll3S : ℝ := 8685447 / 8000000
noncomputable abbrev pHyll3T : ℝ := 8511051 / 8000000
noncomputable abbrev pHyll3V : ℝ := -252593203 / 8000000
noncomputable abbrev pHyll3E : ℝ := -(pHyll3V ^ 2) / (4 * pHyll3T * pHyll3S)

noncomputable abbrev pHyll6S : ℝ := 4426887 / 4000000
noncomputable abbrev pHyll6T : ℝ := 4314051 / 4000000
noncomputable abbrev pHyll6V : ℝ := -12838917 / 400000
noncomputable abbrev pHyll6E : ℝ := -(pHyll6V ^ 2) / (4 * pHyll6T * pHyll6S)

theorem phosphorus_ion_hylleraas_1term_exact :
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wVol) = 1 ∧
    hyllQuadForm hyllBasis1 [1] hyllKinEntry = 1 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry (wPotZ 15)) = -235 / 8 ∧
    hyllQuadForm hyllBasis1 [1] hyllMPEntry = 0 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wR2) = 6 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wU2) = 6 ∧
    (15 : ℚ) - 5 / 16 = 235 / 16 ∧
    -((15 : ℚ) - 5 / 16) ^ 2 = -55225 / 256 ∧
    (6 : ℚ) / (235 / 16) ^ 2 = 1536 / 55225 ∧
    (-235 / 8 : ℚ) = -2 * (235 / 16) := by
  decide +kernel

theorem phosphorus_screened_singlet_minimum (ζ : ℝ) :
    ζ ^ 2 - 30 * ζ + (5 / 8) * ζ = (ζ - (235 / 16)) ^ 2 - (235 / 16) ^ 2 ∧
    -(235 / 16 : ℝ) ^ 2 ≤ ζ ^ 2 - 30 * ζ + (5 / 8) * ζ := by
  have h := helium_screened_singlet_variational_min (15 : ℝ) ζ
  have hz : (15 : ℝ) - 5 / 16 = 235 / 16 := by norm_num
  have h30 : 2 * (15 : ℝ) = 30 := by norm_num
  constructor
  · simpa [hz, h30] using h.1
  · simpa [hz, h30] using h.2.1

theorem phosphorus_ion_hylleraas_3term_exact :
    hyllQuadForm hyllBasis3 pHyllCoeffs3 (hyllWeightedEntry wVol) = 8685447 / 8000000 ∧
    hyllQuadForm hyllBasis3 pHyllCoeffs3 hyllKinEntry = 8511051 / 8000000 ∧
    hyllQuadForm hyllBasis3 pHyllCoeffs3 (hyllWeightedEntry (wPotZ 15)) = -252593203 / 8000000 := by
  decide +kernel

theorem phosphorus_ion_hylleraas_6term_exact :
    hyllQuadForm hyllBasis6 pHyllCoeffs6 (hyllWeightedEntry wVol) = 4426887 / 4000000 ∧
    hyllQuadForm hyllBasis6 pHyllCoeffs6 hyllKinEntry = 4314051 / 4000000 ∧
    hyllQuadForm hyllBasis6 pHyllCoeffs6 (hyllWeightedEntry (wPotZ 15)) = -12838917 / 400000 := by
  decide +kernel

theorem phosphorus_ion_hylleraas_ground_brackets :
    let I1 : ℝ := (26425 / 256 : ℝ) * hartree
    let I6 : ℝ := (-(225 / 2 : ℝ) - pHyll6E) * hartree
    (-215.77840 : ℝ) < pHyll3E ∧ pHyll3E < (-215.77839 : ℝ) ∧
      (-215.78095 : ℝ) < pHyll6E ∧ pHyll6E < (-215.78093 : ℝ) ∧
      2808.7 < I1 ∧ I1 < 2808.9 ∧
      2810.40 < I6 ∧ I6 < 2810.44 ∧
      6.46 < nist_P_I14 - I6 ∧ nist_P_I14 - I6 < 6.52 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [pHyll3E, pHyll3V, pHyll3T, pHyll3S]
  · norm_num [pHyll3E, pHyll3V, pHyll3T, pHyll3S]
  · norm_num [pHyll6E, pHyll6V, pHyll6T, pHyll6S]
  · norm_num [pHyll6E, pHyll6V, pHyll6T, pHyll6S]
  · norm_num [hartree, alpha, me, cLight, eCharge]
  · norm_num [hartree, alpha, me, cLight, eCharge]
  · norm_num [pHyll6E, pHyll6V, pHyll6T, pHyll6S, hartree, alpha, me, cLight, eCharge]
  · norm_num [pHyll6E, pHyll6V, pHyll6T, pHyll6S, hartree, alpha, me, cLight, eCharge]
  · norm_num [nist_P_I14, pHyll6E, pHyll6V, pHyll6T, pHyll6S, hartree, alpha, me, cLight, eCharge]
  · norm_num [nist_P_I14, pHyll6E, pHyll6V, pHyll6T, pHyll6S, hartree, alpha, me, cLight, eCharge]

end DoubleSpacetimeTheory
