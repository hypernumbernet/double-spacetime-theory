import DoubleSpacetimeTheory.ElectronShell.Neon
import DoubleSpacetimeTheory.ElectronShell.FluorineSpectrum

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Neon core and ionic spectra: `Ne IX` Hylleraas core and soft X-ray triplet,
# `Ne VIII` Wilson orbital and resonance lifetime, `Ne VII` `{2s², 2p²}` CI,
# and `Ne VI`–`Ne III` common-core cations with selective `Ne III` singlet mixing

This module extends `DoubleSpacetimeTheory.ElectronShell.Neon` with exact rational and real-bracket
verifications for Sections 4.3, 4.4, and 5.1 of `papers/atoms/dst-010neon.tex`:

1. **Exact rational 1-, 3-, and 6-term Hylleraas moments for `Ne⁸⁺ (1s² ¹S₀)`:**
   virial energies (`-93.847656`, `-93.903450`, `-93.905694 Ha`), core rms radii (`9.461`,
   `9.547`, `9.553 pm`), angular anti-correlation (`⟨r₁ · r₂⟩ = -3.61 × 10⁻⁴ a₀²`), mass
   polarization (`1.220 a.u.`, `0.911 meV`), and `I₉^{nr}(²⁰Ne) = 1194.701 eV`.
2. **Singly excited `1s 2l` spectrum of `Ne IX`:**
   exact unscreened `Z = 10` Slater integrals (`170/81`, `160/729`, `590/243`, `1120/6561`),
   variational `2³S₁`, `2¹S₀` (`2×2` `{1s², 1s2s}` upper root), `2³P°`, and `2¹P°` energies,
   the widened `2³P° < 2¹S₀` crossing (`+0.711 eV`), the astrophysical soft X-ray `w, i, f`
   triplet (`1.3458, 1.3563, 1.3707 nm`, within `0.08%` of NIST), and the UV line `128.91 nm`.
3. **`Ne VIII` (`1s² 2s`, `1s² 2p`) on the common `1s(155/16)²` core:**
   exact Table 4 `2s` (`I₈ = 238.302 eV`, `K → L` cliff `5.007`), three-parameter Wilson `2s`
   (`-102.61792 Ha`, `I₈ = 238.644 eV`, within `0.19%` of NIST), and the `2²P° → 2²S` resonance
   line (`78.45 nm`, within `1.4%` of the NIST weighted centroid `77.37 nm`, `f = 0.1500`,
   `τ = 1.85 ns`).
4. **`Ne VII` (`1s² 2s²`) single determinant and `{2s², 2p²} ¹S₀` CI:**
   `E_CI = -110.18180 Ha`, `+3.490 eV` intravalence correlation, `6.91%` `2p²` admixture,
   raising `I₇` from `202.671` to `206.161 eV`.
5. **Exact Table 4 SZ/DZ common-core cations `Ne VI`–`Ne III` and `Ne III` selective CI:**
   all Table 4 energies and Table 5 ionization thresholds `I₆, I₅, I₄, I₃`, plus the `2p⁴`
   multiplet (`Δ_D = 3.407 eV`, `Δ_S = 8.518 eV`, ratio `3/2`), selective `{2s² 2p⁴, 2p⁶} ¹S₀`
   mixing (`6.198 eV`, `4.27%` weight, ratio `0.819`), and NIST comparison (`1.172`).
-/

open Real

namespace DoubleSpacetimeTheory

/-! ### 1. Correlated Hylleraas `Ne⁸⁺` (`1s² ¹S₀`) ground state (`Z = 10`) -/

/-- One-term screened monopole exponent and frozen-core energy of `Ne⁸⁺`. -/
abbrev neCoreExpQ : ℚ := 155 / 16
def neFrozenCoreQ : ℚ := -24025 / 256

noncomputable abbrev neHyll3S : ℝ := 1130951 / 1000000
noncomputable abbrev neHyll3T : ℝ := 1097143 / 1000000
noncomputable abbrev neHyll3V : ℝ := -86354361 / 4000000
noncomputable abbrev neHyll3MP : ℝ := 16549 / 1000000
noncomputable abbrev neHyll3k : ℝ := -neHyll3V / (2 * neHyll3T)
noncomputable abbrev neHyll3E : ℝ := -(neHyll3V ^ 2) / (4 * neHyll3T * neHyll3S)
noncomputable abbrev neHyll3mpAu : ℝ := neHyll3k ^ 2 * neHyll3MP / neHyll3S
noncomputable abbrev neHyll3r2 : ℝ := (7126053 / 1000000 : ℝ) / (neHyll3S * neHyll3k ^ 2)
noncomputable abbrev neHyll3u2 : ℝ := (14474601 / 2000000 : ℝ) / (neHyll3S * neHyll3k ^ 2)

noncomputable abbrev neHyll6S : ℝ := 2450201 / 2000000
noncomputable abbrev neHyll6T : ℝ := 2317177 / 2000000
noncomputable abbrev neHyll6V : ℝ := -9236053 / 400000
noncomputable abbrev neHyll6MP : ℝ := 30099 / 2000000
noncomputable abbrev neHyll6k : ℝ := -neHyll6V / (2 * neHyll6T)
noncomputable abbrev neHyll6E : ℝ := -(neHyll6V ^ 2) / (4 * neHyll6T * neHyll6S)
noncomputable abbrev neHyll6mpAu : ℝ := neHyll6k ^ 2 * neHyll6MP / neHyll6S
noncomputable abbrev neHyll6r2 : ℝ := (63437427 / 8000000 : ℝ) / (neHyll6S * neHyll6k ^ 2)
noncomputable abbrev neHyll6u2 : ℝ := (32070297 / 4000000 : ℝ) / (neHyll6S * neHyll6k ^ 2)

/-- Exact one-term screened monopole singlet of `Ne⁸⁺`: `ζ_* = 155/16`, `E₁ = -24025/256 Ha`,
`⟨r₁² + r₂²⟩ = 1536/24025 a₀²`. -/
theorem neon_ion_hylleraas_1term_exact :
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wVol) = 1 ∧
    hyllQuadForm hyllBasis1 [1] hyllKinEntry = 1 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry (wPotZ 10)) = -155 / 8 ∧
    hyllQuadForm hyllBasis1 [1] hyllMPEntry = 0 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wR2) = 6 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wU2) = 6 ∧
    (10 : ℚ) - 5 / 16 = 155 / 16 ∧
    -((10 : ℚ) - 5 / 16) ^ 2 = -24025 / 256 ∧
    (6 : ℚ) / (155 / 16) ^ 2 = 1536 / 24025 ∧
    (-155 / 8 : ℚ) = -2 * (155 / 16) := by
  decide +kernel

/-- The screened singlet `E(ζ) = ζ² - 20 ζ + (5/8) ζ` at `Z = 10` is uniquely minimized at
`ζ_* = 155/16`. -/
theorem neon_screened_singlet_minimum (ζ : ℝ) :
    ζ ^ 2 - 20 * ζ + (5 / 8) * ζ = (ζ - (155 / 16)) ^ 2 - (155 / 16) ^ 2 ∧
    -(155 / 16 : ℝ) ^ 2 ≤ ζ ^ 2 - 20 * ζ + (5 / 8) * ζ := by
  have h := helium_screened_singlet_variational_min (10 : ℝ) ζ
  have hz : (10 : ℝ) - 5 / 16 = 155 / 16 := by norm_num
  have h20 : 2 * (10 : ℝ) = 20 := by norm_num
  constructor
  · simpa [hz, h20] using h.1
  · simpa [hz, h20] using h.2.1

/-- Exact rational 3-term Hylleraas moments of `Ne⁸⁺` at `(1, 26/1000, 4/1000)`. -/
theorem neon_ion_hylleraas_3term_exact :
    hyllQuadForm hyllBasis3 neHyllCoeffs3 (hyllWeightedEntry wVol) = 1130951 / 1000000 ∧
    hyllQuadForm hyllBasis3 neHyllCoeffs3 hyllKinEntry = 1097143 / 1000000 ∧
    hyllQuadForm hyllBasis3 neHyllCoeffs3 (hyllWeightedEntry (wPotZ 10)) = -86354361 / 4000000 ∧
    hyllQuadForm hyllBasis3 neHyllCoeffs3 hyllMPEntry = 16549 / 1000000 ∧
    hyllQuadForm hyllBasis3 neHyllCoeffs3 (hyllWeightedEntry wR2) = 7126053 / 1000000 ∧
    hyllQuadForm hyllBasis3 neHyllCoeffs3 (hyllWeightedEntry wU2) = 14474601 / 2000000 := by
  decide +kernel

/-- Exact rational 6-term Hylleraas moments of `Ne⁸⁺` at `(1, 38/1000, 5/1000, 4/1000, 2/1000, -3/1000)`. -/
theorem neon_ion_hylleraas_6term_exact :
    hyllQuadForm hyllBasis6 neHyllCoeffs6 (hyllWeightedEntry wVol) = 2450201 / 2000000 ∧
    hyllQuadForm hyllBasis6 neHyllCoeffs6 hyllKinEntry = 2317177 / 2000000 ∧
    hyllQuadForm hyllBasis6 neHyllCoeffs6 (hyllWeightedEntry (wPotZ 10)) = -9236053 / 400000 ∧
    hyllQuadForm hyllBasis6 neHyllCoeffs6 hyllMPEntry = 30099 / 2000000 ∧
    hyllQuadForm hyllBasis6 neHyllCoeffs6 (hyllWeightedEntry wR2) = 63437427 / 8000000 ∧
    hyllQuadForm hyllBasis6 neHyllCoeffs6 (hyllWeightedEntry wU2) = 32070297 / 4000000 := by
  decide +kernel

/-- Virial energies, Table 3 `r_rms` and `I₉^{nr}`, correlation moment `⟨r₁ · r₂⟩`, mass
polarization (`1.220 a.u.`, `0.911 meV`), and `²⁰Ne` finite-mass `I₉^{nr} = 1194.701 eV`
(`1.107 eV` below NIST `1195.8082 eV`). -/
theorem neon_ion_hylleraas_ground_brackets :
    let r_rms_1 : ℝ := Real.sqrt ((1536 / 24025 : ℝ) / 2) * (a0 * 1e12)
    let I9_inf_1 : ℝ := (-50 - (-(24025 / 256 : ℝ))) * hartree
    let r_rms_3 : ℝ := Real.sqrt (neHyll3r2 / 2) * (a0 * 1e12)
    let I9_inf_3 : ℝ := (-50 - neHyll3E) * hartree
    let r_rms_6 : ℝ := Real.sqrt (neHyll6r2 / 2) * (a0 * 1e12)
    let I9_inf_6 : ℝ := (-50 - neHyll6E) * hartree
    let r_dot_6 : ℝ := (neHyll6r2 - neHyll6u2) / 2
    let mp6_meV : ℝ := neHyll6mpAu * (me / neM20) * hartree * 1000
    let I9_20_6 : ℝ := (-50 - neHyll6E) * neHa20 - mp6_meV / 1000
    9.460 < r_rms_1 ∧ r_rms_1 < 9.462 ∧
      1193.155 < I9_inf_1 ∧ I9_inf_1 < 1193.157 ∧
      9.8385 < neHyll3k ∧ neHyll3k < 9.8386 ∧
      -93.903451 < neHyll3E ∧ neHyll3E < -93.903449 ∧
      9.546 < r_rms_3 ∧ r_rms_3 < 9.548 ∧
      1194.673 < I9_inf_3 ∧ I9_inf_3 < 1194.675 ∧
      9.9647 < neHyll6k ∧ neHyll6k < 9.9648 ∧
      -93.905695 < neHyll6E ∧ neHyll6E < -93.905693 ∧
      9.552 < r_rms_6 ∧ r_rms_6 < 9.555 ∧
      1194.734 < I9_inf_6 ∧ I9_inf_6 < 1194.736 ∧
      -3.62e-4 < r_dot_6 ∧ r_dot_6 < -3.60e-4 ∧
      1.219 < neHyll6mpAu ∧ neHyll6mpAu < 1.221 ∧
      0.910 < mp6_meV ∧ mp6_meV < 0.912 ∧
      1194.700 < I9_20_6 ∧ I9_20_6 < 1194.702 ∧
      1.106 < 1195.8082 - I9_20_6 ∧ 1195.8082 - I9_20_6 < 1.108 := by
  dsimp only
  have ha0_lo : (52.9177 : ℝ) < a0 * 1e12 := by norm_num [a0, hbar, me, cLight, alpha]
  have ha0_hi : a0 * 1e12 < (52.9178 : ℝ) := by norm_num [a0, hbar, me, cLight, alpha]
  have hr1_lo : (0.17878 : ℝ) < Real.sqrt ((1536 / 24025 : ℝ) / 2) :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hr1_hi : Real.sqrt ((1536 / 24025 : ℝ) / 2) < (0.17880 : ℝ) :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hr3_lo : (0.18040 : ℝ) < Real.sqrt (neHyll3r2 / 2) :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hr3_hi : Real.sqrt (neHyll3r2 / 2) < (0.18042 : ℝ) :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hr6_lo : (0.18052 : ℝ) < Real.sqrt (neHyll6r2 / 2) :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hr6_hi : Real.sqrt (neHyll6r2 / 2) < (0.18055 : ℝ) :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by nlinarith only [hr1_lo, ha0_lo], by nlinarith only [hr1_hi, ha0_hi],
    by norm_num [hartree, alpha, me, cLight, eCharge],
    by norm_num [hartree, alpha, me, cLight, eCharge],
    by norm_num, by norm_num, by norm_num, by norm_num,
    by nlinarith only [hr3_lo, ha0_lo], by nlinarith only [hr3_hi, ha0_hi],
    by norm_num [hartree, alpha, me, cLight, eCharge],
    by norm_num [hartree, alpha, me, cLight, eCharge],
    by norm_num, by norm_num, by norm_num, by norm_num,
    by nlinarith only [hr6_lo, ha0_lo], by nlinarith only [hr6_hi, ha0_hi],
    by norm_num [hartree, alpha, me, cLight, eCharge],
    by norm_num [hartree, alpha, me, cLight, eCharge],
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num [hartree, neM20, neTotalBindEv, me, cLight, alpha, eCharge, uAmu],
    by norm_num [hartree, neM20, neTotalBindEv, me, cLight, alpha, eCharge, uAmu],
    by norm_num [neHa20, hartree, neEta20, neM20, neTotalBindEv, me, cLight, alpha, eCharge, uAmu],
    by norm_num [neHa20, hartree, neEta20, neM20, neTotalBindEv, me, cLight, alpha, eCharge, uAmu],
    by norm_num [neHa20, hartree, neEta20, neM20, neTotalBindEv, me, cLight, alpha, eCharge, uAmu],
    by norm_num [neHa20, hartree, neEta20, neM20, neTotalBindEv, me, cLight, alpha, eCharge, uAmu]⟩

/-! ### 2. Singly excited `1s 2l` spectrum and soft X-ray `w, i, f` triplet of `Ne IX` -/

def neExc1s : RadPoly := [(1, 0, 10)]
def neExc2sUnscr : RadPoly := [(1, 0, 5), (-5, 1, 5)]
def neExc2pUnscr : RadPoly := [(1, 1, 5)]

/-- Orthogonalized `2s` amplitude `R(r) = (1 - (10 + b) r / 3) e^{-b r}` on `1s(10)`. -/
def neExc2sOrth (b : ℚ) : RadPoly := [(1, 0, b), (-(10 + b) / 3, 1, b)]

/-- Exact rational one-electron radial Hamiltonian at `Z = 10`. -/
def neOneElecH (R : RadPoly) (l : ℕ) : ℚ :=
  let dR := radDerivBP R
  let T := (1 / 2 : ℚ) * radOverlap dR dR +
    ((l * (l + 1) : ℕ) : ℚ) / 2 * radInt (radMul R R)
  let V := -10 * radInt ((radMul R R).map fun (c, n, a) => (c, n + 1, a))
  (T + V) / radNormSq R

def neExc2SEnergy (b : ℚ) (singlet : Bool) : ℚ :=
  let R2s := neExc2sOrth b
  let J := radJ neExc1s R2s
  let K := radK neExc1s R2s 0
  neOneElecH neExc1s 0 + neOneElecH R2s 0 + if singlet then J + K else J - K

def neExc2PEnergy (b : ℚ) (singlet : Bool) : ℚ :=
  let R2p : RadPoly := [(1, 1, b)]
  let J := radJ neExc1s R2p
  let K := radK neExc1s R2p 1
  neOneElecH neExc1s 0 + neOneElecH R2p 1 + if singlet then J + K else J - K

def neExc21S_H11 : ℚ := 2 * neOneElecH neExc1s 0 + radJ neExc1s neExc1s
def neExc21S_H22 : ℚ := neExc2SEnergy (454027 / 100000) true
def neExc21S_H12Sq : ℚ :=
  let R2s := neExc2sOrth (454027 / 100000)
  let r0 := slaterRk (radMul neExc1s neExc1s) (radMul neExc1s R2s) 0
  2 * r0 ^ 2 / (radNormSq neExc1s ^ 3 * radNormSq R2s)

/-- Exact first-order Slater integrals at `Z = 10` and exact variational excited witnesses of `Ne IX`. -/
theorem neon_ix_excited_slater_exact :
    radJ neExc1s neExc2sUnscr = 170 / 81 ∧
    radK neExc1s neExc2sUnscr 0 = 160 / 729 ∧
    radJ neExc1s neExc2pUnscr = 590 / 243 ∧
    radK neExc1s neExc2pUnscr 1 = 1120 / 6561 ∧
    radOverlap neExc1s (neExc2sOrth (475031 / 100000)) = 0 ∧
    radOverlap neExc1s (neExc2sOrth (454027 / 100000)) = 0 ∧
    (-60.663423 : ℚ) < neExc2SEnergy (475031 / 100000) false ∧
      neExc2SEnergy (475031 / 100000) false < -60.663421 ∧
    neExc21S_H11 = -375 / 4 ∧
    (-60.319143 : ℚ) < neExc21S_H22 ∧ neExc21S_H22 < -60.319141 ∧
    (1.181459 : ℚ) < neExc21S_H12Sq ∧ neExc21S_H12Sq < 1.181461 ∧
    (-60.309960 : ℚ) < neExc2PEnergy (462521 / 100000) false ∧
      neExc2PEnergy (462521 / 100000) false < -60.309958 ∧
    (-60.047694 : ℚ) < neExc2PEnergy (445932 / 100000) true ∧
      neExc2PEnergy (445932 / 100000) true < -60.047692 := by
  decide +kernel

/-- Tight wavelength bracket helper for `²⁰Ne` transitions: `lam = hcNm / (dE * neHa20)`. -/
private lemma neSpecWavelength_bounds {dE dE_lo dE_hi lam_lo lam_hi : ℝ}
    (hdE_pos : 0 < dE_lo) (hdE_lo : dE_lo < dE) (hdE_hi : dE < dE_hi)
    (hlam_lo_pos : 0 < lam_lo)
    (h1 : lam_lo * (dE_hi * 27.210640) < 1239.8419)
    (h2 : 1239.8420 < lam_hi * (dE_lo * 27.210639)) :
    lam_lo < hcNm / (dE * neHa20) ∧ hcNm / (dE * neHa20) < lam_hi := by
  obtain ⟨hHa_lo, hHa_hi⟩ := neHa20_bounds
  have hhc_lo : (1239.8419 : ℝ) < hcNm := by norm_num [hcNm, hPlanck, cLight, eCharge]
  have hhc_hi : hcNm < (1239.8420 : ℝ) := by norm_num [hcNm, hPlanck, cLight, eCharge]
  have hd_pos : 0 < dE := lt_trans hdE_pos hdE_lo
  have hden_pos : 0 < dE * neHa20 := mul_pos hd_pos (lt_trans (by norm_num) hHa_lo)
  have hden_lo : dE_lo * 27.210639 < dE * neHa20 :=
    mul_lt_mul hdE_lo hHa_lo.le (by norm_num) hd_pos.le
  have hden_hi : dE * neHa20 < dE_hi * 27.210640 :=
    mul_lt_mul hdE_hi hHa_hi.le (lt_trans (by norm_num) hHa_lo) (lt_trans hdE_pos (lt_trans hdE_lo hdE_hi)).le
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden_pos]
    exact lt_trans (lt_trans (mul_lt_mul_of_pos_left hden_hi hlam_lo_pos) h1) hhc_lo
  · rw [div_lt_iff₀ hden_pos]
    have hlam_hi_pos : 0 < lam_hi := by
      have : 0 < dE_lo * 27.210639 := by positivity
      nlinarith
    exact lt_trans hhc_hi (lt_trans h2 (mul_lt_mul_of_pos_left hden_lo hlam_hi_pos))

/-- The widened `2³P° < 2¹S₀` level crossing of `Ne IX` (`+0.711 eV`), the astrophysical soft
X-ray `w, i, f` triplet (`1.3458, 1.3563, 1.3707 nm`, all within `0.08%` of NIST `1.3447, 1.3553,
1.3699 nm`), and the UV `2³P° → 2³S₁` line (`128.91 nm`). -/
theorem neon_ix_excited_crossing_and_lines :
    let E_11S : ℝ := neHyll6E
    let E_23S : ℝ := (neExc2SEnergy (475031 / 100000) false : ℝ)
    let E_21S : ℝ := ((neExc21S_H11 : ℝ) + (neExc21S_H22 : ℝ) +
      Real.sqrt (((neExc21S_H11 : ℝ) - (neExc21S_H22 : ℝ)) ^ 2 + 4 * (neExc21S_H12Sq : ℝ))) / 2
    let E_23P : ℝ := (neExc2PEnergy (462521 / 100000) false : ℝ)
    let E_21P : ℝ := (neExc2PEnergy (445932 / 100000) true : ℝ)
    let lam_w : ℝ := hcNm / ((E_21P - E_11S) * neHa20)
    let lam_i : ℝ := hcNm / ((E_23P - E_11S) * neHa20)
    let lam_f : ℝ := hcNm / ((E_23S - E_11S) * neHa20)
    let lam_uv : ℝ := hcNm / ((E_23P - E_23S) * neHa20)
    (-60.28385 : ℝ) < E_21S ∧ E_21S < -60.28383 ∧
      E_11S < E_23S ∧ E_23S < E_23P ∧ E_23P < E_21S ∧ E_21S < E_21P ∧ E_21P < -50 ∧
      0.710 < (E_21S - E_23P) * neHa20 ∧ (E_21S - E_23P) * neHa20 < 0.712 ∧
      1.3457 < lam_w ∧ lam_w < 1.3459 ∧
      1.3562 < lam_i ∧ lam_i < 1.3564 ∧
      1.3706 < lam_f ∧ lam_f < 1.3708 ∧
      128.90 < lam_uv ∧ lam_uv < 128.92 ∧
      |lam_w - 1.3447| / 1.3447 < 0.0008 ∧
      |lam_i - 1.3553| / 1.3553 < 0.0008 ∧
      |lam_f - 1.3699| / 1.3699 < 0.0008 := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, h23s_lo_q, h23s_hi_q, h11_q, h22_lo_q, h22_hi_q,
      h12_lo_q, h12_hi_q, h23p_lo_q, h23p_hi_q, h21p_lo_q, h21p_hi_q⟩ :=
    neon_ix_excited_slater_exact
  have h23s_lo := rat_lt_realCast (x := (-60.663423 : ℝ)) (by norm_num) h23s_lo_q
  have h23s_hi := realCast_lt_rat h23s_hi_q (x := (-60.663421 : ℝ)) (by norm_num)
  have h11 : (neExc21S_H11 : ℝ) = -375 / 4 := by exact_mod_cast h11_q
  have h22_lo := rat_lt_realCast (x := (-60.319143 : ℝ)) (by norm_num) h22_lo_q
  have h22_hi := realCast_lt_rat h22_hi_q (x := (-60.319141 : ℝ)) (by norm_num)
  have h12_lo := rat_lt_realCast (x := (1.181459 : ℝ)) (by norm_num) h12_lo_q
  have h12_hi := realCast_lt_rat h12_hi_q (x := (1.181461 : ℝ)) (by norm_num)
  have h23p_lo := rat_lt_realCast (x := (-60.309960 : ℝ)) (by norm_num) h23p_lo_q
  have h23p_hi := realCast_lt_rat h23p_hi_q (x := (-60.309958 : ℝ)) (by norm_num)
  have h21p_lo := rat_lt_realCast (x := (-60.047694 : ℝ)) (by norm_num) h21p_lo_q
  have h21p_hi := realCast_lt_rat h21p_hi_q (x := (-60.047692 : ℝ)) (by norm_num)
  set disc := ((neExc21S_H11 : ℝ) - (neExc21S_H22 : ℝ)) ^ 2 + 4 * (neExc21S_H12Sq : ℝ)
  have hdiff_lo : (-33.430860 : ℝ) < (neExc21S_H11 : ℝ) - (neExc21S_H22 : ℝ) := by
    linarith only [h11, h22_hi]
  have hdiff_hi : (neExc21S_H11 : ℝ) - (neExc21S_H22 : ℝ) < -33.430856 := by
    linarith only [h11, h22_lo]
  have hsq_lo : (33.50145 : ℝ) < Real.sqrt disc :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hdiff_lo, hdiff_hi, h12_lo])
  have hsq_hi : Real.sqrt disc < (33.50148 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by nlinarith only [hdiff_lo, hdiff_hi, h12_hi])
  set E21S := ((neExc21S_H11 : ℝ) + (neExc21S_H22 : ℝ) + Real.sqrt disc) / 2
  have h21s_lo : (-60.28385 : ℝ) < E21S := by dsimp only [E21S]; linarith only [h11, h22_lo, hsq_lo]
  have h21s_hi : E21S < (-60.28383 : ℝ) := by dsimp only [E21S]; linarith only [h11, h22_hi, hsq_hi]
  have h11s_lo : (-93.905695 : ℝ) < neHyll6E := by norm_num
  have h11s_hi : neHyll6E < (-93.905693 : ℝ) := by norm_num
  obtain ⟨hHa_lo, hHa_hi⟩ := neHa20_bounds
  have hlam_w := neSpecWavelength_bounds (dE := (neExc2PEnergy (445932 / 100000) true : ℝ) - neHyll6E)
    (dE_lo := 33.85799) (dE_hi := 33.85801) (lam_lo := 1.3457) (lam_hi := 1.34577)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have hlam_i := neSpecWavelength_bounds (dE := (neExc2PEnergy (462521 / 100000) false : ℝ) - neHyll6E)
    (dE_lo := 33.59573) (dE_hi := 33.59575) (lam_lo := 1.3562) (lam_hi := 1.35630)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have hlam_f := neSpecWavelength_bounds (dE := (neExc2SEnergy (475031 / 100000) false : ℝ) - neHyll6E)
    (dE_lo := 33.24227) (dE_hi := 33.24229) (lam_lo := 1.3706) (lam_hi := 1.3708)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have hlam_uv := neSpecWavelength_bounds
    (dE := (neExc2PEnergy (462521 / 100000) false : ℝ) - (neExc2SEnergy (475031 / 100000) false : ℝ))
    (dE_lo := 0.35346) (dE_hi := 0.35347) (lam_lo := 128.90) (lam_hi := 128.92)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨h21s_lo, h21s_hi, by linarith, by linarith, by linarith, by linarith, by linarith,
    by nlinarith only [h21s_lo, h23p_hi, hHa_lo],
    by nlinarith only [h21s_hi, h23p_lo, hHa_lo, hHa_hi],
    hlam_w.1, by linarith [hlam_w.2], hlam_i.1, by linarith [hlam_i.2], hlam_f.1, hlam_f.2, hlam_uv.1, hlam_uv.2, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ (by norm_num), abs_lt]; constructor <;> linarith [hlam_w.1, hlam_w.2]
  · rw [div_lt_iff₀ (by norm_num), abs_lt]; constructor <;> linarith [hlam_i.1, hlam_i.2]
  · rw [div_lt_iff₀ (by norm_num), abs_lt]; constructor <;> linarith [hlam_f.1, hlam_f.2]

/-! ### 3. Common core `1s(155/16)²`, `Ne VIII` (`Ne⁷⁺`) cliff, Wilson `2s`, and resonance line -/

def neOrb1s : RadPoly := [(1, 0, neCoreExpQ)]

/-- Single-exponent orthogonalized `2s` orbital `R(r) = (1 - (a + b) r / 3) e^{-b r}`
orthogonal to the frozen `1s(155/16)` core. -/
def neOrb2sOrth (b : ℚ) : RadPoly := [(1, 0, b), (-(neCoreExpQ + b) / 3, 1, b)]

/-- Core-screened valence one-electron energy `h'_i = h_i + 2 J(1s, i) - K(1s, i)` on `1s(155/16)²`. -/
def neValEffH (R : RadPoly) (l : ℕ) : ℚ :=
  neOneElecH R l + 2 * radJ neOrb1s R - radK neOrb1s R l

def neDetEnergy (R : RadPoly) (l : ℕ) : ℚ := neFrozenCoreQ + neValEffH R l

/-- Exact Table 4 `Ne VIII` `2s` orbital (`b = 4.40604`), three-parameter Wilson `2s` orbital
(`b₁ = 4.28065, w = 0.21699, b₂ = 9.36579`), and excited `2p` orbital (`c = 4.14524`). -/
def neOrb2sVIII : RadPoly := neOrb2sOrth (440604 / 100000)

def neOrb2sVIII_wilson : RadPoly :=
  let b1 : ℚ := 428065 / 100000
  let w : ℚ := 21699 / 100000
  let b2 : ℚ := 936579 / 100000
  let pr : RadPoly := [(1, 1, b1), (w, 1, b2)]
  let p1 : RadPoly := [(1, 0, b1), (w, 0, b2)]
  let t : ℚ := radOverlap neOrb1s pr / radOverlap neOrb1s p1
  [(1, 1, b1), (w, 1, b2), (-t, 0, b1), (-t * w, 0, b2)]

def neOrb2pVIII : RadPoly := [(1, 1, 414524 / 100000)]

theorem neon_viii_exact :
    radOverlap neOrb1s neOrb2sVIII = 0 ∧
    radOverlap neOrb1s neOrb2sVIII_wilson = 0 ∧
    (-102.605328 : ℚ) < neDetEnergy neOrb2sVIII 0 ∧ neDetEnergy neOrb2sVIII 0 < -102.605326 ∧
    (-102.617916 : ℚ) < neDetEnergy neOrb2sVIII_wilson 0 ∧
      neDetEnergy neOrb2sVIII_wilson 0 < -102.617914 ∧
    (-102.024528 : ℚ) < neDetEnergy neOrb2pVIII 1 ∧ neDetEnergy neOrb2pVIII 1 < -102.024526 ∧
    (0.38732 : ℚ) < radTransProd neOrb2sVIII neOrb2pVIII 1 1 ∧
      radTransProd neOrb2sVIII neOrb2pVIII 1 1 < 0.38734 := by
  decide +kernel

/-- `Ne VIII` ionization thresholds (`238.302 eV`, Wilson `238.644 eV`, within `0.19%` of NIST
`239.0970 eV`), `K → L` shell cliff (`5.007` vs NIST `5.0014`), and `2²P° → 2²S` resonance
wavelength (`78.45 nm`, within `1.4%` of the NIST weighted centroid `77.37 nm`), oscillator
strength (`0.1500`), and radiative lifetime (`1.85 ns`). -/
theorem neon_viii_cliff_and_resonance :
    let E2 : ℝ := (neDetEnergy neOrb2sVIII 0 : ℝ)
    let E3 : ℝ := (neDetEnergy neOrb2sVIII_wilson 0 : ℝ)
    let E2p : ℝ := (neDetEnergy neOrb2pVIII 1 : ℝ)
    let I8_2 : ℝ := ((neFrozenCoreQ : ℝ) - E2) * neHa20
    let I8_3 : ℝ := ((neFrozenCoreQ : ℝ) - E3) * neHa20
    let I9_1 : ℝ := (-50 - (neFrozenCoreQ : ℝ)) * neHa20
    let dE : ℝ := E2p - E2
    let lam : ℝ := hcNm / (dE * neHa20)
    let lam_nist_mean : ℝ := (4 * 77.041 + 2 * 78.033) / 6
    let f : ℝ := (2 / 3 : ℝ) * dE * (radTransProd neOrb2sVIII neOrb2pVIII 1 1 : ℝ)
    let A : ℝ := radRatePref * dE ^ 2 * f
    238.301 < I8_2 ∧ I8_2 < 238.303 ∧
      238.643 < I8_3 ∧ I8_3 < 238.646 ∧
      |I8_3 - 239.0970| / 239.0970 < 0.00195 ∧
      5.006 < I9_1 / I8_2 ∧ I9_1 / I8_2 < 5.008 ∧
      5.001 < (1195.8082 : ℝ) / 239.0970 ∧ (1195.8082 : ℝ) / 239.0970 < 5.002 ∧
      0.58079 < dE ∧ dE < 0.58081 ∧
      78.44 < lam ∧ lam < 78.46 ∧
      77.37 < lam_nist_mean ∧ lam_nist_mean < 77.38 ∧
      |lam - lam_nist_mean| / lam_nist_mean < 0.0141 ∧
      0.1499 < f ∧ f < 0.1501 ∧
      1.84e-9 < 1 / A ∧ 1 / A < 1.86e-9 := by
  dsimp only
  obtain ⟨_, _, h2_lo_q, h2_hi_q, h3_lo_q, h3_hi_q, h2p_lo_q, h2p_hi_q, hdip_lo_q, hdip_hi_q⟩ :=
    neon_viii_exact
  have h2_lo := rat_lt_realCast (x := (-102.605328 : ℝ)) (by norm_num) h2_lo_q
  have h2_hi := realCast_lt_rat h2_hi_q (x := (-102.605326 : ℝ)) (by norm_num)
  have h3_lo := rat_lt_realCast (x := (-102.617916 : ℝ)) (by norm_num) h3_lo_q
  have h3_hi := realCast_lt_rat h3_hi_q (x := (-102.617914 : ℝ)) (by norm_num)
  have h2p_lo := rat_lt_realCast (x := (-102.024528 : ℝ)) (by norm_num) h2p_lo_q
  have h2p_hi := realCast_lt_rat h2p_hi_q (x := (-102.024526 : ℝ)) (by norm_num)
  have hdip_lo := rat_lt_realCast (x := (0.38732 : ℝ)) (by norm_num) hdip_lo_q
  have hdip_hi := realCast_lt_rat hdip_hi_q (x := (0.38734 : ℝ)) (by norm_num)
  have hcore : (neFrozenCoreQ : ℝ) = -24025 / 256 := by unfold neFrozenCoreQ; norm_num
  obtain ⟨hHa_lo, hHa_hi⟩ := neHa20_bounds
  have hI2_lo : (238.301 : ℝ) < ((neFrozenCoreQ : ℝ) - (neDetEnergy neOrb2sVIII 0 : ℝ)) * neHa20 := by
    nlinarith only [h2_hi, hcore, hHa_lo]
  have hI2_hi : ((neFrozenCoreQ : ℝ) - (neDetEnergy neOrb2sVIII 0 : ℝ)) * neHa20 < 238.303 := by
    nlinarith only [h2_lo, hcore, hHa_hi]
  have hI3_lo : (238.643 : ℝ) < ((neFrozenCoreQ : ℝ) - (neDetEnergy neOrb2sVIII_wilson 0 : ℝ)) * neHa20 := by
    nlinarith only [h3_hi, hcore, hHa_lo]
  have hI3_hi : ((neFrozenCoreQ : ℝ) - (neDetEnergy neOrb2sVIII_wilson 0 : ℝ)) * neHa20 < 238.646 := by
    nlinarith only [h3_lo, hcore, hHa_hi]
  have hI9_lo : (1193.122 : ℝ) < (-50 - (neFrozenCoreQ : ℝ)) * neHa20 := by
    nlinarith only [hcore, hHa_lo]
  have hI9_hi : (-50 - (neFrozenCoreQ : ℝ)) * neHa20 < 1193.124 := by
    nlinarith only [hcore, hHa_hi]
  have hI2_pos : (0 : ℝ) < ((neFrozenCoreQ : ℝ) - (neDetEnergy neOrb2sVIII 0 : ℝ)) * neHa20 :=
    lt_trans (by norm_num) hI2_lo
  set dE := (neDetEnergy neOrb2pVIII 1 : ℝ) - (neDetEnergy neOrb2sVIII 0 : ℝ)
  set dip := (radTransProd neOrb2sVIII neOrb2pVIII 1 1 : ℝ)
  have hd_lo : (0.58079 : ℝ) < dE := by linarith only [h2p_lo, h2_hi]
  have hd_hi : dE < (0.58081 : ℝ) := by linarith only [h2p_hi, h2_lo]
  have hlam := neSpecWavelength_bounds (dE := dE) (dE_lo := 0.58079) (dE_hi := 0.58081)
    (lam_lo := 78.44) (lam_hi := 78.46) (by norm_num) hd_lo hd_hi
    (by norm_num) (by norm_num) (by norm_num)
  have hf_lo : (0.1499 : ℝ) < (2 / 3 : ℝ) * dE * dip := by nlinarith only [hd_lo, hdip_lo]
  have hf_hi : (2 / 3 : ℝ) * dE * dip < (0.1501 : ℝ) := by nlinarith only [hd_lo, hd_hi, hdip_lo, hdip_hi]
  have hsq_lo : (0.33731 : ℝ) < dE ^ 2 := by nlinarith only [hd_lo]
  have hsq_hi : dE ^ 2 < (0.33735 : ℝ) := by nlinarith only [hd_lo, hd_hi]
  have hP_lo : (1.070e10 : ℝ) < radRatePref := by norm_num [radRatePref, alpha, hartreeJ, hbar, me, cLight]
  have hP_hi : radRatePref < (1.072e10 : ℝ) := by norm_num [radRatePref, alpha, hartreeJ, hbar, me, cLight]
  set A := radRatePref * dE ^ 2 * ((2 / 3 : ℝ) * dE * dip)
  have hA_lo : (5.40e8 : ℝ) < A := by
    have hfd : (0.33731 : ℝ) * 0.1499 < dE ^ 2 * ((2 / 3 : ℝ) * dE * dip) := by nlinarith only [hsq_lo, hf_lo]
    have hassoc : A = radRatePref * (dE ^ 2 * ((2 / 3 : ℝ) * dE * dip)) := by unfold A; ring
    rw [hassoc]; nlinarith only [hP_lo, hfd]
  have hA_hi : A < (5.43e8 : ℝ) := by
    have hfd : dE ^ 2 * ((2 / 3 : ℝ) * dE * dip) < (0.33735 : ℝ) * 0.1501 := by
      nlinarith only [hsq_lo, hsq_hi, hf_lo, hf_hi]
    have hassoc : A = radRatePref * (dE ^ 2 * ((2 / 3 : ℝ) * dE * dip)) := by unfold A; ring
    rw [hassoc]; nlinarith only [hP_lo, hP_hi, hsq_lo, hf_lo, hfd]
  have hA_pos : 0 < A := lt_trans (by norm_num) hA_lo
  refine ⟨hI2_lo, hI2_hi, hI3_lo, hI3_hi, ?_, ?_, ?_, by norm_num, by norm_num,
    hd_lo, hd_hi, hlam.1, hlam.2, by norm_num, by norm_num, ?_, hf_lo, hf_hi, ?_, ?_⟩
  · rw [div_lt_iff₀ (by norm_num), abs_lt]; constructor <;> linarith
  · rw [lt_div_iff₀ hI2_pos]; nlinarith only [hI9_lo, hI2_hi]
  · rw [div_lt_iff₀ hI2_pos]; nlinarith only [hI9_hi, hI2_lo]
  · rw [div_lt_iff₀ (by norm_num), abs_lt]; constructor <;> linarith [hlam.1, hlam.2]
  · rw [lt_div_iff₀ hA_pos]; nlinarith only [hA_hi]
  · rw [div_lt_iff₀ hA_pos]; nlinarith only [hA_lo]

/-! ### 4. Beryllium-like `Ne VII` (`Ne⁶⁺`): single determinant and `{2s², 2p²} ¹S₀` CI -/

def neOrb2sVII : RadPoly := neOrb2sOrth (428575 / 100000)
def neOrb2pVII : RadPoly := [(1, 1, 390375 / 100000)]

def neVIIH11 : ℚ := neFrozenCoreQ + 2 * neValEffH neOrb2sVII 0 + radJ neOrb2sVII neOrb2sVII
def neVIIH22 : ℚ :=
  neFrozenCoreQ + 2 * neValEffH neOrb2pVII 1 + radJ neOrb2pVII neOrb2pVII +
    (2 / 5 : ℚ) * radFk neOrb2pVII 2
def neVIIH12Sq : ℚ := (1 / 3 : ℚ) * (radGk neOrb2sVII neOrb2pVII 1) ^ 2

theorem neon_vii_slater_exact :
    radOverlap neOrb1s neOrb2sVII = 0 ∧
    (-110.053559 : ℚ) < neVIIH11 ∧ neVIIH11 < -110.053557 ∧
    (-108.454235 : ℚ) < neVIIH22 ∧ neVIIH22 < -108.454233 ∧
    (0.221550 : ℚ) < neVIIH12Sq ∧ neVIIH12Sq < 0.221552 := by
  decide +kernel

noncomputable abbrev neVIICI_E : ℝ :=
  ((neVIIH11 : ℝ) + (neVIIH22 : ℝ) -
    Real.sqrt (((neVIIH11 : ℝ) - (neVIIH22 : ℝ)) ^ 2 + 4 * (neVIIH12Sq : ℝ))) / 2

/-- The `{2s², 2p²} ¹S₀` CI ground state of `Ne⁶⁺` lies at `-110.18180 Ha`, contributing
`+3.490 eV` of intravalence correlation (`6.91%` `2p²` admixture) and raising `I₇` from
`202.671` to `206.161 eV`. -/
theorem neon_vii_ci_and_ionization :
    (-110.18181 : ℝ) < neVIICI_E ∧ neVIICI_E < -110.18179 ∧
      let I7_det : ℝ := ((neDetEnergy neOrb2sVIII 0 : ℝ) - (neVIIH11 : ℝ)) * neHa20
      let I7_ci : ℝ := ((neDetEnergy neOrb2sVIII 0 : ℝ) - neVIICI_E) * neHa20
      let dE : ℝ := ((neVIIH11 : ℝ) - neVIICI_E) * neHa20
      let w : ℝ := (neVIIH12Sq : ℝ) / (((neVIIH22 : ℝ) - neVIICI_E) ^ 2 + (neVIIH12Sq : ℝ))
      202.670 < I7_det ∧ I7_det < 202.672 ∧
        206.160 < I7_ci ∧ I7_ci < 206.162 ∧
        3.489 < dE ∧ dE < 3.491 ∧
        0.0690 < w ∧ w < 0.0692 := by
  dsimp only
  obtain ⟨_, h11_lo_q, h11_hi_q, h22_lo_q, h22_hi_q, h12_lo_q, h12_hi_q⟩ := neon_vii_slater_exact
  obtain ⟨_, _, h8_lo_q, h8_hi_q, _⟩ := neon_viii_exact
  have h11_lo := rat_lt_realCast (x := (-110.053559 : ℝ)) (by norm_num) h11_lo_q
  have h11_hi := realCast_lt_rat h11_hi_q (x := (-110.053557 : ℝ)) (by norm_num)
  have h22_lo := rat_lt_realCast (x := (-108.454235 : ℝ)) (by norm_num) h22_lo_q
  have h22_hi := realCast_lt_rat h22_hi_q (x := (-108.454233 : ℝ)) (by norm_num)
  have h12_lo := rat_lt_realCast (x := (0.221550 : ℝ)) (by norm_num) h12_lo_q
  have h12_hi := realCast_lt_rat h12_hi_q (x := (0.221552 : ℝ)) (by norm_num)
  have h8_lo := rat_lt_realCast (x := (-102.605328 : ℝ)) (by norm_num) h8_lo_q
  have h8_hi := realCast_lt_rat h8_hi_q (x := (-102.605326 : ℝ)) (by norm_num)
  set disc := ((neVIIH11 : ℝ) - (neVIIH22 : ℝ)) ^ 2 + 4 * (neVIIH12Sq : ℝ)
  have hd_lo : (-1.599326 : ℝ) < (neVIIH11 : ℝ) - (neVIIH22 : ℝ) := by linarith only [h11_lo, h22_hi]
  have hd_hi : (neVIIH11 : ℝ) - (neVIIH22 : ℝ) < -1.599322 := by linarith only [h11_hi, h22_lo]
  have hsq_lo : (1.85581 : ℝ) < Real.sqrt disc :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hd_lo, hd_hi, h12_lo])
  have hsq_hi : Real.sqrt disc < (1.85582 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by nlinarith only [hd_lo, hd_hi, h12_hi])
  have hE_lo : (-110.18181 : ℝ) < neVIICI_E := by unfold neVIICI_E; linarith only [h11_lo, h22_lo, hsq_hi]
  have hE_hi : neVIICI_E < (-110.18179 : ℝ) := by unfold neVIICI_E; linarith only [h11_hi, h22_hi, hsq_lo]
  obtain ⟨hHa_lo, hHa_hi⟩ := neHa20_bounds
  have hgap_lo : (1.72755 : ℝ) < (neVIIH22 : ℝ) - neVIICI_E := by linarith only [h22_lo, hE_hi]
  have hgap_hi : (neVIIH22 : ℝ) - neVIICI_E < (1.72758 : ℝ) := by linarith only [h22_hi, hE_lo]
  have hden_pos : (0 : ℝ) < ((neVIIH22 : ℝ) - neVIICI_E) ^ 2 + (neVIIH12Sq : ℝ) := by positivity
  refine ⟨hE_lo, hE_hi,
    by nlinarith only [h8_lo, h11_hi, hHa_lo],
    by nlinarith only [h8_hi, h11_lo, hHa_hi],
    by nlinarith only [h8_lo, hE_hi, hHa_lo],
    by nlinarith only [h8_hi, hE_lo, hHa_hi],
    by nlinarith only [h11_lo, hE_hi, hHa_lo],
    by nlinarith only [h11_hi, hE_lo, hHa_hi], ?_, ?_⟩
  · rw [lt_div_iff₀ hden_pos]; nlinarith only [h12_lo, h12_hi, hgap_lo, hgap_hi]
  · rw [div_lt_iff₀ hden_pos]; nlinarith only [h12_lo, h12_hi, hgap_lo, hgap_hi]

/-! ### 5. Exact Table 4 SZ/DZ common-core cations `Ne VI`–`Ne III` and `Ne III` selective CI -/

/-- General common-core `1s² 2s² 2pⁿ` term energy at `Z = 10` with `F²_{pp}` coefficient `f2c`. -/
def neShell2pnTerm (n : ℕ) (f2c : ℚ) (R2s R2p : RadPoly) : ℚ :=
  neFrozenCoreQ + 2 * neValEffH R2s 0 + radJ R2s R2s +
    (n : ℚ) * neValEffH R2p 1 + (2 * n : ℚ) * radJ R2s R2p -
    ((n : ℚ) / 3) * radGk R2s R2p 1 +
    ((n * (n - 1) / 2 : ℕ) : ℚ) * radJ R2p R2p + f2c * radFk R2p 2

-- Exact Table 4 5-decimal SZ and DZ orbitals for Ne VI, Ne V, Ne IV, Ne III
def neTab4_2sVI_SZ : RadPoly := neOrb2sOrth (415616 / 100000)
def neTab4_2pVI_SZ : RadPoly := [(1, 1, 383720 / 100000)]
def neTab4_2sVI_DZ : RadPoly := neOrb2sOrth (415654 / 100000)
def neTab4_2pVI_DZ : RadPoly := [(1, 1, 360553 / 100000), (47276 / 100000, 1, 680519 / 100000)]

def neTab4_2sV_SZ : RadPoly := neOrb2sOrth (402753 / 100000)
def neTab4_2pV_SZ : RadPoly := [(1, 1, 365717 / 100000)]
def neTab4_2sV_DZ : RadPoly := neOrb2sOrth (402871 / 100000)
def neTab4_2pV_DZ : RadPoly := [(1, 1, 332643 / 100000), (74181 / 100000, 1, 622158 / 100000)]

def neTab4_2sIV_SZ : RadPoly := neOrb2sOrth (390065 / 100000)
def neTab4_2pIV_SZ : RadPoly := [(1, 1, 347632 / 100000)]
def neTab4_2sIV_DZ : RadPoly := neOrb2sOrth (390342 / 100000)
def neTab4_2pIV_DZ : RadPoly := [(1, 1, 304520 / 100000), (109910 / 100000, 1, 578980 / 100000)]

def neTab4_2sIII_SZ : RadPoly := neOrb2sOrth (378350 / 100000)
def neTab4_2pIII_SZ : RadPoly := [(1, 1, 326234 / 100000)]
def neTab4_2sIII_DZ : RadPoly := neOrb2sOrth (378989 / 100000)
def neTab4_2pIII_DZ : RadPoly := [(1, 1, 268456 / 100000), (180471 / 100000, 1, 534111 / 100000)]

def neIII_2p6_E : ℚ :=
  neFrozenCoreQ + 6 * neValEffH neTab4_2pIII_DZ 1 + 15 * radJ neTab4_2pIII_DZ neTab4_2pIII_DZ -
    (6 / 5 : ℚ) * radFk neTab4_2pIII_DZ 2

def neIII_CI_H12Sq : ℚ := (1 / 3 : ℚ) * (radGk neTab4_2sIII_DZ neTab4_2pIII_DZ 1) ^ 2

theorem neon_table4_cations_and_neiii_exact :
    (-115.811126 : ℚ) < neShell2pnTerm 1 0 neTab4_2sVI_SZ neTab4_2pVI_SZ ∧
      neShell2pnTerm 1 0 neTab4_2sVI_SZ neTab4_2pVI_SZ < -115.811124 ∧
    (-115.824274 : ℚ) < neShell2pnTerm 1 0 neTab4_2sVI_DZ neTab4_2pVI_DZ ∧
      neShell2pnTerm 1 0 neTab4_2sVI_DZ neTab4_2pVI_DZ < -115.824272 ∧
    (-120.377563 : ℚ) < neShell2pnTerm 2 (-1 / 5) neTab4_2sV_SZ neTab4_2pV_SZ ∧
      neShell2pnTerm 2 (-1 / 5) neTab4_2sV_SZ neTab4_2pV_SZ < -120.377561 ∧
    (-120.422137 : ℚ) < neShell2pnTerm 2 (-1 / 5) neTab4_2sV_DZ neTab4_2pV_DZ ∧
      neShell2pnTerm 2 (-1 / 5) neTab4_2sV_DZ neTab4_2pV_DZ < -120.422135 ∧
    (-123.840232 : ℚ) < neShell2pnTerm 3 (-3 / 5) neTab4_2sIV_SZ neTab4_2pIV_SZ ∧
      neShell2pnTerm 3 (-3 / 5) neTab4_2sIV_SZ neTab4_2pIV_SZ < -123.840230 ∧
    (-123.942876 : ℚ) < neShell2pnTerm 3 (-3 / 5) neTab4_2sIV_DZ neTab4_2pIV_DZ ∧
      neShell2pnTerm 3 (-3 / 5) neTab4_2sIV_DZ neTab4_2pIV_DZ < -123.942874 ∧
    (-125.941033 : ℚ) < neShell2pnTerm 4 (-3 / 5) neTab4_2sIII_SZ neTab4_2pIII_SZ ∧
      neShell2pnTerm 4 (-3 / 5) neTab4_2sIII_SZ neTab4_2pIII_SZ < -125.941031 ∧
    (-126.167893 : ℚ) < neShell2pnTerm 4 (-3 / 5) neTab4_2sIII_DZ neTab4_2pIII_DZ ∧
      neShell2pnTerm 4 (-3 / 5) neTab4_2sIII_DZ neTab4_2pIII_DZ < -126.167891 ∧
    (0.521750 : ℚ) < radFk neTab4_2pIII_DZ 2 ∧ radFk neTab4_2pIII_DZ 2 < 0.521753 ∧
    (-124.027232 : ℚ) < neIII_2p6_E ∧ neIII_2p6_E < -124.027229 ∧
    (0.163117 : ℚ) < neIII_CI_H12Sq ∧ neIII_CI_H12Sq < 0.163119 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- Complete Table 5 `I₆, I₅, I₄, I₃` ionization ladder (both SZ and DZ), `Ne III` `2p⁴`
single-configuration ratio `3/2`, selective `{2s² 2p⁴, 2p⁶} ¹S₀` CI (`Δ_D = 3.407 eV`,
`Δ_S : 8.518 → 6.198 eV`, `4.27%` `2p⁶` admixture, compressed ratio `0.819`), and NIST
experimental comparison (`centroid = 316.575 cm⁻¹`, `Δ_D = 3.165 eV`, `Δ_S = 6.873 eV`,
ratio `1.172`). -/
theorem neon_cation_ladder_and_neiii_ci :
    let E_VII : ℝ := (neVIIH11 : ℝ)
    let E_VI_sz : ℝ := (neShell2pnTerm 1 0 neTab4_2sVI_SZ neTab4_2pVI_SZ : ℝ)
    let E_VI_dz : ℝ := (neShell2pnTerm 1 0 neTab4_2sVI_DZ neTab4_2pVI_DZ : ℝ)
    let E_V_sz : ℝ := (neShell2pnTerm 2 (-1 / 5) neTab4_2sV_SZ neTab4_2pV_SZ : ℝ)
    let E_V_dz : ℝ := (neShell2pnTerm 2 (-1 / 5) neTab4_2sV_DZ neTab4_2pV_DZ : ℝ)
    let E_IV_sz : ℝ := (neShell2pnTerm 3 (-3 / 5) neTab4_2sIV_SZ neTab4_2pIV_SZ : ℝ)
    let E_IV_dz : ℝ := (neShell2pnTerm 3 (-3 / 5) neTab4_2sIV_DZ neTab4_2pIV_DZ : ℝ)
    let E_III_sz : ℝ := (neShell2pnTerm 4 (-3 / 5) neTab4_2sIII_SZ neTab4_2pIII_SZ : ℝ)
    let E_III_dz : ℝ := (neShell2pnTerm 4 (-3 / 5) neTab4_2sIII_DZ neTab4_2pIII_DZ : ℝ)
    let F2 : ℝ := (radFk neTab4_2pIII_DZ 2 : ℝ)
    let dD : ℝ := (6 / 25 : ℝ) * F2 * neHa20
    let dS : ℝ := (3 / 5 : ℝ) * F2 * neHa20
    let dProm : ℝ := ((neIII_2p6_E : ℝ) - E_III_dz) * neHa20
    let h12sq_eV2 : ℝ := (neIII_CI_H12Sq : ℝ) * neHa20 ^ 2
    let dS_ci : ℝ := (dS + dProm - Real.sqrt ((dS - dProm) ^ 2 + 4 * h12sq_eV2)) / 2
    let w_p6 : ℝ := h12sq_eV2 / ((dProm - dS_ci) ^ 2 + h12sq_eV2)
    let cent_exp : ℝ := (5 * 0 + 3 * 642.876 + 1 * 920.550) / 9
    let dD_exp : ℝ := (25840.7 - cent_exp) * cmToEv
    let dS_exp : ℝ := (55752.6 - cent_exp) * cmToEv
    ((3 / 5 : ℝ) - 6 / 25) / (6 / 25) = 3 / 2 ∧
      156.666 < (E_VII - E_VI_sz) * neHa20 ∧ (E_VII - E_VI_sz) * neHa20 < 156.668 ∧
      157.024 < (E_VII - E_VI_dz) * neHa20 ∧ (E_VII - E_VI_dz) * neHa20 < 157.026 ∧
      124.255 < (E_VI_sz - E_V_sz) * neHa20 ∧ (E_VI_sz - E_V_sz) * neHa20 < 124.257 ∧
      125.110 < (E_VI_dz - E_V_dz) * neHa20 ∧ (E_VI_dz - E_V_dz) * neHa20 < 125.112 ∧
      94.220 < (E_V_sz - E_IV_sz) * neHa20 ∧ (E_V_sz - E_IV_sz) * neHa20 < 94.223 ∧
      95.800 < (E_V_dz - E_IV_dz) * neHa20 ∧ (E_V_dz - E_IV_dz) * neHa20 < 95.803 ∧
      57.163 < (E_IV_sz - E_III_sz) * neHa20 ∧ (E_IV_sz - E_III_sz) * neHa20 < 57.165 ∧
      60.543 < (E_IV_dz - E_III_dz) * neHa20 ∧ (E_IV_dz - E_III_dz) * neHa20 < 60.545 ∧
      3.406 < dD ∧ dD < 3.408 ∧
      8.517 < dS ∧ dS < 8.519 ∧
      10.989 < Real.sqrt h12sq_eV2 ∧ Real.sqrt h12sq_eV2 < 10.991 ∧
      58.248 < dProm ∧ dProm < 58.250 ∧
      6.197 < dS_ci ∧ dS_ci < 6.199 ∧
      0.0426 < w_p6 ∧ w_p6 < 0.0428 ∧
      0.818 < (dS_ci - dD) / dD ∧ (dS_ci - dD) / dD < 0.820 ∧
      316.57 < cent_exp ∧ cent_exp < 316.58 ∧
      3.164 < dD_exp ∧ dD_exp < 3.166 ∧
      6.872 < dS_exp ∧ dS_exp < 6.874 ∧
      1.171 < (dS_exp - dD_exp) / dD_exp ∧ (dS_exp - dD_exp) / dD_exp < 1.173 := by
  dsimp only
  obtain ⟨_, h7_lo_q, h7_hi_q, _⟩ := neon_vii_slater_exact
  obtain ⟨h6s_lo_q, h6s_hi_q, h6d_lo_q, h6d_hi_q, h5s_lo_q, h5s_hi_q, h5d_lo_q, h5d_hi_q,
      h4s_lo_q, h4s_hi_q, h4d_lo_q, h4d_hi_q, h3s_lo_q, h3s_hi_q, h3d_lo_q, h3d_hi_q,
      hf2_lo_q, hf2_hi_q, hp6_lo_q, hp6_hi_q, hc_lo_q, hc_hi_q⟩ :=
    neon_table4_cations_and_neiii_exact
  have h7_lo := rat_lt_realCast (x := (-110.053559 : ℝ)) (by norm_num) h7_lo_q
  have h7_hi := realCast_lt_rat h7_hi_q (x := (-110.053557 : ℝ)) (by norm_num)
  have h6s_lo := rat_lt_realCast (x := (-115.811126 : ℝ)) (by norm_num) h6s_lo_q
  have h6s_hi := realCast_lt_rat h6s_hi_q (x := (-115.811124 : ℝ)) (by norm_num)
  have h6d_lo := rat_lt_realCast (x := (-115.824274 : ℝ)) (by norm_num) h6d_lo_q
  have h6d_hi := realCast_lt_rat h6d_hi_q (x := (-115.824272 : ℝ)) (by norm_num)
  have h5s_lo := rat_lt_realCast (x := (-120.377563 : ℝ)) (by norm_num) h5s_lo_q
  have h5s_hi := realCast_lt_rat h5s_hi_q (x := (-120.377561 : ℝ)) (by norm_num)
  have h5d_lo := rat_lt_realCast (x := (-120.422137 : ℝ)) (by norm_num) h5d_lo_q
  have h5d_hi := realCast_lt_rat h5d_hi_q (x := (-120.422135 : ℝ)) (by norm_num)
  have h4s_lo := rat_lt_realCast (x := (-123.840232 : ℝ)) (by norm_num) h4s_lo_q
  have h4s_hi := realCast_lt_rat h4s_hi_q (x := (-123.840230 : ℝ)) (by norm_num)
  have h4d_lo := rat_lt_realCast (x := (-123.942876 : ℝ)) (by norm_num) h4d_lo_q
  have h4d_hi := realCast_lt_rat h4d_hi_q (x := (-123.942874 : ℝ)) (by norm_num)
  have h3s_lo := rat_lt_realCast (x := (-125.941033 : ℝ)) (by norm_num) h3s_lo_q
  have h3s_hi := realCast_lt_rat h3s_hi_q (x := (-125.941031 : ℝ)) (by norm_num)
  have h3d_lo := rat_lt_realCast (x := (-126.167893 : ℝ)) (by norm_num) h3d_lo_q
  have h3d_hi := realCast_lt_rat h3d_hi_q (x := (-126.167891 : ℝ)) (by norm_num)
  have hf2_lo := rat_lt_realCast (x := (0.521750 : ℝ)) (by norm_num) hf2_lo_q
  have hf2_hi := realCast_lt_rat hf2_hi_q (x := (0.521753 : ℝ)) (by norm_num)
  have hp6_lo := rat_lt_realCast (x := (-124.027232 : ℝ)) (by norm_num) hp6_lo_q
  have hp6_hi := realCast_lt_rat hp6_hi_q (x := (-124.027229 : ℝ)) (by norm_num)
  have hc_lo := rat_lt_realCast (x := (0.163117 : ℝ)) (by norm_num) hc_lo_q
  have hc_hi := realCast_lt_rat hc_hi_q (x := (0.163119 : ℝ)) (by norm_num)
  obtain ⟨hHa_lo, hHa_hi⟩ := neHa20_bounds
  set dD := (6 / 25 : ℝ) * (radFk neTab4_2pIII_DZ 2 : ℝ) * neHa20
  set dS := (3 / 5 : ℝ) * (radFk neTab4_2pIII_DZ 2 : ℝ) * neHa20
  set dProm := ((neIII_2p6_E : ℝ) - (neShell2pnTerm 4 (-3 / 5) neTab4_2sIII_DZ neTab4_2pIII_DZ : ℝ)) * neHa20
  set h12sq := (neIII_CI_H12Sq : ℝ) * neHa20 ^ 2
  have hdD_lo : (3.4072 : ℝ) < dD := by dsimp [dD]; nlinarith only [hf2_lo, hHa_lo]
  have hdD_hi : dD < (3.4075 : ℝ) := by dsimp [dD]; nlinarith only [hf2_lo, hf2_hi, hHa_lo, hHa_hi]
  have hdS_lo : (8.5180 : ℝ) < dS := by dsimp [dS]; nlinarith only [hf2_lo, hHa_lo]
  have hdS_hi : dS < (8.5186 : ℝ) := by dsimp [dS]; nlinarith only [hf2_lo, hf2_hi, hHa_lo, hHa_hi]
  have hdP_lo : (58.2485 : ℝ) < dProm := by dsimp [dProm]; nlinarith only [hp6_lo, h3d_hi, hHa_lo]
  have hdP_hi : dProm < (58.2491 : ℝ) := by dsimp [dProm]; nlinarith only [hp6_hi, h3d_lo, hHa_hi]
  have hHa2_lo : (740.4188 : ℝ) < neHa20 ^ 2 := by nlinarith only [hHa_lo]
  have hHa2_hi : neHa20 ^ 2 < (740.4190 : ℝ) := by nlinarith only [hHa_lo, hHa_hi]
  have hh12_lo : (120.774 : ℝ) < h12sq := by dsimp [h12sq]; nlinarith only [hc_lo, hHa2_lo]
  have hh12_hi : h12sq < (120.777 : ℝ) := by dsimp [h12sq]; nlinarith only [hc_lo, hc_hi, hHa2_lo, hHa2_hi]
  set disc := (dS - dProm) ^ 2 + 4 * h12sq
  have hdiff_lo : (-49.7311 : ℝ) < dS - dProm := by linarith only [hdS_lo, hdP_hi]
  have hdiff_hi : dS - dProm < (-49.7299 : ℝ) := by linarith only [hdS_hi, hdP_lo]
  have hsq_lo : (54.3705 : ℝ) < Real.sqrt disc :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hdiff_lo, hdiff_hi, hh12_lo])
  have hsq_hi : Real.sqrt disc < (54.3719 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by nlinarith only [hdiff_lo, hdiff_hi, hh12_hi])
  set dS_ci := (dS + dProm - Real.sqrt disc) / 2
  have hci_lo : (6.1973 : ℝ) < dS_ci := by dsimp [dS_ci]; linarith only [hdS_lo, hdP_lo, hsq_hi]
  have hci_hi : dS_ci < (6.1986 : ℝ) := by dsimp [dS_ci]; linarith only [hdS_hi, hdP_hi, hsq_lo]
  have hgap_lo : (52.0499 : ℝ) < dProm - dS_ci := by linarith only [hdP_lo, hci_hi]
  have hgap_hi : dProm - dS_ci < (52.0518 : ℝ) := by linarith only [hdP_hi, hci_lo]
  have hden_pos : (0 : ℝ) < (dProm - dS_ci) ^ 2 + h12sq := by positivity
  have hcm_lo : (1.239841e-4 : ℝ) < cmToEv := by norm_num [cmToEv, hPlanck, cLight, eCharge]
  have hcm_hi : cmToEv < (1.239843e-4 : ℝ) := by norm_num [cmToEv, hPlanck, cLight, eCharge]
  set cent_exp : ℝ := (5 * 0 + 3 * 642.876 + 1 * 920.550) / 9
  have hce_lo : (316.575 : ℝ) < cent_exp := by norm_num [cent_exp]
  have hce_hi : cent_exp < (316.576 : ℝ) := by norm_num [cent_exp]
  have hdDe_lo : (3.1645 : ℝ) < (25840.7 - cent_exp) * cmToEv := by nlinarith only [hce_hi, hcm_lo]
  have hdDe_hi : (25840.7 - cent_exp) * cmToEv < (3.1648 : ℝ) := by nlinarith only [hce_lo, hcm_hi]
  have hdSe_lo : (6.8731 : ℝ) < (55752.6 - cent_exp) * cmToEv := by nlinarith only [hce_hi, hcm_lo]
  have hdSe_hi : (55752.6 - cent_exp) * cmToEv < (6.8734 : ℝ) := by nlinarith only [hce_lo, hcm_hi]
  refine ⟨by norm_num,
    by nlinarith only [h7_lo, h6s_hi, hHa_lo], by nlinarith only [h7_hi, h6s_lo, hHa_hi],
    by nlinarith only [h7_lo, h6d_hi, hHa_lo], by nlinarith only [h7_hi, h6d_lo, hHa_hi],
    by nlinarith only [h6s_lo, h5s_hi, hHa_lo], by nlinarith only [h6s_hi, h5s_lo, hHa_hi],
    by nlinarith only [h6d_lo, h5d_hi, hHa_lo], by nlinarith only [h6d_hi, h5d_lo, hHa_hi],
    by nlinarith only [h5s_lo, h4s_hi, hHa_lo], by nlinarith only [h5s_hi, h4s_lo, hHa_hi],
    by nlinarith only [h5d_lo, h4d_hi, hHa_lo], by nlinarith only [h5d_hi, h4d_lo, hHa_hi],
    by nlinarith only [h4s_lo, h3s_hi, hHa_lo], by nlinarith only [h4s_hi, h3s_lo, hHa_hi],
    by nlinarith only [h4d_lo, h3d_hi, hHa_lo], by nlinarith only [h4d_hi, h3d_lo, hHa_hi],
    by linarith only [hdD_lo], by linarith only [hdD_hi],
    by linarith only [hdS_lo], by linarith only [hdS_hi],
    by rw [Real.lt_sqrt (by norm_num)]; linarith only [hh12_lo],
    by rw [Real.sqrt_lt' (by norm_num)]; linarith only [hh12_hi],
    by linarith only [hdP_lo], by linarith only [hdP_hi],
    by linarith only [hci_lo], by linarith only [hci_hi], ?_, ?_, ?_, ?_,
    by linarith only [hce_lo], by linarith only [hce_hi],
    by linarith only [hdDe_lo], by linarith only [hdDe_hi],
    by linarith only [hdSe_lo], by linarith only [hdSe_hi], ?_, ?_⟩
  · rw [lt_div_iff₀ hden_pos]; nlinarith only [hh12_lo, hh12_hi, hgap_lo, hgap_hi]
  · rw [div_lt_iff₀ hden_pos]; nlinarith only [hh12_lo, hh12_hi, hgap_lo, hgap_hi]
  · rw [lt_div_iff₀ (by linarith only [hdD_lo])]; nlinarith only [hci_lo, hdD_hi]
  · rw [div_lt_iff₀ (by linarith only [hdD_lo])]; nlinarith only [hci_hi, hdD_lo]
  · rw [lt_div_iff₀ (by linarith only [hdDe_lo])]; nlinarith only [hdSe_lo, hdDe_hi]
  · rw [div_lt_iff₀ (by linarith only [hdDe_lo])]; nlinarith only [hdSe_hi, hdDe_lo]

end DoubleSpacetimeTheory
