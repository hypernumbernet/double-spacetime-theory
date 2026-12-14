import DoubleSpacetimeTheory.ElectronShell.Aluminium
import DoubleSpacetimeTheory.ElectronShell.MagnesiumSpectrum

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Aluminium core and ionic spectra: `Al XII` Hylleraas core and soft X-ray triplet,
# `Al XI` Wilson orbital and resonance lifetime, `Al X` `{2s², 2p²}` CI,
# and `Al IX`–`Al VI` common-core cations with selective `Al VI` singlet mixing

This module extends `DoubleSpacetimeTheory.ElectronShell.Aluminium` with exact rational and
real-bracket verifications for Sections 4.3, 4.4, and 5.1 of `papers/atoms/dst-013aluminium.tex`:

1. **Exact rational 1-, 3-, and 6-term Hylleraas moments for `Al¹¹⁺ (1s² ¹S₀)`:**
   virial energies (`-160.972656`, `-161.028469`, `-161.030438 Ha`), core rms radii (`7.224`,
   `7.274`, `7.279 pm`), angular anti-correlation (`⟨r₁ · r₂⟩ = -1.454 × 10⁻⁴ a₀²`), mass
   polarization (`1.5618 a.u.`, `+0.864 meV` for `²⁷Al`, `+0.897 meV` for `²⁶Al`),
   `I₁₂^{nr}(²⁷Al) = 2082.456 eV` (`3.521 eV` below NIST `2085.97693 eV`), and `²⁷Al - ²⁶Al`
   ionization isotope shift `1.655 meV` (`1.621 meV` NMS + `0.033 meV` SMP).
2. **Singly excited `1s 2l` spectrum of `Al XII`:**
   exact unscreened `Z = 13` Slater integrals (`221/81`, `208/729`, `767/243`, `1456/6561`),
   variational `2³S₁`, `2¹S₀` (`2×2` `{1s², 1s2s}` upper root), `2³P°`, and `2¹P°` energies,
   the widened `2³P° < 2¹S₀` crossing (`+1.206 eV`), the astrophysical soft X-ray `w, i, f`
   triplet (`0.7771, 0.7819, 0.7882 nm`, all within `0.18%` of NIST), and the EUV line
   `97.50 nm`.
3. **`Al XI` (`1s² 2s`, `1s² 2p`) on the common `1s(203/16)²` core:**
   exact Table 4 `2s` (`I₁₁ = 440.477 eV`, `K → L` cliff `4.7242` vs NIST `4.7194`),
   three-parameter Wilson `2s` (`-177.17334 Ha`, `I₁₁ = 440.834 eV`, within `0.27%` of NIST
   `442.005 eV`), and the `2²P° → 2²S` resonance line (`57.31 nm`, within `3.1%` of the coronal
   centroid `55.60 nm`, `f = 0.1110`, `τ = 1.33 ns`).
4. **`Al X` (`1s² 2s²`) single determinant and `{2s², 2p²} ¹S₀` CI:**
   `E_CI = -191.74939 Ha`, `+4.475 eV` intravalence correlation, `6.42%` `2p²` admixture,
   raising `I₁₀` from `392.508` to `396.984 eV` (removing `73%` of the single-determinant error).
5. **Exact Table 4 SZ/DZ common-core cations `Al IX`–`Al VI` and `Al VI` selective CI:**
   all Table 4 energies and Table 5 ionization thresholds `I₉, I₈, I₇, I₆`, plus the `2p⁴`
   multiplet (`Δ_D = 5.185 eV`, `Δ_S = 12.962 eV`, ratio `3/2`), and selective
   `{2s² 2p⁴, 2p⁶} ¹S₀` mixing (`H₁₂ = 15.573 eV`, `Δ_prom = 90.710 eV`, diagonal separation
   `77.748 eV`, `9.959 eV`, `3.59%` `2p⁶` weight, compressed ratio `0.921`).
-/

open Real

namespace DoubleSpacetimeTheory

/-! ### 1. Correlated Hylleraas `Al¹¹⁺` (`1s² ¹S₀`) ground state (`Z = 13`) -/

/-- One-term screened monopole exponent and frozen-core energy of `Al¹¹⁺`. -/
abbrev alCoreExpQ : ℚ := 203 / 16
def alFrozenCoreQ : ℚ := -41209 / 256

noncomputable abbrev alHyll3S : ℝ := 2199117 / 2000000
noncomputable abbrev alHyll3T : ℝ := 429513 / 400000
noncomputable abbrev alHyll3V : ℝ := -88246733 / 3200000
noncomputable abbrev alHyll3MP : ℝ := 5071 / 400000
noncomputable abbrev alHyll3k : ℝ := -alHyll3V / (2 * alHyll3T)
noncomputable abbrev alHyll3E : ℝ := -(alHyll3V ^ 2) / (4 * alHyll3T * alHyll3S)
noncomputable abbrev alHyll3r2 : ℝ := (1370469 / 200000 : ℝ) / (alHyll3S * alHyll3k ^ 2)

noncomputable abbrev alHyll6S : ℝ := 2451407 / 2000000
noncomputable abbrev alHyll6T : ℝ := 2312491 / 2000000
noncomputable abbrev alHyll6V : ℝ := -483416763 / 16000000
noncomputable abbrev alHyll6MP : ℝ := 5607 / 500000
noncomputable abbrev alHyll6k : ℝ := -alHyll6V / (2 * alHyll6T)
noncomputable abbrev alHyll6E : ℝ := -(alHyll6V ^ 2) / (4 * alHyll6T * alHyll6S)
noncomputable abbrev alHyll6mpAu : ℝ := alHyll6k ^ 2 * alHyll6MP / alHyll6S
noncomputable abbrev alHyll6r2 : ℝ := (1979169 / 250000 : ℝ) / (alHyll6S * alHyll6k ^ 2)
noncomputable abbrev alHyll6u2 : ℝ := (7977519 / 1000000 : ℝ) / (alHyll6S * alHyll6k ^ 2)

/-- Exact one-term screened monopole singlet of `Al¹¹⁺`: `ζ_* = 203/16`, `E₁ = -41209/256 Ha`,
`⟨r₁² + r₂²⟩ = 1536/41209 a₀²`. -/
theorem aluminium_ion_hylleraas_1term_exact :
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wVol) = 1 ∧
    hyllQuadForm hyllBasis1 [1] hyllKinEntry = 1 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry (wPotZ 13)) = -203 / 8 ∧
    hyllQuadForm hyllBasis1 [1] hyllMPEntry = 0 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wR2) = 6 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wU2) = 6 ∧
    (13 : ℚ) - 5 / 16 = 203 / 16 ∧
    -((13 : ℚ) - 5 / 16) ^ 2 = -41209 / 256 ∧
    (6 : ℚ) / (203 / 16) ^ 2 = 1536 / 41209 ∧
    (-203 / 8 : ℚ) = -2 * (203 / 16) := by
  decide +kernel

/-- The screened singlet `E(ζ) = ζ² - 26 ζ + (5/8) ζ` at `Z = 13` is uniquely minimized at
`ζ_* = 203/16`. -/
theorem aluminium_screened_singlet_minimum (ζ : ℝ) :
    ζ ^ 2 - 26 * ζ + (5 / 8) * ζ = (ζ - (203 / 16)) ^ 2 - (203 / 16) ^ 2 ∧
    -(203 / 16 : ℝ) ^ 2 ≤ ζ ^ 2 - 26 * ζ + (5 / 8) * ζ := by
  have h := helium_screened_singlet_variational_min (13 : ℝ) ζ
  have hz : (13 : ℝ) - 5 / 16 = 203 / 16 := by norm_num
  have h26 : 2 * (13 : ℝ) = 26 := by norm_num
  constructor
  · simpa [hz, h26] using h.1
  · simpa [hz, h26] using h.2.1

/-- Exact rational 3-term Hylleraas moments of `Al¹¹⁺` at `(1, 20/1000, 3/1000)`. -/
theorem aluminium_ion_hylleraas_3term_exact :
    hyllQuadForm hyllBasis3 alHyllCoeffs3 (hyllWeightedEntry wVol) = 2199117 / 2000000 ∧
    hyllQuadForm hyllBasis3 alHyllCoeffs3 hyllKinEntry = 429513 / 400000 ∧
    hyllQuadForm hyllBasis3 alHyllCoeffs3 (hyllWeightedEntry (wPotZ 13)) = -88246733 / 3200000 ∧
    hyllQuadForm hyllBasis3 alHyllCoeffs3 hyllMPEntry = 5071 / 400000 ∧
    hyllQuadForm hyllBasis3 alHyllCoeffs3 (hyllWeightedEntry wR2) = 1370469 / 200000 ∧
    hyllQuadForm hyllBasis3 alHyllCoeffs3 (hyllWeightedEntry wU2) = 5549067 / 800000 := by
  decide +kernel

/-- Exact rational 6-term Hylleraas moments of `Al¹¹⁺` at `(1, 32/1000, 4/1000, 9/1000, 2/1000, -3/1000)`. -/
theorem aluminium_ion_hylleraas_6term_exact :
    hyllQuadForm hyllBasis6 alHyllCoeffs6 (hyllWeightedEntry wVol) = 2451407 / 2000000 ∧
    hyllQuadForm hyllBasis6 alHyllCoeffs6 hyllKinEntry = 2312491 / 2000000 ∧
    hyllQuadForm hyllBasis6 alHyllCoeffs6 (hyllWeightedEntry (wPotZ 13)) = -483416763 / 16000000 ∧
    hyllQuadForm hyllBasis6 alHyllCoeffs6 hyllMPEntry = 5607 / 500000 ∧
    hyllQuadForm hyllBasis6 alHyllCoeffs6 (hyllWeightedEntry wR2) = 1979169 / 250000 ∧
    hyllQuadForm hyllBasis6 alHyllCoeffs6 (hyllWeightedEntry wU2) = 7977519 / 1000000 := by
  decide +kernel

/-- Virial energies, Table 3 `r_rms` and `I₁₂^{nr}`, correlation moment `⟨r₁ · r₂⟩`, mass
polarization (`1.5618 a.u.`, `+0.864 meV` for `²⁷Al`, `+0.897 meV` for `²⁶Al`), finite-mass
`I₁₂^{nr}(²⁷Al) = 2082.456 eV` (`3.521 eV` below NIST `2085.97693 eV`), and `²⁷Al - ²⁶Al`
ionization isotope shift `1.655 meV` (`1.621 meV` NMS + `0.033 meV` SMP). -/
theorem aluminium_ion_hylleraas_ground_brackets :
    let r_rms_1 : ℝ := Real.sqrt ((1536 / 41209 : ℝ) / 2) * (a0 * 1e12)
    let I12_inf_1 : ℝ := (-(169 / 2 : ℝ) - (-(41209 / 256 : ℝ))) * hartree
    let r_rms_3 : ℝ := Real.sqrt (alHyll3r2 / 2) * (a0 * 1e12)
    let I12_inf_3 : ℝ := (-(169 / 2 : ℝ) - alHyll3E) * hartree
    let r_rms_6 : ℝ := Real.sqrt (alHyll6r2 / 2) * (a0 * 1e12)
    let I12_inf_6 : ℝ := (-(169 / 2 : ℝ) - alHyll6E) * hartree
    let r_dot_6 : ℝ := (alHyll6r2 - alHyll6u2) / 2
    let mp27_meV : ℝ := alHyll6mpAu * (me / alM27) * hartree * 1000
    let mp26_meV : ℝ := alHyll6mpAu * (me / alM26) * hartree * 1000
    let I12_27_6 : ℝ := (-(169 / 2 : ℝ) - alHyll6E) * alHa27 - mp27_meV / 1000
    let nms27_26_meV : ℝ := (-(169 / 2 : ℝ) - alHyll6E) * (alHa27 - alHa26) * 1000
    let smp27_26_meV : ℝ := mp26_meV - mp27_meV
    7.223 < r_rms_1 ∧ r_rms_1 < 7.225 ∧
      2080.926 < I12_inf_1 ∧ I12_inf_1 < 2080.928 ∧
      12.8410 < alHyll3k ∧ alHyll3k < 12.8412 ∧
      -161.028470 < alHyll3E ∧ alHyll3E < -161.028468 ∧
      7.273 < r_rms_3 ∧ r_rms_3 < 7.276 ∧
      2082.445 < I12_inf_3 ∧ I12_inf_3 < 2082.447 ∧
      13.0653 < alHyll6k ∧ alHyll6k < 13.0655 ∧
      -161.030439 < alHyll6E ∧ alHyll6E < -161.030437 ∧
      7.278 < r_rms_6 ∧ r_rms_6 < 7.280 ∧
      2082.498 < I12_inf_6 ∧ I12_inf_6 < 2082.501 ∧
      -1.46e-4 < r_dot_6 ∧ r_dot_6 < -1.44e-4 ∧
      1.561 < alHyll6mpAu ∧ alHyll6mpAu < 1.562 ∧
      0.863 < mp27_meV ∧ mp27_meV < 0.865 ∧
      0.896 < mp26_meV ∧ mp26_meV < 0.899 ∧
      2082.455 < I12_27_6 ∧ I12_27_6 < 2082.458 ∧
      3.519 < 2085.97693 - I12_27_6 ∧ 2085.97693 - I12_27_6 < 3.522 ∧
      1.621 < nms27_26_meV ∧ nms27_26_meV < 1.622 ∧
      0.032 < smp27_26_meV ∧ smp27_26_meV < 0.034 ∧
      1.654 < nms27_26_meV + smp27_26_meV ∧ nms27_26_meV + smp27_26_meV < 1.656 := by
  dsimp only
  have ha0_lo : (52.9177 : ℝ) < a0 * 1e12 := by norm_num [a0, hbar, me, cLight, alpha]
  have ha0_hi : a0 * 1e12 < (52.9178 : ℝ) := by norm_num [a0, hbar, me, cLight, alpha]
  have hr1_lo : (0.13651 : ℝ) < Real.sqrt ((1536 / 41209 : ℝ) / 2) :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hr1_hi : Real.sqrt ((1536 / 41209 : ℝ) / 2) < (0.13653 : ℝ) :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hr3_lo : (0.13745 : ℝ) < Real.sqrt (alHyll3r2 / 2) :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hr3_hi : Real.sqrt (alHyll3r2 / 2) < (0.13748 : ℝ) :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hr6_lo : (0.13754 : ℝ) < Real.sqrt (alHyll6r2 / 2) :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hr6_hi : Real.sqrt (alHyll6r2 / 2) < (0.13756 : ℝ) :=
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
    by norm_num [hartree, alM27, alTotalBindEv, me, cLight, alpha, eCharge, uAmu],
    by norm_num [hartree, alM27, alTotalBindEv, me, cLight, alpha, eCharge, uAmu],
    by norm_num [hartree, alM26, alTotalBindEv, me, cLight, alpha, eCharge, uAmu],
    by norm_num [hartree, alM26, alTotalBindEv, me, cLight, alpha, eCharge, uAmu],
    by norm_num [alHa27, hartree, alEta27, alM27, alTotalBindEv, me, cLight, alpha, eCharge, uAmu],
    by norm_num [alHa27, hartree, alEta27, alM27, alTotalBindEv, me, cLight, alpha, eCharge, uAmu],
    by norm_num [alHa27, hartree, alEta27, alM27, alTotalBindEv, me, cLight, alpha, eCharge, uAmu],
    by norm_num [alHa27, hartree, alEta27, alM27, alTotalBindEv, me, cLight, alpha, eCharge, uAmu],
    by norm_num [alHa27, alHa26, hartree, alEta27, alEta26, alM27, alM26, alTotalBindEv,
      me, cLight, alpha, eCharge, uAmu],
    by norm_num [alHa27, alHa26, hartree, alEta27, alEta26, alM27, alM26, alTotalBindEv,
      me, cLight, alpha, eCharge, uAmu],
    by norm_num [hartree, alM27, alM26, alTotalBindEv, me, cLight, alpha, eCharge, uAmu],
    by norm_num [hartree, alM27, alM26, alTotalBindEv, me, cLight, alpha, eCharge, uAmu],
    by norm_num [alHa27, alHa26, hartree, alEta27, alEta26, alM27, alM26, alTotalBindEv,
      me, cLight, alpha, eCharge, uAmu],
    by norm_num [alHa27, alHa26, hartree, alEta27, alEta26, alM27, alM26, alTotalBindEv,
      me, cLight, alpha, eCharge, uAmu]⟩

/-! ### 2. Singly excited `1s 2l` spectrum and soft X-ray `w, i, f` triplet of `Al XII` -/

def alExc1s : RadPoly := [(1, 0, 13)]
def alExc2sUnscr : RadPoly := [(1, 0, 13 / 2), (-13 / 2, 1, 13 / 2)]
def alExc2pUnscr : RadPoly := [(1, 1, 13 / 2)]

/-- Orthogonalized `2s` amplitude `R(r) = (1 - (13 + b) r / 3) e^{-b r}` on `1s(13)`. -/
def alExc2sOrth (b : ℚ) : RadPoly := [(1, 0, b), (-(13 + b) / 3, 1, b)]

/-- Exact rational one-electron radial Hamiltonian at `Z = 13`. -/
def alOneElecH (R : RadPoly) (l : ℕ) : ℚ :=
  let dR := radDerivBP R
  let T := (1 / 2 : ℚ) * radOverlap dR dR +
    ((l * (l + 1) : ℕ) : ℚ) / 2 * radInt (radMul R R)
  let V := -13 * radInt ((radMul R R).map fun (c, n, a) => (c, n + 1, a))
  (T + V) / radNormSq R

def alExc2SEnergy (b : ℚ) (singlet : Bool) : ℚ :=
  let R2s := alExc2sOrth b
  let J := radJ alExc1s R2s
  let K := radK alExc1s R2s 0
  alOneElecH alExc1s 0 + alOneElecH R2s 0 + if singlet then J + K else J - K

def alExc2PEnergy (b : ℚ) (singlet : Bool) : ℚ :=
  let R2p : RadPoly := [(1, 1, b)]
  let J := radJ alExc1s R2p
  let K := radK alExc1s R2p 1
  alOneElecH alExc1s 0 + alOneElecH R2p 1 + if singlet then J + K else J - K

def alExc21S_H11 : ℚ := 2 * alOneElecH alExc1s 0 + radJ alExc1s alExc1s
def alExc21S_H22 : ℚ := alExc2SEnergy (604383 / 100000) true
def alExc21S_H12Sq : ℚ :=
  let R2s := alExc2sOrth (604383 / 100000)
  let r0 := slaterRk (radMul alExc1s alExc1s) (radMul alExc1s R2s) 0
  2 * r0 ^ 2 / (radNormSq alExc1s ^ 3 * radNormSq R2s)

/-- Exact first-order Slater integrals at `Z = 13` and exact variational excited witnesses of `Al XII`. -/
theorem aluminium_xii_excited_slater_exact :
    radJ alExc1s alExc2sUnscr = 221 / 81 ∧
    radK alExc1s alExc2sUnscr 0 = 208 / 729 ∧
    radJ alExc1s alExc2pUnscr = 767 / 243 ∧
    radK alExc1s alExc2pUnscr 1 = 1456 / 6561 ∧
    radOverlap alExc1s (alExc2sOrth (625253 / 100000)) = 0 ∧
    radOverlap alExc1s (alExc2sOrth (604383 / 100000)) = 0 ∧
    (-103.224425 : ℚ) < alExc2SEnergy (625253 / 100000) false ∧
      alExc2SEnergy (625253 / 100000) false < -103.224410 ∧
    alExc21S_H11 = -1287 / 8 ∧
    (-102.749800 : ℚ) < alExc21S_H22 ∧ alExc21S_H22 < -102.749785 ∧
    (2.153725 : ℚ) < alExc21S_H12Sq ∧ alExc21S_H12Sq < 2.153745 ∧
    (-102.757100 : ℚ) < alExc2PEnergy (612906 / 100000) false ∧
      alExc2PEnergy (612906 / 100000) false < -102.757085 ∧
    (-102.393130 : ℚ) < alExc2PEnergy (595899 / 100000) true ∧
      alExc2PEnergy (595899 / 100000) true < -102.393115 := by
  decide +kernel

/-- Tight wavelength bracket helper for `²⁷Al` transitions: `lam = hcNm / (dE * alHa27)`. -/
private lemma alSpecWavelength_bounds {dE dE_lo dE_hi lam_lo lam_hi : ℝ}
    (hdE_pos : 0 < dE_lo) (hdE_lo : dE_lo < dE) (hdE_hi : dE < dE_hi)
    (hlam_lo_pos : 0 < lam_lo)
    (h1 : lam_lo * (dE_hi * 27.210834) < 1239.8419)
    (h2 : 1239.8420 < lam_hi * (dE_lo * 27.210832)) :
    lam_lo < hcNm / (dE * alHa27) ∧ hcNm / (dE * alHa27) < lam_hi := by
  obtain ⟨hHa_lo, hHa_hi⟩ := alHa27_bounds
  have hhc_lo : (1239.8419 : ℝ) < hcNm := by norm_num [hcNm, hPlanck, cLight, eCharge]
  have hhc_hi : hcNm < (1239.8420 : ℝ) := by norm_num [hcNm, hPlanck, cLight, eCharge]
  have hd_pos : 0 < dE := lt_trans hdE_pos hdE_lo
  have hden_pos : 0 < dE * alHa27 := mul_pos hd_pos (lt_trans (by norm_num) hHa_lo)
  have hden_lo : dE_lo * 27.210832 < dE * alHa27 :=
    mul_lt_mul hdE_lo hHa_lo.le (by norm_num) hd_pos.le
  have hden_hi : dE * alHa27 < dE_hi * 27.210834 :=
    mul_lt_mul hdE_hi hHa_hi.le (lt_trans (by norm_num) hHa_lo) (lt_trans hdE_pos (lt_trans hdE_lo hdE_hi)).le
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden_pos]
    exact lt_trans (lt_trans (mul_lt_mul_of_pos_left hden_hi hlam_lo_pos) h1) hhc_lo
  · rw [div_lt_iff₀ hden_pos]
    have hlam_hi_pos : 0 < lam_hi :=
      pos_of_mul_pos_left (lt_trans (by norm_num) h2) (by nlinarith only [hdE_pos])
    exact lt_trans hhc_hi (lt_trans h2 (mul_lt_mul_of_pos_left hden_lo hlam_hi_pos))

/-- Complete `Al XII` excited ordering (`1¹S₀ < 2³S₁ < 2³P° < 2¹S₀ < 2¹P° < -84.5 Ha`),
widened `2³P° < 2¹S₀` crossing (`+1.206 eV`), astrophysical soft X-ray `w, i, f` triplet
(`0.7771, 0.7819, 0.7882 nm`, all within `0.18%` of NIST `0.7757, 0.7807, 0.7872 nm`),
and extreme-UV `2³P° → 2³S₁` transition (`97.50 nm`). -/
theorem aluminium_xii_soft_xray_triplet_and_crossing :
    let E_gnd : ℝ := alHyll6E
    let E_23S : ℝ := (alExc2SEnergy (625253 / 100000) false : ℝ)
    let H11 : ℝ := (alExc21S_H11 : ℝ)
    let H22 : ℝ := (alExc21S_H22 : ℝ)
    let H12sq : ℝ := (alExc21S_H12Sq : ℝ)
    let E_21S : ℝ := (H11 + H22 + Real.sqrt ((H11 - H22) ^ 2 + 4 * H12sq)) / 2
    let E_23P : ℝ := (alExc2PEnergy (612906 / 100000) false : ℝ)
    let E_21P : ℝ := (alExc2PEnergy (595899 / 100000) true : ℝ)
    let lam_w : ℝ := hcNm / ((E_21P - E_gnd) * alHa27)
    let lam_i : ℝ := hcNm / ((E_23P - E_gnd) * alHa27)
    let lam_f : ℝ := hcNm / ((E_23S - E_gnd) * alHa27)
    let lam_euv : ℝ := hcNm / ((E_23P - E_23S) * alHa27)
    (-102.71278 : ℝ) < E_21S ∧ E_21S < -102.71274 ∧
      E_gnd < E_23S ∧ E_23S < E_23P ∧ E_23P < E_21S ∧ E_21S < E_21P ∧ E_21P < -(169 / 2) ∧
      1.205 < (E_21S - E_23P) * alHa27 ∧ (E_21S - E_23P) * alHa27 < 1.208 ∧
      0.7770 < lam_w ∧ lam_w < 0.7772 ∧
      0.7818 < lam_i ∧ lam_i < 0.7820 ∧
      0.7881 < lam_f ∧ lam_f < 0.7883 ∧
      97.49 < lam_euv ∧ lam_euv < 97.52 := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, h23S_lo_q, h23S_hi_q, h11_q, h22_lo_q, h22_hi_q,
      h12_lo_q, h12_hi_q, h23P_lo_q, h23P_hi_q, h21P_lo_q, h21P_hi_q⟩ :=
    aluminium_xii_excited_slater_exact
  have h23S_lo := rat_lt_realCast (x := (-103.224425 : ℝ)) (by norm_num) h23S_lo_q
  have h23S_hi := realCast_lt_rat h23S_hi_q (x := (-103.224410 : ℝ)) (by norm_num)
  have h11_eq : (alExc21S_H11 : ℝ) = -1287 / 8 := by exact_mod_cast h11_q
  have h22_lo := rat_lt_realCast (x := (-102.749800 : ℝ)) (by norm_num) h22_lo_q
  have h22_hi := realCast_lt_rat h22_hi_q (x := (-102.749785 : ℝ)) (by norm_num)
  have h12_lo := rat_lt_realCast (x := (2.153725 : ℝ)) (by norm_num) h12_lo_q
  have h12_hi := realCast_lt_rat h12_hi_q (x := (2.153745 : ℝ)) (by norm_num)
  have h23P_lo := rat_lt_realCast (x := (-102.757100 : ℝ)) (by norm_num) h23P_lo_q
  have h23P_hi := realCast_lt_rat h23P_hi_q (x := (-102.757085 : ℝ)) (by norm_num)
  have h21P_lo := rat_lt_realCast (x := (-102.393130 : ℝ)) (by norm_num) h21P_lo_q
  have h21P_hi := realCast_lt_rat h21P_hi_q (x := (-102.393115 : ℝ)) (by norm_num)
  have hgnd_lo : (-161.030439 : ℝ) < alHyll6E := by norm_num
  have hgnd_hi : alHyll6E < (-161.030437 : ℝ) := by norm_num
  set disc := ((alExc21S_H11 : ℝ) - (alExc21S_H22 : ℝ)) ^ 2 + 4 * (alExc21S_H12Sq : ℝ)
  have hdiff_lo : (-58.125216 : ℝ) < (alExc21S_H11 : ℝ) - (alExc21S_H22 : ℝ) := by
    rw [h11_eq]; linarith only [h22_hi]
  have hdiff_hi : (alExc21S_H11 : ℝ) - (alExc21S_H22 : ℝ) < (-58.125199 : ℝ) := by
    rw [h11_eq]; linarith only [h22_lo]
  have hsq_lo : (58.19924 : ℝ) < Real.sqrt disc :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hdiff_lo, hdiff_hi, h12_lo])
  have hsq_hi : Real.sqrt disc < (58.19929 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by nlinarith only [hdiff_lo, hdiff_hi, h12_hi])
  set E_21S := ((alExc21S_H11 : ℝ) + (alExc21S_H22 : ℝ) + Real.sqrt disc) / 2
  have h21S_lo : (-102.71278 : ℝ) < E_21S := by dsimp [E_21S]; rw [h11_eq]; linarith only [h22_lo, hsq_lo]
  have h21S_hi : E_21S < (-102.71274 : ℝ) := by dsimp [E_21S]; rw [h11_eq]; linarith only [h22_hi, hsq_hi]
  obtain ⟨hHa_lo, hHa_hi⟩ := alHa27_bounds
  have hw := alSpecWavelength_bounds (dE := (alExc2PEnergy (595899 / 100000) true : ℝ) - alHyll6E)
    (dE_lo := 58.63730) (dE_hi := 58.63733) (lam_lo := 0.7770) (lam_hi := 0.7772)
    (by norm_num) (by linarith only [h21P_lo, hgnd_hi]) (by linarith only [h21P_hi, hgnd_lo])
    (by norm_num) (by norm_num) (by norm_num)
  have hi := alSpecWavelength_bounds (dE := (alExc2PEnergy (612906 / 100000) false : ℝ) - alHyll6E)
    (dE_lo := 58.27333) (dE_hi := 58.27336) (lam_lo := 0.7818) (lam_hi := 0.7820)
    (by norm_num) (by linarith only [h23P_lo, hgnd_hi]) (by linarith only [h23P_hi, hgnd_lo])
    (by norm_num) (by norm_num) (by norm_num)
  have hf := alSpecWavelength_bounds (dE := (alExc2SEnergy (625253 / 100000) false : ℝ) - alHyll6E)
    (dE_lo := 57.80601) (dE_hi := 57.80604) (lam_lo := 0.7881) (lam_hi := 0.7883)
    (by norm_num) (by linarith only [h23S_lo, hgnd_hi]) (by linarith only [h23S_hi, hgnd_lo])
    (by norm_num) (by norm_num) (by norm_num)
  have heuv := alSpecWavelength_bounds
    (dE := (alExc2PEnergy (612906 / 100000) false : ℝ) - (alExc2SEnergy (625253 / 100000) false : ℝ))
    (dE_lo := 0.46730) (dE_hi := 0.46735) (lam_lo := 97.49) (lam_hi := 97.52)
    (by norm_num) (by linarith only [h23P_lo, h23S_hi]) (by linarith only [h23P_hi, h23S_lo])
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h21S_lo, h21S_hi,
    by linarith only [hgnd_hi, h23S_lo], by linarith only [h23S_hi, h23P_lo],
    by linarith only [h23P_hi, h21S_lo], by linarith only [h21S_hi, h21P_lo],
    by linarith only [h21P_hi],
    by nlinarith only [h21S_lo, h23P_hi, hHa_lo], by nlinarith only [h21S_hi, h23P_lo, hHa_hi],
    hw.1, hw.2, hi.1, hi.2, hf.1, hf.2, heuv.1, heuv.2⟩

/-! ### 3. Lithium-like `Al XI` (`Al¹⁰⁺`): Table 4 `2s`, Wilson `2s`, `K → L` cliff, and `2²P° → 2²S` -/

def alOrb1s : RadPoly := [(1, 0, alCoreExpQ)]

/-- Orthogonalized `2s` orbital `(r - 3 / (203/16 + b)) e^{-b r}` on the common `1s(203/16)²` core. -/
def alOrb2sOrth (b : ℚ) : RadPoly := [(1, 1, b), (-3 / (alCoreExpQ + b), 0, b)]

/-- Core-screened one-valence Hamiltonian `h'_l = h_l + 2 F⁰_{C,l} - G^l_{C,l}/(2l+1)` at `Z = 13`. -/
def alValEffH (R : RadPoly) (l : ℕ) : ℚ :=
  alOneElecH R l + 2 * radJ alOrb1s R - radK alOrb1s R l

def alDetEnergy (R : RadPoly) (l : ℕ) : ℚ := alFrozenCoreQ + alValEffH R l

def alOrb2sXI : RadPoly := alOrb2sOrth (591512 / 100000)

/-- Three-parameter Wilson `2s` orbital orthogonalized to `1s(203/16)`. -/
def alOrb2sXI_wilson : RadPoly :=
  let b1 : ℚ := 578418 / 100000
  let w : ℚ := 16020 / 100000
  let b2 : ℚ := 1240611 / 100000
  let pr : RadPoly := [(1, 1, b1), (w, 1, b2)]
  let p1 : RadPoly := [(1, 0, b1), (w, 0, b2)]
  let t : ℚ := radOverlap alOrb1s pr / radOverlap alOrb1s p1
  [(1, 1, b1), (w, 1, b2), (-t, 0, b1), (-t * w, 0, b2)]

def alOrb2pXI : RadPoly := [(1, 1, 565664 / 100000)]

theorem aluminium_xi_exact :
    radOverlap alOrb1s alOrb2sXI = 0 ∧
    radOverlap alOrb1s alOrb2sXI_wilson = 0 ∧
    (-177.160216 : ℚ) < alDetEnergy alOrb2sXI 0 ∧ alDetEnergy alOrb2sXI 0 < -177.160210 ∧
    (-177.173340 : ℚ) < alDetEnergy alOrb2sXI_wilson 0 ∧
      alDetEnergy alOrb2sXI_wilson 0 < -177.173330 ∧
    (-176.365220 : ℚ) < alDetEnergy alOrb2pXI 1 ∧ alDetEnergy alOrb2pXI 1 < -176.365210 ∧
    (0.20938 : ℚ) < radTransProd alOrb2sXI alOrb2pXI 1 1 ∧
      radTransProd alOrb2sXI alOrb2pXI 1 1 < 0.20939 := by
  decide +kernel

/-- `Al XI` ionization thresholds (`440.477 eV`, Wilson `440.834 eV`, within `0.27%` of NIST
`442.005 eV`), `K → L` shell cliff (`4.7242` vs NIST `4.7194`, within `0.11%`), and `2²P° → 2²S`
resonance wavelength (`57.31 nm`, within `3.1%` of the coronal centroid `55.60 nm`), oscillator
strength (`0.1110`), and radiative lifetime (`1.33 ns`). -/
theorem aluminium_xi_cliff_and_resonance :
    let E2 : ℝ := (alDetEnergy alOrb2sXI 0 : ℝ)
    let E3 : ℝ := (alDetEnergy alOrb2sXI_wilson 0 : ℝ)
    let E2p : ℝ := (alDetEnergy alOrb2pXI 1 : ℝ)
    let I11_2 : ℝ := ((alFrozenCoreQ : ℝ) - E2) * alHa27
    let I11_3 : ℝ := ((alFrozenCoreQ : ℝ) - E3) * alHa27
    let I12_1 : ℝ := (-(169 / 2 : ℝ) - (alFrozenCoreQ : ℝ)) * alHa27
    let dE : ℝ := E2p - E2
    let lam : ℝ := hcNm / (dE * alHa27)
    let lam_nist_mean : ℝ := (4 * 55.00 + 2 * 56.81) / 6
    let f : ℝ := (2 / 3 : ℝ) * dE * (radTransProd alOrb2sXI alOrb2pXI 1 1 : ℝ)
    let A : ℝ := radRatePref * dE ^ 2 * f
    440.476 < I11_2 ∧ I11_2 < 440.478 ∧
      440.833 < I11_3 ∧ I11_3 < 440.835 ∧
      |I11_3 - 442.005| / 442.005 < 0.0027 ∧
      4.724 < I12_1 / I11_2 ∧ I12_1 / I11_2 < 4.725 ∧
      4.719 < (2085.97693 : ℝ) / 442.005 ∧ (2085.97693 : ℝ) / 442.005 < 4.720 ∧
      0.79499 < dE ∧ dE < 0.79501 ∧
      57.30 < lam ∧ lam < 57.33 ∧
      55.60 < lam_nist_mean ∧ lam_nist_mean < 55.61 ∧
      |lam - lam_nist_mean| / lam_nist_mean < 0.0312 ∧
      0.1109 < f ∧ f < 0.1111 ∧
      1.32e-9 < 1 / A ∧ 1 / A < 1.34e-9 := by
  dsimp only
  obtain ⟨_, _, h2_lo_q, h2_hi_q, h3_lo_q, h3_hi_q, h2p_lo_q, h2p_hi_q, hdip_lo_q, hdip_hi_q⟩ :=
    aluminium_xi_exact
  have h2_lo := rat_lt_realCast (x := (-177.160216 : ℝ)) (by norm_num) h2_lo_q
  have h2_hi := realCast_lt_rat h2_hi_q (x := (-177.160210 : ℝ)) (by norm_num)
  have h3_lo := rat_lt_realCast (x := (-177.173340 : ℝ)) (by norm_num) h3_lo_q
  have h3_hi := realCast_lt_rat h3_hi_q (x := (-177.173330 : ℝ)) (by norm_num)
  have h2p_lo := rat_lt_realCast (x := (-176.365220 : ℝ)) (by norm_num) h2p_lo_q
  have h2p_hi := realCast_lt_rat h2p_hi_q (x := (-176.365210 : ℝ)) (by norm_num)
  have hdip_lo := rat_lt_realCast (x := (0.20938 : ℝ)) (by norm_num) hdip_lo_q
  have hdip_hi := realCast_lt_rat hdip_hi_q (x := (0.20939 : ℝ)) (by norm_num)
  have hcore : (alFrozenCoreQ : ℝ) = -41209 / 256 := by unfold alFrozenCoreQ; norm_num
  obtain ⟨hHa_lo, hHa_hi⟩ := alHa27_bounds
  have hI2_lo : (440.476 : ℝ) < ((alFrozenCoreQ : ℝ) - (alDetEnergy alOrb2sXI 0 : ℝ)) * alHa27 := by
    nlinarith only [h2_hi, hcore, hHa_lo]
  have hI2_hi : ((alFrozenCoreQ : ℝ) - (alDetEnergy alOrb2sXI 0 : ℝ)) * alHa27 < 440.478 := by
    nlinarith only [h2_lo, hcore, hHa_hi]
  have hI3_lo : (440.833 : ℝ) < ((alFrozenCoreQ : ℝ) - (alDetEnergy alOrb2sXI_wilson 0 : ℝ)) * alHa27 := by
    nlinarith only [h3_hi, hcore, hHa_lo]
  have hI3_hi : ((alFrozenCoreQ : ℝ) - (alDetEnergy alOrb2sXI_wilson 0 : ℝ)) * alHa27 < 440.835 := by
    nlinarith only [h3_lo, hcore, hHa_hi]
  have hI12_lo : (2080.880 : ℝ) < (-(169 / 2 : ℝ) - (alFrozenCoreQ : ℝ)) * alHa27 := by
    nlinarith only [hcore, hHa_lo]
  have hI12_hi : (-(169 / 2 : ℝ) - (alFrozenCoreQ : ℝ)) * alHa27 < 2080.890 := by
    nlinarith only [hcore, hHa_hi]
  have hI2_pos : (0 : ℝ) < ((alFrozenCoreQ : ℝ) - (alDetEnergy alOrb2sXI 0 : ℝ)) * alHa27 :=
    lt_trans (by norm_num) hI2_lo
  set dE := (alDetEnergy alOrb2pXI 1 : ℝ) - (alDetEnergy alOrb2sXI 0 : ℝ)
  set dip := (radTransProd alOrb2sXI alOrb2pXI 1 1 : ℝ)
  have hd_lo : (0.79499 : ℝ) < dE := by linarith only [h2p_lo, h2_hi]
  have hd_hi : dE < (0.79501 : ℝ) := by linarith only [h2p_hi, h2_lo]
  have hlam := alSpecWavelength_bounds (dE := dE) (dE_lo := 0.79499) (dE_hi := 0.79501)
    (lam_lo := 57.30) (lam_hi := 57.33) (by norm_num) hd_lo hd_hi
    (by norm_num) (by norm_num) (by norm_num)
  have hf_lo : (0.1109 : ℝ) < (2 / 3 : ℝ) * dE * dip := by nlinarith only [hd_lo, hdip_lo]
  have hf_hi : (2 / 3 : ℝ) * dE * dip < (0.1111 : ℝ) := by nlinarith only [hd_lo, hd_hi, hdip_lo, hdip_hi]
  have hsq_lo : (0.63200 : ℝ) < dE ^ 2 := by nlinarith only [hd_lo]
  have hsq_hi : dE ^ 2 < (0.63205 : ℝ) := by nlinarith only [hd_lo, hd_hi]
  have hP_lo : (1.070e10 : ℝ) < radRatePref := by norm_num [radRatePref, alpha, hartreeJ, hbar, me, cLight]
  have hP_hi : radRatePref < (1.072e10 : ℝ) := by norm_num [radRatePref, alpha, hartreeJ, hbar, me, cLight]
  set A := radRatePref * dE ^ 2 * ((2 / 3 : ℝ) * dE * dip)
  have hA_lo : (7.49e8 : ℝ) < A := by
    have hfd : (0.63200 : ℝ) * 0.1109 < dE ^ 2 * ((2 / 3 : ℝ) * dE * dip) := by nlinarith only [hsq_lo, hf_lo]
    have hassoc : A = radRatePref * (dE ^ 2 * ((2 / 3 : ℝ) * dE * dip)) := by unfold A; ring
    rw [hassoc]; nlinarith only [hP_lo, hfd]
  have hA_hi : A < (7.54e8 : ℝ) := by
    have hfd : dE ^ 2 * ((2 / 3 : ℝ) * dE * dip) < (0.63205 : ℝ) * 0.1111 := by
      nlinarith only [hsq_lo, hsq_hi, hf_lo, hf_hi]
    have hassoc : A = radRatePref * (dE ^ 2 * ((2 / 3 : ℝ) * dE * dip)) := by unfold A; ring
    rw [hassoc]; nlinarith only [hP_lo, hP_hi, hsq_lo, hf_lo, hfd]
  have hA_pos : 0 < A := lt_trans (by norm_num) hA_lo
  refine ⟨hI2_lo, hI2_hi, hI3_lo, hI3_hi, ?_, ?_, ?_, by norm_num, by norm_num,
    hd_lo, hd_hi, hlam.1, hlam.2, by norm_num, by norm_num, ?_, hf_lo, hf_hi, ?_, ?_⟩
  · rw [div_lt_iff₀ (by norm_num), abs_lt]; constructor <;> linarith
  · rw [lt_div_iff₀ hI2_pos]; nlinarith only [hI12_lo, hI2_hi]
  · rw [div_lt_iff₀ hI2_pos]; nlinarith only [hI12_hi, hI2_lo]
  · rw [div_lt_iff₀ (by norm_num), abs_lt]; constructor <;> linarith [hlam.1, hlam.2]
  · rw [lt_div_iff₀ hA_pos]; nlinarith only [hA_hi]
  · rw [div_lt_iff₀ hA_pos]; nlinarith only [hA_lo]

/-! ### 4. Beryllium-like `Al X` (`Al⁹⁺`): single determinant and `{2s², 2p²} ¹S₀` CI -/

def alOrb2sX : RadPoly := alOrb2sOrth (579897 / 100000)
def alOrb2pX : RadPoly := [(1, 1, 537946 / 100000)]

def alXH11 : ℚ := alFrozenCoreQ + 2 * alValEffH alOrb2sX 0 + radJ alOrb2sX alOrb2sX
def alXH22 : ℚ :=
  alFrozenCoreQ + 2 * alValEffH alOrb2pX 1 + radJ alOrb2pX alOrb2pX +
    (2 / 5 : ℚ) * radFk alOrb2pX 2
def alXH12Sq : ℚ := (1 / 3 : ℚ) * (radGk alOrb2sX alOrb2pX 1) ^ 2

theorem aluminium_x_slater_exact :
    radOverlap alOrb1s alOrb2sX = 0 ∧
    (-191.584925 : ℚ) < alXH11 ∧ alXH11 < -191.584919 ∧
    (-189.352295 : ℚ) < alXH22 ∧ alXH22 < -189.352285 ∧
    (0.394225 : ℚ) < alXH12Sq ∧ alXH12Sq < 0.394235 := by
  decide +kernel

noncomputable abbrev alXCI_E : ℝ :=
  ((alXH11 : ℝ) + (alXH22 : ℝ) -
    Real.sqrt (((alXH11 : ℝ) - (alXH22 : ℝ)) ^ 2 + 4 * (alXH12Sq : ℝ))) / 2

/-- The `{2s², 2p²} ¹S₀` CI ground state of `Al⁹⁺` lies at `-191.74939 Ha`, contributing
`+4.475 eV` of intravalence correlation (`6.42%` `2p²` admixture), raising `I₁₀` from
`392.508` to `396.984 eV`, and removing `72.9%` of the single-determinant error relative
to NIST `398.65 eV`. -/
theorem aluminium_x_ci_and_ionization :
    (-191.74941 : ℝ) < alXCI_E ∧ alXCI_E < -191.74937 ∧
      let I10_det : ℝ := ((alDetEnergy alOrb2sXI 0 : ℝ) - (alXH11 : ℝ)) * alHa27
      let I10_ci : ℝ := ((alDetEnergy alOrb2sXI 0 : ℝ) - alXCI_E) * alHa27
      let dE : ℝ := ((alXH11 : ℝ) - alXCI_E) * alHa27
      let w : ℝ := (alXH12Sq : ℝ) / (((alXH22 : ℝ) - alXCI_E) ^ 2 + (alXH12Sq : ℝ))
      392.507 < I10_det ∧ I10_det < 392.510 ∧
        396.982 < I10_ci ∧ I10_ci < 396.986 ∧
        4.474 < dE ∧ dE < 4.477 ∧
        0.0641 < w ∧ w < 0.0644 ∧
        0.728 < dE / (398.65 - I10_det) ∧ dE / (398.65 - I10_det) < 0.731 := by
  dsimp only
  obtain ⟨_, h11_lo_q, h11_hi_q, h22_lo_q, h22_hi_q, h12_lo_q, h12_hi_q⟩ := aluminium_x_slater_exact
  obtain ⟨_, _, h11e_lo_q, h11e_hi_q, _⟩ := aluminium_xi_exact
  have h11_lo := rat_lt_realCast (x := (-191.584925 : ℝ)) (by norm_num) h11_lo_q
  have h11_hi := realCast_lt_rat h11_hi_q (x := (-191.584919 : ℝ)) (by norm_num)
  have h22_lo := rat_lt_realCast (x := (-189.352295 : ℝ)) (by norm_num) h22_lo_q
  have h22_hi := realCast_lt_rat h22_hi_q (x := (-189.352285 : ℝ)) (by norm_num)
  have h12_lo := rat_lt_realCast (x := (0.394225 : ℝ)) (by norm_num) h12_lo_q
  have h12_hi := realCast_lt_rat h12_hi_q (x := (0.394235 : ℝ)) (by norm_num)
  have h11e_lo := rat_lt_realCast (x := (-177.160216 : ℝ)) (by norm_num) h11e_lo_q
  have h11e_hi := realCast_lt_rat h11e_hi_q (x := (-177.160210 : ℝ)) (by norm_num)
  set disc := ((alXH11 : ℝ) - (alXH22 : ℝ)) ^ 2 + 4 * (alXH12Sq : ℝ)
  have hd_lo : (-2.232641 : ℝ) < (alXH11 : ℝ) - (alXH22 : ℝ) := by linarith only [h11_lo, h22_hi]
  have hd_hi : (alXH11 : ℝ) - (alXH22 : ℝ) < -2.232623 := by linarith only [h11_hi, h22_lo]
  have hsq_lo : (2.56154 : ℝ) < Real.sqrt disc :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hd_lo, hd_hi, h12_lo])
  have hsq_hi : Real.sqrt disc < (2.56159 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by nlinarith only [hd_lo, hd_hi, h12_hi])
  have hE_lo : (-191.74941 : ℝ) < alXCI_E := by unfold alXCI_E; linarith only [h11_lo, h22_lo, hsq_hi]
  have hE_hi : alXCI_E < (-191.74937 : ℝ) := by unfold alXCI_E; linarith only [h11_hi, h22_hi, hsq_lo]
  obtain ⟨hHa_lo, hHa_hi⟩ := alHa27_bounds
  have hI10d_lo : (392.507 : ℝ) < ((alDetEnergy alOrb2sXI 0 : ℝ) - (alXH11 : ℝ)) * alHa27 := by
    nlinarith only [h11e_lo, h11_hi, hHa_lo]
  have hI10d_hi : ((alDetEnergy alOrb2sXI 0 : ℝ) - (alXH11 : ℝ)) * alHa27 < 392.510 := by
    nlinarith only [h11e_hi, h11_lo, hHa_hi]
  have hdE_lo : (4.474 : ℝ) < ((alXH11 : ℝ) - alXCI_E) * alHa27 := by
    nlinarith only [h11_lo, hE_hi, hHa_lo]
  have hdE_hi : ((alXH11 : ℝ) - alXCI_E) * alHa27 < 4.477 := by
    nlinarith only [h11_hi, hE_lo, hHa_hi]
  have hgap_lo : (2.39707 : ℝ) < (alXH22 : ℝ) - alXCI_E := by linarith only [h22_lo, hE_hi]
  have hgap_hi : (alXH22 : ℝ) - alXCI_E < (2.39713 : ℝ) := by linarith only [h22_hi, hE_lo]
  have hden_pos : (0 : ℝ) < ((alXH22 : ℝ) - alXCI_E) ^ 2 + (alXH12Sq : ℝ) := by positivity
  have herr_pos : (0 : ℝ) < 398.65 - ((alDetEnergy alOrb2sXI 0 : ℝ) - (alXH11 : ℝ)) * alHa27 := by
    linarith only [hI10d_hi]
  refine ⟨hE_lo, hE_hi, hI10d_lo, hI10d_hi,
    by nlinarith only [h11e_lo, hE_hi, hHa_lo], by nlinarith only [h11e_hi, hE_lo, hHa_hi],
    hdE_lo, hdE_hi, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hden_pos]; nlinarith only [h12_lo, h12_hi, hgap_lo, hgap_hi]
  · rw [div_lt_iff₀ hden_pos]; nlinarith only [h12_lo, h12_hi, hgap_lo, hgap_hi]
  · rw [lt_div_iff₀ herr_pos]; linarith only [hdE_lo, hI10d_lo]
  · rw [div_lt_iff₀ herr_pos]; linarith only [hdE_hi, hI10d_hi]

/-! ### 5. Exact Table 4 SZ/DZ common-core cations `Al IX`–`Al VI` and `Al VI` selective CI -/

/-- General common-core `1s² 2s² 2pⁿ` term energy at `Z = 13` with `F²_{pp}` coefficient `f2c`. -/
def alShell2pnTerm (n : ℕ) (f2c : ℚ) (R2s R2p : RadPoly) : ℚ :=
  alFrozenCoreQ + 2 * alValEffH R2s 0 + radJ R2s R2s +
    (n : ℚ) * alValEffH R2p 1 + (2 * n : ℚ) * radJ R2s R2p -
    ((n : ℚ) / 3) * radGk R2s R2p 1 +
    ((n * (n - 1) / 2 : ℕ) : ℚ) * radJ R2p R2p + f2c * radFk R2p 2

-- Exact Table 4 5-decimal SZ and DZ orbitals for Al IX (Al8+), Al VIII (Al7+), Al VII (Al6+), Al VI (Al5+)
def alTab4_2sIX_SZ : RadPoly := alOrb2sOrth (567181 / 100000)
def alTab4_2pIX_SZ : RadPoly := [(1, 1, 535958 / 100000)]
def alTab4_2sIX_DZ : RadPoly := alOrb2sOrth (567206 / 100000)
def alTab4_2pIX_DZ : RadPoly := [(1, 1, 511795 / 100000), (33392 / 100000, 1, 937347 / 100000)]

def alTab4_2sVIII_SZ : RadPoly := alOrb2sOrth (554499 / 100000)
def alTab4_2pVIII_SZ : RadPoly := [(1, 1, 518435 / 100000)]
def alTab4_2sVIII_DZ : RadPoly := alOrb2sOrth (554571 / 100000)
def alTab4_2pVIII_DZ : RadPoly := [(1, 1, 484094 / 100000), (50291 / 100000, 1, 869944 / 100000)]

def alTab4_2sVII_SZ : RadPoly := alOrb2sOrth (541879 / 100000)
def alTab4_2pVII_SZ : RadPoly := [(1, 1, 500876 / 100000)]
def alTab4_2sVII_DZ : RadPoly := alOrb2sOrth (542030 / 100000)
def alTab4_2pVII_DZ : RadPoly := [(1, 1, 456284 / 100000), (70909 / 100000, 1, 822233 / 100000)]

def alTab4_2sVI_SZ : RadPoly := alOrb2sOrth (529747 / 100000)
def alTab4_2pVI_SZ : RadPoly := [(1, 1, 480270 / 100000)]
def alTab4_2sVI_DZ : RadPoly := alOrb2sOrth (530052 / 100000)
def alTab4_2pVI_DZ : RadPoly := [(1, 1, 420657 / 100000), (107797 / 100000, 1, 773147 / 100000)]

def alVI_2p6_E : ℚ :=
  alFrozenCoreQ + 6 * alValEffH alTab4_2pVI_DZ 1 + 15 * radJ alTab4_2pVI_DZ alTab4_2pVI_DZ -
    (6 / 5 : ℚ) * radFk alTab4_2pVI_DZ 2

def alVI_CI_H12Sq : ℚ := (1 / 3 : ℚ) * (radGk alTab4_2sVI_DZ alTab4_2pVI_DZ 1) ^ 2

theorem aluminium_table4_cations_and_alvi_exact :
    (-203.666173 : ℚ) < alShell2pnTerm 1 0 alTab4_2sIX_SZ alTab4_2pIX_SZ ∧
      alShell2pnTerm 1 0 alTab4_2sIX_SZ alTab4_2pIX_SZ < -203.666169 ∧
    (-203.679742 : ℚ) < alShell2pnTerm 1 0 alTab4_2sIX_DZ alTab4_2pIX_DZ ∧
      alShell2pnTerm 1 0 alTab4_2sIX_DZ alTab4_2pIX_DZ < -203.679738 ∧
    (-214.056890 : ℚ) < alShell2pnTerm 2 (-1 / 5) alTab4_2sVIII_SZ alTab4_2pVIII_SZ ∧
      alShell2pnTerm 2 (-1 / 5) alTab4_2sVIII_SZ alTab4_2pVIII_SZ < -214.056886 ∧
    (-214.102527 : ℚ) < alShell2pnTerm 2 (-1 / 5) alTab4_2sVIII_DZ alTab4_2pVIII_DZ ∧
      alShell2pnTerm 2 (-1 / 5) alTab4_2sVIII_DZ alTab4_2pVIII_DZ < -214.102523 ∧
    (-222.842487 : ℚ) < alShell2pnTerm 3 (-3 / 5) alTab4_2sVII_SZ alTab4_2pVII_SZ ∧
      alShell2pnTerm 3 (-3 / 5) alTab4_2sVII_SZ alTab4_2pVII_SZ < -222.842483 ∧
    (-222.946630 : ℚ) < alShell2pnTerm 3 (-3 / 5) alTab4_2sVII_DZ alTab4_2pVII_DZ ∧
      alShell2pnTerm 3 (-3 / 5) alTab4_2sVII_DZ alTab4_2pVII_DZ < -222.946626 ∧
    (-229.600419 : ℚ) < alShell2pnTerm 4 (-3 / 5) alTab4_2sVI_SZ alTab4_2pVI_SZ ∧
      alShell2pnTerm 4 (-3 / 5) alTab4_2sVI_SZ alTab4_2pVI_SZ < -229.600415 ∧
    (-229.827195 : ℚ) < alShell2pnTerm 4 (-3 / 5) alTab4_2sVI_DZ alTab4_2pVI_DZ ∧
      alShell2pnTerm 4 (-3 / 5) alTab4_2sVI_DZ alTab4_2pVI_DZ < -229.827191 ∧
    (0.793905 : ℚ) < radFk alTab4_2pVI_DZ 2 ∧ radFk alTab4_2pVI_DZ 2 < 0.793915 ∧
    (-226.493615 : ℚ) < alVI_2p6_E ∧ alVI_2p6_E < -226.493607 ∧
    (0.327520 : ℚ) < alVI_CI_H12Sq ∧ alVI_CI_H12Sq < 0.327527 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- Complete Table 5 `I₉, I₈, I₇, I₆` ionization ladder (both SZ and DZ), `Al VI` `2p⁴`
single-configuration ratio `3/2`, and selective `{2s² 2p⁴, 2p⁶} ¹S₀` CI (`Δ_D = 5.185 eV`,
`Δ_S : 12.962 → 9.959 eV`, `H₁₂ = 15.573 eV`, `Δ_prom = 90.710 eV`, diagonal separation
`77.748 eV`, `3.59%` `2p⁶` admixture, compressed ratio `0.921`). -/
theorem aluminium_cation_ladder_and_alvi_ci :
    let E_X : ℝ := (alXH11 : ℝ)
    let E_IX_sz : ℝ := (alShell2pnTerm 1 0 alTab4_2sIX_SZ alTab4_2pIX_SZ : ℝ)
    let E_IX_dz : ℝ := (alShell2pnTerm 1 0 alTab4_2sIX_DZ alTab4_2pIX_DZ : ℝ)
    let E_VIII_sz : ℝ := (alShell2pnTerm 2 (-1 / 5) alTab4_2sVIII_SZ alTab4_2pVIII_SZ : ℝ)
    let E_VIII_dz : ℝ := (alShell2pnTerm 2 (-1 / 5) alTab4_2sVIII_DZ alTab4_2pVIII_DZ : ℝ)
    let E_VII_sz : ℝ := (alShell2pnTerm 3 (-3 / 5) alTab4_2sVII_SZ alTab4_2pVII_SZ : ℝ)
    let E_VII_dz : ℝ := (alShell2pnTerm 3 (-3 / 5) alTab4_2sVII_DZ alTab4_2pVII_DZ : ℝ)
    let E_VI_sz : ℝ := (alShell2pnTerm 4 (-3 / 5) alTab4_2sVI_SZ alTab4_2pVI_SZ : ℝ)
    let E_VI_dz : ℝ := (alShell2pnTerm 4 (-3 / 5) alTab4_2sVI_DZ alTab4_2pVI_DZ : ℝ)
    let F2 : ℝ := (radFk alTab4_2pVI_DZ 2 : ℝ)
    let dD : ℝ := (6 / 25 : ℝ) * F2 * alHa27
    let dS : ℝ := (3 / 5 : ℝ) * F2 * alHa27
    let dProm : ℝ := ((alVI_2p6_E : ℝ) - E_VI_dz) * alHa27
    let h12sq_eV2 : ℝ := (alVI_CI_H12Sq : ℝ) * alHa27 ^ 2
    let dS_ci : ℝ := (dS + dProm - Real.sqrt ((dS - dProm) ^ 2 + 4 * h12sq_eV2)) / 2
    let w_p6 : ℝ := h12sq_eV2 / ((dProm - dS_ci) ^ 2 + h12sq_eV2)
    ((3 / 5 : ℝ) - 6 / 25) / (6 / 25) = 3 / 2 ∧
      328.740 < (E_X - E_IX_sz) * alHa27 ∧ (E_X - E_IX_sz) * alHa27 < 328.743 ∧
      329.109 < (E_X - E_IX_dz) * alHa27 ∧ (E_X - E_IX_dz) * alHa27 < 329.112 ∧
      282.739 < (E_IX_sz - E_VIII_sz) * alHa27 ∧ (E_IX_sz - E_VIII_sz) * alHa27 < 282.742 ∧
      283.612 < (E_IX_dz - E_VIII_dz) * alHa27 ∧ (E_IX_dz - E_VIII_dz) * alHa27 < 283.615 ∧
      239.062 < (E_VIII_sz - E_VII_sz) * alHa27 ∧ (E_VIII_sz - E_VII_sz) * alHa27 < 239.065 ∧
      240.654 < (E_VIII_dz - E_VII_dz) * alHa27 ∧ (E_VIII_dz - E_VII_dz) * alHa27 < 240.657 ∧
      183.888 < (E_VII_sz - E_VI_sz) * alHa27 ∧ (E_VII_sz - E_VI_sz) * alHa27 < 183.891 ∧
      187.225 < (E_VII_dz - E_VI_dz) * alHa27 ∧ (E_VII_dz - E_VI_dz) * alHa27 < 187.228 ∧
      5.184 < dD ∧ dD < 5.186 ∧
      12.961 < dS ∧ dS < 12.964 ∧
      15.572 < Real.sqrt h12sq_eV2 ∧ Real.sqrt h12sq_eV2 < 15.575 ∧
      90.709 < dProm ∧ dProm < 90.712 ∧
      77.746 < dProm - dS ∧ dProm - dS < 77.750 ∧
      9.957 < dS_ci ∧ dS_ci < 9.961 ∧
      0.0358 < w_p6 ∧ w_p6 < 0.0361 ∧
      0.920 < (dS_ci - dD) / dD ∧ (dS_ci - dD) / dD < 0.922 := by
  dsimp only
  obtain ⟨_, h10_lo_q, h10_hi_q, _⟩ := aluminium_x_slater_exact
  obtain ⟨h9s_lo_q, h9s_hi_q, h9d_lo_q, h9d_hi_q, h8s_lo_q, h8s_hi_q, h8d_lo_q, h8d_hi_q,
      h7s_lo_q, h7s_hi_q, h7d_lo_q, h7d_hi_q, h6s_lo_q, h6s_hi_q, h6d_lo_q, h6d_hi_q,
      hf2_lo_q, hf2_hi_q, hp6_lo_q, hp6_hi_q, hc_lo_q, hc_hi_q⟩ :=
    aluminium_table4_cations_and_alvi_exact
  have h10_lo := rat_lt_realCast (x := (-191.584925 : ℝ)) (by norm_num) h10_lo_q
  have h10_hi := realCast_lt_rat h10_hi_q (x := (-191.584919 : ℝ)) (by norm_num)
  have h9s_lo := rat_lt_realCast (x := (-203.666173 : ℝ)) (by norm_num) h9s_lo_q
  have h9s_hi := realCast_lt_rat h9s_hi_q (x := (-203.666169 : ℝ)) (by norm_num)
  have h9d_lo := rat_lt_realCast (x := (-203.679742 : ℝ)) (by norm_num) h9d_lo_q
  have h9d_hi := realCast_lt_rat h9d_hi_q (x := (-203.679738 : ℝ)) (by norm_num)
  have h8s_lo := rat_lt_realCast (x := (-214.056890 : ℝ)) (by norm_num) h8s_lo_q
  have h8s_hi := realCast_lt_rat h8s_hi_q (x := (-214.056886 : ℝ)) (by norm_num)
  have h8d_lo := rat_lt_realCast (x := (-214.102527 : ℝ)) (by norm_num) h8d_lo_q
  have h8d_hi := realCast_lt_rat h8d_hi_q (x := (-214.102523 : ℝ)) (by norm_num)
  have h7s_lo := rat_lt_realCast (x := (-222.842487 : ℝ)) (by norm_num) h7s_lo_q
  have h7s_hi := realCast_lt_rat h7s_hi_q (x := (-222.842483 : ℝ)) (by norm_num)
  have h7d_lo := rat_lt_realCast (x := (-222.946630 : ℝ)) (by norm_num) h7d_lo_q
  have h7d_hi := realCast_lt_rat h7d_hi_q (x := (-222.946626 : ℝ)) (by norm_num)
  have h6s_lo := rat_lt_realCast (x := (-229.600419 : ℝ)) (by norm_num) h6s_lo_q
  have h6s_hi := realCast_lt_rat h6s_hi_q (x := (-229.600415 : ℝ)) (by norm_num)
  have h6d_lo := rat_lt_realCast (x := (-229.827195 : ℝ)) (by norm_num) h6d_lo_q
  have h6d_hi := realCast_lt_rat h6d_hi_q (x := (-229.827191 : ℝ)) (by norm_num)
  have hf2_lo := rat_lt_realCast (x := (0.793905 : ℝ)) (by norm_num) hf2_lo_q
  have hf2_hi := realCast_lt_rat hf2_hi_q (x := (0.793915 : ℝ)) (by norm_num)
  have hp6_lo := rat_lt_realCast (x := (-226.493615 : ℝ)) (by norm_num) hp6_lo_q
  have hp6_hi := realCast_lt_rat hp6_hi_q (x := (-226.493607 : ℝ)) (by norm_num)
  have hc_lo := rat_lt_realCast (x := (0.327520 : ℝ)) (by norm_num) hc_lo_q
  have hc_hi := realCast_lt_rat hc_hi_q (x := (0.327527 : ℝ)) (by norm_num)
  obtain ⟨hHa_lo, hHa_hi⟩ := alHa27_bounds
  set dD := (6 / 25 : ℝ) * (radFk alTab4_2pVI_DZ 2 : ℝ) * alHa27
  set dS := (3 / 5 : ℝ) * (radFk alTab4_2pVI_DZ 2 : ℝ) * alHa27
  set dProm := ((alVI_2p6_E : ℝ) - (alShell2pnTerm 4 (-3 / 5) alTab4_2sVI_DZ alTab4_2pVI_DZ : ℝ)) * alHa27
  set h12sq := (alVI_CI_H12Sq : ℝ) * alHa27 ^ 2
  have hdD_lo : (5.1846 : ℝ) < dD := by dsimp [dD]; nlinarith only [hf2_lo, hHa_lo]
  have hdD_hi : dD < (5.1852 : ℝ) := by dsimp [dD]; nlinarith only [hf2_lo, hf2_hi, hHa_lo, hHa_hi]
  have hdS_lo : (12.9616 : ℝ) < dS := by dsimp [dS]; nlinarith only [hf2_lo, hHa_lo]
  have hdS_hi : dS < (12.9628 : ℝ) := by dsimp [dS]; nlinarith only [hf2_lo, hf2_hi, hHa_lo, hHa_hi]
  have hdP_lo : (90.7092 : ℝ) < dProm := by dsimp [dProm]; nlinarith only [hp6_lo, h6d_hi, hHa_lo]
  have hdP_hi : dProm < (90.7109 : ℝ) := by dsimp [dProm]; nlinarith only [hp6_hi, h6d_lo, hHa_hi]
  have hHa2_lo : (740.4293 : ℝ) < alHa27 ^ 2 := by nlinarith only [hHa_lo]
  have hHa2_hi : alHa27 ^ 2 < (740.4296 : ℝ) := by nlinarith only [hHa_lo, hHa_hi]
  have hh12_lo : (242.505 : ℝ) < h12sq := by dsimp [h12sq]; nlinarith only [hc_lo, hHa2_lo]
  have hh12_hi : h12sq < (242.512 : ℝ) := by dsimp [h12sq]; nlinarith only [hc_lo, hc_hi, hHa2_lo, hHa2_hi]
  set disc := (dS - dProm) ^ 2 + 4 * h12sq
  have hdiff_lo : (-77.7493 : ℝ) < dS - dProm := by linarith only [hdS_lo, hdP_hi]
  have hdiff_hi : dS - dProm < (-77.7464 : ℝ) := by linarith only [hdS_hi, hdP_lo]
  have hsq_lo : (83.7524 : ℝ) < Real.sqrt disc :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hdiff_lo, hdiff_hi, hh12_lo])
  have hsq_hi : Real.sqrt disc < (83.7565 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by nlinarith only [hdiff_lo, hdiff_hi, hh12_hi])
  set dS_ci := (dS + dProm - Real.sqrt disc) / 2
  have hci_lo : (9.9571 : ℝ) < dS_ci := by dsimp [dS_ci]; linarith only [hdS_lo, hdP_lo, hsq_hi]
  have hci_hi : dS_ci < (9.9607 : ℝ) := by dsimp [dS_ci]; linarith only [hdS_hi, hdP_hi, hsq_lo]
  have hgap_lo : (80.7485 : ℝ) < dProm - dS_ci := by linarith only [hdP_lo, hci_hi]
  have hgap_hi : dProm - dS_ci < (80.7538 : ℝ) := by linarith only [hdP_hi, hci_lo]
  have hden_pos : (0 : ℝ) < (dProm - dS_ci) ^ 2 + h12sq := by positivity
  refine ⟨by norm_num,
    by nlinarith only [h10_lo, h9s_hi, hHa_lo], by nlinarith only [h10_hi, h9s_lo, hHa_hi],
    by nlinarith only [h10_lo, h9d_hi, hHa_lo], by nlinarith only [h10_hi, h9d_lo, hHa_hi],
    by nlinarith only [h9s_lo, h8s_hi, hHa_lo], by nlinarith only [h9s_hi, h8s_lo, hHa_hi],
    by nlinarith only [h9d_lo, h8d_hi, hHa_lo], by nlinarith only [h9d_hi, h8d_lo, hHa_hi],
    by nlinarith only [h8s_lo, h7s_hi, hHa_lo], by nlinarith only [h8s_hi, h7s_lo, hHa_hi],
    by nlinarith only [h8d_lo, h7d_hi, hHa_lo], by nlinarith only [h8d_hi, h7d_lo, hHa_hi],
    by nlinarith only [h7s_lo, h6s_hi, hHa_lo], by nlinarith only [h7s_hi, h6s_lo, hHa_hi],
    by nlinarith only [h7d_lo, h6d_hi, hHa_lo], by nlinarith only [h7d_hi, h6d_lo, hHa_hi],
    by linarith only [hdD_lo], by linarith only [hdD_hi],
    by linarith only [hdS_lo], by linarith only [hdS_hi],
    by rw [Real.lt_sqrt (by norm_num)]; linarith only [hh12_lo],
    by rw [Real.sqrt_lt' (by norm_num)]; linarith only [hh12_hi],
    by linarith only [hdP_lo], by linarith only [hdP_hi],
    by linarith only [hdP_lo, hdS_hi], by linarith only [hdP_hi, hdS_lo],
    by linarith only [hci_lo], by linarith only [hci_hi], ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hden_pos]; nlinarith only [hh12_lo, hh12_hi, hgap_lo, hgap_hi]
  · rw [div_lt_iff₀ hden_pos]; nlinarith only [hh12_lo, hh12_hi, hgap_lo, hgap_hi]
  · rw [lt_div_iff₀ (by linarith only [hdD_lo])]; nlinarith only [hci_lo, hdD_hi]
  · rw [div_lt_iff₀ (by linarith only [hdD_lo])]; nlinarith only [hci_hi, hdD_lo]

end DoubleSpacetimeTheory
