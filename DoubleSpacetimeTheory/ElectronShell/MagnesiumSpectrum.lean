import DoubleSpacetimeTheory.ElectronShell.Magnesium
import DoubleSpacetimeTheory.ElectronShell.SodiumSpectrum

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Magnesium core and ionic spectra: `Mg XI` Hylleraas core and soft X-ray triplet,
# `Mg X` Wilson orbital and resonance lifetime, `Mg IX` `{2s², 2p²}` CI,
# and `Mg VIII`–`Mg V` common-core cations with selective `Mg V` singlet mixing

This module extends `DoubleSpacetimeTheory.ElectronShell.Magnesium` with exact rational and
real-bracket verifications for Sections 4.3, 4.4, and 5.1 of `papers/atoms/dst-012magnesium.tex`:

1. **Exact rational 1-, 3-, and 6-term Hylleraas moments for `Mg¹⁰⁺ (1s² ¹S₀)`:**
   virial energies (`-136.597656`, `-136.653343`, `-136.655675 Ha`), core rms radii (`7.842`,
   `7.898`, `7.904 pm`), angular anti-correlation (`⟨r₁ · r₂⟩ = -1.981 × 10⁻⁴ a₀²`), mass
   polarization (`1.4831 a.u.`, `+0.923 / +0.886 / +0.852 meV` for `²⁴,²⁵,²⁶Mg`),
   `I₁₁^{nr}(²⁴Mg) = 1759.329 eV`, and `²⁶Mg - ²⁴Mg` ionization isotope shift `3.166 meV`
   (`3.095 meV` NMS + `0.071 meV` SMP).
2. **Singly excited `1s 2l` spectrum of `Mg XI`:**
   exact unscreened `Z = 12` Slater integrals (`68/27`, `64/243`, `236/81`, `448/2187`),
   variational `2³S₁`, `2¹S₀` (`2×2` `{1s², 1s2s}` upper root), `2³P°`, and `2¹P°` energies,
   the widened `2³P° < 2¹S₀` crossing (`+1.041 eV`), the astrophysical soft X-ray `w, i, f`
   triplet (`0.9181, 0.92427, 0.9324 nm`, all within `0.13%` of NIST), and the EUV line
   `106.11 nm`.
3. **`Mg X` (`1s² 2s`, `1s² 2p`) on the common `1s(187/16)²` core:**
   exact Table 4 `2s` (`I₁₀ = 366.279 eV`, `K → L` cliff `4.7989` vs NIST `4.7942`),
   three-parameter Wilson `2s` (`-150.07146 Ha`, `I₁₀ = 366.632 eV`, within `0.24%` of NIST
   `367.489 eV`), and the `2²P° → 2²S` resonance line (`62.96 nm`, within `2.4%` of the coronal
   centroid `61.48 nm`, `f = 0.1215`, `τ = 1.47 ns`).
4. **`Mg IX` (`1s² 2s²`) single determinant and `{2s², 2p²} ¹S₀` CI:**
   `E_CI = -162.05990 Ha`, `+4.148 eV` intravalence correlation, `6.55%` `2p²` admixture,
   raising `I₉` from `322.419` to `326.568 eV` (removing `74%` of the single-determinant error).
5. **Exact Table 4 SZ/DZ common-core cations `Mg VIII`–`Mg V` and `Mg V` selective CI:**
   all Table 4 energies and Table 5 ionization thresholds `I₈, I₇, I₆, I₅`, plus the `2p⁴`
   multiplet (`Δ_D = 4.597 eV`, `Δ_S = 11.492 eV`, ratio `3/2`), and selective
   `{2s² 2p⁴, 2p⁶} ¹S₀` mixing (`H₁₂ = 14.078 eV`, `Δ_prom = 79.885 eV`, diagonal separation
   `68.394 eV`, `8.707 eV`, `3.76%` `2p⁶` weight, compressed ratio `0.894`).
-/

open Real

namespace DoubleSpacetimeTheory

/-! ### 1. Correlated Hylleraas `Mg¹⁰⁺` (`1s² ¹S₀`) ground state (`Z = 12`) -/

/-- One-term screened monopole exponent and frozen-core energy of `Mg¹⁰⁺`. -/
abbrev mgCoreExpQ : ℚ := 187 / 16
def mgFrozenCoreQ : ℚ := -34969 / 256

noncomputable abbrev mgHyll3S : ℝ := 4435481 / 4000000
noncomputable abbrev mgHyll3T : ℝ := 4321693 / 4000000
noncomputable abbrev mgHyll3V : ℝ := -409446757 / 16000000
noncomputable abbrev mgHyll3MP : ℝ := 55869 / 4000000
noncomputable abbrev mgHyll3k : ℝ := -mgHyll3V / (2 * mgHyll3T)
noncomputable abbrev mgHyll3E : ℝ := -(mgHyll3V ^ 2) / (4 * mgHyll3T * mgHyll3S)
noncomputable abbrev mgHyll3r2 : ℝ := (13858779 / 2000000 : ℝ) / (mgHyll3S * mgHyll3k ^ 2)

noncomputable abbrev mgHyll6S : ℝ := 2430713 / 2000000
noncomputable abbrev mgHyll6T : ℝ := 143749 / 125000
noncomputable abbrev mgHyll6V : ℝ := -442245139 / 16000000
noncomputable abbrev mgHyll6MP : ℝ := 12481 / 1000000
noncomputable abbrev mgHyll6k : ℝ := -mgHyll6V / (2 * mgHyll6T)
noncomputable abbrev mgHyll6E : ℝ := -(mgHyll6V ^ 2) / (4 * mgHyll6T * mgHyll6S)
noncomputable abbrev mgHyll6mpAu : ℝ := mgHyll6k ^ 2 * mgHyll6MP / mgHyll6S
noncomputable abbrev mgHyll6r2 : ℝ := (3132753 / 400000 : ℝ) / (mgHyll6S * mgHyll6k ^ 2)
noncomputable abbrev mgHyll6u2 : ℝ := (2528451 / 320000 : ℝ) / (mgHyll6S * mgHyll6k ^ 2)

/-- Exact one-term screened monopole singlet of `Mg¹⁰⁺`: `ζ_* = 187/16`, `E₁ = -34969/256 Ha`,
`⟨r₁² + r₂²⟩ = 1536/34969 a₀²`. -/
theorem magnesium_ion_hylleraas_1term_exact :
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wVol) = 1 ∧
    hyllQuadForm hyllBasis1 [1] hyllKinEntry = 1 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry (wPotZ 12)) = -187 / 8 ∧
    hyllQuadForm hyllBasis1 [1] hyllMPEntry = 0 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wR2) = 6 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wU2) = 6 ∧
    (12 : ℚ) - 5 / 16 = 187 / 16 ∧
    -((12 : ℚ) - 5 / 16) ^ 2 = -34969 / 256 ∧
    (6 : ℚ) / (187 / 16) ^ 2 = 1536 / 34969 ∧
    (-187 / 8 : ℚ) = -2 * (187 / 16) := by
  decide +kernel

/-- The screened singlet `E(ζ) = ζ² - 24 ζ + (5/8) ζ` at `Z = 12` is uniquely minimized at
`ζ_* = 187/16`. -/
theorem magnesium_screened_singlet_minimum (ζ : ℝ) :
    ζ ^ 2 - 24 * ζ + (5 / 8) * ζ = (ζ - (187 / 16)) ^ 2 - (187 / 16) ^ 2 ∧
    -(187 / 16 : ℝ) ^ 2 ≤ ζ ^ 2 - 24 * ζ + (5 / 8) * ζ := by
  have h := helium_screened_singlet_variational_min (12 : ℝ) ζ
  have hz : (12 : ℝ) - 5 / 16 = 187 / 16 := by norm_num
  have h24 : 2 * (12 : ℝ) = 24 := by norm_num
  constructor
  · simpa [hz, h24] using h.1
  · simpa [hz, h24] using h.2.1

/-- Exact rational 3-term Hylleraas moments of `Mg¹⁰⁺` at `(1, 22/1000, 3/1000)`. -/
theorem magnesium_ion_hylleraas_3term_exact :
    hyllQuadForm hyllBasis3 mgHyllCoeffs3 (hyllWeightedEntry wVol) = 4435481 / 4000000 ∧
    hyllQuadForm hyllBasis3 mgHyllCoeffs3 hyllKinEntry = 4321693 / 4000000 ∧
    hyllQuadForm hyllBasis3 mgHyllCoeffs3 (hyllWeightedEntry (wPotZ 12)) = -409446757 / 16000000 ∧
    hyllQuadForm hyllBasis3 mgHyllCoeffs3 hyllMPEntry = 55869 / 4000000 ∧
    hyllQuadForm hyllBasis3 mgHyllCoeffs3 (hyllWeightedEntry wR2) = 13858779 / 2000000 ∧
    hyllQuadForm hyllBasis3 mgHyllCoeffs3 (hyllWeightedEntry wU2) = 56178441 / 8000000 := by
  decide +kernel

/-- Exact rational 6-term Hylleraas moments of `Mg¹⁰⁺` at `(1, 34/1000, 4/1000, 6/1000, 2/1000, -3/1000)`. -/
theorem magnesium_ion_hylleraas_6term_exact :
    hyllQuadForm hyllBasis6 mgHyllCoeffs6 (hyllWeightedEntry wVol) = 2430713 / 2000000 ∧
    hyllQuadForm hyllBasis6 mgHyllCoeffs6 hyllKinEntry = 143749 / 125000 ∧
    hyllQuadForm hyllBasis6 mgHyllCoeffs6 (hyllWeightedEntry (wPotZ 12)) = -442245139 / 16000000 ∧
    hyllQuadForm hyllBasis6 mgHyllCoeffs6 hyllMPEntry = 12481 / 1000000 ∧
    hyllQuadForm hyllBasis6 mgHyllCoeffs6 (hyllWeightedEntry wR2) = 3132753 / 400000 ∧
    hyllQuadForm hyllBasis6 mgHyllCoeffs6 (hyllWeightedEntry wU2) = 2528451 / 320000 := by
  decide +kernel

/-- Virial energies, Table 3 `r_rms` and `I₁₁^{nr}`, correlation moment `⟨r₁ · r₂⟩`, mass
polarization (`1.4831 a.u.`, `+0.923 / +0.886 / +0.852 meV`), finite-mass `I₁₁^{nr}(²⁴Mg) = 1759.329 eV`
(`2.476 eV` below NIST `1761.8049 eV`), and `²⁶Mg - ²⁴Mg` ionization isotope shift `3.166 meV`
(`3.095 meV` NMS + `0.071 meV` SMP). -/
theorem magnesium_ion_hylleraas_ground_brackets :
    let r_rms_1 : ℝ := Real.sqrt ((1536 / 34969 : ℝ) / 2) * (a0 * 1e12)
    let I11_inf_1 : ℝ := (-(72 : ℝ) - (-(34969 / 256 : ℝ))) * hartree
    let r_rms_3 : ℝ := Real.sqrt (mgHyll3r2 / 2) * (a0 * 1e12)
    let I11_inf_3 : ℝ := (-(72 : ℝ) - mgHyll3E) * hartree
    let r_rms_6 : ℝ := Real.sqrt (mgHyll6r2 / 2) * (a0 * 1e12)
    let I11_inf_6 : ℝ := (-(72 : ℝ) - mgHyll6E) * hartree
    let r_dot_6 : ℝ := (mgHyll6r2 - mgHyll6u2) / 2
    let mp24_meV : ℝ := mgHyll6mpAu * (me / mgM24) * hartree * 1000
    let mp25_meV : ℝ := mgHyll6mpAu * (me / mgM25) * hartree * 1000
    let mp26_meV : ℝ := mgHyll6mpAu * (me / mgM26) * hartree * 1000
    let I11_24_6 : ℝ := (-(72 : ℝ) - mgHyll6E) * mgHa24 - mp24_meV / 1000
    let nms26_24_meV : ℝ := (-(72 : ℝ) - mgHyll6E) * (mgHa26 - mgHa24) * 1000
    let smp26_24_meV : ℝ := mp24_meV - mp26_meV
    7.841 < r_rms_1 ∧ r_rms_1 < 7.843 ∧
      1757.791 < I11_inf_1 ∧ I11_inf_1 < 1757.793 ∧
      11.8427 < mgHyll3k ∧ mgHyll3k < 11.8429 ∧
      -136.653344 < mgHyll3E ∧ mgHyll3E < -136.653342 ∧
      7.897 < r_rms_3 ∧ r_rms_3 < 7.900 ∧
      1759.306 < I11_inf_3 ∧ I11_inf_3 < 1759.308 ∧
      12.0176 < mgHyll6k ∧ mgHyll6k < 12.0177 ∧
      -136.655676 < mgHyll6E ∧ mgHyll6E < -136.655674 ∧
      7.903 < r_rms_6 ∧ r_rms_6 < 7.905 ∧
      1759.369 < I11_inf_6 ∧ I11_inf_6 < 1759.372 ∧
      -1.99e-4 < r_dot_6 ∧ r_dot_6 < -1.97e-4 ∧
      1.483 < mgHyll6mpAu ∧ mgHyll6mpAu < 1.484 ∧
      0.922 < mp24_meV ∧ mp24_meV < 0.924 ∧
      0.885 < mp25_meV ∧ mp25_meV < 0.887 ∧
      0.851 < mp26_meV ∧ mp26_meV < 0.853 ∧
      1759.328 < I11_24_6 ∧ I11_24_6 < 1759.331 ∧
      2.474 < 1761.8049 - I11_24_6 ∧ 1761.8049 - I11_24_6 < 2.477 ∧
      3.094 < nms26_24_meV ∧ nms26_24_meV < 3.097 ∧
      0.070 < smp26_24_meV ∧ smp26_24_meV < 0.072 ∧
      3.165 < nms26_24_meV + smp26_24_meV ∧ nms26_24_meV + smp26_24_meV < 3.168 := by
  dsimp only
  have ha0_lo : (52.9177 : ℝ) < a0 * 1e12 := by norm_num [a0, hbar, me, cLight, alpha]
  have ha0_hi : a0 * 1e12 < (52.9178 : ℝ) := by norm_num [a0, hbar, me, cLight, alpha]
  have hr1_lo : (0.14819 : ℝ) < Real.sqrt ((1536 / 34969 : ℝ) / 2) :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hr1_hi : Real.sqrt ((1536 / 34969 : ℝ) / 2) < (0.14821 : ℝ) :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hr3_lo : (0.14925 : ℝ) < Real.sqrt (mgHyll3r2 / 2) :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hr3_hi : Real.sqrt (mgHyll3r2 / 2) < (0.14927 : ℝ) :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hr6_lo : (0.14936 : ℝ) < Real.sqrt (mgHyll6r2 / 2) :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hr6_hi : Real.sqrt (mgHyll6r2 / 2) < (0.14938 : ℝ) :=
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
    by norm_num [hartree, mgM24, mgTotalBindEv, me, cLight, alpha, eCharge, uAmu],
    by norm_num [hartree, mgM24, mgTotalBindEv, me, cLight, alpha, eCharge, uAmu],
    by norm_num [hartree, mgM25, mgTotalBindEv, me, cLight, alpha, eCharge, uAmu],
    by norm_num [hartree, mgM25, mgTotalBindEv, me, cLight, alpha, eCharge, uAmu],
    by norm_num [hartree, mgM26, mgTotalBindEv, me, cLight, alpha, eCharge, uAmu],
    by norm_num [hartree, mgM26, mgTotalBindEv, me, cLight, alpha, eCharge, uAmu],
    by norm_num [mgHa24, hartree, mgEta24, mgM24, mgTotalBindEv, me, cLight, alpha, eCharge, uAmu],
    by norm_num [mgHa24, hartree, mgEta24, mgM24, mgTotalBindEv, me, cLight, alpha, eCharge, uAmu],
    by norm_num [mgHa24, hartree, mgEta24, mgM24, mgTotalBindEv, me, cLight, alpha, eCharge, uAmu],
    by norm_num [mgHa24, hartree, mgEta24, mgM24, mgTotalBindEv, me, cLight, alpha, eCharge, uAmu],
    by norm_num [mgHa26, mgHa24, hartree, mgEta26, mgEta24, mgM26, mgM24, mgTotalBindEv,
      me, cLight, alpha, eCharge, uAmu],
    by norm_num [mgHa26, mgHa24, hartree, mgEta26, mgEta24, mgM26, mgM24, mgTotalBindEv,
      me, cLight, alpha, eCharge, uAmu],
    by norm_num [hartree, mgM26, mgM24, mgTotalBindEv, me, cLight, alpha, eCharge, uAmu],
    by norm_num [hartree, mgM26, mgM24, mgTotalBindEv, me, cLight, alpha, eCharge, uAmu],
    by norm_num [mgHa26, mgHa24, hartree, mgEta26, mgEta24, mgM26, mgM24, mgTotalBindEv,
      me, cLight, alpha, eCharge, uAmu],
    by norm_num [mgHa26, mgHa24, hartree, mgEta26, mgEta24, mgM26, mgM24, mgTotalBindEv,
      me, cLight, alpha, eCharge, uAmu]⟩

/-! ### 2. Singly excited `1s 2l` spectrum and soft X-ray `w, i, f` triplet of `Mg XI` -/

def mgExc1s : RadPoly := [(1, 0, 12)]
def mgExc2sUnscr : RadPoly := [(1, 0, 6), (-6, 1, 6)]
def mgExc2pUnscr : RadPoly := [(1, 1, 6)]

/-- Orthogonalized `2s` amplitude `R(r) = (1 - (12 + b) r / 3) e^{-b r}` on `1s(12)`. -/
def mgExc2sOrth (b : ℚ) : RadPoly := [(1, 0, b), (-(12 + b) / 3, 1, b)]

/-- Exact rational one-electron radial Hamiltonian at `Z = 12`. -/
def mgOneElecH (R : RadPoly) (l : ℕ) : ℚ :=
  let dR := radDerivBP R
  let T := (1 / 2 : ℚ) * radOverlap dR dR +
    ((l * (l + 1) : ℕ) : ℚ) / 2 * radInt (radMul R R)
  let V := -12 * radInt ((radMul R R).map fun (c, n, a) => (c, n + 1, a))
  (T + V) / radNormSq R

def mgExc2SEnergy (b : ℚ) (singlet : Bool) : ℚ :=
  let R2s := mgExc2sOrth b
  let J := radJ mgExc1s R2s
  let K := radK mgExc1s R2s 0
  mgOneElecH mgExc1s 0 + mgOneElecH R2s 0 + if singlet then J + K else J - K

def mgExc2PEnergy (b : ℚ) (singlet : Bool) : ℚ :=
  let R2p : RadPoly := [(1, 1, b)]
  let J := radJ mgExc1s R2p
  let K := radK mgExc1s R2p 1
  mgOneElecH mgExc1s 0 + mgOneElecH R2p 1 + if singlet then J + K else J - K

def mgExc21S_H11 : ℚ := 2 * mgOneElecH mgExc1s 0 + radJ mgExc1s mgExc1s
def mgExc21S_H22 : ℚ := mgExc2SEnergy (554282 / 100000) true
def mgExc21S_H12Sq : ℚ :=
  let R2s := mgExc2sOrth (554282 / 100000)
  let r0 := slaterRk (radMul mgExc1s mgExc1s) (radMul mgExc1s R2s) 0
  2 * r0 ^ 2 / (radNormSq mgExc1s ^ 3 * radNormSq R2s)

/-- Exact first-order Slater integrals at `Z = 12` and exact variational excited witnesses of `Mg XI`. -/
theorem magnesium_xi_excited_slater_exact :
    radJ mgExc1s mgExc2sUnscr = 68 / 27 ∧
    radK mgExc1s mgExc2sUnscr 0 = 64 / 243 ∧
    radJ mgExc1s mgExc2pUnscr = 236 / 81 ∧
    radK mgExc1s mgExc2pUnscr 1 = 448 / 2187 ∧
    radOverlap mgExc1s (mgExc2sOrth (575192 / 100000)) = 0 ∧
    radOverlap mgExc1s (mgExc2sOrth (554282 / 100000)) = 0 ∧
    (-87.787415 : ℚ) < mgExc2SEnergy (575192 / 100000) false ∧
      mgExc2SEnergy (575192 / 100000) false < -87.787400 ∧
    mgExc21S_H11 = -273 / 2 ∧
    (-87.356315 : ℚ) < mgExc21S_H22 ∧ mgExc21S_H22 < -87.356305 ∧
    (1.797632 : ℚ) < mgExc21S_H12Sq ∧ mgExc21S_H12Sq < 1.797642 ∧
    (-87.358015 : ℚ) < mgExc2PEnergy (562800 / 100000) false ∧
      mgExc2PEnergy (562800 / 100000) false < -87.358005 ∧
    (-87.027990 : ℚ) < mgExc2PEnergy (545906 / 100000) true ∧
      mgExc2PEnergy (545906 / 100000) true < -87.027978 := by
  decide +kernel

/-- Tight wavelength bracket helper for `²⁴Mg` transitions: `lam = hcNm / (dE * mgHa24)`. -/
private lemma mgSpecWavelength_bounds {dE dE_lo dE_hi lam_lo lam_hi : ℝ}
    (hdE_pos : 0 < dE_lo) (hdE_lo : dE_lo < dE) (hdE_hi : dE < dE_hi)
    (hlam_lo_pos : 0 < lam_lo)
    (h1 : lam_lo * (dE_hi * 27.210765) < 1239.8419)
    (h2 : 1239.8420 < lam_hi * (dE_lo * 27.210763)) :
    lam_lo < hcNm / (dE * mgHa24) ∧ hcNm / (dE * mgHa24) < lam_hi := by
  obtain ⟨hHa_lo, hHa_hi⟩ := mgHa24_bounds
  have hhc_lo : (1239.8419 : ℝ) < hcNm := by norm_num [hcNm, hPlanck, cLight, eCharge]
  have hhc_hi : hcNm < (1239.8420 : ℝ) := by norm_num [hcNm, hPlanck, cLight, eCharge]
  have hd_pos : 0 < dE := lt_trans hdE_pos hdE_lo
  have hden_pos : 0 < dE * mgHa24 := mul_pos hd_pos (lt_trans (by norm_num) hHa_lo)
  have hden_lo : dE_lo * 27.210763 < dE * mgHa24 :=
    mul_lt_mul hdE_lo hHa_lo.le (by norm_num) hd_pos.le
  have hden_hi : dE * mgHa24 < dE_hi * 27.210765 :=
    mul_lt_mul hdE_hi hHa_hi.le (lt_trans (by norm_num) hHa_lo) (lt_trans hdE_pos (lt_trans hdE_lo hdE_hi)).le
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden_pos]
    exact lt_trans (lt_trans (mul_lt_mul_of_pos_left hden_hi hlam_lo_pos) h1) hhc_lo
  · rw [div_lt_iff₀ hden_pos]
    have hlam_hi_pos : 0 < lam_hi :=
      pos_of_mul_pos_left (lt_trans (by norm_num) h2) (by nlinarith only [hdE_pos])
    exact lt_trans hhc_hi (lt_trans h2 (mul_lt_mul_of_pos_left hden_lo hlam_hi_pos))

/-- Complete `Mg XI` excited ordering (`1¹S₀ < 2³S₁ < 2³P° < 2¹S₀ < 2¹P° < -72 Ha`),
widened `2³P° < 2¹S₀` crossing (`+1.041 eV`), astrophysical soft X-ray `w, i, f` triplet
(`0.9181, 0.92427, 0.9324 nm`, all within `0.135%` of NIST `0.9169, 0.9231, 0.9314 nm`),
and extreme-UV `2³P° → 2³S₁` transition (`106.11 nm`). -/
theorem magnesium_xi_soft_xray_triplet_and_crossing :
    let E_gnd : ℝ := mgHyll6E
    let E_23S : ℝ := (mgExc2SEnergy (575192 / 100000) false : ℝ)
    let H11 : ℝ := (mgExc21S_H11 : ℝ)
    let H22 : ℝ := (mgExc21S_H22 : ℝ)
    let H12sq : ℝ := (mgExc21S_H12Sq : ℝ)
    let E_21S : ℝ := (H11 + H22 + Real.sqrt ((H11 - H22) ^ 2 + 4 * H12sq)) / 2
    let E_23P : ℝ := (mgExc2PEnergy (562800 / 100000) false : ℝ)
    let E_21P : ℝ := (mgExc2PEnergy (545906 / 100000) true : ℝ)
    let lam_w : ℝ := hcNm / ((E_21P - E_gnd) * mgHa24)
    let lam_i : ℝ := hcNm / ((E_23P - E_gnd) * mgHa24)
    let lam_f : ℝ := hcNm / ((E_23S - E_gnd) * mgHa24)
    let lam_euv : ℝ := hcNm / ((E_23P - E_23S) * mgHa24)
    (-87.31977 : ℝ) < E_21S ∧ E_21S < -87.31974 ∧
      E_gnd < E_23S ∧ E_23S < E_23P ∧ E_23P < E_21S ∧ E_21S < E_21P ∧ E_21P < -72 ∧
      1.040 < (E_21S - E_23P) * mgHa24 ∧ (E_21S - E_23P) * mgHa24 < 1.042 ∧
      0.9180 < lam_w ∧ lam_w < 0.9182 ∧
      0.92425 < lam_i ∧ lam_i < 0.92430 ∧
      0.9323 < lam_f ∧ lam_f < 0.9325 ∧
      106.10 < lam_euv ∧ lam_euv < 106.13 := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, h23S_lo_q, h23S_hi_q, h11_q, h22_lo_q, h22_hi_q,
      h12_lo_q, h12_hi_q, h23P_lo_q, h23P_hi_q, h21P_lo_q, h21P_hi_q⟩ :=
    magnesium_xi_excited_slater_exact
  have h23S_lo := rat_lt_realCast (x := (-87.787415 : ℝ)) (by norm_num) h23S_lo_q
  have h23S_hi := realCast_lt_rat h23S_hi_q (x := (-87.787400 : ℝ)) (by norm_num)
  have h11_eq : (mgExc21S_H11 : ℝ) = -273 / 2 := by exact_mod_cast h11_q
  have h22_lo := rat_lt_realCast (x := (-87.356315 : ℝ)) (by norm_num) h22_lo_q
  have h22_hi := realCast_lt_rat h22_hi_q (x := (-87.356305 : ℝ)) (by norm_num)
  have h12_lo := rat_lt_realCast (x := (1.797632 : ℝ)) (by norm_num) h12_lo_q
  have h12_hi := realCast_lt_rat h12_hi_q (x := (1.797642 : ℝ)) (by norm_num)
  have h23P_lo := rat_lt_realCast (x := (-87.358015 : ℝ)) (by norm_num) h23P_lo_q
  have h23P_hi := realCast_lt_rat h23P_hi_q (x := (-87.358005 : ℝ)) (by norm_num)
  have h21P_lo := rat_lt_realCast (x := (-87.027990 : ℝ)) (by norm_num) h21P_lo_q
  have h21P_hi := realCast_lt_rat h21P_hi_q (x := (-87.027978 : ℝ)) (by norm_num)
  have hgnd_lo : (-136.655676 : ℝ) < mgHyll6E := by norm_num
  have hgnd_hi : mgHyll6E < (-136.655674 : ℝ) := by norm_num
  set disc := ((mgExc21S_H11 : ℝ) - (mgExc21S_H22 : ℝ)) ^ 2 + 4 * (mgExc21S_H12Sq : ℝ)
  have hdiff_lo : (-49.143696 : ℝ) < (mgExc21S_H11 : ℝ) - (mgExc21S_H22 : ℝ) := by
    rw [h11_eq]; linarith only [h22_hi]
  have hdiff_hi : (mgExc21S_H11 : ℝ) - (mgExc21S_H22 : ℝ) < (-49.143684 : ℝ) := by
    rw [h11_eq]; linarith only [h22_lo]
  have hsq_lo : (49.21678 : ℝ) < Real.sqrt disc :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hdiff_lo, hdiff_hi, h12_lo])
  have hsq_hi : Real.sqrt disc < (49.21682 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by nlinarith only [hdiff_lo, hdiff_hi, h12_hi])
  set E_21S := ((mgExc21S_H11 : ℝ) + (mgExc21S_H22 : ℝ) + Real.sqrt disc) / 2
  have h21S_lo : (-87.31977 : ℝ) < E_21S := by dsimp [E_21S]; rw [h11_eq]; linarith only [h22_lo, hsq_lo]
  have h21S_hi : E_21S < (-87.31974 : ℝ) := by dsimp [E_21S]; rw [h11_eq]; linarith only [h22_hi, hsq_hi]
  obtain ⟨hHa_lo, hHa_hi⟩ := mgHa24_bounds
  have hw := mgSpecWavelength_bounds (dE := (mgExc2PEnergy (545906 / 100000) true : ℝ) - mgHyll6E)
    (dE_lo := 49.62768) (dE_hi := 49.62771) (lam_lo := 0.9180) (lam_hi := 0.9182)
    (by norm_num) (by linarith only [h21P_lo, hgnd_hi]) (by linarith only [h21P_hi, hgnd_lo])
    (by norm_num) (by norm_num) (by norm_num)
  have hi := mgSpecWavelength_bounds (dE := (mgExc2PEnergy (562800 / 100000) false : ℝ) - mgHyll6E)
    (dE_lo := 49.29765) (dE_hi := 49.29768) (lam_lo := 0.92425) (lam_hi := 0.92430)
    (by norm_num) (by linarith only [h23P_lo, hgnd_hi]) (by linarith only [h23P_hi, hgnd_lo])
    (by norm_num) (by norm_num) (by norm_num)
  have hf := mgSpecWavelength_bounds (dE := (mgExc2SEnergy (575192 / 100000) false : ℝ) - mgHyll6E)
    (dE_lo := 48.86825) (dE_hi := 48.86828) (lam_lo := 0.9323) (lam_hi := 0.9325)
    (by norm_num) (by linarith only [h23S_lo, hgnd_hi]) (by linarith only [h23S_hi, hgnd_lo])
    (by norm_num) (by norm_num) (by norm_num)
  have heuv := mgSpecWavelength_bounds
    (dE := (mgExc2PEnergy (562800 / 100000) false : ℝ) - (mgExc2SEnergy (575192 / 100000) false : ℝ))
    (dE_lo := 0.42938) (dE_hi := 0.42942) (lam_lo := 106.10) (lam_hi := 106.13)
    (by norm_num) (by linarith only [h23P_lo, h23S_hi]) (by linarith only [h23P_hi, h23S_lo])
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h21S_lo, h21S_hi,
    by linarith only [hgnd_hi, h23S_lo], by linarith only [h23S_hi, h23P_lo],
    by linarith only [h23P_hi, h21S_lo], by linarith only [h21S_hi, h21P_lo],
    by linarith only [h21P_hi],
    by nlinarith only [h21S_lo, h23P_hi, hHa_lo], by nlinarith only [h21S_hi, h23P_lo, hHa_hi],
    hw.1, hw.2, hi.1, hi.2, hf.1, hf.2, heuv.1, heuv.2⟩

/-! ### 3. Lithium-like `Mg X` (`Mg⁹⁺`): Table 4 `2s`, Wilson `2s`, `K → L` cliff, and `2²P° → 2²S` -/

def mgOrb1s : RadPoly := [(1, 0, mgCoreExpQ)]

/-- Orthogonalized `2s` orbital `(r - 3 / (187/16 + b)) e^{-b r}` on the common `1s(187/16)²` core. -/
def mgOrb2sOrth (b : ℚ) : RadPoly := [(1, 1, b), (-3 / (mgCoreExpQ + b), 0, b)]

/-- Core-screened one-valence Hamiltonian `h'_l = h_l + 2 F⁰_{C,l} - G^l_{C,l}/(2l+1)` at `Z = 12`. -/
def mgValEffH (R : RadPoly) (l : ℕ) : ℚ :=
  mgOneElecH R l + 2 * radJ mgOrb1s R - radK mgOrb1s R l

def mgDetEnergy (R : RadPoly) (l : ℕ) : ℚ := mgFrozenCoreQ + mgValEffH R l

def mgOrb2sX : RadPoly := mgOrb2sOrth (541266 / 100000)

/-- Three-parameter Wilson `2s` orbital orthogonalized to `1s(187/16)`. -/
def mgOrb2sX_wilson : RadPoly :=
  let b1 : ℚ := 528323 / 100000
  let w : ℚ := 17550 / 100000
  let b2 : ℚ := 1139361 / 100000
  let pr : RadPoly := [(1, 1, b1), (w, 1, b2)]
  let p1 : RadPoly := [(1, 0, b1), (w, 0, b2)]
  let t : ℚ := radOverlap mgOrb1s pr / radOverlap mgOrb1s p1
  [(1, 1, b1), (w, 1, b2), (-t, 0, b1), (-t * w, 0, b2)]

def mgOrb2pX : RadPoly := [(1, 1, 515352 / 100000)]

theorem magnesium_x_exact :
    radOverlap mgOrb1s mgOrb2sX = 0 ∧
    radOverlap mgOrb1s mgOrb2sX_wilson = 0 ∧
    (-150.058483 : ℚ) < mgDetEnergy mgOrb2sX 0 ∧ mgDetEnergy mgOrb2sX 0 < -150.058480 ∧
    (-150.071462 : ℚ) < mgDetEnergy mgOrb2sX_wilson 0 ∧
      mgDetEnergy mgOrb2sX_wilson 0 < -150.071454 ∧
    (-149.334765 : ℚ) < mgDetEnergy mgOrb2pX 1 ∧ mgDetEnergy mgOrb2pX 1 < -149.334756 ∧
    (0.25186 : ℚ) < radTransProd mgOrb2sX mgOrb2pX 1 1 ∧
      radTransProd mgOrb2sX mgOrb2pX 1 1 < 0.25187 := by
  decide +kernel

/-- `Mg X` ionization thresholds (`366.279 eV`, Wilson `366.632 eV`, within `0.24%` of NIST
`367.489 eV`), `K → L` shell cliff (`4.7989` vs NIST `4.7942`, within `0.10%`), and `2²P° → 2²S`
resonance wavelength (`62.96 nm`, within `2.45%` of the coronal centroid `61.48 nm`), oscillator
strength (`0.1215`), and radiative lifetime (`1.47 ns`). -/
theorem magnesium_x_cliff_and_resonance :
    let E2 : ℝ := (mgDetEnergy mgOrb2sX 0 : ℝ)
    let E3 : ℝ := (mgDetEnergy mgOrb2sX_wilson 0 : ℝ)
    let E2p : ℝ := (mgDetEnergy mgOrb2pX 1 : ℝ)
    let I10_2 : ℝ := ((mgFrozenCoreQ : ℝ) - E2) * mgHa24
    let I10_3 : ℝ := ((mgFrozenCoreQ : ℝ) - E3) * mgHa24
    let I11_1 : ℝ := (-(72 : ℝ) - (mgFrozenCoreQ : ℝ)) * mgHa24
    let dE : ℝ := E2p - E2
    let lam : ℝ := hcNm / (dE * mgHa24)
    let lam_nist_mean : ℝ := (4 * 60.98 + 2 * 62.49) / 6
    let f : ℝ := (2 / 3 : ℝ) * dE * (radTransProd mgOrb2sX mgOrb2pX 1 1 : ℝ)
    let A : ℝ := radRatePref * dE ^ 2 * f
    366.278 < I10_2 ∧ I10_2 < 366.280 ∧
      366.631 < I10_3 ∧ I10_3 < 366.634 ∧
      |I10_3 - 367.489| / 367.489 < 0.0024 ∧
      4.798 < I11_1 / I10_2 ∧ I11_1 / I10_2 < 4.800 ∧
      4.793 < (1761.8049 : ℝ) / 367.489 ∧ (1761.8049 : ℝ) / 367.489 < 4.795 ∧
      0.72371 < dE ∧ dE < 0.72373 ∧
      62.95 < lam ∧ lam < 62.97 ∧
      61.48 < lam_nist_mean ∧ lam_nist_mean < 61.49 ∧
      |lam - lam_nist_mean| / lam_nist_mean < 0.0245 ∧
      0.1214 < f ∧ f < 0.1216 ∧
      1.46e-9 < 1 / A ∧ 1 / A < 1.48e-9 := by
  dsimp only
  obtain ⟨_, _, h2_lo_q, h2_hi_q, h3_lo_q, h3_hi_q, h2p_lo_q, h2p_hi_q, hdip_lo_q, hdip_hi_q⟩ :=
    magnesium_x_exact
  have h2_lo := rat_lt_realCast (x := (-150.058483 : ℝ)) (by norm_num) h2_lo_q
  have h2_hi := realCast_lt_rat h2_hi_q (x := (-150.058480 : ℝ)) (by norm_num)
  have h3_lo := rat_lt_realCast (x := (-150.071462 : ℝ)) (by norm_num) h3_lo_q
  have h3_hi := realCast_lt_rat h3_hi_q (x := (-150.071454 : ℝ)) (by norm_num)
  have h2p_lo := rat_lt_realCast (x := (-149.334765 : ℝ)) (by norm_num) h2p_lo_q
  have h2p_hi := realCast_lt_rat h2p_hi_q (x := (-149.334756 : ℝ)) (by norm_num)
  have hdip_lo := rat_lt_realCast (x := (0.25186 : ℝ)) (by norm_num) hdip_lo_q
  have hdip_hi := realCast_lt_rat hdip_hi_q (x := (0.25187 : ℝ)) (by norm_num)
  have hcore : (mgFrozenCoreQ : ℝ) = -34969 / 256 := by unfold mgFrozenCoreQ; norm_num
  obtain ⟨hHa_lo, hHa_hi⟩ := mgHa24_bounds
  have hI2_lo : (366.278 : ℝ) < ((mgFrozenCoreQ : ℝ) - (mgDetEnergy mgOrb2sX 0 : ℝ)) * mgHa24 := by
    nlinarith only [h2_hi, hcore, hHa_lo]
  have hI2_hi : ((mgFrozenCoreQ : ℝ) - (mgDetEnergy mgOrb2sX 0 : ℝ)) * mgHa24 < 366.280 := by
    nlinarith only [h2_lo, hcore, hHa_hi]
  have hI3_lo : (366.631 : ℝ) < ((mgFrozenCoreQ : ℝ) - (mgDetEnergy mgOrb2sX_wilson 0 : ℝ)) * mgHa24 := by
    nlinarith only [h3_hi, hcore, hHa_lo]
  have hI3_hi : ((mgFrozenCoreQ : ℝ) - (mgDetEnergy mgOrb2sX_wilson 0 : ℝ)) * mgHa24 < 366.634 := by
    nlinarith only [h3_lo, hcore, hHa_hi]
  have hI11_lo : (1757.750 : ℝ) < (-(72 : ℝ) - (mgFrozenCoreQ : ℝ)) * mgHa24 := by
    nlinarith only [hcore, hHa_lo]
  have hI11_hi : (-(72 : ℝ) - (mgFrozenCoreQ : ℝ)) * mgHa24 < 1757.753 := by
    nlinarith only [hcore, hHa_hi]
  have hI2_pos : (0 : ℝ) < ((mgFrozenCoreQ : ℝ) - (mgDetEnergy mgOrb2sX 0 : ℝ)) * mgHa24 :=
    lt_trans (by norm_num) hI2_lo
  set dE := (mgDetEnergy mgOrb2pX 1 : ℝ) - (mgDetEnergy mgOrb2sX 0 : ℝ)
  set dip := (radTransProd mgOrb2sX mgOrb2pX 1 1 : ℝ)
  have hd_lo : (0.72371 : ℝ) < dE := by linarith only [h2p_lo, h2_hi]
  have hd_hi : dE < (0.72373 : ℝ) := by linarith only [h2p_hi, h2_lo]
  have hlam := mgSpecWavelength_bounds (dE := dE) (dE_lo := 0.72371) (dE_hi := 0.72373)
    (lam_lo := 62.95) (lam_hi := 62.97) (by norm_num) hd_lo hd_hi
    (by norm_num) (by norm_num) (by norm_num)
  have hf_lo : (0.1214 : ℝ) < (2 / 3 : ℝ) * dE * dip := by nlinarith only [hd_lo, hdip_lo]
  have hf_hi : (2 / 3 : ℝ) * dE * dip < (0.1216 : ℝ) := by nlinarith only [hd_lo, hd_hi, hdip_lo, hdip_hi]
  have hsq_lo : (0.52375 : ℝ) < dE ^ 2 := by nlinarith only [hd_lo]
  have hsq_hi : dE ^ 2 < (0.52379 : ℝ) := by nlinarith only [hd_lo, hd_hi]
  have hP_lo : (1.070e10 : ℝ) < radRatePref := by norm_num [radRatePref, alpha, hartreeJ, hbar, me, cLight]
  have hP_hi : radRatePref < (1.072e10 : ℝ) := by norm_num [radRatePref, alpha, hartreeJ, hbar, me, cLight]
  set A := radRatePref * dE ^ 2 * ((2 / 3 : ℝ) * dE * dip)
  have hA_lo : (6.80e8 : ℝ) < A := by
    have hfd : (0.52375 : ℝ) * 0.1214 < dE ^ 2 * ((2 / 3 : ℝ) * dE * dip) := by nlinarith only [hsq_lo, hf_lo]
    have hassoc : A = radRatePref * (dE ^ 2 * ((2 / 3 : ℝ) * dE * dip)) := by unfold A; ring
    rw [hassoc]; nlinarith only [hP_lo, hfd]
  have hA_hi : A < (6.84e8 : ℝ) := by
    have hfd : dE ^ 2 * ((2 / 3 : ℝ) * dE * dip) < (0.52379 : ℝ) * 0.1216 := by
      nlinarith only [hsq_lo, hsq_hi, hf_lo, hf_hi]
    have hassoc : A = radRatePref * (dE ^ 2 * ((2 / 3 : ℝ) * dE * dip)) := by unfold A; ring
    rw [hassoc]; nlinarith only [hP_lo, hP_hi, hsq_lo, hf_lo, hfd]
  have hA_pos : 0 < A := lt_trans (by norm_num) hA_lo
  refine ⟨hI2_lo, hI2_hi, hI3_lo, hI3_hi, ?_, ?_, ?_, by norm_num, by norm_num,
    hd_lo, hd_hi, hlam.1, hlam.2, by norm_num, by norm_num, ?_, hf_lo, hf_hi, ?_, ?_⟩
  · rw [div_lt_iff₀ (by norm_num), abs_lt]; constructor <;> linarith
  · rw [lt_div_iff₀ hI2_pos]; nlinarith only [hI11_lo, hI2_hi]
  · rw [div_lt_iff₀ hI2_pos]; nlinarith only [hI11_hi, hI2_lo]
  · rw [div_lt_iff₀ (by norm_num), abs_lt]; constructor <;> linarith [hlam.1, hlam.2]
  · rw [lt_div_iff₀ hA_pos]; nlinarith only [hA_hi]
  · rw [div_lt_iff₀ hA_pos]; nlinarith only [hA_lo]

/-! ### 4. Beryllium-like `Mg IX` (`Mg⁸⁺`): single determinant and `{2s², 2p²} ¹S₀` CI -/

def mgOrb2sIX : RadPoly := mgOrb2sOrth (529542 / 100000)
def mgOrb2pIX : RadPoly := [(1, 1, 488648 / 100000)]

def mgIXH11 : ℚ := mgFrozenCoreQ + 2 * mgValEffH mgOrb2sIX 0 + radJ mgOrb2sIX mgOrb2sIX
def mgIXH22 : ℚ :=
  mgFrozenCoreQ + 2 * mgValEffH mgOrb2pIX 1 + radJ mgOrb2pIX mgOrb2pIX +
    (2 / 5 : ℚ) * radFk mgOrb2pIX 2
def mgIXH12Sq : ℚ := (1 / 3 : ℚ) * (radGk mgOrb2sIX mgOrb2pIX 1) ^ 2

theorem magnesium_ix_slater_exact :
    radOverlap mgOrb1s mgOrb2sIX = 0 ∧
    (-161.907449 : ℚ) < mgIXH11 ∧ mgIXH11 < -161.907446 ∧
    (-159.885682 : ℚ) < mgIXH22 ∧ mgIXH22 < -159.885674 ∧
    (0.331465 : ℚ) < mgIXH12Sq ∧ mgIXH12Sq < 0.331475 := by
  decide +kernel

noncomputable abbrev mgIXCI_E : ℝ :=
  ((mgIXH11 : ℝ) + (mgIXH22 : ℝ) -
    Real.sqrt (((mgIXH11 : ℝ) - (mgIXH22 : ℝ)) ^ 2 + 4 * (mgIXH12Sq : ℝ))) / 2

/-- The `{2s², 2p²} ¹S₀` CI ground state of `Mg⁸⁺` lies at `-162.05990 Ha`, contributing
`+4.148 eV` of intravalence correlation (`6.55%` `2p²` admixture), raising `I₉` from
`322.419` to `326.568 eV`, and removing `74.5%` of the single-determinant error relative
to NIST `327.99 eV`. -/
theorem magnesium_ix_ci_and_ionization :
    (-162.05992 : ℝ) < mgIXCI_E ∧ mgIXCI_E < -162.05988 ∧
      let I9_det : ℝ := ((mgDetEnergy mgOrb2sX 0 : ℝ) - (mgIXH11 : ℝ)) * mgHa24
      let I9_ci : ℝ := ((mgDetEnergy mgOrb2sX 0 : ℝ) - mgIXCI_E) * mgHa24
      let dE : ℝ := ((mgIXH11 : ℝ) - mgIXCI_E) * mgHa24
      let w : ℝ := (mgIXH12Sq : ℝ) / (((mgIXH22 : ℝ) - mgIXCI_E) ^ 2 + (mgIXH12Sq : ℝ))
      322.418 < I9_det ∧ I9_det < 322.421 ∧
        326.567 < I9_ci ∧ I9_ci < 326.569 ∧
        4.147 < dE ∧ dE < 4.150 ∧
        0.0654 < w ∧ w < 0.0657 ∧
        0.744 < dE / (327.99 - I9_det) ∧ dE / (327.99 - I9_det) < 0.746 := by
  dsimp only
  obtain ⟨_, h11_lo_q, h11_hi_q, h22_lo_q, h22_hi_q, h12_lo_q, h12_hi_q⟩ := magnesium_ix_slater_exact
  obtain ⟨_, _, h10_lo_q, h10_hi_q, _⟩ := magnesium_x_exact
  have h11_lo := rat_lt_realCast (x := (-161.907449 : ℝ)) (by norm_num) h11_lo_q
  have h11_hi := realCast_lt_rat h11_hi_q (x := (-161.907446 : ℝ)) (by norm_num)
  have h22_lo := rat_lt_realCast (x := (-159.885682 : ℝ)) (by norm_num) h22_lo_q
  have h22_hi := realCast_lt_rat h22_hi_q (x := (-159.885674 : ℝ)) (by norm_num)
  have h12_lo := rat_lt_realCast (x := (0.331465 : ℝ)) (by norm_num) h12_lo_q
  have h12_hi := realCast_lt_rat h12_hi_q (x := (0.331475 : ℝ)) (by norm_num)
  have h10_lo := rat_lt_realCast (x := (-150.058483 : ℝ)) (by norm_num) h10_lo_q
  have h10_hi := realCast_lt_rat h10_hi_q (x := (-150.058480 : ℝ)) (by norm_num)
  set disc := ((mgIXH11 : ℝ) - (mgIXH22 : ℝ)) ^ 2 + 4 * (mgIXH12Sq : ℝ)
  have hd_lo : (-2.021776 : ℝ) < (mgIXH11 : ℝ) - (mgIXH22 : ℝ) := by linarith only [h11_lo, h22_hi]
  have hd_hi : (mgIXH11 : ℝ) - (mgIXH22 : ℝ) < -2.021763 := by linarith only [h11_hi, h22_lo]
  have hsq_lo : (2.32666 : ℝ) < Real.sqrt disc :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hd_lo, hd_hi, h12_lo])
  have hsq_hi : Real.sqrt disc < (2.32670 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by nlinarith only [hd_lo, hd_hi, h12_hi])
  have hE_lo : (-162.05992 : ℝ) < mgIXCI_E := by unfold mgIXCI_E; linarith only [h11_lo, h22_lo, hsq_hi]
  have hE_hi : mgIXCI_E < (-162.05988 : ℝ) := by unfold mgIXCI_E; linarith only [h11_hi, h22_hi, hsq_lo]
  obtain ⟨hHa_lo, hHa_hi⟩ := mgHa24_bounds
  have hI9d_lo : (322.418 : ℝ) < ((mgDetEnergy mgOrb2sX 0 : ℝ) - (mgIXH11 : ℝ)) * mgHa24 := by
    nlinarith only [h10_lo, h11_hi, hHa_lo]
  have hI9d_hi : ((mgDetEnergy mgOrb2sX 0 : ℝ) - (mgIXH11 : ℝ)) * mgHa24 < 322.421 := by
    nlinarith only [h10_hi, h11_lo, hHa_hi]
  have hdE_lo : (4.147 : ℝ) < ((mgIXH11 : ℝ) - mgIXCI_E) * mgHa24 := by
    nlinarith only [h11_lo, hE_hi, hHa_lo]
  have hdE_hi : ((mgIXH11 : ℝ) - mgIXCI_E) * mgHa24 < 4.150 := by
    nlinarith only [h11_hi, hE_lo, hHa_hi]
  have hgap_lo : (2.17419 : ℝ) < (mgIXH22 : ℝ) - mgIXCI_E := by linarith only [h22_lo, hE_hi]
  have hgap_hi : (mgIXH22 : ℝ) - mgIXCI_E < (2.17425 : ℝ) := by linarith only [h22_hi, hE_lo]
  have hden_pos : (0 : ℝ) < ((mgIXH22 : ℝ) - mgIXCI_E) ^ 2 + (mgIXH12Sq : ℝ) := by positivity
  have herr_pos : (0 : ℝ) < 327.99 - ((mgDetEnergy mgOrb2sX 0 : ℝ) - (mgIXH11 : ℝ)) * mgHa24 := by
    linarith only [hI9d_hi]
  refine ⟨hE_lo, hE_hi, hI9d_lo, hI9d_hi,
    by nlinarith only [h10_lo, hE_hi, hHa_lo], by nlinarith only [h10_hi, hE_lo, hHa_hi],
    hdE_lo, hdE_hi, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hden_pos]; nlinarith only [h12_lo, h12_hi, hgap_lo, hgap_hi]
  · rw [div_lt_iff₀ hden_pos]; nlinarith only [h12_lo, h12_hi, hgap_lo, hgap_hi]
  · rw [lt_div_iff₀ herr_pos]; linarith only [hdE_lo, hI9d_lo]
  · rw [div_lt_iff₀ herr_pos]; linarith only [hdE_hi, hI9d_hi]

/-! ### 5. Exact Table 4 SZ/DZ common-core cations `Mg VIII`–`Mg V` and `Mg V` selective CI -/

/-- General common-core `1s² 2s² 2pⁿ` term energy at `Z = 12` with `F²_{pp}` coefficient `f2c`. -/
def mgShell2pnTerm (n : ℕ) (f2c : ℚ) (R2s R2p : RadPoly) : ℚ :=
  mgFrozenCoreQ + 2 * mgValEffH R2s 0 + radJ R2s R2s +
    (n : ℚ) * mgValEffH R2p 1 + (2 * n : ℚ) * radJ R2s R2p -
    ((n : ℚ) / 3) * radGk R2s R2p 1 +
    ((n * (n - 1) / 2 : ℕ) : ℚ) * radJ R2p R2p + f2c * radFk R2p 2

-- Exact Table 4 5-decimal SZ and DZ orbitals for Mg VIII (Mg7+), Mg VII (Mg6+), Mg VI (Mg5+), Mg V (Mg4+)
def mgTab4_2sVIII_SZ : RadPoly := mgOrb2sOrth (516759 / 100000)
def mgTab4_2pVIII_SZ : RadPoly := [(1, 1, 485361 / 100000)]
def mgTab4_2sVIII_DZ : RadPoly := mgOrb2sOrth (516787 / 100000)
def mgTab4_2pVIII_DZ : RadPoly := [(1, 1, 461478 / 100000), (36996 / 100000, 1, 852187 / 100000)]

def mgTab4_2sVII_SZ : RadPoly := mgOrb2sOrth (504022 / 100000)
def mgTab4_2pVII_SZ : RadPoly := [(1, 1, 467714 / 100000)]
def mgTab4_2sVII_DZ : RadPoly := mgOrb2sOrth (504105 / 100000)
def mgTab4_2pVII_DZ : RadPoly := [(1, 1, 433740 / 100000), (56290 / 100000, 1, 787907 / 100000)]

def mgTab4_2sVI_SZ : RadPoly := mgOrb2sOrth (491368 / 100000)
def mgTab4_2pVI_SZ : RadPoly := [(1, 1, 450021 / 100000)]
def mgTab4_2sVI_DZ : RadPoly := mgOrb2sOrth (491547 / 100000)
def mgTab4_2pVI_DZ : RadPoly := [(1, 1, 405878 / 100000), (80321 / 100000, 1, 741834 / 100000)]

def mgTab4_2sV_SZ : RadPoly := mgOrb2sOrth (479304 / 100000)
def mgTab4_2pV_SZ : RadPoly := [(1, 1, 429223 / 100000)]
def mgTab4_2sV_DZ : RadPoly := mgOrb2sOrth (479676 / 100000)
def mgTab4_2pV_DZ : RadPoly := [(1, 1, 370209 / 100000), (124296 / 100000, 1, 694362 / 100000)]

def mgV_2p6_E : ℚ :=
  mgFrozenCoreQ + 6 * mgValEffH mgTab4_2pV_DZ 1 + 15 * radJ mgTab4_2pV_DZ mgTab4_2pV_DZ -
    (6 / 5 : ℚ) * radFk mgTab4_2pV_DZ 2

def mgV_CI_H12Sq : ℚ := (1 / 3 : ℚ) * (radGk mgTab4_2sV_DZ mgTab4_2pV_DZ 1) ^ 2

theorem magnesium_table4_cations_and_mgv_exact :
    (-171.630099 : ℚ) < mgShell2pnTerm 1 0 mgTab4_2sVIII_SZ mgTab4_2pVIII_SZ ∧
      mgShell2pnTerm 1 0 mgTab4_2sVIII_SZ mgTab4_2pVIII_SZ < -171.630095 ∧
    (-171.643557 : ℚ) < mgShell2pnTerm 1 0 mgTab4_2sVIII_DZ mgTab4_2pVIII_DZ ∧
      mgShell2pnTerm 1 0 mgTab4_2sVIII_DZ mgTab4_2pVIII_DZ < -171.643554 ∧
    (-179.828207 : ℚ) < mgShell2pnTerm 2 (-1 / 5) mgTab4_2sVII_SZ mgTab4_2pVII_SZ ∧
      mgShell2pnTerm 2 (-1 / 5) mgTab4_2sVII_SZ mgTab4_2pVII_SZ < -179.828203 ∧
    (-179.873561 : ℚ) < mgShell2pnTerm 2 (-1 / 5) mgTab4_2sVII_DZ mgTab4_2pVII_DZ ∧
      mgShell2pnTerm 2 (-1 / 5) mgTab4_2sVII_DZ mgTab4_2pVII_DZ < -179.873558 ∧
    (-186.587694 : ℚ) < mgShell2pnTerm 3 (-3 / 5) mgTab4_2sVI_SZ mgTab4_2pVI_SZ ∧
      mgShell2pnTerm 3 (-3 / 5) mgTab4_2sVI_SZ mgTab4_2pVI_SZ < -186.587690 ∧
    (-186.691417 : ℚ) < mgShell2pnTerm 3 (-3 / 5) mgTab4_2sVI_DZ mgTab4_2pVI_DZ ∧
      mgShell2pnTerm 3 (-3 / 5) mgTab4_2sVI_DZ mgTab4_2pVI_DZ < -186.691413 ∧
    (-191.540372 : ℚ) < mgShell2pnTerm 4 (-3 / 5) mgTab4_2sV_SZ mgTab4_2pV_SZ ∧
      mgShell2pnTerm 4 (-3 / 5) mgTab4_2sV_SZ mgTab4_2pV_SZ < -191.540368 ∧
    (-191.767009 : ℚ) < mgShell2pnTerm 4 (-3 / 5) mgTab4_2sV_DZ mgTab4_2pV_DZ ∧
      mgShell2pnTerm 4 (-3 / 5) mgTab4_2sV_DZ mgTab4_2pV_DZ < -191.767005 ∧
    (0.703878 : ℚ) < radFk mgTab4_2pV_DZ 2 ∧ radFk mgTab4_2pV_DZ 2 < 0.703888 ∧
    (-188.831207 : ℚ) < mgV_2p6_E ∧ mgV_2p6_E < -188.831202 ∧
    (0.267674 : ℚ) < mgV_CI_H12Sq ∧ mgV_CI_H12Sq < 0.267681 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- Complete Table 5 `I₈, I₇, I₆, I₅` ionization ladder (both SZ and DZ), `Mg V` `2p⁴`
single-configuration ratio `3/2`, and selective `{2s² 2p⁴, 2p⁶} ¹S₀` CI (`Δ_D = 4.597 eV`,
`Δ_S : 11.492 → 8.707 eV`, `H₁₂ = 14.078 eV`, `Δ_prom = 79.885 eV`, diagonal separation
`68.394 eV`, `3.76%` `2p⁶` admixture, compressed ratio `0.894`). -/
theorem magnesium_cation_ladder_and_mgv_ci :
    let E_IX : ℝ := (mgIXH11 : ℝ)
    let E_VIII_sz : ℝ := (mgShell2pnTerm 1 0 mgTab4_2sVIII_SZ mgTab4_2pVIII_SZ : ℝ)
    let E_VIII_dz : ℝ := (mgShell2pnTerm 1 0 mgTab4_2sVIII_DZ mgTab4_2pVIII_DZ : ℝ)
    let E_VII_sz : ℝ := (mgShell2pnTerm 2 (-1 / 5) mgTab4_2sVII_SZ mgTab4_2pVII_SZ : ℝ)
    let E_VII_dz : ℝ := (mgShell2pnTerm 2 (-1 / 5) mgTab4_2sVII_DZ mgTab4_2pVII_DZ : ℝ)
    let E_VI_sz : ℝ := (mgShell2pnTerm 3 (-3 / 5) mgTab4_2sVI_SZ mgTab4_2pVI_SZ : ℝ)
    let E_VI_dz : ℝ := (mgShell2pnTerm 3 (-3 / 5) mgTab4_2sVI_DZ mgTab4_2pVI_DZ : ℝ)
    let E_V_sz : ℝ := (mgShell2pnTerm 4 (-3 / 5) mgTab4_2sV_SZ mgTab4_2pV_SZ : ℝ)
    let E_V_dz : ℝ := (mgShell2pnTerm 4 (-3 / 5) mgTab4_2sV_DZ mgTab4_2pV_DZ : ℝ)
    let F2 : ℝ := (radFk mgTab4_2pV_DZ 2 : ℝ)
    let dD : ℝ := (6 / 25 : ℝ) * F2 * mgHa24
    let dS : ℝ := (3 / 5 : ℝ) * F2 * mgHa24
    let dProm : ℝ := ((mgV_2p6_E : ℝ) - E_V_dz) * mgHa24
    let h12sq_eV2 : ℝ := (mgV_CI_H12Sq : ℝ) * mgHa24 ^ 2
    let dS_ci : ℝ := (dS + dProm - Real.sqrt ((dS - dProm) ^ 2 + 4 * h12sq_eV2)) / 2
    let w_p6 : ℝ := h12sq_eV2 / ((dProm - dS_ci) ^ 2 + h12sq_eV2)
    ((3 / 5 : ℝ) - 6 / 25) / (6 / 25) = 3 / 2 ∧
      264.560 < (E_IX - E_VIII_sz) * mgHa24 ∧ (E_IX - E_VIII_sz) * mgHa24 < 264.562 ∧
      264.926 < (E_IX - E_VIII_dz) * mgHa24 ∧ (E_IX - E_VIII_dz) * mgHa24 < 264.928 ∧
      223.076 < (E_VIII_sz - E_VII_sz) * mgHa24 ∧ (E_VIII_sz - E_VII_sz) * mgHa24 < 223.078 ∧
      223.944 < (E_VIII_dz - E_VII_dz) * mgHa24 ∧ (E_VIII_dz - E_VII_dz) * mgHa24 < 223.946 ∧
      183.930 < (E_VII_sz - E_VI_sz) * mgHa24 ∧ (E_VII_sz - E_VI_sz) * mgHa24 < 183.932 ∧
      185.518 < (E_VII_dz - E_VI_dz) * mgHa24 ∧ (E_VII_dz - E_VI_dz) * mgHa24 < 185.520 ∧
      134.765 < (E_VI_sz - E_V_sz) * mgHa24 ∧ (E_VI_sz - E_V_sz) * mgHa24 < 134.767 ∧
      138.110 < (E_VI_dz - E_V_dz) * mgHa24 ∧ (E_VI_dz - E_V_dz) * mgHa24 < 138.112 ∧
      4.596 < dD ∧ dD < 4.598 ∧
      11.491 < dS ∧ dS < 11.493 ∧
      14.077 < Real.sqrt h12sq_eV2 ∧ Real.sqrt h12sq_eV2 < 14.079 ∧
      79.884 < dProm ∧ dProm < 79.887 ∧
      68.392 < dProm - dS ∧ dProm - dS < 68.395 ∧
      8.706 < dS_ci ∧ dS_ci < 8.709 ∧
      0.0375 < w_p6 ∧ w_p6 < 0.0378 ∧
      0.893 < (dS_ci - dD) / dD ∧ (dS_ci - dD) / dD < 0.895 := by
  dsimp only
  obtain ⟨_, h9_lo_q, h9_hi_q, _⟩ := magnesium_ix_slater_exact
  obtain ⟨h8s_lo_q, h8s_hi_q, h8d_lo_q, h8d_hi_q, h7s_lo_q, h7s_hi_q, h7d_lo_q, h7d_hi_q,
      h6s_lo_q, h6s_hi_q, h6d_lo_q, h6d_hi_q, h5s_lo_q, h5s_hi_q, h5d_lo_q, h5d_hi_q,
      hf2_lo_q, hf2_hi_q, hp6_lo_q, hp6_hi_q, hc_lo_q, hc_hi_q⟩ :=
    magnesium_table4_cations_and_mgv_exact
  have h9_lo := rat_lt_realCast (x := (-161.907449 : ℝ)) (by norm_num) h9_lo_q
  have h9_hi := realCast_lt_rat h9_hi_q (x := (-161.907446 : ℝ)) (by norm_num)
  have h8s_lo := rat_lt_realCast (x := (-171.630099 : ℝ)) (by norm_num) h8s_lo_q
  have h8s_hi := realCast_lt_rat h8s_hi_q (x := (-171.630095 : ℝ)) (by norm_num)
  have h8d_lo := rat_lt_realCast (x := (-171.643557 : ℝ)) (by norm_num) h8d_lo_q
  have h8d_hi := realCast_lt_rat h8d_hi_q (x := (-171.643554 : ℝ)) (by norm_num)
  have h7s_lo := rat_lt_realCast (x := (-179.828207 : ℝ)) (by norm_num) h7s_lo_q
  have h7s_hi := realCast_lt_rat h7s_hi_q (x := (-179.828203 : ℝ)) (by norm_num)
  have h7d_lo := rat_lt_realCast (x := (-179.873561 : ℝ)) (by norm_num) h7d_lo_q
  have h7d_hi := realCast_lt_rat h7d_hi_q (x := (-179.873558 : ℝ)) (by norm_num)
  have h6s_lo := rat_lt_realCast (x := (-186.587694 : ℝ)) (by norm_num) h6s_lo_q
  have h6s_hi := realCast_lt_rat h6s_hi_q (x := (-186.587690 : ℝ)) (by norm_num)
  have h6d_lo := rat_lt_realCast (x := (-186.691417 : ℝ)) (by norm_num) h6d_lo_q
  have h6d_hi := realCast_lt_rat h6d_hi_q (x := (-186.691413 : ℝ)) (by norm_num)
  have h5s_lo := rat_lt_realCast (x := (-191.540372 : ℝ)) (by norm_num) h5s_lo_q
  have h5s_hi := realCast_lt_rat h5s_hi_q (x := (-191.540368 : ℝ)) (by norm_num)
  have h5d_lo := rat_lt_realCast (x := (-191.767009 : ℝ)) (by norm_num) h5d_lo_q
  have h5d_hi := realCast_lt_rat h5d_hi_q (x := (-191.767005 : ℝ)) (by norm_num)
  have hf2_lo := rat_lt_realCast (x := (0.703878 : ℝ)) (by norm_num) hf2_lo_q
  have hf2_hi := realCast_lt_rat hf2_hi_q (x := (0.703888 : ℝ)) (by norm_num)
  have hp6_lo := rat_lt_realCast (x := (-188.831207 : ℝ)) (by norm_num) hp6_lo_q
  have hp6_hi := realCast_lt_rat hp6_hi_q (x := (-188.831202 : ℝ)) (by norm_num)
  have hc_lo := rat_lt_realCast (x := (0.267674 : ℝ)) (by norm_num) hc_lo_q
  have hc_hi := realCast_lt_rat hc_hi_q (x := (0.267681 : ℝ)) (by norm_num)
  obtain ⟨hHa_lo, hHa_hi⟩ := mgHa24_bounds
  set dD := (6 / 25 : ℝ) * (radFk mgTab4_2pV_DZ 2 : ℝ) * mgHa24
  set dS := (3 / 5 : ℝ) * (radFk mgTab4_2pV_DZ 2 : ℝ) * mgHa24
  set dProm := ((mgV_2p6_E : ℝ) - (mgShell2pnTerm 4 (-3 / 5) mgTab4_2sV_DZ mgTab4_2pV_DZ : ℝ)) * mgHa24
  set h12sq := (mgV_CI_H12Sq : ℝ) * mgHa24 ^ 2
  have hdD_lo : (4.5966 : ℝ) < dD := by dsimp [dD]; nlinarith only [hf2_lo, hHa_lo]
  have hdD_hi : dD < (4.5971 : ℝ) := by dsimp [dD]; nlinarith only [hf2_lo, hf2_hi, hHa_lo, hHa_hi]
  have hdS_lo : (11.4916 : ℝ) < dS := by dsimp [dS]; nlinarith only [hf2_lo, hHa_lo]
  have hdS_hi : dS < (11.4926 : ℝ) := by dsimp [dS]; nlinarith only [hf2_lo, hf2_hi, hHa_lo, hHa_hi]
  have hdP_lo : (79.8850 : ℝ) < dProm := by dsimp [dProm]; nlinarith only [hp6_lo, h5d_hi, hHa_lo]
  have hdP_hi : dProm < (79.8860 : ℝ) := by dsimp [dProm]; nlinarith only [hp6_hi, h5d_lo, hHa_hi]
  have hHa2_lo : (740.4255 : ℝ) < mgHa24 ^ 2 := by nlinarith only [hHa_lo]
  have hHa2_hi : mgHa24 ^ 2 < (740.4258 : ℝ) := by nlinarith only [hHa_lo, hHa_hi]
  have hh12_lo : (198.192 : ℝ) < h12sq := by dsimp [h12sq]; nlinarith only [hc_lo, hHa2_lo]
  have hh12_hi : h12sq < (198.200 : ℝ) := by dsimp [h12sq]; nlinarith only [hc_lo, hc_hi, hHa2_lo, hHa2_hi]
  set disc := (dS - dProm) ^ 2 + 4 * h12sq
  have hdiff_lo : (-68.3944 : ℝ) < dS - dProm := by linarith only [hdS_lo, hdP_hi]
  have hdiff_hi : dS - dProm < (-68.3924 : ℝ) := by linarith only [hdS_hi, hdP_lo]
  have hsq_lo : (73.9610 : ℝ) < Real.sqrt disc :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hdiff_lo, hdiff_hi, hh12_lo])
  have hsq_hi : Real.sqrt disc < (73.9645 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by nlinarith only [hdiff_lo, hdiff_hi, hh12_hi])
  set dS_ci := (dS + dProm - Real.sqrt disc) / 2
  have hci_lo : (8.7060 : ℝ) < dS_ci := by dsimp [dS_ci]; linarith only [hdS_lo, hdP_lo, hsq_hi]
  have hci_hi : dS_ci < (8.7089 : ℝ) := by dsimp [dS_ci]; linarith only [hdS_hi, hdP_hi, hsq_lo]
  have hgap_lo : (71.1760 : ℝ) < dProm - dS_ci := by linarith only [hdP_lo, hci_hi]
  have hgap_hi : dProm - dS_ci < (71.1800 : ℝ) := by linarith only [hdP_hi, hci_lo]
  have hden_pos : (0 : ℝ) < (dProm - dS_ci) ^ 2 + h12sq := by positivity
  refine ⟨by norm_num,
    by nlinarith only [h9_lo, h8s_hi, hHa_lo], by nlinarith only [h9_hi, h8s_lo, hHa_hi],
    by nlinarith only [h9_lo, h8d_hi, hHa_lo], by nlinarith only [h9_hi, h8d_lo, hHa_hi],
    by nlinarith only [h8s_lo, h7s_hi, hHa_lo], by nlinarith only [h8s_hi, h7s_lo, hHa_hi],
    by nlinarith only [h8d_lo, h7d_hi, hHa_lo], by nlinarith only [h8d_hi, h7d_lo, hHa_hi],
    by nlinarith only [h7s_lo, h6s_hi, hHa_lo], by nlinarith only [h7s_hi, h6s_lo, hHa_hi],
    by nlinarith only [h7d_lo, h6d_hi, hHa_lo], by nlinarith only [h7d_hi, h6d_lo, hHa_hi],
    by nlinarith only [h6s_lo, h5s_hi, hHa_lo], by nlinarith only [h6s_hi, h5s_lo, hHa_hi],
    by nlinarith only [h6d_lo, h5d_hi, hHa_lo], by nlinarith only [h6d_hi, h5d_lo, hHa_hi],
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
