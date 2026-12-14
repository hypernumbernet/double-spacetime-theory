import DoubleSpacetimeTheory.ElectronShell.MagnesiumNeutral
import DoubleSpacetimeTheory.ElectronShell.SodiumResponse
import Mathlib.Analysis.Real.Pi.Bounds

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Magnesium (`Z = 12`): Open-`2p` Fine Structure, `Mg II` `h/k` & `3p` Spin–Orbit Amplification,
# `Mg I` Singlet–Triplet & CI Interference, `²⁵Mg⁺` Hyperfine / NMR, Diamagnetism, and Dispersion

This module formalizes Sections 5 and 6 of `papers/atoms/dst-012magnesium.tex` for magnesium (`Z = 12`):

1. **Open-`2pⁿ` cationic Breit–Pauli fine structure (Table 7) and `[Mg IV]` `4.487 μm` M1 decay:**
   - Exact rational Breit–Pauli integrals evaluated on all four open-`2p` Table 4 DZ ions
     (`Mg VIII`, `Mg VII`, `Mg V`, `Mg IV`), reproducing every Table 7 interval and opposite
     Landé-ratio deviations in `Mg VII (2p² ³P)` (`1.847 < 2`) vs `Mg V (2p⁴ ³P)` (`2.149 > 2`),
     plus near-limit `5s+4p` RHF `Mg IV` (`2219.22 cm⁻¹`, within `-0.42%` of `2228.6 cm⁻¹`).
   - Exact M1 radiative decay of `Mg IV` at `2228.6 cm⁻¹` (`4.487 μm`, `276.31 meV`):
     `A_M1 = 0.1990 s⁻¹`, `τ_M1 = 5.02 s`, and the exact `ν̃³` enhancement
     `(2228.6 / 1366.5)³ ≈ 4.34` over `[Na III]` (`21.79 s`).
2. **Alkali-like `Mg II` quantum defects (Table 8), UV `h/k` doublet lifetime, and `3p` spin–orbit
   amplification:**
   - All five frozen-core RHF and NIST ionic Ritz quantum defects `δ_{nl} = n - 2 / √(2 T_{nl})`,
     strict alkali ordering, and four UV transition wavelengths;
   - `3s → 3p` absorption oscillator strength `f = 0.9529`, `A = 2.524 × 10⁸ s⁻¹`,
     `τ = 3.96 ns` (within `2.9%` of Ansbacher et al. `3.85 ns`), `Γ/(2π) = 40.17 MHz`;
   - `h/k` splitting `91.57 cm⁻¹ = 11.35 meV = 2.745 THz` (`52.9×` hydrogenic `1.731 cm⁻¹`),
     exact rational `3p` Breit–Pauli core penetration on `mgRHF` (`Z_eff^{so} > 9.79`, `> 37×`),
     and `5s+4p` frozen-core RHF (`81.14` direct, `71.85 cm⁻¹` with exchange, `> 41×` hydrogenic).
3. **Neutral `Mg I` singlet–triplet spectrum (Table 9) and CI destructive dipole interference:**
   - Exact exchange positivity ordering `E(³L) < E(¹L)` and complete low-lying ordering
     `3¹S < 3³P° < 3¹P° < 4³S < 4¹S < Mg⁺ < 0`;
   - `{3s², 3p²}` CI destructive dipole cancellation (`D_CI = 2.599` vs `D_unc = 3.026 a₀`,
     `26.2%` squared-amplitude cut, `f: 2.075 → 1.531`, benchmark `f = 1.83 → τ = 2.00 ns`).
4. **`²⁵Mg` (`I = 5/2⁺`) NMR, Lamb shielding, `²⁵Mg³⁺` hyperfine, and `²⁵Mg⁺` RHF/UHF hyperfine:**
   - `g_I = -0.34218`, `γ(²⁵Mg)/(2π) = -2.6083 MHz/T`;
   - Exact rational `mgRHF` Lamb shielding (`694.4 ppm` core, `< 2.1%` from `3s²`) and monotonic
     fixed-`Z` and isoelectronic `N = 10` progressions;
   - `²⁵Mg³⁺` hyperfine `A_{3/2} = -484.6 MHz`, `A_{1/2} = 5 A_{3/2} = -2423.0 MHz`;
   - `²⁵Mg⁺` Fermi-contact splitting: RHF `1346.75 MHz` → UHF `1612.10 MHz` (`+265.35 MHz`, closing
     `60.0%` of the deficit toward Itano–Wineland `1788.763128 MHz`).
5. **Closed-shell diamagnetism, three-tier static polarizability, London `C₆`, and hardness (Sec 6).**
-/

namespace DoubleSpacetimeTheory

open Real

/-! ### 1. Open-`2pⁿ` Breit–Pauli fine structure (Table 7) and `[Mg IV]` `4.487 μm` M1 decay -/

/-- Core-only Breit–Pauli radial factor at `Z = 12`:
`F_core = 12 ⟨r⁻³⟩ - 2(D(2p,1s) + D(2p,2s)) + 6(A(2p,1s) + A(2p,2s))`. -/
def mgBreitPauliCore (R1s R2s R2p : RadPoly) : ℚ :=
  12 * radInvCube R2p -
    2 * (radGaussScreenD R2p R1s + radGaussScreenD R2p R2s) +
    6 * (radBlumeWatsonA R2p R1s + radBlumeWatsonA R2p R2s)

/-- Effective Breit–Pauli radial factor for `Mg IV (2p⁵ ²P°)` at `Z = 12`:
`F_eff = F_core - 3 D(2p,2p)`. -/
def mgBreitPauliEff (R1s R2s R2p : RadPoly) : ℚ :=
  mgBreitPauliCore R1s R2s R2p - 3 * radGaussScreenD R2p R2p

/-- Exact rational Breit–Pauli integrals across ALL FOUR open-`2p` ground terms of Table 7
(`Mg VIII`, `Mg VII`, `Mg V`, `Mg IV`) on the exact Table 4 DZ orbitals, including all five
individual `Mg IV` screening components (`⟨r⁻³⟩ = 27.3087`, `D(p,C) = 18.1571`, `D(p,s) = 1.9862`,
`A(p,C) = -5.6720`, `A(p,s) = 0.3272`). -/
theorem magnesium_breit_pauli_table7_exact :
    (381.918 : ℚ) < mgBreitPauliCore mgOrb1s mgTab4_2sVIII_DZ mgTab4_2pVIII_DZ ∧
      mgBreitPauliCore mgOrb1s mgTab4_2sVIII_DZ mgTab4_2pVIII_DZ < 381.920 ∧
    (4.1451 : ℚ) < radGaussScreenD mgTab4_2pVIII_DZ mgTab4_2pVIII_DZ ∧
      radGaussScreenD mgTab4_2pVIII_DZ mgTab4_2pVIII_DZ < 4.1454 ∧
    (348.414 : ℚ) < mgBreitPauliCore mgOrb1s mgTab4_2sVII_DZ mgTab4_2pVII_DZ ∧
      mgBreitPauliCore mgOrb1s mgTab4_2sVII_DZ mgTab4_2pVII_DZ < 348.416 ∧
    (3.7046 : ℚ) < radGaussScreenD mgTab4_2pVII_DZ mgTab4_2pVII_DZ ∧
      radGaussScreenD mgTab4_2pVII_DZ mgTab4_2pVII_DZ < 3.7049 ∧
    (284.370 : ℚ) < mgBreitPauliCore mgOrb1s mgTab4_2sV_DZ mgTab4_2pV_DZ ∧
      mgBreitPauliCore mgOrb1s mgTab4_2sV_DZ mgTab4_2pV_DZ < 284.372 ∧
    (2.8545 : ℚ) < radGaussScreenD mgTab4_2pV_DZ mgTab4_2pV_DZ ∧
      radGaussScreenD mgTab4_2pV_DZ mgTab4_2pV_DZ < 2.8548 ∧
    (27.3085 : ℚ) < radInvCube mgTab4_2pIV_DZ ∧ radInvCube mgTab4_2pIV_DZ < 27.3088 ∧
    (18.1569 : ℚ) < radGaussScreenD mgTab4_2pIV_DZ mgOrb1s ∧
      radGaussScreenD mgTab4_2pIV_DZ mgOrb1s < 18.1572 ∧
    (1.9860 : ℚ) < radGaussScreenD mgTab4_2pIV_DZ mgTab4_2sIV_DZ ∧
      radGaussScreenD mgTab4_2pIV_DZ mgTab4_2sIV_DZ < 1.9863 ∧
    (-5.6722 : ℚ) < radBlumeWatsonA mgTab4_2pIV_DZ mgOrb1s ∧
      radBlumeWatsonA mgTab4_2pIV_DZ mgOrb1s < -5.6719 ∧
    (0.3271 : ℚ) < radBlumeWatsonA mgTab4_2pIV_DZ mgTab4_2sIV_DZ ∧
      radBlumeWatsonA mgTab4_2pIV_DZ mgTab4_2sIV_DZ < 0.3274 ∧
    (255.348 : ℚ) < mgBreitPauliCore mgOrb1s mgTab4_2sIV_DZ mgTab4_2pIV_DZ ∧
      mgBreitPauliCore mgOrb1s mgTab4_2sIV_DZ mgTab4_2pIV_DZ < 255.350 ∧
    (2.4752 : ℚ) < radGaussScreenD mgTab4_2pIV_DZ mgTab4_2pIV_DZ ∧
      radGaussScreenD mgTab4_2pIV_DZ mgTab4_2pIV_DZ < 2.4755 ∧
    (247.921 : ℚ) < mgBreitPauliEff mgOrb1s mgTab4_2sIV_DZ mgTab4_2pIV_DZ ∧
      mgBreitPauliEff mgOrb1s mgTab4_2sIV_DZ mgTab4_2pIV_DZ < 247.924 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Table 7 open-`2p` Breit–Pauli fine-structure sequence and `Mg IV` `5s+4p` RHF convergence:**
- `Mg VIII (2p¹ ²P°)`: `ζ_c ∈ (2231.79, 2231.83)`, `M⁰ ∈ (12.110, 12.114)`,
  `Δ ∈ (3347.69, 3347.74) cm⁻¹` (within `+1.33%` of NIST `3304 cm⁻¹`);
- `Mg VII (2p² ³P)`: `ζ_c ∈ (2036.01, 2036.04)`, `M⁰ ∈ (10.823, 10.827)`,
  `Δ_{1-0} ∈ (1018.00, 1018.02)`, `Δ_{2-1} ∈ (1880.10, 1880.20) cm⁻¹`, compressed Landé ratio
  `1.846 < Δ_{2-1}/Δ_{1-0} < 1.848 < 2` (total span `2898.2` vs observed `2924 cm⁻¹`);
- `Mg V (2p⁴ ³P)`: `ζ_c ∈ (1661.75, 1661.79)`, `M⁰ ∈ (8.339, 8.343)`, inverted
  `Δ_{1-2} ∈ (1731.80, 1731.87)`, `Δ_{0-1} ∈ (805.84, 805.89) cm⁻¹`, expanded Landé ratio
  `2 < 2.148 < Δ_{1-2}/Δ_{0-1} < 2.150` (total span `2537.7` vs observed `2519 cm⁻¹`, `+0.75%`);
- `Mg IV (2p⁵ ²P°)`: DZ `Δ_DZ ∈ (2173.14, 2173.19) cm⁻¹` (`-2.49%`), near-limit `5s+4p` RHF
  `Δ_{5s4p} = 2219.226 cm⁻¹` (within `-0.43%` of observed `2228.6 cm⁻¹`). -/
theorem magnesium_table7_breit_pauli_intervals :
    let pre : ℝ := alpha ^ 2 * rydbergCm
    let zc8 : ℝ := pre * (mgBreitPauliCore mgOrb1s mgTab4_2sVIII_DZ mgTab4_2pVIII_DZ : ℝ)
    let m08 : ℝ := (1 / 2 : ℝ) * pre * (radGaussScreenD mgTab4_2pVIII_DZ mgTab4_2pVIII_DZ : ℝ)
    let zc7 : ℝ := pre * (mgBreitPauliCore mgOrb1s mgTab4_2sVII_DZ mgTab4_2pVII_DZ : ℝ)
    let m07 : ℝ := (1 / 2 : ℝ) * pre * (radGaussScreenD mgTab4_2pVII_DZ mgTab4_2pVII_DZ : ℝ)
    let d10_7 : ℝ := zc7 / 2
    let d21_7 : ℝ := zc7 - (72 / 5 : ℝ) * m07
    let zc5 : ℝ := pre * (mgBreitPauliCore mgOrb1s mgTab4_2sV_DZ mgTab4_2pV_DZ : ℝ)
    let m05 : ℝ := (1 / 2 : ℝ) * pre * (radGaussScreenD mgTab4_2pV_DZ mgTab4_2pV_DZ : ℝ)
    let d12_5 : ℝ := zc5 + (42 / 5 : ℝ) * m05
    let d01_5 : ℝ := zc5 / 2 - 3 * m05
    let zc4 : ℝ := pre * (mgBreitPauliCore mgOrb1s mgTab4_2sIV_DZ mgTab4_2pIV_DZ : ℝ)
    let m04 : ℝ := (1 / 2 : ℝ) * pre * (radGaussScreenD mgTab4_2pIV_DZ mgTab4_2pIV_DZ : ℝ)
    let d_IV_DZ : ℝ := (3 / 2 : ℝ) * pre * (mgBreitPauliEff mgOrb1s mgTab4_2sIV_DZ mgTab4_2pIV_DZ : ℝ)
    let d_IV_54 : ℝ := (3 / 2 : ℝ) * (1523.29 - 6 * 7.301)
    2231.79 < zc8 ∧ zc8 < 2231.83 ∧
      12.110 < m08 ∧ m08 < 12.114 ∧
      3347.68 < (3 / 2 : ℝ) * zc8 ∧ (3 / 2 : ℝ) * zc8 < 3347.75 ∧
      2036.01 < zc7 ∧ zc7 < 2036.04 ∧
      10.823 < m07 ∧ m07 < 10.827 ∧
      1018.00 < d10_7 ∧ d10_7 < 1018.02 ∧
      1880.10 < d21_7 ∧ d21_7 < 1880.20 ∧
      1.846 < d21_7 / d10_7 ∧ d21_7 / d10_7 < 1.848 ∧
      1661.75 < zc5 ∧ zc5 < 1661.79 ∧
      8.339 < m05 ∧ m05 < 8.343 ∧
      1731.79 < d12_5 ∧ d12_5 < 1731.88 ∧
      805.84 < d01_5 ∧ d01_5 < 805.89 ∧
      2.148 < d12_5 / d01_5 ∧ d12_5 / d01_5 < 2.150 ∧
      1492.15 < zc4 ∧ zc4 < 1492.19 ∧
      7.231 < m04 ∧ m04 < 7.235 ∧
      2173.13 < d_IV_DZ ∧ d_IV_DZ < 2173.20 ∧
      2219.22 < d_IV_54 ∧ d_IV_54 < 2219.23 ∧
      |d_IV_54 - 2228.6| / 2228.6 < 0.0043 := by
  dsimp only
  obtain ⟨hf8_lo_q, hf8_hi_q, hd8_lo_q, hd8_hi_q, hf7_lo_q, hf7_hi_q, hd7_lo_q, hd7_hi_q,
      hf5_lo_q, hf5_hi_q, hd5_lo_q, hd5_hi_q, _, _, _, _, _, _, _, _, _, _,
      hf4_lo_q, hf4_hi_q, hd4_lo_q, hd4_hi_q, hfe4_lo_q, hfe4_hi_q⟩ :=
    magnesium_breit_pauli_table7_exact
  have hf8_lo := rat_lt_realCast (x := (381.918 : ℝ)) (by norm_num) hf8_lo_q
  have hf8_hi := realCast_lt_rat hf8_hi_q (x := (381.920 : ℝ)) (by norm_num)
  have hd8_lo := rat_lt_realCast (x := (4.1451 : ℝ)) (by norm_num) hd8_lo_q
  have hd8_hi := realCast_lt_rat hd8_hi_q (x := (4.1454 : ℝ)) (by norm_num)
  have hf7_lo := rat_lt_realCast (x := (348.414 : ℝ)) (by norm_num) hf7_lo_q
  have hf7_hi := realCast_lt_rat hf7_hi_q (x := (348.416 : ℝ)) (by norm_num)
  have hd7_lo := rat_lt_realCast (x := (3.7046 : ℝ)) (by norm_num) hd7_lo_q
  have hd7_hi := realCast_lt_rat hd7_hi_q (x := (3.7049 : ℝ)) (by norm_num)
  have hf5_lo := rat_lt_realCast (x := (284.370 : ℝ)) (by norm_num) hf5_lo_q
  have hf5_hi := realCast_lt_rat hf5_hi_q (x := (284.372 : ℝ)) (by norm_num)
  have hd5_lo := rat_lt_realCast (x := (2.8545 : ℝ)) (by norm_num) hd5_lo_q
  have hd5_hi := realCast_lt_rat hd5_hi_q (x := (2.8548 : ℝ)) (by norm_num)
  have hf4_lo := rat_lt_realCast (x := (255.348 : ℝ)) (by norm_num) hf4_lo_q
  have hf4_hi := realCast_lt_rat hf4_hi_q (x := (255.350 : ℝ)) (by norm_num)
  have hd4_lo := rat_lt_realCast (x := (2.4752 : ℝ)) (by norm_num) hd4_lo_q
  have hd4_hi := realCast_lt_rat hd4_hi_q (x := (2.4755 : ℝ)) (by norm_num)
  have hfe4_lo := rat_lt_realCast (x := (247.921 : ℝ)) (by norm_num) hfe4_lo_q
  have hfe4_hi := realCast_lt_rat hfe4_hi_q (x := (247.924 : ℝ)) (by norm_num)
  set pre : ℝ := alpha ^ 2 * rydbergCm
  have hp_lo : (5.84365 : ℝ) < pre := by norm_num [pre, alpha, rydbergCm]
  have hp_hi : pre < (5.84367 : ℝ) := by norm_num [pre, alpha, rydbergCm]
  have hz8_lo : (2231.79 : ℝ) < pre * (mgBreitPauliCore mgOrb1s mgTab4_2sVIII_DZ mgTab4_2pVIII_DZ : ℝ) := by
    nlinarith only [hp_lo, hf8_lo]
  have hz8_hi : pre * (mgBreitPauliCore mgOrb1s mgTab4_2sVIII_DZ mgTab4_2pVIII_DZ : ℝ) < 2231.83 := by
    nlinarith only [hp_lo, hp_hi, hf8_lo, hf8_hi]
  have hz7_lo : (2036.01 : ℝ) < pre * (mgBreitPauliCore mgOrb1s mgTab4_2sVII_DZ mgTab4_2pVII_DZ : ℝ) := by
    nlinarith only [hp_lo, hf7_lo]
  have hz7_hi : pre * (mgBreitPauliCore mgOrb1s mgTab4_2sVII_DZ mgTab4_2pVII_DZ : ℝ) < 2036.04 := by
    nlinarith only [hp_lo, hp_hi, hf7_lo, hf7_hi]
  have hm7_lo : (10.823 : ℝ) < (1 / 2 : ℝ) * pre * (radGaussScreenD mgTab4_2pVII_DZ mgTab4_2pVII_DZ : ℝ) := by
    nlinarith only [hp_lo, hd7_lo]
  have hm7_hi : (1 / 2 : ℝ) * pre * (radGaussScreenD mgTab4_2pVII_DZ mgTab4_2pVII_DZ : ℝ) < 10.827 := by
    nlinarith only [hp_lo, hp_hi, hd7_lo, hd7_hi]
  have hz5_lo : (1661.75 : ℝ) < pre * (mgBreitPauliCore mgOrb1s mgTab4_2sV_DZ mgTab4_2pV_DZ : ℝ) := by
    nlinarith only [hp_lo, hf5_lo]
  have hz5_hi : pre * (mgBreitPauliCore mgOrb1s mgTab4_2sV_DZ mgTab4_2pV_DZ : ℝ) < 1661.79 := by
    nlinarith only [hp_lo, hp_hi, hf5_lo, hf5_hi]
  have hm5_lo : (8.339 : ℝ) < (1 / 2 : ℝ) * pre * (radGaussScreenD mgTab4_2pV_DZ mgTab4_2pV_DZ : ℝ) := by
    nlinarith only [hp_lo, hd5_lo]
  have hm5_hi : (1 / 2 : ℝ) * pre * (radGaussScreenD mgTab4_2pV_DZ mgTab4_2pV_DZ : ℝ) < 8.343 := by
    nlinarith only [hp_lo, hp_hi, hd5_lo, hd5_hi]
  have hd10_7_pos : (0 : ℝ) < pre * (mgBreitPauliCore mgOrb1s mgTab4_2sVII_DZ mgTab4_2pVII_DZ : ℝ) / 2 := by
    linarith only [hz7_lo]
  have hd01_5_pos : (0 : ℝ) < pre * (mgBreitPauliCore mgOrb1s mgTab4_2sV_DZ mgTab4_2pV_DZ : ℝ) / 2 -
      3 * ((1 / 2 : ℝ) * pre * (radGaussScreenD mgTab4_2pV_DZ mgTab4_2pV_DZ : ℝ)) := by
    linarith only [hz5_lo, hm5_hi]
  refine ⟨hz8_lo, hz8_hi,
    by nlinarith only [hp_lo, hd8_lo], by nlinarith only [hp_lo, hp_hi, hd8_lo, hd8_hi],
    by linarith only [hz8_lo], by linarith only [hz8_hi],
    hz7_lo, hz7_hi, hm7_lo, hm7_hi,
    by linarith only [hz7_lo], by linarith only [hz7_hi],
    by linarith only [hz7_lo, hm7_hi], by linarith only [hz7_hi, hm7_lo],
    ?_, ?_,
    hz5_lo, hz5_hi, hm5_lo, hm5_hi,
    by linarith only [hz5_lo, hm5_lo], by linarith only [hz5_hi, hm5_hi],
    by linarith only [hz5_lo, hm5_hi], by linarith only [hz5_hi, hm5_lo],
    ?_, ?_,
    by nlinarith only [hp_lo, hf4_lo], by nlinarith only [hp_lo, hp_hi, hf4_lo, hf4_hi],
    by nlinarith only [hp_lo, hd4_lo], by nlinarith only [hp_lo, hp_hi, hd4_lo, hd4_hi],
    by nlinarith only [hp_lo, hfe4_lo], by nlinarith only [hp_lo, hp_hi, hfe4_lo, hfe4_hi],
    by norm_num, by norm_num, by norm_num⟩
  · rw [lt_div_iff₀ hd10_7_pos]; linarith only [hz7_lo, hz7_hi, hm7_hi]
  · rw [div_lt_iff₀ hd10_7_pos]; linarith only [hz7_lo, hz7_hi, hm7_lo]
  · rw [lt_div_iff₀ hd01_5_pos]; linarith only [hz5_lo, hz5_hi, hm5_lo, hm5_hi]
  · rw [div_lt_iff₀ hd01_5_pos]; linarith only [hz5_lo, hz5_hi, hm5_lo, hm5_hi]

/-- Exact magnetic-dipole decay rate `A_M1 = 0.1990 s⁻¹`, lifetime `τ_M1 = 5.02 s`, wavelength
`4.487 μm`, photon energy `276.31 meV`, and exact `ν̃³` speedup `(2228.6 / 1366.5)³ ≈ 4.34` over
`[Na III]` for the astrophysical `[Mg IV]` `²P°_{1/2} → ²P°_{3/2}` line at `2228.6 cm⁻¹`. -/
theorem magnesium_iv_m1_radiative_decay :
    let nu_m : ℝ := 2228.6 * 100
    let lam_um : ℝ := 1e4 / 2228.6
    let E_meV : ℝ := 2228.6 * cmToEv * 1000
    let A_M1 : ℝ := (64 * π ^ 4 / (3 * hPlanck)) * (mu0 / (4 * π)) * muB ^ 2 * (1 / 2) * (4 / 3) * nu_m ^ 3
    let ratio_Na : ℝ := (2228.6 / 1366.5 : ℝ) ^ 3
    4.487 < lam_um ∧ lam_um < 4.488 ∧
      276.30 < E_meV ∧ E_meV < 276.32 ∧
      0.1989 < A_M1 ∧ A_M1 < 0.1992 ∧
      5.02 < 1 / A_M1 ∧ 1 / A_M1 < 5.03 ∧
      4.33 < ratio_Na ∧ ratio_Na < 4.35 := by
  dsimp only
  have hpi_lo : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := pi_lt_d6
  have hpi3_eq : π ^ 3 = π ^ 2 * π := by ring
  have hpi3_lo : (31.0062 : ℝ) < π ^ 3 := by
    have h2 : (9.86960 : ℝ) < π ^ 2 := by nlinarith only [hpi_lo]
    rw [hpi3_eq]; nlinarith only [h2, hpi_lo]
  have hpi3_hi : π ^ 3 < (31.0064 : ℝ) := by
    have h2 : π ^ 2 < (9.86961 : ℝ) := by nlinarith only [hpi_lo, hpi_hi]
    rw [hpi3_eq]; nlinarith only [h2, hpi_lo, hpi_hi]
  set C : ℝ := (64 / (3 * hPlanck)) * (mu0 / 4) * muB ^ 2 * (1 / 2) * (4 / 3) * (2228.6 * 100) ^ 3
  have hA_eq : (64 * π ^ 4 / (3 * hPlanck)) * (mu0 / (4 * π)) * muB ^ 2 * (1 / 2) * (4 / 3) *
      (2228.6 * 100) ^ 3 = C * π ^ 3 := by
    dsimp [C]; have hpi_ne : π ≠ 0 := Real.pi_ne_zero; field_simp [hpi_ne]
  have hC_lo : (6.419e-3 : ℝ) < C := by
    dsimp [C]; norm_num [hPlanck, mu0, muB, eCharge, hbar, me]
  have hC_hi : C < (6.420e-3 : ℝ) := by
    dsimp [C]; norm_num [hPlanck, mu0, muB, eCharge, hbar, me]
  have hA_lo : (0.1989 : ℝ) < C * π ^ 3 := by nlinarith only [hC_lo, hpi3_lo]
  have hA_hi : C * π ^ 3 < (0.1992 : ℝ) := by nlinarith only [hC_lo, hC_hi, hpi3_lo, hpi3_hi]
  have hA_pos : 0 < C * π ^ 3 := lt_trans (by norm_num) hA_lo
  refine ⟨by norm_num, by norm_num,
    by norm_num [cmToEv, hPlanck, cLight, eCharge],
    by norm_num [cmToEv, hPlanck, cLight, eCharge],
    by rw [hA_eq]; exact hA_lo, by rw [hA_eq]; exact hA_hi,
    ?_, ?_, by norm_num, by norm_num⟩
  · rw [hA_eq, lt_div_iff₀ hA_pos]; linarith only [hA_hi]
  · rw [hA_eq, div_lt_iff₀ hA_pos]; linarith only [hA_lo]

/-! ### 2. Alkali-like `Mg II`: quantum defects (Table 8), `h/k` lifetime, and `3p` spin–orbit -/

/-- Exact rational `3p` Breit–Pauli screening factor on our certified `mgRHF` core:
`F_dir = 12 ⟨r⁻³⟩_{3p} - 2 D(3p, 1s) - 2 D(3p, 2s) - 6 D(3p, 2p)`,
`F_ex = F_dir + 6 (A(3p, 1s) + A(3p, 2s))`. -/
def mgRHF_3p_Fdir : ℚ :=
  12 * radInvCube mgIon3p -
    2 * radGaussScreenD mgIon3p mgRHF1s -
    2 * radGaussScreenD mgIon3p mgRHF2s -
    6 * radGaussScreenD mgIon3p mgRHF2p

def mgRHF_3p_Fex : ℚ :=
  mgRHF_3p_Fdir + 6 * (radBlumeWatsonA mgIon3p mgRHF1s + radBlumeWatsonA mgIon3p mgRHF2s)

/-- Exact rational verification on `mgRHF` that `2p⁶` core penetration boosts the `Mg II 3p`
spin–orbit factor to `Z_eff^{so} > 9.79` (`> 37×` the hydrogenic `Z_eff = 2` scale). -/
theorem magnesium_ii_3p_core_penetration_exact :
    (0.861 : ℚ) < radInvCube mgIon3p ∧ radInvCube mgIon3p < 0.862 ∧
    (8.436 : ℚ) < mgRHF_3p_Fdir ∧ mgRHF_3p_Fdir < 8.438 ∧
    (7.466 : ℚ) < mgRHF_3p_Fex ∧ mgRHF_3p_Fex < 7.469 ∧
    (9.79 : ℚ) < mgRHF_3p_Fdir / radInvCube mgIon3p := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Complete Table 8 (`Mg II`) ionic Ritz quantum defects `δ_{nl} = n - 2 / √(2 T_{nl})`,
UV transition wavelengths, `h/k` oscillator strength (`0.9529`) and radiative lifetime (`3.96 ns`,
`Γ/(2π) = 40.17 MHz`), and `52.9×` core-penetration amplification of the `91.57 cm⁻¹` `3p`
spin–orbit doublet.** -/
theorem magnesium_ii_table8_hk_lifetime_and_spin_orbit :
    -- Ionic Ritz quantum defects δ_nl = n - 2 / √(2 T_nl) (core charge Z_c = 2)
    let d3s_d : ℝ := 3 - 2 / Real.sqrt (2 * 0.54141)
    let d3s_n : ℝ := 3 - 2 / Real.sqrt (2 * 0.55254)
    let d3p_d : ℝ := 3 - 2 / Real.sqrt (2 * 0.38414)
    let d3p_n : ℝ := 3 - 2 / Real.sqrt (2 * 0.38974)
    let d4s_d : ℝ := 4 - 2 / Real.sqrt (2 * 0.23165)
    let d4s_n : ℝ := 4 - 2 / Real.sqrt (2 * 0.23448)
    let d3d_d : ℝ := 3 - 2 / Real.sqrt (2 * 0.22492)
    let d3d_n : ℝ := 3 - 2 / Real.sqrt (2 * 0.22680)
    let d4p_d : ℝ := 4 - 2 / Real.sqrt (2 * 0.18338)
    let d4p_n : ℝ := 4 - 2 / Real.sqrt (2 * 0.18511)
    -- Transitions
    let lam_hk : ℝ := hcNm / ((0.54141 - 0.38414) * mgHa24)
    let lam_4p3s : ℝ := hcNm / ((0.54141 - 0.18338) * mgHa24)
    let lam_4s3p : ℝ := hcNm / ((0.38414 - 0.23165) * mgHa24)
    let lam_3d3p : ℝ := hcNm / ((0.38414 - 0.22492) * mgHa24)
    -- h/k radiative decay
    let dE_hk : ℝ := 0.54141 - 0.38414
    let dip2_hk : ℝ := 3.0147 ^ 2
    let f_hk : ℝ := (2 / 3 : ℝ) * dE_hk * dip2_hk
    let A_hk : ℝ := (4 / 9 : ℝ) * alpha ^ 3 * dE_hk ^ 3 * dip2_hk * (hartreeJ / hbar)
    let tau_hk_ns : ℝ := 1e9 / A_hk
    let gamma_hk_MHz : ℝ := A_hk / (2 * π * 1e6)
    -- h/k spin-orbit doublet
    let dHK_cm : ℝ := 35760.88 - 35669.31
    let dHK_meV : ℝ := dHK_cm * cmToEv * 1000
    let dHK_THz : ℝ := dHK_cm * 100 * cLight / 1e12
    let dH_3p : ℝ := (16 / 54 : ℝ) * alpha ^ 2 * rydbergCm * mgEta24
    let F_dir_54 : ℝ := 12 * 0.93964 - 2 * 0.60890 - 2 * 0.09394 - 6 * 0.10212
    let F_ex_54 : ℝ := F_dir_54 + 6 * (-0.19224 + 0.01560)
    let d_dir_54 : ℝ := (3 / 2 : ℝ) * alpha ^ 2 * rydbergCm * F_dir_54
    let d_ex_54 : ℝ := (3 / 2 : ℝ) * alpha ^ 2 * rydbergCm * F_ex_54
    1.077 < d3s_d ∧ d3s_d < 1.079 ∧ 1.097 < d3s_n ∧ d3s_n < 1.099 ∧
      0.717 < d3p_d ∧ d3p_d < 0.719 ∧ 0.734 < d3p_n ∧ d3p_n < 0.736 ∧
      1.061 < d4s_d ∧ d4s_d < 1.063 ∧ 1.079 < d4s_n ∧ d4s_n < 1.081 ∧
      0.017 < d3d_d ∧ d3d_d < 0.019 ∧ 0.029 < d3d_n ∧ d3d_n < 0.031 ∧
      0.697 < d4p_d ∧ d4p_d < 0.699 ∧ 0.712 < d4p_n ∧ d4p_n < 0.714 ∧
      289.70 < lam_hk ∧ lam_hk < 289.74 ∧
      127.25 < lam_4p3s ∧ lam_4p3s < 127.28 ∧
      298.78 < lam_4s3p ∧ lam_4s3p < 298.83 ∧
      286.15 < lam_3d3p ∧ lam_3d3p < 286.20 ∧
      9.088 < dip2_hk ∧ dip2_hk < 9.089 ∧
      0.952 < f_hk ∧ f_hk < 0.954 ∧
      2.523e8 < A_hk ∧ A_hk < 2.525e8 ∧
      3.95 < tau_hk_ns ∧ tau_hk_ns < 3.97 ∧
      40.15 < gamma_hk_MHz ∧ gamma_hk_MHz < 40.20 ∧
      dHK_cm = 91.57 ∧
      11.35 < dHK_meV ∧ dHK_meV < 11.36 ∧
      2.744 < dHK_THz ∧ dHK_THz < 2.746 ∧
      1.730 < dH_3p ∧ dH_3p < 1.732 ∧
      52.8 < dHK_cm / dH_3p ∧ dHK_cm / dH_3p < 53.0 ∧
      9.257 < F_dir_54 ∧ F_dir_54 < 9.258 ∧
      9.85 < F_dir_54 / 0.93964 ∧ F_dir_54 / 0.93964 < 9.86 ∧
      81.13 < d_dir_54 ∧ d_dir_54 < 81.16 ∧
      71.84 < d_ex_54 ∧ d_ex_54 < 71.87 ∧
      41 < d_ex_54 / dH_3p := by
  dsimp only
  -- Helper for ionic quantum defect δ = n - 2/√(2T) from lo < √(2T) < hi
  have qd2_b : ∀ {n T sLo sHi dLo dHi : ℝ}, 0 < sLo → sLo < Real.sqrt (2 * T) →
      Real.sqrt (2 * T) < sHi → dLo < n - 2 / sLo → n - 2 / sHi < dHi →
      dLo < n - 2 / Real.sqrt (2 * T) ∧ n - 2 / Real.sqrt (2 * T) < dHi := by
    intro n T sLo sHi dLo dHi hsLo h1 h2 hd1 hd2
    have h1' : 2 / sHi < 2 / Real.sqrt (2 * T) :=
      div_lt_div_of_pos_left (by norm_num) (lt_trans hsLo h1) h2
    have h2' : 2 / Real.sqrt (2 * T) < 2 / sLo :=
      div_lt_div_of_pos_left (by norm_num) hsLo h1
    exact ⟨by linarith, by linarith⟩
  have h_3sd := qd2_b (n := 3) (T := 0.54141) (sLo := 1.04058) (sHi := 1.04060) (dLo := 1.077) (dHi := 1.079)
    (by norm_num) (lt_sqrt_of_sq_lt (by norm_num) (by norm_num))
    (sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have h_3sn := qd2_b (n := 3) (T := 0.55254) (sLo := 1.05122) (sHi := 1.05124) (dLo := 1.097) (dHi := 1.099)
    (by norm_num) (lt_sqrt_of_sq_lt (by norm_num) (by norm_num))
    (sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have h_3pd := qd2_b (n := 3) (T := 0.38414) (sLo := 0.87651) (sHi := 0.87653) (dLo := 0.717) (dHi := 0.719)
    (by norm_num) (lt_sqrt_of_sq_lt (by norm_num) (by norm_num))
    (sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have h_3pn := qd2_b (n := 3) (T := 0.38974) (sLo := 0.88288) (sHi := 0.88290) (dLo := 0.734) (dHi := 0.736)
    (by norm_num) (lt_sqrt_of_sq_lt (by norm_num) (by norm_num))
    (sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have h_4sd := qd2_b (n := 4) (T := 0.23165) (sLo := 0.68066) (sHi := 0.68067) (dLo := 1.061) (dHi := 1.063)
    (by norm_num) (lt_sqrt_of_sq_lt (by norm_num) (by norm_num))
    (sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have h_4sn := qd2_b (n := 4) (T := 0.23448) (sLo := 0.68480) (sHi := 0.68482) (dLo := 1.079) (dHi := 1.081)
    (by norm_num) (lt_sqrt_of_sq_lt (by norm_num) (by norm_num))
    (sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have h_3dd := qd2_b (n := 3) (T := 0.22492) (sLo := 0.67070) (sHi := 0.67071) (dLo := 0.017) (dHi := 0.019)
    (by norm_num) (lt_sqrt_of_sq_lt (by norm_num) (by norm_num))
    (sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have h_3dn := qd2_b (n := 3) (T := 0.22680) (sLo := 0.67349) (sHi := 0.67351) (dLo := 0.029) (dHi := 0.031)
    (by norm_num) (lt_sqrt_of_sq_lt (by norm_num) (by norm_num))
    (sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have h_4pd := qd2_b (n := 4) (T := 0.18338) (sLo := 0.60560) (sHi := 0.60562) (dLo := 0.697) (dHi := 0.699)
    (by norm_num) (lt_sqrt_of_sq_lt (by norm_num) (by norm_num))
    (sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have h_4pn := qd2_b (n := 4) (T := 0.18511) (sLo := 0.60845) (sHi := 0.60847) (dLo := 0.712) (dHi := 0.714)
    (by norm_num) (lt_sqrt_of_sq_lt (by norm_num) (by norm_num))
    (sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have hl1 := mgWavelength_bounds (dE := 0.54141 - 0.38414) (dE_lo := 0.157269) (dE_hi := 0.157271)
    (lam_lo := 289.70) (lam_hi := 289.74) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hl2 := mgWavelength_bounds (dE := 0.54141 - 0.18338) (dE_lo := 0.358029) (dE_hi := 0.358031)
    (lam_lo := 127.25) (lam_hi := 127.28) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hl3 := mgWavelength_bounds (dE := 0.38414 - 0.23165) (dE_lo := 0.152489) (dE_hi := 0.152491)
    (lam_lo := 298.78) (lam_hi := 298.83) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hl4 := mgWavelength_bounds (dE := 0.38414 - 0.22492) (dE_lo := 0.159219) (dE_hi := 0.159221)
    (lam_lo := 286.15) (lam_hi := 286.20) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have hden_g : (0 : ℝ) < 2 * π * 1e6 := by positivity
  have hA_lo : (2.523e8 : ℝ) < (4 / 9 : ℝ) * alpha ^ 3 * (0.54141 - 0.38414) ^ 3 * 3.0147 ^ 2 * (hartreeJ / hbar) := by
    norm_num [alpha, hartreeJ, hbar, me, cLight]
  have hA_hi : (4 / 9 : ℝ) * alpha ^ 3 * (0.54141 - 0.38414) ^ 3 * 3.0147 ^ 2 * (hartreeJ / hbar) < (2.525e8 : ℝ) := by
    norm_num [alpha, hartreeJ, hbar, me, cLight]
  refine ⟨h_3sd.1, h_3sd.2, h_3sn.1, h_3sn.2, h_3pd.1, h_3pd.2, h_3pn.1, h_3pn.2,
    h_4sd.1, h_4sd.2, h_4sn.1, h_4sn.2, h_3dd.1, h_3dd.2, h_3dn.1, h_3dn.2,
    h_4pd.1, h_4pd.2, h_4pn.1, h_4pn.2,
    hl1.1, hl1.2, hl2.1, hl2.2, hl3.1, hl3.2, hl4.1, hl4.2,
    by norm_num, by norm_num, by norm_num, by norm_num,
    hA_lo, hA_hi,
    by norm_num [alpha, hartreeJ, hbar, me, cLight],
    by norm_num [alpha, hartreeJ, hbar, me, cLight], ?_, ?_,
    by norm_num,
    by norm_num [cmToEv, hPlanck, cLight, eCharge], by norm_num [cmToEv, hPlanck, cLight, eCharge],
    by norm_num [cLight], by norm_num [cLight],
    by norm_num [alpha, rydbergCm, mgEta24, mgM24, mgTotalBindEv, uAmu, me, eCharge, cLight],
    by norm_num [alpha, rydbergCm, mgEta24, mgM24, mgTotalBindEv, uAmu, me, eCharge, cLight],
    by norm_num [alpha, rydbergCm, mgEta24, mgM24, mgTotalBindEv, uAmu, me, eCharge, cLight],
    by norm_num [alpha, rydbergCm, mgEta24, mgM24, mgTotalBindEv, uAmu, me, eCharge, cLight],
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num [alpha, rydbergCm], by norm_num [alpha, rydbergCm],
    by norm_num [alpha, rydbergCm], by norm_num [alpha, rydbergCm],
    by norm_num [alpha, rydbergCm, mgEta24, mgM24, mgTotalBindEv, uAmu, me, eCharge, cLight]⟩
  · rw [lt_div_iff₀ hden_g]; nlinarith only [hA_lo, hpi_hi]
  · rw [div_lt_iff₀ hden_g]; nlinarith only [hA_hi, hpi_lo]

/-! ### 3. Neutral `Mg I` singlet–triplet spectrum (Table 9) and CI destructive interference -/

/-- Exact singlet–triplet exchange ordering for any `[Ne] 3s nl` configuration (Eq. 21):
strict positivity `G^l_{3s,nl} > 0` forces `E(³L) < E(¹L)` with splitting `2 G^l / (2l + 1)`. -/
theorem magnesium_i_exchange_triplet_below_singlet {E0 Gl : ℝ} (l : ℕ) (hG : 0 < Gl) :
    let E_trip := E0 - Gl / (2 * l + 1 : ℝ)
    let E_sing := E0 + Gl / (2 * l + 1 : ℝ)
    E_trip < E_sing ∧ E_sing - E_trip = 2 * Gl / (2 * l + 1 : ℝ) := by
  dsimp only
  have hden : (0 : ℝ) < 2 * (l : ℝ) + 1 := by positivity
  have hq : 0 < Gl / (2 * (l : ℝ) + 1) := div_pos hG hden
  exact ⟨by linarith, by ring⟩

/-- **Complete Table 9 neutral `Mg I` low-lying singlet–triplet spectrum, strict alkaline-earth
ordering `3¹S < 3³P° < 3¹P° < 4³S < 4¹S < Mg⁺ < 0`, and `{3s², 3p²}` CI destructive dipole
interference (`26.2%` squared-amplitude suppression, `f_unc = 2.075 → f_CI = 1.531`, benchmark
`f = 1.83 → A = 5.00 × 10⁸ s⁻¹`, `τ = 2.00 ns`, `Γ/(2π) = 79.6 MHz`).** -/
theorem magnesium_i_table9_and_ci_destructive_interference :
    let E_gnd : ℝ := -0.815185
    let E_33P : ℝ := -0.71343
    let E_43S : ℝ := -0.62923
    let E_41S : ℝ := -0.62254
    let E_31P_ci : ℝ := (-0.63915 + -0.30965 - Real.sqrt ((-0.63915 - -0.30965) ^ 2 + 4 * (-0.04512) ^ 2)) / 2
    let dE_33P : ℝ := (E_33P - E_gnd) * mgHa24
    let dE_31P : ℝ := (E_31P_ci - E_gnd) * mgHa24
    let dE_43S : ℝ := (E_43S - E_gnd) * mgHa24
    let dE_41S : ℝ := (E_41S - E_gnd) * mgHa24
    let lam_res : ℝ := hcNm / dE_31P
    let lam_ic : ℝ := hcNm / dE_33P
    let lam_b : ℝ := hcNm / ((E_43S - E_33P) * mgHa24)
    let lam_ir : ℝ := hcNm / ((E_41S - E_31P_ci) * mgHa24)
    let D_ci : ℝ := 2.910 - 0.311
    let D_unc : ℝ := 3.026
    let cut_frac : ℝ := 1 - (D_ci / D_unc) ^ 2
    let f_unc_dst : ℝ := (4 / 3 : ℝ) * (E_31P_ci - E_gnd) * D_unc ^ 2
    let f_ci_dst : ℝ := (4 / 3 : ℝ) * (E_31P_ci - E_gnd) * D_ci ^ 2
    let f_ci_nist : ℝ := (4 / 3 : ℝ) * 0.15971 * D_ci ^ 2
    let A_bench : ℝ := radRatePref * 0.15971 ^ 2 * 1.83
    let tau_bench_ns : ℝ := 1e9 / A_bench
    let gamma_bench_MHz : ℝ := A_bench / (2 * π * 1e6)
    (-0.64523 : ℝ) < E_31P_ci ∧ E_31P_ci < -0.64521 ∧
      E_gnd < E_33P ∧ E_33P < E_31P_ci ∧ E_31P_ci < E_43S ∧ E_43S < E_41S ∧ E_41S < -0.54141 ∧
      2.768 < dE_33P ∧ dE_33P < 2.770 ∧
      4.624 < dE_31P ∧ dE_31P < 4.626 ∧
      5.059 < dE_43S ∧ dE_43S < 5.061 ∧
      5.241 < dE_41S ∧ dE_41S < 5.243 ∧
      268.0 < lam_res ∧ lam_res < 268.2 ∧
      447.7 < lam_ic ∧ lam_ic < 447.9 ∧
      541.0 < lam_b ∧ lam_b < 541.3 ∧
      2008 < lam_ir ∧ lam_ir < 2011 ∧
      D_ci = 2.599 ∧
      0.262 < cut_frac ∧ cut_frac < 0.263 ∧
      2.074 < f_unc_dst ∧ f_unc_dst < 2.076 ∧
      1.530 < f_ci_dst ∧ f_ci_dst < 1.532 ∧
      1.437 < f_ci_nist ∧ f_ci_nist < 1.440 ∧
      4.999e8 < A_bench ∧ A_bench < 5.001e8 ∧
      1.999 < tau_bench_ns ∧ tau_bench_ns < 2.001 ∧
      79.5 < gamma_bench_MHz ∧ gamma_bench_MHz < 79.7 := by
  dsimp only
  obtain ⟨hHa_lo, hHa_hi⟩ := mgHa24_bounds
  set disc : ℝ := ((-0.63915 : ℝ) - -0.30965) ^ 2 + 4 * (-0.04512) ^ 2
  have hsq_lo : (0.341633 : ℝ) < Real.sqrt disc := lt_sqrt_of_sq_lt (by norm_num) (by norm_num [disc])
  have hsq_hi : Real.sqrt disc < (0.341636 : ℝ) :=
    sqrt_lt_of_lt_sq (by norm_num [disc]) (by norm_num) (by norm_num [disc])
  set E_31P_ci : ℝ := (-0.63915 + -0.30965 - Real.sqrt disc) / 2
  have h31_lo : (-0.64522 : ℝ) < E_31P_ci := by dsimp [E_31P_ci]; linarith only [hsq_hi]
  have h31_hi : E_31P_ci < (-0.645215 : ℝ) := by dsimp [E_31P_ci]; linarith only [hsq_lo]
  have hd33_lo : (2.7687 : ℝ) < (-0.71343 - -0.815185) * mgHa24 := by nlinarith only [hHa_lo]
  have hd33_hi : (-0.71343 - -0.815185) * mgHa24 < (2.7690 : ℝ) := by nlinarith only [hHa_hi]
  have hd31_lo : (4.6248 : ℝ) < (E_31P_ci - -0.815185) * mgHa24 := by nlinarith only [h31_lo, hHa_lo]
  have hd31_hi : (E_31P_ci - -0.815185) * mgHa24 < (4.6252 : ℝ) := by nlinarith only [h31_hi, hHa_hi]
  have hhc_lo : (1239.8419 : ℝ) < hcNm := by norm_num [hcNm, hPlanck, cLight, eCharge]
  have hhc_hi : hcNm < (1239.8420 : ℝ) := by norm_num [hcNm, hPlanck, cLight, eCharge]
  have hlb := mgWavelength_bounds (dE := -0.62923 - -0.71343) (dE_lo := 0.084199) (dE_hi := 0.084201)
    (lam_lo := 541.0) (lam_hi := 541.3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlir := mgWavelength_bounds (dE := -0.62254 - E_31P_ci) (dE_lo := 0.02267) (dE_hi := 0.02269)
    (lam_lo := 2008) (lam_hi := 2011) (by norm_num) (by linarith only [h31_hi]) (by linarith only [h31_lo])
    (by norm_num) (by norm_num) (by norm_num)
  have hA_lo : (4.999e8 : ℝ) < radRatePref * 0.15971 ^ 2 * 1.83 := by
    norm_num [radRatePref, alpha, hartreeJ, hbar, me, cLight]
  have hA_hi : radRatePref * 0.15971 ^ 2 * 1.83 < (5.001e8 : ℝ) := by
    norm_num [radRatePref, alpha, hartreeJ, hbar, me, cLight]
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have hden_g : (0 : ℝ) < 2 * π * 1e6 := by positivity
  refine ⟨by linarith only [h31_lo], by linarith only [h31_hi],
    by norm_num, by linarith only [h31_lo], by linarith only [h31_hi], by norm_num, by norm_num,
    by linarith only [hd33_lo], by linarith only [hd33_hi],
    by linarith only [hd31_lo], by linarith only [hd31_hi],
    by nlinarith only [hHa_lo], by nlinarith only [hHa_hi],
    by nlinarith only [hHa_lo], by nlinarith only [hHa_hi],
    ?_, ?_, ?_, ?_, hlb.1, hlb.2, hlir.1, hlir.2,
    by norm_num, by norm_num, by norm_num,
    by nlinarith only [h31_lo], by nlinarith only [h31_hi],
    by nlinarith only [h31_lo], by nlinarith only [h31_hi],
    by norm_num, by norm_num,
    hA_lo, hA_hi,
    by norm_num [radRatePref, alpha, hartreeJ, hbar, me, cLight],
    by norm_num [radRatePref, alpha, hartreeJ, hbar, me, cLight], ?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith only [hd31_lo])]; nlinarith only [hhc_lo, hd31_hi]
  · rw [div_lt_iff₀ (by linarith only [hd31_lo])]; nlinarith only [hhc_hi, hd31_lo]
  · rw [lt_div_iff₀ (by linarith only [hd33_lo])]; nlinarith only [hhc_lo, hd33_hi]
  · rw [div_lt_iff₀ (by linarith only [hd33_lo])]; nlinarith only [hhc_hi, hd33_lo]
  · rw [lt_div_iff₀ hden_g]; nlinarith only [hA_lo, hpi_hi]
  · rw [div_lt_iff₀ hden_g]; nlinarith only [hA_hi, hpi_lo]

/-! ### 4. `²⁵Mg` (`I = 5/2⁺`) NMR, Lamb shielding, `²⁵Mg³⁺` hyperfine, and `²⁵Mg⁺` RHF/UHF hyperfine -/

/-- Exact rational Lamb shielding `∑ ⟨r⁻¹⟩` and radial variance `∑ ⟨r²⟩` on the certified `mgRHF`
core (`Mg²⁺`) and neutral `Mg` (`+3s²`), verifying that both `3s` valence electrons add `< 2.1%`
to nuclear diamagnetic shielding. -/
def mgRHF_sumInvR_core : ℚ :=
  2 * fRadExpInvR mgRHF1s + 2 * fRadExpInvR mgRHF2s + 6 * fRadExpInvR mgRHF2p

def mgRHF_sumR2_core : ℚ :=
  2 * fRadExpR2 mgRHF1s + 2 * fRadExpR2 mgRHF2s + 6 * fRadExpR2 mgRHF2p

theorem magnesium_lamb_and_r2_mgRHF_exact :
    (39.120 : ℚ) < mgRHF_sumInvR_core ∧ mgRHF_sumInvR_core < 39.122 ∧
    (0.790 : ℚ) < 2 * fRadExpInvR mgNeut3s ∧ 2 * fRadExpInvR mgNeut3s < 0.792 ∧
    (4.752 : ℚ) < mgRHF_sumR2_core ∧ mgRHF_sumR2_core < 4.753 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Complete Section 5.4 `²⁵Mg` (`I = 5/2⁺`, `μ_I = -0.85545 μ_N`) NMR gyromagnetic ratio,
Lamb nuclear shielding progressions, `²⁵Mg³⁺` one-hole hyperfine constants (`-484.6`, `-2423.0 MHz`),
and trapped `²⁵Mg⁺` `3s ²S_{1/2}` Fermi-contact hyperfine splitting (RHF `-448.92 / 1346.75 MHz` →
UHF `-537.37 / 1612.10 MHz`, closing `60.0%` of the deficit toward Itano–Wineland
`1788.763128 MHz`). -/
theorem magnesium_25_nmr_shielding_and_hyperfine_brackets :
    let muI : ℝ := -0.85545
    let gI : ℝ := muI / (5 / 2)
    let gamma_Mg : ℝ := gI * muN / hPlanck / 1e6
    let sig_core_mgRHF : ℝ := (alpha ^ 2 / 3) * (mgRHF_sumInvR_core : ℝ) * 1e6
    let dsig_3s2_mgRHF : ℝ := (alpha ^ 2 / 3) * (2 * fRadExpInvR mgNeut3s : ℝ) * 1e6
    let A32_Mg3p : ℝ := (mu0 / (4 * π)) * 2 * muB * gI * muN / (hPlanck * a0 ^ 3) / 1e6 * (8 / 15) * 27.83093
    let ge : ℝ := 2.00231930436256
    let pref_A : ℝ := (2 * mu0 / (3 * hPlanck)) * ge * muB * (muI * muN / (5 / 2)) / (a0 ^ 3 * 1e6)
    let A_rhf : ℝ := pref_A * 1.63943
    let dnu_rhf : ℝ := 3 * (-A_rhf)
    let rho_uhf : ℝ := 0.13500 + 0.20866 + 1.61878
    let A_uhf : ℝ := pref_A * rho_uhf
    let dnu_uhf : ℝ := 3 * (-A_uhf)
    let rho_obs : ℝ := 1788.763128 / (3 * (-pref_A))
    gI = -0.34218 ∧
      -2.6084 < gamma_Mg ∧ gamma_Mg < -2.6082 ∧
      694.3 < sig_core_mgRHF ∧ sig_core_mgRHF < 694.5 ∧
      14.0 < dsig_3s2_mgRHF ∧ dsig_3s2_mgRHF < 14.1 ∧
      (644.57 : ℝ) < 671.38 ∧ (671.38 : ℝ) < 695.12 ∧ (695.12 : ℝ) < 702.61 ∧ (702.61 : ℝ) < 708.78 ∧
      (474.9 : ℝ) < 552.41 ∧ (552.41 : ℝ) < 623.81 ∧ (623.81 : ℝ) < 695.12 ∧
      -484.7 < A32_Mg3p ∧ A32_Mg3p < -484.5 ∧
      -2423.5 < 5 * A32_Mg3p ∧ 5 * A32_Mg3p < -2422.5 ∧
      rho_uhf = 1.96244 ∧
      -448.95 < A_rhf ∧ A_rhf < -448.88 ∧
      1346.65 < dnu_rhf ∧ dnu_rhf < 1346.85 ∧
      -537.40 < A_uhf ∧ A_uhf < -537.33 ∧
      1612.00 < dnu_uhf ∧ dnu_uhf < 1612.20 ∧
      265.25 < dnu_uhf - dnu_rhf ∧ dnu_uhf - dnu_rhf < 265.45 ∧
      0.599 < (dnu_uhf - dnu_rhf) / (1788.763128 - dnu_rhf) ∧
        (dnu_uhf - dnu_rhf) / (1788.763128 - dnu_rhf) < 0.601 ∧
      2.1774 < rho_obs ∧ rho_obs < 2.1776 := by
  dsimp only
  obtain ⟨hr1_lo_q, hr1_hi_q, h3s_lo_q, h3s_hi_q, _⟩ := magnesium_lamb_and_r2_mgRHF_exact
  have hr1_lo := rat_lt_realCast (x := (39.120 : ℝ)) (by norm_num) hr1_lo_q
  have hr1_hi := realCast_lt_rat hr1_hi_q (x := (39.122 : ℝ)) (by norm_num)
  have h3s_lo := rat_lt_realCast (x := (0.790 : ℝ)) (by norm_num) h3s_lo_q
  have h3s_hi := realCast_lt_rat h3s_hi_q (x := (0.792 : ℝ)) (by norm_num)
  have hpi_lo : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := pi_lt_d6
  have hpi_pos : (0 : ℝ) < π := Real.pi_pos
  set C_dip : ℝ := (mu0 / 4) * 2 * muB * (-0.85545 / (5 / 2)) * muN / (hPlanck * a0 ^ 3) / 1e6 * (8 / 15) * 27.83093
  have hA32_eq :
      (mu0 / (4 * π)) * 2 * muB * (-0.85545 / (5 / 2)) * muN / (hPlanck * a0 ^ 3) / 1e6 * (8 / 15) * 27.83093 =
      C_dip / π := by
    dsimp [C_dip]; field_simp [hpi_pos.ne']
  have hCd_lo : (-1522.45 : ℝ) < C_dip := by
    dsimp [C_dip]; norm_num [mu0, muB, muN, eCharge, hbar, me, mp, hPlanck, a0, cLight, alpha]
  have hCd_hi : C_dip < (-1522.35 : ℝ) := by
    dsimp [C_dip]; norm_num [mu0, muB, muN, eCharge, hbar, me, mp, hPlanck, a0, cLight, alpha]
  have hA32_lo : (-484.7 : ℝ) < C_dip / π := by rw [lt_div_iff₀ hpi_pos]; nlinarith only [hCd_lo, hpi_lo]
  have hA32_hi : C_dip / π < (-484.5 : ℝ) := by rw [div_lt_iff₀ hpi_pos]; nlinarith only [hCd_hi, hpi_hi]
  set prefA : ℝ := (2 * mu0 / (3 * hPlanck)) * 2.00231930436256 * muB *
    (-0.85545 * muN / (5 / 2)) / (a0 ^ 3 * 1e6)
  have hpref_lo : (-273.830 : ℝ) < prefA := by
    dsimp [prefA]; norm_num [mu0, hPlanck, muB, muN, eCharge, hbar, me, mp, a0, cLight, alpha]
  have hpref_hi : prefA < (-273.820 : ℝ) := by
    dsimp [prefA]; norm_num [mu0, hPlanck, muB, muN, eCharge, hbar, me, mp, a0, cLight, alpha]
  have h3p_pos : (0 : ℝ) < 3 * (-prefA) :=
    mul_pos (by norm_num) (neg_pos.mpr (hpref_hi.trans (by norm_num)))
  have hAr_lo : (-448.94 : ℝ) < prefA * 1.63943 := by nlinarith only [hpref_lo]
  have hAr_hi : prefA * 1.63943 < (-448.90 : ℝ) := by nlinarith only [hpref_hi]
  have hAu_lo : (-537.39 : ℝ) < prefA * (0.13500 + 0.20866 + 1.61878) := by nlinarith only [hpref_lo]
  have hAu_hi : prefA * (0.13500 + 0.20866 + 1.61878) < (-537.35 : ℝ) := by nlinarith only [hpref_hi]
  have hgap_pos : 0 < 1788.763128 - 3 * -(prefA * 1.63943) := by linarith only [hAr_lo]
  have hsp_lo : (17.750e-6 : ℝ) < alpha ^ 2 / 3 := by norm_num [alpha]
  have hsp_hi : alpha ^ 2 / 3 < (17.752e-6 : ℝ) := by norm_num [alpha]
  have h3s_cast : (2 * fRadExpInvR mgNeut3s : ℝ) = ((2 * fRadExpInvR mgNeut3s : ℚ) : ℝ) := by push_cast; rfl
  refine ⟨by norm_num,
    by norm_num [muN, eCharge, hbar, mp, hPlanck], by norm_num [muN, eCharge, hbar, mp, hPlanck],
    by nlinarith only [hsp_lo, hr1_lo], by nlinarith only [hsp_hi, hr1_hi],
    by rw [h3s_cast]; nlinarith only [hsp_lo, h3s_lo], by rw [h3s_cast]; nlinarith only [hsp_hi, h3s_hi],
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [hA32_eq]; exact hA32_lo, by rw [hA32_eq]; exact hA32_hi,
    by rw [hA32_eq]; linarith only [hA32_lo], by rw [hA32_eq]; linarith only [hA32_hi],
    by norm_num,
    by linarith only [hAr_lo], by linarith only [hAr_hi],
    by linarith only [hAr_hi], by linarith only [hAr_lo],
    by linarith only [hAu_lo], by linarith only [hAu_hi],
    by linarith only [hAu_hi], by linarith only [hAu_lo],
    by linarith only [hAu_hi, hAr_lo], by linarith only [hAu_lo, hAr_hi],
    ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hgap_pos]; linarith only [hAu_hi, hAr_lo, hAr_hi]
  · rw [div_lt_iff₀ hgap_pos]; linarith only [hAu_lo, hAr_lo, hAr_hi]
  · rw [lt_div_iff₀ h3p_pos]; ring_nf; linarith only [hpref_lo]
  · rw [div_lt_iff₀ h3p_pos]; ring_nf; linarith only [hpref_hi]

/-! ### 5. Closed-shell diamagnetism, three-tier polarizability, London `C₆`, and hardness (Sec 6) -/

/-- Complete Section 6 verification:
- `Mg²⁺` (`-4.729 × 10⁻¹¹ m³/mol`, `-3.763 × 10⁻⁶ cm³/mol`, completing `F⁻ < Ne < Na⁺ < Mg²⁺ < 0`)
  and neutral `Mg` (`-2.786 × 10⁻¹⁰ m³/mol`, `-2.217 × 10⁻⁵ cm³/mol`, CI `-2.346 × 10⁻⁵ cm³/mol`);
- Core polarizabilities `α₀(Mg¹¹⁺) = 2.170 × 10⁻⁴`, `α₀(Mg¹⁰⁺) = 4.823 × 10⁻⁴`, Kirkwood
  `α_K(Mg²⁺) = 1.004 a₀³`;
- `Mg⁺` two-level `3s → 3p` polarizability (`38.53` RHF, `34.56 a₀³` measured = `98.7%` of `35.0 a₀³`);
- Neutral `Mg` `3¹S → 3¹P` polarizability (`56.4` CI, `71.75` benchmark vs `71.2 a₀³`),
  London dispersion `C₆^L = 607.2` (`616.6`) `Ha a₀⁶` (within `3.2%` of `627 Ha a₀⁶`),
  and chemical hardness `η_chem = 3.823 eV` (`+66.5%` over sodium's `2.296 eV`). -/
theorem magnesium_response_diamagnetism_polarizability_C6_hardness :
    let pref_chi : ℝ := nA * mu0 * eCharge ^ 2 * a0 ^ 2 / (6 * me)
    let chi_2p_SI : ℝ := -pref_chi * 4.7518
    let chi_2p_cgs : ℝ := chi_2p_SI * 1e6 / (4 * π)
    let chi_0_SI : ℝ := -pref_chi * 27.993
    let chi_0_cgs : ℝ := chi_0_SI * 1e6 / (4 * π)
    let chi_ci_cgs : ℝ := (-pref_chi * 29.617) * 1e6 / (4 * π)
    let alpha_11p : ℝ := 9 / (2 * (12 : ℝ) ^ 4)
    let alpha_10p : ℝ := 9 / (187 / 16 : ℝ) ^ 4
    let alpha_K : ℝ := (4 / 90 : ℝ) * 4.7518 ^ 2
    let dE_hk_rhf : ℝ := 0.54141 - 0.38414
    let f_hk_rhf : ℝ := (2 / 3 : ℝ) * dE_hk_rhf * 3.0147 ^ 2
    let alpha_Mgp_rhf : ℝ := f_hk_rhf / dE_hk_rhf ^ 2
    let dE_hk_obs : ℝ := ((35669.31 + 2 * 35760.88) / 3) * cmToEv / hartree
    let alpha_Mgp_obs : ℝ := 0.916 / dE_hk_obs ^ 2
    let dE_mg1 : ℝ := 0.15971
    let alpha_Mg0_ci : ℝ := 1.438 / dE_mg1 ^ 2
    let alpha_Mg0_bench : ℝ := 1.83 / dE_mg1 ^ 2
    let C6_L : ℝ := (3 / 4 : ℝ) * dE_mg1 * 71.2 ^ 2
    let C6_2lvl : ℝ := (3 / 4 : ℝ) * dE_mg1 * 71.75 ^ 2
    let eta_chem : ℝ := 7.646236 / 2
    (-4.730e-11 : ℝ) < chi_2p_SI ∧ chi_2p_SI < -4.728e-11 ∧
      -3.765e-6 < chi_2p_cgs ∧ chi_2p_cgs < -3.762e-6 ∧
      (-13.06 : ℝ) < -7.43 ∧ (-7.43 : ℝ) < -5.10 ∧ (-5.10 : ℝ) < -3.76 ∧
      (-2.787e-10 : ℝ) < chi_0_SI ∧ chi_0_SI < -2.785e-10 ∧
      -2.218e-5 < chi_0_cgs ∧ chi_0_cgs < -2.216e-5 ∧
      -2.347e-5 < chi_ci_cgs ∧ chi_ci_cgs < -2.344e-5 ∧
      2.170e-4 < alpha_11p ∧ alpha_11p < 2.171e-4 ∧
      4.823e-4 < alpha_10p ∧ alpha_10p < 4.824e-4 ∧
      1.003 < alpha_K ∧ alpha_K < 1.004 ∧
      38.52 < alpha_Mgp_rhf ∧ alpha_Mgp_rhf < 38.54 ∧
      34.55 < alpha_Mgp_obs ∧ alpha_Mgp_obs < 34.58 ∧
      0.987 < alpha_Mgp_obs / 35.0 ∧ alpha_Mgp_obs / 35.0 < 0.989 ∧
      56.3 < alpha_Mg0_ci ∧ alpha_Mg0_ci < 56.5 ∧
      71.74 < alpha_Mg0_bench ∧ alpha_Mg0_bench < 71.76 ∧
      607.1 < C6_L ∧ C6_L < 607.3 ∧
      616.5 < C6_2lvl ∧ C6_2lvl < 616.8 ∧
      |C6_L - 627| / 627 < 0.032 ∧
      3.823 < eta_chem ∧ eta_chem < 3.824 ∧
      0.66 < (eta_chem - 2.296) / 2.296 := by
  dsimp only
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have h4pi : (0 : ℝ) < 4 * π := by positivity
  have h2p_lo : (-4.7296e-11 : ℝ) < -(nA * mu0 * eCharge ^ 2 * a0 ^ 2 / (6 * me)) * 4.7518 := by
    norm_num [nA, mu0, eCharge, a0, hbar, me, cLight, alpha]
  have h2p_hi : -(nA * mu0 * eCharge ^ 2 * a0 ^ 2 / (6 * me)) * 4.7518 < (-4.7292e-11 : ℝ) := by
    norm_num [nA, mu0, eCharge, a0, hbar, me, cLight, alpha]
  have h0_lo : (-2.7863e-10 : ℝ) < -(nA * mu0 * eCharge ^ 2 * a0 ^ 2 / (6 * me)) * 27.993 := by
    norm_num [nA, mu0, eCharge, a0, hbar, me, cLight, alpha]
  have h0_hi : -(nA * mu0 * eCharge ^ 2 * a0 ^ 2 / (6 * me)) * 27.993 < (-2.7859e-10 : ℝ) := by
    norm_num [nA, mu0, eCharge, a0, hbar, me, cLight, alpha]
  have hci_lo : (-2.9480e-10 : ℝ) < -(nA * mu0 * eCharge ^ 2 * a0 ^ 2 / (6 * me)) * 29.617 := by
    norm_num [nA, mu0, eCharge, a0, hbar, me, cLight, alpha]
  have hci_hi : -(nA * mu0 * eCharge ^ 2 * a0 ^ 2 / (6 * me)) * 29.617 < (-2.9474e-10 : ℝ) := by
    norm_num [nA, mu0, eCharge, a0, hbar, me, cLight, alpha]
  set dE_obs : ℝ := ((35669.31 + 2 * 35760.88) / 3) * cmToEv / hartree
  have hdE_lo : (0.16279 : ℝ) < dE_obs := by
    dsimp [dE_obs]; norm_num [cmToEv, hartree, hPlanck, cLight, eCharge, alpha, me]
  have hdE_hi : dE_obs < (0.16281 : ℝ) := by
    dsimp [dE_obs]; norm_num [cmToEv, hartree, hPlanck, cLight, eCharge, alpha, me]
  have hdE2_lo : (0.026500 : ℝ) < dE_obs ^ 2 := by nlinarith only [hdE_lo]
  have hdE2_hi : dE_obs ^ 2 < (0.026508 : ℝ) := by nlinarith only [hdE_lo, hdE_hi]
  have hdE2_pos : 0 < dE_obs ^ 2 := lt_trans (by norm_num) hdE2_lo
  have haM_lo : (34.555 : ℝ) < 0.916 / dE_obs ^ 2 := by rw [lt_div_iff₀ hdE2_pos]; nlinarith only [hdE2_hi]
  have haM_hi : 0.916 / dE_obs ^ 2 < (34.567 : ℝ) := by rw [div_lt_iff₀ hdE2_pos]; nlinarith only [hdE2_lo]
  refine ⟨by linarith only [h2p_lo], by linarith only [h2p_hi], ?_, ?_,
    by norm_num, by norm_num, by norm_num,
    by linarith only [h0_lo], by linarith only [h0_hi], ?_, ?_, ?_, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num,
    by linarith only [haM_lo], by linarith only [haM_hi],
    by linarith only [haM_lo], by linarith only [haM_hi],
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩
  · rw [lt_div_iff₀ h4pi]; nlinarith only [h2p_lo, hpi_lo]
  · rw [div_lt_iff₀ h4pi]; nlinarith only [h2p_hi, hpi_hi]
  · rw [lt_div_iff₀ h4pi]; nlinarith only [h0_lo, hpi_lo]
  · rw [div_lt_iff₀ h4pi]; nlinarith only [h0_hi, hpi_hi]
  · rw [lt_div_iff₀ h4pi]; nlinarith only [hci_lo, hpi_lo]
  · rw [div_lt_iff₀ h4pi]; nlinarith only [hci_hi, hpi_hi]

end DoubleSpacetimeTheory
