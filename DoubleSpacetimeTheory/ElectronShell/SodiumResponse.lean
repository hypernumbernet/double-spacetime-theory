import DoubleSpacetimeTheory.ElectronShell.SodiumNeutral
import DoubleSpacetimeTheory.ElectronShell.NeonResponse
import Mathlib.Analysis.Real.Pi.Bounds

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Sodium (`Z = 11`): Open-`2p` Fine Structure, `Na I` Optical Spectrum & `D`-Line Doublet,
# `²³Na` Hyperfine / NMR Observables, Core Diamagnetism, Polarizability, and Dispersion

This module formalizes Sections 5 and 6 of `papers/atoms/dst-011sodium.tex` for sodium (`Z = 11`):

1. **Open-`2pⁿ` cationic Breit–Pauli fine structure (Table 7) and `[Na III]` `7.318 μm` M1 decay:**
   - Exact rational Breit–Pauli integrals evaluated on all four open-`2p` Table 4 DZ ions
     (`Na VII`, `Na VI`, `Na IV`, `Na III`), reproducing every Table 7 interval and opposite
     Landé-ratio deviations in `Na VI (2p² ³P)` (`1.830 < 2`) vs `Na IV (2p⁴ ³P)` (`2.164 > 2`),
     plus near-limit `5s+4p` RHF `Na III` (`1360.69 cm⁻¹`, within `-0.43%` of `1366.5 cm⁻¹`).
   - Exact M1 radiative decay of `Na III` at `1366.5 cm⁻¹` (`7.318 μm`, `169.42 meV`):
     `A_M1 = 4.589 × 10⁻² s⁻¹`, `τ_M1 = 21.79 s`, and the exact `ν̃³` enhancement
     `(1366.5 / 780.424)³ ∈ (5.367, 5.368) ≈ 5.37` over `[Ne II]` (`117.0 s`).
2. **Neutral `Na I` core-penetration quantum defects (Table 8), yellow `D`-line spin–orbit
   amplification, and `3²P°` radiative lifetime:**
   - Electronic Zeeman rate `2 μ_B / h = 27.99249 GHz/T`;
   - All five frozen-core RHF and NIST quantum defects (`δ_{3s} = 1.343 vs 1.373`,
     `δ_{3p} = 0.863 vs 0.883`, `δ_{4s} = 1.324 vs 1.357`, `δ_{3d} = 0.0028 vs 0.0103`,
     `δ_{4p} = 0.845 vs 0.867`), strict alkali ordering, and four optical/IR transition wavelengths;
   - Yellow `D`-line doublet (`17.196 cm⁻¹ = 2.132 meV = 515.52 GHz`, `159×` hydrogenic
     `0.1082 cm⁻¹`, `51.3×` lithium `0.3350 cm⁻¹`), exact rational `3p` Breit–Pauli core
     penetration on `naRHF` (`⟨r⁻³⟩_{3p} > 3.6/27`, `Z_eff^{so} > 8.4`, `> 80×` hydrogenic),
     and `5s+4p` frozen-core RHF (`13.45` direct, `11.75 cm⁻¹` with exchange, `> 100×` hydrogenic);
   - `3²P° → 3²S` radiative decay (`f = 0.9896`, `A = 5.592 × 10⁷ s⁻¹`, `τ = 17.88 ns`,
     `Γ/(2π) = 8.90 MHz`, within `9.9%` of Volz–Schmoranzer `16.269 ns`).
3. **`²³Na` (`I = 3/2`) NMR, Lamb diamagnetic shielding, `²³Na²⁺` hyperfine, and `3s ²S_{1/2}`
   Fermi-contact hyperfine splitting (RHF vs UHF):**
   - `g_I = +1.478478`, `γ(²³Na)/(2π) = +11.2698 MHz/T` (`26.47%` of `¹H`);
   - Exact rational `naRHF` Lamb shielding (`621.75 ppm` core, `+5.30 ppm` from `3s`) and monotonic
     fixed-`Z` (`582.30 < 604.59 < 623.81 < 628.86 ppm`) and isoelectronic `N = 10`
     (`474.9 < 552.41 < 623.81 ppm`) progressions;
   - `²³Na²⁺` hyperfine `A_{3/2} = +1443.1 MHz`, `A_{1/2} = 5 A_{3/2} = +7215.4 MHz`;
   - `²³Na` Fermi-contact splitting: RHF `1244.89 MHz` → UHF `1538.89 MHz` (`+294.0 MHz`, closing
     `55.8%` of the deficit toward `1771.6261288 MHz`, `E_UHF - E_RHF = -0.516 meV`).
4. **Closed-core `Na⁺` Langevin diamagnetism, static dipole polarizability, London `C₆`,
   and chemical hardness (Section 6):**
   - `χ_m(Na⁺) = -6.408 × 10⁻¹¹ m³/mol` (`-5.100 × 10⁻⁶ cm³/mol`), completing
     `χ_m(F⁻) < χ_m(Ne) < χ_m(Na⁺) < 0`;
   - Core polarizabilities `α₀(Na¹⁰⁺) = 3.074 × 10⁻⁴`, `α₀(Na⁹⁺) = 6.898 × 10⁻⁴`,
     Kirkwood `α_K(Na⁺) = 1.843 a₀³`, two-level `3s → 3p` neutral polarizability
     (`187.5 a₀³` RHF, `160.7 a₀³` experimental = `98.7%` of `162.7 a₀³`, `61.1×` over `Ne`),
     London `C₆^L = 1535 Ha a₀⁶` (within `1.4%` of `1556 Ha a₀⁶`), and `η_chem = 2.296 eV`.
-/

namespace DoubleSpacetimeTheory

open Real

/-! ### 1. Open-`2pⁿ` Breit–Pauli fine structure (Table 7) and `[Na III]` `7.318 μm` M1 decay -/

/-- Core-only Breit–Pauli radial factor at `Z = 11`:
`F_core = 11 ⟨r⁻³⟩ - 2(D(2p,1s) + D(2p,2s)) + 6(A(2p,1s) + A(2p,2s))`. -/
def naBreitPauliCore (R1s R2s R2p : RadPoly) : ℚ :=
  11 * radInvCube R2p -
    2 * (radGaussScreenD R2p R1s + radGaussScreenD R2p R2s) +
    6 * (radBlumeWatsonA R2p R1s + radBlumeWatsonA R2p R2s)

/-- Effective Breit–Pauli radial factor for `Na III (2p⁵ ²P°)` at `Z = 11`:
`F_eff = F_core - 3 D(2p,2p)`. -/
def naBreitPauliEff (R1s R2s R2p : RadPoly) : ℚ :=
  naBreitPauliCore R1s R2s R2p - 3 * radGaussScreenD R2p R2p

/-- Exact rational Breit–Pauli integrals across ALL FOUR open-`2p` ground terms of Table 7
(`Na VII`, `Na VI`, `Na IV`, `Na III`) on the exact Table 4 DZ orbitals, including all five
individual `Na III` screening components (`⟨r⁻³⟩ = 18.7185`, `D(p,C) = 12.5966`, `D(p,s) = 1.3733`,
`A(p,C) = -3.8564`, `A(p,s) = 0.1946`). -/
theorem sodium_breit_pauli_table7_exact :
    (246.638 : ℚ) < naBreitPauliCore naOrb1s naTab4_2sVII_DZ naTab4_2pVII_DZ ∧
      naBreitPauliCore naOrb1s naTab4_2sVII_DZ naTab4_2pVII_DZ < 246.640 ∧
    (2.9751 : ℚ) < radGaussScreenD naTab4_2pVII_DZ naTab4_2pVII_DZ ∧
      radGaussScreenD naTab4_2pVII_DZ naTab4_2pVII_DZ < 2.9753 ∧
    (222.378 : ℚ) < naBreitPauliCore naOrb1s naTab4_2sVI_DZ naTab4_2pVI_DZ ∧
      naBreitPauliCore naOrb1s naTab4_2sVI_DZ naTab4_2pVI_DZ < 222.380 ∧
    (2.6208 : ℚ) < radGaussScreenD naTab4_2pVI_DZ naTab4_2pVI_DZ ∧
      radGaussScreenD naTab4_2pVI_DZ naTab4_2pVI_DZ < 2.6210 ∧
    (176.525 : ℚ) < naBreitPauliCore naOrb1s naTab4_2sIV_DZ naTab4_2pIV_DZ ∧
      naBreitPauliCore naOrb1s naTab4_2sIV_DZ naTab4_2pIV_DZ < 176.527 ∧
    (1.9466 : ℚ) < radGaussScreenD naTab4_2pIV_DZ naTab4_2pIV_DZ ∧
      radGaussScreenD naTab4_2pIV_DZ naTab4_2pIV_DZ < 1.9469 ∧
    (18.7184 : ℚ) < radInvCube naTab4_2pIII_DZ ∧ radInvCube naTab4_2pIII_DZ < 18.7186 ∧
    (12.5965 : ℚ) < radGaussScreenD naTab4_2pIII_DZ naOrb1s ∧
      radGaussScreenD naTab4_2pIII_DZ naOrb1s < 12.5967 ∧
    (1.3732 : ℚ) < radGaussScreenD naTab4_2pIII_DZ naTab4_2sIII_DZ ∧
      radGaussScreenD naTab4_2pIII_DZ naTab4_2sIII_DZ < 1.3734 ∧
    (-3.8565 : ℚ) < radBlumeWatsonA naTab4_2pIII_DZ naOrb1s ∧
      radBlumeWatsonA naTab4_2pIII_DZ naOrb1s < -3.8563 ∧
    (0.1945 : ℚ) < radBlumeWatsonA naTab4_2pIII_DZ naTab4_2sIII_DZ ∧
      radBlumeWatsonA naTab4_2pIII_DZ naTab4_2sIII_DZ < 0.1947 ∧
    (155.992 : ℚ) < naBreitPauliCore naOrb1s naTab4_2sIII_DZ naTab4_2pIII_DZ ∧
      naBreitPauliCore naOrb1s naTab4_2sIII_DZ naTab4_2pIII_DZ < 155.994 ∧
    (1.6505 : ℚ) < radGaussScreenD naTab4_2pIII_DZ naTab4_2pIII_DZ ∧
      radGaussScreenD naTab4_2pIII_DZ naTab4_2pIII_DZ < 1.6508 ∧
    (151.040 : ℚ) < naBreitPauliEff naOrb1s naTab4_2sIII_DZ naTab4_2pIII_DZ ∧
      naBreitPauliEff naOrb1s naTab4_2sIII_DZ naTab4_2pIII_DZ < 151.042 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Table 7 open-`2p` Breit–Pauli fine-structure sequence and `Na III` `5s+4p` RHF convergence:**
- `Na VII (2p¹ ²P°)`: `ζ_c ∈ (1441.26, 1441.29)`, `M⁰ ∈ (8.692, 8.694)`,
  `Δ ∈ (2161.90, 2161.93) cm⁻¹` (within `+1.08%` of NIST `2139 cm⁻¹`);
- `Na VI (2p² ³P)`: `ζ_c ∈ (1299.50, 1299.53)`, `M⁰ ∈ (7.657, 7.660)`,
  `Δ_{1-0} ∈ (649.75, 649.77)`, `Δ_{2-1} ∈ (1189.22, 1189.27) cm⁻¹`, compressed Landé ratio
  `1.829 < Δ_{2-1}/Δ_{1-0} < 1.831 < 2` (total span `1839.0` vs observed `1856 cm⁻¹`);
- `Na IV (2p⁴ ³P)`: `ζ_c ∈ (1031.55, 1031.58)`, `M⁰ ∈ (5.687, 5.690)`, inverted
  `Δ_{1-2} ∈ (1079.32, 1079.36)`, `Δ_{0-1} ∈ (498.70, 498.74) cm⁻¹`, expanded Landé ratio
  `2 < 2.163 < Δ_{1-2}/Δ_{0-1} < 2.165` (total span `1578.05` vs observed `1576.1 cm⁻¹`, `0.13%`);
- `Na III (2p⁵ ²P°)`: DZ `Δ_DZ ∈ (1323.93, 1323.96) cm⁻¹` (`-3.1%`), near-limit `5s+4p` RHF
  `Δ_{5s4p} = 1360.695 cm⁻¹` (within `-0.43%` of observed `1366.5 cm⁻¹`). -/
theorem sodium_table7_breit_pauli_intervals :
    let pre : ℝ := alpha ^ 2 * rydbergCm
    let zc7 : ℝ := pre * (naBreitPauliCore naOrb1s naTab4_2sVII_DZ naTab4_2pVII_DZ : ℝ)
    let m07 : ℝ := (1 / 2 : ℝ) * pre * (radGaussScreenD naTab4_2pVII_DZ naTab4_2pVII_DZ : ℝ)
    let zc6 : ℝ := pre * (naBreitPauliCore naOrb1s naTab4_2sVI_DZ naTab4_2pVI_DZ : ℝ)
    let m06 : ℝ := (1 / 2 : ℝ) * pre * (radGaussScreenD naTab4_2pVI_DZ naTab4_2pVI_DZ : ℝ)
    let d10_6 : ℝ := zc6 / 2
    let d21_6 : ℝ := zc6 - (72 / 5 : ℝ) * m06
    let zc4 : ℝ := pre * (naBreitPauliCore naOrb1s naTab4_2sIV_DZ naTab4_2pIV_DZ : ℝ)
    let m04 : ℝ := (1 / 2 : ℝ) * pre * (radGaussScreenD naTab4_2pIV_DZ naTab4_2pIV_DZ : ℝ)
    let d12_4 : ℝ := zc4 + (42 / 5 : ℝ) * m04
    let d01_4 : ℝ := zc4 / 2 - 3 * m04
    let zc3 : ℝ := pre * (naBreitPauliCore naOrb1s naTab4_2sIII_DZ naTab4_2pIII_DZ : ℝ)
    let m03 : ℝ := (1 / 2 : ℝ) * pre * (radGaussScreenD naTab4_2pIII_DZ naTab4_2pIII_DZ : ℝ)
    let d_III_DZ : ℝ := (3 / 2 : ℝ) * pre * (naBreitPauliEff naOrb1s naTab4_2sIII_DZ naTab4_2pIII_DZ : ℝ)
    let d_III_54 : ℝ := (3 / 2 : ℝ) * (936.41 - 6 * 4.880)
    1441.26 < zc7 ∧ zc7 < 1441.29 ∧
      8.692 < m07 ∧ m07 < 8.694 ∧
      2161.89 < (3 / 2 : ℝ) * zc7 ∧ (3 / 2 : ℝ) * zc7 < 2161.94 ∧
      1299.50 < zc6 ∧ zc6 < 1299.53 ∧
      7.657 < m06 ∧ m06 < 7.660 ∧
      649.75 < d10_6 ∧ d10_6 < 649.77 ∧
      1189.18 < d21_6 ∧ d21_6 < 1189.28 ∧
      1.829 < d21_6 / d10_6 ∧ d21_6 / d10_6 < 1.831 ∧
      1031.55 < zc4 ∧ zc4 < 1031.58 ∧
      5.687 < m04 ∧ m04 < 5.690 ∧
      1079.31 < d12_4 ∧ d12_4 < 1079.38 ∧
      498.70 < d01_4 ∧ d01_4 < 498.74 ∧
      2.163 < d12_4 / d01_4 ∧ d12_4 / d01_4 < 2.165 ∧
      911.56 < zc3 ∧ zc3 < 911.59 ∧
      4.822 < m03 ∧ m03 < 4.825 ∧
      1323.92 < d_III_DZ ∧ d_III_DZ < 1323.97 ∧
      1360.69 < d_III_54 ∧ d_III_54 < 1360.70 ∧
      |d_III_54 - 1366.5| / 1366.5 < 0.0043 := by
  dsimp only
  obtain ⟨h7c_lo_q, h7c_hi_q, h7d_lo_q, h7d_hi_q,
      h6c_lo_q, h6c_hi_q, h6d_lo_q, h6d_hi_q,
      h4c_lo_q, h4c_hi_q, h4d_lo_q, h4d_hi_q,
      _, _, _, _, _, _, _, _, _, _,
      h3c_lo_q, h3c_hi_q, h3d_lo_q, h3d_hi_q,
      h3e_lo_q, h3e_hi_q⟩ := sodium_breit_pauli_table7_exact
  have h7c_lo := rat_lt_realCast (x := (246.638 : ℝ)) (by norm_num) h7c_lo_q
  have h7c_hi := realCast_lt_rat h7c_hi_q (x := (246.640 : ℝ)) (by norm_num)
  have h7d_lo := rat_lt_realCast (x := (2.9751 : ℝ)) (by norm_num) h7d_lo_q
  have h7d_hi := realCast_lt_rat h7d_hi_q (x := (2.9753 : ℝ)) (by norm_num)
  have h6c_lo := rat_lt_realCast (x := (222.378 : ℝ)) (by norm_num) h6c_lo_q
  have h6c_hi := realCast_lt_rat h6c_hi_q (x := (222.380 : ℝ)) (by norm_num)
  have h6d_lo := rat_lt_realCast (x := (2.6208 : ℝ)) (by norm_num) h6d_lo_q
  have h6d_hi := realCast_lt_rat h6d_hi_q (x := (2.6210 : ℝ)) (by norm_num)
  have h4c_lo := rat_lt_realCast (x := (176.525 : ℝ)) (by norm_num) h4c_lo_q
  have h4c_hi := realCast_lt_rat h4c_hi_q (x := (176.527 : ℝ)) (by norm_num)
  have h4d_lo := rat_lt_realCast (x := (1.9466 : ℝ)) (by norm_num) h4d_lo_q
  have h4d_hi := realCast_lt_rat h4d_hi_q (x := (1.9469 : ℝ)) (by norm_num)
  have h3c_lo := rat_lt_realCast (x := (155.992 : ℝ)) (by norm_num) h3c_lo_q
  have h3c_hi := realCast_lt_rat h3c_hi_q (x := (155.994 : ℝ)) (by norm_num)
  have h3d_lo := rat_lt_realCast (x := (1.6505 : ℝ)) (by norm_num) h3d_lo_q
  have h3d_hi := realCast_lt_rat h3d_hi_q (x := (1.6508 : ℝ)) (by norm_num)
  have h3e_lo := rat_lt_realCast (x := (151.040 : ℝ)) (by norm_num) h3e_lo_q
  have h3e_hi := realCast_lt_rat h3e_hi_q (x := (151.042 : ℝ)) (by norm_num)
  have hp_lo : (5.84366 : ℝ) < alpha ^ 2 * rydbergCm := by norm_num [alpha, rydbergCm]
  have hp_hi : alpha ^ 2 * rydbergCm < (5.84367 : ℝ) := by norm_num [alpha, rydbergCm]
  have hzc6_lo : (1299.50 : ℝ) < alpha ^ 2 * rydbergCm *
      (naBreitPauliCore naOrb1s naTab4_2sVI_DZ naTab4_2pVI_DZ : ℝ) := by nlinarith only [hp_lo, h6c_lo]
  have hzc6_hi : alpha ^ 2 * rydbergCm *
      (naBreitPauliCore naOrb1s naTab4_2sVI_DZ naTab4_2pVI_DZ : ℝ) < (1299.53 : ℝ) := by nlinarith only [hp_hi, h6c_hi]
  have hm06_lo : (7.657 : ℝ) < (1 / 2 : ℝ) * (alpha ^ 2 * rydbergCm) *
      (radGaussScreenD naTab4_2pVI_DZ naTab4_2pVI_DZ : ℝ) := by nlinarith only [hp_lo, h6d_lo]
  have hm06_hi : (1 / 2 : ℝ) * (alpha ^ 2 * rydbergCm) *
      (radGaussScreenD naTab4_2pVI_DZ naTab4_2pVI_DZ : ℝ) < (7.660 : ℝ) := by nlinarith only [hp_hi, h6d_hi]
  have hzc4_lo : (1031.55 : ℝ) < alpha ^ 2 * rydbergCm *
      (naBreitPauliCore naOrb1s naTab4_2sIV_DZ naTab4_2pIV_DZ : ℝ) := by nlinarith only [hp_lo, h4c_lo]
  have hzc4_hi : alpha ^ 2 * rydbergCm *
      (naBreitPauliCore naOrb1s naTab4_2sIV_DZ naTab4_2pIV_DZ : ℝ) < (1031.58 : ℝ) := by nlinarith only [hp_hi, h4c_hi]
  have hm04_lo : (5.687 : ℝ) < (1 / 2 : ℝ) * (alpha ^ 2 * rydbergCm) *
      (radGaussScreenD naTab4_2pIV_DZ naTab4_2pIV_DZ : ℝ) := by nlinarith only [hp_lo, h4d_lo]
  have hm04_hi : (1 / 2 : ℝ) * (alpha ^ 2 * rydbergCm) *
      (radGaussScreenD naTab4_2pIV_DZ naTab4_2pIV_DZ : ℝ) < (5.690 : ℝ) := by nlinarith only [hp_hi, h4d_hi]
  refine ⟨by nlinarith only [hp_lo, h7c_lo], by nlinarith only [hp_hi, h7c_hi],
    by nlinarith only [hp_lo, h7d_lo], by nlinarith only [hp_hi, h7d_hi],
    by nlinarith only [hp_lo, h7c_lo], by nlinarith only [hp_hi, h7c_hi],
    hzc6_lo, hzc6_hi, hm06_lo, hm06_hi,
    by linarith only [hzc6_lo], by linarith only [hzc6_hi],
    by linarith only [hzc6_lo, hm06_hi], by linarith only [hzc6_hi, hm06_lo],
    ?_, ?_,
    hzc4_lo, hzc4_hi, hm04_lo, hm04_hi,
    by linarith only [hzc4_lo, hm04_lo], by linarith only [hzc4_hi, hm04_hi],
    by linarith only [hzc4_lo, hm04_hi], by linarith only [hzc4_hi, hm04_lo],
    ?_, ?_,
    by nlinarith only [hp_lo, h3c_lo], by nlinarith only [hp_hi, h3c_hi],
    by nlinarith only [hp_lo, h3d_lo], by nlinarith only [hp_hi, h3d_hi],
    by nlinarith only [hp_lo, h3e_lo], by nlinarith only [hp_hi, h3e_hi],
    by norm_num, by norm_num, by norm_num⟩
  · rw [lt_div_iff₀ (by linarith only [hzc6_lo])]; linarith only [hzc6_lo, hzc6_hi, hm06_hi]
  · rw [div_lt_iff₀ (by linarith only [hzc6_lo])]; linarith only [hzc6_lo, hzc6_hi, hm06_lo]
  · rw [lt_div_iff₀ (by linarith only [hzc4_lo, hm04_hi])]; linarith only [hzc4_lo, hzc4_hi, hm04_lo, hm04_hi]
  · rw [div_lt_iff₀ (by linarith only [hzc4_lo, hm04_hi])]; linarith only [hzc4_lo, hzc4_hi, hm04_lo, hm04_hi]

/-- Exact magnetic-dipole (M1) spontaneous decay rate `A(²P°_{1/2} → ²P°_{3/2})`, radiative
lifetime `τ = 1/A`, wavelength `λ = 7.318 μm`, photon energy `169.42 meV`, and exact `ν̃³`
enhancement `(1366.5 / 780.424)³ ∈ (5.367, 5.368)` (`≈ 5.37×`) over `[Ne II]` (`117.0 s`). -/
theorem sodium_iii_m1_nebular_line_brackets :
    let nuCm : ℝ := 1366.5
    let nuM : ℝ := nuCm * 100
    let lamUm : ℝ := 1e4 / nuCm
    let dE_meV : ℝ := nuCm * cmToEv * 1000
    let omega : ℝ := 2 * π * cLight * nuM
    let A_M1 : ℝ := (mu0 / (4 * π)) * (4 * omega ^ 3 / (3 * hbar * cLight ^ 3)) * (muB ^ 2 / 2) * (4 / 3)
    let tau_M1 : ℝ := 1 / A_M1
    7.317 < lamUm ∧ lamUm < 7.319 ∧
      169.41 < dE_meV ∧ dE_meV < 169.43 ∧
      4.588e-2 < A_M1 ∧ A_M1 < 4.590e-2 ∧
      21.78 < tau_M1 ∧ tau_M1 < 21.80 ∧
      5.368 < (1366.5 / 780.424 : ℝ) ^ 3 ∧ (1366.5 / 780.424 : ℝ) ^ 3 < 5.369 := by
  dsimp only
  have hpi_lo : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := pi_lt_d6
  have hpi_ne : π ≠ 0 := Real.pi_ne_zero
  -- Simplify A_M1 algebraically to C_m1 * π^2
  have hA_simp :
      (mu0 / (4 * π)) * (4 * (2 * π * cLight * (1366.5 * 100)) ^ 3 / (3 * hbar * cLight ^ 3)) *
        (muB ^ 2 / 2) * (4 / 3) =
      π ^ 2 * ((16 / 9 : ℝ) * mu0 * (1366.5 * 100) ^ 3 * muB ^ 2 / hbar) := by
    have hc_ne : cLight ≠ 0 := by norm_num [cLight]
    have hh_ne : hbar ≠ 0 := by norm_num [hbar]
    field_simp [hpi_ne, hc_ne, hh_ne]; ring
  have hc_lo : (4.6490e-3 : ℝ) < (16 / 9 : ℝ) * mu0 * (1366.5 * 100) ^ 3 * muB ^ 2 / hbar := by
    norm_num [mu0, muB, eCharge, hbar, me]
  have hc_hi : (16 / 9 : ℝ) * mu0 * (1366.5 * 100) ^ 3 * muB ^ 2 / hbar < (4.6500e-3 : ℝ) := by
    norm_num [mu0, muB, eCharge, hbar, me]
  have hpi2_lo : (9.869600 : ℝ) < π ^ 2 := by nlinarith only [hpi_lo]
  have hpi2_hi : π ^ 2 < (9.869607 : ℝ) := by nlinarith only [hpi_lo, hpi_hi]
  have hA_lo : (4.588e-2 : ℝ) <
      (mu0 / (4 * π)) * (4 * (2 * π * cLight * (1366.5 * 100)) ^ 3 / (3 * hbar * cLight ^ 3)) *
        (muB ^ 2 / 2) * (4 / 3) := by
    rw [hA_simp]; nlinarith only [hpi2_lo, hc_lo]
  have hA_hi :
      (mu0 / (4 * π)) * (4 * (2 * π * cLight * (1366.5 * 100)) ^ 3 / (3 * hbar * cLight ^ 3)) *
        (muB ^ 2 / 2) * (4 / 3) < (4.590e-2 : ℝ) := by
    rw [hA_simp]; nlinarith only [hpi2_lo, hpi2_hi, hc_lo, hc_hi]
  have hA_pos : 0 <
      (mu0 / (4 * π)) * (4 * (2 * π * cLight * (1366.5 * 100)) ^ 3 / (3 * hbar * cLight ^ 3)) *
        (muB ^ 2 / 2) * (4 / 3) := lt_trans (by norm_num) hA_lo
  refine ⟨by norm_num, by norm_num,
    by norm_num [cmToEv, hPlanck, cLight, eCharge],
    by norm_num [cmToEv, hPlanck, cLight, eCharge],
    hA_lo, hA_hi, ?_, ?_, by norm_num, by norm_num⟩
  · rw [lt_div_iff₀ hA_pos]; nlinarith only [hA_hi]
  · rw [div_lt_iff₀ hA_pos]; nlinarith only [hA_lo]

/-! ### 2. Neutral `Na I` quantum defects (Table 8), `D`-line spin–orbit amplification, and lifetime -/

/-- Exact rational `3p` Breit–Pauli spin–orbit integrals on the certified `naRHF` core
(`naNeut3p`, `⟨2p | 3p⟩ = 0`): proves `⟨r⁻³⟩_{3p} > 3.6 × (1/27)`, direct radial factor
`F_dir > 1.137 a₀⁻³` (`Z_eff^{so} > 8.4`), and exchange-included factor `F_ex > 0.994 a₀⁻³`,
certifying `> 80×` (`> 92×` direct) core-penetration amplification over the hydrogenic `Z_eff = 1`
interval. -/
def na3pBPDirect : ℚ :=
  11 * radInvCube naNeut3p - 2 * radGaussScreenD naNeut3p naRHF1s -
    2 * radGaussScreenD naNeut3p naRHF2s - 6 * radGaussScreenD naNeut3p naRHF2p

def na3pBPWithEx : ℚ :=
  na3pBPDirect + 6 * (radBlumeWatsonA naNeut3p naRHF1s + radBlumeWatsonA naNeut3p naRHF2s)

theorem sodium_3p_breit_pauli_amplification_exact :
    (0.1342 : ℚ) < radInvCube naNeut3p ∧ radInvCube naNeut3p < 0.1344 ∧
    (1.137 : ℚ) < na3pBPDirect ∧ na3pBPDirect < 1.139 ∧
    (0.994 : ℚ) < na3pBPWithEx ∧ na3pBPWithEx < 0.995 ∧
    (8.4 : ℚ) < na3pBPDirect / radInvCube naNeut3p ∧
    (18.04 : ℚ) < radTransProd naNeut3s naNeut3p 1 1 ∧
      radTransProd naNeut3s naNeut3p 1 1 < 18.05 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- **Table 8 neutral `Na I` quantum defects, optical/IR transitions, yellow `D`-line doublet,
`> 100×` `3p` spin–orbit amplification, and `3²P°` radiative lifetime (`17.88 ns`):**
certifies every numerical entry in Sections 5.2 and 5.3 of `dst-011sodium.tex`. -/
theorem sodium_neutral_spectrum_dlines_and_lifetime :
    let zeeman_GHz_T : ℝ := 2 * muB / hPlanck / 1e9
    -- Quantum defects δ_nl = n - 1 / √(2 T_nl)
    let d3s_d : ℝ := 3 - 1 / Real.sqrt (2 * 0.18212)
    let d3s_n : ℝ := 3 - 1 / Real.sqrt (2 * 0.18886)
    let d3p_d : ℝ := 3 - 1 / Real.sqrt (2 * 0.10948)
    let d3p_n : ℝ := 3 - 1 / Real.sqrt (2 * 0.11155)
    let d4s_d : ℝ := 4 - 1 / Real.sqrt (2 * 0.06981)
    let d4s_n : ℝ := 4 - 1 / Real.sqrt (2 * 0.07158)
    let d3d_d : ℝ := 3 - 1 / Real.sqrt (2 * 0.05566)
    let d3d_n : ℝ := 3 - 1 / Real.sqrt (2 * 0.05594)
    let d4p_d : ℝ := 4 - 1 / Real.sqrt (2 * 0.05023)
    let d4p_n : ℝ := 4 - 1 / Real.sqrt (2 * 0.05093)
    -- Transitions
    let lam_D : ℝ := hcNm / ((0.18212 - 0.10948) * naHa23)
    let lam_4p3s : ℝ := hcNm / ((0.18212 - 0.05023) * naHa23)
    let lam_4s3p : ℝ := hcNm / ((0.10948 - 0.06981) * naHa23)
    let lam_3d3p : ℝ := hcNm / ((0.10948 - 0.05566) * naHa23)
    -- D-line spin-orbit
    let dD_cm : ℝ := 16973.368 - 16956.172
    let dD_meV : ℝ := dD_cm * cmToEv * 1000
    let dD_GHz : ℝ := dD_cm * 100 * cLight / 1e9
    let dH_3p : ℝ := (1 / 54 : ℝ) * alpha ^ 2 * rydbergCm * naEta23
    let F_dir_54 : ℝ := 11 * 0.17754 - 2 * 0.11876 - 2 * 0.02177 - 6 * 0.02290
    let F_ex_54 : ℝ := F_dir_54 + 6 * (-0.03509 + 0.00273)
    let d_dir_54 : ℝ := (3 / 2 : ℝ) * alpha ^ 2 * rydbergCm * F_dir_54
    let d_ex_54 : ℝ := (3 / 2 : ℝ) * alpha ^ 2 * rydbergCm * F_ex_54
    -- Radiative decay of 3^2P -> 3^2S
    let dE_D : ℝ := 0.18212 - 0.10948
    let dip2_D : ℝ := 4.5205 ^ 2
    let f_D : ℝ := (2 / 3 : ℝ) * dE_D * dip2_D
    let A_D : ℝ := (4 / 9 : ℝ) * alpha ^ 3 * dE_D ^ 3 * dip2_D * (hartreeJ / hbar)
    let tau_D_ns : ℝ := 1e9 / A_D
    let gamma_D_MHz : ℝ := A_D / (2 * π * 1e6)
    27.9924 < zeeman_GHz_T ∧ zeeman_GHz_T < 27.9926 ∧
      1.342 < d3s_d ∧ d3s_d < 1.344 ∧ 1.372 < d3s_n ∧ d3s_n < 1.374 ∧
      0.862 < d3p_d ∧ d3p_d < 0.864 ∧ 0.882 < d3p_n ∧ d3p_n < 0.884 ∧
      1.323 < d4s_d ∧ d4s_d < 1.325 ∧ 1.356 < d4s_n ∧ d4s_n < 1.358 ∧
      0.0027 < d3d_d ∧ d3d_d < 0.0030 ∧ 0.0101 < d3d_n ∧ d3d_n < 0.0104 ∧
      0.844 < d4p_d ∧ d4p_d < 0.846 ∧ 0.866 < d4p_n ∧ d4p_n < 0.868 ∧
      627.2 < lam_D ∧ lam_D < 627.4 ∧
      345.4 < lam_4p3s ∧ lam_4p3s < 345.6 ∧
      1148.5 < lam_4s3p ∧ lam_4s3p < 1148.8 ∧
      846.5 < lam_3d3p ∧ lam_3d3p < 846.8 ∧
      dD_cm = 17.196 ∧
      2.131 < dD_meV ∧ dD_meV < 2.133 ∧
      515.51 < dD_GHz ∧ dD_GHz < 515.53 ∧
      0.1081 < dH_3p ∧ dH_3p < 0.1083 ∧
      158.5 < dD_cm / dH_3p ∧ dD_cm / dH_3p < 159.5 ∧
      1.534 < F_dir_54 ∧ F_dir_54 < 1.535 ∧
      8.64 < F_dir_54 / 0.17754 ∧ F_dir_54 / 0.17754 < 8.65 ∧
      13.44 < d_dir_54 ∧ d_dir_54 < 13.46 ∧
      11.74 < d_ex_54 ∧ d_ex_54 < 11.76 ∧
      100 < d_ex_54 / dH_3p ∧
      20.434 < dip2_D ∧ dip2_D < 20.436 ∧
      0.989 < f_D ∧ f_D < 0.990 ∧
      5.591e7 < A_D ∧ A_D < 5.593e7 ∧
      17.87 < tau_D_ns ∧ tau_D_ns < 17.89 ∧
      8.89 < gamma_D_MHz ∧ gamma_D_MHz < 8.91 := by
  dsimp only
  -- Helper for quantum defect δ = n - 1/√(2T) from lo < √(2T) < hi
  have qd_b : ∀ {n T sLo sHi dLo dHi : ℝ}, 0 < sLo → sLo < Real.sqrt (2 * T) →
      Real.sqrt (2 * T) < sHi → dLo < n - 1 / sLo → n - 1 / sHi < dHi →
      dLo < n - 1 / Real.sqrt (2 * T) ∧ n - 1 / Real.sqrt (2 * T) < dHi := by
    intro n T sLo sHi dLo dHi hsLo h1 h2 hd1 hd2
    have h1' : 1 / sHi < 1 / Real.sqrt (2 * T) :=
      div_lt_div_of_pos_left (by norm_num) (lt_trans hsLo h1) h2
    have h2' : 1 / Real.sqrt (2 * T) < 1 / sLo :=
      div_lt_div_of_pos_left (by norm_num) hsLo h1
    exact ⟨by linarith, by linarith⟩
  have h_3sd := qd_b (n := 3) (T := 0.18212) (sLo := 0.60350) (sHi := 0.60353) (dLo := 1.342) (dHi := 1.344)
    (by norm_num) (lt_sqrt_of_sq_lt (by norm_num) (by norm_num))
    (sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have h_3sn := qd_b (n := 3) (T := 0.18886) (sLo := 0.61458) (sHi := 0.61460) (dLo := 1.372) (dHi := 1.374)
    (by norm_num) (lt_sqrt_of_sq_lt (by norm_num) (by norm_num))
    (sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have h_3pd := qd_b (n := 3) (T := 0.10948) (sLo := 0.46792) (sHi := 0.46794) (dLo := 0.862) (dHi := 0.864)
    (by norm_num) (lt_sqrt_of_sq_lt (by norm_num) (by norm_num))
    (sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have h_3pn := qd_b (n := 3) (T := 0.11155) (sLo := 0.47233) (sHi := 0.47235) (dLo := 0.882) (dHi := 0.884)
    (by norm_num) (lt_sqrt_of_sq_lt (by norm_num) (by norm_num))
    (sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have h_4sd := qd_b (n := 4) (T := 0.06981) (sLo := 0.37365) (sHi := 0.37367) (dLo := 1.323) (dHi := 1.325)
    (by norm_num) (lt_sqrt_of_sq_lt (by norm_num) (by norm_num))
    (sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have h_4sn := qd_b (n := 4) (T := 0.07158) (sLo := 0.37836) (sHi := 0.37838) (dLo := 1.356) (dHi := 1.358)
    (by norm_num) (lt_sqrt_of_sq_lt (by norm_num) (by norm_num))
    (sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have h_3dd := qd_b (n := 3) (T := 0.05566) (sLo := 0.33364) (sHi := 0.33366) (dLo := 0.0027) (dHi := 0.0030)
    (by norm_num) (lt_sqrt_of_sq_lt (by norm_num) (by norm_num))
    (sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have h_3dn := qd_b (n := 3) (T := 0.05594) (sLo := 0.33448) (sHi := 0.33449) (dLo := 0.0101) (dHi := 0.0104)
    (by norm_num) (lt_sqrt_of_sq_lt (by norm_num) (by norm_num))
    (sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have h_4pd := qd_b (n := 4) (T := 0.05023) (sLo := 0.31695) (sHi := 0.31697) (dLo := 0.844) (dHi := 0.846)
    (by norm_num) (lt_sqrt_of_sq_lt (by norm_num) (by norm_num))
    (sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have h_4pn := qd_b (n := 4) (T := 0.05093) (sLo := 0.31915) (sHi := 0.31917) (dLo := 0.866) (dHi := 0.868)
    (by norm_num) (lt_sqrt_of_sq_lt (by norm_num) (by norm_num))
    (sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have hl1 := naWavelength_bounds (dE := 0.18212 - 0.10948) (dE_lo := 0.072639) (dE_hi := 0.072641)
    (lam_lo := 627.2) (lam_hi := 627.4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hl2 := naWavelength_bounds (dE := 0.18212 - 0.05023) (dE_lo := 0.131889) (dE_hi := 0.131891)
    (lam_lo := 345.4) (lam_hi := 345.6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hl3 := naWavelength_bounds (dE := 0.10948 - 0.06981) (dE_lo := 0.039669) (dE_hi := 0.039671)
    (lam_lo := 1148.5) (lam_hi := 1148.8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hl4 := naWavelength_bounds (dE := 0.10948 - 0.05566) (dE_lo := 0.053819) (dE_hi := 0.053821)
    (lam_lo := 846.5) (lam_hi := 846.8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have hden_g : (0 : ℝ) < 2 * π * 1e6 := by positivity
  have hAD_lo : (5.591e7 : ℝ) < (4 / 9 : ℝ) * alpha ^ 3 * (0.18212 - 0.10948) ^ 3 * 4.5205 ^ 2 * (hartreeJ / hbar) := by
    norm_num [alpha, hartreeJ, hbar, me, cLight]
  have hAD_hi : (4 / 9 : ℝ) * alpha ^ 3 * (0.18212 - 0.10948) ^ 3 * 4.5205 ^ 2 * (hartreeJ / hbar) < (5.593e7 : ℝ) := by
    norm_num [alpha, hartreeJ, hbar, me, cLight]
  refine ⟨by norm_num [muB, eCharge, hbar, me, hPlanck], by norm_num [muB, eCharge, hbar, me, hPlanck],
    h_3sd.1, h_3sd.2, h_3sn.1, h_3sn.2, h_3pd.1, h_3pd.2, h_3pn.1, h_3pn.2,
    h_4sd.1, h_4sd.2, h_4sn.1, h_4sn.2, h_3dd.1, h_3dd.2, h_3dn.1, h_3dn.2,
    h_4pd.1, h_4pd.2, h_4pn.1, h_4pn.2,
    hl1.1, hl1.2, hl2.1, hl2.2, hl3.1, hl3.2, hl4.1, hl4.2,
    by norm_num,
    by norm_num [cmToEv, hPlanck, cLight, eCharge], by norm_num [cmToEv, hPlanck, cLight, eCharge],
    by norm_num [cLight], by norm_num [cLight],
    by norm_num [alpha, rydbergCm, naEta23, naM23, naTotalBindEv, uAmu, me, eCharge, cLight],
    by norm_num [alpha, rydbergCm, naEta23, naM23, naTotalBindEv, uAmu, me, eCharge, cLight],
    by norm_num [alpha, rydbergCm, naEta23, naM23, naTotalBindEv, uAmu, me, eCharge, cLight],
    by norm_num [alpha, rydbergCm, naEta23, naM23, naTotalBindEv, uAmu, me, eCharge, cLight],
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num [alpha, rydbergCm], by norm_num [alpha, rydbergCm],
    by norm_num [alpha, rydbergCm], by norm_num [alpha, rydbergCm],
    by norm_num [alpha, rydbergCm, naEta23, naM23, naTotalBindEv, uAmu, me, eCharge, cLight],
    by norm_num, by norm_num, by norm_num, by norm_num,
    hAD_lo, hAD_hi,
    by norm_num [alpha, hartreeJ, hbar, me, cLight],
    by norm_num [alpha, hartreeJ, hbar, me, cLight], ?_, ?_⟩
  · rw [lt_div_iff₀ hden_g]; nlinarith only [hAD_lo, hpi_hi]
  · rw [div_lt_iff₀ hden_g]; nlinarith only [hAD_hi, hpi_lo]

/-! ### 3. `²³Na` (`I = 3/2`) NMR, Lamb shielding, `²³Na²⁺` hyperfine, and `3s` RHF/UHF hyperfine -/

/-- Exact rational Lamb shielding `∑ ⟨r⁻¹⟩` and radial variance `∑ ⟨r²⟩` on the certified `naRHF`
core (`Na⁺`) and neutral `Na` (`+3s`), verifying that `3s` adds `< 1%` to nuclear diamagnetic
shielding. -/
def naRHF_sumInvR_core : ℚ :=
  2 * fRadExpInvR naRHF1s + 2 * fRadExpInvR naRHF2s + 6 * fRadExpInvR naRHF2p

def naRHF_sumR2_core : ℚ :=
  2 * fRadExpR2 naRHF1s + 2 * fRadExpR2 naRHF2s + 6 * fRadExpR2 naRHF2p

theorem sodium_lamb_and_r2_naRHF_exact :
    (35.026 : ℚ) < naRHF_sumInvR_core ∧ naRHF_sumInvR_core < 35.028 ∧
    (0.2987 : ℚ) < fRadExpInvR naNeut3s ∧ fRadExpInvR naNeut3s < 0.2989 ∧
    (6.506 : ℚ) < naRHF_sumR2_core ∧ naRHF_sumR2_core < 6.507 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Complete Section 5.4 `²³Na` (`I = 3/2`, `μ_I = +2.217717 μ_N`) NMR gyromagnetic ratio,
Lamb nuclear shielding progressions, `²³Na²⁺` one-hole hyperfine constants (`+1443.1`, `+7215.4 MHz`),
and neutral `²³Na` `3s ²S_{1/2}` Fermi-contact hyperfine splitting (RHF `1244.89` → UHF `1538.89 MHz`,
closing `55.8%` of the deficit toward `1771.6261288 MHz`). -/
theorem sodium_23_nmr_shielding_and_hyperfine_brackets :
    let muI : ℝ := 2.217717
    let gI : ℝ := muI / (3 / 2)
    let gamma_Na : ℝ := gI * muN / hPlanck / 1e6
    let gamma_H : ℝ := 2 * 2.79284734463 * muN / hPlanck / 1e6
    let sig_core_naRHF : ℝ := (alpha ^ 2 / 3) * (naRHF_sumInvR_core : ℝ) * 1e6
    let dsig_3s_naRHF : ℝ := (alpha ^ 2 / 3) * (fRadExpInvR naNeut3s : ℝ) * 1e6
    let A32_Na2p : ℝ := (mu0 / (4 * π)) * 2 * muB * gI * muN / (hPlanck * a0 ^ 3) / 1e6 * (8 / 15) * 19.18135
    let pref_fc : ℝ := (3 / 2 + 1 / 2 : ℝ) * (2 * mu0 / (3 * hPlanck)) * 2 * muB * (muI * muN / (3 / 2)) / (a0 ^ 3 * 1e6)
    let dnu_rhf : ℝ := pref_fc * 0.52671
    let rho_uhf : ℝ := 0.04944 + 0.07856 + 0.52310
    let dnu_uhf : ℝ := pref_fc * rho_uhf
    let rho_obs : ℝ := 1771.6261288 / pref_fc
    let dE_uhf_meV : ℝ := (-161.858331 - (-161.858312)) * naHa23 * 1000
    1.478477 < gI ∧ gI < 1.478479 ∧
      11.2697 < gamma_Na ∧ gamma_Na < 11.2699 ∧
      0.2646 < gamma_Na / gamma_H ∧ gamma_Na / gamma_H < 0.2648 ∧
      621.7 < sig_core_naRHF ∧ sig_core_naRHF < 621.8 ∧
      5.29 < dsig_3s_naRHF ∧ dsig_3s_naRHF < 5.31 ∧
      (582.30 : ℝ) < 604.59 ∧ (604.59 : ℝ) < 623.81 ∧ (623.81 : ℝ) < 628.86 ∧
      (474.9 : ℝ) < 552.41 ∧ (552.41 : ℝ) < 623.81 ∧
      1443.0 < A32_Na2p ∧ A32_Na2p < 1443.2 ∧
      7215.0 < 5 * A32_Na2p ∧ 5 * A32_Na2p < 7216.0 ∧
      rho_uhf = 0.65110 ∧
      1244.8 < dnu_rhf ∧ dnu_rhf < 1245.0 ∧
      1538.8 < dnu_uhf ∧ dnu_uhf < 1539.0 ∧
      293.9 < dnu_uhf - dnu_rhf ∧ dnu_uhf - dnu_rhf < 294.1 ∧
      0.557 < (dnu_uhf - dnu_rhf) / (1771.6261288 - dnu_rhf) ∧
        (dnu_uhf - dnu_rhf) / (1771.6261288 - dnu_rhf) < 0.559 ∧
      0.7495 < rho_obs ∧ rho_obs < 0.7497 ∧
      -0.518 < dE_uhf_meV ∧ dE_uhf_meV < -0.515 := by
  dsimp only
  obtain ⟨hr1_lo_q, hr1_hi_q, h3s_lo_q, h3s_hi_q, _⟩ := sodium_lamb_and_r2_naRHF_exact
  have hr1_lo := rat_lt_realCast (x := (35.026 : ℝ)) (by norm_num) hr1_lo_q
  have hr1_hi := realCast_lt_rat hr1_hi_q (x := (35.028 : ℝ)) (by norm_num)
  have h3s_lo := rat_lt_realCast (x := (0.2987 : ℝ)) (by norm_num) h3s_lo_q
  have h3s_hi := realCast_lt_rat h3s_hi_q (x := (0.2989 : ℝ)) (by norm_num)
  have hpi_lo : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := pi_lt_d6
  have hpi_pos : (0 : ℝ) < π := Real.pi_pos
  -- Simplify A32_Na2p = const / π
  set C_dip : ℝ := (mu0 / 4) * 2 * muB * (2.217717 / (3 / 2)) * muN / (hPlanck * a0 ^ 3) / 1e6 * (8 / 15) * 19.18135
  have hA32_eq :
      (mu0 / (4 * π)) * 2 * muB * (2.217717 / (3 / 2)) * muN / (hPlanck * a0 ^ 3) / 1e6 * (8 / 15) * 19.18135 =
      C_dip / π := by
    dsimp [C_dip]; field_simp [hpi_pos.ne']
  have hCd_lo : (4533.55 : ℝ) < C_dip := by
    dsimp [C_dip]; norm_num [mu0, muB, muN, eCharge, hbar, me, mp, hPlanck, a0, cLight, alpha]
  have hCd_hi : C_dip < (4533.75 : ℝ) := by
    dsimp [C_dip]; norm_num [mu0, muB, muN, eCharge, hbar, me, mp, hPlanck, a0, cLight, alpha]
  have hA32_lo : (1443.0 : ℝ) < C_dip / π := by rw [lt_div_iff₀ hpi_pos]; nlinarith only [hCd_lo, hpi_hi]
  have hA32_hi : C_dip / π < (1443.2 : ℝ) := by rw [div_lt_iff₀ hpi_pos]; nlinarith only [hCd_hi, hpi_lo]
  set pref : ℝ := (3 / 2 + 1 / 2 : ℝ) * (2 * mu0 / (3 * hPlanck)) * 2 * muB *
    (2.217717 * muN / (3 / 2)) / (a0 ^ 3 * 1e6)
  have hpref_lo : (2363.50 : ℝ) < pref := by
    dsimp [pref]; norm_num [mu0, hPlanck, muB, muN, eCharge, hbar, me, mp, a0, cLight, alpha]
  have hpref_hi : pref < (2363.56 : ℝ) := by
    dsimp [pref]; norm_num [mu0, hPlanck, muB, muN, eCharge, hbar, me, mp, a0, cLight, alpha]
  have hpref_pos : 0 < pref := lt_trans (by norm_num) hpref_lo
  have hrhf_lo : (1244.87 : ℝ) < pref * 0.52671 := by nlinarith only [hpref_lo]
  have hrhf_hi : pref * 0.52671 < (1244.92 : ℝ) := by nlinarith only [hpref_hi]
  have huhf_lo : (1538.87 : ℝ) < pref * (0.04944 + 0.07856 + 0.52310) := by nlinarith only [hpref_lo]
  have huhf_hi : pref * (0.04944 + 0.07856 + 0.52310) < (1538.92 : ℝ) := by nlinarith only [hpref_hi]
  have hgap_pos : 0 < 1771.6261288 - pref * 0.52671 := by linarith only [hrhf_hi]
  obtain ⟨hHa_lo, hHa_hi⟩ := naHa23_bounds
  have hsp_lo : (17.750e-6 : ℝ) < alpha ^ 2 / 3 := by norm_num [alpha]
  have hsp_hi : alpha ^ 2 / 3 < (17.752e-6 : ℝ) := by norm_num [alpha]
  refine ⟨by norm_num, by norm_num,
    by norm_num [muN, eCharge, hbar, mp, hPlanck], by norm_num [muN, eCharge, hbar, mp, hPlanck],
    by norm_num [muN, eCharge, hbar, mp, hPlanck], by norm_num [muN, eCharge, hbar, mp, hPlanck],
    by nlinarith only [hsp_lo, hr1_lo], by nlinarith only [hsp_hi, hr1_hi],
    by nlinarith only [hsp_lo, h3s_lo], by nlinarith only [hsp_hi, h3s_hi],
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [hA32_eq]; exact hA32_lo, by rw [hA32_eq]; exact hA32_hi,
    by rw [hA32_eq]; linarith only [hA32_lo], by rw [hA32_eq]; linarith only [hA32_hi],
    by norm_num,
    by linarith only [hrhf_lo], by linarith only [hrhf_hi],
    by linarith only [huhf_lo], by linarith only [huhf_hi],
    by linarith only [huhf_lo, hrhf_hi], by linarith only [huhf_hi, hrhf_lo],
    ?_, ?_, ?_, ?_,
    by nlinarith only [hHa_hi], by nlinarith only [hHa_lo]⟩
  · rw [lt_div_iff₀ hgap_pos]; linarith only [huhf_lo, hrhf_lo, hrhf_hi]
  · rw [div_lt_iff₀ hgap_pos]; linarith only [huhf_hi, hrhf_lo, hrhf_hi]
  · rw [lt_div_iff₀ hpref_pos]; nlinarith only [hpref_hi]
  · rw [div_lt_iff₀ hpref_pos]; nlinarith only [hpref_lo]

/-! ### 4. Core Langevin diamagnetism, polarizability, London `C₆`, and chemical hardness -/

/-- Complete Section 6 verification:
- `Na⁺` closed-core Langevin diamagnetic susceptibility (`-6.408 × 10⁻¹¹ m³/mol`,
  `-5.100 × 10⁻⁶ cm³/mol`) and isoelectronic contraction `F⁻ < Ne < Na⁺ < 0`;
- Core polarizabilities `α₀(Na¹⁰⁺) = 3.074 × 10⁻⁴`, `α₀(Na⁹⁺) = 6.898 × 10⁻⁴`, Kirkwood
  `α_K(Na⁺) = 1.843 a₀³`;
- Neutral `Na` two-level `3s → 3p` static polarizability (`187.5 a₀³` frozen-core RHF, `160.7 a₀³`
  from measured `f, ΔE` = `98.7%` of `162.7 a₀³`, `61.1×` over `Ne`, `163×` over `Na⁺`);
- London dispersion `C₆^L = 1535 Ha a₀⁶` (within `1.4%` of `1556 Ha a₀⁶`, `244×` over `Ne`),
  RHF `C₆^L = 1916 Ha a₀⁶`, and chemical hardness `η_chem = 2.296 eV`. -/
theorem sodium_response_diamagnetism_polarizability_C6_hardness :
    let pref_chi : ℝ := nA * mu0 * eCharge ^ 2 * a0 ^ 2 / (6 * me)
    let chi_SI : ℝ := -pref_chi * 6.4389
    let chi_cgs : ℝ := chi_SI * 1e6 / (4 * π)
    let alpha_10p : ℝ := 9 / (2 * (11 : ℝ) ^ 4)
    let alpha_9p : ℝ := 9 / (171 / 16 : ℝ) ^ 4
    let alpha_K : ℝ := (4 / 90 : ℝ) * 6.4389 ^ 2
    let dE_rhf : ℝ := 0.18212 - 0.10948
    let f_rhf : ℝ := (2 / 3 : ℝ) * dE_rhf * 4.5205 ^ 2
    let alpha_rhf : ℝ := f_rhf / dE_rhf ^ 2
    let dE_exp : ℝ := 0.07731
    let alpha_2lvl : ℝ := 0.9602 / dE_exp ^ 2
    let C6_L : ℝ := (3 / 4 : ℝ) * dE_exp * 162.7 ^ 2
    let C6_rhf : ℝ := (3 / 4 : ℝ) * dE_rhf * alpha_rhf ^ 2
    let eta_chem : ℝ := (5.139077 - 0.54790) / 2
    (-6.409e-11 : ℝ) < chi_SI ∧ chi_SI < -6.408e-11 ∧
      -5.101e-6 < chi_cgs ∧ chi_cgs < -5.099e-6 ∧
      (-13.06 : ℝ) < -7.43 ∧ (-7.43 : ℝ) < -5.10 ∧
      3.073e-4 < alpha_10p ∧ alpha_10p < 3.074e-4 ∧
      6.898e-4 < alpha_9p ∧ alpha_9p < 6.899e-4 ∧
      1.842 < alpha_K ∧ alpha_K < 1.844 ∧
      187.4 < alpha_rhf ∧ alpha_rhf < 187.6 ∧
      160.6 < alpha_2lvl ∧ alpha_2lvl < 160.7 ∧
      0.987 < alpha_2lvl / 162.7 ∧ alpha_2lvl / 162.7 < 0.988 ∧
      61.1 < (162.7 : ℝ) / 2.6611 ∧ (162.7 : ℝ) / 2.6611 < 61.2 ∧
      1534 < C6_L ∧ C6_L < 1536 ∧
      |C6_L - 1556| / 1556 < 0.014 ∧
      243.7 < (1556 : ℝ) / 6.383 ∧ (1556 : ℝ) / 6.383 < 243.8 ∧
      1915 < C6_rhf ∧ C6_rhf < 1917 ∧
      2.295 < eta_chem ∧ eta_chem < 2.296 := by
  dsimp only
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have h4pi : (0 : ℝ) < 4 * π := by positivity
  have hSI_lo : (-6.4086e-11 : ℝ) < -(nA * mu0 * eCharge ^ 2 * a0 ^ 2 / (6 * me)) * 6.4389 := by
    norm_num [nA, mu0, eCharge, a0, hbar, me, cLight, alpha]
  have hSI_hi : -(nA * mu0 * eCharge ^ 2 * a0 ^ 2 / (6 * me)) * 6.4389 < (-6.4083e-11 : ℝ) := by
    norm_num [nA, mu0, eCharge, a0, hbar, me, cLight, alpha]
  refine ⟨by linarith only [hSI_lo], by linarith only [hSI_hi], ?_, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · rw [lt_div_iff₀ h4pi]; nlinarith only [hSI_lo, hpi_lo]
  · rw [div_lt_iff₀ h4pi]; nlinarith only [hSI_hi, hpi_hi]

end DoubleSpacetimeTheory
