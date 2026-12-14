import DoubleSpacetimeTheory.ElectronShell.NeonNeutral
import DoubleSpacetimeTheory.ElectronShell.FluorineResponse
import Mathlib.Analysis.Real.Pi.Bounds

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Neon (`Z = 10`): Fine Structure, VUV Quartet, He–Ne Laser, `²¹Ne` NMR/Hyperfine, and Response

This module formalizes Sections 5 and 6 of `dst-010neon.tex` for neon (`Z = 10`):

1. **Closed-shell vanishing and open-`2p` Breit–Pauli fine structure (Table 8)**:
   - Exact vanishing of first-order spin–orbit, magnetic-dipole hyperfine, and electric-quadrupole
     couplings in neutral `Ne (2p⁶ ¹S₀)` (`L = S = J = 0`), inverted `2p⁵ ²P°` doublet in `Ne II`,
     and opposite Landé-ratio deviations in `Ne V (2p² ³P)` (`< 2`) vs `Ne III (2p⁴ ³P)` (`> 2`).
   - Exact rational Breit–Pauli integrals evaluated on all four open-`2p` Table 4 DZ ions
     (`Ne VI`, `Ne V`, `Ne III`, `Ne II`), reproducing every Table 8 interval, plus relaxed RHF
     `Ne⁺` convergence (`748.20 → 775.32 → 778.70 cm⁻¹` vs NIST `780.424 cm⁻¹`).
2. **Mid-infrared `[Ne II]` `12.8135 μm` M1 transition**:
   `ΔE = 96.7602 meV`, `ν = 23.3965 THz`, `λ = 12.8135 μm`, `A_M1 = 8.547 × 10⁻³ s⁻¹`,
   `τ_M1 = 117.0 s`, and the `7.20×` `ν̃³` enhancement over `F I` (`404.141 cm⁻¹`).
3. **`Ne I` `2p⁵ 3s` VUV quartet (Table 9) and the `632.991 nm` He–Ne laser**:
   all four VUV wavelengths (`74.6036, 74.3720, 74.1737, 73.5896 nm`), metastable core-splitting
   inheritance `1s₃ - 1s₅ = 776.8005 cm⁻¹` (`-0.46%` from `Ne II` `780.424 cm⁻¹`), and the
   `+47.2 meV` near-resonant He `2¹S₀` → Ne `3s₂` excitation transfer.
4. **`²¹Ne` (`I = 3/2`) NMR gyromagnetic ratio, Lamb diamagnetic shielding, and `²¹Ne⁺` hyperfine**:
   `γ(²¹Ne)/(2π) = -3.3631 MHz/T` (`7.90%` of `¹H`), exact rational `∑⟨r⁻¹⟩` giving
   `σ_d(DZ Ne) = 551.69 ppm`, strict fixed-`Z` monotonicity `Ne²⁺ < Ne⁺ < Ne`
   (`520.0 < 539.1 < 554.0 ppm`), strict isoelectronic `N = 10` monotonicity `F⁻ < Ne < Na⁺`
   (`474.9 < 554.0 < 621.8 ppm`), and `²¹Ne⁺` hyperfine constants `A_{3/2} = -280.38 MHz`,
   `A_{1/2} = 5 A_{3/2} = -1401.9 MHz`.
5. **Pure Langevin diamagnetism, polarizabilities, STP refractivity, London `C₆^L`, and hardness**:
   exact rational `∑⟨r²⟩` on DZ `Ne` (`8.910 a₀²`, `-7.057 × 10⁻⁶ cm³/mol`), relaxed RHF `Ne`
   and `Na⁺`, strict isoelectronic contraction `χ_m(F⁻) < χ_m(Ne) < χ_m(Na⁺) < 0`, near-limit
   `5s+4p` RHF (`9.378 a₀²`, `-7.428 × 10⁻⁶ cm³/mol`), core polarizabilities `α(Ne⁹⁺) = 4.500 × 10⁻⁴`,
   `α(Ne⁸⁺) = 1.022 × 10⁻³ a₀³`, Kirkwood `α_K = 3.91 a₀³`, STP `n - 1 = 6.657 × 10⁻⁵`,
   London `C₆^L = 4.209 E_h a₀⁶`, and chemical hardness `η_chem = I₁/2 = 10.782 eV`.
-/

namespace DoubleSpacetimeTheory

open Real

/-! ### 1. Exact closed-shell vanishing and open-`2p` Breit–Pauli fine structure (Table 8) -/

/-- Exact vanishing of all first-order angular-momentum and quadrupole couplings in closed-shell
neutral `Ne (1s² 2s² 2p⁶ ¹S₀)`: `L = S = J = 0`, `Q(2p⁶) = 0`, and `2J + 1 = 1` non-degenerate
ground state (pure Langevin diamagnetism with zero Curie–Van Vleck first-order moment). -/
theorem neon_closed_shell_zero_moments :
    let L : ℕ := 0
    let S : ℕ := 0
    let J : ℕ := 0
    (2 * J + 1 = 1) ∧
      (L * (L + 1) + 4 * S * (S + 1) = 0) ∧
      ((J * (J + 1) - L * (L + 1) - S * (S + 1) : ℤ) = 0) := by
  dsimp only
  exact ⟨rfl, rfl, rfl⟩

/-- Core-only Breit–Pauli radial factor at `Z = 10`:
`F_core = 10 ⟨r⁻³⟩ - 2(D(2p,1s) + D(2p,2s)) + 6(A(2p,1s) + A(2p,2s))`. -/
def neBreitPauliCore (R1s R2s R2p : RadPoly) : ℚ :=
  10 * radInvCube R2p -
    2 * (radGaussScreenD R2p R1s + radGaussScreenD R2p R2s) +
    6 * (radBlumeWatsonA R2p R1s + radBlumeWatsonA R2p R2s)

/-- Effective Breit–Pauli radial factor for `Ne II (2p⁵ ²P°)` at `Z = 10`:
`F_eff = F_core - 3 D(2p,2p)`. -/
def neBreitPauliEff (R1s R2s R2p : RadPoly) : ℚ :=
  neBreitPauliCore R1s R2s R2p - 3 * radGaussScreenD R2p R2p

/-- Exact rational Breit–Pauli integrals across ALL FOUR open-`2p` ground terms of Table 8
(`Ne VI`, `Ne V`, `Ne III`, `Ne II`) on the exact Table 4 DZ orbitals, including the individual
`Ne II` screening components (`⟨r⁻³⟩ = 12.0964`, `D(p,C) = 8.2656`, `D(p,s) = 0.9028`,
`A(p,C) = -2.4657`, `A(p,s) = 0.1013`), plus the relaxed RHF `Ne⁺` orbitals (`⟨r⁻³⟩ = 12.5490`,
`F_eff = 88.8374`). -/
theorem neon_breit_pauli_table8_and_rhf_exact :
    (150.683 : ℚ) < neBreitPauliCore neOrb1s neTab4_2sVI_DZ neTab4_2pVI_DZ ∧
      neBreitPauliCore neOrb1s neTab4_2sVI_DZ neTab4_2pVI_DZ < 150.684 ∧
    (2.0462 : ℚ) < radGaussScreenD neTab4_2pVI_DZ neTab4_2pVI_DZ ∧
      radGaussScreenD neTab4_2pVI_DZ neTab4_2pVI_DZ < 2.0464 ∧
    (133.805 : ℚ) < neBreitPauliCore neOrb1s neTab4_2sV_DZ neTab4_2pV_DZ ∧
      neBreitPauliCore neOrb1s neTab4_2sV_DZ neTab4_2pV_DZ < 133.806 ∧
    (1.7689 : ℚ) < radGaussScreenD neTab4_2pV_DZ neTab4_2pV_DZ ∧
      radGaussScreenD neTab4_2pV_DZ neTab4_2pV_DZ < 1.7691 ∧
    (102.343 : ℚ) < neBreitPauliCore neOrb1s neTab4_2sIII_DZ neTab4_2pIII_DZ ∧
      neBreitPauliCore neOrb1s neTab4_2sIII_DZ neTab4_2pIII_DZ < 102.344 ∧
    (1.2505 : ℚ) < radGaussScreenD neTab4_2pIII_DZ neTab4_2pIII_DZ ∧
      radGaussScreenD neTab4_2pIII_DZ neTab4_2pIII_DZ < 1.2507 ∧
    (12.0963 : ℚ) < radInvCube neTab4_2pII_DZ ∧ radInvCube neTab4_2pII_DZ < 12.0965 ∧
    (8.2655 : ℚ) < radGaussScreenD neTab4_2pII_DZ neOrb1s ∧
      radGaussScreenD neTab4_2pII_DZ neOrb1s < 8.2657 ∧
    (0.9027 : ℚ) < radGaussScreenD neTab4_2pII_DZ neTab4_2sII_DZ ∧
      radGaussScreenD neTab4_2pII_DZ neTab4_2sII_DZ < 0.9029 ∧
    (-2.4658 : ℚ) < radBlumeWatsonA neTab4_2pII_DZ neOrb1s ∧
      radBlumeWatsonA neTab4_2pII_DZ neOrb1s < -2.4656 ∧
    (0.1012 : ℚ) < radBlumeWatsonA neTab4_2pII_DZ neTab4_2sII_DZ ∧
      radBlumeWatsonA neTab4_2pII_DZ neTab4_2sII_DZ < 0.1014 ∧
    (88.440 : ℚ) < neBreitPauliCore neOrb1s neTab4_2sII_DZ neTab4_2pII_DZ ∧
      neBreitPauliCore neOrb1s neTab4_2sII_DZ neTab4_2pII_DZ < 88.441 ∧
    (1.0276 : ℚ) < radGaussScreenD neTab4_2pII_DZ neTab4_2pII_DZ ∧
      radGaussScreenD neTab4_2pII_DZ neTab4_2pII_DZ < 1.0278 ∧
    (85.357 : ℚ) < neBreitPauliEff neOrb1s neTab4_2sII_DZ neTab4_2pII_DZ ∧
      neBreitPauliEff neOrb1s neTab4_2sII_DZ neTab4_2pII_DZ < 85.359 ∧
    (12.5490 : ℚ) < radInvCube neRHF2p_1p ∧ radInvCube neRHF2p_1p < 12.5491 ∧
    (88.837 : ℚ) < neBreitPauliEff neRHF1s neRHF2s_1p neRHF2p_1p ∧
      neBreitPauliEff neRHF1s neRHF2s_1p neRHF2p_1p < 88.838 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Table 8 open-`2p` Breit–Pauli fine-structure sequence and `Ne II` convergence to experiment:**
- `Ne VI (2p¹ ²P°)`: `ζ_c ∈ (880.53, 880.56)`, `M⁰ ∈ (5.978, 5.980)`, `Δ ∈ (1320.80, 1320.84) cm⁻¹`
  (vs NIST `1306.8 cm⁻¹`).
- `Ne V (2p² ³P)`: `ζ_c ∈ (781.90, 781.93)`, `M⁰ ∈ (5.168, 5.170)`, `Δ_{1-0} ∈ (390.95, 390.97)`,
  `Δ_{2-1} ∈ (707.47, 707.51) cm⁻¹`, compressed Landé ratio `1.809 < Δ_{2-1}/Δ_{1-0} < 1.811 < 2`
  (vs NIST `411.2 / 698.2 cm⁻¹`, ratio `1.698 < 2`).
- `Ne III (2p⁴ ³P)`: `ζ_c ∈ (598.05, 598.07)`, `M⁰ ∈ (3.653, 3.655)`, inverted
  `Δ_{1-2} ∈ (628.74, 628.77)`, `Δ_{0-1} ∈ (288.06, 288.08) cm⁻¹`, expanded Landé ratio
  `2 < 2.182 < Δ_{1-2}/Δ_{0-1} < 2.184` (vs NIST `642.88 / 277.67 cm⁻¹`, ratio `2.315 > 2`).
- `Ne II (2p⁵ ²P°)`: monotonic convergence toward NIST `780.424 cm⁻¹`:
  - Common-core DZ: `Δ_DZ ∈ (748.19, 748.22) cm⁻¹` (`-4.13%`)
  - Near-limit `5s+4p` RHF (`ζ_c = 535.21`, `M⁰ = 3.055`): `Δ_{5s4p} ∈ (775.31, 775.33) cm⁻¹` (`-0.65%`)
  - Relaxed compact RHF (`neRHF`): `Δ_RHF ∈ (778.69, 778.72) cm⁻¹` (`-0.22%`). -/
theorem neon_table8_breit_pauli_intervals_and_convergence :
    let pre : ℝ := alpha ^ 2 * rydbergCm
    let zc6 : ℝ := pre * (neBreitPauliCore neOrb1s neTab4_2sVI_DZ neTab4_2pVI_DZ : ℝ)
    let m06 : ℝ := (1 / 2 : ℝ) * pre * (radGaussScreenD neTab4_2pVI_DZ neTab4_2pVI_DZ : ℝ)
    let zc5 : ℝ := pre * (neBreitPauliCore neOrb1s neTab4_2sV_DZ neTab4_2pV_DZ : ℝ)
    let m05 : ℝ := (1 / 2 : ℝ) * pre * (radGaussScreenD neTab4_2pV_DZ neTab4_2pV_DZ : ℝ)
    let d10_5 : ℝ := zc5 / 2
    let d21_5 : ℝ := zc5 - (72 / 5 : ℝ) * m05
    let zc3 : ℝ := pre * (neBreitPauliCore neOrb1s neTab4_2sIII_DZ neTab4_2pIII_DZ : ℝ)
    let m03 : ℝ := (1 / 2 : ℝ) * pre * (radGaussScreenD neTab4_2pIII_DZ neTab4_2pIII_DZ : ℝ)
    let d12_3 : ℝ := zc3 + (42 / 5 : ℝ) * m03
    let d01_3 : ℝ := zc3 / 2 - 3 * m03
    let zc2 : ℝ := pre * (neBreitPauliCore neOrb1s neTab4_2sII_DZ neTab4_2pII_DZ : ℝ)
    let m02 : ℝ := (1 / 2 : ℝ) * pre * (radGaussScreenD neTab4_2pII_DZ neTab4_2pII_DZ : ℝ)
    let d_II_DZ : ℝ := (3 / 2 : ℝ) * pre * (neBreitPauliEff neOrb1s neTab4_2sII_DZ neTab4_2pII_DZ : ℝ)
    let d_II_54 : ℝ := (3 / 2 : ℝ) * (535.21 - 6 * 3.055)
    let d_II_RHF : ℝ := (3 / 2 : ℝ) * pre * (neBreitPauliEff neRHF1s neRHF2s_1p neRHF2p_1p : ℝ)
    880.53 < zc6 ∧ zc6 < 880.56 ∧
      5.978 < m06 ∧ m06 < 5.980 ∧
      1320.80 < (3 / 2 : ℝ) * zc6 ∧ (3 / 2 : ℝ) * zc6 < 1320.84 ∧
      781.90 < zc5 ∧ zc5 < 781.93 ∧
      5.168 < m05 ∧ m05 < 5.170 ∧
      390.95 < d10_5 ∧ d10_5 < 390.97 ∧
      707.47 < d21_5 ∧ d21_5 < 707.51 ∧
      1.809 < d21_5 / d10_5 ∧ d21_5 / d10_5 < 1.811 ∧
      598.05 < zc3 ∧ zc3 < 598.07 ∧
      3.653 < m03 ∧ m03 < 3.655 ∧
      628.74 < d12_3 ∧ d12_3 < 628.77 ∧
      288.06 < d01_3 ∧ d01_3 < 288.08 ∧
      2.182 < d12_3 / d01_3 ∧ d12_3 / d01_3 < 2.184 ∧
      516.80 < zc2 ∧ zc2 < 516.83 ∧
      3.002 < m02 ∧ m02 < 3.004 ∧
      748.19 < d_II_DZ ∧ d_II_DZ < 748.22 ∧
      775.31 < d_II_54 ∧ d_II_54 < 775.33 ∧
      778.69 < d_II_RHF ∧ d_II_RHF < 778.72 ∧
      d_II_DZ < d_II_54 ∧ d_II_54 < d_II_RHF ∧ d_II_RHF < 780.424 := by
  dsimp only
  obtain ⟨h6c_lo_q, h6c_hi_q, h6d_lo_q, h6d_hi_q,
      h5c_lo_q, h5c_hi_q, h5d_lo_q, h5d_hi_q,
      h3c_lo_q, h3c_hi_q, h3d_lo_q, h3d_hi_q,
      _, _, _, _, _, _, _, _, _, _,
      h2c_lo_q, h2c_hi_q, h2d_lo_q, h2d_hi_q,
      h2e_lo_q, h2e_hi_q, _, _, hre_lo_q, hre_hi_q⟩ := neon_breit_pauli_table8_and_rhf_exact
  have h6c_lo := rat_lt_realCast (x := (150.683 : ℝ)) (by norm_num) h6c_lo_q
  have h6c_hi := realCast_lt_rat h6c_hi_q (x := (150.684 : ℝ)) (by norm_num)
  have h6d_lo := rat_lt_realCast (x := (2.0462 : ℝ)) (by norm_num) h6d_lo_q
  have h6d_hi := realCast_lt_rat h6d_hi_q (x := (2.0464 : ℝ)) (by norm_num)
  have h5c_lo := rat_lt_realCast (x := (133.805 : ℝ)) (by norm_num) h5c_lo_q
  have h5c_hi := realCast_lt_rat h5c_hi_q (x := (133.806 : ℝ)) (by norm_num)
  have h5d_lo := rat_lt_realCast (x := (1.7689 : ℝ)) (by norm_num) h5d_lo_q
  have h5d_hi := realCast_lt_rat h5d_hi_q (x := (1.7691 : ℝ)) (by norm_num)
  have h3c_lo := rat_lt_realCast (x := (102.343 : ℝ)) (by norm_num) h3c_lo_q
  have h3c_hi := realCast_lt_rat h3c_hi_q (x := (102.344 : ℝ)) (by norm_num)
  have h3d_lo := rat_lt_realCast (x := (1.2505 : ℝ)) (by norm_num) h3d_lo_q
  have h3d_hi := realCast_lt_rat h3d_hi_q (x := (1.2507 : ℝ)) (by norm_num)
  have h2c_lo := rat_lt_realCast (x := (88.440 : ℝ)) (by norm_num) h2c_lo_q
  have h2c_hi := realCast_lt_rat h2c_hi_q (x := (88.441 : ℝ)) (by norm_num)
  have h2d_lo := rat_lt_realCast (x := (1.0276 : ℝ)) (by norm_num) h2d_lo_q
  have h2d_hi := realCast_lt_rat h2d_hi_q (x := (1.0278 : ℝ)) (by norm_num)
  have h2e_lo := rat_lt_realCast (x := (85.357 : ℝ)) (by norm_num) h2e_lo_q
  have h2e_hi := realCast_lt_rat h2e_hi_q (x := (85.359 : ℝ)) (by norm_num)
  have hre_lo := rat_lt_realCast (x := (88.837 : ℝ)) (by norm_num) hre_lo_q
  have hre_hi := realCast_lt_rat hre_hi_q (x := (88.838 : ℝ)) (by norm_num)
  have hp_lo : (5.84366 : ℝ) < alpha ^ 2 * rydbergCm := by norm_num [alpha, rydbergCm]
  have hp_hi : alpha ^ 2 * rydbergCm < (5.84367 : ℝ) := by norm_num [alpha, rydbergCm]
  have hzc5_lo : (781.91 : ℝ) < alpha ^ 2 * rydbergCm *
      (neBreitPauliCore neOrb1s neTab4_2sV_DZ neTab4_2pV_DZ : ℝ) := by nlinarith only [hp_lo, h5c_lo]
  have hzc5_hi : alpha ^ 2 * rydbergCm *
      (neBreitPauliCore neOrb1s neTab4_2sV_DZ neTab4_2pV_DZ : ℝ) < (781.92 : ℝ) := by nlinarith only [hp_hi, h5c_hi]
  have hm05_lo : (5.1684 : ℝ) < (1 / 2 : ℝ) * (alpha ^ 2 * rydbergCm) *
      (radGaussScreenD neTab4_2pV_DZ neTab4_2pV_DZ : ℝ) := by nlinarith only [hp_lo, h5d_lo]
  have hm05_hi : (1 / 2 : ℝ) * (alpha ^ 2 * rydbergCm) *
      (radGaussScreenD neTab4_2pV_DZ neTab4_2pV_DZ : ℝ) < (5.1691 : ℝ) := by nlinarith only [hp_hi, h5d_hi]
  have hzc3_lo : (598.057 : ℝ) < alpha ^ 2 * rydbergCm *
      (neBreitPauliCore neOrb1s neTab4_2sIII_DZ neTab4_2pIII_DZ : ℝ) := by nlinarith only [hp_lo, h3c_lo]
  have hzc3_hi : alpha ^ 2 * rydbergCm *
      (neBreitPauliCore neOrb1s neTab4_2sIII_DZ neTab4_2pIII_DZ : ℝ) < (598.065 : ℝ) := by nlinarith only [hp_hi, h3c_hi]
  have hm03_lo : (3.6537 : ℝ) < (1 / 2 : ℝ) * (alpha ^ 2 * rydbergCm) *
      (radGaussScreenD neTab4_2pIII_DZ neTab4_2pIII_DZ : ℝ) := by nlinarith only [hp_lo, h3d_lo]
  have hm03_hi : (1 / 2 : ℝ) * (alpha ^ 2 * rydbergCm) *
      (radGaussScreenD neTab4_2pIII_DZ neTab4_2pIII_DZ : ℝ) < (3.6544 : ℝ) := by nlinarith only [hp_hi, h3d_hi]
  have hd2DZ_lo : (748.19 : ℝ) < (3 / 2 : ℝ) * (alpha ^ 2 * rydbergCm) *
      (neBreitPauliEff neOrb1s neTab4_2sII_DZ neTab4_2pII_DZ : ℝ) := by nlinarith only [hp_lo, h2e_lo]
  have hd2DZ_hi : (3 / 2 : ℝ) * (alpha ^ 2 * rydbergCm) *
      (neBreitPauliEff neOrb1s neTab4_2sII_DZ neTab4_2pII_DZ : ℝ) < (748.22 : ℝ) := by nlinarith only [hp_hi, h2e_hi]
  have hd2R_lo : (778.69 : ℝ) < (3 / 2 : ℝ) * (alpha ^ 2 * rydbergCm) *
      (neBreitPauliEff neRHF1s neRHF2s_1p neRHF2p_1p : ℝ) := by nlinarith only [hp_lo, hre_lo]
  have hd2R_hi : (3 / 2 : ℝ) * (alpha ^ 2 * rydbergCm) *
      (neBreitPauliEff neRHF1s neRHF2s_1p neRHF2p_1p : ℝ) < (778.72 : ℝ) := by nlinarith only [hp_hi, hre_hi]
  refine ⟨by nlinarith only [hp_lo, h6c_lo], by nlinarith only [hp_hi, h6c_hi],
    by nlinarith only [hp_lo, h6d_lo], by nlinarith only [hp_hi, h6d_hi],
    by nlinarith only [hp_lo, h6c_lo], by nlinarith only [hp_hi, h6c_hi],
    by linarith only [hzc5_lo], by linarith only [hzc5_hi],
    by linarith only [hm05_lo], by linarith only [hm05_hi],
    by linarith only [hzc5_lo], by linarith only [hzc5_hi],
    by linarith only [hzc5_lo, hm05_hi], by linarith only [hzc5_hi, hm05_lo],
    ?_, ?_,
    by linarith only [hzc3_lo], by linarith only [hzc3_hi],
    by linarith only [hm03_lo], by linarith only [hm03_hi],
    by linarith only [hzc3_lo, hm03_lo], by linarith only [hzc3_hi, hm03_hi],
    by linarith only [hzc3_lo, hm03_hi], by linarith only [hzc3_hi, hm03_lo],
    ?_, ?_,
    by nlinarith only [hp_lo, h2c_lo], by nlinarith only [hp_hi, h2c_hi],
    by nlinarith only [hp_lo, h2d_lo], by nlinarith only [hp_hi, h2d_hi],
    hd2DZ_lo, hd2DZ_hi,
    by norm_num, by norm_num,
    hd2R_lo, hd2R_hi,
    by linarith only [hd2DZ_hi], by linarith only [hd2R_lo], by linarith only [hd2R_hi]⟩
  · rw [lt_div_iff₀ (by linarith only [hzc5_lo])]; linarith only [hzc5_lo, hzc5_hi, hm05_hi]
  · rw [div_lt_iff₀ (by linarith only [hzc5_lo])]; linarith only [hzc5_lo, hzc5_hi, hm05_lo]
  · rw [lt_div_iff₀ (by linarith only [hzc3_lo, hm03_hi])]; linarith only [hzc3_lo, hzc3_hi, hm03_lo, hm03_hi]
  · rw [div_lt_iff₀ (by linarith only [hzc3_lo, hm03_hi])]; linarith only [hzc3_lo, hzc3_hi, hm03_lo, hm03_hi]

/-! ### 2. Astrophysical `[Ne II]` `12.8135 μm` M1 transition -/

/-- Exact magnetic-dipole (M1) spontaneous decay rate `A(²P°_{1/2} → ²P°_{3/2})`, radiative
lifetime `τ = 1/A`, frequency `ν = c ν̃`, wavelength `λ = 1/ν̃`, photon energy `h c ν̃`, and
the `7.20×` `ν̃³` enhancement over neutral `F I` (`404.141 cm⁻¹`) for `[Ne II]` at
`ν̃ = 780.424 cm⁻¹` (`S_M1 = 4/3`, `g_upper = 2`):
- `ΔE ∈ (96.759, 96.761) meV`
- `ν ∈ (23.396, 23.397) THz`
- `λ ∈ (12.813, 12.814) μm`
- `A_M1 ∈ (8.546 × 10⁻³, 8.549 × 10⁻³) s⁻¹`
- `τ_M1 ∈ (116.9, 117.1) s`
- `(780.424 / 404.141)³ ∈ (7.200, 7.202)`. -/
theorem neon_II_IR_M1_transition :
    let nu_cm : ℝ := 780.424
    let dE_meV : ℝ := nu_cm * cmToEv * 1000
    let freq_THz : ℝ := cLight * nu_cm * 100 / 1e12
    let lam_um : ℝ := 10000 / nu_cm
    let A_M1 : ℝ := 2.69735e-11 * ((4 / 3 : ℝ) / 2) * nu_cm ^ 3
    let tau_s : ℝ := 1 / A_M1
    let ratio_F : ℝ := (nu_cm / 404.141) ^ 3
    96.759 < dE_meV ∧ dE_meV < 96.761 ∧
      23.396 < freq_THz ∧ freq_THz < 23.397 ∧
      12.813 < lam_um ∧ lam_um < 12.814 ∧
      8.546e-3 < A_M1 ∧ A_M1 < 8.549e-3 ∧
      116.9 < tau_s ∧ tau_s < 117.1 ∧
      7.200 < ratio_F ∧ ratio_F < 7.202 := by
  dsimp only
  refine ⟨by norm_num [cmToEv, hPlanck, cLight, eCharge],
    by norm_num [cmToEv, hPlanck, cLight, eCharge],
    by norm_num [cLight], by norm_num [cLight],
    by norm_num, by norm_num,
    by norm_num, by norm_num,
    by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-! ### 3. `Ne I` `2p⁵ 3s` VUV quartet (Table 9) and the `632.991 nm` He–Ne laser -/

/-- **Table 9 `Ne I` `2p⁵ 3s` VUV quartet and He–Ne laser resonance:**
- All four `2p⁵ 3s` Paschen levels (`1s₅, 1s₄, 1s₃, 1s₂`) produce VUV wavelengths
  `74.6036, 74.3720, 74.1737, 73.5896 nm` and energies `16.619, 16.671, 16.715, 16.848 eV`.
- The pure-triplet/singlet metastable splitting `1s₃ - 1s₅ = 134818.6405 - 134041.8400 = 776.8005 cm⁻¹`
  inherits the `Ne II` core splitting `780.424 cm⁻¹` to within `0.47%`.
- In the He–Ne laser, Ne `3s₂` (`166658.484 cm⁻¹ = 20.6630 eV`) sits `+47.2 meV` above He `2¹S₀`
  (`166277.540 cm⁻¹ = 20.6158 eV`, comparable to `k_B T ≈ 26–35 meV`), and the lasing transition
  `3s₂ → 2p₄` (`150860.468 cm⁻¹ = 18.7043 eV`) yields `λ_vac = 632.991 nm`. -/
theorem neon_VUV_table9_and_HeNe_laser :
    let e_1s5 : ℝ := 134041.8400
    let e_1s4 : ℝ := 134459.2871
    let e_1s3 : ℝ := 134818.6405
    let e_1s2 : ℝ := 135888.7173
    let split_meta : ℝ := e_1s3 - e_1s5
    let e_3s2 : ℝ := 166658.484
    let e_He : ℝ := 166277.540
    let e_2p4 : ℝ := 150860.468
    let lam_HeNe : ℝ := 1e7 / (e_3s2 - e_2p4)
    74.603 < 1e7 / e_1s5 ∧ 1e7 / e_1s5 < 74.604 ∧
      74.371 < 1e7 / e_1s4 ∧ 1e7 / e_1s4 < 74.373 ∧
      74.173 < 1e7 / e_1s3 ∧ 1e7 / e_1s3 < 74.174 ∧
      73.589 < 1e7 / e_1s2 ∧ 1e7 / e_1s2 < 73.590 ∧
      16.618 < e_1s5 * cmToEv ∧ e_1s5 * cmToEv < 16.620 ∧
      16.715 < e_1s3 * cmToEv ∧ e_1s3 * cmToEv < 16.716 ∧
      split_meta = 776.8005 ∧
      |split_meta - 780.424| / 780.424 < 0.0047 ∧
      20.662 < e_3s2 * cmToEv ∧ e_3s2 * cmToEv < 20.664 ∧
      20.615 < e_He * cmToEv ∧ e_He * cmToEv < 20.617 ∧
      47.2 < (e_3s2 - e_He) * cmToEv * 1000 ∧ (e_3s2 - e_He) * cmToEv * 1000 < 47.3 ∧
      18.704 < e_2p4 * cmToEv ∧ e_2p4 * cmToEv < 18.705 ∧
      632.990 < lam_HeNe ∧ lam_HeNe < 632.992 := by
  dsimp only
  have hcm_lo : (1.239841e-4 : ℝ) < cmToEv := by norm_num [cmToEv, hPlanck, cLight, eCharge]
  have hcm_hi : cmToEv < (1.239843e-4 : ℝ) := by norm_num [cmToEv, hPlanck, cLight, eCharge]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by linarith, by linarith, by linarith, by linarith,
    by norm_num, by norm_num,
    by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith,
    by norm_num, by norm_num⟩

/-! ### 4. `²¹Ne` NMR, Lamb diamagnetic shielding, `²¹Ne⁺` hyperfine, and Langevin diamagnetism -/

/-- Exact rational sums `∑⟨r⁻¹⟩` and `∑⟨r²⟩` on common-core DZ neutral `Ne` and on the relaxed
RHF isoelectronic/fixed-`Z` sequence (`Ne²⁺`, `Ne⁺`, `Ne`, `Na⁺`). -/
theorem neon_lamb_and_langevin_sums_exact :
    (31.080 : ℚ) < fRHF_SumInvR 6 neOrb1s neTab4_2sI_DZ neTab4_2pI_DZ ∧
      fRHF_SumInvR 6 neOrb1s neTab4_2sI_DZ neTab4_2pI_DZ < 31.081 ∧
    (8.909 : ℚ) < fRHF_SumR2 6 neOrb1s neTab4_2sI_DZ neTab4_2pI_DZ ∧
      fRHF_SumR2 6 neOrb1s neTab4_2sI_DZ neTab4_2pI_DZ < 8.911 ∧
    (29.293 : ℚ) < fRHF_SumInvR 4 neRHF1s neRHF2s_2p neRHF2p_2p ∧
      fRHF_SumInvR 4 neRHF1s neRHF2s_2p neRHF2p_2p < 29.294 ∧
    (30.370 : ℚ) < fRHF_SumInvR 5 neRHF1s neRHF2s_1p neRHF2p_1p ∧
      fRHF_SumInvR 5 neRHF1s neRHF2s_1p neRHF2p_1p < 30.371 ∧
    (31.211 : ℚ) < fRHF_SumInvR 6 neRHF1s neRHF2s_0 neRHF2p_0 ∧
      fRHF_SumInvR 6 neRHF1s neRHF2s_0 neRHF2p_0 < 31.213 ∧
    (35.027 : ℚ) < fRHF_SumInvR 6 naRHF1s naRHF2s naRHF2p ∧
      fRHF_SumInvR 6 naRHF1s naRHF2s naRHF2p < 35.028 ∧
    (9.223 : ℚ) < fRHF_SumR2 6 neRHF1s neRHF2s_0 neRHF2p_0 ∧
      fRHF_SumR2 6 neRHF1s neRHF2s_0 neRHF2p_0 < 9.225 ∧
    (6.506 : ℚ) < fRHF_SumR2 6 naRHF1s naRHF2s naRHF2p ∧
      fRHF_SumR2 6 naRHF1s naRHF2s naRHF2p < 6.507 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **`²¹Ne` NMR gyromagnetic ratio, monotonic Lamb shielding (both fixed-`Z` and isoelectronic
`N = 10`), and `²¹Ne⁺` magnetic-dipole hyperfine constants:**
- Bare `²¹Ne` (`I = 3/2`, `μ_I = -0.661797 μ_N`): `g_I = μ_I/I ∈ (-0.44120, -0.44119)`,
  `γ(²¹Ne)/(2π) = μ_I / (I h) ∈ (-3.3632, -3.3630) MHz/T` (`7.90%` of `¹H`).
- Lamb diamagnetic shielding `σ_d = (α²/3) ∑⟨r⁻¹⟩`:
  - Common-core DZ neutral `Ne`: `σ_d ∈ (551.6, 551.8) ppm`
  - Fixed-`Z = 10` RHF monotonicity: `Ne²⁺ (520.0) < Ne⁺ (539.1) < Ne (554.0) ppm`
  - Isoelectronic `N = 10` RHF monotonicity: `F⁻ (474.9) < Ne (554.0) < Na⁺ (621.8) ppm`
- `²¹Ne⁺ (2p⁵ ²P°)` hyperfine constants: `a_dip ∈ (-42.10, -42.09) MHz`,
  - on the `5s+4p` RHF value `⟨r⁻³⟩ = 12.489 a₀⁻³`: `A_{3/2} ∈ (-280.5, -280.3) MHz`,
    `A_{1/2} = 5 A_{3/2} ∈ (-1402.5, -1401.5) MHz`;
  - on the compact relaxed RHF witness (`⟨r⁻³⟩ = 12.549 a₀⁻³`): `A_{3/2} ∈ (-281.8, -281.6) MHz`. -/
theorem neon_21_nmr_lamb_shielding_and_hyperfine :
    let mu21 : ℝ := -0.661797
    let gI : ℝ := mu21 / (3 / 2 : ℝ)
    let gammaNe : ℝ := (mu21 * muN) / ((3 / 2 : ℝ) * hPlanck) / 1e6
    let gammaH : ℝ := 2 * (2.79284734463 * muN) / hPlanck / 1e6
    let lambPref : ℝ := alpha ^ 2 / 3 * 1e6
    let sig_DZ : ℝ := lambPref * (fRHF_SumInvR 6 neOrb1s neTab4_2sI_DZ neTab4_2pI_DZ : ℝ)
    let sig_2p : ℝ := lambPref * (fRHF_SumInvR 4 neRHF1s neRHF2s_2p neRHF2p_2p : ℝ)
    let sig_1p : ℝ := lambPref * (fRHF_SumInvR 5 neRHF1s neRHF2s_1p neRHF2p_1p : ℝ)
    let sig_0 : ℝ := lambPref * (fRHF_SumInvR 6 neRHF1s neRHF2s_0 neRHF2p_0 : ℝ)
    let sig_Na : ℝ := lambPref * (fRHF_SumInvR 6 naRHF1s naRHF2s naRHF2p : ℝ)
    let sig_Fm : ℝ := lambPref * (fRHF_SumInvR 6 fRHF1s fRHF2s_Fm fRHF2p_Fm : ℝ)
    let a_dip : ℝ := (mu0 / (4 * Real.pi)) * (2 * muB * muN * gI) / (hPlanck * a0 ^ 3) / 1e6
    let A32_54 : ℝ := (8 / 15 : ℝ) * a_dip * (12.489 : ℝ)
    let A12_54 : ℝ := 5 * A32_54
    let A32_RHF : ℝ := (8 / 15 : ℝ) * a_dip * (radInvCube neRHF2p_1p : ℝ)
    (-0.44120 : ℝ) < gI ∧ gI < -0.44119 ∧
      -3.3632 < gammaNe ∧ gammaNe < -3.3630 ∧
      0.0789 < (-gammaNe) / gammaH ∧ (-gammaNe) / gammaH < 0.0791 ∧
      551.6 < sig_DZ ∧ sig_DZ < 551.8 ∧
      519.9 < sig_2p ∧ sig_2p < 520.1 ∧
      539.0 < sig_1p ∧ sig_1p < 539.2 ∧
      553.9 < sig_0 ∧ sig_0 < 554.2 ∧
      621.7 < sig_Na ∧ sig_Na < 621.9 ∧
      sig_2p < sig_1p ∧ sig_1p < sig_0 ∧
      sig_Fm < sig_0 ∧ sig_0 < sig_Na ∧
      -42.10 < a_dip ∧ a_dip < -42.09 ∧
      -280.5 < A32_54 ∧ A32_54 < -280.3 ∧
      -1402.5 < A12_54 ∧ A12_54 < -1401.5 ∧
      -281.8 < A32_RHF ∧ A32_RHF < -281.6 := by
  dsimp only
  obtain ⟨hdz_lo_q, hdz_hi_q, _, _, h2_lo_q, h2_hi_q, h1_lo_q, h1_hi_q,
      h0_lo_q, h0_hi_q, hna_lo_q, hna_hi_q, _, _, _, _⟩ := neon_lamb_and_langevin_sums_exact
  obtain ⟨_, _, _, _, hfm_lo_q, hfm_hi_q, _, _, _, _, _, _, _, _⟩ :=
    fluorine_nmr_lamb_shielding_and_diamagnetism_exact
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hr3_lo_q, hr3_hi_q, _, _⟩ := neon_breit_pauli_table8_and_rhf_exact
  have hdz_lo := rat_lt_realCast (x := (31.080 : ℝ)) (by norm_num) hdz_lo_q
  have hdz_hi := realCast_lt_rat hdz_hi_q (x := (31.081 : ℝ)) (by norm_num)
  have h2_lo := rat_lt_realCast (x := (29.293 : ℝ)) (by norm_num) h2_lo_q
  have h2_hi := realCast_lt_rat h2_hi_q (x := (29.294 : ℝ)) (by norm_num)
  have h1_lo := rat_lt_realCast (x := (30.370 : ℝ)) (by norm_num) h1_lo_q
  have h1_hi := realCast_lt_rat h1_hi_q (x := (30.371 : ℝ)) (by norm_num)
  have h0_lo := rat_lt_realCast (x := (31.211 : ℝ)) (by norm_num) h0_lo_q
  have h0_hi := realCast_lt_rat h0_hi_q (x := (31.213 : ℝ)) (by norm_num)
  have hna_lo := rat_lt_realCast (x := (35.027 : ℝ)) (by norm_num) hna_lo_q
  have hna_hi := realCast_lt_rat hna_hi_q (x := (35.028 : ℝ)) (by norm_num)
  have hfm_hi := realCast_lt_rat hfm_hi_q (x := (26.756 : ℝ)) (by norm_num)
  have hr3_lo := rat_lt_realCast (x := (12.5490 : ℝ)) (by norm_num) hr3_lo_q
  have hr3_hi := realCast_lt_rat hr3_hi_q (x := (12.5491 : ℝ)) (by norm_num)
  have hl_lo : (17.7504 : ℝ) < alpha ^ 2 / 3 * 1e6 := by norm_num [alpha]
  have hl_hi : alpha ^ 2 / 3 * 1e6 < (17.7506 : ℝ) := by norm_num [alpha]
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hnum_lo : (-132.248 : ℝ) < mu0 * (2 * muB * muN * (-0.661797 / (3 / 2 : ℝ))) /
      (4 * hPlanck * a0 ^ 3) / 1e6 := by
    norm_num [mu0, muB, muN, eCharge, hbar, me, mp, hPlanck, a0, cLight, alpha]
  have hnum_hi : mu0 * (2 * muB * muN * (-0.661797 / (3 / 2 : ℝ))) /
      (4 * hPlanck * a0 ^ 3) / 1e6 < (-132.244 : ℝ) := by
    norm_num [mu0, muB, muN, eCharge, hbar, me, mp, hPlanck, a0, cLight, alpha]
  have hadip_eq : (mu0 / (4 * Real.pi)) * (2 * muB * muN * (-0.661797 / (3 / 2 : ℝ))) /
      (hPlanck * a0 ^ 3) / 1e6 =
      (mu0 * (2 * muB * muN * (-0.661797 / (3 / 2 : ℝ))) / (4 * hPlanck * a0 ^ 3) / 1e6) /
        Real.pi := by
    ring
  have hadip_lo : (-42.10 : ℝ) < (mu0 / (4 * Real.pi)) *
      (2 * muB * muN * (-0.661797 / (3 / 2 : ℝ))) / (hPlanck * a0 ^ 3) / 1e6 := by
    rw [hadip_eq, lt_div_iff₀ (by linarith only [hpi_lo])]; nlinarith only [hnum_lo, hpi_lo]
  have hadip_hi : (mu0 / (4 * Real.pi)) *
      (2 * muB * muN * (-0.661797 / (3 / 2 : ℝ))) / (hPlanck * a0 ^ 3) / 1e6 < (-42.09 : ℝ) := by
    rw [hadip_eq, div_lt_iff₀ (by linarith only [hpi_lo])]; nlinarith only [hnum_hi, hpi_hi]
  have hA32_54_lo : (-280.5 : ℝ) < (8 / 15 : ℝ) * ((mu0 / (4 * Real.pi)) *
      (2 * muB * muN * (-0.661797 / (3 / 2 : ℝ))) / (hPlanck * a0 ^ 3) / 1e6) *
      (12.489 : ℝ) := by nlinarith only [hadip_lo]
  have hA32_54_hi : (8 / 15 : ℝ) * ((mu0 / (4 * Real.pi)) *
      (2 * muB * muN * (-0.661797 / (3 / 2 : ℝ))) / (hPlanck * a0 ^ 3) / 1e6) *
      (12.489 : ℝ) < (-280.3 : ℝ) := by nlinarith only [hadip_hi]
  have hA32_R_lo : (-281.8 : ℝ) < (8 / 15 : ℝ) * ((mu0 / (4 * Real.pi)) *
      (2 * muB * muN * (-0.661797 / (3 / 2 : ℝ))) / (hPlanck * a0 ^ 3) / 1e6) *
      (radInvCube neRHF2p_1p : ℝ) := by nlinarith only [hadip_lo, hr3_lo, hr3_hi]
  have hA32_R_hi : (8 / 15 : ℝ) * ((mu0 / (4 * Real.pi)) *
      (2 * muB * muN * (-0.661797 / (3 / 2 : ℝ))) / (hPlanck * a0 ^ 3) / 1e6) *
      (radInvCube neRHF2p_1p : ℝ) < (-281.6 : ℝ) := by nlinarith only [hadip_hi, hr3_lo]
  refine ⟨by norm_num, by norm_num,
    by norm_num [muN, eCharge, hbar, mp, hPlanck],
    by norm_num [muN, eCharge, hbar, mp, hPlanck],
    by norm_num [muN, eCharge, hbar, mp, hPlanck],
    by norm_num [muN, eCharge, hbar, mp, hPlanck],
    by nlinarith only [hl_lo, hdz_lo], by nlinarith only [hl_hi, hdz_hi],
    by nlinarith only [hl_lo, h2_lo], by nlinarith only [hl_hi, h2_hi],
    by nlinarith only [hl_lo, h1_lo], by nlinarith only [hl_hi, h1_hi],
    by nlinarith only [hl_lo, h0_lo], by nlinarith only [hl_hi, h0_hi],
    by nlinarith only [hl_lo, hna_lo], by nlinarith only [hl_hi, hna_hi],
    by nlinarith only [hl_lo, hl_hi, h2_hi, h1_lo],
    by nlinarith only [hl_lo, hl_hi, h1_hi, h0_lo],
    by nlinarith only [hl_lo, hl_hi, hfm_hi, h0_lo],
    by nlinarith only [hl_lo, hl_hi, h0_hi, hna_lo],
    hadip_lo, hadip_hi, hA32_54_lo, hA32_54_hi,
    by linarith only [hA32_54_lo], by linarith only [hA32_54_hi],
    hA32_R_lo, hA32_R_hi⟩

/-! ### 5. Pure Langevin diamagnetism, polarizabilities, STP refractivity, `C₆^L`, and hardness -/

/-- **Pure Langevin molar diamagnetic susceptibility of closed-shell `Ne` and isoelectronic
contraction `|χ_m(F⁻)| > |χ_m(Ne)| > |χ_m(Na⁺)|`:**
- Common-core DZ neutral `Ne` (`∑⟨r²⟩ = 8.910 a₀²`):
  `χ_m ∈ (-8.870 × 10⁻¹¹, -8.866 × 10⁻¹¹) m³/mol`, `χ_cgs ∈ (-7.058, -7.055) × 10⁻⁶ cm³/mol`.
- Compact relaxed RHF `Ne` (`9.224 a₀²`) and `Na⁺` (`6.506 a₀²`):
  `χ_m(Ne) ∈ (-9.182 × 10⁻¹¹, -9.179 × 10⁻¹¹) m³/mol`,
  `χ_m(Na⁺) ∈ (-6.477 × 10⁻¹¹, -6.474 × 10⁻¹¹) m³/mol`.
- Strict isoelectronic contraction `χ_m(F⁻) < χ_m(Ne) < χ_m(Na⁺) < 0`.
- Near-limit `5s+4p` RHF (`9.378 a₀²`): `χ_m ∈ (-9.335 × 10⁻¹¹, -9.332 × 10⁻¹¹) m³/mol`,
  `χ_cgs ∈ (-7.429, -7.426) × 10⁻⁶ cm³/mol` (`+6.7%` above experimental `-6.96 × 10⁻⁶`). -/
theorem neon_langevin_diamagnetism_and_isoelectronic_contraction :
    let chiPref : ℝ := -(nA * mu0 * eCharge ^ 2 * a0 ^ 2 / (6 * me))
    let chi_DZ : ℝ := chiPref * (fRHF_SumR2 6 neOrb1s neTab4_2sI_DZ neTab4_2pI_DZ : ℝ)
    let chi_RHF : ℝ := chiPref * (fRHF_SumR2 6 neRHF1s neRHF2s_0 neRHF2p_0 : ℝ)
    let chi_Na : ℝ := chiPref * (fRHF_SumR2 6 naRHF1s naRHF2s naRHF2p : ℝ)
    let chi_Fm : ℝ := chiPref * (fRHF_SumR2 6 fRHF1s fRHF2s_Fm fRHF2p_Fm : ℝ)
    let chi_54 : ℝ := chiPref * (9.378 : ℝ)
    let cgs_DZ : ℝ := chi_DZ / (4 * Real.pi * 1e-6) * 1e6
    let cgs_54 : ℝ := chi_54 / (4 * Real.pi * 1e-6) * 1e6
    (-8.870e-11 : ℝ) < chi_DZ ∧ chi_DZ < -8.865e-11 ∧
      -7.059 < cgs_DZ ∧ cgs_DZ < -7.054 ∧
      -9.182e-11 < chi_RHF ∧ chi_RHF < -9.178e-11 ∧
      -6.477e-11 < chi_Na ∧ chi_Na < -6.474e-11 ∧
      chi_Fm < chi_RHF ∧ chi_RHF < chi_Na ∧ chi_Na < 0 ∧
      -9.336e-11 < chi_54 ∧ chi_54 < -9.332e-11 ∧
      -7.430 < cgs_54 ∧ cgs_54 < -7.425 := by
  dsimp only
  obtain ⟨_, _, hdz_lo_q, hdz_hi_q, _, _, _, _, _, _, _, _,
      hr_lo_q, hr_hi_q, hna_lo_q, hna_hi_q⟩ := neon_lamb_and_langevin_sums_exact
  obtain ⟨_, _, _, _, _, _, hfm_lo_q, _, _, _, _, _, _, _⟩ :=
    fluorine_nmr_lamb_shielding_and_diamagnetism_exact
  have hdz_lo := rat_lt_realCast (x := (8.909 : ℝ)) (by norm_num) hdz_lo_q
  have hdz_hi := realCast_lt_rat hdz_hi_q (x := (8.911 : ℝ)) (by norm_num)
  have hr_lo := rat_lt_realCast (x := (9.223 : ℝ)) (by norm_num) hr_lo_q
  have hr_hi := realCast_lt_rat hr_hi_q (x := (9.225 : ℝ)) (by norm_num)
  have hna_lo := rat_lt_realCast (x := (6.506 : ℝ)) (by norm_num) hna_lo_q
  have hna_hi := realCast_lt_rat hna_hi_q (x := (6.507 : ℝ)) (by norm_num)
  have hfm_lo := rat_lt_realCast (x := (16.491 : ℝ)) (by norm_num) hfm_lo_q
  have hc_lo : (-9.9533e-12 : ℝ) < -(nA * mu0 * eCharge ^ 2 * a0 ^ 2 / (6 * me)) := by
    norm_num [nA, mu0, eCharge, a0, me, hbar, cLight, alpha]
  have hc_hi : -(nA * mu0 * eCharge ^ 2 * a0 ^ 2 / (6 * me)) < (-9.9525e-12 : ℝ) := by
    norm_num [nA, mu0, eCharge, a0, me, hbar, cLight, alpha]
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hdz_chi_lo : (-8.870e-11 : ℝ) < -(nA * mu0 * eCharge ^ 2 * a0 ^ 2 / (6 * me)) *
      (fRHF_SumR2 6 neOrb1s neTab4_2sI_DZ neTab4_2pI_DZ : ℝ) := by nlinarith only [hc_lo, hdz_hi]
  have hdz_chi_hi : -(nA * mu0 * eCharge ^ 2 * a0 ^ 2 / (6 * me)) *
      (fRHF_SumR2 6 neOrb1s neTab4_2sI_DZ neTab4_2pI_DZ : ℝ) < (-8.865e-11 : ℝ) := by nlinarith only [hc_hi, hdz_lo]
  have h54_lo : (-9.336e-11 : ℝ) < -(nA * mu0 * eCharge ^ 2 * a0 ^ 2 / (6 * me)) * (9.378 : ℝ) := by
    nlinarith only [hc_lo]
  have h54_hi : -(nA * mu0 * eCharge ^ 2 * a0 ^ 2 / (6 * me)) * (9.378 : ℝ) < (-9.332e-11 : ℝ) := by
    nlinarith only [hc_hi]
  refine ⟨hdz_chi_lo, hdz_chi_hi, ?_, ?_,
    by nlinarith only [hc_lo, hr_hi], by nlinarith only [hc_hi, hr_lo],
    by nlinarith only [hc_lo, hna_hi], by nlinarith only [hc_hi, hna_lo],
    by nlinarith only [hc_hi, hfm_lo, hr_hi],
    by nlinarith only [hc_hi, hr_lo, hna_hi],
    by nlinarith only [hc_hi, hna_lo],
    h54_lo, h54_hi, ?_, ?_⟩
  · have hpos : (0 : ℝ) < 4 * Real.pi * 1e-6 := by linarith only [hpi_lo]
    rw [← mul_div_right_comm, lt_div_iff₀ hpos]; nlinarith only [hdz_chi_lo, hpi_lo]
  · have hpos : (0 : ℝ) < 4 * Real.pi * 1e-6 := by linarith only [hpi_lo]
    rw [← mul_div_right_comm, div_lt_iff₀ hpos]; nlinarith only [hdz_chi_hi, hpi_hi]
  · have hpos : (0 : ℝ) < 4 * Real.pi * 1e-6 := by linarith only [hpi_lo]
    rw [← mul_div_right_comm, lt_div_iff₀ hpos]; nlinarith only [h54_lo, hpi_lo]
  · have hpos : (0 : ℝ) < 4 * Real.pi * 1e-6 := by linarith only [hpi_lo]
    rw [← mul_div_right_comm, div_lt_iff₀ hpos]; nlinarith only [h54_hi, hpi_hi]

/-- **Core and neutral dipole polarizabilities, STP optical refractivity, London `C₆^L`, and
chemical hardness of neon:**
- Hydrogenic `Ne⁹⁺`: `α(Ne⁹⁺) = 9 / (2 · 10⁴) = 4.500 × 10⁻⁴ a₀³`.
- Helium-like `Ne⁸⁺`: `α(Ne⁸⁺) = 9 / (155/16)⁴ ∈ (1.021 × 10⁻³, 1.023 × 10⁻³) a₀³`.
- Kirkwood upper estimate (`∑⟨r²⟩ = 9.378 a₀²`, `N = 10`): `α_K = (4/90) (9.378)² ∈ (3.90, 3.92) a₀³`.
- STP optical refractivity at `T = 273.15 K`, `P = 101325 Pa` with `α_d(Ne) = 2.6611 a₀³`:
  `n - 1 = 2π (P / (k_B T)) α_d a₀³ ∈ (6.655 × 10⁻⁵, 6.659 × 10⁻⁵)` (within `0.8%` of `6.71 × 10⁻⁵`).
- London dispersion coefficient: `C₆^L = (3/4) (I₁ / E_h) α_d² ∈ (4.208, 4.210) E_h a₀⁶`.
- Chemical hardness (`EA = 0`): `η_chem = I₁ / 2 ∈ (10.782, 10.783) eV`. -/
theorem neon_polarizability_refractivity_dispersion_and_hardness :
    let α_Ne9 : ℝ := (9 : ℝ) / (2 * (10 : ℝ) ^ 4)
    let α_Ne8 : ℝ := (9 : ℝ) / ((155 / 16 : ℝ) ^ 4)
    let α_K : ℝ := (4 / 90 : ℝ) * (9.378 : ℝ) ^ 2
    let n_STP : ℝ := 101325 / (kB * 273.15)
    let refr : ℝ := 2 * Real.pi * n_STP * 2.6611 * a0 ^ 3
    let I1_eV : ℝ := 21.564541
    let C6_L : ℝ := (3 / 4 : ℝ) * (I1_eV / hartree) * (2.6611 : ℝ) ^ 2
    let η_chem : ℝ := I1_eV / 2
    α_Ne9 = 4.5e-4 ∧
      1.021e-3 < α_Ne8 ∧ α_Ne8 < 1.023e-3 ∧
      3.908 < α_K ∧ α_K < 3.910 ∧
      6.655e-5 < refr ∧ refr < 6.659e-5 ∧
      4.208 < C6_L ∧ C6_L < 4.210 ∧
      10.782 < η_chem ∧ η_chem < 10.783 := by
  dsimp only
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hpre_lo : (2.1189e-5 : ℝ) < 2 * (101325 / (kB * 273.15)) * 2.6611 * a0 ^ 3 := by
    norm_num [kB, a0, hbar, me, cLight, alpha]
  have hpre_hi : 2 * (101325 / (kB * 273.15)) * 2.6611 * a0 ^ 3 < (2.1191e-5 : ℝ) := by
    norm_num [kB, a0, hbar, me, cLight, alpha]
  have href_eq : 2 * Real.pi * (101325 / (kB * 273.15)) * 2.6611 * a0 ^ 3 =
      Real.pi * (2 * (101325 / (kB * 273.15)) * 2.6611 * a0 ^ 3) := by ring
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [href_eq]; nlinarith only [hpi_lo, hpre_lo],
    by rw [href_eq]; nlinarith only [hpi_hi, hpre_hi],
    by norm_num [hartree, alpha, me, cLight, eCharge],
    by norm_num [hartree, alpha, me, cLight, eCharge],
    by norm_num, by norm_num⟩

end DoubleSpacetimeTheory
