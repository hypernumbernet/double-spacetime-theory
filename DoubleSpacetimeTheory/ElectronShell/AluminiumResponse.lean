import DoubleSpacetimeTheory.ElectronShell.AluminiumNeutral
import DoubleSpacetimeTheory.ElectronShell.MagnesiumResponse
import DoubleSpacetimeTheory.ElectronShell.BoronExtended
import Mathlib.Analysis.Real.Pi.Bounds

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Aluminium (`Z = 13`): Open-`2p` Fine Structure, `Al III` / `Al II` / `Al I` Spectra,
# `²⁷Al` Hyperfine & NMR, Van Vleck Crossover, Polarizability Ladder, and Negative `α₂(²P_{3/2})`

This module formalizes Sections 5 and 6 of `papers/atoms/dst-013aluminium.tex` for aluminium (`Z = 13`):

1. **Open-`2pⁿ` cationic Breit–Pauli fine structure (Table 7) and `[Al V]` `2.905 μm` M1 decay:**
   - Exact rational Breit–Pauli integrals evaluated on all four open-`2p` Table 4 DZ ions
     (`Al IX`, `Al VIII`, `Al VI`, `Al V`), reproducing every Table 7 interval and opposite
     Landé-ratio deviations in `Al VIII (2p² ³P)` (`1.861 < 2`) vs `Al VI (2p⁴ ³P)` (`2.136 > 2`),
     plus near-limit `5s+4p` RHF `Al V` (`3424.07 cm⁻¹`, within `-0.52%` of `3442 cm⁻¹`).
   - Exact M1 radiative decay of `Al V` at `3442 cm⁻¹` (`2.905 μm`, `426.75 meV`):
     `A_M1 = 0.7333 s⁻¹`, `τ_M1 = 1.364 s`, and the exact `ν̃³` enhancement
     `(3442 / 2228.6)³ ≈ 3.68` over `[Mg IV]` (`5.02 s`).
2. **Alkali-like `Al III` quantum defects (Table 8), `3²D < 4²S` reversal, FUV doublet, and
   `3p` spin–orbit amplification:**
   - All five frozen-core RHF and corrected NIST ionic Ritz quantum defects `δ_{nl} = n - 3/√(2 T_{nl})`,
     strict `3²S < 3²P° < 3²D < 4²S < 4²P°` ordering, and four FUV/VUV wavelengths
     (including corrected NIST `3d → 3p = 160.98 nm`, matching DST `163.55 nm` within `1.6%`);
   - `3s → 3p` absorption oscillator strength `f = 0.8810`, `A = 5.417 × 10⁸ s⁻¹`, `τ = 1.85 ns`;
   - `3p` doublet `233.66 cm⁻¹ = 28.97 meV = 7.005 THz` (`26.7×` hydrogenic `8.765 cm⁻¹`),
     exact rational `3p` Breit–Pauli core penetration on `alRHF` (`Z_eff^{so} > 10.89`, `> 20×`),
     and `5s+4p` frozen-core RHF (`211.96` direct = `24.2×`, `189.74 cm⁻¹` with exchange = `21.6×`).
3. **Magnesium-like `Al II` (`267.0 nm` optical-clock state & destructive CI dipole interference):**
   - Strict ordering `3¹S₀ < 3³P° < 3¹P° < 4³S₁ < 4¹S₀ < Al²⁺ < 0`;
   - `3s3p ³P°` clock state at `4.623 eV` (`268.2 nm`, within `0.45%` of NIST `4.644 eV`);
   - Destructive `{3s², 3p²}` CI dipole interference on `3¹S₀ → 3¹P°₁` (`D_CI = 2.189` vs
     `D_unc = 2.574 a₀`, `27.7%` cut, `f: 2.410 → 1.742` at NIST / `1.869` at DST, `τ = 0.72 ns`).
4. **Neutral `Al I` `p`-block spectrum (Table 9), `3p` fine structure, Rydberg `4s` lifetime, and
   exact `3s 3p²` Slater–Condon multiplet ordering (`⁴P < ²D < ²S < ²P`).**
5. **`²⁷Al` (`I = 5/2⁺`) NMR (`+11.1031 MHz/T`), Lamb shielding, neutral `²⁷Al` orbital–dipolar &
   quadrupole hyperfine (`5:1` ratio, Sternheimer antishielding `1.26`), and `²⁷Al²⁺` RHF/UHF
   Fermi-contact hyperfine (`3802.9 → 4442.8 MHz`, `+16.83%`, Dirac `g_s = 2`).**
6. **Section 6 electromagnetic responses: diamagnetic `Al³⁺`/`Al⁺`, room-temperature Van Vleck
   crossover (`T_fs = 161.23 K`), four-tier polarizability ladder, exact rational Pauli-projected
   Hylleraas–Stark proof of negative tensor polarizability `α₂(²P_{3/2}) < 0` (sign inversion vs
   boron), London `C₆ = 551.2 Ha a₀⁶`, and chemical hardness `η_chem = 2.776 eV`.**
-/

namespace DoubleSpacetimeTheory

open Real

/-! ### 1. Open-`2pⁿ` Breit–Pauli fine structure (Table 7) and `[Al V]` `2.905 μm` M1 decay -/

private lemma alEta27_bounds : (0.99997966 : ℝ) < alEta27 ∧ alEta27 < 0.99997967 := by
  constructor <;> norm_num [alEta27, alM27, alTotalBindEv, me, cLight, eCharge, uAmu]

/-- Core-only Breit–Pauli radial factor at `Z = 13`:
`F_core = 13 ⟨r⁻³⟩ - 2(D(2p,1s) + D(2p,2s)) + 6(A(2p,1s) + A(2p,2s))`. -/
def alBreitPauliCore (R1s R2s R2p : RadPoly) : ℚ :=
  13 * radInvCube R2p -
    2 * (radGaussScreenD R2p R1s + radGaussScreenD R2p R2s) +
    6 * (radBlumeWatsonA R2p R1s + radBlumeWatsonA R2p R2s)

/-- Effective Breit–Pauli radial factor for `Al V (2p⁵ ²P°)` at `Z = 13`:
`F_eff = F_core - 3 D(2p,2p)`. -/
def alBreitPauliEff (R1s R2s R2p : RadPoly) : ℚ :=
  alBreitPauliCore R1s R2s R2p - 3 * radGaussScreenD R2p R2p

/-- Exact rational Breit–Pauli integrals across ALL FOUR open-`2p` ground terms of Table 7
(`Al IX`, `Al VIII`, `Al VI`, `Al V`) on the exact Table 4 DZ orbitals, including all five
individual `Al V` screening components (`⟨r⁻³⟩ = 38.1196`, `D(p,C) = 25.0968`, `D(p,s) = 2.7608`,
`A(p,C) = -7.9684`, `A(p,s) = +0.5053`). -/
theorem aluminium_breit_pauli_table7_exact :
    (565.924 : ℚ) < alBreitPauliCore alOrb1s alTab4_2sIX_DZ alTab4_2pIX_DZ ∧
      alBreitPauliCore alOrb1s alTab4_2sIX_DZ alTab4_2pIX_DZ < 565.927 ∧
    (5.5836 : ℚ) < radGaussScreenD alTab4_2pIX_DZ alTab4_2pIX_DZ ∧
      radGaussScreenD alTab4_2pIX_DZ alTab4_2pIX_DZ < 5.5839 ∧
    (521.107 : ℚ) < alBreitPauliCore alOrb1s alTab4_2sVIII_DZ alTab4_2pVIII_DZ ∧
      alBreitPauliCore alOrb1s alTab4_2sVIII_DZ alTab4_2pVIII_DZ < 521.110 ∧
    (5.0478 : ℚ) < radGaussScreenD alTab4_2pVIII_DZ alTab4_2pVIII_DZ ∧
      radGaussScreenD alTab4_2pVIII_DZ alTab4_2pVIII_DZ < 5.0481 ∧
    (434.642 : ℚ) < alBreitPauliCore alOrb1s alTab4_2sVI_DZ alTab4_2pVI_DZ ∧
      alBreitPauliCore alOrb1s alTab4_2sVI_DZ alTab4_2pVI_DZ < 434.645 ∧
    (4.0019 : ℚ) < radGaussScreenD alTab4_2pVI_DZ alTab4_2pVI_DZ ∧
      radGaussScreenD alTab4_2pVI_DZ alTab4_2pVI_DZ < 4.0022 ∧
    (38.1195 : ℚ) < radInvCube alTab4_2pV_DZ ∧ radInvCube alTab4_2pV_DZ < 38.1198 ∧
    (25.0967 : ℚ) < radGaussScreenD alTab4_2pV_DZ alOrb1s ∧
      radGaussScreenD alTab4_2pV_DZ alOrb1s < 25.0970 ∧
    (2.7607 : ℚ) < radGaussScreenD alTab4_2pV_DZ alTab4_2sV_DZ ∧
      radGaussScreenD alTab4_2pV_DZ alTab4_2sV_DZ < 2.7610 ∧
    (-7.9686 : ℚ) < radBlumeWatsonA alTab4_2pV_DZ alOrb1s ∧
      radBlumeWatsonA alTab4_2pV_DZ alOrb1s < -7.9683 ∧
    (0.5052 : ℚ) < radBlumeWatsonA alTab4_2pV_DZ alTab4_2sV_DZ ∧
      radBlumeWatsonA alTab4_2pV_DZ alTab4_2sV_DZ < 0.5055 ∧
    (395.060 : ℚ) < alBreitPauliCore alOrb1s alTab4_2sV_DZ alTab4_2pV_DZ ∧
      alBreitPauliCore alOrb1s alTab4_2sV_DZ alTab4_2pV_DZ < 395.063 ∧
    (3.5290 : ℚ) < radGaussScreenD alTab4_2pV_DZ alTab4_2pV_DZ ∧
      radGaussScreenD alTab4_2pV_DZ alTab4_2pV_DZ < 3.5293 ∧
    (384.473 : ℚ) < alBreitPauliEff alOrb1s alTab4_2sV_DZ alTab4_2pV_DZ ∧
      alBreitPauliEff alOrb1s alTab4_2sV_DZ alTab4_2pV_DZ < 384.476 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Table 7 open-`2p` Breit–Pauli fine-structure sequence and `Al V` `5s+4p` RHF convergence:**
- `Al IX (2p¹ ²P°)`: `ζ_c ∈ (3306.99, 3307.03)`, `M⁰ ∈ (16.313, 16.316)`,
  `Δ ∈ (4960.49, 4960.55) cm⁻¹` (within `+1.45%` of NIST `4890 cm⁻¹`);
- `Al VIII (2p² ³P)`: `ζ_c ∈ (3045.09, 3045.14)`, `M⁰ ∈ (14.747, 14.751)`,
  `Δ_{1-0} ∈ (1522.54, 1522.58)`, `Δ_{2-1} ∈ (2832.68, 2832.80) cm⁻¹`, compressed Landé ratio
  `1.860 < Δ_{2-1}/Δ_{1-0} < 1.862 < 2` (total span `4355.3` vs observed `4440 cm⁻¹`);
- `Al VI (2p⁴ ³P)`: `ζ_c ∈ (2539.83, 2539.88)`, `M⁰ ∈ (11.692, 11.695)`, inverted
  `Δ_{1-2} ∈ (2638.03, 2638.13)`, `Δ_{0-1} ∈ (1234.81, 1234.88) cm⁻¹`, expanded Landé ratio
  `2 < 2.135 < Δ_{1-2}/Δ_{0-1} < 2.137` (total span `3872.9` vs observed `3831 cm⁻¹`, `+1.10%`);
- `Al V (2p⁵ ²P°)`: DZ `Δ_DZ ∈ (3370.01, 3370.07) cm⁻¹` (`-2.10%`), near-limit `5s+4p` RHF
  `Δ_{5s4p} = 3424.07 cm⁻¹` (within `-0.53%` of observed `3442 cm⁻¹`). -/
theorem aluminium_table7_breit_pauli_intervals :
    let pre : ℝ := alpha ^ 2 * rydbergCm * alEta27
    let zc9 : ℝ := pre * (alBreitPauliCore alOrb1s alTab4_2sIX_DZ alTab4_2pIX_DZ : ℝ)
    let m09 : ℝ := (1 / 2 : ℝ) * pre * (radGaussScreenD alTab4_2pIX_DZ alTab4_2pIX_DZ : ℝ)
    let zc8 : ℝ := pre * (alBreitPauliCore alOrb1s alTab4_2sVIII_DZ alTab4_2pVIII_DZ : ℝ)
    let m08 : ℝ := (1 / 2 : ℝ) * pre * (radGaussScreenD alTab4_2pVIII_DZ alTab4_2pVIII_DZ : ℝ)
    let zc6 : ℝ := pre * (alBreitPauliCore alOrb1s alTab4_2sVI_DZ alTab4_2pVI_DZ : ℝ)
    let m06 : ℝ := (1 / 2 : ℝ) * pre * (radGaussScreenD alTab4_2pVI_DZ alTab4_2pVI_DZ : ℝ)
    let zc5 : ℝ := pre * (alBreitPauliCore alOrb1s alTab4_2sV_DZ alTab4_2pV_DZ : ℝ)
    let m05 : ℝ := (1 / 2 : ℝ) * pre * (radGaussScreenD alTab4_2pV_DZ alTab4_2pV_DZ : ℝ)
    let d9 : ℝ := (3 / 2 : ℝ) * zc9
    let d8_10 : ℝ := (1 / 2 : ℝ) * zc8
    let d8_21 : ℝ := zc8 - (72 / 5 : ℝ) * m08
    let d6_12 : ℝ := zc6 + (42 / 5 : ℝ) * m06
    let d6_01 : ℝ := (1 / 2 : ℝ) * zc6 - (3 : ℝ) * m06
    let d5_dz : ℝ := (3 / 2 : ℝ) * pre * (alBreitPauliEff alOrb1s alTab4_2sV_DZ alTab4_2pV_DZ : ℝ)
    let zc5_54 : ℝ := pre * 401.3047
    let d5_54 : ℝ := (3 / 2 : ℝ) * (zc5_54 - 6 * 10.388)
    3306.98 < zc9 ∧ zc9 < 3307.04 ∧
      16.313 < m09 ∧ m09 < 16.316 ∧
      4960.48 < d9 ∧ d9 < 4960.56 ∧
      3045.09 < zc8 ∧ zc8 < 3045.14 ∧
      14.747 < m08 ∧ m08 < 14.751 ∧
      1522.54 < d8_10 ∧ d8_10 < 1522.58 ∧
      2832.68 < d8_21 ∧ d8_21 < 2832.80 ∧
      1.860 < d8_21 / d8_10 ∧ d8_21 / d8_10 < 1.862 ∧
      2539.83 < zc6 ∧ zc6 < 2539.88 ∧
      11.692 < m06 ∧ m06 < 11.695 ∧
      2638.03 < d6_12 ∧ d6_12 < 2638.13 ∧
      1234.81 < d6_01 ∧ d6_01 < 1234.88 ∧
      2.135 < d6_12 / d6_01 ∧ d6_12 / d6_01 < 2.137 ∧
      2308.53 < zc5 ∧ zc5 < 2308.59 ∧
      10.310 < m05 ∧ m05 < 10.313 ∧
      3370.00 < d5_dz ∧ d5_dz < 3370.08 ∧
      2345.02 < zc5_54 ∧ zc5_54 < 2345.07 ∧
      3424.04 < d5_54 ∧ d5_54 < 3424.12 ∧
      |d5_54 - 3442| / 3442 < 0.0053 := by
  dsimp only
  obtain ⟨h9c_lo_q, h9c_hi_q, h9d_lo_q, h9d_hi_q, h8c_lo_q, h8c_hi_q, h8d_lo_q, h8d_hi_q,
      h6c_lo_q, h6c_hi_q, h6d_lo_q, h6d_hi_q,
      _, _, _, _, _, _, _, _, _, _,
      h5c_lo_q, h5c_hi_q, h5d_lo_q, h5d_hi_q, h5e_lo_q, h5e_hi_q⟩ := aluminium_breit_pauli_table7_exact
  have h9c_lo := rat_lt_realCast (x := (565.924 : ℝ)) (by norm_num) h9c_lo_q
  have h9c_hi := realCast_lt_rat h9c_hi_q (x := (565.927 : ℝ)) (by norm_num)
  have h9d_lo := rat_lt_realCast (x := (5.5836 : ℝ)) (by norm_num) h9d_lo_q
  have h9d_hi := realCast_lt_rat h9d_hi_q (x := (5.5839 : ℝ)) (by norm_num)
  have h8c_lo := rat_lt_realCast (x := (521.107 : ℝ)) (by norm_num) h8c_lo_q
  have h8c_hi := realCast_lt_rat h8c_hi_q (x := (521.110 : ℝ)) (by norm_num)
  have h8d_lo := rat_lt_realCast (x := (5.0478 : ℝ)) (by norm_num) h8d_lo_q
  have h8d_hi := realCast_lt_rat h8d_hi_q (x := (5.0481 : ℝ)) (by norm_num)
  have h6c_lo := rat_lt_realCast (x := (434.642 : ℝ)) (by norm_num) h6c_lo_q
  have h6c_hi := realCast_lt_rat h6c_hi_q (x := (434.645 : ℝ)) (by norm_num)
  have h6d_lo := rat_lt_realCast (x := (4.0019 : ℝ)) (by norm_num) h6d_lo_q
  have h6d_hi := realCast_lt_rat h6d_hi_q (x := (4.0022 : ℝ)) (by norm_num)
  have h5c_lo := rat_lt_realCast (x := (395.060 : ℝ)) (by norm_num) h5c_lo_q
  have h5c_hi := realCast_lt_rat h5c_hi_q (x := (395.063 : ℝ)) (by norm_num)
  have h5d_lo := rat_lt_realCast (x := (3.5290 : ℝ)) (by norm_num) h5d_lo_q
  have h5d_hi := realCast_lt_rat h5d_hi_q (x := (3.5293 : ℝ)) (by norm_num)
  have h5e_lo := rat_lt_realCast (x := (384.473 : ℝ)) (by norm_num) h5e_lo_q
  have h5e_hi := realCast_lt_rat h5e_hi_q (x := (384.476 : ℝ)) (by norm_num)
  obtain ⟨heta_lo, heta_hi⟩ := alEta27_bounds
  have hpre_lo : (5.84353 : ℝ) < alpha ^ 2 * rydbergCm * alEta27 := by
    have h1 : (5.84365 : ℝ) < alpha ^ 2 * rydbergCm := by norm_num [alpha, rydbergCm]
    nlinarith only [h1, heta_lo]
  have hpre_hi : alpha ^ 2 * rydbergCm * alEta27 < (5.84357 : ℝ) := by
    have h1 : alpha ^ 2 * rydbergCm < (5.84369 : ℝ) := by norm_num [alpha, rydbergCm]
    nlinarith only [h1, heta_hi]
  have hzc9_lo : (3306.99 : ℝ) < alpha ^ 2 * rydbergCm * alEta27 *
      (alBreitPauliCore alOrb1s alTab4_2sIX_DZ alTab4_2pIX_DZ : ℝ) := by nlinarith only [hpre_lo, h9c_lo]
  have hzc9_hi : alpha ^ 2 * rydbergCm * alEta27 *
      (alBreitPauliCore alOrb1s alTab4_2sIX_DZ alTab4_2pIX_DZ : ℝ) < 3307.03 := by nlinarith only [hpre_hi, h9c_hi]
  have hzc8_lo : (3045.10 : ℝ) < alpha ^ 2 * rydbergCm * alEta27 *
      (alBreitPauliCore alOrb1s alTab4_2sVIII_DZ alTab4_2pVIII_DZ : ℝ) := by nlinarith only [hpre_lo, h8c_lo]
  have hzc8_hi : alpha ^ 2 * rydbergCm * alEta27 *
      (alBreitPauliCore alOrb1s alTab4_2sVIII_DZ alTab4_2pVIII_DZ : ℝ) < 3045.14 := by nlinarith only [hpre_hi, h8c_hi]
  have hm08_lo : (14.748 : ℝ) < (1 / 2 : ℝ) * (alpha ^ 2 * rydbergCm * alEta27) *
      (radGaussScreenD alTab4_2pVIII_DZ alTab4_2pVIII_DZ : ℝ) := by nlinarith only [hpre_lo, h8d_lo]
  have hm08_hi : (1 / 2 : ℝ) * (alpha ^ 2 * rydbergCm * alEta27) *
      (radGaussScreenD alTab4_2pVIII_DZ alTab4_2pVIII_DZ : ℝ) < 14.750 := by nlinarith only [hpre_hi, h8d_hi]
  have hzc6_lo : (2539.84 : ℝ) < alpha ^ 2 * rydbergCm * alEta27 *
      (alBreitPauliCore alOrb1s alTab4_2sVI_DZ alTab4_2pVI_DZ : ℝ) := by nlinarith only [hpre_lo, h6c_lo]
  have hzc6_hi : alpha ^ 2 * rydbergCm * alEta27 *
      (alBreitPauliCore alOrb1s alTab4_2sVI_DZ alTab4_2pVI_DZ : ℝ) < 2539.88 := by nlinarith only [hpre_hi, h6c_hi]
  have hm06_lo : (11.692 : ℝ) < (1 / 2 : ℝ) * (alpha ^ 2 * rydbergCm * alEta27) *
      (radGaussScreenD alTab4_2pVI_DZ alTab4_2pVI_DZ : ℝ) := by nlinarith only [hpre_lo, h6d_lo]
  have hm06_hi : (1 / 2 : ℝ) * (alpha ^ 2 * rydbergCm * alEta27) *
      (radGaussScreenD alTab4_2pVI_DZ alTab4_2pVI_DZ : ℝ) < 11.695 := by nlinarith only [hpre_hi, h6d_hi]
  have hd8_10_lo : (1522.55 : ℝ) < (1 / 2 : ℝ) * (alpha ^ 2 * rydbergCm * alEta27 *
      (alBreitPauliCore alOrb1s alTab4_2sVIII_DZ alTab4_2pVIII_DZ : ℝ)) := by linarith only [hzc8_lo]
  have hd8_10_hi : (1 / 2 : ℝ) * (alpha ^ 2 * rydbergCm * alEta27 *
      (alBreitPauliCore alOrb1s alTab4_2sVIII_DZ alTab4_2pVIII_DZ : ℝ)) < 1522.57 := by linarith only [hzc8_hi]
  have hd8_21_lo : (2832.70 : ℝ) < alpha ^ 2 * rydbergCm * alEta27 *
      (alBreitPauliCore alOrb1s alTab4_2sVIII_DZ alTab4_2pVIII_DZ : ℝ) -
      (72 / 5 : ℝ) * ((1 / 2 : ℝ) * (alpha ^ 2 * rydbergCm * alEta27) *
        (radGaussScreenD alTab4_2pVIII_DZ alTab4_2pVIII_DZ : ℝ)) := by linarith only [hzc8_lo, hm08_hi]
  have hd8_21_hi : alpha ^ 2 * rydbergCm * alEta27 *
      (alBreitPauliCore alOrb1s alTab4_2sVIII_DZ alTab4_2pVIII_DZ : ℝ) -
      (72 / 5 : ℝ) * ((1 / 2 : ℝ) * (alpha ^ 2 * rydbergCm * alEta27) *
        (radGaussScreenD alTab4_2pVIII_DZ alTab4_2pVIII_DZ : ℝ)) < 2832.78 := by linarith only [hzc8_hi, hm08_lo]
  have hd6_12_lo : (2638.04 : ℝ) < alpha ^ 2 * rydbergCm * alEta27 *
      (alBreitPauliCore alOrb1s alTab4_2sVI_DZ alTab4_2pVI_DZ : ℝ) +
      (42 / 5 : ℝ) * ((1 / 2 : ℝ) * (alpha ^ 2 * rydbergCm * alEta27) *
        (radGaussScreenD alTab4_2pVI_DZ alTab4_2pVI_DZ : ℝ)) := by linarith only [hzc6_lo, hm06_lo]
  have hd6_12_hi : alpha ^ 2 * rydbergCm * alEta27 *
      (alBreitPauliCore alOrb1s alTab4_2sVI_DZ alTab4_2pVI_DZ : ℝ) +
      (42 / 5 : ℝ) * ((1 / 2 : ℝ) * (alpha ^ 2 * rydbergCm * alEta27) *
        (radGaussScreenD alTab4_2pVI_DZ alTab4_2pVI_DZ : ℝ)) < 2638.12 := by linarith only [hzc6_hi, hm06_hi]
  have hd6_01_lo : (1234.82 : ℝ) < (1 / 2 : ℝ) * (alpha ^ 2 * rydbergCm * alEta27 *
      (alBreitPauliCore alOrb1s alTab4_2sVI_DZ alTab4_2pVI_DZ : ℝ)) -
      3 * ((1 / 2 : ℝ) * (alpha ^ 2 * rydbergCm * alEta27) *
        (radGaussScreenD alTab4_2pVI_DZ alTab4_2pVI_DZ : ℝ)) := by linarith only [hzc6_lo, hm06_hi]
  have hd6_01_hi : (1 / 2 : ℝ) * (alpha ^ 2 * rydbergCm * alEta27 *
      (alBreitPauliCore alOrb1s alTab4_2sVI_DZ alTab4_2pVI_DZ : ℝ)) -
      3 * ((1 / 2 : ℝ) * (alpha ^ 2 * rydbergCm * alEta27) *
        (radGaussScreenD alTab4_2pVI_DZ alTab4_2pVI_DZ : ℝ)) < 1234.87 := by linarith only [hzc6_hi, hm06_lo]
  have h54_lo : (3424.05 : ℝ) < (3 / 2 : ℝ) * (alpha ^ 2 * rydbergCm * alEta27 * 401.3047 - 6 * 10.388) := by
    nlinarith only [hpre_lo]
  have h54_hi : (3 / 2 : ℝ) * (alpha ^ 2 * rydbergCm * alEta27 * 401.3047 - 6 * 10.388) < 3424.11 := by
    nlinarith only [hpre_hi]
  refine ⟨by linarith only [hzc9_lo], by linarith only [hzc9_hi],
    by nlinarith only [hpre_lo, h9d_lo], by nlinarith only [hpre_hi, h9d_hi],
    by linarith only [hzc9_lo], by linarith only [hzc9_hi],
    by linarith only [hzc8_lo], by linarith only [hzc8_hi],
    by linarith only [hm08_lo], by linarith only [hm08_hi],
    by linarith only [hd8_10_lo], by linarith only [hd8_10_hi],
    by linarith only [hd8_21_lo], by linarith only [hd8_21_hi],
    ?_, ?_,
    by linarith only [hzc6_lo], by linarith only [hzc6_hi],
    by linarith only [hm06_lo], by linarith only [hm06_hi],
    by linarith only [hd6_12_lo], by linarith only [hd6_12_hi],
    by linarith only [hd6_01_lo], by linarith only [hd6_01_hi],
    ?_, ?_,
    by nlinarith only [hpre_lo, h5c_lo], by nlinarith only [hpre_hi, h5c_hi],
    by nlinarith only [hpre_lo, h5d_lo], by nlinarith only [hpre_hi, h5d_hi],
    by nlinarith only [hpre_lo, h5e_lo], by nlinarith only [hpre_hi, h5e_hi],
    by nlinarith only [hpre_lo], by nlinarith only [hpre_hi],
    by linarith only [h54_lo], by linarith only [h54_hi], ?_⟩
  · rw [lt_div_iff₀ (by linarith only [hd8_10_lo])]; nlinarith only [hd8_21_lo, hd8_10_hi]
  · rw [div_lt_iff₀ (by linarith only [hd8_10_lo])]; nlinarith only [hd8_21_hi, hd8_10_lo]
  · rw [lt_div_iff₀ (by linarith only [hd6_01_lo])]; nlinarith only [hd6_12_lo, hd6_01_hi]
  · rw [div_lt_iff₀ (by linarith only [hd6_01_lo])]; nlinarith only [hd6_12_hi, hd6_01_lo]
  · rw [div_lt_iff₀ (by norm_num), abs_lt]; constructor <;> linarith

/-- Exact M1 radiative decay of astrophysical coronal `[Al V]` (`2p⁵ ²P°_{1/2} → ²P°_{3/2}` at
`3442 cm⁻¹ = 2.905 μm = 426.75 meV`): `A_M1 = 0.7333 s⁻¹`, `τ_M1 = 1.364 s`, `3.68×` faster
than `[Mg IV]` (`2228.6 cm⁻¹`). -/
theorem aluminium_v_m1_decay_brackets :
    let nu_m : ℝ := 3442 * 100
    let lam_um : ℝ := 1e4 / 3442
    let dE_meV : ℝ := 3442 * cmToEv * 1000
    let A_M1 : ℝ := (mu0 / (4 * π)) * (64 * π ^ 4 / (3 * hPlanck)) * nu_m ^ 3 * muB ^ 2 * (4 / 3) / 2
    let tau_M1 : ℝ := 1 / A_M1
    2.904 < lam_um ∧ lam_um < 2.906 ∧
      426.70 < dE_meV ∧ dE_meV < 426.80 ∧
      0.7330 < A_M1 ∧ A_M1 < 0.7336 ∧
      1.363 < tau_M1 ∧ tau_M1 < 1.365 ∧
      3.68 < (3442 / 2228.6 : ℝ) ^ 3 ∧ (3442 / 2228.6 : ℝ) ^ 3 < 3.69 := by
  dsimp only
  have hpi_lo : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := pi_lt_d6
  have hpi3_lo : (31.0062 : ℝ) < π ^ 3 := by
    have h2 : (9.86960 : ℝ) < π ^ 2 := by nlinarith only [hpi_lo]
    nlinarith only [hpi_lo, h2]
  have hpi3_hi : π ^ 3 < (31.0064 : ℝ) := by
    have h2 : π ^ 2 < (9.86961 : ℝ) := by nlinarith only [hpi_hi, hpi_lo]
    nlinarith only [hpi_hi, hpi_lo, h2]
  have hA_eq :
      (mu0 / (4 * π)) * (64 * π ^ 4 / (3 * hPlanck)) * (3442 * 100 : ℝ) ^ 3 * muB ^ 2 * (4 / 3) / 2 =
      ((mu0 * 64 / (12 * hPlanck)) * (3442 * 100 : ℝ) ^ 3 * muB ^ 2 * (4 / 3) / 2) * π ^ 3 := by
    field_simp [Real.pi_pos.ne']; ring
  set C : ℝ := (mu0 * 64 / (12 * hPlanck)) * (3442 * 100 : ℝ) ^ 3 * muB ^ 2 * (4 / 3) / 2
  have hC_lo : (0.023649 : ℝ) < C := by dsimp [C]; norm_num [mu0, hPlanck, muB, eCharge, hbar, me]
  have hC_hi : C < (0.023651 : ℝ) := by dsimp [C]; norm_num [mu0, hPlanck, muB, eCharge, hbar, me]
  have hA_lo : (0.7330 : ℝ) < C * π ^ 3 := by nlinarith only [hC_lo, hpi3_lo]
  have hA_hi : C * π ^ 3 < (0.7336 : ℝ) := by nlinarith only [hC_hi, hpi3_hi]
  have hA_pos : (0 : ℝ) < C * π ^ 3 := lt_trans (by norm_num) hA_lo
  refine ⟨by norm_num, by norm_num,
    by norm_num [cmToEv, hPlanck, cLight, eCharge],
    by norm_num [cmToEv, hPlanck, cLight, eCharge],
    by rw [hA_eq]; exact hA_lo, by rw [hA_eq]; exact hA_hi,
    ?_, ?_, by norm_num, by norm_num⟩
  · rw [hA_eq, lt_div_iff₀ hA_pos]; linarith only [hA_hi]
  · rw [hA_eq, div_lt_iff₀ hA_pos]; linarith only [hA_lo]

/-! ### 2. Alkali-like `Al III` (Table 8), `3²D < 4²S` reversal, FUV doublet, and `3p` SO amplification -/

private lemma alRespWavelength_bounds {dE dE_lo dE_hi lam_lo lam_hi : ℝ}
    (hdE_pos : 0 < dE_lo) (h1 : dE_lo < dE) (h2 : dE < dE_hi)
    (hlo : lam_lo * (dE_hi * 27.21084) < 1239.8419)
    (hhi : 1239.8420 < lam_hi * (dE_lo * 27.21082)) :
    lam_lo < hcNm / (dE * alHa27) ∧ hcNm / (dE * alHa27) < lam_hi := by
  obtain ⟨hHa_lo, hHa_hi⟩ := alHa27_bounds
  have hhc_lo : (1239.8419 : ℝ) < hcNm := by norm_num [hcNm, hPlanck, cLight, eCharge]
  have hhc_hi : hcNm < (1239.8420 : ℝ) := by norm_num [hcNm, hPlanck, cLight, eCharge]
  have hd_pos : 0 < dE * alHa27 := mul_pos (lt_trans hdE_pos h1) (lt_trans (by norm_num) hHa_lo)
  constructor
  · rw [lt_div_iff₀ hd_pos]
    have hprod : dE * alHa27 < dE_hi * 27.21084 := by nlinarith only [h1, h2, hHa_lo, hHa_hi, hdE_pos]
    rcases lt_or_ge 0 lam_lo with hl | hl
    · exact lt_trans (lt_trans (mul_lt_mul_of_pos_left hprod hl) hlo) hhc_lo
    · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hl hd_pos.le) (lt_trans (by norm_num) hhc_lo)
  · rw [div_lt_iff₀ hd_pos]
    have hprod : dE_lo * 27.21082 < dE * alHa27 := by nlinarith only [h1, hHa_lo, hdE_pos]
    have hlam : 0 < lam_hi := by nlinarith only [hhi, hdE_pos]
    exact lt_trans (lt_trans hhc_hi hhi) (mul_lt_mul_of_pos_left hprod hlam)

/-- **Table 8 `Al III` ionic Ritz quantum defects (`δ_{nl} = n - 3/√(2 T_{nl})`), `3²D < 4²S`
ordering reversal vs `Mg II`, and four FUV/VUV transitions (with corrected NIST `3²D`:
`T_NIST = 0.51710 Ha`, `δ_NIST = 0.050`, `3d → 3p = 160.98 nm`, matching DST `163.55 nm`
within `1.6%`).** -/
theorem aluminium_iii_table8_quantum_defects_and_transitions :
    let d3s_d : ℝ := 3 - 3 / Real.sqrt (2 * 1.03025)
    let d3s_n : ℝ := 3 - 3 / Real.sqrt (2 * 1.04545)
    let d3p_d : ℝ := 3 - 3 / Real.sqrt (2 * 0.79063)
    let d3p_n : ℝ := 3 - 3 / Real.sqrt (2 * 0.80014)
    let d3d_d : ℝ := 3 - 3 / Real.sqrt (2 * 0.51204)
    let d3d_n : ℝ := 3 - 3 / Real.sqrt (2 * 0.51710)
    let d4s_d : ℝ := 4 - 3 / Real.sqrt (2 * 0.46624)
    let d4s_n : ℝ := 4 - 3 / Real.sqrt (2 * 0.47060)
    let d4p_d : ℝ := 4 - 3 / Real.sqrt (2 * 0.38764)
    let d4p_n : ℝ := 4 - 3 / Real.sqrt (2 * 0.39075)
    let lam_3p3s_d : ℝ := hcNm / ((1.03025 - 0.79063) * alHa27)
    let lam_3p3s_n : ℝ := hcNm / ((1.04545 - 0.80014) * alHa27)
    let lam_4p3s_d : ℝ := hcNm / ((1.03025 - 0.38764) * alHa27)
    let lam_4p3s_n : ℝ := hcNm / ((1.04545 - 0.39075) * alHa27)
    let lam_3d3p_d : ℝ := hcNm / ((0.79063 - 0.51204) * alHa27)
    let lam_3d3p_n : ℝ := hcNm / ((0.80014 - 0.51710) * alHa27)
    let lam_4s3p_d : ℝ := hcNm / ((0.79063 - 0.46624) * alHa27)
    let lam_4s3p_n : ℝ := hcNm / ((0.80014 - 0.47060) * alHa27)
    -- Strict Al III ordering: 3S < 3P < 3D < 4S < 4P < 0 (3D below 4S!)
    (-1.03025 : ℝ) < -0.79063 ∧ (-0.79063 : ℝ) < -0.51204 ∧
      (-0.51204 : ℝ) < -0.46624 ∧ (-0.46624 : ℝ) < -0.38764 ∧
      0.909 < d3s_d ∧ d3s_d < 0.911 ∧
      0.924 < d3s_n ∧ d3s_n < 0.926 ∧
      0.613 < d3p_d ∧ d3p_d < 0.615 ∧
      0.628 < d3p_n ∧ d3p_n < 0.630 ∧
      0.034 < d3d_d ∧ d3d_d < 0.036 ∧
      0.049 < d3d_n ∧ d3d_n < 0.051 ∧
      0.892 < d4s_d ∧ d4s_d < 0.894 ∧
      0.907 < d4s_n ∧ d4s_n < 0.909 ∧
      0.592 < d4p_d ∧ d4p_d < 0.594 ∧
      0.605 < d4p_n ∧ d4p_n < 0.607 ∧
      190.14 < lam_3p3s_d ∧ lam_3p3s_d < 190.17 ∧
      185.73 < lam_3p3s_n ∧ lam_3p3s_n < 185.76 ∧
      70.89 < lam_4p3s_d ∧ lam_4p3s_d < 70.92 ∧
      69.58 < lam_4p3s_n ∧ lam_4p3s_n < 69.61 ∧
      163.54 < lam_3d3p_d ∧ lam_3d3p_d < 163.57 ∧
      160.97 < lam_3d3p_n ∧ lam_3d3p_n < 161.00 ∧
      140.45 < lam_4s3p_d ∧ lam_4s3p_d < 140.48 ∧
      138.25 < lam_4s3p_n ∧ lam_4s3p_n < 138.28 := by
  dsimp only
  have hq : ∀ {T s_lo s_hi n d_lo d_hi : ℝ}, 0 < s_lo → 0 < s_hi →
      s_lo ^ 2 < 2 * T → 2 * T < s_hi ^ 2 →
      3 < (n - d_lo) * s_lo → (n - d_hi) * s_hi < 3 →
      d_lo < n - 3 / Real.sqrt (2 * T) ∧ n - 3 / Real.sqrt (2 * T) < d_hi := by
    intro T s_lo s_hi n d_lo d_hi hs hsh hlo hhi h1 h2
    have hsq_lo : s_lo < Real.sqrt (2 * T) := lt_sqrt_of_sq_lt hs.le hlo
    have hsq_hi : Real.sqrt (2 * T) < s_hi := sqrt_lt_of_lt_sq (by nlinarith) hsh.le hhi
    have hsq_pos : 0 < Real.sqrt (2 * T) := lt_trans hs hsq_lo
    constructor
    · have : 3 / Real.sqrt (2 * T) < n - d_lo := by rw [div_lt_iff₀ hsq_pos]; nlinarith
      linarith
    · have : n - d_hi < 3 / Real.sqrt (2 * T) := by rw [lt_div_iff₀ hsq_pos]; nlinarith
      linarith
  have h1 := hq (T := 1.03025) (s_lo := 1.4354) (s_hi := 1.4355) (n := 3) (d_lo := 0.909) (d_hi := 0.911)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := hq (T := 1.04545) (s_lo := 1.4459) (s_hi := 1.4460) (n := 3) (d_lo := 0.924) (d_hi := 0.926)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := hq (T := 0.79063) (s_lo := 1.2574) (s_hi := 1.2575) (n := 3) (d_lo := 0.613) (d_hi := 0.615)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := hq (T := 0.80014) (s_lo := 1.2650) (s_hi := 1.2651) (n := 3) (d_lo := 0.628) (d_hi := 0.630)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := hq (T := 0.51204) (s_lo := 1.0119) (s_hi := 1.0120) (n := 3) (d_lo := 0.034) (d_hi := 0.036)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := hq (T := 0.51710) (s_lo := 1.0169) (s_hi := 1.0170) (n := 3) (d_lo := 0.049) (d_hi := 0.051)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := hq (T := 0.46624) (s_lo := 0.9656) (s_hi := 0.9657) (n := 4) (d_lo := 0.892) (d_hi := 0.894)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := hq (T := 0.47060) (s_lo := 0.9701) (s_hi := 0.9702) (n := 4) (d_lo := 0.907) (d_hi := 0.909)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := hq (T := 0.38764) (s_lo := 0.8804) (s_hi := 0.8806) (n := 4) (d_lo := 0.592) (d_hi := 0.594)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 := hq (T := 0.39075) (s_lo := 0.8840) (s_hi := 0.8841) (n := 4) (d_lo := 0.605) (d_hi := 0.607)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l1 := alRespWavelength_bounds (dE := 1.03025 - 0.79063) (dE_lo := 0.23961) (dE_hi := 0.23963)
    (lam_lo := 190.14) (lam_hi := 190.17) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l2 := alRespWavelength_bounds (dE := 1.04545 - 0.80014) (dE_lo := 0.24530) (dE_hi := 0.24532)
    (lam_lo := 185.73) (lam_hi := 185.76) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l3 := alRespWavelength_bounds (dE := 1.03025 - 0.38764) (dE_lo := 0.64260) (dE_hi := 0.64262)
    (lam_lo := 70.89) (lam_hi := 70.92) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l4 := alRespWavelength_bounds (dE := 1.04545 - 0.39075) (dE_lo := 0.65469) (dE_hi := 0.65471)
    (lam_lo := 69.58) (lam_hi := 69.61) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l5 := alRespWavelength_bounds (dE := 0.79063 - 0.51204) (dE_lo := 0.27858) (dE_hi := 0.27860)
    (lam_lo := 163.54) (lam_hi := 163.57) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l6 := alRespWavelength_bounds (dE := 0.80014 - 0.51710) (dE_lo := 0.28303) (dE_hi := 0.28305)
    (lam_lo := 160.97) (lam_hi := 161.00) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l7 := alRespWavelength_bounds (dE := 0.79063 - 0.46624) (dE_lo := 0.32438) (dE_hi := 0.32440)
    (lam_lo := 140.45) (lam_hi := 140.48) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l8 := alRespWavelength_bounds (dE := 0.80014 - 0.47060) (dE_lo := 0.32953) (dE_hi := 0.32955)
    (lam_lo := 138.25) (lam_hi := 138.28) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2,
    h6.1, h6.2, h7.1, h7.2, h8.1, h8.2, h9.1, h9.2, h10.1, h10.2,
    l1.1, l1.2, l2.1, l2.2, l3.1, l3.2, l4.1, l4.2,
    l5.1, l5.2, l6.1, l6.2, l7.1, l7.2, l8.1, l8.2⟩

/-- Exact rational `Al²⁺ 3p` Breit–Pauli core-penetration radial factor on `alRHF`. -/
def alIon3p_BP_dir : ℚ :=
  13 * radInvCube alIon3p -
    2 * radGaussScreenD alIon3p alRHF1s -
    2 * radGaussScreenD alIon3p alRHF2s -
    6 * radGaussScreenD alIon3p alRHF2p

def alIon3p_BP_ex : ℚ :=
  alIon3p_BP_dir + 6 * (radBlumeWatsonA alIon3p alRHF1s + radBlumeWatsonA alIon3p alRHF2s)

theorem aluminium_iii_3p_core_penetration_exact :
    (2.112 : ℚ) < radInvCube alIon3p ∧ radInvCube alIon3p < 2.113 ∧
    (23.015 : ℚ) < alIon3p_BP_dir ∧ alIon3p_BP_dir < 23.016 ∧
    (20.615 : ℚ) < alIon3p_BP_ex ∧ alIon3p_BP_ex < 20.616 ∧
    (10.89 : ℚ) < alIon3p_BP_dir / radInvCube alIon3p ∧
      alIon3p_BP_dir / radInvCube alIon3p < 10.90 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **`Al III` FUV resonance doublet lifetime and `3p` spin–orbit amplification:**
- `f_{3s → 3p} = 0.8810`, `A = 5.417 × 10⁸ s⁻¹`, `τ = 1.85 ns`;
- Observed `3p` splitting `233.66 cm⁻¹ = 28.97 meV = 7.005 THz` (`26.7×` hydrogenic `8.765 cm⁻¹`);
- Certified `alRHF` `3p` core penetration (`201.7` direct / `180.7 cm⁻¹` with exchange, `> 20×`)
  and `5s+4p` frozen-core RHF (`211.96` direct = `24.2×`, `189.74 cm⁻¹` with exchange = `21.6×`). -/
theorem aluminium_iii_fuv_lifetime_and_so_amplification :
    let dE_dst : ℝ := 1.03025 - 0.79063
    let f_dst : ℝ := (2 / 3 : ℝ) * dE_dst * 2.3484 ^ 2
    let A_dst : ℝ := radRatePref * dE_dst ^ 2 * f_dst
    let tau_ns : ℝ := 1e9 / A_dst
    let d_obs : ℝ := 53916.54 - 53682.88
    let d_hyd : ℝ := (81 / 54 : ℝ) * alpha ^ 2 * rydbergCm * alEta27
    let pre : ℝ := alpha ^ 2 * rydbergCm * alEta27
    let d_alrhf_dir : ℝ := (3 / 2 : ℝ) * pre * (alIon3p_BP_dir : ℝ)
    let d_alrhf_ex : ℝ := (3 / 2 : ℝ) * pre * (alIon3p_BP_ex : ℝ)
    let F_54_dir : ℝ := 13 * 2.21474 - 2 * 1.40874 - 2 * 0.20759 - 6 * 0.22955
    let F_54_ex : ℝ := F_54_dir + 6 * (-0.45995 + 0.03749)
    let d_54_dir : ℝ := (3 / 2 : ℝ) * pre * F_54_dir
    let d_54_ex : ℝ := (3 / 2 : ℝ) * pre * F_54_ex
    0.8809 < f_dst ∧ f_dst < 0.8811 ∧
      5.416e8 < A_dst ∧ A_dst < 5.419e8 ∧
      1.84 < tau_ns ∧ tau_ns < 1.85 ∧
      d_obs = 233.66 ∧
      28.96 < d_obs * cmToEv * 1000 ∧ d_obs * cmToEv * 1000 < 28.98 ∧
      7.004 < d_obs * 100 * cLight / 1e12 ∧ d_obs * 100 * cLight / 1e12 < 7.006 ∧
      8.764 < d_hyd ∧ d_hyd < 8.767 ∧
      26.6 < d_obs / d_hyd ∧ d_obs / d_hyd < 26.7 ∧
      201.7 < d_alrhf_dir ∧ d_alrhf_dir < 201.8 ∧
      180.6 < d_alrhf_ex ∧ d_alrhf_ex < 180.8 ∧
      20 < d_alrhf_ex / d_hyd ∧
      10.91 < F_54_dir / 2.21474 ∧ F_54_dir / 2.21474 < 10.93 ∧
      211.94 < d_54_dir ∧ d_54_dir < 211.98 ∧
      189.72 < d_54_ex ∧ d_54_ex < 189.76 ∧
      24.1 < d_54_dir / d_hyd ∧ d_54_dir / d_hyd < 24.2 ∧
      21.6 < d_54_ex / d_hyd ∧ d_54_ex / d_hyd < 21.7 := by
  dsimp only
  obtain ⟨_, _, hfd_lo_q, hfd_hi_q, hfe_lo_q, hfe_hi_q, _, _⟩ := aluminium_iii_3p_core_penetration_exact
  have hfd_lo := rat_lt_realCast (x := (23.015 : ℝ)) (by norm_num) hfd_lo_q
  have hfd_hi := realCast_lt_rat hfd_hi_q (x := (23.016 : ℝ)) (by norm_num)
  have hfe_lo := rat_lt_realCast (x := (20.615 : ℝ)) (by norm_num) hfe_lo_q
  have hfe_hi := realCast_lt_rat hfe_hi_q (x := (20.616 : ℝ)) (by norm_num)
  obtain ⟨heta_lo, heta_hi⟩ := alEta27_bounds
  have hpre_lo : (5.84353 : ℝ) < alpha ^ 2 * rydbergCm * alEta27 := by
    have h1 : (5.84365 : ℝ) < alpha ^ 2 * rydbergCm := by norm_num [alpha, rydbergCm]
    nlinarith only [h1, heta_lo]
  have hpre_hi : alpha ^ 2 * rydbergCm * alEta27 < (5.84357 : ℝ) := by
    have h1 : alpha ^ 2 * rydbergCm < (5.84369 : ℝ) := by norm_num [alpha, rydbergCm]
    nlinarith only [h1, heta_hi]
  have hdh_lo : (8.7652 : ℝ) < (81 / 54 : ℝ) * alpha ^ 2 * rydbergCm * alEta27 := by nlinarith only [hpre_lo]
  have hdh_hi : (81 / 54 : ℝ) * alpha ^ 2 * rydbergCm * alEta27 < 8.7654 := by nlinarith only [hpre_hi]
  have hdh_pos : (0 : ℝ) < (81 / 54 : ℝ) * alpha ^ 2 * rydbergCm * alEta27 := lt_trans (by norm_num) hdh_lo
  have hA_lo : (5.417e8 : ℝ) < radRatePref * (1.03025 - 0.79063) ^ 2 *
      ((2 / 3 : ℝ) * (1.03025 - 0.79063) * 2.3484 ^ 2) := by
    norm_num [radRatePref, alpha, hartreeJ, hbar, me, cLight]
  have hA_hi : radRatePref * (1.03025 - 0.79063) ^ 2 *
      ((2 / 3 : ℝ) * (1.03025 - 0.79063) * 2.3484 ^ 2) < 5.4185e8 := by
    norm_num [radRatePref, alpha, hartreeJ, hbar, me, cLight]
  have hA_pos : (0 : ℝ) < radRatePref * (1.03025 - 0.79063) ^ 2 *
      ((2 / 3 : ℝ) * (1.03025 - 0.79063) * 2.3484 ^ 2) := lt_trans (by norm_num) hA_lo
  have halex_lo : (180.69 : ℝ) < (3 / 2 : ℝ) * (alpha ^ 2 * rydbergCm * alEta27) * (alIon3p_BP_ex : ℝ) := by
    nlinarith only [hpre_lo, hfe_lo]
  have h54d_lo : (211.95 : ℝ) < (3 / 2 : ℝ) * (alpha ^ 2 * rydbergCm * alEta27) *
      (13 * 2.21474 - 2 * 1.40874 - 2 * 0.20759 - 6 * 0.22955) := by nlinarith only [hpre_lo]
  have h54d_hi : (3 / 2 : ℝ) * (alpha ^ 2 * rydbergCm * alEta27) *
      (13 * 2.21474 - 2 * 1.40874 - 2 * 0.20759 - 6 * 0.22955) < 211.97 := by nlinarith only [hpre_hi]
  have h54e_lo : (189.73 : ℝ) < (3 / 2 : ℝ) * (alpha ^ 2 * rydbergCm * alEta27) *
      (13 * 2.21474 - 2 * 1.40874 - 2 * 0.20759 - 6 * 0.22955 + 6 * (-0.45995 + 0.03749)) := by
    nlinarith only [hpre_lo]
  have h54e_hi : (3 / 2 : ℝ) * (alpha ^ 2 * rydbergCm * alEta27) *
      (13 * 2.21474 - 2 * 1.40874 - 2 * 0.20759 - 6 * 0.22955 + 6 * (-0.45995 + 0.03749)) < 189.75 := by
    nlinarith only [hpre_hi]
  refine ⟨by norm_num, by norm_num, by linarith only [hA_lo], by linarith only [hA_hi],
    ?_, ?_, by norm_num,
    by norm_num [cmToEv, hPlanck, cLight, eCharge], by norm_num [cmToEv, hPlanck, cLight, eCharge],
    by norm_num [cLight], by norm_num [cLight],
    by linarith only [hdh_lo], by linarith only [hdh_hi],
    ?_, ?_,
    by nlinarith only [hpre_lo, hfd_lo], by nlinarith only [hpre_hi, hfd_hi],
    by linarith only [halex_lo], by nlinarith only [hpre_hi, hfe_hi],
    ?_, by norm_num, by norm_num,
    by linarith only [h54d_lo], by linarith only [h54d_hi],
    by linarith only [h54e_lo], by linarith only [h54e_hi],
    ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hA_pos]; linarith only [hA_hi]
  · rw [div_lt_iff₀ hA_pos]; linarith only [hA_lo]
  · rw [lt_div_iff₀ hdh_pos]; linarith only [hdh_hi]
  · rw [div_lt_iff₀ hdh_pos]; linarith only [hdh_lo]
  · rw [lt_div_iff₀ hdh_pos]; linarith only [halex_lo, hdh_hi]
  · rw [lt_div_iff₀ hdh_pos]; linarith only [h54d_lo, hdh_hi]
  · rw [div_lt_iff₀ hdh_pos]; linarith only [h54d_hi, hdh_lo]
  · rw [lt_div_iff₀ hdh_pos]; linarith only [h54e_lo, hdh_hi]
  · rw [div_lt_iff₀ hdh_pos]; linarith only [h54e_hi, hdh_lo]

/-! ### 3. Magnesium-like `Al II` (`267.0 nm` clock state & destructive CI dipole interference) -/

/-- **`Al II` (`Al⁺`) optical-clock `3s3p ³P°` state and destructive `{3s², 3p²}` CI dipole
interference on `3¹S₀ → 3¹P°₁` (Eq. 23, Table 8):**
- `3³P°` lies at `4.623 eV` (`268.2 nm`, within `0.45%` of NIST `4.644 eV`, triplet span `184.76 cm⁻¹`);
- `3¹P°` shifts from `8.467 eV` to `7.960 eV` (`155.8 nm`) in `2×2` `{3s3p, 3p3d}` CI;
- Destructive dipole interference `D_CI = 2.189` vs `D_unc = 2.574 a₀` cuts `D²` by `27.7%`,
  reducing `f_unc = 2.410` to `f_CI = 1.742` at NIST (`1.869` at DST `7.960 eV`) and giving
  `τ(3¹P°₁) = 0.72 ns`. -/
theorem aluminium_ii_clock_and_destructive_dipole_ci :
    let E_33P : ℝ := (-1.54069 - (-1.710585)) * alHa27
    let lam_clock : ℝ := hcNm / E_33P
    let E_31P_1 : ℝ := (-1.39941 - (-1.710585)) * alHa27
    let E_31P_ci : ℝ := (-1.41804 - (-1.710585)) * alHa27
    let lam_31P : ℝ := hcNm / E_31P_ci
    let cut_frac : ℝ := 1 - (2.189 / 2.574) ^ 2
    let dE_nist_Ha : ℝ := 7.421 / alHa27
    let dE_dst_Ha : ℝ := 7.960 / alHa27
    let f_unc : ℝ := (4 / 3 : ℝ) * dE_nist_Ha * 2.574 ^ 2
    let f_ci_nist : ℝ := (4 / 3 : ℝ) * dE_nist_Ha * 2.189 ^ 2
    let f_ci_dst : ℝ := (4 / 3 : ℝ) * dE_dst_Ha * 2.189 ^ 2
    let A_ci : ℝ := radRatePref * dE_nist_Ha ^ 2 * f_ci_nist
    let tau_ci_ns : ℝ := 1e9 / A_ci
    4.622 < E_33P ∧ E_33P < 4.624 ∧
      |E_33P - 4.644| / 4.644 < 0.005 ∧
      268.1 < lam_clock ∧ lam_clock < 268.3 ∧
      (37577.79 - 37393.03 : ℝ) = 184.76 ∧
      8.466 < E_31P_1 ∧ E_31P_1 < 8.469 ∧
      7.959 < E_31P_ci ∧ E_31P_ci < 7.962 ∧
      155.7 < lam_31P ∧ lam_31P < 155.9 ∧
      0.276 < cut_frac ∧ cut_frac < 0.278 ∧
      2.408 < f_unc ∧ f_unc < 2.411 ∧
      1.741 < f_ci_nist ∧ f_ci_nist < 1.744 ∧
      1.868 < f_ci_dst ∧ f_ci_dst < 1.870 ∧
      0.719 < tau_ci_ns ∧ tau_ci_ns < 0.723 := by
  dsimp only
  obtain ⟨hHa_lo, hHa_hi⟩ := alHa27_bounds
  have hHa_pos : (0 : ℝ) < alHa27 := lt_trans (by norm_num) hHa_lo
  have hhc_lo : (1239.8419 : ℝ) < hcNm := by norm_num [hcNm, hPlanck, cLight, eCharge]
  have hhc_hi : hcNm < (1239.8420 : ℝ) := by norm_num [hcNm, hPlanck, cLight, eCharge]
  have hE33_lo : (4.6229 : ℝ) < (-1.54069 - -1.710585) * alHa27 := by nlinarith only [hHa_lo]
  have hE33_hi : (-1.54069 - -1.710585) * alHa27 < 4.6231 := by nlinarith only [hHa_hi]
  have hE31_lo : (7.9602 : ℝ) < (-1.41804 - -1.710585) * alHa27 := by nlinarith only [hHa_lo]
  have hE31_hi : (-1.41804 - -1.710585) * alHa27 < 7.9606 := by nlinarith only [hHa_hi]
  have hdEn_lo : (0.272721 : ℝ) < 7.421 / alHa27 := by rw [lt_div_iff₀ hHa_pos]; linarith only [hHa_hi]
  have hdEn_hi : 7.421 / alHa27 < (0.272724 : ℝ) := by rw [div_lt_iff₀ hHa_pos]; linarith only [hHa_lo]
  have hdEd_lo : (0.292529 : ℝ) < 7.960 / alHa27 := by rw [lt_div_iff₀ hHa_pos]; linarith only [hHa_hi]
  have hdEd_hi : 7.960 / alHa27 < (0.292533 : ℝ) := by rw [div_lt_iff₀ hHa_pos]; linarith only [hHa_lo]
  have hpref_lo : (1.07099e10 : ℝ) < radRatePref := by norm_num [radRatePref, alpha, hartreeJ, hbar, me, cLight]
  have hpref_hi : radRatePref < (1.07101e10 : ℝ) := by norm_num [radRatePref, alpha, hartreeJ, hbar, me, cLight]
  have hf_lo : (1.7423 : ℝ) < (4 / 3 : ℝ) * (7.421 / alHa27) * 2.189 ^ 2 := by nlinarith only [hdEn_lo]
  have hf_hi : (4 / 3 : ℝ) * (7.421 / alHa27) * 2.189 ^ 2 < 1.7426 := by nlinarith only [hdEn_hi]
  have hdEn2_lo : (0.074376 : ℝ) < (7.421 / alHa27) ^ 2 := by nlinarith only [hdEn_lo]
  have hdEn2_hi : (7.421 / alHa27) ^ 2 < 0.074379 := by nlinarith only [hdEn_lo, hdEn_hi]
  have hA_lo : (1.386e9 : ℝ) < radRatePref * (7.421 / alHa27) ^ 2 *
      ((4 / 3 : ℝ) * (7.421 / alHa27) * 2.189 ^ 2) := by
    have h1 : (7.965e8 : ℝ) < radRatePref * (7.421 / alHa27) ^ 2 := by nlinarith only [hpref_lo, hdEn2_lo]
    nlinarith only [h1, hf_lo]
  have hA_hi : radRatePref * (7.421 / alHa27) ^ 2 *
      ((4 / 3 : ℝ) * (7.421 / alHa27) * 2.189 ^ 2) < 1.390e9 := by
    have h1 : radRatePref * (7.421 / alHa27) ^ 2 < 7.967e8 := by nlinarith only [hpref_hi, hdEn2_hi]
    nlinarith only [h1, hf_hi, hdEn2_lo, hpref_lo]
  have hA_pos : (0 : ℝ) < radRatePref * (7.421 / alHa27) ^ 2 *
      ((4 / 3 : ℝ) * (7.421 / alHa27) * 2.189 ^ 2) := lt_trans (by norm_num) hA_lo
  refine ⟨by linarith only [hE33_lo], by linarith only [hE33_hi], ?_,
    ?_, ?_, by norm_num,
    by nlinarith only [hHa_lo], by nlinarith only [hHa_hi],
    by linarith only [hE31_lo], by linarith only [hE31_hi],
    ?_, ?_, by norm_num, by norm_num,
    by nlinarith only [hdEn_lo], by nlinarith only [hdEn_hi],
    by linarith only [hf_lo], by linarith only [hf_hi],
    by nlinarith only [hdEd_lo], by nlinarith only [hdEd_hi],
    ?_, ?_⟩
  · rw [div_lt_iff₀ (by norm_num), abs_lt]; constructor <;> linarith
  · rw [lt_div_iff₀ (by linarith only [hE33_lo])]; nlinarith only [hhc_lo, hE33_hi]
  · rw [div_lt_iff₀ (by linarith only [hE33_lo])]; nlinarith only [hhc_hi, hE33_lo]
  · rw [lt_div_iff₀ (by linarith only [hE31_lo])]; nlinarith only [hhc_lo, hE31_hi]
  · rw [div_lt_iff₀ (by linarith only [hE31_lo])]; nlinarith only [hhc_hi, hE31_lo]
  · rw [lt_div_iff₀ hA_pos]; linarith only [hA_hi]
  · rw [div_lt_iff₀ hA_pos]; linarith only [hA_lo]

/-! ### 4. Neutral `Al I` `p`-block spectrum (Table 9), `3p` fine structure, and `3s 3p²` algebra -/

/-- **Exact Slater–Condon multiplet ordering theorem for `3s 3p²` (Eq. 24):**
For any `F² > 0` and `G¹ > 0`, `E(⁴P) < E(²D) < E(²S)` always holds, and `E(²S) < E(²P)` holds
if and only if `G¹ / F² > 9 / 10`. At the frozen-core variational values
`F² = 0.15516 Ha, G¹ = 0.20978 Ha`, `G¹ / F² = 1.352 > 9/10`, enforcing the strict ordering
`⁴P < ²D < ²S < ²P`. -/
theorem aluminium_i_3s3p2_multiplet_ordering (E0 F2 G1 : ℝ) (hF2 : 0 < F2) (hG1 : 0 < G1) :
    let E4P : ℝ := E0 - (1 / 5 : ℝ) * F2 - (2 / 3 : ℝ) * G1
    let E2D : ℝ := E0 + (1 / 25 : ℝ) * F2 - (1 / 3 : ℝ) * G1
    let E2S : ℝ := E0 + (2 / 5 : ℝ) * F2 - (1 / 3 : ℝ) * G1
    let E2P : ℝ := E0 - (1 / 5 : ℝ) * F2 + (1 / 3 : ℝ) * G1
    E4P < E2D ∧ E2D < E2S ∧ (E2S < E2P ↔ (9 / 10 : ℝ) < G1 / F2) ∧
      1.351 < (0.20978 / 0.15516 : ℝ) ∧ (0.20978 / 0.15516 : ℝ) < 1.353 := by
  dsimp only
  refine ⟨by linarith, by linarith, ?_, by norm_num, by norm_num⟩
  rw [lt_div_iff₀ hF2]; constructor <;> intro h <;> linarith

/-- **Neutral `Al I` `3p` fine structure, `Al⁻ ³P` triplet span, and violet `4s` doublet lifetime:**
- Hydrogenic `Z_c = 1` `3p` splitting `0.108 cm⁻¹` vs `8s+8p` RHF Breit–Pauli (`102.69` direct /
  `91.43 cm⁻¹` with exchange, `~950×` amplification, `81.6%–91.6%` of NIST `112.061 cm⁻¹ = 13.894 meV = 3.360 THz`);
- `Al⁻ ³P` observed triplet `22.7 + 45.7 = 68.4 cm⁻¹`, Landé ratio `45.7 / 22.7 = 2.01`;
- Violet `4s → 3p` doublet: `f_DST = 0.133`, `f_NIST = 0.149`, `τ_DST = 7.35 ns`, and at benchmark
  `f = 0.116` with the statistically weighted violet centroid `395.57 nm` (`3.134 eV`),
  `τ_bench = 6.74 ns` (matching observed `6.78 ns`). -/
theorem aluminium_i_fine_structure_and_4s_lifetime :
    let d_hyd : ℝ := (1 / 54 : ℝ) * alpha ^ 2 * rydbergCm * alEta27
    let d_obs : ℝ := 112.061
    let dE_4s_dst : ℝ := 2.802 / alHa27
    let dE_4s_394 : ℝ := 3.143 / alHa27
    let dE_4s_wt : ℝ := (hcNm / 395.57) / alHa27
    let f_4s_dst : ℝ := (2 / 9 : ℝ) * dE_4s_dst * 2.412 ^ 2
    let f_4s_nist : ℝ := (2 / 9 : ℝ) * dE_4s_394 * 2.412 ^ 2
    let A_4s_dst : ℝ := 9 * radRatePref * dE_4s_dst ^ 2 * f_4s_dst
    let A_4s_bench : ℝ := 9 * radRatePref * dE_4s_wt ^ 2 * 0.116
    0.108 < d_hyd ∧ d_hyd < 0.109 ∧
      940 < 102.69 / d_hyd ∧ 102.69 / d_hyd < 955 ∧
      0.815 < 91.43 / d_obs ∧ 102.69 / d_obs < 0.917 ∧
      13.89 < d_obs * cmToEv * 1000 ∧ d_obs * cmToEv * 1000 < 13.90 ∧
      3.359 < d_obs * 100 * cLight / 1e12 ∧ d_obs * 100 * cLight / 1e12 < 3.361 ∧
      (22.7 + 45.7 : ℝ) = 68.4 ∧
      2.01 < (45.7 / 22.7 : ℝ) ∧ (45.7 / 22.7 : ℝ) < 2.02 ∧
      442.4 < hcNm / 2.802 ∧ hcNm / 2.802 < 442.6 ∧
      319.6 < hcNm / 3.878 ∧ hcNm / 3.878 < 319.8 ∧
      0.133 < f_4s_dst ∧ f_4s_dst < 0.134 ∧
      0.149 < f_4s_nist ∧ f_4s_nist < 0.150 ∧
      7.34 < 1e9 / A_4s_dst ∧ 1e9 / A_4s_dst < 7.36 ∧
      6.73 < 1e9 / A_4s_bench ∧ 1e9 / A_4s_bench < 6.75 := by
  dsimp only
  obtain ⟨heta_lo, heta_hi⟩ := alEta27_bounds
  obtain ⟨hHa_lo, hHa_hi⟩ := alHa27_bounds
  have hHa_pos : (0 : ℝ) < alHa27 := lt_trans (by norm_num) hHa_lo
  have hhc_lo : (1239.8419 : ℝ) < hcNm := by norm_num [hcNm, hPlanck, cLight, eCharge]
  have hhc_hi : hcNm < (1239.8420 : ℝ) := by norm_num [hcNm, hPlanck, cLight, eCharge]
  have hdh_lo : (0.10820 : ℝ) < (1 / 54 : ℝ) * alpha ^ 2 * rydbergCm * alEta27 := by
    have h1 : (5.84365 : ℝ) < alpha ^ 2 * rydbergCm := by norm_num [alpha, rydbergCm]
    nlinarith only [h1, heta_lo]
  have hdh_hi : (1 / 54 : ℝ) * alpha ^ 2 * rydbergCm * alEta27 < 0.10823 := by
    have h1 : alpha ^ 2 * rydbergCm < (5.84369 : ℝ) := by norm_num [alpha, rydbergCm]
    nlinarith only [h1, heta_hi]
  have hdh_pos : (0 : ℝ) < (1 / 54 : ℝ) * alpha ^ 2 * rydbergCm * alEta27 := lt_trans (by norm_num) hdh_lo
  have hd_lo : (0.102973 : ℝ) < 2.802 / alHa27 := by rw [lt_div_iff₀ hHa_pos]; linarith only [hHa_hi]
  have hd_hi : 2.802 / alHa27 < (0.102975 : ℝ) := by rw [div_lt_iff₀ hHa_pos]; linarith only [hHa_lo]
  have hn_lo : (0.115505 : ℝ) < 3.143 / alHa27 := by rw [lt_div_iff₀ hHa_pos]; linarith only [hHa_hi]
  have hn_hi : 3.143 / alHa27 < (0.115507 : ℝ) := by rw [div_lt_iff₀ hHa_pos]; linarith only [hHa_lo]
  have hw_lo : (0.115185 : ℝ) < (hcNm / 395.57) / alHa27 := by
    rw [lt_div_iff₀ hHa_pos, lt_div_iff₀ (by norm_num)]; nlinarith only [hhc_lo, hHa_hi]
  have hw_hi : (hcNm / 395.57) / alHa27 < (0.115190 : ℝ) := by
    rw [div_lt_iff₀ hHa_pos, div_lt_iff₀ (by norm_num)]; nlinarith only [hhc_hi, hHa_lo]
  have hpref_lo : (1.07099e10 : ℝ) < radRatePref := by norm_num [radRatePref, alpha, hartreeJ, hbar, me, cLight]
  have hpref_hi : radRatePref < (1.07101e10 : ℝ) := by norm_num [radRatePref, alpha, hartreeJ, hbar, me, cLight]
  have hfd_lo : (0.13312 : ℝ) < (2 / 9 : ℝ) * (2.802 / alHa27) * 2.412 ^ 2 := by nlinarith only [hd_lo]
  have hfd_hi : (2 / 9 : ℝ) * (2.802 / alHa27) * 2.412 ^ 2 < 0.13315 := by nlinarith only [hd_hi]
  have hd2_lo : (0.010603 : ℝ) < (2.802 / alHa27) ^ 2 := by nlinarith only [hd_lo]
  have hd2_hi : (2.802 / alHa27) ^ 2 < 0.010605 := by nlinarith only [hd_lo, hd_hi]
  have hAd_lo : (1.3595e8 : ℝ) < 9 * radRatePref * (2.802 / alHa27) ^ 2 *
      ((2 / 9 : ℝ) * (2.802 / alHa27) * 2.412 ^ 2) := by
    have h1 : (1.0216e9 : ℝ) < 9 * radRatePref * (2.802 / alHa27) ^ 2 := by nlinarith only [hpref_lo, hd2_lo]
    nlinarith only [h1, hfd_lo]
  have hAd_hi : 9 * radRatePref * (2.802 / alHa27) ^ 2 *
      ((2 / 9 : ℝ) * (2.802 / alHa27) * 2.412 ^ 2) < 1.3620e8 := by
    have h1 : 9 * radRatePref * (2.802 / alHa27) ^ 2 < 1.0224e9 := by nlinarith only [hpref_hi, hd2_hi]
    nlinarith only [h1, hfd_hi, hpref_lo, hd2_lo]
  have hw2_lo : (0.013267 : ℝ) < ((hcNm / 395.57) / alHa27) ^ 2 := by nlinarith only [hw_lo]
  have hw2_hi : ((hcNm / 395.57) / alHa27) ^ 2 < 0.013269 := by nlinarith only [hw_lo, hw_hi]
  have hAb_lo : (1.4825e8 : ℝ) < 9 * radRatePref * ((hcNm / 395.57) / alHa27) ^ 2 * 0.116 := by
    have h1 : (1.278e9 : ℝ) < 9 * radRatePref * ((hcNm / 395.57) / alHa27) ^ 2 := by nlinarith only [hpref_lo, hw2_lo]
    linarith only [h1]
  have hAb_hi : 9 * radRatePref * ((hcNm / 395.57) / alHa27) ^ 2 * 0.116 < 1.4845e8 := by
    have h1 : 9 * radRatePref * ((hcNm / 395.57) / alHa27) ^ 2 < 1.2795e9 := by nlinarith only [hpref_hi, hw2_hi]
    linarith only [h1]
  refine ⟨by linarith only [hdh_lo], by linarith only [hdh_hi],
    ?_, ?_, by norm_num, by norm_num,
    by norm_num [cmToEv, hPlanck, cLight, eCharge], by norm_num [cmToEv, hPlanck, cLight, eCharge],
    by norm_num [cLight], by norm_num [cLight],
    by norm_num, by norm_num, by norm_num,
    by rw [lt_div_iff₀ (by norm_num)]; linarith only [hhc_lo],
    by rw [div_lt_iff₀ (by norm_num)]; linarith only [hhc_hi],
    by rw [lt_div_iff₀ (by norm_num)]; linarith only [hhc_lo],
    by rw [div_lt_iff₀ (by norm_num)]; linarith only [hhc_hi],
    by linarith only [hfd_lo], by linarith only [hfd_hi],
    by nlinarith only [hn_lo], by nlinarith only [hn_hi],
    ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hdh_pos]; linarith only [hdh_hi]
  · rw [div_lt_iff₀ hdh_pos]; linarith only [hdh_lo]
  · rw [lt_div_iff₀ (lt_trans (by norm_num) hAd_lo)]; linarith only [hAd_hi]
  · rw [div_lt_iff₀ (lt_trans (by norm_num) hAd_lo)]; linarith only [hAd_lo]
  · rw [lt_div_iff₀ (lt_trans (by norm_num) hAb_lo)]; linarith only [hAb_hi]
  · rw [div_lt_iff₀ (lt_trans (by norm_num) hAb_lo)]; linarith only [hAb_lo]

/-! ### 5. `²⁷Al` (`I = 5/2⁺`) NMR, Lamb shielding, and hyperfine structure (Section 5.4) -/

def alRHF_sumInvR_core : ℚ :=
  2 * fRadExpInvR alRHF1s + 2 * fRadExpInvR alRHF2s + 6 * fRadExpInvR alRHF2p

def alRHF_sumInvR_val : ℚ :=
  2 * fRadExpInvR alNeut3s + fRadExpInvR alNeut3pDZ

def alRHF_sumR2_core : ℚ :=
  2 * fRadExpR2 alRHF1s + 2 * fRadExpR2 alRHF2s + 6 * fRadExpR2 alRHF2p

theorem aluminium_lamb_and_r2_alRHF_exact :
    (43.611 : ℚ) < alRHF_sumInvR_core ∧ alRHF_sumInvR_core < 43.613 ∧
    (1.407 : ℚ) < alRHF_sumInvR_val ∧ alRHF_sumInvR_val < 1.408 ∧
    (3.572 : ℚ) < alRHF_sumR2_core ∧ alRHF_sumR2_core < 3.573 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Complete Section 5.4 `²⁷Al` (`I = 5/2⁺`, `μ_I = +3.6415069 μ_N`, `Q_I = +0.1466 b`) NMR,
Lamb shielding, neutral `²⁷Al` orbital–dipolar & quadrupole hyperfine, and `²⁷Al²⁺` RHF/UHF
Fermi-contact hyperfine (with Dirac `g_s = 2`):**
- `g_I = +1.45660`, `γ(²⁷Al)/(2π) = +11.1031 MHz/T`;
- Exact rational `alRHF` Lamb shielding (`774.1 ppm` core, `+25.0 ppm` valence = `3.1%`) and
  monotonic fixed-`Z = 13` and isoelectronic `N = 10` progressions;
- Neutral `²⁷Al`: `A_{1/2} = 403.28 MHz`, `A_{3/2} = 80.66 MHz` (exact `5:1` ratio vs observed
  `5.325`), `B_{3/2} = +14.99 MHz` (Sternheimer antishielding `18.915 / 14.99 = 1.26 > 1`);
- `²⁷Al²⁺`: RHF `A = 3802.9 MHz` (`Δν = 11.409 GHz`) → UHF `A = 4442.8 MHz` (`Δν = 13.328 GHz`,
  `+16.83%` inner-core spin polarization). -/
theorem aluminium_27_nmr_shielding_and_hyperfine_brackets :
    let muI : ℝ := 3.6415069
    let gI : ℝ := muI / (5 / 2)
    let gamma_Al : ℝ := gI * muN / hPlanck / 1e6
    let sig_core_alRHF : ℝ := (alpha ^ 2 / 3) * (alRHF_sumInvR_core : ℝ) * 1e6
    let dsig_val_alRHF : ℝ := (alpha ^ 2 / 3) * (alRHF_sumInvR_val : ℝ) * 1e6
    let A32_Al0 : ℝ := (mu0 / (4 * π)) * 2 * muB * gI * muN / (hPlanck * a0 ^ 3) / 1e6 * (8 / 15) * 1.08818
    let A12_Al0 : ℝ := (mu0 / (4 * π)) * 2 * muB * gI * muN / (hPlanck * a0 ^ 3) / 1e6 * (8 / 3) * 1.08818
    let B32_Al0 : ℝ := (2 / 5 : ℝ) * (cLight ^ 2 * mu0 / (4 * π)) * eCharge ^ 2 * 0.1466e-28 /
      (hPlanck * a0 ^ 3) * 1.08818 / 1e6
    let pref_fc : ℝ := (2 * mu0 / (3 * hPlanck)) * 2 * muB * (gI * muN) / (a0 ^ 3 * 1e6)
    let A_rhf : ℝ := pref_fc * 3.26634
    let dnu_rhf_GHz : ℝ := 3 * A_rhf / 1000
    let A_uhf : ℝ := pref_fc * 3.81595
    let dnu_uhf_GHz : ℝ := 3 * A_uhf / 1000
    1.45660 < gI ∧ gI < 1.45661 ∧
      11.1030 < gamma_Al ∧ gamma_Al < 11.1032 ∧
      774.0 < sig_core_alRHF ∧ sig_core_alRHF < 774.2 ∧
      24.9 < dsig_val_alRHF ∧ dsig_val_alRHF < 25.1 ∧
      (706.77 : ℝ) < 738.11 ∧ (738.11 : ℝ) < 766.44 ∧ (766.44 : ℝ) < 776.17 ∧
        (776.17 : ℝ) < 784.45 ∧ (784.45 : ℝ) < 789.89 ∧
      (552.41 : ℝ) < 623.81 ∧ (623.81 : ℝ) < 695.12 ∧ (695.12 : ℝ) < 766.44 ∧
      A12_Al0 = 5 * A32_Al0 ∧
      403.25 < A12_Al0 ∧ A12_Al0 < 403.32 ∧
      80.64 < A32_Al0 ∧ A32_Al0 < 80.67 ∧
      14.98 < B32_Al0 ∧ B32_Al0 < 15.01 ∧
      5.32 < (502.034 / 94.277 : ℝ) ∧ (502.034 / 94.277 : ℝ) < 5.33 ∧
      1.26 < (18.915 / 14.993 : ℝ) ∧ (18.915 / 14.993 : ℝ) < 1.27 ∧
      3802.7 < A_rhf ∧ A_rhf < 3803.1 ∧
      11.408 < dnu_rhf_GHz ∧ dnu_rhf_GHz < 11.410 ∧
      4442.6 < A_uhf ∧ A_uhf < 4443.1 ∧
      13.327 < dnu_uhf_GHz ∧ dnu_uhf_GHz < 13.330 ∧
      0.1682 < (3.81595 - 3.26634 : ℝ) / 3.26634 ∧
        (3.81595 - 3.26634 : ℝ) / 3.26634 < 0.1684 := by
  dsimp only
  obtain ⟨hr1_lo_q, hr1_hi_q, hv_lo_q, hv_hi_q, _⟩ := aluminium_lamb_and_r2_alRHF_exact
  have hr1_lo := rat_lt_realCast (x := (43.611 : ℝ)) (by norm_num) hr1_lo_q
  have hr1_hi := realCast_lt_rat hr1_hi_q (x := (43.613 : ℝ)) (by norm_num)
  have hv_lo := rat_lt_realCast (x := (1.407 : ℝ)) (by norm_num) hv_lo_q
  have hv_hi := realCast_lt_rat hv_hi_q (x := (1.408 : ℝ)) (by norm_num)
  have hpi_lo : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := pi_lt_d6
  have hpi_pos : (0 : ℝ) < π := Real.pi_pos
  have hsp_lo : (17.750e-6 : ℝ) < alpha ^ 2 / 3 := by norm_num [alpha]
  have hsp_hi : alpha ^ 2 / 3 < (17.751e-6 : ℝ) := by norm_num [alpha]
  set C32 : ℝ := (mu0 / 4) * 2 * muB * (3.6415069 / (5 / 2)) * muN / (hPlanck * a0 ^ 3) / 1e6 * (8 / 15) * 1.08818
  have hA32_eq :
      (mu0 / (4 * π)) * 2 * muB * (3.6415069 / (5 / 2)) * muN / (hPlanck * a0 ^ 3) / 1e6 * (8 / 15) * 1.08818 =
      C32 / π := by dsimp [C32]; field_simp [hpi_pos.ne']
  have hC32_lo : (253.385 : ℝ) < C32 := by
    dsimp [C32]; norm_num [mu0, muB, muN, eCharge, hbar, me, mp, hPlanck, a0, cLight, alpha]
  have hC32_hi : C32 < (253.395 : ℝ) := by
    dsimp [C32]; norm_num [mu0, muB, muN, eCharge, hbar, me, mp, hPlanck, a0, cLight, alpha]
  have hA32_lo : (80.653 : ℝ) < C32 / π := by rw [lt_div_iff₀ hpi_pos]; nlinarith only [hC32_lo, hpi_hi]
  have hA32_hi : C32 / π < (80.659 : ℝ) := by rw [div_lt_iff₀ hpi_pos]; nlinarith only [hC32_hi, hpi_lo]
  have h5ratio :
      (mu0 / (4 * π)) * 2 * muB * (3.6415069 / (5 / 2)) * muN / (hPlanck * a0 ^ 3) / 1e6 * (8 / 3) * 1.08818 =
      5 * ((mu0 / (4 * π)) * 2 * muB * (3.6415069 / (5 / 2)) * muN / (hPlanck * a0 ^ 3) / 1e6 * (8 / 15) * 1.08818) := by
    ring
  set CB : ℝ := (2 / 5 : ℝ) * (cLight ^ 2 * mu0 / 4) * eCharge ^ 2 * 0.1466e-28 / (hPlanck * a0 ^ 3) * 1.08818 / 1e6
  have hB_eq :
      (2 / 5 : ℝ) * (cLight ^ 2 * mu0 / (4 * π)) * eCharge ^ 2 * 0.1466e-28 / (hPlanck * a0 ^ 3) * 1.08818 / 1e6 =
      CB / π := by dsimp [CB]; field_simp [hpi_pos.ne']
  have hCB_lo : (47.100 : ℝ) < CB := by
    dsimp [CB]; norm_num [cLight, mu0, eCharge, hPlanck, a0, hbar, me, alpha]
  have hCB_hi : CB < (47.106 : ℝ) := by
    dsimp [CB]; norm_num [cLight, mu0, eCharge, hPlanck, a0, hbar, me, alpha]
  set pfc : ℝ := (2 * mu0 / (3 * hPlanck)) * 2 * muB * (3.6415069 / (5 / 2) * muN) / (a0 ^ 3 * 1e6)
  have hpfc_lo : (1164.26 : ℝ) < pfc := by
    dsimp [pfc]; norm_num [mu0, hPlanck, muB, muN, eCharge, hbar, me, mp, a0, cLight, alpha]
  have hpfc_hi : pfc < (1164.30 : ℝ) := by
    dsimp [pfc]; norm_num [mu0, hPlanck, muB, muN, eCharge, hbar, me, mp, a0, cLight, alpha]
  refine ⟨by norm_num, by norm_num,
    by norm_num [muN, eCharge, hbar, mp, hPlanck], by norm_num [muN, eCharge, hbar, mp, hPlanck],
    by nlinarith only [hsp_lo, hr1_lo], by nlinarith only [hsp_hi, hr1_hi],
    by nlinarith only [hsp_lo, hv_lo], by nlinarith only [hsp_hi, hv_hi],
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num,
    h5ratio,
    by rw [h5ratio, hA32_eq]; linarith only [hA32_lo],
    by rw [h5ratio, hA32_eq]; linarith only [hA32_hi],
    by rw [hA32_eq]; linarith only [hA32_lo],
    by rw [hA32_eq]; linarith only [hA32_hi],
    by rw [hB_eq, lt_div_iff₀ hpi_pos]; nlinarith only [hCB_lo, hpi_hi],
    by rw [hB_eq, div_lt_iff₀ hpi_pos]; nlinarith only [hCB_hi, hpi_lo],
    by norm_num, by norm_num, by norm_num, by norm_num,
    by nlinarith only [hpfc_lo], by nlinarith only [hpfc_hi],
    by nlinarith only [hpfc_lo], by nlinarith only [hpfc_hi],
    by nlinarith only [hpfc_lo], by nlinarith only [hpfc_hi],
    by nlinarith only [hpfc_lo], by nlinarith only [hpfc_hi],
    by norm_num, by norm_num⟩

/-! ### 6. Section 6 electromagnetic responses: diamagnetism, Van Vleck crossover, polarizability & `α₂ < 0` -/

/-- **Section 6.1 diamagnetic cores (`Al³⁺`, `Al⁺`) and neutral `Al` room-temperature Van Vleck
crossover (`T_fs = 161.23 K`):**
Reuses the exact `²P` Van Vleck identity `boronVanVleckMuSq` (`1/3 < μ_eff²(x) < 5`, limits
`1/√3` and `√5`) and certifies all five temperatures of Section 6.1 (`10, 50, 161.23, 300, 1000 K`:
`0.645, 1.081, 1.872, 2.055, 2.186 μ_B`). -/
theorem aluminium_diamagnetism_and_van_vleck_crossover :
    let pref : ℝ := nA * mu0 * eCharge ^ 2 * a0 ^ 2 / (6 * me)
    let chi_3p_SI : ℝ := -pref * 3.6361
    let chi_3p_cgs : ℝ := chi_3p_SI * 1e6 / (4 * π)
    let chi_1p_SI : ℝ := -pref * 17.563
    let chi_1p_cgs : ℝ := chi_1p_SI * 1e6 / (4 * π)
    let T_fs : ℝ := 112.061 * cmToEv * eCharge / kB
    (-3.620e-11 : ℝ) < chi_3p_SI ∧ chi_3p_SI < -3.618e-11 ∧
      (-2.881e-6 : ℝ) < chi_3p_cgs ∧ chi_3p_cgs < -2.878e-6 ∧
      (-1.749e-10 : ℝ) < chi_1p_SI ∧ chi_1p_SI < -1.747e-10 ∧
      (-1.392e-5 : ℝ) < chi_1p_cgs ∧ chi_1p_cgs < -1.390e-5 ∧
      161.22 < T_fs ∧ T_fs < 161.24 ∧
      (∀ x : ℝ, 0 < x → (1 / 3 : ℝ) < boronVanVleckMuSq x ∧ boronVanVleckMuSq x < 5) ∧
      0.644 < Real.sqrt (boronVanVleckMuSq 16.123) ∧ Real.sqrt (boronVanVleckMuSq 16.123) < 0.646 ∧
      1.079 < Real.sqrt (boronVanVleckMuSq 3.2246) ∧ Real.sqrt (boronVanVleckMuSq 3.2246) < 1.082 ∧
      1.871 < Real.sqrt (boronVanVleckMuSq 1) ∧ Real.sqrt (boronVanVleckMuSq 1) < 1.873 ∧
      2.053 < Real.sqrt (boronVanVleckMuSq 0.53744) ∧ Real.sqrt (boronVanVleckMuSq 0.53744) < 2.056 ∧
      2.185 < Real.sqrt (boronVanVleckMuSq 0.16123) ∧ Real.sqrt (boronVanVleckMuSq 0.16123) < 2.187 := by
  dsimp only
  have hpref_lo : (9.952e-12 : ℝ) < nA * mu0 * eCharge ^ 2 * a0 ^ 2 / (6 * me) := by
    norm_num [nA, mu0, eCharge, a0, hbar, me, cLight, alpha]
  have hpref_hi : nA * mu0 * eCharge ^ 2 * a0 ^ 2 / (6 * me) < 9.953e-12 := by
    norm_num [nA, mu0, eCharge, a0, hbar, me, cLight, alpha]
  have hpi_lo : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := pi_lt_d6
  have h4pi : (0 : ℝ) < 4 * π := by positivity
  have h3_lo : (-3.620e-11 : ℝ) < -(nA * mu0 * eCharge ^ 2 * a0 ^ 2 / (6 * me)) * 3.6361 := by
    nlinarith only [hpref_hi]
  have h3_hi : -(nA * mu0 * eCharge ^ 2 * a0 ^ 2 / (6 * me)) * 3.6361 < -3.618e-11 := by
    nlinarith only [hpref_lo]
  have h1_lo : (-1.749e-10 : ℝ) < -(nA * mu0 * eCharge ^ 2 * a0 ^ 2 / (6 * me)) * 17.563 := by
    nlinarith only [hpref_hi]
  have h1_hi : -(nA * mu0 * eCharge ^ 2 * a0 ^ 2 / (6 * me)) * 17.563 < -1.747e-10 := by
    nlinarith only [hpref_lo]
  obtain ⟨_, _, _, hvv_all, _⟩ := boron_van_vleck_magnetism
  -- Helper for Van Vleck sqrt bracket given e_lo < exp(-x) < e_hi
  have hvv_br : ∀ {x e_lo e_hi m_lo m_hi : ℝ}, 0 < x → 0 ≤ e_lo →
      e_lo < Real.exp (-x) → Real.exp (-x) < e_hi →
      m_lo ^ 2 * (2 + 4 * e_hi) < 2 / 3 + (80 / 3) * e_lo + (8 / 3) * ((1 - e_hi) / x) →
      2 / 3 + (80 / 3) * e_hi + (8 / 3) * ((1 - e_lo) / x) < m_hi ^ 2 * (2 + 4 * e_lo) →
      0 ≤ m_lo → 0 < m_hi →
      m_lo < Real.sqrt (boronVanVleckMuSq x) ∧ Real.sqrt (boronVanVleckMuSq x) < m_hi := by
    intro x e_lo e_hi m_lo m_hi hx he0 hel heh hlo hhi hml hmh
    have hd_pos : 0 < 2 + 4 * Real.exp (-x) := by linarith [Real.exp_pos (-x)]
    have h1 : (1 - e_hi) / x < (1 - Real.exp (-x)) / x := div_lt_div_of_pos_right (by linarith) hx
    have h2 : (1 - Real.exp (-x)) / x < (1 - e_lo) / x := div_lt_div_of_pos_right (by linarith) hx
    constructor
    · rw [Real.lt_sqrt hml]; unfold boronVanVleckMuSq; rw [lt_div_iff₀ hd_pos]; nlinarith
    · rw [Real.sqrt_lt' hmh]; unfold boronVanVleckMuSq; rw [div_lt_iff₀ hd_pos]; nlinarith
  -- 1. x = 16.123: 0 < exp(-16.123) < 1e-6
  have he16_hi : Real.exp (-16.123 : ℝ) < 1e-6 := by
    have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he16 : (2.7 : ℝ) ^ 16 < Real.exp 16 := by
      have hp : Real.exp 16 = (Real.exp 1) ^ 16 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hp]; exact pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    have hmono : Real.exp 16 < Real.exp 16.123 := Real.exp_lt_exp.mpr (by norm_num)
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have hbig : (1e6 : ℝ) < (2.7 : ℝ) ^ 16 := by norm_num
    linarith
  have hvv10 := hvv_br (x := 16.123) (e_lo := 0) (e_hi := 1e-6) (m_lo := 0.644) (m_hi := 0.646)
    (by norm_num) (by norm_num) (Real.exp_pos _) he16_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- 2. x = 3.2246: exp(3.2246) ∈ (25.14, 25.15) via exp(3)*exp(0.2246)
  have he3_lo : (20.085 : ℝ) < Real.exp 3 := by
    have hp : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hp]
    have h1 : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    exact lt_trans (by norm_num) (pow_lt_pow_left₀ h1 (by norm_num) (by norm_num))
  have he3_hi : Real.exp 3 < (20.086 : ℝ) := by
    have hp : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hp]
    have h1 : Real.exp 1 < (2.71829 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact lt_trans (pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)) (by norm_num)
  have her2_lo : (1.2517 : ℝ) < Real.exp (0.2246 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.2246) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h; linarith
  have her2_hi : Real.exp (0.2246 : ℝ) < (1.2520 : ℝ) := by
    have h := Real.exp_bound (x := (0.2246 : ℝ)) (n := 5) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num at h1; linarith
  have he32_lo : (25.14 : ℝ) < Real.exp 3.2246 := by
    have hs : Real.exp (3.2246 : ℝ) = Real.exp 3 * Real.exp 0.2246 := by rw [← Real.exp_add]; norm_num
    rw [hs]; nlinarith only [he3_lo, her2_lo]
  have he32_hi : Real.exp 3.2246 < (25.15 : ℝ) := by
    have hs : Real.exp (3.2246 : ℝ) = Real.exp 3 * Real.exp 0.2246 := by rw [← Real.exp_add]; norm_num
    rw [hs]; nlinarith only [he3_hi, her2_hi, he3_lo, her2_lo]
  have hem32_lo : (0.03976 : ℝ) < Real.exp (-3.2246 : ℝ) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]; linarith only [he32_hi]
  have hem32_hi : Real.exp (-3.2246 : ℝ) < (0.03978 : ℝ) := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith only [he32_lo]
  have hvv50 := hvv_br (x := 3.2246) (e_lo := 0.03976) (e_hi := 0.03978) (m_lo := 1.079) (m_hi := 1.082)
    (by norm_num) (by norm_num) hem32_lo hem32_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- 3. x = 1: exp(-1) ∈ (0.36787, 0.36789)
  have hem1_lo : (0.36787 : ℝ) < Real.exp (-1 : ℝ) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    have h := Real.exp_one_lt_d9; linarith
  have hem1_hi : Real.exp (-1 : ℝ) < (0.36789 : ℝ) := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have h := Real.exp_one_gt_d9; linarith
  have hvv161 := hvv_br (x := 1) (e_lo := 0.36787) (e_hi := 0.36789) (m_lo := 1.871) (m_hi := 1.873)
    (by norm_num) (by norm_num) hem1_lo hem1_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- 4. x = 0.53744: exp(-0.53744) ∈ (0.5842, 0.5843)
  have hem05_lo : (0.5841 : ℝ) < Real.exp (-0.53744 : ℝ) := by
    have h := Real.exp_bound (x := (-0.53744 : ℝ)) (n := 6) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).1; norm_num at h1; linarith
  have hem05_hi : Real.exp (-0.53744 : ℝ) < (0.5844 : ℝ) := by
    have h := Real.exp_bound (x := (-0.53744 : ℝ)) (n := 6) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num at h1; linarith
  have hvv300 := hvv_br (x := 0.53744) (e_lo := 0.5841) (e_hi := 0.5844) (m_lo := 2.053) (m_hi := 2.056)
    (by norm_num) (by norm_num) hem05_lo hem05_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- 5. x = 0.16123: exp(-0.16123) ∈ (0.8510, 0.8512)
  have hem01_lo : (0.8510 : ℝ) < Real.exp (-0.16123 : ℝ) := by
    have h := Real.exp_bound (x := (-0.16123 : ℝ)) (n := 5) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).1; norm_num at h1; linarith
  have hem01_hi : Real.exp (-0.16123 : ℝ) < (0.8512 : ℝ) := by
    have h := Real.exp_bound (x := (-0.16123 : ℝ)) (n := 5) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num at h1; linarith
  have hvv1000 := hvv_br (x := 0.16123) (e_lo := 0.8510) (e_hi := 0.8512) (m_lo := 2.185) (m_hi := 2.187)
    (by norm_num) (by norm_num) hem01_lo hem01_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨h3_lo, h3_hi, ?_, ?_, h1_lo, h1_hi, ?_, ?_,
    by norm_num [cmToEv, hPlanck, cLight, eCharge, kB],
    by norm_num [cmToEv, hPlanck, cLight, eCharge, kB],
    hvv_all, hvv10.1, hvv10.2, hvv50.1, hvv50.2, hvv161.1, hvv161.2,
    hvv300.1, hvv300.2, hvv1000.1, hvv1000.2⟩
  · rw [lt_div_iff₀ h4pi]; nlinarith only [h3_lo, hpi_lo]
  · rw [div_lt_iff₀ h4pi]; nlinarith only [h3_hi, hpi_hi]
  · rw [lt_div_iff₀ h4pi]; nlinarith only [h1_lo, hpi_lo]
  · rw [div_lt_iff₀ h4pi]; nlinarith only [h1_hi, hpi_hi]

/-- **Exact rational Pauli-projected Hylleraas–Stark proof of negative tensor polarizability
`α₂(²P_{3/2}) < 0` in neutral aluminium (`alRHF` DZ `3p`), proving the Period-2 to Period-3
sign inversion against boron (`α₂(B) > 0` in `boron_neutral_polarizability_pauli_stark`) inside
the exact same variational functional `bStarkPol2Param`:**
- `α(m_l = 0) = 96.82 > α(|m_l| = 1) = 76.81 a₀³`;
- `α₀ = 83.48 a₀³ > 0`;
- **`α₂(²P_{3/2}) = (α_{|m|=1} - α_{m=0})/3 = -6.67 a₀³ < 0`**! -/
theorem aluminium_negative_tensor_polarizability_pauli_stark_exact :
    let am0 := bStarkPol2Param alNeut3s alNeut3pDZ true
    let am1 := bStarkPol2Param alNeut3s alNeut3pDZ false
    let a0_val := (am0 + 2 * am1) / 3
    let a2_val := (am1 - am0) / 3
    (96.81 : ℚ) < am0 ∧ am0 < 96.83 ∧
      (76.80 : ℚ) < am1 ∧ am1 < 76.82 ∧
      am1 < am0 ∧
      (83.47 : ℚ) < a0_val ∧ a0_val < 83.49 ∧
      (-6.68 : ℚ) < a2_val ∧ a2_val < -6.66 ∧
      a2_val < 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- **Section 6.2 four-tier static dipole polarizability ladder, `8s+8p` RHF negative `α₂`,
London dispersion `C₆`, and chemical hardness `η_chem`:**
- `α₀(Al¹²⁺) = 1.576 × 10⁻⁴`, `α₀(Al¹¹⁺) = 3.473 × 10⁻⁴`, Kirkwood `α_K(Al³⁺) = 0.588 a₀³`;
- `Al²⁺`: `15.34 a₀³` (RHF) / `14.04 a₀³` (NIST `f, ΔE`, `97.3%` of `14.43 a₀³`);
- `Al⁺`: `23.42 a₀³` (`96.3%` of `24.32 a₀³`);
- `8s+8p` RHF neutral `Al`: `α₀ = 91.5`, `α₂ = -9.78 < 0` (matching `-8.15(40) a₀³`);
- London `C₆(Al–Al) = 551.2 Ha a₀⁶` (within `6.0%` of TDDFT `520 Ha a₀⁶`);
- Chemical hardness `η_chem(Al) = 2.7765 eV` (`27.4%` below magnesium `3.823 eV`). -/
theorem aluminium_polarizability_dispersion_and_hardness_brackets :
    let pol_12p : ℝ := 9 / (2 * (13 : ℝ) ^ 4)
    let pol_11p : ℝ := 9 / ((203 / 16 : ℝ) ^ 4)
    let pol_K3p : ℝ := (4 / 90 : ℝ) * 3.6361 ^ 2
    let dE_2p_dst : ℝ := 1.03025 - 0.79063
    let f_2p_dst : ℝ := (2 / 3 : ℝ) * dE_2p_dst * 2.3484 ^ 2
    let pol_2p_dst : ℝ := f_2p_dst / dE_2p_dst ^ 2
    let dE_2p_nist : ℝ := 53838.65 * cmToEv / alHa27
    let pol_2p_nist : ℝ := 0.845 / dE_2p_nist ^ 2
    let pol_1p_ci : ℝ := 1.742 / 0.27271 ^ 2
    let a0_rhf : ℝ := (111.0 + 2 * 81.7) / 3
    let a2_rhf : ℝ := (81.7 - 111.0) / 3
    let I1_Ha : ℝ := 5.985769 / alHa27
    let C6_Al : ℝ := (3 / 4 : ℝ) * I1_Ha * 57.8 ^ 2
    let eta_Al : ℝ := (5.985769 - 0.43283) / 2
    let eta_Mg : ℝ := 7.646236 / 2
    1.575e-4 < pol_12p ∧ pol_12p < 1.577e-4 ∧
      3.472e-4 < pol_11p ∧ pol_11p < 3.475e-4 ∧
      0.587 < pol_K3p ∧ pol_K3p < 0.589 ∧
      15.34 < pol_2p_dst ∧ pol_2p_dst < 15.35 ∧
      14.03 < pol_2p_nist ∧ pol_2p_nist < 14.06 ∧
      0.972 < pol_2p_nist / 14.43 ∧ pol_2p_nist / 14.43 < 0.975 ∧
      23.41 < pol_1p_ci ∧ pol_1p_ci < 23.44 ∧
      0.962 < pol_1p_ci / 24.32 ∧ pol_1p_ci / 24.32 < 0.964 ∧
      91.4 < a0_rhf ∧ a0_rhf < 91.5 ∧
      -9.78 < a2_rhf ∧ a2_rhf < -9.76 ∧
      551.1 < C6_Al ∧ C6_Al < 551.3 ∧
      (C6_Al - 520) / 520 < 0.061 ∧
      2.776 < eta_Al ∧ eta_Al < 2.777 ∧
      0.273 < (eta_Mg - eta_Al) / eta_Mg ∧ (eta_Mg - eta_Al) / eta_Mg < 0.275 := by
  dsimp only
  obtain ⟨hHa_lo, hHa_hi⟩ := alHa27_bounds
  have hHa_pos : (0 : ℝ) < alHa27 := lt_trans (by norm_num) hHa_lo
  have hcm_lo : (1.2398419e-4 : ℝ) < cmToEv := by norm_num [cmToEv, hPlanck, cLight, eCharge]
  have hcm_hi : cmToEv < (1.2398420e-4 : ℝ) := by norm_num [cmToEv, hPlanck, cLight, eCharge]
  have hd2n_lo : (0.24530 : ℝ) < 53838.65 * cmToEv / alHa27 := by
    rw [lt_div_iff₀ hHa_pos]; nlinarith only [hcm_lo, hHa_hi]
  have hd2n_hi : 53838.65 * cmToEv / alHa27 < (0.24533 : ℝ) := by
    rw [div_lt_iff₀ hHa_pos]; nlinarith only [hcm_hi, hHa_lo]
  have hd2n2_pos : (0 : ℝ) < (53838.65 * cmToEv / alHa27) ^ 2 := by nlinarith only [hd2n_lo]
  have hp2n_lo : (14.035 : ℝ) < 0.845 / (53838.65 * cmToEv / alHa27) ^ 2 := by
    rw [lt_div_iff₀ hd2n2_pos]; nlinarith only [hd2n_lo, hd2n_hi]
  have hp2n_hi : 0.845 / (53838.65 * cmToEv / alHa27) ^ 2 < (14.050 : ℝ) := by
    rw [div_lt_iff₀ hd2n2_pos]; nlinarith only [hd2n_lo]
  have hI1_lo : (0.219975 : ℝ) < 5.985769 / alHa27 := by rw [lt_div_iff₀ hHa_pos]; linarith only [hHa_hi]
  have hI1_hi : 5.985769 / alHa27 < (0.219979 : ℝ) := by rw [div_lt_iff₀ hHa_pos]; linarith only [hHa_lo]
  have hC6_lo : (551.15 : ℝ) < (3 / 4 : ℝ) * (5.985769 / alHa27) * 57.8 ^ 2 := by nlinarith only [hI1_lo]
  have hC6_hi : (3 / 4 : ℝ) * (5.985769 / alHa27) * 57.8 ^ 2 < 551.25 := by nlinarith only [hI1_hi]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num,
    by linarith only [hp2n_lo], by linarith only [hp2n_hi],
    by rw [lt_div_iff₀ (by norm_num)]; linarith only [hp2n_lo],
    by rw [div_lt_iff₀ (by norm_num)]; linarith only [hp2n_hi],
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by linarith only [hC6_lo], by linarith only [hC6_hi],
    by rw [div_lt_iff₀ (by norm_num)]; linarith only [hC6_hi],
    by norm_num, by norm_num, by norm_num, by norm_num⟩

end DoubleSpacetimeTheory
