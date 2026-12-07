import DoubleSpacetimeTheory.ElectronShell.CarbonNeutral

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Carbon fine structure, Van Vleck magnetism, diamagnetism, and five-tier static polarizability

This module formalizes Section 6 (electromagnetic responses and fine structure) of
`papers/atoms/dst-006carbon.tex` inside double spacetime theory (DST), reusing the certified
`C⁴⁺` Hylleraas core moments (`cHyll3*`, `cHyll6*`), `C IV` / `C III` / `C II` / `C I` orbitals,
and shared radial integral helpers (`radGaussScreenD`, `radBlumeWatsonA`, `bStarkPol2Param`,
`liTwoParamPol`, `boron_triplet_lande_interval_rule`):

1. **Microscopic Breit–Pauli spin–orbit + Blume–Watson exchange + open-shell Marvin (`-5 M⁰`)
   fine structure (zero fitted `Z_eff`):**
   - Neutral `C (2p² ³P)`: `ζ_core = 32.79 cm⁻¹`, `M⁰ = 0.422 cm⁻¹`, `ζ_eff = 30.68 cm⁻¹`,
     total span `(3/2) ζ_eff = 46.02 cm⁻¹` (NIST `43.41 cm⁻¹`).
   - `C⁺ (2p ²P°)`: `64.51 cm⁻¹` (NIST `[C II]` `158 μm` cooling line: `63.42 cm⁻¹`).
   - `C³⁺ (2p ²P°)` on 2-STO `2p`: `99.98 cm⁻¹` (NIST `107.1 cm⁻¹`).
   - `C²⁺ (2s2p ³P°)` on 2-STO `2p` with open parallel-spin `-3 D(2p,2s) + 6 A(2p,2s)`:
     `74.93 cm⁻¹` (`93.7%` of NIST `79.96 cm⁻¹`).
   - Exact `2 : 1` Landé interval rule for `³P_{0,1,2}` and exact zero first-order spin–orbit
     splitting for half-filled `C⁻ (2p³ ⁴S°_{3/2})` (`L = 0`).
2. **Exact Van Vleck magnetic crossover of neutral `C (2p² ³P_{0,1,2})`:**
   - Exact `T → 0` limit `μ_eff → 0` (non-magnetic `J = 0` ground level) with finite zero-temperature
     Van Vleck molar susceptibility `χ_VV(0) ∈ (2.65e-7, 2.67e-7) m³/mol` (`2.12e-2 cm³/mol`).
   - Exact `T → ∞` limit `μ_eff² → 9 + 1 = 10` (`μ_eff → √10 μ_B = √(L(L+1) + 4 S(S+1)) μ_B`),
     with strict global bounds `0 < μ_eff²(x) < 10` for all `x > 0`, and brackets at `T = 1, 23.62, 300 K`.
3. **Langevin diamagnetism of closed-shell `C⁴⁺` (`1s²`) and `C²⁺` (`2s² + 2p²` CI):**
   `χ_m(C⁴⁺) ∈ (-1.91e-12, -1.90e-12) m³/mol`, `χ_m(C²⁺) ∈ (-4.86e-11, -4.83e-11) m³/mol`.
4. **Five-tier static electric dipole polarizability (`C⁴⁺, C³⁺, C²⁺, C⁺, C`), Pauli-blocking
   sign reversal `α₂(C ³P₂) < 0 < α₂(C⁺ ²P_{3/2})`, exact `2s → 2p_z` sum-over-states
   decomposition (`5 : 3 : 4`), and `C–C` London dispersion (`C₆ = 39.6 E_h a₀⁶`).**
-/

open Real

namespace DoubleSpacetimeTheory

/-! ### 1. Microscopic Breit–Pauli + Blume–Watson + Marvin fine structure (zero fitted `Z_eff`) -/

/-- Two-exponent `2p` orbital for `C³⁺ (1s² 2p ²P°)` on the unified `1s(91/16)²` core. -/
def cOrb2pIV_DZ : RadPoly := [(1, 1, 2), (2 / 5, 1, 19 / 5)]

/-- Valence orbitals for `C²⁺ (1s² 2s 2p ³P°)` with a two-exponent `2p` orbital. -/
def cOrb2sIII_3P : RadPoly := wilsonOrb2s cCoreExpQ (19 / 10)
def cOrb2pIII_3P_DZ : RadPoly := [(1, 1, 9 / 5), (3 / 5, 1, 17 / 5)]

/-- Core-screened Breit–Pauli + Blume–Watson radial factor for neutral `C (1s² 2s² 2p² ³P)`
on the 2-STO `2p` orbital `cOrb2pDZ`. -/
def cNeutral_BP_core : ℚ :=
  6 * radInvCube cOrb2pDZ -
    2 * (radGaussScreenD cOrb2pDZ cOrb1s + radGaussScreenD cOrb2pDZ cOrb2sI) +
    6 * (radBlumeWatsonA cOrb2pDZ cOrb1s + radBlumeWatsonA cOrb2pDZ cOrb2sI)

/-- Open-shell `2p–2p` Marvin radial integral `D(2p, 2p)` (where `M⁰ = (α²/4) D(2p, 2p)`). -/
def cNeutral_D2p2p : ℚ := radGaussScreenD cOrb2pDZ cOrb2pDZ

/-- Full microscopic Breit–Pauli + Blume–Watson + open-shell Marvin (`-5 M⁰`, i.e. `-(5/2) D(2p,2p)`
in units of `α²/2`) spin–orbit radial factor for neutral `C (2p² ³P)`. -/
def cNeutral_BP_full : ℚ := cNeutral_BP_core - (5 / 2 : ℚ) * cNeutral_D2p2p

/-- Full microscopic Breit–Pauli + Blume–Watson radial factor for `C⁺ (1s² 2s² 2p ²P°)` on `cOrb2pII_DZ`. -/
def cII_BP_eff : ℚ :=
  6 * radInvCube cOrb2pII_DZ -
    2 * (radGaussScreenD cOrb2pII_DZ cOrb1s + radGaussScreenD cOrb2pII_DZ cOrb2sII) +
    6 * (radBlumeWatsonA cOrb2pII_DZ cOrb1s + radBlumeWatsonA cOrb2pII_DZ cOrb2sII)

/-- Full microscopic Breit–Pauli + Blume–Watson radial factor for `C³⁺ (1s² 2p ²P°)` on `cOrb2pIV_DZ`. -/
def cIV_BP_eff : ℚ :=
  6 * radInvCube cOrb2pIV_DZ -
    2 * radGaussScreenD cOrb2pIV_DZ cOrb1s +
    6 * radBlumeWatsonA cOrb2pIV_DZ cOrb1s

/-- Full microscopic Breit–Pauli + Blume–Watson radial factor for `C²⁺ (1s² 2s 2p ³P°)` on `cOrb2pIII_3P_DZ`
(closed `1s²` plus open parallel-spin `2s↑` giving `-3 D(2p, 2s) + 6 A(2p, 2s)`). -/
def cIII_3P_BP_eff : ℚ :=
  6 * radInvCube cOrb2pIII_3P_DZ -
    2 * radGaussScreenD cOrb2pIII_3P_DZ cOrb1s + 6 * radBlumeWatsonA cOrb2pIII_3P_DZ cOrb1s -
    3 * radGaussScreenD cOrb2pIII_3P_DZ cOrb2sIII_3P + 6 * radBlumeWatsonA cOrb2pIII_3P_DZ cOrb2sIII_3P

theorem carbon_breit_pauli_exact_rationals :
    (5.6110 : ℚ) < cNeutral_BP_core ∧ cNeutral_BP_core < 5.6112 ∧
    (0.1443 : ℚ) < cNeutral_D2p2p ∧ cNeutral_D2p2p < 0.1444 ∧
    (5.2502 : ℚ) < cNeutral_BP_full ∧ cNeutral_BP_full < 5.2504 ∧
    (7.3601 : ℚ) < cII_BP_eff ∧ cII_BP_eff < 7.3603 ∧
    (11.4071 : ℚ) < cIV_BP_eff ∧ cIV_BP_eff < 11.4073 ∧
    (8.5486 : ℚ) < cIII_3P_BP_eff ∧ cIII_3P_BP_eff < 8.5488 := by
  decide +kernel

/-- **Microscopic Breit–Pauli fine-structure brackets across carbon ions (zero fitted `Z_eff`):**
1. Neutral `C (2p² ³P)`: `ζ_core ∈ (32.78, 32.80) cm⁻¹`, `M⁰ ∈ (0.421, 0.423) cm⁻¹`,
   `ζ_eff = ζ_core - 5 M⁰ ∈ (30.67, 30.69) cm⁻¹`, total span `(3/2) ζ_eff ∈ (46.01, 46.03) cm⁻¹`
   (NIST `43.41 cm⁻¹`).
2. `C⁺ (2p ²P°)`: `(3/2) ζ ∈ (64.50, 64.53) cm⁻¹` (NIST `[C II]` `158 μm` line: `63.42 cm⁻¹`).
3. `C³⁺ (2p ²P°)`: `(3/2) ζ ∈ (99.97, 100.00) cm⁻¹` (NIST `107.1 cm⁻¹`).
4. `C²⁺ (2s2p ³P°)`: total span `(3/2) ζ ∈ (74.92, 74.95) cm⁻¹` (`93.7%` of NIST `79.96 cm⁻¹`).
5. Exact `2 : 1` Landé interval rule for `³P_{0,1,2}` and exact `L = 0` vanishing first-order
   spin–orbit splitting for half-filled `C⁻ (2p³ ⁴S°_{3/2})`. -/
theorem carbon_breit_pauli_fine_structure_brackets :
    let zetaPref : ℝ := (1 / 2 : ℝ) * cAlpha ^ 2 * (cHa12 / cCmToEv)
    let spanPref : ℝ := (3 / 2 : ℝ) * zetaPref
    let zeta_C_core : ℝ := zetaPref * (cNeutral_BP_core : ℝ)
    let M0_C : ℝ := (1 / 2 : ℝ) * zetaPref * (cNeutral_D2p2p : ℝ)
    let zeta_C_full : ℝ := zetaPref * (cNeutral_BP_full : ℝ)
    let span_C : ℝ := spanPref * (cNeutral_BP_full : ℝ)
    let span_Cp : ℝ := spanPref * (cII_BP_eff : ℝ)
    let span_C3p : ℝ := spanPref * (cIV_BP_eff : ℝ)
    let span_C2p_3P : ℝ := spanPref * (cIII_3P_BP_eff : ℝ)
    32.78 < zeta_C_core ∧ zeta_C_core < 32.80 ∧
      0.421 < M0_C ∧ M0_C < 0.423 ∧
      30.67 < zeta_C_full ∧ zeta_C_full < 30.69 ∧
      46.01 < span_C ∧ span_C < 46.03 ∧
      64.50 < span_Cp ∧ span_Cp < 64.53 ∧
      99.97 < span_C3p ∧ span_C3p < 100.00 ∧
      74.92 < span_C2p_3P ∧ span_C2p_3P < 74.95 ∧
      -- Exact `L = 0` vanishing first-order spin–orbit factor `(J(J+1) - L(L+1) - S(S+1))/2` for `⁴S_{3/2}`:
      ((3 / 2 : ℝ) * (5 / 2) - 0 * 1 - (3 / 2) * (5 / 2)) / 2 = 0 := by
  dsimp only
  obtain ⟨hc_lo_q, hc_hi_q, hm_lo_q, hm_hi_q, hf_lo_q, hf_hi_q,
    h1_lo_q, h1_hi_q, h3_lo_q, h3_hi_q, h2_lo_q, h2_hi_q⟩ := carbon_breit_pauli_exact_rationals
  have hc_lo := rat_lt_realCast (x := (5.6110 : ℝ)) (by norm_num) hc_lo_q
  have hc_hi := realCast_lt_rat hc_hi_q (x := (5.6112 : ℝ)) (by norm_num)
  have hm_lo := rat_lt_realCast (x := (0.1443 : ℝ)) (by norm_num) hm_lo_q
  have hm_hi := realCast_lt_rat hm_hi_q (x := (0.1444 : ℝ)) (by norm_num)
  have hf_lo := rat_lt_realCast (x := (5.2502 : ℝ)) (by norm_num) hf_lo_q
  have hf_hi := realCast_lt_rat hf_hi_q (x := (5.2504 : ℝ)) (by norm_num)
  have h1_lo := rat_lt_realCast (x := (7.3601 : ℝ)) (by norm_num) h1_lo_q
  have h1_hi := realCast_lt_rat h1_hi_q (x := (7.3603 : ℝ)) (by norm_num)
  have h3_lo := rat_lt_realCast (x := (11.4071 : ℝ)) (by norm_num) h3_lo_q
  have h3_hi := realCast_lt_rat h3_hi_q (x := (11.4073 : ℝ)) (by norm_num)
  have h2_lo := rat_lt_realCast (x := (8.5486 : ℝ)) (by norm_num) h2_lo_q
  have h2_hi := realCast_lt_rat h2_hi_q (x := (8.5488 : ℝ)) (by norm_num)
  set zetaPref : ℝ := (1 / 2 : ℝ) * cAlpha ^ 2 * (cHa12 / cCmToEv)
  have hz_lo : (5.8432 : ℝ) < zetaPref := by norm_num [zetaPref]
  have hz_hi : zetaPref < (5.8436 : ℝ) := by norm_num [zetaPref]
  refine ⟨by nlinarith only [hz_lo, hc_lo], by nlinarith only [hz_lo, hz_hi, hc_lo, hc_hi],
    by nlinarith only [hz_lo, hm_lo], by nlinarith only [hz_lo, hz_hi, hm_lo, hm_hi],
    by nlinarith only [hz_lo, hf_lo], by nlinarith only [hz_lo, hz_hi, hf_lo, hf_hi],
    by nlinarith only [hz_lo, hf_lo], by nlinarith only [hz_lo, hz_hi, hf_lo, hf_hi],
    by nlinarith only [hz_lo, h1_lo], by nlinarith only [hz_lo, hz_hi, h1_lo, h1_hi],
    by nlinarith only [hz_lo, h3_lo], by nlinarith only [hz_lo, hz_hi, h3_lo, h3_hi],
    by nlinarith only [hz_lo, h2_lo], by nlinarith only [hz_lo, hz_hi, h2_lo, h2_hi],
    by norm_num⟩

/-! ### 2. Exact Van Vleck magnetic crossover of neutral `C (2p² ³P_{0,1,2})` -/

/-- Observed NIST fine-structure interval ratio `(E(³P₂) - E(³P₀)) / (E(³P₁) - E(³P₀))`
`= 43.4135 / 16.4167 ≈ 2.644472`. -/
noncomputable abbrev cVV_ratio : ℝ := 434135 / 164167

/-- Exact Van Vleck squared effective magnetic moment `μ_eff²(x)` (in `μ_B²`) for neutral carbon
`2p² ³P_{0,1,2}` as a function of dimensionless inverse temperature `x = ΔE₁₀ / (k_B T)`
with `x₂ = r x` (`r = ΔE₂₀ / ΔE₁₀`):
`μ_eff²(x) = [ (27/2) e^{-x} + (135/2) e^{-x₂} + 4 (1 - e^{-x})/x + 5 (e^{-x} - e^{-x₂})/(x₂ - x) ]`
`/ (1 + 3 e^{-x} + 5 e^{-x₂})`. -/
noncomputable def carbonVanVleckMuSq (x : ℝ) : ℝ :=
  let x2 : ℝ := cVV_ratio * x
  ((27 / 2 : ℝ) * Real.exp (-x) + (135 / 2 : ℝ) * Real.exp (-x2) +
      4 * ((1 - Real.exp (-x)) / x) + 5 * ((Real.exp (-x) - Real.exp (-x2)) / (x2 - x))) /
    (1 + 3 * Real.exp (-x) + 5 * Real.exp (-x2))

/-- **Exact Van Vleck magnetism of neutral carbon `2p² ³P_{0,1,2}`:**
1. Low-temperature limit (`x → ∞`): `μ_eff²(x) → 0` (non-magnetic `J = 0` ground state), while the
   zero-temperature Van Vleck molar susceptibility remains strictly positive:
   `χ_VV(0) = N_A μ₀ (4/3) μ_B² / ΔE₁₀ ∈ (2.65e-7, 2.67e-7) m³/mol` (`(2.11e-2, 2.13e-2) cm³/mol`).
2. High-temperature limit (`x → 0⁺`): the diagonal Boltzmann average `(27/2 + 135/2)/9 = 9` is
   lifted by the exact off-diagonal `J = 0 ↔ 1` and `J = 1 ↔ 2` Van Vleck terms `(4 + 5)/9 = +1` to
   `μ_eff² → 10` (`μ_eff → √10 μ_B = √(L(L+1) + 4 S(S+1)) μ_B ≈ 3.1623 μ_B`).
3. Strict global bounds for all `x > 0`: `0 < μ_eff²(x) < 10`, and quantitative brackets at
   `T = 1 K` (`x = 23.62`, `μ_eff ∈ (0.40, 0.42)`), `T = 23.62 K` (`x = 1`, `μ_eff ∈ (2.30, 2.33)`),
   and `T = 300 K` (`x = 23.62 / 300`, `μ_eff ∈ (3.09, 3.12)`). -/
theorem carbon_van_vleck_magnetism :
    let dE10_J : ℝ := 16.4167 * cH * cC * 100
    let chi_VV0_SI : ℝ := cNA * cMu0 * (4 / 3 : ℝ) * cMuB ^ 2 / dE10_J
    let chi_VV0_cgs : ℝ := chi_VV0_SI * 1e6 / (4 * π)
    Filter.Tendsto carbonVanVleckMuSq Filter.atTop (nhds (0 : ℝ)) ∧
    Filter.Tendsto carbonVanVleckMuSq (nhdsWithin 0 (Set.Ioi 0)) (nhds (10 : ℝ)) ∧
    (((27 / 2 : ℝ) + 135 / 2) / 9 = 9 ∧ ((4 : ℝ) + 5) / 9 = 1 ∧ (9 : ℝ) + 1 = 10) ∧
    (∀ x : ℝ, 0 < x → (0 : ℝ) < carbonVanVleckMuSq x ∧ carbonVanVleckMuSq x < 10) ∧
    (2.65e-7 < chi_VV0_SI ∧ chi_VV0_SI < 2.67e-7) ∧
    (2.11e-2 < chi_VV0_cgs ∧ chi_VV0_cgs < 2.13e-2) ∧
    (0.40 < Real.sqrt (carbonVanVleckMuSq 23.62) ∧
      Real.sqrt (carbonVanVleckMuSq 23.62) < 0.42) ∧
    (2.30 < Real.sqrt (carbonVanVleckMuSq 1) ∧
      Real.sqrt (carbonVanVleckMuSq 1) < 2.33) ∧
    (3.09 < Real.sqrt (carbonVanVleckMuSq (23.62 / 300)) ∧
      Real.sqrt (carbonVanVleckMuSq (23.62 / 300)) < 3.12) := by
  dsimp only
  have hr_gt1 : (1 : ℝ) < cVV_ratio := by norm_num [cVV_ratio]
  have hr_pos : (0 : ℝ) < cVV_ratio := by linarith
  have hrm1_pos : (0 : ℝ) < cVV_ratio - 1 := by linarith
  -- 1. T → 0 (x → +∞): μ_eff²(x) → 0
  have hexp1_top : Filter.Tendsto (fun x : ℝ => Real.exp (-x)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
  have hexp2_top : Filter.Tendsto (fun x : ℝ => Real.exp (-(cVV_ratio * x))) Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun x : ℝ => -(cVV_ratio * x)) Filter.atTop Filter.atBot := by
      have h1 : Filter.Tendsto (fun x : ℝ => cVV_ratio * x) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop hr_pos Filter.tendsto_id
      exact Filter.tendsto_neg_atTop_atBot.comp h1
    exact Real.tendsto_exp_atBot.comp hmul
  have hlim_top : Filter.Tendsto carbonVanVleckMuSq Filter.atTop (nhds (0 : ℝ)) := by
    have hq1 : Filter.Tendsto (fun x : ℝ => (1 - Real.exp (-x)) / x) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.sub hexp1_top).div_atTop Filter.tendsto_id
    have hq2 : Filter.Tendsto (fun x : ℝ => (Real.exp (-x) - Real.exp (-(cVV_ratio * x))) / (cVV_ratio * x - x))
        Filter.atTop (nhds 0) := by
      have hden_top : Filter.Tendsto (fun x : ℝ => cVV_ratio * x - x) Filter.atTop Filter.atTop := by
        have h1 : Filter.Tendsto (fun x : ℝ => (cVV_ratio - 1) * x) Filter.atTop Filter.atTop :=
          Filter.Tendsto.const_mul_atTop hrm1_pos Filter.tendsto_id
        exact h1.congr (fun x => by ring)
      simpa using (hexp1_top.sub hexp2_top).div_atTop hden_top
    have hnum : Filter.Tendsto
        (fun x : ℝ => (27 / 2 : ℝ) * Real.exp (-x) + (135 / 2 : ℝ) * Real.exp (-(cVV_ratio * x)) +
          4 * ((1 - Real.exp (-x)) / x) +
          5 * ((Real.exp (-x) - Real.exp (-(cVV_ratio * x))) / (cVV_ratio * x - x)))
        Filter.atTop (nhds 0) := by
      have hA := (tendsto_const_nhds (x := (27 / 2 : ℝ))).mul hexp1_top
      have hB := (tendsto_const_nhds (x := (135 / 2 : ℝ))).mul hexp2_top
      have hC := (tendsto_const_nhds (x := (4 : ℝ))).mul hq1
      have hD := (tendsto_const_nhds (x := (5 : ℝ))).mul hq2
      simpa using ((hA.add hB).add hC).add hD
    have hden : Filter.Tendsto
        (fun x : ℝ => (1 : ℝ) + 3 * Real.exp (-x) + 5 * Real.exp (-(cVV_ratio * x)))
        Filter.atTop (nhds 1) := by
      have hA := (tendsto_const_nhds (x := (3 : ℝ))).mul hexp1_top
      have hB := (tendsto_const_nhds (x := (5 : ℝ))).mul hexp2_top
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hA).add hB
    have hq := hnum.div hden (by norm_num : (1 : ℝ) ≠ 0)
    rw [zero_div] at hq
    exact hq
  -- 2. T → ∞ (x → 0⁺): μ_eff²(x) → 10
  have hlim_zero : Filter.Tendsto carbonVanVleckMuSq (nhdsWithin 0 (Set.Ioi 0)) (nhds (10 : ℝ)) := by
    have hexp1_0 : Filter.Tendsto (fun x : ℝ => Real.exp (-x)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h0 : Filter.Tendsto (fun x : ℝ => Real.exp (-x)) (nhds (0 : ℝ)) (nhds (Real.exp (-(0 : ℝ)))) :=
        (Real.continuous_exp.comp continuous_neg).continuousAt.tendsto
      simpa using h0.mono_left nhdsWithin_le_nhds
    have hexp2_0 : Filter.Tendsto (fun x : ℝ => Real.exp (-(cVV_ratio * x)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hc : Continuous (fun x : ℝ => Real.exp (-(cVV_ratio * x))) :=
        Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul continuous_id))
      have h0 := hc.continuousAt (x := (0 : ℝ))
      simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
    have hslope : ∀ c : ℝ, c ≠ 0 →
        Filter.Tendsto (fun x : ℝ => (1 - Real.exp (-(c * x))) / (c * x))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      intro c hc
      have hlin : HasDerivAt (fun x : ℝ => -(c * x)) (-c) (0 : ℝ) := by
        refine (((hasDerivAt_id (0 : ℝ)).const_mul c).neg).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x => by simp) |>.congr_deriv (by ring)
      have h1' : HasDerivAt (fun x : ℝ => Real.exp (-(c * x))) (-c) (0 : ℝ) :=
        hlin.exp.congr_deriv (by simp)
      have hd : HasDerivAt (fun x : ℝ => (1 : ℝ) - Real.exp (-(c * x))) c (0 : ℝ) := by
        have hsub := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1'
        convert hsub using 1; ring
      have hs : Filter.Tendsto (fun x : ℝ => (1 - Real.exp (-(c * x))) / x)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds c) := by
        simpa [smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero_right
      have hdiv := hs.div_const c
      rw [div_self hc] at hdiv
      exact hdiv.congr (fun x => by field_simp [hc])
    have hq1 : Filter.Tendsto (fun x : ℝ => (1 - Real.exp (-x)) / x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa using hslope 1 one_ne_zero
    have hq2 : Filter.Tendsto (fun x : ℝ => (Real.exp (-x) - Real.exp (-(cVV_ratio * x))) / (cVV_ratio * x - x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h1 := hexp1_0.mul (hslope (cVV_ratio - 1) hrm1_pos.ne')
      rw [one_mul] at h1
      refine h1.congr (fun x => ?_)
      have hexp_eq : Real.exp (-x) * (1 - Real.exp (-((cVV_ratio - 1) * x))) =
          Real.exp (-x) - Real.exp (-(cVV_ratio * x)) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      have hden_eq : (cVV_ratio - 1) * x = cVV_ratio * x - x := by ring
      rw [mul_div_assoc', hexp_eq, hden_eq]
    have hnum : Filter.Tendsto
        (fun x : ℝ => (27 / 2 : ℝ) * Real.exp (-x) + (135 / 2 : ℝ) * Real.exp (-(cVV_ratio * x)) +
          4 * ((1 - Real.exp (-x)) / x) +
          5 * ((Real.exp (-x) - Real.exp (-(cVV_ratio * x))) / (cVV_ratio * x - x)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 90) := by
      have htot := (((tendsto_const_nhds (x := (27 / 2 : ℝ))).mul hexp1_0).add
        ((tendsto_const_nhds (x := (135 / 2 : ℝ))).mul hexp2_0)).add
        ((tendsto_const_nhds (x := (4 : ℝ))).mul hq1) |>.add
        ((tendsto_const_nhds (x := (5 : ℝ))).mul hq2)
      have h90 : (27 / 2 : ℝ) * 1 + (135 / 2 : ℝ) * 1 + 4 * 1 + 5 * 1 = 90 := by norm_num
      rwa [h90] at htot
    have hden : Filter.Tendsto
        (fun x : ℝ => (1 : ℝ) + 3 * Real.exp (-x) + 5 * Real.exp (-(cVV_ratio * x)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 9) := by
      have htot := ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (3 : ℝ))).mul hexp1_0)).add
        ((tendsto_const_nhds (x := (5 : ℝ))).mul hexp2_0)
      have h9 : (1 : ℝ) + 3 * 1 + 5 * 1 = 9 := by norm_num
      rwa [h9] at htot
    have hq := hnum.div hden (by norm_num : (9 : ℝ) ≠ 0)
    have h10 : (90 : ℝ) / 9 = 10 := by norm_num
    rwa [h10] at hq
  -- 3. Strict global bounds 0 < μ_eff²(x) < 10 for all x > 0
  have hglobal : ∀ x : ℝ, 0 < x → (0 : ℝ) < carbonVanVleckMuSq x ∧ carbonVanVleckMuSq x < 10 := by
    intro x hx
    unfold carbonVanVleckMuSq
    dsimp only
    set x2 : ℝ := cVV_ratio * x
    have hdx_pos : 0 < x2 - x := by
      have : x2 - x = (cVV_ratio - 1) * x := by dsimp only [x2]; ring
      rw [this]; positivity
    have he1_pos : 0 < Real.exp (-x) := Real.exp_pos _
    have he2_pos : 0 < Real.exp (-x2) := Real.exp_pos _
    have he1_lt1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have he2_lt_e1 : Real.exp (-x2) < Real.exp (-x) := Real.exp_lt_exp.mpr (by linarith)
    have hden_pos : 0 < 1 + 3 * Real.exp (-x) + 5 * Real.exp (-x2) := by linarith
    have h1mx_lt : 1 - Real.exp (-x) < x := by
      have h := Real.add_one_lt_exp (by linarith : -x ≠ 0); linarith
    have hq1_pos : 0 < (1 - Real.exp (-x)) / x := div_pos (by linarith) hx
    have hq1_lt1 : (1 - Real.exp (-x)) / x < 1 := (div_lt_one hx).mpr h1mx_lt
    have hq2_pos : 0 < (Real.exp (-x) - Real.exp (-x2)) / (x2 - x) :=
      div_pos (by linarith) hdx_pos
    have hq2_lt_e1 : (Real.exp (-x) - Real.exp (-x2)) / (x2 - x) < Real.exp (-x) := by
      rw [div_lt_iff₀ hdx_pos]
      have h := Real.add_one_lt_exp (by linarith : -(x2 - x) ≠ 0)
      have heq : Real.exp (-x2) = Real.exp (-x) * Real.exp (-(x2 - x)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [heq]
      nlinarith only [he1_pos, h]
    constructor
    · exact div_pos (by linarith only [he1_pos, he2_pos, hq1_pos, hq2_pos]) hden_pos
    · rw [div_lt_iff₀ hden_pos]
      linarith only [he1_lt1, he2_lt_e1, hq1_lt1, hq2_lt_e1]
  -- 4. Zero-T Van Vleck susceptibility χ_VV(0)
  set dE10_J : ℝ := 16.4167 * cH * cC * 100
  set chi_VV0_SI : ℝ := cNA * cMu0 * (4 / 3 : ℝ) * cMuB ^ 2 / dE10_J
  have hchi_lo : (2.65e-7 : ℝ) < chi_VV0_SI := by norm_num [chi_VV0_SI, dE10_J]
  have hchi_hi : chi_VV0_SI < (2.67e-7 : ℝ) := by norm_num [chi_VV0_SI, dE10_J]
  have hpi_lo : (3.1415 : ℝ) < π := pi_gt_d4
  have hpi_hi : π < (3.1416 : ℝ) := pi_lt_d4
  have hpi_pos : (0 : ℝ) < 4 * π := by linarith
  have hcgs_lo : (2.11e-2 : ℝ) < chi_VV0_SI * 1e6 / (4 * π) := by
    rw [lt_div_iff₀ hpi_pos]; nlinarith only [hchi_lo, hpi_hi]
  have hcgs_hi : chi_VV0_SI * 1e6 / (4 * π) < (2.13e-2 : ℝ) := by
    rw [div_lt_iff₀ hpi_pos]; nlinarith only [hchi_hi, hpi_lo]
  -- 5. Numerical brackets at T = 1 K (x = 23.62), T = 23.62 K (x = 1), T = 300 K (x = 23.62 / 300)
  -- Helper: e^{-23.62} < 1e-9
  have he23_pos : 0 < Real.exp (-23.62) := Real.exp_pos _
  have he23_hi : Real.exp (-23.62) < 1e-9 := by
    have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h23 : (2.7 : ℝ) ^ 23 < Real.exp 23 := by
      have hpow : Real.exp 23 = (Real.exp 1) ^ 23 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]; exact pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    have hmono : Real.exp 23 < Real.exp 23.62 := Real.exp_lt_exp.mpr (by norm_num)
    have hbig : (1e9 : ℝ) < (2.7 : ℝ) ^ 23 := by norm_num
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 23.62) (by norm_num)]
    linarith only [h23, hmono, hbig]
  have he23_2_pos : 0 < Real.exp (-(cVV_ratio * 23.62)) := Real.exp_pos _
  have he23_2_hi : Real.exp (-(cVV_ratio * 23.62)) < Real.exp (-23.62) :=
    Real.exp_lt_exp.mpr (by norm_num [cVV_ratio])
  have hT1_lo : (0.40 : ℝ) ^ 2 < carbonVanVleckMuSq 23.62 := by
    unfold carbonVanVleckMuSq; dsimp only
    rw [lt_div_iff₀ (by positivity)]
    have hq1_lo : (0.0423 : ℝ) < (1 - Real.exp (-23.62)) / 23.62 := by
      rw [lt_div_iff₀ (by norm_num)]; linarith only [he23_hi]
    have hq2_pos : 0 < (Real.exp (-23.62) - Real.exp (-(cVV_ratio * 23.62))) / (cVV_ratio * 23.62 - 23.62) :=
      div_pos (by linarith only [he23_2_hi]) (by norm_num [cVV_ratio])
    linarith only [he23_pos, he23_hi, he23_2_pos, he23_2_hi, hq1_lo, hq2_pos]
  have hT1_hi : carbonVanVleckMuSq 23.62 < (0.42 : ℝ) ^ 2 := by
    unfold carbonVanVleckMuSq; dsimp only
    rw [div_lt_iff₀ (by positivity)]
    have hq1_hi : (1 - Real.exp (-23.62)) / 23.62 < (0.0424 : ℝ) := by
      rw [div_lt_iff₀ (by norm_num)]; linarith only [he23_pos]
    have hq2_hi : (Real.exp (-23.62) - Real.exp (-(cVV_ratio * 23.62))) / (cVV_ratio * 23.62 - 23.62) < 1e-9 := by
      rw [div_lt_iff₀ (by norm_num [cVV_ratio] : (0 : ℝ) < cVV_ratio * 23.62 - 23.62)]
      have hc : (1e-9 : ℝ) < 1e-9 * (cVV_ratio * 23.62 - 23.62) := by norm_num [cVV_ratio]
      linarith only [he23_hi, he23_2_pos, hc]
    linarith only [he23_pos, he23_hi, he23_2_pos, he23_2_hi, hq1_hi, hq2_hi]
  -- At T = 23.62 K (x = 1): 0.3678 < e^{-1} < 0.3679; 0.0709 < e^{-r} < 0.0712
  have he1_lo : (0.3678 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
    exact lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he1_hi : Real.exp (-1) < (0.3679 : ℝ) := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    exact lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp_rem_lo : (1.904 : ℝ) < Real.exp (0.644 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.644) 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have hexp_rem_hi : Real.exp (0.645 : ℝ) < (1.907 : ℝ) := by
    have h := Real.exp_bound (x := (0.645 : ℝ)) (n := 6) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num at h1; linarith
  have her_lo : (0.0709 : ℝ) < Real.exp (-(cVV_ratio * 1)) := by
    rw [mul_one, Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    have h : Real.exp cVV_ratio < (14.10 : ℝ) :=
      exp_lt_of_decomp 2 (by norm_num [cVV_ratio]) hexp_rem_hi (by norm_num)
    exact lt_trans h (by norm_num)
  have her_hi : Real.exp (-(cVV_ratio * 1)) < (0.0712 : ℝ) := by
    rw [mul_one, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have h : (14.05 : ℝ) < Real.exp cVV_ratio :=
      lt_exp_of_decomp 2 (by norm_num [cVV_ratio]) (by norm_num) hexp_rem_lo (by norm_num)
    exact lt_trans (by norm_num) h
  have hT23_lo : (2.30 : ℝ) ^ 2 < carbonVanVleckMuSq 1 := by
    unfold carbonVanVleckMuSq; dsimp only
    rw [lt_div_iff₀ (by positivity)]
    have hq2_lo : (0.180 : ℝ) < (Real.exp (-1) - Real.exp (-(cVV_ratio * 1))) / (cVV_ratio * 1 - 1) := by
      rw [lt_div_iff₀ (by norm_num [cVV_ratio] : (0 : ℝ) < cVV_ratio * 1 - 1)]
      have hc : (0.180 : ℝ) * (cVV_ratio * 1 - 1) < 0.2961 := by norm_num [cVV_ratio]
      linarith only [he1_lo, her_hi, hc]
    linarith only [he1_lo, he1_hi, her_lo, her_hi, hq2_lo]
  have hT23_hi : carbonVanVleckMuSq 1 < (2.33 : ℝ) ^ 2 := by
    unfold carbonVanVleckMuSq; dsimp only
    rw [div_lt_iff₀ (by positivity)]
    have hq2_hi : (Real.exp (-1) - Real.exp (-(cVV_ratio * 1))) / (cVV_ratio * 1 - 1) < (0.181 : ℝ) := by
      rw [div_lt_iff₀ (by norm_num [cVV_ratio] : (0 : ℝ) < cVV_ratio * 1 - 1)]
      have hc : (0.2971 : ℝ) < 0.181 * (cVV_ratio * 1 - 1) := by norm_num [cVV_ratio]
      linarith only [he1_hi, her_lo, hc]
    linarith only [he1_lo, he1_hi, her_lo, her_hi, hq2_hi]
  -- At T = 300 K (x = 23.62 / 300 ≈ 0.078733, x2 ≈ 0.208208):
  set x300 : ℝ := 23.62 / 300
  have hx300_pos : (0 : ℝ) < x300 := by norm_num [x300]
  have he300_1_lo : (0.9242 : ℝ) < Real.exp (-x300) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    have h := Real.exp_bound (x := x300) (n := 4) (by rw [abs_of_pos hx300_pos]; norm_num [x300]) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num [x300] at h1; linarith
  have he300_1_hi : Real.exp (-x300) < (0.9244 : ℝ) := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg hx300_pos.le 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num [x300] at h; linarith
  have hx300_2_pos : (0 : ℝ) < cVV_ratio * x300 := by norm_num [cVV_ratio, x300]
  have he300_2_lo : (0.8119 : ℝ) < Real.exp (-(cVV_ratio * x300)) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    have h := Real.exp_bound (x := cVV_ratio * x300) (n := 5)
      (by rw [abs_of_pos hx300_2_pos]; norm_num [cVV_ratio, x300]) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num [cVV_ratio, x300] at h1; linarith
  have he300_2_hi : Real.exp (-(cVV_ratio * x300)) < (0.8122 : ℝ) := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg hx300_2_pos.le 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num [cVV_ratio, x300] at h; linarith
  have hT300_lo : (3.09 : ℝ) ^ 2 < carbonVanVleckMuSq x300 := by
    unfold carbonVanVleckMuSq; dsimp only
    rw [lt_div_iff₀ (by positivity)]
    have hq1_lo : (0.960 : ℝ) < (1 - Real.exp (-x300)) / x300 := by
      rw [lt_div_iff₀ hx300_pos]
      have hc : (0.960 : ℝ) * x300 < 0.0756 := by norm_num [x300]
      linarith only [he300_1_hi, hc]
    have hq2_lo : (0.864 : ℝ) < (Real.exp (-x300) - Real.exp (-(cVV_ratio * x300))) / (cVV_ratio * x300 - x300) := by
      rw [lt_div_iff₀ (by norm_num [cVV_ratio, x300] : (0 : ℝ) < cVV_ratio * x300 - x300)]
      have hc : (0.864 : ℝ) * (cVV_ratio * x300 - x300) < 0.1119 := by norm_num [cVV_ratio, x300]
      linarith only [he300_1_lo, he300_2_hi, hc]
    linarith only [he300_1_lo, he300_1_hi, he300_2_lo, he300_2_hi, hq1_lo, hq2_lo]
  have hT300_hi : carbonVanVleckMuSq x300 < (3.12 : ℝ) ^ 2 := by
    unfold carbonVanVleckMuSq; dsimp only
    rw [div_lt_iff₀ (by positivity)]
    have hq1_hi : (1 - Real.exp (-x300)) / x300 < (0.964 : ℝ) := by
      rw [div_lt_iff₀ hx300_pos]
      have hc : (0.07585 : ℝ) < 0.964 * x300 := by norm_num [x300]
      linarith only [he300_1_lo, hc]
    have hq2_hi : (Real.exp (-x300) - Real.exp (-(cVV_ratio * x300))) / (cVV_ratio * x300 - x300) < (0.870 : ℝ) := by
      rw [div_lt_iff₀ (by norm_num [cVV_ratio, x300] : (0 : ℝ) < cVV_ratio * x300 - x300)]
      have hc : (0.1126 : ℝ) < 0.870 * (cVV_ratio * x300 - x300) := by norm_num [cVV_ratio, x300]
      linarith only [he300_1_hi, he300_2_lo, hc]
    linarith only [he300_1_lo, he300_1_hi, he300_2_lo, he300_2_hi, hq1_hi, hq2_hi]
  exact ⟨hlim_top, hlim_zero, ⟨by norm_num, by norm_num, by norm_num⟩, hglobal,
    ⟨hchi_lo, hchi_hi⟩, ⟨hcgs_lo, hcgs_hi⟩,
    ⟨Real.lt_sqrt_of_sq_lt hT1_lo, sqrt_lt_of_lt_sq (lt_trans (by norm_num) hT1_lo).le (by norm_num) hT1_hi⟩,
    ⟨Real.lt_sqrt_of_sq_lt hT23_lo, sqrt_lt_of_lt_sq (lt_trans (by norm_num) hT23_lo).le (by norm_num) hT23_hi⟩,
    ⟨Real.lt_sqrt_of_sq_lt hT300_lo, sqrt_lt_of_lt_sq (lt_trans (by norm_num) hT300_lo).le (by norm_num) hT300_hi⟩⟩

/-! ### 3. Langevin diamagnetism of closed-shell `C⁴⁺` (`1s²`) and `C²⁺` (`2s² + 2p²` CI) -/

theorem carbon_diamagnetic_susceptibility_brackets :
    let pref : ℝ := cNA * cMu0 * cE ^ 2 * cA0 ^ 2 / (6 * cMe)
    let chi_C4p_SI : ℝ := -pref * cHyll6r2
    let chi_C4p_cgs : ℝ := chi_C4p_SI * 1e6 / (4 * π)
    let r2_C2p_CI : ℝ :=
      cHyll6r2 + 2 * (1 - cIIICI_w2p) * (radMoment cOrb2sIII 2 : ℝ) +
        2 * cIIICI_w2p * (radMoment cOrb2pIII_CI 2 : ℝ)
    let chi_C2p_SI : ℝ := -pref * r2_C2p_CI
    let chi_C2p_cgs : ℝ := chi_C2p_SI * 1e6 / (4 * π)
    (-1.91e-12 : ℝ) < chi_C4p_SI ∧ chi_C4p_SI < -1.90e-12 ∧
      (-1.53e-7 : ℝ) < chi_C4p_cgs ∧ chi_C4p_cgs < -1.51e-7 ∧
      4.85 < r2_C2p_CI ∧ r2_C2p_CI < 4.88 ∧
      (-4.86e-11 : ℝ) < chi_C2p_SI ∧ chi_C2p_SI < -4.83e-11 ∧
      (-3.87e-6 : ℝ) < chi_C2p_cgs ∧ chi_C2p_cgs < -3.84e-6 := by
  dsimp only
  obtain ⟨_, _, hw_lo, hw_hi⟩ := cIIICI_E_and_w2p_bounds
  obtain ⟨_, _, _, _, _, _, _, _, _, hr2s_lo_q, hr2s_hi_q, hr2p_lo_q, hr2p_hi_q⟩ := carbon_iii_slater_exact
  have hr2s_lo := rat_lt_realCast (x := (2.363 : ℝ)) (by norm_num) hr2s_lo_q
  have hr2s_hi := realCast_lt_rat hr2s_hi_q (x := (2.365 : ℝ)) (by norm_num)
  have hr2p_lo := rat_lt_realCast (x := (2.013 : ℝ)) (by norm_num) hr2p_lo_q
  have hr2p_hi := realCast_lt_rat hr2p_hi_q (x := (2.014 : ℝ)) (by norm_num)
  have hr2core_lo : (0.1914 : ℝ) < cHyll6r2 := by norm_num
  have hr2core_hi : cHyll6r2 < (0.1915 : ℝ) := by norm_num
  set r2_CI : ℝ :=
    cHyll6r2 + 2 * (1 - cIIICI_w2p) * (radMoment cOrb2sIII 2 : ℝ) +
      2 * cIIICI_w2p * (radMoment cOrb2pIII_CI 2 : ℝ)
  have hr2CI_lo : (4.86 : ℝ) < r2_CI := by
    dsimp only [r2_CI]; nlinarith only [hr2core_lo, hw_lo, hw_hi, hr2s_lo, hr2p_lo]
  have hr2CI_hi : r2_CI < (4.88 : ℝ) := by
    dsimp only [r2_CI]; nlinarith only [hr2core_hi, hw_lo, hw_hi, hr2s_hi, hr2p_hi]
  set pref : ℝ := cNA * cMu0 * cE ^ 2 * cA0 ^ 2 / (6 * cMe)
  have hpref_lo : (9.952e-12 : ℝ) < pref := by norm_num [pref]
  have hpref_hi : pref < (9.953e-12 : ℝ) := by norm_num [pref]
  have hpi_lo : (3.1415 : ℝ) < π := pi_gt_d4
  have hpi_hi : π < (3.1416 : ℝ) := pi_lt_d4
  have hpi_pos : (0 : ℝ) < 4 * π := by linarith
  have h1 : (-1.91e-12 : ℝ) < -pref * cHyll6r2 := by nlinarith only [hpref_hi, hr2core_hi]
  have h2 : -pref * cHyll6r2 < (-1.90e-12 : ℝ) := by nlinarith only [hpref_lo, hr2core_lo]
  have h3 : (-4.86e-11 : ℝ) < -pref * r2_CI := by nlinarith only [hpref_hi, hr2CI_hi]
  have h4 : -pref * r2_CI < (-4.83e-11 : ℝ) := by nlinarith only [hpref_lo, hr2CI_lo]
  refine ⟨h1, h2, ?_, ?_, by linarith only [hr2CI_lo], hr2CI_hi, h3, h4, ?_, ?_⟩
  · rw [lt_div_iff₀ hpi_pos]; linarith only [h1, hpi_lo]
  · rw [div_lt_iff₀ hpi_pos]; linarith only [h2, hpi_hi]
  · rw [lt_div_iff₀ hpi_pos]; linarith only [h3, hpi_lo]
  · rw [div_lt_iff₀ hpi_pos]; linarith only [h4, hpi_hi]

/-! ### 4. Five-tier static electric dipole polarizability, Pauli-blocking sign reversal, and `C–C` London `C₆` -/

/-- Exact 4-valence-electron 2-parameter Hylleraas–Stark variational polarizability `α = 2 Vᵀ M⁻¹ V`
for neutral carbon `1s² 2s² 2p² (³P)` with exact antisymmetric Pauli projection:
- `M_L = 0` (`|2p_x↑ 2p_y↑⟩`, `is_ML0 = true`): `2p_z↑` is EMPTY, so `2s↑ → 2p_z↑` is UNBLOCKED (`0` subtraction),
  and both occupied `2p` electrons have `⟨cos²θ⟩ = 1/5`.
- `|M_L| = 1` (`|2p_x↑ 2p_z↑⟩`, `is_ML0 = false`): `2p_z↑` is OCCUPIED, so `2s↑ → 2p_z↑` is PAULI-BLOCKED
  (`-(2/3) ⟨2s|r|2p⟩²` in `V₁` and `-(2/3) ⟨2s|r|2p⟩⟨2s|r²|2p⟩` in `V₂`), with `⟨cos²θ⟩` sum `3/5 + 1/5 = 4/5`. -/
def cStarkPol2Param (R2s R2p : RadPoly) (is_ML0 : Bool) : ℚ :=
  let r1s := radMoment R2s 1
  let r2s := radMoment R2s 2
  let r3s := radMoment R2s 3
  let r1p := radMoment R2p 1
  let r2p := radMoment R2p 2
  let r3p := radMoment R2p 3
  let cosSum : ℚ := if is_ML0 then 2 / 5 else 4 / 5
  let pauli1 : ℚ := if is_ML0 then 0 else (2 / 3 : ℚ) * radTransProd R2s R2p 1 1
  let pauli2 : ℚ := if is_ML0 then 0 else (2 / 3 : ℚ) * radTransProd R2s R2p 1 2
  let V1 : ℚ := (2 / 3 : ℚ) * r2s + cosSum * r2p - pauli1
  let V2 : ℚ := (2 / 3 : ℚ) * r3s + cosSum * r3p - pauli2
  let M11 : ℚ := 2
  let M12 : ℚ := (4 / 3 : ℚ) * r1s + (1 / 2 : ℚ) * (2 + cosSum) * r1p
  let M22 : ℚ := 2 * r2s + (1 / 2 : ℚ) * (2 + 3 * cosSum) * r2p
  let det : ℚ := M11 * M22 - M12 * M12
  2 * (M22 * V1 * V1 - 2 * M12 * V1 * V2 + M11 * V2 * V2) / det

/-- **Pauli-projected variational Stark polarizabilities of `C⁺ (2p ²P°)` and neutral `C (2p² ³P)`,
exact tensor sign reversal `α₂(C ³P₂) < 0 < α₂(C⁺ ²P_{3/2})`, and exact `2s → 2p_z` sum-over-states
decomposition (`5 : 3 : 4`):**
- `C⁺` (`2s² 2p`, reusing `bStarkPol2Param`):
  1-STO `α₀ = 6.06`, `α₂ = +0.79 > 0`; 2-STO `α₀ = 6.39`, `α₂ = +0.72 > 0`.
- Neutral `C` (`2s² 2p² ³P`, `cStarkPol2Param`):
  1-STO `α(M_L=0) = 10.64`, `α(|M_L|=1) = 7.87`, `α₀ = 8.79`, `α₂(³P₂) = -0.92 < 0`;
  2-STO `α(M_L=0) = 11.66`, `α(|M_L|=1) = 9.47`, `α₀ = 10.20`, `α₂(³P₂) = -0.73 < 0`
  (benchmark `α₀ = 11.3 a₀³`, `α₂ = -0.77 a₀³`).
- Exact `2s → 2p_z` valence sum-over-states decomposition for neutral `C`
  (`M_L = 0: 2/9 (³D°) + 4/9 (³S°)` vs `|M_L| = 1: 1/6 (³D°) + 1/6 (³P°)`):
  isotropic line strengths `5 : 3 : 4`, `α^{(2s→2p)}(M_L=0) = 8.61 a₀³`, `α^{(2s→2p)}(|M_L|=1) = 5.41 a₀³`,
  `α₀^{(2s→2p)} = 6.48 a₀³`, and `α₂^{(2s→2p)} = -1.07 a₀³ < 0`. -/
theorem carbon_pauli_stark_and_sign_reversal :
    let a0_Cp1 := (bStarkPol2Param cOrb2sII cOrb2pII true + 2 * bStarkPol2Param cOrb2sII cOrb2pII false) / 3
    let a2_Cp1 := (bStarkPol2Param cOrb2sII cOrb2pII false - bStarkPol2Param cOrb2sII cOrb2pII true) / 3
    let a0_Cp2 := (bStarkPol2Param cOrb2sII cOrb2pII_DZ true + 2 * bStarkPol2Param cOrb2sII cOrb2pII_DZ false) / 3
    let a2_Cp2 := (bStarkPol2Param cOrb2sII cOrb2pII_DZ false - bStarkPol2Param cOrb2sII cOrb2pII_DZ true) / 3
    let a0_C1 := (cStarkPol2Param cOrb2sI cOrb2pI true + 2 * cStarkPol2Param cOrb2sI cOrb2pI false) / 3
    let a2_C1 := (cStarkPol2Param cOrb2sI cOrb2pI false - cStarkPol2Param cOrb2sI cOrb2pI true) / 3
    let a0_C2 := (cStarkPol2Param cOrb2sI cOrb2pDZ true + 2 * cStarkPol2Param cOrb2sI cOrb2pDZ false) / 3
    let a2_C2 := (cStarkPol2Param cOrb2sI cOrb2pDZ false - cStarkPol2Param cOrb2sI cOrb2pDZ true) / 3
    let RspSq := radTransProd cOrb2sI cOrb2pDZ 1 1
    let dE_3D : ℚ := 7946 / 27210
    let dE_3P : ℚ := 9330 / 27210
    let dE_3S : ℚ := 13119 / 27210
    let sos_m0 : ℚ := 2 * ((2 / 9 : ℚ) * RspSq / dE_3D + (4 / 9 : ℚ) * RspSq / dE_3S)
    let sos_m1 : ℚ := 2 * ((1 / 6 : ℚ) * RspSq / dE_3D + (1 / 6 : ℚ) * RspSq / dE_3P)
    let sos_0 : ℚ := (sos_m0 + 2 * sos_m1) / 3
    let sos_2 : ℚ := (sos_m1 - sos_m0) / 3
    -- Exact isotropic multiplet line-strength weights `³D : ³P : ³S = 5 : 3 : 4`:
    ((2 / 9 : ℚ) + 2 * (1 / 6) = 5 / 9 ∧ (2 : ℚ) * (1 / 6) = 3 / 9 ∧ (4 / 9 : ℚ) = 4 / 9) ∧
    -- `C⁺` (`α₂ > 0`):
    (6.05 : ℚ) < a0_Cp1 ∧ a0_Cp1 < 6.07 ∧ (0.78 : ℚ) < a2_Cp1 ∧ a2_Cp1 < 0.80 ∧
    (6.39 : ℚ) < a0_Cp2 ∧ a0_Cp2 < 6.40 ∧ (0.71 : ℚ) < a2_Cp2 ∧ a2_Cp2 < 0.73 ∧
    -- Neutral `C` (`α₂ < 0`):
    (10.63 : ℚ) < cStarkPol2Param cOrb2sI cOrb2pI true ∧ cStarkPol2Param cOrb2sI cOrb2pI true < 10.65 ∧
    (7.86 : ℚ) < cStarkPol2Param cOrb2sI cOrb2pI false ∧ cStarkPol2Param cOrb2sI cOrb2pI false < 7.87 ∧
    (8.79 : ℚ) < a0_C1 ∧ a0_C1 < 8.80 ∧ (-0.93 : ℚ) < a2_C1 ∧ a2_C1 < -0.92 ∧
    (11.65 : ℚ) < cStarkPol2Param cOrb2sI cOrb2pDZ true ∧ cStarkPol2Param cOrb2sI cOrb2pDZ true < 11.66 ∧
    (9.47 : ℚ) < cStarkPol2Param cOrb2sI cOrb2pDZ false ∧ cStarkPol2Param cOrb2sI cOrb2pDZ false < 9.48 ∧
    (10.20 : ℚ) < a0_C2 ∧ a0_C2 < 10.21 ∧ (-0.73 : ℚ) < a2_C2 ∧ a2_C2 < -0.72 ∧
    -- Exact sign reversal across `C` vs `C⁺`:
    a2_C2 < 0 ∧ 0 < a2_Cp2 ∧
    -- Exact `2s → 2p_z` sum-over-states decomposition:
    (8.61 : ℚ) < sos_m0 ∧ sos_m0 < 8.62 ∧
    (5.40 : ℚ) < sos_m1 ∧ sos_m1 < 5.42 ∧
    (6.47 : ℚ) < sos_0 ∧ sos_0 < 6.48 ∧
    (-1.07 : ℚ) < sos_2 ∧ sos_2 < -1.06 := by
  decide +kernel

/-- Five-tier static electric dipole polarizability ladder (`C⁴⁺, C³⁺, C²⁺`) and `C–C` London
dispersion coefficient `C₆(C–C) ∈ (39.5, 39.7) E_h a₀⁶`. -/
theorem carbon_polarizability_ladder_and_dispersion :
    let pol_1 : ℝ := 9 / (91 / 16 : ℝ) ^ 4
    let pol_3 : ℝ := liTwoParamPol cHyll3r2 cHyll3s1 cHyll3b1 cHyll3b2
    let pol_6 : ℝ := liTwoParamPol cHyll6r2 cHyll6s1 cHyll6b1 cHyll6b2
    let dE_C3p_dst : ℝ := (cDetEnergy cOrb2pIV 1 : ℝ) - (cDetEnergy cOrb2sIV 0 : ℝ)
    let f_C3p_dst : ℝ := (2 / 3 : ℝ) * dE_C3p_dst * (radTransProd cOrb2sIV cOrb2pIV 1 1 : ℝ)
    let pol_C3p_dst : ℝ := f_C3p_dst / dE_C3p_dst ^ 2
    let dE_C3p_nist : ℝ := 8.004 / cHa12
    let pol_C3p_corr : ℝ := 0.286 / dE_C3p_nist ^ 2
    let pol_C2p_ci : ℝ := cIII_f_ci_nist / cIII_dE_nist ^ 2
    let pol_C2p_corr : ℝ := 0.757 / cIII_dE_nist ^ 2
    let I1_C_Ha : ℝ := 11.260288 / cHa12
    let C6_C : ℝ := (3 / 4 : ℝ) * I1_C_Ha * 11.3 ^ 2
    0.00859 < pol_1 ∧ pol_1 < 0.00861 ∧
      0.00890 < pol_3 ∧ pol_3 < 0.00892 ∧
      0.00897 < pol_6 ∧ pol_6 < 0.00899 ∧
      3.60 < pol_C3p_dst ∧ pol_C3p_dst < 3.64 ∧
      3.29 < pol_C3p_corr ∧ pol_C3p_corr < 3.32 ∧
      3.32 < pol_C2p_ci ∧ pol_C2p_ci < 3.37 ∧
      3.47 < pol_C2p_corr ∧ pol_C2p_corr < 3.49 ∧
      39.5 < C6_C ∧ C6_C < 39.7 := by
  dsimp only
  obtain ⟨_, _, _, _, _, h2s_lo_q, h2s_hi_q, _, _, h2p_lo_q, h2p_hi_q, _, _, _, _, _, _,
    _, _, _, _, _, _, hdip_lo_q, hdip_hi_q⟩ := carbon_iv_slater_exact
  have h2s_lo := rat_lt_realCast (x := (-34.68957 : ℝ)) (by norm_num) h2s_lo_q
  have h2s_hi := realCast_lt_rat h2s_hi_q (x := (-34.68956 : ℝ)) (by norm_num)
  have h2p_lo := rat_lt_realCast (x := (-34.41040 : ℝ)) (by norm_num) h2p_lo_q
  have h2p_hi := realCast_lt_rat h2p_hi_q (x := (-34.41039 : ℝ)) (by norm_num)
  have hdip_lo := rat_lt_realCast (x := (1.5163 : ℝ)) (by norm_num) hdip_lo_q
  have hdip_hi := realCast_lt_rat hdip_hi_q (x := (1.5165 : ℝ)) (by norm_num)
  set dE3 : ℝ := (cDetEnergy cOrb2pIV 1 : ℝ) - (cDetEnergy cOrb2sIV 0 : ℝ)
  have hdE3_lo : (0.27915 : ℝ) < dE3 := by linarith only [h2p_lo, h2s_hi]
  have hdE3_hi : dE3 < (0.27918 : ℝ) := by linarith only [h2p_hi, h2s_lo]
  have hdE3_pos : (0 : ℝ) < dE3 := lt_trans (by norm_num) hdE3_lo
  have hpol3_eq : (2 / 3 : ℝ) * dE3 * (radTransProd cOrb2sIV cOrb2pIV 1 1 : ℝ) / dE3 ^ 2 =
      (2 / 3 : ℝ) * (radTransProd cOrb2sIV cOrb2pIV 1 1 : ℝ) / dE3 := by
    field_simp [hdE3_pos.ne']
  have hC3_dst_lo : (3.60 : ℝ) < (2 / 3 : ℝ) * dE3 * (radTransProd cOrb2sIV cOrb2pIV 1 1 : ℝ) / dE3 ^ 2 := by
    rw [hpol3_eq, lt_div_iff₀ hdE3_pos]; nlinarith only [hdip_lo, hdE3_hi]
  have hC3_dst_hi : (2 / 3 : ℝ) * dE3 * (radTransProd cOrb2sIV cOrb2pIV 1 1 : ℝ) / dE3 ^ 2 < (3.64 : ℝ) := by
    rw [hpol3_eq, div_lt_iff₀ hdE3_pos]; nlinarith only [hdip_hi, hdE3_lo]
  -- C²⁺ CI polarizability:
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hf_lo, hf_hi, _, _⟩ := carbon_iii_spectrum_and_dipole_interference
  have hdEn_lo : (0.46636 : ℝ) < cIII_dE_nist := by norm_num [cIII_dE_nist]
  have hdEn_hi : cIII_dE_nist < (0.46638 : ℝ) := by norm_num [cIII_dE_nist]
  have hdEn_sq_pos : (0 : ℝ) < cIII_dE_nist ^ 2 := sq_pos_of_pos (lt_trans (by norm_num) hdEn_lo)
  have hC2_ci_lo : (3.32 : ℝ) < cIII_f_ci_nist / cIII_dE_nist ^ 2 := by
    rw [lt_div_iff₀ hdEn_sq_pos]; nlinarith only [hf_lo, hdEn_lo, hdEn_hi]
  have hC2_ci_hi : cIII_f_ci_nist / cIII_dE_nist ^ 2 < (3.37 : ℝ) := by
    rw [div_lt_iff₀ hdEn_sq_pos]; nlinarith only [hf_hi, hdEn_lo]
  refine ⟨by norm_num, by norm_num, by norm_num [liTwoParamPol], by norm_num [liTwoParamPol],
    by norm_num [liTwoParamPol], by norm_num [liTwoParamPol],
    hC3_dst_lo, hC3_dst_hi, by norm_num, by norm_num,
    hC2_ci_lo, hC2_ci_hi, by norm_num, by norm_num, by norm_num, by norm_num⟩

end DoubleSpacetimeTheory
