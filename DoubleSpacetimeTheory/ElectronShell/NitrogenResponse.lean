import DoubleSpacetimeTheory.ElectronShell.NitrogenNeutral
import DoubleSpacetimeTheory.ElectronShell.CarbonResponse

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Nitrogen fine structure, six-stage magnetism, diamagnetism, and six-tier static polarizability

This module formalizes Section 6 (electromagnetic responses and fine structure) of
`papers/atoms/dst-007nitrogen.tex` inside double spacetime theory (DST), reusing the certified
`N⁵⁺` Hylleraas core moments (`nHyll3*`, `nHyll6*`), `N V` / `N IV` / `N III` / `N II` / `N I`
orbitals, and shared radial integral helpers (`radGaussScreenD`, `radBlumeWatsonA`,
`bStarkPol2Param`, `cStarkPol2Param`, `liTwoParamPol`):

1. **Microscopic Breit–Pauli spin–orbit + Blume–Watson exchange + open-shell Marvin (`-5 M⁰`)
   fine structure (zero fitted `Z_eff`):**
   - Neutral `N (2p³ ⁴S°_{3/2})`: exact `L = 0` vanishing first-order spin–orbit splitting.
   - `N⁺ (2p² ³P)`: `ζ_core = 96.11 cm⁻¹`, `M⁰ = 1.013 cm⁻¹`, `ζ_eff = 91.04 cm⁻¹`,
     total span `(3/2) ζ_eff = 136.57 cm⁻¹` (NIST `130.80 cm⁻¹`), exact `2 : 1` Landé interval rule.
   - `N²⁺ (2p ²P°)`: `177.13 cm⁻¹` (NIST `[N III]` `57.3 μm` cooling line: `174.4 cm⁻¹`).
   - `N³⁺ (2s2p ³P°)` on 2-STO `2p` with open parallel-spin `-3 D(2p,2s) + 6 A(2p,2s)`:
     `212.50 cm⁻¹` (NIST `207.4 cm⁻¹`).
   - `N⁴⁺ (2p ²P°)` on 2-STO `2p`: `265.17 cm⁻¹` (NIST `258.7 cm⁻¹`).
2. **Six-stage magnetism & exact Van Vleck crossover of `N⁺ (2p² ³P_{0,1,2})`:**
   - Neutral `N (2p³ ⁴S°_{3/2})`: exact spin-only Curie paramagnet `μ_eff = √15 μ_B ≈ 3.8730 μ_B`.
   - `N⁺ (2p² ³P_{0,1,2})`: exact `T → 0` limit `μ_eff → 0` (non-magnetic `J = 0` ground level)
     with finite zero-temperature Van Vleck molar susceptibility
     `χ_VV(0) ∈ (8.95e-8, 8.98e-8) m³/mol` (`7.13e-3 cm³/mol`), exact `T → ∞` limit
     `μ_eff² → 9 + 1 = 10` (`μ_eff → √10 μ_B`), strict global bounds `0 < μ_eff²(x) < 10`,
     and brackets at `T = 1, 70.12, 300 K`.
3. **Langevin diamagnetism of closed-shell `N⁵⁺` (`1s²`) and `N³⁺` (`2s² + 2p²` CI):**
   `χ_m(N⁵⁺) ∈ (-1.38e-12, -1.37e-12) m³/mol`, `χ_m(N³⁺) ∈ (-3.22e-11, -3.19e-11) m³/mol`.
4. **Six-tier static electric dipole polarizability (`N⁵⁺, N⁴⁺, N³⁺, N²⁺, N⁺, N`), exact
   Pauli-blocking tensor sign law `α₂(N²⁺) > 0 > α₂(N⁺)` with exact spherical vanishing
   `α₂(N ⁴S°) ≡ 0`, and `N–N` London dispersion (`C₆ = 22.12 E_h a₀⁶`).**
-/

open Real

namespace DoubleSpacetimeTheory

/-! ### 1. Microscopic Breit–Pauli + Blume–Watson + Marvin fine structure (zero fitted `Z_eff`) -/

/-- Two-exponent `2p` orbital for `N⁴⁺ (1s² 2p ²P°)` on the unified `1s(107/16)²` core. -/
def nOrb2pV_DZ : RadPoly := [(1, 1, 13 / 5), (3 / 10, 1, 67 / 10)]

/-- Valence orbitals for `N³⁺ (1s² 2s 2p ³P°)` with a two-exponent `2p` orbital. -/
def nOrb2sIV_3P : RadPoly := wilsonOrb2s nCoreExpQ (47 / 20)
def nOrb2pIV_3P_DZ : RadPoly := [(1, 1, 12 / 5), (2 / 5, 1, 11 / 2)]

/-- Core-screened Breit–Pauli + Blume–Watson radial factor for `N⁺ (1s² 2s² 2p² ³P)`
on the 2-STO `2p` orbital `nOrb2pII_DZ`. -/
def nII_BP_core : ℚ :=
  7 * radInvCube nOrb2pII_DZ -
    2 * (radGaussScreenD nOrb2pII_DZ nOrb1s + radGaussScreenD nOrb2pII_DZ nOrb2sII) +
    6 * (radBlumeWatsonA nOrb2pII_DZ nOrb1s + radBlumeWatsonA nOrb2pII_DZ nOrb2sII)

/-- Open-shell `2p–2p` Marvin radial integral `D(2p, 2p)` for `N⁺` (`M⁰ = (α²/4) D(2p, 2p)`). -/
def nII_D2p2p : ℚ := radGaussScreenD nOrb2pII_DZ nOrb2pII_DZ

/-- Full microscopic Breit–Pauli + Blume–Watson + open-shell Marvin (`-5 M⁰`, i.e. `-(5/2) D(2p,2p)`
in units of `α²/2`) spin–orbit radial factor for `N⁺ (2p² ³P)`. -/
def nII_BP_full : ℚ := nII_BP_core - (5 / 2 : ℚ) * nII_D2p2p

/-- Full microscopic Breit–Pauli + Blume–Watson radial factor for `N²⁺ (1s² 2s² 2p ²P°)` on `nOrb2pIII_DZ`. -/
def nIII_BP_eff : ℚ :=
  7 * radInvCube nOrb2pIII_DZ -
    2 * (radGaussScreenD nOrb2pIII_DZ nOrb1s + radGaussScreenD nOrb2pIII_DZ nOrb2sIII) +
    6 * (radBlumeWatsonA nOrb2pIII_DZ nOrb1s + radBlumeWatsonA nOrb2pIII_DZ nOrb2sIII)

/-- Full microscopic Breit–Pauli + Blume–Watson radial factor for `N³⁺ (1s² 2s 2p ³P°)` on `nOrb2pIV_3P_DZ`
(closed `1s²` plus open parallel-spin `2s↑` giving `-3 D(2p, 2s) + 6 A(2p, 2s)`). -/
def nIV_3P_BP_eff : ℚ :=
  7 * radInvCube nOrb2pIV_3P_DZ -
    2 * radGaussScreenD nOrb2pIV_3P_DZ nOrb1s + 6 * radBlumeWatsonA nOrb2pIV_3P_DZ nOrb1s -
    3 * radGaussScreenD nOrb2pIV_3P_DZ nOrb2sIV_3P + 6 * radBlumeWatsonA nOrb2pIV_3P_DZ nOrb2sIV_3P

/-- Full microscopic Breit–Pauli + Blume–Watson radial factor for `N⁴⁺ (1s² 2p ²P°)` on `nOrb2pV_DZ`. -/
def nV_BP_eff : ℚ :=
  7 * radInvCube nOrb2pV_DZ -
    2 * radGaussScreenD nOrb2pV_DZ nOrb1s +
    6 * radBlumeWatsonA nOrb2pV_DZ nOrb1s

theorem nitrogen_breit_pauli_exact_rationals :
    (16.4477 : ℚ) < nII_BP_core ∧ nII_BP_core < 16.4480 ∧
    (0.3467 : ℚ) < nII_D2p2p ∧ nII_D2p2p < 0.3470 ∧
    (15.5805 : ℚ) < nII_BP_full ∧ nII_BP_full < 15.5809 ∧
    (20.2086 : ℚ) < nIII_BP_eff ∧ nIII_BP_eff < 20.2090 ∧
    (24.2430 : ℚ) < nIV_3P_BP_eff ∧ nIV_3P_BP_eff < 24.2434 ∧
    (30.2525 : ℚ) < nV_BP_eff ∧ nV_BP_eff < 30.2529 := by
  decide +kernel

/-- **Microscopic Breit–Pauli fine-structure brackets across nitrogen ions (zero fitted `Z_eff`):**
1. `N⁺ (2p² ³P)`: `ζ_core ∈ (96.09, 96.13) cm⁻¹`, `M⁰ ∈ (1.012, 1.015) cm⁻¹`,
   `ζ_eff = ζ_core - 5 M⁰ ∈ (91.02, 91.07) cm⁻¹`, total span `(3/2) ζ_eff ∈ (136.54, 136.60) cm⁻¹`
   (NIST `130.80 cm⁻¹`).
2. `N²⁺ (2p ²P°)`: `(3/2) ζ ∈ (177.10, 177.17) cm⁻¹` (NIST `[N III]` `57.3 μm` line: `174.4 cm⁻¹`).
3. `N³⁺ (2s2p ³P°)`: total span `(3/2) ζ ∈ (212.46, 212.54) cm⁻¹` (NIST `207.4 cm⁻¹`).
4. `N⁴⁺ (2p ²P°)`: `(3/2) ζ ∈ (265.12, 265.22) cm⁻¹` (NIST `258.7 cm⁻¹`).
5. Exact `L = 0` vanishing first-order spin–orbit splitting for neutral `N (2p³ ⁴S°_{3/2})`. -/
theorem nitrogen_breit_pauli_fine_structure_brackets :
    let zetaPref : ℝ := (1 / 2 : ℝ) * nAlpha ^ 2 * (nHa14 / nCmToEv)
    let spanPref : ℝ := (3 / 2 : ℝ) * zetaPref
    let zeta_Np_core : ℝ := zetaPref * (nII_BP_core : ℝ)
    let M0_Np : ℝ := (1 / 2 : ℝ) * zetaPref * (nII_D2p2p : ℝ)
    let zeta_Np_full : ℝ := zetaPref * (nII_BP_full : ℝ)
    let span_Np : ℝ := spanPref * (nII_BP_full : ℝ)
    let span_N2p : ℝ := spanPref * (nIII_BP_eff : ℝ)
    let span_N3p_3P : ℝ := spanPref * (nIV_3P_BP_eff : ℝ)
    let span_N4p : ℝ := spanPref * (nV_BP_eff : ℝ)
    96.09 < zeta_Np_core ∧ zeta_Np_core < 96.13 ∧
      1.012 < M0_Np ∧ M0_Np < 1.015 ∧
      91.02 < zeta_Np_full ∧ zeta_Np_full < 91.07 ∧
      136.54 < span_Np ∧ span_Np < 136.60 ∧
      177.10 < span_N2p ∧ span_N2p < 177.17 ∧
      212.46 < span_N3p_3P ∧ span_N3p_3P < 212.54 ∧
      265.12 < span_N4p ∧ span_N4p < 265.22 ∧
      ((3 / 2 : ℝ) * (5 / 2) - 0 * 1 - (3 / 2) * (5 / 2)) / 2 = 0 := by
  dsimp only
  obtain ⟨hc_lo_q, hc_hi_q, hm_lo_q, hm_hi_q, hf_lo_q, hf_hi_q,
    h3_lo_q, h3_hi_q, h4_lo_q, h4_hi_q, h5_lo_q, h5_hi_q⟩ := nitrogen_breit_pauli_exact_rationals
  have hc_lo := rat_lt_realCast (x := (16.4477 : ℝ)) (by norm_num) hc_lo_q
  have hc_hi := realCast_lt_rat hc_hi_q (x := (16.4480 : ℝ)) (by norm_num)
  have hm_lo := rat_lt_realCast (x := (0.3467 : ℝ)) (by norm_num) hm_lo_q
  have hm_hi := realCast_lt_rat hm_hi_q (x := (0.3470 : ℝ)) (by norm_num)
  have hf_lo := rat_lt_realCast (x := (15.5805 : ℝ)) (by norm_num) hf_lo_q
  have hf_hi := realCast_lt_rat hf_hi_q (x := (15.5809 : ℝ)) (by norm_num)
  have h3_lo := rat_lt_realCast (x := (20.2086 : ℝ)) (by norm_num) h3_lo_q
  have h3_hi := realCast_lt_rat h3_hi_q (x := (20.2090 : ℝ)) (by norm_num)
  have h4_lo := rat_lt_realCast (x := (24.2430 : ℝ)) (by norm_num) h4_lo_q
  have h4_hi := realCast_lt_rat h4_hi_q (x := (24.2434 : ℝ)) (by norm_num)
  have h5_lo := rat_lt_realCast (x := (30.2525 : ℝ)) (by norm_num) h5_lo_q
  have h5_hi := realCast_lt_rat h5_hi_q (x := (30.2529 : ℝ)) (by norm_num)
  set zetaPref : ℝ := (1 / 2 : ℝ) * nAlpha ^ 2 * (nHa14 / nCmToEv)
  have hz_lo : (5.8432 : ℝ) < zetaPref := by norm_num [zetaPref]
  have hz_hi : zetaPref < (5.8436 : ℝ) := by norm_num [zetaPref]
  refine ⟨by nlinarith only [hz_lo, hc_lo], by nlinarith only [hz_lo, hz_hi, hc_lo, hc_hi],
    by nlinarith only [hz_lo, hm_lo], by nlinarith only [hz_lo, hz_hi, hm_lo, hm_hi],
    by nlinarith only [hz_lo, hf_lo], by nlinarith only [hz_lo, hz_hi, hf_lo, hf_hi],
    by nlinarith only [hz_lo, hf_lo], by nlinarith only [hz_lo, hz_hi, hf_lo, hf_hi],
    by nlinarith only [hz_lo, h3_lo], by nlinarith only [hz_lo, hz_hi, h3_lo, h3_hi],
    by nlinarith only [hz_lo, h4_lo], by nlinarith only [hz_lo, hz_hi, h4_lo, h4_hi],
    by nlinarith only [hz_lo, h5_lo], by nlinarith only [hz_lo, hz_hi, h5_lo, h5_hi],
    by norm_num⟩

/-! ### 2. Six-stage magnetism: Neutral `N (⁴S°)` Curie law & `N⁺ (³P)` Van Vleck crossover -/

/-- Observed NIST fine-structure interval ratio `(E(³P₂) - E(³P₀)) / (E(³P₁) - E(³P₀))`
for `N⁺ (2p² ³P)`: `130.80 / 48.738 ≈ 2.683738`. -/
noncomputable abbrev nVV_ratio : ℝ := 130800 / 48738

/-- Exact Van Vleck squared effective magnetic moment `μ_eff²(x)` (in `μ_B²`) for `N⁺ (2p² ³P_{0,1,2})`
as a function of dimensionless inverse temperature `x = ΔE₁₀ / (k_B T)` with `x₂ = r x`. -/
noncomputable def nPlusVanVleckMuSq (x : ℝ) : ℝ :=
  let x2 : ℝ := nVV_ratio * x
  ((27 / 2 : ℝ) * Real.exp (-x) + (135 / 2 : ℝ) * Real.exp (-x2) +
      4 * ((1 - Real.exp (-x)) / x) + 5 * ((Real.exp (-x) - Real.exp (-x2)) / (x2 - x))) /
    (1 + 3 * Real.exp (-x) + 5 * Real.exp (-x2))

/-- **Neutral `N (⁴S°_{3/2})` exact spin-only Curie paramagnetism & `N⁺ (2p² ³P)` Van Vleck crossover:**
1. Neutral `N (2p³ ⁴S°_{3/2})` (`L = 0`, `S = J = 3/2`, `g = 2`): temperature-independent Curie moment
   `μ_eff² = g² J(J+1) = 15`, `μ_eff = √15 μ_B ∈ (3.872, 3.874) μ_B`.
2. `N⁺ (2p² ³P_{0,1,2})` low-temperature limit (`x → ∞`): `μ_eff²(x) → 0` (non-magnetic `J = 0` ground
   level), with finite zero-temperature Van Vleck molar susceptibility
   `χ_VV(0) = N_A μ₀ (4/3) μ_B² / ΔE₁₀ ∈ (8.95e-8, 8.98e-8) m³/mol` (`(7.12e-3, 7.15e-3) cm³/mol`).
3. `N⁺` high-temperature limit (`x → 0⁺`): `μ_eff²(x) → 9 + 1 = 10` (`μ_eff → √10 μ_B`).
4. Strict global bounds `0 < μ_eff²(x) < 10` for all `x > 0`, and quantitative temperature brackets at
   `T = 1 K` (`x = 70.12`, `μ_eff ∈ (0.23, 0.25)`), `T = 70.12 K` (`x = 1`, `μ_eff ∈ (2.29, 2.32)`),
   and `T = 300 K` (`x = 70.12 / 300`, `μ_eff ∈ (2.96, 2.99)`). -/
theorem nitrogen_magnetism_and_van_vleck :
    let muSq_N : ℝ := (2 : ℝ) ^ 2 * (3 / 2 : ℝ) * (5 / 2 : ℝ)
    let dE10_J : ℝ := 48.738 * nH * nC * 100
    let chi_VV0_SI : ℝ := nNA * nMu0 * (4 / 3 : ℝ) * nMuB ^ 2 / dE10_J
    let chi_VV0_cgs : ℝ := chi_VV0_SI * 1e6 / (4 * π)
    muSq_N = 15 ∧
    (3.872 < Real.sqrt muSq_N ∧ Real.sqrt muSq_N < 3.874) ∧
    Filter.Tendsto nPlusVanVleckMuSq Filter.atTop (nhds (0 : ℝ)) ∧
    Filter.Tendsto nPlusVanVleckMuSq (nhdsWithin 0 (Set.Ioi 0)) (nhds (10 : ℝ)) ∧
    (∀ x : ℝ, 0 < x → (0 : ℝ) < nPlusVanVleckMuSq x ∧ nPlusVanVleckMuSq x < 10) ∧
    (8.95e-8 < chi_VV0_SI ∧ chi_VV0_SI < 8.98e-8) ∧
    (7.12e-3 < chi_VV0_cgs ∧ chi_VV0_cgs < 7.15e-3) ∧
    (0.23 < Real.sqrt (nPlusVanVleckMuSq 70.12) ∧
      Real.sqrt (nPlusVanVleckMuSq 70.12) < 0.25) ∧
    (2.29 < Real.sqrt (nPlusVanVleckMuSq 1) ∧
      Real.sqrt (nPlusVanVleckMuSq 1) < 2.32) ∧
    (2.96 < Real.sqrt (nPlusVanVleckMuSq (70.12 / 300)) ∧
      Real.sqrt (nPlusVanVleckMuSq (70.12 / 300)) < 2.99) := by
  dsimp only
  have hmuN_eq : (2 : ℝ) ^ 2 * (3 / 2 : ℝ) * (5 / 2 : ℝ) = 15 := by norm_num
  have hmuN_lo : (3.872 : ℝ) < Real.sqrt ((2 : ℝ) ^ 2 * (3 / 2 : ℝ) * (5 / 2 : ℝ)) := by
    rw [hmuN_eq]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hmuN_hi : Real.sqrt ((2 : ℝ) ^ 2 * (3 / 2 : ℝ) * (5 / 2 : ℝ)) < (3.874 : ℝ) := by
    rw [hmuN_eq]; exact sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hr_gt1 : (1 : ℝ) < nVV_ratio := by norm_num [nVV_ratio]
  have hr_pos : (0 : ℝ) < nVV_ratio := by linarith
  have hrm1_pos : (0 : ℝ) < nVV_ratio - 1 := by linarith
  -- 1. T → 0 (x → +∞): μ_eff²(x) → 0
  have hexp1_top : Filter.Tendsto (fun x : ℝ => Real.exp (-x)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
  have hexp2_top : Filter.Tendsto (fun x : ℝ => Real.exp (-(nVV_ratio * x))) Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun x : ℝ => -(nVV_ratio * x)) Filter.atTop Filter.atBot := by
      have h1 : Filter.Tendsto (fun x : ℝ => nVV_ratio * x) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop hr_pos Filter.tendsto_id
      exact Filter.tendsto_neg_atTop_atBot.comp h1
    exact Real.tendsto_exp_atBot.comp hmul
  have hlim_top : Filter.Tendsto nPlusVanVleckMuSq Filter.atTop (nhds (0 : ℝ)) := by
    have hq1 : Filter.Tendsto (fun x : ℝ => (1 - Real.exp (-x)) / x) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.sub hexp1_top).div_atTop Filter.tendsto_id
    have hq2 : Filter.Tendsto (fun x : ℝ => (Real.exp (-x) - Real.exp (-(nVV_ratio * x))) / (nVV_ratio * x - x))
        Filter.atTop (nhds 0) := by
      have hden_top : Filter.Tendsto (fun x : ℝ => nVV_ratio * x - x) Filter.atTop Filter.atTop := by
        have h1 : Filter.Tendsto (fun x : ℝ => (nVV_ratio - 1) * x) Filter.atTop Filter.atTop :=
          Filter.Tendsto.const_mul_atTop hrm1_pos Filter.tendsto_id
        exact h1.congr (fun x => by ring)
      simpa using (hexp1_top.sub hexp2_top).div_atTop hden_top
    have hnum : Filter.Tendsto
        (fun x : ℝ => (27 / 2 : ℝ) * Real.exp (-x) + (135 / 2 : ℝ) * Real.exp (-(nVV_ratio * x)) +
          4 * ((1 - Real.exp (-x)) / x) +
          5 * ((Real.exp (-x) - Real.exp (-(nVV_ratio * x))) / (nVV_ratio * x - x)))
        Filter.atTop (nhds 0) := by
      have hA := (tendsto_const_nhds (x := (27 / 2 : ℝ))).mul hexp1_top
      have hB := (tendsto_const_nhds (x := (135 / 2 : ℝ))).mul hexp2_top
      have hC := (tendsto_const_nhds (x := (4 : ℝ))).mul hq1
      have hD := (tendsto_const_nhds (x := (5 : ℝ))).mul hq2
      simpa using ((hA.add hB).add hC).add hD
    have hden : Filter.Tendsto
        (fun x : ℝ => (1 : ℝ) + 3 * Real.exp (-x) + 5 * Real.exp (-(nVV_ratio * x)))
        Filter.atTop (nhds 1) := by
      have hA := (tendsto_const_nhds (x := (3 : ℝ))).mul hexp1_top
      have hB := (tendsto_const_nhds (x := (5 : ℝ))).mul hexp2_top
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hA).add hB
    have hq := hnum.div hden (by norm_num : (1 : ℝ) ≠ 0)
    rw [zero_div] at hq
    exact hq
  -- 2. T → ∞ (x → 0⁺): μ_eff²(x) → 10
  have hlim_zero : Filter.Tendsto nPlusVanVleckMuSq (nhdsWithin 0 (Set.Ioi 0)) (nhds (10 : ℝ)) := by
    have hexp1_0 : Filter.Tendsto (fun x : ℝ => Real.exp (-x)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h0 : Filter.Tendsto (fun x : ℝ => Real.exp (-x)) (nhds (0 : ℝ)) (nhds (Real.exp (-(0 : ℝ)))) :=
        (Real.continuous_exp.comp continuous_neg).continuousAt.tendsto
      simpa using h0.mono_left nhdsWithin_le_nhds
    have hexp2_0 : Filter.Tendsto (fun x : ℝ => Real.exp (-(nVV_ratio * x)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hc : Continuous (fun x : ℝ => Real.exp (-(nVV_ratio * x))) :=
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
    have hq2 : Filter.Tendsto (fun x : ℝ => (Real.exp (-x) - Real.exp (-(nVV_ratio * x))) / (nVV_ratio * x - x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h1 := hexp1_0.mul (hslope (nVV_ratio - 1) hrm1_pos.ne')
      rw [one_mul] at h1
      refine h1.congr (fun x => ?_)
      have hexp_eq : Real.exp (-x) * (1 - Real.exp (-((nVV_ratio - 1) * x))) =
          Real.exp (-x) - Real.exp (-(nVV_ratio * x)) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      have hden_eq : (nVV_ratio - 1) * x = nVV_ratio * x - x := by ring
      rw [mul_div_assoc', hexp_eq, hden_eq]
    have hnum : Filter.Tendsto
        (fun x : ℝ => (27 / 2 : ℝ) * Real.exp (-x) + (135 / 2 : ℝ) * Real.exp (-(nVV_ratio * x)) +
          4 * ((1 - Real.exp (-x)) / x) +
          5 * ((Real.exp (-x) - Real.exp (-(nVV_ratio * x))) / (nVV_ratio * x - x)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 90) := by
      have htot := (((tendsto_const_nhds (x := (27 / 2 : ℝ))).mul hexp1_0).add
        ((tendsto_const_nhds (x := (135 / 2 : ℝ))).mul hexp2_0)).add
        ((tendsto_const_nhds (x := (4 : ℝ))).mul hq1) |>.add
        ((tendsto_const_nhds (x := (5 : ℝ))).mul hq2)
      have h90 : (27 / 2 : ℝ) * 1 + (135 / 2 : ℝ) * 1 + 4 * 1 + 5 * 1 = 90 := by norm_num
      rwa [h90] at htot
    have hden : Filter.Tendsto
        (fun x : ℝ => (1 : ℝ) + 3 * Real.exp (-x) + 5 * Real.exp (-(nVV_ratio * x)))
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
  have hglobal : ∀ x : ℝ, 0 < x → (0 : ℝ) < nPlusVanVleckMuSq x ∧ nPlusVanVleckMuSq x < 10 := by
    intro x hx
    unfold nPlusVanVleckMuSq
    dsimp only
    set x2 : ℝ := nVV_ratio * x
    have hdx_pos : 0 < x2 - x := by
      have : x2 - x = (nVV_ratio - 1) * x := by dsimp only [x2]; ring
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
  set dE10_J : ℝ := 48.738 * nH * nC * 100
  set chi_VV0_SI : ℝ := nNA * nMu0 * (4 / 3 : ℝ) * nMuB ^ 2 / dE10_J
  have hchi_lo : (8.95e-8 : ℝ) < chi_VV0_SI := by norm_num [chi_VV0_SI, dE10_J]
  have hchi_hi : chi_VV0_SI < (8.98e-8 : ℝ) := by norm_num [chi_VV0_SI, dE10_J]
  have hpi_lo : (3.1415 : ℝ) < π := pi_gt_d4
  have hpi_hi : π < (3.1416 : ℝ) := pi_lt_d4
  have hpi_pos : (0 : ℝ) < 4 * π := by linarith
  have hcgs_lo : (7.12e-3 : ℝ) < chi_VV0_SI * 1e6 / (4 * π) := by
    rw [lt_div_iff₀ hpi_pos]; nlinarith only [hchi_lo, hpi_hi]
  have hcgs_hi : chi_VV0_SI * 1e6 / (4 * π) < (7.15e-3 : ℝ) := by
    rw [div_lt_iff₀ hpi_pos]; nlinarith only [hchi_hi, hpi_lo]
  -- 5. Numerical brackets at T = 1 K (x = 70.12), T = 70.12 K (x = 1), T = 300 K (x = 70.12 / 300)
  -- At T = 1 K: e^{-70.12} < e^{-23} < 1e-9
  have he70_pos : 0 < Real.exp (-70.12) := Real.exp_pos _
  have he70_hi : Real.exp (-70.12) < 1e-9 := by
    have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h23 : (2.7 : ℝ) ^ 23 < Real.exp 23 := by
      have hpow : Real.exp 23 = (Real.exp 1) ^ 23 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]; exact pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    have hmono : Real.exp 23 < Real.exp 70.12 := Real.exp_lt_exp.mpr (by norm_num)
    have hbig : (1e9 : ℝ) < (2.7 : ℝ) ^ 23 := by norm_num
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 70.12) (by norm_num)]
    linarith only [h23, hmono, hbig]
  have he70_2_pos : 0 < Real.exp (-(nVV_ratio * 70.12)) := Real.exp_pos _
  have he70_2_hi : Real.exp (-(nVV_ratio * 70.12)) < Real.exp (-70.12) :=
    Real.exp_lt_exp.mpr (by norm_num [nVV_ratio])
  have hT1_lo : (0.23 : ℝ) ^ 2 < nPlusVanVleckMuSq 70.12 := by
    unfold nPlusVanVleckMuSq; dsimp only
    rw [lt_div_iff₀ (by positivity)]
    have hq1_lo : (0.0142 : ℝ) < (1 - Real.exp (-70.12)) / 70.12 := by
      rw [lt_div_iff₀ (by norm_num)]; linarith only [he70_hi]
    have hq2_pos : 0 < (Real.exp (-70.12) - Real.exp (-(nVV_ratio * 70.12))) / (nVV_ratio * 70.12 - 70.12) :=
      div_pos (by linarith only [he70_2_hi]) (by norm_num [nVV_ratio])
    linarith only [he70_pos, he70_hi, he70_2_pos, he70_2_hi, hq1_lo, hq2_pos]
  have hT1_hi : nPlusVanVleckMuSq 70.12 < (0.25 : ℝ) ^ 2 := by
    unfold nPlusVanVleckMuSq; dsimp only
    rw [div_lt_iff₀ (by positivity)]
    have hq1_hi : (1 - Real.exp (-70.12)) / 70.12 < (0.0143 : ℝ) := by
      rw [div_lt_iff₀ (by norm_num)]; linarith only [he70_pos]
    have hq2_hi : (Real.exp (-70.12) - Real.exp (-(nVV_ratio * 70.12))) / (nVV_ratio * 70.12 - 70.12) < 1e-9 := by
      rw [div_lt_iff₀ (by norm_num [nVV_ratio] : (0 : ℝ) < nVV_ratio * 70.12 - 70.12)]
      have hc : (1e-9 : ℝ) < 1e-9 * (nVV_ratio * 70.12 - 70.12) := by norm_num [nVV_ratio]
      linarith only [he70_hi, he70_2_pos, hc]
    linarith only [he70_pos, he70_hi, he70_2_pos, he70_2_hi, hq1_hi, hq2_hi]
  -- At T = 70.12 K (x = 1): 0.3678 < e^{-1} < 0.3679; 0.0681 < e^{-r} < 0.0685
  have he1_lo : (0.3678 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
    exact lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he1_hi : Real.exp (-1) < (0.3679 : ℝ) := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    exact lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp_rem_lo : (1.979 : ℝ) < Real.exp (0.683 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.683) 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have hexp_rem_hi : Real.exp (0.684 : ℝ) < (1.984 : ℝ) := by
    have h := Real.exp_bound (x := (0.684 : ℝ)) (n := 6) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num at h1; linarith
  have her_lo : (0.0681 : ℝ) < Real.exp (-(nVV_ratio * 1)) := by
    rw [mul_one, Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    have h : Real.exp nVV_ratio < (14.68 : ℝ) :=
      exp_lt_of_decomp 2 (by norm_num [nVV_ratio]) hexp_rem_hi (by norm_num)
    exact lt_trans h (by norm_num)
  have her_hi : Real.exp (-(nVV_ratio * 1)) < (0.0685 : ℝ) := by
    rw [mul_one, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have h : (14.60 : ℝ) < Real.exp nVV_ratio :=
      lt_exp_of_decomp 2 (by norm_num [nVV_ratio]) (by norm_num) hexp_rem_lo (by norm_num)
    exact lt_trans (by norm_num) h
  have hT70_lo : (2.29 : ℝ) ^ 2 < nPlusVanVleckMuSq 1 := by
    unfold nPlusVanVleckMuSq; dsimp only
    rw [lt_div_iff₀ (by positivity)]
    have hq2_lo : (0.177 : ℝ) < (Real.exp (-1) - Real.exp (-(nVV_ratio * 1))) / (nVV_ratio * 1 - 1) := by
      rw [lt_div_iff₀ (by norm_num [nVV_ratio] : (0 : ℝ) < nVV_ratio * 1 - 1)]
      have hc : (0.177 : ℝ) * (nVV_ratio * 1 - 1) < 0.2990 := by norm_num [nVV_ratio]
      linarith only [he1_lo, her_hi, hc]
    linarith only [he1_lo, he1_hi, her_lo, her_hi, hq2_lo]
  have hT70_hi : nPlusVanVleckMuSq 1 < (2.32 : ℝ) ^ 2 := by
    unfold nPlusVanVleckMuSq; dsimp only
    rw [div_lt_iff₀ (by positivity)]
    have hq2_hi : (Real.exp (-1) - Real.exp (-(nVV_ratio * 1))) / (nVV_ratio * 1 - 1) < (0.179 : ℝ) := by
      rw [div_lt_iff₀ (by norm_num [nVV_ratio] : (0 : ℝ) < nVV_ratio * 1 - 1)]
      have hc : (0.3000 : ℝ) < 0.179 * (nVV_ratio * 1 - 1) := by norm_num [nVV_ratio]
      linarith only [he1_hi, her_lo, hc]
    linarith only [he1_lo, he1_hi, her_lo, her_hi, hq2_hi]
  -- At T = 300 K (x = 70.12 / 300 ≈ 0.233733, x2 ≈ 0.627279):
  set x300 : ℝ := 70.12 / 300
  have hx300_pos : (0 : ℝ) < x300 := by norm_num [x300]
  have he300_1_lo : (0.7914 : ℝ) < Real.exp (-x300) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    have h := Real.exp_bound (x := x300) (n := 5) (by rw [abs_of_pos hx300_pos]; norm_num [x300]) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num [x300] at h1; linarith
  have he300_1_hi : Real.exp (-x300) < (0.7917 : ℝ) := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg hx300_pos.le 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num [x300] at h; linarith
  have hx300_2_pos : (0 : ℝ) < nVV_ratio * x300 := by norm_num [nVV_ratio, x300]
  have he300_2_lo : (0.5338 : ℝ) < Real.exp (-(nVV_ratio * x300)) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    have h := Real.exp_bound (x := nVV_ratio * x300) (n := 6)
      (by rw [abs_of_pos hx300_2_pos]; norm_num [nVV_ratio, x300]) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num [nVV_ratio, x300] at h1; linarith
  have he300_2_hi : Real.exp (-(nVV_ratio * x300)) < (0.5343 : ℝ) := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg hx300_2_pos.le 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num [nVV_ratio, x300] at h; linarith
  have hT300_lo : (2.96 : ℝ) ^ 2 < nPlusVanVleckMuSq x300 := by
    unfold nPlusVanVleckMuSq; dsimp only
    rw [lt_div_iff₀ (by positivity)]
    have hq1_lo : (0.890 : ℝ) < (1 - Real.exp (-x300)) / x300 := by
      rw [lt_div_iff₀ hx300_pos]
      have hc : (0.890 : ℝ) * x300 < 0.2082 := by norm_num [x300]
      linarith only [he300_1_hi, hc]
    have hq2_lo : (0.652 : ℝ) < (Real.exp (-x300) - Real.exp (-(nVV_ratio * x300))) / (nVV_ratio * x300 - x300) := by
      rw [lt_div_iff₀ (by norm_num [nVV_ratio, x300] : (0 : ℝ) < nVV_ratio * x300 - x300)]
      have hc : (0.652 : ℝ) * (nVV_ratio * x300 - x300) < 0.2570 := by norm_num [nVV_ratio, x300]
      linarith only [he300_1_lo, he300_2_hi, hc]
    linarith only [he300_1_lo, he300_1_hi, he300_2_lo, he300_2_hi, hq1_lo, hq2_lo]
  have hT300_hi : nPlusVanVleckMuSq x300 < (2.99 : ℝ) ^ 2 := by
    unfold nPlusVanVleckMuSq; dsimp only
    rw [div_lt_iff₀ (by positivity)]
    have hq1_hi : (1 - Real.exp (-x300)) / x300 < (0.894 : ℝ) := by
      rw [div_lt_iff₀ hx300_pos]
      have hc : (0.2087 : ℝ) < 0.894 * x300 := by norm_num [x300]
      linarith only [he300_1_lo, hc]
    have hq2_hi : (Real.exp (-x300) - Real.exp (-(nVV_ratio * x300))) / (nVV_ratio * x300 - x300) < (0.657 : ℝ) := by
      rw [div_lt_iff₀ (by norm_num [nVV_ratio, x300] : (0 : ℝ) < nVV_ratio * x300 - x300)]
      have hc : (0.2580 : ℝ) < 0.657 * (nVV_ratio * x300 - x300) := by norm_num [nVV_ratio, x300]
      linarith only [he300_1_hi, he300_2_lo, hc]
    linarith only [he300_1_lo, he300_1_hi, he300_2_lo, he300_2_hi, hq1_hi, hq2_hi]
  exact ⟨hmuN_eq, ⟨hmuN_lo, hmuN_hi⟩, hlim_top, hlim_zero, hglobal,
    ⟨hchi_lo, hchi_hi⟩, ⟨hcgs_lo, hcgs_hi⟩,
    ⟨Real.lt_sqrt_of_sq_lt hT1_lo, sqrt_lt_of_lt_sq (lt_trans (by norm_num) hT1_lo).le (by norm_num) hT1_hi⟩,
    ⟨Real.lt_sqrt_of_sq_lt hT70_lo, sqrt_lt_of_lt_sq (lt_trans (by norm_num) hT70_lo).le (by norm_num) hT70_hi⟩,
    ⟨Real.lt_sqrt_of_sq_lt hT300_lo, sqrt_lt_of_lt_sq (lt_trans (by norm_num) hT300_lo).le (by norm_num) hT300_hi⟩⟩

/-! ### 3. Langevin diamagnetism of closed-shell `N⁵⁺` (`1s²`) and `N³⁺` (`2s² + 2p²` CI) -/

theorem nitrogen_diamagnetic_susceptibility_brackets :
    let pref : ℝ := nNA * nMu0 * nE ^ 2 * nA0 ^ 2 / (6 * nMe)
    let chi_N5p_SI : ℝ := -pref * nHyll6r2
    let chi_N5p_cgs : ℝ := chi_N5p_SI * 1e6 / (4 * π)
    let r2_N3p_CI : ℝ :=
      nHyll6r2 + 2 * (1 - nIVCI_w2p) * (radMoment nOrb2sIV 2 : ℝ) +
        2 * nIVCI_w2p * (radMoment nOrb2pIV_CI 2 : ℝ)
    let chi_N3p_SI : ℝ := -pref * r2_N3p_CI
    let chi_N3p_cgs : ℝ := chi_N3p_SI * 1e6 / (4 * π)
    (-1.38e-12 : ℝ) < chi_N5p_SI ∧ chi_N5p_SI < -1.37e-12 ∧
      (-1.10e-7 : ℝ) < chi_N5p_cgs ∧ chi_N5p_cgs < -1.08e-7 ∧
      3.21 < r2_N3p_CI ∧ r2_N3p_CI < 3.23 ∧
      (-3.22e-11 : ℝ) < chi_N3p_SI ∧ chi_N3p_SI < -3.19e-11 ∧
      (-2.57e-6 : ℝ) < chi_N3p_cgs ∧ chi_N3p_cgs < -2.54e-6 := by
  dsimp only
  obtain ⟨_, _, hw_lo, hw_hi⟩ := nIVCI_E_and_w2p_bounds
  obtain ⟨_, _, _, _, _, _, _, _, _, hr2s_lo_q, hr2s_hi_q, hr2p_lo_q, hr2p_hi_q⟩ := nitrogen_iv_slater_exact
  have hr2s_lo := rat_lt_realCast (x := (1.561 : ℝ)) (by norm_num) hr2s_lo_q
  have hr2s_hi := realCast_lt_rat hr2s_hi_q (x := (1.562 : ℝ)) (by norm_num)
  have hr2p_lo := rat_lt_realCast (x := (1.280 : ℝ)) (by norm_num) hr2p_lo_q
  have hr2p_hi := realCast_lt_rat hr2p_hi_q (x := (1.281 : ℝ)) (by norm_num)
  have hr2core_lo : (0.13804 : ℝ) < nHyll6r2 := by norm_num
  have hr2core_hi : nHyll6r2 < (0.13806 : ℝ) := by norm_num
  set r2_CI : ℝ :=
    nHyll6r2 + 2 * (1 - nIVCI_w2p) * (radMoment nOrb2sIV 2 : ℝ) +
      2 * nIVCI_w2p * (radMoment nOrb2pIV_CI 2 : ℝ)
  have hr2CI_lo : (3.215 : ℝ) < r2_CI := by
    dsimp only [r2_CI]; nlinarith only [hr2core_lo, hw_lo, hw_hi, hr2s_lo, hr2p_lo]
  have hr2CI_hi : r2_CI < (3.225 : ℝ) := by
    dsimp only [r2_CI]; nlinarith only [hr2core_hi, hw_lo, hw_hi, hr2s_hi, hr2p_hi]
  set pref : ℝ := nNA * nMu0 * nE ^ 2 * nA0 ^ 2 / (6 * nMe)
  have hpref_lo : (9.952e-12 : ℝ) < pref := by norm_num [pref]
  have hpref_hi : pref < (9.953e-12 : ℝ) := by norm_num [pref]
  have hpi_lo : (3.1415 : ℝ) < π := pi_gt_d4
  have hpi_hi : π < (3.1416 : ℝ) := pi_lt_d4
  have hpi_pos : (0 : ℝ) < 4 * π := by linarith
  have h1 : (-1.38e-12 : ℝ) < -pref * nHyll6r2 := by nlinarith only [hpref_hi, hr2core_hi]
  have h2 : -pref * nHyll6r2 < (-1.37e-12 : ℝ) := by nlinarith only [hpref_lo, hr2core_lo]
  have h3 : (-3.22e-11 : ℝ) < -pref * r2_CI := by nlinarith only [hpref_hi, hr2CI_hi]
  have h4 : -pref * r2_CI < (-3.199e-11 : ℝ) := by nlinarith only [hpref_lo, hr2CI_lo]
  refine ⟨h1, h2, ?_, ?_, by linarith only [hr2CI_lo], by linarith only [hr2CI_hi], h3, by linarith only [h4], ?_, ?_⟩
  · rw [lt_div_iff₀ hpi_pos]; linarith only [h1, hpi_lo]
  · rw [div_lt_iff₀ hpi_pos]; linarith only [h2, hpi_hi]
  · rw [lt_div_iff₀ hpi_pos]; linarith only [h3, hpi_lo]
  · rw [div_lt_iff₀ hpi_pos]; linarith only [h4, hpi_hi]

/-! ### 4. Six-tier static polarizability, Pauli sign law (`α₂ > 0 → α₂ < 0 → α₂ ≡ 0`), and `C₆(N–N)` -/

/-- Exact 5-valence-electron 2-parameter Hylleraas–Stark variational polarizability `α = 2 Vᵀ M⁻¹ V`
for half-filled neutral nitrogen `1s² 2s² 2p³ (⁴S°)` with exact antisymmetric Pauli projection:
all three spin-up `2p_x↑, 2p_y↑, 2p_z↑` orbitals are occupied, so `2s↑ → 2p_z↑` is Pauli-blocked
(`-(2/3) ⟨2s|r|2p⟩²` in `V₁` and `-(2/3) ⟨2s|r|2p⟩⟨2s|r²|2p⟩` in `V₂`), the three occupied `2p`
electrons sum to `⟨cos²θ⟩ = 1/5 + 1/5 + 3/5 = 1` isotropically, and the tensor polarizability
vanishes identically (`α₂ ≡ 0`). -/
def nStarkPol2Param (R2s R2p : RadPoly) : ℚ :=
  let r1s := radMoment R2s 1
  let r2s := radMoment R2s 2
  let r3s := radMoment R2s 3
  let r1p := radMoment R2p 1
  let r2p := radMoment R2p 2
  let r3p := radMoment R2p 3
  let pauli1 : ℚ := (2 / 3 : ℚ) * radTransProd R2s R2p 1 1
  let pauli2 : ℚ := (2 / 3 : ℚ) * radTransProd R2s R2p 1 2
  let V1 : ℚ := (2 / 3 : ℚ) * r2s + r2p - pauli1
  let V2 : ℚ := (2 / 3 : ℚ) * r3s + r3p - pauli2
  let M11 : ℚ := 5 / 2
  let M12 : ℚ := (4 / 3 : ℚ) * r1s + 2 * r1p
  let M22 : ℚ := 2 * r2s + 3 * r2p
  let det : ℚ := M11 * M22 - M12 * M12
  2 * (M22 * V1 * V1 - 2 * M12 * V1 * V2 + M11 * V2 * V2) / det

/-- **Pauli-projected variational Stark polarizabilities across `N²⁺ (2p¹) → N⁺ (2p²) → N (2p³ ⁴S°)`
and exact three-stage tensor sign law `α₂(N²⁺) > 0 > α₂(N⁺)` with `α₂(N ⁴S°) = 0`:**
- `N²⁺ (2s² 2p ²P°)` (`bStarkPol2Param`): 1-STO `α₀ = 2.50, α₂ = +0.34 > 0`;
  2-STO `m₀ = 1.94, |m|=1: 2.92`, `α₀ = 2.59, α₂ = +0.325 > 0`.
- `N⁺ (2s² 2p² ³P)` (`cStarkPol2Param`): 1-STO `α₀ = 3.16, α₂ = -0.39 < 0`;
  2-STO `M_L=0: 4.32, |M_L|=1: 3.29`, `α₀ = 3.63, α₂ = -0.341 < 0`.
- Neutral `N (2s² 2p³ ⁴S°)` (`nStarkPol2Param`): 1-STO `α₀ = 4.38`, 2-STO `α₀ = 6.45 a₀³`
  (benchmark `7.43 a₀³`), with exact spherical vanishing `α₂ ≡ 0`. -/
theorem nitrogen_pauli_stark_three_stage_sign_law :
    let a0_N2p1 := (bStarkPol2Param nOrb2sIII nOrb2pIII true + 2 * bStarkPol2Param nOrb2sIII nOrb2pIII false) / 3
    let a2_N2p1 := (bStarkPol2Param nOrb2sIII nOrb2pIII false - bStarkPol2Param nOrb2sIII nOrb2pIII true) / 3
    let a0_N2p2 := (bStarkPol2Param nOrb2sIII nOrb2pIII_DZ true + 2 * bStarkPol2Param nOrb2sIII nOrb2pIII_DZ false) / 3
    let a2_N2p2 := (bStarkPol2Param nOrb2sIII nOrb2pIII_DZ false - bStarkPol2Param nOrb2sIII nOrb2pIII_DZ true) / 3
    let a0_Np1  := (cStarkPol2Param nOrb2sII nOrb2pII true + 2 * cStarkPol2Param nOrb2sII nOrb2pII false) / 3
    let a2_Np1  := (cStarkPol2Param nOrb2sII nOrb2pII false - cStarkPol2Param nOrb2sII nOrb2pII true) / 3
    let a0_Np2  := (cStarkPol2Param nOrb2sII nOrb2pII_DZ true + 2 * cStarkPol2Param nOrb2sII nOrb2pII_DZ false) / 3
    let a2_Np2  := (cStarkPol2Param nOrb2sII nOrb2pII_DZ false - cStarkPol2Param nOrb2sII nOrb2pII_DZ true) / 3
    let a0_N1   := nStarkPol2Param nOrb2sI nOrb2pI
    let a0_N2   := nStarkPol2Param nOrb2sI nOrb2pDZ
    -- `N²⁺` (`α₂ > 0`):
    (2.49 : ℚ) < a0_N2p1 ∧ a0_N2p1 < 2.51 ∧ (0.33 : ℚ) < a2_N2p1 ∧ a2_N2p1 < 0.35 ∧
    (1.93 : ℚ) < bStarkPol2Param nOrb2sIII nOrb2pIII_DZ true ∧
      bStarkPol2Param nOrb2sIII nOrb2pIII_DZ true < 1.95 ∧
    (2.91 : ℚ) < bStarkPol2Param nOrb2sIII nOrb2pIII_DZ false ∧
      bStarkPol2Param nOrb2sIII nOrb2pIII_DZ false < 2.92 ∧
    (2.59 : ℚ) < a0_N2p2 ∧ a0_N2p2 < 2.60 ∧ (0.32 : ℚ) < a2_N2p2 ∧ a2_N2p2 < 0.33 ∧
    -- `N⁺` (`α₂ < 0`):
    (3.16 : ℚ) < a0_Np1 ∧ a0_Np1 < 3.17 ∧ (-0.39 : ℚ) < a2_Np1 ∧ a2_Np1 < -0.38 ∧
    (4.31 : ℚ) < cStarkPol2Param nOrb2sII nOrb2pII_DZ true ∧
      cStarkPol2Param nOrb2sII nOrb2pII_DZ true < 4.32 ∧
    (3.29 : ℚ) < cStarkPol2Param nOrb2sII nOrb2pII_DZ false ∧
      cStarkPol2Param nOrb2sII nOrb2pII_DZ false < 3.30 ∧
    (3.63 : ℚ) < a0_Np2 ∧ a0_Np2 < 3.64 ∧ (-0.35 : ℚ) < a2_Np2 ∧ a2_Np2 < -0.34 ∧
    -- Neutral `N` (`α₂ ≡ 0`):
    (4.38 : ℚ) < a0_N1 ∧ a0_N1 < 4.39 ∧
    (6.45 : ℚ) < a0_N2 ∧ a0_N2 < 6.46 ∧
    -- Strict sign reversal & monotonic isotropic growth `N²⁺ → N⁺ → N`:
    0 < a2_N2p2 ∧ a2_Np2 < 0 ∧ a0_N2p2 < a0_Np2 ∧ a0_Np2 < a0_N2 := by
  decide +kernel

/-- Six-tier static electric dipole polarizability ladder (`N⁵⁺, N⁴⁺, N³⁺`) and `N–N` London
dispersion coefficient `C₆(N–N) ∈ (22.0, 22.3) E_h a₀⁶`. -/
theorem nitrogen_polarizability_ladder_and_dispersion :
    let pol_1 : ℝ := 9 / (107 / 16 : ℝ) ^ 4
    let pol_3 : ℝ := liTwoParamPol nHyll3r2 nHyll3s1 nHyll3b1 nHyll3b2
    let pol_6 : ℝ := liTwoParamPol nHyll6r2 nHyll6s1 nHyll6b1 nHyll6b2
    let dE_N4p_dst : ℝ := (nDetEnergy nOrb2pV 1 : ℝ) - (nDetEnergy nOrb2sV 0 : ℝ)
    let f_N4p_dst : ℝ := (2 / 3 : ℝ) * dE_N4p_dst * (radTransProd nOrb2sV nOrb2pV 1 1 : ℝ)
    let pol_N4p_dst : ℝ := f_N4p_dst / dE_N4p_dst ^ 2
    let dE_N4p_nist : ℝ := 9.998 / nHa14
    let pol_N4p_corr : ℝ := 0.234 / dE_N4p_nist ^ 2
    let pol_N3p_ci : ℝ := nIV_f_ci_nist / nIV_dE_nist ^ 2
    let pol_N3p_corr : ℝ := 0.610 / nIV_dE_nist ^ 2
    let I1_N_Ha : ℝ := 14.53413 / nHa14
    let C6_N : ℝ := (3 / 4 : ℝ) * I1_N_Ha * 7.43 ^ 2
    0.00449 < pol_1 ∧ pol_1 < 0.00451 ∧
      0.00460 < pol_3 ∧ pol_3 < 0.00462 ∧
      0.00468 < pol_6 ∧ pol_6 < 0.00471 ∧
      1.94 < pol_N4p_dst ∧ pol_N4p_dst < 1.96 ∧
      1.72 < pol_N4p_corr ∧ pol_N4p_corr < 1.75 ∧
      1.78 < pol_N3p_ci ∧ pol_N3p_ci < 1.81 ∧
      1.71 < pol_N3p_corr ∧ pol_N3p_corr < 1.73 ∧
      22.0 < C6_N ∧ C6_N < 22.3 := by
  dsimp only
  obtain ⟨_, _, _, _, _, h2s_lo_q, h2s_hi_q, _, _, h2p_lo_q, h2p_hi_q, _, _, _, _, _, _,
    _, _, _, _, _, _, hdip_lo_q, hdip_hi_q⟩ := nitrogen_v_slater_exact
  have h2s_lo := rat_lt_realCast (x := (-48.27711 : ℝ)) (by norm_num) h2s_lo_q
  have h2s_hi := realCast_lt_rat h2s_hi_q (x := (-48.27710 : ℝ)) (by norm_num)
  have h2p_lo := rat_lt_realCast (x := (-47.93750 : ℝ)) (by norm_num) h2p_lo_q
  have h2p_hi := realCast_lt_rat h2p_hi_q (x := (-47.93749 : ℝ)) (by norm_num)
  have hdip_lo := rat_lt_realCast (x := (0.9932 : ℝ)) (by norm_num) hdip_lo_q
  have hdip_hi := realCast_lt_rat hdip_hi_q (x := (0.9934 : ℝ)) (by norm_num)
  set dE4 : ℝ := (nDetEnergy nOrb2pV 1 : ℝ) - (nDetEnergy nOrb2sV 0 : ℝ)
  have hdE4_lo : (0.33960 : ℝ) < dE4 := by linarith only [h2p_lo, h2s_hi]
  have hdE4_hi : dE4 < (0.33962 : ℝ) := by linarith only [h2p_hi, h2s_lo]
  have hdE4_pos : (0 : ℝ) < dE4 := lt_trans (by norm_num) hdE4_lo
  have hpol4_eq : (2 / 3 : ℝ) * dE4 * (radTransProd nOrb2sV nOrb2pV 1 1 : ℝ) / dE4 ^ 2 =
      (2 / 3 : ℝ) * (radTransProd nOrb2sV nOrb2pV 1 1 : ℝ) / dE4 := by
    field_simp [hdE4_pos.ne']
  have hN4_dst_lo : (1.94 : ℝ) < (2 / 3 : ℝ) * dE4 * (radTransProd nOrb2sV nOrb2pV 1 1 : ℝ) / dE4 ^ 2 := by
    rw [hpol4_eq, lt_div_iff₀ hdE4_pos]; nlinarith only [hdip_lo, hdE4_hi]
  have hN4_dst_hi : (2 / 3 : ℝ) * dE4 * (radTransProd nOrb2sV nOrb2pV 1 1 : ℝ) / dE4 ^ 2 < (1.96 : ℝ) := by
    rw [hpol4_eq, div_lt_iff₀ hdE4_pos]; nlinarith only [hdip_hi, hdE4_lo]
  -- N³⁺ CI polarizability:
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hf_lo, hf_hi, _, _⟩ := nitrogen_iv_spectrum_and_dipole_interference
  have hdEn_lo : (0.59551 : ℝ) < nIV_dE_nist := by norm_num [nIV_dE_nist]
  have hdEn_hi : nIV_dE_nist < (0.59554 : ℝ) := by norm_num [nIV_dE_nist]
  have hdEn_sq_pos : (0 : ℝ) < nIV_dE_nist ^ 2 := sq_pos_of_pos (lt_trans (by norm_num) hdEn_lo)
  have hN3_ci_lo : (1.78 : ℝ) < nIV_f_ci_nist / nIV_dE_nist ^ 2 := by
    rw [lt_div_iff₀ hdEn_sq_pos]; nlinarith only [hf_lo, hdEn_lo, hdEn_hi]
  have hN3_ci_hi : nIV_f_ci_nist / nIV_dE_nist ^ 2 < (1.81 : ℝ) := by
    rw [div_lt_iff₀ hdEn_sq_pos]; nlinarith only [hf_hi, hdEn_lo]
  refine ⟨by norm_num, by norm_num, by norm_num [liTwoParamPol], by norm_num [liTwoParamPol],
    by norm_num [liTwoParamPol], by norm_num [liTwoParamPol],
    hN4_dst_lo, hN4_dst_hi, by norm_num, by norm_num,
    hN3_ci_lo, hN3_ci_hi, by norm_num, by norm_num, by norm_num, by norm_num⟩

end DoubleSpacetimeTheory
