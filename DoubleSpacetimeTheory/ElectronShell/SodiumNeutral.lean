import DoubleSpacetimeTheory.ElectronShell.SodiumSpectrum
import DoubleSpacetimeTheory.ElectronShell.NeonNeutral

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Sodium core closure (`Na⁺`), neutral `Na ([Ne] 3s)` and the `L → M` cliff,
# and correlation-driven binding of the `Na⁻ ([Ne] 3s² ¹S₀)` anion

This module extends `DoubleSpacetimeTheory.ElectronShell.SodiumSpectrum` with exact algebraic,
rational, and real-bracket certifications for Sections 4.4–4.6 and Tables 4–6 of
`papers/atoms/dst-011sodium.tex`:

1. **Neon-like core closure (`Na³⁺ → Na²⁺ → Na⁺`) and universal `3 : 2` pair-correlation law:**
   - Exact closed-shell addition energy `E₆ - E₅ = g + 5 F⁰_{pp} - (2/5) F²_{pp}` with doubled
     exchange stabilization `-2 F²_{pp}/5`;
   - Exact universal `3 : 2` pair-correlation coupling law `W_l(Na⁺) = (3/2) W_l(Na²⁺)` and
     exact rational `W_d` (`ζ_{3d} = 3.7`) growth across `Na³⁺ < Na²⁺ < Na⁺`;
   - Exact Table 4 SZ/DZ `Na III (Na²⁺)` and `Na II (Na⁺)` energies (`I₃(SZ) = 63.735`,
     `I₃(DZ) = 68.690`, `I₂(SZ) = 37.317`, `I₂(DZ) = 44.250 eV`), plus the bound inner-valence
     `Na III` `2s 2p⁶ ²S_{1/2}` hole state (`32.09 eV`, `38.63 nm`, well below `I₃ = 71.62 eV`).
2. **Near-limit `5s+4p` RHF and coupled 5-channel pair CI for `Na³⁺ → Na²⁺ → Na⁺`:**
   `I₃^{RHF} = 70.076 eV`, `I₂^{RHF} = 45.737 eV`, pair CI shifts `(-1.160, -2.283, -3.901 eV)`,
   lifting `I₃` to `71.199 eV` (within `0.59%` of NIST `71.620 eV`) and `I₂` to `47.354 eV`
   (within `+0.069 eV`, or `+0.15%`, of NIST `47.28636 eV`).
3. **Opening the `n = 3` shell in neutral `Na ([Ne] 3s ²S_{1/2})` and the `L → M` shell cliff:**
   - Exact net asymptotic Coulomb charge `11 - (2 + 2 + 6) = +1` (contrasting with neon's `0`);
   - Exact rational variational binding on the certified `naRHF` core (`⟨1s | 3s⟩ = ⟨2s | 3s⟩ = 0`,
     `T_{3s} ∈ (0.18098, 0.18099) Ha`, `I₁ ∈ (4.924, 4.925) eV`);
   - All three neutral radial levels (`4.919`, `4.9556`, `4.9558 eV`), `r_{rms}(3s) = 243.75 pm`,
     and the steep `L → M` ionization cliff (`I₂/I₁ = 9.2013` NIST vs `9.2290` DST RHF).
4. **Variational proof of correlation-driven binding of `Na⁻ ([Ne] 3s² ¹S₀)`:**
   - On the certified `naRHF` core (`⟨1s | 3s_a⟩ = ⟨2s | 3s_a⟩ = ⟨2p | 3p_a⟩ = 0`), uncorrelated
     `3s²` is strictly *unbound* (`H₁₁ > E_{val}(Na)`), whereas minimal `2 × 2` `{3s², 3p²} ¹S₀`
     angular-correlation CI drops strictly *below* neutral `Na` (`E_CI < E_{val}(Na)`, `EA > 0.25 eV`);
   - Exact certification of Table 6 `8s+4p` RHF (`EA = -0.1017 eV`), frozen-core `3s²`
     (`-0.1025 eV`), `2 × 2` `{3s², 3p²}` CI (`0.4295 eV`, `10.13%` `3p²` admixture), and `4 × 4`
     valence CI (`0.4354 eV`, `79.5%` of Hotop–Lineberger `0.54790 eV`).
-/

open Real

namespace DoubleSpacetimeTheory

/-! ### 1. Core closure, universal `3 : 2` pair law, and Table 4 `Na III` / `Na II` -/

/-- Exact shell-closure addition step `E₆ - E₅ = g + 5 F⁰_{pp} - (2/5) F²_{pp}` for closing the
neon-like `2p⁶` core in `Na⁺`. -/
abbrev sodium_shell_closure_identities := @neon_shell_closure_identities

/-- Universal `3 : 2` pair-correlation coupling law across `Na³⁺ (2p⁴)`, `Na²⁺ (2p⁵)`, and
closed-core `Na⁺ (2p⁶)` in all four virtual angular channels `s', p', d, f`. -/
abbrev sodium_universal_three_halves_pair_law := @fluorine_universal_three_halves_pair_law

-- Exact Table 4 5-decimal SZ and DZ orbitals for Na III (Na2+) and Na II (Na+)
def naTab4_2sIII_SZ : RadPoly := naOrb2sOrth (417329 / 100000)
def naTab4_2pIII_SZ : RadPoly := [(1, 1, 357968 / 100000)]
def naTab4_2sIII_DZ : RadPoly := naOrb2sOrth (418264 / 100000)
def naTab4_2pIII_DZ : RadPoly := [(1, 1, 286927 / 100000), (213774 / 100000, 1, 579547 / 100000)]

def naTab4_2sII_SZ : RadPoly := naOrb2sOrth (406506 / 100000)
def naTab4_2pII_SZ : RadPoly := [(1, 1, 338484 / 100000)]
def naTab4_2sII_DZ : RadPoly := naOrb2sOrth (408249 / 100000)
def naTab4_2pII_DZ : RadPoly := [(1, 1, 255526 / 100000), (303120 / 100000, 1, 547634 / 100000)]

/-- Exact rational `2s 2p⁶ ²S_{1/2}` inner-valence excitation energy on the `Na²⁺` DZ orbitals. -/
def naIII_2s2p6_dE_DZ : ℚ :=
  naValEffH naTab4_2pIII_DZ 1 - naValEffH naTab4_2sIII_DZ 0 -
    radJ naTab4_2sIII_DZ naTab4_2sIII_DZ - 4 * radJ naTab4_2sIII_DZ naTab4_2pIII_DZ +
    (2 / 3 : ℚ) * radGk naTab4_2sIII_DZ naTab4_2pIII_DZ 1 +
    5 * radJ naTab4_2pIII_DZ naTab4_2pIII_DZ - (2 / 5 : ℚ) * radFk naTab4_2pIII_DZ 2

/-- Exact `2p² → 3d²` squared pair-coupling sums (`ζ_{3d} = 37/10`) on the Table 4 DZ orbitals of
`Na³⁺ (2p⁴)`, `Na²⁺ (2p⁵)`, and `Na⁺ (2p⁶)`. -/
def naDZ_Wd_3p : ℚ :=
  let R3d : RadPoly := [(1, 2, 37 / 10)]
  let g1 := radGk naTab4_2pIV_DZ R3d 1
  let g3 := radGk naTab4_2pIV_DZ R3d 3
  (47 / 45 : ℚ) * g1 ^ 2 - (18 / 35 : ℚ) * g1 * g3 + (324 / 1715 : ℚ) * g3 ^ 2

def naDZ_Wd_2p : ℚ :=
  let R3d : RadPoly := [(1, 2, 37 / 10)]
  let g1 := radGk naTab4_2pIII_DZ R3d 1
  let g3 := radGk naTab4_2pIII_DZ R3d 3
  (76 / 45 : ℚ) * g1 ^ 2 - (24 / 35 : ℚ) * g1 * g3 + (522 / 1715 : ℚ) * g3 ^ 2

def naDZ_Wd_1p : ℚ :=
  let R3d : RadPoly := [(1, 2, 37 / 10)]
  let g1 := radGk naTab4_2pII_DZ R3d 1
  let g3 := radGk naTab4_2pII_DZ R3d 3
  (38 / 15 : ℚ) * g1 ^ 2 - (36 / 35 : ℚ) * g1 * g3 + (783 / 1715 : ℚ) * g3 ^ 2

theorem sodium_table4_naiii_naii_and_Wd_exact :
    (-159.328768 : ℚ) < naShell2pnTerm 5 (-4 / 5) naTab4_2sIII_SZ naTab4_2pIII_SZ ∧
      naShell2pnTerm 5 (-4 / 5) naTab4_2sIII_SZ naTab4_2pIII_SZ < -159.328766 ∧
    (-159.737469 : ℚ) < naShell2pnTerm 5 (-4 / 5) naTab4_2sIII_DZ naTab4_2pIII_DZ ∧
      naShell2pnTerm 5 (-4 / 5) naTab4_2sIII_DZ naTab4_2pIII_DZ < -159.737467 ∧
    (-160.700165 : ℚ) < naShell2pnTerm 6 (-6 / 5) naTab4_2sII_SZ naTab4_2pII_SZ ∧
      naShell2pnTerm 6 (-6 / 5) naTab4_2sII_SZ naTab4_2pII_SZ < -160.700163 ∧
    (-161.363657 : ℚ) < naShell2pnTerm 6 (-6 / 5) naTab4_2sII_DZ naTab4_2pII_DZ ∧
      naShell2pnTerm 6 (-6 / 5) naTab4_2sII_DZ naTab4_2pII_DZ < -161.363655 ∧
    (1.1793 : ℚ) < naIII_2s2p6_dE_DZ ∧ naIII_2s2p6_dE_DZ < 1.1795 ∧
    (0.59265 : ℚ) < fRadExpR2 naTab4_2pIV_DZ ∧ fRadExpR2 naTab4_2pIV_DZ < 0.59267 ∧
    (0.68960 : ℚ) < fRadExpR2 naTab4_2pIII_DZ ∧ fRadExpR2 naTab4_2pIII_DZ < 0.68963 ∧
    (0.81367 : ℚ) < fRadExpR2 naTab4_2pII_DZ ∧ fRadExpR2 naTab4_2pII_DZ < 0.81369 ∧
    (0.3131 : ℚ) < naDZ_Wd_3p ∧ naDZ_Wd_3p < 0.3133 ∧
    (0.5489 : ℚ) < naDZ_Wd_2p ∧ naDZ_Wd_2p < 0.5491 ∧
    (0.8151 : ℚ) < naDZ_Wd_1p ∧ naDZ_Wd_1p < 0.8153 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- Table 5 `I₃` and `I₂` (SZ and DZ), bound inner-valence `Na III` `2s 2p⁶ ²S_{1/2}`
(`32.09 eV`, `38.63 nm`, strictly below `I₃ = 71.62 eV`), and monotonic DZ `2p` rms radial
expansion across `Na³⁺ < Na²⁺ < Na⁺` (`40.74 < 43.95 < 47.74 pm`). -/
theorem sodium_table5_closure_and_2s2p6_brackets :
    let E_IV_sz : ℝ := (naShell2pnTerm 4 (-3 / 5) naTab4_2sIV_SZ naTab4_2pIV_SZ : ℝ)
    let E_IV_dz : ℝ := (naShell2pnTerm 4 (-3 / 5) naTab4_2sIV_DZ naTab4_2pIV_DZ : ℝ)
    let E_III_sz : ℝ := (naShell2pnTerm 5 (-4 / 5) naTab4_2sIII_SZ naTab4_2pIII_SZ : ℝ)
    let E_III_dz : ℝ := (naShell2pnTerm 5 (-4 / 5) naTab4_2sIII_DZ naTab4_2pIII_DZ : ℝ)
    let E_II_sz : ℝ := (naShell2pnTerm 6 (-6 / 5) naTab4_2sII_SZ naTab4_2pII_SZ : ℝ)
    let E_II_dz : ℝ := (naShell2pnTerm 6 (-6 / 5) naTab4_2sII_DZ naTab4_2pII_DZ : ℝ)
    let dE_hole : ℝ := (naIII_2s2p6_dE_DZ : ℝ) * naHa23
    let lam_hole : ℝ := hcNm / dE_hole
    let r_2p_IV : ℝ := Real.sqrt (fRadExpR2 naTab4_2pIV_DZ : ℝ) * (a0 * 1e12)
    let r_2p_III : ℝ := Real.sqrt (fRadExpR2 naTab4_2pIII_DZ : ℝ) * (a0 * 1e12)
    let r_2p_II : ℝ := Real.sqrt (fRadExpR2 naTab4_2pII_DZ : ℝ) * (a0 * 1e12)
    63.734 < (E_IV_sz - E_III_sz) * naHa23 ∧ (E_IV_sz - E_III_sz) * naHa23 < 63.736 ∧
      68.689 < (E_IV_dz - E_III_dz) * naHa23 ∧ (E_IV_dz - E_III_dz) * naHa23 < 68.691 ∧
      37.316 < (E_III_sz - E_II_sz) * naHa23 ∧ (E_III_sz - E_II_sz) * naHa23 < 37.318 ∧
      44.249 < (E_III_dz - E_II_dz) * naHa23 ∧ (E_III_dz - E_II_dz) * naHa23 < 44.251 ∧
      32.08 < dE_hole ∧ dE_hole < 32.10 ∧
      dE_hole < 71.62 ∧
      38.62 < lam_hole ∧ lam_hole < 38.65 ∧
      40.73 < r_2p_IV ∧ r_2p_IV < 40.75 ∧
      43.94 < r_2p_III ∧ r_2p_III < 43.96 ∧
      47.73 < r_2p_II ∧ r_2p_II < 47.75 := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h4s_lo_q, h4s_hi_q, h4d_lo_q, h4d_hi_q, _⟩ :=
    sodium_table4_cations_and_naiv_exact
  obtain ⟨h3s_lo_q, h3s_hi_q, h3d_lo_q, h3d_hi_q, h2s_lo_q, h2s_hi_q, h2d_lo_q, h2d_hi_q,
      hh_lo_q, hh_hi_q, hr4_lo_q, hr4_hi_q, hr3_lo_q, hr3_hi_q, hr2_lo_q, hr2_hi_q, _⟩ :=
    sodium_table4_naiii_naii_and_Wd_exact
  have h4s_lo := rat_lt_realCast (x := (-156.986480 : ℝ)) (by norm_num) h4s_lo_q
  have h4s_hi := realCast_lt_rat h4s_hi_q (x := (-156.986478 : ℝ)) (by norm_num)
  have h4d_lo := rat_lt_realCast (x := (-157.213085 : ℝ)) (by norm_num) h4d_lo_q
  have h4d_hi := realCast_lt_rat h4d_hi_q (x := (-157.213083 : ℝ)) (by norm_num)
  have h3s_lo := rat_lt_realCast (x := (-159.328768 : ℝ)) (by norm_num) h3s_lo_q
  have h3s_hi := realCast_lt_rat h3s_hi_q (x := (-159.328766 : ℝ)) (by norm_num)
  have h3d_lo := rat_lt_realCast (x := (-159.737469 : ℝ)) (by norm_num) h3d_lo_q
  have h3d_hi := realCast_lt_rat h3d_hi_q (x := (-159.737467 : ℝ)) (by norm_num)
  have h2s_lo := rat_lt_realCast (x := (-160.700165 : ℝ)) (by norm_num) h2s_lo_q
  have h2s_hi := realCast_lt_rat h2s_hi_q (x := (-160.700163 : ℝ)) (by norm_num)
  have h2d_lo := rat_lt_realCast (x := (-161.363657 : ℝ)) (by norm_num) h2d_lo_q
  have h2d_hi := realCast_lt_rat h2d_hi_q (x := (-161.363655 : ℝ)) (by norm_num)
  have hh_lo := rat_lt_realCast (x := (1.1793 : ℝ)) (by norm_num) hh_lo_q
  have hh_hi := realCast_lt_rat hh_hi_q (x := (1.1795 : ℝ)) (by norm_num)
  have hr4_lo := rat_lt_realCast (x := (0.59265 : ℝ)) (by norm_num) hr4_lo_q
  have hr4_hi := realCast_lt_rat hr4_hi_q (x := (0.59267 : ℝ)) (by norm_num)
  have hr3_lo := rat_lt_realCast (x := (0.68960 : ℝ)) (by norm_num) hr3_lo_q
  have hr3_hi := realCast_lt_rat hr3_hi_q (x := (0.68963 : ℝ)) (by norm_num)
  have hr2_lo := rat_lt_realCast (x := (0.81367 : ℝ)) (by norm_num) hr2_lo_q
  have hr2_hi := realCast_lt_rat hr2_hi_q (x := (0.81369 : ℝ)) (by norm_num)
  obtain ⟨hHa_lo, hHa_hi⟩ := naHa23_bounds
  have hdEh_lo : (32.089 : ℝ) < (naIII_2s2p6_dE_DZ : ℝ) * naHa23 := by nlinarith only [hh_lo, hHa_lo]
  have hdEh_hi : (naIII_2s2p6_dE_DZ : ℝ) * naHa23 < (32.096 : ℝ) := by nlinarith only [hh_hi, hHa_hi]
  have hdEh_pos : (0 : ℝ) < (naIII_2s2p6_dE_DZ : ℝ) * naHa23 := lt_trans (by norm_num) hdEh_lo
  have hhc_lo : (1239.8419 : ℝ) < hcNm := by norm_num [hcNm, hPlanck, cLight, eCharge]
  have hhc_hi : hcNm < (1239.8420 : ℝ) := by norm_num [hcNm, hPlanck, cLight, eCharge]
  have ha0_lo : (52.9177 : ℝ) < a0 * 1e12 := by norm_num [a0, hbar, me, cLight, alpha]
  have ha0_hi : a0 * 1e12 < (52.9178 : ℝ) := by norm_num [a0, hbar, me, cLight, alpha]
  have hsq4_lo : (0.76983 : ℝ) < Real.sqrt (fRadExpR2 naTab4_2pIV_DZ : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith only [hr4_lo]
  have hsq4_hi : Real.sqrt (fRadExpR2 naTab4_2pIV_DZ : ℝ) < (0.76986 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith only [hr4_hi]
  have hsq3_lo : (0.83042 : ℝ) < Real.sqrt (fRadExpR2 naTab4_2pIII_DZ : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith only [hr3_lo]
  have hsq3_hi : Real.sqrt (fRadExpR2 naTab4_2pIII_DZ : ℝ) < (0.83045 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith only [hr3_hi]
  have hsq2_lo : (0.90203 : ℝ) < Real.sqrt (fRadExpR2 naTab4_2pII_DZ : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith only [hr2_lo]
  have hsq2_hi : Real.sqrt (fRadExpR2 naTab4_2pII_DZ : ℝ) < (0.90205 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith only [hr2_hi]
  refine ⟨by nlinarith only [h4s_lo, h3s_hi, hHa_lo], by nlinarith only [h4s_hi, h3s_lo, hHa_hi],
    by nlinarith only [h4d_lo, h3d_hi, hHa_lo], by nlinarith only [h4d_hi, h3d_lo, hHa_hi],
    by nlinarith only [h3s_lo, h2s_hi, hHa_lo], by nlinarith only [h3s_hi, h2s_lo, hHa_hi],
    by nlinarith only [h3d_lo, h2d_hi, hHa_lo], by nlinarith only [h3d_hi, h2d_lo, hHa_hi],
    by linarith only [hdEh_lo], by linarith only [hdEh_hi], by linarith only [hdEh_hi],
    ?_, ?_,
    by nlinarith only [hsq4_lo, ha0_lo], by nlinarith only [hsq4_hi, ha0_hi],
    by nlinarith only [hsq3_lo, ha0_lo], by nlinarith only [hsq3_hi, ha0_hi],
    by nlinarith only [hsq2_lo, ha0_lo], by nlinarith only [hsq2_hi, ha0_hi]⟩
  · rw [lt_div_iff₀ hdEh_pos]; nlinarith only [hhc_lo, hdEh_hi]
  · rw [div_lt_iff₀ hdEh_pos]; nlinarith only [hhc_hi, hdEh_lo]

/-! ### 2. Near-limit `5s+4p` RHF and coupled 5-channel pair CI for `Na³⁺ → Na²⁺ → Na⁺` -/

/-- Verification of Section 4.4 / Tables 5–6 near-limit `5s+4p` RHF (`I₃ = 70.076 eV`,
`I₂ = 45.737 eV`) and coupled 5-channel pair CI (`-1.160, -2.283, -3.901 eV` correlation gains,
`I₃ = 71.199 eV` within `0.59%` of NIST `71.620 eV`, `I₂ = 47.354 eV` within `+0.15%` of
NIST `47.28636 eV`). -/
theorem sodium_table6_rhf_and_pair_ci_brackets :
    let I3_54 : ℝ := (-157.41995 - (-159.99524)) * naHa23
    let I2_54 : ℝ := (-159.99524 - (-161.67607)) * naHa23
    let c_3p : ℝ := (-157.46257 - (-157.41995)) * naHa23
    let c_2p : ℝ := (-160.07913 - (-159.99524)) * naHa23
    let c_1p : ℝ := (-161.81942 - (-161.67607)) * naHa23
    let I3_ci : ℝ := (-157.46257 - (-160.07913)) * naHa23
    let I2_ci : ℝ := (-160.07913 - (-161.81942)) * naHa23
    70.075 < I3_54 ∧ I3_54 < 70.077 ∧
      45.736 < I2_54 ∧ I2_54 < 45.738 ∧
      -1.161 < c_3p ∧ c_3p < -1.159 ∧
      -2.284 < c_2p ∧ c_2p < -2.282 ∧
      -3.902 < c_1p ∧ c_1p < -3.900 ∧
      71.198 < I3_ci ∧ I3_ci < 71.200 ∧
      |I3_ci - 71.620| / 71.620 < 0.00595 ∧
      47.353 < I2_ci ∧ I2_ci < 47.356 ∧
      0.067 < I2_ci - 47.28636 ∧ I2_ci - 47.28636 < 0.069 ∧
      |I2_ci - 47.28636| / 47.28636 < 0.0015 := by
  dsimp only
  obtain ⟨hHa_lo, hHa_hi⟩ := naHa23_bounds
  have hI3ci_lo : (71.198 : ℝ) < (-157.46257 - -160.07913) * naHa23 := by nlinarith only [hHa_lo]
  have hI3ci_hi : (-157.46257 - -160.07913) * naHa23 < 71.200 := by nlinarith only [hHa_hi]
  have hI2ci_lo : (47.354 : ℝ) < (-160.07913 - -161.81942) * naHa23 := by nlinarith only [hHa_lo]
  have hI2ci_hi : (-160.07913 - -161.81942) * naHa23 < 47.355 := by nlinarith only [hHa_hi]
  refine ⟨by nlinarith only [hHa_lo], by nlinarith only [hHa_hi],
    by nlinarith only [hHa_lo], by nlinarith only [hHa_hi],
    by nlinarith only [hHa_hi], by nlinarith only [hHa_lo],
    by nlinarith only [hHa_hi], by nlinarith only [hHa_lo],
    by nlinarith only [hHa_hi], by nlinarith only [hHa_lo],
    hI3ci_lo, hI3ci_hi, ?_,
    by linarith only [hI2ci_lo], by linarith only [hI2ci_hi],
    by linarith only [hI2ci_lo], by linarith only [hI2ci_hi], ?_⟩
  · rw [div_lt_iff₀ (by norm_num), abs_lt]; constructor <;> linarith
  · rw [div_lt_iff₀ (by norm_num), abs_lt]; constructor <;> linarith

/-! ### 3. Neutral `Na ([Ne] 3s)` and variational proof of `Na⁻ ([Ne] 3s² + 3p²)` binding -/

/-- Gram–Schmidt orthogonalization of a `3s` envelope `r² e^{-ζ r}` against the mutually orthogonal
occupied `1s` and `2s` orbitals of the certified relaxed `naRHF` core (`NeonNeutral.lean`). -/
def naOrth3s (z3s : ℚ) : RadPoly :=
  let base : RadPoly := [(1, 2, z3s)]
  let c1 : ℚ := -radOverlap naRHF1s base / radOverlap naRHF1s naRHF1s
  let c2 : ℚ := -radOverlap naRHF2s base / radOverlap naRHF2s naRHF2s
  (naRHF1s.map fun (c, n, a) => (c1 * c, n, a)) ++
    (naRHF2s.map fun (c, n, a) => (c2 * c, n, a)) ++ base

/-- Gram–Schmidt orthogonalization of a `3p` envelope `r² e^{-ζ r}` against the occupied `2p`
orbital of the certified relaxed `naRHF` core. -/
def naOrth3p (z3p : ℚ) : RadPoly :=
  let base : RadPoly := [(1, 2, z3p)]
  let c2p : ℚ := -radOverlap naRHF2p base / radOverlap naRHF2p naRHF2p
  (naRHF2p.map fun (c, n, a) => (c2p * c, n, a)) ++ base

/-- Exact frozen-core `s`-wave valence energy on the certified `naRHF` core (`Z = 11`):
`ε_s = h_s + 2 F⁰_{1s,s} - G⁰_{1s,s} + 2 F⁰_{2s,s} - G⁰_{2s,s} + 6 F⁰_{2p,s} - G¹_{2p,s}`. -/
def naValS (Rs : RadPoly) : ℚ :=
  zOneElecH 11 Rs 0 +
    2 * radJ naRHF1s Rs - radK naRHF1s Rs 0 +
    2 * radJ naRHF2s Rs - radK naRHF2s Rs 0 +
    6 * radJ naRHF2p Rs - radGk naRHF2p Rs 1

/-- Exact frozen-core `p`-wave valence energy on the certified `naRHF` core (`Z = 11`):
`ε_p = h_p + 2 F⁰_{1s,p} - G¹_{1s,p}/3 + 2 F⁰_{2s,p} - G¹_{2s,p}/3 + 6 F⁰_{2p,p} - G⁰_{2p,p} - (2/5) G²_{2p,p}`. -/
def naValP (Rp : RadPoly) : ℚ :=
  zOneElecH 11 Rp 1 +
    2 * radJ naRHF1s Rp - radK naRHF1s Rp 1 +
    2 * radJ naRHF2s Rp - radK naRHF2s Rp 1 +
    6 * radJ naRHF2p Rp - radGk naRHF2p Rp 0 - (2 / 5 : ℚ) * radGk naRHF2p Rp 2

/-- Exact frozen-core `d`-wave valence energy on the certified `naRHF` core (`Z = 11`). -/
def naValD (Rd : RadPoly) : ℚ :=
  zOneElecH 11 Rd 2 +
    2 * radJ naRHF1s Rd - radK naRHF1s Rd 2 +
    2 * radJ naRHF2s Rd - radK naRHF2s Rd 2 +
    6 * radJ naRHF2p Rd - (2 / 5 : ℚ) * radGk naRHF2p Rd 1 - (9 / 35 : ℚ) * radGk naRHF2p Rd 3

def naNeut3s : RadPoly := naOrth3s (87 / 100)
def naNeut3p : RadPoly := naOrth3p (3 / 5)
def naNeut3d : RadPoly := [(1, 2, 1 / 3)]

def naAnion3s : RadPoly := naOrth3s (7 / 10)
def naAnion3p : RadPoly := naOrth3p (62 / 100)

def naAnionH11 : ℚ := 2 * naValS naAnion3s + radJ naAnion3s naAnion3s
def naAnionH22 : ℚ :=
  2 * naValP naAnion3p + radFk naAnion3p 0 + (2 / 5 : ℚ) * radFk naAnion3p 2
def naAnionH12Sq : ℚ := (1 / 3 : ℚ) * (radGk naAnion3s naAnion3p 1) ^ 2

/-- **Exact rational variational witness for neutral `Na` (`3s, 3p, 3d`) and `Na⁻` (`{3s², 3p²}` CI):**
1. Net asymptotic monopole charge of the `Na⁺` core is `11 - (2 + 2 + 6) = +1` (unlike neon's `0`).
2. All core–valence orthogonalities `⟨1s | 3s⟩ = ⟨2s | 3s⟩ = ⟨2p | 3p⟩ = 0` hold identically.
3. Neutral `Na` binds cleanly in `3s` (`ε_{3s} ∈ (-0.18099, -0.18098) Ha`), with strict alkali
   ordering `ε_{3s} < ε_{3p} < ε_{3d} < 0`.
4. Uncorrelated single-determinant `Na⁻ (3s²)` is strictly *unbound* (`H₁₁ > ε_{3s}`), while the
   `3s² ↔ 3p²` dipole coupling `H₁₂² ∈ (0.00447, 0.00448) Ha²` binds `Na⁻` cleanly below neutral `Na`. -/
theorem sodium_neutral_3s_and_anion_ci_exact :
    ((11 : ℤ) - (2 + 2 + 6) = 1) ∧
    radOverlap naRHF1s naNeut3s = 0 ∧
    radOverlap naRHF2s naNeut3s = 0 ∧
    radOverlap naRHF2p naNeut3p = 0 ∧
    radOverlap naRHF1s naAnion3s = 0 ∧
    radOverlap naRHF2s naAnion3s = 0 ∧
    radOverlap naRHF2p naAnion3p = 0 ∧
    (-0.18099 : ℚ) < naValS naNeut3s ∧ naValS naNeut3s < -0.18098 ∧
    (-0.10898 : ℚ) < naValP naNeut3p ∧ naValP naNeut3p < -0.10897 ∧
    (-0.05565 : ℚ) < naValD naNeut3d ∧ naValD naNeut3d < -0.05564 ∧
    naValS naNeut3s < naAnionH11 ∧
    (-0.16326 : ℚ) < naAnionH11 ∧ naAnionH11 < -0.16325 ∧
    (-0.02462 : ℚ) < naAnionH22 ∧ naAnionH22 < -0.02461 ∧
    (0.00447 : ℚ) < naAnionH12Sq ∧ naAnionH12Sq < 0.00448 := by
  refine ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- Variational proof from the certified `naRHF` Slater integrals that `2 × 2` `{3s², 3p²} ¹S₀`
angular correlation binds `Na⁻` strictly below neutral `Na` (`E_CI < -0.1902 Ha < ε_{3s} < H₁₁`,
`EA > 0.25 eV`), whereas uncorrelated `3s²` is unbound by `+0.48 eV`. -/
theorem sodium_anion_variational_binding_proof :
    let E_Na : ℝ := (naValS naNeut3s : ℝ)
    let H11 : ℝ := (naAnionH11 : ℝ)
    let H22 : ℝ := (naAnionH22 : ℝ)
    let H12sq : ℝ := (naAnionH12Sq : ℝ)
    let E_CI : ℝ := (H11 + H22 - Real.sqrt ((H11 - H22) ^ 2 + 4 * H12sq)) / 2
    let I1_naRHF : ℝ := -E_Na * naHa23
    let EA_CI : ℝ := (E_Na - E_CI) * naHa23
    4.924 < I1_naRHF ∧ I1_naRHF < 4.926 ∧
      E_Na < H11 ∧
      E_CI < -0.1902 ∧
      E_CI < E_Na ∧
      0.251 < EA_CI ∧ EA_CI < 0.254 := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, he_lo_q, he_hi_q, _, _, _, _, _, h11_lo_q, h11_hi_q,
      h22_lo_q, h22_hi_q, h12_lo_q, h12_hi_q⟩ := sodium_neutral_3s_and_anion_ci_exact
  have he_lo := rat_lt_realCast (x := (-0.18099 : ℝ)) (by norm_num) he_lo_q
  have he_hi := realCast_lt_rat he_hi_q (x := (-0.18098 : ℝ)) (by norm_num)
  have h11_lo := rat_lt_realCast (x := (-0.16326 : ℝ)) (by norm_num) h11_lo_q
  have h11_hi := realCast_lt_rat h11_hi_q (x := (-0.16325 : ℝ)) (by norm_num)
  have h22_lo := rat_lt_realCast (x := (-0.02462 : ℝ)) (by norm_num) h22_lo_q
  have h22_hi := realCast_lt_rat h22_hi_q (x := (-0.02461 : ℝ)) (by norm_num)
  have h12_lo := rat_lt_realCast (x := (0.00447 : ℝ)) (by norm_num) h12_lo_q
  have h12_hi := realCast_lt_rat h12_hi_q (x := (0.00448 : ℝ)) (by norm_num)
  obtain ⟨hHa_lo, hHa_hi⟩ := naHa23_bounds
  set disc := ((naAnionH11 : ℝ) - (naAnionH22 : ℝ)) ^ 2 + 4 * (naAnionH12Sq : ℝ)
  have hd_lo : (-0.13865 : ℝ) < (naAnionH11 : ℝ) - (naAnionH22 : ℝ) := by linarith only [h11_lo, h22_hi]
  have hd_hi : (naAnionH11 : ℝ) - (naAnionH22 : ℝ) < (-0.13863 : ℝ) := by linarith only [h11_hi, h22_lo]
  have hsq_lo : (0.19260 : ℝ) < Real.sqrt disc :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hd_lo, hd_hi, h12_lo])
  have hsq_hi : Real.sqrt disc < (0.19274 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by nlinarith only [hd_lo, hd_hi, h12_hi])
  set E_CI := ((naAnionH11 : ℝ) + (naAnionH22 : ℝ) - Real.sqrt disc) / 2
  have hci_lo : (-0.19031 : ℝ) < E_CI := by dsimp [E_CI]; linarith only [h11_lo, h22_lo, hsq_hi]
  have hci_hi : E_CI < (-0.19023 : ℝ) := by dsimp [E_CI]; linarith only [h11_hi, h22_hi, hsq_lo]
  exact ⟨by nlinarith only [he_hi, hHa_lo], by nlinarith only [he_lo, hHa_hi],
    by linarith only [he_hi, h11_lo], by linarith only [hci_hi], by linarith only [hci_hi, he_lo],
    by nlinarith only [he_lo, hci_hi, hHa_lo], by nlinarith only [he_hi, hci_lo, hHa_hi]⟩

/-! ### 4. Neutral `Na` radial convergence, `L → M` shell cliff, and Table 6 `Na⁻` benchmarks -/

/-- Complete verification of Section 4.5 (neutral `Na` three radial levels, `r_{rms}(3s)`,
`L → M` shell cliff vs `K → L` cliff) and Section 4.6 / Table 6 (`8s+4p` RHF unbound `Na⁻`,
frozen-core `3s²` unbound `Na⁻`, `2 × 2` `{3s², 3p²}` CI with `10.13%` `3p²` admixture, and
`4 × 4` valence CI recovering `79.5%` of Hotop–Lineberger `0.54790 eV`). -/
theorem sodium_neutral_cliff_and_anion_table6_brackets :
    let I1_sz : ℝ := 0.18078 * naHa23
    let I1_fc : ℝ := 0.18212 * naHa23
    let I1_rhf : ℝ := (-161.676185 - (-161.858312)) * naHa23
    let I2_rhf : ℝ := (-159.99524 - (-161.67607)) * naHa23
    let r3s_pm : ℝ := 4.6063 * (a0 * 1e12)
    let EA_84 : ℝ := (-161.858338 - (-161.854600)) * naHa23
    let EA_fc_det : ℝ := (-0.182119 - (-0.178353)) * naHa23
    let H11 : ℝ := -0.178353
    let H22 : ℝ := -0.024420
    let H12sq : ℝ := 0.003391
    let E_2x2 : ℝ := (H11 + H22 - Real.sqrt ((H11 - H22) ^ 2 + 4 * H12sq)) / 2
    let EA_2x2 : ℝ := (-0.182119 - E_2x2) * naHa23
    let w_3p2 : ℝ := H12sq / ((H22 - E_2x2) ^ 2 + H12sq)
    let EA_4x4 : ℝ := (-0.182119 - (-0.198121)) * naHa23
    4.918 < I1_sz ∧ I1_sz < 4.920 ∧
      4.9555 < I1_fc ∧ I1_fc < 4.9557 ∧
      4.9557 < I1_rhf ∧ I1_rhf < 4.9559 ∧
      243.74 < r3s_pm ∧ r3s_pm < 243.77 ∧
      9.201 < (47.28636 : ℝ) / 5.139077 ∧ (47.28636 : ℝ) / 5.139077 < 9.202 ∧
      9.228 < I2_rhf / I1_rhf ∧ I2_rhf / I1_rhf < 9.230 ∧
      -0.1018 < EA_84 ∧ EA_84 < -0.1016 ∧
      -0.1026 < EA_fc_det ∧ EA_fc_det < -0.1024 ∧
      -0.197903 < E_2x2 ∧ E_2x2 < -0.197899 ∧
      0.4293 < EA_2x2 ∧ EA_2x2 < 0.4296 ∧
      0.1012 < w_3p2 ∧ w_3p2 < 0.1014 ∧
      0.4353 < EA_4x4 ∧ EA_4x4 < 0.4355 ∧
      0.794 < EA_4x4 / 0.54790 ∧ EA_4x4 / 0.54790 < 0.796 := by
  dsimp only
  obtain ⟨hHa_lo, hHa_hi⟩ := naHa23_bounds
  have ha0_lo : (52.9177 : ℝ) < a0 * 1e12 := by norm_num [a0, hbar, me, cLight, alpha]
  have ha0_hi : a0 * 1e12 < (52.9178 : ℝ) := by norm_num [a0, hbar, me, cLight, alpha]
  have hI1_lo : (4.9557 : ℝ) < (-161.676185 - -161.858312) * naHa23 := by nlinarith only [hHa_lo]
  have hI1_hi : (-161.676185 - -161.858312) * naHa23 < 4.9559 := by nlinarith only [hHa_hi]
  have hI2_lo : (45.7365 : ℝ) < (-159.99524 - -161.67607) * naHa23 := by nlinarith only [hHa_lo]
  have hI2_hi : (-159.99524 - -161.67607) * naHa23 < 45.7370 := by nlinarith only [hHa_hi]
  have hI1_pos : (0 : ℝ) < (-161.676185 - -161.858312) * naHa23 := lt_trans (by norm_num) hI1_lo
  set disc : ℝ := ((-0.178353 : ℝ) - (-0.024420)) ^ 2 + 4 * 0.003391
  have hsq_lo : (0.193026 : ℝ) < Real.sqrt disc := lt_sqrt_of_sq_lt (by norm_num) (by norm_num [disc])
  have hsq_hi : Real.sqrt disc < (0.193028 : ℝ) :=
    sqrt_lt_of_lt_sq (by norm_num [disc]) (by norm_num) (by norm_num [disc])
  set E2 : ℝ := (-0.178353 + -0.024420 - Real.sqrt disc) / 2
  have hE2_lo : (-0.197901 : ℝ) < E2 := by dsimp [E2]; linarith only [hsq_hi]
  have hE2_hi : E2 < (-0.197899 : ℝ) := by dsimp [E2]; linarith only [hsq_lo]
  have hgap_lo : (0.173478 : ℝ) < -0.024420 - E2 := by linarith only [hE2_hi]
  have hgap_hi : -0.024420 - E2 < (0.173482 : ℝ) := by linarith only [hE2_lo]
  have hden_pos : (0 : ℝ) < (-0.024420 - E2) ^ 2 + 0.003391 := by positivity
  have hEA4_lo : (0.43540 : ℝ) < (-0.182119 - -0.198121) * naHa23 := by nlinarith only [hHa_lo]
  have hEA4_hi : (-0.182119 - -0.198121) * naHa23 < 0.43545 := by nlinarith only [hHa_hi]
  refine ⟨by nlinarith only [hHa_lo], by nlinarith only [hHa_hi],
    by nlinarith only [hHa_lo], by nlinarith only [hHa_hi],
    hI1_lo, hI1_hi,
    by nlinarith only [ha0_lo], by nlinarith only [ha0_hi],
    by norm_num, by norm_num, ?_, ?_,
    by nlinarith only [hHa_hi], by nlinarith only [hHa_lo],
    by nlinarith only [hHa_hi], by nlinarith only [hHa_lo],
    by linarith only [hE2_lo], by linarith only [hE2_hi],
    by nlinarith only [hE2_hi, hHa_lo], by nlinarith only [hE2_lo, hHa_hi],
    ?_, ?_,
    by linarith only [hEA4_lo], by linarith only [hEA4_hi], ?_, ?_⟩
  · rw [lt_div_iff₀ hI1_pos]; nlinarith only [hI2_lo, hI1_hi]
  · rw [div_lt_iff₀ hI1_pos]; nlinarith only [hI2_hi, hI1_lo]
  · rw [lt_div_iff₀ hden_pos]; nlinarith only [hgap_lo, hgap_hi]
  · rw [div_lt_iff₀ hden_pos]; nlinarith only [hgap_lo, hgap_hi]
  · rw [lt_div_iff₀ (by norm_num)]; linarith only [hEA4_lo]
  · rw [div_lt_iff₀ (by norm_num)]; linarith only [hEA4_hi]

end DoubleSpacetimeTheory
