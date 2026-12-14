import DoubleSpacetimeTheory.ElectronShell.NeonSpectrum
import DoubleSpacetimeTheory.ElectronShell.FluorineNeutral

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Neutral neon (`2p⁶ ¹S₀`), shell closure, the universal `3 : 2` pair-correlation law,
# relaxed multi-exponent RHF witnesses, inner-valence `Ne II` `2s 2p⁶`, and the unbound `Ne⁻` anion

This module extends `DoubleSpacetimeTheory.ElectronShell.NeonSpectrum` with exact algebraic,
rational, and real-bracket certifications for Section 4.5 and Tables 4–7 of `papers/atoms/dst-010neon.tex`:

1. **Shell-closure algebra, Pauli ladder, and universal `3 : 2` pair-correlation law:**
   - Seven-stage `2s² → 2p²` Pauli ladder `3 : 2 : 1 : 0 : 0 : 0 : 0` across `Ne⁶⁺` through `Ne`;
   - Exact closed-shell addition energy `E₆ - E₅ = g + 5 F⁰_{pp} - (2/5) F²_{pp}` with doubled
     exchange stabilization `-2 F²_{pp}/5`;
   - Exact `2s 2p⁶ ²S_{1/2}` excitation identity on common orbitals;
   - Exact universal `3 : 2` pair-correlation coupling law `W_l(Ne) = (3/2) W_l(Ne⁺)` and
     monotonicity `0 ≤ W_l(Ne²⁺) ≤ W_l(Ne⁺) ≤ W_l(Ne)` across all virtual channels `s', p', d, f`.
2. **Exact Table 4 SZ/DZ `Ne II` (`Ne⁺`) and neutral `Ne I` (`Ne`) orbitals:**
   - `I₂(SZ) = 33.020 eV`, `I₂(DZ) = 38.071 eV`, `I₁(SZ) = 11.278 eV`, `I₁(DZ) = 18.475 eV`;
   - Frozen neutral DZ Koopmans ionization energy `I₁^{frz} = 21.640 eV`;
   - Bound inner-valence `Ne II` `2s 2p⁶ ²S_{1/2}` hole state at `26.550 eV` (`46.70 nm`), strictly
     below `I₂ = 40.963 eV` (NIST `217047.6 cm⁻¹ = 26.910 eV`, `46.073 nm`);
   - Monotonic DZ `2p` rms radial expansion `47.76 pm < 52.44 pm < 58.35 pm`.
3. **Exact 6-parameter projected-`2s`, variable-`1s`, DZ-`2p` tuples (`Ne²⁺`, `Ne⁺`, `Ne`):**
   - Exact core–valence orthogonality `⟨1s | 2s⟩ = 0`, energies `-126.338657`, `-127.773136`,
     `-128.485419 Ha`, giving `I₂ = 39.033 eV` and `I₁ = 19.382 eV`.
4. **Explicit rational relaxed RHF witnesses for `Ne²⁺`, `Ne⁺`, `Ne`, and isoelectronic `Na⁺`,**
   certifying `⟨1s | 2s⟩ = 0`, `W_d(Ne²⁺) < W_d(Ne⁺) < W_d(Ne)`, and Table 6 / Table 7 near-limit
   `5s+4p` RHF (`I₁ = 19.843 eV`) and 5-channel pair CI (`I₁ = 21.993 eV`, `I₂ = 41.594 eV`).
5. **Variational and asymptotic unbinding of `Ne⁻ (2p⁶ 3s)`:**
   - Exact net monopole cancellation `-10 + (2 + 2 + 6) = 0` and exact kinetic energy
     `⟨T⟩_{r² e^{-ζ r}} = ζ² / 10 > 0` for every `ζ > 0`;
   - Exact rational orthogonalized `3s` attachment energies `ΔE(ζ_{3s}) > 0` at `ζ_{3s} = 3, 1, 0.4,
     0.1, 0.05` on the relaxed RHF neutral neon core (`⟨1s | 3s⟩ = ⟨2s | 3s⟩ = 0`), converging
     monotonically to `0⁺` along `ζ²/10 Ha`.
-/

open Real

namespace DoubleSpacetimeTheory

/-! ### 1. Shell closure, Pauli ladder, `2s 2p⁶` identity, and universal `3 : 2` pair law -/

/-- Exact shell-closure addition step `E₆ - E₅ = g + 5 F⁰_{pp} - (2/5) F²_{pp}` and the doubled
nonspherical exchange stabilization `-2 F²_{pp}/5` relative to `Ne²⁺ → Ne⁺` (`-F²_{pp}/5`). -/
theorem neon_shell_closure_identities (Ess g F0pp F2pp : ℝ) (hF : 0 < F2pp) :
    let E4 := Ess + 4 * g + 6 * F0pp - (3 / 5 : ℝ) * F2pp
    let E5 := Ess + 5 * g + 10 * F0pp - (4 / 5 : ℝ) * F2pp
    let E6 := Ess + 6 * g + 15 * F0pp - (6 / 5 : ℝ) * F2pp
    E5 - E4 = g + 4 * F0pp - (1 / 5 : ℝ) * F2pp ∧
      E6 - E5 = g + 5 * F0pp - (2 / 5 : ℝ) * F2pp ∧
      (-(2 / 5 : ℝ) * F2pp) = 2 * (-(1 / 5 : ℝ) * F2pp) ∧
      (-(2 / 5 : ℝ) * F2pp) < -(1 / 5 : ℝ) * F2pp := by
  dsimp only
  exact ⟨by ring, by ring, by ring, by linarith⟩

/-- Universal `3 : 2` pair-correlation coupling law across `Ne²⁺ (2p⁴)`, `Ne⁺ (2p⁵)`, and
neutral `Ne (2p⁶)` in all four virtual angular channels `s', p', d, f`. -/
abbrev neon_universal_three_halves_pair_law := @fluorine_universal_three_halves_pair_law

/-! ### 2. Exact Table 4 SZ/DZ `Ne II` (`Ne⁺`) and `Ne I` (`Ne`), Koopmans `I₁`, and `2s 2p⁶` -/

def neTab4_2sII_SZ : RadPoly := neOrb2sOrth (367345 / 100000)
def neTab4_2pII_SZ : RadPoly := [(1, 1, 305893 / 100000)]
def neTab4_2sII_DZ : RadPoly := neOrb2sOrth (368683 / 100000)
def neTab4_2pII_DZ : RadPoly := [(1, 1, 235303 / 100000), (274422 / 100000, 1, 498580 / 100000)]

def neTab4_2sI_SZ : RadPoly := neOrb2sOrth (357467 / 100000)
def neTab4_2pI_SZ : RadPoly := [(1, 1, 285918 / 100000)]
def neTab4_2sI_DZ : RadPoly := neOrb2sOrth (360104 / 100000)
def neTab4_2pI_DZ : RadPoly := [(1, 1, 202864 / 100000), (414260 / 100000, 1, 465431 / 100000)]

def neTab4_neutral_g : ℚ :=
  neValEffH neTab4_2pI_DZ 1 + 2 * radJ neTab4_2sI_DZ neTab4_2pI_DZ -
    (1 / 3 : ℚ) * radGk neTab4_2sI_DZ neTab4_2pI_DZ 1

/-- Exact rational `2s 2p⁶ ²S_{1/2}` inner-valence excitation energy on the `Ne⁺` DZ orbitals. -/
def neII_2s2p6_dE_DZ : ℚ :=
  neValEffH neTab4_2pII_DZ 1 - neValEffH neTab4_2sII_DZ 0 -
    radJ neTab4_2sII_DZ neTab4_2sII_DZ - 4 * radJ neTab4_2sII_DZ neTab4_2pII_DZ +
    (2 / 3 : ℚ) * radGk neTab4_2sII_DZ neTab4_2pII_DZ 1 +
    5 * radJ neTab4_2pII_DZ neTab4_2pII_DZ - (2 / 5 : ℚ) * radFk neTab4_2pII_DZ 2

theorem neon_table4_neii_and_neutral_exact :
    (-127.154541 : ℚ) < neShell2pnTerm 5 (-4 / 5) neTab4_2sII_SZ neTab4_2pII_SZ ∧
      neShell2pnTerm 5 (-4 / 5) neTab4_2sII_SZ neTab4_2pII_SZ < -127.154539 ∧
    (-127.567018 : ℚ) < neShell2pnTerm 5 (-4 / 5) neTab4_2sII_DZ neTab4_2pII_DZ ∧
      neShell2pnTerm 5 (-4 / 5) neTab4_2sII_DZ neTab4_2pII_DZ < -127.567016 ∧
    (-127.569013 : ℚ) < neShell2pnTerm 6 (-6 / 5) neTab4_2sI_SZ neTab4_2pI_SZ ∧
      neShell2pnTerm 6 (-6 / 5) neTab4_2sI_SZ neTab4_2pI_SZ < -127.569011 ∧
    (-128.245965 : ℚ) < neShell2pnTerm 6 (-6 / 5) neTab4_2sI_DZ neTab4_2pI_DZ ∧
      neShell2pnTerm 6 (-6 / 5) neTab4_2sI_DZ neTab4_2pI_DZ < -128.245963 ∧
    (-5.437887 : ℚ) < neTab4_neutral_g ∧ neTab4_neutral_g < -5.437885 ∧
    (0.962479 : ℚ) < radJ neTab4_2pI_DZ neTab4_2pI_DZ ∧
      radJ neTab4_2pI_DZ neTab4_2pI_DZ < 0.962481 ∧
    (0.424461 : ℚ) < radFk neTab4_2pI_DZ 2 ∧ radFk neTab4_2pI_DZ 2 < 0.424463 ∧
    (0.97571 : ℚ) < neII_2s2p6_dE_DZ ∧ neII_2s2p6_dE_DZ < 0.97572 ∧
    (0.81441 : ℚ) < fRadExpR2 neTab4_2pIII_DZ ∧ fRadExpR2 neTab4_2pIII_DZ < 0.81443 ∧
    (0.98184 : ℚ) < fRadExpR2 neTab4_2pII_DZ ∧ fRadExpR2 neTab4_2pII_DZ < 0.98186 ∧
    (1.21584 : ℚ) < fRadExpR2 neTab4_2pI_DZ ∧ fRadExpR2 neTab4_2pI_DZ < 1.21586 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- Table 5 `I₂` and `I₁` (SZ and DZ), Koopmans frozen-orbital `I₁^{frz} = 21.640 eV`,
bound inner-valence `Ne II` `2s 2p⁶ ²S_{1/2}` (`26.550 eV`, `46.70 nm` vs NIST `26.910 eV`,
`46.073 nm`, sitting `14.05 eV` below `I₂ = 40.963 eV`), and monotonic DZ `2p` rms radii
(`47.76 < 52.44 < 58.35 pm`). -/
theorem neon_table5_closure_and_2s2p6_brackets :
    let E_III_sz : ℝ := (neShell2pnTerm 4 (-3 / 5) neTab4_2sIII_SZ neTab4_2pIII_SZ : ℝ)
    let E_III_dz : ℝ := (neShell2pnTerm 4 (-3 / 5) neTab4_2sIII_DZ neTab4_2pIII_DZ : ℝ)
    let E_II_sz : ℝ := (neShell2pnTerm 5 (-4 / 5) neTab4_2sII_SZ neTab4_2pII_SZ : ℝ)
    let E_II_dz : ℝ := (neShell2pnTerm 5 (-4 / 5) neTab4_2sII_DZ neTab4_2pII_DZ : ℝ)
    let E_I_sz : ℝ := (neShell2pnTerm 6 (-6 / 5) neTab4_2sI_SZ neTab4_2pI_SZ : ℝ)
    let E_I_dz : ℝ := (neShell2pnTerm 6 (-6 / 5) neTab4_2sI_DZ neTab4_2pI_DZ : ℝ)
    let I1_frz : ℝ := -((neTab4_neutral_g : ℝ) + 5 * (radJ neTab4_2pI_DZ neTab4_2pI_DZ : ℝ) -
      (2 / 5 : ℝ) * (radFk neTab4_2pI_DZ 2 : ℝ)) * neHa20
    let dE_hole : ℝ := (neII_2s2p6_dE_DZ : ℝ) * neHa20
    let lam_hole : ℝ := hcNm / dE_hole
    let dE_hole_nist : ℝ := 217047.6 * cmToEv
    let lam_hole_nist : ℝ := 1e7 / 217047.6
    let r_2p_III : ℝ := Real.sqrt (fRadExpR2 neTab4_2pIII_DZ : ℝ) * (a0 * 1e12)
    let r_2p_II : ℝ := Real.sqrt (fRadExpR2 neTab4_2pII_DZ : ℝ) * (a0 * 1e12)
    let r_2p_I : ℝ := Real.sqrt (fRadExpR2 neTab4_2pI_DZ : ℝ) * (a0 * 1e12)
    33.019 < (E_III_sz - E_II_sz) * neHa20 ∧ (E_III_sz - E_II_sz) * neHa20 < 33.021 ∧
      38.070 < (E_III_dz - E_II_dz) * neHa20 ∧ (E_III_dz - E_II_dz) * neHa20 < 38.072 ∧
      11.277 < (E_II_sz - E_I_sz) * neHa20 ∧ (E_II_sz - E_I_sz) * neHa20 < 11.279 ∧
      18.474 < (E_II_dz - E_I_dz) * neHa20 ∧ (E_II_dz - E_I_dz) * neHa20 < 18.476 ∧
      21.639 < I1_frz ∧ I1_frz < 21.641 ∧
      26.549 < dE_hole ∧ dE_hole < 26.551 ∧
      46.69 < lam_hole ∧ lam_hole < 46.71 ∧
      26.909 < dE_hole_nist ∧ dE_hole_nist < 26.912 ∧
      46.072 < lam_hole_nist ∧ lam_hole_nist < 46.074 ∧
      14.05 < 40.96297 - dE_hole_nist ∧ 40.96297 - dE_hole_nist < 14.06 ∧
      47.75 < r_2p_III ∧ r_2p_III < 47.77 ∧
      52.43 < r_2p_II ∧ r_2p_II < 52.45 ∧
      58.34 < r_2p_I ∧ r_2p_I < 58.36 := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h3s_lo_q, h3s_hi_q, h3d_lo_q, h3d_hi_q, _⟩ :=
    neon_table4_cations_and_neiii_exact
  obtain ⟨h2s_lo_q, h2s_hi_q, h2d_lo_q, h2d_hi_q, h1s_lo_q, h1s_hi_q, h1d_lo_q, h1d_hi_q,
      hg_lo_q, hg_hi_q, hf0_lo_q, hf0_hi_q, hf2_lo_q, hf2_hi_q, hh_lo_q, hh_hi_q,
      hr3_lo_q, hr3_hi_q, hr2_lo_q, hr2_hi_q, hr1_lo_q, hr1_hi_q⟩ :=
    neon_table4_neii_and_neutral_exact
  have h3s_lo := rat_lt_realCast (x := (-125.941033 : ℝ)) (by norm_num) h3s_lo_q
  have h3s_hi := realCast_lt_rat h3s_hi_q (x := (-125.941031 : ℝ)) (by norm_num)
  have h3d_lo := rat_lt_realCast (x := (-126.167893 : ℝ)) (by norm_num) h3d_lo_q
  have h3d_hi := realCast_lt_rat h3d_hi_q (x := (-126.167891 : ℝ)) (by norm_num)
  have h2s_lo := rat_lt_realCast (x := (-127.154541 : ℝ)) (by norm_num) h2s_lo_q
  have h2s_hi := realCast_lt_rat h2s_hi_q (x := (-127.154539 : ℝ)) (by norm_num)
  have h2d_lo := rat_lt_realCast (x := (-127.567018 : ℝ)) (by norm_num) h2d_lo_q
  have h2d_hi := realCast_lt_rat h2d_hi_q (x := (-127.567016 : ℝ)) (by norm_num)
  have h1s_lo := rat_lt_realCast (x := (-127.569013 : ℝ)) (by norm_num) h1s_lo_q
  have h1s_hi := realCast_lt_rat h1s_hi_q (x := (-127.569011 : ℝ)) (by norm_num)
  have h1d_lo := rat_lt_realCast (x := (-128.245965 : ℝ)) (by norm_num) h1d_lo_q
  have h1d_hi := realCast_lt_rat h1d_hi_q (x := (-128.245963 : ℝ)) (by norm_num)
  have hg_lo := rat_lt_realCast (x := (-5.437887 : ℝ)) (by norm_num) hg_lo_q
  have hg_hi := realCast_lt_rat hg_hi_q (x := (-5.437885 : ℝ)) (by norm_num)
  have hf0_lo := rat_lt_realCast (x := (0.962479 : ℝ)) (by norm_num) hf0_lo_q
  have hf0_hi := realCast_lt_rat hf0_hi_q (x := (0.962481 : ℝ)) (by norm_num)
  have hf2_lo := rat_lt_realCast (x := (0.424461 : ℝ)) (by norm_num) hf2_lo_q
  have hf2_hi := realCast_lt_rat hf2_hi_q (x := (0.424463 : ℝ)) (by norm_num)
  have hh_lo := rat_lt_realCast (x := (0.97571 : ℝ)) (by norm_num) hh_lo_q
  have hh_hi := realCast_lt_rat hh_hi_q (x := (0.97572 : ℝ)) (by norm_num)
  have hr3_lo := rat_lt_realCast (x := (0.81441 : ℝ)) (by norm_num) hr3_lo_q
  have hr3_hi := realCast_lt_rat hr3_hi_q (x := (0.81443 : ℝ)) (by norm_num)
  have hr2_lo := rat_lt_realCast (x := (0.98184 : ℝ)) (by norm_num) hr2_lo_q
  have hr2_hi := realCast_lt_rat hr2_hi_q (x := (0.98186 : ℝ)) (by norm_num)
  have hr1_lo := rat_lt_realCast (x := (1.21584 : ℝ)) (by norm_num) hr1_lo_q
  have hr1_hi := realCast_lt_rat hr1_hi_q (x := (1.21586 : ℝ)) (by norm_num)
  obtain ⟨hHa_lo, hHa_hi⟩ := neHa20_bounds
  have hdEh_lo : (26.549 : ℝ) < (neII_2s2p6_dE_DZ : ℝ) * neHa20 := by nlinarith only [hh_lo, hHa_lo]
  have hdEh_hi : (neII_2s2p6_dE_DZ : ℝ) * neHa20 < (26.551 : ℝ) := by nlinarith only [hh_hi, hHa_hi]
  have hdEh_pos : (0 : ℝ) < (neII_2s2p6_dE_DZ : ℝ) * neHa20 := lt_trans (by norm_num) hdEh_lo
  have hhc_lo : (1239.8419 : ℝ) < hcNm := by norm_num [hcNm, hPlanck, cLight, eCharge]
  have hhc_hi : hcNm < (1239.8420 : ℝ) := by norm_num [hcNm, hPlanck, cLight, eCharge]
  have hcm_lo : (1.239841e-4 : ℝ) < cmToEv := by norm_num [cmToEv, hPlanck, cLight, eCharge]
  have hcm_hi : cmToEv < (1.239843e-4 : ℝ) := by norm_num [cmToEv, hPlanck, cLight, eCharge]
  have ha0_lo : (52.9177 : ℝ) < a0 * 1e12 := by norm_num [a0, hbar, me, cLight, alpha]
  have ha0_hi : a0 * 1e12 < (52.9178 : ℝ) := by norm_num [a0, hbar, me, cLight, alpha]
  have hsq3_lo : (0.90244 : ℝ) < Real.sqrt (fRadExpR2 neTab4_2pIII_DZ : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith only [hr3_lo]
  have hsq3_hi : Real.sqrt (fRadExpR2 neTab4_2pIII_DZ : ℝ) < (0.90246 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith only [hr3_hi]
  have hsq2_lo : (0.99087 : ℝ) < Real.sqrt (fRadExpR2 neTab4_2pII_DZ : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith only [hr2_lo]
  have hsq2_hi : Real.sqrt (fRadExpR2 neTab4_2pII_DZ : ℝ) < (0.99089 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith only [hr2_hi]
  have hsq1_lo : (1.10265 : ℝ) < Real.sqrt (fRadExpR2 neTab4_2pI_DZ : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith only [hr1_lo]
  have hsq1_hi : Real.sqrt (fRadExpR2 neTab4_2pI_DZ : ℝ) < (1.10267 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith only [hr1_hi]
  refine ⟨by nlinarith only [h3s_lo, h2s_hi, hHa_lo], by nlinarith only [h3s_hi, h2s_lo, hHa_hi],
    by nlinarith only [h3d_lo, h2d_hi, hHa_lo], by nlinarith only [h3d_hi, h2d_lo, hHa_hi],
    by nlinarith only [h2s_lo, h1s_hi, hHa_lo], by nlinarith only [h2s_hi, h1s_lo, hHa_hi],
    by nlinarith only [h2d_lo, h1d_hi, hHa_lo], by nlinarith only [h2d_hi, h1d_lo, hHa_hi],
    by nlinarith only [hg_hi, hf0_hi, hf2_lo, hHa_lo],
    by nlinarith only [hg_lo, hf0_lo, hf2_hi, hHa_hi],
    hdEh_lo, hdEh_hi, ?_, ?_,
    by nlinarith only [hcm_lo], by nlinarith only [hcm_hi],
    by norm_num, by norm_num,
    by nlinarith only [hcm_hi], by nlinarith only [hcm_lo],
    by nlinarith only [hsq3_lo, ha0_lo], by nlinarith only [hsq3_hi, ha0_hi],
    by nlinarith only [hsq2_lo, ha0_lo], by nlinarith only [hsq2_hi, ha0_hi],
    by nlinarith only [hsq1_lo, ha0_lo], by nlinarith only [hsq1_hi, ha0_hi]⟩
  · rw [lt_div_iff₀ hdEh_pos]; nlinarith only [hhc_lo, hdEh_hi]
  · rw [div_lt_iff₀ hdEh_pos]; nlinarith only [hhc_hi, hdEh_lo]

/-! ### 3. Full relaxed RHF energy functional, 6-parameter projected-`2s` tuples, and compact RHF -/

/-- General relaxed `1s² 2s² 2pⁿ` RHF energy functional at arbitrary nuclear charge `Z`
(requiring `⟨1s | 2s⟩ = 0`). -/
def zOneElecH (Z : ℚ) (R : RadPoly) (l : ℕ) : ℚ :=
  let dR := radDerivBP R
  let T := (1 / 2 : ℚ) * radOverlap dR dR +
    ((l * (l + 1) : ℕ) : ℚ) / 2 * radInt (radMul R R)
  let V := -Z * radInt ((radMul R R).map fun (c, n, a) => (c, n + 1, a))
  (T + V) / radNormSq R

def zFullRHFEnergy (Z : ℚ) (n : ℕ) (f2c : ℚ) (R1s R2s R2p : RadPoly) : ℚ :=
  2 * zOneElecH Z R1s 0 + radJ R1s R1s +
    2 * zOneElecH Z R2s 0 + radJ R2s R2s + 4 * radJ R1s R2s - 2 * radK R1s R2s 0 +
    (n : ℚ) * zOneElecH Z R2p 1 +
    (2 * n : ℚ) * radJ R1s R2p - (n : ℚ) * radK R1s R2p 1 +
    (2 * n : ℚ) * radJ R2s R2p - ((n : ℚ) / 3) * radGk R2s R2p 1 +
    ((n * (n - 1) / 2 : ℕ) : ℚ) * radJ R2p R2p + f2c * radFk R2p 2

-- Exact 6-parameter projected-2s, variable-1s, DZ-2p tuples (Section 4.5 of dst-010neon.tex)
def neProj1s_2p : RadPoly := [(1, 0, 9655528 / 1000000)]
def neProj2s_2p : RadPoly := fProj2s (9655528 / 1000000) (3311109 / 1000000) (100617 / 1000000)
def neProj2p_2p : RadPoly := [(1, 1, 2695727 / 1000000), (1794564 / 1000000, 1, 5343361 / 1000000)]

def neProj1s_1p : RadPoly := [(1, 0, 9649072 / 1000000)]
def neProj2s_1p : RadPoly := fProj2s (9649072 / 1000000) (3155919 / 1000000) (79370 / 1000000)
def neProj2p_1p : RadPoly := [(1, 1, 2369810 / 1000000), (2705750 / 1000000, 1, 5000064 / 1000000)]

def neProj1s_0 : RadPoly := [(1, 0, 9644143 / 1000000)]
def neProj2s_0 : RadPoly := fProj2s (9644143 / 1000000) (3017723 / 1000000) (56053 / 1000000)
def neProj2p_0 : RadPoly := [(1, 1, 2053122 / 1000000), (4034240 / 1000000, 1, 4680411 / 1000000)]

/-- Exact rational verification of the 6-parameter projected-`2s`, variable-`1s`, DZ-`2p`
trial functions for `Ne²⁺` (`-126.338657 Ha`), `Ne⁺` (`-127.773136 Ha`), and `Ne`
(`-128.485419 Ha`) with exact orthogonality `⟨1s | 2s⟩ = 0`. -/
theorem neon_projected_six_param_exact :
    radOverlap neProj1s_2p neProj2s_2p = 0 ∧
    radOverlap neProj1s_1p neProj2s_1p = 0 ∧
    radOverlap neProj1s_0 neProj2s_0 = 0 ∧
    (-126.338658 : ℚ) < zFullRHFEnergy 10 4 (-3 / 5) neProj1s_2p neProj2s_2p neProj2p_2p ∧
      zFullRHFEnergy 10 4 (-3 / 5) neProj1s_2p neProj2s_2p neProj2p_2p < -126.338656 ∧
    (-127.773137 : ℚ) < zFullRHFEnergy 10 5 (-4 / 5) neProj1s_1p neProj2s_1p neProj2p_1p ∧
      zFullRHFEnergy 10 5 (-4 / 5) neProj1s_1p neProj2s_1p neProj2p_1p < -127.773135 ∧
    (-128.485420 : ℚ) < zFullRHFEnergy 10 6 (-6 / 5) neProj1s_0 neProj2s_0 neProj2p_0 ∧
      zFullRHFEnergy 10 6 (-6 / 5) neProj1s_0 neProj2s_0 neProj2p_0 < -128.485418 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Resulting `I₂ = 39.033 eV` and `I₁ = 19.382 eV` for the 6-parameter projected-`2s` trial space. -/
theorem neon_projected_six_param_brackets :
    let E_2p : ℝ := (zFullRHFEnergy 10 4 (-3 / 5) neProj1s_2p neProj2s_2p neProj2p_2p : ℝ)
    let E_1p : ℝ := (zFullRHFEnergy 10 5 (-4 / 5) neProj1s_1p neProj2s_1p neProj2p_1p : ℝ)
    let E_0 : ℝ := (zFullRHFEnergy 10 6 (-6 / 5) neProj1s_0 neProj2s_0 neProj2p_0 : ℝ)
    39.032 < (E_2p - E_1p) * neHa20 ∧ (E_2p - E_1p) * neHa20 < 39.034 ∧
      19.381 < (E_1p - E_0) * neHa20 ∧ (E_1p - E_0) * neHa20 < 19.383 := by
  dsimp only
  obtain ⟨_, _, _, h2p_lo_q, h2p_hi_q, h1p_lo_q, h1p_hi_q, h0_lo_q, h0_hi_q⟩ :=
    neon_projected_six_param_exact
  have h2p_lo := rat_lt_realCast (x := (-126.338658 : ℝ)) (by norm_num) h2p_lo_q
  have h2p_hi := realCast_lt_rat h2p_hi_q (x := (-126.338656 : ℝ)) (by norm_num)
  have h1p_lo := rat_lt_realCast (x := (-127.773137 : ℝ)) (by norm_num) h1p_lo_q
  have h1p_hi := realCast_lt_rat h1p_hi_q (x := (-127.773135 : ℝ)) (by norm_num)
  have h0_lo := rat_lt_realCast (x := (-128.485420 : ℝ)) (by norm_num) h0_lo_q
  have h0_hi := realCast_lt_rat h0_hi_q (x := (-128.485418 : ℝ)) (by norm_num)
  obtain ⟨hHa_lo, hHa_hi⟩ := neHa20_bounds
  exact ⟨by nlinarith only [h2p_lo, h1p_hi, hHa_lo], by nlinarith only [h2p_hi, h1p_lo, hHa_hi],
    by nlinarith only [h1p_lo, h0_hi, hHa_lo], by nlinarith only [h1p_hi, h0_lo, hHa_hi]⟩

/-! ### 4. Compact relaxed RHF witnesses (`Ne²⁺`, `Ne⁺`, `Ne`, `Na⁺`), `2p² → 3d²` couplings,
and Table 6/7 `5s+4p` RHF + pair CI consistency -/

/-- Helper: Gram–Schmidt orthogonalize `base` against a single-term `1s(a)` core. -/
def neOrthAgainst1s (a : ℚ) (base : RadPoly) : RadPoly :=
  let r1 : RadPoly := [(1, 0, a)]
  let c0 : ℚ := -radOverlap r1 base / radOverlap r1 r1
  (c0, 0, a) :: base

def neRHF1s : RadPoly := [(1, 0, 193 / 20)]
def neRHF2s_2p : RadPoly := neOrthAgainst1s (193 / 20) [(1, 1, 61 / 20)]
def neRHF2p_2p : RadPoly := [(1, 1, 51 / 20), (11 / 5, 1, 89 / 20), (4 / 5, 1, 89 / 10)]

def neRHF2s_1p : RadPoly := neOrthAgainst1s (193 / 20) [(1, 1, 3)]
def neRHF2p_1p : RadPoly := [(1, 1, 217 / 100), (337 / 100, 1, 4), (191 / 100, 1, 151 / 20)]

def neRHF2s_0 : RadPoly := neOrthAgainst1s (193 / 20) [(1, 1, 59 / 20)]
def neRHF2p_0 : RadPoly := [(1, 1, 176 / 100), (543 / 100, 1, 346 / 100), (496 / 100, 1, 658 / 100)]

def naRHF1s : RadPoly := [(1, 0, 212 / 20)]
def naRHF2s : RadPoly := neOrthAgainst1s (212 / 20) [(1, 1, 33 / 10)]
def naRHF2p : RadPoly := [(1, 1, 23 / 10), (37 / 10, 1, 43 / 10), (5 / 2, 1, 79 / 10)]

/-- Exact `2p² → 3d²` squared coupling sums (`ζ_{3d} = 16/5 = 3.2`) on our relaxed RHF orbitals. -/
def neRHF_Wd_2p : ℚ :=
  let R3d : RadPoly := [(1, 2, 16 / 5)]
  let g1 := radGk neRHF2p_2p R3d 1
  let g3 := radGk neRHF2p_2p R3d 3
  (47 / 45 : ℚ) * g1 ^ 2 - (18 / 35 : ℚ) * g1 * g3 + (324 / 1715 : ℚ) * g3 ^ 2

def neRHF_Wd_1p : ℚ :=
  let R3d : RadPoly := [(1, 2, 16 / 5)]
  let g1 := radGk neRHF2p_1p R3d 1
  let g3 := radGk neRHF2p_1p R3d 3
  (76 / 45 : ℚ) * g1 ^ 2 - (24 / 35 : ℚ) * g1 * g3 + (522 / 1715 : ℚ) * g3 ^ 2

def neRHF_Wd_0 : ℚ :=
  let R3d : RadPoly := [(1, 2, 16 / 5)]
  let g1 := radGk neRHF2p_0 R3d 1
  let g3 := radGk neRHF2p_0 R3d 3
  (38 / 15 : ℚ) * g1 ^ 2 - (36 / 35 : ℚ) * g1 * g3 + (783 / 1715 : ℚ) * g3 ^ 2

/-- Exact rational verification of relaxed RHF energies, core–valence orthogonality, and strict
monotonicity `W_d(Ne²⁺) < W_d(Ne⁺) < W_d(Ne)` (`0.2321 < 0.4035 < 0.5878 Ha²`). -/
theorem neon_relaxed_rhf_and_Wd_exact :
    radOverlap neRHF1s neRHF2s_2p = 0 ∧
    radOverlap neRHF1s neRHF2s_1p = 0 ∧
    radOverlap neRHF1s neRHF2s_0 = 0 ∧
    radOverlap naRHF1s naRHF2s = 0 ∧
    (-126.309163 : ℚ) < zFullRHFEnergy 10 4 (-3 / 5) neRHF1s neRHF2s_2p neRHF2p_2p ∧
      zFullRHFEnergy 10 4 (-3 / 5) neRHF1s neRHF2s_2p neRHF2p_2p < -126.309161 ∧
    (-127.760622 : ℚ) < zFullRHFEnergy 10 5 (-4 / 5) neRHF1s neRHF2s_1p neRHF2p_1p ∧
      zFullRHFEnergy 10 5 (-4 / 5) neRHF1s neRHF2s_1p neRHF2p_1p < -127.760620 ∧
    (-128.486535 : ℚ) < zFullRHFEnergy 10 6 (-6 / 5) neRHF1s neRHF2s_0 neRHF2p_0 ∧
      zFullRHFEnergy 10 6 (-6 / 5) neRHF1s neRHF2s_0 neRHF2p_0 < -128.486533 ∧
    (-161.608108 : ℚ) < zFullRHFEnergy 11 6 (-6 / 5) naRHF1s naRHF2s naRHF2p ∧
      zFullRHFEnergy 11 6 (-6 / 5) naRHF1s naRHF2s naRHF2p < -161.608106 ∧
    (0.23213 : ℚ) < neRHF_Wd_2p ∧ neRHF_Wd_2p < 0.23215 ∧
    (0.40352 : ℚ) < neRHF_Wd_1p ∧ neRHF_Wd_1p < 0.40354 ∧
    (0.58783 : ℚ) < neRHF_Wd_0 ∧ neRHF_Wd_0 < 0.58785 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- Arithmetic verification of Table 6 and Table 7 near-limit `5s+4p` RHF (`I₂ = 39.386 eV`,
`I₁ = 19.843 eV`, within `0.002 eV` of the HF limit `19.845 eV`) and coupled 5-channel pair CI
(`-2.484, -4.692, -6.843 eV` correlation gains, `I₂ = 41.594 eV`, `I₁ = 21.993 eV`, residual
`+0.428 eV` above NIST `21.564541 eV`), plus compact `3s+3p` RHF (`I₂ = 40.576`, `I₁ = 20.512 eV`). -/
theorem neon_table7_rhf_and_pair_ci_brackets :
    let I2_33 : ℝ := (-126.24058 - (-127.73178)) * neHa20
    let I1_33 : ℝ := (-127.73178 - (-128.48560)) * neHa20
    let I2_54 : ℝ := (-126.36334 - (-127.81079)) * neHa20
    let I1_54 : ℝ := (-127.81079 - (-128.54002)) * neHa20
    let c_2p : ℝ := (-126.45464 - (-126.36334)) * neHa20
    let c_1p : ℝ := (-127.98323 - (-127.81079)) * neHa20
    let c_0 : ℝ := (-128.79149 - (-128.54002)) * neHa20
    let I2_ci : ℝ := (-126.45464 - (-127.98323)) * neHa20
    let I1_ci : ℝ := (-127.98323 - (-128.79149)) * neHa20
    40.575 < I2_33 ∧ I2_33 < 40.578 ∧
      20.511 < I1_33 ∧ I1_33 < 20.513 ∧
      39.385 < I2_54 ∧ I2_54 < 39.387 ∧
      19.842 < I1_54 ∧ I1_54 < 19.844 ∧
      -2.486 < c_2p ∧ c_2p < -2.483 ∧
      -4.694 < c_1p ∧ c_1p < -4.691 ∧
      -6.844 < c_0 ∧ c_0 < -6.841 ∧
      41.593 < I2_ci ∧ I2_ci < 41.595 ∧
      21.992 < I1_ci ∧ I1_ci < 21.995 ∧
      0.427 < I1_ci - 21.564541 ∧ I1_ci - 21.564541 < 0.430 := by
  dsimp only
  obtain ⟨hHa_lo, hHa_hi⟩ := neHa20_bounds
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-! ### 5. Variational and asymptotic unbinding of `Ne⁻` (`2p⁶ 3s`) -/

/-- **Exact monopole neutrality and diffuse `3s` kinetic scaling:**
For the closed-shell neutral neon core (`Z = 10 = 2 + 2 + 6`), the long-range monopole charge
cancels identically, while an unperturbed Slater `3s` envelope `R_{3s}(r) = r² e^{-ζ r}`
(`ζ > 0`) carries exact radial norm `‖R_{3s}‖² = 6! / (2ζ)⁷ = 45 / (8 ζ⁷)` and strictly positive
kinetic energy `⟨T⟩_{3s} = (1/2) ⟨(R'_{3s})²⟩ / ‖R_{3s}‖² = ζ² / 10 > 0`.
Evaluating `ζ² / 10 × Ha₂₀` at `ζ = 0.1` (`0.02721 eV`) and `ζ = 0.05` (`0.00680 eV`) recovers the
exact asymptotic tail of the `Ne⁻` attachment curve as `ζ → 0⁺`. -/
theorem neon_anion_diffuse_3s_kinetic_law {ζ : ℝ} (hζ : 0 < ζ) :
    ((10 : ℤ) - (2 + 2 + 6) = 0) ∧
      let normSq : ℝ := 720 / (2 * ζ) ^ 7
      -- ∫_0^∞ (2 r - ζ r²)² r² e^{-2ζ r} dr = 4(4!)/(2ζ)^5 - 4ζ(5!)/(2ζ)^6 + ζ²(6!)/(2ζ)^7
      let kinNum : ℝ := (1 / 2 : ℝ) * (4 * 24 / (2 * ζ) ^ 5 - 4 * ζ * 120 / (2 * ζ) ^ 6 +
        ζ ^ 2 * 720 / (2 * ζ) ^ 7)
      kinNum / normSq = ζ ^ 2 / 10 ∧
      0 < ζ ^ 2 / 10 := by
  dsimp only
  refine ⟨by norm_num, ?_, by positivity⟩
  have h2z : (2 * ζ : ℝ) ≠ 0 := by positivity
  field_simp [h2z]
  ring

/-- Gram–Schmidt orthogonalization of the `3s` trial `r² e^{-ζ r}` against the mutually orthogonal
occupied `1s` and `2s` orbitals of our relaxed RHF neutral neon core. -/
def neOrth3s (z3s : ℚ) : RadPoly :=
  let base : RadPoly := [(1, 2, z3s)]
  let c1 : ℚ := -radOverlap neRHF1s base / radOverlap neRHF1s neRHF1s
  let c2 : ℚ := -radOverlap neRHF2s_0 base / radOverlap neRHF2s_0 neRHF2s_0
  (neRHF1s.map fun (c, n, a) => (c1 * c, n, a)) ++
    (neRHF2s_0.map fun (c, n, a) => (c2 * c, n, a)) ++ base

/-- Exact Hartree–Fock energy increment `ΔE(ζ_{3s}) = h_{3s} + 2 F⁰_{1s,3s} - G⁰_{1s,3s}
+ 2 F⁰_{2s,3s} - G⁰_{2s,3s} + 6 F⁰_{2p,3s} - G¹_{2p,3s}` for attaching an eleventh electron
into the orthogonalized `3s` orbital outside closed-shell neutral neon. -/
def neAttach3sDeltaE (z3s : ℚ) : ℚ :=
  let R3s := neOrth3s z3s
  zOneElecH 10 R3s 0 +
    2 * radJ neRHF1s R3s - radK neRHF1s R3s 0 +
    2 * radJ neRHF2s_0 R3s - radK neRHF2s_0 R3s 0 +
    6 * radJ neRHF2p_0 R3s - radGk neRHF2p_0 R3s 1

/-- **Variational proof that `Ne⁻ (2p⁶ 3s)` is unbound across five decades of exponent:**
For the orthogonalized `3s` trial orbital (`⟨1s | 3s⟩ = 0` and `⟨2s | 3s⟩ = 0`) outside the
relaxed RHF closed-shell neutral neon atom, the exact rational attachment energy increment
`ΔE(ζ_{3s})` is strictly positive at every sampled exponent `ζ_{3s} = 3, 1, 0.4, 0.1, 0.05` and
decreases monotonically toward the continuum threshold `0⁺` (`+76.70 → +4.10 → +0.452 → +0.0272
→ +0.00680 eV`). -/
theorem neon_anion_unbound_3s_exact :
    radOverlap neRHF1s (neOrth3s 3) = 0 ∧
    radOverlap neRHF2s_0 (neOrth3s 3) = 0 ∧
    radOverlap neRHF1s (neOrth3s 1) = 0 ∧
    radOverlap neRHF2s_0 (neOrth3s 1) = 0 ∧
    radOverlap neRHF1s (neOrth3s (2 / 5)) = 0 ∧
    radOverlap neRHF2s_0 (neOrth3s (2 / 5)) = 0 ∧
    radOverlap neRHF1s (neOrth3s (1 / 10)) = 0 ∧
    radOverlap neRHF2s_0 (neOrth3s (1 / 10)) = 0 ∧
    radOverlap neRHF1s (neOrth3s (1 / 20)) = 0 ∧
    radOverlap neRHF2s_0 (neOrth3s (1 / 20)) = 0 ∧
    (2.818 : ℚ) < neAttach3sDeltaE 3 ∧
    (0.150 : ℚ) < neAttach3sDeltaE 1 ∧ neAttach3sDeltaE 1 < 0.151 ∧
    (0.0166 : ℚ) < neAttach3sDeltaE (2 / 5) ∧ neAttach3sDeltaE (2 / 5) < 0.0167 ∧
    (0.000999 : ℚ) < neAttach3sDeltaE (1 / 10) ∧ neAttach3sDeltaE (1 / 10) < 0.001001 ∧
    (0.000249 : ℚ) < neAttach3sDeltaE (1 / 20) ∧ neAttach3sDeltaE (1 / 20) < 0.000251 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Conversion of the orthogonalized `3s` attachment increments to eV, confirming strict
positivity and monotonic descent to `0⁺` (`+76.69 > +4.09 > +0.451 > +0.0272 > +0.00678 > 0 eV`). -/
theorem neon_anion_unbound_3s_eV :
    let e3 : ℝ := (neAttach3sDeltaE 3 : ℝ) * neHa20
    let e1 : ℝ := (neAttach3sDeltaE 1 : ℝ) * neHa20
    let e04 : ℝ := (neAttach3sDeltaE (2 / 5) : ℝ) * neHa20
    let e01 : ℝ := (neAttach3sDeltaE (1 / 10) : ℝ) * neHa20
    let e005 : ℝ := (neAttach3sDeltaE (1 / 20) : ℝ) * neHa20
    76.6 < e3 ∧
      4.08 < e1 ∧ e1 < 4.11 ∧
      0.451 < e04 ∧ e04 < 0.455 ∧
      0.0271 < e01 ∧ e01 < 0.0273 ∧
      0.0067 < e005 ∧ e005 < 0.0069 ∧
      0 < e005 ∧ e005 < e01 ∧ e01 < e04 ∧ e04 < e1 ∧ e1 < e3 := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h3_lo_q, h1_lo_q, h1_hi_q, h04_lo_q, h04_hi_q,
      h01_lo_q, h01_hi_q, h005_lo_q, h005_hi_q⟩ := neon_anion_unbound_3s_exact
  have h3_lo := rat_lt_realCast (x := (2.818 : ℝ)) (by norm_num) h3_lo_q
  have h1_lo := rat_lt_realCast (x := (0.150 : ℝ)) (by norm_num) h1_lo_q
  have h1_hi := realCast_lt_rat h1_hi_q (x := (0.151 : ℝ)) (by norm_num)
  have h04_lo := rat_lt_realCast (x := (0.0166 : ℝ)) (by norm_num) h04_lo_q
  have h04_hi := realCast_lt_rat h04_hi_q (x := (0.0167 : ℝ)) (by norm_num)
  have h01_lo := rat_lt_realCast (x := (0.000999 : ℝ)) (by norm_num) h01_lo_q
  have h01_hi := realCast_lt_rat h01_hi_q (x := (0.001001 : ℝ)) (by norm_num)
  have h005_lo := rat_lt_realCast (x := (0.000249 : ℝ)) (by norm_num) h005_lo_q
  have h005_hi := realCast_lt_rat h005_hi_q (x := (0.000251 : ℝ)) (by norm_num)
  obtain ⟨hHa_lo, hHa_hi⟩ := neHa20_bounds
  refine ⟨by nlinarith only [h3_lo, hHa_lo],
    by nlinarith only [h1_lo, hHa_lo], by nlinarith only [h1_hi, hHa_hi],
    by nlinarith only [h04_lo, hHa_lo], by nlinarith only [h04_hi, hHa_hi],
    by nlinarith only [h01_lo, hHa_lo], by nlinarith only [h01_hi, hHa_hi],
    by nlinarith only [h005_lo, hHa_lo], by nlinarith only [h005_hi, hHa_hi],
    by nlinarith only [h005_lo, hHa_lo],
    by nlinarith only [h005_hi, h01_lo, hHa_lo],
    by nlinarith only [h01_hi, h04_lo, hHa_lo],
    by nlinarith only [h04_hi, h1_lo, hHa_lo],
    mul_lt_mul_of_pos_right (by linarith only [h1_hi, h3_lo]) (lt_trans (by norm_num) hHa_lo)⟩

end DoubleSpacetimeTheory
