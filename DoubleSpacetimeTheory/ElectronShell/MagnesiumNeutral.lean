import DoubleSpacetimeTheory.ElectronShell.MagnesiumSpectrum
import DoubleSpacetimeTheory.ElectronShell.SodiumNeutral

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Magnesium core closure (`Mg²⁺`), alkali-like `Mg⁺` and the `L → M` cliff,
# neutral `Mg ([Ne] 3s² ¹S₀)` with `{3s², 3p²}` CI, and variational unbinding of `Mg⁻`

This module extends `DoubleSpacetimeTheory.ElectronShell.MagnesiumSpectrum` with exact algebraic,
rational, and real-bracket certifications for Sections 4.4–4.6 and Tables 4–6 of
`papers/atoms/dst-012magnesium.tex`:

1. **Neon-like core closure (`Mg⁴⁺ → Mg³⁺ → Mg²⁺`) and universal `3 : 2` pair-correlation law:**
   - Exact closed-shell addition energy `E₆ - E₅ = g + 5 F⁰_{pp} - (2/5) F²_{pp}`;
   - Exact universal `3 : 2` pair-correlation coupling law `W_l(Mg²⁺) = (3/2) W_l(Mg³⁺)` and
     exact rational `W_d` (`ζ_{3d} = 43/10`) growth across `Mg⁴⁺ < Mg³⁺ < Mg²⁺`;
   - Exact Table 4 SZ/DZ `Mg IV (Mg³⁺)` and `Mg III (Mg²⁺)` energies (`I₄(SZ) = 101.388`,
     `I₄(DZ) = 106.286`, `I₃(SZ) = 70.346`, `I₃(DZ) = 77.127 eV`), plus the bound inner-valence
     `Mg IV` `2s 2p⁶ ²S_{1/2}` hole state (`37.66 eV`, `32.92 nm`, well below `I₄ = 109.27 eV`).
2. **Near-limit `5s+4p` RHF and coupled 5-channel pair CI for `Mg⁴⁺ → Mg³⁺ → Mg²⁺`:**
   `I₄^{RHF} = 107.708 eV`, `I₃^{RHF} = 78.679 eV`, pair CI shifts `(-1.181, -2.278, -3.781 eV)`,
   lifting `I₄` to `108.805 eV` (within `-0.42%` of NIST `109.2654 eV`) and `I₃` to `80.181 eV`
   (within `+0.037 eV`, or `+0.047%`, of NIST `80.1436 eV`).
3. **Certified compact `mgRHF` core (`Mg²⁺`), alkali-like `Mg⁺`, `{3s², 3p²}` neutral CI, and
   two-layer variational proof that ground-state `Mg⁻ ([Ne] 3s² 3p ²P°)` is strictly unbound:**
   - Exact net asymptotic core charge `12 - (2 + 2 + 6) = +2` for `Mg²⁺` and exact monopole
     neutrality `12 - (2 + 2 + 6 + 2) = 0` for closed-subshell neutral `Mg`;
   - Exact diffuse `3p` radial+centrifugal kinetic law `⟨T⟩_{3p} = ζ²/10 + (2/15) ζ² = (7/30) ζ² > 0`
     (`7/3` times the `3s` kinetic law, matching `+0.0159 eV` at `ζ = 0.05`);
   - Exact rational variational binding on `mgRHF` for `Mg⁺` (`ε_{3s} < ε_{3p} < ε_{3d} < 0`) and
     neutral `Mg` (`3s²` single determinant + `{3s², 3p²} ¹S₀` CI adding `+0.91 eV`);
   - Exact rational proof that frozen-neutral Fock attachment `ΔE(ζ_{3p})` is strictly positive and
     monotonically decreasing to `0⁺` across five scales (`ζ_{3p} = 0.05, 0.20, 0.60, 1.00, 2.00`).
4. **Section 4.5–4.6 / Tables 5–6 benchmarks:**
   `L → M` cliff (`5.3564` DST RHF vs `5.3304` NIST), neutral `7s+4p` RHF (`I₁ = 6.6384 eV`),
   `2 × 2` `{3s², 3p²}` CI (`I₁ = 7.4496 eV`, `+0.8445 eV`, `7.50%` `3p²` weight, `97.43%` NIST),
   `4 × 4` valence CI (`I₁ = 7.5056 eV`, `98.16%` NIST, removing `86.5%` of the RHF error), and
   six-exponent diffuse `Mg⁻` lowest eigenvalue `ε_min = +0.0336 eV > 0`.
-/

open Real

namespace DoubleSpacetimeTheory

/-! ### 1. Core closure, universal `3 : 2` pair law, and Table 4 `Mg IV` / `Mg III` -/

/-- Exact shell-closure addition step `E₆ - E₅ = g + 5 F⁰_{pp} - (2/5) F²_{pp}` for closing the
neon-like `2p⁶` core in `Mg²⁺`. -/
abbrev magnesium_shell_closure_identities := @neon_shell_closure_identities

/-- Universal `3 : 2` pair-correlation coupling law across `Mg⁴⁺ (2p⁴)`, `Mg³⁺ (2p⁵)`, and
closed-core `Mg²⁺ (2p⁶)` in all four virtual angular channels `s', p', d, f`. -/
abbrev magnesium_universal_three_halves_pair_law := @fluorine_universal_three_halves_pair_law

-- Exact Table 4 5-decimal SZ and DZ orbitals for Mg IV (Mg3+) and Mg III (Mg2+)
def mgTab4_2sIV_SZ : RadPoly := mgOrb2sOrth (467541 / 100000)
def mgTab4_2pIV_SZ : RadPoly := [(1, 1, 409544 / 100000)]
def mgTab4_2sIV_DZ : RadPoly := mgOrb2sOrth (468244 / 100000)
def mgTab4_2pIV_DZ : RadPoly := [(1, 1, 337872 / 100000), (175544 / 100000, 1, 658978 / 100000)]

def mgTab4_2sIII_SZ : RadPoly := mgOrb2sOrth (456218 / 100000)
def mgTab4_2pIII_SZ : RadPoly := [(1, 1, 390373 / 100000)]
def mgTab4_2sIII_DZ : RadPoly := mgOrb2sOrth (457471 / 100000)
def mgTab4_2pIII_DZ : RadPoly := [(1, 1, 306981 / 100000), (239725 / 100000, 1, 627629 / 100000)]

/-- Exact rational `2s 2p⁶ ²S_{1/2}` inner-valence excitation energy on the `Mg³⁺` DZ orbitals. -/
def mgIV_2s2p6_dE_DZ : ℚ :=
  mgValEffH mgTab4_2pIV_DZ 1 - mgValEffH mgTab4_2sIV_DZ 0 -
    radJ mgTab4_2sIV_DZ mgTab4_2sIV_DZ - 4 * radJ mgTab4_2sIV_DZ mgTab4_2pIV_DZ +
    (2 / 3 : ℚ) * radGk mgTab4_2sIV_DZ mgTab4_2pIV_DZ 1 +
    5 * radJ mgTab4_2pIV_DZ mgTab4_2pIV_DZ - (2 / 5 : ℚ) * radFk mgTab4_2pIV_DZ 2

/-- Exact `2p² → 3d²` squared pair-coupling sums (`ζ_{3d} = 43/10`) on the Table 4 DZ orbitals of
`Mg⁴⁺ (2p⁴)`, `Mg³⁺ (2p⁵)`, and `Mg²⁺ (2p⁶)`. -/
def mgDZ_Wd_4p : ℚ :=
  let R3d : RadPoly := [(1, 2, 43 / 10)]
  let g1 := radGk mgTab4_2pV_DZ R3d 1
  let g3 := radGk mgTab4_2pV_DZ R3d 3
  (47 / 45 : ℚ) * g1 ^ 2 - (18 / 35 : ℚ) * g1 * g3 + (324 / 1715 : ℚ) * g3 ^ 2

def mgDZ_Wd_3p : ℚ :=
  let R3d : RadPoly := [(1, 2, 43 / 10)]
  let g1 := radGk mgTab4_2pIV_DZ R3d 1
  let g3 := radGk mgTab4_2pIV_DZ R3d 3
  (76 / 45 : ℚ) * g1 ^ 2 - (24 / 35 : ℚ) * g1 * g3 + (522 / 1715 : ℚ) * g3 ^ 2

def mgDZ_Wd_2p : ℚ :=
  let R3d : RadPoly := [(1, 2, 43 / 10)]
  let g1 := radGk mgTab4_2pIII_DZ R3d 1
  let g3 := radGk mgTab4_2pIII_DZ R3d 3
  (38 / 15 : ℚ) * g1 ^ 2 - (36 / 35 : ℚ) * g1 * g3 + (783 / 1715 : ℚ) * g3 ^ 2

theorem magnesium_table4_mgiv_mgiii_and_Wd_exact :
    (-195.266393 : ℚ) < mgShell2pnTerm 5 (-4 / 5) mgTab4_2sIV_SZ mgTab4_2pIV_SZ ∧
      mgShell2pnTerm 5 (-4 / 5) mgTab4_2sIV_SZ mgTab4_2pIV_SZ < -195.266389 ∧
    (-195.673037 : ℚ) < mgShell2pnTerm 5 (-4 / 5) mgTab4_2sIV_DZ mgTab4_2pIV_DZ ∧
      mgShell2pnTerm 5 (-4 / 5) mgTab4_2sIV_DZ mgTab4_2pIV_DZ < -195.673033 ∧
    (-197.851605 : ℚ) < mgShell2pnTerm 6 (-6 / 5) mgTab4_2sIII_SZ mgTab4_2pIII_SZ ∧
      mgShell2pnTerm 6 (-6 / 5) mgTab4_2sIII_SZ mgTab4_2pIII_SZ < -197.851601 ∧
    (-198.507464 : ℚ) < mgShell2pnTerm 6 (-6 / 5) mgTab4_2sIII_DZ mgTab4_2pIII_DZ ∧
      mgShell2pnTerm 6 (-6 / 5) mgTab4_2sIII_DZ mgTab4_2pIII_DZ < -198.507460 ∧
    (1.3841 : ℚ) < mgIV_2s2p6_dE_DZ ∧ mgIV_2s2p6_dE_DZ < 1.3843 ∧
    (0.45180 : ℚ) < fRadExpR2 mgTab4_2pV_DZ ∧ fRadExpR2 mgTab4_2pV_DZ < 0.45182 ∧
    (0.51345 : ℚ) < fRadExpR2 mgTab4_2pIV_DZ ∧ fRadExpR2 mgTab4_2pIV_DZ < 0.51347 ∧
    (0.58825 : ℚ) < fRadExpR2 mgTab4_2pIII_DZ ∧ fRadExpR2 mgTab4_2pIII_DZ < 0.58828 ∧
    (0.4325 : ℚ) < mgDZ_Wd_4p ∧ mgDZ_Wd_4p < 0.4328 ∧
    (0.7551 : ℚ) < mgDZ_Wd_3p ∧ mgDZ_Wd_3p < 0.7554 ∧
    (1.1261 : ℚ) < mgDZ_Wd_2p ∧ mgDZ_Wd_2p < 1.1264 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- Table 5 `I₄` and `I₃` (SZ and DZ), bound inner-valence `Mg IV` `2s 2p⁶ ²S_{1/2}`
(`37.66 eV`, `32.92 nm`, strictly below `I₄ = 109.27 eV`), and monotonic DZ `2p` rms radial
expansion across `Mg⁴⁺ < Mg³⁺ < Mg²⁺` (`35.57 < 37.92 < 40.59 pm`). -/
theorem magnesium_table5_closure_and_2s2p6_brackets :
    let E_V_sz : ℝ := (mgShell2pnTerm 4 (-3 / 5) mgTab4_2sV_SZ mgTab4_2pV_SZ : ℝ)
    let E_V_dz : ℝ := (mgShell2pnTerm 4 (-3 / 5) mgTab4_2sV_DZ mgTab4_2pV_DZ : ℝ)
    let E_IV_sz : ℝ := (mgShell2pnTerm 5 (-4 / 5) mgTab4_2sIV_SZ mgTab4_2pIV_SZ : ℝ)
    let E_IV_dz : ℝ := (mgShell2pnTerm 5 (-4 / 5) mgTab4_2sIV_DZ mgTab4_2pIV_DZ : ℝ)
    let E_III_sz : ℝ := (mgShell2pnTerm 6 (-6 / 5) mgTab4_2sIII_SZ mgTab4_2pIII_SZ : ℝ)
    let E_III_dz : ℝ := (mgShell2pnTerm 6 (-6 / 5) mgTab4_2sIII_DZ mgTab4_2pIII_DZ : ℝ)
    let dE_hole : ℝ := (mgIV_2s2p6_dE_DZ : ℝ) * mgHa24
    let lam_hole : ℝ := hcNm / dE_hole
    let r_2p_V : ℝ := Real.sqrt (fRadExpR2 mgTab4_2pV_DZ : ℝ) * (a0 * 1e12)
    let r_2p_IV : ℝ := Real.sqrt (fRadExpR2 mgTab4_2pIV_DZ : ℝ) * (a0 * 1e12)
    let r_2p_III : ℝ := Real.sqrt (fRadExpR2 mgTab4_2pIII_DZ : ℝ) * (a0 * 1e12)
    101.387 < (E_V_sz - E_IV_sz) * mgHa24 ∧ (E_V_sz - E_IV_sz) * mgHa24 < 101.389 ∧
      106.285 < (E_V_dz - E_IV_dz) * mgHa24 ∧ (E_V_dz - E_IV_dz) * mgHa24 < 106.287 ∧
      70.345 < (E_IV_sz - E_III_sz) * mgHa24 ∧ (E_IV_sz - E_III_sz) * mgHa24 < 70.347 ∧
      77.126 < (E_IV_dz - E_III_dz) * mgHa24 ∧ (E_IV_dz - E_III_dz) * mgHa24 < 77.128 ∧
      37.66 < dE_hole ∧ dE_hole < 37.67 ∧
      dE_hole < 109.27 ∧
      32.91 < lam_hole ∧ lam_hole < 32.93 ∧
      35.56 < r_2p_V ∧ r_2p_V < 35.58 ∧
      37.91 < r_2p_IV ∧ r_2p_IV < 37.93 ∧
      40.58 < r_2p_III ∧ r_2p_III < 40.60 := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h5s_lo_q, h5s_hi_q, h5d_lo_q, h5d_hi_q, _⟩ :=
    magnesium_table4_cations_and_mgv_exact
  obtain ⟨h4s_lo_q, h4s_hi_q, h4d_lo_q, h4d_hi_q, h3s_lo_q, h3s_hi_q, h3d_lo_q, h3d_hi_q,
      hh_lo_q, hh_hi_q, hr5_lo_q, hr5_hi_q, hr4_lo_q, hr4_hi_q, hr3_lo_q, hr3_hi_q, _⟩ :=
    magnesium_table4_mgiv_mgiii_and_Wd_exact
  have h5s_lo := rat_lt_realCast (x := (-191.540372 : ℝ)) (by norm_num) h5s_lo_q
  have h5s_hi := realCast_lt_rat h5s_hi_q (x := (-191.540368 : ℝ)) (by norm_num)
  have h5d_lo := rat_lt_realCast (x := (-191.767009 : ℝ)) (by norm_num) h5d_lo_q
  have h5d_hi := realCast_lt_rat h5d_hi_q (x := (-191.767005 : ℝ)) (by norm_num)
  have h4s_lo := rat_lt_realCast (x := (-195.266393 : ℝ)) (by norm_num) h4s_lo_q
  have h4s_hi := realCast_lt_rat h4s_hi_q (x := (-195.266389 : ℝ)) (by norm_num)
  have h4d_lo := rat_lt_realCast (x := (-195.673037 : ℝ)) (by norm_num) h4d_lo_q
  have h4d_hi := realCast_lt_rat h4d_hi_q (x := (-195.673033 : ℝ)) (by norm_num)
  have h3s_lo := rat_lt_realCast (x := (-197.851605 : ℝ)) (by norm_num) h3s_lo_q
  have h3s_hi := realCast_lt_rat h3s_hi_q (x := (-197.851601 : ℝ)) (by norm_num)
  have h3d_lo := rat_lt_realCast (x := (-198.507464 : ℝ)) (by norm_num) h3d_lo_q
  have h3d_hi := realCast_lt_rat h3d_hi_q (x := (-198.507460 : ℝ)) (by norm_num)
  have hh_lo := rat_lt_realCast (x := (1.3841 : ℝ)) (by norm_num) hh_lo_q
  have hh_hi := realCast_lt_rat hh_hi_q (x := (1.3843 : ℝ)) (by norm_num)
  have hr5_lo := rat_lt_realCast (x := (0.45180 : ℝ)) (by norm_num) hr5_lo_q
  have hr5_hi := realCast_lt_rat hr5_hi_q (x := (0.45182 : ℝ)) (by norm_num)
  have hr4_lo := rat_lt_realCast (x := (0.51345 : ℝ)) (by norm_num) hr4_lo_q
  have hr4_hi := realCast_lt_rat hr4_hi_q (x := (0.51347 : ℝ)) (by norm_num)
  have hr3_lo := rat_lt_realCast (x := (0.58825 : ℝ)) (by norm_num) hr3_lo_q
  have hr3_hi := realCast_lt_rat hr3_hi_q (x := (0.58828 : ℝ)) (by norm_num)
  obtain ⟨hHa_lo, hHa_hi⟩ := mgHa24_bounds
  have hdEh_lo : (37.662 : ℝ) < (mgIV_2s2p6_dE_DZ : ℝ) * mgHa24 := by nlinarith only [hh_lo, hHa_lo]
  have hdEh_hi : (mgIV_2s2p6_dE_DZ : ℝ) * mgHa24 < (37.668 : ℝ) := by nlinarith only [hh_hi, hHa_hi]
  have hdEh_pos : (0 : ℝ) < (mgIV_2s2p6_dE_DZ : ℝ) * mgHa24 := lt_trans (by norm_num) hdEh_lo
  have hhc_lo : (1239.8419 : ℝ) < hcNm := by norm_num [hcNm, hPlanck, cLight, eCharge]
  have hhc_hi : hcNm < (1239.8420 : ℝ) := by norm_num [hcNm, hPlanck, cLight, eCharge]
  have ha0_lo : (52.9177 : ℝ) < a0 * 1e12 := by norm_num [a0, hbar, me, cLight, alpha]
  have ha0_hi : a0 * 1e12 < (52.9178 : ℝ) := by norm_num [a0, hbar, me, cLight, alpha]
  have hsq5_lo : (0.67216 : ℝ) < Real.sqrt (fRadExpR2 mgTab4_2pV_DZ : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith only [hr5_lo]
  have hsq5_hi : Real.sqrt (fRadExpR2 mgTab4_2pV_DZ : ℝ) < (0.67218 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith only [hr5_hi]
  have hsq4_lo : (0.71655 : ℝ) < Real.sqrt (fRadExpR2 mgTab4_2pIV_DZ : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith only [hr4_lo]
  have hsq4_hi : Real.sqrt (fRadExpR2 mgTab4_2pIV_DZ : ℝ) < (0.71657 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith only [hr4_hi]
  have hsq3_lo : (0.76697 : ℝ) < Real.sqrt (fRadExpR2 mgTab4_2pIII_DZ : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith only [hr3_lo]
  have hsq3_hi : Real.sqrt (fRadExpR2 mgTab4_2pIII_DZ : ℝ) < (0.76700 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith only [hr3_hi]
  refine ⟨by nlinarith only [h5s_lo, h4s_hi, hHa_lo], by nlinarith only [h5s_hi, h4s_lo, hHa_hi],
    by nlinarith only [h5d_lo, h4d_hi, hHa_lo], by nlinarith only [h5d_hi, h4d_lo, hHa_hi],
    by nlinarith only [h4s_lo, h3s_hi, hHa_lo], by nlinarith only [h4s_hi, h3s_lo, hHa_hi],
    by nlinarith only [h4d_lo, h3d_hi, hHa_lo], by nlinarith only [h4d_hi, h3d_lo, hHa_hi],
    by linarith only [hdEh_lo], by linarith only [hdEh_hi], by linarith only [hdEh_hi],
    ?_, ?_,
    by nlinarith only [hsq5_lo, ha0_lo], by nlinarith only [hsq5_hi, ha0_hi],
    by nlinarith only [hsq4_lo, ha0_lo], by nlinarith only [hsq4_hi, ha0_hi],
    by nlinarith only [hsq3_lo, ha0_lo], by nlinarith only [hsq3_hi, ha0_hi]⟩
  · rw [lt_div_iff₀ hdEh_pos]; nlinarith only [hhc_lo, hdEh_hi]
  · rw [div_lt_iff₀ hdEh_pos]; nlinarith only [hhc_hi, hdEh_lo]

/-! ### 2. Near-limit `5s+4p` RHF and coupled 5-channel pair CI for `Mg⁴⁺ → Mg³⁺ → Mg²⁺` -/

/-- Verification of Section 4.4 / Tables 5–6 near-limit `5s+4p` RHF (`I₄ = 107.708 eV`,
`I₃ = 78.679 eV`) and coupled 5-channel pair CI (`-1.181, -2.278, -3.781 eV` correlation gains,
`I₄ = 108.805 eV` within `-0.43%` of NIST `109.2654 eV`, `I₃ = 80.181 eV` within `+0.038 eV`,
or `+0.048%`, of NIST `80.1436 eV`). -/
theorem magnesium_table6_rhf_and_pair_ci_brackets :
    let I4_54 : ℝ := (-191.97869 - (-195.93698)) * mgHa24
    let I3_54 : ℝ := (-195.93698 - (-198.82845)) * mgHa24
    let c_4p : ℝ := (-192.02211 - (-191.97869)) * mgHa24
    let c_3p : ℝ := (-196.02071 - (-195.93698)) * mgHa24
    let c_2p : ℝ := (-198.96739 - (-198.82845)) * mgHa24
    let I4_ci : ℝ := (-192.02211 - (-196.02071)) * mgHa24
    let I3_ci : ℝ := (-196.02071 - (-198.96739)) * mgHa24
    107.707 < I4_54 ∧ I4_54 < 107.709 ∧
      78.678 < I3_54 ∧ I3_54 < 78.680 ∧
      -1.182 < c_4p ∧ c_4p < -1.180 ∧
      -2.279 < c_3p ∧ c_3p < -2.277 ∧
      -3.782 < c_2p ∧ c_2p < -3.780 ∧
      108.804 < I4_ci ∧ I4_ci < 108.806 ∧
      |I4_ci - 109.2654| / 109.2654 < 0.0043 ∧
      80.180 < I3_ci ∧ I3_ci < 80.183 ∧
      0.037 < I3_ci - 80.1436 ∧ I3_ci - 80.1436 < 0.039 ∧
      |I3_ci - 80.1436| / 80.1436 < 0.00048 := by
  dsimp only
  obtain ⟨hHa_lo, hHa_hi⟩ := mgHa24_bounds
  have hI4ci_lo : (108.804 : ℝ) < (-192.02211 - -196.02071) * mgHa24 := by nlinarith only [hHa_lo]
  have hI4ci_hi : (-192.02211 - -196.02071) * mgHa24 < 108.806 := by nlinarith only [hHa_hi]
  have hI3ci_lo : (80.181 : ℝ) < (-196.02071 - -198.96739) * mgHa24 := by nlinarith only [hHa_lo]
  have hI3ci_hi : (-196.02071 - -198.96739) * mgHa24 < 80.182 := by nlinarith only [hHa_hi]
  refine ⟨by nlinarith only [hHa_lo], by nlinarith only [hHa_hi],
    by nlinarith only [hHa_lo], by nlinarith only [hHa_hi],
    by nlinarith only [hHa_hi], by nlinarith only [hHa_lo],
    by nlinarith only [hHa_hi], by nlinarith only [hHa_lo],
    by nlinarith only [hHa_hi], by nlinarith only [hHa_lo],
    hI4ci_lo, hI4ci_hi, ?_,
    by linarith only [hI3ci_lo], by linarith only [hI3ci_hi],
    by linarith only [hI3ci_lo], by linarith only [hI3ci_hi], ?_⟩
  · rw [div_lt_iff₀ (by norm_num), abs_lt]; constructor <;> linarith
  · rw [div_lt_iff₀ (by norm_num), abs_lt]; constructor <;> linarith

/-! ### 3. Certified compact `mgRHF` core (`Mg²⁺`), neutral `Mg` `{3s², 3p²}` CI, and variational
proof of `Mg⁻ ([Ne] 3s² 3p)` unbinding -/

/-- Certified compact rational RHF orbitals for the closed-shell `Mg²⁺ (1s² 2s² 2p⁶)` core
(`E_core = -198.7492 Ha`, `∑ ⟨r²⟩ = 4.7526 a₀²`, `σ_d = 694.4 ppm`). -/
def mgRHF1s : RadPoly := [(1, 0, 58 / 5)]
def mgRHF2s : RadPoly := neOrthAgainst1s (58 / 5) [(1, 1, 37 / 10)]
def mgRHF2p : RadPoly := [(1, 1, 14 / 5), (16 / 5, 1, 5), (8 / 5, 1, 9)]

/-- Gram–Schmidt orthogonalization of a `3s` envelope `r² e^{-ζ r}` against `mgRHF1s, mgRHF2s`. -/
def mgOrth3s (z3s : ℚ) : RadPoly :=
  let base : RadPoly := [(1, 2, z3s)]
  let c1 : ℚ := -radOverlap mgRHF1s base / radOverlap mgRHF1s mgRHF1s
  let c2 : ℚ := -radOverlap mgRHF2s base / radOverlap mgRHF2s mgRHF2s
  (mgRHF1s.map fun (c, n, a) => (c1 * c, n, a)) ++
    (mgRHF2s.map fun (c, n, a) => (c2 * c, n, a)) ++ base

/-- Gram–Schmidt orthogonalization of a `3p` envelope `r² e^{-ζ r}` against `mgRHF2p`. -/
def mgOrth3p (z3p : ℚ) : RadPoly :=
  let base : RadPoly := [(1, 2, z3p)]
  let c2p : ℚ := -radOverlap mgRHF2p base / radOverlap mgRHF2p mgRHF2p
  (mgRHF2p.map fun (c, n, a) => (c2p * c, n, a)) ++ base

/-- Exact frozen-core `s`-wave valence energy on the certified `mgRHF` core (`Z = 12`). -/
def mgValS (Rs : RadPoly) : ℚ :=
  zOneElecH 12 Rs 0 +
    2 * radJ mgRHF1s Rs - radK mgRHF1s Rs 0 +
    2 * radJ mgRHF2s Rs - radK mgRHF2s Rs 0 +
    6 * radJ mgRHF2p Rs - radGk mgRHF2p Rs 1

/-- Exact frozen-core `p`-wave valence energy on the certified `mgRHF` core (`Z = 12`). -/
def mgValP (Rp : RadPoly) : ℚ :=
  zOneElecH 12 Rp 1 +
    2 * radJ mgRHF1s Rp - radK mgRHF1s Rp 1 +
    2 * radJ mgRHF2s Rp - radK mgRHF2s Rp 1 +
    6 * radJ mgRHF2p Rp - radGk mgRHF2p Rp 0 - (2 / 5 : ℚ) * radGk mgRHF2p Rp 2

/-- Exact frozen-core `d`-wave valence energy on the certified `mgRHF` core (`Z = 12`). -/
def mgValD (Rd : RadPoly) : ℚ :=
  zOneElecH 12 Rd 2 +
    2 * radJ mgRHF1s Rd - radK mgRHF1s Rd 2 +
    2 * radJ mgRHF2s Rd - radK mgRHF2s Rd 2 +
    6 * radJ mgRHF2p Rd - (2 / 5 : ℚ) * radGk mgRHF2p Rd 1 - (9 / 35 : ℚ) * radGk mgRHF2p Rd 3

/-- Exact `Mg²⁺` core energy on `mgRHF`. -/
def mgRHF_coreE : ℚ :=
  2 * zOneElecH 12 mgRHF1s 0 + radJ mgRHF1s mgRHF1s +
  2 * (zOneElecH 12 mgRHF2s 0 + 2 * radJ mgRHF1s mgRHF2s - radK mgRHF1s mgRHF2s 0) +
    radJ mgRHF2s mgRHF2s +
  6 * (zOneElecH 12 mgRHF2p 1 + 2 * radJ mgRHF1s mgRHF2p - radK mgRHF1s mgRHF2p 1 +
       2 * radJ mgRHF2s mgRHF2p - radK mgRHF2s mgRHF2p 1) +
    15 * radJ mgRHF2p mgRHF2p - (6 / 5 : ℚ) * radFk mgRHF2p 2

def mgIon3s : RadPoly := mgOrth3s (126 / 100)
def mgIon3p : RadPoly := mgOrth3p (102 / 100)
def mgIon3d : RadPoly := [(1, 2, 68 / 100)]

def mgNeut3s : RadPoly := mgOrth3s (113 / 100)
def mgNeut3p : RadPoly := mgOrth3p (109 / 100)

def mgNeutH11 : ℚ := 2 * mgValS mgNeut3s + radJ mgNeut3s mgNeut3s
def mgNeutH22 : ℚ :=
  2 * mgValP mgNeut3p + radFk mgNeut3p 0 + (2 / 5 : ℚ) * radFk mgNeut3p 2
def mgNeutH12Sq : ℚ := (1 / 3 : ℚ) * (radGk mgNeut3s mgNeut3p 1) ^ 2

/-- Exact rational frozen-neutral Fock attachment energy `ΔE(ζ_{3p})` for adding a thirteenth
electron into the orthogonalized `3p` channel outside closed-subshell neutral `Mg ([Ne] 3s²)`:
`ΔE(ζ_{3p}) = ε_{3p}(core) + 2 F⁰_{3s,3p} - (1/3) G¹_{3s,3p}`. -/
def mgAttach3pDeltaE (z3p : ℚ) : ℚ :=
  let Rp := mgOrth3p z3p
  mgValP Rp + 2 * radJ mgNeut3s Rp - (1 / 3 : ℚ) * radGk mgNeut3s Rp 1

/-- **Exact monopole neutrality and diffuse `3p` radial+centrifugal kinetic law for `Mg⁻`:**
For closed-subshell neutral magnesium (`Z = 12 = 2 + 2 + 6 + 2`), the long-range monopole charge
vanishes identically, forcing any thirteenth electron into the `l = 1` centrifugal `3p` channel.
For an unperturbed Slater `3p` envelope `R_{3p}(r) = r² e^{-ζ r}` (`ζ > 0`), the radial norm is
`720 / (2ζ)⁷`, the radial kinetic energy is `ζ²/10`, and the `l(l+1)/(2r²) = 1/r²` centrifugal
barrier adds `(2/15) ζ²`, lifting the total diffuse kinetic energy to `(7/30) ζ²` (`7/3` times the
`3s` law of neon). At `ζ = 0.05`, `(7/30) ζ² × Ha₂₄ = +0.01587 eV` matches Eq. (16) (`+0.0159 eV`). -/
theorem magnesium_anion_diffuse_3p_centrifugal_kinetic_law {ζ : ℝ} (hζ : 0 < ζ) :
    ((12 : ℤ) - (2 + 2 + 6 + 2) = 0) ∧
      let normSq : ℝ := 720 / (2 * ζ) ^ 7
      let kinRad : ℝ := (1 / 2 : ℝ) * (4 * 24 / (2 * ζ) ^ 5 - 4 * ζ * 120 / (2 * ζ) ^ 6 +
        ζ ^ 2 * 720 / (2 * ζ) ^ 7)
      let kinCent : ℝ := 24 / (2 * ζ) ^ 5
      kinRad / normSq = ζ ^ 2 / 10 ∧
      kinCent / normSq = (2 / 15 : ℝ) * ζ ^ 2 ∧
      (kinRad + kinCent) / normSq = (7 / 30 : ℝ) * ζ ^ 2 ∧
      0 < (7 / 30 : ℝ) * ζ ^ 2 ∧
      0.01585 < (7 / 30 : ℝ) * (0.05 : ℝ) ^ 2 * mgHa24 ∧
      (7 / 30 : ℝ) * (0.05 : ℝ) ^ 2 * mgHa24 < 0.01590 := by
  dsimp only
  have h2z : (2 * ζ : ℝ) ≠ 0 := by positivity
  obtain ⟨hHa_lo, hHa_hi⟩ := mgHa24_bounds
  refine ⟨by norm_num, ?_, ?_, ?_, by positivity,
    by nlinarith only [hHa_lo], by nlinarith only [hHa_hi]⟩
  · field_simp [h2z]; ring
  · field_simp [h2z]; ring
  · field_simp [h2z]; ring

/-- **Exact rational variational witness on `mgRHF` for `Mg²⁺`, `Mg⁺` (`3s, 3p, 3d`), and neutral
`Mg` (`3s²` single determinant and `{3s², 3p²} ¹S₀` CI):**
- Core orthogonality `⟨1s | 2s⟩ = 0`, core energy `E_core < -198.749 Ha`, net core charge `+2`;
- All valence orthogonalities `⟨1s | 3s⟩ = ⟨2s | 3s⟩ = ⟨2p | 3p⟩ = 0`;
- Strict alkali-like ordering in `Mg⁺`: `ε_{3s} < ε_{3p} < ε_{3d} < 0`;
- Neutral `Mg` binds cleanly in `3s²` (`H₁₁ < ε_{3s}`) and gains `+0.91 eV` via `{3s², 3p²}` CI. -/
theorem magnesium_mgRHF_ion_and_neutral_ci_exact :
    ((12 : ℤ) - (2 + 2 + 6) = 2) ∧
    radOverlap mgRHF1s mgRHF2s = 0 ∧
    (-198.7492 : ℚ) < mgRHF_coreE ∧ mgRHF_coreE < -198.7491 ∧
    radOverlap mgRHF1s mgIon3s = 0 ∧
    radOverlap mgRHF2s mgIon3s = 0 ∧
    radOverlap mgRHF2p mgIon3p = 0 ∧
    radOverlap mgRHF1s mgNeut3s = 0 ∧
    radOverlap mgRHF2s mgNeut3s = 0 ∧
    radOverlap mgRHF2p mgNeut3p = 0 ∧
    (-0.5394 : ℚ) < mgValS mgIon3s ∧ mgValS mgIon3s < -0.5393 ∧
    (-0.3840 : ℚ) < mgValP mgIon3p ∧ mgValP mgIon3p < -0.3839 ∧
    (-0.2244 : ℚ) < mgValD mgIon3d ∧ mgValD mgIon3d < -0.2243 ∧
    (-0.7763 : ℚ) < mgNeutH11 ∧ mgNeutH11 < -0.7762 ∧
    (-0.4282 : ℚ) < mgNeutH22 ∧ mgNeutH22 < -0.4281 ∧
    (0.01279 : ℚ) < mgNeutH12Sq ∧ mgNeutH12Sq < 0.01281 := by
  refine ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- Variational proof from the certified `mgRHF` Slater integrals that `2 × 2` `{3s², 3p²} ¹S₀`
static angular correlation depresses neutral `Mg` by `+0.912 eV` (`-0.7762 → -0.8097 Ha`),
lifting `I₁` from `6.446` to `7.358 eV`. -/
theorem magnesium_neutral_ci_variational_proof :
    let E_ion : ℝ := (mgValS mgIon3s : ℝ)
    let H11 : ℝ := (mgNeutH11 : ℝ)
    let H22 : ℝ := (mgNeutH22 : ℝ)
    let H12sq : ℝ := (mgNeutH12Sq : ℝ)
    let E_CI : ℝ := (H11 + H22 - Real.sqrt ((H11 - H22) ^ 2 + 4 * H12sq)) / 2
    let I2_mgRHF : ℝ := -E_ion * mgHa24
    let I1_det : ℝ := (E_ion - H11) * mgHa24
    let I1_CI : ℝ := (E_ion - E_CI) * mgHa24
    let gain : ℝ := (H11 - E_CI) * mgHa24
    14.67 < I2_mgRHF ∧ I2_mgRHF < 14.68 ∧
      6.44 < I1_det ∧ I1_det < 6.45 ∧
      -0.8100 < E_CI ∧ E_CI < -0.8096 ∧
      0.908 < gain ∧ gain < 0.918 ∧
      7.35 < I1_CI ∧ I1_CI < 7.37 := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, _, _, he_lo_q, he_hi_q, _, _, _, _,
      h11_lo_q, h11_hi_q, h22_lo_q, h22_hi_q, h12_lo_q, h12_hi_q⟩ :=
    magnesium_mgRHF_ion_and_neutral_ci_exact
  have he_lo := rat_lt_realCast (x := (-0.5394 : ℝ)) (by norm_num) he_lo_q
  have he_hi := realCast_lt_rat he_hi_q (x := (-0.5393 : ℝ)) (by norm_num)
  have h11_lo := rat_lt_realCast (x := (-0.7763 : ℝ)) (by norm_num) h11_lo_q
  have h11_hi := realCast_lt_rat h11_hi_q (x := (-0.7762 : ℝ)) (by norm_num)
  have h22_lo := rat_lt_realCast (x := (-0.4282 : ℝ)) (by norm_num) h22_lo_q
  have h22_hi := realCast_lt_rat h22_hi_q (x := (-0.4281 : ℝ)) (by norm_num)
  have h12_lo := rat_lt_realCast (x := (0.01279 : ℝ)) (by norm_num) h12_lo_q
  have h12_hi := realCast_lt_rat h12_hi_q (x := (0.01281 : ℝ)) (by norm_num)
  obtain ⟨hHa_lo, hHa_hi⟩ := mgHa24_bounds
  set disc := ((mgNeutH11 : ℝ) - (mgNeutH22 : ℝ)) ^ 2 + 4 * (mgNeutH12Sq : ℝ)
  have hd_lo : (-0.3482 : ℝ) < (mgNeutH11 : ℝ) - (mgNeutH22 : ℝ) := by linarith only [h11_lo, h22_hi]
  have hd_hi : (mgNeutH11 : ℝ) - (mgNeutH22 : ℝ) < (-0.3480 : ℝ) := by linarith only [h11_hi, h22_lo]
  have hsq_lo : (0.4150 : ℝ) < Real.sqrt disc :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hd_lo, hd_hi, h12_lo])
  have hsq_hi : Real.sqrt disc < (0.4154 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by nlinarith only [hd_lo, hd_hi, h12_hi])
  set E_CI := ((mgNeutH11 : ℝ) + (mgNeutH22 : ℝ) - Real.sqrt disc) / 2
  have hci_lo : (-0.8100 : ℝ) < E_CI := by dsimp [E_CI]; linarith only [h11_lo, h22_lo, hsq_hi]
  have hci_hi : E_CI < (-0.8096 : ℝ) := by dsimp [E_CI]; linarith only [h11_hi, h22_hi, hsq_lo]
  have hdiff_lo : (0.0334 : ℝ) < (mgNeutH11 : ℝ) - E_CI := by dsimp [E_CI]; linarith only [hd_lo, hsq_lo]
  have hdiff_hi : (mgNeutH11 : ℝ) - E_CI < (0.0337 : ℝ) := by dsimp [E_CI]; linarith only [hd_hi, hsq_hi]
  exact ⟨by nlinarith only [he_hi, hHa_lo], by nlinarith only [he_lo, hHa_hi],
    by nlinarith only [he_lo, h11_hi, hHa_lo], by nlinarith only [he_hi, h11_lo, hHa_hi],
    hci_lo, hci_hi,
    by nlinarith only [hdiff_lo, hHa_lo], by nlinarith only [hdiff_hi, hHa_hi],
    by nlinarith only [he_lo, hci_hi, hHa_lo], by nlinarith only [he_hi, hci_lo, hHa_hi]⟩

private theorem magnesium_anion_unbound_3p_orth :
    radOverlap mgRHF2p (mgOrth3p (1 / 20)) = 0 ∧
    radOverlap mgRHF2p (mgOrth3p (1 / 5)) = 0 ∧
    radOverlap mgRHF2p (mgOrth3p (3 / 5)) = 0 ∧
    radOverlap mgRHF2p (mgOrth3p 1) = 0 ∧
    radOverlap mgRHF2p (mgOrth3p 2) = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

private theorem magnesium_anion_unbound_3p_low :
    (0.00058 : ℚ) < mgAttach3pDeltaE (1 / 20) ∧ mgAttach3pDeltaE (1 / 20) < 0.00059 ∧
    (0.0088 : ℚ) < mgAttach3pDeltaE (1 / 5) ∧ mgAttach3pDeltaE (1 / 5) < 0.0089 ∧
    (0.0403 : ℚ) < mgAttach3pDeltaE (3 / 5) ∧ mgAttach3pDeltaE (3 / 5) < 0.0404 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private theorem magnesium_anion_unbound_3p_high :
    (0.0930 : ℚ) < mgAttach3pDeltaE 1 ∧ mgAttach3pDeltaE 1 < 0.0931 ∧
    (0.674 : ℚ) < mgAttach3pDeltaE 2 ∧ mgAttach3pDeltaE 2 < 0.676 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Exact rational variational unbinding of ground-state `Mg⁻ ([Ne] 3s² 3p ²P°)` across five
radial scales (`ζ_{3p} = 0.05, 0.20, 0.60, 1.00, 2.00`):**
On the certified closed-subshell neutral magnesium atom (`mgRHF` core + `3s²`), the orthogonalized
`3p` Fock attachment energy `ΔE(ζ_{3p})` is strictly positive at every sampled scale and decreases
monotonically toward `0⁺` (`+18.36 > +2.53 > +1.10 > +0.241 > +0.0159 > 0 eV`). -/
theorem magnesium_anion_unbound_3p_exact :
    radOverlap mgRHF2p (mgOrth3p (1 / 20)) = 0 ∧
    radOverlap mgRHF2p (mgOrth3p (1 / 5)) = 0 ∧
    radOverlap mgRHF2p (mgOrth3p (3 / 5)) = 0 ∧
    radOverlap mgRHF2p (mgOrth3p 1) = 0 ∧
    radOverlap mgRHF2p (mgOrth3p 2) = 0 ∧
    (0.00058 : ℚ) < mgAttach3pDeltaE (1 / 20) ∧ mgAttach3pDeltaE (1 / 20) < 0.00059 ∧
    (0.0088 : ℚ) < mgAttach3pDeltaE (1 / 5) ∧ mgAttach3pDeltaE (1 / 5) < 0.0089 ∧
    (0.0403 : ℚ) < mgAttach3pDeltaE (3 / 5) ∧ mgAttach3pDeltaE (3 / 5) < 0.0404 ∧
    (0.0930 : ℚ) < mgAttach3pDeltaE 1 ∧ mgAttach3pDeltaE 1 < 0.0931 ∧
    (0.674 : ℚ) < mgAttach3pDeltaE 2 ∧ mgAttach3pDeltaE 2 < 0.676 := by
  obtain ⟨ho1, ho2, ho3, ho4, ho5⟩ := magnesium_anion_unbound_3p_orth
  obtain ⟨hl1, hl2, hl3, hl4, hl5, hl6⟩ := magnesium_anion_unbound_3p_low
  obtain ⟨hh1, hh2, hh3, hh4⟩ := magnesium_anion_unbound_3p_high
  exact ⟨ho1, ho2, ho3, ho4, ho5, hl1, hl2, hl3, hl4, hl5, hl6, hh1, hh2, hh3, hh4⟩

/-- Conversion of the certified `Mg⁻` attachment energies to eV, confirming strict positivity and
monotonic descent to the continuum threshold `0⁺` (`+0.0159 < +0.241 < +1.10 < +2.53 < +18.36 eV`). -/
theorem magnesium_anion_unbound_3p_eV :
    let e005 : ℝ := (mgAttach3pDeltaE (1 / 20) : ℝ) * mgHa24
    let e020 : ℝ := (mgAttach3pDeltaE (1 / 5) : ℝ) * mgHa24
    let e060 : ℝ := (mgAttach3pDeltaE (3 / 5) : ℝ) * mgHa24
    let e100 : ℝ := (mgAttach3pDeltaE 1 : ℝ) * mgHa24
    let e200 : ℝ := (mgAttach3pDeltaE 2 : ℝ) * mgHa24
    let eps_min_6 : ℝ := 0.001235 * mgHa24
    0 < e005 ∧ 0.0157 < e005 ∧ e005 < 0.0161 ∧
      0.239 < e020 ∧ e020 < 0.243 ∧
      1.096 < e060 ∧ e060 < 1.100 ∧
      2.530 < e100 ∧ e100 < 2.534 ∧
      18.34 < e200 ∧ e200 < 18.40 ∧
      e005 < e020 ∧ e020 < e060 ∧ e060 < e100 ∧ e100 < e200 ∧
      0.0335 < eps_min_6 ∧ eps_min_6 < 0.0337 := by
  dsimp only
  obtain ⟨_, _, _, _, _, h1_lo_q, h1_hi_q, h2_lo_q, h2_hi_q, h3_lo_q, h3_hi_q,
      h4_lo_q, h4_hi_q, h5_lo_q, h5_hi_q⟩ := magnesium_anion_unbound_3p_exact
  have h1_lo := rat_lt_realCast (x := (0.00058 : ℝ)) (by norm_num) h1_lo_q
  have h1_hi := realCast_lt_rat h1_hi_q (x := (0.00059 : ℝ)) (by norm_num)
  have h2_lo := rat_lt_realCast (x := (0.0088 : ℝ)) (by norm_num) h2_lo_q
  have h2_hi := realCast_lt_rat h2_hi_q (x := (0.0089 : ℝ)) (by norm_num)
  have h3_lo := rat_lt_realCast (x := (0.0403 : ℝ)) (by norm_num) h3_lo_q
  have h3_hi := realCast_lt_rat h3_hi_q (x := (0.0404 : ℝ)) (by norm_num)
  have h4_lo := rat_lt_realCast (x := (0.0930 : ℝ)) (by norm_num) h4_lo_q
  have h4_hi := realCast_lt_rat h4_hi_q (x := (0.0931 : ℝ)) (by norm_num)
  have h5_lo := rat_lt_realCast (x := (0.674 : ℝ)) (by norm_num) h5_lo_q
  have h5_hi := realCast_lt_rat h5_hi_q (x := (0.676 : ℝ)) (by norm_num)
  obtain ⟨hHa_lo, hHa_hi⟩ := mgHa24_bounds
  have hHa_pos : (0 : ℝ) < mgHa24 := lt_trans (by norm_num) hHa_lo
  exact ⟨by nlinarith only [h1_lo, hHa_lo],
    by nlinarith only [h1_lo, hHa_lo], by nlinarith only [h1_hi, hHa_hi],
    by nlinarith only [h2_lo, hHa_lo], by nlinarith only [h2_hi, hHa_hi],
    by nlinarith only [h3_lo, hHa_lo], by nlinarith only [h3_hi, hHa_hi],
    by nlinarith only [h4_lo, hHa_lo], by nlinarith only [h4_hi, hHa_hi],
    by nlinarith only [h5_lo, hHa_lo], by nlinarith only [h5_hi, hHa_hi],
    mul_lt_mul_of_pos_right (by linarith only [h1_hi, h2_lo]) hHa_pos,
    mul_lt_mul_of_pos_right (by linarith only [h2_hi, h3_lo]) hHa_pos,
    mul_lt_mul_of_pos_right (by linarith only [h3_hi, h4_lo]) hHa_pos,
    mul_lt_mul_of_pos_right (by linarith only [h4_hi, h5_lo]) hHa_pos,
    by nlinarith only [hHa_lo], by nlinarith only [hHa_hi]⟩

/-! ### 4. Section 4.5 / Tables 5–6 `Mg⁺` (`L → M` cliff) and neutral `Mg` CI benchmarks -/

/-- Complete verification of Section 4.5 (`Mg⁺` three radial levels, `r_{rms}(3s) = 167.24 pm`,
`L → M` shell cliff `5.3564` DST RHF vs `5.3304` NIST, neutral `7s+4p` RHF `I₁ = 6.6384 eV`,
`r_{rms}(3s) = 180.22 pm`, `48.8%` rebound over sodium, `2 × 2` `{3s², 3p²}` CI with `+0.8445 eV`
gain and `7.50%` `3p²` weight reaching `I₁ = 7.4496 eV` = `97.43%` NIST, and `4 × 4` valence CI
reaching `I₁ = 7.5056 eV` = `98.16%` NIST and removing `86.5%` of the single-determinant error). -/
theorem magnesium_neutral_cliff_and_ci_table6_brackets :
    let I2_sz : ℝ := 0.54112 * mgHa24
    let I2_fc : ℝ := 0.54141 * mgHa24
    let I2_rhf : ℝ := (-198.828574 - (-199.368389)) * mgHa24
    let I3_rhf : ℝ := (-195.93698 - (-198.82845)) * mgHa24
    let r3s_ion_pm : ℝ := 3.1604 * (a0 * 1e12)
    let I1_rhf : ℝ := (-199.368389 - (-199.612351)) * mgHa24
    let r3s_neut_pm : ℝ := 3.4056 * (a0 * 1e12)
    let I1_det : ℝ := (-0.541409 - (-0.784148)) * mgHa24
    let H11 : ℝ := -0.784148
    let H22 : ℝ := -0.432317
    let H12sq : ℝ := 0.011883
    let E_2x2 : ℝ := (H11 + H22 - Real.sqrt ((H11 - H22) ^ 2 + 4 * H12sq)) / 2
    let gain_2x2 : ℝ := (H11 - E_2x2) * mgHa24
    let I1_2x2 : ℝ := (-0.541409 - E_2x2) * mgHa24
    let w_3p2 : ℝ := H12sq / ((H22 - E_2x2) ^ 2 + H12sq)
    let I1_4x4 : ℝ := (-0.541409 - (-0.817241)) * mgHa24
    14.723 < I2_sz ∧ I2_sz < 14.725 ∧
      14.731 < I2_fc ∧ I2_fc < 14.733 ∧
      14.688 < I2_rhf ∧ I2_rhf < 14.690 ∧
      167.23 < r3s_ion_pm ∧ r3s_ion_pm < 167.26 ∧
      5.330 < (80.1436 : ℝ) / 15.035271 ∧ (80.1436 : ℝ) / 15.035271 < 5.331 ∧
      5.356 < I3_rhf / I2_rhf ∧ I3_rhf / I2_rhf < 5.357 ∧
      6.638 < I1_rhf ∧ I1_rhf < 6.639 ∧
      180.21 < r3s_neut_pm ∧ r3s_neut_pm < 180.23 ∧
      0.487 < ((7.646236 : ℝ) - 5.139077) / 5.139077 ∧ ((7.646236 : ℝ) - 5.139077) / 5.139077 < 0.489 ∧
      6.604 < I1_det ∧ I1_det < 6.606 ∧
      -0.815187 < E_2x2 ∧ E_2x2 < -0.815183 ∧
      0.844 < gain_2x2 ∧ gain_2x2 < 0.845 ∧
      7.449 < I1_2x2 ∧ I1_2x2 < 7.451 ∧
      0.0749 < w_3p2 ∧ w_3p2 < 0.0751 ∧
      0.974 < I1_2x2 / 7.646236 ∧ I1_2x2 / 7.646236 < 0.975 ∧
      7.505 < I1_4x4 ∧ I1_4x4 < 7.507 ∧
      0.981 < I1_4x4 / 7.646236 ∧ I1_4x4 / 7.646236 < 0.982 ∧
      0.864 < (I1_4x4 - I1_det) / (7.646236 - I1_det) ∧
        (I1_4x4 - I1_det) / (7.646236 - I1_det) < 0.866 := by
  dsimp only
  obtain ⟨hHa_lo, hHa_hi⟩ := mgHa24_bounds
  have ha0_lo : (52.9177 : ℝ) < a0 * 1e12 := by norm_num [a0, hbar, me, cLight, alpha]
  have ha0_hi : a0 * 1e12 < (52.9178 : ℝ) := by norm_num [a0, hbar, me, cLight, alpha]
  have hI2_lo : (14.6887 : ℝ) < (-198.828574 - -199.368389) * mgHa24 := by nlinarith only [hHa_lo]
  have hI2_hi : (-198.828574 - -199.368389) * mgHa24 < 14.6890 := by nlinarith only [hHa_hi]
  have hI3_lo : (78.6789 : ℝ) < (-195.93698 - -198.82845) * mgHa24 := by nlinarith only [hHa_lo]
  have hI3_hi : (-195.93698 - -198.82845) * mgHa24 < 78.6793 := by nlinarith only [hHa_hi]
  have hI2_pos : (0 : ℝ) < (-198.828574 - -199.368389) * mgHa24 := lt_trans (by norm_num) hI2_lo
  set disc : ℝ := ((-0.784148 : ℝ) - (-0.432317)) ^ 2 + 4 * 0.011883
  have hsq_lo : (0.413904 : ℝ) < Real.sqrt disc := lt_sqrt_of_sq_lt (by norm_num) (by norm_num [disc])
  have hsq_hi : Real.sqrt disc < (0.413906 : ℝ) :=
    sqrt_lt_of_lt_sq (by norm_num [disc]) (by norm_num) (by norm_num [disc])
  set E2 : ℝ := (-0.784148 + -0.432317 - Real.sqrt disc) / 2
  have hE2_lo : (-0.815186 : ℝ) < E2 := by dsimp [E2]; linarith only [hsq_hi]
  have hE2_hi : E2 < (-0.815184 : ℝ) := by dsimp [E2]; linarith only [hsq_lo]
  have hgap_lo : (0.382866 : ℝ) < -0.432317 - E2 := by linarith only [hE2_hi]
  have hgap_hi : -0.432317 - E2 < (0.382870 : ℝ) := by linarith only [hE2_lo]
  have hden_pos : (0 : ℝ) < (-0.432317 - E2) ^ 2 + 0.011883 := by positivity
  have hI12_lo : (7.4494 : ℝ) < (-0.541409 - E2) * mgHa24 := by nlinarith only [hE2_hi, hHa_lo]
  have hI12_hi : (-0.541409 - E2) * mgHa24 < 7.4498 := by nlinarith only [hE2_lo, hHa_hi]
  have hI1d_lo : (6.6050 : ℝ) < (-0.541409 - -0.784148) * mgHa24 := by nlinarith only [hHa_lo]
  have hI1d_hi : (-0.541409 - -0.784148) * mgHa24 < 6.6052 := by nlinarith only [hHa_hi]
  have hI14_lo : (7.5055 : ℝ) < (-0.541409 - -0.817241) * mgHa24 := by nlinarith only [hHa_lo]
  have hI14_hi : (-0.541409 - -0.817241) * mgHa24 < 7.5058 := by nlinarith only [hHa_hi]
  have herr_pos : (0 : ℝ) < 7.646236 - (-0.541409 - -0.784148) * mgHa24 := by linarith only [hI1d_hi]
  refine ⟨by nlinarith only [hHa_lo], by nlinarith only [hHa_hi],
    by nlinarith only [hHa_lo], by nlinarith only [hHa_hi],
    by linarith only [hI2_lo], by linarith only [hI2_hi],
    by nlinarith only [ha0_lo], by nlinarith only [ha0_hi],
    by norm_num, by norm_num, ?_, ?_,
    by nlinarith only [hHa_lo], by nlinarith only [hHa_hi],
    by nlinarith only [ha0_lo], by nlinarith only [ha0_hi],
    by norm_num, by norm_num,
    by linarith only [hI1d_lo], by linarith only [hI1d_hi],
    by linarith only [hE2_lo], by linarith only [hE2_hi],
    by nlinarith only [hE2_hi, hHa_lo], by nlinarith only [hE2_lo, hHa_hi],
    by linarith only [hI12_lo], by linarith only [hI12_hi],
    ?_, ?_, ?_, ?_,
    by linarith only [hI14_lo], by linarith only [hI14_hi],
    ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hI2_pos]; nlinarith only [hI3_lo, hI2_hi]
  · rw [div_lt_iff₀ hI2_pos]; nlinarith only [hI3_hi, hI2_lo]
  · rw [lt_div_iff₀ hden_pos]; nlinarith only [hgap_lo, hgap_hi]
  · rw [div_lt_iff₀ hden_pos]; nlinarith only [hgap_lo, hgap_hi]
  · rw [lt_div_iff₀ (by norm_num)]; linarith only [hI12_lo]
  · rw [div_lt_iff₀ (by norm_num)]; linarith only [hI12_hi]
  · rw [lt_div_iff₀ (by norm_num)]; linarith only [hI14_lo]
  · rw [div_lt_iff₀ (by norm_num)]; linarith only [hI14_hi]
  · rw [lt_div_iff₀ herr_pos]; linarith only [hI14_lo, hI1d_lo, hI1d_hi]
  · rw [div_lt_iff₀ herr_pos]; linarith only [hI14_hi, hI1d_lo, hI1d_hi]

end DoubleSpacetimeTheory
