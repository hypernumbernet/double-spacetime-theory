import DoubleSpacetimeTheory.ElectronShell.AluminiumSpectrum
import DoubleSpacetimeTheory.ElectronShell.MagnesiumNeutral

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Aluminium core closure (`Al³⁺`), `L → M` cliff, `Al²⁺ / Al⁺ / Al` (`3 : 2 : 1` Pauli blocking),
# ionization inversion, and bound `Al⁻ ([Ne] 3s² 3p² ³P₀)`

This module extends `DoubleSpacetimeTheory.ElectronShell.AluminiumSpectrum` with exact algebraic,
rational, and real-bracket certifications for Sections 4.4–4.6 and Tables 4–6 of
`papers/atoms/dst-013aluminium.tex`:

1. **Neon-like core closure (`Al⁵⁺ → Al⁴⁺ → Al³⁺`) and universal `3 : 2` pair-correlation law:**
   - Exact closed-shell addition energy `E₆ - E₅ = g + 5 F⁰_{pp} - (2/5) F²_{pp}`;
   - Exact universal `3 : 2` pair-correlation coupling law `W_l(Al³⁺) = (3/2) W_l(Al⁴⁺)` and
     exact rational `W_d` (`ζ_{3d} = 49/10`) growth across `Al⁵⁺ < Al⁴⁺ < Al³⁺`;
   - Exact Table 4 SZ/DZ `Al V (Al⁴⁺)` and `Al IV (Al³⁺)` energies (`I₅(SZ) = 145.939`,
     `I₅(DZ) = 150.800`, `I₄(SZ) = 110.307`, `I₄(DZ) = 116.991 eV`), plus the bound inner-valence
     `Al V` `2s 2p⁶ ²S_{1/2}` hole state (`43.25 eV`, `28.67 nm`, well below `I₅ = 153.83 eV`).
2. **Near-limit `5s+4p` RHF and coupled 5-channel pair CI for `Al⁵⁺ → Al⁴⁺ → Al³⁺`:**
   `I₅^{RHF} = 152.246 eV`, `I₄^{RHF} = 118.532 eV`, pair CI shifts `(-1.258, -2.402, -3.701 eV)`,
   lifting `I₅` to `153.390 eV` (within `-0.28%` of NIST `153.8252 eV`) and `I₄` to `119.831 eV`
   (within `-0.162 eV`, or `-0.14%`, of NIST `119.9924 eV`).
3. **Certified compact rational `alRHF` core (`Al³⁺`), `Al²⁺ / Al⁺ / Al` variational CI, and
   first-principles variational binding of `Al⁻ ([Ne] 3s² 3p² ³P)`:**
   - Exact net asymptotic core charge `13 - (2 + 2 + 6) = +3` for `Al³⁺`;
   - Strict alkali-like ordering in `Al²⁺`: `ε_{3s} < ε_{3p} < ε_{3d} < 0`;
   - Variational `{3s², 3p²} ¹S₀` CI in `Al⁺` (`+1.013 eV`), Pauli-blocked `{3s² 3p, 3p³} ²P°` CI
     in neutral `Al` (`+0.519 eV`), and variational binding of `Al⁻` (`{3s² 3p², 3p⁴} ³P`) strictly
     below neutral `Al` on the exact same `alRHF` core.
4. **Section 4.5–4.6 / Tables 5–6 benchmarks:**
   Exact `3 : 2 : 1` Pauli-blocking ratio across `Al⁺ : Al : Al⁻`, `L → M` cliff (`4.2284` RHF vs
   `4.2180` NIST), Period-3 ionization inversion `I₁(Al) < I₁(Mg)`, `Al⁺` `2×2` and `4×4` CI
   (`I₂ = 18.575 eV`, `98.65%` NIST), Hund's-rule `3p²` multiplet algebra with exact `3 : 2`
   interval ratio, bound excited `Al⁻ ¹D₂`, `8s+8p` RHF binding (`EA_RHF = +0.0189 eV > 0`), and
   split-shell `3×3` CI secular equation (`E_{3×3} = -1.889425 Ha`, `EA = +0.4061 eV`, `93.8%` of
   `0.43283 eV`).
-/

open Real

namespace DoubleSpacetimeTheory

/-! ### 1. Core closure, universal `3 : 2` pair law, and Table 4 `Al V` / `Al IV` -/

/-- Exact shell-closure addition step `E₆ - E₅ = g + 5 F⁰_{pp} - (2/5) F²_{pp}` for closing the
neon-like `2p⁶` core in `Al³⁺`. -/
abbrev aluminium_shell_closure_identities := @neon_shell_closure_identities

/-- Universal `3 : 2` pair-correlation coupling law across `Al⁵⁺ (2p⁴)`, `Al⁴⁺ (2p⁵)`, and
closed-core `Al³⁺ (2p⁶)` in all four virtual angular channels `s', p', d, f`. -/
abbrev aluminium_universal_three_halves_pair_law := @fluorine_universal_three_halves_pair_law

-- Exact Table 4 5-decimal SZ and DZ orbitals for Al V (Al4+) and Al IV (Al3+)
def alTab4_2sV_SZ : RadPoly := alOrb2sOrth (517831 / 100000)
def alTab4_2pV_SZ : RadPoly := [(1, 1, 460792 / 100000)]
def alTab4_2sV_DZ : RadPoly := alOrb2sOrth (518387 / 100000)
def alTab4_2pV_DZ : RadPoly := [(1, 1, 388446 / 100000), (149157 / 100000, 1, 737388 / 100000)]

def alTab4_2sIV_SZ : RadPoly := alOrb2sOrth (506221 / 100000)
def alTab4_2pIV_SZ : RadPoly := [(1, 1, 441841 / 100000)]
def alTab4_2sIV_DZ : RadPoly := alOrb2sOrth (507178 / 100000)
def alTab4_2pIV_DZ : RadPoly := [(1, 1, 357819 / 100000), (198636 / 100000, 1, 706252 / 100000)]

/-- Exact rational `2s 2p⁶ ²S_{1/2}` inner-valence excitation energy on the `Al⁴⁺` DZ orbitals. -/
def alV_2s2p6_dE_DZ : ℚ :=
  alValEffH alTab4_2pV_DZ 1 - alValEffH alTab4_2sV_DZ 0 -
    radJ alTab4_2sV_DZ alTab4_2sV_DZ - 4 * radJ alTab4_2sV_DZ alTab4_2pV_DZ +
    (2 / 3 : ℚ) * radGk alTab4_2sV_DZ alTab4_2pV_DZ 1 +
    5 * radJ alTab4_2pV_DZ alTab4_2pV_DZ - (2 / 5 : ℚ) * radFk alTab4_2pV_DZ 2

/-- Exact `2p² → 3d²` squared pair-coupling sums (`ζ_{3d} = 49/10`) on the Table 4 DZ orbitals of
`Al⁵⁺ (2p⁴)`, `Al⁴⁺ (2p⁵)`, and `Al³⁺ (2p⁶)`. -/
def alDZ_Wd_5p : ℚ :=
  let R3d : RadPoly := [(1, 2, 49 / 10)]
  let g1 := radGk alTab4_2pVI_DZ R3d 1
  let g3 := radGk alTab4_2pVI_DZ R3d 3
  (47 / 45 : ℚ) * g1 ^ 2 - (18 / 35 : ℚ) * g1 * g3 + (324 / 1715 : ℚ) * g3 ^ 2

def alDZ_Wd_4p : ℚ :=
  let R3d : RadPoly := [(1, 2, 49 / 10)]
  let g1 := radGk alTab4_2pV_DZ R3d 1
  let g3 := radGk alTab4_2pV_DZ R3d 3
  (76 / 45 : ℚ) * g1 ^ 2 - (24 / 35 : ℚ) * g1 * g3 + (522 / 1715 : ℚ) * g3 ^ 2

def alDZ_Wd_3p : ℚ :=
  let R3d : RadPoly := [(1, 2, 49 / 10)]
  let g1 := radGk alTab4_2pIV_DZ R3d 1
  let g3 := radGk alTab4_2pIV_DZ R3d 3
  (38 / 15 : ℚ) * g1 ^ 2 - (36 / 35 : ℚ) * g1 * g3 + (783 / 1715 : ℚ) * g3 ^ 2

theorem aluminium_table4_alv_aliv_and_Wd_exact :
    (-234.963694 : ℚ) < alShell2pnTerm 5 (-4 / 5) alTab4_2sV_SZ alTab4_2pV_SZ ∧
      alShell2pnTerm 5 (-4 / 5) alTab4_2sV_SZ alTab4_2pV_SZ < -234.963689 ∧
    (-235.369118 : ℚ) < alShell2pnTerm 5 (-4 / 5) alTab4_2sV_DZ alTab4_2pV_DZ ∧
      alShell2pnTerm 5 (-4 / 5) alTab4_2sV_DZ alTab4_2pV_DZ < -235.369113 ∧
    (-239.017467 : ℚ) < alShell2pnTerm 6 (-6 / 5) alTab4_2sIV_SZ alTab4_2pIV_SZ ∧
      alShell2pnTerm 6 (-6 / 5) alTab4_2sIV_SZ alTab4_2pIV_SZ < -239.017462 ∧
    (-239.668535 : ℚ) < alShell2pnTerm 6 (-6 / 5) alTab4_2sIV_DZ alTab4_2pIV_DZ ∧
      alShell2pnTerm 6 (-6 / 5) alTab4_2sIV_DZ alTab4_2pIV_DZ < -239.668530 ∧
    (1.5892 : ℚ) < alV_2s2p6_dE_DZ ∧ alV_2s2p6_dE_DZ < 1.5894 ∧
    (0.35637 : ℚ) < fRadExpR2 alTab4_2pVI_DZ ∧ fRadExpR2 alTab4_2pVI_DZ < 0.35639 ∧
    (0.39817 : ℚ) < fRadExpR2 alTab4_2pV_DZ ∧ fRadExpR2 alTab4_2pV_DZ < 0.39819 ∧
    (0.44711 : ℚ) < fRadExpR2 alTab4_2pIV_DZ ∧ fRadExpR2 alTab4_2pIV_DZ < 0.44713 ∧
    (0.5712 : ℚ) < alDZ_Wd_5p ∧ alDZ_Wd_5p < 0.5715 ∧
    (0.9940 : ℚ) < alDZ_Wd_4p ∧ alDZ_Wd_4p < 0.9943 ∧
    (1.4853 : ℚ) < alDZ_Wd_3p ∧ alDZ_Wd_3p < 1.4856 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- Table 5 `I₅` and `I₄` (SZ and DZ), bound inner-valence `Al V` `2s 2p⁶ ²S_{1/2}`
(`43.25 eV`, `28.67 nm`, strictly below `I₅ = 153.83 eV`), and monotonic DZ `2p` rms radial
expansion across `Al⁵⁺ < Al⁴⁺ < Al³⁺` (`31.59 < 33.39 < 35.38 pm`). -/
theorem aluminium_table5_closure_and_2s2p6_brackets :
    let E_VI_sz : ℝ := (alShell2pnTerm 4 (-3 / 5) alTab4_2sVI_SZ alTab4_2pVI_SZ : ℝ)
    let E_VI_dz : ℝ := (alShell2pnTerm 4 (-3 / 5) alTab4_2sVI_DZ alTab4_2pVI_DZ : ℝ)
    let E_V_sz : ℝ := (alShell2pnTerm 5 (-4 / 5) alTab4_2sV_SZ alTab4_2pV_SZ : ℝ)
    let E_V_dz : ℝ := (alShell2pnTerm 5 (-4 / 5) alTab4_2sV_DZ alTab4_2pV_DZ : ℝ)
    let E_IV_sz : ℝ := (alShell2pnTerm 6 (-6 / 5) alTab4_2sIV_SZ alTab4_2pIV_SZ : ℝ)
    let E_IV_dz : ℝ := (alShell2pnTerm 6 (-6 / 5) alTab4_2sIV_DZ alTab4_2pIV_DZ : ℝ)
    let dE_hole : ℝ := (alV_2s2p6_dE_DZ : ℝ) * alHa27
    let lam_hole : ℝ := hcNm / dE_hole
    let lam_hole_54 : ℝ := hcNm / 46.35
    let r_2p_VI : ℝ := Real.sqrt (fRadExpR2 alTab4_2pVI_DZ : ℝ) * (a0 * 1e12)
    let r_2p_V : ℝ := Real.sqrt (fRadExpR2 alTab4_2pV_DZ : ℝ) * (a0 * 1e12)
    let r_2p_IV : ℝ := Real.sqrt (fRadExpR2 alTab4_2pIV_DZ : ℝ) * (a0 * 1e12)
    145.938 < (E_VI_sz - E_V_sz) * alHa27 ∧ (E_VI_sz - E_V_sz) * alHa27 < 145.940 ∧
      150.799 < (E_VI_dz - E_V_dz) * alHa27 ∧ (E_VI_dz - E_V_dz) * alHa27 < 150.802 ∧
      110.305 < (E_V_sz - E_IV_sz) * alHa27 ∧ (E_V_sz - E_IV_sz) * alHa27 < 110.308 ∧
      116.990 < (E_V_dz - E_IV_dz) * alHa27 ∧ (E_V_dz - E_IV_dz) * alHa27 < 116.992 ∧
      43.24 < dE_hole ∧ dE_hole < 43.25 ∧
      dE_hole < 153.83 ∧
      28.66 < lam_hole ∧ lam_hole < 28.68 ∧
      26.74 < lam_hole_54 ∧ lam_hole_54 < 26.76 ∧
      31.58 < r_2p_VI ∧ r_2p_VI < 31.60 ∧
      33.38 < r_2p_V ∧ r_2p_V < 33.40 ∧
      35.37 < r_2p_IV ∧ r_2p_IV < 35.40 := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h6s_lo_q, h6s_hi_q, h6d_lo_q, h6d_hi_q, _⟩ :=
    aluminium_table4_cations_and_alvi_exact
  obtain ⟨h5s_lo_q, h5s_hi_q, h5d_lo_q, h5d_hi_q, h4s_lo_q, h4s_hi_q, h4d_lo_q, h4d_hi_q,
      hh_lo_q, hh_hi_q, hr6_lo_q, hr6_hi_q, hr5_lo_q, hr5_hi_q, hr4_lo_q, hr4_hi_q, _⟩ :=
    aluminium_table4_alv_aliv_and_Wd_exact
  have h6s_lo := rat_lt_realCast (x := (-229.600419 : ℝ)) (by norm_num) h6s_lo_q
  have h6s_hi := realCast_lt_rat h6s_hi_q (x := (-229.600415 : ℝ)) (by norm_num)
  have h6d_lo := rat_lt_realCast (x := (-229.827195 : ℝ)) (by norm_num) h6d_lo_q
  have h6d_hi := realCast_lt_rat h6d_hi_q (x := (-229.827191 : ℝ)) (by norm_num)
  have h5s_lo := rat_lt_realCast (x := (-234.963694 : ℝ)) (by norm_num) h5s_lo_q
  have h5s_hi := realCast_lt_rat h5s_hi_q (x := (-234.963689 : ℝ)) (by norm_num)
  have h5d_lo := rat_lt_realCast (x := (-235.369118 : ℝ)) (by norm_num) h5d_lo_q
  have h5d_hi := realCast_lt_rat h5d_hi_q (x := (-235.369113 : ℝ)) (by norm_num)
  have h4s_lo := rat_lt_realCast (x := (-239.017467 : ℝ)) (by norm_num) h4s_lo_q
  have h4s_hi := realCast_lt_rat h4s_hi_q (x := (-239.017462 : ℝ)) (by norm_num)
  have h4d_lo := rat_lt_realCast (x := (-239.668535 : ℝ)) (by norm_num) h4d_lo_q
  have h4d_hi := realCast_lt_rat h4d_hi_q (x := (-239.668530 : ℝ)) (by norm_num)
  have hh_lo := rat_lt_realCast (x := (1.5892 : ℝ)) (by norm_num) hh_lo_q
  have hh_hi := realCast_lt_rat hh_hi_q (x := (1.5894 : ℝ)) (by norm_num)
  have hr6_lo := rat_lt_realCast (x := (0.35637 : ℝ)) (by norm_num) hr6_lo_q
  have hr6_hi := realCast_lt_rat hr6_hi_q (x := (0.35639 : ℝ)) (by norm_num)
  have hr5_lo := rat_lt_realCast (x := (0.39817 : ℝ)) (by norm_num) hr5_lo_q
  have hr5_hi := realCast_lt_rat hr5_hi_q (x := (0.39819 : ℝ)) (by norm_num)
  have hr4_lo := rat_lt_realCast (x := (0.44711 : ℝ)) (by norm_num) hr4_lo_q
  have hr4_hi := realCast_lt_rat hr4_hi_q (x := (0.44713 : ℝ)) (by norm_num)
  obtain ⟨hHa_lo, hHa_hi⟩ := alHa27_bounds
  have hdEh_lo : (43.243 : ℝ) < (alV_2s2p6_dE_DZ : ℝ) * alHa27 := by nlinarith only [hh_lo, hHa_lo]
  have hdEh_hi : (alV_2s2p6_dE_DZ : ℝ) * alHa27 < (43.250 : ℝ) := by nlinarith only [hh_hi, hHa_hi]
  have hdEh_pos : (0 : ℝ) < (alV_2s2p6_dE_DZ : ℝ) * alHa27 := lt_trans (by norm_num) hdEh_lo
  have hhc_lo : (1239.8419 : ℝ) < hcNm := by norm_num [hcNm, hPlanck, cLight, eCharge]
  have hhc_hi : hcNm < (1239.8420 : ℝ) := by norm_num [hcNm, hPlanck, cLight, eCharge]
  have ha0_lo : (52.9177 : ℝ) < a0 * 1e12 := by norm_num [a0, hbar, me, cLight, alpha]
  have ha0_hi : a0 * 1e12 < (52.9178 : ℝ) := by norm_num [a0, hbar, me, cLight, alpha]
  have hsq6_lo : (0.59696 : ℝ) < Real.sqrt (fRadExpR2 alTab4_2pVI_DZ : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith only [hr6_lo]
  have hsq6_hi : Real.sqrt (fRadExpR2 alTab4_2pVI_DZ : ℝ) < (0.59699 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith only [hr6_hi]
  have hsq5_lo : (0.63100 : ℝ) < Real.sqrt (fRadExpR2 alTab4_2pV_DZ : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith only [hr5_lo]
  have hsq5_hi : Real.sqrt (fRadExpR2 alTab4_2pV_DZ : ℝ) < (0.63103 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith only [hr5_hi]
  have hsq4_lo : (0.66866 : ℝ) < Real.sqrt (fRadExpR2 alTab4_2pIV_DZ : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith only [hr4_lo]
  have hsq4_hi : Real.sqrt (fRadExpR2 alTab4_2pIV_DZ : ℝ) < (0.66868 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith only [hr4_hi]
  refine ⟨by nlinarith only [h6s_lo, h5s_hi, hHa_lo], by nlinarith only [h6s_hi, h5s_lo, hHa_hi],
    by nlinarith only [h6d_lo, h5d_hi, hHa_lo], by nlinarith only [h6d_hi, h5d_lo, hHa_hi],
    by nlinarith only [h5s_lo, h4s_hi, hHa_lo], by nlinarith only [h5s_hi, h4s_lo, hHa_hi],
    by nlinarith only [h5d_lo, h4d_hi, hHa_lo], by nlinarith only [h5d_hi, h4d_lo, hHa_hi],
    by linarith only [hdEh_lo], by linarith only [hdEh_hi], by linarith only [hdEh_hi],
    ?_, ?_, ?_, ?_,
    by nlinarith only [hsq6_lo, ha0_lo], by nlinarith only [hsq6_hi, ha0_hi],
    by nlinarith only [hsq5_lo, ha0_lo], by nlinarith only [hsq5_hi, ha0_hi],
    by nlinarith only [hsq4_lo, ha0_lo], by nlinarith only [hsq4_hi, ha0_hi]⟩
  · rw [lt_div_iff₀ hdEh_pos]; nlinarith only [hhc_lo, hdEh_hi]
  · rw [div_lt_iff₀ hdEh_pos]; nlinarith only [hhc_hi, hdEh_lo]
  · rw [lt_div_iff₀ (by norm_num)]; linarith only [hhc_lo]
  · rw [div_lt_iff₀ (by norm_num)]; linarith only [hhc_hi]

/-! ### 2. Near-limit `5s+4p` RHF and coupled 5-channel pair CI for `Al⁵⁺ → Al⁴⁺ → Al³⁺` -/

/-- Verification of Section 4.4 / Tables 5–6 near-limit `5s+4p` RHF (`I₅ = 152.246 eV`,
`I₄ = 118.532 eV`) and coupled 5-channel pair CI (`-1.258, -2.402, -3.701 eV` correlation gains,
`I₅ = 153.390 eV` within `-0.29%` of NIST `153.8252 eV`, `I₄ = 119.831 eV` within `-0.162 eV`,
or `-0.14%`, of NIST `119.9924 eV`). -/
theorem aluminium_table6_rhf_and_pair_ci_brackets :
    let I5_54 : ℝ := (-230.04662 - (-235.64168)) * alHa27
    let I4_54 : ℝ := (-235.64168 - (-239.99773)) * alHa27
    let c_5p : ℝ := (-230.09287 - (-230.04662)) * alHa27
    let c_4p : ℝ := (-235.72996 - (-235.64168)) * alHa27
    let c_3p : ℝ := (-240.13375 - (-239.99773)) * alHa27
    let I5_ci : ℝ := (-230.09287 - (-235.72996)) * alHa27
    let I4_ci : ℝ := (-235.72996 - (-240.13375)) * alHa27
    152.245 < I5_54 ∧ I5_54 < 152.248 ∧
      118.531 < I4_54 ∧ I4_54 < 118.533 ∧
      -1.260 < c_5p ∧ c_5p < -1.257 ∧
      -2.404 < c_4p ∧ c_4p < -2.401 ∧
      -3.703 < c_3p ∧ c_3p < -3.700 ∧
      153.389 < I5_ci ∧ I5_ci < 153.392 ∧
      |I5_ci - 153.8252| / 153.8252 < 0.0029 ∧
      119.830 < I4_ci ∧ I4_ci < 119.832 ∧
      -0.163 < I4_ci - 119.9924 ∧ I4_ci - 119.9924 < -0.160 ∧
      |I4_ci - 119.9924| / 119.9924 < 0.0014 := by
  dsimp only
  obtain ⟨hHa_lo, hHa_hi⟩ := alHa27_bounds
  have hI5ci_lo : (153.389 : ℝ) < (-230.09287 - -235.72996) * alHa27 := by nlinarith only [hHa_lo]
  have hI5ci_hi : (-230.09287 - -235.72996) * alHa27 < 153.392 := by nlinarith only [hHa_hi]
  have hI4ci_lo : (119.830 : ℝ) < (-235.72996 - -240.13375) * alHa27 := by nlinarith only [hHa_lo]
  have hI4ci_hi : (-235.72996 - -240.13375) * alHa27 < 119.832 := by nlinarith only [hHa_hi]
  refine ⟨by nlinarith only [hHa_lo], by nlinarith only [hHa_hi],
    by nlinarith only [hHa_lo], by nlinarith only [hHa_hi],
    by nlinarith only [hHa_hi], by nlinarith only [hHa_lo],
    by nlinarith only [hHa_hi], by nlinarith only [hHa_lo],
    by nlinarith only [hHa_hi], by nlinarith only [hHa_lo],
    hI5ci_lo, hI5ci_hi, ?_,
    by linarith only [hI4ci_lo], by linarith only [hI4ci_hi],
    by linarith only [hI4ci_lo], by linarith only [hI4ci_hi], ?_⟩
  · rw [div_lt_iff₀ (by norm_num), abs_lt]; constructor <;> linarith
  · rw [div_lt_iff₀ (by norm_num), abs_lt]; constructor <;> linarith

/-! ### 3. Certified compact rational `alRHF` core (`Al³⁺`), `Al²⁺ / Al⁺ / Al` CI, and bound `Al⁻` -/

/-- Certified compact rational RHF orbitals for the closed-shell `Al³⁺ (1s² 2s² 2p⁶)` core
(`E_core = -239.7981 Ha`, `∑ ⟨r²⟩ = 3.5725 a₀²`, `σ_d = 774.1 ppm`). -/
def alRHF1s : RadPoly := [(1, 0, 63 / 5)]
def alRHF2s : RadPoly := neOrthAgainst1s (63 / 5) [(1, 1, 22 / 5)]
def alRHF2p : RadPoly := [(1, 1, 16 / 5), (16 / 5, 1, 11 / 2), (8 / 5, 1, 10)]

/-- Gram–Schmidt orthogonalization of a `3s` envelope `r² e^{-ζ r}` against `alRHF1s, alRHF2s`. -/
def alOrth3s (z3s : ℚ) : RadPoly :=
  let base : RadPoly := [(1, 2, z3s)]
  let c1 : ℚ := -radOverlap alRHF1s base / radOverlap alRHF1s alRHF1s
  let c2 : ℚ := -radOverlap alRHF2s base / radOverlap alRHF2s alRHF2s
  (alRHF1s.map fun (c, n, a) => (c1 * c, n, a)) ++
    (alRHF2s.map fun (c, n, a) => (c2 * c, n, a)) ++ base

/-- Gram–Schmidt orthogonalization of a `3p` envelope `r² e^{-ζ r}` against `alRHF2p`. -/
def alOrth3p (z3p : ℚ) : RadPoly :=
  let base : RadPoly := [(1, 2, z3p)]
  let c2p : ℚ := -radOverlap alRHF2p base / radOverlap alRHF2p alRHF2p
  (alRHF2p.map fun (c, n, a) => (c2p * c, n, a)) ++ base

/-- Gram–Schmidt orthogonalization of a two-exponent DZ `3p` envelope against `alRHF2p`. -/
def alOrth3pDZ (z1 w z2 : ℚ) : RadPoly :=
  let base : RadPoly := [(1, 2, z1), (w, 2, z2)]
  let c2p : ℚ := -radOverlap alRHF2p base / radOverlap alRHF2p alRHF2p
  (alRHF2p.map fun (c, n, a) => (c2p * c, n, a)) ++ base

/-- Exact frozen-core `s`-wave valence energy on the certified `alRHF` core (`Z = 13`). -/
def alValS (Rs : RadPoly) : ℚ :=
  zOneElecH 13 Rs 0 +
    2 * radJ alRHF1s Rs - radK alRHF1s Rs 0 +
    2 * radJ alRHF2s Rs - radK alRHF2s Rs 0 +
    6 * radJ alRHF2p Rs - radGk alRHF2p Rs 1

/-- Exact frozen-core `p`-wave valence energy on the certified `alRHF` core (`Z = 13`). -/
def alValP (Rp : RadPoly) : ℚ :=
  zOneElecH 13 Rp 1 +
    2 * radJ alRHF1s Rp - radK alRHF1s Rp 1 +
    2 * radJ alRHF2s Rp - radK alRHF2s Rp 1 +
    6 * radJ alRHF2p Rp - radGk alRHF2p Rp 0 - (2 / 5 : ℚ) * radGk alRHF2p Rp 2

/-- Exact frozen-core `d`-wave valence energy on the certified `alRHF` core (`Z = 13`). -/
def alValD (Rd : RadPoly) : ℚ :=
  zOneElecH 13 Rd 2 +
    2 * radJ alRHF1s Rd - radK alRHF1s Rd 2 +
    2 * radJ alRHF2s Rd - radK alRHF2s Rd 2 +
    6 * radJ alRHF2p Rd - (2 / 5 : ℚ) * radGk alRHF2p Rd 1 - (9 / 35 : ℚ) * radGk alRHF2p Rd 3

/-- Exact `Al³⁺` core energy on `alRHF`. -/
def alRHF_coreE : ℚ :=
  2 * zOneElecH 13 alRHF1s 0 + radJ alRHF1s alRHF1s +
  2 * (zOneElecH 13 alRHF2s 0 + 2 * radJ alRHF1s alRHF2s - radK alRHF1s alRHF2s 0) +
    radJ alRHF2s alRHF2s +
  6 * (zOneElecH 13 alRHF2p 1 + 2 * radJ alRHF1s alRHF2p - radK alRHF1s alRHF2p 1 +
       2 * radJ alRHF2s alRHF2p - radK alRHF2s alRHF2p 1) +
    15 * radJ alRHF2p alRHF2p - (6 / 5 : ℚ) * radFk alRHF2p 2

def alIon3s : RadPoly := alOrth3s (8 / 5)
def alIon3p : RadPoly := alOrth3p (27 / 20)
def alIon3d : RadPoly := [(1, 2, 21 / 20)]

def alPlus3s : RadPoly := alOrth3s (3 / 2)
def alPlus3p : RadPoly := alOrth3p (7 / 5)

def alNeut3s : RadPoly := alOrth3s (7 / 5)
def alNeut3p : RadPoly := alOrth3p (11 / 10)
def alNeut3pDZ : RadPoly := alOrth3pDZ (4 / 5) 10 (8 / 5)

def alAn3pDZ : RadPoly := alOrth3pDZ (1 / 2) 25 (13 / 10)

def alPlusH11 : ℚ := 2 * alValS alPlus3s + radJ alPlus3s alPlus3s
def alPlusH22 : ℚ :=
  2 * alValP alPlus3p + radFk alPlus3p 0 + (2 / 5 : ℚ) * radFk alPlus3p 2
def alPlusH12Sq : ℚ := (1 / 3 : ℚ) * (radGk alPlus3s alPlus3p 1) ^ 2

def alNeutH11 : ℚ :=
  2 * alValS alNeut3s + radJ alNeut3s alNeut3s + alValP alNeut3p +
    2 * radJ alNeut3s alNeut3p - radK alNeut3s alNeut3p 1
def alNeutH22 : ℚ := 3 * alValP alNeut3p + 3 * radFk alNeut3p 0
def alNeutH12Sq : ℚ := (2 / 9 : ℚ) * (radGk alNeut3s alNeut3p 1) ^ 2

def alAnH11 : ℚ :=
  2 * alValS alNeut3s + radJ alNeut3s alNeut3s + 2 * alValP alAn3pDZ +
    4 * radJ alNeut3s alAn3pDZ - 2 * radK alNeut3s alAn3pDZ 1 +
    radFk alAn3pDZ 0 - (1 / 5 : ℚ) * radFk alAn3pDZ 2
def alAnH22 : ℚ :=
  4 * alValP alAn3pDZ + 6 * radFk alAn3pDZ 0 - (3 / 5 : ℚ) * radFk alAn3pDZ 2
def alAnH12Sq : ℚ := (1 / 9 : ℚ) * (radGk alNeut3s alAn3pDZ 1) ^ 2

private theorem aluminium_alRHF_core_and_ion_exact :
    ((13 : ℤ) - (2 + 2 + 6) = 3) ∧
    radOverlap alRHF1s alRHF2s = 0 ∧
    (-239.7982 : ℚ) < alRHF_coreE ∧ alRHF_coreE < -239.7981 ∧
    radOverlap alRHF1s alIon3s = 0 ∧
    radOverlap alRHF2s alIon3s = 0 ∧
    radOverlap alRHF2p alIon3p = 0 ∧
    (-1.0270 : ℚ) < alValS alIon3s ∧ alValS alIon3s < -1.0269 ∧
    (-0.7870 : ℚ) < alValP alIon3p ∧ alValP alIon3p < -0.7869 ∧
    (-0.5096 : ℚ) < alValD alIon3d ∧ alValD alIon3d < -0.5094 := by
  refine ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private theorem aluminium_alRHF_plus_and_neutral_exact :
    radOverlap alRHF1s alPlus3s = 0 ∧
    radOverlap alRHF2s alPlus3s = 0 ∧
    radOverlap alRHF2p alPlus3p = 0 ∧
    radOverlap alRHF1s alNeut3s = 0 ∧
    radOverlap alRHF2s alNeut3s = 0 ∧
    radOverlap alRHF2p alNeut3p = 0 ∧
    radOverlap alRHF2p alNeut3pDZ = 0 ∧
    (-1.6701 : ℚ) < alPlusH11 ∧ alPlusH11 < -1.6700 ∧
    (-1.1462 : ℚ) < alPlusH22 ∧ alPlusH22 < -1.1460 ∧
    (0.02088 : ℚ) < alPlusH12Sq ∧ alPlusH12Sq < 0.02091 ∧
    (-1.8652 : ℚ) < alNeutH11 ∧ alNeutH11 < -1.8651 ∧
    (-1.4157 : ℚ) < alNeutH22 ∧ alNeutH22 < -1.4155 ∧
    (0.00892 : ℚ) < alNeutH12Sq ∧ alNeutH12Sq < 0.00895 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem aluminium_alRHF_anion_orth :
    radOverlap alRHF2p alAn3pDZ = 0 := by decide +kernel

private theorem aluminium_alRHF_anion_h11 :
    (-1.8629 : ℚ) < alAnH11 ∧ alAnH11 < -1.8628 := by
  exact ⟨by decide +kernel, by decide +kernel⟩

private theorem aluminium_alRHF_anion_h22 :
    (-1.4456 : ℚ) < alAnH22 ∧ alAnH22 < -1.4454 := by
  exact ⟨by decide +kernel, by decide +kernel⟩

private theorem aluminium_alRHF_anion_h12 :
    (0.00192 : ℚ) < alAnH12Sq ∧ alAnH12Sq < 0.00194 := by
  exact ⟨by decide +kernel, by decide +kernel⟩

private theorem aluminium_alRHF_anion_exact :
    radOverlap alRHF2p alAn3pDZ = 0 ∧
    (-1.8629 : ℚ) < alAnH11 ∧ alAnH11 < -1.8628 ∧
    (-1.4456 : ℚ) < alAnH22 ∧ alAnH22 < -1.4454 ∧
    (0.00192 : ℚ) < alAnH12Sq ∧ alAnH12Sq < 0.00194 :=
  ⟨aluminium_alRHF_anion_orth, aluminium_alRHF_anion_h11.1, aluminium_alRHF_anion_h11.2,
    aluminium_alRHF_anion_h22.1, aluminium_alRHF_anion_h22.2,
    aluminium_alRHF_anion_h12.1, aluminium_alRHF_anion_h12.2⟩

/-- **Exact rational variational witness on `alRHF` across `Al³⁺ → Al²⁺ → Al⁺ → Al → Al⁻`:**
- Strict alkali-like ordering in `Al²⁺`: `ε_{3s} < ε_{3p} < ε_{3d} < 0` (`I₃ ≈ 27.94 eV`);
- `{3s², 3p²} ¹S₀` CI in `Al⁺` adds `+1.013 eV` (`-1.6701 → -1.7073 Ha`, `I₂ ≈ 18.51 eV`);
- Pauli-blocked `{3s² 3p, 3p³} ²P°` CI in neutral `Al` adds `+0.519 eV` (nearly half of `Al⁺`);
- `{3s² 3p², 3p⁴} ³P` CI binds `Al⁻` (`E_CI < -1.8673 Ha`) strictly below neutral `Al`
  (`-1.8652 Ha`) by `+0.060 eV > 0` on the exact same `alRHF` core! -/
theorem aluminium_alRHF_variational_sequence_and_anion_binding :
    let E_ion : ℝ := (alValS alIon3s : ℝ)
    let E_plus_ci : ℝ :=
      ((alPlusH11 : ℝ) + (alPlusH22 : ℝ) -
        Real.sqrt (((alPlusH11 : ℝ) - (alPlusH22 : ℝ)) ^ 2 + 4 * (alPlusH12Sq : ℝ))) / 2
    let E_neut_ci : ℝ :=
      ((alNeutH11 : ℝ) + (alNeutH22 : ℝ) -
        Real.sqrt (((alNeutH11 : ℝ) - (alNeutH22 : ℝ)) ^ 2 + 4 * (alNeutH12Sq : ℝ))) / 2
    let E_an_ci : ℝ :=
      ((alAnH11 : ℝ) + (alAnH22 : ℝ) -
        Real.sqrt (((alAnH11 : ℝ) - (alAnH22 : ℝ)) ^ 2 + 4 * (alAnH12Sq : ℝ))) / 2
    let I3_alRHF : ℝ := -E_ion * alHa27
    let gain_plus : ℝ := ((alPlusH11 : ℝ) - E_plus_ci) * alHa27
    let I2_ci : ℝ := (E_ion - E_plus_ci) * alHa27
    let gain_neut : ℝ := ((alNeutH11 : ℝ) - E_neut_ci) * alHa27
    let EA_alRHF : ℝ := ((alNeutH11 : ℝ) - E_an_ci) * alHa27
    (alValS alIon3s : ℝ) < (alValP alIon3p : ℝ) ∧
      (alValP alIon3p : ℝ) < (alValD alIon3d : ℝ) ∧
      (alValD alIon3d : ℝ) < 0 ∧
      27.94 < I3_alRHF ∧ I3_alRHF < 27.95 ∧
      -1.7075 < E_plus_ci ∧ E_plus_ci < -1.7071 ∧
      1.008 < gain_plus ∧ gain_plus < 1.020 ∧
      18.50 < I2_ci ∧ I2_ci < 18.52 ∧
      -1.8845 < E_neut_ci ∧ E_neut_ci < -1.8840 ∧
      0.512 < gain_neut ∧ gain_neut < 0.525 ∧
      gain_neut < gain_plus ∧
      E_an_ci < (alNeutH11 : ℝ) ∧
      0.052 < EA_alRHF ∧ EA_alRHF < 0.070 := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, hs_lo_q, hs_hi_q, hp_lo_q, hp_hi_q, hd_lo_q, hd_hi_q⟩ :=
    aluminium_alRHF_core_and_ion_exact
  obtain ⟨_, _, _, _, _, _, _, hp11_lo_q, hp11_hi_q, hp22_lo_q, hp22_hi_q, hp12_lo_q, hp12_hi_q,
      hn11_lo_q, hn11_hi_q, hn22_lo_q, hn22_hi_q, hn12_lo_q, hn12_hi_q⟩ :=
    aluminium_alRHF_plus_and_neutral_exact
  obtain ⟨_, ha11_lo_q, ha11_hi_q, ha22_lo_q, ha22_hi_q, ha12_lo_q, ha12_hi_q⟩ :=
    aluminium_alRHF_anion_exact
  have hs_lo := rat_lt_realCast (x := (-1.0270 : ℝ)) (by norm_num) hs_lo_q
  have hs_hi := realCast_lt_rat hs_hi_q (x := (-1.0269 : ℝ)) (by norm_num)
  have hp_lo := rat_lt_realCast (x := (-0.7870 : ℝ)) (by norm_num) hp_lo_q
  have hp_hi := realCast_lt_rat hp_hi_q (x := (-0.7869 : ℝ)) (by norm_num)
  have hd_lo := rat_lt_realCast (x := (-0.5096 : ℝ)) (by norm_num) hd_lo_q
  have hd_hi := realCast_lt_rat hd_hi_q (x := (-0.5094 : ℝ)) (by norm_num)
  have hp11_lo := rat_lt_realCast (x := (-1.6701 : ℝ)) (by norm_num) hp11_lo_q
  have hp11_hi := realCast_lt_rat hp11_hi_q (x := (-1.6700 : ℝ)) (by norm_num)
  have hp22_lo := rat_lt_realCast (x := (-1.1462 : ℝ)) (by norm_num) hp22_lo_q
  have hp22_hi := realCast_lt_rat hp22_hi_q (x := (-1.1460 : ℝ)) (by norm_num)
  have hp12_lo := rat_lt_realCast (x := (0.02088 : ℝ)) (by norm_num) hp12_lo_q
  have hp12_hi := realCast_lt_rat hp12_hi_q (x := (0.02091 : ℝ)) (by norm_num)
  have hn11_lo := rat_lt_realCast (x := (-1.8652 : ℝ)) (by norm_num) hn11_lo_q
  have hn11_hi := realCast_lt_rat hn11_hi_q (x := (-1.8651 : ℝ)) (by norm_num)
  have hn22_lo := rat_lt_realCast (x := (-1.4157 : ℝ)) (by norm_num) hn22_lo_q
  have hn22_hi := realCast_lt_rat hn22_hi_q (x := (-1.4155 : ℝ)) (by norm_num)
  have hn12_lo := rat_lt_realCast (x := (0.00892 : ℝ)) (by norm_num) hn12_lo_q
  have hn12_hi := realCast_lt_rat hn12_hi_q (x := (0.00895 : ℝ)) (by norm_num)
  have ha11_lo := rat_lt_realCast (x := (-1.8629 : ℝ)) (by norm_num) ha11_lo_q
  have ha11_hi := realCast_lt_rat ha11_hi_q (x := (-1.8628 : ℝ)) (by norm_num)
  have ha22_lo := rat_lt_realCast (x := (-1.4456 : ℝ)) (by norm_num) ha22_lo_q
  have ha22_hi := realCast_lt_rat ha22_hi_q (x := (-1.4454 : ℝ)) (by norm_num)
  have ha12_lo := rat_lt_realCast (x := (0.00192 : ℝ)) (by norm_num) ha12_lo_q
  have ha12_hi := realCast_lt_rat ha12_hi_q (x := (0.00194 : ℝ)) (by norm_num)
  obtain ⟨hHa_lo, hHa_hi⟩ := alHa27_bounds
  -- Al+ 2x2 root
  set dp := ((alPlusH11 : ℝ) - (alPlusH22 : ℝ)) ^ 2 + 4 * (alPlusH12Sq : ℝ)
  have hdp_lo : (-0.5241 : ℝ) < (alPlusH11 : ℝ) - (alPlusH22 : ℝ) := by linarith only [hp11_lo, hp22_hi]
  have hdp_hi : (alPlusH11 : ℝ) - (alPlusH22 : ℝ) < (-0.5238 : ℝ) := by linarith only [hp11_hi, hp22_lo]
  have hsqp_lo : (0.5982 : ℝ) < Real.sqrt dp :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hdp_lo, hdp_hi, hp12_lo])
  have hsqp_hi : Real.sqrt dp < (0.5987 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by nlinarith only [hdp_lo, hdp_hi, hp12_hi])
  set Ep := ((alPlusH11 : ℝ) + (alPlusH22 : ℝ) - Real.sqrt dp) / 2
  have hEp_lo : (-1.7075 : ℝ) < Ep := by dsimp [Ep]; linarith only [hp11_lo, hp22_lo, hsqp_hi]
  have hEp_hi : Ep < (-1.7071 : ℝ) := by dsimp [Ep]; linarith only [hp11_hi, hp22_hi, hsqp_lo]
  have hgp_lo : (0.03705 : ℝ) < (alPlusH11 : ℝ) - Ep := by dsimp [Ep]; linarith only [hdp_lo, hsqp_lo]
  have hgp_hi : (alPlusH11 : ℝ) - Ep < (0.03746 : ℝ) := by dsimp [Ep]; linarith only [hdp_hi, hsqp_hi]
  -- Al neutral 2x2 root
  set dn := ((alNeutH11 : ℝ) - (alNeutH22 : ℝ)) ^ 2 + 4 * (alNeutH12Sq : ℝ)
  have hdn_lo : (-0.4497 : ℝ) < (alNeutH11 : ℝ) - (alNeutH22 : ℝ) := by linarith only [hn11_lo, hn22_hi]
  have hdn_hi : (alNeutH11 : ℝ) - (alNeutH22 : ℝ) < (-0.4494 : ℝ) := by linarith only [hn11_hi, hn22_lo]
  have hsqn_lo : (0.4874 : ℝ) < Real.sqrt dn :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hdn_lo, hdn_hi, hn12_lo])
  have hsqn_hi : Real.sqrt dn < (0.4879 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by nlinarith only [hdn_lo, hdn_hi, hn12_hi])
  set En := ((alNeutH11 : ℝ) + (alNeutH22 : ℝ) - Real.sqrt dn) / 2
  have hEn_lo : (-1.8845 : ℝ) < En := by dsimp [En]; linarith only [hn11_lo, hn22_lo, hsqn_hi]
  have hEn_hi : En < (-1.8840 : ℝ) := by dsimp [En]; linarith only [hn11_hi, hn22_hi, hsqn_lo]
  have hgn_lo : (0.01884 : ℝ) < (alNeutH11 : ℝ) - En := by dsimp [En]; linarith only [hdn_lo, hsqn_lo]
  have hgn_hi : (alNeutH11 : ℝ) - En < (0.01926 : ℝ) := by dsimp [En]; linarith only [hdn_hi, hsqn_hi]
  -- Al- 2x2 root
  set da := ((alAnH11 : ℝ) - (alAnH22 : ℝ)) ^ 2 + 4 * (alAnH12Sq : ℝ)
  have hda_lo : (-0.4175 : ℝ) < (alAnH11 : ℝ) - (alAnH22 : ℝ) := by linarith only [ha11_lo, ha22_hi]
  have hda_hi : (alAnH11 : ℝ) - (alAnH22 : ℝ) < (-0.4172 : ℝ) := by linarith only [ha11_hi, ha22_lo]
  have hsqa_lo : (0.4262 : ℝ) < Real.sqrt da :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hda_lo, hda_hi, ha12_lo])
  have hsqa_hi : Real.sqrt da < (0.4267 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by nlinarith only [hda_lo, hda_hi, ha12_hi])
  set Ea := ((alAnH11 : ℝ) + (alAnH22 : ℝ) - Real.sqrt da) / 2
  have hEa_lo : (-1.86765 : ℝ) < Ea := by dsimp [Ea]; linarith only [ha11_lo, ha22_lo, hsqa_hi]
  have hEa_hi : Ea < (-1.86715 : ℝ) := by dsimp [Ea]; linarith only [ha11_hi, ha22_hi, hsqa_lo]
  exact ⟨by linarith only [hs_hi, hp_lo], by linarith only [hp_hi, hd_lo], by linarith only [hd_hi],
    by nlinarith only [hs_hi, hHa_lo], by nlinarith only [hs_lo, hHa_hi],
    hEp_lo, hEp_hi,
    by nlinarith only [hgp_lo, hHa_lo], by nlinarith only [hgp_hi, hHa_hi],
    by nlinarith only [hs_lo, hEp_hi, hHa_lo], by nlinarith only [hs_hi, hEp_lo, hHa_hi],
    hEn_lo, hEn_hi,
    by nlinarith only [hgn_lo, hHa_lo], by nlinarith only [hgn_hi, hHa_hi],
    mul_lt_mul_of_pos_right (by linarith only [hgn_hi, hgp_lo]) (lt_trans (by norm_num) hHa_lo),
    by linarith only [hEa_hi, hn11_lo],
    by nlinarith only [hn11_lo, hEa_hi, hHa_lo], by nlinarith only [hn11_hi, hEa_lo, hHa_hi]⟩

/-! ### 4. Exact `3 : 2 : 1` Pauli-blocking law, `L → M` cliff, ionization inversion, and Tables 5–6 -/

/-- **Exact `3 : 2 : 1` Pauli-blocking law (Eq. 18):**
Across magnesium-like `Al⁺ (3s² ¹S₀)`, neutral `Al (3s² 3p ²P°)`, and bound `Al⁻ (3s² 3p² ³P)`,
sequential occupation of the three orthogonal dipole orbitals `(3p_x, 3p_y, 3p_z)` reduces the
squared `3s² → 3p²` static pair-correlation coupling in the exact integer ratio `3 : 2 : 1`. -/
theorem aluminium_pauli_blocking_321_law (G1 : ℝ) (hG : G1 ≠ 0) :
    let h_plus : ℝ := (3 / 9 : ℝ) * G1 ^ 2
    let h_neut : ℝ := (2 / 9 : ℝ) * G1 ^ 2
    let h_anion : ℝ := (1 / 9 : ℝ) * G1 ^ 2
    h_plus = (1 / 3 : ℝ) * G1 ^ 2 ∧
      h_plus / h_anion = 3 ∧
      h_neut / h_anion = 2 ∧
      h_plus / h_neut = 3 / 2 ∧
      0 < h_anion ∧ h_anion < h_neut ∧ h_neut < h_plus := by
  dsimp only
  have hG2 : 0 < G1 ^ 2 := sq_pos_of_ne_zero hG
  refine ⟨by ring, ?_, ?_, ?_, by positivity, by linarith, by linarith⟩
  · field_simp [hG2.ne']
  · field_simp [hG2.ne']
  · field_simp [hG2.ne']

/-- **Section 4.5 / Tables 5–6 verification (`Al²⁺`, `Al⁺`, `Al`, `L → M` cliff, and Period-3
ionization inversion):**
- `Al²⁺`: frozen-core `T_{3s} = 28.034 eV`, `8s+8p` RHF `I₃ = 28.0322 eV`, `r_rms(3s) = 126.36 pm`;
- Exact `L → M` cliff from `5s+4p` RHF `I₄ = 118.532 eV` and `8s+8p` RHF `I₃ = 28.0322 eV`:
  `I₄^{RHF} / I₃^{RHF} ∈ (4.228, 4.229)` (within `+0.25%` of NIST `4.2180`);
- `Al⁺`: `8s+8p` RHF `I₂ = 17.5148 eV`, `r_rms(3s) = 138.85 pm`, `{3s², 3p²}` `2×2` CI
  (`+1.0058 eV`, `6.07%` `3p²` weight, `I₂ = 18.5125 eV`), `4×4` valence CI (`I₂ = 18.5753 eV`,
  `98.65%` of NIST `18.82855 eV`, removing `80.8%` of the RHF deficit);
- Neutral `Al`: `8s+8p` RHF `I₁ = 5.5096 eV` (`< I₁^{RHF}(Mg) = 6.638 eV`), `r_rms(3s) = 148.63 pm`,
  `r_rms(3p) = 198.15 pm` (`33.3%` wider than `3s`), frozen-core 1-det `I₁ = 5.436 eV`, and
  Pauli-blocked `{3s² 3p, 3p³}` `2×2` CI (`+0.4553 eV`, `3.54%` `3p³` weight). -/
theorem aluminium_neutral_cliff_and_ci_table6_brackets :
    let I3_fc : ℝ := 1.03025 * alHa27
    let I3_rhf : ℝ := (-239.999981 - (-241.030166)) * alHa27
    let I4_rhf : ℝ := (-235.64168 - (-239.99773)) * alHa27
    let r3s_2p_pm : ℝ := 2.3878 * (a0 * 1e12)
    let I2_rhf : ℝ := (-241.030166 - (-241.673836)) * alHa27
    let r3s_1p_pm : ℝ := 2.6239 * (a0 * 1e12)
    let I2_det : ℝ := (-1.03025 - (-1.673623)) * alHa27
    let E2_p : ℝ :=
      (-1.673623 + (-1.138684) -
        Real.sqrt ((-1.673623 - (-1.138684)) ^ 2 + 4 * 0.021139)) / 2
    let gain_p : ℝ := (-1.673623 - E2_p) * alHa27
    let I2_2x2 : ℝ := (-1.03025 - E2_p) * alHa27
    let w_p : ℝ := 0.021139 / ((-1.138684 - E2_p) ^ 2 + 0.021139)
    let I2_4x4 : ℝ := (-1.03025 - (-1.712893)) * alHa27
    let I1_rhf : ℝ := (-241.673836 - (-241.876314)) * alHa27
    let r3s_n_pm : ℝ := 2.8087 * (a0 * 1e12)
    let r3p_n_pm : ℝ := 3.7446 * (a0 * 1e12)
    let I1_det : ℝ := (-1.673623 - (-1.873388)) * alHa27
    let E2_n : ℝ :=
      (-1.873388 + (-1.433558) -
        Real.sqrt ((-1.873388 - (-1.433558)) ^ 2 + 4 * 0.007639)) / 2
    let gain_n : ℝ := (-1.873388 - E2_n) * alHa27
    let w_n : ℝ := 0.007639 / ((-1.433558 - E2_n) ^ 2 + 0.007639)
    28.033 < I3_fc ∧ I3_fc < 28.035 ∧
      28.031 < I3_rhf ∧ I3_rhf < 28.033 ∧
      126.35 < r3s_2p_pm ∧ r3s_2p_pm < 126.37 ∧
      4.217 < (119.9924 : ℝ) / 28.447642 ∧ (119.9924 : ℝ) / 28.447642 < 4.219 ∧
      4.228 < I4_rhf / I3_rhf ∧ I4_rhf / I3_rhf < 4.229 ∧
      17.514 < I2_rhf ∧ I2_rhf < 17.516 ∧
      138.84 < r3s_1p_pm ∧ r3s_1p_pm < 138.86 ∧
      17.506 < I2_det ∧ I2_det < 17.508 ∧
      -1.710588 < E2_p ∧ E2_p < -1.710583 ∧
      1.005 < gain_p ∧ gain_p < 1.007 ∧
      18.512 < I2_2x2 ∧ I2_2x2 < 18.514 ∧
      0.0606 < w_p ∧ w_p < 0.0608 ∧
      18.574 < I2_4x4 ∧ I2_4x4 < 18.577 ∧
      0.986 < I2_4x4 / 18.82855 ∧ I2_4x4 / 18.82855 < 0.987 ∧
      0.807 < (I2_4x4 - I2_rhf) / (18.82855 - I2_rhf) ∧
        (I2_4x4 - I2_rhf) / (18.82855 - I2_rhf) < 0.809 ∧
      5.509 < I1_rhf ∧ I1_rhf < 5.511 ∧
      I1_rhf < 6.6384 ∧
      (5.985769 : ℝ) < 7.646236 ∧
      148.62 < r3s_n_pm ∧ r3s_n_pm < 148.64 ∧
      198.14 < r3p_n_pm ∧ r3p_n_pm < 198.17 ∧
      0.333 < (3.7446 - 2.8087 : ℝ) / 2.8087 ∧ (3.7446 - 2.8087 : ℝ) / 2.8087 < 0.334 ∧
      5.435 < I1_det ∧ I1_det < 5.437 ∧
      0.455 < gain_n ∧ gain_n < 0.456 ∧
      0.0353 < w_n ∧ w_n < 0.0355 := by
  dsimp only
  obtain ⟨hHa_lo, hHa_hi⟩ := alHa27_bounds
  have ha0_lo : (52.9177 : ℝ) < a0 * 1e12 := by norm_num [a0, hbar, me, cLight, alpha]
  have ha0_hi : a0 * 1e12 < (52.9178 : ℝ) := by norm_num [a0, hbar, me, cLight, alpha]
  have hI3_lo : (28.0321 : ℝ) < (-239.999981 - -241.030166) * alHa27 := by nlinarith only [hHa_lo]
  have hI3_hi : (-239.999981 - -241.030166) * alHa27 < 28.0323 := by nlinarith only [hHa_hi]
  have hI4_lo : (118.5315 : ℝ) < (-235.64168 - -239.99773) * alHa27 := by nlinarith only [hHa_lo]
  have hI4_hi : (-235.64168 - -239.99773) * alHa27 < 118.5320 := by nlinarith only [hHa_hi]
  have hI3_pos : (0 : ℝ) < (-239.999981 - -241.030166) * alHa27 := lt_trans (by norm_num) hI3_lo
  have hI2r_lo : (17.5147 : ℝ) < (-241.030166 - -241.673836) * alHa27 := by nlinarith only [hHa_lo]
  have hI2r_hi : (-241.030166 - -241.673836) * alHa27 < 17.5150 := by nlinarith only [hHa_hi]
  -- Al+ 2x2 root
  set dp : ℝ := ((-1.673623 : ℝ) - (-1.138684)) ^ 2 + 4 * 0.021139
  have hsqp_lo : (0.608863 : ℝ) < Real.sqrt dp := lt_sqrt_of_sq_lt (by norm_num) (by norm_num [dp])
  have hsqp_hi : Real.sqrt dp < (0.608865 : ℝ) :=
    sqrt_lt_of_lt_sq (by norm_num [dp]) (by norm_num) (by norm_num [dp])
  set Ep : ℝ := (-1.673623 + -1.138684 - Real.sqrt dp) / 2
  have hEp_lo : (-1.710586 : ℝ) < Ep := by dsimp [Ep]; linarith only [hsqp_hi]
  have hEp_hi : Ep < (-1.710584 : ℝ) := by dsimp [Ep]; linarith only [hsqp_lo]
  have hgp_lo : (0.571899 : ℝ) < -1.138684 - Ep := by linarith only [hEp_hi]
  have hgp_hi : -1.138684 - Ep < (0.571903 : ℝ) := by linarith only [hEp_lo]
  have hdenp_pos : (0 : ℝ) < (-1.138684 - Ep) ^ 2 + 0.021139 := by positivity
  have hI24_lo : (18.5752 : ℝ) < (-1.03025 - -1.712893) * alHa27 := by nlinarith only [hHa_lo]
  have hI24_hi : (-1.03025 - -1.712893) * alHa27 < 18.5755 := by nlinarith only [hHa_hi]
  have herr_pos : (0 : ℝ) < 18.82855 - (-241.030166 - -241.673836) * alHa27 := by linarith only [hI2r_hi]
  -- Neutral Al 2x2 root
  set dn : ℝ := ((-1.873388 : ℝ) - (-1.433558)) ^ 2 + 4 * 0.007639
  have hsqn_lo : (0.473292 : ℝ) < Real.sqrt dn := lt_sqrt_of_sq_lt (by norm_num) (by norm_num [dn])
  have hsqn_hi : Real.sqrt dn < (0.473294 : ℝ) :=
    sqrt_lt_of_lt_sq (by norm_num [dn]) (by norm_num) (by norm_num [dn])
  set En : ℝ := (-1.873388 + -1.433558 - Real.sqrt dn) / 2
  have hEn_lo : (-1.890121 : ℝ) < En := by dsimp [En]; linarith only [hsqn_hi]
  have hEn_hi : En < (-1.890119 : ℝ) := by dsimp [En]; linarith only [hsqn_lo]
  have hgn_lo : (0.456560 : ℝ) < -1.433558 - En := by linarith only [hEn_hi]
  have hgn_hi : -1.433558 - En < (0.456564 : ℝ) := by linarith only [hEn_lo]
  have hdenn_pos : (0 : ℝ) < (-1.433558 - En) ^ 2 + 0.007639 := by positivity
  refine ⟨by nlinarith only [hHa_lo], by nlinarith only [hHa_hi],
    by linarith only [hI3_lo], by linarith only [hI3_hi],
    by nlinarith only [ha0_lo], by nlinarith only [ha0_hi],
    by norm_num, by norm_num, ?_, ?_,
    by linarith only [hI2r_lo], by linarith only [hI2r_hi],
    by nlinarith only [ha0_lo], by nlinarith only [ha0_hi],
    by nlinarith only [hHa_lo], by nlinarith only [hHa_hi],
    by linarith only [hEp_lo], by linarith only [hEp_hi],
    by nlinarith only [hEp_hi, hHa_lo], by nlinarith only [hEp_lo, hHa_hi],
    by nlinarith only [hEp_hi, hHa_lo], by nlinarith only [hEp_lo, hHa_hi],
    ?_, ?_,
    by linarith only [hI24_lo], by linarith only [hI24_hi],
    ?_, ?_, ?_, ?_,
    by nlinarith only [hHa_lo], by nlinarith only [hHa_hi],
    by nlinarith only [hHa_hi], by norm_num,
    by nlinarith only [ha0_lo], by nlinarith only [ha0_hi],
    by nlinarith only [ha0_lo], by nlinarith only [ha0_hi],
    by norm_num, by norm_num,
    by nlinarith only [hHa_lo], by nlinarith only [hHa_hi],
    by nlinarith only [hEn_hi, hHa_lo], by nlinarith only [hEn_lo, hHa_hi],
    ?_, ?_⟩
  · rw [lt_div_iff₀ hI3_pos]; nlinarith only [hI4_lo, hI3_hi]
  · rw [div_lt_iff₀ hI3_pos]; nlinarith only [hI4_hi, hI3_lo]
  · rw [lt_div_iff₀ hdenp_pos]; nlinarith only [hgp_lo, hgp_hi]
  · rw [div_lt_iff₀ hdenp_pos]; nlinarith only [hgp_lo, hgp_hi]
  · rw [lt_div_iff₀ (by norm_num)]; linarith only [hI24_lo]
  · rw [div_lt_iff₀ (by norm_num)]; linarith only [hI24_hi]
  · rw [lt_div_iff₀ herr_pos]; linarith only [hI24_lo, hI2r_lo, hI2r_hi]
  · rw [div_lt_iff₀ herr_pos]; linarith only [hI24_hi, hI2r_lo, hI2r_hi]
  · rw [lt_div_iff₀ hdenn_pos]; nlinarith only [hgn_lo, hgn_hi]
  · rw [div_lt_iff₀ hdenn_pos]; nlinarith only [hgn_lo, hgn_hi]

/-! ### 5. Bound `Al⁻ ([Ne] 3s² 3p² ³P₀)`: Hund's-rule algebra, RHF binding, and `3×3` CI -/

/-- **Exact `3p²` Hund's-rule multiplet algebra and bound `Al⁻ ¹D₂` excited state (Eq. 19):**
For any positive quadrupole integral `F² > 0`, `E(³P) < E(¹D) < E(¹S)` with exact Slater interval
ratio `(E(¹S) - E(¹D)) / (E(¹D) - E(³P)) = 3/2`. At `F² = 0.09401 Ha`, the unrelaxed splittings
are `+0.614 eV` (`¹D–³P`) and `+1.535 eV` (`¹S–³P`), while the correlated observed `¹D–³P` gap
`2678 cm⁻¹ = 0.332 eV` leaves `Al⁻ ¹D₂` strictly bound by `+0.101 eV` below neutral `Al`. -/
theorem aluminium_anion_hund_multiplet_algebra (E0 F2 : ℝ) (hF2 : 0 < F2) :
    let E3P : ℝ := E0 - (1 / 5 : ℝ) * F2
    let E1D : ℝ := E0 + (1 / 25 : ℝ) * F2
    let E1S : ℝ := E0 + (2 / 5 : ℝ) * F2
    E3P < E1D ∧ E1D < E1S ∧
      E1D - E3P = (6 / 25 : ℝ) * F2 ∧
      E1S - E3P = (3 / 5 : ℝ) * F2 ∧
      (E1S - E1D) / (E1D - E3P) = 3 / 2 ∧
      0.613 < (6 / 25 : ℝ) * 0.09401 * alHa27 ∧ (6 / 25 : ℝ) * 0.09401 * alHa27 < 0.615 ∧
      1.534 < (3 / 5 : ℝ) * 0.09401 * alHa27 ∧ (3 / 5 : ℝ) * 0.09401 * alHa27 < 1.536 ∧
      0.331 < (2678 : ℝ) * cmToEv ∧ (2678 : ℝ) * cmToEv < 0.333 ∧
      0.100 < 0.43283 - (2678 : ℝ) * cmToEv ∧ 0.43283 - (2678 : ℝ) * cmToEv < 0.102 := by
  dsimp only
  obtain ⟨hHa_lo, hHa_hi⟩ := alHa27_bounds
  have hcm_lo : (1.2398419e-4 : ℝ) < cmToEv := by norm_num [cmToEv, hPlanck, cLight, eCharge]
  have hcm_hi : cmToEv < (1.2398420e-4 : ℝ) := by norm_num [cmToEv, hPlanck, cLight, eCharge]
  have hden : (E0 + (1 / 25 : ℝ) * F2) - (E0 - (1 / 5 : ℝ) * F2) ≠ 0 := by linarith
  refine ⟨by linarith, by linarith, by ring, by ring, ?_,
    by nlinarith only [hHa_lo], by nlinarith only [hHa_hi],
    by nlinarith only [hHa_lo], by nlinarith only [hHa_hi],
    by nlinarith only [hcm_lo], by nlinarith only [hcm_hi],
    by nlinarith only [hcm_hi], by nlinarith only [hcm_lo]⟩
  have hnum : (E0 + (2 / 5 : ℝ) * F2) - (E0 + (1 / 25 : ℝ) * F2) = (9 / 25 : ℝ) * F2 := by ring
  have hden2 : (E0 + (1 / 25 : ℝ) * F2) - (E0 - (1 / 5 : ℝ) * F2) = (6 / 25 : ℝ) * F2 := by ring
  rw [hnum, hden2]; field_simp [hF2.ne']; norm_num

/-- **Section 4.6 `Al⁻` RHF binding and split-shell `3×3` valence CI secular theorem (Eqs. 20–21):**
- Unified `8s+8p` RHF binds `Al⁻ ³P` strictly below neutral `Al` (`EA_RHF = +0.0189 eV > 0`);
- Diffuse `3p` halo radius `5.325 a₀ = 281.8 pm`;
- On the frozen `Al³⁺` core (`E_det(Al) = -1.874501 Ha`), single-determinant `Al⁻` (`-1.875360 Ha`)
  binds by `+0.0234 eV`, split-shell radial correlation (`-1.877468 Ha`) adds `+0.0574 eV`
  (`EA = +0.0807 eV`), `2×2` `{split, 3s²→3p_z²}` CI (`H₁₂ = 0.05869`) reaches `E_{2×2} = -1.885716 Ha`
  (`+0.2244 eV`, `EA = +0.3052 eV`), and the `3×3` secular equation with `3p² → 3d² (³P)`
  (`H₁₃ = -0.03980`, `H₂₃ = 0`) pins the ground root at `E_{3×3} = -1.889425 Ha`
  (`+0.1009 eV`, total correlation `+0.3827 eV`, `EA = +0.4061 eV = 93.8%` of `0.43283 eV`). -/
theorem aluminium_anion_rhf_and_3x3_ci_brackets :
    let EA_rhf : ℝ := (-241.876314 - (-241.877010)) * alHa27
    let r3p_an_pm : ℝ := 5.325 * (a0 * 1e12)
    let E_det_n : ℝ := -1.874501
    let E_det_a : ℝ := -1.875360
    let H11 : ℝ := -1.877468
    let H22 : ℝ := -1.468098
    let H33 : ℝ := -1.470545
    let H12 : ℝ := 0.05869
    let H13 : ℝ := -0.03980
    -- Secular function f(E) = (H11 - E) - H12^2 / (H22 - E) - H13^2 / (H33 - E)
    let f2 (E : ℝ) : ℝ := (H11 - E) - H12 ^ 2 / (H22 - E)
    let f3 (E : ℝ) : ℝ := (H11 - E) - H12 ^ 2 / (H22 - E) - H13 ^ 2 / (H33 - E)
    let EA_fc_det : ℝ := (E_det_n - E_det_a) * alHa27
    let gain_rad : ℝ := (E_det_a - H11) * alHa27
    let EA_split : ℝ := (E_det_n - H11) * alHa27
    let gain_2x2 : ℝ := (H11 - (-1.885716)) * alHa27
    let EA_2x2 : ℝ := (E_det_n - (-1.885716)) * alHa27
    let gain_3x3 : ℝ := (-1.885716 - (-1.889425)) * alHa27
    let corr_tot : ℝ := (E_det_a - (-1.889425)) * alHa27
    let EA_3x3 : ℝ := (E_det_n - (-1.889425)) * alHa27
    0.0189 < EA_rhf ∧ EA_rhf < 0.0190 ∧
      281.7 < r3p_an_pm ∧ r3p_an_pm < 281.9 ∧
      0.0233 < EA_fc_det ∧ EA_fc_det < 0.0235 ∧
      0.0573 < gain_rad ∧ gain_rad < 0.0575 ∧
      0.0806 < EA_split ∧ EA_split < 0.0808 ∧
      f2 (-1.885717) > 0 ∧ f2 (-1.885715) < 0 ∧
      0.2243 < gain_2x2 ∧ gain_2x2 < 0.2246 ∧
      0.3050 < EA_2x2 ∧ EA_2x2 < 0.3053 ∧
      f3 (-1.889426) > 0 ∧ f3 (-1.889424) < 0 ∧
      0.1008 < gain_3x3 ∧ gain_3x3 < 0.1011 ∧
      0.3826 < corr_tot ∧ corr_tot < 0.3829 ∧
      0.4060 < EA_3x3 ∧ EA_3x3 < 0.4062 ∧
      0.938 < EA_3x3 / 0.43283 ∧ EA_3x3 / 0.43283 < 0.939 := by
  dsimp only
  obtain ⟨hHa_lo, hHa_hi⟩ := alHa27_bounds
  have ha0_lo : (52.9177 : ℝ) < a0 * 1e12 := by norm_num [a0, hbar, me, cLight, alpha]
  have ha0_hi : a0 * 1e12 < (52.9178 : ℝ) := by norm_num [a0, hbar, me, cLight, alpha]
  have hEA3_lo : (0.40605 : ℝ) < (-1.874501 - -1.889425) * alHa27 := by nlinarith only [hHa_lo]
  have hEA3_hi : (-1.874501 - -1.889425) * alHa27 < 0.40615 := by nlinarith only [hHa_hi]
  refine ⟨by nlinarith only [hHa_lo], by nlinarith only [hHa_hi],
    by nlinarith only [ha0_lo], by nlinarith only [ha0_hi],
    by nlinarith only [hHa_lo], by nlinarith only [hHa_hi],
    by nlinarith only [hHa_lo], by nlinarith only [hHa_hi],
    by nlinarith only [hHa_lo], by nlinarith only [hHa_hi],
    by norm_num, by norm_num,
    by nlinarith only [hHa_lo], by nlinarith only [hHa_hi],
    by nlinarith only [hHa_lo], by nlinarith only [hHa_hi],
    by norm_num, by norm_num,
    by nlinarith only [hHa_lo], by nlinarith only [hHa_hi],
    by nlinarith only [hHa_lo], by nlinarith only [hHa_hi],
    by linarith only [hEA3_lo], by linarith only [hEA3_hi], ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]; linarith only [hEA3_lo]
  · rw [div_lt_iff₀ (by norm_num)]; linarith only [hEA3_hi]

end DoubleSpacetimeTheory
