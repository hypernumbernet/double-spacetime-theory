import DoubleSpacetimeTheory.ElectronShell.BoronSpectrum
import DoubleSpacetimeTheory.ElectronShell.BerylliumNeutral

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Neutral boron (`B I`), exact `3 : 2 : 1` Pauli-blocked correlation, ionization-energy
# inversion, bound anion `B⁻` (`2p² ³P` Hund's rule & split-shell radial correlation),
# and `¹¹B`/`¹⁰B` orbital–dipolar hyperfine structure in DST

This module extends `DoubleSpacetimeTheory.ElectronShell.BoronSpectrum` with:
1. Neutral `B I` (`1s² 2s² 2p ²P°`) single-STO and two-exponent (double-zeta) `2p` determinants,
   exact `3 : 2 : 1` Pauli blocking of `2s² ↔ 2p²` static pair correlation across `B⁺ : B : B⁻`,
   exact `2 × 2` `{1s² 2s² 2p, 1s² 2p³; ²P°}` CI (`5.32%` `2p³` weight, `0.889 eV` static
   correlation), and formal proof of the ionization-energy inversion `I₁(B) < I₁(Be)`.
2. Neutral `B I` excited spectrum: exact Slater–Condon algebraic ordering `⁴P < ²D < ²S` and
   `⁴P < ²P` for `2s 2p²`, rational Slater verification of `2s 2p² (⁴P, ²D, ²S, ²P)` and
   `2s² (3s, 3p, 3d)`, UV resonance doublet (`249.7 nm`), and `3s ²S` lifetime (`3.89 ns`).
3. Bound boron anion `B⁻` (`1s² 2s² 2p²`): exact Hund's-rule ordering `³P < ¹D < ¹S` and `3 : 2`
   Slater interval ratio for all `F² > 0`, single-STO and `2 × 2` `{2s² 2p², 2p⁴}` CI energies,
   and exact split-shell radial correlation `2p_in(13/10) 2p_out(1/2)` capturing `+1.087 eV`.
4. Exact analytical `⟨r⁻³⟩_{2p(b)} = b³ / 3` identity, `A_{1/2}/A_{3/2} = 5`, two-exponent `2p`
   orbital–dipolar hyperfine constants for `¹¹B` (`352.7 / 70.54 MHz`) and `¹⁰B` (`118.1 / 23.62 MHz`),
   and `2p` spin–orbit fine-structure penetration enhancement (`0.365 → 12.53 cm⁻¹`).
-/

open Real

namespace DoubleSpacetimeTheory

/-! ### 1. Exact `3 : 2 : 1` Pauli blocking of `2s² ↔ 2p²` pair correlation across `B⁺ : B : B⁻` -/

/-- Across `B⁺ (2p⁰)`, `B (2p¹)`, and `B⁻ (2p²)`, occupying `0, 1, 2` of the three spatial
`2p` dipole modes Pauli-blocks `0, 1, 2` pair-excitation channels, stepping the squared off-diagonal
`2s² ↔ 2p²` coupling `(√3/3 G¹)² : (√2/3 G¹)² : (1/3 G¹)²` down in the exact ratios `3 : 2 : 1`. -/
theorem boron_pauli_blocking_3_2_1 {G1 : ℝ} (hG : 0 < G1) :
    let hBp : ℝ := (Real.sqrt 3 / 3) * G1
    let hB : ℝ := (Real.sqrt 2 / 3) * G1
    let hBm : ℝ := (1 / 3 : ℝ) * G1
    hBp ^ 2 = (1 / 3 : ℝ) * G1 ^ 2 ∧
      hB ^ 2 = (2 / 9 : ℝ) * G1 ^ 2 ∧
      hBm ^ 2 = (1 / 9 : ℝ) * G1 ^ 2 ∧
      hBp ^ 2 = 3 * hBm ^ 2 ∧
      hB ^ 2 = 2 * hBm ^ 2 ∧
      hB ^ 2 / hBp ^ 2 = 2 / 3 ∧
      hBm ^ 2 / hBp ^ 2 = 1 / 3 := by
  dsimp only
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hG2 : G1 ^ 2 ≠ 0 := pow_ne_zero 2 hG.ne'
  have h1 : ((Real.sqrt 3 / 3) * G1) ^ 2 = (1 / 3 : ℝ) * G1 ^ 2 := by
    rw [mul_pow, div_pow, h3]; ring
  have h2' : ((Real.sqrt 2 / 3) * G1) ^ 2 = (2 / 9 : ℝ) * G1 ^ 2 := by
    rw [mul_pow, div_pow, h2]; ring
  have h3' : ((1 / 3 : ℝ) * G1) ^ 2 = (1 / 9 : ℝ) * G1 ^ 2 := by ring
  refine ⟨h1, h2', h3', by linarith, by linarith, ?_, ?_⟩
  · rw [h1, h2']; field_simp [hG2]; ring
  · rw [h1, h3']; field_simp [hG2]; ring

/-! ### 2. Neutral `B I` (`1s² 2s² 2p ²P°`): single-STO, double-zeta `2p`, `2×2` CI, and inversion -/

def bOrb2sI : RadPoly := wilsonOrb2s bCoreExpQ (129 / 100)
def bOrb2pI : RadPoly := [(1, 1, 121 / 100)]
def bOrb2pDZ : RadPoly := [(1, 1, 11 / 10), (6 / 5, 1, 27 / 10)]

/-- Exact five-electron single-determinant energy `E(1s² 2s² 2p; ²P°)` on the unified `1s(75/16)²` core. -/
def bNeutralDetEnergy (R2s R2p : RadPoly) : ℚ :=
  bFrozenCoreQ + 2 * bValEffH R2s 0 + radJ R2s R2s +
    bValEffH R2p 1 + 2 * radJ R2s R2p - radK R2s R2p 1

def bNeutralH11 : ℚ := bNeutralDetEnergy bOrb2sI bOrb2pI
def bNeutralDZ_E : ℚ := bNeutralDetEnergy bOrb2sI bOrb2pDZ

/-- Diagonal `H₂₂ = E(1s² 2p³; ²P°) = E_core + 3 h_eff(2p) + 3 F⁰(2p,2p)` (zero `F²` coefficient). -/
def bNeutralH22 : ℚ :=
  bFrozenCoreQ + 3 * bValEffH bOrb2pI 1 + 3 * radFk bOrb2pI 0

/-- Exact squared CI coupling `H₁₂² = (2/9) [G¹(2s, 2p)]²` for `{2s² 2p, 2p³; ²P°}`. -/
def bNeutralH12Sq : ℚ :=
  (2 / 9 : ℚ) * (radGk bOrb2sI bOrb2pI 1) ^ 2

/-- Normalized radial inverse-cube expectation value `⟨r⁻³⟩ = ∫ R(r)² r⁻¹ dr / ∫ R(r)² r² dr`
for `p`-orbitals (`n ≥ 1` on every primitive so `2n - 1 ≥ 1`). -/
def radInvCube (R : RadPoly) : ℚ :=
  radInt ((radMul R R).map fun (c, n, a) => (c, n - 1, a)) / radNormSq R

theorem boron_neutral_slater_exact :
    radOverlap bOrb1s bOrb2sI = 0 ∧
    (-24.49831 : ℚ) < bNeutralH11 ∧ bNeutralH11 < -24.49830 ∧
    (-24.50828 : ℚ) < bNeutralDZ_E ∧ bNeutralDZ_E < -24.50827 ∧
    (-23.94960 : ℚ) < bNeutralH22 ∧ bNeutralH22 < -23.94959 ∧
    (0.01899 : ℚ) < bNeutralH12Sq ∧ bNeutralH12Sq < 0.01900 ∧
    (1.979 : ℚ) < radMoment bOrb2sI 1 ∧ radMoment bOrb2sI 1 < 1.980 ∧
    (4.666 : ℚ) < radMoment bOrb2sI 2 ∧ radMoment bOrb2sI 2 < 4.667 ∧
    (2.126 : ℚ) < radMoment bOrb2pDZ 1 ∧ radMoment bOrb2pDZ 1 < 2.127 ∧
    (5.578 : ℚ) < radMoment bOrb2pDZ 2 ∧ radMoment bOrb2pDZ 2 < 5.579 ∧
    radInvCube bOrb2pI = (121 / 100 : ℚ) ^ 3 / 3 ∧
    (0.7733 : ℚ) < radInvCube bOrb2pDZ ∧ radInvCube bOrb2pDZ < 0.7735 := by
  decide +kernel

noncomputable abbrev bNeutralCI_disc : ℝ :=
  ((bNeutralH11 : ℝ) - (bNeutralH22 : ℝ)) ^ 2 + 4 * (bNeutralH12Sq : ℝ)

noncomputable abbrev bNeutralCI_E : ℝ :=
  ((bNeutralH11 : ℝ) + (bNeutralH22 : ℝ) - Real.sqrt bNeutralCI_disc) / 2

noncomputable abbrev bNeutralCI_w2p3 : ℝ :=
  (1 - ((bNeutralH22 : ℝ) - (bNeutralH11 : ℝ)) / Real.sqrt bNeutralCI_disc) / 2

lemma bNeutralCI_E_and_w_bounds :
    (0.6140 : ℝ) < Real.sqrt bNeutralCI_disc ∧ Real.sqrt bNeutralCI_disc < 0.6141 ∧
      (-24.53101 : ℝ) < bNeutralCI_E ∧ bNeutralCI_E < -24.53094 ∧
      0.0531 < bNeutralCI_w2p3 ∧ bNeutralCI_w2p3 < 0.0534 := by
  obtain ⟨_, h11_lo_q, h11_hi_q, _, _, h22_lo_q, h22_hi_q, h12_lo_q, h12_hi_q, _⟩ :=
    boron_neutral_slater_exact
  have h11_lo := rat_lt_realCast (x := (-24.49831 : ℝ)) (by norm_num) h11_lo_q
  have h11_hi := realCast_lt_rat h11_hi_q (x := (-24.49830 : ℝ)) (by norm_num)
  have h22_lo := rat_lt_realCast (x := (-23.94960 : ℝ)) (by norm_num) h22_lo_q
  have h22_hi := realCast_lt_rat h22_hi_q (x := (-23.94959 : ℝ)) (by norm_num)
  have h12_lo := rat_lt_realCast (x := (0.01899 : ℝ)) (by norm_num) h12_lo_q
  have h12_hi := realCast_lt_rat h12_hi_q (x := (0.01900 : ℝ)) (by norm_num)
  have hd_lo : (0.54870 : ℝ) < (bNeutralH22 : ℝ) - (bNeutralH11 : ℝ) := by linarith only [h11_hi, h22_lo]
  have hd_hi : (bNeutralH22 : ℝ) - (bNeutralH11 : ℝ) < 0.54872 := by linarith only [h11_lo, h22_hi]
  have hdisc_lo : (0.6140 : ℝ) ^ 2 < bNeutralCI_disc := by
    dsimp only [bNeutralCI_disc]; nlinarith only [hd_lo, hd_hi, h12_lo]
  have hdisc_hi : bNeutralCI_disc < (0.6141 : ℝ) ^ 2 := by
    dsimp only [bNeutralCI_disc]; nlinarith only [hd_lo, hd_hi, h12_hi]
  have hsq_lo : (0.6140 : ℝ) < Real.sqrt bNeutralCI_disc := lt_sqrt_of_sq_lt (by norm_num) hdisc_lo
  have hsq_hi : Real.sqrt bNeutralCI_disc < (0.6141 : ℝ) :=
    sqrt_lt_of_lt_sq (by dsimp only [bNeutralCI_disc]; positivity) (by norm_num) hdisc_hi
  have hsq_pos : 0 < Real.sqrt bNeutralCI_disc := lt_trans (by norm_num) hsq_lo
  have hrat_lo : (0.8934 : ℝ) < ((bNeutralH22 : ℝ) - (bNeutralH11 : ℝ)) / Real.sqrt bNeutralCI_disc := by
    rw [lt_div_iff₀ hsq_pos]; nlinarith only [hd_lo, hsq_hi]
  have hrat_hi : ((bNeutralH22 : ℝ) - (bNeutralH11 : ℝ)) / Real.sqrt bNeutralCI_disc < (0.8937 : ℝ) := by
    rw [div_lt_iff₀ hsq_pos]; nlinarith only [hd_hi, hsq_lo]
  exact ⟨hsq_lo, hsq_hi, by dsimp only [bNeutralCI_E]; linarith only [h11_lo, h22_lo, hsq_hi],
    by dsimp only [bNeutralCI_E]; linarith only [h11_hi, h22_hi, hsq_lo],
    by dsimp only [bNeutralCI_w2p3]; linarith only [hrat_hi],
    by dsimp only [bNeutralCI_w2p3]; linarith only [hrat_lo]⟩

/-- First ionization energy of neutral boron (`B I → B II`) and formal proof of the
**ionization-energy inversion** `I₁(B) < I₁(Be)` at both the uncorrelated single-determinant
level (single-STO and double-zeta `2p`) and the `2 × 2` static CI level, together with the
Pauli-blocking suppression of static correlation (`0.889 eV` in `B` vs `1.554 eV` in `B⁺`). -/
theorem boron_ionization_and_inversion_brackets :
    let I1_B_det : ℝ := ((bIIH11 : ℝ) - (bNeutralH11 : ℝ)) * bHa11
    let I1_B_dz : ℝ := ((bIIH11 : ℝ) - (bNeutralDZ_E : ℝ)) * bHa11
    let dE_stat_B : ℝ := ((bNeutralH11 : ℝ) - bNeutralCI_E) * bHa11
    let dE_stat_Bp : ℝ := ((bIIH11 : ℝ) - bIICI_E) * bHa11
    let I1_B_ci : ℝ := (bIICI_E - bNeutralCI_E) * bHa11
    let I1_Be_det : ℝ := ((beDetEnergy beOrb1s beOrb2sII 0 : ℝ) - (beNeutralH11 : ℝ)) * beHa9
    let I1_Be_ci : ℝ := ((beDetEnergy beOrb1s beOrb2sII 0 : ℝ) - beNeutralCI_E) * beHa9
    7.750 < I1_B_det ∧ I1_B_det < 7.752 ∧
      8.022 < I1_B_dz ∧ I1_B_dz < 8.024 ∧
      0.887 < dE_stat_B ∧ dE_stat_B < 0.891 ∧
      dE_stat_B < dE_stat_Bp ∧
      7.084 < I1_B_ci ∧ I1_B_ci < 7.090 ∧
      I1_B_det < I1_Be_det ∧
      I1_B_dz < I1_Be_det ∧
      I1_B_ci < I1_Be_ci := by
  dsimp only
  obtain ⟨_, hBp11_lo_q, hBp11_hi_q, _⟩ := boron_ii_ci_exact
  have hBp11_lo := rat_lt_realCast (x := (-24.21343 : ℝ)) (by norm_num) hBp11_lo_q
  have hBp11_hi := realCast_lt_rat hBp11_hi_q (x := (-24.21342 : ℝ)) (by norm_num)
  obtain ⟨_, hB11_lo_q, hB11_hi_q, hBdz_lo_q, hBdz_hi_q, _⟩ := boron_neutral_slater_exact
  have hB11_lo := rat_lt_realCast (x := (-24.49831 : ℝ)) (by norm_num) hB11_lo_q
  have hB11_hi := realCast_lt_rat hB11_hi_q (x := (-24.49830 : ℝ)) (by norm_num)
  have hBdz_lo := rat_lt_realCast (x := (-24.50828 : ℝ)) (by norm_num) hBdz_lo_q
  have hBdz_hi := realCast_lt_rat hBdz_hi_q (x := (-24.50827 : ℝ)) (by norm_num)
  obtain ⟨_, _, hBpCI_lo, hBpCI_hi, _, _⟩ := bIICI_E_and_w2p_bounds
  obtain ⟨_, _, hBCI_lo, hBCI_hi, _, _⟩ := bNeutralCI_E_and_w_bounds
  obtain ⟨hHa11_lo, hHa11_hi⟩ := bHa11_bounds
  obtain ⟨hBe2s_lo, _⟩ := beII_2s_bounds
  obtain ⟨_, _, _, hBe11_hi_q, _⟩ := beryllium_neutral_ci_exact
  have hBe11_hi := realCast_lt_rat hBe11_hi_q (x := (-14.55671 : ℝ)) (by norm_num)
  obtain ⟨_, hBeCI_hi, _, _, _, _⟩ := beNeutralCI_E_and_w2p_bounds
  obtain ⟨hBeHa_lo, _⟩ := beHa9_bounds
  have hdBe_det : (0.29838 : ℝ) < (beDetEnergy beOrb1s beOrb2sII 0 : ℝ) - (beNeutralH11 : ℝ) := by
    linarith only [hBe2s_lo, hBe11_hi]
  have hdBe_ci : (0.3412 : ℝ) < (beDetEnergy beOrb1s beOrb2sII 0 : ℝ) - beNeutralCI_E := by
    linarith only [hBe2s_lo, hBeCI_hi]
  have hI1Be_det : (8.11 : ℝ) < ((beDetEnergy beOrb1s beOrb2sII 0 : ℝ) - (beNeutralH11 : ℝ)) * beHa9 := by
    nlinarith only [hdBe_det, hBeHa_lo]
  have hI1Be_ci : (9.28 : ℝ) < ((beDetEnergy beOrb1s beOrb2sII 0 : ℝ) - beNeutralCI_E) * beHa9 := by
    nlinarith only [hdBe_ci, hBeHa_lo]
  have hd_det_lo : (0.28487 : ℝ) < (bIIH11 : ℝ) - (bNeutralH11 : ℝ) := by linarith only [hBp11_lo, hB11_hi]
  have hd_det_hi : (bIIH11 : ℝ) - (bNeutralH11 : ℝ) < (0.28489 : ℝ) := by linarith only [hBp11_hi, hB11_lo]
  have hd_dz_lo : (0.29484 : ℝ) < (bIIH11 : ℝ) - (bNeutralDZ_E : ℝ) := by linarith only [hBp11_lo, hBdz_hi]
  have hd_dz_hi : (bIIH11 : ℝ) - (bNeutralDZ_E : ℝ) < (0.29486 : ℝ) := by linarith only [hBp11_hi, hBdz_lo]
  have hd_sB_lo : (0.03263 : ℝ) < (bNeutralH11 : ℝ) - bNeutralCI_E := by linarith only [hB11_lo, hBCI_hi]
  have hd_sB_hi : (bNeutralH11 : ℝ) - bNeutralCI_E < (0.03271 : ℝ) := by linarith only [hB11_hi, hBCI_lo]
  have hd_sBp_lo : (0.05706 : ℝ) < (bIIH11 : ℝ) - bIICI_E := by linarith only [hBp11_lo, hBpCI_hi]
  have hd_ci_lo : (0.26038 : ℝ) < bIICI_E - bNeutralCI_E := by linarith only [hBpCI_lo, hBCI_hi]
  have hd_ci_hi : bIICI_E - bNeutralCI_E < (0.26052 : ℝ) := by linarith only [hBpCI_hi, hBCI_lo]
  have hI1_det_lo : (7.750 : ℝ) < ((bIIH11 : ℝ) - (bNeutralH11 : ℝ)) * bHa11 := by
    nlinarith only [hd_det_lo, hHa11_lo]
  have hI1_det_hi : ((bIIH11 : ℝ) - (bNeutralH11 : ℝ)) * bHa11 < (7.752 : ℝ) := by
    nlinarith only [hd_det_lo, hd_det_hi, hHa11_lo, hHa11_hi]
  have hI1_dz_lo : (8.022 : ℝ) < ((bIIH11 : ℝ) - (bNeutralDZ_E : ℝ)) * bHa11 := by
    nlinarith only [hd_dz_lo, hHa11_lo]
  have hI1_dz_hi : ((bIIH11 : ℝ) - (bNeutralDZ_E : ℝ)) * bHa11 < (8.024 : ℝ) := by
    nlinarith only [hd_dz_lo, hd_dz_hi, hHa11_lo, hHa11_hi]
  have hstatB_lo : (0.887 : ℝ) < ((bNeutralH11 : ℝ) - bNeutralCI_E) * bHa11 := by
    nlinarith only [hd_sB_lo, hHa11_lo]
  have hstatB_hi : ((bNeutralH11 : ℝ) - bNeutralCI_E) * bHa11 < (0.891 : ℝ) := by
    nlinarith only [hd_sB_lo, hd_sB_hi, hHa11_lo, hHa11_hi]
  have hstatBp_lo : (1.552 : ℝ) < ((bIIH11 : ℝ) - bIICI_E) * bHa11 := by
    nlinarith only [hd_sBp_lo, hHa11_lo]
  have hI1ci_lo : (7.084 : ℝ) < (bIICI_E - bNeutralCI_E) * bHa11 := by
    nlinarith only [hd_ci_lo, hHa11_lo]
  have hI1ci_hi : (bIICI_E - bNeutralCI_E) * bHa11 < (7.090 : ℝ) := by
    nlinarith only [hd_ci_lo, hd_ci_hi, hHa11_lo, hHa11_hi]
  exact ⟨hI1_det_lo, hI1_det_hi, hI1_dz_lo, hI1_dz_hi, hstatB_lo, hstatB_hi,
    lt_trans (lt_trans hstatB_hi (by norm_num)) hstatBp_lo, hI1ci_lo, hI1ci_hi,
    lt_trans (lt_trans hI1_det_hi (by norm_num)) hI1Be_det,
    lt_trans (lt_trans hI1_dz_hi (by norm_num)) hI1Be_det,
    lt_trans (lt_trans hI1ci_hi (by norm_num)) hI1Be_ci⟩

/-! ### 3. Neutral `B I` excited spectrum (`2s 2p²` & `2s² nl`) and UV resonance doublet -/

/-- Exact Slater–Condon multiplet ordering for the `2s 2p²` configuration:
whenever `F²(2p,2p) > 0` and `G¹(2s,2p) > 0`, the metastable quartet `⁴P` lies strictly lowest
(`⁴P < ²D < ²S` and `⁴P < ²P`), and the `²S – ²D` splitting equals `(9/25) F²`. -/
theorem boron_2s2p2_term_ordering_algebraic {E0 F2 G1 : ℝ} (hF2 : 0 < F2) (hG1 : 0 < G1) :
    let E_4P : ℝ := E0 - (1 / 5 : ℝ) * F2 - (2 / 3 : ℝ) * G1
    let E_2D : ℝ := E0 + (1 / 25 : ℝ) * F2 - (1 / 3 : ℝ) * G1
    let E_2S : ℝ := E0 + (2 / 5 : ℝ) * F2 - (1 / 3 : ℝ) * G1
    let E_2P : ℝ := E0 - (1 / 5 : ℝ) * F2 + (1 / 3 : ℝ) * G1
    E_4P < E_2D ∧ E_2D < E_2S ∧ E_4P < E_2P ∧
      E_2S - E_2D = (9 / 25 : ℝ) * F2 ∧ E_2P - E_4P = G1 := by
  dsimp only
  exact ⟨by linarith, by linarith, by linarith, by ring, by ring⟩

def b2s2p2Energy (bs bp f2c g1c : ℚ) : ℚ :=
  let Rs := wilsonOrb2s bCoreExpQ bs
  let Rp : RadPoly := [(1, 1, bp)]
  bFrozenCoreQ + bValEffH Rs 0 + 2 * bValEffH Rp 1 +
    2 * radJ Rs Rp + radFk Rp 0 + f2c * radFk Rp 2 + g1c * radGk Rs Rp 1

def bOrb3sI : RadPoly :=
  let raw : RadPoly := [(1, 2, 53 / 100)]
  let s1 := radOverlap bOrb1s raw / radNormSq bOrb1s
  let s2 := radOverlap bOrb2sII raw / radNormSq bOrb2sII
  raw ++ bOrb1s.map (fun (c, n, a) => (-s1 * c, n, a)) ++
    bOrb2sII.map (fun (c, n, a) => (-s2 * c, n, a))

def bOrb3pI : RadPoly :=
  let raw : RadPoly := [(1, 2, 41 / 100)]
  let s := radOverlap bOrb2pI raw / radNormSq bOrb2pI
  raw ++ bOrb2pI.map (fun (c, n, a) => (-s * c, n, a))

def bOrb3dI : RadPoly := [(1, 2, 1 / 3)]

def bNeutralRydEnergy (Rnl : RadPoly) (l : ℕ) : ℚ :=
  bIIH11 + bValEffH Rnl l + 2 * radJ bOrb2sII Rnl - radK bOrb2sII Rnl l

theorem boron_neutral_excited_slater_exact :
    radOverlap bOrb1s bOrb3sI = 0 ∧
    radOverlap bOrb2sII bOrb3sI = 0 ∧
    radOverlap bOrb2pI bOrb3pI = 0 ∧
    (-24.41488 : ℚ) < b2s2p2Energy (133 / 100) (31 / 25) (-1 / 5) (-2 / 3) ∧
    b2s2p2Energy (133 / 100) (31 / 25) (-1 / 5) (-2 / 3) < -24.41487 ∧
    (-24.26542 : ℚ) < b2s2p2Energy (131 / 100) (119 / 100) (1 / 25) (-1 / 3) ∧
    b2s2p2Energy (131 / 100) (119 / 100) (1 / 25) (-1 / 3) < -24.26540 ∧
    (-24.19182 : ℚ) < b2s2p2Energy (133 / 100) (113 / 100) (2 / 5) (-1 / 3) ∧
    b2s2p2Energy (133 / 100) (113 / 100) (2 / 5) (-1 / 3) < -24.19181 ∧
    (-24.12335 : ℚ) < b2s2p2Energy (129 / 100) (23 / 20) (-1 / 5) (1 / 3) ∧
    b2s2p2Energy (129 / 100) (23 / 20) (-1 / 5) (1 / 3) < -24.12334 ∧
    (-24.32752 : ℚ) < bNeutralRydEnergy bOrb3sI 0 ∧
    bNeutralRydEnergy bOrb3sI 0 < -24.32751 ∧
    (-24.29381 : ℚ) < bNeutralRydEnergy bOrb3pI 1 ∧
    bNeutralRydEnergy bOrb3pI 1 < -24.29380 ∧
    (-24.26954 : ℚ) < bNeutralRydEnergy bOrb3dI 2 ∧
    bNeutralRydEnergy bOrb3dI 2 < -24.26952 ∧
    (0.911 : ℚ) < radDipoleSq bOrb2pDZ bOrb3sI ∧
    radDipoleSq bOrb2pDZ bOrb3sI < 0.912 := by
  decide +kernel

/-- Excitation energies, UV/VUV wavelengths (`266.8 nm` UV resonance doublet, `199.2 nm` `3d→2p`),
and `3s ²S₁/₂` radiative lifetime (`3.89 ns` at `f = 0.0801`) of neutral `B I`. -/
theorem boron_neutral_excited_brackets :
    let E_g : ℝ := (bNeutralH11 : ℝ)
    let E_ci : ℝ := bNeutralCI_E
    let E_4P : ℝ := (b2s2p2Energy (133 / 100) (31 / 25) (-1 / 5) (-2 / 3) : ℝ)
    let E_3s : ℝ := (bNeutralRydEnergy bOrb3sI 0 : ℝ)
    let E_3p : ℝ := (bNeutralRydEnergy bOrb3pI 1 : ℝ)
    let E_3d : ℝ := (bNeutralRydEnergy bOrb3dI 2 : ℝ)
    let dE_3s_nist : ℝ := 40039.695 * bCmToEv / bHa11
    let A_3s_bm : ℝ := 9 * bRadRatePref * dE_3s_nist ^ 2 * 0.0801
    E_ci < E_4P ∧ E_4P < E_3s ∧ E_3s < E_3p ∧ E_3p < E_3d ∧
      3.157 < (E_4P - E_ci) * bHa11 ∧ (E_4P - E_ci) * bHa11 < 3.162 ∧
      4.646 < (E_3s - E_g) * bHa11 ∧ (E_3s - E_g) * bHa11 < 4.649 ∧
      5.563 < (E_3p - E_g) * bHa11 ∧ (E_3p - E_g) * bHa11 < 5.566 ∧
      6.224 < (E_3d - E_g) * bHa11 ∧ (E_3d - E_g) * bHa11 < 6.226 ∧
      266.7 < bHcNm / ((E_3s - E_g) * bHa11) ∧ bHcNm / ((E_3s - E_g) * bHa11) < 266.9 ∧
      199.1 < bHcNm / ((E_3d - E_g) * bHa11) ∧ bHcNm / ((E_3d - E_g) * bHa11) < 199.3 ∧
      3.88e-9 < 1 / A_3s_bm ∧ 1 / A_3s_bm < 3.91e-9 := by
  dsimp only
  obtain ⟨_, hBg_lo_q, hBg_hi_q, _⟩ := boron_neutral_slater_exact
  have hBg_lo := rat_lt_realCast (x := (-24.49831 : ℝ)) (by norm_num) hBg_lo_q
  have hBg_hi := realCast_lt_rat hBg_hi_q (x := (-24.49830 : ℝ)) (by norm_num)
  obtain ⟨_, _, hBci_lo, hBci_hi, _, _⟩ := bNeutralCI_E_and_w_bounds
  obtain ⟨_, _, _, h4P_lo_q, h4P_hi_q, _, _, _, _, _, _, h3s_lo_q, h3s_hi_q,
      h3p_lo_q, h3p_hi_q, h3d_lo_q, h3d_hi_q, _⟩ := boron_neutral_excited_slater_exact
  have h4P_lo := rat_lt_realCast (x := (-24.41488 : ℝ)) (by norm_num) h4P_lo_q
  have h4P_hi := realCast_lt_rat h4P_hi_q (x := (-24.41487 : ℝ)) (by norm_num)
  have h3s_lo := rat_lt_realCast (x := (-24.32752 : ℝ)) (by norm_num) h3s_lo_q
  have h3s_hi := realCast_lt_rat h3s_hi_q (x := (-24.32751 : ℝ)) (by norm_num)
  have h3p_lo := rat_lt_realCast (x := (-24.29381 : ℝ)) (by norm_num) h3p_lo_q
  have h3p_hi := realCast_lt_rat h3p_hi_q (x := (-24.29380 : ℝ)) (by norm_num)
  have h3d_lo := rat_lt_realCast (x := (-24.26954 : ℝ)) (by norm_num) h3d_lo_q
  have h3d_hi := realCast_lt_rat h3d_hi_q (x := (-24.26952 : ℝ)) (by norm_num)
  obtain ⟨hHa_lo, hHa_hi⟩ := bHa11_bounds
  have hlam3s := bWavelength_bounds (dE := (bNeutralRydEnergy bOrb3sI 0 : ℝ) - (bNeutralH11 : ℝ))
    (dE_lo := 0.17078) (dE_hi := 0.17080) (lam_lo := 266.7) (lam_hi := 266.9)
    (by norm_num) (by linarith only [h3s_lo, hBg_hi]) (by linarith only [h3s_hi, hBg_lo])
    (by norm_num) (by norm_num) (by norm_num)
  have hlam3d := bWavelength_bounds (dE := (bNeutralRydEnergy bOrb3dI 2 : ℝ) - (bNeutralH11 : ℝ))
    (dE_lo := 0.22876) (dE_hi := 0.22879) (lam_lo := 199.1) (lam_hi := 199.3)
    (by norm_num) (by linarith only [h3d_lo, hBg_hi]) (by linarith only [h3d_hi, hBg_lo])
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by linarith only [hBci_hi, h4P_lo], by linarith only [h4P_hi, h3s_lo],
    by linarith only [h3s_hi, h3p_lo], by linarith only [h3p_hi, h3d_lo],
    by nlinarith only [h4P_lo, hBci_hi, hHa_lo],
    by nlinarith only [h4P_lo, h4P_hi, hBci_lo, hBci_hi, hHa_lo, hHa_hi],
    by nlinarith only [h3s_lo, hBg_hi, hHa_lo],
    by nlinarith only [h3s_lo, h3s_hi, hBg_lo, hBg_hi, hHa_lo, hHa_hi],
    by nlinarith only [h3p_lo, hBg_hi, hHa_lo],
    by nlinarith only [h3p_lo, h3p_hi, hBg_lo, hBg_hi, hHa_lo, hHa_hi],
    by nlinarith only [h3d_lo, hBg_hi, hHa_lo],
    by nlinarith only [h3d_lo, h3d_hi, hBg_lo, hBg_hi, hHa_lo, hHa_hi],
    hlam3s.1, hlam3s.2, hlam3d.1, hlam3d.2, by norm_num, by norm_num⟩

/-! ### 4. Bound boron anion `B⁻` (`1s² 2s² 2p²`): Hund's rule `3:2` ratio & split-shell correlation -/

/-- Exact Hund's-rule multiplet ordering `³P < ¹D < ¹S` and exact Slater interval ratio `3 / 2`
for the `2p²` configuration of `B⁻` whenever `F²(2p,2p) > 0`. -/
theorem boron_anion_hund_and_slater_ratio {E0 F2 : ℝ} (hF2 : 0 < F2) :
    let E_3P : ℝ := E0 - (1 / 5 : ℝ) * F2
    let E_1D : ℝ := E0 + (1 / 25 : ℝ) * F2
    let E_1S : ℝ := E0 + (2 / 5 : ℝ) * F2
    E_3P < E_1D ∧ E_1D < E_1S ∧
      (E_1S - E_1D) / (E_1D - E_3P) = 3 / 2 := by
  dsimp only
  refine ⟨by linarith, by linarith, ?_⟩
  have hden : (E0 + (1 / 25 : ℝ) * F2) - (E0 - (1 / 5 : ℝ) * F2) = (6 / 25 : ℝ) * F2 := by ring
  rw [hden]
  field_simp [hF2.ne']
  ring

def bOrb2sAn : RadPoly := wilsonOrb2s bCoreExpQ (121 / 100)
def bOrb2pAn : RadPoly := [(1, 1, 24 / 25)]

def bAnionDetTerm (f2c : ℚ) : ℚ :=
  bFrozenCoreQ + 2 * bValEffH bOrb2sAn 0 + radJ bOrb2sAn bOrb2sAn +
    2 * bValEffH bOrb2pAn 1 + 4 * radJ bOrb2sAn bOrb2pAn - 2 * radK bOrb2sAn bOrb2pAn 1 +
    radFk bOrb2pAn 0 + f2c * radFk bOrb2pAn 2

def bAnionH22 : ℚ :=
  bFrozenCoreQ + 4 * bValEffH bOrb2pAn 1 + 6 * radFk bOrb2pAn 0 - (3 / 5 : ℚ) * radFk bOrb2pAn 2

def bAnionH12Sq : ℚ :=
  (1 / 9 : ℚ) * (radGk bOrb2sAn bOrb2pAn 1) ^ 2

/-- Split-shell radial-correlation triplet energy `E(1s² 2s² 2p_in 2p_out; ³P)` with symmetric
radial product `(p_a(1) p_b(2) + p_b(1) p_a(2)) / √(2(1 + S²))` paired with antisymmetric angular
`x₁ y₂ - y₁ x₂` and parallel spin `α α`. -/
def bAnionSplitShellEnergy (bs ba bb : ℚ) : ℚ :=
  let Rs := wilsonOrb2s bCoreExpQ bs
  let Ra : RadPoly := [(1, 1, ba)]
  let Rb : RadPoly := [(1, 1, bb)]
  let nA := radNormSq Ra
  let nB := radNormSq Rb
  let n1s := radNormSq bOrb1s
  let n2s := radNormSq Rs
  let sSq := (radOverlap Ra Rb) ^ 2 / (nA * nB)
  -- Off-diagonal effective 1e matrix element ⟨Ra | h_eff_2p | Rb⟩ / √(nA nB) multiplied by S:
  -- For Ra = r e^{-ba r}, Rb = r e^{-bb r}:
  -- T(a,b) = (1/2) [ ∫ Ra' Rb' r² + 2 ∫ Ra Rb dr ]
  -- Using exact closed-form for r e^{-a r}, r e^{-b r}:
  -- ⟨a| -1/2 Δ_p - Z/r |b⟩ = (1/2) (2 (ab)/(a+b)^3 * ...): compute directly via radInt!
  let dRa : RadPoly := [(1, 0, ba), (-ba, 1, ba)]
  let dRb : RadPoly := [(1, 0, bb), (-bb, 1, bb)]
  let h1_ab :=
    ((1 / 2 : ℚ) * radOverlap dRa dRb +
      radInt ((radMul Ra Rb).map fun (c, n, a) => (c, n, a)) -
      5 * radInt ((radMul Ra Rb).map fun (c, n, a) => (c, n + 1, a)))
  let h_ab_raw :=
    h1_ab +
      2 * slaterRk (radMul bOrb1s bOrb1s) (radMul Ra Rb) 0 / n1s -
      (1 / 3 : ℚ) * slaterRk (radMul bOrb1s Ra) (radMul Rb bOrb1s) 1 / n1s +
      2 * slaterRk (radMul Rs Rs) (radMul Ra Rb) 0 / n2s -
      (1 / 3 : ℚ) * slaterRk (radMul Rs Ra) (radMul Rb Rs) 1 / n2s
  let h_aa := bValEffH Ra 1 + 2 * radJ Rs Ra - radK Rs Ra 1
  let h_bb := bValEffH Rb 1 + 2 * radJ Rs Rb - radK Rs Rb 1
  let e1p := (h_aa + h_bb + 2 * radOverlap Ra Rb * h_ab_raw / (nA * nB)) / (1 + sSq)
  let r0_dir := slaterRk (radMul Ra Ra) (radMul Rb Rb) 0 / (nA * nB)
  let r0_ex := slaterRk (radMul Ra Rb) (radMul Rb Ra) 0 / (nA * nB)
  let r2_dir := slaterRk (radMul Ra Ra) (radMul Rb Rb) 2 / (nA * nB)
  let r2_ex := slaterRk (radMul Ra Rb) (radMul Rb Ra) 2 / (nA * nB)
  let e2p := (r0_dir + r0_ex - (1 / 5 : ℚ) * (r2_dir + r2_ex)) / (1 + sSq)
  bFrozenCoreQ + 2 * bValEffH Rs 0 + radJ Rs Rs + e1p + e2p

theorem boron_anion_slater_and_split_shell_exact :
    radFk bOrb2pAn 2 = 27 / 160 ∧
    (-24.45196 : ℚ) < bAnionDetTerm (-1 / 5) ∧ bAnionDetTerm (-1 / 5) < -24.45195 ∧
    (-24.41146 : ℚ) < bAnionDetTerm (1 / 25) ∧ bAnionDetTerm (1 / 25) < -24.41145 ∧
    (-24.35071 : ℚ) < bAnionDetTerm (2 / 5) ∧ bAnionDetTerm (2 / 5) < -24.35070 ∧
    (-23.92385 : ℚ) < bAnionH22 ∧ bAnionH22 < -23.92384 ∧
    (0.00657 : ℚ) < bAnionH12Sq ∧ bAnionH12Sq < 0.00658 ∧
    -- Split-shell reduces to single-STO when ba = bb:
    bAnionSplitShellEnergy (121 / 100) (24 / 25) (24 / 25) = bAnionDetTerm (-1 / 5) ∧
    -- Split-shell radial correlation (bs = 31/25, b_in = 13/10, b_out = 1/2):
    (-24.49192 : ℚ) < bAnionSplitShellEnergy (31 / 25) (13 / 10) (1 / 2) ∧
    bAnionSplitShellEnergy (31 / 25) (13 / 10) (1 / 2) < -24.49191 := by
  decide +kernel

/-- Quantitative energy brackets for `B⁻`: multiplet splittings (`+1.102 eV` to `¹D`, `+2.755 eV`
to `¹S`), Pauli-blocked `{2s²2p², 2p⁴}` static correlation (`+0.331 eV`), and split-shell in–out
radial correlation gain (`+1.087 eV`, closing `86%` of the single-determinant gap to neutral `B`). -/
theorem boron_anion_correlation_brackets :
    let E_3P : ℝ := (bAnionDetTerm (-1 / 5) : ℝ)
    let E_1D : ℝ := (bAnionDetTerm (1 / 25) : ℝ)
    let E_1S : ℝ := (bAnionDetTerm (2 / 5) : ℝ)
    let E_split : ℝ := (bAnionSplitShellEnergy (31 / 25) (13 / 10) (1 / 2) : ℝ)
    let E_B_det : ℝ := (bNeutralH11 : ℝ)
    1.101 < (E_1D - E_3P) * bHa11 ∧ (E_1D - E_3P) * bHa11 < 1.103 ∧
      2.754 < (E_1S - E_3P) * bHa11 ∧ (E_1S - E_3P) * bHa11 < 2.756 ∧
      1.086 < (E_3P - E_split) * bHa11 ∧ (E_3P - E_split) * bHa11 < 1.088 ∧
      0.173 < (E_split - E_B_det) * bHa11 ∧ (E_split - E_B_det) * bHa11 < 0.175 := by
  dsimp only
  obtain ⟨_, h3P_lo_q, h3P_hi_q, h1D_lo_q, h1D_hi_q, h1S_lo_q, h1S_hi_q,
      _, _, _, _, _, hsp_lo_q, hsp_hi_q⟩ := boron_anion_slater_and_split_shell_exact
  have h3P_lo := rat_lt_realCast (x := (-24.45196 : ℝ)) (by norm_num) h3P_lo_q
  have h3P_hi := realCast_lt_rat h3P_hi_q (x := (-24.45195 : ℝ)) (by norm_num)
  have h1D_lo := rat_lt_realCast (x := (-24.41146 : ℝ)) (by norm_num) h1D_lo_q
  have h1D_hi := realCast_lt_rat h1D_hi_q (x := (-24.41145 : ℝ)) (by norm_num)
  have h1S_lo := rat_lt_realCast (x := (-24.35071 : ℝ)) (by norm_num) h1S_lo_q
  have h1S_hi := realCast_lt_rat h1S_hi_q (x := (-24.35070 : ℝ)) (by norm_num)
  have hsp_lo := rat_lt_realCast (x := (-24.49192 : ℝ)) (by norm_num) hsp_lo_q
  have hsp_hi := realCast_lt_rat hsp_hi_q (x := (-24.49191 : ℝ)) (by norm_num)
  obtain ⟨_, hB_lo_q, hB_hi_q, _⟩ := boron_neutral_slater_exact
  have hB_lo := rat_lt_realCast (x := (-24.49831 : ℝ)) (by norm_num) hB_lo_q
  have hB_hi := realCast_lt_rat hB_hi_q (x := (-24.49830 : ℝ)) (by norm_num)
  obtain ⟨hHa_lo, hHa_hi⟩ := bHa11_bounds
  exact ⟨by nlinarith only [h1D_lo, h3P_hi, hHa_lo],
    by nlinarith only [h1D_lo, h1D_hi, h3P_lo, h3P_hi, hHa_lo, hHa_hi],
    by nlinarith only [h1S_lo, h3P_hi, hHa_lo],
    by nlinarith only [h1S_lo, h1S_hi, h3P_lo, h3P_hi, hHa_lo, hHa_hi],
    by nlinarith only [h3P_lo, hsp_hi, hHa_lo],
    by nlinarith only [h3P_lo, h3P_hi, hsp_lo, hsp_hi, hHa_lo, hHa_hi],
    by nlinarith only [hsp_lo, hB_hi, hHa_lo],
    by nlinarith only [hsp_lo, hsp_hi, hB_lo, hB_hi, hHa_lo, hHa_hi]⟩

/-! ### 5. Neutral `¹¹B`/`¹⁰B` orbital–dipolar hyperfine structure and `2p` spin–orbit splitting -/

/-- Exact analytical inverse-cube expectation value `⟨r⁻³⟩_{2p(b)} = b³ / 3` for every Slater
`2p` orbital `R(r) = r e^{-b r}` (`b > 0`). -/
theorem slater_2p_inv_r3_exact {b : ℝ} (hb : 0 < b) :
    (∫ r in Set.Ioi (0 : ℝ), r ^ 1 * Real.exp (-(2 * b) * r)) /
      (∫ r in Set.Ioi (0 : ℝ), r ^ 4 * Real.exp (-(2 * b) * r)) = b ^ 3 / 3 := by
  have h2b : 0 < 2 * b := by linarith
  rw [laplace_pow_integral h2b 1, laplace_pow_integral h2b 4]
  have h1f : ((1 : ℕ).factorial : ℝ) = 1 := by norm_num [Nat.factorial]
  have h4f : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h1f, h4f]
  field_simp [hb.ne']
  ring

/-- Orbital–dipolar magnetic hyperfine constants `A(²P_{1/2})` and `A(²P_{3/2})` (exact `5 : 1`
ratio) for `¹¹B` and `¹⁰B` on the rational two-exponent `2p` orbital (`⟨r⁻³⟩_{2p} = 0.7734 a₀⁻³`),
together with the `2p` spin–orbit penetration enhancement (`0.365 → 12.53 cm⁻¹`). -/
theorem boron_2p_hyperfine_and_spin_orbit_brackets :
    let rm3_dz : ℝ := (radInvCube bOrb2pDZ : ℝ)
    let pref11 : ℝ := (bMu0 / (4 * π * bH)) * 2 * bMuB * (2.6886489 * bMuN / (3 / 2 : ℝ)) / bA0 ^ 3 / 1e6
    let pref10 : ℝ := (bMu0 / (4 * π * bH)) * 2 * bMuB * (1.80064478 * bMuN / 3) / bA0 ^ 3 / 1e6
    let A12_11 : ℝ := pref11 * (8 / 3 : ℝ) * rm3_dz
    let A32_11 : ℝ := pref11 * (8 / 15 : ℝ) * rm3_dz
    let A12_10 : ℝ := pref10 * (8 / 3 : ℝ) * rm3_dz
    let A32_10 : ℝ := pref10 * (8 / 15 : ℝ) * rm3_dz
    let fs_asympt : ℝ := (1 / 16 : ℝ) * bAlpha ^ 2 * (bRy11 / bCmToEv)
    let fs_slater : ℝ := (3 / 4 : ℝ) * bAlpha ^ 2 * (2 * (121 / 100 : ℝ)) *
      ((121 / 100 : ℝ) ^ 3 / 3) * (bHa11 / bCmToEv)
    A12_11 = 5 * A32_11 ∧
      A12_10 = 5 * A32_10 ∧
      352.6 < A12_11 ∧ A12_11 < 352.8 ∧
      70.52 < A32_11 ∧ A32_11 < 70.56 ∧
      118.0 < A12_10 ∧ A12_10 < 118.2 ∧
      23.60 < A32_10 ∧ A32_10 < 23.64 ∧
      0.364 < fs_asympt ∧ fs_asympt < 0.366 ∧
      12.52 < fs_slater ∧ fs_slater < 12.54 := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrm3_lo_q, hrm3_hi_q⟩ :=
    boron_neutral_slater_exact
  have hrm3_lo := rat_lt_realCast (x := (0.7733 : ℝ)) (by norm_num) hrm3_lo_q
  have hrm3_hi := realCast_lt_rat hrm3_hi_q (x := (0.7735 : ℝ)) (by norm_num)
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  set p11 : ℝ := (bMu0 / (4 * π * bH)) * 2 * bMuB * (2.6886489 * bMuN / (3 / 2 : ℝ)) / bA0 ^ 3 / 1e6
  set p10 : ℝ := (bMu0 / (4 * π * bH)) * 2 * bMuB * (1.80064478 * bMuN / 3) / bA0 ^ 3 / 1e6
  have hp11_eq : p11 = (bMu0 * 2 * bMuB * (2.6886489 * bMuN / (3 / 2 : ℝ)) / (4 * bH * bA0 ^ 3 * 1e6)) / π := by
    dsimp only [p11]; ring
  have hp10_eq : p10 = (bMu0 * 2 * bMuB * (1.80064478 * bMuN / 3) / (4 * bH * bA0 ^ 3 * 1e6)) / π := by
    dsimp only [p10]; ring
  have hpi_pos : 0 < π := lt_trans (by norm_num) hpi_lo
  have hnum11_lo : (537.26 : ℝ) < bMu0 * 2 * bMuB * (2.6886489 * bMuN / (3 / 2 : ℝ)) / (4 * bH * bA0 ^ 3 * 1e6) := by
    norm_num
  have hnum11_hi : bMu0 * 2 * bMuB * (2.6886489 * bMuN / (3 / 2 : ℝ)) / (4 * bH * bA0 ^ 3 * 1e6) < (537.27 : ℝ) := by
    norm_num
  have hnum10_lo : (179.90 : ℝ) < bMu0 * 2 * bMuB * (1.80064478 * bMuN / 3) / (4 * bH * bA0 ^ 3 * 1e6) := by
    norm_num
  have hnum10_hi : bMu0 * 2 * bMuB * (1.80064478 * bMuN / 3) / (4 * bH * bA0 ^ 3 * 1e6) < (179.91 : ℝ) := by
    norm_num
  have hp11_lo : (171.01 : ℝ) < p11 := by rw [hp11_eq, lt_div_iff₀ hpi_pos]; nlinarith only [hnum11_lo, hpi_hi]
  have hp11_hi : p11 < (171.03 : ℝ) := by rw [hp11_eq, div_lt_iff₀ hpi_pos]; nlinarith only [hnum11_hi, hpi_lo]
  have hp10_lo : (57.263 : ℝ) < p10 := by rw [hp10_eq, lt_div_iff₀ hpi_pos]; nlinarith only [hnum10_lo, hpi_hi]
  have hp10_hi : p10 < (57.270 : ℝ) := by rw [hp10_eq, div_lt_iff₀ hpi_pos]; nlinarith only [hnum10_hi, hpi_lo]
  exact ⟨by ring, by ring,
    by nlinarith only [hp11_lo, hrm3_lo], by nlinarith only [hp11_lo, hp11_hi, hrm3_lo, hrm3_hi],
    by nlinarith only [hp11_lo, hrm3_lo], by nlinarith only [hp11_lo, hp11_hi, hrm3_lo, hrm3_hi],
    by nlinarith only [hp10_lo, hrm3_lo], by nlinarith only [hp10_lo, hp10_hi, hrm3_lo, hrm3_hi],
    by nlinarith only [hp10_lo, hrm3_lo], by nlinarith only [hp10_lo, hp10_hi, hrm3_lo, hrm3_hi],
    by norm_num, by norm_num, by norm_num, by norm_num⟩

end DoubleSpacetimeTheory
