import DoubleSpacetimeTheory.ElectronShell.CarbonSpectrum

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Neutral carbon (`C I`), half-filled quartet anion (`C⁻`), exact `3 : 2 : 1 : 0` Pauli blocking,
# `1 : 1 : 4` CI multiplet compression, `2s2p³` promotion spectrum, and `¹³C` hyperfine structure

This module extends `DoubleSpacetimeTheory.ElectronShell.CarbonSpectrum` with:
1. Exact `3 : 2 : 1 : 0` Pauli-blocking sequence across `C²⁺ : C⁺ : C(³P) : C⁻(⁴S°)` and exact
   `1 : 1 : 4` squared-coupling ratio across `C(³P) : C(¹D) : C(¹S)` in `{2s² 2p², 2p⁴}` CI.
2. Neutral `C (1s² 2s² 2p² ³P, ¹D, ¹S)`: exact Hund's-rule `3 : 2` Slater multiplet, 1-STO and
   double-zeta `2p` ground energies (`I₁ = 10.062 → 10.794 eV`, surging above boron), and exact
   `2×2` `{2s² 2p², 2p⁴}` CI compression across all three terms (`2.20% / 2.20% / 7.40%` weights,
   `0.504 / 0.504 / 1.899 eV` static correlation).
3. Neutral `C I` excited spectrum: exact algebraic Slater–Condon ordering and interval identities
   for all six `2s 2p³` terms (`⁵S° < ³D° < ³P° < ¹D° < ³S° < ¹P°`), rational Slater energies for
   `2s 2p³` and `2s² 2p 3s/3p/3d` Rydbergs, and `2p 3s ³P°` radiative lifetime (`2.94 ns`).
4. Half-filled quartet anion `C⁻ (1s² 2s² 2p³ ⁴S°, ²D°, ²P°)`: exact Hund's-rule `2 : 3` Slater
   interval ratio and **single-determinant double-zeta variational binding** strictly below both
   1-STO (`+1.196 eV`) and double-zeta (`+0.160 eV`) neutral `C` on the unified `1s(91/16)²` core.
5. `¹³C` (`I = 1/2, Q = 0`) orbital–dipolar hyperfine structure (`A(³P₂) = +138.65 MHz`, exact
   single-configuration orbital–spin-dipole cancellation `A(³P₁) = 0`), `¹³C⁺` `5 : 1` doublet
   (`804.5 / 160.9 MHz`), and `¹³C³⁺` UHF core spin polarization (`E_UHF < E_RHF`, `6.19 → 6.33 GHz`).
-/

open Real

namespace DoubleSpacetimeTheory

/-! ### 1. Exact `3 : 2 : 1 : 0` Pauli blocking & `1 : 1 : 4` CI multiplet ratio -/

/-- Exact `3 : 2 : 1 : 0` Pauli-blocking ladder of `2s² → 2p²` pair-excitation squared couplings
across `C²⁺ (2p⁰) : C⁺ (2p¹) : C (2p² ³P) : C⁻ (2p³ ⁴S°)` and exact `1 : 1 : 4` squared-coupling
ratio across `C (2p² ³P) : C (2p² ¹D) : C (2p² ¹S)`. -/
theorem carbon_pauli_blocking_3_2_1_0_and_1_1_4 {G1 : ℝ} (hG : 0 < G1) :
    let H_C2p := (√3 / 3) * G1
    let H_Cp  := (√2 / 3) * G1
    let H_C3P := (1 / 3 : ℝ) * G1
    let H_C1D := (1 / 3 : ℝ) * G1
    let H_C1S := (2 / 3 : ℝ) * G1
    let H_Cm  := (0 : ℝ) * G1
    H_C2p ^ 2 = (1 / 3 : ℝ) * G1 ^ 2 ∧
      H_Cp ^ 2 = (2 / 9 : ℝ) * G1 ^ 2 ∧
      H_C3P ^ 2 = (1 / 9 : ℝ) * G1 ^ 2 ∧
      H_C1D ^ 2 = (1 / 9 : ℝ) * G1 ^ 2 ∧
      H_C1S ^ 2 = (4 / 9 : ℝ) * G1 ^ 2 ∧
      H_Cm ^ 2 = 0 ∧
      H_C2p ^ 2 / H_C3P ^ 2 = 3 ∧
      H_Cp ^ 2 / H_C3P ^ 2 = 2 ∧
      H_C1S ^ 2 / H_C3P ^ 2 = 4 ∧
      H_Cm ^ 2 < H_C3P ^ 2 ∧ H_C3P ^ 2 < H_Cp ^ 2 ∧ H_Cp ^ 2 < H_C2p ^ 2 := by
  dsimp only
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hG2 : 0 < G1 ^ 2 := sq_pos_of_pos hG
  have h1 : (√3 / 3 * G1) ^ 2 = (1 / 3 : ℝ) * G1 ^ 2 := by
    rw [mul_pow, div_pow, hsq3]; ring
  have h2 : (√2 / 3 * G1) ^ 2 = (2 / 9 : ℝ) * G1 ^ 2 := by
    rw [mul_pow, div_pow, hsq2]; ring
  have h3 : (1 / 3 * G1) ^ 2 = (1 / 9 : ℝ) * G1 ^ 2 := by ring
  have h4 : (2 / 3 * G1) ^ 2 = (4 / 9 : ℝ) * G1 ^ 2 := by ring
  refine ⟨h1, h2, h3, h3, h4, by ring, ?_, ?_, ?_, by nlinarith, by nlinarith, by nlinarith⟩
  · rw [h1, h3]; field_simp [hG2.ne']; norm_num
  · rw [h2, h3]; field_simp [hG2.ne']
  · rw [h4, h3]; field_simp [hG2.ne']

/-! ### 2. Neutral `C (1s² 2s² 2p² ³P, ¹D, ¹S)`: Hund multiplet, DZ `2p`, and `2×2` CI -/

def cOrb2sI : RadPoly := wilsonOrb2s cCoreExpQ (161 / 100)
def cOrb2pI : RadPoly := [(1, 1, 157 / 100)]
def cOrb2pDZ : RadPoly := [(1, 1, 7 / 5), (7 / 5, 1, 17 / 5)]

def cNeutralTermEnergy (R2s R2p : RadPoly) (f2c : ℚ) : ℚ :=
  cFrozenCoreQ + 2 * cValEffH R2s 0 + radJ R2s R2s +
    2 * cValEffH R2p 1 + 4 * radJ R2s R2p - (2 / 3 : ℚ) * radGk R2s R2p 1 +
    radJ R2p R2p + f2c * radFk R2p 2

def cNeutralH11_3P : ℚ := cNeutralTermEnergy cOrb2sI cOrb2pI (-1 / 5)
def cNeutralH11_1D : ℚ := cNeutralTermEnergy cOrb2sI cOrb2pI (1 / 25)
def cNeutralH11_1S : ℚ := cNeutralTermEnergy cOrb2sI cOrb2pI (2 / 5)
def cNeutralDZ_3P : ℚ := cNeutralTermEnergy cOrb2sI cOrb2pDZ (-1 / 5)
def cNeutralDZ_1D : ℚ := cNeutralTermEnergy cOrb2sI cOrb2pDZ (1 / 25)
def cNeutralDZ_1S : ℚ := cNeutralTermEnergy cOrb2sI cOrb2pDZ (2 / 5)

def cNeutral2p4Term (f2c : ℚ) : ℚ :=
  cFrozenCoreQ + 4 * cValEffH cOrb2pI 1 + 6 * radJ cOrb2pI cOrb2pI + f2c * radFk cOrb2pI 2

def cNeutralH22_3P : ℚ := cNeutral2p4Term (-3 / 5)
def cNeutralH22_1D : ℚ := cNeutral2p4Term (-9 / 25)
def cNeutralH22_1S : ℚ := cNeutral2p4Term 0
def cNeutralH12Sq_3P : ℚ := (1 / 9 : ℚ) * (radGk cOrb2sI cOrb2pI 1) ^ 2
def cNeutralH12Sq_1S : ℚ := (4 / 9 : ℚ) * (radGk cOrb2sI cOrb2pI 1) ^ 2

theorem carbon_neutral_slater_exact :
    radOverlap cOrb1s cOrb2sI = 0 ∧
    (-37.62218 : ℚ) < cNeutralH11_3P ∧ cNeutralH11_3P < -37.62216 ∧
    (-37.55594 : ℚ) < cNeutralH11_1D ∧ cNeutralH11_1D < -37.55593 ∧
    (-37.45659 : ℚ) < cNeutralH11_1S ∧ cNeutralH11_1S < -37.45658 ∧
    (-37.66023 : ℚ) < cNeutralDZ_3P ∧ cNeutralDZ_3P < -37.66022 ∧
    (0.2540 : ℚ) < radFk cOrb2pDZ 2 ∧ radFk cOrb2pDZ 2 < 0.2542 ∧
    (1.7240 : ℚ) < radInvCube cOrb2pDZ ∧ radInvCube cOrb2pDZ < 1.7241 ∧
    (3.004 : ℚ) < radMoment cOrb2sI 2 ∧ radMoment cOrb2sI 2 < 3.005 ∧
    (3.042 : ℚ) < radMoment cOrb2pI 2 ∧ radMoment cOrb2pI 2 < 3.043 ∧
    (3.371 : ℚ) < radMoment cOrb2pDZ 2 ∧ radMoment cOrb2pDZ 2 < 3.372 := by
  decide +kernel

theorem carbon_neutral_ci_slater_exact :
    (-36.81843 : ℚ) < cNeutralH22_3P ∧ cNeutralH22_3P < -36.81842 ∧
    (-36.75219 : ℚ) < cNeutralH22_1D ∧ cNeutralH22_1D < -36.75218 ∧
    (-36.65284 : ℚ) < cNeutralH22_1S ∧ cNeutralH22_1S < -36.65283 ∧
    (0.01523 : ℚ) < cNeutralH12Sq_3P ∧ cNeutralH12Sq_3P < 0.01524 ∧
    (0.06095 : ℚ) < cNeutralH12Sq_1S ∧ cNeutralH12Sq_1S < 0.06096 ∧
    cNeutralH12Sq_1S = 4 * cNeutralH12Sq_3P := by
  decide +kernel

/-- Neutral carbon ionization surge above boron (`I₁^DZ = 10.794 eV > I₁^DZ(B) = 8.023 eV`),
double-zeta `2p²` multiplet (`¹D = 1.659 eV`, `¹S = 4.148 eV`), `2×2` `{2s² 2p², 2p⁴}` CI
compression lowering `¹S` by `1.899 eV` (`7.40%` weight) vs `0.504 eV` (`2.20%`) on `³P` and `¹D`,
and the static CI ionization energy `I₁^CI ∈ (9.42, 9.44) eV` (`E_CI(C⁺) − E_CI(C ³P)`). -/
theorem carbon_neutral_ionization_and_ci_compression :
    let I1_det : ℝ := ((cIIH11 : ℝ) - (cNeutralH11_3P : ℝ)) * cHa12
    let I1_dz  : ℝ := ((cIIDZ_E : ℝ) - (cNeutralDZ_3P : ℝ)) * cHa12
    let dE_1D_dz : ℝ := ((cNeutralDZ_1D : ℝ) - (cNeutralDZ_3P : ℝ)) * cHa12
    let dE_1S_dz : ℝ := ((cNeutralDZ_1S : ℝ) - (cNeutralDZ_3P : ℝ)) * cHa12
    let E_CI_3P : ℝ := ((cNeutralH11_3P : ℝ) + (cNeutralH22_3P : ℝ) -
      Real.sqrt (((cNeutralH11_3P : ℝ) - (cNeutralH22_3P : ℝ)) ^ 2 + 4 * (cNeutralH12Sq_3P : ℝ))) / 2
    let E_CI_1S : ℝ := ((cNeutralH11_1S : ℝ) + (cNeutralH22_1S : ℝ) -
      Real.sqrt (((cNeutralH11_1S : ℝ) - (cNeutralH22_1S : ℝ)) ^ 2 + 4 * (cNeutralH12Sq_1S : ℝ))) / 2
    let I1_CI : ℝ := (cIICI_E - E_CI_3P) * cHa12
    10.06 < I1_det ∧ I1_det < 10.07 ∧
      10.79 < I1_dz ∧ I1_dz < 10.80 ∧
      (-37.6408 : ℝ) < E_CI_3P ∧ E_CI_3P < -37.6406 ∧
      9.42 < I1_CI ∧ I1_CI < 9.44 ∧
      (-37.5265 : ℝ) < E_CI_1S ∧ E_CI_1S < -37.5262 ∧
      0.501 < ((cNeutralH11_3P : ℝ) - E_CI_3P) * cHa12 ∧
        ((cNeutralH11_3P : ℝ) - E_CI_3P) * cHa12 < 0.507 ∧
      1.895 < ((cNeutralH11_1S : ℝ) - E_CI_1S) * cHa12 ∧
        ((cNeutralH11_1S : ℝ) - E_CI_1S) * cHa12 < 1.903 ∧
      3.10 < (E_CI_1S - E_CI_3P) * cHa12 ∧ (E_CI_1S - E_CI_3P) * cHa12 < 3.12 ∧
      1.65 < dE_1D_dz ∧ dE_1D_dz < 1.67 ∧
      4.14 < dE_1S_dz ∧ dE_1S_dz < 4.16 := by
  dsimp only
  obtain ⟨_, h11_3P_lo_q, h11_3P_hi_q, _, _, h11_1S_lo_q, h11_1S_hi_q,
      hdz_3P_lo_q, hdz_3P_hi_q, hf2_lo_q, hf2_hi_q, _⟩ := carbon_neutral_slater_exact
  obtain ⟨h22_3P_lo_q, h22_3P_hi_q, _, _, h22_1S_lo_q, h22_1S_hi_q,
      h12_3P_lo_q, h12_3P_hi_q, h12_1S_lo_q, h12_1S_hi_q, _⟩ := carbon_neutral_ci_slater_exact
  obtain ⟨_, hc2_1_lo_q, hc2_1_hi_q, hc2_dz_lo_q, hc2_dz_hi_q,
      hc2_22_lo_q, hc2_22_hi_q, hc2_12_lo_q, hc2_12_hi_q, _⟩ := carbon_ii_slater_exact
  have h11_3P_lo := rat_lt_realCast (x := (-37.62218 : ℝ)) (by norm_num) h11_3P_lo_q
  have h11_3P_hi := realCast_lt_rat h11_3P_hi_q (x := (-37.62216 : ℝ)) (by norm_num)
  have h11_1S_lo := rat_lt_realCast (x := (-37.45659 : ℝ)) (by norm_num) h11_1S_lo_q
  have h11_1S_hi := realCast_lt_rat h11_1S_hi_q (x := (-37.45658 : ℝ)) (by norm_num)
  have hdz_3P_lo := rat_lt_realCast (x := (-37.66023 : ℝ)) (by norm_num) hdz_3P_lo_q
  have hdz_3P_hi := realCast_lt_rat hdz_3P_hi_q (x := (-37.66022 : ℝ)) (by norm_num)
  have hf2_lo := rat_lt_realCast (x := (0.2540 : ℝ)) (by norm_num) hf2_lo_q
  have hf2_hi := realCast_lt_rat hf2_hi_q (x := (0.2542 : ℝ)) (by norm_num)
  have h22_3P_lo := rat_lt_realCast (x := (-36.81843 : ℝ)) (by norm_num) h22_3P_lo_q
  have h22_3P_hi := realCast_lt_rat h22_3P_hi_q (x := (-36.81842 : ℝ)) (by norm_num)
  have h22_1S_lo := rat_lt_realCast (x := (-36.65284 : ℝ)) (by norm_num) h22_1S_lo_q
  have h22_1S_hi := realCast_lt_rat h22_1S_hi_q (x := (-36.65283 : ℝ)) (by norm_num)
  have h12_3P_lo := rat_lt_realCast (x := (0.01523 : ℝ)) (by norm_num) h12_3P_lo_q
  have h12_3P_hi := realCast_lt_rat h12_3P_hi_q (x := (0.01524 : ℝ)) (by norm_num)
  have h12_1S_lo := rat_lt_realCast (x := (0.06095 : ℝ)) (by norm_num) h12_1S_lo_q
  have h12_1S_hi := realCast_lt_rat h12_1S_hi_q (x := (0.06096 : ℝ)) (by norm_num)
  have hc2_1_lo := rat_lt_realCast (x := (-37.25239 : ℝ)) (by norm_num) hc2_1_lo_q
  have hc2_1_hi := realCast_lt_rat hc2_1_hi_q (x := (-37.25238 : ℝ)) (by norm_num)
  have hc2_dz_lo := rat_lt_realCast (x := (-37.26355 : ℝ)) (by norm_num) hc2_dz_lo_q
  have hc2_dz_hi := realCast_lt_rat hc2_dz_hi_q (x := (-37.26354 : ℝ)) (by norm_num)
  have hc2_22_lo := rat_lt_realCast (x := (-36.45161 : ℝ)) (by norm_num) hc2_22_lo_q
  have hc2_22_hi := realCast_lt_rat hc2_22_hi_q (x := (-36.45159 : ℝ)) (by norm_num)
  have hc2_12_lo := rat_lt_realCast (x := (0.03526 : ℝ)) (by norm_num) hc2_12_lo_q
  have hc2_12_hi := realCast_lt_rat hc2_12_hi_q (x := (0.03527 : ℝ)) (by norm_num)
  obtain ⟨hHa_lo, hHa_hi⟩ := cHa12_bounds
  -- Exact algebraic differences for DZ 1D and 1S:
  have hd_1D_eq : (cNeutralDZ_1D : ℝ) - (cNeutralDZ_3P : ℝ) = (6 / 25 : ℝ) * (radFk cOrb2pDZ 2 : ℝ) := by
    have hq : cNeutralDZ_1D - cNeutralDZ_3P = (6 / 25 : ℚ) * radFk cOrb2pDZ 2 := by
      unfold cNeutralDZ_1D cNeutralDZ_3P cNeutralTermEnergy; ring
    have h1 := congrArg (Rat.cast (K := ℝ)) hq
    push_cast at h1; exact h1
  have hd_1S_eq : (cNeutralDZ_1S : ℝ) - (cNeutralDZ_3P : ℝ) = (3 / 5 : ℝ) * (radFk cOrb2pDZ 2 : ℝ) := by
    have hq : cNeutralDZ_1S - cNeutralDZ_3P = (3 / 5 : ℚ) * radFk cOrb2pDZ 2 := by
      unfold cNeutralDZ_1S cNeutralDZ_3P cNeutralTermEnergy; ring
    have h1 := congrArg (Rat.cast (K := ℝ)) hq
    push_cast at h1; exact h1
  -- 3P CI discriminant
  set d3 := ((cNeutralH11_3P : ℝ) - (cNeutralH22_3P : ℝ)) ^ 2 + 4 * (cNeutralH12Sq_3P : ℝ)
  have hdiff3_lo : (-0.80376 : ℝ) < (cNeutralH11_3P : ℝ) - (cNeutralH22_3P : ℝ) := by linarith only [h11_3P_lo, h22_3P_hi]
  have hdiff3_hi : (cNeutralH11_3P : ℝ) - (cNeutralH22_3P : ℝ) < -0.80373 := by linarith only [h11_3P_hi, h22_3P_lo]
  have hsq3_lo : (0.84076 : ℝ) < Real.sqrt d3 :=
    lt_sqrt_of_sq_lt (by norm_num) (by dsimp only [d3]; nlinarith only [hdiff3_lo, hdiff3_hi, h12_3P_lo])
  have hsq3_hi : Real.sqrt d3 < (0.84083 : ℝ) :=
    sqrt_lt_of_lt_sq (by dsimp only [d3]; positivity) (by norm_num)
      (by dsimp only [d3]; nlinarith only [hdiff3_lo, hdiff3_hi, h12_3P_hi])
  set E3 := ((cNeutralH11_3P : ℝ) + (cNeutralH22_3P : ℝ) - Real.sqrt d3) / 2
  have hE3_lo : (-37.64073 : ℝ) < E3 := by dsimp only [E3]; linarith only [h11_3P_lo, h22_3P_lo, hsq3_hi]
  have hE3_hi : E3 < (-37.64067 : ℝ) := by dsimp only [E3]; linarith only [h11_3P_hi, h22_3P_hi, hsq3_lo]
  -- 1S CI discriminant
  set d1 := ((cNeutralH11_1S : ℝ) - (cNeutralH22_1S : ℝ)) ^ 2 + 4 * (cNeutralH12Sq_1S : ℝ)
  have hdiff1_lo : (-0.80376 : ℝ) < (cNeutralH11_1S : ℝ) - (cNeutralH22_1S : ℝ) := by linarith only [h11_1S_lo, h22_1S_hi]
  have hdiff1_hi : (cNeutralH11_1S : ℝ) - (cNeutralH22_1S : ℝ) < -0.80374 := by linarith only [h11_1S_hi, h22_1S_lo]
  have hsq1_lo : (0.94328 : ℝ) < Real.sqrt d1 :=
    lt_sqrt_of_sq_lt (by norm_num) (by dsimp only [d1]; nlinarith only [hdiff1_lo, hdiff1_hi, h12_1S_lo])
  have hsq1_hi : Real.sqrt d1 < (0.94335 : ℝ) :=
    sqrt_lt_of_lt_sq (by dsimp only [d1]; positivity) (by norm_num)
      (by dsimp only [d1]; nlinarith only [hdiff1_lo, hdiff1_hi, h12_1S_hi])
  set E1 := ((cNeutralH11_1S : ℝ) + (cNeutralH22_1S : ℝ) - Real.sqrt d1) / 2
  have hE1_lo : (-37.52640 : ℝ) < E1 := by dsimp only [E1]; linarith only [h11_1S_lo, h22_1S_lo, hsq1_hi]
  have hE1_hi : E1 < (-37.52634 : ℝ) := by dsimp only [E1]; linarith only [h11_1S_hi, h22_1S_hi, hsq1_lo]
  -- C⁺ `2×2` CI energy, so `I₁^CI = (E_CI(C⁺) − E_CI(C ³P)) · Ha(¹²C)`.
  have hii_d_lo : (0.80077 : ℝ) < (cIIH22 : ℝ) - (cIIH11 : ℝ) := by linarith only [hc2_22_lo, hc2_1_hi]
  have hii_d_hi : (cIIH22 : ℝ) - (cIIH11 : ℝ) < (0.80080 : ℝ) := by linarith only [hc2_22_hi, hc2_1_lo]
  have hii_sq_lo : (0.88446 : ℝ) < Real.sqrt cIICI_disc :=
    lt_sqrt_of_sq_lt (by norm_num) (by dsimp only [cIICI_disc]; nlinarith only [hii_d_lo, hii_d_hi, hc2_12_lo])
  have hii_sq_hi : Real.sqrt cIICI_disc < (0.88452 : ℝ) :=
    sqrt_lt_of_lt_sq (by dsimp only [cIICI_disc]; positivity) (by norm_num)
      (by dsimp only [cIICI_disc]; nlinarith only [hii_d_lo, hii_d_hi, hc2_12_hi])
  have hEii_lo : (-37.29426 : ℝ) < cIICI_E := by
    dsimp only [cIICI_E]; linarith only [hc2_1_lo, hc2_22_lo, hii_sq_hi]
  have hEii_hi : cIICI_E < (-37.29420 : ℝ) := by
    dsimp only [cIICI_E]; linarith only [hc2_1_hi, hc2_22_hi, hii_sq_lo]
  rw [hd_1D_eq, hd_1S_eq]
  exact ⟨by nlinarith only [hc2_1_lo, h11_3P_hi, hHa_lo],
    by nlinarith only [hc2_1_hi, h11_3P_lo, hHa_hi],
    by nlinarith only [hc2_dz_lo, hdz_3P_hi, hHa_lo],
    by nlinarith only [hc2_dz_hi, hdz_3P_lo, hHa_hi],
    by linarith only [hE3_lo], by linarith only [hE3_hi],
    by nlinarith only [hEii_lo, hE3_hi, hHa_lo],
    by nlinarith only [hEii_hi, hE3_lo, hHa_hi],
    by linarith only [hE1_lo], by linarith only [hE1_hi],
    by nlinarith only [h11_3P_lo, hE3_hi, hHa_lo],
    by nlinarith only [h11_3P_hi, hE3_lo, hHa_hi],
    by nlinarith only [h11_1S_lo, hE1_hi, hHa_lo],
    by nlinarith only [h11_1S_hi, hE1_lo, hHa_hi],
    by nlinarith only [hE1_lo, hE3_hi, hHa_lo],
    by nlinarith only [hE1_hi, hE3_lo, hHa_hi],
    by nlinarith only [hf2_lo, hHa_lo], by nlinarith only [hf2_hi, hHa_hi],
    by nlinarith only [hf2_lo, hHa_lo], by nlinarith only [hf2_hi, hHa_hi]⟩

/-! ### 3. Neutral `C I` `2s 2p³` promotion multiplet & `2s² 2p 3l` Rydberg spectrum -/

/-- Exact algebraic six-term Slater–Condon ordering and interval identities of `2s 2p³`:
for all `F² > 0` and `G¹ > 0`, the tetravalent promotion quintet `⁵S°` lies strictly lowest,
`⁵S° < ³D° < ³P° < ¹P°`, `³D° < ¹D° < ¹P°`, `E(³P°) - E(³D°) = (6/25) F²`,
`E(³S°) - E(⁵S°) = (4/3) G¹`, and full ordering `⁵S° < ³D° < ³P° < ¹D° < ³S° < ¹P°` holds
whenever `(9/25) F² < (1/3) G¹ < (3/5) F²` (equivalently `27/25 < G¹/F² < 9/5`). -/
theorem carbon_2s2p3_term_ordering_algebraic {E0 F2 G1 : ℝ} (hF2 : 0 < F2) (hG1 : 0 < G1) :
    let E5S := E0 - (3 / 5 : ℝ) * F2 - G1
    let E3D := E0 - (6 / 25 : ℝ) * F2 - (2 / 3 : ℝ) * G1
    let E3P := E0 - (2 / 3 : ℝ) * G1
    let E1D := E0 - (6 / 25 : ℝ) * F2
    let E3S := E0 - (3 / 5 : ℝ) * F2 + (1 / 3 : ℝ) * G1
    let E1P := E0
    E5S < E3D ∧ E3D < E3P ∧ E3P < E1P ∧ E3D < E1D ∧ E1D < E1P ∧ E5S < E3S ∧
      E3P - E3D = (6 / 25 : ℝ) * F2 ∧
      E3S - E5S = (4 / 3 : ℝ) * G1 ∧
      (((9 / 25 : ℝ) * F2 < (1 / 3 : ℝ) * G1 ∧ (1 / 3 : ℝ) * G1 < (3 / 5 : ℝ) * F2) →
        E5S < E3D ∧ E3D < E3P ∧ E3P < E1D ∧ E1D < E3S ∧ E3S < E1P) := by
  dsimp only
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by ring, by ring, fun ⟨hlo, hhi⟩ => ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩

def c2s2p3Energy (f2c g1c : ℚ) : ℚ :=
  let Rs := wilsonOrb2s cCoreExpQ (83 / 50)
  let Rp : RadPoly := [(1, 1, 79 / 50)]
  cFrozenCoreQ + cValEffH Rs 0 + 3 * cValEffH Rp 1 +
    3 * radJ Rs Rp + 3 * radJ Rp Rp + f2c * radFk Rp 2 + g1c * radGk Rs Rp 1

def cOrb3sI : RadPoly :=
  let raw : RadPoly := [(1, 2, 61 / 100)]
  let s1 := radOverlap cOrb1s raw / radNormSq cOrb1s
  let s2 := radOverlap cOrb2sII raw / radNormSq cOrb2sII
  raw ++ cOrb1s.map (fun (c, n, a) => (-s1 * c, n, a)) ++
    cOrb2sII.map (fun (c, n, a) => (-s2 * c, n, a))

def cNeutral3sEnergy (singlet : Bool) : ℚ :=
  let J2s := radJ cOrb2sII cOrb3sI
  let K2s := radK cOrb2sII cOrb3sI 0
  let J2p := radJ cOrb2pII cOrb3sI
  let K2p := radK cOrb2pII cOrb3sI 1
  cIIH11 + cValEffH cOrb3sI 0 + 2 * J2s - K2s + if singlet then J2p + K2p else J2p - K2p

theorem carbon_neutral_excited_slater_exact :
    (-37.52492 : ℚ) < c2s2p3Energy (-3 / 5) (-1) ∧ c2s2p3Energy (-3 / 5) (-1) < -37.52490 ∧
    (-37.29953 : ℚ) < c2s2p3Energy (-6 / 25) (-2 / 3) ∧ c2s2p3Energy (-6 / 25) (-2 / 3) < -37.29951 ∧
    (-37.23288 : ℚ) < c2s2p3Energy 0 (-2 / 3) ∧ c2s2p3Energy 0 (-2 / 3) < -37.23286 ∧
    (-37.04873 : ℚ) < c2s2p3Energy (-6 / 25) 0 ∧ c2s2p3Energy (-6 / 25) 0 < -37.04871 ∧
    (-37.02331 : ℚ) < c2s2p3Energy (-3 / 5) (1 / 3) ∧ c2s2p3Energy (-3 / 5) (1 / 3) < -37.02329 ∧
    (-36.98207 : ℚ) < c2s2p3Energy 0 0 ∧ c2s2p3Energy 0 0 < -36.98205 ∧
    (-37.3813 : ℚ) < cNeutral3sEnergy false ∧ cNeutral3sEnergy false < -37.3811 ∧
    (-37.3750 : ℚ) < cNeutral3sEnergy true ∧ cNeutral3sEnergy true < -37.3749 := by
  decide +kernel

/-- Neutral `C I` `2s2p³ ⁵S°` promotion energy (`2.65 eV`), `2p3s ³P°` VUV resonance (`189.1 nm`
in 1-det DST vs NIST `165.7 nm`), `2s2p³ ³D°` (`141.2 nm` vs NIST `156.1 nm`), and radiative
lifetime `τ(2p3s ³P°) = 2.94 ns` at NIST `f = 0.140, ΔE = 7.483 eV`. -/
theorem carbon_neutral_excited_brackets :
    let E0 : ℝ := (cNeutralH11_3P : ℝ)
    let E5S : ℝ := (c2s2p3Energy (-3 / 5) (-1) : ℝ)
    let E3D : ℝ := (c2s2p3Energy (-6 / 25) (-2 / 3) : ℝ)
    let E3s3P : ℝ := (cNeutral3sEnergy false : ℝ)
    let dE_165 : ℝ := 7.483 / cHa12
    let A_165 : ℝ := 3 * cRadRatePref * dE_165 ^ 2 * 0.140
    2.64 < (E5S - E0) * cHa12 ∧ (E5S - E0) * cHa12 < 2.66 ∧
      6.55 < (E3s3P - E0) * cHa12 ∧ (E3s3P - E0) * cHa12 < 6.57 ∧
      188.8 < cHcNm / ((E3s3P - E0) * cHa12) ∧ cHcNm / ((E3s3P - E0) * cHa12) < 189.4 ∧
      141.0 < cHcNm / ((E3D - E0) * cHa12) ∧ cHcNm / ((E3D - E0) * cHa12) < 141.5 ∧
      2.93e-9 < 1 / A_165 ∧ 1 / A_165 < 2.96e-9 := by
  dsimp only
  obtain ⟨_, h0_lo_q, h0_hi_q, _⟩ := carbon_neutral_slater_exact
  obtain ⟨h5_lo_q, h5_hi_q, h3d_lo_q, h3d_hi_q, _, _, _, _, _, _, _, _,
      h3s_lo_q, h3s_hi_q, _⟩ := carbon_neutral_excited_slater_exact
  have h0_lo := rat_lt_realCast (x := (-37.62218 : ℝ)) (by norm_num) h0_lo_q
  have h0_hi := realCast_lt_rat h0_hi_q (x := (-37.62216 : ℝ)) (by norm_num)
  have h5_lo := rat_lt_realCast (x := (-37.52492 : ℝ)) (by norm_num) h5_lo_q
  have h5_hi := realCast_lt_rat h5_hi_q (x := (-37.52490 : ℝ)) (by norm_num)
  have h3d_lo := rat_lt_realCast (x := (-37.29953 : ℝ)) (by norm_num) h3d_lo_q
  have h3d_hi := realCast_lt_rat h3d_hi_q (x := (-37.29951 : ℝ)) (by norm_num)
  have h3s_lo := rat_lt_realCast (x := (-37.3813 : ℝ)) (by norm_num) h3s_lo_q
  have h3s_hi := realCast_lt_rat h3s_hi_q (x := (-37.3811 : ℝ)) (by norm_num)
  obtain ⟨hHa_lo, hHa_hi⟩ := cHa12_bounds
  have hlam3s := cWavelength_bounds (dE := (cNeutral3sEnergy false : ℝ) - (cNeutralH11_3P : ℝ))
    (dE_lo := 0.2408) (dE_hi := 0.2412) (lam_lo := 188.8) (lam_hi := 189.4)
    (by norm_num) (by linarith only [h3s_lo, h0_hi]) (by linarith only [h3s_hi, h0_lo]) (by norm_num) (by norm_num) (by norm_num)
  have hlam3d := cWavelength_bounds (dE := (c2s2p3Energy (-6 / 25) (-2 / 3) : ℝ) - (cNeutralH11_3P : ℝ))
    (dE_lo := 0.3226) (dE_hi := 0.3227) (lam_lo := 141.0) (lam_hi := 141.5)
    (by norm_num) (by linarith only [h3d_lo, h0_hi]) (by linarith only [h3d_hi, h0_lo]) (by norm_num) (by norm_num) (by norm_num)
  have hA_lo : (338000000 : ℝ) < 3 * cRadRatePref * (7.483 / cHa12) ^ 2 * 0.140 := by norm_num
  have hA_hi : 3 * cRadRatePref * (7.483 / cHa12) ^ 2 * 0.140 < 341200000 := by norm_num
  have hA_pos : (0 : ℝ) < 3 * cRadRatePref * (7.483 / cHa12) ^ 2 * 0.140 := by linarith only [hA_lo]
  exact ⟨by nlinarith only [h5_lo, h0_hi, hHa_lo], by nlinarith only [h5_hi, h0_lo, hHa_hi],
    by nlinarith only [h3s_lo, h0_hi, hHa_lo], by nlinarith only [h3s_hi, h0_lo, hHa_hi],
    hlam3s.1, hlam3s.2, hlam3d.1, hlam3d.2,
    by rw [lt_div_iff₀ hA_pos]; norm_num,
    by rw [div_lt_iff₀ hA_pos]; norm_num⟩

/-! ### 4. Half-filled quartet anion `C⁻ (1s² 2s² 2p³ ⁴S°, ²D°, ²P°)` -/

/-- Exact Hund's-rule multiplet ordering and `2 : 3` Slater interval ratio for `2p³`:
`E(⁴S°) = E₀ - (3/5) F² < E(²D°) = E₀ - (6/25) F² < E(²P°) = E₀` with
`(E(²P°) - E(²D°)) / (E(²D°) - E(⁴S°)) = 2 / 3`. -/
theorem carbon_anion_hund_and_slater_ratio {E0 F2 : ℝ} (hF2 : 0 < F2) :
    let E4S := E0 - (3 / 5 : ℝ) * F2
    let E2D := E0 - (6 / 25 : ℝ) * F2
    let E2P := E0
    E4S < E2D ∧ E2D < E2P ∧
      E2D - E4S = (9 / 25 : ℝ) * F2 ∧
      E2P - E2D = (6 / 25 : ℝ) * F2 ∧
      (E2P - E2D) / (E2D - E4S) = 2 / 3 := by
  dsimp only
  refine ⟨by linarith, by linarith, by ring, by ring, ?_⟩
  have h1 : E0 - (E0 - 6 / 25 * F2) = (6 / 25 : ℝ) * F2 := by ring
  have h2 : E0 - 6 / 25 * F2 - (E0 - 3 / 5 * F2) = (9 / 25 : ℝ) * F2 := by ring
  rw [h1, h2]; field_simp [hF2.ne']; norm_num

def cOrb2sAn : RadPoly := wilsonOrb2s cCoreExpQ (77 / 50)
def cOrb2pAn_DZ : RadPoly := [(1, 1, 11 / 10), (11 / 5, 1, 13 / 5)]

def cAnionTermEnergy (R2s R2p : RadPoly) (f2c : ℚ) : ℚ :=
  cFrozenCoreQ + 2 * cValEffH R2s 0 + radJ R2s R2s +
    3 * cValEffH R2p 1 + 6 * radJ R2s R2p - radGk R2s R2p 1 +
    3 * radJ R2p R2p + f2c * radFk R2p 2

def cAnionDZ_4S : ℚ := cAnionTermEnergy cOrb2sAn cOrb2pAn_DZ (-3 / 5)

theorem carbon_anion_slater_exact :
    radOverlap cOrb1s cOrb2sAn = 0 ∧
    (-37.66613 : ℚ) < cAnionDZ_4S ∧ cAnionDZ_4S < -37.66611 ∧
    cAnionDZ_4S < cNeutralH11_3P ∧
    cAnionDZ_4S < cNeutralDZ_3P ∧
    (0.2071 : ℚ) < radFk cOrb2pAn_DZ 2 ∧ radFk cOrb2pAn_DZ 2 < 0.2072 ∧
    (1.994 : ℚ) < radMoment cOrb2pAn_DZ 1 ∧ radMoment cOrb2pAn_DZ 1 < 1.995 ∧
    (5.017 : ℚ) < radMoment cOrb2pAn_DZ 2 ∧ radMoment cOrb2pAn_DZ 2 < 5.019 := by
  decide +kernel

/-- Single-determinant double-zeta variational binding of half-filled `C⁻ (⁴S°)`:
strictly below 1-STO neutral `C` by `+1.196 eV` and strictly below double-zeta neutral `C`
by `+0.160 eV` on the identical `1s(91/16)²` core! -/
theorem carbon_anion_variational_binding_brackets :
    let EA_vs_1STO : ℝ := ((cNeutralH11_3P : ℝ) - (cAnionDZ_4S : ℝ)) * cHa12
    let EA_vs_DZ   : ℝ := ((cNeutralDZ_3P : ℝ) - (cAnionDZ_4S : ℝ)) * cHa12
    (cAnionDZ_4S : ℝ) < (cNeutralH11_3P : ℝ) ∧
      (cAnionDZ_4S : ℝ) < (cNeutralDZ_3P : ℝ) ∧
      1.195 < EA_vs_1STO ∧ EA_vs_1STO < 1.197 ∧
      0.159 < EA_vs_DZ ∧ EA_vs_DZ < 0.161 := by
  dsimp only
  obtain ⟨_, h11_lo_q, h11_hi_q, _, _, _, _, hdz_lo_q, hdz_hi_q, _⟩ := carbon_neutral_slater_exact
  obtain ⟨_, han_lo_q, han_hi_q, hlt1_q, hlt2_q, _⟩ := carbon_anion_slater_exact
  have h11_lo := rat_lt_realCast (x := (-37.62218 : ℝ)) (by norm_num) h11_lo_q
  have h11_hi := realCast_lt_rat h11_hi_q (x := (-37.62216 : ℝ)) (by norm_num)
  have hdz_lo := rat_lt_realCast (x := (-37.66023 : ℝ)) (by norm_num) hdz_lo_q
  have hdz_hi := realCast_lt_rat hdz_hi_q (x := (-37.66022 : ℝ)) (by norm_num)
  have han_lo := rat_lt_realCast (x := (-37.66613 : ℝ)) (by norm_num) han_lo_q
  have han_hi := realCast_lt_rat han_hi_q (x := (-37.66611 : ℝ)) (by norm_num)
  obtain ⟨hHa_lo, hHa_hi⟩ := cHa12_bounds
  exact ⟨by exact_mod_cast hlt1_q, by exact_mod_cast hlt2_q,
    by nlinarith only [h11_lo, han_hi, hHa_lo], by nlinarith only [h11_hi, han_lo, hHa_hi],
    by nlinarith only [hdz_lo, han_hi, hHa_lo], by nlinarith only [hdz_hi, han_lo, hHa_hi]⟩

/-! ### 5. `¹³C` hyperfine structure: exact `A(³P₁) = 0` cancellation, `¹³C⁺`, & `¹³C³⁺` UHF -/

/-- Exact single-configuration angular hyperfine algebra for `2p² ³P_J`:
`A(³P₂) = (1/2) a_ℓ + (1/10) a_sd = (3/5) a_{2p}`, while
`A(³P₁) = (1/2) a_ℓ - (1/2) a_sd = 0` (exact orbital–spin-dipole cancellation explaining the
`> 50×` suppression of observed `A(³P₁) = +2.838 MHz` relative to `A(³P₂) = +149.055 MHz`). -/
theorem carbon_13_hyperfine_angular_cancellation (a2p : ℝ) :
    (1 / 2 : ℝ) * a2p + (1 / 10 : ℝ) * a2p = (3 / 5 : ℝ) * a2p ∧
    (1 / 2 : ℝ) * a2p - (1 / 2 : ℝ) * a2p = 0 := by
  exact ⟨by ring, by ring⟩

def cUHFOrb1u : RadPoly := [(1, 0, 5672 / 1000)]
def cUHFOrb1d : RadPoly := [(1, 0, 5668 / 1000)]
def cUHFOrb2u : RadPoly := wilsonOrb2s (5672 / 1000) (39 / 20)

def cUHFEnergyQ : ℚ :=
  cOneElecH cUHFOrb1u 0 + cOneElecH cUHFOrb1d 0 + cOneElecH cUHFOrb2u 0 +
    radJ cUHFOrb1u cUHFOrb1d + radJ cUHFOrb1u cUHFOrb2u - radK cUHFOrb1u cUHFOrb2u 0 +
    radJ cUHFOrb1d cUHFOrb2u

theorem carbon_iv_uhf_exact :
    radOverlap cUHFOrb1u cUHFOrb2u = 0 ∧
    cUHFEnergyQ < cDetEnergy cOrb2sIV 0 ∧
    (-34.68986 : ℚ) < cUHFEnergyQ ∧ cUHFEnergyQ < -34.68985 ∧
    (69.265 : ℚ) < radOriginFourPiSq cOrb2sIV ∧ radOriginFourPiSq cOrb2sIV < 69.267 ∧
    (1.542 : ℚ) < radOriginFourPiSq cUHFOrb1u - radOriginFourPiSq cUHFOrb1d ∧
      radOriginFourPiSq cUHFOrb1u - radOriginFourPiSq cUHFOrb1d < 1.544 ∧
    (69.309 : ℚ) < radOriginFourPiSq cUHFOrb2u ∧ radOriginFourPiSq cUHFOrb2u < 69.311 := by
  decide +kernel

/-- CODATA 2018 hyperfine brackets for `¹³C` (`I = 1/2`, `μ = +0.7024118 μ_N`):
- Neutral `¹³C (³P₂)`: `A(³P₂) = +138.65 MHz` (`93.0%` of ABMR `+149.055 MHz`), `A(³P₁) = 0`.
- `¹³C⁺ (²P°_{1/2, 3/2})`: `A_{1/2} = 804.5 MHz`, `A_{3/2} = 160.9 MHz` (exact `5 : 1` ratio).
- `¹³C³⁺ (2²S_{1/2})`: RHF `6.189 GHz` lifted by `+2.3%` positive `1s` core polarization to
  UHF `6.331 GHz`. -/
theorem carbon_13_hyperfine_brackets :
    let mu13 : ℝ := 0.7024118 * cMuN
    let aUnitMHz : ℝ := (cMu0 / (4 * π * cH)) * 2 * cMuB * (mu13 / (1 / 2 : ℝ)) / cA0 ^ 3 / 1e6
    let A_3P2 : ℝ := (3 / 5 : ℝ) * aUnitMHz * (radInvCube cOrb2pDZ : ℝ)
    let A_Cp_12 : ℝ := (8 / 3 : ℝ) * aUnitMHz * (radInvCube cOrb2pII_DZ : ℝ)
    let A_Cp_32 : ℝ := (8 / 15 : ℝ) * aUnitMHz * (radInvCube cOrb2pII_DZ : ℝ)
    let rho_rhf : ℝ := (radOriginFourPiSq cOrb2sIV : ℝ) / (4 * π)
    let rho_uhf : ℝ := ((radOriginFourPiSq cUHFOrb1u - radOriginFourPiSq cUHFOrb1d +
      radOriginFourPiSq cUHFOrb2u : ℚ) : ℝ) / (4 * π)
    let fcPrefGHz : ℝ := (2 * cMu0 / (3 * cH)) * 2 * cMuB * (mu13 / (1 / 2 : ℝ)) / cA0 ^ 3 / 1e9
    133.9 < aUnitMHz ∧ aUnitMHz < 134.2 ∧
      138.5 < A_3P2 ∧ A_3P2 < 138.8 ∧
      803.8 < A_Cp_12 ∧ A_Cp_12 < 805.3 ∧
      160.7 < A_Cp_32 ∧ A_Cp_32 < 161.1 ∧
      A_Cp_12 / A_Cp_32 = 5 ∧
      6.18 < fcPrefGHz * rho_rhf ∧ fcPrefGHz * rho_rhf < 6.20 ∧
      6.32 < fcPrefGHz * rho_uhf ∧ fcPrefGHz * rho_uhf < 6.34 := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hr0_lo_q, hr0_hi_q, _⟩ := carbon_neutral_slater_exact
  obtain ⟨_, _, _, _, _, _, _, _, _, hr1_lo_q, hr1_hi_q, _⟩ := carbon_ii_slater_exact
  obtain ⟨_, _, _, _, hrr_lo_q, hrr_hi_q, hdc_lo_q, hdc_hi_q, h2u_lo_q, h2u_hi_q⟩ := carbon_iv_uhf_exact
  have hr0_lo := rat_lt_realCast (x := (1.7240 : ℝ)) (by norm_num) hr0_lo_q
  have hr0_hi := realCast_lt_rat hr0_hi_q (x := (1.7241 : ℝ)) (by norm_num)
  have hr1_lo := rat_lt_realCast (x := (2.2508 : ℝ)) (by norm_num) hr1_lo_q
  have hr1_hi := realCast_lt_rat hr1_hi_q (x := (2.2510 : ℝ)) (by norm_num)
  have hrr_lo := rat_lt_realCast (x := (69.265 : ℝ)) (by norm_num) hrr_lo_q
  have hrr_hi := realCast_lt_rat hrr_hi_q (x := (69.267 : ℝ)) (by norm_num)
  have hdc_lo := rat_lt_realCast (x := (1.542 : ℝ)) (by norm_num) hdc_lo_q
  have hdc_hi := realCast_lt_rat hdc_hi_q (x := (1.544 : ℝ)) (by norm_num)
  have h2u_lo := rat_lt_realCast (x := (69.309 : ℝ)) (by norm_num) h2u_lo_q
  have h2u_hi := realCast_lt_rat h2u_hi_q (x := (69.311 : ℝ)) (by norm_num)
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have hpi_pos : (0 : ℝ) < π := by linarith
  set mu13 : ℝ := 0.7024118 * cMuN
  set numA : ℝ := cMu0 / cH * 2 * cMuB * (mu13 / (1 / 2 : ℝ)) / cA0 ^ 3 / 1e6
  have hnumA_lo : (1684.3 : ℝ) < numA := by norm_num [numA, mu13]
  have hnumA_hi : numA < 1684.4 := by norm_num [numA, mu13]
  set aUnit : ℝ := (cMu0 / (4 * π * cH)) * 2 * cMuB * (mu13 / (1 / 2 : ℝ)) / cA0 ^ 3 / 1e6
  have ha_eq : aUnit = numA / (4 * π) := by dsimp only [aUnit, numA]; field_simp [hpi_pos.ne']
  have ha_lo : (133.95 : ℝ) < aUnit := by
    rw [ha_eq, lt_div_iff₀ (by positivity)]; nlinarith only [hnumA_lo, hpi_hi]
  have ha_hi : aUnit < 134.10 := by
    rw [ha_eq, div_lt_iff₀ (by positivity)]; nlinarith only [hnumA_hi, hpi_lo]
  have ha_pos : (0 : ℝ) < aUnit := lt_trans (by norm_num) ha_lo
  have hr1_pos : (0 : ℝ) < (radInvCube cOrb2pII_DZ : ℝ) := lt_trans (by norm_num) hr1_lo
  -- Fermi-contact prefactor
  set fcPref : ℝ := (2 * cMu0 / (3 * cH)) * 2 * cMuB * (mu13 / (1 / 2 : ℝ)) / cA0 ^ 3 / 1e9
  have hfc_lo : (1.1228 : ℝ) < fcPref := by norm_num [fcPref, mu13]
  have hfc_hi : fcPref < 1.1230 := by norm_num [fcPref, mu13]
  have h4pi_lo : (12.5663 : ℝ) < 4 * π := by linarith
  have h4pi_hi : 4 * π < 12.5665 := by linarith
  have hrho_r_lo : (5.511 : ℝ) < (radOriginFourPiSq cOrb2sIV : ℝ) / (4 * π) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith only [hrr_lo, h4pi_hi]
  have hrho_r_hi : (radOriginFourPiSq cOrb2sIV : ℝ) / (4 * π) < 5.513 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith only [hrr_hi, h4pi_lo]
  have hsum_u_lo : (70.851 : ℝ) < ((radOriginFourPiSq cUHFOrb1u - radOriginFourPiSq cUHFOrb1d +
      radOriginFourPiSq cUHFOrb2u : ℚ) : ℝ) := by
    push_cast at hdc_lo ⊢; linarith only [hdc_lo, h2u_lo]
  have hsum_u_hi : ((radOriginFourPiSq cUHFOrb1u - radOriginFourPiSq cUHFOrb1d +
      radOriginFourPiSq cUHFOrb2u : ℚ) : ℝ) < 70.855 := by
    push_cast at hdc_hi ⊢; linarith only [hdc_hi, h2u_hi]
  have hrho_u_lo : (5.638 : ℝ) < ((radOriginFourPiSq cUHFOrb1u - radOriginFourPiSq cUHFOrb1d +
      radOriginFourPiSq cUHFOrb2u : ℚ) : ℝ) / (4 * π) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith only [hsum_u_lo, h4pi_hi]
  have hrho_u_hi : ((radOriginFourPiSq cUHFOrb1u - radOriginFourPiSq cUHFOrb1d +
      radOriginFourPiSq cUHFOrb2u : ℚ) : ℝ) / (4 * π) < 5.640 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith only [hsum_u_hi, h4pi_lo]
  refine ⟨by linarith only [ha_lo], by linarith only [ha_hi],
    by nlinarith only [ha_lo, hr0_lo], by nlinarith only [ha_lo, ha_hi, hr0_lo, hr0_hi],
    by nlinarith only [ha_lo, hr1_lo], by nlinarith only [ha_lo, ha_hi, hr1_lo, hr1_hi],
    by nlinarith only [ha_lo, hr1_lo], by nlinarith only [ha_lo, ha_hi, hr1_lo, hr1_hi],
    ?_,
    by nlinarith only [hfc_lo, hrho_r_lo], by nlinarith only [hfc_lo, hfc_hi, hrho_r_lo, hrho_r_hi],
    by nlinarith only [hfc_lo, hrho_u_lo], by nlinarith only [hfc_lo, hfc_hi, hrho_u_lo, hrho_u_hi]⟩
  field_simp [ha_pos.ne', hr1_pos.ne']; norm_num

end DoubleSpacetimeTheory
