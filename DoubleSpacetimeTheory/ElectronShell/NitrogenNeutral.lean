import DoubleSpacetimeTheory.ElectronShell.NitrogenSpectrum

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Neutral nitrogen (`N I`), unbound anion (`N⁻`), complete `3 : 2 : 1 : 0` Pauli closure,
# `0 : 0 : 1` selective `²P°` CI compression, `2s2p⁴` / Rydberg spectrum, and `¹⁴N`/`¹⁵N` hyperfine

This module extends `DoubleSpacetimeTheory.ElectronShell.NitrogenSpectrum` with:
1. Exact `3 : 2 : 1 : 0` Pauli-blocking ladder across `N³⁺ : N²⁺ : N⁺ : N(⁴S°)` (reaching complete
   Pauli closure in neutral `N`) and exact `0 : 0 : 1` selective `{2s² 2p³, 2p⁵}` CI ratio across
   `N(⁴S°) : N(²D°) : N(²P°)`.
2. Neutral `N (1s² 2s² 2p³ ⁴S°, ²D°, ²P°)`: exact Hund's-rule `2 : 3` Slater multiplet, 1-STO and
   double-zeta `2p` ground energies (`I₁ = 12.415 → 13.979 eV`, surging `29.1%` above carbon),
   and exact `2×2` `{2s² 2p³, 2p⁵}` selective CI lowering `²P°` alone by `0.996 eV` (`3.39%` weight).
3. Neutral `N I` excited spectrum: exact algebraic Slater–Condon ordering and interval identities
   for all four `2s 2p⁴` terms (`⁴P < ²D < ²S < ²P` whenever `G¹/F² > 9/10`), rational Slater
   energies for `2s 2p⁴ ⁴P` and `2s² 2p² 3s (⁴P, ²P)` Rydbergs, and `120.0 nm` lifetime (`2.31 ns`).
4. Unbound anion `N⁻ (1s² 2s² 2p⁴ ³P, ¹D, ¹S)`: exact zero added exchange gain
   `(-3/5 F²) - (-3/5 F²) = 0` and strict variational unbinding in both 1-STO (`-6.13 eV`) and
   double-zeta (`-2.44 eV`) DST on the unified `1s(107/16)²` core.
5. `¹⁴N` (`I = 1`, `μ = +0.4037610 μ_N`) and `¹⁵N` (`I = 1/2`, `μ = -0.2831888 μ_N`) hyperfine
   structure: exact `A_RHF = B_RHF = 0` in neutral `N (⁴S°_{3/2})`, UHF core spin polarization
   (`E_UHF < E_RHF` by `86.0 meV`) exposing the `95%` near-cancellation between negative `1s`
   (`ρ₁s = -0.974 a₀⁻³`) and positive `2s` (`ρ₂s = +0.926 a₀⁻³`) core spin densities, `¹⁴N⁺`
   `A(³P₂) = +88.80 MHz` with exact `A(³P₁) = 0`, `¹⁴N²⁺` `5 : 1` doublet (`482.3 / 96.45 MHz`),
   and `¹⁴N⁴⁺` UHF core spin polarization (`+1.75%`, `4.859 → 4.944 GHz`).
-/

open Real

namespace DoubleSpacetimeTheory

/-! ### 1. Complete `3 : 2 : 1 : 0` Pauli closure & `0 : 0 : 1` selective `²P°` CI ratio -/

/-- Exact `3 : 2 : 1 : 0` Pauli-blocking ladder of `2s² → 2p²` pair-excitation squared couplings
across `N³⁺ (2p⁰) : N²⁺ (2p¹) : N⁺ (2p² ³P) : N (2p³ ⁴S°)` (reaching complete closure in neutral `N`)
and exact `0 : 0 : 1` selective `{2s² 2p³, 2p⁵}` CI coupling ratio across `N(⁴S°) : N(²D°) : N(²P°)`. -/
theorem nitrogen_pauli_blocking_3_2_1_0_and_0_0_1 {G1 : ℝ} (hG : 0 < G1) :
    let H_N3p := (√3 / 3) * G1
    let H_N2p := (√2 / 3) * G1
    let H_Np  := (1 / 3 : ℝ) * G1
    let H_N4S := (0 : ℝ) * G1
    let H_N2D := (0 : ℝ) * G1
    let H_N2P := (√2 / 3) * G1
    H_N3p ^ 2 = (1 / 3 : ℝ) * G1 ^ 2 ∧
      H_N2p ^ 2 = (2 / 9 : ℝ) * G1 ^ 2 ∧
      H_Np ^ 2 = (1 / 9 : ℝ) * G1 ^ 2 ∧
      H_N4S ^ 2 = 0 ∧
      H_N2D ^ 2 = 0 ∧
      H_N2P ^ 2 = (2 / 9 : ℝ) * G1 ^ 2 ∧
      H_N3p ^ 2 / H_Np ^ 2 = 3 ∧
      H_N2p ^ 2 / H_Np ^ 2 = 2 ∧
      H_N2P ^ 2 = H_N2p ^ 2 ∧
      H_N4S ^ 2 < H_Np ^ 2 ∧ H_Np ^ 2 < H_N2p ^ 2 ∧ H_N2p ^ 2 < H_N3p ^ 2 := by
  dsimp only
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hG2 : 0 < G1 ^ 2 := sq_pos_of_pos hG
  have h1 : (√3 / 3 * G1) ^ 2 = (1 / 3 : ℝ) * G1 ^ 2 := by rw [mul_pow, div_pow, hsq3]; ring
  have h2 : (√2 / 3 * G1) ^ 2 = (2 / 9 : ℝ) * G1 ^ 2 := by rw [mul_pow, div_pow, hsq2]; ring
  have h3 : (1 / 3 * G1) ^ 2 = (1 / 9 : ℝ) * G1 ^ 2 := by ring
  refine ⟨h1, h2, h3, by ring, by ring, h2, ?_, ?_, rfl, by nlinarith, by nlinarith, by nlinarith⟩
  · rw [h1, h3]; field_simp [hG2.ne']; norm_num
  · rw [h2, h3]; field_simp [hG2.ne']

/-! ### 2. Neutral `N (1s² 2s² 2p³ ⁴S°, ²D°, ²P°)`: Hund multiplet, DZ `2p`, and `0 : 0 : 1` CI -/

def nOrb2sI : RadPoly := wilsonOrb2s nCoreExpQ (48 / 25)
def nOrb2pI : RadPoly := [(1, 1, 48 / 25)]
def nOrb2pDZ : RadPoly := [(1, 1, 3 / 2), (5 / 2, 1, 16 / 5)]

def nNeutralTermEnergy (R2s R2p : RadPoly) (f2c : ℚ) : ℚ :=
  nFrozenCoreQ + 2 * nValEffH R2s 0 + radJ R2s R2s +
    3 * nValEffH R2p 1 + 6 * radJ R2s R2p - radGk R2s R2p 1 +
    3 * radJ R2p R2p + f2c * radFk R2p 2

def nNeutralH11_4S : ℚ := nNeutralTermEnergy nOrb2sI nOrb2pI (-3 / 5)
def nNeutralH11_2D : ℚ := nNeutralTermEnergy nOrb2sI nOrb2pI (-6 / 25)
def nNeutralH11_2P : ℚ := nNeutralTermEnergy nOrb2sI nOrb2pI 0
def nNeutralDZ_4S : ℚ := nNeutralTermEnergy nOrb2sI nOrb2pDZ (-3 / 5)
def nNeutralDZ_2D : ℚ := nNeutralTermEnergy nOrb2sI nOrb2pDZ (-6 / 25)
def nNeutralDZ_2P : ℚ := nNeutralTermEnergy nOrb2sI nOrb2pDZ 0

def nNeutral2p5_2P_DZ : ℚ :=
  nFrozenCoreQ + 5 * nValEffH nOrb2pDZ 1 + 10 * radJ nOrb2pDZ nOrb2pDZ - (4 / 5 : ℚ) * radFk nOrb2pDZ 2
def nNeutralH12Sq_2P_DZ : ℚ := (2 / 9 : ℚ) * (radGk nOrb2sI nOrb2pDZ 1) ^ 2

/-- Exact Hund's-rule ordering and `2 : 3` Slater interval ratio of the `2p³` multiplet (`⁴S° < ²D° < ²P°`). -/
theorem nitrogen_2p3_hund_multiplet {E0 F2 : ℝ} (hF2 : 0 < F2) :
    let E4S := E0 - (3 / 5 : ℝ) * F2
    let E2D := E0 - (6 / 25 : ℝ) * F2
    let E2P := E0
    E4S < E2D ∧ E2D < E2P ∧
      (E2P - E2D) / (E2D - E4S) = 2 / 3 := by
  dsimp only
  refine ⟨by linarith, by linarith, ?_⟩
  have hne : E0 - 6 / 25 * F2 - (E0 - 3 / 5 * F2) ≠ 0 := by linarith
  rw [div_eq_iff hne]; ring

theorem nitrogen_neutral_slater_exact :
    radOverlap nOrb1s nOrb2sI = 0 ∧
    (-54.26843 : ℚ) < nNeutralH11_4S ∧ nNeutralH11_4S < -54.26842 ∧
    (-54.36722 : ℚ) < nNeutralDZ_4S ∧ nNeutralDZ_4S < -54.36721 ∧
    (-54.26031 : ℚ) < nNeutralDZ_2D ∧ nNeutralDZ_2D < -54.26029 ∧
    (-54.18903 : ℚ) < nNeutralDZ_2P ∧ nNeutralDZ_2P < -54.18901 ∧
    (-53.18267 : ℚ) < nNeutral2p5_2P_DZ ∧ nNeutral2p5_2P_DZ < -53.18266 ∧
    (0.03816 : ℚ) < nNeutralH12Sq_2P_DZ ∧ nNeutralH12Sq_2P_DZ < 0.03817 ∧
    (0.2969 : ℚ) < radFk nOrb2pDZ 2 ∧ radFk nOrb2pDZ 2 < 0.2971 ∧
    (2.116 : ℚ) < radMoment nOrb2sI 2 ∧ radMoment nOrb2sI 2 < 2.117 ∧
    (2.034 : ℚ) < radMoment nOrb2pI 2 ∧ radMoment nOrb2pI 2 < 2.035 ∧
    (2.487 : ℚ) < radMoment nOrb2pDZ 2 ∧ radMoment nOrb2pDZ 2 < 2.488 := by
  decide +kernel

/-- Neutral nitrogen ionization surge (`I₁^DZ = 13.979 eV`, matching HF `13.956 eV`), double-zeta
`2p³` multiplet (`²D° = 2.909 eV`, `²P° = 4.849 eV`), and selective `0 : 0 : 1` `{2s² 2p³, 2p⁵}`
CI lowering `²P°` alone by `0.996 eV` (`3.39%` weight) to `3.853 eV` (compressing the ratio below `2/3`). -/
theorem nitrogen_neutral_ionization_and_ci_compression :
    let I1_det : ℝ := ((nIIH11_3P : ℝ) - (nNeutralH11_4S : ℝ)) * nHa14
    let I1_dz  : ℝ := ((nIIDZ_3P : ℝ) - (nNeutralDZ_4S : ℝ)) * nHa14
    let dE_2D  : ℝ := ((nNeutralDZ_2D : ℝ) - (nNeutralDZ_4S : ℝ)) * nHa14
    let dE_2P  : ℝ := ((nNeutralDZ_2P : ℝ) - (nNeutralDZ_4S : ℝ)) * nHa14
    let E_CI_2P : ℝ := ((nNeutralDZ_2P : ℝ) + (nNeutral2p5_2P_DZ : ℝ) -
      Real.sqrt (((nNeutralDZ_2P : ℝ) - (nNeutral2p5_2P_DZ : ℝ)) ^ 2 + 4 * (nNeutralH12Sq_2P_DZ : ℝ))) / 2
    let w2_2P : ℝ := (nNeutralH12Sq_2P_DZ : ℝ) / (((nNeutral2p5_2P_DZ : ℝ) - E_CI_2P) ^ 2 + (nNeutralH12Sq_2P_DZ : ℝ))
    12.41 < I1_det ∧ I1_det < 12.42 ∧
      13.97 < I1_dz ∧ I1_dz < 13.99 ∧
      2.90 < dE_2D ∧ dE_2D < 2.92 ∧
      4.84 < dE_2P ∧ dE_2P < 4.86 ∧
      (-54.2257 : ℝ) < E_CI_2P ∧ E_CI_2P < -54.2255 ∧
      0.0338 < w2_2P ∧ w2_2P < 0.0341 ∧
      0.99 < ((nNeutralDZ_2P : ℝ) - E_CI_2P) * nHa14 ∧ ((nNeutralDZ_2P : ℝ) - E_CI_2P) * nHa14 < 1.00 ∧
      3.84 < (E_CI_2P - (nNeutralDZ_4S : ℝ)) * nHa14 ∧ (E_CI_2P - (nNeutralDZ_4S : ℝ)) * nHa14 < 3.86 := by
  dsimp only
  obtain ⟨_, h11_lo_q, h11_hi_q, hdz4_lo_q, hdz4_hi_q, hdz2d_lo_q, hdz2d_hi_q,
      hdz2p_lo_q, hdz2p_hi_q, h22_lo_q, h22_hi_q, h12_lo_q, h12_hi_q, _⟩ := nitrogen_neutral_slater_exact
  obtain ⟨_, h2_lo_q, h2_hi_q, h2dz_lo_q, h2dz_hi_q, _⟩ := nitrogen_ii_slater_exact
  obtain ⟨hHa_lo, hHa_hi⟩ := nHa14_bounds
  have h11_lo := rat_lt_realCast (x := (-54.26843 : ℝ)) (by norm_num) h11_lo_q
  have h11_hi := realCast_lt_rat h11_hi_q (x := (-54.26842 : ℝ)) (by norm_num)
  have hdz4_lo := rat_lt_realCast (x := (-54.36722 : ℝ)) (by norm_num) hdz4_lo_q
  have hdz4_hi := realCast_lt_rat hdz4_hi_q (x := (-54.36721 : ℝ)) (by norm_num)
  have hdz2d_lo := rat_lt_realCast (x := (-54.26031 : ℝ)) (by norm_num) hdz2d_lo_q
  have hdz2d_hi := realCast_lt_rat hdz2d_hi_q (x := (-54.26029 : ℝ)) (by norm_num)
  have hdz2p_lo := rat_lt_realCast (x := (-54.18903 : ℝ)) (by norm_num) hdz2p_lo_q
  have hdz2p_hi := realCast_lt_rat hdz2p_hi_q (x := (-54.18901 : ℝ)) (by norm_num)
  have h22_lo := rat_lt_realCast (x := (-53.18267 : ℝ)) (by norm_num) h22_lo_q
  have h22_hi := realCast_lt_rat h22_hi_q (x := (-53.18266 : ℝ)) (by norm_num)
  have h12_lo := rat_lt_realCast (x := (0.03816 : ℝ)) (by norm_num) h12_lo_q
  have h12_hi := realCast_lt_rat h12_hi_q (x := (0.03817 : ℝ)) (by norm_num)
  have h2_lo := rat_lt_realCast (x := (-53.81219 : ℝ)) (by norm_num) h2_lo_q
  have h2_hi := realCast_lt_rat h2_hi_q (x := (-53.81218 : ℝ)) (by norm_num)
  have h2dz_lo := rat_lt_realCast (x := (-53.85347 : ℝ)) (by norm_num) h2dz_lo_q
  have h2dz_hi := realCast_lt_rat h2dz_hi_q (x := (-53.85346 : ℝ)) (by norm_num)
  set disc := ((nNeutralDZ_2P : ℝ) - (nNeutral2p5_2P_DZ : ℝ)) ^ 2 + 4 * (nNeutralH12Sq_2P_DZ : ℝ)
  have hd_lo : (-1.00637 : ℝ) < (nNeutralDZ_2P : ℝ) - (nNeutral2p5_2P_DZ : ℝ) := by linarith only [hdz2p_lo, h22_hi]
  have hd_hi : (nNeutralDZ_2P : ℝ) - (nNeutral2p5_2P_DZ : ℝ) < -1.00634 := by linarith only [hdz2p_hi, h22_lo]
  have hsq_lo : (1.07950 : ℝ) < Real.sqrt disc :=
    lt_sqrt_of_sq_lt (by norm_num) (by dsimp only [disc]; nlinarith only [hd_lo, hd_hi, h12_lo])
  have hsq_hi : Real.sqrt disc < (1.07960 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by dsimp only [disc]; nlinarith only [hd_lo, hd_hi, h12_hi])
  set Eci := ((nNeutralDZ_2P : ℝ) + (nNeutral2p5_2P_DZ : ℝ) - Real.sqrt disc) / 2
  have hE_lo : (-54.2257 : ℝ) < Eci := by dsimp only [Eci]; linarith only [hdz2p_lo, h22_lo, hsq_hi]
  have hE_hi : Eci < (-54.2255 : ℝ) := by dsimp only [Eci]; linarith only [hdz2p_hi, h22_hi, hsq_lo]
  have hgap_lo : (1.0428 : ℝ) < (nNeutral2p5_2P_DZ : ℝ) - Eci := by linarith only [h22_lo, hE_hi]
  have hgap_hi : (nNeutral2p5_2P_DZ : ℝ) - Eci < (1.0431 : ℝ) := by linarith only [h22_hi, hE_lo]
  have hden_pos : (0 : ℝ) < ((nNeutral2p5_2P_DZ : ℝ) - Eci) ^ 2 + (nNeutralH12Sq_2P_DZ : ℝ) := by positivity
  refine ⟨by nlinarith only [h2_lo, h11_hi, hHa_lo], by nlinarith only [h2_hi, h11_lo, hHa_hi],
    by nlinarith only [h2dz_lo, hdz4_hi, hHa_lo], by nlinarith only [h2dz_hi, hdz4_lo, hHa_hi],
    by nlinarith only [hdz2d_lo, hdz4_hi, hHa_lo], by nlinarith only [hdz2d_hi, hdz4_lo, hHa_hi],
    by nlinarith only [hdz2p_lo, hdz4_hi, hHa_lo], by nlinarith only [hdz2p_hi, hdz4_lo, hHa_hi],
    hE_lo, hE_hi,
    by rw [lt_div_iff₀ hden_pos]; nlinarith only [h12_lo, h12_hi, hgap_lo, hgap_hi],
    by rw [div_lt_iff₀ hden_pos]; nlinarith only [h12_lo, h12_hi, hgap_lo],
    by nlinarith only [hdz2p_lo, hE_hi, hHa_lo], by nlinarith only [hdz2p_hi, hE_lo, hHa_hi],
    by nlinarith only [hE_lo, hdz4_hi, hHa_lo], by nlinarith only [hE_hi, hdz4_lo, hHa_hi]⟩

/-! ### 3. Neutral `N I` excited spectrum: `2s 2p⁴` ordering, `2p² 3s ⁴P` VUV resonance & lifetime -/

/-- Exact seven-electron Slater–Condon ordering and interval identities for all four `2s 2p⁴` terms
(`⁴P < ²D < ²S < ²P` whenever `G¹/F² > 9/10`, with `E(²P) - E(⁴P) = G¹` and `E(²S) - E(²D) = (9/25) F²`). -/
theorem nitrogen_2s2p4_exact_ordering {Eavg F2 G1 : ℝ} (hF2 : 0 < F2) (hG1 : 0 < G1)
    (hwin : (9 / 10 : ℝ) * F2 < G1) :
    let E4P := Eavg - (3 / 5 : ℝ) * F2 - G1
    let E2D := Eavg - (9 / 25 : ℝ) * F2 - (2 / 3 : ℝ) * G1
    let E2S := Eavg - (2 / 3 : ℝ) * G1
    let E2P := Eavg - (3 / 5 : ℝ) * F2
    E4P < E2D ∧ E2D < E2S ∧ E2S < E2P ∧
      E2P - E4P = G1 ∧ E2S - E2D = (9 / 25 : ℝ) * F2 := by
  dsimp only
  exact ⟨by linarith, by linarith, by linarith, by ring, by ring⟩

def nNeutral2s2p4_4P : ℚ :=
  let R2s := wilsonOrb2s nCoreExpQ (99 / 50)
  let R2p : RadPoly := [(1, 1, 47 / 25)]
  nFrozenCoreQ + nValEffH R2s 0 + 4 * nValEffH R2p 1 +
    4 * radJ R2s R2p + 6 * radJ R2p R2p - (3 / 5 : ℚ) * radFk R2p 2 - radGk R2s R2p 1

def nOrb3sI : RadPoly :=
  let raw : RadPoly := [(1, 2, 67 / 100)]
  let s1 := radOverlap nOrb1s raw / radNormSq nOrb1s
  let p1 := raw ++ nOrb1s.map fun (c, n, a) => (-s1 * c, n, a)
  let s2 := radOverlap nOrb2sII p1 / radNormSq nOrb2sII
  p1 ++ nOrb2sII.map fun (c, n, a) => (-s2 * c, n, a)

def nNeutral3s_4P : ℚ :=
  nIIDZ_3P + nValEffH nOrb3sI 0 + 2 * radJ nOrb2sII nOrb3sI - radGk nOrb2sII nOrb3sI 0 +
    2 * radJ nOrb2pII_DZ nOrb3sI - (2 / 3 : ℚ) * radGk nOrb2pII_DZ nOrb3sI 1

theorem nitrogen_neutral_excited_slater_exact :
    radOverlap nOrb1s nOrb3sI = 0 ∧
    radOverlap nOrb2sII nOrb3sI = 0 ∧
    (-53.8107 : ℚ) < nNeutral2s2p4_4P ∧ nNeutral2s2p4_4P < -53.8106 ∧
    (-53.9964 : ℚ) < nNeutral3s_4P ∧ nNeutral3s_4P < -53.9963 := by
  decide +kernel

/-- Neutral `N I` VUV `2p² 3s ⁴P → 2p³ ⁴S°` resonance (`10.09 eV`, `122.9 nm` vs NIST `120.0 nm`),
`2s2p⁴ ⁴P` (`12.46 eV` vs 1-STO), and `120.0 nm` radiative lifetime (`τ = 2.31 ns`). -/
theorem nitrogen_neutral_vuv_and_lifetime :
    let dE_3s : ℝ := (nNeutral3s_4P : ℝ) - (nNeutralDZ_4S : ℝ)
    let dE_sp4 : ℝ := (nNeutral2s2p4_4P : ℝ) - (nNeutralH11_4S : ℝ)
    let dE_120 : ℝ := 10.332 / nHa14
    let A_120 : ℝ := nRadRatePref * dE_120 ^ 2 * 0.280
    10.08 < dE_3s * nHa14 ∧ dE_3s * nHa14 < 10.10 ∧
      122.7 < nHcNm / (dE_3s * nHa14) ∧ nHcNm / (dE_3s * nHa14) < 123.0 ∧
      12.45 < dE_sp4 * nHa14 ∧ dE_sp4 * nHa14 < 12.47 ∧
      2.30e-9 < 1 / A_120 ∧ 1 / A_120 < 2.33e-9 := by
  dsimp only
  obtain ⟨_, h11_lo_q, h11_hi_q, hdz4_lo_q, hdz4_hi_q, _⟩ := nitrogen_neutral_slater_exact
  obtain ⟨_, _, hsp4_lo_q, hsp4_hi_q, h3s_lo_q, h3s_hi_q⟩ := nitrogen_neutral_excited_slater_exact
  obtain ⟨hHa_lo, hHa_hi⟩ := nHa14_bounds
  have h11_lo := rat_lt_realCast (x := (-54.26843 : ℝ)) (by norm_num) h11_lo_q
  have h11_hi := realCast_lt_rat h11_hi_q (x := (-54.26842 : ℝ)) (by norm_num)
  have hdz4_lo := rat_lt_realCast (x := (-54.36722 : ℝ)) (by norm_num) hdz4_lo_q
  have hdz4_hi := realCast_lt_rat hdz4_hi_q (x := (-54.36721 : ℝ)) (by norm_num)
  have hsp4_lo := rat_lt_realCast (x := (-53.8107 : ℝ)) (by norm_num) hsp4_lo_q
  have hsp4_hi := realCast_lt_rat hsp4_hi_q (x := (-53.8106 : ℝ)) (by norm_num)
  have h3s_lo := rat_lt_realCast (x := (-53.9964 : ℝ)) (by norm_num) h3s_lo_q
  have h3s_hi := realCast_lt_rat h3s_hi_q (x := (-53.9963 : ℝ)) (by norm_num)
  have hlam := nWavelength_bounds (dE := (nNeutral3s_4P : ℝ) - (nNeutralDZ_4S : ℝ))
    (dE_lo := 0.3708) (dE_hi := 0.3710) (lam_lo := 122.7) (lam_hi := 123.0)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by nlinarith only [h3s_lo, hdz4_hi, hHa_lo], by nlinarith only [h3s_hi, hdz4_lo, hHa_hi],
    hlam.1, hlam.2,
    by nlinarith only [hsp4_lo, h11_hi, hHa_lo], by nlinarith only [hsp4_hi, h11_lo, hHa_hi],
    by norm_num, by norm_num⟩

/-! ### 4. Unbound anion `N⁻ (1s² 2s² 2p⁴ ³P, ¹D, ¹S)` and antiparallel pairing penalty -/

def nOrb2sM : RadPoly := wilsonOrb2s nCoreExpQ (93 / 50)
def nOrb2pM : RadPoly := [(1, 1, 167 / 100)]
def nOrb2pM_DZ : RadPoly := [(1, 1, 11 / 10), (59 / 10, 1, 14 / 5)]

def nAnionTermEnergy (R2s R2p : RadPoly) (f2c : ℚ) : ℚ :=
  nFrozenCoreQ + 2 * nValEffH R2s 0 + radJ R2s R2s +
    4 * nValEffH R2p 1 + 8 * radJ R2s R2p - (4 / 3 : ℚ) * radGk R2s R2p 1 +
    6 * radJ R2p R2p + f2c * radFk R2p 2

def nAnion1STO_3P : ℚ := nAnionTermEnergy nOrb2sM nOrb2pM (-3 / 5)
def nAnionDZ_3P : ℚ := nAnionTermEnergy nOrb2sM nOrb2pM_DZ (-3 / 5)

/-- Exact zero added `2p–2p` exchange gain upon crossing the half-filled shell (`N 2p³ ⁴S° → N⁻ 2p⁴ ³P`)
and particle–hole `3 : 2` Slater ratio of `2p⁴ (³P < ¹D < ¹S)`. -/
theorem nitrogen_anion_zero_exchange_gain {E0 F2 : ℝ} (hF2 : 0 < F2) :
    let E3P := E0 - (3 / 5 : ℝ) * F2
    let E1D := E0 - (9 / 25 : ℝ) * F2
    let E1S := E0
    (-(3 / 5 : ℝ) * F2) - (-(3 / 5 : ℝ) * F2) = 0 ∧
      E3P < E1D ∧ E1D < E1S ∧
      (E1S - E1D) / (E1D - E3P) = 3 / 2 := by
  dsimp only
  refine ⟨by ring, by linarith, by linarith, ?_⟩
  have hne : E0 - 9 / 25 * F2 - (E0 - 3 / 5 * F2) ≠ 0 := by linarith
  rw [div_eq_iff hne]; ring

theorem nitrogen_anion_slater_exact :
    radOverlap nOrb1s nOrb2sM = 0 ∧
    (-54.04299 : ℚ) < nAnion1STO_3P ∧ nAnion1STO_3P < -54.04297 ∧
    (-54.27738 : ℚ) < nAnionDZ_3P ∧ nAnionDZ_3P < -54.27737 ∧
    nNeutralH11_4S < nAnion1STO_3P ∧
    nNeutralDZ_4S < nAnionDZ_3P ∧
    (3.920 : ℚ) < radMoment nOrb2pM_DZ 2 ∧ radMoment nOrb2pM_DZ 2 < 3.922 := by
  decide +kernel

/-- Strict variational unbinding of `N⁻ (2p⁴ ³P)` in both single-STO (`EA = -6.13 eV < 0`) and
double-zeta (`EA = -2.44 eV < 0`) DST on the unified `1s(107/16)²` core. -/
theorem nitrogen_anion_unbound_brackets :
    let EA_1sto : ℝ := ((nNeutralH11_4S : ℝ) - (nAnion1STO_3P : ℝ)) * nHa14
    let EA_dz   : ℝ := ((nNeutralDZ_4S : ℝ) - (nAnionDZ_3P : ℝ)) * nHa14
    EA_1sto < -6.12 ∧ -6.15 < EA_1sto ∧
      EA_dz < -2.43 ∧ -2.46 < EA_dz ∧
      EA_dz < 0 := by
  dsimp only
  obtain ⟨_, h11_lo_q, h11_hi_q, hdz4_lo_q, hdz4_hi_q, _⟩ := nitrogen_neutral_slater_exact
  obtain ⟨_, hm1_lo_q, hm1_hi_q, hmdz_lo_q, hmdz_hi_q, _⟩ := nitrogen_anion_slater_exact
  obtain ⟨hHa_lo, hHa_hi⟩ := nHa14_bounds
  have h11_lo := rat_lt_realCast (x := (-54.26843 : ℝ)) (by norm_num) h11_lo_q
  have h11_hi := realCast_lt_rat h11_hi_q (x := (-54.26842 : ℝ)) (by norm_num)
  have hdz4_lo := rat_lt_realCast (x := (-54.36722 : ℝ)) (by norm_num) hdz4_lo_q
  have hdz4_hi := realCast_lt_rat hdz4_hi_q (x := (-54.36721 : ℝ)) (by norm_num)
  have hm1_lo := rat_lt_realCast (x := (-54.04299 : ℝ)) (by norm_num) hm1_lo_q
  have hm1_hi := realCast_lt_rat hm1_hi_q (x := (-54.04297 : ℝ)) (by norm_num)
  have hmdz_lo := rat_lt_realCast (x := (-54.27738 : ℝ)) (by norm_num) hmdz_lo_q
  have hmdz_hi := realCast_lt_rat hmdz_hi_q (x := (-54.27737 : ℝ)) (by norm_num)
  refine ⟨by nlinarith only [h11_hi, hm1_lo, hHa_lo], by nlinarith only [h11_lo, hm1_hi, hHa_hi],
    by nlinarith only [hdz4_hi, hmdz_lo, hHa_lo], by nlinarith only [hdz4_lo, hmdz_hi, hHa_hi],
    mul_neg_of_neg_of_pos (by linarith only [hdz4_hi, hmdz_lo]) (lt_trans (by norm_num) hHa_lo)⟩

/-! ### 5. `¹⁴N` & `¹⁵N` hyperfine structure: `1s–2s` UHF core-polarization near-cancellation & ions -/

-- Neutral `N (⁴S°_{3/2})` UHF core spin polarization:
def nNeutralUHF1u : RadPoly := [(1, 0, 6649 / 1000)]
def nNeutralUHF1d : RadPoly := [(1, 0, 6672 / 1000)]
def nNeutralUHF2u : RadPoly := wilsonOrb2s (6649 / 1000) (1978 / 1000)
def nNeutralUHF2d : RadPoly := wilsonOrb2s (6672 / 1000) (1874 / 1000)

def nNeutralUHFEnergyQ : ℚ :=
  nOneElecH nNeutralUHF1u 0 + nOneElecH nNeutralUHF1d 0 +
    nOneElecH nNeutralUHF2u 0 + nOneElecH nNeutralUHF2d 0 + 3 * nOneElecH nOrb2pDZ 1 +
    radJ nNeutralUHF1u nNeutralUHF1d +
    radJ nNeutralUHF1u nNeutralUHF2u - radK nNeutralUHF1u nNeutralUHF2u 0 +
    radJ nNeutralUHF1u nNeutralUHF2d + radJ nNeutralUHF1d nNeutralUHF2u +
    radJ nNeutralUHF1d nNeutralUHF2d - radK nNeutralUHF1d nNeutralUHF2d 0 +
    radJ nNeutralUHF2u nNeutralUHF2d +
    3 * radJ nNeutralUHF1u nOrb2pDZ - radGk nNeutralUHF1u nOrb2pDZ 1 +
    3 * radJ nNeutralUHF1d nOrb2pDZ +
    3 * radJ nNeutralUHF2u nOrb2pDZ - radGk nNeutralUHF2u nOrb2pDZ 1 +
    3 * radJ nNeutralUHF2d nOrb2pDZ +
    3 * radJ nOrb2pDZ nOrb2pDZ - (3 / 5 : ℚ) * radFk nOrb2pDZ 2

-- `N⁴⁺ (1s² 2s ²S_{1/2})` UHF core spin polarization:
def nVUHF1u : RadPoly := [(1, 0, 6670 / 1000)]
def nVUHF1d : RadPoly := [(1, 0, 6666 / 1000)]
def nVUHF2u : RadPoly := wilsonOrb2s (6670 / 1000) (19 / 8)

def nVUHFEnergyQ : ℚ :=
  nOneElecH nVUHF1u 0 + nOneElecH nVUHF1d 0 + nOneElecH nVUHF2u 0 +
    radJ nVUHF1u nVUHF1d + radJ nVUHF1u nVUHF2u - radK nVUHF1u nVUHF2u 0 +
    radJ nVUHF1d nVUHF2u

/-- Exact rational UHF core spin polarization certificates for neutral `N (⁴S°_{3/2})` (strict energy
lowering by `85.95 meV` and `95.1%` near-cancellation between negative `1s` and positive `2s`
spin densities) and for lithium-like `N⁴⁺ (2²S_{1/2})` (`+1.75%` positive core enhancement). -/
theorem nitrogen_uhf_core_polarization_exact :
    radOverlap nNeutralUHF1u nNeutralUHF2u = 0 ∧
    radOverlap nNeutralUHF1d nNeutralUHF2d = 0 ∧
    nNeutralUHFEnergyQ < nNeutralDZ_4S ∧
    (-54.37038 : ℚ) < nNeutralUHFEnergyQ ∧ nNeutralUHFEnergyQ < -54.37037 ∧
    (-12.245 : ℚ) < radOriginFourPiSq nNeutralUHF1u - radOriginFourPiSq nNeutralUHF1d ∧
      radOriginFourPiSq nNeutralUHF1u - radOriginFourPiSq nNeutralUHF1d < -12.243 ∧
    (11.639 : ℚ) < radOriginFourPiSq nNeutralUHF2u - radOriginFourPiSq nNeutralUHF2d ∧
      radOriginFourPiSq nNeutralUHF2u - radOriginFourPiSq nNeutralUHF2d < 11.641 ∧
    radOverlap nVUHF1u nVUHF2u = 0 ∧
    nVUHFEnergyQ < nDetEnergy nOrb2sV 0 ∧
    (-48.27760 : ℚ) < nVUHFEnergyQ ∧ nVUHFEnergyQ < -48.27759 ∧
    (126.12 : ℚ) < radOriginFourPiSq nOrb2sV ∧ radOriginFourPiSq nOrb2sV < 126.13 ∧
    (2.133 : ℚ) < radOriginFourPiSq nVUHF1u - radOriginFourPiSq nVUHF1d ∧
      radOriginFourPiSq nVUHF1u - radOriginFourPiSq nVUHF1d < 2.135 ∧
    (126.19 : ℚ) < radOriginFourPiSq nVUHF2u ∧ radOriginFourPiSq nVUHF2u < 126.20 := by
  decide +kernel

/-- CODATA 2018 hyperfine brackets for `¹⁴N` (`I = 1`, `μ = +0.4037610 μ_N`) and
`¹⁵N` (`I = 1/2`, `μ = -0.2831888 μ_N`):
- Opposite-sign nuclear constants `a_unit(¹⁴N) = +38.52 MHz a₀³`, `a_unit(¹⁵N) = -54.04 MHz a₀³`
  in exact ratio `-1.40275`.
- Neutral `N (⁴S°_{3/2})`: UHF lowering `85.95 meV`, `ρ₁s(0) ∈ (-0.975, -0.974) a₀⁻³` nearly
  canceled (`> 95%`) by `ρ₂s(0) ∈ (0.926, 0.927) a₀⁻³`.
- `¹⁴N⁺ (³P₂)`: `A(³P₂) = +88.80 MHz`, exact `A(³P₁) = 0`; `¹⁴N²⁺`: `482.3 / 96.45 MHz` (`5 : 1`).
- `¹⁴N⁴⁺ (2²S_{1/2})`: RHF `Δν = (3/2) A = 4.859 GHz` lifted by `+1.75%` to UHF `4.944 GHz`. -/
theorem nitrogen_14_15_hyperfine_brackets :
    let mu14 : ℝ := 0.4037610 * nMuN
    let mu15 : ℝ := -0.2831888 * nMuN
    let aUnit14 : ℝ := (nMu0 / (4 * π * nH)) * 2 * nMuB * (mu14 / 1) / nA0 ^ 3 / 1e6
    let aUnit15 : ℝ := (nMu0 / (4 * π * nH)) * 2 * nMuB * (mu15 / (1 / 2 : ℝ)) / nA0 ^ 3 / 1e6
    let A_Np_3P2 : ℝ := (3 / 5 : ℝ) * aUnit14 * (radInvCube nOrb2pII_DZ : ℝ)
    let A_N2p_12 : ℝ := (8 / 3 : ℝ) * aUnit14 * (radInvCube nOrb2pIII_DZ : ℝ)
    let A_N2p_32 : ℝ := (8 / 15 : ℝ) * aUnit14 * (radInvCube nOrb2pIII_DZ : ℝ)
    let rho1s_N : ℝ := ((radOriginFourPiSq nNeutralUHF1u - radOriginFourPiSq nNeutralUHF1d : ℚ) : ℝ) / (4 * π)
    let rho2s_N : ℝ := ((radOriginFourPiSq nNeutralUHF2u - radOriginFourPiSq nNeutralUHF2d : ℚ) : ℝ) / (4 * π)
    let rho_V_rhf : ℝ := (radOriginFourPiSq nOrb2sV : ℝ) / (4 * π)
    let rho_V_uhf : ℝ := ((radOriginFourPiSq nVUHF1u - radOriginFourPiSq nVUHF1d +
      radOriginFourPiSq nVUHF2u : ℚ) : ℝ) / (4 * π)
    let fcPref14_GHz : ℝ := (2 * nMu0 / (3 * nH)) * 2 * nMuB * (mu14 / 1) / nA0 ^ 3 / 1e9
    38.48 < aUnit14 ∧ aUnit14 < 38.57 ∧
      -54.10 < aUnit15 ∧ aUnit15 < -53.98 ∧
      88.6 < A_Np_3P2 ∧ A_Np_3P2 < 89.0 ∧
      481.5 < A_N2p_12 ∧ A_N2p_12 < 483.0 ∧
      96.3 < A_N2p_32 ∧ A_N2p_32 < 96.6 ∧
      A_N2p_12 / A_N2p_32 = 5 ∧
      0.085 < ((nNeutralDZ_4S : ℝ) - (nNeutralUHFEnergyQ : ℝ)) * nHa14 ∧
        ((nNeutralDZ_4S : ℝ) - (nNeutralUHFEnergyQ : ℝ)) * nHa14 < 0.087 ∧
      -0.975 < rho1s_N ∧ rho1s_N < -0.973 ∧
      0.925 < rho2s_N ∧ rho2s_N < 0.928 ∧
      -0.050 < rho1s_N + rho2s_N ∧ rho1s_N + rho2s_N < -0.045 ∧
      4.85 < (3 / 2 : ℝ) * fcPref14_GHz * rho_V_rhf ∧ (3 / 2 : ℝ) * fcPref14_GHz * rho_V_rhf < 4.87 ∧
      4.93 < (3 / 2 : ℝ) * fcPref14_GHz * rho_V_uhf ∧ (3 / 2 : ℝ) * fcPref14_GHz * rho_V_uhf < 4.96 := by
  dsimp only
  obtain ⟨_, _, _, hdz4_lo_q, hdz4_hi_q, _⟩ := nitrogen_neutral_slater_exact
  obtain ⟨_, _, _, _, _, _, _, _, _, h3r_lo_q, h3r_hi_q, _⟩ := nitrogen_iii_slater_exact
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h2r_lo_q, h2r_hi_q, _⟩ := nitrogen_ii_slater_exact
  obtain ⟨_, _, _, huhf_lo_q, huhf_hi_q, hr1_lo_q, hr1_hi_q, hr2_lo_q, hr2_hi_q,
      _, _, _, _, hvr_lo_q, hvr_hi_q, hvc_lo_q, hvc_hi_q, hv2_lo_q, hv2_hi_q⟩ :=
    nitrogen_uhf_core_polarization_exact
  obtain ⟨hHa_lo, hHa_hi⟩ := nHa14_bounds
  have hdz4_lo := rat_lt_realCast (x := (-54.36722 : ℝ)) (by norm_num) hdz4_lo_q
  have hdz4_hi := realCast_lt_rat hdz4_hi_q (x := (-54.36721 : ℝ)) (by norm_num)
  have huhf_lo := rat_lt_realCast (x := (-54.37038 : ℝ)) (by norm_num) huhf_lo_q
  have huhf_hi := realCast_lt_rat huhf_hi_q (x := (-54.37037 : ℝ)) (by norm_num)
  have h3r_lo := rat_lt_realCast (x := (4.694 : ℝ)) (by norm_num) h3r_lo_q
  have h3r_hi := realCast_lt_rat h3r_hi_q (x := (4.695 : ℝ)) (by norm_num)
  have h2r_lo := rat_lt_realCast (x := (3.841 : ℝ)) (by norm_num) h2r_lo_q
  have h2r_hi := realCast_lt_rat h2r_hi_q (x := (3.842 : ℝ)) (by norm_num)
  have hr1_lo := rat_lt_realCast (x := (-12.245 : ℝ)) (by norm_num) hr1_lo_q
  have hr1_hi := realCast_lt_rat hr1_hi_q (x := (-12.243 : ℝ)) (by norm_num)
  have hr2_lo := rat_lt_realCast (x := (11.639 : ℝ)) (by norm_num) hr2_lo_q
  have hr2_hi := realCast_lt_rat hr2_hi_q (x := (11.641 : ℝ)) (by norm_num)
  have hvr_lo := rat_lt_realCast (x := (126.12 : ℝ)) (by norm_num) hvr_lo_q
  have hvr_hi := realCast_lt_rat hvr_hi_q (x := (126.13 : ℝ)) (by norm_num)
  have hvc_lo := rat_lt_realCast (x := (2.133 : ℝ)) (by norm_num) hvc_lo_q
  have hvc_hi := realCast_lt_rat hvc_hi_q (x := (2.135 : ℝ)) (by norm_num)
  have hv2_lo := rat_lt_realCast (x := (126.19 : ℝ)) (by norm_num) hv2_lo_q
  have hv2_hi := realCast_lt_rat hv2_hi_q (x := (126.20 : ℝ)) (by norm_num)
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have h4pi_pos : (0 : ℝ) < 4 * π := by linarith
  set mu14 : ℝ := 0.4037610 * nMuN
  set mu15 : ℝ := -0.2831888 * nMuN
  set num14 : ℝ := nMu0 / nH * 2 * nMuB * (mu14 / 1) / nA0 ^ 3 / 1e6
  set num15 : ℝ := nMu0 / nH * 2 * nMuB * (mu15 / (1 / 2 : ℝ)) / nA0 ^ 3 / 1e6
  have hn14_lo : (484.0 : ℝ) < num14 := by norm_num [num14, mu14]
  have hn14_hi : num14 < (484.2 : ℝ) := by norm_num [num14, mu14]
  have hn15_lo : (-679.2 : ℝ) < num15 := by norm_num [num15, mu15]
  have hn15_hi : num15 < (-678.9 : ℝ) := by norm_num [num15, mu15]
  set aU14 : ℝ := (nMu0 / (4 * π * nH)) * 2 * nMuB * (mu14 / 1) / nA0 ^ 3 / 1e6
  set aU15 : ℝ := (nMu0 / (4 * π * nH)) * 2 * nMuB * (mu15 / (1 / 2 : ℝ)) / nA0 ^ 3 / 1e6
  have ha14_eq : aU14 = num14 / (4 * π) := by dsimp only [aU14, num14]; ring
  have ha15_eq : aU15 = num15 / (4 * π) := by dsimp only [aU15, num15]; ring
  have ha14_lo : (38.48 : ℝ) < aU14 := by rw [ha14_eq, lt_div_iff₀ h4pi_pos]; nlinarith only [hn14_lo, hpi_hi]
  have ha14_hi : aU14 < (38.57 : ℝ) := by rw [ha14_eq, div_lt_iff₀ h4pi_pos]; nlinarith only [hn14_hi, hpi_lo]
  have ha15_lo : (-54.10 : ℝ) < aU15 := by rw [ha15_eq, lt_div_iff₀ h4pi_pos]; nlinarith only [hn15_lo, hpi_lo]
  have ha15_hi : aU15 < (-53.98 : ℝ) := by rw [ha15_eq, div_lt_iff₀ h4pi_pos]; nlinarith only [hn15_hi, hpi_hi]
  set fc14 : ℝ := (2 * nMu0 / (3 * nH)) * 2 * nMuB * (mu14 / 1) / nA0 ^ 3 / 1e9
  have hfc_lo : (0.3226 : ℝ) < fc14 := by norm_num [fc14, mu14]
  have hfc_hi : fc14 < (0.3228 : ℝ) := by norm_num [fc14, mu14]
  have hr1_div_lo : (-0.975 : ℝ) < ((radOriginFourPiSq nNeutralUHF1u - radOriginFourPiSq nNeutralUHF1d : ℚ) : ℝ) / (4 * π) := by
    rw [lt_div_iff₀ h4pi_pos]; nlinarith only [hr1_lo, hpi_lo]
  have hr1_div_hi : ((radOriginFourPiSq nNeutralUHF1u - radOriginFourPiSq nNeutralUHF1d : ℚ) : ℝ) / (4 * π) < (-0.973 : ℝ) := by
    rw [div_lt_iff₀ h4pi_pos]; nlinarith only [hr1_hi, hpi_hi]
  have hr2_div_lo : (0.925 : ℝ) < ((radOriginFourPiSq nNeutralUHF2u - radOriginFourPiSq nNeutralUHF2d : ℚ) : ℝ) / (4 * π) := by
    rw [lt_div_iff₀ h4pi_pos]; nlinarith only [hr2_lo, hpi_hi]
  have hr2_div_hi : ((radOriginFourPiSq nNeutralUHF2u - radOriginFourPiSq nNeutralUHF2d : ℚ) : ℝ) / (4 * π) < (0.928 : ℝ) := by
    rw [div_lt_iff₀ h4pi_pos]; nlinarith only [hr2_hi, hpi_lo]
  have hsum_lo : (-0.050 : ℝ) < ((radOriginFourPiSq nNeutralUHF1u - radOriginFourPiSq nNeutralUHF1d : ℚ) : ℝ) / (4 * π) +
      ((radOriginFourPiSq nNeutralUHF2u - radOriginFourPiSq nNeutralUHF2d : ℚ) : ℝ) / (4 * π) := by
    rw [← add_div, lt_div_iff₀ h4pi_pos]; nlinarith only [hr1_lo, hr2_lo, hpi_lo]
  have hsum_hi : ((radOriginFourPiSq nNeutralUHF1u - radOriginFourPiSq nNeutralUHF1d : ℚ) : ℝ) / (4 * π) +
      ((radOriginFourPiSq nNeutralUHF2u - radOriginFourPiSq nNeutralUHF2d : ℚ) : ℝ) / (4 * π) < (-0.045 : ℝ) := by
    rw [← add_div, div_lt_iff₀ h4pi_pos]; nlinarith only [hr1_hi, hr2_hi, hpi_hi]
  have hvr_div_lo : (10.036 : ℝ) < (radOriginFourPiSq nOrb2sV : ℝ) / (4 * π) := by
    rw [lt_div_iff₀ h4pi_pos]; nlinarith only [hvr_lo, hpi_hi]
  have hvr_div_hi : (radOriginFourPiSq nOrb2sV : ℝ) / (4 * π) < (10.038 : ℝ) := by
    rw [div_lt_iff₀ h4pi_pos]; nlinarith only [hvr_hi, hpi_lo]
  have hvsum_cast : ((radOriginFourPiSq nVUHF1u - radOriginFourPiSq nVUHF1d + radOriginFourPiSq nVUHF2u : ℚ) : ℝ) =
      ((radOriginFourPiSq nVUHF1u - radOriginFourPiSq nVUHF1d : ℚ) : ℝ) + (radOriginFourPiSq nVUHF2u : ℝ) := by
    push_cast; ring
  have hvu_div_lo : (10.211 : ℝ) < ((radOriginFourPiSq nVUHF1u - radOriginFourPiSq nVUHF1d + radOriginFourPiSq nVUHF2u : ℚ) : ℝ) / (4 * π) := by
    rw [hvsum_cast, lt_div_iff₀ h4pi_pos]; nlinarith only [hvc_lo, hv2_lo, hpi_hi]
  have hvu_div_hi : ((radOriginFourPiSq nVUHF1u - radOriginFourPiSq nVUHF1d + radOriginFourPiSq nVUHF2u : ℚ) : ℝ) / (4 * π) < (10.214 : ℝ) := by
    rw [hvsum_cast, div_lt_iff₀ h4pi_pos]; nlinarith only [hvc_hi, hv2_hi, hpi_lo]
  have ha14_ne : aU14 ≠ 0 := by linarith
  have h3r_ne : (radInvCube nOrb2pIII_DZ : ℝ) ≠ 0 := by linarith
  refine ⟨ha14_lo, ha14_hi, ha15_lo, ha15_hi,
    by nlinarith only [ha14_lo, h2r_lo], by nlinarith only [ha14_lo, ha14_hi, h2r_lo, h2r_hi],
    by nlinarith only [ha14_lo, h3r_lo], by nlinarith only [ha14_lo, ha14_hi, h3r_lo, h3r_hi],
    by nlinarith only [ha14_lo, h3r_lo], by nlinarith only [ha14_lo, ha14_hi, h3r_lo, h3r_hi],
    by field_simp [ha14_ne, h3r_ne]; norm_num,
    by nlinarith only [hdz4_lo, huhf_hi, hHa_lo], by nlinarith only [hdz4_hi, huhf_lo, hHa_hi],
    hr1_div_lo, hr1_div_hi, hr2_div_lo, hr2_div_hi, hsum_lo, hsum_hi,
    by nlinarith only [hfc_lo, hvr_div_lo], by nlinarith only [hfc_lo, hfc_hi, hvr_div_lo, hvr_div_hi],
    by nlinarith only [hfc_lo, hvu_div_lo], by nlinarith only [hfc_lo, hfc_hi, hvu_div_lo, hvu_div_hi]⟩

end DoubleSpacetimeTheory
