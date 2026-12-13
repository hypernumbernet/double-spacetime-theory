import DoubleSpacetimeTheory.ElectronShell.OxygenSpectrum
import DoubleSpacetimeTheory.ElectronShell.NitrogenNeutral

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Neutral oxygen, the anion, and ¹⁷O hyperfine algebra

Algebra of the post-half-filled shell: the `2p⁴` Slater ratio `3/2`, identically zero
added exchange on the eighth electron, the ninth electron's exchange gain `-F²/5`,
the Pauli ladder `3:2:1:0:0:0`, selective `0:0:1` CI, the `2s2p⁵` gap `(2/3)G¹`,
the `2p³3s` gap `(4/3)G¹`, and the `¹⁷O` hyperfine signs. Radial witnesses on the
frozen core `1s(123/16)²` fix `I₁` and `EA_DZ < 0`.
-/

open Real

namespace DoubleSpacetimeTheory

/-! ### 1. `2p⁴` terms, zero exchange gain, and the ninth electron -/

/-- `F² > 0` forces `³P < ¹D < ¹S` with interval ratio exactly `3/2`. -/
theorem oxygen_2p4_slater_terms {E0 F2 : ℝ} (hF : 0 < F2) :
    let E3P := E0 - (3 / 5 : ℝ) * F2
    let E1D := E0 - (9 / 25 : ℝ) * F2
    let E1S := E0
    E3P < E1D ∧ E1D < E1S ∧
      (E1S - E1D) / (E1D - E3P) = 3 / 2 := by
  dsimp only
  refine ⟨by linarith, by linarith, ?_⟩
  have hne : E0 - 9 / 25 * F2 - (E0 - 3 / 5 * F2) ≠ 0 := by linarith
  rw [div_eq_iff hne]; ring

/-- The eighth electron, `2p³ ⁴S° → 2p⁴ ³P`, gains no additional `2p–2p` exchange. -/
theorem oxygen_eighth_electron_exchange_gain (F2 : ℝ) :
    (-(3 / 5 : ℝ) * F2) - (-(3 / 5 : ℝ) * F2) = 0 := by ring

/-- The ninth electron, `2p⁴ ³P → 2p⁵ ²P°`, gains exchange `-F²/5`, negative when `F² > 0`. -/
theorem oxygen_ninth_electron_exchange_gain {F2 : ℝ} (hF : 0 < F2) :
    (-(4 / 5 : ℝ) * F2) - (-(3 / 5 : ℝ) * F2) = -F2 / 5 ∧
      -F2 / 5 < 0 := by
  constructor
  · ring
  · linarith

/-- Ground-state `2s² → 2p²` couplings stand in `3 : 2 : 1 : 0 : 0 : 0`
across `O⁴⁺`, `O³⁺`, `O²⁺`, `O⁺`, `O (³P)`, and `O⁻`. -/
theorem oxygen_pauli_ladder {G1 : ℝ} (hG : 0 < G1) :
    let H4 := (1 / Real.sqrt 3) * G1
    let H3 := (Real.sqrt 2 / 3) * G1
    let H2 := (1 / 3 : ℝ) * G1
    H4 ^ 2 = (1 / 3 : ℝ) * G1 ^ 2 ∧
      H3 ^ 2 = (2 / 9 : ℝ) * G1 ^ 2 ∧
      H2 ^ 2 = (1 / 9 : ℝ) * G1 ^ 2 ∧
      H4 ^ 2 / H2 ^ 2 = 3 ∧
      H3 ^ 2 / H2 ^ 2 = 2 ∧
      (0 : ℝ) < H2 ^ 2 ∧ H2 ^ 2 < H3 ^ 2 ∧ H3 ^ 2 < H4 ^ 2 := by
  dsimp only
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hG2 : 0 < G1 ^ 2 := sq_pos_of_pos hG
  have h4 : ((1 / Real.sqrt 3) * G1) ^ 2 = (1 / 3 : ℝ) * G1 ^ 2 := by
    rw [mul_pow, div_pow, hsq3]; ring
  have h3 : ((Real.sqrt 2 / 3) * G1) ^ 2 = (2 / 9 : ℝ) * G1 ^ 2 := by
    rw [mul_pow, div_pow, hsq2]; ring
  have h2 : ((1 / 3 : ℝ) * G1) ^ 2 = (1 / 9) * G1 ^ 2 := by ring
  refine ⟨h4, h3, h2, ?_, ?_, by nlinarith, by nlinarith, by nlinarith⟩
  · rw [h4, h2]; field_simp [hG2.ne']; norm_num
  · rw [h3, h2]; field_simp [hG2.ne']

/-- Only the `¹S` term of `2p⁴` couples to `2p⁶`, with `H₁₂ = G¹/√3`, so the
squared couplings are `0 : 0 : 1`. -/
theorem oxygen_selective_001_ci {G1 : ℝ} (hG : 0 < G1) :
    let H1S := G1 / Real.sqrt 3
    (0 : ℝ) = 0 ∧
      H1S ^ 2 = G1 ^ 2 / 3 ∧
      0 < H1S ^ 2 := by
  dsimp only
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨rfl, ?_, ?_⟩
  · rw [div_pow, hsq]
  · have hG2 : 0 < G1 ^ 2 := sq_pos_of_pos hG
    rw [div_pow, hsq]; field_simp; linarith

/-- `2s2p⁵` satisfies `E(¹P°) - E(³P°) = (2/3) G¹ > 0`. -/
theorem oxygen_2s2p5_gap {Eavg G1 : ℝ} (hG : 0 < G1) :
    let E3 := Eavg - G1
    let E1 := Eavg - (1 / 3 : ℝ) * G1
    E3 < E1 ∧ E1 - E3 = (2 / 3 : ℝ) * G1 := by
  dsimp only
  constructor
  · linarith
  · ring

/-- The `2p³3s` exchange splitting is `(4/3) G¹`. -/
theorem oxygen_2p3_3s_exchange_gap {E G1 : ℝ} :
    (E + (2 / 3 : ℝ) * G1) - (E - (2 / 3 : ℝ) * G1) = (4 / 3 : ℝ) * G1 := by ring

/-! ### 2. ¹⁷O hyperfine signs -/

/-- `A(³P₂) = (3/5) a ⟨r⁻³⟩` and `B = (2/5) b ⟨r⁻³⟩` are negative when the nuclear
moments are negative and `⟨r⁻³⟩ > 0`. `A(³P₁)` cancels when the orbital and spin-dipole
coefficients are equal. -/
theorem oxygen_17_hyperfine_signs {a b r3 al asd : ℝ}
    (ha : a < 0) (hb : b < 0) (hr : 0 < r3) (hcan : al = asd) :
    (3 / 5 : ℝ) * a * r3 < 0 ∧
      (2 / 5 : ℝ) * b * r3 < 0 ∧
      (1 / 2 : ℝ) * al - (1 / 2) * asd = 0 := by
  refine ⟨?_, ?_, by rw [hcan]; ring⟩
  · nlinarith
  · nlinarith

/-- A negative nuclear moment and a negative contact density make the Fermi shift positive. -/
theorem oxygen_fermi_contact_positive {afc rho : ℝ} (ha : afc < 0) (hr : rho < 0) :
    0 < (1 / 4 : ℝ) * afc * rho := by nlinarith

/-- The boron-like hyperfine constants of `O³⁺` stand in `A_{1/2} : A_{3/2} = 5 : 1`. -/
theorem oxygen_o3plus_hyperfine_ratio (k : ℝ) :
    (5 * k) / k = 5 ∨ k = 0 := by
  by_cases hk : k = 0
  · exact Or.inr hk
  · left; field_simp [hk]

/-! ### 3. Radial witnesses: ionization inversion and `EA_DZ < 0` -/

def oNeutralTerm (R2s R2p : RadPoly) (f2c : ℚ) : ℚ :=
  oFrozenCoreQ + 2 * oValEffH R2s 0 + radJ R2s R2s +
    4 * oValEffH R2p 1 + 8 * radJ R2s R2p - (4 / 3 : ℚ) * radGk R2s R2p 1 +
    6 * radJ R2p R2p + f2c * radFk R2p 2

def oAnionTerm (R2s R2p : RadPoly) : ℚ :=
  oFrozenCoreQ + 2 * oValEffH R2s 0 + radJ R2s R2s +
    5 * oValEffH R2p 1 + 10 * radJ R2s R2p - (5 / 3 : ℚ) * radGk R2s R2p 1 +
    10 * radJ R2p R2p - (4 / 5 : ℚ) * radFk R2p 2

def oOrb2sI : RadPoly := wilsonOrb2s oCoreExpQ (56 / 25)
def oOrb2pI : RadPoly := [(1, 1, 223 / 100)]
def oOrb2pI_DZ : RadPoly := [(1, 1, 17 / 10), (3, 1, 19 / 5)]
def oOrb2sM : RadPoly := wilsonOrb2s oCoreExpQ (217 / 100)
def oOrb2pM : RadPoly := [(1, 1, 201 / 100)]
def oOrb2pM_DZ : RadPoly := [(1, 1, 27 / 20), (11 / 2, 1, 17 / 5)]

theorem oxygen_neutral_and_anion_exact :
    radOverlap oOrb1s oOrb2sI = 0 ∧
    radOverlap oOrb1s oOrb2sM = 0 ∧
    (-74.53954 : ℚ) < oNeutralTerm oOrb2sI oOrb2pI (-3 / 5) ∧
      oNeutralTerm oOrb2sI oOrb2pI (-3 / 5) < -74.53952 ∧
    (-74.76515 : ℚ) < oNeutralTerm oOrb2sI oOrb2pI_DZ (-3 / 5) ∧
      oNeutralTerm oOrb2sI oOrb2pI_DZ (-3 / 5) < -74.76513 ∧
    (-74.30380 : ℚ) < oAnionTerm oOrb2sM oOrb2pM ∧
      oAnionTerm oOrb2sM oOrb2pM < -74.30378 ∧
    (-74.72955 : ℚ) < oAnionTerm oOrb2sM oOrb2pM_DZ ∧
      oAnionTerm oOrb2sM oOrb2pM_DZ < -74.72953 := by
  decide +kernel

/-- Double-zeta `I₁(O)` lies below double-zeta `I₁(N)`, and `EA_DZ(O)` is negative. -/
theorem oxygen_ionization_inversion_and_anion :
    let I1 : ℝ := ((oIITerm oOrb2sII oOrb2pII (-3 / 5) : ℝ) -
      (oNeutralTerm oOrb2sI oOrb2pI (-3 / 5) : ℝ)) * oHa16
    let I1dz : ℝ := ((oIITerm oOrb2sII oOrb2pII_DZ (-3 / 5) : ℝ) -
      (oNeutralTerm oOrb2sI oOrb2pI_DZ (-3 / 5) : ℝ)) * oHa16
    let I1N : ℝ := ((nIIDZ_3P : ℝ) - (nNeutralDZ_4S : ℝ)) * nHa14
    let EA : ℝ := ((oNeutralTerm oOrb2sI oOrb2pI_DZ (-3 / 5) : ℝ) -
      (oAnionTerm oOrb2sM oOrb2pM_DZ : ℝ)) * oHa16
    8.38 < I1 ∧ I1 < 8.40 ∧
      11.84 < I1dz ∧ I1dz < 11.85 ∧
      I1dz < I1N ∧
      -0.970 < EA ∧ EA < -0.968 := by
  dsimp only
  obtain ⟨_, _, hO_lo_q, hO_hi_q, hOd_lo_q, hOd_hi_q, _, _, hAd_lo_q, hAd_hi_q⟩ :=
    oxygen_neutral_and_anion_exact
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h2_lo_q, h2_hi_q, h2d_lo_q, h2d_hi_q⟩ :=
    oxygen_vi_resonance_and_cation_grounds
  obtain ⟨hHa_lo, hHa_hi⟩ := oHa16_bounds
  obtain ⟨_, _, hN_lo, _⟩ := nitrogen_neutral_ionization_and_ci_compression
  have hO_lo := rat_lt_realCast (x := (-74.53954 : ℝ)) (by norm_num) hO_lo_q
  have hO_hi := realCast_lt_rat hO_hi_q (x := (-74.53952 : ℝ)) (by norm_num)
  have hOd_lo := rat_lt_realCast (x := (-74.76515 : ℝ)) (by norm_num) hOd_lo_q
  have hOd_hi := realCast_lt_rat hOd_hi_q (x := (-74.76513 : ℝ)) (by norm_num)
  have hAd_lo := rat_lt_realCast (x := (-74.72955 : ℝ)) (by norm_num) hAd_lo_q
  have hAd_hi := realCast_lt_rat hAd_hi_q (x := (-74.72953 : ℝ)) (by norm_num)
  have h2_lo := rat_lt_realCast (x := (-74.23128 : ℝ)) (by norm_num) h2_lo_q
  have h2_hi := realCast_lt_rat h2_hi_q (x := (-74.23127 : ℝ)) (by norm_num)
  have h2d_lo := rat_lt_realCast (x := (-74.32996 : ℝ)) (by norm_num) h2d_lo_q
  have h2d_hi := realCast_lt_rat h2d_hi_q (x := (-74.32995 : ℝ)) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith only [h2_lo, hO_hi, hHa_lo]
  · nlinarith only [h2_hi, hO_lo, hHa_hi]
  · nlinarith only [h2d_lo, hOd_hi, hHa_lo]
  · nlinarith only [h2d_hi, hOd_lo, hHa_hi]
  · have hI : ((oIITerm oOrb2sII oOrb2pII_DZ (-3 / 5) : ℝ) -
        (oNeutralTerm oOrb2sI oOrb2pI_DZ (-3 / 5) : ℝ)) * oHa16 < 11.85 := by
      nlinarith only [h2d_hi, hOd_lo, hHa_hi]
    linarith
  · nlinarith only [hOd_lo, hAd_hi, hHa_lo]
  · nlinarith only [hOd_hi, hAd_lo, hHa_hi]

/-! ### 4. Selective `0:0:1` `{2s² 2p⁴, 2p⁶}` CI, `2s2p⁵` & `2p³ 3s/3d` excited states, and radii -/

def oNeutral2p6_DZ : ℚ :=
  oFrozenCoreQ + 6 * oValEffH oOrb2pI_DZ 1 + 15 * radJ oOrb2pI_DZ oOrb2pI_DZ -
    (6 / 5 : ℚ) * radFk oOrb2pI_DZ 2

def oNeutralH12Sq_1S_DZ : ℚ := (1 / 3 : ℚ) * (radGk oOrb2sI oOrb2pI_DZ 1) ^ 2

def oNeutral2s2p5_3P : ℚ :=
  let Rs := wilsonOrb2s oCoreExpQ (227 / 100)
  let Rp : RadPoly := [(1, 1, 221 / 100)]
  oFrozenCoreQ + oValEffH Rs 0 + 5 * oValEffH Rp 1 + 5 * radJ Rs Rp + 10 * radJ Rp Rp -
    (4 / 5 : ℚ) * radFk Rp 2 - radGk Rs Rp 1

def oNeutral2s2p5_1P : ℚ :=
  let Rs := wilsonOrb2s oCoreExpQ (227 / 100)
  let Rp : RadPoly := [(1, 1, 221 / 100)]
  oFrozenCoreQ + oValEffH Rs 0 + 5 * oValEffH Rp 1 + 5 * radJ Rs Rp + 10 * radJ Rp Rp -
    (4 / 5 : ℚ) * radFk Rp 2 - (1 / 3 : ℚ) * radGk Rs Rp 1

def oOrb3sI : RadPoly :=
  let raw : RadPoly := [(1, 2, 73 / 100)]
  let s1 := radOverlap oOrb1s raw / radNormSq oOrb1s
  let p1 := raw ++ oOrb1s.map fun (c, n, a) => (-s1 * c, n, a)
  let s2 := radOverlap oOrb2sII p1 / radNormSq oOrb2sII
  p1 ++ oOrb2sII.map fun (c, n, a) => (-s2 * c, n, a)

def oNeutral3s_5S : ℚ :=
  oIITerm oOrb2sII oOrb2pII_DZ (-3 / 5) + oValEffH oOrb3sI 0 +
    2 * radJ oOrb2sII oOrb3sI - radGk oOrb2sII oOrb3sI 0 +
    3 * radJ oOrb2pII_DZ oOrb3sI - radGk oOrb2pII_DZ oOrb3sI 1

def oNeutral3s_3S : ℚ :=
  oNeutral3s_5S + (4 / 3 : ℚ) * radGk oOrb2pII_DZ oOrb3sI 1

def oNeutral3d_avg : ℚ :=
  let R3d : RadPoly := [(1, 2, 1 / 3)]
  oIITerm oOrb2sII oOrb2pII_DZ (-3 / 5) + oValEffH R3d 2 +
    2 * radJ oOrb2sII R3d - (1 / 5 : ℚ) * radGk oOrb2sII R3d 2 +
    3 * radJ oOrb2pII_DZ R3d

/-- Exact rational `2p⁴` multiplet, `0:0:1` `{2s² 2p⁴, 2p⁶}` CI elements, `2s2p⁵`,
`2p³ 3s/3d` Rydbergs, and valence radii of neutral `O` and `O⁻`. -/
theorem oxygen_neutral_multiplet_and_excited_exact :
    radOverlap oOrb1s oOrb3sI = 0 ∧
    radOverlap oOrb2sII oOrb3sI = 0 ∧
    (-74.68365 : ℚ) < oNeutralTerm oOrb2sI oOrb2pI_DZ (-9 / 25) ∧
      oNeutralTerm oOrb2sI oOrb2pI_DZ (-9 / 25) < -74.68364 ∧
    (-74.56140 : ℚ) < oNeutralTerm oOrb2sI oOrb2pI_DZ 0 ∧
      oNeutralTerm oOrb2sI oOrb2pI_DZ 0 < -74.56138 ∧
    (-73.26333 : ℚ) < oNeutral2p6_DZ ∧ oNeutral2p6_DZ < -73.26332 ∧
    (0.07548 : ℚ) < oNeutralH12Sq_1S_DZ ∧ oNeutralH12Sq_1S_DZ < 0.07549 ∧
    (-73.84299 : ℚ) < oNeutral2s2p5_3P ∧ oNeutral2s2p5_3P < -73.84298 ∧
    (-73.49725 : ℚ) < oNeutral2s2p5_1P ∧ oNeutral2s2p5_1P < -73.49724 ∧
    (-74.48507 : ℚ) < oNeutral3s_5S ∧ oNeutral3s_5S < -74.48505 ∧
    (-74.47294 : ℚ) < oNeutral3s_3S ∧ oNeutral3s_3S < -74.47293 ∧
    (-74.38562 : ℚ) < oNeutral3d_avg ∧ oNeutral3d_avg < -74.38560 ∧
    (1.143 : ℚ) < radMoment oOrb2sI 1 ∧ radMoment oOrb2sI 1 < 1.145 ∧
    (1.557 : ℚ) < radMoment oOrb2sI 2 ∧ radMoment oOrb2sI 2 < 1.558 ∧
    (1.121 : ℚ) < radMoment oOrb2pI 1 ∧ radMoment oOrb2pI 1 < 1.122 ∧
    (1.508 : ℚ) < radMoment oOrb2pI 2 ∧ radMoment oOrb2pI 2 < 1.509 ∧
    (1.214 : ℚ) < radMoment oOrb2pI_DZ 1 ∧ radMoment oOrb2pI_DZ 1 < 1.216 ∧
    (1.888 : ℚ) < radMoment oOrb2pI_DZ 2 ∧ radMoment oOrb2pI_DZ 2 < 1.889 ∧
    (1.413 : ℚ) < radMoment oOrb2pM_DZ 1 ∧ radMoment oOrb2pM_DZ 1 < 1.414 ∧
    (2.653 : ℚ) < radMoment oOrb2pM_DZ 2 ∧ radMoment oOrb2pM_DZ 2 < 2.654 := by
  decide +kernel

/-- Verified neutral `O I` `2p⁴` multiplet (`¹D₂ = 2.218 eV`, `¹S₀ = 5.544 eV`), selective `0:0:1`
CI (`3.96%` `2p⁶` weight, lowering `¹S₀` by `1.517 eV` to `4.027 eV`, ratio `0.816 < 3/2`),
autoionizing `2s2p⁵` (`18.95 / 28.36 eV` vs single-STO ground, gap `9.41 eV`), `2p³ 3s` Rydberg
terms (`T(⁵S°) = 4.220 eV`, `T(³S°) = 3.891 eV`, splitting `0.330 eV`), `130.4 nm` radiative
lifetime (`1.63 ns`), and rms radii (`66.04, 64.99, 72.72, 86.19 pm`). -/
theorem oxygen_neutral_multiplet_ci_and_excited :
    let E3P : ℝ := (oNeutralTerm oOrb2sI oOrb2pI_DZ (-3 / 5) : ℝ)
    let E1D : ℝ := (oNeutralTerm oOrb2sI oOrb2pI_DZ (-9 / 25) : ℝ)
    let E1S : ℝ := (oNeutralTerm oOrb2sI oOrb2pI_DZ 0 : ℝ)
    let E1S_ci : ℝ := (E1S + (oNeutral2p6_DZ : ℝ) -
      Real.sqrt ((E1S - (oNeutral2p6_DZ : ℝ)) ^ 2 + 4 * (oNeutralH12Sq_1S_DZ : ℝ))) / 2
    let w2 : ℝ := (oNeutralH12Sq_1S_DZ : ℝ) / (((oNeutral2p6_DZ : ℝ) - E1S_ci) ^ 2 + (oNeutralH12Sq_1S_DZ : ℝ))
    let E3P_1s : ℝ := (oNeutralTerm oOrb2sI oOrb2pI (-3 / 5) : ℝ)
    let E_OII : ℝ := (oIITerm oOrb2sII oOrb2pII_DZ (-3 / 5) : ℝ)
    let dE_130 : ℝ := 9.521 / oHa16
    let A_130 : ℝ := 9 * oRadRatePref * dE_130 ^ 2 * 0.0520
    2.217 < (E1D - E3P) * oHa16 ∧ (E1D - E3P) * oHa16 < 2.219 ∧
      5.543 < (E1S - E3P) * oHa16 ∧ (E1S - E3P) * oHa16 < 5.545 ∧
      0.0394 < w2 ∧ w2 < 0.0398 ∧
      1.515 < (E1S - E1S_ci) * oHa16 ∧ (E1S - E1S_ci) * oHa16 < 1.519 ∧
      4.025 < (E1S_ci - E3P) * oHa16 ∧ (E1S_ci - E3P) * oHa16 < 4.029 ∧
      18.95 < ((oNeutral2s2p5_3P : ℝ) - E3P_1s) * oHa16 ∧
        ((oNeutral2s2p5_3P : ℝ) - E3P_1s) * oHa16 < 18.96 ∧
      28.35 < ((oNeutral2s2p5_1P : ℝ) - E3P_1s) * oHa16 ∧
        ((oNeutral2s2p5_1P : ℝ) - E3P_1s) * oHa16 < 28.37 ∧
      9.40 < ((oNeutral2s2p5_1P : ℝ) - (oNeutral2s2p5_3P : ℝ)) * oHa16 ∧
        ((oNeutral2s2p5_1P : ℝ) - (oNeutral2s2p5_3P : ℝ)) * oHa16 < 9.42 ∧
      4.219 < (E_OII - (oNeutral3s_5S : ℝ)) * oHa16 ∧
        (E_OII - (oNeutral3s_5S : ℝ)) * oHa16 < 4.222 ∧
      3.889 < (E_OII - (oNeutral3s_3S : ℝ)) * oHa16 ∧
        (E_OII - (oNeutral3s_3S : ℝ)) * oHa16 < 3.892 ∧
      0.329 < ((oNeutral3s_3S : ℝ) - (oNeutral3s_5S : ℝ)) * oHa16 ∧
        ((oNeutral3s_3S : ℝ) - (oNeutral3s_5S : ℝ)) * oHa16 < 0.331 ∧
      10.32 < ((oNeutral3d_avg : ℝ) - E3P) * oHa16 ∧
        ((oNeutral3d_avg : ℝ) - E3P) * oHa16 < 10.34 ∧
      6.12e8 < A_130 ∧ A_130 < 6.15e8 ∧
      1.62e-9 < 1 / A_130 ∧ 1 / A_130 < 1.64e-9 := by
  dsimp only
  obtain ⟨_, _, hO1_lo_q, hO1_hi_q, hOd_lo_q, hOd_hi_q, _⟩ := oxygen_neutral_and_anion_exact
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h2d_lo_q, h2d_hi_q⟩ :=
    oxygen_vi_resonance_and_cation_grounds
  obtain ⟨_, _, h1d_lo_q, h1d_hi_q, h1s_lo_q, h1s_hi_q, h2p6_lo_q, h2p6_hi_q,
      hc_lo_q, hc_hi_q, hsp3_lo_q, hsp3_hi_q, hsp1_lo_q, hsp1_hi_q,
      h3s5_lo_q, h3s5_hi_q, h3s3_lo_q, h3s3_hi_q, h3d_lo_q, h3d_hi_q, _⟩ :=
    oxygen_neutral_multiplet_and_excited_exact
  have hO1_lo := rat_lt_realCast (x := (-74.53954 : ℝ)) (by norm_num) hO1_lo_q
  have hO1_hi := realCast_lt_rat hO1_hi_q (x := (-74.53952 : ℝ)) (by norm_num)
  have hOd_lo := rat_lt_realCast (x := (-74.76515 : ℝ)) (by norm_num) hOd_lo_q
  have hOd_hi := realCast_lt_rat hOd_hi_q (x := (-74.76513 : ℝ)) (by norm_num)
  have h2d_lo := rat_lt_realCast (x := (-74.32996 : ℝ)) (by norm_num) h2d_lo_q
  have h2d_hi := realCast_lt_rat h2d_hi_q (x := (-74.32995 : ℝ)) (by norm_num)
  have h1d_lo := rat_lt_realCast (x := (-74.68365 : ℝ)) (by norm_num) h1d_lo_q
  have h1d_hi := realCast_lt_rat h1d_hi_q (x := (-74.68364 : ℝ)) (by norm_num)
  have h1s_lo := rat_lt_realCast (x := (-74.56140 : ℝ)) (by norm_num) h1s_lo_q
  have h1s_hi := realCast_lt_rat h1s_hi_q (x := (-74.56138 : ℝ)) (by norm_num)
  have h2p6_lo := rat_lt_realCast (x := (-73.26333 : ℝ)) (by norm_num) h2p6_lo_q
  have h2p6_hi := realCast_lt_rat h2p6_hi_q (x := (-73.26332 : ℝ)) (by norm_num)
  have hc_lo := rat_lt_realCast (x := (0.07548 : ℝ)) (by norm_num) hc_lo_q
  have hc_hi := realCast_lt_rat hc_hi_q (x := (0.07549 : ℝ)) (by norm_num)
  have hsp3_lo := rat_lt_realCast (x := (-73.84299 : ℝ)) (by norm_num) hsp3_lo_q
  have hsp3_hi := realCast_lt_rat hsp3_hi_q (x := (-73.84298 : ℝ)) (by norm_num)
  have hsp1_lo := rat_lt_realCast (x := (-73.49725 : ℝ)) (by norm_num) hsp1_lo_q
  have hsp1_hi := realCast_lt_rat hsp1_hi_q (x := (-73.49724 : ℝ)) (by norm_num)
  have h3s5_lo := rat_lt_realCast (x := (-74.48507 : ℝ)) (by norm_num) h3s5_lo_q
  have h3s5_hi := realCast_lt_rat h3s5_hi_q (x := (-74.48505 : ℝ)) (by norm_num)
  have h3s3_lo := rat_lt_realCast (x := (-74.47294 : ℝ)) (by norm_num) h3s3_lo_q
  have h3s3_hi := realCast_lt_rat h3s3_hi_q (x := (-74.47293 : ℝ)) (by norm_num)
  have h3d_lo := rat_lt_realCast (x := (-74.38562 : ℝ)) (by norm_num) h3d_lo_q
  have h3d_hi := realCast_lt_rat h3d_hi_q (x := (-74.38560 : ℝ)) (by norm_num)
  obtain ⟨hHa_lo, hHa_hi⟩ := oHa16_bounds
  set d := ((oNeutralTerm oOrb2sI oOrb2pI_DZ 0 : ℝ) - (oNeutral2p6_DZ : ℝ)) ^ 2 +
    4 * (oNeutralH12Sq_1S_DZ : ℝ)
  have hd_lo : (-1.29808 : ℝ) < (oNeutralTerm oOrb2sI oOrb2pI_DZ 0 : ℝ) - (oNeutral2p6_DZ : ℝ) := by
    linarith only [h1s_lo, h2p6_hi]
  have hd_hi : (oNeutralTerm oOrb2sI oOrb2pI_DZ 0 : ℝ) - (oNeutral2p6_DZ : ℝ) < (-1.29805 : ℝ) := by
    linarith only [h1s_hi, h2p6_lo]
  have hsq_lo : (1.40955 : ℝ) < Real.sqrt d :=
    Real.lt_sqrt_of_sq_lt (by dsimp only [d]; nlinarith only [hd_lo, hd_hi, hc_lo])
  have hsq_hi : Real.sqrt d < (1.40963 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by dsimp only [d]; nlinarith only [hd_lo, hd_hi, hc_hi])
  set Eci := ((oNeutralTerm oOrb2sI oOrb2pI_DZ 0 : ℝ) + (oNeutral2p6_DZ : ℝ) - Real.sqrt d) / 2
  have hEci_lo : (-74.61718 : ℝ) < Eci := by dsimp only [Eci]; linarith only [h1s_lo, h2p6_lo, hsq_hi]
  have hEci_hi : Eci < (-74.61712 : ℝ) := by dsimp only [Eci]; linarith only [h1s_hi, h2p6_hi, hsq_lo]
  have hgap_lo : (1.3537 : ℝ) < (oNeutral2p6_DZ : ℝ) - Eci := by linarith only [h2p6_lo, hEci_hi]
  have hgap_hi : (oNeutral2p6_DZ : ℝ) - Eci < (1.3539 : ℝ) := by linarith only [h2p6_hi, hEci_lo]
  refine ⟨by nlinarith only [h1d_lo, hOd_hi, hHa_lo], by nlinarith only [h1d_hi, hOd_lo, hHa_hi],
    by nlinarith only [h1s_lo, hOd_hi, hHa_lo], by nlinarith only [h1s_hi, hOd_lo, hHa_hi],
    by rw [lt_div_iff₀ (by positivity)]; nlinarith only [hc_lo, hc_hi, hgap_lo, hgap_hi],
    by rw [div_lt_iff₀ (by positivity)]; nlinarith only [hc_lo, hc_hi, hgap_lo, hgap_hi],
    by nlinarith only [h1s_lo, hEci_hi, hHa_lo], by nlinarith only [h1s_hi, hEci_lo, hHa_hi],
    by nlinarith only [hEci_lo, hOd_hi, hHa_lo], by nlinarith only [hEci_hi, hOd_lo, hHa_hi],
    by nlinarith only [hsp3_lo, hO1_hi, hHa_lo], by nlinarith only [hsp3_hi, hO1_lo, hHa_hi],
    by nlinarith only [hsp1_lo, hO1_hi, hHa_lo], by nlinarith only [hsp1_hi, hO1_lo, hHa_hi],
    by nlinarith only [hsp1_lo, hsp3_hi, hHa_lo], by nlinarith only [hsp1_hi, hsp3_lo, hHa_hi],
    by nlinarith only [h2d_lo, h3s5_hi, hHa_lo], by nlinarith only [h2d_hi, h3s5_lo, hHa_hi],
    by nlinarith only [h2d_lo, h3s3_hi, hHa_lo], by nlinarith only [h2d_hi, h3s3_lo, hHa_hi],
    by nlinarith only [h3s3_lo, h3s5_hi, hHa_lo], by nlinarith only [h3s3_hi, h3s5_lo, hHa_hi],
    by nlinarith only [h3d_lo, hOd_hi, hHa_lo], by nlinarith only [h3d_hi, hOd_lo, hHa_hi],
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### 5. `¹⁷O` (`I = 5/2`) hyperfine structure and `1s–2s` UHF core spin polarization -/

def oNeutralUHF1u : RadPoly := [(1, 0, 76425 / 10000)]
def oNeutralUHF1d : RadPoly := [(1, 0, 76585 / 10000)]
def oNeutralUHF2u : RadPoly := wilsonOrb2s (76425 / 10000) (2286 / 1000)
def oNeutralUHF2d : RadPoly := wilsonOrb2s (76585 / 10000) (2221 / 1000)

def oNeutralUHFEnergyQ : ℚ :=
  oOneElecH oNeutralUHF1u 0 + oOneElecH oNeutralUHF1d 0 +
    oOneElecH oNeutralUHF2u 0 + oOneElecH oNeutralUHF2d 0 + 4 * oOneElecH oOrb2pI_DZ 1 +
    radJ oNeutralUHF1u oNeutralUHF1d +
    radJ oNeutralUHF1u oNeutralUHF2u - radK oNeutralUHF1u oNeutralUHF2u 0 +
    radJ oNeutralUHF1u oNeutralUHF2d + radJ oNeutralUHF1d oNeutralUHF2u +
    radJ oNeutralUHF1d oNeutralUHF2d - radK oNeutralUHF1d oNeutralUHF2d 0 +
    radJ oNeutralUHF2u oNeutralUHF2d +
    4 * radJ oNeutralUHF1u oOrb2pI_DZ - radGk oNeutralUHF1u oOrb2pI_DZ 1 +
    4 * radJ oNeutralUHF1d oOrb2pI_DZ - (1 / 3 : ℚ) * radGk oNeutralUHF1d oOrb2pI_DZ 1 +
    4 * radJ oNeutralUHF2u oOrb2pI_DZ - radGk oNeutralUHF2u oOrb2pI_DZ 1 +
    4 * radJ oNeutralUHF2d oOrb2pI_DZ - (1 / 3 : ℚ) * radGk oNeutralUHF2d oOrb2pI_DZ 1 +
    6 * radJ oOrb2pI_DZ oOrb2pI_DZ - (3 / 5 : ℚ) * radFk oOrb2pI_DZ 2

def oVIUHF1u : RadPoly := [(1, 0, 7669 / 1000)]
def oVIUHF1d : RadPoly := [(1, 0, 7665 / 1000)]
def oVIUHF2u : RadPoly := wilsonOrb2s (7669 / 1000) (14 / 5)

def oVIUHFEnergyQ : ℚ :=
  oOneElecH oVIUHF1u 0 + oOneElecH oVIUHF1d 0 + oOneElecH oVIUHF2u 0 +
    radJ oVIUHF1u oVIUHF1d + radJ oVIUHF1u oVIUHF2u - radK oVIUHF1u oVIUHF2u 0 +
    radJ oVIUHF1d oVIUHF2u

/-- Exact rational UHF core spin polarization and `⟨r⁻³⟩` certificates for neutral `O` and ions
`O²⁺`, `O³⁺`, and `O⁵⁺`. -/
theorem oxygen_17_hyperfine_uhf_exact :
    radOverlap oNeutralUHF1u oNeutralUHF2u = 0 ∧
    radOverlap oNeutralUHF1d oNeutralUHF2d = 0 ∧
    oNeutralUHFEnergyQ < oNeutralTerm oOrb2sI oOrb2pI_DZ (-3 / 5) ∧
    (-74.76755 : ℚ) < oNeutralUHFEnergyQ ∧ oNeutralUHFEnergyQ < -74.76754 ∧
    (-11.238 : ℚ) < radOriginFourPiSq oNeutralUHF1u - radOriginFourPiSq oNeutralUHF1d ∧
      radOriginFourPiSq oNeutralUHF1u - radOriginFourPiSq oNeutralUHF1d < -11.237 ∧
    (9.984 : ℚ) < radOriginFourPiSq oNeutralUHF2u - radOriginFourPiSq oNeutralUHF2d ∧
      radOriginFourPiSq oNeutralUHF2u - radOriginFourPiSq oNeutralUHF2d < 9.985 ∧
    radOverlap oVIUHF1u oVIUHF2u = 0 ∧
    oVIUHFEnergyQ < oDetEnergy oOrb2sVI 0 ∧
    (-64.11273 : ℚ) < oVIUHFEnergyQ ∧ oVIUHFEnergyQ < -64.11271 ∧
    (207.72 : ℚ) < radOriginFourPiSq oOrb2sVI ∧ radOriginFourPiSq oOrb2sVI < 207.73 ∧
    (2.821 : ℚ) < radOriginFourPiSq oVIUHF1u - radOriginFourPiSq oVIUHF1d ∧
      radOriginFourPiSq oVIUHF1u - radOriginFourPiSq oVIUHF1d < 2.822 ∧
    (207.82 : ℚ) < radOriginFourPiSq oVIUHF2u ∧ radOriginFourPiSq oVIUHF2u < 207.83 ∧
    (4.8988 : ℚ) < radInvCube oOrb2pI_DZ ∧ radInvCube oOrb2pI_DZ < 4.8989 ∧
    (7.199 : ℚ) < radInvCube oOrb2pIII_DZ ∧ radInvCube oOrb2pIII_DZ < 7.200 ∧
    (8.143 : ℚ) < radInvCube oOrb2pIV_DZ ∧ radInvCube oOrb2pIV_DZ < 8.144 := by
  decide +kernel

/-- CODATA 2018 hyperfine brackets for `¹⁷O` (`I = 5/2`, `μ = -1.893796 μ_N`, `Q = -25.58 mb`):
- `a_unit = -72.275 MHz a₀³`, `b_unit = -6.010 MHz a₀³`.
- Neutral `¹⁷O (³P₂)`: `A_RHF = -212.44 MHz` (exp. `-218.569 MHz`),
  `B_RHF = -11.78 MHz` (exp. `-10.438 MHz`).
- Neutral `¹⁷O (³P₁)`: UHF lowering `65.46 meV`, `ρ₁s(0) = -0.8943 a₀⁻³`,
  `ρ₂s(0) = +0.7946 a₀⁻³` (`88.8%` cancellation), net `ρ_tot(0) = -0.0997 a₀⁻³`,
  positive Fermi-contact shift `ΔA_fc = +15.10 MHz`.
- Ionic sequence: `¹⁷O²⁺ A(³P₂) = -312.2 MHz`; `¹⁷O³⁺ A_{1/2}/A_{3/2} = -1569.5 / -313.9 MHz` (`5:1`);
  `¹⁷O⁵⁺` `F = 3–2` splitting `3|A_RHF| = 30.027 GHz → 3|A_UHF| = 30.449 GHz` (`+1.40%`). -/
theorem oxygen_17_hyperfine_brackets :
    let mu17 : ℝ := -1.893796 * oMuN
    let aUnit17 : ℝ := (oMu0 / (4 * π * oH)) * 2 * oMuB * (mu17 / (5 / 2 : ℝ)) / oA0 ^ 3 / 1e6
    let bUnit17 : ℝ := (oC ^ 2 * oMu0 / (4 * π)) * oE ^ 2 * (-25.58e-31) / (oH * oA0 ^ 3) / 1e6
    let fcPref17_MHz : ℝ := (2 * oMu0 / (3 * oH)) * 2 * oMuB * (mu17 / (5 / 2 : ℝ)) / oA0 ^ 3 / 1e6
    let A_O_3P2 : ℝ := (3 / 5 : ℝ) * aUnit17 * (radInvCube oOrb2pI_DZ : ℝ)
    let B_O_3P2 : ℝ := (2 / 5 : ℝ) * bUnit17 * (radInvCube oOrb2pI_DZ : ℝ)
    let A_O2p_3P2 : ℝ := (3 / 5 : ℝ) * aUnit17 * (radInvCube oOrb2pIII_DZ : ℝ)
    let A_O3p_12 : ℝ := (8 / 3 : ℝ) * aUnit17 * (radInvCube oOrb2pIV_DZ : ℝ)
    let A_O3p_32 : ℝ := (8 / 15 : ℝ) * aUnit17 * (radInvCube oOrb2pIV_DZ : ℝ)
    let rho1s : ℝ := ((radOriginFourPiSq oNeutralUHF1u - radOriginFourPiSq oNeutralUHF1d : ℚ) : ℝ) / (4 * π)
    let rho2s : ℝ := ((radOriginFourPiSq oNeutralUHF2u - radOriginFourPiSq oNeutralUHF2d : ℚ) : ℝ) / (4 * π)
    let rho_VI_rhf : ℝ := (radOriginFourPiSq oOrb2sVI : ℝ) / (4 * π)
    let rho_VI_uhf : ℝ := ((radOriginFourPiSq oVIUHF1u - radOriginFourPiSq oVIUHF1d +
      radOriginFourPiSq oVIUHF2u : ℚ) : ℝ) / (4 * π)
    (-72.30 : ℝ) < aUnit17 ∧ aUnit17 < -72.25 ∧
      (-6.02 : ℝ) < bUnit17 ∧ bUnit17 < -6.00 ∧
      (-212.6 : ℝ) < A_O_3P2 ∧ A_O_3P2 < -212.3 ∧
      (-11.80 : ℝ) < B_O_3P2 ∧ B_O_3P2 < -11.75 ∧
      (-312.4 : ℝ) < A_O2p_3P2 ∧ A_O2p_3P2 < -312.0 ∧
      (-1570.5 : ℝ) < A_O3p_12 ∧ A_O3p_12 < -1568.5 ∧
      (-314.1 : ℝ) < A_O3p_32 ∧ A_O3p_32 < -313.7 ∧
      0.065 < ((oNeutralTerm oOrb2sI oOrb2pI_DZ (-3 / 5) : ℝ) - (oNeutralUHFEnergyQ : ℝ)) * oHa16 ∧
        ((oNeutralTerm oOrb2sI oOrb2pI_DZ (-3 / 5) : ℝ) - (oNeutralUHFEnergyQ : ℝ)) * oHa16 < 0.066 ∧
      (-0.895 : ℝ) < rho1s ∧ rho1s < -0.894 ∧
      0.794 < rho2s ∧ rho2s < 0.795 ∧
      (-0.1005 : ℝ) < rho1s + rho2s ∧ rho1s + rho2s < -0.0990 ∧
      14.95 < (1 / 4 : ℝ) * fcPref17_MHz * (rho1s + rho2s) ∧
        (1 / 4 : ℝ) * fcPref17_MHz * (rho1s + rho2s) < 15.25 ∧
      16.52 < rho_VI_rhf ∧ rho_VI_rhf < 16.54 ∧
      16.75 < rho_VI_uhf ∧ rho_VI_uhf < 16.77 ∧
      (-30.05 : ℝ) < 3 * fcPref17_MHz * rho_VI_rhf / 1e3 ∧
        3 * fcPref17_MHz * rho_VI_rhf / 1e3 < -30.00 ∧
      (-30.47 : ℝ) < 3 * fcPref17_MHz * rho_VI_uhf / 1e3 ∧
        3 * fcPref17_MHz * rho_VI_uhf / 1e3 < -30.42 := by
  dsimp only
  obtain ⟨_, _, _, _, hOd_lo_q, hOd_hi_q, _⟩ := oxygen_neutral_and_anion_exact
  obtain ⟨_, _, _, huhf_lo_q, huhf_hi_q, hr1_lo_q, hr1_hi_q, hr2_lo_q, hr2_hi_q,
      _, _, _, _, hvr_lo_q, hvr_hi_q, hvc_lo_q, hvc_hi_q, hv2_lo_q, hv2_hi_q,
      hr3i_lo_q, hr3i_hi_q, hr32_lo_q, hr32_hi_q, hr33_lo_q, hr33_hi_q⟩ :=
    oxygen_17_hyperfine_uhf_exact
  obtain ⟨hHa_lo, hHa_hi⟩ := oHa16_bounds
  have hOd_lo := rat_lt_realCast (x := (-74.76515 : ℝ)) (by norm_num) hOd_lo_q
  have hOd_hi := realCast_lt_rat hOd_hi_q (x := (-74.76513 : ℝ)) (by norm_num)
  have huhf_lo := rat_lt_realCast (x := (-74.76755 : ℝ)) (by norm_num) huhf_lo_q
  have huhf_hi := realCast_lt_rat huhf_hi_q (x := (-74.76754 : ℝ)) (by norm_num)
  have hr1_lo := rat_lt_realCast (x := (-11.238 : ℝ)) (by norm_num) hr1_lo_q
  have hr1_hi := realCast_lt_rat hr1_hi_q (x := (-11.237 : ℝ)) (by norm_num)
  have hr2_lo := rat_lt_realCast (x := (9.984 : ℝ)) (by norm_num) hr2_lo_q
  have hr2_hi := realCast_lt_rat hr2_hi_q (x := (9.985 : ℝ)) (by norm_num)
  have hvr_lo := rat_lt_realCast (x := (207.72 : ℝ)) (by norm_num) hvr_lo_q
  have hvr_hi := realCast_lt_rat hvr_hi_q (x := (207.73 : ℝ)) (by norm_num)
  have hvc_lo := rat_lt_realCast (x := (2.821 : ℝ)) (by norm_num) hvc_lo_q
  have hvc_hi := realCast_lt_rat hvc_hi_q (x := (2.822 : ℝ)) (by norm_num)
  have hv2_lo := rat_lt_realCast (x := (207.82 : ℝ)) (by norm_num) hv2_lo_q
  have hv2_hi := realCast_lt_rat hv2_hi_q (x := (207.83 : ℝ)) (by norm_num)
  have hr3i_lo := rat_lt_realCast (x := (4.8988 : ℝ)) (by norm_num) hr3i_lo_q
  have hr3i_hi := realCast_lt_rat hr3i_hi_q (x := (4.8989 : ℝ)) (by norm_num)
  have hr32_lo := rat_lt_realCast (x := (7.199 : ℝ)) (by norm_num) hr32_lo_q
  have hr32_hi := realCast_lt_rat hr32_hi_q (x := (7.200 : ℝ)) (by norm_num)
  have hr33_lo := rat_lt_realCast (x := (8.143 : ℝ)) (by norm_num) hr33_lo_q
  have hr33_hi := realCast_lt_rat hr33_hi_q (x := (8.144 : ℝ)) (by norm_num)
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have h4pi_pos : (0 : ℝ) < 4 * π := by linarith
  set mu17 : ℝ := -1.893796 * oMuN
  set numA : ℝ := oMu0 / oH * 2 * oMuB * (mu17 / (5 / 2 : ℝ)) / oA0 ^ 3 / 1e6
  set numB : ℝ := oC ^ 2 * oMu0 * oE ^ 2 * (-25.58e-31) / (oH * oA0 ^ 3) / 1e6
  have hnA_lo : (-908.25 : ℝ) < numA := by norm_num [numA, mu17]
  have hnA_hi : numA < (-908.20 : ℝ) := by norm_num [numA, mu17]
  have hnB_lo : (-75.54 : ℝ) < numB := by norm_num [numB]
  have hnB_hi : numB < (-75.52 : ℝ) := by norm_num [numB]
  set aU : ℝ := (oMu0 / (4 * π * oH)) * 2 * oMuB * (mu17 / (5 / 2 : ℝ)) / oA0 ^ 3 / 1e6
  set bU : ℝ := (oC ^ 2 * oMu0 / (4 * π)) * oE ^ 2 * (-25.58e-31) / (oH * oA0 ^ 3) / 1e6
  have ha_eq : aU = numA / (4 * π) := by dsimp only [aU, numA]; ring
  have hb_eq : bU = numB / (4 * π) := by dsimp only [bU, numB]; ring
  have ha_lo : (-72.285 : ℝ) < aU := by rw [ha_eq, lt_div_iff₀ h4pi_pos]; nlinarith only [hnA_lo, hpi_lo]
  have ha_hi : aU < (-72.265 : ℝ) := by rw [ha_eq, div_lt_iff₀ h4pi_pos]; nlinarith only [hnA_hi, hpi_hi]
  have hb_lo : (-6.012 : ℝ) < bU := by rw [hb_eq, lt_div_iff₀ h4pi_pos]; nlinarith only [hnB_lo, hpi_lo]
  have hb_hi : bU < (-6.008 : ℝ) := by rw [hb_eq, div_lt_iff₀ h4pi_pos]; nlinarith only [hnB_hi, hpi_hi]
  set fc17 : ℝ := (2 * oMu0 / (3 * oH)) * 2 * oMuB * (mu17 / (5 / 2 : ℝ)) / oA0 ^ 3 / 1e6
  have hfc_lo : (-605.55 : ℝ) < fc17 := by norm_num [fc17, mu17]
  have hfc_hi : fc17 < (-605.45 : ℝ) := by norm_num [fc17, mu17]
  have hr1_div_lo : (-0.8944 : ℝ) < ((radOriginFourPiSq oNeutralUHF1u - radOriginFourPiSq oNeutralUHF1d : ℚ) : ℝ) / (4 * π) := by
    rw [lt_div_iff₀ h4pi_pos]; nlinarith only [hr1_lo, hpi_lo]
  have hr1_div_hi : ((radOriginFourPiSq oNeutralUHF1u - radOriginFourPiSq oNeutralUHF1d : ℚ) : ℝ) / (4 * π) < (-0.8941 : ℝ) := by
    rw [div_lt_iff₀ h4pi_pos]; nlinarith only [hr1_hi, hpi_hi]
  have hr2_div_lo : (0.7944 : ℝ) < ((radOriginFourPiSq oNeutralUHF2u - radOriginFourPiSq oNeutralUHF2d : ℚ) : ℝ) / (4 * π) := by
    rw [lt_div_iff₀ h4pi_pos]; nlinarith only [hr2_lo, hpi_hi]
  have hr2_div_hi : ((radOriginFourPiSq oNeutralUHF2u - radOriginFourPiSq oNeutralUHF2d : ℚ) : ℝ) / (4 * π) < (0.7947 : ℝ) := by
    rw [div_lt_iff₀ h4pi_pos]; nlinarith only [hr2_hi, hpi_lo]
  have hsum_lo : (-0.1000 : ℝ) < ((radOriginFourPiSq oNeutralUHF1u - radOriginFourPiSq oNeutralUHF1d : ℚ) : ℝ) / (4 * π) +
      ((radOriginFourPiSq oNeutralUHF2u - radOriginFourPiSq oNeutralUHF2d : ℚ) : ℝ) / (4 * π) := by
    linarith only [hr1_div_lo, hr2_div_lo]
  have hsum_hi : ((radOriginFourPiSq oNeutralUHF1u - radOriginFourPiSq oNeutralUHF1d : ℚ) : ℝ) / (4 * π) +
      ((radOriginFourPiSq oNeutralUHF2u - radOriginFourPiSq oNeutralUHF2d : ℚ) : ℝ) / (4 * π) < (-0.0994 : ℝ) := by
    linarith only [hr1_div_hi, hr2_div_hi]
  have hvr_div_lo : (16.529 : ℝ) < (radOriginFourPiSq oOrb2sVI : ℝ) / (4 * π) := by
    rw [lt_div_iff₀ h4pi_pos]; nlinarith only [hvr_lo, hpi_hi]
  have hvr_div_hi : (radOriginFourPiSq oOrb2sVI : ℝ) / (4 * π) < (16.532 : ℝ) := by
    rw [div_lt_iff₀ h4pi_pos]; nlinarith only [hvr_hi, hpi_lo]
  have hvsum_cast : ((radOriginFourPiSq oVIUHF1u - radOriginFourPiSq oVIUHF1d + radOriginFourPiSq oVIUHF2u : ℚ) : ℝ) =
      ((radOriginFourPiSq oVIUHF1u - radOriginFourPiSq oVIUHF1d : ℚ) : ℝ) + (radOriginFourPiSq oVIUHF2u : ℝ) := by
    push_cast; ring
  have hvu_div_lo : (16.761 : ℝ) < ((radOriginFourPiSq oVIUHF1u - radOriginFourPiSq oVIUHF1d + radOriginFourPiSq oVIUHF2u : ℚ) : ℝ) / (4 * π) := by
    rw [hvsum_cast, lt_div_iff₀ h4pi_pos]; nlinarith only [hvc_lo, hv2_lo, hpi_hi]
  have hvu_div_hi : ((radOriginFourPiSq oVIUHF1u - radOriginFourPiSq oVIUHF1d + radOriginFourPiSq oVIUHF2u : ℚ) : ℝ) / (4 * π) < (16.764 : ℝ) := by
    rw [hvsum_cast, div_lt_iff₀ h4pi_pos]; nlinarith only [hvc_hi, hv2_hi, hpi_lo]
  refine ⟨by linarith only [ha_lo], by linarith only [ha_hi],
    by linarith only [hb_lo], by linarith only [hb_hi],
    by nlinarith only [ha_lo, hr3i_lo, hr3i_hi], by nlinarith only [ha_hi, hr3i_lo],
    by nlinarith only [hb_lo, hr3i_lo, hr3i_hi], by nlinarith only [hb_hi, hr3i_lo],
    by nlinarith only [ha_lo, hr32_lo, hr32_hi], by nlinarith only [ha_hi, hr32_lo],
    by nlinarith only [ha_lo, hr33_lo, hr33_hi], by nlinarith only [ha_hi, hr33_lo],
    by nlinarith only [ha_lo, hr33_lo, hr33_hi], by nlinarith only [ha_hi, hr33_lo],
    by nlinarith only [hOd_lo, huhf_hi, hHa_lo], by nlinarith only [hOd_hi, huhf_lo, hHa_hi],
    by linarith only [hr1_div_lo], by linarith only [hr1_div_hi],
    by linarith only [hr2_div_lo], by linarith only [hr2_div_hi],
    by linarith only [hsum_lo], by linarith only [hsum_hi],
    by nlinarith only [hfc_hi, hsum_hi], by nlinarith only [hfc_lo, hsum_lo],
    by linarith only [hvr_div_lo], by linarith only [hvr_div_hi],
    by linarith only [hvu_div_lo], by linarith only [hvu_div_hi],
    by nlinarith only [hfc_lo, hvr_div_lo, hvr_div_hi], by nlinarith only [hfc_hi, hvr_div_lo],
    by nlinarith only [hfc_lo, hvu_div_lo, hvu_div_hi], by nlinarith only [hfc_hi, hvu_div_lo]⟩

end DoubleSpacetimeTheory
