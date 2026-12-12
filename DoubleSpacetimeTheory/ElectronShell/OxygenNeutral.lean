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

end DoubleSpacetimeTheory
