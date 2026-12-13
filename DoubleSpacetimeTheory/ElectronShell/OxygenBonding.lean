import DoubleSpacetimeTheory.ElectronShell.OxygenResponse
import DoubleSpacetimeTheory.ElectronShell.NitrogenBonding
import Mathlib.Analysis.Real.Pi.Bounds

open Real
open scoped Real

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Oxygen bonding, hexavalent metal, solids, statistics, and scale hierarchy

Algebraic and interval content of the bonding and condensed-matter sections of
`papers/atoms/dst-008oxygen.tex`: the odd-`N` rotational selection rule of `¹⁶O₂`,
the two-center overlaps and Wolfsberg–Helmholz `σ_g`–`π_u` gaps, the `(π_g*)²`
singlet ladder, the `H₂O` / `H₃O⁺` / `O₃` rigid rotors, the doubled lone-pair push,
the hexavalent sum-of-squares unbinding, the `α-O₂` and `ε-O₈` densities, and the
composite statistics.
-/

namespace DoubleSpacetimeTheory

/-- Exchange–Madelung coefficient of the `z = 6` empty-core metal. -/
noncomputable abbrev oMetalEx : ℝ :=
  (3 / (4 * π)) * (9 * π / 4) ^ ((1 : ℝ) / 3) + (1.79175 : ℝ) * (6 : ℝ) ^ ((2 : ℝ) / 3) / 2

/-- Isotropic metallic energy per valence electron at empty-core radius `r_c = 0.4559 a₀`. -/
noncomputable def oMetalEnergy (rs : ℝ) : ℝ :=
  nMetalKinCoeff / rs ^ 2 - oMetalEx / rs +
    (3 / 2 : ℝ) * (0.4559 : ℝ) ^ 2 / rs ^ 3 - 0.44 / (rs + 7.8)

/-- `¹⁶O₂` is a pair of composite bosons in an antisymmetric `Σ_g⁻` electronic state with
`I = 0`, so nuclear exchange forces the rotational factor `(-1)^N = -1`. Even `N` is forbidden
and odd `N` is allowed. One double bond of `5.12 eV` exceeds two single bonds of `2.96 eV`
by `2.16 eV`. -/
theorem oxygen_O2_odd_rotation_and_double_bond :
    (∀ N : ℕ, Even N → (-1 : ℤ) ^ N = 1) ∧
      (∀ N : ℕ, Odd N → (-1 : ℤ) ^ N = -1) ∧
      ((5.12 : ℝ) - 2.96 = 2.16) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro N hN
    obtain ⟨k, hk⟩ := hN
    rw [hk, ← two_mul, pow_mul]
    norm_num
  · intro N hN
    obtain ⟨k, hk⟩ := hN
    rw [hk, pow_add, pow_mul]
    norm_num

/-- Rigid-rotor constants of `¹⁶O₂`, `¹⁷O₂`, and `¹⁸O₂` at `R_e = 1.2075 Å`. -/
theorem oxygen_O2_rotational_constants :
    let m16 : ℝ := 15.99491461957 * oUAmu
    let m17 : ℝ := 16.99913175650 * oUAmu
    let m18 : ℝ := 17.99915961286 * oUAmu
    let I16 : ℝ := (m16 / 2) * (1.2075e-10) ^ 2
    let I17 : ℝ := (m17 / 2) * (1.2075e-10) ^ 2
    let I18 : ℝ := (m18 / 2) * (1.2075e-10) ^ 2
    let rot (I : ℝ) : ℝ := oHbar / (4 * π * oC * I) / 100
    1.4456 < rot I16 ∧ rot I16 < 1.4458 ∧
      1.3602 < rot I17 ∧ rot I17 < 1.3604 ∧
      1.2846 < rot I18 ∧ rot I18 < 1.2848 := by
  dsimp only
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have hd16 : (0 : ℝ) < 4 * π * oC * ((15.99491461957 * oUAmu / 2) * (1.2075e-10) ^ 2) := by positivity
  have hd17 : (0 : ℝ) < 4 * π * oC * ((16.99913175650 * oUAmu / 2) * (1.2075e-10) ^ 2) := by positivity
  have hd18 : (0 : ℝ) < 4 * π * oC * ((17.99915961286 * oUAmu / 2) * (1.2075e-10) ^ 2) := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd16]; nlinarith only [hpi_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd16]; nlinarith only [hpi_lo]
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd17]; nlinarith only [hpi_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd17]; nlinarith only [hpi_lo]
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd18]; nlinarith only [hpi_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd18]; nlinarith only [hpi_lo]

/-! ### Valence overlaps, Wolfsberg–Helmholz `σ_g`–`π_u` gap, and `(π_g*)²` -/

/-- Ordinary `2×2` Wolfsberg–Helmholz gap `E(σ_g 2p) - E(π_u 2p)` in hartree.
`es_abs` and `ep_abs` are the positive orbital depths. The diagonal resonance is
`β_ii = (7/4) S_ii ε_i` and the off-diagonal uses the arithmetic mean of the depths. -/
noncomputable def oWhOrdinaryGap (s_ss s_sp s_ps s_pi es_abs ep_abs : ℝ) : ℝ :=
  let b_ss := (7 / 4 : ℝ) * s_ss * es_abs
  let b_sp := (7 / 4 : ℝ) * s_sp * (es_abs + ep_abs) / 2
  let b_ps := (7 / 4 : ℝ) * s_ps * ep_abs
  let b_pi := (7 / 4 : ℝ) * s_pi * ep_abs
  let H11 := -es_abs - b_ss
  let H22 := -ep_abs - b_ps
  (H11 + H22 + Real.sqrt ((H11 - H22) ^ 2 + 4 * b_sp ^ 2)) / 2 - (-ep_abs - b_pi)

/-- Overlap-normalized gap. The symmetry orbitals `χ = φ_A + φ_B` carry the metric
`⟨χ_i|χ_j⟩`, and `β_ij = (7/4) S_ij (ε_i + ε_j) / 2` uses the signed orbital energies.
The upper root of `det(H - E S) = 0` is compared with the normalized `π_u` energy. -/
noncomputable def oWhNormalizedGap (s_ss s_sp s_ps s_pi es ep : ℝ) : ℝ :=
  let K := (7 / 4 : ℝ)
  let Hs := 2 * es * (1 + K * s_ss)
  let Hp := 2 * ep * (1 + K * s_ps)
  let Hsp := K * (es + ep) * s_sp
  let Ss := 2 * (1 + s_ss)
  let Sp := 2 * (1 + s_ps)
  let S12 := 2 * s_sp
  let A := Ss * Sp - S12 ^ 2
  let B := -(Hs * Sp + Hp * Ss) + 2 * Hsp * S12
  let C := Hs * Hp - Hsp ^ 2
  let Ehi := (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A)
  let Epi := ep * (1 + K * s_pi) / (1 + s_pi)
  Ehi - Epi

/-- One-center exchange interval `2K` of `(π_g*)²`, in hartree.
`K_atom = (3/25) F²` and the normalized antibonding LCAO contributes
`2K = K_atom / (1 - S_π)²`. -/
noncomputable def oOneCenterTwoK (F2 S : ℝ) : ℝ :=
  ((3 / 25 : ℝ) * F2) / (1 - S) ^ 2

/-- Double-zeta neutral `2p` Slater integral `F²(2p,2p)` in hartree. -/
lemma oxygen_dz_F2_rat :
    (33958 / 100000 : ℚ) < radFk oOrb2pI_DZ 2 ∧
      radFk oOrb2pI_DZ 2 < (33959 / 100000 : ℚ) := by
  decide +kernel

/-- Product of a negative factor and a positive factor, from endpoint bounds. -/
private lemma mul_neg_pos {a b a1 a2 b1 b2 : ℝ}
    (ha1 : a1 < a) (ha2 : a < a2) (hb1 : b1 < b) (hb2 : b < b2)
    (ha_neg : a2 < 0) (hb_pos : 0 < b1) :
    a1 * b2 < a * b ∧ a * b < a2 * b1 := by
  constructor <;> nlinarith

/-- Product of two positive factors, from endpoint bounds. -/
private lemma mul_pos_pos {a b a1 a2 b1 b2 : ℝ}
    (ha1 : a1 < a) (ha2 : a < a2) (hb1 : b1 < b) (hb2 : b < b2)
    (ha_pos : 0 < a1) (hb_pos : 0 < b1) :
    a1 * b1 < a * b ∧ a * b < a2 * b2 := by
  constructor <;> nlinarith

/-- Product of two negative factors, from endpoint bounds. -/
private lemma mul_neg_neg {a b a1 a2 b1 b2 : ℝ}
    (ha1 : a1 < a) (ha2 : a < a2) (hb1 : b1 < b) (hb2 : b < b2)
    (ha_neg : a2 < 0) (hb_neg : b2 < 0) :
    a2 * b2 < a * b ∧ a * b < a1 * b1 := by
  constructor <;> nlinarith

/-- Square of a negative quantity, from endpoint bounds. -/
private lemma sq_neg_bounds {a a1 a2 : ℝ} (ha1 : a1 < a) (ha2 : a < a2) (ha_neg : a2 < 0) :
    a2 ^ 2 < a ^ 2 ∧ a ^ 2 < a1 ^ 2 := by
  constructor <;> nlinarith

/-- Hartree–Fock overlap-normalized `σ_g − π_u` gap, in hartree, from the valence windows. -/
private lemma o_norm_hf_gap {ss sp ps pi : ℝ}
    (hss_lo : (0.28915 : ℝ) < ss) (hss_hi : ss < (0.28923 : ℝ))
    (hsp_lo : (0.32237 : ℝ) < sp) (hsp_hi : sp < (0.32257 : ℝ))
    (hps_lo : (0.31384 : ℝ) < ps) (hps_hi : ps < (0.31398 : ℝ))
    (hpi_lo : (0.15451 : ℝ) < pi) (hpi_hi : pi < (0.15457 : ℝ)) :
    (0.0200 : ℝ) < oWhNormalizedGap ss sp ps pi (-1.244) (-0.632) ∧
      oWhNormalizedGap ss sp ps pi (-1.244) (-0.632) < (0.0286 : ℝ) := by
  unfold oWhNormalizedGap
  set K := (7 / 4 : ℝ)
  set Hs := 2 * (-1.244 : ℝ) * (1 + K * ss)
  set Hp := 2 * (-0.632 : ℝ) * (1 + K * ps)
  set Hsp := K * ((-1.244 : ℝ) + -0.632) * sp
  set Ss := 2 * (1 + ss)
  set Sp := 2 * (1 + ps)
  set S12 := 2 * sp
  set A := Ss * Sp - S12 ^ 2
  set B := -(Hs * Sp + Hp * Ss) + 2 * Hsp * S12
  set C := Hs * Hp - Hsp ^ 2
  have hHs_lo : (-3.7474 : ℝ) < Hs := by dsimp [Hs, K]; nlinarith only [hss_hi]
  have hHs_hi : Hs < (-3.7469 : ℝ) := by dsimp [Hs, K]; nlinarith only [hss_lo]
  have hHp_lo : (-1.959 : ℝ) < Hp := by dsimp [Hp, K]; nlinarith only [hps_hi]
  have hHp_hi : Hp < (-1.958 : ℝ) := by dsimp [Hp, K]; nlinarith only [hps_lo]
  have hHsp_lo : (-1.0590 : ℝ) < Hsp := by dsimp [Hsp, K]; nlinarith only [hsp_hi]
  have hHsp_hi : Hsp < (-1.0583 : ℝ) := by dsimp [Hsp, K]; nlinarith only [hsp_lo]
  have hSs_lo : (2.5783 : ℝ) < Ss := by dsimp [Ss]; nlinarith only [hss_lo]
  have hSs_hi : Ss < (2.5785 : ℝ) := by dsimp [Ss]; nlinarith only [hss_hi]
  have hSp_lo : (2.6276 : ℝ) < Sp := by dsimp [Sp]; nlinarith only [hps_lo]
  have hSp_hi : Sp < (2.6280 : ℝ) := by dsimp [Sp]; nlinarith only [hps_hi]
  have hS12_lo : (0.6447 : ℝ) < S12 := by dsimp [S12]; nlinarith only [hsp_lo]
  have hS12_hi : S12 < (0.6452 : ℝ) := by dsimp [S12]; nlinarith only [hsp_hi]
  have hSsSp := mul_pos_pos hSs_lo hSs_hi hSp_lo hSp_hi (by norm_num) (by norm_num)
  have hS2 := sq_neg_bounds (a := -S12) (a1 := -0.6452) (a2 := -0.6447)
    (by linarith only [hS12_hi]) (by linarith only [hS12_lo]) (by norm_num)
  have hA_lo : (6.3584 : ℝ) < A := by
    dsimp [A]; nlinarith only [hSsSp.1, hS2.2]
  have hA_hi : A < (6.3607 : ℝ) := by
    dsimp [A]; nlinarith only [hSsSp.2, hS2.1]
  have hHsSp := mul_neg_pos hHs_lo hHs_hi hSp_lo hSp_hi (by norm_num) (by norm_num)
  have hHpSs := mul_neg_pos hHp_lo hHp_hi hSs_lo hSs_hi (by norm_num) (by norm_num)
  have hHspS := mul_neg_pos hHsp_lo hHsp_hi hS12_lo hS12_hi (by norm_num) (by norm_num)
  have hB_lo : (13.527 : ℝ) < B := by
    dsimp [B]; nlinarith only [hHsSp.2, hHpSs.2, hHspS.1]
  have hB_hi : B < (13.535 : ℝ) := by
    dsimp [B]; nlinarith only [hHsSp.1, hHpSs.1, hHspS.2]
  have hHsHp := mul_neg_neg hHs_lo hHs_hi hHp_lo hHp_hi (by norm_num) (by norm_num)
  have hH2 := sq_neg_bounds hHsp_lo hHsp_hi (by norm_num)
  have hC_lo : (6.214 : ℝ) < C := by
    dsimp [C]; nlinarith only [hHsHp.1, hH2.2]
  have hC_hi : C < (6.222 : ℝ) := by
    dsimp [C]; nlinarith only [hHsHp.2, hH2.1]
  have hB2 := mul_pos_pos hB_lo hB_hi hB_lo hB_hi (by linarith only [hB_lo]) (by linarith only [hB_lo])
  have hAC := mul_pos_pos hA_lo hA_hi hC_lo hC_hi (by linarith only [hA_lo]) (by linarith only [hC_lo])
  have hdisc_lo : (24.67 : ℝ) < B ^ 2 - 4 * A * C := by
    nlinarith only [hB2.1, hAC.2]
  have hdisc_hi : B ^ 2 - 4 * A * C < (25.20 : ℝ) := by
    nlinarith only [hB_lo, hB_hi, hA_lo, hC_lo]
  have hsq_lo : (4.959 : ℝ) < Real.sqrt (B ^ 2 - 4 * A * C) :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hdisc_lo])
  have hsq_hi : Real.sqrt (B ^ 2 - 4 * A * C) < (5.020 : ℝ) :=
    sqrt_lt_of_lt_sq (by nlinarith only [hdisc_lo]) (by norm_num) (by nlinarith only [hdisc_hi])
  have hApos : (0 : ℝ) < 2 * A := by linarith only [hA_lo]
  have hEhi_lo : (-0.675 : ℝ) < (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A) := by
    rw [lt_div_iff₀ hApos]
    nlinarith only [hB_hi, hsq_lo, hA_lo]
  have hEhi_hi : (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A) < (-0.667 : ℝ) := by
    rw [div_lt_iff₀ hApos]
    have hnum_hi : -B + Real.sqrt (B ^ 2 - 4 * A * C) < (-8.507 : ℝ) := by
      linarith only [hB_lo, hsq_hi]
    have hcden : (-8.50 : ℝ) < (-0.667) * (2 * A) := by
      nlinarith only [hA_hi]
    linarith only [hnum_hi, hcden]
  have hden : (0 : ℝ) < 1 + pi := by linarith only [hpi_lo]
  have hEpi_hi : (-0.632) * (1 + K * pi) / (1 + pi) < (-0.6954 : ℝ) := by
    rw [div_lt_iff₀ hden]
    nlinarith only [hpi_lo, hpi_hi]
  have hEpi_lo : (-0.6955 : ℝ) < (-0.632) * (1 + K * pi) / (1 + pi) := by
    rw [lt_div_iff₀ hden]
    nlinarith only [hpi_lo, hpi_hi]
  refine ⟨?_, ?_⟩
  · change (0.0200 : ℝ) <
      (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A) -
      (-0.632) * (1 + K * pi) / (1 + pi)
    linarith only [hEhi_lo, hEpi_hi]
  · change (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A) -
      (-0.632) * (1 + K * pi) / (1 + pi) < (0.0286 : ℝ)
    linarith only [hEhi_hi, hEpi_lo]

/-- Ionization-potential overlap-normalized `σ_g − π_u` gap, in hartree. -/
private lemma o_norm_ex_gap {ss sp ps pi : ℝ}
    (hss_lo : (0.28915 : ℝ) < ss) (hss_hi : ss < (0.28923 : ℝ))
    (hsp_lo : (0.32237 : ℝ) < sp) (hsp_hi : sp < (0.32257 : ℝ))
    (hps_lo : (0.31384 : ℝ) < ps) (hps_hi : ps < (0.31398 : ℝ))
    (hpi_lo : (0.15451 : ℝ) < pi) (hpi_hi : pi < (0.15457 : ℝ)) :
    (0.0220 : ℝ) < oWhNormalizedGap ss sp ps pi (-1.187) (-0.500) ∧
      oWhNormalizedGap ss sp ps pi (-1.187) (-0.500) < (0.0310 : ℝ) := by
  unfold oWhNormalizedGap
  set K := (7 / 4 : ℝ)
  set Hs := 2 * (-1.187 : ℝ) * (1 + K * ss)
  set Hp := 2 * (-0.500 : ℝ) * (1 + K * ps)
  set Hsp := K * ((-1.187 : ℝ) + -0.500) * sp
  set Ss := 2 * (1 + ss)
  set Sp := 2 * (1 + ps)
  set S12 := 2 * sp
  set A := Ss * Sp - S12 ^ 2
  set B := -(Hs * Sp + Hp * Ss) + 2 * Hsp * S12
  set C := Hs * Hp - Hsp ^ 2
  have hHs_lo : (-3.5757 : ℝ) < Hs := by dsimp [Hs, K]; nlinarith only [hss_hi]
  have hHs_hi : Hs < (-3.5752 : ℝ) := by dsimp [Hs, K]; nlinarith only [hss_lo]
  have hHp_lo : (-1.5496 : ℝ) < Hp := by dsimp [Hp, K]; nlinarith only [hps_hi]
  have hHp_hi : Hp < (-1.5491 : ℝ) := by dsimp [Hp, K]; nlinarith only [hps_lo]
  have hHsp_lo : (-0.9524 : ℝ) < Hsp := by dsimp [Hsp, K]; nlinarith only [hsp_hi]
  have hHsp_hi : Hsp < (-0.9517 : ℝ) := by dsimp [Hsp, K]; nlinarith only [hsp_lo]
  have hSs_lo : (2.5783 : ℝ) < Ss := by dsimp [Ss]; nlinarith only [hss_lo]
  have hSs_hi : Ss < (2.5785 : ℝ) := by dsimp [Ss]; nlinarith only [hss_hi]
  have hSp_lo : (2.6276 : ℝ) < Sp := by dsimp [Sp]; nlinarith only [hps_lo]
  have hSp_hi : Sp < (2.6280 : ℝ) := by dsimp [Sp]; nlinarith only [hps_hi]
  have hS12_lo : (0.6447 : ℝ) < S12 := by dsimp [S12]; nlinarith only [hsp_lo]
  have hS12_hi : S12 < (0.6452 : ℝ) := by dsimp [S12]; nlinarith only [hsp_hi]
  have hSsSp := mul_pos_pos hSs_lo hSs_hi hSp_lo hSp_hi (by norm_num) (by norm_num)
  have hS2 := sq_neg_bounds (a := -S12) (a1 := -0.6452) (a2 := -0.6447)
    (by linarith only [hS12_hi]) (by linarith only [hS12_lo]) (by norm_num)
  have hA_lo : (6.3584 : ℝ) < A := by dsimp [A]; nlinarith only [hSsSp.1, hS2.2]
  have hA_hi : A < (6.3607 : ℝ) := by dsimp [A]; nlinarith only [hSsSp.2, hS2.1]
  have hHsSp := mul_neg_pos hHs_lo hHs_hi hSp_lo hSp_hi (by norm_num) (by norm_num)
  have hHpSs := mul_neg_pos hHp_lo hHp_hi hSs_lo hSs_hi (by norm_num) (by norm_num)
  have hHspS := mul_neg_pos hHsp_lo hHsp_hi hS12_lo hS12_hi (by norm_num) (by norm_num)
  have hB_lo : (12.159 : ℝ) < B := by dsimp [B]; nlinarith only [hHsSp.2, hHpSs.2, hHspS.1]
  have hB_hi : B < (12.166 : ℝ) := by dsimp [B]; nlinarith only [hHsSp.1, hHpSs.1, hHspS.2]
  have hHsHp := mul_neg_neg hHs_lo hHs_hi hHp_lo hHp_hi (by norm_num) (by norm_num)
  have hH2 := sq_neg_bounds hHsp_lo hHsp_hi (by norm_num)
  have hC_lo : (4.631 : ℝ) < C := by dsimp [C]; nlinarith only [hHsHp.1, hH2.2]
  have hC_hi : C < (4.636 : ℝ) := by dsimp [C]; nlinarith only [hHsHp.2, hH2.1]
  have hB2 := mul_pos_pos hB_lo hB_hi hB_lo hB_hi (by linarith only [hB_lo]) (by linarith only [hB_lo])
  have hAC := mul_pos_pos hA_lo hA_hi hC_lo hC_hi (by linarith only [hA_lo]) (by linarith only [hC_lo])
  have hdisc_lo : (29.88 : ℝ) < B ^ 2 - 4 * A * C := by
    nlinarith only [hB2.1, hAC.2]
  have hdisc_hi : B ^ 2 - 4 * A * C < (30.24 : ℝ) := by
    nlinarith only [hB2.2, hAC.1]
  have hsq_lo : (5.466 : ℝ) < Real.sqrt (B ^ 2 - 4 * A * C) :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hdisc_lo])
  have hsq_hi : Real.sqrt (B ^ 2 - 4 * A * C) < (5.500 : ℝ) :=
    sqrt_lt_of_lt_sq (by nlinarith only [hdisc_lo]) (by norm_num) (by nlinarith only [hdisc_hi])
  have hApos : (0 : ℝ) < 2 * A := by linarith only [hA_lo]
  have hEhi_lo : (-0.527 : ℝ) < (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A) := by
    rw [lt_div_iff₀ hApos]
    nlinarith only [hB_hi, hsq_lo, hA_lo]
  have hEhi_hi : (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A) < (-0.520 : ℝ) := by
    rw [div_lt_iff₀ hApos]
    have hnum_hi : -B + Real.sqrt (B ^ 2 - 4 * A * C) < (-6.659 : ℝ) := by
      linarith only [hB_lo, hsq_hi]
    have hcden : (-6.65 : ℝ) < (-0.520) * (2 * A) := by
      nlinarith only [hA_hi]
    linarith only [hnum_hi, hcden]
  have hden : (0 : ℝ) < 1 + pi := by linarith only [hpi_lo]
  have hEpi_hi : (-0.500) * (1 + K * pi) / (1 + pi) < (-0.5501 : ℝ) := by
    rw [div_lt_iff₀ hden]
    nlinarith only [hpi_lo, hpi_hi]
  have hEpi_lo : (-0.5503 : ℝ) < (-0.500) * (1 + K * pi) / (1 + pi) := by
    rw [lt_div_iff₀ hden]
    nlinarith only [hpi_lo, hpi_hi]
  refine ⟨?_, ?_⟩
  · change (0.0220 : ℝ) <
      (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A) -
      (-0.500) * (1 + K * pi) / (1 + pi)
    linarith only [hEhi_lo, hEpi_hi]
  · change (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A) -
      (-0.500) * (1 + K * pi) / (1 + pi) < (0.0310 : ℝ)
    linarith only [hEhi_hi, hEpi_lo]

/-- `¹⁶O₂` valence overlaps at `R_e = 1.2075 Å`, the ordinary Wolfsberg–Helmholz
`σ_g(2p) - π_u(2p)` gaps, and the same gaps after restoring the overlap metric.
Hartree–Fock depths are `1.244` and `0.632` hartree; ionization-potential depths
are `1.187` and `0.500` hartree. -/
theorem oxygen_O2_overlaps_and_sigma_pi_gap :
    let Re_a0 : ℝ := 1.2075e-10 / oA0
    let xc : ℝ := (123 / 16 : ℝ) * Re_a0
    let xa : ℝ := (2235 / 1000 : ℝ) * Re_a0
    let S1s := overlap1s xc
    let s_ss := overlap2s xa
    let s_sp := overlap2s2pSig xa
    let s_ps := overlap2pSig xa
    let s_pi := overlap2pPi xa
    let gHF := oWhOrdinaryGap s_ss s_sp s_ps s_pi 1.244 0.632
    let gEX := oWhOrdinaryGap s_ss s_sp s_ps s_pi 1.187 0.500
    let gHFn := oWhNormalizedGap s_ss s_sp s_ps s_pi (-1.244) (-0.632)
    let gEXn := oWhNormalizedGap s_ss s_sp s_ps s_pi (-1.187) (-0.500)
    2.28184 < Re_a0 ∧ Re_a0 < 2.28185 ∧
      17.5416 < xc ∧ xc < 17.5418 ∧
      5.09990 < xa ∧ xa < 5.09995 ∧
      2.91e-6 < S1s ∧ S1s < 2.925e-6 ∧
      0.28915 < s_ss ∧ s_ss < 0.28923 ∧
      0.32237 < s_sp ∧ s_sp < 0.32257 ∧
      0.31384 < s_ps ∧ s_ps < 0.31398 ∧
      0.15451 < s_pi ∧ s_pi < 0.15457 ∧
      1.87 < gHF * oHaInf ∧ gHF * oHaInf < 1.91 ∧
      1.32 < gEX * oHaInf ∧ gEX * oHaInf < 1.35 ∧
      0.54 < gHFn * oHaInf ∧ gHFn * oHaInf < 0.78 ∧
      0.59 < gEXn * oHaInf ∧ gEXn * oHaInf < 0.85 := by
  dsimp only
  set Re_a0 : ℝ := 1.2075e-10 / oA0
  set xc : ℝ := (123 / 16 : ℝ) * Re_a0
  set xa : ℝ := (2235 / 1000 : ℝ) * Re_a0
  have hRe_lo : (2.28184 : ℝ) < Re_a0 := by norm_num [Re_a0]
  have hRe_hi : Re_a0 < (2.28185 : ℝ) := by norm_num [Re_a0]
  have hxc_lo : (17.5416 : ℝ) < xc := by norm_num [xc, Re_a0]
  have hxc_hi : xc < (17.5418 : ℝ) := by norm_num [xc, Re_a0]
  have hxa_lo : (5.09990 : ℝ) < xa := by norm_num [xa, Re_a0]
  have hxa_hi : xa < (5.09995 : ℝ) := by norm_num [xa, Re_a0]
  -- exp(xa) = exp(5 + r), r ∈ (0.09990, 0.09995)
  have hexp_r_lo : (1.10505 : ℝ) < Real.exp (0.09990 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.09990) 8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith
  have hexp_r_hi : Real.exp (0.09995 : ℝ) < (1.10512 : ℝ) := by
    have h := Real.exp_bound (x := (0.09995 : ℝ)) (n := 8) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2
    norm_num at h1
    linarith
  have hexp_xa_lo : (164.00 : ℝ) < Real.exp xa :=
    lt_exp_of_decomp 5 (by linarith [hxa_lo]) (by norm_num) hexp_r_lo (by norm_num)
  have hexp_xa_hi : Real.exp xa < (164.03 : ℝ) :=
    exp_lt_of_decomp 5 (by linarith [hxa_hi]) hexp_r_hi (by norm_num)
  have hex_lo : (0.0060964 : ℝ) < Real.exp (-xa) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos xa)]
    linarith only [hexp_xa_hi]
  have hex_hi : Real.exp (-xa) < (0.0060977 : ℝ) := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos xa) (by norm_num)]
    linarith only [hexp_xa_lo]
  have hx2_lo : (26.0089 : ℝ) < xa ^ 2 := by nlinarith only [hxa_lo]
  have hx2_hi : xa ^ 2 < (26.0095 : ℝ) := by nlinarith only [hxa_lo, hxa_hi]
  have hx3_lo : (132.642 : ℝ) < xa ^ 3 := by nlinarith only [hxa_lo, hx2_lo]
  have hx3_hi : xa ^ 3 < (132.649 : ℝ) := by nlinarith only [hxa_lo, hxa_hi, hx2_lo, hx2_hi]
  have hx4_lo : (676.46 : ℝ) < xa ^ 4 := by nlinarith only [hx2_lo]
  have hx4_hi : xa ^ 4 < (676.50 : ℝ) := by nlinarith only [hx2_lo, hx2_hi]
  have hs3_lo : (1.73205 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs3_hi : Real.sqrt 3 < (1.73206 : ℝ) :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hss_lo : (0.28915 : ℝ) < overlap2s xa := by
    unfold overlap2s
    have hp : (47.429 : ℝ) <
        1 + xa + (4 / 9 : ℝ) * xa ^ 2 + (1 / 9 : ℝ) * xa ^ 3 + (1 / 45 : ℝ) * xa ^ 4 := by
      linarith only [hxa_lo, hx2_lo, hx3_lo, hx4_lo]
    nlinarith only [hp, hex_lo]
  have hss_hi : overlap2s xa < (0.28923 : ℝ) := by
    unfold overlap2s
    have hp : 1 + xa + (4 / 9 : ℝ) * xa ^ 2 + (1 / 9 : ℝ) * xa ^ 3 + (1 / 45 : ℝ) * xa ^ 4 <
        (47.432 : ℝ) := by
      linarith only [hxa_hi, hx2_hi, hx3_hi, hx4_hi]
    nlinarith only [hp, hex_lo, hex_hi]
  have hsp_lo : (0.32237 : ℝ) < overlap2s2pSig xa := by
    unfold overlap2s2pSig
    have hq_lo : (0.09814 : ℝ) < xa / (30 * Real.sqrt 3) := by
      rw [lt_div_iff₀ (by linarith only [hs3_lo])]
      nlinarith only [hxa_lo, hs3_hi]
    have hq_hi : xa / (30 * Real.sqrt 3) < (0.09820 : ℝ) := by
      rw [div_lt_iff₀ (by linarith only [hs3_lo])]
      nlinarith only [hxa_hi, hs3_lo]
    have hp : (538.84 : ℝ) < 15 + 15 * xa + 7 * xa ^ 2 + 2 * xa ^ 3 := by
      linarith only [hxa_lo, hx2_lo, hx3_lo]
    have hp_hi : 15 + 15 * xa + 7 * xa ^ 2 + 2 * xa ^ 3 < (538.87 : ℝ) := by
      linarith only [hxa_hi, hx2_hi, hx3_hi]
    have hqp := mul_pos_pos hq_lo hq_hi hp hp_hi (by norm_num) (by norm_num)
    have hm : (52.88 : ℝ) <
        (xa / (30 * Real.sqrt 3)) * (15 + 15 * xa + 7 * xa ^ 2 + 2 * xa ^ 3) := by
      linarith only [hqp.1]
    have hm_hi :
        (xa / (30 * Real.sqrt 3)) * (15 + 15 * xa + 7 * xa ^ 2 + 2 * xa ^ 3) < (52.92 : ℝ) := by
      linarith only [hqp.2]
    have hme := (mul_pos_pos hm hm_hi hex_lo hex_hi (by norm_num) (by norm_num)).1
    linarith only [hme]
  have hsp_hi : overlap2s2pSig xa < (0.32257 : ℝ) := by
    unfold overlap2s2pSig
    have hq_hi : xa / (30 * Real.sqrt 3) < (0.09816 : ℝ) := by
      rw [div_lt_iff₀ (by linarith only [hs3_lo])]
      nlinarith only [hxa_hi, hs3_lo]
    have hq_pos : 0 < xa / (30 * Real.sqrt 3) :=
      div_pos (lt_trans (by norm_num) hxa_lo) (mul_pos (by norm_num) (lt_trans (by norm_num) hs3_lo))
    have hp : 15 + 15 * xa + 7 * xa ^ 2 + 2 * xa ^ 3 < (538.87 : ℝ) := by
      linarith only [hxa_hi, hx2_hi, hx3_hi]
    have hm : (xa / (30 * Real.sqrt 3)) * (15 + 15 * xa + 7 * xa ^ 2 + 2 * xa ^ 3) <
        (52.90 : ℝ) := by
      nlinarith only [hq_pos, hq_hi, hp]
    have hm_pos : 0 < (xa / (30 * Real.sqrt 3)) * (15 + 15 * xa + 7 * xa ^ 2 + 2 * xa ^ 3) := by
      nlinarith only [hq_pos, hxa_lo, hx2_lo, hx3_lo]
    nlinarith only [hm, hm_pos, hex_lo, hex_hi]
  have hps_lo : (0.31384 : ℝ) < overlap2pSig xa := by
    unfold overlap2pSig
    have hp : (51.48 : ℝ) <
        -1 - xa - (1 / 5 : ℝ) * xa ^ 2 + (2 / 15 : ℝ) * xa ^ 3 + (1 / 15 : ℝ) * xa ^ 4 := by
      linarith only [hxa_hi, hx2_hi, hx3_lo, hx4_lo]
    nlinarith only [hp, hex_lo]
  have hps_hi : overlap2pSig xa < (0.31398 : ℝ) := by
    unfold overlap2pSig
    have hp : -1 - xa - (1 / 5 : ℝ) * xa ^ 2 + (2 / 15 : ℝ) * xa ^ 3 + (1 / 15 : ℝ) * xa ^ 4 <
        (51.49 : ℝ) := by
      linarith only [hxa_lo, hx2_lo, hx3_hi, hx4_hi]
    nlinarith only [hp, hex_lo, hex_hi]
  have hpi_lo : (0.15451 : ℝ) < overlap2pPi xa := by
    unfold overlap2pPi
    have hp : (25.345 : ℝ) < 1 + xa + (2 / 5 : ℝ) * xa ^ 2 + (1 / 15 : ℝ) * xa ^ 3 := by
      linarith only [hxa_lo, hx2_lo, hx3_lo]
    nlinarith only [hp, hex_lo]
  have hpi_hi : overlap2pPi xa < (0.15457 : ℝ) := by
    unfold overlap2pPi
    have hp : 1 + xa + (2 / 5 : ℝ) * xa ^ 2 + (1 / 15 : ℝ) * xa ^ 3 < (25.348 : ℝ) := by
      linarith only [hxa_hi, hx2_hi, hx3_hi]
    nlinarith only [hp, hex_lo, hex_hi]
  -- Core overlap at xc ≈ 17.54
  have hexp_c_lo : (1.7187 : ℝ) < Real.exp (0.5416 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.5416) 8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith
  have hexp_c_hi : Real.exp (0.5418 : ℝ) < (1.7192 : ℝ) := by
    have h := Real.exp_bound (x := (0.5418 : ℝ)) (n := 8) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2
    norm_num at h1
    linarith
  have hexp_xc_lo : (4.150e7 : ℝ) < Real.exp xc :=
    lt_exp_of_decomp 17 (by linarith [hxc_lo]) (by norm_num) hexp_c_lo (by norm_num)
  have hexp_xc_hi : Real.exp xc < (4.160e7 : ℝ) :=
    exp_lt_of_decomp 17 (by linarith [hxc_hi]) hexp_c_hi (by norm_num)
  have hS1s_lo : (2.91e-6 : ℝ) < overlap1s xc := by
    unfold overlap1s
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos xc)]
    have hnum : (121.10 : ℝ) < 1 + xc + xc ^ 2 / 3 := by nlinarith only [hxc_lo]
    nlinarith only [hnum, hexp_xc_hi]
  have hS1s_hi : overlap1s xc < (2.925e-6 : ℝ) := by
    unfold overlap1s
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos xc)]
    have hnum : 1 + xc + xc ^ 2 / 3 < (121.13 : ℝ) := by nlinarith only [hxc_lo, hxc_hi]
    nlinarith only [hnum, hexp_xc_lo]
  -- Ordinary gaps from the overlap windows.
  have hHa_lo : (27.211 : ℝ) < oHaInf := by norm_num
  have hHa_hi : oHaInf < (27.212 : ℝ) := by norm_num
  have hgHF_lo : (0.0689 : ℝ) < oWhOrdinaryGap (overlap2s xa) (overlap2s2pSig xa)
      (overlap2pSig xa) (overlap2pPi xa) 1.244 0.632 := by
    unfold oWhOrdinaryGap
    set bss := (7 / 4 : ℝ) * overlap2s xa * 1.244
    set bsp := (7 / 4 : ℝ) * overlap2s2pSig xa * (1.244 + 0.632) / 2
    set bps := (7 / 4 : ℝ) * overlap2pSig xa * 0.632
    set bpi := (7 / 4 : ℝ) * overlap2pPi xa * 0.632
    have hbss_lo : (0.6294 : ℝ) < bss := by dsimp [bss]; nlinarith only [hss_lo]
    have hbss_hi : bss < (0.6297 : ℝ) := by dsimp [bss]; nlinarith only [hss_hi]
    have hbsp_lo : (0.5291 : ℝ) < bsp := by dsimp [bsp]; nlinarith only [hsp_lo]
    have hbsp_hi : bsp < (0.5295 : ℝ) := by dsimp [bsp]; nlinarith only [hsp_hi]
    have hbps_lo : (0.3471 : ℝ) < bps := by dsimp [bps]; nlinarith only [hps_lo]
    have hbps_hi : bps < (0.3473 : ℝ) := by dsimp [bps]; nlinarith only [hps_hi]
    have hbpi_lo : (0.17088 : ℝ) < bpi := by dsimp [bpi]; nlinarith only [hpi_lo]
    have hbpi_hi : bpi < (0.17096 : ℝ) := by dsimp [bpi]; nlinarith only [hpi_hi]
    have hH11_lo : (-1.8737 : ℝ) < -1.244 - bss := by linarith only [hbss_hi]
    have hH11_hi : -1.244 - bss < (-1.8734 : ℝ) := by linarith only [hbss_lo]
    have hH22_lo : (-0.9793 : ℝ) < -0.632 - bps := by linarith only [hbps_hi]
    have hH22_hi : -0.632 - bps < (-0.9791 : ℝ) := by linarith only [hbps_lo]
    have hd_lo : (-0.8946 : ℝ) < (-1.244 - bss) - (-0.632 - bps) := by
      linarith only [hH11_lo, hH22_hi]
    have hd_hi : (-1.244 - bss) - (-0.632 - bps) < (-0.8941 : ℝ) := by
      linarith only [hH11_hi, hH22_lo]
    have hsq_lo : (1.3852 : ℝ) <
        Real.sqrt (((-1.244 - bss) - (-0.632 - bps)) ^ 2 + 4 * bsp ^ 2) :=
      lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hd_lo, hd_hi, hbsp_lo])
    have hEpi_hi : -0.632 - bpi < (-0.80288 : ℝ) := by linarith only [hbpi_lo]
    linarith only [hH11_lo, hH22_lo, hsq_lo, hEpi_hi]
  have hgHF_hi : oWhOrdinaryGap (overlap2s xa) (overlap2s2pSig xa)
      (overlap2pSig xa) (overlap2pPi xa) 1.244 0.632 < (0.06993 : ℝ) := by
    unfold oWhOrdinaryGap
    set bss := (7 / 4 : ℝ) * overlap2s xa * 1.244
    set bsp := (7 / 4 : ℝ) * overlap2s2pSig xa * (1.244 + 0.632) / 2
    set bps := (7 / 4 : ℝ) * overlap2pSig xa * 0.632
    set bpi := (7 / 4 : ℝ) * overlap2pPi xa * 0.632
    have hbss_lo : (0.6294 : ℝ) < bss := by dsimp [bss]; nlinarith only [hss_lo]
    have hbss_hi : bss < (0.6297 : ℝ) := by dsimp [bss]; nlinarith only [hss_hi]
    have hbsp_lo : (0.5291 : ℝ) < bsp := by dsimp [bsp]; nlinarith only [hsp_lo]
    have hbsp_hi : bsp < (0.5295 : ℝ) := by dsimp [bsp]; nlinarith only [hsp_hi]
    have hbps_lo : (0.3471 : ℝ) < bps := by dsimp [bps]; nlinarith only [hps_lo]
    have hbps_hi : bps < (0.3473 : ℝ) := by dsimp [bps]; nlinarith only [hps_hi]
    have hbpi_lo : (0.17088 : ℝ) < bpi := by dsimp [bpi]; nlinarith only [hpi_lo]
    have hbpi_hi : bpi < (0.17096 : ℝ) := by dsimp [bpi]; nlinarith only [hpi_hi]
    have hH11_lo : (-1.8737 : ℝ) < -1.244 - bss := by linarith only [hbss_hi]
    have hH11_hi : -1.244 - bss < (-1.8734 : ℝ) := by linarith only [hbss_lo]
    have hH22_lo : (-0.9793 : ℝ) < -0.632 - bps := by linarith only [hbps_hi]
    have hH22_hi : -0.632 - bps < (-0.9791 : ℝ) := by linarith only [hbps_lo]
    have hd_lo : (-0.8946 : ℝ) < (-1.244 - bss) - (-0.632 - bps) := by
      linarith only [hH11_lo, hH22_hi]
    have hd_hi : (-1.244 - bss) - (-0.632 - bps) < (-0.8941 : ℝ) := by
      linarith only [hH11_hi, hH22_lo]
    have hsq_hi : Real.sqrt (((-1.244 - bss) - (-0.632 - bps)) ^ 2 + 4 * bsp ^ 2) <
        (1.3864 : ℝ) :=
      sqrt_lt_of_lt_sq (by positivity) (by norm_num)
        (by nlinarith only [hd_lo, hd_hi, hbsp_lo, hbsp_hi])
    have hEpi_lo : (-0.80297 : ℝ) < -0.632 - bpi := by linarith only [hbpi_hi]
    linarith only [hH11_hi, hH22_hi, hsq_hi, hEpi_lo]
  have hgEX_lo : (0.0486 : ℝ) < oWhOrdinaryGap (overlap2s xa) (overlap2s2pSig xa)
      (overlap2pSig xa) (overlap2pPi xa) 1.187 0.500 := by
    unfold oWhOrdinaryGap
    set bss := (7 / 4 : ℝ) * overlap2s xa * 1.187
    set bsp := (7 / 4 : ℝ) * overlap2s2pSig xa * (1.187 + 0.500) / 2
    set bps := (7 / 4 : ℝ) * overlap2pSig xa * 0.500
    set bpi := (7 / 4 : ℝ) * overlap2pPi xa * 0.500
    have hbss_lo : (0.6006 : ℝ) < bss := by dsimp [bss]; nlinarith only [hss_lo]
    have hbss_hi : bss < (0.6009 : ℝ) := by dsimp [bss]; nlinarith only [hss_hi]
    have hbsp_lo : (0.4758 : ℝ) < bsp := by dsimp [bsp]; nlinarith only [hsp_lo]
    have hbsp_hi : bsp < (0.4762 : ℝ) := by dsimp [bsp]; nlinarith only [hsp_hi]
    have hbps_lo : (0.2746 : ℝ) < bps := by dsimp [bps]; nlinarith only [hps_lo]
    have hbps_hi : bps < (0.2748 : ℝ) := by dsimp [bps]; nlinarith only [hps_hi]
    have hbpi_lo : (0.13519 : ℝ) < bpi := by dsimp [bpi]; nlinarith only [hpi_lo]
    have hbpi_hi : bpi < (0.13525 : ℝ) := by dsimp [bpi]; nlinarith only [hpi_hi]
    have hH11_lo : (-1.7879 : ℝ) < -1.187 - bss := by linarith only [hbss_hi]
    have hH11_hi : -1.187 - bss < (-1.7876 : ℝ) := by linarith only [hbss_lo]
    have hH22_lo : (-0.7748 : ℝ) < -0.500 - bps := by linarith only [hbps_hi]
    have hH22_hi : -0.500 - bps < (-0.7746 : ℝ) := by linarith only [hbps_lo]
    have hd_lo : (-1.0133 : ℝ) < (-1.187 - bss) - (-0.500 - bps) := by
      linarith only [hH11_lo, hH22_hi]
    have hd_hi : (-1.187 - bss) - (-0.500 - bps) < (-1.0127 : ℝ) := by
      linarith only [hH11_hi, hH22_lo]
    have hsq_lo : (1.3896 : ℝ) <
        Real.sqrt (((-1.187 - bss) - (-0.500 - bps)) ^ 2 + 4 * bsp ^ 2) :=
      lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hd_lo, hd_hi, hbsp_lo])
    have hEpi_hi : -0.500 - bpi < (-0.63519 : ℝ) := by linarith only [hbpi_lo]
    linarith only [hH11_lo, hH22_lo, hsq_lo, hEpi_hi]
  have hgEX_hi : oWhOrdinaryGap (overlap2s xa) (overlap2s2pSig xa)
      (overlap2pSig xa) (overlap2pPi xa) 1.187 0.500 < (0.0496 : ℝ) := by
    unfold oWhOrdinaryGap
    set bss := (7 / 4 : ℝ) * overlap2s xa * 1.187
    set bsp := (7 / 4 : ℝ) * overlap2s2pSig xa * (1.187 + 0.500) / 2
    set bps := (7 / 4 : ℝ) * overlap2pSig xa * 0.500
    set bpi := (7 / 4 : ℝ) * overlap2pPi xa * 0.500
    have hbss_lo : (0.6006 : ℝ) < bss := by dsimp [bss]; nlinarith only [hss_lo]
    have hbss_hi : bss < (0.6009 : ℝ) := by dsimp [bss]; nlinarith only [hss_hi]
    have hbsp_lo : (0.4758 : ℝ) < bsp := by dsimp [bsp]; nlinarith only [hsp_lo]
    have hbsp_hi : bsp < (0.4762 : ℝ) := by dsimp [bsp]; nlinarith only [hsp_hi]
    have hbps_lo : (0.2746 : ℝ) < bps := by dsimp [bps]; nlinarith only [hps_lo]
    have hbps_hi : bps < (0.2748 : ℝ) := by dsimp [bps]; nlinarith only [hps_hi]
    have hbpi_hi : bpi < (0.13525 : ℝ) := by dsimp [bpi]; nlinarith only [hpi_hi]
    have hH11_lo : (-1.7879 : ℝ) < -1.187 - bss := by linarith only [hbss_hi]
    have hH11_hi : -1.187 - bss < (-1.7876 : ℝ) := by linarith only [hbss_lo]
    have hH22_lo : (-0.7748 : ℝ) < -0.500 - bps := by linarith only [hbps_hi]
    have hH22_hi : -0.500 - bps < (-0.7746 : ℝ) := by linarith only [hbps_lo]
    have hd_lo : (-1.0133 : ℝ) < (-1.187 - bss) - (-0.500 - bps) := by
      linarith only [hH11_lo, hH22_hi]
    have hd_hi : (-1.187 - bss) - (-0.500 - bps) < (-1.0127 : ℝ) := by
      linarith only [hH11_hi, hH22_lo]
    have hsq_hi : Real.sqrt (((-1.187 - bss) - (-0.500 - bps)) ^ 2 + 4 * bsp ^ 2) <
        (1.3907 : ℝ) :=
      sqrt_lt_of_lt_sq (by positivity) (by norm_num)
        (by nlinarith only [hd_lo, hd_hi, hbsp_lo, hbsp_hi])
    have hEpi_lo : (-0.63525 : ℝ) < -0.500 - bpi := by linarith only [hbpi_hi]
    linarith only [hH11_hi, hH22_hi, hsq_hi, hEpi_lo]
  -- Overlap-normalized gaps, from the same valence windows.
  obtain ⟨hgHFn_lo, hgHFn_hi⟩ :=
    o_norm_hf_gap hss_lo hss_hi hsp_lo hsp_hi hps_lo hps_hi hpi_lo hpi_hi
  obtain ⟨hgEXn_lo, hgEXn_hi⟩ :=
    o_norm_ex_gap hss_lo hss_hi hsp_lo hsp_hi hps_lo hps_hi hpi_lo hpi_hi
  refine ⟨hRe_lo, hRe_hi, hxc_lo, hxc_hi, hxa_lo, hxa_hi, hS1s_lo, hS1s_hi,
    hss_lo, hss_hi, hsp_lo, hsp_hi, hps_lo, hps_hi, hpi_lo, hpi_hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith only [hgHF_lo, hHa_lo]
  · nlinarith only [hgHF_hi, hHa_hi]
  · nlinarith only [hgEX_lo, hHa_lo]
  · nlinarith only [hgEX_hi, hHa_hi]
  · nlinarith only [hgHFn_lo, hHa_lo]
  · nlinarith only [hgHFn_hi, hHa_hi]
  · nlinarith only [hgEXn_lo, hHa_lo]
  · nlinarith only [hgEXn_hi, hHa_hi]

/-- Two orthogonal real `π` orbitals. The triplet `X ³Σ_g⁻` sits at `J_xy - K`,
the open singlet `a ¹Δ_g` at `J_xy + K`, and the closed singlet `b ¹Σ_g⁺`
(`(π_x² + π_y²)/√2`) at `J_xx + K`. The equivalent-electron relation
`J_xx - J_xy = 2K` then spaces the singlets by `2K` and `4K` above the triplet. -/
theorem oxygen_pi_star_term_ladder {Jxy Jxx K : ℝ} (hK : 0 < K) (hrel : Jxx - Jxy = 2 * K) :
    let E3 := Jxy - K
    let Ed := Jxy + K
    let Es := Jxx + K
    Ed - E3 = 2 * K ∧ Es - Ed = 2 * K ∧ Es - E3 = 4 * K ∧ E3 < Ed ∧ Ed < Es := by
  dsimp only
  refine ⟨by ring, ?_, ?_, by linarith, ?_⟩
  · linarith
  · linarith
  · linarith

/-- Equivalent `p`-shell coefficients: the exchange is `(3/25) F²` and
`J_xx - J_xy = (6/25) F² = 2K`. -/
theorem oxygen_p_shell_exchange_coefficients (F2 : ℝ) :
    (6 / 25 : ℝ) * F2 = 2 * ((3 / 25 : ℝ) * F2) := by
  ring

/-- One-center piece of the antibonding exchange. With `N² = 1/(2(1-S))`,
two atomic centers contribute `2 N⁴ K_atom = K_atom / (2 (1-S)²)`, and twice
that interval is `K_atom / (1-S)²`. -/
theorem oxygen_pi_g_one_center_scale {Kat S : ℝ} (hS : S < 1) :
    let Nsq := 1 / (2 * (1 - S))
    2 * (Nsq ^ 2 * Kat) = Kat / (2 * (1 - S) ^ 2) ∧
      2 * (Kat / (2 * (1 - S) ^ 2)) = Kat / (1 - S) ^ 2 := by
  dsimp only
  have hne : (1 - S) ≠ 0 := (sub_pos.mpr hS).ne'
  constructor
  · field_simp [hne]
  · field_simp [hne]

/-- The one-center interval `2K` lies near `1.551 eV`, and `4K` near `3.103 eV`.
The atmospheric origins sit lower: `a ¹Δ_g` at `7918.1 cm⁻¹` and `b ¹Σ_g⁺` at
`13195.1 cm⁻¹`. -/
theorem oxygen_one_center_singlet_gap :
    let xa : ℝ := (2235 / 1000 : ℝ) * (1.2075e-10 / oA0)
    let S := overlap2pPi xa
    let F2 : ℝ := radFk oOrb2pI_DZ 2
    let twoK := oOneCenterTwoK F2 S * oHaInf
    let fourK := 2 * twoK
    let aObs := (7918.1 : ℝ) * oCmToEv
    let bObs := (13195.1 : ℝ) * oCmToEv
    0.33958 < F2 ∧ F2 < 0.33959 ∧
      0.1545 < S ∧ S < 0.1546 ∧
      1.551 < twoK ∧ twoK < 1.552 ∧
      3.102 < fourK ∧ fourK < 3.104 ∧
      0.9816 < aObs ∧ aObs < 0.9818 ∧
      1.6359 < bObs ∧ bObs < 1.6361 ∧
      0.569 < twoK - aObs ∧ twoK - aObs < 0.571 ∧
      1.465 < fourK - bObs ∧ fourK - bObs < 1.469 ∧
      aObs < twoK ∧ bObs < fourK := by
  dsimp only
  obtain ⟨hF_lo_q, hF_hi_q⟩ := oxygen_dz_F2_rat
  have hF_lo : (33958 / 100000 : ℝ) < (radFk oOrb2pI_DZ 2 : ℝ) :=
    rat_lt_realCast (x := (33958 / 100000 : ℝ)) (by norm_num) hF_lo_q
  have hF_hi : (radFk oOrb2pI_DZ 2 : ℝ) < (33959 / 100000 : ℝ) :=
    realCast_lt_rat hF_hi_q (x := (33959 / 100000 : ℝ)) (by norm_num)
  have hS := oxygen_O2_overlaps_and_sigma_pi_gap
  -- S_π is conjuncts 15 and 16 of that theorem (0-based indices 14, 15) after the
  -- eight geometry/core facts and six valence bounds. Unpack by projection.
  have hS_tight_lo : (0.15451 : ℝ) <
      overlap2pPi ((2235 / 1000 : ℝ) * (1.2075e-10 / oA0)) :=
    hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hS_tight_hi :
      overlap2pPi ((2235 / 1000 : ℝ) * (1.2075e-10 / oA0)) < (0.15457 : ℝ) :=
    hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hS_lo : (0.1545 : ℝ) < overlap2pPi ((2235 / 1000 : ℝ) * (1.2075e-10 / oA0)) := by
    linarith only [hS_tight_lo]
  have hS_hi : overlap2pPi ((2235 / 1000 : ℝ) * (1.2075e-10 / oA0)) < (0.1546 : ℝ) := by
    linarith only [hS_tight_hi]
  have hHa_lo : (27.211 : ℝ) < oHaInf := by norm_num
  have hHa_hi : oHaInf < (27.212 : ℝ) := by norm_num
  have hden_lo : (0.71470 : ℝ) < (1 - overlap2pPi ((2235 / 1000 : ℝ) * (1.2075e-10 / oA0))) ^ 2 := by
    nlinarith only [hS_hi]
  have hden_hi : (1 - overlap2pPi ((2235 / 1000 : ℝ) * (1.2075e-10 / oA0))) ^ 2 < (0.71488 : ℝ) := by
    nlinarith only [hS_lo, hS_hi]
  have hden_pos : (0 : ℝ) < (1 - overlap2pPi ((2235 / 1000 : ℝ) * (1.2075e-10 / oA0))) ^ 2 := by
    nlinarith only [hden_lo]
  have hKat_lo : (0.0407496 : ℝ) < (3 / 25 : ℝ) * (radFk oOrb2pI_DZ 2 : ℝ) := by
    nlinarith only [hF_lo]
  have hKat_hi : (3 / 25 : ℝ) * (radFk oOrb2pI_DZ 2 : ℝ) < (0.0407508 : ℝ) := by
    nlinarith only [hF_hi]
  unfold oOneCenterTwoK
  have htwoH_lo : (0.05700 : ℝ) <
      ((3 / 25 : ℝ) * (radFk oOrb2pI_DZ 2 : ℝ)) /
        (1 - overlap2pPi ((2235 / 1000 : ℝ) * (1.2075e-10 / oA0))) ^ 2 := by
    rw [lt_div_iff₀ hden_pos]
    nlinarith only [hKat_lo, hden_hi]
  have htwoH_hi :
      ((3 / 25 : ℝ) * (radFk oOrb2pI_DZ 2 : ℝ)) /
        (1 - overlap2pPi ((2235 / 1000 : ℝ) * (1.2075e-10 / oA0))) ^ 2 < (0.05702 : ℝ) := by
    rw [div_lt_iff₀ hden_pos]
    nlinarith only [hKat_hi, hden_lo]
  have htwo_lo : (1.551 : ℝ) <
      ((3 / 25 : ℝ) * (radFk oOrb2pI_DZ 2 : ℝ)) /
        (1 - overlap2pPi ((2235 / 1000 : ℝ) * (1.2075e-10 / oA0))) ^ 2 * oHaInf := by
    nlinarith only [htwoH_lo, hHa_lo]
  have htwo_hi :
      ((3 / 25 : ℝ) * (radFk oOrb2pI_DZ 2 : ℝ)) /
        (1 - overlap2pPi ((2235 / 1000 : ℝ) * (1.2075e-10 / oA0))) ^ 2 * oHaInf < (1.552 : ℝ) := by
    nlinarith only [htwoH_hi, hHa_hi]
  have ha_lo : (0.9816 : ℝ) < (7918.1 : ℝ) * oCmToEv := by norm_num
  have ha_hi : (7918.1 : ℝ) * oCmToEv < (0.9818 : ℝ) := by norm_num
  have hb_lo : (1.6359 : ℝ) < (13195.1 : ℝ) * oCmToEv := by norm_num
  have hb_hi : (13195.1 : ℝ) * oCmToEv < (1.6361 : ℝ) := by norm_num
  have hFdec_lo : (0.33958 : ℝ) < (radFk oOrb2pI_DZ 2 : ℝ) := by
    rw [show (0.33958 : ℝ) = (33958 / 100000 : ℝ) by norm_num]
    exact hF_lo
  have hFdec_hi : (radFk oOrb2pI_DZ 2 : ℝ) < (0.33959 : ℝ) := by
    rw [show (0.33959 : ℝ) = (33959 / 100000 : ℝ) by norm_num]
    exact hF_hi
  refine ⟨hFdec_lo, hFdec_hi, hS_lo, hS_hi, htwo_lo, htwo_hi, ?_, ?_, ha_lo, ha_hi, hb_lo, hb_hi,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [htwo_lo]
  · linarith only [htwo_hi]
  · linarith only [htwo_lo, ha_hi]
  · linarith only [htwo_hi, ha_lo]
  · linarith only [htwo_lo, hb_hi]
  · linarith only [htwo_hi, hb_lo]
  · linarith only [htwo_lo, ha_hi]
  · linarith only [htwo_lo, hb_hi]

/-- Tangential push of water's two equivalent lone pairs: exactly twice the ammonia push
`T_lone(x) = x / (1 + x² + 2x/3)^{3/2}`. -/
noncomputable def oWaterLonePush (x : ℝ) : ℝ :=
  2 * nh3LonePairPush x

/-- Rigid rotors of bent `H₂¹⁶O` (`R_e = 0.9575 Å`, half-angle cosine `0.612355272`),
pyramidal `H₃O⁺` (`R_e = 0.974 Å`, bond-angle cosine `-0.363251`), and bent `O₃`
(`R_e = 1.2717 Å`, half-angle cosine `0.524135`). The windows contain the published
constants `27.393 / 14.595 / 9.522`, `11.07 / 6.47`, and `3.5584 / 0.4493 / 0.3989 cm⁻¹`. -/
theorem oxygen_triatomic_rotors :
    let mH : ℝ := 1.007825032 * oUAmu
    let mO : ℝ := 15.99491461957 * oUAmu
    let cosW : ℝ := 0.612355272
    let IaW : ℝ := (2 * mH * mO / (mO + 2 * mH)) * (0.9575e-10) ^ 2 * cosW ^ 2
    let IbW : ℝ := 2 * mH * (0.9575e-10) ^ 2 * (1 - cosW ^ 2)
    let IcW : ℝ := IaW + IbW
    let cosH : ℝ := -0.363251
    let sin2H : ℝ := (2 / 3 : ℝ) * (1 - cosH)
    let cos2H : ℝ := (1 + 2 * cosH) / 3
    let IcH : ℝ := 3 * mH * (0.974e-10) ^ 2 * sin2H
    let IbH : ℝ := (3 / 2 : ℝ) * mH * (0.974e-10) ^ 2 * sin2H +
      (3 * mH * mO / (mO + 3 * mH)) * (0.974e-10) ^ 2 * cos2H
    let cosZ : ℝ := 0.524135
    let IaZ : ℝ := (2 / 3 : ℝ) * mO * (1.2717e-10) ^ 2 * cosZ ^ 2
    let IbZ : ℝ := 2 * mO * (1.2717e-10) ^ 2 * (1 - cosZ ^ 2)
    let IcZ : ℝ := IaZ + IbZ
    let rot (I : ℝ) : ℝ := oHbar / (4 * π * oC * I) / 100
    27.39 < rot IaW ∧ rot IaW < 27.40 ∧
      14.59 < rot IbW ∧ rot IbW < 14.60 ∧
      9.52 < rot IcW ∧ rot IcW < 9.53 ∧
      11.06 < rot IbH ∧ rot IbH < 11.08 ∧
      6.46 < rot IcH ∧ rot IcH < 6.48 ∧
      3.558 < rot IaZ ∧ rot IaZ < 3.559 ∧
      0.4492 < rot IbZ ∧ rot IbZ < 0.4494 ∧
      0.3988 < rot IcZ ∧ rot IcZ < 0.3990 := by
  dsimp only
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have hd_IaW : (0 : ℝ) < 4 * π * oC * ((2 * (1.007825032 * oUAmu) * (15.99491461957 * oUAmu) /
      (15.99491461957 * oUAmu + 2 * (1.007825032 * oUAmu))) * (0.9575e-10) ^ 2 *
      (0.612355272 : ℝ) ^ 2) := by positivity
  have hd_IbW : (0 : ℝ) < 4 * π * oC * (2 * (1.007825032 * oUAmu) * (0.9575e-10) ^ 2 *
      (1 - (0.612355272 : ℝ) ^ 2)) := by positivity
  have hd_IcW : (0 : ℝ) < 4 * π * oC * ((2 * (1.007825032 * oUAmu) * (15.99491461957 * oUAmu) /
      (15.99491461957 * oUAmu + 2 * (1.007825032 * oUAmu))) * (0.9575e-10) ^ 2 *
      (0.612355272 : ℝ) ^ 2 + 2 * (1.007825032 * oUAmu) * (0.9575e-10) ^ 2 *
      (1 - (0.612355272 : ℝ) ^ 2)) := by positivity
  have hd_IbH : (0 : ℝ) < 4 * π * oC * ((3 / 2 : ℝ) * (1.007825032 * oUAmu) * (0.974e-10) ^ 2 *
      ((2 / 3 : ℝ) * (1 - (-0.363251 : ℝ))) +
      3 * (1.007825032 * oUAmu) * (15.99491461957 * oUAmu) /
        (15.99491461957 * oUAmu + 3 * (1.007825032 * oUAmu)) * (0.974e-10) ^ 2 *
        ((1 + 2 * (-0.363251 : ℝ)) / 3)) := by positivity
  have hd_IcH : (0 : ℝ) < 4 * π * oC * (3 * (1.007825032 * oUAmu) * (0.974e-10) ^ 2 *
      ((2 / 3 : ℝ) * (1 - (-0.363251 : ℝ)))) := by positivity
  have hd_IaZ : (0 : ℝ) < 4 * π * oC * ((2 / 3 : ℝ) * (15.99491461957 * oUAmu) * (1.2717e-10) ^ 2 *
      (0.524135 : ℝ) ^ 2) := by positivity
  have hd_IbZ : (0 : ℝ) < 4 * π * oC * (2 * (15.99491461957 * oUAmu) * (1.2717e-10) ^ 2 *
      (1 - (0.524135 : ℝ) ^ 2)) := by positivity
  have hd_IcZ : (0 : ℝ) < 4 * π * oC * ((2 / 3 : ℝ) * (15.99491461957 * oUAmu) * (1.2717e-10) ^ 2 *
      (0.524135 : ℝ) ^ 2 + 2 * (15.99491461957 * oUAmu) * (1.2717e-10) ^ 2 *
      (1 - (0.524135 : ℝ) ^ 2)) := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd_IaW]; nlinarith only [hpi_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd_IaW]; nlinarith only [hpi_lo]
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd_IbW]; nlinarith only [hpi_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd_IbW]; nlinarith only [hpi_lo]
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd_IcW]; nlinarith only [hpi_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd_IcW]; nlinarith only [hpi_lo]
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd_IbH]; nlinarith only [hpi_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd_IbH]; nlinarith only [hpi_lo]
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd_IcH]; nlinarith only [hpi_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd_IcH]; nlinarith only [hpi_lo]
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd_IaZ]; nlinarith only [hpi_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd_IaZ]; nlinarith only [hpi_lo]
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd_IbZ]; nlinarith only [hpi_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd_IbZ]; nlinarith only [hpi_lo]
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd_IcZ]; nlinarith only [hpi_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd_IcZ]; nlinarith only [hpi_lo]

/-- `¹⁷O` has nuclear spin `I = 5/2`, so the symmetric nuclear-spin count is
`(2I+1)(I+1) = 21` and the antisymmetric count is `(2I+1)I = 15`. Each `¹⁷O` nucleus
is a fermion and the electronic ground state `X ³Σ_g⁻` is antisymmetric under nuclear
exchange, so the nuclear-spin factor must equal `(-1)^N`. Even `N` therefore carries
weight `21` and odd `N` carries weight `15`: the even:odd ratio is `7:5`. Assigning
those weights in the opposite order produces total exchange sign `+1`, the boson case
of `¹⁶O₂`, not `¹⁷O₂`. -/
theorem oxygen_17O2_statistical_weights :
    let I : ℚ := 5 / 2
    let nSym : ℚ := (2 * I + 1) * (I + 1)
    let nAsym : ℚ := (2 * I + 1) * I
    nSym = 21 ∧ nAsym = 15 ∧ nSym / nAsym = 7 / 5 ∧
      (∀ N : ℕ, Even N → (-1 : ℤ) ^ N = 1) ∧
      (∀ N : ℕ, Odd N → (-1 : ℤ) ^ N = -1) ∧
      ((-1 : ℤ) * 1 * 1 = -1) ∧
      ((-1 : ℤ) * (-1) * (-1) = -1) ∧
      ((-1 : ℤ) * 1 * (-1) = 1) ∧
      ((-1 : ℤ) * (-1) * 1 = 1) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  · intro N hN
    obtain ⟨k, hk⟩ := hN
    rw [hk, ← two_mul, pow_mul]
    norm_num
  · intro N hN
    obtain ⟨k, hk⟩ := hN
    rw [hk, pow_add, pow_mul]
    norm_num

/-- Water's lone-pair push is exactly twice ammonia's. It is strictly decreasing on
`[1/√2, 1]`, and the doubled excess over the push at `x = 1` lies in `(13.6%, 14.0%)`
at `x = 0.85` and in `(22.2%, 22.8%)` at `x = 1/√2`, which contain `+13.74%` and
`+22.49%`. -/
theorem oxygen_water_double_lone_pair :
    (∀ x : ℝ, oWaterLonePush x = 2 * nh3LonePairPush x) ∧
      StrictAntiOn oWaterLonePush (Set.Icc (1 / Real.sqrt 2) 1) ∧
      (0.136 : ℝ) < 2 * (nh3LonePairPush 0.85 / nh3LonePairPush 1 - 1) ∧
      2 * (nh3LonePairPush 0.85 / nh3LonePairPush 1 - 1) < (0.140 : ℝ) ∧
      (0.136 : ℝ) < 0.1374 ∧ (0.1374 : ℝ) < 0.140 ∧
      (0.222 : ℝ) < 2 * (nh3LonePairPush (1 / Real.sqrt 2) / nh3LonePairPush 1 - 1) ∧
      2 * (nh3LonePairPush (1 / Real.sqrt 2) / nh3LonePairPush 1 - 1) < (0.228 : ℝ) ∧
      (0.222 : ℝ) < 0.2249 ∧ (0.2249 : ℝ) < 0.228 := by
  have hN := nitrogen_molecular_rotors_and_nh3_lone_pair
  dsimp only at hN
  have h85_lo : (1.068 : ℝ) < nh3LonePairPush 0.85 / nh3LonePairPush 1 :=
    hN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h85_hi : nh3LonePairPush 0.85 / nh3LonePairPush 1 < (1.070 : ℝ) :=
    hN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hs2_lo : (1.111 : ℝ) < nh3LonePairPush (1 / Real.sqrt 2) / nh3LonePairPush 1 :=
    hN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hs2_hi : nh3LonePairPush (1 / Real.sqrt 2) / nh3LonePairPush 1 < (1.114 : ℝ) :=
    hN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hanti : StrictAntiOn oWaterLonePush (Set.Icc (1 / Real.sqrt 2) 1) := by
    have hcont : ContinuousOn oWaterLonePush (Set.Icc (1 / Real.sqrt 2) 1) := by
      intro x hx
      have hd := (tetrahedral_lone_pair_coulomb_deriv (r_b := 1) (r_l := x) zero_lt_one hx.1).1
      have heq : (fun t : ℝ => 2 * (t / Real.sqrt ((1 : ℝ) ^ 2 + t ^ 2 + 2 / 3 * 1 * t) ^ 3)) =
          oWaterLonePush := by
        funext t; unfold oWaterLonePush nh3LonePairPush; ring_nf
      have hd2 := hd.const_mul 2
      rw [heq] at hd2
      exact hd2.continuousAt.continuousWithinAt
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont
    intro x hx
    rw [interior_Icc] at hx
    have hpair := tetrahedral_lone_pair_coulomb_deriv (r_b := 1) (r_l := x) zero_lt_one hx.1.le
    have heq : (fun t : ℝ => 2 * (t / Real.sqrt ((1 : ℝ) ^ 2 + t ^ 2 + 2 / 3 * 1 * t) ^ 3)) =
        oWaterLonePush := by
      funext t; unfold oWaterLonePush nh3LonePairPush; ring_nf
    have hd2 := hpair.1.const_mul 2
    rw [heq] at hd2
    rw [hd2.deriv]
    linarith [hpair.2]
  refine ⟨fun x => by unfold oWaterLonePush; rfl, hanti, ?_, ?_, by norm_num, by norm_num,
    ?_, ?_, by norm_num, by norm_num⟩
  · linarith only [h85_lo]
  · linarith only [h85_hi]
  · linarith only [hs2_lo]
  · linarith only [hs2_hi]

/-- The observed water angle sits strictly below ammonia and methane, and the observed
`O–H` length lies far outside the charge-length scale on which the lone-pair envelope was
derived (`R_e / ℓ_Q > 8.775`). The angle is the measured geometry; it is not re-derived here. -/
theorem oxygen_water_angle_and_length_scale :
    ((104.48 : ℝ) < 106.67 ∧ (106.67 : ℝ) < 109.47) ∧
      (8.775 : ℝ) < 9.575e-11 / 1.381e-36 ∧
      (6.9e25 : ℝ) < 9.575e-11 / 1.381e-36 := by
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

/-- Exact positive sum-of-squares identity used for the `z = 6` metal. -/
theorem oxygen_hexavalent_sum_of_squares (rs : ℝ) :
    (2.15 : ℝ) * rs ^ 3 - 3.421 * rs ^ 2 + 1.1049 * rs + 0.3117 =
      2.15 * rs * (rs - 0.92) ^ 2 + 0.535 * (rs - 0.72) ^ 2 +
        0.05554 * rs + 0.034356 := by
  ring

lemma oMetalEx_bounds :
    (3.4161 : ℝ) < oMetalEx ∧ oMetalEx < 3.4165 := by
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have h9pi_pos : 0 < 9 * π / 4 := by positivity
  have hcube_lo : (1.9191 : ℝ) < (9 * π / 4) ^ ((1 : ℝ) / 3) := by
    have h1 : ((1.9191 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) < (9 * π / 4) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow (by positivity) (by nlinarith only [hpi_lo]) (by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h1
  have hcube_hi : (9 * π / 4) ^ ((1 : ℝ) / 3) < (1.9192 : ℝ) := by
    have h1 : (9 * π / 4) ^ ((1 : ℝ) / 3) < ((1.9192 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow h9pi_pos.le (by nlinarith only [hpi_hi]) (by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h1
  have h6_lo : (3.3019 : ℝ) < (6 : ℝ) ^ ((2 : ℝ) / 3) := by
    have h1 : ((3.3019 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) < ((6 : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 3) = (2 : ℝ) / 3 by norm_num] at h1
    exact h1
  have h6_hi : (6 : ℝ) ^ ((2 : ℝ) / 3) < (3.3020 : ℝ) := by
    have h1 : ((6 : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) < ((3.3020 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 3) = (2 : ℝ) / 3 by norm_num] at h1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h1
    exact h1
  have hfermi_lo : (0.4581 : ℝ) < (3 / (4 * π)) * (9 * π / 4) ^ ((1 : ℝ) / 3) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * π)]
    nlinarith only [hcube_lo, hpi_hi]
  have hfermi_hi : (3 / (4 * π)) * (9 * π / 4) ^ ((1 : ℝ) / 3) < (0.4583 : ℝ) := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * π)]
    nlinarith only [hcube_hi, hpi_lo]
  have hmad_lo : (2.9580 : ℝ) < (1.79175 : ℝ) * (6 : ℝ) ^ ((2 : ℝ) / 3) / 2 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    nlinarith only [h6_lo]
  have hmad_hi : (1.79175 : ℝ) * (6 : ℝ) ^ ((2 : ℝ) / 3) / 2 < (2.9582 : ℝ) := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
    nlinarith only [h6_hi]
  unfold oMetalEx
  constructor
  · linarith only [hfermi_lo, hmad_lo]
  · linarith only [hfermi_hi, hmad_hi]

/-- For every `r_s > 0` the sum-of-squares certificate forces the hexavalent metal energy
above `-2.2065 Ha`, and the cohesion against the `433.106 eV` ionization wall is strictly
below `-72.87 eV/atom`. -/
theorem oxygen_hexavalent_metal_globally_unbound {rs : ℝ} (hrs : 0 < rs) :
    let I6 : ℝ := 433.106
    (-2.2065 : ℝ) < oMetalEnergy rs ∧
      (-I6) - 6 * oMetalEnergy rs * oHa16 < -72.87 := by
  dsimp only
  obtain ⟨_, _, hkin_lo, _, _, _⟩ := nMetal_coeff_brackets
  obtain ⟨_, hex_hi⟩ := oMetalEx_bounds
  have hcore_lo : (0.3117 : ℝ) < (3 / 2 : ℝ) * (0.4559 : ℝ) ^ 2 := by norm_num
  have hcorr : 0.44 / (rs + 7.8) < 0.44 / 7.8 := by
    have hpos : 0 < rs + 7.8 := by linarith
    have hden : (7.8 : ℝ) < rs + 7.8 := by linarith
    exact div_lt_div_of_pos_left (by norm_num) (by norm_num) hden
  have hpoly : (-2.15 : ℝ) <
      nMetalKinCoeff / rs ^ 2 - oMetalEx / rs + (3 / 2 : ℝ) * (0.4559 : ℝ) ^ 2 / rs ^ 3 := by
    have heq : nMetalKinCoeff / rs ^ 2 - oMetalEx / rs + (3 / 2 : ℝ) * (0.4559 : ℝ) ^ 2 / rs ^ 3 =
        (nMetalKinCoeff * rs - oMetalEx * rs ^ 2 + (3 / 2 : ℝ) * (0.4559 : ℝ) ^ 2) / rs ^ 3 := by
      field_simp [hrs.ne']
    rw [heq, lt_div_iff₀ (pow_pos hrs 3)]
    have hsos : (0 : ℝ) < 2.15 * rs * (rs - 0.92) ^ 2 + 0.535 * (rs - 0.72) ^ 2 +
        0.05554 * rs + 0.034356 := by
      have h1 : 0 ≤ 2.15 * rs * (rs - 0.92) ^ 2 := by positivity
      have h2 : 0 ≤ 0.535 * (rs - 0.72) ^ 2 := by positivity
      have h3 : 0 < 0.05554 * rs + 0.034356 := by positivity
      linarith
    have hid : 2.15 * rs ^ 3 - 3.421 * rs ^ 2 + 1.1049 * rs + 0.3117 =
        2.15 * rs * (rs - 0.92) ^ 2 + 0.535 * (rs - 0.72) ^ 2 +
          0.05554 * rs + 0.034356 := oxygen_hexavalent_sum_of_squares rs
    have hmono : 1.1049 * rs - 3.421 * rs ^ 2 + 0.3117 <
        nMetalKinCoeff * rs - oMetalEx * rs ^ 2 + (3 / 2 : ℝ) * (0.4559 : ℝ) ^ 2 := by
      nlinarith only [hrs, hkin_lo, hex_hi, hcore_lo]
    linarith only [hsos, hid, hmono]
  have hE : (-2.15 - 0.44 / 7.8 : ℝ) < oMetalEnergy rs := by
    unfold oMetalEnergy
    linarith only [hpoly, hcorr]
  have hfloor : (-2.2065 : ℝ) < -2.15 - 0.44 / 7.8 := by norm_num
  obtain ⟨_, hHa_hi⟩ := oHa16_bounds
  refine ⟨lt_trans hfloor hE, ?_⟩
  have hwall : (-433.106 : ℝ) - 6 * (-2.15 - 0.44 / 7.8) * oHa16 < -72.87 := by
    nlinarith only [hHa_hi]
  nlinarith only [hE, hHa_hi, hwall]

/-- Number densities and mass densities of `α-O₂` (`V = 69.44 Å³`, four atoms) and
`ε-O₈` (`V = 138.26 Å³`, sixteen atoms), from the abundance-weighted atomic mass. -/
theorem oxygen_solid_densities :
    let m_nat : ℝ :=
      (0.99757 * 15.99491461957 + 0.00038 * 16.99913175650 + 0.00205 * 17.99915961286) * oUAmu
    let nα : ℝ := 4 / (69.44e-30)
    let nε : ℝ := 16 / (138.26e-30)
    let ρα : ℝ := nα * m_nat
    let ρε : ℝ := nε * m_nat
    5.760e28 < nα ∧ nα < 5.761e28 ∧
      1530.39 < ρα ∧ ρα < 1530.40 ∧
      1.1572e29 < nε ∧ nε < 1.1573e29 ∧
      3074.50 < ρε ∧ ρε < 3074.53 ∧
      (2 : ℝ) < ρε / ρα ∧ ρε / ρα < 2.01 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Seventeen-level energy hierarchy, from the `¹⁶O₂` rotational quantum up to `I₈`. -/
theorem oxygen_seventeen_level_energy_hierarchy :
    (0.357e-3 : ℝ) < 2.05e-3 ∧ (2.05e-3 : ℝ) < 3.77e-3 ∧ (3.77e-3 : ℝ) < 4.68e-3 ∧
      (4.68e-3 : ℝ) < 7.77e-3 ∧ (7.77e-3 : ℝ) < 86e-3 ∧ (86e-3 : ℝ) < 196e-3 ∧
      (196e-3 : ℝ) < 1.46 ∧ (1.46 : ℝ) < 5.12 ∧ (5.12 : ℝ) < 13.62 ∧
      (13.62 : ℝ) < 35.12 ∧ (35.12 : ℝ) < 54.94 ∧ (54.94 : ℝ) < 77.41 ∧
      (77.41 : ℝ) < 113.90 ∧ (113.90 : ℝ) < 138.12 ∧ (138.12 : ℝ) < 739.33 ∧
      (739.33 : ℝ) < 871.41 := by
  norm_num

/-- Even-electron oxygen preserves nuclear exchange parity: `(-1)^(A + 8) = (-1)^A`.
`¹⁶O` and `¹⁸O` are composite bosons; `¹⁷O` is a composite fermion. Singly ionized
`¹⁶O⁺` and `¹⁶O⁻` are composite fermions. -/
theorem oxygen_composite_quantum_statistics :
    ((-1 : ℤ) ^ (16 + 8) = 1) ∧
      ((-1 : ℤ) ^ (18 + 8) = 1) ∧
      ((-1 : ℤ) ^ (17 + 8) = -1) ∧
      ((-1 : ℤ) ^ (16 + 7) = -1) ∧
      ((-1 : ℤ) ^ (16 + 9) = -1) ∧
      (∀ A : ℕ, (-1 : ℤ) ^ (A + 8) = (-1 : ℤ) ^ A) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun A => ?_⟩
  rw [pow_add]
  norm_num

/-- Length hierarchy from the electromagnetic barrier up to the `ε-O₈` `c` axis. -/
theorem oxygen_length_hierarchy :
    (7.535e-37 : ℝ) < 1.381e-36 ∧
      (1.381e-36 : ℝ) < 5e-16 ∧
      (5e-16 : ℝ) < 2.95e-14 ∧
      (2.95e-14 : ℝ) < 6.615e-12 ∧
      (6.615e-12 : ℝ) < 1.206e-11 ∧
      (1.206e-11 : ℝ) < 6.604e-11 ∧
      (6.604e-11 : ℝ) < 7.272e-11 ∧
      (7.272e-11 : ℝ) < 8.62e-11 ∧
      (8.62e-11 : ℝ) < 9.575e-11 ∧
      (9.575e-11 : ℝ) < 1.2075e-10 ∧
      (1.2075e-10 : ℝ) < 1.2717e-10 ∧
      (1.2717e-10 : ℝ) < 3.429e-10 ∧
      (3.429e-10 : ℝ) < 5.403e-10 ∧
      (5.403e-10 : ℝ) < 7.705e-10 := by
  norm_num

/-! ### Additional verified molecular and condensed-matter observables -/

/-- Exact `O₂` harmonic vibrational isotope shifts (`¹⁶O¹⁷O`, `¹⁶O¹⁸O`, `¹⁷O₂`, `¹⁸O₂`)
relative to `¹⁶O₂` (`ω_e = 1580.193 cm⁻¹`) and their zero-point energy shifts (`+1.46` to
`+5.62 meV`), together with the water isotopologue rotational constants (`H₂¹⁸O` and `D₂¹⁶O`)
and exact oxygen-mass invariance of water's `b`-axis moment of inertia (`I_b` depends solely
on `m_H` because the `C₂` symmetry axis passes through the oxygen nucleus). -/
theorem oxygen_isotopologues_vib_and_water :
    let m16 : ℝ := 15.99491461957
    let m17 : ℝ := 16.99913175650
    let m18 : ℝ := 17.99915961286
    let mH : ℝ := 1.007825032 * oUAmu
    let mD : ℝ := 2.014101778 * oUAmu
    let mO16 : ℝ := m16 * oUAmu
    let mO18 : ℝ := m18 * oUAmu
    let we16 : ℝ := 1580.193
    let we_1617 : ℝ := we16 * Real.sqrt ((m16 / 2) / (m16 * m17 / (m16 + m17)))
    let we_1618 : ℝ := we16 * Real.sqrt ((m16 / 2) / (m16 * m18 / (m16 + m18)))
    let we_1717 : ℝ := we16 * Real.sqrt (m16 / m17)
    let we_1818 : ℝ := we16 * Real.sqrt (m16 / m18)
    let cosW : ℝ := 0.612355272
    let rot (I : ℝ) : ℝ := oHbar / (4 * π * oC * I) / 100
    let Ia_18 : ℝ := (2 * mH * mO18 / (mO18 + 2 * mH)) * (0.9575e-10) ^ 2 * cosW ^ 2
    let Ib_18 : ℝ := 2 * mH * (0.9575e-10) ^ 2 * (1 - cosW ^ 2)
    let Ic_18 : ℝ := Ia_18 + Ib_18
    let Ia_D : ℝ := (2 * mD * mO16 / (mO16 + 2 * mD)) * (0.9575e-10) ^ 2 * cosW ^ 2
    let Ib_D : ℝ := 2 * mD * (0.9575e-10) ^ 2 * (1 - cosW ^ 2)
    let Ic_D : ℝ := Ia_D + Ib_D
    1556.6 < we_1617 ∧ we_1617 < 1556.8 ∧
      1535.5 < we_1618 ∧ we_1618 < 1535.7 ∧
      1532.7 < we_1717 ∧ we_1717 < 1532.9 ∧
      1489.5 < we_1818 ∧ we_1818 < 1489.7 ∧
      2.76e-3 < (1 / 2 : ℝ) * (we16 - we_1618) * oCmToEv ∧
        (1 / 2 : ℝ) * (we16 - we_1618) * oCmToEv < 2.78e-3 ∧
      5.60e-3 < (1 / 2 : ℝ) * (we16 - we_1818) * oCmToEv ∧
        (1 / 2 : ℝ) * (we16 - we_1818) * oCmToEv < 5.63e-3 ∧
      27.04 < rot Ia_18 ∧ rot Ia_18 < 27.06 ∧
      14.59 < rot Ib_18 ∧ rot Ib_18 < 14.60 ∧
      9.47 < rot Ic_18 ∧ rot Ic_18 < 9.49 ∧
      15.23 < rot Ia_D ∧ rot Ia_D < 15.25 ∧
      7.30 < rot Ib_D ∧ rot Ib_D < 7.31 ∧
      4.93 < rot Ic_D ∧ rot Ic_D < 4.95 := by
  dsimp only
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have hs1617_lo : (0.98511 : ℝ) < Real.sqrt ((15.99491461957 / 2) / (15.99491461957 * 16.99913175650 / (15.99491461957 + 16.99913175650))) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs1617_hi : Real.sqrt ((15.99491461957 / 2) / (15.99491461957 * 16.99913175650 / (15.99491461957 + 16.99913175650))) < (0.98513 : ℝ) :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hs1618_lo : (0.97175 : ℝ) < Real.sqrt ((15.99491461957 / 2) / (15.99491461957 * 17.99915961286 / (15.99491461957 + 17.99915961286))) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs1618_hi : Real.sqrt ((15.99491461957 / 2) / (15.99491461957 * 17.99915961286 / (15.99491461957 + 17.99915961286))) < (0.97177 : ℝ) :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hs17_lo : (0.97000 : ℝ) < Real.sqrt (15.99491461957 / 16.99913175650) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs17_hi : Real.sqrt (15.99491461957 / 16.99913175650) < (0.97003 : ℝ) :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hs18_lo : (0.94267 : ℝ) < Real.sqrt (15.99491461957 / 17.99915961286) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs18_hi : Real.sqrt (15.99491461957 / 17.99915961286) < (0.94270 : ℝ) :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hcm_lo : (1.2398e-4 : ℝ) < oCmToEv := by norm_num
  have hcm_hi : oCmToEv < (1.2399e-4 : ℝ) := by norm_num
  have hd_Ia18 : (0 : ℝ) < 4 * π * oC * ((2 * (1.007825032 * oUAmu) * (17.99915961286 * oUAmu) /
      (17.99915961286 * oUAmu + 2 * (1.007825032 * oUAmu))) * (0.9575e-10) ^ 2 * (0.612355272 : ℝ) ^ 2) := by positivity
  have hd_Ib18 : (0 : ℝ) < 4 * π * oC * (2 * (1.007825032 * oUAmu) * (0.9575e-10) ^ 2 * (1 - (0.612355272 : ℝ) ^ 2)) := by positivity
  have hd_Ic18 : (0 : ℝ) < 4 * π * oC * ((2 * (1.007825032 * oUAmu) * (17.99915961286 * oUAmu) /
      (17.99915961286 * oUAmu + 2 * (1.007825032 * oUAmu))) * (0.9575e-10) ^ 2 * (0.612355272 : ℝ) ^ 2 +
      2 * (1.007825032 * oUAmu) * (0.9575e-10) ^ 2 * (1 - (0.612355272 : ℝ) ^ 2)) := by positivity
  have hd_IaD : (0 : ℝ) < 4 * π * oC * ((2 * (2.014101778 * oUAmu) * (15.99491461957 * oUAmu) /
      (15.99491461957 * oUAmu + 2 * (2.014101778 * oUAmu))) * (0.9575e-10) ^ 2 * (0.612355272 : ℝ) ^ 2) := by positivity
  have hd_IbD : (0 : ℝ) < 4 * π * oC * (2 * (2.014101778 * oUAmu) * (0.9575e-10) ^ 2 * (1 - (0.612355272 : ℝ) ^ 2)) := by positivity
  have hd_IcD : (0 : ℝ) < 4 * π * oC * ((2 * (2.014101778 * oUAmu) * (15.99491461957 * oUAmu) /
      (15.99491461957 * oUAmu + 2 * (2.014101778 * oUAmu))) * (0.9575e-10) ^ 2 * (0.612355272 : ℝ) ^ 2 +
      2 * (2.014101778 * oUAmu) * (0.9575e-10) ^ 2 * (1 - (0.612355272 : ℝ) ^ 2)) := by positivity
  refine ⟨by nlinarith only [hs1617_lo], by nlinarith only [hs1617_hi],
    by nlinarith only [hs1618_lo], by nlinarith only [hs1618_hi],
    by nlinarith only [hs17_lo], by nlinarith only [hs17_hi],
    by nlinarith only [hs18_lo], by nlinarith only [hs18_hi],
    by nlinarith only [hs1618_hi, hcm_lo], by nlinarith only [hs1618_lo, hcm_hi],
    by nlinarith only [hs18_hi, hcm_lo], by nlinarith only [hs18_lo, hcm_hi],
    by rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd_Ia18]; nlinarith only [hpi_hi],
    by rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd_Ia18]; nlinarith only [hpi_lo],
    by rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd_Ib18]; nlinarith only [hpi_hi],
    by rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd_Ib18]; nlinarith only [hpi_lo],
    by rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd_Ic18]; nlinarith only [hpi_hi],
    by rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd_Ic18]; nlinarith only [hpi_lo],
    by rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd_IaD]; nlinarith only [hpi_hi],
    by rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd_IaD]; nlinarith only [hpi_lo],
    by rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd_IbD]; nlinarith only [hpi_hi],
    by rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd_IbD]; nlinarith only [hpi_lo],
    by rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd_IcD]; nlinarith only [hpi_hi],
    by rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd_IcD]; nlinarith only [hpi_lo]⟩

/-- Carbon–oxygen benchmark rotors (`¹²C¹⁶O`, `¹²C¹⁸O`, and linear `¹²C¹⁶O₂`) and complementary
bosonic nuclear-spin selection rule: because `¹²C¹⁶O₂` has a symmetric `X ¹Σ_g⁺` electronic
ground state and spin-0 bosonic `¹⁶O` end nuclei, exchange requires `(+1)·(-1)^J = +1`,
allowing strictly even `J = 0, 2, 4, …`—the exact mirror of `¹⁶O₂` (`X ³Σ_g⁻`, odd `N` only). -/
theorem oxygen_carbon_oxides_rotors_and_selection :
    let m12C : ℝ := 12 * oUAmu
    let m16 : ℝ := 15.99491461957 * oUAmu
    let m18 : ℝ := 17.99915961286 * oUAmu
    let I_CO16 : ℝ := (m12C * m16 / (m12C + m16)) * (1.128323e-10) ^ 2
    let I_CO18 : ℝ := (m12C * m18 / (m12C + m18)) * (1.128323e-10) ^ 2
    let I_CO2 : ℝ := 2 * m16 * (1.1600e-10) ^ 2
    let rot (I : ℝ) : ℝ := oHbar / (4 * π * oC * I) / 100
    1.9312 < rot I_CO16 ∧ rot I_CO16 < 1.9314 ∧
      1.8390 < rot I_CO18 ∧ rot I_CO18 < 1.8392 ∧
      0.3915 < rot I_CO2 ∧ rot I_CO2 < 0.3917 ∧
      (∀ J : ℕ, Even J → (1 : ℤ) * (-1 : ℤ) ^ J = 1) ∧
      (∀ J : ℕ, Odd J → (1 : ℤ) * (-1 : ℤ) ^ J = -1) := by
  dsimp only
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have hd1 : (0 : ℝ) < 4 * π * oC * ((12 * oUAmu * (15.99491461957 * oUAmu) /
      (12 * oUAmu + 15.99491461957 * oUAmu)) * (1.128323e-10) ^ 2) := by positivity
  have hd2 : (0 : ℝ) < 4 * π * oC * ((12 * oUAmu * (17.99915961286 * oUAmu) /
      (12 * oUAmu + 17.99915961286 * oUAmu)) * (1.128323e-10) ^ 2) := by positivity
  have hd3 : (0 : ℝ) < 4 * π * oC * (2 * (15.99491461957 * oUAmu) * (1.1600e-10) ^ 2) := by positivity
  refine ⟨by rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd1]; nlinarith only [hpi_hi],
    by rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd1]; nlinarith only [hpi_lo],
    by rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd2]; nlinarith only [hpi_hi],
    by rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd2]; nlinarith only [hpi_lo],
    by rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd3]; nlinarith only [hpi_hi],
    by rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd3]; nlinarith only [hpi_lo],
    ?_, ?_⟩
  · intro J hJ; obtain ⟨k, hk⟩ := hJ; rw [hk, ← two_mul, pow_mul]; norm_num
  · intro J hJ; obtain ⟨k, hk⟩ := hJ; rw [hk, pow_add, pow_mul]; norm_num

/-- Optimal `z = 6` metal energy at `r_s* = 0.9375 a₀` (`E_metal ∈ (-2.0595, -2.0585) Ha`,
`E_coh* ∈ (-97.05, -96.85) eV/atom`) and molar volumes of `α-O₂` (`20.91 cm³/mol`) and
`ε-O₈` (`10.41 cm³/mol O₂`). -/
theorem oxygen_metal_optimum_and_molar_volumes :
    (-2.0595 : ℝ) < oMetalEnergy 0.9375 ∧ oMetalEnergy 0.9375 < -2.0585 ∧
      (-97.05 : ℝ) < (-433.106 : ℝ) - 6 * oMetalEnergy 0.9375 * oHa16 ∧
      (-433.106 : ℝ) - 6 * oMetalEnergy 0.9375 * oHa16 < -96.85 ∧
      20.90 < 69.44e-24 * oNA / 2 ∧ 69.44e-24 * oNA / 2 < 20.92 ∧
      10.40 < 138.26e-24 * oNA / 8 ∧ 138.26e-24 * oNA / 8 < 10.42 := by
  obtain ⟨_, _, hkin_lo, hkin_hi, _, _⟩ := nMetal_coeff_brackets
  obtain ⟨hex_lo, hex_hi⟩ := oMetalEx_bounds
  obtain ⟨hHa_lo, hHa_hi⟩ := oHa16_bounds
  have hE_eq : oMetalEnergy 0.9375 =
      (256 / 225 : ℝ) * nMetalKinCoeff - (16 / 15 : ℝ) * oMetalEx +
      ((3 / 2 : ℝ) * (0.4559 : ℝ) ^ 2 / (0.9375 : ℝ) ^ 3 - 0.44 / (0.9375 + 7.8)) := by
    unfold oMetalEnergy; ring
  have hc_lo : (0.32799 : ℝ) <
      (3 / 2 : ℝ) * (0.4559 : ℝ) ^ 2 / (0.9375 : ℝ) ^ 3 - 0.44 / (0.9375 + 7.8) := by norm_num
  have hc_hi :
      (3 / 2 : ℝ) * (0.4559 : ℝ) ^ 2 / (0.9375 : ℝ) ^ 3 - 0.44 / (0.9375 + 7.8) < (0.32802 : ℝ) := by norm_num
  have hE_lo : (-2.0595 : ℝ) < oMetalEnergy 0.9375 := by
    rw [hE_eq]; linarith only [hkin_lo, hex_hi, hc_lo]
  have hE_hi : oMetalEnergy 0.9375 < (-2.0585 : ℝ) := by
    rw [hE_eq]; linarith only [hkin_hi, hex_lo, hc_hi]
  refine ⟨hE_lo, hE_hi,
    by nlinarith only [hE_hi, hHa_lo], by nlinarith only [hE_lo, hHa_lo, hHa_hi],
    by norm_num, by norm_num, by norm_num, by norm_num⟩

end DoubleSpacetimeTheory
