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
the observed water angle against the lone-pair envelope, the hexavalent sum-of-squares
unbinding, the `α-O₂` and `ε-O₈` densities, and the composite statistics.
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
    (3.410 : ℝ) < oMetalEx ∧ oMetalEx < 3.421 := by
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
  have h6_lo : (3.301 : ℝ) < (6 : ℝ) ^ ((2 : ℝ) / 3) := by
    have h1 : ((3.301 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) < ((6 : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 3) = (2 : ℝ) / 3 by norm_num] at h1
    exact h1
  have h6_hi : (6 : ℝ) ^ ((2 : ℝ) / 3) < (3.302 : ℝ) := by
    have h1 : ((6 : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) < ((3.302 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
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
  have hmad_lo : (2.957 : ℝ) < (1.79175 : ℝ) * (6 : ℝ) ^ ((2 : ℝ) / 3) / 2 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    nlinarith only [h6_lo]
  have hmad_hi : (1.79175 : ℝ) * (6 : ℝ) ^ ((2 : ℝ) / 3) / 2 < (2.959 : ℝ) := by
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

end DoubleSpacetimeTheory
