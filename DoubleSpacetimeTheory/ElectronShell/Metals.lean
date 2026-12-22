import DoubleSpacetimeTheory.ElectronShell.ForceAndGroove
import DoubleSpacetimeTheory.ElectronShell.GrooveExclusion
import DoubleSpacetimeTheory.ElectronShell.AnglesAndCrystals
import DoubleSpacetimeTheory.ElectronShell.VibrationsAndThermal
import DoubleSpacetimeTheory.Quantum.DiracGravity
import DoubleSpacetimeTheory.Quantum.CollapseGravity
import DoubleSpacetimeTheory.Quantum.ArithmeticContextuality
import DoubleSpacetimeTheory.Quantum.WeylChannel

/-!
# Metallic matter in Double Spacetime Theory: formal algebraic and spectral bounds

This module collects the formal algebraic, spectral, and structural results supporting
`papers/dst-metals.tex`:

1. **Ambient-pressure metallic null baseline**: CODATA 2018 brackets for the parameter-free
   Reissner--Nordström charge-spacetime length `ℓ_Q = √(α ℏ G / c³) ∈ (1.3806e-36, 1.3808e-36) m`,
   dimensionless ratio `λ_Q = ℓ_Q / a₀ ∈ (2.609e-26, 2.610e-26)`, and `ℓ_Q / r < 1.381e-26` at
   every metallic interatomic spacing `r ≥ 10⁻¹⁰ m`.
2. **Exact barrier saturation vs. strict Coulomb domination**:
   `0 ≤ V₁(ℓ, r) ≤ 1 / (4 ℓ)` with exact equality `V₁(ℓ, r_n^null) = 1 / (4 ℓ)` at every
   time-reversal barrier, alongside the strict inequality `V₁(ℓ, r) < 1 / r` for all `r > 0`.
3. **Heavy-metal relativistic stability brackets**:
   Herbst--Salpeter domain (`Z α < 2 / π`) and atomic-scale per-electron lower bounds for
   `Au (Z = 79)`, `Hg (Z = 80)`, and `Pb (Z = 82)`; transition above `2 / π` yet strictly
   inside the Dirac--Coulomb domain (`Z α < 1`) for `U (Z = 92)` and `Z = 137`; contrast
   with the `ℓ_Q` groove floor `> 2.05 × 10²⁸ eV` for `Au`.
4. **Empty-core metallic energy calculus and global SOS unbinding certificates**:
   exact first and second derivatives of the Ashcroft empty-core energy functional,
   positivity of the bulk modulus at any strictly convex equilibrium, and exact algebraic
   sum-of-squares certificates used for `Si (z = 4)` and `P (z = 5)` ambient unbinding.
5. **Exact mesoscopic arithmetic contextuality benchmark (`M₆`)**:
   exact algebraic reduction `2 √(1 + s(2) s(3)) = 2 (1 + √2) / √3` for
   `s(t) = 2 √(t - 1) / t`, strict numerical bracket `2.78769 < M₆ < 2.78770`, and
   strictly positive discrete Wigner negativity lower bound `(M - 2) / 4 > 0`.
6. **Metallic nanoresonator heating-power floor and Compton-rate mass cancellation**:
   `D_p / (2 m) ≥ m g² / (2 Γ_tot)` for any collapse-induced weight `F = m g`, reducing
   under DST's Compton step rate `Γ(m) = λ m c² / ℏ` to the mass-independent floor
   `ℏ g² / (2 λ c²)`.
-/

open Real

namespace DoubleSpacetimeTheory

/-! ### 1. Ambient-pressure metallic null baseline (`ℓ_Q`) -/

/-- CODATA 2018 gravitational constant `G` (m³ kg⁻¹ s⁻²). -/
noncomputable abbrev gNewton : ℝ := 6.67430e-11

/-- Parameter-free DST Reissner--Nordström charge-spacetime length `ℓ_Q = √(α ℏ G / c³)`. -/
noncomputable def ellQ : ℝ :=
  sqrt (alpha * (hbar * gNewton / cLight ^ 3))

/-- Exact CODATA 2018 brackets for `ℓ_Q`, `λ_Q = ℓ_Q / a₀`, and the dimensionless
charge-channel ratio `ℓ_Q / r` at any metallic interatomic spacing `r ≥ 10⁻¹⁰ m`. -/
theorem metal_null_baseline_ellQ_and_spacing :
    (1.38067e-36 : ℝ) < ellQ ∧ ellQ < 1.38069e-36 ∧
    2.609e-26 < ellQ / a0 ∧ ellQ / a0 < 2.610e-26 ∧
    (∀ r : ℝ, 1e-10 ≤ r → 0 < ellQ / r ∧ ellQ / r < 1.381e-26) := by
  have hlo : (1.38067e-36 : ℝ) < ellQ := by
    unfold ellQ
    rw [lt_sqrt (by norm_num)]
    norm_num [alpha, hbar, gNewton, cLight]
  have hhi : ellQ < (1.38069e-36 : ℝ) := by
    unfold ellQ
    rw [sqrt_lt' (by norm_num)]
    norm_num [alpha, hbar, gNewton, cLight]
  have ha0_pos : (0 : ℝ) < a0 := by norm_num [a0, hbar, me, cLight, alpha]
  have ha0_lo : (5.2917e-11 : ℝ) < a0 := by norm_num [a0, hbar, me, cLight, alpha]
  have ha0_hi : a0 < (5.2918e-11 : ℝ) := by norm_num [a0, hbar, me, cLight, alpha]
  have hlam_lo : (2.609e-26 : ℝ) < ellQ / a0 := by
    rw [lt_div_iff₀ ha0_pos]
    nlinarith
  have hlam_hi : ellQ / a0 < (2.610e-26 : ℝ) := by
    rw [div_lt_iff₀ ha0_pos]
    nlinarith
  refine ⟨hlo, hhi, hlam_lo, hlam_hi, ?_⟩
  intro r hr
  have hr_pos : 0 < r := by linarith
  have hell_pos : 0 < ellQ := by linarith
  refine ⟨div_pos hell_pos hr_pos, ?_⟩
  rw [div_lt_iff₀ hr_pos]
  nlinarith

/-! ### 2. Exact barrier saturation versus strict Coulomb domination -/

/-- The signed unit kernel `V₁(ℓ, r) = (1 - cos⁴(β(ℓ, r))) / (4 ℓ)` satisfies
`0 ≤ V₁(ℓ, r) ≤ 1 / (4 ℓ)` and `V₁(ℓ, r) < 1 / r` for every `r > 0`, while attaining
exact equality `V₁(ℓ, r_n^null) = 1 / (4 ℓ)` at every time-reversal barrier `r_n^null`. -/
theorem signed_unit_kernel_exact_barrier_equality {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∀ r > 0,
      let V1 := (1 - cos (channelBeta ℓ r) ^ 4) / (4 * ℓ)
      0 ≤ V1 ∧ V1 ≤ 1 / (4 * ℓ) ∧ V1 < 1 / r) ∧
    (∀ n : ℕ,
      (1 - cos (channelBeta ℓ (channelNullRadius ℓ n)) ^ 4) / (4 * ℓ) = 1 / (4 * ℓ)) := by
  refine ⟨fun r hr => signed_unit_kernel_le_coulomb_and_groove hℓ hr, ?_⟩
  intro n
  have hβ : channelBeta ℓ (channelNullRadius ℓ n) = ((n : ℝ) + 1 / 2) * π :=
    channelBeta_at_nullRadius hℓ n
  have hcos : cos (channelBeta ℓ (channelNullRadius ℓ n)) = 0 := by
    rw [hβ, show ((n : ℝ) + 1 / 2) * π = (n : ℝ) * π + π / 2 by ring,
      cos_add_pi_div_two, sin_nat_mul_pi, neg_zero]
  rw [hcos]
  norm_num

/-! ### 3. Heavy-metal relativistic stability brackets (`Au`, `Hg`, `Pb`, `U`) -/

/-- Relativistic spectral stability brackets for heavy metals (`Au`, `Hg`, `Pb`, `U`):
- `Au (Z = 79)`, `Hg (Z = 80)`, and `Pb (Z = 82)` lie strictly inside the Herbst--Salpeter
  domain `Z α < 2 / π`, with `ℓ_E`-independent per-electron binding lower bounds strictly
  smaller in magnitude than `295 keV`, `308 keV`, and `337 keV`, respectively.
- `U (Z = 92)` lies above the Herbst--Salpeter threshold `2 / π` yet strictly inside the
  Dirac--Coulomb domain `Z α < 1`, with Dirac `1s_{1/2}` energy strictly above `378 keV`
  (and above `417 keV` for `Au`).
- By contrast, the classical `ℓ_Q` groove depth for `Au` exceeds `2.05 × 10²⁸ eV`. -/
theorem heavy_metal_herbst_and_dirac_stability :
    let α : ℝ := alpha
    let mc2_eV : ℝ := me * cLight ^ 2 / eCharge
    let VgrooveAu_eV : ℝ := (79 * α / 4) * (hbar * cLight / 1.3808e-36) / eCharge
    (79 : ℝ) * α < 2 / π ∧
    (80 : ℝ) * α < 2 / π ∧
    (82 : ℝ) * α < 2 / π ∧
    2 / π < (92 : ℝ) * α ∧
    (92 : ℝ) * α < 1 ∧
    mc2_eV * (1 - sqrt (1 - (π * 79 * α / 2) ^ 2)) < 295000 ∧
    mc2_eV * (1 - sqrt (1 - (π * 80 * α / 2) ^ 2)) < 308000 ∧
    mc2_eV * (1 - sqrt (1 - (π * 82 * α / 2) ^ 2)) < 337000 ∧
    417000 < mc2_eV * sqrt (1 - (79 * α) ^ 2) ∧
    378000 < mc2_eV * sqrt (1 - (92 * α) ^ 2) ∧
    2.05e28 < VgrooveAu_eV := by
  have hpi_lo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := Real.pi_lt_d6
  have hmc_lo : (510998 : ℝ) < me * cLight ^ 2 / eCharge := by
    norm_num [me, cLight, eCharge]
  have hmc_hi : me * cLight ^ 2 / eCharge < (511000 : ℝ) := by
    norm_num [me, cLight, eCharge]
  dsimp only
  have h79 : (79 : ℝ) * alpha < 2 / π := by
    rw [lt_div_iff₀ pi_pos]; dsimp only [alpha]; nlinarith
  have h80 : (80 : ℝ) * alpha < 2 / π := by
    rw [lt_div_iff₀ pi_pos]; dsimp only [alpha]; nlinarith
  have h82 : (82 : ℝ) * alpha < 2 / π := by
    rw [lt_div_iff₀ pi_pos]; dsimp only [alpha]; nlinarith
  have h92_gt : 2 / π < (92 : ℝ) * alpha := by
    rw [div_lt_iff₀ pi_pos]; dsimp only [alpha]; nlinarith
  have h92_lt : (92 : ℝ) * alpha < 1 := by norm_num [alpha]
  have hAu_hs : (me * cLight ^ 2 / eCharge) *
      (1 - sqrt (1 - (π * 79 * alpha / 2) ^ 2)) < 295000 := by
    have hx_hi : π * 79 * alpha / 2 < 0.90555 := by dsimp only [alpha]; nlinarith
    have hx_nn : 0 ≤ π * 79 * alpha / 2 := by positivity
    have hsq : (1 - 295000 / 511000 : ℝ) ^ 2 < 1 - (π * 79 * alpha / 2) ^ 2 := by
      dsimp only [alpha]; nlinarith
    have hsqrt : 1 - 295000 / 511000 < sqrt (1 - (π * 79 * alpha / 2) ^ 2) := by
      rw [lt_sqrt (by norm_num)]; exact hsq
    nlinarith
  have hHg_hs : (me * cLight ^ 2 / eCharge) *
      (1 - sqrt (1 - (π * 80 * alpha / 2) ^ 2)) < 308000 := by
    have hx_hi : π * 80 * alpha / 2 < 0.91702 := by dsimp only [alpha]; nlinarith
    have hx_nn : 0 ≤ π * 80 * alpha / 2 := by positivity
    have hsq : (1 - 308000 / 511000 : ℝ) ^ 2 < 1 - (π * 80 * alpha / 2) ^ 2 := by
      dsimp only [alpha]; nlinarith
    have hsqrt : 1 - 308000 / 511000 < sqrt (1 - (π * 80 * alpha / 2) ^ 2) := by
      rw [lt_sqrt (by norm_num)]; exact hsq
    nlinarith
  have hPb_hs : (me * cLight ^ 2 / eCharge) *
      (1 - sqrt (1 - (π * 82 * alpha / 2) ^ 2)) < 337000 := by
    have hx_hi : π * 82 * alpha / 2 < 0.93994 := by dsimp only [alpha]; nlinarith
    have hx_nn : 0 ≤ π * 82 * alpha / 2 := by positivity
    have hsq : (1 - 337000 / 511000 : ℝ) ^ 2 < 1 - (π * 82 * alpha / 2) ^ 2 := by
      dsimp only [alpha]; nlinarith
    have hsqrt : 1 - 337000 / 511000 < sqrt (1 - (π * 82 * alpha / 2) ^ 2) := by
      rw [lt_sqrt (by norm_num)]; exact hsq
    nlinarith
  have hAu_dc : (417000 : ℝ) <
      (me * cLight ^ 2 / eCharge) * sqrt (1 - (79 * alpha) ^ 2) := by
    have hsqrt : (417000 / 510998 : ℝ) < sqrt (1 - (79 * alpha) ^ 2) := by
      rw [lt_sqrt (by norm_num)]
      norm_num [alpha]
    nlinarith
  have hU_dc : (378000 : ℝ) <
      (me * cLight ^ 2 / eCharge) * sqrt (1 - (92 * alpha) ^ 2) := by
    have hsqrt : (378000 / 510998 : ℝ) < sqrt (1 - (92 * alpha) ^ 2) := by
      rw [lt_sqrt (by norm_num)]
      norm_num [alpha]
    nlinarith
  have hVg : (2.05e28 : ℝ) <
      (79 * alpha / 4) * (hbar * cLight / 1.3808e-36) / eCharge := by
    norm_num [alpha, hbar, cLight, eCharge]
  exact ⟨h79, h80, h82, h92_gt, h92_lt, hAu_hs, hHg_hs, hPb_hs, hAu_dc, hU_dc, hVg⟩

/-! ### 4. Ashcroft empty-core metallic energy calculus and global SOS unbinding -/

/-- Wigner--Seitz / Ashcroft empty-core energy per valence electron (Hartree atomic units):
`e_ec(r_s) = A / r_s² - B / r_s + C / r_s³ - D / (r_s + s₀)`. -/
noncomputable def emptyCoreEnergy (A B C D s0 rs : ℝ) : ℝ :=
  A / rs ^ 2 - B / rs + C / rs ^ 3 - D / (rs + s0)

/-- First derivative `e_ec'(r_s)`. -/
noncomputable def emptyCoreEnergyDeriv (A B C D s0 rs : ℝ) : ℝ :=
  -(2 * A) / rs ^ 3 + B / rs ^ 2 - 3 * C / rs ^ 4 + D / (rs + s0) ^ 2

/-- Second derivative `e_ec''(r_s)`. -/
noncomputable def emptyCoreEnergySecond (A B C D s0 rs : ℝ) : ℝ :=
  6 * A / rs ^ 4 - 2 * B / rs ^ 3 + 12 * C / rs ^ 5 - 2 * D / (rs + s0) ^ 3

/-- Exact first and second derivatives of the empty-core metallic energy functional for every
`r_s > 0` (`s₀ > 0`), together with positivity of the dimensionless bulk modulus
`e_ec''(r_s) / (12 π r_s)` at any strictly convex equilibrium. -/
theorem empty_core_derivatives_and_bulk_modulus {A B C D s0 rs : ℝ}
    (hs0 : 0 < s0) (hrs : 0 < rs) :
    HasDerivAt (emptyCoreEnergy A B C D s0) (emptyCoreEnergyDeriv A B C D s0 rs) rs ∧
    HasDerivAt (emptyCoreEnergyDeriv A B C D s0) (emptyCoreEnergySecond A B C D s0 rs) rs ∧
    (0 < emptyCoreEnergySecond A B C D s0 rs →
      0 < emptyCoreEnergySecond A B C D s0 rs / (12 * π * rs)) := by
  have hrs_ne : rs ≠ 0 := hrs.ne'
  have hsum_pos : 0 < rs + s0 := by linarith
  have hsum_ne : rs + s0 ≠ 0 := hsum_pos.ne'
  have hd_id : HasDerivAt (fun x : ℝ => x) 1 rs := hasDerivAt_id rs
  have hd_sum : HasDerivAt (fun x : ℝ => x + s0) 1 rs := hd_id.add_const s0
  refine ⟨?_, ?_, ?_⟩
  · have h1 := (hasDerivAt_const rs A).div (hd_id.pow 2) (pow_ne_zero 2 hrs_ne)
    have h2 := (hasDerivAt_const rs B).div hd_id hrs_ne
    have h3 := (hasDerivAt_const rs C).div (hd_id.pow 3) (pow_ne_zero 3 hrs_ne)
    have h4 := (hasDerivAt_const rs D).div hd_sum hsum_ne
    convert ((h1.sub h2).add h3).sub h4 using 1
    · funext x; rfl
    · unfold emptyCoreEnergyDeriv
      simp only [Pi.pow_apply]
      field_simp [hrs_ne, hsum_ne]
      ring
  · have h1 := (hasDerivAt_const rs (-(2 * A))).div (hd_id.pow 3) (pow_ne_zero 3 hrs_ne)
    have h2 := (hasDerivAt_const rs B).div (hd_id.pow 2) (pow_ne_zero 2 hrs_ne)
    have h3 := (hasDerivAt_const rs (3 * C)).div (hd_id.pow 4) (pow_ne_zero 4 hrs_ne)
    have h4 := (hasDerivAt_const rs D).div (hd_sum.pow 2) (pow_ne_zero 2 hsum_ne)
    convert ((h1.add h2).sub h3).add h4 using 1
    · funext x; rfl
    · unfold emptyCoreEnergySecond
      simp only [Pi.pow_apply]
      field_simp [hrs_ne, hsum_ne]
      ring
  · intro hsec
    exact div_pos hsec (mul_pos (mul_pos (by norm_num) pi_pos) hrs)

/-- Global sum-of-squares polynomial positivity certificates verifying ambient empty-core
unbinding across all five Period-3 ambient nonmetals (`Si`, `P`, `S`, `Cl`, `Ar`) for every
`r_s > 0`. -/
theorem period3_nonmetals_empty_core_sos_unbinding {rs : ℝ} (hrs : 0 < rs) :
    0 < (0.875 : ℝ) * rs ^ 3 - 2.716 * rs ^ 2 + 1.1049 * rs + 1.7418 ∧
    0 < (1.16 : ℝ) * rs ^ 3 - 3.078 * rs ^ 2 + 1.1049 * rs + 1.4175 ∧
    0 < (1.50 : ℝ) * rs ^ 3 - 3.419 * rs ^ 2 + 1.1049 * rs + 1.1801 ∧
    0 < (1.90 : ℝ) * rs ^ 3 - 3.737 * rs ^ 2 + 1.1049 * rs + 0.9985 ∧
    0 < (2.20 : ℝ) * rs ^ 3 - 4.0417 * rs ^ 2 + 1.1049 * rs + 0.8564 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hid : (0.875 : ℝ) * rs ^ 3 - 2.716 * rs ^ 2 + 1.1049 * rs + 1.7418 =
        0.875 * rs * (rs - 1.85) ^ 2 + 0.5215 * (rs - 1.82) ^ 2 +
        0.0084725 * rs + 0.0143834 := by ring
    rw [hid]
    have h1 : 0 ≤ 0.875 * rs * (rs - 1.85) ^ 2 := by positivity
    have h2 : 0 ≤ 0.5215 * (rs - 1.82) ^ 2 := by positivity
    linarith
  · have hid : (1.16 : ℝ) * rs ^ 3 - 3.078 * rs ^ 2 + 1.1049 * rs + 1.4175 =
        1.16 * rs * (rs - 1.55) ^ 2 + 0.518 * (rs - 1.64) ^ 2 +
        0.01704 * rs + 0.0242872 := by ring
    rw [hid]
    have h1 : 0 ≤ 1.16 * rs * (rs - 1.55) ^ 2 := by positivity
    have h2 : 0 ≤ 0.518 * (rs - 1.64) ^ 2 := by positivity
    linarith
  · have hid : (1.50 : ℝ) * rs ^ 3 - 3.419 * rs ^ 2 + 1.1049 * rs + 1.1801 =
        1.50 * rs * (rs - 1.40) ^ 2 + 0.781 * (rs - 1.21) ^ 2 +
        0.05492 * rs + 0.0366379 := by ring
    rw [hid]
    have h1 : 0 ≤ 1.50 * rs * (rs - 1.40) ^ 2 := by positivity
    have h2 : 0 ≤ 0.781 * (rs - 1.21) ^ 2 := by positivity
    linarith
  · have hid : (1.90 : ℝ) * rs ^ 3 - 3.737 * rs ^ 2 + 1.1049 * rs + 0.9985 =
        1.90 * rs * (rs - 1.20) ^ 2 + 0.823 * (rs - 1.01) ^ 2 +
        0.03136 * rs + 0.1589577 := by ring
    rw [hid]
    have h1 : 0 ≤ 1.90 * rs * (rs - 1.20) ^ 2 := by positivity
    have h2 : 0 ≤ 0.823 * (rs - 1.01) ^ 2 := by positivity
    linarith
  · have hid : (2.20 : ℝ) * rs ^ 3 - 4.0417 * rs ^ 2 + 1.1049 * rs + 0.8564 =
        2.20 * rs * (rs - 1.12) ^ 2 + 0.8863 * (rs - 0.95) ^ 2 +
        0.02919 * rs + 0.05651425 := by ring
    rw [hid]
    have h1 : 0 ≤ 2.20 * rs * (rs - 1.12) ^ 2 := by positivity
    have h2 : 0 ≤ 0.8863 * (rs - 0.95) ^ 2 := by positivity
    linarith

/-! ### 5. Mesoscopic arithmetic contextuality benchmark (`M₆`) -/

/-- Prime incompatibility factor `s(t) = 2 √(t - 1) / t` governing the divisibility CHSH
maximum `M_N = 2 √(1 + s(p) s(q))` for composite ring sizes `N`. -/
noncomputable def incompatFactor (t : ℝ) : ℝ :=
  2 * sqrt (t - 1) / t

/-- Exact algebraic closed form and tight numerical bracket for the `N = 6 = 2 × 3`
mesoscopic metallic-ring CHSH maximum:
- `s(2) = 1` and `s(3) = 2 √2 / 3`.
- `M₆ = 2 √(1 + s(2) s(3)) = 2 (1 + √2) / √3`.
- `2.78769 < M₆ < 2.78770`, strictly between the classical bound `2` and the Tsirelson
  bound `2 √2`.
- Whenever an odd composite ring attains `M > 2`, its discrete Wigner negativity floor
  `(M - 2) / 4` is strictly positive. -/
theorem arithmetic_contextuality_M6_exact :
    let M6 : ℝ := 2 * sqrt (1 + incompatFactor 2 * incompatFactor 3)
    incompatFactor 2 = 1 ∧
    incompatFactor 3 = 2 * sqrt 2 / 3 ∧
    M6 = 2 * (1 + sqrt 2) / sqrt 3 ∧
    (2.78769 : ℝ) < M6 ∧ M6 < 2.78770 ∧
    (2 : ℝ) < M6 ∧ M6 < 2 * sqrt 2 ∧
    (∀ M : ℝ, 2 < M → 0 < (M - 2) / 4) := by
  have hs2 : incompatFactor 2 = 1 := by
    unfold incompatFactor
    norm_num
  have hs3 : incompatFactor 3 = 2 * sqrt 2 / 3 := by
    unfold incompatFactor
    norm_num
  have hsqrt2_pos : (0 : ℝ) < sqrt 2 := sqrt_pos.mpr (by norm_num)
  have hsqrt3_pos : (0 : ℝ) < sqrt 3 := sqrt_pos.mpr (by norm_num)
  have hsq2 : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hsq3 : sqrt 3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hrad : 1 + incompatFactor 2 * incompatFactor 3 = ((1 + sqrt 2) / sqrt 3) ^ 2 := by
    rw [hs2, hs3, div_pow, hsq3]
    have hexp : (1 + sqrt 2) ^ 2 = 3 + 2 * sqrt 2 := by nlinarith [hsq2]
    rw [hexp]
    ring
  have hM6_eq : 2 * sqrt (1 + incompatFactor 2 * incompatFactor 3) =
      2 * (1 + sqrt 2) / sqrt 3 := by
    rw [hrad, sqrt_sq (div_nonneg (by positivity) hsqrt3_pos.le)]
    ring
  have h2_lo : (1.414213 : ℝ) < sqrt 2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h2_hi : sqrt 2 < (1.414214 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have h3_lo : (1.732050 : ℝ) < sqrt 3 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h3_hi : sqrt 3 < (1.732051 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have hM6_lo : (2.78769 : ℝ) < 2 * (1 + sqrt 2) / sqrt 3 := by
    rw [lt_div_iff₀ hsqrt3_pos]; nlinarith
  have hM6_hi : 2 * (1 + sqrt 2) / sqrt 3 < (2.78770 : ℝ) := by
    rw [div_lt_iff₀ hsqrt3_pos]; nlinarith
  have hM6_lt_tsir : 2 * (1 + sqrt 2) / sqrt 3 < 2 * sqrt 2 := by
    rw [div_lt_iff₀ hsqrt3_pos]; nlinarith
  refine ⟨hs2, hs3, hM6_eq, ?_, ?_, ?_, ?_, fun M hM => by linarith⟩
  · rwa [hM6_eq]
  · rwa [hM6_eq]
  · rw [hM6_eq]; linarith
  · rwa [hM6_eq]

/-! ### 6. Metallic nanoresonator heating-power floor and Compton-rate mass cancellation -/

/-- For any metallic nanoresonator or levitated microsphere of mass `m > 0` experiencing a
collapse-induced gravitational force `F_diss = m g` (`g > 0`), the universal CPTP bound
`F_diss² ≤ Γ_tot D_p` enforces the heating-power floor `D_p / (2 m) ≥ m g² / (2 Γ_tot)`.
Under DST's Compton step rate `Γ_tot = λ m c² / ℏ` (`λ > 0`), the mass cancels identically,
yielding the mass-independent heating floor `ℏ g² / (2 λ c²)`. -/
theorem nanoresonator_heating_power_floor_and_compton_rate
    {m g Γ_tot D_p lam c ℏ : ℝ}
    (hm : 0 < m) (hg : 0 < g) (hΓ : 0 < Γ_tot) (hlam : 0 < lam) (hc : 0 < c) (hℏ : 0 < ℏ)
    (hbound : (m * g) ^ 2 ≤ Γ_tot * D_p) :
    m * g ^ 2 / (2 * Γ_tot) ≤ D_p / (2 * m) ∧
    (Γ_tot = lam * m * c ^ 2 / ℏ →
      ℏ * g ^ 2 / (2 * lam * c ^ 2) ≤ D_p / (2 * m)) := by
  have hfloor : m * g ^ 2 / (2 * Γ_tot) ≤ D_p / (2 * m) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ⟨hfloor, ?_⟩
  intro hcompton
  have heq : m * g ^ 2 / (2 * Γ_tot) = ℏ * g ^ 2 / (2 * lam * c ^ 2) := by
    rw [hcompton]
    field_simp [hm.ne', hlam.ne', hc.ne', hℏ.ne']
  linarith [hfloor, heq]

end DoubleSpacetimeTheory
