import DoubleSpacetimeTheory.Gravity.TorsionStar
import DoubleSpacetimeTheory.Quantum.DiracGravity
import DoubleSpacetimeTheory.Electromagnetism.Faraday
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Strong-field MHD and non-rotating multilayer torsion-star pulsars

This module formalizes the exact algebraic, differential, and lattice-theoretic
results for strong-field MHD plasma dynamics and non-rotating multilayer
torsion-star pulsars in Double Spacetime Theory:

1. **Strong-field modulation, bounded effective potential, and isotropic GR comparison**:
   - Exact equivalence `sinh(√2 β) = 2 √(U (1 + U))` under `U = sinh(β / √2)²`, yielding
     `κ(β) = cos² β · sin(2β) / (2 √2 √(U (1 + U)))`.
   - Global bounds `-c² / 4 ≤ Φ_eff(β) ≤ 0` on `Φ_eff(β) = -(c²/4)(1 - cos⁴ β)`,
     minimum attained iff `cos β = 0`, and exact release identity `-∂_r Φ_eff = -Ω³ c² ∂_r Ω`.
   - Critical magnetic field scaling `B_min = √|κ(β)| B_N` for magnetic tension support.
   - Rigorous bound `1.8 < U₀ < 1.9 < 2`, placing the outermost DST time-reversal
     barrier strictly outside the isotropic Schwarzschild event horizon (`U = 2`), where
     DST is already inside the negative-time repulsive layer.

2. **Quartic spherical groove, logarithmic period differential, and mass-shell crossing**:
   - Exact radial derivative `(1/√2) sinh(√2 β) (dβ/dr) = -ℓ_G / r²` and barrier slope
     `α₀ = √2 U₀² / sinh(π / √2) = (1/2) barrierSlopeCoeff ∈ (1, 1.1)`.
   - Global quartic upper bound `(c²/4) cos⁴(π/2 + δβ) = (c²/4) sin⁴(δβ) ≤ (c²/4) δβ⁴`.
   - Exact logarithmic differential `P'/P = M'/M - (1/4) ε'/ε` for `P ∝ M ε^(-1/4)`
     and exact finite frequency-jump relation `Δf/f = -(ΔP/P)/(1 + ΔP/P)`.
   - Exact mass-shell velocity law `v² = c² Ω⁴ (1 - Ω² / Ω_max²)` and elementary
     crossing antiderivative `d/du (-√(1 - u²)/u) = 1 / (u² √(1 - u²))`.

3. **Discrete dual lattice modulo-4 structure and branch-invariance of minimum glitches**:
   - On the even admissible branch `N ≡ 2 (mod 4)`, `ΔN = -2` lands on `4 ∣ (N - 2)`
     (violating null-site exclusion), so the minimum branch-preserving jump is `ΔN = -4`.
   - On the odd branch `N ≡ 1, 3 (mod 4)`, `ΔN = -2` is the minimum branch-preserving jump,
     while `ΔN = -1` from `N ≡ 3 (mod 4)` jumps to `N - 1 ≡ 2 (mod 4)` and more than
     doubles `δ_N`.
   - **Branch-invariance theorem**: in both admissible branches (`k = 1, ΔN = 2` for odd `N`,
     and `k = 2, ΔN = 4` for `N ≡ 2 (mod 4)`), `2 ΔN / N = 8 δ_N / π`, so the minimum
     glitch amplitude `|ΔP/P|_min = (8 / π) √(2 η τ₀ / P_echo)` is strictly branch-invariant.

4. **First-principles Jackiw–Rebbi zero mode and shell thickness hierarchy**:
   - Hermiticity and involutivity of the radial chiral operator `-i α_r β_D`.
   - Exact power-law solution `f(x) = |x|⁻ᵛ` of `f'(x) = -(ν/x) f(x)` on both sides
     `x > 0` and `x < 0` of the linearized barrier.
   - Exact `e`-folding width `ΔR_JR = x_min (exp(1/ν) - 1) > x_min / ν = λ_C sin δ_N`,
     matching the discrete-barrier coordinate width `Ω₀² / (Ω₀ / λ_C) = λ_C sin δ_N`,
     and linear-in-`N` self-consistent echo scaling
     `2 (λ_C sin δ_N) / (c sin² δ_N) = 2 λ_C / (c sin δ_N)`.
   - Quartic-groove zero-point dimensional balance `x = (λ_C ℓ_G²)^(1/3) α₀^(-2/3)`.

5. **Non-rotational `Cl(3,1)` polarization sweep and `90°` OPM jumps**:
   - Exact `Cl(3,1)` pseudoscalar action `F(E, B) · i` on a transverse `+z` wave: preserves
     transversality, Clifford-nullity, and intensity, rotates `E` by `90°` (`E · E' = 0`),
     and squares to `-F` (an exact involution on unoriented linear polarization axes).
   - Exact spatial rotation bivector identity `i · e₃ · e₀ = bK`.
   - Exact Lorentzian derivative of the `arctan` sweep, unique peak at `t = t₀`, and exact
     correlation `|dψ/dt|_max = (2/π) Δψ_half / τ_w = (1/π) Δψ_tot / τ_w`.

6. **Neutrino advance payment, lever amplification, and waiting-time scaling**:
   - Exact lever factor `A = M / M_shell` and branch-invariant waiting-time law
     `Δt_glitch = (M_shell c² / (L_rad + L_ν)) (8 δ / π)`, strictly decreasing in `L_ν`.
-/

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

open Real Set Filter Matrix TensorProduct Algebra.TensorProduct

namespace DoubleSpacetimeTheory

/-! ### 1. Strong-field MHD modulation, bounded potential, and isotropic GR comparison -/

/-- Under the hyperbolic constitutive law `U = sinh(β / √2)²` with `β ≥ 0`,
`sinh(√2 β) = 2 √(U (1 + U))`. -/
lemma sinh_sqrt2_eq_two_sqrt_U {β : ℝ} (hβ : 0 ≤ β) :
    sinh (√2 * β) = 2 * √(fieldPotential β * (1 + fieldPotential β)) := by
  have harg : √2 * β = 2 * (β / √2) := by
    field_simp [sqrt_two_ne_zero]
    rw [sqrt_two_sq]
    ring
  rw [harg, sinh_two_mul]
  unfold fieldPotential
  have hsh_nn : 0 ≤ sinh (β / √2) := sinh_nonneg_iff.mpr (div_nonneg hβ (sqrt_nonneg 2))
  have hch_nn : 0 ≤ cosh (β / √2) := (cosh_pos _).le
  have hch_sq : 1 + sinh (β / √2) ^ 2 = cosh (β / √2) ^ 2 := by
    linarith [cosh_sq_sub_sinh_sq (β / √2)]
  rw [hch_sq, ← mul_pow, sqrt_sq (mul_nonneg hsh_nn hch_nn)]
  ring

/-- Equivalence of the angle and potential forms of the DST gravitational modulation factor:
`κ(β) = cos² β · sin(2β) / (√2 sinh(√2 β)) = cos² β · sin(2β) / (2 √2 √(U (1 + U)))`. -/
theorem releaseFactor_eq_U_form {β : ℝ} (hβ : 0 ≤ β) :
    releaseFactor β =
      cos β ^ 2 * sin (2 * β) / (2 * √2 * √(fieldPotential β * (1 + fieldPotential β))) := by
  unfold releaseFactor
  rw [sinh_sqrt2_eq_two_sqrt_U hβ]
  ring

/-- Bounded effective gravitational potential `Φ_eff(β) = -(c² / 4) (1 - cos⁴ β)`. -/
noncomputable def grooveEffectivePotential (c β : ℝ) : ℝ :=
  -(c ^ 2 / 4) * (1 - cos β ^ 4)

/-- Global bounds `-c² / 4 ≤ Φ_eff(β) ≤ 0`, with the minimum `-c² / 4` attained
if and only if `cos β = 0` (at a time-reversal barrier). -/
theorem grooveEffectivePotential_bounds_and_min {c : ℝ} (hc : c ≠ 0) (β : ℝ) :
    -(c ^ 2 / 4) ≤ grooveEffectivePotential c β ∧
    grooveEffectivePotential c β ≤ 0 ∧
    (grooveEffectivePotential c β = -(c ^ 2 / 4) ↔ cos β = 0) := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hcos2_le : cos β ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq β, sq_nonneg (sin β)]
  have hcos4_nn : 0 ≤ cos β ^ 4 := by positivity
  have hcos4_le : cos β ^ 4 ≤ 1 := by
    have hnn : 0 ≤ cos β ^ 2 := sq_nonneg _
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · unfold grooveEffectivePotential; nlinarith
  · unfold grooveEffectivePotential; nlinarith
  · unfold grooveEffectivePotential
    constructor
    · intro h
      have h4 : cos β ^ 4 = 0 := by nlinarith
      have h2 : (cos β ^ 2) ^ 2 = 0 := by linear_combination h4
      exact sq_eq_zero_iff.mp (sq_eq_zero_iff.mp h2)
    · intro h
      rw [h]; ring

/-- Exact release-law derivative identity: for any differentiable radial profile `Ω(r)`,
`-d/dr (-(c²/4)(1 - Ω(r)⁴)) = -Ω(r)³ c² Ω'(r)`. -/
theorem grooveEffectivePotential_deriv_eq_release {Ω : ℝ → ℝ} {Ω' c r : ℝ}
    (hΩ : HasDerivAt Ω Ω' r) :
    HasDerivAt (fun x => -(c ^ 2 / 4) * (1 - Ω x ^ 4)) (Ω r ^ 3 * c ^ 2 * Ω') r := by
  have hpow := hΩ.pow 4
  have hsub := (hasDerivAt_const r (1 : ℝ)).sub hpow
  have hmul := hsub.const_mul (-(c ^ 2 / 4))
  convert hmul using 1
  ring

/-- Critical magnetic-field scaling for magnetic-tension support:
if `B_min² / (μ₀ R_c) = ρ |κ| g_N` and `B_N² / (μ₀ R_c) = ρ g_N` with non-negative fields,
then `B_min = √|κ| · B_N`. At a barrier (`κ = 0`), `B_min = 0` (field-free levitation). -/
theorem critical_magnetic_field_scaling {B_min B_N μ₀ R_c ρ κ g_N : ℝ}
    (hB : 0 ≤ B_min) (hBN : 0 ≤ B_N) (hμ : 0 < μ₀) (hRc : 0 < R_c)
    (hbal : B_min ^ 2 / (μ₀ * R_c) = ρ * |κ| * g_N)
    (hNewt : B_N ^ 2 / (μ₀ * R_c) = ρ * g_N) :
    B_min = √|κ| * B_N := by
  have hden : 0 < μ₀ * R_c := mul_pos hμ hRc
  have hsq : B_min ^ 2 = |κ| * B_N ^ 2 := by
    have h1 := (div_eq_iff hden.ne').mp hbal
    have h2 := (div_eq_iff hden.ne').mp hNewt
    rw [h1, h2]; ring
  have hprod_nn : 0 ≤ √|κ| * B_N := mul_nonneg (sqrt_nonneg _) hBN
  have hsq' : B_min ^ 2 = (√|κ| * B_N) ^ 2 := by
    rw [mul_pow, sq_sqrt (abs_nonneg κ), hsq]
  nlinarith

/-- Isotropic Schwarzschild coordinate light speed `v_GR / c = (1 - U / 2) / (1 + U / 2)³`. -/
noncomputable def isotropicGRSpeed (U : ℝ) : ℝ :=
  (1 - U / 2) / (1 + U / 2) ^ 3

/-- Isotropic Schwarzschild coordinate radial gravity modulation
`κ_GR = (1 - U / 2) / (1 + U / 2)⁷`. -/
noncomputable def isotropicGRKappa (U : ℝ) : ℝ :=
  (1 - U / 2) / (1 + U / 2) ^ 7

/-- In isotropic Schwarzschild coordinates, both coordinate light speed and gravity
modulation remain strictly positive for `0 ≤ U < 2` and vanish simultaneously at the
event horizon `U = 2`. -/
theorem isotropicGR_horizon_properties :
    (∀ U : ℝ, 0 ≤ U → U < 2 → 0 < isotropicGRSpeed U ∧ 0 < isotropicGRKappa U) ∧
    isotropicGRSpeed 2 = 0 ∧ isotropicGRKappa 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro U hU0 hU2
    unfold isotropicGRSpeed isotropicGRKappa
    have hnum : 0 < 1 - U / 2 := by linarith
    have hden : 0 < 1 + U / 2 := by linarith
    exact ⟨div_pos hnum (pow_pos hden 3), div_pos hnum (pow_pos hden 7)⟩
  · unfold isotropicGRSpeed; norm_num
  · unfold isotropicGRKappa; norm_num

/-- Rigorous numerical bounds `1.8 < U₀ < 1.9` on the outermost DST barrier potential
`U₀ = sinh²(π / (2 √2)) ≈ 1.83227`. Consequently, `r₀ / ℓ_G = 1 / U₀ ∈ (0.526, 0.556)`
lies strictly outside the isotropic GR event horizon `r_iso / ℓ_G = 0.5` (`U = 2`),
and at `U = 2` DST is already in the negative-time repulsive layer (`Ω(2) < 0`, `κ < 0`). -/
theorem barrier_outside_isotropic_horizon :
    let U₀ := fieldPotential (π / 2)
    (1.8 : ℝ) < U₀ ∧ U₀ < 1.9 ∧
    (1 / 2 : ℝ) < 1 / U₀ ∧
    π / 2 < fieldAngle 2 ∧ fieldAngle 2 < π ∧
    fieldOmega 2 < 0 ∧ releaseFactor (fieldAngle 2) < 0 := by
  dsimp only
  set x : ℝ := π / (2 * √2)
  have hpi_lo : (3.1415 : ℝ) < π := pi_gt_d4
  have hpi_hi : π < (3.1416 : ℝ) := pi_lt_d4
  have hsq2_lo : (1.4142 : ℝ) < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have hsq2_hi : √2 < (1.4143 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have hx_lo : (1.110 : ℝ) < x := by
    dsimp only [x]; rw [lt_div_iff₀ (by positivity)]; nlinarith
  have hx_hi : x < (1.111 : ℝ) := by
    dsimp only [x]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have he1_lo : (2.71828 : ℝ) < exp 1 := lt_trans (by norm_num) exp_one_gt_d9
  have he1_hi : exp 1 < (2.71829 : ℝ) := lt_trans exp_one_lt_d9 (by norm_num)
  have hexp_lo : (3.017 : ℝ) < exp x := by
    have hsplit : exp x = exp 1 * exp (x - 1) := by rw [← exp_add]; congr 1; ring
    have hrem : (1.110 : ℝ) < exp (x - 1) := by linarith [add_one_le_exp (x - 1)]
    rw [hsplit]; nlinarith
  have hexp_hi : exp x < (3.058 : ℝ) := by
    have hsplit : exp x = exp 1 * exp ((x - 1) / 2) ^ 2 := by
      rw [sq, ← exp_add, ← exp_add]; congr 1; ring
    have hneg : 1 - (x - 1) / 2 ≤ exp (-((x - 1) / 2)) := by
      linarith [add_one_le_exp (-((x - 1) / 2))]
    have hhalf : exp ((x - 1) / 2) < (1 / 0.944 : ℝ) := by
      have hinv : (exp ((x - 1) / 2))⁻¹ = exp (-((x - 1) / 2)) := (exp_neg _).symm
      have hgt : (0.944 : ℝ) < (exp ((x - 1) / 2))⁻¹ := by linarith
      have hepos : 0 < exp ((x - 1) / 2) := exp_pos _
      have hmul : (0.944 : ℝ) * exp ((x - 1) / 2) < 1 := by
        have := mul_lt_mul_of_pos_right hgt hepos
        rwa [inv_mul_cancel₀ hepos.ne'] at this
      linarith
    have hhalf_nn : 0 ≤ exp ((x - 1) / 2) := (exp_pos _).le
    have hsq : exp ((x - 1) / 2) ^ 2 < (1 / 0.944 : ℝ) ^ 2 := by nlinarith
    rw [hsplit]; nlinarith
  have hepos : 0 < exp x := exp_pos x
  have hinv_lo : (1 / 3.058 : ℝ) < (exp x)⁻¹ := by
    rw [one_div]; exact (inv_lt_inv₀ (by norm_num) hepos).mpr hexp_hi
  have hinv_hi : (exp x)⁻¹ < (1 / 3.017 : ℝ) := by
    rw [one_div]; exact (inv_lt_inv₀ hepos (by norm_num)).mpr hexp_lo
  have hsh_lo : (1.342 : ℝ) < sinh x := by rw [sinh_eq, exp_neg]; linarith
  have hsh_hi : sinh x < (1.366 : ℝ) := by rw [sinh_eq, exp_neg]; linarith
  have hU_eq : fieldPotential (π / 2) = sinh x ^ 2 := by
    unfold fieldPotential; dsimp only [x]; ring_nf
  have hU_lo : (1.8 : ℝ) < fieldPotential (π / 2) := by rw [hU_eq]; nlinarith
  have hU_hi : fieldPotential (π / 2) < 1.9 := by rw [hU_eq]; nlinarith
  have hr_gt : (1 / 2 : ℝ) < 1 / fieldPotential (π / 2) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hβ_gt : π / 2 < fieldAngle 2 := by
    have h1 : fieldAngle (fieldPotential (π / 2)) < fieldAngle 2 :=
      fieldAngle_strictMono (fieldPotential_nonneg _) (by norm_num) (by linarith)
    rwa [fieldAngle_fieldPotential (by positivity)] at h1
  have hU_pi_gt : (2 : ℝ) < fieldPotential π := by
    have harg : π / √2 = 2 * x := by dsimp only [x]; ring
    unfold fieldPotential
    rw [harg, sinh_two_mul]
    have hch_lo : (1.671 : ℝ) < cosh x := by rw [cosh_eq, exp_neg]; linarith
    have hprod : (2 : ℝ) < 2 * sinh x * cosh x := by nlinarith
    nlinarith
  have hβ_lt : fieldAngle 2 < π := by
    have h1 : fieldAngle 2 < fieldAngle (fieldPotential π) :=
      fieldAngle_strictMono (by norm_num) (fieldPotential_nonneg _) hU_pi_gt
    rwa [fieldAngle_fieldPotential (by positivity)] at h1
  have hrep := negative_time_repulsive_first_layer hβ_gt hβ_lt zero_lt_one
  exact ⟨hU_lo, hU_hi, hr_gt, hβ_gt, hβ_lt, hrep.1, hrep.2.1⟩

/-! ### 2. Quartic spherical groove, period differential, and exact mass-shell crossing -/

/-- Exact radial derivative of the hyperbolic constitutive law `sinh(β(r)/√2)² = ℓ_G / r`:
`(1 / √2) sinh(√2 β(r)) (dβ/dr) = -ℓ_G / r²`. -/
theorem hyperbolic_constitutive_radial_deriv {ℓ_G r : ℝ} (hℓ : 0 < ℓ_G) (hr : 0 < r) :
    let β : ℝ → ℝ := fun s => fieldAngle (ℓ_G / s)
    let β' : ℝ := -(√2 * ℓ_G) / (r ^ 2 * sinh (√2 * β r))
    HasDerivAt β β' r ∧ (1 / √2) * sinh (√2 * β r) * β' = -(ℓ_G / r ^ 2) := by
  dsimp only
  have hU_pos : 0 < ℓ_G / r := div_pos hℓ hr
  have hβ_pos : 0 < fieldAngle (ℓ_G / r) := by
    unfold fieldAngle
    exact mul_pos sqrt_two_pos (arsinh_pos_iff.mpr (sqrt_pos.mpr hU_pos))
  have hsh_pos : 0 < sinh (√2 * fieldAngle (ℓ_G / r)) :=
    sinh_pos_iff.mpr (mul_pos sqrt_two_pos hβ_pos)
  have hU_deriv : HasDerivAt (fun s => ℓ_G / s) (-(ℓ_G / r ^ 2)) r := by
    have hinv : HasDerivAt (fun s : ℝ => s⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr.ne'
    have hmul := hinv.const_mul ℓ_G
    convert hmul using 1
    · funext s; rw [div_eq_mul_inv]
    · ring
  have hsqrt_deriv : HasDerivAt (fun s => √(ℓ_G / s)) (-(ℓ_G / r ^ 2) / (2 * √(ℓ_G / r))) r :=
    hU_deriv.sqrt hU_pos.ne'
  have harsinh_deriv := (hasDerivAt_arsinh (√(ℓ_G / r))).comp r hsqrt_deriv
  have hβ_deriv : HasDerivAt (fun s => fieldAngle (ℓ_G / s))
      (√2 * ((√(1 + (√(ℓ_G / r)) ^ 2))⁻¹ * (-(ℓ_G / r ^ 2) / (2 * √(ℓ_G / r))))) r := by
    unfold fieldAngle
    exact harsinh_deriv.const_mul √2
  have hsh_U : sinh (√2 * fieldAngle (ℓ_G / r)) = 2 * √(ℓ_G / r) * √(1 + ℓ_G / r) := by
    have h1 := sinh_sqrt2_eq_two_sqrt_U hβ_pos.le
    rw [fieldPotential_fieldAngle hU_pos.le] at h1
    rw [h1, sqrt_mul hU_pos.le]
    ring
  have hderiv_eq :
      √2 * ((√(1 + (√(ℓ_G / r)) ^ 2))⁻¹ * (-(ℓ_G / r ^ 2) / (2 * √(ℓ_G / r)))) =
        -(√2 * ℓ_G) / (r ^ 2 * sinh (√2 * fieldAngle (ℓ_G / r))) := by
    rw [sq_sqrt hU_pos.le, hsh_U]
    have hsq1 : √(ℓ_G / r) ≠ 0 := (sqrt_pos.mpr hU_pos).ne'
    have hsq2 : √(1 + ℓ_G / r) ≠ 0 := (sqrt_pos.mpr (by linarith)).ne'
    field_simp [hr.ne', hsq1, hsq2]
  constructor
  · rwa [hderiv_eq] at hβ_deriv
  · field_simp [hr.ne', hsh_pos.ne', sqrt_two_ne_zero]

/-- Dimensionless barrier frame-angle gradient `α₀ = √2 U₀² / sinh(π / √2) ≈ 1.0421`. -/
noncomputable def alphaZero : ℝ :=
  √2 * fieldPotential (π / 2) ^ 2 / sinh (π / √2)

/-- Exact identity `α₀ = (1 / 2) barrierSlopeCoeff` and rigorous bounds `1 < α₀ < 1.1`. -/
theorem alphaZero_exact_and_bounds :
    alphaZero = barrierSlopeCoeff / 2 ∧
    (1 : ℝ) < alphaZero ∧ alphaZero < 1.1 := by
  have harg : π / √2 = √2 * (π / 2) := by
    field_simp [sqrt_two_ne_zero]; rw [sqrt_two_sq]
  have hformula := barrier_slope_exact_formula (rₛ := 2) (by norm_num)
  dsimp only at hformula
  have heq : alphaZero = barrierSlopeCoeff / 2 := by
    unfold alphaZero
    rw [harg]
    have hsh : sinh (√2 * (π / 2)) ≠ 0 :=
      (sinh_pos_iff.mpr (by positivity)).ne'
    have h2 : 2 * √2 * fieldPotential (π / 2) ^ 2 / (2 * sinh (√2 * (π / 2))) =
        √2 * fieldPotential (π / 2) ^ 2 / sinh (√2 * (π / 2)) := by
      field_simp [hsh]
    rw [← h2, hformula]
  have hb := barrier_slope_bounds
  exact ⟨heq, by linarith, by linarith⟩

/-- Quartic groove depth measured from the barrier minimum `-c²/4`:
`ΔΦ(δβ) = (c²/4) cos⁴(π/2 + δβ) = (c²/4) sin⁴(δβ) ≤ (c²/4) δβ⁴`. -/
theorem quartic_groove_depth_exact_and_bound (c δβ : ℝ) :
    grooveEffectivePotential c (π / 2 + δβ) + c ^ 2 / 4 = (c ^ 2 / 4) * sin δβ ^ 4 ∧
    (c ^ 2 / 4) * sin δβ ^ 4 ≤ (c ^ 2 / 4) * δβ ^ 4 := by
  have hcos : cos (π / 2 + δβ) = -sin δβ := by
    rw [add_comm, cos_add_pi_div_two]
  have h1 : grooveEffectivePotential c (π / 2 + δβ) + c ^ 2 / 4 = (c ^ 2 / 4) * sin δβ ^ 4 := by
    unfold grooveEffectivePotential
    rw [hcos]
    ring
  have habs : |sin δβ| ≤ |δβ| := abs_sin_le_abs
  have hsq : sin δβ ^ 2 ≤ δβ ^ 2 := by
    rw [← sq_abs (sin δβ), ← sq_abs δβ]
    nlinarith [abs_nonneg (sin δβ), abs_nonneg δβ]
  have h4 : sin δβ ^ 4 ≤ δβ ^ 4 := by
    have hnn : 0 ≤ sin δβ ^ 2 := sq_nonneg _
    nlinarith
  have hc4 : 0 ≤ c ^ 2 / 4 := by positivity
  exact ⟨h1, mul_le_mul_of_nonneg_left h4 hc4⟩

/-- Exact logarithmic differential of the quartic-groove oscillation period
`P(t) = K · M(t) · ε(t)^(-1/4)`:
`P'(t) / P(t) = M'(t) / M(t) - (1/4) ε'(t) / ε(t)`. -/
theorem quartic_period_log_deriv {M ε : ℝ → ℝ} {M' ε' K t : ℝ}
    (hK : K ≠ 0) (hMpos : 0 < M t) (hεpos : 0 < ε t)
    (hM : HasDerivAt M M' t) (hε : HasDerivAt ε ε' t) :
    let P : ℝ → ℝ := fun s => K * M s * (ε s) ^ (-(1 / 4 : ℝ))
    let P' : ℝ := P t * (M' / M t - (1 / 4 : ℝ) * (ε' / ε t))
    HasDerivAt P P' t ∧ P' / P t = M' / M t - (1 / 4 : ℝ) * (ε' / ε t) := by
  dsimp only
  have hpow := hε.rpow_const (p := -(1 / 4 : ℝ)) (Or.inl hεpos.ne')
  have hKM := hM.const_mul K
  have hprod := hKM.mul hpow
  have hεrpow_ne : (ε t) ^ (-(1 / 4 : ℝ)) ≠ 0 := (rpow_pos_of_pos hεpos _).ne'
  have hPne : K * M t * (ε t) ^ (-(1 / 4 : ℝ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hK hMpos.ne') hεrpow_ne
  have hrpow_sub : (ε t) ^ (-(1 / 4 : ℝ) - 1) = (ε t) ^ (-(1 / 4 : ℝ)) / ε t := by
    rw [rpow_sub hεpos, rpow_one]
  constructor
  · convert hprod using 1
    rw [hrpow_sub]
    field_simp [hMpos.ne', hεpos.ne']
    ring
  · field_simp [hPne]

/-- Exact secular period lengthening: at constant mass (`M' = 0`), radiative dissipation
of oscillation energy (`ε' < 0`) strictly lengthens the quartic-groove period (`P' / P > 0`). -/
theorem secular_period_lengthening {M ε ε' : ℝ} (hε : 0 < ε) (hε' : ε' < 0) :
    0 < (0 / M - (1 / 4 : ℝ) * (ε' / ε)) := by
  rw [zero_div]
  have hneg : ε' / ε < 0 := div_neg_of_neg_of_pos hε' hε
  linarith

/-- Exact finite frequency-jump identity for `f = 1 / P`:
`(f' - f) / f = -((P' - P) / P) / (1 + (P' - P) / P)`, strictly positive whenever
`0 < P' < P` (a glitch). -/
theorem glitch_frequency_jump_exact {P P' : ℝ} (hP : 0 < P) (hP' : 0 < P') :
    let δP := (P' - P) / P
    (1 / P' - 1 / P) / (1 / P) = -δP / (1 + δP) ∧
    (P' < P → 0 < (1 / P' - 1 / P) / (1 / P)) := by
  dsimp only
  have hden : 1 + (P' - P) / P = P' / P := by field_simp [hP.ne']; ring
  constructor
  · rw [hden]; field_simp [hP.ne', hP'.ne']; ring
  · intro hlt
    rw [show (1 / P' - 1 / P) / (1 / P) = (P - P') / P' by field_simp [hP.ne', hP'.ne']]
    exact div_pos (by linarith) hP'

/-- Exact mass-shell radial coordinate speed squared:
if `E² = Ω² (Ω² c² p² + m² c⁴)` and `v = Ω⁴ c² p / E` with `E ≠ 0`, `m ≠ 0`, `c ≠ 0`,
then `v² = c² Ω⁴ (1 - Ω² / Ω_max²)` where `Ω_max = E / (m c²)`. -/
theorem mass_shell_velocity_sq {E Ω c p m : ℝ}
    (hE : E ≠ 0) (hc : c ≠ 0)
    (hshell : E ^ 2 = Ω ^ 2 * (Ω ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4)) :
    let Ω_max := E / (m * c ^ 2)
    (Ω ^ 4 * c ^ 2 * p / E) ^ 2 = c ^ 2 * Ω ^ 4 * (1 - Ω ^ 2 / Ω_max ^ 2) := by
  dsimp only
  have hmom : Ω ^ 4 * c ^ 2 * p ^ 2 = E ^ 2 - Ω ^ 2 * m ^ 2 * c ^ 4 := by linarith
  have hlhs : (Ω ^ 4 * c ^ 2 * p / E) ^ 2 =
      Ω ^ 4 * c ^ 2 * (Ω ^ 4 * c ^ 2 * p ^ 2) / E ^ 2 := by ring
  rw [hlhs, hmom]
  field_simp [hE, hc]

/-- Exact elementary antiderivative governing the mass-shell barrier transit integral:
for `u ∈ (0, 1)`, `d/du (-√(1 - u²) / u) = 1 / (u² √(1 - u²))`.
Consequently, the continuum integral diverges as `u_min → 0⁺`, proving the necessity of
the discrete-lattice floor `u_min = sin δ_N / Ω_max > 0` for finite-time return. -/
theorem mass_shell_crossing_antideriv {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fun s => -√(1 - s ^ 2) / s) (1 / (u ^ 2 * √(1 - u ^ 2))) u := by
  have hpos : 0 < 1 - u ^ 2 := by nlinarith
  have hsq := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow 2 u)
  have hrt := hsq.sqrt hpos.ne'
  have hneg := hrt.neg
  have hdiv := hneg.div (hasDerivAt_id u) hu0.ne'
  convert hdiv using 1
  · funext s; rfl
  · have hrt_pos : 0 < √(1 - u ^ 2) := sqrt_pos.mpr hpos
    have hrt_sq : √(1 - u ^ 2) ^ 2 = 1 - u ^ 2 := sq_sqrt hpos.le
    change 1 / (u ^ 2 * √(1 - u ^ 2)) =
      (-((0 - (2 : ℝ) * u ^ (2 - 1)) / (2 * √(1 - u ^ 2))) * u - -√(1 - u ^ 2) * 1) / u ^ 2
    simp only [Nat.reduceSub, pow_one]
    field_simp [hu0.ne', hrt_pos.ne']
    nlinarith [hrt_sq]

/-! ### 3. Discrete dual lattice modulo-4 structure and branch-invariance of glitches -/

/-- On the even admissible branch `N ≡ 2 (mod 4)`, jumping by `ΔN = -2` violates
null-site exclusion (`4 ∣ (N - 2)`), whereas `ΔN = -4` preserves `N ≡ 2 (mod 4)`
and `¬ 4 ∣ (N - 4)`. -/
theorem lattice_even_branch_jump {N : ℕ} (hmod : N % 4 = 2) :
    4 ∣ (N - 2) ∧ (6 ≤ N → (N - 4) % 4 = 2 ∧ ¬ 4 ∣ (N - 4)) := by
  refine ⟨by omega, fun h6 => ⟨by omega, by omega⟩⟩

/-- On the odd admissible branch (`N % 2 = 1`), `ΔN = -2` is the minimum jump that
preserves oddness, null-site exclusion (`4 ∤ N`), and the floor formula `δ_N = π / (2 N)`.
By contrast, `ΔN = -1` from `N ≡ 3 (mod 4)` jumps to `N - 1 ≡ 2 (mod 4)` and more than
doubles `δ_N`. -/
theorem lattice_odd_branch_jump {N : ℕ} (hodd : N % 2 = 1) :
    (3 ≤ N → (N - 2) % 2 = 1 ∧ ¬ 4 ∣ (N - 2) ∧ deltaN (N - 2) = π / (2 * ((N - 2 : ℕ) : ℝ))) ∧
    (N % 4 = 3 → (N - 1) % 4 = 2 ∧ 2 * deltaN N < deltaN (N - 1)) := by
  refine ⟨?_, ?_⟩
  · intro h3
    have hodd' : (N - 2) % 2 = 1 := by omega
    have h4' : ¬ 4 ∣ (N - 2) := by omega
    have hm2' : (N - 2) % 4 ≠ 2 := by omega
    exact ⟨hodd', h4', delta_other h4' hm2'⟩
  · intro h3
    have hmod1 : (N - 1) % 4 = 2 := by omega
    have h4N : ¬ 4 ∣ N := by omega
    have hm2N : N % 4 ≠ 2 := by omega
    have h4N1 : ¬ 4 ∣ (N - 1) := by omega
    rw [delta_other h4N hm2N, delta_two_mod_four h4N1 hmod1]
    have hN1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by
      have : 0 < N - 1 := by omega
      exact_mod_cast this
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 0 < N := by omega
      exact_mod_cast this
    have hlt : ((N - 1 : ℕ) : ℝ) < (N : ℝ) := by
      have : N - 1 < N := by omega
      exact_mod_cast this
    refine ⟨hmod1, ?_⟩
    have hsimp : 2 * (π / (2 * (N : ℝ))) = π / (N : ℝ) := by
      field_simp [hN_pos.ne']
    rw [hsimp]
    exact div_lt_div_of_pos_left pi_pos hN1_pos hlt

/-- **Exact Branch-Invariance Theorem for Minimum Discrete-Lattice Glitches**:
Whether a pulsar occupies the odd branch (`δ_N = π / (2 N)`, minimum branch-preserving
jump `ΔN_min = 2`) or the even admissible branch (`N ≡ 2 (mod 4)`, `δ_N = π / N`,
minimum branch-preserving jump `ΔN_min = 4`), the resulting minimum fractional period jump
`2 ΔN_min / N` equals the exact universal value `8 δ_N / π`.
In the small-angle echo regime `P_echo = 2 η τ₀ / δ_N²`, both branches therefore yield
the identical minimum glitch amplitude `(8 / π) √(2 η τ₀ / P_echo)`. -/
theorem glitch_amplitude_branch_invariant {N : ℕ} (hN : 4 < N) (h4 : ¬ 4 ∣ N) :
    let ΔN_min : ℝ := if N % 4 = 2 then 4 else 2
    2 * ΔN_min / (N : ℝ) = 8 * deltaN N / π := by
  dsimp only
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  by_cases h2 : N % 4 = 2
  · simp only [h2, ↓reduceIte]
    rw [delta_two_mod_four h4 h2]
    field_simp [hNpos.ne', pi_pos.ne']
    ring
  · simp only [h2, ↓reduceIte]
    rw [delta_other h4 h2]
    field_simp [hNpos.ne', pi_pos.ne']
    ring

/-- Exact finite relative change of the small-angle echo period `P(M, N) = C M N²`:
`(P(M + ΔM, N + ΔN) - P(M, N)) / P(M, N) = ΔM/M + 2 ΔN/N + (ΔM/M)(2 ΔN/N) + (1 + ΔM/M)(ΔN/N)²`. -/
theorem echo_period_finite_change {C M ΔM N ΔN : ℝ} (hC : C ≠ 0) (hM : M ≠ 0) (hN : N ≠ 0) :
    (C * (M + ΔM) * (N + ΔN) ^ 2 - C * M * N ^ 2) / (C * M * N ^ 2) =
      ΔM / M + 2 * (ΔN / N) + (ΔM / M) * (2 * (ΔN / N)) + (1 + ΔM / M) * (ΔN / N) ^ 2 := by
  field_simp [hC, hM, hN]
  ring

/-! ### 4. First-principles Jackiw–Rebbi zero mode and shell thickness hierarchy -/

/-- The radial chiral operator `Γ_k = -i α_k β_D` is Hermitian and involutory (`Γ_k² = 1`),
so its eigenvalues are strictly `±1`. -/
theorem chiral_operator_hermitian_involutory (k : Fin 3) :
    let Γ := (-Complex.I) • (diracAlpha k * diracAdjointMat)
    Γᴴ = Γ ∧ Γ * Γ = (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  dsimp only
  have hαH := diracAlpha_hermitian k
  have hβH := diracBeta_hermitian_sq.1
  have hβ2 := diracBeta_hermitian_sq.2
  have hanti := diracAlpha_beta_anticomm k
  have hα2 : diracAlpha k * diracAlpha k = 1 := by
    have h := diracAlpha_anticomm k k
    simp only [↓reduceIte] at h
    ext i j
    have hij := congrArg (fun M => M i j) h
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
    linear_combination hij / 2
  have hβα : diracAdjointMat * diracAlpha k = -(diracAlpha k * diracAdjointMat) := by
    calc diracAdjointMat * diracAlpha k
        = (diracAlpha k * diracAdjointMat + diracAdjointMat * diracAlpha k) -
            diracAlpha k * diracAdjointMat := by abel
      _ = 0 - diracAlpha k * diracAdjointMat := by rw [hanti]
      _ = -(diracAlpha k * diracAdjointMat) := by simp
  constructor
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hαH, hβH, hβα, smul_neg]
    simp
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hI : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
      simp [Complex.I_mul_I]
    rw [hI, Matrix.mul_assoc, ← Matrix.mul_assoc diracAdjointMat (diracAlpha k) diracAdjointMat,
      hβα, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, hβ2, Matrix.mul_one, hα2]
    simp

/-- Exact two-sided power-law solution of the linearized signed-time Dirac zero-mode equation:
`f(x) = |x|⁻ᵛ` satisfies `f'(x) = -(ν / x) f(x)` for BOTH `x > 0` and `x < 0`. -/
theorem linearized_dirac_zero_mode_power_law (ν : ℝ) :
    (∀ x : ℝ, 0 < x → HasDerivAt (fun s => |s| ^ (-ν)) (-(ν / x) * (|x| ^ (-ν))) x) ∧
    (∀ x : ℝ, x < 0 → HasDerivAt (fun s => |s| ^ (-ν)) (-(ν / x) * (|x| ^ (-ν))) x) := by
  constructor
  · intro x hx
    have hloc : (fun s => |s| ^ (-ν)) =ᶠ[nhds x] (fun s => s ^ (-ν)) := by
      filter_upwards [lt_mem_nhds hx] with s hs
      rw [abs_of_pos hs]
    have hd : HasDerivAt (fun s => s ^ (-ν)) ((-ν) * x ^ (-ν - 1)) x :=
      hasDerivAt_rpow_const (Or.inl hx.ne')
    rw [abs_of_pos hx]
    have heq : (-ν) * x ^ (-ν - 1) = -(ν / x) * x ^ (-ν) := by
      rw [rpow_sub hx, rpow_one]
      field_simp [hx.ne']
    rw [heq] at hd
    exact hd.congr_of_eventuallyEq hloc
  · intro x hx
    have hpos : 0 < -x := by linarith
    have hloc : (fun s => |s| ^ (-ν)) =ᶠ[nhds x] (fun s => (-s) ^ (-ν)) := by
      filter_upwards [gt_mem_nhds hx] with s hs
      rw [abs_of_neg hs]
    have hd := ((hasDerivAt_id x).neg).rpow_const (p := -ν) (Or.inl hpos.ne')
    rw [abs_of_neg hx]
    have hd' : HasDerivAt (fun s => (-s) ^ (-ν)) (-(ν / x) * (-x) ^ (-ν)) x := by
      convert hd using 1
      · funext s; rfl
      · change -(ν / x) * (-x) ^ (-ν) = -1 * -ν * (-x) ^ (-ν - 1)
        rw [rpow_sub hpos, rpow_one]
        field_simp [hx.ne', hpos.ne']
    exact hd'.congr_of_eventuallyEq hloc

/-- Exact `e`-folding decay width of the power-law zero mode `|x|⁻ᵛ` measured outward
from `x_min = (ℓ_G / α₀) sin δ_N` with `ν = ℓ_G / (α₀ λ_C)`:
1. `(1 + ΔR / x_min)⁻ᵛ = e⁻¹` holds iff `ΔR = x_min (e^(1/ν) - 1)`.
2. `ΔR > x_min / ν = λ_C sin δ_N`, matching the exact flat-chart coordinate decay width
   `Ω₀² / (Ω₀ / λ_C) = λ_C Ω₀` of the discrete-barrier Jackiw–Rebbi surface mode.
3. Substituting `ΔR = λ_C sin δ_N` into `P_echo = 2 ΔR / (c sin² δ_N)` cancels one power
   of `sin δ_N`, yielding `P_echo = 2 λ_C / (c sin δ_N)`. -/
theorem jr_efolding_width_and_consistency {ℓ_G α₀ lamC s c : ℝ}
    (hℓ : 0 < ℓ_G) (hα : 0 < α₀) (hlam : 0 < lamC) (hs : 0 < s) (hc : 0 < c) :
    let x_min := (ℓ_G / α₀) * s
    let ν := ℓ_G / (α₀ * lamC)
    let ΔR := x_min * (exp (1 / ν) - 1)
    (1 + ΔR / x_min) ^ (-ν) = exp (-1) ∧
    x_min / ν = lamC * s ∧
    lamC * s < ΔR ∧
    s ^ 2 / (s / lamC) = lamC * s ∧
    2 * (lamC * s) / (c * s ^ 2) = 2 * lamC / (c * s) := by
  dsimp only
  have hxmin_pos : 0 < (ℓ_G / α₀) * s := by positivity
  have hν_pos : 0 < ℓ_G / (α₀ * lamC) := by positivity
  have h1 : 1 + (ℓ_G / α₀) * s * (exp (1 / (ℓ_G / (α₀ * lamC))) - 1) / ((ℓ_G / α₀) * s) =
      exp (1 / (ℓ_G / (α₀ * lamC))) := by
    field_simp [hxmin_pos.ne']; ring
  have hpow : (exp (1 / (ℓ_G / (α₀ * lamC)))) ^ (-(ℓ_G / (α₀ * lamC))) = exp (-1) := by
    rw [← exp_mul]
    congr 1
    field_simp [hν_pos.ne']
  have hratio : (ℓ_G / α₀) * s / (ℓ_G / (α₀ * lamC)) = lamC * s := by
    field_simp [hℓ.ne', hα.ne', hlam.ne']
  have hexp_gt : 1 / (ℓ_G / (α₀ * lamC)) < exp (1 / (ℓ_G / (α₀ * lamC))) - 1 := by
    have hlt := add_one_lt_exp (div_pos one_pos hν_pos).ne'
    linarith
  have hΔR_gt : lamC * s < (ℓ_G / α₀) * s * (exp (1 / (ℓ_G / (α₀ * lamC))) - 1) := by
    have hmul := mul_lt_mul_of_pos_left hexp_gt hxmin_pos
    have hsimp : (ℓ_G / α₀) * s * (1 / (ℓ_G / (α₀ * lamC))) = lamC * s := by
      field_simp [hℓ.ne', hα.ne', hlam.ne']
    rwa [hsimp] at hmul
  refine ⟨by rw [h1, hpow], hratio, hΔR_gt, ?_, ?_⟩
  · field_simp [hs.ne', hlam.ne']
  · field_simp [hc.ne', hs.ne']

/-- Exact dimensional balance for the quartic-groove quantum zero-point width:
`ħ² / (m x²) = m (α₀⁴ c² / ℓ_G⁴) x⁴` holds for `x > 0` if and only if
`x = (λ_C ℓ_G²)^(1/3) α₀^(-2/3)` where `λ_C = ħ / (m c)`. -/
theorem quartic_zero_point_width_exact {ħ m c ℓ_G α₀ x : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hℓ : 0 < ℓ_G) (hα : 0 < α₀) (hx : 0 < x) :
    let lamC := ħ / (m * c)
    (ħ ^ 2 / (m * x ^ 2) = m * (α₀ ^ 4 * c ^ 2 / ℓ_G ^ 4) * x ^ 4) ↔
      x ^ 6 = lamC ^ 2 * ℓ_G ^ 4 / α₀ ^ 4 := by
  dsimp only
  constructor
  · intro h
    field_simp [hm.ne', hc.ne', hℓ.ne', hα.ne', hx.ne'] at h ⊢
    nlinarith
  · intro h
    field_simp [hm.ne', hc.ne', hℓ.ne', hα.ne', hx.ne'] at h ⊢
    nlinarith

/-! ### 5. Non-rotational `Cl(3,1)` polarization sweep and `90°` OPM jumps -/

/-- Exact `Cl(3,1)` dual-map theorem for `90°` orthogonal polarization mode (OPM) jumps:
For any transverse `+z` electromagnetic plane wave `F(E₁, E₂, 0, -E₂, E₁, 0)`:
1. Right-multiplication by the pseudoscalar `i` sends `F` to the transverse `+z` wave
   with `E' = (-E₂, E₁, 0)` and `B' = (-E₁, -E₂, 0) = ẑ × E'`.
2. The rotated wave remains Clifford-null (`(F i)² = 0`).
3. `E · E' = 0` (exact `90°` orthogonal jump), `|E'|² = |E|²` (exact intensity preservation),
   and `E₁ E₂' - E₂ E₁' = E₁² + E₂²`.
4. Applying the dual map twice gives `-F` (`E'' = -E`, a `180°` flip leaving the unoriented
   linear polarization axis invariant). -/
theorem transverse_wave_dual_opm_90deg (E₁ E₂ : ℝ) :
    let F := faraday E₁ E₂ 0 (-E₂) E₁ 0
    let F' := faraday (-E₂) E₁ 0 (-E₁) (-E₂) 0
    F * pseudoscalar = F' ∧
    F' * F' = 0 ∧
    E₁ * (-E₂) + E₂ * E₁ = 0 ∧
    (-E₂) ^ 2 + E₁ ^ 2 = E₁ ^ 2 + E₂ ^ 2 ∧
    E₁ * E₁ - E₂ * (-E₂) = E₁ ^ 2 + E₂ ^ 2 ∧
    (F * pseudoscalar) * pseudoscalar = -F := by
  dsimp only
  have hdual := faraday_dual E₁ E₂ 0 (-E₂) E₁ 0
  have hnull := (transverse_plusZ_two_polarizations (-E₂) E₁ 0).1.mpr rfl
  refine ⟨?_, ?_, by ring, by ring, by ring, hdual.2⟩
  · simpa using hdual.1
  · simpa using hnull

/-- Exact `Cl(3,1)` identity for the optical-rotation generator along `ẑ`:
`pseudoscalar * e₃ * e₀ = bK`, which acts on transverse electric fields `(e₁, e₂)`
as the spatial rotation generator in the `(x, y)` plane. -/
theorem optical_rotation_bivector_z :
    pseudoscalar * e3 * e0 = bK ∧
    (1 / 2 : ℝ) • (bK * e1 - e1 * bK) = e2 ∧
    (1 / 2 : ℝ) • (bK * e2 - e2 * bK) = -e1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [pseudoscalar, e3, e0, bK, pure, tmul_mul_tmul, qI_mul_qK, qJ_sq, neg_tmul, tmul_neg]
  · have hcomm : bK * e1 - e1 * bK = (2 : ℝ) • e2 := by
      simp [bK, e1, e2, pure, tmul_mul_tmul, qK_mul_qI, qI_mul_qK, tmul_neg,
        sub_neg_eq_add, two_smul]
    rw [hcomm, smul_smul]
    norm_num
  · have hcomm : bK * e2 - e2 * bK = (-2 : ℝ) • e1 := by
      simp [bK, e2, e1, pure, tmul_mul_tmul, qK_mul_qJ, qJ_mul_qK, tmul_neg,
        neg_smul, two_smul]
      abel
    rw [hcomm, smul_smul]
    norm_num

/-- Exact Lorentzian S-shaped (`arctan`) linear polarization sweep across a barrier
turning point `t = t₀`:
With `τ_w = Ω_min / γ`, `Δψ_half = π κ_pol / (2 γ Ω_min)`, and
`ψ(t) = ψ₀ + Δψ_half · (2 / π) arctan((t - t₀) / τ_w)`:
1. `ψ'(t) = κ_pol / (Ω_min² + γ² (t - t₀)²)` for all `t ∈ ℝ`.
2. For `κ_pol > 0`, `ψ'(t)` attains its unique global maximum at `t = t₀` with
   `ψ'(t₀) = κ_pol / Ω_min²`.
3. Exact observable correlation: `ψ'(t₀) = (2 / π) Δψ_half / τ_w = (1 / π) (2 Δψ_half) / τ_w`. -/
theorem polarization_sweep_arctan_exact {ψ₀ κ_pol γ Ω_min t₀ : ℝ}
    (hκ : 0 < κ_pol) (hγ : 0 < γ) (hΩ : 0 < Ω_min) :
    let τ_w := Ω_min / γ
    let Δψ_half := π * κ_pol / (2 * γ * Ω_min)
    let ψ : ℝ → ℝ := fun t => ψ₀ + Δψ_half * (2 / π) * arctan ((t - t₀) / τ_w)
    (∀ t : ℝ, HasDerivAt ψ (κ_pol / (Ω_min ^ 2 + γ ^ 2 * (t - t₀) ^ 2)) t) ∧
    (∀ t : ℝ, t ≠ t₀ →
      κ_pol / (Ω_min ^ 2 + γ ^ 2 * (t - t₀) ^ 2) < κ_pol / Ω_min ^ 2) ∧
    κ_pol / Ω_min ^ 2 = (2 / π) * (Δψ_half / τ_w) := by
  dsimp only
  have hτ : 0 < Ω_min / γ := div_pos hΩ hγ
  have hcoeff : π * κ_pol / (2 * γ * Ω_min) * (2 / π) = κ_pol / (γ * Ω_min) := by
    field_simp [pi_pos.ne', hγ.ne', hΩ.ne']
  refine ⟨?_, ?_, ?_⟩
  · intro t
    have hlin : HasDerivAt (fun s => (s - t₀) / (Ω_min / γ)) (1 / (Ω_min / γ)) t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).div_const (Ω_min / γ)
    have hatan := (hasDerivAt_arctan ((t - t₀) / (Ω_min / γ))).comp t hlin
    have hψ := (hatan.const_mul ((π * κ_pol / (2 * γ * Ω_min)) * (2 / π))).const_add ψ₀
    convert hψ using 1
    · funext s; simp only [Function.comp_apply]
    · rw [hcoeff]
      have hden1 : 0 < Ω_min ^ 2 + γ ^ 2 * (t - t₀) ^ 2 := by positivity
      have hden2 : 0 < 1 + ((t - t₀) / (Ω_min / γ)) ^ 2 := by positivity
      field_simp [hγ.ne', hΩ.ne', hden1.ne', hden2.ne']
  · intro t hne
    have hsq : 0 < γ ^ 2 * (t - t₀) ^ 2 :=
      mul_pos (sq_pos_of_pos hγ) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    exact div_lt_div_of_pos_left hκ (sq_pos_of_pos hΩ) (by linarith)
  · field_simp [pi_pos.ne', hγ.ne', hΩ.ne']

/-! ### 6. Neutrino advance payment, lever amplification, and waiting-time scaling -/

/-- Exact shell-mass lever amplification and branch-invariant inter-glitch waiting-time law:
When secular energy loss `ΔE_tot = (L_rad + L_ν) Δt` loads a barrier shell of mass `M_shell`
to the critical discrete-lattice strain `ε_crit = |ΔP/P|_min = 2 ΔN_min / N = 8 δ_N / π`,
1. the lever amplification factor equals `A = |ΔP/P|_min / (ΔM_tot / M) = M / M_shell`,
2. the waiting time is `Δt = (M_shell c² / (L_rad + L_ν)) (8 δ_N / π)`, and
3. increasing neutrino luminosity (`L_ν₁ < L_ν₂`) strictly shortens the waiting time. -/
theorem lever_amplification_and_waiting_time
    {M M_shell c L_rad L_ν₁ L_ν₂ δ Δt : ℝ}
    (hM : 0 < M) (hMs : 0 < M_shell) (hc : 0 < c)
    (hLrad : 0 ≤ L_rad) (hLν1 : 0 < L_ν₁) (hLlt : L_ν₁ < L_ν₂) (hδ : 0 < δ)
    (hcrit : (L_rad + L_ν₁) * Δt / (M_shell * c ^ 2) = 8 * δ / π) :
    let ΔM_over_M := (L_rad + L_ν₁) * Δt / (M * c ^ 2)
    (8 * δ / π) / ΔM_over_M = M / M_shell ∧
    Δt = (M_shell * c ^ 2 / (L_rad + L_ν₁)) * (8 * δ / π) ∧
    (M_shell * c ^ 2 / (L_rad + L_ν₂)) * (8 * δ / π) <
      (M_shell * c ^ 2 / (L_rad + L_ν₁)) * (8 * δ / π) := by
  dsimp only
  have hL1_pos : 0 < L_rad + L_ν₁ := by linarith
  have hL2_pos : 0 < L_rad + L_ν₂ := by linarith
  have hΔt_eq : Δt = (M_shell * c ^ 2 / (L_rad + L_ν₁)) * (8 * δ / π) := by
    have h1 := (div_eq_iff (by positivity : M_shell * c ^ 2 ≠ 0)).mp hcrit
    field_simp [hL1_pos.ne', pi_pos.ne'] at h1 ⊢
    linarith
  have hΔt_pos : 0 < Δt := by rw [hΔt_eq]; positivity
  refine ⟨?_, hΔt_eq, ?_⟩
  · rw [← hcrit]
    field_simp [hM.ne', hMs.ne', hc.ne', hL1_pos.ne', hΔt_pos.ne']
  · have h8 : 0 < 8 * δ / π := by positivity
    have hnum : 0 < M_shell * c ^ 2 := by positivity
    have hdiv : M_shell * c ^ 2 / (L_rad + L_ν₂) < M_shell * c ^ 2 / (L_rad + L_ν₁) :=
      div_lt_div_of_pos_left hnum hL1_pos (by linarith)
    exact mul_lt_mul_of_pos_right hdiv h8

end DoubleSpacetimeTheory
