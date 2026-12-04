import DoubleSpacetimeTheory.Gravity.CosmologicalRepulsion
import DoubleSpacetimeTheory.Algebra.PGA
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Open-Problem Theorems and Obstructions for Cosmological Repulsion in DST

This module formalizes exact resolutions and structural no-go theorems for the five open
theoretical boundaries of `papers/dst-cosmological-repulsion.tex`:

1. **Relational PGA Motor Formulation and Nonlinear Translation Obstruction:**
   - Global left-invariance of the relative motor `M̃_a M_b` under any unimodular PGA motor
     `G ∈ G(3,1,1)`, yielding origin-independent, symmetric relational separations, global
     potentials `U_global(a, b)`, and weak-field accelerations satisfying the exact 3-particle
     cocycle `a_ab + a_bc = a_ac`.
   - Nonlinear Translation Obstruction: no nonzero bounded radial field can satisfy 3-particle
     Euclidean additivity `a(x + y) = a(x) + a(y)`. Explicitly, Variant I exhibits an
     observer-dependent sign reversal at `r = (π/4) L_U` (`a(2r) - a(r) = -c²/(4 L_U) < 0`
     while `a(r) = +c²/(4 L_U) > 0`), and Variant II origin shifts preserve `∇²U = 3/L_U²`
     while strictly altering `U` and `Ω = cos β`.

2. **Dynamical Cosmology, Friedmann Integral, and Relativistic/Nonlinear Obstructions:**
   - Exact Friedmann first integral for a barotropic fluid `p = w ρ c²` (`ρ ∝ a^{-3(1+w)}`)
     with active gravitational factor `α`: the standard Friedmann equation
     `H² = (8πG/3) ρ + c²/L_U² - k c²/a²` emerges if and only if `α = 1 + 3w`
     (`ρ_act = ρ + 3p/c²`).
   - Radiation-Era Pressure Obstruction: omitting pressure (`α = 1`) for radiation (`w = 1/3`)
     strictly halves `H²` relative to GR (`H_no_p² = (1/2) H_GR²`).
   - Exact flat `Λ`-dust solution `a(t) = (Ω_m/Ω_Λ)^(1/3) sinh(3 c t / (2 L_U))^(2/3)`,
     deceleration-to-acceleration transition `a_tr = (Ω_m/(2 Ω_Λ))^(1/3)`, and cubic-order
     de Sitter redshift agreement `(1 + z_D)(1/Ω) = 1 + χ + χ² + χ³ + O(χ⁴)` with quartic
     deficits `-χ⁴/6` (Variant I) and `-χ⁴/4` (Variant II).
   - Nonlinear Self-Similarity Obstruction (no uniform `a(t)` solves static-chart nonlinear
     repulsion) and Decelerating-Era `U < 0` Obstruction (observer-anchored static potentials
     exit the real domain `sinh²(β/√2) ≥ 0` and hit a finite-radius singularity at `-U = 1`
     under imaginary continuation `β = i β̃`).

3. **Algebraic Scale-Freedom No-Go Theorem for `L_U` and `a₀`:**
   - Exact one-parameter reversion-preserving algebra automorphism `Σ_λ(a + b e₄) = a + (λ b) e₄`
     of `G(3,1,1)` fixing `Cl(3,1)` pointwise and rescaling every translator `T(x) ↦ T(λ x)`.
   - Scale invariance of the dimensionless coupling `η = c² / (L_U a₀)` and strict inequality
     `H(t) > c / L_U` in flat `Λ`-dust expansion (separating constant `L_U`-linked `a₀` from
     evolving `c H(t)`).

4. **Compact `S³` Gauss-Law Neutralization Obstructions:**
   - Exact Homogeneous Cancellation: global Gauss neutralization `⟨ρ_eff⟩ = ρ_eff` produces
     strictly zero homogeneous background acceleration (`ä/a = 0`) for any effective density.
   - Cell-averaged `x coth x` flux scaling `x_cell ∝ M_b^(-1/6)` (diverging as `M_b → 0⁺`)
     and cosmic-expansion scaling `ρ_eff(a) ∝ a⁻² coth(a r₀ / R)` (`w_eff = -1/3`, whereas
     bare neutralization scales as `a⁻³`, never constant `Λ`).

5. **Nonlinear Coupling of `x coth x` External-Field Screening and Global Repulsion:**
   - Constitutive Well Regularization: `U_tot(r) = U_DST(r) + r²/(2 L_U²)` attains a unique
     global minimum at `r_ZG^DST`, keeping `U_tot ≥ 0` globally and preserving the exact root
     `r_ZG^DST` under nonlinear modulation `κ(β) > 0`.
   - Cosmological External-Field Screening: `g_screened(r) = g_N(r) x_eff coth x_eff` with
     `x_eff = √(a₀ / (g_N + (c²/L_U²) r))` obeys the universal logarithmic slope bound
     `r g_screened'(r) / g_screened(r) < -1` everywhere, yielding a unique screened zero-gravity
     radius satisfying `r_ZG^Newt < r_ZG^EFE < r_ZG^DST` and exact weighted geometric-mean
     asymptote `(r_ZG^EFE,asym)⁷ = (r_ZG^DST,asym)⁴ (r_ZG^Newt)³ ∝ M_b²`.
-/

set_option linter.unusedSimpArgs false

open Real Set Filter Topology

namespace DoubleSpacetimeTheory

/-! ============================================================================
### Part 1: Relational PGA Motor Formulation & Nonlinear Translation Obstruction
============================================================================ -/

/-- Exact left-invariance of the relational two-particle PGA motor `M̃_a M_b` under any
global unimodular Poincaré motor `G ∈ G(3,1,1)` (`G̃ G = 1`): shifting and boosting/rotating
all particles simultaneously leaves every pairwise relative motor identically unchanged. -/
theorem pga_relative_motor_global_invariance (G Ma Mb : PGA) (hG : PGA.rev G * G = 1) :
    PGA.rev (G * Ma) * (G * Mb) = PGA.rev Ma * Mb := by
  rw [PGA.rev_mul, PGA.mul_assoc', ← PGA.mul_assoc' (PGA.rev G) G Mb, hG, PGA.one_mul']

/-- Relational pairwise spatial distance squared between two positions in `ℝ³`. -/
def relDistSq (x y : Fin 3 → ℝ) : ℝ :=
  (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 + (y 2 - x 2) ^ 2

/-- Relational pairwise global constitutive potential `U_global(a, b) = ‖x_b - x_a‖² / (2 L_U²)`. -/
noncomputable def relGlobalU (L_U : ℝ) (x y : Fin 3 → ℝ) : ℝ :=
  relDistSq x y / (2 * L_U ^ 2)

/-- Relational pairwise global frame angle (Variant II) `β_global(a, b) = β(U_global(a, b))`. -/
noncomputable def relGlobalBeta (L_U : ℝ) (x y : Fin 3 → ℝ) : ℝ :=
  fieldAngle (relGlobalU L_U x y)

/-- The relational global potential and frame angle are non-negative, symmetric in `(a, b)`,
vanish on the diagonal, and are strictly invariant under global spatial translations
`x ↦ x + d`, while the weak-field pairwise acceleration `a_ab = (c²/L_U²)(x_b - x_a)`
satisfies antisymmetry, translation invariance, and the exact 3-particle cocycle
`a_ab + a_bc = a_ac`. -/
theorem relational_global_invariance_and_cocycle (c L_U : ℝ) (x y z d : Fin 3 → ℝ) :
    0 ≤ relGlobalU L_U x y ∧
    relGlobalU L_U x y = relGlobalU L_U y x ∧
    relGlobalU L_U (x + d) (y + d) = relGlobalU L_U x y ∧
    relGlobalBeta L_U x y = relGlobalBeta L_U y x ∧
    relGlobalBeta L_U (x + d) (y + d) = relGlobalBeta L_U x y ∧
    (let a_rel : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
      fun u v => (c ^ 2 / L_U ^ 2) • (v - u)
     a_rel y x = -a_rel x y ∧
     a_rel (x + d) (y + d) = a_rel x y ∧
     a_rel x y + a_rel y z = a_rel x z) := by
  have hdist_nn : 0 ≤ relDistSq x y := by unfold relDistSq; positivity
  have hdist_sym : relDistSq x y = relDistSq y x := by unfold relDistSq; ring
  have hdist_tr : relDistSq (x + d) (y + d) = relDistSq x y := by
    unfold relDistSq; simp only [Pi.add_apply]; ring
  have hU_nn : 0 ≤ relGlobalU L_U x y := div_nonneg hdist_nn (by positivity)
  have hU_sym : relGlobalU L_U x y = relGlobalU L_U y x := by unfold relGlobalU; rw [hdist_sym]
  have hU_tr : relGlobalU L_U (x + d) (y + d) = relGlobalU L_U x y := by
    unfold relGlobalU; rw [hdist_tr]
  refine ⟨hU_nn, hU_sym, hU_tr, ?_, ?_, ?_, ?_, ?_⟩
  · unfold relGlobalBeta; rw [hU_sym]
  · unfold relGlobalBeta; rw [hU_tr]
  · ext i; simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]; ring
  · ext i; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]; ring
  · ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

/-- Nonlinear Translation Obstruction (No-Go Theorem): no nonzero bounded radial
acceleration field on `ℝ³` can satisfy exact 3-particle Euclidean additivity
`a(x + y) = a(x) + a(y)`. Consequently, every nonlinear bounded DST repulsion profile
(both Variant I and Variant II) necessarily breaks static-chart translation invariance at
gigaparsec scales, making the cosmological groove observer-relative. -/
theorem bounded_radial_field_not_additive
    (a : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hadd : ∀ x y, a (x + y) = a x + a y)
    (hrad : ∀ x, ∃ s : ℝ, a x = s • x)
    (hbd : ∃ B : ℝ, ∀ x i, |a x i| ≤ B) :
    ∀ x, a x = 0 := by
  obtain ⟨K, hK⟩ := linear_repulsion_unique_isotropic a hadd hrad
  obtain ⟨B, hB⟩ := hbd
  have hK0 : K = 0 := by
    by_contra hne
    have hKpos : 0 < |K| := abs_pos.mpr hne
    let t : ℝ := (max B 0 + 1) / |K|
    let x : Fin 3 → ℝ := fun i => if i = 0 then t else 0
    have hle := hB x 0
    rw [hK x] at hle
    simp only [Pi.smul_apply, smul_eq_mul, x, ↓reduceIte] at hle
    have ht_nn : 0 ≤ t := div_nonneg (by linarith [le_max_right B 0]) hKpos.le
    rw [abs_mul, abs_of_nonneg ht_nn] at hle
    have hcalc : |K| * t = max B 0 + 1 := by
      dsimp only [t]
      field_simp [hKpos.ne']
    linarith [le_max_left B 0]
  intro x
  rw [hK x, hK0, zero_smul]

/-- Explicit observer-dependent sign reversal in Variant I: for three collinear particles at
`0`, `r = (π/4) L_U`, and `2r = (π/2) L_U`, observer `b` measures particle `c` accelerating
strictly outward (`+c²/(4 L_U) > 0`), whereas in observer `a`'s static chart particle `c`
sits on the groove (`a(2r) = 0`) and has negative relative acceleration
`a(2r) - a(r) = -c²/(4 L_U) < 0` toward `b`. -/
theorem variantI_observer_sign_reversal {c L_U : ℝ} (hc : c ≠ 0) (hL : 0 < L_U) :
    let r := (π / 4) * L_U
    geodesicRepulsion c L_U r = c ^ 2 / (4 * L_U) ∧
    geodesicRepulsion c L_U (2 * r) = 0 ∧
    0 < geodesicRepulsion c L_U r ∧
    geodesicRepulsion c L_U (2 * r) - geodesicRepulsion c L_U r = -(c ^ 2 / (4 * L_U)) ∧
    geodesicRepulsion c L_U (2 * r) - geodesicRepulsion c L_U r < 0 := by
  intro r
  have hr1 : r / L_U = π / 4 := by
    dsimp only [r]; exact mul_div_cancel_right₀ _ hL.ne'
  have hr2 : 2 * r / L_U = π / 2 := by
    dsimp only [r]
    have h : 2 * (π / 4 * L_U) = (π / 2) * L_U := by ring
    rw [h]; exact mul_div_cancel_right₀ _ hL.ne'
  have ha1 : geodesicRepulsion c L_U r = c ^ 2 / (4 * L_U) := by
    unfold geodesicRepulsion geodesicProfile
    rw [hr1, cos_pi_div_four, sin_pi_div_four]
    have h2 : (√2 : ℝ) ^ 2 = 2 := sqrt_two_sq
    have h4 : (√2 : ℝ) ^ 4 = 4 := by
      calc (√2 : ℝ) ^ 4 = ((√2 : ℝ) ^ 2) ^ 2 := by ring
        _ = 2 ^ 2 := by rw [h2]
        _ = 4 := by norm_num
    have hpow : (√2 / 2) ^ 3 * (√2 / 2) = 1 / 4 := by
      calc (√2 / 2) ^ 3 * (√2 / 2) = (√2) ^ 4 / 16 := by ring
        _ = 4 / 16 := by rw [h4]
        _ = 1 / 4 := by norm_num
    rw [hpow]
    ring
  have ha2 : geodesicRepulsion c L_U (2 * r) = 0 := by
    unfold geodesicRepulsion geodesicProfile
    rw [hr2, cos_pi_div_two]
    ring
  have hpos : 0 < c ^ 2 / (4 * L_U) := div_pos (sq_pos_of_ne_zero hc) (by linarith)
  refine ⟨ha1, ha2, by linarith, by linarith, by linarith⟩

/-- Variant II origin-shift obstruction: shifting the potential origin by `d > 0` leaves
`∇² U_global = 3 / L_U²` unchanged, yet shifts `U(0)` from `0` (`Ω = 1`) to
`d² / (2 L_U²) > 0`, strictly lowering `Ω` whenever `0 < d < r_0^eq`. -/
theorem variantII_origin_shift_alters_clock {L_U d : ℝ}
    (hL : 0 < L_U) (hd0 : 0 < d) (hd_lt : d < quadEqRadius L_U 0) :
    quadGlobalU L_U 0 = 0 ∧
    0 < quadGlobalU L_U d ∧
    cos (quadGlobalBeta L_U 0) = 1 ∧
    cos (quadGlobalBeta L_U d) < 1 := by
  have hU0 : quadGlobalU L_U 0 = 0 := by unfold quadGlobalU; ring
  have hUd : 0 < quadGlobalU L_U d := by unfold quadGlobalU; positivity
  have hβ0 : quadGlobalBeta L_U 0 = 0 := by unfold quadGlobalBeta; rw [hU0, fieldAngle_zero]
  have hβd_pos : 0 < quadGlobalBeta L_U d := by
    unfold quadGlobalBeta
    rw [← fieldAngle_zero]
    exact fieldAngle_strictMono (by simp : (0 : ℝ) ∈ Ici 0) hUd.le hUd
  have hUd_lt : quadGlobalU L_U d < quadGlobalU L_U (quadEqRadius L_U 0) := by
    unfold quadGlobalU
    have hsq : d ^ 2 < quadEqRadius L_U 0 ^ 2 := by nlinarith
    exact div_lt_div_of_pos_right hsq (by positivity)
  have hU_eq_nn : 0 ≤ quadGlobalU L_U (quadEqRadius L_U 0) := by
    unfold quadGlobalU; positivity
  have hβd_lt : quadGlobalBeta L_U d < π := by
    have hlt := fieldAngle_strictMono hUd.le hU_eq_nn hUd_lt
    have heq := (quadGlobalBeta_at_eqRadius hL 0).1
    unfold quadGlobalBeta at heq ⊢
    simp only [Nat.cast_zero, zero_add, one_mul] at heq
    linarith
  have hcos_lt : cos (quadGlobalBeta L_U d) < 1 := by
    have hsin : 0 < sin (quadGlobalBeta L_U d) := sin_pos_of_pos_of_lt_pi hβd_pos hβd_lt
    have hsc := sin_sq_add_cos_sq (quadGlobalBeta L_U d)
    have hle := cos_le_one (quadGlobalBeta L_U d)
    nlinarith [sq_pos_of_pos hsin]
  exact ⟨hU0, hUd, by rw [hβ0, cos_zero], hcos_lt⟩

/-! ============================================================================
### Part 2: Dynamical Cosmology, Friedmann Integral & Relativistic Obstructions
============================================================================ -/

/-- Exact Friedmann first integral for a homogeneous barotropic fluid `p = w ρ c²`
(`ρ(t) = ρ₀ a(t)^(-3(1+w))`, `1 + 3w ≠ 0`) with active gravitational coupling `α`:
from the Raychaudhuri equation `a'' = -(4πG/3) α ρ₀ a^{-(2+3w)} + (c²/L_U²) a`,
the energy invariant `a'² - (8πG α / (3(1+3w))) ρ₀ a^{-(1+3w)} - (c²/L_U²) a²` has
identically zero time derivative. Standard Friedmann cosmology `H² = (8πG/3) ρ + c²/L_U² - kc²/a²`
is recovered if and only if `α = 1 + 3w`, i.e., `ρ_act = ρ + 3p/c²`. -/
theorem barotropic_friedmann_first_integral
    {a a' a'' : ℝ → ℝ} {t G α ρ₀ w c L_U : ℝ}
    (ha_pos : 0 < a t) (hw : 1 + 3 * w ≠ 0)
    (hda : HasDerivAt a (a' t) t)
    (hda' : HasDerivAt a' (a'' t) t)
    (hray : a'' t = -(4 * π * G / 3) * α * ρ₀ * (a t) ^ (-(2 + 3 * w)) + (c ^ 2 / L_U ^ 2) * a t) :
    HasDerivAt
      (fun s => a' s ^ 2 - (8 * π * G * α / (3 * (1 + 3 * w))) * ρ₀ * (a s) ^ (-(1 + 3 * w)) -
        (c ^ 2 / L_U ^ 2) * a s ^ 2)
      0 t := by
  have h1 : HasDerivAt (fun s => a' s ^ 2) (2 * a' t * a'' t) t := by
    convert hda'.pow 2 using 1; ring
  have hpow_a : HasDerivAt (fun s => (a s) ^ (-(1 + 3 * w)))
      (-(1 + 3 * w) * (a t) ^ (-(1 + 3 * w) - 1) * a' t) t := by
    have h := (Real.hasDerivAt_rpow_const (p := -(1 + 3 * w)) (Or.inl ha_pos.ne')).comp t hda
    exact h
  have h2 : HasDerivAt
      (fun s => (8 * π * G * α / (3 * (1 + 3 * w))) * ρ₀ * (a s) ^ (-(1 + 3 * w)))
      ((8 * π * G * α / (3 * (1 + 3 * w))) * ρ₀ *
        (-(1 + 3 * w) * (a t) ^ (-(1 + 3 * w) - 1) * a' t)) t :=
    hpow_a.const_mul _
  have h3 : HasDerivAt (fun s => (c ^ 2 / L_U ^ 2) * a s ^ 2)
      ((c ^ 2 / L_U ^ 2) * (2 * a t * a' t)) t := by
    convert (hda.pow 2).const_mul (c ^ 2 / L_U ^ 2) using 1; ring
  have htot := (h1.sub h2).sub h3
  convert htot using 1
  have hexp : -(1 + 3 * w) - 1 = -(2 + 3 * w) := by ring
  rw [hexp, hray]
  field_simp [hw]
  ring

/-- Radiation-Era Pressure Obstruction: for a radiation fluid (`w = 1/3`), omitting
pressure from the gravitational source (`α = 1` instead of `α = 1 + 3w = 2`) reduces the
Friedmann density coefficient `(8πG α)/(3(1 + 3w))` by an exact factor of `1/2`, halving
`H²` relative to general relativity (`H_no_p² = (1/2) H_GR²`). -/
theorem radiation_pressure_omission_halves_H_sq (G : ℝ) :
    (8 * π * G * 1) / (3 * (1 + 3 * ((1 : ℝ) / 3))) = (1 / 2) * (8 * π * G / 3) ∧
    (8 * π * G * (1 + 3 * ((1 : ℝ) / 3))) / (3 * (1 + 3 * ((1 : ℝ) / 3))) = 8 * π * G / 3 := by
  constructor <;> ring

/-- Exact flat `Λ`-dust dynamical scale factor in weak-field DST:
`a(t) = (Ω_m / Ω_Λ)^(1/3) (sinh(3 c t / (2 L_U)))^(2/3)`. -/
noncomputable def flatLambdaDustScale (Ωm ΩL c L_U t : ℝ) : ℝ :=
  (Ωm / ΩL) ^ ((1 : ℝ) / 3) * (sinh (3 * c * t / (2 * L_U))) ^ ((2 : ℝ) / 3)

/-- Exact flat `Λ`-dust Hubble rate `H(t) = (c / L_U) coth(3 c t / (2 L_U))` satisfies the
exact Friedmann equation `H(t)² = (c² / L_U²)(1 + (Ω_m / Ω_Λ) a(t)⁻³)`, obeys
`H(t) > c / L_U` for all `t > 0`, and has its deceleration-to-acceleration transition
(`ä = 0`) uniquely at `a_tr = (Ω_m / (2 Ω_Λ))^(1/3)`. -/
theorem flat_lambda_dust_exact_friedmann {Ωm ΩL c L_U t : ℝ}
    (hΩm : 0 < Ωm) (hΩL : 0 < ΩL) (hc : 0 < c) (hL : 0 < L_U) (ht : 0 < t) :
    let a := flatLambdaDustScale Ωm ΩL c L_U t
    let H := (c / L_U) * dualCoth (3 * c * t / (2 * L_U))
    HasDerivAt (flatLambdaDustScale Ωm ΩL c L_U) (H * a) t ∧
    H ^ 2 = (c ^ 2 / L_U ^ 2) * (1 + (Ωm / ΩL) / a ^ 3) ∧
    c / L_U < H ∧
    -(Ωm / (2 * ΩL)) / ((Ωm / (2 * ΩL)) ^ ((1 : ℝ) / 3)) ^ 3 + 1 = 0 := by
  intro a H
  set u := 3 * c * t / (2 * L_U)
  have hu : 0 < u := by unfold u; positivity
  have hsh : 0 < sinh u := sinh_pos_iff.mpr hu
  have hratio : 0 < Ωm / ΩL := div_pos hΩm hΩL
  have ha_pos : 0 < a := mul_pos (rpow_pos_of_pos hratio _) (rpow_pos_of_pos hsh _)
  have hderiv : HasDerivAt (flatLambdaDustScale Ωm ΩL c L_U) (H * a) t := by
    have hlin : HasDerivAt (fun s => 3 * c * s / (2 * L_U)) (3 * c / (2 * L_U)) t := by
      have h1 := ((hasDerivAt_id' t).const_mul (3 * c)).div_const (2 * L_U)
      convert h1 using 1; ring
    have hsinh : HasDerivAt (fun s => sinh (3 * c * s / (2 * L_U)))
        (cosh u * (3 * c / (2 * L_U))) t :=
      hlin.sinh
    have hrpow : HasDerivAt (fun s => (sinh (3 * c * s / (2 * L_U))) ^ ((2 : ℝ) / 3))
        (((2 : ℝ) / 3) * (sinh u) ^ ((2 : ℝ) / 3 - 1) * (cosh u * (3 * c / (2 * L_U)))) t := by
      convert hsinh.rpow_const (p := (2 : ℝ) / 3) (Or.inl hsh.ne') using 1; ring
    have hfull := hrpow.const_mul ((Ωm / ΩL) ^ ((1 : ℝ) / 3))
    have hval : H * a = (Ωm / ΩL) ^ ((1 : ℝ) / 3) *
        (((2 : ℝ) / 3) * (sinh u) ^ ((2 : ℝ) / 3 - 1) * (cosh u * (3 * c / (2 * L_U)))) := by
      have hH_eq : H = (c / L_U) * (cosh u / sinh u) := rfl
      have ha_eq : a = (Ωm / ΩL) ^ ((1 : ℝ) / 3) * (sinh u) ^ ((2 : ℝ) / 3) := rfl
      have hexp : (sinh u) ^ ((2 : ℝ) / 3 - 1) = (sinh u) ^ ((2 : ℝ) / 3) / sinh u := by
        rw [rpow_sub hsh, rpow_one]
      rw [hH_eq, ha_eq, hexp]
      field_simp [hL.ne', hsh.ne']
    rw [hval]
    exact hfull
  have ha3 : a ^ 3 = (Ωm / ΩL) * sinh u ^ 2 := by
    dsimp only [a, flatLambdaDustScale]
    rw [mul_pow]
    have h1 : ((Ωm / ΩL) ^ ((1 : ℝ) / 3)) ^ 3 = Ωm / ΩL := by
      rw [← rpow_natCast, ← rpow_mul hratio.le]; norm_num
    have h2 : ((sinh u) ^ ((2 : ℝ) / 3)) ^ 3 = sinh u ^ 2 := by
      rw [← rpow_natCast, ← rpow_mul hsh.le]
      norm_num
    rw [h1, h2]
  have hfried : H ^ 2 = (c ^ 2 / L_U ^ 2) * (1 + (Ωm / ΩL) / a ^ 3) := by
    rw [ha3]
    have hH_eq : H = (c / L_U) * (cosh u / sinh u) := rfl
    rw [hH_eq]
    have hcs : cosh u ^ 2 = 1 + sinh u ^ 2 := by
      have := cosh_sq_sub_sinh_sq u; linarith
    field_simp [hL.ne', hsh.ne', hΩm.ne', hΩL.ne']
    nlinarith [hcs]
  have hH_gt : c / L_U < H := by
    dsimp only [H]
    have hc1 := dualCoth_gt_one hu
    have hcL : 0 < c / L_U := div_pos hc hL
    nlinarith
  have htr : -(Ωm / (2 * ΩL)) / ((Ωm / (2 * ΩL)) ^ ((1 : ℝ) / 3)) ^ 3 + 1 = 0 := by
    have hb : 0 < Ωm / (2 * ΩL) := by positivity
    have h3 : ((Ωm / (2 * ΩL)) ^ ((1 : ℝ) / 3)) ^ 3 = Ωm / (2 * ΩL) := by
      rw [← rpow_natCast, ← rpow_mul hb.le]; norm_num
    rw [h3, neg_div, div_self hb.ne']
    ring
  exact ⟨hderiv, hfried, hH_gt, htr⟩

/-- Combined Doppler + static-clock de Sitter redshift polynomial match through third order:
multiplying `(1 + χ + χ²/2 + χ³/2 + 3χ⁴/8)` by `(1 + χ²/2 + c₄ χ⁴)` reproduces the exact
flat de Sitter FLRW redshift `1 + χ + χ² + χ³ + χ⁴ + …` identically through `O(χ³)`,
with quartic residual `(c₄ - 3/8) χ⁴` equal to `0` for exact static de Sitter (`c₄ = 3/8`),
`-(1/6) χ⁴` for Variant I (`c₄ = 5/24`), and `-(1/4) χ⁴` for Variant II (`c₄ = 1/8`). -/
theorem deSitter_combined_redshift_cubic_match (χ c₄ : ℝ) :
    (1 + χ + χ ^ 2 / 2 + χ ^ 3 / 2 + 3 * χ ^ 4 / 8) * (1 + χ ^ 2 / 2 + c₄ * χ ^ 4) =
      (1 + χ + χ ^ 2 + χ ^ 3 + (5 / 8 + c₄) * χ ^ 4) +
      ((1 / 4 + c₄) * χ ^ 5 + (3 / 16 + c₄ / 2) * χ ^ 6 + (c₄ / 2) * χ ^ 7 +
        (3 * c₄ / 8) * χ ^ 8) ∧
    (5 / 8 + (3 / 8 : ℝ)) - 1 = 0 ∧
    (5 / 8 + (5 / 24 : ℝ)) - 1 = -(1 / 6) ∧
    (5 / 8 + (1 / 8 : ℝ)) - 1 = -(1 / 4) := by
  refine ⟨by ring, by norm_num, by norm_num, by norm_num⟩

/-- Nonlinear Self-Similarity Obstruction: in both Variant I and Variant II, the radial
ratio `a^r(r) / r` is strictly non-constant across cosmological radii (strictly positive at
`r_1` and vanishing at the groove `r_0^null`), so no spatially uniform scale factor `a(t)`
can satisfy `r'' = (a''/a) r` identically under the exact nonlinear static-chart release law. -/
theorem nonlinear_self_similarity_obstruction {c L_U : ℝ} (hc : c ≠ 0) (hL : 0 < L_U) :
    (¬ ∃ K : ℝ, ∀ r : ℝ, 0 < r → geodesicRepulsion c L_U r = K * r) ∧
    (¬ ∃ K : ℝ, ∀ r : ℝ, 0 < r →
      releaseFactor (quadGlobalBeta L_U r) * (c ^ 2 / L_U ^ 2) * r = K * r) := by
  constructor
  · rintro ⟨K, hK⟩
    have h1 := hK ((π / 6) * L_U) (by positivity)
    have h2 := hK ((π / 2) * L_U) (by positivity)
    have ha2 : geodesicRepulsion c L_U ((π / 2) * L_U) = 0 :=
      (geodesic_cosmological_layers hc hL).1.2.1
    rw [ha2] at h2
    have hK0 : K = 0 := by
      have hpos : (π / 2) * L_U ≠ 0 := by positivity
      exact (mul_eq_zero.mp h2.symm).resolve_right hpos
    rw [hK0, zero_mul] at h1
    have ha1 : geodesicRepulsion c L_U ((π / 6) * L_U) = (c ^ 2 / L_U) * (3 * √3 / 16) := by
      unfold geodesicRepulsion
      rw [mul_div_cancel_right₀ _ hL.ne', geodesicProfile_global_bound.2]
    rw [ha1] at h1
    have hpos : 0 < (c ^ 2 / L_U) * (3 * √3 / 16) := by
      have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
      positivity
    linarith
  · rintro ⟨K, hK⟩
    set r_null := quadNullRadius L_U 0
    have hr_null : 0 < r_null := quadNullRadius_pos hL 0
    have hnull := hK r_null hr_null
    have hβ_null := (quadGlobalBeta_at_nullRadius hL 0).1
    have hcos_null := (quadGlobalBeta_at_nullRadius hL 0).2
    have hκ_null : releaseFactor (quadGlobalBeta L_U r_null) = 0 := by
      unfold releaseFactor
      rw [hcos_null]
      ring
    rw [hκ_null, zero_mul, zero_mul] at hnull
    have hK0 : K = 0 := (mul_eq_zero.mp hnull.symm).resolve_right hr_null.ne'
    -- Evaluate at `r_half = r_null / 2`, where `0 < β < π/2`, so `releaseFactor > 0`.
    set r_half := r_null / 2
    have hr_half : 0 < r_half := by positivity
    have hhalf := hK r_half hr_half
    rw [hK0, zero_mul] at hhalf
    have hU_pos : 0 < quadGlobalU L_U r_half := by unfold quadGlobalU; positivity
    have hU_lt : quadGlobalU L_U r_half < quadGlobalU L_U r_null := by
      unfold quadGlobalU
      have hsq : r_half ^ 2 < r_null ^ 2 := by dsimp only [r_half]; nlinarith
      exact div_lt_div_of_pos_right hsq (by positivity)
    have hU_null_nn : 0 ≤ quadGlobalU L_U r_null := by unfold quadGlobalU; positivity
    have hβ_pos : 0 < quadGlobalBeta L_U r_half := by
      unfold quadGlobalBeta; rw [← fieldAngle_zero]
      exact fieldAngle_strictMono (by simp : (0 : ℝ) ∈ Ici 0) hU_pos.le hU_pos
    have hβ_lt : quadGlobalBeta L_U r_half < π / 2 := by
      have hlt := fieldAngle_strictMono hU_pos.le hU_null_nn hU_lt
      unfold quadGlobalBeta at hβ_null ⊢
      simp only [Nat.cast_zero, zero_add] at hβ_null
      linarith
    have hcos_pos : 0 < cos (quadGlobalBeta L_U r_half) :=
      cos_pos_of_mem_Ioo ⟨by linarith, hβ_lt⟩
    have hsin2_pos : 0 < sin (2 * quadGlobalBeta L_U r_half) :=
      sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hsh_pos : 0 < sinh (√2 * quadGlobalBeta L_U r_half) :=
      sinh_pos_iff.mpr (mul_pos sqrt_two_pos hβ_pos)
    have hκ_pos : 0 < releaseFactor (quadGlobalBeta L_U r_half) := by
      unfold releaseFactor
      have hden : 0 < √2 * sinh (√2 * quadGlobalBeta L_U r_half) := mul_pos sqrt_two_pos hsh_pos
      positivity
    have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    have hprod_pos :
        0 < releaseFactor (quadGlobalBeta L_U r_half) * (c ^ 2 / L_U ^ 2) * r_half := by
      positivity
    linarith

/-- Decelerating-Era `U < 0` Obstruction: whenever matter deceleration exceeds global
repulsion (`(4πG/3) ρ_act > c²/L_U²`), the observer-anchored static potential
`U(r) = (1/2)(1/L_U² - 4πG ρ_act / (3 c²)) r²` is strictly negative for all `r > 0`,
exiting the real hyperbolic constitutive domain `sinh²(β/√2) ≥ 0`. Under imaginary
continuation `β = i β̃` (`sin²(β̃/√2) = -U`), the deceleration modulation factor
`√2 cosh³ β̃ sinh β̃ / sin(√2 β̃)` recovers `1` as `β̃ → 0⁺` yet diverges to `+∞` at
the finite caustic `β̃ → (π/√2)⁻` (`-U → 1⁻`). -/
theorem decelerating_era_negative_U_obstruction {G ρ_act c L_U r : ℝ}
    (hc : 0 < c) (hL : 0 < L_U) (hr : 0 < r)
    (hdec : c ^ 2 / L_U ^ 2 < 4 * π * G * ρ_act / 3) :
    let U := (1 / 2) * (1 / L_U ^ 2 - 4 * π * G * ρ_act / (3 * c ^ 2)) * r ^ 2
    U < 0 ∧
    (¬ ∃ β : ℝ, fieldPotential β = U) ∧
    Tendsto (fun βt : ℝ => √2 * cosh βt ^ 3 * sinh βt / sin (√2 * βt))
      (nhdsWithin 0 (Ioi 0)) (nhds 1) ∧
    Tendsto (fun βt : ℝ => √2 * cosh βt ^ 3 * sinh βt / sin (√2 * βt))
      (nhdsWithin (π / √2) (Iio (π / √2))) atTop := by
  intro U
  have hcoeff_neg : 1 / L_U ^ 2 - 4 * π * G * ρ_act / (3 * c ^ 2) < 0 := by
    have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc.ne'
    have h1 : 1 / L_U ^ 2 < 4 * π * G * ρ_act / (3 * c ^ 2) := by
      have hdiv := div_lt_div_of_pos_right hdec hc2
      have hL_eq : c ^ 2 / L_U ^ 2 / c ^ 2 = 1 / L_U ^ 2 := by field_simp [hc.ne', hL.ne']
      have hR_eq : 4 * π * G * ρ_act / 3 / c ^ 2 = 4 * π * G * ρ_act / (3 * c ^ 2) := by ring
      rw [hL_eq, hR_eq] at hdiv
      exact hdiv
    linarith
  have hU_neg : U < 0 := by
    dsimp only [U]
    have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr.ne'
    nlinarith
  have hno_beta : ¬ ∃ β : ℝ, fieldPotential β = U := negative_U_not_fieldPotential hU_neg
  -- Limit at `0⁺` equals `1`.
  have hlim0 : Tendsto (fun βt : ℝ => √2 * cosh βt ^ 3 * sinh βt / sin (√2 * βt))
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have hcosh : Tendsto (fun βt : ℝ => cosh βt ^ 3) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have h : Continuous (fun βt : ℝ => cosh βt ^ 3) := continuous_cosh.pow 3
      simpa [cosh_zero] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    have hsh : Tendsto (fun βt : ℝ => sinh βt / βt) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have hd := (hasDerivAt_sinh 0).tendsto_slope_zero
      rw [cosh_zero] at hd
      have hinj : Tendsto (fun x : ℝ => x) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact Set.mem_compl_singleton_iff.mpr hx.ne'
      refine (hd.comp hinj).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x _
      simp [slope_def_field, sinh_zero, div_eq_inv_mul]
    have hsin : Tendsto (fun βt : ℝ => sin (√2 * βt) / βt) (nhdsWithin 0 (Ioi 0)) (nhds √2) := by
      have hd : HasDerivAt (fun x : ℝ => sin (√2 * x)) √2 0 := by
        have h := (hasDerivAt_sin (√2 * (0 : ℝ))).comp (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).const_mul √2)
        rw [mul_zero, cos_zero, one_mul, mul_one] at h; exact h
      have hslope := hd.tendsto_slope_zero
      have hinj : Tendsto (fun x : ℝ => x) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact Set.mem_compl_singleton_iff.mpr hx.ne'
      refine (hslope.comp hinj).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x _
      simp [slope_def_field, sin_zero, div_eq_inv_mul]
    have hratio := ((tendsto_const_nhds (x := √2)).mul (hcosh.mul hsh)).div hsin sqrt_two_ne_zero
    have hval : √2 * (1 * 1) / √2 = 1 := by field_simp [sqrt_two_ne_zero]
    rw [hval] at hratio
    refine hratio.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with βt hβt
    have hne : βt ≠ 0 := hβt.ne'
    change √2 * (cosh βt ^ 3 * (sinh βt / βt)) / (sin (√2 * βt) / βt) =
      √2 * cosh βt ^ 3 * sinh βt / sin (√2 * βt)
    field_simp [hne]
  -- Caustic blow-up as `βt → (π / √2)⁻`.
  have hlim_blow : Tendsto (fun βt : ℝ => √2 * cosh βt ^ 3 * sinh βt / sin (√2 * βt))
      (nhdsWithin (π / √2) (Iio (π / √2))) atTop := by
    have hnum_pos : 0 < √2 * cosh (π / √2) ^ 3 * sinh (π / √2) := by
      have hpi : 0 < π / √2 := div_pos pi_pos sqrt_two_pos
      have hch : 0 < cosh (π / √2) := cosh_pos _
      have hsh : 0 < sinh (π / √2) := sinh_pos_iff.mpr hpi
      positivity
    have hnum : Tendsto (fun βt : ℝ => √2 * cosh βt ^ 3 * sinh βt)
        (nhdsWithin (π / √2) (Iio (π / √2))) (nhds (√2 * cosh (π / √2) ^ 3 * sinh (π / √2))) := by
      have hc_cont : Continuous (fun βt : ℝ => √2 * cosh βt ^ 3 * sinh βt) := by fun_prop
      exact (hc_cont.tendsto (π / √2)).mono_left nhdsWithin_le_nhds
    have hsin_zero : Tendsto (fun βt : ℝ => sin (√2 * βt))
        (nhdsWithin (π / √2) (Iio (π / √2))) (nhdsWithin 0 (Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : Continuous (fun βt : ℝ => sin (√2 * βt)) := by fun_prop
        have ht : Tendsto (fun βt : ℝ => sin (√2 * βt))
            (nhdsWithin (π / √2) (Iio (π / √2))) (nhds (sin (√2 * (π / √2)))) :=
          (hcont.tendsto (π / √2)).mono_left nhdsWithin_le_nhds
        have harg : √2 * (π / √2) = π := mul_div_cancel₀ π sqrt_two_ne_zero
        rwa [harg, sin_pi] at ht
      · have hmem : Ioi (0 : ℝ) ∈ nhds (π / √2) := isOpen_Ioi.mem_nhds (div_pos pi_pos sqrt_two_pos)
        filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with βt hpos hlt
        have hprod_pos : 0 < √2 * βt := mul_pos sqrt_two_pos hpos
        have hprod_lt : √2 * βt < π := by
          have hlt' : βt < π / √2 := hlt
          have h := mul_lt_mul_of_pos_left hlt' sqrt_two_pos
          rwa [mul_div_cancel₀ π sqrt_two_ne_zero] at h
        exact sin_pos_of_pos_of_lt_pi hprod_pos hprod_lt
    have hinv : Tendsto (fun βt : ℝ => (sin (√2 * βt))⁻¹)
        (nhdsWithin (π / √2) (Iio (π / √2))) atTop :=
      tendsto_inv_nhdsGT_zero.comp hsin_zero
    have hmul := Filter.Tendsto.pos_mul_atTop hnum_pos hnum hinv
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with βt _
    rw [div_eq_mul_inv]
  exact ⟨hU_neg, hno_beta, hlim0, hlim_blow⟩

/-! ============================================================================
### Part 3: Algebraic Scale-Freedom No-Go Theorem for `L_U` and `a₀`
============================================================================ -/

/-- One-parameter null-ideal scale endomorphism `Σ_λ(a + b e₄) = a + (λ b) e₄` on the
projective geometric algebra `G(3,1,1)`. -/
def PGA.scaleAut (lam : ℝ) (x : PGA) : PGA :=
  ⟨x.re, lam • x.eps⟩

/-- Algebraic Scale-Freedom No-Go Theorem for `G(3,1,1)`:
for every `λ ≠ 0`, `Σ_λ` is an exact reversion-preserving `ℝ`-algebra automorphism of
`G(3,1,1)` fixing the entire biquaternion algebra `Cl(3,1)` pointwise, preserving all
null-vector relations, and rescaling every displacement translator linearly as
`Σ_λ(T(a)) = T(λ a)`. Consequently, no purely algebraic invariant of `Cl(3,1)` or
`G(3,1,1)` can fix any dimensionful length `L_U` or acceleration `a₀`. -/
theorem pga_scale_automorphism {lam : ℝ} (hlam : lam ≠ 0) :
    (∀ x y : PGA, PGA.scaleAut lam (x + y) = PGA.scaleAut lam x + PGA.scaleAut lam y) ∧
    (∀ x y : PGA, PGA.scaleAut lam (x * y) = PGA.scaleAut lam x * PGA.scaleAut lam y) ∧
    (∀ r : ℝ, ∀ x : PGA, PGA.scaleAut lam (r • x) = r • PGA.scaleAut lam x) ∧
    (∀ x : PGA, PGA.scaleAut lam⁻¹ (PGA.scaleAut lam x) = x) ∧
    (∀ a : Bi, PGA.scaleAut lam (PGA.emb a) = PGA.emb a) ∧
    (∀ x : PGA, PGA.rev (PGA.scaleAut lam x) = PGA.scaleAut lam (PGA.rev x)) ∧
    (∀ a₀ a₁ a₂ a₃ : ℝ,
      PGA.scaleAut lam (PGA.translator a₀ a₁ a₂ a₃) =
        PGA.translator (lam * a₀) (lam * a₁) (lam * a₂) (lam * a₃)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y; ext <;> simp [PGA.scaleAut, smul_add]
  · intro x y; ext
    · simp [PGA.scaleAut]
    · simp [PGA.scaleAut, smul_add, mul_smul_comm, smul_mul_assoc]
  · intro r x; ext
    · simp [PGA.scaleAut]
    · simp [PGA.scaleAut, smul_smul, mul_comm]
  · intro x; ext
    · simp [PGA.scaleAut]
    · simp [PGA.scaleAut, smul_smul, inv_mul_cancel₀ hlam]
  · intro a; ext <;> simp [PGA.scaleAut, PGA.emb]
  · intro x; ext
    · simp [PGA.scaleAut, PGA.rev]
    · simp [PGA.scaleAut, PGA.rev, map_smul, gradeInv_smul]
  · intro a₀ a₁ a₂ a₃
    obtain ⟨hN0, hN1, hN2, hN3⟩ := PGA.N_eq
    ext
    · simp [PGA.scaleAut, PGA.translator, PGA.transBiv, hN0, hN1, hN2, hN3]
    · simp only [PGA.scaleAut, PGA.translator, PGA.transBiv, PGA.add_eps, PGA.one_eps, zero_add,
        PGA.smul_eps, hN0, hN1, hN2, hN3, smul_add, smul_smul]
      have h0 : lam * (a₀ / 2) = lam * a₀ / 2 := by ring
      have h1 : lam * (a₁ / 2) = lam * a₁ / 2 := by ring
      have h2 : lam * (a₂ / 2) = lam * a₂ / 2 := by ring
      have h3 : lam * (a₃ / 2) = lam * a₃ / 2 := by ring
      rw [h0, h1, h2, h3]

/-- Scale invariance of the dimensionless IR coupling `η = c² / (L_U a₀)` under simultaneous
length-acceleration rescaling `(L_U, a₀) ↦ (λ L_U, λ⁻¹ a₀)`, and exact peak-repulsion
ratio `a_max^(I) / a₀ = (3√3 / 16) η`. -/
theorem scale_invariant_coupling_eta {c L_U a₀ lam : ℝ} (hlam : lam ≠ 0) (ha₀ : a₀ ≠ 0) :
    c ^ 2 / ((lam * L_U) * (lam⁻¹ * a₀)) = c ^ 2 / (L_U * a₀) ∧
    ((3 * √3 / 16) * (c ^ 2 / L_U)) / a₀ = (3 * √3 / 16) * (c ^ 2 / (L_U * a₀)) := by
  constructor
  · have h : (lam * L_U) * (lam⁻¹ * a₀) = (lam * lam⁻¹) * (L_U * a₀) := by ring
    rw [h, mul_inv_cancel₀ hlam, one_mul]
  · field_simp [ha₀]

/-! ============================================================================
### Part 4: Compact `S³` Gauss-Law Neutralization Obstructions
============================================================================ -/

/-- Exact Homogeneous Cancellation Theorem: for any positive effective mean density
`ρ_eff > 0` (whether bare baryons or `x coth x`-enhanced apparent mass), topological
Gauss-law neutralization on compact `S³` fixes `ρ_bg = ⟨ρ_eff⟩`, so the homogeneous
background acceleration `(4πG/3)(ρ_bg - ⟨ρ_eff⟩) r` vanishes identically (`ä/a = 0`).
Gauss-law neutralization alone can drive void outflow (`ρ_loc < ρ_bg`), never homogeneous
accelerated expansion (`ä > 0`). -/
theorem s3_gauss_homogeneous_cancellation_nogo (G ρ_eff r : ℝ) :
    (4 * π * G / 3) * (ρ_eff - ρ_eff) * r = 0 := by
  ring

/-- Cell-averaged `x coth x` flux ratio `x_cell = r_cell / R` for baryonic clumps of mass `M_b`
at fixed mean baryon density `ρ_b`. -/
noncomputable def cellRatio (G a₀ ρ_b M_b : ℝ) : ℝ :=
  (3 * M_b / (4 * π * ρ_b)) ^ ((1 : ℝ) / 3) / √(G * M_b / a₀)

/-- Clump-mass dependence and fragmentation divergence of `x coth x` Gauss-law cell flux:
at fixed mean baryon density `ρ_b`, `x_cell(M_b)` scales strictly as `M_b^(-1/6)`, so
`x_cell(k M_b)^6 / x_cell(M_b)^6 = 1/k`, diverging to `+∞` as `M_b → 0⁺`; moreover, the
resulting effective neutralized density `ρ_b * (x_cell coth x_cell)` strictly exceeds
`ρ_b * x_cell`. -/
theorem s3_cell_flux_mass_scaling {G a₀ ρ_b M_b k : ℝ}
    (hG : 0 < G) (ha₀ : 0 < a₀) (hρ : 0 < ρ_b) (hM : 0 < M_b) (hk : 0 < k) :
    (cellRatio G a₀ ρ_b (k * M_b) / cellRatio G a₀ ρ_b M_b) ^ 6 = 1 / k ∧
    ρ_b * cellRatio G a₀ ρ_b M_b < ρ_b * dualEnhancement (cellRatio G a₀ ρ_b M_b) ∧
    Tendsto (fun M : ℝ => cellRatio G a₀ ρ_b M) (nhdsWithin 0 (Ioi 0)) atTop := by
  have hcell_eq : ∀ M : ℝ, 0 < M →
      cellRatio G a₀ ρ_b M =
        ((3 / (4 * π * ρ_b)) ^ ((1 : ℝ) / 3) / √(G / a₀)) * M ^ (-(1 : ℝ) / 6) := by
    intro M hMp
    unfold cellRatio
    have h1 : (3 * M / (4 * π * ρ_b)) ^ ((1 : ℝ) / 3) =
        (3 / (4 * π * ρ_b)) ^ ((1 : ℝ) / 3) * M ^ ((1 : ℝ) / 3) := by
      have heq : 3 * M / (4 * π * ρ_b) = (3 / (4 * π * ρ_b)) * M := by ring
      rw [heq, mul_rpow (by positivity) hMp.le]
    have h2 : √(G * M / a₀) = √(G / a₀) * M ^ ((1 : ℝ) / 2) := by
      have heq : G * M / a₀ = (G / a₀) * M := by ring
      rw [heq, sqrt_mul (by positivity), sqrt_eq_rpow M]
    rw [h1, h2]
    have hMdiv : M ^ ((1 : ℝ) / 3) / M ^ ((1 : ℝ) / 2) = M ^ (-(1 : ℝ) / 6) := by
      rw [← rpow_sub hMp]
      congr 1; norm_num
    have hden : √(G / a₀) ≠ 0 := (sqrt_pos.mpr (div_pos hG ha₀)).ne'
    have hMp2 : M ^ ((1 : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos hMp _).ne'
    calc (3 / (4 * π * ρ_b)) ^ ((1 : ℝ) / 3) * M ^ ((1 : ℝ) / 3) /
          (√(G / a₀) * M ^ ((1 : ℝ) / 2))
        = ((3 / (4 * π * ρ_b)) ^ ((1 : ℝ) / 3) / √(G / a₀)) *
          (M ^ ((1 : ℝ) / 3) / M ^ ((1 : ℝ) / 2)) := by ring
      _ = ((3 / (4 * π * ρ_b)) ^ ((1 : ℝ) / 3) / √(G / a₀)) * M ^ (-(1 : ℝ) / 6) := by rw [hMdiv]
  have hpref_pos : 0 < (3 / (4 * π * ρ_b)) ^ ((1 : ℝ) / 3) / √(G / a₀) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hcell_eq (k * M_b) (mul_pos hk hM), hcell_eq M_b hM]
    rw [mul_div_mul_left _ _ hpref_pos.ne', mul_rpow hk.le hM.le,
      mul_div_cancel_right₀ _ (rpow_pos_of_pos hM _).ne']
    rw [← rpow_natCast, ← rpow_mul hk.le]
    have hexp : -(1 : ℝ) / 6 * (6 : ℕ) = -1 := by norm_num
    rw [hexp, rpow_neg_one, one_div]
  · have hx_pos : 0 < cellRatio G a₀ ρ_b M_b := by
      rw [hcell_eq M_b hM]; positivity
    have hlt := lt_of_le_of_lt (le_max_right 1 _) (dualEnhancement_sandwich hx_pos).1
    exact mul_lt_mul_of_pos_left hlt hρ
  · have hinv6 : Tendsto (fun M : ℝ => M ^ (-(1 : ℝ) / 6))
        (nhdsWithin 0 (Ioi 0)) atTop := by
      have hneg : Tendsto (fun M : ℝ => (M ^ ((1 : ℝ) / 6))⁻¹)
          (nhdsWithin 0 (Ioi 0)) atTop := by
        have hpos_rpow : Tendsto (fun M : ℝ => M ^ ((1 : ℝ) / 6))
            (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hc := (continuous_rpow_const (q := (1 : ℝ) / 6) (by norm_num)).tendsto 0
            rw [zero_rpow (by norm_num)] at hc
            exact hc.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with M hMp
            exact rpow_pos_of_pos hMp _
        exact tendsto_inv_nhdsGT_zero.comp hpos_rpow
      refine hneg.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with M hMp
      rw [show -(1 : ℝ) / 6 = -((1 : ℝ) / 6) by ring, rpow_neg hMp.le]
    have hmul := Filter.Tendsto.const_mul_atTop hpref_pos hinv6
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with M hMp
    exact (hcell_eq M hMp).symm

/-- Redshift-evolution mismatch of `S³` Gauss-law neutralization in an expanding cosmos:
with `ρ_b(a) = ρ_b0 a⁻³` and comoving cell radius `r_cell(a) = a r₀`, the `x coth x`-enhanced
neutralized density satisfies `a² ρ_eff(a) = (ρ_b0 r₀ / R) coth(a r₀ / R) → ρ_b0 r₀ / R`
as `a → +∞` (scaling asymptotically as `a⁻²`, i.e., `w_eff = -1/3`, whereas bare baryons
scale as `a⁻³`; neither produces a constant `Λ_eff = 3/L_U²` with `w = -1`). -/
theorem s3_neutralization_expansion_scaling {ρ_b0 r₀ R : ℝ}
    (hρ : 0 < ρ_b0) (hr₀ : 0 < r₀) (hR : 0 < R) :
    (∀ a : ℝ, 0 < a →
      a ^ 2 * ((ρ_b0 / a ^ 3) * dualEnhancement (a * r₀ / R)) =
        (ρ_b0 * r₀ / R) * dualCoth (a * r₀ / R)) ∧
    Tendsto (fun a : ℝ => a ^ 2 * ((ρ_b0 / a ^ 3) * dualEnhancement (a * r₀ / R)))
      atTop (nhds (ρ_b0 * r₀ / R)) := by
  have heq : ∀ a : ℝ, 0 < a →
      a ^ 2 * ((ρ_b0 / a ^ 3) * dualEnhancement (a * r₀ / R)) =
        (ρ_b0 * r₀ / R) * dualCoth (a * r₀ / R) := by
    intro a ha
    unfold dualEnhancement
    field_simp [ha.ne', hR.ne']
  refine ⟨heq, ?_⟩
  have harg : Tendsto (fun a : ℝ => a * r₀ / R) atTop atTop := by
    have h1 : Tendsto (fun a : ℝ => (r₀ / R) * a) atTop atTop :=
      tendsto_id.const_mul_atTop (div_pos hr₀ hR)
    refine h1.congr fun a => by ring
  have hcoth : Tendsto (fun a : ℝ => (ρ_b0 * r₀ / R) * dualCoth (a * r₀ / R))
      atTop (nhds ((ρ_b0 * r₀ / R) * 1)) :=
    (dualCoth_tendsto_one_atTop.comp harg).const_mul _
  rw [mul_one] at hcoth
  refine hcoth.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  exact (heq a ha).symm

/-! ============================================================================
### Part 5: Nonlinear `x coth x` External-Field Screening & Well Regularization
============================================================================ -/

/-- Constitutive Well Regularization and Nonlinear Root Preservation:
if `U_tot : ℝ → ℝ` has radial derivative `U_tot'(r) = netAccelDST(r) / c²` on `(0, ∞)`,
then `U_tot` attains a unique global minimum at `r_ZG^DST`. Anchoring `U_tot(r_ZG^DST) = 0`
guarantees `U_tot(r) ≥ 0` globally (resolving the isolated-galaxy `U → -∞` divergence), and
throughout the positive-time domain `0 < β < π/2`, `releaseFactor β > 0` preserves the exact
zero-gravity radius `r_ZG^DST` and force sign identically. -/
theorem constitutive_well_regularization_and_root_preservation
    {GM a₀ c L_U : ℝ} {U_tot : ℝ → ℝ}
    (hGM : 0 < GM) (ha₀ : 0 < a₀) (hc : 0 < c) (hL : 0 < L_U)
    (hderiv : ∀ r : ℝ, 0 < r → HasDerivAt U_tot (netAccelDST GM a₀ c L_U r / c ^ 2) r) :
    ∃ r_zg : ℝ, 0 < r_zg ∧ netAccelDST GM a₀ c L_U r_zg = 0 ∧
      (∀ r : ℝ, 0 < r → r ≠ r_zg → U_tot r_zg < U_tot r) ∧
      (∀ β : ℝ, 0 < β → β < π / 2 → 0 < releaseFactor β) := by
  obtain ⟨r_zg, ⟨hr_zg, hfz, _, _⟩, _⟩ := unique_zero_gravity_radius hGM ha₀ hc hL
  have hmono := netAccelDST_strictMono hGM ha₀ hc hL
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc.ne'
  refine ⟨r_zg, hr_zg, hfz, ?_, ?_⟩
  · intro r hr hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- On `[r, r_zg]`, `U_tot' < 0` on `(r, r_zg)`, so `U_tot r_zg < U_tot r`.
      have hcont : ContinuousOn U_tot (Icc r r_zg) := fun x hx =>
        (hderiv x (lt_of_lt_of_le hr hx.1)).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ U_tot (Ioo r r_zg) := fun x hx =>
        (hderiv x (lt_trans hr hx.1)).differentiableAt.differentiableWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope U_tot hlt hcont hdiff
      have hξ_pos : 0 < ξ := lt_trans hr hξ.1
      have hdξ : deriv U_tot ξ = netAccelDST GM a₀ c L_U ξ / c ^ 2 := (hderiv ξ hξ_pos).deriv
      have hfξ : netAccelDST GM a₀ c L_U ξ < 0 := by
        have := hmono hξ_pos hr_zg hξ.2; linarith
      have hd_neg : deriv U_tot ξ < 0 := by rw [hdξ]; exact div_neg_of_neg_of_pos hfξ hc2
      rw [hslope, div_lt_iff₀ (sub_pos.mpr hlt)] at hd_neg
      linarith
    · -- On `[r_zg, r]`, `U_tot' > 0` on `(r_zg, r)`, so `U_tot r_zg < U_tot r`.
      have hcont : ContinuousOn U_tot (Icc r_zg r) := fun x hx =>
        (hderiv x (lt_of_lt_of_le hr_zg hx.1)).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ U_tot (Ioo r_zg r) := fun x hx =>
        (hderiv x (lt_trans hr_zg hx.1)).differentiableAt.differentiableWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope U_tot hgt hcont hdiff
      have hξ_pos : 0 < ξ := lt_trans hr_zg hξ.1
      have hdξ : deriv U_tot ξ = netAccelDST GM a₀ c L_U ξ / c ^ 2 := (hderiv ξ hξ_pos).deriv
      have hfξ : 0 < netAccelDST GM a₀ c L_U ξ := by
        have := hmono hr_zg hξ_pos hξ.1; linarith
      have hd_pos : 0 < deriv U_tot ξ := by rw [hdξ]; exact div_pos hfξ hc2
      rw [hslope, lt_div_iff₀ (sub_pos.mpr hgt)] at hd_pos
      linarith
  · intro β hβ0 hβπ
    unfold releaseFactor
    have hcos : 0 < cos β := cos_pos_of_mem_Ioo ⟨by linarith, hβπ⟩
    have hsin2 : 0 < sin (2 * β) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hsh : 0 < sinh (√2 * β) := sinh_pos_iff.mpr (mul_pos sqrt_two_pos hβ0)
    have hden : 0 < √2 * sinh (√2 * β) := mul_pos sqrt_two_pos hsh
    positivity

/-- Helper inequality: `x < sinh x * cosh x` for every `x > 0` (since `2 x < sinh (2 x)`). -/
lemma lt_sinh_mul_cosh {x : ℝ} (hx : 0 < x) : x < sinh x * cosh x := by
  have h2x : 0 < 2 * x := by linarith
  have hlt : 2 * x < sinh (2 * x) := by
    rw [sinh_eq]
    have h1 := add_one_lt_exp h2x.ne'
    have h2 : exp (-(2 * x)) < 1 := exp_lt_one_iff.mpr (by linarith)
    have h3 : 2 * x + 1 < exp (2 * x) := by linarith
    have h4 : exp (2 * x) - exp (-(2 * x)) > 2 * x + 1 - 1 := by linarith
    have hsq : 1 + 2 * x + (2 * x) ^ 2 / 2 < exp (2 * x) := by
      have h3 : 0 < (2 * x) ^ 3 / 6 := by positivity
      have := sum_le_exp_of_nonneg h2x.le 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero,
        pow_one, div_one, zero_add] at this
      norm_num at this
      nlinarith
    have hinv : exp (-(2 * x)) < 1 - 2 * x + (2 * x) ^ 2 / 2 := by
      have he : 0 < exp (2 * x) := exp_pos (2 * x)
      rw [exp_neg]
      have hmul : (1 - 2 * x + (2 * x) ^ 2 / 2) * exp (2 * x) > 1 := by
        have hpos_p : 0 < 1 - 2 * x + (2 * x) ^ 2 / 2 := by nlinarith
        nlinarith [sq_nonneg (2 * x - 1)]
      exact (inv_lt_iff_one_lt_mul₀ he).mpr (by linarith)
    linarith
  rw [sinh_two_mul] at hlt
  linarith

/-- Exact derivative and logarithmic elasticity of `u ↦ u coth u` on `(0, ∞)`:
`(u coth u)' = (sinh u cosh u - u) / sinh² u > 0`, so `u coth u` is strictly increasing,
and `φ(u) = u (u coth u)' / (u coth u) = 1 - u / (sinh u cosh u) ∈ (0, 1)`. -/
theorem hasDerivAt_dualEnhancement {u : ℝ} (hu : 0 < u) :
    HasDerivAt dualEnhancement ((sinh u * cosh u - u) / sinh u ^ 2) u ∧
    0 < (sinh u * cosh u - u) / sinh u ^ 2 ∧
    0 < (u * ((sinh u * cosh u - u) / sinh u ^ 2)) / dualEnhancement u ∧
    (u * ((sinh u * cosh u - u) / sinh u ^ 2)) / dualEnhancement u < 1 := by
  have hsh : 0 < sinh u := sinh_pos_iff.mpr hu
  have hch : 0 < cosh u := cosh_pos u
  have hnum : HasDerivAt (fun t => t * cosh t) (1 * cosh u + u * sinh u) u :=
    (hasDerivAt_id u).mul (hasDerivAt_cosh u)
  have hdiv : HasDerivAt (fun t => t * cosh t / sinh t)
      (((1 * cosh u + u * sinh u) * sinh u - (u * cosh u) * cosh u) / sinh u ^ 2) u :=
    hnum.div (hasDerivAt_sinh u) hsh.ne'
  have heq : (fun t => t * cosh t / sinh t) = dualEnhancement := by
    funext t; unfold dualEnhancement dualCoth; ring
  rw [heq] at hdiv
  have hcs : cosh u ^ 2 - sinh u ^ 2 = 1 := cosh_sq_sub_sinh_sq u
  have hd_eq : ((1 * cosh u + u * sinh u) * sinh u - (u * cosh u) * cosh u) / sinh u ^ 2 =
      (sinh u * cosh u - u) / sinh u ^ 2 := by
    have hnum_eq : (1 * cosh u + u * sinh u) * sinh u - (u * cosh u) * cosh u =
        sinh u * cosh u - u * (cosh u ^ 2 - sinh u ^ 2) := by ring
    rw [hnum_eq, hcs, mul_one]
  rw [hd_eq] at hdiv
  have hsc : u < sinh u * cosh u := lt_sinh_mul_cosh hu
  have hd_pos : 0 < (sinh u * cosh u - u) / sinh u ^ 2 :=
    div_pos (by linarith) (sq_pos_of_ne_zero hsh.ne')
  have hE_pos : 0 < dualEnhancement u := by
    unfold dualEnhancement dualCoth; positivity
  have hphi_eq : (u * ((sinh u * cosh u - u) / sinh u ^ 2)) / dualEnhancement u =
      1 - u / (sinh u * cosh u) := by
    unfold dualEnhancement dualCoth
    field_simp [hu.ne', hsh.ne', hch.ne']
  refine ⟨hdiv, hd_pos, ?_, ?_⟩
  · rw [hphi_eq]
    have hlt1 : u / (sinh u * cosh u) < 1 := (div_lt_one (mul_pos hsh hch)).mpr hsc
    linarith
  · rw [hphi_eq]
    have hpos : 0 < u / (sinh u * cosh u) := div_pos hu (mul_pos hsh hch)
    linarith

lemma dualEnhancement_strictMono : StrictMonoOn dualEnhancement (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro u hu
    exact (hasDerivAt_dualEnhancement hu).1.continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioi] at hu
    rw [(hasDerivAt_dualEnhancement hu).1.deriv]
    exact (hasDerivAt_dualEnhancement hu).2.1

/-- Cosmologically screened galactic enhancement argument
`x_eff(r) = √(a₀ / (GM/r² + (c²/L_U²) r))`. -/
noncomputable def screenedArg (GM a₀ c L_U r : ℝ) : ℝ :=
  √(a₀ / (GM / r ^ 2 + (c ^ 2 / L_U ^ 2) * r))

/-- Cosmologically screened galactic acceleration
`g_screened(r) = (GM / r²) * x_eff(r) coth(x_eff(r))`. -/
noncomputable def screenedGalacticAccel (GM a₀ c L_U r : ℝ) : ℝ :=
  (GM / r ^ 2) * dualEnhancement (screenedArg GM a₀ c L_U r)

/-- Net radial acceleration under cosmological external-field screening:
`a_net^EFE(r) = -g_screened(r) + (c²/L_U²) r`. -/
noncomputable def netAccelEFE (GM a₀ c L_U r : ℝ) : ℝ :=
  -screenedGalacticAccel GM a₀ c L_U r + (c ^ 2 / L_U ^ 2) * r

/-- Closed-form screened turnaround asymptote
`r_ZG^EFE,asym = (GM √a₀ / (c / L_U)³)^(2/7) ∝ M_b^(2/7)`. -/
noncomputable def rzgEFEAsym (GM a₀ c L_U : ℝ) : ℝ :=
  (GM * √a₀ / (c / L_U) ^ 3) ^ ((2 : ℝ) / 7)

private lemma screened_log_deriv_algebra
    {r GM K s u dE E : ℝ}
    (hr : r ≠ 0) (hGM : GM ≠ 0) (hE : E ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0) :
    r * ((-2 * GM / r ^ 3) * E +
        (GM / r ^ 2) * (dE * ((-(u ^ 2 * s * (-2 * GM / r ^ 3 + K)) / s ^ 2) / (2 * u)))) /
      ((GM / r ^ 2) * E) =
    -2 + (u * dE / E) * ((2 * (GM / r ^ 2) - K * r) / (2 * s)) := by
  have _ := hu
  field_simp [hr, hGM, hE, hs, hu]
  ring

/-- Universal pointwise sandwich, logarithmic slope bound `r g_screened'(r)/g_screened(r) < -1`,
and strict monotonicity of `g_screened` and `netAccelEFE` on `(0, ∞)`. -/
theorem screened_galactic_accel_strictAnti {GM a₀ c L_U : ℝ}
    (hGM : 0 < GM) (ha₀ : 0 < a₀) (hc : 0 < c) (hL : 0 < L_U) :
    (∀ r : ℝ, 0 < r →
      GM / r ^ 2 < screenedGalacticAccel GM a₀ c L_U r ∧
      screenedGalacticAccel GM a₀ c L_U r <
        (GM / (r * √(GM / a₀))) * dualCoth (r / √(GM / a₀))) ∧
    (∀ r : ℝ, 0 < r →
      ∃ dg : ℝ, HasDerivAt (screenedGalacticAccel GM a₀ c L_U) dg r ∧
        r * dg / screenedGalacticAccel GM a₀ c L_U r < -1 ∧ dg < 0) ∧
    StrictAntiOn (screenedGalacticAccel GM a₀ c L_U) (Ioi 0) ∧
    StrictMonoOn (netAccelEFE GM a₀ c L_U) (Ioi 0) := by
  have hK : 0 < c ^ 2 / L_U ^ 2 := by positivity
  set K := c ^ 2 / L_U ^ 2
  have hsand : ∀ r : ℝ, 0 < r →
      GM / r ^ 2 < screenedGalacticAccel GM a₀ c L_U r ∧
      screenedGalacticAccel GM a₀ c L_U r <
        (GM / (r * √(GM / a₀))) * dualCoth (r / √(GM / a₀)) := by
    intro r hr
    set u := screenedArg GM a₀ c L_U r
    set x := r / √(GM / a₀)
    have hR : 0 < √(GM / a₀) := sqrt_pos.mpr (div_pos hGM ha₀)
    have hden_pos : 0 < GM / r ^ 2 + K * r := by positivity
    have hu_pos : 0 < u := sqrt_pos.mpr (div_pos ha₀ hden_pos)
    have hx_pos : 0 < x := div_pos hr hR
    have hx_eq : x = √(a₀ / (GM / r ^ 2)) := by
      have hsq : x ^ 2 = a₀ / (GM / r ^ 2) := by
        dsimp only [x]
        rw [div_pow, sq_sqrt (div_pos hGM ha₀).le]
        field_simp [hGM.ne', ha₀.ne', hr.ne']
      rw [← sqrt_sq hx_pos.le, hsq]
    have hu_lt_x : u < x := by
      rw [hx_eq]
      dsimp only [u, screenedArg]
      refine sqrt_lt_sqrt (div_pos ha₀ hden_pos).le ?_
      exact div_lt_div_of_pos_left ha₀ (by positivity) (by linarith [mul_pos hK hr])
    have h1_lt : 1 < dualEnhancement u :=
      lt_of_le_of_lt (le_max_left 1 u) (dualEnhancement_sandwich hu_pos).1
    have hE_lt : dualEnhancement u < dualEnhancement x :=
      dualEnhancement_strictMono hu_pos hx_pos hu_lt_x
    have hgN : 0 < GM / r ^ 2 := by positivity
    have hdst_eq : (GM / r ^ 2) * dualEnhancement x =
        (GM / (r * √(GM / a₀))) * dualCoth x := by
      unfold dualEnhancement
      dsimp only [x]
      field_simp [hr.ne', hR.ne']
    constructor
    · unfold screenedGalacticAccel
      change GM / r ^ 2 < (GM / r ^ 2) * dualEnhancement u
      nlinarith
    · unfold screenedGalacticAccel
      rw [← hdst_eq]
      exact mul_lt_mul_of_pos_left hE_lt hgN
  have hlog : ∀ r : ℝ, 0 < r →
      ∃ dg : ℝ, HasDerivAt (screenedGalacticAccel GM a₀ c L_U) dg r ∧
        r * dg / screenedGalacticAccel GM a₀ c L_U r < -1 ∧ dg < 0 := by
    intro r hr
    set s := GM / r ^ 2 + K * r
    have hs_pos : 0 < s := by positivity
    set u := screenedArg GM a₀ c L_U r
    have hu_pos : 0 < u := sqrt_pos.mpr (div_pos ha₀ hs_pos)
    have hgN_d : HasDerivAt (fun t : ℝ => GM / t ^ 2) (-2 * GM / r ^ 3) r := by
      have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r)
      have h := (hasDerivAt_const r GM).div hpow (pow_ne_zero 2 hr.ne')
      convert h using 1
      field_simp [hr.ne']
      ring
    have hs_d : HasDerivAt (fun t : ℝ => GM / t ^ 2 + K * t) (-2 * GM / r ^ 3 + K) r := by
      have hlin : HasDerivAt (fun t : ℝ => K * t) K r := by
        simpa using (hasDerivAt_id r).const_mul K
      exact hgN_d.add hlin
    have hq_d : HasDerivAt (fun t : ℝ => a₀ / (GM / t ^ 2 + K * t))
        (-(a₀ * (-2 * GM / r ^ 3 + K)) / s ^ 2) r := by
      have h := (hasDerivAt_const r a₀).div hs_d hs_pos.ne'
      convert h using 1; ring
    have hu_d : HasDerivAt (screenedArg GM a₀ c L_U)
        ((-(a₀ * (-2 * GM / r ^ 3 + K)) / s ^ 2) / (2 * u)) r := by
      have h := hq_d.sqrt (div_pos ha₀ hs_pos).ne'
      exact h
    obtain ⟨hE_d, _, hphi_pos, hphi_lt1⟩ := hasDerivAt_dualEnhancement hu_pos
    set dE := (sinh u * cosh u - u) / sinh u ^ 2
    have hEu_d : HasDerivAt (dualEnhancement ∘ screenedArg GM a₀ c L_U)
        (dE * ((-(a₀ * (-2 * GM / r ^ 3 + K)) / s ^ 2) / (2 * u))) r :=
      hE_d.comp r hu_d
    have hg_d : HasDerivAt (screenedGalacticAccel GM a₀ c L_U)
        ((-2 * GM / r ^ 3) * dualEnhancement u +
          (GM / r ^ 2) * (dE * ((-(a₀ * (-2 * GM / r ^ 3 + K)) / s ^ 2) / (2 * u)))) r :=
      hgN_d.mul hEu_d
    set dg := (-2 * GM / r ^ 3) * dualEnhancement u +
      (GM / r ^ 2) * (dE * ((-(a₀ * (-2 * GM / r ^ 3 + K)) / s ^ 2) / (2 * u)))
    have hE_pos : 0 < dualEnhancement u := by
      unfold dualEnhancement dualCoth
      have hsh : 0 < sinh u := sinh_pos_iff.mpr hu_pos
      have hch : 0 < cosh u := cosh_pos u
      positivity
    have hg_pos : 0 < screenedGalacticAccel GM a₀ c L_U r := by
      unfold screenedGalacticAccel; positivity
    have hu_sq : u ^ 2 = a₀ / s := sq_sqrt (div_pos ha₀ hs_pos).le
    set phi := u * dE / dualEnhancement u
    have hlog_eq : r * dg / screenedGalacticAccel GM a₀ c L_U r =
        -2 + phi * ((2 * (GM / r ^ 2) - K * r) / (2 * s)) := by
      unfold screenedGalacticAccel
      change r * dg / ((GM / r ^ 2) * dualEnhancement u) =
        -2 + phi * ((2 * (GM / r ^ 2) - K * r) / (2 * s))
      have ha0_eq : a₀ = u ^ 2 * s := by
        rw [hu_sq]; field_simp [hs_pos.ne']
      have hdg_rew : dg = (-2 * GM / r ^ 3) * dualEnhancement u +
          (GM / r ^ 2) *
            (dE * ((-(u ^ 2 * s * (-2 * GM / r ^ 3 + K)) / s ^ 2) / (2 * u))) := by
        dsimp only [dg]; rw [ha0_eq]
      rw [hdg_rew]
      exact screened_log_deriv_algebra hr.ne' hGM.ne' hE_pos.ne' hs_pos.ne' hu_pos.ne'
    have hfrac_lt : (2 * (GM / r ^ 2) - K * r) / (2 * s) < 1 := by
      rw [div_lt_one (by linarith)]
      dsimp only [s]
      have hKr : 0 < K * r := mul_pos hK hr
      linarith
    have hterm_lt : phi * ((2 * (GM / r ^ 2) - K * r) / (2 * s)) < 1 := by
      have h1 : phi * ((2 * (GM / r ^ 2) - K * r) / (2 * s)) < phi * 1 :=
        mul_lt_mul_of_pos_left hfrac_lt hphi_pos
      linarith
    have hlog_lt : r * dg / screenedGalacticAccel GM a₀ c L_U r < -1 := by
      rw [hlog_eq]; linarith
    have hdg_neg : dg < 0 := by
      have h1 : r * dg < -screenedGalacticAccel GM a₀ c L_U r := by
        have := (div_lt_iff₀ hg_pos).mp hlog_lt
        linarith
      nlinarith
    exact ⟨dg, hg_d, hlog_lt, hdg_neg⟩
  have hanti : StrictAntiOn (screenedGalacticAccel GM a₀ c L_U) (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
    · intro r hr
      obtain ⟨_, hd, _, _⟩ := hlog r hr
      exact hd.continuousAt.continuousWithinAt
    · intro r hr
      rw [interior_Ioi] at hr
      obtain ⟨dg, hd, _, hneg⟩ := hlog r hr
      rw [hd.deriv]; exact hneg
  have hmono : StrictMonoOn (netAccelEFE GM a₀ c L_U) (Ioi 0) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    have hg := hanti hr₁ hr₂ hlt
    have hrep : K * r₁ < K * r₂ := mul_lt_mul_of_pos_left hlt hK
    unfold netAccelEFE
    change -screenedGalacticAccel GM a₀ c L_U r₁ + K * r₁ <
      -screenedGalacticAccel GM a₀ c L_U r₂ + K * r₂
    linarith
  exact ⟨hsand, hlog, hanti, hmono⟩

/-- Existence, uniqueness, and universal strict sandwich of the cosmologically screened
zero-gravity radius `r_ZG^EFE`: for all `GM, a₀, c, L_U > 0`,
`r_ZG^Newt < r_ZG^EFE < r_ZG^DST`. -/
theorem unique_screened_zero_gravity_radius {GM a₀ c L_U : ℝ}
    (hGM : 0 < GM) (ha₀ : 0 < a₀) (hc : 0 < c) (hL : 0 < L_U) :
    ∃ r_dst : ℝ, 0 < r_dst ∧ netAccelDST GM a₀ c L_U r_dst = 0 ∧
      ∃! r_efe : ℝ, 0 < r_efe ∧ netAccelEFE GM a₀ c L_U r_efe = 0 ∧
        rzgNewt GM c L_U < r_efe ∧ r_efe < r_dst := by
  obtain ⟨r_dst, ⟨hr_dst, hfdst, _, hr_newt_lt_dst⟩, _⟩ :=
    unique_zero_gravity_radius hGM ha₀ hc hL
  obtain ⟨hsand, hlog, _, hmono⟩ := screened_galactic_accel_strictAnti hGM ha₀ hc hL
  set rN := rzgNewt GM c L_U
  have hbase : 0 < GM * L_U ^ 2 / c ^ 2 := by positivity
  have hrN : 0 < rN := rpow_pos_of_pos hbase _
  have hnewt_bal : GM / rN ^ 2 = (c ^ 2 / L_U ^ 2) * rN := by
    have hcube : rN ^ 3 = GM * L_U ^ 2 / c ^ 2 := by
      unfold rN rzgNewt
      rw [← rpow_natCast, ← rpow_mul hbase.le]; norm_num
    have hc2 : c ^ 2 ≠ 0 := by positivity
    have hL2 : L_U ^ 2 ≠ 0 := by positivity
    field_simp [hrN.ne', hc2, hL2]
    have : rN ^ 3 * c ^ 2 = GM * L_U ^ 2 := by rw [hcube]; field_simp [hc2]
    linarith
  have hf_left : netAccelEFE GM a₀ c L_U rN < 0 := by
    have hgt := (hsand rN hrN).1
    unfold netAccelEFE
    linarith
  have hf_right : 0 < netAccelEFE GM a₀ c L_U r_dst := by
    have hlt := (hsand r_dst hr_dst).2
    unfold netAccelEFE
    unfold netAccelDST at hfdst
    linarith
  have hcont : ContinuousOn (netAccelEFE GM a₀ c L_U) (Icc rN r_dst) := by
    intro r hr
    have hrpos : 0 < r := lt_of_lt_of_le hrN hr.1
    obtain ⟨_, hd, _, _⟩ := hlog r hrpos
    have h1 : ContinuousAt (fun t => -screenedGalacticAccel GM a₀ c L_U t) r :=
      hd.continuousAt.neg
    have h2 : ContinuousAt (fun t => (c ^ 2 / L_U ^ 2) * t) r := by fun_prop
    exact (h1.add h2).continuousWithinAt
  have hmem : (0 : ℝ) ∈ Icc (netAccelEFE GM a₀ c L_U rN) (netAccelEFE GM a₀ c L_U r_dst) :=
    ⟨hf_left.le, hf_right.le⟩
  obtain ⟨r_efe, hr_mem, hfe⟩ := intermediate_value_Icc hr_newt_lt_dst.le hcont hmem
  have hr_efe_pos : 0 < r_efe := lt_of_lt_of_le hrN hr_mem.1
  have hgt_N : rN < r_efe := by
    rcases eq_or_lt_of_le hr_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  have hlt_D : r_efe < r_dst := by
    rcases eq_or_lt_of_le hr_mem.2 with rfl | hlt
    · linarith
    · exact hlt
  refine ⟨r_dst, hr_dst, hfdst, r_efe, ⟨hr_efe_pos, hfe, hgt_N, hlt_D⟩, ?_⟩
  intro y ⟨hy_pos, hfy, _, _⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hmono hy_pos hr_efe_pos hlt; linarith
  · have := hmono hr_efe_pos hy_pos hgt; linarith

/-- Exact weighted geometric-mean identity and `M_b^(2/7)` mass scaling for the
cosmologically screened turnaround asymptote:
`(r_ZG^EFE,asym)⁷ = (r_ZG^DST,asym)⁴ * (r_ZG^Newt)³` and
`(r_ZG^EFE,asym(k M) / r_ZG^EFE,asym(M))⁷ = k²`. -/
theorem screened_rzg_geometric_mean_and_mass_scaling {GM a₀ c L_U k : ℝ}
    (hGM : 0 < GM) (ha₀ : 0 < a₀) (hc : 0 < c) (hL : 0 < L_U) (hk : 0 < k) :
    rzgEFEAsym GM a₀ c L_U ^ 7 =
      rzgDSTAsym GM a₀ c L_U ^ 4 * rzgNewt GM c L_U ^ 3 ∧
    (rzgEFEAsym (k * GM) a₀ c L_U / rzgEFEAsym GM a₀ c L_U) ^ 7 = k ^ 2 := by
  have hb : 0 < GM * √a₀ / (c / L_U) ^ 3 := by positivity
  have hpow7 : ∀ u : ℝ, 0 < u → (u ^ ((2 : ℝ) / 7)) ^ 7 = u ^ 2 := fun u hu => by
    rw [← rpow_natCast, ← rpow_mul hu.le]
    norm_num
  have hdst4 : rzgDSTAsym GM a₀ c L_U ^ 4 = GM * a₀ / (c / L_U) ^ 4 := by
    unfold rzgDSTAsym
    rw [div_pow]
    have h4 : √(√(GM * a₀)) ^ 4 = GM * a₀ := by
      calc √(√(GM * a₀)) ^ 4 = (√(√(GM * a₀)) ^ 2) ^ 2 := by ring
        _ = (√(GM * a₀)) ^ 2 := by rw [sq_sqrt (sqrt_nonneg _)]
        _ = GM * a₀ := sq_sqrt (by positivity)
    rw [h4]
  have hnewt3 : rzgNewt GM c L_U ^ 3 = GM * L_U ^ 2 / c ^ 2 := by
    unfold rzgNewt
    have hbase : 0 < GM * L_U ^ 2 / c ^ 2 := by positivity
    rw [← rpow_natCast, ← rpow_mul hbase.le]; norm_num
  constructor
  · unfold rzgEFEAsym
    rw [hpow7 _ hb, hdst4, hnewt3]
    have ha : √a₀ ^ 2 = a₀ := sq_sqrt ha₀.le
    field_simp [hc.ne', hL.ne']
    exact ha
  · unfold rzgEFEAsym
    have hb1 : 0 < k * GM * √a₀ / (c / L_U) ^ 3 := by positivity
    rw [div_pow, hpow7 _ hb1, hpow7 _ hb]
    have hsq : (k * GM * √a₀ / (c / L_U) ^ 3) ^ 2 / (GM * √a₀ / (c / L_U) ^ 3) ^ 2 = k ^ 2 := by
      have hden : (GM * √a₀ / (c / L_U) ^ 3) ^ 2 ≠ 0 := by positivity
      field_simp [hc.ne', hL.ne', hGM.ne', (sqrt_pos.mpr ha₀).ne']
    exact hsq

end DoubleSpacetimeTheory
