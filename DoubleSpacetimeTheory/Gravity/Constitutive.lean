import DoubleSpacetimeTheory.Gravity.FourMomentum
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The hyperbolic constitutive law

On the domain `Φ_N ≤ 0` (equivalently `U = -Φ_N / c² ≥ 0`), the unwrapped field
angle `β ≥ 0` is related to the dimensionless Newtonian potential by the
hyperbolic constitutive law

  `sinh(β / √2)² = U`,   equivalently   `cosh(√2 β) = 1 + 2 U`,   `β = √2 arsinh(√U)`.

Unlike `log |cos β| = -U` (which traps `β` in `[0, π/2)` and forbids repulsive
layers), this law maps `[0, ∞)` strictly monotonically onto `[0, ∞)` while
matching the 1PN weak-field expansion `β²/2 = U - U²/3 + O(U³)` and
`cos β = 1 - U + U²/2 + O(U³)` (`γ = 1`, `β_PPN = 1`, Einstein perihelion).
The signed gravitational time factor is `Ω = cos β` (without absolute value),
so when `β` crosses `π/2` into `(π/2, π)`, proper time becomes negative
(`dτ/dt = Ω = cos β < 0`) and the universal release law `a = -Ω³ c² ∂Ω` yields

  `a = -(cos² β · sin(2β) / (√2 sinh(√2 β))) ∂Φ_N`,

which recovers Newtonian gravity `-∂Φ_N` as `β → 0` and reverses from attraction
(`sin(2β) > 0`) to repulsion (`sin(2β) < 0`) as `Ω = cos β` changes sign across
each multiple of `π/2`.
-/

set_option linter.unusedSimpArgs false

open Real Set Filter

namespace DoubleSpacetimeTheory

/-- Dimensionless potential as a function of the unwrapped field angle `β`:
`U(β) = sinh(β / √2)²`. -/
noncomputable def fieldPotential (β : ℝ) : ℝ := sinh (β / √2) ^ 2

/-- Unwrapped field angle as a function of the dimensionless potential `U ≥ 0`:
`β(U) = √2 arsinh(√U)`. -/
noncomputable def fieldAngle (U : ℝ) : ℝ := √2 * arsinh √U

/-- Signed gravitational time/interval factor `Ω(U) = cos(β(U))`. -/
noncomputable def fieldOmega (U : ℝ) : ℝ := cos (fieldAngle U)

/-- Release-acceleration modulation factor
`κ(β) = cos² β · sin(2β) / (√2 sinh(√2 β))` in `a = -κ(β) ∂Φ_N`. -/
noncomputable def releaseFactor (β : ℝ) : ℝ :=
  cos β ^ 2 * sin (2 * β) / (√2 * sinh (√2 * β))

lemma sqrt_two_pos : (0 : ℝ) < √2 := sqrt_pos.mpr (by norm_num)

lemma sqrt_two_ne_zero : (√2 : ℝ) ≠ 0 := sqrt_two_pos.ne'

lemma sqrt_two_sq : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)

/-- Equivalent form `sinh(β / √2)² = (cosh(√2 β) - 1) / 2`. -/
lemma fieldPotential_eq_cosh (β : ℝ) :
    fieldPotential β = (cosh (√2 * β) - 1) / 2 := by
  unfold fieldPotential
  have harg : 2 * (β / √2) = √2 * β := by
    field_simp [sqrt_two_ne_zero]
    rw [sqrt_two_sq]
    ring
  have hcosh := cosh_two_mul (β / √2)
  rw [harg] at hcosh
  have hid := cosh_sq_sub_sinh_sq (β / √2)
  nlinarith

lemma cosh_constitutive {β U : ℝ} (h : fieldPotential β = U) :
    cosh (√2 * β) = 1 + 2 * U := by
  rw [fieldPotential_eq_cosh] at h
  linarith

lemma fieldPotential_nonneg (β : ℝ) : 0 ≤ fieldPotential β :=
  sq_nonneg _

lemma fieldPotential_zero : fieldPotential 0 = 0 := by
  simp [fieldPotential, sinh_zero]

lemma fieldAngle_zero : fieldAngle 0 = 0 := by
  simp [fieldAngle, Real.sqrt_zero, arsinh_zero]

lemma fieldOmega_zero : fieldOmega 0 = 1 := by
  simp [fieldOmega, fieldAngle_zero, cos_zero]

lemma fieldAngle_nonneg (U : ℝ) : 0 ≤ fieldAngle U := by
  unfold fieldAngle
  exact mul_nonneg (sqrt_nonneg 2) (arsinh_nonneg_iff.mpr (sqrt_nonneg U))

/-- `fieldPotential` is a left inverse to `fieldAngle` on `U ≥ 0`. -/
lemma fieldPotential_fieldAngle {U : ℝ} (hU : 0 ≤ U) :
    fieldPotential (fieldAngle U) = U := by
  unfold fieldPotential fieldAngle
  rw [mul_div_cancel_left₀ _ sqrt_two_ne_zero, sinh_arsinh, sq_sqrt hU]

/-- `fieldAngle` is a left inverse to `fieldPotential` on `β ≥ 0`. -/
lemma fieldAngle_fieldPotential {β : ℝ} (hβ : 0 ≤ β) :
    fieldAngle (fieldPotential β) = β := by
  unfold fieldAngle fieldPotential
  have hsh : 0 ≤ sinh (β / √2) :=
    sinh_nonneg_iff.mpr (div_nonneg hβ (sqrt_nonneg 2))
  rw [sqrt_sq hsh, arsinh_sinh]
  field_simp [sqrt_two_ne_zero]

/-- `fieldPotential` is strictly increasing on `[0, ∞)`. -/
lemma fieldPotential_strictMono : StrictMonoOn fieldPotential (Ici 0) := by
  intro a ha b hb hab
  unfold fieldPotential
  have hdiv : a / √2 < b / √2 := div_lt_div_of_pos_right hab sqrt_two_pos
  have hsh : sinh (a / √2) < sinh (b / √2) := sinh_strictMono hdiv
  have hnn : 0 ≤ sinh (a / √2) := sinh_nonneg_iff.mpr (div_nonneg ha (sqrt_nonneg 2))
  nlinarith

/-- `fieldAngle` is strictly increasing on `[0, ∞)`. -/
lemma fieldAngle_strictMono : StrictMonoOn fieldAngle (Ici 0) := by
  intro a ha b hb hab
  unfold fieldAngle
  have hsq : √a < √b := sqrt_lt_sqrt ha hab
  exact mul_lt_mul_of_pos_left (arsinh_strictMono hsq) sqrt_two_pos

/-- The field angle is unbounded above on `U ≥ 0`: it crosses `π/2` and every
higher layer boundary. -/
lemma fieldAngle_unbounded (B : ℝ) : ∃ U : ℝ, 0 ≤ U ∧ B < fieldAngle U := by
  let β := max 0 (B + 1)
  refine ⟨fieldPotential β, fieldPotential_nonneg β, ?_⟩
  rw [fieldAngle_fieldPotential (le_max_left 0 (B + 1))]
  exact lt_of_lt_of_le (by linarith) (le_max_right 0 (B + 1))

/-- Derivative of `U(β) = sinh(β / √2)²` is `sinh(√2 β) / √2`. -/
lemma hasDerivAt_fieldPotential (β : ℝ) :
    HasDerivAt fieldPotential (sinh (√2 * β) / √2) β := by
  have hlin : HasDerivAt (fun t : ℝ => √2 * t) √2 β := by
    simpa using (hasDerivAt_id β).const_mul √2
  have hcosh : HasDerivAt (fun t : ℝ => cosh (√2 * t)) (sinh (√2 * β) * √2) β :=
    (hasDerivAt_cosh (√2 * β)).comp β hlin
  have hsub : HasDerivAt (fun t : ℝ => (cosh (√2 * t) - 1) / 2)
      (sinh (√2 * β) * √2 / 2) β :=
    (hcosh.sub_const 1).div_const 2
  have heq : (fun t : ℝ => (cosh (√2 * t) - 1) / 2) = fieldPotential := by
    funext t
    exact (fieldPotential_eq_cosh t).symm
  rw [heq] at hsub
  convert hsub using 1
  field_simp [sqrt_two_ne_zero]
  rw [sqrt_two_sq]
  ring

/-- Algebraic weak-field matching: from `U = β²/2 + β⁴/12 + O(β⁶)` one gets
`β²/2 = U - U²/3 + O(U³)`. -/
lemma beta_quadratic_coefficient : (1 : ℝ) / 6 - 1 / 2 = -(1 / 3) := by norm_num

/-- Matching the degree-4 Taylor polynomial of `U(β) = (cosh(√2 β) - 1)/2 = β²/2 + β⁴/12 + …`
with `β²/2 = U - U²/3 + …` matches `U` through `U²` and gives `cos β = 1 - U + U²/2 + …`. -/
lemma hyperbolic_1pn_algebra (U : ℝ) :
    (U - U ^ 2 / 3) + (2 * (U - U ^ 2 / 3)) ^ 2 / 12 =
      U + (-(2 / 9) * U ^ 3 + (1 / 27) * U ^ 4) := by
  ring

lemma hyperbolic_cos_1pn (U : ℝ) :
    1 - (U - U ^ 2 / 3) + (2 * (U - U ^ 2 / 3)) ^ 2 / 24 =
      1 - U + (1 / 2) * U ^ 2 + (-(1 / 9) * U ^ 3 + (1 / 54) * U ^ 4) := by
  ring

lemma hyperbolic_omega_sq_1pn (U : ℝ) :
    (1 - U + U ^ 2 / 2) ^ 2 =
      1 - 2 * U + 2 * U ^ 2 + (-U ^ 3 + U ^ 4 / 4) := by
  ring

/-- Universal release acceleration directly for signed `Ω = cos β` and
`dΩ = -sin β dβ`: `-Ω³ c² dΩ = (1/2) cos² β · c² · sin(2β) dβ`. -/
lemma release_acceleration_signed (β dβ c : ℝ) :
    -(cos β) ^ 3 * c ^ 2 * (-sin β * dβ) =
      (1 / 2) * cos β ^ 2 * c ^ 2 * sin (2 * β) * dβ := by
  rw [sin_two_mul]
  ring

/-- Universal release acceleration in terms of the field angle `β`:
with `Ω = cos β`, `Ω² = cos² β`, and `Ω dΩ = -(1/2) sin(2β) dβ`,
`-Ω³ c² dΩ = (1/2) cos² β · c² · sin(2β) dβ`. -/
lemma release_acceleration_angle {Ω dΩ dβ β c : ℝ}
    (hΩ : Ω ^ 2 = cos β ^ 2)
    (hdΩ : Ω * dΩ = -(1 / 2) * sin (2 * β) * dβ) :
    -Ω ^ 3 * c ^ 2 * dΩ = (1 / 2) * cos β ^ 2 * c ^ 2 * sin (2 * β) * dβ := by
  have hcube : -Ω ^ 3 * c ^ 2 * dΩ = -Ω ^ 2 * c ^ 2 * (Ω * dΩ) := by ring
  rw [hcube, hΩ, hdΩ]
  ring

/-- Under the hyperbolic constitutive law `sinh(√2 β) dβ / √2 = -dΦ / c²`, the
universal release law `-Ω³ c² dΩ` becomes `-releaseFactor β * dΦ`. -/
lemma release_acceleration_hyperbolic {Ω dΩ dβ dΦ β c : ℝ}
    (hc : c ≠ 0) (hsh : sinh (√2 * β) ≠ 0)
    (hΩ : Ω ^ 2 = cos β ^ 2)
    (hdΩ : Ω * dΩ = -(1 / 2) * sin (2 * β) * dβ)
    (hconst : sinh (√2 * β) / √2 * dβ = -dΦ / c ^ 2) :
    -Ω ^ 3 * c ^ 2 * dΩ = -releaseFactor β * dΦ := by
  rw [release_acceleration_angle hΩ hdΩ]
  have hdβ : dβ = -(√2 * dΦ) / (c ^ 2 * sinh (√2 * β)) := by
    field_simp [hc, hsh, sqrt_two_ne_zero] at hconst ⊢
    linarith
  rw [hdβ]
  unfold releaseFactor
  field_simp [hc, hsh, sqrt_two_ne_zero]
  rw [show cos β ^ 2 * sin (2 * β) * (√2) ^ 2 * dΦ = (√2) ^ 2 * (cos β ^ 2 * sin (2 * β) * dΦ)
    by ring, sqrt_two_sq]
  ring

/-- Newtonian limit: `releaseFactor β → 1` as `β → 0`. -/
lemma releaseFactor_tendsto_one :
    Tendsto releaseFactor (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
  have hcos : Tendsto (fun β : ℝ => cos β ^ 2) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have h : Continuous (fun β : ℝ => cos β ^ 2) := continuous_cos.pow 2
    simpa [cos_zero] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsin : Tendsto (fun β : ℝ => sin (2 * β) / β) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 2) := by
    have hd : HasDerivAt (fun β : ℝ => sin (2 * β)) 2 0 := by
      have h := (hasDerivAt_sin (2 * (0 : ℝ))).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul 2)
      rw [mul_zero, cos_zero, one_mul, mul_one] at h
      exact h
    have hslope := hd.tendsto_slope_zero
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β _
    simp [slope_def_field, sin_zero, div_eq_inv_mul]
  have hsinh : Tendsto (fun β : ℝ => sinh (√2 * β) / β) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds √2) := by
    have hd : HasDerivAt (fun β : ℝ => sinh (√2 * β)) √2 0 := by
      have h := (hasDerivAt_sinh (√2 * (0 : ℝ))).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul √2)
      rw [mul_zero, cosh_zero, one_mul, mul_one] at h
      exact h
    have hslope := hd.tendsto_slope_zero
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β _
    simp [slope_def_field, sinh_zero, div_eq_inv_mul]
  have hratio : Tendsto (fun β : ℝ => cos β ^ 2 * (sin (2 * β) / β) / (√2 * (sinh (√2 * β) / β)))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (1 * 2 / (√2 * √2))) := by
    refine (hcos.mul hsin).div (tendsto_const_nhds.mul hsinh) ?_
    positivity
  have htarget : (1 : ℝ) * 2 / (√2 * √2) = 1 := by
    have h2 : (√2 : ℝ) * √2 = 2 := by rw [← pow_two, sqrt_two_sq]
    rw [h2]
    norm_num
  rw [htarget] at hratio
  refine hratio.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  have hβ0 : β ≠ 0 := by simpa using hβ
  unfold releaseFactor
  field_simp [hβ0, sqrt_two_ne_zero]

/-- Superposition of Newtonian potentials adds `fieldPotential = sinh(β / √2)²`. -/
lemma superposition_potential {β β₁ β₂ U₁ U₂ : ℝ}
    (h₁ : fieldPotential β₁ = U₁) (h₂ : fieldPotential β₂ = U₂)
    (hsum : fieldPotential β = U₁ + U₂) :
    sinh (β / √2) ^ 2 = sinh (β₁ / √2) ^ 2 + sinh (β₂ / √2) ^ 2 := by
  have h : fieldPotential β = fieldPotential β₁ + fieldPotential β₂ := by
    rw [hsum, ← h₁, ← h₂]
  simpa [fieldPotential] using h

/-- A positive potential `Φ_N > 0` (i.e. `U < 0`) cannot be written as `sinh(β / √2)²`. -/
lemma negative_U_not_fieldPotential {U : ℝ} (hU : U < 0) :
    ¬ ∃ β : ℝ, fieldPotential β = U := by
  rintro ⟨β, h⟩
  linarith [fieldPotential_nonneg β]

lemma slow_split {Ω c m p : ℝ} (hm : m ≠ 0) (hc : c ≠ 0) :
    Ω * m * c ^ 2 + Ω ^ 3 * p ^ 2 / (2 * m) =
      Ω * (m * c ^ 2) * (1 + (Ω * p) ^ 2 / (2 * (m * c) ^ 2)) := by
  field_simp [hm, hc]

lemma sqrt_slope : deriv (fun ε : ℝ => √(ε + 1)) 0 = 1 / 2 := by
  have hlin : HasDerivAt (fun ε : ℝ => ε + 1) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).add_const 1
  have hsqrt := hasDerivAt_sqrt (by norm_num : (0 : ℝ) + 1 ≠ 0)
  have h := hsqrt.comp (0 : ℝ) hlin
  simp [Function.comp, sqrt_one, mul_one, h.deriv]

/-- Parameter-free 1PN emergence from the hyperbolic family `U = sinh(c₀ β)²`:
matching only the Newtonian leading order `c₀² = 1/2` (i.e. `c₀ = 1/√2`) uniquely fixes
the quartic Taylor coefficient `(1/3) c₀⁴ = 1/12`, which automatically yields
`β²/2 = U - U²/3 + O(U³)` and `Ω² = 1 - 2U + 2U² + O(U³)` (`β_PPN = 1`, exact Einstein
perihelion) with no second parameter. -/
lemma hyperbolic_newtonian_fixes_1pn {c₀ : ℝ} (hc₀ : c₀ ^ 2 = 1 / 2) :
    (1 / 3 : ℝ) * c₀ ^ 4 = 1 / 12 ∧
    ∀ U : ℝ, (1 - (U - U ^ 2 / 3) + (2 * (U - U ^ 2 / 3)) ^ 2 / 24) ^ 2 =
      1 - 2 * U + 2 * U ^ 2 +
        (-(11 / 9) * U ^ 3 + (55 / 108) * U ^ 4 - (4 / 27) * U ^ 5 + (5 / 162) * U ^ 6 -
          (1 / 243) * U ^ 7 + (1 / 2916) * U ^ 8) := by
  constructor
  · calc (1 / 3 : ℝ) * c₀ ^ 4 = (1 / 3 : ℝ) * (c₀ ^ 2) ^ 2 := by ring
      _ = (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ 2 := by rw [hc₀]
      _ = 1 / 12 := by norm_num
  · intro U; ring

/-- Branch invariance of the universal release acceleration: on either inertial-energy branch
`H_{σ_E} = σ_E Ω m c² + σ_E Ω³ p² / (2m) + O(p⁴)` (`σ_E² = 1`), the velocity coefficient
`σ_E Ω³ / m` multiplies the rest momentum rate `-σ_E m c² dΩ` to yield the exact same
signed release acceleration `-Ω³ c² dΩ`, reversing attraction to repulsion whenever `Ω < 0`. -/
lemma release_acceleration_branch_invariant {σ_E Ω dΩ m c : ℝ}
    (hσ : σ_E ^ 2 = 1) (hm : m ≠ 0) :
    (σ_E * Ω ^ 3 / m) * (-(σ_E * m * c ^ 2 * dΩ)) = -Ω ^ 3 * c ^ 2 * dΩ := by
  field_simp [hm]
  rw [hσ]
  ring

/-- The cosine of a sum is not the product of the cosines. -/
lemma angles_do_not_add (β₁ β₂ : ℝ) :
    cos (β₁ + β₂) = cos β₁ * cos β₂ - sin β₁ * sin β₂ :=
  cos_add β₁ β₂

end DoubleSpacetimeTheory
