import DoubleSpacetimeTheory.Gravity.TorsionStar
import DoubleSpacetimeTheory.Quantum.DiracGravity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Rotating multilayer torsion stars in Double Spacetime Theory

This module formalizes the exact algebraic and analytic results for stationary,
axisymmetric rotating multilayer torsion stars on the flat ordinary chart:

1. **Oblate spheroidal potential and barrier topology**:
   - Exact equivalence with Kerr oblate spheroidal coordinates:
     `(√(r² + a²) sin θ)² + (r cos θ - i a)² = (r - i a cos θ)²`.
   - Polar-axis potential `U(0, z) = |z| / (z² + χ²)` as the real part of
     `1 / (|z| - i χ)`, bounded globally by `1 / (2 χ)` with equality at `|z| = χ`,
     and continuous with the equatorial disk `U(x < χ, 0) = 0`.
   - Exact equatorial time-reversal barrier `x_null(χ) = √(χ² + x_null(0)²)` and
     polar-axis barrier opening for `χ > x_null(0) / 2`, where `Ω(0, z) > 0`
     everywhere along the spin axis.
   - Bounded signed time factor `Ω ∈ [-1, 1]` and bounded effective potential
     `-c² / 4 ≤ -(c² / 4)(1 - Ω⁴) ≤ 0` across all spins, including super-extremal `χ > 1`.

2. **Shift-field Hamiltonian and first-order equatorial shadow shift**:
   - Exact coordinate velocity `∂H/∂p = Ω³ c² p / √(Ω² c² p² + m² c⁴) + v_d`.
   - Zero `O(χ)` correction from the oblate equatorial potential `(x² - χ²)⁻¹/²`.
   - General envelope-theorem identity and exact first-order equatorial shadow
     shift `db_crit^± / dχ |_{χ=0} = ∓ 2 Ω₀^(k - 4) / x₀`.

3. **Ergoregion bifurcation across coupling exponents `k`**:
   - Equivalence of stationary-observer breakdown with `2 χ / x² > Ω^(2 - k)`.
   - Exact `k = 2` analytic ergoradius `x_ergo = √(2 χ)` and bounded positive-time
     ergoregion spin window `1 - √(1 - x_null(0)²) < χ < 1 + √(1 - x_null(0)²)`,
     showing disappearance of the positive-time ergoregion at high super-extremal spins.
   - **Universal all-spin absence of positive-time ergoregions for `k ≥ 3`**:
     using the AM–GM bound `2 χ / x² ≤ U` together with the exact analytic bound
     `sinh(β / √2)² cos β < 1` on `[0, π/2]`, we prove
     `(2 χ / x²) Ω^(k - 2) < 1` for every `χ > 0`, every `x > x_null(χ)`, and every `k ≥ 3`.

4. **`Cl(3,1)` composite versors and signed-time Dirac gravitomagnetic couplings**:
   - Unimodular azimuthal boost rotor `R_drag(φ)` composed with the static dual-frame
     versor `V_dual(β)` preserves the signed conjugate norm `V V† = W W† = cos β = Ω`
     and the quadratic interval `(V X V†)² = (W X W†)² = Ω² X²`.
   - Exact action `W e₀ W† = cosh φ (e₀ - sin β e₁) + (cos β sinh φ) e₂`, exposing
     the signed factor `Ω = cos β` on the azimuthal dragging component.
   - Exact dual-map intertwining `ω H_{Ω, v}^{(k)} = H_{-Ω, (-1)^k v}^{(k)} ω` for
     the rotating signed-time Dirac Hamiltonian (`k = 2` even, `k = 3` odd).
   - Exact first-order dispersion shifts for energy-weighted minimal gauge substitutions
     inside `Ω (α · cP) Ω`: coordinate-energy coupling `c p - E A_g` yields `k = 4`
     (`δE = -Ω⁴ c A_g p`), whereas local-energy coupling `c p - (E / Ω) A_g` yields
     `k = 3` (`δE = -Ω³ c A_g p`), and direct `Ω`-sandwich shift yields `k = 2`.

5. **Exact 2PN weak-field coefficients**:
   - Polynomial matching of `Ω(U) = 1 - U + U²/2 - (3/10) U³ + O(U⁴)` and
     `n(U) = Ω⁻² = 1 + 2U + 2U² + O(U³)` against isotropic GR (`-1/4` and `7/4`).
-/

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

open Real Set Filter Matrix TensorProduct Algebra.TensorProduct

namespace DoubleSpacetimeTheory

/-! ### 1. Oblate spheroidal potential, polar ceiling, and barrier topology -/

/-- Exact complex identity connecting Kerr oblate spheroidal coordinates
`ρ = √(r² + a²) sin θ`, `z = r cos θ` to the flat-chart complex shift
`ρ² + (z - i a)² = (r - i a cos θ)²`. -/
lemma oblate_complex_shift_identity (r a θ : ℝ) :
    ((↑(√(r ^ 2 + a ^ 2) * sin θ) : ℂ) ^ 2 +
      ((↑(r * cos θ) : ℂ) - Complex.I * (↑a : ℂ)) ^ 2) =
    ((↑r : ℂ) - Complex.I * (↑(a * cos θ) : ℂ)) ^ 2 := by
  have hnonneg : 0 ≤ r ^ 2 + a ^ 2 := by positivity
  have hsq : (√(r ^ 2 + a ^ 2)) ^ 2 = r ^ 2 + a ^ 2 := sq_sqrt hnonneg
  have htrig : sin θ ^ 2 + cos θ ^ 2 = 1 := sin_sq_add_cos_sq θ
  have hreal : (√(r ^ 2 + a ^ 2) * sin θ) ^ 2 + (r * cos θ) ^ 2 - a ^ 2 =
      r ^ 2 - (a * cos θ) ^ 2 := by
    calc (√(r ^ 2 + a ^ 2) * sin θ) ^ 2 + (r * cos θ) ^ 2 - a ^ 2
        = (√(r ^ 2 + a ^ 2)) ^ 2 * sin θ ^ 2 + r ^ 2 * cos θ ^ 2 - a ^ 2 := by ring
      _ = (r ^ 2 + a ^ 2) * sin θ ^ 2 + r ^ 2 * cos θ ^ 2 - a ^ 2 := by rw [hsq]
      _ = r ^ 2 * (sin θ ^ 2 + cos θ ^ 2) + a ^ 2 * (sin θ ^ 2 - 1) := by ring
      _ = r ^ 2 * 1 + a ^ 2 * (-cos θ ^ 2) := by
            rw [htrig]; congr 2; linarith
      _ = r ^ 2 - (a * cos θ) ^ 2 := by ring
  apply Complex.ext
  · simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.mul_im]
    have hreal' : √(r * r + a * a) * sin θ * (√(r * r + a * a) * sin θ) +
        r * cos θ * (r * cos θ) - a * a = r * r - a * cos θ * (a * cos θ) := by
      simpa only [pow_two] using hreal
    linarith
  · simp only [sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.mul_re]
    ring

/-- Dimensionless oblate spheroidal potential on the equatorial plane (`z = 0`, `x = r / ℓ_G`):
`U(x, 0) = (x² - χ²)⁻¹/²` for `x > χ`, and `0` on the interior equatorial disk `x ≤ χ`. -/
noncomputable def oblateEqU (χ x : ℝ) : ℝ :=
  if χ < x then (√(x ^ 2 - χ ^ 2))⁻¹ else 0

/-- Dimensionless oblate spheroidal potential along the polar axis (`ρ = 0`, `z_dim = z / ℓ_G`):
`U(0, z) = Re(1 / (|z| - i χ)) = |z| / (z² + χ²)`. -/
noncomputable def oblatePolarU (χ z : ℝ) : ℝ :=
  |z| / (z ^ 2 + χ ^ 2)

/-- Exact complex real part on the polar axis: `Re((|z| - i χ)⁻¹) = |z| / (z² + χ²)`. -/
lemma oblatePolarU_eq_re (χ z : ℝ) :
    (((↑|z| : ℂ) - Complex.I * (↑χ : ℂ))⁻¹).re = oblatePolarU χ z := by
  unfold oblatePolarU
  simp only [Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.sub_im,
    Complex.mul_im]
  have habs : |z| * |z| = z ^ 2 := by rw [← pow_two, sq_abs]
  simp only [mul_zero, zero_mul, sub_zero, zero_sub, zero_add, neg_mul, mul_neg, neg_neg,
    one_mul]
  rw [habs]
  ring

/-- Continuity of the polar-axis potential with the vanishing equatorial disk at the origin. -/
lemma oblatePolarU_zero (χ : ℝ) : oblatePolarU χ 0 = 0 := by
  simp [oblatePolarU]

/-- Exact polar-axis potential ceiling: `U(0, z) ≤ 1 / (2 χ)` for all `z ∈ ℝ` and `χ > 0`,
with equality attained at `|z| = χ`. -/
lemma oblatePolarU_le_ceiling {χ : ℝ} (hχ : 0 < χ) (z : ℝ) :
    oblatePolarU χ z ≤ 1 / (2 * χ) := by
  unfold oblatePolarU
  have hden : 0 < z ^ 2 + χ ^ 2 := by positivity
  rw [div_le_div_iff₀ hden (by positivity)]
  have hsq : 0 ≤ (|z| - χ) ^ 2 := sq_nonneg _
  have habs : |z| ^ 2 = z ^ 2 := sq_abs z
  nlinarith

lemma oblatePolarU_at_spin {χ : ℝ} (hχ : 0 < χ) :
    oblatePolarU χ χ = 1 / (2 * χ) := by
  unfold oblatePolarU
  rw [abs_of_pos hχ]
  field_simp [hχ.ne']
  ring

/-- The static null-barrier threshold potential `U_null = sinh(π / (2 √2))²`. -/
noncomputable def nullPotential : ℝ := fieldPotential (π / 2)

/-- The static equatorial null-barrier radius `x_null(0) = U_null⁻¹`. -/
noncomputable def staticNullRadius : ℝ := nullPotential⁻¹

/-- The spinning equatorial null-barrier radius `x_null(χ) = √(χ² + x_null(0)²)`. -/
noncomputable def rotatingNullRadius (χ : ℝ) : ℝ := √(χ ^ 2 + staticNullRadius ^ 2)

lemma nullPotential_pos : 0 < nullPotential := by
  unfold nullPotential fieldPotential
  have harg : 0 < (π / 2) / √2 := by positivity
  exact sq_pos_of_pos (sinh_pos_iff.mpr harg)

lemma staticNullRadius_pos : 0 < staticNullRadius :=
  inv_pos.mpr nullPotential_pos

lemma rotatingNullRadius_gt_spin {χ : ℝ} (hχ : 0 ≤ χ) : χ < rotatingNullRadius χ := by
  unfold rotatingNullRadius
  have h1 : χ ^ 2 < χ ^ 2 + staticNullRadius ^ 2 := by
    nlinarith [sq_pos_of_pos staticNullRadius_pos]
  calc χ = √(χ ^ 2) := (sqrt_sq hχ).symm
    _ < √(χ ^ 2 + staticNullRadius ^ 2) := sqrt_lt_sqrt (sq_nonneg χ) h1

lemma rotatingNullRadius_pos (χ : ℝ) : 0 < rotatingNullRadius χ := by
  unfold rotatingNullRadius
  exact sqrt_pos.mpr (by positivity [staticNullRadius_pos])

/-- At `x = x_null(χ)`, the equatorial oblate potential equals `U_null` exactly,
so `β = π/2` and `Ω = cos β = 0`. -/
lemma oblateEqU_at_nullRadius {χ : ℝ} (hχ : 0 ≤ χ) :
    oblateEqU χ (rotatingNullRadius χ) = nullPotential ∧
    fieldAngle (oblateEqU χ (rotatingNullRadius χ)) = π / 2 ∧
    fieldOmega (oblateEqU χ (rotatingNullRadius χ)) = 0 := by
  have hgt : χ < rotatingNullRadius χ := rotatingNullRadius_gt_spin hχ
  have hU : oblateEqU χ (rotatingNullRadius χ) = nullPotential := by
    unfold oblateEqU
    rw [ite_eq_left_iff.mpr (fun h => (h hgt).elim)]
    unfold rotatingNullRadius
    have hsq : (√(χ ^ 2 + staticNullRadius ^ 2)) ^ 2 = χ ^ 2 + staticNullRadius ^ 2 :=
      sq_sqrt (by positivity)
    rw [hsq, add_sub_cancel_left, sqrt_sq staticNullRadius_pos.le]
    unfold staticNullRadius
    exact inv_inv nullPotential
  have hβ : fieldAngle nullPotential = π / 2 :=
    fieldAngle_fieldPotential (by positivity)
  refine ⟨hU, ?_, ?_⟩
  · rw [hU, hβ]
  · unfold fieldOmega
    rw [hU, hβ, cos_pi_div_two]

/-- For every `x > x_null(χ)` (with `χ ≥ 0`), `0 < U(x, 0) < U_null`,
hence `0 < β(x) < π/2` and `0 < Ω(x) < 1`. -/
lemma exterior_positive_time {χ x : ℝ} (hχ : 0 ≤ χ) (hx : rotatingNullRadius χ < x) :
    0 < oblateEqU χ x ∧ oblateEqU χ x < nullPotential ∧
    fieldAngle (oblateEqU χ x) ∈ Ioo (0 : ℝ) (π / 2) ∧
    0 < fieldOmega (oblateEqU χ x) ∧ fieldOmega (oblateEqU χ x) < 1 := by
  have hgt : χ < x := lt_trans (rotatingNullRadius_gt_spin hχ) hx
  have hrad_pos : 0 < x ^ 2 - χ ^ 2 := by nlinarith
  have hU_eq : oblateEqU χ x = (√(x ^ 2 - χ ^ 2))⁻¹ := by
    unfold oblateEqU
    exact ite_eq_left_iff.mpr (fun h => (h hgt).elim)
  have hU_pos : 0 < oblateEqU χ x := by rw [hU_eq]; positivity
  have hsq_gt : staticNullRadius ^ 2 < x ^ 2 - χ ^ 2 := by
    have h1 : rotatingNullRadius χ ^ 2 < x ^ 2 := by
      have hrp := rotatingNullRadius_pos χ
      nlinarith
    have h2 : rotatingNullRadius χ ^ 2 = χ ^ 2 + staticNullRadius ^ 2 := by
      unfold rotatingNullRadius
      exact sq_sqrt (by positivity)
    linarith
  have hsqrt_gt : staticNullRadius < √(x ^ 2 - χ ^ 2) := by
    calc staticNullRadius = √(staticNullRadius ^ 2) := (sqrt_sq staticNullRadius_pos.le).symm
      _ < √(x ^ 2 - χ ^ 2) := sqrt_lt_sqrt (sq_nonneg _) hsq_gt
  have hU_lt : oblateEqU χ x < nullPotential := by
    rw [hU_eq]
    have hinv : (√(x ^ 2 - χ ^ 2))⁻¹ < staticNullRadius⁻¹ :=
      inv_strictAnti₀ staticNullRadius_pos hsqrt_gt
    simpa [staticNullRadius, inv_inv] using hinv
  have hβ_pos : 0 < fieldAngle (oblateEqU χ x) := by
    have := fieldAngle_strictMono (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr hU_pos.le) hU_pos
    simpa [fieldAngle_zero] using this
  have hβ_lt : fieldAngle (oblateEqU χ x) < π / 2 := by
    have h1 := fieldAngle_strictMono (mem_Ici.mpr hU_pos.le) (mem_Ici.mpr nullPotential_pos.le) hU_lt
    rwa [show fieldAngle nullPotential = π / 2 from fieldAngle_fieldPotential (by positivity)] at h1
  have hΩ_pos : 0 < fieldOmega (oblateEqU χ x) :=
    cos_pos_of_mem_Ioo ⟨by linarith [hβ_pos, pi_pos], hβ_lt⟩
  have hΩ_lt : fieldOmega (oblateEqU χ x) < 1 := by
    unfold fieldOmega
    have hstrict := strictAntiOn_cos (mem_Icc.mpr ⟨le_refl 0, pi_pos.le⟩)
      (mem_Icc.mpr ⟨hβ_pos.le, by linarith [hβ_lt, pi_pos]⟩) hβ_pos
    simpa [cos_zero] using hstrict
  exact ⟨hU_pos, hU_lt, ⟨hβ_pos, hβ_lt⟩, hΩ_pos, hΩ_lt⟩

/-- **Polar-Axis Barrier Opening Theorem**: whenever `χ > x_null(0) / 2`, the entire
polar axis satisfies `U(0, z) < U_null`, so `Ω(0, z) > 0` everywhere along the spin axis
(the time-reversal barrier pinches open at the poles into a toroidal shell). -/
theorem polar_axis_open_channel {χ : ℝ} (hχ : staticNullRadius / 2 < χ) (z : ℝ) :
    oblatePolarU χ z < nullPotential ∧ 0 < fieldOmega (oblatePolarU χ z) := by
  have hχ_pos : 0 < χ := lt_trans (by positivity [staticNullRadius_pos]) hχ
  have hceil : 1 / (2 * χ) < nullPotential := by
    have h1 : staticNullRadius < 2 * χ := by linarith
    have h2 : (2 * χ)⁻¹ < staticNullRadius⁻¹ := inv_strictAnti₀ staticNullRadius_pos h1
    simpa [one_div, staticNullRadius, inv_inv] using h2
  have hU_lt : oblatePolarU χ z < nullPotential :=
    lt_of_le_of_lt (oblatePolarU_le_ceiling hχ_pos z) hceil
  have hU_nn : 0 ≤ oblatePolarU χ z := by unfold oblatePolarU; positivity
  have hβ_nn : 0 ≤ fieldAngle (oblatePolarU χ z) := fieldAngle_nonneg _
  have hβ_lt : fieldAngle (oblatePolarU χ z) < π / 2 := by
    have h1 := fieldAngle_strictMono (mem_Ici.mpr hU_nn) (mem_Ici.mpr nullPotential_pos.le) hU_lt
    rwa [show fieldAngle nullPotential = π / 2 from fieldAngle_fieldPotential (by positivity)] at h1
  exact ⟨hU_lt, cos_pos_of_mem_Ioo ⟨by linarith [hβ_nn, pi_pos], hβ_lt⟩⟩

/-- Universal boundedness of the DST effective potential `Φ_eff = -(c²/4)(1 - Ω⁴)`
for every signed time factor `Ω = cos β`, independent of spin `χ` (including `χ > 1`). -/
lemma effective_potential_bounded (β c : ℝ) :
    -(c ^ 2 / 4) ≤ -(c ^ 2 / 4) * (1 - cos β ^ 4) ∧
    -(c ^ 2 / 4) * (1 - cos β ^ 4) ≤ 0 := by
  have hcos2 : cos β ^ 2 ≤ 1 := cos_sq_le_one β
  have hcos2_nn : 0 ≤ cos β ^ 2 := sq_nonneg _
  have hcos4_nn : 0 ≤ cos β ^ 4 := by positivity
  have hcos4_le : cos β ^ 4 ≤ 1 := by
    calc cos β ^ 4 = (cos β ^ 2) ^ 2 := by ring
      _ ≤ 1 ^ 2 := by nlinarith
      _ = 1 := by norm_num
  constructor <;> nlinarith [sq_nonneg c]

/-! ### 2. Shift-field Hamiltonian, envelope theorem, and first-order shadow shift -/

/-- Exact Hamilton velocity equation for the flat-chart shift-field Hamiltonian
`H(p) = Ω √(Ω² c² p² + m² c⁴) + v_d p`. -/
lemma shift_hamiltonian_velocity (Ω c m v_d p : ℝ)
    (hpos : 0 < Ω ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4) :
    HasDerivAt (fun q : ℝ => Ω * √(Ω ^ 2 * c ^ 2 * q ^ 2 + m ^ 2 * c ^ 4) + v_d * q)
      (Ω ^ 3 * c ^ 2 * p / √(Ω ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4) + v_d) p := by
  have hinner : HasDerivAt (fun q : ℝ => Ω ^ 2 * c ^ 2 * q ^ 2 + m ^ 2 * c ^ 4)
      (2 * Ω ^ 2 * c ^ 2 * p) p := by
    have hq2 : HasDerivAt (fun q : ℝ => q ^ 2) (2 * p) p := by
      simpa using hasDerivAt_pow 2 p
    convert (hq2.const_mul (Ω ^ 2 * c ^ 2)).add_const (m ^ 2 * c ^ 4) using 1
    ring
  have hsqrt : HasDerivAt (fun q : ℝ => √(Ω ^ 2 * c ^ 2 * q ^ 2 + m ^ 2 * c ^ 4))
      (2 * Ω ^ 2 * c ^ 2 * p / (2 * √(Ω ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4))) p :=
    hinner.sqrt hpos.ne'
  have hkin := hsqrt.const_mul Ω
  have hlin : HasDerivAt (fun q : ℝ => v_d * q) v_d p := by
    simpa using (hasDerivAt_id p).const_mul v_d
  convert hkin.add hlin using 1
  have hsr : √(Ω ^ 2 * c ^ 2 * p ^ 2 + m ^ 2 * c ^ 4) ≠ 0 := (sqrt_pos.mpr hpos).ne'
  field_simp [hsr]

/-- The equatorial oblate potential `U(x₀, χ) = (x₀² - χ²)⁻¹/²` has zero first
derivative in `χ` at `χ = 0`, introducing no `O(χ)` correction to `Ω(x)`. -/
lemma oblateEqU_zero_first_order {x₀ : ℝ} (hx₀ : 0 < x₀) :
    HasDerivAt (fun χ : ℝ => (√(x₀ ^ 2 - χ ^ 2))⁻¹) 0 0 := by
  have hpoly : HasDerivAt (fun χ : ℝ => x₀ ^ 2 - χ ^ 2) 0 0 := by
    have h2 : HasDerivAt (fun χ : ℝ => χ ^ 2) (2 * (0 : ℝ)) 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℝ)
    convert (hasDerivAt_const (0 : ℝ) (x₀ ^ 2)).sub h2 using 1
    ring
  have hne : x₀ ^ 2 - (0 : ℝ) ^ 2 ≠ 0 := by nlinarith
  have hsqrt := hpoly.sqrt hne
  have hsr_ne : √(x₀ ^ 2 - (0 : ℝ) ^ 2) ≠ 0 :=
    (sqrt_pos.mpr (by nlinarith)).ne'
  convert hsqrt.inv hsr_ne using 1
  simp

/-- General 1D envelope theorem: if `F(χ, x)` is differentiable at `(0, x₀)` with
vanishing stationarity derivative `∂_x F(0, x₀) = 0`, and `x(χ)` is differentiable
at `0` with `x(0) = x₀`, then `d/dχ [F(χ, x(χ))]|_{χ=0} = ∂_χ F(0, x₀)`. -/
lemma envelope_theorem_deriv {F : ℝ × ℝ → ℝ} {x : ℝ → ℝ} {x₀ dχ x' : ℝ}
    (hx0 : x 0 = x₀)
    (hx : HasDerivAt x x' 0)
    (hF : HasFDerivAt F (dχ • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, x₀)) :
    HasDerivAt (fun χ => F (χ, x χ)) dχ 0 := by
  have hpair : HasDerivAt (fun χ : ℝ => (χ, x χ)) (1, x') (0 : ℝ) :=
    (hasDerivAt_id (0 : ℝ)).prodMk hx
  rw [← hx0] at hF
  have hcomp := hF.comp_hasDerivAt (0 : ℝ) hpair
  convert hcomp using 1
  · rfl
  · change dχ = dχ * (1 : ℝ); ring

/-- Exact first-order equatorial shadow shift at the static photon sphere `(x₀, Ω₀)`:
for `s = +1` (prograde) and `s = -1` (retrograde),
`d/dχ [ x₀ / (Ω₀² + s (2 χ / x₀²) Ω₀^k) ] |_{χ=0} = -s · 2 Ω₀^(k - 4) / x₀`. -/
theorem first_order_equatorial_shadow_shift {x₀ Ω₀ s : ℝ} {k : ℤ}
    (hx₀ : x₀ ≠ 0) (hΩ₀ : Ω₀ ≠ 0) :
    HasDerivAt (fun χ : ℝ => x₀ / (Ω₀ ^ 2 + s * (2 * χ / x₀ ^ 2) * Ω₀ ^ k))
      (-s * (2 * Ω₀ ^ (k - 4) / x₀)) 0 := by
  have hlin : HasDerivAt (fun χ : ℝ => Ω₀ ^ 2 + s * (2 * χ / x₀ ^ 2) * Ω₀ ^ k)
      (s * (2 / x₀ ^ 2) * Ω₀ ^ k) 0 := by
    have hid : HasDerivAt (fun χ : ℝ => χ) 1 0 := hasDerivAt_id 0
    have h1 := ((hid.const_mul 2).div_const (x₀ ^ 2)).const_mul s
    have h2 := h1.mul_const (Ω₀ ^ k)
    convert h2.const_add (Ω₀ ^ 2) using 1
    ring
  have hden0 : Ω₀ ^ 2 + s * (2 * (0 : ℝ) / x₀ ^ 2) * Ω₀ ^ k ≠ 0 := by
    simpa using pow_ne_zero 2 hΩ₀
  have hdiv := (hasDerivAt_const (0 : ℝ) x₀).div hlin hden0
  convert hdiv using 1
  have hz : Ω₀ ^ (k - 4) = Ω₀ ^ k / Ω₀ ^ 4 := by
    rw [zpow_sub₀ hΩ₀, zpow_ofNat]
  rw [hz]
  field_simp [hx₀, hΩ₀]
  ring

/-! ### 3. Exact ergoregion condition, `k = 2` spin window, and universal `k ≥ 3` theorem -/

/-- Equivalence between the equatorial stationary-observer breakdown condition
`r ω_d(r) > c Ω²` (with `ω_d = Ω^k (2 c ℓ_G a / r³)`) and `2 χ / x² > Ω^(2 - k)`. -/
lemma ergoregion_condition_equiv {c x χ Ω : ℝ} {k : ℤ}
    (hc : 0 < c) (hx : 0 < x) (hΩ : 0 < Ω) :
    x * (Ω ^ k * (2 * c * χ / x ^ 3)) > c * Ω ^ 2 ↔
      2 * χ / x ^ 2 > Ω ^ (2 - k) := by
  have hΩk : 0 < Ω ^ k := zpow_pos hΩ k
  have hsub : Ω ^ (2 - k) = Ω ^ 2 / Ω ^ k := by
    rw [zpow_sub₀ hΩ.ne', zpow_ofNat]
  rw [hsub]
  constructor <;> intro h
  · have h1 : c * (Ω ^ k * (2 * χ / x ^ 2)) > c * Ω ^ 2 := by
      have heq : x * (Ω ^ k * (2 * c * χ / x ^ 3)) = c * (Ω ^ k * (2 * χ / x ^ 2)) := by
        field_simp [hx.ne']
      linarith
    have h2 : Ω ^ k * (2 * χ / x ^ 2) > Ω ^ 2 := lt_of_mul_lt_mul_left h1 hc.le
    exact (div_lt_iff₀ hΩk).mpr (by linarith)
  · have h2 : Ω ^ 2 < (2 * χ / x ^ 2) * Ω ^ k := (div_lt_iff₀ hΩk).mp h
    have h1 : c * Ω ^ 2 < c * (Ω ^ k * (2 * χ / x ^ 2)) := by nlinarith
    have heq : x * (Ω ^ k * (2 * c * χ / x ^ 3)) = c * (Ω ^ k * (2 * χ / x ^ 2)) := by
      field_simp [hx.ne']
    linarith

/-- For `k = 2`, the equatorial ergoregion condition reduces to the exact analytic
radius `x < √(2 χ)` for all `x > 0`, `χ > 0`, `Ω > 0`. -/
lemma ergoregion_k2_radius {x χ Ω : ℝ} (hx : 0 < x) (hχ : 0 < χ) (_hΩ : 0 < Ω) :
    2 * χ / x ^ 2 > Ω ^ ((2 : ℤ) - 2) ↔ x < √(2 * χ) := by
  simp only [sub_self, zpow_zero, gt_iff_lt]
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
  rw [one_lt_div hx2]
  constructor <;> intro h
  · calc x = √(x ^ 2) := (sqrt_sq hx.le).symm
      _ < √(2 * χ) := sqrt_lt_sqrt (sq_nonneg x) h
  · have hsq : x ^ 2 < (√(2 * χ)) ^ 2 := by nlinarith
    rwa [sq_sqrt (by positivity)] at hsq

/-- Elementary numerical bounds on `U_null = sinh(π / (2 √2))²` and `x_null(0) = U_null⁻¹`:
`5/3 < U_null < 2`, hence `1/2 < x_null(0) < 3/5 < 1`. -/
lemma nullPotential_bounds :
    (5 / 3 : ℝ) < nullPotential ∧ nullPotential < 2 := by
  have hpi_lo : (3.1415 : ℝ) < π := pi_gt_d4
  have hpi_hi : π < (3.1416 : ℝ) := pi_lt_d4
  have hsq2_lo : (1.414 : ℝ) < √2 := by
    rw [lt_sqrt (by norm_num)]; norm_num
  have hsq2_hi : √2 < (1.415 : ℝ) := by
    rw [sqrt_lt' (by norm_num)]; norm_num
  have he1_lo : (2.71828 : ℝ) < exp 1 := lt_trans (by norm_num) exp_one_gt_d9
  have he1_hi : exp 1 < (2.71829 : ℝ) := lt_trans exp_one_lt_d9 (by norm_num)
  have harg_lo : (1.11 : ℝ) < (π / 2) / √2 := by
    rw [lt_div_iff₀ sqrt_two_pos]; nlinarith
  have harg_hi : (π / 2) / √2 < (1.12 : ℝ) := by
    rw [div_lt_iff₀ sqrt_two_pos]; nlinarith
  constructor
  · have he011 : (1.11 : ℝ) ≤ exp 0.11 := by
      linarith [add_one_le_exp (0.11 : ℝ)]
    have he111 : (3.01 : ℝ) < exp 1.11 := by
      have hsplit : exp (1.11 : ℝ) = exp 1 * exp 0.11 := by
        rw [← exp_add]; norm_num
      rw [hsplit]; nlinarith
    have he111_inv : exp (-1.11 : ℝ) < (1 / 3 : ℝ) := by
      rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
      linarith
    have hsh_lo : (1.33 : ℝ) < sinh 1.11 := by
      rw [sinh_eq]; linarith
    have hsh_mono : sinh 1.11 < sinh ((π / 2) / √2) := sinh_strictMono harg_lo
    unfold nullPotential fieldPotential
    nlinarith
  · have he_m012 : (0.88 : ℝ) ≤ exp (-0.12 : ℝ) := by
      linarith [add_one_le_exp (-0.12 : ℝ)]
    have he012 : exp (0.12 : ℝ) ≤ 1 / 0.88 := by
      rw [show (0.12 : ℝ) = -(-0.12 : ℝ) by norm_num, exp_neg, one_div]
      exact inv_anti₀ (by norm_num) he_m012
    have he112 : exp (1.12 : ℝ) < (3.1 : ℝ) := by
      have hsplit : exp (1.12 : ℝ) = exp 1 * exp 0.12 := by
        rw [← exp_add]; norm_num
      rw [hsplit]; nlinarith
    have he112_inv : (0.32 : ℝ) < exp (-1.12 : ℝ) := by
      rw [exp_neg, lt_inv_comm₀ (by norm_num) (exp_pos _)]
      linarith
    have hsh_hi : sinh 1.12 < (1.4 : ℝ) := by
      rw [sinh_eq]; linarith
    have hsh_mono : sinh ((π / 2) / √2) < sinh 1.12 := sinh_strictMono harg_hi
    have hsh_nn : 0 ≤ sinh ((π / 2) / √2) :=
      sinh_nonneg_iff.mpr (by positivity)
    unfold nullPotential fieldPotential
    nlinarith

lemma staticNullRadius_lt_one : staticNullRadius < 1 := by
  unfold staticNullRadius
  rw [inv_lt_one_iff₀]
  right
  linarith [nullPotential_bounds.1]

/-- **Exact `k = 2` Positive-Time Ergoregion Spin Window**:
the `k = 2` ergoradius `√(2 χ)` lies strictly outside the equatorial time-reversal
barrier `x_null(χ) = √(χ² + x_null(0)²)` if and only if
`1 - √(1 - x_null(0)²) < χ < 1 + √(1 - x_null(0)²)`.
In particular, at sufficiently high super-extremal spin `χ ≥ 1 + √(1 - x_null(0)²)`,
the positive-time ergoregion disappears even for `k = 2`. -/
theorem ergoregion_k2_spin_window {χ : ℝ} (hχ : 0 < χ) :
    rotatingNullRadius χ < √(2 * χ) ↔
      1 - √(1 - staticNullRadius ^ 2) < χ ∧ χ < 1 + √(1 - staticNullRadius ^ 2) := by
  have hdisc_pos : 0 < 1 - staticNullRadius ^ 2 := by
    have h0 := staticNullRadius_pos
    have h1 := staticNullRadius_lt_one
    nlinarith
  have hsq_disc : (√(1 - staticNullRadius ^ 2)) ^ 2 = 1 - staticNullRadius ^ 2 :=
    sq_sqrt hdisc_pos.le
  unfold rotatingNullRadius
  have h1 : √(χ ^ 2 + staticNullRadius ^ 2) < √(2 * χ) ↔ χ ^ 2 + staticNullRadius ^ 2 < 2 * χ :=
    sqrt_lt_sqrt_iff (by positivity)
  rw [h1]
  constructor <;> intro h
  · have hlt : (χ - 1) ^ 2 < (√(1 - staticNullRadius ^ 2)) ^ 2 := by nlinarith
    have habs : |χ - 1| < √(1 - staticNullRadius ^ 2) := by
      have hsr := sqrt_pos.mpr hdisc_pos
      nlinarith [sq_abs (χ - 1), abs_nonneg (χ - 1)]
    rcases abs_lt.mp habs with ⟨hl, hr⟩
    exact ⟨by linarith, by linarith⟩
  · rcases h with ⟨hl, hr⟩
    have hlt : (χ - 1) ^ 2 < (√(1 - staticNullRadius ^ 2)) ^ 2 := by nlinarith
    nlinarith

/-- Exact AM–GM bound on the equatorial oblate potential: for every `χ > 0` and `x > χ`,
`2 χ / x² ≤ (x² - χ²)⁻¹/² = U(x, 0)`. -/
lemma oblate_amgm_bound {χ x : ℝ} (hχ : 0 < χ) (hx : χ < x) :
    2 * χ / x ^ 2 ≤ oblateEqU χ x := by
  have hx_pos : 0 < x := lt_trans hχ hx
  have hrad_pos : 0 < x ^ 2 - χ ^ 2 := by nlinarith
  have hU_eq : oblateEqU χ x = (√(x ^ 2 - χ ^ 2))⁻¹ := by
    unfold oblateEqU
    exact ite_eq_left_iff.mpr (fun h => (h hx).elim)
  rw [hU_eq, div_le_iff₀ (sq_pos_of_pos hx_pos), inv_mul_eq_div,
    le_div_iff₀ (sqrt_pos.mpr hrad_pos)]
  have hsq : (2 * χ * √(x ^ 2 - χ ^ 2)) ^ 2 ≤ (x ^ 2) ^ 2 := by
    have hs : (√(x ^ 2 - χ ^ 2)) ^ 2 = x ^ 2 - χ ^ 2 := sq_sqrt hrad_pos.le
    calc (2 * χ * √(x ^ 2 - χ ^ 2)) ^ 2
        = 4 * χ ^ 2 * (√(x ^ 2 - χ ^ 2)) ^ 2 := by ring
      _ = 4 * χ ^ 2 * (x ^ 2 - χ ^ 2) := by rw [hs]
      _ = (x ^ 2) ^ 2 - (x ^ 2 - 2 * χ ^ 2) ^ 2 := by ring
      _ ≤ (x ^ 2) ^ 2 := by nlinarith [sq_nonneg (x ^ 2 - 2 * χ ^ 2)]
  have hnn1 : 0 ≤ 2 * χ * √(x ^ 2 - χ ^ 2) := by positivity
  have hnn2 : 0 ≤ x ^ 2 := sq_nonneg x
  nlinarith

/-- Elementary upper bound `fieldPotential (π / 3) < 1`. -/
lemma fieldPotential_pi_div_three_lt_one : fieldPotential (π / 3) < 1 := by
  have hpi_hi : π < (3.1416 : ℝ) := pi_lt_d4
  have hsq2_lo : (1.414 : ℝ) < √2 := by
    rw [lt_sqrt (by norm_num)]; norm_num
  have harg : (π / 3) / √2 < (0.75 : ℝ) := by
    rw [div_lt_iff₀ sqrt_two_pos]; nlinarith
  have he_m025 : (0.75 : ℝ) ≤ exp (-0.25 : ℝ) := by
    linarith [add_one_le_exp (-0.25 : ℝ)]
  have he025 : exp (0.25 : ℝ) ≤ 4 / 3 := by
    rw [show (0.25 : ℝ) = -(-0.25 : ℝ) by norm_num, exp_neg]
    calc (exp (-0.25 : ℝ))⁻¹ ≤ (0.75 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he_m025
      _ = 4 / 3 := by norm_num
  have he075 : exp (0.75 : ℝ) ≤ (4 / 3 : ℝ) ^ 3 := by
    have hsplit : exp (0.75 : ℝ) = exp 0.25 ^ 3 := by
      rw [← exp_nat_mul]; norm_num
    rw [hsplit]
    exact pow_le_pow_left₀ (exp_pos _).le he025 3
  have he075_inv : (27 / 64 : ℝ) ≤ exp (-0.75 : ℝ) := by
    rw [exp_neg]
    calc (27 / 64 : ℝ) = ((4 / 3 : ℝ) ^ 3)⁻¹ := by norm_num
      _ ≤ (exp 0.75)⁻¹ := inv_anti₀ (exp_pos _) he075
  have hsh_hi : sinh 0.75 < 1 := by
    rw [sinh_eq]
    have h1 : (4 / 3 : ℝ) ^ 3 = 64 / 27 := by norm_num
    linarith
  have hsh_mono : sinh ((π / 3) / √2) < sinh 0.75 := sinh_strictMono harg
  have hsh_nn : 0 ≤ sinh ((π / 3) / √2) := sinh_nonneg_iff.mpr (by positivity)
  unfold fieldPotential
  nlinarith

/-- Exact global analytic bound: `sinh(β / √2)² · cos β < 1` for every `β ∈ [0, π/2]`. -/
theorem potential_mul_cos_lt_one {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ π / 2) :
    fieldPotential β * cos β < 1 := by
  by_cases hle : β ≤ π / 3
  · have hU_le : fieldPotential β ≤ fieldPotential (π / 3) :=
      fieldPotential_strictMono.monotoneOn (mem_Ici.mpr hβ0) (mem_Ici.mpr (by positivity)) hle
    have hU_lt : fieldPotential β < 1 := lt_of_le_of_lt hU_le fieldPotential_pi_div_three_lt_one
    have hU_nn : 0 ≤ fieldPotential β := fieldPotential_nonneg β
    have hcos_le : cos β ≤ 1 := cos_le_one β
    nlinarith
  · push Not at hle
    have hU_le : fieldPotential β ≤ nullPotential :=
      fieldPotential_strictMono.monotoneOn (mem_Ici.mpr hβ0) (mem_Ici.mpr (by positivity)) hβ1
    have hU_lt : fieldPotential β < 2 := lt_of_le_of_lt hU_le nullPotential_bounds.2
    have hU_nn : 0 ≤ fieldPotential β := fieldPotential_nonneg β
    have hcos_le : cos β ≤ 1 / 2 := by
      have hanti := strictAntiOn_cos
        (mem_Icc.mpr ⟨by positivity, by linarith [pi_pos]⟩)
        (mem_Icc.mpr ⟨hβ0, by linarith [hβ1, pi_pos]⟩) hle
      rw [cos_pi_div_three] at hanti
      exact hanti.le
    have hcos_nn : 0 ≤ cos β :=
      cos_nonneg_of_mem_Icc ⟨by linarith [hβ0, pi_pos], hβ1⟩
    nlinarith

/-- **Universal Absence of Positive-Time Ergoregions for `k ≥ 3`**:
for EVERY spin `χ > 0` (sub-extremal, extremal, or arbitrarily super-extremal),
EVERY exterior radius `x > x_null(χ)`, and EVERY coupling exponent `k ≥ 3`,
the ergoregion indicator obeys `(2 χ / x²) Ω(x)^(k - 2) < 1`, so no positive-time
ergoregion ever forms on the equatorial plane. -/
theorem no_positive_time_ergoregion_k_ge_three {χ x : ℝ} {k : ℕ}
    (hχ : 0 < χ) (hx : rotatingNullRadius χ < x) (hk : 3 ≤ k) :
    (2 * χ / x ^ 2) * fieldOmega (oblateEqU χ x) ^ (k - 2) < 1 := by
  have hext := exterior_positive_time hχ.le hx
  have hgt : χ < x := lt_trans (rotatingNullRadius_gt_spin hχ.le) hx
  have hamgm : 2 * χ / x ^ 2 ≤ oblateEqU χ x := oblate_amgm_bound hχ hgt
  set U := oblateEqU χ x
  set β := fieldAngle U
  have hΩ_pos : 0 < cos β := hext.2.2.2.1
  have hΩ_le : cos β ≤ 1 := hext.2.2.2.2.le
  have hpow_le : cos β ^ (k - 2) ≤ cos β := by
    have hk1 : 1 ≤ k - 2 := by omega
    calc cos β ^ (k - 2) ≤ cos β ^ 1 :=
          pow_le_pow_of_le_one hΩ_pos.le hΩ_le hk1
      _ = cos β := pow_one _
  have hU_eq : U = fieldPotential β := (fieldPotential_fieldAngle hext.1.le).symm
  have hstep1 : (2 * χ / x ^ 2) * cos β ^ (k - 2) ≤ U * cos β := by
    have hpow_nn : 0 ≤ cos β ^ (k - 2) := by positivity
    have h1 : (2 * χ / x ^ 2) * cos β ^ (k - 2) ≤ U * cos β ^ (k - 2) :=
      mul_le_mul_of_nonneg_right hamgm hpow_nn
    have h2 : U * cos β ^ (k - 2) ≤ U * cos β :=
      mul_le_mul_of_nonneg_left hpow_le hext.1.le
    exact le_trans h1 h2
  have hstep2 : U * cos β < 1 := by
    rw [hU_eq]
    exact potential_mul_cos_lt_one hext.2.2.1.1.le hext.2.2.1.2.le
  exact lt_of_le_of_lt hstep1 hstep2

/-! ### 4. `Cl(3,1)` composite rotating field versors -/

lemma biJ_mul_e0 : biJ * e0 = e2 := by
  simp [biJ, e0, e2, pure, tmul_mul_tmul, qI_mul_qJ, qOne_mul_qJ, qJ_mul_qOne, qOne_eq_one]

lemma e0_mul_biJ : e0 * biJ = -e2 := by
  simp [e0, biJ, e2, pure, tmul_mul_tmul, qJ_mul_qI, qOne_mul_qJ, qOne_eq_one, neg_tmul]

lemma biJ_mul_e2 : biJ * e2 = e0 := by
  simp [biJ, e2, e0, pure, tmul_mul_tmul, qI_mul_qK, qJ_sq, qOne_eq_one, tmul_neg, neg_tmul,
    neg_neg]

lemma e2_mul_biJ : e2 * biJ = -e0 := by
  simp [e2, biJ, e0, pure, tmul_mul_tmul, qK_mul_qI, qJ_sq, qOne_eq_one, tmul_neg]

lemma biJ_comm_e1 : biJ * e1 = e1 * biJ := by
  simp [biJ, e1, pure, tmul_mul_tmul, qI_mul_qK, qK_mul_qI, qJ_mul_qI, qI_mul_qJ, neg_tmul,
    tmul_neg, neg_neg]

/-- Static radial dual-frame field versor `V_dual(β) = cos(β/2) - sin(β/2) iI`. -/
noncomputable def dualVersor (β : ℝ) : Bi :=
  restScalar β • (1 : Bi) + restBivector β • biI

/-- Conjugate of the static radial dual-frame field versor. -/
noncomputable def dualVersorDagger (β : ℝ) : Bi :=
  restScalar β • (1 : Bi) + (-restBivector β) • biI

/-- Unimodular azimuthal frame-dragging boost rotor `R_drag(φ) = cosh(φ/2) + sinh(φ/2) iJ`
along the azimuthal axis `e₂` transverse to the radial dual axis `e₁`. -/
noncomputable def azimuthalBoost (φ : ℝ) : Bi :=
  cosh (φ / 2) • (1 : Bi) + sinh (φ / 2) • biJ

/-- Conjugate of the azimuthal frame-dragging boost rotor. -/
noncomputable def azimuthalBoostDagger (φ : ℝ) : Bi :=
  cosh (φ / 2) • (1 : Bi) + (-sinh (φ / 2)) • biJ

lemma azimuthalBoost_unimodular (φ : ℝ) :
    azimuthalBoost φ * azimuthalBoostDagger φ = 1 ∧
    azimuthalBoostDagger φ * azimuthalBoost φ = 1 := by
  constructor
  · simp only [azimuthalBoost, azimuthalBoostDagger, mul_add, add_mul, smul_mul_assoc,
      mul_smul_comm, biJ_sq, mul_one, one_mul, smul_smul, smul_add]
    set c : ℝ := cosh (φ / 2)
    set s : ℝ := sinh (φ / 2)
    have hsq : c ^ 2 - s ^ 2 = 1 := cosh_sq_sub_sinh_sq (φ / 2)
    have hperm : (c * c) • (1 : Bi) + (c * s) • biJ + ((-s * c) • biJ + (-s * s) • 1) =
        ((c * c) • 1 + (-s * s) • 1) + ((c * s) • biJ + (-s * c) • biJ) := by abel
    have hbiv : (c * s) • biJ + (-s * c) • biJ = 0 := by
      rw [show -s * c = -(c * s) by ring, neg_smul]; abel
    have hsc : (c * c) • (1 : Bi) + (-s * s) • 1 = (c ^ 2 - s ^ 2) • 1 := by
      rw [show -s * s = -(s * s) by ring, pow_two, pow_two, neg_smul, ← sub_eq_add_neg, ← sub_smul]
    rw [hperm, hbiv, hsc, add_zero, hsq, one_smul]
  · simp only [azimuthalBoost, azimuthalBoostDagger, mul_add, add_mul, smul_mul_assoc,
      mul_smul_comm, biJ_sq, mul_one, one_mul, smul_smul, smul_add]
    set c : ℝ := cosh (φ / 2)
    set s : ℝ := sinh (φ / 2)
    have hsq : c ^ 2 - s ^ 2 = 1 := cosh_sq_sub_sinh_sq (φ / 2)
    have hperm : (c * c) • (1 : Bi) + (c * -s) • biJ + ((s * c) • biJ + (s * -s) • 1) =
        ((c * c) • 1 + (s * -s) • 1) + ((c * -s) • biJ + (s * c) • biJ) := by abel
    have hbiv : (c * -s) • biJ + (s * c) • biJ = 0 := by
      rw [show c * -s = -(s * c) by ring, neg_smul, neg_add_cancel]
    have hsc : (c * c) • (1 : Bi) + (s * -s) • 1 = (c ^ 2 - s ^ 2) • 1 := by
      rw [show s * -s = -(s * s) by ring, pow_two, pow_two, neg_smul, ← sub_eq_add_neg, ← sub_smul]
    rw [hperm, hbiv, hsc, add_zero, hsq, one_smul]

lemma dualVersor_conjugate_norm (β : ℝ) :
    dualVersor β * dualVersorDagger β = cos β • (1 : Bi) ∧
    dualVersorDagger β * dualVersor β = cos β • (1 : Bi) := by
  have h1 : restScalar β * restScalar β - restBivector β * restBivector β = cos β := by
    simpa [pow_two] using rest_conjugate β
  constructor
  · unfold dualVersor dualVersorDagger
    rw [versor_conjugate, h1]
  · unfold dualVersor dualVersorDagger
    have h := versor_conjugate (restScalar β) (-restBivector β)
    simpa [neg_neg, mul_neg, neg_mul, h1] using h

lemma azimuthalBoost_on_e0 (φ : ℝ) :
    azimuthalBoost φ * e0 * azimuthalBoostDagger φ = cosh φ • e0 + sinh φ • e2 := by
  simp only [azimuthalBoost, azimuthalBoostDagger, mul_add, add_mul, smul_mul_assoc,
    mul_smul_comm, smul_add, smul_smul, mul_one, one_mul, mul_neg, biJ_mul_e0, e0_mul_biJ,
    e2_mul_biJ, neg_smul, smul_neg, neg_neg, neg_add]
  set c : ℝ := cosh (φ / 2)
  set s : ℝ := sinh (φ / 2)
  have htime : (c * c) • e0 + (s * s) • e0 = (c ^ 2 + s ^ 2) • e0 := by
    rw [pow_two, pow_two, ← add_smul]
  have hspace : (c * s) • e2 + (s * c) • e2 = (2 * s * c) • e2 := by
    rw [mul_comm c s, ← two_smul ℝ, smul_smul]; simp [mul_assoc]
  have hhalf : φ / 2 + φ / 2 = φ := by ring
  have hc : cosh (φ / 2 + φ / 2) = c ^ 2 + s ^ 2 := by rw [cosh_add, pow_two, pow_two]
  have hs : sinh (φ / 2 + φ / 2) = 2 * s * c := by
    rw [sinh_add, two_mul, add_mul, mul_comm c s]
  have hperm : (c * c) • e0 + (c * s) • e2 + ((s * c) • e2 + (s * s) • e0) =
      ((c * c) • e0 + (s * s) • e0) + ((c * s) • e2 + (s * c) • e2) := by abel
  rw [hperm, htime, hspace, ← hc, ← hs, hhalf]

/-- **Composite Rotating `Cl(3,1)` Versor Theorem**:
For both orderings `V = R_drag(φ) V_dual(β)` and `W = V_dual(β) R_drag(φ)`,
1. The signed conjugate norm is `V V† = W W† = cos β = Ω` (NOT `1`).
2. Every scalar-square vector `X` (`X² = q • 1`) transforms with exact signed-time
   quadratic scaling `(V X V†)² = (W X W†)² = (cos² β · q) • 1`.
3. Under `W = V_dual(β) R_drag(φ)`, the time generator `e₀` maps to
   `cosh φ • (e₀ - sin β • e₁) + (cos β * sinh φ) • e₂`, scaling the azimuthal
   dragging component directly by the signed time factor `Ω = cos β`. -/
theorem composite_rotating_versor_algebra (φ β : ℝ) :
    let V := azimuthalBoost φ * dualVersor β
    let Vdag := dualVersorDagger β * azimuthalBoostDagger φ
    let W := dualVersor β * azimuthalBoost φ
    let Wdag := azimuthalBoostDagger φ * dualVersorDagger β
    V * Vdag = cos β • (1 : Bi) ∧
    W * Wdag = cos β • (1 : Bi) ∧
    (∀ (X : Bi) (q : ℝ), X * X = q • (1 : Bi) →
      (V * X * Vdag) * (V * X * Vdag) = (cos β ^ 2 * q) • (1 : Bi) ∧
      (W * X * Wdag) * (W * X * Wdag) = (cos β ^ 2 * q) • (1 : Bi)) ∧
    W * e0 * Wdag =
      cosh φ • ((1 : ℝ) • e0 + (-sin β) • e1) + (cos β * sinh φ) • e2 := by
  dsimp only
  have hR1 := (azimuthalBoost_unimodular φ).1
  have hR2 := (azimuthalBoost_unimodular φ).2
  have hD1 := (dualVersor_conjugate_norm β).1
  have hD2 := (dualVersor_conjugate_norm β).2
  have hVV : (azimuthalBoost φ * dualVersor β) * (dualVersorDagger β * azimuthalBoostDagger φ) =
      cos β • (1 : Bi) := by
    calc (azimuthalBoost φ * dualVersor β) * (dualVersorDagger β * azimuthalBoostDagger φ)
        = azimuthalBoost φ * (dualVersor β * dualVersorDagger β) * azimuthalBoostDagger φ := by
          simp [mul_assoc]
      _ = azimuthalBoost φ * (cos β • (1 : Bi)) * azimuthalBoostDagger φ := by rw [hD1]
      _ = cos β • (azimuthalBoost φ * azimuthalBoostDagger φ) := by
          simp [mul_smul_comm, smul_mul_assoc]
      _ = cos β • (1 : Bi) := by rw [hR1]
  have hVdagV : (dualVersorDagger β * azimuthalBoostDagger φ) * (azimuthalBoost φ * dualVersor β) =
      cos β • (1 : Bi) := by
    calc (dualVersorDagger β * azimuthalBoostDagger φ) * (azimuthalBoost φ * dualVersor β)
        = dualVersorDagger β * (azimuthalBoostDagger φ * azimuthalBoost φ) * dualVersor β := by
          simp [mul_assoc]
      _ = dualVersorDagger β * dualVersor β := by rw [hR2]; simp
      _ = cos β • (1 : Bi) := hD2
  have hWW : (dualVersor β * azimuthalBoost φ) * (azimuthalBoostDagger φ * dualVersorDagger β) =
      cos β • (1 : Bi) := by
    calc (dualVersor β * azimuthalBoost φ) * (azimuthalBoostDagger φ * dualVersorDagger β)
        = dualVersor β * (azimuthalBoost φ * azimuthalBoostDagger φ) * dualVersorDagger β := by
          simp [mul_assoc]
      _ = dualVersor β * dualVersorDagger β := by rw [hR1]; simp
      _ = cos β • (1 : Bi) := hD1
  have hWdagW : (azimuthalBoostDagger φ * dualVersorDagger β) * (dualVersor β * azimuthalBoost φ) =
      cos β • (1 : Bi) := by
    calc (azimuthalBoostDagger φ * dualVersorDagger β) * (dualVersor β * azimuthalBoost φ)
        = azimuthalBoostDagger φ * (dualVersorDagger β * dualVersor β) * azimuthalBoost φ := by
          simp [mul_assoc]
      _ = azimuthalBoostDagger φ * (cos β • (1 : Bi)) * azimuthalBoost φ := by rw [hD2]
      _ = cos β • (azimuthalBoostDagger φ * azimuthalBoost φ) := by
          simp [mul_smul_comm, smul_mul_assoc]
      _ = cos β • (1 : Bi) := by rw [hR2]
  refine ⟨hVV, hWW, ?_, ?_⟩
  · intro X q hX
    constructor
    · set V := azimuthalBoost φ * dualVersor β
      set Vdag := dualVersorDagger β * azimuthalBoostDagger φ
      calc (V * X * Vdag) * (V * X * Vdag)
          = V * X * (Vdag * V) * X * Vdag := by simp [mul_assoc]
        _ = V * X * (cos β • (1 : Bi)) * X * Vdag := by rw [hVdagV]
        _ = cos β • (V * (X * X) * Vdag) := by
            simp [mul_smul_comm, smul_mul_assoc, mul_assoc]
        _ = cos β • (V * (q • (1 : Bi)) * Vdag) := by rw [hX]
        _ = (cos β * q) • (V * Vdag) := by
            simp [mul_smul_comm, smul_mul_assoc, smul_smul]
        _ = (cos β * q) • (cos β • (1 : Bi)) := by rw [hVV]
        _ = (cos β ^ 2 * q) • (1 : Bi) := by rw [smul_smul]; congr 1; ring
    · set W := dualVersor β * azimuthalBoost φ
      set Wdag := azimuthalBoostDagger φ * dualVersorDagger β
      calc (W * X * Wdag) * (W * X * Wdag)
          = W * X * (Wdag * W) * X * Wdag := by simp [mul_assoc]
        _ = W * X * (cos β • (1 : Bi)) * X * Wdag := by rw [hWdagW]
        _ = cos β • (W * (X * X) * Wdag) := by
            simp [mul_smul_comm, smul_mul_assoc, mul_assoc]
        _ = cos β • (W * (q • (1 : Bi)) * Wdag) := by rw [hX]
        _ = (cos β * q) • (W * Wdag) := by
            simp [mul_smul_comm, smul_mul_assoc, smul_smul]
        _ = (cos β * q) • (cos β • (1 : Bi)) := by rw [hWW]
        _ = (cos β ^ 2 * q) • (1 : Bi) := by rw [smul_smul]; congr 1; ring
  · calc (dualVersor β * azimuthalBoost φ) * e0 * (azimuthalBoostDagger φ * dualVersorDagger β)
        = dualVersor β * (azimuthalBoost φ * e0 * azimuthalBoostDagger φ) * dualVersorDagger β := by
          simp [mul_assoc]
      _ = dualVersor β * (cosh φ • e0 + sinh φ • e2) * dualVersorDagger β := by
          rw [azimuthalBoost_on_e0]
      _ = cosh φ • (dualVersor β * e0 * dualVersorDagger β) +
            sinh φ • (dualVersor β * e2 * dualVersorDagger β) := by
          simp [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      _ = cosh φ • ((1 : ℝ) • e0 + (-sin β) • e1) + sinh φ • (cos β • e2) := by
          unfold dualVersor dualVersorDagger
          rw [rest_on_time, rest_on_e2]
      _ = cosh φ • ((1 : ℝ) • e0 + (-sin β) • e1) + (cos β * sinh φ) • e2 := by
          rw [smul_smul, mul_comm (sinh φ) (cos β)]

/-! ### 5. Signed-time Dirac gravitomagnetic couplings (`k = 2, 3, 4`) -/

/-- Exact first-order dispersion shift for coordinate-energy minimal gauge coupling
`c p ↦ c p - E A_g` inside `Ω (α · cP) Ω`:
from `E(A_g)² = Ω⁴ (c p - E(A_g) A_g)² + m² c⁴ Ω²`, we have
`E'(0) = -Ω⁴ c p` (`k = 4`) for EVERY mass `m ≥ 0` (not `k = 2`). -/
theorem dirac_coord_energy_gauge_gives_k4 {Ω c m p E₀ E' : ℝ}
    {E : ℝ → ℝ} (hE0 : E 0 = E₀) (hE0_ne : E₀ ≠ 0)
    (hderiv : HasDerivAt E E' 0)
    (hshell : ∀ a : ℝ, E a ^ 2 = Ω ^ 4 * (c * p - E a * a) ^ 2 + m ^ 2 * c ^ 4 * Ω ^ 2) :
    E' = -(Ω ^ 4 * c * p) := by
  have hL : HasDerivAt (fun a => E a ^ 2) (2 * E₀ * E') 0 := by
    have h := hderiv.pow 2
    rw [hE0] at h
    convert h using 1; ring
  have hinner : HasDerivAt (fun a => c * p - E a * a) (-E₀) 0 := by
    have hmul : HasDerivAt (fun a => E a * a) (E' * 0 + E 0 * 1) 0 :=
      hderiv.mul (hasDerivAt_id 0)
    have hsub := (hasDerivAt_const (0 : ℝ) (c * p)).sub hmul
    convert hsub using 1
    rw [hE0]; ring
  have hsq : HasDerivAt (fun a => (c * p - E a * a) ^ 2) (2 * (c * p) * (-E₀)) 0 := by
    have h := hinner.pow 2
    convert h using 1
    simp
  have hR : HasDerivAt (fun a => Ω ^ 4 * (c * p - E a * a) ^ 2 + m ^ 2 * c ^ 4 * Ω ^ 2)
      (Ω ^ 4 * (2 * (c * p) * (-E₀))) 0 :=
    (hsq.const_mul (Ω ^ 4)).add_const (m ^ 2 * c ^ 4 * Ω ^ 2)
  have hfun : (fun a => E a ^ 2) =
      (fun a => Ω ^ 4 * (c * p - E a * a) ^ 2 + m ^ 2 * c ^ 4 * Ω ^ 2) :=
    funext hshell
  rw [hfun] at hL
  have heq := hL.unique hR
  have hcancel : 2 * E₀ * (E' + Ω ^ 4 * c * p) = 0 := by linarith
  have h2E : 2 * E₀ ≠ 0 := mul_ne_zero two_ne_zero hE0_ne
  linarith [(mul_eq_zero.mp hcancel).resolve_left h2E]

/-- Exact first-order dispersion shift for local-energy minimal gauge coupling
`c p ↦ c p - E_loc A_g` (`E_loc = E / Ω`) inside `Ω (α · cP) Ω`:
from `E(A_g)² = Ω⁴ (c p - (E(A_g) / Ω) A_g)² + m² c⁴ Ω²`, we have
`E'(0) = -Ω³ c p` (`k = 3`) for EVERY mass `m ≥ 0` and nonzero signed `Ω`. -/
theorem dirac_local_energy_gauge_gives_k3 {Ω c m p E₀ E' : ℝ}
    {E : ℝ → ℝ} (hΩ : Ω ≠ 0) (hE0 : E 0 = E₀) (hE0_ne : E₀ ≠ 0)
    (hderiv : HasDerivAt E E' 0)
    (hshell : ∀ a : ℝ, E a ^ 2 = Ω ^ 4 * (c * p - (E a / Ω) * a) ^ 2 + m ^ 2 * c ^ 4 * Ω ^ 2) :
    E' = -(Ω ^ 3 * c * p) := by
  have hL : HasDerivAt (fun a => E a ^ 2) (2 * E₀ * E') 0 := by
    have h := hderiv.pow 2
    rw [hE0] at h
    convert h using 1; ring
  have hinner : HasDerivAt (fun a => c * p - (E a / Ω) * a) (-(E₀ / Ω)) 0 := by
    have hmul : HasDerivAt (fun a => (E a / Ω) * a) ((E' / Ω) * 0 + (E 0 / Ω) * 1) 0 :=
      (hderiv.div_const Ω).mul (hasDerivAt_id 0)
    have hsub := (hasDerivAt_const (0 : ℝ) (c * p)).sub hmul
    convert hsub using 1
    rw [hE0]; ring
  have hsq : HasDerivAt (fun a => (c * p - (E a / Ω) * a) ^ 2) (2 * (c * p) * (-(E₀ / Ω))) 0 := by
    have h := hinner.pow 2
    convert h using 1
    simp
  have hR : HasDerivAt (fun a => Ω ^ 4 * (c * p - (E a / Ω) * a) ^ 2 + m ^ 2 * c ^ 4 * Ω ^ 2)
      (Ω ^ 4 * (2 * (c * p) * (-(E₀ / Ω)))) 0 :=
    (hsq.const_mul (Ω ^ 4)).add_const (m ^ 2 * c ^ 4 * Ω ^ 2)
  have hfun : (fun a => E a ^ 2) =
      (fun a => Ω ^ 4 * (c * p - (E a / Ω) * a) ^ 2 + m ^ 2 * c ^ 4 * Ω ^ 2) :=
    funext hshell
  rw [hfun] at hL
  have heq := hL.unique hR
  have hsimp : Ω ^ 4 * (2 * (c * p) * -(E₀ / Ω)) = -(2 * E₀ * (Ω ^ 3 * c * p)) := by
    field_simp [hΩ]
  rw [hsimp] at heq
  have hcancel : 2 * E₀ * (E' + Ω ^ 3 * c * p) = 0 := by linarith
  have h2E : 2 * E₀ ≠ 0 := mul_ne_zero two_ne_zero hE0_ne
  linarith [(mul_eq_zero.mp hcancel).resolve_left h2E]

private lemma hasDerivAt_fin4_rot {f : ℝ → Fin 4 → ℂ} {f' : Fin 4 → ℂ} {t : ℝ}
    (h : ∀ i : Fin 4, HasDerivAt (fun s => f s i) (f' i) t) : HasDerivAt f f' t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  exact hasFDerivAt_pi.mpr fun i => (h i).hasFDerivAt

private lemma hasDerivAt_mulVec_const_rot (M : Matrix (Fin 4) (Fin 4) ℂ)
    (f : ℝ → Fin 4 → ℂ) (f' : Fin 4 → ℂ) (t : ℝ)
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => M *ᵥ f s) (M *ᵥ f') t := by
  have hcomp : ∀ i : Fin 4, HasDerivAt (fun s => f s i) (f' i) t := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) i).hasFDerivAt.comp_hasDerivAt t hf
  apply hasDerivAt_fin4_rot
  intro i
  have hd0 := (hcomp 0).const_mul (M i 0)
  have hd1 := (hcomp 1).const_mul (M i 1)
  have hd2 := (hcomp 2).const_mul (M i 2)
  have hd3 := (hcomp 3).const_mul (M i 3)
  have hsum := ((hd0.add hd1).add hd2).add hd3
  convert hsum using 1
  · funext s; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma partialDeriv_mulVec_const_rot (M : Matrix (Fin 4) (Fin 4) ℂ)
    (μ : Fin 4) (f : (Fin 4 → ℝ) → (Fin 4 → ℂ)) (x : Fin 4 → ℝ)
    (hf : DifferentiableAt ℝ (fun t : ℝ => f (Function.update x μ t)) (x μ)) :
    partialDeriv μ (fun y => M *ᵥ f y) x = M *ᵥ partialDeriv μ f x :=
  (hasDerivAt_mulVec_const_rot M _ _ (x μ) hf.hasDerivAt).deriv

/-- Rotating flat-chart signed-time Dirac Hamiltonian with Hermitian symmetrized
shift coupling of exponent `k : ℕ`:
`H_{Ω, v}^{(k)} Φ = H_Ω Φ + (1/2) ∑_j [ (Ω^k v_j)(-i ∂_j Φ) + (-i ∂_j)(Ω^k v_j Φ) ]`.
For `k = 2` this is the direct Hermitian `Ω`-sandwich of the shift operator
`Ω · (1/2){v, P} · Ω`; for `k = 3` it is the signed-time release-weighted shift. -/
noncomputable def rotatingDiracHam (k : ℕ) (m : ℝ) (Ω : (Fin 4 → ℝ) → ℝ)
    (v : Fin 3 → (Fin 4 → ℝ) → ℝ) (Φ : (Fin 4 → ℝ) → (Fin 4 → ℂ)) (x : Fin 4 → ℝ) :
    Fin 4 → ℂ :=
  signedDiracHam m Ω Φ x +
    ∑ j : Fin 3,
      ((1 / 2 : ℂ) •
        ((↑(Ω x ^ k * v j x) : ℂ) • ((-Complex.I) • partialDeriv (spatialIdx j) Φ x) +
         (-Complex.I) • partialDeriv (spatialIdx j)
           (fun y => (↑(Ω y ^ k * v j y) : ℂ) • Φ y) x))

/-- **Exact Dual-Map Time-Inversion Intertwining for Rotating Dirac Hamiltonians**:
Applying the internal `Cl(3,1)` pseudoscalar dual map `ω = i γ⁵` intertwines
`H_{Ω, v}^{(k)}` with `H_{-Ω, (-1)^k v}^{(k)}`:
- For even `k` (`k = 2, 4`): `ω H_{Ω, v}^{(k)} = H_{-Ω, v}^{(k)} ω` (same dragging sign in `Ω < 0`).
- For odd `k` (`k = 3`): `ω H_{Ω, v}^{(k)} = H_{-Ω, -v}^{(k)} ω` (frame-dragging reverses in `Ω < 0`). -/
theorem rotatingDiracHam_dual_intertwining (k : ℕ) (m : ℝ) (Ω : (Fin 4 → ℝ) → ℝ)
    (v : Fin 3 → (Fin 4 → ℝ) → ℝ) (Φ : (Fin 4 → ℝ) → (Fin 4 → ℂ)) (x : Fin 4 → ℝ)
    (hΩ : ∀ j : Fin 3,
      DifferentiableAt ℝ (fun t : ℝ => Ω (Function.update x (spatialIdx j) t)) (x (spatialIdx j)))
    (hv : ∀ j : Fin 3,
      DifferentiableAt ℝ (fun t : ℝ => v j (Function.update x (spatialIdx j) t)) (x (spatialIdx j)))
    (hΦ : ∀ j : Fin 3,
      DifferentiableAt ℝ (fun t : ℝ => Φ (Function.update x (spatialIdx j) t)) (x (spatialIdx j))) :
    weylOmega *ᵥ rotatingDiracHam k m Ω v Φ x =
      rotatingDiracHam k m (fun y => -Ω y) (fun j y => (-1 : ℝ) ^ k * v j y)
        (fun y => weylOmega *ᵥ Φ y) x := by
  have hstatic : weylOmega *ᵥ signedDiracHam m Ω Φ x =
      signedDiracHam m (fun y => -Ω y) (fun y => weylOmega *ᵥ Φ y) x :=
    signedDiracHam_dual_intertwining m 0 Ω (fun _ _ => 0) Φ x hΩ hΦ
  have hpow : ∀ y : Fin 4 → ℝ, ∀ j : Fin 3,
      (-Ω y) ^ k * ((-1 : ℝ) ^ k * v j y) = Ω y ^ k * v j y := by
    intro y j
    calc (-Ω y) ^ k * ((-1 : ℝ) ^ k * v j y)
        = ((-1 : ℝ) * Ω y) ^ k * ((-1 : ℝ) ^ k * v j y) := by ring
      _ = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (Ω y ^ k * v j y) := by rw [mul_pow]; ring
      _ = (((-1 : ℝ) * (-1 : ℝ)) ^ k) * (Ω y ^ k * v j y) := by rw [← mul_pow]
      _ = Ω y ^ k * v j y := by norm_num
  have hshift :
      weylOmega *ᵥ (∑ j : Fin 3,
        (1 / 2 : ℂ) •
          ((↑(Ω x ^ k * v j x) : ℂ) • ((-Complex.I) • partialDeriv (spatialIdx j) Φ x) +
           (-Complex.I) • partialDeriv (spatialIdx j)
             (fun y => (↑(Ω y ^ k * v j y) : ℂ) • Φ y) x)) =
      ∑ j : Fin 3,
        (1 / 2 : ℂ) •
          ((↑((-Ω x) ^ k * ((-1 : ℝ) ^ k * v j x)) : ℂ) •
              ((-Complex.I) • partialDeriv (spatialIdx j) (fun y => weylOmega *ᵥ Φ y) x) +
           (-Complex.I) • partialDeriv (spatialIdx j)
             (fun y => (↑((-Ω y) ^ k * ((-1 : ℝ) ^ k * v j y)) : ℂ) • (weylOmega *ᵥ Φ y)) x) := by
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcoeff : DifferentiableAt ℝ
        (fun t : ℝ => (↑(Ω (Function.update x (spatialIdx j) t) ^ k *
          v j (Function.update x (spatialIdx j) t)) : ℂ)) (x (spatialIdx j)) :=
      Complex.ofRealCLM.differentiableAt.comp _ (((hΩ j).pow k).mul (hv j))
    have hprod : DifferentiableAt ℝ
        (fun t : ℝ => (↑(Ω (Function.update x (spatialIdx j) t) ^ k *
          v j (Function.update x (spatialIdx j) t)) : ℂ) •
          Φ (Function.update x (spatialIdx j) t)) (x (spatialIdx j)) :=
      hcoeff.smul (hΦ j)
    have hfun_eq : (fun y => (↑((-Ω y) ^ k * ((-1 : ℝ) ^ k * v j y)) : ℂ) • (weylOmega *ᵥ Φ y)) =
        (fun y => weylOmega *ᵥ ((↑(Ω y ^ k * v j y) : ℂ) • Φ y)) := by
      funext y
      rw [hpow y j, Matrix.mulVec_smul]
    simp only [Matrix.mulVec_smul, Matrix.mulVec_add]
    rw [hpow x j, hfun_eq,
      partialDeriv_mulVec_const_rot weylOmega (spatialIdx j) Φ x (hΦ j),
      partialDeriv_mulVec_const_rot weylOmega (spatialIdx j) _ x hprod]
  unfold rotatingDiracHam
  rw [Matrix.mulVec_add, hstatic, hshift]

/-! ### 6. Exact 2PN weak-field coefficients vs isotropic General Relativity -/

/-- Exact 2PN weak-field algebraic identities under the hyperbolic constitutive law
`U = sinh(β / √2)²`:
1. `Ω(U) = 1 - U + (1/2) U² - (3/10) U³ + O(U⁴)` (`U³` coefficient `-3/10 = -0.30` vs
   isotropic GR `(1 - U/2)/(1 + U/2) = 1 - U + (1/2) U² - (1/4) U³ + O(U⁴)`, i.e. `-0.25`).
2. `n(U) = Ω(U)⁻² = 1 + 2U + 2U² + (8/5) U³ + O(U⁴)` (`U²` coefficient `2.00` vs
   isotropic GR `(1 + U/2)³/(1 - U/2) = 1 + 2U + (7/4) U² + O(U³)`, i.e. `1.75`). -/
theorem weak_field_2pn_coefficients (U : ℝ) :
    (1 - U + U ^ 2 / 2 - (3 / 10 : ℝ) * U ^ 3) ^ 2 *
      (1 + 2 * U + 2 * U ^ 2 + (8 / 5 : ℝ) * U ^ 3) =
      1 - (31 / 20 : ℝ) * U ^ 4 + (7 / 5 : ℝ) * U ^ 5 - (137 / 100 : ℝ) * U ^ 6 +
        (47 / 50 : ℝ) * U ^ 7 - (3 / 10 : ℝ) * U ^ 8 + (18 / 125 : ℝ) * U ^ 9 ∧
    (1 + U / 2) * (1 - U + U ^ 2 / 2 - (1 / 4 : ℝ) * U ^ 3) =
      1 - U / 2 - (1 / 8 : ℝ) * U ^ 4 ∧
    (1 - U / 2) * (1 + 2 * U + (7 / 4 : ℝ) * U ^ 2 + U ^ 3) =
      (1 + U / 2) ^ 3 - (1 / 2 : ℝ) * U ^ 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

end DoubleSpacetimeTheory
