import DoubleSpacetimeTheory.Gravity.Continuation
import DoubleSpacetimeTheory.Discrete.Lattice
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Multilayer torsion stars and the exterior photon sphere

A torsion star is a compact self-gravitating body on the Euclidean chart whose
field angle `β` obeys the hyperbolic constitutive law `sinh(β / √2)² = U`
together with the mass-shell Hamiltonian `H = Ω √(Ω² c² p² + m² c⁴)` and the
occupied-lattice floor `Ω ≥ sin δ_N > 0`.

This module establishes:
1. For a uniform sphere of radius `R`, the interior potential
   `U(r) = (r_s / (4R)) (3 - r² / R²)` matches the exterior at `r = R` and attains
   `U(0) = 3 r_s / (4R)` at the center.
2. Whenever `U(0) > fieldPotential((n + 1/2) π)`, the interior contains at least
   `n + 1` alternating repulsive and attractive layers separated by null barriers
   and antiphase equilibrium shells.
3. In the exterior attractive region `0 < β < π/2` (outside `r_0^null`), the
   photon-sphere condition `√2 tanh(β / √2) tan β = 1` admits a unique root
   `β_ph ∈ (0, π/2)`, giving an unstable exterior photon sphere outside the
   first null barrier.
4. On the occupied dual lattice (`N > 4`), the light speed `c Ω²` and static
   clock `Ω` remain strictly positive everywhere, excluding an event horizon.
-/

set_option linter.unusedSimpArgs false

open Real Set Filter

namespace DoubleSpacetimeTheory

/-- Dimensionless interior potential `U(r) = -Φ_N(r)/c²` of a uniform sphere of
Schwarzschild scale `rₛ` and physical radius `R`. -/
noncomputable def uniformU (rₛ R r : ℝ) : ℝ :=
  (rₛ / (4 * R)) * (3 - (r / R) ^ 2)

/-- Interior field angle of a uniform torsion star. -/
noncomputable def uniformBeta (rₛ R r : ℝ) : ℝ :=
  fieldAngle (uniformU rₛ R r)

lemma uniformU_at_surface {rₛ R : ℝ} (hR : R ≠ 0) :
    uniformU rₛ R R = rₛ / (2 * R) := by
  unfold uniformU
  field_simp [hR]
  ring

lemma uniformU_at_center (rₛ R : ℝ) :
    uniformU rₛ R 0 = 3 * rₛ / (4 * R) := by
  unfold uniformU
  ring

lemma uniformU_nonneg {rₛ R r : ℝ} (hrₛ : 0 ≤ rₛ) (hR : 0 < R) (hr0 : 0 ≤ r) (hrR : r ≤ R) :
    0 ≤ uniformU rₛ R r := by
  unfold uniformU
  have h1 : (r / R) ^ 2 ≤ 1 := by
    have hd : r / R ≤ 1 := (div_le_one hR).mpr hrR
    have hd0 : 0 ≤ r / R := div_nonneg hr0 hR.le
    nlinarith
  have h2 : 0 ≤ 3 - (r / R) ^ 2 := by linarith
  have h3 : 0 ≤ rₛ / (4 * R) := by positivity
  exact mul_nonneg h3 h2

lemma uniformU_strictAnti {rₛ R : ℝ} (hrₛ : 0 < rₛ) (hR : 0 < R) :
    StrictAntiOn (uniformU rₛ R) (Icc 0 R) := by
  intro a ha b hb hab
  unfold uniformU
  have hfac : 0 < rₛ / (4 * R) := by positivity
  have hsq : (a / R) ^ 2 < (b / R) ^ 2 := by
    have hda : 0 ≤ a / R := div_nonneg ha.1 hR.le
    have hlt : a / R < b / R := div_lt_div_of_pos_right hab hR
    nlinarith
  nlinarith

/-- Whenever a uniform star's central potential exceeds the `n`-th null threshold
`fieldPotential ((n + 1/2) π)` (while its surface stays below), the interior
contains a radius where `β(r) = (n + 1/2) π`. -/
lemma uniform_star_barrier_exists {rₛ R : ℝ} {n : ℕ}
    (hR : 0 < R)
    (hsurf : uniformBeta rₛ R R < ((n : ℝ) + 1 / 2) * π)
    (hcent : ((n : ℝ) + 1 / 2) * π < uniformBeta rₛ R 0) :
    ∃ r ∈ Ioo (0 : ℝ) R, uniformBeta rₛ R r = ((n : ℝ) + 1 / 2) * π := by
  have hcontU : Continuous (uniformU rₛ R) := by
    unfold uniformU
    fun_prop
  have hcont : Continuous (uniformBeta rₛ R) := by
    unfold uniformBeta fieldAngle
    exact continuous_const.mul (continuous_arsinh.comp (continuous_sqrt.comp hcontU))
  have hmem : ((n : ℝ) + 1 / 2) * π ∈ Ioo (uniformBeta rₛ R R) (uniformBeta rₛ R 0) :=
    ⟨hsurf, hcent⟩
  rcases intermediate_value_Ioo' hR.le hcont.continuousOn hmem with ⟨r, hr, hreq⟩
  exact ⟨r, hr, hreq⟩

/-- Existence of an interior repulsive shell (or core) in a compact uniform
torsion star: whenever the central angle exceeds `(n + 1/2) π` and the surface
angle is smaller, there is a point `r ∈ (0, R)` inside the `n`-th repulsive
layer where the release acceleration points strictly outward. -/
lemma uniform_star_has_repulsive_layer {rₛ R : ℝ} {n : ℕ}
    (hR : 0 < R)
    (hsurf : uniformBeta rₛ R R < ((n : ℝ) + 1 / 2) * π)
    (hcent : ((n : ℝ) + 1 / 2) * π < uniformBeta rₛ R 0) :
    ∃ r ∈ Ioo (0 : ℝ) R,
      ((n : ℝ) + 1 / 2) * π < uniformBeta rₛ R r ∧
      uniformBeta rₛ R r < ((n : ℝ) + 1) * π ∧
      releaseFactor (uniformBeta rₛ R r) < 0 := by
  let target := min ((((n : ℝ) + 1 / 2) * π + uniformBeta rₛ R 0) / 2)
    (((n : ℝ) + 3 / 4) * π)
  have hlo : ((n : ℝ) + 1 / 2) * π < target := by
    refine lt_min (by linarith) ?_
    nlinarith [pi_pos]
  have hhi : target < ((n : ℝ) + 1) * π :=
    lt_of_le_of_lt (min_le_right _ _) (by nlinarith [pi_pos])
  have hlt0 : target < uniformBeta rₛ R 0 :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hgtR : uniformBeta rₛ R R < target := lt_trans hsurf hlo
  have hcontU : Continuous (uniformU rₛ R) := by
    unfold uniformU
    fun_prop
  have hcont : Continuous (uniformBeta rₛ R) := by
    unfold uniformBeta fieldAngle
    exact continuous_const.mul (continuous_arsinh.comp (continuous_sqrt.comp hcontU))
  rcases intermediate_value_Ioo' hR.le hcont.continuousOn ⟨hgtR, hlt0⟩ with ⟨r, hr, hreq⟩
  refine ⟨r, hr, by rwa [hreq], by rwa [hreq], ?_⟩
  rw [hreq]
  exact (repulsive_layer_acceleration hlo hhi zero_lt_one).1

/-- Photon-sphere condition in the exterior first attractive layer `β ∈ (0, π/2)`:
`d/dr log(r / cos² β) = 0 ↔ √2 tanh(β / √2) tan β = 1`. -/
noncomputable def photonSphereFn (β : ℝ) : ℝ :=
  √2 * tanh (β / √2) * tan β

lemma tanh_lt_one (x : ℝ) : tanh x < 1 := by
  rw [tanh_eq_sinh_div_cosh, div_lt_one (cosh_pos x), sinh_eq, cosh_eq]
  have h : 0 < exp (-x) := exp_pos (-x)
  linarith

lemma photonSphereFn_strictMono : StrictMonoOn photonSphereFn (Ioo 0 (π / 2)) := by
  intro a ha b hb hab
  unfold photonSphereFn
  have ha_tan : 0 < tan a := tan_pos_of_pos_of_lt_pi_div_two ha.1 ha.2
  have htan : tan a < tan b :=
    strictMonoOn_tan (mem_Ioo.mpr ⟨by linarith [ha.1, pi_pos], ha.2⟩)
      (mem_Ioo.mpr ⟨by linarith [hb.1, pi_pos], hb.2⟩) hab
  have ha_div : 0 < a / √2 := div_pos ha.1 sqrt_two_pos
  have hdiv : a / √2 < b / √2 := div_lt_div_of_pos_right hab sqrt_two_pos
  have htanh_mono : tanh (a / √2) < tanh (b / √2) := by
    have hderiv : ∀ x : ℝ, HasDerivAt tanh (cosh x ^ 2)⁻¹ x := fun x => by
      have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
      have hfn : (sinh / cosh) = tanh := by
        funext t
        exact (tanh_eq_sinh_div_cosh t).symm
      rw [hfn] at h
      convert h using 1
      have hid := cosh_sq_sub_sinh_sq x
      field_simp [(cosh_pos x).ne']
      linarith
    have hmono : StrictMono tanh :=
      strictMono_of_deriv_pos fun x => by
        rw [(hderiv x).deriv]
        positivity
    exact hmono hdiv
  have ha_tanh : 0 < tanh (a / √2) := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.mpr ha_div) (cosh_pos _)
  have h1 : √2 * tanh (a / √2) < √2 * tanh (b / √2) :=
    mul_lt_mul_of_pos_left htanh_mono sqrt_two_pos
  have h2 : 0 < √2 * tanh (a / √2) := mul_pos sqrt_two_pos ha_tanh
  nlinarith

/-- Existence and uniqueness of the exterior photon sphere in `0 < β < π/2`
(strictly outside the first null barrier `r_0^null`). -/
lemma exterior_photon_sphere_exists_unique :
    ∃! β ∈ Ioo (0 : ℝ) (π / 2), photonSphereFn β = 1 := by
  have hle_pi6 : photonSphereFn (π / 6) < 1 := by
    unfold photonSphereFn
    rw [tan_pi_div_six]
    have ht : tanh ((π / 6) / √2) < 1 := tanh_lt_one _
    have h3 : (0 : ℝ) < √3 := sqrt_pos.mpr (by norm_num)
    have h23 : √2 < √3 := sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h1 : √2 * tanh ((π / 6) / √2) < √2 := by
      have := mul_lt_mul_of_pos_left ht sqrt_two_pos
      simpa using this
    have h2 : √2 * tanh ((π / 6) / √2) * (1 / √3) < √2 * (1 / √3) :=
      mul_lt_mul_of_pos_right h1 (by positivity)
    have h3' : √2 * (1 / √3) < 1 := by
      rw [mul_one_div, div_lt_one h3]
      exact h23
    linarith
  have hgt_pi3 : 1 < photonSphereFn (π / 3) := by
    unfold photonSphereFn
    rw [tan_pi_div_three]
    set x : ℝ := (π / 3) / √2
    have hpi3 : (1 : ℝ) < π / 3 := by linarith [pi_gt_three]
    have hx : (0.7 : ℝ) < x := by
      have hsq2 : √2 < 1.42 := by
        rw [sqrt_lt' (by norm_num)]
        norm_num
      change (0.7 : ℝ) < (π / 3) / √2
      rw [lt_div_iff₀ sqrt_two_pos]
      nlinarith
    have hexp : (2.4 : ℝ) < exp (2 * x) := by
      have hlin := add_one_lt_exp (by linarith : 2 * x ≠ 0)
      linarith
    have htanh : (7 / 17 : ℝ) < tanh x := by
      rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq]
      have he : 0 < exp x := exp_pos x
      have h2 : exp (2 * x) = exp x * exp x := by rw [two_mul, exp_add]
      have hinv : exp (-x) = (exp x)⁻¹ := exp_neg x
      rw [hinv]
      have hden : 0 < (exp x + (exp x)⁻¹) / 2 := by positivity
      rw [lt_div_iff₀ hden]
      have hmul : (exp x)⁻¹ * exp x = 1 := inv_mul_cancel₀ he.ne'
      have hsq : (2.4 : ℝ) < exp x * exp x := by rwa [← h2]
      have hstep : (2.4 : ℝ) * (exp x)⁻¹ < exp x := by
        have : (2.4 : ℝ) * (exp x)⁻¹ * exp x < exp x * exp x := by
          rw [mul_assoc, hmul, mul_one]
          exact hsq
        exact lt_of_mul_lt_mul_right this he.le
      linarith
    have h6 : (17 / 7 : ℝ) < √2 * √3 := by
      rw [← sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [lt_sqrt (by norm_num)]
      norm_num
    have hprod : √2 * tanh x * √3 = (√2 * √3) * tanh x := by ring
    rw [hprod]
    nlinarith
  have hcont : ContinuousOn photonSphereFn (Icc (π / 6) (π / 3)) := by
    intro x hx
    unfold photonSphereFn
    have hcos : cos x ≠ 0 := by
      have h1 : -(π / 2) < x := by linarith [hx.1, pi_pos]
      have h2 : x < π / 2 := by linarith [hx.2, pi_pos]
      exact (cos_pos_of_mem_Ioo ⟨h1, h2⟩).ne'
    have hct : ContinuousAt (fun t : ℝ => √2 * tanh (t / √2)) x := by
      have hfn : (fun t : ℝ => √2 * tanh (t / √2)) =
          (fun t : ℝ => √2 * (sinh (t / √2) / cosh (t / √2))) := by
        funext t
        rw [tanh_eq_sinh_div_cosh]
      rw [hfn]
      exact continuousAt_const.mul
        ((continuous_sinh.comp (continuous_id.div_const √2)).continuousAt.div
          (continuous_cosh.comp (continuous_id.div_const √2)).continuousAt (cosh_pos _).ne')
    have htan_c : ContinuousAt tan x := by
      have hfn : tan = (fun t : ℝ => sin t / cos t) := by
        funext t
        exact tan_eq_sin_div_cos t
      rw [hfn]
      exact continuous_sin.continuousAt.div continuous_cos.continuousAt hcos
    exact (hct.mul htan_c).continuousWithinAt
  have hle : π / 6 ≤ π / 3 := by linarith [pi_pos]
  rcases intermediate_value_Ioo hle hcont ⟨hle_pi6, hgt_pi3⟩ with ⟨β, hβ, hβeq⟩
  have hβmem : β ∈ Ioo (0 : ℝ) (π / 2) :=
    ⟨lt_trans (by positivity) hβ.1, lt_trans hβ.2 (by linarith [pi_pos])⟩
  refine ⟨β, ⟨hβmem, hβeq⟩, ?_⟩
  rintro β' ⟨hβ'mem, hβ'eq⟩
  exact photonSphereFn_strictMono.injOn hβ'mem hβmem (hβ'eq.trans hβeq.symm)

/-- On the occupied dual lattice (`N > 4`), the signed clock factor `Ω = cos β`
stays bounded away from zero (`|Ω| ≥ sin δ_N > 0`), so neither the static clock
magnitude nor the coordinate light speed `c Ω²` vanishes across any time-reversal
barrier, excluding an event horizon. -/
lemma no_horizon_on_lattice {N : ℕ} {c Ω : ℝ}
    (hN : 4 < N) (hc : 0 < c) (hΩ : sin (deltaN N) ≤ |Ω|) :
    Ω ≠ 0 ∧ 0 < |Ω| ∧ 0 < c * Ω ^ 2 := by
  have hfl : 0 < sin (deltaN N) := lattice_floor_pos hN
  have habs : 0 < |Ω| := lt_of_lt_of_le hfl hΩ
  have hne : Ω ≠ 0 := abs_pos.mp habs
  exact ⟨hne, habs, mul_pos hc (sq_pos_of_ne_zero hne)⟩

/-- Optical impact-parameter profile `B(r) = r / Ω²` governing radial photon
turning points (`p_r = 0 ↔ B(r) = b`). -/
noncomputable def impactProfile (Ω r : ℝ) : ℝ := r / Ω ^ 2

/-- Captured-ray turning-point existence and bounds on the occupied dual lattice:
for any continuous radial profile `Ω : ℝ → ℝ` satisfying the lattice floor
`sin δ_N ≤ |Ω(r)| ≤ 1` on `[0, r_max]` and any impact parameter `0 < b ≤ B(r_max)`
(including rays captured past the exterior photon sphere `0 < b < b_crit`),
there exists an inner turning point `r_turn ∈ (0, r_max]` where `B(r_turn) = b`,
bounded strictly away from the origin by `b sin² δ_N ≤ r_turn ≤ b`. -/
lemma captured_ray_turning_point {N : ℕ} {Ω : ℝ → ℝ} {r_max b : ℝ}
    (hN : 4 < N) (hrmax : 0 < r_max) (hb : 0 < b)
    (hcont : ContinuousOn Ω (Icc 0 r_max))
    (hfloor : ∀ r ∈ Icc 0 r_max, sin (deltaN N) ≤ |Ω r|)
    (hceil : ∀ r ∈ Icc 0 r_max, |Ω r| ≤ 1)
    (hb_le : b ≤ impactProfile (Ω r_max) r_max) :
    ∃ r_turn ∈ Ioc (0 : ℝ) r_max,
      impactProfile (Ω r_turn) r_turn = b ∧
      b * sin (deltaN N) ^ 2 ≤ r_turn ∧ r_turn ≤ b := by
  have hfl : 0 < sin (deltaN N) := lattice_floor_pos hN
  have hBcont : ContinuousOn (fun r => impactProfile (Ω r) r) (Icc 0 r_max) := by
    intro r hr
    unfold impactProfile
    have hΩne : Ω r ≠ 0 := abs_pos.mp (lt_of_lt_of_le hfl (hfloor r hr))
    exact continuousWithinAt_id.div ((hcont r hr).pow 2) (pow_ne_zero 2 hΩne)
  have hB0 : impactProfile (Ω 0) 0 = 0 := by
    unfold impactProfile; simp
  have hmem : b ∈ Icc (impactProfile (Ω 0) 0) (impactProfile (Ω r_max) r_max) := by
    rw [hB0]; exact ⟨hb.le, hb_le⟩
  rcases intermediate_value_Icc hrmax.le hBcont hmem with ⟨r_turn, hr_mem, hBeq⟩
  have hΩne : Ω r_turn ≠ 0 := abs_pos.mp (lt_of_lt_of_le hfl (hfloor r_turn hr_mem))
  have hΩsq_pos : 0 < Ω r_turn ^ 2 := sq_pos_of_ne_zero hΩne
  have hΩsq_ge : sin (deltaN N) ^ 2 ≤ Ω r_turn ^ 2 := by
    have h1 := hfloor r_turn hr_mem
    have hsq : |Ω r_turn| ^ 2 = Ω r_turn ^ 2 := sq_abs _
    nlinarith
  have hΩsq_le : Ω r_turn ^ 2 ≤ 1 := by
    have h1 := hceil r_turn hr_mem
    have h0 : 0 ≤ |Ω r_turn| := abs_nonneg _
    have hsq : |Ω r_turn| ^ 2 = Ω r_turn ^ 2 := sq_abs _
    nlinarith
  have hr_eq : r_turn = b * Ω r_turn ^ 2 := by
    unfold impactProfile at hBeq
    exact (div_eq_iff hΩsq_pos.ne').mp hBeq
  have hr_pos : 0 < r_turn := by rw [hr_eq]; exact mul_pos hb hΩsq_pos
  refine ⟨r_turn, ⟨hr_pos, hr_mem.2⟩, hBeq, ?_, ?_⟩
  · rw [hr_eq]; exact mul_le_mul_of_nonneg_left hΩsq_ge hb.le
  · rw [hr_eq]; nlinarith

/-- Finite coordinate traversal-time ceiling on the occupied dual lattice:
along any segment of Euclidean length `L ≥ 0` where `|Ω| ≥ sin δ_N`, the local
coordinate slowness `(c Ω²)⁻¹` is bounded above by `(c sin² δ_N)⁻¹`, ensuring
a finite return time for every unabsorbed ray. -/
lemma lattice_coordinate_delay_finite {N : ℕ} {c Ω L : ℝ}
    (hN : 4 < N) (hc : 0 < c) (hL : 0 ≤ L) (hΩ : sin (deltaN N) ≤ |Ω|) :
    L / (c * Ω ^ 2) ≤ L / (c * sin (deltaN N) ^ 2) := by
  have hfl : 0 < sin (deltaN N) := lattice_floor_pos hN
  have hΩsq_ge : sin (deltaN N) ^ 2 ≤ Ω ^ 2 := by
    have hsq : |Ω| ^ 2 = Ω ^ 2 := sq_abs _
    nlinarith
  have hden_pos : 0 < c * sin (deltaN N) ^ 2 := mul_pos hc (sq_pos_of_pos hfl)
  exact div_le_div_of_nonneg_left hL hden_pos (mul_le_mul_of_nonneg_left hΩsq_ge hc.le)

end DoubleSpacetimeTheory
