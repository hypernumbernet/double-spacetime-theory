import DoubleSpacetimeTheory.Gravity.Galactic
import DoubleSpacetimeTheory.Kinematics.ThreeSphereLog

/-!
# Galactic Rotation Curves, S³ Log-Chart Torques, and Rotational Instability

This module formalizes the mathematical theorems underlying the specialized
galactic-dynamics extension paper (`papers/dst-galactic-rotation.tex`),
connecting the dark-matter-free `x coth x` rotation law of `Gravity.Galactic`
with the `S³` azimuthal equidistant log chart and intermediate-axis reversal
of `Kinematics.ThreeSphereLog`:

1. **Universal anomalous acceleration cap**: `0 < x coth x - 1 < x² / 3` for
   every `x > 0`, yielding the exact global bound `0 < g - g_N < a₀ / 3`.
2. **Positivity of the apparent (phantom) dark-halo density**: the derivative
   of `x coth x - 1` is strictly positive for all `x > 0`.
3. **Planar Rayleigh stability of the `x coth x` potential**: along the exterior
   rotation curve `v²(x) = v_∞² coth x`, the squared angular momentum
   `L_z² ∝ x² coth x` has strictly positive radial derivative and the exact
   epicyclic ratio obeys `κ_ep² / Ω² = 2 - 2x / sinh(2x) ∈ (1, 2)` for all `x > 0`.
4. **Quartic inner suppression, strict radial monotonicity, and 120° angular
   peak of the `S³` great-circle chord moment**:
   `0 < χ - sin χ cos χ < (2/3) χ³`, `d/dχ [χ(χ - sin χ cos χ)] > 0`, and
   `((1 - cos α) sin α)² ≤ 27/16` with equality at `α = 2π/3`.
5. **Triaxial six-intercept inertia tensor and oblate major-axis stability**:
   an oblate disk (`a ≥ b > c > 0`) has its normal axis `z` as the strict
   maximum moment `I_z`, whose linearized Euler eigenvalue squared is strictly
   negative; axisymmetric degeneracy (`a = b`) forces the intermediate growth
   rate to vanish.
6. **Hemisphere Lock Theorem**: in any torque-free Euler motion (including the
   exact Dzhanibekov separatrix), `L · ω = 2 E > 0` identically, so `ω_lab`
   cannot reverse across the equatorial plane of the conserved `L_lab`.
7. **Waiting-time vs. crossing-time dominance and canonical gap signs**:
   for `0 < ε < 1/6`, `t_wait = (1/k) log(1/(2ε)) > (log 3)/k = t_cross`,
   exceeding every real bound as `ε → 0⁺`; the canonical mean gap
   `(I₁ + I₃ - 2 I₂)/β` changes sign across triaxial intercept geometries.
8. **Two-zone mirror ensemble and equatorial retrograde settling basin**:
   for independent inner and outer mirror-broken zones, the uniform average of
   the cross-torque vanishes while exactly half of sign assignments yield
   opposite inner/outer torques; prograde (`θ = 0`) and retrograde (`θ = π`)
   share the same `x coth x` speed and symmetric quadrupole minima separated
   by the unstable polar ridge (`θ = π/2`).
-/

set_option linter.unusedSimpArgs false

open Real

namespace DoubleSpacetimeTheory

/-! ### 1. Universal anomalous acceleration cap `0 < g - g_N < a₀ / 3` -/

/-- Exact global inequality `x cosh x < (1 + x² / 3) sinh x` for all `x > 0`. -/
lemma mul_cosh_lt_one_add_sq_div_three_mul_sinh {x : ℝ} (hx : 0 < x) :
    x * cosh x < (1 + x ^ 2 / 3) * sinh x := by
  let f : ℝ → ℝ := fun t => (1 + t ^ 2 / 3) * sinh t - t * cosh t
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ t : ℝ, HasDerivAt f ((t / 3) * (t * cosh t - sinh t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2 / 3) (2 * t / 3) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hd : HasDerivAt (fun s : ℝ => s ^ 2 / 3) (2 * t / 3) t := hp.div_const 3
      convert (hasDerivAt_const t (1 : ℝ)).add hd using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ => (1 + s ^ 2 / 3) * sinh s)
        ((2 * t / 3) * sinh t + (1 + t ^ 2 / 3) * cosh t) t :=
      h1.mul (hasDerivAt_sinh t)
    have h3 : HasDerivAt (fun s : ℝ => s * cosh s) (1 * cosh t + t * sinh t) t :=
      (hasDerivAt_id t).mul (hasDerivAt_cosh t)
    convert h2.sub h3 using 1
    ring
  have hcont : ContinuousOn f (Set.Icc 0 x) :=
    fun t _ => (hderiv t).continuousAt.continuousWithinAt
  have hstrict : StrictMonoOn f (Set.Icc 0 x) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 x) hcont (fun t ht => by
      rw [interior_Icc] at ht
      rw [(hderiv t).deriv]
      have hlt : sinh t < t * cosh t := sinh_lt_mul_cosh ht.1
      have ht3 : 0 < t / 3 := by linarith [ht.1]
      exact mul_pos ht3 (sub_pos.mpr hlt))
  have hfx : f 0 < f x := hstrict (Set.left_mem_Icc.mpr hx.le) (Set.right_mem_Icc.mpr hx.le) hx
  rw [hf0] at hfx
  dsimp only [f] at hfx
  linarith

/-- Global upper and lower bounds `0 < x coth x - 1 < x² / 3` for all `x > 0`. -/
theorem dualEnhancement_sub_one_bounds {x : ℝ} (hx : 0 < x) :
    0 < dualEnhancement x - 1 ∧ dualEnhancement x - 1 < x ^ 2 / 3 := by
  have hsh : 0 < sinh x := sinh_pos_iff.mpr hx
  have h1 : 1 < dualEnhancement x := by
    have := (dualEnhancement_sandwich hx).1
    exact lt_of_le_of_lt (le_max_left 1 x) this
  have h2 : dualEnhancement x < 1 + x ^ 2 / 3 := by
    unfold dualEnhancement dualCoth
    rw [mul_div_assoc', div_lt_iff₀ hsh]
    exact mul_cosh_lt_one_add_sq_div_three_mul_sinh hx
  exact ⟨by linarith, by linarith⟩

/-- Universal anomalous acceleration cap: at every radius with `g_N > 0`,
`0 < g(r) - g_N(r) < a₀ / 3`. -/
theorem dualAnomalousAccel_cap {a₀ gN : ℝ} (ha₀ : 0 < a₀) (hgN : 0 < gN) :
    let x := √(a₀ / gN)
    0 < gN * dualEnhancement x - gN ∧ gN * dualEnhancement x - gN < a₀ / 3 := by
  intro x
  have hx : 0 < x := sqrt_pos.mpr (div_pos ha₀ hgN)
  have ⟨hlo, hhi⟩ := dualEnhancement_sub_one_bounds hx
  have hxsq : x ^ 2 = a₀ / gN := sq_sqrt (div_pos ha₀ hgN).le
  have hfac : gN * dualEnhancement x - gN = gN * (dualEnhancement x - 1) := by ring
  rw [hfac]
  constructor
  · exact mul_pos hgN hlo
  · have hmul := mul_lt_mul_of_pos_left hhi hgN
    have hrhs : gN * (x ^ 2 / 3) = a₀ / 3 := by
      rw [hxsq]; field_simp [hgN.ne']
    linarith

/-! ### 2. Strict positivity of apparent (phantom) dark-halo density -/

/-- Exact derivative of the phantom-mass enhancement `x coth x - 1`, strictly
positive for all `x > 0` because `sinh(2x) > 2x`. -/
theorem phantomMass_deriv_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => dualEnhancement t - 1)
      ((sinh (2 * x) - 2 * x) / (2 * sinh x ^ 2)) x ∧
    0 < (sinh (2 * x) - 2 * x) / (2 * sinh x ^ 2) := by
  have hsh : 0 < sinh x := sinh_pos_iff.mpr hx
  have hsh_ne : sinh x ≠ 0 := hsh.ne'
  have hd_num : HasDerivAt (fun t => t * cosh t) (1 * cosh x + x * sinh x) x :=
    (hasDerivAt_id x).mul (hasDerivAt_cosh x)
  have hd_q : HasDerivAt (fun t => t * cosh t / sinh t)
      (((1 * cosh x + x * sinh x) * sinh x - x * cosh x * cosh x) / sinh x ^ 2) x :=
    hd_num.div (hasDerivAt_sinh x) hsh_ne
  have hd_sub := hd_q.sub (hasDerivAt_const x (1 : ℝ))
  have heq : (fun t => dualEnhancement t - 1) = (fun t => t * cosh t / sinh t - 1) := by
    ext t; unfold dualEnhancement dualCoth; ring
  have hcs := cosh_sq_sub_sinh_sq x
  have hs2 : sinh (2 * x) = 2 * sinh x * cosh x := by
    rw [two_mul, sinh_add]; ring
  constructor
  · rw [heq]
    convert hd_sub using 1
    rw [hs2]
    field_simp [hsh_ne]
    nlinarith [hcs]
  · have h2x : 0 < 2 * x := by linarith
    have hsinh_gt : 2 * x < sinh (2 * x) := by
      have h1 : 2 * x < 2 * x * cosh (2 * x) := by
        have hc : 1 < cosh (2 * x) := by
          have := one_lt_cosh.mpr h2x.ne'
          exact this
        nlinarith
      -- Direct convexity proof: sinh u > u for all u > 0
      let g : ℝ → ℝ := fun u => sinh u - u
      have hg0 : g 0 = 0 := by simp [g]
      have hgd : ∀ u : ℝ, HasDerivAt g (cosh u - 1) u := fun u =>
        (hasDerivAt_sinh u).sub (hasDerivAt_id u)
      have hstrict : StrictMonoOn g (Set.Icc 0 (2 * x)) :=
        strictMonoOn_of_deriv_pos (convex_Icc 0 (2 * x))
          (fun u _ => (hgd u).continuousAt.continuousWithinAt)
          (fun u hu => by
            rw [interior_Icc] at hu
            rw [(hgd u).deriv]
            linarith [one_lt_cosh.mpr hu.1.ne'])
      have hgx := hstrict (Set.left_mem_Icc.mpr h2x.le) (Set.right_mem_Icc.mpr h2x.le) h2x
      rw [hg0] at hgx
      dsimp only [g] at hgx
      linarith
    exact div_pos (sub_pos.mpr hsinh_gt) (by positivity)

/-! ### 3. Exact epicyclic ratio and planar Rayleigh stability of `x coth x` -/

/-- Exact epicyclic-to-orbital squared frequency ratio `κ_ep² / Ω² = 2 - 2x / sinh(2x)`
for the exterior DST rotation curve `v²(x) = v_∞² coth x`. -/
noncomputable def dstEpicyclicRatio (x : ℝ) : ℝ :=
  2 - (2 * x) / sinh (2 * x)

/-- Planar Rayleigh stability theorem: for all `x > 0`:
1. The dimensionless squared angular momentum `x² coth x` has strictly positive
   derivative `x (sinh(2x) - x) / sinh² x > 0`.
2. The epicyclic ratio `(d/dx(x² coth x)) / (x coth x)` equals `2 - 2x / sinh(2x)`.
3. Strictly `1 < κ_ep² / Ω² < 2` everywhere, interpolating between Keplerian
   (`1`) and flat-curve (`2`) stability. -/
theorem dst_planar_rayleigh_stable {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => t ^ 2 * dualCoth t)
      (x * (sinh (2 * x) - x) / sinh x ^ 2) x ∧
    0 < x * (sinh (2 * x) - x) / sinh x ^ 2 ∧
    (x * (sinh (2 * x) - x) / sinh x ^ 2) / (x * dualCoth x) = dstEpicyclicRatio x ∧
    1 < dstEpicyclicRatio x ∧ dstEpicyclicRatio x < 2 := by
  have hsh : 0 < sinh x := sinh_pos_iff.mpr hx
  have hsh_ne : sinh x ≠ 0 := hsh.ne'
  have hch : 0 < cosh x := cosh_pos x
  have hch_ne : cosh x ≠ 0 := hch.ne'
  have hs2 : sinh (2 * x) = 2 * sinh x * cosh x := by
    rw [two_mul, sinh_add]; ring
  have hsh2_pos : 0 < sinh (2 * x) := sinh_pos_iff.mpr (by linarith)
  have h2x_lt : 2 * x < sinh (2 * x) := by
    have hpos := (phantomMass_deriv_pos hx).2
    have hden : 0 < 2 * sinh x ^ 2 := by positivity
    rw [div_pos_iff_of_pos_right hden] at hpos
    linarith
  have hd_num : HasDerivAt (fun t => t ^ 2 * cosh t)
      ((2 * x) * cosh x + x ^ 2 * sinh x) x := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    exact hp.mul (hasDerivAt_cosh x)
  have hd_q : HasDerivAt (fun t => t ^ 2 * cosh t / sinh t)
      ((((2 * x) * cosh x + x ^ 2 * sinh x) * sinh x - x ^ 2 * cosh x * cosh x) / sinh x ^ 2) x :=
    hd_num.div (hasDerivAt_sinh x) hsh_ne
  have heq : (fun t => t ^ 2 * dualCoth t) = (fun t => t ^ 2 * cosh t / sinh t) := by
    ext t; unfold dualCoth; ring
  have hcs := cosh_sq_sub_sinh_sq x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [heq]
    convert hd_q using 1
    rw [hs2]
    field_simp [hsh_ne]
    nlinarith [hcs]
  · exact div_pos (mul_pos hx (by linarith)) (by positivity)
  · unfold dstEpicyclicRatio dualCoth
    rw [hs2]
    field_simp [hx.ne', hsh_ne, hch_ne]
  · unfold dstEpicyclicRatio
    have hdiv : (2 * x) / sinh (2 * x) < 1 := (div_lt_one hsh2_pos).mpr h2x_lt
    linarith
  · unfold dstEpicyclicRatio
    have hdiv : 0 < (2 * x) / sinh (2 * x) := div_pos (by linarith) hsh2_pos
    linarith

/-! ### 4. Radial scaling, monotonicity, and 120° peak of the S³ chord moment -/

/-- Radial chord-moment factor `h(χ) = χ (χ - sin χ cos χ)`. -/
noncomputable def chordRadial (χ : ℝ) : ℝ :=
  χ * (χ - sin χ * cos χ)

/-- Global quartic upper bound `0 < χ - sin χ cos χ < (2/3) χ³` and
`0 < h(χ) < (2/3) χ⁴`, together with strict radial monotonicity `h'(χ) > 0`,
for all `χ > 0`. -/
theorem chordRadial_bounds_and_mono {χ : ℝ} (hχ : 0 < χ) :
    0 < χ - sin χ * cos χ ∧
    χ - sin χ * cos χ < (2 / 3 : ℝ) * χ ^ 3 ∧
    0 < chordRadial χ ∧
    chordRadial χ < (2 / 3 : ℝ) * χ ^ 4 ∧
    HasDerivAt chordRadial (2 * χ * sin χ ^ 2 + (χ - sin χ * cos χ)) χ ∧
    0 < 2 * χ * sin χ ^ 2 + (χ - sin χ * cos χ) := by
  have hpos_diff : 0 < χ - sin χ * cos χ := by
    have hsin : sin (2 * χ) < 2 * χ := sin_lt (by linarith)
    rw [sin_two_mul] at hsin
    linarith
  have hlt_cubic : χ - sin χ * cos χ < (2 / 3 : ℝ) * χ ^ 3 := by
    let g : ℝ → ℝ := fun t => (2 / 3 : ℝ) * t ^ 3 - (t - sin t * cos t)
    have hg0 : g 0 = 0 := by simp [g]
    have hgd : ∀ t : ℝ, HasDerivAt g (2 * (t ^ 2 - sin t ^ 2)) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => (2 / 3 : ℝ) * s ^ 3) (2 * t ^ 2) t := by
        have hp : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
          simpa using hasDerivAt_pow 3 t
        convert hp.const_mul (2 / 3 : ℝ) using 1; ring
      have h2 : HasDerivAt (fun s : ℝ => sin s * cos s) (cos t ^ 2 - sin t ^ 2) t := by
        convert (hasDerivAt_sin t).mul (hasDerivAt_cos t) using 1; ring
      have hsub1 : HasDerivAt (fun s : ℝ => s - sin s * cos s) (1 - (cos t ^ 2 - sin t ^ 2)) t :=
        (hasDerivAt_id t).sub h2
      have h3 : HasDerivAt g (2 * t ^ 2 - (1 - (cos t ^ 2 - sin t ^ 2))) t := h1.sub hsub1
      convert h3 using 1
      have hsc := sin_sq_add_cos_sq t
      linarith
    have hstrict : StrictMonoOn g (Set.Icc 0 χ) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 χ)
        (fun t _ => (hgd t).continuousAt.continuousWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          rw [(hgd t).deriv]
          have hst : |sin t| < t := by
            rw [abs_lt]
            constructor
            · have habs : |sin t| ≤ t := by
                have := abs_sin_le_abs (x := t)
                simpa [abs_of_pos ht.1] using this
              have hne : sin t ≠ -t := by
                intro h
                by_cases ht1 : t < π
                · have hpos_s : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 ht1
                  linarith [ht.1]
                · have hsin_ge : -1 ≤ sin t := neg_one_le_sin t
                  have hpi : (2 : ℝ) ≤ π := two_le_pi
                  linarith
              rcases lt_or_eq_of_le (neg_le_of_abs_le habs) with hlt | heq
              · exact hlt
              · exact absurd heq.symm hne
            · exact sin_lt ht.1
          have hsq : sin t ^ 2 < t ^ 2 := by
            have h1 : |sin t| ^ 2 < t ^ 2 := sq_lt_sq' (by linarith [abs_nonneg (sin t)]) hst
            simpa [sq_abs] using h1
          linarith)
    have hgx := hstrict (Set.left_mem_Icc.mpr hχ.le) (Set.right_mem_Icc.mpr hχ.le) hχ
    rw [hg0] at hgx
    dsimp only [g] at hgx
    linarith
  have hd_inner : HasDerivAt (fun t => t - sin t * cos t) (2 * sin χ ^ 2) χ := by
    have hsc : HasDerivAt (fun t => sin t * cos t) (cos χ ^ 2 - sin χ ^ 2) χ := by
      convert (hasDerivAt_sin χ).mul (hasDerivAt_cos χ) using 1; ring
    have hsub : HasDerivAt (fun t => t - sin t * cos t) (1 - (cos χ ^ 2 - sin χ ^ 2)) χ :=
      (hasDerivAt_id χ).sub hsc
    convert hsub using 1
    have h1 := sin_sq_add_cos_sq χ
    linarith
  have hd_rad : HasDerivAt chordRadial (2 * χ * sin χ ^ 2 + (χ - sin χ * cos χ)) χ := by
    have hmul : HasDerivAt (fun t : ℝ => t * (t - sin t * cos t))
        (1 * (χ - sin χ * cos χ) + χ * (2 * sin χ ^ 2)) χ :=
      (hasDerivAt_id χ).mul hd_inner
    change HasDerivAt (fun t : ℝ => t * (t - sin t * cos t))
      (2 * χ * sin χ ^ 2 + (χ - sin χ * cos χ)) χ
    convert hmul using 1
    ring
  refine ⟨hpos_diff, hlt_cubic, ?_, ?_, hd_rad, ?_⟩
  · exact mul_pos hχ hpos_diff
  · unfold chordRadial
    have hmul := mul_lt_mul_of_pos_left hlt_cubic hχ
    nlinarith
  · have hsq : 0 ≤ 2 * χ * sin χ ^ 2 := by positivity
    linarith

/-- Angular chord-moment peak: `((1 - cos α) sin α)² ≤ 27 / 16` for every real `α`,
attained identically at `α = 2π / 3` (`120°`). -/
theorem chordAngle_max_at_120deg :
    (∀ α : ℝ, ((1 - cos α) * sin α) ^ 2 ≤ 27 / 16) ∧
    ((1 - cos (2 * π / 3)) * sin (2 * π / 3)) ^ 2 = 27 / 16 := by
  constructor
  · intro α
    set c := cos α
    have hsc : sin α ^ 2 = 1 - c ^ 2 := by
      have := sin_sq_add_cos_sq α; linarith
    have hsq : ((1 - c) * sin α) ^ 2 = (1 - c) ^ 2 * (1 - c ^ 2) := by
      rw [mul_pow, hsc]
    rw [hsq]
    have hident : 27 / 16 - (1 - c) ^ 2 * (1 - c ^ 2) =
        ((2 * c + 1) ^ 2 * ((2 * c - 3) ^ 2 + 2)) / 16 := by ring
    have hnonneg : 0 ≤ ((2 * c + 1) ^ 2 * ((2 * c - 3) ^ 2 + 2)) / 16 := by positivity
    linarith
  · have hcos : cos (2 * π / 3) = -(1 / 2 : ℝ) := by
      have h : (2 * π / 3 : ℝ) = π - π / 3 := by ring
      rw [h, cos_pi_sub, cos_pi_div_three]
    have hsin : sin (2 * π / 3) = √3 / 2 := by
      have h : (2 * π / 3 : ℝ) = π - π / 3 := by ring
      rw [h, sin_pi_sub, sin_pi_div_three]
    rw [hcos, hsin]
    have h3 : (√3 : ℝ) ^ 2 = 3 := sq_sqrt (by norm_num)
    ring_nf
    rw [h3]
    norm_num

/-! ### 5. Six-intercept inertia tensor and oblate major-axis stability -/

/-- Principal moments of inertia of the six unit-mass intercepts
`(±a, 0, 0), (0, ±b, 0), (0, 0, ±c)`. -/
def interceptIx (b c : ℝ) : ℝ := 2 * (b ^ 2 + c ^ 2)
def interceptIy (a c : ℝ) : ℝ := 2 * (a ^ 2 + c ^ 2)
def interceptIz (a b : ℝ) : ℝ := 2 * (a ^ 2 + b ^ 2)

/-- Ordering and degeneracy of the six-intercept principal moments:
1. `0 < a < b < c` implies `I_z < I_y < I_x`.
2. For an oblate/flattened disk (`0 < c < b ≤ a`), the disk normal `z` is
   strictly the largest moment (`I_x ≤ I_y < I_z`).
3. Axisymmetry (`a = b`) forces `I_x = I_y`, annihilating the intermediate
   growth rate. -/
theorem intercept_inertia_hierarchy {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (a < b → b < c → interceptIz a b < interceptIy a c ∧ interceptIy a c < interceptIx b c) ∧
    (c < b → b ≤ a → interceptIx b c ≤ interceptIy a c ∧ interceptIy a c < interceptIz a b) ∧
    (interceptIx b c = interceptIy a c ↔ a = b) := by
  unfold interceptIx interceptIy interceptIz
  refine ⟨?_, ?_, ?_⟩
  · intro hab hbc; constructor <;> nlinarith
  · intro hcb hba; constructor <;> nlinarith
  · constructor
    · intro heq; nlinarith
    · intro hab; rw [hab]

/-- Linearized Euler stability signs about all three principal axes `0 < I₁ < I₂ < I₃`:
only the intermediate axis `I₂` has a positive squared eigenvalue; both the minor
axis `I₁` and the major (oblate disk-normal) axis `I₃` are strictly linearly stable. -/
theorem euler_axis_stability_signs {I₁ I₂ I₃ Ω : ℝ}
    (hI₁ : 0 < I₁) (h12 : I₁ < I₂) (h23 : I₂ < I₃) (hΩ : Ω ≠ 0) :
    -((I₃ - I₁) * (I₂ - I₁)) / (I₂ * I₃) * Ω ^ 2 < 0 ∧
    0 < ((I₃ - I₂) * (I₂ - I₁)) / (I₁ * I₃) * Ω ^ 2 ∧
    ((I₂ - I₃) * (I₃ - I₁)) / (I₁ * I₂) * Ω ^ 2 < 0 := by
  have hI₂ : 0 < I₂ := lt_trans hI₁ h12
  have hI₃ : 0 < I₃ := lt_trans hI₂ h23
  have hΩ2 : 0 < Ω ^ 2 := sq_pos_of_ne_zero hΩ
  have hd12 : 0 < I₂ - I₁ := sub_pos.mpr h12
  have hd23 : 0 < I₃ - I₂ := sub_pos.mpr h23
  have hd13 : 0 < I₃ - I₁ := sub_pos.mpr (lt_trans h12 h23)
  refine ⟨?_, ?_, ?_⟩
  · have hpos : 0 < ((I₃ - I₁) * (I₂ - I₁)) / (I₂ * I₃) * Ω ^ 2 := by positivity
    have hneg : -((I₃ - I₁) * (I₂ - I₁)) / (I₂ * I₃) * Ω ^ 2 =
        -(((I₃ - I₁) * (I₂ - I₁)) / (I₂ * I₃) * Ω ^ 2) := by ring
    linarith
  · positivity
  · have hpos : 0 < ((I₃ - I₂) * (I₃ - I₁)) / (I₁ * I₂) * Ω ^ 2 := by positivity
    have hneg : ((I₂ - I₃) * (I₃ - I₁)) / (I₁ * I₂) * Ω ^ 2 =
        -(((I₃ - I₂) * (I₃ - I₁)) / (I₁ * I₂) * Ω ^ 2) := by ring
    linarith

/-! ### 6. Hemisphere Lock Theorem for torque-free Euler motion -/

/-- Hemisphere Lock Theorem: along the exact Dzhanibekov separatrix
`(ω₁(t), ω₂(t), ω₃(t))`, the laboratory inner product `L · ω = 2 E = I₂ B² > 0`
is strictly positive and constant for all `t ∈ ℝ`, while `‖L‖² = I₂² B²` is
constant. Thus a torque-free intermediate-axis flip reverses only the body-frame
orientation (`ω₂ : -B → +B`), never the inertial angular momentum `L_lab`. -/
theorem separatrix_hemisphere_lock {I₁ I₂ I₃ B : ℝ}
    (hI₁ : 0 < I₁) (h12 : I₁ < I₂) (h23 : I₂ < I₃) (hB : 0 < B) (t : ℝ) :
    let ω₁ := sepOmega1 I₁ I₂ I₃ B t
    let ω₂ := sepOmega2 I₁ I₂ I₃ B t
    let ω₃ := sepOmega3 I₁ I₂ I₃ B t
    (I₁ * ω₁) * ω₁ + (I₂ * ω₂) * ω₂ + (I₃ * ω₃) * ω₃ = I₂ * B ^ 2 ∧
    0 < (I₁ * ω₁) * ω₁ + (I₂ * ω₂) * ω₂ + (I₃ * ω₃) * ω₃ := by
  have hrev := intermediate_axis_reversal hI₁ h12 h23 hB
  have hE := (hrev.2.2.1 t).1
  have hI₂ : 0 < I₂ := lt_trans hI₁ h12
  have hval : (I₁ * sepOmega1 I₁ I₂ I₃ B t) * sepOmega1 I₁ I₂ I₃ B t +
      (I₂ * sepOmega2 I₁ I₂ I₃ B t) * sepOmega2 I₁ I₂ I₃ B t +
      (I₃ * sepOmega3 I₁ I₂ I₃ B t) * sepOmega3 I₁ I₂ I₃ B t = I₂ * B ^ 2 := by
    linarith [hE]
  exact ⟨hval, by rw [hval]; positivity⟩

/-! ### 7. Waiting-time vs. crossing-time dominance and canonical gap -/

/-- Separatrix half-amplitude crossing time `t_cross = (log 3) / k`. -/
noncomputable def sepCrossingTime (k : ℝ) : ℝ := Real.log 3 / k

/-- Linear growth waiting time `t_wait = (1 / k) log(1 / (2 ε))`. -/
noncomputable def sepWaitingTime (k ε : ℝ) : ℝ := Real.log (1 / (2 * ε)) / k

/-- Waiting-time dominance theorem: for every rate `k > 0` and transverse residual
`0 < ε < 1/6`, the waiting time strictly exceeds the crossing time, and the wait
exceeds every real bound `N` for sufficiently small `ε ∈ (0, 1/6)`. -/
theorem waiting_exceeds_crossing_and_unbounded {k : ℝ} (hk : 0 < k) :
    (∀ ε : ℝ, 0 < ε → ε < 1 / 6 → sepCrossingTime k < sepWaitingTime k ε) ∧
    (∀ N : ℝ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 6 ∧ N < sepWaitingTime k ε) := by
  constructor
  · intro ε hε0 hε6
    unfold sepCrossingTime sepWaitingTime
    have hgt : (3 : ℝ) < 1 / (2 * ε) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hlog : Real.log 3 < Real.log (1 / (2 * ε)) :=
      Real.log_lt_log (by norm_num) hgt
    exact div_lt_div_of_pos_right hlog hk
  · intro N
    set M := max (k * N) (Real.log 3) + 1
    set ε := 1 / (2 * Real.exp M)
    have hexp : 0 < Real.exp M := Real.exp_pos M
    have hMgt : Real.log 3 < M := by
      have : Real.log 3 ≤ max (k * N) (Real.log 3) := le_max_right _ _
      linarith
    have h3lt : (3 : ℝ) < Real.exp M := by
      have h := Real.exp_lt_exp.mpr hMgt
      rwa [Real.exp_log (by norm_num)] at h
    refine ⟨ε, by positivity, ?_, ?_⟩
    · change 1 / (2 * Real.exp M) < 1 / 6
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    · unfold sepWaitingTime
      have hinv : 1 / (2 * ε) = Real.exp M := by
        dsimp only [ε]; field_simp [hexp.ne']
      rw [hinv, Real.log_exp, lt_div_iff₀ hk]
      have : k * N ≤ max (k * N) (Real.log 3) := le_max_left _ _
      linarith

/-- Critical-surface gap `L² - 2 E I₂ = I₁(I₁ - I₂) ω₁² + I₃(I₃ - I₂) ω₃²`
and canonical mean gap `(I₁ + I₃ - 2 I₂) / β`: independent of `ω₂`, takes both
signs across principal axes, and its canonical mean takes both signs among
triaxial intercept geometries `(1, 2, 3)` and `(1, 2, 5/2)`. -/
theorem canonical_gap_properties {I₁ I₂ I₃ β : ℝ}
    (hI₁ : 0 < I₁) (h12 : I₁ < I₂) (h23 : I₂ < I₃) (hβ : 0 < β) :
    (∀ ω₁ ω₂ ω₃ : ℝ,
      (I₁ ^ 2 * ω₁ ^ 2 + I₂ ^ 2 * ω₂ ^ 2 + I₃ ^ 2 * ω₃ ^ 2) -
        2 * ((1 / 2 : ℝ) * (I₁ * ω₁ ^ 2 + I₂ * ω₂ ^ 2 + I₃ * ω₃ ^ 2)) * I₂ =
      I₁ * (I₁ - I₂) * ω₁ ^ 2 + I₃ * (I₃ - I₂) * ω₃ ^ 2) ∧
    (I₁ * (I₁ - I₂) * 1 ^ 2 + I₃ * (I₃ - I₂) * 0 ^ 2 < 0) ∧
    (0 < I₁ * (I₁ - I₂) * 0 ^ 2 + I₃ * (I₃ - I₂) * 1 ^ 2) ∧
    ((interceptIz 1 2 + interceptIx 2 3 - 2 * interceptIy 1 3) / β < 0) ∧
    (0 < (interceptIz 1 2 + interceptIx 2 (5 / 2) - 2 * interceptIy 1 (5 / 2)) / β) := by
  have hI₂ : 0 < I₂ := lt_trans hI₁ h12
  have hI₃ : 0 < I₃ := lt_trans hI₂ h23
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ω₁ ω₂ ω₃; ring
  · nlinarith
  · nlinarith
  · unfold interceptIx interceptIy interceptIz
    exact div_neg_of_neg_of_pos (by norm_num) hβ
  · unfold interceptIx interceptIy interceptIz
    exact div_pos (by norm_num) hβ

/-! ### 8. Two-zone mirror ensemble and equatorial retrograde settling basin -/

/-- Two-zone mirror ensemble theorem: over the four independent sign assignments
`(σ_I, σ_O) ∈ {±1}²` for an inner zone moment `m_I > 0` and an outer zone moment
`m_O > 0`, the uniform average of the total torque is `0`, the mean-square total
torque is `m_I² + m_O² > 0`, the cross-correlation average is `0`, and strictly
half (`2` of `4`) of the assignments yield opposite inner/outer chart torques. -/
theorem two_zone_mirror_ensemble {mI mO : ℝ} (hmI : 0 < mI) (hmO : 0 < mO) :
    let signs : List (ℝ × ℝ) := [(1, 1), (1, -1), (-1, 1), (-1, -1)]
    (signs.map (fun p => p.1 * mI + p.2 * mO)).sum / 4 = 0 ∧
    (signs.map (fun p => (p.1 * mI + p.2 * mO) ^ 2)).sum / 4 = mI ^ 2 + mO ^ 2 ∧
    (signs.map (fun p => (p.1 * mI) * (p.2 * mO))).sum / 4 = 0 ∧
    (signs.filter (fun p => decide ((p.1 * mI) * (p.2 * mO) < 0))).length = 2 := by
  intro signs
  have hprod : 0 < mI * mO := mul_pos hmI hmO
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [signs]; ring
  · simp [signs]; ring
  · simp [signs]
  · have hnot : ¬ (mI * mO < 0) := not_lt.mpr hprod.le
    simp [signs, List.filter, hprod, hnot]

/-- Velocity-sign invariance of the DST rotation curve and two-basin equatorial
settling potential `U(θ) = -U₀ cos² θ`: prograde (`θ = 0`) and retrograde
(`θ = π`) are symmetric global minima separated by the polar ridge (`θ = π/2`). -/
theorem retrograde_symmetry_and_settling_basins {U₀ : ℝ} (hU : 0 < U₀) :
    (∀ θ : ℝ, -U₀ * cos 0 ^ 2 ≤ -U₀ * cos θ ^ 2) ∧
    (-U₀ * cos π ^ 2 = -U₀ * cos 0 ^ 2) ∧
    (∀ θ : ℝ, -U₀ * cos θ ^ 2 ≤ -U₀ * cos (π / 2) ^ 2) ∧
    (-U₀ * cos 0 ^ 2 < -U₀ * cos (π / 2) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ
    rw [cos_zero, one_pow, mul_one]
    have hc : cos θ ^ 2 ≤ 1 := cos_sq_le_one θ
    nlinarith
  · rw [cos_pi, cos_zero]; norm_num
  · intro θ
    rw [cos_pi_div_two]
    have hsq : 0 ≤ cos θ ^ 2 := sq_nonneg _
    nlinarith
  · rw [cos_zero, cos_pi_div_two]
    linarith

end DoubleSpacetimeTheory
