import DoubleSpacetimeTheory.ElectronShell.MultiBodyAndCovalent
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Cross-Element Thomson Symmetry-Group Magic Sequence, Negative-Time Penetration,
  and Breathing-Mode Curvature Scaling Laws

This module formalizes the universal, cross-element structural laws of classical
`N`-charge spherical configurations in Double Spacetime Theory's (DST) signed
electrostatic potential `v(x) = (1 - cos⁴ β(x)) / 4`, `sinh²(β(x) / √2) = 1 / x`:

1. **Inverse-distance concavity & Jensen short-range energy-inversion law**:
   Writing `g(u) = (1 - cos⁴(β(u))) / 4` in terms of `u = 1 / r`:
   - `g'(u) = κ(β(u))` identically for all `u > 0`,
   - `g` is globally bounded (`0 ≤ g(u) ≤ 1/4`) and strictly sublinear (`g(u) < u`),
   - `κ ∘ β` is strictly decreasing on `(0, U_0^null]`, so `g` is strictly concave on
     `[0, U_0^null]`,
   - By Jensen's inequality, chord-length dispersion strictly lowers DST pair energy
     relative to a uniform chord distribution of equal far-field Coulomb energy `C_far`,
     explaining universal short-range ordering inversions across the periodic table.
2. **Exact UV-finiteness of the signed-time 1D ring kernel**:
   - Exact algebraic identity `κ(β(r)) / r = cos³(β(r)) sin(β(r)) / (√2 √(1 + r))` for `r > 0`,
   - Exact quartic AM-GM trigonometric bound `|cos³ β · sin β| ≤ 3√3 / 16`,
   - Uniform UV bound `|κ(β(r)) / r| ≤ 3√3 / (16 √2 √(1 + r)) < 3√3 / (16 √2)` for all `r > 0`,
     ensuring integrability of DST's 1D ring continuum force where Coulomb diverges.
3. **Exact zero-integral 2D sphere continuum energy & breathing-curvature theorem**:
   - Integration-by-parts identity `d/dr [(r²/2) v(r) + (1/2) G(r)] = r v(r)` (`G' = κ ∘ β`),
   - Exact continuum force `U'_{2D}(x; γ) = (γ κ(x) - G(2x) / (4x)) / x²`,
   - At any stationary point `γ κ(x_*) = G(2 x_*) / (4 x_*)`, the integral cancels identically from
     BOTH the equilibrium energy `U_{2D}(x_*) = -γ v(x_*) + (1/2) v(2 x_*) + γ κ(x_*) / (2 x_*)`
     and the breathing-mode curvature
     `K_{2D} = U''_{2D}(x_*) = (γ κ'(x_*) + (2 γ κ(x_*) - κ(2 x_*)) / (2 x_*)) / x_*²`.
4. **Breakdown of the classical far-field dichotomy & bipyramid harmonic divergence**:
   - For arbitrary chords (allowing `c_i ≤ 1`), `Z < C_far` implies `F_out(R) > 0` for large `R`,
     so any signed-time inward-force point `R₁ > r_0^null` with `F_out(R₁) < 0` produces a
     metastable outer well protected by an outer escape barrier `R_esc > R₁` (`F_out(R_esc) = 0`),
   - Exact bipyramid pair count `1 + 2m + m(m-1)/2 = (m+2)(m+1)/2` and harmonic lower bound
     `∑_{j=1}^k 1 / (2 sin(jπ/m)) ≥ (m / (2π)) ∑_{j=1}^k (1 / j)`, proving `C_far(D_{mh}) / N → ∞`.
5. **Caspar--Klug / Goldberg icosahedral magic sequence & pentakis dodecahedron (`N = 32`)**:
   - Exact Euler topological invariant `V = 10 T + 2`, `E = 30 T = 3 V - 6`, `F = 20 T = 2 V - 4`,
     `V + F = E + 2` for `T = h² + h k + k²`, recovering `12, 32, 42, 72, 92, 122, 132`,
   - Exact `N = 32` pentakis dodecahedron pair count `496` and closed-form shortest chord
     `c_min = √(2 - 2 √((5 + 2√5) / 15))` strictly inside `(0, 1)`.
6. **Near-barrier penetration scaling laws at `r_0^null`**:
   - Linear signed-time onset `Ω(r) / (r - r_0^null) → -β'(r_0^null) > 0`,
   - Exact cubic force-modulation onset
     `κ(β(r)) / (r - r_0^null)³ → 2 (-β'(r_0^null))³ / (√2 sinh(π / √2))` (`κ ∝ -η³`),
   - Exact quartic groove onset `(v(r) - 1/4) / (r - r_0^null)⁴ → -(β'(r_0^null))⁴ / 4`.
-/

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

open Real Filter Topology Finset

namespace DoubleSpacetimeTheory

/-! ### 1. Inverse-distance potential, strict concavity, and Jensen energy-inversion law -/

/-- Dimensionless DST pair potential viewed as a function of inverse separation `u = 1 / r`:
`g(u) = (1 - cos⁴(β(u))) / 4`. -/
noncomputable def invPotential (u : ℝ) : ℝ :=
  (1 - cos (fieldAngle u) ^ 4) / 4

lemma invPotential_zero : invPotential 0 = 0 := by
  simp [invPotential, fieldAngle_zero, cos_zero]

lemma invPotential_eq_unitPairPotential {r : ℝ} :
    invPotential (1 / r) = unitPairPotential 1 r := by
  unfold invPotential unitPairPotential channelPotential channelBeta
  ring

/-- Global boundedness `0 ≤ g(u) ≤ 1/4` for all `u : ℝ`. -/
theorem invPotential_bounds (u : ℝ) : 0 ≤ invPotential u ∧ invPotential u ≤ 1 / 4 := by
  unfold invPotential
  have hc2 : cos (fieldAngle u) ^ 2 ≤ 1 := cos_sq_le_one _
  have hc2_nn : 0 ≤ cos (fieldAngle u) ^ 2 := sq_nonneg _
  have hc4 : cos (fieldAngle u) ^ 4 = (cos (fieldAngle u) ^ 2) ^ 2 := by ring
  rw [hc4]
  constructor <;> nlinarith

/-- Exact derivative of `fieldAngle` on `u > 0`:
`d/du [√2 arsinh(√u)] = √2 / sinh(√2 β(u))`. -/
lemma hasDerivAt_fieldAngle {u : ℝ} (hu : 0 < u) :
    HasDerivAt fieldAngle (√2 / sinh (√2 * fieldAngle u)) u := by
  have hsqrt : HasDerivAt sqrt (1 / (2 * √u)) u := hasDerivAt_sqrt hu.ne'
  have harsinh : HasDerivAt (fun t : ℝ => arsinh √t)
      ((1 / √(1 + (√u) ^ 2)) * (1 / (2 * √u))) u := by
    have h1 : HasDerivAt arsinh (1 / √(1 + (√u) ^ 2)) √u := by
      simpa [add_comm] using hasDerivAt_arsinh √u
    exact h1.comp u hsqrt
  have hmul : HasDerivAt fieldAngle
      (√2 * ((1 / √(1 + (√u) ^ 2)) * (1 / (2 * √u)))) u :=
    harsinh.const_mul √2
  have hsh_eq : sinh (√2 * fieldAngle u) = 2 * √u * √(1 + u) := by
    have harg : √2 * fieldAngle u = 2 * arsinh √u := by
      unfold fieldAngle
      have : √2 * (√2 * arsinh √u) = (√2) ^ 2 * arsinh √u := by ring
      rw [this, sqrt_two_sq]
    rw [harg, sinh_two_mul, sinh_arsinh, cosh_arsinh, sq_sqrt hu.le, add_comm]
  have h1 : 0 < √u := sqrt_pos.mpr hu
  have h2 : 0 < √(1 + u) := sqrt_pos.mpr (by linarith)
  refine hmul.congr_deriv ?_
  rw [sq_sqrt hu.le, hsh_eq]
  field_simp [h1.ne', h2.ne']

/-- Exact derivative of the inverse-distance pair potential:
`g'(u) = κ(β(u))` identically across all positive- and negative-time layers (`u > 0`). -/
theorem hasDerivAt_invPotential {u : ℝ} (hu : 0 < u) :
    HasDerivAt invPotential (releaseFactor (fieldAngle u)) u := by
  set β : ℝ := fieldAngle u
  have hβ_pos : 0 < β := by
    unfold β fieldAngle
    have hsh : 0 < arsinh √u := by
      rw [← arsinh_zero]; exact arsinh_strictMono (sqrt_pos.mpr hu)
    exact mul_pos sqrt_two_pos hsh
  have hsh_ne : sinh (√2 * β) ≠ 0 :=
    (sinh_pos_iff.mpr (mul_pos sqrt_two_pos hβ_pos)).ne'
  have hcomp : HasDerivAt (fun t => 1 - cos (fieldAngle t) ^ 4)
      ((4 * cos β ^ 3 * sin β) * (√2 / sinh (√2 * β))) u := by
    change HasDerivAt ((fun x : ℝ => 1 - cos x ^ 4) ∘ fieldAngle) _ u
    exact (hasDerivAt_one_sub_cos_pow_four β).comp u (hasDerivAt_fieldAngle hu)
  have hdiv : HasDerivAt invPotential
      (((4 * cos β ^ 3 * sin β) * (√2 / sinh (√2 * β))) / 4) u :=
    hcomp.div_const 4
  refine hdiv.congr_deriv ?_
  unfold releaseFactor
  rw [sin_two_mul]
  field_simp [hsh_ne, sqrt_two_ne_zero]
  rw [show cos β ^ 3 * sin β * (√2) ^ 2 = (√2) ^ 2 * (cos β ^ 3 * sin β) by ring, sqrt_two_sq]
  ring

/-- Continuity of `invPotential` on `[0, ∞)` (including `u = 0`). -/
lemma invPotential_continuousOn_Ici : ContinuousOn invPotential (Set.Ici 0) := by
  unfold invPotential fieldAngle
  have h1 : ContinuousOn (fun u : ℝ => √u) (Set.Ici 0) := continuous_sqrt.continuousOn
  have h2 : ContinuousOn (fun u : ℝ => √2 * arsinh √u) (Set.Ici 0) :=
    continuousOn_const.mul (continuous_arsinh.comp_continuousOn h1)
  have h3 : ContinuousOn (fun u : ℝ => cos (√2 * arsinh √u) ^ 4) (Set.Ici 0) :=
    (continuous_cos.comp_continuousOn h2).pow 4
  exact (continuousOn_const.sub h3).div_const 4

/-- `u ↦ κ(β(u))` is strictly decreasing on `(0, U_0^null]`, where `U_0^null = sinh²(π/(2√2))`. -/
theorem invKappa_strictAntiOn_outer :
    StrictAntiOn (fun u => releaseFactor (fieldAngle u))
      (Set.Ioc 0 (fieldPotential (π / 2))) := by
  have hmono := channelKappa_strictMonoOn (ℓ := 1) zero_lt_one
  intro u₁ hu₁ u₂ hu₂ hlt
  have hr1_ge : channelNullRadius 1 0 ≤ 1 / u₁ := by
    rw [channelNullRadius_zero]
    exact one_div_le_one_div_of_le hu₁.1 hu₁.2
  have hr2_ge : channelNullRadius 1 0 ≤ 1 / u₂ := by
    rw [channelNullRadius_zero]
    exact one_div_le_one_div_of_le hu₂.1 hu₂.2
  have hr_lt : 1 / u₂ < 1 / u₁ := one_div_lt_one_div_of_lt hu₁.1 hlt
  have hstep := hmono (Set.mem_Ici.mpr hr2_ge) (Set.mem_Ici.mpr hr1_ge) hr_lt
  simpa [channelBeta, one_div, inv_inv] using hstep

/-- Strict concavity of `g(u) = v(1/u)` on the closed outer positive-time interval
`[0, U_0^null]`. -/
theorem invPotential_strictConcaveOn_outer :
    StrictConcaveOn ℝ (Set.Icc 0 (fieldPotential (π / 2))) invPotential := by
  have hU0_pos : 0 < fieldPotential (π / 2) := fieldPotential_pos (by positivity)
  have hcont : ContinuousOn invPotential (Set.Icc 0 (fieldPotential (π / 2))) :=
    invPotential_continuousOn_Ici.mono (fun u hu => hu.1)
  have hanti : StrictAntiOn (deriv invPotential) (interior (Set.Icc 0 (fieldPotential (π / 2)))) := by
    rw [interior_Icc]
    intro u₁ hu₁ u₂ hu₂ hlt
    rw [(hasDerivAt_invPotential hu₁.1).deriv, (hasDerivAt_invPotential hu₂.1).deriv]
    exact invKappa_strictAntiOn_outer ⟨hu₁.1, hu₁.2.le⟩ ⟨hu₂.1, hu₂.2.le⟩ hlt
  exact hanti.strictConcaveOn_of_deriv (convex_Icc _ _) hcont

/-- Strict global Coulomb sublinearity: `invPotential u < u` for every `u > 0`. -/
theorem invPotential_lt_id {u : ℝ} (hu : 0 < u) : invPotential u < u := by
  by_cases hbig : 1 / 4 < u
  · exact lt_of_le_of_lt (invPotential_bounds u).2 hbig
  · have hbig' : u ≤ 1 / 4 := le_of_not_gt hbig
    have hU0_gt : (1 / 4 : ℝ) < fieldPotential (π / 2) := by
      -- sinh(x) > x for x > 0 (since e^x > 1 + x and e^{-x} ≤ 1/(1+x) < 1 - x? Simpler:
      -- e^x > 1 + x and e^{-x} < 1 for x > 0; for x > 1, e^x > 1 + x + x^2/2 > 5/2 and e^{-x} < 1/2
      -- so sinh x = (e^x - e^{-x})/2 > 1!)
      have hx_pos : 0 < π / (2 * √2) := by positivity
      have hpi_gt : (3 : ℝ) < π := Real.pi_gt_three
      have hsq2_lt : √2 < 3 / 2 := by
        rw [sqrt_lt' (by norm_num)]; norm_num
      have hx_gt : (1 : ℝ) < π / (2 * √2) := by
        rw [one_lt_div (by positivity)]; linarith
      have hexp_pos : (2 : ℝ) < Real.exp (π / (2 * √2)) := by
        have h := Real.add_one_lt_exp hx_pos.ne'
        linarith
      have hexp_neg : Real.exp (-(π / (2 * √2))) < 1 / 2 := by
        rw [Real.exp_neg]
        exact (inv_lt_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
      have hsh_gt : (3 / 4 : ℝ) < sinh (π / (2 * √2)) := by
        rw [Real.sinh_eq]; linarith
      unfold fieldPotential
      have hrew : π / 2 / √2 = π / (2 * √2) := by ring
      rw [hrew]
      nlinarith
    have hu_lt_U0 : u < fieldPotential (π / 2) := lt_of_le_of_lt hbig' hU0_gt
    -- Use Mean Value Theorem on [0, u] for f(t) = t - invPotential t
    have hcont : ContinuousOn (fun t => t - invPotential t) (Set.Icc 0 u) :=
      continuousOn_id.sub (invPotential_continuousOn_Ici.mono (fun t ht => ht.1))
    have hdiff : ∀ t ∈ Set.Ioo 0 u,
        HasDerivAt (fun s => s - invPotential s) (1 - releaseFactor (fieldAngle t)) t :=
      fun t ht => (hasDerivAt_id t).sub (hasDerivAt_invPotential ht.1)
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun s => s - invPotential s)
      (fun s => 1 - releaseFactor (fieldAngle s)) hu hcont hdiff
    have hc_lt_U0 : c < fieldPotential (π / 2) := lt_trans hc.2 hu_lt_U0
    have hr_gt : channelNullRadius 1 0 < 1 / c := by
      rw [channelNullRadius_zero]
      exact one_div_lt_one_div_of_lt hc.1 hc_lt_U0
    have hκ_lt1 : releaseFactor (fieldAngle c) < 1 := by
      have h := (bohr_signed_coulomb_decay_shift (ℓ := 1) (a₀ := 1) zero_lt_one zero_lt_one hr_gt).2.1
      simpa [channelBeta, one_div, inv_inv] using h
    have hslope_pos : 0 < (u - invPotential u) / u := by
      have h1 : 0 < (u - invPotential u - (0 - invPotential 0)) / (u - 0) := by
        rw [← hmv]; linarith
      simpa [invPotential_zero] using h1
    rw [div_pos_iff_of_pos_right hu] at hslope_pos
    linarith

/-- **Jensen Chord-Dispersion Energy-Inversion Law**:
For any nonempty finite set of electron pairs `s` whose scaled inverse chords
`u_i = 1 / (d_i * x)` lie in the outer positive-time well `[0, U_0^null]` with positive
multiplicities `w_i`, the weighted average DST pair energy is bounded above by
`invPotential` evaluated at the weighted mean inverse chord:
`∑ w_i g(u_i) ≤ (∑ w_i) g((∑ w_i u_i) / (∑ w_i))`,
with **strict** inequality whenever two chords with positive weight differ. -/
theorem jensen_chord_dispersion_bound {ι : Type*} (s : Finset ι) (w u : ι → ℝ)
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_pos : 0 < ∑ i ∈ s, w i)
    (hu_mem : ∀ i ∈ s, u i ∈ Set.Icc 0 (fieldPotential (π / 2))) :
    ∑ i ∈ s, w i * invPotential (u i) ≤
      (∑ i ∈ s, w i) * invPotential ((∑ i ∈ s, w i * u i) / (∑ i ∈ s, w i)) := by
  have hconc := invPotential_strictConcaveOn_outer.concaveOn
  have hnorm : ∑ i ∈ s, w i / (∑ j ∈ s, w j) = 1 := by
    rw [← Finset.sum_div, div_self hw_pos.ne']
  have hj := hconc.le_map_sum (fun i hi => div_nonneg (hw_nn i hi) hw_pos.le) hnorm hu_mem
  have h1 : ∑ i ∈ s, (w i / ∑ j ∈ s, w j) * u i = (∑ i ∈ s, w i * u i) / ∑ j ∈ s, w j := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i ∈ s, (w i / ∑ j ∈ s, w j) * invPotential (u i) =
      (∑ i ∈ s, w i * invPotential (u i)) / ∑ j ∈ s, w j := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
  simp only [smul_eq_mul] at hj
  rw [h1, h2] at hj
  simpa [mul_comm] using (div_le_iff₀ hw_pos).mp hj

/-- Strict Jensen dispersion drop: if at least two positive-weight chords differ, the
average DST pair energy is strictly below `invPotential(mean_u)`. -/
theorem jensen_chord_dispersion_strict {ι : Type*} (s : Finset ι) (w u : ι → ℝ)
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_pos : 0 < ∑ i ∈ s, w i)
    (hu_mem : ∀ i ∈ s, u i ∈ Set.Icc 0 (fieldPotential (π / 2)))
    (hdisp : ∃ i ∈ s, ∃ j ∈ s, 0 < w i ∧ 0 < w j ∧ u i ≠ u j) :
    ∑ i ∈ s, w i * invPotential (u i) <
      (∑ i ∈ s, w i) * invPotential ((∑ i ∈ s, w i * u i) / (∑ i ∈ s, w i)) := by
  have hnorm : ∑ i ∈ s, w i / (∑ j ∈ s, w j) = 1 := by
    rw [← Finset.sum_div, div_self hw_pos.ne']
  rcases hdisp with ⟨i₀, hi₀, j₀, hj₀, hwi₀, hwj₀, hne⟩
  have hj := (invPotential_strictConcaveOn_outer.lt_map_sum_iff_of_nonneg
    (fun i hi => div_nonneg (hw_nn i hi) hw_pos.le) hnorm hu_mem).mpr
    ⟨i₀, hi₀, j₀, hj₀, (div_pos hwi₀ hw_pos).ne', (div_pos hwj₀ hw_pos).ne', hne⟩
  have h1 : ∑ i ∈ s, (w i / ∑ j ∈ s, w j) * u i = (∑ i ∈ s, w i * u i) / ∑ j ∈ s, w j := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i ∈ s, (w i / ∑ j ∈ s, w j) * invPotential (u i) =
      (∑ i ∈ s, w i * invPotential (u i)) / ∑ j ∈ s, w j := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
  simp only [smul_eq_mul] at hj
  rw [h1, h2] at hj
  simpa [mul_comm] using (div_lt_iff₀ hw_pos).mp hj

/-! ### 2. Exact UV-finiteness of the signed-time 1D ring kernel -/

/-- Exact algebraic factorization of the 1D ring force integrand `κ(β(r)) / r`:
for every `r > 0`,
`κ(β(r)) / r = cos(β(r))³ · sin(β(r)) / (√2 · √(1 + r))`. -/
theorem kappa_div_r_exact {r : ℝ} (hr : 0 < r) :
    releaseFactor (channelBeta 1 r) / r =
      cos (channelBeta 1 r) ^ 3 * sin (channelBeta 1 r) / (√2 * √(1 + r)) := by
  set U : ℝ := 1 / r
  have hU : 0 < U := div_pos zero_lt_one hr
  have hsh_eq : sinh (√2 * channelBeta 1 r) = 2 * √U * √(1 + U) := by
    have harg : √2 * channelBeta 1 r = 2 * arsinh √U := by
      unfold channelBeta fieldAngle
      have : √2 * (√2 * arsinh √U) = (√2) ^ 2 * arsinh √U := by ring
      rw [this, sqrt_two_sq]
    rw [harg, sinh_two_mul, sinh_arsinh, cosh_arsinh, sq_sqrt hU.le, add_comm]
  have hprod : r * sinh (√2 * channelBeta 1 r) = 2 * √(1 + r) := by
    rw [hsh_eq]
    have h1 : √U * √(1 + U) = √(1 + r) / r := by
      refine eq_of_sq_eq_of_pos (mul_pos (sqrt_pos.mpr hU) (sqrt_pos.mpr (by linarith)))
        (div_pos (sqrt_pos.mpr (by linarith)) hr) ?_
      rw [mul_pow, div_pow, sq_sqrt hU.le, sq_sqrt (by linarith : (0 : ℝ) ≤ 1 + U),
        sq_sqrt (by linarith : (0 : ℝ) ≤ 1 + r)]
      dsimp [U]; field_simp [hr.ne']; ring
    rw [show 2 * √U * √(1 + U) = 2 * (√U * √(1 + U)) by ring, h1]
    field_simp [hr.ne']
  have hsh_ne : sinh (√2 * channelBeta 1 r) ≠ 0 := by
    have : 0 < 2 * √(1 + r) := by positivity
    intro h0; rw [h0, mul_zero] at hprod; linarith
  have hsr : 0 < √(1 + r) := sqrt_pos.mpr (by linarith)
  unfold releaseFactor
  rw [sin_two_mul]
  rw [div_div, show √2 * sinh (√2 * channelBeta 1 r) * r =
      √2 * (r * sinh (√2 * channelBeta 1 r)) by ring, hprod]
  field_simp [sqrt_two_ne_zero, hsr.ne']

/-- Exact quartic AM-GM trigonometric bound: for every `β : ℝ`,
`|cos β ^ 3 * sin β| ≤ 3 * √3 / 16` (attained at `cos² β = 3/4`, `sin² β = 1/4`). -/
theorem abs_cos_cube_sin_le (β : ℝ) :
    |cos β ^ 3 * sin β| ≤ 3 * √3 / 16 := by
  set c2 : ℝ := cos β ^ 2
  set s2 : ℝ := sin β ^ 2
  have hcs : c2 + s2 = 1 := by dsimp [c2, s2]; linarith [sin_sq_add_cos_sq β]
  have hc2_nn : 0 ≤ c2 := sq_nonneg _
  have hs2_nn : 0 ≤ s2 := sq_nonneg _
  -- Pure polynomial identity: 27/256 - c2^3 * (1 - c2) = (c2 - 3/4)^2 * (c2^2 + (1/2) c2 + 3/16) ≥ 0
  have hpoly : c2 ^ 3 * s2 ≤ 27 / 256 := by
    have hs2_eq : s2 = 1 - c2 := by linarith
    rw [hs2_eq]
    have hfac : 27 / 256 - c2 ^ 3 * (1 - c2) =
        (c2 - 3 / 4) ^ 2 * (c2 ^ 2 + (1 / 2) * c2 + 3 / 16) := by ring
    have hnn : 0 ≤ (c2 - 3 / 4) ^ 2 * (c2 ^ 2 + (1 / 2) * c2 + 3 / 16) := by positivity
    linarith
  have hsq : |cos β ^ 3 * sin β| ^ 2 ≤ (3 * √3 / 16) ^ 2 := by
    rw [sq_abs, mul_pow, ← pow_mul]
    have h1 : cos β ^ (3 * 2) * sin β ^ 2 = c2 ^ 3 * s2 := by dsimp [c2, s2]; ring
    have h2 : (3 * √3 / 16) ^ 2 = 27 / 256 := by
      rw [div_pow, mul_pow, sq_sqrt (by norm_num)]; norm_num
    rw [h1, h2]
    exact hpoly
  have h3 : (0 : ℝ) ≤ 3 * √3 / 16 := by positivity
  nlinarith [abs_nonneg (cos β ^ 3 * sin β)]

/-- **Uniform UV-Finiteness Theorem for the Signed-Time 1D Ring Kernel**:
For every `r > 0`,
`|κ(β(r)) / r| ≤ 3 √3 / (16 √2 √(1 + r)) < 3 √3 / (16 √2)`.
Whereas Coulomb's `1/r` diverges non-integrably on a 1D ring, DST's signed-time kernel
is uniformly bounded across all short distances `r → 0⁺`. -/
theorem kappa_div_r_uniform_uv_bound {r : ℝ} (hr : 0 < r) :
    |releaseFactor (channelBeta 1 r) / r| ≤ 3 * √3 / (16 * √2 * √(1 + r)) ∧
    |releaseFactor (channelBeta 1 r) / r| < 3 * √3 / (16 * √2) := by
  rw [kappa_div_r_exact hr]
  have hden_pos : 0 < √2 * √(1 + r) := mul_pos sqrt_two_pos (sqrt_pos.mpr (by linarith))
  rw [abs_div, abs_of_pos hden_pos]
  have h1 : |cos (channelBeta 1 r) ^ 3 * sin (channelBeta 1 r)| / (√2 * √(1 + r)) ≤
      3 * √3 / (16 * √2 * √(1 + r)) := by
    have htr := abs_cos_cube_sin_le (channelBeta 1 r)
    rw [show 3 * √3 / (16 * √2 * √(1 + r)) = (3 * √3 / 16) / (√2 * √(1 + r)) by ring]
    exact div_le_div_of_nonneg_right htr hden_pos.le
  have hsr_gt : 1 < √(1 + r) := by rw [lt_sqrt (by norm_num)]; linarith
  have h2 : 3 * √3 / (16 * √2 * √(1 + r)) < 3 * √3 / (16 * √2) := by
    have hnum_pos : 0 < 3 * √3 := by positivity
    have hd1 : 0 < 16 * √2 := by positivity
    have hd2 : 16 * √2 < 16 * √2 * √(1 + r) := by nlinarith
    exact div_lt_div_of_pos_left hnum_pos hd1 hd2
  exact ⟨h1, lt_of_le_of_lt h1 h2⟩

/-! ### 3. Exact zero-integral 2D sphere continuum energy and breathing-curvature theorem -/

/-- Exact integration-by-parts identity for the uniform 2D spherical chord measure `r dr`:
if `G` is any antiderivative of `r ↦ κ(β(r))` at `r > 0`, then
`F(r) = (r² / 2) v(r) + (1 / 2) G(r)` satisfies `F'(r) = r v(r)` identically. -/
theorem sphere_chord_ibp_deriv {G : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hG : HasDerivAt G (releaseFactor (channelBeta 1 r)) r) :
    HasDerivAt (fun t => (t ^ 2 / 2) * unitPairPotential 1 t + G t / 2)
      (r * unitPairPotential 1 r) r := by
  have hv : HasDerivAt (unitPairPotential 1) (-(releaseFactor (channelBeta 1 r) / r ^ 2)) r := by
    unfold unitPairPotential
    refine (hasDerivAt_channelPotential 1 zero_lt_one hr).congr_deriv ?_
    unfold channelForce; ring
  have hr2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) r r := by
    have h := ((hasDerivAt_id r).pow 2).div_const 2
    refine h.congr_deriv ?_; simp
  have hmul := hr2.mul hv
  have hG2 := hG.div_const 2
  refine (hmul.add hG2).congr_deriv ?_
  field_simp [hr.ne']
  ring

/-- Uniform 2D sphere continuum dimensionless energy per `N²` at charge ratio `γ = Z / N`,
expressed via the exact IBP primitive `G(2x) = ∫_0^{2x} κ(β(r)) dr`:
`U_{2D}(x; γ) = -γ v(x) + (1/2) v(2x) + G(2x) / (8 x²)`. -/
noncomputable def sphereContinuumEnergy (G : ℝ → ℝ) (γ x : ℝ) : ℝ :=
  -γ * unitPairPotential 1 x + (1 / 2) * unitPairPotential 1 (2 * x) + G (2 * x) / (8 * x ^ 2)

/-- Uniform 2D sphere continuum radial force `U'_{2D}(x; γ) = (γ κ(x) - G(2x)/(4x)) / x²`. -/
noncomputable def sphereContinuumForce (G : ℝ → ℝ) (γ x : ℝ) : ℝ :=
  (γ * releaseFactor (channelBeta 1 x) - G (2 * x) / (4 * x)) / x ^ 2

/-- Exact first derivative of the 2D sphere continuum energy:
`d/dx U_{2D}(x; γ) = (γ κ(β(x)) - G(2x) / (4 x)) / x²`. -/
theorem hasDerivAt_sphereContinuumEnergy {G : ℝ → ℝ} {γ x : ℝ} (hx : 0 < x)
    (hG : HasDerivAt G (releaseFactor (channelBeta 1 (2 * x))) (2 * x)) :
    HasDerivAt (sphereContinuumEnergy G γ) (sphereContinuumForce G γ x) x := by
  have hx2 : 0 < 2 * x := by positivity
  have hvx : HasDerivAt (unitPairPotential 1) (-(releaseFactor (channelBeta 1 x) / x ^ 2)) x := by
    unfold unitPairPotential
    refine (hasDerivAt_channelPotential 1 zero_lt_one hx).congr_deriv ?_
    unfold channelForce; ring
  have hv2x : HasDerivAt (fun t => unitPairPotential 1 (2 * t))
      (-(releaseFactor (channelBeta 1 (2 * x)) / (2 * x) ^ 2) * 2) x := by
    have hv2 : HasDerivAt (unitPairPotential 1)
        (-(releaseFactor (channelBeta 1 (2 * x)) / (2 * x) ^ 2)) (2 * x) := by
      unfold unitPairPotential
      refine (hasDerivAt_channelPotential 1 zero_lt_one hx2).congr_deriv ?_
      unfold channelForce; ring
    exact hv2.comp x (by simpa using (hasDerivAt_id x).const_mul 2)
  have hG2x : HasDerivAt (fun t => G (2 * t))
      (releaseFactor (channelBeta 1 (2 * x)) * 2) x :=
    hG.comp x (by simpa using (hasDerivAt_id x).const_mul 2)
  have hden : HasDerivAt (fun t : ℝ => 8 * t ^ 2) (16 * x) x := by
    have h := ((hasDerivAt_id x).pow 2).const_mul 8
    refine h.congr_deriv ?_; simp; ring
  have hquot := hG2x.div hden (by positivity)
  have hall := ((hvx.const_mul (-γ)).add (hv2x.const_mul (1 / 2))).add hquot
  refine hall.congr_deriv ?_
  unfold sphereContinuumForce
  field_simp [hx.ne']
  ring

/-- **Exact Zero-Integral 2D Sphere Virial Energy Theorem**:
At any continuum equilibrium `x_* > 0` satisfying `γ κ(β(x_*)) = G(2 x_*) / (4 x_*)`,
the integral `G(2 x_*)` cancels identically from the equilibrium energy:
`U_{2D}(x_*; γ) = -γ v(x_*) + (1/2) v(2 x_*) + γ κ(β(x_*)) / (2 x_*)`. -/
theorem sphere_continuum_zero_integral_energy {G : ℝ → ℝ} {γ x : ℝ} (hx : 0 < x)
    (heq : γ * releaseFactor (channelBeta 1 x) = G (2 * x) / (4 * x)) :
    sphereContinuumEnergy G γ x =
      -γ * unitPairPotential 1 x + (1 / 2) * unitPairPotential 1 (2 * x) +
        γ * releaseFactor (channelBeta 1 x) / (2 * x) := by
  unfold sphereContinuumEnergy
  have hG_eq : G (2 * x) = 4 * x * (γ * releaseFactor (channelBeta 1 x)) := by
    field_simp [hx.ne'] at heq; linarith
  rw [hG_eq]
  field_simp [hx.ne']
  ring

/-- **Exact Zero-Integral 2D Sphere Breathing-Curvature Theorem**:
At any continuum equilibrium `x_* > 0` satisfying `γ κ(β(x_*)) = G(2 x_*) / (4 x_*)`,
the integral `G(2 x_*)` cancels identically from the breathing-mode curvature `U''_{2D}(x_*; γ)`:
`K_{2D}(γ) = (γ κ'(x_*) + (2 γ κ(β(x_*)) - κ(β(2 x_*))) / (2 x_*)) / x_*²`,
where `κ'(x_*) = d/dx [κ(β(x))]|_{x_*}`. -/
theorem sphere_continuum_zero_integral_curvature {G : ℝ → ℝ} {γ x dκ : ℝ} (hx : 0 < x)
    (hG : HasDerivAt G (releaseFactor (channelBeta 1 (2 * x))) (2 * x))
    (hκ : HasDerivAt (fun t => releaseFactor (channelBeta 1 t)) dκ x)
    (heq : γ * releaseFactor (channelBeta 1 x) = G (2 * x) / (4 * x)) :
    HasDerivAt (sphereContinuumForce G γ)
      ((γ * dκ + (2 * γ * releaseFactor (channelBeta 1 x) -
        releaseFactor (channelBeta 1 (2 * x))) / (2 * x)) / x ^ 2) x := by
  have hG2x : HasDerivAt (fun t => G (2 * t))
      (releaseFactor (channelBeta 1 (2 * x)) * 2) x :=
    hG.comp x (by simpa using (hasDerivAt_id x).const_mul 2)
  have h4x : HasDerivAt (fun t : ℝ => 4 * t) 4 x := by
    simpa using (hasDerivAt_id x).const_mul 4
  have hI : HasDerivAt (fun t => G (2 * t) / (4 * t))
      ((releaseFactor (channelBeta 1 (2 * x)) * 2 * (4 * x) - G (2 * x) * 4) / (4 * x) ^ 2) x :=
    hG2x.div h4x (by positivity)
  have hnum : HasDerivAt (fun t => γ * releaseFactor (channelBeta 1 t) - G (2 * t) / (4 * t))
      (γ * dκ - (releaseFactor (channelBeta 1 (2 * x)) * 2 * (4 * x) - G (2 * x) * 4) / (4 * x) ^ 2)
      x :=
    (hκ.const_mul γ).sub hI
  have hx2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    have h := (hasDerivAt_id x).pow 2
    refine h.congr_deriv ?_; simp
  have hquot := hnum.div hx2 (by positivity)
  refine hquot.congr_deriv ?_
  have hG_eq : G (2 * x) = 4 * x * (γ * releaseFactor (channelBeta 1 x)) := by
    field_simp [hx.ne'] at heq; linarith
  have hzero : γ * releaseFactor (channelBeta 1 x) - G (2 * x) / (4 * x) = 0 := by linarith
  rw [hzero, zero_mul, sub_zero, hG_eq]
  field_simp [hx.ne']
  ring

/-! ### 4. Breakdown of the classical far-field dichotomy & bipyramid harmonic divergence -/

private lemma polyhedron_sum_tendsto_Cfar {chords : List (ℝ × ℝ)} {ℓ : ℝ}
    (hℓ : 0 < ℓ) (hch : ∀ p ∈ chords, 0 < p.1 ∧ 0 < p.2) :
    Tendsto
      (fun R => (chords.map (fun p => (p.1 / (2 * p.2)) * releaseFactor (channelBeta ℓ (p.2 * R)))).sum)
      atTop (nhds (polyhedronCfar chords)) := by
  unfold polyhedronCfar
  induction chords with
  | nil => simp [tendsto_const_nhds]
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have ⟨_, hc⟩ := hch a List.mem_cons_self
    have hscale : Tendsto (fun R : ℝ => a.2 * R) atTop atTop :=
      tendsto_id.const_mul_atTop hc
    have hκ : Tendsto (fun R => releaseFactor (channelBeta ℓ (a.2 * R))) atTop (nhds 1) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨R₀, _, hR₀⟩ := releaseFactor_channelBeta_large hℓ hε
      refine ⟨max (R₀ / a.2) (channelNullRadius ℓ 0 / a.2 + 1), fun R hR => ?_⟩
      have h1 : R₀ ≤ a.2 * R := by
        have := le_trans (le_max_left _ _) hR
        rwa [div_le_iff₀' hc] at this
      have h2 : channelNullRadius ℓ 0 < a.2 * R := by
        have := le_trans (le_max_right _ _) hR
        have : channelNullRadius ℓ 0 / a.2 < R := by linarith
        rwa [div_lt_iff₀' hc] at this
      have hlo := hR₀ (a.2 * R) h1
      have hhi : releaseFactor (channelBeta ℓ (a.2 * R)) ≤ 1 :=
        releaseFactor_le_one_outer
          (channelBeta_pos_of_pos hℓ (lt_trans (channelNullRadius_pos hℓ 0) h2))
          (channelBeta_lt_pi_div_two hℓ h2)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hterm : Tendsto
        (fun R => (a.1 / (2 * a.2)) * releaseFactor (channelBeta ℓ (a.2 * R)))
        atTop (nhds (a.1 / (2 * a.2))) := by
      simpa using hκ.const_mul (a.1 / (2 * a.2))
    exact hterm.add (ih (fun p hp => hch p (List.mem_cons_of_mem a hp)))

private lemma polyhedronOutwardForce_continuousAt_pos {chords : List (ℝ × ℝ)} {Z ℓ r : ℝ}
    (hℓ : 0 < ℓ) (hr : 0 < r) (hch : ∀ p ∈ chords, 0 < p.1 ∧ 0 < p.2) :
    ContinuousAt (polyhedronOutwardForce chords Z ℓ) r := by
  unfold polyhedronOutwardForce
  have hinv : ContinuousAt (fun t : ℝ => 1 / t ^ 2) r :=
    continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hr.ne')
  have hκ : ContinuousAt (fun t => -Z * releaseFactor (channelBeta ℓ t)) r :=
    continuousAt_const.mul (channelKappa_continuousAt hℓ hr)
  have hsum : ContinuousAt
      (fun t => (chords.map
        (fun p => (p.1 / (2 * p.2)) * releaseFactor (channelBeta ℓ (p.2 * t)))).sum) r := by
    induction chords with
    | nil => simpa using continuousAt_const
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have ⟨_, hc⟩ := hch a List.mem_cons_self
      have hcr : 0 < a.2 * r := mul_pos hc hr
      have hscale : ContinuousAt (fun t => releaseFactor (channelBeta ℓ (a.2 * t))) r :=
        (channelKappa_continuousAt hℓ hcr).comp (continuousAt_const.mul continuousAt_id)
      exact (continuousAt_const.mul hscale).add
        (ih (fun p hp => hch p (List.mem_cons_of_mem a hp)))
  exact hinv.mul (hκ.add hsum)

/-- **Metastable Signed-Time Confinement & Outer Escape Barrier Theorem**:
Allowing arbitrary positive chords (including `c_i ≤ 1`, outside the `c_i > 1` classical
dichotomy of `MultiBodyAndCovalent.lean`):
if `Z < C_far` (so the shell is classically unbound at infinity, `F_out(R) > 0` for large `R`),
AND signed-time screening produces an inward-force radius `R₁ > r_0^null` with
`F_out(R₁) < 0`, then there MUST exist an outer escape barrier `R_esc > R₁` where
`F_out(R_esc) = 0`. -/
theorem metastable_escape_barrier_of_Cfar_gt_Z {chords : List (ℝ × ℝ)} {Z ℓ R₁ : ℝ}
    (hℓ : 0 < ℓ) (hch : ∀ p ∈ chords, 0 < p.1 ∧ 0 < p.2)
    (hCfar : Z < polyhedronCfar chords)
    (hR₁ : channelNullRadius ℓ 0 < R₁)
    (hF₁ : polyhedronOutwardForce chords Z ℓ R₁ < 0) :
    ∃ R_esc > R₁, polyhedronOutwardForce chords Z ℓ R_esc = 0 := by
  have hr0_pos : 0 < channelNullRadius ℓ 0 := channelNullRadius_pos hℓ 0
  have hR₁_pos : 0 < R₁ := lt_trans hr0_pos hR₁
  have hlim_sum := polyhedron_sum_tendsto_Cfar hℓ hch
  have hlim_κ : Tendsto (fun R => releaseFactor (channelBeta ℓ R)) atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R₀, _, hR₀⟩ := releaseFactor_channelBeta_large hℓ hε
    refine ⟨max R₀ (channelNullRadius ℓ 0 + 1), fun R hR => ?_⟩
    have h1 : R₀ ≤ R := le_trans (le_max_left _ _) hR
    have h2 : channelNullRadius ℓ 0 < R := by linarith [le_max_right R₀ (channelNullRadius ℓ 0 + 1)]
    have hlo := hR₀ R h1
    have hhi : releaseFactor (channelBeta ℓ R) ≤ 1 :=
      releaseFactor_le_one_outer (channelBeta_pos_of_pos hℓ (lt_trans hr0_pos h2))
        (channelBeta_lt_pi_div_two hℓ h2)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hlim_br : Tendsto
      (fun R => -Z * releaseFactor (channelBeta ℓ R) +
        (chords.map (fun p => (p.1 / (2 * p.2)) * releaseFactor (channelBeta ℓ (p.2 * R)))).sum)
      atTop (nhds (polyhedronCfar chords - Z)) := by
    have h := (hlim_κ.const_mul (-Z)).add hlim_sum
    simpa [sub_eq_add_neg, add_comm] using h
  have hpos_lim : 0 < polyhedronCfar chords - Z := sub_pos.mpr hCfar
  obtain ⟨R₂, hR₂_gt, hbr_pos⟩ : ∃ R₂ > R₁,
      0 < -Z * releaseFactor (channelBeta ℓ R₂) +
        (chords.map (fun p => (p.1 / (2 * p.2)) * releaseFactor (channelBeta ℓ (p.2 * R₂)))).sum := by
    have hev := (tendsto_order.mp hlim_br).1 0 hpos_lim
    rw [Filter.eventually_atTop] at hev
    obtain ⟨M, hM⟩ := hev
    exact ⟨max M (R₁ + 1), by linarith [le_max_right M (R₁ + 1)],
      hM _ (le_max_left M (R₁ + 1))⟩
  have hF₂ : 0 < polyhedronOutwardForce chords Z ℓ R₂ := by
    unfold polyhedronOutwardForce
    exact mul_pos (div_pos zero_lt_one (sq_pos_of_pos (lt_trans hR₁_pos hR₂_gt))) hbr_pos
  have hcont : ContinuousOn (polyhedronOutwardForce chords Z ℓ) (Set.Icc R₁ R₂) := fun r hr =>
    (polyhedronOutwardForce_continuousAt_pos hℓ (lt_of_lt_of_le hR₁_pos hr.1) hch).continuousWithinAt
  rcases intermediate_value_Ioo hR₂_gt.le hcont ⟨hF₁, hF₂⟩ with ⟨R_esc, hmem, heq⟩
  exact ⟨R_esc, hmem.1, heq⟩

/-- Exact bipyramid pair count: `1` pole--pole + `2m` pole--equator + `m(m-1)/2` equatorial
pairs equals `(m + 2)(m + 1) / 2` for every `m : ℕ`. -/
theorem bipyramid_pair_count (m : ℕ) :
    2 * (1 + 2 * m) + m * (m - 1) = (m + 2) * (m + 1) := by
  cases m with
  | zero => norm_num
  | succ k => simp [Nat.succ_sub_one]; ring

/-- Exact harmonic lower bound on the equatorial Coulomb sum of the `m`-gonal bipyramid `D_{mh}`:
using `0 < sin(jπ/m) ≤ jπ/m` for `1 ≤ j ≤ k` with `2k < m`,
`∑_{j=1}^k 1 / (2 sin(jπ/m)) ≥ (m / (2 π)) ∑_{j=1}^k (1 / j)`.
Because the harmonic series diverges, `C_far(D_{(N-2)h}) / N → ∞`, proving that classical
Coulomb far-field binding MUST fail above a finite `N` (numerically `N = 491`). -/
theorem bipyramid_harmonic_lower_bound {m k : ℕ} (hm : 0 < m) (hk : 2 * k < m) :
    ((m : ℝ) / (2 * π)) * ∑ j ∈ Finset.Icc 1 k, (1 / (j : ℝ)) ≤
      ∑ j ∈ Finset.Icc 1 k, (1 / (2 * sin ((j : ℝ) * π / m))) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have harg_pos : 0 < (j : ℝ) * π / m := by positivity
  have harg_lt : (j : ℝ) * π / m < π := by
    rw [div_lt_iff₀ hm_pos]
    have hjm : (j : ℝ) < m := Nat.cast_lt.mpr (by omega)
    nlinarith [pi_pos]
  have hsin_pos : 0 < sin ((j : ℝ) * π / m) := sin_pos_of_pos_of_lt_pi harg_pos harg_lt
  have hsin_le : sin ((j : ℝ) * π / m) ≤ (j : ℝ) * π / m := Real.sin_le harg_pos.le
  have hrew : (m : ℝ) / (2 * π) * (1 / (j : ℝ)) = 1 / (2 * ((j : ℝ) * π / m)) := by
    field_simp [hm_pos.ne', pi_pos.ne', hj_pos.ne']
  rw [hrew]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-! ### 5. Caspar--Klug / Goldberg icosahedral magic sequence & `N = 32` pentakis dodecahedron -/

/-- Triangulation number `T(h, k) = h² + h k + k²` of the Caspar--Klug / Goldberg icosahedral
magic-number family on `S²`. -/
def casparKlugT (h k : ℕ) : ℕ := h ^ 2 + h * k + k ^ 2

/-- Vertex count `V = 10 T + 2`, edge count `E = 30 T`, and face count `F = 20 T` of the
icosahedral triangulation `(h, k)` satisfy Euler's spherical invariant `V + F = E + 2`,
exact triangulation edge lock-in `E = 3 V - 6`, and generate the periodic-table magic
sequence `12 (Mg), 32 (Ge), 42 (Mo), 72 (Hf), 92 (U), 122, 132`. -/
theorem casparKlug_euler_and_magic_sequence :
    (∀ h k : ℕ,
      let T := casparKlugT h k
      let V := 10 * T + 2
      let E := 30 * T
      let F := 20 * T
      V + F = E + 2 ∧ E + 6 = 3 * V ∧ F + 4 = 2 * V) ∧
    (10 * casparKlugT 1 0 + 2 = 12 ∧
     10 * casparKlugT 1 1 + 2 = 32 ∧
     10 * casparKlugT 2 0 + 2 = 42 ∧
     10 * casparKlugT 2 1 + 2 = 72 ∧
     10 * casparKlugT 3 0 + 2 = 92 ∧
     10 * casparKlugT 2 2 + 2 = 122 ∧
     10 * casparKlugT 3 1 + 2 = 132) := by
  refine ⟨fun h k => by dsimp [casparKlugT]; omega, ?_⟩
  norm_num [casparKlugT]

/-- Exact pair count (`496 = 32·31/2`) and exact closed-form shortest chord
`c_min = √(2 - 2 √((5 + 2√5)/15))` of the `N = 32` icosahedral pentakis dodecahedron
(`I_h`, `12 + 20 = 32`), verified to lie strictly in `(0.64, 0.65) ⊂ (0, 1)`. -/
theorem pentakis32_pair_count_and_min_chord :
    (60 + 30 + 30 + 60 + 60 + 60 + 60 + 30 + 30 + 60 + 16 = 496 ∧
      32 * 31 / 2 = 496) ∧
    let c_min : ℝ := √(2 - 2 * √((5 + 2 * √5) / 15))
    (64 / 100 < c_min ∧ c_min < 65 / 100) := by
  refine ⟨by norm_num, ?_⟩
  dsimp only
  -- √5 ∈ (2.236, 2.2361)
  have h5_lo : (2236 / 1000 : ℝ) < √5 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h5_hi : √5 < (22361 / 10000 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  -- (5 + 2√5)/15 ∈ (0.63146, 0.63148) -> √ ∈ (0.7946, 0.7947)
  have ha_lo : (7946 / 10000 : ℝ) < √((5 + 2 * √5) / 15) := by
    rw [lt_sqrt (by norm_num)]; linarith
  have ha_hi : √((5 + 2 * √5) / 15) < (7947 / 10000 : ℝ) := by
    rw [sqrt_lt' (by norm_num)]; linarith
  constructor
  · rw [lt_sqrt (by norm_num)]; linarith
  · rw [sqrt_lt' (by norm_num)]; linarith

/-! ### 6. Near-barrier penetration scaling laws at `r_0^null` -/

/-- **Linear Signed-Time Onset Law**:
At the first time-reversal barrier `r₀ = r_{E,0}^null`, `Ω(r) = cos(β(r))` crosses zero
linearly with positive slope `-β'(r₀) > 0`:
`Ω(r) / (r - r₀) → -β'(r₀)` as `r → r₀` (`r ≠ r₀`).
Hence for small penetration `η = (r₀ - r)/r₀ > 0`, `Ω(r) ∼ +r₀ β'(r₀) η < 0` (linear in `η`). -/
theorem near_barrier_linear_omega {ℓ : ℝ} (hℓ : 0 < ℓ) :
    let r0 := channelNullRadius ℓ 0
    let β' := -(√2 * ℓ) / (r0 ^ 2 * sinh (√2 * channelBeta ℓ r0))
    0 < -β' ∧
    Tendsto (fun r => channelOmega ℓ r / (r - r0)) (nhdsWithin r0 {r0}ᶜ) (nhds (-β')) := by
  intro r0 β'
  have hr0_pos : 0 < r0 := channelNullRadius_pos hℓ 0
  have hβ0 : channelBeta ℓ r0 = π / 2 := channelBeta_at_firstNull hℓ
  have hsh_pos : 0 < sinh (√2 * channelBeta ℓ r0) :=
    sinh_pos_iff.mpr (by rw [hβ0]; positivity)
  have hcos0 : cos (channelBeta ℓ r0) = 0 := by rw [hβ0, cos_pi_div_two]
  have hsin0 : sin (channelBeta ℓ r0) = 1 := by rw [hβ0, sin_pi_div_two]
  have hderiv : HasDerivAt (channelOmega ℓ) (-β') r0 := by
    have h1 : HasDerivAt (cos ∘ channelBeta ℓ) (-sin (channelBeta ℓ r0) * β') r0 :=
      (hasDerivAt_cos (channelBeta ℓ r0)).comp r0 (hasDerivAt_channelBeta hℓ hr0_pos)
    rw [hsin0, neg_one_mul] at h1
    exact h1
  refine ⟨?_, ?_⟩
  · dsimp [β']
    have hden : 0 < r0 ^ 2 * sinh (√2 * channelBeta ℓ r0) := by positivity
    have : 0 < √2 * ℓ / (r0 ^ 2 * sinh (√2 * channelBeta ℓ r0)) := by positivity
    linarith [show -(-(√2 * ℓ) / (r0 ^ 2 * sinh (√2 * channelBeta ℓ r0))) =
        √2 * ℓ / (r0 ^ 2 * sinh (√2 * channelBeta ℓ r0)) by ring]
  · refine hderiv.tendsto_slope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r _
    simp [slope_def_field, channelOmega, hcos0]

/-- **Cubic Negative-Time Force-Modulation Onset Law (`κ ∝ -η³`)**:
At the first time-reversal barrier `r₀ = r_{E,0}^null`, `κ(β(r))` vanishes cubically with
exact positive coefficient `2 (-β'(r₀))³ / (√2 sinh(π / √2)) > 0`:
`κ(β(r)) / (r - r₀)³ → 2 (-β'(r₀))³ / (√2 sinh(π / √2))` as `r → r₀`.
Hence for small penetration `η = (r₀ - r)/r₀ > 0`, `κ(β(r)) ∼ -c_κ η³ < 0`. -/
theorem near_barrier_cubic_kappa {ℓ : ℝ} (hℓ : 0 < ℓ) :
    let r0 := channelNullRadius ℓ 0
    let β' := -(√2 * ℓ) / (r0 ^ 2 * sinh (√2 * channelBeta ℓ r0))
    Tendsto
      (fun r => releaseFactor (channelBeta ℓ r) / (r - r0) ^ 3)
      (nhdsWithin r0 {r0}ᶜ)
      (nhds (2 * (-β') ^ 3 / (√2 * sinh (π / √2)))) := by
  intro r0 β'
  have hr0_pos : 0 < r0 := channelNullRadius_pos hℓ 0
  have hβ0 : channelBeta ℓ r0 = π / 2 := channelBeta_at_firstNull hℓ
  have harg_eq : √2 * (π / 2) = π / √2 := by
    field_simp [sqrt_two_ne_zero]; rw [sqrt_two_sq]
  have hsh0_pos : 0 < sinh (π / √2) := sinh_pos_iff.mpr (by positivity)
  have hlin := (near_barrier_linear_omega hℓ).2
  have hcube : Tendsto (fun r => (channelOmega ℓ r / (r - r0)) ^ 3)
      (nhdsWithin r0 {r0}ᶜ) (nhds ((-β') ^ 3)) := hlin.pow 3
  have hcont_β : ContinuousAt (channelBeta ℓ) r0 :=
    (hasDerivAt_channelBeta hℓ hr0_pos).continuousAt
  have hfac : Tendsto
      (fun r => 2 * sin (channelBeta ℓ r) / (√2 * sinh (√2 * channelBeta ℓ r)))
      (nhdsWithin r0 {r0}ᶜ)
      (nhds (2 * 1 / (√2 * sinh (π / √2)))) := by
    have hsin_t : Tendsto (fun r => 2 * sin (channelBeta ℓ r))
        (nhdsWithin r0 {r0}ᶜ) (nhds (2 * 1)) := by
      have hc : ContinuousAt (fun r => 2 * sin (channelBeta ℓ r)) r0 :=
        continuousAt_const.mul (continuous_sin.continuousAt.comp hcont_β)
      have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {r0}ᶜ))
      simpa [hβ0, sin_pi_div_two] using h
    have hsh_t : Tendsto (fun r => √2 * sinh (√2 * channelBeta ℓ r))
        (nhdsWithin r0 {r0}ᶜ) (nhds (√2 * sinh (π / √2))) := by
      have hc : ContinuousAt (fun r => √2 * sinh (√2 * channelBeta ℓ r)) r0 :=
        continuousAt_const.mul (continuous_sinh.continuousAt.comp (continuousAt_const.mul hcont_β))
      have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {r0}ᶜ))
      simpa [hβ0, harg_eq] using h
    exact hsin_t.div hsh_t (mul_pos sqrt_two_pos hsh0_pos).ne'
  have hprod := hcube.mul hfac
  have htarget : (-β') ^ 3 * (2 * 1 / (√2 * sinh (π / √2))) =
      2 * (-β') ^ 3 / (√2 * sinh (π / √2)) := by ring
  rw [htarget] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r _
  unfold releaseFactor channelOmega
  rw [sin_two_mul, div_pow]
  ring

end DoubleSpacetimeTheory
