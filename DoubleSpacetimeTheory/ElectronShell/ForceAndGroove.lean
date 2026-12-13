import DoubleSpacetimeTheory.ElectronShell.ShellCalculus
import DoubleSpacetimeTheory.ElectronShell.Nist
import DoubleSpacetimeTheory.Gravity.Channels
import DoubleSpacetimeTheory.Quantum.Entanglement

/-!
# Electron-shell force channel, grooves, curvature balance, shell counts, and Pauli exclusion

This module formalizes the single-center force, barrier-groove, Bohm curvature-balance,
angular-seat, and dual-spinor Pauli exclusion results of `papers/dst-electron-shell.tex`
and `papers/japanese/dst-electron-shell-ja.tex`:

1. **Weak-field series algebra**: exact rational coefficients for
   `Ω_E(U) = 1 - U + (1/2) U² - (3/10) U³ + (57/280) U⁴`,
   `V_E / (k q₁ q₂ / r) = 1 - 2 U + (14/5) U² - (113/35) U³`,
   `κ(U) = 1 - 4 U + (42/5) U² - (452/35) U³`,
   `v(U) - κ(U) = 2 U - (28/5) U² + (339/35) U³`, and
   `S(r) = 4 ℓ / r⁴ - (84/5) ℓ² / r⁵`.
2. **Asymptotic geometric layer contraction**:
   `r_{E, n+1}^null / r_{E, n}^null → exp(-√2 π)` as `n → ∞`.
3. **Mass + charge channel non-cancellation and CODATA coupling bounds**:
   same-sign forces cannot cancel; bare and modulated `G m_e m_p / (k e²)` and `G m_e² / (k e²)`
   bounds; Bohr cap `ℓ_E < U_0^null a₀`.
4. **Quartic spherical groove at every time-reversal barrier**:
   exact quartic leading-order behavior
   `(V_E(r) - V_E(r_n^null)) / (r - r_n^null)⁴ → (k e² / (4 ℓ_E)) (β'(r_n^null))⁴`.
5. **Global radial stability and uniqueness of the Bohm curvature balance**:
   no outer-well root for `a ≤ a₀`; unique strictly restoring outer-well root for every `a > a₀`.
6. **Angular modes, principal shell capacities, and two-electron angular stability**:
   `2 n² = 2, 8, 18, 32`, `l(l+1) = 0, 2, 6, 12`, and antipodal minimum vs maximum on a sphere.
7. **Pauli exclusion from dual-spinor orthogonality on `ℂ²`**:
   spin-reversed partner `u_⊥ = (-u₁*, u₀*)` is orthogonal to `u`, reverses the Bloch vector,
   no third mutually orthogonal nonzero spinor exists in `ℂ²`, and a repeated ray `u ⊗ u` is
   symmetric and never a scalar multiple of the antisymmetric singlet `u ⊗ u_⊥ - u_⊥ ⊗ u`.
-/

open Real Filter Topology Matrix

namespace DoubleSpacetimeTheory

/-! ### Shared channel helpers -/

/-- Two positive reals with equal squares are equal. -/
lemma eq_of_sq_eq_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ^ 2 = b ^ 2) : a = b := by
  nlinarith

/-- Continuity of the radial modulation `r ↦ κ(β(r))` at every positive radius `r > 0`. -/
lemma channelKappa_continuousAt {ℓ r : ℝ} (hℓ : 0 < ℓ) (hr : 0 < r) :
    ContinuousAt (fun t => releaseFactor (channelBeta ℓ t)) r :=
  ((hasDerivAt_releaseFactor (channelBeta_pos_of_pos hℓ hr)).comp r
    (hasDerivAt_channelBeta hℓ hr)).continuousAt

/-- Strict monotonicity of `r ↦ κ(β(r))` across the closed outer positive-time well
`[r_0^null, ∞)`. -/
lemma channelKappa_strictMonoOn {ℓ : ℝ} (hℓ : 0 < ℓ) :
    StrictMonoOn (fun r => releaseFactor (channelBeta ℓ r))
      (Set.Ici (channelNullRadius ℓ 0)) := by
  have hr0_pos : 0 < channelNullRadius ℓ 0 := channelNullRadius_pos hℓ 0
  have hcont : ContinuousOn (fun r => releaseFactor (channelBeta ℓ r))
      (Set.Ici (channelNullRadius ℓ 0)) := fun r hr =>
    (channelKappa_continuousAt hℓ (lt_of_lt_of_le hr0_pos hr)).continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ici _) hcont ?_
  intro r hr
  rw [interior_Ici] at hr
  have ⟨hd, hpos⟩ := deriv_channelKappa_pos_outer hℓ hr
  rwa [hd.deriv]

/-- Any radius inside the first negative-time reversed layer `(r_0^eq, r_0^null)` has field angle
strictly in `(π/2, π)`. -/
lemma channelBeta_in_firstReversed {ℓ r : ℝ} (hℓ : 0 < ℓ)
    (hlo : channelEqRadius ℓ 0 < r) (hhi : r < channelNullRadius ℓ 0) :
    π / 2 < channelBeta ℓ r ∧ channelBeta ℓ r < π := by
  have hU_null : 0 < fieldPotential (π / 2) := fieldPotential_pos (by positivity)
  have hU_eq : 0 < fieldPotential π := fieldPotential_pos (by positivity)
  have hreq_pos : 0 < channelEqRadius ℓ 0 := by
    rw [channelEqRadius_zero]; exact div_pos hℓ hU_eq
  have hr_pos : 0 < r := lt_trans hreq_pos hlo
  have hU_gt : fieldPotential (π / 2) < ℓ / r := by
    rw [channelNullRadius_zero] at hhi
    rw [lt_div_iff₀ hr_pos]
    have := (lt_div_iff₀ hU_null).mp hhi
    linarith
  have hU_lt : ℓ / r < fieldPotential π := by
    rw [channelEqRadius_zero] at hlo
    rw [div_lt_iff₀ hr_pos]
    have := (div_lt_iff₀ hU_eq).mp hlo
    linarith
  constructor
  · unfold channelBeta
    have hst := fieldAngle_strictMono (Set.mem_Ici.mpr hU_null.le)
      (Set.mem_Ici.mpr (div_pos hℓ hr_pos).le) hU_gt
    rwa [fieldAngle_fieldPotential (by positivity : (0 : ℝ) ≤ π / 2)] at hst
  · unfold channelBeta
    have hst := fieldAngle_strictMono (Set.mem_Ici.mpr (div_pos hℓ hr_pos).le)
      (Set.mem_Ici.mpr hU_eq.le) hU_lt
    rwa [fieldAngle_fieldPotential (by positivity : (0 : ℝ) ≤ π)] at hst

/-! ### 1. Exact weak-field series algebra -/

/-- Truncated degree-4 rational power series multiplication (mod `U⁵`). -/
def psMul4 (a b : Fin 5 → ℚ) : Fin 5 → ℚ
  | 0 => a 0 * b 0
  | 1 => a 0 * b 1 + a 1 * b 0
  | 2 => a 0 * b 2 + a 1 * b 1 + a 2 * b 0
  | 3 => a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0
  | 4 => a 0 * b 4 + a 1 * b 3 + a 2 * b 2 + a 3 * b 1 + a 4 * b 0

/-- Exact weak-field series coefficients through `U⁴`:
inverting `U = sinh(β/√2)² = y/2 + y²/12 + y³/180 + y⁴/5040 + O(y⁵)` (`y = β²`) gives
`y = 2U - (2/3)U² + (16/45)U³ - (8/35)U⁴ + O(U⁵)`,
`Ω_E = cos β = 1 - U + (1/2)U² - (3/10)U³ + (57/280)U⁴ + O(U⁵)`,
`V_E / (k q₁ q₂ / r) = (1 - Ω_E⁴) / (4U) = 1 - 2U + (14/5)U² - (113/35)U³ + O(U⁴)`,
`κ(U) = d/dU [U · V_E/(k q₁ q₂ / r)] = 1 - 4U + (42/5)U² - (452/35)U³ + O(U⁴)`,
the virial defect `v(U) - κ(U) = 2U - (28/5)U² + (339/35)U³ + O(U⁴)`,
and `S(r) = (1/r²) dκ/dr = 4 ℓ / r⁴ - (84/5) ℓ² / r⁵ + O(ℓ³/r⁶)`. -/
theorem weak_field_series_exact :
    let y : Fin 5 → ℚ := ![0, 2, -(2 / 3), 16 / 45, -(8 / 35)]
    let y2 := psMul4 y y
    let y3 := psMul4 y2 y
    let y4 := psMul4 y3 y
    let U_ser : Fin 5 → ℚ := fun k =>
      (1 / 2) * y k + (1 / 12) * y2 k + (1 / 180) * y3 k + (1 / 5040) * y4 k
    let Ω_ser : Fin 5 → ℚ := fun k =>
      (if k = 0 then (1 : ℚ) else 0) - (1 / 2) * y k + (1 / 24) * y2 k -
        (1 / 720) * y3 k + (1 / 40320) * y4 k
    let Ω2 := psMul4 Ω_ser Ω_ser
    let Ω4 := psMul4 Ω2 Ω2
    let V_num : Fin 5 → ℚ := fun k => (if k = 0 then (1 : ℚ) else 0) - Ω4 k
    -- U_ser = U + O(U⁵)
    (U_ser 0 = 0 ∧ U_ser 1 = 1 ∧ U_ser 2 = 0 ∧ U_ser 3 = 0 ∧ U_ser 4 = 0) ∧
    -- Ω_E(U) = 1 - U + (1/2) U² - (3/10) U³ + (57/280) U⁴ + O(U⁵)
    (Ω_ser 0 = 1 ∧ Ω_ser 1 = -1 ∧ Ω_ser 2 = 1 / 2 ∧
      Ω_ser 3 = -(3 / 10) ∧ Ω_ser 4 = 57 / 280) ∧
    -- (1 - Ω_E⁴) / (4 U) = 1 - 2 U + (14/5) U² - (113/35) U³ + O(U⁴)
    (V_num 0 = 0 ∧ V_num 1 / 4 = 1 ∧ V_num 2 / 4 = -2 ∧
      V_num 3 / 4 = 14 / 5 ∧ V_num 4 / 4 = -(113 / 35)) ∧
    -- κ(U) = 1 - 4 U + (42/5) U² - (452/35) U³ + O(U⁴)
    ((1 : ℚ) * (V_num 1 / 4) = 1 ∧
      2 * (V_num 2 / 4) = -4 ∧
      3 * (V_num 3 / 4) = 42 / 5 ∧
      4 * (V_num 4 / 4) = -(452 / 35)) ∧
    -- v(U) - κ(U) = 2 U - (28/5) U² + (339/35) U³ + O(U⁴),
    -- the coefficient of U^k in κ being (k + 1) times its coefficient in v
    ((V_num 1 / 4) - 1 * (V_num 1 / 4) = 0 ∧
      (V_num 2 / 4) - 2 * (V_num 2 / 4) = 2 ∧
      (V_num 3 / 4) - 3 * (V_num 3 / 4) = -(28 / 5) ∧
      (V_num 4 / 4) - 4 * (V_num 4 / 4) = 339 / 35) ∧
    -- S(r) leading coefficients: 4 ℓ / r⁴ - (84/5) ℓ² / r⁵
    (-(1 : ℚ) * (-4) = 4 ∧ -(2 : ℚ) * (42 / 5) = -(84 / 5)) := by
  dsimp only
  simp only [psMul4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  norm_num

/-! ### 2. Geometric layer contraction ratio `exp(-√2 π)` -/

private lemma sinh_eq_exp_mul_one_sub (x : ℝ) :
    Real.sinh x = (Real.exp x / 2) * (1 - Real.exp (-2 * x)) := by
  rw [Real.sinh_eq]
  have h : Real.exp x * Real.exp (-2 * x) = Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  linarith

/-- Exact asymptotic ratio of successive time-reversal barriers:
`r_{E, n+1}^null / r_{E, n}^null = sinh²((n + 1/2)π/√2) / sinh²((n + 3/2)π/√2) → exp(-√2 π)`. -/
theorem layer_contraction_limit {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Tendsto (fun n : ℕ => channelNullRadius ℓ (n + 1) / channelNullRadius ℓ n)
      atTop (nhds (Real.exp (-(√2 * π)))) := by
  let x : ℕ → ℝ := fun n => (((n : ℝ) + 1 / 2) * π) / √2
  set δ : ℝ := π / √2
  have hδ_pos : 0 < δ := div_pos pi_pos sqrt_two_pos
  have hstep : ∀ n : ℕ, x (n + 1) = x n + δ := fun n => by
    dsimp [x, δ]; push_cast; ring
  have hx_pos : ∀ n : ℕ, 0 < x n := fun n => div_pos (by positivity) sqrt_two_pos
  have hrew : ∀ n : ℕ,
      channelNullRadius ℓ (n + 1) / channelNullRadius ℓ n =
        (sinh (x n) / sinh (x (n + 1))) ^ 2 := by
    intro n
    unfold channelNullRadius fieldPotential
    have h1 : 0 < sinh (x n) := sinh_pos_iff.mpr (hx_pos n)
    have h2 : 0 < sinh (x (n + 1)) := sinh_pos_iff.mpr (hx_pos (n + 1))
    dsimp [x] at h1 h2 ⊢
    field_simp [hℓ.ne', h1.ne', h2.ne']
  simp_rw [hrew]
  have htarget : (Real.exp (-δ)) ^ 2 = Real.exp (-(√2 * π)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [δ]
    field_simp [sqrt_two_ne_zero]
    nlinarith [sqrt_two_sq]
  rw [← htarget]
  refine Filter.Tendsto.pow ?_ 2
  have hratio : ∀ n : ℕ,
      sinh (x n) / sinh (x (n + 1)) =
        Real.exp (-δ) * ((1 - Real.exp (-2 * x n)) / (1 - Real.exp (-2 * x (n + 1)))) := by
    intro n
    rw [sinh_eq_exp_mul_one_sub (x n), sinh_eq_exp_mul_one_sub (x (n + 1)), hstep n,
      Real.exp_add, Real.exp_neg]
    have hden_pos : 0 < 1 - Real.exp (-2 * (x n + δ)) := by
      have : Real.exp (-2 * (x n + δ)) < Real.exp 0 :=
        Real.exp_lt_exp.mpr (by linarith [hx_pos n])
      simpa using this
    field_simp [(Real.exp_pos (x n)).ne', (Real.exp_pos δ).ne', hden_pos.ne']
  simp_rw [hratio]
  have hlin : Tendsto (fun n : ℕ => -2 * x n) atTop atBot := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1 / 2) * δ) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hδ_pos
    exact (tendsto_neg_atTop_atBot.comp (h1.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).congr
      fun n => by dsimp [x, δ]; ring
  have hexp1 : Tendsto (fun n : ℕ => 1 - Real.exp (-2 * x n)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (Real.tendsto_exp_atBot.comp hlin)
  have hexp2 : Tendsto (fun n : ℕ => 1 - Real.exp (-2 * x (n + 1))) atTop (nhds 1) :=
    hexp1.comp (tendsto_add_atTop_nat 1)
  simpa using (tendsto_const_nhds (x := Real.exp (-δ))).mul (hexp1.div hexp2 one_ne_zero)

/-! ### 3. Mass + charge non-cancellation and CODATA coupling bounds -/

/-- Wherever the mass and charge channels share the same sign (`κ_G > 0` and `κ_E > 0`,
or both `< 0`), the gravitational and electrostatic forces on an electron--proton pair point
in the same direction and cannot cancel. -/
theorem electron_proton_same_sign_no_cancel {κG κE G me mp ke2 r : ℝ}
    (hG : 0 < G) (hme : 0 < me) (hmp : 0 < mp) (hke2 : 0 < ke2) (hr : 0 < r) :
    (0 < κG → 0 < κE → -(κG * (G * me * mp / r ^ 2)) - κE * (ke2 / r ^ 2) < 0) ∧
    (κG < 0 → κE < 0 → 0 < -(κG * (G * me * mp / r ^ 2)) - κE * (ke2 / r ^ 2)) := by
  have h1 : 0 < G * me * mp / r ^ 2 := by positivity
  have h2 : 0 < ke2 / r ^ 2 := by positivity
  exact ⟨fun _ _ => by nlinarith, fun _ _ => by nlinarith⟩

/-- CODATA 2018 bare and modulated mass-to-charge coupling ratio bounds for both `e⁻ p⁺`
and `e⁻ e⁻`, together with the Bohr attraction cap `ℓ_E < U_0^null a₀`. -/
theorem codata_coupling_and_bohr_cap :
    let G : ℝ := 6.67430e-11
    let me : ℝ := me
    let mp : ℝ := mp
    let hbar : ℝ := hbar
    let c : ℝ := cLight
    let alpha : ℝ := alpha
    let ke2 : ℝ := alpha * hbar * c
    let lE : ℝ := hbar / (me * c)
    let a0 : ℝ := lE / alpha
    -- Bare e⁻-p⁺ coupling ratio ≈ 4.408e-40
    (4.407e-40 < G * me * mp / ke2 ∧ G * me * mp / ke2 < 4.409e-40) ∧
    -- Bare e⁻-e⁻ coupling ratio strictly in (2.400e-43, 2.401e-43)
    (2.400e-43 < G * me ^ 2 / ke2 ∧ G * me ^ 2 / ke2 < 2.401e-43) ∧
    -- Electron reduced Compton wavelength strictly in (3861e-16, 3862e-16) m
    (3861e-16 < lE ∧ lE < 3862e-16) ∧
    -- Modulated ratios using κ_E(a₀) ∈ (0.9712, 0.9713) and κ_G(a₀) ∈ (0.9998, 1)
    (∀ κE κG : ℝ, 0.9712 < κE → κE < 0.9713 → 0.9998 < κG → κG < 1 →
      (4.537e-40 < (G * me * mp / ke2) * (κG / κE) ∧
        (G * me * mp / ke2) * (κG / κE) < 4.539e-40) ∧
      (2.471e-43 < (G * me ^ 2 / ke2) * (κG / κE) ∧
        (G * me ^ 2 / ke2) * (κG / κE) < 2.472e-43)) ∧
    -- Bohr cap U_0^null * a₀ ∈ (969e-13, 970e-13) m using U_0^null ∈ (1.8322, 1.8323)
    (∀ U0 : ℝ, 1.8322 < U0 → U0 < 1.8323 →
      969e-13 < U0 * a0 ∧ U0 * a0 < 970e-13 ∧ lE < U0 * a0) := by
  dsimp only
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ?_, ?_⟩
  · intro κE κG hE1 hE2 hG1 hG2
    have hEpos : 0 < κE := by linarith
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [← mul_div_assoc, lt_div_iff₀ hEpos]; nlinarith
    · rw [← mul_div_assoc, div_lt_iff₀ hEpos]; nlinarith
    · rw [← mul_div_assoc, lt_div_iff₀ hEpos]; nlinarith
    · rw [← mul_div_assoc, div_lt_iff₀ hEpos]; nlinarith
  · intro U0 h1 h2
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-! ### 4. Quartic spherical groove at every time-reversal barrier -/

/-- Exact quartic groove limit at any time-reversal barrier `r_n^null`:
as `r → r_n^null` (`r ≠ r_n^null`),
`(V_E(r) - V_E(r_n^null)) / (r - r_n^null)⁴ → (k_e2 / (4 ℓ)) * (β'(r_n^null))⁴ > 0`,
confirming that every barrier is a flat-bottomed quartic spherical groove (vanishing
1st, 2nd, and 3rd derivatives, strictly positive 4th derivative). -/
theorem quartic_barrier_groove_limit (k_e2 : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ) :
    let r0 := channelNullRadius ℓ n
    let β' := -(√2 * ℓ) / (r0 ^ 2 * sinh (√2 * channelBeta ℓ r0))
    Tendsto
      (fun r => (channelPotential (-k_e2) ℓ r - channelPotential (-k_e2) ℓ r0) / (r - r0) ^ 4)
      (nhdsWithin r0 {r0}ᶜ)
      (nhds ((k_e2 / (4 * ℓ)) * β' ^ 4)) := by
  intro r0 β'
  have hr0_pos : 0 < r0 := channelNullRadius_pos hℓ n
  have hβ0 : channelBeta ℓ r0 = ((n : ℝ) + 1 / 2) * π := channelBeta_at_nullRadius hℓ n
  have hcos0 : cos (channelBeta ℓ r0) = 0 := by
    rw [hβ0, show ((n : ℝ) + 1 / 2) * π = (n : ℝ) * π + π / 2 by ring,
      cos_add_pi_div_two, sin_nat_mul_pi, neg_zero]
  have hderiv_cos : HasDerivAt (fun r => cos (channelBeta ℓ r))
      (-sin (channelBeta ℓ r0) * β') r0 := by
    change HasDerivAt (cos ∘ channelBeta ℓ) _ r0
    exact (hasDerivAt_cos (channelBeta ℓ r0)).comp r0 (hasDerivAt_channelBeta hℓ hr0_pos)
  have hslope : Tendsto
      (fun r => (cos (channelBeta ℓ r) - cos (channelBeta ℓ r0)) / (r - r0))
      (nhdsWithin r0 {r0}ᶜ) (nhds (-sin (channelBeta ℓ r0) * β')) := by
    refine hderiv_cos.tendsto_slope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r _
    simp [slope_def_field]
  have hsin_sq : sin (channelBeta ℓ r0) ^ 2 = 1 := by
    have := sin_sq_add_cos_sq (channelBeta ℓ r0)
    rw [hcos0] at this; linarith
  have hpow4 := hslope.pow 4
  rw [show (-sin (channelBeta ℓ r0) * β') ^ 4 = (sin (channelBeta ℓ r0) ^ 2) ^ 2 * β' ^ 4 by ring,
    hsin_sq, one_pow, one_mul] at hpow4
  refine (hpow4.const_mul (k_e2 / (4 * ℓ))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r _
  unfold channelPotential
  rw [hcos0, sub_zero, zero_pow (by norm_num : 4 ≠ 0), div_pow]
  ring

/-! ### 5. Global uniqueness and stability of the Bohm curvature balance -/

/-- Exact Bohm curvature-balance classification on the outer positive-time well `(r_0^null, ∞)`:
1. For `0 < a ≤ a₀`, `F_net(r) = (k_e2 / r²)(a₀/a - κ(β(r))) > 0` everywhere on `(r_0^null, ∞)`
   (no finite outer-well equilibrium exists, including the bare Coulomb decay `a = a₀`).
2. For every lengthened decay `a > a₀`, there exists a UNIQUE outer-well root `r_* > r_0^null`,
   and it is globally restoring across the entire outer well: `F_net(r) > 0` for
   `r_0^null < r < r_*` and `F_net(r) < 0` for `r > r_*`. -/
theorem bohr_curvature_balance_classification {k_e2 ℓ a₀ : ℝ}
    (hke2 : 0 < k_e2) (hℓ : 0 < ℓ) (ha₀ : 0 < a₀) :
    (∀ a : ℝ, 0 < a → a ≤ a₀ → ∀ r > channelNullRadius ℓ 0,
      0 < (k_e2 / r ^ 2) * (a₀ / a - releaseFactor (channelBeta ℓ r))) ∧
    (∀ a : ℝ, a₀ < a →
      ∃! r_star, channelNullRadius ℓ 0 < r_star ∧
        (k_e2 / r_star ^ 2) * (a₀ / a - releaseFactor (channelBeta ℓ r_star)) = 0 ∧
        (∀ r, channelNullRadius ℓ 0 < r → r < r_star →
          0 < (k_e2 / r ^ 2) * (a₀ / a - releaseFactor (channelBeta ℓ r))) ∧
        (∀ r, r_star < r →
          (k_e2 / r ^ 2) * (a₀ / a - releaseFactor (channelBeta ℓ r)) < 0)) := by
  have hr0_pos : 0 < channelNullRadius ℓ 0 := channelNullRadius_pos hℓ 0
  have hκ_strictMono := channelKappa_strictMonoOn hℓ
  constructor
  · intro a ha ha_le r hr
    have hr_pos : 0 < r := lt_trans hr0_pos hr
    have hκ_lt : releaseFactor (channelBeta ℓ r) < 1 :=
      (bohr_signed_coulomb_decay_shift hℓ ha₀ hr).2.1
    have h1_le : 1 ≤ a₀ / a := (one_le_div ha).mpr ha_le
    exact mul_pos (div_pos hke2 (sq_pos_of_pos hr_pos)) (by linarith)
  · intro a ha
    have ha_pos : 0 < a := lt_trans ha₀ ha
    have hratio_pos : 0 < a₀ / a := div_pos ha₀ ha_pos
    have hratio_lt1 : a₀ / a < 1 := (div_lt_one ha_pos).mpr ha
    obtain ⟨R, hR_gt, hR_κ⟩ := releaseFactor_channelBeta_large hℓ (sub_pos.mpr hratio_lt1)
    have hκ_R : a₀ / a < releaseFactor (channelBeta ℓ R) := by
      have := hR_κ R le_rfl; linarith
    have hκ_r0 : releaseFactor (channelBeta ℓ (channelNullRadius ℓ 0)) = 0 := by
      rw [channelBeta_at_firstNull hℓ, releaseFactor_pi_div_two]
    have hcont : ContinuousOn (fun r => releaseFactor (channelBeta ℓ r))
        (Set.Icc (channelNullRadius ℓ 0) R) := fun r hr =>
      (channelKappa_continuousAt hℓ (lt_of_lt_of_le hr0_pos hr.1)).continuousWithinAt
    have hmem : a₀ / a ∈ Set.Ioo
        (releaseFactor (channelBeta ℓ (channelNullRadius ℓ 0)))
        (releaseFactor (channelBeta ℓ R)) := ⟨by linarith, hκ_R⟩
    obtain ⟨r_star, hr_star_mem, hr_star_eq⟩ := intermediate_value_Ioo hR_gt.le hcont hmem
    dsimp only at hr_star_eq
    refine ⟨r_star, ⟨hr_star_mem.1, ?_, ?_, ?_⟩, ?_⟩
    · rw [hr_star_eq, sub_self, mul_zero]
    · intro r hr1 hr2
      have hlt : releaseFactor (channelBeta ℓ r) < releaseFactor (channelBeta ℓ r_star) :=
        hκ_strictMono (Set.mem_Ici.mpr hr1.le) (Set.mem_Ici.mpr hr_star_mem.1.le) hr2
      rw [hr_star_eq] at hlt
      exact mul_pos (div_pos hke2 (sq_pos_of_pos (lt_trans hr0_pos hr1))) (by linarith)
    · intro r hr
      have hlt : releaseFactor (channelBeta ℓ r_star) < releaseFactor (channelBeta ℓ r) :=
        hκ_strictMono (Set.mem_Ici.mpr hr_star_mem.1.le)
          (Set.mem_Ici.mpr (lt_trans hr_star_mem.1 hr).le) hr
      rw [hr_star_eq] at hlt
      exact mul_neg_of_pos_of_neg
        (div_pos hke2 (sq_pos_of_pos (lt_trans (lt_trans hr0_pos hr_star_mem.1) hr))) (by linarith)
    · intro r' ⟨hr'_gt, hr'_zero, _, _⟩
      have hfac_ne : k_e2 / r' ^ 2 ≠ 0 :=
        (div_pos hke2 (sq_pos_of_pos (lt_trans hr0_pos hr'_gt))).ne'
      have hκ_eq : releaseFactor (channelBeta ℓ r') = a₀ / a := by
        have := (mul_eq_zero.mp hr'_zero).resolve_left hfac_ne
        linarith
      exact hκ_strictMono.injOn (Set.mem_Ici.mpr hr'_gt.le) (Set.mem_Ici.mpr hr_star_mem.1.le)
        (hκ_eq.trans hr_star_eq.symm)

/-! ### 6. Angular modes, shell counts, and two-electron angular stability -/

/-- The four principal shell counts `2, 8, 18, 32`, angular-momentum squared eigenvalues
`l(l + 1) = 0, 2, 6, 12`, and per-degree seat counts `2(2l + 1) = 2, 6, 10, 14` on `l = 0,1,2,3`. -/
theorem shell_counts_and_angular_eigenvalues :
    (2 * 1 ^ 2 = 2 ∧ 2 * 2 ^ 2 = 8 ∧ 2 * 3 ^ 2 = 18 ∧ 2 * 4 ^ 2 = 32) ∧
    (0 * (0 + 1) = 0 ∧ 1 * (1 + 1) = 2 ∧ 2 * (2 + 1) = 6 ∧ 3 * (3 + 1) = 12) ∧
    (2 * (2 * 0 + 1) = 2 ∧ 2 * (2 * 1 + 1) = 6 ∧
      2 * (2 * 2 + 1) = 10 ∧ 2 * (2 * 3 + 1) = 14) := by
  norm_num

/-- Angular stability of two like charges (`k_pair > 0`) on a sphere of fixed radius `R`:
- In the outer positive-time well (`d > r_0^null`), `V_E'(d) < 0`, so `V_E` strictly decreases
  as chord `d` increases, making the antipode (`d = 2R`) the angular minimum.
- In the first negative-time reversed layer (`r_0^eq < d < r_0^null`), `V_E'(d) > 0`, so `V_E`
  strictly increases with `d`, making the antipode an angular maximum. -/
theorem two_electron_angular_stability {k_pair ℓ : ℝ} (hk : 0 < k_pair) (hℓ : 0 < ℓ) :
    StrictAntiOn (channelPotential k_pair ℓ) (Set.Ioi (channelNullRadius ℓ 0)) ∧
    StrictMonoOn (channelPotential k_pair ℓ)
      (Set.Ioo (channelEqRadius ℓ 0) (channelNullRadius ℓ 0)) := by
  have hr0_pos : 0 < channelNullRadius ℓ 0 := channelNullRadius_pos hℓ 0
  have hreq_pos : 0 < channelEqRadius ℓ 0 := by
    rw [channelEqRadius_zero]; exact div_pos hℓ (fieldPotential_pos (by positivity))
  constructor
  · have hcont : ContinuousOn (channelPotential k_pair ℓ) (Set.Ioi (channelNullRadius ℓ 0)) :=
      fun d hd => (hasDerivAt_channelPotential k_pair hℓ
        (lt_trans hr0_pos hd)).continuousAt.continuousWithinAt
    refine strictAntiOn_of_deriv_neg (convex_Ioi _) hcont ?_
    intro d hd
    rw [interior_Ioi] at hd
    have hd_pos : 0 < d := lt_trans hr0_pos hd
    rw [(hasDerivAt_channelPotential k_pair hℓ hd_pos).deriv]
    unfold channelForce
    have hκ : 0 < releaseFactor (channelBeta ℓ d) :=
      releaseFactor_pos_outer (channelBeta_pos_of_pos hℓ hd_pos) (channelBeta_lt_pi_div_two hℓ hd)
    have hF : 0 < releaseFactor (channelBeta ℓ d) * (k_pair / d ^ 2) :=
      mul_pos hκ (div_pos hk (sq_pos_of_pos hd_pos))
    linarith
  · have hcont : ContinuousOn (channelPotential k_pair ℓ)
        (Set.Ioo (channelEqRadius ℓ 0) (channelNullRadius ℓ 0)) :=
      fun d hd => (hasDerivAt_channelPotential k_pair hℓ
        (lt_trans hreq_pos hd.1)).continuousAt.continuousWithinAt
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) hcont ?_
    intro d hd
    rw [interior_Ioo] at hd
    have hd_pos : 0 < d := lt_trans hreq_pos hd.1
    rw [(hasDerivAt_channelPotential k_pair hℓ hd_pos).deriv]
    obtain ⟨hβ_gt, hβ_lt⟩ := channelBeta_in_firstReversed hℓ hd.1 hd.2
    have hF_neg := (channel_negative_time_reversal hd_pos hβ_gt hβ_lt).2.2 hk
    linarith

/-! ### 7. Pauli exclusion from dual-spinor orthogonality on `ℂ²` -/

/-- Spin-reversed partner `u_⊥ = (-u₁*, u₀*)` of a dual spinor `u = (u₀, u₁) ∈ ℂ²`. -/
def spinReversed (u : DualSpinor) : DualSpinor :=
  ![-star (u 1), star (u 0)]

/-- Exact Pauli orthogonality, Bloch reversal, exhaustion of `ℂ²` (no third mutually orthogonal
nonzero dual spinor), and non-singlet exclusion of any repeated ray `u ⊗ u` on `ℂ²`:
1. `⟨u, u_⊥⟩ = 0` and `‖u_⊥‖² = ‖u‖²`.
2. The spatial Bloch vector reverses identically: `m(u_⊥) = spaceReverse(m(u))`.
3. Any dual spinor `w ∈ ℂ²` orthogonal to both a nonzero `u` and `u_⊥` is identically `0`.
4. For any nonzero `u`, the repeated ray `u ⊗ u` is symmetric (`(u ⊗ u)ᵀ = u ⊗ u`), whereas the
   spin-0 singlet `u ⊗ u_⊥ - u_⊥ ⊗ u` is antisymmetric and nonzero, so `u ⊗ u` is never a
   scalar multiple of the singlet. -/
theorem pauli_dual_spinor_exclusion (u : DualSpinor) :
    spinorInner u (spinReversed u) = 0 ∧
    spinorNormSq (spinReversed u) = spinorNormSq u ∧
    lightConeFilter (spinReversed u) = spaceReverse (lightConeFilter u) ∧
    (u ≠ 0 → ∀ w : DualSpinor,
      spinorInner u w = 0 → spinorInner (spinReversed u) w = 0 → w = 0) ∧
    (u ≠ 0 →
      let rep : Matrix (Fin 2) (Fin 2) ℂ := fun i j => u i * u j
      let sing : Matrix (Fin 2) (Fin 2) ℂ :=
        fun i j => u i * spinReversed u j - spinReversed u i * u j
      repᵀ = rep ∧ singᵀ = -sing ∧ ∀ c : ℂ, rep ≠ c • sing) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [spinorInner, spinReversed]; ring
  · simp [spinorNormSq, spinReversed]; ring
  · ext k
    fin_cases k <;>
      simp [lightConeFilter, spaceReverse, spinReversed, Complex.normSq_apply] <;>
      ring
  · intro hu w hw1 hw2
    have hdet_ne : star (u 0) * u 0 + star (u 1) * u 1 ≠ 0 := by
      intro h
      have hre : Complex.normSq (u 0) + Complex.normSq (u 1) = 0 := by
        have := congrArg Complex.re h
        simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
          Complex.conj_im, Complex.zero_re] at this
        simp only [Complex.normSq_apply]
        linarith
      have h0 : Complex.normSq (u 0) = 0 := by
        linarith [Complex.normSq_nonneg (u 0), Complex.normSq_nonneg (u 1)]
      have h1 : Complex.normSq (u 1) = 0 := by
        linarith [Complex.normSq_nonneg (u 0), Complex.normSq_nonneg (u 1)]
      apply hu
      ext i
      fin_cases i
      · exact Complex.normSq_eq_zero.mp h0
      · exact Complex.normSq_eq_zero.mp h1
    simp only [spinorInner, spinReversed, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_neg, star_star] at hw1 hw2
    have hw0 : (star (u 0) * u 0 + star (u 1) * u 1) * w 0 = 0 := by
      linear_combination u 0 * hw1 - star (u 1) * hw2
    have hw1' : (star (u 0) * u 0 + star (u 1) * u 1) * w 1 = 0 := by
      linear_combination u 1 * hw1 + star (u 0) * hw2
    ext i
    fin_cases i
    · exact (mul_eq_zero.mp hw0).resolve_left hdet_ne
    · exact (mul_eq_zero.mp hw1').resolve_left hdet_ne
  · intro hu
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · ext i j; change u j * u i = u i * u j; ring
    · ext i j
      change u j * spinReversed u i - spinReversed u j * u i =
        -(u i * spinReversed u j - spinReversed u i * u j)
      ring
    · intro c heq
      have h00 : u 0 * u 0 = 0 := by
        have h := congrFun (congrFun heq 0) 0
        change u 0 * u 0 = c * (u 0 * spinReversed u 0 - spinReversed u 0 * u 0) at h
        linear_combination h
      have h11 : u 1 * u 1 = 0 := by
        have h := congrFun (congrFun heq 1) 1
        change u 1 * u 1 = c * (u 1 * spinReversed u 1 - spinReversed u 1 * u 1) at h
        linear_combination h
      apply hu
      ext i
      fin_cases i
      · exact mul_self_eq_zero.mp h00
      · exact mul_self_eq_zero.mp h11

end DoubleSpacetimeTheory
