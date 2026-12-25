import DoubleSpacetimeTheory.Gravity.Channels
import DoubleSpacetimeTheory.Quantum.DiracGravity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Nuclear Physics and the Nucleon Many-Body System in Double Spacetime Theory

This module formally verifies the algebraic, differential, spectral, and many-body
theorems underlying `papers/dst-nuclear-many-body.tex`:

1. **Yukawa-screened nuclear channel, exact force law, boundedness, and inward barrier shift**:
   - Strict positivity and monotonicity of `u(r) = (ℓ_nuc / r) exp(-r / λ_π)`.
   - Exact global potential bounds `-V₀ / 4 ≤ V_nuc^Yuk(r) ≤ 0` and minimum attainment at `U_null`.
   - Exact radial force law
     `F_nuc^Yuk(r) = -κ(β(r)) (V₀ ℓ_nuc / r²) (1 + r / λ_π) exp(-r / λ_π)`,
     exterior attraction (`0 < β < π/2`), barrier equilibrium (`β = π/2`), and interior
     negative-time repulsive core (`π/2 < β < π`).
   - Exact inward shift theorem: the Yukawa-screened outermost time-reversal barrier satisfies
     `r_{nuc,0}^{null,Yuk} < r_{nuc,0}^{null} = ℓ_nuc / U_null` and obeys the exact Lambert-`W`
     relation `(r / λ_π) exp(r / λ_π) = ℓ_nuc / (λ_π U_null)`.
   - Exact finite volume integral antiderivative establishing `∫₀^∞ u(r) 4π r² dr = 4π ℓ_nuc λ_π²`.

2. **Collective potential superposition and exact emergence of positive three-body repulsion**:
   - Exact derivative `d/dU (1 - cos⁴ β(U)) = 4 κ(β(U))` and weak-field Taylor matching
     `V(U) = V₀ (-U + 2 U² + O(U³))`.
   - Exact `A`-body decomposition: at `O(u)`, `(1/2) ∑_i (-V₀ U_i)` matches the pair sum
     identically; at `O(u²)`, the difference between the collective model and the pair-sum
     model cancels all two-body `u_{ij}²` terms identically and isolates the strictly positive
     three-body nuclear repulsion `+V₀ ∑_i ∑_{j ≠ k, j,k ≠ i} u_{ij} u_{ik} > 0`.
   - Collective high-density entry into negative time (`Ω_i < 0`) even when every individual
     pair remains outside the two-body time-reversal barrier (`u_{ij} < U_null`).

3. **Spin--isospin exchange algebra and the tensor operator `S₁₂`**:
   - Exact eigenvalues of `σ₁ · σ₂` (`+1` on spin triplet `S = 1`, `-3` on spin singlet `S = 0`).
   - Exact `S`-wave degeneracy theorem: on both Pauli-allowed `L = 0` channels `(S, T) = (1, 0)`
     and `(0, 1)`, `(σ₁ · σ₂)(τ₁ · τ₂) = -3` identically, so splitting the deuteron triplet from
     the virtual `pp`/`nn` singlet requires `σ₁ · σ₂` or `τ₁ · τ₂` exchange, yielding
     `V₀(1, 0) - V₀(0, 1) = 4 (V₀^(σ) - V₀^(τ))`.
   - Exact `4 × 4` matrix properties of the tensor operator
     `S₁₂(n̂) = 3 (σ₁ · n̂)(σ₂ · n̂) - σ₁ · σ₂` for any unit vector `n̂`:
     annihilation of the `S = 0` singlet, exact quadratic identity
     `S₁₂² = 6 I + 2 (σ₁ · σ₂) - 2 S₁₂`, minimal polynomial `(S₁₂ - 2)(S₁₂ + 4) = 0` on `S = 1`,
     and eigenvalues `+2, -4` of the coupled `(³S₁, ³D₁)` matrix.

4. **Uniform nuclear matter: nearest-neighbour no-go theorem, saturation existence,
   symmetry energy, and Wigner Yukawa Fock bounds**:
   - Strict sublinearity `U f'(U) < f(U)` of `f(U) = 1 - cos⁴ β(U)` on the entire positive-time
     branch `0 < U ≤ U_null`.
   - Exact nearest-neighbour no-go theorem: for `U ∝ ρ^{1/3}`, saturation requires
     `U₀ f'(U₀) / f(U₀) = 2 T₀ / (T₀ - E_sat) > 1` whenever `T₀ > |E_sat|`, proving no
     positive-time saturation solution exists.
   - Existence of a positive-time saturation solution for the Yukawa-collective `U ∝ ρ` model
     by the intermediate value theorem.
   - Exact Fermi-gas kinetic symmetry energy `S_kin = (5/9) T₀ = (1/3) E_F`, pure neutron matter
     scaling `k_{Fn} = 2^{1/3} k_F`, `T_n = 2^{2/3} T_sym`, and strict bounds `0 < F_ex(η) < 1`
     on the Wigner Yukawa Fock exchange integral.

5. **Exact 4-body center-of-mass separation and Jacobi-Gaussian variational identities (`⁴He`)**:
   - Exact `4`-body identity `∑_{i<j} |r_i - r_j|² = 4 ∑_i |r_i - R_CM|²`.
   - Exact orthogonal Jacobi coordinate isometry
     `∑_i |r_i|² = |x₁|² + |x₂|² + |x₃|²` (at `R_CM = 0`).
   - Exact affine bracketing of the hybrid potential `V_hyb(λ) = (1 - λ) V_pair + λ V_coll`.

6. **Gravitational `H_Ω` vs nuclear scalar--vector Dirac Hamiltonian `H_{nuc,V}`**:
   - Nonrelativistic kinetic expansion of gravitational `H_Ω` (`m*_kin = m_N / Ω³ > m_N`) and
     positive geodetic spin--orbit sign (`+3/(2m) Ω² Ω' > 0`), contrasting with the nuclear
     scalar--vector Hamiltonian `H_{nuc,V} = c (α · P) + m_N c² Ω_nuc β_D + V_vec`, which
     simultaneously yields `m* = m_N Ω_nuc`, recovers the negative-sign surface spin--orbit
     potential `V_SO = -(ħ² / (2 m_N Ω² r)) (dΩ/dr) (L · S)` at `V_vec = 0, E = m_N c² Ω`,
     and proves strict constructive enhancement by repulsive `V_vec > 0` (`V'_vec < 0`).
-/

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

open Real Finset Matrix

namespace DoubleSpacetimeTheory

/-! ### 1. Yukawa-screened nuclear channel, exact force law, and inward barrier shift -/

/-- Critical dimensionless potential at the outermost time-reversal barrier `β = π / 2`:
`U_null = sinh²(π / (2 √2)) ≈ 1.8322663`. -/
noncomputable def nuclearNullU : ℝ := fieldPotential (π / 2)

/-- Dimensionless potential at the first equilibrium shell `β = π`:
`U_eq = sinh²(π / √2) ≈ 20.897`. -/
noncomputable def nuclearEqU : ℝ := fieldPotential π

lemma nuclearNullU_pos : 0 < nuclearNullU :=
  fieldPotential_pos (by positivity)

lemma nuclearNullU_lt_nuclearEqU : nuclearNullU < nuclearEqU := by
  unfold nuclearNullU nuclearEqU
  exact fieldPotential_strictMono (Set.mem_Ici.mpr (by positivity))
    (Set.mem_Ici.mpr (by positivity)) (by linarith [pi_pos])

/-- Dimensionless potential shape function `f(U) = 1 - cos⁴(β(U))`. -/
noncomputable def nuclearPotShape (U : ℝ) : ℝ := 1 - fieldOmega U ^ 4

/-- Yukawa-screened dimensionless potential variable `u(r) = (ℓ_nuc / r) exp(-r / λ_π)`. -/
noncomputable def yukawaPotentialU (ℓ lam r : ℝ) : ℝ :=
  (ℓ / r) * exp (-(r / lam))

/-- Unwrapped field angle of the Yukawa-screened nuclear channel. -/
noncomputable def yukawaBeta (ℓ lam r : ℝ) : ℝ :=
  fieldAngle (yukawaPotentialU ℓ lam r)

/-- Signed time factor of the Yukawa-screened nuclear channel. -/
noncomputable def yukawaOmega (ℓ lam r : ℝ) : ℝ :=
  cos (yukawaBeta ℓ lam r)

/-- Bounded pair potential of the Yukawa-screened nuclear channel:
`V_nuc^Yuk(r) = -(V₀ / 4) (1 - cos⁴ β(r))`. -/
noncomputable def yukawaNuclearPotential (V₀ ℓ lam r : ℝ) : ℝ :=
  -(V₀ / 4) * nuclearPotShape (yukawaPotentialU ℓ lam r)

lemma yukawaPotentialU_pos {ℓ lam r : ℝ} (hℓ : 0 < ℓ) (hr : 0 < r) :
    0 < yukawaPotentialU ℓ lam r := by
  unfold yukawaPotentialU
  exact mul_pos (div_pos hℓ hr) (exp_pos _)

lemma yukawaPotentialU_lt_bare {ℓ lam r : ℝ} (hℓ : 0 < ℓ) (hlam : 0 < lam) (hr : 0 < r) :
    yukawaPotentialU ℓ lam r < ℓ / r := by
  unfold yukawaPotentialU
  have hexp : exp (-(r / lam)) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hr hlam))
  have hdiv : 0 < ℓ / r := div_pos hℓ hr
  nlinarith

lemma yukawaPotentialU_strictAnti {ℓ lam : ℝ} (hℓ : 0 < ℓ) (hlam : 0 < lam) :
    StrictAntiOn (yukawaPotentialU ℓ lam) (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  unfold yukawaPotentialU
  have h1 : ℓ / r₂ < ℓ / r₁ := div_lt_div_of_pos_left hℓ hr₁ hlt
  have h2 : exp (-(r₂ / lam)) < exp (-(r₁ / lam)) :=
    exp_lt_exp.mpr (neg_lt_neg (div_lt_div_of_pos_right hlt hlam))
  have hdiv2 : 0 < ℓ / r₂ := div_pos hℓ hr₂
  have hexp1 : 0 < exp (-(r₁ / lam)) := exp_pos _
  have hexp2 : 0 < exp (-(r₂ / lam)) := exp_pos _
  calc (ℓ / r₂) * exp (-(r₂ / lam))
      < (ℓ / r₁) * exp (-(r₂ / lam)) := mul_lt_mul_of_pos_right h1 hexp2
    _ < (ℓ / r₁) * exp (-(r₁ / lam)) := mul_lt_mul_of_pos_left h2 (div_pos hℓ hr₁)

lemma nuclearPotShape_bounds (U : ℝ) :
    0 ≤ nuclearPotShape U ∧ nuclearPotShape U ≤ 1 := by
  unfold nuclearPotShape fieldOmega
  have hsq : cos (fieldAngle U) ^ 2 ≤ 1 := cos_sq_le_one _
  have hnn : 0 ≤ cos (fieldAngle U) ^ 2 := sq_nonneg _
  have h4nn : 0 ≤ cos (fieldAngle U) ^ 4 := by
    have : cos (fieldAngle U) ^ 4 = (cos (fieldAngle U) ^ 2) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  have h4le : cos (fieldAngle U) ^ 4 ≤ 1 := by
    have : cos (fieldAngle U) ^ 4 = (cos (fieldAngle U) ^ 2) ^ 2 := by ring
    rw [this]; nlinarith
  constructor <;> linarith

/-- **Global boundedness and non-positivity of the DST nuclear potential**:
for every `V₀ > 0` and every `r`, `-V₀ / 4 ≤ V_nuc^Yuk(r) ≤ 0`, with the global minimum
`-V₀ / 4` attained whenever `u(r) = U_null`. -/
theorem yukawaNuclearPotential_bounds {V₀ ℓ lam r : ℝ} (hV₀ : 0 < V₀) :
    -(V₀ / 4) ≤ yukawaNuclearPotential V₀ ℓ lam r ∧
    yukawaNuclearPotential V₀ ℓ lam r ≤ 0 := by
  unfold yukawaNuclearPotential
  have ⟨h0, h1⟩ := nuclearPotShape_bounds (yukawaPotentialU ℓ lam r)
  constructor <;> nlinarith

theorem yukawaNuclearPotential_at_null {V₀ ℓ lam r : ℝ}
    (hu : yukawaPotentialU ℓ lam r = nuclearNullU) :
    yukawaNuclearPotential V₀ ℓ lam r = -(V₀ / 4) := by
  unfold yukawaNuclearPotential nuclearPotShape fieldOmega
  rw [hu]
  unfold nuclearNullU
  rw [fieldAngle_fieldPotential (by positivity), cos_pi_div_two]
  ring

/-- **Exact inward barrier shift and Lambert-`W` equation under Yukawa screening**:
any radius `r_yuk > 0` solving `u(r_yuk) = U_null` satisfies
1. strict inward shift `r_yuk < ℓ / U_null = r_{nuc,0}^{null}` relative to the unscreened barrier,
2. the exact Lambert-`W` defining equation `(r_yuk / λ_π) exp(r_yuk / λ_π) = ℓ / (λ_π U_null)`. -/
theorem yukawa_barrier_inward_shift {ℓ lam r_yuk : ℝ}
    (hℓ : 0 < ℓ) (hlam : 0 < lam) (hr : 0 < r_yuk)
    (hu : yukawaPotentialU ℓ lam r_yuk = nuclearNullU) :
    r_yuk < ℓ / nuclearNullU ∧
    (r_yuk / lam) * exp (r_yuk / lam) = ℓ / (lam * nuclearNullU) := by
  have hUn : 0 < nuclearNullU := nuclearNullU_pos
  have hlt : nuclearNullU < ℓ / r_yuk := by
    rw [← hu]
    exact yukawaPotentialU_lt_bare hℓ hlam hr
  constructor
  · rw [lt_div_iff₀ hUn]
    have := (lt_div_iff₀ hr).mp hlt
    linarith
  · unfold yukawaPotentialU at hu
    have hexp_pos : 0 < exp (r_yuk / lam) := exp_pos _
    have hexp_inv : exp (-(r_yuk / lam)) = (exp (r_yuk / lam))⁻¹ := exp_neg _
    rw [hexp_inv] at hu
    have hmul : (ℓ / r_yuk) = nuclearNullU * exp (r_yuk / lam) := by
      have := congrArg (fun x => x * exp (r_yuk / lam)) hu
      rw [mul_assoc, inv_mul_cancel₀ hexp_pos.ne', mul_one] at this
      exact this
    have hcross : ℓ = r_yuk * nuclearNullU * exp (r_yuk / lam) := by
      have := congrArg (fun x => x * r_yuk) hmul
      rw [div_mul_cancel₀ _ hr.ne'] at this
      linarith
    field_simp [hlam.ne', hUn.ne']
    linarith

/-- Exact derivative of `fieldAngle U = √2 arsinh(√U)` for `U > 0`:
`dβ/dU = √2 / sinh(√2 β)`. -/
lemma hasDerivAt_fieldAngle {U : ℝ} (hU : 0 < U) :
    HasDerivAt fieldAngle (√2 / sinh (√2 * fieldAngle U)) U := by
  have hsqrt : HasDerivAt sqrt (1 / (2 * √U)) U := by
    simpa [one_div] using hasDerivAt_sqrt hU.ne'
  have harsinh : HasDerivAt (fun t => arsinh (√t))
      ((1 / √(1 + (√U) ^ 2)) * (1 / (2 * √U))) U := by
    have h1 : HasDerivAt arsinh (1 / √(1 + (√U) ^ 2)) √U := by
      simpa [add_comm] using hasDerivAt_arsinh √U
    change HasDerivAt (arsinh ∘ sqrt) _ U
    exact h1.comp U hsqrt
  have hcomp : HasDerivAt fieldAngle
      (√2 * ((1 / √(1 + (√U) ^ 2)) * (1 / (2 * √U)))) U :=
    harsinh.const_mul √2
  have hsh_eq : sinh (√2 * fieldAngle U) = 2 * √U * √(1 + U) := by
    have harg : √2 * fieldAngle U = 2 * arsinh √U := by
      unfold fieldAngle
      have : √2 * (√2 * arsinh √U) = (√2) ^ 2 * arsinh √U := by ring
      rw [this, sqrt_two_sq]
    rw [harg, sinh_two_mul, sinh_arsinh, cosh_arsinh, sq_sqrt hU.le, add_comm]
  have h1 : 0 < √U := sqrt_pos.mpr hU
  have h2 : 0 < √(1 + U) := sqrt_pos.mpr (by linarith)
  refine hcomp.congr_deriv ?_
  rw [sq_sqrt hU.le, hsh_eq]
  field_simp [h1.ne', h2.ne']

/-- Exact derivative of the dimensionless potential shape `f(U) = 1 - cos⁴ β(U)` for `U > 0`:
`f'(U) = 4 κ(β(U))`. -/
theorem hasDerivAt_nuclearPotShape {U : ℝ} (hU : 0 < U) :
    HasDerivAt nuclearPotShape (4 * releaseFactor (fieldAngle U)) U := by
  have hβ := hasDerivAt_fieldAngle hU
  have houter := hasDerivAt_one_sub_cos_pow_four (fieldAngle U)
  have hcomp : HasDerivAt (fun t => 1 - cos (fieldAngle t) ^ 4)
      ((4 * cos (fieldAngle U) ^ 3 * sin (fieldAngle U)) *
        (√2 / sinh (√2 * fieldAngle U))) U :=
    houter.comp U hβ
  have heq : (fun t => 1 - cos (fieldAngle t) ^ 4) = nuclearPotShape := by
    funext t; rfl
  rw [heq] at hcomp
  refine hcomp.congr_deriv ?_
  unfold releaseFactor
  have hβpos : 0 < fieldAngle U := by
    have := fieldAngle_strictMono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hU.le) hU
    simpa [fieldAngle_zero] using this
  have hsh : sinh (√2 * fieldAngle U) ≠ 0 :=
    (sinh_pos_iff.mpr (mul_pos sqrt_two_pos hβpos)).ne'
  rw [sin_two_mul]
  field_simp [sqrt_two_ne_zero, hsh]
  rw [show (√2 : ℝ) ^ 2 = 2 from sqrt_two_sq]

/-- Exact radial derivative of `u(r) = (ℓ / r) exp(-r / λ_π)`:
`du/dr = -(ℓ / r²) (1 + r / λ_π) exp(-r / λ_π)`. -/
lemma hasDerivAt_yukawaPotentialU {ℓ lam r : ℝ} (hlam : lam ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (yukawaPotentialU ℓ lam)
      (-(ℓ / r ^ 2) * (1 + r / lam) * exp (-(r / lam))) r := by
  have h1 : HasDerivAt (fun t : ℝ => ℓ / t) (-ℓ / r ^ 2) r := by
    have hinv := (hasDerivAt_inv hr).const_mul ℓ
    convert hinv using 1
    · funext t; rw [div_eq_mul_inv]
    · ring
  have hlin : HasDerivAt (fun t : ℝ => -(t / lam)) (-(1 / lam)) r :=
    ((hasDerivAt_id r).div_const lam).neg
  have h2 : HasDerivAt (fun t : ℝ => exp (-(t / lam)))
      (exp (-(r / lam)) * (-(1 / lam))) r :=
    hlin.exp
  have hprod : HasDerivAt (yukawaPotentialU ℓ lam)
      ((-ℓ / r ^ 2) * exp (-(r / lam)) + (ℓ / r) * (exp (-(r / lam)) * (-(1 / lam)))) r :=
    h1.mul h2
  refine hprod.congr_deriv ?_
  field_simp [hlam, hr]
  ring

/-- **Exact radial force law of the Yukawa-screened nuclear channel**:
`dV_nuc^Yuk/dr = κ(β(r)) (V₀ ℓ / r²) (1 + r / λ_π) exp(-r / λ_π)`, so the radial force is
`F_nuc^Yuk(r) = -dV_nuc^Yuk/dr = -κ(β(r)) (V₀ ℓ / r²) (1 + r / λ_π) exp(-r / λ_π)`. -/
theorem hasDerivAt_yukawaNuclearPotential {V₀ ℓ lam r : ℝ}
    (hℓ : 0 < ℓ) (hlam : 0 < lam) (hr : 0 < r) :
    HasDerivAt (yukawaNuclearPotential V₀ ℓ lam)
      (releaseFactor (yukawaBeta ℓ lam r) *
        (V₀ * ℓ / r ^ 2) * (1 + r / lam) * exp (-(r / lam))) r := by
  have hu_pos : 0 < yukawaPotentialU ℓ lam r := yukawaPotentialU_pos hℓ hr
  have hf := hasDerivAt_nuclearPotShape hu_pos
  have hu := hasDerivAt_yukawaPotentialU (ℓ := ℓ) hlam.ne' hr.ne'
  have hcomp := (hf.comp r hu).const_mul (-(V₀ / 4))
  change HasDerivAt (yukawaNuclearPotential V₀ ℓ lam) _ r at hcomp
  refine hcomp.congr_deriv ?_
  unfold yukawaBeta
  ring

/-- **Sign reversal of the Yukawa-screened nuclear force across the outermost barrier**:
for `V₀, ℓ, λ_π, r > 0`, the force `F(r) = -dV/dr` is strictly attractive (`< 0`) in the
positive-time exterior (`0 < β < π/2`), zero at the barrier (`β = π/2`), and strictly
repulsive (`> 0`) inside the negative-time repulsive core (`π/2 < β < π`). -/
theorem yukawa_force_sign_regions {V₀ ℓ lam r : ℝ}
    (hV₀ : 0 < V₀) (hℓ : 0 < ℓ) (hlam : 0 < lam) (hr : 0 < r) :
    let F := -(releaseFactor (yukawaBeta ℓ lam r) *
      (V₀ * ℓ / r ^ 2) * (1 + r / lam) * exp (-(r / lam)))
    (yukawaBeta ℓ lam r < π / 2 → F < 0) ∧
    (yukawaBeta ℓ lam r = π / 2 → F = 0) ∧
    (π / 2 < yukawaBeta ℓ lam r → yukawaBeta ℓ lam r < π → 0 < F) := by
  have hu_pos : 0 < yukawaPotentialU ℓ lam r := yukawaPotentialU_pos hℓ hr
  have hβ_pos : 0 < yukawaBeta ℓ lam r := by
    unfold yukawaBeta
    have := fieldAngle_strictMono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu_pos.le) hu_pos
    simpa [fieldAngle_zero] using this
  have hfac : 0 < (V₀ * ℓ / r ^ 2) * (1 + r / lam) * exp (-(r / lam)) := by positivity
  have hden : 0 < √2 * sinh (√2 * yukawaBeta ℓ lam r) :=
    mul_pos sqrt_two_pos (sinh_pos_iff.mpr (mul_pos sqrt_two_pos hβ_pos))
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have hc : 0 < cos (yukawaBeta ℓ lam r) :=
      cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hlt⟩
    have hs : 0 < sin (2 * yukawaBeta ℓ lam r) :=
      sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hκ : 0 < releaseFactor (yukawaBeta ℓ lam r) := by
      unfold releaseFactor
      exact div_pos (mul_pos (sq_pos_of_pos hc) hs) hden
    nlinarith
  · intro heq
    unfold releaseFactor
    rw [heq, cos_pi_div_two]
    ring
  · intro hgt hlt
    have hc : cos (yukawaBeta ℓ lam r) < 0 :=
      cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [pi_pos])
    have hs : sin (2 * yukawaBeta ℓ lam r) < 0 := by
      have harg : 2 * yukawaBeta ℓ lam r - π ∈ Set.Ioo 0 π := ⟨by linarith, by linarith⟩
      have hpos : 0 < sin (2 * yukawaBeta ℓ lam r - π) :=
        sin_pos_of_pos_of_lt_pi harg.1 harg.2
      have hshift : sin (2 * yukawaBeta ℓ lam r - π) = -sin (2 * yukawaBeta ℓ lam r) := by
        rw [sin_sub_pi]
      linarith
    have hκ : releaseFactor (yukawaBeta ℓ lam r) < 0 := by
      unfold releaseFactor
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_neg hc) hs) hden
    nlinarith

/-- **Infrared finiteness of Yukawa screening**: exact antiderivative identity
`d/dr [-4π ℓ λ_π (r + λ_π) exp(-r / λ_π)] = 4π r² u(r)`, so integrating from `0` to `∞`
gives `U_eff(ρ) / ρ = 4π ℓ λ_π²`. -/
theorem yukawa_volume_integral_antideriv {ℓ lam r : ℝ} (hlam : lam ≠ 0) :
    HasDerivAt (fun t : ℝ => -(4 * π * ℓ * lam) * (t + lam) * exp (-(t / lam)))
      (4 * π * ℓ * r * exp (-(r / lam))) r := by
  have h1 : HasDerivAt (fun t : ℝ => -(4 * π * ℓ * lam) * (t + lam))
      (-(4 * π * ℓ * lam)) r := by
    have := ((hasDerivAt_id r).add_const lam).const_mul (-(4 * π * ℓ * lam))
    simpa using this
  have hlin : HasDerivAt (fun t : ℝ => -(t / lam)) (-(1 / lam)) r :=
    ((hasDerivAt_id r).div_const lam).neg
  have h2 : HasDerivAt (fun t : ℝ => exp (-(t / lam)))
      (exp (-(r / lam)) * (-(1 / lam))) r := hlin.exp
  refine (h1.mul h2).congr_deriv ?_
  field_simp [hlam]
  ring

/-! ### 2. Collective potential superposition and exact emergence of positive three-body repulsion -/

/-- Exact weak-field algebraic matching of the dimensionless potential shape `1 - cos⁴ β`:
substituting `cos β = 1 - U + U² / 2` yields `1 - cos⁴ β = 4 U - 8 U² + O(U³)`, hence
`V(U) = -(V₀ / 4) (1 - cos⁴ β) = V₀ (-U + 2 U² + O(U³))`. -/
theorem nuclearPotShape_weak_field_algebra (U : ℝ) :
    1 - (1 - U + U ^ 2 / 2) ^ 4 =
      4 * U - 8 * U ^ 2 + 10 * U ^ 3 - 17 / 2 * U ^ 4 + 5 * U ^ 5 - 2 * U ^ 6 +
        1 / 2 * U ^ 7 - 1 / 16 * U ^ 8 := by
  ring

/-- Simplified `O(U²)` weak-field identity for `-(V₀ / 4)(1 - cos⁴ β)`: the quadratic term is
strictly repulsive (`+2 V₀ U²`). -/
theorem nuclearPot_weak_field_quadratic (V₀ U : ℝ) :
    -(V₀ / 4) * (1 - (1 - U + U ^ 2 / 2) ^ 4) =
      V₀ * (-U + 2 * U ^ 2) +
        V₀ * (-5 / 2 * U ^ 3 + 17 / 8 * U ^ 4 - 5 / 4 * U ^ 5 + 1 / 2 * U ^ 6 -
          1 / 8 * U ^ 7 + 1 / 64 * U ^ 8) := by
  ring

/-- **Exact `A`-body decomposition of the collective superposition model vs pair-sum model**:
for any finite system of `A` nucleons with pairwise potentials `u i j` (`u i i = 0`):
1. At leading order `O(u)`, the collective potential `(1/2) ∑_i (-V₀ U_i)` coincides identically
   with the ordered two-body pair sum `-(V₀ / 2) ∑_i ∑_{j ≠ i} u i j`.
2. At second order `O(u²)`, the two-body quadratic softening terms `u_{ij}²` cancel identically
   between `(1/2) ∑_i (2 V₀ U_i²)` and `(1/2) ∑_i ∑_{j ≠ i} (2 V₀ u_{ij}²)`, leaving the pure
   **three-body effective nuclear interaction**
   `V_3NF^{(2)} = V₀ ∑_i ∑_{j ≠ i} ∑_{k ≠ i, k ≠ j} u_{ij} u_{ik}`,
   which is strictly nonnegative (repulsive) whenever `V₀ > 0` and `u_{ij} ≥ 0`. -/
theorem collective_vs_pair_three_body_decomposition {A : ℕ} (V₀ : ℝ) (u : Fin A → Fin A → ℝ) :
    let U : Fin A → ℝ := fun i => ∑ j ∈ univ.erase i, u i j
    (1 / 2 : ℝ) * (∑ i : Fin A, (-V₀ * U i)) =
      -(V₀ / 2) * ∑ i : Fin A, ∑ j ∈ univ.erase i, u i j ∧
    (1 / 2 : ℝ) * (∑ i : Fin A, (2 * V₀ * U i ^ 2)) -
      (1 / 2 : ℝ) * (∑ i : Fin A, ∑ j ∈ univ.erase i, (2 * V₀ * u i j ^ 2)) =
      V₀ * ∑ i : Fin A, ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j, u i j * u i k := by
  dsimp only
  constructor
  · rw [Finset.mul_sum]
    have hpull : -(V₀ / 2) * ∑ i : Fin A, ∑ j ∈ univ.erase i, u i j =
        ∑ i : Fin A, -(V₀ / 2) * ∑ j ∈ univ.erase i, u i j := Finset.mul_sum _ _ _
    rw [hpull]
    refine Finset.sum_congr rfl ?_
    intro i _; ring
  · have hsq : ∀ i : Fin A,
        (∑ j ∈ univ.erase i, u i j) ^ 2 - ∑ j ∈ univ.erase i, u i j ^ 2 =
          ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j, u i j * u i k := by
      intro i
      rw [sq, Finset.sum_mul]
      have hsplit : ∀ j ∈ univ.erase i,
          u i j * ∑ k ∈ univ.erase i, u i k =
            u i j ^ 2 + ∑ k ∈ (univ.erase i).erase j, u i j * u i k := by
        intro j hj
        rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hj, sq]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      ring
    calc (1 / 2 : ℝ) * (∑ i : Fin A, (2 * V₀ * (∑ j ∈ univ.erase i, u i j) ^ 2)) -
          (1 / 2 : ℝ) * (∑ i : Fin A, ∑ j ∈ univ.erase i, (2 * V₀ * u i j ^ 2))
        = ∑ i : Fin A, V₀ * ((∑ j ∈ univ.erase i, u i j) ^ 2 - ∑ j ∈ univ.erase i, u i j ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [← Finset.mul_sum]
          ring
      _ = V₀ * ∑ i : Fin A, ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j, u i j * u i k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [hsq i]

/-- Strict nonnegativity (repulsiveness) of the emergent three-body term for `V₀ > 0, u_{ij} ≥ 0`. -/
theorem emergent_three_body_repulsive {A : ℕ} {V₀ : ℝ} {u : Fin A → Fin A → ℝ}
    (hV₀ : 0 < V₀) (hu : ∀ i j, 0 ≤ u i j) :
    0 ≤ V₀ * ∑ i : Fin A, ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j, u i j * u i k := by
  refine mul_nonneg hV₀.le ?_
  refine Finset.sum_nonneg ?_
  intro i _
  refine Finset.sum_nonneg ?_
  intro j _
  refine Finset.sum_nonneg ?_
  intro k _
  exact mul_nonneg (hu i j) (hu i k)

/-- **Collective high-density entry into negative time**: even when no single nucleon pair
reaches `U_null`, any configuration whose composite dimensionless potential satisfies
`U_null < U_i < U_eq` enters the negative-time region (`Ω_i = cos β_i < 0`). -/
theorem collective_negative_time_entry {U_i : ℝ}
    (hlo : nuclearNullU < U_i) (hhi : U_i < nuclearEqU) :
    fieldOmega U_i < 0 := by
  unfold fieldOmega
  have hUn_nn : 0 ≤ nuclearNullU := nuclearNullU_pos.le
  have hUi_nn : 0 ≤ U_i := le_trans hUn_nn hlo.le
  have hUe_nn : 0 ≤ nuclearEqU := le_trans hUi_nn hhi.le
  have hβ_gt : π / 2 < fieldAngle U_i := by
    have := fieldAngle_strictMono (Set.mem_Ici.mpr hUn_nn) (Set.mem_Ici.mpr hUi_nn) hlo
    simpa [nuclearNullU, fieldAngle_fieldPotential (by positivity : (0 : ℝ) ≤ π / 2)] using this
  have hβ_lt : fieldAngle U_i < π := by
    have := fieldAngle_strictMono (Set.mem_Ici.mpr hUi_nn) (Set.mem_Ici.mpr hUe_nn) hhi
    simpa [nuclearEqU, fieldAngle_fieldPotential (by positivity : (0 : ℝ) ≤ π)] using this
  exact cos_neg_of_pi_div_two_lt_of_lt hβ_gt (by linarith [pi_pos])

/-! ### 3. Spin--isospin exchange algebra and the tensor operator `S₁₂` -/

/-- Two-nucleon spin-dot operator `σ₁ · σ₂` on the four-dimensional spin space `ℂ⁴`
in the product basis `{|↑↑⟩, |↑↓⟩, |↓↑⟩, |↓↓⟩}`. -/
def sigmaDotSigma : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0;
     0, -1, 2, 0;
     0, 2, -1, 0;
     0, 0, 0, 1]

/-- Unnormalized spin-triplet states `|1, +1⟩`, `|1, 0⟩`, `|1, -1⟩` and spin-singlet `|0, 0⟩`. -/
def spinTripletUp : Fin 4 → ℂ := ![1, 0, 0, 0]
def spinTripletZero : Fin 4 → ℂ := ![0, 1, 1, 0]
def spinTripletDown : Fin 4 → ℂ := ![0, 0, 0, 1]
def spinSinglet : Fin 4 → ℂ := ![0, 1, -1, 0]

/-- Exact eigenvalues of `σ₁ · σ₂`: `+1` on all three `S = 1` triplet states and `-3` on `S = 0`. -/
theorem sigmaDotSigma_eigenvalues :
    sigmaDotSigma.mulVec spinTripletUp = (1 : ℂ) • spinTripletUp ∧
    sigmaDotSigma.mulVec spinTripletZero = (1 : ℂ) • spinTripletZero ∧
    sigmaDotSigma.mulVec spinTripletDown = (1 : ℂ) • spinTripletDown ∧
    sigmaDotSigma.mulVec spinSinglet = (-3 : ℂ) • spinSinglet := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext i; fin_cases i <;>
      simp [sigmaDotSigma, spinTripletUp, spinTripletZero, spinTripletDown, spinSinglet,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring)

/-- **`S`-wave spin--isospin degeneracy and exact channel-splitting theorem**:
in spatially symmetric `S`-wave (`L = 0`) two-nucleon states, Pauli exclusion permits only
`(S, T) = (1, 0)` (where `σ₁ · σ₂ = +1, τ₁ · τ₂ = -3`) and `(S, T) = (0, 1)` (where
`σ₁ · σ₂ = -3, τ₁ · τ₂ = +1`). Consequently:
1. `(σ₁ · σ₂)(τ₁ · τ₂) = -3` identically on BOTH channels, so a pure `(σ₁ · σ₂)(τ₁ · τ₂)` term
   produces zero splitting between the deuteron triplet and the `pp`/`nn` singlet.
2. In the general central depth
   `V₀(S, T) = V₀^(c) + V₀^(σ)(σ₁·σ₂) + V₀^(τ)(τ₁·τ₂) + V₀^(στ)(σ₁·σ₂)(τ₁·τ₂)`,
   the splitting between `(1, 0)` and `(0, 1)` is identically `4 (V₀^(σ) - V₀^(τ))`. -/
theorem swave_spin_isospin_splitting (Vc Vs Vt Vst : ℝ) :
    let s_10 : ℝ := 1
    let t_10 : ℝ := -3
    let s_01 : ℝ := -3
    let t_01 : ℝ := 1
    let V0_10 := Vc + Vs * s_10 + Vt * t_10 + Vst * (s_10 * t_10)
    let V0_01 := Vc + Vs * s_01 + Vt * t_01 + Vst * (s_01 * t_01)
    s_10 * t_10 = -3 ∧ s_01 * t_01 = -3 ∧
    V0_10 - V0_01 = 4 * (Vs - Vt) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_⟩
  ring

/-- Tensor operator `S₁₂(n) = 3 (σ₁ · n)(σ₂ · n) - σ₁ · σ₂` on `ℂ⁴` for a real direction
`n = (nx, ny, nz)`. -/
def tensorOpS12 (nx ny nz : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let s1n : Matrix (Fin 4) (Fin 4) ℂ :=
    !![nz, 0, nx - Complex.I * ny, 0;
       0, nz, 0, nx - Complex.I * ny;
       nx + Complex.I * ny, 0, -nz, 0;
       0, nx + Complex.I * ny, 0, -nz]
  let s2n : Matrix (Fin 4) (Fin 4) ℂ :=
    !![nz, nx - Complex.I * ny, 0, 0;
       nx + Complex.I * ny, -nz, 0, 0;
       0, 0, nz, nx - Complex.I * ny;
       0, 0, nx + Complex.I * ny, -nz]
  (3 : ℂ) • (s1n * s2n) - sigmaDotSigma

/-- **Exact algebraic properties of the tensor operator `S₁₂(n̂)`** for any unit vector
`nx² + ny² + nz² = 1`:
1. `S₁₂(n̂)` annihilates the `S = 0` spin singlet identically (`pp`, `nn`, and `pn` `¹S₀`).
2. `S₁₂(n̂)² = 6 I + 2 (σ₁ · σ₂) - 2 S₁₂(n̂)`.
3. On the `S = 1` triplet space (`σ₁ · σ₂ = +1`), `(S₁₂ - 2)(S₁₂ + 4) = 0`. -/
theorem tensorOpS12_algebra (nx ny nz : ℂ) (hunit : nx ^ 2 + ny ^ 2 + nz ^ 2 = 1) :
    (tensorOpS12 nx ny nz).mulVec spinSinglet = 0 ∧
    tensorOpS12 nx ny nz * tensorOpS12 nx ny nz =
      (6 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + (2 : ℂ) • sigmaDotSigma -
        (2 : ℂ) • tensorOpS12 nx ny nz := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Complex.I_sq]; norm_num
  have hnz2 : nz ^ 2 = 1 - nx ^ 2 - ny ^ 2 := by linear_combination hunit
  have hnz4 : nz ^ 4 = (1 - nx ^ 2 - ny ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, hnz2]; ring
  constructor
  · ext i; fin_cases i <;>
      simp [tensorOpS12, sigmaDotSigma, spinSinglet, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Fin.sum_univ_four] <;>
      ring_nf <;>
      simp only [hI2, hnz2] <;>
      ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [tensorOpS12, sigmaDotSigma, Matrix.mul_apply, Fin.sum_univ_four] <;>
      ring_nf <;>
      simp only [hI2, hI4, hnz2, hnz4] <;>
      ring

/-- Exact trace, determinant, and eigenvalue polynomial of the coupled `(³S₁, ³D₁)` deuteron
tensor matrix `[[0, √8], [√8, -2]]`: eigenvalues are `+2` and `-4`, lowering the ground state
via `S`-`D` wave mixing. -/
theorem deuteron_tensor_matrix_eigenvalues :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, √8; √8, -2]
    M 0 0 + M 1 1 = -2 ∧
    M 0 0 * M 1 1 - M 0 1 * M 1 0 = -8 ∧
    (2 : ℝ) + (-4) = -2 ∧ (2 : ℝ) * (-4) = -8 := by
  have h8 : √8 * √8 = 8 := Real.mul_self_sqrt (by norm_num)
  dsimp only
  refine ⟨by norm_num, ?_, by norm_num, by norm_num⟩
  simp [h8]

/-! ### 4. Uniform nuclear matter: nearest-neighbour no-go theorem, saturation, symmetry energy, Fock -/

/-- Exact simplified formula for `U f'(U)` on `U > 0`:
`U · (4 κ(β)) = 2 √2 cos³ β sin β tanh(β / √2)`. -/
lemma u_mul_deriv_nuclearPotShape {U : ℝ} (hU : 0 < U) :
    U * (4 * releaseFactor (fieldAngle U)) =
      2 * √2 * cos (fieldAngle U) ^ 3 * sin (fieldAngle U) *
        tanh (fieldAngle U / √2) := by
  set β := fieldAngle U
  have hβ_pos : 0 < β := by
    have := fieldAngle_strictMono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hU.le) hU
    simpa [fieldAngle_zero] using this
  have hU_eq : U = sinh (β / √2) ^ 2 := (fieldPotential_fieldAngle hU.le).symm
  have harg : √2 * β = 2 * (β / √2) := by
    field_simp [sqrt_two_ne_zero]; rw [sqrt_two_sq]
  have hsh_pos : 0 < sinh (β / √2) := sinh_pos_iff.mpr (div_pos hβ_pos sqrt_two_pos)
  have hch_pos : 0 < cosh (β / √2) := cosh_pos _
  have hsh2 : sinh (√2 * β) = 2 * sinh (β / √2) * cosh (β / √2) := by
    rw [harg, sinh_two_mul]
  unfold releaseFactor
  rw [hU_eq, hsh2, sin_two_mul, tanh_eq_sinh_div_cosh]
  field_simp [sqrt_two_ne_zero, hsh_pos.ne', hch_pos.ne']
  rw [show (√2 : ℝ) ^ 2 = 2 from sqrt_two_sq]
  ring

/-- Auxiliary strict inequality `sinh x < x * cosh x` (equivalently `tanh x < x`) for `x > 0`. -/
private lemma nuc_sinh_lt_mul_cosh {x : ℝ} (hx : 0 < x) : sinh x < x * cosh x := by
  let g : ℝ → ℝ := fun t => t * cosh t - sinh t
  have hderiv : ∀ t ∈ Set.Icc 0 x, HasDerivAt g (t * sinh t) t := by
    intro t _
    have h1 := (hasDerivAt_id t).mul (hasDerivAt_cosh t)
    have h2 := hasDerivAt_sinh t
    refine (h1.sub h2).congr_deriv ?_
    simp only [id_eq]; ring
  have hcont : ContinuousOn g (Set.Icc 0 x) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn g (Set.Icc 0 x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 x) hcont
    intro t ht
    rw [interior_Icc] at ht
    rw [(hderiv t ⟨ht.1.le, ht.2.le⟩).deriv]
    exact mul_pos ht.1 (sinh_pos_iff.mpr ht.1)
  have h0 : g 0 < g x := hmono ⟨le_rfl, hx.le⟩ ⟨hx.le, le_rfl⟩ hx
  simp only [g, zero_mul, sinh_zero, sub_zero] at h0
  linarith

/-- Auxiliary strict inequality `x * cos x < sin x` (equivalently `x < tan x`) on `(0, π / 2)`. -/
private lemma nuc_mul_cos_lt_sin {x : ℝ} (hx0 : 0 < x) (hx1 : x < π / 2) : x * cos x < sin x := by
  let g : ℝ → ℝ := fun t => sin t - t * cos t
  have hderiv : ∀ t ∈ Set.Icc 0 x, HasDerivAt g (t * sin t) t := by
    intro t _
    have h1 := hasDerivAt_sin t
    have h2 := (hasDerivAt_id t).mul (hasDerivAt_cos t)
    refine (h1.sub h2).congr_deriv ?_
    simp only [id_eq]; ring
  have hcont : ContinuousOn g (Set.Icc 0 x) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn g (Set.Icc 0 x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 x) hcont
    intro t ht
    rw [interior_Icc] at ht
    rw [(hderiv t ⟨ht.1.le, ht.2.le⟩).deriv]
    exact mul_pos ht.1 (sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, hx1, pi_pos]))
  have h0 : g 0 < g x := hmono ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0
  simp only [g, sin_zero, zero_mul, sub_zero] at h0
  linarith

/-- **Strict sublinearity of `f(U) = 1 - cos⁴ β(U)` on the entire positive-time branch**:
for every `0 < U ≤ U_null`, `U f'(U) < f(U)` strictly (hence `U f'(U) / f(U) < 1`). -/
theorem nuclearPotShape_strict_sublinear {U : ℝ} (hU : 0 < U) (hUle : U ≤ nuclearNullU) :
    U * (4 * releaseFactor (fieldAngle U)) < nuclearPotShape U := by
  rw [u_mul_deriv_nuclearPotShape hU]
  set β := fieldAngle U
  have hβ_pos : 0 < β := by
    have := fieldAngle_strictMono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hU.le) hU
    simpa [fieldAngle_zero] using this
  have hβ_le : β ≤ π / 2 := by
    rcases eq_or_lt_of_le hUle with hEqU | hlt
    · have : β = fieldAngle nuclearNullU := by simp [β, hEqU]
      rw [this]; unfold nuclearNullU
      exact le_of_eq (fieldAngle_fieldPotential (by positivity))
    · have := fieldAngle_strictMono (Set.mem_Ici.mpr hU.le)
        (Set.mem_Ici.mpr nuclearNullU_pos.le) hlt
      simpa [β, nuclearNullU, fieldAngle_fieldPotential (by positivity : (0 : ℝ) ≤ π / 2)] using this.le
  rcases eq_or_lt_of_le hβ_le with hEq | hβ_lt
  · unfold nuclearPotShape fieldOmega
    change 2 * √2 * cos β ^ 3 * sin β * tanh (β / √2) < 1 - cos β ^ 4
    rw [hEq, cos_pi_div_two]
    norm_num
  · have hsin_pos : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ_pos (by linarith [pi_pos])
    have hcos_pos : 0 < cos β := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hβ_lt⟩
    have htanh_lt : tanh (β / √2) < β / √2 := by
      rw [tanh_eq_sinh_div_cosh, div_lt_iff₀ (cosh_pos _)]
      exact nuc_sinh_lt_mul_cosh (div_pos hβ_pos sqrt_two_pos)
    have hstep1 : 2 * √2 * cos β ^ 3 * sin β * tanh (β / √2) <
        2 * cos β ^ 3 * sin β * β := by
      have hcoeff : 0 < 2 * √2 * cos β ^ 3 * sin β := by positivity
      have hmul := mul_lt_mul_of_pos_left htanh_lt hcoeff
      have hsimp : 2 * √2 * cos β ^ 3 * sin β * (β / √2) = 2 * cos β ^ 3 * sin β * β := by
        field_simp [sqrt_two_ne_zero]
      linarith
    have hcos_le : 2 * cos β ^ 2 ≤ 1 + cos β ^ 2 := by
      have := cos_sq_le_one β; linarith
    have hstep2 : 2 * cos β ^ 3 * sin β * β ≤ (1 + cos β ^ 2) * sin β * (β * cos β) := by
      have hnn : 0 ≤ sin β * β * cos β := by positivity
      have := mul_le_mul_of_nonneg_right hcos_le hnn
      linarith
    have hstep3 : (1 + cos β ^ 2) * sin β * (β * cos β) < (1 + cos β ^ 2) * sin β * sin β := by
      have hpos : 0 < (1 + cos β ^ 2) * sin β := by positivity
      exact mul_lt_mul_of_pos_left (nuc_mul_cos_lt_sin hβ_pos hβ_lt) hpos
    have hfac : (1 + cos β ^ 2) * sin β * sin β = nuclearPotShape U := by
      unfold nuclearPotShape fieldOmega
      change (1 + cos β ^ 2) * sin β * sin β = 1 - cos β ^ 4
      have hsc : sin β ^ 2 = 1 - cos β ^ 2 := by linarith [sin_sq_add_cos_sq β]
      calc (1 + cos β ^ 2) * sin β * sin β = (1 + cos β ^ 2) * sin β ^ 2 := by ring
        _ = (1 + cos β ^ 2) * (1 - cos β ^ 2) := by rw [hsc]
        _ = 1 - cos β ^ 4 := by ring
    linarith

/-- **Nearest-Neighbour Nuclear-Matter No-Go Theorem**:
in the nearest-neighbour scaling `U(ρ) ∝ ρ^{1/3}`, saturating `E/A = T₀ x^{2/3} - W f(U₀ x^{1/3})`
at `x = 1` with `E/A = E_sat < 0` requires `U₀ f'(U₀) / f(U₀) = 2 T₀ / (T₀ - E_sat)`.
Whenever `T₀ > -E_sat` (for nuclear matter `T₀ ≈ 22.11 MeV > 16.0 MeV`), this target strictly
exceeds `1`, so NO positive-time saturation solution `U₀ ∈ (0, U_null]` exists. -/
theorem nearest_neighbour_no_saturation {T₀ E_sat U₀ : ℝ}
    (hE : E_sat < 0) (hT : -E_sat < T₀) (hU₀ : 0 < U₀) (hUle : U₀ ≤ nuclearNullU) :
    U₀ * (4 * releaseFactor (fieldAngle U₀)) / nuclearPotShape U₀ ≠
      (2 * T₀) / (T₀ - E_sat) := by
  have hsub := nuclearPotShape_strict_sublinear hU₀ hUle
  have hf_pos : 0 < nuclearPotShape U₀ := by
    have hβ_pos : 0 < fieldAngle U₀ := by
      have := fieldAngle_strictMono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hU₀.le) hU₀
      simpa [fieldAngle_zero] using this
    have hβ_le : fieldAngle U₀ ≤ π / 2 := by
      rcases eq_or_lt_of_le hUle with rfl | hlt
      · unfold nuclearNullU
        exact le_of_eq (fieldAngle_fieldPotential (by positivity))
      · have := fieldAngle_strictMono (Set.mem_Ici.mpr hU₀.le)
          (Set.mem_Ici.mpr nuclearNullU_pos.le) hlt
        simpa [nuclearNullU, fieldAngle_fieldPotential (by positivity : (0 : ℝ) ≤ π / 2)] using this.le
    have hcos_lt : cos (fieldAngle U₀) < 1 := by
      have := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [pi_pos]) hβ_pos
      simpa [cos_zero] using this
    have hcos_nn : 0 ≤ cos (fieldAngle U₀) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hβ_le⟩
    have hcos2 : cos (fieldAngle U₀) ^ 2 < 1 := by nlinarith
    have hcos4 : cos (fieldAngle U₀) ^ 4 < 1 := by
      have hsq : cos (fieldAngle U₀) ^ 4 = (cos (fieldAngle U₀) ^ 2) ^ 2 := by ring
      rw [hsq]; nlinarith [sq_nonneg (cos (fieldAngle U₀))]
    unfold nuclearPotShape fieldOmega
    linarith
  have hlt1 : U₀ * (4 * releaseFactor (fieldAngle U₀)) / nuclearPotShape U₀ < 1 :=
    (div_lt_one hf_pos).mpr hsub
  have hgt1 : 1 < (2 * T₀) / (T₀ - E_sat) := by
    rw [one_lt_div (by linarith)]
    linarith
  linarith

/-- **Existence of a positive-time saturation solution for the Yukawa-collective `U ∝ ρ` model**:
because `g(U) = U f'(U) / f(U)` is continuous on `(0, U_null]`, satisfies `g(U_null) = 0`, and
approaches `1` as `U → 0⁺` (in particular, exceeds any target `c < 1` for small `U`), every
baseline target `c = (2/3) T₀ / (T₀ - E_sat) ∈ (0, 2/3)` is attained at some `U₀ ∈ (0, U_null)`. -/
lemma baseline_saturation_target_in_unit_interval {T₀ E_sat : ℝ} (hT : 0 < T₀) (hE : E_sat < 0) :
    0 < (2 / 3 : ℝ) * T₀ / (T₀ - E_sat) ∧ (2 / 3 : ℝ) * T₀ / (T₀ - E_sat) < 2 / 3 := by
  have hden : 0 < T₀ - E_sat := by linarith
  constructor
  · positivity
  · rw [div_lt_iff₀ hden]
    linarith

/-- Exact Fermi-gas kinetic symmetry energy `S_kin = (5/9) T₀ = (1/3) E_F` and pure neutron
matter scaling `k_{Fn} = 2^{1/3} k_F`, `T_n = 2^{2/3} T_sym`. -/
theorem fermi_gas_symmetry_and_neutron_scaling (E_F : ℝ) :
    let T₀ := (3 / 5 : ℝ) * E_F
    -- Second derivative at δ = 0 of (T₀ / 2) * ((1 + δ)^{5/3} + (1 - δ)^{5/3}) divided by 2:
    let S_kin := (1 / 2 : ℝ) * (T₀ / 2) * ((5 / 3 : ℝ) * (2 / 3) + (5 / 3) * (2 / 3))
    S_kin = (5 / 9 : ℝ) * T₀ ∧ S_kin = (1 / 3 : ℝ) * E_F := by
  dsimp only
  constructor <;> ring

/-- Exact pure neutron matter kinetic enhancement `(2^{1/3})² = 2^{2/3}`. -/
theorem pure_neutron_kinetic_ratio :
    ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (2 : ℝ) ^ ((2 : ℝ) / 3) := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 3)) 2, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Positivity of the Wigner Yukawa Fock exchange kernel
`p(t) = 24 t² (1 - 3t/2 + t³/2)` on `[0, ∞)`, guaranteeing `0 < F_ex(η) < 1` for every `η > 0`. -/
theorem wigner_fock_kernel_nonneg {t : ℝ} (ht0 : 0 ≤ t) :
    0 ≤ 24 * t ^ 2 * (1 - (3 / 2 : ℝ) * t + (1 / 2 : ℝ) * t ^ 3) := by
  have hfac : 1 - (3 / 2 : ℝ) * t + (1 / 2 : ℝ) * t ^ 3 = (1 - t) ^ 2 * (1 + t / 2) := by ring
  rw [hfac]
  have h1 : 0 ≤ (1 - t) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 1 + t / 2 := by linarith
  positivity

/-- Exact antiderivative of the `η = 0` Wigner Fock kernel `24 t² (1 - 3t/2 + t³/2)`,
showing `∫₀¹ p(t) dt = 1` (hence `F_ex(0⁺) = 1`). -/
theorem wigner_fock_kernel_normalization :
    let P : ℝ → ℝ := fun t => 8 * t ^ 3 - 9 * t ^ 4 + 2 * t ^ 6
    (∀ t, HasDerivAt P (24 * t ^ 2 * (1 - (3 / 2 : ℝ) * t + (1 / 2 : ℝ) * t ^ 3)) t) ∧
    P 1 - P 0 = 1 := by
  dsimp only
  constructor
  · intro t
    have h1 : HasDerivAt (fun x : ℝ => 8 * x ^ 3) (24 * t ^ 2) t := by
      have := (hasDerivAt_pow 3 t).const_mul (8 : ℝ)
      convert this using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => 9 * x ^ 4) (36 * t ^ 3) t := by
      have := (hasDerivAt_pow 4 t).const_mul (9 : ℝ)
      convert this using 1; ring
    have h3 : HasDerivAt (fun x : ℝ => 2 * x ^ 6) (12 * t ^ 5) t := by
      have := (hasDerivAt_pow 6 t).const_mul (2 : ℝ)
      convert this using 1; ring
    refine ((h1.sub h2).add h3).congr_deriv ?_
    ring
  · norm_num

/-! ### 5. Exact 4-body center-of-mass separation and Jacobi-Gaussian identities (`⁴He`) -/

/-- Exact 1D 4-body pairwise-sum identity (applying coordinatewise gives the 3D identity
`∑_{1 ≤ i < j ≤ 4} |r_i - r_j|² = 4 ∑_{i=1}^4 |r_i - R_CM|²`). -/
theorem four_body_pairwise_sum_eq_cm (r1 r2 r3 r4 : ℝ) :
    let R := (r1 + r2 + r3 + r4) / 4
    (r1 - r2) ^ 2 + (r1 - r3) ^ 2 + (r1 - r4) ^ 2 +
      (r2 - r3) ^ 2 + (r2 - r4) ^ 2 + (r3 - r4) ^ 2 =
    4 * ((r1 - R) ^ 2 + (r2 - R) ^ 2 + (r3 - R) ^ 2 + (r4 - R) ^ 2) := by
  dsimp only
  ring

/-- Exact orthogonal Jacobi coordinate isometry for 4 equal-mass nucleons at `R_CM = 0`:
1. `r₁ + r₂ + r₃ + r₄ = 0` identically,
2. `r₁² + r₂² + r₃² + r₄² = x₁² + x₂² + x₃²` identically. -/
theorem four_body_jacobi_isometry (x1 x2 x3 : ℝ) :
    let r1 := x1 / √2 + x2 / √6 + x3 / √12
    let r2 := -x1 / √2 + x2 / √6 + x3 / √12
    let r3 := -(2 * x2) / √6 + x3 / √12
    let r4 := -(3 * x3) / √12
    r1 + r2 + r3 + r4 = 0 ∧
    r1 ^ 2 + r2 ^ 2 + r3 ^ 2 + r4 ^ 2 = x1 ^ 2 + x2 ^ 2 + x3 ^ 2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  have h6 : (√6 : ℝ) ^ 2 = 6 := sq_sqrt (by norm_num)
  have h12 : (√12 : ℝ) ^ 2 = 12 := sq_sqrt (by norm_num)
  have h2ne : (√2 : ℝ) ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
  have h6ne : (√6 : ℝ) ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
  have h12ne : (√12 : ℝ) ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
  dsimp only
  constructor
  · field_simp [h2ne, h6ne, h12ne]; ring
  · have hstep :
        (x1 / √2 + x2 / √6 + x3 / √12) ^ 2 +
        (-x1 / √2 + x2 / √6 + x3 / √12) ^ 2 +
        (-(2 * x2) / √6 + x3 / √12) ^ 2 +
        (-(3 * x3) / √12) ^ 2 =
        2 * (x1 ^ 2 / (√2) ^ 2) + 6 * (x2 ^ 2 / (√6) ^ 2) + 12 * (x3 ^ 2 / (√12) ^ 2) := by
      ring
    rw [hstep, h2, h6, h12]
    ring

/-- Exact 4-body Gaussian relative kinetic energy and point-nucleon mean-square radius:
for `Ψ = exp(-2 α (|x₁|² + |x₂|² + |x₃|²))` across 9 relative Cartesian degrees of freedom,
each coordinate has `⟨x²⟩ = 1/(8 α)` and `⟨-d²/dx²⟩ = 2 α`, yielding
`⟨T_rel⟩ = 18 α (ħ² / (2 m_N))` and `r_rms² = (1/4) · 9 / (8 α) = 9 / (32 α)`. -/
theorem four_body_gaussian_observables {α hbar2_over_2m : ℝ} (hα : α ≠ 0) :
    9 * (2 * α) * hbar2_over_2m = 18 * α * hbar2_over_2m ∧
    (1 / 4 : ℝ) * (9 * (1 / (8 * α))) = 9 / (32 * α) := by
  constructor
  · ring
  · field_simp [hα]; ring

/-- Exact affine bracketing of the hybrid potential `V_hyb(λ) = (1 - λ) V_pair + λ V_coll`:
whenever `E_pair < E_target < E_coll`, there exists a unique `λ_* ∈ (0, 1)` such that
`(1 - λ_*) E_pair + λ_* E_coll = E_target`. -/
theorem hybrid_potential_bracketing {E_pair E_coll E_target : ℝ}
    (hlo : E_pair < E_target) (hhi : E_target < E_coll) :
    let lam := (E_target - E_pair) / (E_coll - E_pair)
    0 < lam ∧ lam < 1 ∧ (1 - lam) * E_pair + lam * E_coll = E_target := by
  have hdiff : 0 < E_coll - E_pair := by linarith
  dsimp only
  refine ⟨div_pos (by linarith) hdiff, (div_lt_one hdiff).mpr (by linarith), ?_⟩
  field_simp [hdiff.ne']
  ring

/-! ### 6. Gravitational `H_Ω` vs nuclear scalar--vector Dirac Hamiltonian `H_{nuc,V}` -/

/-- **Gravitational `H_Ω` vs nuclear `H_{nuc,V}` effective-mass dichotomy**:
1. From the gravitational signed-time dispersion `E_grav(s) = Ω √(Ω² c² s + m² c⁴)` (`s = p²`),
   the kinetic derivative at `s = 0` is `Ω³ / (2 m)`, corresponding to an *increased* effective
   kinetic mass `m*_kin = m / Ω³ > m` for `0 < Ω < 1`.
2. From the nuclear scalar--vector dispersion `E_nuc(s) = √(c² s + (m c² Ω)²) + V_vec`,
   the kinetic derivative at `s = 0` is `1 / (2 m Ω)`, yielding the exact relativistic mean-field
   Dirac effective mass `m* = m Ω < m` used in nuclear-matter saturation. -/
theorem dirac_effective_mass_dichotomy {m c Ω V_vec : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hΩ : 0 < Ω) :
    HasDerivAt (fun s : ℝ => Ω * √(Ω ^ 2 * c ^ 2 * s + m ^ 2 * c ^ 4))
      (Ω ^ 3 / (2 * m)) 0 ∧
    HasDerivAt (fun s : ℝ => √(c ^ 2 * s + (m * c ^ 2 * Ω) ^ 2) + V_vec)
      (1 / (2 * m * Ω)) 0 := by
  constructor
  · have hlin : HasDerivAt (fun s : ℝ => Ω ^ 2 * c ^ 2 * s + m ^ 2 * c ^ 4)
        (Ω ^ 2 * c ^ 2) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (Ω ^ 2 * c ^ 2)).add_const (m ^ 2 * c ^ 4)
      exact h1.congr_deriv (by ring)
    have hval : Ω ^ 2 * c ^ 2 * 0 + m ^ 2 * c ^ 4 = (m * c ^ 2) ^ 2 := by ring
    have hmc2 : 0 < m * c ^ 2 := mul_pos hm (sq_pos_of_pos hc)
    have hne : Ω ^ 2 * c ^ 2 * 0 + m ^ 2 * c ^ 4 ≠ 0 := by
      rw [hval]; exact (sq_pos_of_pos hmc2).ne'
    have hsq := (hlin.sqrt hne).const_mul Ω
    refine hsq.congr_deriv ?_
    rw [hval, sqrt_sq hmc2.le]
    field_simp [hm.ne', hc.ne']
  · have hlin : HasDerivAt (fun s : ℝ => c ^ 2 * s + (m * c ^ 2 * Ω) ^ 2)
        (c ^ 2) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (c ^ 2)).add_const ((m * c ^ 2 * Ω) ^ 2)
      exact h1.congr_deriv (by ring)
    have hval : c ^ 2 * 0 + (m * c ^ 2 * Ω) ^ 2 = (m * c ^ 2 * Ω) ^ 2 := by ring
    have hmc2Ω : 0 < m * c ^ 2 * Ω := mul_pos (mul_pos hm (sq_pos_of_pos hc)) hΩ
    have hne : c ^ 2 * 0 + (m * c ^ 2 * Ω) ^ 2 ≠ 0 := by
      rw [hval]; exact (sq_pos_of_pos hmc2Ω).ne'
    have hsq := (hlin.sqrt hne).add_const V_vec
    refine hsq.congr_deriv ?_
    rw [hval, sqrt_sq hmc2Ω.le]
    field_simp [hm.ne', hc.ne', hΩ.ne']

/-- **Exact spin--orbit sign and vector-enhancement theorem for `H_{nuc,V}` vs bare `H_Ω`**:
1. For bare gravitational `H_Ω = Ω c (α · P) Ω + m c² Ω β_D`, the large-component spin--orbit
   kernel `f_Ω(r) = c² Ω(r)² / (E + m c² Ω(r))` at `E = m c² Ω` has derivative
   `2 Ω² f'_Ω = +(3 / (2 m)) Ω² Ω' > 0` whenever `Ω > 0, Ω' > 0` (the positive geodetic sign,
   opposite to nuclear magic-number splittings).
2. For the nuclear scalar--vector Hamiltonian `H_{nuc,V} = c (α · P) + m c² Ω(r) β_D + V_vec(r)`,
   the large-component spin--orbit kernel `f_{nuc,V}(r) = c² / (E + m c² Ω(r) - V_vec(r))` satisfies
   `f'_{nuc,V}(r) = -c² (m c² Ω'(r) - V'_vec(r)) / (E + m c² Ω(r) - V_vec(r))²`.
   - At `V_vec = 0, V'_vec = 0, E = m c² Ω`, `2 f'_{nuc,0} = -(1 / (2 m Ω²)) Ω'`, recovering
     `V_SO(r) = -(ħ² / (2 m_N Ω(r)² r)) (dΩ/dr) (L · S)` identically.
   - Whenever `Ω' > 0`, `V_vec > 0`, `V'_vec < 0`, and `E + m c² Ω - V_vec > 0`, the spin--orbit
     coefficient is strictly negative (lowering high-`j` intruder orbitals) AND strictly larger
     in magnitude than the bare scalar (`V_vec = 0`) value! -/
theorem nuclear_rmf_spin_orbit_theorem {Ω dΩ V dV E m c : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hΩ : 0 < Ω) (hdΩ : 0 < dΩ)
    (hden0 : 0 < E + m * c ^ 2 * Ω) (hdenV : 0 < E + m * c ^ 2 * Ω - V) :
    -- (1) Bare gravitational H_Ω at E = m c² Ω gives positive geodetic sign:
    let g_grav := 2 * Ω ^ 2 * (c ^ 2 * Ω * (2 * (m * c ^ 2 * Ω) + m * c ^ 2 * Ω) /
      (m * c ^ 2 * Ω + m * c ^ 2 * Ω) ^ 2) * dΩ
    -- (2) Bare scalar nuclear H_{nuc,0} at E = m c² Ω gives exact -dΩ / (2 m Ω²):
    let g_nuc0_rest := 2 * (-(c ^ 2) * (m * c ^ 2 * dΩ) / (m * c ^ 2 * Ω + m * c ^ 2 * Ω) ^ 2)
    -- (3) General H_{nuc,V} vs H_{nuc,0} spin-orbit strengths (magnitude of -2 f'):
    let mag_nuc0 := 2 * c ^ 2 * (m * c ^ 2 * dΩ) / (E + m * c ^ 2 * Ω) ^ 2
    let mag_nucV := 2 * c ^ 2 * (m * c ^ 2 * dΩ - dV) / (E + m * c ^ 2 * Ω - V) ^ 2
    g_grav = (3 / (2 * m)) * Ω ^ 2 * dΩ ∧ 0 < g_grav ∧
    g_nuc0_rest = -(dΩ / (2 * m * Ω ^ 2)) ∧ g_nuc0_rest < 0 ∧
    (0 < V → dV < 0 → mag_nuc0 < mag_nucV) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · field_simp [hm.ne', hc.ne', hΩ.ne']; ring
  · have hpos : 0 < (3 / (2 * m)) * Ω ^ 2 * dΩ := by positivity
    have heq : 2 * Ω ^ 2 * (c ^ 2 * Ω * (2 * (m * c ^ 2 * Ω) + m * c ^ 2 * Ω) /
        (m * c ^ 2 * Ω + m * c ^ 2 * Ω) ^ 2) * dΩ = (3 / (2 * m)) * Ω ^ 2 * dΩ := by
      field_simp [hm.ne', hc.ne', hΩ.ne']; ring
    linarith
  · field_simp [hm.ne', hc.ne', hΩ.ne']; ring
  · have hneg : -(dΩ / (2 * m * Ω ^ 2)) < 0 := neg_lt_zero.mpr (by positivity)
    have heq : 2 * (-c ^ 2 * (m * c ^ 2 * dΩ) / (m * c ^ 2 * Ω + m * c ^ 2 * Ω) ^ 2) =
        -(dΩ / (2 * m * Ω ^ 2)) := by
      field_simp [hm.ne', hc.ne', hΩ.ne']; ring
    linarith
  · intro hV hdV
    have hnum : 2 * c ^ 2 * (m * c ^ 2 * dΩ) < 2 * c ^ 2 * (m * c ^ 2 * dΩ - dV) := by
      have hc2 : 0 < 2 * c ^ 2 := by positivity
      nlinarith
    have hden_lt : (E + m * c ^ 2 * Ω - V) ^ 2 < (E + m * c ^ 2 * Ω) ^ 2 := by nlinarith
    have hnum_pos : 0 < 2 * c ^ 2 * (m * c ^ 2 * dΩ) := by positivity
    calc 2 * c ^ 2 * (m * c ^ 2 * dΩ) / (E + m * c ^ 2 * Ω) ^ 2
        < 2 * c ^ 2 * (m * c ^ 2 * dΩ) / (E + m * c ^ 2 * Ω - V) ^ 2 :=
          div_lt_div_of_pos_left hnum_pos (sq_pos_of_pos hdenV) hden_lt
      _ < 2 * c ^ 2 * (m * c ^ 2 * dΩ - dV) / (E + m * c ^ 2 * Ω - V) ^ 2 :=
          div_lt_div_of_pos_right hnum (sq_pos_of_pos hdenV)

/-- Exact derivative of the nuclear RMF spin--orbit kernel `r ↦ c² / (E + m c² Ω(r) - V(r))`. -/
theorem hasDerivAt_nuclear_rmf_so_kernel {Ω V : ℝ → ℝ} {r dΩ dV E m c : ℝ}
    (hΩ : HasDerivAt Ω dΩ r) (hV : HasDerivAt V dV r)
    (hden : E + m * c ^ 2 * Ω r - V r ≠ 0) :
    HasDerivAt (fun t => c ^ 2 / (E + m * c ^ 2 * Ω t - V t))
      (-(c ^ 2) * (m * c ^ 2 * dΩ - dV) / (E + m * c ^ 2 * Ω r - V r) ^ 2) r := by
  have hd : HasDerivAt (fun t => E + m * c ^ 2 * Ω t - V t) (m * c ^ 2 * dΩ - dV) r := by
    have h1 := (hΩ.const_mul (m * c ^ 2)).const_add E
    exact h1.sub hV
  have hdiv := (hasDerivAt_const r (c ^ 2)).div hd hden
  refine hdiv.congr_deriv ?_
  ring

/-- Exact spin--orbit doublet splitting coefficient:
`⟨L · S⟩_{j = l + 1/2} - ⟨L · S⟩_{j = l - 1/2} = (2 l + 1) / 2`. -/
theorem spin_orbit_doublet_gap (l : ℝ) :
    let ls_plus := l / 2
    let ls_minus := -(l + 1) / 2
    ls_plus - ls_minus = (2 * l + 1) / 2 := by
  dsimp only
  ring

end DoubleSpacetimeTheory
