import DoubleSpacetimeTheory.ElectronShell.Metals
import DoubleSpacetimeTheory.ElectronShell.AnglesAndCrystals
import DoubleSpacetimeTheory.Discrete.Refinement
import DoubleSpacetimeTheory.Quantum.ArithmeticContextuality
import DoubleSpacetimeTheory.Quantum.WeylChannel

/-!
# Semiconductors in Double Spacetime Theory: formal algebraic, spectral, and device bounds

This module collects the formal algebraic, spectral, solid-state, and quantum-device results
supporting `papers/dst-semiconductors.tex`:

1. **Ambient semiconductor null baseline across four length scales**:
   CODATA 2018 brackets for the parameter-free Reissner--Nordström charge-spacetime length
   `ℓ_Q = √(α ℏ G / c³)` yielding strict upper bounds on `ℓ_Q / r` at covalent bond lengths
   (`r ≥ 2.35 × 10⁻¹⁰ m`), shallow impurity Bohr radii (`a_B* ≥ 1.5 nm`), Wannier--Mott exciton
   radii (`a_ex* ≥ 3.5 nm`), and `p`--`n` junction depletion widths (`W ≥ 100 nm`).
2. **Spectral exclusion stability for semiconductor elements and zincblende restoration**:
   Herbst--Salpeter (`Z α < 2 / π`) and Dirac--Coulomb (`Z α < 1`) stability across `B`, `Si`,
   `P`, `Ga`, `Ge`, `As`, `Cd`, `In`, `Sb`, `Te`, and `Hg` (including narrow-gap `HgTe`),
   together with the two-shell zincblende restoration inequality `N₂ Q₂ k₁² = 108 < 256 = N₁ Q₁ k₂²`
   and strict monotonicity of the Period-3 `3:2:1:0` Pauli-blocking ladder.
3. **Substitutional doping, exciton multiplet, and abrupt `p`--`n` junction identities**:
   reduced effective mass inequalities `1 / μ* = 1 / m_e* + 1 / m_h*` and `μ* < min(m_e*, m_h*)`,
   exact exciton spinor multiplet decomposition `g_ex = 2 × 4 = 8 = 3 + 5` (`J = 1 ⊕ 2`),
   exact 1D abrupt `p`--`n` depletion-width derivation from Poisson's equation and neutrality,
   and strict Shockley diode rectification monotonicity.
4. **Exact `N = 6` CRT encoding, zero-leakage state preparation, and CHSH correlators**:
   exact CRT bijection `m ≡ 3 i + 2 j (mod 6)`, signed-time eigenvalues `Ω_m = cos(2 π m / 6)`,
   exact normalization and zero `|11⟩`-leakage of the prepared state
   `|ψ*⟩ = CNOT_{q₂→q₁} CH_{q₁→q₂} (I ⊗ R_y(arctan √2) ⊗ I) |Φ₋⟩|0⟩`, exact correlators
   `E₀₀ = E₀₁ = 1 / √3`, `E₁₀ = √(2/3)`, `E₁₁ = -√(2/3)`, and `S = 2 (1 + √2) / √3 = M₆`.
5. **Sublattice noncommutativity dichotomy (`N ≡ 2 (mod 4)` vs. `4 ∣ N`)**:
   for an even ring `N = 2 k`, the even-sublattice projector `P₂` and half-turn Fourier parity
   projector `R₂ = (I + T_{1/2}) / 2` satisfy `[P₂, R₂] |0⟩ = -(1/2) |k⟩ ≠ 0` whenever `k` is odd
   (`N ≡ 2 (mod 4)`), whereas `[P₂, R₂] = 0` identically whenever `k` is even (`4 ∣ N`).
6. **Controlled-`Z₆` decomposition, `Y`-basis readout, polarity inversion, and noise thresholds**:
   exact three-gate factorization `U_{Z₆} = CZ(anc, q₀) CP(2π/3)(anc, q₂) CP(4π/3)(anc, q₁)` on all
   six logical CRT states, exact unitary identities `(H S†)† Z (H S†) = Y` vs.
   `(S† H)† Z (S† H) = X`, exact half-turn polarity inversion `Ω_{m+3} = -Ω_m` via `X` on `q₀`,
   exact CHSH visibility threshold `V_crit = 2 / M₆ = √3 (√2 - 1)` and `F_{2q}` threshold, and
   exact CPTP readout trace-distance bound `D_tr ≤ (1/2) √((1 - η)² + 4 η sin²(δφ / 2))` with
   guaranteed `< 0.05` certificate at `t_ro / T₂* ≤ 0.27` and `|δφ| ≤ 0.07`.
-/

open Real Matrix

namespace DoubleSpacetimeTheory

/-! ### 1. Ambient semiconductor null baseline across four length scales -/

/-- Across all four characteristic semiconductor length scales (covalent bond lengths
`r ≥ 2.35 × 10⁻¹⁰ m`, shallow impurity Bohr radii `a_B* ≥ 1.5 × 10⁻⁹ m`, Wannier--Mott exciton
radii `a_ex* ≥ 3.5 × 10⁻⁹ m`, and `p`--`n` depletion widths `W ≥ 10⁻⁷ m`), the DST charge-channel
length ratio `ℓ_Q / L` satisfies tight ambient null-baseline upper bounds. -/
theorem semiconductor_null_baseline_four_scales :
    (∀ r : ℝ, 2.35e-10 ≤ r → 0 < ellQ / r ∧ ellQ / r < 5.88e-27 ∧ 2 * (ellQ / r) < 1.18e-26) ∧
    (∀ aB : ℝ, 1.5e-9 ≤ aB → 0 < ellQ / aB ∧ ellQ / aB < 9.21e-28) ∧
    (∀ aEx : ℝ, 3.5e-9 ≤ aEx → 0 < ellQ / aEx ∧ ellQ / aEx < 3.95e-28) ∧
    (∀ W : ℝ, 1e-7 ≤ W → 0 < ellQ / W ∧ ellQ / W < 1.39e-29) := by
  obtain ⟨hlo, hhi, _, _, _⟩ := metal_null_baseline_ellQ_and_spacing
  have hell_pos : 0 < ellQ := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    have hr_pos : 0 < r := by linarith
    refine ⟨div_pos hell_pos hr_pos, ?_, ?_⟩
    · rw [div_lt_iff₀ hr_pos]; nlinarith
    · rw [show 2 * (ellQ / r) = (2 * ellQ) / r by ring, div_lt_iff₀ hr_pos]; nlinarith
  · intro aB haB
    have hpos : 0 < aB := by linarith
    refine ⟨div_pos hell_pos hpos, ?_⟩
    rw [div_lt_iff₀ hpos]; nlinarith
  · intro aEx haEx
    have hpos : 0 < aEx := by linarith
    refine ⟨div_pos hell_pos hpos, ?_⟩
    rw [div_lt_iff₀ hpos]; nlinarith
  · intro W hW
    have hpos : 0 < W := by linarith
    refine ⟨div_pos hell_pos hpos, ?_⟩
    rw [div_lt_iff₀ hpos]; nlinarith

/-! ### 2. Spectral exclusion stability for semiconductors and zincblende restoration -/

/-- Every major semiconductor and dopant element from `B (Z = 5)` through `Hg (Z = 80)` in
topological `HgTe` lies strictly inside the Herbst--Salpeter domain `Z α < 2 / π` (and hence
also inside the Dirac--Coulomb domain `Z α < 1`), with atomic-scale `ℓ_E`-independent lower
bounds excluding classical `ℓ_Q`-trough collapse. -/
theorem semiconductor_elements_spectral_stability :
    let α : ℝ := alpha
    let mc2_eV : ℝ := me * cLight ^ 2 / eCharge
    (∀ Z : ℕ, Z ≤ 80 → (Z : ℝ) * α < 2 / π ∧ (Z : ℝ) * α < 1) ∧
    mc2_eV * (1 - sqrt (1 - (π * 14 * α / 2) ^ 2)) < 6700 ∧
    mc2_eV * (1 - sqrt (1 - (π * 32 * α / 2) ^ 2)) < 36000 ∧
    mc2_eV * (1 - sqrt (1 - (π * 52 * α / 2) ^ 2)) < 101000 ∧
    mc2_eV * (1 - sqrt (1 - (π * 80 * α / 2) ^ 2)) < 308000 ∧
    508000 < mc2_eV * sqrt (1 - (14 * α) ^ 2) ∧
    414000 < mc2_eV * sqrt (1 - (80 * α) ^ 2) := by
  have hpi_lo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := Real.pi_lt_d6
  have hmc_lo : (510998 : ℝ) < me * cLight ^ 2 / eCharge := by
    norm_num [me, cLight, eCharge]
  have hmc_hi : me * cLight ^ 2 / eCharge < (511000 : ℝ) := by
    norm_num [me, cLight, eCharge]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Z hZ
    have hZr : (Z : ℝ) ≤ 80 := by exact_mod_cast hZ
    have hα_pos : 0 < alpha := by norm_num [alpha]
    have h80_hs : (80 : ℝ) * alpha < 2 / π := by
      rw [lt_div_iff₀ pi_pos]; dsimp only [alpha]; nlinarith
    have h80_dc : (80 : ℝ) * alpha < 1 := by norm_num [alpha]
    exact ⟨by nlinarith, by nlinarith⟩
  · have hx_hi : π * 14 * alpha / 2 < 0.1605 := by dsimp only [alpha]; nlinarith
    have hx_nn : 0 ≤ π * 14 * alpha / 2 := by positivity
    have hsqrt : 1 - 6700 / 511000 < sqrt (1 - (π * 14 * alpha / 2) ^ 2) := by
      rw [lt_sqrt (by norm_num)]; nlinarith
    nlinarith
  · have hx_hi : π * 32 * alpha / 2 < 0.3669 := by dsimp only [alpha]; nlinarith
    have hx_nn : 0 ≤ π * 32 * alpha / 2 := by positivity
    have hsqrt : 1 - 36000 / 511000 < sqrt (1 - (π * 32 * alpha / 2) ^ 2) := by
      rw [lt_sqrt (by norm_num)]; nlinarith
    nlinarith
  · have hx_hi : π * 52 * alpha / 2 < 0.5961 := by dsimp only [alpha]; nlinarith
    have hx_nn : 0 ≤ π * 52 * alpha / 2 := by positivity
    have hsqrt : 1 - 101000 / 511000 < sqrt (1 - (π * 52 * alpha / 2) ^ 2) := by
      rw [lt_sqrt (by norm_num)]; nlinarith
    nlinarith
  · exact (heavy_metal_herbst_and_dirac_stability).2.2.2.2.2.2.1
  · have hsqrt : (508000 / 510998 : ℝ) < sqrt (1 - (14 * alpha) ^ 2) := by
      rw [lt_sqrt (by norm_num)]; norm_num [alpha]
    nlinarith
  · have hsqrt : (414000 / 510998 : ℝ) < sqrt (1 - (80 * alpha) ^ 2) := by
      rw [lt_sqrt (by norm_num)]; norm_num [alpha]
    nlinarith

/-- Two-shell classical zincblende lattice restoration theorem (shared by III--V and II--VI
compound semiconductors): with `N₁ = 4` opposite-charge nearest neighbors at squared distance
`k₁ = 3` and `N₂ = 12` like-charge next-nearest neighbors at squared distance `k₂ = 8`, the
asymptotic restoration condition `N₂ Q₂ k₁² < N₁ Q₁ k₂²` holds strictly (`108 < 256`), guaranteeing
restoring stiffness in every direction at large lattice spacing. -/
theorem zincblende_two_shell_restoration
    {S : ℝ → ℝ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hlim : Filter.Tendsto (fun r => r ^ 4 * S r) Filter.atTop (nhds (4 * ℓ))) :
    (12 : ℝ) * 1 * 3 ^ 2 < 4 * 1 * 8 ^ 2 ∧
    ∃ s₀ > 0, ∀ s ≥ s₀, -(4 : ℝ) * 1 * S (√3 * s) + 12 * 1 * S (√8 * s) < 0 := by
  have hcrit : (12 : ℝ) * 1 * 3 ^ 2 < 4 * 1 * 8 ^ 2 := by norm_num
  exact ⟨hcrit, two_shell_crystal_asymptotic_restoration hℓ (by norm_num) (by norm_num) hcrit hlim⟩

/-- Exact Period-3 `3:2:1:0` Pauli-blocking ladder for `3s² → 3p²` static pair correlation
across `Si²⁺`, `Si⁺`, `Si`, and `Si⁻`: strictly descending steps `3/9 > 2/9 > 1/9 > 0` for any
nonzero exchange integral `G¹ > 0`, closing identically at half-filled `Si⁻`. -/
theorem silicon_pauli_3210_ladder {G1 : ℝ} (hG : 0 < G1) :
    (0 : ℝ) < (1 / 9 : ℝ) * G1 ^ 2 ∧
    (1 / 9 : ℝ) * G1 ^ 2 < (2 / 9 : ℝ) * G1 ^ 2 ∧
    (2 / 9 : ℝ) * G1 ^ 2 < (3 / 9 : ℝ) * G1 ^ 2 := by
  have hsq : 0 < G1 ^ 2 := sq_pos_of_pos hG
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-! ### 3. Doping, excitons, and abrupt `p`--`n` junction identities -/

/-- Exciton reduced effective mass `μ* = m_e* m_h* / (m_e* + m_h*)` satisfies the exact harmonic
sum `1 / μ* = 1 / m_e* + 1 / m_h*`, lies strictly below both constituent effective masses, and
combined with `g_e = 2` and `g_h = 4` yields the 8-fold spinor multiplet splitting into bright
(`J = 1`, dimension 3) and dark (`J = 2`, dimension 5) manifolds. -/
theorem exciton_reduced_mass_and_multiplet {me_s mh_s : ℝ}
    (hme : 0 < me_s) (hmh : 0 < mh_s) :
    let mu : ℝ := me_s * mh_s / (me_s + mh_s)
    1 / mu = 1 / me_s + 1 / mh_s ∧
    0 < mu ∧ mu < me_s ∧ mu < mh_s ∧
    (2 * 4 = 8 ∧ (2 * 1 + 1) + (2 * 2 + 1) = 8) := by
  have hsum : 0 < me_s + mh_s := by linarith
  have hmu_pos : 0 < me_s * mh_s / (me_s + mh_s) := div_pos (mul_pos hme hmh) hsum
  refine ⟨?_, hmu_pos, ?_, ?_, by norm_num⟩
  · field_simp [hme.ne', hmh.ne', hsum.ne']
    ring
  · rw [div_lt_iff₀ hsum]; nlinarith
  · rw [div_lt_iff₀ hsum]; nlinarith

/-- Exact abrupt 1D `p`--`n` junction depletion-layer solution: given dielectric constant `ε > 0`,
elementary charge `e > 0`, acceptor/donor concentrations `N_A, N_D > 0`, and net barrier potential
`ΔV = V_bi - V_bias > 0`, setting
`W = √((2 ε / e) (1 / N_A + 1 / N_D) ΔV)`, `x_p = W N_D / (N_A + N_D)`, and
`x_n = W N_A / (N_A + N_D)` satisfies space-charge neutrality `N_A x_p = N_D x_n`, total width
`x_p + x_n = W`, and the exact integrated Poisson potential drop
`(e / (2 ε)) (N_A x_p² + N_D x_n²) = ΔV`. -/
theorem pn_junction_depletion_exact {eps e NA ND dV : ℝ}
    (heps : 0 < eps) (he : 0 < e) (hNA : 0 < NA) (hND : 0 < ND) (hdV : 0 < dV) :
    let W : ℝ := sqrt ((2 * eps / e) * (1 / NA + 1 / ND) * dV)
    let xp : ℝ := W * ND / (NA + ND)
    let xn : ℝ := W * NA / (NA + ND)
    NA * xp = ND * xn ∧
    xp + xn = W ∧
    (e / (2 * eps)) * (NA * xp ^ 2 + ND * xn ^ 2) = dV := by
  have hsum : 0 < NA + ND := by linarith
  have hrad_nn : 0 ≤ (2 * eps / e) * (1 / NA + 1 / ND) * dV := by positivity
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hsum.ne']
  · field_simp [hsum.ne']; ring
  · have hW2 : sqrt ((2 * eps / e) * (1 / NA + 1 / ND) * dV) ^ 2 =
        (2 * eps / e) * (1 / NA + 1 / ND) * dV := sq_sqrt hrad_nn
    have halg : NA * (sqrt ((2 * eps / e) * (1 / NA + 1 / ND) * dV) * ND / (NA + ND)) ^ 2 +
        ND * (sqrt ((2 * eps / e) * (1 / NA + 1 / ND) * dV) * NA / (NA + ND)) ^ 2 =
        sqrt ((2 * eps / e) * (1 / NA + 1 / ND) * dV) ^ 2 * (NA * ND / (NA + ND)) := by
      field_simp [hsum.ne']
      ring
    rw [halg, hW2]
    field_simp [heps.ne', he.ne', hNA.ne', hND.ne', hsum.ne']
    ring

/-- Exact Shockley diode rectification signs for `I(V) = I₀ (exp(e V / (k_B T)) - 1)` with
`I₀ > 0` and thermal voltage `V_T = k_B T / e > 0`: forward bias (`V > 0`) yields positive current,
zero bias yields zero current, and reverse bias (`V < 0`) saturates strictly above `-I₀`. -/
theorem shockley_diode_rectification {I0 VT V : ℝ} (hI0 : 0 < I0) (hVT : 0 < VT) :
    (0 < V → 0 < I0 * (exp (V / VT) - 1)) ∧
    I0 * (exp (0 / VT) - 1) = 0 ∧
    (V < 0 → -I0 < I0 * (exp (V / VT) - 1) ∧ I0 * (exp (V / VT) - 1) < 0) := by
  refine ⟨?_, by simp, ?_⟩
  · intro hV
    have hexp : 1 < exp (V / VT) := one_lt_exp_iff.mpr (div_pos hV hVT)
    nlinarith
  · intro hV
    have hexp_pos : 0 < exp (V / VT) := exp_pos _
    have hexp_lt : exp (V / VT) < 1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos hV hVT)
    exact ⟨by nlinarith, by nlinarith⟩

/-! ### 4. Exact `N = 6` CRT encoding, state preparation, and CHSH correlators -/

/-- Exact CRT bijection `m ≡ 3 i + 2 j (mod 6)` for `i ∈ {0, 1}` and `j ∈ {0, 1, 2}`, together
with exact signed-time eigenvalues `Ω_m = cos(2 π m / 6)` across all six ring sites. -/
theorem crt_z6_bijection_and_signed_time :
    (3 * 0 + 2 * 0) % 6 = 0 ∧
    (3 * 1 + 2 * 2) % 6 = 1 ∧
    (3 * 0 + 2 * 1) % 6 = 2 ∧
    (3 * 1 + 2 * 0) % 6 = 3 ∧
    (3 * 0 + 2 * 2) % 6 = 4 ∧
    (3 * 1 + 2 * 1) % 6 = 5 ∧
    cos (2 * π * 0 / 6) = 1 ∧
    cos (2 * π * 1 / 6) = 1 / 2 ∧
    cos (2 * π * 2 / 6) = -(1 / 2) ∧
    cos (2 * π * 3 / 6) = -1 ∧
    cos (2 * π * 4 / 6) = -(1 / 2) ∧
    cos (2 * π * 5 / 6) = 1 / 2 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · rw [show 2 * π * 1 / 6 = π / 3 by ring, cos_pi_div_three]
  · rw [show 2 * π * 2 / 6 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  · rw [show 2 * π * 3 / 6 = π by ring, cos_pi]
  · rw [show 2 * π * 4 / 6 = π / 3 + π by ring, cos_add_pi, cos_pi_div_three]
  · rw [show 2 * π * 5 / 6 = 2 * π - π / 3 by ring, cos_two_pi_sub, cos_pi_div_three]

/-- Exact state-preparation and CHSH correlator theorem for the `N = 6` hybrid-dimensional
quantum dot ring:
starting from `|Φ₋⟩_{q₀,q₁} |0⟩_{q₂} = (|000⟩ - |110⟩) / √2`, applying `R_y(φ)` with
`φ = arctan √2` (so `cos φ = 1 / √3`, `sin φ = √(2 / 3)`) to `q₁`, followed by `CH_{q₁→q₂}`
and `CNOT_{q₂→q₁}`, produces the exact six-site logical state `ψ*` with:
- identically zero leakage into `|11⟩_{q₁,q₂}`,
- exact unit norm `∑_m |ψ*(m)|² = 1`,
- exact compatible CHSH correlators `E₀₀ = 1/√3`, `E₀₁ = 1/√3`, `E₁₀ = √(2/3)`, `E₁₁ = -√(2/3)`,
- exact CHSH score `S = E₀₀ + E₀₁ + E₁₀ - E₁₁ = 2 (1 + √2) / √3 = M₆`. -/
theorem n6_state_prep_exact_chsh :
    let c : ℝ := sqrt ((3 + sqrt 3) / 6) -- cos(φ/2) for φ = arctan(√2)
    let s : ℝ := sqrt ((3 - sqrt 3) / 6) -- sin(φ/2) for φ = arctan(√2)
    -- Amplitudes on the 6 CRT logical states |i, j⟩ after CNOT_{q2→q1} CH_{q1→q2} R_y(φ)_{q1}:
    -- |0, 00⟩ (m=0), |0, 01⟩ (m=2), |0, 10⟩ (m=4), |1, 00⟩ (m=3), |1, 01⟩ (m=5), |1, 10⟩ (m=1)
    let a00 : ℝ := c / sqrt 2
    let a01 : ℝ := s / 2
    let a02 : ℝ := s / 2
    let a10 : ℝ := s / sqrt 2
    let a11 : ℝ := -c / 2
    let a12 : ℝ := -c / 2
    -- Half-angle consistency: cos φ = c² - s² = 1/√3, sin φ = 2 c s = √(2/3)
    (c ^ 2 + s ^ 2 = 1 ∧ c ^ 2 - s ^ 2 = 1 / sqrt 3 ∧ 2 * c * s = sqrt 2 / sqrt 3) ∧
    -- Unit norm in the 6-dimensional logical subspace (zero |11⟩ leakage)
    (a00 ^ 2 + a01 ^ 2 + a02 ^ 2 + a10 ^ 2 + a11 ^ 2 + a12 ^ 2 = 1) ∧
    -- Exact correlators E00 = ⟨A2 A3⟩, E01 = ⟨A2 B3⟩, E10 = ⟨B2 A3⟩, E11 = ⟨B2 B3⟩
    -- Note: A2 = Z_{q0} (±1 for i=0,1); A3 = 2|00⟩⟨00| - I (+1 for j=0, -1 for j=1,2);
    -- B2 = X_{q0} (swaps i=0 ↔ i=1); B3 = 2|+₃⟩⟨+₃| - I where |+₃⟩ = (|00⟩+|01⟩+|10⟩)/√3.
    (let E00 := (a00 ^ 2 - a01 ^ 2 - a02 ^ 2) - (a10 ^ 2 - a11 ^ 2 - a12 ^ 2)
     let E01 := (2 * ((a00 + a01 + a02) / sqrt 3) ^ 2 - (a00 ^ 2 + a01 ^ 2 + a02 ^ 2)) -
                (2 * ((a10 + a11 + a12) / sqrt 3) ^ 2 - (a10 ^ 2 + a11 ^ 2 + a12 ^ 2))
     let E10 := 2 * (a00 * a10 - a01 * a11 - a02 * a12)
     let E11 := 2 * (2 * ((a00 + a01 + a02) / sqrt 3) * ((a10 + a11 + a12) / sqrt 3) -
                     (a00 * a10 + a01 * a11 + a02 * a12))
     E00 = 1 / sqrt 3 ∧
     E01 = 1 / sqrt 3 ∧
     E10 = sqrt 2 / sqrt 3 ∧
     E11 = -(sqrt 2 / sqrt 3) ∧
     E00 + E01 + E10 - E11 = 2 * (1 + sqrt 2) / sqrt 3) := by
  have hsqrt2_pos : (0 : ℝ) < sqrt 2 := sqrt_pos.mpr (by norm_num)
  have hsqrt3_pos : (0 : ℝ) < sqrt 3 := sqrt_pos.mpr (by norm_num)
  have hsq2 : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hsq3 : sqrt 3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h3_gt : sqrt 3 < 3 := by
    rw [sqrt_lt' (by norm_num)]; norm_num
  have hc_sq : sqrt ((3 + sqrt 3) / 6) ^ 2 = (3 + sqrt 3) / 6 := sq_sqrt (by positivity)
  have hs_sq : sqrt ((3 - sqrt 3) / 6) ^ 2 = (3 - sqrt 3) / 6 := sq_sqrt (by linarith)
  have hcs : sqrt ((3 + sqrt 3) / 6) * sqrt ((3 - sqrt 3) / 6) = sqrt 2 / (2 * sqrt 3) := by
    rw [← sqrt_mul (by positivity)]
    have hprod : (3 + sqrt 3) / 6 * ((3 - sqrt 3) / 6) = (sqrt 2 / (2 * sqrt 3)) ^ 2 := by
      rw [div_pow, mul_pow, hsq2, hsq3]
      nlinarith [hsq3]
    rw [hprod, sqrt_sq (by positivity)]
  dsimp only
  have h1 : sqrt ((3 + sqrt 3) / 6) ^ 2 + sqrt ((3 - sqrt 3) / 6) ^ 2 = 1 := by
    rw [hc_sq, hs_sq]; ring
  have h2 : sqrt ((3 + sqrt 3) / 6) ^ 2 - sqrt ((3 - sqrt 3) / 6) ^ 2 = 1 / sqrt 3 := by
    rw [hc_sq, hs_sq]
    field_simp [hsqrt3_pos.ne']
    nlinarith [hsq3]
  have h3 : 2 * sqrt ((3 + sqrt 3) / 6) * sqrt ((3 - sqrt 3) / 6) = sqrt 2 / sqrt 3 := by
    rw [mul_assoc, hcs]
    field_simp [hsqrt3_pos.ne']
  have hnorm : (sqrt ((3 + sqrt 3) / 6) / sqrt 2) ^ 2 + (sqrt ((3 - sqrt 3) / 6) / 2) ^ 2 +
      (sqrt ((3 - sqrt 3) / 6) / 2) ^ 2 + (sqrt ((3 - sqrt 3) / 6) / sqrt 2) ^ 2 +
      (-sqrt ((3 + sqrt 3) / 6) / 2) ^ 2 + (-sqrt ((3 + sqrt 3) / 6) / 2) ^ 2 = 1 := by
    simp only [div_pow, neg_sq]
    rw [hc_sq, hs_sq, hsq2]
    ring
  have hE00 : ((sqrt ((3 + sqrt 3) / 6) / sqrt 2) ^ 2 - (sqrt ((3 - sqrt 3) / 6) / 2) ^ 2 -
      (sqrt ((3 - sqrt 3) / 6) / 2) ^ 2) -
      ((sqrt ((3 - sqrt 3) / 6) / sqrt 2) ^ 2 - (-sqrt ((3 + sqrt 3) / 6) / 2) ^ 2 -
      (-sqrt ((3 + sqrt 3) / 6) / 2) ^ 2) = 1 / sqrt 3 := by
    simp only [div_pow, neg_sq]
    rw [hc_sq, hs_sq, hsq2]
    field_simp [hsqrt3_pos.ne']
    nlinarith [hsq3]
  have hE01 : (2 * ((sqrt ((3 + sqrt 3) / 6) / sqrt 2 + sqrt ((3 - sqrt 3) / 6) / 2 +
        sqrt ((3 - sqrt 3) / 6) / 2) / sqrt 3) ^ 2 -
        ((sqrt ((3 + sqrt 3) / 6) / sqrt 2) ^ 2 + (sqrt ((3 - sqrt 3) / 6) / 2) ^ 2 +
        (sqrt ((3 - sqrt 3) / 6) / 2) ^ 2)) -
      (2 * ((sqrt ((3 - sqrt 3) / 6) / sqrt 2 + -sqrt ((3 + sqrt 3) / 6) / 2 +
        -sqrt ((3 + sqrt 3) / 6) / 2) / sqrt 3) ^ 2 -
        ((sqrt ((3 - sqrt 3) / 6) / sqrt 2) ^ 2 + (-sqrt ((3 + sqrt 3) / 6) / 2) ^ 2 +
        (-sqrt ((3 + sqrt 3) / 6) / 2) ^ 2)) = 1 / sqrt 3 := by
    set c := sqrt ((3 + sqrt 3) / 6)
    set s := sqrt ((3 - sqrt 3) / 6)
    have halg : (2 * ((c / sqrt 2 + s / 2 + s / 2) / sqrt 3) ^ 2 -
        ((c / sqrt 2) ^ 2 + (s / 2) ^ 2 + (s / 2) ^ 2)) -
      (2 * ((s / sqrt 2 + -c / 2 + -c / 2) / sqrt 3) ^ 2 -
        ((s / sqrt 2) ^ 2 + (-c / 2) ^ 2 + (-c / 2) ^ 2)) =
        (1 / 3) * (s ^ 2 - c ^ 2) + (4 / (3 * sqrt 2)) * (2 * c * s) := by
      field_simp [hsqrt2_pos.ne', hsqrt3_pos.ne']
      ring_nf
      rw [hsq2, hsq3]
      ring
    rw [halg, show s ^ 2 - c ^ 2 = -(c ^ 2 - s ^ 2) by ring, h2, h3]
    field_simp [hsqrt2_pos.ne', hsqrt3_pos.ne']
    ring
  have hE10 : 2 * (sqrt ((3 + sqrt 3) / 6) / sqrt 2 * (sqrt ((3 - sqrt 3) / 6) / sqrt 2) -
      sqrt ((3 - sqrt 3) / 6) / 2 * (-sqrt ((3 + sqrt 3) / 6) / 2) -
      sqrt ((3 - sqrt 3) / 6) / 2 * (-sqrt ((3 + sqrt 3) / 6) / 2)) = sqrt 2 / sqrt 3 := by
    set c := sqrt ((3 + sqrt 3) / 6)
    set s := sqrt ((3 - sqrt 3) / 6)
    have halg : 2 * (c / sqrt 2 * (s / sqrt 2) - s / 2 * (-c / 2) - s / 2 * (-c / 2)) =
        2 * c * s := by
      field_simp [hsqrt2_pos.ne']
      ring_nf
      rw [hsq2]
      ring
    rw [halg, h3]
  have hE11 : 2 * (2 * ((sqrt ((3 + sqrt 3) / 6) / sqrt 2 + sqrt ((3 - sqrt 3) / 6) / 2 +
        sqrt ((3 - sqrt 3) / 6) / 2) / sqrt 3) *
        ((sqrt ((3 - sqrt 3) / 6) / sqrt 2 + -sqrt ((3 + sqrt 3) / 6) / 2 +
        -sqrt ((3 + sqrt 3) / 6) / 2) / sqrt 3) -
      (sqrt ((3 + sqrt 3) / 6) / sqrt 2 * (sqrt ((3 - sqrt 3) / 6) / sqrt 2) +
        sqrt ((3 - sqrt 3) / 6) / 2 * (-sqrt ((3 + sqrt 3) / 6) / 2) +
        sqrt ((3 - sqrt 3) / 6) / 2 * (-sqrt ((3 + sqrt 3) / 6) / 2))) = -(sqrt 2 / sqrt 3) := by
    set c := sqrt ((3 + sqrt 3) / 6)
    set s := sqrt ((3 - sqrt 3) / 6)
    have halg : 2 * (2 * ((c / sqrt 2 + s / 2 + s / 2) / sqrt 3) *
        ((s / sqrt 2 + -c / 2 + -c / 2) / sqrt 3) -
      (c / sqrt 2 * (s / sqrt 2) + s / 2 * (-c / 2) + s / 2 * (-c / 2))) =
      -(2 * sqrt 2 / 3) * (c ^ 2 - s ^ 2) - (1 / 3) * (2 * c * s) := by
      have hcube2 : sqrt 2 ^ 3 = 2 * sqrt 2 := by rw [pow_succ, hsq2]
      field_simp [hsqrt2_pos.ne', hsqrt3_pos.ne']
      ring_nf
      rw [hcube2, hsq2, hsq3]
      ring
    rw [halg, h2, h3]
    field_simp [hsqrt3_pos.ne']
    ring
  refine ⟨⟨h1, h2, h3⟩, hnorm, hE00, hE01, hE10, hE11, ?_⟩
  rw [hE00, hE01, hE10, hE11]
  ring

/-! ### 5. Sublattice noncommutativity dichotomy (`N ≡ 2 (mod 4)` vs. `4 ∣ N`) -/

/-- Even-sublattice projector `P₂` on `ℂ^{2k}`: diagonal indicator of even site `m % 2 = 0`. -/
def evenSublatticeProj (k : ℕ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
  Matrix.of fun i j => if i = j ∧ i.val % 2 = 0 then 1 else 0

/-- Half-turn involution `T_{1/2}` on `ℂ^{2k}`: cyclic shift `m ↦ (m + k) mod 2k`. -/
def halfTurnMat (k : ℕ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
  Matrix.of fun i j => if i.val = (j.val + k) % (2 * k) then 1 else 0

/-- Fourier `mod 2` parity projector `R₂ = (I + T_{1/2}) / 2` on `ℂ^{2k}`. -/
noncomputable def fourierMod2Proj (k : ℕ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
  (1 / 2 : ℝ) • ((1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) + halfTurnMat k)

/-- Sharp `mod 2` sublattice noncommutativity dichotomy between the null-free even branch
`N = 2k ≡ 2 (mod 4)` (`k` odd) and the null-containing multiples of 4 (`4 ∣ N`, `k` even):
1. When `k` is odd (`N ≡ 2 (mod 4)`), the commutator `[P₂, R₂]` is nonzero with exact matrix
   entry `([P₂, R₂])_{k, 0} = -1/2 ≠ 0` (i.e. `[P₂, R₂] |0⟩ = -(1/2) |k⟩`).
2. When `k` is even (`4 ∣ N`), the half-turn preserves site parity and `[P₂, R₂] = 0`. -/
theorem sublattice_mod2_commutator_dichotomy {k : ℕ} (hk : 0 < k) :
    (Odd k →
      let P2 := evenSublatticeProj k
      let R2 := fourierMod2Proj k
      (P2 * R2 - R2 * P2) ⟨k, by omega⟩ ⟨0, by omega⟩ = -(1 / 2 : ℝ) ∧
      P2 * R2 ≠ R2 * P2) ∧
    (Even k →
      let P2 := evenSublatticeProj k
      let R2 := fourierMod2Proj k
      P2 * R2 = R2 * P2) := by
  constructor
  · intro hodd
    have hk_mod : k % 2 = 1 := Nat.odd_iff.mp hodd
    have hPR : (evenSublatticeProj k * fourierMod2Proj k) ⟨k, by omega⟩ ⟨0, by omega⟩ = 0 := by
      simp only [Matrix.mul_apply, evenSublatticeProj, fourierMod2Proj, Matrix.smul_apply,
        Matrix.add_apply, Matrix.of_apply, hk_mod, one_ne_zero, and_false, ite_false, zero_mul,
        Finset.sum_const_zero]
    have hRP : (fourierMod2Proj k * evenSublatticeProj k) ⟨k, by omega⟩ ⟨0, by omega⟩ = 1 / 2 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * k))]
      · simp only [evenSublatticeProj, fourierMod2Proj, halfTurnMat, Matrix.smul_apply,
          Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
        have hne : (⟨k, by omega⟩ : Fin (2 * k)) ≠ ⟨0, by omega⟩ := by
          intro h; have hval := congrArg Fin.val h; dsimp only at hval; omega
        have hmod : k % (2 * k) = k := Nat.mod_eq_of_lt (by omega)
        simp [hne, hmod]
      · intro b _ hb
        simp only [evenSublatticeProj, Matrix.of_apply]
        have : b ≠ ⟨0, by omega⟩ := hb
        simp [this]
      · simp
    have hentry : (evenSublatticeProj k * fourierMod2Proj k -
        fourierMod2Proj k * evenSublatticeProj k) ⟨k, by omega⟩ ⟨0, by omega⟩ = -(1 / 2 : ℝ) := by
      simp only [Matrix.sub_apply, hPR, hRP]; ring
    refine ⟨hentry, ?_⟩
    intro heq
    have := congrArg (fun M : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ =>
      M ⟨k, by omega⟩ ⟨0, by omega⟩) heq
    linarith
  · intro heven
    obtain ⟨m, rfl⟩ := heven
    have hcomm_T : evenSublatticeProj (m + m) * halfTurnMat (m + m) =
        halfTurnMat (m + m) * evenSublatticeProj (m + m) := by
      ext i j
      rw [Matrix.mul_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
      · simp only [evenSublatticeProj, halfTurnMat, Matrix.of_apply, true_and]
        by_cases hshift : i.val = (j.val + (m + m)) % (2 * (m + m))
        · have hpar : ((j.val + (m + m)) % (2 * (m + m))) % 2 = j.val % 2 := by
            have h2 : 2 ∣ 2 * (m + m) := dvd_mul_right 2 _
            rw [Nat.mod_mod_of_dvd _ h2]
            omega
          simp [hshift, hpar]
        · simp [hshift]
      · intro b _ hb
        simp [evenSublatticeProj, hb]
      · simp
      · intro b _ hb
        simp [evenSublatticeProj, Ne.symm hb]
      · simp
    dsimp only
    unfold fourierMod2Proj
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, Matrix.one_mul, hcomm_T]

/-! ### 6. Controlled-`Z₆` decomposition, `Y`-basis readout, polarity inversion, and thresholds -/

/-- Exact three-gate factorization of `U_{Z₆}` on all six logical CRT states
`m ≡ 3 i + 2 j (mod 6)`: `CZ(anc, q₀) · CP(2π/3)(anc, q₂) · CP(4π/3)(anc, q₁)` applies the exact
clock phase `exp(i 2 π m / 6)` for every `(i, j) ∈ {0, 1} × {0, 1, 2}` encoded as `|q₀, q₁ q₂⟩`. -/
theorem controlled_z6_three_gate_decomposition :
    ∀ (i : Fin 2) (j : Fin 3),
      let q0 : ℕ := i.val
      let q1 : ℕ := if j.val = 2 then 1 else 0
      let q2 : ℕ := if j.val = 1 then 1 else 0
      let m : ℕ := (3 * i.val + 2 * j.val) % 6
      Complex.exp (Complex.I * (π * (q0 : ℝ))) *
      Complex.exp (Complex.I * (2 * π / 3 * (q2 : ℝ))) *
      Complex.exp (Complex.I * (4 * π / 3 * (q1 : ℝ))) =
      Complex.exp (Complex.I * (2 * π * (m : ℝ) / 6)) := by
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp only
  · simp
  · rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  · rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  · rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  · rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  · rw [← Complex.exp_add, ← Complex.exp_add]
    simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
      show (3 * 1 + 2 * 2) % 6 = 1 by decide]
    have hdiff : Complex.I * (π * ((1 : ℕ) : ℝ)) + Complex.I * (2 * π / 3 * ((0 : ℕ) : ℝ)) +
        Complex.I * (4 * π / 3 * ((1 : ℕ) : ℝ)) =
        Complex.I * (2 * π * ((1 : ℕ) : ℝ) / 6) + 2 * π * Complex.I := by
      push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Exact single-qubit basis-rotation identities for transverse `Y` readout:
applying `S†` followed by `H` (the unitary product `H S†`) maps `Z` to `Y` in the Heisenberg
picture: `(H S†)† Z (H S†) = Y`. Conversely, applying `H` followed by `S†` (`S† H`) yields
`(S† H)† Z (S† H) = X`. -/
theorem ancilla_y_basis_readout_gate_order :
    let H : Matrix (Fin 2) (Fin 2) ℂ := (1 / (sqrt 2 : ℂ)) • !![1, 1; 1, -1]
    let Sdag : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -Complex.I]
    let Z : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let Y : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
    (H * Sdag)ᴴ * Z * (H * Sdag) = Y ∧
    (Sdag * H)ᴴ * Z * (Sdag * H) = X := by
  have hsq2 : ((sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    norm_cast
    exact sq_sqrt (by norm_num)
  have hcc : star (1 / ((sqrt 2 : ℝ) : ℂ)) * (1 / ((sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
    have hne : ((sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    rw [star_div₀, star_one, Complex.star_def, Complex.conj_ofReal]
    field_simp [hne]
    exact hsq2.symm
  dsimp only
  set c : ℂ := 1 / ((sqrt 2 : ℝ) : ℂ)
  set H0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]
  set Sdag : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -Complex.I]
  set Z : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
  constructor
  · have hfac : (c • H0 * Sdag)ᴴ * Z * (c • H0 * Sdag) =
        (star c * c) • ((H0 * Sdag)ᴴ * Z * (H0 * Sdag)) := by
      rw [Matrix.smul_mul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul]
    rw [hfac, hcc]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H0, Sdag, Z, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
      ring
  · have hfac : (Sdag * (c • H0))ᴴ * Z * (Sdag * (c • H0)) =
        (star c * c) • ((Sdag * H0)ᴴ * Z * (Sdag * H0)) := by
      rw [Matrix.mul_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul]
    rw [hfac, hcc]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H0, Sdag, Z, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
      ring

/-- Exact polarity-inversion self-check on the `N = 6` ring: flipping `q₀` (`i ↦ 1 - i`) shifts
every site `m ≡ 3 i + 2 j (mod 6)` by `+3 (mod 6)` (`A₆ = X₆³`), inverting the signed-time
eigenvalue `Ω_m = cos(2 π m / 6) ↦ -Ω_m` and strictly complementing the `X = +1` outcome
probability `(1 + Ω_m) / 2 ↦ 1 - (1 + Ω_m) / 2 ∈ [0, 1]`. -/
theorem n6_polarity_inversion_self_check :
    (∀ (i : Fin 2) (j : Fin 3),
      (3 * (1 - i.val) + 2 * j.val) % 6 = ((3 * i.val + 2 * j.val) % 6 + 3) % 6) ∧
    (∀ m : ℕ,
      let Om := cos (2 * π * (m : ℝ) / 6)
      cos (2 * π * ((m + 3 : ℕ) : ℝ) / 6) = -Om ∧
      (1 + (-Om)) / 2 = 1 - (1 + Om) / 2 ∧
      0 ≤ (1 + Om) / 2 ∧ (1 + Om) / 2 ≤ 1) := by
  refine ⟨?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro m
    dsimp only
    have hshift : 2 * π * ((m + 3 : ℕ) : ℝ) / 6 = 2 * π * (m : ℝ) / 6 + π := by
      push_cast; ring
    have hcos : cos (2 * π * ((m + 3 : ℕ) : ℝ) / 6) = -cos (2 * π * (m : ℝ) / 6) := by
      rw [hshift, cos_add_pi]
    have hlo := neg_one_le_cos (2 * π * (m : ℝ) / 6)
    have hhi := cos_le_one (2 * π * (m : ℝ) / 6)
    exact ⟨hcos, by ring, by linarith, by linarith⟩

/-- Exact CHSH visibility threshold `V_crit = 2 / M₆ = √3 (√2 - 1)` and two-qubit gate-fidelity
threshold for `n_{2q} = 6`, `V_ro = 0.95`:
- `V_crit = √3 / (1 + √2) = √3 (√2 - 1) ∈ (0.717438, 0.717440)`,
- `0.95 × 0.954⁶ < V_crit < 0.95 × 0.955⁶`. -/
theorem chsh_visibility_and_gate_fidelity_threshold :
    let M6 : ℝ := 2 * (1 + sqrt 2) / sqrt 3
    let Vcrit : ℝ := 2 / M6
    Vcrit = sqrt 3 / (1 + sqrt 2) ∧
    Vcrit = sqrt 3 * (sqrt 2 - 1) ∧
    (0.717438 : ℝ) < Vcrit ∧ Vcrit < 0.717440 ∧
    (0.95 : ℝ) * (0.954 : ℝ) ^ 6 < Vcrit ∧ Vcrit < (0.95 : ℝ) * (0.955 : ℝ) ^ 6 := by
  have hsqrt2_pos : (0 : ℝ) < sqrt 2 := sqrt_pos.mpr (by norm_num)
  have hsqrt3_pos : (0 : ℝ) < sqrt 3 := sqrt_pos.mpr (by norm_num)
  have hsq2 : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h2_lo : (1.4142135 : ℝ) < sqrt 2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h2_hi : sqrt 2 < (1.4142136 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have h3_lo : (1.7320508 : ℝ) < sqrt 3 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h3_hi : sqrt 3 < (1.7320509 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have h1 : 2 / (2 * (1 + sqrt 2) / sqrt 3) = sqrt 3 / (1 + sqrt 2) := by
    field_simp [hsqrt3_pos.ne', (by linarith : 1 + sqrt 2 ≠ 0)]
  have h2 : sqrt 3 / (1 + sqrt 2) = sqrt 3 * (sqrt 2 - 1) := by
    rw [div_eq_iff (by linarith : 1 + sqrt 2 ≠ 0)]
    nlinarith [hsq2]
  have hlo : (0.717438 : ℝ) < sqrt 3 * (sqrt 2 - 1) := by nlinarith
  have hhi : sqrt 3 * (sqrt 2 - 1) < (0.717440 : ℝ) := by nlinarith
  have hf_lo : (0.95 : ℝ) * (0.954 : ℝ) ^ 6 < 0.717438 := by norm_num
  have hf_hi : (0.717440 : ℝ) < (0.95 : ℝ) * (0.955 : ℝ) ^ 6 := by norm_num
  dsimp only
  refine ⟨h1, by rw [h1, h2], ?_, ?_, ?_, ?_⟩
  · rw [h1, h2]; exact hlo
  · rw [h1, h2]; exact hhi
  · rw [h1, h2]; linarith
  · rw [h1, h2]; linarith

/-- Exact single-qubit CPTP readout trace-distance identity and threshold certificate:
for any dephasing visibility `η ∈ [0, 1]`, phase-calibration error `δφ ∈ ℝ`, and ideal transverse
expectation `z ∈ ℂ` with `‖z‖ ≤ 1`,
`D_tr = (1 / 2) ‖η e^{i δφ} z - z‖ = (1 / 2) ‖z‖ √((1 - η)² + 4 η sin²(δφ / 2))`
`≤ (1 / 2) √((1 - η)² + 4 η sin²(δφ / 2))`.
Moreover, whenever `η = exp(-(t_ro / T₂*)²)` with `|t_ro / T₂*| ≤ 0.27` and `|δφ| ≤ 0.07`, the
bound strictly satisfies `D_tr < 0.05`. -/
theorem cptp_readout_trace_distance_bound_and_threshold
    {η δφ : ℝ} {z : ℂ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hz : ‖z‖ ≤ 1) :
    let bound : ℝ := (1 / 2) * sqrt ((1 - η) ^ 2 + 4 * η * sin (δφ / 2) ^ 2)
    (1 / 2 : ℝ) * ‖(η : ℂ) * Complex.exp (Complex.I * δφ) * z - z‖ = ‖z‖ * bound ∧
    (1 / 2 : ℝ) * ‖(η : ℂ) * Complex.exp (Complex.I * δφ) * z - z‖ ≤ bound ∧
    (0.9296 ≤ η → |δφ| ≤ 0.07 → bound < 0.05) := by
  have hrad_nn : 0 ≤ (1 - η) ^ 2 + 4 * η * sin (δφ / 2) ^ 2 := by positivity
  have hnorm_fac : ‖(η : ℂ) * Complex.exp (Complex.I * δφ) - 1‖ =
      sqrt ((1 - η) ^ 2 + 4 * η * sin (δφ / 2) ^ 2) := by
    have hexp_eq : Complex.exp (Complex.I * (δφ : ℂ)) =
        (cos δφ : ℂ) + (sin δφ : ℂ) * Complex.I := by
      rw [mul_comm Complex.I (δφ : ℂ), Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have hre : ((η : ℂ) * Complex.exp (Complex.I * δφ) - 1).re = η * cos δφ - 1 := by
      rw [hexp_eq]
      simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, mul_zero, sub_zero,
        add_zero, zero_mul]
    have him : ((η : ℂ) * Complex.exp (Complex.I * δφ) - 1).im = η * sin δφ := by
      rw [hexp_eq]
      simp only [Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.add_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.one_im, mul_zero, mul_one, zero_mul, add_zero, zero_add, sub_zero]
    rw [Complex.norm_def, Complex.normSq_apply, hre, him]
    apply congrArg Real.sqrt
    have hsc : cos δφ ^ 2 + sin δφ ^ 2 = 1 := cos_sq_add_sin_sq δφ
    have hcos_half : cos δφ = 1 - 2 * sin (δφ / 2) ^ 2 := by
      have h2 := cos_two_mul' (δφ / 2)
      rw [show 2 * (δφ / 2) = δφ by ring] at h2
      have hsc2 := cos_sq_add_sin_sq (δφ / 2)
      linarith
    calc
      (η * cos δφ - 1) * (η * cos δφ - 1) + η * sin δφ * (η * sin δφ)
          = η ^ 2 * (cos δφ ^ 2 + sin δφ ^ 2) - 2 * η * cos δφ + 1 := by ring
      _ = η ^ 2 * 1 - 2 * η * (1 - 2 * sin (δφ / 2) ^ 2) + 1 := by rw [hsc, hcos_half]
      _ = (1 - η) ^ 2 + 4 * η * sin (δφ / 2) ^ 2 := by ring
  have heq : (1 / 2 : ℝ) * ‖(η : ℂ) * Complex.exp (Complex.I * δφ) * z - z‖ =
      ‖z‖ * ((1 / 2) * sqrt ((1 - η) ^ 2 + 4 * η * sin (δφ / 2) ^ 2)) := by
    have hfac : (η : ℂ) * Complex.exp (Complex.I * δφ) * z - z =
        ((η : ℂ) * Complex.exp (Complex.I * δφ) - 1) * z := by ring
    rw [hfac, norm_mul, hnorm_fac]
    ring
  dsimp only
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    have hbound_nn : 0 ≤ (1 / 2 : ℝ) * sqrt ((1 - η) ^ 2 + 4 * η * sin (δφ / 2) ^ 2) := by
      positivity
    nlinarith
  · intro hη_lo hφ_hi
    have hsin_le : |sin (δφ / 2)| ≤ |δφ / 2| := abs_sin_le_abs
    have hsin_sq : sin (δφ / 2) ^ 2 ≤ (0.035 : ℝ) ^ 2 := by
      have hhalf : |δφ / 2| ≤ 0.035 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have habs : |sin (δφ / 2)| ≤ 0.035 := le_trans hsin_le hhalf
      have hsq : |sin (δφ / 2)| ^ 2 ≤ (0.035 : ℝ) ^ 2 := by nlinarith [abs_nonneg (sin (δφ / 2))]
      simpa [sq_abs] using hsq
    have h1m : (1 - η) ^ 2 ≤ (0.0704 : ℝ) ^ 2 := by nlinarith
    have hrad_lt : (1 - η) ^ 2 + 4 * η * sin (δφ / 2) ^ 2 < (0.1 : ℝ) ^ 2 := by nlinarith
    have hsqrt_lt : sqrt ((1 - η) ^ 2 + 4 * η * sin (δφ / 2) ^ 2) < 0.1 := by
      rw [sqrt_lt' (by norm_num)]
      exact hrad_lt
    linarith

/-- Gaussian dephasing lower bound at `t_ro / T₂* ≤ 0.27`:
`exp(-(t_ro / T₂*)²) ≥ exp(-0.0729) > 0.9296`, linking directly to
`cptp_readout_trace_distance_bound_and_threshold`. -/
theorem gaussian_dephasing_at_027 {x : ℝ} (hx : |x| ≤ 0.27) :
    (0.9296 : ℝ) < exp (-(x ^ 2)) ∧ exp (-(x ^ 2)) ≤ 1 := by
  have hx2 : x ^ 2 ≤ 0.0729 := by
    have h : |x| ^ 2 ≤ (0.27 : ℝ) ^ 2 := by nlinarith [abs_nonneg x]
    rw [sq_abs] at h
    linarith
  have hle1 : exp (-(x ^ 2)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have harg : (-0.0729 : ℝ) ≤ -(x ^ 2) := by linarith
  have hmono : exp (-0.0729) ≤ exp (-(x ^ 2)) := exp_le_exp.mpr harg
  -- Use 32 substeps of `1 + u ≤ exp u`: `(1 - 0.0729 / 32)^32 > 0.9296`.
  have hstep : (1 - 0.0729 / 32 : ℝ) ≤ exp (-0.0729 / 32) := by
    linarith [add_one_le_exp (-0.0729 / 32 : ℝ)]
  have hpow : (1 - 0.0729 / 32 : ℝ) ^ 32 ≤ (exp (-0.0729 / 32)) ^ 32 :=
    pow_le_pow_left₀ (by norm_num) hstep 32
  have hexp32 : (exp (-0.0729 / 32)) ^ 32 = exp (-0.0729) := by
    rw [← exp_nat_mul]
    congr 1
    norm_num
  have hnum : (0.9296 : ℝ) < (1 - 0.0729 / 32 : ℝ) ^ 32 := by norm_num
  exact ⟨by linarith [hnum, hpow, hexp32, hmono], hle1⟩

end DoubleSpacetimeTheory
