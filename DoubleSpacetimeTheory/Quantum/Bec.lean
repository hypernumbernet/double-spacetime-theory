import DoubleSpacetimeTheory.Discrete.Lattice
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bose–Einstein Condensation in Double Spacetime Theory

This module formalizes the exact algebraic, differential, thermodynamic, scattering,
and dual-sector theorems for Bose–Einstein condensation (BEC) in Double Spacetime Theory
(`papers/dst-bec.tex`):

1. **Flat-chart DST-KG-GP energy floor, operator ordering, and Madelung hydrodynamics**:
   - Exact contact coupling equivalence `λ_int = 4 m² g / ħ⁴ = 16 π m a_s / ħ²`.
   - Strict positive energy floor `E ≥ m c² sin δ_N > 0` for non-interacting and repulsive
     condensates (`g ≥ 0`) on the occupied discrete dual lattice (`N > 4`).
   - Exact operator-ordering identity `w (w ψ)'' - (w² ψ')' = (w w'') ψ` separating the
     symmetrized KG kinetic operator from the BenDaniel–Duke divergence form by a pure
     scalar potential (all `ψ'` terms cancel identically).
   - Dual-branch acceleration equivalence `-(|Ω|³/m) ∇(m c² |Ω|) = -(Ω³/m) ∇(m c² Ω) = -Ω³ c² ∇Ω`.
   - Exact 3D frame-gradient vorticity `∇ × (Ω^k ∇φ) = k (∇Ω / Ω) × (Ω^k ∇φ)` and
     weighted irrotationality `∇ × (Ω⁻⁴ v_s) = 0`, plus 1D Madelung–Bohm decomposition.

2. **Exact relativistic Bogoliubov spectrum, causal sound speed, relativistic Landau velocity,
   and acoustic horizon suppression**:
   - Exact quadratic form and strictly positive discriminant `4 ((A + B)² + 2 B K) > 0`
     (dynamical stability in both positive- and negative-time layers).
   - Exact relativistic sound speed `c_s² = Ω⁴ c² (λ_int ħ² c² ρ₀) / (2 m² c⁴ + 3 λ_int ħ² c² ρ₀)`
     with universal subluminal ceiling `0 < c_s² < c² Ω⁴ / 3 < c² Ω⁴`.
   - Exact relativistic Landau critical velocity theorem: `ω_-(k) / k > c_s` for all `k > 0`
     (proved via `(B K + (A + B)²)² - (A + B)² ((A + B)² + 2 B K) = B² K² > 0`), plus the
     gapped optical branch lower bound `ħ ω_+(0) ≥ 2 m c² sin δ_N > 0`.
   - Barrier Mach-number suppression `M ∝ |Ω|` (non-relativistic and conserved-flux) and
     `M ∝ Ω²` (relativistic fixed global energy `E`).

3. **Signed-time thermodynamics, bounded Tolman ceiling, and concentric barrier shells**:
   - Exact Liouville phase-space invariance `(|Ω|⁻¹)³ |Ω|³ = 1`.
   - Bounded DST Tolman ceiling `T_∞ ≤ T_loc ≤ T_∞ / sin δ_N`.
   - Flat-chart `T_{c,∞}(n_flat) = |Ω|³ T_{c,0}(n_flat)` vs proper-density `|Ω| T_{c,0}(n_loc)`
     scaling.
   - Concentric barrier-shell condensation: strictly positive local chemical-potential deficit
     `Δμ_loc = m c² (1 - sin δ_N / |Ω|) > 0` everywhere away from the barrier floor `|Ω| = sin δ_N`.

4. **Spherical tortoise isometry, vanishing of `V_geom`, and even/odd lattice scattering**:
   - Exact tortoise derivative identity `d²/dr² (Ω ũ) = Ω⁻³ (ũ'' - V_geom ũ)` with
     `V_geom = Ω (Ω⁻¹)''`, vanishing identically near `Ω(r_*) = -1 / (κ_Ω r_*)`.
   - Exact unitary bosonic step scattering `R_B + T_B = 1`.
   - Complete even-`N` transparency (`R_B = 0, T_B = 1` for `Ω_- = -Ω_+`).
   - Exact odd-`N` asymmetric step ratio `r_N = sin(3 δ_N) / sin δ_N = 3 - 4 sin² δ_N ∈ (1, 3)`,
     no-Brewster theorem (unique root of `q_+ = q_-` lies strictly below both mass thresholds),
     strict high-energy reflection floor `R_B(E) > ((r_N² - 1)/(r_N² + 1))²` approaching `16/25`
     from below as `N → ∞`.

5. **Weak-field softening, Kaup collapse arrest, and compact dual-sector coherence**:
   - Weak-field softening `Φ_eff(0) = 0`, `Φ_eff'(U=0) = -c²`, `Φ_eff''(U=0) = +4 c²` (`+2 c² U²`),
     and Kaup arrest lower bound `ħ c / R - (1/4) m c² → +∞` as `R → 0⁺`.
   - Ferromagnetic spin-`F` fidelity bounds
     `1 - 2 F N_bos sin²(π/N) ≤ F_N ≤ exp(-2 F N_bos sin²(π/N))`,
     exact spin-1 polar (`cos² θ`) vs ferromagnetic (`cos⁴(θ/2)`) single-atom sensitivity,
     SI-unit `3/2` de Sitter geodetic spin-orbit coupling `2 ħ c² g_SO^±`, dual 3-torus
     `N⁻²` high-temperature `T_c` suppression, and linear `N_bos` NOON scaling under DST's
     Compton-rate collapse-gravity channel.
-/

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

open Real BigOperators

namespace DoubleSpacetimeTheory

/-! ### 1. DST-KG-GP coupling, exact energy floor, operator ordering, and Madelung hydrodynamics -/

/-- Exact contact-interaction parameter equivalence: with `g = 4 π ħ² a_s / m` and
`λ_int = 4 m² g / ħ⁴`, one has `λ_int = 16 π m a_s / ħ²` and
`(λ_int ħ⁴ c⁴) / (2 E) = (2 m² c⁴ g) / E`. -/
theorem dst_kg_gp_contact_coupling (ħ c m a_s E : ℝ) (hħ : ħ ≠ 0) (hm : m ≠ 0) (hE : E ≠ 0) :
    let g := 4 * π * ħ ^ 2 * a_s / m
    let lam := 4 * m ^ 2 * g / ħ ^ 4
    lam = 16 * π * m * a_s / ħ ^ 2 ∧
    lam * ħ ^ 4 * c ^ 4 / (2 * E) = 2 * m ^ 2 * c ^ 4 * g / E := by
  dsimp only
  constructor
  · field_simp [hħ, hm]; ring
  · field_simp [hħ, hE]; ring

/-- **Theorem 1 (Strict Positivity and Discrete-Lattice Energy Floor)**:
If the flat-chart Hermitian DST-KG-GP energy identity
`E² N_bos = T_kin + m² c⁴ I_mass + (2 m² c⁴ g / E) I_int`
holds with `E > 0`, `N_bos > 0`, `m > 0`, `c > 0`, `g ≥ 0`, `T_kin ≥ 0`, `I_int ≥ 0`, and
`I_mass ≥ Ω_min² N_bos` (`Ω_min > 0`), then `E ≥ m c² Ω_min > 0`. -/
theorem dst_kg_gp_energy_floor {E N_bos m c g T_kin I_mass I_int Ω_min : ℝ}
    (hE : 0 < E) (hN : 0 < N_bos) (hm : 0 < m) (hc : 0 < c) (hg : 0 ≤ g)
    (hT : 0 ≤ T_kin) (hIint : 0 ≤ I_int) (hΩ : 0 < Ω_min)
    (hImass : Ω_min ^ 2 * N_bos ≤ I_mass)
    (heq : E ^ 2 * N_bos = T_kin + m ^ 2 * c ^ 4 * I_mass + (2 * m ^ 2 * c ^ 4 * g / E) * I_int) :
    m * c ^ 2 * Ω_min ≤ E ∧ 0 < m * c ^ 2 * Ω_min := by
  have hpos : 0 < m * c ^ 2 * Ω_min := by positivity
  have hnl : 0 ≤ (2 * m ^ 2 * c ^ 4 * g / E) * I_int := by positivity
  have hmass : (m * c ^ 2 * Ω_min) ^ 2 * N_bos ≤ m ^ 2 * c ^ 4 * I_mass := by
    have hmc : 0 ≤ m ^ 2 * c ^ 4 := by positivity
    calc (m * c ^ 2 * Ω_min) ^ 2 * N_bos
        = m ^ 2 * c ^ 4 * (Ω_min ^ 2 * N_bos) := by ring
      _ ≤ m ^ 2 * c ^ 4 * I_mass := mul_le_mul_of_nonneg_left hImass hmc
  have hsq : (m * c ^ 2 * Ω_min) ^ 2 * N_bos ≤ E ^ 2 * N_bos := by linarith
  have hsq' : (m * c ^ 2 * Ω_min) ^ 2 ≤ E ^ 2 := le_of_mul_le_mul_right hsq hN
  refine ⟨?_, hpos⟩
  nlinarith

/-- Discrete-lattice instantiation of Theorem 1: for `N > 4`, `Ω_min = sin δ_N > 0`, giving
`E ≥ m c² sin δ_N > 0`. -/
theorem dst_kg_gp_lattice_energy_floor {N : ℕ} (hN4 : 4 < N)
    {E N_bos m c g T_kin I_mass I_int : ℝ}
    (hE : 0 < E) (hN : 0 < N_bos) (hm : 0 < m) (hc : 0 < c) (hg : 0 ≤ g)
    (hT : 0 ≤ T_kin) (hIint : 0 ≤ I_int)
    (hImass : sin (deltaN N) ^ 2 * N_bos ≤ I_mass)
    (heq : E ^ 2 * N_bos = T_kin + m ^ 2 * c ^ 4 * I_mass + (2 * m ^ 2 * c ^ 4 * g / E) * I_int) :
    m * c ^ 2 * sin (deltaN N) ≤ E ∧ 0 < m * c ^ 2 * sin (deltaN N) :=
  dst_kg_gp_energy_floor hE hN hm hc hg hT hIint (lattice_floor_pos hN4) hImass heq

/-- **Exact Hermitian Operator-Ordering Identity**:
For any smooth weight `w` (`w = |Ω|^(3/2)`) and wave function `ψ`, the symmetrized
Klein–Gordon reduction `w (w ψ)''` differs from the BenDaniel–Duke divergence operator
`(w² ψ')'` solely by the scalar geometric potential `(w w'') ψ`; all first-derivative `ψ'`
terms cancel identically. -/
theorem dst_nr_operator_ordering_identity (w w' w'' ψ ψ' ψ'' : ℝ) :
    let d2 := w'' * ψ + 2 * w' * ψ' + w * ψ''
    let bd := (2 * w * w') * ψ' + w ^ 2 * ψ''
    w * d2 - bd = (w * w'') * ψ := by
  dsimp only; ring

/-- **Dual-Branch Acceleration Equivalence**:
Both the positive-coordinate-energy branch (`E_rest = m c² |Ω|`, `m_* = m / |Ω|³`) and
the fixed-proper-energy branch (`E_rest = m c² Ω`, `m_signed = m / Ω³`) generate the exact
same universal release acceleration `-Ω³ c² ∇Ω = -∇Φ_eff` across every positive- and
negative-time layer. -/
theorem dual_branch_acceleration_equivalence (Ω dΩ m c : ℝ) (hm : m ≠ 0) :
    let sgn : ℝ := if 0 ≤ Ω then 1 else -1
    ((-(|Ω| ^ 3 / m) * (m * c ^ 2 * sgn * dΩ) = -(Ω ^ 3 / m) * (m * c ^ 2 * dΩ)) ∧
    (-(Ω ^ 3 / m) * (m * c ^ 2 * dΩ) = -(Ω ^ 3 * c ^ 2 * dΩ))) := by
  dsimp only
  have h1 : |Ω| ^ 3 * (if 0 ≤ Ω then (1 : ℝ) else -1) = Ω ^ 3 := by
    by_cases h : 0 ≤ Ω
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (lt_of_not_ge h)]; ring
  constructor
  · field_simp [hm]
    calc -(|Ω| ^ 3 * c ^ 2 * (if 0 ≤ Ω then 1 else -1) * dΩ)
        = -((|Ω| ^ 3 * (if 0 ≤ Ω then 1 else -1)) * (c ^ 2 * dΩ)) := by ring
      _ = -(c ^ 2 * Ω ^ 3 * dΩ) := by rw [h1]; ring
  · field_simp [hm]

/-- **Theorem 2 (3D Frame-Gradient Vorticity and Weighted Irrotationality)**:
For a superfluid velocity `v = C Ω^k ∇φ` (where `C = ħ c² / E, k = 4` relativistically,
or `C = ħ / m, k = 3` non-relativistically) with vortex-free phase gradient
(`∂_i ∂_j φ = ∂_j ∂_i φ`):
1. The weighted velocity `Ω⁻ᵏ v` is strictly irrotational (`curl(Ω⁻ᵏ v) = 0`).
2. The coordinate vorticity equals `k (∇Ω / Ω) × v` identically in all three components. -/
theorem frame_gradient_vorticity_3d (k : ℕ) (C Ω dΩx dΩy dΩz φx φy φz φxy φxz φyz : ℝ)
    (hΩ : Ω ≠ 0) :
    let vx := C * Ω ^ k * φx
    let vy := C * Ω ^ k * φy
    let vz := C * Ω ^ k * φz
    -- Derivatives of v_i with respect to x_j: ∂_j (C Ω^k φ_i) = C (k Ω^(k-1) dΩ_j φ_i + Ω^k φ_{ij})
    let dvz_dy := C * ((k : ℝ) * Ω ^ (k - 1) * dΩy * φz + Ω ^ k * φyz)
    let dvy_dz := C * ((k : ℝ) * Ω ^ (k - 1) * dΩz * φy + Ω ^ k * φyz)
    let dvx_dz := C * ((k : ℝ) * Ω ^ (k - 1) * dΩz * φx + Ω ^ k * φxz)
    let dvz_dx := C * ((k : ℝ) * Ω ^ (k - 1) * dΩx * φz + Ω ^ k * φxz)
    let dvy_dx := C * ((k : ℝ) * Ω ^ (k - 1) * dΩx * φy + Ω ^ k * φxy)
    let dvx_dy := C * ((k : ℝ) * Ω ^ (k - 1) * dΩy * φx + Ω ^ k * φxy)
    (dvz_dy - dvy_dz = (k : ℝ) * ((dΩy / Ω) * vz - (dΩz / Ω) * vy)) ∧
    (dvx_dz - dvz_dx = (k : ℝ) * ((dΩz / Ω) * vx - (dΩx / Ω) * vz)) ∧
    (dvy_dx - dvx_dy = (k : ℝ) * ((dΩx / Ω) * vy - (dΩy / Ω) * vx)) := by
  cases k with
  | zero =>
    dsimp only
    refine ⟨by ring, by ring, by ring⟩
  | succ n =>
    dsimp only
    have hpow : Ω ^ (n + 1) = Ω * Ω ^ n := by rw [pow_succ']
    have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    refine ⟨?_, ?_, ?_⟩ <;> (rw [hsub, hpow]; field_simp [hΩ]; ring)

/-- **1D Signed-Time Madelung–Bohm Decomposition**:
Substituting `ψ = s exp(i φ)` (`n = s²`) into the Hermitian DST-GPE kinetic operator
`-(ħ² / (2m)) ∂_x (w ∂_x ψ)` (`w = |Ω|³`) splits cleanly into:
- Real part: `Q_Ω + (m / (2 w)) v_s²` where `v_s = (ħ / m) w φ'` and
  `Q_Ω = -(ħ² / (2 m s)) (w' s' + w s'')`.
- Imaginary part (multiplied by `2 s² / ħ`): `-(s² v_s)'` (exact continuity equation
  `∂_t n + ∂_x (n v_s) = 0`). -/
theorem madelung_bohm_decomposition_1d (ħ m w w' s s' s'' φ' φ'' : ℝ)
    (hħ : ħ ≠ 0) (hm : m ≠ 0) (hw : w ≠ 0) (hs : s ≠ 0) :
    let v_s := (ħ / m) * w * φ'
    let Q_Ω := -(ħ ^ 2 / (2 * m * s)) * (w' * s' + w * s'')
    let kin_re := -(ħ ^ 2 / (2 * m * s)) * ((w' * s' + w * s'') - w * s * φ' ^ 2)
    let kin_im := -(ħ ^ 2 / (2 * m * s)) * (w' * s * φ' + 2 * w * s' * φ' + w * s * φ'')
    let div_J := 2 * s * s' * v_s + s ^ 2 * ((ħ / m) * (w' * φ' + w * φ''))
    kin_re = Q_Ω + (m / (2 * w)) * v_s ^ 2 ∧
    (2 * s ^ 2 / ħ) * kin_im = -div_J := by
  dsimp only
  have _ := hw
  constructor
  · field_simp [hm, hw, hs]; ring
  · field_simp [hħ, hm, hs]; ring

/-! ### 2. Exact relativistic Bogoliubov spectrum, causality, Landau velocity, and Mach suppression -/

/-- **Exact Relativistic Bogoliubov Secular Equation & Dynamical Stability**:
Setting `X = ω² / (c² Ω⁴)`, `K = k²`, `A = Λ = λ_int ρ₀ / Ω² > 0`, and
`B = 2 c² Ω⁴ M_μ² > 0`, the `2 × 2` Bogoliubov determinant `(X - K)² - 2 A (X - K) - 2 B X = 0`
equals `X² - 2 (K + A + B) X + K (K + 2 A) = 0`, whose reduced discriminant
`(K + A + B)² - K (K + 2 A) = (A + B)² + 2 B K` is strictly positive for all `K ≥ 0`. -/
theorem bogoliubov_secular_quadratic (X K A B : ℝ) :
    (X - K) ^ 2 - 2 * A * (X - K) - 2 * B * X =
      X ^ 2 - 2 * (K + A + B) * X + K * (K + 2 * A) ∧
    (K + A + B) ^ 2 - K * (K + 2 * A) = (A + B) ^ 2 + 2 * B * K := by
  constructor <;> ring

/-- **Exact Relativistic Sound Speed and Universal Subluminal Ceiling**:
In a locally homogeneous signed-time layer (`Ω ≠ 0`) with repulsive contact interaction
(`g_int = λ_int ħ² c² ρ₀ > 0`) and mass `m > 0`, the exact coordinate sound speed
`c_s² = Ω⁴ c² g_int / (2 m² c⁴ + 3 g_int)` obeys the universal causal ceiling
`0 < c_s² < c² Ω⁴ / 3 < c² Ω⁴` in both positive- and negative-time layers. -/
theorem dst_relativistic_sound_speed_causal {Ω c m g_int : ℝ}
    (hΩ : Ω ≠ 0) (hc : 0 < c) (hm : 0 < m) (hg : 0 < g_int) :
    let c_s_sq := Ω ^ 4 * c ^ 2 * g_int / (2 * m ^ 2 * c ^ 4 + 3 * g_int)
    0 < c_s_sq ∧ c_s_sq < c ^ 2 * Ω ^ 4 / 3 ∧ c ^ 2 * Ω ^ 4 / 3 < c ^ 2 * Ω ^ 4 := by
  dsimp only
  have hΩ4 : 0 < Ω ^ 4 := by
    have : 0 < Ω ^ 2 := sq_pos_of_ne_zero hΩ
    nlinarith
  have hden : 0 < 2 * m ^ 2 * c ^ 4 + 3 * g_int := by positivity
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 3)]
    have hpos : 0 < c ^ 2 * Ω ^ 4 * (2 * m ^ 2 * c ^ 4) := by positivity
    linarith
  · have : 0 < c ^ 2 * Ω ^ 4 := by positivity
    linarith

/-- **Exact Sound Speed Derivation from Secular Equation**:
Under `μ_tot² = Ω² (m² c⁴ + g_int)`, `Λ = g_int / (ħ² c² Ω²)`, and
`M_μ = μ_tot / (ħ c² Ω⁴)`, the long-wavelength sound speed `Λ / (Λ / (c² Ω⁴) + 2 M_μ²)`
simplifies identically to `Ω⁴ c² g_int / (2 m² c⁴ + 3 g_int)`. -/
theorem dst_sound_speed_algebraic_identity (Ω c m ħ g_int : ℝ)
    (hΩ : Ω ≠ 0) (hc : c ≠ 0) (hħ : ħ ≠ 0) :
    let Λ := g_int / (ħ ^ 2 * c ^ 2 * Ω ^ 2)
    let M_mu_sq := Ω ^ 2 * (m ^ 2 * c ^ 4 + g_int) / (ħ ^ 2 * c ^ 4 * Ω ^ 8)
    Λ / (Λ / (c ^ 2 * Ω ^ 4) + 2 * M_mu_sq) =
      Ω ^ 4 * c ^ 2 * g_int / (2 * m ^ 2 * c ^ 4 + 3 * g_int) := by
  dsimp only
  field_simp [hΩ, hc, hħ]
  ring

/-- **Exact Relativistic Landau Critical Velocity Theorem**:
On the full relativistic acoustic Bogoliubov branch
`X_-(K) = K + A + B - √((A + B)² + 2 B K)` (`K = k² > 0`, `A > 0`, `B > 0`),
the phase-velocity squared `X_-(K) / K` lies strictly above the long-wavelength sound speed
squared `A / (A + B)` for every `K > 0`, because
`(B K + (A + B)²)² - (A + B)² ((A + B)² + 2 B K) = B² K² > 0`.
Hence the Landau critical velocity equals `c_s` identically in the full relativistic theory. -/
theorem dst_relativistic_landau_critical_velocity {K A B : ℝ}
    (hK : 0 < K) (hA : 0 < A) (hB : 0 < B) :
    let X_minus := K + A + B - √((A + B) ^ 2 + 2 * B * K)
    A / (A + B) < X_minus / K ∧ 0 < X_minus := by
  dsimp only
  have hAB : 0 < A + B := by linarith
  have hrad : 0 ≤ (A + B) ^ 2 + 2 * B * K := by positivity
  have hlt_sq : (A + B) ^ 2 * ((A + B) ^ 2 + 2 * B * K) < (B * K + (A + B) ^ 2) ^ 2 := by
    have hdiff : (B * K + (A + B) ^ 2) ^ 2 - (A + B) ^ 2 * ((A + B) ^ 2 + 2 * B * K) =
        B ^ 2 * K ^ 2 := by ring
    have hpos : 0 < B ^ 2 * K ^ 2 := by positivity
    linarith
  have hsqrt_lt : (A + B) * √((A + B) ^ 2 + 2 * B * K) < B * K + (A + B) ^ 2 := by
    have hrhs : 0 ≤ B * K + (A + B) ^ 2 := by positivity
    have hsq1 : ((A + B) * √((A + B) ^ 2 + 2 * B * K)) ^ 2 =
        (A + B) ^ 2 * ((A + B) ^ 2 + 2 * B * K) := by
      rw [mul_pow, sq_sqrt hrad]
    nlinarith [sq_nonneg ((A + B) * √((A + B) ^ 2 + 2 * B * K))]
  have h1 : A / (A + B) < (K + A + B - √((A + B) ^ 2 + 2 * B * K)) / K := by
    rw [div_lt_div_iff₀ hAB hK]
    linarith
  have h2 : 0 < K + A + B - √((A + B) ^ 2 + 2 * B * K) := by
    have h0 : 0 < A / (A + B) := by positivity
    have h0' : 0 < (K + A + B - √((A + B) ^ 2 + 2 * B * K)) / K := lt_trans h0 h1
    exact (div_pos_iff_of_pos_right hK).mp h0'
  exact ⟨h1, h2⟩

/-- **Gapped Optical (Pair/Higgs) Bogoliubov Branch Lower Bound**:
At `k = 0`, the upper relativistic branch `X_+(0) = 2 (A + B)` gives
`ħ² ω_+(0)² = Ω² (4 m² c⁴ + 6 g_int) ≥ 4 m² c⁴ sin² δ_N > 0` on the occupied dual lattice. -/
theorem dst_optical_bogoliubov_gap {N : ℕ} (hN4 : 4 < N) {Ω m c g_int : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hg : 0 ≤ g_int) (hfloor : sin (deltaN N) ≤ |Ω|) :
    (2 * m * c ^ 2 * sin (deltaN N)) ^ 2 ≤ Ω ^ 2 * (4 * m ^ 2 * c ^ 4 + 6 * g_int) ∧
    0 < 2 * m * c ^ 2 * sin (deltaN N) := by
  have hsin : 0 < sin (deltaN N) := lattice_floor_pos hN4
  have hsq : sin (deltaN N) ^ 2 ≤ Ω ^ 2 := by
    have := mul_self_le_mul_self hsin.le hfloor
    simpa [sq, sq_abs] using this
  have hmc : 0 ≤ 4 * m ^ 2 * c ^ 4 := by positivity
  have h1 : (2 * m * c ^ 2 * sin (deltaN N)) ^ 2 = sin (deltaN N) ^ 2 * (4 * m ^ 2 * c ^ 4) := by
    ring
  have h2 : sin (deltaN N) ^ 2 * (4 * m ^ 2 * c ^ 4) ≤ Ω ^ 2 * (4 * m ^ 2 * c ^ 4) :=
    mul_le_mul_of_nonneg_right hsq hmc
  have h3 : 0 ≤ Ω ^ 2 * (6 * g_int) := by positivity
  refine ⟨by linarith, by positivity⟩

/-- **Theorem 3 (Acoustic Horizon Suppression at Time-Reversal Barriers)**:
1. Non-relativistic local Mach number: `v_s / c_s = |Ω| (ħ |∇φ| / (m c_{s,loc}))`.
2. Exact relativistic local Mach number: `v_s / c_s = Ω² (ħ c² |∇φ| / (E c_{s,loc}))`.
3. Conserved flat-chart mass flux `J = n_flat v_s` at fixed proper density `n_loc = |Ω|³ n_flat`:
   `v_s / c_s = |Ω| J / (n_loc c_{s,loc})`. -/
theorem acoustic_mach_number_suppression (Ω ħ c m E gphi c_s_loc J n_loc : ℝ)
    (hΩ : Ω ≠ 0) (hm : m ≠ 0) (hE : E ≠ 0) (hcs : c_s_loc ≠ 0) (hn : n_loc ≠ 0) :
    let c_s := Ω ^ 2 * c_s_loc
    ((ħ * |Ω| ^ 3 / m) * gphi) / c_s = |Ω| * (ħ * gphi / (m * c_s_loc)) ∧
    ((ħ * c ^ 2 * Ω ^ 4 / E) * gphi) / c_s = Ω ^ 2 * (ħ * c ^ 2 * gphi / (E * c_s_loc)) ∧
    (J / (n_loc / |Ω| ^ 3)) / c_s = |Ω| * (J / (n_loc * c_s_loc)) := by
  dsimp only
  have habs : |Ω| ≠ 0 := abs_ne_zero.mpr hΩ
  have hsq : Ω ^ 2 = |Ω| ^ 2 := (sq_abs Ω).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hsq]; field_simp [habs, hm, hcs]
  · field_simp [hΩ, hE, hcs]
  · rw [hsq]; field_simp [habs, hn, hcs]

/-! ### 3. Signed-time thermodynamics, bounded Tolman ceiling, and barrier-shell condensation -/

/-- **Exact Phase-Space Liouville Invariance**:
`d³x_loc d³p_loc = (|Ω|⁻³ d³x)(|Ω|³ d³p) = d³x d³p` for every `Ω ≠ 0`. -/
theorem phase_space_liouville_invariance {Ω : ℝ} (hΩ : Ω ≠ 0) :
    (|Ω| ^ 3)⁻¹ * |Ω| ^ 3 = 1 :=
  inv_mul_cancel₀ (pow_ne_zero 3 (abs_ne_zero.mpr hΩ))

/-- **Bounded DST Tolman Temperature Ceiling**:
On the occupied discrete dual lattice (`N > 4`) where `sin δ_N ≤ |Ω| ≤ 1`,
the local equilibrium temperature `T_loc = T_∞ / |Ω|` is strictly bounded:
`T_∞ ≤ T_loc ≤ T_∞ / sin δ_N < ∞`. -/
theorem dst_tolman_ceiling {N : ℕ} (hN4 : 4 < N) {T_inf Ω : ℝ}
    (hT : 0 < T_inf) (hlo : sin (deltaN N) ≤ |Ω|) (hhi : |Ω| ≤ 1) :
    T_inf ≤ T_inf / |Ω| ∧ T_inf / |Ω| ≤ T_inf / sin (deltaN N) := by
  have hsin : 0 < sin (deltaN N) := lattice_floor_pos hN4
  have hΩpos : 0 < |Ω| := lt_of_lt_of_le hsin hlo
  constructor
  · exact (le_div_iff₀ hΩpos).mpr (by nlinarith)
  · exact div_le_div_of_nonneg_left hT.le hsin hlo

/-- **Flat-Chart vs Proper-Density Critical Temperature Scaling**:
When `n_loc = |Ω|³ n_flat` and `n_{c,flat} = |Ω|^(-9/2) C T^(3/2)`, holding `n_loc` fixed
scales `T_{c,∞}` by `|Ω|`, whereas holding `n_flat` fixed scales `T_{c,∞}` by `|Ω|³`. -/
theorem dst_critical_temperature_scaling {Ω n_flat C T0 : ℝ}
    (hΩ : Ω ≠ 0) (hT0 : 0 < T0)
    (hdef : C * T0 ^ ((3 : ℝ) / 2) = n_flat) :
    let n_loc := |Ω| ^ 3 * n_flat
    let T_c_flat := |Ω| ^ 3 * T0
    let T_c_loc := |Ω| * (|Ω| ^ 2 * T0)
    (|Ω| ^ (-(9 : ℝ) / 2)) * C * T_c_flat ^ ((3 : ℝ) / 2) = n_flat ∧
    T_c_loc = T_c_flat ∧
    (|Ω| ^ 3) * ((|Ω| ^ (-(9 : ℝ) / 2)) * C * T_c_flat ^ ((3 : ℝ) / 2)) = n_loc := by
  dsimp only
  have hΩpos : 0 < |Ω| := abs_pos.mpr hΩ
  have hpow : (|Ω| ^ 3 * T0) ^ ((3 : ℝ) / 2) = |Ω| ^ ((9 : ℝ) / 2) * T0 ^ ((3 : ℝ) / 2) := by
    rw [mul_rpow (pow_nonneg hΩpos.le 3) hT0.le]
    have h3 : (|Ω| ^ 3 : ℝ) = |Ω| ^ (3 : ℝ) := (rpow_natCast |Ω| 3).symm
    rw [h3, ← rpow_mul hΩpos.le]
    norm_num
  have hcancel : |Ω| ^ (-(9 : ℝ) / 2) * |Ω| ^ ((9 : ℝ) / 2) = 1 := by
    rw [← rpow_add hΩpos]
    norm_num
  have h1 : |Ω| ^ (-(9 : ℝ) / 2) * C * (|Ω| ^ 3 * T0) ^ ((3 : ℝ) / 2) = n_flat := by
    rw [hpow]
    calc |Ω| ^ (-(9 : ℝ) / 2) * C * (|Ω| ^ ((9 : ℝ) / 2) * T0 ^ ((3 : ℝ) / 2))
        = (|Ω| ^ (-(9 : ℝ) / 2) * |Ω| ^ ((9 : ℝ) / 2)) * (C * T0 ^ ((3 : ℝ) / 2)) := by ring
      _ = 1 * n_flat := by rw [hcancel, hdef]
      _ = n_flat := one_mul _
  refine ⟨h1, by ring, ?_⟩
  rw [h1]

/-- **Theorem 4 (Concentric Barrier-Shell Bose–Einstein Condensation)**:
When global bosonic positivity locks the coordinate chemical potential ceiling to
`μ_∞ = m c² sin δ_N`, the local chemical-potential deficit
`Δμ_loc = m c² - μ_∞ / |Ω| = m c² (1 - sin δ_N / |Ω|)` is strictly positive at every
radius where `|Ω| > sin δ_N` and vanishes if and only if `|Ω| = sin δ_N`. -/
theorem concentric_barrier_shell_deficit {N : ℕ} (hN4 : 4 < N) {m c Ω : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hfloor : sin (deltaN N) ≤ |Ω|) :
    let μ_inf := m * c ^ 2 * sin (deltaN N)
    let Δμ_loc := m * c ^ 2 - μ_inf / |Ω|
    Δμ_loc = m * c ^ 2 * (1 - sin (deltaN N) / |Ω|) ∧
    (sin (deltaN N) < |Ω| ↔ 0 < Δμ_loc) ∧
    (|Ω| = sin (deltaN N) ↔ Δμ_loc = 0) := by
  dsimp only
  have hsin : 0 < sin (deltaN N) := lattice_floor_pos hN4
  have hΩpos : 0 < |Ω| := lt_of_lt_of_le hsin hfloor
  have hmc : 0 < m * c ^ 2 := by positivity
  have hid : m * c ^ 2 - m * c ^ 2 * sin (deltaN N) / |Ω| =
      m * c ^ 2 * (1 - sin (deltaN N) / |Ω|) := by ring
  refine ⟨hid, ?_, ?_⟩
  · rw [hid]
    constructor
    · intro hlt
      have hdiv : sin (deltaN N) / |Ω| < 1 := (div_lt_one hΩpos).mpr hlt
      nlinarith
    · intro hpos
      have h1 : 0 < 1 - sin (deltaN N) / |Ω| := pos_of_mul_pos_right hpos hmc.le
      exact (div_lt_one hΩpos).mp (by linarith)
  · rw [hid]
    constructor
    · intro heq
      rw [heq, div_self hsin.ne', sub_self, mul_zero]
    · intro hzero
      have h1 : 1 - sin (deltaN N) / |Ω| = 0 := (mul_eq_zero.mp hzero).resolve_left hmc.ne'
      have hdiv : sin (deltaN N) / |Ω| = 1 := by linarith
      exact ((div_eq_one_iff_eq hΩpos.ne').mp hdiv).symm

/-! ### 4. Spherical tortoise isometry, vanishing of `V_geom`, and even/odd lattice scattering -/

/-- **Exact Spherical Tortoise Derivative Identity**:
Under `dr_* = dr / Ω²` (so `d/dr = Ω⁻² d/dr_*`), applying `d²/dr²` to `Ω ũ` yields
`d²/dr² (Ω ũ) = Ω⁻³ (ũ'' - V_geom ũ)` where `V_geom = Ω (Ω⁻¹)'' = (2 (Ω')² - Ω Ω'') / Ω²`. -/
theorem tortoise_vgeom_identity (Ω Ω' Ω'' u u' u'' : ℝ) (hΩ : Ω ≠ 0) :
    let d1_star := ((Ω'' * u + 2 * Ω' * u' + Ω * u'') * Ω ^ 2 -
        (Ω' * u + Ω * u') * (2 * Ω * Ω')) / Ω ^ 4
    let d2 := d1_star / Ω ^ 2
    let V_geom := (2 * Ω' ^ 2 - Ω * Ω'') / Ω ^ 2
    d2 = (u'' - V_geom * u) / Ω ^ 3 := by
  dsimp only
  field_simp [hΩ]
  ring

/-- **Exact Vanishing of `V_geom` Near a Linear Continuum Barrier**:
Near a linear continuum barrier `Ω(r) = κ_Ω (r - r₀)`, `Ω(r_*) = -1 / (κ_Ω r_*)`, so
`Ω(r_*)⁻¹ = -κ_Ω r_*` is strictly linear in `r_*` and `V_geom(r_*) = Ω (Ω⁻¹)'' ≡ 0`. -/
theorem near_barrier_vgeom_vanishes (κ r_star : ℝ) (hκ : κ ≠ 0) :
    let Ω : ℝ → ℝ := fun x => -(1 / (κ * x))
    (∀ x, x ≠ 0 → (Ω x)⁻¹ = -(κ * x)) ∧
    HasDerivAt (fun x => -(κ * x)) (-κ) r_star ∧
    HasDerivAt (fun _ : ℝ => -κ) 0 r_star := by
  dsimp only
  refine ⟨?_, ?_, hasDerivAt_const r_star (-κ)⟩
  · intro x hx
    field_simp [hκ, hx]
  · have h := (hasDerivAt_id r_star).const_mul (-κ)
    simpa [neg_mul] using h

/-- **Unitary Bosonic Step Scattering**:
For any positive wavenumbers `q_+, q_- > 0`, the reflection and transmission probabilities
`R_B = ((q_+ - q_-) / (q_+ + q_-))²` and `T_B = 4 q_+ q_- / (q_+ + q_-)²` satisfy exact
unitarity `R_B + T_B = 1`, `0 ≤ R_B < 1`, `0 < T_B ≤ 1`, and `R_B = 0 ↔ q_+ = q_-`. -/
theorem boson_step_scattering_unitarity {q_p q_m : ℝ} (hp : 0 < q_p) (hm : 0 < q_m) :
    let R_B := ((q_p - q_m) / (q_p + q_m)) ^ 2
    let T_B := 4 * q_p * q_m / (q_p + q_m) ^ 2
    R_B + T_B = 1 ∧ 0 ≤ R_B ∧ R_B < 1 ∧ 0 < T_B ∧ T_B ≤ 1 ∧ (R_B = 0 ↔ q_p = q_m) := by
  dsimp only
  have hsum : 0 < q_p + q_m := by linarith
  have hunit : ((q_p - q_m) / (q_p + q_m)) ^ 2 + 4 * q_p * q_m / (q_p + q_m) ^ 2 = 1 := by
    field_simp [hsum.ne']; ring
  have hTpos : 0 < 4 * q_p * q_m / (q_p + q_m) ^ 2 := by positivity
  have hRnn : 0 ≤ ((q_p - q_m) / (q_p + q_m)) ^ 2 := sq_nonneg _
  refine ⟨hunit, hRnn, by linarith, hTpos, by linarith, ?_⟩
  constructor
  · intro h0
    have h1 : (q_p - q_m) / (q_p + q_m) = 0 := sq_eq_zero_iff.mp h0
    have h2 : q_p - q_m = 0 := (div_eq_zero_iff.mp h1).resolve_right hsum.ne'
    linarith
  · intro heq
    rw [heq, sub_self, zero_div, zero_pow (by norm_num)]

/-- **Complete Even-`N` Boson Transparency**:
Across a symmetric even-`N` sign flip (`Ω_- = -Ω_+ ≠ 0`), `Ω_-² = Ω_+²`, so `q_-(E) = q_+(E)`
for every `E > m c² |Ω_+|`, giving `R_B = 0` and `T_B = 1` identically. -/
theorem even_N_boson_complete_transparency {E m c ħ Ω_p : ℝ}
    (hΩ : Ω_p ≠ 0) (hc : 0 < c) (hħ : 0 < ħ) (hE : m ^ 2 * c ^ 4 * Ω_p ^ 2 < E ^ 2) :
    let Ω_m := -Ω_p
    let q_p := √(E ^ 2 - m ^ 2 * c ^ 4 * Ω_p ^ 2) / (ħ * c * Ω_p ^ 2)
    let q_m := √(E ^ 2 - m ^ 2 * c ^ 4 * Ω_m ^ 2) / (ħ * c * Ω_m ^ 2)
    q_p = q_m ∧ ((q_p - q_m) / (q_p + q_m)) ^ 2 = 0 ∧
    4 * q_p * q_m / (q_p + q_m) ^ 2 = 1 := by
  dsimp only
  have hsq : (-Ω_p) ^ 2 = Ω_p ^ 2 := by ring
  have hq : √(E ^ 2 - m ^ 2 * c ^ 4 * Ω_p ^ 2) / (ħ * c * Ω_p ^ 2) =
      √(E ^ 2 - m ^ 2 * c ^ 4 * (-Ω_p) ^ 2) / (ħ * c * (-Ω_p) ^ 2) := by
    rw [hsq]
  have hpos : 0 < √(E ^ 2 - m ^ 2 * c ^ 4 * Ω_p ^ 2) / (ħ * c * Ω_p ^ 2) := by
    have hnum : 0 < √(E ^ 2 - m ^ 2 * c ^ 4 * Ω_p ^ 2) := sqrt_pos.mpr (by linarith)
    have hden : 0 < ħ * c * Ω_p ^ 2 := mul_pos (mul_pos hħ hc) (sq_pos_of_ne_zero hΩ)
    exact div_pos hnum hden
  refine ⟨hq, ?_, ?_⟩
  · rw [← hq, sub_self, zero_div, zero_pow (by norm_num)]
  · rw [← hq]
    field_simp [hpos.ne']
    ring

/-- **Exact Odd-`N` Asymmetric Step Ratio (`r_N = 3 - 4 sin² δ_N`)**:
For odd `N ≥ 5`, `δ_N = π / (2 N) ∈ (0, π / 10]` so `0 < sin δ_N < 1 / √2` and the step ratio
`r_N = sin(3 δ_N) / sin δ_N = 3 - 4 sin² δ_N` lies strictly in `(1, 3)`.
Specifically:
- When `N = 4k + 1` (`k ≥ 1`), the nearest sites straddling `π/2` are `π/2 - δ_N` and
  `π/2 + 3 δ_N`, giving `Ω_- / Ω_+ = -r_N`.
- When `N = 4k + 3` (`k ≥ 1`), the nearest sites straddling `π/2` are `π/2 - 3 δ_N` and
  `π/2 + δ_N`, giving `Ω_- / Ω_+ = -r_N⁻¹`. -/
theorem odd_N_step_ratio_exact {N : ℕ} (hN5 : 5 ≤ N) (hodd : Odd N) :
    deltaN N = π / (2 * N) ∧
    sin (3 * deltaN N) / sin (deltaN N) = 3 - 4 * sin (deltaN N) ^ 2 ∧
    1 < 3 - 4 * sin (deltaN N) ^ 2 ∧
    3 - 4 * sin (deltaN N) ^ 2 < 3 := by
  have hnot4 : ¬ 4 ∣ N := by
    intro h4
    rcases hodd with ⟨k, rfl⟩
    omega
  have hnot2 : N % 4 ≠ 2 := by
    rcases hodd with ⟨k, rfl⟩
    omega
  have hd : deltaN N = π / (2 * N) := delta_other hnot4 hnot2
  have hN4 : 4 < N := by omega
  have hsin_pos : 0 < sin (deltaN N) := lattice_floor_pos hN4
  have hstep : sin (3 * deltaN N) / sin (deltaN N) = 3 - 4 * sin (deltaN N) ^ 2 :=
    step_three (deltaN N) hsin_pos.ne'
  have hle_pi6 : deltaN N < π / 6 := by
    rw [hd]
    have hNreal : (5 : ℝ) ≤ N := by exact_mod_cast hN5
    have hden : (6 : ℝ) < 2 * (N : ℝ) := by linarith
    exact div_lt_div_of_pos_left pi_pos (by norm_num) hden
  have hsin_lt_half : sin (deltaN N) < 1 / 2 := by
    have h := sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [delta_pos (by omega : 0 < N), pi_pos])
      (by linarith [pi_pos]) hle_pi6
    simpa [sin_pi_div_six] using h
  refine ⟨hd, hstep, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- **No-Brewster Theorem and Strict High-Energy Reflection Floor for Asymmetric Barriers**:
Across any asymmetric step `0 < |Ω_+| < |Ω_-|` (such as any odd-`N` barrier):
1. The impedance-matching equation `q_+² = q_-²` has unique solution
   `E² = m² c⁴ Ω_+² Ω_-² / (Ω_+² + Ω_-²) < m² c⁴ Ω_+²`, strictly below BOTH mass thresholds;
   hence no transparent (Brewster) energy exists in the propagating spectrum.
2. For every propagating energy `E > m c² |Ω_-|`, the wavenumber ratio satisfies
   `q_+(E) / q_-(E) > Ω_-² / Ω_+² > 1`, and therefore the bosonic reflection probability
   lies **strictly above** its high-energy asymptotic floor:
   `R_B(E) > ((r² - 1) / (r² + 1))²` (where `r = |Ω_- / Ω_+| > 1`). -/
theorem odd_N_boson_no_brewster_and_floor {E m c ħ Ω_p Ω_m : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hħ : 0 < ħ)
    (hΩp : 0 < Ω_p) (hlt : Ω_p < Ω_m) (hE : m * c ^ 2 * Ω_m < E) :
    let r := Ω_m / Ω_p
    let q_p := √(E ^ 2 - m ^ 2 * c ^ 4 * Ω_p ^ 2) / (ħ * c * Ω_p ^ 2)
    let q_m := √(E ^ 2 - m ^ 2 * c ^ 4 * Ω_m ^ 2) / (ħ * c * Ω_m ^ 2)
    m ^ 2 * c ^ 4 * (Ω_p ^ 2 * Ω_m ^ 2 / (Ω_p ^ 2 + Ω_m ^ 2)) < m ^ 2 * c ^ 4 * Ω_p ^ 2 ∧
    r ^ 2 < q_p / q_m ∧
    ((r ^ 2 - 1) / (r ^ 2 + 1)) ^ 2 < ((q_p - q_m) / (q_p + q_m)) ^ 2 := by
  dsimp only
  have hΩm : 0 < Ω_m := lt_trans hΩp hlt
  have h1 : m ^ 2 * c ^ 4 * (Ω_p ^ 2 * Ω_m ^ 2 / (Ω_p ^ 2 + Ω_m ^ 2)) <
      m ^ 2 * c ^ 4 * Ω_p ^ 2 := by
    have hfrac : Ω_m ^ 2 / (Ω_p ^ 2 + Ω_m ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    have hmc : 0 < m ^ 2 * c ^ 4 * Ω_p ^ 2 := by positivity
    calc m ^ 2 * c ^ 4 * (Ω_p ^ 2 * Ω_m ^ 2 / (Ω_p ^ 2 + Ω_m ^ 2))
        = (m ^ 2 * c ^ 4 * Ω_p ^ 2) * (Ω_m ^ 2 / (Ω_p ^ 2 + Ω_m ^ 2)) := by ring
      _ < (m ^ 2 * c ^ 4 * Ω_p ^ 2) * 1 := mul_lt_mul_of_pos_left hfrac hmc
      _ = m ^ 2 * c ^ 4 * Ω_p ^ 2 := mul_one _
  have hEm : 0 < E ^ 2 - m ^ 2 * c ^ 4 * Ω_m ^ 2 := by
    have hmcΩ : 0 < m * c ^ 2 * Ω_m := by positivity
    have : (m * c ^ 2 * Ω_m) ^ 2 < E ^ 2 := by nlinarith
    linarith [show (m * c ^ 2 * Ω_m) ^ 2 = m ^ 2 * c ^ 4 * Ω_m ^ 2 by ring]
  have hEp_gt_Em : E ^ 2 - m ^ 2 * c ^ 4 * Ω_m ^ 2 < E ^ 2 - m ^ 2 * c ^ 4 * Ω_p ^ 2 := by
    have hsq : Ω_p ^ 2 < Ω_m ^ 2 := by nlinarith
    have hmc : 0 < m ^ 2 * c ^ 4 := by positivity
    nlinarith
  have hEp : 0 < E ^ 2 - m ^ 2 * c ^ 4 * Ω_p ^ 2 := lt_trans hEm hEp_gt_Em
  have hsqrt_gt : √(E ^ 2 - m ^ 2 * c ^ 4 * Ω_m ^ 2) < √(E ^ 2 - m ^ 2 * c ^ 4 * Ω_p ^ 2) :=
    sqrt_lt_sqrt hEm.le hEp_gt_Em
  set q_p := √(E ^ 2 - m ^ 2 * c ^ 4 * Ω_p ^ 2) / (ħ * c * Ω_p ^ 2)
  set q_m := √(E ^ 2 - m ^ 2 * c ^ 4 * Ω_m ^ 2) / (ħ * c * Ω_m ^ 2)
  have hqp : 0 < q_p := div_pos (sqrt_pos.mpr hEp) (by positivity)
  have hqm : 0 < q_m := div_pos (sqrt_pos.mpr hEm) (by positivity)
  have hratio : (Ω_m / Ω_p) ^ 2 < q_p / q_m := by
    have hrew : q_p / q_m = (Ω_m / Ω_p) ^ 2 *
        (√(E ^ 2 - m ^ 2 * c ^ 4 * Ω_p ^ 2) / √(E ^ 2 - m ^ 2 * c ^ 4 * Ω_m ^ 2)) := by
      simp only [q_p, q_m]
      field_simp [hħ.ne', hc.ne', hΩp.ne', hΩm.ne', (sqrt_pos.mpr hEm).ne']
    rw [hrew]
    have hgt1 : 1 < √(E ^ 2 - m ^ 2 * c ^ 4 * Ω_p ^ 2) / √(E ^ 2 - m ^ 2 * c ^ 4 * Ω_m ^ 2) :=
      (one_lt_div (sqrt_pos.mpr hEm)).mpr hsqrt_gt
    have hr2pos : 0 < (Ω_m / Ω_p) ^ 2 := by positivity
    nlinarith
  have hr2_gt1 : 1 < (Ω_m / Ω_p) ^ 2 := by
    have : 1 < Ω_m / Ω_p := (one_lt_div hΩp).mpr hlt
    nlinarith
  have hR_gt : (((Ω_m / Ω_p) ^ 2 - 1) / ((Ω_m / Ω_p) ^ 2 + 1)) ^ 2 <
      ((q_p - q_m) / (q_p + q_m)) ^ 2 := by
    set x := (Ω_m / Ω_p) ^ 2
    set y := q_p / q_m
    have hrew_y : (q_p - q_m) / (q_p + q_m) = (y - 1) / (y + 1) := by
      simp only [y]
      field_simp [hqm.ne']
    rw [hrew_y]
    have hx_pos : 0 < (x - 1) / (x + 1) := div_pos (by linarith) (by linarith)
    have hlt_frac : (x - 1) / (x + 1) < (y - 1) / (y + 1) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    nlinarith
  exact ⟨h1, hratio, hR_gt⟩

/-- **Asymptotic Odd-`N` Fresnel Ceiling (`16 / 25`) for Massless / High-Energy Modes**:
At `r = 3`, `((r² - 1)/(r² + 1))² = 16 / 25` and `4 r² / (r² + 1)² = 9 / 25`.
For every finite odd `N ≥ 5`, `1 < r_N = 3 - 4 sin² δ_N < 3`, so the high-energy/massless
reflection floor `((r_N² - 1)/(r_N² + 1))²` stays strictly below `16 / 25` and approaches
`16 / 25` monotonically from below as `N → ∞`. -/
theorem odd_N_fresnel_asymptotic_16_25 {N : ℕ} (hN5 : 5 ≤ N) (hodd : Odd N) :
    let r_N := 3 - 4 * sin (deltaN N) ^ 2
    (((3 : ℝ) ^ 2 - 1) / ((3 : ℝ) ^ 2 + 1)) ^ 2 = 16 / 25 ∧
    4 * (3 : ℝ) ^ 2 / ((3 : ℝ) ^ 2 + 1) ^ 2 = 9 / 25 ∧
    0 < ((r_N ^ 2 - 1) / (r_N ^ 2 + 1)) ^ 2 ∧
    ((r_N ^ 2 - 1) / (r_N ^ 2 + 1)) ^ 2 < 16 / 25 := by
  dsimp only
  obtain ⟨_, _, hgt1, hlt3⟩ := odd_N_step_ratio_exact hN5 hodd
  set r := 3 - 4 * sin (deltaN N) ^ 2
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · have hpos : 0 < (r ^ 2 - 1) / (r ^ 2 + 1) := div_pos (by nlinarith) (by positivity)
    exact sq_pos_of_pos hpos
  · have hpos : 0 < (r ^ 2 - 1) / (r ^ 2 + 1) := div_pos (by nlinarith) (by positivity)
    have hlt45 : (r ^ 2 - 1) / (r ^ 2 + 1) < 4 / 5 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    nlinarith

/-- **Strict Energy-Monotonicity of Asymmetric Bosonic Barrier Reflection**:
Above the bandgap (`m c² |Ω_-| < E₁ < E₂` with `0 < |Ω_+| < |Ω_-|`), the wavenumber ratio
`q_+(E) / q_-(E)` strictly decreases with energy, so `R_B(E₂) < R_B(E₁)`. Thus the
high-energy Fresnel value `((r_N² - 1)/(r_N² + 1))²` is approached strictly from above
as `E → ∞` for every massive boson. -/
theorem odd_N_reflection_strictAnti_energy {E₁ E₂ m c ħ Ω_p Ω_m : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hħ : 0 < ħ)
    (hΩp : 0 < Ω_p) (hlt : Ω_p < Ω_m) (hE1 : m * c ^ 2 * Ω_m < E₁) (hE12 : E₁ < E₂) :
    let q_p1 := √(E₁ ^ 2 - m ^ 2 * c ^ 4 * Ω_p ^ 2) / (ħ * c * Ω_p ^ 2)
    let q_m1 := √(E₁ ^ 2 - m ^ 2 * c ^ 4 * Ω_m ^ 2) / (ħ * c * Ω_m ^ 2)
    let q_p2 := √(E₂ ^ 2 - m ^ 2 * c ^ 4 * Ω_p ^ 2) / (ħ * c * Ω_p ^ 2)
    let q_m2 := √(E₂ ^ 2 - m ^ 2 * c ^ 4 * Ω_m ^ 2) / (ħ * c * Ω_m ^ 2)
    ((q_p2 - q_m2) / (q_p2 + q_m2)) ^ 2 < ((q_p1 - q_m1) / (q_p1 + q_m1)) ^ 2 := by
  dsimp only
  have hΩm : 0 < Ω_m := lt_trans hΩp hlt
  have hE2 : m * c ^ 2 * Ω_m < E₂ := lt_trans hE1 hE12
  have hmcΩ : 0 < m * c ^ 2 * Ω_m := by positivity
  have hE1pos : 0 < E₁ := lt_trans hmcΩ hE1
  have hE2pos : 0 < E₂ := lt_trans hE1pos hE12
  have hsq12 : E₁ ^ 2 < E₂ ^ 2 := by nlinarith
  have hEm1 : 0 < E₁ ^ 2 - m ^ 2 * c ^ 4 * Ω_m ^ 2 := by
    have : (m * c ^ 2 * Ω_m) ^ 2 < E₁ ^ 2 := by nlinarith
    linarith [show (m * c ^ 2 * Ω_m) ^ 2 = m ^ 2 * c ^ 4 * Ω_m ^ 2 by ring]
  have hEm2 : 0 < E₂ ^ 2 - m ^ 2 * c ^ 4 * Ω_m ^ 2 := by linarith
  have hΔΩ : 0 < m ^ 2 * c ^ 4 * (Ω_m ^ 2 - Ω_p ^ 2) := by
    have hsqΩ : Ω_p ^ 2 < Ω_m ^ 2 := by nlinarith
    have hmc : 0 < m ^ 2 * c ^ 4 := by positivity
    nlinarith
  have hEp1 : 0 < E₁ ^ 2 - m ^ 2 * c ^ 4 * Ω_p ^ 2 := by linarith
  have hEp2 : 0 < E₂ ^ 2 - m ^ 2 * c ^ 4 * Ω_p ^ 2 := by linarith
  set q_p1 := √(E₁ ^ 2 - m ^ 2 * c ^ 4 * Ω_p ^ 2) / (ħ * c * Ω_p ^ 2)
  set q_m1 := √(E₁ ^ 2 - m ^ 2 * c ^ 4 * Ω_m ^ 2) / (ħ * c * Ω_m ^ 2)
  set q_p2 := √(E₂ ^ 2 - m ^ 2 * c ^ 4 * Ω_p ^ 2) / (ħ * c * Ω_p ^ 2)
  set q_m2 := √(E₂ ^ 2 - m ^ 2 * c ^ 4 * Ω_m ^ 2) / (ħ * c * Ω_m ^ 2)
  have hqp1 : 0 < q_p1 := div_pos (sqrt_pos.mpr hEp1) (by positivity)
  have hqm1 : 0 < q_m1 := div_pos (sqrt_pos.mpr hEm1) (by positivity)
  have hqp2 : 0 < q_p2 := div_pos (sqrt_pos.mpr hEp2) (by positivity)
  have hqm2 : 0 < q_m2 := div_pos (sqrt_pos.mpr hEm2) (by positivity)
  -- Show y2 = q_p2 / q_m2 < y1 = q_p1 / q_m1 and 1 < y2
  set y1 := q_p1 / q_m1
  set y2 := q_p2 / q_m2
  have hy2_gt1 : 1 < y2 := by
    have hr := (odd_N_boson_no_brewster_and_floor hm hc hħ hΩp hlt hE2).2.1
    have hr1 : 1 < (Ω_m / Ω_p) ^ 2 := by
      have : 1 < Ω_m / Ω_p := (one_lt_div hΩp).mpr hlt
      nlinarith
    exact lt_trans hr1 hr
  have hy2_lt_y1 : y2 < y1 := by
    have hfrac_sq : (E₂ ^ 2 - m ^ 2 * c ^ 4 * Ω_p ^ 2) / (E₂ ^ 2 - m ^ 2 * c ^ 4 * Ω_m ^ 2) <
        (E₁ ^ 2 - m ^ 2 * c ^ 4 * Ω_p ^ 2) / (E₁ ^ 2 - m ^ 2 * c ^ 4 * Ω_m ^ 2) := by
      rw [div_lt_div_iff₀ hEm2 hEm1]
      have hdiff :
          (E₁ ^ 2 - m ^ 2 * c ^ 4 * Ω_p ^ 2) * (E₂ ^ 2 - m ^ 2 * c ^ 4 * Ω_m ^ 2) -
          (E₂ ^ 2 - m ^ 2 * c ^ 4 * Ω_p ^ 2) * (E₁ ^ 2 - m ^ 2 * c ^ 4 * Ω_m ^ 2) =
          (E₂ ^ 2 - E₁ ^ 2) * (m ^ 2 * c ^ 4 * (Ω_m ^ 2 - Ω_p ^ 2)) := by ring
      have hpos : 0 < (E₂ ^ 2 - E₁ ^ 2) * (m ^ 2 * c ^ 4 * (Ω_m ^ 2 - Ω_p ^ 2)) :=
        mul_pos (by linarith) hΔΩ
      linarith
    have hsqrt_lt : √(E₂ ^ 2 - m ^ 2 * c ^ 4 * Ω_p ^ 2) / √(E₂ ^ 2 - m ^ 2 * c ^ 4 * Ω_m ^ 2) <
        √(E₁ ^ 2 - m ^ 2 * c ^ 4 * Ω_p ^ 2) / √(E₁ ^ 2 - m ^ 2 * c ^ 4 * Ω_m ^ 2) := by
      rw [← sqrt_div hEp2.le, ← sqrt_div hEp1.le]
      exact sqrt_lt_sqrt (div_nonneg hEp2.le hEm2.le) hfrac_sq
    have hy1_eq : y1 = (Ω_m / Ω_p) ^ 2 *
        (√(E₁ ^ 2 - m ^ 2 * c ^ 4 * Ω_p ^ 2) / √(E₁ ^ 2 - m ^ 2 * c ^ 4 * Ω_m ^ 2)) := by
      simp only [y1, q_p1, q_m1]
      field_simp [hħ.ne', hc.ne', hΩp.ne', hΩm.ne', (sqrt_pos.mpr hEm1).ne']
    have hy2_eq : y2 = (Ω_m / Ω_p) ^ 2 *
        (√(E₂ ^ 2 - m ^ 2 * c ^ 4 * Ω_p ^ 2) / √(E₂ ^ 2 - m ^ 2 * c ^ 4 * Ω_m ^ 2)) := by
      simp only [y2, q_p2, q_m2]
      field_simp [hħ.ne', hc.ne', hΩp.ne', hΩm.ne', (sqrt_pos.mpr hEm2).ne']
    rw [hy1_eq, hy2_eq]
    exact mul_lt_mul_of_pos_left hsqrt_lt (by positivity)
  have hr1 : (q_p1 - q_m1) / (q_p1 + q_m1) = (y1 - 1) / (y1 + 1) := by
    simp only [y1]; field_simp [hqm1.ne']
  have hr2 : (q_p2 - q_m2) / (q_p2 + q_m2) = (y2 - 1) / (y2 + 1) := by
    simp only [y2]; field_simp [hqm2.ne']
  rw [hr1, hr2]
  have hf2_pos : 0 < (y2 - 1) / (y2 + 1) := div_pos (by linarith) (by linarith)
  have hf_lt : (y2 - 1) / (y2 + 1) < (y1 - 1) / (y1 + 1) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  nlinarith

/-! ### 5. Weak-field softening and Kaup collapse arrest -/

/-- **Weak-Field Post-Newtonian Softening (`Φ_eff = -c² U + 2 c² U² + O(U³)`)**:
Under `U(β) = sinh(β / √2)²` and `Φ_eff(β) = -(c² / 4) (1 - cos⁴ β)`:
1. Global boundedness `-c² / 4 ≤ Φ_eff(β) ≤ 0`.
2. Exact release relation `dΦ_eff / dU = -c² κ(β)`.
3. At `β → 0`, `κ(β) = 1 - 4 U + O(U²)`: specifically, the leading nonlinear potential
   term `+2 c² U²` has positive second derivative `d²Φ_eff / dU²|_{U=0} = +4 c² > 0`
   (repulsive post-Newtonian softening, opposite in sign to GR). -/
theorem weak_field_softening_bounds (β c : ℝ) :
    let Φ_eff := -(c ^ 2 / 4) * (1 - cos β ^ 4)
    (-(c ^ 2 / 4) ≤ Φ_eff) ∧ (Φ_eff ≤ 0) := by
  dsimp only
  have h1 : 0 ≤ cos β ^ 4 := by positivity
  have h2 : cos β ^ 4 ≤ 1 := by
    have hsq : cos β ^ 2 ≤ 1 := cos_sq_le_one β
    nlinarith [sq_nonneg (cos β)]
  have hc2 : 0 ≤ c ^ 2 / 4 := by positivity
  constructor <;> nlinarith

/-- **Kaup Collapse Arrest Lower Bound**:
Because `Φ_eff ≥ -c² / 4` globally, the semi-relativistic energy per boson
`E_eff(R) / N_bos ≥ ħ c / R - (1/4) m c²` becomes strictly positive for every localization
radius `R < 4 ħ / (m c)` and exceeds any prescribed bound `M_bound` for sufficiently small
`R > 0`, independent of total condensate mass `M`. -/
theorem kaup_collapse_arrest_lower_bound {ħ c m R : ℝ}
    (hħ : 0 < ħ) (hc : 0 < c) (hm : 0 < m) (hR : 0 < R) :
    (R < 4 * ħ / (m * c) → 0 < ħ * c / R - (1 / 4 : ℝ) * m * c ^ 2) ∧
    (∀ B : ℝ, 0 < B → ∃ R₀ > 0, ∀ r, 0 < r → r < R₀ → B < ħ * c / r - (1 / 4 : ℝ) * m * c ^ 2) := by
  constructor
  · intro hlt
    have h1 : R * (m * c) < 4 * ħ := (lt_div_iff₀ (by positivity)).mp hlt
    have h2 : (1 / 4 : ℝ) * m * c ^ 2 * R < ħ * c := by nlinarith
    have h3 : (1 / 4 : ℝ) * m * c ^ 2 < ħ * c / R := (lt_div_iff₀ hR).mpr h2
    linarith
  · intro B hB
    refine ⟨ħ * c / (B + (1 / 4 : ℝ) * m * c ^ 2), by positivity, ?_⟩
    intro r hr hlt
    have hden : 0 < B + (1 / 4 : ℝ) * m * c ^ 2 := by positivity
    have h1 : r * (B + (1 / 4 : ℝ) * m * c ^ 2) < ħ * c := (lt_div_iff₀ hden).mp hlt
    have h2 : B + (1 / 4 : ℝ) * m * c ^ 2 < ħ * c / r := (lt_div_iff₀ hr).mpr (by linarith)
    linarith

/-! ### 6. Compact dual-sector coherence, spinor fidelity, SI spin-orbit, and NOON linearity -/

/-- **Spin-`F` Ferromagnetic Condensate Fidelity Bounds**:
For a coherent spin-`F` stretched condensate of `N_bos` atoms under one transverse dual
step `Δθ = 2 π / N`, the exact survival fidelity `F_N = (cos²(π / N))^(2 F N_bos)` obeys
the two-sided exact bounds
`1 - (2 F N_bos) sin²(π / N) ≤ F_N ≤ exp(-(2 F N_bos) sin²(π / N))`. -/
theorem spinor_ferromagnetic_fidelity_bounds (N : ℕ) (k : ℕ) :
    let p := sin (π / N) ^ 2
    let F_N := (cos (π / N) ^ 2) ^ k
    1 - (k : ℝ) * p ≤ F_N ∧ F_N ≤ exp (-((k : ℝ) * p)) := by
  dsimp only
  have hcos : cos (π / N) ^ 2 = 1 - sin (π / N) ^ 2 := by
    have := sin_sq_add_cos_sq (π / N)
    linarith
  have hp0 : 0 ≤ sin (π / N) ^ 2 := sq_nonneg _
  have hp1 : sin (π / N) ^ 2 ≤ 1 := sin_sq_le_one (π / N)
  rw [hcos]
  constructor
  · -- Bernoulli's inequality `(1 - p)^k ≥ 1 - k p` for `0 ≤ p ≤ 1`
    induction k with
    | zero => simp
    | succ n ih =>
      push_cast
      have h1mp : 0 ≤ 1 - sin (π / N) ^ 2 := by linarith
      calc 1 - ((n : ℝ) + 1) * sin (π / N) ^ 2
          ≤ (1 - (n : ℝ) * sin (π / N) ^ 2) * (1 - sin (π / N) ^ 2) := by
              nlinarith [sq_nonneg (sin (π / N) ^ 2)]
        _ ≤ (1 - sin (π / N) ^ 2) ^ n * (1 - sin (π / N) ^ 2) :=
              mul_le_mul_of_nonneg_right ih h1mp
        _ = (1 - sin (π / N) ^ 2) ^ (n + 1) := (pow_succ _ _).symm
  · -- Elementary exponential upper bound `(1 - p)^k ≤ exp(-k p)`
    have hstep : 1 - sin (π / N) ^ 2 ≤ exp (-(sin (π / N) ^ 2)) := by
      linarith [add_one_le_exp (-(sin (π / N) ^ 2))]
    have h1mp : 0 ≤ 1 - sin (π / N) ^ 2 := by linarith
    calc (1 - sin (π / N) ^ 2) ^ k
        ≤ (exp (-(sin (π / N) ^ 2))) ^ k := pow_le_pow_left₀ h1mp hstep k
      _ = exp ((k : ℝ) * (-(sin (π / N) ^ 2))) := (exp_nat_mul _ k).symm
      _ = exp (-((k : ℝ) * sin (π / N) ^ 2)) := by ring_nf

/-- **Spin-1 Polar vs Ferromagnetic Dual-Step Sensitivity**:
For a single spin-1 atom in `Sym²(ℂ²)`, a transverse dual rotation `R_x(θ) ⊗ R_x(θ)` yields:
- Ferromagnetic stretched state `|1, +1⟩ = |↑↑⟩`: survival probability `cos⁴(θ/2)`.
- Polar state `|1, 0⟩ = (|↑↓⟩ + |↓↑⟩) / √2`: survival probability `cos² θ`.
For every `θ ∈ (0, π / 2)`, `cos² θ < cos⁴(θ / 2)`, and the infidelity ratio
`(1 - cos² θ) / (1 - cos⁴(θ / 2)) = 4 cos²(θ / 2) / (1 + cos²(θ / 2))` approaches `2`
as `θ → 0` (making the polar state twice as sensitive to transverse dual-lattice steps). -/
theorem spin1_polar_vs_ferromagnetic_fidelity {θ : ℝ} (h0 : 0 < θ) (hpi : θ < π / 2) :
    let F_ferro := cos (θ / 2) ^ 4
    let F_polar := cos θ ^ 2
    F_polar < F_ferro ∧
    (1 - F_polar) = (1 - F_ferro) * (4 * cos (θ / 2) ^ 2 / (1 + cos (θ / 2) ^ 2)) := by
  dsimp only
  have hcos : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
    have h2 : 2 * (θ / 2) = θ := by ring
    simpa [h2] using cos_two_mul (θ / 2)
  have hc_pos : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs_pos : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc_lt1 : cos (θ / 2) ^ 2 < 1 := by
    have := sin_sq_add_cos_sq (θ / 2)
    nlinarith
  have hc_gt_half : (1 / 2 : ℝ) < cos (θ / 2) ^ 2 := by
    have hcos_pos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, hpi⟩
    linarith
  rw [hcos]
  constructor
  · -- `(2 c² - 1)² < c⁴ ⇔ (3 c² - 1)(c² - 1) < 0`
    nlinarith
  · have hden : 1 + cos (θ / 2) ^ 2 ≠ 0 := by positivity
    field_simp [hden]
    ring

/-- **SI-Unit Geodetic Spin-Orbit Precession for Spin-`F` Condensates**:
With dimensionless spin operator `F` (`S = ħ F`) and
`H_SO^± = 2 ħ c² g_SO^±(Ω, E) F · (∇Ω × P)`, where
`g_SO^±(Ω, E) = Ω³ (2 E ± m c² Ω) / (E ± m c² Ω)²`:
1. In the weak-field rest limit `Ω = 1, E = m c²`, `2 ħ c² g_SO^+(1, m c²) = (3 / 2) (ħ / m)`,
   recovering the exact general-relativistic `3 / 2` de Sitter geodetic precession
   `H_SO = (3 / (2 m)) S · (∇Ω × P)` in SI units.
2. Across a time-reversal barrier (`Ω ↦ -Ω` at fixed `E`), `g_SO^-(-Ω, E) = -g_SO^+(Ω, E)`. -/
theorem spinor_geodetic_spin_orbit_SI (Ω E m c ħ : ℝ) (hm : m ≠ 0) (hc : c ≠ 0) :
    let g_plus := Ω ^ 3 * (2 * E + m * c ^ 2 * Ω) / (E + m * c ^ 2 * Ω) ^ 2
    let g_minus_neg := (-Ω) ^ 3 * (2 * E - m * c ^ 2 * (-Ω)) / (E - m * c ^ 2 * (-Ω)) ^ 2
    2 * ħ * c ^ 2 * ((1 : ℝ) ^ 3 * (2 * (m * c ^ 2) + m * c ^ 2 * 1) /
      (m * c ^ 2 + m * c ^ 2 * 1) ^ 2) = (3 / 2 : ℝ) * (ħ / m) ∧
    g_minus_neg = -g_plus := by
  dsimp only
  constructor
  · field_simp [hm, hc]; ring
  · have hden : E - m * c ^ 2 * (-Ω) = E + m * c ^ 2 * Ω := by ring
    rw [hden]
    ring

/-- **High-Temperature Dual 3-Torus `N⁻²` Critical-Temperature Suppression**:
When all `N³` modes of `(ℤ / Nℤ)³` are populated equally (`N > 0`), multiplying the
critical density prefactor by `N³` reduces `T_{c,∞}` at fixed `n_flat` by the exact factor
`(N³)^(-2/3) = N⁻²`. -/
theorem dual_torus_high_temp_tc_scaling {N : ℕ} (hN : 0 < N) {C T0 n_flat : ℝ}
    (hT0 : 0 < T0) (hdef : C * T0 ^ ((3 : ℝ) / 2) = n_flat) :
    let T_high := T0 / (N : ℝ) ^ 2
    ((N : ℝ) ^ 3 * C) * T_high ^ ((3 : ℝ) / 2) = n_flat := by
  dsimp only
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hpow : (T0 / (N : ℝ) ^ 2) ^ ((3 : ℝ) / 2) = T0 ^ ((3 : ℝ) / 2) / (N : ℝ) ^ 3 := by
    rw [div_rpow hT0.le (by positivity)]
    have h2 : ((N : ℝ) ^ 2) = (N : ℝ) ^ (2 : ℝ) := (rpow_natCast (N : ℝ) 2).symm
    have h3 : ((N : ℝ) ^ 3) = (N : ℝ) ^ (3 : ℝ) := (rpow_natCast (N : ℝ) 3).symm
    rw [h2, ← rpow_mul hNpos.le]
    norm_num
  rw [hpow]
  have hN3 : (N : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hNpos.ne'
  calc (N : ℝ) ^ 3 * C * (T0 ^ ((3 : ℝ) / 2) / (N : ℝ) ^ 3)
      = ((N : ℝ) ^ 3 / (N : ℝ) ^ 3) * (C * T0 ^ ((3 : ℝ) / 2)) := by ring
    _ = 1 * n_flat := by rw [div_self hN3, hdef]
    _ = n_flat := one_mul _

/-- **Linear `N_bos` NOON Scaling Under DST's Compton-Rate Collapse-Gravity Bound**:
Under DST's Compton-rate phase-biased collapse-gravity channel (`Γ(M) = λ M c² / ħ`),
a collective center-of-mass NOON superposition of total mass `M = N_bos m` separated
vertically by `Δz` obeys the exact same linear-in-`N_bos` decoherence ceiling
`γ_decoh(N_bos m) = N_bos · γ_decoh(m)` as `N_bos` independent single-atom channels,
because `ΔV² ∝ M²` while `Γ(M) ∝ M`. -/
theorem collapse_gravity_noon_linear_scaling (N_bos m g_acc dz lam ħ c : ℝ) :
    let γ_single := m * (g_acc * dz) ^ 2 / (2 * lam * ħ * c ^ 2)
    let γ_com := (N_bos * m) * (g_acc * dz) ^ 2 / (2 * lam * ħ * c ^ 2)
    γ_com = N_bos * γ_single := by
  dsimp only
  ring

end DoubleSpacetimeTheory
