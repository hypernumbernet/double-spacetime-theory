import DoubleSpacetimeTheory.ElectronShell.Metals
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Cross-Periodic SoS Non-Binding, High-Pressure Metallic Density, and Enthalpy Bounds

This module formalizes the exact algebraic and thermodynamic theorems underlying the
cross-periodic study of p-block nonmetals, Peierls-distorted solids, and high-pressure
metallization across Periods 2--4 (`B`--`Ne`, `Si`--`Ar`, `Ga`--`Kr`):

1. **Master empty-core SoS reduction theorem**:
   Directly links the physical Ashcroft/Wigner--Seitz empty-core functional
   `emptyCoreEnergy A B C D s0 rs` to the master cubic polynomial
   `P(rs) = μ rs³ - B rs² + A rs + C` (with `μ ≤ I_sum / (z Ha) - D / s₀`), proving that
   global positivity `P(rs) > 0` for all `rs > 0` enforces strictly negative metallic cohesion
   `E_coh*(rs) = -I_sum - z Ha e_ec(rs) < 0` at every positive conduction density.
2. **Universal canonical constructive SoS theorem for positive cubics on `(0, ∞)`**:
   For any `μ, A, B, C > 0`:
   - If `B² ≤ 4 μ A`, `P(rs) = μ rs (rs - B / (2 μ))² + (A - B² / (4 μ)) rs + C > 0`
     unconditionally.
   - If `4 μ A < B²`, letting `r₊ = (B + √(B² - 3 μ A)) / (3 μ) > 0`, we have `2 μ r₊ - B > 0`
     and the exact canonical 3-term SoS identity
     `P(rs) = μ rs (rs - r₊)² + (2 μ r₊ - B) (rs - r₊)² + P(r₊)`,
     establishing the sharp equivalence `(∀ rs > 0, P(rs) > 0) ↔ P(r₊) > 0`.
3. **Complete cross-periodic SoS unbinding certificates (Periods 2, 3, and 4)**:
   Explicit rational single-pivot SoS certificates proving global metallic unbinding for all 17
   ambient p-block nonmetals / Peierls-distorted solids:
   - Period 2 (`1s²` core): `B (z=3)`, `C (z=4)`, `N (z=5)`, `O (z=6)`, `F (z=7)`, `Ne (z=8)`.
   - Period 3 (`[Ne]` core): `Si (z=4)`, `P (z=5)`, `S (z=6)`, `Cl (z=7)`, `Ar (z=8)`.
   - Period 4 (`[Ar]3d¹⁰` core): `Ga (z=3)`, `Ge (z=4)`, `As (z=5)`, `Se (z=6)`, `Br (z=7)`,
     `Kr (z=8)`.
4. **Exact empty-core hydrostatic equation of state and Legendre enthalpy slope**:
   Exact chain-rule identity `dE_atom / dr_s = -P_ec(r_s) · dV / dr_s` and exact Legendre-transform
   enthalpy derivative `dH / dP = V(r_s(P))` along any equilibrium compression branch `r_s(P)`.
5. **Thermodynamic enthalpy `H = E + P V` transition-pressure bounds and volume-inversion
   no-crossing theorem**:
   - Volume-collapse prerequisite (`V_met ≥ V_amb` everywhere forbids any pressure transition).
   - Universal rigid-phase lower bound (`P_EOS ≥ P_rigid = ΔE₀ / ΔV₀` whenever `ΔV(P) ≤ ΔV₀`).
   - Volume-inversion no-crossing theorem: if `V_amb(P) - V_met(P)` changes sign from `≥ 0` to
     `≤ 0` at `P_inv > 0` (as occurs whenever the ambient covalent/molecular solid is softer than
     the stiff empty-core metal), then `ΔH(P)` attains its global minimum at `P_inv`; if
     `ΔH(P_inv) = ΔE₀ - W_max > 0`, no bare crossing exists at any pressure `P ≥ 0`, imposing the
     exact lower bound `-E_bs^(2)(P_tr) ≥ ΔE₀ - W_max` on the required band-structure stabilization.
6. **Second-order Lindhard band-structure stabilization sign**:
   Every reciprocal-lattice Bragg shell with negative response `χ(G) ≤ 0` contributes `≤ 0` to
   `E_bs^(2)`, universally lowering the metallic energy relative to the first-order SoS bound.
-/

open Real

namespace DoubleSpacetimeTheory

/-! ### 1. Master empty-core SoS reduction theorem -/

/-- Master empty-core cubic polynomial `P(rs) = μ rs³ - B rs² + A rs + C`. -/
def emptyCoreSosCubic (mu A B C rs : ℝ) : ℝ :=
  mu * rs ^ 3 - B * rs ^ 2 + A * rs + C

/-- Direct reduction from the physical Ashcroft/Wigner--Seitz empty-core metallic cohesive energy
`E_coh*(rs) = -I_sum - z Ha e_ec(rs)` to the master cubic `P(rs) = μ rs³ - B rs² + A rs + C`:
since `D / (rs + s₀) < D / s₀` for every `rs > 0`, choosing any `μ ≤ I_sum / (z Ha) - D / s₀`
guarantees that `P(rs) > 0` implies strictly negative metallic cohesion `E_coh*(rs) < 0` at `rs`. -/
theorem empty_core_sos_global_unbinding
    {A B C D s0 z Ha Isum mu rs : ℝ}
    (hD : 0 < D) (hs0 : 0 < s0) (hz : 0 < z) (hHa : 0 < Ha) (hrs : 0 < rs)
    (hmu : mu ≤ Isum / (z * Ha) - D / s0)
    (hpoly : 0 < emptyCoreSosCubic mu A B C rs) :
    -Isum - z * Ha * emptyCoreEnergy A B C D s0 rs < 0 := by
  have hzHa : 0 < z * Ha := mul_pos hz hHa
  have hcorr : D / (rs + s0) < D / s0 := by
    have hsum : s0 < rs + s0 := by linarith
    exact div_lt_div_of_pos_left hD hs0 hsum
  have hhrs3 : 0 < rs ^ 3 := pow_pos hrs 3
  have hdiv : 0 < emptyCoreSosCubic mu A B C rs / rs ^ 3 := div_pos hpoly hhrs3
  have halg : emptyCoreSosCubic mu A B C rs / rs ^ 3 =
      mu + A / rs ^ 2 - B / rs + C / rs ^ 3 := by
    unfold emptyCoreSosCubic
    field_simp [hrs.ne']
    ring
  have hsum_pos : 0 < Isum / (z * Ha) + emptyCoreEnergy A B C D s0 rs := by
    unfold emptyCoreEnergy
    rw [halg] at hdiv
    linarith
  have hmul : 0 < z * Ha * (Isum / (z * Ha) + emptyCoreEnergy A B C D s0 rs) :=
    mul_pos hzHa hsum_pos
  have hrew : z * Ha * (Isum / (z * Ha) + emptyCoreEnergy A B C D s0 rs) =
      Isum + z * Ha * emptyCoreEnergy A B C D s0 rs := by
    field_simp [hzHa.ne']
  linarith

/-! ### 2. Universal canonical constructive SoS theorem for positive cubics on `(0, ∞)` -/

/-- Exact canonical constructive sum-of-squares decomposition for any cubic
`P(rs) = μ rs³ - B rs² + A rs + C` with `μ, B, C > 0`:
1. If `B² ≤ 4 μ A`, then `P(rs) = μ rs (rs - B / (2 μ))² + (A - B² / (4 μ)) rs + C > 0`
   for all `rs > 0`.
2. If `4 μ A < B²`, letting `r₊ = (B + √(B² - 3 μ A)) / (3 μ)`, we have `r₊ > 0`, `2 μ r₊ - B > 0`,
   the exact 3-term SoS identity
   `P(rs) = μ rs (rs - r₊)² + (2 μ r₊ - B) (rs - r₊)² + P(r₊)`,
   and the exact equivalence `(∀ rs > 0, 0 < P(rs)) ↔ 0 < P(r₊)`. -/
theorem cubic_canonical_sos_iff {mu A B C : ℝ}
    (hmu : 0 < mu) (hB : 0 < B) (hC : 0 < C) :
    (B ^ 2 ≤ 4 * mu * A →
      ∀ rs > 0,
        emptyCoreSosCubic mu A B C rs =
          mu * rs * (rs - B / (2 * mu)) ^ 2 + (A - B ^ 2 / (4 * mu)) * rs + C ∧
        0 < emptyCoreSosCubic mu A B C rs) ∧
    (4 * mu * A < B ^ 2 →
      let rp : ℝ := (B + sqrt (B ^ 2 - 3 * mu * A)) / (3 * mu)
      0 < rp ∧
      0 < 2 * mu * rp - B ∧
      (∀ rs : ℝ,
        emptyCoreSosCubic mu A B C rs =
          mu * rs * (rs - rp) ^ 2 + (2 * mu * rp - B) * (rs - rp) ^ 2 +
          emptyCoreSosCubic mu A B C rp) ∧
      ((∀ rs > 0, 0 < emptyCoreSosCubic mu A B C rs) ↔
        0 < emptyCoreSosCubic mu A B C rp)) := by
  constructor
  · intro hdisc rs hrs
    have hid : emptyCoreSosCubic mu A B C rs =
        mu * rs * (rs - B / (2 * mu)) ^ 2 + (A - B ^ 2 / (4 * mu)) * rs + C := by
      unfold emptyCoreSosCubic
      field_simp [hmu.ne']
      ring
    have hcoeff : 0 ≤ A - B ^ 2 / (4 * mu) := by
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      linarith
    have h1 : 0 ≤ mu * rs * (rs - B / (2 * mu)) ^ 2 := by positivity
    have h2 : 0 ≤ (A - B ^ 2 / (4 * mu)) * rs := mul_nonneg hcoeff hrs.le
    exact ⟨hid, by linarith⟩
  · intro hdisc
    have hrad_pos : 0 < B ^ 2 - 3 * mu * A := by nlinarith
    have hsq : sqrt (B ^ 2 - 3 * mu * A) ^ 2 = B ^ 2 - 3 * mu * A := sq_sqrt hrad_pos.le
    have hsqrt_pos : 0 < sqrt (B ^ 2 - 3 * mu * A) := sqrt_pos.mpr hrad_pos
    set rp : ℝ := (B + sqrt (B ^ 2 - 3 * mu * A)) / (3 * mu)
    have hrp_pos : 0 < rp := div_pos (by linarith) (by positivity)
    have h2mu_gt : 0 < 2 * mu * rp - B := by
      have hrew : 2 * mu * rp - B = (2 * sqrt (B ^ 2 - 3 * mu * A) - B) / 3 := by
        dsimp only [rp]
        field_simp [hmu.ne']
        ring
      rw [hrew]
      have hgt : B < 2 * sqrt (B ^ 2 - 3 * mu * A) := by
        have hsq_lt : B ^ 2 < (2 * sqrt (B ^ 2 - 3 * mu * A)) ^ 2 := by
          rw [mul_pow, hsq]
          linarith
        nlinarith
      linarith
    have hcrit : 3 * mu * rp ^ 2 - 2 * B * rp + A = 0 := by
      dsimp only [rp]
      field_simp [hmu.ne']
      nlinarith [hsq]
    have hid : ∀ rs : ℝ,
        emptyCoreSosCubic mu A B C rs =
          mu * rs * (rs - rp) ^ 2 + (2 * mu * rp - B) * (rs - rp) ^ 2 +
          emptyCoreSosCubic mu A B C rp := by
      intro rs
      unfold emptyCoreSosCubic
      have hpoly : mu * rs ^ 3 - B * rs ^ 2 + A * rs + C -
          (mu * rs * (rs - rp) ^ 2 + (2 * mu * rp - B) * (rs - rp) ^ 2 +
            (mu * rp ^ 3 - B * rp ^ 2 + A * rp + C)) =
          (rs - rp) * (3 * mu * rp ^ 2 - 2 * B * rp + A) := by ring
      rw [hcrit, mul_zero] at hpoly
      linarith
    refine ⟨hrp_pos, h2mu_gt, hid, ?_⟩
    constructor
    · intro hall
      exact hall rp hrp_pos
    · intro hval rs hrs
      rw [hid rs]
      have h1 : 0 ≤ mu * rs * (rs - rp) ^ 2 := by positivity
      have h2 : 0 ≤ (2 * mu * rp - B) * (rs - rp) ^ 2 := by positivity
      linarith

/-- Reusable single-pivot SoS positivity certificate for any cubic bounded below by
`a rs (rs - p)² + b (rs - p)² + c rs + d` with `a > 0, b ≥ 0, c ≥ 0, d > 0`. -/
theorem single_pivot_sos_pos {mu A B C a p b c d rs : ℝ}
    (hrs : 0 < rs) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d)
    (hmu : a ≤ mu) (hB : B ≤ 2 * a * p - b)
    (hA : a * p ^ 2 - 2 * b * p + c ≤ A) (hC : b * p ^ 2 + d ≤ C) :
    d ≤ emptyCoreSosCubic mu A B C rs ∧ 0 < emptyCoreSosCubic mu A B C rs := by
  have hid : a * rs ^ 3 - (2 * a * p - b) * rs ^ 2 + (a * p ^ 2 - 2 * b * p + c) * rs +
      (b * p ^ 2 + d) =
      a * rs * (rs - p) ^ 2 + b * (rs - p) ^ 2 + c * rs + d := by ring
  have h1 : 0 ≤ a * rs * (rs - p) ^ 2 := by positivity
  have h2 : 0 ≤ b * (rs - p) ^ 2 := by positivity
  have h3 : 0 ≤ c * rs := by positivity
  have hhrs2 : 0 ≤ rs ^ 2 := sq_nonneg rs
  have hhrs3 : 0 ≤ rs ^ 3 := by positivity
  have hge : a * rs ^ 3 - (2 * a * p - b) * rs ^ 2 + (a * p ^ 2 - 2 * b * p + c) * rs +
      (b * p ^ 2 + d) ≤ emptyCoreSosCubic mu A B C rs := by
    unfold emptyCoreSosCubic
    nlinarith
  exact ⟨by linarith, by linarith⟩

/-! ### 3. Complete cross-periodic SoS unbinding certificates (Periods 2, 3, and 4) -/

/-- Global positive sum-of-squares certificates proving ambient empty-core metallic unbinding
across all six Period-2 p-block nonmetals (`B`, `C`, `N`, `O`, `F`, `Ne`) for every `rs > 0`.
Here `F` and `Ne` satisfy the unconditional Case-1 discriminant bound `B² ≤ 4 μ A`. -/
theorem period2_pblock_sos_unbinding {rs : ℝ} (hrs : 0 < rs) :
    0 < emptyCoreSosCubic 0.8180 1.1049 2.3217 0.8520 rs ∧ -- B  (z = 3, r_c = 0.7537)
    0 < emptyCoreSosCubic 1.3035 1.1049 2.7157 0.5743 rs ∧ -- C  (z = 4, r_c = 0.6188)
    0 < emptyCoreSosCubic 1.9055 1.1049 3.0778 0.4142 rs ∧ -- N  (z = 5, r_c = 0.5255)
    0 < emptyCoreSosCubic 2.5963 1.1049 3.4163 0.3117 rs ∧ -- O  (z = 6, r_c = 0.4559)
    0 < emptyCoreSosCubic 3.4026 1.1049 3.7365 0.2433 rs ∧ -- F  (z = 7, r_c = 0.4028)
    0 < emptyCoreSosCubic 4.3245 1.1049 4.0417 0.1955 rs   -- Ne (z = 8, r_c = 0.3611)
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (single_pivot_sos_pos hrs (a := 0.8180) (p := 1.614) (b := 0.318804)
      (c := 0.0031) (d := 0.0215) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  · exact (single_pivot_sos_pos hrs (a := 1.3035) (p := 1.142) (b := 0.261494)
      (c := 0.0021) (d := 0.2332) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  · exact (single_pivot_sos_pos hrs (a := 1.9055) (p := 0.850) (b := 0.161550)
      (c := 0.0028) (d := 0.2974) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  · exact (single_pivot_sos_pos hrs (a := 2.5963) (p := 0.664) (b := 0.031586)
      (c := 0.0021) (d := 0.2977) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  · exact ((cubic_canonical_sos_iff (mu := 3.4026) (A := 1.1049) (B := 3.7365) (C := 0.2433)
      (by norm_num) (by norm_num) (by norm_num)).1 (by norm_num) rs hrs).2
  · exact ((cubic_canonical_sos_iff (mu := 4.3245) (A := 1.1049) (B := 4.0417) (C := 0.1955)
      (by norm_num) (by norm_num) (by norm_num)).1 (by norm_num) rs hrs).2

/-- Global positive sum-of-squares certificates proving ambient empty-core metallic unbinding
across all five Period-3 p-block nonmetals (`Si`, `P`, `S`, `Cl`, `Ar`) for every `rs > 0`,
in exact canonical single-pivot form. -/
theorem period3_pblock_canonical_sos_unbinding {rs : ℝ} (hrs : 0 < rs) :
    0 < emptyCoreSosCubic 0.8911 1.1049 2.7157 1.7418 rs ∧ -- Si (z = 4, r_c = 1.0776)
    0 < emptyCoreSosCubic 1.2439 1.1049 3.0778 1.4175 rs ∧ -- P  (z = 5, r_c = 0.97212)
    0 < emptyCoreSosCubic 1.6366 1.1049 3.4163 1.1801 rs ∧ -- S  (z = 6, r_c = 0.88700)
    0 < emptyCoreSosCubic 2.0889 1.1049 3.7365 0.9985 rs ∧ -- Cl (z = 7, r_c = 0.81589)
    0 < emptyCoreSosCubic 2.5973 1.1049 4.0417 0.8563 rs   -- Ar (z = 8, r_c = 0.75560)
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (single_pivot_sos_pos hrs (a := 0.8911) (p := 1.803) (b := 0.4976066)
      (c := 0.0024) (d := 0.1241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  · exact (single_pivot_sos_pos hrs (a := 1.2439) (p := 1.445) (b := 0.517071)
      (c := 0.0019) (d := 0.3378) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  · exact (single_pivot_sos_pos hrs (a := 1.6366) (p := 1.205) (b := 0.527906)
      (c := 0.0007) (d := 0.4135) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  · exact (single_pivot_sos_pos hrs (a := 2.0889) (p := 1.020) (b := 0.524856)
      (c := 0.0023) (d := 0.4524) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  · exact (single_pivot_sos_pos hrs (a := 2.5973) (p := 0.876) (b := 0.5087696)
      (c := 0.0031) (d := 0.4658) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

/-- Global positive sum-of-squares certificates proving ambient empty-core metallic unbinding
across all six Period-4 p-block elements (`Ga`, `Ge`, `As`, `Se`, `Br`, `Kr`) at the
first-principles closed-`3d¹⁰` 28-electron core diameter `r_c^(28)` for every `rs > 0`.
Notably, `Ga (z = 3)` is also unbound at `r_c^(28) = 1.3244 a₀`, matching its ambient escape into
Peierls-dimerized orthorhombic `α-Ga` (`Cmca`). -/
theorem period4_pblock_sos_unbinding {rs : ℝ} (hrs : 0 < rs) :
    0 < emptyCoreSosCubic 0.6447 1.1049 2.3217 2.6310 rs ∧ -- Ga (z = 3, r_c^(28) = 1.3244)
    0 < emptyCoreSosCubic 0.8954 1.1049 2.7157 2.2505 rs ∧ -- Ge (z = 4, r_c^(28) = 1.2249)
    0 < emptyCoreSosCubic 1.1904 1.1049 3.0778 1.9613 rs ∧ -- As (z = 5, r_c^(28) = 1.1435)
    0 < emptyCoreSosCubic 1.5098 1.1049 3.4163 1.7318 rs ∧ -- Se (z = 6, r_c^(28) = 1.0745)
    0 < emptyCoreSosCubic 1.8654 1.1049 3.7365 1.5444 rs ∧ -- Br (z = 7, r_c^(28) = 1.0147)
    0 < emptyCoreSosCubic 2.2549 1.1049 4.0417 1.3887 rs   -- Kr (z = 8, r_c^(28) = 0.9622)
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (single_pivot_sos_pos hrs (a := 0.6447) (p := 2.133) (b := 0.428590)
      (c := 0.00008) (d := 0.6810) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  · exact (single_pivot_sos_pos hrs (a := 0.8954) (p := 1.793) (b := 0.495204)
      (c := 0.0021) (d := 0.6584) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  · exact (single_pivot_sos_pos hrs (a := 1.1904) (p := 1.521) (b := 0.5433968)
      (c := 0.0039) (d := 0.7041) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  · exact (single_pivot_sos_pos hrs (a := 1.5098) (p := 1.325) (b := 0.584670)
      (c := 0.0036) (d := 0.7053) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  · exact (single_pivot_sos_pos hrs (a := 1.8654) (p := 1.167) (b := 0.6173436)
      (c := 0.0053) (d := 0.7036) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  · exact (single_pivot_sos_pos hrs (a := 2.2549) (p := 1.038) (b := 0.639472)
      (c := 0.0029) (d := 0.6997) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

/-! ### 4. Exact empty-core hydrostatic equation of state and Legendre enthalpy slope -/

/-- Atomic volume `V(z, r_s) = (4 π / 3) z r_s³` in atomic units (`a₀³`). -/
noncomputable def atomicVolume (z rs : ℝ) : ℝ :=
  (4 * π / 3) * z * rs ^ 3

/-- Exact hydrostatic pressure `P_ec(r_s) = -e_ec'(r_s) / (4 π r_s²)` in Hartree / `a₀³`. -/
noncomputable def emptyCorePressure (A B C D s0 rs : ℝ) : ℝ :=
  -emptyCoreEnergyDeriv A B C D s0 rs / (4 * π * rs ^ 2)

/-- Exact atomic-volume derivative, thermodynamic pressure relation
`dE_atom / dr_s = -P_ec(r_s) · dV / dr_s`, and Legendre enthalpy slope `dH / dP = V(r_s(P))`
along any smooth equilibrium compression branch `r_s(P)` satisfying `P_ec(r_s(P)) = P`. -/
theorem empty_core_eos_pressure_and_enthalpy
    {A B C D s0 z E0 rs : ℝ} (hs0 : 0 < s0) (hrs : 0 < rs) :
    HasDerivAt (atomicVolume z) (4 * π * z * rs ^ 2) rs ∧
    HasDerivAt (fun r => E0 + z * emptyCoreEnergy A B C D s0 r)
      (-emptyCorePressure A B C D s0 rs * (4 * π * z * rs ^ 2)) rs ∧
    (∀ {rP : ℝ → ℝ} {P rP' : ℝ},
      0 < rP P →
      HasDerivAt rP rP' P →
      emptyCorePressure A B C D s0 (rP P) = P →
      HasDerivAt (fun p => (E0 + z * emptyCoreEnergy A B C D s0 (rP p)) +
          p * atomicVolume z (rP p))
        (atomicVolume z (rP P)) P) := by
  have hpi_ne : (4 * π * rs ^ 2) ≠ 0 := by positivity
  have hV : HasDerivAt (atomicVolume z) (4 * π * z * rs ^ 2) rs := by
    have hpow : HasDerivAt (fun r : ℝ => r ^ 3) (3 * rs ^ 2) rs := by
      simpa using (hasDerivAt_pow 3 rs)
    convert hpow.const_mul ((4 * π / 3) * z) using 1
    · funext r; unfold atomicVolume; ring
    · ring
  have hE_raw := (empty_core_derivatives_and_bulk_modulus (A := A) (B := B) (C := C)
    (D := D) hs0 hrs).1
  have hE : HasDerivAt (fun r => E0 + z * emptyCoreEnergy A B C D s0 r)
      (-emptyCorePressure A B C D s0 rs * (4 * π * z * rs ^ 2)) rs := by
    convert (hE_raw.const_mul z).const_add E0 using 1
    unfold emptyCorePressure
    field_simp [hpi_ne]
  refine ⟨hV, hE, ?_⟩
  intro rP P rP' hrP_pos hrP_deriv hP_eq
  have hV_at : HasDerivAt (atomicVolume z) (4 * π * z * (rP P) ^ 2) (rP P) := by
    have hpow : HasDerivAt (fun r : ℝ => r ^ 3) (3 * (rP P) ^ 2) (rP P) := by
      simpa using (hasDerivAt_pow 3 (rP P))
    convert hpow.const_mul ((4 * π / 3) * z) using 1
    · funext r; unfold atomicVolume; ring
    · ring
  have hE_at_raw := (empty_core_derivatives_and_bulk_modulus (A := A) (B := B) (C := C)
    (D := D) hs0 hrP_pos).1
  have hpi_at_ne : (4 * π * (rP P) ^ 2) ≠ 0 := by positivity
  have hE_at : HasDerivAt (fun r => E0 + z * emptyCoreEnergy A B C D s0 r)
      (-emptyCorePressure A B C D s0 (rP P) * (4 * π * z * (rP P) ^ 2)) (rP P) := by
    convert (hE_at_raw.const_mul z).const_add E0 using 1
    unfold emptyCorePressure
    field_simp [hpi_at_ne]
  have hE_comp := hE_at.comp P hrP_deriv
  have hV_comp := hV_at.comp P hrP_deriv
  have hPV := (hasDerivAt_id P).mul hV_comp
  convert hE_comp.add hPV using 1
  · funext p; rfl
  · simp only [Function.comp_apply, id_eq]
    rw [hP_eq]
    ring

/-! ### 5. Thermodynamic enthalpy `H = E + P V` bounds and volume-inversion no-crossing theorem -/

/-- Thermodynamic enthalpy transition-pressure and volume-inversion no-crossing theorem.
Let `ΔH(P) = H_met(P) - H_amb(P)` satisfy `ΔH(0) = ΔE₀ > 0` and `ΔH'(P) = V_met(P) - V_amb(P)`
for all `P ≥ 0`:
1. **Volume-collapse prerequisite**: if `V_amb(P) ≤ V_met(P)` for all `P ≥ 0`, then
   `ΔH(P) ≥ ΔE₀ > 0` everywhere (no pressure-induced metallization is possible).
2. **Universal rigid-phase lower bound (`P_EOS ≥ P_rigid`)**: if `V_amb(P) - V_met(P) ≤ ΔV₀`
   for all `P ≥ 0` (with `ΔV₀ > 0`, as holds whenever the ambient phase is softer than the metal),
   then `ΔH(P) ≥ ΔE₀ - P ΔV₀` for all `P ≥ 0`, and any crossing `ΔH(P_EOS) ≤ 0` obeys
   `P_EOS ≥ ΔE₀ / ΔV₀ = P_rigid`.
3. **Volume-inversion no-crossing theorem**: if `V_met(P) ≤ V_amb(P)` on `[0, P_inv]` and
   `V_met(P) ≥ V_amb(P)` on `[P_inv, ∞)` for some `P_inv > 0`, then `ΔH(P) ≥ ΔH(P_inv)` for
   every `P ≥ 0`. In particular, whenever `ΔH(P_inv) > 0` (`W_max := ΔE₀ - ΔH(P_inv) < ΔE₀`),
   no crossing exists at any pressure `P ≥ 0`, and any stabilized metallic enthalpy
   `H_met^true(P) = H_met(P) + E_bs(P)` crossing `H_amb(P)` at `P_tr ≥ 0` must obey the exact
   stabilization lower bound `-E_bs(P_tr) ≥ ΔH(P_inv) = ΔE₀ - W_max`. -/
theorem enthalpy_transition_pressure_bounds_and_no_crossing
    {ΔH V_amb V_met : ℝ → ℝ} {ΔE0 : ℝ}
    (h0 : ΔH 0 = ΔE0) (hΔE0 : 0 < ΔE0)
    (hderiv : ∀ P ≥ 0, HasDerivAt ΔH (V_met P - V_amb P) P) :
    ((∀ P ≥ 0, V_amb P ≤ V_met P) → ∀ P ≥ 0, ΔE0 ≤ ΔH P ∧ 0 < ΔH P) ∧
    (∀ ΔV0 > 0, (∀ P ≥ 0, V_amb P - V_met P ≤ ΔV0) →
      (∀ P ≥ 0, ΔE0 - P * ΔV0 ≤ ΔH P) ∧
      (∀ P_eos ≥ 0, ΔH P_eos ≤ 0 → ΔE0 / ΔV0 ≤ P_eos)) ∧
    (∀ P_inv > 0,
      (∀ P, 0 ≤ P → P ≤ P_inv → V_met P ≤ V_amb P) →
      (∀ P, P_inv ≤ P → V_amb P ≤ V_met P) →
      (∀ P ≥ 0, ΔH P_inv ≤ ΔH P) ∧
      (0 < ΔH P_inv → ∀ P ≥ 0, 0 < ΔH P) ∧
      (∀ (E_bs : ℝ → ℝ) (P_tr : ℝ), 0 ≤ P_tr → ΔH P_tr + E_bs P_tr ≤ 0 →
        ΔH P_inv ≤ -E_bs P_tr)) := by
  have hmono_nonneg : ∀ {a b : ℝ} {f : ℝ → ℝ}, 0 ≤ a → a ≤ b →
      (∀ x ∈ Set.Icc a b, 0 ≤ deriv f x) →
      (∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x) →
      f a ≤ f b := by
    intro a b f _ hab hdp hdiff
    exact monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun x hx => (hdiff x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hdiff x (interior_subset hx)).differentiableWithinAt)
      (fun x hx => hdp x (interior_subset hx))
      (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  refine ⟨?_, ?_, ?_⟩
  · intro hvol P hP
    have hle : ΔH 0 ≤ ΔH P :=
      hmono_nonneg le_rfl hP
        (fun x hx => by
          rw [(hderiv x hx.1).deriv]
          linarith [hvol x hx.1])
        (fun x hx => (hderiv x hx.1).differentiableAt)
    rw [h0] at hle
    exact ⟨hle, by linarith⟩
  · intro ΔV0 hΔV0 hbound
    have hlow : ∀ P ≥ 0, ΔE0 - P * ΔV0 ≤ ΔH P := by
      intro P hP
      let g : ℝ → ℝ := fun p => ΔH p + p * ΔV0
      have hg_deriv : ∀ x ≥ 0, HasDerivAt g (V_met x - V_amb x + ΔV0) x := by
        intro x hx
        have hlin : HasDerivAt (fun p : ℝ => p * ΔV0) ΔV0 x := by
          simpa using (hasDerivAt_id x).mul_const ΔV0
        exact (hderiv x hx).add hlin
      have hle : g 0 ≤ g P :=
        hmono_nonneg le_rfl hP
          (fun x hx => by
            rw [(hg_deriv x hx.1).deriv]
            linarith [hbound x hx.1])
          (fun x hx => (hg_deriv x hx.1).differentiableAt)
      dsimp only [g] at hle
      rw [h0, zero_mul, add_zero] at hle
      linarith
    refine ⟨hlow, ?_⟩
    intro P_eos hP_eos hcross
    have h1 := hlow P_eos hP_eos
    rw [div_le_iff₀ hΔV0]
    linarith
  · intro P_inv hP_inv hdec hinc
    have hmin : ∀ P ≥ 0, ΔH P_inv ≤ ΔH P := by
      intro P hP
      rcases le_total P P_inv with hle | hge
      · -- On [P, P_inv], -ΔH has derivative V_amb - V_met ≥ 0, so -ΔH P ≤ -ΔH P_inv.
        let h_neg : ℝ → ℝ := fun p => -ΔH p
        have hneg : h_neg P ≤ h_neg P_inv :=
          hmono_nonneg (f := h_neg) hP hle
            (fun x hx => by
              have hd : HasDerivAt h_neg (-(V_met x - V_amb x)) x :=
                (hderiv x (le_trans hP hx.1)).neg
              rw [hd.deriv]
              linarith [hdec x (le_trans hP hx.1) hx.2])
            (fun x hx => (hderiv x (le_trans hP hx.1)).neg.differentiableAt)
        dsimp only [h_neg] at hneg
        linarith
      · exact hmono_nonneg hP_inv.le hge
          (fun x hx => by
            rw [(hderiv x (le_trans hP_inv.le hx.1)).deriv]
            linarith [hinc x hx.1])
          (fun x hx => (hderiv x (le_trans hP_inv.le hx.1)).differentiableAt)
    refine ⟨hmin, ?_, ?_⟩
    · intro hpos P hP
      linarith [hmin P hP]
    · intro E_bs P_tr hPtr hcross
      linarith [hmin P_tr hPtr]

/-! ### 6. Second-order Lindhard band-structure stabilization sign -/

/-- Every reciprocal-lattice Bragg shell in Ashcroft's second-order band-structure energy
`(Ω / 2) |S(G)|² |w₀(G)|² χ(G)` with atomic volume `Ω > 0` and negative Lindhard response
`χ(G) ≤ 0` is nonpositive, so second-order band-structure scattering universally lowers the
metallic energy relative to the first-order SoS bound. -/
theorem second_order_band_energy_nonpositive {ι : Type*} (s : Finset ι)
    (Ω : ℝ) (hΩ : 0 < Ω) (S2 w0 chi : ι → ℝ)
    (hS2 : ∀ i ∈ s, 0 ≤ S2 i) (hchi : ∀ i ∈ s, chi i ≤ 0) :
    (∑ i ∈ s, (Ω / 2) * S2 i * (w0 i) ^ 2 * chi i) ≤ 0 := by
  apply Finset.sum_nonpos
  intro i hi
  have hfac : 0 ≤ (Ω / 2) * S2 i * (w0 i) ^ 2 := by
    have hS := hS2 i hi
    have hw : 0 ≤ (w0 i) ^ 2 := sq_nonneg (w0 i)
    positivity
  exact mul_nonpos_of_nonneg_of_nonpos hfac (hchi i hi)

/-- Exact energy-gap decomposition between the bare first-order empty-core energy gap
`ΔE_bare = E_coh^amb - E_coh*` and the true thermodynamic gap `ΔE_true`, isolating the
required second-order band-structure / covalent-release stabilization energy `E_bs_req`. -/
theorem band_structure_energy_decomposition_identity
    (Ecoh_amb Ecoh_star dE_true E_bs_req : ℝ)
    (hdef : E_bs_req = (-Ecoh_amb + dE_true) - (-Ecoh_star)) :
    Ecoh_amb - Ecoh_star = dE_true + (-E_bs_req) := by
  linarith

end DoubleSpacetimeTheory
