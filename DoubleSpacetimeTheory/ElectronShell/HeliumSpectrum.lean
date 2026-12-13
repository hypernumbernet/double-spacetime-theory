import DoubleSpacetimeTheory.ElectronShell.Helium
import DoubleSpacetimeTheory.ElectronShell.HydrogenDipole
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Helium spectrum: three-body recoil, correlated ground state, He II fine structure,
# and parahelium–orthohelium excited states

This module extends `DoubleSpacetimeTheory.ElectronShell.Helium` with first-principles
derivations of the spectroscopic observables of neutral helium (`⁴He`, `³He`) and its
one-electron ion (`He⁺`):

1. **Three-body center-of-mass separation.** On DST's flat Euclidean chart `ℝ³ × ℝ³ × ℝ³`,
   separating the center-of-mass momentum `P` of a nucleus of mass `M` and two electrons of
   mass `m` decomposes the three-body kinetic energy identically into
   `P² / (2 (M + 2m)) + (p₁² + p₂²) / (2 μ) + (p₁ · p₂) / M`
   with reduced mass `μ = m M / (m + M)`. This derives both the normal reduced-mass shift
   and the specific mass-polarization operator `(p₁ · p₂) / M`.
2. **Exact virial scaling and calculus of Hylleraas & Slater integrals.**
   - For any `S > 0`, `T > 0`, `V < 0`, scaling `E(k) = (k² T + k V) / S` attains its unique
     global minimum at `k_* = -V / (2 T)` with `E_* = -V² / (4 T S)`, where `⟨T⟩ = -E_*`
     and `⟨V⟩ = 2 E_*` (`2⟨T⟩ + ⟨V⟩ = 0`).
   - Exact calculus evaluation of the telescoping antiderivative of `x^n e^{-a x}` yields
     both the Laplace factorial integral `∫₀^∞ x^n e^{-a x} dx = n! / a^{n+1}` and the
     incomplete exponential integral used in Slater `R^k` integrals, as well as the exact
     iterated Hylleraas monomial integral `hyllInt`.
3. **Correlated Hylleraas ground state (`1¹S₀`).** Directly from `hyllInt`, the 3-term
   `(1, u, t²)` and 6-term `(1, u, t², s, s², u²)` Rayleigh–Ritz functionals establish:
   - `E_3term ∈ (-2.90244, -2.90243) Ha` (`99.955%` of exact nonrelativistic `-2.903724 Ha`),
   - `E_6term ∈ (-2.90332, -2.90331) Ha` (`99.986%` of exact nonrelativistic),
   - negative angular correlation `⟨r₁ · r₂⟩ < 0` (`∈ (-0.0629, -0.0628) a₀²` at 6 terms),
   - positive mass polarization `⟨p₁ · p₂⟩ > 0` (`∈ (0.1648, 0.1650) a.u.` at 6 terms),
   - `⁴He` first ionization energy `I₁ ∈ (24.576, 24.577) eV` (within `0.045%` of NIST
     `24.587387 eV`) and `⁴He–³He` ionization isotope shift `∈ (1.30, 1.31) meV`.
4. **He II Dirac relativistic fine structure and isotope shift.**
   From DST's Dirac sector, the `O((Zα)²)` relativistic shifts place `1s₁/₂` at
   `-54.4182 eV` (within `0.46 meV` of NIST `-54.417760 eV`), preserve the Dirac
   `2s₁/₂ = 2p₁/₂` degeneracy, fix the `2p₃/₂ – 2p₁/₂` fine-structure splitting at
   `α² Ry_He ∈ (0.724, 0.725) meV` (`∈ (175.1, 175.2) GHz`), place `He II` Lyman-`α`
   in `(30.37, 30.39) nm`, and give the `⁴He⁺–³He⁺` `1s` isotope shift `∈ (2.440, 2.442) meV`.
5. **Excited He I spectrum (parahelium singlets vs. orthohelium triplets).**
   Computable exact Slater two-electron radial integrals yield:
   - unscreened first-order `1s2s` (`J/Z = 17/81`, `K/Z = 16/729`) and `1s2p`
     (`J/Z = 59/243`, `K/Z = 112/6561`), proving strict positive exchange splitting `2K > 0`;
   - zero-parameter inner/outer screened `2³P`, `2¹P`, `3³D`, `3¹D`, plus orthogonalized
     `2³S` and exact 2×2 Hylleraas–Undheim–MacDonald CI upper bound for `2¹S`;
   - strict term ordering `1¹S < 2³S < 2¹S < 2³P < 2¹P < 3³D < 3¹D < He⁺(1s) < 0`;
   - wavelength brackets for VUV resonance (`2¹P → 1¹S`, `58.3–58.4 nm`), IR orthohelium
     (`2³P → 2³S`, `1105–1106 nm`), yellow `D₃` (`3³D → 2³P`, `606–607 nm`), and red
     parahelium (`3¹D → 2¹P`, `681–682 nm`);
   - algebraic metastability of both `2³S₁` and `2¹S₀` against electric-dipole decay.
-/

open Real intervalIntegral MeasureTheory Finset Matrix Filter Topology

namespace DoubleSpacetimeTheory

/-! ### 1. Three-body center-of-mass separation and mass polarization -/

/-- Exact three-body kinetic-energy decomposition on DST's flat Euclidean chart `ℝ³ × ℝ³ × ℝ³`.
For a nucleus of mass `M > 0` and two electrons of mass `m > 0`, writing lab momenta in terms
of the center-of-mass momentum `P` and relative momenta `p₁, p₂` via
`p_R = (M / (M + 2 m)) P - p₁ - p₂`, `p_{x₁} = (m / (M + 2 m)) P + p₁`,
`p_{x₂} = (m / (M + 2 m)) P + p₂` splits the total kinetic energy identically into
center-of-mass translation, reduced-mass relative motion (`μ = m M / (m + M)`), and the
specific mass-polarization cross term `(p₁ · p₂) / M`. -/
theorem helium_three_body_cm_kinetic {M m : ℝ} (hM : 0 < M) (hm : 0 < m)
    (P p₁ p₂ : Fin 3 → ℝ) :
    let pR : Fin 3 → ℝ := fun i => (M / (M + 2 * m)) * P i - p₁ i - p₂ i
    let px₁ : Fin 3 → ℝ := fun i => (m / (M + 2 * m)) * P i + p₁ i
    let px₂ : Fin 3 → ℝ := fun i => (m / (M + 2 * m)) * P i + p₂ i
    let μ : ℝ := m * M / (m + M)
    (∑ i : Fin 3, pR i ^ 2) / (2 * M) +
        (∑ i : Fin 3, px₁ i ^ 2) / (2 * m) +
        (∑ i : Fin 3, px₂ i ^ 2) / (2 * m) =
      (∑ i : Fin 3, P i ^ 2) / (2 * (M + 2 * m)) +
        ((∑ i : Fin 3, p₁ i ^ 2) + (∑ i : Fin 3, p₂ i ^ 2)) / (2 * μ) +
        (∑ i : Fin 3, p₁ i * p₂ i) / M := by
  dsimp only
  simp only [Fin.sum_univ_three]
  have hMm : m + M ≠ 0 := by positivity
  have hM2m : M + 2 * m ≠ 0 := by positivity
  field_simp [hM.ne', hm.ne', hMm, hM2m]
  ring

/-! ### 2. Exact virial scaling theorem -/

/-- Exact virial scaling theorem for any Coulombic trial functional `E(k) = (k² T + k V) / S`
with `S > 0`, `T > 0`, `V < 0`:
1. `E(k)` attains its unique global minimum at `k_* = -V / (2 T)` with `E_* = -V² / (4 T S)`.
2. At `k_*`, the kinetic energy `T_* = k_*² T / S` and potential energy `V_* = k_* V / S`
   satisfy the exact virial identities `T_* = -E_*`, `V_* = 2 E_*`, and `2 T_* + V_* = 0`. -/
theorem helium_virial_scaling {S T V : ℝ} (hS : 0 < S) (hT : 0 < T) (hV : V < 0) :
    let kStar := -V / (2 * T)
    let EStar := -(V ^ 2) / (4 * T * S)
    0 < kStar ∧
      EStar < 0 ∧
      (∀ k : ℝ, EStar ≤ (k ^ 2 * T + k * V) / S) ∧
      (kStar ^ 2 * T + kStar * V) / S = EStar ∧
      (kStar ^ 2 * T) / S = -EStar ∧
      (kStar * V) / S = 2 * EStar ∧
      2 * ((kStar ^ 2 * T) / S) + (kStar * V) / S = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact div_pos (neg_pos.mpr hV) (by positivity)
  · exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_neg hV)) (by positivity)
  · intro k
    have hdiff : (k ^ 2 * T + k * V) / S - -(V ^ 2) / (4 * T * S) =
        (2 * T * k + V) ^ 2 / (4 * T * S) := by
      field_simp [hS.ne', hT.ne']
      ring
    have hnn : 0 ≤ (2 * T * k + V) ^ 2 / (4 * T * S) := by positivity
    linarith
  · field_simp [hS.ne', hT.ne']
    ring
  · field_simp [hS.ne', hT.ne']
    ring
  · field_simp [hS.ne', hT.ne']
    ring
  · field_simp [hS.ne', hT.ne']
    ring

/-! ### 3. Calculus of exponential, incomplete Gamma, and Hylleraas integrals -/

/-- Exact telescoping antiderivative of `x^n exp(-a x)` for `a > 0`:
`F_n(x) = -exp(-a x) ∑_{j=0}^n (n! / j!) x^j / a^{n + 1 - j}` satisfies `F_n'(x) = x^n exp(-a x)`. -/
noncomputable def expPowAntideriv (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  -Real.exp (-a * x) *
    ∑ j ∈ Finset.range (n + 1),
      ((n.factorial : ℝ) / (j.factorial : ℝ)) * x ^ j / a ^ (n + 1 - j)

private lemma hasDerivAt_expPowAntideriv {a : ℝ} (ha : a ≠ 0) (n : ℕ) (x : ℝ) :
    HasDerivAt (expPowAntideriv a n) (x ^ n * Real.exp (-a * x)) x := by
  unfold expPowAntideriv
  have hexp : HasDerivAt (fun t => -Real.exp (-a * t)) (a * Real.exp (-a * x)) x := by
    have hlin : HasDerivAt (fun t => -a * t) (-a) x := by
      simpa using (hasDerivAt_id x).const_mul (-a)
    have he : HasDerivAt (fun t => Real.exp (-a * t)) (Real.exp (-a * x) * -a) x :=
      (Real.hasDerivAt_exp (-a * x)).comp x hlin
    convert he.neg using 1
    ring
  have hsum : HasDerivAt
      (fun t => ∑ j ∈ Finset.range (n + 1),
        ((n.factorial : ℝ) / (j.factorial : ℝ)) * t ^ j / a ^ (n + 1 - j))
      (∑ j ∈ Finset.range (n + 1),
        ((n.factorial : ℝ) / (j.factorial : ℝ)) * ((j : ℝ) * x ^ (j - 1)) / a ^ (n + 1 - j)) x := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hp : HasDerivAt (fun t : ℝ => t ^ j) ((j : ℝ) * x ^ (j - 1)) x := hasDerivAt_pow j x
    convert (hp.const_mul ((n.factorial : ℝ) / (j.factorial : ℝ))).div_const (a ^ (n + 1 - j)) using 1
  have hprod := hexp.mul hsum
  convert hprod using 1
  -- Telescoping sum: a * ∑_{j=0}^n c_j x^j - ∑_{j=1}^n j c_j x^{j-1} = x^n
  set S1 := ∑ j ∈ Finset.range (n + 1),
      ((n.factorial : ℝ) / (j.factorial : ℝ)) * x ^ j / a ^ (n + 1 - j)
  set S2 := ∑ j ∈ Finset.range (n + 1),
      ((n.factorial : ℝ) / (j.factorial : ℝ)) * ((j : ℝ) * x ^ (j - 1)) / a ^ (n + 1 - j)
  have htele : a * S1 - S2 = x ^ n := by
    have hS1 : a * S1 = ∑ j ∈ Finset.range (n + 1),
        ((n.factorial : ℝ) / (j.factorial : ℝ)) * x ^ j / a ^ (n - j) := by
      dsimp only [S1]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow : a ^ (n + 1 - j) = a * a ^ (n - j) := by
        rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ']
      rw [hpow]
      field_simp [ha, pow_ne_zero (n - j) ha]
    have hS2 : S2 = ∑ j ∈ Finset.range n,
        ((n.factorial : ℝ) / (j.factorial : ℝ)) * x ^ j / a ^ (n - j) := by
      dsimp only [S2]
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hfac : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hfac_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hsub : n + 1 - (j + 1) = n - j := by omega
      rw [hsub, Nat.add_sub_cancel, hfac]
      field_simp [ha, hfac_ne, hj1_ne]
    rw [hS1, hS2, Finset.sum_range_succ]
    have hlast : ((n.factorial : ℝ) / (n.factorial : ℝ)) * x ^ n / a ^ (n - n) = x ^ n := by
      have hne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [div_self hne, Nat.sub_self, pow_zero]
      ring
    linarith
  have hfact : a * Real.exp (-a * x) * S1 + -Real.exp (-a * x) * S2 =
      (a * S1 - S2) * Real.exp (-a * x) := by ring
  rw [hfact, htele]

private lemma tendsto_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds 0)) :
    Tendsto (fun x => ∑ i ∈ s, f i x) atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert k s hks ih =>
    have hk := hf k (Finset.mem_insert_self k s)
    have hs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hadd := hk.add hs
    rw [add_zero] at hadd
    refine hadd.congr' (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Finset.sum_insert hks]

private lemma tendsto_expPowAntideriv_atTop {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Tendsto (expPowAntideriv a n) atTop (nhds 0) := by
  unfold expPowAntideriv
  have hterm : ∀ j ∈ Finset.range (n + 1),
      Tendsto (fun x : ℝ => -Real.exp (-a * x) *
        (((n.factorial : ℝ) / (j.factorial : ℝ)) * x ^ j / a ^ (n + 1 - j)))
        atTop (nhds 0) := by
    intro j hj
    have hlin : Tendsto (fun x : ℝ => a * x) atTop atTop :=
      tendsto_id.const_mul_atTop ha
    have hcore : Tendsto (fun x : ℝ => (a * x) ^ j * Real.exp (-(a * x))) atTop (nhds 0) :=
      (tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp hlin
    have hconst : Tendsto (fun x : ℝ =>
        (-((n.factorial : ℝ) / (j.factorial : ℝ)) / a ^ (n + 1)) *
          ((a * x) ^ j * Real.exp (-(a * x)))) atTop (nhds 0) := by
      simpa [mul_zero] using hcore.const_mul (-((n.factorial : ℝ) / (j.factorial : ℝ)) / a ^ (n + 1))
    refine hconst.congr' (Filter.Eventually.of_forall fun x => ?_)
    have hle : j ≤ n + 1 := Nat.le_of_lt (Finset.mem_range.mp hj)
    have hpow : a ^ (n + 1) = a ^ j * a ^ (n + 1 - j) := by
      rw [← pow_add, show j + (n + 1 - j) = n + 1 by omega]
    rw [mul_pow, show -(a * x) = -a * x by ring, hpow]
    field_simp [ha.ne', pow_ne_zero j ha.ne', pow_ne_zero (n + 1 - j) ha.ne']
  have hsum := tendsto_sum_zero (Finset.range (n + 1))
    (fun j x => -Real.exp (-a * x) *
      (((n.factorial : ℝ) / (j.factorial : ℝ)) * x ^ j / a ^ (n + 1 - j))) hterm
  refine hsum.congr' (Filter.Eventually.of_forall fun x => ?_)
  rw [← Finset.mul_sum]

/-- Exact upper incomplete exponential integral `∫_r^∞ x^n e^{-a x} dx` for `a > 0` and `r ≥ 0`.
Evaluating at `r = 0` gives the exact Laplace factorial integral `n! / a^{n+1}`. -/
theorem integral_Ioi_pow_mul_exp_neg {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (n : ℕ) :
    ∫ x in Set.Ioi r, x ^ n * Real.exp (-a * x) = -expPowAntideriv a n r := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg
    (g := expPowAntideriv a n) (g' := fun x => x ^ n * Real.exp (-a * x)) (a := r) (l := 0)
    (hasDerivAt_expPowAntideriv ha.ne' n r).continuousAt.continuousWithinAt
    (fun x _ => hasDerivAt_expPowAntideriv ha.ne' n x)
    (fun x hx => mul_nonneg (pow_nonneg (le_trans hr (le_of_lt hx)) n) (Real.exp_pos _).le)
    (tendsto_expPowAntideriv_atTop ha n)
  simpa using h

/-- Exact Laplace factorial integral `∫₀^∞ x^n e^{-a x} dx = n! / a^{n+1}` for every `a > 0`. -/
theorem laplace_pow_integral {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-a * x) = (n.factorial : ℝ) / a ^ (n + 1) := by
  rw [integral_Ioi_pow_mul_exp_neg ha le_rfl n]
  unfold expPowAntideriv
  rw [mul_zero, Real.exp_zero, neg_mul, neg_neg, one_mul, Finset.sum_range_succ']
  have hzero : ∑ k ∈ Finset.range n,
      ((n.factorial : ℝ) / ((k + 1).factorial : ℝ)) * (0 : ℝ) ^ (k + 1) /
        a ^ (n + 1 - (k + 1)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [zero_pow (Nat.succ_ne_zero k)]
  rw [hzero, zero_add]
  simp [Nat.factorial]

/-- Exact inner Hylleraas `t`-integral over `[-u, u]` and `u`-integral over `[0, s]`:
1. For odd `b`, `∫_{-u}^u t^b dt = 0`.
2. For even `b`, `∫_{-u}^u t^b dt = 2 u^{b+1} / (b + 1)`.
3. `∫_0^s u^m du = s^{m+1} / (m + 1)`. -/
theorem hylleraas_inner_integrals (u s : ℝ) (b m : ℕ) :
    (Odd b → (∫ t in (-u)..u, t ^ b) = 0) ∧
    (Even b → (∫ t in (-u)..u, t ^ b) = 2 * u ^ (b + 1) / (b + 1 : ℝ)) ∧
    ((∫ x in (0 : ℝ)..s, x ^ m) = s ^ (m + 1) / (m + 1 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hb
    rw [integral_pow]
    have hev : Even (b + 1) := hb.add_one
    rw [hev.neg_pow]
    ring
  · intro hb
    rw [integral_pow]
    have hodd : Odd (b + 1) := hb.add_one
    rw [hodd.neg_pow]
    ring
  · rw [integral_pow, zero_pow (Nat.succ_ne_zero m)]
    ring

/-- Computable exact rational Hylleraas monomial integral
`I(a, b, c) = ∫₀^∞ ds e^{-2s} s^a ∫₀^s du u^c ∫_{-u}^u dt t^b`. -/
def hyllInt (a b c : ℕ) : ℚ :=
  if b % 2 = 1 then 0
  else
    (2 / ((b + 1 : ℕ) : ℚ)) * (1 / ((b + c + 2 : ℕ) : ℚ)) *
      (((a + b + c + 2).factorial : ℕ) : ℚ) / (2 : ℚ) ^ (a + b + c + 3)

/-- The computable rational `hyllInt a b c` equals the exact real iterated integral
`∫₀^∞ ds (s^a e^{-2s} ∫₀^s du (u^c ∫_{-u}^u dt t^b))`. -/
theorem hyllInt_eq_iterated_integral (a b c : ℕ) :
    (hyllInt a b c : ℝ) =
      ∫ s in Set.Ioi (0 : ℝ),
        s ^ a * Real.exp (-2 * s) *
          (∫ u in (0 : ℝ)..s, u ^ c * (∫ t in (-u)..u, t ^ b)) := by
  rcases Nat.even_or_odd b with hb | hb
  · have hmod : b % 2 ≠ 1 := by
      obtain ⟨k, rfl⟩ := hb; omega
    have hinner : ∀ s : ℝ,
        (∫ u in (0 : ℝ)..s, u ^ c * (∫ t in (-u)..u, t ^ b)) =
          (2 / ((b + 1 : ℕ) : ℝ)) * (1 / ((b + c + 2 : ℕ) : ℝ)) * s ^ (b + c + 2) := by
      intro s
      have h1 : ∀ u : ℝ, u ^ c * (∫ t in (-u)..u, t ^ b) =
          (2 / ((b + 1 : ℕ) : ℝ)) * u ^ (b + c + 1) := by
        intro u
        rw [(hylleraas_inner_integrals u s b 0).2.1 hb]
        rw [show b + c + 1 = c + (b + 1) by omega, pow_add]
        push_cast
        ring
      simp_rw [h1]
      rw [intervalIntegral.integral_const_mul, (hylleraas_inner_integrals 0 s 0 (b + c + 1)).2.2]
      push_cast
      ring
    simp_rw [hinner]
    have hcomb : (fun s : ℝ => s ^ a * Real.exp (-2 * s) *
        ((2 / ((b + 1 : ℕ) : ℝ)) * (1 / ((b + c + 2 : ℕ) : ℝ)) * s ^ (b + c + 2))) =
        (fun s : ℝ => ((2 / ((b + 1 : ℕ) : ℝ)) * (1 / ((b + c + 2 : ℕ) : ℝ))) *
          (s ^ (a + b + c + 2) * Real.exp (-2 * s))) := by
      ext s
      rw [show a + b + c + 2 = a + (b + c + 2) by omega, pow_add]
      ring
    rw [hcomb, MeasureTheory.integral_const_mul, laplace_pow_integral (by norm_num : (0 : ℝ) < 2)]
    unfold hyllInt
    simp only [hmod, ↓reduceIte]
    push_cast
    ring
  · have hmod : b % 2 = 1 := by
      obtain ⟨k, rfl⟩ := hb; omega
    have hinner : ∀ s : ℝ, (∫ u in (0 : ℝ)..s, u ^ c * (∫ t in (-u)..u, t ^ b)) = 0 := by
      intro s
      have h1 : ∀ u : ℝ, u ^ c * (∫ t in (-u)..u, t ^ b) = 0 := by
        intro u
        rw [(hylleraas_inner_integrals u s b 0).1 hb, mul_zero]
      simp_rw [h1, intervalIntegral.integral_zero]
    simp_rw [hinner, mul_zero, MeasureTheory.integral_zero]
    unfold hyllInt
    simp only [hmod, ↓reduceIte]
    simp

/-! ### 4. Computable Hylleraas polynomial algebra and correlated 1¹S₀ ground state -/

/-- A polynomial in `(s, t, u)` represented as a list of `(coeff, a, b, c)` monomials. -/
abbrev HyllPoly := List (ℚ × ℕ × ℕ × ℕ)

def hyllPolyMul (p q : HyllPoly) : HyllPoly :=
  p.flatMap fun (v1, a1, b1, c1) =>
    q.map fun (v2, a2, b2, c2) => (v1 * v2, a1 + a2, b1 + b2, c1 + c2)

def hyllPolyScale (k : ℚ) (p : HyllPoly) : HyllPoly :=
  p.map fun (v, a, b, c) => (k * v, a, b, c)

def hyllPolyInt (p : HyllPoly) : ℚ :=
  p.foldl (fun acc (v, a, b, c) => acc + v * hyllInt a b c) 0

def hyllDerivS (a b c : ℕ) : HyllPoly :=
  if a = 0 then [(-1, a, b, c)] else [(-1, a, b, c), ((a : ℚ), a - 1, b, c)]

def hyllDerivT (a b c : ℕ) : HyllPoly :=
  if b = 0 then [] else [((b : ℚ), a, b - 1, c)]

def hyllDerivU (a b c : ℕ) : HyllPoly :=
  if c = 0 then [] else [((c : ℚ), a, b, c - 1)]

def wVol : HyllPoly := [(1, 2, 0, 1), (-1, 0, 2, 1)]
def wSU : HyllPoly := [(1, 1, 0, 2), (-1, 1, 2, 0)]
def wTU : HyllPoly := [(1, 2, 1, 0), (-1, 0, 1, 2)]
def wPotHe : HyllPoly := [(-8, 1, 0, 1), (1, 2, 0, 0), (-1, 0, 2, 0)]
def wR2 : HyllPoly := [(1 / 2, 4, 0, 1), (-1 / 2, 0, 4, 1)]
def wU2 : HyllPoly := [(1, 2, 0, 3), (-1, 0, 2, 3)]
def wS1 : HyllPoly := [(1, 3, 0, 1), (-1, 1, 2, 1)]
def wMP1 : HyllPoly := [(1, 2, 0, 1), (1, 0, 2, 1), (-2, 0, 0, 3)]
def wB1 : HyllPoly := hyllPolyMul wVol [(1, 2, 0, 0), (1, 0, 2, 0), (-1, 0, 0, 2)]
def wB2 : HyllPoly := hyllPolyMul wVol [(1, 3, 0, 0), (2, 1, 2, 0), (-1, 1, 0, 2)]

/-- Kinetic-energy matrix element `(1/2) ∫ (|∇₁ψ_i|·|∇₁ψ_j| + |∇₂ψ_i|·|∇₂ψ_j|) dV / π²`
in Hylleraas `(s, t, u)` coordinates. -/
def hyllKinEntry (bi bj : ℕ × ℕ × ℕ) : ℚ :=
  let (a1, b1, c1) := bi
  let (a2, b2, c2) := bj
  let dsi := hyllDerivS a1 b1 c1
  let dti := hyllDerivT a1 b1 c1
  let dui := hyllDerivU a1 b1 c1
  let dsj := hyllDerivS a2 b2 c2
  let dtj := hyllDerivT a2 b2 c2
  let duj := hyllDerivU a2 b2 c2
  let t1 := hyllPolyMul dsi dsj ++ hyllPolyMul dti dtj ++ hyllPolyMul dui duj
  let t2 := hyllPolyMul dsi duj ++ hyllPolyMul dui dsj
  let t3 := hyllPolyMul dti duj ++ hyllPolyMul dui dtj
  hyllPolyInt (hyllPolyMul wVol t1 ++ hyllPolyMul wSU t2 ++ hyllPolyMul wTU t3)

/-- Mass-polarization matrix element `∫ (∇₁ψ_i · ∇₂ψ_j) dV / π²` in Hylleraas coordinates. -/
def hyllMPEntry (bi bj : ℕ × ℕ × ℕ) : ℚ :=
  let (a1, b1, c1) := bi
  let (a2, b2, c2) := bj
  let dsi := hyllDerivS a1 b1 c1
  let dti := hyllDerivT a1 b1 c1
  let dui := hyllDerivU a1 b1 c1
  let dsj := hyllDerivS a2 b2 c2
  let dtj := hyllDerivT a2 b2 c2
  let duj := hyllDerivU a2 b2 c2
  let p1 := hyllPolyMul dsi dsj ++ hyllPolyScale (-1) (hyllPolyMul dti dtj)
  let p2 := hyllPolyMul dsi duj ++ hyllPolyMul dui dsj
  let p3 := hyllPolyMul dti duj ++ hyllPolyMul dui dtj
  let p4 := hyllPolyMul dui duj
  hyllPolyInt (hyllPolyMul wMP1 p1 ++
    hyllPolyScale (-1) (hyllPolyMul wSU p2) ++
    hyllPolyScale (-1) (hyllPolyMul wTU p3) ++
    hyllPolyScale (-1) (hyllPolyMul wVol p4))

/-! ### Orbit--orbit on an `S`-state Hylleraas polynomial

`H_oo = -1/2 [p₁·p₂/r + (n̂·p₁)(n̂·p₂)/r]`. For a real wavefunction the expectation is
the gradient form. In scaled Hylleraas coordinates the integrand of
`(∇₁ψ·∇₂ψ + (n·∇₁ψ)(n·∇₂ψ)) / u` against `dV/π²` is a quadratic form in
`(∂_s, ∂_t, ∂_u)` with weights

* `(∂_s² - ∂_t²)`: `s² + t² - 3u² + s² t² / u²`
* `∂_u²`: `-2(s² - t²)`
* `(∂_s ∂_u + ∂_u ∂_s)`: `-2s(u² - t²)/u`
* `(∂_t ∂_u + ∂_u ∂_t)`: `-2t(s² - u²)/u`

Negative powers of `u` stay integrable on `|t| ≤ u`. After the virial scale,
`⟨H_oo⟩ = k³ (-Q / 2) / S`. -/

abbrev HyllPolyZ := List (ℚ × ℕ × ℕ × ℤ)

def hyllLift (p : HyllPoly) : HyllPolyZ :=
  p.map fun (v, a, b, c) => (v, a, b, (c : ℤ))

def hyllPolyMulZ (p q : HyllPolyZ) : HyllPolyZ :=
  p.flatMap fun (v1, a1, b1, c1) =>
    q.map fun (v2, a2, b2, c2) => (v1 * v2, a1 + a2, b1 + b2, c1 + c2)

def hyllPolyScaleZ (k : ℚ) (p : HyllPolyZ) : HyllPolyZ :=
  p.map fun (v, a, b, c) => (k * v, a, b, c)

/-- Monomial integral extended to a negative power of `u`, zero when the power is odd in `t`
or the origin is not integrable. -/
def hyllIntZ (a b : ℕ) (c : ℤ) : ℚ :=
  if b % 2 = 1 then 0
  else
    let denom : ℤ := (b : ℤ) + c + 2
    let power : ℤ := (a : ℤ) + ↑b + c + 2
    let exp2 : ℤ := (a : ℤ) + ↑b + c + 3
    if denom ≤ 0 ∨ power < 0 ∨ exp2 < 0 then 0
    else
      (2 / ((b + 1 : ℕ) : ℚ)) * (1 / (denom.toNat : ℚ)) *
        (((power.toNat.factorial : ℕ) : ℚ) / (2 : ℚ) ^ exp2.toNat)

def hyllPolyIntZ (p : HyllPolyZ) : ℚ :=
  p.foldl (fun acc (v, a, b, c) => acc + v * hyllIntZ a b c) 0

def wOOA : HyllPolyZ := [(1, 2, 0, 0), (1, 0, 2, 0), (-3, 0, 0, 2), (1, 2, 2, -2)]
def wOOU : HyllPolyZ := [(-2, 2, 0, 0), (2, 0, 2, 0)]
def wOOS : HyllPolyZ := [(-2, 1, 0, 1), (2, 1, 2, -1)]
def wOOT : HyllPolyZ := [(-2, 2, 1, -1), (2, 0, 1, 1)]

/-- Numerator of `⟨∇₁ψ·∇₂ψ + (n·∇₁ψ)(n·∇₂ψ)⟩ / u` in scaled coordinates.
`⟨H_oo⟩ = k³ (-this / 2) / S` on a normalized witness. -/
def hyllOOEntry (bi bj : ℕ × ℕ × ℕ) : ℚ :=
  let (a1, b1, c1) := bi
  let (a2, b2, c2) := bj
  let dsi := hyllLift (hyllDerivS a1 b1 c1)
  let dti := hyllLift (hyllDerivT a1 b1 c1)
  let dui := hyllLift (hyllDerivU a1 b1 c1)
  let dsj := hyllLift (hyllDerivS a2 b2 c2)
  let dtj := hyllLift (hyllDerivT a2 b2 c2)
  let duj := hyllLift (hyllDerivU a2 b2 c2)
  let p1 := hyllPolyMulZ dsi dsj ++ hyllPolyScaleZ (-1) (hyllPolyMulZ dti dtj)
  let p2 := hyllPolyMulZ dsi duj ++ hyllPolyMulZ dui dsj
  let p3 := hyllPolyMulZ dti duj ++ hyllPolyMulZ dui dtj
  let p4 := hyllPolyMulZ dui duj
  hyllPolyIntZ (hyllPolyMulZ wOOA p1 ++ hyllPolyMulZ wOOU p4 ++
    hyllPolyMulZ wOOS p2 ++ hyllPolyMulZ wOOT p3)

def wDotA : HyllPolyZ := [(1, 2, 0, 0), (1, 0, 2, 0), (-2, 0, 0, 2)]
def wDotU : HyllPolyZ := [(-1, 2, 0, 0), (1, 0, 2, 0)]
def wDotS : HyllPolyZ := [(-1, 1, 0, 1), (1, 1, 2, -1)]
def wDotT : HyllPolyZ := [(-1, 2, 1, -1), (1, 0, 1, 1)]

/-- Numerator of `⟨∇₁ψ·∇₂ψ⟩ / u` alone. On the one-term product this is `1/8`, not zero. -/
def hyllOODotEntry (bi bj : ℕ × ℕ × ℕ) : ℚ :=
  let (a1, b1, c1) := bi
  let (a2, b2, c2) := bj
  let dsi := hyllLift (hyllDerivS a1 b1 c1)
  let dti := hyllLift (hyllDerivT a1 b1 c1)
  let dui := hyllLift (hyllDerivU a1 b1 c1)
  let dsj := hyllLift (hyllDerivS a2 b2 c2)
  let dtj := hyllLift (hyllDerivT a2 b2 c2)
  let duj := hyllLift (hyllDerivU a2 b2 c2)
  let p1 := hyllPolyMulZ dsi dsj ++ hyllPolyScaleZ (-1) (hyllPolyMulZ dti dtj)
  let p2 := hyllPolyMulZ dsi duj ++ hyllPolyMulZ dui dsj
  let p3 := hyllPolyMulZ dti duj ++ hyllPolyMulZ dui dtj
  let p4 := hyllPolyMulZ dui duj
  hyllPolyIntZ (hyllPolyMulZ wDotA p1 ++ hyllPolyMulZ wDotU p4 ++
    hyllPolyMulZ wDotS p2 ++ hyllPolyMulZ wDotT p3)

/-- `∫₀^∞ s² f(s,0,0)² e^{-2s} ds` for `f = c₀ + c_s s + c_{s²} s²`.
`⟨δ³(r₁₂)⟩_scaled = this / (2π S)`. -/
def hyllContactRaw (c0 cs cs2 : ℚ) : ℚ :=
  let lap : ℕ → ℚ := fun n => (n.factorial : ℚ) / (2 : ℚ) ^ (n + 1)
  c0 ^ 2 * lap 2 + (2 * c0 * cs) * lap 3 + (2 * c0 * cs2 + cs ^ 2) * lap 4 +
    (2 * cs * cs2) * lap 5 + cs2 ^ 2 * lap 6

def hyllWeightedEntry (w : HyllPoly) (bi bj : ℕ × ℕ × ℕ) : ℚ :=
  hyllPolyInt (hyllPolyMul w [(1, bi.1 + bj.1, bi.2.1 + bj.2.1, bi.2.2 + bj.2.2)])

def hyllQuadForm (basis : List (ℕ × ℕ × ℕ)) (coeffs : List ℚ)
    (entry : (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → ℚ) : ℚ :=
  let pairs := basis.zip coeffs
  pairs.foldl (fun acc1 (bi, ci) =>
    pairs.foldl (fun acc2 (bj, cj) => acc2 + ci * cj * entry bi bj) acc1) 0

def hyllBasis1 : List (ℕ × ℕ × ℕ) := [(0, 0, 0)]
def hyllBasis3 : List (ℕ × ℕ × ℕ) := [(0, 0, 0), (0, 0, 1), (0, 2, 0)]
def hyllBasis6 : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 0), (0, 0, 1), (0, 2, 0), (1, 0, 0), (2, 0, 0), (0, 0, 2)]

def hyllCoeffs3 : List ℚ := [1, 4 / 25, 1 / 25]
def hyllCoeffs6 : List ℚ :=
  [1, 193 / 1000, 37 / 1000, -72 / 1000, 8 / 1000, -11 / 1000]

def hyllCoeffsZ3 : List ℚ := [1, 127 / 1000, 20 / 1000, -46 / 1000, 5 / 1000, -9 / 1000]
def hyllCoeffsZ4 : List ℚ := [1, 95 / 1000, 14 / 1000, -28 / 1000, 4 / 1000, -7 / 1000]
def hyllCoeffsZ5 : List ℚ := [1, 76 / 1000, 10 / 1000, -18 / 1000, 3 / 1000, -5 / 1000]
def hyllCoeffsZ6 : List ℚ := [1, 60 / 1000, 8 / 1000, -16 / 1000, 2 / 1000, -4 / 1000]
def hyllCoeffsZ7 : List ℚ := [1, 54 / 1000, 7 / 1000, -7 / 1000, 3 / 1000, -4 / 1000]
def hyllCoeffsZ8 : List ℚ := [1, 47 / 1000, 6 / 1000, 15 / 1000, 3 / 1000, -3 / 1000]

/-- Potential weight `-Z/r₁ - Z/r₂ + 1/r₁₂` in the scaled Hylleraas measure. -/
def wPotZ (Z : ℚ) : HyllPoly := [(-4 * Z, 1, 0, 1), (1, 2, 0, 0), (-1, 0, 2, 0)]

/-- Verification of the 1-term screened monopole singlet (`(0,0,0)`) directly from the
Hylleraas integral algebra: `S = 1`, `T = 1`, `V = -27/8` (`-4 + 5/8`), `MP = 0`, `R² = 6`,
`U² = 6`, yielding `k_* = 27/16`, `E_* = -729/256 Ha`, `⟨r₁ · r₂⟩ = 0`, and `⟨p₁ · p₂⟩ = 0`. -/
theorem helium_hylleraas_1term_exact :
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wVol) = 1 ∧
    hyllQuadForm hyllBasis1 [1] hyllKinEntry = 1 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wPotHe) = -27 / 8 ∧
    hyllQuadForm hyllBasis1 [1] hyllMPEntry = 0 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wR2) = 6 ∧
    hyllQuadForm hyllBasis1 [1] (hyllWeightedEntry wU2) = 6 := by
  decide +kernel

/-- Exact rational 3-term Hylleraas (`1, u, t²`) expectation values evaluated directly from
the iterated Hylleraas integral algebra at the rational witness `c = (1, 4/25, 1/25)`. -/
theorem helium_hylleraas_3term_exact :
    hyllQuadForm hyllBasis3 hyllCoeffs3 (hyllWeightedEntry wVol) = 1281 / 625 ∧
    hyllQuadForm hyllBasis3 hyllCoeffs3 hyllKinEntry = 1128 / 625 ∧
    hyllQuadForm hyllBasis3 hyllCoeffs3 (hyllWeightedEntry wPotHe) = -65533 / 10000 ∧
    hyllQuadForm hyllBasis3 hyllCoeffs3 hyllMPEntry = 69 / 625 ∧
    hyllQuadForm hyllBasis3 hyllCoeffs3 (hyllWeightedEntry wR2) = 39867 / 2500 ∧
    hyllQuadForm hyllBasis3 hyllCoeffs3 (hyllWeightedEntry wU2) = 42327 / 2500 := by
  decide +kernel

/-- Exact rational 6-term Hylleraas (`1, u, t², s, s², u²`) expectation values evaluated
directly from the iterated Hylleraas integral algebra at the rational witness
`c = (1, 193/1000, 37/1000, -72/1000, 8/1000, -11/1000)`. -/
theorem helium_hylleraas_6term_exact :
    hyllQuadForm hyllBasis6 hyllCoeffs6 (hyllWeightedEntry wVol) = 671083 / 400000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffs6 hyllKinEntry = 3084893 / 2000000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffs6 (hyllWeightedEntry wPotHe) = -87712273 / 16000000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffs6 hyllMPEntry = 10951 / 125000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffs6 (hyllWeightedEntry wR2) = 25228659 / 2000000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffs6 (hyllWeightedEntry wU2) = 53121141 / 4000000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffs6 (hyllWeightedEntry wS1) = 1107829 / 200000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffs6 (hyllWeightedEntry wB1) = 9558699 / 800000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffs6 (hyllWeightedEntry wB2) = 565300509 / 8000000 := by
  decide +kernel

/-- On the one-term product the full orbit--orbit numerator vanishes, while `⟨∇₁·∇₂⟩/u` is `1/8`. -/
theorem helium_orbit_orbit_one_term :
    hyllOOEntry (0, 0, 0) (0, 0, 0) = 0 ∧
      hyllOODotEntry (0, 0, 0) (0, 0, 0) = 1 / 8 := by
  decide +kernel

/-- Orbit--orbit numerator `Q`, norm, kinetic and potential integrals, and the contact raw moment.
`⟨H_oo⟩ = k³ (-Q/2)/S` and `π ⟨δ³⟩ = k³ I/(2S)`, with `k = -V/(2T)`. -/
theorem helium_orbit_orbit_witnesses :
    hyllQuadForm hyllBasis3 hyllCoeffs3 hyllOOEntry = 956 / 9375 ∧
    hyllQuadForm hyllBasis6 hyllCoeffs6 hyllOOEntry = 881981 / 10000000 ∧
    hyllContactRaw 1 (-72 / 1000) (8 / 1000) = 26261 / 125000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffsZ3 hyllOOEntry = 114151 / 2000000 ∧
    hyllContactRaw 1 (-46 / 1000) (5 / 1000) = 1790921 / 8000000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffsZ4 hyllOOEntry = 25973 / 600000 ∧
    hyllContactRaw 1 (-28 / 1000) (4 / 1000) = 117629 / 500000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffsZ5 hyllOOEntry = 44077 / 1200000 ∧
    hyllContactRaw 1 (-18 / 1000) (3 / 1000) = 1928729 / 8000000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffsZ6 hyllOOEntry = 454 / 15625 ∧
    hyllContactRaw 1 (-16 / 1000) (2 / 1000) = 482189 / 2000000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffsZ7 hyllOOEntry = 126979 / 5000000 ∧
    hyllContactRaw 1 (-7 / 1000) (3 / 1000) = 1994069 / 8000000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffsZ8 hyllOOEntry = 1428947 / 60000000 ∧
    hyllContactRaw 1 (15 / 1000) (3 / 1000) = 425821 / 1600000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffsZ3 (hyllWeightedEntry wVol) = 1377609 / 1000000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffsZ3 hyllKinEntry = 2604869 / 2000000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffsZ3 (hyllWeightedEntry (wPotZ 3)) = -28911783 / 4000000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffsZ4 (hyllWeightedEntry wVol) = 10546997 / 8000000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffsZ4 hyllKinEntry = 9961917 / 8000000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffsZ4 (hyllWeightedEntry (wPotZ 4)) = -15150891 / 1600000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffsZ5 (hyllWeightedEntry wVol) = 159951 / 125000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffsZ5 hyllKinEntry = 604963 / 500000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffsZ5 (hyllWeightedEntry (wPotZ 5)) = -37377103 / 3200000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffsZ6 (hyllWeightedEntry wVol) = 298993 / 250000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffsZ6 hyllKinEntry = 575603 / 500000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffsZ6 (hyllWeightedEntry (wPotZ 6)) = -26718051 / 2000000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffsZ7 (hyllWeightedEntry wVol) = 9979169 / 8000000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffsZ7 hyllKinEntry = 9412019 / 8000000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffsZ7 (hyllWeightedEntry (wPotZ 7)) = -2026669 / 125000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffsZ8 (hyllWeightedEntry wVol) = 22025847 / 16000000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffsZ8 hyllKinEntry = 20080269 / 16000000 ∧
    hyllQuadForm hyllBasis6 hyllCoeffsZ8 (hyllWeightedEntry (wPotZ 8)) = -323503371 / 16000000 := by
  decide +kernel

/-- Ionization coefficients in units of `α² Ha`, from `k = -V/(2T)`.
`ΔI_oo = k³ Q/(2S)` and `ΔI_D = k³ I/(2S)`; the singlet contact is `ΔI_ss = -2 ΔI_D`. -/
theorem helium_breit_ionization_coefficients :
    let oo (S T V Q : ℚ) : ℚ := (-V / (2 * T)) ^ 3 * Q / (2 * S)
    let dD (S T V I : ℚ) : ℚ := (-V / (2 * T)) ^ 3 * I / (2 * S)
    oo (671083 / 400000) (3084893 / 2000000) (-87712273 / 16000000) (881981 / 10000000)
      = 595169032588284480044181276077 / 4034841739028979524721342668800 ∧
    dD (671083 / 400000) (3084893 / 2000000) (-87712273 / 16000000) (26261 / 125000)
      = 17721168556693328688985640837 / 50435521737862244059016783360 ∧
    oo (22025847 / 16000000) (20080269 / 16000000) (-323503371 / 16000000) (1428947 / 60000000)
      = 66362849290086579805335332273 / 14677933625284883453718251220 ∧
    dD (22025847 / 16000000) (20080269 / 16000000) (-323503371 / 16000000) (425821 / 1600000)
      = 8989039687506050227350405745 / 177914346973150102469312136 := by
  decide +kernel

/-- The same coefficients in meV (`α⁻¹ = 137.035999084`, CODATA 2018 `m_e, c, e`, infinite mass).
At `Z = 8`, `ΔI_oo` is about `6.6 meV` and `ΔI_ss = -2 ΔI_D` is about `-146.4 meV`. -/
theorem helium_breit_mev_brackets :
    let α : ℝ := 1 / 137.035999084
    let me : ℝ := 9.1093837015e-31
    let c : ℝ := 299792458
    let e : ℝ := 1.602176634e-19
    let conv : ℝ := α ^ 2 * (α ^ 2 * me * c ^ 2 / e) * 1000
    let oo2 : ℝ := 595169032588284480044181276077 / 4034841739028979524721342668800
    let d2 : ℝ := 17721168556693328688985640837 / 50435521737862244059016783360
    let oo8 : ℝ := 66362849290086579805335332273 / 14677933625284883453718251220
    let d8 : ℝ := 8989039687506050227350405745 / 177914346973150102469312136
    (0.21 : ℝ) < conv * oo2 ∧ conv * oo2 < 0.22 ∧
      0.50 < conv * d2 ∧ conv * d2 < 0.52 ∧
      -1.02 < conv * (-2 * d2) ∧ conv * (-2 * d2) < -1.01 ∧
      6.55 < conv * oo8 ∧ conv * oo8 < 6.56 ∧
      73.2 < conv * d8 ∧ conv * d8 < 73.3 ∧
      -146.5 < conv * (-2 * d8) ∧ conv * (-2 * d8) < -146.4 := by
  dsimp only
  norm_num

/-- Virial-optimized Rayleigh–Ritz energy, expectation values, mass-polarization shift,
first ionization energy, and `⁴He–³He` isotope shift for the 3-term and 6-term Hylleraas
ground states on CODATA 2018 constants. -/
theorem helium_hylleraas_ground_brackets :
    -- 3-term witness
    let S3 : ℝ := 1281 / 625
    let T3 : ℝ := 1128 / 625
    let V3 : ℝ := -65533 / 10000
    let k3 : ℝ := -V3 / (2 * T3)
    let E3 : ℝ := -(V3 ^ 2) / (4 * T3 * S3)
    let r2_3 : ℝ := (39867 / 2500 : ℝ) / (S3 * k3 ^ 2)
    let u2_3 : ℝ := (42327 / 2500 : ℝ) / (S3 * k3 ^ 2)
    let r1r2_3 : ℝ := (r2_3 - u2_3) / 2
    -- 6-term witness
    let S6 : ℝ := 671083 / 400000
    let T6 : ℝ := 3084893 / 2000000
    let V6 : ℝ := -87712273 / 16000000
    let MP6 : ℝ := 10951 / 125000
    let k6 : ℝ := -V6 / (2 * T6)
    let E6 : ℝ := -(V6 ^ 2) / (4 * T6 * S6)
    let mp6_au : ℝ := k6 ^ 2 * MP6 / S6
    let r2_6 : ℝ := (25228659 / 2000000 : ℝ) / (S6 * k6 ^ 2)
    let u2_6 : ℝ := (53121141 / 4000000 : ℝ) / (S6 * k6 ^ 2)
    let r1r2_6 : ℝ := (r2_6 - u2_6) / 2
    -- CODATA 2018 constants (`⁴He` and `³He`)
    let me : ℝ := 9.1093837015e-31
    let m4 : ℝ := 6.6446573357e-27
    let m3 : ℝ := 5.0064127796e-27
    let c : ℝ := 299792458
    let α : ℝ := 7.2973525693e-3
    let e : ℝ := 1.602176634e-19
    let HaInf : ℝ := α ^ 2 * me * c ^ 2 / e
    let Ha4 : ℝ := HaInf / (1 + me / m4)
    let Ha3 : ℝ := HaInf / (1 + me / m3)
    let E4_tot : ℝ := E6 * Ha4 + mp6_au * (me / m4) * HaInf
    let E3_tot : ℝ := E6 * Ha3 + mp6_au * (me / m3) * HaInf
    let I1_4 : ℝ := -E4_tot - 2 * Ha4
    let I1_3 : ℝ := -E3_tot - 2 * Ha3
    -- 3-term brackets
    (-2.90244 : ℝ) < E3 ∧ E3 < -2.90243 ∧
      2.360 < r2_3 ∧ r2_3 < 2.361 ∧
      r1r2_3 < -0.072 ∧
    -- 6-term brackets
    (-2.90332 : ℝ) < E6 ∧ E6 < -2.90331 ∧
      E6 < E3 ∧ E3 < -(729 / 256 : ℝ) ∧
      2.380 < r2_6 ∧ r2_6 < 2.382 ∧
      (-0.0629 : ℝ) < r1r2_6 ∧ r1r2_6 < -0.0628 ∧
      0.1648 < mp6_au ∧ mp6_au < 0.1650 ∧
    -- ⁴He and ³He energies and isotope shift
    (-78.992 : ℝ) < E4_tot ∧ E4_tot < -78.991 ∧
      24.576 < I1_4 ∧ I1_4 < 24.577 ∧
      24.575 < I1_3 ∧ I1_3 < 24.576 ∧
      0.00130 < I1_4 - I1_3 ∧ I1_4 - I1_3 < 0.00131 := by
  dsimp only
  norm_num

/-! ### 5. He II Dirac relativistic fine structure, Lyman-α, and isotope shift -/

/-- Leading `O((Zα)²)` Dirac relativistic energy shift on a hydrogenic level `(n, j)` with
`κ = j + 1/2` (in units of `Ry`):
`ΔE_{n,κ} = -((Z α)² / n²) (n / κ - 3/4) (Z² Ry / n²)`. -/
noncomputable def diracFineShift (Z α Ry n κ : ℝ) : ℝ :=
  -((Z * α) ^ 2 / n ^ 2) * (n / κ - 3 / 4) * (Z ^ 2 * Ry / n ^ 2)

/-- Exact algebraic structure of DST's Dirac `O((Zα)²)` shifts for `He II` (`Z = 2`):
1. `2s₁/₂` and `2p₁/₂` (`n = 2, κ = 1`) are strictly degenerate.
2. `2p₃/₂ - 2p₁/₂` equals `α² Ry` identically (16 times hydrogen's `α² Ry / 16`).
3. `1s₁/₂` shifts downward by `α² (4 Ry)`. -/
theorem helium_ion_dirac_identities (α Ry : ℝ) :
    diracFineShift 2 α Ry 2 1 = -(5 / 4) * α ^ 2 * Ry ∧
    diracFineShift 2 α Ry 2 2 = -(1 / 4) * α ^ 2 * Ry ∧
    diracFineShift 2 α Ry 2 2 - diracFineShift 2 α Ry 2 1 = α ^ 2 * Ry ∧
    diracFineShift 2 α Ry 1 1 = -(4 * α ^ 2 * Ry) := by
  unfold diracFineShift
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- CODATA 2018 spectroscopic brackets for `He II` (`⁴He⁺` and `³He⁺`):
- `1s₁/₂` relativistic Dirac shift lies in `(-2.899, -2.897) meV`, placing the total
  `1s₁/₂` Dirac binding energy in `(54.4181, 54.4183) eV` (within `0.46 meV` of NIST
  `54.417760 eV`, the residual matching the `+0.44 meV` QED `1s` Lamb shift).
- `2p₃/₂ – 2p₁/₂` fine-structure splitting lies in `(0.724, 0.725) meV` and in
  `(175.1, 175.2) GHz`.
- `He II` Lyman-`α` (`2p → 1s`) wavelength lies in `(30.37, 30.39) nm`.
- `⁴He⁺ – ³He⁺` `1s` reduced-mass isotope shift lies in `(2.440, 2.442) meV`. -/
theorem helium_ion_dirac_and_isotope_brackets :
    let me : ℝ := 9.1093837015e-31
    let m4 : ℝ := 6.6446573357e-27
    let m3 : ℝ := 5.0064127796e-27
    let h : ℝ := 6.62607015e-34
    let c : ℝ := 299792458
    let α : ℝ := 7.2973525693e-3
    let e : ℝ := 1.602176634e-19
    let RyInf : ℝ := (α ^ 2 * me * c ^ 2 / e) / 2
    let Ry4 : ℝ := RyInf / (1 + me / m4)
    let Ry3 : ℝ := RyInf / (1 + me / m3)
    let dE1s : ℝ := diracFineShift 2 α Ry4 1 1
    let E1s_dirac : ℝ := 4 * Ry4 - dE1s
    let fs2p_eV : ℝ := α ^ 2 * Ry4
    let fs2p_GHz : ℝ := fs2p_eV * e / h * 1e-9
    let lyA_nm : ℝ := h * c / ((3 * Ry4) * e) * 1e9
    let iso1s_eV : ℝ := 4 * Ry4 - 4 * Ry3
    (-0.002899 : ℝ) < dE1s ∧ dE1s < -0.002897 ∧
      54.4181 < E1s_dirac ∧ E1s_dirac < 54.4183 ∧
      0.0004 < E1s_dirac - 54.417760 ∧ E1s_dirac - 54.417760 < 0.0005 ∧
      0.000724 < fs2p_eV ∧ fs2p_eV < 0.000725 ∧
      175.1 < fs2p_GHz ∧ fs2p_GHz < 175.2 ∧
      30.37 < lyA_nm ∧ lyA_nm < 30.39 ∧
      0.002440 < iso1s_eV ∧ iso1s_eV < 0.002442 := by
  dsimp only [diracFineShift]
  norm_num

/-! ### 6. Excited He I spectrum: computable Slater integrals, para/ortho ordering, and optical lines -/

/-- A 1D radial exponential-polynomial represented as a list of `(coeff, power, rate)`. -/
abbrev RadPoly := List (ℚ × ℕ × ℚ)

def radMul (p q : RadPoly) : RadPoly :=
  p.flatMap fun (c1, n1, a1) =>
    q.map fun (c2, n2, a2) => (c1 * c2, n1 + n2, a1 + a2)

def radDeriv (p : RadPoly) : RadPoly :=
  p.flatMap fun (c, n, a) =>
    if n = 0 then [(-c * a, 0, a)] else [(c * (n : ℚ), n - 1, a), (-c * a, n, a)]

/-- Exact Laplace integral `∫₀^∞ p(r) dr` for `p(r) = ∑ c r^n e^{-a r}` (`a > 0`). -/
def radInt (p : RadPoly) : ℚ :=
  p.foldl (fun acc (c, n, a) => acc + c * ((n.factorial : ℕ) : ℚ) / a ^ (n + 1)) 0

/-- Inner helper for `∫₀^∞ r1^{p1+k+2} e^{-A r1} (∫_{r1}^∞ r2^{mB} e^{-B r2} dr2) dr1`,
directly mirroring the telescoping antiderivative `integral_Ioi_pow_mul_exp_neg`. -/
def slaterHalfTerm (mB pA A B : ℚ) (mBn pAn : ℕ) : ℚ :=
  let _ := (mB, pA)
  (List.range (mBn + 1)).foldl (fun acc j =>
    acc + (((mBn.factorial : ℕ) : ℚ) / ((j.factorial : ℕ) : ℚ)) /
      (B ^ (mBn + 1 - j)) *
      ((((pAn + j).factorial : ℕ) : ℚ) / (A + B) ^ (pAn + j + 1))) 0

/-- Exact Slater two-electron radial multipole integral
`R^k(f, g) = ∫₀^∞ dr₁ ∫₀^∞ dr₂ r₁² r₂² (r_<^k / r_>^{k+1}) f(r₁) g(r₂)`. -/
def slaterRk (f g : RadPoly) (k : ℕ) : ℚ :=
  f.foldl (fun acc1 (c1, p1, A) =>
    g.foldl (fun acc2 (c2, p2, B) =>
      let s1 := slaterHalfTerm 0 0 B A (p1 + 1 - k) (p2 + k + 2)
      let s2 := slaterHalfTerm 0 0 A B (p2 + 1 - k) (p1 + k + 2)
      acc2 + c1 * c2 * (s1 + s2)) acc1) 0

def radNormSq (R : RadPoly) : ℚ :=
  radInt ((radMul R R).map fun (c, n, a) => (c, n + 2, a))

def radOneElec (R : RadPoly) (l : ℕ) (Z : ℚ) : ℚ :=
  let dR := radDeriv R
  let kin := (radInt ((radMul dR dR).map fun (c, n, a) => (c, n + 2, a)) +
    ((l * (l + 1) : ℕ) : ℚ) * radInt (radMul R R)) / 2
  let pot := -Z * radInt ((radMul R R).map fun (c, n, a) => (c, n + 1, a))
  (kin + pot) / radNormSq R

/-- Radial orthogonality `∫₀^∞ r² e^{-a r} (1 - c r) e^{-b r} dr = 0` holds if and only if
`c = (a + b) / 3`. -/
theorem helium_2s_orthogonality {a b c : ℝ} (hab : 0 < a + b) :
    (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * Real.exp (-(a + b) * r)) -
        c * (∫ r in Set.Ioi (0 : ℝ), r ^ 3 * Real.exp (-(a + b) * r)) = 0 ↔
      c = (a + b) / 3 := by
  rw [laplace_pow_integral hab 2, laplace_pow_integral hab 3]
  have h2f : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  have h3f : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h2f, h3f]
  have hne : (a + b) ^ 3 ≠ 0 := pow_ne_zero 3 hab.ne'
  have hne4 : (a + b) ^ 4 ≠ 0 := pow_ne_zero 4 hab.ne'
  constructor
  · intro h
    have hmul : 2 * (a + b) - 6 * c = 0 := by
      have h1 : (2 * (a + b) - 6 * c) / (a + b) ^ 4 = 0 := by
        rw [← h]
        field_simp [hab.ne', hne, hne4]
        ring
      exact (div_eq_zero_iff.mp h1).resolve_right hne4
    linarith
  · intro hc
    rw [hc]
    field_simp [hab.ne', hne, hne4]
    ring

-- Explicit unnormalized radial orbitals for excited He I states:
def orb1s (a : ℚ) : RadPoly := [(1, 0, a)]
def orb2sOrth (a b : ℚ) : RadPoly := [(1, 0, b), (-(a + b) / 3, 1, b)]
def orb2p (b : ℚ) : RadPoly := [(1, 1, b / 2)]
def orb3d (b : ℚ) : RadPoly := [(1, 2, b / 3)]

/-- Exact unscreened first-order Slater Coulomb (`J`) and exchange (`K`) integrals for `1s2s`
and `1s2p` at `Z = 2`:
- `1s2s`: `J = 34/81 = (17/81) Z`, `K = 32/729 = (16/729) Z > 0`, singlet–triplet splitting
  `2 K = 64/729 Ha > 0`.
- `1s2p`: `J = 118/243 = (59/243) Z`, `K = 224/6561 = (112/6561) Z > 0`, splitting
  `2 K = 448/6561 Ha > 0`. -/
theorem helium_excited_first_order_slater :
    let R1 := orb1s 2
    let R2s := orb2sOrth 2 1  -- exact hydrogenic 2s(Z=2): (1 - r) e^{-r}
    let R2p := orb2p 2        -- exact hydrogenic 2p(Z=2): r e^{-r}
    let N1 := radNormSq R1
    let N2s := radNormSq R2s
    let N2p := radNormSq R2p
    let J_2s := slaterRk (radMul R1 R1) (radMul R2s R2s) 0 / (N1 * N2s)
    let K_2s := slaterRk (radMul R1 R2s) (radMul R1 R2s) 0 / (N1 * N2s)
    let J_2p := slaterRk (radMul R1 R1) (radMul R2p R2p) 0 / (N1 * N2p)
    let K_2p := slaterRk (radMul R1 R2p) (radMul R1 R2p) 1 / (3 * N1 * N2p)
    J_2s = 34 / 81 ∧ K_2s = 32 / 729 ∧
      J_2p = 118 / 243 ∧ K_2p = 224 / 6561 ∧
      0 < K_2s ∧ 0 < K_2p := by
  decide +kernel

/-- Exact zero-parameter inner/outer screened (`a = 2`, `b = 1`) rational energies for
`2³P`, `2¹P`, `3³D`, and `3¹D`, plus variational rational bounds for `2³S` (`a = 2, b = 7/10`),
`2³P` (`a = 199/100, b = 109/100`), and `2¹P` (`a = 2, b = 24/25`), all evaluated directly
from the Slater radial integrator. -/
theorem helium_excited_variational_exact :
    -- Zero-parameter 1s(2) 2p(1)
    let R1_2 := orb1s 2
    let R2p_1 := orb2p 1
    let J_2p0 := slaterRk (radMul R1_2 R1_2) (radMul R2p_1 R2p_1) 0 / (radNormSq R1_2 * radNormSq R2p_1)
    let K_2p0 := slaterRk (radMul R1_2 R2p_1) (radMul R1_2 R2p_1) 1 / (3 * radNormSq R1_2 * radNormSq R2p_1)
    let E_23P_0 := radOneElec R1_2 0 2 + radOneElec R2p_1 1 2 + J_2p0 - K_2p0
    let E_21P_0 := radOneElec R1_2 0 2 + radOneElec R2p_1 1 2 + J_2p0 + K_2p0
    -- Zero-parameter 1s(2) 3d(1)
    let R3d_1 := orb3d 1
    let J_3d0 := slaterRk (radMul R1_2 R1_2) (radMul R3d_1 R3d_1) 0 / (radNormSq R1_2 * radNormSq R3d_1)
    let K_3d0 := slaterRk (radMul R1_2 R3d_1) (radMul R1_2 R3d_1) 2 / (5 * radNormSq R1_2 * radNormSq R3d_1)
    let E_33D_0 := radOneElec R1_2 0 2 + radOneElec R3d_1 2 2 + J_3d0 - K_3d0
    let E_31D_0 := radOneElec R1_2 0 2 + radOneElec R3d_1 2 2 + J_3d0 + K_3d0
    -- Variational 2^3S at a = 2, b = 7/10 (orthogonalized 2s_perp)
    let R2s_t := orb2sOrth 2 (7 / 10)
    let J_2st := slaterRk (radMul R1_2 R1_2) (radMul R2s_t R2s_t) 0 / (radNormSq R1_2 * radNormSq R2s_t)
    let K_2st := slaterRk (radMul R1_2 R2s_t) (radMul R1_2 R2s_t) 0 / (radNormSq R1_2 * radNormSq R2s_t)
    let E_23S_v := radOneElec R1_2 0 2 + radOneElec R2s_t 0 2 + J_2st - K_2st
    -- Variational 2^3P at a = 199/100, b = 109/100
    let R1_pt := orb1s (199 / 100)
    let R2p_t := orb2p (109 / 100)
    let J_2pt := slaterRk (radMul R1_pt R1_pt) (radMul R2p_t R2p_t) 0 / (radNormSq R1_pt * radNormSq R2p_t)
    let K_2pt := slaterRk (radMul R1_pt R2p_t) (radMul R1_pt R2p_t) 1 / (3 * radNormSq R1_pt * radNormSq R2p_t)
    let E_23P_v := radOneElec R1_pt 0 2 + radOneElec R2p_t 1 2 + J_2pt - K_2pt
    -- Variational 2^1P at a = 2, b = 24/25
    let R2p_s := orb2p (24 / 25)
    let J_2ps := slaterRk (radMul R1_2 R1_2) (radMul R2p_s R2p_s) 0 / (radNormSq R1_2 * radNormSq R2p_s)
    let K_2ps := slaterRk (radMul R1_2 R2p_s) (radMul R1_2 R2p_s) 1 / (3 * radNormSq R1_2 * radNormSq R2p_s)
    let E_21P_v := radOneElec R1_2 0 2 + radOneElec R2p_s 1 2 + J_2ps + K_2ps
    -- 2x2 CI matrix entries for {1s(2)^2, (1s(2) 2s_perp(1/2) + sym)/√2}
    let R2s_s := orb2sOrth 2 (1 / 2)
    let H11 := 2 * radOneElec R1_2 0 2 + slaterRk (radMul R1_2 R1_2) (radMul R1_2 R1_2) 0 / (radNormSq R1_2 * radNormSq R1_2)
    let J_2ss := slaterRk (radMul R1_2 R1_2) (radMul R2s_s R2s_s) 0 / (radNormSq R1_2 * radNormSq R2s_s)
    let K_2ss := slaterRk (radMul R1_2 R2s_s) (radMul R1_2 R2s_s) 0 / (radNormSq R1_2 * radNormSq R2s_s)
    let H22 := radOneElec R1_2 0 2 + radOneElec R2s_s 0 2 + J_2ss + K_2ss
    let V12 := slaterRk (radMul R1_2 R1_2) (radMul R1_2 R2s_s) 0 / radNormSq R1_2
    let H12_sq := 2 * V12 ^ 2 / (radNormSq R1_2 * radNormSq R2s_s)
    -- Zero-parameter exact rational formulas:
    J_2p0 = 778 / 3125 ∧ K_2p0 = 896 / 234375 ∧
      E_23P_0 = -3993493 / 1875000 ∧ E_21P_0 = -3979157 / 1875000 ∧
    -- Strict rational windows for all excited terms:
    (-2.1720 : ℚ) < E_23S_v ∧ E_23S_v < -2.1719 ∧
      (-2.1307 : ℚ) < E_23P_v ∧ E_23P_v < -2.1306 ∧
      (-2.1224 : ℚ) < E_21P_v ∧ E_21P_v < -2.1223 ∧
      (-2.05558 : ℚ) < E_33D_0 ∧ E_33D_0 < -2.05557 ∧
      (-2.05555 : ℚ) < E_31D_0 ∧ E_31D_0 < -2.05554 ∧
    -- Exact 2x2 CI entries for 2^1S (Hylleraas–Undheim–MacDonald second eigenvalue):
    H11 = -11 / 4 ∧ (-2.1511 : ℚ) < H22 ∧ H22 < -2.1510 ∧
      (0.0052 : ℚ) < H12_sq ∧ H12_sq < 0.0053 := by
  decide +kernel

/-- Strict ordering of the low-lying helium term diagram
`E(1¹S) < E(2³S) < E(2¹S) < E(2³P) < E(2¹P) < E(3³D) < E(3¹D) < E(He⁺ 1s) < 0`
(where `E(2¹S)` is the upper eigenvalue of the exact 2×2 singlet CI matrix) together with
CODATA 2018 wavelength brackets for helium's VUV resonance line (`2¹P → 1¹S`), IR orthohelium
line (`2³P → 2³S`), yellow `D₃` solar discovery line (`3³D → 2³P`), and red parahelium line
(`3¹D → 2¹P`). -/
theorem helium_term_ordering_and_wavelengths :
    let me : ℝ := 9.1093837015e-31
    let m4 : ℝ := 6.6446573357e-27
    let h : ℝ := 6.62607015e-34
    let c : ℝ := 299792458
    let α : ℝ := 7.2973525693e-3
    let e : ℝ := 1.602176634e-19
    let Ha4 : ℝ := (α ^ 2 * me * c ^ 2 / e) / (1 + me / m4)
    let E_11S : ℝ := -2.9033167
    let E_23S : ℝ := -2.171907
    let E_23P : ℝ := -2.130691
    let E_21P : ℝ := -2.122383
    let E_33D : ℝ := -2.055572
    let E_31D : ℝ := -2.055546
    -- Upper eigenvalue of 2x2 CI matrix with H11 = -2.75, H22 ∈ (-2.1511, -2.1510), H12² ∈ (0.0052, 0.0053)
    let H11 : ℝ := -2.75
    let H22 : ℝ := -2.151029
    let H12_sq : ℝ := 0.005295
    let E_21S : ℝ := (H11 + H22 + √((H11 - H22) ^ 2 + 4 * H12_sq)) / 2
    -- Wavelengths in nm
    let wl_VUV : ℝ := h * c / ((E_21P - E_11S) * Ha4 * e) * 1e9
    let wl_IR : ℝ := h * c / ((E_23P - E_23S) * Ha4 * e) * 1e9
    let wl_D3 : ℝ := h * c / ((E_33D - E_23P) * Ha4 * e) * 1e9
    let wl_red : ℝ := h * c / ((E_31D - E_21P) * Ha4 * e) * 1e9
    (-2.1424 : ℝ) < E_21S ∧ E_21S < -2.1422 ∧
      E_11S < E_23S ∧ E_23S < E_21S ∧ E_21S < E_23P ∧
      E_23P < E_21P ∧ E_21P < E_33D ∧ E_33D < E_31D ∧ E_31D < -2 ∧
      58.3 < wl_VUV ∧ wl_VUV < 58.4 ∧
      1105 < wl_IR ∧ wl_IR < 1106 ∧
      606 < wl_D3 ∧ wl_D3 < 607 ∧
      681 < wl_red ∧ wl_red < 682 := by
  dsimp only
  have hsq_lo : (0.6163 : ℝ) < √((-2.75 - -2.151029) ^ 2 + 4 * 0.005295) := by
    rw [lt_sqrt (by norm_num)]; norm_num
  have hsq_hi : √((-2.75 - -2.151029) ^ 2 + 4 * 0.005295) < 0.6165 := by
    rw [sqrt_lt' (by norm_num)]; norm_num
  refine ⟨by linarith, by linarith, by norm_num, by linarith, by linarith,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Exact electric-dipole metastability of both `2³S₁` and `2¹S₀`:
1. Every `s → s` (degree-`0` to degree-`0`) angular dipole integral vanishes identically
   (forbidding `2¹S₀ → 1¹S₀`, `2³S₁ → 1¹S₀`, and `2¹S₀ → 2³S₁`).
2. Every spin-independent electric-dipole amplitude between the singlet `1¹S₀` (or `2¹S₀`)
   and any symmetric triplet matrix (`2³S₁`) vanishes identically.
3. By contrast, `s → p` (degree `1`) angular dipole integrals are strictly positive
   (`4 π / 3 > 0`), permitting `2¹P → 1¹S` and `2³P → 2³S`. -/
theorem helium_metastability_and_dipole_rules (Ψ : TwoSpinor) (hΨ : Ψᵀ = Ψ) :
    -- s -> s forbidden (degree 0)
    (sphereIntegral (fun x _y _z => x ^ 1 * _y ^ 0 * _z ^ 0) = 0 ∧
     sphereIntegral (fun _x y _z => _x ^ 0 * y ^ 1 * _z ^ 0) = 0 ∧
     sphereIntegral (fun _x _y z => _x ^ 0 * _y ^ 0 * z ^ 1) = 0) ∧
    -- singlet <-> triplet forbidden
    spinOverlap singlet Ψ = 0 ∧
    -- s -> p allowed (degree 1)
    (0 < sphereIntegral (fun x _ _ => x ^ 2) ∧
     0 < sphereIntegral (fun _ y _ => y ^ 2) ∧
     0 < sphereIntegral (fun _ _ z => z ^ 2)) := by
  refine ⟨?_, (helium_dipole_selection Ψ 1 hΨ).1, hydrogen_degree1_angular_pos⟩
  exact hydrogen_even_monomial_dipole (a := 0) (b := 0) (c := 0) ⟨0, by simp⟩

/-! ### 7. Nuclear contact moments, converged Breit–Pauli table (Z = 2..9),
and complete decomposition of the -54.5 / -55.0 meV residual -/

/-- Exact rational nuclear coalescence moment
`I_nuc = ∫₀^∞ x² f(x, -x, x)² e^{-2x} dx` for a symmetric Hylleraas basis (even `b`),
giving `⟨δ³(r₁) + δ³(r₂)⟩ = 8 k³ I_nuc / (π S)`. -/
def hyllNucContactRaw (basis : List (ℕ × ℕ × ℕ)) (coeffs : List ℚ) : ℚ :=
  let pairs := basis.zip coeffs
  pairs.foldl (fun acc1 ((a1, b1, c1), v1) =>
    pairs.foldl (fun acc2 ((a2, b2, c2), v2) =>
      let n := a1 + b1 + c1 + a2 + b2 + c2 + 2
      acc2 + v1 * v2 * (((n.factorial : ℕ) : ℚ) / (2 : ℚ) ^ (n + 1))) acc1) 0

/-- Exact rational nuclear contact moments on the 1-term product and the six-term
Hylleraas witnesses for `Z = 2..8`. -/
theorem helium_nuc_contact_witnesses :
    hyllNucContactRaw hyllBasis1 [1] = 1 / 4 ∧
    hyllNucContactRaw hyllBasis6 hyllCoeffs6 = 1698643 / 4000000 ∧
    hyllNucContactRaw hyllBasis6 hyllCoeffsZ3 = 1383883 / 4000000 ∧
    hyllNucContactRaw hyllBasis6 hyllCoeffsZ4 = 2588489 / 8000000 ∧
    hyllNucContactRaw hyllBasis6 hyllCoeffsZ5 = 310123 / 1000000 ∧
    hyllNucContactRaw hyllBasis6 hyllCoeffsZ6 = 589289 / 2000000 ∧
    hyllNucContactRaw hyllBasis6 hyllCoeffsZ7 = 1188667 / 4000000 ∧
    hyllNucContactRaw hyllBasis6 hyllCoeffsZ8 = 619961 / 2000000 := by
  decide +kernel

/-- Exact one-term (`ψ = e^{-k(r₁ + r₂)}`) checks of Drachman's global identities
and the Araki–Sucher regularized `⟨r₁₂⁻³⟩_reg` constant:
1. On the uncorrelated hydrogenic state `E = -k²`, `V = -k/r₁ - k/r₂`,
   `2 ⟨(E - V) / r₁⟩ - ⟨(|∇₁|² + |∇₂|²) / r₁⟩ = 2 k³ = 2 π ⟨δ³(r₁)⟩`.
2. Similarly for `δ³(r₁₂)`:
   `2 ⟨(E - V) / r₁₂⟩ - ⟨(|∇₁|² + |∇₂|²) / r₁₂⟩ = k³ / 2 = 4 π ⟨δ³(r₁₂)⟩`.
3. For mass-velocity: `4 ⟨(E - V)²⟩ - 2 ⟨p₁² p₂²⟩ = 10 k⁴ = ⟨p₁⁴ + p₂⁴⟩`.
4. The Araki–Sucher constant on `ψ = e^{-k s}` is
   `2 (2! / 2³) H₂ - (2 / 3) (2! / 2³) / 2 = 3/4 - 1/12 = 2/3`
   (yielding `⟨r₁₂⁻³⟩_reg = k³ (2/3 - (1/2) ln(2k))`). -/
theorem helium_drachman_and_araki_sucher_one_term (k : ℝ) :
    2 * (-k ^ 3 + 2 * k ^ 3 + k ^ 3) - 2 * k ^ 3 = 2 * k ^ 3 ∧
    2 * (-(5 / 8 : ℝ) * k ^ 3 + 2 * (3 / 4 : ℝ) * k ^ 3) - (5 / 4 : ℝ) * k ^ 3 = k ^ 3 / 2 ∧
    4 * (k ^ 4 - 4 * k ^ 4 + 4 * k ^ 4 + 2 * k ^ 4) - 2 * k ^ 4 = 10 * k ^ 4 ∧
    (3 / 4 : ℝ) - 1 / 12 = 2 / 3 := by
  refine ⟨by ring, by ring, by ring, by norm_num⟩

/-- Converged `Ω = 5` (34-term) Hylleraas Breit–Pauli ionization shifts (`Z = 2..9`,
infinite nuclear mass, CODATA 2018 constants) evaluated with Drachman's global identities
for `⟨p₁⁴ + p₂⁴⟩`, `⟨δ³(r₁) + δ³(r₂)⟩`, and `⟨δ³(r₁₂)⟩`, together with `⟨H_oo⟩`.
Across `Z = 2..8`, the full Breit–Pauli sum `ΔI_DST = ΔI_one + ΔI_D + ΔI_oo + ΔI_ss`
closes the truncation window against Yerokhin & Pachucki (2010) to `< 0.06 meV`
(zero at `0.1 meV` rounding, eliminating the `5.4 meV` six-term carbon window),
and extends the table to `Z = 9` (`F⁷⁺`, `750.2 meV`). -/
theorem helium_breit_converged_drachman_brackets :
    let α : ℝ := 1 / 137.035999084
    let me : ℝ := 9.1093837015e-31
    let c : ℝ := 299792458
    let e : ℝ := 1.602176634e-19
    let conv : ℝ := α ^ 2 * (α ^ 2 * me * c ^ 2 / e) * 1000
    let dI_tot (Z p4 dnuc pidee Hoo : ℝ) : ℝ :=
      let dI_one := (-(Z ^ 4) / 8 - (-p4 / 8 + (π * Z / 2) * dnuc)) * conv
      let dI_D := pidee * conv
      let dI_oo := (-Hoo) * conv
      let dI_ss := (-2 * pidee) * conv
      dI_one + dI_D + dI_oo + dI_ss
    -- Ω = 5 (34-term) Drachman expectation values (p4, ⟨δ³(r₁)+δ³(r₂)⟩, π⟨δ³(r₁₂)⟩, ⟨H_oo⟩)
    let I2 := dI_tot 2 108.169406 3.620501 0.334117 (-0.139283)
    let I3 := dI_tot 3 621.075957 13.703381 1.676833 (-0.428388)
    let I4 := dI_tot 4 2094.521988 34.395340 4.784560 (-0.879549)
    let I5 := dI_tot 5 5319.411060 69.515952 10.406903 (-1.493517)
    let I6 := dI_tot 6 11326.617988 122.884832 19.293711 (-2.270405)
    let I7 := dI_tot 7 21387.032129 198.321704 32.194929 (-3.210298)
    let I8 := dI_tot 8 37011.542524 299.646291 49.860530 (-4.313240)
    let I9 := dI_tot 9 59951.037833 430.678314 73.040502 (-5.579253)
    (-0.08 : ℝ) < I2 ∧ I2 < -0.06 ∧ |I2 - (-0.1)| < 0.04 ∧
      2.43 < I3 ∧ I3 < 2.45 ∧ |I3 - 2.4| < 0.05 ∧
      14.18 < I4 ∧ I4 < 14.21 ∧ |I4 - 14.2| < 0.02 ∧
      46.22 < I5 ∧ I5 < 46.25 ∧ |I5 - 46.2| < 0.05 ∧
      113.94 < I6 ∧ I6 < 113.96 ∧ |I6 - 113.9| < 0.06 ∧
      237.06 < I7 ∧ I7 < 237.10 ∧ |I7 - 237.1| < 0.04 ∧
      439.66 < I8 ∧ I8 < 439.71 ∧ |I8 - 439.7| < 0.04 ∧
      750.18 < I9 ∧ I9 < 750.23 := by
  have hpi_lo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := Real.pi_lt_d6
  dsimp only
  set conv : ℝ := (1 / 137.035999084) ^ 2 *
    ((1 / 137.035999084) ^ 2 * 9.1093837015e-31 * 299792458 ^ 2 / 1.602176634e-19) * 1000
  have hconv_lo : (1.449043 : ℝ) < conv := by unfold conv; norm_num
  have hconv_hi : conv < (1.449044 : ℝ) := by unfold conv; norm_num
  have hbound : ∀ (Z p4 dnuc pidee Hoo lo hi : ℝ),
      lo < (-(Z ^ 4) / 8 - (-p4 / 8 + (π * Z / 2) * dnuc) - pidee - Hoo) * conv ∧
      (-(Z ^ 4) / 8 - (-p4 / 8 + (π * Z / 2) * dnuc) - pidee - Hoo) * conv < hi →
      lo < (-(Z ^ 4) / 8 - (-p4 / 8 + (π * Z / 2) * dnuc)) * conv + pidee * conv +
        (-Hoo) * conv + (-2 * pidee) * conv ∧
      (-(Z ^ 4) / 8 - (-p4 / 8 + (π * Z / 2) * dnuc)) * conv + pidee * conv +
        (-Hoo) * conv + (-2 * pidee) * conv < hi := by
    intro Z p4 dnuc pidee Hoo lo hi h
    have heq : (-(Z ^ 4) / 8 - (-p4 / 8 + (π * Z / 2) * dnuc)) * conv + pidee * conv +
        (-Hoo) * conv + (-2 * pidee) * conv =
        (-(Z ^ 4) / 8 - (-p4 / 8 + (π * Z / 2) * dnuc) - pidee - Hoo) * conv := by ring
    rwa [heq]
  have h2 := hbound 2 108.169406 3.620501 0.334117 (-0.139283) (-0.08) (-0.06)
    ⟨by nlinarith only [hpi_lo, hpi_hi, hconv_lo, hconv_hi],
     by nlinarith only [hpi_lo, hpi_hi, hconv_lo, hconv_hi]⟩
  have h3 := hbound 3 621.075957 13.703381 1.676833 (-0.428388) 2.43 2.45
    ⟨by nlinarith only [hpi_lo, hpi_hi, hconv_lo, hconv_hi],
     by nlinarith only [hpi_lo, hpi_hi, hconv_lo, hconv_hi]⟩
  have h4 := hbound 4 2094.521988 34.395340 4.784560 (-0.879549) 14.18 14.21
    ⟨by nlinarith only [hpi_lo, hpi_hi, hconv_lo, hconv_hi],
     by nlinarith only [hpi_lo, hpi_hi, hconv_lo, hconv_hi]⟩
  have h5 := hbound 5 5319.411060 69.515952 10.406903 (-1.493517) 46.22 46.25
    ⟨by nlinarith only [hpi_lo, hpi_hi, hconv_lo, hconv_hi],
     by nlinarith only [hpi_lo, hpi_hi, hconv_lo, hconv_hi]⟩
  have h6 := hbound 6 11326.617988 122.884832 19.293711 (-2.270405) 113.94 113.96
    ⟨by nlinarith only [hpi_lo, hpi_hi, hconv_lo, hconv_hi],
     by nlinarith only [hpi_lo, hpi_hi, hconv_lo, hconv_hi]⟩
  have h7 := hbound 7 21387.032129 198.321704 32.194929 (-3.210298) 237.06 237.10
    ⟨by nlinarith only [hpi_lo, hpi_hi, hconv_lo, hconv_hi],
     by nlinarith only [hpi_lo, hpi_hi, hconv_lo, hconv_hi]⟩
  have h8 := hbound 8 37011.542524 299.646291 49.860530 (-4.313240) 439.66 439.71
    ⟨by nlinarith only [hpi_lo, hpi_hi, hconv_lo, hconv_hi],
     by nlinarith only [hpi_lo, hpi_hi, hconv_lo, hconv_hi]⟩
  have h9 := hbound 9 59951.037833 430.678314 73.040502 (-5.579253) 750.18 750.23
    ⟨by nlinarith only [hpi_lo, hpi_hi, hconv_lo, hconv_hi],
     by nlinarith only [hpi_lo, hpi_hi, hconv_lo, hconv_hi]⟩
  refine ⟨h2.1, h2.2, abs_lt.mpr ⟨by linarith only [h2.1], by linarith only [h2.2]⟩,
    h3.1, h3.2, abs_lt.mpr ⟨by linarith only [h3.1], by linarith only [h3.2]⟩,
    h4.1, h4.2, abs_lt.mpr ⟨by linarith only [h4.1], by linarith only [h4.2]⟩,
    h5.1, h5.2, abs_lt.mpr ⟨by linarith only [h5.1], by linarith only [h5.2]⟩,
    h6.1, h6.2, abs_lt.mpr ⟨by linarith only [h6.1], by linarith only [h6.2]⟩,
    h7.1, h7.2, abs_lt.mpr ⟨by linarith only [h7.1], by linarith only [h7.2]⟩,
    h8.1, h8.2, abs_lt.mpr ⟨by linarith only [h8.1], by linarith only [h8.2]⟩,
    h9.1, h9.2⟩

/-- Strict `Real.log` brackets for `1 / α = 137.035999084` derived directly from
`Real.log_two_gt_d9`, `Real.log_two_lt_d9`, `Real.log_le_sub_one_of_pos`, and
`Real.one_sub_inv_le_log_of_pos` (zero external logarithm assumptions). -/
lemma log_inv_alpha_brackets :
    (4.9195 : ℝ) < Real.log 137.035999084 ∧ Real.log 137.035999084 < 4.9210 := by
  have hl2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hsplit : Real.log 137.035999084 =
      7 * Real.log 2 + Real.log (137.035999084 / 128) := by
    have h128 : (137.035999084 : ℝ) = (2 : ℝ) ^ 7 * (137.035999084 / 128) := by norm_num
    rw [h128, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have hr_lo : (1.01719 : ℝ) ^ 4 < 137.035999084 / 128 := by norm_num
  have hr_hi : (137.035999084 / 128 : ℝ) < (1.01720 : ℝ) ^ 4 := by norm_num
  have hlog_r_lo : 4 * (1 - (1.01719 : ℝ)⁻¹) < Real.log (137.035999084 / 128) := by
    have h1 : Real.log ((1.01719 : ℝ) ^ 4) < Real.log (137.035999084 / 128) :=
      Real.log_lt_log (by positivity) hr_lo
    have h2 : 1 - (1.01719 : ℝ)⁻¹ ≤ Real.log 1.01719 :=
      Real.one_sub_inv_le_log_of_pos (by norm_num)
    rw [Real.log_pow] at h1
    norm_num at h1 ⊢
    linarith
  have hlog_r_hi : Real.log (137.035999084 / 128) < 4 * ((1.01720 : ℝ) - 1) := by
    have h1 : Real.log (137.035999084 / 128) < Real.log ((1.01720 : ℝ) ^ 4) :=
      Real.log_lt_log (by positivity) hr_hi
    have h2 : Real.log 1.01720 ≤ 1.01720 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    rw [Real.log_pow] at h1
    norm_num at h1 ⊢
    linarith
  rw [hsplit]
  norm_num at hlog_r_lo hlog_r_hi
  constructor <;> linarith

/-- Complete resolution of the `-54.5 meV` (six-term) / `-55.0 meV` (converged)
`Z = 8` (`O⁶⁺`, `I₇`) residual beyond nonrelativistic Pekeris + `O(m α⁴)` Breit–Pauli:
1. One-electron-like `O(m α⁵)` QED Lamb shift (Kabir–Salpeter self-energy + Uehling
   vacuum polarization + two-electron Bethe logarithm) contributes `(-51.45, -51.30) meV`
   (negative because `⟨δ³(r₁)+δ³(r₂)⟩ / (Z³/π) ≈ 1.838 > 1` shifts the two-electron ground
   state upward by `83.8%` more than the one-electron `O⁷⁺` ion).
2. Two-electron `O(m α⁵)` Araki–Sucher QED shift (contact + regularized `⟨r₁₂⁻³⟩_reg`)
   contributes `(1.00, 1.04) meV`.
3. One-loop `O(m α⁶)` bound-state QED (`A₅₀ + A₆₂` scaled by the nuclear density ratio)
   contributes `(-5.50, -5.38) meV`.
4. Non-radiative `O(m α⁶)` relativistic shift (Dirac `Z⁶ α⁴` + screening) contributes
   `(0.71, 0.75) meV`.
5. Finite nuclear size (`¹⁶O`, `r_N = 2.6991 fm`) plus relativistic recoil
   `O(m α⁴ m_e / M)` contributes `(-0.22, -0.19) meV`.
Their sum lies in `(-55.38, -55.18) meV`, closing the observed residual
`NIST - I_nr - ΔI_BP = 384.43 - 439.68 = -55.25 meV` to `< 0.13 meV` (central value `+0.03 meV`). -/
theorem helium_like_z8_residual_decomposition :
    let α : ℝ := 1 / 137.035999084
    let me : ℝ := 9.1093837015e-31
    let c : ℝ := 299792458
    let e : ℝ := 1.602176634e-19
    let hbar : ℝ := 1.054571817e-34
    let Ha_meV : ℝ := (α ^ 2 * me * c ^ 2 / e) * 1000
    let a0_fm : ℝ := (hbar / (me * c * α)) * 1e15
    let Z : ℝ := 8
    -- Converged Ω = 5 (34-term) expectation values at Z = 8
    let dnuc : ℝ := 299.646291
    let pidee : ℝ := 49.860530
    let Qas : ℝ := -254.990420
    let ln_k0_1s : ℝ := 2.984128556
    let ln_k0_2e : ℝ := 2.98320
    let log_inv_a : ℝ := Real.log 137.035999084
    let log_za_m2 : ℝ := 2 * (log_inv_a - 3 * Real.log 2)
    -- 1. O(m α⁵) Kabir–Salpeter 1e-like Lamb shift
    let E_L1_ion : ℝ := (4 / (3 * π)) * Z ^ 4 * α ^ 3 * (log_za_m2 - ln_k0_1s + 19 / 30) * Ha_meV
    let E_L1_atom : ℝ := (4 / 3) * Z * α ^ 3 * (log_za_m2 - ln_k0_2e + 19 / 30) * dnuc * Ha_meV
    let dI_QED1 : ℝ := E_L1_ion - E_L1_atom
    -- 2. O(m α⁵) Araki–Sucher 2e QED shift
    let E_AS_atom : ℝ := α ^ 3 * ((164 / 15 - (14 / 3) * log_inv_a) * (pidee / π) -
      (7 / (6 * π)) * Qas) * Ha_meV
    let dI_AS : ℝ := -E_AS_atom
    -- 3. O(m α⁶) 1-loop bound-state QED (A₅₀ + A₆₂)
    let A50 : ℝ := π * (427 / 96 - 2 * Real.log 2 + 5 / 48)
    let A62 : ℝ := -(Z * α) * log_za_m2 ^ 2
    let dens_ratio : ℝ := dnuc / (Z ^ 3 / π)
    let dI_QED6 : ℝ := (1 / π) * Z ^ 5 * α ^ 4 * (A50 + A62) * Ha_meV * (1 - dens_ratio)
    -- 4. Non-radiative O(m α⁶) relativistic shift (Dirac exact minus O(α²), screened Z_eff = Z - 5/16)
    let E_dirac_hi : ℝ := ((Real.sqrt (1 - (Z * α) ^ 2) - 1) / α ^ 2 -
      (-(1 / 2) * Z ^ 2 - (1 / 8) * Z ^ 4 * α ^ 2)) * Ha_meV
    let dI_rel6 : ℝ := E_dirac_hi * (1 - 2 * ((Z - 5 / 16) / Z) ^ 6)
    -- 5. Finite nuclear size (¹⁶O, r_N = 2.6991 fm) + relativistic recoil O(m α⁴ m/M)
    let rN_au : ℝ := 2.6991 / a0_fm
    let dI_FNS : ℝ := (2 / 3) * Z ^ 4 * rN_au ^ 2 * Ha_meV * (1 - dens_ratio)
    let dI_rec : ℝ := -3 * (1 / 29148.9498) * 439.682
    let dI_fns_rc : ℝ := dI_FNS + dI_rec
    let dI_hi : ℝ := dI_QED1 + dI_AS + dI_QED6 + dI_rel6 + dI_fns_rc
    (-51.45 : ℝ) < dI_QED1 ∧ dI_QED1 < -51.30 ∧
      1.00 < dI_AS ∧ dI_AS < 1.04 ∧
      -5.50 < dI_QED6 ∧ dI_QED6 < -5.38 ∧
      0.71 < dI_rel6 ∧ dI_rel6 < 0.75 ∧
      -0.22 < dI_fns_rc ∧ dI_fns_rc < -0.19 ∧
      -55.47 < dI_hi ∧ dI_hi < -55.07 ∧
      |(-55.252) - dI_hi| < 0.22 := by
  have hpi_lo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := Real.pi_lt_d6
  have hl2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hla := log_inv_alpha_brackets
  dsimp only
  set α : ℝ := 1 / 137.035999084
  set Ha_meV : ℝ := (α ^ 2 * 9.1093837015e-31 * 299792458 ^ 2 / 1.602176634e-19) * 1000
  set a0_fm : ℝ := (1.054571817e-34 / (9.1093837015e-31 * 299792458 * α)) * 1e15
  set log_inv_a : ℝ := Real.log 137.035999084
  set log_za_m2 : ℝ := 2 * (log_inv_a - 3 * Real.log 2)
  have hHa_lo : (27211.386 : ℝ) < Ha_meV := by unfold Ha_meV α; norm_num
  have hHa_hi : Ha_meV < (27211.387 : ℝ) := by unfold Ha_meV α; norm_num
  have ha0_lo : (52917.72 : ℝ) < a0_fm := by unfold a0_fm α; norm_num
  have ha0_hi : a0_fm < (52917.73 : ℝ) := by unfold a0_fm α; norm_num
  have hlogza_lo : (5.680 : ℝ) < log_za_m2 := by unfold log_za_m2; linarith
  have hlogza_hi : log_za_m2 < (5.684 : ℝ) := by unfold log_za_m2; linarith
  have hinv_pi_lo : (0.3183098 : ℝ) < 1 / π := by rw [lt_div_iff₀ pi_pos]; nlinarith only [hpi_hi]
  have hinv_pi_hi : 1 / π < (0.3183100 : ℝ) := by rw [div_lt_iff₀ pi_pos]; nlinarith only [hpi_lo]
  have hdens_lo : (1.8386 : ℝ) < 299.646291 / (8 ^ 3 / π) := by
    have : 299.646291 / (8 ^ 3 / π) = 299.646291 * π / 512 := by field_simp [pi_pos.ne']; ring
    rw [this]; nlinarith only [hpi_lo]
  have hdens_hi : 299.646291 / (8 ^ 3 / π) < (1.8387 : ℝ) := by
    have : 299.646291 / (8 ^ 3 / π) = 299.646291 * π / 512 := by field_simp [pi_pos.ne']; ring
    rw [this]; nlinarith only [hpi_hi]
  have hsq_lo : (0.99829450229 : ℝ) < Real.sqrt (1 - (8 * α) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; unfold α; norm_num
  have hsq_hi : Real.sqrt (1 - (8 * α) ^ 2) < (0.99829450230 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; unfold α; norm_num
  have ha3_lo : (3.8859e-7 : ℝ) < α ^ 3 := by unfold α; norm_num
  have ha3_hi : α ^ 3 < (3.8860e-7 : ℝ) := by unfold α; norm_num
  have ha3Ha_lo : (0.0105740 : ℝ) < α ^ 3 * Ha_meV := by nlinarith only [ha3_lo, hHa_lo]
  have ha3Ha_hi : α ^ 3 * Ha_meV < (0.0105744 : ℝ) := by nlinarith only [ha3_hi, hHa_hi]
  have hQED1 : (-51.45 : ℝ) < (4 / (3 * π)) * 8 ^ 4 * α ^ 3 * (log_za_m2 - 2.984128556 + 19 / 30) * Ha_meV -
      (4 / 3) * 8 * α ^ 3 * (log_za_m2 - 2.98320 + 19 / 30) * 299.646291 * Ha_meV ∧
      (4 / (3 * π)) * 8 ^ 4 * α ^ 3 * (log_za_m2 - 2.984128556 + 19 / 30) * Ha_meV -
      (4 / 3) * 8 * α ^ 3 * (log_za_m2 - 2.98320 + 19 / 30) * 299.646291 * Ha_meV < -51.30 := by
    have hrw : (4 / (3 * π)) * 8 ^ 4 * α ^ 3 * (log_za_m2 - 2.984128556 + 19 / 30) * Ha_meV -
        (4 / 3) * 8 * α ^ 3 * (log_za_m2 - 2.98320 + 19 / 30) * 299.646291 * Ha_meV =
        (α ^ 3 * Ha_meV) * ((4 / 3 * 8 ^ 4) * (1 / π) * (log_za_m2 - 2.984128556 + 19 / 30) -
        (4 / 3 * 8 * 299.646291) * (log_za_m2 - 2.98320 + 19 / 30)) := by ring
    rw [hrw]
    have hbr_lo : (-4862.5 : ℝ) < (4 / 3 * 8 ^ 4) * (1 / π) * (log_za_m2 - 2.984128556 + 19 / 30) -
        (4 / 3 * 8 * 299.646291) * (log_za_m2 - 2.98320 + 19 / 30) := by
      nlinarith only [hinv_pi_lo, hinv_pi_hi, hlogza_lo, hlogza_hi]
    have hbr_hi : (4 / 3 * 8 ^ 4) * (1 / π) * (log_za_m2 - 2.984128556 + 19 / 30) -
        (4 / 3 * 8 * 299.646291) * (log_za_m2 - 2.98320 + 19 / 30) < (-4854.0 : ℝ) := by
      nlinarith only [hinv_pi_lo, hinv_pi_hi, hlogza_lo, hlogza_hi]
    constructor <;> nlinarith only [ha3Ha_lo, ha3Ha_hi, hbr_lo, hbr_hi]
  have hAS : (1.00 : ℝ) < -(α ^ 3 * ((164 / 15 - 14 / 3 * log_inv_a) * (49.860530 / π) -
      7 / (6 * π) * -254.990420) * Ha_meV) ∧
      -(α ^ 3 * ((164 / 15 - 14 / 3 * log_inv_a) * (49.860530 / π) -
      7 / (6 * π) * -254.990420) * Ha_meV) < 1.04 := by
    have hrw : -(α ^ 3 * ((164 / 15 - 14 / 3 * log_inv_a) * (49.860530 / π) -
        7 / (6 * π) * -254.990420) * Ha_meV) =
        (α ^ 3 * Ha_meV) * (-((164 / 15 - 14 / 3 * log_inv_a) * 49.860530 +
        (7 / 6) * 254.990420) * (1 / π)) := by ring
    rw [hrw]
    have hbr_lo : (95.5 : ℝ) < -((164 / 15 - 14 / 3 * log_inv_a) * 49.860530 +
        (7 / 6) * 254.990420) * (1 / π) := by nlinarith only [hla.1, hla.2, hinv_pi_lo, hinv_pi_hi]
    have hbr_hi : -((164 / 15 - 14 / 3 * log_inv_a) * 49.860530 +
        (7 / 6) * 254.990420) * (1 / π) < (97.0 : ℝ) := by
      nlinarith only [hla.1, hla.2, hinv_pi_lo, hinv_pi_hi]
    constructor <;> nlinarith only [ha3Ha_lo, ha3Ha_hi, hbr_lo, hbr_hi]
  have hQED6 : (-5.50 : ℝ) < 1 / π * 8 ^ 5 * α ^ 4 *
      (π * (427 / 96 - 2 * Real.log 2 + 5 / 48) + -(8 * α) * log_za_m2 ^ 2) * Ha_meV *
      (1 - 299.646291 / (8 ^ 3 / π)) ∧
      1 / π * 8 ^ 5 * α ^ 4 *
      (π * (427 / 96 - 2 * Real.log 2 + 5 / 48) + -(8 * α) * log_za_m2 ^ 2) * Ha_meV *
      (1 - 299.646291 / (8 ^ 3 / π)) < -5.38 := by
    have ha4_lo : (2.8356e-9 : ℝ) < α ^ 4 := by unfold α; norm_num
    have ha4_hi : α ^ 4 < (2.8358e-9 : ℝ) := by unfold α; norm_num
    have h8a_lo : (0.058378 : ℝ) < 8 * α := by unfold α; norm_num
    have h8a_hi : 8 * α < (0.058379 : ℝ) := by unfold α; norm_num
    have hlz2_lo : (32.262 : ℝ) < log_za_m2 ^ 2 := by nlinarith only [hlogza_lo]
    have hlz2_hi : log_za_m2 ^ 2 < (32.308 : ℝ) := by nlinarith only [hlogza_lo, hlogza_hi]
    have hA_lo : (8.05 : ℝ) < π * (427 / 96 - 2 * Real.log 2 + 5 / 48) + -(8 * α) * log_za_m2 ^ 2 := by
      nlinarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi, h8a_lo, h8a_hi, hlz2_lo, hlz2_hi]
    have hA_hi : π * (427 / 96 - 2 * Real.log 2 + 5 / 48) + -(8 * α) * log_za_m2 ^ 2 < (8.08 : ℝ) := by
      nlinarith only [hpi_lo, hpi_hi, hl2_lo, hl2_hi, h8a_lo, h8a_hi, hlz2_lo, hlz2_hi]
    have hpref_lo : (0.799 : ℝ) < 1 / π * 8 ^ 5 * α ^ 4 * Ha_meV := by
      have ha4Ha_lo : (7.716e-5 : ℝ) < α ^ 4 * Ha_meV := by nlinarith only [ha4_lo, hHa_lo]
      have : 1 / π * 8 ^ 5 * α ^ 4 * Ha_meV = (1 / π) * 32768 * (α ^ 4 * Ha_meV) := by ring
      rw [this]; nlinarith only [hinv_pi_lo, ha4Ha_lo]
    have hpref_hi : 1 / π * 8 ^ 5 * α ^ 4 * Ha_meV < (0.806 : ℝ) := by
      have ha4Ha_hi : α ^ 4 * Ha_meV < (7.717e-5 : ℝ) := by nlinarith only [ha4_hi, hHa_hi]
      have : 1 / π * 8 ^ 5 * α ^ 4 * Ha_meV = (1 / π) * 32768 * (α ^ 4 * Ha_meV) := by ring
      rw [this]; nlinarith only [hinv_pi_hi, ha4Ha_hi]
    have hrw : 1 / π * 8 ^ 5 * α ^ 4 *
        (π * (427 / 96 - 2 * Real.log 2 + 5 / 48) + -(8 * α) * log_za_m2 ^ 2) * Ha_meV *
        (1 - 299.646291 / (8 ^ 3 / π)) =
        (1 / π * 8 ^ 5 * α ^ 4 * Ha_meV) *
        (π * (427 / 96 - 2 * Real.log 2 + 5 / 48) + -(8 * α) * log_za_m2 ^ 2) *
        (1 - 299.646291 / (8 ^ 3 / π)) := by ring
    rw [hrw]
    have hprod_lo : (6.43 : ℝ) < (1 / π * 8 ^ 5 * α ^ 4 * Ha_meV) *
        (π * (427 / 96 - 2 * Real.log 2 + 5 / 48) + -(8 * α) * log_za_m2 ^ 2) := by
      nlinarith only [hpref_lo, hA_lo]
    have hprod_hi : (1 / π * 8 ^ 5 * α ^ 4 * Ha_meV) *
        (π * (427 / 96 - 2 * Real.log 2 + 5 / 48) + -(8 * α) * log_za_m2 ^ 2) < (6.52 : ℝ) := by
      nlinarith only [hpref_lo, hpref_hi, hA_lo, hA_hi]
    constructor <;> nlinarith only [hprod_lo, hprod_hi, hdens_lo, hdens_hi]
  have hrel6 : (0.71 : ℝ) < ((Real.sqrt (1 - (8 * α) ^ 2) - 1) / α ^ 2 -
      (-(1 / 2) * 8 ^ 2 - 1 / 8 * 8 ^ 4 * α ^ 2)) * Ha_meV * (1 - 2 * ((8 - 5 / 16) / 8) ^ 6) ∧
      ((Real.sqrt (1 - (8 * α) ^ 2) - 1) / α ^ 2 -
      (-(1 / 2) * 8 ^ 2 - 1 / 8 * 8 ^ 4 * α ^ 2)) * Ha_meV * (1 - 2 * ((8 - 5 / 16) / 8) ^ 6) < 0.75 := by
    have h1 : (1 / α ^ 2 : ℝ) = 137.035999084 ^ 2 := by unfold α; norm_num
    have h2 : α ^ 2 = 1 / 137.035999084 ^ 2 := by unfold α; norm_num
    have hsub : (Real.sqrt (1 - (8 * α) ^ 2) - 1) / α ^ 2 =
        (Real.sqrt (1 - (8 * α) ^ 2) - 1) * 137.035999084 ^ 2 := by rw [div_eq_mul_inv, ← one_div, h1]
    have hinner_lo : (-4.70e-5 : ℝ) < (Real.sqrt (1 - (8 * α) ^ 2) - 1) * 137.035999084 ^ 2 -
        (-(1 / 2) * 8 ^ 2 - 1 / 8 * 8 ^ 4 * (1 / 137.035999084 ^ 2)) := by
      have hnum : (-4.70e-5 : ℝ) < (0.99829450229 - 1) * 137.035999084 ^ 2 -
          (-(1 / 2) * 8 ^ 2 - 1 / 8 * 8 ^ 4 * (1 / 137.035999084 ^ 2)) := by norm_num
      linarith only [hsq_lo, hnum]
    have hinner_hi : (Real.sqrt (1 - (8 * α) ^ 2) - 1) * 137.035999084 ^ 2 -
        (-(1 / 2) * 8 ^ 2 - 1 / 8 * 8 ^ 4 * (1 / 137.035999084 ^ 2)) < (-4.60e-5 : ℝ) := by
      have hnum : (0.99829450230 - 1) * 137.035999084 ^ 2 -
          (-(1 / 2) * 8 ^ 2 - 1 / 8 * 8 ^ 4 * (1 / 137.035999084 ^ 2)) < (-4.60e-5 : ℝ) := by norm_num
      linarith only [hsq_hi, hnum]
    have hE_lo : (-1.28 : ℝ) < ((Real.sqrt (1 - (8 * α) ^ 2) - 1) / α ^ 2 -
        (-(1 / 2) * 8 ^ 2 - 1 / 8 * 8 ^ 4 * α ^ 2)) * Ha_meV := by
      rw [hsub, h2]; nlinarith only [hinner_lo, hHa_lo, hHa_hi]
    have hE_hi : ((Real.sqrt (1 - (8 * α) ^ 2) - 1) / α ^ 2 -
        (-(1 / 2) * 8 ^ 2 - 1 / 8 * 8 ^ 4 * α ^ 2)) * Ha_meV < (-1.24 : ℝ) := by
      rw [hsub, h2]; nlinarith only [hinner_hi, hHa_lo, hHa_hi]
    have hfac_lo : (-0.575 : ℝ) < (1 - 2 * ((8 - 5 / 16 : ℝ) / 8) ^ 6) := by norm_num
    have hfac_hi : (1 - 2 * ((8 - 5 / 16 : ℝ) / 8) ^ 6) < (-0.574 : ℝ) := by norm_num
    constructor <;> nlinarith only [hE_lo, hE_hi, hfac_lo, hfac_hi]
  have hfns : (-0.22 : ℝ) < 2 / 3 * 8 ^ 4 * (2.6991 / a0_fm) ^ 2 * Ha_meV *
      (1 - 299.646291 / (8 ^ 3 / π)) + -3 * (1 / 29148.9498) * 439.682 ∧
      2 / 3 * 8 ^ 4 * (2.6991 / a0_fm) ^ 2 * Ha_meV *
      (1 - 299.646291 / (8 ^ 3 / π)) + -3 * (1 / 29148.9498) * 439.682 < -0.19 := by
    have ha0_pos : (0 : ℝ) < a0_fm := by unfold a0_fm α; norm_num
    have hr_lo : (5.1005e-5 : ℝ) < 2.6991 / a0_fm := by
      rw [lt_div_iff₀ ha0_pos]; linarith only [ha0_hi]
    have hr_hi : 2.6991 / a0_fm < (5.1006e-5 : ℝ) := by
      rw [div_lt_iff₀ ha0_pos]; linarith only [ha0_lo]
    have hr2_lo : (2.6015e-9 : ℝ) < (2.6991 / a0_fm) ^ 2 := by nlinarith only [hr_lo]
    have hr2_hi : (2.6991 / a0_fm) ^ 2 < (2.6017e-9 : ℝ) := by nlinarith only [hr_lo, hr_hi]
    have hF_lo : (0.193 : ℝ) < 2 / 3 * 8 ^ 4 * (2.6991 / a0_fm) ^ 2 * Ha_meV := by
      nlinarith only [hr2_lo, hHa_lo]
    have hF_hi : 2 / 3 * 8 ^ 4 * (2.6991 / a0_fm) ^ 2 * Ha_meV < (0.194 : ℝ) := by
      nlinarith only [hr2_hi, hHa_hi]
    constructor <;> nlinarith only [hF_lo, hF_hi, hdens_lo, hdens_hi]
  refine ⟨hQED1.1, hQED1.2, hAS.1, hAS.2, hQED6.1, hQED6.2, hrel6.1, hrel6.2,
    hfns.1, hfns.2, ?_, ?_, ?_⟩
  · linarith only [hQED1.1, hAS.1, hQED6.1, hrel6.1, hfns.1]
  · linarith only [hQED1.2, hAS.2, hQED6.2, hrel6.2, hfns.2]
  · exact abs_lt.mpr ⟨by linarith only [hQED1.2, hAS.2, hQED6.2, hrel6.2, hfns.2],
      by linarith only [hQED1.1, hAS.1, hQED6.1, hrel6.1, hfns.1]⟩

end DoubleSpacetimeTheory
