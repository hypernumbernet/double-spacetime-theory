import DoubleSpacetimeTheory.Discrete.DiscreteWarp
import DoubleSpacetimeTheory.Quantum.ExtendedLogic
import DoubleSpacetimeTheory.Quantum.WeylChannel

/-!
# Linear CPTP boarding, alighting, and Lindblad locking on specialized lattices `N = 2 d`

Constructive algebraic resolution of the channel structure of Problem 3 in
`papers/dst-discrete-warp.tex` for any odd `d ≥ 3` (`N = 2 d`, null-free specialized lattice):

1. For any coset representative map `σ : Fin d → ZMod (2 * d)` with `(σ r).val % d = r.val`
   and `σ 0 = 0`, the Kraus family `K_r = P_d S_{-σ r}` defines a linear, trace-preserving,
   completely positive, idempotent boarding channel `ℬ_d^σ` that deterministically locks every
   input state into `ran(P_d)`, commutes with the causal-polarity half-turn `T_{1/2} = S_d`,
   and is strictly non-unital (`ℬ_d^σ(I) = d P_d ≠ I`), witnessing the Landauer entropy export
   `log d` of resetting the odd-prime register.
2. Two canonical gauges are constructed:
   - `parityGauge` (even shifts): commutes with the algebraic parity projection `P_2`.
   - `polarityGauge` (positive-cosine shifts): commutes with the physical signed-time sector
     projection `Π_+`, mapping every positive-time state deterministically to the pure flat
     pole `|0⟩⟨0|` (`Ω = +1`) with zero leakage into the negative-time layer.
3. The alighting twirl `𝒜_d^σ(ρ) = (1 / d) ∑_r S_{σ r} ρ S_{σ r}†` is unital CPTP, maps
   `P_d` to `(1 / d) I`, and forms an exact recovery pair `ℬ_d^σ(𝒜_d^σ(P_d ρ P_d)) = P_d ρ P_d`
   on the locked subspace for every gauge.
4. The continuous-time GKSL (Lindblad) generator with jump operators `L_r = √γ K_r` (`r ≠ 0`)
   satisfies `∑_{r ≠ 0} L_r† L_r = γ (I - P_d)` and admits an exact closed-form trajectory
   whose unlocked population decays as `exp(-γ t)`.
-/

namespace DoubleSpacetimeTheory.WarpChannel

open Complex DiscreteWarp DualFourier Finset Matrix Real
open scoped BigOperators

noncomputable section

/-- Canonical odd-prime divisibility projection `P_d` on `ℤ / (2 d) ℤ`. -/
def projOdd (d : ℕ) : Matrix (ZMod (2 * d)) (ZMod (2 * d)) ℂ :=
  divisibilityProj (2 * d) d

/-- Algebraic parity projection `P_2` on `ℤ / (2 d) ℤ`. -/
def projParity (d : ℕ) : Matrix (ZMod (2 * d)) (ZMod (2 * d)) ℂ :=
  divisibilityProj (2 * d) 2

/-- Physical positive-time sector predicate on `ℤ / (2 d) ℤ` (`d` odd):
`2 m < d ∨ 3 d < 2 m`, equivalently `cos(π m / d) > 0`. -/
def isPosTime (d : ℕ) (j : ZMod (2 * d)) : Prop :=
  2 * j.val < d ∨ 3 * d < 2 * j.val

instance (d : ℕ) (j : ZMod (2 * d)) : Decidable (isPosTime d j) := by
  unfold isPosTime
  infer_instance

/-- Positive-time sector projection `Π_+` on `ℤ / (2 d) ℤ`. -/
def posTimeProj (d : ℕ) : Matrix (ZMod (2 * d)) (ZMod (2 * d)) ℂ :=
  Matrix.of fun j k => if j = k ∧ isPosTime d j then 1 else 0

/-- Half-turn causal-polarity involution `T_{1/2} = S_d` on `ℤ / (2 d) ℤ`. -/
def halfTurn (d : ℕ) [NeZero (2 * d)] : Matrix (ZMod (2 * d)) (ZMod (2 * d)) ℂ :=
  dualCircleShiftMatrix (d : ZMod (2 * d))

/-- On `N = 2 d` (`d > 0`), the locked sites `d ∣ m` are precisely the two flat poles `m = 0`
(`Ω = +1`) and `m = d` (`Ω = -1`). -/
theorem locked_basis_poles {d : ℕ} [NeZero (2 * d)] (hd : 0 < d) (j : ZMod (2 * d)) :
    (d ∣ j.val ↔ j = 0 ∨ j = (d : ZMod (2 * d))) ∧
    Real.cos (2 * π * ((0 : ℕ) : ℝ) / (2 * (d : ℝ))) = 1 ∧
    Real.cos (2 * π * (d : ℝ) / (2 * (d : ℝ))) = -1 := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hdiv
      have hlt : j.val < 2 * d := j.val_lt
      obtain ⟨q, hq⟩ := hdiv
      have hq2 : q = 0 ∨ q = 1 := by
        by_contra h
        push Not at h
        have : 2 ≤ q := by omega
        have : 2 * d ≤ d * q := by nlinarith
        omega
      rcases hq2 with rfl | rfl
      · left
        apply ZMod.val_injective
        simp [hq]
      · right
        apply ZMod.val_injective
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : d < 2 * d)]
        omega
    · rintro (rfl | rfl)
      · simp
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : d < 2 * d)]
  · simp
  · rw [show 2 * π * (d : ℝ) / (2 * (d : ℝ)) = π by field_simp [hdR], Real.cos_pi]

/-- Equivalence between `isPosTime d j` and strict positivity of `Ω_j = cos(2 π j / (2 d))`
for every odd `d > 0`. -/
theorem isPosTime_iff_cos_pos {d : ℕ} [NeZero (2 * d)] (hodd : Odd d) (hd : 0 < d)
    (j : ZMod (2 * d)) :
    isPosTime d j ↔ 0 < Real.cos (2 * π * (j.val : ℝ) / (2 * (d : ℝ))) := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlt : j.val < 2 * d := j.val_lt
  have hrew : 2 * π * (j.val : ℝ) / (2 * (d : ℝ)) = π * (j.val : ℝ) / (d : ℝ) := by
    field_simp [hdR.ne']
  rw [hrew]
  unfold isPosTime
  have hmod : d % 2 = 1 := Nat.odd_iff.mp hodd
  constructor
  · rintro (h1 | h2)
    · have h1R : (j.val : ℝ) < (d : ℝ) / 2 := by
        have : (2 * j.val : ℝ) < d := by exact_mod_cast h1
        linarith
      apply Real.cos_pos_of_mem_Ioo
      constructor
      · have : 0 ≤ π * (j.val : ℝ) / (d : ℝ) := by positivity
        linarith [pi_pos]
      · rw [div_lt_iff₀ hdR]
        nlinarith [pi_pos, h1R]
    · have h2R : 3 * (d : ℝ) / 2 < (j.val : ℝ) := by
        have : (3 * d : ℝ) < 2 * j.val := by exact_mod_cast h2
        linarith
      have hltR : (j.val : ℝ) < 2 * (d : ℝ) := by exact_mod_cast hlt
      rw [← Real.cos_sub_two_pi]
      apply Real.cos_pos_of_mem_Ioo
      constructor
      · have hdiv : 3 * π / 2 < π * (j.val : ℝ) / (d : ℝ) := by
          rw [lt_div_iff₀ hdR]; nlinarith [pi_pos, h2R]
        linarith
      · have hdiv : π * (j.val : ℝ) / (d : ℝ) < 2 * π := by
          rw [div_lt_iff₀ hdR]; nlinarith [pi_pos, hltR]
        linarith [pi_pos]
  · intro hcos
    by_contra hnot
    push Not at hnot
    have hlo : d < 2 * j.val := by omega
    have hhi : 2 * j.val < 3 * d := by omega
    have hloR : (d : ℝ) / 2 < (j.val : ℝ) := by
      have : (d : ℝ) < 2 * j.val := by exact_mod_cast hlo
      linarith
    have hhiR : (j.val : ℝ) < 3 * (d : ℝ) / 2 := by
      have : (2 * j.val : ℝ) < 3 * d := by exact_mod_cast hhi
      linarith
    have hneg : Real.cos (π * (j.val : ℝ) / (d : ℝ)) < 0 := by
      have hshift : Real.cos (π * (j.val : ℝ) / (d : ℝ)) =
          -Real.cos (π * (j.val : ℝ) / (d : ℝ) - π) := by
        rw [Real.cos_sub_pi, neg_neg]
      rw [hshift, neg_lt_zero]
      apply Real.cos_pos_of_mem_Ioo
      constructor
      · have : π / 2 < π * (j.val : ℝ) / (d : ℝ) := by
          rw [lt_div_iff₀ hdR]; nlinarith [pi_pos, hloR]
        linarith
      · have : π * (j.val : ℝ) / (d : ℝ) < 3 * π / 2 := by
          rw [div_lt_iff₀ hdR]; nlinarith [pi_pos, hhiR]
        linarith
    linarith

/-! ### Canonical coset representative gauges -/

/-- A valid coset representative map `σ : Fin d → ZMod (2 * d)` for `d ℤ / (2 d) ℤ`. -/
structure CosetGauge (d : ℕ) where
  rep : Fin d → ZMod (2 * d)
  mod_eq : ∀ r : Fin d, (rep r).val % d = r.val
  zero_eq : ∀ h0 : 0 < d, rep ⟨0, h0⟩ = 0

/-- Parity-preserving gauge: unique even representative in `{r, r + d}` for odd `d`. -/
def parityGauge {d : ℕ} [NeZero (2 * d)] (_hodd : Odd d) : CosetGauge d where
  rep r := if r.val % 2 = 0 then (r.val : ZMod (2 * d)) else ((r.val + d : ℕ) : ZMod (2 * d))
  mod_eq r := by
    split_ifs
    · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : r.val < 2 * d),
        Nat.mod_eq_of_lt r.isLt]
    · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : r.val + d < 2 * d),
        Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
  zero_eq _ := by simp

theorem parityGauge_even {d : ℕ} [NeZero (2 * d)] (hodd : Odd d) (r : Fin d) :
    2 ∣ ((parityGauge hodd).rep r).val := by
  have hmod : d % 2 = 1 := Nat.odd_iff.mp hodd
  dsimp only [parityGauge]
  split_ifs with h
  · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : r.val < 2 * d)]
    omega
  · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : r.val + d < 2 * d)]
    omega

/-- Signed-time polarity-preserving gauge: unique positive-cosine representative in `{r, r + d}`. -/
def polarityGauge {d : ℕ} [NeZero (2 * d)] (_hodd : Odd d) : CosetGauge d where
  rep r := if 2 * r.val < d then (r.val : ZMod (2 * d)) else ((r.val + d : ℕ) : ZMod (2 * d))
  mod_eq r := by
    split_ifs
    · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : r.val < 2 * d),
        Nat.mod_eq_of_lt r.isLt]
    · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : r.val + d < 2 * d),
        Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
  zero_eq h0 := by
    have hd0 : d ≠ 0 := h0.ne'
    simp [hd0]

theorem polarityGauge_posTime {d : ℕ} [NeZero (2 * d)] (hodd : Odd d) (r : Fin d) :
    isPosTime d ((polarityGauge hodd).rep r) := by
  have hmod : d % 2 = 1 := Nat.odd_iff.mp hodd
  dsimp only [polarityGauge, isPosTime]
  split_ifs with h
  · left
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : r.val < 2 * d)]
    exact h
  · right
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : r.val + d < 2 * d)]
    omega

/-! ### Kraus boarding channel `ℬ_d^σ` and its exact properties -/

/-- Boarding Kraus operator `K_r = P_d S_{-σ(r)}`. -/
def boardingKraus {d : ℕ} [NeZero (2 * d)] (g : CosetGauge d) (r : Fin d) :
    Matrix (ZMod (2 * d)) (ZMod (2 * d)) ℂ :=
  projOdd d * dualCircleShiftMatrix (-g.rep r)

/-- Linear CPTP boarding channel `ℬ_d^g(ρ) = ∑_r K_r ρ K_r†`. -/
def boardingChannel {d : ℕ} [NeZero (2 * d)] (g : CosetGauge d)
    (ρ : Matrix (ZMod (2 * d)) (ZMod (2 * d)) ℂ) :
    Matrix (ZMod (2 * d)) (ZMod (2 * d)) ℂ :=
  ∑ r : Fin d, boardingKraus g r * ρ * (boardingKraus g r)ᴴ

lemma boardingKraus_apply {d : ℕ} [NeZero (2 * d)] (g : CosetGauge d) (r : Fin d)
    (j k : ZMod (2 * d)) :
    boardingKraus g r j k = if d ∣ j.val ∧ k = j + g.rep r then 1 else 0 := by
  rw [boardingKraus, Matrix.mul_apply, Finset.sum_eq_single j]
  · simp only [projOdd, divisibilityProj_apply, true_and, dualCircleShiftMatrix_apply,
      sub_neg_eq_add]
    by_cases h1 : d ∣ j.val <;> by_cases h2 : k = j + g.rep r <;> simp [h1, h2]
  · intro t _ ht
    simp [projOdd, divisibilityProj_apply, Ne.symm ht]
  · simp

/-- Fundamental residue lemma on `ZMod (2 * d)`: `d ∣ (k - g.rep r).val ↔ k.val % d = r.val`. -/
private lemma dvd_sub_rep_iff {d : ℕ} [NeZero (2 * d)] (g : CosetGauge d)
    (r : Fin d) (k : ZMod (2 * d)) :
    d ∣ (k - g.rep r).val ↔ k.val % d = r.val := by
  have hle : (g.rep r).val ≤ 2 * d := (g.rep r).val_lt.le
  have h1 : k - g.rep r = ((k.val + (2 * d - (g.rep r).val) : ℕ) : ZMod (2 * d)) := by
    rw [Nat.cast_add, Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ZMod.natCast_self]
    ring
  have hval : (k - g.rep r).val % d = (k.val + (2 * d - (g.rep r).val)) % d := by
    rw [h1, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_mul_left d 2)]
  have hmod_r : (g.rep r).val % d = r.val := g.mod_eq r
  have hrlt : r.val < d := r.isLt
  have hadd_mod : (k.val + (2 * d - (g.rep r).val)) % d =
      (k.val % d + (2 * d - (g.rep r).val) % d) % d := Nat.add_mod _ _ _
  have hcomp_mod : (2 * d - (g.rep r).val) % d = (d - r.val) % d := by
    have hlt_r : (g.rep r).val < 2 * d := (g.rep r).val_lt
    by_cases hlt : (g.rep r).val < d
    · have heq : (g.rep r).val = r.val := by
        rw [← Nat.mod_eq_of_lt hlt, hmod_r]
      rw [heq, show 2 * d - r.val = d + (d - r.val) by omega, Nat.add_mod_left]
    · have heq : (g.rep r).val = r.val + d := by
        have : ((g.rep r).val - d) % d = r.val := by
          have hsub : (g.rep r).val = ((g.rep r).val - d) + d := by omega
          conv_lhs at hmod_r => rw [hsub]
          rwa [Nat.add_mod_right] at hmod_r
        have hlt2 : (g.rep r).val - d < d := by omega
        rw [Nat.mod_eq_of_lt hlt2] at this
        omega
      rw [heq, show 2 * d - (r.val + d) = d - r.val by omega]
  rw [Nat.dvd_iff_mod_eq_zero, hval, hadd_mod, hcomp_mod]
  have hk_lt : k.val % d < d := Nat.mod_lt k.val (by omega)
  by_cases hr0 : r.val = 0
  · simp [hr0, Nat.mod_eq_of_lt hk_lt]
  · have hsub_lt : d - r.val < d := by omega
    rw [Nat.mod_eq_of_lt hsub_lt]
    constructor
    · intro h0
      have hdiv : d ∣ k.val % d + (d - r.val) := Nat.dvd_iff_mod_eq_zero.mpr h0
      obtain ⟨q, hq⟩ := hdiv
      have hq1 : q = 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : q = 0 := by omega
          subst this; omega
        · have : 2 ≤ q := by omega
          have : 2 * d ≤ d * q := by nlinarith
          omega
      subst hq1
      omega
    · intro heq
      rw [heq, show r.val + (d - r.val) = d by omega, Nat.mod_self]

/-- Exact CPTP completeness: `∑_r K_r† K_r = I`. -/
theorem boardingKraus_complete {d : ℕ} [NeZero (2 * d)] (hd : 0 < d) (g : CosetGauge d) :
    ∑ r : Fin d, (boardingKraus g r)ᴴ * boardingKraus g r = 1 := by
  ext k l
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, boardingKraus_apply,
    Matrix.one_apply]
  have hinner : ∀ r : Fin d,
      (∑ j : ZMod (2 * d),
        star (if d ∣ j.val ∧ k = j + g.rep r then (1 : ℂ) else 0) *
          (if d ∣ j.val ∧ l = j + g.rep r then 1 else 0)) =
      if k = l ∧ k.val % d = r.val then 1 else 0 := by
    intro r
    rw [Finset.sum_eq_single (k - g.rep r)]
    · have hk' : (k - g.rep r) + g.rep r = k := sub_add_cancel k (g.rep r)
      have hiff := dvd_sub_rep_iff g r k
      rw [hk']
      by_cases hkl : k = l
      · subst hkl
        by_cases hdiv : d ∣ (k - g.rep r).val
        · rw [ite_eq_left ⟨hdiv, rfl⟩, ite_eq_left ⟨rfl, hiff.mp hdiv⟩]
          simp
        · rw [ite_eq_right (fun h => hdiv h.1), ite_eq_right (fun h => hdiv (hiff.mpr h.2))]
          simp
      · by_cases hdiv : d ∣ (k - g.rep r).val
        · simp [hkl, Ne.symm hkl, hdiv]
        · simp [hkl, Ne.symm hkl, hdiv]
    · intro j _ hj
      have hk : k ≠ j + g.rep r := fun h => hj (eq_sub_of_add_eq h.symm)
      simp [hk]
    · simp
  simp_rw [hinner]
  by_cases hkl : k = l
  · subst hkl
    simp only [true_and, ite_true]
    rw [Finset.sum_eq_single ⟨k.val % d, Nat.mod_lt k.val hd⟩]
    · simp
    · intro r _ hr
      have : k.val % d ≠ r.val := fun h => hr (Fin.ext h.symm)
      simp [this]
    · simp
  · simp [hkl]

/-- Exact trace preservation of the boarding channel: `tr(ℬ_d^g(ρ)) = tr(ρ)`. -/
theorem boardingChannel_trace {d : ℕ} [NeZero (2 * d)] (hd : 0 < d) (g : CosetGauge d)
    (ρ : Matrix (ZMod (2 * d)) (ZMod (2 * d)) ℂ) :
    Matrix.trace (boardingChannel g ρ) = Matrix.trace ρ := by
  unfold boardingChannel
  rw [← Matrix.mul_one (∑ r : Fin d, boardingKraus g r * ρ * (boardingKraus g r)ᴴ),
    Finset.sum_mul, Matrix.trace_sum]
  have hterm : ∀ r : Fin d,
      Matrix.trace (boardingKraus g r * ρ * (boardingKraus g r)ᴴ * 1) =
        Matrix.trace (ρ * ((boardingKraus g r)ᴴ * boardingKraus g r)) := by
    intro r
    rw [Matrix.mul_one, Matrix.mul_assoc, Matrix.trace_mul_comm (boardingKraus g r),
      ← Matrix.mul_assoc, Matrix.mul_assoc]
  simp_rw [hterm, ← Matrix.trace_sum, ← Matrix.mul_sum, boardingKraus_complete hd g, Matrix.mul_one]

/-- Deterministic subspace locking: `P_d ℬ_d^g(ρ) P_d = ℬ_d^g(ρ)` and `tr(P_d ℬ_d^g(ρ)) = tr(ρ)`. -/
theorem boardingChannel_locked {d : ℕ} [NeZero (2 * d)] (hd : 0 < d) (g : CosetGauge d)
    (ρ : Matrix (ZMod (2 * d)) (ZMod (2 * d)) ℂ) :
    projOdd d * boardingChannel g ρ * projOdd d = boardingChannel g ρ ∧
    Matrix.trace (projOdd d * boardingChannel g ρ) = Matrix.trace ρ := by
  have hPK : ∀ r : Fin d, projOdd d * boardingKraus g r = boardingKraus g r := by
    intro r
    rw [boardingKraus, ← Matrix.mul_assoc, projOdd, divisibilityProj_idempotent]
  have hKP : ∀ r : Fin d, (boardingKraus g r)ᴴ * projOdd d = (boardingKraus g r)ᴴ := by
    intro r
    calc
      (boardingKraus g r)ᴴ * projOdd d = (boardingKraus g r)ᴴ * (projOdd d)ᴴ := by
        rw [projOdd, divisibilityProj_conjTranspose]
      _ = (projOdd d * boardingKraus g r)ᴴ := (Matrix.conjTranspose_mul _ _).symm
      _ = (boardingKraus g r)ᴴ := by rw [hPK r]
  have hleft : projOdd d * boardingChannel g ρ = boardingChannel g ρ := by
    unfold boardingChannel
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [← Matrix.mul_assoc, hPK r]
  constructor
  · rw [hleft]
    unfold boardingChannel
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Matrix.mul_assoc, hKP r]
  · rw [hleft, boardingChannel_trace hd g ρ]

private lemma boardingKraus_mul_projOdd_eq_zero {d : ℕ} [NeZero (2 * d)] (hd : 0 < d)
    (g : CosetGauge d) {r : Fin d} (hr : r ≠ ⟨0, hd⟩) :
    boardingKraus g r * projOdd d = 0 := by
  ext j k
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · simp only [boardingKraus_apply, projOdd, divisibilityProj_apply, true_and, Matrix.zero_apply]
    by_cases h1 : d ∣ j.val ∧ k = j + g.rep r
    · rcases h1 with ⟨hj, rfl⟩
      have hnot : ¬ d ∣ (j + g.rep r).val := by
        intro hdvd
        have hmod_add : (j + g.rep r).val % d = (j.val % d + (g.rep r).val % d) % d := by
          rw [ZMod.val_add, Nat.mod_mod_of_dvd _ (dvd_mul_left d 2), Nat.add_mod]
        have h0_j : j.val % d = 0 := Nat.dvd_iff_mod_eq_zero.mp hj
        have h0_sum : (j + g.rep r).val % d = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
        have hr_mod : (g.rep r).val % d = r.val := g.mod_eq r
        rw [h0_j, hr_mod, zero_add, Nat.mod_eq_of_lt r.isLt] at hmod_add
        have hr0 : r.val = 0 := by omega
        exact hr (Fin.ext hr0)
      simp [hnot]
    · simp [h1]
  · intro t _ ht
    simp [projOdd, divisibilityProj_apply, ht]
  · simp

/-- Fixed-point preservation: states already locked to `ran(P_d)` are undisturbed. -/
theorem boardingChannel_fixed {d : ℕ} [NeZero (2 * d)] (hd : 0 < d) (g : CosetGauge d)
    (ρ : Matrix (ZMod (2 * d)) (ZMod (2 * d)) ℂ) :
    boardingChannel g (projOdd d * ρ * projOdd d) = projOdd d * ρ * projOdd d := by
  have h0 : boardingKraus g ⟨0, hd⟩ = projOdd d := by
    rw [boardingKraus, g.zero_eq hd, neg_zero, dualCircleShiftMatrix_zero, Matrix.mul_one]
  unfold boardingChannel
  rw [Finset.sum_eq_single ⟨0, hd⟩]
  · rw [h0, projOdd, divisibilityProj_conjTranspose]
    calc
      divisibilityProj (2 * d) d * (divisibilityProj (2 * d) d * ρ * divisibilityProj (2 * d) d) *
          divisibilityProj (2 * d) d
        = (divisibilityProj (2 * d) d * divisibilityProj (2 * d) d) * ρ *
            (divisibilityProj (2 * d) d * divisibilityProj (2 * d) d) := by
          simp only [Matrix.mul_assoc]
      _ = divisibilityProj (2 * d) d * ρ * divisibilityProj (2 * d) d := by
          rw [divisibilityProj_idempotent]
  · intro r _ hr
    calc
      boardingKraus g r * (projOdd d * ρ * projOdd d) * (boardingKraus g r)ᴴ
        = (boardingKraus g r * projOdd d) * ρ * projOdd d * (boardingKraus g r)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by
          rw [boardingKraus_mul_projOdd_eq_zero hd g hr, Matrix.zero_mul, Matrix.zero_mul,
            Matrix.zero_mul]
  · simp

/-- Exact idempotence of the boarding channel: `ℬ_d^g ∘ ℬ_d^g = ℬ_d^g`. -/
theorem boardingChannel_idempotent {d : ℕ} [NeZero (2 * d)] (hd : 0 < d) (g : CosetGauge d)
    (ρ : Matrix (ZMod (2 * d)) (ZMod (2 * d)) ℂ) :
    boardingChannel g (boardingChannel g ρ) = boardingChannel g ρ := by
  conv_lhs => rw [← (boardingChannel_locked hd g ρ).1]
  rw [boardingChannel_fixed hd g, (boardingChannel_locked hd g ρ).1]

/-- Exact covariance of every boarding channel with the half-turn `T_{1/2} = S_d`. -/
theorem boardingChannel_halfTurn_covariant {d : ℕ} [NeZero (2 * d)] (g : CosetGauge d)
    (ρ : Matrix (ZMod (2 * d)) (ZMod (2 * d)) ℂ) :
    boardingChannel g (halfTurn d * ρ * (halfTurn d)ᴴ) =
      halfTurn d * boardingChannel g ρ * (halfTurn d)ᴴ := by
  have hP_comm : projOdd d * halfTurn d = halfTurn d * projOdd d := by
    ext j k
    rw [Matrix.mul_apply, Finset.sum_eq_single j, Matrix.mul_apply, Finset.sum_eq_single k]
    · simp only [projOdd, divisibilityProj_apply, halfTurn, dualCircleShiftMatrix_apply, true_and]
      by_cases hkj : k = j - (d : ZMod (2 * d))
      · subst hkj
        have hiff : d ∣ j.val ↔ d ∣ (j - (d : ZMod (2 * d))).val := by
          have hsub : j - (d : ZMod (2 * d)) = ((j.val + d : ℕ) : ZMod (2 * d)) := by
            have h2d : ((2 * d : ℕ) : ZMod (2 * d)) = 0 := ZMod.natCast_self (2 * d)
            rw [Nat.cast_add, ZMod.natCast_zmod_val]
            have h2d' : (d : ZMod (2 * d)) + (d : ZMod (2 * d)) = 0 := by
              simpa [two_mul, Nat.cast_add] using h2d
            linear_combination -h2d'
          have h1 : (j - (d : ZMod (2 * d))).val % d = (j.val + d) % d := by
            rw [hsub, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_mul_left d 2)]
          rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, h1, Nat.add_mod_right]
        by_cases h : d ∣ j.val
        · simp [h, hiff.mp h]
        · simp [h, mt hiff.mpr h]
      · simp [hkj]
    · intro t _ ht
      simp [projOdd, divisibilityProj_apply, ht]
    · simp
    · intro t _ ht
      simp [projOdd, divisibilityProj_apply, Ne.symm ht]
    · simp
  have hK_comm : ∀ r : Fin d, boardingKraus g r * halfTurn d = halfTurn d * boardingKraus g r := by
    intro r
    rw [boardingKraus, Matrix.mul_assoc, halfTurn, dualCircleShiftMatrix_mul, add_comm,
      ← dualCircleShiftMatrix_mul, ← Matrix.mul_assoc, ← halfTurn, hP_comm, Matrix.mul_assoc]
  unfold boardingChannel
  rw [Matrix.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hKd : (halfTurn d)ᴴ * (boardingKraus g r)ᴴ = (boardingKraus g r)ᴴ * (halfTurn d)ᴴ := by
    rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, hK_comm r]
  calc
    boardingKraus g r * (halfTurn d * ρ * (halfTurn d)ᴴ) * (boardingKraus g r)ᴴ
      = (boardingKraus g r * halfTurn d) * ρ * ((halfTurn d)ᴴ * (boardingKraus g r)ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = (halfTurn d * boardingKraus g r) * ρ * ((boardingKraus g r)ᴴ * (halfTurn d)ᴴ) := by
        rw [hK_comm r, hKd]
    _ = halfTurn d * (boardingKraus g r * ρ * (boardingKraus g r)ᴴ) * (halfTurn d)ᴴ := by
        simp only [Matrix.mul_assoc]

/-- Non-unitality witness: `ℬ_d^g(I) = d P_d`. Since `d ≥ 3` and `P_d` has rank `2`,
`ℬ_d^g(I) ≠ I`, establishing the irreversibility of deterministic subspace locking. -/
theorem boardingChannel_on_one {d : ℕ} [NeZero (2 * d)] (g : CosetGauge d) :
    boardingChannel g 1 = (d : ℂ) • projOdd d := by
  have hterm : ∀ r : Fin d, boardingKraus g r * 1 * (boardingKraus g r)ᴴ = projOdd d := by
    intro r
    rw [Matrix.mul_one]
    ext j k
    rw [Matrix.mul_apply, Finset.sum_eq_single (j + g.rep r)]
    · simp only [boardingKraus_apply, conjTranspose_apply, projOdd, divisibilityProj_apply]
      by_cases hj : d ∣ j.val <;> by_cases hjk : j = k
      · subst hjk; simp [hj]
      · have hne : j + g.rep r ≠ k + g.rep r := fun h => hjk (add_right_cancel h)
        simp [hj, hjk, hne]
      · subst hjk; simp [hj]
      · simp [hj, hjk]
    · intro t _ ht
      simp [boardingKraus_apply, ht]
    · simp
  unfold boardingChannel
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]

/-- Parity preservation of the even-shift gauge: `K_r P_2 = P_2 K_r`, hence
`tr(P_2 ℬ_d^{par}(ρ)) = tr(P_2 ρ)`. -/
theorem parityGauge_preserves_parity {d : ℕ} [NeZero (2 * d)] (hodd : Odd d) (hd : 0 < d)
    (ρ : Matrix (ZMod (2 * d)) (ZMod (2 * d)) ℂ) :
    Matrix.trace (projParity d * boardingChannel (parityGauge hodd) ρ) =
      Matrix.trace (projParity d * ρ) := by
  have hK_comm : ∀ r : Fin d,
      projParity d * boardingKraus (parityGauge hodd) r =
        boardingKraus (parityGauge hodd) r * projParity d := by
    intro r
    have heven := parityGauge_even hodd r
    ext j k
    rw [Matrix.mul_apply, Finset.sum_eq_single j, Matrix.mul_apply, Finset.sum_eq_single k]
    · simp only [projParity, divisibilityProj_apply, boardingKraus_apply, true_and]
      by_cases h : d ∣ j.val ∧ k = j + (parityGauge hodd).rep r
      · rcases h with ⟨hjd, rfl⟩
        have hpar : 2 ∣ j.val ↔ 2 ∣ (j + (parityGauge hodd).rep r).val := by
          have hadd : (j + (parityGauge hodd).rep r).val % 2 =
              (j.val + ((parityGauge hodd).rep r).val) % 2 := by
            rw [ZMod.val_add, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 d)]
          rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hadd]
          omega
        by_cases hj2 : 2 ∣ j.val
        · simp [hjd, hj2, hpar.mp hj2]
        · simp [hjd, hj2, mt hpar.mpr hj2]
      · simp [h]
    · intro t _ ht
      simp [projParity, divisibilityProj_apply, ht]
    · simp
    · intro t _ ht
      simp [projParity, divisibilityProj_apply, Ne.symm ht]
    · simp
  unfold boardingChannel
  rw [Matrix.mul_sum, Matrix.trace_sum]
  have hterm : ∀ r : Fin d,
      Matrix.trace (projParity d * (boardingKraus (parityGauge hodd) r * ρ *
        (boardingKraus (parityGauge hodd) r)ᴴ)) =
      Matrix.trace (projParity d * ρ *
        ((boardingKraus (parityGauge hodd) r)ᴴ * boardingKraus (parityGauge hodd) r)) := by
    intro r
    calc
      Matrix.trace (projParity d * (boardingKraus (parityGauge hodd) r * ρ *
          (boardingKraus (parityGauge hodd) r)ᴴ))
        = Matrix.trace ((projParity d * boardingKraus (parityGauge hodd) r) *
            (ρ * (boardingKraus (parityGauge hodd) r)ᴴ)) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((boardingKraus (parityGauge hodd) r * projParity d) *
            (ρ * (boardingKraus (parityGauge hodd) r)ᴴ)) := by
          rw [hK_comm r]
      _ = Matrix.trace (boardingKraus (parityGauge hodd) r *
            (projParity d * ρ * (boardingKraus (parityGauge hodd) r)ᴴ)) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace (projParity d * ρ * (boardingKraus (parityGauge hodd) r)ᴴ *
            boardingKraus (parityGauge hodd) r) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (projParity d * ρ *
            ((boardingKraus (parityGauge hodd) r)ᴴ * boardingKraus (parityGauge hodd) r)) := by
          simp only [Matrix.mul_assoc]
  simp_rw [hterm, ← Matrix.trace_sum, ← Matrix.mul_sum,
    boardingKraus_complete hd (parityGauge hodd), Matrix.mul_one]

/-- Physical signed-time polarity preservation of the positive-cosine gauge:
`Π_+ K_r = K_r Π_+`, hence `tr(Π_+ ℬ_d^Ω(ρ)) = tr(Π_+ ρ)`. In particular, a craft starting
in the positive-time sector stays strictly in the positive-time pole `|0⟩⟨0|` (`Ω = +1`). -/
theorem polarityGauge_preserves_posTime {d : ℕ} [NeZero (2 * d)] (hodd : Odd d) (hd : 0 < d)
    (ρ : Matrix (ZMod (2 * d)) (ZMod (2 * d)) ℂ) :
    Matrix.trace (posTimeProj d * boardingChannel (polarityGauge hodd) ρ) =
      Matrix.trace (posTimeProj d * ρ) := by
  have hK_comm : ∀ r : Fin d,
      posTimeProj d * boardingKraus (polarityGauge hodd) r =
        boardingKraus (polarityGauge hodd) r * posTimeProj d := by
    intro r
    have hpos_r := polarityGauge_posTime hodd r
    ext j k
    rw [Matrix.mul_apply, Finset.sum_eq_single j, Matrix.mul_apply, Finset.sum_eq_single k]
    · simp only [posTimeProj, Matrix.of_apply, boardingKraus_apply, true_and]
      by_cases h : d ∣ j.val ∧ k = j + (polarityGauge hodd).rep r
      · rcases h with ⟨hjd, rfl⟩
        have hpoles := (locked_basis_poles hd j).1.mp hjd
        have hiff : isPosTime d j ↔ isPosTime d (j + (polarityGauge hodd).rep r) := by
          rcases hpoles with rfl | rfl
          · rw [zero_add]
            have h0 : isPosTime d (0 : ZMod (2 * d)) := Or.inl (by simp [hd])
            exact ⟨fun _ => hpos_r, fun _ => h0⟩
          · have hnot_d : ¬ isPosTime d (d : ZMod (2 * d)) := by
              unfold isPosTime
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : d < 2 * d)]
              omega
            have hnot_shift : ¬ isPosTime d ((d : ZMod (2 * d)) + (polarityGauge hodd).rep r) := by
              rw [isPosTime_iff_cos_pos hodd hd] at hpos_r ⊢
              have hlt_rep : ((polarityGauge hodd).rep r).val < 2 * d :=
                ((polarityGauge hodd).rep r).val_lt
              have hval : ((d : ZMod (2 * d)) + (polarityGauge hodd).rep r).val =
                  if ((polarityGauge hodd).rep r).val < d
                  then d + ((polarityGauge hodd).rep r).val
                  else ((polarityGauge hodd).rep r).val - d := by
                rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : d < 2 * d)]
                split_ifs with hs
                · exact Nat.mod_eq_of_lt (by omega)
                · have hsub : d + ((polarityGauge hodd).rep r).val =
                      (((polarityGauge hodd).rep r).val - d) + 2 * d := by omega
                  rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
              rw [hval]
              split_ifs with hs
              · push_cast
                have harg : 2 * π * ((d : ℝ) + (((polarityGauge hodd).rep r).val : ℝ)) /
                    (2 * (d : ℝ)) =
                    2 * π * (((polarityGauge hodd).rep r).val : ℝ) / (2 * (d : ℝ)) + π := by
                  field_simp [hdR]; ring
                rw [harg, Real.cos_add_pi]
                linarith
              · have hge : d ≤ ((polarityGauge hodd).rep r).val := by omega
                push_cast [hge]
                have harg : 2 * π * ((((polarityGauge hodd).rep r).val : ℝ) - (d : ℝ)) /
                    (2 * (d : ℝ)) =
                    2 * π * (((polarityGauge hodd).rep r).val : ℝ) / (2 * (d : ℝ)) - π := by
                  field_simp [hdR]
                rw [harg, Real.cos_sub_pi]
                linarith
            exact ⟨fun h => (hnot_d h).elim, fun h => (hnot_shift h).elim⟩
        by_cases hj : isPosTime d j
        · simp [hjd, hj, hiff.mp hj]
        · simp [hjd, hj, mt hiff.mpr hj]
      · simp [h]
    · intro t _ ht
      simp [posTimeProj, ht]
    · simp
    · intro t _ ht
      simp [posTimeProj, Ne.symm ht]
    · simp
  unfold boardingChannel
  rw [Matrix.mul_sum, Matrix.trace_sum]
  have hterm : ∀ r : Fin d,
      Matrix.trace (posTimeProj d * (boardingKraus (polarityGauge hodd) r * ρ *
        (boardingKraus (polarityGauge hodd) r)ᴴ)) =
      Matrix.trace (posTimeProj d * ρ *
        ((boardingKraus (polarityGauge hodd) r)ᴴ * boardingKraus (polarityGauge hodd) r)) := by
    intro r
    calc
      Matrix.trace (posTimeProj d * (boardingKraus (polarityGauge hodd) r * ρ *
          (boardingKraus (polarityGauge hodd) r)ᴴ))
        = Matrix.trace ((posTimeProj d * boardingKraus (polarityGauge hodd) r) *
            (ρ * (boardingKraus (polarityGauge hodd) r)ᴴ)) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((boardingKraus (polarityGauge hodd) r * posTimeProj d) *
            (ρ * (boardingKraus (polarityGauge hodd) r)ᴴ)) := by
          rw [hK_comm r]
      _ = Matrix.trace (boardingKraus (polarityGauge hodd) r *
            (posTimeProj d * ρ * (boardingKraus (polarityGauge hodd) r)ᴴ)) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace (posTimeProj d * ρ * (boardingKraus (polarityGauge hodd) r)ᴴ *
            boardingKraus (polarityGauge hodd) r) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (posTimeProj d * ρ *
            ((boardingKraus (polarityGauge hodd) r)ᴴ * boardingKraus (polarityGauge hodd) r)) := by
          simp only [Matrix.mul_assoc]
  simp_rw [hterm, ← Matrix.trace_sum, ← Matrix.mul_sum,
    boardingKraus_complete hd (polarityGauge hodd), Matrix.mul_one]

/-! ### Alighting twirl channel `𝒜_d^g` -/

/-- Unital CPTP alighting twirl channel:
`𝒜_d^g(ρ) = (1 / d) ∑_r S_{g.rep r} ρ S_{g.rep r}†`. -/
def alightingChannel {d : ℕ} [NeZero (2 * d)] (g : CosetGauge d)
    (ρ : Matrix (ZMod (2 * d)) (ZMod (2 * d)) ℂ) :
    Matrix (ZMod (2 * d)) (ZMod (2 * d)) ℂ :=
  ((d : ℂ)⁻¹) • ∑ r : Fin d,
    dualCircleShiftMatrix (g.rep r) * ρ * (dualCircleShiftMatrix (g.rep r))ᴴ

private lemma shiftMatrix_conjTranspose {N : ℕ} [NeZero N] (s : ZMod N) :
    (dualCircleShiftMatrix s)ᴴ = dualCircleShiftMatrix (-s) := by
  ext j k
  simp only [conjTranspose_apply, dualCircleShiftMatrix_apply, sub_neg_eq_add]
  have hiff : j = k - s ↔ k = j + s := by
    constructor <;> intro h <;> linear_combination -h
  by_cases h : j = k - s
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h), star_one]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h), star_zero]

/-- `𝒜_d^g` is unital (`𝒜_d^g(I) = I`), trace-preserving, and maps `P_d` to `(1 / d) I`. -/
theorem alightingChannel_properties {d : ℕ} [NeZero (2 * d)] (hd : 0 < d) (g : CosetGauge d)
    (ρ : Matrix (ZMod (2 * d)) (ZMod (2 * d)) ℂ) :
    alightingChannel g 1 = 1 ∧
    Matrix.trace (alightingChannel g ρ) = Matrix.trace ρ ∧
    alightingChannel g (projOdd d) =
      ((d : ℂ)⁻¹) • (1 : Matrix (ZMod (2 * d)) (ZMod (2 * d)) ℂ) := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  refine ⟨?_, ?_, ?_⟩
  · unfold alightingChannel
    have hunit : ∀ r : Fin d,
        dualCircleShiftMatrix (g.rep r) * 1 * (dualCircleShiftMatrix (g.rep r))ᴴ = 1 := by
      intro r
      rw [Matrix.mul_one, shiftMatrix_conjTranspose, dualCircleShiftMatrix_mul, add_neg_cancel,
        dualCircleShiftMatrix_zero]
    simp_rw [hunit]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, inv_mul_cancel₀ hdC, one_smul]
  · unfold alightingChannel
    rw [Matrix.trace_smul, Matrix.trace_sum]
    have htr : ∀ r : Fin d,
        Matrix.trace (dualCircleShiftMatrix (g.rep r) * ρ *
          (dualCircleShiftMatrix (g.rep r))ᴴ) = Matrix.trace ρ := by
      intro r
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
        shiftMatrix_conjTranspose, dualCircleShiftMatrix_mul, neg_add_cancel,
        dualCircleShiftMatrix_zero, Matrix.mul_one]
    simp_rw [htr]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hdC, one_mul]
  · unfold alightingChannel
    congr 1
    have hconj : ∀ r : Fin d,
        dualCircleShiftMatrix (g.rep r) * projOdd d * (dualCircleShiftMatrix (g.rep r))ᴴ =
          (boardingKraus g r)ᴴ * boardingKraus g r := by
      intro r
      rw [boardingKraus, Matrix.conjTranspose_mul, projOdd, divisibilityProj_conjTranspose,
        shiftMatrix_conjTranspose, shiftMatrix_conjTranspose, neg_neg]
      calc
        dualCircleShiftMatrix (g.rep r) * divisibilityProj (2 * d) d *
            dualCircleShiftMatrix (-g.rep r)
          = dualCircleShiftMatrix (g.rep r) *
              (divisibilityProj (2 * d) d * divisibilityProj (2 * d) d) *
              dualCircleShiftMatrix (-g.rep r) := by
            rw [divisibilityProj_idempotent]
        _ = dualCircleShiftMatrix (g.rep r) * divisibilityProj (2 * d) d *
              (divisibilityProj (2 * d) d * dualCircleShiftMatrix (-g.rep r)) := by
            simp only [Matrix.mul_assoc]
    simp_rw [hconj]
    exact boardingKraus_complete hd g

/-- Exact recovery on the locked subspace for every gauge `g`: alighting from a locked
state `P_d ρ P_d` and re-boarding via `ℬ_d^g` restores `P_d ρ P_d` with zero error. -/
theorem boarding_after_alighting_locked {d : ℕ} [NeZero (2 * d)] (hd : 0 < d) (g : CosetGauge d)
    (ρ : Matrix (ZMod (2 * d)) (ZMod (2 * d)) ℂ) :
    boardingChannel g (alightingChannel g (projOdd d * ρ * projOdd d)) =
      projOdd d * ρ * projOdd d := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hKK : ∀ r r' : Fin d,
      boardingKraus g r' * dualCircleShiftMatrix (g.rep r) * projOdd d =
        if r' = r then projOdd d else 0 := by
    intro r r'
    ext j k
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp only [projOdd, divisibilityProj_apply, true_and]
      have hmul : (boardingKraus g r' * dualCircleShiftMatrix (g.rep r)) j k =
          if d ∣ j.val ∧ k = j + g.rep r' - g.rep r then 1 else 0 := by
        rw [boardingKraus, Matrix.mul_assoc, dualCircleShiftMatrix_mul, Matrix.mul_apply,
          Finset.sum_eq_single j]
        · simp only [projOdd, divisibilityProj_apply, true_and, dualCircleShiftMatrix_apply]
          have hidx : j - (-g.rep r' + g.rep r) = j + g.rep r' - g.rep r := by ring
          rw [hidx]
          by_cases h1 : d ∣ j.val <;> by_cases h2 : k = j + g.rep r' - g.rep r <;> simp [h1, h2]
        · intro t _ ht
          simp [projOdd, divisibilityProj_apply, Ne.symm ht]
        · simp
      rw [hmul]
      by_cases hrr : r' = r
      · subst hrr
        rw [ite_eq_left rfl, add_sub_cancel_right]
        by_cases hjk : j = k
        · subst hjk
          by_cases hjd : d ∣ j.val <;> simp [divisibilityProj_apply, hjd]
        · by_cases hjd : d ∣ j.val <;> simp [divisibilityProj_apply, hjk, Ne.symm hjk, hjd]
      · simp only [ite_eq_right hrr, Matrix.zero_apply]
        by_cases h1 : d ∣ j.val ∧ k = j + g.rep r' - g.rep r
        · rcases h1 with ⟨hjd, rfl⟩
          have hnot : ¬ d ∣ (j + g.rep r' - g.rep r).val := by
            intro hkd
            have hmod1 := (dvd_sub_rep_iff g r (j + g.rep r')).mp hkd
            have hmod_jr : (j + g.rep r').val % d = r'.val := by
              rw [ZMod.val_add, Nat.mod_mod_of_dvd _ (dvd_mul_left d 2), Nat.add_mod,
                Nat.dvd_iff_mod_eq_zero.mp hjd, zero_add, g.mod_eq r', Nat.mod_eq_of_lt r'.isLt]
            have hrr_val : r'.val = r.val := by omega
            exact hrr (Fin.ext hrr_val)
          simp [hnot]
        · simp [h1]
    · intro t _ ht
      simp [projOdd, divisibilityProj_apply, ht]
    · simp
  unfold boardingChannel alightingChannel
  have hpush : ∀ r' : Fin d,
      boardingKraus g r' *
        (((d : ℂ)⁻¹) • ∑ r : Fin d,
          dualCircleShiftMatrix (g.rep r) * (projOdd d * ρ * projOdd d) *
            (dualCircleShiftMatrix (g.rep r))ᴴ) *
        (boardingKraus g r')ᴴ =
      ((d : ℂ)⁻¹) • (projOdd d * ρ * projOdd d) := by
    intro r'
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Finset.sum_mul]
    congr 1
    rw [Finset.sum_eq_single r']
    · have hleft := hKK r' r'
      rw [ite_eq_left rfl] at hleft
      have hright : projOdd d * (dualCircleShiftMatrix (g.rep r'))ᴴ * (boardingKraus g r')ᴴ =
          projOdd d := by
        have h := congrArg Matrix.conjTranspose hleft
        simpa [Matrix.conjTranspose_mul, projOdd, divisibilityProj_conjTranspose,
          Matrix.mul_assoc] using h
      calc
        boardingKraus g r' *
            (dualCircleShiftMatrix (g.rep r') * (projOdd d * ρ * projOdd d) *
              (dualCircleShiftMatrix (g.rep r'))ᴴ) * (boardingKraus g r')ᴴ
          = (boardingKraus g r' * dualCircleShiftMatrix (g.rep r') * projOdd d) * ρ *
              (projOdd d * (dualCircleShiftMatrix (g.rep r'))ᴴ * (boardingKraus g r')ᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = projOdd d * ρ * projOdd d := by rw [hleft, hright]
    · intro r _ hr
      have hleft := hKK r r'
      rw [ite_eq_right (Ne.symm hr)] at hleft
      calc
        boardingKraus g r' *
            (dualCircleShiftMatrix (g.rep r) * (projOdd d * ρ * projOdd d) *
              (dualCircleShiftMatrix (g.rep r))ᴴ) * (boardingKraus g r')ᴴ
          = (boardingKraus g r' * dualCircleShiftMatrix (g.rep r) * projOdd d) * ρ *
              (projOdd d * (dualCircleShiftMatrix (g.rep r))ᴴ * (boardingKraus g r')ᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hleft, Matrix.zero_mul, Matrix.zero_mul]
    · simp
  simp_rw [hpush]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, mul_inv_cancel₀ hdC, one_smul]

/-! ### Continuous-time GKSL (Lindblad) locking dynamics -/

/-- GKSL Lindblad locking generator with jump operators `L_r = √γ K_r` (`r ≠ 0`):
`ℒ_d^g(γ, ρ) = γ (ℬ_d^g(ρ) - P_d ρ P_d) - (γ / 2) ((I - P_d) ρ + ρ (I - P_d))`. -/
def lindbladLock {d : ℕ} [NeZero (2 * d)] (g : CosetGauge d) (γ : ℝ)
    (ρ : Matrix (ZMod (2 * d)) (ZMod (2 * d)) ℂ) :
    Matrix (ZMod (2 * d)) (ZMod (2 * d)) ℂ :=
  (γ : ℂ) • (boardingChannel g ρ - projOdd d * ρ * projOdd d) -
    ((γ / 2 : ℝ) : ℂ) • ((1 - projOdd d) * ρ + ρ * (1 - projOdd d))

/-- Exact GKSL form: `∑_{r ≠ 0} K_r† K_r = I - P_d` and `ℒ_d^g` equals the standard Lindblad
dissipator `γ ∑_{r ≠ 0} (K_r ρ K_r† - (1/2) {K_r† K_r, ρ})`. -/
theorem lindbladLock_eq_gksl {d : ℕ} [NeZero (2 * d)] (hd : 0 < d) (g : CosetGauge d) (γ : ℝ)
    (ρ : Matrix (ZMod (2 * d)) (ZMod (2 * d)) ℂ) :
    (∑ r ∈ Finset.univ.erase ⟨0, hd⟩, (boardingKraus g r)ᴴ * boardingKraus g r) =
      1 - projOdd d ∧
    lindbladLock g γ ρ =
      (γ : ℂ) • (∑ r ∈ Finset.univ.erase ⟨0, hd⟩,
        boardingKraus g r * ρ * (boardingKraus g r)ᴴ) -
        ((γ / 2 : ℝ) : ℂ) •
          ((∑ r ∈ Finset.univ.erase ⟨0, hd⟩, (boardingKraus g r)ᴴ * boardingKraus g r) * ρ +
            ρ * (∑ r ∈ Finset.univ.erase ⟨0, hd⟩, (boardingKraus g r)ᴴ * boardingKraus g r)) := by
  have h0 : boardingKraus g ⟨0, hd⟩ = projOdd d := by
    rw [boardingKraus, g.zero_eq hd, neg_zero, dualCircleShiftMatrix_zero, Matrix.mul_one]
  have h0_sq : (boardingKraus g ⟨0, hd⟩)ᴴ * boardingKraus g ⟨0, hd⟩ = projOdd d := by
    rw [h0, projOdd, divisibilityProj_conjTranspose, divisibilityProj_idempotent]
  have hsum_K :
      (∑ r ∈ Finset.univ.erase ⟨0, hd⟩, (boardingKraus g r)ᴴ * boardingKraus g r) =
        1 - projOdd d := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun r : Fin d => (boardingKraus g r)ᴴ * boardingKraus g r) (Finset.mem_univ ⟨0, hd⟩)
    rw [boardingKraus_complete hd g, h0_sq] at hsplit
    exact eq_sub_of_add_eq' hsplit
  have hsum_B :
      (∑ r ∈ Finset.univ.erase ⟨0, hd⟩, boardingKraus g r * ρ * (boardingKraus g r)ᴴ) =
        boardingChannel g ρ - projOdd d * ρ * projOdd d := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun r : Fin d => boardingKraus g r * ρ * (boardingKraus g r)ᴴ) (Finset.mem_univ ⟨0, hd⟩)
    rw [h0, projOdd, divisibilityProj_conjTranspose] at hsplit
    exact eq_sub_of_add_eq' hsplit
  refine ⟨hsum_K, ?_⟩
  unfold lindbladLock
  rw [hsum_K, hsum_B]

/-- Exact closed-form Lindblad locking trajectory `ρ(t)`. -/
def lockingTrajectory {d : ℕ} [NeZero (2 * d)] (g : CosetGauge d) (γ : ℝ)
    (ρ₀ : Matrix (ZMod (2 * d)) (ZMod (2 * d)) ℂ) (t : ℝ) :
    Matrix (ZMod (2 * d)) (ZMod (2 * d)) ℂ :=
  (Real.exp (-γ * t) : ℂ) • ((1 - projOdd d) * ρ₀ * (1 - projOdd d)) +
    (Real.exp (-(γ / 2) * t) : ℂ) •
      (projOdd d * ρ₀ * (1 - projOdd d) + (1 - projOdd d) * ρ₀ * projOdd d) +
    projOdd d * ρ₀ * projOdd d +
    ((1 - Real.exp (-γ * t) : ℝ) : ℂ) • (boardingChannel g ρ₀ - projOdd d * ρ₀ * projOdd d)

/-- Exact closed-form solution theorem: `ρ(0) = ρ₀`, `d/dt ρ(t) = ℒ_d^g(γ, ρ(t))` entrywise
for every `t ∈ ℝ`, and the unlocked population decays exponentially as
`tr((I - P_d) ρ(t)) = e^{-γ t} tr((I - P_d) ρ₀)`. -/
theorem lockingTrajectory_solves_lindblad {d : ℕ} [NeZero (2 * d)] (hd : 0 < d) (g : CosetGauge d)
    (γ : ℝ) (ρ₀ : Matrix (ZMod (2 * d)) (ZMod (2 * d)) ℂ) :
    lockingTrajectory g γ ρ₀ 0 = ρ₀ ∧
    (∀ t : ℝ, ∀ j k : ZMod (2 * d),
      HasDerivAt (fun s : ℝ => lockingTrajectory g γ ρ₀ s j k)
        (lindbladLock g γ (lockingTrajectory g γ ρ₀ t) j k) t) ∧
    (∀ t : ℝ,
      Matrix.trace ((1 - projOdd d) * lockingTrajectory g γ ρ₀ t) =
        (Real.exp (-γ * t) : ℂ) * Matrix.trace ((1 - projOdd d) * ρ₀)) := by
  have hPP : projOdd d * projOdd d = projOdd d := divisibilityProj_idempotent d
  have hPQ : projOdd d * (1 - projOdd d) = 0 := by simp [Matrix.mul_sub, hPP]
  have hQP : (1 - projOdd d) * projOdd d = 0 := by simp [Matrix.sub_mul, hPP]
  have hQQ : (1 - projOdd d) * (1 - projOdd d) = 1 - projOdd d := by
    simp [Matrix.mul_sub, Matrix.sub_mul, hPP]
  have hBP : projOdd d * boardingChannel g ρ₀ = boardingChannel g ρ₀ := by
    have h := (boardingChannel_locked hd g ρ₀).1
    calc
      projOdd d * boardingChannel g ρ₀
        = projOdd d * (projOdd d * boardingChannel g ρ₀ * projOdd d) := by rw [h]
      _ = (projOdd d * projOdd d) * boardingChannel g ρ₀ * projOdd d := by
        simp only [Matrix.mul_assoc]
      _ = projOdd d * boardingChannel g ρ₀ * projOdd d := by rw [hPP]
      _ = boardingChannel g ρ₀ := h
  have hPB : boardingChannel g ρ₀ * projOdd d = boardingChannel g ρ₀ := by
    have h := (boardingChannel_locked hd g ρ₀).1
    calc
      boardingChannel g ρ₀ * projOdd d
        = (projOdd d * boardingChannel g ρ₀ * projOdd d) * projOdd d := by rw [h]
      _ = projOdd d * boardingChannel g ρ₀ * (projOdd d * projOdd d) := by
        simp only [Matrix.mul_assoc]
      _ = projOdd d * boardingChannel g ρ₀ * projOdd d := by rw [hPP]
      _ = boardingChannel g ρ₀ := h
  have hQB : (1 - projOdd d) * boardingChannel g ρ₀ = 0 := by simp [Matrix.sub_mul, hBP]
  have hBQ : boardingChannel g ρ₀ * (1 - projOdd d) = 0 := by simp [Matrix.mul_sub, hPB]
  have hB_add : ∀ A B : Matrix (ZMod (2 * d)) (ZMod (2 * d)) ℂ,
      boardingChannel g (A + B) = boardingChannel g A + boardingChannel g B := by
    intro A B
    unfold boardingChannel
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mul_add, Matrix.add_mul]
  have hB_smul : ∀ (c : ℂ) (A : Matrix (ZMod (2 * d)) (ZMod (2 * d)) ℂ),
      boardingChannel g (c • A) = c • boardingChannel g A := by
    intro c A
    unfold boardingChannel
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp
  have hB_sub : ∀ A B : Matrix (ZMod (2 * d)) (ZMod (2 * d)) ℂ,
      boardingChannel g (A - B) = boardingChannel g A - boardingChannel g B := by
    intro A B
    rw [sub_eq_add_neg, sub_eq_add_neg, hB_add, ← neg_one_smul ℂ B, hB_smul, neg_one_smul]
  have hB_cross :
      boardingChannel g (projOdd d * ρ₀ * (1 - projOdd d)) = 0 ∧
      boardingChannel g ((1 - projOdd d) * ρ₀ * projOdd d) = 0 := by
    have hK_off : ∀ r : Fin d,
        boardingKraus g r * projOdd d = 0 ∨ boardingKraus g r * (1 - projOdd d) = 0 := by
      intro r
      by_cases hr : r = ⟨0, hd⟩
      · right
        subst hr
        rw [boardingKraus, g.zero_eq hd, neg_zero, dualCircleShiftMatrix_zero, Matrix.mul_one, hPQ]
      · left
        exact boardingKraus_mul_projOdd_eq_zero hd g hr
    have hPh : (projOdd d)ᴴ = projOdd d := divisibilityProj_conjTranspose (2 * d) d
    have hQh : (1 - projOdd d)ᴴ = 1 - projOdd d := by
      simp [Matrix.conjTranspose_sub, hPh]
    constructor
    · unfold boardingChannel
      refine Finset.sum_eq_zero fun r _ => ?_
      rcases hK_off r with h | h
      · calc
          boardingKraus g r * (projOdd d * ρ₀ * (1 - projOdd d)) * (boardingKraus g r)ᴴ
            = (boardingKraus g r * projOdd d) * ρ₀ * (1 - projOdd d) * (boardingKraus g r)ᴴ := by
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [h, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
      · have h' : (1 - projOdd d) * (boardingKraus g r)ᴴ = 0 := by
          have := congrArg Matrix.conjTranspose h
          simpa [Matrix.conjTranspose_mul, hQh] using this
        calc
          boardingKraus g r * (projOdd d * ρ₀ * (1 - projOdd d)) * (boardingKraus g r)ᴴ
            = boardingKraus g r * projOdd d * ρ₀ * ((1 - projOdd d) * (boardingKraus g r)ᴴ) := by
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [h', Matrix.mul_zero]
    · unfold boardingChannel
      refine Finset.sum_eq_zero fun r _ => ?_
      rcases hK_off r with h | h
      · have h' : projOdd d * (boardingKraus g r)ᴴ = 0 := by
          have := congrArg Matrix.conjTranspose h
          simpa [Matrix.conjTranspose_mul, hPh] using this
        calc
          boardingKraus g r * ((1 - projOdd d) * ρ₀ * projOdd d) * (boardingKraus g r)ᴴ
            = boardingKraus g r * (1 - projOdd d) * ρ₀ * (projOdd d * (boardingKraus g r)ᴴ) := by
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [h', Matrix.mul_zero]
      · calc
          boardingKraus g r * ((1 - projOdd d) * ρ₀ * projOdd d) * (boardingKraus g r)ᴴ
            = (boardingKraus g r * (1 - projOdd d)) * ρ₀ * projOdd d * (boardingKraus g r)ᴴ := by
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [h, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  have hdecomp :
      (1 - projOdd d) * ρ₀ * (1 - projOdd d) +
        (projOdd d * ρ₀ * (1 - projOdd d) + (1 - projOdd d) * ρ₀ * projOdd d) +
        projOdd d * ρ₀ * projOdd d = ρ₀ := by
    have h1 : (projOdd d + (1 - projOdd d)) * ρ₀ * (projOdd d + (1 - projOdd d)) = ρ₀ := by
      rw [add_sub_cancel, Matrix.one_mul, Matrix.mul_one]
    have h2 : (projOdd d + (1 - projOdd d)) * ρ₀ * (projOdd d + (1 - projOdd d)) =
        (1 - projOdd d) * ρ₀ * (1 - projOdd d) +
          (projOdd d * ρ₀ * (1 - projOdd d) + (1 - projOdd d) * ρ₀ * projOdd d) +
          projOdd d * ρ₀ * projOdd d := by
      simp only [Matrix.add_mul, Matrix.mul_add]
      abel
    rw [← h2, h1]
  have hB_QQ :
      boardingChannel g ((1 - projOdd d) * ρ₀ * (1 - projOdd d)) =
        boardingChannel g ρ₀ - projOdd d * ρ₀ * projOdd d := by
    have hB_all : boardingChannel g ρ₀ =
        boardingChannel g ((1 - projOdd d) * ρ₀ * (1 - projOdd d)) +
          (boardingChannel g (projOdd d * ρ₀ * (1 - projOdd d)) +
            boardingChannel g ((1 - projOdd d) * ρ₀ * projOdd d)) +
          boardingChannel g (projOdd d * ρ₀ * projOdd d) := by
      conv_lhs => rw [← hdecomp]
      rw [hB_add, hB_add, hB_add]
    rw [hB_cross.1, hB_cross.2, add_zero, add_zero, boardingChannel_fixed hd g ρ₀] at hB_all
    exact eq_sub_of_add_eq hB_all.symm
  have hQl : ∀ t : ℝ,
      (1 - projOdd d) * lockingTrajectory g γ ρ₀ t =
        (Real.exp (-γ * t) : ℂ) • ((1 - projOdd d) * ρ₀ * (1 - projOdd d)) +
          (Real.exp (-(γ / 2) * t) : ℂ) • ((1 - projOdd d) * ρ₀ * projOdd d) := by
    intro t
    unfold lockingTrajectory
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc,
      hQQ, hQP, hQB, Matrix.zero_mul, zero_add, add_zero, sub_self, smul_zero]
  have hQr : ∀ t : ℝ,
      lockingTrajectory g γ ρ₀ t * (1 - projOdd d) =
        (Real.exp (-γ * t) : ℂ) • ((1 - projOdd d) * ρ₀ * (1 - projOdd d)) +
          (Real.exp (-(γ / 2) * t) : ℂ) • (projOdd d * ρ₀ * (1 - projOdd d)) := by
    intro t
    unfold lockingTrajectory
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_assoc,
      hQQ, hPQ, hBQ, Matrix.mul_zero, add_zero, sub_self, smul_zero]
  have hL_eval : ∀ t : ℝ,
      lindbladLock g γ (lockingTrajectory g γ ρ₀ t) =
        (-(γ * Real.exp (-γ * t) : ℝ) : ℂ) • ((1 - projOdd d) * ρ₀ * (1 - projOdd d)) +
        (-((γ / 2) * Real.exp (-(γ / 2) * t) : ℝ) : ℂ) •
          (projOdd d * ρ₀ * (1 - projOdd d) + (1 - projOdd d) * ρ₀ * projOdd d) +
        ((γ * Real.exp (-γ * t) : ℝ) : ℂ) •
          (boardingChannel g ρ₀ - projOdd d * ρ₀ * projOdd d) := by
    intro t
    have hP_traj :
        projOdd d * lockingTrajectory g γ ρ₀ t * projOdd d =
          projOdd d * ρ₀ * projOdd d +
            ((1 - Real.exp (-γ * t) : ℝ) : ℂ) •
              (boardingChannel g ρ₀ - projOdd d * ρ₀ * projOdd d) := by
      have h1 : projOdd d * ((1 - projOdd d) * ρ₀ * (1 - projOdd d)) * projOdd d = 0 := by
        calc
          _ = (projOdd d * (1 - projOdd d)) * ρ₀ * (1 - projOdd d) * projOdd d := by
            simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hPQ, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
      have h2 : projOdd d * (projOdd d * ρ₀ * (1 - projOdd d)) * projOdd d = 0 := by
        calc
          _ = projOdd d * projOdd d * ρ₀ * ((1 - projOdd d) * projOdd d) := by
            simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hQP, Matrix.mul_zero]
      have h3 : projOdd d * ((1 - projOdd d) * ρ₀ * projOdd d) * projOdd d = 0 := by
        calc
          _ = (projOdd d * (1 - projOdd d)) * ρ₀ * projOdd d * projOdd d := by
            simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hPQ, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
      have h4 : projOdd d * (projOdd d * ρ₀ * projOdd d) * projOdd d =
          projOdd d * ρ₀ * projOdd d := by
        calc
          _ = (projOdd d * projOdd d) * ρ₀ * (projOdd d * projOdd d) := by
            simp only [Matrix.mul_assoc]
          _ = projOdd d * ρ₀ * projOdd d := by rw [hPP]
      have h5 : projOdd d * (boardingChannel g ρ₀ - projOdd d * ρ₀ * projOdd d) * projOdd d =
          boardingChannel g ρ₀ - projOdd d * ρ₀ * projOdd d := by
        rw [Matrix.mul_sub, Matrix.sub_mul, (boardingChannel_locked hd g ρ₀).1, h4]
      unfold lockingTrajectory
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        h1, h2, h3, h4, h5, smul_zero, zero_add, add_zero]
    have hB_t :
        boardingChannel g (lockingTrajectory g γ ρ₀ t) =
          (Real.exp (-γ * t) : ℂ) • (boardingChannel g ρ₀ - projOdd d * ρ₀ * projOdd d) +
            projOdd d * ρ₀ * projOdd d +
            ((1 - Real.exp (-γ * t) : ℝ) : ℂ) •
              (boardingChannel g ρ₀ - projOdd d * ρ₀ * projOdd d) := by
      unfold lockingTrajectory
      rw [hB_add, hB_add, hB_add, hB_smul, hB_smul, hB_smul, hB_add, hB_sub,
        hB_QQ, hB_cross.1, hB_cross.2, add_zero, smul_zero, add_zero,
        boardingChannel_fixed hd g ρ₀, boardingChannel_idempotent hd g ρ₀]
    have hB_traj :
        boardingChannel g (lockingTrajectory g γ ρ₀ t) -
          projOdd d * lockingTrajectory g γ ρ₀ t * projOdd d =
        (Real.exp (-γ * t) : ℂ) • (boardingChannel g ρ₀ - projOdd d * ρ₀ * projOdd d) := by
      rw [hB_t, hP_traj]
      abel
    unfold lindbladLock
    rw [hB_traj, hQl t, hQr t]
    ext j k
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  refine ⟨?_, ?_, ?_⟩
  · unfold lockingTrajectory
    simp only [mul_zero, Real.exp_zero, sub_self, Complex.ofReal_one, Complex.ofReal_zero,
      one_smul, zero_smul, add_zero]
    exact hdecomp
  · intro t j k
    rw [hL_eval t]
    have hexp1 : HasDerivAt (fun s : ℝ => (Real.exp (-γ * s) : ℂ))
        ((-(γ * Real.exp (-γ * t) : ℝ) : ℂ)) t := by
      have hlin : HasDerivAt (fun s : ℝ => -γ * s) (-γ) t := by
        simpa using (hasDerivAt_id t).const_mul (-γ)
      have hR : HasDerivAt (fun s : ℝ => Real.exp (-γ * s)) (-(γ * Real.exp (-γ * t))) t :=
        ((Real.hasDerivAt_exp (-γ * t)).comp t hlin).congr_deriv (by ring)
      exact hR.ofReal_comp
    have hexp2 : HasDerivAt (fun s : ℝ => (Real.exp (-(γ / 2) * s) : ℂ))
        ((-((γ / 2) * Real.exp (-(γ / 2) * t) : ℝ) : ℂ)) t := by
      have hlin : HasDerivAt (fun s : ℝ => -(γ / 2) * s) (-(γ / 2)) t := by
        simpa using (hasDerivAt_id t).const_mul (-(γ / 2))
      have hR : HasDerivAt (fun s : ℝ => Real.exp (-(γ / 2) * s))
          (-((γ / 2) * Real.exp (-(γ / 2) * t))) t :=
        ((Real.hasDerivAt_exp (-(γ / 2) * t)).comp t hlin).congr_deriv (by ring)
      exact hR.ofReal_comp
    have hexp3 : HasDerivAt (fun s : ℝ => ((1 - Real.exp (-γ * s) : ℝ) : ℂ))
        (((γ * Real.exp (-γ * t) : ℝ) : ℂ)) t := by
      have hlin : HasDerivAt (fun s : ℝ => -γ * s) (-γ) t := by
        simpa using (hasDerivAt_id t).const_mul (-γ)
      have hR : HasDerivAt (fun s : ℝ => 1 - Real.exp (-γ * s)) (γ * Real.exp (-γ * t)) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub ((Real.hasDerivAt_exp (-γ * t)).comp t hlin)).congr_deriv
          (by ring)
      exact hR.ofReal_comp
    have hd1 := hexp1.mul_const (((1 - projOdd d) * ρ₀ * (1 - projOdd d)) j k)
    have hd2 := hexp2.mul_const
      ((projOdd d * ρ₀ * (1 - projOdd d) + (1 - projOdd d) * ρ₀ * projOdd d) j k)
    have hd3 := hasDerivAt_const t ((projOdd d * ρ₀ * projOdd d) j k)
    have hd4 := hexp3.mul_const ((boardingChannel g ρ₀ - projOdd d * ρ₀ * projOdd d) j k)
    have hsum := ((hd1.add hd2).add hd3).add hd4
    have hfun : (fun s : ℝ => lockingTrajectory g γ ρ₀ s j k) =
        (fun s : ℝ =>
          (Real.exp (-γ * s) : ℂ) * ((1 - projOdd d) * ρ₀ * (1 - projOdd d)) j k +
          (Real.exp (-(γ / 2) * s) : ℂ) *
            (projOdd d * ρ₀ * (1 - projOdd d) + (1 - projOdd d) * ρ₀ * projOdd d) j k +
          (projOdd d * ρ₀ * projOdd d) j k +
          ((1 - Real.exp (-γ * s) : ℝ) : ℂ) *
            (boardingChannel g ρ₀ - projOdd d * ρ₀ * projOdd d) j k) := by
      funext s
      simp only [lockingTrajectory, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hfun]
    refine hsum.congr_deriv ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · intro t
    have htr_cross : Matrix.trace ((1 - projOdd d) * ρ₀ * projOdd d) = 0 := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm (1 - projOdd d), Matrix.mul_assoc, hPQ,
        Matrix.mul_zero, Matrix.trace_zero]
    have htr_QQ :
        Matrix.trace ((1 - projOdd d) * ρ₀ * (1 - projOdd d)) =
          Matrix.trace ((1 - projOdd d) * ρ₀) := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm (1 - projOdd d), Matrix.mul_assoc, hQQ,
        Matrix.trace_mul_comm]
    rw [hQl t, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr_cross, htr_QQ,
      smul_zero, add_zero, smul_eq_mul]

/-- Steady-state leakage balance: under continuous locking rate `γ > 0` and external
unlocking leakage rate `λ ≥ 0`, the equilibrium unlocked fraction `q_ss = λ / (γ + λ)`
satisfies `q_ss ≤ ε` iff `γ ≥ λ (1 - ε) / ε` (for `0 < ε < 1`). -/
theorem leakage_steady_state {γ lam ε : ℝ} (hγ : 0 < γ) (hlam : 0 ≤ lam)
    (hε0 : 0 < ε) (_hε1 : ε < 1) :
    let q_ss := lam / (γ + lam);
    -γ * q_ss + lam * (1 - q_ss) = 0 ∧
    (q_ss ≤ ε ↔ lam * (1 - ε) / ε ≤ γ) := by
  have hden : 0 < γ + lam := by linarith
  refine ⟨?_, ?_⟩
  · field_simp [hden.ne']
    ring
  · rw [div_le_iff₀ hden, div_le_iff₀ hε0]
    constructor <;> intro h <;> nlinarith

end

end DoubleSpacetimeTheory.WarpChannel
