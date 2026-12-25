import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NoncommRing
import DoubleSpacetimeTheory.Discrete.Refinement

/-! Single-axis divisibility quantum logic and contextuality:
commutation criterion, compression identity, distributivity failure,
chordal gluing for prime powers, CHSH optimum and attaining plane,
half-turn symmetry on the doubled branch, and odd-dimensional discrete Wigner
marginals and refinement transport. -/

namespace DoubleSpacetimeTheory.ArithmeticContextuality

open DoubleSpacetimeTheory DoubleSpacetimeTheory.Resolution DoubleSpacetimeTheory.DualFourier
open Matrix
open scoped Real

/-- At one prime, cross compatibility prevents excess on both sides. -/
theorem disjoint_excess {a i j k l : ℕ} (h₀ : i + l ≤ a) (h₁ : k + j ≤ a) :
    i + j ≤ a ∨ k + l ≤ a := by omega

/-- Scaling the position divisor, but not the Fourier divisor, preserves compatibility. -/
theorem refine_compatible {r : ℕ} (hr : 0 < r) (N d e : ℕ) :
    (r * d) * e ∣ r * N ↔ d * e ∣ N := by
  rw [Nat.mul_assoc, Nat.mul_dvd_mul_iff_left hr]

theorem deterministic_score {a b c d : ℝ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) :
    |a * (c + d) + b * (c - d)| = 2 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num

/-- Applies to a global probability law and to signed Wigner weights. -/
theorem signed_score_bound {ι : Type*} [Fintype ι] (w score : ι → ℝ)
    (h : ∀ i, |score i| = 2) :
    |∑ i, w i * score i| ≤ 2 * ∑ i, |w i| := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => by rw [abs_mul, h, mul_comm])

variable {R : Type*} [Ring R]

theorem reflection_square {P : R} (h : P * P = P) :
    (2 * P - 1) * (2 * P - 1) = 1 := by
  calc
    _ = 4 * (P * P) - 4 * P + 1 := by noncomm_ring
    _ = 1 := by rw [h, sub_self, zero_add]

private theorem regroup (a b c d : R) (h : Commute c b) :
    a * c * (b * d) = a * b * (c * d) := by
  rw [mul_assoc, ← mul_assoc c, h.eq, mul_assoc, mul_assoc]

theorem chsh_square (a b c d : R)
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) (hd : d * d = 1)
    (hca : Commute c a) (hcb : Commute c b) (hda : Commute d a) (hdb : Commute d b) :
    (a * (c + d) + b * (c - d)) ^ 2 =
      4 - (a * b - b * a) * (c * d - d * c) := by
  rw [pow_two, add_mul, mul_add (a * _), mul_add (b * _),
    regroup _ _ _ _ (hca.add_left hda), regroup _ _ _ _ (hcb.add_left hdb),
    regroup _ _ _ _ (hca.sub_left hda), regroup _ _ _ _ (hcb.sub_left hdb), ha, hb]
  rw [show (4 : R) = 1 + 1 + 1 + 1 by norm_num]
  simp only [add_mul, sub_mul, mul_add, mul_sub, hc, hd]
  noncomm_ring

/-! ### Proposition 3.3: Commutation, compression, and failure of distributivity -/

noncomputable section

/-- Excess factor `t_N(d, e) = de / gcd(N, de)`. -/
def excessFactor (N d e : ℕ) : ℕ := (d * e) / Nat.gcd N (d * e)

lemma excessFactor_eq_div_gcd {N d e : ℕ} (hN : 0 < N) (he : e ∣ N) :
    excessFactor N d e = d / Nat.gcd d (N / e) := by
  have hepos : 0 < e := Nat.pos_of_dvd_of_pos he hN
  have hmul : e * (N / e) = N := Nat.mul_div_cancel' he
  unfold excessFactor
  conv_lhs => rw [← hmul, mul_comm d e, Nat.gcd_mul_left,
    Nat.mul_div_mul_left _ _ hepos, Nat.gcd_comm]

lemma excessFactor_eq_one_iff {N d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    excessFactor N d e = 1 ↔ d * e ∣ N := by
  unfold excessFactor
  have hde : 0 < d * e := Nat.mul_pos hd he
  constructor
  · intro h1
    have heq : Nat.gcd N (d * e) = d * e := by
      have hm := Nat.mul_div_cancel' (Nat.gcd_dvd_right N (d * e))
      rw [h1, mul_one] at hm
      exact hm
    rw [← heq]
    exact Nat.gcd_dvd_left N (d * e)
  · intro hdvd
    rw [Nat.gcd_eq_right hdvd, Nat.div_self hde]

/-- Entrywise formula for `P_d Q_e` when `e ∣ N`. -/
lemma divProj_mul_dualDivProj_apply {N d e : ℕ} [NeZero N] (he : e ∣ N) (m n : ZMod N) :
    (divProj N d * dualDivProj N e) m n =
      if d ∣ m.val ∧ ((N / e : ℕ) : ℤ) ∣ (m.val : ℤ) - n.val then (e : ℂ)⁻¹ else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single m]
  · rw [divProj_apply, dualDivProj_apply_of_dvd he]
    by_cases h1 : d ∣ m.val
    · rw [ite_eq_left ⟨rfl, h1⟩, one_mul]
      by_cases h2 : ((N / e : ℕ) : ℤ) ∣ (m.val : ℤ) - n.val
      · rw [ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]
      · rw [ite_eq_right h2, ite_eq_right (fun h => h2 h.2)]
    · rw [ite_eq_right (fun h => h1 h.2), zero_mul, ite_eq_right (fun h => h1 h.1)]
  · intro k _ hk; rw [divProj_apply, ite_eq_right (fun h => hk h.1.symm), zero_mul]
  · simp

/-- Entrywise formula for `Q_e P_d` when `e ∣ N`. -/
lemma dualDivProj_mul_divProj_apply {N d e : ℕ} [NeZero N] (he : e ∣ N) (m n : ZMod N) :
    (dualDivProj N e * divProj N d) m n =
      if d ∣ n.val ∧ ((N / e : ℕ) : ℤ) ∣ (m.val : ℤ) - n.val then (e : ℂ)⁻¹ else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single n]
  · rw [divProj_apply, dualDivProj_apply_of_dvd he]
    by_cases h2 : ((N / e : ℕ) : ℤ) ∣ (m.val : ℤ) - n.val
    · rw [ite_eq_left h2]
      by_cases h1 : d ∣ n.val
      · rw [ite_eq_left ⟨rfl, h1⟩, mul_one, ite_eq_left ⟨h1, h2⟩]
      · rw [ite_eq_right (fun h => h1 h.2), mul_zero, ite_eq_right (fun h => h1 h.1)]
    · rw [ite_eq_right h2, zero_mul, ite_eq_right (fun h => h2 h.2)]
  · intro k _ hk; rw [divProj_apply, ite_eq_right (fun h => hk h.1), mul_zero]
  · simp

/-- Proposition 3.3 (commutation): `[P_d, Q_e] = 0 ↔ de ∣ N`. -/
theorem divProj_dualDivProj_comm_iff {N d e : ℕ} [NeZero N] (hd : d ∣ N) (he : e ∣ N) :
    divProj N d * dualDivProj N e = dualDivProj N e * divProj N d ↔ d * e ∣ N := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hepos : 0 < e := Nat.pos_of_dvd_of_pos he hN
  have hmul : e * (N / e) = N := Nat.mul_div_cancel' he
  have heC : (e : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hepos.ne')
  constructor
  · intro hcomm
    by_cases he1 : e = 1
    · subst he1; simpa using hd
    have hh_lt : N / e < N := Nat.div_lt_self hN (by omega)
    set n₀ : ZMod N := ((N / e : ℕ) : ZMod N)
    have hn₀_val : n₀.val = N / e := by
      dsimp [n₀]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hh_lt]
    have h0n := congrArg (fun M => M 0 n₀) hcomm
    rw [divProj_mul_dualDivProj_apply he, dualDivProj_mul_divProj_apply he,
      ZMod.val_zero, hn₀_val] at h0n
    have hdiff : ((N / e : ℕ) : ℤ) ∣ (0 : ℤ) - (N / e : ℕ) := by
      rw [zero_sub, dvd_neg]
    have hd0 : d ∣ 0 := dvd_zero d
    rw [ite_eq_left ⟨hd0, hdiff⟩] at h0n
    have hdn : d ∣ N / e := by
      by_contra hnot
      rw [ite_eq_right (fun h => hnot h.1)] at h0n
      exact heC h0n
    have := Nat.mul_dvd_mul_right hdn e
    rwa [mul_comm (N / e) e, hmul] at this
  · intro hde
    have hdh : d ∣ N / e := by
      have : e * d ∣ e * (N / e) := by rw [hmul, mul_comm]; exact hde
      exact (Nat.mul_dvd_mul_iff_left hepos).mp this
    ext m n
    rw [divProj_mul_dualDivProj_apply he, dualDivProj_mul_divProj_apply he]
    by_cases hdiff : ((N / e : ℕ) : ℤ) ∣ (m.val : ℤ) - n.val
    · have hddiff : (d : ℤ) ∣ (m.val : ℤ) - n.val :=
        dvd_trans (by exact_mod_cast hdh) hdiff
      have hiff : d ∣ m.val ↔ d ∣ n.val := by
        rw [← Int.ofNat_dvd, ← Int.ofNat_dvd]
        exact ⟨fun hm => (dvd_sub_right hm).mp hddiff, fun hn => (dvd_sub_left hn).mp hddiff⟩
      by_cases hm : d ∣ m.val
      · rw [ite_eq_left ⟨hm, hdiff⟩, ite_eq_left ⟨hiff.mp hm, hdiff⟩]
      · rw [ite_eq_right (fun h => hm h.1), ite_eq_right (fun h => hm (hiff.mpr h.1))]
    · rw [ite_eq_right (fun h => hdiff h.2), ite_eq_right (fun h => hdiff h.2)]

/-- Proposition 3.3 (compression identity): `(P_d Q_e P_d)^2 = t^{-1} P_d Q_e P_d`. -/
theorem divProj_dualDivProj_compression {N d e : ℕ} [NeZero N] (hd : d ∣ N) (he : e ∣ N) :
    let P := divProj N d
    let Q := dualDivProj N e
    let t := excessFactor N d e
    (P * Q * P) * (P * Q * P) = (t : ℂ)⁻¹ • (P * Q * P) := by
  intro P Q t
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hN
  have hepos : 0 < e := Nat.pos_of_dvd_of_pos he hN
  have hmul : e * (N / e) = N := Nat.mul_div_cancel' he
  set h := N / e
  have hhpos : 0 < h := Nat.div_pos (Nat.le_of_dvd hN he) hepos
  have hentry : ∀ m n : ZMod N, (P * Q * P) m n =
      if d ∣ m.val ∧ d ∣ n.val ∧ (h : ℤ) ∣ (m.val : ℤ) - n.val then (e : ℂ)⁻¹ else 0 := by
    intro m n
    dsimp only [P, Q]
    rw [Matrix.mul_apply, Finset.sum_eq_single n]
    · rw [divProj_mul_dualDivProj_apply he, divProj_apply]
      by_cases hmh : d ∣ m.val ∧ (h : ℤ) ∣ (m.val : ℤ) - n.val
      · rw [ite_eq_left hmh]
        by_cases hn : d ∣ n.val
        · rw [ite_eq_left ⟨rfl, hn⟩, mul_one, ite_eq_left ⟨hmh.1, hn, hmh.2⟩]
        · rw [ite_eq_right (fun h' => hn h'.2), mul_zero, ite_eq_right (fun h' => hn h'.2.1)]
      · rw [ite_eq_right hmh, zero_mul, ite_eq_right (fun h' => hmh ⟨h'.1, h'.2.2⟩)]
    · intro k _ hk; rw [divProj_apply, ite_eq_right (fun h' => hk h'.1), mul_zero]
    · simp
  set L := Nat.lcm d h
  have hLN : L ∣ N := Nat.lcm_dvd hd ⟨e, by rw [mul_comm, hmul]⟩
  have hLpos : 0 < L := Nat.pos_of_dvd_of_pos hLN hN
  have ht_eq : t = d / Nat.gcd d h := excessFactor_eq_div_gcd hN he
  have hcard_mul : (N / L) * t = e := by
    have hgcd_lcm : Nat.gcd d h * L = d * h := Nat.gcd_mul_lcm d h
    have hgpos : 0 < Nat.gcd d h := Nat.gcd_pos_of_pos_left h hdpos
    have ht_mul : Nat.gcd d h * t = d := by
      rw [ht_eq]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left d h)
    have hNL : L * (N / L) = N := Nat.mul_div_cancel' hLN
    have h1 : (Nat.gcd d h * L) * ((N / L) * t) = (Nat.gcd d h * L) * e := by
      calc
        (Nat.gcd d h * L) * ((N / L) * t)
          = (L * (N / L)) * (Nat.gcd d h * t) := by ring
        _ = N * d := by rw [hNL, ht_mul]
        _ = (d * h) * e := by rw [← hmul]; ring
        _ = (Nat.gcd d h * L) * e := by rw [hgcd_lcm]
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hgpos hLpos) h1
  ext m n
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hentry m n]
  by_cases hmn : d ∣ m.val ∧ d ∣ n.val ∧ (h : ℤ) ∣ (m.val : ℤ) - n.val
  · rcases hmn with ⟨hdm, hdn, hdiff⟩
    rw [ite_eq_left ⟨hdm, hdn, hdiff⟩]
    have hsum :
        ∑ k : ZMod N, (P * Q * P) m k * (P * Q * P) k n =
        ∑ k ∈ Finset.univ.filter (fun k : ZMod N => (L : ℤ) ∣ (k.val : ℤ) - m.val),
          ((e : ℂ)⁻¹ * (e : ℂ)⁻¹) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hentry m k, hentry k n]
      have hcond :
          ((d ∣ k.val ∧ (h : ℤ) ∣ (m.val : ℤ) - k.val) ∧
           (h : ℤ) ∣ (k.val : ℤ) - n.val) ↔ (L : ℤ) ∣ (k.val : ℤ) - m.val := by
        constructor
        · rintro ⟨⟨hdk, hmk⟩, _⟩
          have hdm' : (d : ℤ) ∣ (k.val : ℤ) - m.val :=
            dvd_sub (by exact_mod_cast hdk) (by exact_mod_cast hdm)
          have hhm' : (h : ℤ) ∣ (k.val : ℤ) - m.val := by
            have : (k.val : ℤ) - m.val = -((m.val : ℤ) - k.val) := by ring
            rw [this, dvd_neg]; exact hmk
          rw [Int.natCast_dvd] at hdm' hhm' ⊢
          exact Nat.lcm_dvd hdm' hhm'
        · intro hLk
          have hdk_sub : (d : ℤ) ∣ (k.val : ℤ) - m.val :=
            dvd_trans (by exact_mod_cast Nat.dvd_lcm_left d h) hLk
          have hhk_sub : (h : ℤ) ∣ (k.val : ℤ) - m.val :=
            dvd_trans (by exact_mod_cast Nat.dvd_lcm_right d h) hLk
          have hdk : d ∣ k.val := by
            rw [← Int.ofNat_dvd]
            exact (dvd_sub_left (by exact_mod_cast hdm)).mp hdk_sub
          have hmk : (h : ℤ) ∣ (m.val : ℤ) - k.val := by
            have : (m.val : ℤ) - k.val = -((k.val : ℤ) - m.val) := by ring
            rw [this, dvd_neg]; exact hhk_sub
          have hkn : (h : ℤ) ∣ (k.val : ℤ) - n.val := by
            have : (k.val : ℤ) - n.val = ((k.val : ℤ) - m.val) + ((m.val : ℤ) - n.val) := by ring
            rw [this]; exact dvd_add hhk_sub hdiff
          exact ⟨⟨hdk, hmk⟩, hkn⟩
      by_cases hL : (L : ℤ) ∣ (k.val : ℤ) - m.val
      · obtain ⟨⟨hdk, hmk⟩, hkn⟩ := hcond.mpr hL
        rw [ite_eq_left ⟨hdm, hdk, hmk⟩, ite_eq_left ⟨hdk, hdn, hkn⟩, ite_eq_left hL]
      · rw [ite_eq_right hL]
        have hnot : ¬ ((d ∣ k.val ∧ (h : ℤ) ∣ (m.val : ℤ) - k.val) ∧
            (h : ℤ) ∣ (k.val : ℤ) - n.val) := mt hcond.mp hL
        by_cases h1 : d ∣ m.val ∧ d ∣ k.val ∧ (h : ℤ) ∣ (m.val : ℤ) - k.val
        · have h2 : ¬ (d ∣ k.val ∧ d ∣ n.val ∧ (h : ℤ) ∣ (k.val : ℤ) - n.val) := fun h2 =>
            hnot ⟨⟨h1.2.1, h1.2.2⟩, h2.2.2⟩
          rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    -- Count `{k : ZMod N | L ∣ k.val - m.val} = N / L`.
    have hcard :
        (Finset.univ.filter (fun k : ZMod N => (L : ℤ) ∣ (k.val : ℤ) - m.val)).card =
          (Finset.range (N / L)).card := by
      have hNL : L * (N / L) = N := Nat.mul_div_cancel' hLN
      have hm_mod : m.val % L < L := Nat.mod_lt m.val hLpos
      refine Finset.card_bij
        (fun k _ => k.val / L)
        ?_ ?_ ?_
      · intro k _
        rw [Finset.mem_range]
        exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.val_lt hNL.symm)
      · intro k₁ hk₁ k₂ hk₂ hdiv
        have h1 : (L : ℤ) ∣ (k₁.val : ℤ) - m.val := (Finset.mem_filter.mp hk₁).2
        have h2 : (L : ℤ) ∣ (k₂.val : ℤ) - m.val := (Finset.mem_filter.mp hk₂).2
        have h12 : (L : ℤ) ∣ (k₁.val : ℤ) - k₂.val := by
          have : (k₁.val : ℤ) - k₂.val = ((k₁.val : ℤ) - m.val) - ((k₂.val : ℤ) - m.val) := by ring
          rw [this]; exact dvd_sub h1 h2
        have hmod : k₁.val % L = k₂.val % L := by
          have hI : (k₁.val : ℤ) % L = (k₂.val : ℤ) % L := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
            (Int.emod_eq_zero_of_dvd h12)
          exact_mod_cast hI
        apply ZMod.val_injective N
        have hdiv' : k₁.val / L = k₂.val / L := hdiv
        rw [← Nat.div_add_mod k₁.val L, ← Nat.div_add_mod k₂.val L, hdiv', hmod]
      · intro q hq
        have hlt : q * L + m.val % L < N := by
          have hq' : q + 1 ≤ N / L := Nat.succ_le_of_lt (Finset.mem_range.mp hq)
          nlinarith [hNL, hm_mod]
        refine ⟨((q * L + m.val % L : ℕ) : ZMod N), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          have hdm1 : (L : ℤ) ∣ ((m.val % L : ℕ) : ℤ) - m.val := by
            have hdiv : (L : ℤ) * (m.val / L : ℕ) + ((m.val % L : ℕ) : ℤ) = (m.val : ℤ) := by
              exact_mod_cast Nat.div_add_mod m.val L
            refine ⟨-(m.val / L : ℕ), ?_⟩
            linarith
          have : ((q * L + m.val % L : ℕ) : ℤ) - m.val =
              (L : ℤ) * q + (((m.val % L : ℕ) : ℤ) - m.val) := by push_cast; ring
          rw [this]
          exact dvd_add (dvd_mul_right _ _) hdm1
        · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, mul_comm q L,
            Nat.mul_add_div hLpos, Nat.div_eq_of_lt hm_mod, add_zero]
    rw [hcard, Finset.card_range]
    have htpos : 0 < t := by
      by_contra ht0
      have : t = 0 := by omega
      rw [this, mul_zero] at hcard_mul
      omega
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast htpos.ne'
    have heC : (e : ℂ) ≠ 0 := by exact_mod_cast hepos.ne'
    have hcmC : ((N / L : ℕ) : ℂ) * t = e := by exact_mod_cast hcard_mul
    field_simp [htC, heC]
    rw [← hcmC]
  · rw [ite_eq_right hmn, mul_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [hentry m k, hentry k n]
    by_cases h1 : d ∣ m.val ∧ d ∣ k.val ∧ (h : ℤ) ∣ (m.val : ℤ) - k.val
    · have h2 : ¬ (d ∣ k.val ∧ d ∣ n.val ∧ (h : ℤ) ∣ (k.val : ℤ) - n.val) := by
        rintro ⟨_, hdn, hkn⟩
        apply hmn
        refine ⟨h1.1, hdn, ?_⟩
        have : (m.val : ℤ) - n.val = ((m.val : ℤ) - k.val) + ((k.val : ℤ) - n.val) := by ring
        rw [this]
        exact dvd_add h1.2.2 hkn
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- Exact witness of failure of distributivity whenever `de ∤ N` (`d, e ∣ N`):
the vector `v₀ = P_d u₀` (selected part of the zero coset of `⟨N/e⟩`) is nonzero,
lies in `ran(P_d)`, and is orthogonal to both `ran(P_d) ∩ ran(Q_e)` and
`ran(P_d) ∩ ran(I - Q_e)`. -/
theorem distributivity_failure_witness {N d e : ℕ} [NeZero N]
    (hd : d ∣ N) (he : e ∣ N) (hndvd : ¬ d * e ∣ N) :
    let P := divProj N d
    let Q := dualDivProj N e
    let v₀ : ZMod N → ℂ := fun m => if d ∣ m.val ∧ (N / e) ∣ m.val then 1 else 0
    v₀ ≠ 0 ∧
    P *ᵥ v₀ = v₀ ∧
    (∀ v : ZMod N → ℂ, P *ᵥ v = v → Q *ᵥ v = v → ∑ m, star (v₀ m) * v m = 0) ∧
    (∀ w : ZMod N → ℂ, P *ᵥ w = w → Q *ᵥ w = 0 → ∑ m, star (v₀ m) * w m = 0) := by
  intro P Q v₀
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hepos : 0 < e := Nat.pos_of_dvd_of_pos he hN
  have hmul : e * (N / e) = N := Nat.mul_div_cancel' he
  set h := N / e
  have hhpos : 0 < h := Nat.div_pos (Nat.le_of_dvd hN he) hepos
  have hPv_iff : ∀ v : ZMod N → ℂ, P *ᵥ v = v ↔ ∀ m, ¬ d ∣ m.val → v m = 0 := by
    intro v
    dsimp only [P]
    constructor
    · intro hPv m hm
      have := congrFun hPv m
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single m] at this
      · rw [divProj_apply, ite_eq_right (fun h => hm h.2), zero_mul] at this
        exact this.symm
      · intro k _ hk; rw [divProj_apply, ite_eq_right (fun h => hk h.1.symm), zero_mul]
      · simp
    · intro hzero
      ext m
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single m]
      · rw [divProj_apply]
        by_cases hdm : d ∣ m.val
        · rw [ite_eq_left ⟨rfl, hdm⟩, one_mul]
        · rw [ite_eq_right (fun h => hdm h.2), zero_mul, hzero m hdm]
      · intro k _ hk; rw [divProj_apply, ite_eq_right (fun h => hk h.1.symm), zero_mul]
      · simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hv0
    have := congrFun hv0 0
    simp [v₀, ZMod.val_zero] at this
  · rw [hPv_iff]
    intro m hm
    simp [v₀, hm]
  · intro v hPv hQv
    -- Since `de ∤ N`, `d ∤ h`, so `h : ZMod N` is on the zero coset with `v h = 0`.
    have hndh : ¬ d ∣ h := by
      intro hdh
      apply hndvd
      have := Nat.mul_dvd_mul_right hdh e
      rwa [mul_comm h e, hmul] at this
    have he_gt1 : 1 < e := by
      by_contra hle
      have he1 : e = 1 := by omega
      subst he1
      exact hndvd (by simpa using hd)
    have hh_lt : h < N := Nat.div_lt_self hN he_gt1
    set m₁ : ZMod N := (h : ZMod N)
    have hm₁_val : m₁.val = h := by
      dsimp [m₁]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hh_lt]
    have hvm₁ : v m₁ = 0 := (hPv_iff v).mp hPv m₁ (by rw [hm₁_val]; exact hndh)
    have hcoset_eq : ∀ m : ZMod N, h ∣ m.val → v m = 0 := by
      intro m hm
      have hqm := congrFun hQv m
      have hqm1 := congrFun hQv m₁
      have heq_row : (Q *ᵥ v) m = (Q *ᵥ v) m₁ := by
        dsimp only [Q]
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun k _ => ?_
        refine congrArg (· * v k) ?_
        rw [dualDivProj_apply_of_dvd he, dualDivProj_apply_of_dvd he]
        have hdiff_iff :
            ((h : ℤ) ∣ (m.val : ℤ) - k.val) ↔ ((h : ℤ) ∣ (m₁.val : ℤ) - k.val) := by
          have hmZ : (h : ℤ) ∣ (m.val : ℤ) := by exact_mod_cast hm
          have hm1Z : (h : ℤ) ∣ (m₁.val : ℤ) := by rw [hm₁_val]
          constructor <;> intro hd'
          · have : (m₁.val : ℤ) - k.val = ((m.val : ℤ) - k.val) - (m.val : ℤ) + (m₁.val : ℤ) := by
              ring
            rw [this]; exact dvd_add (dvd_sub hd' hmZ) hm1Z
          · have : (m.val : ℤ) - k.val = ((m₁.val : ℤ) - k.val) - (m₁.val : ℤ) + (m.val : ℤ) := by
              ring
            rw [this]; exact dvd_add (dvd_sub hd' hm1Z) hmZ
        by_cases hmk : (h : ℤ) ∣ (m.val : ℤ) - k.val
        · rw [ite_eq_left hmk, ite_eq_left (hdiff_iff.mp hmk)]
        · rw [ite_eq_right hmk, ite_eq_right (mt hdiff_iff.mpr hmk)]
      rw [← hqm, heq_row, hqm1, hvm₁]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : d ∣ m.val ∧ h ∣ m.val
    · rw [hcoset_eq m hm.2, mul_zero]
    · dsimp only [v₀]
      rw [ite_eq_right hm, star_zero, zero_mul]
  · intro w hPw hQw
    have hsum_eq :
        (Q *ᵥ w) 0 = (e : ℂ)⁻¹ * ∑ m : ZMod N, star (v₀ m) * w m := by
      dsimp only [Q]
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [dualDivProj_apply_of_dvd he, ZMod.val_zero, Nat.cast_zero, zero_sub]
      simp only [dvd_neg, Int.ofNat_dvd]
      by_cases hhm : h ∣ m.val
      · rw [ite_eq_left hhm]
        dsimp only [v₀]
        by_cases hdm : d ∣ m.val
        · rw [ite_eq_left ⟨hdm, hhm⟩, star_one, one_mul]
        · have hwm : w m = 0 := (hPv_iff w).mp hPw m hdm
          rw [ite_eq_right (fun h' => hdm h'.1), hwm, mul_zero, mul_zero, mul_zero]
      · rw [ite_eq_right hhm, zero_mul]
        dsimp only [v₀]
        rw [ite_eq_right (fun h' => hhm h'.2), star_zero, zero_mul, mul_zero]
    have hmul0 : (e : ℂ)⁻¹ * ∑ m : ZMod N, star (v₀ m) * w m = 0 := by
      rw [← hsum_eq]; exact congrFun hQw 0
    have heC : (e : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hepos.ne')
    exact (mul_eq_zero.mp hmul0).resolve_left heC

/-! ### Theorem 3.4: Chordal gluing of consistent marginals (prime-power joint model) -/

/-- One-step Markov gluing of two finite probability distributions `P(x, y)` and `Q(y, z)`
that share the same marginal on `y`. -/
def glueTwo {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : α × β → ℝ) (Q : β × γ → ℝ) : (α × β) × γ → ℝ :=
  fun ⟨⟨x, y⟩, z⟩ =>
    let m := ∑ x' : α, P (x', y)
    if m = 0 then 0 else P (x, y) * Q (y, z) / m

theorem glueTwo_nonneg {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {P : α × β → ℝ} {Q : β × γ → ℝ}
    (hP : ∀ xy, 0 ≤ P xy) (hQ : ∀ yz, 0 ≤ Q yz) (xyz : (α × β) × γ) :
    0 ≤ glueTwo P Q xyz := by
  rcases xyz with ⟨⟨x, y⟩, z⟩
  dsimp [glueTwo]
  split_ifs with hm
  · exact le_rfl
  · have hm_nn : 0 ≤ ∑ x' : α, P (x', y) := Finset.sum_nonneg fun x' _ => hP (x', y)
    exact div_nonneg (mul_nonneg (hP (x, y)) (hQ (y, z))) hm_nn

theorem glueTwo_marginal_left {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {P : α × β → ℝ} {Q : β × γ → ℝ}
    (hP : ∀ xy, 0 ≤ P xy)
    (hmatch : ∀ y, ∑ x : α, P (x, y) = ∑ z : γ, Q (y, z)) (x : α) (y : β) :
    ∑ z : γ, glueTwo P Q ((x, y), z) = P (x, y) := by
  dsimp [glueTwo]
  by_cases hm : ∑ x' : α, P (x', y) = 0
  · simp only [hm, ite_true, Finset.sum_const_zero]
    have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun x' _ => hP (x', y))).mp hm x
      (Finset.mem_univ x)
    exact hx.symm
  · simp only [hm, ite_false]
    have hfact :
        ∑ z : γ, P (x, y) * Q (y, z) / ∑ x' : α, P (x', y) =
        P (x, y) * (∑ z : γ, Q (y, z)) / ∑ x' : α, P (x', y) := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
    rw [hfact, ← hmatch y, mul_div_cancel_right₀ _ hm]

theorem glueTwo_marginal_right {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {P : α × β → ℝ} {Q : β × γ → ℝ}
    (hQ : ∀ yz, 0 ≤ Q yz)
    (hmatch : ∀ y, ∑ x : α, P (x, y) = ∑ z : γ, Q (y, z)) (y : β) (z : γ) :
    ∑ x : α, glueTwo P Q ((x, y), z) = Q (y, z) := by
  dsimp [glueTwo]
  by_cases hm : ∑ x' : α, P (x', y) = 0
  · simp only [hm, ite_true, Finset.sum_const_zero]
    have hq0 : ∑ z' : γ, Q (y, z') = 0 := (hmatch y).symm.trans hm
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun z' _ => hQ (y, z'))).mp hq0 z
      (Finset.mem_univ z)
    exact hz.symm
  · simp only [hm, ite_false]
    have hfact :
        ∑ x : α, P (x, y) * Q (y, z) / ∑ x' : α, P (x', y) =
        (∑ x : α, P (x, y)) * Q (y, z) / ∑ x' : α, P (x', y) := by
      rw [← Finset.sum_div, ← Finset.sum_mul]
    rw [hfact, mul_div_cancel_left₀ _ hm]

/-- On a prime-power register `N = p^a`, `P_{p^i}` commutes with `Q_{p^j}` iff `i + j ≤ a`. -/
theorem prime_power_comm_iff {p a i j : ℕ} (hp : Nat.Prime p) (hi : i ≤ a) (hj : j ≤ a) :
    letI : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
    divProj (p ^ a) (p ^ i) * dualDivProj (p ^ a) (p ^ j) =
      dualDivProj (p ^ a) (p ^ j) * divProj (p ^ a) (p ^ i) ↔ i + j ≤ a := by
  let : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  rw [divProj_dualDivProj_comm_iff (Nat.pow_dvd_pow p hi) (Nat.pow_dvd_pow p hj),
    ← pow_add, Nat.pow_dvd_pow_iff_le_right hp.one_lt]

/-! ### Theorem 5.5: Incompatibility monotonicity, attaining plane, and half-turn symmetry -/

/-- Incompatibility parameter `s(t) = 2 √(t - 1) / t`. -/
def incompat (t : ℝ) : ℝ := 2 * Real.sqrt (t - 1) / t

theorem incompat_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ incompat t := by
  unfold incompat; positivity

theorem incompat_sq {t : ℝ} (ht : 1 ≤ t) :
    incompat t ^ 2 = 4 * (t - 1) / t ^ 2 := by
  have ht0 : 0 ≤ t - 1 := by linarith
  unfold incompat
  rw [div_pow, mul_pow, Real.sq_sqrt ht0]
  ring

/-- `s(x)` is strictly decreasing for `x ≥ 2`. -/
theorem incompat_strictAnti {x y : ℝ} (hx : 2 ≤ x) (hxy : x < y) :
    incompat y < incompat x := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have h1 : incompat y ^ 2 < incompat x ^ 2 := by
    rw [incompat_sq (by linarith), incompat_sq (by linarith)]
    rw [div_lt_div_iff₀ (pow_pos hy0 2) (pow_pos hx0 2)]
    have hxy1 : 0 < x * y - x - y := by nlinarith
    have hprod : 0 < 4 * (y - x) * (x * y - x - y) := by positivity
    linarith [show 4 * (x - 1) * y ^ 2 - 4 * (y - 1) * x ^ 2 =
      4 * (y - x) * (x * y - x - y) by ring]
  nlinarith [incompat_nonneg hx0.le, incompat_nonneg hy0.le]

/-- Cross compatibility `dg ∣ N` and `fe ∣ N` forces `t_N(d, e)` and `t_N(f, g)` to be coprime. -/
theorem excess_coprime_of_cross {N d e f g : ℕ} (hN : 0 < N)
    (hdg : d * g ∣ N) (hfe : f * e ∣ N) :
    Nat.Coprime (excessFactor N d e) (excessFactor N f g) := by
  have hdp : 0 < d := Nat.pos_of_dvd_of_pos (dvd_trans (dvd_mul_right d g) hdg) hN
  have hgp : 0 < g := Nat.pos_of_dvd_of_pos (dvd_trans (dvd_mul_left g d) hdg) hN
  have hfp : 0 < f := Nat.pos_of_dvd_of_pos (dvd_trans (dvd_mul_right f e) hfe) hN
  have hep : 0 < e := Nat.pos_of_dvd_of_pos (dvd_trans (dvd_mul_left e f) hfe) hN
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpt : p ∣ excessFactor N d e := dvd_trans hpd (Nat.gcd_dvd_left _ _)
  have hpu : p ∣ excessFactor N f g := dvd_trans hpd (Nat.gcd_dvd_right _ _)
  have h_em : ∀ x y : ℕ, 0 < x → 0 < y → p ∣ excessFactor N x y →
      N.factorization p < x.factorization p + y.factorization p := by
    intro x y hx hy hpxy
    have hxy : 0 < x * y := Nat.mul_pos hx hy
    have hg : 0 < Nat.gcd N (x * y) := Nat.gcd_pos_of_pos_left _ hN
    have hmul_eq : Nat.gcd N (x * y) * excessFactor N x y = x * y :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_right N (x * y))
    have hex_pos : 0 < excessFactor N x y := by
      by_contra h0
      have : excessFactor N x y = 0 := by omega
      rw [this, mul_zero] at hmul_eq
      omega
    have hval := congrArg (fun k : ℕ => k.factorization p) hmul_eq
    rw [Nat.factorization_mul hg.ne' hex_pos.ne', Nat.factorization_mul hx.ne' hy.ne',
      Finsupp.add_apply, Finsupp.add_apply] at hval
    have hp_ge : 1 ≤ (excessFactor N x y).factorization p :=
      (hp.dvd_iff_one_le_factorization hex_pos.ne').mp hpxy
    have hgcd_eq : (Nat.gcd N (x * y)).factorization p =
        min (N.factorization p) ((x * y).factorization p) := by
      have h1 : (Nat.gcd N (x * y)).factorization p ≤ N.factorization p :=
        (Nat.factorization_le_iff_dvd hg.ne' hN.ne').mpr (Nat.gcd_dvd_left N (x * y)) p
      have h2 : (Nat.gcd N (x * y)).factorization p ≤ (x * y).factorization p :=
        (Nat.factorization_le_iff_dvd hg.ne' hxy.ne').mpr (Nat.gcd_dvd_right N (x * y)) p
      apply le_antisymm (le_min h1 h2)
      have hd1 : p ^ min (N.factorization p) ((x * y).factorization p) ∣ N :=
        (hp.pow_dvd_iff_le_factorization hN.ne').mpr (min_le_left _ _)
      have hd2 : p ^ min (N.factorization p) ((x * y).factorization p) ∣ x * y :=
        (hp.pow_dvd_iff_le_factorization hxy.ne').mpr (min_le_right _ _)
      exact (hp.pow_dvd_iff_le_factorization hg.ne').mp (Nat.dvd_gcd hd1 hd2)
    rw [Nat.factorization_mul hx.ne' hy.ne', Finsupp.add_apply] at hgcd_eq
    omega
  have hlt1 := h_em d e hdp hep hpt
  have hlt2 := h_em f g hfp hgp hpu
  have hle1 : d.factorization p + g.factorization p ≤ N.factorization p := by
    have h1 := (Nat.factorization_le_iff_dvd (Nat.mul_pos hdp hgp).ne' hN.ne').mpr hdg p
    rwa [Nat.factorization_mul hdp.ne' hgp.ne', Finsupp.add_apply] at h1
  have hle2 : f.factorization p + e.factorization p ≤ N.factorization p := by
    have h2 := (Nat.factorization_le_iff_dvd (Nat.mul_pos hfp hep).ne' hN.ne').mpr hfe p
    rwa [Nat.factorization_mul hfp.ne' hep.ne', Finsupp.add_apply] at h2
  have := disjoint_excess hle1 hle2
  omega

/-- Exact Pythagorean identity `x^2 + y^2 = M_N^2 = 4(1 + s(p)s(q))` on the attaining plane. -/
theorem attaining_plane_sq {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    let cp := 2 / p - 1
    let cq := 2 / q - 1
    let sp := incompat p
    let sq := incompat q
    let x := 1 + cp + cq - cp * cq + sp * sq
    let y := sp * (1 - cq) + sq * (1 - cp)
    x ^ 2 + y ^ 2 = 4 * (1 + sp * sq) := by
  intro cp cq sp sq x y
  have hp0 : p ≠ 0 := by linarith
  have hq0 : q ≠ 0 := by linarith
  have hsp2 : sp ^ 2 = 1 - cp ^ 2 := by
    dsimp [sp, cp]
    rw [incompat_sq hp]
    field_simp [hp0]
    ring
  have hsq2 : sq ^ 2 = 1 - cq ^ 2 := by
    dsimp [sq, cq]
    rw [incompat_sq hq]
    field_simp [hq0]
    ring
  dsimp [x, y]
  linear_combination ((1 - cq) ^ 2 + sq ^ 2) * hsp2 +
    ((1 - cp) ^ 2 + (1 - cp ^ 2)) * hsq2

/-- On the even null-free branch `N ≡ 2 (mod 4)`, the half-turn polarity involution
`A_N` flips the sign of `A_2 = 2P_2 - I` while preserving `B_2`, `A_f`, and `B_g`
for any odd divisors `f, g ∣ N`. -/
theorem halfTurn_optimal_chsh_flip {N f g : ℕ} [NeZero N] (hN : N % 4 = 2)
    (hf : f ∣ N) (hg : g ∣ N) (hf_odd : Odd f) :
    let A2 := (2 : ℂ) • divProj N 2 - 1
    let B2 := (2 : ℂ) • dualDivProj N 2 - 1
    let Af := (2 : ℂ) • divProj N f - 1
    let Bg := (2 : ℂ) • dualDivProj N g - 1
    let H := A2 * (Af + Bg) + B2 * (Af - Bg)
    halfTurnMatrix N * H * (halfTurnMatrix N)ᴴ =
      (-A2) * (Af + Bg) + B2 * (Af - Bg) := by
  intro A2 B2 Af Bg H
  have h2 : 2 ∣ N := by omega
  have hunit : (halfTurnMatrix N)ᴴ * halfTurnMatrix N = 1 := by
    rw [halfTurnMatrix_conjTranspose h2, halfTurnMatrix_sq h2]
  have hunit' : halfTurnMatrix N * (halfTurnMatrix N)ᴴ = 1 := by
    rw [halfTurnMatrix_conjTranspose h2, halfTurnMatrix_sq h2]
  have hconj_mul : ∀ X Y : Matrix (ZMod N) (ZMod N) ℂ,
      halfTurnMatrix N * (X * Y) * (halfTurnMatrix N)ᴴ =
      (halfTurnMatrix N * X * (halfTurnMatrix N)ᴴ) *
      (halfTurnMatrix N * Y * (halfTurnMatrix N)ᴴ) := by
    intro X Y
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (halfTurnMatrix N)ᴴ (halfTurnMatrix N), hunit, Matrix.one_mul]
  have hA2 : halfTurnMatrix N * A2 * (halfTurnMatrix N)ᴴ = -A2 := by
    dsimp [A2]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      halfTurnMatrix_conj_divProj_two hN, Matrix.mul_one, hunit']
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hB2 : halfTurnMatrix N * B2 * (halfTurnMatrix N)ᴴ = B2 := by
    dsimp [B2]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      halfTurnMatrix_conj_dualDivProj h2 h2, Matrix.mul_one, hunit']
  have hAf : halfTurnMatrix N * Af * (halfTurnMatrix N)ᴴ = Af := by
    dsimp [Af]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      halfTurnMatrix_conj_odd_divProj h2 hf hf_odd, Matrix.mul_one, hunit']
  have hBg : halfTurnMatrix N * Bg * (halfTurnMatrix N)ᴴ = Bg := by
    dsimp [Bg]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      halfTurnMatrix_conj_dualDivProj h2 hg, Matrix.mul_one, hunit']
  have hadd : halfTurnMatrix N * (Af + Bg) * (halfTurnMatrix N)ᴴ = Af + Bg := by
    rw [Matrix.mul_add, Matrix.add_mul, hAf, hBg]
  have hsub : halfTurnMatrix N * (Af - Bg) * (halfTurnMatrix N)ᴴ = Af - Bg := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hAf, hBg]
  dsimp [H]
  rw [Matrix.mul_add, Matrix.add_mul, hconj_mul, hconj_mul, hA2, hB2, hadd, hsub]

/-! ### Proposition 5.6 & Odd-Refinement Transport of the Discrete Wigner Function -/

/-- Inverse of `2` in `ZMod N` for odd `N`, given explicitly by `(N + 1) / 2`. -/
def halfZMod (N : ℕ) : ZMod N := (((N + 1) / 2 : ℕ) : ZMod N)

lemma two_mul_halfZMod {N : ℕ} (hodd : Odd N) : (2 : ZMod N) * halfZMod N = 1 := by
  unfold halfZMod
  rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul,
    show 2 * ((N + 1) / 2) = N + 1 by rcases hodd with ⟨k, rfl⟩; omega,
    Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

lemma halfZMod_add_self {N : ℕ} (hodd : Odd N) (y : ZMod N) :
    halfZMod N * y + halfZMod N * y = y := by
  calc
    halfZMod N * y + halfZMod N * y = ((2 : ZMod N) * halfZMod N) * y := by ring
    _ = y := by rw [two_mul_halfZMod hodd, one_mul]

/-- Cyclic discrete Wigner function `W_ρ(x, k)` for odd `N`. -/
def cyclicWigner (N : ℕ) [NeZero N] (ρ : Matrix (ZMod N) (ZMod N) ℂ) (x k : ZMod N) : ℂ :=
  (N : ℂ)⁻¹ * ∑ y : ZMod N, dualCircleChar k y * ρ (x + halfZMod N * y) (x - halfZMod N * y)

/-- `W_ρ` is real-valued whenever `ρ` is Hermitian. -/
theorem cyclicWigner_conj {N : ℕ} [NeZero N] (ρ : Matrix (ZMod N) (ZMod N) ℂ)
    (hρ : ρᴴ = ρ) (x k : ZMod N) :
    star (cyclicWigner N ρ x k) = cyclicWigner N ρ x k := by
  unfold cyclicWigner
  rw [star_mul, star_inv₀, Complex.star_def, Complex.conj_natCast, map_sum, mul_comm]
  refine congrArg ((N : ℂ)⁻¹ * ·) ?_
  refine Fintype.sum_equiv (Equiv.neg (ZMod N))
    (fun y => (starRingEnd ℂ) (dualCircleChar k y * ρ (x + halfZMod N * y) (x - halfZMod N * y)))
    (fun y => dualCircleChar k y * ρ (x + halfZMod N * y) (x - halfZMod N * y))
    fun y => ?_
  simp only [Equiv.neg_apply, ← Complex.star_def, star_mul']
  have hchar : star (dualCircleChar k y) = dualCircleChar k (-y) := by
    have h1 := dualCircleChar_add_right k (-y) y
    rw [neg_add_cancel, dualCircleChar_zero_right] at h1
    have h2 := congrArg (· * star (dualCircleChar k y)) h1
    rw [mul_assoc, mul_comm (dualCircleChar k y), dualCircleChar_conj_mul, mul_one, one_mul] at h2
    exact h2
  have hentry : star (ρ (x + halfZMod N * y) (x - halfZMod N * y)) =
      ρ (x + halfZMod N * (-y)) (x - halfZMod N * (-y)) := by
    have h := congrArg (fun M : Matrix (ZMod N) (ZMod N) ℂ =>
      M (x - halfZMod N * y) (x + halfZMod N * y)) hρ
    rw [conjTranspose_apply] at h
    have h1 : x + halfZMod N * (-y) = x - halfZMod N * y := by ring
    have h2 : x - halfZMod N * (-y) = x + halfZMod N * y := by ring
    rw [h1, h2, h]
  rw [hchar, hentry, mul_comm]

/-- Total sum of the discrete Wigner function equals `Tr(ρ)`. -/
theorem cyclicWigner_sum {N : ℕ} [NeZero N] (ρ : Matrix (ZMod N) (ZMod N) ℂ) :
    ∑ x : ZMod N, ∑ k : ZMod N, cyclicWigner N ρ x k = Matrix.trace ρ := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold cyclicWigner
  simp_rw [← Finset.mul_sum]
  have hinner : ∀ x : ZMod N,
      ∑ k : ZMod N, ∑ y : ZMod N,
        dualCircleChar k y * ρ (x + halfZMod N * y) (x - halfZMod N * y) =
      (N : ℂ) * ρ x x := by
    intro x
    rw [Finset.sum_comm]
    have hzero : ∀ y : ZMod N,
        ∑ k : ZMod N, dualCircleChar k y * ρ (x + halfZMod N * y) (x - halfZMod N * y) =
        (if y = 0 then (N : ℂ) else 0) * ρ (x + halfZMod N * y) (x - halfZMod N * y) := by
      intro y
      rw [← Finset.sum_mul]
      congr 1
      have h := dualCircle_orthogonality y 0
      simp only [dualCircleChar_zero_left, star_one, mul_one] at h
      simpa [dualCircleChar_comm] using h
    simp_rw [hzero]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro y _ hy; simp [hy]
    · simp
  simp_rw [hinner, ← Finset.mul_sum, inv_mul_cancel_left₀ hN]
  rfl

/-- Proposition 5.6 (mixed-marginal identity): for odd `N` and `de ∣ N`,
`∑_{d ∣ x, e ∣ k} W_ρ(x, k) = Tr(ρ P_d Q_e)`. -/
theorem cyclicWigner_mixed_marginal {N d e : ℕ} [NeZero N] (hodd : Odd N)
    (hd : d ∣ N) (he : e ∣ N) (hde : d * e ∣ N) (ρ : Matrix (ZMod N) (ZMod N) ℂ) :
    ∑ x ∈ Finset.univ.filter (fun x : ZMod N => d ∣ x.val),
      ∑ k ∈ Finset.univ.filter (fun k : ZMod N => e ∣ k.val),
        cyclicWigner N ρ x k =
      Matrix.trace (ρ * divProj N d * dualDivProj N e) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hepos : 0 < e := Nat.pos_of_dvd_of_pos he hN
  have hmul : e * (N / e) = N := Nat.mul_div_cancel' he
  set h := N / e
  have hhpos : 0 < h := Nat.div_pos (Nat.le_of_dvd hN he) hepos
  have hdh : d ∣ h := by
    have : e * d ∣ e * h := by rw [hmul, mul_comm]; exact hde
    exact (Nat.mul_dvd_mul_iff_left hepos).mp this
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast hhpos.ne'
  have he0 : (e : ℂ) ≠ 0 := by exact_mod_cast hepos.ne'
  have hh0C : (h : ℂ) ≠ 0 := by exact_mod_cast hhpos.ne'
  -- First compute `∑_{e ∣ k} dualCircleChar k y = if h ∣ y.val then h else 0`.
  have hksum : ∀ y : ZMod N,
      ∑ k ∈ Finset.univ.filter (fun k : ZMod N => e ∣ k.val), dualCircleChar k y =
      if h ∣ y.val then (h : ℂ) else 0 := by
    intro y
    have hreidx :
        ∑ k ∈ Finset.univ.filter (fun k : ZMod N => e ∣ k.val), dualCircleChar k y =
        ∑ s ∈ Finset.range h, expAngle ((s : ℝ) * (-(2 * π * (y.val : ℤ)) / h)) := by
      refine Finset.sum_nbij'
        (fun k => k.val / e)
        (fun s => ((e * s : ℕ) : ZMod N))
        ?_ ?_ ?_ ?_ ?_
      · intro k _; rw [Finset.mem_range]; exact Nat.div_lt_of_lt_mul (by rw [hmul]; exact k.val_lt)
      · intro s hs
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hlt : e * s < N := by
          rw [← hmul]; exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hs) hepos
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        exact dvd_mul_right e s
      · intro k hk
        rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hk).2, ZMod.natCast_zmod_val]
      · intro s hs
        have hlt : e * s < N := by
          rw [← hmul]; exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hs) hepos
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel_left s hepos]
      · intro k hk
        have hdk : e ∣ k.val := (Finset.mem_filter.mp hk).2
        have hkv : (k.val : ℝ) = (e : ℝ) * (k.val / e : ℕ) := by
          exact_mod_cast (Nat.mul_div_cancel' hdk).symm
        have hmulR : (e : ℝ) * h = N := by exact_mod_cast hmul
        rw [dualCircleChar]
        congr 1
        push_cast
        rw [hkv]
        field_simp [hN0, hh0]
        rw [← hmulR]
        ring
    rw [hreidx, sum_range_expAngle hhpos.ne' (y.val : ℤ)]
    simp only [Int.ofNat_dvd]
  -- Evaluate LHS by summing over `k` first.
  have hLHS :
      ∑ x ∈ Finset.univ.filter (fun x : ZMod N => d ∣ x.val),
        ∑ k ∈ Finset.univ.filter (fun k : ZMod N => e ∣ k.val),
          cyclicWigner N ρ x k =
      (e : ℂ)⁻¹ *
        ∑ x ∈ Finset.univ.filter (fun x : ZMod N => d ∣ x.val),
          ∑ y ∈ Finset.univ.filter (fun y : ZMod N => h ∣ y.val),
            ρ (x + halfZMod N * y) (x - halfZMod N * y) := by
    unfold cyclicWigner
    simp_rw [← Finset.mul_sum]
    have hcoeff : ∀ x : ZMod N,
        ∑ k ∈ Finset.univ.filter (fun k : ZMod N => e ∣ k.val),
          ∑ y : ZMod N, dualCircleChar k y * ρ (x + halfZMod N * y) (x - halfZMod N * y) =
        (h : ℂ) * ∑ y ∈ Finset.univ.filter (fun y : ZMod N => h ∣ y.val),
          ρ (x + halfZMod N * y) (x - halfZMod N * y) := by
      intro x
      rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_mul, hksum y]
      by_cases hy : h ∣ y.val <;> simp [hy]
    simp_rw [hcoeff, ← Finset.mul_sum, ← mul_assoc]
    congr 1
    have hmulC : (e : ℂ) * h = N := by exact_mod_cast hmul
    rw [← hmulC]
    field_simp [he0, hh0C]
  -- Evaluate RHS = Tr(ρ P_d Q_e).
  have hRHS :
      Matrix.trace (ρ * divProj N d * dualDivProj N e) =
      (e : ℂ)⁻¹ *
        ∑ m ∈ Finset.univ.filter (fun m : ZMod N => d ∣ m.val),
          ∑ n ∈ Finset.univ.filter (fun n : ZMod N => (h : ℤ) ∣ (m.val : ℤ) - n.val),
            ρ n m := by
    rw [Matrix.trace, Finset.mul_sum]
    have hdiag : ∀ n : ZMod N,
        Matrix.diag (ρ * divProj N d * dualDivProj N e) n =
        ∑ m ∈ Finset.univ.filter (fun m : ZMod N => d ∣ m.val),
          if (h : ℤ) ∣ (m.val : ℤ) - n.val then (e : ℂ)⁻¹ * ρ n m else 0 := by
      intro n
      rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single m, divProj_apply, dualDivProj_apply_of_dvd he]
      · by_cases hdm : d ∣ m.val
        · rw [ite_eq_left ⟨rfl, hdm⟩, ite_eq_left hdm, mul_one]
          by_cases hdiff : (h : ℤ) ∣ (m.val : ℤ) - n.val
          · rw [ite_eq_left hdiff, ite_eq_left hdiff, mul_comm]
          · rw [ite_eq_right hdiff, ite_eq_right hdiff, mul_zero]
        · rw [ite_eq_right (fun h' => hdm h'.2), ite_eq_right hdm, mul_zero, zero_mul]
      · intro k _ hk; rw [divProj_apply, ite_eq_right (fun h' => hk h'.1), mul_zero]
      · simp
    simp_rw [hdiag]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.sum_filter]
  rw [hLHS, hRHS]
  congr 1
  -- Bijection `(x, y) ↦ (m = x - y/2, n = x + y/2)` with inverse `(m, n) ↦ (x = (m+n)/2, y = n-m)`.
  have hprodL :
      ∑ x ∈ Finset.univ.filter (fun x : ZMod N => d ∣ x.val),
        ∑ y ∈ Finset.univ.filter (fun y : ZMod N => h ∣ y.val),
          ρ (x + halfZMod N * y) (x - halfZMod N * y) =
      ∑ p ∈ (Finset.univ.filter (fun x : ZMod N => d ∣ x.val)) ×ˢ
            (Finset.univ.filter (fun y : ZMod N => h ∣ y.val)),
        ρ (p.1 + halfZMod N * p.2) (p.1 - halfZMod N * p.2) :=
    (Finset.sum_product' _ _ _).symm
  have hprodR :
      ∑ m ∈ Finset.univ.filter (fun m : ZMod N => d ∣ m.val),
        ∑ n ∈ Finset.univ.filter (fun n : ZMod N => (h : ℤ) ∣ (m.val : ℤ) - n.val),
          ρ n m =
      ∑ q ∈ (Finset.univ.filter (fun m : ZMod N => d ∣ m.val)) ×ˢ
            (Finset.univ : Finset (ZMod N)),
        if (h : ℤ) ∣ (q.1.val : ℤ) - q.2.val then ρ q.2 q.1 else 0 := by
    symm
    rw [Finset.sum_product' (f := fun m n =>
      if (h : ℤ) ∣ (m.val : ℤ) - n.val then ρ n m else 0)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_filter]
  have hprodR' :
      ∑ q ∈ (Finset.univ.filter (fun m : ZMod N => d ∣ m.val)) ×ˢ
            (Finset.univ : Finset (ZMod N)),
        (if (h : ℤ) ∣ (q.1.val : ℤ) - q.2.val then ρ q.2 q.1 else 0) =
      ∑ q ∈ ((Finset.univ.filter (fun m : ZMod N => d ∣ m.val)) ×ˢ
            (Finset.univ : Finset (ZMod N))).filter
              (fun q => (h : ℤ) ∣ (q.1.val : ℤ) - q.2.val),
        ρ q.2 q.1 := by
    rw [Finset.sum_filter]
  rw [hprodL, hprodR, hprodR']
  have hhalf_dvd : ∀ z : ZMod N, h ∣ z.val → h ∣ (halfZMod N * z).val := by
    intro z hz
    have h2m : (2 : ZMod N) * (halfZMod N * z) = z := by
      rw [← mul_assoc, two_mul_halfZMod hodd, one_mul]
    have hdN : (N : ℤ) ∣ 2 * ((halfZMod N * z).val : ℤ) - z.val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
        Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h2m,
        sub_self]
    have hhN : (h : ℤ) ∣ (N : ℤ) := by exact_mod_cast (show h ∣ N from ⟨e, by rw [mul_comm, hmul]⟩)
    have h2h : h ∣ 2 * (halfZMod N * z).val := by
      rw [← Int.ofNat_dvd]
      have h1 := dvd_trans hhN hdN
      exact (dvd_sub_left (by exact_mod_cast hz)).mp h1
    have hhodd : Odd h := hodd.of_dvd_nat ⟨e, by rw [mul_comm, hmul]⟩
    exact hhodd.coprime_two_left.symm.dvd_of_dvd_mul_left h2h
  have hd_shift : ∀ a b : ZMod N, d ∣ b.val → (d ∣ (a + b).val ↔ d ∣ a.val) := by
    intro a b hb
    have hsub : ((((a + b).val : ℤ)) : ZMod N) = ((((a.val : ℤ) + b.val : ℤ)) : ZMod N) := by
      rw [Int.cast_natCast, Int.cast_add, Int.cast_natCast, Int.cast_natCast,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hdN : (N : ℤ) ∣ ((a + b).val : ℤ) - ((a.val : ℤ) + b.val) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
      exact sub_eq_zero.mpr hsub
    have hdZ : (d : ℤ) ∣ ((a + b).val : ℤ) - ((a.val : ℤ) + b.val) :=
      dvd_trans (by exact_mod_cast hd) hdN
    have hbZ : (d : ℤ) ∣ (b.val : ℤ) := by exact_mod_cast hb
    constructor <;> intro h' <;> rw [← Int.ofNat_dvd] at h' ⊢
    · have h1 := (dvd_sub_right h').mp hdZ
      exact (dvd_add_left hbZ).mp h1
    · exact (dvd_sub_left (dvd_add h' hbZ)).mp hdZ
  have hd_sub_shift : ∀ a b : ZMod N, d ∣ b.val → (d ∣ (a - b).val ↔ d ∣ a.val) := by
    intro a b hb
    have h := hd_shift (a - b) b hb
    rw [sub_add_cancel] at h
    exact h.symm
  have hh_sub_iff : ∀ a b : ZMod N, (h : ℤ) ∣ (a.val : ℤ) - b.val ↔ h ∣ (b - a).val := by
    intro a b
    have hsub : ((((b - a).val : ℤ)) : ZMod N) = ((((b.val : ℤ) - a.val : ℤ)) : ZMod N) := by
      rw [Int.cast_natCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hdN : (N : ℤ) ∣ ((b - a).val : ℤ) - ((b.val : ℤ) - a.val) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
      exact sub_eq_zero.mpr hsub
    have hhZ : (h : ℤ) ∣ ((b - a).val : ℤ) - ((b.val : ℤ) - a.val) :=
      dvd_trans (by exact_mod_cast (show h ∣ N from ⟨e, by rw [mul_comm, hmul]⟩)) hdN
    rw [← Int.ofNat_dvd]
    have hneg : ((h : ℤ) ∣ (a.val : ℤ) - b.val) ↔ ((h : ℤ) ∣ (b.val : ℤ) - a.val) := by
      have : (a.val : ℤ) - b.val = -((b.val : ℤ) - a.val) := by ring
      rw [this, dvd_neg]
    rw [hneg]
    exact ⟨fun h1 => (dvd_sub_left h1).mp hhZ, fun h1 => (dvd_sub_right h1).mp hhZ⟩
  refine Finset.sum_nbij'
    (fun p : ZMod N × ZMod N => (p.1 - halfZMod N * p.2, p.1 + halfZMod N * p.2))
    (fun q : ZMod N × ZMod N => (halfZMod N * (q.1 + q.2), q.2 - q.1))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter]
    have hhy : h ∣ (halfZMod N * y).val := hhalf_dvd y hp.2.2
    have hdy : d ∣ (halfZMod N * y).val := dvd_trans hdh hhy
    refine ⟨⟨⟨Finset.mem_univ _, (hd_sub_shift x _ hdy).mpr hp.1.2⟩, Finset.mem_univ _⟩, ?_⟩
    rw [hh_sub_iff]
    have hdiff : (x + halfZMod N * y) - (x - halfZMod N * y) = y := by
      have := halfZMod_add_self hodd y
      linear_combination this
    rw [hdiff]
    exact hp.2.2
  · rintro ⟨m, n⟩ hq
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter] at hq
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    have hyn : h ∣ (n - m).val := (hh_sub_iff m n).mp hq.2
    have hhy : h ∣ (halfZMod N * (n - m)).val := hhalf_dvd (n - m) hyn
    have hdy : d ∣ (halfZMod N * (n - m)).val := dvd_trans hdh hhy
    have hsum_eq : halfZMod N * (m + n) = m + halfZMod N * (n - m) := by
      calc
        halfZMod N * (m + n)
          = (halfZMod N * m + halfZMod N * m) + halfZMod N * (n - m) := by ring
        _ = m + halfZMod N * (n - m) := by rw [halfZMod_add_self hodd m]
    refine ⟨⟨Finset.mem_univ _, ?_⟩, ⟨Finset.mem_univ _, hyn⟩⟩
    rw [hsum_eq]
    exact (hd_shift m _ hdy).mpr hq.1.1.2
  · rintro ⟨x, y⟩ _
    ext
    · have := halfZMod_add_self hodd x
      linear_combination this
    · have := halfZMod_add_self hodd y
      linear_combination this
  · rintro ⟨m, n⟩ _
    ext
    · have := halfZMod_add_self hodd m
      linear_combination this
    · have := halfZMod_add_self hodd n
      linear_combination this
  · rintro ⟨x, y⟩ _
    rfl

/-- Odd-refinement transport of the discrete Wigner function:
under `J = angleIsometry N r` for odd `N` and odd `r`,
`W_{J ρ J†}(x, k) = r⁻¹ W_ρ(x / r, k mod N)` when `r ∣ x.val`, and `0` otherwise. -/
theorem cyclicWigner_odd_refinement {N r : ℕ} [NeZero N] [NeZero r]
    (hNodd : Odd N) (hrodd : Odd r) (ρ : Matrix (ZMod N) (ZMod N) ℂ)
    (x k : ZMod (r * N)) :
    let J := angleIsometry N r
    cyclicWigner (r * N) (J * ρ * Jᴴ) x k =
      if r ∣ x.val then
        (r : ℂ)⁻¹ * cyclicWigner N ρ ((x.val / r : ℕ) : ZMod N) (residueImg N r k)
      else 0 := by
  intro J
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hrNodd : Odd (r * N) := hrodd.mul hNodd
  have hentry : ∀ a b : ZMod (r * N), (J * ρ * Jᴴ) a b =
      if r ∣ a.val ∧ r ∣ b.val then
        ρ ((a.val / r : ℕ) : ZMod N) ((b.val / r : ℕ) : ZMod N)
      else 0 := by
    intro a b
    dsimp only [J]
    by_cases hab : r ∣ a.val ∧ r ∣ b.val
    · rw [ite_eq_left hab]
      set ma : ZMod N := ((a.val / r : ℕ) : ZMod N)
      set mb : ZMod N := ((b.val / r : ℕ) : ZMod N)
      have ha_img : angleImg N r ma = a := by
        dsimp [angleImg, ma]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul a.val_lt),
          Nat.mul_div_cancel' hab.1, ZMod.natCast_zmod_val]
      have hb_img : angleImg N r mb = b := by
        dsimp [angleImg, mb]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul b.val_lt),
          Nat.mul_div_cancel' hab.2, ZMod.natCast_zmod_val]
      rw [Matrix.mul_apply, Finset.sum_eq_single mb]
      · rw [Matrix.mul_apply, Finset.sum_eq_single ma]
        · rw [angleIsometry_apply, conjTranspose_apply, angleIsometry_apply,
            ite_eq_left ha_img.symm, ite_eq_left hb_img.symm, star_one, one_mul, mul_one]
        · intro m _ hm
          have hne : a ≠ angleImg N r m := fun h => hm (angleImg_inj (h.symm.trans ha_img.symm))
          rw [angleIsometry_apply, ite_eq_right hne, zero_mul]
        · simp
      · intro m _ hm
        have hne : b ≠ angleImg N r m := fun h => hm (angleImg_inj (h.symm.trans hb_img.symm))
        rw [conjTranspose_apply, angleIsometry_apply, ite_eq_right hne, star_zero, mul_zero]
      · simp
    · rw [ite_eq_right hab]
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun mb _ => ?_
      by_cases hb : b = angleImg N r mb
      · rw [Matrix.mul_apply]
        have hrb : r ∣ b.val := by rw [hb, angleImg_val]; exact dvd_mul_right r mb.val
        have hra : ¬ r ∣ a.val := fun ha => hab ⟨ha, hrb⟩
        have hzero : ∑ ma : ZMod N, angleIsometry N r a ma * ρ ma mb = 0 := by
          refine Finset.sum_eq_zero fun ma _ => ?_
          have hne : a ≠ angleImg N r ma := fun ha =>
            hra (by rw [ha, angleImg_val]; exact dvd_mul_right r ma.val)
          rw [angleIsometry_apply, ite_eq_right hne, zero_mul]
        rw [hzero, zero_mul]
      · rw [conjTranspose_apply, angleIsometry_apply, ite_eq_right hb, star_zero, mul_zero]
  -- Key divisibility: `r ∣ (x + y/2).val ∧ r ∣ (x - y/2).val ↔ r ∣ x.val ∧ r ∣ y.val`.
  have hr_sum_iff : ∀ y : ZMod (r * N),
      (r ∣ (x + halfZMod (r * N) * y).val ∧ r ∣ (x - halfZMod (r * N) * y).val) ↔
      (r ∣ x.val ∧ r ∣ y.val) := by
    intro y
    have hdiv_add : ∀ u v : ZMod (r * N), r ∣ u.val → r ∣ v.val → r ∣ (u + v).val := by
      intro u v hu hv
      have hsub :
          ((((u + v).val : ℤ)) : ZMod (r * N)) = ((((u.val : ℤ) + v.val : ℤ)) : ZMod (r * N)) := by
        rw [Int.cast_natCast, Int.cast_add, Int.cast_natCast, Int.cast_natCast,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have hdN : ((r * N : ℕ) : ℤ) ∣ ((u + v).val : ℤ) - ((u.val : ℤ) + v.val) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]; exact sub_eq_zero.mpr hsub
      have hdr : (r : ℤ) ∣ ((u + v).val : ℤ) - ((u.val : ℤ) + v.val) :=
        dvd_trans (by exact_mod_cast dvd_mul_right r N) hdN
      rw [← Int.ofNat_dvd]
      exact (dvd_sub_left (dvd_add (by exact_mod_cast hu) (by exact_mod_cast hv))).mp hdr
    have hdiv_sub : ∀ u v : ZMod (r * N), r ∣ u.val → r ∣ v.val → r ∣ (u - v).val := by
      intro u v hu hv
      have hsub :
          ((((u - v).val : ℤ)) : ZMod (r * N)) = ((((u.val : ℤ) - v.val : ℤ)) : ZMod (r * N)) := by
        rw [Int.cast_natCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have hdN : ((r * N : ℕ) : ℤ) ∣ ((u - v).val : ℤ) - ((u.val : ℤ) - v.val) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]; exact sub_eq_zero.mpr hsub
      have hdr : (r : ℤ) ∣ ((u - v).val : ℤ) - ((u.val : ℤ) - v.val) :=
        dvd_trans (by exact_mod_cast dvd_mul_right r N) hdN
      rw [← Int.ofNat_dvd]
      exact (dvd_sub_left (dvd_sub (by exact_mod_cast hu) (by exact_mod_cast hv))).mp hdr
    have hdiv_half : ∀ z : ZMod (r * N), r ∣ z.val → r ∣ (halfZMod (r * N) * z).val := by
      intro z hz
      have h2m : (2 : ZMod (r * N)) * (halfZMod (r * N) * z) = z := by
        rw [← mul_assoc, two_mul_halfZMod hrNodd, one_mul]
      have hdN : ((r * N : ℕ) : ℤ) ∣ 2 * ((halfZMod (r * N) * z).val : ℤ) - z.val := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
          Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
          h2m, sub_self]
      have h2r : r ∣ 2 * (halfZMod (r * N) * z).val := by
        rw [← Int.ofNat_dvd]
        exact (dvd_sub_left (by exact_mod_cast hz)).mp
          (dvd_trans (by exact_mod_cast dvd_mul_right r N) hdN)
      exact hrodd.coprime_two_left.symm.dvd_of_dvd_mul_left h2r
    constructor
    · rintro ⟨hp, hm⟩
      have h2x : r ∣ (2 * x).val := by
        have hsum : (x + halfZMod (r * N) * y) + (x - halfZMod (r * N) * y) = 2 * x := by ring
        rw [← hsum]; exact hdiv_add _ _ hp hm
      have hx_div : r ∣ x.val := by
        have h1 : x = halfZMod (r * N) * (2 * x) := by
          rw [← mul_assoc, mul_comm (halfZMod (r * N)) 2, two_mul_halfZMod hrNodd, one_mul]
        rw [h1]; exact hdiv_half _ h2x
      have hy_div : r ∣ y.val := by
        have hdiff : (x + halfZMod (r * N) * y) - (x - halfZMod (r * N) * y) = y := by
          have := halfZMod_add_self hrNodd y; linear_combination this
        rw [← hdiff]; exact hdiv_sub _ _ hp hm
      exact ⟨hx_div, hy_div⟩
    · rintro ⟨hx, hy⟩
      have hhy := hdiv_half y hy
      exact ⟨hdiv_add _ _ hx hhy, hdiv_sub _ _ hx hhy⟩
  unfold cyclicWigner
  by_cases hrx : r ∣ x.val
  · rw [ite_eq_left hrx]
    have hscale : ((r * N : ℕ) : ℂ)⁻¹ = (r : ℂ)⁻¹ * (N : ℂ)⁻¹ := by
      rw [Nat.cast_mul, mul_inv]
    rw [hscale, mul_assoc]
    congr 1
    congr 1
    have hfilt :
        ∑ y : ZMod (r * N),
          dualCircleChar k y * (J * ρ * Jᴴ) (x + halfZMod (r * N) * y) (x - halfZMod (r * N) * y) =
        ∑ y ∈ Finset.univ.filter (fun y : ZMod (r * N) => r ∣ y.val),
          dualCircleChar k y *
            ρ (((x + halfZMod (r * N) * y).val / r : ℕ) : ZMod N)
              (((x - halfZMod (r * N) * y).val / r : ℕ) : ZMod N) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hentry]
      by_cases hry : r ∣ y.val
      · have hboth := (hr_sum_iff y).mpr ⟨hrx, hry⟩
        rw [ite_eq_left hboth, ite_eq_left hry]
      · have hnot : ¬ (r ∣ (x + halfZMod (r * N) * y).val ∧
            r ∣ (x - halfZMod (r * N) * y).val) := fun h => hry ((hr_sum_iff y).mp h).2
        rw [ite_eq_right hnot, ite_eq_right hry, mul_zero]
    rw [hfilt]
    refine Finset.sum_nbij'
      (fun y => ((y.val / r : ℕ) : ZMod N))
      (fun y₀ => angleImg N r y₀)
      ?_ ?_ ?_ ?_ ?_
    · intro y _; exact Finset.mem_univ _
    · intro y₀ _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [angleImg_val]; exact dvd_mul_right r y₀.val⟩
    · intro y hy
      have hry : r ∣ y.val := (Finset.mem_filter.mp hy).2
      dsimp [angleImg]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul y.val_lt),
        Nat.mul_div_cancel' hry, ZMod.natCast_zmod_val]
    · intro y₀ _
      rw [angleImg_val, Nat.mul_div_cancel_left _ hr, ZMod.natCast_zmod_val]
    · intro y hy
      have hry : r ∣ y.val := (Finset.mem_filter.mp hy).2
      set x₀ : ZMod N := ((x.val / r : ℕ) : ZMod N)
      set y₀ : ZMod N := ((y.val / r : ℕ) : ZMod N)
      have hx_img : angleImg N r x₀ = x := by
        dsimp [angleImg, x₀]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul x.val_lt),
          Nat.mul_div_cancel' hrx, ZMod.natCast_zmod_val]
      have hy_img : angleImg N r y₀ = y := by
        dsimp [angleImg, y₀]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul y.val_lt),
          Nat.mul_div_cancel' hry, ZMod.natCast_zmod_val]
      have hchar : dualCircleChar k y = dualCircleChar (residueImg N r k) y₀ := by
        rw [← hy_img]
        exact character_refinement y₀ k
      have hhom : ∀ a b : ZMod N, angleImg N r (a + b) = angleImg N r a + angleImg N r b := by
        intro a b
        dsimp [angleImg]
        have hadd : (((a + b).val : ℤ) : ZMod N) = (((a.val + b.val : ℕ) : ℤ) : ZMod N) := by
          push_cast; simp
        have hdN : (N : ℤ) ∣ ((a + b).val : ℤ) - (a.val + b.val : ℕ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]; exact sub_eq_zero.mpr hadd
        have hdrN : ((r * N : ℕ) : ℤ) ∣
            ((r * (a + b).val : ℕ) : ℤ) - ((r * a.val + r * b.val : ℕ) : ℤ) := by
          rcases hdN with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          push_cast at hq ⊢
          nlinarith
        have heqZ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (r * N)).mpr hdrN
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_eq_zero, Nat.cast_add] at heqZ
        exact heqZ
      have hhom_sub : ∀ a b : ZMod N, angleImg N r (a - b) = angleImg N r a - angleImg N r b := by
        intro a b
        have := hhom (a - b) b
        rw [sub_add_cancel] at this
        exact eq_sub_of_add_eq this.symm
      have hhalf_img : angleImg N r (halfZMod N * y₀) = halfZMod (r * N) * y := by
        have h2 : (2 : ZMod (r * N)) * angleImg N r (halfZMod N * y₀) =
            (2 : ZMod (r * N)) * (halfZMod (r * N) * y) := by
          rw [← mul_assoc, two_mul_halfZMod hrNodd, one_mul, ← hy_img, two_mul,
            ← hhom, halfZMod_add_self hNodd]
        calc
          angleImg N r (halfZMod N * y₀)
            = halfZMod (r * N) * ((2 : ZMod (r * N)) * angleImg N r (halfZMod N * y₀)) := by
              rw [← mul_assoc, mul_comm (halfZMod (r * N)) 2, two_mul_halfZMod hrNodd, one_mul]
          _ = halfZMod (r * N) * ((2 : ZMod (r * N)) * (halfZMod (r * N) * y)) := by rw [h2]
          _ = halfZMod (r * N) * y := by
              rw [← mul_assoc, mul_comm (halfZMod (r * N)) 2, two_mul_halfZMod hrNodd, one_mul]
      have hplus : (((x + halfZMod (r * N) * y).val / r : ℕ) : ZMod N) = x₀ + halfZMod N * y₀ := by
        have h := hhom x₀ (halfZMod N * y₀)
        rw [hx_img, hhalf_img] at h
        rw [← h, angleImg_val, Nat.mul_div_cancel_left _ hr, ZMod.natCast_zmod_val]
      have hminus : (((x - halfZMod (r * N) * y).val / r : ℕ) : ZMod N) = x₀ - halfZMod N * y₀ := by
        have h := hhom_sub x₀ (halfZMod N * y₀)
        rw [hx_img, hhalf_img] at h
        rw [← h, angleImg_val, Nat.mul_div_cancel_left _ hr, ZMod.natCast_zmod_val]
      rw [hchar, hplus, hminus]
  · rw [ite_eq_right hrx]
    have hzero : ∑ y : ZMod (r * N),
        dualCircleChar k y *
          (J * ρ * Jᴴ) (x + halfZMod (r * N) * y) (x - halfZMod (r * N) * y) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      have hnot : ¬ (r ∣ (x + halfZMod (r * N) * y).val ∧
          r ∣ (x - halfZMod (r * N) * y).val) := fun h => hrx ((hr_sum_iff y).mp h).1
      rw [hentry, ite_eq_right hnot, mul_zero]
    rw [hzero, mul_zero]

/-- Consequence of odd-refinement Wigner transport: the total L1 mass (and hence the
discrete Wigner negativity `(∑ |W_ρ| - 1)/2`) is strictly invariant under odd refinement. -/
theorem cyclicWigner_odd_refinement_norm_sum {N r : ℕ} [NeZero N] [NeZero r]
    (hNodd : Odd N) (hrodd : Odd r) (ρ : Matrix (ZMod N) (ZMod N) ℂ) :
    let J := angleIsometry N r
    ∑ x : ZMod (r * N), ∑ k : ZMod (r * N), ‖cyclicWigner (r * N) (J * ρ * Jᴴ) x k‖ =
      ∑ x₀ : ZMod N, ∑ k₀ : ZMod N, ‖cyclicWigner N ρ x₀ k₀‖ := by
  intro J
  dsimp only [J]
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  simp_rw [cyclicWigner_odd_refinement hNodd hrodd ρ]
  have houter :
      ∑ x : ZMod (r * N), ∑ k : ZMod (r * N),
        ‖if r ∣ x.val then
          (r : ℂ)⁻¹ * cyclicWigner N ρ ((x.val / r : ℕ) : ZMod N) (residueImg N r k)
        else 0‖ =
      ∑ x ∈ Finset.univ.filter (fun x : ZMod (r * N) => r ∣ x.val),
        ∑ k : ZMod (r * N),
          (r : ℝ)⁻¹ * ‖cyclicWigner N ρ ((x.val / r : ℕ) : ZMod N) (residueImg N r k)‖ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hrx : r ∣ x.val
    · rw [ite_eq_left hrx]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ite_eq_left hrx, norm_mul, norm_inv, Complex.norm_natCast]
    · rw [ite_eq_right hrx]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [ite_eq_right hrx, norm_zero]
  rw [houter]
  -- Reindex outer sum `x` (divisible by `r`) by `x₀ : ZMod N`.
  refine Finset.sum_nbij'
    (fun x => ((x.val / r : ℕ) : ZMod N))
    (fun x₀ => angleImg N r x₀)
    ?_ ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_univ _
  · intro x₀ _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [angleImg_val]; exact dvd_mul_right r x₀.val⟩
  · intro x hx
    have hrx : r ∣ x.val := (Finset.mem_filter.mp hx).2
    dsimp [angleImg]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul x.val_lt),
      Nat.mul_div_cancel' hrx, ZMod.natCast_zmod_val]
  · intro x₀ _
    rw [angleImg_val, Nat.mul_div_cancel_left _ hr, ZMod.natCast_zmod_val]
  · intro x _
    -- Partition inner sum over `k : ZMod (r*N)` by fibers of `residueImg N r k = k₀`.
    set x₀ : ZMod N := ((x.val / r : ℕ) : ZMod N)
    rw [← Finset.mul_sum]
    have hfib :
        ∑ k : ZMod (r * N), ‖cyclicWigner N ρ x₀ (residueImg N r k)‖ =
        ∑ k₀ : ZMod N,
          ∑ _k ∈ Finset.univ.filter (fun k : ZMod (r * N) => residueImg N r k = k₀),
            ‖cyclicWigner N ρ x₀ k₀‖ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := residueImg N r) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun k₀ _ => Finset.sum_congr rfl fun k hk => ?_
      rw [(Finset.mem_filter.mp hk).2]
    rw [hfib]
    have hcard : ∀ k₀ : ZMod N,
        (Finset.univ.filter (fun k : ZMod (r * N) => residueImg N r k = k₀)).card =
          (Finset.range r).card := by
      intro k₀
      refine Finset.card_bij
        (fun k _ => k.val / N)
        ?_ ?_ ?_
      · intro k _
        rw [Finset.mem_range]
        exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.val_lt (mul_comm r N))
      · intro k₁ hk₁ k₂ hk₂ hdiv
        have h1 : residueImg N r k₁ = k₀ := (Finset.mem_filter.mp hk₁).2
        have h2 : residueImg N r k₂ = k₀ := (Finset.mem_filter.mp hk₂).2
        have hm1 : k₁.val % N = k₀.val := by
          have hv := congrArg ZMod.val h1; dsimp [residueImg] at hv; rwa [ZMod.val_natCast] at hv
        have hm2 : k₂.val % N = k₀.val := by
          have hv := congrArg ZMod.val h2; dsimp [residueImg] at hv; rwa [ZMod.val_natCast] at hv
        apply ZMod.val_injective (r * N)
        have hdiv' : k₁.val / N = k₂.val / N := hdiv
        rw [← Nat.div_add_mod k₁.val N, ← Nat.div_add_mod k₂.val N, hdiv', hm1, hm2]
      · intro q hq
        have hlt : q * N + k₀.val < r * N := by
          have hq' : q + 1 ≤ r := Nat.succ_le_of_lt (Finset.mem_range.mp hq)
          have hk' : k₀.val < N := k₀.val_lt
          nlinarith
        refine ⟨((q * N + k₀.val : ℕ) : ZMod (r * N)), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          dsimp [residueImg]
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          push_cast
          rw [ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
        · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, mul_comm q N,
            Nat.mul_add_div (Nat.pos_of_ne_zero (NeZero.ne N)),
            Nat.div_eq_of_lt k₀.val_lt, add_zero]
    simp_rw [Finset.sum_const, hcard, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
      inv_mul_cancel_left₀ hrR]

end

end DoubleSpacetimeTheory.ArithmeticContextuality
