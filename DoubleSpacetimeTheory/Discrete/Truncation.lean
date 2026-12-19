import DoubleSpacetimeTheory.Discrete.Refinement

/-! Problem 4 of `dst-extended-quantum-logic.tex`. The integer target is
observed by reduction, not by preserving the angle. The moment inequalities
are homogeneous, so the finite weights need not be normalized. -/

namespace DoubleSpacetimeTheory.Resolution

/-- A coarse power of two suffices: we will cancel it against an odd LCM. -/
private theorem full_dvd_pow_two_mul_odd (B : ℕ) :
    fullLCM B ∣ 2 ^ B * oddLCM B := by
  have aux (t : ℕ) (ht : t ≤ B) (k : ℕ) (hk : 0 < k) (hkt : k ≤ t) :
      k ∣ 2 ^ t * oddLCM B := by
    induction t generalizing k with
    | zero => omega
    | succ t ih =>
      by_cases ho : Odd k
      · exact dvd_mul_of_dvd_right (odd_dvd_stage ho (hkt.trans ht)) _
      rw [Nat.odd_iff] at ho
      have h := Nat.mul_dvd_mul_left 2 (ih (by omega) (k / 2) (by omega) (by omega))
      rw [show 2 * (k / 2) = k by omega, ← mul_assoc, ← pow_succ'] at h
      exact h
  apply Finset.lcm_dvd
  intro k hk
  exact aux B le_rfl k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2

/-- The smaller stage controls all odd tests; `s = 1` or `2` controls parity. -/
theorem available_stages {s B K : ℕ} (hs : s ∣ 2) (hb : 2 ≤ B) (hk : 2 ≤ K) :
    available (s * oddLCM K) B = s * oddLCM (min B K) := by
  have hi : 2 ≤ min B K := le_min hb hk
  apply Nat.dvd_antisymm
  · rcases le_total K B with h | h
    · rw [min_eq_right h]
      exact Nat.gcd_dvd_left _ _
    rw [min_eq_left h]
    have hd := dvd_trans (full_dvd_pow_two_mul_odd B)
      (dvd_mul_left (2 ^ B * oddLCM B) s)
    refine dvd_trans (Nat.gcd_dvd_gcd_of_dvd_right _ hd) ?_
    rw [Nat.gcd_mul_left, Nat.gcd_comm (oddLCM K),
      ((oddLCM_odd K).coprime_two_left.pow_left B).gcd_mul_left_cancel,
      Nat.gcd_eq_left (odd_mono h)]
  · apply Nat.dvd_gcd (Nat.mul_dvd_mul_left s (odd_mono (min_le_right B K)))
    have h := Nat.gcd_dvd_right (2 * oddLCM (min B K)) (fullLCM (min B K))
    rw [← available, (matched_branches hi).2] at h
    exact dvd_trans (Nat.mul_dvd_mul hs (dvd_refl _))
      (dvd_trans h (full_mono (min_le_left B K)))

theorem branch_gaps (K : ℕ) :
    deltaN (oddLCM K) = Real.pi / (2 * oddLCM K) ∧
    deltaN (2 * oddLCM K) = Real.pi / (2 * oddLCM K) := by
  have h := Nat.odd_iff.mp (oddLCM_odd K)
  constructor
  · exact delta_other (by omega) (by omega)
  · rw [delta_two_mod_four (by omega) (by omega)]
    push_cast
    rfl

/-- Signed-label version of `residue_pullback`. -/
theorem integer_pullback {N d : ℕ} (hd : d ∣ N) (x : ℤ) :
    (d : ℤ) ∣ x % N ↔ (d : ℤ) ∣ x := by
  rw [Int.emod_def]
  exact dvd_sub_left (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) _)

/-- Partition the weight of a wrong integer answer into finite false
positives and nonzero integers observed as zero. -/
theorem error_split {N d : ℕ} (hd : d ∣ N) (x : ℤ) (w : ℝ) :
    (if x ≠ 0 ∧ (d : ℤ) ∣ x then w else 0) =
    (if x % N ≠ 0 ∧ (d : ℤ) ∣ x % N then w else 0) +
    (if x ≠ 0 ∧ (N : ℤ) ∣ x then w else 0) := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hn : (N : ℤ) ∣ x
  · have h := dvd_trans (Int.natCast_dvd_natCast.mpr hd) hn
    simp [hx, hn, h, Int.emod_eq_zero_of_dvd hn]
  · have hr : x % N ≠ 0 := mt Int.dvd_iff_emod_eq_zero.mpr hn
    simp [hx, hn, hr, integer_pullback hd]

private theorem weighted_bound {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (p : ι → Prop) [DecidablePred p]
    (d : ℕ) (dist : ι → ℕ) (h : ∀ i ∈ S, p i → d ≤ dist i) :
    (d : ℝ) * (∑ i ∈ S, if p i then w i else 0) ≤
      ∑ i ∈ S, (dist i : ℝ) * w i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  split
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h i hi ‹p i›) (hw i hi)
  · rw [mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (hw i hi)

theorem integer_moment_bound (d : ℕ) (S : Finset ℤ) (w : ℤ → ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x) :
    (d : ℝ) * (∑ x ∈ S, if x ≠ 0 ∧ (d : ℤ) ∣ x then w x else 0) ≤
      ∑ x ∈ S, (x.natAbs : ℝ) * w x := by
  apply weighted_bound S w hw (fun x => x ≠ 0 ∧ (d : ℤ) ∣ x) d Int.natAbs
  rintro x _ ⟨hx, hd⟩
  apply Nat.le_of_dvd (Int.natAbs_pos.mpr hx)
  simpa using Int.natAbs_dvd_natAbs.mpr hd

theorem finite_markov_bound (N B : ℕ) (w : ℕ → ℝ) (hw : ∀ j < N, 0 ≤ w j) :
    (available N B : ℝ) *
      (∑ j ∈ Finset.range N, if j ≠ 0 ∧ available N B ∣ j then w j else 0) ≤
      ∑ j ∈ Finset.range N, (min j (N - j) : ℕ) * w j := by
  apply weighted_bound _ w (fun j hj => hw j (Finset.mem_range.mp hj))
    (fun j => j ≠ 0 ∧ available N B ∣ j) (available N B) (fun j => min j (N - j))
  rintro j hj ⟨h0, hd⟩
  exact nonzero_distance (Nat.pos_of_ne_zero h0) (Finset.mem_range.mp hj) hd

end DoubleSpacetimeTheory.Resolution
