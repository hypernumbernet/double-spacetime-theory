import DoubleSpacetimeTheory.Discrete.Refinement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Order.Filter.AtTopBot.Basic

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

/-! ### Theorem 6.11: Sharp two-point attainment and asymptotic trade-off limit -/

/-- The worst-case error `W = min(1, L/M)` is attained by the two-point law placing mass
`p = min(1, L/M)` at `M` and `1 - p` at `0`. -/
theorem two_point_law_attains_bound {M : ℕ} (hM : 0 < M) {L : ℝ} (hL : 0 ≤ L) :
    let p := min 1 (L / M)
    0 ≤ p ∧ p ≤ 1 ∧ (1 - p) + p = 1 ∧
    (0 : ℝ) * (1 - p) + (M : ℝ) * p ≤ L ∧
    p = min 1 (L / M) := by
  intro p
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨le_min zero_le_one (div_nonneg hL hMpos.le), min_le_left _ _, by ring, ?_, rfl⟩
  have hle : p ≤ L / M := min_le_right _ _
  have hmul : (M : ℝ) * p ≤ (M : ℝ) * (L / M) := mul_le_mul_of_nonneg_left hle hMpos.le
  rw [mul_div_cancel₀ L hMpos.ne'] at hmul
  linarith

/-- `oddLCM B` grows unboundedly as `B → ∞`. -/
theorem oddLCM_tendsto_atTop : Filter.Tendsto oddLCM Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro n
  refine ⟨2 * n + 1, fun B hB => ?_⟩
  have hodd : Odd (2 * n + 1) := ⟨n, rfl⟩
  have hdvd : 2 * n + 1 ∣ oddLCM B := odd_dvd_stage hodd hB
  have hpos : 0 < oddLCM B := by
    have := Nat.odd_iff.mp (oddLCM_odd B); omega
  have hle := Nat.le_of_dvd hpos hdvd
  omega

/-- Asymptotic trade-off at matched stages `K = B` (Eq. `eq:matched-product`):
`lim_{B → ∞} C_B · W_{B, s O_B}(L)^2 = 8 R L^2 / (c π^2 s^2)`. -/
theorem matched_ceiling_error_product_tendsto {R c L : ℝ} (hs : s = 1 ∨ s = 2)
    (hc : 0 < c) (hL : 0 < L) :
    let C (B : ℕ) : ℝ := 2 * R / (c * Real.sin (Real.pi / (2 * (oddLCM B : ℝ))) ^ 2)
    let W (B : ℕ) : ℝ := min 1 (L / ((s : ℝ) * (oddLCM B : ℝ)))
    Filter.Tendsto (fun B => C B * W B ^ 2) Filter.atTop
      (nhds (8 * R * L ^ 2 / (c * Real.pi ^ 2 * (s : ℝ) ^ 2))) := by
  intro C W
  have hs_pos : (0 : ℝ) < s := by rcases hs with rfl | rfl <;> norm_num
  have hodd_R : Filter.Tendsto (fun B : ℕ => (oddLCM B : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp oddLCM_tendsto_atTop
  -- `x_B = π / (2 O_B) → 0` and `x_B > 0` for all `B`.
  have hx_tend : Filter.Tendsto (fun B : ℕ => Real.pi / (2 * (oddLCM B : ℝ)))
      Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun B : ℕ => 2 * (oddLCM B : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) hodd_R
    exact tendsto_const_nhds.div_atTop h2
  -- `sin(x) / x → 1` as `x → 0` (from derivative of `sin` at `0`).
  have hsin_div : Filter.Tendsto (fun x : ℝ => Real.sin x / x) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have hderiv := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    simpa [Real.sin_zero, Real.cos_zero, smul_eq_mul, div_eq_inv_mul] using hderiv
  have hx_ne : ∀ B : ℕ, Real.pi / (2 * (oddLCM B : ℝ)) ≠ 0 := by
    intro B
    have hpos : 0 < oddLCM B := by have := Nat.odd_iff.mp (oddLCM_odd B); omega
    have hposR : (0 : ℝ) < oddLCM B := by exact_mod_cast hpos
    positivity
  have hsin_tend : Filter.Tendsto
      (fun B : ℕ => Real.sin (Real.pi / (2 * (oddLCM B : ℝ))) /
        (Real.pi / (2 * (oddLCM B : ℝ))))
      Filter.atTop (nhds 1) := by
    refine hsin_div.comp ?_
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hx_tend, Filter.Eventually.of_forall fun B => Set.mem_compl_singleton_iff.mpr (hx_ne B)⟩
  -- For sufficiently large `B`, `W B = L / (s * oddLCM B)`.
  have hev_W : ∀ᶠ B in Filter.atTop, W B = L / ((s : ℝ) * (oddLCM B : ℝ)) := by
    have hgt : ∀ᶠ B in Filter.atTop, L / s ≤ (oddLCM B : ℝ) :=
      hodd_R.eventually_ge_atTop (L / s)
    refine hgt.mono fun B hB => ?_
    have hpos : 0 < oddLCM B := by have := Nat.odd_iff.mp (oddLCM_odd B); omega
    have hposR : (0 : ℝ) < oddLCM B := by exact_mod_cast hpos
    have hle1 : L / ((s : ℝ) * (oddLCM B : ℝ)) ≤ 1 := by
      rw [div_le_one (mul_pos hs_pos hposR)]
      have := (div_le_iff₀ hs_pos).mp hB
      linarith
    exact min_eq_right hle1
  have hrew : ∀ᶠ B in Filter.atTop,
      C B * W B ^ 2 =
      (8 * R * L ^ 2 / (c * Real.pi ^ 2 * (s : ℝ) ^ 2)) /
        (Real.sin (Real.pi / (2 * (oddLCM B : ℝ))) /
          (Real.pi / (2 * (oddLCM B : ℝ)))) ^ 2 := by
    refine hev_W.mono fun B hW => ?_
    have hpos : 0 < oddLCM B := by have := Nat.odd_iff.mp (oddLCM_odd B); omega
    have hposR : (0 : ℝ) < oddLCM B := by exact_mod_cast hpos
    have hx_pos : 0 < Real.pi / (2 * (oddLCM B : ℝ)) := by positivity
    have hx_lt : Real.pi / (2 * (oddLCM B : ℝ)) < Real.pi := by
      have hge1 : (1 : ℝ) ≤ oddLCM B := by exact_mod_cast hpos
      have : Real.pi / (2 * (oddLCM B : ℝ)) ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [Real.pi_pos]
      linarith [Real.pi_pos]
    have hsin_ne : Real.sin (Real.pi / (2 * (oddLCM B : ℝ))) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hx_pos hx_lt).ne'
    dsimp [C]
    rw [hW]
    field_simp [hc.ne', hs_pos.ne', hposR.ne', Real.pi_ne_zero, hsin_ne]
    ring
  have hlim : Filter.Tendsto
      (fun B : ℕ => (8 * R * L ^ 2 / (c * Real.pi ^ 2 * (s : ℝ) ^ 2)) /
        (Real.sin (Real.pi / (2 * (oddLCM B : ℝ))) /
          (Real.pi / (2 * (oddLCM B : ℝ)))) ^ 2)
      Filter.atTop (nhds (8 * R * L ^ 2 / (c * Real.pi ^ 2 * (s : ℝ) ^ 2))) := by
    have hsq := hsin_tend.pow 2
    rw [one_pow] at hsq
    have hdiv := Filter.Tendsto.div
      (tendsto_const_nhds (x := 8 * R * L ^ 2 / (c * Real.pi ^ 2 * (s : ℝ) ^ 2)))
      hsq one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  exact hlim.congr' (hrew.mono fun _ h => h.symm)

end DoubleSpacetimeTheory.Resolution
