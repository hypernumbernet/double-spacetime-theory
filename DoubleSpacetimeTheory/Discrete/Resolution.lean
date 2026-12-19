import DoubleSpacetimeTheory.Discrete.Lattice
import Mathlib.Algebra.GCDMonoid.Finset

/-!
# Null sites and refinement of one dual circle

Angles are measured in turns. We clear denominators on canonical labels
`0 ≤ m < N`, so the two null angles are exactly 1/4 and 3/4. Unlike the
occupied-site floor `deltaN`, these tests concern the grid *before* deletion.
-/

namespace DoubleSpacetimeTheory.Resolution

def HasNull (N : ℕ) : Prop :=
  ∃ m < N, 4 * m = N ∨ 4 * m = 3 * N

def HalfHasNull (N : ℕ) : Prop :=
  ∃ m < N, 4 * m + 2 = N ∨ 4 * m + 2 = 3 * N

theorem null_iff {N : ℕ} (hN : 0 < N) : HasNull N ↔ 4 ∣ N := by
  constructor
  · rintro ⟨m, _, h⟩
    omega
  · intro h
    exact ⟨N / 4, by omega, Or.inl (by omega)⟩

theorem half_null_iff (N : ℕ) : HalfHasNull N ↔ N % 4 = 2 := by
  constructor
  · rintro ⟨m, _, h⟩
    omega
  · intro h
    exact ⟨N / 4, by omega, Or.inl (by omega)⟩

theorem angle_image_lt {r m N : ℕ} (hr : 0 < r) (hm : m < N) :
    r * m < r * N := Nat.mul_lt_mul_of_pos_left hm hr

theorem angle_image_comp (s r m : ℕ) : s * (r * m) = (s * r) * m :=
  (Nat.mul_assoc s r m).symm

/-- For even ratios no old half-shifted site survives, not even a single one. -/
theorem half_image_iff {N m r : ℕ} (hm : m < N) :
    (∃ j < r * N, 2 * j + 1 = r * (2 * m + 1)) ↔ Odd r := by
  constructor
  · rintro ⟨j, _, hj⟩
    rw [Nat.odd_iff]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_one, Nat.mul_comm r 2,
      Nat.mul_assoc] at hj
    omega
  · rintro ⟨k, rfl⟩
    refine ⟨(2 * k + 1) * m + k, ?_, by ring⟩
    have h := Nat.mul_le_mul_left (2 * k + 1) hm
    rw [Nat.mul_succ] at h
    omega

/-- The odd LCM can equivalently be taken over all odd positive integers ≤ B. -/
def oddLCM (B : ℕ) : ℕ :=
  ((Finset.Icc 1 B).filter (fun k => k % 2 = 1)).lcm id

def fullLCM (B : ℕ) : ℕ := (Finset.Icc 1 B).lcm id

theorem full_mono {B C : ℕ} (h : B ≤ C) : fullLCM B ∣ fullLCM C :=
  Finset.lcm_mono (Finset.Icc_subset_Icc le_rfl h)

theorem odd_mono {B C : ℕ} (h : B ≤ C) : oddLCM B ∣ oddLCM C :=
  Finset.lcm_mono (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl h))

theorem doubled_mono {B C : ℕ} (h : B ≤ C) : 2 * oddLCM B ∣ 2 * oddLCM C :=
  Nat.mul_dvd_mul_left _ (odd_mono h)

theorem full_null_iff (B : ℕ) : HasNull (fullLCM B) ↔ 4 ≤ B := by
  have hpos : 0 < fullLCM B := by
    rw [Nat.pos_iff_ne_zero, fullLCM, Ne, Finset.lcm_eq_zero_iff]
    simp
  rw [null_iff hpos]
  constructor
  · intro h
    by_contra! hB
    have hs : fullLCM B ∣ 6 := by
      apply Finset.lcm_dvd
      intro k hk
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hk
      have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    exact (by decide : ¬ 4 ∣ 6) (dvd_trans h hs)
  · intro h
    exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by decide, h⟩)

private theorem lcm_odd (s : Finset ℕ) (hs : ∀ k ∈ s, Odd k) : Odd (s.lcm id) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.lcm_insert]
    have ha := hs a (Finset.mem_insert_self a s)
    have ht := ih (fun k hk => hs k (Finset.mem_insert_of_mem hk))
    exact (ha.mul ht).of_dvd_nat (lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))

theorem oddLCM_odd (B : ℕ) : Odd (oddLCM B) :=
  lcm_odd _ fun _ hk => Nat.odd_iff.mpr (Finset.mem_filter.mp hk).2

theorem admissible_branches (B : ℕ) :
    ¬HasNull (oddLCM B) ∧ ¬HasNull (2 * oddLCM B) := by
  have h := Nat.odd_iff.mp (oddLCM_odd B)
  rw [null_iff (by omega : 0 < oddLCM B), null_iff (by omega : 0 < 2 * oddLCM B)]
  omega

/-- Only the part of the truncation modulus supported by N is available. -/
def available (N B : ℕ) : ℕ := Nat.gcd N (fullLCM B)

theorem supported_dvd {N B d : ℕ} (hd : d ∣ N) (hp : 0 < d) (hb : d ≤ B) :
    d ∣ available N B :=
  Nat.dvd_gcd hd (Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hp, hb⟩))

theorem matched_branches {B : ℕ} (hb : 2 ≤ B) :
    available (oddLCM B) B = oddLCM B ∧
    available (2 * oddLCM B) B = 2 * oddLCM B := by
  have ho : oddLCM B ∣ fullLCM B := Finset.lcm_mono (Finset.filter_subset _ _)
  have h2 : 2 ∣ fullLCM B :=
    Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by decide, hb⟩)
  have he := (oddLCM_odd B).coprime_two_left.mul_dvd_of_dvd_of_dvd h2 ho
  exact ⟨Nat.dvd_antisymm (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd (dvd_refl _) ho),
    Nat.dvd_antisymm (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd (dvd_refl _) he)⟩

theorem nonzero_distance {N B j : ℕ} (hj : 0 < j) (hlt : j < N)
    (hd : available N B ∣ j) : available N B ≤ min j (N - j) :=
  le_min (Nat.le_of_dvd hj hd) (Nat.le_of_dvd (Nat.sub_pos_of_lt hlt)
    (Nat.dvd_sub (Nat.gcd_dvd_left N (fullLCM B)) hd))

/-- Fixed-label predicates pull back along the quotient without any coprimality. -/
theorem residue_pullback {N d : ℕ} (hd : d ∣ N) (j : ℕ) :
    d ∣ j % N ↔ d ∣ j := Nat.dvd_mod_iff hd

/-- In contrast, a fine predicate can become weaker on the old angles. -/
theorem angle_pullback {d : ℕ} (hd : 0 < d) (r m : ℕ) :
    d ∣ r * m ↔ d / d.gcd r ∣ m := by
  have hg := Nat.gcd_pos_of_pos_left r hd
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have he : d.gcd r * (d / d.gcd r) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d r)
  have hf : d.gcd r * (r / d.gcd r) = r := Nat.mul_div_cancel' (Nat.gcd_dvd_right d r)
  have hi := Nat.mul_dvd_mul_iff_left (b := d / d.gcd r) (c := r / d.gcd r * m) hg
  rw [he, ← Nat.mul_assoc, hf] at hi
  exact hi.trans ⟨hc.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩

theorem fixed_predicate_iff {N d : ℕ} (hN : 0 < N) (hd : d ∣ N) (r : ℕ) :
    (∀ m < N, d ∣ r * m ↔ d ∣ m) ↔ d.Coprime r := by
  have hp := Nat.pos_of_dvd_of_pos hd hN
  constructor
  · intro h
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hn
    have hg := Nat.gcd_pos_of_pos_left r hp
    have hlt := Nat.div_lt_self hp (by omega : 1 < d.gcd r)
    have hm := hlt.trans_le (Nat.le_of_dvd hN hd)
    have hdiv := (h _ hm).mp ((angle_pullback hp r _).mpr (dvd_refl _))
    exact (Nat.not_le_of_gt hlt) (Nat.le_of_dvd (Nat.div_pos
      (Nat.le_of_dvd hp (Nat.gcd_dvd_left d r)) hg) hdiv)
  · intro hc m _
    exact ⟨hc.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩

theorem scaled_predicate {r : ℕ} (hr : 0 < r) (d m : ℕ) :
    r * d ∣ r * m ↔ d ∣ m := Nat.mul_dvd_mul_iff_left hr

end DoubleSpacetimeTheory.Resolution
