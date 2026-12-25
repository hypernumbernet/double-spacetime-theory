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

/-! ### Full-grid cosine floor and polarity counts when `4 ∤ N` -/

open Real

/-- On a null-free ordinary grid (`4 ∤ N`), every lattice site `m` satisfies
`|cos (2π m / N)| ≥ sin δ_N`. -/
theorem cos_site_floor {N : ℕ} (hN : 0 < N) (h4 : ¬ 4 ∣ N) (m : ℕ) :
    Real.sin (deltaN N) ≤ |Real.cos (2 * Real.pi * m / N)| := by
  have hcos_mod :
      Real.cos (2 * Real.pi * m / N) = Real.cos (2 * Real.pi * ((m % N : ℕ) : ℝ) / N) := by
    have hdiv : (m : ℝ) = ((m % N : ℕ) : ℝ) + (N : ℝ) * ((m / N : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div m N).symm
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have harg : 2 * Real.pi * m / N =
        2 * Real.pi * ((m % N : ℕ) : ℝ) / N + ((m / N : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [hdiv]
      field_simp [hN0]
    rw [harg, Real.cos_add_nat_mul_two_pi]
  rw [hcos_mod]
  set r := m % N
  have hr : r < N := Nat.mod_lt m hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hgap :
      (if N % 4 = 2 then (2 : ℝ) else 1) * Real.pi / (2 * N) = deltaN N := by
    by_cases h2 : N % 4 = 2
    · rw [ite_eq_left h2, delta_two_mod_four h4 h2]
      ring
    · rw [ite_eq_right h2, delta_other h4 h2]
      ring
  have hdist_step : ∀ k : ℤ, (k = 0 ∨ k = 1) →
      (if N % 4 = 2 then (2 : ℝ) else 1) ≤ |4 * (r : ℝ) - (2 * k + 1) * N| := by
    intro k hk
    have hInt :
        (if N % 4 = 2 then (2 : ℤ) else 1) ≤ |4 * (r : ℤ) - (2 * k + 1) * (N : ℤ)| := by
      rw [le_abs]
      rcases hk with rfl | rfl <;> split_ifs <;> omega
    by_cases h2 : N % 4 = 2
    · rw [ite_eq_left h2] at hInt ⊢
      have hcast : ((2 : ℤ) : ℝ) ≤ ((|4 * (r : ℤ) - (2 * k + 1) * (N : ℤ)| : ℤ) : ℝ) := by
        exact_mod_cast hInt
      simpa using hcast
    · rw [ite_eq_right h2] at hInt ⊢
      have hcast : ((1 : ℤ) : ℝ) ≤ ((|4 * (r : ℤ) - (2 * k + 1) * (N : ℤ)| : ℤ) : ℝ) := by
        exact_mod_cast hInt
      simpa using hcast
  by_cases hhalf : 2 * r ≤ N
  · refine floor_bound_multilayer hN 0 (2 * Real.pi * r / N) ?_ ?_
    · rw [← hgap]
      have h1 := hdist_step 0 (Or.inl rfl)
      have hrew : |2 * Real.pi * r / N - (Real.pi / 2 + (0 : ℤ) * Real.pi)| =
          |4 * (r : ℝ) - (2 * (0 : ℤ) + 1) * N| * Real.pi / (2 * N) := by
        have : 2 * Real.pi * r / N - (Real.pi / 2 + (0 : ℤ) * Real.pi) =
            (4 * (r : ℝ) - (2 * (0 : ℤ) + 1) * N) * (Real.pi / (2 * N)) := by
          field_simp [hNpos.ne']
          ring
        rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / (2 * N))]
        ring
      rw [hrew]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 Real.pi_pos.le) (by positivity)
    · have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have hrN : 2 * (r : ℝ) ≤ N := by exact_mod_cast hhalf
      rw [abs_le]
      constructor
      · have : 0 ≤ 2 * Real.pi * r / N := by positivity
        linarith
      · have : 2 * Real.pi * r / N ≤ Real.pi := by
          rw [div_le_iff₀ hNpos]
          nlinarith [Real.pi_pos]
        linarith
  · refine floor_bound_multilayer hN 1 (2 * Real.pi * r / N) ?_ ?_
    · rw [← hgap]
      have h1 := hdist_step 1 (Or.inr rfl)
      have hrew : |2 * Real.pi * r / N - (Real.pi / 2 + (1 : ℤ) * Real.pi)| =
          |4 * (r : ℝ) - (2 * (1 : ℤ) + 1) * N| * Real.pi / (2 * N) := by
        have : 2 * Real.pi * r / N - (Real.pi / 2 + (1 : ℤ) * Real.pi) =
            (4 * (r : ℝ) - (2 * (1 : ℤ) + 1) * N) * (Real.pi / (2 * N)) := by
          field_simp [hNpos.ne']
          ring
        rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / (2 * N))]
        ring
      rw [hrew]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 Real.pi_pos.le) (by positivity)
    · have hrN1 : (N : ℝ) < 2 * r := by exact_mod_cast (Nat.lt_of_not_ge hhalf)
      have hrN2 : (r : ℝ) < N := by exact_mod_cast hr
      rw [abs_le]
      constructor
      · have : Real.pi < 2 * Real.pi * r / N := by
          rw [lt_div_iff₀ hNpos]
          nlinarith [Real.pi_pos]
        linarith
      · have : 2 * Real.pi * r / N < 2 * Real.pi := by
          rw [div_lt_iff₀ hNpos]
          nlinarith [Real.pi_pos]
        linarith

/-- On a null-free grid with `N > 4`, every site has strictly nonzero signed time factor. -/
theorem cos_site_ne_zero {N : ℕ} (hN : 4 < N) (h4 : ¬ 4 ∣ N) (m : ℕ) :
    Real.cos (2 * Real.pi * m / N) ≠ 0 := by
  have hpos := lattice_floor_pos hN
  have hfl := cos_site_floor (by omega) h4 m
  exact abs_pos.mp (lt_of_lt_of_le hpos hfl)

/-- Sign characterization of `cos (2π m / N)` for `0 ≤ m < N`. -/
theorem cos_site_pos_iff {N m : ℕ} (hN : 0 < N) (hm : m < N) :
    0 < Real.cos (2 * Real.pi * m / N) ↔ 4 * m < N ∨ 3 * N < 4 * m := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set θ := 2 * Real.pi * m / N
  have hθ0 : 0 ≤ θ := by positivity
  have hθ2 : θ < 2 * Real.pi := by
    dsimp [θ]; rw [div_lt_iff₀ hNpos]
    have hm' : (m : ℝ) < N := by exact_mod_cast hm
    nlinarith [Real.pi_pos]
  constructor
  · intro hpos
    by_contra h
    push Not at h
    have hlo : Real.pi / 2 ≤ θ := by
      dsimp [θ]; rw [le_div_iff₀ hNpos]
      have h1 : (N : ℝ) ≤ 4 * m := by exact_mod_cast h.1
      nlinarith [Real.pi_pos]
    have hhi : θ ≤ 3 * Real.pi / 2 := by
      dsimp [θ]; rw [div_le_iff₀ hNpos]
      have h2 : 4 * (m : ℝ) ≤ 3 * N := by exact_mod_cast h.2
      nlinarith [Real.pi_pos]
    have hneg : Real.cos θ ≤ 0 := by
      have : Real.cos θ = -Real.cos (θ - Real.pi) := by
        rw [Real.cos_sub_pi, neg_neg]
      rw [this]
      have hle : 0 ≤ Real.cos (θ - Real.pi) :=
        Real.cos_nonneg_of_mem_Icc (x := θ - Real.pi) ⟨by linarith, by linarith⟩
      linarith
    linarith
  · rintro (h1 | h2)
    · have hlt : θ < Real.pi / 2 := by
        dsimp [θ]; rw [div_lt_iff₀ hNpos]
        have : 4 * (m : ℝ) < N := by exact_mod_cast h1
        nlinarith [Real.pi_pos]
      exact Real.cos_pos_of_mem_Ioo (x := θ) ⟨by linarith [Real.pi_pos], hlt⟩
    · have hgt : 3 * Real.pi / 2 < θ := by
        dsimp [θ]; rw [lt_div_iff₀ hNpos]
        have : 3 * (N : ℝ) < 4 * m := by exact_mod_cast h2
        nlinarith [Real.pi_pos]
      have : Real.cos θ = Real.cos (θ - 2 * Real.pi) := by
        have : θ = (θ - 2 * Real.pi) + 2 * Real.pi := by ring
        conv_lhs => rw [this, Real.cos_add_two_pi]
      rw [this]
      exact Real.cos_pos_of_mem_Ioo (x := θ - 2 * Real.pi) ⟨by linarith, by linarith⟩

theorem cos_site_neg_iff {N m : ℕ} (hN : 0 < N) (hm : m < N) :
    Real.cos (2 * Real.pi * m / N) < 0 ↔ N < 4 * m ∧ 4 * m < 3 * N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set θ := 2 * Real.pi * m / N
  have hθ0 : 0 ≤ θ := by positivity
  have hθ2 : θ < 2 * Real.pi := by
    dsimp [θ]; rw [div_lt_iff₀ hNpos]
    have hm' : (m : ℝ) < N := by exact_mod_cast hm
    nlinarith [Real.pi_pos]
  constructor
  · intro hneg
    by_contra h
    have hcases : 4 * m ≤ N ∨ 3 * N ≤ 4 * m := by omega
    rcases hcases with h1 | h2
    · have hle : θ ≤ Real.pi / 2 := by
        dsimp [θ]; rw [div_le_iff₀ hNpos]
        have : 4 * (m : ℝ) ≤ N := by exact_mod_cast h1
        nlinarith [Real.pi_pos]
      have hnn := Real.cos_nonneg_of_mem_Icc (x := θ) ⟨by linarith [Real.pi_pos], hle⟩
      linarith
    · have hge : 3 * Real.pi / 2 ≤ θ := by
        dsimp [θ]; rw [le_div_iff₀ hNpos]
        have : 3 * (N : ℝ) ≤ 4 * m := by exact_mod_cast h2
        nlinarith [Real.pi_pos]
      have hper : Real.cos θ = Real.cos (θ - 2 * Real.pi) := by
        have : θ = (θ - 2 * Real.pi) + 2 * Real.pi := by ring
        conv_lhs => rw [this, Real.cos_add_two_pi]
      rw [hper] at hneg
      have hnn := Real.cos_nonneg_of_mem_Icc (x := θ - 2 * Real.pi) ⟨by linarith, by linarith⟩
      linarith
  · rintro ⟨h1, h2⟩
    have hlo : Real.pi / 2 < θ := by
      dsimp [θ]; rw [lt_div_iff₀ hNpos]
      have : (N : ℝ) < 4 * m := by exact_mod_cast h1
      nlinarith [Real.pi_pos]
    have hhi : θ < 3 * Real.pi / 2 := by
      dsimp [θ]; rw [div_lt_iff₀ hNpos]
      have : 4 * (m : ℝ) < 3 * N := by exact_mod_cast h2
      nlinarith [Real.pi_pos]
    have hshift : Real.cos θ = -Real.cos (θ - Real.pi) := by
      rw [Real.cos_sub_pi, neg_neg]
    rw [hshift]
    have hpos := Real.cos_pos_of_mem_Ioo (x := θ - Real.pi) ⟨by linarith, by linarith⟩
    linarith

/-- Half-turn negates the signed time factor on the even null-free branch. -/
theorem even_half_turn_cos {N : ℕ} (hN : 0 < N) (heven : 2 ∣ N) (m : ℕ) :
    Real.cos (2 * Real.pi * ((m + N / 2 : ℕ) : ℝ) / N) = -Real.cos (2 * Real.pi * m / N) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h2 : (2 * (N / 2) : ℕ) = N := Nat.mul_div_cancel' heven
  have hhalf : ((N / 2 : ℕ) : ℝ) = (N : ℝ) / 2 := by
    have : (2 : ℝ) * (N / 2 : ℕ) = N := by exact_mod_cast h2
    linarith
  have harg : 2 * Real.pi * ((m + N / 2 : ℕ) : ℝ) / N = 2 * Real.pi * m / N + Real.pi := by
    rw [Nat.cast_add, hhalf]
    field_simp [hN0]
  rw [harg, Real.cos_add_pi]

/-- Exact counts of positive-time and negative-time lattice sites on a null-free grid. -/
theorem polarity_counts {N : ℕ} (hN : 0 < N) (h4 : ¬ 4 ∣ N) :
    let posCount := ((Finset.range N).filter (fun m => 4 * m < N ∨ 3 * N < 4 * m)).card
    let negCount := ((Finset.range N).filter (fun m => N < 4 * m ∧ 4 * m < 3 * N)).card
    posCount + negCount = N ∧
    (N % 4 = 2 → posCount = N / 2 ∧ negCount = N / 2) ∧
    (N % 4 = 1 → posCount = (N + 1) / 2 ∧ negCount = (N - 1) / 2) ∧
    (N % 4 = 3 → posCount = (N - 1) / 2 ∧ negCount = (N + 1) / 2) := by
  intro posCount negCount
  have hneg_eq : ((Finset.range N).filter (fun m => N < 4 * m ∧ 4 * m < 3 * N)) =
      Finset.Ico (N / 4 + 1) ((3 * N + 3) / 4) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  have hneg_card : negCount = (3 * N + 3) / 4 - (N / 4 + 1) := by
    dsimp [negCount]
    rw [hneg_eq, Nat.card_Ico]
  have hpart : posCount + negCount = N := by
    have hdisj : Disjoint
        ((Finset.range N).filter (fun m => 4 * m < N ∨ 3 * N < 4 * m))
        ((Finset.range N).filter (fun m => N < 4 * m ∧ 4 * m < 3 * N)) := by
      rw [Finset.disjoint_filter]
      intro m _ h1 h2
      omega
    have hunion :
        ((Finset.range N).filter (fun m => 4 * m < N ∨ 3 * N < 4 * m)) ∪
        ((Finset.range N).filter (fun m => N < 4 * m ∧ 4 * m < 3 * N)) = Finset.range N := by
      ext m
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
      · intro hm
        have hne1 : 4 * m ≠ N := by omega
        have hne3 : 4 * m ≠ 3 * N := by omega
        by_cases hlt : 4 * m < N
        · exact Or.inl ⟨hm, Or.inl hlt⟩
        · by_cases hgt : 3 * N < 4 * m
          · exact Or.inl ⟨hm, Or.inr hgt⟩
          · exact Or.inr ⟨hm, by omega, by omega⟩
    dsimp [posCount, negCount]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  refine ⟨hpart, ?_, ?_, ?_⟩
  · intro h2; omega
  · intro h1; omega
  · intro h3; omega

/-- On an odd grid, positive and negative polarity subspaces have unequal dimensions,
so no unitary or antiunitary operator can exchange them. -/
theorem odd_polarity_counts_ne {N : ℕ} (hodd : Odd N) :
    ((Finset.range N).filter (fun m => 4 * m < N ∨ 3 * N < 4 * m)).card ≠
    ((Finset.range N).filter (fun m => N < 4 * m ∧ 4 * m < 3 * N)).card := by
  have hN : 0 < N := by rcases hodd with ⟨k, rfl⟩; omega
  have h4 : ¬ 4 ∣ N := by rcases hodd with ⟨k, rfl⟩; omega
  have hc := polarity_counts hN h4
  have hsum := hc.1
  rcases hodd with ⟨k, rfl⟩
  omega

end DoubleSpacetimeTheory.Resolution
