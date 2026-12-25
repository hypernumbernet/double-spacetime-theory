import DoubleSpacetimeTheory.Discrete.Fourier
import DoubleSpacetimeTheory.Discrete.Refinement
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Picket-fence equality, Chebotarev's theorem, and Tao's additive uncertainty principle

This module proves:
1. **Picket-fence uncertainty equality** for every divisor `d ∣ N`: the subgroup indicator
   `1_{dℤ/Nℤ}` has support cardinality `N / d` and its discrete Fourier transform has support
   cardinality `d`, attaining `A * B = N` (whether or not `gcd(d, N/d) = 1`).
2. **Chebotarev's theorem** for every prime `p`: every `m × m` minor of the discrete Fourier
   matrix `(χ_{a_i}(b_j))` on `ℤ/pℤ` is nonzero.
3. **Tao's additive uncertainty principle (2005)** for every prime `p`: for every nonzero
   amplitude `f : ℤ/pℤ → ℂ`, `p + 1 ≤ |supp(f)| + |supp(f̂)|`, which implies `A * B ≥ p` and
   strictly improves it whenever `2 ≤ A ≤ p - 1`.
-/

namespace DoubleSpacetimeTheory

open DualFourier Complex Finset Matrix Polynomial
open scoped BigOperators

/-! ### Picket-fence subgroup states attaining `A · B = N` for every divisor `d ∣ N` -/

/-- Characteristic function of the subgroup `dℤ/Nℤ` in `ℤ/Nℤ`. -/
def picketFence {N : ℕ} (d : ℕ) (j : ZMod N) : ℂ :=
  if d ∣ j.val then 1 else 0

/-- Discrete Fourier transform of the picket-fence state `1_{dℤ/Nℤ}` for any `d ∣ N`:
it equals `N/d` when `(N/d) ∣ k` and vanishes otherwise. -/
theorem dualCircleFourier_picketFence {N d : ℕ} [NeZero N] (hd : d ∣ N) (k : ZMod N) :
    dualCircleFourier (picketFence d) k =
      if (N / d) ∣ k.val then ((N / d : ℕ) : ℂ) else 0 := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hNpos
  set h := N / d
  have hmul : d * h = N := Nat.mul_div_cancel' hd
  have hhpos : 0 < h := Nat.div_pos (Nat.le_of_dvd hNpos hd) hdpos
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast hhpos.ne'
  unfold dualCircleFourier picketFence
  have hfilt :
      ∑ j : ZMod N, (if d ∣ j.val then (1 : ℂ) else 0) * dualCircleChar k j =
      ∑ j ∈ Finset.univ.filter (fun j : ZMod N => d ∣ j.val), dualCircleChar k j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hdj : d ∣ j.val <;> simp [hdj]
  rw [hfilt]
  have hreidx :
      ∑ j ∈ Finset.univ.filter (fun j : ZMod N => d ∣ j.val), dualCircleChar k j =
      ∑ s ∈ Finset.range h, expAngle ((s : ℝ) * (-(2 * Real.pi * (k.val : ℤ)) / h)) := by
    refine Finset.sum_nbij'
      (fun j => j.val / d)
      (fun s => ((d * s : ℕ) : ZMod N))
      ?_ ?_ ?_ ?_ ?_
    · intro j _
      rw [Finset.mem_range]
      exact Nat.div_lt_of_lt_mul (by rw [hmul]; exact j.val_lt)
    · intro s hs
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hlt : d * s < N := by
        rw [← hmul]; exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hs) hdpos
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      exact dvd_mul_right d s
    · intro j hj
      rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hj).2, ZMod.natCast_zmod_val]
    · intro s hs
      have hlt : d * s < N := by
        rw [← hmul]; exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hs) hdpos
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel_left s hdpos]
    · intro j hj
      have hdj : d ∣ j.val := (Finset.mem_filter.mp hj).2
      have hjv : (j.val : ℝ) = (d : ℝ) * (j.val / d : ℕ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdj).symm
      have hmulR : (d : ℝ) * h = N := by exact_mod_cast hmul
      rw [dualCircleChar]
      congr 1
      push_cast
      rw [hjv]
      field_simp [hN0, hh0]
      rw [← hmulR]
      ring
  rw [hreidx, sum_range_expAngle hhpos.ne' (k.val : ℤ)]
  simp only [Int.natCast_dvd_natCast]

/-- Helper: number of elements `j : ZMod N` with `d ∣ j.val` is `N / d` whenever `d ∣ N`. -/
private lemma card_filter_dvd_zmod {N d : ℕ} [NeZero N] (hd : d ∣ N) :
    (Finset.univ.filter (fun j : ZMod N => d ∣ j.val)).card = N / d := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hNpos
  have hmul : d * (N / d) = N := Nat.mul_div_cancel' hd
  rw [← Finset.card_range (N / d)]
  refine Finset.card_bij (fun j _ => j.val / d) ?_ ?_ ?_
  · intro j _
    rw [Finset.mem_range]
    exact Nat.div_lt_of_lt_mul (by rw [hmul]; exact j.val_lt)
  · intro j₁ hj₁ j₂ hj₂ hdiv
    have hd1 : d ∣ j₁.val := (Finset.mem_filter.mp hj₁).2
    have hd2 : d ∣ j₂.val := (Finset.mem_filter.mp hj₂).2
    apply ZMod.val_injective N
    rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hdiv]
  · intro s hs
    have hlt : d * s < N := by
      rw [← hmul]; exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hs) hdpos
    refine ⟨((d * s : ℕ) : ZMod N), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      exact dvd_mul_right d s
    · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel_left s hdpos]

/-- Picket-fence uncertainty equality: for every divisor `d ∣ N`, the subgroup state `1_{dℤ/Nℤ}`
has `A = N / d`, `B = d`, and attains `A · B = N`. -/
theorem picketFence_support_eq {N d : ℕ} [NeZero N] (hd : d ∣ N) :
    (picketFence (N := N) d).support.ncard = N / d ∧
    (dualCircleFourier (picketFence (N := N) d)).support.ncard = d ∧
    (picketFence (N := N) d).support.ncard *
      (dualCircleFourier (picketFence (N := N) d)).support.ncard = N := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hNpos
  set h := N / d
  have hmul : d * h = N := Nat.mul_div_cancel' hd
  have hhpos : 0 < h := Nat.div_pos (Nat.le_of_dvd hNpos hd) hdpos
  have hh_dvd : h ∣ N := ⟨d, by rw [mul_comm, hmul]⟩
  have hN_div_h : N / h = d := by
    rw [← hmul, Nat.mul_div_cancel d hhpos]
  have hsupp_f : (picketFence (N := N) d).support =
      ((Finset.univ.filter (fun j : ZMod N => d ∣ j.val)) : Set (ZMod N)) := by
    ext j
    simp [Function.mem_support, picketFence]
  have hsupp_hat : (dualCircleFourier (picketFence (N := N) d)).support =
      ((Finset.univ.filter (fun k : ZMod N => h ∣ k.val)) : Set (ZMod N)) := by
    ext k
    simp only [Function.mem_support, dualCircleFourier_picketFence hd, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and]
    have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hhpos.ne'
    by_cases hk : h ∣ k.val
    · simp [h, hk, hhC]
    · simp [h, hk]
  have hA : (picketFence (N := N) d).support.ncard = h := by
    rw [hsupp_f, Set.ncard_coe_finset, card_filter_dvd_zmod hd]
  have hB : (dualCircleFourier (picketFence (N := N) d)).support.ncard = d := by
    rw [hsupp_hat, Set.ncard_coe_finset, card_filter_dvd_zmod hh_dvd, hN_div_h]
  refine ⟨hA, hB, ?_⟩
  rw [hA, hB, mul_comm, hmul]

/-! ### Chebotarev's theorem via binomial expansion of `det((1 + X)^{α_i β_j})` -/

section Chebotarev

/-- Falling factorial polynomial `∏_{t < k} (X - t)` in `ℚ[X]`. -/
private noncomputable def descPochhammer (k : ℕ) : ℚ[X] :=
  ∏ t ∈ Finset.range k, (X - C (t : ℚ))

private lemma descPochhammer_monic (k : ℕ) : (descPochhammer k).Monic := by
  unfold descPochhammer
  exact Polynomial.monic_prod_of_monic _ _ fun t _ => Polynomial.monic_X_sub_C (t : ℚ)

private lemma descPochhammer_natDegree (k : ℕ) : (descPochhammer k).natDegree = k := by
  unfold descPochhammer
  rw [Polynomial.natDegree_prod_of_monic (s := Finset.range k)
    (f := fun t : ℕ => (X - C (t : ℚ))) (fun t _ => Polynomial.monic_X_sub_C (t : ℚ))]
  simp_rw [Polynomial.natDegree_X_sub_C]
  simp

private lemma descPochhammer_coeff_self (k : ℕ) : (descPochhammer k).coeff k = 1 := by
  have hm := descPochhammer_monic k
  rw [Polynomial.Monic, Polynomial.leadingCoeff, descPochhammer_natDegree] at hm
  exact hm

private lemma descPochhammer_eval_eq_descFactorial (n k : ℕ) :
    (descPochhammer k).eval (n : ℚ) = ((n.descFactorial k : ℕ) : ℚ) := by
  induction k with
  | zero => simp [descPochhammer]
  | succ k ih =>
      rw [descPochhammer, Finset.prod_range_succ, Polynomial.eval_mul,
        show (∏ t ∈ Finset.range k, (X - C (t : ℚ))) = descPochhammer k from rfl, ih,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Nat.descFactorial_succ]
      by_cases hkn : k ≤ n
      · rw [Nat.cast_mul, Nat.cast_sub hkn]; ring
      · have h0 : n.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        simp [h0]

private lemma descPochhammer_eval_eq_choose (n k : ℕ) :
    ((n.choose k : ℕ) : ℚ) = (k.factorial : ℚ)⁻¹ * (descPochhammer k).eval (n : ℚ) := by
  have hfac : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [eq_inv_mul_iff_mul_eq₀ hfac, descPochhammer_eval_eq_descFactorial,
    ← Nat.cast_mul, Nat.descFactorial_eq_factorial_mul_choose]

private lemma descPochhammer_eval_sum (k : ℕ) (x : ℚ) :
    (descPochhammer k).eval x =
      ∑ r ∈ Finset.range (k + 1), (descPochhammer k).coeff r * x ^ r := by
  have hlt : (descPochhammer k).natDegree < k + 1 :=
    lt_of_eq_of_lt (descPochhammer_natDegree k) (Nat.lt_succ_self k)
  exact Polynomial.eval_eq_sum_range' hlt x

private lemma sum_range_le_sum_finset {m : ℕ} (S : Finset ℕ) (hScard : S.card = m) :
    ∑ x ∈ Finset.range m, x ≤ ∑ x ∈ S, x := by
  induction m generalizing S with
  | zero => simp
  | succ m ih =>
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      let mx := S.max' hne
      have hmx_mem : mx ∈ S := Finset.max'_mem S hne
      set S' := S.erase mx
      have hS'_card : S'.card = m := by rw [Finset.card_erase_of_mem hmx_mem, hScard]; omega
      have hih := ih S' hS'_card
      dsimp only [S'] at hih
      have hmx_ge : m ≤ mx := by
        by_contra hlt
        have hsub : S ⊆ Finset.range m := by
          intro x hx
          rw [Finset.mem_range]
          exact lt_of_le_of_lt (Finset.le_max' S x hx) (by omega)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_range, hScard] at hle
        omega
      rw [Finset.sum_range_succ, ← Finset.add_sum_erase S (fun x => x) hmx_mem]
      omega

/-- Sum of `m` distinct natural numbers is at least `∑ i : Fin m, i.val`. -/
private lemma sum_fin_val_le_of_injective {m : ℕ} {r : Fin m → ℕ} (hr : Function.Injective r) :
    ∑ i : Fin m, i.val ≤ ∑ i : Fin m, r i := by
  classical
  set S : Finset ℕ := Finset.univ.image r
  have hScard : S.card = m := by
    rw [Finset.card_image_of_injective _ hr, Finset.card_univ, Fintype.card_fin]
  have hSsum : ∑ x ∈ S, x = ∑ i : Fin m, r i :=
    Finset.sum_image fun _ _ _ _ h => hr h
  have hrange : ∑ i : Fin m, i.val = ∑ x ∈ Finset.range m, x :=
    Fin.sum_univ_eq_sum_range (fun x => x) m
  rw [hrange, ← hSsum]
  exact sum_range_le_sum_finset S hScard

private lemma injective_sum_eq_iff_perm {m : ℕ} {r : Fin m → ℕ} (hr : Function.Injective r) :
    (∑ i : Fin m, r i = ∑ i : Fin m, i.val) ↔ ∃ τ : Equiv.Perm (Fin m), ∀ i, r i = (τ i).val := by
  classical
  constructor
  · intro hsum
    have hlt : ∀ i : Fin m, r i < m := by
      intro i
      by_contra hge
      set S : Finset ℕ := Finset.univ.image r
      have hScard : S.card = m := by
        rw [Finset.card_image_of_injective _ hr, Finset.card_univ, Fintype.card_fin]
      have hSsum : ∑ x ∈ S, x = ∑ j : Fin m, r j := Finset.sum_image fun _ _ _ _ h => hr h
      have hri_mem : r i ∈ S := Finset.mem_image_of_mem r (Finset.mem_univ i)
      have hdiff_card : (S \ Finset.range m).card = (Finset.range m \ S).card := by
        have h1 := Finset.card_sdiff_add_card_inter S (Finset.range m)
        have h2 := Finset.card_sdiff_add_card_inter (Finset.range m) S
        rw [Finset.inter_comm] at h2
        rw [hScard] at h1
        rw [Finset.card_range] at h2
        omega
      have hpos_card : 0 < (S \ Finset.range m).card := by
        refine Finset.card_pos.mpr ⟨r i, Finset.mem_sdiff.mpr ⟨hri_mem, by simp; omega⟩⟩
      have hlt_sum : ∑ x ∈ Finset.range m \ S, x < ∑ x ∈ S \ Finset.range m, x := by
        calc ∑ x ∈ Finset.range m \ S, x
            < ∑ _x ∈ Finset.range m \ S, m := by
              refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) fun x hx => ?_
              exact Finset.mem_range.mp (Finset.mem_sdiff.mp hx).1
          _ = (Finset.range m \ S).card * m := by simp
          _ = (S \ Finset.range m).card * m := by rw [hdiff_card]
          _ = ∑ _x ∈ S \ Finset.range m, m := by simp
          _ ≤ ∑ x ∈ S \ Finset.range m, x := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hnot := (Finset.mem_sdiff.mp hx).2
              rw [Finset.mem_range] at hnot
              omega
      have hdisj1 : Disjoint (Finset.range m \ S) (Finset.range m ∩ S) :=
        Finset.disjoint_sdiff_inter _ _
      have hdisj2 : Disjoint (S \ Finset.range m) (S ∩ Finset.range m) :=
        Finset.disjoint_sdiff_inter _ _
      have hsplit1 : ∑ x ∈ Finset.range m, x =
          ∑ x ∈ Finset.range m \ S, x + ∑ x ∈ Finset.range m ∩ S, x := by
        rw [← Finset.sum_union hdisj1, Finset.sdiff_union_inter]
      have hsplit2 : ∑ x ∈ S, x =
          ∑ x ∈ S \ Finset.range m, x + ∑ x ∈ S ∩ Finset.range m, x := by
        rw [← Finset.sum_union hdisj2, Finset.sdiff_union_inter]
      rw [Finset.inter_comm] at hsplit2
      have hrange : ∑ j : Fin m, j.val = ∑ x ∈ Finset.range m, x :=
        Fin.sum_univ_eq_sum_range (fun x => x) m
      omega
    let f : Fin m → Fin m := fun i => ⟨r i, hlt i⟩
    have hf_inj : Function.Injective f := fun i j h => hr (congrArg Fin.val h)
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), fun _ => rfl⟩
  · rintro ⟨τ, hτ⟩
    simp_rw [hτ]
    exact Fintype.sum_equiv τ _ _ fun _ => rfl

/-- Coefficient of a finite product of polynomials at degree `d` equals the sum over degree
tuples `k : Fin m → Fin (d + 1)` with `∑ i, (k i).val = d`. -/
private lemma coeff_fin_prod {R : Type*} [CommSemiring R] {m : ℕ} (f : Fin m → R[X]) (d : ℕ) :
    (∏ i : Fin m, f i).coeff d =
      ∑ k ∈ (Finset.univ : Finset (Fin m → Fin (d + 1))).filter
          (fun k => ∑ i : Fin m, (k i).val = d),
        ∏ i : Fin m, (f i).coeff (k i).val := by
  classical
  induction m generalizing d with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty]
      by_cases hd : d = 0
      · subst hd; simp
      · simp [Polynomial.coeff_one, hd, Ne.symm hd]
  | succ m ih =>
      rw [Fin.prod_univ_succ, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => (f 0).coeff a * (∏ i : Fin m, f i.succ).coeff b) d]
      simp_rw [ih, Finset.mul_sum]
      let T : (a : ℕ) → Finset (Fin m → Fin (d - a + 1)) :=
        fun a => (Finset.univ : Finset (Fin m → Fin (d - a + 1))).filter
          (fun k => ∑ i : Fin m, (k i).val = d - a)
      change ∑ a ∈ Finset.range (d + 1), ∑ k ∈ T a,
          (f 0).coeff a * ∏ i : Fin m, (f i.succ).coeff (k i).val = _
      rw [Finset.sum_sigma' (Finset.range (d + 1)) T
        (fun a k => (f 0).coeff a * ∏ i : Fin m, (f i.succ).coeff (k i).val)]
      refine Finset.sum_bij
        (fun p hp =>
          let ha : p.1 < d + 1 := Finset.mem_range.mp (Finset.mem_sigma.mp hp).1
          Fin.cons ⟨p.1, ha⟩ (fun i => ⟨(p.2 i).val, by
            have := (p.2 i).isLt
            omega⟩))
        ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
        have ha : p.1 < d + 1 := Finset.mem_range.mp hp1
        have hsum : ∑ i : Fin m, (p.2 i).val = d - p.1 := (Finset.mem_filter.mp hp2).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        have h0 := congrFun heq 0
        simp only [Fin.cons_zero, Fin.mk.injEq] at h0
        cases p₁ with
        | mk a₁ k₁ =>
          cases p₂ with
          | mk a₂ k₂ =>
            dsimp only at h0
            subst h0
            congr 1
            funext i
            have hi := congrFun heq i.succ
            simp only [Fin.cons_succ, Fin.mk.injEq] at hi
            exact Fin.ext hi
      · intro k hk
        have hsum : ∑ i : Fin (m + 1), (k i).val = d := (Finset.mem_filter.mp hk).2
        rw [Fin.sum_univ_succ] at hsum
        have hk0 : (k 0).val < d + 1 := (k 0).isLt
        have htail : ∀ i : Fin m, (k i.succ).val < d - (k 0).val + 1 := by
          intro i
          have hle : (k i.succ).val ≤ ∑ j : Fin m, (k j.succ).val :=
            Finset.single_le_sum (f := fun j : Fin m => (k j.succ).val) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ i)
          omega
        refine ⟨⟨(k 0).val, fun i => ⟨(k i.succ).val, htail i⟩⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]
          refine ⟨hk0, Finset.mem_univ _, ?_⟩
          dsimp only
          omega
        · funext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp
      · intro p hp
        rw [Fin.prod_univ_succ]
        simp

/-- Multilinearity of determinant in row-indexed sums:
`det (fun i j => ∑ r ∈ s i, g i r * M r j) =
 ∑ r ∈ Fintype.piFinset s, (∏ i, g i (r i)) * det (fun i j => M (r i) j)`. -/
private lemma det_row_sum {R : Type*} [CommRing R] {m : ℕ}
    (s : Fin m → Finset ℕ) (g : Fin m → ℕ → R) (M : ℕ → Fin m → R) :
    Matrix.det (Matrix.of fun i j : Fin m => ∑ r ∈ s i, g i r * M r j) =
      ∑ r ∈ Fintype.piFinset s,
        (∏ i : Fin m, g i (r i)) * Matrix.det (Matrix.of fun i j : Fin m => M (r i) j) := by
  classical
  simp_rw [Matrix.det_apply, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  -- Reindex the product `∏ i, ∑ r ∈ s (σ i), ...` via `σ` to `∏ j, ∑ r ∈ s j, ...`.
  have hreidx :
      ∏ i : Fin m, (∑ r ∈ s (σ i), g (σ i) r * M r i) =
      ∏ j : Fin m, (∑ r ∈ s j, g j r * M r (σ.symm j)) :=
    Fintype.prod_equiv σ _ _ fun i => by simp
  rw [hreidx, Finset.prod_univ_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.prod_mul_distrib]
  have hM : ∏ j : Fin m, M (r j) (σ.symm j) = ∏ i : Fin m, M (r (σ i)) i :=
    (Fintype.prod_equiv σ _ _ fun i => by simp).symm
  rw [hM, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
  ring

/-- Determinant of a matrix `(β_j^{r_i})` vanishes whenever `r` is not injective. -/
private lemma det_pow_eq_zero_of_not_injective {R : Type*} [CommRing R] {m : ℕ}
    (r : Fin m → ℕ) (β : Fin m → R) (hn : ¬ Function.Injective r) :
    Matrix.det (Matrix.of fun i j : Fin m => β j ^ r i) = 0 := by
  rw [Function.Injective] at hn
  push Not at hn
  rcases hn with ⟨i₁, i₂, heq, hne⟩
  exact Matrix.det_zero_of_row_eq hne (funext fun j => by simp [heq])

/-- Evaluating the binomial-row determinant `det (choose (α_i * β_j) (k_i))` over `ℚ`. -/
private lemma det_choose_mul_eq {m : ℕ} (α β : Fin m → ℕ) (k : Fin m → ℕ) :
    let D := ∑ i : Fin m, i.val
    (∑ i : Fin m, k i < D →
      Matrix.det (Matrix.of fun i j : Fin m => (((α i * β j).choose (k i) : ℕ) : ℚ)) = 0) ∧
    (∑ i : Fin m, k i = D →
      Matrix.det (Matrix.of fun i j : Fin m => (((α i * β j).choose (k i) : ℕ) : ℚ)) =
        if h : ∃ τ : Equiv.Perm (Fin m), ∀ i, k i = (τ i).val then
          let τ := h.choose
          (∏ i : Fin m, ((i.val).factorial : ℚ))⁻¹ *
            ((Equiv.Perm.sign τ : ℚ) * (∏ i : Fin m, (α i : ℚ) ^ (τ i).val) *
              Matrix.det (Matrix.vandermonde (fun j : Fin m => (β j : ℚ))))
        else 0) := by
  classical
  intro D
  have hmat :
      (Matrix.of fun i j : Fin m => (((α i * β j).choose (k i) : ℕ) : ℚ)) =
      (Matrix.of fun i j : Fin m =>
        ∑ r ∈ Finset.range (k i + 1),
          (((k i).factorial : ℚ)⁻¹ * (descPochhammer (k i)).coeff r * (α i : ℚ) ^ r) *
            ((β j : ℚ) ^ r)) := by
    ext i j
    simp only [Matrix.of_apply]
    rw [descPochhammer_eval_eq_choose, descPochhammer_eval_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Nat.cast_mul, mul_pow]
    ring
  rw [hmat, det_row_sum]
  constructor
  · intro hlt
    refine Finset.sum_eq_zero fun r hr => ?_
    have hr_le : ∀ i : Fin m, r i ≤ k i := fun i =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hr) i))
    have hsum_le : ∑ i : Fin m, r i ≤ ∑ i : Fin m, k i :=
      Finset.sum_le_sum fun i _ => hr_le i
    have hnot_inj : ¬ Function.Injective r := by
      intro hinj
      have := sum_fin_val_le_of_injective hinj
      omega
    rw [det_pow_eq_zero_of_not_injective r _ hnot_inj, mul_zero]
  · intro heqD
    by_cases hperm : ∃ τ : Equiv.Perm (Fin m), ∀ i, k i = (τ i).val
    · rw [dite_eq_left hperm]
      set τ := hperm.choose
      have hτ : ∀ i : Fin m, k i = (τ i).val := hperm.choose_spec
      have hk_mem : k ∈ Fintype.piFinset (fun i : Fin m => Finset.range (k i + 1)) := by
        rw [Fintype.mem_piFinset]
        intro i; exact Finset.mem_range.mpr (Nat.lt_succ_self _)
      rw [Finset.sum_eq_single k]
      · have hfac_prod :
            ∏ i : Fin m, (((k i).factorial : ℚ)⁻¹ * (descPochhammer (k i)).coeff (k i) *
              (α i : ℚ) ^ k i) =
            (∏ i : Fin m, ((i.val).factorial : ℚ))⁻¹ * ∏ i : Fin m, (α i : ℚ) ^ (τ i).val := by
          simp_rw [descPochhammer_coeff_self, mul_one, hτ]
          rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
          congr 2
          exact Fintype.prod_equiv τ _ _ fun _ => rfl
        have hdet_perm :
            Matrix.det (Matrix.of fun i j : Fin m => (β j : ℚ) ^ k i) =
            (Equiv.Perm.sign τ : ℚ) *
              Matrix.det (Matrix.vandermonde (fun j : Fin m => (β j : ℚ))) := by
          have hsub : (Matrix.of fun i j : Fin m => (β j : ℚ) ^ k i) =
              (Matrix.vandermonde (fun j : Fin m => (β j : ℚ)))ᵀ.submatrix τ id := by
            ext i j
            simp [Matrix.vandermonde_apply, hτ]
          rw [hsub, Matrix.det_permute, Matrix.det_transpose]
        rw [hfac_prod, hdet_perm]
        ring
      · intro r hr hne
        have hr_le : ∀ i : Fin m, r i ≤ k i := fun i =>
          Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hr) i))
        have hlt_sum : ∑ i : Fin m, r i < ∑ i : Fin m, k i := by
          have hex : ∃ i, r i < k i := by
            by_contra hall
            push Not at hall
            apply hne
            funext i
            exact le_antisymm (hr_le i) (hall i)
          rcases hex with ⟨i₀, hi₀⟩
          exact Finset.sum_lt_sum (fun i _ => hr_le i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
        have hnot_inj : ¬ Function.Injective r := by
          intro hinj
          have := sum_fin_val_le_of_injective hinj
          omega
        rw [det_pow_eq_zero_of_not_injective r _ hnot_inj, mul_zero]
      · intro hnot; exact (hnot hk_mem).elim
    · rw [dite_eq_right hperm]
      refine Finset.sum_eq_zero fun r hr => ?_
      have hr_le : ∀ i : Fin m, r i ≤ k i := fun i =>
        Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hr) i))
      have hnot_inj : ¬ Function.Injective r := by
        intro hinj
        have hge := sum_fin_val_le_of_injective hinj
        have hsum_le : ∑ i : Fin m, r i ≤ ∑ i : Fin m, k i :=
          Finset.sum_le_sum fun i _ => hr_le i
        have hsum_eq : ∑ i : Fin m, r i = ∑ i : Fin m, i.val := by omega
        have hr_eq_k : r = k := by
          funext i
          by_contra hne
          have hlt_i : r i < k i := lt_of_le_of_ne (hr_le i) hne
          have hstrict : ∑ j : Fin m, r j < ∑ j : Fin m, k j :=
            Finset.sum_lt_sum (fun j _ => hr_le j) ⟨i, Finset.mem_univ i, hlt_i⟩
          omega
        subst hr_eq_k
        exact hperm ((injective_sum_eq_iff_perm hinj).mp hsum_eq)
      rw [det_pow_eq_zero_of_not_injective r _ hnot_inj, mul_zero]

/-- Key binomial coefficient identity for `F(t) = det((1 + t)^{α_i β_j}) ∈ ℤ[t]`:
1. `F.coeff d = 0` for all `d < D = ∑_{i : Fin m} i.val`;
2. `(∏ i, (i.val)!) * F.coeff D = det (vandermonde α) * det (vandermonde β)`. -/
private lemma shifted_det_poly_lowest_term {m : ℕ} (α β : Fin m → ℕ) :
    let F : ℤ[X] := Matrix.det (Matrix.of fun i j : Fin m => (X + 1 : ℤ[X]) ^ (α i * β j))
    let D := ∑ i : Fin m, i.val
    (∀ d < D, F.coeff d = 0) ∧
    (∏ i : Fin m, ((i.val).factorial : ℤ)) * F.coeff D =
      Matrix.det (Matrix.vandermonde (fun i : Fin m => (α i : ℤ))) *
      Matrix.det (Matrix.vandermonde (fun j : Fin m => (β j : ℤ))) := by
  classical
  intro F D
  have hcoeffQ : ∀ d : ℕ, (F.coeff d : ℚ) =
      ∑ k ∈ (Finset.univ : Finset (Fin m → Fin (d + 1))).filter
          (fun k => ∑ i : Fin m, (k i).val = d),
        Matrix.det (Matrix.of fun i j : Fin m => (((α i * β j).choose (k i).val : ℕ) : ℚ)) := by
    intro d
    have hFcoeff : F.coeff d =
        ∑ k ∈ (Finset.univ : Finset (Fin m → Fin (d + 1))).filter
            (fun k => ∑ i : Fin m, (k i).val = d),
          Matrix.det (Matrix.of fun i j : Fin m => (((α i * β j).choose (k i).val : ℕ) : ℤ)) := by
      dsimp only [F]
      rw [← Matrix.det_transpose, Matrix.det_apply]
      change Polynomial.lcoeff ℤ d (∑ σ : Equiv.Perm (Fin m), _) = _
      rw [map_sum]
      have hterm : ∀ σ : Equiv.Perm (Fin m),
          Polynomial.lcoeff ℤ d
            (Equiv.Perm.sign σ • ∏ i : Fin m,
              (Matrix.of fun r c : Fin m => (X + 1 : ℤ[X]) ^ (α r * β c))ᵀ (σ i) i) =
          ∑ k ∈ (Finset.univ : Finset (Fin m → Fin (d + 1))).filter
              (fun k => ∑ i : Fin m, (k i).val = d),
            Equiv.Perm.sign σ • ∏ i : Fin m,
              (((α i * β (σ i)).choose (k i).val : ℕ) : ℤ) := by
        intro σ
        rw [Units.smul_def, map_zsmul]
        change (Equiv.Perm.sign σ : ℤ) •
            (∏ i : Fin m, (X + 1 : ℤ[X]) ^ (α i * β (σ i))).coeff d = _
        rw [coeff_fin_prod, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Units.smul_def]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        simpa using Polynomial.coeff_X_add_one_pow (R := ℤ) (α i * β (σ i)) (k i).val
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Matrix.det_transpose, Matrix.det_apply]
      rfl
    rw [hFcoeff, Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (Int.castRingHom ℚ)
        (Matrix.det (Matrix.of fun i j : Fin m => (((α i * β j).choose (k i).val : ℕ) : ℤ))) = _
    rw [RingHom.map_det]
    rfl
  constructor
  · intro d hd
    apply Int.cast_injective (α := ℚ)
    rw [hcoeffQ d, Int.cast_zero]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hsum : ∑ i : Fin m, (k i).val = d := (Finset.mem_filter.mp hk).2
    exact (det_choose_mul_eq α β (fun i => (k i).val)).1 (by omega)
  · apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hcoeffQ D]
    have hfac_ne : (∏ i : Fin m, ((i.val).factorial : ℚ)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      exact_mod_cast Nat.factorial_ne_zero i.val
    have hsum_perm :
        ∑ k ∈ (Finset.univ : Finset (Fin m → Fin (D + 1))).filter
            (fun k => ∑ i : Fin m, (k i).val = D),
          Matrix.det (Matrix.of fun i j : Fin m => (((α i * β j).choose (k i).val : ℕ) : ℚ)) =
        ∑ τ : Equiv.Perm (Fin m),
          (∏ i : Fin m, ((i.val).factorial : ℚ))⁻¹ *
            ((Equiv.Perm.sign τ : ℚ) * (∏ i : Fin m, (α i : ℚ) ^ (τ i).val) *
              Matrix.det (Matrix.vandermonde (fun j : Fin m => (β j : ℚ)))) := by
      have hltD : ∀ (τ : Equiv.Perm (Fin m)) (i : Fin m), (τ i).val < D + 1 := by
        intro τ i
        have hle : (τ i).val ≤ ∑ j : Fin m, j.val :=
          Finset.single_le_sum (f := fun j : Fin m => j.val) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ (τ i))
        omega
      let emb : Equiv.Perm (Fin m) → (Fin m → Fin (D + 1)) :=
        fun τ i => ⟨(τ i).val, hltD τ i⟩
      have hemb_inj : Function.Injective emb := by
        intro τ₁ τ₂ h
        ext i
        have hi := congrArg Fin.val (congrFun h i)
        simpa [emb] using hi
      have hemb_mem : ∀ τ : Equiv.Perm (Fin m),
          emb τ ∈ (Finset.univ : Finset (Fin m → Fin (D + 1))).filter
            (fun k => ∑ i : Fin m, (k i).val = D) := by
        intro τ
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        exact Fintype.sum_equiv τ _ _ fun _ => rfl
      have hsub :
          ∑ k ∈ (Finset.univ : Finset (Fin m → Fin (D + 1))).filter
              (fun k => ∑ i : Fin m, (k i).val = D),
            Matrix.det (Matrix.of fun i j : Fin m => (((α i * β j).choose (k i).val : ℕ) : ℚ)) =
          ∑ k ∈ Finset.univ.image emb,
            Matrix.det (Matrix.of fun i j : Fin m => (((α i * β j).choose (k i).val : ℕ) : ℚ)) := by
        symm
        refine Finset.sum_subset ?_ ?_
        · intro k hk
          rcases Finset.mem_image.mp hk with ⟨τ, _, rfl⟩
          exact hemb_mem τ
        · intro k hk hnot
          have hsum : ∑ i : Fin m, (k i).val = D := (Finset.mem_filter.mp hk).2
          rw [(det_choose_mul_eq α β (fun i => (k i).val)).2 hsum]
          have hno : ¬ ∃ τ : Equiv.Perm (Fin m), ∀ i, (k i).val = (τ i).val := by
            rintro ⟨τ, hτ⟩
            apply hnot
            refine Finset.mem_image.mpr ⟨τ, Finset.mem_univ τ, ?_⟩
            funext i
            exact Fin.ext (hτ i).symm
          rw [dite_eq_right hno]
      rw [hsub, Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
      refine Finset.sum_congr rfl fun τ _ => ?_
      have hsum : ∑ i : Fin m, (emb τ i).val = D :=
        (Finset.mem_filter.mp (hemb_mem τ)).2
      rw [(det_choose_mul_eq α β (fun i => (emb τ i).val)).2 hsum]
      have hex : ∃ τ' : Equiv.Perm (Fin m), ∀ i, (emb τ i).val = (τ' i).val := ⟨τ, fun _ => rfl⟩
      rw [dite_eq_left hex]
      have hτeq : hex.choose = τ := by
        ext i
        exact (hex.choose_spec i).symm
      rw [hτeq]
    rw [hsum_perm, ← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hfac_ne, one_mul]
    rw [← Finset.sum_mul]
    have hvan_map : ∀ γ : Fin m → ℕ,
        ((Matrix.vandermonde (fun i : Fin m => (γ i : ℤ))).map (fun x : ℤ => (x : ℚ))) =
          Matrix.vandermonde (fun i : Fin m => (γ i : ℚ)) := by
      intro γ; ext i j; simp [Matrix.vandermonde_apply]
    rw [hvan_map α, hvan_map β]
    congr 1
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp [Matrix.vandermonde_apply, Units.smul_def, zsmul_eq_mul]

/-- Helper: factor `(X - 1)^D` out of `P ∈ ℤ[X]` when `P(X + 1)` vanishes to order `D`. -/
private lemma factor_X_sub_one_pow {P : ℤ[X]} {D : ℕ}
    (hlow : ∀ d < D, (P.comp (X + 1)).coeff d = 0) :
    ∃ R : ℤ[X], P = (X - 1) ^ D * R ∧ R.eval 1 = (P.comp (X + 1)).coeff D := by
  set F : ℤ[X] := P.comp (X + 1)
  let Q : ℤ[X] := ∑ k ∈ Finset.range (F.natDegree + 1), C (F.coeff (k + D)) * X ^ k
  have hQcoeff : ∀ j : ℕ, Q.coeff j =
      if j < F.natDegree + 1 then F.coeff (j + D) else 0 := by
    intro j
    change Polynomial.lcoeff ℤ j
        (∑ k ∈ Finset.range (F.natDegree + 1), C (F.coeff (k + D)) * X ^ k) = _
    rw [map_sum]
    by_cases hj : j < F.natDegree + 1
    · rw [ite_eq_left hj, Finset.sum_eq_single j]
      · simp [Polynomial.lcoeff_apply]
      · intro k _ hk; simp [Polynomial.lcoeff_apply, Ne.symm hk]
      · intro hnot; exact (hnot (Finset.mem_range.mpr hj)).elim
    · rw [ite_eq_right hj]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkne : j ≠ k := by have := Finset.mem_range.mp hk; omega
      simp [Polynomial.lcoeff_apply, hkne]
  have hFQ : F = X ^ D * Q := by
    ext n
    rw [Polynomial.coeff_X_pow_mul']
    by_cases hDn : D ≤ n
    · rw [ite_eq_left hDn, hQcoeff]
      by_cases hlt : n - D < F.natDegree + 1
      · rw [ite_eq_left hlt, Nat.sub_add_cancel hDn]
      · rw [ite_eq_right hlt]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rw [ite_eq_right hDn]
      exact hlow n (by omega)
  have hQ0 : Q.eval 0 = F.coeff D := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, hQcoeff]
    simp
  refine ⟨Q.comp (X - 1), ?_, ?_⟩
  · have hcomp : F.comp (X - 1) = P := by
      dsimp only [F]
      rw [Polynomial.comp_assoc]
      simp [Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]
    rw [← hcomp, hFQ, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
  · rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      sub_self, hQ0]

/-- Primitive `p`-th root of unity `ζ_p = exp(-2π i / p)` satisfies `Φ_p(ζ_p) = 0` and `ζ_p ≠ 1`. -/
private lemma dualCircleChar_isRoot_cyclotomic (p : ℕ) [hp : Fact p.Prime] :
    let ζ : ℂ := dualCircleChar (N := p) 1 1
    ζ ≠ 1 ∧ Polynomial.aeval ζ (cyclotomic p ℤ) = 0 := by
  have h1ne : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hζne : dualCircleChar (N := p) 1 1 ≠ 1 := dualCircleChar_ne_one h1ne
  refine ⟨hζne, ?_⟩
  have hmul : Polynomial.aeval (dualCircleChar (N := p) 1 1) (cyclotomic p ℤ) *
      (dualCircleChar (N := p) 1 1 - 1) = 0 := by
    have hcyc := cyclotomic_prime_mul_X_sub_one ℤ p
    have hmap := congrArg (Polynomial.aeval (dualCircleChar (N := p) 1 1)) hcyc
    simp only [map_mul, map_sub, map_pow, map_one, Polynomial.aeval_X] at hmap
    have hpow : dualCircleChar (N := p) 1 1 ^ p = 1 := by
      rw [dualCircleChar_pow, ZMod.natCast_self, dualCircleChar_zero_left]
    rw [hpow, sub_self] at hmap
    exact hmap
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζne)

/-- **Chebotarev's theorem**: for every prime `p`, every `m × m` submatrix of the discrete
Fourier character matrix `(χ_{a_i}(b_j))` on `ℤ/pℤ` has nonzero determinant. -/
theorem chebotarev_dft_minor_ne_zero (p : ℕ) [hp : Fact p.Prime] {m : ℕ}
    (a b : Fin m → ZMod p) (ha : Function.Injective a) (hb : Function.Injective b) :
    Matrix.det (Matrix.of fun i j : Fin m => dualCircleChar (a i) (b j)) ≠ 0 := by
  classical
  let α : Fin m → ℕ := fun i => (a i).val
  let β : Fin m → ℕ := fun j => (b j).val
  have hα_inj : Function.Injective α := fun i j h => ha (ZMod.val_injective p h)
  have hβ_inj : Function.Injective β := fun i j h => hb (ZMod.val_injective p h)
  have hα_lt : ∀ i : Fin m, α i < p := fun i => (a i).val_lt
  have hβ_lt : ∀ j : Fin m, β j < p := fun j => (b j).val_lt
  set ζ : ℂ := dualCircleChar (N := p) 1 1
  have hchar_pow : ∀ i j : Fin m, dualCircleChar (a i) (b j) = ζ ^ (α i * β j) := by
    intro i j
    have h1 : (1 : ZMod p).val = 1 := ZMod.val_one p
    simp only [ζ, dualCircleChar, α, β, h1, mul_one, ← expAngle_nat]
    congr 1
    push_cast
    ring
  let P : ℤ[X] := Matrix.det (Matrix.of fun i j : Fin m => (X : ℤ[X]) ^ (α i * β j))
  have hP_eval : Polynomial.aeval ζ P =
      Matrix.det (Matrix.of fun i j : Fin m => dualCircleChar (a i) (b j)) := by
    let φ : ℤ[X] →+* ℂ := (Polynomial.aeval ζ).toRingHom
    change φ (Matrix.det (Matrix.of fun i j : Fin m => (X : ℤ[X]) ^ (α i * β j))) = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [φ, hchar_pow]
  have hF_eq : P.comp (X + 1) =
      Matrix.det (Matrix.of fun i j : Fin m => (X + 1 : ℤ[X]) ^ (α i * β j)) := by
    let ψ : ℤ[X] →+* ℤ[X] := Polynomial.compRingHom (X + 1)
    change ψ (Matrix.det (Matrix.of fun i j : Fin m => (X : ℤ[X]) ^ (α i * β j))) = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [ψ]
  set D := ∑ i : Fin m, i.val
  have ⟨hlow, hlead⟩ := shifted_det_poly_lowest_term α β
  rw [← hF_eq] at hlow hlead
  obtain ⟨R, hPR, hR1⟩ := factor_X_sub_one_pow hlow
  intro hdet0
  rw [← hP_eval] at hdet0
  have ⟨hζne, hcyc0⟩ := dualCircleChar_isRoot_cyclotomic p
  have hRζ : Polynomial.aeval ζ R = 0 := by
    have h := congrArg (Polynomial.aeval ζ) hPR
    simp only [map_mul, map_pow, map_sub, Polynomial.aeval_X, map_one] at h
    rw [hdet0] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero D (sub_ne_zero.mpr hζne))
  have hmonic : (cyclotomic p ℤ).Monic := cyclotomic.monic p ℤ
  set rem : ℤ[X] := R %ₘ cyclotomic p ℤ
  have hdiv : rem + cyclotomic p ℤ * (R /ₘ cyclotomic p ℤ) = R :=
    Polynomial.modByMonic_add_div R (cyclotomic p ℤ)
  have hrem_eval : Polynomial.aeval ζ rem = 0 := by
    have h := congrArg (Polynomial.aeval ζ) hdiv
    have hcycζ : Polynomial.aeval ζ (cyclotomic p ℤ) = 0 := hcyc0
    simp only [map_add, map_mul, hcycζ, zero_mul, add_zero, hRζ] at h
    exact h
  have hrem_zero : rem = 0 := by
    by_contra hne
    let remQ : ℚ[X] := rem.map (algebraMap ℤ ℚ)
    have hremQ_ne : remQ ≠ 0 := by
      intro h0
      apply hne
      ext k
      have := congrArg (fun f : ℚ[X] => f.coeff k) h0
      simp only [remQ, Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast,
        Int.cast_eq_zero] at this
      exact this
    have hdeg_lt : remQ.degree < (cyclotomic p ℚ).degree := by
      have h1 : rem.degree < (cyclotomic p ℤ).degree :=
        Polynomial.degree_modByMonic_lt R hmonic
      have hmap_cyc : (cyclotomic p ℤ).map (algebraMap ℤ ℚ) = cyclotomic p ℚ :=
        Polynomial.map_cyclotomic_int p ℚ
      have hdeg_rem : remQ.degree = rem.degree :=
        Polynomial.degree_map_eq_of_injective Int.cast_injective rem
      have hdeg_cyc : (cyclotomic p ℚ).degree = (cyclotomic p ℤ).degree := by
        rw [← hmap_cyc]
        exact Polynomial.degree_map_eq_of_injective Int.cast_injective _
      rw [hdeg_rem, hdeg_cyc]
      exact h1
    have hremQ_eval : Polynomial.aeval ζ remQ = 0 := by
      dsimp only [remQ]
      rw [Polynomial.aeval_map_algebraMap]
      exact hrem_eval
    have hirr : Irreducible (cyclotomic p ℚ) := cyclotomic.irreducible_rat hp.out.pos
    have hcop : IsCoprime (cyclotomic p ℚ) remQ := by
      refine hirr.coprime_iff_not_dvd.mpr fun hdvd => ?_
      have hle := Polynomial.degree_le_of_dvd hdvd hremQ_ne
      exact not_lt_of_ge hle hdeg_lt
    rcases hcop with ⟨u, v, huv⟩
    have hcycQ0 : Polynomial.aeval ζ (cyclotomic p ℚ) = 0 := by
      have hmap_cyc : (cyclotomic p ℤ).map (algebraMap ℤ ℚ) = cyclotomic p ℚ :=
        Polynomial.map_cyclotomic_int p ℚ
      rw [← hmap_cyc, Polynomial.aeval_map_algebraMap]
      exact hcyc0
    have h1 := congrArg (Polynomial.aeval ζ) huv
    simp only [map_add, map_mul, map_one, hcycQ0, hremQ_eval, mul_zero, add_zero] at h1
    exact zero_ne_one h1
  have hcyc_dvd : cyclotomic p ℤ ∣ R :=
    ⟨R /ₘ cyclotomic p ℤ, by simpa [hrem_zero] using hdiv.symm⟩
  rcases hcyc_dvd with ⟨S, hRS⟩
  have hp_dvd_R1 : (p : ℤ) ∣ R.eval 1 := by
    have h1 := congrArg (Polynomial.eval 1) hRS
    rw [Polynomial.eval_mul, eval_one_cyclotomic_prime] at h1
    exact ⟨S.eval 1, h1⟩
  rw [hR1] at hp_dvd_R1
  have hp_dvd_prod :
      (p : ℤ) ∣ Matrix.det (Matrix.vandermonde (fun i : Fin m => (α i : ℤ))) *
        Matrix.det (Matrix.vandermonde (fun j : Fin m => (β j : ℤ))) := by
    rw [← hlead]
    exact dvd_mul_of_dvd_right hp_dvd_R1 _
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hprime_prod : ∀ {κ : Type} (s : Finset κ) (g : κ → ℤ),
      (p : ℤ) ∣ ∏ x ∈ s, g x → ∃ x ∈ s, (p : ℤ) ∣ g x := by
    intro κ s g
    induction s using Finset.induction_on with
    | empty =>
        intro h1
        rw [Finset.prod_empty] at h1
        exact absurd (isUnit_of_dvd_one h1) hpZ.not_isUnit
    | @insert a s ha ih =>
        intro h
        rw [Finset.prod_insert ha] at h
        rcases hpZ.dvd_or_dvd h with ha' | hs'
        · exact ⟨a, Finset.mem_insert_self a s, ha'⟩
        · rcases ih hs' with ⟨x, hx, hgx⟩
          exact ⟨x, Finset.mem_insert_of_mem hx, hgx⟩
  have hvan_ndvd : ∀ γ : Fin m → ℕ, Function.Injective γ → (∀ i, γ i < p) →
      ¬ ((p : ℤ) ∣ Matrix.det (Matrix.vandermonde (fun i : Fin m => (γ i : ℤ)))) := by
    intro γ hγ_inj hγ_lt hdvd
    rw [Matrix.det_vandermonde] at hdvd
    rcases hprime_prod _ _ hdvd with ⟨i, _, hi⟩
    rcases hprime_prod _ _ hi with ⟨j, hj, hji⟩
    have hij : i < j := Finset.mem_Ioi.mp hj
    have hne : γ j ≠ γ i := fun h => ne_of_gt hij (hγ_inj h)
    have hlt_j : (γ j : ℤ) < p := by exact_mod_cast hγ_lt j
    have hlt_i : (γ i : ℤ) < p := by exact_mod_cast hγ_lt i
    have hnn_j : (0 : ℤ) ≤ γ j := by exact_mod_cast Nat.zero_le (γ j)
    have hnn_i : (0 : ℤ) ≤ γ i := by exact_mod_cast Nat.zero_le (γ i)
    have habs_lt : |(γ j : ℤ) - γ i| < p := by rw [abs_lt]; constructor <;> omega
    have habs_pos : 0 < |(γ j : ℤ) - γ i| := by
      have : (γ j : ℤ) - γ i ≠ 0 := by
        intro h0; exact hne (by exact_mod_cast sub_eq_zero.mp h0)
      exact abs_pos.mpr this
    rcases hji with ⟨t, ht⟩
    have habs_eq : |(γ j : ℤ) - γ i| = (p : ℤ) * |t| := by
      rw [ht, abs_mul, abs_of_pos (by exact_mod_cast hp.out.pos : (0 : ℤ) < p)]
    have ht_pos : 0 < |t| := by nlinarith [abs_nonneg t]
    have ht_ge1 : 1 ≤ |t| := by omega
    nlinarith
  rcases hpZ.dvd_or_dvd hp_dvd_prod with h1 | h2
  · exact hvan_ndvd α hα_inj hα_lt h1
  · exact hvan_ndvd β hβ_inj hβ_lt h2

end Chebotarev

/-! ### Tao's additive uncertainty principle (`A + B ≥ p + 1`) for prime `p` -/

/-- **Tao's additive uncertainty principle (2005)**: for every prime `p` and every nonzero
amplitude `f : ℤ/pℤ → ℂ`,
`p + 1 ≤ |supp(f)| + |supp(f̂)|`. -/
theorem tao_prime_uncertainty (p : ℕ) [hp : Fact p.Prime] {f : ZMod p → ℂ} (hf : ∃ j, f j ≠ 0) :
    p + 1 ≤ f.support.ncard + (dualCircleFourier f).support.ncard := by
  classical
  let S : Finset (ZMod p) := Finset.univ.filter (fun j => f j ≠ 0)
  let T : Finset (ZMod p) := Finset.univ.filter (fun k => dualCircleFourier f k ≠ 0)
  have hScard : f.support.ncard = S.card := by
    have hset : f.support = (S : Set (ZMod p)) := by ext j; simp [S, Function.mem_support]
    rw [hset, Set.ncard_coe_finset]
  have hTcard : (dualCircleFourier f).support.ncard = T.card := by
    have hset : (dualCircleFourier f).support = (T : Set (ZMod p)) := by
      ext k; simp [T, Function.mem_support]
    rw [hset, Set.ncard_coe_finset]
  rw [hScard, hTcard]
  by_contra hle
  have hcomp_card : S.card ≤ Tᶜ.card := by
    have hsum : T.card + Tᶜ.card = p := by
      rw [Finset.card_add_card_compl, ZMod.card p]
    omega
  obtain ⟨Z, hZ_sub, hZ_card⟩ := Finset.exists_subset_card_eq hcomp_card
  set m := S.card
  let eS : Fin m ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let eZ : Fin m ≃ Z := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hZ_card])).symm
  let a : Fin m → ZMod p := fun i => (eZ i).1
  let b : Fin m → ZMod p := fun j => (eS j).1
  have ha_inj : Function.Injective a := Subtype.val_injective.comp eZ.injective
  have hb_inj : Function.Injective b := Subtype.val_injective.comp eS.injective
  let M : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => dualCircleChar (a i) (b j)
  let v : Fin m → ℂ := fun j => f (b j)
  have hv_ne : v ≠ 0 := by
    rcases hf with ⟨j₀, hj₀⟩
    have hj₀S : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩
    intro hv0
    have := congrFun hv0 (eS.symm ⟨j₀, hj₀S⟩)
    simp only [v, b, Equiv.apply_symm_apply, Pi.zero_apply] at this
    exact hj₀ this
  have hMv : M *ᵥ v = 0 := by
    ext i
    rw [Matrix.mulVec, dotProduct]
    have hai_zero : dualCircleFourier f (a i) = 0 := by
      have hmem : a i ∈ Tᶜ := hZ_sub (eZ i).2
      simp only [Finset.mem_compl, T, Finset.mem_filter, Finset.mem_univ, true_and,
        not_not] at hmem
      exact hmem
    have hsum_S : dualCircleFourier f (a i) = ∑ j ∈ S, f j * dualCircleChar (a i) j := by
      unfold dualCircleFourier
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
      simp [hj]
    rw [hsum_S] at hai_zero
    calc
      ∑ j : Fin m, M i j * v j
          = ∑ j : Fin m, f (eS j).1 * dualCircleChar (a i) (eS j).1 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [M, v, b, mul_comm]
      _ = ∑ j : S, f j.1 * dualCircleChar (a i) j.1 :=
            Fintype.sum_equiv eS _ _ fun _ => rfl
      _ = ∑ j ∈ S, f j * dualCircleChar (a i) j :=
            Finset.sum_coe_sort S (fun j => f j * dualCircleChar (a i) j)
      _ = 0 := hai_zero
  have hdet0 : Matrix.det M = 0 := by
    by_contra hne
    have hinv : M⁻¹ *ᵥ (M *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hne),
        Matrix.one_mulVec]
    rw [hMv, Matrix.mulVec_zero] at hinv
    exact hv_ne hinv.symm
  exact chebotarev_dft_minor_ne_zero p a b ha_inj hb_inj hdet0

/-- Arithmetic comparison: `A + B ≥ p + 1` always implies `A · B ≥ p` (for `A, B ≥ 1`),
and strictly improves the multiplicative bound whenever `2 ≤ A ≤ p - 1`. -/
theorem tao_strictly_stronger_than_multiplicative {p A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (htao : p + 1 ≤ A + B) :
    p ≤ A * B ∧ (2 ≤ A → 2 ≤ B → p < A * B) := by
  constructor
  · nlinarith
  · intro hA2 hB2
    nlinarith

end DoubleSpacetimeTheory
