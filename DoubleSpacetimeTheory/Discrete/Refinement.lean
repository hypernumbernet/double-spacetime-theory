import DoubleSpacetimeTheory.Discrete.Resolution
import DoubleSpacetimeTheory.Discrete.Fourier
import DoubleSpacetimeTheory.Discrete.Weyl

/-! Finite compatibility results for Problem 3 of `dst-extended-quantum-logic.tex`.
The same ratio refines the odd LCMs and their doubles. Characters pair
same-angle inclusion on one side with reduction on the other. -/

namespace DoubleSpacetimeTheory.Resolution

theorem odd_dvd_stage {u B : ℕ} (hu : Odd u) (hb : u ≤ B) : u ∣ oddLCM B := by
  have h := Nat.odd_iff.mp hu
  exact Finset.dvd_lcm (f := id) (Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, hb⟩, h⟩)

theorem odd_denominator_iff (d : ℕ) : (∃ B, d ∣ oddLCM B) ↔ Odd d :=
  ⟨fun ⟨B, h⟩ => (oddLCM_odd B).of_dvd_nat h, fun h => ⟨d, odd_dvd_stage h le_rfl⟩⟩

theorem doubled_denominator_iff (d : ℕ) : (∃ B, d ∣ 2 * oddLCM B) ↔ ¬ 4 ∣ d := by
  constructor
  · rintro ⟨B, h⟩ h4
    have := dvd_trans h4 h
    have := Nat.odd_iff.mp (oddLCM_odd B)
    omega
  · intro h
    by_cases hd : Odd d
    · exact ⟨d, dvd_mul_of_dvd_right (odd_dvd_stage hd le_rfl) _⟩
    · rw [Nat.odd_iff] at hd
      have hu : Odd (d / 2) := Nat.odd_iff.mpr (by omega)
      refine ⟨d, ?_⟩
      simpa only [show 2 * (d / 2) = d by omega] using
        Nat.mul_dvd_mul_left 2 (odd_dvd_stage hu (Nat.div_le_self d 2))

/-- On every fixed old grid, the ratio eventually absorbs any fixed odd part.
The doubled branch keeps exactly the additional parity condition. -/
theorem stable_angle_tests {B C r u : ℕ} (hu : Odd u) (hc : oddLCM B * u ≤ C)
    (hr : oddLCM C = oddLCM B * r) (m : ℕ) :
    u ∣ r * m ∧ (2 * u ∣ r * m ↔ 2 ∣ m) := by
  have h := odd_dvd_stage ((oddLCM_odd B).mul hu) hc
  rw [hr] at h
  have hp := Nat.odd_iff.mp (oddLCM_odd B)
  have hur := (Nat.mul_dvd_mul_iff_left (by omega : 0 < oddLCM B)).mp h
  have ro := (oddLCM_odd C).of_dvd_nat (show r ∣ oddLCM C by rw [hr]; exact dvd_mul_left _ _)
  have hm := dvd_mul_of_dvd_left hur m
  exact ⟨hm, fun h2 => ro.coprime_two_left.dvd_of_dvd_mul_left
    (dvd_trans (dvd_mul_right 2 u) h2), fun h2 =>
      hu.coprime_two_left.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_right h2 r) hm⟩

open DualFourier
open scoped Real

/-- The finite pairing is independent of the stage at which it is evaluated. -/
theorem character_refinement {N r : ℕ} [NeZero N] [NeZero r]
    (m : ZMod N) (k : ZMod (r * N)) :
    dualCircleChar k ((r * m.val : ℕ) : ZMod (r * N)) =
      dualCircleChar (k.val : ZMod N) m := by
  have hr := Nat.pos_of_ne_zero (NeZero.ne r)
  have split : k.val * m.val + 0 = k.val % N * m.val + N * (k.val / N * m.val) := by
    rw [add_zero, ← Nat.mul_assoc N, ← Nat.add_mul, Nat.mod_add_div]
  have h := expAngle_mul_of_sum split
  simp only [Nat.cast_zero, mul_zero, neg_zero, zero_div, expAngle_zero, mul_one] at h
  rw [dualCircleChar, dualCircleChar, ZMod.val_natCast,
    Nat.mod_eq_of_lt (angle_image_lt hr m.val_lt), ZMod.val_natCast, ← h]
  congr 1
  push_cast
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne r
  have hn' : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp

/-- Cleared labels before reduction: refinement commutes with the half-turn. -/
theorem half_turn_refinement (r n m : ℕ) :
    r * (m + n) = r * m + (r * (2 * n)) / 2 := by
  rw [Nat.mul_add, Nat.mul_left_comm r 2, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- The half-turn acts by the parity character on Fourier labels. -/
theorem half_turn_character {n : ℕ} [NeZero n] (k : ZMod (2 * n)) :
    dualCircleChar k (n : ZMod (2 * n)) = (-1 : ℂ) ^ k.val := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [dualCircleChar, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : n < 2 * n)]
  push_cast
  rw [show -(2 * π * (k.val * (n : ℝ))) / (2 * n) = k.val * (-π) by field_simp,
    expAngle_nat]
  simp [expAngle]

/-! ### Divisibility projections, Fourier transport, and half-turn algebra -/

open Matrix

noncomputable section

/-- Position divisibility projection `P_d` on `ℂ^{ℤ/Nℤ}`. -/
def divProj (N d : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun i j => if i = j ∧ d ∣ i.val then 1 else 0

lemma divProj_apply {N d : ℕ} [NeZero N] (i j : ZMod N) :
    divProj N d i j = if i = j ∧ d ∣ i.val then 1 else 0 := rfl

theorem divProj_conjTranspose (N d : ℕ) [NeZero N] :
    (divProj N d)ᴴ = divProj N d := by
  ext i j
  simp only [conjTranspose_apply, divProj_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

theorem divProj_mul (N d e : ℕ) [NeZero N] :
    divProj N d * divProj N e = divProj N (Nat.lcm d e) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp only [divProj_apply, true_and, Nat.lcm_dvd_iff]
    by_cases hij : i = j
    · subst hij
      by_cases hd : d ∣ i.val <;> by_cases he : e ∣ i.val <;> simp [hd, he]
    · simp [hij]
  · intro k _ hk
    simp [divProj_apply, Ne.symm hk]
  · simp

theorem divProj_mul_self (N d : ℕ) [NeZero N] :
    divProj N d * divProj N d = divProj N d := by
  rw [divProj_mul, Nat.lcm_self]

theorem divProj_mul_coprime (N d e : ℕ) [NeZero N] (hc : d.Coprime e) :
    divProj N d * divProj N e = divProj N (d * e) := by
  rw [divProj_mul, hc.lcm_eq_mul]

theorem divProj_comm (N d e : ℕ) [NeZero N] :
    divProj N d * divProj N e = divProj N e * divProj N d := by
  rw [divProj_mul, divProj_mul, Nat.lcm_comm]

theorem divProj_one (N : ℕ) [NeZero N] :
    divProj N 1 = 1 := by
  ext i j
  simp [divProj_apply, Matrix.one_apply]

/-- Normalized discrete Fourier transform matrix `(F_N)_{k, m} = N^{-1/2} χ_k(m)`. -/
def dftMatrix (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun k m => (Real.sqrt (N : ℝ) : ℂ)⁻¹ * dualCircleChar k m

lemma dftMatrix_apply {N : ℕ} [NeZero N] (k m : ZMod N) :
    dftMatrix N k m = (Real.sqrt (N : ℝ) : ℂ)⁻¹ * dualCircleChar k m := rfl

theorem dftMatrix_conjTranspose_mul_self (N : ℕ) [NeZero N] :
    (dftMatrix N)ᴴ * dftMatrix N = 1 := by
  ext i j
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hrew : ∀ k : ZMod N,
      (dftMatrix N)ᴴ i k * dftMatrix N k j =
      (N : ℂ)⁻¹ * (dualCircleChar j k * star (dualCircleChar i k)) := by
    intro k
    have hs := inv_sqrt_sq (N : ℝ) (Nat.cast_nonneg N)
    rw [conjTranspose_apply, dftMatrix_apply, dftMatrix_apply, star_mul, star_inv_sqrt,
      dualCircleChar_comm k j, dualCircleChar_comm k i]
    calc
      star (dualCircleChar i k) * (Real.sqrt (N : ℝ) : ℂ)⁻¹ *
          ((Real.sqrt (N : ℝ) : ℂ)⁻¹ * dualCircleChar j k)
        = ((Real.sqrt (N : ℝ) : ℂ)⁻¹ * (Real.sqrt (N : ℝ) : ℂ)⁻¹) *
            (dualCircleChar j k * star (dualCircleChar i k)) := by ring
      _ = (N : ℂ)⁻¹ * (dualCircleChar j k * star (dualCircleChar i k)) := by
            rw [hs, Complex.ofReal_natCast]
  simp_rw [hrew, ← Finset.mul_sum, dualCircle_orthogonality]
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, inv_mul_cancel₀ hN]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]

theorem dftMatrix_mul_conjTranspose (N : ℕ) [NeZero N] :
    dftMatrix N * (dftMatrix N)ᴴ = 1 := by
  ext i j
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hrew : ∀ k : ZMod N,
      dftMatrix N i k * (dftMatrix N)ᴴ k j =
      (N : ℂ)⁻¹ * (dualCircleChar i k * star (dualCircleChar j k)) := by
    intro k
    have hs := inv_sqrt_sq (N : ℝ) (Nat.cast_nonneg N)
    rw [conjTranspose_apply, dftMatrix_apply, dftMatrix_apply, star_mul, star_inv_sqrt]
    calc
      (Real.sqrt (N : ℝ) : ℂ)⁻¹ * dualCircleChar i k *
          (star (dualCircleChar j k) * (Real.sqrt (N : ℝ) : ℂ)⁻¹)
        = ((Real.sqrt (N : ℝ) : ℂ)⁻¹ * (Real.sqrt (N : ℝ) : ℂ)⁻¹) *
            (dualCircleChar i k * star (dualCircleChar j k)) := by ring
      _ = (N : ℂ)⁻¹ * (dualCircleChar i k * star (dualCircleChar j k)) := by
            rw [hs, Complex.ofReal_natCast]
  simp_rw [hrew, ← Finset.mul_sum, dualCircle_orthogonality]
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, inv_mul_cancel₀ hN]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- Fourier divisibility projection `Q_e = F_N† P_e F_N`. -/
def dualDivProj (N e : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℂ :=
  (dftMatrix N)ᴴ * divProj N e * dftMatrix N

theorem dualDivProj_conjTranspose (N e : ℕ) [NeZero N] :
    (dualDivProj N e)ᴴ = dualDivProj N e := by
  unfold dualDivProj
  simp [conjTranspose_mul, divProj_conjTranspose, Matrix.mul_assoc]

theorem dualDivProj_mul (N d e : ℕ) [NeZero N] :
    dualDivProj N d * dualDivProj N e = dualDivProj N (Nat.lcm d e) := by
  unfold dualDivProj
  calc
    (dftMatrix N)ᴴ * divProj N d * dftMatrix N *
        ((dftMatrix N)ᴴ * divProj N e * dftMatrix N)
      = (dftMatrix N)ᴴ * divProj N d *
          (dftMatrix N * (dftMatrix N)ᴴ) * divProj N e * dftMatrix N := by
        simp only [Matrix.mul_assoc]
    _ = (dftMatrix N)ᴴ * (divProj N d * divProj N e) * dftMatrix N := by
        rw [dftMatrix_mul_conjTranspose, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = (dftMatrix N)ᴴ * divProj N (Nat.lcm d e) * dftMatrix N := by
        rw [divProj_mul]

theorem dualDivProj_mul_self (N e : ℕ) [NeZero N] :
    dualDivProj N e * dualDivProj N e = dualDivProj N e := by
  rw [dualDivProj_mul, Nat.lcm_self]

/-- Entrywise coset-average formula for `Q_e = F_N† P_e F_N` when `e ∣ N`. -/
theorem dualDivProj_apply_of_dvd {N e : ℕ} [NeZero N] (he : e ∣ N) (m n : ZMod N) :
    let h := N / e
    dualDivProj N e m n =
      if (h : ℤ) ∣ (m.val : ℤ) - n.val then (e : ℂ)⁻¹ else 0 := by
  intro h
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hepos : 0 < e := Nat.pos_of_dvd_of_pos he hNpos
  have hmul : e * h = N := Nat.mul_div_cancel' he
  have hhpos : 0 < h := Nat.div_pos (Nat.le_of_dvd hNpos he) hepos
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast hhpos.ne'
  have he0 : (e : ℂ) ≠ 0 := by exact_mod_cast hepos.ne'
  have hh0C : (h : ℂ) ≠ 0 := by exact_mod_cast hhpos.ne'
  unfold dualDivProj
  rw [Matrix.mul_apply]
  have hmid : ∀ k : ZMod N,
      ((dftMatrix N)ᴴ * divProj N e) m k * dftMatrix N k n =
      if e ∣ k.val then
        (N : ℂ)⁻¹ * (star (dualCircleChar k m) * dualCircleChar k n)
      else 0 := by
    intro k
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp only [conjTranspose_apply, dftMatrix_apply, divProj_apply, true_and, star_mul,
        star_inv_sqrt]
      by_cases hk : e ∣ k.val
      · rw [ite_eq_left hk, mul_one, ite_eq_left hk]
        have hs := inv_sqrt_sq (N : ℝ) (Nat.cast_nonneg N)
        calc
          star (dualCircleChar k m) * (Real.sqrt (N : ℝ) : ℂ)⁻¹ *
              ((Real.sqrt (N : ℝ) : ℂ)⁻¹ * dualCircleChar k n)
            = ((Real.sqrt (N : ℝ) : ℂ)⁻¹ * (Real.sqrt (N : ℝ) : ℂ)⁻¹) *
                (star (dualCircleChar k m) * dualCircleChar k n) := by ring
          _ = (N : ℂ)⁻¹ * (star (dualCircleChar k m) * dualCircleChar k n) := by
                rw [hs, Complex.ofReal_natCast]
      · simp [hk]
    · intro l _ hl
      simp [divProj_apply, hl]
    · simp
  simp_rw [hmid]
  rw [← Finset.sum_filter]
  set diff : ℤ := (n.val : ℤ) - m.val
  have hsum :
      ∑ k ∈ Finset.univ.filter (fun k : ZMod N => e ∣ k.val),
        (N : ℂ)⁻¹ * (star (dualCircleChar k m) * dualCircleChar k n) =
      (N : ℂ)⁻¹ * ∑ s ∈ Finset.range h,
        expAngle ((s : ℝ) * (-(2 * π * (diff : ℝ)) / h)) := by
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_nbij'
      (fun k => k.val / e)
      (fun s => ((e * s : ℕ) : ZMod N))
      ?_ ?_ ?_ ?_ ?_
    · intro k _
      rw [Finset.mem_range]
      have hlt : k.val < e * h := by rw [hmul]; exact k.val_lt
      exact Nat.div_lt_of_lt_mul hlt
    · intro s hs
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hlt : e * s < N := by
        rw [← hmul]
        exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hs) hepos
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      exact dvd_mul_right e s
    · intro k hk
      have hd : e ∣ k.val := (Finset.mem_filter.mp hk).2
      rw [Nat.mul_div_cancel' hd, ZMod.natCast_zmod_val]
    · intro s hs
      have hlt : e * s < N := by
        rw [← hmul]
        exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hs) hepos
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel_left s hepos]
    · intro k hk
      have hd : e ∣ k.val := (Finset.mem_filter.mp hk).2
      have hkv : (k.val : ℝ) = (e : ℝ) * (k.val / e : ℕ) := by
        exact_mod_cast (Nat.mul_div_cancel' hd).symm
      rw [star_dualCircleChar, dualCircleChar, ← expAngle_add]
      congr 1
      have hmulR : (e : ℝ) * h = N := by exact_mod_cast hmul
      dsimp [diff]
      push_cast
      rw [hkv]
      field_simp [hN0, hh0]
      rw [← hmulR]
      ring
  rw [hsum, sum_range_expAngle hhpos.ne' diff]
  have hdiv_symm : ((h : ℤ) ∣ diff) ↔ ((h : ℤ) ∣ (m.val : ℤ) - n.val) := by
    have : (m.val : ℤ) - n.val = -diff := by dsimp [diff]; ring
    rw [this, dvd_neg]
  simp only [hdiv_symm]
  by_cases hd : (h : ℤ) ∣ (m.val : ℤ) - n.val
  · rw [ite_eq_left hd, ite_eq_left hd]
    have hmulC : (e : ℂ) * h = N := by exact_mod_cast hmul
    rw [← hmulC]
    field_simp [he0, hh0C]
  · rw [ite_eq_right hd, ite_eq_right hd, mul_zero]

/-- Character-orthogonality expansion `Q_e = e⁻¹ ∑_{j=0}^{e-1} S_{jh}` when `e ∣ N`. -/
theorem dualDivProj_eq_shift_avg {N e : ℕ} [NeZero N] (he : e ∣ N) :
    let h := N / e
    dualDivProj N e =
      (e : ℂ)⁻¹ • ∑ j ∈ Finset.range e, dualCircleShiftMatrix ((j * h : ℕ) : ZMod N) := by
  intro h
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hepos : 0 < e := Nat.pos_of_dvd_of_pos he hNpos
  have hmul : e * h = N := Nat.mul_div_cancel' he
  have hhpos : 0 < h := Nat.div_pos (Nat.le_of_dvd hNpos he) hepos
  ext m n
  rw [dualDivProj_apply_of_dvd he, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp only [dualCircleShiftMatrix_apply]
  have huniq : ∀ j₁ ∈ Finset.range e, ∀ j₂ ∈ Finset.range e,
      ((j₁ * h : ℕ) : ZMod N) = ((j₂ * h : ℕ) : ZMod N) → j₁ = j₂ := by
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 : j₁ * h < N := by
      rw [← hmul]; exact Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hj₁) hhpos
    have h2 : j₂ * h < N := by
      rw [← hmul]; exact Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hj₂) hhpos
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
    exact Nat.eq_of_mul_eq_mul_right hhpos hv
  by_cases hd : (h : ℤ) ∣ (m.val : ℤ) - n.val
  · rw [ite_eq_left hd]
    have hex : ∃ j₀ ∈ Finset.range e, n = m - ((j₀ * h : ℕ) : ZMod N) := by
      set d : ℕ := (m - n).val
      have hd_nat : h ∣ d := by
        have hsub : (((d : ℤ) : ZMod N)) = ((((m.val : ℤ) - n.val : ℤ)) : ZMod N) := by
          dsimp [d]; rw [Int.cast_natCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
            ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        have hdvdN : (N : ℤ) ∣ (d : ℤ) - ((m.val : ℤ) - n.val) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
          exact sub_eq_zero.mpr hsub
        have hhN : (h : ℤ) ∣ (N : ℤ) := by
          exact_mod_cast (show h ∣ N from ⟨e, by rw [mul_comm, hmul]⟩)
        have hdh : (h : ℤ) ∣ (d : ℤ) := (dvd_sub_left hd).mp (dvd_trans hhN hdvdN)
        exact Int.ofNat_dvd.mp hdh
      refine ⟨d / h, Finset.mem_range.mpr ?_, ?_⟩
      · have hlt : d < h * e := by rw [mul_comm, hmul]; exact (m - n).val_lt
        exact Nat.div_lt_of_lt_mul hlt
      · rw [Nat.div_mul_cancel hd_nat]
        dsimp [d]
        rw [ZMod.natCast_zmod_val, sub_sub_cancel]
    rcases hex with ⟨j₀, hj₀, hnj₀⟩
    rw [Finset.sum_eq_single j₀]
    · rw [ite_eq_left hnj₀, mul_one]
    · intro j hj hne
      have hne' : n ≠ m - ((j * h : ℕ) : ZMod N) := by
        intro heq
        have hshift : ((j * h : ℕ) : ZMod N) = ((j₀ * h : ℕ) : ZMod N) := by
          have := hnj₀.symm.trans heq
          exact sub_right_inj.mp this.symm
        exact hne (huniq j hj j₀ hj₀ hshift)
      rw [ite_eq_right hne']
    · intro hmem; exact (hmem hj₀).elim
  · rw [ite_eq_right hd]
    have hzero : ∑ j ∈ Finset.range e,
        (if n = m - ((j * h : ℕ) : ZMod N) then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : n ≠ m - ((j * h : ℕ) : ZMod N) := by
        intro heq
        apply hd
        have hmn : ((((m.val : ℤ) - n.val : ℤ)) : ZMod N) = (((j * h : ℕ) : ℤ) : ZMod N) := by
          rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
            ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, heq, sub_sub_cancel]
        have hdvdN : (N : ℤ) ∣ ((m.val : ℤ) - n.val) - (j * h : ℕ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
          exact sub_eq_zero.mpr hmn
        have hhN : (h : ℤ) ∣ (N : ℤ) := by
          exact_mod_cast (show h ∣ N from ⟨e, by rw [mul_comm, hmul]⟩)
        have hhj : (h : ℤ) ∣ (j * h : ℕ) := by exact_mod_cast dvd_mul_left h j
        exact (dvd_sub_left hhj).mp (dvd_trans hhN hdvdN)
      rw [ite_eq_right hne]
    rw [hzero, mul_zero]

/-! ### Same-angle and residue isometries as matrices (Theorems 6.2 & 6.7) -/

/-- Fine label `rm mod rN` corresponding to a coarse label `m mod N`. -/
def angleImg (N r : ℕ) (m : ZMod N) : ZMod (r * N) :=
  ((r * m.val : ℕ) : ZMod (r * N))

/-- Coarse residue label `k mod N` of a fine label `k mod rN`. -/
def residueImg (N r : ℕ) (k : ZMod (r * N)) : ZMod N :=
  (k.val : ZMod N)

lemma angleImg_val {N r : ℕ} [NeZero N] [NeZero r] (m : ZMod N) :
    (angleImg N r m).val = r * m.val := by
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  dsimp [angleImg]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (angle_image_lt hr m.val_lt)]

lemma angleImg_inj {N r : ℕ} [NeZero N] [NeZero r] {m₁ m₂ : ZMod N}
    (h : angleImg N r m₁ = angleImg N r m₂) : m₁ = m₂ := by
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hv := congrArg ZMod.val h
  rw [angleImg_val, angleImg_val] at hv
  exact ZMod.val_injective N (Nat.eq_of_mul_eq_mul_left hr hv)

/-- Same-angle isometry `J_{N, rN} |m⟩ = |rm⟩` as an `(rN) × N` matrix. -/
def angleIsometry (N r : ℕ) [NeZero N] [NeZero r] : Matrix (ZMod (r * N)) (ZMod N) ℂ :=
  Matrix.of fun j m => if j = angleImg N r m then 1 else 0

lemma angleIsometry_apply {N r : ℕ} [NeZero N] [NeZero r] (j : ZMod (r * N)) (m : ZMod N) :
    angleIsometry N r j m = if j = angleImg N r m then 1 else 0 := rfl

theorem angleIsometry_isometry (N r : ℕ) [NeZero N] [NeZero r] :
    (angleIsometry N r)ᴴ * angleIsometry N r = 1 := by
  ext m₁ m₂
  rw [Matrix.mul_apply, Finset.sum_eq_single (angleImg N r m₁)]
  · simp only [conjTranspose_apply, angleIsometry_apply, ite_true, star_one, one_mul,
      Matrix.one_apply]
    by_cases h : m₁ = m₂
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
    · have hne : angleImg N r m₁ ≠ angleImg N r m₂ := fun heq => h (angleImg_inj heq)
      rw [ite_eq_right hne, ite_eq_right h]
  · intro j _ hj
    rw [conjTranspose_apply, angleIsometry_apply, ite_eq_right hj, star_zero, zero_mul]
  · simp

theorem angleIsometry_mul_conjTranspose (N r : ℕ) [NeZero N] [NeZero r] :
    angleIsometry N r * (angleIsometry N r)ᴴ = divProj (r * N) r := by
  ext j₁ j₂
  rw [Matrix.mul_apply, divProj_apply]
  by_cases hj : j₁ = j₂ ∧ r ∣ j₁.val
  · rcases hj with ⟨rfl, hrj⟩
    rw [ite_eq_left ⟨rfl, hrj⟩]
    set m₀ : ZMod N := ((j₁.val / r : ℕ) : ZMod N)
    have hm₀_lt : j₁.val / r < N := Nat.div_lt_of_lt_mul j₁.val_lt
    have hm₀_val : m₀.val = j₁.val / r := by
      dsimp [m₀]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hm₀_lt]
    have himg : angleImg N r m₀ = j₁ := by
      dsimp [angleImg]; rw [hm₀_val, Nat.mul_div_cancel' hrj, ZMod.natCast_zmod_val]
    rw [Finset.sum_eq_single m₀]
    · rw [angleIsometry_apply, conjTranspose_apply, angleIsometry_apply,
        ite_eq_left himg.symm, star_one, one_mul]
    · intro m _ hm
      have hne : j₁ ≠ angleImg N r m := fun heq =>
        hm (angleImg_inj (heq.symm.trans himg.symm))
      rw [angleIsometry_apply, ite_eq_right hne, zero_mul]
    · simp
  · rw [ite_eq_right hj]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases h1 : j₁ = angleImg N r m
    · by_cases h2 : j₂ = angleImg N r m
      · exfalso
        apply hj
        refine ⟨h1.trans h2.symm, ?_⟩
        rw [h1, angleImg_val]
        exact dvd_mul_right r m.val
      · simp only [conjTranspose_apply, angleIsometry_apply, ite_eq_right h2, star_zero, mul_zero]
    · rw [angleIsometry_apply, ite_eq_right h1, zero_mul]

/-- Matrix form of Theorem 6.2 (pullback): `J† P_d^{rN} J = P_{d/gcd(d,r)}^N`. -/
theorem angleIsometry_pullback_divProj {N r d : ℕ} [NeZero N] [NeZero r] (hd : 0 < d) :
    (angleIsometry N r)ᴴ * divProj (r * N) d * angleIsometry N r =
      divProj N (d / d.gcd r) := by
  ext m₁ m₂
  rw [Matrix.mul_apply, divProj_apply]
  rw [Finset.sum_eq_single (angleImg N r m₂)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (angleImg N r m₁)]
    · simp only [conjTranspose_apply, angleIsometry_apply, divProj_apply, ite_true, star_one,
        one_mul, mul_one, angleImg_val]
      have heq_iff : (angleImg N r m₁ = angleImg N r m₂) ↔ m₁ = m₂ :=
        ⟨angleImg_inj, fun h => by subst h; rfl⟩
      simp only [heq_iff, angle_pullback hd r m₁.val]
    · intro k _ hk
      rw [conjTranspose_apply, angleIsometry_apply, ite_eq_right hk, star_zero, zero_mul]
    · simp
  · intro k _ hk
    rw [angleIsometry_apply, ite_eq_right hk, mul_zero]
  · simp

/-- Matrix form of Theorem 6.2 (pushforward): `J P_d^N J† = P_{rd}^{rN}`. -/
theorem angleIsometry_pushforward_divProj (N r d : ℕ) [NeZero N] [NeZero r] :
    angleIsometry N r * divProj N d * (angleIsometry N r)ᴴ =
      divProj (r * N) (r * d) := by
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  ext j₁ j₂
  rw [Matrix.mul_apply, divProj_apply]
  by_cases hj : j₁ = j₂ ∧ r * d ∣ j₁.val
  · rcases hj with ⟨rfl, hrd⟩
    rw [ite_eq_left ⟨rfl, hrd⟩]
    have hrj : r ∣ j₁.val := dvd_trans (dvd_mul_right r d) hrd
    set m₀ : ZMod N := ((j₁.val / r : ℕ) : ZMod N)
    have hm₀_lt : j₁.val / r < N := Nat.div_lt_of_lt_mul j₁.val_lt
    have hm₀_val : m₀.val = j₁.val / r := by
      dsimp [m₀]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hm₀_lt]
    have himg : angleImg N r m₀ = j₁ := by
      dsimp [angleImg]; rw [hm₀_val, Nat.mul_div_cancel' hrj, ZMod.natCast_zmod_val]
    have hdm₀ : d ∣ m₀.val := by
      rw [hm₀_val]
      exact (Nat.mul_dvd_mul_iff_left hr).mp (by rwa [Nat.mul_div_cancel' hrj])
    rw [Finset.sum_eq_single m₀]
    · rw [Matrix.mul_apply, Finset.sum_eq_single m₀]
      · rw [angleIsometry_apply, conjTranspose_apply, angleIsometry_apply, divProj_apply,
          ite_eq_left himg.symm, ite_eq_left ⟨rfl, hdm₀⟩, star_one, one_mul, mul_one]
      · intro k _ hk; rw [divProj_apply, ite_eq_right (fun h => hk h.1), mul_zero]
      · simp
    · intro m _ hm
      have hne : j₁ ≠ angleImg N r m := fun heq =>
        hm (angleImg_inj (heq.symm.trans himg.symm))
      rw [conjTranspose_apply, angleIsometry_apply, ite_eq_right hne, star_zero, mul_zero]
    · simp
  · rw [ite_eq_right hj]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm2 : j₂ = angleImg N r m
    · rw [Matrix.mul_apply, Finset.sum_eq_single m]
      · by_cases hm1 : j₁ = angleImg N r m
        · by_cases hdm : d ∣ m.val
          · exfalso
            apply hj
            refine ⟨hm1.trans hm2.symm, ?_⟩
            rw [hm1, angleImg_val]
            exact Nat.mul_dvd_mul_left r hdm
          · rw [divProj_apply, ite_eq_right (fun h => hdm h.2), mul_zero, zero_mul]
        · rw [angleIsometry_apply, ite_eq_right hm1, zero_mul, zero_mul]
      · intro k _ hk; rw [divProj_apply, ite_eq_right (fun h => hk h.1), mul_zero]
      · simp
    · rw [conjTranspose_apply, angleIsometry_apply, ite_eq_right hm2, star_zero, mul_zero]

/-- Intertwining of scaled position projections `P_{rd}^{rN} J = J P_d^N`. -/
theorem divProj_scaled_intertwine (N r d : ℕ) [NeZero N] [NeZero r] :
    divProj (r * N) (r * d) * angleIsometry N r =
      angleIsometry N r * divProj N d := by
  rw [← angleIsometry_pushforward_divProj, Matrix.mul_assoc, Matrix.mul_assoc,
    angleIsometry_isometry, Matrix.mul_one]

/-- Fixed position projection intertwines with `J` iff `gcd(d, r) = 1` (Theorem 6.2). -/
theorem divProj_intertwine_angleIsometry_iff {N r d : ℕ} [NeZero N] [NeZero r] (hd : d ∣ N) :
    divProj (r * N) d * angleIsometry N r = angleIsometry N r * divProj N d ↔
      d.Coprime r := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd hN
  rw [← fixed_predicate_iff hN hd r]
  constructor
  · intro heq m hm
    set mZ : ZMod N := (m : ZMod N)
    have hval : mZ.val = m := by dsimp [mZ]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hm]
    have hpull := congrArg (fun M => ((angleIsometry N r)ᴴ * M) mZ mZ) heq
    rw [← Matrix.mul_assoc, angleIsometry_pullback_divProj hdp,
      ← Matrix.mul_assoc, angleIsometry_isometry, Matrix.one_mul] at hpull
    simp only [divProj_apply, true_and, hval] at hpull
    rw [angle_pullback hdp r m]
    by_cases h1 : d / d.gcd r ∣ m <;> by_cases h2 : d ∣ m <;> simp_all
  · intro hpred
    ext j m
    rw [Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_eq_single (angleImg N r m),
      Finset.sum_eq_single m]
    · simp only [divProj_apply, angleIsometry_apply, ite_true, mul_one, true_and]
      by_cases hj : j = angleImg N r m
      · subst hj
        simp only [ite_true, true_and, one_mul, angleImg_val, hpred m.val m.val_lt]
      · rw [ite_eq_right (fun h => hj h.1), ite_eq_right hj, zero_mul]
    · intro k _ hk; rw [divProj_apply, ite_eq_right (fun h => hk h.1), mul_zero]
    · simp
    · intro k _ hk; rw [angleIsometry_apply, ite_eq_right hk, mul_zero]
    · simp

/-- Residue-lift isometry `(V_{N, rN} g)(k) = r^{-1/2} g(k mod N)` (Theorem 6.7). -/
def residueIsometry (N r : ℕ) [NeZero N] [NeZero r] : Matrix (ZMod (r * N)) (ZMod N) ℂ :=
  Matrix.of fun k m => if residueImg N r k = m then (Real.sqrt (r : ℝ) : ℂ)⁻¹ else 0

lemma residueIsometry_apply {N r : ℕ} [NeZero N] [NeZero r] (k : ZMod (r * N)) (m : ZMod N) :
    residueIsometry N r k m =
      if residueImg N r k = m then (Real.sqrt (r : ℝ) : ℂ)⁻¹ else 0 := rfl

theorem residueIsometry_isometry (N r : ℕ) [NeZero N] [NeZero r] :
    (residueIsometry N r)ᴴ * residueIsometry N r = 1 := by
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  ext m₁ m₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases h : m₁ = m₂
  · subst h
    rw [ite_eq_left rfl]
    have hsum :
        ∑ k : ZMod (r * N),
          (residueIsometry N r)ᴴ m₁ k * residueIsometry N r k m₁ =
        ∑ k ∈ Finset.univ.filter (fun k : ZMod (r * N) => residueImg N r k = m₁),
          (r : ℂ)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [conjTranspose_apply, residueIsometry_apply]
      by_cases hk : residueImg N r k = m₁
      · rw [ite_eq_left hk, ite_eq_left hk, star_inv_sqrt,
          inv_sqrt_sq (r : ℝ) (Nat.cast_nonneg r), Complex.ofReal_natCast]
      · rw [ite_eq_right hk, ite_eq_right hk, star_zero, zero_mul]
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    have hcard :
        (Finset.univ.filter (fun k : ZMod (r * N) => residueImg N r k = m₁)).card =
          (Finset.range r).card := by
      refine Finset.card_bij
        (fun k _ => k.val / N)
        ?_ ?_ ?_
      · intro k _
        rw [Finset.mem_range]
        exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.val_lt (mul_comm r N))
      · intro k₁ hk₁ k₂ hk₂ hdiv
        have h1 : residueImg N r k₁ = m₁ := (Finset.mem_filter.mp hk₁).2
        have h2 : residueImg N r k₂ = m₁ := (Finset.mem_filter.mp hk₂).2
        have hm1 : k₁.val % N = m₁.val := by
          have hv := congrArg ZMod.val h1
          dsimp [residueImg] at hv
          rwa [ZMod.val_natCast] at hv
        have hm2 : k₂.val % N = m₁.val := by
          have hv := congrArg ZMod.val h2
          dsimp [residueImg] at hv
          rwa [ZMod.val_natCast] at hv
        apply ZMod.val_injective (r * N)
        have hdiv' : k₁.val / N = k₂.val / N := hdiv
        rw [← Nat.div_add_mod k₁.val N, ← Nat.div_add_mod k₂.val N, hdiv', hm1, hm2]
      · intro q hq
        have hlt : q * N + m₁.val < r * N := by
          have hq' : q + 1 ≤ r := Nat.succ_le_of_lt (Finset.mem_range.mp hq)
          have hm' : m₁.val < N := m₁.val_lt
          nlinarith
        refine ⟨((q * N + m₁.val : ℕ) : ZMod (r * N)), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          dsimp [residueImg]
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          push_cast
          rw [ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
        · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, mul_comm q N,
            Nat.mul_add_div (Nat.pos_of_ne_zero (NeZero.ne N)),
            Nat.div_eq_of_lt m₁.val_lt, add_zero]
    rw [hcard, Finset.card_range, mul_inv_cancel₀ hrC]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [conjTranspose_apply, residueIsometry_apply, residueIsometry_apply]
    by_cases h1 : residueImg N r k = m₁
    · have h2 : residueImg N r k ≠ m₂ := fun h2 => h (h1.symm.trans h2)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, star_zero, zero_mul]

/-- Finite Fourier transport `F_{rN} J_{N, rN} = V_{N, rN} F_N` (Theorem 6.7). -/
theorem dft_angleIsometry (N r : ℕ) [NeZero N] [NeZero r] :
    dftMatrix (r * N) * angleIsometry N r = residueIsometry N r * dftMatrix N := by
  ext k m
  rw [Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single (angleImg N r m),
    Finset.sum_eq_single (residueImg N r k)]
  · simp only [dftMatrix_apply, angleIsometry_apply, residueIsometry_apply, ite_true, mul_one]
    dsimp [angleImg, residueImg]
    rw [character_refinement, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg r),
      Complex.ofReal_mul, mul_inv, mul_assoc]
  · intro l _ hl
    rw [residueIsometry_apply, ite_eq_right (Ne.symm hl), zero_mul]
  · simp
  · intro j _ hj
    rw [angleIsometry_apply, ite_eq_right hj, mul_zero]
  · simp

/-- Residue-lift intertwining `P_d^{rN} V_{N, rN} = V_{N, rN} P_d^N`. -/
theorem divProj_intertwine_residueIsometry {N r d : ℕ} [NeZero N] [NeZero r] (hd : d ∣ N) :
    divProj (r * N) d * residueIsometry N r = residueIsometry N r * divProj N d := by
  ext k m
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single k, Finset.sum_eq_single m]
  · simp only [divProj_apply, residueIsometry_apply, true_and]
    by_cases hkm : residueImg N r k = m
    · subst hkm
      rw [ite_eq_left rfl]
      have hval : (residueImg N r k).val = k.val % N := by
        dsimp [residueImg]; rw [ZMod.val_natCast]
      simp only [hval, residue_pullback hd k.val]
      by_cases hk : d ∣ k.val <;> simp [hk]
    · rw [ite_eq_right hkm, mul_zero, zero_mul]
  · intro l _ hl; rw [divProj_apply, ite_eq_right (fun h => hl h.1), mul_zero]
  · simp
  · intro l _ hl; rw [divProj_apply, ite_eq_right (fun h => hl h.1.symm), zero_mul]
  · simp

/-- Fourier divisibility projection intertwines with `J`: `Q_e^{rN} J = J Q_e^N` (Prop. 6.3). -/
theorem dualDivProj_intertwine_angleIsometry {N r e : ℕ} [NeZero N] [NeZero r] (he : e ∣ N) :
    dualDivProj (r * N) e * angleIsometry N r = angleIsometry N r * dualDivProj N e := by
  unfold dualDivProj
  have h1 : (dftMatrix (r * N))ᴴ * divProj (r * N) e * dftMatrix (r * N) * angleIsometry N r =
      (dftMatrix (r * N))ᴴ * (divProj (r * N) e * residueIsometry N r) * dftMatrix N := by
    rw [Matrix.mul_assoc ((dftMatrix (r * N))ᴴ * divProj (r * N) e), dft_angleIsometry]
    simp only [Matrix.mul_assoc]
  rw [h1, divProj_intertwine_residueIsometry he]
  have hV : (dftMatrix (r * N))ᴴ * residueIsometry N r = angleIsometry N r * (dftMatrix N)ᴴ := by
    have h := congrArg (fun M => (dftMatrix (r * N))ᴴ * M * (dftMatrix N)ᴴ) (dft_angleIsometry N r)
    simp only [Matrix.mul_assoc] at h
    rw [← Matrix.mul_assoc (dftMatrix (r * N))ᴴ (dftMatrix (r * N)),
      dftMatrix_conjTranspose_mul_self, Matrix.one_mul,
      dftMatrix_mul_conjTranspose, Matrix.mul_one] at h
    exact h.symm
  calc
    (dftMatrix (r * N))ᴴ * (residueIsometry N r * divProj N e) * dftMatrix N
      = ((dftMatrix (r * N))ᴴ * residueIsometry N r) * divProj N e * dftMatrix N := by
        simp only [Matrix.mul_assoc]
    _ = angleIsometry N r * ((dftMatrix N)ᴴ * divProj N e * dftMatrix N) := by
        rw [hV]; simp only [Matrix.mul_assoc]

/-! ### Half-turn polarity involution on the even null-free branch (`N ≡ 2 mod 4`) -/

/-- Half-turn shift `A_N |m⟩ = |m + N/2 mod N⟩`. -/
def halfTurnMatrix (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℂ :=
  dualCircleShiftMatrix ((N / 2 : ℕ) : ZMod N)

private lemma half_add_half {N : ℕ} (h2 : 2 ∣ N) :
    ((N / 2 : ℕ) : ZMod N) + ((N / 2 : ℕ) : ZMod N) = 0 := by
  rw [← Nat.cast_add, show N / 2 + N / 2 = N by omega, ZMod.natCast_self]

private lemma sub_half_sub_half {N : ℕ} (h2 : 2 ∣ N) (x : ZMod N) :
    x - ((N / 2 : ℕ) : ZMod N) - ((N / 2 : ℕ) : ZMod N) = x := by
  rw [sub_sub, half_add_half h2, sub_zero]

theorem halfTurnMatrix_sq {N : ℕ} [NeZero N] (h2 : 2 ∣ N) :
    halfTurnMatrix N * halfTurnMatrix N = 1 := by
  unfold halfTurnMatrix
  rw [dualCircleShiftMatrix_mul, half_add_half h2, dualCircleShiftMatrix_zero]

theorem halfTurnMatrix_conjTranspose {N : ℕ} [NeZero N] (h2 : 2 ∣ N) :
    (halfTurnMatrix N)ᴴ = halfTurnMatrix N := by
  ext i j
  rw [conjTranspose_apply, halfTurnMatrix, dualCircleShiftMatrix_apply, dualCircleShiftMatrix_apply]
  have hiff : i = j - ((N / 2 : ℕ) : ZMod N) ↔ j = i - ((N / 2 : ℕ) : ZMod N) := by
    constructor <;> intro h <;> subst h <;> exact (sub_half_sub_half h2 _).symm
  by_cases h : i = j - ((N / 2 : ℕ) : ZMod N)
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h), star_one]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h), star_zero]

/-- On `N ≡ 2 (mod 4)`, `A_N` fixes every Fourier divisibility projection `Q_e`. -/
theorem halfTurnMatrix_conj_dualDivProj {N e : ℕ} [NeZero N] (h2 : 2 ∣ N) (he : e ∣ N) :
    halfTurnMatrix N * dualDivProj N e * (halfTurnMatrix N)ᴴ = dualDivProj N e := by
  rw [halfTurnMatrix_conjTranspose h2, dualDivProj_eq_shift_avg he, Matrix.mul_smul,
    Matrix.smul_mul]
  congr 1
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold halfTurnMatrix
  rw [dualCircleShiftMatrix_mul, dualCircleShiftMatrix_mul, add_right_comm, half_add_half h2,
    zero_add]

/-- On `N ≡ 2 (mod 4)`, `A_N` commutes with every odd-divisor position projection `P_u`. -/
theorem halfTurnMatrix_conj_odd_divProj {N u : ℕ} [NeZero N] (h2 : 2 ∣ N)
    (hu : u ∣ N) (hodd : Odd u) :
    halfTurnMatrix N * divProj N u * (halfTurnMatrix N)ᴴ = divProj N u := by
  have hu_half : u ∣ N / 2 := by
    have hcop : u.Coprime 2 := hodd.coprime_two_left.symm
    have hmul : u ∣ 2 * (N / 2) := by rwa [Nat.mul_div_cancel' h2]
    exact hcop.dvd_of_dvd_mul_left hmul
  rw [halfTurnMatrix_conjTranspose h2]
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (j - ((N / 2 : ℕ) : ZMod N))]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (i - ((N / 2 : ℕ) : ZMod N))]
    · simp only [halfTurnMatrix, dualCircleShiftMatrix_apply, divProj_apply, ite_true, one_mul,
        sub_half_sub_half h2, mul_one]
      have heq_iff :
          (i - ((N / 2 : ℕ) : ZMod N) = j - ((N / 2 : ℕ) : ZMod N)) ↔ i = j := sub_left_inj
      have hdvd_iff : u ∣ (i - ((N / 2 : ℕ) : ZMod N)).val ↔ u ∣ i.val := by
        have hsub : ((((i - ((N / 2 : ℕ) : ZMod N)).val : ℤ)) : ZMod N) =
            ((((i.val : ℤ) - (N / 2 : ℕ) : ℤ)) : ZMod N) := by
          rw [Int.cast_natCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
            ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        have hdN : (N : ℤ) ∣ ((i - ((N / 2 : ℕ) : ZMod N)).val : ℤ) -
            ((i.val : ℤ) - (N / 2 : ℕ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
          exact sub_eq_zero.mpr hsub
        have huN : (u : ℤ) ∣ (N : ℤ) := by exact_mod_cast hu
        have huh : (u : ℤ) ∣ (N / 2 : ℕ) := by exact_mod_cast hu_half
        have hdu := dvd_trans huN hdN
        constructor <;> intro h <;> rw [← Int.ofNat_dvd] at h ⊢
        · have h1 : (u : ℤ) ∣ (i.val : ℤ) - (N / 2 : ℕ) := (dvd_sub_right h).mp hdu
          exact (dvd_sub_left huh).mp h1
        · exact (dvd_sub_left (dvd_sub h huh)).mp hdu
      simp only [heq_iff, hdvd_iff]
    · intro k _ hk; rw [halfTurnMatrix, dualCircleShiftMatrix_apply, ite_eq_right hk, zero_mul]
    · simp
  · intro k _ hk
    have hne : j ≠ k - ((N / 2 : ℕ) : ZMod N) := fun heq =>
      hk (by rw [heq, sub_half_sub_half h2])
    rw [halfTurnMatrix, dualCircleShiftMatrix_apply, ite_eq_right hne, mul_zero]
  · simp

/-- On `N ≡ 2 (mod 4)`, `A_N` maps `P_2` to its orthocomplement `I - P_2`. -/
theorem halfTurnMatrix_conj_divProj_two {N : ℕ} [NeZero N] (hN : N % 4 = 2) :
    halfTurnMatrix N * divProj N 2 * (halfTurnMatrix N)ᴴ = 1 - divProj N 2 := by
  have h2 : 2 ∣ N := by omega
  have hhalf_odd : (N / 2) % 2 = 1 := by omega
  rw [halfTurnMatrix_conjTranspose h2]
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (j - ((N / 2 : ℕ) : ZMod N))]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (i - ((N / 2 : ℕ) : ZMod N))]
    · simp only [halfTurnMatrix, dualCircleShiftMatrix_apply, divProj_apply, Matrix.sub_apply,
        Matrix.one_apply, ite_true, one_mul, sub_half_sub_half h2, mul_one]
      have heq_iff :
          (i - ((N / 2 : ℕ) : ZMod N) = j - ((N / 2 : ℕ) : ZMod N)) ↔ i = j := sub_left_inj
      have hparity : (2 ∣ (i - ((N / 2 : ℕ) : ZMod N)).val) ↔ ¬ (2 ∣ i.val) := by
        have hsub : ((((i - ((N / 2 : ℕ) : ZMod N)).val : ℤ)) : ZMod N) =
            ((((i.val : ℤ) - (N / 2 : ℕ) : ℤ)) : ZMod N) := by
          rw [Int.cast_natCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
            ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        have hdN : (N : ℤ) ∣ ((i - ((N / 2 : ℕ) : ZMod N)).val : ℤ) -
            ((i.val : ℤ) - (N / 2 : ℕ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
          exact sub_eq_zero.mpr hsub
        have h2N : (2 : ℤ) ∣ (N : ℤ) := by exact_mod_cast h2
        rcases dvd_trans h2N hdN with ⟨q, hq⟩
        omega
      simp only [heq_iff, hparity]
      by_cases hij : i = j
      · subst hij
        by_cases h2i : 2 ∣ i.val <;> simp [h2i]
      · simp [hij]
    · intro k _ hk; rw [halfTurnMatrix, dualCircleShiftMatrix_apply, ite_eq_right hk, zero_mul]
    · simp
  · intro k _ hk
    have hne : j ≠ k - ((N / 2 : ℕ) : ZMod N) := fun heq =>
      hk (by rw [heq, sub_half_sub_half h2])
    rw [halfTurnMatrix, dualCircleShiftMatrix_apply, ite_eq_right hne, mul_zero]
  · simp

/-- On `N ≡ 2 (mod 4)`, `A_N P_d A_N†` is orthogonal to `P_d` for every even divisor `d ∣ N`. -/
theorem halfTurnMatrix_conj_even_divProj_orth {N d : ℕ} [NeZero N] (hN : N % 4 = 2) (hd : 2 ∣ d) :
    (halfTurnMatrix N * divProj N d * (halfTurnMatrix N)ᴴ) * divProj N d = 0 := by
  have h2 : 2 ∣ N := by omega
  have hlcm : Nat.lcm 2 d = d := Nat.lcm_eq_right hd
  have hfac : divProj N d = divProj N 2 * divProj N d := by rw [divProj_mul, hlcm]
  have hfac2 : divProj N d = divProj N d * divProj N 2 := by rw [divProj_mul, Nat.lcm_comm, hlcm]
  have hsq : (halfTurnMatrix N)ᴴ * halfTurnMatrix N = 1 := by
    rw [halfTurnMatrix_conjTranspose h2, halfTurnMatrix_sq h2]
  have hmid : (halfTurnMatrix N * divProj N 2 * (halfTurnMatrix N)ᴴ) * divProj N 2 = 0 := by
    rw [halfTurnMatrix_conj_divProj_two hN, Matrix.sub_mul, Matrix.one_mul,
      divProj_mul_self, sub_self]
  calc
    (halfTurnMatrix N * divProj N d * (halfTurnMatrix N)ᴴ) * divProj N d
      = halfTurnMatrix N * (divProj N d * divProj N 2) * (halfTurnMatrix N)ᴴ *
          (divProj N 2 * divProj N d) := by
        conv_lhs =>
          arg 1; arg 1; arg 2; rw [hfac2]
        conv_lhs =>
          arg 2; rw [hfac]
    _ = halfTurnMatrix N * divProj N d * (halfTurnMatrix N)ᴴ *
          ((halfTurnMatrix N * divProj N 2 * (halfTurnMatrix N)ᴴ) * divProj N 2) *
          divProj N d := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (halfTurnMatrix N)ᴴ (halfTurnMatrix N), hsq, Matrix.one_mul]
    _ = 0 := by
        rw [hmid, Matrix.mul_zero, Matrix.zero_mul]

end

end DoubleSpacetimeTheory.Resolution
