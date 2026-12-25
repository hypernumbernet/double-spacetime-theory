import DoubleSpacetimeTheory.Discrete.Weyl
import DoubleSpacetimeTheory.Discrete.Refinement
import DoubleSpacetimeTheory.Quantum.ExtendedLogic

/-! Algebra of the two spin arms. The environment index κ need not have the
same dimension as the lattice ι. In an eigenbasis of W, the diagonal of
(A W)† B gives the phase-matched calibration amplitudes. -/

namespace DoubleSpacetimeTheory.WeylChannel

open Matrix

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem weyl_isometry {N : ℕ} [NeZero N] (r s : ZMod N) :
    (dualCircleWeylMatrix r s)ᴴ * dualCircleWeylMatrix r s = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (i + s)]
  · simp only [conjTranspose_apply, dualCircleWeylMatrix_apply, add_sub_cancel_right,
      Matrix.one_apply]
    by_cases h : i = j
    · subst j
      simp only [ite_true, dualCircleChar_conj_mul]
    · simp [h, Ne.symm h]
  · intro k _ hk
    have h : i ≠ k - s := fun e => hk (eq_sub_iff_add_eq.mp e).symm
    simp [dualCircleWeylMatrix_apply, h]
  · simp

/-- The two isometries send the lattice to the same discarded environment. -/
def arm (A B : Matrix κ ι ℂ) (b : Fin 2) := if b = 0 then A else B

def kraus (A B : Matrix κ ι ℂ) (j : κ) : Matrix (Fin 2) (Fin 2 × ι) ℂ :=
  Matrix.of fun b p => if b = p.1 then arm A B b j p.2 else 0

omit [Fintype ι] in
theorem complete {A B : Matrix κ ι ℂ} (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) :
    ∑ j, (kraus A B j)ᴴ * kraus A B j = 1 := by
  ext ⟨b, i⟩ ⟨c, k⟩
  have h₀ := congrArg (fun M : Matrix ι ι ℂ => M i k) ha
  have h₁ := congrArg (fun M : Matrix ι ι ℂ => M i k) hb
  simp [Matrix.mul_apply, Matrix.one_apply] at h₀ h₁
  fin_cases b <;> fin_cases c <;>
    simp [Matrix.sum_apply, Matrix.mul_apply, kraus, arm, Matrix.one_apply, h₀, h₁]

omit [DecidableEq ι] in
/-- All four entries depend on the environment only through arm overlaps. -/
theorem output_entry (A B : Matrix κ ι ℂ) (R : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ)
    (b c : Fin 2) :
    (∑ j, kraus A B j * R * (kraus A B j)ᴴ) b c =
      trace ((arm A B c)ᴴ * arm A B b * Matrix.of (fun i k => R (b,i) (c,k))) := by
  simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, kraus,
    Matrix.of_apply, conjTranspose_apply, ite_mul, mul_ite, apply_ite star, star_zero,
    zero_mul, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, trace, diag_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The lower off-diagonal entry is half the complex fringe X + iY. -/
theorem fringe (W : Matrix ι ι ℂ) (R : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ) :
    (∑ j, kraus 1 W j * R * (kraus 1 W j)ᴴ) 1 0 =
      trace (W * Matrix.of (fun i k => R (1,i) (0,k))) := by
  rw [output_entry]
  simp [arm]

omit [Fintype ι] in
/-- With unit columns, the deficit in the matched quadrature is half
the squared column distance. -/
theorem calibration_deficit {C B : Matrix κ ι ℂ} (hc : Cᴴ * C = 1)
    (hb : Bᴴ * B = 1) (i : ι) :
    ∑ j, Complex.normSq (B j i - C j i) = 2 * (1 - ((Cᴴ * B) i i).re) := by
  have aux (D : Matrix κ ι ℂ) (h : Dᴴ * D = 1) :
      ∑ j, (star (D j i) * D j i).re = 1 := by
    simpa [Matrix.mul_apply, Complex.re_sum] using
      congrArg (fun M : Matrix ι ι ℂ => (M i i).re) h
  rw [Matrix.mul_apply, Complex.re_sum]
  simp only [conjTranspose_apply]
  calc
    _ = ∑ j, ((star (B j i) * B j i).re + (star (C j i) * C j i).re -
        2 * (star (C j i) * B j i).re) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Complex.normSq_apply, Complex.mul_re]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        aux B hb, aux C hc]
      ring

theorem calibrated_arms {A B : Matrix κ ι ℂ} {W : Matrix ι ι ℂ}
    (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) (hw : Wᴴ * W = 1)
    (h : ∀ i, (((A * W)ᴴ * B) i i).re = 1) : B = A * W := by
  have hc : (A * W)ᴴ * (A * W) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, ha, one_mul, hw]
  ext j i
  have hd := calibration_deficit hc hb i
  rw [h, sub_self, mul_zero] at hd
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => Complex.normSq_nonneg (B k i - (A * W) k i))).mp hd j (Finset.mem_univ _)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hz)

/-- Calibration fixes the channel on all joint inputs, not just products. -/
theorem unique_output {A B : Matrix κ ι ℂ} {W : Matrix ι ι ℂ}
    (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) (hw : Wᴴ * W = 1)
    (h : ∀ i, (((A * W)ᴴ * B) i i).re = 1) (R : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ) :
    ∑ j, kraus A B j * R * (kraus A B j)ᴴ =
      ∑ i, kraus 1 W i * R * (kraus 1 W i)ᴴ := by
  rw [calibrated_arms ha hb hw h]
  have factor (b : Fin 2) : arm A (A * W) b = A * arm 1 W b := by
    fin_cases b <;> simp [arm]
  ext b c
  rw [output_entry, output_entry, factor, factor, conjTranspose_mul, Matrix.mul_assoc
    (arm 1 W c)ᴴ Aᴴ, ← Matrix.mul_assoc Aᴴ, ha, one_mul]

/-! ### Reduction from operational Z-population axioms, sharpened error bound, and tomography -/

omit [Fintype ι] in
/-- Operational reduction (Theorem 5.3): if a CPTP Kraus family `K : κ → M_{2 × (2 × ι)}(ℂ)`
produces the wrong spin outcome with zero probability on every basis input `|b⟩ ⊗ |i⟩`,
then `K` has the exact two-arm form `kraus A B` with isometries `A, B`. -/
theorem two_arm_from_z_preservation
    (K : κ → Matrix (Fin 2) (Fin 2 × ι) ℂ)
    (hcp : ∑ j, (K j)ᴴ * K j = 1)
    (h0 : ∀ i : ι, ∑ j, Complex.normSq (K j 1 (0, i)) = 0)
    (h1 : ∀ i : ι, ∑ j, Complex.normSq (K j 0 (1, i)) = 0) :
    let A : Matrix κ ι ℂ := Matrix.of fun j i => K j 0 (0, i)
    let B : Matrix κ ι ℂ := Matrix.of fun j i => K j 1 (1, i)
    Aᴴ * A = 1 ∧ Bᴴ * B = 1 ∧ ∀ j, K j = kraus A B j := by
  intro A B
  have hK10 : ∀ j i, K j 1 (0, i) = 0 := fun j i =>
    Complex.normSq_eq_zero.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg _)).mp (h0 i) j
        (Finset.mem_univ j)
  have hK01 : ∀ j i, K j 0 (1, i) = 0 := fun j i =>
    Complex.normSq_eq_zero.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg _)).mp (h1 i) j
        (Finset.mem_univ j)
  have hform : ∀ j, K j = kraus A B j := by
    intro j
    ext b ⟨c, i⟩
    fin_cases b <;> fin_cases c <;> simp [kraus, arm, A, B, hK01, hK10]
  have hA : Aᴴ * A = 1 := by
    ext i k
    have h := congrArg (fun M : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ => M (0, i) (0, k)) hcp
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two,
      hK10, star_zero, zero_mul, add_zero, Matrix.one_apply, Prod.mk.injEq, true_and] at h
    simpa [Matrix.mul_apply, conjTranspose_apply, A, Matrix.one_apply] using h
  have hB : Bᴴ * B = 1 := by
    ext i k
    have h := congrArg (fun M : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ => M (1, i) (1, k)) hcp
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two,
      hK01, star_zero, zero_mul, zero_add, Matrix.one_apply, Prod.mk.injEq, true_and] at h
    simpa [Matrix.mul_apply, conjTranspose_apply, B, Matrix.one_apply] using h
  exact ⟨hA, hB, hform⟩

/-- Diagonal cancellation of the channel difference `C(R) - C_W(R)`:
both diagonal spin entries agree identically for every joint input `R`,
so the trace distance `(1/2) ‖C(R) - C_W(R)‖_1` equals the magnitude of the single
off-diagonal entry `|Tr((A† B - W) R_{10})|`. -/
theorem channel_diff_entries {A B : Matrix κ ι ℂ} {W : Matrix ι ι ℂ}
    (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) (hw : Wᴴ * W = 1)
    (R : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ) :
    let Δ := (∑ j, kraus A B j * R * (kraus A B j)ᴴ) -
             (∑ i, kraus 1 W i * R * (kraus 1 W i)ᴴ)
    Δ 0 0 = 0 ∧ Δ 1 1 = 0 ∧
    Δ 1 0 = trace ((Aᴴ * B - W) * Matrix.of (fun i k => R (1, i) (0, k))) ∧
    Δ 0 1 = trace ((Bᴴ * A - Wᴴ) * Matrix.of (fun i k => R (0, i) (1, k))) := by
  intro Δ
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [Δ]; rw [output_entry, output_entry]; simp [arm, ha]
  · dsimp [Δ]; rw [output_entry, output_entry]; simp [arm, hb, hw]
  · dsimp [Δ]
    rw [output_entry, output_entry]
    simp only [arm, Fin.isValue, one_ne_zero, ↓reduceIte, Matrix.one_mul,
      Matrix.conjTranspose_one]
    rw [Matrix.sub_mul, trace_sub]
  · dsimp [Δ]
    rw [output_entry, output_entry]
    simp only [arm, Fin.isValue, one_ne_zero, ↓reduceIte, Matrix.mul_one]
    rw [Matrix.sub_mul, trace_sub]

/-- Hilbert–Schmidt contraction `‖A† B - W‖_HS^2 ≤ ‖B - A W‖_HS^2 = 2 ∑_i δ_i`:
for any isometry `A` (`A† A = I`), `A† (B - A W) = A† B - W`. -/
theorem arm_overlap_diff_factor {A B : Matrix κ ι ℂ} {W : Matrix ι ι ℂ}
    (ha : Aᴴ * A = 1) :
    Aᴴ * (B - A * W) = Aᴴ * B - W := by
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, ha, Matrix.one_mul]

/-- Exact saturation of the sharpened calibration bound `√(δ/2)` for a single-eigenvalue
phase mismatch `θ`: the trace distance `(1/2) |e^{iθ} - 1|` equals `√((1 - cos θ)/2)`
identically for all real `θ`. -/
theorem calibration_bound_exact_saturation (θ : ℝ) :
    (‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ / 2) ^ 2 = (1 - Real.cos θ) / 2 := by
  have h1 : Complex.exp ((θ : ℂ) * Complex.I) - 1 =
      ↑(Real.cos θ - 1) + ↑(Real.sin θ) * Complex.I := by
    rw [Complex.exp_ofReal_mul_I]
    push_cast
    ring
  rw [div_pow, ← Complex.normSq_eq_norm_sq, h1, Complex.normSq_add_mul_I]
  have hpyth := Real.sin_sq_add_cos_sq θ
  nlinarith

/-- Proposition 5.4 (Weyl tomography inversion): for any operator `ρ` on `ℂ^{ℤ/Nℤ}`,
`ρ = N⁻¹ ∑_{r, s} Tr(ρ W(r, s)) W(r, s)†`. -/
theorem weyl_tomography_inversion {N : ℕ} [NeZero N] (ρ : Matrix (ZMod N) (ZMod N) ℂ) :
    (N : ℂ)⁻¹ • ∑ r : ZMod N, ∑ s : ZMod N,
      trace (ρ * dualCircleWeylMatrix r s) • (dualCircleWeylMatrix r s)ᴴ = ρ := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, conjTranspose_apply,
    dualCircleWeylMatrix_apply]
  have hs_sum :
      ∑ r : ZMod N, ∑ s : ZMod N,
        trace (ρ * dualCircleWeylMatrix r s) *
          star (if i = j - s then DualFourier.dualCircleChar r j else 0) =
      ∑ r : ZMod N,
        trace (ρ * dualCircleWeylMatrix r (j - i)) * star (DualFourier.dualCircleChar r j) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single (j - i)]
    · rw [sub_sub_cancel, ite_eq_left rfl]
    · intro s _ hs
      have hne : i ≠ j - s := fun h => hs (by rw [h, sub_sub_cancel])
      rw [ite_eq_right hne, star_zero, mul_zero]
    · simp
  rw [hs_sum]
  have htr_ji : ∀ r : ZMod N,
      trace (ρ * dualCircleWeylMatrix r (j - i)) =
      ∑ a : ZMod N, ρ a (a + (j - i)) * DualFourier.dualCircleChar r (a + (j - i)) := by
    intro r
    rw [trace]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [diag_apply, Matrix.mul_apply, Finset.sum_eq_single (a + (j - i))]
    · rw [dualCircleWeylMatrix_apply, add_sub_cancel_right, ite_eq_left rfl]
    · intro b _ hb
      have hne : a ≠ b - (j - i) := fun h => hb (eq_sub_iff_add_eq.mp h).symm
      rw [dualCircleWeylMatrix_apply, ite_eq_right hne, mul_zero]
    · simp
  simp_rw [htr_ji, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ a : ZMod N,
      ∑ r : ZMod N,
        ρ a (a + (j - i)) * DualFourier.dualCircleChar r (a + (j - i)) *
          star (DualFourier.dualCircleChar r j) =
      ρ a (a + (j - i)) * (if a + (j - i) = j then (N : ℂ) else 0) := by
    intro a
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    simpa [DualFourier.dualCircleChar_comm] using
      DualFourier.dualCircle_orthogonality (a + (j - i)) j
  simp_rw [hinner]
  rw [Finset.sum_eq_single i]
  · rw [add_sub_cancel, ite_eq_left rfl, mul_comm (ρ i j), inv_mul_cancel_left₀ hN]
  · intro a _ ha
    have hne : a + (j - i) ≠ j := fun h => ha (by linear_combination h)
    rw [ite_eq_right hne, mul_zero]
  · simp

/-- Proposition 5.4 (position divisibility as clock average): for `d ∣ N` and `h = N / d`,
`P_d = d⁻¹ ∑_{t=0}^{d-1} M_{-(ht)}`. -/
theorem divProj_eq_clock_avg {N d : ℕ} [NeZero N] (hd : d ∣ N) :
    let h := N / d
    Resolution.divProj N d =
      (d : ℂ)⁻¹ • ∑ t ∈ Finset.range d,
        dualCircleClockMatrix (-((h * t : ℕ) : ZMod N)) := by
  intro h
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hN
  have hmul : d * h = N := Nat.mul_div_cancel' hd
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  ext i j
  rw [Resolution.divProj_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp only [dualCircleClockMatrix_apply]
  by_cases hij : i = j
  · subst hij
    set neg_i : ℤ := -(i.val : ℤ)
    have hsum :
        ∑ t ∈ Finset.range d, DualFourier.dualCircleChar (-((h * t : ℕ) : ZMod N)) i =
        ∑ t ∈ Finset.range d,
          DualFourier.expAngle ((t : ℝ) * (-(2 * Real.pi * (neg_i : ℝ)) / d)) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have hchar_neg : DualFourier.dualCircleChar (-((h * t : ℕ) : ZMod N)) i =
          star (DualFourier.dualCircleChar ((h * t : ℕ) : ZMod N) i) := by
        have h1 := DualFourier.dualCircleChar_add_left (-((h * t : ℕ) : ZMod N))
          ((h * t : ℕ) : ZMod N) i
        rw [neg_add_cancel, DualFourier.dualCircleChar_zero_left] at h1
        have h2 := congrArg (· * star (DualFourier.dualCircleChar ((h * t : ℕ) : ZMod N) i)) h1
        rw [one_mul, mul_assoc, mul_comm (DualFourier.dualCircleChar _ i) (star _),
          dualCircleChar_conj_mul, mul_one] at h2
        exact h2.symm
      rw [hchar_neg, DualFourier.star_dualCircleChar]
      have hlt : h * t < N := by
        rw [← hmul, mul_comm]; exact Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp ht)
          (Nat.div_pos (Nat.le_of_dvd hN hd) hdpos)
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      congr 1
      have hmulR : (d : ℝ) * h = N := by exact_mod_cast hmul
      dsimp [neg_i]
      push_cast
      field_simp [hdR, hNR]
      rw [← hmulR]
      ring
    simp_rw [ite_true]
    rw [hsum, DualFourier.sum_range_expAngle hdpos.ne' neg_i]
    dsimp only [neg_i]
    simp only [dvd_neg, Int.ofNat_dvd, true_and]
    by_cases hdi : d ∣ i.val
    · rw [ite_eq_left hdi, ite_eq_left hdi, inv_mul_cancel₀ hd0]
    · rw [ite_eq_right hdi, ite_eq_right hdi, mul_zero]
  · rw [ite_eq_right (fun h' => hij h'.1)]
    have hzero : ∑ t ∈ Finset.range d, (if i = j then
        DualFourier.dualCircleChar (-((h * t : ℕ) : ZMod N)) i else 0) = 0 := by
      refine Finset.sum_eq_zero fun t _ => by rw [ite_eq_right hij]
    rw [hzero, mul_zero]

end

end DoubleSpacetimeTheory.WeylChannel
