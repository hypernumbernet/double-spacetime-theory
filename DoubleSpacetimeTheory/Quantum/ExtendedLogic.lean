import DoubleSpacetimeTheory.Quantum.Entanglement

/-! Algebraic core of Problem 2 of `dst-extended-quantum-logic.tex`.
The trace identities do not require positivity. For probabilities, the input is a
density matrix and the fixed observable is an effect. Local two-spinor channels
are covered by `cptp_channel_exact_no_signalling` in `CollapseGravity`. -/

open Matrix

namespace DoubleSpacetimeTheory

variable {m n r : ℕ}

/-- The measurement, including any geometry used to choose it, stays fixed. -/
theorem fixed_trace_affine (ρ σ F : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    (trace ((t • ρ + (1 - t) • σ) * F)).re =
      t * (trace (ρ * F)).re + (1 - t) * (trace (σ * F)).re := by
  simp only [Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul,
    Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

/-- The dual maps an output observable to the input, even for rectangular Kraus maps. -/
theorem kraus_trace_duality (K : Fin r → Matrix (Fin m) (Fin n) ℂ)
    (ρ : Matrix (Fin n) (Fin n) ℂ) (E : Matrix (Fin m) (Fin m) ℂ) :
    trace ((∑ i, K i * ρ * (K i)ᴴ) * E) =
      trace (ρ * ∑ i, (K i)ᴴ * E * K i) := by
  rw [Finset.sum_mul, Finset.mul_sum, trace_sum, trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (K i)]
  simp only [Matrix.mul_assoc]

/-- Time and the three spatial coordinates are expectations of I, X, Y, Z. -/
def spinCoordinate : Fin 4 → TwoSpinor :=
  ![1, pauliDot 1 0 0, pauliDot 0 1 0, pauliDot 0 0 1]

/-- No normalization is needed: the trace records the intensity of the spinor. -/
theorem lightConeFilter_trace (u : DualSpinor) (i : Fin 4) :
    lightConeFilter u i = (trace (prodState u (star u) * spinCoordinate i)).re := by
  fin_cases i <;>
    simp [lightConeFilter, spinCoordinate, prodState, pauliDot, Matrix.trace,
      Matrix.mul_apply, Fin.sum_univ_two, Complex.normSq_apply, Complex.mul_re,
      Complex.mul_im] <;> ring

/-- Normalization of the two positive outcome weights. -/
def biasDen (a b p : ℝ) : ℝ := a * p + b * (1 - p)

noncomputable def biasedYes (a b p : ℝ) : ℝ := a * p / biasDen a b p

lemma biasDen_pos {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    0 < biasDen a b p := by
  rcases hp with ⟨hp₀, hp₁⟩
  unfold biasDen
  rcases hp₀.eq_or_lt with h | h
  · subst p
    simpa using hb
  · exact add_pos_of_pos_of_nonneg (mul_pos ha h) (mul_nonneg hb.le (sub_nonneg.mpr hp₁))

/-- Exact discrepancy between biasing the mixture and averaging biased components. -/
theorem biasedYes_gap {a b p q t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let s := t * p + (1 - t) * q
    biasedYes a b s - (t * biasedYes a b p + (1 - t) * biasedYes a b q) =
      a * b * (a - b) * t * (1 - t) * (p - q)^2 /
        (biasDen a b s * biasDen a b p * biasDen a b q) := by
  intro s
  have h₀ := ht.1
  have h₁ := sub_nonneg.mpr ht.2
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact add_nonneg (mul_nonneg h₀ hp.1) (mul_nonneg h₁ hq.1)
    · dsimp [s]
      linarith [mul_le_mul_of_nonneg_left hp.2 h₀, mul_le_mul_of_nonneg_left hq.2 h₁]
  have dp := biasDen_pos ha hb hp
  have dq := biasDen_pos ha hb hq
  have ds := biasDen_pos ha hb hs
  unfold biasedYes
  field_simp
  unfold biasDen
  dsimp [s]
  ring

/-- For a proper mixture, the gap vanishes exactly for equal weights or equal inputs. -/
theorem biasedYes_affine_iff {a b p q t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    biasedYes a b (t * p + (1 - t) * q) =
      t * biasedYes a b p + (1 - t) * biasedYes a b q ↔ a = b ∨ p = q := by
  have h := biasedYes_gap ha hb hp hq (Set.Ioo_subset_Icc_self ht)
  dsimp only at h
  have hs : 0 < biasDen a b (t * p + (1 - t) * q) := by
    have he : biasDen a b (t * p + (1 - t) * q) =
        t * biasDen a b p + (1 - t) * biasDen a b q := by unfold biasDen; ring
    rw [he]
    exact add_pos (mul_pos ht.1 (biasDen_pos ha hb hp))
      (mul_pos (sub_pos.mpr ht.2) (biasDen_pos ha hb hq))
  rw [← sub_eq_zero, h, div_eq_zero_iff]
  simp [ha.ne', hb.ne', ht.1.ne', (sub_pos.mpr ht.2).ne', hs.ne',
    (biasDen_pos ha hb hp).ne', (biasDen_pos ha hb hq).ne', sub_eq_zero]

end DoubleSpacetimeTheory
