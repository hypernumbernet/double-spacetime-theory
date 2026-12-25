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

/-! ### General remote marginal invariance, effect pullback bounds, and signed-time gap -/

/-- General finite-dimensional no-signalling for local nonselective CPTP channels
(Eq. `eq:remote-marginal`): for arbitrary input/output dimensions on Alice, arbitrary
joint state `ρ_AB`, and any fixed Bob effect `F_B`, tracing out Alice after applying
a local CPTP channel leaves Bob's expectation unchanged. -/
theorem remote_marginal_invariance {α α' β ι : Type*}
    [Fintype α] [Fintype α'] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq α']
    [DecidableEq β]
    (K : ι → Matrix α' α ℂ)
    (hK : ∑ j, (K j)ᴴ * K j = 1)
    (ρ : Matrix (α × β) (α × β) ℂ)
    (F : Matrix β β ℂ) :
    let lift (M : Matrix α' α ℂ) : Matrix (α' × β) (α × β) ℂ :=
      Matrix.of fun p q => if p.2 = q.2 then M p.1 q.1 else 0
    let idF_out : Matrix (α' × β) (α' × β) ℂ :=
      Matrix.of fun p q => if p.1 = q.1 then F p.2 q.2 else 0
    let idF_in : Matrix (α × β) (α × β) ℂ :=
      Matrix.of fun p q => if p.1 = q.1 then F p.2 q.2 else 0
    trace ((∑ j, lift (K j) * ρ * (lift (K j))ᴴ) * idF_out) =
      trace (ρ * idF_in) := by
  intro lift idF_out idF_in
  have hdual :
      trace ((∑ j, lift (K j) * ρ * (lift (K j))ᴴ) * idF_out) =
      trace (ρ * ∑ j, (lift (K j))ᴴ * idF_out * lift (K j)) := by
    rw [Finset.sum_mul, Finset.mul_sum, trace_sum, trace_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm (lift (K j))]
    simp only [Matrix.mul_assoc]
  rw [hdual]
  congr 2
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [Matrix.sum_apply]
  have hterm : ∀ j : ι,
      ((lift (K j))ᴴ * idF_out * lift (K j)) (a₁, b₁) (a₂, b₂) =
      ((K j)ᴴ * K j) a₁ a₂ * F b₁ b₂ := by
    intro j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hsum :
        ∑ a' : α', ∑ b' : β,
          ((lift (K j))ᴴ * idF_out) (a₁, b₁) (a', b') * lift (K j) (a', b') (a₂, b₂) =
        ∑ a' : α',
          ((lift (K j))ᴴ * idF_out) (a₁, b₁) (a', b₂) * K j a' a₂ := by
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_eq_single b₂]
      · simp [lift]
      · intro b' _ hb'; simp [lift, hb']
      · simp
    rw [hsum]
    have hleft : ∀ a' : α',
        ((lift (K j))ᴴ * idF_out) (a₁, b₁) (a', b₂) = star (K j a' a₁) * F b₁ b₂ := by
      intro a'
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a']
      · rw [Finset.sum_eq_single b₁]
        · simp [lift, idF_out, conjTranspose_apply]
        · intro b'' _ hb''; simp [lift, conjTranspose_apply, hb'']
        · simp
      · intro a'' _ ha''
        refine Finset.sum_eq_zero fun b'' _ => ?_
        simp [idF_out, ha'']
      · simp
    simp_rw [hleft, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [conjTranspose_apply]
    ring
  simp_rw [hterm, ← Finset.sum_mul, ← Matrix.sum_apply, hK, Matrix.one_apply]
  dsimp [idF_in]
  by_cases ha : a₁ = a₂ <;> simp [ha]

/-- Pullback of a bounded effect `0 ≤ E ≤ I` along a trace-preserving Kraus family
stays in `[0, I]` and maps `I - E` to `I - F`. -/
theorem kraus_pullback_effect {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α]
    [DecidableEq β]
    (K : ι → Matrix β α ℂ) (hK : ∑ j, (K j)ᴴ * K j = 1)
    (E : Matrix β β ℂ)
    (hE0 : ∀ w : β → ℂ, 0 ≤ (dotProduct (star w) (E *ᵥ w)).re)
    (hE1 : ∀ w : β → ℂ, (dotProduct (star w) (E *ᵥ w)).re ≤ (dotProduct (star w) w).re) :
    let F := ∑ j, (K j)ᴴ * E * K j
    (∀ v : α → ℂ, 0 ≤ (dotProduct (star v) (F *ᵥ v)).re) ∧
    (∀ v : α → ℂ, (dotProduct (star v) (F *ᵥ v)).re ≤ (dotProduct (star v) v).re) ∧
    ∑ j, (K j)ᴴ * (1 - E) * K j = 1 - F := by
  intro F
  have hquad : ∀ (v : α → ℂ),
      dotProduct (star v) (F *ᵥ v) = ∑ j, dotProduct (star (K j *ᵥ v)) (E *ᵥ (K j *ᵥ v)) := by
    intro v
    dsimp [F]
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec, vecMul_conjTranspose, star_star]
  have hnorm : ∀ (v : α → ℂ),
      ∑ j, dotProduct (star (K j *ᵥ v)) (K j *ᵥ v) = dotProduct (star v) v := by
    intro v
    have h1 : ∀ j, dotProduct (star (K j *ᵥ v)) (K j *ᵥ v) =
        dotProduct (star v) (((K j)ᴴ * K j) *ᵥ v) := by
      intro j
      symm
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
    simp_rw [h1, ← dotProduct_sum, ← Matrix.sum_mulVec, hK, Matrix.one_mulVec]
  refine ⟨?_, ?_, ?_⟩
  · intro v
    rw [hquad v, Complex.re_sum]
    exact Finset.sum_nonneg fun j _ => hE0 (K j *ᵥ v)
  · intro v
    rw [hquad v, Complex.re_sum, ← hnorm v, Complex.re_sum]
    exact Finset.sum_le_sum fun j _ => hE1 (K j *ᵥ v)
  · simp_rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Finset.sum_sub_distrib, hK]
    rfl

/-- Signed-time example (Eq. `eq:signed-gap`): exact gap for `p = (1+Ω)/2, q = (1-Ω)/2`
at `t = 1/2`. -/
theorem signed_time_reweighting_gap {a b Ω : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hΩ : Ω ∈ Set.Icc (-1 : ℝ) 1) :
    let p := (1 + Ω) / 2
    let q := (1 - Ω) / 2
    biasedYes a b (1 / 2) - (biasedYes a b p + biasedYes a b q) / 2 =
      2 * a * b * (a - b) * Ω ^ 2 / ((a + b) * ((a + b) ^ 2 - (a - b) ^ 2 * Ω ^ 2)) := by
  intro p q
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [p]; exact ⟨by linarith [hΩ.1], by linarith [hΩ.2]⟩
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [q]; exact ⟨by linarith [hΩ.2], by linarith [hΩ.1]⟩
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hgap := biasedYes_gap ha hb hp hq ht
  dsimp only at hgap
  have hs : 1 / 2 * p + (1 - 1 / 2) * q = 1 / 2 := by dsimp [p, q]; ring
  rw [hs] at hgap
  have hlhs : biasedYes a b (1 / 2) - (biasedYes a b p + biasedYes a b q) / 2 =
      biasedYes a b (1 / 2) - (1 / 2 * biasedYes a b p + (1 - 1 / 2) * biasedYes a b q) := by
    ring
  rw [hlhs, hgap]
  have hds : biasDen a b (1 / 2) = (a + b) / 2 := by unfold biasDen; ring
  have hdpq : biasDen a b p * biasDen a b q = ((a + b) ^ 2 - (a - b) ^ 2 * Ω ^ 2) / 4 := by
    unfold biasDen; dsimp [p, q]; ring
  have hden_pos1 : 0 < a + b := by linarith
  have hden_pos2 : 0 < (a + b) ^ 2 - (a - b) ^ 2 * Ω ^ 2 := by
    have hdp := biasDen_pos ha hb hp
    have hdq := biasDen_pos ha hb hq
    have := mul_pos hdp hdq
    linarith [hdpq]
  rw [mul_assoc (biasDen a b (1 / 2)), hds, hdpq]
  have hpq : p - q = Ω := by dsimp [p, q]; ring
  rw [hpq]
  field_simp [hden_pos1.ne', hden_pos2.ne']
  ring

/-- Ordinary postselection accepts yes/no outcomes with rates proportional to `a, b`,
weighting ensemble member `i` by `w_i D(p_i)`. The resulting conditional yes rate
equals `h(∑ w_i p_i)` and is therefore independent of the ensemble decomposition. -/
theorem postselection_decomposition_independent {ι : Type*} [Fintype ι]
    {a b : ℝ} (w p : ι → ℝ) (hw : ∑ i, w i = 1) :
    (∑ i, w i * (a * p i)) / (∑ i, w i * biasDen a b (p i)) =
      biasedYes a b (∑ i, w i * p i) := by
  unfold biasedYes biasDen
  have hnum : ∑ i, w i * (a * p i) = a * ∑ i, w i * p i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hden : ∑ i, w i * (a * p i + b * (1 - p i)) =
      a * (∑ i, w i * p i) + b * (1 - ∑ i, w i * p i) := by
    have h1 : ∀ i, w i * (a * p i + b * (1 - p i)) =
        (a - b) * (w i * p i) + b * w i := fun i => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hw]
    ring
  rw [hnum, hden]

/-- Uniqueness of the Hermitian trace representation: if `Tr(A F₁) = Tr(A F₂)` for all
Hermitian `A` (in fact all matrices), then `F₁ = F₂`. -/
theorem trace_representation_unique {n : ℕ} {F₁ F₂ : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ A : Matrix (Fin n) (Fin n) ℂ, Aᴴ = A → (trace (A * F₁)).re = (trace (A * F₂)).re)
    (hF₁ : F₁ᴴ = F₁) (hF₂ : F₂ᴴ = F₂) : F₁ = F₂ := by
  set D := F₁ - F₂
  have hD_herm : Dᴴ = D := by dsimp [D]; rw [conjTranspose_sub, hF₁, hF₂]
  have htr : (trace (D * D)).re = 0 := by
    have h1 := h D hD_herm
    dsimp [D] at h1 ⊢
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re, sub_eq_zero]
    exact h1
  have hsum : (trace (D * D)).re = ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (D i j) := by
    rw [trace, Finset.sum_comm]
    simp only [diag_apply, Matrix.mul_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hji : D j i = star (D i j) := by
      have := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M j i) hD_herm
      simpa [conjTranspose_apply] using this.symm
    rw [hji, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, Complex.norm_conj]
  rw [hsum] at htr
  ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ =>
    Finset.sum_nonneg fun j' _ => Complex.normSq_nonneg (D i' j'))).mp htr i (Finset.mem_univ i)
  have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ =>
    Complex.normSq_nonneg (D i j'))).mp hi j (Finset.mem_univ j)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hij)

end DoubleSpacetimeTheory
