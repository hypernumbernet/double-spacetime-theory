import DoubleSpacetimeTheory.Discrete.Factorization
import DoubleSpacetimeTheory.Discrete.Refinement
import DoubleSpacetimeTheory.Discrete.Weyl
import DoubleSpacetimeTheory.Kinematics.EllipticLevel
import DoubleSpacetimeTheory.Quantum.Dirac
import DoubleSpacetimeTheory.Quantum.Entanglement
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Explicit tensor isomorphisms, universal elliptic 8-divisibility, and spinor two-axis steps

This module formalizes the remaining algebraic and geometric theorems for
`papers/dst-arithmetic-tensor-geometry.tex`:
1. Full dual-Hilbert Wintner obstruction on `M_{2 N³}(ℂ)`.
2. Normalized unitary Fourier diagonalization of `T_{ℤ/Nℤ}` (weight `√N`) and `T_{(ℤ/Nℤ)³}`
   (weight `N^{3/2}`), CRT convolution-algebra / structure-tensor factorization, and monotone
   tensor restriction `T_{ℤ/Nℤ} ≤ T_{ℤ/(rN)ℤ}`.
3. Exact order `N` of the finite Weyl generators `S_1, M_1` and explicit basis-change tensor
   isomorphism `T_{Weyl, N} ≅ ⟨N, N, N⟩`.
4. Exact coboundary equivalence between the symmetric Weil-pairing tensor `T_{Weil, m}` (for
   odd `m`) and `T_{Weyl, m} ≅ ⟨m, m, m⟩`.
5. Universal `8 ∣ #E_g(𝔽_p)` for EVERY odd prime `p` and every admissible `g ∈ 𝔽_p \ {0, ±1}`,
   together with the exact 4-torsion branch dichotomy (`(0, 0) ∉ 2 E_g(𝔽_p)` when `p ≡ 3 mod 4`,
   whereas `(0, 0) ∈ 2 E_g(𝔽_p)` always when `p ≡ 1 mod 4`).
6. Exact two-axis dual-spinor flip probabilities `p_⊥(x, y) = p_⊥(y, x) = (1/2) sin²(2π/N) =
   (1/2) p_⊥(2)` and commutator `[R_x, R_y] = -2i sin²(π/N) σ_z`, strict timelikeness
   `Q(J(u, iu)) < 0` for `u ≠ 0`, and `Re((M_{-1})_{j,j}) = cos(2π j / N)`.
-/

namespace DoubleSpacetimeTheory

open Complex DualFourier Matrix Real Resolution WeierstrassCurve WeierstrassCurve.Affine
open scoped BigOperators Matrix

/-! ### 1. Full dual-Hilbert Wintner obstruction and normalized Fourier diagonalization -/

/-- Wintner trace obstruction on the full single-particle dual Hilbert space
`ℋ_dual(N) = ℂ² ⊗ ℋ_N^{⊗ 3}` of dimension `2 N³`. -/
theorem dst_wintner_dual_hilbert {N : ℕ} [NeZero N]
    (A B : Matrix (Fin (2 * N ^ 3)) (Fin (2 * N ^ 3)) ℂ) :
    A * B - B * A ≠ Complex.I • (1 : Matrix (Fin (2 * N ^ 3)) (Fin (2 * N ^ 3)) ℂ) := by
  have hpos : 0 < 2 * N ^ 3 := by
    have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    positivity
  exact wintner_no_finite_ccr hpos A B

/-- Unitary normalized Fourier diagonalization of the cyclic convolution tensor `T_{ℤ/Nℤ}`:
`(ℱ_N ⊗ ℱ_N ⊗ ℱ_N†)(T_{ℤ/Nℤ})_{k₁, k₂, k₃} = √N · δ_{k₁, k₃} δ_{k₂, k₃}`. -/
theorem cyclic_conv_unitary_fourier_diagonal {N : ℕ} [NeZero N] (k₁ k₂ k₃ : ZMod N) :
    ∑ a : ZMod N, ∑ b : ZMod N,
        dftMatrix N k₁ a * dftMatrix N k₂ b * (dftMatrix N)ᴴ k₃ (a + b) =
      if k₁ = k₃ ∧ k₂ = k₃ then (Real.sqrt (N : ℝ) : ℂ) else 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hsq : (Real.sqrt (N : ℝ) : ℂ) * Real.sqrt (N : ℝ) = (N : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hNpos.le, Complex.ofReal_natCast]
  have hsne : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hNpos).ne'
  have hterm : ∀ a b : ZMod N,
      dftMatrix N k₁ a * dftMatrix N k₂ b * (dftMatrix N)ᴴ k₃ (a + b) =
      ((Real.sqrt (N : ℝ) : ℂ)⁻¹) ^ 3 *
        (dualCircleChar k₁ a * dualCircleChar k₂ b * star (dualCircleChar k₃ (a + b))) := by
    intro a b
    rw [Matrix.conjTranspose_apply, dftMatrix_apply, dftMatrix_apply, dftMatrix_apply,
      star_mul, star_inv_sqrt, dualCircleChar_comm (a + b) k₃]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hchar :
      ∑ a : ZMod N, ∑ b : ZMod N,
          dualCircleChar k₁ a * dualCircleChar k₂ b * star (dualCircleChar k₃ (a + b)) =
        if k₁ = k₃ ∧ k₂ = k₃ then (N : ℂ) ^ 2 else 0 := by
    have hsplit : ∀ a b : ZMod N,
        dualCircleChar k₁ a * dualCircleChar k₂ b * star (dualCircleChar k₃ (a + b)) =
        (dualCircleChar k₁ a * star (dualCircleChar k₃ a)) *
          (dualCircleChar k₂ b * star (dualCircleChar k₃ b)) := by
      intro a b
      rw [dualCircleChar_add_right, star_mul]
      ring
    simp_rw [hsplit, ← Fintype.sum_mul_sum, dualCircle_orthogonality]
    by_cases h1 : k₁ = k₃ <;> by_cases h2 : k₂ = k₃ <;> simp [h1, h2, pow_two]
  rw [hchar]
  by_cases h : k₁ = k₃ ∧ k₂ = k₃
  · rw [ite_eq_left h, ite_eq_left h, ← hsq]
    field_simp [hsne]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- Three-axis unitary Fourier diagonalization of `T_{(ℤ/Nℤ)³}` with diagonal weight `N^{3/2}`. -/
theorem dualAngle_conv_unitary_fourier_diagonal {N : ℕ} [NeZero N]
    (k₁ k₂ k₃ : Fin 3 → ZMod N) :
    ∑ a : Fin 3 → ZMod N, ∑ b : Fin 3 → ZMod N,
        (∏ i : Fin 3, dftMatrix N (k₁ i) (a i)) *
        (∏ i : Fin 3, dftMatrix N (k₂ i) (b i)) *
        (∏ i : Fin 3, (dftMatrix N)ᴴ (k₃ i) (a i + b i)) =
      if k₁ = k₃ ∧ k₂ = k₃ then (Real.sqrt (N : ℝ) : ℂ) ^ 3 else 0 := by
  classical
  have hterm : ∀ a b : Fin 3 → ZMod N,
      (∏ i : Fin 3, dftMatrix N (k₁ i) (a i)) *
      (∏ i : Fin 3, dftMatrix N (k₂ i) (b i)) *
      (∏ i : Fin 3, (dftMatrix N)ᴴ (k₃ i) (a i + b i)) =
      ∏ i : Fin 3, (dftMatrix N (k₁ i) (a i) * dftMatrix N (k₂ i) (b i) *
        (dftMatrix N)ᴴ (k₃ i) (a i + b i)) := by
    intro a b
    simp [Finset.prod_mul_distrib]
  simp_rw [hterm]
  have hpair :
      ∑ a : Fin 3 → ZMod N, ∑ b : Fin 3 → ZMod N,
        ∏ i : Fin 3, (dftMatrix N (k₁ i) (a i) * dftMatrix N (k₂ i) (b i) *
          (dftMatrix N)ᴴ (k₃ i) (a i + b i)) =
      ∏ i : Fin 3, ∑ x : ZMod N × ZMod N,
        (dftMatrix N (k₁ i) x.1 * dftMatrix N (k₂ i) x.2 *
          (dftMatrix N)ᴴ (k₃ i) (x.1 + x.2)) := by
    rw [← Fintype.sum_prod_type']
    let e : (Fin 3 → ZMod N) × (Fin 3 → ZMod N) ≃ (Fin 3 → ZMod N × ZMod N) :=
      { toFun := fun p i => (p.1 i, p.2 i)
        invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hreidx :
        ∑ p : (Fin 3 → ZMod N) × (Fin 3 → ZMod N),
          ∏ i : Fin 3, (dftMatrix N (k₁ i) (p.1 i) * dftMatrix N (k₂ i) (p.2 i) *
            (dftMatrix N)ᴴ (k₃ i) (p.1 i + p.2 i)) =
        ∑ f : Fin 3 → ZMod N × ZMod N,
          ∏ i : Fin 3, (dftMatrix N (k₁ i) (f i).1 * dftMatrix N (k₂ i) (f i).2 *
            (dftMatrix N)ᴴ (k₃ i) ((f i).1 + (f i).2)) :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    rw [hreidx, ← Fintype.piFinset_univ]
    simpa using Finset.sum_prod_piFinset (Finset.univ : Finset (ZMod N × ZMod N))
      (fun i x => dftMatrix N (k₁ i) x.1 * dftMatrix N (k₂ i) x.2 *
        (dftMatrix N)ᴴ (k₃ i) (x.1 + x.2))
  rw [hpair]
  have hsingle : ∀ i : Fin 3,
      ∑ x : ZMod N × ZMod N,
        (dftMatrix N (k₁ i) x.1 * dftMatrix N (k₂ i) x.2 *
          (dftMatrix N)ᴴ (k₃ i) (x.1 + x.2)) =
      if k₁ i = k₃ i ∧ k₂ i = k₃ i then (Real.sqrt (N : ℝ) : ℂ) else 0 := by
    intro i
    rw [Fintype.sum_prod_type]
    exact cyclic_conv_unitary_fourier_diagonal (k₁ i) (k₂ i) (k₃ i)
  simp_rw [hsingle]
  by_cases h : k₁ = k₃ ∧ k₂ = k₃
  · rcases h with ⟨rfl, rfl⟩
    simp
  · rw [ite_eq_right h]
    have hex : ∃ i : Fin 3, ¬ (k₁ i = k₃ i ∧ k₂ i = k₃ i) := by
      by_contra hall
      push Not at hall
      apply h
      exact ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)

/-! ### 2. CRT structure-tensor factorization and monotone restriction along divisibility -/

/-- Chinese-remainder factorization of the cyclic convolution structure tensor:
for coprime `m, n`, the structure constant `δ_{c, a+b}` on `ℤ/(mn)ℤ` factors identically
as the product of the structure constants on `ℤ/mℤ` and `ℤ/nℤ`. -/
theorem cyclic_conv_tensor_crt {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (a b c : ZMod (m * n)) :
    let e := ZMod.chineseRemainder h
    (if c = a + b then (1 : ℂ) else 0) =
      (if (e c).1 = (e a).1 + (e b).1 then (1 : ℂ) else 0) *
      (if (e c).2 = (e a).2 + (e b).2 then (1 : ℂ) else 0) := by
  intro e
  have hiff : c = a + b ↔ (e c).1 = (e a).1 + (e b).1 ∧ (e c).2 = (e a).2 + (e b).2 := by
    constructor
    · intro hc; subst hc; simp [map_add]
    · rintro ⟨h1, h2⟩
      apply e.injective
      apply Prod.ext <;> simpa [map_add] using ‹_›
  by_cases hc : c = a + b
  · obtain ⟨h1, h2⟩ := hiff.mp hc
    rw [ite_eq_left hc, ite_eq_left h1, ite_eq_left h2, mul_one]
  · rw [ite_eq_right hc]
    by_cases h1 : (e c).1 = (e a).1 + (e b).1
    · have h2 : (e c).2 ≠ (e a).2 + (e b).2 := fun h2 => hc (hiff.mpr ⟨h1, h2⟩)
      simp [h1, h2]
    · simp [h1]

/-- Monotone tensor restriction along divisibility `N ∣ rN`: the subgroup embedding
`a ↦ r a` (`angleImg N r`) restricts `T_{ℤ/(rN)ℤ}` identically onto `T_{ℤ/Nℤ}`. -/
theorem cyclic_conv_tensor_restriction {N r : ℕ} [NeZero N] [NeZero r]
    (a b c : ZMod N) :
    let emb : ZMod N → ZMod (r * N) := fun x => ((r * x.val : ℕ) : ZMod (r * N))
    (if emb c = emb a + emb b then (1 : ℂ) else 0) =
      (if c = a + b then (1 : ℂ) else 0) := by
  intro emb
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hiff : emb c = emb a + emb b ↔ c = a + b := by
    dsimp only [emb]
    rw [← Nat.cast_add, ← Nat.mul_add, ZMod.natCast_eq_natCast_iff,
      Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, mul_right_inj' hr.ne']
    have h2 : (c.val % N = (a.val + b.val) % N) ↔ c = a + b := by
      rw [← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff, Nat.cast_add,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact h2
  by_cases h : c = a + b
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-! ### 3. Exact order `N` of Weyl generators and explicit `T_{Weyl, N} ≅ ⟨N, N, N⟩` -/

/-- Exact order of the shift matrix `S_1` is `N`. -/
theorem dualCircleShiftMatrix_exact_order {N : ℕ} [NeZero N] :
    orderOf (dualCircleShiftMatrix (N := N) (1 : ZMod N)) = N := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [orderOf_eq_iff hN]
  refine ⟨dualCircleShiftMatrix_order, fun k hlt hpos h1 => ?_⟩
  have hmul := congrArg (fun M => M *ᵥ (dualCircleDelta (N := N))) h1
  rw [dualCircleShiftMatrix_mulVec_pow, Matrix.one_mulVec] at hmul
  exact dualCircleShift_iterate_ne hpos hlt hmul

/-- Exact order of the clock matrix `M_1` is `N`. -/
theorem dualCircleClockMatrix_exact_order {N : ℕ} [NeZero N] :
    orderOf (dualCircleClockMatrix (N := N) (1 : ZMod N)) = N := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [orderOf_eq_iff hN]
  refine ⟨dualCircleClockMatrix_order, fun k hlt hpos h1 => ?_⟩
  have hmul := congrArg (fun M => M *ᵥ (fun _ : ZMod N => (1 : ℂ))) h1
  rw [dualCircleClockMatrix_mulVec_pow, Matrix.one_mulVec] at hmul
  exact dualCircleClock_iterate_ne hpos hlt hmul

/-- Structure tensor `T_{Weyl, N}` of the finite Weyl algebra in the basis `{W(r, s)}`. -/
noncomputable def weylStructureTensor (N : ℕ) [NeZero N]
    (p q r : ZMod N × ZMod N) : ℂ :=
  if r = (p.1 + q.1, p.2 + q.2) then star (dualCircleChar q.1 p.2) else 0

/-- Matrix-multiplication structure tensor `⟨N, N, N⟩` in the matrix-unit basis `{E_{a, b}}`. -/
def matMulStructureTensor (N : ℕ) (a b c : ZMod N × ZMod N) : ℂ :=
  if a.2 = b.1 ∧ a.1 = c.1 ∧ b.2 = c.2 then 1 else 0

/-- Change-of-basis matrix `U_{(a,b), (r,s)} = W(r, s)_{a, b}` from Weyl basis to matrix units. -/
noncomputable def weylToMatUnit (N : ℕ) [NeZero N] :
    Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℂ :=
  Matrix.of fun ab rs => dualCircleWeylMatrix rs.1 rs.2 ab.1 ab.2

/-- Inverse change-of-basis matrix `U⁻¹_{(r,s), (a,b)} = N⁻¹ W(r, s)_{a, b}*`. -/
noncomputable def matUnitToWeyl (N : ℕ) [NeZero N] :
    Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℂ :=
  Matrix.of fun rs ab => (N : ℂ)⁻¹ * star (dualCircleWeylMatrix rs.1 rs.2 ab.1 ab.2)

/-- `U⁻¹ * U = I`: inverse identity for the Weyl-to-matrix-unit basis change. -/
theorem matUnitToWeyl_mul_weylToMatUnit (N : ℕ) [NeZero N] :
    matUnitToWeyl N * weylToMatUnit N = 1 := by
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [matUnitToWeyl, weylToMatUnit, Matrix.of_apply]
  have hsum :
      ∑ ab : ZMod N × ZMod N,
        (N : ℂ)⁻¹ * star (dualCircleWeylMatrix p.1 p.2 ab.1 ab.2) *
          dualCircleWeylMatrix q.1 q.2 ab.1 ab.2 =
      (1 / (N : ℂ)) * Matrix.trace ((dualCircleWeylMatrix p.1 p.2)ᴴ *
        dualCircleWeylMatrix q.1 q.2) := by
    simp only [Matrix.trace, Matrix.diag_apply, one_div, Finset.mul_sum, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hsum, dualCircleWeylMatrix_hs]
  by_cases h : p = q
  · subst h; simp
  · have hnot : ¬ (p.1 = q.1 ∧ p.2 = q.2) := fun hpq => h (Prod.ext hpq.1 hpq.2)
    simp [h, hnot]

/-- `U * U⁻¹ = I`: right inverse identity for the Weyl-to-matrix-unit basis change. -/
theorem weylToMatUnit_mul_matUnitToWeyl (N : ℕ) [NeZero N] :
    weylToMatUnit N * matUnitToWeyl N = 1 :=
  mul_eq_one_comm.mp (matUnitToWeyl_mul_weylToMatUnit N)

/-- **Exact explicit tensor isomorphism `T_{Weyl, N} ≅ ⟨N, N, N⟩`**:
transforming `T_{Weyl, N}` by the invertible triple `((U⁻¹)ᵀ, (U⁻¹)ᵀ, U)` yields the exact
`N × N` matrix-multiplication structure tensor `⟨N, N, N⟩`. -/
theorem weylStructureTensor_iso_matMul (N : ℕ) [NeZero N]
    (a b c : ZMod N × ZMod N) :
    ∑ p : ZMod N × ZMod N, ∑ q : ZMod N × ZMod N, ∑ r : ZMod N × ZMod N,
        matUnitToWeyl N p a * matUnitToWeyl N q b * weylToMatUnit N c r *
          weylStructureTensor N p q r =
      matMulStructureTensor N a b c := by
  have hr_collapse : ∀ p q : ZMod N × ZMod N,
      ∑ r : ZMod N × ZMod N,
          weylToMatUnit N c r * weylStructureTensor N p q r =
        (dualCircleWeylMatrix p.1 p.2 * dualCircleWeylMatrix q.1 q.2) c.1 c.2 := by
    intro p q
    unfold weylStructureTensor weylToMatUnit
    rw [Finset.sum_eq_single (p.1 + q.1, p.2 + q.2)]
    · rw [ite_eq_left rfl, dualCircleWeylMatrix_mul]
      simp [Matrix.smul_apply, smul_eq_mul, mul_comm]
    · intro r _ hr; rw [ite_eq_right hr, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hstep1 :
      ∑ p : ZMod N × ZMod N, ∑ q : ZMod N × ZMod N, ∑ r : ZMod N × ZMod N,
          matUnitToWeyl N p a * matUnitToWeyl N q b * weylToMatUnit N c r *
            weylStructureTensor N p q r =
      ∑ p : ZMod N × ZMod N, ∑ q : ZMod N × ZMod N,
          matUnitToWeyl N p a * matUnitToWeyl N q b *
            (dualCircleWeylMatrix p.1 p.2 * dualCircleWeylMatrix q.1 q.2) c.1 c.2 := by
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hmul :
        ∑ r : ZMod N × ZMod N,
            matUnitToWeyl N p a * matUnitToWeyl N q b * weylToMatUnit N c r *
              weylStructureTensor N p q r =
        (matUnitToWeyl N p a * matUnitToWeyl N q b) *
          ∑ r : ZMod N × ZMod N, weylToMatUnit N c r * weylStructureTensor N p q r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hmul, hr_collapse]
  rw [hstep1]
  have hmul_expand : ∀ p q : ZMod N × ZMod N,
      matUnitToWeyl N p a * matUnitToWeyl N q b *
        (dualCircleWeylMatrix p.1 p.2 * dualCircleWeylMatrix q.1 q.2) c.1 c.2 =
      ∑ k : ZMod N,
        (weylToMatUnit N (c.1, k) p * matUnitToWeyl N p a) *
        (weylToMatUnit N (k, c.2) q * matUnitToWeyl N q b) := by
    intro p q
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [weylToMatUnit, Matrix.of_apply]
    ring
  simp_rw [hmul_expand]
  have hswap :
      ∑ p : ZMod N × ZMod N, ∑ q : ZMod N × ZMod N, ∑ k : ZMod N,
          (weylToMatUnit N (c.1, k) p * matUnitToWeyl N p a) *
          (weylToMatUnit N (k, c.2) q * matUnitToWeyl N q b) =
      ∑ k : ZMod N,
        (weylToMatUnit N * matUnitToWeyl N) (c.1, k) a *
        (weylToMatUnit N * matUnitToWeyl N) (k, c.2) b := by
    have hinner : ∀ p : ZMod N × ZMod N,
        ∑ q : ZMod N × ZMod N, ∑ k : ZMod N,
            (weylToMatUnit N (c.1, k) p * matUnitToWeyl N p a) *
            (weylToMatUnit N (k, c.2) q * matUnitToWeyl N q b) =
        ∑ k : ZMod N, ∑ q : ZMod N × ZMod N,
            (weylToMatUnit N (c.1, k) p * matUnitToWeyl N p a) *
            (weylToMatUnit N (k, c.2) q * matUnitToWeyl N q b) :=
      fun _ => Finset.sum_comm
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
  rw [hswap, weylToMatUnit_mul_matUnitToWeyl]
  unfold matMulStructureTensor
  by_cases h : a.2 = b.1 ∧ a.1 = c.1 ∧ b.2 = c.2
  · rcases h with ⟨h21, h11, h22⟩
    rw [ite_eq_left ⟨h21, h11, h22⟩, Finset.sum_eq_single a.2]
    · have ha : (c.1, a.2) = a := Prod.ext h11.symm rfl
      have hb : (a.2, c.2) = b := Prod.ext h21 h22.symm
      simp [Matrix.one_apply, ha, hb]
    · intro k _ hk
      have hne : (c.1, k) ≠ a := fun heq => hk (congrArg Prod.snd heq)
      simp [Matrix.one_apply, hne]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : (c.1, k) = a
    · have h2 : (k, c.2) ≠ b := by
        intro h2
        apply h
        have ha1 : c.1 = a.1 := (Prod.ext_iff.mp h1).1
        have ha2 : k = a.2 := (Prod.ext_iff.mp h1).2
        have hb1 : k = b.1 := (Prod.ext_iff.mp h2).1
        have hb2 : c.2 = b.2 := (Prod.ext_iff.mp h2).2
        exact ⟨ha2.symm.trans hb1, ha1.symm, hb2.symm⟩
      simp [Matrix.one_apply, h2]
    · simp [Matrix.one_apply, h1]

/-! ### 4. Weil-pairing symmetric tensor isomorphism `T_{Weil, m} ≅ T_{Weyl, m} ≅ ⟨m, m, m⟩` -/

/-- Inverse of `2` in `ZMod m` for odd `m`, defined explicitly as `(m + 1) / 2`. -/
def oddHalfMod (m : ℕ) : ZMod m := (((m + 1) / 2 : ℕ) : ZMod m)

lemma two_mul_oddHalfMod {m : ℕ} (hodd : Odd m) : (2 : ZMod m) * oddHalfMod m = 1 := by
  unfold oddHalfMod
  rcases hodd with ⟨k, rfl⟩
  have hcast :
      (2 : ZMod (2 * k + 1)) * (((2 * k + 1 + 1) / 2 : ℕ) : ZMod (2 * k + 1)) =
      ((2 * ((2 * k + 1 + 1) / 2) : ℕ) : ZMod (2 * k + 1)) := by
    push_cast; rfl
  rw [hcast, show 2 * ((2 * k + 1 + 1) / 2) = 2 * k + 1 + 1 by omega,
    Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

/-- Symmetric Weil-pairing structure tensor `T_{Weil, m}` for odd `m`:
the 2-cocycle is `e_m(P, Q)^{1/2} = ζ_m^{2⁻¹ (s₁ r₂ - r₁ s₂)}`. -/
noncomputable def weilSymTensor (m : ℕ) [NeZero m] (p q r : ZMod m × ZMod m) : ℂ :=
  if r = (p.1 + q.1, p.2 + q.2) then
    star (dualCircleChar (oddHalfMod m * (p.2 * q.1 - p.1 * q.2)) 1)
  else 0

/-- Diagonal coboundary factor `D(r, s) = ζ_m^{2⁻¹ r s}` linking `T_{Weyl, m}` and `T_{Weil, m}`. -/
noncomputable def weilCoboundary (m : ℕ) [NeZero m] (p : ZMod m × ZMod m) : ℂ :=
  star (dualCircleChar (oddHalfMod m * (p.1 * p.2)) 1)

lemma weilCoboundary_ne_zero {m : ℕ} [NeZero m] (p : ZMod m × ZMod m) :
    weilCoboundary m p ≠ 0 := by
  unfold weilCoboundary
  exact star_ne_zero.mpr (dualCircleChar_ne_zero _ _)

/-- **Exact coboundary isomorphism `T_{Weil, m} ≅ T_{Weyl, m}`** for every odd `m`:
rescaling the basis by the invertible diagonal phase `D(r, s) = ζ_m^{2⁻¹ r s}` transforms
`T_{Weyl, m}` identically into `T_{Weil, m}` (and hence into `⟨m, m, m⟩`). -/
theorem weilSymTensor_eq_coboundary_weyl {m : ℕ} [NeZero m] (hodd : Odd m)
    (p q r : ZMod m × ZMod m) :
    weilCoboundary m p * weilCoboundary m q * (weilCoboundary m r)⁻¹ *
      weylStructureTensor m p q r =
    weilSymTensor m p q r := by
  unfold weylStructureTensor weilSymTensor weilCoboundary
  by_cases hr : r = (p.1 + q.1, p.2 + q.2)
  · subst hr
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hmul_char : ∀ a b : ZMod m, dualCircleChar a b = dualCircleChar (a * b) 1 := by
      intro a b
      by_cases hm1 : m = 1
      · subst hm1
        have ha : a = 0 := Subsingleton.elim a 0
        have hb : b = 0 := Subsingleton.elim b 0
        subst ha hb
        simp [dualCircleChar_zero_left]
      · have hm_gt1 : Fact (1 < m) := ⟨by have := NeZero.ne m; omega⟩
        have hval1 : (1 : ZMod m).val = 1 := ZMod.val_one m
        have h1 : dualCircleChar a b = dualCircleChar (1 : ZMod m) 1 ^ (a.val * b.val) := by
          simp only [dualCircleChar, hval1, mul_one, ← expAngle_nat]
          congr 1; push_cast; ring
        have h2 : dualCircleChar (a * b) 1 = dualCircleChar (1 : ZMod m) 1 ^ (a * b).val := by
          simp only [dualCircleChar, hval1, mul_one, ← expAngle_nat]
          congr 1; push_cast; ring
        rw [h1, h2, dualCircleChar_pow, dualCircleChar_pow, Nat.cast_mul,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hinv_char : ∀ x : ZMod m, (star (dualCircleChar x 1))⁻¹ = dualCircleChar x 1 := by
      intro x
      exact inv_eq_of_mul_eq_one_right (dualCircleChar_conj_mul x 1)
    have hneg_char : ∀ x : ZMod m, dualCircleChar x 1 = star (dualCircleChar (-x) 1) := by
      intro x
      have h0 := dualCircleChar_add_left (-x) x 1
      rw [neg_add_cancel, dualCircleChar_zero_left] at h0
      calc
        dualCircleChar x 1
            = (star (dualCircleChar (-x) 1) * dualCircleChar (-x) 1) * dualCircleChar x 1 := by
              rw [dualCircleChar_conj_mul, one_mul]
        _ = star (dualCircleChar (-x) 1) * (dualCircleChar (-x) 1 * dualCircleChar x 1) := by ring
        _ = star (dualCircleChar (-x) 1) := by rw [← h0, mul_one]
    rw [hmul_char q.1 p.2, hinv_char, hneg_char (oddHalfMod m * ((p.1 + q.1) * (p.2 + q.2)))]
    simp only [← star_mul, ← dualCircleChar_add_left]
    congr 2
    set h := oddHalfMod m
    have h2h : (2 : ZMod m) * h = 1 := two_mul_oddHalfMod hodd
    have h1 : q.1 * p.2 = (2 : ZMod m) * h * (q.1 * p.2) := by rw [h2h, one_mul]
    calc
      q.1 * p.2 + (-(h * ((p.1 + q.1) * (p.2 + q.2))) + (h * (q.1 * q.2) + h * (p.1 * p.2)))
          = (2 : ZMod m) * h * (q.1 * p.2) +
              (-(h * ((p.1 + q.1) * (p.2 + q.2))) + (h * (q.1 * q.2) + h * (p.1 * p.2))) := by
            rw [← h1]
      _ = h * (p.2 * q.1 - p.1 * q.2) := by ring
  · rw [ite_eq_right hr, ite_eq_right hr, mul_zero]

/-! ### 5. Universal `8 ∣ #E_g(𝔽_p)` and 4-torsion branch dichotomy on `E_g(𝔽_p)` -/

section EllipticEightDivisibility

/-- Bijection between `Option {(t, s) | s² = t(t-g)(gt-1)}` and `Affine.Point (levelCurve g)`. -/
private noncomputable def levelCurvePointEquiv {p : ℕ} [hp : Fact p.Prime]
    (g : ZMod p) [hE : (levelCurve g).IsElliptic] (hg0 : g ≠ 0) :
    Option {q : ZMod p × ZMod p // q.2 ^ 2 = q.1 * (q.1 - g) * (g * q.1 - 1)} ≃
      Affine.Point (levelCurve g) where
  toFun := fun
    | none => 0
    | some ⟨⟨t, s⟩, hts⟩ =>
        Point.mk (W' := levelCurve g) (weierstrass_from_level (x := g * t) (y := g * s) hg0 (by
          simp only [mul_div_cancel_left₀ _ hg0]; exact hts))
  invFun := fun
    | .zero => none
    | .some x y hns =>
        some ⟨(x / g, y / g), by
          have heq := (equation_iff (W := levelCurve g) x y).mp
            ((equation_iff_nonsingular (W := levelCurve g)).mpr hns)
          have heq' : y ^ 2 = x ^ 3 + (levelCurve g).a₂ * x ^ 2 +
              (levelCurve g).a₄ * x + (levelCurve g).a₆ := by
            simp only [levelCurve] at heq ⊢
            linear_combination heq
          exact (level_weierstrass_iff g x y hg0).mp heq'⟩
  left_inv := fun opt => by
    cases opt with
    | none => rfl
    | some q =>
        rcases q with ⟨⟨t, s⟩, hts⟩
        simp only [Point.mk, Option.some.injEq]
        apply Subtype.ext
        ext <;> exact mul_div_cancel_left₀ _ hg0
  right_inv := fun P => by
    cases P with
    | zero => rfl
    | some x y hns =>
        simp only [Point.mk, Point.some.injEq]
        exact ⟨mul_div_cancel₀ x hg0, mul_div_cancel₀ y hg0⟩

/-- `egCount p g` equals the cardinality of the elliptic-curve group `Affine.Point (levelCurve g)`
for every odd prime `p` and admissible `g ∈ 𝔽_p \ {0, 1, -1}`. -/
theorem egCount_eq_card_point (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (g : ZMod p) (hg0 : g ≠ 0) (hg1 : g ≠ 1) (hgm : g ≠ -1) :
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h2
      have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hdiv)
    let : (levelCurve g).IsElliptic := levelCurve_isElliptic g h2 hg0 hg1 hgm
    egCount p g = Nat.card (Affine.Point (levelCurve g)) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hdiv)
  have : (levelCurve g).IsElliptic := levelCurve_isElliptic g h2 hg0 hg1 hgm
  let e := levelCurvePointEquiv g hg0
  have hcardS :
      Fintype.card {q : ZMod p × ZMod p // q.2 ^ 2 = q.1 * (q.1 - g) * (g * q.1 - 1)} =
        egAffineCount p g := by
    unfold egAffineCount
    exact Fintype.card_subtype _
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, hcardS]
  rfl

/-- General 8-element subgroup construction from a rational 4-torsion point `P`
whose double `2 • P` is a nonzero 2-torsion point. -/
private lemma eight_dvd_card_of_four_torsion {G : Type*} [AddCommGroup G] [Finite G]
    (T : AddSubgroup G) (hT4 : Nat.card T = 4) (P : G) (h2P_mem : (2 : ℕ) • P ∈ T)
    (hP_not_mem : P ∉ T) :
    8 ∣ Nat.card G := by
  classical
  let H : AddSubgroup G :=
    { carrier := {x | x ∈ T ∨ x - P ∈ T}
      zero_mem' := Or.inl T.zero_mem
      add_mem' := by
        intro x y hx hy
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact Or.inl (T.add_mem hx hy)
        · refine Or.inr ?_
          have : x + y - P = x + (y - P) := by abel
          rw [this]; exact T.add_mem hx hy
        · refine Or.inr ?_
          have : x + y - P = (x - P) + y := by abel
          rw [this]; exact T.add_mem hx hy
        · refine Or.inl ?_
          have : x + y = (x - P) + (y - P) + (2 : ℕ) • P := by
            rw [two_nsmul]; abel
          rw [this]
          exact T.add_mem (T.add_mem hx hy) h2P_mem
      neg_mem' := by
        intro x hx
        rcases hx with hx | hx
        · exact Or.inl (T.neg_mem hx)
        · refine Or.inr ?_
          have : -x - P = -(x - P) - (2 : ℕ) • P := by
            rw [two_nsmul]; abel
          rw [this]
          exact T.sub_mem (T.neg_mem hx) h2P_mem }
  have hH_card : Nat.card H = 8 := by
    let e : Bool × T ≃ H :=
      { toFun := fun
          | (false, q) => ⟨q.1, Or.inl q.2⟩
          | (true, q) => ⟨q.1 + P, Or.inr (by simp [q.2])⟩
        invFun := fun x =>
          if hx : x.1 ∈ T then (false, ⟨x.1, hx⟩)
          else (true, ⟨x.1 - P, x.2.resolve_left hx⟩)
        left_inv := fun p => by
          rcases p with ⟨b, ⟨q, hq⟩⟩
          cases b with
          | false => simp [hq]
          | true =>
              have hnot : q + P ∉ T := by
                intro hmem
                have := T.sub_mem hmem hq
                rw [add_sub_cancel_left] at this
                exact hP_not_mem this
              simp [hnot]
        right_inv := fun ⟨x, hx⟩ => by
          by_cases h : x ∈ T
          · simp [h]
          · simp [h] }
    rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_bool, hT4]
  rw [← hH_card]
  exact AddSubgroup.card_addSubgroup_dvd_card H

/-- Explicit rational 4-torsion point above `(1, 0)` when `1 - g² = u²`. -/
private lemma four_torsion_above_unit {F : Type*} [Field F] [DecidableEq F]
    {g u : F} [hE : (levelCurve g).IsElliptic] (hg0 : g ≠ 0) (hg1 : g ^ 2 ≠ 1)
    (h2 : (2 : F) ≠ 0) (hu : u ^ 2 = 1 - g ^ 2) :
    ∃ P : Affine.Point (levelCurve g),
      (2 : ℕ) • P = Point.mk (W' := levelCurve g) (unit_equation g) := by
  have hg2 : g ^ 2 = 1 - u ^ 2 := by linear_combination hu
  have hu0 : u ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hu
    exact hg1 (by linear_combination hu)
  have h1u : 1 + u ≠ 0 := by
    intro h0
    have hu1 : u = -1 := by linear_combination h0
    rw [hu1] at hg2
    have hg0' : g ^ 2 = 0 := by linear_combination hg2
    exact hg0 (sq_eq_zero_iff.mp hg0')
  set x : F := 1 + u
  set y : F := u * (1 + u)
  have hy0 : y ≠ 0 := mul_ne_zero hu0 h1u
  have heq : Equation (levelCurve g) x y := by
    rw [equation_iff (W := levelCurve g)]
    simp only [levelCurve, x, y, hg2]
    ring
  refine ⟨Point.mk (W' := levelCurve g) heq, ?_⟩
  rw [two_nsmul, Point.mk, Point.mk]
  have hy_ne : y ≠ (levelCurve g).toAffine.negY x y := by
    simp only [negY, levelCurve]
    intro h
    exact hy0 ((mul_eq_zero.mp (show (2 : F) * y = 0 by linear_combination h)).resolve_left h2)
  rw [Point.add_self_of_Y_ne hy_ne]
  simp only [Point.some.injEq]
  have hsl : slope (W := levelCurve g) x x y y = 1 + u := by
    rw [slope_of_Y_ne rfl hy_ne]
    simp only [negY, levelCurve, x, y]
    have hden : 2 * (u * (1 + u)) ≠ 0 := mul_ne_zero h2 hy0
    have hsub : u * (1 + u) - (-(u * (1 + u)) - 0 * (1 + u) - 0) = 2 * (u * (1 + u)) := by ring
    rw [hsub, div_eq_iff hden, hg2]
    ring
  constructor
  · rw [addX, hsl]
    simp only [levelCurve, x, hg2]
    ring
  · rw [addY, negY, negAddY, addX, hsl]
    simp only [levelCurve, x, y, hg2]
    ring

/-- Explicit rational 4-torsion point above `(g², 0)` when `g² - 1 = v²`. -/
private lemma four_torsion_above_square {F : Type*} [Field F] [DecidableEq F]
    {g v : F} [hE : (levelCurve g).IsElliptic] (hg0 : g ≠ 0) (hg1 : g ^ 2 ≠ 1)
    (h2 : (2 : F) ≠ 0) (hv : v ^ 2 = g ^ 2 - 1) :
    ∃ P : Affine.Point (levelCurve g),
      (2 : ℕ) • P = Point.mk (W' := levelCurve g) (square_equation g) := by
  have hv0 : v ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hv
    exact hg1 (by linear_combination -hv)
  have hgv : g + v ≠ 0 := by
    intro h0
    have hv1 : v = -g := by linear_combination h0
    rw [hv1] at hv
    exact one_ne_zero (by linear_combination hv)
  set x : F := g ^ 2 + g * v
  set y : F := g * v * (g + v)
  have hy0 : y ≠ 0 := mul_ne_zero (mul_ne_zero hg0 hv0) hgv
  have heq : Equation (levelCurve g) x y := by
    rw [equation_iff (W := levelCurve g)]
    simp only [levelCurve, x, y]
    have hfac :
        (g * v * (g + v)) ^ 2 + 0 * (g ^ 2 + g * v) * (g * v * (g + v)) +
            0 * (g * v * (g + v)) -
          ((g ^ 2 + g * v) ^ 3 + -(1 + g ^ 2) * (g ^ 2 + g * v) ^ 2 +
            g ^ 2 * (g ^ 2 + g * v) + 0) =
          g ^ 2 * v * (g + v) * (v ^ 2 - (g ^ 2 - 1)) := by ring
    linear_combination hfac + g ^ 2 * v * (g + v) * hv
  refine ⟨Point.mk (W' := levelCurve g) heq, ?_⟩
  rw [two_nsmul, Point.mk, Point.mk]
  have hy_ne : y ≠ (levelCurve g).toAffine.negY x y := by
    simp only [negY, levelCurve]
    intro h
    exact hy0 ((mul_eq_zero.mp (show (2 : F) * y = 0 by linear_combination h)).resolve_left h2)
  rw [Point.add_self_of_Y_ne hy_ne]
  simp only [Point.some.injEq]
  have hsl : slope (W := levelCurve g) x x y y = g + v := by
    rw [slope_of_Y_ne rfl hy_ne]
    simp only [negY, levelCurve, x, y]
    have hden : 2 * (g * v * (g + v)) ≠ 0 := mul_ne_zero h2 hy0
    have hsub : g * v * (g + v) - (-(g * v * (g + v)) - 0 * (g ^ 2 + g * v) - 0) =
        2 * (g * v * (g + v)) := by ring
    rw [hsub, div_eq_iff hden]
    linear_combination -(g ^ 2 + 2 * g * v) * hv
  constructor
  · rw [addX, hsl]
    simp only [levelCurve, x]
    linear_combination hv
  · rw [addY, negY, negAddY, addX, hsl]
    simp only [levelCurve, x, y]
    linear_combination -(g + v) * hv

/-- Explicit rational 4-torsion point above `(0, 0)` when `-1 = i²` (`p ≡ 1 mod 4`). -/
private lemma four_torsion_above_origin {F : Type*} [Field F] [DecidableEq F]
    {g i : F} [hE : (levelCurve g).IsElliptic] (hg0 : g ≠ 0) (hg1 : g ≠ 1)
    (h2 : (2 : F) ≠ 0) (hi : i ^ 2 = -1) :
    ∃ P : Affine.Point (levelCurve g),
      (2 : ℕ) • P = Point.mk (W' := levelCurve g) (origin_equation g) := by
  have hi0 : i ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hi
    exact one_ne_zero (by linear_combination hi)
  have hg1' : g - 1 ≠ 0 := sub_ne_zero.mpr hg1
  set x : F := g
  set y : F := i * g * (g - 1)
  have hy0 : y ≠ 0 := mul_ne_zero (mul_ne_zero hi0 hg0) hg1'
  have heq : Equation (levelCurve g) x y := by
    rw [equation_iff (W := levelCurve g)]
    simp only [levelCurve, x, y]
    linear_combination g ^ 2 * (g - 1) ^ 2 * hi
  refine ⟨Point.mk (W' := levelCurve g) heq, ?_⟩
  rw [two_nsmul, Point.mk, Point.mk]
  have hy_ne : y ≠ (levelCurve g).toAffine.negY x y := by
    simp only [negY, levelCurve]
    intro h
    exact hy0 ((mul_eq_zero.mp (show (2 : F) * y = 0 by linear_combination h)).resolve_left h2)
  rw [Point.add_self_of_Y_ne hy_ne]
  simp only [Point.some.injEq]
  have hsl : slope (W := levelCurve g) x x y y = i * (g - 1) := by
    rw [slope_of_Y_ne rfl hy_ne]
    simp only [negY, levelCurve, x, y]
    have hden : 2 * (i * g * (g - 1)) ≠ 0 := mul_ne_zero h2 hy0
    have hsub : i * g * (g - 1) - (-(i * g * (g - 1)) - 0 * g - 0) =
        2 * (i * g * (g - 1)) := by ring
    rw [hsub, div_eq_iff hden]
    linear_combination -2 * g * (g - 1) ^ 2 * hi
  constructor
  · rw [addX, hsl]
    simp only [levelCurve, x]
    linear_combination (g - 1) ^ 2 * hi
  · rw [addY, negY, negAddY, addX, hsl]
    simp only [levelCurve, x, y]
    linear_combination -i * (g - 1) ^ 3 * hi

/-- **Branch obstruction for `p ≡ 3 (mod 4)`**: the branch-exchange 2-torsion point `(0, 0)` is
NEVER doubled in `E_g(𝔽_p)` when `-1` is a non-square (`p ≡ 3 mod 4`). -/
theorem origin_not_doubled_of_three_mod_four (p : ℕ) [hp : Fact p.Prime]
    (hp3 : p % 4 = 3) (g : ZMod p) [hE : (levelCurve g).IsElliptic]
    (hg0 : g ≠ 0) (hg1 : g ≠ 1) (hgm : g ≠ -1) (P : Affine.Point (levelCurve g)) :
    (2 : ℕ) • P ≠ Point.mk (W' := levelCurve g) (origin_equation g) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hdiv
    omega
  have hnosq : ¬ IsSquare (-1 : ZMod p) := by
    rw [sqrt_neg_one_iff p]; exact not_not.mpr hp3
  intro hP
  rw [two_nsmul] at hP
  cases P with
  | zero =>
      change (0 : Affine.Point (levelCurve g)) + 0 =
        Point.mk (W' := levelCurve g) (origin_equation g) at hP
      rw [zero_add] at hP
      exact Point.some_ne_zero _ hP.symm
  | some x y hns =>
      by_cases hy0 : y = 0
      · have hy_eq : y = (levelCurve g).toAffine.negY x y := by simp [negY, levelCurve, hy0]
        rw [Point.add_self_of_Y_eq hy_eq] at hP
        exact Point.some_ne_zero _ hP.symm
      · have hy_ne : y ≠ (levelCurve g).toAffine.negY x y := by
          simp only [negY, levelCurve]
          intro h
          have h2y : (2 : ZMod p) * y = 0 := by linear_combination h
          exact hy0 ((mul_eq_zero.mp h2y).resolve_left h2)
        rw [Point.add_self_of_Y_ne hy_ne] at hP
        simp only [Point.mk, Point.some.injEq] at hP
        have heq := (equation_iff (W := levelCurve g) x y).mp
          ((equation_iff_nonsingular (W := levelCurve g)).mpr hns)
        simp only [levelCurve] at heq
        have hx0 := hP.1
        rw [addX, slope_of_Y_ne rfl hy_ne] at hx0
        simp only [negY, levelCurve] at hx0
        have hden : (2 * y) ≠ 0 := mul_ne_zero h2 hy0
        have hsub : y - (-y - 0 * x - 0) = 2 * y := by ring
        rw [hsub] at hx0
        have hnum : (x ^ 2 - g ^ 2) ^ 2 = 0 := by
          have hmul :
              ((3 * x ^ 2 + 2 * -(1 + g ^ 2) * x + g ^ 2 - 0 * y) / (2 * y)) ^ 2 * (2 * y) ^ 2 +
              (0 * ((3 * x ^ 2 + 2 * -(1 + g ^ 2) * x + g ^ 2 - 0 * y) / (2 * y)) -
                -(1 + g ^ 2) - x - x) * (2 * y) ^ 2 = 0 := by
            linear_combination (2 * y) ^ 2 * hx0
          rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hden)] at hmul
          linear_combination hmul + (8 * x - 4 * (1 + g ^ 2)) * heq
        have hxsq : x ^ 2 = g ^ 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hnum)
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxsq with hxeq | hxneg
        · rw [hxeq] at heq
          have hden' : g * (g - 1) ≠ 0 := mul_ne_zero hg0 (sub_ne_zero.mpr hg1)
          apply hnosq
          refine ⟨y / (g * (g - 1)), ?_⟩
          rw [← pow_two, div_pow, eq_div_iff (pow_ne_zero 2 hden')]
          linear_combination -heq
        · rw [hxneg] at heq
          have hgp1 : g + 1 ≠ 0 := fun h => hgm (eq_neg_of_add_eq_zero_left h)
          have hden' : g * (g + 1) ≠ 0 := mul_ne_zero hg0 hgp1
          apply hnosq
          refine ⟨y / (g * (g + 1)), ?_⟩
          rw [← pow_two, div_pow, eq_div_iff (pow_ne_zero 2 hden')]
          linear_combination -heq

/-- **Universal 8-divisibility theorem**: for EVERY odd prime `p` and EVERY admissible level
`g ∈ 𝔽_p \ {0, 1, -1}`, the elliptic-curve point count `M_p = #E_g(𝔽_p)` is divisible by `8`
(strengthening the 2-torsion divisibility `4 ∣ M_p` universally). -/
theorem egCount_eight_dvd_all_odd_primes (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (g : ZMod p) (hg0 : g ≠ 0) (hg1 : g ≠ 1) (hgm : g ≠ -1) :
    8 ∣ egCount p g := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hdiv)
  have hg1sq : g ^ 2 ≠ 1 := by
    intro h
    rcases sq_eq_one_iff.mp h with rfl | rfl
    · exact hg1 rfl
    · exact hgm rfl
  have : (levelCurve g).IsElliptic := levelCurve_isElliptic g h2 hg0 hg1 hgm
  rw [egCount_eq_card_point p hp2 g hg0 hg1 hgm]
  have : Finite (Affine.Point (levelCurve g)) :=
    Finite.of_equiv _ (levelCurvePointEquiv g hg0)
  have hT4 : Nat.card (levelTwoTorsion g) = 4 := by
    have e2 := levelTwoTorsionEquiv g hg0 hg1sq h2
    rw [← Nat.card_congr e2.toEquiv, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card 2]
  have hdist := two_torsion_distinct g hg0 hg1sq
  by_cases hsq_neg1 : IsSquare (-1 : ZMod p)
  · rcases hsq_neg1 with ⟨i, hi⟩
    have hi2 : i ^ 2 = -1 := by rw [pow_two]; exact hi.symm
    obtain ⟨P, hP⟩ := four_torsion_above_origin hg0 hg1 h2 hi2
    have h2P_mem : (2 : ℕ) • P ∈ levelTwoTorsion g := by
      rw [hP]
      change (2 : ℕ) • Point.mk (W' := levelCurve g) (origin_equation g) = 0
      rw [two_nsmul]; exact origin_order_two g
    have hP_not_mem : P ∉ levelTwoTorsion g := by
      intro hm
      have h0 : (2 : ℕ) • P = 0 := hm
      rw [hP] at h0
      exact hdist.1 h0
    exact eight_dvd_card_of_four_torsion (levelTwoTorsion g) hT4 P h2P_mem hP_not_mem
  · by_cases hsq1 : IsSquare (1 - g ^ 2)
    · rcases hsq1 with ⟨u, hu⟩
      have hu2 : u ^ 2 = 1 - g ^ 2 := by rw [pow_two]; exact hu.symm
      obtain ⟨P, hP⟩ := four_torsion_above_unit hg0 hg1sq h2 hu2
      have h2P_mem : (2 : ℕ) • P ∈ levelTwoTorsion g := by
        rw [hP]
        change (2 : ℕ) • Point.mk (W' := levelCurve g) (unit_equation g) = 0
        rw [two_nsmul]; exact unit_order_two g
      have hP_not_mem : P ∉ levelTwoTorsion g := by
        intro hm
        have h0 : (2 : ℕ) • P = 0 := hm
        rw [hP] at h0
        exact hdist.2.1 h0
      exact eight_dvd_card_of_four_torsion (levelTwoTorsion g) hT4 P h2P_mem hP_not_mem
    · have hne1 : (1 - g ^ 2 : ZMod p) ≠ 0 := sub_ne_zero.mpr hg1sq.symm
      have hleg_neg1 : legendreSym p (-1) = -1 := by
        rw [legendreSym.eq_neg_one_iff]
        simpa using hsq_neg1
      have hleg_1mg2 : legendreSym p ((1 - g ^ 2 : ZMod p).val : ℤ) = -1 := by
        rw [legendreSym.eq_neg_one_iff]
        simpa [ZMod.natCast_zmod_val] using hsq1
      have hleg_prod : legendreSym p ((-1 : ℤ) * ((1 - g ^ 2 : ZMod p).val : ℤ)) = 1 := by
        rw [legendreSym.mul, hleg_neg1, hleg_1mg2]
        norm_num
      have hsq2 : IsSquare (g ^ 2 - 1 : ZMod p) := by
        have h1 := (legendreSym.eq_one_iff p (by
          rw [Int.cast_mul, Int.cast_neg, Int.cast_one, Int.cast_natCast, ZMod.natCast_zmod_val]
          exact mul_ne_zero (by norm_num : (-1 : ZMod p) ≠ 0) hne1)).mp hleg_prod
        simpa [ZMod.natCast_zmod_val, neg_sub] using h1
      rcases hsq2 with ⟨v, hv⟩
      have hv2 : v ^ 2 = g ^ 2 - 1 := by rw [pow_two]; exact hv.symm
      obtain ⟨P, hP⟩ := four_torsion_above_square hg0 hg1sq h2 hv2
      have h2P_mem : (2 : ℕ) • P ∈ levelTwoTorsion g := by
        rw [hP]
        change (2 : ℕ) • Point.mk (W' := levelCurve g) (square_equation g) = 0
        rw [two_nsmul]; exact square_order_two g
      have hP_not_mem : P ∉ levelTwoTorsion g := by
        intro hm
        have h0 : (2 : ℕ) • P = 0 := hm
        rw [hP] at h0
        exact hdist.2.2.1 h0
      exact eight_dvd_card_of_four_torsion (levelTwoTorsion g) hT4 P h2P_mem hP_not_mem

/-- Universal 4-divisibility corollary for all odd primes `p` and all admissible `g`. -/
theorem egCount_four_dvd_all_odd_primes (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (g : ZMod p) (hg0 : g ≠ 0) (hg1 : g ≠ 1) (hgm : g ≠ -1) :
    4 ∣ egCount p g :=
  dvd_trans (by decide : 4 ∣ 8) (egCount_eight_dvd_all_odd_primes p hp2 g hg0 hg1 hgm)

/-- **Full rational 4-torsion and 16-divisibility for `p ≡ 1 (mod 4)` when `1 - g²` is a square**:
when both `-1` and `1 - g²` are squares in `𝔽_p`, the full 4-torsion subgroup
`E_g[4](𝔽_p) ≅ ℤ/4ℤ × ℤ/4ℤ` is `𝔽_p`-rational, forcing `16 ∣ #E_g(𝔽_p)`. -/
theorem egCount_sixteen_dvd_of_squares (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (g : ZMod p) (hg0 : g ≠ 0) (hg1 : g ≠ 1) (hgm : g ≠ -1)
    (hneg1 : IsSquare (-1 : ZMod p)) (h1mg2 : IsSquare (1 - g ^ 2)) :
    16 ∣ egCount p g := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hdiv)
  have hg1sq : g ^ 2 ≠ 1 := by
    intro h
    rcases sq_eq_one_iff.mp h with rfl | rfl
    · exact hg1 rfl
    · exact hgm rfl
  have : (levelCurve g).IsElliptic := levelCurve_isElliptic g h2 hg0 hg1 hgm
  rw [egCount_eq_card_point p hp2 g hg0 hg1 hgm]
  have : Finite (Affine.Point (levelCurve g)) :=
    Finite.of_equiv _ (levelCurvePointEquiv g hg0)
  rcases hneg1 with ⟨i, hi⟩
  have hi2 : i ^ 2 = -1 := by rw [pow_two]; exact hi.symm
  rcases h1mg2 with ⟨u, hu⟩
  have hu2 : u ^ 2 = 1 - g ^ 2 := by rw [pow_two]; exact hu.symm
  obtain ⟨P, hP⟩ := four_torsion_above_origin hg0 hg1 h2 hi2
  obtain ⟨Q, hQ⟩ := four_torsion_above_unit hg0 hg1sq h2 hu2
  have h4P : (4 : ℕ) • P = 0 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, mul_nsmul, hP, two_nsmul]
    exact origin_order_two g
  have h4Q : (4 : ℕ) • Q = 0 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, mul_nsmul, hQ, two_nsmul]
    exact unit_order_two g
  have hdist := two_torsion_distinct g hg0 hg1sq
  have hsum_ord : ∀ a b : ZMod 4, a.val • P + b.val • Q = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hmul2 : (2 : ℕ) • (a.val • P + b.val • Q) = 0 := by rw [hab, nsmul_zero]
    rw [nsmul_add, ← mul_nsmul, mul_comm a.val 2, mul_nsmul, hP,
      ← mul_nsmul, mul_comm b.val 2, mul_nsmul, hQ] at hmul2
    have heven : a.val % 2 = 0 ∧ b.val % 2 = 0 := by
      have ha4 := ZMod.val_lt a
      have hb4 := ZMod.val_lt b
      have h2O : (2 : ℕ) • Point.mk (W' := levelCurve g) (origin_equation g) = 0 := by
        rw [two_nsmul]; exact origin_order_two g
      have h2U : (2 : ℕ) • Point.mk (W' := levelCurve g) (unit_equation g) = 0 := by
        rw [two_nsmul]; exact unit_order_two g
      have h3O : (3 : ℕ) • Point.mk (W' := levelCurve g) (origin_equation g) =
          Point.mk (W' := levelCurve g) (origin_equation g) := by
        rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, h2O, zero_add, one_nsmul]
      have h3U : (3 : ℕ) • Point.mk (W' := levelCurve g) (unit_equation g) =
          Point.mk (W' := levelCurve g) (unit_equation g) := by
        rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, h2U, zero_add, one_nsmul]
      interval_cases a.val <;> interval_cases b.val
      all_goals
        simp only [zero_nsmul, one_nsmul, add_zero, zero_add, h2O, h2U, h3O, h3U,
          origin_add_unit g] at hmul2
      · exact ⟨rfl, rfl⟩
      · exact absurd hmul2 hdist.2.1
      · exact ⟨rfl, rfl⟩
      · exact absurd hmul2 hdist.2.1
      · exact absurd hmul2 hdist.1
      · exact absurd hmul2 hdist.2.2.1
      · exact absurd hmul2 hdist.1
      · exact absurd hmul2 hdist.2.2.1
      · exact ⟨rfl, rfl⟩
      · exact absurd hmul2 hdist.2.1
      · exact ⟨rfl, rfl⟩
      · exact absurd hmul2 hdist.2.1
      · exact absurd hmul2 hdist.1
      · exact absurd hmul2 hdist.2.2.1
      · exact absurd hmul2 hdist.1
      · exact absurd hmul2 hdist.2.2.1
    have ha_even : a.val % 2 = 0 := heven.1
    have hb_even : b.val % 2 = 0 := heven.2
    have ha4 := ZMod.val_lt a
    have hb4 := ZMod.val_lt b
    have hval_a : a.val = 0 ∨ a.val = 2 := by omega
    have hval_b : b.val = 0 ∨ b.val = 2 := by omega
    rcases hval_a with ha0 | ha2 <;> rcases hval_b with hb0 | hb2
    · exact ⟨ZMod.val_injective 4 (by simpa using ha0), ZMod.val_injective 4 (by simpa using hb0)⟩
    · rw [ha0, hb2, zero_nsmul, zero_add, hQ] at hab
      exact absurd hab hdist.2.1
    · rw [ha2, hb0, zero_nsmul, add_zero, hP] at hab
      exact absurd hab hdist.1
    · rw [ha2, hb2, hP, hQ, origin_add_unit g] at hab
      exact absurd hab hdist.2.2.1
  let f : ZMod 4 × ZMod 4 →+ Affine.Point (levelCurve g) :=
    { toFun := fun ab => ab.1.val • P + ab.2.val • Q
      map_zero' := by simp
      map_add' := fun x y => by
        have hstep (X : Affine.Point (levelCurve g)) (h4X : (4 : ℕ) • X = 0) (u v : ZMod 4) :
            (u + v).val • X = u.val • X + v.val • X := by
          have hval : (u + v).val = (u.val + v.val) % 4 := ZMod.val_add u v
          have hdiv := Nat.mod_add_div (u.val + v.val) 4
          have hq : ((u.val + v.val) / 4) • ((4 : ℕ) • X) = 0 := by rw [h4X, nsmul_zero]
          calc
            (u + v).val • X = ((u.val + v.val) % 4) • X := by rw [hval]
            _ = (u.val + v.val) • X := by
              conv_rhs => rw [← hdiv]
              rw [add_nsmul, mul_nsmul, hq, add_zero]
            _ = u.val • X + v.val • X := by rw [add_nsmul]
        simp only [Prod.fst_add, Prod.snd_add, hstep P h4P, hstep Q h4Q]
        abel }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro ab hab
    rcases hsum_ord ab.1 ab.2 hab with ⟨h1, h2⟩
    exact Prod.ext h1 h2
  have hcard : Nat.card f.range = 16 := by
    have heq := Nat.card_congr (Equiv.ofInjective f hinj).symm
    change Nat.card (Set.range f) = 16
    rw [heq, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card 4]
  rw [← hcard]
  exact AddSubgroup.card_addSubgroup_dvd_card f.range

end EllipticEightDivisibility

/-! ### 6. Two-axis dual-spinor steps, commutator, strict timelike current, and `M_{-1}` -/

/-- Exact two-step transverse flip probabilities on `ℂ²`:
`p_⊥(x, y) = p_⊥(y, x) = (1/2) sin²(2π/N) = (1/2) p_⊥(2)`,
and the commutator `[R_x, R_y] = -2i sin²(π/N) σ_z`. -/
theorem dual_spinor_transverse_two_axis {N : ℕ} (hN : 1 ≤ N) :
    let Rx := su2Rotor (2 * Real.pi / N) 1 0 0
    let Ry := su2Rotor (2 * Real.pi / N) 0 1 0
    1 - Complex.normSq (spinorInner spinUp ((Ry * Rx) *ᵥ spinUp)) =
      (1 / 2 : ℝ) * Real.sin (2 * Real.pi / N) ^ 2 ∧
    1 - Complex.normSq (spinorInner spinUp ((Rx * Ry) *ᵥ spinUp)) =
      (1 / 2 : ℝ) * Real.sin (2 * Real.pi / N) ^ 2 ∧
    1 - Complex.normSq (spinorInner spinUp ((Rx * Rx) *ᵥ spinUp)) =
      Real.sin (2 * Real.pi / N) ^ 2 ∧
    Rx * Ry - Ry * Rx =
      (-2 * Complex.I * ((Real.sin (Real.pi / N) ^ 2 : ℝ) : ℂ)) • pauliDot 0 0 1 := by
  intro Rx Ry
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hhalf : (2 * Real.pi / N) / 2 = Real.pi / N := by field_simp [hN0]
  have h2 : 2 * Real.pi / N = 2 * (Real.pi / N) := by ring
  set s := Real.sin (Real.pi / N)
  set c := Real.cos (Real.pi / N)
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (Real.pi / N)
  have hsin2 : Real.sin (2 * Real.pi / N) = 2 * s * c := by
    rw [h2, Real.sin_two_mul]
  have hRx : Rx = !![(c : ℂ), -Complex.I * (s : ℂ); -Complex.I * (s : ℂ), (c : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Rx, su2Rotor, hhalf, s, c]
  have hRy : Ry = !![(c : ℂ), -(s : ℂ); (s : ℂ), (c : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Ry, su2Rotor, hhalf, s, c]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hinner : spinorInner spinUp ((Ry * Rx) *ᵥ spinUp) =
        ((c ^ 2 : ℝ) : ℂ) + Complex.I * ((s ^ 2 : ℝ) : ℂ) := by
      rw [hRx, hRy]
      simp only [spinorInner, spinUp, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, star_one, star_zero,
        one_mul, zero_mul, add_zero, mul_one, mul_zero, Complex.ofReal_pow]
      ring
    rw [hinner, Complex.normSq_apply, hsin2]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [hsc]
  · have hinner : spinorInner spinUp ((Rx * Ry) *ᵥ spinUp) =
        ((c ^ 2 : ℝ) : ℂ) - Complex.I * ((s ^ 2 : ℝ) : ℂ) := by
      rw [hRx, hRy]
      simp only [spinorInner, spinUp, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, star_one, star_zero,
        one_mul, zero_mul, add_zero, mul_one, mul_zero, Complex.ofReal_pow]
      ring
    rw [hinner, Complex.normSq_apply, hsin2]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [hsc]
  · have hinner : spinorInner spinUp ((Rx * Rx) *ᵥ spinUp) =
        ((c ^ 2 - s ^ 2 : ℝ) : ℂ) := by
      rw [hRx]
      simp only [spinorInner, spinUp, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, star_one, star_zero,
        one_mul, zero_mul, add_zero, mul_one, mul_zero, Complex.ofReal_sub, Complex.ofReal_pow]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hinner, Complex.normSq_ofReal, hsin2]
    nlinarith [hsc]
  · rw [hRx, hRy]
    ext i j
    match i, j with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
      simp only [pauliDot, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
        Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_pow]
      ring

/-- Strict timelikeness of the rest chiral mass current `J(u, iu)` for every nonzero `u ≠ 0`. -/
theorem dst_rest_current_strict_timelike {u : DualSpinor} (hu : u ≠ 0) :
    Q31 (diracCurrent u (fun k => Complex.I * u k)) < 0 := by
  rw [(diracCurrent_rest_pair u).2]
  have hnorm_pos : 0 < spinorNormSq u := by
    unfold spinorNormSq
    have h0 : 0 ≤ Complex.normSq (u 0) := Complex.normSq_nonneg _
    have h1 : 0 ≤ Complex.normSq (u 1) := Complex.normSq_nonneg _
    by_contra hle
    have hz : Complex.normSq (u 0) + Complex.normSq (u 1) = 0 := by linarith
    have hu0 : u 0 = 0 := Complex.normSq_eq_zero.mp (by linarith)
    have hu1 : u 1 = 0 := Complex.normSq_eq_zero.mp (by linarith)
    apply hu
    ext k; fin_cases k <;> assumption
  nlinarith [sq_pos_of_pos hnorm_pos]

/-- Interferometer clock observable `M_{-1}` has diagonal real part `cos(2π j / N)` at site `j`. -/
theorem dst_clock_neg_one_re {N : ℕ} [NeZero N] (j : ZMod N) :
    (dualCircleClockMatrix (N := N) (-1 : ZMod N) j j).re =
      Real.cos (2 * Real.pi * j.val / N) := by
  rw [dualCircleClockMatrix_apply, ite_eq_left rfl]
  have hchar : dualCircleChar (-1 : ZMod N) j = expAngle (2 * Real.pi * j.val / N) := by
    have hinv := dualCircleChar_add_left (-1 : ZMod N) 1 j
    rw [neg_add_cancel, dualCircleChar_zero_left] at hinv
    have hstar : dualCircleChar (-1 : ZMod N) j = star (dualCircleChar (1 : ZMod N) j) := by
      calc
        dualCircleChar (-1 : ZMod N) j
            = dualCircleChar (-1 : ZMod N) j *
                (dualCircleChar (1 : ZMod N) j * star (dualCircleChar (1 : ZMod N) j)) := by
              rw [mul_comm (dualCircleChar 1 j), dualCircleChar_conj_mul, mul_one]
        _ = (dualCircleChar (-1 : ZMod N) j * dualCircleChar (1 : ZMod N) j) *
              star (dualCircleChar (1 : ZMod N) j) := by ring
        _ = star (dualCircleChar (1 : ZMod N) j) := by rw [← hinv, one_mul]
    rw [hstar, star_dualCircleChar]
    by_cases hN1 : N = 1
    · subst hN1
      have hj0 : j.val = 0 := Nat.lt_one_iff.mp j.val_lt
      simp [hj0, expAngle_zero]
    · have : Fact (1 < N) := ⟨by have := NeZero.ne N; omega⟩
      rw [ZMod.val_one N, one_mul]
  rw [hchar, expAngle, Complex.exp_ofReal_mul_I_re]

end DoubleSpacetimeTheory
