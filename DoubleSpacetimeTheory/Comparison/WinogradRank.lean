import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Nat.Totient
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Quotient

/-!
# Winograd / Alder–Strassen tensor-rank lower bounds and cyclotomic splitting over `ℚ`

This module formalizes:
1. Bilinear multiplication decompositions `BilinearMulDecomp K A R` of finite-dimensional
   `K`-algebras (equivalent to rank-`R` expressions for the structure tensor `T_A`).
2. The Alder–Strassen / Winograd lower bound:
   - `R ≥ 2 dim_K(L) - 1` for every finite-dimensional division algebra (in particular field
     extension) `L / K`;
   - `R ≥ 2 (∑_i dim_K(L_i)) - t` for every finite product `∏_{i=1}^t L_i` of finite-dimensional
     division algebras over `K`.
3. The rational cyclotomic splitting
   `ℚ[X] / (X^N - 1) ≃ₐ[ℚ] ∏_{d ∣ N} ℚ[X] / (Φ_d(X))`,
   where each factor `ℚ[X] / (Φ_d(X)) ≅ ℚ(ζ_d)` is a field of degree `φ(d)`.
4. The resulting arithmetic tensor-rank lower bounds over `ℚ`:
   - `R_ℚ(T_{ℚ(ζ_d)}) ≥ 2 φ(d) - 1` (strictly exceeding `φ(d)` for every `d ≥ 3`);
   - `R_ℚ(T_{ℤ/Nℤ}) ≥ 2 N - τ(N)` (strictly exceeding `N = R_ℂ(T_{ℤ/Nℤ})` for every `N ≥ 3`).
-/

namespace DoubleSpacetimeTheory

open Polynomial Finset
open scoped BigOperators

/-- A rank-`R` bilinear decomposition of the multiplication of a `K`-algebra `A`:
`x * y = ∑ r : Fin R, (α r x * β r y) • w r`. This is equivalent to expressing the order-3
structure tensor `T_A` as a sum of `R` rank-1 tensors over `K`. -/
structure BilinearMulDecomp (K A : Type*) [Field K] [Ring A] [Algebra K A] (R : ℕ) where
  α : Fin R → (A →ₗ[K] K)
  β : Fin R → (A →ₗ[K] K)
  w : Fin R → A
  mul_eq : ∀ x y : A, x * y = ∑ r : Fin R, (α r x * β r y) • w r

/-- Transfer a rank-`R` bilinear decomposition along a `K`-algebra isomorphism. -/
def BilinearMulDecomp.transfer {K A B : Type*} [Field K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] {R : ℕ} (e : A ≃ₐ[K] B) (d : BilinearMulDecomp K A R) :
    BilinearMulDecomp K B R where
  α r := (d.α r).comp e.symm.toLinearMap
  β r := (d.β r).comp e.symm.toLinearMap
  w r := e (d.w r)
  mul_eq x y := by
    have h := congrArg e (d.mul_eq (e.symm x) (e.symm y))
    simp only [map_mul, AlgEquiv.apply_symm_apply, map_sum, map_smul] at h
    simpa [LinearMap.comp_apply] using h

section AlderStrassen

variable {K : Type*} [Field K]

/-- Helper: extract a finite subset of an index set whose image forms a basis of a
finite-dimensional vector space `V` whenever the family spans `V`. -/
private lemma exists_finset_basis_of_span_top {V ι : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (v : ι → V)
    (hspan : Submodule.span K (Set.range v) = ⊤) :
    ∃ T : Finset ι,
      LinearIndependent K (fun i : T => v i) ∧
      Submodule.span K (Set.range (fun i : T => v i)) = ⊤ ∧
      T.card = Module.finrank K V := by
  classical
  have hex := exists_linearIndependent K (Set.range v)
  rcases hex with ⟨s, hs_sub, hs_span, hs_ind⟩
  have : Finite s := hs_ind.finite
  have hs_fin : s.Finite := Set.finite_coe_iff.mp inferInstance
  have hpre : ∀ x : s, ∃ i : ι, v i = x.1 := fun x => hs_sub x.2
  choose g hg using hpre
  let T : Finset ι :=
    Finset.univ.image (fun x : hs_fin.toFinset => g ⟨x.1, hs_fin.mem_toFinset.mp x.2⟩)
  have hT_image : Set.range (fun i : T => v i) = s := by
    ext y
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      simp only [T, Finset.mem_image, Finset.mem_univ, true_and] at hi
      rcases hi with ⟨x, rfl⟩
      dsimp only
      rw [hg]
      exact hs_fin.mem_toFinset.mp x.2
    · intro hy
      let x : hs_fin.toFinset := ⟨y, hs_fin.mem_toFinset.mpr hy⟩
      have hmem : g ⟨x.1, hs_fin.mem_toFinset.mp x.2⟩ ∈ T := by
        simp only [T, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨x, rfl⟩
      exact ⟨⟨g ⟨x.1, hs_fin.mem_toFinset.mp x.2⟩, hmem⟩, hg _⟩
  have hinj : Function.Injective (fun i : T => v i) := by
    intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq
    simp only [T, Finset.mem_image, Finset.mem_univ, true_and] at hi₁ hi₂
    rcases hi₁ with ⟨x₁, rfl⟩
    rcases hi₂ with ⟨x₂, rfl⟩
    have hx : x₁.1 = x₂.1 := by
      have h1 := hg ⟨x₁.1, hs_fin.mem_toFinset.mp x₁.2⟩
      have h2 := hg ⟨x₂.1, hs_fin.mem_toFinset.mp x₂.2⟩
      exact h1.symm.trans (heq.trans h2)
    have hx' : x₁ = x₂ := Subtype.ext hx
    subst hx'
    rfl
  have hT_ind : LinearIndependent K (fun i : T => v i) := by
    have heq_fn : (fun i : T => v i) = (fun x : s => x.1) ∘
        (fun i : T => (⟨v i, by rw [← hT_image]; exact ⟨i, rfl⟩⟩ : s)) := rfl
    rw [heq_fn]
    refine hs_ind.comp _ ?_
    intro i₁ i₂ h
    exact hinj (congrArg Subtype.val h)
  have hT_span : Submodule.span K (Set.range (fun i : T => v i)) = ⊤ := by
    rw [hT_image, hs_span, hspan]
  let b : Module.Basis T K V := Module.Basis.mk hT_ind hT_span.ge
  have hcard : T.card = Module.finrank K V := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_coe]
  exact ⟨T, hT_ind, hT_span, hcard⟩

/-- Core Alder–Strassen induction step: peeling off one finite-dimensional division-algebra
factor `L` from `L × B` reduces the bilinear rank by at least `2 dim_K(L) - 1`. -/
theorem alder_strassen_prod_step {L B : Type*} [DivisionRing L] [Algebra K L]
    [FiniteDimensional K L] [Ring B] [Algebra K B] {R : ℕ}
    (d : BilinearMulDecomp K (L × B) R) :
    2 * Module.finrank K L - 1 ≤ R ∧
      Nonempty (BilinearMulDecomp K B (R - (2 * Module.finrank K L - 1))) := by
  classical
  set n := Module.finrank K L
  have hn_pos : 0 < n := Module.finrank_pos
  let αL : Fin R → Module.Dual K L := fun r => (d.α r).comp (LinearMap.inl K L B)
  -- Step 1: `{αL r}` spans `Dual K L` because `αL r x = 0 ∀ r ⇒ (x, 0) * (1, 0) = 0 ⇒ x = 0`.
  have hα_ker : ∀ x : L, (∀ r : Fin R, αL r x = 0) → x = 0 := by
    intro x hx
    have hmul := congrArg Prod.fst (d.mul_eq (x, 0) (1, 0))
    simp only [Prod.fst_mul, mul_one, Prod.fst_sum, Prod.smul_fst] at hmul
    have hzero : ∀ r : Fin R, (d.α r (x, 0) * d.β r (1, 0)) • (d.w r).1 = 0 := by
      intro r
      have hr : d.α r (x, 0) = 0 := hx r
      simp [hr]
    rw [Finset.sum_eq_zero (fun r _ => hzero r)] at hmul
    exact hmul
  have hα_span : Submodule.span K (Set.range αL) = ⊤ := by
    set S : Submodule K (Module.Dual K L) := Submodule.span K (Set.range αL)
    by_contra hne
    have hlt : Module.finrank K S < Module.finrank K (Module.Dual K L) :=
      Submodule.finrank_lt hne
    have hdual_dim : Module.finrank K (Module.Dual K L) = n := Subspace.dual_finrank_eq
    have hSdual_dim : Module.finrank K (Module.Dual K S) = Module.finrank K S :=
      Subspace.dual_finrank_eq
    let Φ : L →ₗ[K] Module.Dual K S :=
      { toFun := fun x =>
          { toFun := fun f => f.1 x
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        map_add' := fun x y => by ext f; exact map_add f.1 x y
        map_smul' := fun c x => by ext f; exact map_smul f.1 c x }
    have hnot_inj : ¬ Function.Injective Φ := by
      intro hinj
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      omega
    rw [injective_iff_map_eq_zero] at hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨x, hΦx, hx0⟩
    apply hx0
    apply hα_ker x
    intro r
    have hrS : αL r ∈ S := Submodule.subset_span ⟨r, rfl⟩
    exact congrArg (fun φ : Module.Dual K S => φ ⟨αL r, hrS⟩) hΦx
  -- Step 2: Extract a basis `T ⊆ Fin R` of `Dual K L`, with `|T| = n`.
  obtain ⟨T, hT_ind, hT_span, hT_card⟩ := exists_finset_basis_of_span_top αL hα_span
  have hT_card_n : T.card = n := by rw [hT_card, Subspace.dual_finrank_eq]
  -- Step 3: `evalT : L →ₗ[K] (T → K)` is bijective.
  let evalT : L →ₗ[K] (T → K) := LinearMap.pi (fun r : T => αL r.1)
  have hevalT_inj : Function.Injective evalT := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hall : ∀ φ : Module.Dual K L, φ x = 0 := by
      intro φ
      have hmem : φ ∈ Submodule.span K (Set.range (fun r : T => αL r.1)) := by
        rw [hT_span]; trivial
      refine Submodule.span_induction ?_ (by simp) (fun f g _ _ hf hg => by simp [hf, hg])
        (fun c f _ hf => by simp [hf]) hmem
      rintro _ ⟨r, rfl⟩
      exact congrFun hx r
    by_contra hx0
    let bL := Module.finBasis K L
    have hcoord : ∃ i, bL.coord i x ≠ 0 := by
      by_contra h
      push Not at h
      apply hx0
      rw [← bL.sum_repr x]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : bL.repr x i = 0 := h i
      rw [hi, zero_smul]
    rcases hcoord with ⟨i, hi⟩
    exact hi (hall (bL.coord i))
  have hevalT_dim : Module.finrank K L = Module.finrank K (T → K) := by
    rw [Module.finrank_pi, Fintype.card_coe, hT_card_n]
  have hevalT_surj : Function.Surjective evalT :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hevalT_dim).mp hevalT_inj
  -- Step 4: Pick `r₀ ∈ T`, set `T' = T.erase r₀`, find `x₁ ∈ L` with `αL r₀ x₁ = 1` and
  -- `αL r x₁ = 0` for `r ∈ T'`.
  have hT_nonempty : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r₀, hr₀⟩ := hT_nonempty
  set T' : Finset (Fin R) := T.erase r₀
  have hT'_card : T'.card = n - 1 := by
    rw [Finset.card_erase_of_mem hr₀, hT_card_n]
  obtain ⟨x₁, hx₁⟩ := hevalT_surj (Pi.single (⟨r₀, hr₀⟩ : T) (1 : K))
  have hx₁_r0 : αL r₀ x₁ = 1 := by
    have := congrFun hx₁ ⟨r₀, hr₀⟩
    simpa [evalT] using this
  have hx₁_T' : ∀ r ∈ T', αL r x₁ = 0 := by
    intro r hr
    have hrT : r ∈ T := Finset.mem_of_mem_erase hr
    have hne : (⟨r, hrT⟩ : T) ≠ ⟨r₀, hr₀⟩ := fun h =>
      (Finset.ne_of_mem_erase hr) (congrArg Subtype.val h)
    have := congrFun hx₁ ⟨r, hrT⟩
    simpa [evalT, Pi.single_eq_of_ne hne] using this
  have hx₁_ne : x₁ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hx₁_r0
    exact zero_ne_one hx₁_r0
  -- Step 5: Let `U = {r | αL r x₁ ≠ 0}`. Then `Disjoint T' U` and `{wL r | r ∈ U}` spans `L`.
  set U : Finset (Fin R) := Finset.univ.filter (fun r => αL r x₁ ≠ 0)
  have hdisj_TU : Disjoint T' U := by
    rw [Finset.disjoint_left]
    intro r hrT' hrU
    exact (Finset.mem_filter.mp hrU).2 (hx₁_T' r hrT')
  let wL : U → L := fun r => (d.w r.1).1
  have hwL_span : Submodule.span K (Set.range wL) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hmul := congrArg Prod.fst (d.mul_eq (x₁, 0) (x₁⁻¹ * z, 0))
    simp only [Prod.fst_mul, mul_inv_cancel_left₀ hx₁_ne, Prod.fst_sum, Prod.smul_fst] at hmul
    rw [hmul]
    refine Submodule.sum_mem _ fun r _ => ?_
    by_cases hr : αL r x₁ = 0
    · have h0 : d.α r (x₁, 0) = 0 := hr
      simp [h0]
    · have hrU : r ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨r, hrU⟩, rfl⟩)
  -- Step 6: Extract `U₀ ⊆ U` of size `n` such that `{wL r | r ∈ U₀}` is a basis of `L`.
  obtain ⟨U₀_sub, hU₀_ind, hU₀_span, hU₀_card⟩ := exists_finset_basis_of_span_top wL hwL_span
  let U₀ : Finset (Fin R) := U₀_sub.map ⟨Subtype.val, Subtype.val_injective⟩
  have hU₀_sub_U : U₀ ⊆ U := by
    intro r hr
    rcases Finset.mem_map.mp hr with ⟨u, _, rfl⟩
    exact u.2
  have hU₀_card_n : U₀.card = n := by
    rw [Finset.card_map, hU₀_card]
  have hdisj : Disjoint T' U₀ := Disjoint.mono_right hU₀_sub_U hdisj_TU
  have hunion_card : (T' ∪ U₀).card = 2 * n - 1 := by
    rw [Finset.card_union_of_disjoint hdisj, hT'_card, hU₀_card_n]
    omega
  have hle_R : 2 * n - 1 ≤ R := by
    rw [← hunion_card]
    simpa [Fintype.card_fin] using Finset.card_le_univ (T' ∪ U₀)
  refine ⟨hle_R, ?_⟩
  -- Step 7: Build `ψ : L × B →ₗ[K] B` killing `d.w r` for `r ∈ U₀` and fixing `{0} × B`.
  let bU : Module.Basis U₀_sub K L := Module.Basis.mk hU₀_ind hU₀_span.ge
  let γ : L →ₗ[K] B := bU.constr K (fun u : U₀_sub => (d.w u.1.1).2)
  let ψ : L × B →ₗ[K] B := LinearMap.snd K L B - γ.comp (LinearMap.fst K L B)
  have hψ_snd : ∀ b : B, ψ (0, b) = b := by
    intro b
    simp [ψ]
  have hψ_kill : ∀ r ∈ U₀, ψ (d.w r) = 0 := by
    intro r hr
    rcases Finset.mem_map.mp hr with ⟨u, hu, rfl⟩
    have hbu : bU ⟨u, hu⟩ = (d.w u.1).1 := by
      simp [bU, wL]
    change (d.w u.1).2 - γ (d.w u.1).1 = 0
    rw [← hbu, Module.Basis.constr_basis, sub_self]
  -- Step 8: Build `f : B →ₗ[K] L` killing `d.α r (f b, b)` for `r ∈ T'`.
  let evalT' : L →ₗ[K] (T' → K) := LinearMap.pi (fun r : T' => αL r.1)
  have hevalT'_surj : Function.Surjective evalT' := by
    intro g
    let gfull : T → K := fun r => if hr : r.1 ∈ T' then g ⟨r.1, hr⟩ else 0
    obtain ⟨x, hx⟩ := hevalT_surj gfull
    refine ⟨x, ?_⟩
    ext ⟨r, hr⟩
    have hrT : r ∈ T := Finset.mem_of_mem_erase hr
    have := congrFun hx ⟨r, hrT⟩
    simpa [evalT', evalT, gfull, hr] using this
  obtain ⟨s, hs⟩ := evalT'.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hevalT'_surj)
  let rhs : B →ₗ[K] (T' → K) :=
    LinearMap.pi (fun r : T' => -(d.α r.1).comp (LinearMap.inr K L B))
  let f : B →ₗ[K] L := s.comp rhs
  have hf_kill : ∀ b : B, ∀ r ∈ T', d.α r (f b, b) = 0 := by
    intro b r hr
    have hsplit : (f b, b) = LinearMap.inl K L B (f b) + LinearMap.inr K L B b := by
      ext <;> simp
    rw [hsplit, map_add]
    have h1 : d.α r (LinearMap.inl K L B (f b)) = evalT' (f b) ⟨r, hr⟩ := rfl
    have h2 : evalT' (f b) = rhs b := by
      change (evalT'.comp s) (rhs b) = rhs b
      rw [hs]; rfl
    rw [h1, h2]
    change -(d.α r (0, b)) + d.α r (0, b) = 0
    ring
  -- Step 9: Restrict the bilinear sum to `rem = univ \ (T' ∪ U₀)` of cardinality `R - (2n - 1)`.
  set rem : Finset (Fin R) := Finset.univ \ (T' ∪ U₀)
  have hrem_card : rem.card = R - (2 * n - 1) := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hunion_card]
  let eRem : Fin (R - (2 * n - 1)) ≃ rem :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrem_card])).symm
  refine ⟨{
    α := fun k => (d.α (eRem k).1).comp (f.prod (LinearMap.id : B →ₗ[K] B))
    β := fun k => (d.β (eRem k).1).comp (LinearMap.inr K L B)
    w := fun k => ψ (d.w (eRem k).1)
    mul_eq := fun b b' => by
      have hprod : ((f b, b) : L × B) * (0, b') = (0, b * b') := by
        ext <;> simp
      have hmul := congrArg ψ (d.mul_eq (f b, b) (0, b'))
      rw [hprod, hψ_snd, map_sum] at hmul
      simp_rw [map_smul] at hmul
      rw [hmul]
      have hsub :
          ∑ r : Fin R, (d.α r (f b, b) * d.β r (0, b')) • ψ (d.w r) =
          ∑ r ∈ rem, (d.α r (f b, b) * d.β r (0, b')) • ψ (d.w r) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
        have hmem : r ∈ T' ∪ U₀ := by
          by_contra hnot
          exact hr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hnot⟩)
        rcases Finset.mem_union.mp hmem with hrT' | hrU₀
        · simp [hf_kill b r hrT']
        · simp [hψ_kill r hrU₀]
      rw [hsub]
      rw [← Finset.sum_attach rem]
      exact (Fintype.sum_equiv eRem _ _ fun _ => rfl).symm
  }⟩

/-- Winograd's lower bound for a single finite-dimensional division algebra (in particular any
finite field extension `L / K`): `R_K(T_L) ≥ 2 [L : K] - 1`. -/
theorem winograd_division_lower_bound {L : Type*} [DivisionRing L] [Algebra K L]
    [FiniteDimensional K L] {R : ℕ} (d : BilinearMulDecomp K L R) :
    2 * Module.finrank K L - 1 ≤ R := by
  let e : L ≃ₐ[K] L × PUnit.{1} :=
    { toFun := fun x => (x, PUnit.unit)
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, u⟩ => by cases u; rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  exact (alder_strassen_prod_step (d.transfer e)).1

/-- Generalized Alder–Strassen lower bound for a finite product of finite-dimensional division
algebras `∏_{i ∈ s} L_i` over `K`:
`R_K(T_{∏_{i ∈ s} L_i}) ≥ 2 (∑_{i ∈ s} dim_K(L_i)) - |s|`. -/
theorem alder_strassen_finset_prod_lower_bound {ι : Type*}
    (L : ι → Type*) [∀ i, DivisionRing (L i)] [∀ i, Algebra K (L i)]
    [∀ i, FiniteDimensional K (L i)] (s : Finset ι) {R : ℕ}
    (d : BilinearMulDecomp K (∀ i : s, L i.1) R) :
    2 * (∑ i ∈ s, Module.finrank K (L i)) - s.card ≤ R := by
  classical
  induction s using Finset.induction_on generalizing R with
  | empty => simp
  | @insert a t ha ih =>
      let s' : Finset ι := insert a t
      let e : (∀ i : s', L i.1) ≃ₐ[K] L a × (∀ i : t, L i.1) :=
        { toFun := fun f => (f ⟨a, Finset.mem_insert_self a t⟩,
            fun i => f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
          invFun := fun p i =>
            if h : i.1 = a then h ▸ p.1
            else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
          left_inv := fun f => by
            funext ⟨i, hi⟩
            by_cases h : i = a
            · subst h; simp
            · simp [h]
          right_inv := fun ⟨x, g⟩ => by
            apply Prod.ext
            · simp
            · funext ⟨i, hi⟩
              have hne : i ≠ a := fun h => ha (h ▸ hi)
              simp [hne]
          map_mul' := fun _ _ => by
            apply Prod.ext
            · rfl
            · funext _; rfl
          map_add' := fun _ _ => by
            apply Prod.ext
            · rfl
            · funext _; rfl
          commutes' := fun _ => by
            apply Prod.ext
            · rfl
            · funext _; rfl }
      obtain ⟨hstep, ⟨drem⟩⟩ := alder_strassen_prod_step (d.transfer e)
      have hih := ih drem
      have hpos_a : 1 ≤ Module.finrank K (L a) := Module.finrank_pos
      have hpos_t : t.card ≤ ∑ i ∈ t, Module.finrank K (L i) := by
        calc t.card = ∑ _i ∈ t, 1 := by simp
          _ ≤ ∑ i ∈ t, Module.finrank K (L i) :=
            Finset.sum_le_sum fun i _ => Module.finrank_pos
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      omega

/-- Fintype corollary of Alder–Strassen: for `A = ∀ i : ι, L i` with finite `ι` and each `L i`
a finite-dimensional division algebra over `K`, `2 * ∑ i, finrank K (L i) - Fintype.card ι ≤ R`. -/
theorem alder_strassen_pi_lower_bound {ι : Type*} [Fintype ι]
    (L : ι → Type*) [∀ i, DivisionRing (L i)] [∀ i, Algebra K (L i)]
    [∀ i, FiniteDimensional K (L i)] {R : ℕ}
    (d : BilinearMulDecomp K (∀ i : ι, L i) R) :
    2 * (∑ i : ι, Module.finrank K (L i)) - Fintype.card ι ≤ R := by
  let e : (∀ i : ι, L i) ≃ₐ[K] (∀ i : (Finset.univ : Finset ι), L i.1) :=
    { toFun := fun f i => f i.1
      invFun := fun f i => f ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  simpa using alder_strassen_finset_prod_lower_bound L Finset.univ (d.transfer e)

end AlderStrassen

section CyclotomicSplitting

/-- Each cyclotomic quotient `ℚ[X] / (Φ_d(X))` is a field of dimension `φ(d)` over `ℚ`. -/
lemma cyclotomic_ideal_isMaximal {d : ℕ} (hd : 0 < d) :
    (Ideal.span ({cyclotomic d ℚ} : Set ℚ[X])).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (cyclotomic.irreducible_rat hd)

/-- Dimension of the cyclotomic quotient `ℚ[X] / (Φ_d(X))` over `ℚ` is `φ(d)`. -/
theorem finrank_rat_cyclotomic_quotient (d : ℕ) :
    Module.finrank ℚ (ℚ[X] ⧸ Ideal.span ({cyclotomic d ℚ} : Set ℚ[X])) = Nat.totient d := by
  have hmonic : (cyclotomic d ℚ).Monic := cyclotomic.monic d ℚ
  let b := (AdjoinRoot.powerBasis' hmonic).basis
  let e : AdjoinRoot (cyclotomic d ℚ) ≃ₗ[ℚ]
      (ℚ[X] ⧸ Ideal.span ({cyclotomic d ℚ} : Set ℚ[X])) := LinearEquiv.refl ℚ _
  rw [← LinearEquiv.finrank_eq e, Module.finrank_eq_card_basis b, Fintype.card_fin,
    AdjoinRoot.powerBasis'_dim, natDegree_cyclotomic]

/-- Rational cyclotomic splitting of the cyclic group algebra `ℚ[X] / (X^N - 1)`:
`ℚ[X] / (X^N - 1) ≃ₐ[ℚ] ∏_{d ∣ N} ℚ[X] / (Φ_d(X))`. -/
noncomputable def ratCyclicAlgCyclotomicEquiv (N : ℕ) (hN : 0 < N) :
    (ℚ[X] ⧸ Ideal.span ({X ^ N - 1} : Set ℚ[X])) ≃ₐ[ℚ]
      (∀ d : N.divisors, ℚ[X] ⧸ Ideal.span ({cyclotomic d.1 ℚ} : Set ℚ[X])) := by
  classical
  let I : N.divisors → Ideal ℚ[X] := fun d => Ideal.span ({cyclotomic d.1 ℚ} : Set ℚ[X])
  have hcop : Pairwise (fun d₁ d₂ : N.divisors => IsCoprime (I d₁) (I d₂)) := by
    intro d₁ d₂ hne
    have hval : d₁.1 ≠ d₂.1 := fun h => hne (Subtype.ext h)
    rw [Ideal.isCoprime_span_singleton_iff]
    exact cyclotomic.isCoprime_rat hval
  have hinf_eq : (⨅ d : N.divisors, I d) = Ideal.span ({X ^ N - 1} : Set ℚ[X]) := by
    have hprod : (∏ d : N.divisors, I d) = Ideal.span ({X ^ N - 1} : Set ℚ[X]) := by
      have hspan_prod : (∏ d : N.divisors, Ideal.span ({cyclotomic d.1 ℚ} : Set ℚ[X])) =
          Ideal.span ({∏ d : N.divisors, cyclotomic d.1 ℚ} : Set ℚ[X]) := by
        rw [Ideal.prod_span_singleton]
      rw [hspan_prod]
      have hcyc : (∏ d : N.divisors, cyclotomic d.1 ℚ) = X ^ N - 1 := by
        rw [Finset.prod_coe_sort N.divisors (fun d => cyclotomic d ℚ)]
        exact prod_cyclotomic_eq_X_pow_sub_one hN ℚ
      rw [hcyc]
    rw [← hprod]
    exact ((Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ)
      (fun i _ j _ hij => hcop hij)).trans (by simp)).symm
  let eRing : (ℚ[X] ⧸ Ideal.span ({X ^ N - 1} : Set ℚ[X])) ≃+*
      (∀ d : N.divisors, ℚ[X] ⧸ I d) :=
    (Ideal.quotEquivOfEq hinf_eq.symm).trans (Ideal.quotientInfRingEquivPiQuotient I hcop)
  refine AlgEquiv.ofRingEquiv (f := eRing) fun q => ?_
  funext d
  change (Ideal.quotientInfRingEquivPiQuotient I hcop)
      ((Ideal.quotEquivOfEq hinf_eq.symm) (Ideal.Quotient.mk _ (C q))) d =
    Ideal.Quotient.mk _ (C q)
  rw [Ideal.quotEquivOfEq_mk, Ideal.quotientInfRingEquivPiQuotient_mk_apply]

/-- Winograd lower bound for every rational cyclotomic field factor `ℚ(ζ_d)`:
`R_ℚ(T_{ℚ(ζ_d)}) ≥ 2 φ(d) - 1`. -/
theorem winograd_cyclotomic_rank {d R : ℕ} (hd : 0 < d)
    (decomp : BilinearMulDecomp ℚ (ℚ[X] ⧸ Ideal.span ({cyclotomic d ℚ} : Set ℚ[X])) R) :
    2 * Nat.totient d - 1 ≤ R := by
  have : (Ideal.span ({cyclotomic d ℚ} : Set ℚ[X])).IsMaximal := cyclotomic_ideal_isMaximal hd
  let : Field (ℚ[X] ⧸ Ideal.span ({cyclotomic d ℚ} : Set ℚ[X])) := Ideal.Quotient.field _
  have : FiniteDimensional ℚ (ℚ[X] ⧸ Ideal.span ({cyclotomic d ℚ} : Set ℚ[X])) :=
    Module.finite_of_finrank_pos
      (by rw [finrank_rat_cyclotomic_quotient]; exact Nat.totient_pos.mpr hd)
  have h := winograd_division_lower_bound decomp
  rwa [finrank_rat_cyclotomic_quotient] at h

/-- Strict rank gap for every nontrivial cyclotomic factor (`d ≥ 3`): `φ(d) < 2 φ(d) - 1 ≤ R`. -/
theorem winograd_cyclotomic_rank_gt {d R : ℕ} (hd : 3 ≤ d)
    (decomp : BilinearMulDecomp ℚ (ℚ[X] ⧸ Ideal.span ({cyclotomic d ℚ} : Set ℚ[X])) R) :
    Nat.totient d < R := by
  have hlb := winograd_cyclotomic_rank (by omega : 0 < d) decomp
  have hphi : 2 ≤ Nat.totient d := by
    rw [Nat.totient]
    have hsub : ({1, d - 1} : Finset ℕ) ⊆ (Finset.range d).filter d.Coprime := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_range]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨by omega, Nat.coprime_one_right d⟩
      · refine ⟨by omega, ?_⟩
        rw [Nat.coprime_comm]
        have hsum : d = (d - 1) + 1 := by omega
        conv_rhs => rw [hsum]
        exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (d - 1))
    have hcard : ({1, d - 1} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
    exact hcard ▸ Finset.card_le_card hsub
  omega

/-- Global Winograd / Alder–Strassen lower bound for the cyclic convolution algebra over `ℚ`:
`R_ℚ(T_{ℤ/Nℤ}) ≥ 2 N - τ(N)`, where `τ(N) = |{d ∣ N}|` is the divisor count. -/
theorem winograd_cyclic_conv_rat_rank {N R : ℕ} (hN : 0 < N)
    (decomp : BilinearMulDecomp ℚ (ℚ[X] ⧸ Ideal.span ({X ^ N - 1} : Set ℚ[X])) R) :
    2 * N - N.divisors.card ≤ R := by
  classical
  let L : N.divisors → Type := fun d => ℚ[X] ⧸ Ideal.span ({cyclotomic d.1 ℚ} : Set ℚ[X])
  have hpos : ∀ d : N.divisors, 0 < d.1 := fun d => Nat.pos_of_mem_divisors d.2
  have : ∀ d : N.divisors, (Ideal.span ({cyclotomic d.1 ℚ} : Set ℚ[X])).IsMaximal :=
    fun d => cyclotomic_ideal_isMaximal (hpos d)
  let : ∀ d : N.divisors, Field (L d) := fun d => Ideal.Quotient.field _
  have : ∀ d : N.divisors, FiniteDimensional ℚ (L d) := fun d =>
    Module.finite_of_finrank_pos (by
      dsimp [L]
      rw [finrank_rat_cyclotomic_quotient]
      exact Nat.totient_pos.mpr (hpos d))
  have h := alder_strassen_pi_lower_bound L (decomp.transfer (ratCyclicAlgCyclotomicEquiv N hN))
  have hsum : (∑ d : N.divisors, Module.finrank ℚ (L d)) = N := by
    have h1 : ∀ d : N.divisors, Module.finrank ℚ (L d) = Nat.totient d.1 :=
      fun d => finrank_rat_cyclotomic_quotient d.1
    simp_rw [h1]
    rw [Finset.sum_coe_sort N.divisors Nat.totient]
    exact Nat.sum_totient N
  have hcard : Fintype.card N.divisors = N.divisors.card := Fintype.card_coe N.divisors
  rwa [hsum, hcard] at h

/-- For every `N ≥ 3`, the divisor count satisfies `τ(N) < N`, so the rational tensor rank of
cyclic convolution strictly exceeds the complex rank `N`: `N < 2 N - τ(N) ≤ R_ℚ(T_{ℤ/Nℤ})`. -/
theorem winograd_cyclic_conv_rat_rank_gt {N R : ℕ} (hN : 3 ≤ N)
    (decomp : BilinearMulDecomp ℚ (ℚ[X] ⧸ Ideal.span ({X ^ N - 1} : Set ℚ[X])) R) :
    N < R := by
  have hlb := winograd_cyclic_conv_rat_rank (by omega : 0 < N) decomp
  have hsub : N.divisors ⊂ Finset.Icc 1 N := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro d hd
      rw [Finset.mem_Icc]
      exact ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)⟩
    · intro heq
      have hmem : N - 1 ∈ N.divisors := by
        rw [heq, Finset.mem_Icc]
        omega
      have hdvd : N - 1 ∣ N := Nat.dvd_of_mem_divisors hmem
      have h1 : N - 1 ∣ 1 := by
        have hsub' : N - (N - 1) = 1 := by omega
        have hdiv := Nat.dvd_sub hdvd (dvd_refl (N - 1))
        rwa [hsub'] at hdiv
      have : N - 1 ≤ 1 := Nat.le_of_dvd (by decide) h1
      omega
  have htau_lt : N.divisors.card < N := by
    have hlt := Finset.card_lt_card hsub
    simpa [Nat.card_Icc] using hlt
  omega

end CyclotomicSplitting

end DoubleSpacetimeTheory
