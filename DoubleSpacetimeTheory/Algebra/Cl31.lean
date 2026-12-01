import DoubleSpacetimeTheory.Algebra.Biquaternion
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# The Clifford algebra Cl(3,1)

Signature `(-,+,+,+)`. The four generators are the biquaternion elements
`j`, `kI`, `kJ`, and `kK`, and the resulting algebra map is the identification
used in the paper.
-/

namespace DoubleSpacetimeTheory

open CliffordAlgebra TensorProduct

/-- Minkowski quadratic form of signature `(-,+,+,+)`. -/
def Q31 : QuadraticForm ℝ (Fin 4 → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (fun i : Fin 4 => if i = 0 then (-1 : ℝ) else 1)

abbrev Cl31 := CliffordAlgebra Q31

def genVec (i : Fin 4) : Fin 4 → ℝ := Pi.single i 1

def clGen (i : Fin 4) : Cl31 := ι Q31 (genVec i)

/-- Images of the orthonormal frame in the biquaternion algebra. -/
def biGen : Fin 4 → Bi
  | 0 => e0
  | 1 => e1
  | 2 => e2
  | 3 => e3

lemma Q31_genVec (i : Fin 4) : Q31 (genVec i) = if i = 0 then -1 else 1 := by
  fin_cases i <;> simp [Q31, genVec, QuadraticMap.weightedSumSquares_apply, Pi.single_apply]

lemma genVec_isOrtho {i j : Fin 4} (h : i ≠ j) : Q31.IsOrtho (genVec i) (genVec j) := by
  rw [QuadraticMap.isOrtho_def]
  fin_cases i <;> fin_cases j <;>
    simp_all [Q31, genVec, QuadraticMap.weightedSumSquares_apply, Pi.single_apply, Pi.add_apply,
      Fin.sum_univ_four]

lemma clGen_sq (i : Fin 4) :
    clGen i * clGen i = algebraMap ℝ Cl31 (if i = 0 then -1 else 1) := by
  simp [clGen, ι_sq_scalar, Q31_genVec]

lemma clGen_anticomm {i j : Fin 4} (h : i ≠ j) : clGen i * clGen j = -(clGen j * clGen i) :=
  ι_mul_ι_comm_of_isOrtho (genVec_isOrtho h)

/-- Linear map sending the orthonormal frame to `e0, e1, e2, e3`. -/
noncomputable def frameMap : (Fin 4 → ℝ) →ₗ[ℝ] Bi :=
  (Pi.basisFun ℝ (Fin 4)).constr ℝ biGen

lemma frameMap_genVec (i : Fin 4) : frameMap (genVec i) = biGen i := by
  simp [frameMap, genVec]

lemma biGen_sq (i : Fin 4) : biGen i * biGen i = algebraMap ℝ Bi (if i = 0 then -1 else 1) := by
  fin_cases i <;> simp [biGen, e0_sq, e1_sq, e2_sq, e3_sq, Algebra.algebraMap_eq_smul_one]

lemma biGen_anticomm {i j : Fin 4} (h : i ≠ j) : biGen i * biGen j + biGen j * biGen i = 0 := by
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact e0_anticomm_pure_qK qI
  · exact e0_anticomm_pure_qK qJ
  · exact e0_anticomm_pure_qK qK
  · rw [add_comm]; exact e0_anticomm_pure_qK qI
  · exact (h rfl).elim
  · exact pure_qK_anticomm qI qJ qI_anticomm_qJ
  · exact pure_qK_anticomm qI qK qI_anticomm_qK
  · rw [add_comm]; exact e0_anticomm_pure_qK qJ
  · rw [add_comm]; exact pure_qK_anticomm qI qJ qI_anticomm_qJ
  · exact (h rfl).elim
  · exact pure_qK_anticomm qJ qK qJ_anticomm_qK
  · rw [add_comm]; exact e0_anticomm_pure_qK qK
  · rw [add_comm]; exact pure_qK_anticomm qI qK qI_anticomm_qK
  · rw [add_comm]; exact pure_qK_anticomm qJ qK qJ_anticomm_qK
  · exact (h rfl).elim

/-- The frame map squares to the Minkowski form, so it lifts through `Cl(3,1)`. -/
lemma smul_gen_sq (i : Fin 4) (p : ℝ) :
    (p • biGen i) * (p • biGen i) = (p * p) • (biGen i * biGen i) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

lemma smul_anticomm {i j : Fin 4} (h : i ≠ j) (p q : ℝ) :
    (p • biGen i) * (q • biGen j) + (q • biGen j) * (p • biGen i) = 0 := by
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm p q]
  rw [← smul_add, biGen_anticomm h, smul_zero]

lemma add_sq_of_anticomm {x y : Bi} (h : x * y + y * x = 0) :
    (x + y) * (x + y) = x * x + y * y := by
  have hyx : y * x = -(x * y) := eq_neg_of_add_eq_zero_right h
  simp only [mul_add, add_mul, hyx, add_assoc, neg_add_cancel_left]

lemma frameMap_expand (v : Fin 4 → ℝ) :
    frameMap v = v 0 • biGen 0 + v 1 • biGen 1 + v 2 • biGen 2 + v 3 • biGen 3 := by
  have hcoord : v = ∑ i, v i • genVec i := by
    ext i
    simp [genVec, Pi.single_apply, Finset.sum_ite_eq]
  conv_lhs => rw [hcoord, map_sum]
  simp_rw [map_smul, frameMap_genVec, Fin.sum_univ_four]

lemma Q31_expand (v : Fin 4 → ℝ) :
    Q31 v = -(v 0 * v 0) + v 1 * v 1 + v 2 * v 2 + v 3 * v 3 := by
  simp [Q31, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four, smul_eq_mul]

lemma frameMap_sq (v : Fin 4 → ℝ) :
    frameMap v * frameMap v = algebraMap ℝ Bi (Q31 v) := by
  rw [frameMap_expand, Q31_expand]
  set a : Bi := v 0 • biGen 0
  set b : Bi := v 1 • biGen 1
  set c : Bi := v 2 • biGen 2
  set d : Bi := v 3 • biGen 3
  have hab : a * b + b * a = 0 := smul_anticomm (by decide : (0 : Fin 4) ≠ 1) _ _
  have hac : a * c + c * a = 0 := smul_anticomm (by decide : (0 : Fin 4) ≠ 2) _ _
  have had : a * d + d * a = 0 := smul_anticomm (by decide : (0 : Fin 4) ≠ 3) _ _
  have hbc : b * c + c * b = 0 := smul_anticomm (by decide : (1 : Fin 4) ≠ 2) _ _
  have hbd : b * d + d * b = 0 := smul_anticomm (by decide : (1 : Fin 4) ≠ 3) _ _
  have hcd : c * d + d * c = 0 := smul_anticomm (by decide : (2 : Fin 4) ≠ 3) _ _
  have hab2 : (a + b) * c + c * (a + b) = 0 := by
    simp only [add_mul, mul_add]
    have hperm : a * c + b * c + (c * a + c * b) = (a * c + c * a) + (b * c + c * b) := by
      abel
    rw [hperm, hac, hbc, zero_add]
  have habc2 : (a + b + c) * d + d * (a + b + c) = 0 := by
    simp only [add_mul, mul_add]
    have hperm : a * d + b * d + c * d + (d * a + d * b + d * c) =
        (a * d + d * a) + ((b * d + d * b) + (c * d + d * c)) := by
      abel
    rw [hperm, had, hbd, hcd, zero_add, zero_add]
  rw [add_sq_of_anticomm habc2, add_sq_of_anticomm hab2, add_sq_of_anticomm hab]
  simp only [a, b, c, d, smul_gen_sq, biGen_sq, smul_smul, Algebra.algebraMap_eq_smul_one]
  rw [← add_smul, ← add_smul, ← add_smul]
  simp

noncomputable def toBi : Cl31 →ₐ[ℝ] Bi :=
  CliffordAlgebra.lift Q31 ⟨frameMap, frameMap_sq⟩

lemma toBi_clGen (i : Fin 4) : toBi (clGen i) = biGen i := by
  rw [toBi, clGen, lift_ι_apply]
  exact frameMap_genVec i

/-- Weight of a generator square: `-1` on the time axis and `+1` on a space axis. -/
def genWeight (i : Fin 4) : ℝ := if i = 0 then -1 else 1

/-- Bubble one generator leftward through a strictly increasing word. -/
def insertGen (i : Fin 4) : List (Fin 4) → ℝ × List (Fin 4)
  | [] => (1, [i])
  | j :: js =>
      if i < j then (1, i :: j :: js)
      else if i = j then (genWeight i, js)
      else
        (-(insertGen i js).1, j :: (insertGen i js).2)

def blade (s : Finset (Fin 4)) : Cl31 :=
  ((s.sort (· ≤ ·)).map clGen).prod

lemma clGen_mul_prod (i : Fin 4) (l : List (Fin 4)) (hl : l.Pairwise (· < ·)) :
    clGen i * (l.map clGen).prod = (insertGen i l).1 • ((insertGen i l).2.map clGen).prod := by
  induction l with
  | nil => simp [insertGen]
  | cons j js ih =>
      have hjs : js.Pairwise (· < ·) := (List.pairwise_cons.mp hl).2
      by_cases hlt : i < j
      · simp [insertGen, hlt, List.map_cons, List.prod_cons]
      · by_cases heq : i = j
        · subst heq
          rw [insertGen.eq_2, ite_eq_right hlt, ite_eq_left rfl, List.map_cons, List.prod_cons,
            ← mul_assoc, clGen_sq, genWeight, Algebra.smul_def]
        · have hgt : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
          have hih := ih hjs
          simp only [insertGen, hlt, heq, ite_false, List.map_cons, List.prod_cons]
          rw [← mul_assoc, clGen_anticomm (Ne.symm (ne_of_lt hgt)), neg_mul, mul_assoc, hih,
            mul_smul_comm, ← neg_smul]

lemma insertGen_mem (i k : Fin 4) (l : List (Fin 4)) :
    k ∈ (insertGen i l).2 → k = i ∨ k ∈ l := by
  induction l with
  | nil =>
      intro hk
      simp only [insertGen, List.mem_singleton] at hk
      exact Or.inl hk
  | cons j js ih =>
      intro hk
      by_cases hlt : i < j
      · rw [insertGen.eq_2, ite_eq_left hlt, List.mem_cons, List.mem_cons] at hk
        rcases hk with rfl | rfl | hk
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons.mpr (Or.inl rfl))
        · exact Or.inr (List.mem_cons.mpr (Or.inr hk))
      · by_cases heq : i = j
        · subst heq
          rw [insertGen.eq_2, ite_eq_right hlt, ite_eq_left rfl] at hk
          exact Or.inr (List.mem_cons.mpr (Or.inr hk))
        · rw [insertGen.eq_2, ite_eq_right hlt, ite_eq_right heq, List.mem_cons] at hk
          rcases hk with rfl | hk
          · exact Or.inr (List.mem_cons.mpr (Or.inl rfl))
          · rcases ih hk with rfl | hk
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons.mpr (Or.inr hk))

lemma insertGen_pairwise (i : Fin 4) (l : List (Fin 4)) (hl : l.Pairwise (· < ·)) :
    (insertGen i l).2.Pairwise (· < ·) := by
  induction l with
  | nil => simp [insertGen]
  | cons j js ih =>
      have hhead : ∀ k ∈ js, j < k := (List.pairwise_cons.mp hl).1
      have hjs : js.Pairwise (· < ·) := (List.pairwise_cons.mp hl).2
      by_cases hlt : i < j
      · rw [insertGen.eq_2, ite_eq_left hlt]
        refine List.pairwise_cons.mpr ⟨?_, hl⟩
        intro k hk
        rw [List.mem_cons] at hk
        rcases hk with rfl | hk
        · exact hlt
        · exact lt_trans hlt (hhead k hk)
      · by_cases heq : i = j
        · subst heq
          rw [insertGen.eq_2, ite_eq_right (lt_irrefl i), ite_eq_left rfl]
          exact hjs
        · have hgt : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
          have hmem : ∀ k ∈ (insertGen i js).2, j < k := by
            intro k hk
            rcases insertGen_mem i k js hk with rfl | hk
            · exact hgt
            · exact hhead k hk
          rw [insertGen.eq_2, ite_eq_right hlt, ite_eq_right heq]
          exact List.pairwise_cons.mpr ⟨hmem, ih hjs⟩

lemma clGen_mul_blade (i : Fin 4) (s : Finset (Fin 4)) :
    clGen i * blade s =
      (insertGen i (s.sort (· ≤ ·))).1 •
        blade ((insertGen i (s.sort (· ≤ ·))).2.toFinset) := by
  have hs : (s.sort (· ≤ ·)).Pairwise (· < ·) := (s.sortedLT_sort).pairwise
  rw [blade, clGen_mul_prod i _ hs]
  have hp := insertGen_pairwise i (s.sort (· ≤ ·)) hs
  have hnodup : (insertGen i (s.sort (· ≤ ·))).2.Nodup := hp.nodup
  have hsort : (insertGen i (s.sort (· ≤ ·))).2.toFinset.sort (· ≤ ·) =
      (insertGen i (s.sort (· ≤ ·))).2 :=
    (List.toFinset_sort (r := (· ≤ ·)) hnodup).mpr (hp.imp le_of_lt)
  simp [blade, hsort]

lemma gen_mul_mem_span (i : Fin 4) {x : Cl31}
    (hx : x ∈ Submodule.span ℝ (Set.range blade)) :
    clGen i * x ∈ Submodule.span ℝ (Set.range blade) := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨s, rfl⟩ := hz
      rw [clGen_mul_blade]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  | zero => simp
  | add x y hx hy ihx ihy =>
      rw [mul_add]
      exact Submodule.add_mem _ ihx ihy
  | smul r x hx ih =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ r ih

lemma blade_span : Submodule.span ℝ (Set.range blade) = ⊤ := by
  have h : ∀ x : Cl31, x ∈ Submodule.span ℝ (Set.range blade) := by
    intro x
    induction x using CliffordAlgebra.left_induction with
    | algebraMap r =>
        have h1 : blade ∅ = 1 := by simp [blade]
        rw [Algebra.algebraMap_eq_smul_one, ← h1]
        exact Submodule.smul_mem _ r (Submodule.subset_span ⟨∅, rfl⟩)
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | ι_mul x m hx =>
        have hcoord : m = ∑ i : Fin 4, m i • genVec i := by
          simpa [genVec] using ((Pi.basisFun ℝ (Fin 4)).sum_repr m).symm
        have hm : ι Q31 m = ∑ i : Fin 4, m i • clGen i := by
          conv_lhs => rw [hcoord]
          rw [map_sum]
          simp_rw [map_smul, clGen]
        rw [hm, Finset.sum_mul]
        refine Submodule.sum_mem _ ?_
        intro i _
        rw [smul_mul_assoc]
        exact Submodule.smul_mem _ _ (gen_mul_mem_span i hx)
  rw [eq_top_iff]
  exact fun x _ => h x

lemma gen_adjoin (i : Fin 4) : biGen i ∈ Algebra.adjoin ℝ (Set.range biGen) :=
  Algebra.subset_adjoin ⟨i, rfl⟩

lemma qBasis_tmul_mem (a b : Fin 4) :
    pure (qBasis a) (qBasis b) ∈ Algebra.adjoin ℝ (Set.range biGen) := by
  have hmul : pure (qBasis a) qOne * pure qOne (qBasis b) =
      pure (qBasis a) (qBasis b) := by
    simp [pure, Algebra.TensorProduct.tmul_mul_tmul, qOne_eq_one]
  rw [← hmul]
  refine Subalgebra.mul_mem _ ?_ ?_
  · fin_cases a
    · exact Subalgebra.one_mem _
    · simp only [qBasis]
      rw [pseudoscalar_eq]
      exact Subalgebra.mul_mem _ (gen_adjoin 0)
        (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (gen_adjoin 1) (gen_adjoin 2))
          (gen_adjoin 3))
    · simp only [qBasis]
      exact gen_adjoin 0
    · simp only [qBasis]
      rw [k_tmul_one]
      exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (gen_adjoin 1) (gen_adjoin 2))
        (gen_adjoin 3)
  · fin_cases b
    · exact Subalgebra.one_mem _
    · simp only [qBasis]
      rw [← bI, bI_eq]
      exact Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (gen_adjoin 2) (gen_adjoin 3))
    · simp only [qBasis]
      rw [← bJ, bJ_eq]
      exact Subalgebra.mul_mem _ (gen_adjoin 1) (gen_adjoin 3)
    · simp only [qBasis]
      rw [← bK, bK_eq]
      exact Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (gen_adjoin 1) (gen_adjoin 2))

lemma pure_mem (p s : Quat) : pure p s ∈ Algebra.adjoin ℝ (Set.range biGen) := by
  rw [pure_sum]
  refine Subalgebra.sum_mem _ ?_
  intro i _
  refine Subalgebra.sum_mem _ ?_
  intro j _
  exact (Algebra.adjoin ℝ (Set.range biGen)).smul_mem (qBasis_tmul_mem i j) _

lemma adjoin_biGen_top : Algebra.adjoin ℝ (Set.range biGen) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hsub : Submodule.span ℝ {t : Bi | ∃ p s, pure p s = t} ≤
      (Algebra.adjoin ℝ (Set.range biGen)).toSubmodule := by
    rw [Submodule.span_le]
    intro t ht
    obtain ⟨p, s, rfl⟩ := ht
    exact pure_mem p s
  have htop : Submodule.span ℝ {t : Bi | ∃ p s, pure p s = t} = ⊤ := by
    simpa [pure] using TensorProduct.span_tmul_eq_top (R := ℝ) (M := Quat) (N := Quat)
  rw [htop] at hsub
  exact hsub Submodule.mem_top

lemma toBi_surjective : Function.Surjective toBi := by
  rw [← AlgHom.range_eq_top, toBi, range_lift]
  refine top_unique ?_
  rw [← adjoin_biGen_top]
  apply Algebra.adjoin_mono
  intro x hx
  obtain ⟨i, rfl⟩ := hx
  exact ⟨genVec i, frameMap_genVec i⟩

instance : Module.Finite ℝ Cl31 :=
  Module.Finite.of_surjective (Finsupp.linearCombination ℝ blade) (by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, blade_span])

lemma finrank_bi : Module.finrank ℝ Bi = 16 := by
  calc Module.finrank ℝ Bi
      = Module.finrank ℝ Quat * Module.finrank ℝ Quat := Module.finrank_tensorProduct
    _ = 4 * 4 := by rw [Quaternion.finrank_eq_four]
    _ = 16 := by norm_num

lemma finrank_cl_le : Module.finrank ℝ Cl31 ≤ 16 := by
  rw [← finrank_top (R := ℝ) (M := Cl31), ← blade_span]
  refine (finrank_span_le_ncard _ (Set.finite_range _)).trans ?_
  calc (Set.range blade).ncard
      ≤ (Set.univ : Set (Finset (Fin 4))).ncard := by
        rw [← Set.image_univ]
        exact Set.ncard_image_le
    _ = 16 := by simp [Set.ncard_univ, Fintype.card_finset, Fintype.card_fin]

lemma finrank_cl : Module.finrank ℝ Cl31 = 16 := by
  have hle : Module.finrank ℝ Bi ≤ Module.finrank ℝ Cl31 :=
    LinearMap.finrank_le_finrank_of_surjective (f := toBi.toLinearMap) toBi_surjective
  rw [finrank_bi] at hle
  exact le_antisymm finrank_cl_le hle

instance : Module.Finite ℝ Bi :=
  Module.Finite.of_basis
    ((QuaternionAlgebra.basisOneIJK (-1) 0 (-1)).tensorProduct
      (QuaternionAlgebra.basisOneIJK (-1) 0 (-1)))

lemma toBi_injective : Function.Injective toBi :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := toBi.toLinearMap) (finrank_cl.trans finrank_bi.symm)).mpr toBi_surjective

/-- The Clifford algebra `Cl(3,1)` is the biquaternion algebra. -/
noncomputable def equivBi : Cl31 ≃ₐ[ℝ] Bi :=
  AlgEquiv.ofBijective toBi ⟨toBi_injective, toBi_surjective⟩

end DoubleSpacetimeTheory
