import DoubleSpacetimeTheory.Algebra.Cl31
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Poincaré-moment reconstruction of a worldline

Given an on-shell momentum with `Q(p) = -m²`, the orbital contraction
`φ(x)^μ = Q(p) x^μ - (x·p) p^μ` determines `x` up to the worldline reparametrization
`x ↦ x + (τ / m) p`. The inverse fails when `Q(p) = 0`: `φ` lands in the line
spanned by `p`, so a position address cannot be read off a null momentum.
-/

namespace DoubleSpacetimeTheory
namespace PoincareMoment

/-- Minkowski product of signature `(-,+,+,+)`, matching `Q31`. -/
def minkowskiDot (x p : Fin 4 → ℝ) : ℝ :=
  -x 0 * p 0 + x 1 * p 1 + x 2 * p 2 + x 3 * p 3

lemma Q31_eq_minkowskiDot (v : Fin 4 → ℝ) : Q31 v = minkowskiDot v v := by
  simp [Q31, minkowskiDot, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four]

/-- Orbital contraction `φ(x)^μ = Q(p) x^μ - (x · p) p^μ`, i.e. `(x ∧ p)` contracted with `p`. -/
def orbitalContraction (x p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun μ => minkowskiDot p p * x μ - minkowskiDot x p * p μ

/-- On the mass shell `Q(p) = -m²` with `m ≠ 0`,
`-φ(x)/m² = x + (τ / m) p` for `τ = (x · p) / m`. -/
theorem massive_worldline_reconstruction (x p : Fin 4 → ℝ) {m : ℝ}
    (hm : m ≠ 0) (hQ : minkowskiDot p p = -(m ^ 2)) :
    orbitalContraction x p = (fun μ => -(m ^ 2) * x μ - minkowskiDot x p * p μ) ∧
    (∃ τ : ℝ,
      (fun μ => -orbitalContraction x p μ / m ^ 2) =
        fun μ => x μ + (τ / m) * p μ) := by
  refine ⟨?_, ?_⟩
  · funext μ
    simp only [orbitalContraction, hQ]
  · refine ⟨minkowskiDot x p / m, ?_⟩
    funext μ
    simp only [orbitalContraction, hQ]
    field_simp [hm]
    ring

/-- A null momentum collapses `φ` onto the line spanned by `p`, so the contraction does not
determine a transverse position. -/
theorem null_contraction_rank_one (x p : Fin 4 → ℝ) (hQ : minkowskiDot p p = 0) :
    orbitalContraction x p = fun μ => -minkowskiDot x p * p μ := by
  funext μ
  simp [orbitalContraction, hQ]

/-- Explicit massless failure: `p = (1,1,0,0)` is null and nonzero, the transverse vector
`x = (0,0,1,0)` has `φ(x) = 0`, and `x` is not a multiple of `p`. -/
theorem massless_position_degenerate :
    let p : Fin 4 → ℝ := ![1, 1, 0, 0]
    let x : Fin 4 → ℝ := ![0, 0, 1, 0]
    minkowskiDot p p = 0 ∧ orbitalContraction x p = 0 ∧ p ≠ 0 ∧
      ¬∃ α : ℝ, ∀ μ, x μ = α * p μ := by
  intro p x
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [minkowskiDot, p]
  · funext μ
    fin_cases μ <;> simp [orbitalContraction, minkowskiDot, p, x]
  · intro h
    have := congrFun h 0
    simp [p] at this
  · intro ⟨α, hα⟩
    have h0 := hα 0
    have h2 := hα 2
    simp [p, x] at h0 h2

end PoincareMoment
end DoubleSpacetimeTheory
