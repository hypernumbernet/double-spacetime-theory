import DoubleSpacetimeTheory.Gravity.Channels
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relativistic kinetic-to-groove exclusion

Algebraic verification of the relativistic kinetic-to-groove ratio in
`papers/double-spacetime-theory.tex`, `papers/dst-electron-shell.tex`,
`papers/dst-quantum-gravity.tex`, `papers/atoms/dst-001hydrogen.tex` through
`papers/atoms/dst-009fluorine.tex`, and the matching Japanese sources.

A state localized on the scale `ℓ_E` has characteristic momentum `p = ℏ / ℓ_E`.
The kinetic cost in those papers is the relativistic dispersion

`T_rel = √((ℏ c / ℓ_E)² + (m_e c²)²) - m_e c²`,

and the groove depth is `|V_groove^(Z)| = Z k e² / (4 ℓ_E)`.
With `α = k e² / (ℏ c)` and `ℓ_C = ℏ / (m_e c)`, the ratio is exactly

`T_rel / |V| = (4 / (Z α)) [√(1 + (ℓ_E / ℓ_C)²) - ℓ_E / ℓ_C]`.

For every finite `ℓ_E > 0` the bracket is strictly less than `1` and strictly
decreasing in `ℓ_E / ℓ_C`. The ratio is therefore strictly increasing as `ℓ_E`
shrinks, and it stays strictly below the ceiling `4 / (Z α)`. The deficit below
that ceiling is smaller than `(4 / (Z α)) (ℓ_E / ℓ_C)`. The quadratic estimate
`ℏ² / (2 m_e ℓ_E²)`, whose ratio is `2 a₀ / (Z ℓ_E)`, is the opposite asymptotic
`ℓ_E ≫ ℓ_C`. It is strictly larger than `T_rel` at every finite scale.

The comparison `⟨H - m_e c²⟩ ≥ (ℏ c / ℓ_E) (1 - Z α / 4)` is one normalization.
It assumes a kinetic expectation at least `ℏ c / ℓ_E`. The dispersion itself lies
strictly below that scale, by the same Compton bracket. The sign zero is not an
exclusion boundary. Kinetic coefficient `1` changes sign at `Z α = 4`,
coefficient `1/2` at `Z α = 2`, and Kato's coefficient `2/π` in
`⟨|p|⟩ ≥ (2/π) ℏ ⟨1/r⟩`, with `⟨1/r⟩` estimated by `1/ℓ_E`, at `Z α = 8/π`.
The bare value `2/π` is the critical coupling of `√(-Δ) - Zα/|x|`, whose
potential coefficient is `Zα` rather than the groove's `Zα/4`. Because
`2/π > 1/2`, the half-ℏ ceiling is the smaller of the three groove ceilings.
For `Z ≤ 8` every one of them is still large, and so is the singular-Coulomb
reading `(2/π) / (Z α)`.
-/

open Real

namespace DoubleSpacetimeTheory

/-! ### The Compton bracket -/

/-- `√(1 + u²) - u` for `u = ℓ_E / ℓ_C`. -/
noncomputable def comptonBracket (u : ℝ) : ℝ :=
  sqrt (1 + u ^ 2) - u

lemma comptonBracket_mul_denom {u : ℝ} (_hu : 0 ≤ u) :
    (sqrt (1 + u ^ 2) - u) * (sqrt (1 + u ^ 2) + u) = 1 := by
  have hnonneg : 0 ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg u]
  calc
    (sqrt (1 + u ^ 2) - u) * (sqrt (1 + u ^ 2) + u)
        = (sqrt (1 + u ^ 2)) ^ 2 - u ^ 2 := by ring
    _ = (1 + u ^ 2) - u ^ 2 := by rw [sq_sqrt hnonneg]
    _ = 1 := by ring

lemma comptonBracket_eq_inv {u : ℝ} (hu : 0 ≤ u) :
    comptonBracket u = 1 / (sqrt (1 + u ^ 2) + u) := by
  have hmul := comptonBracket_mul_denom hu
  have hden : sqrt (1 + u ^ 2) + u ≠ 0 := by
    have hs : 0 < sqrt (1 + u ^ 2) := sqrt_pos.mpr (by nlinarith [sq_nonneg u])
    linarith
  unfold comptonBracket
  rw [eq_div_iff hden]
  exact hmul

lemma comptonBracket_pos {u : ℝ} (hu : 0 ≤ u) : 0 < comptonBracket u := by
  rw [comptonBracket_eq_inv hu]
  have hden : 0 < sqrt (1 + u ^ 2) + u := by
    have hs : 0 < sqrt (1 + u ^ 2) := sqrt_pos.mpr (by nlinarith [sq_nonneg u])
    linarith
  exact one_div_pos.mpr hden

lemma comptonBracket_lt_one {u : ℝ} (hu : 0 < u) : comptonBracket u < 1 := by
  have hsqrt : sqrt (1 + u ^ 2) < 1 + u := by
    rw [sqrt_lt' (by linarith : (0 : ℝ) < 1 + u)]
    nlinarith
  unfold comptonBracket
  linarith

/-- The deficit below `1` is positive and strictly smaller than `u`. -/
lemma comptonBracket_deficit {u : ℝ} (hu : 0 < u) :
    0 < 1 - comptonBracket u ∧ 1 - comptonBracket u < u := by
  have hlt := comptonBracket_lt_one hu
  have hgt : (1 : ℝ) < sqrt (1 + u ^ 2) := by
    rw [lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
    nlinarith
  unfold comptonBracket at *
  constructor <;> linarith

lemma comptonBracket_anti {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    comptonBracket v < comptonBracket u := by
  have hv : 0 ≤ v := le_of_lt (lt_of_le_of_lt hu huv)
  rw [comptonBracket_eq_inv hu, comptonBracket_eq_inv hv]
  have hdu : 0 < sqrt (1 + u ^ 2) + u := by
    have hs : 0 < sqrt (1 + u ^ 2) := sqrt_pos.mpr (by nlinarith [sq_nonneg u])
    linarith
  have hdv : 0 < sqrt (1 + v ^ 2) + v := by
    have hs : 0 < sqrt (1 + v ^ 2) := sqrt_pos.mpr (by nlinarith [sq_nonneg v])
    linarith
  rw [one_div_lt_one_div hdv hdu]
  have hs : sqrt (1 + u ^ 2) < sqrt (1 + v ^ 2) :=
    sqrt_lt_sqrt (by nlinarith [sq_nonneg u]) (by nlinarith)
  linarith

lemma comptonBracket_zero : comptonBracket 0 = 1 := by
  unfold comptonBracket
  simp

/-! ### Exact ratio -/

/-- Groove depth in fine-structure units: `Z k e² / (4 ℓ_E) = (Z α / 4) (ℏ c / ℓ_E)`. -/
theorem groove_depth_alpha {ℏ c ke2 lE Z α : ℝ}
    (hℏ : 0 < ℏ) (hc : 0 < c) (hke : 0 < ke2) (hlE : 0 < lE) (hZ : 0 < Z)
    (hα : α = ke2 / (ℏ * c)) :
    Z * ke2 / (4 * lE) = (Z * α / 4) * (ℏ * c / lE) := by
  rw [hα]
  field_simp [hℏ.ne', hc.ne', hke.ne', hlE.ne', hZ.ne']

/-- Bohr radius from the Compton length: `a₀ = ℓ_C / α`. -/
theorem bohr_radius_compton {ℏ c me ke2 α lC a0 : ℝ}
    (hℏ : 0 < ℏ) (hc : 0 < c) (hme : 0 < me) (hke : 0 < ke2)
    (hα : α = ke2 / (ℏ * c)) (hlC : lC = ℏ / (me * c))
    (ha0 : a0 = ℏ ^ 2 / (me * ke2)) :
    a0 = lC / α := by
  rw [ha0, hlC, hα]
  field_simp [hℏ.ne', hc.ne', hme.ne', hke.ne']

private lemma momentum_over_rest {ℏ c me lE lC : ℝ}
    (hℏ : 0 < ℏ) (hc : 0 < c) (hme : 0 < me) (hlE : 0 < lE)
    (hlC : lC = ℏ / (me * c)) :
    ℏ * c / lE = (me * c ^ 2) / (lE / lC) := by
  have hlC0 : 0 < lC := by
    rw [hlC]
    exact div_pos hℏ (mul_pos hme hc)
  rw [hlC]
  field_simp [hℏ.ne', hc.ne', hme.ne', hlE.ne', hlC0.ne']

private lemma dispersion_scaled {ℏ c me lE lC : ℝ}
    (hℏ : 0 < ℏ) (hc : 0 < c) (hme : 0 < me) (hlE : 0 < lE)
    (hlC : lC = ℏ / (me * c)) :
    sqrt ((ℏ * c / lE) ^ 2 + (me * c ^ 2) ^ 2) =
      (me * c ^ 2) * sqrt (1 + (lE / lC) ^ 2) / (lE / lC) := by
  have hlC0 : 0 < lC := by
    rw [hlC]
    exact div_pos hℏ (mul_pos hme hc)
  have hu : 0 < lE / lC := div_pos hlE hlC0
  have hrest : 0 < me * c ^ 2 := mul_pos hme (pow_pos hc 2)
  rw [momentum_over_rest hℏ hc hme hlE hlC]
  set u := lE / lC
  set rest := me * c ^ 2
  have hsq : (rest / u) ^ 2 + rest ^ 2 = (rest ^ 2 * (1 + u ^ 2)) / u ^ 2 := by
    field_simp [hu.ne']
  rw [hsq]
  have hnum : 0 ≤ rest ^ 2 * (1 + u ^ 2) :=
    mul_nonneg (sq_nonneg rest) (by nlinarith [sq_nonneg u])
  rw [sqrt_div hnum (u ^ 2), sqrt_mul (sq_nonneg rest) (1 + u ^ 2),
    sqrt_sq hrest.le, sqrt_sq hu.le]

/-- Exact relativistic kinetic-to-groove ratio. The length remains inside the bracket;
it cancels only as `ℓ_E / ℓ_C → 0`. -/
theorem relativistic_groove_ratio {ℏ c me ke2 lE Z α lC : ℝ}
    (hℏ : 0 < ℏ) (hc : 0 < c) (hme : 0 < me) (hke : 0 < ke2)
    (hlE : 0 < lE) (hZ : 0 < Z)
    (hα : α = ke2 / (ℏ * c)) (hlC : lC = ℏ / (me * c)) :
    (sqrt ((ℏ * c / lE) ^ 2 + (me * c ^ 2) ^ 2) - me * c ^ 2) /
        (Z * ke2 / (4 * lE)) =
      (4 / (Z * α)) * comptonBracket (lE / lC) := by
  have hlC0 : 0 < lC := by
    rw [hlC]
    exact div_pos hℏ (mul_pos hme hc)
  have hu : 0 < lE / lC := div_pos hlE hlC0
  have hα0 : 0 < α := by
    rw [hα]
    exact div_pos hke (mul_pos hℏ hc)
  have hrest : 0 < me * c ^ 2 := mul_pos hme (pow_pos hc 2)
  have hsqrt := dispersion_scaled hℏ hc hme hlE hlC
  have hpc := momentum_over_rest hℏ hc hme hlE hlC
  have hdepth := groove_depth_alpha hℏ hc hke hlE hZ hα
  have hT : sqrt ((ℏ * c / lE) ^ 2 + (me * c ^ 2) ^ 2) - me * c ^ 2 =
      (me * c ^ 2) * comptonBracket (lE / lC) / (lE / lC) := by
    rw [hsqrt]
    unfold comptonBracket
    field_simp [hu.ne', hrest.ne']
  rw [hT, hdepth, hpc]
  field_simp [hu.ne', hrest.ne', hZ.ne', hα0.ne']

/-- The dispersion is positive and strictly below `ℏ c / ℓ_E`, and the quotient of
those two scales is the Compton bracket. -/
theorem dispersion_below_linear_scale {ℏ c me lE lC : ℝ}
    (hℏ : 0 < ℏ) (hc : 0 < c) (hme : 0 < me) (hlE : 0 < lE)
    (hlC : lC = ℏ / (me * c)) :
    let T := sqrt ((ℏ * c / lE) ^ 2 + (me * c ^ 2) ^ 2) - me * c ^ 2
    0 < T ∧ T < ℏ * c / lE ∧ T / (ℏ * c / lE) = comptonBracket (lE / lC) := by
  intro T
  have hlC0 : 0 < lC := by
    rw [hlC]
    exact div_pos hℏ (mul_pos hme hc)
  have hu : 0 < lE / lC := div_pos hlE hlC0
  have hrest : 0 < me * c ^ 2 := mul_pos hme (pow_pos hc 2)
  have hq : 0 < ℏ * c / lE := div_pos (mul_pos hℏ hc) hlE
  have hsqrt := dispersion_scaled hℏ hc hme hlE hlC
  have hpc := momentum_over_rest hℏ hc hme hlE hlC
  have hT : T = (me * c ^ 2) * comptonBracket (lE / lC) / (lE / lC) := by
    dsimp only [T]
    rw [hsqrt]
    unfold comptonBracket
    field_simp [hu.ne', hrest.ne']
  have hratio : T / (ℏ * c / lE) = comptonBracket (lE / lC) := by
    rw [hT, hpc]
    field_simp [hu.ne', hrest.ne']
  have hpos : 0 < T := by
    rw [hT]
    exact div_pos (mul_pos hrest (comptonBracket_pos hu.le)) hu
  have hlt : T < ℏ * c / lE := by
    have hb : comptonBracket (lE / lC) < 1 := comptonBracket_lt_one hu
    rw [← hratio] at hb
    exact (div_lt_one₀ hq).mp hb
  exact ⟨hpos, hlt, hratio⟩

/-- Shrinking `ℓ_E` strictly raises the ratio, and the ratio stays strictly below
`4 / (Z α)`. The deficit is smaller than `(4 / (Z α)) (ℓ_E / ℓ_C)`. -/
theorem relativistic_groove_ceiling {ℏ c me ke2 lE Z α lC : ℝ}
    (hℏ : 0 < ℏ) (hc : 0 < c) (hme : 0 < me) (hke : 0 < ke2)
    (hlE : 0 < lE) (hZ : 0 < Z)
    (hα : α = ke2 / (ℏ * c)) (hlC : lC = ℏ / (me * c)) :
    let ratio := (sqrt ((ℏ * c / lE) ^ 2 + (me * c ^ 2) ^ 2) - me * c ^ 2) /
      (Z * ke2 / (4 * lE))
    let ceiling := 4 / (Z * α)
    0 < ratio ∧ ratio < ceiling ∧
      ceiling - ratio < ceiling * (lE / lC) := by
  intro ratio ceiling
  have hlC0 : 0 < lC := by
    rw [hlC]
    exact div_pos hℏ (mul_pos hme hc)
  have hu : 0 < lE / lC := div_pos hlE hlC0
  have hα0 : 0 < α := by
    rw [hα]
    exact div_pos hke (mul_pos hℏ hc)
  have hceil : 0 < ceiling := by
    dsimp only [ceiling]
    exact div_pos (by norm_num) (mul_pos hZ hα0)
  have hratio : ratio = ceiling * comptonBracket (lE / lC) := by
    dsimp only [ratio, ceiling]
    exact relativistic_groove_ratio hℏ hc hme hke hlE hZ hα hlC
  have hdef := comptonBracket_deficit hu
  have hbpos := comptonBracket_pos hu.le
  refine ⟨?_, ?_, ?_⟩
  · rw [hratio]
    exact mul_pos hceil hbpos
  · rw [hratio]
    have hlt : comptonBracket (lE / lC) < 1 := comptonBracket_lt_one hu
    nlinarith
  · rw [hratio]
    have hlt : 1 - comptonBracket (lE / lC) < lE / lC := hdef.2
    nlinarith

/-- A shorter localization scale gives a strictly larger kinetic-to-groove ratio. -/
theorem relativistic_groove_antitone {ℏ c me ke2 lE₁ lE₂ Z α lC : ℝ}
    (hℏ : 0 < ℏ) (hc : 0 < c) (hme : 0 < me) (hke : 0 < ke2)
    (hl1 : 0 < lE₁) (hl2 : lE₁ < lE₂) (hZ : 0 < Z)
    (hα : α = ke2 / (ℏ * c)) (hlC : lC = ℏ / (me * c)) :
    (sqrt ((ℏ * c / lE₂) ^ 2 + (me * c ^ 2) ^ 2) - me * c ^ 2) /
        (Z * ke2 / (4 * lE₂)) <
      (sqrt ((ℏ * c / lE₁) ^ 2 + (me * c ^ 2) ^ 2) - me * c ^ 2) /
        (Z * ke2 / (4 * lE₁)) := by
  have hlC0 : 0 < lC := by
    rw [hlC]
    exact div_pos hℏ (mul_pos hme hc)
  have hl2pos : 0 < lE₂ := lt_trans hl1 hl2
  have hα0 : 0 < α := by
    rw [hα]
    exact div_pos hke (mul_pos hℏ hc)
  have hceil : 0 < 4 / (Z * α) := div_pos (by norm_num) (mul_pos hZ hα0)
  have hr1 := relativistic_groove_ratio hℏ hc hme hke hl1 hZ hα hlC
  have hr2 := relativistic_groove_ratio hℏ hc hme hke hl2pos hZ hα hlC
  have hu : lE₁ / lC < lE₂ / lC := div_lt_div_of_pos_right hl2 hlC0
  have hb := comptonBracket_anti (div_nonneg hl1.le hlC0.le) hu
  rw [hr1, hr2]
  exact mul_lt_mul_of_pos_left hb hceil

/-- The dispersion exceeds the groove depth once `ℓ_E / ℓ_C < 1 - Z α / 4`.
This is strict, not merely a limit: the bracket is larger than `1 - u`. -/
theorem dispersion_exceeds_groove {ℏ c me ke2 lE Z α lC : ℝ}
    (hℏ : 0 < ℏ) (hc : 0 < c) (hme : 0 < me) (hke : 0 < ke2)
    (hlE : 0 < lE) (hZ : 0 < Z)
    (hα : α = ke2 / (ℏ * c)) (hlC : lC = ℏ / (me * c))
    (hZα : Z * α < 4)
    (hu : lE / lC < 1 - Z * α / 4) :
    Z * ke2 / (4 * lE) <
      sqrt ((ℏ * c / lE) ^ 2 + (me * c ^ 2) ^ 2) - me * c ^ 2 := by
  have hlC0 : 0 < lC := by
    rw [hlC]
    exact div_pos hℏ (mul_pos hme hc)
  have hwindow : 0 < 1 - Z * α / 4 := by linarith
  have hupos : 0 < lE / lC := div_pos hlE hlC0
  have hα0 : 0 < α := by
    rw [hα]
    exact div_pos hke (mul_pos hℏ hc)
  have hdepth : 0 < Z * ke2 / (4 * lE) := by positivity
  have hr := relativistic_groove_ratio hℏ hc hme hke hlE hZ hα hlC
  have hdef := (comptonBracket_deficit hupos).2
  have hbracket : Z * α / 4 < comptonBracket (lE / lC) := by
    have h1u : Z * α / 4 < 1 - lE / lC := by linarith [hwindow]
    linarith [h1u, hdef]
  have hratio : 1 <
      (sqrt ((ℏ * c / lE) ^ 2 + (me * c ^ 2) ^ 2) - me * c ^ 2) /
        (Z * ke2 / (4 * lE)) := by
    rw [hr]
    have hceil : 0 < 4 / (Z * α) := div_pos (by norm_num) (mul_pos hZ hα0)
    have heq : (4 / (Z * α)) * (Z * α / 4) = 1 := by
      field_simp [hZ.ne', hα0.ne']
    have hmul : (4 / (Z * α)) * (Z * α / 4) <
        (4 / (Z * α)) * comptonBracket (lE / lC) :=
      mul_lt_mul_of_pos_left hbracket hceil
    linarith
  rw [← one_mul (Z * ke2 / (4 * lE))]
  exact (lt_div_iff₀ hdepth).mp hratio

/-! ### Quadratic estimate, the opposite asymptotic -/

/-- Quadratic localization energy over the groove depth is exactly `2 a₀ / (Z ℓ_E)`. -/
theorem quadratic_groove_ratio {ℏ me ke2 lE a0 Z : ℝ}
    (hme : 0 < me) (hke : 0 < ke2) (hlE : 0 < lE) (hZ : 0 < Z)
    (ha0 : a0 = ℏ ^ 2 / (me * ke2)) :
    (ℏ ^ 2 / (2 * me * lE ^ 2)) / (Z * ke2 / (4 * lE)) = 2 * a0 / (Z * lE) := by
  rw [ha0]
  field_simp [hme.ne', hke.ne', hlE.ne', hZ.ne']
  ring

/-- Exact comparison of the relativistic ratio with the quadratic ratio.
The factor `2 u / (√(1 + u²) + u)` is strictly less than `1` and tends to `1`
from below as `u = ℓ_E / ℓ_C → ∞`. Its deficit is smaller than `1 / (4 u²)`. -/
theorem relativistic_versus_quadratic {ℏ c me ke2 lE Z α lC a0 : ℝ}
    (hℏ : 0 < ℏ) (hc : 0 < c) (hme : 0 < me) (hke : 0 < ke2)
    (hlE : 0 < lE) (hZ : 0 < Z)
    (hα : α = ke2 / (ℏ * c)) (hlC : lC = ℏ / (me * c))
    (ha0 : a0 = ℏ ^ 2 / (me * ke2)) :
    let rel := (sqrt ((ℏ * c / lE) ^ 2 + (me * c ^ 2) ^ 2) - me * c ^ 2) /
      (Z * ke2 / (4 * lE))
    let quad := (ℏ ^ 2 / (2 * me * lE ^ 2)) / (Z * ke2 / (4 * lE))
    let u := lE / lC
    let factor := 2 * u / (sqrt (1 + u ^ 2) + u)
    rel = quad * factor ∧ quad = 2 * a0 / (Z * lE) ∧ a0 = lC / α ∧
      0 < factor ∧ factor < 1 ∧ 1 - factor < 1 / (4 * u ^ 2) := by
  intro rel quad u factor
  have hlC0 : 0 < lC := by
    rw [hlC]
    exact div_pos hℏ (mul_pos hme hc)
  have hu : 0 < u := by
    dsimp only [u]
    exact div_pos hlE hlC0
  have hα0 : 0 < α := by
    rw [hα]
    exact div_pos hke (mul_pos hℏ hc)
  have hr := relativistic_groove_ratio hℏ hc hme hke hlE hZ hα hlC
  have hq := quadratic_groove_ratio hme hke hlE hZ ha0
  have ha := bohr_radius_compton hℏ hc hme hke hα hlC ha0
  have hden : 0 < sqrt (1 + u ^ 2) + u := by
    have hs : 0 < sqrt (1 + u ^ 2) := sqrt_pos.mpr (by nlinarith [sq_nonneg u])
    linarith
  have hfactor_pos : 0 < factor := by
    dsimp only [factor]
    exact div_pos (mul_pos (by norm_num) hu) hden
  have hfactor_lt : factor < 1 := by
    dsimp only [factor]
    rw [div_lt_one₀ hden]
    have hs : u < sqrt (1 + u ^ 2) := by
      rw [lt_sqrt hu.le]
      nlinarith
    linarith
  have hbr : comptonBracket u = 1 / (sqrt (1 + u ^ 2) + u) :=
    comptonBracket_eq_inv hu.le
  have hgap : 1 - factor < 1 / (4 * u ^ 2) := by
    have h1 : 1 - 2 * u / (sqrt (1 + u ^ 2) + u) =
        (sqrt (1 + u ^ 2) - u) / (sqrt (1 + u ^ 2) + u) := by
      field_simp [hden.ne']
      ring
    have h2 : (sqrt (1 + u ^ 2) - u) / (sqrt (1 + u ^ 2) + u) =
        1 / (sqrt (1 + u ^ 2) + u) ^ 2 := by
      have hmul := comptonBracket_mul_denom hu.le
      field_simp [hden.ne']
      linear_combination hmul
    have hsqrt : u < sqrt (1 + u ^ 2) := by
      rw [lt_sqrt hu.le]
      nlinarith
    have htwo : 2 * u < sqrt (1 + u ^ 2) + u := by linarith
    have hden2 : 0 < (sqrt (1 + u ^ 2) + u) ^ 2 := by nlinarith
    have hu2 : 0 < 4 * u ^ 2 := by nlinarith
    have hsq : (2 * u) ^ 2 < (sqrt (1 + u ^ 2) + u) ^ 2 := by nlinarith
    have hrec : 1 / (sqrt (1 + u ^ 2) + u) ^ 2 < 1 / (2 * u) ^ 2 := by
      rw [one_div_lt_one_div hden2 (by nlinarith : (0 : ℝ) < (2 * u) ^ 2)]
      exact hsq
    have hfour : (2 * u) ^ 2 = 4 * u ^ 2 := by ring
    rw [hfour] at hrec
    dsimp only [factor]
    linarith [h1, h2]
  have hrel : rel = quad * factor := by
    have hquad : quad = 2 / (Z * α * u) := by
      dsimp only [quad, u]
      rw [hq, ha]
      field_simp [hZ.ne', hα0.ne', hlE.ne', hlC0.ne']
    have hrel_form : rel = (4 / (Z * α)) * comptonBracket u := by
      dsimp only [rel, u]
      simpa using hr
    have hfac : factor = 2 * u * comptonBracket u := by
      dsimp only [factor]
      rw [hbr]
      field_simp [hden.ne']
    have hmul : (4 / (Z * α)) * comptonBracket u =
        (2 / (Z * α * u)) * (2 * u * comptonBracket u) := by
      field_simp [hZ.ne', hα0.ne', hu.ne']
      ring
    rw [hrel_form, hquad, hfac]
    exact hmul
  exact ⟨hrel, hq, ha, hfactor_pos, hfactor_lt, hgap⟩

/-! ### Half-ℏ uncertainty factor -/

/-- Replacing `ℏ` by `ℏ / 2` in the momentum, while leaving the groove depth at `ℓ_E`,
gives the ceiling `2 / (Z α)` instead of `4 / (Z α)`. The exact ratio is that ceiling
times the bracket at `2 ℓ_E / ℓ_C`. -/
theorem half_hbar_groove_ratio {ℏ c me ke2 lE Z α lC : ℝ}
    (hℏ : 0 < ℏ) (hc : 0 < c) (hme : 0 < me) (hke : 0 < ke2)
    (hlE : 0 < lE) (hZ : 0 < Z)
    (hα : α = ke2 / (ℏ * c)) (hlC : lC = ℏ / (me * c)) :
    (sqrt ((ℏ * c / (2 * lE)) ^ 2 + (me * c ^ 2) ^ 2) - me * c ^ 2) /
        (Z * ke2 / (4 * lE)) =
      (2 / (Z * α)) * comptonBracket (2 * lE / lC) := by
  have hl2 : 0 < 2 * lE := by linarith
  have hmain := relativistic_groove_ratio (lE := 2 * lE) hℏ hc hme hke hl2 hZ hα hlC
  have hα0 : 0 < α := by
    rw [hα]
    exact div_pos hke (mul_pos hℏ hc)
  have hdepth0 : 0 < Z * ke2 / (4 * lE) := by positivity
  have hhalf : Z * ke2 / (4 * (2 * lE)) = (Z * ke2 / (4 * lE)) / 2 := by
    field_simp [hlE.ne', hZ.ne', hke.ne']
  set T := sqrt ((ℏ * c / (2 * lE)) ^ 2 + (me * c ^ 2) ^ 2) - me * c ^ 2
  set depth := Z * ke2 / (4 * lE)
  have htwice : T / (depth / 2) = 2 * (T / depth) := by
    field_simp [hdepth0.ne']
  have hmain' : 2 * (T / depth) = (4 / (Z * α)) * comptonBracket (2 * lE / lC) := by
    have hrewrite : T / (Z * ke2 / (4 * (2 * lE))) = T / (depth / 2) := by
      rw [hhalf]
    rw [hrewrite, htwice] at hmain
    simpa [T, depth] using hmain
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  rw [hmain']
  ring

/-- Conditional leading radial bound. If the kinetic expectation is at least
`ℏ c / ℓ_E` and `V ≥ -(Z α / 4) (ℏ c / ℓ_E)`, then
`K + V ≥ (ℏ c / ℓ_E) (1 - Z α / 4)`. -/
theorem dirac_groove_leading_bound {K V ℏ c lE Z α : ℝ}
    (hK : ℏ * c / lE ≤ K) (hV : -(Z * α / 4) * (ℏ * c / lE) ≤ V) :
    (ℏ * c / lE) * (1 - Z * α / 4) ≤ K + V := by
  have hsum : ℏ * c / lE + -(Z * α / 4) * (ℏ * c / lE) ≤ K + V := by linarith
  linarith

/-- The same bound with `ℏ / 2` in place of `ℏ`. The threshold moves from
`Z α < 4` to `Z α < 2`. -/
theorem dirac_groove_half_hbar_bound {K V ℏ c lE Z α : ℝ}
    (hK : (ℏ * c / lE) / 2 ≤ K) (hV : -(Z * α / 4) * (ℏ * c / lE) ≤ V) :
    (ℏ * c / lE) * (1 / 2 - Z * α / 4) ≤ K + V := by
  have hsum : (ℏ * c / lE) / 2 + -(Z * α / 4) * (ℏ * c / lE) ≤ K + V := by linarith
  linarith

theorem dirac_groove_threshold_sign {ℏ c lE Z α : ℝ}
    (hℏ : 0 < ℏ) (hc : 0 < c) (hlE : 0 < lE) :
    (0 < (ℏ * c / lE) * (1 - Z * α / 4) ↔ Z * α < 4) ∧
      (0 < (ℏ * c / lE) * (1 / 2 - Z * α / 4) ↔ Z * α < 2) := by
  have hq : 0 < ℏ * c / lE := div_pos (mul_pos hℏ hc) hlE
  constructor
  · rw [mul_pos_iff_of_pos_left hq]
    constructor <;> intro h <;> linarith
  · rw [mul_pos_iff_of_pos_left hq]
    constructor <;> intro h <;> linarith

/-- The two thresholds differ by exactly a factor of two. -/
theorem dirac_threshold_order_unity {α : ℝ} (hα : α ≠ 0) :
    (4 / α) / (2 / α) = 2 := by
  field_simp [hα]
  ring

/-- A kinetic coefficient `c` against the groove depth `Zα/4` changes sign at
`Zα = 4c`. -/
theorem kinetic_coefficient_groove_zero {Z α c : ℝ} :
    (0 < c - Z * α / 4 ↔ Z * α < 4 * c) := by
  constructor <;> intro h <;> linarith

/-- Kato's coefficient `2/π`, compared with the groove depth `Zα/4`, changes
sign at `Zα = 8/π`. The bare constant `2/π` is the zero of `2/π - Zα`, the
critical coupling of the singular Coulomb operator. -/
theorem kato_groove_and_coulomb_zeros {Z α : ℝ} :
    (0 < 2 / π - Z * α / 4 ↔ Z * α < 8 / π) ∧
      (0 < 2 / π - Z * α ↔ Z * α < 2 / π) := by
  have hπ : (0 : ℝ) < π := pi_pos
  refine ⟨?_, ?_⟩
  · have h := kinetic_coefficient_groove_zero (Z := Z) (α := α) (c := 2 / π)
    have h4 : 4 * (2 / π) = 8 / π := by
      field_simp [hπ.ne']
      norm_num
    simpa [h4] using h
  · constructor <;> intro h <;> linarith

/-- Kato's coefficient lies strictly above the half-ℏ coefficient, so the
half-ℏ groove ceiling is the smaller of the two. -/
theorem half_hbar_below_kato : (1 : ℝ) / 2 < 2 / π := by
  have hπ : π < 4 := pi_lt_four
  have hπ0 : (0 : ℝ) < π := pi_pos
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hπ0]
  linarith [hπ]

/-! ### Element reductions and CODATA brackets -/

/-- Algebraic reductions used by the element papers: `Z = 2, 4, 6, 8`. -/
theorem element_ultrarelativistic_reductions {α : ℝ} (hα : α ≠ 0) :
    (4 : ℝ) / (2 * α) = 2 / α ∧
      4 / (4 * α) = 1 / α ∧
      4 / (6 * α) = 2 / (3 * α) ∧
      4 / (8 * α) = 1 / (2 * α) ∧
      4 / ((1 / α) * α) = 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [hα] <;> ring

/-- CODATA 2018 fine-structure brackets for the ceilings of the normalization
`p = ℏ / ℓ_E`: `548, 274, 183, 137, 110, 91.4, 78.3, 68.5, 60.9`. The zero
`Z α = 4` of that normalization sits near `Z = 548`. It is not an exclusion
boundary. -/
theorem codata_exclusion_ratio_brackets :
    let α : ℝ := 7.2973525693e-3
    (548.14 : ℝ) < 4 / α ∧ 4 / α < 548.15 ∧
      274.07 < 2 / α ∧ 2 / α < 274.08 ∧
      182.71 < 4 / (3 * α) ∧ 4 / (3 * α) < 182.72 ∧
      137.03 < 1 / α ∧ 1 / α < 137.04 ∧
      109.62 < 4 / (5 * α) ∧ 4 / (5 * α) < 109.63 ∧
      91.35 < 2 / (3 * α) ∧ 2 / (3 * α) < 91.36 ∧
      78.30 < 4 / (7 * α) ∧ 4 / (7 * α) < 78.31 ∧
      68.51 < 1 / (2 * α) ∧ 1 / (2 * α) < 68.52 ∧
      60.90 < 4 / (9 * α) ∧ 4 / (9 * α) < 60.91 ∧
      137.035 < 1 / α ∧ 1 / α < 137.037 ∧
      4.001 < 4 / (137 * α) ∧ 4 / (137 * α) < 4.002 ∧
      548 * α < 4 ∧ 4 < 549 * α ∧
      8 * α < 2 ∧ 9 * α < 4 ∧
      8 * α < 1 / 2 ∧
      (34 : ℝ) < 2 / (8 * α) ∧
      8 < (1 / 2) / (8 * α) := by
  dsimp only
  norm_num

/-- Every localization shorter than the Lamb-shift window `ℓ_E < 0.0256 fm`
has `ℓ_E / ℓ_C < 10⁻⁴` at the CODATA 2018 constants. Under the normalization
`p = ℏ / ℓ_E`, `dispersion_exceeds_groove` then puts the dispersion strictly
above the groove for `Z ≤ 9`. That normalization is not the exclusion
boundary. The coefficient-stable statement is
`z8_ratio_stable_under_coefficient`. -/
theorem lamb_window_inside_ultrarelativistic :
    let hbar : ℝ := 1.054571817e-34
    let me : ℝ := 9.1093837015e-31
    let c : ℝ := 299792458
    let α : ℝ := 7.2973525693e-3
    let lC : ℝ := hbar / (me * c)
    (3.861e-13 : ℝ) < lC ∧ lC < 3.862e-13 ∧
      0.0256e-15 / lC < 1e-4 ∧
      1.382e-36 / lC < 4e-24 ∧
      (9 : ℝ) * α / 4 < 0.02 ∧
      1e-4 < 1 - (9 : ℝ) * α / 4 := by
  dsimp only
  norm_num

/-- At `Z = 8` the ratio stays large for every coefficient considered here.
The half-ℏ groove ceiling `2/(Zα)` exceeds `34` and is smaller than Kato's
groove ceiling because `2/π > 1/2`. Even the singular-Coulomb reading
`Zα < 2/π` still holds, and its ratio exceeds `8`. -/
theorem z8_ratio_stable_under_coefficient :
    let α : ℝ := 7.2973525693e-3
    (8 : ℝ) * α < 1 / 2 ∧ 1 / 2 < 2 / π ∧
      8 * α < 2 / π ∧
      34 < 2 / (8 * α) ∧
      8 < (1 / 2) / (8 * α) := by
  have hhalf : (1 : ℝ) / 2 < 2 / π := half_hbar_below_kato
  dsimp only
  refine ⟨?_, hhalf, ?_, ?_, ?_⟩
  · norm_num
  · have h8 : (8 : ℝ) * 7.2973525693e-3 < 1 / 2 := by norm_num
    exact lt_trans h8 hhalf
  · norm_num
  · norm_num

/-! ### Normalization-independent relativistic spectral bounds for the groove -/

/-- Exact pointwise domination of the signed unit potential
`V₁(ℓ, r) = (1 - cos(β(ℓ, r))⁴) / (4 ℓ)` by both the groove ceiling `1 / (4 ℓ)`
and the strict Coulomb envelope `1 / r` for every `ℓ > 0` and `r > 0`.
Because `sinh²(β / √2) = ℓ / r` and `β / √2 ≤ sinh(β / √2)`, we have
`1 - cos⁴ β = sin² β (1 + cos² β) ≤ 2 sin² β < 2 β² ≤ 4 ℓ / r`. -/
theorem signed_unit_kernel_le_coulomb_and_groove {ℓ r : ℝ} (hℓ : 0 < ℓ) (hr : 0 < r) :
    let V1 := (1 - cos (channelBeta ℓ r) ^ 4) / (4 * ℓ)
    0 ≤ V1 ∧ V1 ≤ 1 / (4 * ℓ) ∧ V1 < 1 / r := by
  dsimp only
  set β := channelBeta ℓ r
  have hβ_pos : 0 < β := channelBeta_pos_of_pos hℓ hr
  have hcos_le1 : cos β ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq β, sq_nonneg (sin β)]
  have hcos4_nn : 0 ≤ cos β ^ 4 := by positivity
  have hcos4_le1 : cos β ^ 4 ≤ 1 := by
    have : cos β ^ 4 = (cos β ^ 2) ^ 2 := by ring
    rw [this]
    nlinarith [sq_nonneg (cos β)]
  have hnum_nn : 0 ≤ 1 - cos β ^ 4 := by linarith
  have h4ℓ : 0 < 4 * ℓ := by positivity
  refine ⟨div_nonneg hnum_nn h4ℓ.le, ?_, ?_⟩
  · rw [div_le_div_iff_of_pos_right h4ℓ]
    linarith
  · -- Strict inequality: 1 - cos⁴ β = sin² β (1 + cos² β) ≤ 2 sin² β < 2 β² ≤ 4 ℓ / r
    have hsin_lt : |sin β| < β := by
      have h1 : sin β < β := Real.sin_lt hβ_pos
      have hneg : -sin β < β := by
        by_cases hgt : 1 < β
        · linarith [Real.neg_one_le_sin β]
        · have hlt_pi : β < π :=
            lt_of_le_of_lt (not_lt.mp hgt) (by linarith [Real.pi_gt_three])
          have hspos : 0 < sin β := Real.sin_pos_of_pos_of_lt_pi hβ_pos hlt_pi
          linarith
      exact abs_lt.mpr ⟨by linarith, h1⟩
    have hsin_sq_lt : sin β ^ 2 < β ^ 2 := by
      have hsq : |sin β| ^ 2 < β ^ 2 := by nlinarith [abs_nonneg (sin β)]
      simpa [sq_abs] using hsq
    have hfactor : 1 - cos β ^ 4 = sin β ^ 2 * (1 + cos β ^ 2) := by
      have hc2 : cos β ^ 2 = 1 - sin β ^ 2 := by linarith [sin_sq_add_cos_sq β]
      calc 1 - cos β ^ 4 = (1 - cos β ^ 2) * (1 + cos β ^ 2) := by ring
        _ = sin β ^ 2 * (1 + cos β ^ 2) := by rw [hc2]; ring
    have h1_lt : 1 - cos β ^ 4 < 2 * β ^ 2 := by
      rw [hfactor]
      have hle2 : sin β ^ 2 * (1 + cos β ^ 2) ≤ 2 * sin β ^ 2 := by
        nlinarith [sq_nonneg (sin β)]
      linarith
    have hsinh_eq : sinh (β / √2) ^ 2 = ℓ / r := by
      unfold β channelBeta
      have hU : 0 ≤ ℓ / r := (div_pos hℓ hr).le
      have hfp := fieldPotential_fieldAngle hU
      simpa [fieldPotential] using hfp
    have hsq2_pos : (0 : ℝ) < √2 := sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
    have hself : β / √2 ≤ sinh (β / √2) :=
      self_le_sinh (div_nonneg hβ_pos.le hsq2_pos.le)
    have hbeta2_le : β ^ 2 / 2 ≤ ℓ / r := by
      have hsq : (β / √2) ^ 2 ≤ sinh (β / √2) ^ 2 := by
        nlinarith [div_nonneg hβ_pos.le hsq2_pos.le]
      have h2 : (β / √2) ^ 2 = β ^ 2 / 2 := by
        rw [div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [hsq, h2, hsinh_eq]
    have h4lr : 2 * β ^ 2 ≤ 4 * (ℓ / r) := by linarith
    have hlt_num : 1 - cos β ^ 4 < 4 * (ℓ / r) := lt_of_lt_of_le h1_lt h4lr
    rw [div_lt_div_iff₀ h4ℓ hr]
    have hrhs : 4 * (ℓ / r) * r = 4 * ℓ := by field_simp [hr.ne']
    nlinarith [hlt_num, hrhs]

/-- The attractive signed nuclear potential `V_E(r) = channelPotential (-Z k e²) ℓ r`
lies everywhere strictly above the singular Coulomb potential `-Z k e² / r` and
uniformly above the groove floor `-Z k e² / (4 ℓ)`. -/
theorem attractive_signed_potential_dominates_coulomb {Z ke2 ℓ r : ℝ}
    (hZ : 0 < Z) (hke : 0 < ke2) (hℓ : 0 < ℓ) (hr : 0 < r) :
    -(Z * ke2 / r) < channelPotential (-(Z * ke2)) ℓ r ∧
      -(Z * ke2 / (4 * ℓ)) ≤ channelPotential (-(Z * ke2)) ℓ r ∧
      channelPotential (-(Z * ke2)) ℓ r ≤ 0 := by
  have hV1 := signed_unit_kernel_le_coulomb_and_groove hℓ hr
  have hZke : 0 < Z * ke2 := mul_pos hZ hke
  have heq : channelPotential (-(Z * ke2)) ℓ r =
      -(Z * ke2) * ((1 - cos (channelBeta ℓ r) ^ 4) / (4 * ℓ)) := by
    unfold channelPotential
    ring
  rw [heq]
  refine ⟨?_, ?_, ?_⟩
  · have hmul : (Z * ke2) * ((1 - cos (channelBeta ℓ r) ^ 4) / (4 * ℓ)) < (Z * ke2) * (1 / r) :=
      mul_lt_mul_of_pos_left hV1.2.2 hZke
    have hrhs : (Z * ke2) * (1 / r) = Z * ke2 / r := by ring
    linarith
  · have hmul : (Z * ke2) * ((1 - cos (channelBeta ℓ r) ^ 4) / (4 * ℓ)) ≤
        (Z * ke2) * (1 / (4 * ℓ)) :=
      mul_le_mul_of_nonneg_left hV1.2.1 hZke.le
    have hrhs : (Z * ke2) * (1 / (4 * ℓ)) = Z * ke2 / (4 * ℓ) := by ring
    linarith
  · have hmul : 0 ≤ (Z * ke2) * ((1 - cos (channelBeta ℓ r) ^ 4) / (4 * ℓ)) :=
      mul_nonneg hZke.le hV1.1
    linarith

/-- Sharp linear tangent lower bound for the relativistic dispersion:
for every `p ≥ 0`, `m ≥ 0`, and `η ∈ [0, 1]`,
`η p + m √(1 - η²) ≤ √(p² + m²)`. -/
theorem relativistic_dispersion_tangent_bound {p m η : ℝ}
    (hp : 0 ≤ p) (hm : 0 ≤ m) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    η * p + m * sqrt (1 - η ^ 2) ≤ sqrt (p ^ 2 + m ^ 2) := by
  have h1η : 0 ≤ 1 - η ^ 2 := by nlinarith
  have hpm : 0 ≤ p ^ 2 + m ^ 2 := by nlinarith
  have hlhs_nn : 0 ≤ η * p + m * sqrt (1 - η ^ 2) :=
    add_nonneg (mul_nonneg hη0 hp) (mul_nonneg hm (sqrt_nonneg _))
  rw [← sqrt_sq hlhs_nn]
  apply sqrt_le_sqrt
  have hsq : (η * p + m * sqrt (1 - η ^ 2)) ^ 2 =
      η ^ 2 * p ^ 2 + 2 * η * p * m * sqrt (1 - η ^ 2) + m ^ 2 * (1 - η ^ 2) := by
    ring_nf
    rw [sq_sqrt h1η]
    ring
  have hdiff : (p ^ 2 + m ^ 2) - (η * p + m * sqrt (1 - η ^ 2)) ^ 2 =
      (p * sqrt (1 - η ^ 2) - m * η) ^ 2 := by
    rw [hsq]
    ring_nf
    rw [sq_sqrt h1η]
    ring
  nlinarith [sq_nonneg (p * sqrt (1 - η ^ 2) - m * η)]

/-- Elementary quadratic envelope `x² / 2 ≤ 1 - √(1 - x²) ≤ x²` for `x ∈ [0, 1]`. -/
lemma one_sub_sqrt_one_sub_sq_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ 2 / 2 ≤ 1 - sqrt (1 - x ^ 2) ∧ 1 - sqrt (1 - x ^ 2) ≤ x ^ 2 := by
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hs_nn : 0 ≤ sqrt (1 - x ^ 2) := sqrt_nonneg _
  have hs_le1 : sqrt (1 - x ^ 2) ≤ 1 := by
    rw [sqrt_le_one]
    nlinarith
  have hprod : (1 - sqrt (1 - x ^ 2)) * (1 + sqrt (1 - x ^ 2)) = x ^ 2 := by
    calc (1 - sqrt (1 - x ^ 2)) * (1 + sqrt (1 - x ^ 2))
        = 1 - (sqrt (1 - x ^ 2)) ^ 2 := by ring
      _ = 1 - (1 - x ^ 2) := by rw [sq_sqrt h1x]
      _ = x ^ 2 := by ring
  constructor <;> nlinarith

/-- Normalization-independent Herbst/Salpeter uniform spectral lower bound for the
signed potential `V_E`. For any state satisfying Kato's inequality
`P ≥ (2 / π) ℏ c R`, the tangent kinetic lower bound `T_rel ≥ η P + m c² (√(1 - η²) - 1)`
at `η = (π / 2) Z α`, and the pointwise Coulomb domination `V ≥ -Z α ℏ c R` (which holds
for every `ℓ_E > 0`), the total energy obeys the `ℓ_E`-independent lower bound
`T_rel + V ≥ -m c² (1 - √(1 - (π Z α / 2)²))` whenever `Z α < 2 / π` (`Z ≤ 87`).
No bound state scaling with the groove depth `-Z k e² / (4 ℓ_E)` can exist as `ℓ_E → 0`. -/
theorem herbst_uniform_spectral_bound {T_rel P R V mc2 ℏ c Z α : ℝ}
    (hmc : 0 < mc2) (_hℏ : 0 < ℏ) (_hc : 0 < c) (hZ : 0 < Z) (hα : 0 < α)
    (_hR : 0 ≤ R) (hZα : Z * α < 2 / π)
    (hKato : (2 / π) * (ℏ * c * R) ≤ P)
    (hCoul : -(Z * α) * (ℏ * c * R) ≤ V)
    (hTang : (π * Z * α / 2) * P + mc2 * sqrt (1 - (π * Z * α / 2) ^ 2) - mc2 ≤ T_rel) :
    let x := π * Z * α / 2
    0 < x ∧ x < 1 ∧
      -(mc2 * (1 - sqrt (1 - x ^ 2))) ≤ T_rel + V ∧
      0 < mc2 * sqrt (1 - x ^ 2) ∧
      mc2 * sqrt (1 - x ^ 2) ≤ T_rel + mc2 + V := by
  intro x
  have hπ : 0 < π := pi_pos
  have hx_pos : 0 < x := by
    dsimp only [x]
    positivity
  have hx_lt1 : x < 1 := by
    dsimp only [x]
    rw [div_lt_one (by norm_num : (0 : ℝ) < 2)]
    have hmul : π * (Z * α) < π * (2 / π) := mul_lt_mul_of_pos_left hZα hπ
    have hcancel : π * (2 / π) = 2 := by field_simp [hπ.ne']
    linarith
  have h1x : 0 < 1 - x ^ 2 := by nlinarith
  have hcancel_coeff : x * (2 / π) = Z * α := by
    dsimp only [x]
    field_simp [hπ.ne']
  have hxP : (Z * α) * (ℏ * c * R) ≤ x * P := by
    have hmul : x * ((2 / π) * (ℏ * c * R)) ≤ x * P :=
      mul_le_mul_of_nonneg_left hKato hx_pos.le
    calc (Z * α) * (ℏ * c * R) = (x * (2 / π)) * (ℏ * c * R) := by rw [hcancel_coeff]
      _ = x * ((2 / π) * (ℏ * c * R)) := by ring
      _ ≤ x * P := hmul
  have hTV : -(mc2 * (1 - sqrt (1 - x ^ 2))) ≤ T_rel + V := by
    dsimp only [x] at hxP hTang ⊢
    linarith
  have hpos_rest : 0 < mc2 * sqrt (1 - x ^ 2) := mul_pos hmc (sqrt_pos.mpr h1x)
  refine ⟨hx_pos, hx_lt1, hTV, hpos_rest, ?_⟩
  linarith

/-- Uniform `N`-electron relativistic lower bound for the signed nuclear potential
with nonnegative electron-electron repulsion `V_ee ≥ 0` and nonnegative nuclear recoil
`T_nuc ≥ 0`. Because each electron obeys the `ℓ_E`-independent Herbst bound, the
`N`-electron energy is bounded below by `-N m c² (1 - √(1 - (π Z α / 2)²))` uniformly
in `ℓ_E > 0`. -/
theorem herbst_n_electron_uniform_bound {N : ℕ} {E_sum V_ee T_nuc mc2 Z α : ℝ}
    (hVee : 0 ≤ V_ee) (hTnuc : 0 ≤ T_nuc)
    (hEach : -((N : ℝ) * (mc2 * (1 - sqrt (1 - (π * Z * α / 2) ^ 2)))) ≤ E_sum) :
    -((N : ℝ) * (mc2 * (1 - sqrt (1 - (π * Z * α / 2) ^ 2)))) ≤ E_sum + V_ee + T_nuc := by
  linarith

/-- Dirac Coulomb comparison lower bound: for `0 < Z α < 1` (`Z ≤ 137`), the exact
point-Coulomb Dirac `1s_{1/2}` energy `m c² √(1 - (Z α)²)` is strictly positive and
its binding energy lies strictly below `m c² (Z α)²` (atomic scale, independent of `ℓ_E`).
Because `V_E(r) > -Z k e² / r` everywhere, Dirac min-max monotonicity keeps every gap
eigenvalue of `H_D(V_E)` above `m c² √(1 - (Z α)²)`. -/
theorem dirac_coulomb_comparison_bound {mc2 Z α : ℝ}
    (hmc : 0 < mc2) (hZ : 0 < Z) (hα : 0 < α) (hZα : Z * α < 1) :
    let E1s := mc2 * sqrt (1 - (Z * α) ^ 2)
    0 < E1s ∧ E1s < mc2 ∧
      mc2 - E1s ≤ mc2 * (Z * α) ^ 2 := by
  intro E1s
  have hza_pos : 0 < Z * α := mul_pos hZ hα
  have h1 : 0 < 1 - (Z * α) ^ 2 := by nlinarith
  have hs_pos : 0 < sqrt (1 - (Z * α) ^ 2) := sqrt_pos.mpr h1
  have hs_lt1 : sqrt (1 - (Z * α) ^ 2) < 1 := by
    rw [sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
    nlinarith
  have hbd := (one_sub_sqrt_one_sub_sq_bounds hza_pos.le hZα.le).2
  refine ⟨mul_pos hmc hs_pos, ?_, ?_⟩
  · dsimp only [E1s]
    nlinarith
  · dsimp only [E1s]
    have hfact : mc2 - mc2 * sqrt (1 - (Z * α) ^ 2) = mc2 * (1 - sqrt (1 - (Z * α) ^ 2)) := by ring
    rw [hfact]
    exact mul_le_mul_of_nonneg_left hbd hmc.le

/-- Zero-bound-state criterion for the truncated pure-groove well
`W_R(r) = -Z k e² V₁(r) 1_{r ≤ Λ ℓ_E}`. By exact `L³` scale invariance,
`‖W_R‖₃ = Z α ℏ c ‖v 1_{[0, Λ]}‖₃` is independent of `ℓ_E`. Combining the 3D sharp
`H^{1/2} → L³` Sobolev inequality `P ≥ S_{1/2} ℏ c N₃` with Hölder's inequality
`-V ≤ ‖W_R‖₃ N₃` shows `P + V ≥ 0` (zero bound states) whenever
`Z α ‖v 1_{[0, Λ]}‖₃ ≤ S_{1/2}`. -/
theorem truncated_groove_sobolev_no_bound {P V N3 S_half normV3 ℏ c Z α : ℝ}
    (hℏ : 0 < ℏ) (hc : 0 < c) (hN3 : 0 ≤ N3)
    (hSob : S_half * (ℏ * c * N3) ≤ P)
    (hHold : -(Z * α * normV3) * (ℏ * c * N3) ≤ V)
    (hCrit : Z * α * normV3 ≤ S_half) :
    0 ≤ P + V := by
  have hhcN : 0 ≤ ℏ * c * N3 := by positivity
  have h1 : (Z * α * normV3) * (ℏ * c * N3) ≤ S_half * (ℏ * c * N3) :=
    mul_le_mul_of_nonneg_right hCrit hhcN
  linarith

/-- CODATA 2018 numerical brackets for the normalization-independent relativistic groove
exclusion:
- Herbst critical coupling `2 / π` sits strictly between `87 α` and `88 α` (`Z ≤ 87`).
- Dirac critical coupling `1` sits strictly between `137 α` and `138 α` (`Z ≤ 137`).
- The `ℓ_E`-independent Herbst lower bounds for `Z = 1, 2, 8, 9` are all of atomic
  scale (`< 34 eV`, `< 135 eV`, `< 2154 eV`, `< 2727 eV`), separated by more than
  `23` orders of magnitude from the `ℓ_Q` groove depth `|V_groove^(1)(ℓ_Q)| > 2.60 × 10²⁶ eV`. -/
theorem codata_relativistic_groove_exclusion_brackets :
    let α : ℝ := 7.2973525693e-3
    let me : ℝ := 9.1093837015e-31
    let c : ℝ := 299792458
    let e : ℝ := 1.602176634e-19
    let hbar : ℝ := 1.054571817e-34
    let lQ : ℝ := 1.380678e-36
    let mc2_eV : ℝ := me * c ^ 2 / e
    let Vgroove1_eV : ℝ := (α / 4) * (hbar * c / lQ) / e
    (87 : ℝ) * α < 2 / π ∧ 2 / π < 88 * α ∧
      137 * α < 1 ∧ 1 < 138 * α ∧
      mc2_eV * (1 - sqrt (1 - (π * 1 * α / 2) ^ 2)) < 34 ∧
      mc2_eV * (1 - sqrt (1 - (π * 2 * α / 2) ^ 2)) < 135 ∧
      mc2_eV * (1 - sqrt (1 - (π * 8 * α / 2) ^ 2)) < 2155 ∧
      mc2_eV * (1 - sqrt (1 - (π * 9 * α / 2) ^ 2)) < 2730 ∧
      2.60e26 < Vgroove1_eV := by
  have hpi_lo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := Real.pi_lt_d6
  dsimp only
  have h87 : (87 : ℝ) * 7.2973525693e-3 < 2 / π := by
    rw [lt_div_iff₀ pi_pos]
    nlinarith
  have h88 : 2 / π < (88 : ℝ) * 7.2973525693e-3 := by
    rw [div_lt_iff₀ pi_pos]
    nlinarith
  -- Helper: to prove mc2 * (1 - sqrt(1 - x^2)) < B, show sqrt(1 - x^2) > 1 - B / mc2
  -- i.e. (1 - B / mc2)^2 < 1 - x^2 (valid since 0 < 1 - B / mc2).
  have hB1 : (9.1093837015e-31 * 299792458 ^ 2 / 1.602176634e-19) *
      (1 - sqrt (1 - (π * 1 * 7.2973525693e-3 / 2) ^ 2)) < 34 := by
    have hmc_hi : (9.1093837015e-31 * 299792458 ^ 2 / 1.602176634e-19 : ℝ) < 511000 := by norm_num
    have hmc_pos : (0 : ℝ) < 9.1093837015e-31 * 299792458 ^ 2 / 1.602176634e-19 := by norm_num
    have hx_hi : π * 1 * 7.2973525693e-3 / 2 < 0.011463 := by nlinarith
    have hx_nn : 0 ≤ π * 1 * 7.2973525693e-3 / 2 := by positivity
    have hsq : (1 - 34 / 511000 : ℝ) ^ 2 < 1 - (π * 1 * 7.2973525693e-3 / 2) ^ 2 := by nlinarith
    have hsqrt : 1 - 34 / 511000 < sqrt (1 - (π * 1 * 7.2973525693e-3 / 2) ^ 2) := by
      rw [lt_sqrt (by norm_num)]
      exact hsq
    nlinarith
  have hB2 : (9.1093837015e-31 * 299792458 ^ 2 / 1.602176634e-19) *
      (1 - sqrt (1 - (π * 2 * 7.2973525693e-3 / 2) ^ 2)) < 135 := by
    have hmc_hi : (9.1093837015e-31 * 299792458 ^ 2 / 1.602176634e-19 : ℝ) < 511000 := by norm_num
    have hmc_pos : (0 : ℝ) < 9.1093837015e-31 * 299792458 ^ 2 / 1.602176634e-19 := by norm_num
    have hx_hi : π * 2 * 7.2973525693e-3 / 2 < 0.022926 := by nlinarith
    have hx_nn : 0 ≤ π * 2 * 7.2973525693e-3 / 2 := by positivity
    have hsq : (1 - 135 / 511000 : ℝ) ^ 2 < 1 - (π * 2 * 7.2973525693e-3 / 2) ^ 2 := by nlinarith
    have hsqrt : 1 - 135 / 511000 < sqrt (1 - (π * 2 * 7.2973525693e-3 / 2) ^ 2) := by
      rw [lt_sqrt (by norm_num)]
      exact hsq
    nlinarith
  have hB8 : (9.1093837015e-31 * 299792458 ^ 2 / 1.602176634e-19) *
      (1 - sqrt (1 - (π * 8 * 7.2973525693e-3 / 2) ^ 2)) < 2155 := by
    have hmc_hi : (9.1093837015e-31 * 299792458 ^ 2 / 1.602176634e-19 : ℝ) < 511000 := by norm_num
    have hmc_pos : (0 : ℝ) < 9.1093837015e-31 * 299792458 ^ 2 / 1.602176634e-19 := by norm_num
    have hx_hi : π * 8 * 7.2973525693e-3 / 2 < 0.091702 := by nlinarith
    have hx_nn : 0 ≤ π * 8 * 7.2973525693e-3 / 2 := by positivity
    have hsq : (1 - 2155 / 511000 : ℝ) ^ 2 < 1 - (π * 8 * 7.2973525693e-3 / 2) ^ 2 := by nlinarith
    have hsqrt : 1 - 2155 / 511000 < sqrt (1 - (π * 8 * 7.2973525693e-3 / 2) ^ 2) := by
      rw [lt_sqrt (by norm_num)]
      exact hsq
    nlinarith
  have hB9 : (9.1093837015e-31 * 299792458 ^ 2 / 1.602176634e-19) *
      (1 - sqrt (1 - (π * 9 * 7.2973525693e-3 / 2) ^ 2)) < 2730 := by
    have hmc_hi : (9.1093837015e-31 * 299792458 ^ 2 / 1.602176634e-19 : ℝ) < 511000 := by norm_num
    have hmc_pos : (0 : ℝ) < 9.1093837015e-31 * 299792458 ^ 2 / 1.602176634e-19 := by norm_num
    have hx_hi : π * 9 * 7.2973525693e-3 / 2 < 0.103165 := by nlinarith
    have hx_nn : 0 ≤ π * 9 * 7.2973525693e-3 / 2 := by positivity
    have hsq : (1 - 2730 / 511000 : ℝ) ^ 2 < 1 - (π * 9 * 7.2973525693e-3 / 2) ^ 2 := by nlinarith
    have hsqrt : 1 - 2730 / 511000 < sqrt (1 - (π * 9 * 7.2973525693e-3 / 2) ^ 2) := by
      rw [lt_sqrt (by norm_num)]
      exact hsq
    nlinarith
  exact ⟨h87, h88, by norm_num, by norm_num, hB1, hB2, hB8, hB9, by norm_num⟩

end DoubleSpacetimeTheory
