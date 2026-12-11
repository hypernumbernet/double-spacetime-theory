import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Time-symmetric direct-action weight

The equal-time motors of `TwoBody` do not insert the orbit--orbit factor `1/2`.
That factor is the arithmetic mean of the retarded and advanced channels.
The Darwin contraction

  `-((v₁ · v₂) + (n · v₁)(n · v₂)) / 2`

is that mean of the current scalar and the longitudinal term. It differs from
the Gaunt coupling `-(v₁ · v₂)` whenever the longitudinal term differs from the
current scalar. The worldline expansion of the δ-kernel is not formalized here.
-/

namespace DoubleSpacetimeTheory

/-- Arithmetic mean of the retarded and advanced channels. -/
noncomputable def channelAverage (ret adv : ℝ) : ℝ := (ret + adv) / 2

theorem channelAverage_half_sum (ret adv : ℝ) :
    channelAverage ret adv = ret / 2 + adv / 2 := by
  unfold channelAverage
  ring

/-- Equal channels: the symmetric weight is the common value. -/
theorem channelAverage_agree (a : ℝ) : channelAverage a a = a := by
  unfold channelAverage
  ring

/-- Darwin orbit--orbit contraction. `dot` is `v₁ · v₂` and `long` is
`(n · v₁)(n · v₂)`. -/
noncomputable def darwinContraction (dot long : ℝ) : ℝ := -((dot + long) / 2)

/-- Gaunt current coupling, without the longitudinal term. -/
def gauntContraction (dot : ℝ) : ℝ := -dot

/-- The Darwin weight is the channel average of the current scalar and the
longitudinal term. -/
theorem darwin_eq_channelAverage (dot long : ℝ) :
    darwinContraction dot long = channelAverage (-dot) (-long) := by
  unfold darwinContraction channelAverage
  ring

/-- The Darwin contraction differs from the Gaunt coupling when the longitudinal
term differs from the current scalar. -/
theorem darwin_ne_gaunt (dot long : ℝ) (h : long ≠ dot) :
    darwinContraction dot long ≠ gauntContraction dot := by
  intro hEq
  apply h
  unfold darwinContraction gauntContraction at hEq
  have hsum : (dot + long) / 2 = dot := neg_injective hEq
  have h2 : (dot + long) / 2 * 2 = dot * 2 := congrArg (fun t => t * 2) hsum
  have hclear : dot + long = dot * 2 := by
    simpa [div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h2
  linarith

end DoubleSpacetimeTheory
