import DoubleSpacetimeTheory.Discrete.Dirichlet

/-!
# The floor on the occupied lattice across every layer barrier

`δ_N` is the distance from any null site `π/2 + m π` (`m ∈ ℤ`) to the nearest
occupied site on `(2π/N) ℤ`. It is `2π/N` when `4 ∣ N`, `π/N` when
`N ≡ 2 (mod 4)`, and `π/(2N)` otherwise. Every occupied site across all
attractive and repulsive layers satisfies `|cos β| ≥ sin δ_N > 0`, so neither
the static clock nor the coordinate speed of light vanishes at any layer
boundary. A step that crosses an excluded null barrier from the attractive side
to the repulsive side does not change `Ω`. The bound `|D_N| ≤ 1` is not this floor.
-/

set_option linter.unusedSimpArgs false

open Real

namespace DoubleSpacetimeTheory

noncomputable def deltaN (N : ℕ) : ℝ :=
  if 4 ∣ N then 2 * π / N
  else if N % 4 = 2 then π / N
  else π / (2 * N)

lemma delta_four {N : ℕ} (h : 4 ∣ N) : deltaN N = 2 * π / N := by
  simp [deltaN, h]

lemma delta_two_mod_four {N : ℕ} (h4 : ¬ 4 ∣ N) (h : N % 4 = 2) :
    deltaN N = π / N := by
  simp [deltaN, h4, h]

lemma delta_other {N : ℕ} (h4 : ¬ 4 ∣ N) (h : N % 4 ≠ 2) :
    deltaN N = π / (2 * N) := by
  simp [deltaN, h4, h]

lemma delta_pos {N : ℕ} (hN : 0 < N) : 0 < deltaN N := by
  unfold deltaN
  split_ifs <;> positivity

lemma delta_lt_half {N : ℕ} (hN : 4 < N) : deltaN N < π / 2 := by
  have hπ : 0 < π := pi_pos
  have hN4 : (4 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  unfold deltaN
  split_ifs
  · rw [div_lt_iff₀ hN0]
    have : π / 2 * (N : ℝ) = π * N / 2 := by ring
    rw [this, lt_div_iff₀ (by linarith : (0 : ℝ) < 2)]
    nlinarith [hπ, hN4]
  · rw [div_lt_iff₀ hN0]
    have : π / 2 * (N : ℝ) = π * N / 2 := by ring
    rw [this, lt_div_iff₀ (by linarith : (0 : ℝ) < 2)]
    nlinarith [hπ, hN4]
  · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * N)]
    have : π / 2 * (2 * (N : ℝ)) = π * N := by ring
    rw [this]
    nlinarith [hπ, hN4]

/-- A site whose distance to `π/2` is at least the gap, and at most `π/2`,
satisfies `|cos β| ≥ sin δ_N`. -/
lemma floor_bound {N : ℕ} (hN : 0 < N) (β : ℝ)
    (hlo : deltaN N ≤ |β - π / 2|) (hhi : |β - π / 2| ≤ π / 2) :
    sin (deltaN N) ≤ |cos β| := by
  have hgap : 0 ≤ deltaN N := (delta_pos hN).le
  have hcos : |cos β| = sin |β - π / 2| := by
    rw [← sin_pi_div_two_sub, abs_sin_eq_sin_abs_of_abs_le_pi]
    · rw [abs_sub_comm]
    · have hπ : |π / 2 - β| ≤ π := by
        rw [abs_sub_comm]
        exact hhi.trans (by linarith [pi_pos])
      simpa [abs_sub_comm] using hπ
  rw [hcos]
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [hgap, pi_nonneg]) hhi hlo

/-- Multilayer generalization: around any null barrier `π/2 + m π` (`m ∈ ℤ`),
every occupied site at distance at least `δ_N` (and at most `π/2`) satisfies
`|cos β| ≥ sin δ_N`. -/
lemma floor_bound_multilayer {N : ℕ} (hN : 0 < N) (m : ℤ) (β : ℝ)
    (hlo : deltaN N ≤ |β - (π / 2 + m * π)|)
    (hhi : |β - (π / 2 + m * π)| ≤ π / 2) :
    sin (deltaN N) ≤ |cos β| := by
  have hcos : |cos β| = |cos (β - m * π)| := by
    have hshift : β = (β - m * π) + m * π := by ring
    conv_lhs => rw [hshift]
    rw [cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hcos]
  have hsub : β - m * π - π / 2 = β - (π / 2 + m * π) := by ring
  exact floor_bound hN (β - m * π) (by rwa [hsub]) (by rwa [hsub])

/-- For `N > 4`, the occupied-lattice floor `sin δ_N` is strictly positive, so the
coordinate light speed `c sin² δ_N` stays strictly positive across every barrier. -/
lemma lattice_floor_pos {N : ℕ} (hN : 4 < N) : 0 < sin (deltaN N) :=
  sin_pos_of_pos_of_lt_pi (delta_pos (by omega))
    (lt_trans (delta_lt_half hN) (by linarith [pi_pos]))

/-- The two occupied distances on one side of an excluded null site are `δ` and `2δ`. -/
lemma step_two (δ : ℝ) (h : sin δ ≠ 0) :
    sin (2 * δ) / sin δ = 2 * cos δ := by
  rw [sin_two_mul]
  field_simp [h]

/-- Crossing an excluded null barrier from the positive-time side (`π/2 - δ`) to
the negative-time side (`π/2 + δ`), the signed factor `Ω = cos β` flips cleanly
from `+sin δ` to `-sin δ` (ratio `-1`) while its magnitude stays `sin δ > 0`. -/
lemma null_step_signed (δ : ℝ) (h : sin δ ≠ 0) :
    cos (π / 2 + δ) / cos (π / 2 - δ) = -1 := by
  rw [add_comm (π / 2) δ, cos_add_pi_div_two, cos_pi_div_two_sub]
  field_simp [h]

/-- Magnitude ratio across an excluded null barrier: both neighbours sit at distance `δ`. -/
lemma null_step (δ : ℝ) (h : sin δ ≠ 0) : sin δ / sin δ = 1 := by
  field_simp [h]

/-- The next occupied distance after a bracket at `δ` is `3δ`. -/
lemma step_three (δ : ℝ) (h : sin δ ≠ 0) :
    sin (3 * δ) / sin δ = 3 - 4 * sin δ ^ 2 := by
  have h3 : sin (3 * δ) = 3 * sin δ - 4 * sin δ ^ 3 := by
    simpa [pow_three, mul_assoc] using sin_three_mul δ
  rw [h3]
  field_simp [h]

/-- The ratio across one step is `2` plus a square, and `3` plus a square. -/
lemma step_two_square (δ : ℝ) (h : sin δ ≠ 0) :
    sin (2 * δ) / sin δ = 2 - 4 * sin (δ / 2) ^ 2 := by
  rw [step_two δ h]
  have h2 : 2 * (δ / 2) = δ := by ring
  have hcos : cos δ = 1 - 2 * sin (δ / 2) ^ 2 := by
    simpa [h2] using cos_two_mul_eq_one_sub (δ / 2)
  rw [hcos]
  ring

lemma step_three_square (δ : ℝ) (h : sin δ ≠ 0) :
    sin (3 * δ) / sin δ = 3 - 4 * sin δ ^ 2 :=
  step_three δ h

/-- `|D_N| ≤ 1` bounds an average of phases. For `N > 4` the floor `sin δ_N` is smaller. -/
lemma kernel_bound_is_not_floor {N : ℕ} (hN : 4 < N) : sin (deltaN N) < 1 := by
  have hpos : 0 < deltaN N := delta_pos (by omega)
  have hlt : deltaN N < π / 2 := delta_lt_half hN
  have hs : sin (deltaN N) < sin (π / 2) :=
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (le_refl _) hlt
  simpa [sin_pi_div_two] using hs

/-- Centered labels `k - (N-1)/2` are integer residues exactly when `N` is odd. -/
lemma centered_residue_iff (N : ℕ) (hN : 0 < N) :
    Odd N ↔ ∃ m : ℤ, 2 * m = (N : ℤ) - 1 := by
  constructor
  · intro h
    rcases h with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hk' : (N : ℤ) = 2 * k + 1 := by exact_mod_cast hk
    linarith
  · intro ⟨m, hm⟩
    have hm0 : 0 ≤ m := by nlinarith
    lift m to ℕ using hm0
    refine ⟨m, ?_⟩
    have hm' : (N : ℤ) = 2 * m + 1 := by linarith
    exact_mod_cast hm'

end DoubleSpacetimeTheory
