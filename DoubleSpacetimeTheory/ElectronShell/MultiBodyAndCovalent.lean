import DoubleSpacetimeTheory.Gravity.Channels
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Multi-electron polyhedral equilibria, covalent square 3D Hessian, helium, and metallic bonds

This module formalizes the results of Sections 5, 7, and 10 of
`papers/dst-electron-shell.tex`:

1. **General symmetric one-center polyhedral equilibria** (Section 5):
   exact dichotomy for any symmetric figure whose chords exceed the radius (`c_i > 1`):
   - `Z > C_far` guarantees an outer-well radial equilibrium `R > r_0^null`,
   - `Z ≤ C_far` implies `F_out(R) > 0` across the entire outer well (no binding).
   Exact closed-form geometric coefficients `C_far` for the diameter, tetrahedron,
   octahedron, cube, and icosahedron, plus the dodecahedron's short chord `c_min < 1`.
2. **Midplane two-nucleus, two-lump family** (Sections 7 & 10):
   exact partial derivatives `-∂V/∂R = F_z` and `-(1/2)∂V/∂ρ = F_ρ`; exact reduction to
   `g(r_ep) = (2Z/ν) g(R)` and `g(r_ee) = (2Z/ν) g(r_ep)` covering:
   - covalent hydrogen (`Z = 1, ν = 2`): `g(R) = g(r_ee) = g(r_ep)` and exhaustive classification
     into the covalent square and two non-square saddles whenever `g` is at most two-to-one,
   - charge-2 helium (`Z = 2, ν = 2`): `g(r_ep) = 2 g(R)`, `g(r_ee) = 4 g(R)` (no square),
   - metallic coordination (`Z = 1, ν = 2/z`): `g(r_ep) = z g(R)`, `g(r_ee) = z² g(R)`.
3. **Exact 2D and full 12-coordinate 3D spectral decomposition of the covalent square Hessian**
   (Section 7):
   exact orthonormal decomposition of the full 4-particle 3D Hessian into 6 zero rigid-body
   modes (3 translations + 3 rotations) and 6 internal modes with closed-form eigenvalues
   `4g`, `2(g - A_a)` (multiplicity 2), `-2(A_a + g)`, `2(A_R - A_a)`, and `2(A_R + g)`—all
   strictly positive whenever `0 < g` and `A_a < -g < A_R`—together with the exact 5 nonzero
   fixed-proton electron modes and the exact `(R, ρ)` identities `V_ρρ = 4 V_RR`, `K_ρ = 2 V_RR`,
   and `κ_diag = (A_R - A_a)(A_R + g) / V_RR`.
-/

set_option linter.unusedSimpArgs false

open Real

namespace DoubleSpacetimeTheory

/-! ### 1. General symmetric one-center polyhedral equilibria (Section 5) -/

/-- Pure geometric far-field repulsion coefficient `C_far = ∑ m_i / (2 c_i)` of a symmetric
one-center shell with chord distribution `chords = [(m_i, c_i)]`. -/
noncomputable def polyhedronCfar (chords : List (ℝ × ℝ)) : ℝ :=
  (chords.map (fun p => p.1 / (2 * p.2))).sum

/-- Outward radial force on each electron of a symmetric one-center shell about a nucleus `+Z e`
(in units of `k e²`):
`F_out(R) = (1 / R²) * (-Z κ(β(R)) + ∑ (m_i / (2 c_i)) κ(β(c_i R)))`. -/
noncomputable def polyhedronOutwardForce (chords : List (ℝ × ℝ)) (Z ℓ R : ℝ) : ℝ :=
  (1 / R ^ 2) *
    (-Z * releaseFactor (channelBeta ℓ R) +
      (chords.map (fun p => (p.1 / (2 * p.2)) * releaseFactor (channelBeta ℓ (p.2 * R)))).sum)

/-- Helper: strict monotonicity of `r ↦ κ(β(r))` on `[r_0^null, ∞)`. -/
lemma channelKappa_strictMonoOn {ℓ : ℝ} (hℓ : 0 < ℓ) :
    StrictMonoOn (fun r => releaseFactor (channelBeta ℓ r))
      (Set.Ici (channelNullRadius ℓ 0)) := by
  have hr0_pos : 0 < channelNullRadius ℓ 0 := channelNullRadius_pos hℓ 0
  have hcont : ContinuousOn (fun r => releaseFactor (channelBeta ℓ r))
      (Set.Ici (channelNullRadius ℓ 0)) := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hr0_pos hr
    have hβ_pos : 0 < channelBeta ℓ r := channelBeta_pos_of_pos hℓ hr_pos
    exact ((hasDerivAt_releaseFactor hβ_pos).comp r
      (hasDerivAt_channelBeta hℓ hr_pos)).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ici _) hcont ?_
  intro r hr
  rw [interior_Ici] at hr
  have ⟨hd, hpos⟩ := deriv_channelKappa_pos_outer hℓ hr
  rw [hd.deriv]
  exact hpos

/-- Complete outer-well existence/non-existence dichotomy for any symmetric one-center figure
whose chords strictly exceed the radius (`c_i > 1` and `m_i > 0` for all `i`, nonempty):
1. If `C_far < Z`, there exists an outer-well radial equilibrium `R > r_0^null`.
2. If `Z ≤ C_far`, then `F_out(R) > 0` throughout `(r_0^null, ∞)` (no outer-well binding). -/
theorem polyhedron_outer_well_dichotomy {chords : List (ℝ × ℝ)} {Z ℓ : ℝ}
    (hℓ : 0 < ℓ) (hne : chords ≠ [])
    (hch : ∀ p ∈ chords, 0 < p.1 ∧ 1 < p.2) :
    (polyhedronCfar chords < Z →
      ∃ R > channelNullRadius ℓ 0, polyhedronOutwardForce chords Z ℓ R = 0) ∧
    (Z ≤ polyhedronCfar chords →
      ∀ R > channelNullRadius ℓ 0, 0 < polyhedronOutwardForce chords Z ℓ R) := by
  have hr0_pos : 0 < channelNullRadius ℓ 0 := channelNullRadius_pos hℓ 0
  have hmono := channelKappa_strictMonoOn hℓ
  have hCfar_pos : 0 < polyhedronCfar chords := by
    unfold polyhedronCfar
    rcases List.exists_mem_of_ne_nil chords hne with ⟨p0, hp0⟩
    have hnn : ∀ x ∈ chords.map (fun p => p.1 / (2 * p.2)), (0 : ℝ) ≤ x := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      have ⟨hm, hc⟩ := hch p hp
      positivity
    have hpos0 : 0 < p0.1 / (2 * p0.2) := by
      have ⟨hm, hc⟩ := hch p0 hp0; positivity
    exact lt_of_lt_of_le hpos0 (List.single_le_sum hnn _ (List.mem_map.mpr ⟨p0, hp0, rfl⟩))
  constructor
  · intro hZ
    -- At R = r0, nuclear term vanishes while every chord lies strictly in the outer well
    let r0 := channelNullRadius ℓ 0
    have hF0_pos : 0 < polyhedronOutwardForce chords Z ℓ r0 := by
      unfold polyhedronOutwardForce
      have hκ0 : releaseFactor (channelBeta ℓ r0) = 0 := by
        rw [channelBeta_at_firstNull hℓ, releaseFactor_pi_div_two]
      rw [hκ0, mul_zero, zero_add]
      rcases List.exists_mem_of_ne_nil chords hne with ⟨p0, hp0⟩
      have hnn : ∀ x ∈ chords.map
          (fun p => (p.1 / (2 * p.2)) * releaseFactor (channelBeta ℓ (p.2 * r0))), (0 : ℝ) ≤ x := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
        have ⟨hm, hc⟩ := hch p hp
        have hcr : r0 < p.2 * r0 := by nlinarith
        have hκp : 0 < releaseFactor (channelBeta ℓ (p.2 * r0)) :=
          releaseFactor_pos_outer (channelBeta_pos_of_pos hℓ (lt_trans hr0_pos hcr))
            (channelBeta_lt_pi_div_two hℓ hcr)
        positivity
      have hpos0 : 0 < (p0.1 / (2 * p0.2)) * releaseFactor (channelBeta ℓ (p0.2 * r0)) := by
        have ⟨hm, hc⟩ := hch p0 hp0
        have hcr : r0 < p0.2 * r0 := by nlinarith
        have hκp : 0 < releaseFactor (channelBeta ℓ (p0.2 * r0)) :=
          releaseFactor_pos_outer (channelBeta_pos_of_pos hℓ (lt_trans hr0_pos hcr))
            (channelBeta_lt_pi_div_two hℓ hcr)
        positivity
      have hsum_pos : 0 < (chords.map
          (fun p => (p.1 / (2 * p.2)) * releaseFactor (channelBeta ℓ (p.2 * r0)))).sum :=
        lt_of_lt_of_le hpos0 (List.single_le_sum hnn _ (List.mem_map.mpr ⟨p0, hp0, rfl⟩))
      exact mul_pos (div_pos zero_lt_one (sq_pos_of_pos hr0_pos)) hsum_pos
    -- At sufficiently large R, κ(R) > (C_far + Z) / (2 Z) while each κ(c_i R) ≤ 1
    have hZ_pos : 0 < Z := lt_trans hCfar_pos hZ
    have hε_pos : 0 < (Z - polyhedronCfar chords) / (2 * Z) := by positivity
    obtain ⟨R, hR_gt, hR_κ⟩ := releaseFactor_channelBeta_large hℓ hε_pos
    have hR_pos : 0 < R := lt_trans hr0_pos hR_gt
    have hκR : 1 - (Z - polyhedronCfar chords) / (2 * Z) < releaseFactor (channelBeta ℓ R) :=
      hR_κ R le_rfl
    have hsum_le : (chords.map
        (fun p => (p.1 / (2 * p.2)) * releaseFactor (channelBeta ℓ (p.2 * R)))).sum ≤
        polyhedronCfar chords := by
      unfold polyhedronCfar
      have hle_map : ∀ (l : List (ℝ × ℝ)), (∀ p ∈ l, 0 < p.1 ∧ 1 < p.2) →
          (l.map (fun p => (p.1 / (2 * p.2)) * releaseFactor (channelBeta ℓ (p.2 * R)))).sum ≤
            (l.map (fun p => p.1 / (2 * p.2))).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons]
          have ⟨hm, hc⟩ := hl a List.mem_cons_self
          have hcr : r0 < a.2 * R := lt_trans hR_gt (by nlinarith)
          have hκa : releaseFactor (channelBeta ℓ (a.2 * R)) ≤ 1 :=
            releaseFactor_le_one_outer (channelBeta_pos_of_pos hℓ (lt_trans hr0_pos hcr))
              (channelBeta_lt_pi_div_two hℓ hcr)
          have hterm : (a.1 / (2 * a.2)) * releaseFactor (channelBeta ℓ (a.2 * R)) ≤
              a.1 / (2 * a.2) :=
            mul_le_of_le_one_right (by positivity) hκa
          have htl := ih (fun p hp => hl p (List.mem_cons_of_mem a hp))
          linarith
      exact hle_map chords hch
    have hFR_neg : polyhedronOutwardForce chords Z ℓ R < 0 := by
      unfold polyhedronOutwardForce
      have hZκ : (Z + polyhedronCfar chords) / 2 < Z * releaseFactor (channelBeta ℓ R) := by
        have h1 : (Z + polyhedronCfar chords) / (2 * Z) =
            1 - (Z - polyhedronCfar chords) / (2 * Z) := by
          field_simp [hZ_pos.ne']; ring
        rw [← h1] at hκR
        have := mul_lt_mul_of_pos_left hκR hZ_pos
        have h2 : Z * ((Z + polyhedronCfar chords) / (2 * Z)) =
            (Z + polyhedronCfar chords) / 2 := by
          field_simp [hZ_pos.ne']
        linarith
      exact mul_neg_of_pos_of_neg (div_pos zero_lt_one (sq_pos_of_pos hR_pos)) (by linarith)
    -- Continuity on [r0, R]
    have hcont : ContinuousOn (polyhedronOutwardForce chords Z ℓ) (Set.Icc r0 R) := by
      intro r hr
      have hr_pos : 0 < r := lt_of_lt_of_le hr0_pos hr.1
      have hinv : ContinuousAt (fun t : ℝ => 1 / t ^ 2) r :=
        continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hr_pos.ne')
      have hκ_c : ContinuousAt (fun t => -Z * releaseFactor (channelBeta ℓ t)) r := by
        have hβ := channelBeta_pos_of_pos hℓ hr_pos
        exact continuousAt_const.mul
          ((hasDerivAt_releaseFactor hβ).comp r (hasDerivAt_channelBeta hℓ hr_pos)).continuousAt
      have hsum_c : ContinuousAt
          (fun t => (chords.map
            (fun p => (p.1 / (2 * p.2)) * releaseFactor (channelBeta ℓ (p.2 * t)))).sum) r := by
        have aux : ∀ (l : List (ℝ × ℝ)), (∀ p ∈ l, 0 < p.1 ∧ 1 < p.2) →
            ContinuousAt (fun t => (l.map
              (fun p => (p.1 / (2 * p.2)) * releaseFactor (channelBeta ℓ (p.2 * t)))).sum) r := by
          intro l hl
          induction l with
          | nil => simpa using continuousAt_const
          | cons a tl ih =>
            simp only [List.map_cons, List.sum_cons]
            have ⟨_, hc⟩ := hl a List.mem_cons_self
            have hcr : 0 < a.2 * r := mul_pos (by linarith) hr_pos
            have hlin : HasDerivAt (fun t : ℝ => a.2 * t) a.2 r := by
              simpa using (hasDerivAt_id r).const_mul a.2
            have ha_c : ContinuousAt
                (fun t => (a.1 / (2 * a.2)) * releaseFactor (channelBeta ℓ (a.2 * t))) r :=
              continuousAt_const.mul
                ((((hasDerivAt_releaseFactor (channelBeta_pos_of_pos hℓ hcr)).comp (a.2 * r)
                  (hasDerivAt_channelBeta hℓ hcr)).comp r hlin).continuousAt)
            exact ha_c.add (ih (fun p hp => hl p (List.mem_cons_of_mem a hp)))
        exact aux chords hch
      exact (hinv.mul (hκ_c.add hsum_c)).continuousWithinAt
    rcases intermediate_value_Ioo' hR_gt.le hcont ⟨hFR_neg, hF0_pos⟩ with ⟨R_eq, hmem, heq⟩
    exact ⟨R_eq, hmem.1, heq⟩
  · intro hZ R hR
    have hR_pos : 0 < R := lt_trans hr0_pos hR
    have hκR_pos : 0 < releaseFactor (channelBeta ℓ R) :=
      releaseFactor_pos_outer (channelBeta_pos_of_pos hℓ hR_pos) (channelBeta_lt_pi_div_two hℓ hR)
    -- Every chord satisfies κ(c_i R) > κ(R), so the sum strictly exceeds C_far * κ(R)
    have hsum_gt : polyhedronCfar chords * releaseFactor (channelBeta ℓ R) <
        (chords.map
          (fun p => (p.1 / (2 * p.2)) * releaseFactor (channelBeta ℓ (p.2 * R)))).sum := by
      unfold polyhedronCfar
      have aux : ∀ (l : List (ℝ × ℝ)), l ≠ [] → (∀ p ∈ l, 0 < p.1 ∧ 1 < p.2) →
          (l.map (fun p => p.1 / (2 * p.2))).sum * releaseFactor (channelBeta ℓ R) <
            (l.map (fun p => (p.1 / (2 * p.2)) * releaseFactor (channelBeta ℓ (p.2 * R)))).sum := by
        intro l hlne hl
        induction l with
        | nil => exact absurd rfl hlne
        | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons, add_mul]
          have ⟨hm, hc⟩ := hl a List.mem_cons_self
          have hκ_lt : releaseFactor (channelBeta ℓ R) < releaseFactor (channelBeta ℓ (a.2 * R)) :=
            hmono (Set.mem_Ici.mpr hR.le) (Set.mem_Ici.mpr (by nlinarith)) (by nlinarith)
          have hterm_lt : (a.1 / (2 * a.2)) * releaseFactor (channelBeta ℓ R) <
              (a.1 / (2 * a.2)) * releaseFactor (channelBeta ℓ (a.2 * R)) :=
            mul_lt_mul_of_pos_left hκ_lt (by positivity)
          cases tl with
          | nil => simpa using hterm_lt
          | cons b tl' =>
            have htl := ih (List.cons_ne_nil b tl') (fun p hp => hl p (List.mem_cons_of_mem a hp))
            linarith
      exact aux chords hne hch
    unfold polyhedronOutwardForce
    have hdiff : 0 < -Z * releaseFactor (channelBeta ℓ R) +
        (chords.map
          (fun p => (p.1 / (2 * p.2)) * releaseFactor (channelBeta ℓ (p.2 * R)))).sum := by
      nlinarith
    exact mul_pos (div_pos zero_lt_one (sq_pos_of_pos hR_pos)) hdiff

/-- Exact geometric `C_far` coefficients and chord bounds for the diameter, regular tetrahedron,
regular octahedron, cube, regular icosahedron, and regular dodecahedron's short edge. -/
theorem platonic_geometric_coefficients :
    -- Diameter: C_far = 1/4
    polyhedronCfar [(1, 2)] = 1 / 4 ∧
    -- Tetrahedron: c₁ = √(8/3) > 1, C_far = 3 √6 / 8
    (1 < √(8 / 3 : ℝ) ∧ polyhedronCfar [(3, √(8 / 3))] = 3 * √6 / 8) ∧
    -- Octahedron: c₁ = √2 > 1, c₂ = 2 > 1, C_far = √2 + 1/4
    (1 < √2 ∧ polyhedronCfar [(4, √2), (1, 2)] = √2 + 1 / 4) ∧
    -- Cube: c₁ = 2/√3 > 1, c₂ = 2√(2/3) > 1, C_far = 3√3/4 + 3√6/8 + 1/4
    (1 < 2 / √3 ∧ 1 < 2 * √(2 / 3) ∧
      polyhedronCfar [(3, 2 / √3), (3, 2 * √(2 / 3)), (1, 2)] =
        3 * √3 / 4 + 3 * √6 / 8 + 1 / 4) ∧
    -- Icosahedron: c₁ = √(2(1 - 1/√5)) > 1, c₂ = √(2(1 + 1/√5)) > 1,
    -- C_far = (5/4)√(5 + 2√5) + 1/4
    (1 < √(2 * (1 - 1 / √5)) ∧ 1 < √(2 * (1 + 1 / √5)) ∧
      polyhedronCfar [(5, √(2 * (1 - 1 / √5))), (5, √(2 * (1 + 1 / √5))), (1, 2)] =
        5 / 4 * √(5 + 2 * √5) + 1 / 4) ∧
    -- Dodecahedron minimal chord c_min = √(2(3 - √5)/3) < 1
    (√(2 * (3 - √5) / 3) < 1) := by
  have h2 : (0 : ℝ) < √2 := sqrt_two_pos
  have h3 : (0 : ℝ) < √3 := sqrt_pos.mpr (by norm_num)
  have h5 : (0 : ℝ) < √5 := sqrt_pos.mpr (by norm_num)
  have h6 : (0 : ℝ) < √6 := sqrt_pos.mpr (by norm_num)
  have hs2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hs3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hs5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have hs6 : √6 ^ 2 = 6 := sq_sqrt (by norm_num)
  have h5_gt2 : (2 : ℝ) < √5 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h5_lt3 : √5 < (3 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [polyhedronCfar]; ring
  · rw [lt_sqrt (by norm_num)]; norm_num
  · simp only [polyhedronCfar, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h83 : √(8 / 3 : ℝ) > 0 := sqrt_pos.mpr (by norm_num)
    have hsq : (3 / (2 * √(8 / 3 : ℝ))) ^ 2 = (3 * √6 / 8) ^ 2 := by
      rw [div_pow, mul_pow, sq_sqrt (by norm_num), div_pow, mul_pow, hs6]; norm_num
    have hpos1 : 0 < 3 / (2 * √(8 / 3 : ℝ)) := by positivity
    have hpos2 : 0 < 3 * √6 / 8 := by positivity
    nlinarith
  · rw [lt_sqrt (by norm_num)]; norm_num
  · simp only [polyhedronCfar, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    field_simp [h2.ne']; nlinarith [hs2]
  · rw [one_lt_div h3, sqrt_lt' (by norm_num)]; norm_num
  · have : (1 / 2 : ℝ) < √(2 / 3) := by rw [lt_sqrt (by norm_num)]; norm_num
    linarith
  · simp only [polyhedronCfar, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h23 : (0 : ℝ) < √(2 / 3) := sqrt_pos.mpr (by norm_num)
    have ht1 : 3 / (2 * (2 / √3)) = 3 * √3 / 4 := by field_simp [h3.ne']; ring
    have ht2 : 3 / (2 * (2 * √(2 / 3))) = 3 * √6 / 8 := by
      have hsq : (3 / (2 * (2 * √(2 / 3)))) ^ 2 = (3 * √6 / 8) ^ 2 := by
        rw [div_pow, mul_pow, mul_pow, sq_sqrt (by norm_num), div_pow, mul_pow, hs6]; norm_num
      have hp1 : 0 < 3 / (2 * (2 * √(2 / 3))) := by positivity
      have hp2 : 0 < 3 * √6 / 8 := by positivity
      nlinarith
    rw [ht1, ht2]; ring
  · rw [lt_sqrt (by norm_num)]
    have : 1 / √5 < 1 / 2 := div_lt_div_of_pos_left zero_lt_one (by norm_num) h5_gt2
    linarith
  · rw [lt_sqrt (by norm_num)]
    have : 0 < 1 / √5 := by positivity
    linarith
  · simp only [polyhedronCfar, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    set c1 : ℝ := √(2 * (1 - 1 / √5))
    set c2 : ℝ := √(2 * (1 + 1 / √5))
    have hc1_inner : 0 < 2 * (1 - 1 / √5) := by
      have : 1 / √5 < 1 / 2 := div_lt_div_of_pos_left zero_lt_one (by norm_num) h5_gt2
      linarith
    have hc2_inner : 0 < 2 * (1 + 1 / √5) := by positivity
    have hc1_pos : 0 < c1 := sqrt_pos.mpr hc1_inner
    have hc2_pos : 0 < c2 := sqrt_pos.mpr hc2_inner
    have hc1_sq : c1 ^ 2 = 2 * (1 - 1 / √5) := sq_sqrt hc1_inner.le
    have hc2_sq : c2 ^ 2 = 2 * (1 + 1 / √5) := sq_sqrt hc2_inner.le
    have hprod_sq : (c1 * c2) ^ 2 = 16 / 5 := by
      rw [mul_pow, hc1_sq, hc2_sq]
      field_simp [h5.ne']
      nlinarith [hs5]
    have hprod : c1 * c2 = 4 / √5 := by
      have h2 : (4 / √5) ^ 2 = 16 / 5 := by rw [div_pow, hs5]; norm_num
      have hp1 : 0 < c1 * c2 := mul_pos hc1_pos hc2_pos
      have hp2 : 0 < 4 / √5 := by positivity
      nlinarith
    have hsum_sq : (5 / (2 * c1) + 5 / (2 * c2)) ^ 2 = (5 / 4 * √(5 + 2 * √5)) ^ 2 := by
      have h1 : 5 / (2 * c1) + 5 / (2 * c2) = 5 * (c1 + c2) / (2 * (c1 * c2)) := by
        field_simp [hc1_pos.ne', hc2_pos.ne']; ring
      have hrhs : (5 / 4 * √(5 + 2 * √5)) ^ 2 = 25 / 16 * (5 + 2 * √5) := by
        rw [mul_pow, sq_sqrt (by positivity)]; ring
      rw [h1, hrhs, div_pow, mul_pow, mul_pow,
        show (c1 + c2) ^ 2 = c1 ^ 2 + c2 ^ 2 + 2 * (c1 * c2) by ring,
        hc1_sq, hc2_sq, hprod_sq, hprod]
      field_simp [h5.ne']
      nlinarith [hs5]
    have hp1 : 0 < 5 / (2 * c1) + 5 / (2 * c2) := by positivity
    have hp2 : 0 < 5 / 4 * √(5 + 2 * √5) := by positivity
    have hsum_eq : 5 / (2 * c1) + 5 / (2 * c2) = 5 / 4 * √(5 + 2 * √5) := by nlinarith
    linarith
  · rw [sqrt_lt' (by norm_num)]
    linarith [h5_gt2]

/-! ### 2. Two-nucleus, two-lump midplane family (Sections 7 & 10) -/

/-- Cubic-scaled modulation `g(r) = κ(β(r)) / r³`. -/
noncomputable def cubicModulation (ℓ r : ℝ) : ℝ :=
  releaseFactor (channelBeta ℓ r) / r ^ 3

/-- Unit-pair bounded potential `V₁(r) = (1 - cos⁴ β(r)) / (4 ℓ)`. -/
noncomputable def unitPairPotential (ℓ r : ℝ) : ℝ :=
  channelPotential 1 ℓ r

/-- Midplane potential energy (in units of `k e²`) for two nuclei of charge `+Z e` at
`z = ±R/2` and two electron lumps of charge `-(ν/2) e` at cylindrical radius `ρ` in `z = 0`:
`V(R, ρ) = Z² V₁(R) + (ν/2)² V₁(2ρ) - 2 Z ν V₁(√((R/2)² + ρ²))`. -/
noncomputable def midplanePotential (Z ν ℓ R ρ : ℝ) : ℝ :=
  Z ^ 2 * unitPairPotential ℓ R +
    (ν / 2) ^ 2 * unitPairPotential ℓ (2 * ρ) -
    2 * Z * ν * unitPairPotential ℓ √((R / 2) ^ 2 + ρ ^ 2)

/-- Axial force `F_z = -∂V/∂R` (increasing `R`, in units of `k e²`). -/
noncomputable def midplaneAxialForce (Z ν ℓ R ρ : ℝ) : ℝ :=
  let rep := √((R / 2) ^ 2 + ρ ^ 2)
  Z ^ 2 * (releaseFactor (channelBeta ℓ R) / R ^ 2) -
    (Z * ν / 2) * (R * releaseFactor (channelBeta ℓ rep) / rep ^ 3)

/-- Cylindrical force `F_ρ = -(1/2) ∂V/∂ρ` (increasing `ρ`, in units of `k e²`). -/
noncomputable def midplaneCylForce (Z ν ℓ R ρ : ℝ) : ℝ :=
  let rep := √((R / 2) ^ 2 + ρ ^ 2)
  (ν / 2) ^ 2 * (releaseFactor (channelBeta ℓ (2 * ρ)) / (2 * ρ) ^ 2) -
    Z * ν * (ρ * releaseFactor (channelBeta ℓ rep) / rep ^ 3)

/-- Exact partial derivatives of the midplane potential:
`∂V/∂R = -F_z` and `∂V/∂ρ = -2 F_ρ` for all `ℓ, R, ρ > 0`. -/
theorem hasDerivAt_midplanePotential {Z ν ℓ R ρ : ℝ}
    (hℓ : 0 < ℓ) (hR : 0 < R) (hρ : 0 < ρ) :
    HasDerivAt (fun t => midplanePotential Z ν ℓ t ρ) (-midplaneAxialForce Z ν ℓ R ρ) R ∧
    HasDerivAt (fun t => midplanePotential Z ν ℓ R t) (-2 * midplaneCylForce Z ν ℓ R ρ) ρ := by
  set rep : ℝ := √((R / 2) ^ 2 + ρ ^ 2)
  have hrad_pos : 0 < (R / 2) ^ 2 + ρ ^ 2 := by positivity
  have hrep_pos : 0 < rep := sqrt_pos.mpr hrad_pos
  have hV1_deriv : ∀ r > 0, HasDerivAt (unitPairPotential ℓ)
      (-(releaseFactor (channelBeta ℓ r) / r ^ 2)) r := fun r hr => by
    unfold unitPairPotential
    have h := hasDerivAt_channelPotential 1 hℓ hr
    refine h.congr_deriv ?_
    unfold channelForce; ring
  constructor
  · -- ∂V/∂R
    have h1 : HasDerivAt (fun t => Z ^ 2 * unitPairPotential ℓ t)
        (Z ^ 2 * (-(releaseFactor (channelBeta ℓ R) / R ^ 2))) R :=
      (hV1_deriv R hR).const_mul (Z ^ 2)
    have h2 : HasDerivAt (fun _ : ℝ => (ν / 2) ^ 2 * unitPairPotential ℓ (2 * ρ)) 0 R :=
      hasDerivAt_const R _
    have hrep_R : HasDerivAt (fun t => √((t / 2) ^ 2 + ρ ^ 2)) (R / (4 * rep)) R := by
      have ha : HasDerivAt (fun t : ℝ => (t / 2) ^ 2 + ρ ^ 2) (R / 2) R := by
        have hdiv : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) R :=
          (hasDerivAt_id R).div_const 2
        exact ((hdiv.pow 2).add_const (ρ ^ 2)).congr_deriv (by simp; ring)
      exact (ha.sqrt hrad_pos.ne').congr_deriv (by
        change R / 2 / (2 * rep) = R / (4 * rep)
        field_simp [hrep_pos.ne']; ring)
    have h3 : HasDerivAt (fun t => 2 * Z * ν * unitPairPotential ℓ √((t / 2) ^ 2 + ρ ^ 2))
        (2 * Z * ν * (-(releaseFactor (channelBeta ℓ rep) / rep ^ 2) * (R / (4 * rep)))) R := by
      have hc : HasDerivAt (unitPairPotential ℓ ∘ fun t => √((t / 2) ^ 2 + ρ ^ 2))
          (-(releaseFactor (channelBeta ℓ rep) / rep ^ 2) * (R / (4 * rep))) R :=
        (hV1_deriv rep hrep_pos).comp R hrep_R
      exact hc.const_mul (2 * Z * ν)
    refine ((h1.add h2).sub h3).congr_deriv ?_
    unfold midplaneAxialForce
    change Z ^ 2 * -(releaseFactor (channelBeta ℓ R) / R ^ 2) + 0 -
        2 * Z * ν * (-(releaseFactor (channelBeta ℓ rep) / rep ^ 2) * (R / (4 * rep))) =
      -(Z ^ 2 * (releaseFactor (channelBeta ℓ R) / R ^ 2) -
        Z * ν / 2 * (R * releaseFactor (channelBeta ℓ rep) / rep ^ 3))
    field_simp [hR.ne', hrep_pos.ne']
    ring
  · -- ∂V/∂ρ
    have h1 : HasDerivAt (fun _ : ℝ => Z ^ 2 * unitPairPotential ℓ R) 0 ρ :=
      hasDerivAt_const ρ _
    have h2 : HasDerivAt (fun t => (ν / 2) ^ 2 * unitPairPotential ℓ (2 * t))
        ((ν / 2) ^ 2 * (-(releaseFactor (channelBeta ℓ (2 * ρ)) / (2 * ρ) ^ 2) * 2)) ρ := by
      have hlin : HasDerivAt (fun t : ℝ => 2 * t) 2 ρ := by
        simpa using (hasDerivAt_id ρ).const_mul 2
      have hc : HasDerivAt (unitPairPotential ℓ ∘ fun t => 2 * t)
          (-(releaseFactor (channelBeta ℓ (2 * ρ)) / (2 * ρ) ^ 2) * 2) ρ :=
        (hV1_deriv (2 * ρ) (by positivity)).comp ρ hlin
      exact hc.const_mul ((ν / 2) ^ 2)
    have hrep_ρ : HasDerivAt (fun t => √((R / 2) ^ 2 + t ^ 2)) (ρ / rep) ρ := by
      have ha : HasDerivAt (fun t : ℝ => (R / 2) ^ 2 + t ^ 2) (2 * ρ) ρ := by
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * ρ) ρ :=
          ((hasDerivAt_id ρ).pow 2).congr_deriv (by simp [mul_comm])
        exact ((hasDerivAt_const ρ ((R / 2) ^ 2)).add hsq).congr_deriv (by ring)
      exact (ha.sqrt hrad_pos.ne').congr_deriv (by
        change 2 * ρ / (2 * rep) = ρ / rep
        field_simp [hrep_pos.ne'])
    have h3 : HasDerivAt (fun t => 2 * Z * ν * unitPairPotential ℓ √((R / 2) ^ 2 + t ^ 2))
        (2 * Z * ν * (-(releaseFactor (channelBeta ℓ rep) / rep ^ 2) * (ρ / rep))) ρ := by
      have hc : HasDerivAt (unitPairPotential ℓ ∘ fun t => √((R / 2) ^ 2 + t ^ 2))
          (-(releaseFactor (channelBeta ℓ rep) / rep ^ 2) * (ρ / rep)) ρ :=
        (hV1_deriv rep hrep_pos).comp ρ hrep_ρ
      exact hc.const_mul (2 * Z * ν)
    refine ((h1.add h2).sub h3).congr_deriv ?_
    unfold midplaneCylForce
    change 0 + (ν / 2) ^ 2 * (-(releaseFactor (channelBeta ℓ (2 * ρ)) / (2 * ρ) ^ 2) * 2) -
        2 * Z * ν * (-(releaseFactor (channelBeta ℓ rep) / rep ^ 2) * (ρ / rep)) =
      -2 * ((ν / 2) ^ 2 * (releaseFactor (channelBeta ℓ (2 * ρ)) / (2 * ρ) ^ 2) -
        Z * ν * (ρ * releaseFactor (channelBeta ℓ rep) / rep ^ 3))
    field_simp [hρ.ne', hrep_pos.ne']
    ring

/-- Unified midplane equilibrium reduction via `g(r) = κ(β(r)) / r³`:
for any `Z ≠ 0, ν ≠ 0, R > 0, ρ > 0`,
`F_z = 0 ∧ F_ρ = 0 ↔ g(r_ep) = (2 Z / ν) g(R) ∧ g(r_ee) = (2 Z / ν) g(r_ep)`.
This simultaneously yields:
- Covalent `H₂` (`Z = 1, ν = 2`): `g(R) = g(r_ee) = g(r_ep)`.
- Charge-2 helium (`Z = 2, ν = 2`): `g(r_ep) = 2 g(R)` and `g(r_ee) = 4 g(R)`.
- Metallic coordination (`Z = 1, ν = 2/z`): `g(r_ep) = z g(R)` and `g(r_ee) = z² g(R)`. -/
theorem midplane_equilibrium_iff_g {Z ν ℓ R ρ : ℝ}
    (hZ : Z ≠ 0) (hν : ν ≠ 0) (hR : 0 < R) (hρ : 0 < ρ) :
    let rep := √((R / 2) ^ 2 + ρ ^ 2)
    (midplaneAxialForce Z ν ℓ R ρ = 0 ∧ midplaneCylForce Z ν ℓ R ρ = 0) ↔
      (cubicModulation ℓ rep = (2 * Z / ν) * cubicModulation ℓ R ∧
       cubicModulation ℓ (2 * ρ) = (2 * Z / ν) * cubicModulation ℓ rep) := by
  dsimp only
  set rep : ℝ := √((R / 2) ^ 2 + ρ ^ 2)
  have hrep : 0 < rep := sqrt_pos.mpr (by positivity)
  have hFz_eq : midplaneAxialForce Z ν ℓ R ρ =
      (Z * ν * R / 2) * ((2 * Z / ν) * cubicModulation ℓ R - cubicModulation ℓ rep) := by
    change Z ^ 2 * (releaseFactor (channelBeta ℓ R) / R ^ 2) -
        Z * ν / 2 * (R * releaseFactor (channelBeta ℓ rep) / rep ^ 3) =
      Z * ν * R / 2 * (2 * Z / ν * (releaseFactor (channelBeta ℓ R) / R ^ 3) -
        releaseFactor (channelBeta ℓ rep) / rep ^ 3)
    field_simp [hZ, hν, hR.ne', hrep.ne']
  have hFρ_eq : midplaneCylForce Z ν ℓ R ρ =
      (ν ^ 2 * ρ / 2) * (cubicModulation ℓ (2 * ρ) - (2 * Z / ν) * cubicModulation ℓ rep) := by
    change (ν / 2) ^ 2 * (releaseFactor (channelBeta ℓ (2 * ρ)) / (2 * ρ) ^ 2) -
        Z * ν * (ρ * releaseFactor (channelBeta ℓ rep) / rep ^ 3) =
      ν ^ 2 * ρ / 2 * (releaseFactor (channelBeta ℓ (2 * ρ)) / (2 * ρ) ^ 3 -
        2 * Z / ν * (releaseFactor (channelBeta ℓ rep) / rep ^ 3))
    field_simp [hν, hρ.ne', hrep.ne']
  have hc1 : Z * ν * R / 2 ≠ 0 := by
    have : Z * ν * R ≠ 0 := mul_ne_zero (mul_ne_zero hZ hν) hR.ne'
    exact div_ne_zero this (by norm_num)
  have hc2 : ν ^ 2 * ρ / 2 ≠ 0 := by
    have : ν ^ 2 * ρ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hν) hρ.ne'
    exact div_ne_zero this (by norm_num)
  rw [hFz_eq, hFρ_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (2 * Z / ν) * cubicModulation ℓ R - cubicModulation ℓ rep = 0 :=
      (mul_eq_zero.mp h1).resolve_left hc1
    have h2' : cubicModulation ℓ (2 * ρ) - (2 * Z / ν) * cubicModulation ℓ rep = 0 :=
      (mul_eq_zero.mp h2).resolve_left hc2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    constructor
    · rw [h1, sub_self, mul_zero]
    · rw [h2, sub_self, mul_zero]

/-- Exhaustive geometric classification of covalent (`Z = 1, ν = 2`) midplane equilibria whenever
`g` attains each value at most twice: from `r_ep² = (R² + r_ee²)/4` and `{R, r_ee, r_ep}` having
at most two distinct elements, the configuration must be either:
1. The covalent square (`R = r_ee = √2 r_ep`),
2. The first non-square saddle (`R = r_ep`, `r_ee = √3 R`), or
3. The dual non-square saddle (`r_ee = r_ep`, `R = √3 r_ee`). -/
theorem covalent_three_branch_classification {R ree rep : ℝ}
    (hR : 0 < R) (hree : 0 < ree) (hrep : 0 < rep)
    (hgeom : rep ^ 2 = (R ^ 2 + ree ^ 2) / 4)
    (htwo : R = ree ∨ R = rep ∨ ree = rep) :
    (R = ree ∧ R = √2 * rep) ∨
    (R = rep ∧ ree = √3 * R) ∨
    (ree = rep ∧ R = √3 * ree) := by
  have hs2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hs3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  rcases htwo with h1 | h2 | h3
  · left
    refine ⟨h1, ?_⟩
    have hsq : R ^ 2 = (√2 * rep) ^ 2 := by
      rw [mul_pow, hs2]; rw [← h1] at hgeom; linarith
    have hp : 0 < √2 * rep := mul_pos sqrt_two_pos hrep
    nlinarith
  · right; left
    refine ⟨h2, ?_⟩
    have hsq : ree ^ 2 = (√3 * R) ^ 2 := by
      rw [mul_pow, hs3]; rw [← h2] at hgeom; linarith
    have hp : 0 < √3 * R := mul_pos (sqrt_pos.mpr (by norm_num)) hR
    nlinarith
  · right; right
    refine ⟨h3, ?_⟩
    have hsq : R ^ 2 = (√3 * ree) ^ 2 := by
      rw [mul_pow, hs3]; rw [← h3] at hgeom; linarith
    have hp : 0 < √3 * ree := mul_pos (sqrt_pos.mpr (by norm_num)) hree
    nlinarith

/-- On the covalent square (`R = √2 a`), `g(√2 a) = g(a) ↔ κ(β(√2 a)) = 2√2 κ(β(a))`. -/
theorem covalent_square_g_iff_kappa {ℓ a : ℝ} (ha : 0 < a) :
    cubicModulation ℓ (√2 * a) = cubicModulation ℓ a ↔
      releaseFactor (channelBeta ℓ (√2 * a)) = 2 * √2 * releaseFactor (channelBeta ℓ a) := by
  unfold cubicModulation
  have h2a : (√2 * a) ^ 3 = 2 * √2 * a ^ 3 := by
    have : (√2) ^ 3 = 2 * √2 := by
      calc (√2) ^ 3 = (√2) ^ 2 * √2 := by ring
        _ = 2 * √2 := by rw [sqrt_two_sq]
    rw [mul_pow, this]
  rw [h2a]
  have hne1 : 2 * √2 * a ^ 3 ≠ 0 := by positivity
  have hne2 : a ^ 3 ≠ 0 := pow_ne_zero 3 ha.ne'
  rw [div_eq_div_iff hne1 hne2]
  constructor <;> intro h
  · have hmul : (releaseFactor (channelBeta ℓ (√2 * a)) -
        2 * √2 * releaseFactor (channelBeta ℓ a)) * a ^ 3 = 0 := by linarith
    have := (mul_eq_zero.mp hmul).resolve_right hne2
    linarith
  · rw [h]; ring

/-! ### 3. Exact 2D and full 12D 3D spectral decomposition of the covalent square Hessian -/

/-- Exact 2D `(R, ρ)` Hessian identities at any covalent square equilibrium (`r_ep = a`,
`R = 2ρ = √2 a`, `V₁'(R)/R = V₁'(a)/a = -g`), where `A_a = V₁''(a)` and `A_R = V₁''(R)`:
1. `V_RR = A_R - (A_a - g) / 2`,
2. `V_ρρ = 4 V_RR` (exact `R ↔ 2ρ` square symmetry),
3. `V_Rρ = -(A_a + g)`,
4. `K_ρ = (1/2) V_ρρ = 2 V_RR`,
5. `κ_diag = V_RR - V_Rρ² / V_ρρ = (A_R - A_a)(A_R + g) / V_RR`,
6. Whenever `0 < g` and `A_a < -g < A_R`, `V_RR > 0`, `V_ρρ > 0`, `det H_2D > 0`, `κ_diag > 0`. -/
theorem covalent_square_hessian_2d_exact {A_a A_R g : ℝ} :
    let V_RR := A_R - (A_a - g) / 2
    let V_ρρ := 4 * A_R - 2 * (A_a - g)
    let V_Rρ := -(A_a + g)
    let K_ρ := V_ρρ / 2
    V_ρρ = 4 * V_RR ∧
    K_ρ = 2 * V_RR ∧
    V_RR * V_ρρ - V_Rρ ^ 2 = 4 * (A_R - A_a) * (A_R + g) ∧
    (0 < g → A_a < -g → -g < A_R →
      0 < V_RR ∧ 0 < V_ρρ ∧ 0 < V_RR * V_ρρ - V_Rρ ^ 2 ∧
      V_RR - V_Rρ ^ 2 / V_ρρ = (A_R - A_a) * (A_R + g) / V_RR ∧
      0 < V_RR - V_Rρ ^ 2 / V_ρρ) := by
  dsimp only
  refine ⟨by ring, by ring, by ring, fun hg h1 h2 => ?_⟩
  have hVRR : 0 < A_R - (A_a - g) / 2 := by linarith
  have hVρρ : 0 < 4 * A_R - 2 * (A_a - g) := by linarith
  have hdet : 0 < 4 * (A_R - A_a) * (A_R + g) := by
    have : 0 < A_R - A_a := by linarith
    have : 0 < A_R + g := by linarith
    positivity
  have hdet_eq : (A_R - (A_a - g) / 2) * (4 * A_R - 2 * (A_a - g)) - (-(A_a + g)) ^ 2 =
      4 * (A_R - A_a) * (A_R + g) := by ring
  have hkdiag : (A_R - (A_a - g) / 2) - (-(A_a + g)) ^ 2 / (4 * A_R - 2 * (A_a - g)) =
      (A_R - A_a) * (A_R + g) / (A_R - (A_a - g) / 2) := by
    have h4 : 4 * A_R - 2 * (A_a - g) = 4 * (A_R - (A_a - g) / 2) := by ring
    rw [h4]
    field_simp [hVRR.ne']
    ring
  refine ⟨hVRR, hVρρ, by linarith, hkdiag, ?_⟩
  rw [hkdiag]
  exact div_pos (by nlinarith) hVRR

/-- Pairwise second-variation quadratic form for two charges separated along unit vector `u`
with radial stiffness `A = u''(r)` and transverse stiffness `B = u'(r)/r`:
`q(Δ) = A (Δ · u)² + B (‖Δ‖² - (Δ · u)²)`. -/
def pairQuad (A B : ℝ) (u Δ : Fin 3 → ℝ) : ℝ :=
  let proj := u 0 * Δ 0 + u 1 * Δ 1 + u 2 * Δ 2
  let normSq := Δ 0 ^ 2 + Δ 1 ^ 2 + Δ 2 ^ 2
  A * proj ^ 2 + B * (normSq - proj ^ 2)

/-- Full 12-coordinate 3D Hessian quadratic form `vᵀ H v` (i.e. `2 δ²V`) of the four-charge
covalent square with protons at `(0, 0, ±a/√2)` and electrons at `(±a/√2, 0, 0)` at equilibrium
(`V₁'(R)/R = V₁'(a)/a = -g`). -/
noncomputable def squareHessianQuad12 (A_a A_R g : ℝ)
    (dp1 dp2 de1 de2 : Fin 3 → ℝ) : ℝ :=
  let B := -g
  let s := 1 / √2
  let u_pp : Fin 3 → ℝ := ![0, 0, 1]
  let u_ee : Fin 3 → ℝ := ![1, 0, 0]
  let u_11 : Fin 3 → ℝ := ![-s, 0, s]
  let u_12 : Fin 3 → ℝ := ![s, 0, s]
  let u_21 : Fin 3 → ℝ := ![-s, 0, -s]
  let u_22 : Fin 3 → ℝ := ![s, 0, -s]
  pairQuad A_R B u_pp (dp1 - dp2) +
  pairQuad A_R B u_ee (de1 - de2) -
  pairQuad A_a B u_11 (dp1 - de1) -
  pairQuad A_a B u_12 (dp1 - de2) -
  pairQuad A_a B u_21 (dp2 - de1) -
  pairQuad A_a B u_22 (dp2 - de2)

/-- Exact orthonormal 12D spectral decomposition of the full three-dimensional four-charge
covalent square Hessian:
- The 6 rigid-body modes (3 translations, 3 rotations) have eigenvalue `0` identically.
- The 6 non-rotational internal modes have exact closed-form eigenvalues:
  1. Out-of-plane symmetric bending: `λ_bend = 4 g`,
  2. Relative axial shift (`z`): `λ_shift_z = 2 (g - A_a)`,
  3. Relative transverse shift (`x`): `λ_shift_x = 2 (g - A_a)`,
  4. In-plane shear/tilt: `λ_shear = -2 (A_a + g)`,
  5. Symmetric square breathing: `λ_sym = 2 (A_R - A_a)`,
  6. Antisymmetric rhombus stretch: `λ_anti = 2 (A_R + g)`.
- Whenever `0 < g` and `A_a < -g < A_R`, ALL SIX internal 3D eigenvalues are strictly positive,
  establishing that the outer-well covalent square is a full three-dimensional local minimum. -/
theorem covalent_square_3d_hessian_spectral (A_a A_R g : ℝ) (dp1 dp2 de1 de2 : Fin 3 → ℝ) :
    -- 6 rigid-body orthonormal coordinates (all have eigenvalue 0)
    let Tx := (dp1 0 + dp2 0 + de1 0 + de2 0) / 2
    let Ty := (dp1 1 + dp2 1 + de1 1 + de2 1) / 2
    let Tz := (dp1 2 + dp2 2 + de1 2 + de2 2) / 2
    let Rx := (dp1 1 - dp2 1) / √2
    let Rz := (de1 1 - de2 1) / √2
    let Ry := (dp1 0 - dp2 0 - de1 2 + de2 2) / 2
    -- 6 internal orthonormal coordinates
    let q_bend := (dp1 1 + dp2 1 - de1 1 - de2 1) / 2
    let q_sz := (dp1 2 + dp2 2 - de1 2 - de2 2) / 2
    let q_sx := (dp1 0 + dp2 0 - de1 0 - de2 0) / 2
    let q_shear := (dp1 0 - dp2 0 + de1 2 - de2 2) / 2
    let q_sym := (dp1 2 - dp2 2 + de1 0 - de2 0) / 2
    let q_anti := (dp1 2 - dp2 2 - de1 0 + de2 0) / 2
    -- 1. Exact Parseval / orthonormality identity on ℝ¹²
    (Tx ^ 2 + Ty ^ 2 + Tz ^ 2 + Rx ^ 2 + Ry ^ 2 + Rz ^ 2 +
      q_bend ^ 2 + q_sz ^ 2 + q_sx ^ 2 + q_shear ^ 2 + q_sym ^ 2 + q_anti ^ 2 =
      (dp1 0 ^ 2 + dp1 1 ^ 2 + dp1 2 ^ 2) + (dp2 0 ^ 2 + dp2 1 ^ 2 + dp2 2 ^ 2) +
      (de1 0 ^ 2 + de1 1 ^ 2 + de1 2 ^ 2) + (de2 0 ^ 2 + de2 1 ^ 2 + de2 2 ^ 2)) ∧
    -- 2. Exact spectral decomposition of the full 12D Hessian quadratic form
    (squareHessianQuad12 A_a A_R g dp1 dp2 de1 de2 =
      (4 * g) * q_bend ^ 2 +
      (2 * (g - A_a)) * q_sz ^ 2 +
      (2 * (g - A_a)) * q_sx ^ 2 +
      (-2 * (A_a + g)) * q_shear ^ 2 +
      (2 * (A_R - A_a)) * q_sym ^ 2 +
      (2 * (A_R + g)) * q_anti ^ 2) ∧
    -- 3. Strict positivity of all 6 internal eigenvalues when 0 < g and A_a < -g < A_R
    (0 < g → A_a < -g → -g < A_R →
      0 < 4 * g ∧ 0 < 2 * (g - A_a) ∧ 0 < -2 * (A_a + g) ∧
      0 < 2 * (A_R - A_a) ∧ 0 < 2 * (A_R + g)) := by
  have hs2 : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, sqrt_two_sq]
  have hs2' : √2 ^ 2 = 2 := sqrt_two_sq
  refine ⟨?_, ?_, fun hg h1 h2 => ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩
  · field_simp [sqrt_two_ne_zero]
    nlinarith [hs2']
  · unfold squareHessianQuad12 pairQuad
    simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hsq_inv : (1 / √2 : ℝ) * (1 / √2) = 1 / 2 := by
      rw [← pow_two]; exact hs2
    -- Eliminate `1 / √2` squares purely by `ring` after substituting `(1/√2)^2 = 1/2`
    linear_combination
      (2 * (A_a + g) * ((dp1 0 - de1 0) * (dp1 2 - de1 2) - (dp1 0 - de2 0) * (dp1 2 - de2 2)
        - (dp2 0 - de1 0) * (dp2 2 - de1 2) + (dp2 0 - de2 0) * (dp2 2 - de2 2))
       - (A_a + g) * ((dp1 0 - de1 0) ^ 2 + (dp1 2 - de1 2) ^ 2
        + (dp1 0 - de2 0) ^ 2 + (dp1 2 - de2 2) ^ 2
        + (dp2 0 - de1 0) ^ 2 + (dp2 2 - de1 2) ^ 2
        + (dp2 0 - de2 0) ^ 2 + (dp2 2 - de2 2) ^ 2)) * hs2

/-- Exact 6-coordinate electron-only Hessian at fixed protons (`dp1 = dp2 = 0`):
splits orthogonally into 1 zero `z`-rotation mode plus 5 strictly positive electron modes:
- out-of-plane symmetric bending: `2 g`,
- symmetric axial shift (`z`): `g - A_a`,
- symmetric transverse shift (`x`): `g - A_a`,
- antisymmetric axial tilt: `-(A_a + g)`,
- radial breathing (`K_ρ`): `2 A_R - A_a + g`. -/
theorem covalent_square_fixed_proton_hessian (A_a A_R g : ℝ) (de1 de2 : Fin 3 → ℝ) :
    let rz := (de1 1 - de2 1) / √2
    let ebend := (de1 1 + de2 1) / √2
    let esz := (de1 2 + de2 2) / √2
    let esx := (de1 0 + de2 0) / √2
    let etilt := (de1 2 - de2 2) / √2
    let erad := (de1 0 - de2 0) / √2
    (rz ^ 2 + ebend ^ 2 + esz ^ 2 + esx ^ 2 + etilt ^ 2 + erad ^ 2 =
      (de1 0 ^ 2 + de1 1 ^ 2 + de1 2 ^ 2) + (de2 0 ^ 2 + de2 1 ^ 2 + de2 2 ^ 2)) ∧
    (squareHessianQuad12 A_a A_R g 0 0 de1 de2 =
      (2 * g) * ebend ^ 2 +
      (g - A_a) * esz ^ 2 +
      (g - A_a) * esx ^ 2 +
      (-(A_a + g)) * etilt ^ 2 +
      (2 * A_R - A_a + g) * erad ^ 2) := by
  have hspec := covalent_square_3d_hessian_spectral A_a A_R g 0 0 de1 de2
  have hs2' : √2 ^ 2 = 2 := sqrt_two_sq
  constructor
  · simp only [div_pow, hs2']
    ring
  · rw [hspec.2.1]
    simp only [Pi.zero_apply, div_pow, hs2']
    ring

end DoubleSpacetimeTheory
