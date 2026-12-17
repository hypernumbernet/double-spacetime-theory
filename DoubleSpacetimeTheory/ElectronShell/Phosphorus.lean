import DoubleSpacetimeTheory.ElectronShell.Silicon
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Real

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# The phosphorus atom in DST

Certificates for `papers/atoms/dst-015phosphorus.tex`: the `³¹P` mass, `Z = 15` scale bounds,
the odd `D_{13h}` cage inside the null surface, the Dirac `1s` residual, sixteen-body recoil,
and the Curie appendage `15` (neutral `⁴S`) then `27/2` (`P⁻`).
-/

namespace DoubleSpacetimeTheory

/-! ### Mass of `³¹P` -/

/-- NIST total electronic binding `∑_{j=1}^{15} I_j = 9305.78962 eV`. -/
noncomputable abbrev pTotalBindEv : ℝ := 9305.78962

noncomputable abbrev pM31 : ℝ :=
  30.9737619977 * uAmu - 15 * me + pTotalBindEv * eCharge / cLight ^ 2

noncomputable abbrev pEta31 : ℝ := 1 / (1 + me / pM31)
noncomputable abbrev pHa31 : ℝ := hartree * pEta31
noncomputable abbrev pRy31 : ℝ := rydberg * pEta31

lemma pMassRatio31_bounds :
    (56446.70 : ℝ) < pM31 / me ∧ pM31 / me < 56446.76 ∧
      (0.999982284 : ℝ) < pEta31 ∧ pEta31 < 0.999982285 := by
  norm_num [pM31, pEta31, pTotalBindEv, uAmu, me, eCharge, cLight]

lemma pHa31_bounds : (27.21090 : ℝ) < pHa31 ∧ pHa31 < 27.21091 := by
  norm_num [pHa31, hartree, pEta31, pM31, pTotalBindEv, me, cLight, alpha, eCharge, uAmu]

lemma pRy31_bounds : (13.60545 : ℝ) < pRy31 ∧ pRy31 < 13.60546 := by
  norm_num [pRy31, rydberg, hartree, pEta31, pM31, pTotalBindEv, me, cLight, alpha, eCharge, uAmu]

/-! ### Scale bounds -/

/-- `15³ = 3375` amplifies hydrogen by `3375`, `Al`-like `Si¹³⁺` by `3375/2744 ≈ 1.2300`,
and `N⁶⁺` by `3375/343 ≈ 9.8397`. -/
theorem phosphorus_ion_shift_coefficients :
    ionShiftStatement (15 : ℚ) ∧
      (15 : ℚ) ^ 3 = 3375 ∧
      (15 : ℚ) ^ 3 / 14 ^ 3 = 3375 / 2744 ∧
      (15 : ℚ) ^ 3 / 7 ^ 3 = 3375 / 343 ∧
      (1.2299 : ℚ) < (15 : ℚ) ^ 3 / 14 ^ 3 ∧ (15 : ℚ) ^ 3 / 14 ^ 3 < 1.2301 ∧
      (9.8396 : ℚ) < (15 : ℚ) ^ 3 / 7 ^ 3 ∧ (15 : ℚ) ^ 3 / 7 ^ 3 < 9.8398 := by
  exact ⟨ionShiftRatios (15 : ℚ) (by norm_num), by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- No common rescaling of the Rydberg energy absorbs the `(n, ℓ)`-dependent shift of `P¹⁴⁺`. -/
theorem phosphorus_ion_no_common_rescaling {lam ε : ℝ} (hlam : lam ≠ 0) :
    ¬ (-(225 : ℝ) * (1 + ε) = -225 + 27000 * lam ∧
       -(225 / 4 : ℝ) * (1 + ε) = -(225 / 4) + 3375 * lam ∧
       -(225 / 4 : ℝ) * (1 + ε) = -(225 / 4) + (3375 / 3 : ℝ) * lam) := by
  rintro ⟨_, h2s, h2p⟩
  exact hlam (by linarith)

/-- Table scale at `ℓ_C`: about `2680.6 eV` and `223.38 eV`. -/
theorem phosphorus_ion_scale_exclusion_brackets :
    let dE1s_lC : ℝ := 8 * 3375 * pRy31 * (alpha * pEta31)
    let dE2s2p_lC : ℝ := (2 / 3 : ℝ) * 3375 * pRy31 * (alpha * pEta31)
    2680.4 < dE1s_lC ∧ dE1s_lC < 2680.8 ∧
      223.36 < dE2s2p_lC ∧ dE2s2p_lC < 223.41 := by
  norm_num [pRy31, rydberg, hartree, pEta31, pM31, pTotalBindEv, me, cLight, alpha, eCharge, uAmu]

/-! ### Odd cage `D_{13h}` sits inside the null surface -/

/-- Fifteen vertices: one polar pair, twenty-six to the opposite pole class, and six equatorial
steps on each of thirteen meridians. `1 + 26 + 13 * 6 = 105 = C(15, 2)`. The shortest chord is
`2 sin(π/13)` times the cage radius `1.09995 a₀`, and `sin x < x` puts it inside `r_null`. -/
theorem phosphorus_d13h_inside_null :
    1 + 26 + 13 * 6 = 105 ∧
      Nat.choose 15 2 = 105 ∧
      2 * Real.sin (π / 13) * 1.09995 < 0.54574 ∧
      2 * Real.sin (π / 13) * 1.09995 <
        1 / Real.sinh (π / (2 * Real.sqrt 2)) ^ 2 := by
  have hpi : π < (3.141593 : ℝ) := pi_lt_d6
  have hsin : Real.sin (π / 13) < π / 13 := Real.sin_lt (by positivity)
  have hlin : 2 * (π / 13) * 1.09995 < 0.54574 := by nlinarith [hpi]
  have hchord : 2 * Real.sin (π / 13) * 1.09995 < 0.54574 := by
    have hpos : (0 : ℝ) < 2 * 1.09995 := by norm_num
    have hmul : 2 * Real.sin (π / 13) * 1.09995 < 2 * (π / 13) * 1.09995 := by
      have hsin2 : 2 * Real.sin (π / 13) < 2 * (π / 13) := by linarith [hsin]
      nlinarith [hsin2]
    linarith [hmul, hlin]
  have hr := fluorine_null_surface_and_lQ_brackets.1
  exact ⟨by norm_num, by decide, hchord, lt_trans hchord hr⟩

/-! ### Dirac `1s` of `³¹P¹⁴⁺` -/

noncomputable def pDiracBind (η : ℝ) (n : ℕ) (j : ℝ) : ℝ :=
  (me * η * cLight ^ 2 / eCharge) *
    (1 - 1 / Real.sqrt (1 + (15 * alpha / ((n : ℝ) - j - 1 / 2 +
      Real.sqrt ((j + 1 / 2) ^ 2 - (15 * alpha) ^ 2))) ^ 2))

theorem phosphorus_nist_i15_literal : nist_P_I15 = 3069.842145 := by
  rfl

/-- `B_{1,1/2}^D ∈ (3070.44, 3070.47) eV`, about `0.61 eV` above `nist_P_I15`. -/
theorem phosphorus_ion_dirac_1s_brackets :
    let B1s : ℝ := pDiracBind pEta31 1 (1 / 2)
    3070.44 < B1s ∧ B1s < 3070.47 ∧
      0.59 < B1s - 3069.842145 ∧ B1s - 3069.842145 < 0.63 := by
  dsimp only
  have hmc2_lo : (510989.89 : ℝ) < me * pEta31 * cLight ^ 2 / eCharge := by
    norm_num [me, pEta31, pM31, pTotalBindEv, cLight, eCharge, uAmu]
  have hmc2_hi : me * pEta31 * cLight ^ 2 / eCharge < (510989.91 : ℝ) := by
    norm_num [me, pEta31, pM31, pTotalBindEv, cLight, eCharge, uAmu]
  have hza2_lo : (0.01198155 : ℝ) < (15 * alpha) ^ 2 := by norm_num [alpha]
  have hza2_hi : (15 * alpha) ^ 2 < (0.01198156 : ℝ) := by norm_num [alpha]
  have hg1_lo : (0.99399116 : ℝ) < Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (15 * alpha) ^ 2) := by
    rw [lt_sqrt (by norm_num)]; linarith only [hza2_hi]
  have hg1_hi : Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (15 * alpha) ^ 2) < (0.99399118 : ℝ) := by
    rw [sqrt_lt' (by norm_num)]; linarith only [hza2_lo]
  have h1s_id : pDiracBind pEta31 1 (1 / 2) =
      (me * pEta31 * cLight ^ 2 / eCharge) *
        (1 - Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (15 * alpha) ^ 2)) := by
    unfold pDiracBind
    set g1 := Real.sqrt ((1 / 2 + 1 / 2 : ℝ) ^ 2 - (15 * alpha) ^ 2)
    have hg1_pos : 0 < g1 := lt_trans (by norm_num) hg1_lo
    have hg1_sq : g1 ^ 2 = 1 - (15 * alpha) ^ 2 := by
      dsimp [g1]; rw [Real.sq_sqrt (by linarith only [hza2_hi])]; ring
    have hdenom : (1 : ℝ) - 1 / 2 - 1 / 2 + g1 = g1 := by ring
    have hrad : 1 + (15 * alpha / g1) ^ 2 = (1 / g1) ^ 2 := by
      field_simp [hg1_pos.ne']; linarith only [hg1_sq]
    have hsq : Real.sqrt (1 + (15 * alpha / g1) ^ 2) = 1 / g1 := by
      rw [hrad, Real.sqrt_sq (by positivity)]
    have hsimp : 1 / (1 / g1) = g1 := by field_simp [hg1_pos.ne']
    simp only [Nat.cast_one]; rw [hdenom, hsq, hsimp]
  have hB_lo : (3070.44 : ℝ) < pDiracBind pEta31 1 (1 / 2) := by
    rw [h1s_id]; nlinarith only [hmc2_lo, hg1_hi]
  have hB_hi : pDiracBind pEta31 1 (1 / 2) < (3070.47 : ℝ) := by
    rw [h1s_id]; nlinarith only [hmc2_hi, hg1_lo]
  exact ⟨hB_lo, hB_hi, by linarith only [hB_lo], by linarith only [hB_hi]⟩

/-! ### Recoil and the Curie appendage -/

theorem phosphorus_neutral_cm_kinetic {M m : ℝ} (hM : 0 < M) (hm : 0 < m)
    (P : Fin 3 → ℝ) (p : Fin 15 → Fin 3 → ℝ) :
    Nat.choose 15 2 = 105 ∧
      (let Mtot := M + (15 : ℝ) * m
       let μ := m * M / (m + M)
       let pR : Fin 3 → ℝ := fun k => (M / Mtot) * P k - ∑ i : Fin 15, p i k
       let px : Fin 15 → Fin 3 → ℝ := fun i k => (m / Mtot) * P k + p i k
       (∑ k : Fin 3, pR k ^ 2) / (2 * M) +
         (∑ i : Fin 15, ∑ k : Fin 3, px i k ^ 2) / (2 * m) =
       (∑ k : Fin 3, P k ^ 2) / (2 * Mtot) +
         (∑ i : Fin 15, ∑ k : Fin 3, p i k ^ 2) / (2 * μ) +
         (∑ i : Fin 15, ∑ j : Fin 15, if i < j then ∑ k : Fin 3, p i k * p j k else 0) / M) := by
  exact ⟨by decide, by simpa using fluorine_n_body_cm_kinetic (N := 15) hM hm P p⟩

theorem phosphorus_anion_cm_kinetic {M m : ℝ} (hM : 0 < M) (hm : 0 < m)
    (P : Fin 3 → ℝ) (p : Fin 16 → Fin 3 → ℝ) :
    Nat.choose 16 2 = 120 ∧
      (let Mtot := M + (16 : ℝ) * m
       let μ := m * M / (m + M)
       let pR : Fin 3 → ℝ := fun k => (M / Mtot) * P k - ∑ i : Fin 16, p i k
       let px : Fin 16 → Fin 3 → ℝ := fun i k => (m / Mtot) * P k + p i k
       (∑ k : Fin 3, pR k ^ 2) / (2 * M) +
         (∑ i : Fin 16, ∑ k : Fin 3, px i k ^ 2) / (2 * m) =
       (∑ k : Fin 3, P k ^ 2) / (2 * Mtot) +
         (∑ i : Fin 16, ∑ k : Fin 3, p i k ^ 2) / (2 * μ) +
         (∑ i : Fin 16, ∑ j : Fin 16, if i < j then ∑ k : Fin 3, p i k * p j k else 0) / M) := by
  exact ⟨by decide, by simpa using fluorine_n_body_cm_kinetic (N := 16) hM hm P p⟩

/-- Neutral `⁴S₃/₂` carries moment `15`. `P⁻` `³P₂` carries `27/2`, the same rung as `³P₂`. -/
theorem phosphorus_curie_append :
    (landeG 0 (3 / 2) (3 / 2)) ^ 2 * ((3 / 2 : ℚ) * (5 / 2)) = 15 ∧
      (landeG 1 1 2) ^ 2 * ((2 : ℚ) * 3) = 27 / 2 := by
  unfold landeG
  norm_num

end DoubleSpacetimeTheory
