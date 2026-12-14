import DoubleSpacetimeTheory.ElectronShell.SodiumResponse
import DoubleSpacetimeTheory.ElectronShell.NeonBonding
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

open Real
open scoped Real

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Sodium (`Z = 11`): `Na₂`/`Na₂⁺` Bonding, Ionic Halides, BCC Metallic Sodium, and Bosonic `²³Na`

This module formalizes Sections 7 and 8 of `papers/atoms/dst-011sodium.tex`:

1. **Core–valence overlap separation in `Na₂` and `Na₂⁺` (Eq. 27):**
   - Exact closed-form two-center `3s` Slater overlap integral
     `S_{3s}(x) = (1 + x + 7/15 x² + 2/15 x³ + 2/75 x⁴ + 1/225 x⁵ + 1/1575 x⁶) e^{-x}`.
   - At `R_e(Na₂) = 3.0789 Å = 5.8183 a₀` (`a = 171/16`, `b = 4.06506`, `c = 3.38484`,
     `ζ_{3s} = 0.87`): `S_{1s} ≈ 1.335 × 10⁻²⁴`, `S_{2s} ≈ 4.652 × 10⁻⁷`,
     `S_{2pσ} ≈ 3.065 × 10⁻⁵ < 3.1 × 10⁻⁵`, `S_{2pπ} ≈ 1.918 × 10⁻⁶`, and
     `S_{3s} ≈ 0.4957` (`S_{3s} / S_{2pσ} > 16000`).
   - At `R_e(Na₂⁺) = 3.598 Å = 6.7992 a₀`: `S_{3s} ≈ 0.3855`.
2. **Dimer spectroscopy (Table 9) and ionic harpoon crossovers:**
   - Formal bond orders `1` (`Na₂`) and `1/2` (`Na₂⁺`); rigid-rotor constants
     `B_e(²³Na₂) = 0.15470 cm⁻¹`, `B_e(²³Na₂⁺) = 0.11328 cm⁻¹`;
   - `D_e(Na₂) = 0.7466 eV`, `ZPE = 79.38 cm⁻¹ = 9.84 meV`, `D_0 = 0.7368 eV`; stronger
     one-electron bond `D_e(Na₂⁺) = 0.985 > 0.7466 eV` and adiabatic IP `4.89 < 5.139 eV`;
   - Ionic–covalent harpoon crossings and dipole ionicity for `NaH` (`3.284 Å > 1.8874 Å`,
     `70.6%`), `NaF` (`8.286 Å > 1.92595 Å`, `88.2%`), and `NaCl` (`9.434 Å > 2.3608 Å`, `79.4%`).
3. **Zero-parameter BCC metallic sodium equilibria (Table 10):**
   - Unique strictly convex Ashcroft empty-core minima (`∃! r_s`, `E' = 0`, `E'' > 0`) for BOTH
     zero-parameter `Na⁺` RHF core diameters:
     - `r_c^{(10)} = 1.6049 a₀`: `r_s* ∈ [3.770, 3.773]`, `a_BCC* ≈ 4.053 Å`,
       `E_coh* ≈ 1.592 eV`, `B_0* ≈ 8.79 GPa`, `E_F* ≈ 3.52 eV`;
     - `r_c^{(2p)} = 1.8130 a₀`: `r_s* ∈ [4.120, 4.124]`, `a_BCC* ≈ 4.430 Å`,
       `E_coh* ≈ 1.119 eV` (within `0.6%` of `1.113 eV`), `B_0* ≈ 6.34 GPa`, `E_F* ≈ 2.95 eV`;
   - Both zero-parameter equilibria strictly bracket every observed BCC sodium property.
4. **BCC sodium Fermi sea (`298 K` and `5 K`), ten-level energy hierarchy, composite bosonic
   `²³Na` statistics (`5:3` `²³Na₂` alternation), and Table 11 27-decade length hierarchy.**
-/

namespace DoubleSpacetimeTheory

/-! ### 1. Exact two-center `3s` Slater overlap and `Na₂` / `Na₂⁺` core–valence separation -/

/-- Exact closed-form two-center `3s` Slater overlap integral:
`S_{3s}(x) = (1 + x + 7/15 x² + 2/15 x³ + 2/75 x⁴ + 1/225 x⁵ + 1/1575 x⁶) e^{-x}`
for normalized `3s` Slater orbitals `R_{3s}(r) ∝ r² e^{-ζ r}` with `x = ζ R`. -/
noncomputable def overlap3s (x : ℝ) : ℝ :=
  (1 + x + (7 / 15 : ℝ) * x ^ 2 + (2 / 15 : ℝ) * x ^ 3 +
    (2 / 75 : ℝ) * x ^ 4 + (1 / 225 : ℝ) * x ^ 5 + (1 / 1575 : ℝ) * x ^ 6) * Real.exp (-x)

theorem overlap3s_zero : overlap3s 0 = 1 := by
  unfold overlap3s; norm_num

/-- **Eq. (27) exact two-center Slater overlaps in `Na₂` (`R_e = 3.0789 Å`) and `Na₂⁺`
(`R_e = 3.598 Å`):**
Every closed-shell core overlap (`1s, 2s, 2pσ, 2pπ`) is suppressed below `3.1 × 10⁻⁵`, whereas
the diffuse `3s` valence overlap `S_{3s}(Na₂) ∈ (0.4956, 0.4959)` exceeds `S_{2pσ}` by more
than a factor of `16,000`, and `S_{3s}(Na₂⁺) ∈ (0.3853, 0.3856)`. -/
theorem sodium_Na2_and_Na2plus_overlaps :
    let R1_a0 : ℝ := 3.0789e-10 / a0
    let R2_a0 : ℝ := 3.598e-10 / a0
    let x1s : ℝ := (171 / 16 : ℝ) * R1_a0
    let x2s : ℝ := 4.06506 * R1_a0
    let x2p : ℝ := 3.38484 * R1_a0
    let x3s : ℝ := 0.87 * R1_a0
    let x3sp : ℝ := 0.87 * R2_a0
    5.8182 < R1_a0 ∧ R1_a0 < 5.8184 ∧
      6.7991 < R2_a0 ∧ R2_a0 < 6.7994 ∧
      1.33e-24 < overlap1s x1s ∧ overlap1s x1s < 1.34e-24 ∧
      4.64e-7 < overlap2s x2s ∧ overlap2s x2s < 4.66e-7 ∧
      3.06e-5 < overlap2pSig x2p ∧ overlap2pSig x2p < 3.07e-5 ∧
      overlap2pSig x2p < 3.1e-5 ∧
      1.91e-6 < overlap2pPi x2p ∧ overlap2pPi x2p < 1.93e-6 ∧
      0.4956 < overlap3s x3s ∧ overlap3s x3s < 0.4959 ∧
      (16000 : ℝ) < overlap3s x3s / overlap2pSig x2p ∧
      0.3853 < overlap3s x3sp ∧ overlap3s x3sp < 0.3856 := by
  dsimp only
  set R1 : ℝ := 3.0789e-10 / a0
  set R2 : ℝ := 3.598e-10 / a0
  set x1s : ℝ := (171 / 16 : ℝ) * R1
  set x2s : ℝ := 4.06506 * R1
  set x2p : ℝ := 3.38484 * R1
  set x3s : ℝ := 0.87 * R1
  set x3sp : ℝ := 0.87 * R2
  have hR1_lo : (5.81827 : ℝ) < R1 := by norm_num [R1, a0, hbar, me, cLight, alpha]
  have hR1_hi : R1 < (5.81829 : ℝ) := by norm_num [R1, a0, hbar, me, cLight, alpha]
  have hR2_lo : (6.79922 : ℝ) < R2 := by norm_num [R2, a0, hbar, me, cLight, alpha]
  have hR2_hi : R2 < (6.79925 : ℝ) := by norm_num [R2, a0, hbar, me, cLight, alpha]
  have hx1s_lo : (62.1827 : ℝ) < x1s := by dsimp [x1s]; linarith only [hR1_lo]
  have hx1s_hi : x1s < (62.1830 : ℝ) := by dsimp [x1s]; linarith only [hR1_hi]
  have hx2s_lo : (23.6516 : ℝ) < x2s := by dsimp [x2s]; linarith only [hR1_lo]
  have hx2s_hi : x2s < (23.6518 : ℝ) := by dsimp [x2s]; linarith only [hR1_hi]
  have hx2p_lo : (19.6939 : ℝ) < x2p := by dsimp [x2p]; linarith only [hR1_lo]
  have hx2p_hi : x2p < (19.6940 : ℝ) := by dsimp [x2p]; linarith only [hR1_hi]
  have hx3s_lo : (5.06189 : ℝ) < x3s := by dsimp [x3s]; linarith only [hR1_lo]
  have hx3s_hi : x3s < (5.06192 : ℝ) := by dsimp [x3s]; linarith only [hR1_hi]
  have hx3sp_lo : (5.91532 : ℝ) < x3sp := by dsimp [x3sp]; linarith only [hR2_lo]
  have hx3sp_hi : x3sp < (5.91535 : ℝ) := by dsimp [x3sp]; linarith only [hR2_hi]
  -- 1s overlap (x1s ≈ 62.18284)
  have hr1s_lo : (1.2004 : ℝ) < Real.exp (0.1827 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.1827) 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have hr1s_hi : Real.exp (0.1830 : ℝ) < (1.2009 : ℝ) := by
    have h := Real.exp_bound (x := (0.1830 : ℝ)) (n := 6) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num at h1; linarith
  have hexp1s_lo : (1.0128e27 : ℝ) < Real.exp x1s :=
    lt_exp_of_decomp 62 (by linarith only [hx1s_lo]) (by norm_num) hr1s_lo (by norm_num)
  have hexp1s_hi : Real.exp x1s < (1.0135e27 : ℝ) :=
    exp_lt_of_decomp 62 (by linarith only [hx1s_hi]) hr1s_hi (by norm_num)
  have h1s_lo : (1.33e-24 : ℝ) < overlap1s x1s := by
    unfold overlap1s
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos x1s)]
    nlinarith only [hx1s_lo, hexp1s_hi]
  have h1s_hi : overlap1s x1s < (1.34e-24 : ℝ) := by
    unfold overlap1s
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos x1s)]
    nlinarith only [hx1s_lo, hx1s_hi, hexp1s_lo]
  -- 2s overlap (x2s ≈ 23.65165)
  have hr2s_lo : (1.9185 : ℝ) < Real.exp (0.6516 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.6516) 8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have hr2s_hi : Real.exp (0.6518 : ℝ) < (1.9191 : ℝ) := by
    have h := Real.exp_bound (x := (0.6518 : ℝ)) (n := 8) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num at h1; linarith
  have hexp2s_lo : (1.8693e10 : ℝ) < Real.exp x2s :=
    lt_exp_of_decomp 23 (by linarith only [hx2s_lo]) (by norm_num) hr2s_lo (by norm_num)
  have hexp2s_hi : Real.exp x2s < (1.8703e10 : ℝ) :=
    exp_lt_of_decomp 23 (by linarith only [hx2s_hi]) hr2s_hi (by norm_num)
  have h2s2_lo : (559.39 : ℝ) < x2s ^ 2 := by nlinarith only [hx2s_lo]
  have h2s2_hi : x2s ^ 2 < (559.42 : ℝ) := by nlinarith only [hx2s_lo, hx2s_hi]
  have h2s3_lo : (13230 : ℝ) < x2s ^ 3 :=
    lt_trans (by norm_num) (pow_lt_pow_left₀ hx2s_lo (by norm_num) (by norm_num))
  have h2s3_hi : x2s ^ 3 < (13232 : ℝ) :=
    lt_trans (pow_lt_pow_left₀ hx2s_hi (lt_trans (by norm_num) hx2s_lo).le (by norm_num)) (by norm_num)
  have h2s4_eq : x2s ^ 4 = (x2s ^ 2) ^ 2 := by ring
  have h2s4_lo : (312917 : ℝ) < x2s ^ 4 := by
    rw [h2s4_eq]; exact lt_trans (by norm_num) (pow_lt_pow_left₀ h2s2_lo (by norm_num) (by norm_num))
  have h2s4_hi : x2s ^ 4 < (312951 : ℝ) := by
    rw [h2s4_eq]
    exact lt_trans (pow_lt_pow_left₀ h2s2_hi (sq_nonneg x2s) (by norm_num)) (by norm_num)
  have h2s_lo : (4.64e-7 : ℝ) < overlap2s x2s := by
    unfold overlap2s
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos x2s)]
    have hp : (8696 : ℝ) < 1 + x2s + (4 / 9 : ℝ) * x2s ^ 2 + (1 / 9 : ℝ) * x2s ^ 3 +
        (1 / 45 : ℝ) * x2s ^ 4 := by linarith only [hx2s_lo, h2s2_lo, h2s3_lo, h2s4_lo]
    nlinarith only [hp, hexp2s_hi]
  have h2s_hi : overlap2s x2s < (4.66e-7 : ℝ) := by
    unfold overlap2s
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos x2s)]
    have hp : 1 + x2s + (4 / 9 : ℝ) * x2s ^ 2 + (1 / 9 : ℝ) * x2s ^ 3 +
        (1 / 45 : ℝ) * x2s ^ 4 < (8699 : ℝ) := by linarith only [hx2s_hi, h2s2_hi, h2s3_hi, h2s4_hi]
    nlinarith only [hp, hexp2s_lo]
  -- 2p_sig and 2p_pi overlaps (x2p ≈ 19.69394)
  have hr2p_lo : (2.0014 : ℝ) < Real.exp (0.6939 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.6939) 8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have hr2p_hi : Real.exp (0.6940 : ℝ) < (2.0018 : ℝ) := by
    have h := Real.exp_bound (x := (0.6940 : ℝ)) (n := 8) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num at h1; linarith
  have hexp2p_lo : (3.5719e8 : ℝ) < Real.exp x2p :=
    lt_exp_of_decomp 19 (by linarith only [hx2p_lo]) (by norm_num) hr2p_lo (by norm_num)
  have hexp2p_hi : Real.exp x2p < (3.5731e8 : ℝ) :=
    exp_lt_of_decomp 19 (by linarith only [hx2p_hi]) hr2p_hi (by norm_num)
  have h2p2_lo : (387.84 : ℝ) < x2p ^ 2 := by nlinarith only [hx2p_lo]
  have h2p2_hi : x2p ^ 2 < (387.86 : ℝ) := by nlinarith only [hx2p_lo, hx2p_hi]
  have h2p3_lo : (7638.0 : ℝ) < x2p ^ 3 := by nlinarith only [hx2p_lo, h2p2_lo]
  have h2p3_hi : x2p ^ 3 < (7638.7 : ℝ) := by nlinarith only [hx2p_lo, hx2p_hi, h2p2_lo, h2p2_hi]
  have h2p4_eq : x2p ^ 4 = (x2p ^ 2) ^ 2 := by ring
  have h2p4_lo : (150419 : ℝ) < x2p ^ 4 := by
    rw [h2p4_eq]; exact lt_trans (by norm_num) (pow_lt_pow_left₀ h2p2_lo (by norm_num) (by norm_num))
  have h2p4_hi : x2p ^ 4 < (150436 : ℝ) := by
    rw [h2p4_eq]
    exact lt_trans (pow_lt_pow_left₀ h2p2_hi (sq_nonneg x2p) (by norm_num)) (by norm_num)
  have h2ps_lo : (3.06e-5 : ℝ) < overlap2pSig x2p := by
    unfold overlap2pSig
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos x2p)]
    have hp : (10947 : ℝ) < -1 - x2p - (1 / 5 : ℝ) * x2p ^ 2 + (2 / 15 : ℝ) * x2p ^ 3 +
        (1 / 15 : ℝ) * x2p ^ 4 := by linarith only [hx2p_hi, h2p2_hi, h2p3_lo, h2p4_lo]
    nlinarith only [hp, hexp2p_hi]
  have h2ps_hi : overlap2pSig x2p < (3.07e-5 : ℝ) := by
    unfold overlap2pSig
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos x2p)]
    have hp : -1 - x2p - (1 / 5 : ℝ) * x2p ^ 2 + (2 / 15 : ℝ) * x2p ^ 3 +
        (1 / 15 : ℝ) * x2p ^ 4 < (10950 : ℝ) := by linarith only [hx2p_lo, h2p2_lo, h2p3_hi, h2p4_hi]
    nlinarith only [hp, hexp2p_lo]
  have h2pp_lo : (1.91e-6 : ℝ) < overlap2pPi x2p := by
    unfold overlap2pPi
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos x2p)]
    have hp : (684.9 : ℝ) < 1 + x2p + (2 / 5 : ℝ) * x2p ^ 2 + (1 / 15 : ℝ) * x2p ^ 3 := by
      linarith only [hx2p_lo, h2p2_lo, h2p3_lo]
    nlinarith only [hp, hexp2p_hi]
  have h2pp_hi : overlap2pPi x2p < (1.93e-6 : ℝ) := by
    unfold overlap2pPi
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos x2p)]
    have hp : 1 + x2p + (2 / 5 : ℝ) * x2p ^ 2 + (1 / 15 : ℝ) * x2p ^ 3 < (685.2 : ℝ) := by
      linarith only [hx2p_hi, h2p2_hi, h2p3_hi]
    nlinarith only [hp, hexp2p_lo]
  -- 3s overlap at Na₂ (x3s ≈ 5.06190)
  have hr3s_lo : (1.06384 : ℝ) < Real.exp (0.06189 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.06189) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have hr3s_hi : Real.exp (0.06192 : ℝ) < (1.06388 : ℝ) := by
    have h := Real.exp_bound (x := (0.06192 : ℝ)) (n := 5) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num at h1; linarith
  have hexp3s_lo : (157.88 : ℝ) < Real.exp x3s :=
    lt_exp_of_decomp 5 (by linarith only [hx3s_lo]) (by norm_num) hr3s_lo (by norm_num)
  have hexp3s_hi : Real.exp x3s < (157.91 : ℝ) :=
    exp_lt_of_decomp 5 (by linarith only [hx3s_hi]) hr3s_hi (by norm_num)
  have h3s2_lo : (25.622 : ℝ) < x3s ^ 2 := by nlinarith only [hx3s_lo]
  have h3s2_hi : x3s ^ 2 < (25.624 : ℝ) := by nlinarith only [hx3s_lo, hx3s_hi]
  have hx3s_nn : (0 : ℝ) ≤ x3s := (lt_trans (by norm_num) hx3s_lo).le
  have h3s3_lo : (129.69 : ℝ) < x3s ^ 3 :=
    lt_trans (by norm_num) (pow_lt_pow_left₀ hx3s_lo (by norm_num) (by norm_num))
  have h3s3_hi : x3s ^ 3 < (129.71 : ℝ) :=
    lt_trans (pow_lt_pow_left₀ hx3s_hi hx3s_nn (by norm_num)) (by norm_num)
  have h3s4_lo : (656.48 : ℝ) < x3s ^ 4 :=
    lt_trans (by norm_num) (pow_lt_pow_left₀ hx3s_lo (by norm_num) (by norm_num))
  have h3s4_hi : x3s ^ 4 < (656.59 : ℝ) :=
    lt_trans (pow_lt_pow_left₀ hx3s_hi hx3s_nn (by norm_num)) (by norm_num)
  have h3s5_lo : (3323.0 : ℝ) < x3s ^ 5 :=
    lt_trans (by norm_num) (pow_lt_pow_left₀ hx3s_lo (by norm_num) (by norm_num))
  have h3s5_hi : x3s ^ 5 < (3323.7 : ℝ) :=
    lt_trans (pow_lt_pow_left₀ hx3s_hi hx3s_nn (by norm_num)) (by norm_num)
  have h3s6_lo : (16820 : ℝ) < x3s ^ 6 :=
    lt_trans (by norm_num) (pow_lt_pow_left₀ hx3s_lo (by norm_num) (by norm_num))
  have h3s6_hi : x3s ^ 6 < (16825 : ℝ) :=
    lt_trans (pow_lt_pow_left₀ hx3s_hi hx3s_nn (by norm_num)) (by norm_num)
  have h3s_lo : (0.4956 : ℝ) < overlap3s x3s := by
    unfold overlap3s
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos x3s)]
    have hp : (78.26 : ℝ) < 1 + x3s + (7 / 15 : ℝ) * x3s ^ 2 + (2 / 15 : ℝ) * x3s ^ 3 +
        (2 / 75 : ℝ) * x3s ^ 4 + (1 / 225 : ℝ) * x3s ^ 5 + (1 / 1575 : ℝ) * x3s ^ 6 := by
      linarith only [hx3s_lo, h3s2_lo, h3s3_lo, h3s4_lo, h3s5_lo, h3s6_lo]
    nlinarith only [hp, hexp3s_hi]
  have h3s_hi : overlap3s x3s < (0.4959 : ℝ) := by
    unfold overlap3s
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos x3s)]
    have hp : 1 + x3s + (7 / 15 : ℝ) * x3s ^ 2 + (2 / 15 : ℝ) * x3s ^ 3 +
        (2 / 75 : ℝ) * x3s ^ 4 + (1 / 225 : ℝ) * x3s ^ 5 + (1 / 1575 : ℝ) * x3s ^ 6 < (78.29 : ℝ) := by
      linarith only [hx3s_hi, h3s2_hi, h3s3_hi, h3s4_hi, h3s5_hi, h3s6_hi]
    nlinarith only [hp, hexp3s_lo]
  -- 3s overlap at Na₂⁺ (x3sp ≈ 5.91533)
  have hr3sp_lo : (2.4975 : ℝ) < Real.exp (0.91532 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.91532) 9
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have hr3sp_hi : Real.exp (0.91535 : ℝ) < (2.4978 : ℝ) := by
    have h := Real.exp_bound (x := (0.91535 : ℝ)) (n := 9) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num at h1; linarith
  have hexp3sp_lo : (370.64 : ℝ) < Real.exp x3sp :=
    lt_exp_of_decomp 5 (by linarith only [hx3sp_lo]) (by norm_num) hr3sp_lo (by norm_num)
  have hexp3sp_hi : Real.exp x3sp < (370.72 : ℝ) :=
    exp_lt_of_decomp 5 (by linarith only [hx3sp_hi]) hr3sp_hi (by norm_num)
  have h3p2_lo : (34.990 : ℝ) < x3sp ^ 2 := by nlinarith only [hx3sp_lo]
  have h3p2_hi : x3sp ^ 2 < (34.993 : ℝ) := by nlinarith only [hx3sp_lo, hx3sp_hi]
  have hx3sp_nn : (0 : ℝ) ≤ x3sp := (lt_trans (by norm_num) hx3sp_lo).le
  have h3p3_lo : (206.97 : ℝ) < x3sp ^ 3 :=
    lt_trans (by norm_num) (pow_lt_pow_left₀ hx3sp_lo (by norm_num) (by norm_num))
  have h3p3_hi : x3sp ^ 3 < (207.00 : ℝ) :=
    lt_trans (pow_lt_pow_left₀ hx3sp_hi hx3sp_nn (by norm_num)) (by norm_num)
  have h3p4_lo : (1224.2 : ℝ) < x3sp ^ 4 :=
    lt_trans (by norm_num) (pow_lt_pow_left₀ hx3sp_lo (by norm_num) (by norm_num))
  have h3p4_hi : x3sp ^ 4 < (1224.6 : ℝ) :=
    lt_trans (pow_lt_pow_left₀ hx3sp_hi hx3sp_nn (by norm_num)) (by norm_num)
  have h3p5_lo : (7241 : ℝ) < x3sp ^ 5 :=
    lt_trans (by norm_num) (pow_lt_pow_left₀ hx3sp_lo (by norm_num) (by norm_num))
  have h3p5_hi : x3sp ^ 5 < (7245 : ℝ) :=
    lt_trans (pow_lt_pow_left₀ hx3sp_hi hx3sp_nn (by norm_num)) (by norm_num)
  have h3p6_lo : (42836 : ℝ) < x3sp ^ 6 :=
    lt_trans (by norm_num) (pow_lt_pow_left₀ hx3sp_lo (by norm_num) (by norm_num))
  have h3p6_hi : x3sp ^ 6 < (42850 : ℝ) :=
    lt_trans (pow_lt_pow_left₀ hx3sp_hi hx3sp_nn (by norm_num)) (by norm_num)
  have h3sp_lo : (0.3853 : ℝ) < overlap3s x3sp := by
    unfold overlap3s
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos x3sp)]
    have hp : (142.85 : ℝ) < 1 + x3sp + (7 / 15 : ℝ) * x3sp ^ 2 + (2 / 15 : ℝ) * x3sp ^ 3 +
        (2 / 75 : ℝ) * x3sp ^ 4 + (1 / 225 : ℝ) * x3sp ^ 5 + (1 / 1575 : ℝ) * x3sp ^ 6 := by
      linarith only [hx3sp_lo, h3p2_lo, h3p3_lo, h3p4_lo, h3p5_lo, h3p6_lo]
    nlinarith only [hp, hexp3sp_hi]
  have h3sp_hi : overlap3s x3sp < (0.3856 : ℝ) := by
    unfold overlap3s
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos x3sp)]
    have hp : 1 + x3sp + (7 / 15 : ℝ) * x3sp ^ 2 + (2 / 15 : ℝ) * x3sp ^ 3 +
        (2 / 75 : ℝ) * x3sp ^ 4 + (1 / 225 : ℝ) * x3sp ^ 5 + (1 / 1575 : ℝ) * x3sp ^ 6 < (142.92 : ℝ) := by
      linarith only [hx3sp_hi, h3p2_hi, h3p3_hi, h3p4_hi, h3p5_hi, h3p6_hi]
    nlinarith only [hp, hexp3sp_lo]
  have hrat : (16000 : ℝ) < overlap3s x3s / overlap2pSig x2p := by
    rw [lt_div_iff₀ (lt_trans (by norm_num) h2ps_lo)]
    calc (16000 : ℝ) * overlap2pSig x2p
        < 16000 * (3.07e-5 : ℝ) := mul_lt_mul_of_pos_left h2ps_hi (by norm_num)
      _ < 0.4956 := by norm_num
      _ < overlap3s x3s := h3s_lo
  exact ⟨by linarith only [hR1_lo], by linarith only [hR1_hi],
    by linarith only [hR2_lo], by linarith only [hR2_hi],
    h1s_lo, h1s_hi, h2s_lo, h2s_hi, h2ps_lo, h2ps_hi,
    by linarith only [h2ps_hi],
    h2pp_lo, h2pp_hi, h3s_lo, h3s_hi, hrat, h3sp_lo, h3sp_hi⟩

/-! ### 2. Table 9 dimer spectroscopy (`²³Na₂` vs `²³Na₂⁺`) and ionic harpoon crossovers -/

/-- **Table 9 dimer spectroscopy (`²³Na₂`, `²³Na₂⁺`) and heteronuclear ionic crossovers
(`NaH`, `NaF`, `NaCl`):**
- Formal bond orders `(2 - 0)/2 = 1` (`Na₂`) and `(1 - 0)/2 = 1/2` (`Na₂⁺`);
- Rigid-rotor constants `B_e(²³Na₂) ∈ (0.15469, 0.15472) cm⁻¹` and
  `B_e(²³Na₂⁺) ∈ (0.11327, 0.11330) cm⁻¹`;
- `D_e(Na₂) ∈ (0.7465, 0.7468) eV`, `ZPE ∈ (79.38, 79.39) cm⁻¹ ∈ (9.841, 9.843) meV`,
  `D_0 ∈ (0.7367, 0.7369) eV`, `D_e(Na₂) < 0.985 = D_e(Na₂⁺)`, and adiabatic IP `4.89 < 5.139 eV`;
- Harpoon crossings `R_cross = k e² / (I₁ - EA)` lie far outside `R_e` for `NaH` (`3.284 > 1.8874 Å`,
  `70.6%` ionic), `NaF` (`8.286 > 1.92595 Å`, `88.2%` ionic), and `NaCl` (`9.434 > 2.3608 Å`,
  `79.4%` ionic). -/
theorem sodium_table9_dimer_and_ionic_crossovers :
    let m23 : ℝ := 22.9897692820 * uAmu
    let muNa2 : ℝ := m23 / 2
    let I_Na2 : ℝ := muNa2 * (3.0789e-10) ^ 2
    let I_Na2p : ℝ := muNa2 * (3.598e-10) ^ 2
    let Be_Na2 : ℝ := hbar / (4 * π * cLight * I_Na2) / 100
    let Be_Na2p : ℝ := hbar / (4 * π * cLight * I_Na2p) / 100
    let De_eV : ℝ := 6022 * cmToEv
    let zpe_cm : ℝ := 159.124 / 2 - 0.725 / 4
    let zpe_meV : ℝ := zpe_cm * cmToEv * 1000
    let D0_eV : ℝ := (6022 - zpe_cm) * cmToEv
    let ke2_eVA : ℝ := hartree * a0 * 1e10
    let I1 : ℝ := 5.139077
    let Rc_NaH : ℝ := ke2_eVA / (I1 - 0.754195)
    let Rc_NaF : ℝ := ke2_eVA / (I1 - 3.401190)
    let Rc_NaCl : ℝ := ke2_eVA / (I1 - 3.612725)
    let mu_NaH : ℝ := eCharge * 1.8874e-10 / 3.33564e-30
    let mu_NaF : ℝ := eCharge * 1.92595e-10 / 3.33564e-30
    let mu_NaCl : ℝ := eCharge * 2.3608e-10 / 3.33564e-30
    ((2 - 0 : ℝ) / 2 = 1) ∧ ((1 - 0 : ℝ) / 2 = 1 / 2) ∧
      0.15469 < Be_Na2 ∧ Be_Na2 < 0.15472 ∧
      0.11327 < Be_Na2p ∧ Be_Na2p < 0.11330 ∧
      0.7465 < De_eV ∧ De_eV < 0.7468 ∧
      79.380 < zpe_cm ∧ zpe_cm < 79.382 ∧
      9.841 < zpe_meV ∧ zpe_meV < 9.843 ∧
      0.7367 < D0_eV ∧ D0_eV < 0.7369 ∧
      De_eV < 0.985 ∧ (4.89 : ℝ) < I1 ∧
      3.283 < Rc_NaH ∧ Rc_NaH < 3.285 ∧ 1.8874 < Rc_NaH ∧
      8.285 < Rc_NaF ∧ Rc_NaF < 8.287 ∧ 1.92595 < Rc_NaF ∧
      9.433 < Rc_NaCl ∧ Rc_NaCl < 9.435 ∧ 2.3608 < Rc_NaCl ∧
      9.065 < mu_NaH ∧ mu_NaH < 9.067 ∧ 0.705 < 6.4 / mu_NaH ∧ 6.4 / mu_NaH < 0.707 ∧
      9.250 < mu_NaF ∧ mu_NaF < 9.252 ∧ 0.881 < 8.156 / mu_NaF ∧ 8.156 / mu_NaF < 0.883 ∧
      11.338 < mu_NaCl ∧ mu_NaCl < 11.341 ∧ 0.793 < 9.001 / mu_NaCl ∧ 9.001 / mu_NaCl < 0.795 := by
  dsimp only
  have hpi_lo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := Real.pi_lt_d6
  set m23 : ℝ := 22.9897692820 * uAmu
  set muNa2 : ℝ := m23 / 2
  set I1_rot : ℝ := muNa2 * (3.0789e-10) ^ 2
  set I2_rot : ℝ := muNa2 * (3.598e-10) ^ 2
  have hd1 : (0 : ℝ) < 4 * π * cLight * I1_rot := by positivity
  have hd2 : (0 : ℝ) < 4 * π * cLight * I2_rot := by positivity
  have hI1_lo : (1.80943e-45 : ℝ) < I1_rot := by norm_num [I1_rot, muNa2, m23, uAmu]
  have hI1_hi : I1_rot < (1.80946e-45 : ℝ) := by norm_num [I1_rot, muNa2, m23, uAmu]
  have hI2_lo : (2.47100e-45 : ℝ) < I2_rot := by norm_num [I2_rot, muNa2, m23, uAmu]
  have hI2_hi : I2_rot < (2.47104e-45 : ℝ) := by norm_num [I2_rot, muNa2, m23, uAmu]
  have hke2_lo : (14.3996 : ℝ) < hartree * a0 * 1e10 := by
    norm_num [hartree, a0, hbar, me, cLight, alpha, eCharge]
  have hke2_hi : hartree * a0 * 1e10 < (14.3997 : ℝ) := by
    norm_num [hartree, a0, hbar, me, cLight, alpha, eCharge]
  have hDe_hi : 6022 * cmToEv < (0.7468 : ℝ) := by norm_num [cmToEv, hPlanck, cLight, eCharge]
  refine ⟨by norm_num, by norm_num,
    ?_, ?_, ?_, ?_,
    by norm_num [cmToEv, hPlanck, cLight, eCharge], hDe_hi,
    by norm_num, by norm_num,
    by norm_num [cmToEv, hPlanck, cLight, eCharge], by norm_num [cmToEv, hPlanck, cLight, eCharge],
    by norm_num [cmToEv, hPlanck, cLight, eCharge], by norm_num [cmToEv, hPlanck, cLight, eCharge],
    by linarith only [hDe_hi], by norm_num,
    by rw [lt_div_iff₀ (by norm_num)]; linarith only [hke2_lo],
    by rw [div_lt_iff₀ (by norm_num)]; linarith only [hke2_hi],
    by rw [lt_div_iff₀ (by norm_num)]; linarith only [hke2_lo],
    by rw [lt_div_iff₀ (by norm_num)]; linarith only [hke2_lo],
    by rw [div_lt_iff₀ (by norm_num)]; linarith only [hke2_hi],
    by rw [lt_div_iff₀ (by norm_num)]; linarith only [hke2_lo],
    by rw [lt_div_iff₀ (by norm_num)]; linarith only [hke2_lo],
    by rw [div_lt_iff₀ (by norm_num)]; linarith only [hke2_hi],
    by rw [lt_div_iff₀ (by norm_num)]; linarith only [hke2_lo],
    by norm_num [eCharge], by norm_num [eCharge], by norm_num [eCharge], by norm_num [eCharge],
    by norm_num [eCharge], by norm_num [eCharge], by norm_num [eCharge], by norm_num [eCharge],
    by norm_num [eCharge], by norm_num [eCharge], by norm_num [eCharge], by norm_num [eCharge]⟩
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd1]
    dsimp only [hbar, cLight]; nlinarith only [hpi_hi, hI1_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd1]
    dsimp only [hbar, cLight]; nlinarith only [hpi_lo, hI1_lo]
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd2]
    dsimp only [hbar, cLight]; nlinarith only [hpi_hi, hI2_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd2]
    dsimp only [hbar, cLight]; nlinarith only [hpi_lo, hI2_lo]

/-! ### 3. Zero-parameter BCC metallic sodium equilibria (Table 10) -/

noncomputable def naMetalKinCoeff : ℝ := (3 / 10 : ℝ) * (9 * π / 4) ^ ((2 : ℝ) / 3)
noncomputable def naMetalExMadCoeff : ℝ :=
  (3 / (4 * π)) * (9 * π / 4) ^ ((1 : ℝ) / 3) + (1.79186 : ℝ) / 2

/-- Wigner–Seitz / Ashcroft empty-core metallic energy per conduction electron (in Hartree)
for BCC sodium (`α_M^BCC = 1.79186`) parameterized by squared core radius `rcSq = r_c²`. -/
noncomputable def naMetalEnergy (rcSq rs : ℝ) : ℝ :=
  naMetalKinCoeff / rs ^ 2 - naMetalExMadCoeff / rs +
    (3 / 2 : ℝ) * rcSq / rs ^ 3 - (0.44 : ℝ) / (rs + 7.8)

noncomputable def naMetalDeriv (rcSq rs : ℝ) : ℝ :=
  -2 * naMetalKinCoeff / rs ^ 3 + naMetalExMadCoeff / rs ^ 2 -
    (9 / 2 : ℝ) * rcSq / rs ^ 4 + (0.44 : ℝ) / (rs + 7.8) ^ 2

noncomputable def naMetalDeriv2 (rcSq rs : ℝ) : ℝ :=
  6 * naMetalKinCoeff / rs ^ 4 - 2 * naMetalExMadCoeff / rs ^ 3 +
    18 * rcSq / rs ^ 5 - (0.88 : ℝ) / (rs + 7.8) ^ 3

private lemma na_hasDerivAt_const_div_pow (c : ℝ) (n : ℕ) {rs : ℝ} (hrs : rs ≠ 0) :
    HasDerivAt (fun x : ℝ => c / x ^ n) (-(n : ℝ) * c / rs ^ (n + 1)) rs := by
  have hp : HasDerivAt (fun x : ℝ => x ^ n) ((n : ℝ) * rs ^ (n - 1)) rs := hasDerivAt_pow n rs
  have hd := (hasDerivAt_const rs c).div hp (pow_ne_zero n hrs)
  refine hd.congr_deriv ?_
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp [hrs]
    ring

lemma naMetal_hasDerivAt (rcSq : ℝ) {rs : ℝ} (hrs : 0 < rs) :
    HasDerivAt (naMetalEnergy rcSq) (naMetalDeriv rcSq rs) rs := by
  have hrs_ne : rs ≠ 0 := hrs.ne'
  have h78_ne : rs + 7.8 ≠ 0 := by linarith
  have h1 := na_hasDerivAt_const_div_pow naMetalKinCoeff 2 hrs_ne
  have h2 : HasDerivAt (fun x : ℝ => naMetalExMadCoeff / x) (-naMetalExMadCoeff / rs ^ 2) rs :=
    ((hasDerivAt_const rs naMetalExMadCoeff).div (hasDerivAt_id' rs) hrs_ne).congr_deriv
      (by field_simp [hrs_ne]; ring)
  have h3 := na_hasDerivAt_const_div_pow ((3 / 2 : ℝ) * rcSq) 3 hrs_ne
  have h4 : HasDerivAt (fun x : ℝ => (0.44 : ℝ) / (x + 7.8)) (-(0.44 : ℝ) / (rs + 7.8) ^ 2) rs :=
    ((hasDerivAt_const rs (0.44 : ℝ)).div ((hasDerivAt_id' rs).add_const 7.8) h78_ne).congr_deriv
      (by field_simp [h78_ne]; ring)
  exact (((h1.sub h2).add h3).sub h4).congr_deriv (by unfold naMetalDeriv; norm_num; ring)

lemma naMetalDeriv_hasDerivAt (rcSq : ℝ) {rs : ℝ} (hrs : 0 < rs) :
    HasDerivAt (naMetalDeriv rcSq) (naMetalDeriv2 rcSq rs) rs := by
  have hrs_ne : rs ≠ 0 := hrs.ne'
  have h78_ne : rs + 7.8 ≠ 0 := by linarith
  have h1 := na_hasDerivAt_const_div_pow (-2 * naMetalKinCoeff) 3 hrs_ne
  have h2 := na_hasDerivAt_const_div_pow naMetalExMadCoeff 2 hrs_ne
  have h3 := na_hasDerivAt_const_div_pow ((9 / 2 : ℝ) * rcSq) 4 hrs_ne
  have h4 : HasDerivAt (fun x : ℝ => (0.44 : ℝ) / (x + 7.8) ^ 2)
      (-(0.88 : ℝ) / (rs + 7.8) ^ 3) rs := by
    have hp : HasDerivAt (fun x : ℝ => (x + 7.8) ^ 2) (2 * (rs + 7.8)) rs :=
      (((hasDerivAt_id' rs).add_const 7.8).pow 2).congr_deriv (by ring)
    exact ((hasDerivAt_const rs (0.44 : ℝ)).div hp (pow_ne_zero 2 h78_ne)).congr_deriv
      (by field_simp [h78_ne]; ring)
  exact (((h1.add h2).sub h3).add h4).congr_deriv (by unfold naMetalDeriv2; norm_num; ring)

lemma naMetal_coeff_brackets :
    (1.10494 : ℝ) < naMetalKinCoeff ∧ naMetalKinCoeff < 1.10496 ∧
    (1.35408 : ℝ) < naMetalExMadCoeff ∧ naMetalExMadCoeff < 1.35411 := by
  have hpi_lo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := Real.pi_lt_d6
  set u := (9 * π / 4 : ℝ) ^ ((1 : ℝ) / 3)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  have hu3 : u ^ 3 = 9 * π / 4 := by
    rw [← Real.rpow_natCast u 3, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 9 * π / 4)]; norm_num
  have hu_lo : (1.919155 : ℝ) < u := by
    by_contra h; push Not at h
    have h3 : u ^ 3 ≤ (1.919155 : ℝ) ^ 3 := pow_le_pow_left₀ hu_pos.le h 3
    rw [hu3] at h3; nlinarith
  have hu_hi : u < (1.919165 : ℝ) := by
    by_contra h; push Not at h
    have h3 : (1.919165 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
    rw [hu3] at h3; nlinarith
  have hkin_eq : naMetalKinCoeff = (3 / 10 : ℝ) * u ^ 2 := by
    unfold naMetalKinCoeff
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 9 * π / 4)]; norm_num
  have h4pi_pos : (0 : ℝ) < 4 * π := by positivity
  have h3u_lo : (0.458155 : ℝ) < (3 / (4 * π)) * u := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ h4pi_pos]; nlinarith
  have h3u_hi : (3 / (4 * π)) * u < (0.458175 : ℝ) := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ h4pi_pos]; nlinarith
  refine ⟨by rw [hkin_eq]; nlinarith, by rw [hkin_eq]; nlinarith,
    by unfold naMetalExMadCoeff; linarith, by unfold naMetalExMadCoeff; linarith⟩

/-- **Table 10 Row 1 — Zero-parameter BCC sodium equilibrium at the 10-electron `Na⁺` core
diameter `r_c^{(10)} = 1.6049 a₀`:**
Unique strictly convex minimum `r_s* ∈ [3.770, 3.773] a₀` (`E'(r_s*) = 0`, `E''(r_s*) > 0`),
predicting `a_BCC* ∈ (4.051, 4.056) Å`, `E_coh* ∈ (1.590, 1.594) eV` (referenced to atomic
`-I₁ = -5.139077 eV`), `B₀* ∈ (8.76, 8.83) GPa`, and `E_F* ∈ (3.519, 3.527) eV`. -/
theorem sodium_bcc_metal_rc10_equilibrium :
    let rcSq : ℝ := (1.6049 : ℝ) ^ 2
    let I1_Ha : ℝ := 5.139077 / hartree
    let GPa_au : ℝ := (hartreeJ / a0 ^ 3) / 1e9
    ∃! rs : ℝ, rs ∈ Set.Icc (3.770 : ℝ) 3.773 ∧ naMetalDeriv rcSq rs = 0 ∧
      0 < naMetalDeriv2 rcSq rs ∧
      (4.051 : ℝ) ^ 3 < (8 * π / 3) * (rs * a0 * 1e10) ^ 3 ∧
      (8 * π / 3) * (rs * a0 * 1e10) ^ 3 < (4.056 : ℝ) ^ 3 ∧
      1.590 < (-I1_Ha - naMetalEnergy rcSq rs) * hartree ∧
      (-I1_Ha - naMetalEnergy rcSq rs) * hartree < 1.594 ∧
      8.75 < (naMetalDeriv2 rcSq rs / (12 * π * rs)) * GPa_au ∧
      (naMetalDeriv2 rcSq rs / (12 * π * rs)) * GPa_au < 8.83 ∧
      3.519 < ((5 / 3 : ℝ) * naMetalKinCoeff / rs ^ 2) * hartree ∧
      ((5 / 3 : ℝ) * naMetalKinCoeff / rs ^ 2) * hartree < 3.527 := by
  dsimp only
  set rcSq : ℝ := (1.6049 : ℝ) ^ 2
  obtain ⟨hkin_lo, hkin_hi, hem_lo, hem_hi⟩ := naMetal_coeff_brackets
  have hpi_lo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := Real.pi_lt_d6
  have hd2_bounds : ∀ rs ∈ Set.Icc (3.770 : ℝ) 3.773,
      (0.04233 : ℝ) < naMetalDeriv2 rcSq rs ∧ naMetalDeriv2 rcSq rs < 0.04262 := by
    intro rs ⟨hlo, hhi⟩
    unfold naMetalDeriv2
    have hrs_pos : 0 < rs := by linarith
    have h78_pos : 0 < rs + 7.8 := by linarith
    have ht4_lo : (0.000566 : ℝ) < 0.88 / (rs + 7.8) ^ 3 := by
      rw [lt_div_iff₀ (pow_pos h78_pos 3)]
      have hpow : (rs + 7.8) ^ 3 ≤ (3.773 + 7.8 : ℝ) ^ 3 :=
        pow_le_pow_left₀ h78_pos.le (by linarith) 3
      linarith [show (0.000566 : ℝ) * (3.773 + 7.8) ^ 3 < 0.88 by norm_num]
    have ht4_hi : 0.88 / (rs + 7.8) ^ 3 < (0.000570 : ℝ) := by
      rw [div_lt_iff₀ (pow_pos h78_pos 3)]
      have hpow : (3.770 + 7.8 : ℝ) ^ 3 ≤ (rs + 7.8) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 3
      linarith [show (0.88 : ℝ) < 0.000570 * (3.770 + 7.8) ^ 3 by norm_num]
    have hnum_lo : (32.820 : ℝ) <
        6 * naMetalKinCoeff * rs - 2 * naMetalExMadCoeff * rs ^ 2 + 18 * rcSq := by
      dsimp [rcSq]; nlinarith
    have hnum_hi :
        6 * naMetalKinCoeff * rs - 2 * naMetalExMadCoeff * rs ^ 2 + 18 * rcSq < (32.870 : ℝ) := by
      dsimp [rcSq]; nlinarith
    have hpow_hi : rs ^ 5 ≤ (3.773 : ℝ) ^ 5 := pow_le_pow_left₀ hrs_pos.le hhi 5
    have hpow_lo : (3.770 : ℝ) ^ 5 ≤ rs ^ 5 := pow_le_pow_left₀ (by norm_num) hlo 5
    have hfrac_lo : (0.04290 : ℝ) <
        (6 * naMetalKinCoeff * rs - 2 * naMetalExMadCoeff * rs ^ 2 + 18 * rcSq) / rs ^ 5 := by
      rw [lt_div_iff₀ (pow_pos hrs_pos 5)]
      have hc : (0.04290 : ℝ) * (3.773 : ℝ) ^ 5 < 32.820 := by norm_num
      nlinarith
    have hfrac_hi :
        (6 * naMetalKinCoeff * rs - 2 * naMetalExMadCoeff * rs ^ 2 + 18 * rcSq) / rs ^ 5 <
          (0.04318 : ℝ) := by
      rw [div_lt_iff₀ (pow_pos hrs_pos 5)]
      have hc : (32.870 : ℝ) < 0.04318 * (3.770 : ℝ) ^ 5 := by norm_num
      nlinarith
    have heq : 6 * naMetalKinCoeff / rs ^ 4 - 2 * naMetalExMadCoeff / rs ^ 3 +
        18 * rcSq / rs ^ 5 - 0.88 / (rs + 7.8) ^ 3 =
        (6 * naMetalKinCoeff * rs - 2 * naMetalExMadCoeff * rs ^ 2 + 18 * rcSq) / rs ^ 5 -
          0.88 / (rs + 7.8) ^ 3 := by field_simp [hrs_pos.ne']
    rw [heq]; exact ⟨by linarith, by linarith⟩
  have hd_lo : naMetalDeriv rcSq 3.770 < 0 := by
    unfold naMetalDeriv
    have h1 : (-2 : ℝ) * naMetalKinCoeff / 3.770 ^ 3 < -2 * 1.10494 / 3.770 ^ 3 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith
    have h2 : naMetalExMadCoeff / 3.770 ^ 2 < 1.35411 / 3.770 ^ 2 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith
    have hnum : (-2 * 1.10494 / 3.770 ^ 3 + 1.35411 / 3.770 ^ 2 -
        (9 / 2) * (1.6049 : ℝ) ^ 2 / 3.770 ^ 4 + 0.44 / (3.770 + 7.8) ^ 2 : ℝ) < 0 := by norm_num
    dsimp [rcSq]; linarith
  have hd_hi : 0 < naMetalDeriv rcSq 3.773 := by
    unfold naMetalDeriv
    have h1 : (-2 : ℝ) * 1.10496 / 3.773 ^ 3 < -2 * naMetalKinCoeff / 3.773 ^ 3 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith
    have h2 : (1.35408 : ℝ) / 3.773 ^ 2 < naMetalExMadCoeff / 3.773 ^ 2 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith
    have hnum : (0 : ℝ) < -2 * 1.10496 / 3.773 ^ 3 + 1.35408 / 3.773 ^ 2 -
        (9 / 2) * (1.6049 : ℝ) ^ 2 / 3.773 ^ 4 + 0.44 / (3.773 + 7.8) ^ 2 := by norm_num
    dsimp [rcSq]; linarith
  have hcont : ContinuousOn (naMetalDeriv rcSq) (Set.Icc (3.770 : ℝ) 3.773) :=
    fun x hx => (naMetalDeriv_hasDerivAt rcSq (rs := x) (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hstrict : StrictMonoOn (naMetalDeriv rcSq) (Set.Icc (3.770 : ℝ) 3.773) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
    intro x hx; rw [interior_Icc] at hx
    rw [(naMetalDeriv_hasDerivAt rcSq (rs := x) (by linarith [hx.1])).deriv]
    exact lt_trans (by norm_num) (hd2_bounds x ⟨hx.1.le, hx.2.le⟩).1
  obtain ⟨rs, hrs_mem, hrs_zero⟩ :=
    intermediate_value_Icc (by norm_num : (3.770 : ℝ) ≤ 3.773) hcont ⟨hd_lo.le, hd_hi.le⟩
  have hE_bounds : (-0.24742 : ℝ) < naMetalEnergy rcSq rs ∧ naMetalEnergy rcSq rs < -0.24730 := by
    obtain ⟨hlo, hhi⟩ := hrs_mem
    have hrs_pos : 0 < rs := by linarith
    have h78_pos : 0 < rs + 7.8 := by linarith
    unfold naMetalEnergy
    have heq : naMetalKinCoeff / rs ^ 2 - naMetalExMadCoeff / rs +
        3 / 2 * rcSq / rs ^ 3 - 0.44 / (rs + 7.8) =
        (naMetalKinCoeff * rs - naMetalExMadCoeff * rs ^ 2 + 3 / 2 * rcSq) / rs ^ 3 -
          0.44 / (rs + 7.8) := by field_simp [hrs_pos.ne']
    rw [heq]
    have hpoly_lo : (-0.20938 : ℝ) * rs ^ 3 <
        naMetalKinCoeff * rs - naMetalExMadCoeff * rs ^ 2 + 3 / 2 * rcSq := by
      dsimp [rcSq]; nlinarith [sq_nonneg (rs - 3.7715), sq_nonneg rs]
    have hpoly_hi :
        naMetalKinCoeff * rs - naMetalExMadCoeff * rs ^ 2 + 3 / 2 * rcSq <
          (-0.20930 : ℝ) * rs ^ 3 := by
      dsimp [rcSq]; nlinarith [sq_nonneg (rs - 3.7715), sq_nonneg rs]
    have hdiv_lo : (-0.20938 : ℝ) <
        (naMetalKinCoeff * rs - naMetalExMadCoeff * rs ^ 2 + 3 / 2 * rcSq) / rs ^ 3 := by
      rw [lt_div_iff₀ (pow_pos hrs_pos 3)]; linarith
    have hdiv_hi :
        (naMetalKinCoeff * rs - naMetalExMadCoeff * rs ^ 2 + 3 / 2 * rcSq) / rs ^ 3 <
          (-0.20930 : ℝ) := by
      rw [div_lt_iff₀ (pow_pos hrs_pos 3)]; linarith
    have hwig_lo : (0.03801 : ℝ) < 0.44 / (rs + 7.8) := by rw [lt_div_iff₀ h78_pos]; linarith
    have hwig_hi : 0.44 / (rs + 7.8) < (0.03804 : ℝ) := by rw [div_lt_iff₀ h78_pos]; linarith
    exact ⟨by linarith, by linarith⟩
  have ha0_lo : (0.529177 : ℝ) < a0 * 1e10 := by norm_num [a0, hbar, me, cLight, alpha]
  have ha0_hi : a0 * 1e10 < (0.529178 : ℝ) := by norm_num [a0, hbar, me, cLight, alpha]
  have hHa_lo : (27.2113 : ℝ) < hartree := by norm_num [hartree, alpha, me, cLight, eCharge]
  have hHa_hi : hartree < (27.2115 : ℝ) := by norm_num [hartree, alpha, me, cLight, eCharge]
  have hHa_pos : (0 : ℝ) < hartree := lt_trans (by norm_num) hHa_lo
  have hGPa_lo : (29420.9 : ℝ) < (hartreeJ / a0 ^ 3) / 1e9 := by
    norm_num [hartreeJ, a0, hbar, me, cLight, alpha]
  have hGPa_hi : (hartreeJ / a0 ^ 3) / 1e9 < (29421.2 : ℝ) := by
    norm_num [hartreeJ, a0, hbar, me, cLight, alpha]
  have hd2 := hd2_bounds rs hrs_mem
  have hrs_lo := hrs_mem.1
  have hrs_hi := hrs_mem.2
  have hdenB : 0 < 12 * π * rs := by positivity
  have hBfrac_lo : (0.0002975 : ℝ) < naMetalDeriv2 rcSq rs / (12 * π * rs) := by
    rw [lt_div_iff₀ hdenB]
    have h1 : 12 * π * rs < 12 * 3.141593 * 3.773 := by nlinarith only [hpi_hi, hrs_lo, hrs_hi]
    nlinarith only [hd2.1, h1]
  have hBfrac_hi : naMetalDeriv2 rcSq rs / (12 * π * rs) < (0.0003000 : ℝ) := by
    rw [div_lt_iff₀ hdenB]
    have h1 : 12 * 3.141592 * 3.770 < 12 * π * rs := by nlinarith only [hpi_lo, hrs_lo, hrs_hi]
    nlinarith only [hd2.2, h1]
  have hEF_lo : (0.12935 : ℝ) < (5 / 3 : ℝ) * naMetalKinCoeff / rs ^ 2 := by
    rw [lt_div_iff₀ (by nlinarith only [hrs_lo] : (0 : ℝ) < rs ^ 2)]
    nlinarith only [hkin_lo, hrs_lo, hrs_hi]
  have hEF_hi : (5 / 3 : ℝ) * naMetalKinCoeff / rs ^ 2 < (0.12960 : ℝ) := by
    rw [div_lt_iff₀ (by nlinarith only [hrs_lo] : (0 : ℝ) < rs ^ 2)]
    nlinarith only [hkin_hi, hrs_lo, hrs_hi]
  have hcoh_eq : (-(5.139077 / hartree) - naMetalEnergy rcSq rs) * hartree =
      -5.139077 - naMetalEnergy rcSq rs * hartree := by field_simp [hHa_pos.ne']
  refine ⟨rs, ⟨hrs_mem, hrs_zero, lt_trans (by norm_num) hd2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have hprod : (1.9949 : ℝ) < rs * (a0 * 1e10) := by nlinarith only [hrs_lo, ha0_lo]
    have hpow : (1.9949 : ℝ) ^ 3 < (rs * a0 * 1e10) ^ 3 := by
      rw [show rs * a0 * 1e10 = rs * (a0 * 1e10) by ring]
      exact pow_lt_pow_left₀ hprod (by norm_num) (by norm_num)
    nlinarith only [hpi_lo, hpow]
  · have hprod : rs * (a0 * 1e10) < (1.9966 : ℝ) := by nlinarith only [hrs_lo, hrs_hi, ha0_lo, ha0_hi]
    have hpos : (0 : ℝ) < rs * (a0 * 1e10) := by nlinarith only [hrs_lo, ha0_lo]
    have hpow : (rs * a0 * 1e10) ^ 3 < (1.9966 : ℝ) ^ 3 := by
      rw [show rs * a0 * 1e10 = rs * (a0 * 1e10) by ring]
      exact pow_lt_pow_left₀ hprod hpos.le (by norm_num)
    have hpow_pos : (0 : ℝ) < (rs * a0 * 1e10) ^ 3 := by
      rw [show rs * a0 * 1e10 = rs * (a0 * 1e10) by ring]
      exact pow_pos hpos 3
    nlinarith only [hpi_lo, hpi_hi, hpow, hpow_pos]
  · rw [hcoh_eq]; nlinarith only [hE_bounds.2, hHa_lo]
  · rw [hcoh_eq]; nlinarith only [hE_bounds.1, hHa_hi]
  · nlinarith only [hBfrac_lo, hGPa_lo]
  · nlinarith only [hBfrac_hi, hGPa_hi]
  · nlinarith only [hEF_lo, hHa_lo]
  · nlinarith only [hEF_hi, hHa_hi]
  · intro rs' ⟨hrs'_mem, hrs'_zero, _⟩
    exact hstrict.injOn hrs'_mem hrs_mem (by rw [hrs'_zero, hrs_zero])

/-- **Table 10 Row 2 — Zero-parameter BCC sodium equilibrium at the outer `2p⁶` shell diameter
`r_c^{(2p)} = 1.8130 a₀`:**
Unique strictly convex minimum `r_s* ∈ [4.120, 4.124] a₀` (`E'(r_s*) = 0`, `E''(r_s*) > 0`),
predicting `a_BCC* ∈ (4.427, 4.433) Å`, `E_coh* ∈ (1.117, 1.121) eV` (within `0.7%` of measured
`1.113 eV`), `B₀* ∈ (6.32, 6.37) GPa`, and `E_F* ∈ (2.946, 2.953) eV`. -/
theorem sodium_bcc_metal_rc2p_equilibrium :
    let rcSq : ℝ := (1.8130 : ℝ) ^ 2
    let I1_Ha : ℝ := 5.139077 / hartree
    let GPa_au : ℝ := (hartreeJ / a0 ^ 3) / 1e9
    ∃! rs : ℝ, rs ∈ Set.Icc (4.120 : ℝ) 4.124 ∧ naMetalDeriv rcSq rs = 0 ∧
      0 < naMetalDeriv2 rcSq rs ∧
      (4.427 : ℝ) ^ 3 < (8 * π / 3) * (rs * a0 * 1e10) ^ 3 ∧
      (8 * π / 3) * (rs * a0 * 1e10) ^ 3 < (4.433 : ℝ) ^ 3 ∧
      1.117 < (-I1_Ha - naMetalEnergy rcSq rs) * hartree ∧
      (-I1_Ha - naMetalEnergy rcSq rs) * hartree < 1.121 ∧
      6.31 < (naMetalDeriv2 rcSq rs / (12 * π * rs)) * GPa_au ∧
      (naMetalDeriv2 rcSq rs / (12 * π * rs)) * GPa_au < 6.38 ∧
      2.946 < ((5 / 3 : ℝ) * naMetalKinCoeff / rs ^ 2) * hartree ∧
      ((5 / 3 : ℝ) * naMetalKinCoeff / rs ^ 2) * hartree < 2.953 := by
  dsimp only
  set rcSq : ℝ := (1.8130 : ℝ) ^ 2
  obtain ⟨hkin_lo, hkin_hi, hem_lo, hem_hi⟩ := naMetal_coeff_brackets
  have hpi_lo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := Real.pi_lt_d6
  have hd2_bounds : ∀ rs ∈ Set.Icc (4.120 : ℝ) 4.124,
      (0.03336 : ℝ) < naMetalDeriv2 rcSq rs ∧ naMetalDeriv2 rcSq rs < 0.03363 := by
    intro rs ⟨hlo, hhi⟩
    unfold naMetalDeriv2
    have hrs_pos : 0 < rs := by linarith
    have h78_pos : 0 < rs + 7.8 := by linarith
    have ht4_lo : (0.000517 : ℝ) < 0.88 / (rs + 7.8) ^ 3 := by
      rw [lt_div_iff₀ (pow_pos h78_pos 3)]
      have hpow : (rs + 7.8) ^ 3 ≤ (4.124 + 7.8 : ℝ) ^ 3 :=
        pow_le_pow_left₀ h78_pos.le (by linarith) 3
      linarith [show (0.000517 : ℝ) * (4.124 + 7.8) ^ 3 < 0.88 by norm_num]
    have ht4_hi : 0.88 / (rs + 7.8) ^ 3 < (0.000521 : ℝ) := by
      rw [div_lt_iff₀ (pow_pos h78_pos 3)]
      have hpow : (4.120 + 7.8 : ℝ) ^ 3 ≤ (rs + 7.8) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 3
      linarith [show (0.88 : ℝ) < 0.000521 * (4.120 + 7.8) ^ 3 by norm_num]
    have hnum_lo : (40.440 : ℝ) <
        6 * naMetalKinCoeff * rs - 2 * naMetalExMadCoeff * rs ^ 2 + 18 * rcSq := by
      dsimp [rcSq]; nlinarith
    have hnum_hi :
        6 * naMetalKinCoeff * rs - 2 * naMetalExMadCoeff * rs ^ 2 + 18 * rcSq < (40.515 : ℝ) := by
      dsimp [rcSq]; nlinarith
    have hpow_hi : rs ^ 5 ≤ (4.124 : ℝ) ^ 5 := pow_le_pow_left₀ hrs_pos.le hhi 5
    have hpow_lo : (4.120 : ℝ) ^ 5 ≤ rs ^ 5 := pow_le_pow_left₀ (by norm_num) hlo 5
    have hfrac_lo : (0.03389 : ℝ) <
        (6 * naMetalKinCoeff * rs - 2 * naMetalExMadCoeff * rs ^ 2 + 18 * rcSq) / rs ^ 5 := by
      rw [lt_div_iff₀ (pow_pos hrs_pos 5)]
      have hc : (0.03389 : ℝ) * (4.124 : ℝ) ^ 5 < 40.440 := by norm_num
      nlinarith
    have hfrac_hi :
        (6 * naMetalKinCoeff * rs - 2 * naMetalExMadCoeff * rs ^ 2 + 18 * rcSq) / rs ^ 5 <
          (0.03414 : ℝ) := by
      rw [div_lt_iff₀ (pow_pos hrs_pos 5)]
      have hc : (40.515 : ℝ) < 0.03414 * (4.120 : ℝ) ^ 5 := by norm_num
      nlinarith
    have heq : 6 * naMetalKinCoeff / rs ^ 4 - 2 * naMetalExMadCoeff / rs ^ 3 +
        18 * rcSq / rs ^ 5 - 0.88 / (rs + 7.8) ^ 3 =
        (6 * naMetalKinCoeff * rs - 2 * naMetalExMadCoeff * rs ^ 2 + 18 * rcSq) / rs ^ 5 -
          0.88 / (rs + 7.8) ^ 3 := by field_simp [hrs_pos.ne']
    rw [heq]; exact ⟨by linarith, by linarith⟩
  have hd_lo : naMetalDeriv rcSq 4.120 < 0 := by
    unfold naMetalDeriv
    have h1 : (-2 : ℝ) * naMetalKinCoeff / 4.120 ^ 3 < -2 * 1.10494 / 4.120 ^ 3 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith
    have h2 : naMetalExMadCoeff / 4.120 ^ 2 < 1.35411 / 4.120 ^ 2 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith
    have hnum : (-2 * 1.10494 / 4.120 ^ 3 + 1.35411 / 4.120 ^ 2 -
        (9 / 2) * (1.8130 : ℝ) ^ 2 / 4.120 ^ 4 + 0.44 / (4.120 + 7.8) ^ 2 : ℝ) < 0 := by norm_num
    dsimp [rcSq]; linarith
  have hd_hi : 0 < naMetalDeriv rcSq 4.124 := by
    unfold naMetalDeriv
    have h1 : (-2 : ℝ) * 1.10496 / 4.124 ^ 3 < -2 * naMetalKinCoeff / 4.124 ^ 3 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith
    have h2 : (1.35408 : ℝ) / 4.124 ^ 2 < naMetalExMadCoeff / 4.124 ^ 2 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith
    have hnum : (0 : ℝ) < -2 * 1.10496 / 4.124 ^ 3 + 1.35408 / 4.124 ^ 2 -
        (9 / 2) * (1.8130 : ℝ) ^ 2 / 4.124 ^ 4 + 0.44 / (4.124 + 7.8) ^ 2 := by norm_num
    dsimp [rcSq]; linarith
  have hcont : ContinuousOn (naMetalDeriv rcSq) (Set.Icc (4.120 : ℝ) 4.124) :=
    fun x hx => (naMetalDeriv_hasDerivAt rcSq (rs := x) (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hstrict : StrictMonoOn (naMetalDeriv rcSq) (Set.Icc (4.120 : ℝ) 4.124) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
    intro x hx; rw [interior_Icc] at hx
    rw [(naMetalDeriv_hasDerivAt rcSq (rs := x) (by linarith [hx.1])).deriv]
    exact lt_trans (by norm_num) (hd2_bounds x ⟨hx.1.le, hx.2.le⟩).1
  obtain ⟨rs, hrs_mem, hrs_zero⟩ :=
    intermediate_value_Icc (by norm_num : (4.120 : ℝ) ≤ 4.124) hcont ⟨hd_lo.le, hd_hi.le⟩
  have hE_bounds : (-0.23004 : ℝ) < naMetalEnergy rcSq rs ∧ naMetalEnergy rcSq rs < -0.22992 := by
    obtain ⟨hlo, hhi⟩ := hrs_mem
    have hrs_pos : 0 < rs := by linarith
    have h78_pos : 0 < rs + 7.8 := by linarith
    unfold naMetalEnergy
    have heq : naMetalKinCoeff / rs ^ 2 - naMetalExMadCoeff / rs +
        3 / 2 * rcSq / rs ^ 3 - 0.44 / (rs + 7.8) =
        (naMetalKinCoeff * rs - naMetalExMadCoeff * rs ^ 2 + 3 / 2 * rcSq) / rs ^ 3 -
          0.44 / (rs + 7.8) := by field_simp [hrs_pos.ne']
    rw [heq]
    have hpoly_lo : (-0.19311 : ℝ) * rs ^ 3 <
        naMetalKinCoeff * rs - naMetalExMadCoeff * rs ^ 2 + 3 / 2 * rcSq := by
      dsimp [rcSq]; nlinarith [sq_nonneg (rs - 4.122), sq_nonneg rs]
    have hpoly_hi :
        naMetalKinCoeff * rs - naMetalExMadCoeff * rs ^ 2 + 3 / 2 * rcSq <
          (-0.19303 : ℝ) * rs ^ 3 := by
      dsimp [rcSq]; nlinarith [sq_nonneg (rs - 4.122), sq_nonneg rs]
    have hdiv_lo : (-0.19311 : ℝ) <
        (naMetalKinCoeff * rs - naMetalExMadCoeff * rs ^ 2 + 3 / 2 * rcSq) / rs ^ 3 := by
      rw [lt_div_iff₀ (pow_pos hrs_pos 3)]; linarith
    have hdiv_hi :
        (naMetalKinCoeff * rs - naMetalExMadCoeff * rs ^ 2 + 3 / 2 * rcSq) / rs ^ 3 <
          (-0.19303 : ℝ) := by
      rw [div_lt_iff₀ (pow_pos hrs_pos 3)]; linarith
    have hwig_lo : (0.03689 : ℝ) < 0.44 / (rs + 7.8) := by rw [lt_div_iff₀ h78_pos]; linarith
    have hwig_hi : 0.44 / (rs + 7.8) < (0.03692 : ℝ) := by rw [div_lt_iff₀ h78_pos]; linarith
    exact ⟨by linarith, by linarith⟩
  have ha0_lo : (0.529177 : ℝ) < a0 * 1e10 := by norm_num [a0, hbar, me, cLight, alpha]
  have ha0_hi : a0 * 1e10 < (0.529178 : ℝ) := by norm_num [a0, hbar, me, cLight, alpha]
  have hHa_lo : (27.2113 : ℝ) < hartree := by norm_num [hartree, alpha, me, cLight, eCharge]
  have hHa_hi : hartree < (27.2115 : ℝ) := by norm_num [hartree, alpha, me, cLight, eCharge]
  have hHa_pos : (0 : ℝ) < hartree := lt_trans (by norm_num) hHa_lo
  have hGPa_lo : (29420.9 : ℝ) < (hartreeJ / a0 ^ 3) / 1e9 := by
    norm_num [hartreeJ, a0, hbar, me, cLight, alpha]
  have hGPa_hi : (hartreeJ / a0 ^ 3) / 1e9 < (29421.2 : ℝ) := by
    norm_num [hartreeJ, a0, hbar, me, cLight, alpha]
  have hd2 := hd2_bounds rs hrs_mem
  have hrs_lo := hrs_mem.1
  have hrs_hi := hrs_mem.2
  have hdenB : 0 < 12 * π * rs := by positivity
  have hBfrac_lo : (0.0002145 : ℝ) < naMetalDeriv2 rcSq rs / (12 * π * rs) := by
    rw [lt_div_iff₀ hdenB]
    have h1 : 12 * π * rs < 12 * 3.141593 * 4.124 := by nlinarith only [hpi_hi, hrs_lo, hrs_hi]
    nlinarith only [hd2.1, h1]
  have hBfrac_hi : naMetalDeriv2 rcSq rs / (12 * π * rs) < (0.0002166 : ℝ) := by
    rw [div_lt_iff₀ hdenB]
    have h1 : 12 * 3.141592 * 4.120 < 12 * π * rs := by nlinarith only [hpi_lo, hrs_lo, hrs_hi]
    nlinarith only [hd2.2, h1]
  have hEF_lo : (0.10828 : ℝ) < (5 / 3 : ℝ) * naMetalKinCoeff / rs ^ 2 := by
    rw [lt_div_iff₀ (by nlinarith only [hrs_lo] : (0 : ℝ) < rs ^ 2)]
    nlinarith only [hkin_lo, hrs_lo, hrs_hi]
  have hEF_hi : (5 / 3 : ℝ) * naMetalKinCoeff / rs ^ 2 < (0.10850 : ℝ) := by
    rw [div_lt_iff₀ (by nlinarith only [hrs_lo] : (0 : ℝ) < rs ^ 2)]
    nlinarith only [hkin_hi, hrs_lo, hrs_hi]
  have hcoh_eq : (-(5.139077 / hartree) - naMetalEnergy rcSq rs) * hartree =
      -5.139077 - naMetalEnergy rcSq rs * hartree := by field_simp [hHa_pos.ne']
  refine ⟨rs, ⟨hrs_mem, hrs_zero, lt_trans (by norm_num) hd2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have hprod : (2.1802 : ℝ) < rs * (a0 * 1e10) := by nlinarith only [hrs_lo, ha0_lo]
    have hpow : (2.1802 : ℝ) ^ 3 < (rs * a0 * 1e10) ^ 3 := by
      rw [show rs * a0 * 1e10 = rs * (a0 * 1e10) by ring]
      exact pow_lt_pow_left₀ hprod (by norm_num) (by norm_num)
    nlinarith only [hpi_lo, hpow]
  · have hprod : rs * (a0 * 1e10) < (2.1824 : ℝ) := by nlinarith only [hrs_lo, hrs_hi, ha0_lo, ha0_hi]
    have hpos : (0 : ℝ) < rs * (a0 * 1e10) := by nlinarith only [hrs_lo, ha0_lo]
    have hpow : (rs * a0 * 1e10) ^ 3 < (2.1824 : ℝ) ^ 3 := by
      rw [show rs * a0 * 1e10 = rs * (a0 * 1e10) by ring]
      exact pow_lt_pow_left₀ hprod hpos.le (by norm_num)
    have hpow_pos : (0 : ℝ) < (rs * a0 * 1e10) ^ 3 := by
      rw [show rs * a0 * 1e10 = rs * (a0 * 1e10) by ring]
      exact pow_pos hpos 3
    nlinarith only [hpi_lo, hpi_hi, hpow, hpow_pos]
  · rw [hcoh_eq]; nlinarith only [hE_bounds.2, hHa_lo]
  · rw [hcoh_eq]; nlinarith only [hE_bounds.1, hHa_hi]
  · nlinarith only [hBfrac_lo, hGPa_lo]
  · nlinarith only [hBfrac_hi, hGPa_hi]
  · nlinarith only [hEF_lo, hHa_lo]
  · nlinarith only [hEF_hi, hHa_hi]
  · intro rs' ⟨hrs'_mem, hrs'_zero, _⟩
    exact hstrict.injOn hrs'_mem hrs_mem (by rw [hrs'_zero, hrs_zero])

/-- **Zero-parameter bracketing theorem for BCC metallic sodium (Table 10):**
The two zero-parameter `Na⁺` core-diameter equilibria (`r_c^{(10)} = 1.6049 a₀` and
`r_c^{(2p)} = 1.8130 a₀`) strictly bracket the observed Wigner–Seitz radius (`3.931–3.992 a₀`),
lattice constant (`4.225–4.291 Å`), bulk modulus (`7.5–7.8 GPa`), and Fermi energy
(`3.14–3.24 eV`), while the outer `2p⁶` shell equilibrium predicts cohesive energy within `0.8%`
of the measured `1.113 eV/atom`. -/
theorem sodium_bcc_metal_brackets_experiment :
    let rc10 : ℝ := (1.6049 : ℝ) ^ 2
    let rc2p : ℝ := (1.8130 : ℝ) ^ 2
    let I1_Ha : ℝ := 5.139077 / hartree
    let GPa_au : ℝ := (hartreeJ / a0 ^ 3) / 1e9
    ∃ rs10 rs2p : ℝ,
      naMetalDeriv rc10 rs10 = 0 ∧ 0 < naMetalDeriv2 rc10 rs10 ∧
      naMetalDeriv rc2p rs2p = 0 ∧ 0 < naMetalDeriv2 rc2p rs2p ∧
      rs10 < 3.931 ∧ (3.992 : ℝ) < rs2p ∧
      (8 * π / 3) * (rs10 * a0 * 1e10) ^ 3 < (4.225 : ℝ) ^ 3 ∧
      (4.291 : ℝ) ^ 3 < (8 * π / 3) * (rs2p * a0 * 1e10) ^ 3 ∧
      (naMetalDeriv2 rc2p rs2p / (12 * π * rs2p)) * GPa_au < 7.5 ∧
      7.8 < (naMetalDeriv2 rc10 rs10 / (12 * π * rs10)) * GPa_au ∧
      ((5 / 3 : ℝ) * naMetalKinCoeff / rs2p ^ 2) * hartree < 3.14 ∧
      3.24 < ((5 / 3 : ℝ) * naMetalKinCoeff / rs10 ^ 2) * hartree ∧
      |((-I1_Ha - naMetalEnergy rc2p rs2p) * hartree) - 1.113| / 1.113 < 0.008 := by
  dsimp only
  obtain ⟨rs10, ⟨hrs10, hd10, hd2_10, _, ha10_hi, _, _, hB10_lo, _, hEF10_lo, _⟩, _⟩ :=
    sodium_bcc_metal_rc10_equilibrium
  obtain ⟨rs2p, ⟨hrs2p, hd2p, hd2_2p, ha2p_lo, _, hE2p_lo, hE2p_hi, _, hB2p_hi, _, hEF2p_hi⟩, _⟩ :=
    sodium_bcc_metal_rc2p_equilibrium
  refine ⟨rs10, rs2p, hd10, hd2_10, hd2p, hd2_2p,
    by linarith only [hrs10.2], by linarith only [hrs2p.1],
    by linarith only [ha10_hi, show (4.056 : ℝ) ^ 3 < 4.225 ^ 3 by norm_num],
    by linarith only [ha2p_lo, show (4.291 : ℝ) ^ 3 < 4.427 ^ 3 by norm_num],
    by linarith only [hB2p_hi], by linarith only [hB10_lo],
    by linarith only [hEF2p_hi], by linarith only [hEF10_lo], ?_⟩
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 1.113), abs_lt]
  constructor <;> linarith only [hE2p_lo, hE2p_hi]

/-! ### 4. BCC sodium Fermi sea (`298 K` and `5 K`) and ten-level energy hierarchy -/

/-- **Room-temperature (`298 K`, `a = 4.2906 Å`) and cryogenic (`5 K`, `a = 4.225 Å`) BCC metallic
sodium Fermi sea and ten-level rotational-to-core energy hierarchy:**
- `298 K`: `d_nn ∈ (3.715, 3.717) Å`, `n_e ∈ (2.531 × 10²⁸, 2.533 × 10²⁸) m⁻³`,
  `ρ ∈ (966, 967) kg m⁻³`, `r_s ∈ (211.2, 211.3) pm ∈ (3.991, 3.993) a₀`,
  `k_F ∈ (0.9083, 0.9086) Å⁻¹`, `E_F ∈ (3.143, 3.146) eV`, `T_F ∈ (3.647 × 10⁴, 3.650 × 10⁴) K`,
  `χ_P ∈ (8.14 × 10⁻⁶, 8.16 × 10⁻⁶)`.
- `5 K`: `ρ ∈ (1011, 1013) kg m⁻³`, `r_s ∈ (3.930, 3.932) a₀`, `E_F ∈ (3.241, 3.244) eV`.
- Strict ten-level energy hierarchy across 7+ decades:
  `2 B₀ (0.038 meV) < ω_e - 2 ω_e x_e (19.55 meV) < k_B T_m (31.97 meV) < k_B T_b (99.62 meV) <
   D₀ (0.737 eV) < E_coh (1.113 eV) < E_F (3.144 eV) < I₁ (5.139 eV) < I₂ (47.29 eV) < I₁₁ (1648.7 eV)`. -/
theorem sodium_bcc_fermi_sea_and_ten_level_hierarchy :
    let m23 : ℝ := 22.9897692820 * uAmu
    let a298 : ℝ := 4.2906e-10
    let dnn298_A : ℝ := Real.sqrt 3 / 2 * 4.2906
    let ne298 : ℝ := 2 / a298 ^ 3
    let rho298 : ℝ := ne298 * m23
    let rs298_m : ℝ := (3 / (4 * π * ne298)) ^ ((1 : ℝ) / 3)
    let rs298_au : ℝ := rs298_m / a0
    let kF298 : ℝ := (3 * π ^ 2 * ne298) ^ ((1 : ℝ) / 3)
    let EF298_J : ℝ := hbar ^ 2 * kF298 ^ 2 / (2 * me)
    let EF298_eV : ℝ := EF298_J / eCharge
    let TF298 : ℝ := EF298_J / kB
    let chiP298 : ℝ := mu0 * muB ^ 2 * (3 * ne298 / (2 * EF298_J))
    let a5 : ℝ := 4.225e-10
    let ne5 : ℝ := 2 / a5 ^ 3
    let rho5 : ℝ := ne5 * m23
    let rs5_au : ℝ := (3 / (4 * π * ne5)) ^ ((1 : ℝ) / 3) / a0
    let EF5_eV : ℝ := hbar ^ 2 * ((3 * π ^ 2 * ne5) ^ ((1 : ℝ) / 3)) ^ 2 / (2 * me) / eCharge
    let E_rot : ℝ := 2 * (0.15471 - 0.00087 / 2) * cmToEv
    let E_vib : ℝ := (159.124 - 2 * 0.725) * cmToEv
    let E_Tm : ℝ := kB * 370.944 / eCharge
    let E_Tb : ℝ := kB * 1156.09 / eCharge
    3.715 < dnn298_A ∧ dnn298_A < 3.717 ∧
      2.531e28 < ne298 ∧ ne298 < 2.533e28 ∧
      966 < rho298 ∧ rho298 < 967 ∧
      2.112e-10 < rs298_m ∧ rs298_m < 2.113e-10 ∧
      3.991 < rs298_au ∧ rs298_au < 3.993 ∧
      0.9083e10 < kF298 ∧ kF298 < 0.9086e10 ∧
      3.143 < EF298_eV ∧ EF298_eV < 3.146 ∧
      3.647e4 < TF298 ∧ TF298 < 3.651e4 ∧
      8.14e-6 < chiP298 ∧ chiP298 < 8.16e-6 ∧
      1011 < rho5 ∧ rho5 < 1013 ∧
      3.930 < rs5_au ∧ rs5_au < 3.932 ∧
      3.241 < EF5_eV ∧ EF5_eV < 3.245 ∧
      3.82e-5 < E_rot ∧ E_rot < 3.83e-5 ∧
      0.01954 < E_vib ∧ E_vib < 0.01956 ∧
      0.03196 < E_Tm ∧ E_Tm < 0.03197 ∧
      0.09961 < E_Tb ∧ E_Tb < 0.09964 ∧
      E_rot < E_vib ∧ E_vib < E_Tm ∧ E_Tm < E_Tb ∧
      E_Tb < 0.7368 ∧ (0.7368 : ℝ) < 1.113 ∧ (1.113 : ℝ) < EF298_eV ∧
      EF298_eV < 5.1391 ∧ (5.1391 : ℝ) < 47.286 ∧ (47.286 : ℝ) < 1648.7 := by
  dsimp only
  have hpi_lo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := Real.pi_lt_d6
  have hsq3_lo : (1.73205 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq3_hi : Real.sqrt 3 < (1.73206 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set ne298 : ℝ := 2 / (4.2906e-10 : ℝ) ^ 3
  set ne5 : ℝ := 2 / (4.225e-10 : ℝ) ^ 3
  have hne298_lo : (2.53206e28 : ℝ) < ne298 := by norm_num [ne298]
  have hne298_hi : ne298 < (2.53208e28 : ℝ) := by norm_num [ne298]
  have hne5_lo : (2.65185e28 : ℝ) < ne5 := by norm_num [ne5]
  have hne5_hi : ne5 < (2.65188e28 : ℝ) := by norm_num [ne5]
  -- rs298_m via 3rd powers
  set rs298 : ℝ := (3 / (4 * π * ne298)) ^ ((1 : ℝ) / 3)
  have hrs298_pos : 0 < rs298 := Real.rpow_pos_of_pos (by positivity) _
  have hrs298_3 : rs298 ^ 3 = 3 / (4 * π * ne298) := by
    rw [← Real.rpow_natCast rs298 3, ← Real.rpow_mul (by positivity)]; norm_num
  have hrs298_lo : (2.1125e-10 : ℝ) < rs298 := by
    by_contra h; push Not at h
    have h3 := pow_le_pow_left₀ hrs298_pos.le h 3
    rw [hrs298_3, div_le_iff₀ (by positivity)] at h3
    nlinarith only [h3, hpi_hi, hne298_hi]
  have hrs298_hi : rs298 < (2.1127e-10 : ℝ) := by
    by_contra h; push Not at h
    have h3 := pow_le_pow_left₀ (by norm_num) h 3
    rw [hrs298_3, le_div_iff₀ (by positivity)] at h3
    nlinarith only [h3, hpi_lo, hne298_lo]
  have ha0_lo : (5.29177e-11 : ℝ) < a0 := by norm_num [a0, hbar, me, cLight, alpha]
  have ha0_hi : a0 < (5.29178e-11 : ℝ) := by norm_num [a0, hbar, me, cLight, alpha]
  have ha0_pos : (0 : ℝ) < a0 := lt_trans (by norm_num) ha0_lo
  -- kF298 via 3rd powers
  set kF298 : ℝ := (3 * π ^ 2 * ne298) ^ ((1 : ℝ) / 3)
  have hkF_pos : 0 < kF298 := Real.rpow_pos_of_pos (by positivity) _
  have hkF_3 : kF298 ^ 3 = 3 * π ^ 2 * ne298 := by
    rw [← Real.rpow_natCast kF298 3, ← Real.rpow_mul (by positivity)]; norm_num
  have hpi2_lo : (9.86960 : ℝ) < π ^ 2 := by nlinarith only [hpi_lo]
  have hpi2_hi : π ^ 2 < (9.86961 : ℝ) := by nlinarith only [hpi_lo, hpi_hi]
  have hkF_lo : (0.90843e10 : ℝ) < kF298 := by
    by_contra h; push Not at h
    have h3 := pow_le_pow_left₀ hkF_pos.le h 3
    rw [hkF_3] at h3; nlinarith only [h3, hpi2_lo, hne298_lo]
  have hkF_hi : kF298 < (0.90847e10 : ℝ) := by
    by_contra h; push Not at h
    have h3 := pow_le_pow_left₀ (by norm_num) h 3
    rw [hkF_3] at h3; nlinarith only [h3, hpi2_hi, hne298_hi]
  have hkF2_lo : (8.2524e19 : ℝ) < kF298 ^ 2 := by nlinarith only [hkF_lo]
  have hkF2_hi : kF298 ^ 2 < (8.2532e19 : ℝ) := by nlinarith only [hkF_lo, hkF_hi]
  set EF298_J : ℝ := hbar ^ 2 * kF298 ^ 2 / (2 * me)
  have hfacJ_lo : (6.1042e-39 : ℝ) < hbar ^ 2 / (2 * me) := by norm_num [hbar, me]
  have hfacJ_hi : hbar ^ 2 / (2 * me) < (6.1043e-39 : ℝ) := by norm_num [hbar, me]
  have hEFJ_eq : EF298_J = (hbar ^ 2 / (2 * me)) * kF298 ^ 2 := by dsimp [EF298_J]; ring
  have hEFJ_lo : (5.0372e-19 : ℝ) < EF298_J := by rw [hEFJ_eq]; nlinarith only [hfacJ_lo, hkF2_lo]
  have hEFJ_hi : EF298_J < (5.0383e-19 : ℝ) := by
    rw [hEFJ_eq]; nlinarith only [hfacJ_lo, hfacJ_hi, hkF2_lo, hkF2_hi]
  have hEFJ_pos : 0 < EF298_J := lt_trans (by norm_num) hEFJ_lo
  have hEF298_lo : (3.143 : ℝ) < EF298_J / eCharge := by
    rw [lt_div_iff₀ (by norm_num [eCharge])]; dsimp [eCharge]; linarith only [hEFJ_lo]
  have hEF298_hi : EF298_J / eCharge < (3.146 : ℝ) := by
    rw [div_lt_iff₀ (by norm_num [eCharge])]; dsimp [eCharge]; linarith only [hEFJ_hi]
  -- 5 K rs and EF
  set rs5 : ℝ := (3 / (4 * π * ne5)) ^ ((1 : ℝ) / 3)
  have hrs5_pos : 0 < rs5 := Real.rpow_pos_of_pos (by positivity) _
  have hrs5_3 : rs5 ^ 3 = 3 / (4 * π * ne5) := by
    rw [← Real.rpow_natCast rs5 3, ← Real.rpow_mul (by positivity)]; norm_num
  have hrs5_lo : (2.0802e-10 : ℝ) < rs5 := by
    by_contra h; push Not at h
    have h3 := pow_le_pow_left₀ hrs5_pos.le h 3
    rw [hrs5_3, div_le_iff₀ (by positivity)] at h3; nlinarith only [h3, hpi_hi, hne5_hi]
  have hrs5_hi : rs5 < (2.0804e-10 : ℝ) := by
    by_contra h; push Not at h
    have h3 := pow_le_pow_left₀ (by norm_num) h 3
    rw [hrs5_3, le_div_iff₀ (by positivity)] at h3; nlinarith only [h3, hpi_lo, hne5_lo]
  set kF5 : ℝ := (3 * π ^ 2 * ne5) ^ ((1 : ℝ) / 3)
  have hkF5_pos : 0 < kF5 := Real.rpow_pos_of_pos (by positivity) _
  have hkF5_3 : kF5 ^ 3 = 3 * π ^ 2 * ne5 := by
    rw [← Real.rpow_natCast kF5 3, ← Real.rpow_mul (by positivity)]; norm_num
  have hkF5_lo : (0.92252e10 : ℝ) < kF5 := by
    by_contra h; push Not at h
    have h3 := pow_le_pow_left₀ hkF5_pos.le h 3
    rw [hkF5_3] at h3; nlinarith only [h3, hpi2_lo, hne5_lo]
  have hkF5_hi : kF5 < (0.92258e10 : ℝ) := by
    by_contra h; push Not at h
    have h3 := pow_le_pow_left₀ (by norm_num) h 3
    rw [hkF5_3] at h3; nlinarith only [h3, hpi2_hi, hne5_hi]
  have hkF5_2_lo : (8.5104e19 : ℝ) < kF5 ^ 2 := by nlinarith only [hkF5_lo]
  have hkF5_2_hi : kF5 ^ 2 < (8.5116e19 : ℝ) := by nlinarith only [hkF5_lo, hkF5_hi]
  -- Pauli susceptibility
  have hchi_lo : (8.14e-6 : ℝ) < mu0 * muB ^ 2 * (3 * ne298 / (2 * EF298_J)) := by
    rw [mul_div_assoc', lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * EF298_J)]
    have hc : (1.0807e-52 : ℝ) < mu0 * muB ^ 2 := by norm_num [mu0, muB, eCharge, hbar, me]
    nlinarith only [hc, hne298_lo, hEFJ_hi]
  have hchi_hi : mu0 * muB ^ 2 * (3 * ne298 / (2 * EF298_J)) < (8.16e-6 : ℝ) := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * EF298_J)]
    have hc : mu0 * muB ^ 2 < (1.0809e-52 : ℝ) := by norm_num [mu0, muB, eCharge, hbar, me]
    nlinarith only [hc, hne298_hi, hEFJ_lo]
  have hfacE_lo : (3.8099e-20 : ℝ) < hbar ^ 2 / (2 * me) / eCharge := by norm_num [hbar, me, eCharge]
  have hfacE_hi : hbar ^ 2 / (2 * me) / eCharge < (3.8101e-20 : ℝ) := by norm_num [hbar, me, eCharge]
  have hEF5_eq : hbar ^ 2 * kF5 ^ 2 / (2 * me) / eCharge = (hbar ^ 2 / (2 * me) / eCharge) * kF5 ^ 2 := by
    ring
  -- Energy hierarchy bounds
  have hrot_lo : (3.82e-5 : ℝ) < 2 * (0.15471 - 0.00087 / 2) * cmToEv := by
    norm_num [cmToEv, hPlanck, cLight, eCharge]
  have hrot_hi : 2 * (0.15471 - 0.00087 / 2) * cmToEv < (3.83e-5 : ℝ) := by
    norm_num [cmToEv, hPlanck, cLight, eCharge]
  have hvib_lo : (0.01954 : ℝ) < (159.124 - 2 * 0.725) * cmToEv := by
    norm_num [cmToEv, hPlanck, cLight, eCharge]
  have hvib_hi : (159.124 - 2 * 0.725) * cmToEv < (0.01956 : ℝ) := by
    norm_num [cmToEv, hPlanck, cLight, eCharge]
  have hTm_lo : (0.03196 : ℝ) < kB * 370.944 / eCharge := by norm_num [kB, eCharge]
  have hTm_hi : kB * 370.944 / eCharge < (0.03197 : ℝ) := by norm_num [kB, eCharge]
  have hTb_lo : (0.09961 : ℝ) < kB * 1156.09 / eCharge := by norm_num [kB, eCharge]
  have hTb_hi : kB * 1156.09 / eCharge < (0.09964 : ℝ) := by norm_num [kB, eCharge]
  refine ⟨by linarith only [hsq3_lo], by linarith only [hsq3_hi],
    by linarith only [hne298_lo], by linarith only [hne298_hi],
    by norm_num [ne298, uAmu], by norm_num [ne298, uAmu],
    by linarith only [hrs298_lo], by linarith only [hrs298_hi],
    by rw [lt_div_iff₀ ha0_pos]; nlinarith only [hrs298_lo, ha0_hi],
    by rw [div_lt_iff₀ ha0_pos]; nlinarith only [hrs298_hi, ha0_lo],
    by linarith only [hkF_lo], by linarith only [hkF_hi],
    hEF298_lo, hEF298_hi,
    by rw [lt_div_iff₀ (by norm_num [kB])]; dsimp [kB]; linarith only [hEFJ_lo],
    by rw [div_lt_iff₀ (by norm_num [kB])]; dsimp [kB]; linarith only [hEFJ_hi],
    hchi_lo, hchi_hi,
    by norm_num [ne5, uAmu], by norm_num [ne5, uAmu],
    by rw [lt_div_iff₀ ha0_pos]; nlinarith only [hrs5_lo, ha0_hi],
    by rw [div_lt_iff₀ ha0_pos]; nlinarith only [hrs5_hi, ha0_lo],
    by rw [hEF5_eq]; nlinarith only [hfacE_lo, hkF5_2_lo],
    by rw [hEF5_eq]; nlinarith only [hfacE_lo, hfacE_hi, hkF5_2_lo, hkF5_2_hi],
    hrot_lo, hrot_hi, hvib_lo, hvib_hi, hTm_lo, hTm_hi, hTb_lo, hTb_hi,
    by linarith only [hrot_hi, hvib_lo], by linarith only [hvib_hi, hTm_lo],
    by linarith only [hTm_hi, hTb_lo], by linarith only [hTb_hi],
    by norm_num, by linarith only [hEF298_lo], by linarith only [hEF298_hi],
    by norm_num, by norm_num⟩

/-! ### 5. Composite bosonic statistics of `²³Na`, `²³Na₂` `5:3` alternation, and Table 11 scales -/

/-- **Composite bosonic statistics of monoisotopic `²³Na` (`11p + 12n + 11e = 34` fermions →
`(-1)^34 = +1`), fermionic `²³Na⁺` (`33` fermions), `²³Na₂` nuclear-spin statistical weights
(`(2I+1)² = 16 = 10 + 6`, odd:even `10:6 = 5:3`), and Table 11 27-decade length hierarchy.** -/
theorem sodium_composite_boson_statistics_and_scale_hierarchy :
    Odd (11 + 12 : ℕ) ∧
      Even (23 + 11 : ℕ) ∧
      ((-1 : ℤ) ^ (23 + 11 : ℕ) = 1) ∧
      Odd (23 + 10 : ℕ) ∧
      ((10 : ℕ) + 6 = 4 ^ 2) ∧
      ((10 : ℚ) / 6 = 5 / 3) ∧
      (7.54e-37 : ℝ) < 1.38e-36 ∧
      (1.38e-36 : ℝ) < 2.82e-15 ∧
      (2.82e-15 : ℝ) < 3.86e-13 ∧
      (3.86e-13 : ℝ) < 4.81e-12 ∧
      (4.81e-12 : ℝ) < 8.65e-12 ∧
      (8.65e-12 : ℝ) < 4.80e-11 ∧
      (4.80e-11 : ℝ) < 2.11e-10 ∧
      (2.11e-10 : ℝ) < 2.44e-10 ∧
      (2.44e-10 : ℝ) < 3.079e-10 ∧
      (3.079e-10 : ℝ) < 3.598e-10 ∧
      (3.598e-10 : ℝ) < 3.716e-10 ∧
      (3.716e-10 : ℝ) < 4.291e-10 := by
  refine ⟨⟨11, by norm_num⟩, ⟨17, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩,
    by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end DoubleSpacetimeTheory
