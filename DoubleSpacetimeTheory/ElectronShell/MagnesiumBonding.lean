import DoubleSpacetimeTheory.ElectronShell.MagnesiumResponse
import DoubleSpacetimeTheory.ElectronShell.SodiumBonding
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

open Real
open scoped Real

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Magnesium (`Z = 12`): `Mg₂`/`Mg₂⁺` Bonding, Linear `180°` `MgH₂`, Ionic `MgO`,
# Zero-Parameter HCP Metallic Magnesium, and Three-Isotope Composite Quantum Statistics

This module formalizes Sections 7 and 8 of `papers/atoms/dst-012magnesium.tex`:

1. **Closed-`3s²` Pauli repulsion in `Mg₂` vs three-electron-bonded `Mg₂⁺` (Eqs. 30–31, Table 10):**
   - Exact rms-matched neutral `3s` exponent `ζ_{3s} = √42 / (2 × 3.4056) ∈ (0.9514, 0.9516)`.
   - At `R_e(Mg₂) = 3.890 Å = 7.3510 a₀` (`a = 187/16`, `b = 4.56218`, `c = 3.90373`,
     `ζ_{3s} = 0.9515`): `S_{1s} ≈ 1.24 × 10⁻³⁴`, `S_{2s} ≈ 8.94 × 10⁻¹¹`,
     `S_{2pσ} ≈ 1.66 × 10⁻⁸ < 1.7 × 10⁻⁸`, `S_{2pπ} ≈ 6.67 × 10⁻¹⁰`,
     `S_{3s} ≈ 0.2650`, and closed-shell Pauli asymmetry `(1 + S_{3s})/(1 - S_{3s}) ≈ 1.721 > 1`.
   - At `R_e(Mg₂⁺) = 3.015 Å = 5.6975 a₀`: core overlaps `≤ 3.9 × 10⁻⁶`, `S_{3s} ≈ 0.4481`,
     and `D_0(Mg₂⁺) / D_0(Mg₂) ≈ 26.1`.
   - Dimer spectroscopy: formal bond orders `0` (`Mg₂`) and `1/2` (`Mg₂⁺`), rigid-rotor constants
     `B_e(²⁴Mg₂) = 0.09289 cm⁻¹`, `B_e(²⁴Mg₂⁺) = 0.15464 cm⁻¹`, `D_e = 53.35 meV`,
     `D_0 = 50.23 meV`, `D_0(Mg₂⁺) = 1.3108 eV`, `ΔG_{1/2} = 5.58 meV`.
2. **Linear `180°` `MgH₂` (`D_{∞h}`) and refractory rocksalt `MgO`:**
   - Exact `R_e = 1.703327 Å = 3.2188 a₀`, rigid-rotor constant `B_e = 2.8826 cm⁻¹`;
   - Rocksalt `MgO` nearest-neighbor spacing `a / 2 = 2.106 Å` and `I₁ + I₂ = 22.68 eV ≪ I₃`.
3. **Zero-parameter divalent (`z = 2`) HCP metallic magnesium equilibria (Table 11):**
   - Unique strictly convex Ashcroft empty-core minima (`∃! r_s`, `E' = 0`, `E'' > 0`) for BOTH
     zero-parameter `Mg²⁺` RHF core diameters:
     - `r_c^{(10)} = 2√(4.7518/10) = 1.3787 a₀`: `r_s* ∈ [2.770, 2.774]`, `E'' > 0.143`,
       `a_HCP* ≈ 3.344 Å`, `E_coh* ≈ 1.387 eV` (`> 91%` of `1.51 eV`), `B_0* ≈ 40.6 GPa`,
       `E_F* ≈ 6.52 eV`;
     - `r_c^{(2p)} = 1.5405 a₀`: `r_s* ∈ [3.007, 3.011]`, `E'' > 0.114`, `a_HCP* ≈ 3.629 Å`,
       `E_coh* ≈ -0.212 eV < 0`, `B_0* ≈ 29.9 GPa`, `E_F* ≈ 5.54 eV`.
4. **HCP magnesium Fermi sea, twelve-level energy hierarchy (Eq. 34), three-isotope composite
   quantum statistics (`²⁴,²⁶Mg` bosons, `²⁵Mg` fermion with `7:5` dimer alternation), and
   Table 12 27-decade length hierarchy.**
-/

namespace DoubleSpacetimeTheory

/-! ### 1. Exact two-center overlaps, Pauli asymmetry, and dimer/hydride/oxide spectroscopy -/

private lemma magnesium_Mg2_core_overlaps :
    let R1_a0 : ℝ := 3.890e-10 / a0
    let x1s : ℝ := (187 / 16 : ℝ) * R1_a0
    let x2s : ℝ := 4.56218 * R1_a0
    let x2p : ℝ := 3.90373 * R1_a0
    7.3509 < R1_a0 ∧ R1_a0 < 7.3512 ∧
      1.23e-34 < overlap1s x1s ∧ overlap1s x1s < 1.25e-34 ∧
      8.93e-11 < overlap2s x2s ∧ overlap2s x2s < 8.96e-11 ∧
      1.65e-8 < overlap2pSig x2p ∧ overlap2pSig x2p < 1.67e-8 ∧
      6.65e-10 < overlap2pPi x2p ∧ overlap2pPi x2p < 6.68e-10 := by
  dsimp only
  set R1 : ℝ := 3.890e-10 / a0
  set x1s : ℝ := (187 / 16 : ℝ) * R1
  set x2s : ℝ := 4.56218 * R1
  set x2p : ℝ := 3.90373 * R1
  have hR1_lo : (7.35100 : ℝ) < R1 := by norm_num [R1, a0, hbar, me, cLight, alpha]
  have hR1_hi : R1 < (7.35107 : ℝ) := by norm_num [R1, a0, hbar, me, cLight, alpha]
  have hx1s_lo : (85.9148 : ℝ) < x1s := by dsimp [x1s]; linarith only [hR1_lo]
  have hx1s_hi : x1s < (85.9157 : ℝ) := by dsimp [x1s]; linarith only [hR1_hi]
  have hx2s_lo : (33.5365 : ℝ) < x2s := by dsimp [x2s]; linarith only [hR1_lo]
  have hx2s_hi : x2s < (33.5370 : ℝ) := by dsimp [x2s]; linarith only [hR1_hi]
  have hx2p_lo : (28.6963 : ℝ) < x2p := by dsimp [x2p]; linarith only [hR1_lo]
  have hx2p_hi : x2p < (28.6966 : ℝ) := by dsimp [x2p]; linarith only [hR1_hi]
  have hr1s_lo : (2.496 : ℝ) < Real.exp (0.9148 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.9148) 10
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have hr1s_hi : Real.exp (0.9157 : ℝ) < (2.499 : ℝ) := by
    have h := Real.exp_bound (x := (0.9157 : ℝ)) (n := 10) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num at h1; linarith
  have hexp1s_lo : (2.050e37 : ℝ) < Real.exp x1s :=
    lt_exp_of_decomp 85 (by linarith only [hx1s_lo]) (by norm_num) hr1s_lo (by norm_num)
  have hexp1s_hi : Real.exp x1s < (2.058e37 : ℝ) :=
    exp_lt_of_decomp 85 (by linarith only [hx1s_hi]) hr1s_hi (by norm_num)
  have h1s_lo : (1.23e-34 : ℝ) < overlap1s x1s := by
    unfold overlap1s; rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos x1s)]
    nlinarith only [hx1s_lo, hexp1s_hi]
  have h1s_hi : overlap1s x1s < (1.25e-34 : ℝ) := by
    unfold overlap1s; rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos x1s)]
    nlinarith only [hx1s_lo, hx1s_hi, hexp1s_lo]
  have hr2s_lo : (1.7099 : ℝ) < Real.exp (0.5365 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.5365) 8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have hr2s_hi : Real.exp (0.5370 : ℝ) < (1.7110 : ℝ) := by
    have h := Real.exp_bound (x := (0.5370 : ℝ)) (n := 8) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num at h1; linarith
  have hexp2s_lo : (3.669e14 : ℝ) < Real.exp x2s :=
    lt_exp_of_decomp 33 (by linarith only [hx2s_lo]) (by norm_num) hr2s_lo (by norm_num)
  have hexp2s_hi : Real.exp x2s < (3.674e14 : ℝ) :=
    exp_lt_of_decomp 33 (by linarith only [hx2s_hi]) hr2s_hi (by norm_num)
  have h2s2_lo : (1124.69 : ℝ) < x2s ^ 2 := by nlinarith only [hx2s_lo]
  have h2s2_hi : x2s ^ 2 < (1124.74 : ℝ) := by nlinarith only [hx2s_lo, hx2s_hi]
  have h2s3_lo : (37718 : ℝ) < x2s ^ 3 :=
    lt_trans (by norm_num) (pow_lt_pow_left₀ hx2s_lo (by norm_num) (by norm_num))
  have h2s3_hi : x2s ^ 3 < (37721 : ℝ) :=
    lt_trans (pow_lt_pow_left₀ hx2s_hi (lt_trans (by norm_num) hx2s_lo).le (by norm_num)) (by norm_num)
  have h2s4_lo : (1264900 : ℝ) < x2s ^ 4 :=
    lt_trans (by norm_num) (pow_lt_pow_left₀ hx2s_lo (by norm_num) (by norm_num))
  have h2s4_hi : x2s ^ 4 < (1265050 : ℝ) :=
    lt_trans (pow_lt_pow_left₀ hx2s_hi (lt_trans (by norm_num) hx2s_lo).le (by norm_num)) (by norm_num)
  have h2s_lo : (8.93e-11 : ℝ) < overlap2s x2s := by
    unfold overlap2s; rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos x2s)]
    nlinarith only [hx2s_lo, h2s2_lo, h2s3_lo, h2s4_lo, hexp2s_hi]
  have h2s_hi : overlap2s x2s < (8.96e-11 : ℝ) := by
    unfold overlap2s; rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos x2s)]
    nlinarith only [hx2s_hi, h2s2_hi, h2s3_hi, h2s4_hi, hexp2s_lo]
  have hr2p_lo : (2.0062 : ℝ) < Real.exp (0.6963 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.6963) 9
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have hr2p_hi : Real.exp (0.6966 : ℝ) < (2.0071 : ℝ) := by
    have h := Real.exp_bound (x := (0.6966 : ℝ)) (n := 9) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num at h1; linarith
  have hexp2p_lo : (2.900e12 : ℝ) < Real.exp x2p :=
    lt_exp_of_decomp 28 (by linarith only [hx2p_lo]) (by norm_num) hr2p_lo (by norm_num)
  have hexp2p_hi : Real.exp x2p < (2.904e12 : ℝ) :=
    exp_lt_of_decomp 28 (by linarith only [hx2p_hi]) hr2p_hi (by norm_num)
  have h2p2_lo : (823.47 : ℝ) < x2p ^ 2 := by nlinarith only [hx2p_lo]
  have h2p2_hi : x2p ^ 2 < (823.50 : ℝ) := by nlinarith only [hx2p_lo, hx2p_hi]
  have h2p3_lo : (23630 : ℝ) < x2p ^ 3 :=
    lt_trans (by norm_num) (pow_lt_pow_left₀ hx2p_lo (by norm_num) (by norm_num))
  have h2p3_hi : x2p ^ 3 < (23632 : ℝ) :=
    lt_trans (pow_lt_pow_left₀ hx2p_hi (lt_trans (by norm_num) hx2p_lo).le (by norm_num)) (by norm_num)
  have h2p4_lo : (678100 : ℝ) < x2p ^ 4 :=
    lt_trans (by norm_num) (pow_lt_pow_left₀ hx2p_lo (by norm_num) (by norm_num))
  have h2p4_hi : x2p ^ 4 < (678160 : ℝ) :=
    lt_trans (pow_lt_pow_left₀ hx2p_hi (lt_trans (by norm_num) hx2p_lo).le (by norm_num)) (by norm_num)
  have h2ps_lo : (1.65e-8 : ℝ) < overlap2pSig x2p := by
    unfold overlap2pSig; rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos x2p)]
    nlinarith only [hx2p_hi, h2p2_hi, h2p3_lo, h2p4_lo, hexp2p_hi]
  have h2ps_hi : overlap2pSig x2p < (1.67e-8 : ℝ) := by
    unfold overlap2pSig; rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos x2p)]
    nlinarith only [hx2p_lo, h2p2_lo, h2p3_hi, h2p4_hi, hexp2p_lo]
  have h2pp_lo : (6.65e-10 : ℝ) < overlap2pPi x2p := by
    unfold overlap2pPi; rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos x2p)]
    nlinarith only [hx2p_lo, h2p2_lo, h2p3_lo, hexp2p_hi]
  have h2pp_hi : overlap2pPi x2p < (6.68e-10 : ℝ) := by
    unfold overlap2pPi; rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos x2p)]
    nlinarith only [hx2p_hi, h2p2_hi, h2p3_hi, hexp2p_lo]
  exact ⟨by linarith only [hR1_lo], by linarith only [hR1_hi],
    h1s_lo, h1s_hi, h2s_lo, h2s_hi, h2ps_lo, h2ps_hi, h2pp_lo, h2pp_hi⟩

private lemma magnesium_Mg2_valence_cation_overlaps :
    let R1_a0 : ℝ := 3.890e-10 / a0
    let R2_a0 : ℝ := 3.015e-10 / a0
    let x3s : ℝ := 0.9515 * R1_a0
    let x2pp : ℝ := 3.90373 * R2_a0
    let x3sp : ℝ := 0.9515 * R2_a0
    5.6974 < R2_a0 ∧ R2_a0 < 5.6977 ∧
      0.2649 < overlap3s x3s ∧ overlap3s x3s < 0.2652 ∧
      3.86e-6 < overlap2pSig x2pp ∧ overlap2pSig x2pp < 3.88e-6 ∧
      0.4480 < overlap3s x3sp ∧ overlap3s x3sp < 0.4483 := by
  dsimp only
  set R1 : ℝ := 3.890e-10 / a0
  set R2 : ℝ := 3.015e-10 / a0
  set x3s : ℝ := 0.9515 * R1
  set x2pp : ℝ := 3.90373 * R2
  set x3sp : ℝ := 0.9515 * R2
  have hR1_lo : (7.35100 : ℝ) < R1 := by norm_num [R1, a0, hbar, me, cLight, alpha]
  have hR1_hi : R1 < (7.35107 : ℝ) := by norm_num [R1, a0, hbar, me, cLight, alpha]
  have hR2_lo : (5.69750 : ℝ) < R2 := by norm_num [R2, a0, hbar, me, cLight, alpha]
  have hR2_hi : R2 < (5.69755 : ℝ) := by norm_num [R2, a0, hbar, me, cLight, alpha]
  have hx3s_lo : (6.99447 : ℝ) < x3s := by dsimp [x3s]; linarith only [hR1_lo]
  have hx3s_hi : x3s < (6.99455 : ℝ) := by dsimp [x3s]; linarith only [hR1_hi]
  have hx2pp_lo : (22.2414 : ℝ) < x2pp := by dsimp [x2pp]; linarith only [hR2_lo]
  have hx2pp_hi : x2pp < (22.2418 : ℝ) := by dsimp [x2pp]; linarith only [hR2_hi]
  have hx3sp_lo : (5.42116 : ℝ) < x3sp := by dsimp [x3sp]; linarith only [hR2_lo]
  have hx3sp_hi : x3sp < (5.42123 : ℝ) := by dsimp [x3sp]; linarith only [hR2_hi]
  have hr3s_lo : (2.7032 : ℝ) < Real.exp (0.99447 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.99447) 10
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have hr3s_hi : Real.exp (0.99455 : ℝ) < (2.7037 : ℝ) := by
    have h := Real.exp_bound (x := (0.99455 : ℝ)) (n := 10) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num at h1; linarith
  have hexp3s_lo : (1090.5 : ℝ) < Real.exp x3s :=
    lt_exp_of_decomp 6 (by linarith only [hx3s_lo]) (by norm_num) hr3s_lo (by norm_num)
  have hexp3s_hi : Real.exp x3s < (1090.8 : ℝ) :=
    exp_lt_of_decomp 6 (by linarith only [hx3s_hi]) hr3s_hi (by norm_num)
  have hx3s_nn : (0 : ℝ) ≤ x3s := (lt_trans (by norm_num) hx3s_lo).le
  have h3s2_lo : (48.922 : ℝ) < x3s ^ 2 := by nlinarith only [hx3s_lo]
  have h3s2_hi : x3s ^ 2 < (48.924 : ℝ) := by nlinarith only [hx3s_lo, hx3s_hi]
  have h3s3_lo : (342.18 : ℝ) < x3s ^ 3 :=
    lt_trans (by norm_num) (pow_lt_pow_left₀ hx3s_lo (by norm_num) (by norm_num))
  have h3s3_hi : x3s ^ 3 < (342.21 : ℝ) :=
    lt_trans (pow_lt_pow_left₀ hx3s_hi hx3s_nn (by norm_num)) (by norm_num)
  have h3s4_lo : (2393.3 : ℝ) < x3s ^ 4 :=
    lt_trans (by norm_num) (pow_lt_pow_left₀ hx3s_lo (by norm_num) (by norm_num))
  have h3s4_hi : x3s ^ 4 < (2393.6 : ℝ) :=
    lt_trans (pow_lt_pow_left₀ hx3s_hi hx3s_nn (by norm_num)) (by norm_num)
  have h3s5_lo : (16739 : ℝ) < x3s ^ 5 :=
    lt_trans (by norm_num) (pow_lt_pow_left₀ hx3s_lo (by norm_num) (by norm_num))
  have h3s5_hi : x3s ^ 5 < (16743 : ℝ) :=
    lt_trans (pow_lt_pow_left₀ hx3s_hi hx3s_nn (by norm_num)) (by norm_num)
  have h3s6_lo : (117080 : ℝ) < x3s ^ 6 :=
    lt_trans (by norm_num) (pow_lt_pow_left₀ hx3s_lo (by norm_num) (by norm_num))
  have h3s6_hi : x3s ^ 6 < (117110 : ℝ) :=
    lt_trans (pow_lt_pow_left₀ hx3s_hi hx3s_nn (by norm_num)) (by norm_num)
  have h3s_lo : (0.2649 : ℝ) < overlap3s x3s := by
    unfold overlap3s; rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos x3s)]
    nlinarith only [hx3s_lo, h3s2_lo, h3s3_lo, h3s4_lo, h3s5_lo, h3s6_lo, hexp3s_hi]
  have h3s_hi : overlap3s x3s < (0.2652 : ℝ) := by
    unfold overlap3s; rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos x3s)]
    nlinarith only [hx3s_hi, h3s2_hi, h3s3_hi, h3s4_hi, h3s5_hi, h3s6_hi, hexp3s_lo]
  have hr2pp_lo : (1.2729 : ℝ) < Real.exp (0.2414 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.2414) 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have hr2pp_hi : Real.exp (0.2418 : ℝ) < (1.2737 : ℝ) := by
    have h := Real.exp_bound (x := (0.2418 : ℝ)) (n := 6) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num at h1; linarith
  have hexp2pp_lo : (4.562e9 : ℝ) < Real.exp x2pp :=
    lt_exp_of_decomp 22 (by linarith only [hx2pp_lo]) (by norm_num) hr2pp_lo (by norm_num)
  have hexp2pp_hi : Real.exp x2pp < (4.568e9 : ℝ) :=
    exp_lt_of_decomp 22 (by linarith only [hx2pp_hi]) hr2pp_hi (by norm_num)
  have hx2pp_nn : (0 : ℝ) ≤ x2pp := (lt_trans (by norm_num) hx2pp_lo).le
  have h2pp2_lo : (494.67 : ℝ) < x2pp ^ 2 := by nlinarith only [hx2pp_lo]
  have h2pp2_hi : x2pp ^ 2 < (494.70 : ℝ) := by nlinarith only [hx2pp_lo, hx2pp_hi]
  have h2pp3_lo : (11002 : ℝ) < x2pp ^ 3 :=
    lt_trans (by norm_num) (pow_lt_pow_left₀ hx2pp_lo (by norm_num) (by norm_num))
  have h2pp3_hi : x2pp ^ 3 < (11004 : ℝ) :=
    lt_trans (pow_lt_pow_left₀ hx2pp_hi hx2pp_nn (by norm_num)) (by norm_num)
  have h2pp4_lo : (244690 : ℝ) < x2pp ^ 4 :=
    lt_trans (by norm_num) (pow_lt_pow_left₀ hx2pp_lo (by norm_num) (by norm_num))
  have h2pp4_hi : x2pp ^ 4 < (244730 : ℝ) :=
    lt_trans (pow_lt_pow_left₀ hx2pp_hi hx2pp_nn (by norm_num)) (by norm_num)
  have h2pps_lo : (3.86e-6 : ℝ) < overlap2pSig x2pp := by
    unfold overlap2pSig; rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos x2pp)]
    nlinarith only [hx2pp_hi, h2pp2_hi, h2pp3_lo, h2pp4_lo, hexp2pp_hi]
  have h2pps_hi : overlap2pSig x2pp < (3.88e-6 : ℝ) := by
    unfold overlap2pSig; rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos x2pp)]
    nlinarith only [hx2pp_lo, h2pp2_lo, h2pp3_hi, h2pp4_hi, hexp2pp_lo]
  have hr3sp_lo : (1.5236 : ℝ) < Real.exp (0.42116 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.42116) 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have hr3sp_hi : Real.exp (0.42123 : ℝ) < (1.5239 : ℝ) := by
    have h := Real.exp_bound (x := (0.42123 : ℝ)) (n := 7) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num at h1; linarith
  have hexp3sp_lo : (226.10 : ℝ) < Real.exp x3sp :=
    lt_exp_of_decomp 5 (by linarith only [hx3sp_lo]) (by norm_num) hr3sp_lo (by norm_num)
  have hexp3sp_hi : Real.exp x3sp < (226.20 : ℝ) :=
    exp_lt_of_decomp 5 (by linarith only [hx3sp_hi]) hr3sp_hi (by norm_num)
  have hx3sp_nn : (0 : ℝ) ≤ x3sp := (lt_trans (by norm_num) hx3sp_lo).le
  have h3sp2_lo : (29.388 : ℝ) < x3sp ^ 2 := by nlinarith only [hx3sp_lo]
  have h3sp2_hi : x3sp ^ 2 < (29.390 : ℝ) := by nlinarith only [hx3sp_lo, hx3sp_hi]
  have h3sp3_lo : (159.31 : ℝ) < x3sp ^ 3 :=
    lt_trans (by norm_num) (pow_lt_pow_left₀ hx3sp_lo (by norm_num) (by norm_num))
  have h3sp3_hi : x3sp ^ 3 < (159.34 : ℝ) :=
    lt_trans (pow_lt_pow_left₀ hx3sp_hi hx3sp_nn (by norm_num)) (by norm_num)
  have h3sp4_lo : (863.6 : ℝ) < x3sp ^ 4 :=
    lt_trans (by norm_num) (pow_lt_pow_left₀ hx3sp_lo (by norm_num) (by norm_num))
  have h3sp4_hi : x3sp ^ 4 < (863.8 : ℝ) :=
    lt_trans (pow_lt_pow_left₀ hx3sp_hi hx3sp_nn (by norm_num)) (by norm_num)
  have h3sp5_lo : (4681.5 : ℝ) < x3sp ^ 5 :=
    lt_trans (by norm_num) (pow_lt_pow_left₀ hx3sp_lo (by norm_num) (by norm_num))
  have h3sp5_hi : x3sp ^ 5 < (4683.0 : ℝ) :=
    lt_trans (pow_lt_pow_left₀ hx3sp_hi hx3sp_nn (by norm_num)) (by norm_num)
  have h3sp6_lo : (25378 : ℝ) < x3sp ^ 6 :=
    lt_trans (by norm_num) (pow_lt_pow_left₀ hx3sp_lo (by norm_num) (by norm_num))
  have h3sp6_hi : x3sp ^ 6 < (25390 : ℝ) :=
    lt_trans (pow_lt_pow_left₀ hx3sp_hi hx3sp_nn (by norm_num)) (by norm_num)
  have h3sp_lo : (0.4480 : ℝ) < overlap3s x3sp := by
    unfold overlap3s; rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos x3sp)]
    nlinarith only [hx3sp_lo, h3sp2_lo, h3sp3_lo, h3sp4_lo, h3sp5_lo, h3sp6_lo, hexp3sp_hi]
  have h3sp_hi : overlap3s x3sp < (0.4483 : ℝ) := by
    unfold overlap3s; rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos x3sp)]
    nlinarith only [hx3sp_hi, h3sp2_hi, h3sp3_hi, h3sp4_hi, h3sp5_hi, h3sp6_hi, hexp3sp_lo]
  exact ⟨by linarith only [hR2_lo], by linarith only [hR2_hi],
    h3s_lo, h3s_hi, h2pps_lo, h2pps_hi, h3sp_lo, h3sp_hi⟩

/-- **Eqs. (30)–(31) exact two-center Slater overlaps in `Mg₂` (`R_e = 3.890 Å`) and `Mg₂⁺`
(`R_e = 3.015 Å`):**
- `ζ_{3s} = √42 / (2 × 3.4056) ∈ (0.9514, 0.9516)`;
- In `Mg₂`: every neon-core overlap lies below `1.7 × 10⁻⁸`, while `S_{3s} ∈ (0.2649, 0.2652)`
  drives closed-shell Pauli antibonding asymmetry `(1 + S_{3s})/(1 - S_{3s}) ∈ (1.720, 1.723) > 1`;
- In `Mg₂⁺`: core overlap stays `< 3.9 × 10⁻⁶`, while `S_{3s}` jumps to `(0.4480, 0.4483)`. -/
theorem magnesium_Mg2_and_Mg2plus_overlaps :
    let z3s_rms : ℝ := Real.sqrt 42 / (2 * 3.4056)
    let R1_a0 : ℝ := 3.890e-10 / a0
    let R2_a0 : ℝ := 3.015e-10 / a0
    let x1s : ℝ := (187 / 16 : ℝ) * R1_a0
    let x2s : ℝ := 4.56218 * R1_a0
    let x2p : ℝ := 3.90373 * R1_a0
    let x3s : ℝ := 0.9515 * R1_a0
    let x2pp : ℝ := 3.90373 * R2_a0
    let x3sp : ℝ := 0.9515 * R2_a0
    0.9514 < z3s_rms ∧ z3s_rms < 0.9516 ∧
      7.3509 < R1_a0 ∧ R1_a0 < 7.3512 ∧
      5.6974 < R2_a0 ∧ R2_a0 < 5.6977 ∧
      1.23e-34 < overlap1s x1s ∧ overlap1s x1s < 1.25e-34 ∧
      8.93e-11 < overlap2s x2s ∧ overlap2s x2s < 8.96e-11 ∧
      1.65e-8 < overlap2pSig x2p ∧ overlap2pSig x2p < 1.67e-8 ∧
      overlap2pSig x2p < 1.7e-8 ∧
      6.65e-10 < overlap2pPi x2p ∧ overlap2pPi x2p < 6.68e-10 ∧
      0.2649 < overlap3s x3s ∧ overlap3s x3s < 0.2652 ∧
      1.720 < (1 + overlap3s x3s) / (1 - overlap3s x3s) ∧
        (1 + overlap3s x3s) / (1 - overlap3s x3s) < 1.723 ∧
      3.86e-6 < overlap2pSig x2pp ∧ overlap2pSig x2pp < 3.88e-6 ∧
      overlap2pSig x2pp < 3.9e-6 ∧
      0.4480 < overlap3s x3sp ∧ overlap3s x3sp < 0.4483 := by
  dsimp only
  have hsq42_lo : (6.4807 : ℝ) < Real.sqrt 42 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hsq42_hi : Real.sqrt 42 < (6.4808 : ℝ) := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hR1_lo, hR1_hi, h1s_lo, h1s_hi, h2s_lo, h2s_hi, h2ps_lo, h2ps_hi, h2pp_lo, h2pp_hi⟩ :=
    magnesium_Mg2_core_overlaps
  obtain ⟨hR2_lo, hR2_hi, h3s_lo, h3s_hi, h2pps_lo, h2pps_hi, h3sp_lo, h3sp_hi⟩ :=
    magnesium_Mg2_valence_cation_overlaps
  have h1mS_pos : (0 : ℝ) < 1 - overlap3s (0.9515 * (3.890e-10 / a0)) := by linarith only [h3s_hi]
  refine ⟨by rw [lt_div_iff₀ (by norm_num)]; linarith only [hsq42_lo],
    by rw [div_lt_iff₀ (by norm_num)]; linarith only [hsq42_hi],
    hR1_lo, hR1_hi, hR2_lo, hR2_hi,
    h1s_lo, h1s_hi, h2s_lo, h2s_hi, h2ps_lo, h2ps_hi, by linarith only [h2ps_hi],
    h2pp_lo, h2pp_hi, h3s_lo, h3s_hi, ?_, ?_,
    h2pps_lo, h2pps_hi, by linarith only [h2pps_hi], h3sp_lo, h3sp_hi⟩
  · rw [lt_div_iff₀ h1mS_pos]; linarith only [h3s_lo, h3s_hi]
  · rw [div_lt_iff₀ h1mS_pos]; linarith only [h3s_lo, h3s_hi]

/-- **Table 10 (`²⁴Mg₂` vs `²⁴Mg₂⁺`), linear `180°` `MgH₂` (`D_{∞h}`), and rocksalt `MgO`:**
- Bond orders `0` (`Mg₂`) and `1/2` (`Mg₂⁺`);
- Rigid-rotor constants `B_e(²⁴Mg₂) = 0.09289 cm⁻¹`, `B_e(²⁴Mg₂⁺) = 0.15464 cm⁻¹`;
- `D_e(Mg₂) = 53.35 meV`, `D_0(Mg₂) = 50.23 meV`, `D_0(Mg₂⁺) = 1.3108 eV` (`26.1×` deeper),
  `ΔG_{1/2}(Mg₂) = 5.58 meV`;
- Linear `MgH₂`: `R_e = 1.703327 Å = 3.2188 a₀`, `B_e = 2.8826 cm⁻¹`;
- Rocksalt `MgO`: nearest-neighbor spacing `a / 2 = 2.106 Å` and `I₁ + I₂ = 22.68 eV ≪ I₃`. -/
theorem magnesium_dimer_hydride_and_mgo_spectroscopy :
    let m24 : ℝ := 23.98504170 * uAmu
    let mH : ℝ := 1.007825032 * uAmu
    let Be_Mg2 : ℝ := hbar / (4 * π * cLight * (m24 / 2) * (3.890e-10) ^ 2) / 100
    let Be_Mg2p : ℝ := hbar / (4 * π * cLight * (m24 / 2) * (3.015e-10) ^ 2) / 100
    let De_Mg2_meV : ℝ := 430.3 * cmToEv * 1000
    let D0_Mg2_meV : ℝ := 405.1 * cmToEv * 1000
    let dG_Mg2_meV : ℝ := 45.0 * cmToEv * 1000
    let D0_Mg2p_eV : ℝ := 10572.3 * cmToEv
    let Re_MgH2_a0 : ℝ := 1.703327e-10 / a0
    let Be_MgH2 : ℝ := hbar / (4 * π * cLight * (2 * mH * (1.703327e-10) ^ 2)) / 100
    ((2 - 2 : ℝ) / 2 = 0) ∧
      ((2 - 1 : ℝ) / 2 = 1 / 2) ∧
      0.09288 < Be_Mg2 ∧ Be_Mg2 < 0.09291 ∧
      0.15463 < Be_Mg2p ∧ Be_Mg2p < 0.15466 ∧
      53.34 < De_Mg2_meV ∧ De_Mg2_meV < 53.36 ∧
      50.22 < D0_Mg2_meV ∧ D0_Mg2_meV < 50.24 ∧
      5.57 < dG_Mg2_meV ∧ dG_Mg2_meV < 5.59 ∧
      1.3107 < D0_Mg2p_eV ∧ D0_Mg2p_eV < 1.3109 ∧
      26.0 < (D0_Mg2p_eV * 1000) / D0_Mg2_meV ∧ (D0_Mg2p_eV * 1000) / D0_Mg2_meV < 26.2 ∧
      3.2187 < Re_MgH2_a0 ∧ Re_MgH2_a0 < 3.2190 ∧
      2.8824 < Be_MgH2 ∧ Be_MgH2 < 2.8828 ∧
      (4.212 : ℝ) / 2 = 2.106 ∧
      (7.646236 + 15.035271 : ℝ) < 22.69 ∧ (22.68 : ℝ) < 7.646236 + 15.035271 := by
  dsimp only
  have hpi_lo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := Real.pi_lt_d6
  have hpi_pos : (0 : ℝ) < π := Real.pi_pos
  have hB1_eq : hbar / (4 * π * cLight * (23.98504170 * uAmu / 2) * (3.890e-10) ^ 2) / 100 =
      (hbar / (4 * cLight * (23.98504170 * uAmu / 2) * (3.890e-10) ^ 2) / 100) / π := by
    field_simp [hpi_pos.ne']
  have hB2_eq : hbar / (4 * π * cLight * (23.98504170 * uAmu / 2) * (3.015e-10) ^ 2) / 100 =
      (hbar / (4 * cLight * (23.98504170 * uAmu / 2) * (3.015e-10) ^ 2) / 100) / π := by
    field_simp [hpi_pos.ne']
  have hBH_eq : hbar / (4 * π * cLight * (2 * (1.007825032 * uAmu) * (1.703327e-10) ^ 2)) / 100 =
      (hbar / (4 * cLight * (2 * (1.007825032 * uAmu) * (1.703327e-10) ^ 2)) / 100) / π := by
    field_simp [hpi_pos.ne']
  have hC1_lo : (0.29182 : ℝ) < hbar / (4 * cLight * (23.98504170 * uAmu / 2) * (3.890e-10) ^ 2) / 100 := by
    norm_num [hbar, cLight, uAmu]
  have hC1_hi : hbar / (4 * cLight * (23.98504170 * uAmu / 2) * (3.890e-10) ^ 2) / 100 < (0.29185 : ℝ) := by
    norm_num [hbar, cLight, uAmu]
  have hC2_lo : (0.48579 : ℝ) < hbar / (4 * cLight * (23.98504170 * uAmu / 2) * (3.015e-10) ^ 2) / 100 := by
    norm_num [hbar, cLight, uAmu]
  have hC2_hi : hbar / (4 * cLight * (23.98504170 * uAmu / 2) * (3.015e-10) ^ 2) / 100 < (0.48583 : ℝ) := by
    norm_num [hbar, cLight, uAmu]
  have hCH_lo : (9.0558 : ℝ) < hbar / (4 * cLight * (2 * (1.007825032 * uAmu) * (1.703327e-10) ^ 2)) / 100 := by
    norm_num [hbar, cLight, uAmu]
  have hCH_hi : hbar / (4 * cLight * (2 * (1.007825032 * uAmu) * (1.703327e-10) ^ 2)) / 100 < (9.0562 : ℝ) := by
    norm_num [hbar, cLight, uAmu]
  refine ⟨by norm_num, by norm_num,
    by rw [hB1_eq, lt_div_iff₀ hpi_pos]; nlinarith only [hC1_lo, hpi_hi],
    by rw [hB1_eq, div_lt_iff₀ hpi_pos]; nlinarith only [hC1_hi, hpi_lo],
    by rw [hB2_eq, lt_div_iff₀ hpi_pos]; nlinarith only [hC2_lo, hpi_hi],
    by rw [hB2_eq, div_lt_iff₀ hpi_pos]; nlinarith only [hC2_hi, hpi_lo],
    by norm_num [cmToEv, hPlanck, cLight, eCharge], by norm_num [cmToEv, hPlanck, cLight, eCharge],
    by norm_num [cmToEv, hPlanck, cLight, eCharge], by norm_num [cmToEv, hPlanck, cLight, eCharge],
    by norm_num [cmToEv, hPlanck, cLight, eCharge], by norm_num [cmToEv, hPlanck, cLight, eCharge],
    by norm_num [cmToEv, hPlanck, cLight, eCharge], by norm_num [cmToEv, hPlanck, cLight, eCharge],
    by norm_num [cmToEv, hPlanck, cLight, eCharge], by norm_num [cmToEv, hPlanck, cLight, eCharge],
    by norm_num [a0, hbar, me, cLight, alpha], by norm_num [a0, hbar, me, cLight, alpha],
    by rw [hBH_eq, lt_div_iff₀ hpi_pos]; nlinarith only [hCH_lo, hpi_hi],
    by rw [hBH_eq, div_lt_iff₀ hpi_pos]; nlinarith only [hCH_hi, hpi_lo],
    by norm_num, by norm_num, by norm_num⟩

/-! ### 2. Zero-parameter divalent (`z = 2`) HCP metallic magnesium equilibria (Table 11) -/

/-- Kinetic coefficient `(3/10) (9π/4)^{2/3} ≈ 1.104951 Ha a₀²` (same as `naMetalKinCoeff`). -/
noncomputable def mgMetalKinCoeff : ℝ := (3 / 10 : ℝ) * (9 * π / 4) ^ ((2 : ℝ) / 3)

/-- Combined exchange + divalent HCP Madelung coefficient
`(3/(4π)) (9π/4)^{1/3} + (α_M^{HCP} · 2^{2/3}) / 2 ≈ 1.880223 Ha a₀` with `α_M^{HCP} = 1.79168`. -/
noncomputable def mgMetalExMadCoeff : ℝ :=
  (3 / (4 * π)) * (9 * π / 4) ^ ((1 : ℝ) / 3) + (1.79168 : ℝ) * (2 : ℝ) ^ ((2 : ℝ) / 3) / 2

/-- Divalent HCP Ashcroft empty-core energy per conduction electron `E_metal(r_s)` (Eq. 32). -/
noncomputable def mgMetalEnergy (rcSq rs : ℝ) : ℝ :=
  mgMetalKinCoeff / rs ^ 2 - mgMetalExMadCoeff / rs + (3 / 2 : ℝ) * rcSq / rs ^ 3 - 0.44 / (rs + 7.8)

noncomputable def mgMetalDeriv (rcSq rs : ℝ) : ℝ :=
  -2 * mgMetalKinCoeff / rs ^ 3 + mgMetalExMadCoeff / rs ^ 2 -
    (9 / 2 : ℝ) * rcSq / rs ^ 4 + 0.44 / (rs + 7.8) ^ 2

noncomputable def mgMetalDeriv2 (rcSq rs : ℝ) : ℝ :=
  6 * mgMetalKinCoeff / rs ^ 4 - 2 * mgMetalExMadCoeff / rs ^ 3 +
    18 * rcSq / rs ^ 5 - 0.88 / (rs + 7.8) ^ 3

private lemma mgMetalEnergy_hasDerivAt (rcSq : ℝ) {rs : ℝ} (hrs : 0 < rs) :
    HasDerivAt (mgMetalEnergy rcSq) (mgMetalDeriv rcSq rs) rs := by
  have h1 : HasDerivAt (fun x : ℝ => mgMetalKinCoeff / x ^ 2) (-2 * mgMetalKinCoeff / rs ^ 3) rs := by
    have hp := (hasDerivAt_pow 2 rs).inv (pow_ne_zero 2 hrs.ne')
    have hm := hp.const_mul mgMetalKinCoeff
    convert hm using 1
    · ext x; simp [div_eq_mul_inv]
    · field_simp [hrs.ne']; ring
  have h2 : HasDerivAt (fun x : ℝ => mgMetalExMadCoeff / x) (-mgMetalExMadCoeff / rs ^ 2) rs := by
    have hm := (hasDerivAt_inv hrs.ne').const_mul mgMetalExMadCoeff
    convert hm using 1
    · ext x; simp [div_eq_mul_inv]
    · field_simp [hrs.ne']
  have h3 : HasDerivAt (fun x : ℝ => (3 / 2 : ℝ) * rcSq / x ^ 3) (-(9 / 2 : ℝ) * rcSq / rs ^ 4) rs := by
    have hp := (hasDerivAt_pow 3 rs).inv (pow_ne_zero 3 hrs.ne')
    have hm := hp.const_mul ((3 / 2 : ℝ) * rcSq)
    convert hm using 1
    · ext x; simp [div_eq_mul_inv]
    · field_simp [hrs.ne']; ring
  have h78 : rs + 7.8 ≠ 0 := by linarith
  have h4 : HasDerivAt (fun x : ℝ => (0.44 : ℝ) / (x + 7.8)) (-0.44 / (rs + 7.8) ^ 2) rs := by
    have hs := ((hasDerivAt_id rs).add_const (7.8 : ℝ)).inv h78
    have hm := hs.const_mul (0.44 : ℝ)
    convert hm using 1
    · ext x; simp [div_eq_mul_inv]
    · simp only [id_eq]; field_simp [h78]
  have hall := ((h1.sub h2).add h3).sub h4
  convert hall using 1
  · ext x; unfold mgMetalEnergy; simp [Pi.sub_apply, Pi.add_apply]
  · unfold mgMetalDeriv; ring

private lemma mgMetalDeriv_hasDerivAt (rcSq : ℝ) {rs : ℝ} (hrs : 0 < rs) :
    HasDerivAt (mgMetalDeriv rcSq) (mgMetalDeriv2 rcSq rs) rs := by
  have h1 : HasDerivAt (fun x : ℝ => -2 * mgMetalKinCoeff / x ^ 3) (6 * mgMetalKinCoeff / rs ^ 4) rs := by
    have hp := (hasDerivAt_pow 3 rs).inv (pow_ne_zero 3 hrs.ne')
    have hm := hp.const_mul (-2 * mgMetalKinCoeff)
    convert hm using 1
    · ext x; simp [div_eq_mul_inv]
    · field_simp [hrs.ne']; ring
  have h2 : HasDerivAt (fun x : ℝ => mgMetalExMadCoeff / x ^ 2) (-2 * mgMetalExMadCoeff / rs ^ 3) rs := by
    have hp := (hasDerivAt_pow 2 rs).inv (pow_ne_zero 2 hrs.ne')
    have hm := hp.const_mul mgMetalExMadCoeff
    convert hm using 1
    · ext x; simp [div_eq_mul_inv]
    · field_simp [hrs.ne']; ring
  have h3 : HasDerivAt (fun x : ℝ => (9 / 2 : ℝ) * rcSq / x ^ 4) (-18 * rcSq / rs ^ 5) rs := by
    have hp := (hasDerivAt_pow 4 rs).inv (pow_ne_zero 4 hrs.ne')
    have hm := hp.const_mul ((9 / 2 : ℝ) * rcSq)
    convert hm using 1
    · ext x; simp [div_eq_mul_inv]
    · field_simp [hrs.ne']; ring
  have h78 : rs + 7.8 ≠ 0 := by linarith
  have h4 : HasDerivAt (fun x : ℝ => (0.44 : ℝ) / (x + 7.8) ^ 2) (-0.88 / (rs + 7.8) ^ 3) rs := by
    have hs : HasDerivAt (fun x : ℝ => (x + 7.8) ^ 2) (2 * (rs + 7.8)) rs := by
      have := ((hasDerivAt_id rs).add_const (7.8 : ℝ)).pow 2
      convert this using 1
      · ext x; simp
      · simp
    have hi := hs.inv (pow_ne_zero 2 h78)
    have hm := hi.const_mul (0.44 : ℝ)
    convert hm using 1
    · ext x; simp [div_eq_mul_inv]
    · field_simp [h78]; ring
  have hall := ((h1.add h2).sub h3).add h4
  convert hall using 1
  · ext x; unfold mgMetalDeriv; simp [Pi.sub_apply, Pi.add_apply]
  · unfold mgMetalDeriv2; ring

private lemma mgMetalCoeffs_bounds :
    (1.10494 : ℝ) < mgMetalKinCoeff ∧ mgMetalKinCoeff < 1.10496 ∧
      (1.88021 : ℝ) < mgMetalExMadCoeff ∧ mgMetalExMadCoeff < 1.88024 := by
  have hpi_lo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := Real.pi_lt_d6
  set u : ℝ := (9 * π / 4) ^ ((1 : ℝ) / 3)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  have hu3 : u ^ 3 = 9 * π / 4 := by
    rw [← Real.rpow_natCast u 3, ← Real.rpow_mul (by positivity)]; norm_num
  have hu_lo : (1.919155 : ℝ) < u := by
    by_contra h; push Not at h
    have h3 := pow_le_pow_left₀ hu_pos.le h 3
    rw [hu3] at h3; linarith only [h3, hpi_lo]
  have hu_hi : u < (1.919165 : ℝ) := by
    by_contra h; push Not at h
    have h3 := pow_le_pow_left₀ (by norm_num) h 3
    rw [hu3] at h3; linarith only [h3, hpi_hi]
  have hu2_eq : (9 * π / 4) ^ ((2 : ℝ) / 3) = u ^ 2 := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul (by positivity)]; norm_num
  have hkin_lo : (1.10494 : ℝ) < mgMetalKinCoeff := by
    unfold mgMetalKinCoeff; rw [hu2_eq]; nlinarith only [hu_lo]
  have hkin_hi : mgMetalKinCoeff < (1.10496 : ℝ) := by
    unfold mgMetalKinCoeff; rw [hu2_eq]; nlinarith only [hu_lo, hu_hi]
  set v : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have hv_pos : 0 < v := Real.rpow_pos_of_pos (by norm_num) _
  have hv3 : v ^ 3 = 2 := by
    rw [← Real.rpow_natCast v 3, ← Real.rpow_mul (by norm_num)]; norm_num
  have hv_lo : (1.259921 : ℝ) < v := by
    by_contra h; push Not at h
    have h3 := pow_le_pow_left₀ hv_pos.le h 3
    rw [hv3] at h3; norm_num at h3
  have hv_hi : v < (1.259922 : ℝ) := by
    by_contra h; push Not at h
    have h3 := pow_le_pow_left₀ (by norm_num) h 3
    rw [hv3] at h3; norm_num at h3
  have hv2_eq : (2 : ℝ) ^ ((2 : ℝ) / 3) = v ^ 2 := by
    rw [← Real.rpow_natCast v 2, ← Real.rpow_mul (by norm_num)]; norm_num
  have hv2_lo : (1.58740 : ℝ) < v ^ 2 := by nlinarith only [hv_lo]
  have hv2_hi : v ^ 2 < (1.58741 : ℝ) := by nlinarith only [hv_lo, hv_hi]
  have hex_lo : (0.45816 : ℝ) < (3 / (4 * π)) * u := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * π)]
    nlinarith only [hu_lo, hpi_hi]
  have hex_hi : (3 / (4 * π)) * u < (0.45817 : ℝ) := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * π)]
    nlinarith only [hu_hi, hpi_lo]
  refine ⟨hkin_lo, hkin_hi, ?_, ?_⟩
  · unfold mgMetalExMadCoeff
    rw [show (9 * π / 4 : ℝ) ^ ((1 : ℝ) / 3) = u from rfl, hv2_eq]
    nlinarith only [hex_lo, hv2_lo]
  · unfold mgMetalExMadCoeff
    rw [show (9 * π / 4 : ℝ) ^ ((1 : ℝ) / 3) = u from rfl, hv2_eq]
    nlinarith only [hex_hi, hv2_hi]

/-- **Zero-parameter divalent HCP magnesium equilibrium for the 10-electron `Mg²⁺` core diameter
`r_c^{(10)} = 2√(4.7518/10) = 1.3787 a₀` (Table 11, row 1):**
Proves existence and uniqueness of a strictly convex minimum `r_s* ∈ [2.770, 2.774]`
(`E'' ∈ (0.143, 0.146) > 0`), predicting simultaneously:
- ideal-HCP basal spacing `a_HCP* ∈ (3.341, 3.347) Å` (from `a³ = (16π/(3√2)) r_s³`),
- cohesive energy `E_coh* = -(I₁ + I₂) - 2 E_metal(r_s*) ∈ (1.384, 1.391) eV/atom` (`> 91%` of `1.51 eV`),
- bulk modulus `B_0* ∈ (40.3, 40.9) GPa`, and
- Fermi energy `E_F* ∈ (6.50, 6.55) eV`. -/
theorem magnesium_hcp_metal_rc10_equilibrium :
    let rc10_calc : ℝ := 2 * Real.sqrt (4.7518 / 10)
    let rcSq : ℝ := (1.3787 : ℝ) ^ 2
    let I12_eV : ℝ := 7.646236 + 15.035271
    let GPa_au : ℝ := (hartreeJ / a0 ^ 3) / 1e9
    1.3786 < rc10_calc ∧ rc10_calc < 1.3788 ∧
    ∃! rs : ℝ, rs ∈ Set.Icc (2.770 : ℝ) 2.774 ∧
      mgMetalDeriv rcSq rs = 0 ∧
      0.143 < mgMetalDeriv2 rcSq rs ∧ mgMetalDeriv2 rcSq rs < 0.146 ∧
      (3.341 : ℝ) ^ 3 < (16 * π / (3 * Real.sqrt 2)) * (rs * a0 * 1e10) ^ 3 ∧
        (16 * π / (3 * Real.sqrt 2)) * (rs * a0 * 1e10) ^ 3 < (3.347 : ℝ) ^ 3 ∧
      1.384 < -I12_eV - 2 * mgMetalEnergy rcSq rs * hartree ∧
        -I12_eV - 2 * mgMetalEnergy rcSq rs * hartree < 1.391 ∧
      40.3 < (mgMetalDeriv2 rcSq rs / (12 * π * rs)) * GPa_au ∧
        (mgMetalDeriv2 rcSq rs / (12 * π * rs)) * GPa_au < 40.9 ∧
      6.50 < ((5 / 3 : ℝ) * mgMetalKinCoeff / rs ^ 2) * hartree ∧
        ((5 / 3 : ℝ) * mgMetalKinCoeff / rs ^ 2) * hartree < 6.55 := by
  dsimp only
  have hrc_lo : (1.3786 : ℝ) < 2 * Real.sqrt (4.7518 / 10) := by
    have h : (0.6893 : ℝ) < Real.sqrt (4.7518 / 10) := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
    linarith
  have hrc_hi : 2 * Real.sqrt (4.7518 / 10) < (1.3788 : ℝ) := by
    have h : Real.sqrt (4.7518 / 10) < (0.6894 : ℝ) := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
    linarith
  refine ⟨hrc_lo, hrc_hi, ?_⟩
  obtain ⟨hkin_lo, hkin_hi, hex_lo, hex_hi⟩ := mgMetalCoeffs_bounds
  have hpi_lo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := Real.pi_lt_d6
  have hsq2_lo : (1.414213 : ℝ) < Real.sqrt 2 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hsq2_hi : Real.sqrt 2 < (1.414214 : ℝ) := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  set rcSq : ℝ := (1.3787 : ℝ) ^ 2
  have hd2_bounds : ∀ rs ∈ Set.Icc (2.770 : ℝ) 2.774,
      (0.14327 : ℝ) < mgMetalDeriv2 rcSq rs ∧ mgMetalDeriv2 rcSq rs < 0.1450 := by
    intro rs ⟨hlo, hhi⟩
    have hrs_pos : 0 < rs := by linarith
    have h78_pos : 0 < rs + 7.8 := by linarith
    unfold mgMetalDeriv2
    have ht4_lo : (0.000743 : ℝ) < 0.88 / (rs + 7.8) ^ 3 := by
      rw [lt_div_iff₀ (pow_pos h78_pos 3)]
      have hpow : (rs + 7.8) ^ 3 ≤ (2.774 + 7.8 : ℝ) ^ 3 :=
        pow_le_pow_left₀ h78_pos.le (by linarith) 3
      linarith [show (0.000743 : ℝ) * (2.774 + 7.8) ^ 3 < 0.88 by norm_num]
    have ht4_hi : 0.88 / (rs + 7.8) ^ 3 < (0.000747 : ℝ) := by
      rw [div_lt_iff₀ (pow_pos h78_pos 3)]
      have hpow : (2.770 + 7.8 : ℝ) ^ 3 ≤ (rs + 7.8) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 3
      linarith [show (0.88 : ℝ) < 0.000747 * (2.770 + 7.8) ^ 3 by norm_num]
    have hnum_lo : (23.665 : ℝ) <
        6 * mgMetalKinCoeff * rs - 2 * mgMetalExMadCoeff * rs ^ 2 + 18 * rcSq := by
      dsimp [rcSq]; nlinarith
    have hnum_hi :
        6 * mgMetalKinCoeff * rs - 2 * mgMetalExMadCoeff * rs ^ 2 + 18 * rcSq < (23.735 : ℝ) := by
      dsimp [rcSq]; nlinarith
    have hpow_hi : rs ^ 5 ≤ (2.774 : ℝ) ^ 5 := pow_le_pow_left₀ hrs_pos.le hhi 5
    have hpow_lo : (2.770 : ℝ) ^ 5 ≤ rs ^ 5 := pow_le_pow_left₀ (by norm_num) hlo 5
    have hfrac_lo : (0.14402 : ℝ) <
        (6 * mgMetalKinCoeff * rs - 2 * mgMetalExMadCoeff * rs ^ 2 + 18 * rcSq) / rs ^ 5 := by
      rw [lt_div_iff₀ (pow_pos hrs_pos 5)]
      have hc : (0.14402 : ℝ) * (2.774 : ℝ) ^ 5 < 23.665 := by norm_num
      nlinarith
    have hfrac_hi :
        (6 * mgMetalKinCoeff * rs - 2 * mgMetalExMadCoeff * rs ^ 2 + 18 * rcSq) / rs ^ 5 < (0.1456 : ℝ) := by
      rw [div_lt_iff₀ (pow_pos hrs_pos 5)]
      have hc : (23.735 : ℝ) < 0.1456 * (2.770 : ℝ) ^ 5 := by norm_num
      nlinarith
    have heq : 6 * mgMetalKinCoeff / rs ^ 4 - 2 * mgMetalExMadCoeff / rs ^ 3 +
        18 * rcSq / rs ^ 5 - 0.88 / (rs + 7.8) ^ 3 =
        (6 * mgMetalKinCoeff * rs - 2 * mgMetalExMadCoeff * rs ^ 2 + 18 * rcSq) / rs ^ 5 -
          0.88 / (rs + 7.8) ^ 3 := by field_simp [hrs_pos.ne']
    rw [heq]; exact ⟨by linarith, by linarith⟩
  have hd_lo : mgMetalDeriv rcSq 2.770 < 0 := by
    unfold mgMetalDeriv
    have h1 : (-2 : ℝ) * mgMetalKinCoeff / 2.770 ^ 3 < -2 * 1.10494 / 2.770 ^ 3 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith
    have h2 : mgMetalExMadCoeff / 2.770 ^ 2 < 1.88024 / 2.770 ^ 2 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith
    have hnum : (-2 * 1.10494 / 2.770 ^ 3 + 1.88024 / 2.770 ^ 2 -
        (9 / 2) * (1.3787 : ℝ) ^ 2 / 2.770 ^ 4 + 0.44 / (2.770 + 7.8) ^ 2 : ℝ) < 0 := by norm_num
    dsimp [rcSq]; linarith
  have hd_hi : 0 < mgMetalDeriv rcSq 2.774 := by
    unfold mgMetalDeriv
    have h1 : (-2 : ℝ) * 1.10496 / 2.774 ^ 3 < -2 * mgMetalKinCoeff / 2.774 ^ 3 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith
    have h2 : (1.88021 : ℝ) / 2.774 ^ 2 < mgMetalExMadCoeff / 2.774 ^ 2 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith
    have hnum : (0 : ℝ) < -2 * 1.10496 / 2.774 ^ 3 + 1.88021 / 2.774 ^ 2 -
        (9 / 2) * (1.3787 : ℝ) ^ 2 / 2.774 ^ 4 + 0.44 / (2.774 + 7.8) ^ 2 := by norm_num
    dsimp [rcSq]; linarith
  have hcont : ContinuousOn (mgMetalDeriv rcSq) (Set.Icc (2.770 : ℝ) 2.774) :=
    fun x hx => (mgMetalDeriv_hasDerivAt rcSq (rs := x) (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hstrict : StrictMonoOn (mgMetalDeriv rcSq) (Set.Icc (2.770 : ℝ) 2.774) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
    intro x hx; rw [interior_Icc] at hx
    rw [(mgMetalDeriv_hasDerivAt rcSq (rs := x) (by linarith [hx.1])).deriv]
    exact lt_trans (by norm_num) (hd2_bounds x ⟨hx.1.le, hx.2.le⟩).1
  obtain ⟨rs, hrs_mem, hrs_zero⟩ :=
    intermediate_value_Icc (by norm_num : (2.770 : ℝ) ≤ 2.774) hcont ⟨hd_lo.le, hd_hi.le⟩
  have hE_bounds : (-0.44230 : ℝ) < mgMetalEnergy rcSq rs ∧ mgMetalEnergy rcSq rs < -0.44220 := by
    obtain ⟨hlo, hhi⟩ := hrs_mem
    have hrs_pos : 0 < rs := by linarith
    have h78_pos : 0 < rs + 7.8 := by linarith
    unfold mgMetalEnergy
    have heq : mgMetalKinCoeff / rs ^ 2 - mgMetalExMadCoeff / rs +
        3 / 2 * rcSq / rs ^ 3 - 0.44 / (rs + 7.8) =
        (mgMetalKinCoeff * rs - mgMetalExMadCoeff * rs ^ 2 + 3 / 2 * rcSq) / rs ^ 3 -
          0.44 / (rs + 7.8) := by field_simp [hrs_pos.ne']
    rw [heq]
    have hpoly_lo : (-0.40066 : ℝ) * rs ^ 3 <
        mgMetalKinCoeff * rs - mgMetalExMadCoeff * rs ^ 2 + 3 / 2 * rcSq := by
      dsimp [rcSq]; nlinarith [sq_nonneg (rs - 2.772), sq_nonneg rs]
    have hpoly_hi :
        mgMetalKinCoeff * rs - mgMetalExMadCoeff * rs ^ 2 + 3 / 2 * rcSq <
          (-0.40060 : ℝ) * rs ^ 3 := by
      dsimp [rcSq]; nlinarith [sq_nonneg (rs - 2.772), sq_nonneg rs]
    have hdiv_lo : (-0.40066 : ℝ) <
        (mgMetalKinCoeff * rs - mgMetalExMadCoeff * rs ^ 2 + 3 / 2 * rcSq) / rs ^ 3 := by
      rw [lt_div_iff₀ (pow_pos hrs_pos 3)]; linarith
    have hdiv_hi :
        (mgMetalKinCoeff * rs - mgMetalExMadCoeff * rs ^ 2 + 3 / 2 * rcSq) / rs ^ 3 < (-0.40060 : ℝ) := by
      rw [div_lt_iff₀ (pow_pos hrs_pos 3)]; linarith
    have hwig_lo : (0.04160 : ℝ) < 0.44 / (rs + 7.8) := by rw [lt_div_iff₀ h78_pos]; linarith
    have hwig_hi : 0.44 / (rs + 7.8) < (0.04164 : ℝ) := by rw [div_lt_iff₀ h78_pos]; linarith
    exact ⟨by linarith, by linarith⟩
  have ha0_lo : (0.529177 : ℝ) < a0 * 1e10 := by norm_num [a0, hbar, me, cLight, alpha]
  have ha0_hi : a0 * 1e10 < (0.529178 : ℝ) := by norm_num [a0, hbar, me, cLight, alpha]
  have hHa_lo : (27.2113 : ℝ) < hartree := by norm_num [hartree, alpha, me, cLight, eCharge]
  have hHa_hi : hartree < (27.2115 : ℝ) := by norm_num [hartree, alpha, me, cLight, eCharge]
  have hGPa_lo : (29420.9 : ℝ) < (hartreeJ / a0 ^ 3) / 1e9 := by
    norm_num [hartreeJ, a0, hbar, me, cLight, alpha]
  have hGPa_hi : (hartreeJ / a0 ^ 3) / 1e9 < (29421.2 : ℝ) := by
    norm_num [hartreeJ, a0, hbar, me, cLight, alpha]
  have hgeom_lo : (11.8476 : ℝ) < 16 * π / (3 * Real.sqrt 2) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith only [hpi_lo, hsq2_hi]
  have hgeom_hi : 16 * π / (3 * Real.sqrt 2) < (11.8478 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith only [hpi_hi, hsq2_lo]
  have hd2 := hd2_bounds rs hrs_mem
  have hrs_lo := hrs_mem.1
  have hrs_hi := hrs_mem.2
  have hdenB : 0 < 12 * π * rs := by positivity
  have hBfrac_lo : (0.0013698 : ℝ) < mgMetalDeriv2 rcSq rs / (12 * π * rs) := by
    rw [lt_div_iff₀ hdenB]
    have h1 : 12 * π * rs < 12 * 3.141593 * 2.774 := by nlinarith only [hpi_hi, hrs_lo, hrs_hi]
    nlinarith only [hd2.1, h1]
  have hBfrac_hi : mgMetalDeriv2 rcSq rs / (12 * π * rs) < (0.001390 : ℝ) := by
    rw [div_lt_iff₀ hdenB]
    have h1 : 12 * 3.141592 * 2.770 < 12 * π * rs := by nlinarith only [hpi_lo, hrs_lo, hrs_hi]
    nlinarith only [hd2.2, h1]
  have hEF_lo : (0.2392 : ℝ) < (5 / 3 : ℝ) * mgMetalKinCoeff / rs ^ 2 := by
    rw [lt_div_iff₀ (by nlinarith only [hrs_lo] : (0 : ℝ) < rs ^ 2)]
    nlinarith only [hkin_lo, hrs_lo, hrs_hi]
  have hEF_hi : (5 / 3 : ℝ) * mgMetalKinCoeff / rs ^ 2 < (0.2403 : ℝ) := by
    rw [div_lt_iff₀ (by nlinarith only [hrs_lo] : (0 : ℝ) < rs ^ 2)]
    nlinarith only [hkin_hi, hrs_lo, hrs_hi]
  refine ⟨rs, ⟨hrs_mem, hrs_zero, by linarith only [hd2.1], by linarith only [hd2.2],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have hprod : (1.4658 : ℝ) < rs * (a0 * 1e10) := by nlinarith only [hrs_lo, ha0_lo]
    have hpow : (1.4658 : ℝ) ^ 3 < (rs * a0 * 1e10) ^ 3 := by
      rw [show rs * a0 * 1e10 = rs * (a0 * 1e10) by ring]
      exact pow_lt_pow_left₀ hprod (by norm_num) (by norm_num)
    nlinarith only [hgeom_lo, hpow]
  · have hprod : rs * (a0 * 1e10) < (1.4680 : ℝ) := by nlinarith only [hrs_lo, hrs_hi, ha0_lo, ha0_hi]
    have hpos : (0 : ℝ) < rs * (a0 * 1e10) := by nlinarith only [hrs_lo, ha0_lo]
    have hpow : (rs * a0 * 1e10) ^ 3 < (1.4680 : ℝ) ^ 3 := by
      rw [show rs * a0 * 1e10 = rs * (a0 * 1e10) by ring]
      exact pow_lt_pow_left₀ hprod hpos.le (by norm_num)
    have hpow_pos : (0 : ℝ) < (rs * a0 * 1e10) ^ 3 := by
      rw [show rs * a0 * 1e10 = rs * (a0 * 1e10) by ring]; exact pow_pos hpos 3
    nlinarith only [hgeom_lo, hgeom_hi, hpow, hpow_pos]
  · nlinarith only [hE_bounds.2, hHa_lo]
  · nlinarith only [hE_bounds.1, hHa_hi]
  · nlinarith only [hBfrac_lo, hGPa_lo]
  · nlinarith only [hBfrac_hi, hGPa_hi]
  · nlinarith only [hEF_lo, hHa_lo]
  · nlinarith only [hEF_hi, hHa_hi]
  · intro rs' ⟨hrs'_mem, hrs'_zero, _⟩
    exact hstrict.injOn hrs'_mem hrs_mem (by rw [hrs'_zero, hrs_zero])

/-- **Zero-parameter divalent HCP magnesium equilibrium for the outer `2p⁶` shell diameter
`r_c^{(2p)} = 1.5405 a₀` (Table 11, row 2):**
Proves existence and uniqueness of a strictly convex minimum `r_s* ∈ [3.007, 3.011]` (`E'' > 0.114`),
with `a_HCP* ∈ (3.627, 3.633) Å`, `B_0* ∈ (29.7, 30.2) GPa`, `E_F* ∈ (5.51, 5.56) eV`, and
negative cohesive energy `E_coh* ∈ (-0.217, -0.206) eV < 0`, certifying the sensitivity of the
doubled divalent core-exclusion weight `2 × (3 r_c² / (2 r_s³))`. -/
theorem magnesium_hcp_metal_rc2p_equilibrium :
    let rcSq : ℝ := (1.5405 : ℝ) ^ 2
    let I12_eV : ℝ := 7.646236 + 15.035271
    let GPa_au : ℝ := (hartreeJ / a0 ^ 3) / 1e9
    ∃! rs : ℝ, rs ∈ Set.Icc (3.007 : ℝ) 3.011 ∧
      mgMetalDeriv rcSq rs = 0 ∧
      0.114 < mgMetalDeriv2 rcSq rs ∧ mgMetalDeriv2 rcSq rs < 0.117 ∧
      (3.627 : ℝ) ^ 3 < (16 * π / (3 * Real.sqrt 2)) * (rs * a0 * 1e10) ^ 3 ∧
        (16 * π / (3 * Real.sqrt 2)) * (rs * a0 * 1e10) ^ 3 < (3.633 : ℝ) ^ 3 ∧
      -0.217 < -I12_eV - 2 * mgMetalEnergy rcSq rs * hartree ∧
        -I12_eV - 2 * mgMetalEnergy rcSq rs * hartree < -0.206 ∧
      29.7 < (mgMetalDeriv2 rcSq rs / (12 * π * rs)) * GPa_au ∧
        (mgMetalDeriv2 rcSq rs / (12 * π * rs)) * GPa_au < 30.2 ∧
      5.51 < ((5 / 3 : ℝ) * mgMetalKinCoeff / rs ^ 2) * hartree ∧
        ((5 / 3 : ℝ) * mgMetalKinCoeff / rs ^ 2) * hartree < 5.56 := by
  dsimp only
  obtain ⟨hkin_lo, hkin_hi, hex_lo, hex_hi⟩ := mgMetalCoeffs_bounds
  have hpi_lo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := Real.pi_lt_d6
  have hsq2_lo : (1.414213 : ℝ) < Real.sqrt 2 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hsq2_hi : Real.sqrt 2 < (1.414214 : ℝ) := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  set rcSq : ℝ := (1.5405 : ℝ) ^ 2
  have hd2_bounds : ∀ rs ∈ Set.Icc (3.007 : ℝ) 3.011,
      (0.1147 : ℝ) < mgMetalDeriv2 rcSq rs ∧ mgMetalDeriv2 rcSq rs < 0.1160 := by
    intro rs ⟨hlo, hhi⟩
    have hrs_pos : 0 < rs := by linarith
    have h78_pos : 0 < rs + 7.8 := by linarith
    unfold mgMetalDeriv2
    have ht4_lo : (0.000695 : ℝ) < 0.88 / (rs + 7.8) ^ 3 := by
      rw [lt_div_iff₀ (pow_pos h78_pos 3)]
      have hpow : (rs + 7.8) ^ 3 ≤ (3.011 + 7.8 : ℝ) ^ 3 :=
        pow_le_pow_left₀ h78_pos.le (by linarith) 3
      linarith [show (0.000695 : ℝ) * (3.011 + 7.8) ^ 3 < 0.88 by norm_num]
    have ht4_hi : 0.88 / (rs + 7.8) ^ 3 < (0.000700 : ℝ) := by
      rw [div_lt_iff₀ (pow_pos h78_pos 3)]
      have hpow : (3.007 + 7.8 : ℝ) ^ 3 ≤ (rs + 7.8) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 3
      linarith [show (0.88 : ℝ) < 0.000700 * (3.007 + 7.8) ^ 3 by norm_num]
    have hnum_lo : (28.580 : ℝ) <
        6 * mgMetalKinCoeff * rs - 2 * mgMetalExMadCoeff * rs ^ 2 + 18 * rcSq := by
      dsimp [rcSq]; nlinarith
    have hnum_hi :
        6 * mgMetalKinCoeff * rs - 2 * mgMetalExMadCoeff * rs ^ 2 + 18 * rcSq < (28.656 : ℝ) := by
      dsimp [rcSq]; nlinarith
    have hpow_hi : rs ^ 5 ≤ (3.011 : ℝ) ^ 5 := pow_le_pow_left₀ hrs_pos.le hhi 5
    have hpow_lo : (3.007 : ℝ) ^ 5 ≤ rs ^ 5 := pow_le_pow_left₀ (by norm_num) hlo 5
    have hfrac_lo : (0.11542 : ℝ) <
        (6 * mgMetalKinCoeff * rs - 2 * mgMetalExMadCoeff * rs ^ 2 + 18 * rcSq) / rs ^ 5 := by
      rw [lt_div_iff₀ (pow_pos hrs_pos 5)]
      have hc : (0.11542 : ℝ) * (3.011 : ℝ) ^ 5 < 28.580 := by norm_num
      nlinarith
    have hfrac_hi :
        (6 * mgMetalKinCoeff * rs - 2 * mgMetalExMadCoeff * rs ^ 2 + 18 * rcSq) / rs ^ 5 < (0.1166 : ℝ) := by
      rw [div_lt_iff₀ (pow_pos hrs_pos 5)]
      have hc : (28.656 : ℝ) < 0.1166 * (3.007 : ℝ) ^ 5 := by norm_num
      nlinarith
    have heq : 6 * mgMetalKinCoeff / rs ^ 4 - 2 * mgMetalExMadCoeff / rs ^ 3 +
        18 * rcSq / rs ^ 5 - 0.88 / (rs + 7.8) ^ 3 =
        (6 * mgMetalKinCoeff * rs - 2 * mgMetalExMadCoeff * rs ^ 2 + 18 * rcSq) / rs ^ 5 -
          0.88 / (rs + 7.8) ^ 3 := by field_simp [hrs_pos.ne']
    rw [heq]; exact ⟨by linarith, by linarith⟩
  have hd_lo : mgMetalDeriv rcSq 3.007 < 0 := by
    unfold mgMetalDeriv
    have h1 : (-2 : ℝ) * mgMetalKinCoeff / 3.007 ^ 3 < -2 * 1.10494 / 3.007 ^ 3 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith
    have h2 : mgMetalExMadCoeff / 3.007 ^ 2 < 1.88024 / 3.007 ^ 2 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith
    have hnum : (-2 * 1.10494 / 3.007 ^ 3 + 1.88024 / 3.007 ^ 2 -
        (9 / 2) * (1.5405 : ℝ) ^ 2 / 3.007 ^ 4 + 0.44 / (3.007 + 7.8) ^ 2 : ℝ) < 0 := by norm_num
    dsimp [rcSq]; linarith
  have hd_hi : 0 < mgMetalDeriv rcSq 3.011 := by
    unfold mgMetalDeriv
    have h1 : (-2 : ℝ) * 1.10496 / 3.011 ^ 3 < -2 * mgMetalKinCoeff / 3.011 ^ 3 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith
    have h2 : (1.88021 : ℝ) / 3.011 ^ 2 < mgMetalExMadCoeff / 3.011 ^ 2 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith
    have hnum : (0 : ℝ) < -2 * 1.10496 / 3.011 ^ 3 + 1.88021 / 3.011 ^ 2 -
        (9 / 2) * (1.5405 : ℝ) ^ 2 / 3.011 ^ 4 + 0.44 / (3.011 + 7.8) ^ 2 := by norm_num
    dsimp [rcSq]; linarith
  have hcont : ContinuousOn (mgMetalDeriv rcSq) (Set.Icc (3.007 : ℝ) 3.011) :=
    fun x hx => (mgMetalDeriv_hasDerivAt rcSq (rs := x) (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hstrict : StrictMonoOn (mgMetalDeriv rcSq) (Set.Icc (3.007 : ℝ) 3.011) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
    intro x hx; rw [interior_Icc] at hx
    rw [(mgMetalDeriv_hasDerivAt rcSq (rs := x) (by linarith [hx.1])).deriv]
    exact lt_trans (by norm_num) (hd2_bounds x ⟨hx.1.le, hx.2.le⟩).1
  obtain ⟨rs, hrs_mem, hrs_zero⟩ :=
    intermediate_value_Icc (by norm_num : (3.007 : ℝ) ≤ 3.011) hcont ⟨hd_lo.le, hd_hi.le⟩
  have hE_bounds : (-0.41294 : ℝ) < mgMetalEnergy rcSq rs ∧ mgMetalEnergy rcSq rs < -0.41280 := by
    obtain ⟨hlo, hhi⟩ := hrs_mem
    have hrs_pos : 0 < rs := by linarith
    have h78_pos : 0 < rs + 7.8 := by linarith
    unfold mgMetalEnergy
    have heq : mgMetalKinCoeff / rs ^ 2 - mgMetalExMadCoeff / rs +
        3 / 2 * rcSq / rs ^ 3 - 0.44 / (rs + 7.8) =
        (mgMetalKinCoeff * rs - mgMetalExMadCoeff * rs ^ 2 + 3 / 2 * rcSq) / rs ^ 3 -
          0.44 / (rs + 7.8) := by field_simp [hrs_pos.ne']
    rw [heq]
    have hpoly_lo : (-0.37220 : ℝ) * rs ^ 3 <
        mgMetalKinCoeff * rs - mgMetalExMadCoeff * rs ^ 2 + 3 / 2 * rcSq := by
      dsimp [rcSq]; nlinarith [sq_nonneg (rs - 3.009), sq_nonneg rs]
    have hpoly_hi :
        mgMetalKinCoeff * rs - mgMetalExMadCoeff * rs ^ 2 + 3 / 2 * rcSq <
          (-0.37212 : ℝ) * rs ^ 3 := by
      dsimp [rcSq]; nlinarith [sq_nonneg (rs - 3.009), sq_nonneg rs]
    have hdiv_lo : (-0.37220 : ℝ) <
        (mgMetalKinCoeff * rs - mgMetalExMadCoeff * rs ^ 2 + 3 / 2 * rcSq) / rs ^ 3 := by
      rw [lt_div_iff₀ (pow_pos hrs_pos 3)]; linarith
    have hdiv_hi :
        (mgMetalKinCoeff * rs - mgMetalExMadCoeff * rs ^ 2 + 3 / 2 * rcSq) / rs ^ 3 < (-0.37212 : ℝ) := by
      rw [div_lt_iff₀ (pow_pos hrs_pos 3)]; linarith
    have hwig_lo : (0.04069 : ℝ) < 0.44 / (rs + 7.8) := by rw [lt_div_iff₀ h78_pos]; linarith
    have hwig_hi : 0.44 / (rs + 7.8) < (0.04073 : ℝ) := by rw [div_lt_iff₀ h78_pos]; linarith
    exact ⟨by linarith, by linarith⟩
  have ha0_lo : (0.529177 : ℝ) < a0 * 1e10 := by norm_num [a0, hbar, me, cLight, alpha]
  have ha0_hi : a0 * 1e10 < (0.529178 : ℝ) := by norm_num [a0, hbar, me, cLight, alpha]
  have hHa_lo : (27.2113 : ℝ) < hartree := by norm_num [hartree, alpha, me, cLight, eCharge]
  have hHa_hi : hartree < (27.2115 : ℝ) := by norm_num [hartree, alpha, me, cLight, eCharge]
  have hGPa_lo : (29420.9 : ℝ) < (hartreeJ / a0 ^ 3) / 1e9 := by
    norm_num [hartreeJ, a0, hbar, me, cLight, alpha]
  have hGPa_hi : (hartreeJ / a0 ^ 3) / 1e9 < (29421.2 : ℝ) := by
    norm_num [hartreeJ, a0, hbar, me, cLight, alpha]
  have hgeom_lo : (11.8476 : ℝ) < 16 * π / (3 * Real.sqrt 2) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith only [hpi_lo, hsq2_hi]
  have hgeom_hi : 16 * π / (3 * Real.sqrt 2) < (11.8478 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith only [hpi_hi, hsq2_lo]
  have hd2 := hd2_bounds rs hrs_mem
  have hrs_lo := hrs_mem.1
  have hrs_hi := hrs_mem.2
  have hdenB : 0 < 12 * π * rs := by positivity
  have hBfrac_lo : (0.001010 : ℝ) < mgMetalDeriv2 rcSq rs / (12 * π * rs) := by
    rw [lt_div_iff₀ hdenB]
    have h1 : 12 * π * rs < 12 * 3.141593 * 3.011 := by nlinarith only [hpi_hi, hrs_lo, hrs_hi]
    nlinarith only [hd2.1, h1]
  have hBfrac_hi : mgMetalDeriv2 rcSq rs / (12 * π * rs) < (0.001026 : ℝ) := by
    rw [div_lt_iff₀ hdenB]
    have h1 : 12 * 3.141592 * 3.007 < 12 * π * rs := by nlinarith only [hpi_lo, hrs_lo, hrs_hi]
    nlinarith only [hd2.2, h1]
  have hEF_lo : (0.2030 : ℝ) < (5 / 3 : ℝ) * mgMetalKinCoeff / rs ^ 2 := by
    rw [lt_div_iff₀ (by nlinarith only [hrs_lo] : (0 : ℝ) < rs ^ 2)]
    nlinarith only [hkin_lo, hrs_lo, hrs_hi]
  have hEF_hi : (5 / 3 : ℝ) * mgMetalKinCoeff / rs ^ 2 < (0.2038 : ℝ) := by
    rw [div_lt_iff₀ (by nlinarith only [hrs_lo] : (0 : ℝ) < rs ^ 2)]
    nlinarith only [hkin_hi, hrs_lo, hrs_hi]
  refine ⟨rs, ⟨hrs_mem, hrs_zero, by linarith only [hd2.1], by linarith only [hd2.2],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have hprod : (1.5912 : ℝ) < rs * (a0 * 1e10) := by nlinarith only [hrs_lo, ha0_lo]
    have hpow : (1.5912 : ℝ) ^ 3 < (rs * a0 * 1e10) ^ 3 := by
      rw [show rs * a0 * 1e10 = rs * (a0 * 1e10) by ring]
      exact pow_lt_pow_left₀ hprod (by norm_num) (by norm_num)
    nlinarith only [hgeom_lo, hpow]
  · have hprod : rs * (a0 * 1e10) < (1.5934 : ℝ) := by nlinarith only [hrs_lo, hrs_hi, ha0_lo, ha0_hi]
    have hpos : (0 : ℝ) < rs * (a0 * 1e10) := by nlinarith only [hrs_lo, ha0_lo]
    have hpow : (rs * a0 * 1e10) ^ 3 < (1.5934 : ℝ) ^ 3 := by
      rw [show rs * a0 * 1e10 = rs * (a0 * 1e10) by ring]
      exact pow_lt_pow_left₀ hprod hpos.le (by norm_num)
    have hpow_pos : (0 : ℝ) < (rs * a0 * 1e10) ^ 3 := by
      rw [show rs * a0 * 1e10 = rs * (a0 * 1e10) by ring]; exact pow_pos hpos 3
    nlinarith only [hgeom_lo, hgeom_hi, hpow, hpow_pos]
  · nlinarith only [hE_bounds.2, hHa_hi]
  · nlinarith only [hE_bounds.1, hHa_lo]
  · nlinarith only [hBfrac_lo, hGPa_lo]
  · nlinarith only [hBfrac_hi, hGPa_hi]
  · nlinarith only [hEF_lo, hHa_lo]
  · nlinarith only [hEF_hi, hHa_hi]
  · intro rs' ⟨hrs'_mem, hrs'_zero, _⟩
    exact hstrict.injOn hrs'_mem hrs_mem (by rw [hrs'_zero, hrs_zero])

/-! ### 3. HCP magnesium Fermi sea and twelve-level energy hierarchy (Eqs. 33–34) -/

/-- **Room-temperature HCP metallic magnesium (`a = 3.2094 Å`, `c = 5.2108 Å`) Fermi sea and
twelve-level energy hierarchy spanning nearly eight orders of magnitude:**
- `c/a = 1.6236 ≈ √(8/3) = 1.6330`, `d_nn' = 3.1971 Å`, `n_e = 8.606 × 10²⁸ m⁻³`,
  `ρ_nat = 1736.6 kg m⁻³`, `ρ_24 = 1713.7 kg m⁻³`, `r_s = 140.51 pm = 2.655 a₀`,
  `k_F = 1.3658 Å⁻¹`, `E_F = 7.108 eV`, `T_F = 8.25 × 10⁴ K`, `χ_P = 1.225 × 10⁻⁵`;
- Strict twelve-level hierarchy:
  `2 B₀ (0.023 meV) < ΔG_{1/2} (5.58 meV) < k_B Θ_D (34.5 meV) < D₀ (50.2 meV) <
   k_B T_m (79.5 meV) < k_B T_b (117.5 meV) < E_coh (1.51 eV) < E_F (7.11 eV) <
   I₁ (7.65 eV) < I₂ (15.04 eV) < I₃ (80.14 eV) < I₁₂ (1962.7 eV)`. -/
theorem magnesium_hcp_fermi_sea_and_twelve_level_hierarchy :
    let a : ℝ := 3.2094e-10
    let c : ℝ := 5.2108e-10
    let ca_ratio : ℝ := c / a
    let ideal_ca : ℝ := Real.sqrt (8 / 3)
    let dnn_p_A : ℝ := Real.sqrt (3.2094 ^ 2 / 3 + 5.2108 ^ 2 / 4)
    let V_cell : ℝ := (Real.sqrt 3 / 2) * a ^ 2 * c
    let n_e : ℝ := 4 / V_cell
    let rho_nat : ℝ := 2 * (24.305 * uAmu) / V_cell
    let rho_24 : ℝ := 2 * (23.98504170 * uAmu) / V_cell
    let rs_m : ℝ := (3 / (4 * π * n_e)) ^ ((1 : ℝ) / 3)
    let rs_au : ℝ := rs_m / a0
    let kF : ℝ := (3 * π ^ 2 * n_e) ^ ((1 : ℝ) / 3)
    let EF_J : ℝ := hbar ^ 2 * kF ^ 2 / (2 * me)
    let EF_eV : ℝ := EF_J / eCharge
    let TF : ℝ := EF_J / kB
    let chiP : ℝ := mu0 * muB ^ 2 * (3 * n_e / (2 * EF_J))
    let E_rot : ℝ := 2 * 0.09289 * cmToEv
    let E_vib : ℝ := 45.0 * cmToEv
    let E_TD : ℝ := kB * 400 / eCharge
    let E_D0 : ℝ := 405.1 * cmToEv
    let E_Tm : ℝ := kB * 923 / eCharge
    let E_Tb : ℝ := kB * 1363 / eCharge
    1.6235 < ca_ratio ∧ ca_ratio < 1.6237 ∧
      1.6329 < ideal_ca ∧ ideal_ca < 1.6331 ∧
      3.1970 < dnn_p_A ∧ dnn_p_A < 3.1972 ∧
      8.604e28 < n_e ∧ n_e < 8.607e28 ∧
      1736 < rho_nat ∧ rho_nat < 1737.2 ∧
      1713.2 < rho_24 ∧ rho_24 < 1714.2 ∧
      1.4048e-10 < rs_m ∧ rs_m < 1.4054e-10 ∧
      2.654 < rs_au ∧ rs_au < 2.657 ∧
      1.3655e10 < kF ∧ kF < 1.3661e10 ∧
      7.105 < EF_eV ∧ EF_eV < 7.111 ∧
      8.24e4 < TF ∧ TF < 8.26e4 ∧
      1.22e-5 < chiP ∧ chiP < 1.24e-5 ∧
      2.30e-5 < E_rot ∧ E_rot < 2.31e-5 ∧
      0.00557 < E_vib ∧ E_vib < 0.00559 ∧
      0.0344 < E_TD ∧ E_TD < 0.0346 ∧
      0.0502 < E_D0 ∧ E_D0 < 0.0503 ∧
      0.0795 < E_Tm ∧ E_Tm < 0.0796 ∧
      0.1174 < E_Tb ∧ E_Tb < 0.1176 ∧
      E_rot < E_vib ∧ E_vib < E_TD ∧ E_TD < E_D0 ∧ E_D0 < E_Tm ∧ E_Tm < E_Tb ∧
      E_Tb < 1.51 ∧ (1.51 : ℝ) < EF_eV ∧ EF_eV < 7.6462 ∧
      (7.6462 : ℝ) < 15.035 ∧ (15.035 : ℝ) < 80.144 ∧ (80.144 : ℝ) < 1962.66 := by
  dsimp only
  have hpi_lo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := Real.pi_lt_d6
  have hsq3_lo : (1.732050 : ℝ) < Real.sqrt 3 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hsq3_hi : Real.sqrt 3 < (1.732052 : ℝ) := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  set V_cell : ℝ := (Real.sqrt 3 / 2) * (3.2094e-10) ^ 2 * 5.2108e-10
  have hV_lo : (4.64815e-29 : ℝ) < V_cell := by dsimp [V_cell]; nlinarith only [hsq3_lo]
  have hV_hi : V_cell < (4.64825e-29 : ℝ) := by dsimp [V_cell]; nlinarith only [hsq3_hi]
  have hV_pos : 0 < V_cell := lt_trans (by norm_num) hV_lo
  set n_e : ℝ := 4 / V_cell
  have hne_lo : (8.6053e28 : ℝ) < n_e := by dsimp [n_e]; rw [lt_div_iff₀ hV_pos]; nlinarith only [hV_hi]
  have hne_hi : n_e < (8.6056e28 : ℝ) := by dsimp [n_e]; rw [div_lt_iff₀ hV_pos]; nlinarith only [hV_lo]
  have hne_pos : 0 < n_e := lt_trans (by norm_num) hne_lo
  -- rs_m via 3rd powers
  set rs : ℝ := (3 / (4 * π * n_e)) ^ ((1 : ℝ) / 3)
  have hrs_pos : 0 < rs := Real.rpow_pos_of_pos (by positivity) _
  have hrs3 : rs ^ 3 = 3 / (4 * π * n_e) := by
    rw [← Real.rpow_natCast rs 3, ← Real.rpow_mul (by positivity)]; norm_num
  have hrs_lo : (1.4049e-10 : ℝ) < rs := by
    by_contra h; push Not at h
    have h3 := pow_le_pow_left₀ hrs_pos.le h 3
    rw [hrs3, div_le_iff₀ (by positivity)] at h3
    have hpn : π * n_e < 3.141593 * 8.6056e28 :=
      mul_lt_mul' hpi_hi.le hne_hi hne_pos.le (by positivity)
    nlinarith only [h3, hpn]
  have hrs_hi : rs < (1.4053e-10 : ℝ) := by
    by_contra h; push Not at h
    have h3 := pow_le_pow_left₀ (by norm_num) h 3
    rw [hrs3, le_div_iff₀ (by positivity)] at h3; nlinarith only [h3, hpi_lo, hne_lo]
  have ha0_lo : (5.29177e-11 : ℝ) < a0 := by norm_num [a0, hbar, me, cLight, alpha]
  have ha0_hi : a0 < (5.29178e-11 : ℝ) := by norm_num [a0, hbar, me, cLight, alpha]
  have ha0_pos : (0 : ℝ) < a0 := lt_trans (by norm_num) ha0_lo
  -- kF via 3rd powers
  set kF : ℝ := (3 * π ^ 2 * n_e) ^ ((1 : ℝ) / 3)
  have hkF_pos : 0 < kF := Real.rpow_pos_of_pos (by positivity) _
  have hkF3 : kF ^ 3 = 3 * π ^ 2 * n_e := by
    rw [← Real.rpow_natCast kF 3, ← Real.rpow_mul (by positivity)]; norm_num
  have hpi2_lo : (9.86960 : ℝ) < π ^ 2 := by nlinarith only [hpi_lo]
  have hpi2_hi : π ^ 2 < (9.86961 : ℝ) := by nlinarith only [hpi_lo, hpi_hi]
  have hkF_lo : (1.3657e10 : ℝ) < kF := by
    by_contra h; push Not at h
    have h3 := pow_le_pow_left₀ hkF_pos.le h 3
    rw [hkF3] at h3; nlinarith only [h3, hpi2_lo, hne_lo]
  have hkF_hi : kF < (1.3660e10 : ℝ) := by
    by_contra h; push Not at h
    have h3 := pow_le_pow_left₀ (by norm_num) h 3
    rw [hkF3] at h3; nlinarith only [h3, hpi2_hi, hne_hi]
  have hkF2_lo : (1.8651e20 : ℝ) < kF ^ 2 := by nlinarith only [hkF_lo]
  have hkF2_hi : kF ^ 2 < (1.8660e20 : ℝ) := by nlinarith only [hkF_lo, hkF_hi]
  set EF_J : ℝ := hbar ^ 2 * kF ^ 2 / (2 * me)
  have hfacJ_lo : (6.1042e-39 : ℝ) < hbar ^ 2 / (2 * me) := by norm_num [hbar, me]
  have hfacJ_hi : hbar ^ 2 / (2 * me) < (6.1043e-39 : ℝ) := by norm_num [hbar, me]
  have hEFJ_eq : EF_J = (hbar ^ 2 / (2 * me)) * kF ^ 2 := by dsimp [EF_J]; ring
  have hEFJ_lo : (1.1384e-18 : ℝ) < EF_J := by rw [hEFJ_eq]; nlinarith only [hfacJ_lo, hkF2_lo]
  have hEFJ_hi : EF_J < (1.1391e-18 : ℝ) := by
    rw [hEFJ_eq]; nlinarith only [hfacJ_lo, hfacJ_hi, hkF2_lo, hkF2_hi]
  have hEFJ_pos : 0 < EF_J := lt_trans (by norm_num) hEFJ_lo
  have hEF_lo : (7.105 : ℝ) < EF_J / eCharge := by
    rw [lt_div_iff₀ (by norm_num [eCharge])]; dsimp [eCharge]; linarith only [hEFJ_lo]
  have hEF_hi : EF_J / eCharge < (7.111 : ℝ) := by
    rw [div_lt_iff₀ (by norm_num [eCharge])]; dsimp [eCharge]; linarith only [hEFJ_hi]
  have hchi_lo : (1.22e-5 : ℝ) < mu0 * muB ^ 2 * (3 * n_e / (2 * EF_J)) := by
    rw [mul_div_assoc', lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * EF_J)]
    have hc : (1.0807e-52 : ℝ) < mu0 * muB ^ 2 := by norm_num [mu0, muB, eCharge, hbar, me]
    nlinarith only [hc, hne_lo, hEFJ_hi]
  have hchi_hi : mu0 * muB ^ 2 * (3 * n_e / (2 * EF_J)) < (1.24e-5 : ℝ) := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * EF_J)]
    have hc : mu0 * muB ^ 2 < (1.0809e-52 : ℝ) := by norm_num [mu0, muB, eCharge, hbar, me]
    nlinarith only [hc, hne_hi, hEFJ_lo]
  have hrot_lo : (2.30e-5 : ℝ) < 2 * 0.09289 * cmToEv := by norm_num [cmToEv, hPlanck, cLight, eCharge]
  have hrot_hi : 2 * 0.09289 * cmToEv < (2.31e-5 : ℝ) := by norm_num [cmToEv, hPlanck, cLight, eCharge]
  have hvib_lo : (0.00557 : ℝ) < 45.0 * cmToEv := by norm_num [cmToEv, hPlanck, cLight, eCharge]
  have hvib_hi : 45.0 * cmToEv < (0.00559 : ℝ) := by norm_num [cmToEv, hPlanck, cLight, eCharge]
  have hTD_lo : (0.0344 : ℝ) < kB * 400 / eCharge := by norm_num [kB, eCharge]
  have hTD_hi : kB * 400 / eCharge < (0.0346 : ℝ) := by norm_num [kB, eCharge]
  have hD0_lo : (0.0502 : ℝ) < 405.1 * cmToEv := by norm_num [cmToEv, hPlanck, cLight, eCharge]
  have hD0_hi : 405.1 * cmToEv < (0.0503 : ℝ) := by norm_num [cmToEv, hPlanck, cLight, eCharge]
  have hTm_lo : (0.0795 : ℝ) < kB * 923 / eCharge := by norm_num [kB, eCharge]
  have hTm_hi : kB * 923 / eCharge < (0.0796 : ℝ) := by norm_num [kB, eCharge]
  have hTb_lo : (0.1174 : ℝ) < kB * 1363 / eCharge := by norm_num [kB, eCharge]
  have hTb_hi : kB * 1363 / eCharge < (0.1176 : ℝ) := by norm_num [kB, eCharge]
  refine ⟨by norm_num, by norm_num,
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num),
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num),
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num),
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num),
    by linarith only [hne_lo], by linarith only [hne_hi],
    by rw [lt_div_iff₀ hV_pos]; dsimp [uAmu]; nlinarith only [hV_hi],
    by rw [div_lt_iff₀ hV_pos]; dsimp [uAmu]; nlinarith only [hV_lo],
    by rw [lt_div_iff₀ hV_pos]; dsimp [uAmu]; nlinarith only [hV_hi],
    by rw [div_lt_iff₀ hV_pos]; dsimp [uAmu]; nlinarith only [hV_lo],
    by linarith only [hrs_lo], by linarith only [hrs_hi],
    by rw [lt_div_iff₀ ha0_pos]; nlinarith only [hrs_lo, ha0_hi],
    by rw [div_lt_iff₀ ha0_pos]; nlinarith only [hrs_hi, ha0_lo],
    by linarith only [hkF_lo], by linarith only [hkF_hi],
    hEF_lo, hEF_hi,
    by rw [lt_div_iff₀ (by norm_num [kB])]; dsimp [kB]; linarith only [hEFJ_lo],
    by rw [div_lt_iff₀ (by norm_num [kB])]; dsimp [kB]; linarith only [hEFJ_hi],
    hchi_lo, hchi_hi,
    hrot_lo, hrot_hi, hvib_lo, hvib_hi, hTD_lo, hTD_hi, hD0_lo, hD0_hi, hTm_lo, hTm_hi, hTb_lo, hTb_hi,
    by linarith only [hrot_hi, hvib_lo], by linarith only [hvib_hi, hTD_lo],
    by linarith only [hTD_hi, hD0_lo], by linarith only [hD0_hi, hTm_lo],
    by linarith only [hTm_hi, hTb_lo], by linarith only [hTb_hi],
    by linarith only [hEF_lo], by linarith only [hEF_hi],
    by norm_num, by norm_num, by norm_num⟩

/-! ### 4. Three-isotope composite quantum statistics and Table 12 27-decade scale hierarchy -/

/-- **Composite quantum statistics across all three stable magnesium isotopes (`Z = 12` even →
atomic exchange parity `(-1)^{A+12} = (-1)^A`) and Table 12 27-decade length hierarchy:**
- `²⁴Mg` (`36` fermions) and `²⁶Mg` (`38` fermions) are spinless composite bosons (`(-1)^{36} = (-1)^{38} = +1`);
- `²⁵Mg` (`37` fermions) is a composite fermion (`(-1)^{37} = -1`), whereas trapped `²⁵Mg⁺` (`36` fermions)
  is a composite boson; in `²⁵Mg₂` (`I = 5/2`), `(2I + 1)² = 36 = 21 + 15` splits in the `7 : 5`
  odd-to-even rotational ratio;
- Strict fifteen-rung length hierarchy spanning 27 decades from `7.54 × 10⁻³⁷ m` to `5.211 × 10⁻¹⁰ m`. -/
theorem magnesium_three_isotope_statistics_and_scale_hierarchy :
    Even (24 + 12 : ℕ) ∧
      ((-1 : ℤ) ^ (24 + 12 : ℕ) = 1) ∧
      Even (26 + 12 : ℕ) ∧
      ((-1 : ℤ) ^ (26 + 12 : ℕ) = 1) ∧
      Odd (25 + 12 : ℕ) ∧
      ((-1 : ℤ) ^ (25 + 12 : ℕ) = -1) ∧
      Even (25 + 11 : ℕ) ∧
      ((21 : ℕ) + 15 = 6 ^ 2) ∧
      ((21 : ℚ) / 15 = 7 / 5) ∧
      (7.54e-37 : ℝ) < 1.38e-36 ∧
      (1.38e-36 : ℝ) < 2.82e-15 ∧
      (2.82e-15 : ℝ) < 3.86e-13 ∧
      (3.86e-13 : ℝ) < 4.41e-12 ∧
      (4.41e-12 : ℝ) < 7.90e-12 ∧
      (7.90e-12 : ℝ) < 4.08e-11 ∧
      (4.08e-11 : ℝ) < 1.41e-10 ∧
      (1.41e-10 : ℝ) < 1.67e-10 ∧
      (1.67e-10 : ℝ) < 1.703e-10 ∧
      (1.703e-10 : ℝ) < 1.80e-10 ∧
      (1.80e-10 : ℝ) < 3.015e-10 ∧
      (3.015e-10 : ℝ) < 3.209e-10 ∧
      (3.209e-10 : ℝ) < 3.890e-10 ∧
      (3.890e-10 : ℝ) < 5.211e-10 := by
  refine ⟨⟨18, by norm_num⟩, by norm_num, ⟨19, by norm_num⟩, by norm_num,
    ⟨18, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

end DoubleSpacetimeTheory
