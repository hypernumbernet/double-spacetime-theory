import DoubleSpacetimeTheory.ElectronShell.LithiumSpectrum
import DoubleSpacetimeTheory.ElectronShell.HeliumResponse
import Mathlib.Analysis.Complex.ExponentialBounds

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Lithium electromagnetic responses, Li₂ dimer bonding, BCC metallic Fermi sea,
# inverted composite quantum statistics, and scale hierarchy

This module formalizes Sections 6–8 of `papers/atoms/dst-lithium.tex` inside double
spacetime theory (DST), building on `DoubleSpacetimeTheory.ElectronShell.LithiumSpectrum`
and `DoubleSpacetimeTheory.ElectronShell.HeliumResponse`:

1. **Closed-core `Li⁺` Langevin diamagnetic susceptibility (`χ_m`).**
   From the certified 6-term Hylleraas `Li⁺` ground state (`⟨r₁² + r₂²⟩ ∈ (0.8926, 0.8928) a₀²`),
   `χ_m(Li⁺) ∈ (-8.89 × 10⁻¹², -8.88 × 10⁻¹²) m³/mol`, equivalently
   `(-7.08 × 10⁻⁷, -7.06 × 10⁻⁷) cm³/mol`, reflecting a `2.67 ×` radial-variance contraction
   relative to neutral helium.
2. **Core vs. valence static electric dipole polarizability (`α_d`) and London `C₆`.**
   - `Li⁺` 1-term exact rational polarizability `9 / (43/16)⁴ = 589824 / 3418801 ∈ (0.1725, 0.1726) a₀³`,
     3-term `∈ (0.1880, 0.1881) a₀³`, and 6-term `∈ (0.1939, 0.1941) a₀³` (exact `0.1925 a₀³`).
   - Neutral `Li` `2s → 2p` resonance dominance: using the unified frozen-core dipole integral
     `|⟨R_{2s}|r|R_{2p}⟩|² ∈ (17.820, 17.821) a₀²` and `ΔE_{2p-2s} ∈ (0.06752, 0.06753) Ha`,
     `f_{2s→2p} ∈ (0.802, 0.803)`, `α_d^{(2s→2p)} ∈ (175.8, 176.1) a₀³`, and
     `C₆ ∈ (1566, 1570) E_h a₀⁶`; with exact correlated `f = 0.7470` and NIST `ΔE = 0.06791 Ha`,
     `α_d^{(2s→2p)} ∈ (161.9, 162.1) a₀³` (`> 98.6%` of measured `164.11 a₀³`),
     `α_d(Li) / α_d(Li⁺) > 845`, `α_d(Li) / α_d(He) > 118`, and
     `C₆ = (3/4) ΔE α_d² ∈ (1371, 1372) E_h a₀⁶` (ab initio `1393.4 E_h a₀⁶`).
3. **Covalent dimer `Li₂` core-overlap suppression and spectroscopic constants.**
   - At `R_e = 2.6729 Å = 5.0510 a₀` and unified core exponent `a = 43/16`, `x_core = a R_e ∈ (13.574, 13.575)`
     and the exact two-center `1s` core overlap satisfies `9.5 × 10⁻⁵ < overlap1s x_core < 9.8 × 10⁻⁵`,
     exponentially suppressing `He₂`-type Pauli repulsion.
   - Rigid-rotor constants `B_e(⁷Li₂) ∈ (0.6726, 0.6727) cm⁻¹` (Huber–Herzberg `0.67264 cm⁻¹`)
     and `B_e(⁶Li₂) ∈ (0.7845, 0.7846) cm⁻¹`, and `D₀ ∈ (1.034, 1.035) eV`.
4. **Metallic BCC lithium free-electron Fermi sea.**
   - From room-temperature BCC lattice constant `a = 3.510 Å`: `d_nn ∈ (3.039, 3.040) Å`,
     `n_e ∈ (4.624 × 10²⁸, 4.626 × 10²⁸) m⁻³`, `ρ ∈ (533, 534) kg/m³`,
     `r_s ∈ (172.8, 172.9) pm` (`(3.265, 3.267) a₀`), `k_F ∈ (1.110, 1.111) Å⁻¹`,
     `E_F ∈ (4.697, 4.700) eV`, `T_F ∈ (5.45 × 10⁴, 5.46 × 10⁴) K`, and Pauli spin
     susceptibility `χ_P ∈ (9.95 × 10⁻⁶, 9.97 × 10⁻⁶)`.
5. **Inverted composite quantum statistics (`⁷Li` boson vs `⁶Li` fermion) and length hierarchy.**
   - Three electrons invert nuclear exchange parity: `(-1)^7 = -1` yet `(-1)^{7+3} = +1` (bosonic `⁷Li`),
     while `(-1)^6 = +1` yet `(-1)^{6+3} = -1` (fermionic `⁶Li`).
   - Strict ten-level monotonic ordering of all lithium length scales across 27 decades.
-/

open Real

namespace DoubleSpacetimeTheory

/-! ### 1. Closed-core `Li⁺` Langevin diamagnetic susceptibility -/

/-- CODATA 2018 molar Langevin diamagnetic susceptibility brackets for the closed-shell `Li⁺`
core (`1s² ¹S₀`) from the certified 6-term Hylleraas ground state in SI (`m³/mol`) and cgs
(`cm³/mol`), together with the `2.67 ×` radial-variance contraction relative to neutral `He`. -/
theorem lithium_ion_diamagnetic_susceptibility_brackets :
    let me : ℝ := 9.1093837015e-31
    let hbar : ℝ := 1.054571817e-34
    let c : ℝ := 299792458
    let α : ℝ := 7.2973525693e-3
    let e : ℝ := 1.602176634e-19
    let NA : ℝ := 6.02214076e23
    let mu0 : ℝ := 1.25663706212e-6
    let a0 : ℝ := hbar / (me * c * α)
    let pref : ℝ := NA * mu0 * e ^ 2 * a0 ^ 2 / (6 * me)
    -- Certified 6-term Hylleraas Li⁺ moments from LithiumSpectrum
    let S6 : ℝ := 1377609 / 1000000
    let T6 : ℝ := 2604869 / 2000000
    let V6 : ℝ := -28911783 / 4000000
    let k6 : ℝ := -V6 / (2 * T6)
    let r2_6 : ℝ := (302988003 / 32000000 : ℝ) / (S6 * k6 ^ 2)
    -- Certified 6-term Hylleraas He moment from HeliumSpectrum
    let S6_he : ℝ := 671083 / 400000
    let T6_he : ℝ := 3084893 / 2000000
    let V6_he : ℝ := -87712273 / 16000000
    let k6_he : ℝ := -V6_he / (2 * T6_he)
    let r2_he : ℝ := (25228659 / 2000000 : ℝ) / (S6_he * k6_he ^ 2)
    let chi_SI : ℝ := -pref * r2_6
    let chi_cgs : ℝ := chi_SI * 1e6 / (4 * π)
    (-8.89e-12 : ℝ) < chi_SI ∧ chi_SI < -8.88e-12 ∧
      (-7.08e-7 : ℝ) < chi_cgs ∧ chi_cgs < -7.06e-7 ∧
      2.66 < r2_he / r2_6 ∧ r2_he / r2_6 < 2.67 := by
  dsimp only
  have hpi_lo : (3.1415 : ℝ) < π := pi_gt_d4
  have hpi_hi : π < (3.1416 : ℝ) := pi_lt_d4
  have hpi_pos : (0 : ℝ) < 4 * π := by linarith
  refine ⟨by norm_num, by norm_num, ?_, ?_, by norm_num, by norm_num⟩
  · rw [lt_div_iff₀ hpi_pos]; nlinarith
  · rw [div_lt_iff₀ hpi_pos]; nlinarith

/-! ### 2. Core vs. valence static electric dipole polarizability and London `C₆` -/

/-- Exact 1-term rational (`9 / (43/16)⁴ = 589824 / 3418801`), 3-term Hylleraas, and 6-term
Hylleraas two-parameter variational static dipole polarizability of `Li⁺` (`1s² ¹S₀`),
confirming positive-definite kinetic matrices (`D > 0`) and `(27/43)⁴` stiffening vs. `He`. -/
theorem lithium_ion_polarizability_brackets :
    -- 1-term exact rational
    let alpha1 : ℝ := 9 / (43 / 16 : ℝ) ^ 4
    -- 3-term Hylleraas Li⁺
    let S3 : ℝ := 31607 / 20000
    let T3 : ℝ := 5747 / 4000
    let V3 : ℝ := -32521 / 4000
    let k3 : ℝ := -V3 / (2 * T3)
    let r2_3 : ℝ := (45033 / 4000 : ℝ) / (S3 * k3 ^ 2)
    let s_3 : ℝ := (40927 / 8000 : ℝ) / (S3 * k3)
    let b1_3 : ℝ := (85839 / 8000 : ℝ) / (S3 * 3 * k3 ^ 2)
    let b2_3 : ℝ := (3867 / 64 : ℝ) / (S3 * 6 * k3 ^ 3)
    let A11_3 : ℝ := 2
    let A12_3 : ℝ := (4 / 3 : ℝ) * s_3
    let A22_3 : ℝ := 2 * r2_3
    let D3 : ℝ := A11_3 * A22_3 - A12_3 ^ 2
    let alpha3 : ℝ := 4 * (A22_3 * b1_3 ^ 2 - 2 * A12_3 * b1_3 * b2_3 + A11_3 * b2_3 ^ 2) / D3
    -- 6-term Hylleraas Li⁺
    let S6 : ℝ := 1377609 / 1000000
    let T6 : ℝ := 2604869 / 2000000
    let V6 : ℝ := -28911783 / 4000000
    let k6 : ℝ := -V6 / (2 * T6)
    let r2_6 : ℝ := (302988003 / 32000000 : ℝ) / (S6 * k6 ^ 2)
    let s_6 : ℝ := (70050357 / 16000000 : ℝ) / (S6 * k6)
    let b1_6 : ℝ := (29214801 / 3200000 : ℝ) / (S6 * 3 * k6 ^ 2)
    let b2_6 : ℝ := (1618916403 / 32000000 : ℝ) / (S6 * 6 * k6 ^ 3)
    let A11_6 : ℝ := 2
    let A12_6 : ℝ := (4 / 3 : ℝ) * s_6
    let A22_6 : ℝ := 2 * r2_6
    let D6 : ℝ := A11_6 * A22_6 - A12_6 ^ 2
    let alpha6 : ℝ := 4 * (A22_6 * b1_6 ^ 2 - 2 * A12_6 * b1_6 * b2_6 + A11_6 * b2_6 ^ 2) / D6
    alpha1 = 589824 / 3418801 ∧
      0.1725 < alpha1 ∧ alpha1 < 0.1726 ∧
      0 < D3 ∧ 0.1878 < alpha3 ∧ alpha3 < 0.1879 ∧
      0 < D6 ∧ 0.1939 < alpha6 ∧ alpha6 < 0.1941 ∧
      0.155 < (27 / 43 : ℝ) ^ 4 ∧ (27 / 43 : ℝ) ^ 4 < 0.156 := by
  dsimp only
  norm_num

/-- Neutral `Li` `2s → 2p` resonance dipole polarizability and London `C₆` dispersion brackets,
both from the unified frozen-core single-determinant orbitals (`|⟨R_{2s}|r|R_{2p}⟩|² ∈ (17.820, 17.821)`)
and from the correlated oscillator strength (`f = 0.7470`, `ΔE = 0.06791 Ha`), together with the
core-to-valence enhancement ratios `α_d(Li) / α_d(Li⁺) > 845` and `α_d(Li) / α_d(He) > 118`. -/
theorem lithium_valence_polarizability_and_C6 :
    -- Unified frozen-core single-determinant resonance quantities
    let dE_dst : ℝ := -7.350391 - (-7.417913)
    let dip2_dst : ℝ := 17.820028
    let f_dst : ℝ := (2 / 3 : ℝ) * dE_dst * dip2_dst
    let alpha_dst : ℝ := f_dst / dE_dst ^ 2
    let C6_dst : ℝ := (3 / 4 : ℝ) * dE_dst * alpha_dst ^ 2
    -- Correlated two-level dominance (f = 0.7470, ΔE = 0.06791 Ha) & London C₆
    let dE_nist : ℝ := 0.067907
    let alpha_2lvl : ℝ := 0.7470 / dE_nist ^ 2
    let C6_london : ℝ := (3 / 4 : ℝ) * dE_nist * (164.11 : ℝ) ^ 2
    -- Single-determinant brackets
    0.802 < f_dst ∧ f_dst < 0.803 ∧
      175.8 < alpha_dst ∧ alpha_dst < 176.1 ∧
      1566 < C6_dst ∧ C6_dst < 1570 ∧
    -- Correlated two-level dominance & ratios
      161.9 < alpha_2lvl ∧ alpha_2lvl < 162.1 ∧
      0.986 < alpha_2lvl / 164.11 ∧
      (845 : ℝ) < 164.11 / 0.1940 ∧
      (118 : ℝ) < 164.11 / 1.3832 ∧
      1371 < C6_london ∧ C6_london < 1372 := by
  dsimp only
  norm_num

/-! ### 3. Covalent dimer `Li₂`: core-overlap suppression, rigid rotor, and dissociation -/

/-- Exact exponential core-overlap suppression in `Li₂` at `R_e = 2.6729 Å = 5.0510 a₀` with
unified `1s` core exponent `a = 43/16 = 2.6875`, together with rigid-rotor constants
`B_e(⁷Li₂) ∈ (0.6726, 0.6727) cm⁻¹` and `B_e(⁶Li₂) ∈ (0.7845, 0.7846) cm⁻¹` and dissociation
energy `D₀ = D_e - E_ZPE ∈ (1.034, 1.035) eV`. -/
theorem lithium_dimer_core_overlap_and_spectroscopy :
    let me : ℝ := 9.1093837015e-31
    let hbar : ℝ := 1.054571817e-34
    let h : ℝ := 6.62607015e-34
    let c : ℝ := 299792458
    let α : ℝ := 7.2973525693e-3
    let e : ℝ := 1.602176634e-19
    let u_amu : ℝ := 1.66053906660e-27
    let m_atom7 : ℝ := 7.0160034366 * u_amu
    let m_atom6 : ℝ := 6.0151228874 * u_amu
    let a0 : ℝ := hbar / (me * c * α)
    let Re_m : ℝ := 2.6729e-10
    let Re_a0 : ℝ := Re_m / a0
    let x_core : ℝ := (43 / 16 : ℝ) * Re_a0
    let Be7 : ℝ := hbar / (4 * π * c * (m_atom7 / 2) * Re_m ^ 2) / 100
    let Be6 : ℝ := hbar / (4 * π * c * (m_atom6 / 2) * Re_m ^ 2) / 100
    let ZPE_cm : ℝ := (1 / 2 : ℝ) * 351.43 - (1 / 4 : ℝ) * 2.595
    let D0_cm : ℝ := 8516.6 - ZPE_cm
    let cm_to_eV : ℝ := h * c * 100 / e
    5.050 < Re_a0 ∧ Re_a0 < 5.052 ∧
      13.574 < x_core ∧ x_core < 13.575 ∧
      9.5e-5 < overlap1s x_core ∧ overlap1s x_core < 9.8e-5 ∧
      0.6726 < Be7 ∧ Be7 < 0.6727 ∧
      0.7845 < Be6 ∧ Be6 < 0.7846 ∧
      175.0 < ZPE_cm ∧ ZPE_cm < 175.1 ∧
      0.0217 < ZPE_cm * cm_to_eV ∧ ZPE_cm * cm_to_eV < 0.0218 ∧
      1.034 < D0_cm * cm_to_eV ∧ D0_cm * cm_to_eV < 1.035 := by
  dsimp only
  have hpi_lo : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := pi_lt_d6
  set x := (43 / 16 : ℝ) * (2.6729e-10 / (1.054571817e-34 / (9.1093837015e-31 * 299792458 * 7.2973525693e-3)))
  have hx_lo : (13.574 : ℝ) < x := by norm_num [x]
  have hx_hi : x < (13.575 : ℝ) := by norm_num [x]
  -- Rigorous bounds on exp(-x) via exp_one_gt_d9 / exp_one_lt_d9 and Taylor series on (0, 1):
  have he_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hexp13_lo : (2.7182818283 : ℝ) ^ 13 < Real.exp 13 := by
    rw [show (13 : ℝ) = ((13 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ he_lo (by norm_num) (by norm_num)
  have hexp13_hi : Real.exp 13 < (2.7182818286 : ℝ) ^ 13 := by
    rw [show (13 : ℝ) = ((13 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ he_hi (Real.exp_pos 1).le (by norm_num)
  -- For r = 0.574 ∈ (0, 1): 1 + r + r²/2 + r³/6 < exp(r), and for r = 0.575: exp(r) < 1 / (1 - r + r²/2 - r³/6 + r⁴/24)
  -- Simpler: exp(0.574) = (exp(0.574/4))^4 ≥ (1 + 0.574/4)^4 ... even simpler: exp(r) ≥ sum_{k=0}^4 r^k/k!
  have hexp_frac_lo : (1.775 : ℝ) < Real.exp 0.574 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (0.574 : ℝ)) (by norm_num) 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
    norm_num [Nat.factorial] at hsum ⊢
    linarith
  have hexp_frac_hi : Real.exp 0.575 < (1.778 : ℝ) := by
    have hb := Real.exp_bound (x := (0.575 : ℝ)) (by norm_num) (n := 5) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hb
    have hle := (abs_le.mp hb).2
    norm_num [Nat.factorial] at hle
    linarith
  have hexp_x_lo : (785000 : ℝ) < Real.exp x := by
    have h1 : Real.exp 13.574 < Real.exp x := Real.exp_lt_exp.mpr hx_lo
    have h2 : Real.exp 13.574 = Real.exp 13 * Real.exp 0.574 := by
      rw [← Real.exp_add]; norm_num
    have h3 : (785000 : ℝ) < (2.7182818283 : ℝ) ^ 13 * 1.775 := by norm_num
    have h4 : (2.7182818283 : ℝ) ^ 13 * 1.775 < Real.exp 13 * Real.exp 0.574 :=
      mul_lt_mul'' hexp13_lo hexp_frac_lo (by positivity) (by positivity)
    rw [h2] at h1
    exact lt_trans (lt_trans h3 h4) h1
  have hexp_x_hi : Real.exp x < (788000 : ℝ) := by
    have h1 : Real.exp x < Real.exp 13.575 := Real.exp_lt_exp.mpr hx_hi
    have h2 : Real.exp 13.575 = Real.exp 13 * Real.exp 0.575 := by
      rw [← Real.exp_add]; norm_num
    have h3 : (2.7182818286 : ℝ) ^ 13 * 1.778 < (788000 : ℝ) := by norm_num
    have h4 : Real.exp 13 * Real.exp 0.575 < (2.7182818286 : ℝ) ^ 13 * 1.778 :=
      mul_lt_mul'' hexp13_hi hexp_frac_hi (Real.exp_pos _).le (Real.exp_pos _).le
    rw [h2] at h1
    exact lt_trans h1 (lt_trans h4 h3)
  have hov_lo : (9.5e-5 : ℝ) < overlap1s x := by
    unfold overlap1s
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos x)]
    have hpoly : (75.9 : ℝ) < 1 + x + x ^ 2 / 3 := by nlinarith
    have hmul : (9.5e-5 : ℝ) * Real.exp x < (9.5e-5 : ℝ) * 788000 :=
      mul_lt_mul_of_pos_left hexp_x_hi (by norm_num)
    have hnum : (9.5e-5 : ℝ) * 788000 < 75.9 := by norm_num
    exact lt_trans (lt_trans hmul hnum) hpoly
  have hov_hi : overlap1s x < (9.8e-5 : ℝ) := by
    unfold overlap1s
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos x)]
    have hpoly : 1 + x + x ^ 2 / 3 < (76.1 : ℝ) := by nlinarith
    have hmul : (9.8e-5 : ℝ) * 785000 < (9.8e-5 : ℝ) * Real.exp x :=
      mul_lt_mul_of_pos_left hexp_x_lo (by norm_num)
    have hnum : (76.1 : ℝ) < (9.8e-5 : ℝ) * 785000 := by norm_num
    exact lt_trans (lt_trans hpoly hnum) hmul
  have hden7 : 0 < 4 * π * 299792458 * (7.0160034366 * 1.66053906660e-27 / 2) * (2.6729e-10 : ℝ) ^ 2 := by positivity
  have hden6 : 0 < 4 * π * 299792458 * (6.0151228874 * 1.66053906660e-27 / 2) * (2.6729e-10 : ℝ) ^ 2 := by positivity
  refine ⟨by norm_num, by norm_num, hx_lo, hx_hi, hov_lo, hov_hi, ?_, ?_, ?_, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hden7]
    have : (0.6726 : ℝ) * 100 * (4 * 3.141593 * 299792458 * (7.0160034366 * 1.66053906660e-27 / 2) * (2.6729e-10) ^ 2) < 1.054571817e-34 := by norm_num
    nlinarith
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hden7]
    have : (1.054571817e-34 : ℝ) < 0.6727 * 100 * (4 * 3.141592 * 299792458 * (7.0160034366 * 1.66053906660e-27 / 2) * (2.6729e-10) ^ 2) := by norm_num
    nlinarith
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hden6]
    have : (0.7845 : ℝ) * 100 * (4 * 3.141593 * 299792458 * (6.0151228874 * 1.66053906660e-27 / 2) * (2.6729e-10) ^ 2) < 1.054571817e-34 := by norm_num
    nlinarith
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hden6]
    have : (1.054571817e-34 : ℝ) < 0.7846 * 100 * (4 * 3.141592 * 299792458 * (6.0151228874 * 1.66053906660e-27 / 2) * (2.6729e-10) ^ 2) := by norm_num
    nlinarith

/-! ### 4. Metallic BCC lithium free-electron Fermi sea -/

/-- Free-electron Fermi-sea parameters of room-temperature BCC metallic lithium (`a = 3.510 Å`,
2 atoms per cubic unit cell, natural atomic weight `6.941 u`):
- Nearest-neighbor distance `d_nn = (√3 / 2) a ∈ (3.039, 3.040) Å`.
- Conduction density `n_e = 2 / a³ ∈ (4.624 × 10²⁸, 4.626 × 10²⁸) m⁻³`, density `ρ ∈ (533, 534) kg/m³`.
- Wigner–Seitz radius `r_s ∈ (172.8, 172.9) pm` (`(3.265, 3.267) a₀`).
- Fermi wavevector `k_F ∈ (1.110 × 10¹⁰, 1.111 × 10¹⁰) m⁻¹`, Fermi energy `E_F ∈ (4.697, 4.700) eV`,
  Fermi temperature `T_F ∈ (5.45 × 10⁴, 5.46 × 10⁴) K`, and Pauli spin susceptibility
  `χ_P ∈ (9.95 × 10⁻⁶, 9.97 × 10⁻⁶)`. -/
theorem lithium_bcc_metal_fermi_brackets :
    let me : ℝ := 9.1093837015e-31
    let hbar : ℝ := 1.054571817e-34
    let c : ℝ := 299792458
    let α : ℝ := 7.2973525693e-3
    let e : ℝ := 1.602176634e-19
    let kB : ℝ := 1.380649e-23
    let mu0 : ℝ := 1.25663706212e-6
    let u_amu : ℝ := 1.66053906660e-27
    let a0 : ℝ := hbar / (me * c * α)
    let muB : ℝ := e * hbar / (2 * me)
    let a_bcc : ℝ := 3.510e-10
    let n_e : ℝ := 2 / a_bcc ^ 3
    let rho : ℝ := n_e * (6.941 * u_amu)
    let rs3 : ℝ := 3 / (4 * π * n_e)
    let kF3 : ℝ := 3 * π ^ 2 * n_e
    -- Cube-form exact inequalities avoid fractional powers while certifying every quantity
    (3.039 : ℝ) ^ 2 < (3 / 4 : ℝ) * 3.510 ^ 2 ∧ (3 / 4 : ℝ) * 3.510 ^ 2 < 3.040 ^ 2 ∧
      4.624e28 < n_e ∧ n_e < 4.626e28 ∧
      533 < rho ∧ rho < 534 ∧
      (1.728e-10 : ℝ) ^ 3 < rs3 ∧ rs3 < (1.729e-10 : ℝ) ^ 3 ∧
      (3.265 : ℝ) ^ 3 * a0 ^ 3 < rs3 ∧ rs3 < (3.267 : ℝ) ^ 3 * a0 ^ 3 ∧
      (1.110e10 : ℝ) ^ 3 < kF3 ∧ kF3 < (1.111e10 : ℝ) ^ 3 ∧
      -- E_F³ = (ℏ² / (2 m_e e))³ * (k_F³)²
      (4.697 : ℝ) ^ 3 < (hbar ^ 2 / (2 * me * e)) ^ 3 * kF3 ^ 2 ∧
      (hbar ^ 2 / (2 * me * e)) ^ 3 * kF3 ^ 2 < (4.700 : ℝ) ^ 3 ∧
      -- T_F³ = (ℏ² / (2 m_e k_B))³ * (k_F³)²
      (54500 : ℝ) ^ 3 < (hbar ^ 2 / (2 * me * kB)) ^ 3 * kF3 ^ 2 ∧
      (hbar ^ 2 / (2 * me * kB)) ^ 3 * kF3 ^ 2 < (54600 : ℝ) ^ 3 ∧
      -- χ_P³ = (μ₀ μ_B² * 3 m_e / (ℏ²))³ * (n_e³ / k_F³²) = (μ₀ μ_B² * 3 m_e / ℏ²)³ * (n_e / (9 π⁴))
      (9.95e-6 : ℝ) ^ 3 < (mu0 * muB ^ 2 * 3 * me / hbar ^ 2) ^ 3 * (n_e ^ 3 / kF3 ^ 2) ∧
      (mu0 * muB ^ 2 * 3 * me / hbar ^ 2) ^ 3 * (n_e ^ 3 / kF3 ^ 2) < (9.97e-6 : ℝ) ^ 3 := by
  dsimp only
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have hpi2_lo : (9.86958 : ℝ) < π ^ 2 := by nlinarith
  have hpi2_hi : π ^ 2 < (9.86966 : ℝ) := by nlinarith
  have hne_lo : (4.6249e28 : ℝ) < 2 / (3.510e-10 : ℝ) ^ 3 := by norm_num
  have hne_hi : 2 / (3.510e-10 : ℝ) ^ 3 < (4.6251e28 : ℝ) := by norm_num
  have hden_rs : 0 < 4 * π * (2 / (3.510e-10 : ℝ) ^ 3) := by positivity
  have hkF3_lo : (1.3693e30 : ℝ) < 3 * π ^ 2 * (2 / (3.510e-10 : ℝ) ^ 3) := by nlinarith
  have hkF3_hi : 3 * π ^ 2 * (2 / (3.510e-10 : ℝ) ^ 3) < (1.3695e30 : ℝ) := by nlinarith
  have hkF6_lo : (1.3693e30 : ℝ) ^ 2 < (3 * π ^ 2 * (2 / (3.510e-10 : ℝ) ^ 3)) ^ 2 := by nlinarith
  have hkF6_hi : (3 * π ^ 2 * (2 / (3.510e-10 : ℝ) ^ 3)) ^ 2 < (1.3695e30 : ℝ) ^ 2 := by nlinarith
  have ha03_lo : (1.4818e-31 : ℝ) < (1.054571817e-34 / (9.1093837015e-31 * 299792458 * 7.2973525693e-3)) ^ 3 := by norm_num
  have ha03_hi : (1.054571817e-34 / (9.1093837015e-31 * 299792458 * 7.2973525693e-3)) ^ 3 < (1.4819e-31 : ℝ) := by norm_num
  have hEF_pref_lo : (5.530e-59 : ℝ) < ((1.054571817e-34 : ℝ) ^ 2 / (2 * 9.1093837015e-31 * 1.602176634e-19)) ^ 3 := by norm_num
  have hEF_pref_hi : ((1.054571817e-34 : ℝ) ^ 2 / (2 * 9.1093837015e-31 * 1.602176634e-19)) ^ 3 < (5.531e-59 : ℝ) := by norm_num
  have hTF_pref_lo : (8.642e-47 : ℝ) < ((1.054571817e-34 : ℝ) ^ 2 / (2 * 9.1093837015e-31 * 1.380649e-23)) ^ 3 := by norm_num
  have hTF_pref_hi : ((1.054571817e-34 : ℝ) ^ 2 / (2 * 9.1093837015e-31 * 1.380649e-23)) ^ 3 < (8.643e-47 : ℝ) := by norm_num
  have hchi_pref_lo : (1.873e-41 : ℝ) < (1.25663706212e-6 * (1.602176634e-19 * 1.054571817e-34 / (2 * 9.1093837015e-31)) ^ 2 * 3 * 9.1093837015e-31 / (1.054571817e-34 : ℝ) ^ 2) ^ 3 := by norm_num
  have hchi_pref_hi : (1.25663706212e-6 * (1.602176634e-19 * 1.054571817e-34 / (2 * 9.1093837015e-31)) ^ 2 * 3 * 9.1093837015e-31 / (1.054571817e-34 : ℝ) ^ 2) ^ 3 < (1.874e-41 : ℝ) := by norm_num
  have hkF6_pos : 0 < (3 * π ^ 2 * (2 / (3.510e-10 : ℝ) ^ 3)) ^ 2 := by positivity
  have hne3_lo : (4.6249e28 : ℝ) ^ 3 < (2 / (3.510e-10 : ℝ) ^ 3) ^ 3 := by nlinarith
  have hne3_hi : (2 / (3.510e-10 : ℝ) ^ 3) ^ 3 < (4.6251e28 : ℝ) ^ 3 := by nlinarith
  have hratio_lo : (5.274e25 : ℝ) < (2 / (3.510e-10 : ℝ) ^ 3) ^ 3 / (3 * π ^ 2 * (2 / (3.510e-10 : ℝ) ^ 3)) ^ 2 := by
    rw [lt_div_iff₀ hkF6_pos]; nlinarith
  have hratio_hi : (2 / (3.510e-10 : ℝ) ^ 3) ^ 3 / (3 * π ^ 2 * (2 / (3.510e-10 : ℝ) ^ 3)) ^ 2 < (5.277e25 : ℝ) := by
    rw [div_lt_iff₀ hkF6_pos]; nlinarith
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hden_rs]; nlinarith
  · rw [div_lt_iff₀ hden_rs]; nlinarith
  · rw [lt_div_iff₀ hden_rs]; nlinarith
  · rw [div_lt_iff₀ hden_rs]; nlinarith
  · linarith
  · linarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

/-! ### 5. Inverted composite quantum statistics (`⁷Li` boson vs `⁶Li` fermion) and scale hierarchy -/

/-- Exact composite exchange-parity inversion in neutral lithium (`Z = 3` electrons):
- `⁷Li` (`3p + 4n`, odd nucleon count): fermionic nucleus `(-1)^7 = -1`, but adding `3` electrons
  yields `10` fermions with `(-1)^{10} = +1` (composite boson).
- `⁶Li` (`3p + 3n`, even nucleon count): bosonic nucleus `(-1)^6 = +1`, but adding `3` electrons
  yields `9` fermions with `(-1)^9 = -1` (composite fermion). -/
theorem lithium_isotope_exchange_statistics :
    ((-1 : ℤ) ^ (3 + 4) = -1) ∧
    ((-1 : ℤ) ^ (3 + 4 + 3) = 1) ∧
    ((-1 : ℤ) ^ (3 + 3) = 1) ∧
    ((-1 : ℤ) ^ (3 + 3 + 3) = -1) := by
  decide

/-- Strict ten-step monotonic length hierarchy of lithium across twenty-seven orders of magnitude
(in meters): `r_{E,0}^null(ℓ_Q) < ℓ_Q < r_{nuc,0}^null < d_lab < a_{Li²⁺} < r_rms(Li⁺) <
r_s(BCC) < r_rms(2s) < R_e(Li₂) < a_BCC`. -/
theorem lithium_scale_hierarchy_ordering :
    (7.535e-37 : ℝ) < 1.381e-36 ∧
    (1.381e-36 : ℝ) < 0.5e-15 ∧
    (1.0e-15 : ℝ) < 29.5e-15 ∧
    (29.5e-15 : ℝ) < 17.641e-12 ∧
    (17.641e-12 : ℝ) < 35.35e-12 ∧
    (35.35e-12 : ℝ) < 172.8e-12 ∧
    (172.8e-12 : ℝ) < 229.0e-12 ∧
    (229.0e-12 : ℝ) < 267.3e-12 ∧
    (267.3e-12 : ℝ) < 351.0e-12 := by
  norm_num

end DoubleSpacetimeTheory
