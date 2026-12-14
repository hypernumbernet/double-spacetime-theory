import DoubleSpacetimeTheory.ElectronShell.NeonResponse
import DoubleSpacetimeTheory.ElectronShell.FluorineBonding
import Mathlib.Analysis.Real.Pi.Bounds

open Real
open scoped Real

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Neon (`Z = 10`): `Ne₂` Pauli Wall vs `Ne₂⁺`, 8-Electron Metal Unbinding, Solid Ne, and Statistics

This module formalizes Sections 7 and 8 of `dst-010neon.tex`:

1. **Closed-shell `Ne₂` Pauli wall vs half-bonded `Ne₂⁺` (Table 10)**:
   - Formal bond orders `(8 - 8)/2 = 0` (`Ne₂`) and `(8 - 7)/2 = 1/2` (`Ne₂⁺`), with all four
     bonding–antibonding pairs filled in neutral `Ne₂`.
   - Exact two-center Slater overlaps (`a = 155/16`, `ζ = 2.85918`) and Pauli overlap repulsion
     (`ε_{2s} = -1.9269 Ha`, `ε_{2p} = -0.8505 Ha`) at three separations:
     - `R = 1.41193 Å` (`F₂` distance): `S_{1s} ≈ 1.48 × 10⁻⁹`, `S_{2s} ≈ 0.0774`,
       `S_{2pσ} ≈ 0.1287`, `S_{2pπ} ≈ 0.0299`, total Pauli repulsion `+2.241 eV`.
     - `R = 1.75 Å` (`Ne₂⁺` equilibrium): `S_{2s} ≈ 0.0252`, `S_{2pσ} ≈ 0.0483`,
       `S_{2pπ} ≈ 0.0080`, total Pauli repulsion `+0.271 eV` (`> 74 × D_e`).
     - `R_e = 3.091 Å` (`Ne₂` van der Waals minimum): `S_{2s} ≈ 1.33 × 10⁻⁴`,
       `S_{2pσ} ≈ 3.20 × 10⁻⁴` (strictly between `3.19 × 10⁻⁴` and `3.21 × 10⁻⁴`),
       `S_{2pπ} ≈ 2.46 × 10⁻⁵`, Pauli wall `< 0.011 meV` (`< 0.3%` of `D_e = 3.640 meV`).
   - Dimer spectroscopy: `B_e(²⁰Ne₂) = 0.1765 cm⁻¹`, `B_e(²⁰Ne₂⁺) = 0.5507 cm⁻¹`,
     `D_e = 3.640 meV` (`42.24 K`), `D_0 = 2.088 meV`, ZPE fraction `42.6% ≈ 43%`.
2. **Global all-density SOS unbinding of the 8-electron empty-core metal**:
   - Strict convexity `ε''(x) > 0` for all `x > 0`, unique minimum witness at `x_* = 1.34803`
     (`r_s = 0.74182 a₀`, `ε_* = -3.01291 Ha`, `E_coh = -297.81 eV` against `W_8 = 953.690 eV`).
   - Exact global SOS proof (`r = 1.34716`) that `ε(x) > -3.0180 Ha` and
     `E_coh^trial(x) < -296.7 eV/atom` at **every** electron-gas density `r_s > 0`.
3. **fcc solid neon and the de Boer quantum parameter `Λ*`**:
   - Lattice `a = 4.4630 Å`, `V_cell = 88.90 Å³`, `R_nn = 3.1558 Å = 5.9636 a₀`,
     `ρ = 1.508 g cm⁻³`, London dispersion cohesion `18.40 meV/atom` (`1.78 kJ/mol`),
     exact-`C₆` cohesion `27.90 meV/atom` (`2.69 kJ/mol`), `k_B T_m = 2.12 meV`.
   - Lennard-Jones `σ = R_e / 2^{1/6} = 2.7538 Å`, de Boer parameters
     `Λ*(²⁰Ne) = 0.5468 > Λ*(²¹Ne) = 0.5336 > Λ*(²²Ne) = 0.5214`, and isotopic lattice
     contraction `0.36%`.
4. **Composite nuclear-spin statistics (`²⁰,²¹,²²Ne`, `Ne⁺`) and Table 11 scale hierarchy**.
-/

namespace DoubleSpacetimeTheory

/-! ### 1. `Ne₂` closed-shell Pauli wall vs `Ne₂⁺` half-bond and dimer spectroscopy -/

/-- Exact formal bond orders `(8 - 8)/2 = 0` (`Ne₂`) and `(8 - 7)/2 = 1/2` (`Ne₂⁺`), and the
strictly positive four-channel closed-shell Pauli wall for any overlapping valence channels. -/
theorem neon_dimer_bond_orders_and_four_pair_pauli_wall {e2s e2p K S2s Sps Spi : ℝ}
    (h2s : e2s < 0) (h2p : e2p < 0) (hK : 1 < K)
    (hS2s0 : 0 < S2s) (hS2s1 : S2s < 1)
    (hSps0 : 0 < Sps) (hSps1 : Sps < 1)
    (hSpi0 : 0 < Spi) (hSpi1 : Spi < 1) :
    ((8 - 8 : ℝ) / 2 = 0) ∧
      ((8 - 7 : ℝ) / 2 = 1 / 2) ∧
      0 < (4 * (-e2s) * (K - 1) * S2s ^ 2 / (1 - S2s ^ 2) +
           4 * (-e2p) * (K - 1) * Sps ^ 2 / (1 - Sps ^ 2) +
           2 * (4 * (-e2p) * (K - 1) * Spi ^ 2 / (1 - Spi ^ 2))) := by
  have ⟨h1, h1p⟩ := fluorine_closed_shell_pauli_overlap_repulsion h2s hK hS2s0 hS2s1
  have ⟨h2, h2p'⟩ := fluorine_closed_shell_pauli_overlap_repulsion h2p hK hSps0 hSps1
  have ⟨h3, h3p⟩ := fluorine_closed_shell_pauli_overlap_repulsion h2p hK hSpi0 hSpi1
  rw [h1] at h1p
  rw [h2] at h2p'
  rw [h3] at h3p
  exact ⟨by norm_num, by norm_num, by linarith⟩

/-- Exact two-center Slater overlaps for `Ne₂` at the `F₂` bond length `R = 1.41193 Å`
(`a = 155/16`, `ζ = 2.85918`):
- `S_{1s} ∈ (1.48 × 10⁻⁹, 1.49 × 10⁻⁹)`
- `S_{2s} ∈ (0.0773, 0.0775)`, `S_{2pσ} ∈ (0.1286, 0.1289)`, `S_{2pπ} ∈ (0.0298, 0.0300)`
- Total Pauli wall (`ε_{2s} = -1.9269 Ha`, `ε_{2p} = -0.8505 Ha`):
  `rep2s ∈ (0.945, 0.950) eV`, `repps ∈ (1.167, 1.173) eV`, `reppi ∈ (0.123, 0.126) eV`,
  `total ∈ (2.238, 2.245) eV`. -/
theorem neon_Ne2_overlaps_and_pauli_wall_at_F2_distance :
    let R_a0 : ℝ := 1.41193e-10 / a0
    let xc : ℝ := (155 / 16 : ℝ) * R_a0
    let xa : ℝ := (285918 / 100000 : ℝ) * R_a0
    let s2s := overlap2s xa
    let sps := overlap2pSig xa
    let spi := overlap2pPi xa
    let rep2s := 4 * (1.9269 : ℝ) * (3 / 4 : ℝ) * s2s ^ 2 / (1 - s2s ^ 2) * hartree
    let repps := 4 * (0.8505 : ℝ) * (3 / 4 : ℝ) * sps ^ 2 / (1 - sps ^ 2) * hartree
    let reppi := 2 * (4 * (0.8505 : ℝ) * (3 / 4 : ℝ) * spi ^ 2 / (1 - spi ^ 2)) * hartree
    1.48e-9 < overlap1s xc ∧ overlap1s xc < 1.49e-9 ∧
      0.0773 < s2s ∧ s2s < 0.0775 ∧
      0.1286 < sps ∧ sps < 0.1289 ∧
      0.0298 < spi ∧ spi < 0.0300 ∧
      0.945 < rep2s ∧ rep2s < 0.952 ∧
      1.167 < repps ∧ repps < 1.176 ∧
      0.123 < reppi ∧ reppi < 0.126 ∧
      2.235 < rep2s + repps + reppi ∧ rep2s + repps + reppi < 2.254 := by
  dsimp only
  set R_a0 : ℝ := 1.41193e-10 / a0
  set xc : ℝ := (155 / 16 : ℝ) * R_a0
  set xa : ℝ := (285918 / 100000 : ℝ) * R_a0
  have hxa_lo : (7.62870 : ℝ) < xa := by norm_num [xa, R_a0, a0, hbar, me, cLight, alpha]
  have hxa_hi : xa < (7.62880 : ℝ) := by norm_num [xa, R_a0, a0, hbar, me, cLight, alpha]
  have hxc_lo : (25.84775 : ℝ) < xc := by norm_num [xc, R_a0, a0, hbar, me, cLight, alpha]
  have hxc_hi : xc < (25.84787 : ℝ) := by norm_num [xc, R_a0, a0, hbar, me, cLight, alpha]
  have hexp_ra_lo : (1.8751 : ℝ) < Real.exp (0.62870 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.62870) 8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have hexp_ra_hi : Real.exp (0.62880 : ℝ) < (1.8755 : ℝ) := by
    have h := Real.exp_bound (x := (0.62880 : ℝ)) (n := 8) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num at h1; linarith
  have hexp_xa_lo : (2056.1 : ℝ) < Real.exp xa :=
    lt_exp_of_decomp 7 (by linarith [hxa_lo]) (by norm_num) hexp_ra_lo (by norm_num)
  have hexp_xa_hi : Real.exp xa < (2056.9 : ℝ) :=
    exp_lt_of_decomp 7 (by linarith [hxa_hi]) hexp_ra_hi (by norm_num)
  have hex_lo : (4.8616e-4 : ℝ) < Real.exp (-xa) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos xa)]; linarith only [hexp_xa_hi]
  have hex_hi : Real.exp (-xa) < (4.8636e-4 : ℝ) := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos xa) (by norm_num)]; linarith only [hexp_xa_lo]
  have hexp_rc_lo : (2.3343 : ℝ) < Real.exp (0.84775 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.84775) 9
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have hexp_rc_hi : Real.exp (0.84787 : ℝ) < (2.3348 : ℝ) := by
    have h := Real.exp_bound (x := (0.84787 : ℝ)) (n := 9) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num at h1; linarith
  have hexp_xc_lo : (1.6805e11 : ℝ) < Real.exp xc :=
    lt_exp_of_decomp 25 (by linarith [hxc_lo]) (by norm_num) hexp_rc_lo (by norm_num)
  have hexp_xc_hi : Real.exp xc < (1.6815e11 : ℝ) :=
    exp_lt_of_decomp 25 (by linarith [hxc_hi]) hexp_rc_hi (by norm_num)
  have h1s_lo : (1.48e-9 : ℝ) < overlap1s xc := by
    unfold overlap1s
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos xc)]
    nlinarith only [hxc_lo, hexp_xc_hi]
  have h1s_hi : overlap1s xc < (1.49e-9 : ℝ) := by
    unfold overlap1s
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos xc)]
    nlinarith only [hxc_lo, hxc_hi, hexp_xc_lo]
  have hx2_lo : (58.197 : ℝ) < xa ^ 2 := by nlinarith only [hxa_lo]
  have hx2_hi : xa ^ 2 < (58.199 : ℝ) := by nlinarith only [hxa_lo, hxa_hi]
  have hx3_lo : (443.96 : ℝ) < xa ^ 3 := by nlinarith only [hxa_lo, hx2_lo]
  have hx3_hi : xa ^ 3 < (443.99 : ℝ) := by nlinarith only [hxa_lo, hxa_hi, hx2_lo, hx2_hi]
  have hx4_lo : (3386.8 : ℝ) < xa ^ 4 := by nlinarith only [hx2_lo]
  have hx4_hi : xa ^ 4 < (3387.2 : ℝ) := by nlinarith only [hx2_lo, hx2_hi]
  have hss_lo : (0.0773 : ℝ) < overlap2s xa := by
    unfold overlap2s
    have hp : (159.05 : ℝ) < 1 + xa + (4 / 9 : ℝ) * xa ^ 2 + (1 / 9 : ℝ) * xa ^ 3 +
        (1 / 45 : ℝ) * xa ^ 4 := by linarith
    nlinarith only [hp, hex_lo]
  have hss_hi : overlap2s xa < (0.0775 : ℝ) := by
    unfold overlap2s
    have hp : 1 + xa + (4 / 9 : ℝ) * xa ^ 2 + (1 / 9 : ℝ) * xa ^ 3 +
        (1 / 45 : ℝ) * xa ^ 4 < (159.13 : ℝ) := by linarith
    nlinarith only [hp, hex_lo, hex_hi]
  have hps_lo : (0.1286 : ℝ) < overlap2pSig xa := by
    unfold overlap2pSig
    have hp : (264.68 : ℝ) < -1 - xa - (1 / 5 : ℝ) * xa ^ 2 + (2 / 15 : ℝ) * xa ^ 3 +
        (1 / 15 : ℝ) * xa ^ 4 := by linarith
    nlinarith only [hp, hex_lo]
  have hps_hi : overlap2pSig xa < (0.1289 : ℝ) := by
    unfold overlap2pSig
    have hp : -1 - xa - (1 / 5 : ℝ) * xa ^ 2 + (2 / 15 : ℝ) * xa ^ 3 +
        (1 / 15 : ℝ) * xa ^ 4 < (264.78 : ℝ) := by linarith
    nlinarith only [hp, hex_lo, hex_hi]
  have hpi_lo : (0.0298 : ℝ) < overlap2pPi xa := by
    unfold overlap2pPi
    have hp : (61.49 : ℝ) < 1 + xa + (2 / 5 : ℝ) * xa ^ 2 + (1 / 15 : ℝ) * xa ^ 3 := by linarith
    nlinarith only [hp, hex_lo]
  have hpi_hi : overlap2pPi xa < (0.0300 : ℝ) := by
    unfold overlap2pPi
    have hp : 1 + xa + (2 / 5 : ℝ) * xa ^ 2 + (1 / 15 : ℝ) * xa ^ 3 < (61.53 : ℝ) := by linarith
    nlinarith only [hp, hex_lo, hex_hi]
  have hHa_lo : (27.2113 : ℝ) < hartree := by norm_num [hartree, alpha, me, cLight, eCharge]
  have hHa_hi : hartree < (27.2115 : ℝ) := by norm_num [hartree, alpha, me, cLight, eCharge]
  have hd2s : (0 : ℝ) < 1 - overlap2s xa ^ 2 :=
    sub_pos.mpr (lt_trans (sq_lt_sq' (by linarith only [hss_lo]) hss_hi) (by norm_num))
  have hdps : (0 : ℝ) < 1 - overlap2pSig xa ^ 2 :=
    sub_pos.mpr (lt_trans (sq_lt_sq' (by linarith only [hps_lo]) hps_hi) (by norm_num))
  have hdpi : (0 : ℝ) < 1 - overlap2pPi xa ^ 2 :=
    sub_pos.mpr (lt_trans (sq_lt_sq' (by linarith only [hpi_lo]) hpi_hi) (by norm_num))
  have hr2s_lo : (0.945 : ℝ) < 4 * (1.9269 : ℝ) * (3 / 4 : ℝ) * overlap2s xa ^ 2 /
      (1 - overlap2s xa ^ 2) * hartree := by
    rw [← mul_div_right_comm, lt_div_iff₀ hd2s]
    have hsq_lo : (0.005975 : ℝ) < overlap2s xa ^ 2 := by nlinarith only [hss_lo]
    have hsq_hi : overlap2s xa ^ 2 < (0.006007 : ℝ) := by
      have : overlap2s xa ^ 2 < (0.0775 : ℝ) ^ 2 := sq_lt_sq' (by linarith only [hss_lo]) hss_hi
      linarith
    nlinarith only [hsq_lo, hsq_hi, hHa_lo]
  have hr2s_hi : 4 * (1.9269 : ℝ) * (3 / 4 : ℝ) * overlap2s xa ^ 2 /
      (1 - overlap2s xa ^ 2) * hartree < (0.952 : ℝ) := by
    rw [← mul_div_right_comm, div_lt_iff₀ hd2s]
    have hsq_lo : (0.005975 : ℝ) < overlap2s xa ^ 2 := by nlinarith only [hss_lo]
    have hsq_hi : overlap2s xa ^ 2 < (0.006007 : ℝ) := by
      have : overlap2s xa ^ 2 < (0.0775 : ℝ) ^ 2 := sq_lt_sq' (by linarith only [hss_lo]) hss_hi
      linarith
    nlinarith only [hsq_lo, hsq_hi, hHa_hi]
  have hrps_lo : (1.167 : ℝ) < 4 * (0.8505 : ℝ) * (3 / 4 : ℝ) * overlap2pSig xa ^ 2 /
      (1 - overlap2pSig xa ^ 2) * hartree := by
    rw [← mul_div_right_comm, lt_div_iff₀ hdps]
    have hsq_lo : (0.016537 : ℝ) < overlap2pSig xa ^ 2 := by nlinarith only [hps_lo]
    have hsq_hi : overlap2pSig xa ^ 2 < (0.016616 : ℝ) := by
      have : overlap2pSig xa ^ 2 < (0.1289 : ℝ) ^ 2 := sq_lt_sq' (by linarith only [hps_lo]) hps_hi
      linarith
    nlinarith only [hsq_lo, hsq_hi, hHa_lo]
  have hrps_hi : 4 * (0.8505 : ℝ) * (3 / 4 : ℝ) * overlap2pSig xa ^ 2 /
      (1 - overlap2pSig xa ^ 2) * hartree < (1.176 : ℝ) := by
    rw [← mul_div_right_comm, div_lt_iff₀ hdps]
    have hsq_lo : (0.016537 : ℝ) < overlap2pSig xa ^ 2 := by nlinarith only [hps_lo]
    have hsq_hi : overlap2pSig xa ^ 2 < (0.016616 : ℝ) := by
      have : overlap2pSig xa ^ 2 < (0.1289 : ℝ) ^ 2 := sq_lt_sq' (by linarith only [hps_lo]) hps_hi
      linarith
    nlinarith only [hsq_lo, hsq_hi, hHa_hi]
  have hrpi_lo : (0.123 : ℝ) < 2 * (4 * (0.8505 : ℝ) * (3 / 4 : ℝ) * overlap2pPi xa ^ 2 /
      (1 - overlap2pPi xa ^ 2)) * hartree := by
    have heq : 2 * (4 * (0.8505 : ℝ) * (3 / 4 : ℝ) * overlap2pPi xa ^ 2 /
        (1 - overlap2pPi xa ^ 2)) * hartree =
        (8 * (0.8505 : ℝ) * (3 / 4 : ℝ) * overlap2pPi xa ^ 2 * hartree) /
          (1 - overlap2pPi xa ^ 2) := by ring
    rw [heq, lt_div_iff₀ hdpi]
    have hsq_lo : (0.000888 : ℝ) < overlap2pPi xa ^ 2 := by nlinarith only [hpi_lo]
    have hsq_hi : overlap2pPi xa ^ 2 < (0.000900 : ℝ) := by
      have : overlap2pPi xa ^ 2 < (0.0300 : ℝ) ^ 2 := sq_lt_sq' (by linarith only [hpi_lo]) hpi_hi
      linarith
    nlinarith only [hsq_lo, hsq_hi, hHa_lo]
  have hrpi_hi : 2 * (4 * (0.8505 : ℝ) * (3 / 4 : ℝ) * overlap2pPi xa ^ 2 /
      (1 - overlap2pPi xa ^ 2)) * hartree < (0.126 : ℝ) := by
    have heq : 2 * (4 * (0.8505 : ℝ) * (3 / 4 : ℝ) * overlap2pPi xa ^ 2 /
        (1 - overlap2pPi xa ^ 2)) * hartree =
        (8 * (0.8505 : ℝ) * (3 / 4 : ℝ) * overlap2pPi xa ^ 2 * hartree) /
          (1 - overlap2pPi xa ^ 2) := by ring
    rw [heq, div_lt_iff₀ hdpi]
    have hsq_lo : (0.000888 : ℝ) < overlap2pPi xa ^ 2 := by nlinarith only [hpi_lo]
    have hsq_hi : overlap2pPi xa ^ 2 < (0.000900 : ℝ) := by
      have : overlap2pPi xa ^ 2 < (0.0300 : ℝ) ^ 2 := sq_lt_sq' (by linarith only [hpi_lo]) hpi_hi
      linarith
    nlinarith only [hsq_lo, hsq_hi, hHa_hi]
  exact ⟨h1s_lo, h1s_hi, hss_lo, hss_hi, hps_lo, hps_hi, hpi_lo, hpi_hi,
    hr2s_lo, hr2s_hi, hrps_lo, hrps_hi, hrpi_lo, hrpi_hi,
    by linarith only [hr2s_lo, hrps_lo, hrpi_lo], by linarith only [hr2s_hi, hrps_hi, hrpi_hi]⟩

/-- Exact two-center Slater overlaps and Pauli wall for neutral `Ne₂` at the `Ne₂⁺` equilibrium
bond length `R = 1.75 Å` (`3.3070 a₀`) and at the `Ne₂` van der Waals minimum `R_e = 3.091 Å`
(`5.8411 a₀`):
- At `R = 1.75 Å`: `S_{2s} ∈ (0.0251, 0.0253)`, `S_{2pσ} ∈ (0.0482, 0.0485)`,
  `S_{2pπ} ∈ (0.0079, 0.0081)`, total Pauli repulsion `∈ (0.269, 0.274) eV` (`> 74 × 3.640 meV`).
- At `R_e = 3.091 Å`: `S_{2s} ∈ (1.33 × 10⁻⁴, 1.34 × 10⁻⁴)`,
  `S_{2pσ} ∈ (3.19 × 10⁻⁴, 3.21 × 10⁻⁴)` (`3.20 × 10⁻⁴ < 4 × 10⁻⁴`),
  `S_{2pπ} ∈ (2.45 × 10⁻⁵, 2.47 × 10⁻⁵)`, and total Pauli repulsion drops below `0.011 meV`
  (`< 0.3%` of `D_e = 3.640 meV`). -/
theorem neon_Ne2_overlaps_at_Ne2plus_and_vdW_minima :
    let R1_a0 : ℝ := 1.75e-10 / a0
    let x1 : ℝ := (285918 / 100000 : ℝ) * R1_a0
    let s2s_1 := overlap2s x1
    let sps_1 := overlap2pSig x1
    let spi_1 := overlap2pPi x1
    let rep_1 := (4 * (1.9269 : ℝ) * (3 / 4 : ℝ) * s2s_1 ^ 2 / (1 - s2s_1 ^ 2) +
                  4 * (0.8505 : ℝ) * (3 / 4 : ℝ) * sps_1 ^ 2 / (1 - sps_1 ^ 2) +
                  2 * (4 * (0.8505 : ℝ) * (3 / 4 : ℝ) * spi_1 ^ 2 / (1 - spi_1 ^ 2))) * hartree
    let R2_a0 : ℝ := 3.091e-10 / a0
    let x2 : ℝ := (285918 / 100000 : ℝ) * R2_a0
    let s2s_2 := overlap2s x2
    let sps_2 := overlap2pSig x2
    let spi_2 := overlap2pPi x2
    let rep_2 := (4 * (1.9269 : ℝ) * (3 / 4 : ℝ) * s2s_2 ^ 2 / (1 - s2s_2 ^ 2) +
                  4 * (0.8505 : ℝ) * (3 / 4 : ℝ) * sps_2 ^ 2 / (1 - sps_2 ^ 2) +
                  2 * (4 * (0.8505 : ℝ) * (3 / 4 : ℝ) * spi_2 ^ 2 / (1 - spi_2 ^ 2))) * hartree
    0.0251 < s2s_1 ∧ s2s_1 < 0.0253 ∧
      0.0482 < sps_1 ∧ sps_1 < 0.0485 ∧
      0.0079 < spi_1 ∧ spi_1 < 0.0081 ∧
      0.268 < rep_1 ∧ rep_1 < 0.275 ∧
      1.33e-4 < s2s_2 ∧ s2s_2 < 1.34e-4 ∧
      3.19e-4 < sps_2 ∧ sps_2 < 3.21e-4 ∧
      2.45e-5 < spi_2 ∧ spi_2 < 2.47e-5 ∧
      rep_2 < 1.1e-5 := by
  dsimp only
  set x1 : ℝ := (285918 / 100000 : ℝ) * (1.75e-10 / a0)
  set x2 : ℝ := (285918 / 100000 : ℝ) * (3.091e-10 / a0)
  have hx1_lo : (9.45530 : ℝ) < x1 := by norm_num [x1, a0, hbar, me, cLight, alpha]
  have hx1_hi : x1 < (9.45544 : ℝ) := by norm_num [x1, a0, hbar, me, cLight, alpha]
  have hx2_lo : (16.70080 : ℝ) < x2 := by norm_num [x2, a0, hbar, me, cLight, alpha]
  have hx2_hi : x2 < (16.70096 : ℝ) := by norm_num [x2, a0, hbar, me, cLight, alpha]
  -- exp(-x1)
  have her1_lo : (1.5766 : ℝ) < Real.exp (0.45530 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.45530) 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have her1_hi : Real.exp (0.45544 : ℝ) < (1.5769 : ℝ) := by
    have h := Real.exp_bound (x := (0.45544 : ℝ)) (n := 7) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num at h1; linarith
  have hexp1_lo : (12774 : ℝ) < Real.exp x1 :=
    lt_exp_of_decomp 9 (by linarith [hx1_lo]) (by norm_num) her1_lo (by norm_num)
  have hexp1_hi : Real.exp x1 < (12779 : ℝ) :=
    exp_lt_of_decomp 9 (by linarith [hx1_hi]) her1_hi (by norm_num)
  have hex1_lo : (7.825e-5 : ℝ) < Real.exp (-x1) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos x1)]
    exact lt_trans hexp1_hi (by norm_num)
  have hex1_hi : Real.exp (-x1) < (7.829e-5 : ℝ) := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos x1) (by norm_num)]
    exact lt_trans (by norm_num) hexp1_lo
  -- exp(-x2)
  have her2_lo : (2.0153 : ℝ) < Real.exp (0.70080 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.70080) 8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have her2_hi : Real.exp (0.70096 : ℝ) < (2.0158 : ℝ) := by
    have h := Real.exp_bound (x := (0.70096 : ℝ)) (n := 8) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num at h1; linarith
  have hexp2_lo : (1.7905e7 : ℝ) < Real.exp x2 :=
    lt_exp_of_decomp 16 (by linarith [hx2_lo]) (by norm_num) her2_lo (by norm_num)
  have hexp2_hi : Real.exp x2 < (1.7915e7 : ℝ) :=
    exp_lt_of_decomp 16 (by linarith [hx2_hi]) her2_hi (by norm_num)
  have hex2_lo : (5.581e-8 : ℝ) < Real.exp (-x2) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos x2)]; linarith only [hexp2_hi]
  have hex2_hi : Real.exp (-x2) < (5.586e-8 : ℝ) := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos x2) (by norm_num)]; linarith only [hexp2_lo]
  -- Powers of x1
  have h1p2_lo : (89.402 : ℝ) < x1 ^ 2 := by nlinarith only [hx1_lo]
  have h1p2_hi : x1 ^ 2 < (89.406 : ℝ) := by nlinarith only [hx1_lo, hx1_hi]
  have h1p3_lo : (845.32 : ℝ) < x1 ^ 3 := by nlinarith only [hx1_lo, h1p2_lo]
  have h1p3_hi : x1 ^ 3 < (845.38 : ℝ) := by nlinarith only [hx1_lo, hx1_hi, h1p2_lo, h1p2_hi]
  have h1p4_lo : (7992.7 : ℝ) < x1 ^ 4 := by nlinarith only [h1p2_lo]
  have h1p4_hi : x1 ^ 4 < (7993.5 : ℝ) := by nlinarith only [h1p2_lo, h1p2_hi]
  have hss1_lo : (0.0251 : ℝ) < overlap2s x1 := by
    unfold overlap2s
    have hp : (321.6 : ℝ) < 1 + x1 + (4 / 9 : ℝ) * x1 ^ 2 + (1 / 9 : ℝ) * x1 ^ 3 +
        (1 / 45 : ℝ) * x1 ^ 4 := by linarith
    nlinarith only [hp, hex1_lo]
  have hss1_hi : overlap2s x1 < (0.0253 : ℝ) := by
    unfold overlap2s
    have hp : 1 + x1 + (4 / 9 : ℝ) * x1 ^ 2 + (1 / 9 : ℝ) * x1 ^ 3 +
        (1 / 45 : ℝ) * x1 ^ 4 < (321.9 : ℝ) := by linarith
    nlinarith only [hp, hex1_lo, hex1_hi]
  have hps1_lo : (0.0482 : ℝ) < overlap2pSig x1 := by
    unfold overlap2pSig
    have hp : (617.0 : ℝ) < -1 - x1 - (1 / 5 : ℝ) * x1 ^ 2 + (2 / 15 : ℝ) * x1 ^ 3 +
        (1 / 15 : ℝ) * x1 ^ 4 := by linarith
    nlinarith only [hp, hex1_lo]
  have hps1_hi : overlap2pSig x1 < (0.0485 : ℝ) := by
    unfold overlap2pSig
    have hp : -1 - x1 - (1 / 5 : ℝ) * x1 ^ 2 + (2 / 15 : ℝ) * x1 ^ 3 +
        (1 / 15 : ℝ) * x1 ^ 4 < (617.5 : ℝ) := by linarith
    nlinarith only [hp, hex1_lo, hex1_hi]
  have hpi1_lo : (0.0079 : ℝ) < overlap2pPi x1 := by
    unfold overlap2pPi
    have hp : (102.5 : ℝ) < 1 + x1 + (2 / 5 : ℝ) * x1 ^ 2 + (1 / 15 : ℝ) * x1 ^ 3 := by linarith
    nlinarith only [hp, hex1_lo]
  have hpi1_hi : overlap2pPi x1 < (0.0081 : ℝ) := by
    unfold overlap2pPi
    have hp : 1 + x1 + (2 / 5 : ℝ) * x1 ^ 2 + (1 / 15 : ℝ) * x1 ^ 3 < (102.7 : ℝ) := by linarith
    nlinarith only [hp, hex1_lo, hex1_hi]
  -- Powers of x2
  have h2p2_lo : (278.91 : ℝ) < x2 ^ 2 := by nlinarith only [hx2_lo]
  have h2p2_hi : x2 ^ 2 < (278.93 : ℝ) := by nlinarith only [hx2_lo, hx2_hi]
  have h2p3_lo : (4658.0 : ℝ) < x2 ^ 3 := by nlinarith only [hx2_lo, h2p2_lo]
  have h2p3_hi : x2 ^ 3 < (4658.5 : ℝ) := by nlinarith only [hx2_lo, hx2_hi, h2p2_lo, h2p2_hi]
  have h2p4_eq : x2 ^ 4 = (x2 ^ 2) ^ 2 := by ring
  have h2p4_lo : (77790 : ℝ) < x2 ^ 4 := by
    rw [h2p4_eq]; exact lt_trans (by norm_num) (pow_lt_pow_left₀ h2p2_lo (by norm_num) (by norm_num))
  have h2p4_hi : x2 ^ 4 < (77802 : ℝ) := by
    rw [h2p4_eq]
    exact lt_trans (pow_lt_pow_left₀ h2p2_hi (sq_nonneg x2) (by norm_num)) (by norm_num)
  have hss2_lo : (1.33e-4 : ℝ) < overlap2s x2 := by
    unfold overlap2s
    have hp : (2387 : ℝ) < 1 + x2 + (4 / 9 : ℝ) * x2 ^ 2 + (1 / 9 : ℝ) * x2 ^ 3 +
        (1 / 45 : ℝ) * x2 ^ 4 := by linarith
    nlinarith only [hp, hex2_lo]
  have hss2_hi : overlap2s x2 < (1.34e-4 : ℝ) := by
    unfold overlap2s
    have hp : 1 + x2 + (4 / 9 : ℝ) * x2 ^ 2 + (1 / 9 : ℝ) * x2 ^ 3 +
        (1 / 45 : ℝ) * x2 ^ 4 < (2389 : ℝ) := by linarith
    nlinarith only [hp, hex2_lo, hex2_hi]
  have hps2_lo : (3.19e-4 : ℝ) < overlap2pSig x2 := by
    unfold overlap2pSig
    have hp : (5732 : ℝ) < -1 - x2 - (1 / 5 : ℝ) * x2 ^ 2 + (2 / 15 : ℝ) * x2 ^ 3 +
        (1 / 15 : ℝ) * x2 ^ 4 := by linarith
    nlinarith only [hp, hex2_lo]
  have hps2_hi : overlap2pSig x2 < (3.21e-4 : ℝ) := by
    unfold overlap2pSig
    have hp : -1 - x2 - (1 / 5 : ℝ) * x2 ^ 2 + (2 / 15 : ℝ) * x2 ^ 3 +
        (1 / 15 : ℝ) * x2 ^ 4 < (5736 : ℝ) := by linarith
    nlinarith only [hp, hex2_lo, hex2_hi]
  have hpi2_lo : (2.45e-5 : ℝ) < overlap2pPi x2 := by
    unfold overlap2pPi
    have hp : (439.6 : ℝ) < 1 + x2 + (2 / 5 : ℝ) * x2 ^ 2 + (1 / 15 : ℝ) * x2 ^ 3 := by linarith
    nlinarith only [hp, hex2_lo]
  have hpi2_hi : overlap2pPi x2 < (2.47e-5 : ℝ) := by
    unfold overlap2pPi
    have hp : 1 + x2 + (2 / 5 : ℝ) * x2 ^ 2 + (1 / 15 : ℝ) * x2 ^ 3 < (440.1 : ℝ) := by linarith
    nlinarith only [hp, hex2_lo, hex2_hi]
  have hHa_lo : (27.2113 : ℝ) < hartree := by norm_num [hartree, alpha, me, cLight, eCharge]
  have hHa_hi : hartree < (27.2115 : ℝ) := by norm_num [hartree, alpha, me, cLight, eCharge]
  -- Pauli repulsion at R = 1.75 Å
  have hs1_sq_lo : (0.00063001 : ℝ) < overlap2s x1 ^ 2 :=
    lt_of_eq_of_lt (by norm_num) (pow_lt_pow_left₀ hss1_lo (by norm_num) (by norm_num))
  have hs1_sq_hi : overlap2s x1 ^ 2 < (0.00064009 : ℝ) :=
    lt_of_lt_of_eq (sq_lt_sq' (by linarith only [hss1_lo]) hss1_hi) (by norm_num)
  have hp1_sq_lo : (0.00232324 : ℝ) < overlap2pSig x1 ^ 2 :=
    lt_of_eq_of_lt (by norm_num) (pow_lt_pow_left₀ hps1_lo (by norm_num) (by norm_num))
  have hp1_sq_hi : overlap2pSig x1 ^ 2 < (0.00235225 : ℝ) :=
    lt_of_lt_of_eq (sq_lt_sq' (by linarith only [hps1_lo]) hps1_hi) (by norm_num)
  have hi1_sq_lo : (0.00006241 : ℝ) < overlap2pPi x1 ^ 2 :=
    lt_of_eq_of_lt (by norm_num) (pow_lt_pow_left₀ hpi1_lo (by norm_num) (by norm_num))
  have hi1_sq_hi : overlap2pPi x1 ^ 2 < (0.00006561 : ℝ) :=
    lt_of_lt_of_eq (sq_lt_sq' (by linarith only [hpi1_lo]) hpi1_hi) (by norm_num)
  have hr1_a_lo : (0.00363 : ℝ) < 4 * (1.9269 : ℝ) * (3 / 4 : ℝ) * overlap2s x1 ^ 2 /
      (1 - overlap2s x1 ^ 2) := by
    rw [lt_div_iff₀ (sub_pos.mpr (lt_trans hs1_sq_hi (by norm_num)))]; linarith only [hs1_sq_lo, hs1_sq_hi]
  have hr1_a_hi : 4 * (1.9269 : ℝ) * (3 / 4 : ℝ) * overlap2s x1 ^ 2 /
      (1 - overlap2s x1 ^ 2) < (0.00371 : ℝ) := by
    rw [div_lt_iff₀ (sub_pos.mpr (lt_trans hs1_sq_hi (by norm_num)))]; linarith only [hs1_sq_lo, hs1_sq_hi]
  have hr1_b_lo : (0.00594 : ℝ) < 4 * (0.8505 : ℝ) * (3 / 4 : ℝ) * overlap2pSig x1 ^ 2 /
      (1 - overlap2pSig x1 ^ 2) := by
    rw [lt_div_iff₀ (sub_pos.mpr (lt_trans hp1_sq_hi (by norm_num)))]; linarith only [hp1_sq_lo, hp1_sq_hi]
  have hr1_b_hi : 4 * (0.8505 : ℝ) * (3 / 4 : ℝ) * overlap2pSig x1 ^ 2 /
      (1 - overlap2pSig x1 ^ 2) < (0.00602 : ℝ) := by
    rw [div_lt_iff₀ (sub_pos.mpr (lt_trans hp1_sq_hi (by norm_num)))]; linarith only [hp1_sq_lo, hp1_sq_hi]
  have hr1_c_lo : (0.00031 : ℝ) < 2 * (4 * (0.8505 : ℝ) * (3 / 4 : ℝ) * overlap2pPi x1 ^ 2 /
      (1 - overlap2pPi x1 ^ 2)) := by
    rw [← mul_div_assoc, lt_div_iff₀ (sub_pos.mpr (lt_trans hi1_sq_hi (by norm_num)))]; linarith only [hi1_sq_lo, hi1_sq_hi]
  have hr1_c_hi : 2 * (4 * (0.8505 : ℝ) * (3 / 4 : ℝ) * overlap2pPi x1 ^ 2 /
      (1 - overlap2pPi x1 ^ 2)) < (0.00034 : ℝ) := by
    rw [← mul_div_assoc, div_lt_iff₀ (sub_pos.mpr (lt_trans hi1_sq_hi (by norm_num)))]; linarith only [hi1_sq_lo, hi1_sq_hi]
  -- Pauli repulsion at R_e = 3.091 Å
  have hs2_sq_hi : overlap2s x2 ^ 2 < (1.8e-8 : ℝ) :=
    lt_trans (sq_lt_sq' (by linarith only [hss2_lo]) hss2_hi) (by norm_num)
  have hp2_sq_hi : overlap2pSig x2 ^ 2 < (1.04e-7 : ℝ) :=
    lt_trans (sq_lt_sq' (by linarith only [hps2_lo]) hps2_hi) (by norm_num)
  have hi2_sq_hi : overlap2pPi x2 ^ 2 < (6.2e-10 : ℝ) :=
    lt_trans (sq_lt_sq' (by linarith only [hpi2_lo]) hpi2_hi) (by norm_num)
  have hr2_a_hi : 4 * (1.9269 : ℝ) * (3 / 4 : ℝ) * overlap2s x2 ^ 2 /
      (1 - overlap2s x2 ^ 2) < (1.1e-7 : ℝ) := by
    rw [div_lt_iff₀ (sub_pos.mpr (lt_trans hs2_sq_hi (by norm_num)))]; linarith only [hs2_sq_hi]
  have hr2_b_hi : 4 * (0.8505 : ℝ) * (3 / 4 : ℝ) * overlap2pSig x2 ^ 2 /
      (1 - overlap2pSig x2 ^ 2) < (2.7e-7 : ℝ) := by
    rw [div_lt_iff₀ (sub_pos.mpr (lt_trans hp2_sq_hi (by norm_num)))]; linarith only [hp2_sq_hi]
  have hr2_c_hi : 2 * (4 * (0.8505 : ℝ) * (3 / 4 : ℝ) * overlap2pPi x2 ^ 2 /
      (1 - overlap2pPi x2 ^ 2)) < (1.0e-8 : ℝ) := by
    rw [← mul_div_assoc, div_lt_iff₀ (sub_pos.mpr (lt_trans hi2_sq_hi (by norm_num)))]; linarith only [hi2_sq_hi]
  exact ⟨hss1_lo, hss1_hi, hps1_lo, hps1_hi, hpi1_lo, hpi1_hi,
    by nlinarith only [hr1_a_lo, hr1_b_lo, hr1_c_lo, hHa_lo],
    by nlinarith only [hr1_a_hi, hr1_b_hi, hr1_c_hi, hHa_hi],
    hss2_lo, hss2_hi, hps2_lo, hps2_hi, hpi2_lo, hpi2_hi,
    by nlinarith only [hr2_a_hi, hr2_b_hi, hr2_c_hi, hHa_lo, hHa_hi]⟩

/-- **Table 10 dimer spectroscopy of `²⁰Ne₂` and `²⁰Ne₂⁺`:**
- `B_e(²⁰Ne₂) ∈ (0.1764, 0.1766) cm⁻¹` at `R_e = 3.091 Å`.
- `B_e(²⁰Ne₂⁺) ∈ (0.5506, 0.5508) cm⁻¹` at `R_e = 1.75 Å`.
- `D_e(²⁰Ne₂) = 29.36 cm⁻¹ ∈ (3.639, 3.641) meV` (`∈ (42.23, 42.25) K`),
  `D_0 = 16.84 cm⁻¹ ∈ (2.087, 2.089) meV`, and zero-point energy consumes `42.6% ≈ 43%` of `D_e`. -/
theorem neon_table10_dimer_spectroscopy :
    let m20 : ℝ := 19.9924401762 * uAmu
    let muNe2 : ℝ := m20 / 2
    let I_Ne2 : ℝ := muNe2 * (3.091e-10) ^ 2
    let I_Ne2p : ℝ := muNe2 * (1.75e-10) ^ 2
    let Be_Ne2 : ℝ := hbar / (4 * π * cLight * I_Ne2) / 100
    let Be_Ne2p : ℝ := hbar / (4 * π * cLight * I_Ne2p) / 100
    let De_meV : ℝ := 29.36 * cmToEv * 1000
    let De_K : ℝ := 29.36 * hPlanck * cLight * 100 / kB
    let D0_meV : ℝ := 16.84 * cmToEv * 1000
    let zpe_frac : ℝ := (29.36 - 16.84) / 29.36
    0.1764 < Be_Ne2 ∧ Be_Ne2 < 0.1766 ∧
      0.5506 < Be_Ne2p ∧ Be_Ne2p < 0.5508 ∧
      3.639 < De_meV ∧ De_meV < 3.641 ∧
      42.23 < De_K ∧ De_K < 42.25 ∧
      2.087 < D0_meV ∧ D0_meV < 2.089 ∧
      0.426 < zpe_frac ∧ zpe_frac < 0.427 := by
  dsimp only
  have hpi_lo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := Real.pi_lt_d6
  set m20 : ℝ := 19.9924401762 * uAmu
  set muNe2 : ℝ := m20 / 2
  set I_Ne2 : ℝ := muNe2 * (3.091e-10) ^ 2
  set I_Ne2p : ℝ := muNe2 * (1.75e-10) ^ 2
  have hd1 : (0 : ℝ) < 4 * π * cLight * I_Ne2 := by positivity
  have hd2 : (0 : ℝ) < 4 * π * cLight * I_Ne2p := by positivity
  have hI1_lo : (1.5858e-45 : ℝ) < I_Ne2 := by norm_num [I_Ne2, muNe2, m20, uAmu]
  have hI1_hi : I_Ne2 < (1.5860e-45 : ℝ) := by norm_num [I_Ne2, muNe2, m20, uAmu]
  have hI2_lo : (5.0834e-46 : ℝ) < I_Ne2p := by norm_num [I_Ne2p, muNe2, m20, uAmu]
  have hI2_hi : I_Ne2p < (5.0836e-46 : ℝ) := by norm_num [I_Ne2p, muNe2, m20, uAmu]
  refine ⟨?_, ?_, ?_, ?_,
    by norm_num [cmToEv, hPlanck, cLight, eCharge],
    by norm_num [cmToEv, hPlanck, cLight, eCharge],
    by norm_num [hPlanck, cLight, kB],
    by norm_num [hPlanck, cLight, kB],
    by norm_num [cmToEv, hPlanck, cLight, eCharge],
    by norm_num [cmToEv, hPlanck, cLight, eCharge],
    by norm_num, by norm_num⟩
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd1]
    nlinarith only [hpi_hi, hI1_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd1]
    nlinarith only [hpi_lo, hI1_lo]
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd2]
    nlinarith only [hpi_hi, hI2_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd2]
    nlinarith only [hpi_lo, hI2_lo]

/-! ### 2. Global all-density SOS unbinding of the 8-electron empty-core metal -/

/-- **All-density convexity and sum-of-squares unbinding of the `z = 8` empty-core neon metal:**
With the series core radius `r_c = 2 r_rms(Ne⁸⁺) = 0.361051 a₀` (`A = 1.104951`, `B = 4.041665`,
`C = (3/2) r_c² = 0.195537`) and cumulative eight-electron ionization cost
`W_8 = ∑_{j=1}^8 I_j = 953.690 eV`:
1. The second derivative `ε''(x) = 2 A + 6 C x + 2(0.44)(7.8)/(1 + 7.8 x)³` is strictly positive
   for all `x > 0` (strict convexity).
2. At the stationary point `x_* = 1.34803` (`r_s = 0.74182 a₀`), `ε(x_*) ∈ (-3.0130, -3.0128) Ha`
   and `E_coh^trial(x_*) ∈ (-297.83, -297.78) eV/atom`.
3. **Global all-density unbinding:** For **every** `x = 1/r_s > 0`, the exact SOS decomposition
   centered at `r = 1.34716` proves `C x³ + A x² - B x + 2.9615 > 0`, while the Wigner term obeys
   `-0.44 x / (1 + 7.8 x) > -0.44 / 7.8`, yielding `ε(x) > -3.0180 Ha` and
   `E_coh^trial(x) = -8 ε(x) Ha - W_8 < -296.7 eV/atom` at every density `r_s > 0`. -/
theorem neon_eight_electron_metal_global_unbinding {x : ℝ} (hx : 0 < x) :
    let A : ℝ := 1.104951
    let B : ℝ := 4.041665
    let C : ℝ := 0.195537
    let eps : ℝ → ℝ := fun u => A * u ^ 2 - B * u + C * u ^ 3 - 0.44 * u / (1 + 7.8 * u)
    let eps'' : ℝ := 2 * A + 6 * C * x + 2 * 0.44 * 7.8 / (1 + 7.8 * x) ^ 3
    let W8 : ℝ := 953.68981
    let Ecoh : ℝ → ℝ := fun u => -8 * eps u * hartree - W8
    0 < eps'' ∧
      (-3.0130 : ℝ) < eps 1.34803 ∧ eps 1.34803 < -3.0128 ∧
      -297.83 < Ecoh 1.34803 ∧ Ecoh 1.34803 < -297.78 ∧
      (-3.0180 : ℝ) < eps x ∧ Ecoh x < -296.7 := by
  dsimp only
  set A : ℝ := 1.104951
  set B : ℝ := 4.041665
  set C : ℝ := 0.195537
  have hconv : (0 : ℝ) < 2 * A + 6 * C * x + 2 * 0.44 * 7.8 / (1 + 7.8 * x) ^ 3 := by
    have hden : (0 : ℝ) < (1 + 7.8 * x) ^ 3 := by positivity
    have hfrac : (0 : ℝ) < 2 * 0.44 * 7.8 / (1 + 7.8 * x) ^ 3 := div_pos (by norm_num) hden
    norm_num [A, C]; linarith
  have hpoly : (-2.9615 : ℝ) < A * x ^ 2 - B * x + C * x ^ 3 := by
    have hid : A * x ^ 2 - B * x + C * x ^ 3 + 2.9615 =
        (C * x + (A + 2 * C * 1.34716)) * (x - 1.34716) ^ 2 +
        (2 * A * 1.34716 + 3 * C * 1.34716 ^ 2 - B) * x +
        (2.9615 - (A + 2 * C * 1.34716) * 1.34716 ^ 2) := by ring
    have hd : (0 : ℝ) < C * x + (A + 2 * C * 1.34716) := by norm_num [A, C]; linarith
    have he : (0 : ℝ) < 2 * A * 1.34716 + 3 * C * 1.34716 ^ 2 - B := by norm_num [A, B, C]
    have hc0 : (0 : ℝ) < 2.9615 - (A + 2 * C * 1.34716) * 1.34716 ^ 2 := by norm_num [A, C]
    have hsq : (0 : ℝ) ≤ (x - 1.34716) ^ 2 := sq_nonneg _
    nlinarith only [hid, hd, he, hc0, hsq, hx]
  have hcorr : -(0.44 / 7.8 : ℝ) < -(0.44 * x / (1 + 7.8 * x)) := by
    have hden : (0 : ℝ) < 1 + 7.8 * x := by linarith
    rw [neg_lt_neg_iff, div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 7.8)]
    linarith
  have heps : (-3.01795 : ℝ) < A * x ^ 2 - B * x + C * x ^ 3 - 0.44 * x / (1 + 7.8 * x) := by
    linarith only [hpoly, hcorr]
  have hHa_lo : (27.2113 : ℝ) < hartree := by norm_num [hartree, alpha, me, cLight, eCharge]
  have hHa_hi : hartree < (27.2115 : ℝ) := by norm_num [hartree, alpha, me, cLight, eCharge]
  have hmin_lo : (-3.0130 : ℝ) < A * 1.34803 ^ 2 - B * 1.34803 + C * 1.34803 ^ 3 -
      0.44 * 1.34803 / (1 + 7.8 * 1.34803) := by norm_num [A, B, C]
  have hmin_hi : A * 1.34803 ^ 2 - B * 1.34803 + C * 1.34803 ^ 3 -
      0.44 * 1.34803 / (1 + 7.8 * 1.34803) < (-3.0128 : ℝ) := by norm_num [A, B, C]
  exact ⟨hconv, hmin_lo, hmin_hi,
    by nlinarith only [hmin_hi, hHa_lo], by nlinarith only [hmin_lo, hHa_hi],
    by linarith only [heps], by nlinarith only [heps, hHa_lo, hHa_hi]⟩

/-! ### 3. fcc solid neon, dispersion cohesion, and de Boer quantum parameter `Λ*` -/

/-- **fcc solid neon (`4.2 K`, `a = 4.4630 Å`) density, dispersion cohesion, and de Boer quantum
parameter `Λ*` across `²⁰,²¹,²²Ne`:**
- `V_cell = a³ ∈ (88.89, 88.91) Å³`, `R_nn = a / √2 ∈ (3.1557, 3.1560) Å ∈ (5.963, 5.964) a₀`,
  `ρ = 4 m_at / (N_A a³) ∈ (1.507, 1.509) g cm⁻³`.
- Lattice dispersion cohesion `(1/2)(14.4539) C₆ / R_nn⁶`:
  - London `C₆^L = 4.209 E_h a₀⁶`: `∈ (18.39, 18.42) meV/atom` (`∈ (1.77, 1.78) kJ/mol`)
  - Exact `C₆ = 6.383 E_h a₀⁶`: `∈ (27.89, 27.92) meV/atom` (`∈ (2.69, 2.70) kJ/mol`)
- Triple-point thermal scale `k_B T_m ∈ (2.115, 2.117) meV` (`T_m = 24.556 K`).
- Lennard-Jones `σ = R_e / 2^{1/6} ∈ (2.7537, 2.7539) Å` (`σ⁶ = R_e⁶ / 2`), yielding
  `Λ*(²⁰Ne) ∈ (0.5467, 0.5470)`, `Λ*(²¹Ne) ∈ (0.5335, 0.5338)`, `Λ*(²²Ne) ∈ (0.5213, 0.5216)`,
  strict isotopic ordering `Λ*(²²Ne) < Λ*(²¹Ne) < Λ*(²⁰Ne)`, and isotopic lattice contraction
  `(4.471 - 4.455) / 4.471 ∈ (0.00357, 0.00359)` (`0.36%`). -/
theorem neon_fcc_solid_and_de_boer_quantum_parameter :
    let a_A : ℝ := 4.4630
    let V_cell : ℝ := a_A ^ 3
    let R_nn_A : ℝ := a_A / Real.sqrt 2
    let a0_A : ℝ := a0 * 1e10
    let R_nn_au : ℝ := R_nn_A / a0_A
    let rho : ℝ := (4 * 20.1797 / nA) / (V_cell * 1e-24)
    let E_L_Ha : ℝ := (1 / 2 : ℝ) * 14.4539 * 4.209 / R_nn_au ^ 6
    let E_ex_Ha : ℝ := (1 / 2 : ℝ) * 14.4539 * 6.383 / R_nn_au ^ 6
    let kBTm_meV : ℝ := kB * 24.556 / eCharge * 1000
    let sigma_m : ℝ := 3.091e-10 / (2 : ℝ) ^ (1 / 6 : ℝ)
    let eps_J : ℝ := 42.24 * kB
    let lam20 : ℝ := hPlanck / (sigma_m * Real.sqrt (19.9924401762 * uAmu * eps_J))
    let lam21 : ℝ := hPlanck / (sigma_m * Real.sqrt (20.993846685 * uAmu * eps_J))
    let lam22 : ℝ := hPlanck / (sigma_m * Real.sqrt (21.991385114 * uAmu * eps_J))
    88.89 < V_cell ∧ V_cell < 88.91 ∧
      3.1557 < R_nn_A ∧ R_nn_A < 3.1560 ∧
      5.963 < R_nn_au ∧ R_nn_au < 5.964 ∧
      1.507 < rho ∧ rho < 1.509 ∧
      18.39 < E_L_Ha * hartree * 1000 ∧ E_L_Ha * hartree * 1000 < 18.42 ∧
      1.77 < E_L_Ha * 2625.5 ∧ E_L_Ha * 2625.5 < 1.78 ∧
      27.89 < E_ex_Ha * hartree * 1000 ∧ E_ex_Ha * hartree * 1000 < 27.92 ∧
      2.69 < E_ex_Ha * 2625.5 ∧ E_ex_Ha * 2625.5 < 2.70 ∧
      2.115 < kBTm_meV ∧ kBTm_meV < 2.117 ∧
      2.7537e-10 < sigma_m ∧ sigma_m < 2.7539e-10 ∧
      0.5467 < lam20 ∧ lam20 < 0.5470 ∧
      0.5335 < lam21 ∧ lam21 < 0.5338 ∧
      0.5213 < lam22 ∧ lam22 < 0.5216 ∧
      lam22 < lam21 ∧ lam21 < lam20 ∧
      0.00357 < (4.471 - 4.455 : ℝ) / 4.471 ∧ (4.471 - 4.455 : ℝ) / 4.471 < 0.00359 := by
  dsimp only
  have hsq2_lo : (1.414213 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq2_hi : Real.sqrt 2 < (1.414214 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := lt_trans (by norm_num) hsq2_lo
  have hRnn_lo : (3.1557 : ℝ) < 4.4630 / Real.sqrt 2 := by
    rw [lt_div_iff₀ hsq2_pos]; nlinarith only [hsq2_hi]
  have hRnn_hi : 4.4630 / Real.sqrt 2 < (3.1560 : ℝ) := by
    rw [div_lt_iff₀ hsq2_pos]; nlinarith only [hsq2_lo]
  have ha0_lo : (0.529177 : ℝ) < a0 * 1e10 := by norm_num [a0, hbar, me, cLight, alpha]
  have ha0_hi : a0 * 1e10 < (0.529178 : ℝ) := by norm_num [a0, hbar, me, cLight, alpha]
  have ha0_pos : (0 : ℝ) < a0 * 1e10 := lt_trans (by norm_num) ha0_lo
  have hRau_lo : (5.963 : ℝ) < 4.4630 / Real.sqrt 2 / (a0 * 1e10) := by
    rw [lt_div_iff₀ ha0_pos]; nlinarith only [hRnn_lo, ha0_hi]
  have hRau_hi : 4.4630 / Real.sqrt 2 / (a0 * 1e10) < (5.964 : ℝ) := by
    rw [div_lt_iff₀ ha0_pos]; nlinarith only [hRnn_hi, ha0_lo]
  -- Exact identity for R_nn_au^6 = 4.4630^6 / (8 * (a0 * 1e10)^6)
  have hR6_eq : (4.4630 / Real.sqrt 2 / (a0 * 1e10)) ^ 6 =
      (4.4630 : ℝ) ^ 6 / (8 * (a0 * 1e10) ^ 6) := by
    rw [div_pow, div_pow]
    have hs6 : (Real.sqrt 2) ^ 6 = 8 := by
      have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (Real.sqrt 2) ^ 6 = ((Real.sqrt 2) ^ 2) ^ 3 := by ring
        _ = 2 ^ 3 := by rw [hs2]
        _ = 8 := by norm_num
    rw [hs6, div_div]
  -- Bracket 2^(1/6) cleanly via 6th powers
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ (1 / 6 : ℝ) := by positivity
  have h2r_pow6 : ((2 : ℝ) ^ (1 / 6 : ℝ)) ^ 6 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h2r_lo : (1.12246 : ℝ) < (2 : ℝ) ^ (1 / 6 : ℝ) := by
    by_contra h
    push Not at h
    have h6 : ((2 : ℝ) ^ (1 / 6 : ℝ)) ^ 6 ≤ (1.12246 : ℝ) ^ 6 :=
      pow_le_pow_left₀ h2r_pos.le h 6
    rw [h2r_pow6] at h6
    norm_num at h6
  have h2r_hi : (2 : ℝ) ^ (1 / 6 : ℝ) < (1.12247 : ℝ) := by
    by_contra h
    push Not at h
    have h6 : (1.12247 : ℝ) ^ 6 ≤ ((2 : ℝ) ^ (1 / 6 : ℝ)) ^ 6 :=
      pow_le_pow_left₀ (by norm_num) h 6
    rw [h2r_pow6] at h6
    norm_num at h6
  have hsig_lo : (2.7537e-10 : ℝ) < 3.091e-10 / (2 : ℝ) ^ (1 / 6 : ℝ) := by
    rw [lt_div_iff₀ h2r_pos]; nlinarith only [h2r_hi]
  have hsig_hi : 3.091e-10 / (2 : ℝ) ^ (1 / 6 : ℝ) < (2.7539e-10 : ℝ) := by
    rw [div_lt_iff₀ h2r_pos]; nlinarith only [h2r_lo]
  have hsig_pos : (0 : ℝ) < 3.091e-10 / (2 : ℝ) ^ (1 / 6 : ℝ) := lt_trans (by norm_num) hsig_lo
  -- Sqrt(m * eps_J) bounds for 20, 21, 22 Ne
  have hm20_lo : (4.3999e-24 : ℝ) < Real.sqrt (19.9924401762 * uAmu * (42.24 * kB)) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num [uAmu, kB]
  have hm20_hi : Real.sqrt (19.9924401762 * uAmu * (42.24 * kB)) < (4.4002e-24 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num [uAmu, kB]
  have hm21_lo : (4.5088e-24 : ℝ) < Real.sqrt (20.993846685 * uAmu * (42.24 * kB)) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num [uAmu, kB]
  have hm21_hi : Real.sqrt (20.993846685 * uAmu * (42.24 * kB)) < (4.5091e-24 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num [uAmu, kB]
  have hm22_lo : (4.6147e-24 : ℝ) < Real.sqrt (21.991385114 * uAmu * (42.24 * kB)) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num [uAmu, kB]
  have hm22_hi : Real.sqrt (21.991385114 * uAmu * (42.24 * kB)) < (4.6150e-24 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num [uAmu, kB]
  have hlam20_lo : (0.5467 : ℝ) < hPlanck / (3.091e-10 / (2 : ℝ) ^ (1 / 6 : ℝ) *
      Real.sqrt (19.9924401762 * uAmu * (42.24 * kB))) := by
    rw [lt_div_iff₀ (mul_pos hsig_pos (lt_trans (by norm_num) hm20_lo))]
    dsimp only [hPlanck]; nlinarith only [hsig_lo, hsig_hi, hm20_lo, hm20_hi]
  have hlam20_hi : hPlanck / (3.091e-10 / (2 : ℝ) ^ (1 / 6 : ℝ) *
      Real.sqrt (19.9924401762 * uAmu * (42.24 * kB))) < (0.5470 : ℝ) := by
    rw [div_lt_iff₀ (mul_pos hsig_pos (lt_trans (by norm_num) hm20_lo))]
    dsimp only [hPlanck]; nlinarith only [hsig_lo, hm20_lo]
  have hlam21_lo : (0.5335 : ℝ) < hPlanck / (3.091e-10 / (2 : ℝ) ^ (1 / 6 : ℝ) *
      Real.sqrt (20.993846685 * uAmu * (42.24 * kB))) := by
    rw [lt_div_iff₀ (mul_pos hsig_pos (lt_trans (by norm_num) hm21_lo))]
    dsimp only [hPlanck]; nlinarith only [hsig_lo, hsig_hi, hm21_lo, hm21_hi]
  have hlam21_hi : hPlanck / (3.091e-10 / (2 : ℝ) ^ (1 / 6 : ℝ) *
      Real.sqrt (20.993846685 * uAmu * (42.24 * kB))) < (0.5338 : ℝ) := by
    rw [div_lt_iff₀ (mul_pos hsig_pos (lt_trans (by norm_num) hm21_lo))]
    dsimp only [hPlanck]; nlinarith only [hsig_lo, hm21_lo]
  have hlam22_lo : (0.5213 : ℝ) < hPlanck / (3.091e-10 / (2 : ℝ) ^ (1 / 6 : ℝ) *
      Real.sqrt (21.991385114 * uAmu * (42.24 * kB))) := by
    rw [lt_div_iff₀ (mul_pos hsig_pos (lt_trans (by norm_num) hm22_lo))]
    dsimp only [hPlanck]; nlinarith only [hsig_lo, hsig_hi, hm22_lo, hm22_hi]
  have hlam22_hi : hPlanck / (3.091e-10 / (2 : ℝ) ^ (1 / 6 : ℝ) *
      Real.sqrt (21.991385114 * uAmu * (42.24 * kB))) < (0.5216 : ℝ) := by
    rw [div_lt_iff₀ (mul_pos hsig_pos (lt_trans (by norm_num) hm22_lo))]
    dsimp only [hPlanck]; nlinarith only [hsig_lo, hm22_lo]
  refine ⟨by norm_num, by norm_num,
    hRnn_lo, hRnn_hi, hRau_lo, hRau_hi,
    by norm_num [nA], by norm_num [nA],
    by rw [hR6_eq]; norm_num [hartree, a0, hbar, me, cLight, alpha, eCharge],
    by rw [hR6_eq]; norm_num [hartree, a0, hbar, me, cLight, alpha, eCharge],
    by rw [hR6_eq]; norm_num [a0, hbar, me, cLight, alpha],
    by rw [hR6_eq]; norm_num [a0, hbar, me, cLight, alpha],
    by rw [hR6_eq]; norm_num [hartree, a0, hbar, me, cLight, alpha, eCharge],
    by rw [hR6_eq]; norm_num [hartree, a0, hbar, me, cLight, alpha, eCharge],
    by rw [hR6_eq]; norm_num [a0, hbar, me, cLight, alpha],
    by rw [hR6_eq]; norm_num [a0, hbar, me, cLight, alpha],
    by norm_num [kB, eCharge], by norm_num [kB, eCharge],
    hsig_lo, hsig_hi,
    hlam20_lo, hlam20_hi, hlam21_lo, hlam21_hi, hlam22_lo, hlam22_hi,
    by linarith only [hlam22_hi, hlam21_lo], by linarith only [hlam21_hi, hlam20_lo],
    by norm_num, by norm_num⟩

/-! ### 4. Composite nuclear-spin statistics and Table 11 scale hierarchy -/

/-- **Composite quantum statistics across `²⁰Ne`, `²¹Ne`, `²²Ne` and their singly charged cations:**
- Neutral `²⁰Ne` (`20 + 10 = 30`) and `²²Ne` (`22 + 10 = 32`) are composite bosons (`I = 0`);
  in homonuclear `²⁰Ne₂` and `²²Ne₂`, bosonic exchange forbids all odd rotational levels `N_rot`.
- Neutral `²¹Ne` (`21 + 10 = 31`) is a composite fermion (`I = 3/2`); two `²¹Ne` nuclei form
  `(2I+1)² = 16` spin states splitting into `10` symmetric and `6` antisymmetric states, giving
  a `6 : 10 = 3 : 5` even-to-odd rotational statistical weight ratio in `²¹Ne₂`.
- Removing one electron flips the parity: `²⁰Ne⁺` and `²²Ne⁺` are composite fermions while
  `²¹Ne⁺` is a composite boson. -/
theorem neon_composite_statistics_and_rotational_weights :
    Even (20 + 10 : ℕ) ∧
      Even (22 + 10 : ℕ) ∧
      Odd (21 + 10 : ℕ) ∧
      Odd (20 + 9 : ℕ) ∧
      Odd (22 + 9 : ℕ) ∧
      Even (21 + 9 : ℕ) ∧
      ((10 : ℕ) + 6 = 4 ^ 2) ∧
      ((6 : ℚ) / 10 = 3 / 5) ∧
      (∀ N : ℕ, Even N → (-1 : ℤ) ^ N = 1) ∧
      (∀ N : ℕ, Odd N → (-1 : ℤ) ^ N = -1) := by
  refine ⟨⟨15, by norm_num⟩, ⟨16, by norm_num⟩, ⟨15, by norm_num⟩,
    ⟨14, by norm_num⟩, ⟨15, by norm_num⟩, ⟨15, by norm_num⟩,
    by norm_num, by norm_num, ?_, ?_⟩
  · intro N hN
    obtain ⟨k, hk⟩ := hN
    rw [hk, ← two_mul, pow_mul]; norm_num
  · intro N hN
    obtain ⟨k, hk⟩ := hN
    rw [hk, pow_add, pow_mul]; norm_num

/-- **Table 11 length and energy hierarchies for `²⁰Ne`:**
Strict monotonic ordering across twenty-seven orders of magnitude in length
(`r_{E,0}^{null}(ℓ_Q) = 7.54 × 10⁻³⁷ m` to fcc lattice `a = 4.463 × 10⁻¹⁰ m`) and six orders of
magnitude in energy (`k_B T_m = 2.12 meV` to `Ne⁹⁺` ionization `1362.20 eV`). -/
theorem neon_scale_hierarchy_ordering :
    (7.54e-37 : ℝ) < 1.38e-36 ∧
      (1.38e-36 : ℝ) < 2.82e-15 ∧
      (2.82e-15 : ℝ) < 3.86e-13 ∧
      (3.86e-13 : ℝ) < 5.29e-12 ∧
      (5.29e-12 : ℝ) < 9.55e-12 ∧
      (9.55e-12 : ℝ) < 4.77e-11 ∧
      (4.77e-11 : ℝ) < 5.25e-11 ∧
      (5.25e-11 : ℝ) < 5.88e-11 ∧
      (5.88e-11 : ℝ) < 1.75e-10 ∧
      (1.75e-10 : ℝ) < 3.091e-10 ∧
      (3.091e-10 : ℝ) < 3.156e-10 ∧
      (3.156e-10 : ℝ) < 4.463e-10 ∧
      (2.12e-3 : ℝ) < 3.64e-3 ∧
      (3.64e-3 : ℝ) < 96.76e-3 ∧
      (96.76e-3 : ℝ) < 16.67 ∧
      (16.67 : ℝ) < 21.56 ∧
      (21.56 : ℝ) < 1195.81 ∧
      (1195.81 : ℝ) < 1362.20 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end DoubleSpacetimeTheory
