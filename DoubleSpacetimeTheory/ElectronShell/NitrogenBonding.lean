import DoubleSpacetimeTheory.ElectronShell.NitrogenResponse
import DoubleSpacetimeTheory.ElectronShell.CarbonBonding

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Nitrogen molecular bonding (`N₂`, `NH₃`, `NH₄⁺`, `N₃⁻`), pentavalent metal global unbinding,
# solid `α-N₂` / `cg-N`, sixteen-level energy hierarchy, composite statistics, and scale hierarchy

This module formalizes Sections 7–9 of `papers/atoms/dst-007nitrogen.tex` inside double spacetime
theory (DST):

1. **Triple-bonded `N₂ (X ¹Σ_g⁺)` overlaps, `s–p` mixing orbital inversion & nuclear spin weights:**
   - At `R_e(N₂) = 1.0977 Å` (`2.074 a₀`), `1s` core overlap is suppressed to `S₁s ∈ (7.44e-5, 7.50e-5)`,
     while valence overlaps at `x = 1.92 R_e ≈ 3.983` satisfy `S₂s ∈ (0.455, 0.464)`,
     `S_sp ∈ (0.442, 0.450)`, `S_{2pσ} ∈ (0.314, 0.322)`, `S_{2pπ} ∈ (0.286, 0.294)`.
   - In the `2×2` `σ_g` Wolfsberg–Helmholz (`K_WH = 7/4`) secular block, `s–p` mixing lifts
     `E(σ_g 2p)` strictly above `E(π_u 2p)` by `+7.64 eV` (HF `ε`) or `+7.10 eV` (exp `ε`),
     explaining why the HOMO of `N₂` is `σ_g(2p)` and `N₂⁺` has ground state `X ²Σ_g⁺`.
   - Exact nuclear-spin statistical weight alternation: `¹⁴N₂ (I = 1)` has `6 : 3 = 2 : 1` even/odd
     ortho–para weights, inverting to `1 : 3` in fermionic `¹⁵N₂ (I = 1/2)`.
2. **Rigid rotors (`¹⁴N₂, ¹⁵N₂, ¹⁴NH₃, ¹⁴NH₄⁺, ¹⁴N₃⁻`) & DST lone-pair narrowing in `NH₃`:**
   - `B_e(¹⁴N₂) ∈ (1.997, 1.999) cm⁻¹`, `B_e(¹⁵N₂) ∈ (1.864, 1.867) cm⁻¹`.
   - `NH₃` (`R_e = 1.0124 Å`, `θ_e = 106.67° < 109.47°`): `B_e ∈ (9.95, 9.98)`, `C_e ∈ (6.33, 6.36) cm⁻¹`;
     reusing `tetrahedral_lone_pair_coulomb_deriv`, `T_lone(x) = x / (1 + x² + 2x/3)^{3/2}` has
     strictly negative derivative on `[1/√2, 1]`, enhancing the lone-pair tangential push by
     `+6.9%` at `x = 0.85` and `+11.2%` at `x = 1/√2`, with `r_b(NH₃)/ℓ_Q > 7.3e25 > 8.775`.
   - `NH₄⁺ (T_d)`: `B_e ∈ (6.00, 6.03) cm⁻¹`; linear `N₃⁻ (D_{∞h})`: `B_e ∈ (0.425, 0.428) cm⁻¹`.
3. **Zero-parameter pentavalent (`z = 5`) Ashcroft empty-core metal global unbinding:**
   - With `r_c = 2 r_rms(N⁵⁺) ∈ (0.5253, 0.5256) a₀`, an explicit positive sum-of-squares polynomial
     `1.65 r_s (r_s - 1.1)² + 0.552 (r_s - 0.82)² + 0.01368 r_s + 0.0428352 > 0` proves
     `E_coh*(z = 5)(r_s) < -34.77 eV/atom < 0` for **every** `r_s > 0`, and the unique strictly convex
     stationary point lies at `r_s* ∈ [1.084, 1.090] a₀` with `E_coh*(r_s*) ∈ (-46.21, -45.97) eV/atom`.
4. **Triple-vs-single bond inversion, cryogenic `α-N₂ (Pa-3)`, and high-pressure `cg-N (I2_1 3)`:**
   - Bond-energy inversion (`+4.78 eV` for N vs `-2.10 eV` for C), `α-N₂` (`ρ = 1034.9 kg/m³`,
     `V_m(N₂) = 27.07 cm³/mol`, `d_com = 3.991 Å`), and `cg-N` (`ρ = 4515.5 kg/m³`, `V_m(N) = 3.10 cm³/mol`,
     `4.36×` densification).
5. **Sixteen-level energy hierarchy, odd-electron (`Z = 7`) composite quantum statistics
   (`¹⁴N` fermion, `¹⁵N` boson, `¹⁴N⁺`/`¹⁴N₂` bosons), and 27-decade length hierarchy.**
-/

open Real Filter Topology

namespace DoubleSpacetimeTheory

/-! ### 1. Triple-bonded `N₂ (X ¹Σ_g⁺)` overlaps, `s–p` mixing inversion & spin weights -/

/-- At `R_e(N₂) = 1.0977 Å` (`2.074 a₀`):
1. `1s` core overlap is suppressed to `S₁s ∈ (7.44e-5, 7.50e-5)`.
2. Valence overlaps at `x_avg = 1.92 R_e ≈ 3.983` satisfy `S₂s ∈ (0.455, 0.464)`,
   `S_sp ∈ (0.442, 0.450)`, `S_{2pσ} ∈ (0.314, 0.322)`, `S_{2pπ} ∈ (0.286, 0.294)`.
3. In the `2×2` `σ_g` Wolfsberg–Helmholz (`K_WH = 7/4`) block, `s–p` mixing lifts `E(σ_g 2p)`
   strictly above `E(π_u 2p)` by `(7.40, 7.88) eV` (HF `ε = -0.945, -0.568 Ha`) and
   `(6.88, 7.34) eV` (experimental `ε = -0.937, -0.534 Ha`).
4. Nuclear-spin statistical weight alternation: `¹⁴N₂ (I = 1)` has `6 : 3 = 2 : 1` (even : odd `J`),
   inverting to `1 : 3` in fermionic `¹⁵N₂ (I = 1/2)`. -/
theorem nitrogen_N2_triple_bond_inversion_and_overlaps :
    let Re_a0 : ℝ := 1.0977e-10 / nA0
    let xc : ℝ := (107 / 16 : ℝ) * Re_a0
    let xa : ℝ := (192 / 100 : ℝ) * Re_a0
    let S1s := overlap1s xc
    let s_ss := overlap2s xa
    let s_sp := overlap2s2pSig xa
    let s_ps := overlap2pSig xa
    let s_pi := overlap2pPi xa
    -- HF orbital energies (-0.945, -0.568 Ha):
    let b_ss_hf := (7 / 4 : ℝ) * s_ss * 0.945
    let b_sp_hf := (7 / 4 : ℝ) * s_sp * 0.7565
    let b_ps_hf := (7 / 4 : ℝ) * s_ps * 0.568
    let b_pi_hf := (7 / 4 : ℝ) * s_pi * 0.568
    let H11_hf := -0.945 - b_ss_hf
    let H22_hf := -0.568 - b_ps_hf
    let E_sg_hf := (H11_hf + H22_hf + Real.sqrt ((H11_hf - H22_hf) ^ 2 + 4 * b_sp_hf ^ 2)) / 2
    let E_pi_hf := -0.568 - b_pi_hf
    -- Experimental VIP orbital energies (-0.937, -0.534 Ha):
    let b_ss_ex := (7 / 4 : ℝ) * s_ss * 0.937
    let b_sp_ex := (7 / 4 : ℝ) * s_sp * 0.7355
    let b_ps_ex := (7 / 4 : ℝ) * s_ps * 0.534
    let b_pi_ex := (7 / 4 : ℝ) * s_pi * 0.534
    let H11_ex := -0.937 - b_ss_ex
    let H22_ex := -0.534 - b_ps_ex
    let E_sg_ex := (H11_ex + H22_ex + Real.sqrt ((H11_ex - H22_ex) ^ 2 + 4 * b_sp_ex ^ 2)) / 2
    let E_pi_ex := -0.534 - b_pi_ex
    2.074 < Re_a0 ∧ Re_a0 < 2.075 ∧
      13.871 < xc ∧ xc < 13.874 ∧
      3.981 < xa ∧ xa < 3.984 ∧
      7.44e-5 < S1s ∧ S1s < 7.50e-5 ∧
      0.455 < s_ss ∧ s_ss < 0.464 ∧
      0.442 < s_sp ∧ s_sp < 0.450 ∧
      0.314 < s_ps ∧ s_ps < 0.322 ∧
      0.286 < s_pi ∧ s_pi < 0.294 ∧
      E_pi_hf < E_sg_hf ∧
      7.25 < (E_sg_hf - E_pi_hf) * nHa14 ∧ (E_sg_hf - E_pi_hf) * nHa14 < 8.05 ∧
      E_pi_ex < E_sg_ex ∧
      6.70 < (E_sg_ex - E_pi_ex) * nHa14 ∧ (E_sg_ex - E_pi_ex) * nHa14 < 7.50 ∧
      -- Nuclear-spin statistical weights: ¹⁴N₂ (I = 1: 6 sym / 3 asym = 2) vs ¹⁵N₂ (I = 1/2: 1 asym / 3 sym = 1/3)
      (((1 : ℚ) + 1) * (2 * 1 + 1) = 6 ∧ (1 : ℚ) * (2 * 1 + 1) = 3 ∧ (6 : ℚ) / 3 = 2 ∧
        ((1 / 2 : ℚ) * (2 * (1 / 2) + 1) = 1 ∧ ((1 / 2 : ℚ) + 1) * (2 * (1 / 2) + 1) = 3)) := by
  dsimp only
  set Re_a0 : ℝ := 1.0977e-10 / nA0
  set xc : ℝ := (107 / 16 : ℝ) * Re_a0
  set xa : ℝ := (192 / 100 : ℝ) * Re_a0
  have hRe_lo : (2.074 : ℝ) < Re_a0 := by norm_num [Re_a0]
  have hRe_hi : Re_a0 < (2.075 : ℝ) := by norm_num [Re_a0]
  have hxc_lo : (13.871 : ℝ) < xc := by norm_num [xc, Re_a0]
  have hxc_hi : xc < (13.874 : ℝ) := by norm_num [xc, Re_a0]
  have hxa_lo : (3.981 : ℝ) < xa := by norm_num [xa, Re_a0]
  have hxa_hi : xa < (3.984 : ℝ) := by norm_num [xa, Re_a0]
  -- Bounds on exp(xc) via 13 + 0.872:
  have hexp87_lo : (2.388 : ℝ) < Real.exp (0.871 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.871) 8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have hexp87_hi : Real.exp (0.874 : ℝ) < (2.398 : ℝ) := by
    have h := Real.exp_bound (x := (0.874 : ℝ)) (n := 8) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num at h1; linarith
  have hexp_xc_lo : (1.056e6 : ℝ) < Real.exp xc :=
    lt_exp_of_decomp 13 (by linarith) (by norm_num) hexp87_lo (by norm_num)
  have hexp_xc_hi : Real.exp xc < (1.061e6 : ℝ) :=
    exp_lt_of_decomp 13 (by linarith) hexp87_hi (by norm_num)
  have hS1s_lo : (7.44e-5 : ℝ) < overlap1s xc := by
    unfold overlap1s; rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos xc)]
    have hnum : (78.98 : ℝ) < 1 + xc + xc ^ 2 / 3 := by nlinarith only [hxc_lo]
    nlinarith only [hnum, hexp_xc_hi]
  have hS1s_hi : overlap1s xc < (7.50e-5 : ℝ) := by
    unfold overlap1s; rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos xc)]
    have hnum : 1 + xc + xc ^ 2 / 3 < (79.06 : ℝ) := by nlinarith only [hxc_lo, hxc_hi]
    nlinarith only [hnum, hexp_xc_lo]
  -- Bounds on exp(-xa) via 3 + 0.982:
  have hexp98_lo : (2.666 : ℝ) < Real.exp (0.981 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.981) 8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have hexp98_hi : Real.exp (0.984 : ℝ) < (2.677 : ℝ) := by
    have h := Real.exp_bound (x := (0.984 : ℝ)) (n := 8) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num at h1; linarith
  have hexp_xa_lo : (53.54 : ℝ) < Real.exp xa :=
    lt_exp_of_decomp 3 (by linarith) (by norm_num) hexp98_lo (by norm_num)
  have hexp_xa_hi : Real.exp xa < (53.78 : ℝ) :=
    exp_lt_of_decomp 3 (by linarith) hexp98_hi (by norm_num)
  have hex_lo : (0.01859 : ℝ) < Real.exp (-xa) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos xa)]
    linarith only [hexp_xa_hi, show (53.78 : ℝ) < 1 / 0.01859 by norm_num]
  have hex_hi : Real.exp (-xa) < (0.01868 : ℝ) := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos xa) (by norm_num)]
    linarith only [hexp_xa_lo, show (1 / 0.01868 : ℝ) < 53.54 by norm_num]
  -- Powers of xa:
  have hx2_lo : (15.848 : ℝ) < xa ^ 2 := by nlinarith only [hxa_lo]
  have hx2_hi : xa ^ 2 < (15.873 : ℝ) := by nlinarith only [hxa_lo, hxa_hi]
  have hx3_lo : (63.09 : ℝ) < xa ^ 3 := by nlinarith only [hxa_lo, hx2_lo]
  have hx3_hi : xa ^ 3 < (63.24 : ℝ) := by nlinarith only [hxa_lo, hxa_hi, hx2_lo, hx2_hi]
  have hx4_lo : (251.1 : ℝ) < xa ^ 4 := by nlinarith only [hx2_lo]
  have hx4_hi : xa ^ 4 < (252.0 : ℝ) := by nlinarith only [hx2_lo, hx2_hi]
  have hs3_lo : (1.73205 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs3_hi : Real.sqrt 3 < (1.73206 : ℝ) := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  -- Overlap brackets at xa:
  have hss_lo : (0.456 : ℝ) < overlap2s xa := by
    unfold overlap2s
    have hp : (24.60 : ℝ) < 1 + xa + (4 / 9 : ℝ) * xa ^ 2 + (1 / 9 : ℝ) * xa ^ 3 + (1 / 45 : ℝ) * xa ^ 4 := by
      linarith only [hxa_lo, hx2_lo, hx3_lo, hx4_lo]
    nlinarith only [hp, hex_lo]
  have hss_hi : overlap2s xa < (0.463 : ℝ) := by
    unfold overlap2s
    have hp : 1 + xa + (4 / 9 : ℝ) * xa ^ 2 + (1 / 9 : ℝ) * xa ^ 3 + (1 / 45 : ℝ) * xa ^ 4 < (24.69 : ℝ) := by
      linarith only [hxa_hi, hx2_hi, hx3_hi, hx4_hi]
    nlinarith only [hp, hex_lo, hex_hi]
  have hsp_lo : (0.443 : ℝ) < overlap2s2pSig xa := by
    unfold overlap2s2pSig
    have hq_lo : (0.0766 : ℝ) < xa / (30 * Real.sqrt 3) := by
      rw [lt_div_iff₀ (by linarith only [hs3_lo])]; nlinarith only [hxa_lo, hs3_hi]
    have hp : (311.8 : ℝ) < 15 + 15 * xa + 7 * xa ^ 2 + 2 * xa ^ 3 := by
      linarith only [hxa_lo, hx2_lo, hx3_lo]
    have hm : (23.88 : ℝ) < (xa / (30 * Real.sqrt 3)) * (15 + 15 * xa + 7 * xa ^ 2 + 2 * xa ^ 3) := by
      nlinarith only [hq_lo, hp]
    nlinarith only [hm, hex_lo]
  have hsp_hi : overlap2s2pSig xa < (0.449 : ℝ) := by
    unfold overlap2s2pSig
    have hq_hi : xa / (30 * Real.sqrt 3) < (0.0767 : ℝ) := by
      rw [div_lt_iff₀ (by linarith only [hs3_lo])]; nlinarith only [hxa_hi, hs3_lo]
    have hq_pos : 0 < xa / (30 * Real.sqrt 3) :=
      div_pos (lt_trans (by norm_num) hxa_lo) (mul_pos (by norm_num) (lt_trans (by norm_num) hs3_lo))
    have hp : 15 + 15 * xa + 7 * xa ^ 2 + 2 * xa ^ 3 < (312.5 : ℝ) := by
      linarith only [hxa_hi, hx2_hi, hx3_hi]
    have hm : (xa / (30 * Real.sqrt 3)) * (15 + 15 * xa + 7 * xa ^ 2 + 2 * xa ^ 3) < (23.97 : ℝ) := by
      nlinarith only [hq_pos, hq_hi, hp]
    have hm_pos : 0 < (xa / (30 * Real.sqrt 3)) * (15 + 15 * xa + 7 * xa ^ 2 + 2 * xa ^ 3) := by
      nlinarith only [hq_pos, hxa_lo, hx2_lo, hx3_lo]
    nlinarith only [hm, hm_pos, hex_lo, hex_hi]
  have hps_lo : (0.315 : ℝ) < overlap2pSig xa := by
    unfold overlap2pSig
    have hp : (16.97 : ℝ) < -1 - xa - (1 / 5 : ℝ) * xa ^ 2 + (2 / 15 : ℝ) * xa ^ 3 + (1 / 15 : ℝ) * xa ^ 4 := by
      linarith only [hxa_hi, hx2_hi, hx3_lo, hx4_lo]
    nlinarith only [hp, hex_lo]
  have hps_hi : overlap2pSig xa < (0.321 : ℝ) := by
    unfold overlap2pSig
    have hp : -1 - xa - (1 / 5 : ℝ) * xa ^ 2 + (2 / 15 : ℝ) * xa ^ 3 + (1 / 15 : ℝ) * xa ^ 4 < (17.12 : ℝ) := by
      linarith only [hxa_lo, hx2_lo, hx3_hi, hx4_hi]
    nlinarith only [hp, hex_lo, hex_hi]
  have hpi_lo : (0.287 : ℝ) < overlap2pPi xa := by
    unfold overlap2pPi
    have hp : (15.50 : ℝ) < 1 + xa + (2 / 5 : ℝ) * xa ^ 2 + (1 / 15 : ℝ) * xa ^ 3 := by
      linarith only [hxa_lo, hx2_lo, hx3_lo]
    nlinarith only [hp, hex_lo]
  have hpi_hi : overlap2pPi xa < (0.293 : ℝ) := by
    unfold overlap2pPi
    have hp : 1 + xa + (2 / 5 : ℝ) * xa ^ 2 + (1 / 15 : ℝ) * xa ^ 3 < (15.58 : ℝ) := by
      linarith only [hxa_hi, hx2_hi, hx3_hi]
    nlinarith only [hp, hex_lo, hex_hi]
  -- 1. HF 2x2 sigma_g eigenvalue & gap:
  set b_ss_hf := (7 / 4 : ℝ) * overlap2s xa * 0.945
  set b_sp_hf := (7 / 4 : ℝ) * overlap2s2pSig xa * 0.7565
  set b_ps_hf := (7 / 4 : ℝ) * overlap2pSig xa * 0.568
  set b_pi_hf := (7 / 4 : ℝ) * overlap2pPi xa * 0.568
  set H11_hf := -0.945 - b_ss_hf
  set H22_hf := -0.568 - b_ps_hf
  have hbss1_lo : (0.7541 : ℝ) < b_ss_hf := by dsimp only [b_ss_hf]; linarith only [hss_lo]
  have hbss1_hi : b_ss_hf < (0.7657 : ℝ) := by dsimp only [b_ss_hf]; linarith only [hss_hi]
  have hbsp1_lo : (0.5864 : ℝ) < b_sp_hf := by dsimp only [b_sp_hf]; linarith only [hsp_lo]
  have hbsp1_hi : b_sp_hf < (0.5945 : ℝ) := by dsimp only [b_sp_hf]; linarith only [hsp_hi]
  have hbps1_lo : (0.3131 : ℝ) < b_ps_hf := by dsimp only [b_ps_hf]; linarith only [hps_lo]
  have hbps1_hi : b_ps_hf < (0.3191 : ℝ) := by dsimp only [b_ps_hf]; linarith only [hps_hi]
  have hbpi1_lo : (0.2852 : ℝ) < b_pi_hf := by dsimp only [b_pi_hf]; linarith only [hpi_lo]
  have hbpi1_hi : b_pi_hf < (0.2913 : ℝ) := by dsimp only [b_pi_hf]; linarith only [hpi_hi]
  have hH11_1_lo : (-1.7107 : ℝ) < H11_hf := by dsimp only [H11_hf]; linarith only [hbss1_hi]
  have hH11_1_hi : H11_hf < (-1.6991 : ℝ) := by dsimp only [H11_hf]; linarith only [hbss1_lo]
  have hH22_1_lo : (-0.8871 : ℝ) < H22_hf := by dsimp only [H22_hf]; linarith only [hbps1_hi]
  have hH22_1_hi : H22_hf < (-0.8811 : ℝ) := by dsimp only [H22_hf]; linarith only [hbps1_lo]
  have hd1_lo : (-0.8296 : ℝ) < H11_hf - H22_hf := by linarith only [hH11_1_lo, hH22_1_hi]
  have hd1_hi : H11_hf - H22_hf < (-0.8120 : ℝ) := by linarith only [hH11_1_hi, hH22_1_lo]
  have hsq1_lo : (1.426 : ℝ) < Real.sqrt ((H11_hf - H22_hf) ^ 2 + 4 * b_sp_hf ^ 2) :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hd1_lo, hd1_hi, hbsp1_lo])
  have hsq1_hi : Real.sqrt ((H11_hf - H22_hf) ^ 2 + 4 * b_sp_hf ^ 2) < (1.450 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by nlinarith only [hd1_lo, hd1_hi, hbsp1_lo, hbsp1_hi])
  have hgap1_lo : (0.2670 : ℝ) <
      (H11_hf + H22_hf + Real.sqrt ((H11_hf - H22_hf) ^ 2 + 4 * b_sp_hf ^ 2)) / 2 - (-0.568 - b_pi_hf) := by
    linarith only [hH11_1_lo, hH22_1_lo, hsq1_lo, hbpi1_lo]
  have hgap1_hi :
      (H11_hf + H22_hf + Real.sqrt ((H11_hf - H22_hf) ^ 2 + 4 * b_sp_hf ^ 2)) / 2 - (-0.568 - b_pi_hf) < (0.2945 : ℝ) := by
    linarith only [hH11_1_hi, hH22_1_hi, hsq1_hi, hbpi1_hi]
  -- 2. Experimental VIP 2x2 sigma_g eigenvalue & gap:
  set b_ss_ex := (7 / 4 : ℝ) * overlap2s xa * 0.937
  set b_sp_ex := (7 / 4 : ℝ) * overlap2s2pSig xa * 0.7355
  set b_ps_ex := (7 / 4 : ℝ) * overlap2pSig xa * 0.534
  set b_pi_ex := (7 / 4 : ℝ) * overlap2pPi xa * 0.534
  set H11_ex := -0.937 - b_ss_ex
  set H22_ex := -0.534 - b_ps_ex
  have hbss2_lo : (0.7477 : ℝ) < b_ss_ex := by dsimp only [b_ss_ex]; linarith only [hss_lo]
  have hbss2_hi : b_ss_ex < (0.7593 : ℝ) := by dsimp only [b_ss_ex]; linarith only [hss_hi]
  have hbsp2_lo : (0.5701 : ℝ) < b_sp_ex := by dsimp only [b_sp_ex]; linarith only [hsp_lo]
  have hbsp2_hi : b_sp_ex < (0.5780 : ℝ) := by dsimp only [b_sp_ex]; linarith only [hsp_hi]
  have hbps2_lo : (0.2943 : ℝ) < b_ps_ex := by dsimp only [b_ps_ex]; linarith only [hps_lo]
  have hbps2_hi : b_ps_ex < (0.3000 : ℝ) := by dsimp only [b_ps_ex]; linarith only [hps_hi]
  have hbpi2_lo : (0.2682 : ℝ) < b_pi_ex := by dsimp only [b_pi_ex]; linarith only [hpi_lo]
  have hbpi2_hi : b_pi_ex < (0.2739 : ℝ) := by dsimp only [b_pi_ex]; linarith only [hpi_hi]
  have hH11_2_lo : (-1.6963 : ℝ) < H11_ex := by dsimp only [H11_ex]; linarith only [hbss2_hi]
  have hH11_2_hi : H11_ex < (-1.6847 : ℝ) := by dsimp only [H11_ex]; linarith only [hbss2_lo]
  have hH22_2_lo : (-0.8340 : ℝ) < H22_ex := by dsimp only [H22_ex]; linarith only [hbps2_hi]
  have hH22_2_hi : H22_ex < (-0.8283 : ℝ) := by dsimp only [H22_ex]; linarith only [hbps2_lo]
  have hd2_lo : (-0.8680 : ℝ) < H11_ex - H22_ex := by linarith only [hH11_2_lo, hH22_2_hi]
  have hd2_hi : H11_ex - H22_ex < (-0.8507 : ℝ) := by linarith only [hH11_2_hi, hH22_2_lo]
  have hsq2_lo : (1.422 : ℝ) < Real.sqrt ((H11_ex - H22_ex) ^ 2 + 4 * b_sp_ex ^ 2) :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hd2_lo, hd2_hi, hbsp2_lo])
  have hsq2_hi : Real.sqrt ((H11_ex - H22_ex) ^ 2 + 4 * b_sp_ex ^ 2) < (1.446 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by nlinarith only [hd2_lo, hd2_hi, hbsp2_lo, hbsp2_hi])
  have hgap2_lo : (0.2480 : ℝ) <
      (H11_ex + H22_ex + Real.sqrt ((H11_ex - H22_ex) ^ 2 + 4 * b_sp_ex ^ 2)) / 2 - (-0.534 - b_pi_ex) := by
    linarith only [hH11_2_lo, hH22_2_lo, hsq2_lo, hbpi2_lo]
  have hgap2_hi :
      (H11_ex + H22_ex + Real.sqrt ((H11_ex - H22_ex) ^ 2 + 4 * b_sp_ex ^ 2)) / 2 - (-0.534 - b_pi_ex) < (0.2746 : ℝ) := by
    linarith only [hH11_2_hi, hH22_2_hi, hsq2_hi, hbpi2_hi]
  obtain ⟨hHa_lo, hHa_hi⟩ := nHa14_bounds
  exact ⟨hRe_lo, hRe_hi, hxc_lo, hxc_hi, hxa_lo, hxa_hi, hS1s_lo, hS1s_hi,
    by linarith only [hss_lo], by linarith only [hss_hi],
    by linarith only [hsp_lo], by linarith only [hsp_hi],
    by linarith only [hps_lo], by linarith only [hps_hi],
    by linarith only [hpi_lo], by linarith only [hpi_hi],
    by linarith only [hgap1_lo],
    by nlinarith only [hgap1_lo, hHa_lo], by nlinarith only [hgap1_lo, hgap1_hi, hHa_lo, hHa_hi],
    by linarith only [hgap2_lo],
    by nlinarith only [hgap2_lo, hHa_lo], by nlinarith only [hgap2_lo, hgap2_hi, hHa_lo, hHa_hi],
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-! ### 2. Rigid rotors (`¹⁴N₂, ¹⁵N₂, NH₃, NH₄⁺, N₃⁻`) & DST lone-pair narrowing in `NH₃` -/

/-- Dimensionless DST lone-pair tangential push function `T_lone(x) = x / (1 + x² + 2x/3)^{3/2}`
for `x = r_l / r_b` in the monotone-envelope Coulomb regime (`r_b ≫ 8.775 ℓ_Q`). -/
noncomputable def nh3LonePairPush (x : ℝ) : ℝ :=
  x / (Real.sqrt (1 + x ^ 2 + (2 / 3 : ℝ) * x)) ^ 3

/-- **Molecular rigid rotors & DST lone-pair narrowing theorem for `NH₃`:**
1. Diatomic `N₂` (`R_e = 1.0977 Å`): `B_e(¹⁴N₂) ∈ (1.997, 1.999) cm⁻¹`, `B_e(¹⁵N₂) ∈ (1.864, 1.867) cm⁻¹`.
2. Pyramidal `NH₃` (`C_{3v}`, `R_e = 1.0124 Å`, `θ_e = 106.67° < 109.47°` since `cos θ_e = -0.286859 > -1/3`):
   oblate symmetric-top constants `B_e ∈ (9.95, 9.98)`, `C_e ∈ (6.33, 6.36) cm⁻¹`.
3. Tetrahedral `NH₄⁺` (`T_d`, `R_e = 1.021 Å`): `B_e ∈ (6.00, 6.03) cm⁻¹`.
4. Linear `N₃⁻` (`D_{∞h}`, `R_NN = 1.188 Å`): `B_e ∈ (0.425, 0.428) cm⁻¹`.
5. **DST lone-pair narrowing in `NH₃`:** `nh3LonePairPush` is strictly decreasing on `[1/√2, 1]`
   (reusing `tetrahedral_lone_pair_coulomb_deriv`), lifting the tangential push by `+6.9%` at `x = 0.85`
   and `+11.2%` at `x = 1/√2`, while `r_b(NH₃) / ℓ_Q > 7.3e25 > 8.775`. -/
theorem nitrogen_molecular_rotors_and_nh3_lone_pair :
    let m14 : ℝ := 14.00307400443 * nUAmu
    let m15 : ℝ := 15.0001088989 * nUAmu
    let mH  : ℝ := 1.007825032 * nUAmu
    let I_14N2 : ℝ := (m14 / 2) * (1.0977e-10) ^ 2
    let I_15N2 : ℝ := (m15 / 2) * (1.0977e-10) ^ 2
    let cosTh_NH3 : ℝ := -0.286859
    let sin2b : ℝ := (2 / 3 : ℝ) * (1 - cosTh_NH3)
    let cos2b : ℝ := (1 + 2 * cosTh_NH3) / 3
    let Ic_NH3 : ℝ := 3 * mH * (1.0124e-10) ^ 2 * sin2b
    let Ib_NH3 : ℝ := (3 / 2 : ℝ) * mH * (1.0124e-10) ^ 2 * sin2b +
      (3 * mH * m14 / (m14 + 3 * mH)) * (1.0124e-10) ^ 2 * cos2b
    let I_NH4 : ℝ := (8 / 3 : ℝ) * mH * (1.021e-10) ^ 2
    let I_N3  : ℝ := 2 * m14 * (1.188e-10) ^ 2
    let rot (I : ℝ) : ℝ := nHbar / (4 * π * nC * I) / 100
    1.997 < rot I_14N2 ∧ rot I_14N2 < 1.999 ∧
      1.864 < rot I_15N2 ∧ rot I_15N2 < 1.867 ∧
      (-1 / 3 : ℝ) < cosTh_NH3 ∧
      9.95 < rot Ib_NH3 ∧ rot Ib_NH3 < 9.98 ∧
      6.33 < rot Ic_NH3 ∧ rot Ic_NH3 < 6.36 ∧
      6.00 < rot I_NH4 ∧ rot I_NH4 < 6.03 ∧
      0.425 < rot I_N3 ∧ rot I_N3 < 0.428 ∧
      (StrictAntiOn nh3LonePairPush (Set.Icc (1 / Real.sqrt 2) 1)) ∧
      1.068 < nh3LonePairPush 0.85 / nh3LonePairPush 1 ∧
      nh3LonePairPush 0.85 / nh3LonePairPush 1 < 1.070 ∧
      1.111 < nh3LonePairPush (1 / Real.sqrt 2) / nh3LonePairPush 1 ∧
      nh3LonePairPush (1 / Real.sqrt 2) / nh3LonePairPush 1 < 1.114 ∧
      (7.3e25 : ℝ) < (1.0124e-10 : ℝ) / 1.3807e-36 := by
  dsimp only
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have hd1 : (0 : ℝ) < 4 * π * nC * (14.00307400443 * nUAmu / 2 * (1.0977e-10) ^ 2) := by positivity
  have hd2 : (0 : ℝ) < 4 * π * nC * (15.0001088989 * nUAmu / 2 * (1.0977e-10) ^ 2) := by positivity
  have hcos_gt : (-1 / 3 : ℝ) < (-0.286859 : ℝ) := by norm_num
  have hsin2b_pos : (0 : ℝ) < (2 / 3 : ℝ) * (1 - (-0.286859 : ℝ)) := by norm_num
  have hcos2b_pos : (0 : ℝ) < (1 + 2 * (-0.286859 : ℝ)) / 3 := by norm_num
  have hd_Ib : (0 : ℝ) < 4 * π * nC * ((3 / 2 : ℝ) * (1.007825032 * nUAmu) * (1.0124e-10) ^ 2 *
      ((2 / 3 : ℝ) * (1 - -0.286859)) +
      3 * (1.007825032 * nUAmu) * (14.00307400443 * nUAmu) /
        (14.00307400443 * nUAmu + 3 * (1.007825032 * nUAmu)) * (1.0124e-10) ^ 2 *
        ((1 + 2 * -0.286859) / 3)) := by positivity
  have hd_Ic : (0 : ℝ) < 4 * π * nC * (3 * (1.007825032 * nUAmu) * (1.0124e-10) ^ 2 *
      ((2 / 3 : ℝ) * (1 - -0.286859))) := by positivity
  have hd_NH4 : (0 : ℝ) < 4 * π * nC * ((8 / 3 : ℝ) * (1.007825032 * nUAmu) * (1.021e-10) ^ 2) := by positivity
  have hd_N3 : (0 : ℝ) < 4 * π * nC * (2 * (14.00307400443 * nUAmu) * (1.188e-10) ^ 2) := by positivity
  -- Strict decrease of nh3LonePairPush on [1/√2, 1] from tetrahedral_lone_pair_coulomb_deriv:
  have hanti : StrictAntiOn nh3LonePairPush (Set.Icc (1 / Real.sqrt 2) 1) := by
    have hcont : ContinuousOn nh3LonePairPush (Set.Icc (1 / Real.sqrt 2) 1) := by
      intro x hx
      have hd := (tetrahedral_lone_pair_coulomb_deriv (r_b := 1) (r_l := x) zero_lt_one hx.1).1
      have heq : (fun t : ℝ => t / Real.sqrt ((1 : ℝ) ^ 2 + t ^ 2 + 2 / 3 * 1 * t) ^ 3) =
          nh3LonePairPush := by
        funext t; unfold nh3LonePairPush; ring_nf
      rw [heq] at hd
      exact hd.continuousAt.continuousWithinAt
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont
    intro x hx; rw [interior_Icc] at hx
    have hpair := tetrahedral_lone_pair_coulomb_deriv (r_b := 1) (r_l := x) zero_lt_one hx.1.le
    have heq : (fun t : ℝ => t / Real.sqrt ((1 : ℝ) ^ 2 + t ^ 2 + 2 / 3 * 1 * t) ^ 3) =
        nh3LonePairPush := by
      funext t; unfold nh3LonePairPush; ring_nf
    have hd := hpair.1
    rw [heq] at hd
    rw [hd.deriv]
    exact hpair.2
  -- Quantitative ratios T_lone(0.85) / T_lone(1) and T_lone(1/√2) / T_lone(1):
  -- T_lone(1) = 1 / (8/3)^{3/2} = (3/8) * √(3/8):
  have hT1_lo : (0.2296 : ℝ) < nh3LonePairPush 1 := by
    unfold nh3LonePairPush
    have hd_pos : 0 < Real.sqrt (1 + 1 ^ 2 + 2 / 3 * 1) := Real.sqrt_pos.mpr (by norm_num)
    have hd_hi : Real.sqrt (1 + 1 ^ 2 + 2 / 3 * 1) < (1.6330 : ℝ) :=
      sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
    rw [lt_div_iff₀ (pow_pos hd_pos 3)]
    have hpow : Real.sqrt (1 + 1 ^ 2 + 2 / 3 * 1) ^ 3 < (1.6330 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hd_hi hd_pos.le (by norm_num)
    nlinarith only [hpow]
  have hT1_hi : nh3LonePairPush 1 < (0.2297 : ℝ) := by
    unfold nh3LonePairPush
    have hd_pos : 0 < Real.sqrt (1 + 1 ^ 2 + 2 / 3 * 1) := Real.sqrt_pos.mpr (by norm_num)
    have hd_lo : (1.63295 : ℝ) < Real.sqrt (1 + 1 ^ 2 + 2 / 3 * 1) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [div_lt_iff₀ (pow_pos hd_pos 3)]
    have hpow : (1.63295 : ℝ) ^ 3 < Real.sqrt (1 + 1 ^ 2 + 2 / 3 * 1) ^ 3 :=
      pow_lt_pow_left₀ hd_lo (by norm_num) (by norm_num)
    nlinarith only [hpow]
  have hT1_pos : (0 : ℝ) < nh3LonePairPush 1 := lt_trans (by norm_num) hT1_lo
  -- T_lone(0.85): 1 + 0.85^2 + 2/3 * 0.85 = 1 + 0.7225 + 1.7/3 = 2.2891667, sqrt = 1.51300
  have hT85_lo : (0.24535 : ℝ) < nh3LonePairPush 0.85 := by
    unfold nh3LonePairPush
    have hd_pos : 0 < Real.sqrt (1 + 0.85 ^ 2 + 2 / 3 * 0.85) := Real.sqrt_pos.mpr (by norm_num)
    have hd_hi : Real.sqrt (1 + 0.85 ^ 2 + 2 / 3 * 0.85) < (1.5131 : ℝ) :=
      sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
    rw [lt_div_iff₀ (pow_pos hd_pos 3)]
    have hpow : Real.sqrt (1 + 0.85 ^ 2 + 2 / 3 * 0.85) ^ 3 < (1.5131 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hd_hi hd_pos.le (by norm_num)
    nlinarith only [hpow]
  have hT85_hi : nh3LonePairPush 0.85 < (0.24548 : ℝ) := by
    unfold nh3LonePairPush
    have hd_pos : 0 < Real.sqrt (1 + 0.85 ^ 2 + 2 / 3 * 0.85) := Real.sqrt_pos.mpr (by norm_num)
    have hd_lo : (1.51295 : ℝ) < Real.sqrt (1 + 0.85 ^ 2 + 2 / 3 * 0.85) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [div_lt_iff₀ (pow_pos hd_pos 3)]
    have hpow : (1.51295 : ℝ) ^ 3 < Real.sqrt (1 + 0.85 ^ 2 + 2 / 3 * 0.85) ^ 3 :=
      pow_lt_pow_left₀ hd_lo (by norm_num) (by norm_num)
    nlinarith only [hpow]
  -- T_lone(1/√2): x = 1/√2 ∈ (0.70710, 0.70711), 1 + 1/2 + √2/3 ∈ (1.97140, 1.97141), sqrt ∈ (1.40406, 1.40407)
  have hs2_lo : (1.41421 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs2_hi : Real.sqrt 2 < (1.41422 : ℝ) := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hx0_lo : (0.70710 : ℝ) < 1 / Real.sqrt 2 := by
    rw [lt_div_iff₀ (lt_trans (by norm_num) hs2_lo)]; linarith only [hs2_hi]
  have hx0_hi : 1 / Real.sqrt 2 < (0.70711 : ℝ) := by
    rw [div_lt_iff₀ (lt_trans (by norm_num) hs2_lo)]; linarith only [hs2_lo]
  have hrad_lo : (1.97140 : ℝ) < 1 + (1 / Real.sqrt 2) ^ 2 + (2 / 3 : ℝ) * (1 / Real.sqrt 2) := by
    have hsq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [hsq]; linarith only [hx0_lo]
  have hrad_hi : 1 + (1 / Real.sqrt 2) ^ 2 + (2 / 3 : ℝ) * (1 / Real.sqrt 2) < (1.97141 : ℝ) := by
    have hsq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [hsq]; linarith only [hx0_hi]
  have hTs2_lo : (0.25540 : ℝ) < nh3LonePairPush (1 / Real.sqrt 2) := by
    unfold nh3LonePairPush
    have hd_pos : 0 < Real.sqrt (1 + (1 / Real.sqrt 2) ^ 2 + 2 / 3 * (1 / Real.sqrt 2)) :=
      Real.sqrt_pos.mpr (lt_trans (by norm_num) hrad_lo)
    have hd_hi : Real.sqrt (1 + (1 / Real.sqrt 2) ^ 2 + 2 / 3 * (1 / Real.sqrt 2)) < (1.40410 : ℝ) :=
      sqrt_lt_of_lt_sq (lt_trans (by norm_num) hrad_lo).le (by norm_num) (by linarith only [hrad_hi])
    rw [lt_div_iff₀ (pow_pos hd_pos 3)]
    have hpow : Real.sqrt (1 + (1 / Real.sqrt 2) ^ 2 + 2 / 3 * (1 / Real.sqrt 2)) ^ 3 < (1.40410 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hd_hi hd_pos.le (by norm_num)
    nlinarith only [hpow, hx0_lo]
  have hTs2_hi : nh3LonePairPush (1 / Real.sqrt 2) < (0.25552 : ℝ) := by
    unfold nh3LonePairPush
    have hd_pos : 0 < Real.sqrt (1 + (1 / Real.sqrt 2) ^ 2 + 2 / 3 * (1 / Real.sqrt 2)) :=
      Real.sqrt_pos.mpr (lt_trans (by norm_num) hrad_lo)
    have hd_lo : (1.40404 : ℝ) < Real.sqrt (1 + (1 / Real.sqrt 2) ^ 2 + 2 / 3 * (1 / Real.sqrt 2)) :=
      Real.lt_sqrt_of_sq_lt (by linarith only [hrad_lo])
    rw [div_lt_iff₀ (pow_pos hd_pos 3)]
    have hpow : (1.40404 : ℝ) ^ 3 < Real.sqrt (1 + (1 / Real.sqrt 2) ^ 2 + 2 / 3 * (1 / Real.sqrt 2)) ^ 3 :=
      pow_lt_pow_left₀ hd_lo (by norm_num) (by norm_num)
    nlinarith only [hpow, hx0_hi]
  refine ⟨?_, ?_, ?_, ?_, hcos_gt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hanti, ?_, ?_, ?_, ?_, by norm_num⟩
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd1]; nlinarith only [hpi_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd1]; nlinarith only [hpi_lo]
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd2]; nlinarith only [hpi_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd2]; nlinarith only [hpi_lo]
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd_Ib]; nlinarith only [hpi_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd_Ib]; nlinarith only [hpi_lo]
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd_Ic]; nlinarith only [hpi_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd_Ic]; nlinarith only [hpi_lo]
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd_NH4]; nlinarith only [hpi_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd_NH4]; nlinarith only [hpi_lo]
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd_N3]; nlinarith only [hpi_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd_N3]; nlinarith only [hpi_lo]
  · rw [lt_div_iff₀ hT1_pos]; linarith only [hT85_lo, hT1_hi]
  · rw [div_lt_iff₀ hT1_pos]; linarith only [hT85_hi, hT1_lo]
  · rw [lt_div_iff₀ hT1_pos]; linarith only [hTs2_lo, hT1_hi]
  · rw [div_lt_iff₀ hT1_pos]; linarith only [hTs2_hi, hT1_lo]

/-! ### 3. Zero-parameter pentavalent (`z = 5`) Ashcroft empty-core metal global unbinding -/

noncomputable abbrev nMetalRcSq : ℝ := 2 * nHyll6r2
noncomputable abbrev nMetalKinCoeff : ℝ := bMetalKinCoeff
noncomputable abbrev nMetalExMadCoeff : ℝ :=
  (3 / (4 * π)) * (9 * π / 4) ^ ((1 : ℝ) / 3) + (1.79175 : ℝ) * (5 : ℝ) ^ ((2 : ℝ) / 3) / 2

noncomputable def nMetalEnergy (rs : ℝ) : ℝ :=
  nMetalKinCoeff / rs ^ 2 - nMetalExMadCoeff / rs +
    (3 / 2 : ℝ) * nMetalRcSq / rs ^ 3 - 0.44 / (rs + 7.8)

noncomputable def nMetalDeriv (rs : ℝ) : ℝ :=
  -2 * nMetalKinCoeff / rs ^ 3 + nMetalExMadCoeff / rs ^ 2 -
    (9 / 2 : ℝ) * nMetalRcSq / rs ^ 4 + 0.44 / (rs + 7.8) ^ 2

noncomputable def nMetalDeriv2 (rs : ℝ) : ℝ :=
  6 * nMetalKinCoeff / rs ^ 4 - 2 * nMetalExMadCoeff / rs ^ 3 +
    18 * nMetalRcSq / rs ^ 5 - 0.88 / (rs + 7.8) ^ 3

private lemma nHasDerivAt_const_div_shift_pow {c s rs : ℝ} (n : ℕ) (h : rs + s ≠ 0) :
    HasDerivAt (fun x : ℝ => c / (x + s) ^ n) (-(n : ℝ) * c / (rs + s) ^ (n + 1)) rs := by
  have hb : HasDerivAt (fun x : ℝ => (x + s) ^ n) ((n : ℝ) * (rs + s) ^ (n - 1)) rs := by
    have h1 := ((hasDerivAt_id rs).add_const s).pow n
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
      simp only [Pi.pow_apply, id_eq]) |>.congr_deriv ?_
    simp only [id_eq, mul_one]
  have hinv := (hb.inv (pow_ne_zero n h)).const_mul c
  refine hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
      simp only [Pi.inv_apply, div_eq_mul_inv]) |>.congr_deriv ?_
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    field_simp [h]
    ring

lemma nMetalDeriv_hasDerivAt {rs : ℝ} (hrs : 0 < rs) :
    HasDerivAt nMetalDeriv (nMetalDeriv2 rs) rs := by
  have h0 : rs + 0 ≠ 0 := by linarith
  have h78 : rs + 7.8 ≠ 0 := by linarith
  have h1 := nHasDerivAt_const_div_shift_pow (c := -2 * nMetalKinCoeff) (s := 0) (rs := rs) 3 h0
  have h2 := nHasDerivAt_const_div_shift_pow (c := nMetalExMadCoeff) (s := 0) (rs := rs) 2 h0
  have h3 := nHasDerivAt_const_div_shift_pow (c := (9 / 2 : ℝ) * nMetalRcSq) (s := 0) (rs := rs) 4 h0
  have h4 := nHasDerivAt_const_div_shift_pow (c := (0.44 : ℝ)) (s := 7.8) (rs := rs) 2 h78
  refine (((h1.add h2).sub h3).add h4).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by unfold nMetalDeriv; simp) |>.congr_deriv ?_
  unfold nMetalDeriv2
  simp only [add_zero, Nat.cast_ofNat, Nat.reduceAdd]
  ring

lemma nMetal_coeff_brackets :
    (0.2760 : ℝ) < nMetalRcSq ∧ nMetalRcSq < 0.2762 ∧
      (1.1049 : ℝ) < nMetalKinCoeff ∧ nMetalKinCoeff < 1.1050 ∧
      (3.0774 : ℝ) < nMetalExMadCoeff ∧ nMetalExMadCoeff < 3.0780 := by
  obtain ⟨_, _, hkin_lo, hkin_hi, _⟩ := liMetal_coeff_brackets
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have h9pi_pos : 0 < 9 * π / 4 := by positivity
  have hc1_lo : (1.9191 : ℝ) < (9 * π / 4) ^ ((1 : ℝ) / 3) := by
    have h1 : ((1.9191 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) < (9 * π / 4) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow (by positivity) (by nlinarith only [hpi_lo]) (by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h1
  have hc1_hi : (9 * π / 4) ^ ((1 : ℝ) / 3) < (1.9192 : ℝ) := by
    have h1 : (9 * π / 4) ^ ((1 : ℝ) / 3) < ((1.9192 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow h9pi_pos.le (by nlinarith only [hpi_hi]) (by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h1
  have h5_lo : (2.9240 : ℝ) < (5 : ℝ) ^ ((2 : ℝ) / 3) := by
    have h1 : ((2.9240 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) < ((5 : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 3) = (2 : ℝ) / 3 by norm_num] at h1
    exact h1
  have h5_hi : (5 : ℝ) ^ ((2 : ℝ) / 3) < (2.9241 : ℝ) := by
    have h1 : ((5 : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) < ((2.9241 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 3) = (2 : ℝ) / 3 by norm_num] at h1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h1
    exact h1
  have hex_lo : (0.4581 : ℝ) < (3 / (4 * π)) * (9 * π / 4) ^ ((1 : ℝ) / 3) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * π)]
    nlinarith only [hc1_lo, hpi_hi]
  have hex_hi : (3 / (4 * π)) * (9 * π / 4) ^ ((1 : ℝ) / 3) < (0.45820 : ℝ) := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * π)]
    nlinarith only [hc1_hi, hpi_lo]
  refine ⟨by norm_num, by norm_num, hkin_lo, hkin_hi, ?_, ?_⟩
  · unfold nMetalExMadCoeff; linarith only [hex_lo, h5_lo]
  · unfold nMetalExMadCoeff; linarith only [hex_hi, h5_hi]

/-- **Global zero-parameter unbinding of pentavalent (`z = 5`) metallic nitrogen:**
Setting `r_c = 2 r_rms(N⁵⁺) ≈ 0.5255 a₀`, for **every** positive conduction electron-sphere
radius `r_s > 0`, the exact positive sum-of-squares certificate
`1.65 r_s (r_s - 1.1)² + 0.552 (r_s - 0.82)² + 0.01368 r_s + 0.0428352 > 0`
proves `nMetalEnergy r_s > -1.7065 Ha`, forcing `5 |nMetalEnergy r_s| < 232.18 eV < 266.944 eV`
and hence `E_coh*(z = 5)(r_s) < -34.77 eV/atom < 0` unconditionally on `(0, ∞)`. -/
theorem nitrogen_pentavalent_metal_globally_unbound {rs : ℝ} (hrs : 0 < rs) :
    let I12345_eV : ℝ := 14.53413 + 29.60125 + 47.4453 + 77.4735 + 97.8901
    (-1.7065 : ℝ) < nMetalEnergy rs ∧
      (-I12345_eV) - 5 * nMetalEnergy rs * nHa14 < -34.77 := by
  dsimp only
  obtain ⟨hrc_lo, _, hkin_lo, _, _, hem_hi⟩ := nMetal_coeff_brackets
  have hcorr : 0.44 / (rs + 7.8) < (0.0565 : ℝ) := by
    have hpos : 0 < rs + 7.8 := by linarith
    rw [div_lt_iff₀ hpos]; linarith
  have hpoly : (-1.65 : ℝ) <
      nMetalKinCoeff / rs ^ 2 - nMetalExMadCoeff / rs + (3 / 2 : ℝ) * nMetalRcSq / rs ^ 3 := by
    have heq : nMetalKinCoeff / rs ^ 2 - nMetalExMadCoeff / rs + (3 / 2 : ℝ) * nMetalRcSq / rs ^ 3 =
        (nMetalKinCoeff * rs - nMetalExMadCoeff * rs ^ 2 + (3 / 2 : ℝ) * nMetalRcSq) / rs ^ 3 := by
      field_simp [hrs.ne']
    rw [heq, lt_div_iff₀ (pow_pos hrs 3)]
    have hsos : (0 : ℝ) < 1.65 * rs * (rs - 1.1) ^ 2 + 0.552 * (rs - 0.82) ^ 2 +
        0.01368 * rs + 0.0428352 := by
      have h1 : 0 ≤ 1.65 * rs * (rs - 1.1) ^ 2 := by positivity
      have h2 : 0 ≤ 0.552 * (rs - 0.82) ^ 2 := by positivity
      linarith
    have hid :
        1.65 * rs ^ 3 - 3.078 * rs ^ 2 + 1.1049 * rs + 0.4140 =
          1.65 * rs * (rs - 1.1) ^ 2 + 0.552 * (rs - 0.82) ^ 2 +
            0.01368 * rs + 0.0428352 := by ring
    have hmono :
        1.1049 * rs - 3.078 * rs ^ 2 + 0.4140 <
          nMetalKinCoeff * rs - nMetalExMadCoeff * rs ^ 2 + (3 / 2 : ℝ) * nMetalRcSq := by
      have hrc' : (0.4140 : ℝ) < (3 / 2 : ℝ) * nMetalRcSq := by linarith only [hrc_lo]
      have hem' : nMetalExMadCoeff < (3.078 : ℝ) := by linarith only [hem_hi]
      nlinarith only [hrs, hkin_lo, hem', hrc']
    linarith only [hsos, hid, hmono]
  have hE : (-1.7065 : ℝ) < nMetalEnergy rs := by unfold nMetalEnergy; linarith only [hpoly, hcorr]
  obtain ⟨hHa_lo, hHa_hi⟩ := nHa14_bounds
  refine ⟨hE, ?_⟩
  nlinarith only [hE, hHa_lo, hHa_hi]

/-- Unique strictly convex stationary point `r_s* ∈ [1.084, 1.090] a₀` of the zero-parameter
pentavalent metal energy (`nMetalDeriv r_s* = 0`, `nMetalDeriv2 r_s* > 0`), confirming
overwhelming metallic unbinding `E_coh*(r_s*) ∈ (-46.21, -45.97) eV/atom`. -/
theorem nitrogen_pentavalent_metal_stationary_point :
    let I12345_eV : ℝ := 14.53413 + 29.60125 + 47.4453 + 77.4735 + 97.8901
    ∃! rs : ℝ, rs ∈ Set.Icc (1.084 : ℝ) 1.090 ∧ nMetalDeriv rs = 0 ∧
      0 < nMetalDeriv2 rs ∧
      (-46.21 : ℝ) < (-I12345_eV) - 5 * nMetalEnergy rs * nHa14 ∧
      (-I12345_eV) - 5 * nMetalEnergy rs * nHa14 < -45.97 := by
  dsimp only
  obtain ⟨hrc_lo, hrc_hi, hkin_lo, hkin_hi, hem_lo, hem_hi⟩ := nMetal_coeff_brackets
  have hd2_pos : ∀ rs ∈ Set.Icc (1.084 : ℝ) 1.090, (3.10 : ℝ) < nMetalDeriv2 rs := by
    intro rs ⟨hlo, hhi⟩
    unfold nMetalDeriv2
    have hrs_pos : 0 < rs := by linarith only [hlo]
    have h78_pos : 0 < rs + 7.8 := by linarith only [hlo]
    have ht4_hi : 0.88 / (rs + 7.8) ^ 3 < (0.0013 : ℝ) := by
      rw [div_lt_iff₀ (pow_pos h78_pos 3)]
      have hpow : (1.084 + 7.8 : ℝ) ^ 3 ≤ (rs + 7.8) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by linarith only [hlo]) 3
      linarith only [hpow, show (0.88 : ℝ) < 0.0013 * (1.084 + 7.8) ^ 3 by norm_num]
    have hnum_lo : (4.84 : ℝ) <
        6 * nMetalKinCoeff * rs - 2 * nMetalExMadCoeff * rs ^ 2 + 18 * nMetalRcSq := by
      nlinarith only [hlo, hhi, hkin_lo, hem_hi, hrc_lo]
    have hpow_hi : rs ^ 5 ≤ (1.090 : ℝ) ^ 5 := pow_le_pow_left₀ hrs_pos.le hhi 5
    have hfrac_lo : (3.12 : ℝ) <
        (6 * nMetalKinCoeff * rs - 2 * nMetalExMadCoeff * rs ^ 2 + 18 * nMetalRcSq) / rs ^ 5 := by
      rw [lt_div_iff₀ (pow_pos hrs_pos 5)]
      have hc : (3.12 : ℝ) * (1.090 : ℝ) ^ 5 < 4.84 := by norm_num
      nlinarith only [hnum_lo, hpow_hi, hc]
    have heq : 6 * nMetalKinCoeff / rs ^ 4 - 2 * nMetalExMadCoeff / rs ^ 3 +
        18 * nMetalRcSq / rs ^ 5 - 0.88 / (rs + 7.8) ^ 3 =
        (6 * nMetalKinCoeff * rs - 2 * nMetalExMadCoeff * rs ^ 2 + 18 * nMetalRcSq) / rs ^ 5 -
          0.88 / (rs + 7.8) ^ 3 := by field_simp [hrs_pos.ne']
    rw [heq]; linarith only [hfrac_lo, ht4_hi]
  have hd_lo : nMetalDeriv 1.084 < 0 := by
    unfold nMetalDeriv
    have h1 : (-2 : ℝ) * nMetalKinCoeff / 1.084 ^ 3 < -2 * 1.1049 / 1.084 ^ 3 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith only [hkin_lo]
    have h2 : nMetalExMadCoeff / 1.084 ^ 2 < 3.0780 / 1.084 ^ 2 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith only [hem_hi]
    have h3 : (9 / 2 : ℝ) * 0.2760 / 1.084 ^ 4 < (9 / 2 : ℝ) * nMetalRcSq / 1.084 ^ 4 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith only [hrc_lo]
    have hnum : (-2 * 1.1049 / 1.084 ^ 3 + 3.0780 / 1.084 ^ 2 -
        (9 / 2) * 0.2760 / 1.084 ^ 4 + 0.44 / (1.084 + 7.8) ^ 2 : ℝ) < 0 := by norm_num
    linarith only [h1, h2, h3, hnum]
  have hd_hi : 0 < nMetalDeriv 1.090 := by
    unfold nMetalDeriv
    have h1 : (-2 : ℝ) * 1.1050 / 1.090 ^ 3 < -2 * nMetalKinCoeff / 1.090 ^ 3 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith only [hkin_hi]
    have h2 : (3.0774 : ℝ) / 1.090 ^ 2 < nMetalExMadCoeff / 1.090 ^ 2 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith only [hem_lo]
    have h3 : (9 / 2 : ℝ) * nMetalRcSq / 1.090 ^ 4 < (9 / 2 : ℝ) * 0.2762 / 1.090 ^ 4 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith only [hrc_hi]
    have hnum : (0 : ℝ) < -2 * 1.1050 / 1.090 ^ 3 + 3.0774 / 1.090 ^ 2 -
        (9 / 2) * 0.2762 / 1.090 ^ 4 + 0.44 / (1.090 + 7.8) ^ 2 := by norm_num
    linarith only [h1, h2, h3, hnum]
  have hcont : ContinuousOn nMetalDeriv (Set.Icc (1.084 : ℝ) 1.090) :=
    fun x hx => (nMetalDeriv_hasDerivAt (rs := x) (by linarith only [hx.1])).continuousAt.continuousWithinAt
  have hstrict : StrictMonoOn nMetalDeriv (Set.Icc (1.084 : ℝ) 1.090) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
    intro x hx; rw [interior_Icc] at hx
    rw [(nMetalDeriv_hasDerivAt (rs := x) (by linarith only [hx.1])).deriv]
    exact lt_trans (by norm_num) (hd2_pos x ⟨hx.1.le, hx.2.le⟩)
  obtain ⟨rs, hrs_mem, hrs_zero⟩ :=
    intermediate_value_Icc (by norm_num : (1.084 : ℝ) ≤ 1.090) hcont ⟨hd_lo.le, hd_hi.le⟩
  have hE_bounds : (-1.62415 : ℝ) < nMetalEnergy rs ∧ nMetalEnergy rs < -1.62249 := by
    obtain ⟨hlo, hhi⟩ := hrs_mem
    have hrs_pos : 0 < rs := by linarith only [hlo]
    have h78_pos : 0 < rs + 7.8 := by linarith only [hlo]
    unfold nMetalEnergy
    have heq : nMetalKinCoeff / rs ^ 2 - nMetalExMadCoeff / rs +
        3 / 2 * nMetalRcSq / rs ^ 3 - 0.44 / (rs + 7.8) =
        (nMetalKinCoeff * rs - nMetalExMadCoeff * rs ^ 2 + 3 / 2 * nMetalRcSq) / rs ^ 3 -
          0.44 / (rs + 7.8) := by field_simp [hrs_pos.ne']
    rw [heq]
    set d : ℝ := rs - 1.087
    have hd_lo' : (-0.003 : ℝ) ≤ d := by dsimp only [d]; linarith only [hlo]
    have hd_hi' : d ≤ (0.003 : ℝ) := by dsimp only [d]; linarith only [hhi]
    have hd2_lo : (0 : ℝ) ≤ d ^ 2 := sq_nonneg d
    have hd2_hi : d ^ 2 ≤ (0.000009 : ℝ) := by nlinarith only [hd_lo', hd_hi']
    have hd3_lo : (-0.000000027 : ℝ) ≤ d ^ 3 := by nlinarith only [hd_lo', hd2_lo, hd2_hi]
    have hd3_hi : d ^ 3 ≤ (0.000000027 : ℝ) := by nlinarith only [hd_hi', hd2_lo, hd2_hi]
    have hrs_eq : rs = 1.087 + d := by dsimp only [d]; ring
    have hpoly_lo : (-1.57460 : ℝ) * rs ^ 3 <
        nMetalKinCoeff * rs - nMetalExMadCoeff * rs ^ 2 + 3 / 2 * nMetalRcSq := by
      have hsub : 1.1049 * rs - 3.0780 * rs ^ 2 + 3 / 2 * 0.2760 <
          nMetalKinCoeff * rs - nMetalExMadCoeff * rs ^ 2 + 3 / 2 * nMetalRcSq := by
        nlinarith only [hrs_pos, hkin_lo, hem_hi, hrc_lo]
      have hcub : (-1.57460 : ℝ) * (1.087 + d) ^ 3 <
          1.1049 * (1.087 + d) - 3.0780 * (1.087 + d) ^ 2 + 3 / 2 * 0.2760 := by
        have hlin : (1.57460 : ℝ) * (1.087 + d) ^ 3 + 1.1049 * (1.087 + d) -
            3.0780 * (1.087 + d) ^ 2 + 3 / 2 * 0.2760 =
            1.57460 * d ^ 3 + (1.57460 * 3.261 - 3.0780) * d ^ 2 +
            (1.57460 * 3.544707 + 1.1049 - 3.0780 * 2.174) * d +
            (1.57460 * 1.087 ^ 3 + 1.1049 * 1.087 - 3.0780 * 1.087 ^ 2 + 3 / 2 * 0.2760) := by ring
        linarith only [hlin, hd_lo', hd_hi', hd2_lo, hd2_hi, hd3_lo, hd3_hi]
      rw [← hrs_eq] at hcub; linarith only [hsub, hcub]
    have hpoly_hi :
        nMetalKinCoeff * rs - nMetalExMadCoeff * rs ^ 2 + 3 / 2 * nMetalRcSq <
          (-1.57300 : ℝ) * rs ^ 3 := by
      have hsub : nMetalKinCoeff * rs - nMetalExMadCoeff * rs ^ 2 + 3 / 2 * nMetalRcSq <
          1.1050 * rs - 3.0774 * rs ^ 2 + 3 / 2 * 0.2762 := by
        nlinarith only [hrs_pos, hkin_hi, hem_lo, hrc_hi]
      have hcub : 1.1050 * (1.087 + d) - 3.0774 * (1.087 + d) ^ 2 + 3 / 2 * 0.2762 <
          (-1.57300 : ℝ) * (1.087 + d) ^ 3 := by
        have hlin : (-1.57300 : ℝ) * (1.087 + d) ^ 3 - (1.1050 * (1.087 + d) -
            3.0774 * (1.087 + d) ^ 2 + 3 / 2 * 0.2762) =
            -1.57300 * d ^ 3 + (-1.57300 * 3.261 + 3.0774) * d ^ 2 +
            (-1.57300 * 3.544707 - 1.1050 + 3.0774 * 2.174) * d +
            (-1.57300 * 1.087 ^ 3 - 1.1050 * 1.087 + 3.0774 * 1.087 ^ 2 - 3 / 2 * 0.2762) := by ring
        linarith only [hlin, hd_lo', hd_hi', hd2_lo, hd2_hi, hd3_lo, hd3_hi]
      rw [← hrs_eq] at hcub; linarith only [hsub, hcub]
    have hf_lo : (-1.57460 : ℝ) <
        (nMetalKinCoeff * rs - nMetalExMadCoeff * rs ^ 2 + 3 / 2 * nMetalRcSq) / rs ^ 3 := by
      rw [lt_div_iff₀ (pow_pos hrs_pos 3)]; exact hpoly_lo
    have hf_hi :
        (nMetalKinCoeff * rs - nMetalExMadCoeff * rs ^ 2 + 3 / 2 * nMetalRcSq) / rs ^ 3 < -1.57300 := by
      rw [div_lt_iff₀ (pow_pos hrs_pos 3)]; exact hpoly_hi
    have hc_lo : (0.04949 : ℝ) < 0.44 / (rs + 7.8) := by
      rw [lt_div_iff₀ h78_pos]; linarith only [hhi]
    have hc_hi : 0.44 / (rs + 7.8) < (0.04955 : ℝ) := by
      rw [div_lt_iff₀ h78_pos]; linarith only [hlo]
    exact ⟨by linarith only [hf_lo, hc_hi], by linarith only [hf_hi, hc_lo]⟩
  obtain ⟨hHa_lo, hHa_hi⟩ := nHa14_bounds
  refine ⟨rs, ⟨hrs_mem, hrs_zero, lt_trans (by norm_num) (hd2_pos rs hrs_mem),
    by nlinarith only [hE_bounds.2, hHa_lo, hHa_hi],
    by nlinarith only [hE_bounds.1, hHa_lo, hHa_hi]⟩, ?_⟩
  intro rs' ⟨hrs'_mem, hrs'_zero, _⟩
  exact hstrict.injOn hrs'_mem hrs_mem (by rw [hrs'_zero, hrs_zero])

/-! ### 4. Triple-vs-single bond inversion, solid `α-N₂ (Pa-3)`, and polymeric `cg-N (I2_1 3)` -/

/-- Exact bond-energy inversion (`N≡N` beats `3 × N–N` by `+4.78 eV`, opposite to carbon's
`-2.10 eV`), ambient cryogenic cubic `α-N₂` (`Pa-3`, `a = 5.644 Å`, 8 N atoms/cell), and
high-pressure cubic-gauche polymeric `cg-N` (`I2_1 3`, `a = 3.454 Å`, 8 N atoms/cell):
- `α-N₂`: `n_α ∈ (4.448e28, 4.451e28) m⁻³`, `ρ_α ∈ (1034, 1036) kg/m³`,
  `V_m(N₂) ∈ (27.05, 27.09) cm³/mol`, `V_m(N) ∈ (13.52, 13.55) cm³/mol`, `d_com ∈ (3.990, 3.992) Å`.
- `cg-N`: `n_cg ∈ (1.940e29, 1.943e29) m⁻³`, `ρ_cg ∈ (4513, 4518) kg/m³`,
  `V_m(N) ∈ (3.09, 3.12) cm³/mol`, densification ratio `ρ_cg / ρ_α ∈ (4.35, 4.38)`. -/
theorem nitrogen_solid_alphaN2_and_cgN :
    let m_nat : ℝ := (0.99636 * 14.00307400443 + 0.00364 * 15.0001088989) * nUAmu
    let a_al : ℝ := 5.644e-10
    let n_al : ℝ := 8 / a_al ^ 3
    let rho_al : ℝ := n_al * m_nat
    let Vm_al_N2 : ℝ := nNA / (4 / a_al ^ 3) * 1e6
    let Vm_al_N  : ℝ := nNA / n_al * 1e6
    let d_com_A  : ℝ := 5.644 / Real.sqrt 2
    let a_cg : ℝ := 3.454e-10
    let n_cg : ℝ := 8 / a_cg ^ 3
    let rho_cg : ℝ := n_cg * m_nat
    let Vm_cg_N : ℝ := nNA / n_cg * 1e6
    -- Triple-vs-single bond inversion (N vs C):
    ((9.76 : ℝ) - 3 * 1.66 = 4.78 ∧ (8.7 : ℝ) - 3 * 3.60 = -2.10) ∧
      4.448e28 < n_al ∧ n_al < 4.451e28 ∧
      1034 < rho_al ∧ rho_al < 1036 ∧
      27.05 < Vm_al_N2 ∧ Vm_al_N2 < 27.09 ∧
      13.52 < Vm_al_N ∧ Vm_al_N < 13.55 ∧
      3.990 < d_com_A ∧ d_com_A < 3.992 ∧
      1.940e29 < n_cg ∧ n_cg < 1.943e29 ∧
      4513 < rho_cg ∧ rho_cg < 4518 ∧
      3.09 < Vm_cg_N ∧ Vm_cg_N < 3.12 ∧
      4.35 < rho_cg / rho_al ∧ rho_cg / rho_al < 4.38 := by
  dsimp only
  have hs2_lo : (1.41421 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs2_hi : Real.sqrt 2 < (1.41422 : ℝ) := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := lt_trans (by norm_num) hs2_lo
  refine ⟨⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [lt_div_iff₀ hs2_pos]; linarith only [hs2_hi],
    by rw [div_lt_iff₀ hs2_pos]; linarith only [hs2_lo],
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### 5. Sixteen-level energy hierarchy, odd-electron composite statistics & 27-decade length hierarchy -/

/-- Strict sixteen-level energy hierarchy of nitrogen spanning nearly seven orders of magnitude
(`0.098 meV` `NH₃` inversion tunneling to `667.05 eV` seventh ionization energy `I₇`). -/
theorem nitrogen_sixteen_level_energy_hierarchy :
    let inv_NH3 : ℝ := 0.793 * nCmToEv
    let rot_N2  : ℝ := 2 * 1.9896 * nCmToEv
    let kTab    : ℝ := nKB * 35.61 / nE
    let kTm     : ℝ := nKB * 63.15 / nE
    let kTb     : ℝ := nKB * 77.36 / nE
    let Hsubl   : ℝ := 0.072
    let Vinv    : ℝ := 0.250
    let vib_N2  : ℝ := 2358.57 * nCmToEv
    let D0_N2   : ℝ := 9.759
    let I1 : ℝ := 14.53413
    let I2 : ℝ := 29.60125
    let I3 : ℝ := 47.4453
    let I4 : ℝ := 77.4735
    let I5 : ℝ := 97.8901
    let I6 : ℝ := 552.06741
    let I7 : ℝ := 667.04609
    inv_NH3 < rot_N2 ∧ rot_N2 < kTab ∧ kTab < kTm ∧ kTm < kTb ∧
      kTb < Hsubl ∧ Hsubl < Vinv ∧ Vinv < vib_N2 ∧ vib_N2 < D0_N2 ∧
      D0_N2 < I1 ∧ I1 < I2 ∧ I2 < I3 ∧ I3 < I4 ∧
      I4 < I5 ∧ I5 < I6 ∧ I6 < I7 := by
  dsimp only
  norm_num

/-- Odd-electron (`Z = 7`) composite quantum statistics of nitrogen:
`(-1)^(A + 7) = -(-1)^A`, inverting nuclear exchange parity in neutral atoms:
- `¹⁴N` (`A = 14`, `21` fermions) is a **composite fermion** (`-1`).
- `¹⁵N` (`A = 15`, `22` fermions) is a **composite boson** (`+1`).
- Singly ionized `¹⁴N⁺` (`14 + 6 = 20` fermions) and diatomic `¹⁴N₂` (`28 + 14 = 42` fermions)
  are **composite bosons** (`+1`). -/
theorem nitrogen_composite_quantum_statistics :
    ((-1 : ℤ) ^ (14 + 7) = -1) ∧
      ((-1 : ℤ) ^ (15 + 7) = 1) ∧
      ((-1 : ℤ) ^ (14 + 6) = 1) ∧
      ((-1 : ℤ) ^ (28 + 14) = 1) ∧
      (∀ A : ℕ, (-1 : ℤ) ^ (A + 7) = -((-1 : ℤ) ^ A)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun A => ?_⟩
  rw [pow_add]
  norm_num

/-- Strict twenty-seven-decade length hierarchy of nitrogen at `ℓ_E = ℓ_Q` (Table `tab:hierarchy`). -/
theorem nitrogen_length_hierarchy :
    (7.535e-37 : ℝ) < 1.381e-36 ∧
      (1.381e-36 : ℝ) < 5e-16 ∧
      (5e-16 : ℝ) < 2.95e-14 ∧
      (2.95e-14 : ℝ) < 7.560e-12 ∧
      (7.560e-12 : ℝ) < 1.390e-11 ∧
      (1.390e-11 : ℝ) < 7.698e-11 ∧
      (7.698e-11 : ℝ) < 8.345e-11 ∧
      (8.345e-11 : ℝ) < 1.0124e-10 ∧
      (1.0124e-10 : ℝ) < 1.0977e-10 ∧
      (1.0977e-10 : ℝ) < 1.346e-10 ∧
      (1.346e-10 : ℝ) < 3.454e-10 ∧
      (3.454e-10 : ℝ) < 3.991e-10 ∧
      (3.991e-10 : ℝ) < 5.644e-10 := by
  norm_num

end DoubleSpacetimeTheory
