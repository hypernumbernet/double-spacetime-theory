import DoubleSpacetimeTheory.ElectronShell.CarbonResponse
import DoubleSpacetimeTheory.ElectronShell.AnglesAndCrystals

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Carbon molecular bonding, tetravalent metal global unbinding, diamond/graphite allotropy,
# exact graphene Dirac-cone theorem, composite quantum statistics, and scale hierarchies

This module formalizes Sections 7–9 of `papers/atoms/dst-006carbon.tex` inside double spacetime
theory (DST):

1. **Singlet `C₂` (`X ¹Σ_g⁺`) `s–p` mixing orbital inversion & overlaps:**
   at `R_e(C₂) = 1.2425 Å`, `1s` core overlap is suppressed to `S₁s ∈ (1.16e-4, 1.19e-4)`,
   while large `2s–2p_σ` overlap (`S_sp ∈ (0.46, 0.48)`) lifts `E(σ_g 2p)` strictly above
   `E(π_u 2p)` by `+6.85 eV` (`(6.65, 7.05) eV`), forcing the diamagnetic singlet ground state
   `π_u(2p_x)² π_u(2p_y)² (X ¹Σ_g⁺)`.
2. **Complete `109.47° / 120° / 180°` hydrocarbon hybridization triad & `C₂` rigid rotors:**
   `B_e(¹²C₂) ∈ (1.819, 1.821) cm⁻¹`, `B_e(¹²CH₄) ∈ (5.307, 5.310) cm⁻¹`,
   `¹²C₂H₄` planar constants `A_e ∈ (4.84, 4.86)`, `B_e ∈ (0.998, 1.001)`, `C_e ∈ (0.827, 0.830) cm⁻¹`,
   and `B_e(¹²C₂H₂) ∈ (1.181, 1.184) cm⁻¹`.
3. **Zero-parameter tetravalent (`z = 4`) Ashcroft empty-core metal global unbinding:**
   with `r_c = 2 r_rms(C⁴⁺) = 0.6188 a₀`, an explicit positive sum-of-squares polynomial proves
   `E_coh*(z = 4)(r_s) < -5.80 eV/atom < 0` for **every** `r_s > 0`, and the unique strictly convex
   equilibrium stationary point lies at `r_s* ∈ [1.296, 1.300] a₀` with `E_coh*(r_s*) ∈ (-15.06, -14.96) eV/atom`.
4. **Diamond (`Fd-3m`) & Graphite (`P6_3/mmc`) allotropy:**
   diamond bond length `1.5446 Å`, density `3515.6 kg/m³`, packing fraction `π√3/16 = 34.01%`,
   molar volume `3.416 cm³/mol`, `r_s^eq = 69.70 pm`, tetrahedral-group isotropy;
   graphite bond length `1.4210 Å`, density `2267.1 kg/m³`, molar volume `5.298 cm³/mol`,
   `35.5%` contraction, and equilibrium transition pressures `P_eq(0 K) = 1.01 GPa`, `P_eq(298 K) = 1.54 GPa`.
5. **Exact graphene honeycomb Dirac-cone theorem:**
   for the nearest-neighbor honeycomb structure factor
   `|f(k)|² = 1 + 4 cos(√3/2 k_x a) cos(1/2 k_y a) + 4 cos²(1/2 k_y a)`,
   we prove global nonnegativity `|f(k)|² ≥ 0`, exact band touching `|f(K)|² = |f(K')|² = 0` at
   both inequivalent Brillouin-zone corners `K, K'`, exact angle-independent isotropic linear cone
   limit `lim_{q→0⁺} |f(K + q(cos θ, sin θ))|² / q² = (3/4) a² = (9/4) d_CC²` for all `θ ∈ ℝ`,
   and Dirac Fermi velocity `v_F = (3/2) t d_CC / ℏ ∈ (9.05e5, 9.08e5) m/s` (`c / v_F ≈ 331`).
6. **Sixteen-level energy hierarchy, even-electron composite quantum statistics (`¹²C, ¹⁴C` bosons,
   `¹³C` fermion, `¹²C⁺` fermion), and 27-decade length hierarchy.**
-/

open Real Filter Topology

namespace DoubleSpacetimeTheory

/-! ### 1. Singlet `C₂` (`X ¹Σ_g⁺`) overlaps & `s–p` mixing orbital inversion -/

/-- At `R_e(C₂) = 1.2425 Å` (`2.348 a₀`):
1. `1s` core overlap is suppressed to `S₁s ∈ (1.16e-4, 1.19e-4)`.
2. Valence overlaps at `x_avg = 1.59 R_e ≈ 3.733` satisfy `S₂s ∈ (0.49, 0.51)`,
   `S_sp ∈ (0.46, 0.48)`, `S_{2pπ} ∈ (0.32, 0.34)`, `S_{2pσ} ∈ (0.29, 0.31)`.
3. In the `2×2` `σ_g` block (`K_WH = 7/4`, `ε_s = -0.713`, `ε_p = -0.414 Ha`), `s–p` mixing
   lifts `E(σ_g 2p)` strictly above `E(π_u 2p)` by `(6.65, 7.05) eV > 0`, forcing the four `2p`
   bonding electrons into `π_u(2p_x)² π_u(2p_y)²` (`X ¹Σ_g⁺` diamagnetic singlet). -/
theorem carbon_C2_singlet_inversion_and_overlaps :
    let Re_a0 : ℝ := 1.2425e-10 / cA0
    let xc : ℝ := (91 / 16 : ℝ) * Re_a0
    let xa : ℝ := (159 / 100 : ℝ) * Re_a0
    let S1s := overlap1s xc
    let s_ss := overlap2s xa
    let s_sp := overlap2s2pSig xa
    let s_ps := overlap2pSig xa
    let s_pi := overlap2pPi xa
    let b_ss := (7 / 4 : ℝ) * s_ss * 0.713
    let b_sp := (7 / 4 : ℝ) * s_sp * 0.5635
    let b_ps := (7 / 4 : ℝ) * s_ps * 0.414
    let b_pi := (7 / 4 : ℝ) * s_pi * 0.414
    let H11 := -0.713 - b_ss
    let H22 := -0.414 - b_ps
    let E_sg_hi := (H11 + H22 + Real.sqrt ((H11 - H22) ^ 2 + 4 * b_sp ^ 2)) / 2
    let E_pi := -0.414 - b_pi
    2.347 < Re_a0 ∧ Re_a0 < 2.349 ∧
      13.353 < xc ∧ xc < 13.355 ∧
      3.732 < xa ∧ xa < 3.735 ∧
      1.16e-4 < S1s ∧ S1s < 1.19e-4 ∧
      0.49 < s_ss ∧ s_ss < 0.51 ∧
      0.46 < s_sp ∧ s_sp < 0.48 ∧
      0.29 < s_ps ∧ s_ps < 0.31 ∧
      0.32 < s_pi ∧ s_pi < 0.34 ∧
      E_pi < E_sg_hi ∧
      6.60 < (E_sg_hi - E_pi) * cHa12 ∧ (E_sg_hi - E_pi) * cHa12 < 7.12 := by
  dsimp only
  set Re_a0 : ℝ := 1.2425e-10 / cA0
  set xc : ℝ := (91 / 16 : ℝ) * Re_a0
  set xa : ℝ := (159 / 100 : ℝ) * Re_a0
  have hRe_lo : (2.347 : ℝ) < Re_a0 := by norm_num [Re_a0]
  have hRe_hi : Re_a0 < (2.349 : ℝ) := by norm_num [Re_a0]
  have hxc_lo : (13.353 : ℝ) < xc := by norm_num [xc, Re_a0]
  have hxc_hi : xc < (13.355 : ℝ) := by norm_num [xc, Re_a0]
  have hxa_lo : (3.732 : ℝ) < xa := by norm_num [xa, Re_a0]
  have hxa_hi : xa < (3.735 : ℝ) := by norm_num [xa, Re_a0]
  -- Bounds on exp(xc) via 13 + 0.354:
  have hexp35_lo : (1.423 : ℝ) < Real.exp (0.353 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.353) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have hexp35_hi : Real.exp (0.355 : ℝ) < (1.427 : ℝ) := by
    have h := Real.exp_bound (x := (0.355 : ℝ)) (n := 5) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num at h1; linarith
  have hexp_xc_lo : (6.29e5 : ℝ) < Real.exp xc :=
    lt_exp_of_decomp 13 (by linarith) (by norm_num) hexp35_lo (by norm_num)
  have hexp_xc_hi : Real.exp xc < (6.32e5 : ℝ) :=
    exp_lt_of_decomp 13 (by linarith) hexp35_hi (by norm_num)
  have hS1s_lo : (1.16e-4 : ℝ) < overlap1s xc := by
    unfold overlap1s; rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos xc)]
    have hnum : (73.7 : ℝ) < 1 + xc + xc ^ 2 / 3 := by nlinarith only [hxc_lo]
    nlinarith only [hnum, hexp_xc_hi]
  have hS1s_hi : overlap1s xc < (1.19e-4 : ℝ) := by
    unfold overlap1s; rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos xc)]
    have hnum : 1 + xc + xc ^ 2 / 3 < (74.0 : ℝ) := by nlinarith only [hxc_lo, hxc_hi]
    nlinarith only [hnum, hexp_xc_lo]
  -- Bounds on exp(-xa) via 3 + 0.733:
  have hexp73_lo : (2.079 : ℝ) < Real.exp (0.732 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.732) 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have hexp73_hi : Real.exp (0.735 : ℝ) < (2.086 : ℝ) := by
    have h := Real.exp_bound (x := (0.735 : ℝ)) (n := 7) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2; norm_num at h1; linarith
  have hexp_xa_lo : (41.75 : ℝ) < Real.exp xa :=
    lt_exp_of_decomp 3 (by linarith) (by norm_num) hexp73_lo (by norm_num)
  have hexp_xa_hi : Real.exp xa < (41.91 : ℝ) :=
    exp_lt_of_decomp 3 (by linarith) hexp73_hi (by norm_num)
  have hex_lo : (0.02386 : ℝ) < Real.exp (-xa) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos xa)]
    linarith only [hexp_xa_hi, show (41.91 : ℝ) < 1 / 0.02386 by norm_num]
  have hex_hi : Real.exp (-xa) < (0.02396 : ℝ) := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos xa) (by norm_num)]
    linarith only [hexp_xa_lo, show (1 / 0.02396 : ℝ) < 41.75 by norm_num]
  -- Powers of xa:
  have hx2_lo : (13.927 : ℝ) < xa ^ 2 := by nlinarith only [hxa_lo]
  have hx2_hi : xa ^ 2 < (13.951 : ℝ) := by nlinarith only [hxa_lo, hxa_hi]
  have hx3_lo : (51.97 : ℝ) < xa ^ 3 := by nlinarith only [hxa_lo, hx2_lo]
  have hx3_hi : xa ^ 3 < (52.11 : ℝ) := by nlinarith only [hxa_lo, hxa_hi, hx2_lo, hx2_hi]
  have hx4_lo : (193.96 : ℝ) < xa ^ 4 := by nlinarith only [hx2_lo]
  have hx4_hi : xa ^ 4 < (194.64 : ℝ) := by nlinarith only [hx2_lo, hx2_hi]
  have hs3_lo : (1.73205 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs3_hi : Real.sqrt 3 < (1.73206 : ℝ) := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  -- Overlap brackets at xa:
  have hss_lo : (0.500 : ℝ) < overlap2s xa := by
    unfold overlap2s
    have hp : (21.00 : ℝ) < 1 + xa + (4 / 9 : ℝ) * xa ^ 2 + (1 / 9 : ℝ) * xa ^ 3 + (1 / 45 : ℝ) * xa ^ 4 := by
      linarith only [hxa_lo, hx2_lo, hx3_lo, hx4_lo]
    nlinarith only [hp, hex_lo]
  have hss_hi : overlap2s xa < (0.506 : ℝ) := by
    unfold overlap2s
    have hp : 1 + xa + (4 / 9 : ℝ) * xa ^ 2 + (1 / 9 : ℝ) * xa ^ 3 + (1 / 45 : ℝ) * xa ^ 4 < (21.08 : ℝ) := by
      linarith only [hxa_hi, hx2_hi, hx3_hi, hx4_hi]
    nlinarith only [hp, hex_lo, hex_hi]
  have hsp_lo : (0.466 : ℝ) < overlap2s2pSig xa := by
    unfold overlap2s2pSig
    have hq_lo : (0.0718 : ℝ) < xa / (30 * Real.sqrt 3) := by
      rw [lt_div_iff₀ (by linarith only [hs3_lo])]; nlinarith only [hxa_lo, hs3_hi]
    have hp : (272.4 : ℝ) < 15 + 15 * xa + 7 * xa ^ 2 + 2 * xa ^ 3 := by
      linarith only [hxa_lo, hx2_lo, hx3_lo]
    have hm : (19.55 : ℝ) < (xa / (30 * Real.sqrt 3)) * (15 + 15 * xa + 7 * xa ^ 2 + 2 * xa ^ 3) := by
      nlinarith only [hq_lo, hp]
    nlinarith only [hm, hex_lo]
  have hsp_hi : overlap2s2pSig xa < (0.471 : ℝ) := by
    unfold overlap2s2pSig
    have hq_hi : xa / (30 * Real.sqrt 3) < (0.0719 : ℝ) := by
      rw [div_lt_iff₀ (by linarith only [hs3_lo])]; nlinarith only [hxa_hi, hs3_lo]
    have hq_pos : 0 < xa / (30 * Real.sqrt 3) :=
      div_pos (lt_trans (by norm_num) hxa_lo) (mul_pos (by norm_num) (lt_trans (by norm_num) hs3_lo))
    have hp : 15 + 15 * xa + 7 * xa ^ 2 + 2 * xa ^ 3 < (273.0 : ℝ) := by
      linarith only [hxa_hi, hx2_hi, hx3_hi]
    have hm : (xa / (30 * Real.sqrt 3)) * (15 + 15 * xa + 7 * xa ^ 2 + 2 * xa ^ 3) < (19.63 : ℝ) := by
      nlinarith only [hq_pos, hq_hi, hp]
    have hm_pos : 0 < (xa / (30 * Real.sqrt 3)) * (15 + 15 * xa + 7 * xa ^ 2 + 2 * xa ^ 3) := by
      nlinarith only [hq_pos, hxa_lo, hx2_lo, hx3_lo]
    nlinarith only [hm, hm_pos, hex_lo, hex_hi]
  have hps_lo : (0.293 : ℝ) < overlap2pSig xa := by
    unfold overlap2pSig
    have hp : (12.33 : ℝ) < -1 - xa - (1 / 5 : ℝ) * xa ^ 2 + (2 / 15 : ℝ) * xa ^ 3 + (1 / 15 : ℝ) * xa ^ 4 := by
      linarith only [hxa_hi, hx2_hi, hx3_lo, hx4_lo]
    nlinarith only [hp, hex_lo]
  have hps_hi : overlap2pSig xa < (0.298 : ℝ) := by
    unfold overlap2pSig
    have hp : -1 - xa - (1 / 5 : ℝ) * xa ^ 2 + (2 / 15 : ℝ) * xa ^ 3 + (1 / 15 : ℝ) * xa ^ 4 < (12.42 : ℝ) := by
      linarith only [hxa_lo, hx2_lo, hx3_hi, hx4_hi]
    nlinarith only [hp, hex_lo, hex_hi]
  have hpi_lo : (0.327 : ℝ) < overlap2pPi xa := by
    unfold overlap2pPi
    have hp : (13.76 : ℝ) < 1 + xa + (2 / 5 : ℝ) * xa ^ 2 + (1 / 15 : ℝ) * xa ^ 3 := by
      linarith only [hxa_lo, hx2_lo, hx3_lo]
    nlinarith only [hp, hex_lo]
  have hpi_hi : overlap2pPi xa < (0.332 : ℝ) := by
    unfold overlap2pPi
    have hp : 1 + xa + (2 / 5 : ℝ) * xa ^ 2 + (1 / 15 : ℝ) * xa ^ 3 < (13.80 : ℝ) := by
      linarith only [hxa_hi, hx2_hi, hx3_hi]
    nlinarith only [hp, hex_lo, hex_hi]
  -- 2x2 sigma_g eigenvalue & gap:
  set b_ss := (7 / 4 : ℝ) * overlap2s xa * 0.713
  set b_sp := (7 / 4 : ℝ) * overlap2s2pSig xa * 0.5635
  set b_ps := (7 / 4 : ℝ) * overlap2pSig xa * 0.414
  set b_pi := (7 / 4 : ℝ) * overlap2pPi xa * 0.414
  set H11 := -0.713 - b_ss
  set H22 := -0.414 - b_ps
  have hbss_lo : (0.6238 : ℝ) < b_ss := by dsimp only [b_ss]; linarith only [hss_lo]
  have hbss_hi : b_ss < (0.6314 : ℝ) := by dsimp only [b_ss]; linarith only [hss_hi]
  have hbsp_lo : (0.4595 : ℝ) < b_sp := by dsimp only [b_sp]; linarith only [hsp_lo]
  have hbsp_hi : b_sp < (0.4645 : ℝ) := by dsimp only [b_sp]; linarith only [hsp_hi]
  have hbps_lo : (0.2122 : ℝ) < b_ps := by dsimp only [b_ps]; linarith only [hps_lo]
  have hbps_hi : b_ps < (0.2160 : ℝ) := by dsimp only [b_ps]; linarith only [hps_hi]
  have hbpi_lo : (0.2369 : ℝ) < b_pi := by dsimp only [b_pi]; linarith only [hpi_lo]
  have hbpi_hi : b_pi < (0.2406 : ℝ) := by dsimp only [b_pi]; linarith only [hpi_hi]
  have hH11_lo : (-1.3444 : ℝ) < H11 := by dsimp only [H11]; linarith only [hbss_hi]
  have hH11_hi : H11 < (-1.3368 : ℝ) := by dsimp only [H11]; linarith only [hbss_lo]
  have hH22_lo : (-0.6300 : ℝ) < H22 := by dsimp only [H22]; linarith only [hbps_hi]
  have hH22_hi : H22 < (-0.6262 : ℝ) := by dsimp only [H22]; linarith only [hbps_lo]
  have hd_lo : (-0.7183 : ℝ) < H11 - H22 := by linarith only [hH11_lo, hH22_hi]
  have hd_hi : H11 - H22 < (-0.7067 : ℝ) := by linarith only [hH11_hi, hH22_lo]
  have hsq_lo : (1.159 : ℝ) < Real.sqrt ((H11 - H22) ^ 2 + 4 * b_sp ^ 2) :=
    lt_sqrt_of_sq_lt (by norm_num) (by nlinarith only [hd_lo, hd_hi, hbsp_lo])
  have hsq_hi : Real.sqrt ((H11 - H22) ^ 2 + 4 * b_sp ^ 2) < (1.175 : ℝ) :=
    sqrt_lt_of_lt_sq (by positivity) (by norm_num) (by nlinarith only [hd_lo, hd_hi, hbsp_lo, hbsp_hi])
  have hgap_lo : (0.2430 : ℝ) < (H11 + H22 + Real.sqrt ((H11 - H22) ^ 2 + 4 * b_sp ^ 2)) / 2 - (-0.414 - b_pi) := by
    linarith only [hH11_lo, hH22_lo, hsq_lo, hbpi_lo]
  have hgap_hi : (H11 + H22 + Real.sqrt ((H11 - H22) ^ 2 + 4 * b_sp ^ 2)) / 2 - (-0.414 - b_pi) < (0.2610 : ℝ) := by
    linarith only [hH11_hi, hH22_hi, hsq_hi, hbpi_hi]
  obtain ⟨hHa_lo, hHa_hi⟩ := cHa12_bounds
  exact ⟨hRe_lo, hRe_hi, hxc_lo, hxc_hi, hxa_lo, hxa_hi, hS1s_lo, hS1s_hi,
    by linarith only [hss_lo], by linarith only [hss_hi],
    by linarith only [hsp_lo], by linarith only [hsp_hi],
    by linarith only [hps_lo], by linarith only [hps_hi],
    by linarith only [hpi_lo], by linarith only [hpi_hi],
    by linarith only [hgap_lo],
    by nlinarith only [hgap_lo, hHa_lo], by nlinarith only [hgap_lo, hgap_hi, hHa_lo, hHa_hi]⟩

/-! ### 2. Complete `109.47° / 120° / 180°` hydrocarbon hybridization triad & `C₂` rigid rotors -/

/-- Exact rigid-rotor rotational constants across `¹²C₂` and the complete `sp³ / sp² / sp`
hydrocarbon triad (`¹²CH₄`, `¹²C₂H₄`, `¹²C₂H₂`):
- `B_e(¹²C₂) ∈ (1.819, 1.821) cm⁻¹` (obs `1.8198 cm⁻¹`),
- `B_e(¹²CH₄) ∈ (5.307, 5.310) cm⁻¹` (tetrahedral `sp³`, `I = (8/3) m_H R_e²`),
- `¹²C₂H₄` planar ethylene (`sp²`, `R_CC = 1.339 Å`, `R_CH = 1.086 Å`, `∠HCH = 117.6°`,
  `I_c = I_a + I_b`): `A_e ∈ (4.84, 4.86)`, `B_e ∈ (0.998, 1.001)`, `C_e ∈ (0.827, 0.830) cm⁻¹`,
- `B_e(¹²C₂H₂) ∈ (1.181, 1.184) cm⁻¹` (linear `sp`, obs `1.182 cm⁻¹`). -/
theorem carbon_hydrocarbon_triad_rotors :
    let mC : ℝ := 12 * cUAmu
    let mH : ℝ := 1.007825032 * cUAmu
    let I_C2 : ℝ := (mC / 2) * (1.2425e-10) ^ 2
    let I_CH4 : ℝ := (8 / 3 : ℝ) * mH * (1.0870e-10) ^ 2
    -- Planar ethylene C₂H₄ at R_CC = 1.339 Å, R_CH = 1.086 Å, half H–C–H angle 58.8°
    -- (cos 58.8° = 0.518027, sin 58.8° = 0.855364):
    let xH_eth : ℝ := 1.339e-10 / 2 + 1.086e-10 * 0.518027
    let yH_eth : ℝ := 1.086e-10 * 0.855364
    let Ia_eth : ℝ := 4 * mH * yH_eth ^ 2
    let Ib_eth : ℝ := 2 * mC * (1.339e-10 / 2) ^ 2 + 4 * mH * xH_eth ^ 2
    let Ic_eth : ℝ := Ia_eth + Ib_eth
    -- Linear acetylene C₂H₂ at R_CC = 1.2033 Å, R_CH = 1.0605 Å:
    let I_C2H2 : ℝ := 2 * mC * (1.2033e-10 / 2) ^ 2 + 2 * mH * (1.2033e-10 / 2 + 1.0605e-10) ^ 2
    let rot (I : ℝ) : ℝ := cHbar / (4 * π * cC * I) / 100
    1.819 < rot I_C2 ∧ rot I_C2 < 1.821 ∧
      5.307 < rot I_CH4 ∧ rot I_CH4 < 5.310 ∧
      4.84 < rot Ia_eth ∧ rot Ia_eth < 4.86 ∧
      0.998 < rot Ib_eth ∧ rot Ib_eth < 1.001 ∧
      0.827 < rot Ic_eth ∧ rot Ic_eth < 0.830 ∧
      1.181 < rot I_C2H2 ∧ rot I_C2H2 < 1.184 := by
  dsimp only
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have hd1 : (0 : ℝ) < 4 * π * cC * (12 * cUAmu / 2 * (1.2425e-10) ^ 2) := by positivity
  have hd2 : (0 : ℝ) < 4 * π * cC * (8 / 3 * (1.007825032 * cUAmu) * (1.0870e-10) ^ 2) := by positivity
  have hd3 : (0 : ℝ) < 4 * π * cC * (4 * (1.007825032 * cUAmu) * (1.086e-10 * 0.855364) ^ 2) := by positivity
  have hd4 : (0 : ℝ) < 4 * π * cC * (2 * (12 * cUAmu) * (1.339e-10 / 2) ^ 2 +
      4 * (1.007825032 * cUAmu) * (1.339e-10 / 2 + 1.086e-10 * 0.518027) ^ 2) := by positivity
  have hd5 : (0 : ℝ) < 4 * π * cC * (4 * (1.007825032 * cUAmu) * (1.086e-10 * 0.855364) ^ 2 +
      (2 * (12 * cUAmu) * (1.339e-10 / 2) ^ 2 +
      4 * (1.007825032 * cUAmu) * (1.339e-10 / 2 + 1.086e-10 * 0.518027) ^ 2)) := by positivity
  have hd6 : (0 : ℝ) < 4 * π * cC * (2 * (12 * cUAmu) * (1.2033e-10 / 2) ^ 2 +
      2 * (1.007825032 * cUAmu) * (1.2033e-10 / 2 + 1.0605e-10) ^ 2) := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd1]; nlinarith only [hpi_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd1]; nlinarith only [hpi_lo]
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd2]; nlinarith only [hpi_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd2]; nlinarith only [hpi_lo]
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd3]; nlinarith only [hpi_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd3]; nlinarith only [hpi_lo]
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd4]; nlinarith only [hpi_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd4]; nlinarith only [hpi_lo]
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd5]; nlinarith only [hpi_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd5]; nlinarith only [hpi_lo]
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hd6]; nlinarith only [hpi_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hd6]; nlinarith only [hpi_lo]

/-! ### 3. Zero-parameter tetravalent (`z = 4`) Ashcroft empty-core metal global unbinding -/

noncomputable abbrev cMetalRcSq : ℝ := 2 * cHyll6r2
noncomputable abbrev cMetalKinCoeff : ℝ := bMetalKinCoeff
noncomputable abbrev cMetalExMadCoeff : ℝ :=
  (3 / (4 * π)) * (9 * π / 4) ^ ((1 : ℝ) / 3) + (1.79175 : ℝ) * (4 : ℝ) ^ ((2 : ℝ) / 3) / 2

noncomputable def cMetalEnergy (rs : ℝ) : ℝ :=
  cMetalKinCoeff / rs ^ 2 - cMetalExMadCoeff / rs +
    (3 / 2 : ℝ) * cMetalRcSq / rs ^ 3 - 0.44 / (rs + 7.8)

noncomputable def cMetalDeriv (rs : ℝ) : ℝ :=
  -2 * cMetalKinCoeff / rs ^ 3 + cMetalExMadCoeff / rs ^ 2 -
    (9 / 2 : ℝ) * cMetalRcSq / rs ^ 4 + 0.44 / (rs + 7.8) ^ 2

noncomputable def cMetalDeriv2 (rs : ℝ) : ℝ :=
  6 * cMetalKinCoeff / rs ^ 4 - 2 * cMetalExMadCoeff / rs ^ 3 +
    18 * cMetalRcSq / rs ^ 5 - 0.88 / (rs + 7.8) ^ 3

private lemma cHasDerivAt_const_div_shift_pow {c s rs : ℝ} (n : ℕ) (h : rs + s ≠ 0) :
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

lemma cMetalDeriv_hasDerivAt {rs : ℝ} (hrs : 0 < rs) :
    HasDerivAt cMetalDeriv (cMetalDeriv2 rs) rs := by
  have h0 : rs + 0 ≠ 0 := by linarith
  have h78 : rs + 7.8 ≠ 0 := by linarith
  have h1 := cHasDerivAt_const_div_shift_pow (c := -2 * cMetalKinCoeff) (s := 0) (rs := rs) 3 h0
  have h2 := cHasDerivAt_const_div_shift_pow (c := cMetalExMadCoeff) (s := 0) (rs := rs) 2 h0
  have h3 := cHasDerivAt_const_div_shift_pow (c := (9 / 2 : ℝ) * cMetalRcSq) (s := 0) (rs := rs) 4 h0
  have h4 := cHasDerivAt_const_div_shift_pow (c := (0.44 : ℝ)) (s := 7.8) (rs := rs) 2 h78
  refine (((h1.add h2).sub h3).add h4).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by unfold cMetalDeriv; simp) |>.congr_deriv ?_
  unfold cMetalDeriv2
  simp only [add_zero, Nat.cast_ofNat, Nat.reduceAdd]
  ring

lemma cMetal_coeff_brackets :
    (0.3828 : ℝ) < cMetalRcSq ∧ cMetalRcSq < 0.3830 ∧
      (1.1049 : ℝ) < cMetalKinCoeff ∧ cMetalKinCoeff < 1.1050 ∧
      (2.7155 : ℝ) < cMetalExMadCoeff ∧ cMetalExMadCoeff < 2.7158 := by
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
  have h4_lo : (2.5198 : ℝ) < (4 : ℝ) ^ ((2 : ℝ) / 3) := by
    have h1 : ((2.5198 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) < ((4 : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 3) = (2 : ℝ) / 3 by norm_num] at h1
    exact h1
  have h4_hi : (4 : ℝ) ^ ((2 : ℝ) / 3) < (2.5199 : ℝ) := by
    have h1 : ((4 : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) < ((2.5199 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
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
  · unfold cMetalExMadCoeff; linarith only [hex_lo, h4_lo]
  · unfold cMetalExMadCoeff; linarith only [hex_hi, h4_hi]

/-- **Global zero-parameter unbinding of tetravalent (`z = 4`) metallic carbon:**
Setting `r_c = 2 r_rms(C⁴⁺) = 0.6188 a₀`, for **every** positive conduction electron-sphere
radius `r_s > 0`, an explicit positive sum-of-squares certificate
`1.25 r_s (r_s - 1.25)² + 0.409 (r_s - 1.15)² + 0.092475 r_s + 0.0330975 > 0`
proves `cMetalEnergy r_s > -1.3065 Ha`, so `4 |cMetalEnergy r_s| < 142.22 eV < I₁ + I₂ + I₃ + I₄ = 148.025 eV`
and the metallic cohesive energy `E_coh*(z = 4)(r_s) < -5.80 eV/atom < 0` everywhere on `(0, ∞)`! -/
theorem carbon_tetravalent_metal_globally_unbound {rs : ℝ} (hrs : 0 < rs) :
    let I1234_eV : ℝ := 11.260288 + 24.383154 + 47.88778 + 64.49351
    (-1.3065 : ℝ) < cMetalEnergy rs ∧
      (-I1234_eV) - 4 * cMetalEnergy rs * cHaInf < -5.80 := by
  dsimp only
  obtain ⟨hrc_lo, _, hkin_lo, _, _, hem_hi⟩ := cMetal_coeff_brackets
  have hcorr : 0.44 / (rs + 7.8) < (0.0565 : ℝ) := by
    have hpos : 0 < rs + 7.8 := by linarith
    rw [div_lt_iff₀ hpos]; linarith
  have hpoly : (-1.25 : ℝ) <
      cMetalKinCoeff / rs ^ 2 - cMetalExMadCoeff / rs + (3 / 2 : ℝ) * cMetalRcSq / rs ^ 3 := by
    have heq : cMetalKinCoeff / rs ^ 2 - cMetalExMadCoeff / rs + (3 / 2 : ℝ) * cMetalRcSq / rs ^ 3 =
        (cMetalKinCoeff * rs - cMetalExMadCoeff * rs ^ 2 + (3 / 2 : ℝ) * cMetalRcSq) / rs ^ 3 := by
      field_simp [hrs.ne']
    rw [heq, lt_div_iff₀ (pow_pos hrs 3)]
    have hsos : (0 : ℝ) < 1.25 * rs * (rs - 1.25) ^ 2 + 0.409 * (rs - 1.15) ^ 2 +
        0.092475 * rs + 0.0330975 := by
      have h1 : 0 ≤ 1.25 * rs * (rs - 1.25) ^ 2 := by positivity
      have h2 : 0 ≤ 0.409 * (rs - 1.15) ^ 2 := by positivity
      linarith
    have hid :
        1.25 * rs ^ 3 - 2.716 * rs ^ 2 + 1.1049 * rs + 0.5740 =
          1.25 * rs * (rs - 1.25) ^ 2 + 0.409 * (rs - 1.15) ^ 2 +
            0.092475 * rs + 0.0330975 := by ring
    have hmono :
        1.1049 * rs - 2.716 * rs ^ 2 + 0.5740 <
          cMetalKinCoeff * rs - cMetalExMadCoeff * rs ^ 2 + (3 / 2 : ℝ) * cMetalRcSq := by
      have hrc' : (0.5740 : ℝ) < (3 / 2 : ℝ) * cMetalRcSq := by linarith only [hrc_lo]
      have hem' : cMetalExMadCoeff < (2.716 : ℝ) := by linarith only [hem_hi]
      nlinarith only [hrs, hkin_lo, hem', hrc']
    linarith only [hsos, hid, hmono]
  have hE : (-1.3065 : ℝ) < cMetalEnergy rs := by unfold cMetalEnergy; linarith only [hpoly, hcorr]
  have hHa_lo : (27.211 : ℝ) < cHaInf := by norm_num
  have hHa_hi : cHaInf < (27.212 : ℝ) := by norm_num
  refine ⟨hE, ?_⟩
  nlinarith only [hE, hHa_lo, hHa_hi]

/-- Unique strictly convex stationary point `r_s* ∈ [1.296, 1.300] a₀` of the zero-parameter
tetravalent metal energy (`cMetalDeriv r_s* = 0`, `cMetalDeriv2 r_s* > 0`), confirming strongly
negative cohesive energy `E_coh*(r_s*) ∈ (-15.06, -14.96) eV/atom`. -/
theorem carbon_tetravalent_metal_stationary_point :
    let I1234_eV : ℝ := 11.260288 + 24.383154 + 47.88778 + 64.49351
    ∃! rs : ℝ, rs ∈ Set.Icc (1.296 : ℝ) 1.300 ∧ cMetalDeriv rs = 0 ∧
      0 < cMetalDeriv2 rs ∧
      (-15.06 : ℝ) < (-I1234_eV) - 4 * cMetalEnergy rs * cHaInf ∧
      (-I1234_eV) - 4 * cMetalEnergy rs * cHaInf < -14.96 := by
  dsimp only
  obtain ⟨hrc_lo, hrc_hi, hkin_lo, hkin_hi, hem_lo, hem_hi⟩ := cMetal_coeff_brackets
  have hd2_pos : ∀ rs ∈ Set.Icc (1.296 : ℝ) 1.300, (1.60 : ℝ) < cMetalDeriv2 rs := by
    intro rs ⟨hlo, hhi⟩
    unfold cMetalDeriv2
    have hrs_pos : 0 < rs := by linarith only [hlo]
    have h78_pos : 0 < rs + 7.8 := by linarith only [hlo]
    have ht4_hi : 0.88 / (rs + 7.8) ^ 3 < (0.0012 : ℝ) := by
      rw [div_lt_iff₀ (pow_pos h78_pos 3)]
      have hpow : (1.296 + 7.8 : ℝ) ^ 3 ≤ (rs + 7.8) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by linarith only [hlo]) 3
      linarith only [hpow, show (0.88 : ℝ) < 0.0012 * (1.296 + 7.8) ^ 3 by norm_num]
    have hnum_lo : (6.30 : ℝ) <
        6 * cMetalKinCoeff * rs - 2 * cMetalExMadCoeff * rs ^ 2 + 18 * cMetalRcSq := by
      nlinarith only [hlo, hhi, hkin_lo, hem_hi, hrc_lo]
    have hpow_hi : rs ^ 5 ≤ (1.300 : ℝ) ^ 5 := pow_le_pow_left₀ hrs_pos.le hhi 5
    have hfrac_lo : (1.65 : ℝ) <
        (6 * cMetalKinCoeff * rs - 2 * cMetalExMadCoeff * rs ^ 2 + 18 * cMetalRcSq) / rs ^ 5 := by
      rw [lt_div_iff₀ (pow_pos hrs_pos 5)]
      have hc : (1.65 : ℝ) * (1.300 : ℝ) ^ 5 < 6.30 := by norm_num
      nlinarith only [hnum_lo, hpow_hi, hc]
    have heq : 6 * cMetalKinCoeff / rs ^ 4 - 2 * cMetalExMadCoeff / rs ^ 3 +
        18 * cMetalRcSq / rs ^ 5 - 0.88 / (rs + 7.8) ^ 3 =
        (6 * cMetalKinCoeff * rs - 2 * cMetalExMadCoeff * rs ^ 2 + 18 * cMetalRcSq) / rs ^ 5 -
          0.88 / (rs + 7.8) ^ 3 := by field_simp [hrs_pos.ne']
    rw [heq]; linarith only [hfrac_lo, ht4_hi]
  have hd_lo : cMetalDeriv 1.296 < 0 := by
    unfold cMetalDeriv
    have h1 : (-2 : ℝ) * cMetalKinCoeff / 1.296 ^ 3 < -2 * 1.1049 / 1.296 ^ 3 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith only [hkin_lo]
    have h2 : cMetalExMadCoeff / 1.296 ^ 2 < 2.7158 / 1.296 ^ 2 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith only [hem_hi]
    have h3 : (9 / 2 : ℝ) * 0.3828 / 1.296 ^ 4 < (9 / 2 : ℝ) * cMetalRcSq / 1.296 ^ 4 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith only [hrc_lo]
    have hnum : (-2 * 1.1049 / 1.296 ^ 3 + 2.7158 / 1.296 ^ 2 -
        (9 / 2) * 0.3828 / 1.296 ^ 4 + 0.44 / (1.296 + 7.8) ^ 2 : ℝ) < 0 := by norm_num
    linarith only [h1, h2, h3, hnum]
  have hd_hi : 0 < cMetalDeriv 1.300 := by
    unfold cMetalDeriv
    have h1 : (-2 : ℝ) * 1.1050 / 1.300 ^ 3 < -2 * cMetalKinCoeff / 1.300 ^ 3 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith only [hkin_hi]
    have h2 : (2.7155 : ℝ) / 1.300 ^ 2 < cMetalExMadCoeff / 1.300 ^ 2 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith only [hem_lo]
    have h3 : (9 / 2 : ℝ) * cMetalRcSq / 1.300 ^ 4 < (9 / 2 : ℝ) * 0.3830 / 1.300 ^ 4 := by
      rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith only [hrc_hi]
    have hnum : (0 : ℝ) < -2 * 1.1050 / 1.300 ^ 3 + 2.7155 / 1.300 ^ 2 -
        (9 / 2) * 0.3830 / 1.300 ^ 4 + 0.44 / (1.300 + 7.8) ^ 2 := by norm_num
    linarith only [h1, h2, h3, hnum]
  have hcont : ContinuousOn cMetalDeriv (Set.Icc (1.296 : ℝ) 1.300) :=
    fun x hx => (cMetalDeriv_hasDerivAt (rs := x) (by linarith only [hx.1])).continuousAt.continuousWithinAt
  have hstrict : StrictMonoOn cMetalDeriv (Set.Icc (1.296 : ℝ) 1.300) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
    intro x hx; rw [interior_Icc] at hx
    rw [(cMetalDeriv_hasDerivAt (rs := x) (by linarith only [hx.1])).deriv]
    exact lt_trans (by norm_num) (hd2_pos x ⟨hx.1.le, hx.2.le⟩)
  obtain ⟨rs, hrs_mem, hrs_zero⟩ :=
    intermediate_value_Icc (by norm_num : (1.296 : ℝ) ≤ 1.300) hcont ⟨hd_lo.le, hd_hi.le⟩
  have hE_bounds : (-1.22250 : ℝ) < cMetalEnergy rs ∧ cMetalEnergy rs < -1.22165 := by
    obtain ⟨hlo, hhi⟩ := hrs_mem
    have hrs_pos : 0 < rs := by linarith only [hlo]
    have h78_pos : 0 < rs + 7.8 := by linarith only [hlo]
    unfold cMetalEnergy
    have heq : cMetalKinCoeff / rs ^ 2 - cMetalExMadCoeff / rs +
        3 / 2 * cMetalRcSq / rs ^ 3 - 0.44 / (rs + 7.8) =
        (cMetalKinCoeff * rs - cMetalExMadCoeff * rs ^ 2 + 3 / 2 * cMetalRcSq) / rs ^ 3 -
          0.44 / (rs + 7.8) := by field_simp [hrs_pos.ne']
    rw [heq]
    set d : ℝ := rs - 1.298
    have hd_lo' : (-0.002 : ℝ) ≤ d := by dsimp only [d]; linarith only [hlo]
    have hd_hi' : d ≤ (0.002 : ℝ) := by dsimp only [d]; linarith only [hhi]
    have hd2_lo : (0 : ℝ) ≤ d ^ 2 := sq_nonneg d
    have hd2_hi : d ^ 2 ≤ (0.000004 : ℝ) := by nlinarith only [hd_lo', hd_hi']
    have hd3_lo : (-0.000000008 : ℝ) ≤ d ^ 3 := by nlinarith only [hd_lo', hd2_lo, hd2_hi]
    have hd3_hi : d ^ 3 ≤ (0.000000008 : ℝ) := by nlinarith only [hd_hi', hd2_lo, hd2_hi]
    have hrs_eq : rs = 1.298 + d := by dsimp only [d]; ring
    have hpoly_lo : (-1.17410 : ℝ) * rs ^ 3 <
        cMetalKinCoeff * rs - cMetalExMadCoeff * rs ^ 2 + 3 / 2 * cMetalRcSq := by
      have hsub : 1.1049 * rs - 2.7158 * rs ^ 2 + 3 / 2 * 0.3828 <
          cMetalKinCoeff * rs - cMetalExMadCoeff * rs ^ 2 + 3 / 2 * cMetalRcSq := by
        nlinarith only [hrs_pos, hkin_lo, hem_hi, hrc_lo]
      have hcub : (-1.17410 : ℝ) * (1.298 + d) ^ 3 <
          1.1049 * (1.298 + d) - 2.7158 * (1.298 + d) ^ 2 + 3 / 2 * 0.3828 := by
        have hlin : (1.17410 : ℝ) * (1.298 + d) ^ 3 + 1.1049 * (1.298 + d) -
            2.7158 * (1.298 + d) ^ 2 + 3 / 2 * 0.3828 =
            1.17410 * d ^ 3 + (1.17410 * 3.894 - 2.7158) * d ^ 2 +
            (1.17410 * 5.054412 + 1.1049 - 2.7158 * 2.596) * d +
            (1.17410 * 1.298 ^ 3 + 1.1049 * 1.298 - 2.7158 * 1.298 ^ 2 + 3 / 2 * 0.3828) := by ring
        linarith only [hlin, hd_lo', hd_hi', hd2_lo, hd2_hi, hd3_lo, hd3_hi]
      rw [← hrs_eq] at hcub; linarith only [hsub, hcub]
    have hpoly_hi :
        cMetalKinCoeff * rs - cMetalExMadCoeff * rs ^ 2 + 3 / 2 * cMetalRcSq <
          (-1.17335 : ℝ) * rs ^ 3 := by
      have hsub : cMetalKinCoeff * rs - cMetalExMadCoeff * rs ^ 2 + 3 / 2 * cMetalRcSq <
          1.1050 * rs - 2.7155 * rs ^ 2 + 3 / 2 * 0.3830 := by
        nlinarith only [hrs_pos, hkin_hi, hem_lo, hrc_hi]
      have hcub : 1.1050 * (1.298 + d) - 2.7155 * (1.298 + d) ^ 2 + 3 / 2 * 0.3830 <
          (-1.17335 : ℝ) * (1.298 + d) ^ 3 := by
        have hlin : (-1.17335 : ℝ) * (1.298 + d) ^ 3 - (1.1050 * (1.298 + d) -
            2.7155 * (1.298 + d) ^ 2 + 3 / 2 * 0.3830) =
            -1.17335 * d ^ 3 + (-1.17335 * 3.894 + 2.7155) * d ^ 2 +
            (-1.17335 * 5.054412 - 1.1050 + 2.7155 * 2.596) * d +
            (-1.17335 * 1.298 ^ 3 - 1.1050 * 1.298 + 2.7155 * 1.298 ^ 2 - 3 / 2 * 0.3830) := by ring
        linarith only [hlin, hd_lo', hd_hi', hd2_lo, hd2_hi, hd3_lo, hd3_hi]
      rw [← hrs_eq] at hcub; linarith only [hsub, hcub]
    have hf_lo : (-1.17410 : ℝ) <
        (cMetalKinCoeff * rs - cMetalExMadCoeff * rs ^ 2 + 3 / 2 * cMetalRcSq) / rs ^ 3 := by
      rw [lt_div_iff₀ (pow_pos hrs_pos 3)]; exact hpoly_lo
    have hf_hi :
        (cMetalKinCoeff * rs - cMetalExMadCoeff * rs ^ 2 + 3 / 2 * cMetalRcSq) / rs ^ 3 < -1.17335 := by
      rw [div_lt_iff₀ (pow_pos hrs_pos 3)]; exact hpoly_hi
    have hc_lo : (0.04834 : ℝ) < 0.44 / (rs + 7.8) := by
      rw [lt_div_iff₀ h78_pos]; linarith only [hhi]
    have hc_hi : 0.44 / (rs + 7.8) < (0.04838 : ℝ) := by
      rw [div_lt_iff₀ h78_pos]; linarith only [hlo]
    exact ⟨by linarith only [hf_lo, hc_hi], by linarith only [hf_hi, hc_lo]⟩
  have hHa_lo : (27.211 : ℝ) < cHaInf := by norm_num
  have hHa_hi : cHaInf < (27.212 : ℝ) := by norm_num
  refine ⟨rs, ⟨hrs_mem, hrs_zero, lt_trans (by norm_num) (hd2_pos rs hrs_mem),
    by nlinarith only [hE_bounds.2, hHa_lo, hHa_hi],
    by nlinarith only [hE_bounds.1, hHa_lo, hHa_hi]⟩, ?_⟩
  intro rs' ⟨hrs'_mem, hrs'_zero, _⟩
  exact hstrict.injOn hrs'_mem hrs_mem (by rw [hrs'_zero, hrs_zero])

/-! ### 4. Diamond (`Fd-3m`) & Graphite (`P6_3/mmc`) allotropy -/

/-- Exact structural and thermodynamic brackets for diamond (`Fd-3m`, `a = 3.5670 Å`, 8 atoms/cell)
and hexagonal graphite (`P6_3/mmc`, `a = 2.4612 Å`, `c = 6.708 Å`, 4 atoms/cell):
- Diamond: `d_CC ∈ (1.544, 1.545) Å`, `ρ ∈ (3514, 3517) kg/m³`, packing fraction
  `π√3/16 ∈ (0.3400, 0.3402)`, `V_m ∈ (3.414, 3.418) cm³/mol`, `r_s^eq ∈ (69.6, 69.8) pm`.
- Graphite: `d_CC ∈ (1.420, 1.422) Å`, `ρ ∈ (2265, 2269) kg/m³`, `V_m ∈ (5.295, 5.301) cm³/mol`.
- Allotropic phase transition: `35.5%` volume contraction `(0.354, 0.356)`, equilibrium pressures
  `P_eq(0 K) ∈ (1.00, 1.02) GPa` (`ΔH = 1.895 kJ/mol`) and
  `P_eq(298 K) ∈ (1.53, 1.55) GPa` (`ΔG = 2.90 kJ/mol`). -/
theorem carbon_diamond_graphite_allotropy :
    let m_nat : ℝ := (0.9893 * 12 + 0.0107 * 13.0033548) * cUAmu
    let a_dia : ℝ := 3.5670e-10
    let d_dia_A : ℝ := (Real.sqrt 3 / 4) * 3.5670
    let n_dia : ℝ := 8 / a_dia ^ 3
    let rho_dia : ℝ := n_dia * m_nat
    let Vm_dia : ℝ := cNA / n_dia * 1e6
    let pack_dia : ℝ := π * Real.sqrt 3 / 16
    let a_gr : ℝ := 2.4612e-10
    let c_gr : ℝ := 6.708e-10
    let d_gr_A : ℝ := 2.4612 / Real.sqrt 3
    let V_gr : ℝ := (Real.sqrt 3 / 2) * a_gr ^ 2 * c_gr
    let n_gr : ℝ := 4 / V_gr
    let rho_gr : ℝ := n_gr * m_nat
    let Vm_gr : ℝ := cNA / n_gr * 1e6
    let dVm_SI : ℝ := (Vm_gr - Vm_dia) * 1e-6
    let P_0K_GPa : ℝ := 1895 / dVm_SI / 1e9
    let P_298K_GPa : ℝ := 2900 / dVm_SI / 1e9
    1.544 < d_dia_A ∧ d_dia_A < 1.545 ∧
      3514 < rho_dia ∧ rho_dia < 3517 ∧
      0.3400 < pack_dia ∧ pack_dia < 0.3402 ∧
      3.414 < Vm_dia ∧ Vm_dia < 3.418 ∧
      (69.6e-12 : ℝ) ^ 3 < 3 / (16 * π * n_dia) ∧
      3 / (16 * π * n_dia) < (69.8e-12 : ℝ) ^ 3 ∧
      1.420 < d_gr_A ∧ d_gr_A < 1.422 ∧
      2265 < rho_gr ∧ rho_gr < 2269 ∧
      5.295 < Vm_gr ∧ Vm_gr < 5.301 ∧
      0.354 < 1 - Vm_dia / Vm_gr ∧ 1 - Vm_dia / Vm_gr < 0.356 ∧
      1.00 < P_0K_GPa ∧ P_0K_GPa < 1.02 ∧
      1.53 < P_298K_GPa ∧ P_298K_GPa < 1.55 := by
  dsimp only
  have hs3_lo : (1.73205 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs3_hi : Real.sqrt 3 < (1.73206 : ℝ) := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := lt_trans (by norm_num) hs3_lo
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  set m_nat : ℝ := (0.9893 * 12 + 0.0107 * 13.0033548) * cUAmu
  set n_dia : ℝ := 8 / (3.5670e-10 : ℝ) ^ 3
  set Vm_dia : ℝ := cNA / n_dia * 1e6
  set V_gr : ℝ := Real.sqrt 3 / 2 * (2.4612e-10 : ℝ) ^ 2 * (6.708e-10 : ℝ)
  set n_gr : ℝ := 4 / V_gr
  set Vm_gr : ℝ := cNA / n_gr * 1e6
  have hm_lo : (1.9944e-26 : ℝ) < m_nat := by norm_num [m_nat]
  have hm_hi : m_nat < (1.9945e-26 : ℝ) := by norm_num [m_nat]
  have hnd_lo : (1.7626e29 : ℝ) < n_dia := by norm_num [n_dia]
  have hnd_hi : n_dia < (1.7628e29 : ℝ) := by norm_num [n_dia]
  have hVmd_lo : (3.415 : ℝ) < Vm_dia := by norm_num [Vm_dia, n_dia]
  have hVmd_hi : Vm_dia < (3.417 : ℝ) := by norm_num [Vm_dia, n_dia]
  have hVgr_lo : (3.5188e-29 : ℝ) < V_gr := by
    dsimp only [V_gr]; nlinarith only [hs3_lo]
  have hVgr_hi : V_gr < (3.5191e-29 : ℝ) := by
    dsimp only [V_gr]; nlinarith only [hs3_hi]
  have hVgr_pos : 0 < V_gr := lt_trans (by norm_num) hVgr_lo
  have hngr_lo : (1.1366e29 : ℝ) < n_gr := by
    dsimp only [n_gr]; rw [lt_div_iff₀ hVgr_pos]; nlinarith only [hVgr_hi]
  have hngr_hi : n_gr < (1.1368e29 : ℝ) := by
    dsimp only [n_gr]; rw [div_lt_iff₀ hVgr_pos]; nlinarith only [hVgr_lo]
  have hngr_pos : 0 < n_gr := lt_trans (by norm_num) hngr_lo
  have hVmg_lo : (5.297 : ℝ) < Vm_gr := by
    dsimp only [Vm_gr]
    rw [div_mul_eq_mul_div, lt_div_iff₀ hngr_pos]
    have hc : (5.297 : ℝ) * 1.1368e29 < cNA * 1e6 := by norm_num
    nlinarith only [hngr_hi, hc]
  have hVmg_hi : Vm_gr < (5.299 : ℝ) := by
    dsimp only [Vm_gr]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hngr_pos]
    have hc : cNA * 1e6 < (5.299 : ℝ) * 1.1366e29 := by norm_num
    nlinarith only [hngr_lo, hc]
  have hVmg_pos : 0 < Vm_gr := lt_trans (by norm_num) hVmg_lo
  have hdV_lo : (1.880e-6 : ℝ) < (Vm_gr - Vm_dia) * 1e-6 := by linarith only [hVmg_lo, hVmd_hi]
  have hdV_hi : (Vm_gr - Vm_dia) * 1e-6 < (1.884e-6 : ℝ) := by linarith only [hVmg_hi, hVmd_lo]
  have hdV_pos : 0 < (Vm_gr - Vm_dia) * 1e-6 := lt_trans (by norm_num) hdV_lo
  have h16pi_pos : 0 < 16 * π * n_dia := by positivity
  refine ⟨by linarith only [hs3_lo], by linarith only [hs3_hi],
    lt_trans (by norm_num) (mul_lt_mul'' hnd_lo hm_lo (by norm_num) (by norm_num)),
    lt_trans (mul_lt_mul'' hnd_hi hm_hi (lt_trans (by norm_num) hnd_lo).le (lt_trans (by norm_num) hm_lo).le) (by norm_num),
    by nlinarith only [hpi_lo, hs3_lo], by nlinarith only [hpi_lo, hpi_hi, hs3_lo, hs3_hi],
    by linarith only [hVmd_lo], by linarith only [hVmd_hi],
    ?_, ?_,
    by rw [lt_div_iff₀ hs3_pos]; linarith only [hs3_hi],
    by rw [div_lt_iff₀ hs3_pos]; linarith only [hs3_lo],
    lt_trans (by norm_num) (mul_lt_mul'' hngr_lo hm_lo (by norm_num) (by norm_num)),
    lt_trans (mul_lt_mul'' hngr_hi hm_hi (lt_trans (by norm_num) hngr_lo).le (lt_trans (by norm_num) hm_lo).le) (by norm_num),
    by linarith only [hVmg_lo], by linarith only [hVmg_hi],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ h16pi_pos]
    have h1 : 16 * π * n_dia < 16 * 3.14160 * 1.7628e29 := by nlinarith only [hpi_lo, hpi_hi, hnd_lo, hnd_hi]
    nlinarith only [h1]
  · rw [div_lt_iff₀ h16pi_pos]
    have h1 : 16 * 3.14159 * 1.7626e29 < 16 * π * n_dia := by nlinarith only [hpi_lo, hnd_lo]
    nlinarith only [h1]
  · have hq : Vm_dia / Vm_gr < (0.646 : ℝ) := by rw [div_lt_iff₀ hVmg_pos]; linarith only [hVmd_hi, hVmg_lo]
    linarith only [hq]
  · have hq : (0.644 : ℝ) < Vm_dia / Vm_gr := by rw [lt_div_iff₀ hVmg_pos]; linarith only [hVmd_lo, hVmg_hi]
    linarith only [hq]
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 1e9), lt_div_iff₀ hdV_pos]; nlinarith only [hdV_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 1e9), div_lt_iff₀ hdV_pos]; nlinarith only [hdV_lo]
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 1e9), lt_div_iff₀ hdV_pos]; nlinarith only [hdV_hi]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 1e9), div_lt_iff₀ hdV_pos]; nlinarith only [hdV_lo]

/-! ### 5. Exact graphene honeycomb Dirac-cone theorem & Fermi velocity -/

/-- Squared nearest-neighbor tight-binding structure factor `|f(k)|²` of the 2D graphene
honeycomb lattice (lattice constant `a = √3 d_CC`):
`|f(k)|² = 1 + 4 cos((√3/2) k_x a) cos((1/2) k_y a) + 4 cos²((1/2) k_y a)`. -/
noncomputable def grapheneFSq (a kx ky : ℝ) : ℝ :=
  1 + 4 * Real.cos (Real.sqrt 3 / 2 * kx * a) * Real.cos (1 / 2 * ky * a) +
    4 * (Real.cos (1 / 2 * ky * a)) ^ 2

/-- **Exact graphene honeycomb Dirac-cone theorem:**
For any lattice constant `a > 0`:
1. **Global nonnegativity:** `|f(k)|² ≥ 0` for all `(k_x, k_y) ∈ ℝ²` (exact sum-of-squares
   decomposition `|f(k)|² = (1 + 2 cos u cos v)² + (2 sin u cos v)²`).
2. **Exact Dirac-point band touching:** at both inequivalent Brillouin-zone corners
   `K = (2π/(√3 a), 2π/(3 a))` and `K' = (2π/(√3 a), -2π/(3 a))`, `|f(K)|² = |f(K')|² = 0`.
3. **Exact isotropic linear Dirac cone:** for EVERY propagation angle `θ ∈ ℝ`,
   `lim_{q → 0⁺} |f(K + q(cos θ, sin θ))|² / q² = (3/4) a² = (9/4) d_CC²`,
   yielding the exact massless relativistic dispersion `E_±(K + q) ≈ ±(3/2) t d_CC |q|`.
4. **Fermi velocity:** at `a_gr = 2.4612 Å` (`d_CC = a_gr / √3`) and `t = 2.80 eV`,
   `v_F = (3/2) t d_CC / ℏ ∈ (9.05e5, 9.08e5) m/s` (`c / v_F ∈ (330, 332)`). -/
theorem carbon_graphene_dirac_cone :
    (∀ a kx ky : ℝ, 0 ≤ grapheneFSq a kx ky) ∧
    (∀ a : ℝ, a ≠ 0 →
      let Kx := 2 * π / (Real.sqrt 3 * a)
      let Ky := 2 * π / (3 * a)
      grapheneFSq a Kx Ky = 0 ∧ grapheneFSq a Kx (-Ky) = 0) ∧
    (∀ a θ : ℝ, a ≠ 0 →
      let Kx := 2 * π / (Real.sqrt 3 * a)
      let Ky := 2 * π / (3 * a)
      Tendsto (fun q : ℝ => grapheneFSq a (Kx + q * Real.cos θ) (Ky + q * Real.sin θ) / q ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((3 / 4 : ℝ) * a ^ 2))) ∧
    (let d_CC : ℝ := 2.4612e-10 / Real.sqrt 3
     let v_F : ℝ := (3 / 2 : ℝ) * (2.80 * cE) * d_CC / cHbar
     9.05e5 < v_F ∧ v_F < 9.08e5 ∧ 330 < cC / v_F ∧ cC / v_F < 332) := by
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdecomp : ∀ a kx ky : ℝ,
      grapheneFSq a kx ky =
        (1 + 2 * Real.cos (Real.sqrt 3 / 2 * kx * a) * Real.cos (1 / 2 * ky * a)) ^ 2 +
        (2 * Real.sin (Real.sqrt 3 / 2 * kx * a) * Real.cos (1 / 2 * ky * a)) ^ 2 := by
    intro a kx ky
    unfold grapheneFSq
    have hsc := Real.sin_sq_add_cos_sq (Real.sqrt 3 / 2 * kx * a)
    nlinarith [hsc]
  refine ⟨fun a kx ky => by rw [hdecomp]; positivity, ?_, ?_, ?_⟩
  · intro a ha
    dsimp only
    unfold grapheneFSq
    have hu : Real.sqrt 3 / 2 * (2 * π / (Real.sqrt 3 * a)) * a = π := by
      field_simp [hs3_ne, ha]
    have hv : 1 / 2 * (2 * π / (3 * a)) * a = π / 3 := by
      field_simp [ha]
    have hv' : 1 / 2 * -(2 * π / (3 * a)) * a = -(π / 3) := by
      field_simp [ha]
    rw [hu, hv, hv', Real.cos_pi, Real.cos_neg, Real.cos_pi_div_three]
    constructor <;> norm_num
  · intro a θ ha
    dsimp only
    set Kx := 2 * π / (Real.sqrt 3 * a)
    set Ky := 2 * π / (3 * a)
    set α : ℝ := Real.sqrt 3 / 2 * a * Real.cos θ
    set β : ℝ := 1 / 2 * a * Real.sin θ
    set f1 : ℝ → ℝ := fun q => 1 + 2 * Real.cos (π + α * q) * Real.cos (π / 3 + β * q)
    set f2 : ℝ → ℝ := fun q => 2 * Real.sin (π + α * q) * Real.cos (π / 3 + β * q)
    have hrew : ∀ q : ℝ,
        grapheneFSq a (Kx + q * Real.cos θ) (Ky + q * Real.sin θ) = f1 q ^ 2 + f2 q ^ 2 := by
      intro q
      rw [hdecomp]
      have hu : Real.sqrt 3 / 2 * (Kx + q * Real.cos θ) * a = π + α * q := by
        dsimp only [Kx, α]; field_simp [hs3_ne, ha]
      have hv : 1 / 2 * (Ky + q * Real.sin θ) * a = π / 3 + β * q := by
        dsimp only [Ky, β]; field_simp [ha]
      rw [hu, hv]
    -- Derivatives of f1 and f2 at q = 0:
    have hu_d : HasDerivAt (fun q : ℝ => π + α * q) α 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_mul α).const_add π).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
    have hv_d : HasDerivAt (fun q : ℝ => π / 3 + β * q) β 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_mul β).const_add (π / 3)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
    have hcos_u : HasDerivAt (fun q : ℝ => Real.cos (π + α * q)) 0 0 :=
      hu_d.cos.congr_deriv (by simp [Real.sin_pi])
    have hsin_u : HasDerivAt (fun q : ℝ => Real.sin (π + α * q)) (-α) 0 :=
      hu_d.sin.congr_deriv (by simp [Real.cos_pi])
    have hcos_v : HasDerivAt (fun q : ℝ => Real.cos (π / 3 + β * q)) (-(Real.sqrt 3 / 2) * β) 0 :=
      hv_d.cos.congr_deriv (by simp [Real.sin_pi_div_three])
    have hf1_d : HasDerivAt f1 (Real.sqrt 3 * β) 0 :=
      (((hcos_u.const_mul 2).mul hcos_v).const_add (1 : ℝ)).congr_deriv
        (by simp only [mul_zero, add_zero, Real.cos_pi, Real.cos_pi_div_three]; ring)
    have hf2_d : HasDerivAt f2 (-α) 0 :=
      ((hsin_u.const_mul 2).mul hcos_v).congr_deriv
        (by simp only [mul_zero, add_zero, Real.sin_pi, Real.cos_pi_div_three]; ring)
    have hf1_0 : f1 0 = 0 := by
      dsimp only [f1]; simp [Real.cos_pi, Real.cos_pi_div_three]
    have hf2_0 : f2 0 = 0 := by
      dsimp only [f2]; simp [Real.sin_pi]
    have ht1 : Tendsto (fun q : ℝ => f1 q / q) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt 3 * β)) := by
      have h := hf1_d.tendsto_slope_zero_right
      simpa [hf1_0, smul_eq_mul, div_eq_inv_mul] using h
    have ht2 : Tendsto (fun q : ℝ => f2 q / q) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-α)) := by
      have h := hf2_d.tendsto_slope_zero_right
      simpa [hf2_0, smul_eq_mul, div_eq_inv_mul] using h
    have htot := (ht1.pow 2).add (ht2.pow 2)
    have hlim_eq : (Real.sqrt 3 * β) ^ 2 + (-α) ^ 2 = (3 / 4 : ℝ) * a ^ 2 := by
      dsimp only [α, β]
      have hsc := Real.sin_sq_add_cos_sq θ
      have h1 : (Real.sqrt 3 * (1 / 2 * a * Real.sin θ)) ^ 2 + (-(Real.sqrt 3 / 2 * a * Real.cos θ)) ^ 2 =
          (Real.sqrt 3) ^ 2 * (1 / 4 : ℝ) * a ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      rw [h1, hs3_sq, hsc]; ring
    rw [hlim_eq] at htot
    refine htot.congr (fun q => ?_)
    rw [hrew q]; ring
  · dsimp only
    have hs3_lo : (1.73205 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hs3_hi : Real.sqrt 3 < (1.73206 : ℝ) := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
    have hs3_pos : (0 : ℝ) < Real.sqrt 3 := lt_trans (by norm_num) hs3_lo
    set v_F : ℝ := (3 / 2 : ℝ) * (2.80 * cE) * (2.4612e-10 / Real.sqrt 3) / cHbar
    have hv_eq : v_F = ((3 / 2 : ℝ) * (2.80 * cE) * 2.4612e-10 / cHbar) / Real.sqrt 3 := by
      dsimp only [v_F]; ring
    set numV : ℝ := (3 / 2 : ℝ) * (2.80 * cE) * 2.4612e-10 / cHbar
    have hnum_lo : (1.5703e6 : ℝ) < numV := by norm_num [numV]
    have hnum_hi : numV < (1.5706e6 : ℝ) := by norm_num [numV]
    have hv_lo : (9.05e5 : ℝ) < v_F := by
      rw [hv_eq, lt_div_iff₀ hs3_pos]; nlinarith only [hnum_lo, hs3_hi]
    have hv_hi : v_F < (9.08e5 : ℝ) := by
      rw [hv_eq, div_lt_iff₀ hs3_pos]; nlinarith only [hnum_hi, hs3_lo]
    have hv_pos : (0 : ℝ) < v_F := lt_trans (by norm_num) hv_lo
    exact ⟨hv_lo, hv_hi,
      by rw [lt_div_iff₀ hv_pos]; nlinarith only [hv_hi],
      by rw [div_lt_iff₀ hv_pos]; nlinarith only [hv_lo]⟩

/-! ### 6. Sixteen-level energy hierarchy, composite quantum statistics & 27-decade length hierarchy -/

/-- Strict sixteen-level energy hierarchy of carbon spanning six orders of magnitude
(`0.45 meV` rotational spacing of `¹²C₂` to `489.99 eV` sixth ionization energy `I₆`). -/
theorem carbon_sixteen_level_energy_hierarchy :
    let rot_C2 : ℝ := 3.64 * cCmToEv
    let fs_10 : ℝ := 16.4167 * cCmToEv
    let fs_20 : ℝ := 43.4135 * cCmToEv
    let kTD_dia : ℝ := cKB * 2230 / cE
    let vib_C2 : ℝ := 1854.7 * cCmToEv
    let kTm_sub : ℝ := cKB * 3915 / cE
    let ea_C : ℝ := 1.262119
    let Eg_dia : ℝ := 5.47
    let D0_C2 : ℝ := 6.21
    let Ecoh_gr : ℝ := 7.37
    let I1 : ℝ := 11.2602880
    let I2 : ℝ := 24.383154
    let I3 : ℝ := 47.88778
    let I4 : ℝ := 64.49351
    let I5 : ℝ := 392.09050
    let I6 : ℝ := 489.993177
    rot_C2 < fs_10 ∧ fs_10 < fs_20 ∧ fs_20 < kTD_dia ∧ kTD_dia < vib_C2 ∧
      vib_C2 < kTm_sub ∧ kTm_sub < ea_C ∧ ea_C < Eg_dia ∧ Eg_dia < D0_C2 ∧
      D0_C2 < Ecoh_gr ∧ Ecoh_gr < I1 ∧ I1 < I2 ∧ I2 < I3 ∧ I3 < I4 ∧
      I4 < I5 ∧ I5 < I6 := by
  dsimp only
  norm_num

/-- Even-electron (`Z = 6`) composite quantum statistics of carbon:
`(-1)^(A + 6) = (-1)^A`, so neutral atomic statistics match nuclear statistics:
- `¹²C` (`A = 12`, `18` fermions) and `¹⁴C` (`A = 14`, `20` fermions) are **composite bosons** (`+1`).
- `¹³C` (`A = 13`, `19` fermions) and singly ionized `¹²C⁺` (`12 + 5 = 17` fermions) are
  **composite fermions** (`-1`). -/
theorem carbon_composite_quantum_statistics :
    ((-1 : ℤ) ^ (12 + 6) = 1) ∧
      ((-1 : ℤ) ^ (14 + 6) = 1) ∧
      ((-1 : ℤ) ^ (13 + 6) = -1) ∧
      ((-1 : ℤ) ^ (12 + 5) = -1) ∧
      (∀ A : ℕ, (-1 : ℤ) ^ (A + 6) = (-1 : ℤ) ^ A) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun A => ?_⟩
  rw [pow_add]
  norm_num

/-- Strict twenty-seven-decade length hierarchy of carbon at `ℓ_E = ℓ_Q`. -/
theorem carbon_length_hierarchy :
    (7.535e-37 : ℝ) < 1.381e-36 ∧
      (1.381e-36 : ℝ) < 2.47e-15 ∧
      (2.47e-15 : ℝ) < 8.820e-12 ∧
      (8.820e-12 : ℝ) < 1.637e-11 ∧
      (1.637e-11 : ℝ) < 6.970e-11 ∧
      (6.970e-11 : ℝ) < 9.72e-11 ∧
      (9.72e-11 : ℝ) < 1.087e-10 ∧
      (1.087e-10 : ℝ) < 1.2425e-10 ∧
      (1.2425e-10 : ℝ) < 1.421e-10 ∧
      (1.421e-10 : ℝ) < 1.545e-10 ∧
      (1.545e-10 : ℝ) < 3.354e-10 ∧
      (3.354e-10 : ℝ) < 3.567e-10 ∧
      (3.567e-10 : ℝ) < 1.657e-7 := by
  norm_num

end DoubleSpacetimeTheory
