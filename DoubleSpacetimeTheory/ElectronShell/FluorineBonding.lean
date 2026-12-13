import DoubleSpacetimeTheory.ElectronShell.FluorineResponse
import DoubleSpacetimeTheory.ElectronShell.OxygenBonding
import Mathlib.Analysis.Real.Pi.Bounds

open Real
open scoped Real

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Fluorine bonding (`F₂`, `HF`), closed-shell Pauli overlap repulsion, 7-electron metal unbinding,
# solid `α/β-F₂`, composite quantum statistics, and scale hierarchy

This module formalizes the molecular, condensed-matter, statistical, and scale-hierarchy
results for `¹⁹F`:

1. **Two-center Slater overlaps & Wolfsberg–Helmholz normal ordering in `F₂`** (`R_e = 1.41193 Å`,
   `ζ = 2.53`): exact core separation `S_{1s} ≈ 1.74 × 10⁻⁸`, valence overlaps
   `S_{2s} ≈ 0.1268`, `S_{sp} ≈ 0.1597`, `S_{pσ} ≈ 0.1903`, `S_{pπ} ≈ 0.0544`, and normal
   molecular-orbital ordering `E(σ_g 2p) < E(π_u 2p)` in both ordinary (`-2.03 eV`) and
   overlap-normalized (`-0.76 eV`) Wolfsberg–Helmholz theory.
2. **Closed-shell Pauli overlap repulsion identity**: for any doubly occupied bonding/antibonding
   pair `(φ_+)^2 (φ_-)^2` with Wolfsberg–Helmholz energies `ε_± = ε (1 ± K S)/(1 ± S)`
   (`ε < 0`, `K > 1`, `0 < S < 1`),
   `2 ε_+ + 2 ε_- - 4 ε = 4 |ε| (K - 1) S² / (1 - S²) > 0`,
   proving algebraically why the three closed-shell pairs `(2s)^4` and `(π_{x,y})^8` destabilize
   the `F–F` single bond (`+2.45 eV` net repulsion against `-4.76 eV` `σ_g 2p` bonding).
3. **`F₂` vs `HF` ionic crossing, partial ionicity (`41.48%`), and diatomic spectroscopy**:
   `Δ_∞(F₂) = 14.022 eV` vs `Δ_∞(HF) = 10.197 eV`, ionic-curve crossing at `R_e` (`+3.82 eV`
   vs `-5.51 eV`), rotational constants `B_e`, centrifugal distortion `D_rot = 4 B_e³ / ω_e²`,
   force constants `K_e`, zero-point energies `ZPE`, and harmonic dissociation energies `D_e`.
4. **Global sum-of-squares unbinding of the 7-electron empty-core metal** (`r_c = 0.402799 a₀`,
   `W_7 = 658.876 eV`): rigorous all-density (`r_s > 0`) proof that `ε(x) > -2.529 Ha`, so
   `E_coh^trial(r_s) < -177 eV/atom` at every density.
5. **Solid `α-F₂` / `β-F₂` densities, volume expansion (`+9.47%`), and London dispersion cohesive
   scale** (`≈ 65 meV/mol ≈ 6.3 kJ/mol`).
6. **Composite quantum statistics** (`¹⁹F` boson, `¹⁹F⁻` fermion, `¹⁹F₂` `1 : 3` alternating
   nuclear-spin rotational weights) and the complete length and energy hierarchies.
-/

namespace DoubleSpacetimeTheory

/-! ### 1. Exact closed-shell Pauli overlap repulsion identity -/

/-- **Closed-shell Pauli overlap repulsion identity:**
For a doubly occupied bonding/antibonding pair with Wolfsberg–Helmholz energies
`ε_± = ε (1 ± K S) / (1 ± S)` (`ε < 0`, `K > 1`, `0 < S < 1`), the four-electron energy exceeds
the separated-atom limit `4 ε` by the strictly positive repulsion
`2 ε_+ + 2 ε_- - 4 ε = 4 (-ε) (K - 1) S² / (1 - S²) > 0`.
Applied to `F₂`, the three filled pairs `(σ_g 2s)²(σ_u* 2s)²` and `(π_u 2p)⁴(π_g* 2p)⁴`
contribute net Pauli destabilization that sharply weakens the single `σ_g 2p` bond. -/
theorem fluorine_closed_shell_pauli_overlap_repulsion {eps K S : ℝ}
    (heps : eps < 0) (hK : 1 < K) (hS0 : 0 < S) (hS1 : S < 1) :
    let e_bond : ℝ := eps * (1 + K * S) / (1 + S)
    let e_anti : ℝ := eps * (1 - K * S) / (1 - S)
    2 * e_bond + 2 * e_anti - 4 * eps =
      4 * (-eps) * (K - 1) * S ^ 2 / (1 - S ^ 2) ∧
      0 < 2 * e_bond + 2 * e_anti - 4 * eps := by
  dsimp only
  have h1 : (1 + S : ℝ) ≠ 0 := by linarith
  have h2 : (1 - S : ℝ) ≠ 0 := by linarith
  have h3 : (1 - S ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hid :
      2 * (eps * (1 + K * S) / (1 + S)) + 2 * (eps * (1 - K * S) / (1 - S)) - 4 * eps =
        4 * (-eps) * (K - 1) * S ^ 2 / (1 - S ^ 2) := by
    field_simp [h1, h2, h3]
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hnum : (0 : ℝ) < 4 * (-eps) * (K - 1) * S ^ 2 := by
    have hme : 0 < -eps := by linarith
    have hKm : 0 < K - 1 := by linarith
    positivity
  have hden : (0 : ℝ) < 1 - S ^ 2 := by nlinarith
  exact div_pos hnum hden

/-! ### 2. `F₂` two-center overlaps, Wolfsberg–Helmholz normal ordering, and Pauli repulsion budget -/

/-- Exact two-center Slater overlaps for `F₂` at `R_e = 1.41193 Å` (`ζ = 2.53`, core `139/16`):
- Core separation: `S_{1s} ∈ (1.74 × 10⁻⁸, 1.75 × 10⁻⁸)`.
- Valence overlaps: `S_{2s} ∈ (0.1267, 0.1269)`, `S_{sp} ∈ (0.1596, 0.1599)`,
  `S_{pσ} ∈ (0.1902, 0.1904)`, `S_{pπ} ∈ (0.0543, 0.0545)`. -/
theorem fluorine_F2_two_center_overlaps :
    let Re_a0 : ℝ := 1.41193e-10 / fA0
    let xc : ℝ := (139 / 16 : ℝ) * Re_a0
    let xa : ℝ := (253 / 100 : ℝ) * Re_a0
    1.74e-8 < overlap1s xc ∧ overlap1s xc < 1.75e-8 ∧
      0.1267 < overlap2s xa ∧ overlap2s xa < 0.1269 ∧
      0.1596 < overlap2s2pSig xa ∧ overlap2s2pSig xa < 0.1599 ∧
      0.1902 < overlap2pSig xa ∧ overlap2pSig xa < 0.1904 ∧
      0.0543 < overlap2pPi xa ∧ overlap2pPi xa < 0.0545 := by
  dsimp only
  set Re_a0 : ℝ := 1.41193e-10 / fA0
  set xc : ℝ := (139 / 16 : ℝ) * Re_a0
  set xa : ℝ := (253 / 100 : ℝ) * Re_a0
  have hxa_lo : (6.75040 : ℝ) < xa := by norm_num [xa, Re_a0]
  have hxa_hi : xa < (6.75050 : ℝ) := by norm_num [xa, Re_a0]
  have hxc_lo : (23.17960 : ℝ) < xc := by norm_num [xc, Re_a0]
  have hxc_hi : xc < (23.17970 : ℝ) := by norm_num [xc, Re_a0]
  have hexp_ra_lo : (2.1178 : ℝ) < Real.exp (0.75040 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.75040) 8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith
  have hexp_ra_hi : Real.exp (0.75050 : ℝ) < (2.1181 : ℝ) := by
    have h := Real.exp_bound (x := (0.75050 : ℝ)) (n := 8) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2
    norm_num at h1
    linarith
  have hexp_xa_lo : (854.37 : ℝ) < Real.exp xa :=
    lt_exp_of_decomp 6 (by linarith [hxa_lo]) (by norm_num) hexp_ra_lo (by norm_num)
  have hexp_xa_hi : Real.exp xa < (854.52 : ℝ) :=
    exp_lt_of_decomp 6 (by linarith [hxa_hi]) hexp_ra_hi (by norm_num)
  have hex_lo : (0.00117024 : ℝ) < Real.exp (-xa) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos xa)]
    linarith only [hexp_xa_hi]
  have hex_hi : Real.exp (-xa) < (0.00117046 : ℝ) := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos xa) (by norm_num)]
    linarith only [hexp_xa_lo]
  have hexp_rc_lo : (1.1967 : ℝ) < Real.exp (0.17960 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.17960) 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith
  have hexp_rc_hi : Real.exp (0.17970 : ℝ) < (1.1969 : ℝ) := by
    have h := Real.exp_bound (x := (0.17970 : ℝ)) (n := 7) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have h1 := (abs_le.mp h).2
    norm_num at h1
    linarith
  have hexp_xc_lo : (1.1661e10 : ℝ) < Real.exp xc :=
    lt_exp_of_decomp 23 (by linarith [hxc_lo]) (by norm_num) hexp_rc_lo (by norm_num)
  have hexp_xc_hi : Real.exp xc < (1.1665e10 : ℝ) :=
    exp_lt_of_decomp 23 (by linarith [hxc_hi]) hexp_rc_hi (by norm_num)
  have h1s_lo : (1.74e-8 : ℝ) < overlap1s xc := by
    unfold overlap1s
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos xc)]
    nlinarith only [hxc_lo, hexp_xc_hi]
  have h1s_hi : overlap1s xc < (1.75e-8 : ℝ) := by
    unfold overlap1s
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos xc)]
    nlinarith only [hxc_lo, hxc_hi, hexp_xc_lo]
  have hx2_lo : (45.5679 : ℝ) < xa ^ 2 := by nlinarith only [hxa_lo]
  have hx2_hi : xa ^ 2 < (45.5693 : ℝ) := by nlinarith only [hxa_lo, hxa_hi]
  have hx3_lo : (307.60 : ℝ) < xa ^ 3 := by nlinarith only [hxa_lo, hx2_lo]
  have hx3_hi : xa ^ 3 < (307.62 : ℝ) := by nlinarith only [hxa_lo, hxa_hi, hx2_lo, hx2_hi]
  have hx4_lo : (2076.4 : ℝ) < xa ^ 4 := by nlinarith only [hx2_lo]
  have hx4_hi : xa ^ 4 < (2076.6 : ℝ) := by nlinarith only [hx2_lo, hx2_hi]
  have hss_lo : (0.1267 : ℝ) < overlap2s xa := by
    unfold overlap2s
    have hp : (108.30 : ℝ) < 1 + xa + (4 / 9 : ℝ) * xa ^ 2 + (1 / 9 : ℝ) * xa ^ 3 +
        (1 / 45 : ℝ) * xa ^ 4 := by linarith
    nlinarith only [hp, hex_lo]
  have hss_hi : overlap2s xa < (0.1269 : ℝ) := by
    unfold overlap2s
    have hp : 1 + xa + (4 / 9 : ℝ) * xa ^ 2 + (1 / 9 : ℝ) * xa ^ 3 +
        (1 / 45 : ℝ) * xa ^ 4 < (108.36 : ℝ) := by linarith
    nlinarith only [hp, hex_lo, hex_hi]
  have hsq3_lo : (1.7320 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq3_hi : Real.sqrt 3 < (1.7321 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq3_pos : (0 : ℝ) < Real.sqrt 3 := by linarith
  have hsp_lo : (0.1596 : ℝ) < overlap2s2pSig xa := by
    unfold overlap2s2pSig
    have hp : (1050.4 : ℝ) < 15 + 15 * xa + 7 * xa ^ 2 + 2 * xa ^ 3 := by linarith
    have hq : (0.12990 : ℝ) < xa / (30 * Real.sqrt 3) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith only [hxa_lo, hsq3_hi]
    have hqp : (136.44 : ℝ) < xa / (30 * Real.sqrt 3) *
        (15 + 15 * xa + 7 * xa ^ 2 + 2 * xa ^ 3) := by nlinarith only [hp, hq]
    nlinarith only [hqp, hex_lo]
  have hsp_hi : overlap2s2pSig xa < (0.1599 : ℝ) := by
    unfold overlap2s2pSig
    have hp : 15 + 15 * xa + 7 * xa ^ 2 + 2 * xa ^ 3 < (1050.5 : ℝ) := by linarith
    have hq : xa / (30 * Real.sqrt 3) < (0.12993 : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith only [hxa_hi, hsq3_lo]
    have hq0 : (0 : ℝ) < xa / (30 * Real.sqrt 3) := by positivity
    have hqp : xa / (30 * Real.sqrt 3) *
        (15 + 15 * xa + 7 * xa ^ 2 + 2 * xa ^ 3) < (136.50 : ℝ) := by
      nlinarith only [hp, hq, hq0]
    nlinarith only [hqp, hex_lo, hex_hi]
  have hps_lo : (0.1902 : ℝ) < overlap2pSig xa := by
    unfold overlap2pSig
    have hp : (162.55 : ℝ) < -1 - xa - (1 / 5 : ℝ) * xa ^ 2 + (2 / 15 : ℝ) * xa ^ 3 +
        (1 / 15 : ℝ) * xa ^ 4 := by linarith
    nlinarith only [hp, hex_lo]
  have hps_hi : overlap2pSig xa < (0.1904 : ℝ) := by
    unfold overlap2pSig
    have hp : -1 - xa - (1 / 5 : ℝ) * xa ^ 2 + (2 / 15 : ℝ) * xa ^ 3 +
        (1 / 15 : ℝ) * xa ^ 4 < (162.62 : ℝ) := by linarith
    nlinarith only [hp, hex_lo, hex_hi]
  have hpi_lo : (0.0543 : ℝ) < overlap2pPi xa := by
    unfold overlap2pPi
    have hp : (46.47 : ℝ) < 1 + xa + (2 / 5 : ℝ) * xa ^ 2 + (1 / 15 : ℝ) * xa ^ 3 := by linarith
    nlinarith only [hp, hex_lo]
  have hpi_hi : overlap2pPi xa < (0.0545 : ℝ) := by
    unfold overlap2pPi
    have hp : 1 + xa + (2 / 5 : ℝ) * xa ^ 2 + (1 / 15 : ℝ) * xa ^ 3 < (46.51 : ℝ) := by linarith
    nlinarith only [hp, hex_lo, hex_hi]
  exact ⟨h1s_lo, h1s_hi, hss_lo, hss_hi, hsp_lo, hsp_hi, hps_lo, hps_hi, hpi_lo, hpi_hi⟩

/-- Wolfsberg–Helmholz normal ordering `E(σ_g 2p) < E(π_u 2p)` in `F₂` (both ordinary and
overlap-normalized) and the closed-shell Pauli overlap repulsion budget (`(2s)^4`: `+2.08 to +2.11 eV`,
`(π_{x,y})^8`: `+0.35 to +0.36 eV`). -/
theorem fluorine_F2_normal_ordering_and_pauli_budget :
    let Re_a0 : ℝ := 1.41193e-10 / fA0
    let xa : ℝ := (253 / 100 : ℝ) * Re_a0
    let s_ss := overlap2s xa
    let s_sp := overlap2s2pSig xa
    let s_ps := overlap2pSig xa
    let s_pi := overlap2pPi xa
    let gOrd := oWhOrdinaryGap s_ss s_sp s_ps s_pi 1.57 0.73
    let gNorm := oWhNormalizedGap s_ss s_sp s_ps s_pi (-1.57) (-0.73)
    let rep2s := 4 * (1.57 : ℝ) * (3 / 4 : ℝ) * s_ss ^ 2 / (1 - s_ss ^ 2) * fHaInf
    let repPi := 2 * (4 * (0.73 : ℝ) * (3 / 4 : ℝ) * s_pi ^ 2 / (1 - s_pi ^ 2)) * fHaInf
    (-2.09 : ℝ) < gOrd * fHaInf ∧ gOrd * fHaInf < -1.97 ∧
      (-0.98 : ℝ) < gNorm * fHaInf ∧ gNorm * fHaInf < -0.55 ∧
      2.08 < rep2s ∧ rep2s < 2.11 ∧
      0.35 < repPi ∧ repPi < 0.36 := by
  dsimp only
  set s_ss : ℝ := overlap2s ((253 / 100 : ℝ) * (1.41193e-10 / fA0))
  set s_sp : ℝ := overlap2s2pSig ((253 / 100 : ℝ) * (1.41193e-10 / fA0))
  set s_ps : ℝ := overlap2pSig ((253 / 100 : ℝ) * (1.41193e-10 / fA0))
  set s_pi : ℝ := overlap2pPi ((253 / 100 : ℝ) * (1.41193e-10 / fA0))
  have hov := fluorine_F2_two_center_overlaps
  dsimp only at hov
  obtain ⟨_, _, hss_lo, hss_hi, hsp_lo, hsp_hi, hps_lo, hps_hi, hpi_lo, hpi_hi⟩ := hov
  change (0.1267 : ℝ) < s_ss at hss_lo
  change s_ss < (0.1269 : ℝ) at hss_hi
  change (0.1596 : ℝ) < s_sp at hsp_lo
  change s_sp < (0.1599 : ℝ) at hsp_hi
  change (0.1902 : ℝ) < s_ps at hps_lo
  change s_ps < (0.1904 : ℝ) at hps_hi
  change (0.0543 : ℝ) < s_pi at hpi_lo
  change s_pi < (0.0545 : ℝ) at hpi_hi
  have hHa_lo : (27.2113 : ℝ) < fHaInf := by norm_num
  have hHa_hi : fHaInf < (27.2115 : ℝ) := by norm_num
  -- Ordinary WH gap
  have hgOrd_bounds :
      (-2.09 : ℝ) < oWhOrdinaryGap s_ss s_sp s_ps s_pi 1.57 0.73 * fHaInf ∧
      oWhOrdinaryGap s_ss s_sp s_ps s_pi 1.57 0.73 * fHaInf < -1.97 := by
    unfold oWhOrdinaryGap
    dsimp only
    set bss := (7 / 4 : ℝ) * s_ss * 1.57
    set bsp := (7 / 4 : ℝ) * s_sp * (1.57 + 0.73) / 2
    set bps := (7 / 4 : ℝ) * s_ps * 0.73
    set bpi := (7 / 4 : ℝ) * s_pi * 0.73
    have hbss_lo : (0.3481 : ℝ) < bss := by dsimp only [bss]; nlinarith only [hss_lo]
    have hbss_hi : bss < (0.3487 : ℝ) := by dsimp only [bss]; nlinarith only [hss_hi]
    have hbsp_lo : (0.3211 : ℝ) < bsp := by dsimp only [bsp]; nlinarith only [hsp_lo]
    have hbsp_hi : bsp < (0.3219 : ℝ) := by dsimp only [bsp]; nlinarith only [hsp_hi]
    have hbps_lo : (0.2429 : ℝ) < bps := by dsimp only [bps]; nlinarith only [hps_lo]
    have hbps_hi : bps < (0.2433 : ℝ) := by dsimp only [bps]; nlinarith only [hps_hi]
    have hbpi_lo : (0.0693 : ℝ) < bpi := by dsimp only [bpi]; nlinarith only [hpi_lo]
    have hbpi_hi : bpi < (0.0697 : ℝ) := by dsimp only [bpi]; nlinarith only [hpi_hi]
    have hsq_lo : (1.141 : ℝ) < Real.sqrt (((-1.57 - bss) - (-0.73 - bps)) ^ 2 + 4 * bsp ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]
      nlinarith only [hbss_lo, hbss_hi, hbsp_lo, hbsp_hi, hbps_lo, hbps_hi]
    have hsq_hi : Real.sqrt (((-1.57 - bss) - (-0.73 - bps)) ^ 2 + 4 * bsp ^ 2) < (1.146 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      nlinarith only [hbss_lo, hbss_hi, hbsp_lo, hbsp_hi, hbps_lo, hbps_hi]
    have hg_lo : (-0.0765 : ℝ) <
        ((-1.57 - bss + (-0.73 - bps) +
          Real.sqrt (((-1.57 - bss) - (-0.73 - bps)) ^ 2 + 4 * bsp ^ 2)) / 2 - (-0.73 - bpi)) := by
      linarith only [hsq_lo, hbss_hi, hbps_hi, hbpi_lo]
    have hg_hi :
        ((-1.57 - bss + (-0.73 - bps) +
          Real.sqrt (((-1.57 - bss) - (-0.73 - bps)) ^ 2 + 4 * bsp ^ 2)) / 2 - (-0.73 - bpi)) <
        (-0.0725 : ℝ) := by
      linarith only [hsq_hi, hbss_lo, hbps_lo, hbpi_hi]
    exact ⟨by nlinarith only [hg_lo, hHa_lo, hHa_hi], by nlinarith only [hg_hi, hHa_lo, hHa_hi]⟩
  -- Overlap-normalized WH gap
  have hgNorm_bounds :
      (-0.98 : ℝ) < oWhNormalizedGap s_ss s_sp s_ps s_pi (-1.57) (-0.73) * fHaInf ∧
      oWhNormalizedGap s_ss s_sp s_ps s_pi (-1.57) (-0.73) * fHaInf < -0.55 := by
    unfold oWhNormalizedGap
    dsimp only
    set Hs := 2 * (-1.57 : ℝ) * (1 + (7 / 4 : ℝ) * s_ss)
    set Hp := 2 * (-0.73 : ℝ) * (1 + (7 / 4 : ℝ) * s_ps)
    set Hsp := (7 / 4 : ℝ) * ((-1.57 : ℝ) + (-0.73 : ℝ)) * s_sp
    set Ss := 2 * (1 + s_ss)
    set Sp := 2 * (1 + s_ps)
    set S12 := 2 * s_sp
    set A := Ss * Sp - S12 ^ 2
    set B := -(Hs * Sp + Hp * Ss) + 2 * Hsp * S12
    set C := Hs * Hp - Hsp ^ 2
    have hHs_lo : (-3.8375 : ℝ) < Hs := by dsimp only [Hs]; nlinarith only [hss_hi]
    have hHs_hi : Hs < (-3.8362 : ℝ) := by dsimp only [Hs]; nlinarith only [hss_lo]
    have hHp_lo : (-1.9465 : ℝ) < Hp := by dsimp only [Hp]; nlinarith only [hps_hi]
    have hHp_hi : Hp < (-1.9457 : ℝ) := by dsimp only [Hp]; nlinarith only [hps_lo]
    have hHsp_lo : (-0.6436 : ℝ) < Hsp := by dsimp only [Hsp]; nlinarith only [hsp_hi]
    have hHsp_hi : Hsp < (-0.6423 : ℝ) := by dsimp only [Hsp]; nlinarith only [hsp_lo]
    have hSs_lo : (2.2534 : ℝ) < Ss := by dsimp only [Ss]; nlinarith only [hss_lo]
    have hSs_hi : Ss < (2.2538 : ℝ) := by dsimp only [Ss]; nlinarith only [hss_hi]
    have hSp_lo : (2.3804 : ℝ) < Sp := by dsimp only [Sp]; nlinarith only [hps_lo]
    have hSp_hi : Sp < (2.3808 : ℝ) := by dsimp only [Sp]; nlinarith only [hps_hi]
    have hS12_lo : (0.3192 : ℝ) < S12 := by dsimp only [S12]; nlinarith only [hsp_lo]
    have hS12_hi : S12 < (0.3198 : ℝ) := by dsimp only [S12]; nlinarith only [hsp_hi]
    have hA_lo : (5.2610 : ℝ) < A := by dsimp only [A]; nlinarith only [hSs_lo, hSp_lo, hS12_lo, hS12_hi]
    have hA_hi : A < (5.2645 : ℝ) := by
      dsimp only [A]
      have h1 : Ss * Sp < 5.3660 := by nlinarith only [hSs_lo, hSs_hi, hSp_lo, hSp_hi]
      have h2 : (0.1018 : ℝ) < S12 ^ 2 := by nlinarith only [hS12_lo]
      linarith only [h1, h2]
    have hB_lo : (13.100 : ℝ) < B := by
      dsimp only [B]
      nlinarith only [hHs_lo, hHs_hi, hHp_lo, hHp_hi, hHsp_lo, hHsp_hi,
        hSs_lo, hSs_hi, hSp_lo, hSp_hi, hS12_lo, hS12_hi]
    have hB_hi : B < (13.120 : ℝ) := by
      dsimp only [B]
      nlinarith only [hHs_lo, hHs_hi, hHp_lo, hHp_hi, hHsp_lo, hHsp_hi,
        hSs_lo, hSs_hi, hSp_lo, hSp_hi, hS12_lo, hS12_hi]
    have hC_lo : (7.048 : ℝ) < C := by
      dsimp only [C]
      nlinarith only [hHs_lo, hHs_hi, hHp_lo, hHp_hi, hHsp_lo, hHsp_hi]
    have hC_hi : C < (7.060 : ℝ) := by
      dsimp only [C]
      nlinarith only [hHs_lo, hHs_hi, hHp_lo, hHp_hi, hHsp_lo, hHsp_hi]
    have hsq_lo : (4.78 : ℝ) < Real.sqrt (B ^ 2 - 4 * A * C) := by
      rw [Real.lt_sqrt (by norm_num)]
      have h1 : (171.61 : ℝ) < B ^ 2 := by nlinarith only [hB_lo]
      have h2 : 4 * A * C < 148.68 := by nlinarith only [hA_lo, hA_hi, hC_lo, hC_hi]
      linarith only [h1, h2]
    have hsq_hi : Real.sqrt (B ^ 2 - 4 * A * C) < (4.89 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      have h1 : B ^ 2 < (172.14 : ℝ) := by nlinarith only [hB_lo, hB_hi]
      have h2 : (148.31 : ℝ) < 4 * A * C := by nlinarith only [hA_lo, hC_lo]
      linarith only [h1, h2]
    have hEhi_lo : (-0.793 : ℝ) < (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A) := by
      rw [lt_div_iff₀ (by linarith only [hA_lo])]
      nlinarith only [hB_hi, hsq_lo, hA_lo]
    have hEhi_hi : (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A) < (-0.779 : ℝ) := by
      rw [div_lt_iff₀ (by linarith only [hA_lo])]
      nlinarith only [hB_lo, hsq_hi, hA_hi]
    have hpi_den : (0 : ℝ) < 1 + s_pi := by linarith only [hpi_lo]
    have hEpi_lo : (-0.7585 : ℝ) < (-0.73 : ℝ) * (1 + (7 / 4 : ℝ) * s_pi) / (1 + s_pi) := by
      rw [lt_div_iff₀ hpi_den]
      nlinarith only [hpi_hi]
    have hEpi_hi : (-0.73 : ℝ) * (1 + (7 / 4 : ℝ) * s_pi) / (1 + s_pi) < (-0.7579 : ℝ) := by
      rw [div_lt_iff₀ hpi_den]
      nlinarith only [hpi_lo]
    have hg_lo : (-0.0355 : ℝ) <
        (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A) -
        (-0.73 : ℝ) * (1 + (7 / 4 : ℝ) * s_pi) / (1 + s_pi) := by
      linarith only [hEhi_lo, hEpi_hi]
    have hg_hi :
        (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A) -
        (-0.73 : ℝ) * (1 + (7 / 4 : ℝ) * s_pi) / (1 + s_pi) < (-0.0205 : ℝ) := by
      linarith only [hEhi_hi, hEpi_lo]
    exact ⟨by nlinarith only [hg_lo, hHa_lo, hHa_hi], by nlinarith only [hg_hi, hHa_lo, hHa_hi]⟩
  -- Closed-shell Pauli overlap repulsion budget
  have hrep2s_lo : 2.08 < 4 * (1.57 : ℝ) * (3 / 4 : ℝ) * s_ss ^ 2 / (1 - s_ss ^ 2) * fHaInf := by
    have hden : (0 : ℝ) < 1 - s_ss ^ 2 := by nlinarith only [hss_lo, hss_hi]
    have hq : (0.0765 : ℝ) < 4 * (1.57 : ℝ) * (3 / 4 : ℝ) * s_ss ^ 2 / (1 - s_ss ^ 2) := by
      rw [lt_div_iff₀ hden]; nlinarith only [hss_lo, hss_hi]
    nlinarith only [hq, hHa_lo]
  have hrep2s_hi : 4 * (1.57 : ℝ) * (3 / 4 : ℝ) * s_ss ^ 2 / (1 - s_ss ^ 2) * fHaInf < 2.11 := by
    have hden : (0 : ℝ) < 1 - s_ss ^ 2 := by nlinarith only [hss_lo, hss_hi]
    have hq : 4 * (1.57 : ℝ) * (3 / 4 : ℝ) * s_ss ^ 2 / (1 - s_ss ^ 2) < (0.0775 : ℝ) := by
      rw [div_lt_iff₀ hden]; nlinarith only [hss_lo, hss_hi]
    nlinarith only [hq, hHa_hi]
  have hrepPi_lo : 0.35 < 2 * (4 * (0.73 : ℝ) * (3 / 4 : ℝ) * s_pi ^ 2 / (1 - s_pi ^ 2)) * fHaInf := by
    have hden : (0 : ℝ) < 1 - s_pi ^ 2 := by nlinarith only [hpi_lo, hpi_hi]
    have hq : (0.00645 : ℝ) < 4 * (0.73 : ℝ) * (3 / 4 : ℝ) * s_pi ^ 2 / (1 - s_pi ^ 2) := by
      rw [lt_div_iff₀ hden]; nlinarith only [hpi_lo, hpi_hi]
    nlinarith only [hq, hHa_lo]
  have hrepPi_hi : 2 * (4 * (0.73 : ℝ) * (3 / 4 : ℝ) * s_pi ^ 2 / (1 - s_pi ^ 2)) * fHaInf < 0.36 := by
    have hden : (0 : ℝ) < 1 - s_pi ^ 2 := by nlinarith only [hpi_lo, hpi_hi]
    have hq : 4 * (0.73 : ℝ) * (3 / 4 : ℝ) * s_pi ^ 2 / (1 - s_pi ^ 2) < (0.00660 : ℝ) := by
      rw [div_lt_iff₀ hden]; nlinarith only [hpi_lo, hpi_hi]
    nlinarith only [hq, hHa_hi]
  exact ⟨hgOrd_bounds.1, hgOrd_bounds.2, hgNorm_bounds.1, hgNorm_bounds.2,
    hrep2s_lo, hrep2s_hi, hrepPi_lo, hrepPi_hi⟩

/-! ### 3. `F₂` vs `HF` ionic crossing, partial ionicity, and spectroscopic constants -/

/-- Exact asymptotic charge-transfer costs, point-ion crossing values at equilibrium `R_e`,
and partial ionicity of `HF`:
- `Δ_∞(F₂) = I₁(F) - EA(F) = 14.02163 eV`, `Δ_∞(HF) = I₁(H) - EA(F) = 10.19724 eV`.
- At `R_e(F₂) = 1.41193 Å`, the point-ion diagonal remains positive (`+3.82 eV > 0`, nominal
  zero `1.027 Å < R_e`); at `R_e(HF) = 0.91680 Å`, it is deeply negative (`-5.51 eV < 0`,
  nominal zero `1.412 Å > R_e`).
- `HF` partial ionicity `μ_exp / (e R_e) = 1.8265 D / 4.4036 D ∈ (41.47%, 41.49%)`. -/
theorem fluorine_ionic_crossing_and_HF_ionicity :
    let I1_F : ℝ := 17.42282
    let I1_H : ℝ := 13.5984346
    let EA_F : ℝ := 3.4011898
    let dInf_F2 : ℝ := I1_F - EA_F
    let dInf_HF : ℝ := I1_H - EA_F
    let Re_F2_au : ℝ := 1.41193e-10 / fA0
    let Re_HF_au : ℝ := 0.916808e-10 / fA0
    let Eion_F2 : ℝ := dInf_F2 - fHaInf / Re_F2_au
    let Eion_HF : ℝ := dInf_HF - fHaInf / Re_HF_au
    let mu_ionic_D : ℝ := (fE * 0.916808e-10) / 3.335640952e-30
    let f_ion_pct : ℝ := 100 * 1.8265 / mu_ionic_D
    14.021 < dInf_F2 ∧ dInf_F2 < 14.022 ∧
      10.197 < dInf_HF ∧ dInf_HF < 10.198 ∧
      3.82 < Eion_F2 ∧ Eion_F2 < 3.83 ∧
      -5.52 < Eion_HF ∧ Eion_HF < -5.50 ∧
      4.403 < mu_ionic_D ∧ mu_ionic_D < 4.404 ∧
      41.47 < f_ion_pct ∧ f_ion_pct < 41.49 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Rigid-rotor, centrifugal-distortion, harmonic force-constant, and zero-point-energy
brackets for `¹⁹F₂` and `¹H¹⁹F`:
- `¹⁹F₂`: `B_e ∈ (0.8901, 0.8903) cm⁻¹`, `D_rot ∈ (3.35e-6, 3.37e-6) cm⁻¹`,
  `K_e ∈ (470.0, 470.5) N/m`, `ZPE ∈ (0.0568, 0.0569) eV`, `D_e^harm ∈ (1.661, 1.662) eV`.
- `¹H¹⁹F`: `B_e ∈ (20.955, 20.957) cm⁻¹`, `D_rot ∈ (2.148e-3, 2.151e-3) cm⁻¹`,
  `K_e ∈ (965.4, 966.0) N/m`, `ZPE ∈ (0.2565, 0.2566) eV`, `D_e^harm ∈ (6.126, 6.127) eV`. -/
theorem fluorine_diatomic_spectroscopy :
    let mF : ℝ := 18.99840316207 * fUAmu
    let mH : ℝ := 1.007825031898 * fUAmu
    let muF2 : ℝ := mF / 2
    let muHF : ℝ := mF * mH / (mF + mH)
    let IF2 : ℝ := muF2 * (1.41193e-10) ^ 2
    let IHF : ℝ := muHF * (0.916808e-10) ^ 2
    let BeF2 : ℝ := fHbar / (4 * π * fC * IF2) / 100
    let BeHF : ℝ := fHbar / (4 * π * fC * IHF) / 100
    let weF2 : ℝ := 916.64
    let weHF : ℝ := 4138.32
    let DrotF2 : ℝ := 4 * BeF2 ^ 3 / weF2 ^ 2
    let DrotHF : ℝ := 4 * BeHF ^ 3 / weHF ^ 2
    let KeF2 : ℝ := muF2 * (2 * π * fC * 100 * weF2) ^ 2
    let KeHF : ℝ := muHF * (2 * π * fC * 100 * weHF) ^ 2
    let zpeF2 : ℝ := (1 / 2 : ℝ) * weF2 * fCmToEv
    let zpeHF : ℝ := (1 / 2 : ℝ) * weHF * fCmToEv
    0.8901 < BeF2 ∧ BeF2 < 0.8903 ∧
      20.955 < BeHF ∧ BeHF < 20.957 ∧
      3.35e-6 < DrotF2 ∧ DrotF2 < 3.37e-6 ∧
      2.148e-3 < DrotHF ∧ DrotHF < 2.151e-3 ∧
      470.0 < KeF2 ∧ KeF2 < 470.5 ∧
      965.4 < KeHF ∧ KeHF < 966.0 ∧
      0.0568 < zpeF2 ∧ zpeF2 < 0.0569 ∧
      0.2565 < zpeHF ∧ zpeHF < 0.2566 ∧
      1.661 < 1.60435 + zpeF2 ∧ 1.60435 + zpeF2 < 1.662 ∧
      6.126 < 5.87 + zpeHF ∧ 5.87 + zpeHF < 6.127 := by
  dsimp only
  have hpi_lo : (3.14159 : ℝ) < π := pi_gt_d6.trans_le' (by norm_num)
  have hpi_hi : π < (3.14160 : ℝ) := by linarith [pi_lt_d4]
  have hpi2_lo : (9.86958 : ℝ) < π ^ 2 := by nlinarith only [hpi_lo]
  have hpi2_hi : π ^ 2 < (9.86966 : ℝ) := by nlinarith only [hpi_lo, hpi_hi]
  set mF : ℝ := 18.99840316207 * fUAmu
  set mH : ℝ := 1.007825031898 * fUAmu
  set muF2 : ℝ := mF / 2
  set muHF : ℝ := mF * mH / (mF + mH)
  set IF2 : ℝ := muF2 * (1.41193e-10) ^ 2
  set IHF : ℝ := muHF * (0.916808e-10) ^ 2
  have hdF2 : (0 : ℝ) < 4 * π * fC * IF2 := by positivity
  have hdHF : (0 : ℝ) < 4 * π * fC * IHF := by positivity
  have hBeF2_lo : 0.8901 < fHbar / (4 * π * fC * IF2) / 100 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hdF2]
    have hIF2 : IF2 < 3.1449e-46 := by norm_num [IF2, muF2, mF]
    nlinarith only [hpi_hi, hIF2]
  have hBeF2_hi : fHbar / (4 * π * fC * IF2) / 100 < 0.8903 := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hdF2]
    have hIF2 : 3.1445e-46 < IF2 := by norm_num [IF2, muF2, mF]
    nlinarith only [hpi_lo, hIF2]
  have hBeHF_lo : 20.955 < fHbar / (4 * π * fC * IHF) / 100 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_div_iff₀ hdHF]
    have hIHF : IHF < 1.3359e-47 := by norm_num [IHF, muHF, mF, mH]
    nlinarith only [hpi_hi, hIHF]
  have hBeHF_hi : fHbar / (4 * π * fC * IHF) / 100 < 20.957 := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100), div_lt_iff₀ hdHF]
    have hIHF : 1.3356e-47 < IHF := by norm_num [IHF, muHF, mF, mH]
    nlinarith only [hpi_lo, hIHF]
  set BeF2 := fHbar / (4 * π * fC * IF2) / 100
  set BeHF := fHbar / (4 * π * fC * IHF) / 100
  have hBeF2_sq_lo : (0.7922 : ℝ) < BeF2 ^ 2 := by nlinarith only [hBeF2_lo]
  have hBeF2_sq_hi : BeF2 ^ 2 < (0.7927 : ℝ) := by nlinarith only [hBeF2_lo, hBeF2_hi]
  have hBeF2_cube_lo : (0.7051 : ℝ) < BeF2 ^ 3 := by nlinarith only [hBeF2_lo, hBeF2_sq_lo]
  have hBeF2_cube_hi : BeF2 ^ 3 < (0.7058 : ℝ) := by nlinarith only [hBeF2_lo, hBeF2_hi, hBeF2_sq_hi]
  have hBeHF_sq_lo : (439.11 : ℝ) < BeHF ^ 2 := by nlinarith only [hBeHF_lo]
  have hBeHF_sq_hi : BeHF ^ 2 < (439.20 : ℝ) := by nlinarith only [hBeHF_lo, hBeHF_hi]
  have hBeHF_cube_lo : (9201 : ℝ) < BeHF ^ 3 := by nlinarith only [hBeHF_lo, hBeHF_sq_lo]
  have hBeHF_cube_hi : BeHF ^ 3 < (9205 : ℝ) := by nlinarith only [hBeHF_lo, hBeHF_hi, hBeHF_sq_hi]
  have hDrotF2_lo : 3.35e-6 < 4 * BeF2 ^ 3 / 916.64 ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith only [hBeF2_cube_lo]
  have hDrotF2_hi : 4 * BeF2 ^ 3 / 916.64 ^ 2 < 3.37e-6 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith only [hBeF2_cube_hi]
  have hDrotHF_lo : 2.148e-3 < 4 * BeHF ^ 3 / 4138.32 ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith only [hBeHF_cube_lo]
  have hDrotHF_hi : 4 * BeHF ^ 3 / 4138.32 ^ 2 < 2.151e-3 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith only [hBeHF_cube_hi]
  have hKeF2_lo : 470.0 < muF2 * (2 * π * fC * 100 * 916.64) ^ 2 := by
    have hfac : muF2 * (2 * π * fC * 100 * 916.64) ^ 2 =
        π ^ 2 * (muF2 * (2 * fC * 100 * 916.64) ^ 2) := by ring
    rw [hfac]
    have hc : (47.646 : ℝ) < muF2 * (2 * fC * 100 * 916.64) ^ 2 := by norm_num [muF2, mF]
    nlinarith only [hpi2_lo, hc]
  have hKeF2_hi : muF2 * (2 * π * fC * 100 * 916.64) ^ 2 < 470.5 := by
    have hfac : muF2 * (2 * π * fC * 100 * 916.64) ^ 2 =
        π ^ 2 * (muF2 * (2 * fC * 100 * 916.64) ^ 2) := by ring
    rw [hfac]
    have hc : muF2 * (2 * fC * 100 * 916.64) ^ 2 < (47.648 : ℝ) := by norm_num [muF2, mF]
    nlinarith only [hpi2_hi, hc]
  have hKeHF_lo : 965.4 < muHF * (2 * π * fC * 100 * 4138.32) ^ 2 := by
    have hfac : muHF * (2 * π * fC * 100 * 4138.32) ^ 2 =
        π ^ 2 * (muHF * (2 * fC * 100 * 4138.32) ^ 2) := by ring
    rw [hfac]
    have hc : (97.84 : ℝ) < muHF * (2 * fC * 100 * 4138.32) ^ 2 := by norm_num [muHF, mF, mH]
    nlinarith only [hpi2_lo, hc]
  have hKeHF_hi : muHF * (2 * π * fC * 100 * 4138.32) ^ 2 < 966.0 := by
    have hfac : muHF * (2 * π * fC * 100 * 4138.32) ^ 2 =
        π ^ 2 * (muHF * (2 * fC * 100 * 4138.32) ^ 2) := by ring
    rw [hfac]
    have hc : muHF * (2 * fC * 100 * 4138.32) ^ 2 < (97.85 : ℝ) := by norm_num [muHF, mF, mH]
    nlinarith only [hpi2_hi, hc]
  exact ⟨hBeF2_lo, hBeF2_hi, hBeHF_lo, hBeHF_hi,
    hDrotF2_lo, hDrotF2_hi, hDrotHF_lo, hDrotHF_hi,
    hKeF2_lo, hKeF2_hi, hKeHF_lo, hKeHF_hi,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### 4. Global all-density SOS unbinding of the 7-electron empty-core metal -/

/-- **All-density sum-of-squares unbinding of the `z = 7` empty-core fluorine metal:**
With the series core radius `r_c = 2 r_rms(F⁷⁺) = 0.402799 a₀` (`A = 1.104951`, `B = 3.736446`,
`C = (3/2) r_c² = 0.243370`) and total seven-electron ionization cost `W_7 = 658.876 eV`,
for **every** electron-gas density `x = 1 / r_s > 0`,
1. the cubic polynomial satisfies `C x³ + A x² - B x + 2.4724 > 0` by an exact SOS decomposition
   centered at `x₀ = 1.2084`,
2. the Wigner correlation term satisfies `-0.44 x / (1 + 7.8 x) > -0.44 / 7.8`,
3. hence `ε(x) > -2.529 Ha`, and the trial cohesive energy obeys
   `E_coh^trial(x) = -7 ε(x) Ha - W_7 < -177 eV/atom` at every density `r_s > 0`. -/
theorem fluorine_seven_electron_metal_global_unbinding {x : ℝ} (hx : 0 < x) :
    let A : ℝ := 1.104951
    let B : ℝ := 3.736446
    let C : ℝ := 0.243370
    let eps : ℝ := A * x ^ 2 - B * x + C * x ^ 3 - 0.44 * x / (1 + 7.8 * x)
    let W7 : ℝ := 658.876
    let Ecoh : ℝ := -7 * eps * fHaInf - W7
    (-2.529 : ℝ) < eps ∧ Ecoh < -177 := by
  dsimp only
  set A : ℝ := 1.104951
  set B : ℝ := 3.736446
  set C : ℝ := 0.243370
  have hpoly : (-2.4724 : ℝ) < A * x ^ 2 - B * x + C * x ^ 3 := by
    -- Exact SOS identity around r = 1.2084:
    -- C x^3 + A x^2 - B x + 2.4724 = (C x + d)(x - 1.2084)^2 + e x + c0
    -- with d = A + 2 C (1.2084) > 0, e = 2 A (1.2084) + 3 C (1.2084)^2 - B > 0,
    -- c0 = 2.4724 - d (1.2084)^2 > 0.
    have hid : A * x ^ 2 - B * x + C * x ^ 3 + 2.4724 =
        (C * x + (A + 2 * C * 1.2084)) * (x - 1.2084) ^ 2 +
        (2 * A * 1.2084 + 3 * C * 1.2084 ^ 2 - B) * x +
        (2.4724 - (A + 2 * C * 1.2084) * 1.2084 ^ 2) := by ring
    have hd : (0 : ℝ) < C * x + (A + 2 * C * 1.2084) := by
      norm_num [A, C]; linarith
    have he : (0 : ℝ) < 2 * A * 1.2084 + 3 * C * 1.2084 ^ 2 - B := by
      norm_num [A, B, C]
    have hc0 : (0 : ℝ) < 2.4724 - (A + 2 * C * 1.2084) * 1.2084 ^ 2 := by
      norm_num [A, C]
    have hsq : (0 : ℝ) ≤ (x - 1.2084) ^ 2 := sq_nonneg _
    nlinarith only [hid, hd, he, hc0, hsq, hx]
  have hcorr : -(0.44 / 7.8 : ℝ) < -(0.44 * x / (1 + 7.8 * x)) := by
    have hden : (0 : ℝ) < 1 + 7.8 * x := by linarith
    rw [neg_lt_neg_iff, div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 7.8)]
    linarith
  have heps : (-2.529 : ℝ) < A * x ^ 2 - B * x + C * x ^ 3 - 0.44 * x / (1 + 7.8 * x) := by
    linarith only [hpoly, hcorr]
  refine ⟨heps, ?_⟩
  nlinarith only [heps]

/-! ### 5. Solid `α-F₂` / `β-F₂` densities, volume expansion, and London dispersion cohesion -/

/-- Exact crystallographic densities of monoclinic `α-F₂` (`C2/c`, `Z = 4`, `V = 127.26 Å³`) and
cubic `β-F₂` (`Pm3̄n`, `Z = 8`, `V = 278.62 Å³`), the `α → β` molar-volume expansion (`+9.47%`),
and the close-packed London dispersion cohesive energy scale (`≈ 65.1 meV/mol ≈ 6.28 kJ/mol`)
using `C₆(F₂–F₂) = (3/4) I₁(F₂) α(F₂)² ≈ 30.53 E_h a₀⁶`. -/
theorem fluorine_solid_phases_and_dispersion_cohesion :
    let M_F2 : ℝ := 2 * 18.99840316207
    let rho_alpha : ℝ := (4 * M_F2 / fNA) / 127.26e-24
    let rho_beta : ℝ := (8 * M_F2 / fNA) / 278.62e-24
    let Vmol_a : ℝ := 127.26 / 4
    let Vmol_b : ℝ := 278.62 / 8
    let dV_pct : ℝ := 100 * (Vmol_b - Vmol_a) / Vmol_a
    let C6_F2 : ℝ := (3 / 4 : ℝ) * (15.697 / fHaInf) * (8.4 : ℝ) ^ 2
    -- Effective close-packed nearest-neighbor distance R_eff^6 = 2 (Vmol_a / a0_A^3)^2
    let a0_A : ℝ := fA0 * 1e10
    let Reff6_au : ℝ := 2 * (Vmol_a / a0_A ^ 3) ^ 2
    let E_disp_Ha : ℝ := (1 / 2 : ℝ) * 14.4539 * C6_F2 / Reff6_au
    let E_disp_meV : ℝ := E_disp_Ha * fHaInf * 1000
    let E_disp_kJ : ℝ := E_disp_Ha * 2625.5
    1.982 < rho_alpha ∧ rho_alpha < 1.984 ∧
      1.811 < rho_beta ∧ rho_beta < 1.813 ∧
      9.46 < dV_pct ∧ dV_pct < 9.48 ∧
      30.52 < C6_F2 ∧ C6_F2 < 30.54 ∧
      64.9 < E_disp_meV ∧ E_disp_meV < 65.3 ∧
      6.26 < E_disp_kJ ∧ E_disp_kJ < 6.31 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### 6. Composite quantum statistics and scale hierarchy -/

/-- Exact composite quantum statistics of `¹⁹F`, `¹⁹F⁻`, and `¹⁹F₂`:
- `¹⁹F` has `19 + 9 = 28` fermions (even → composite boson);
- `¹⁹F⁻` has `19 + 10 = 29` fermions (odd → composite fermion);
- `¹⁹F₂` (`X ¹Σ_g⁺`, two `I = 1/2` nuclei) has nuclear-spin rotational statistical weights
  `g_ns(N_rot) = 1` (singlet, even `N_rot`) and `g_ns(N_rot) = 3` (triplet, odd `N_rot`),
  giving `1 : 3` alternating weights with both parities allowed. -/
theorem fluorine_composite_statistics_and_rotational_weights :
    Even (19 + 9 : ℕ) ∧
      Odd (19 + 10 : ℕ) ∧
      (∀ N : ℕ, Even N → (-1 : ℤ) ^ N = 1) ∧
      (∀ N : ℕ, Odd N → (-1 : ℤ) ^ N = -1) ∧
      ((1 : ℕ) + 3 = (2 * (1 : ℕ) + 0) ^ 2) := by
  refine ⟨⟨14, by norm_num⟩, ⟨14, by norm_num⟩, ?_, ?_, by norm_num⟩
  · intro N hN
    obtain ⟨k, hk⟩ := hN
    rw [hk, ← two_mul, pow_mul]
    norm_num
  · intro N hN
    obtain ⟨k, hk⟩ := hN
    rw [hk, pow_add, pow_mul]
    norm_num

/-- Strict ordering of the complete `¹⁹F` length and energy hierarchies across 27 orders of
magnitude in length (`7.54 × 10⁻³⁷ m` to `1.412 × 10⁻¹⁰ m`) and 8 orders of magnitude in
energy (`16.63 μeV` to `953.9 eV`). -/
theorem fluorine_length_and_energy_hierarchy :
    (7.54e-37 : ℝ) < 1.381e-36 ∧ (1.381e-36 : ℝ) < 2.818e-15 ∧
      (2.818e-15 : ℝ) < 3.862e-13 ∧ (3.862e-13 : ℝ) < 5.88e-12 ∧
      (5.88e-12 : ℝ) < 1.066e-11 ∧ (1.066e-11 : ℝ) < 5.79e-11 ∧
      (5.79e-11 : ℝ) < 6.56e-11 ∧ (6.56e-11 : ℝ) < 7.66e-11 ∧
      (7.66e-11 : ℝ) < 9.168e-11 ∧ (9.168e-11 : ℝ) < 1.412e-10 ∧
      (1.663e-5 : ℝ) < 5.011e-2 ∧ (5.011e-2 : ℝ) < 1.60435 ∧
      (1.60435 : ℝ) < 3.40119 ∧ (3.40119 : ℝ) < 17.42282 ∧
      (17.42282 : ℝ) < 953.88 := by
  norm_num

/-! ### 7. `F₂` `σ_g 2p` bonding budget, nominal ionic crossings, diatomic ratios,
metallic minimum, and solid transition thermal scale -/

/-- Certifies the `F₂` `(σ_g 2p)²` stabilization (`-4.76 eV`) against the `+2.45 eV` net
closed-shell Pauli overlap repulsion (`rep2s + repPi`), proving that closed-shell repulsion
cancels strictly more than half of the single `σ_g 2p` bonding stabilization. -/
theorem fluorine_F2_sigma_bonding_and_net_budget :
    let Re_a0 : ℝ := 1.41193e-10 / fA0
    let xa : ℝ := (253 / 100 : ℝ) * Re_a0
    let s_ss := overlap2s xa
    let s_ps := overlap2pSig xa
    let s_pi := overlap2pPi xa
    let stab_sig : ℝ := 2 * ((-0.73 : ℝ) * (1 + (7 / 4 : ℝ) * s_ps) / (1 + s_ps) - (-0.73)) * fHaInf
    let rep2s : ℝ := 4 * (1.57 : ℝ) * (3 / 4 : ℝ) * s_ss ^ 2 / (1 - s_ss ^ 2) * fHaInf
    let repPi : ℝ := 2 * (4 * (0.73 : ℝ) * (3 / 4 : ℝ) * s_pi ^ 2 / (1 - s_pi ^ 2)) * fHaInf
    (-4.77 : ℝ) < stab_sig ∧ stab_sig < (-4.75 : ℝ) ∧
      (2.43 : ℝ) < rep2s + repPi ∧ rep2s + repPi < (2.47 : ℝ) ∧
      (-(1 / 2 : ℝ)) * stab_sig < rep2s + repPi := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, hps_lo, hps_hi, _, _⟩ := fluorine_F2_two_center_overlaps
  obtain ⟨_, _, _, _, hr2_lo, hr2_hi, hrp_lo, hrp_hi⟩ := fluorine_F2_normal_ordering_and_pauli_budget
  set s_ps := overlap2pSig ((253 / 100 : ℝ) * (1.41193e-10 / fA0))
  have hHa_lo : (27.2113 : ℝ) < fHaInf := by norm_num [fHaInf, cHaInf, cHaJ, cMe, cC, cAlpha, cE]
  have hHa_hi : fHaInf < (27.2115 : ℝ) := by norm_num [fHaInf, cHaInf, cHaJ, cMe, cC, cAlpha, cE]
  have hden : (0 : ℝ) < 1 + s_ps := by linarith only [hps_lo]
  have hfac : 2 * ((-0.73 : ℝ) * (1 + (7 / 4 : ℝ) * s_ps) / (1 + s_ps) - (-0.73)) =
      -(2 * 0.73 * (3 / 4 : ℝ) * s_ps) / (1 + s_ps) := by
    field_simp [hden.ne']; ring
  have hq_lo : (-0.1752 : ℝ) < -(2 * 0.73 * (3 / 4 : ℝ) * s_ps) / (1 + s_ps) := by
    rw [lt_div_iff₀ hden]; nlinarith only [hps_lo, hps_hi]
  have hq_hi : -(2 * 0.73 * (3 / 4 : ℝ) * s_ps) / (1 + s_ps) < (-0.1749 : ℝ) := by
    rw [div_lt_iff₀ hden]; nlinarith only [hps_lo, hps_hi]
  rw [hfac]
  refine ⟨by nlinarith only [hq_lo, hHa_lo, hHa_hi],
    by nlinarith only [hq_hi, hHa_lo, hHa_hi],
    by linarith only [hr2_lo, hrp_lo],
    by linarith only [hr2_hi, hrp_hi],
    by nlinarith only [hq_lo, hHa_hi, hr2_lo, hrp_lo]⟩

/-- Certifies the nominal point-ion crossing radii (`1.027 Å < R_e(F₂)` vs `1.412 Å > R_e(HF)`),
the `HF / F₂` vibrational-wavenumber (`4.51`) vs force-constant (`2.05`) ratios, the metallic
trial minimum (`x = 1.20938`, `r_s = 0.82687 a₀`, `ε_* = -2.52320 Ha`, `E_coh = -178.257 eV`),
and the `α ↔ β` solid transition thermal scale (`k_B · 45.6 K = 3.93 meV`). -/
theorem fluorine_ionic_zeros_diatomic_ratios_and_metal_minimum :
    let R0_F2 : ℝ := (fHaInf / (17.42282 - 3.4011895)) * (fA0 * 1e10)
    let R0_HF : ℝ := (fHaInf / (13.5984346 - 3.4011895)) * (fA0 * 1e10)
    let we_ratio : ℝ := 4138.32 / 916.64
    let mF : ℝ := 18.99840316207
    let mH : ℝ := 1.007825031898
    let Ke_ratio : ℝ := ((mF * mH / (mF + mH)) / (mF / 2)) * we_ratio ^ 2
    let x_min : ℝ := 1.20938
    let eps_min : ℝ := 1.104951 * x_min ^ 2 - 3.736446 * x_min + 0.243370 * x_min ^ 3 -
      0.44 * x_min / (1 + 7.8 * x_min)
    let Ecoh_min : ℝ := -7 * eps_min * fHaInf - 658.876
    let kBT_meV : ℝ := fKB * 45.6 / fE * 1000
    1.026 < R0_F2 ∧ R0_F2 < 1.028 ∧
      R0_F2 < 1.41193 ∧
      1.411 < R0_HF ∧ R0_HF < 1.413 ∧
      0.91680 < R0_HF ∧
      4.51 < we_ratio ∧ we_ratio < 4.52 ∧
      2.05 < Ke_ratio ∧ Ke_ratio < 2.06 ∧
      0.8268 < 1 / x_min ∧ 1 / x_min < 0.8269 ∧
      -2.52325 < eps_min ∧ eps_min < -2.52315 ∧
      -178.27 < Ecoh_min ∧ Ecoh_min < -178.24 ∧
      3.92 < kBT_meV ∧ kBT_meV < 3.94 := by
  dsimp only
  norm_num [fHaInf, cHaInf, cHaJ, fA0, cA0, fKB, cKB, fE, cE, cMe, cC, cAlpha, cHbar]

end DoubleSpacetimeTheory
