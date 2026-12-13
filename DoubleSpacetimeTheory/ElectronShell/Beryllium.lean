import DoubleSpacetimeTheory.ElectronShell.Lithium

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# The beryllium atom in DST: canonical CODATA constants, Be IV scale bounds,
# classical regular tetrahedron exclusion, five-body recoil, and dual-spinor
# subshell closure

This module provides the shared CODATA 2018 / beryllium isotope constants, shared real-analysis
helpers, and foundational theorems of `papers/atoms/dst-004beryllium.tex` inside double spacetime
theory (DST):

1. **Canonical CODATA 2018 & beryllium constants (`beMe`, `beM9`, `beM10`, `beHa9`, `beHa10`,
   `beRy9`, `beRy10`, ...).**
2. **Be IV (`Z = 4`) spectroscopic scale bounds.**
   - Because the leading short-range signed shift scales as `Z³ = 64`, the `1s`, `2s`, and `2p`
     shifts stand in the exact ratios `24 : 3 : 1` (`64×` hydrogen, `8×` `He⁺`, `64/27×` `Li²⁺`)
     and cannot be canceled by any common rescaling.
   - At `ℓ_E = ℓ_C` (`λ = α`), `δE_{1s} ∈ (50.83, 50.84) eV` and `δE_{2s} - δE_{2p} ∈ (4.235, 4.237) eV`
     (`> 5690 ×` the `≈ 743.6 μeV` `Be³⁺` Lamb shift).
   - At `ℓ_E = r_cl` (`λ = α²`), `δE_{1s} ∈ (0.370, 0.372) eV` and
     `δE_{2s} - δE_{2p} ∈ (30.90, 30.92) meV` (`> 41 ×` the `Be³⁺` Lamb shift and `> 2.66 ×` the
     entire `Be³⁺` `2p` fine-structure splitting).
   - At DST's charge spacetime length `ℓ_Q` (`λ_Q < 2.62 × 10⁻²⁶`), `δE_{1s} < 1.83 × 10⁻²² eV`
     and `δE_{2s} - δE_{2p} < 1.53 × 10⁻²³ eV`.
3. **Classical (`ℏ → 0`) four-electron regular tetrahedron & kinetic-to-groove exclusion.**
   - Exact geometric far-field repulsion coefficient `C_far^tet = 3 √6 / 8` for the regular
     tetrahedron (`m₁ = 3`, chord ratio `c₁ = √(8/3) > 1`).
   - Complete outer-well existence, **uniqueness**, and restoring force for `Z > 3 √6 / 8`
     (in particular `Z = 4`), and non-existence for `Z ≤ 3 √6 / 8`.
   - Quadratic asymptotic `ℏ² / (2 m_e ℓ_E²)` gives `a₀ / (2 ℓ_E) = 1 / (2 λ)` (`ℓ_E ≫ ℓ_C`).
     The relativistic groove ratio is `1 / α` (`GrooveExclusion`).
4. **Be IV (`Be³⁺`) reduced mass, Clifford–Dirac fine structure, Lyman-α, and `¹⁰Be–⁹Be` shift.**
5. **Exact five-body center-of-mass separation and six-pair mass-polarization operator.**
6. **Doubly closed singlet spin algebra of neutral `Be` (`1s² 2s² ¹S₀`) vs. spin-doublet `Be⁺`.**
-/

open Real Filter Topology Matrix

namespace DoubleSpacetimeTheory

/-! ### 0. Canonical CODATA 2018 & beryllium isotope constants -/

noncomputable abbrev beMe : ℝ := liMe
noncomputable abbrev beMp : ℝ := liMp
noncomputable abbrev beM9 : ℝ := 1.4961439e-26
noncomputable abbrev beM10 : ℝ := 1.6624223e-26
noncomputable abbrev beHbar : ℝ := liHbar
noncomputable abbrev beH : ℝ := liH
noncomputable abbrev beC : ℝ := liC
noncomputable abbrev beAlpha : ℝ := liAlpha
noncomputable abbrev beE : ℝ := liE
noncomputable abbrev beKB : ℝ := liKB
noncomputable abbrev beNA : ℝ := liNA
noncomputable abbrev beMu0 : ℝ := liMu0
noncomputable abbrev beUAmu : ℝ := liUAmu

noncomputable abbrev beA0 : ℝ := liA0
noncomputable abbrev beHaJ : ℝ := liHaJ
noncomputable abbrev beHaInf : ℝ := liHaInf
noncomputable abbrev beHa9 : ℝ := beHaInf / (1 + beMe / beM9)
noncomputable abbrev beHa10 : ℝ := beHaInf / (1 + beMe / beM10)
noncomputable abbrev beRyInf : ℝ := liRyInf
noncomputable abbrev beRy9 : ℝ := beRyInf / (1 + beMe / beM9)
noncomputable abbrev beRy10 : ℝ := beRyInf / (1 + beMe / beM10)
noncomputable abbrev beHcNm : ℝ := liHcNm
noncomputable abbrev beCmToEv : ℝ := beH * beC * 100 / beE
noncomputable abbrev beRadRatePref : ℝ := (2 / 3 : ℝ) * beAlpha ^ 3 * (beHaJ / beHbar)
noncomputable abbrev beMuB : ℝ := liMuB
noncomputable abbrev beMuN : ℝ := liMuN

lemma beHa9_bounds : (27.2097 : ℝ) < beHa9 ∧ beHa9 < 27.2098 := by norm_num
lemma beHa10_bounds : (27.2098 : ℝ) < beHa10 ∧ beHa10 < 27.2100 := by norm_num
lemma beRy9_bounds : (13.6048 : ℝ) < beRy9 ∧ beRy9 < 13.6049 := by norm_num
lemma beRadRatePref_bounds : (1.070e10 : ℝ) < beRadRatePref ∧ beRadRatePref < 1.072e10 := by
  norm_num
lemma beMassRatio_bounds :
    (16424 : ℝ) < beM9 / beMe ∧ beM9 / beMe < 16425 ∧
      (18249 : ℝ) < beM10 / beMe ∧ beM10 / beMe < 18250 := by
  norm_num

/-- Lower bound `a < √x` from `0 ≤ a` and `a² < x`. -/
lemma lt_sqrt_of_sq_lt {a x : ℝ} (ha : 0 ≤ a) (h : a ^ 2 < x) : a < Real.sqrt x := by
  rw [← Real.sqrt_sq ha]
  exact Real.sqrt_lt_sqrt (sq_nonneg a) h

/-- Upper bound `√x < b` from `0 ≤ x`, `0 ≤ b`, and `x < b²`. -/
lemma sqrt_lt_of_lt_sq {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (h : x < b ^ 2) : Real.sqrt x < b := by
  rw [← Real.sqrt_sq hb]
  exact Real.sqrt_lt_sqrt hx h

/-- Wavelength bracket `lam_lo < beHcNm / (dE * beHa9) < lam_hi` from `0 < dE_lo < dE < dE_hi`. -/
lemma beWavelength_bounds {dE dE_lo dE_hi lam_lo lam_hi : ℝ}
    (hpos : 0 < dE_lo) (hlo : dE_lo < dE) (hhi : dE < dE_hi)
    (hlam_lo : 0 ≤ lam_lo)
    (h1 : lam_lo * (dE_hi * 27.2098) < 1239.84)
    (h2 : 1239.85 < lam_hi * (dE_lo * 27.2097)) :
    lam_lo < beHcNm / (dE * beHa9) ∧ beHcNm / (dE * beHa9) < lam_hi := by
  obtain ⟨hHa_lo, hHa_hi⟩ := beHa9_bounds
  obtain ⟨hhc_lo, hhc_hi⟩ := liHcNm_bounds
  have hdE_pos : 0 < dE := lt_trans hpos hlo
  have hHa_pos : 0 < beHa9 := lt_trans (by norm_num) hHa_lo
  have hden : 0 < dE * beHa9 := mul_pos hdE_pos hHa_pos
  have hprod_hi : dE * beHa9 < dE_hi * 27.2098 := by nlinarith only [hhi, hHa_hi, hdE_pos, hHa_pos]
  have hprod_lo : dE_lo * 27.2097 < dE * beHa9 := by nlinarith only [hpos, hlo, hHa_lo]
  have hlam_hi_pos : 0 < lam_hi := by nlinarith only [hpos, h2]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hprod_hi.le hlam_lo) (lt_trans h1 hhc_lo)
  · rw [div_lt_iff₀ hden]
    exact lt_trans hhc_hi (lt_trans h2 (mul_lt_mul_of_pos_left hprod_lo hlam_hi_pos))

/-! ### 1. Be IV (`Z = 4`) spectroscopic scale bounds -/

/-- At nuclear charge `Z = 4`, `4 · (1/2) · Z³ = 128`, so the first-order `1s`, `2s`, and `2p`
shifts of `α³ m_e c²` carry exact coefficients `256`, `32`, and `32/3` standing in the exact
ratios `24 : 3 : 1` (`64×` hydrogen, `8×` `He⁺`, and `64/27×` `Li²⁺`). -/
theorem beryllium_ion_shift_coefficients :
    ((4 : ℚ) * (1 / 2) * 4 ^ 3 = 128) ∧
      ((128 : ℚ) / (1 / 2) = 256) ∧
      ((128 : ℚ) / 4 = 32) ∧
      ((128 : ℚ) / 12 = 32 / 3) ∧
      ((256 : ℚ) / 32 = 8) ∧
      ((256 : ℚ) / (32 / 3) = 24) ∧
      ((32 : ℚ) / (32 / 3) = 3) ∧
      ((4 : ℚ) ^ 3 / 2 ^ 3 = 8) ∧
      ((4 : ℚ) ^ 3 / 3 ^ 3 = 64 / 27) := by
  norm_num

/-- No common rescaling factor `ε` can cancel DST's first-order signed-channel shifts across any
two of the `1s`, `2s`, and `2p` levels of `Be³⁺`. -/
theorem beryllium_ion_no_common_rescaling {Z lam ε : ℝ} (hZ : Z ≠ 0) (hlam : lam ≠ 0) :
    ¬ (4 * Z ^ 3 * lam / (1 ^ 3 * (1 / 2 : ℝ)) = ε ∧
        4 * Z ^ 3 * lam / (2 ^ 3 * (1 / 2 : ℝ)) = ε) ∧
    ¬ (4 * Z ^ 3 * lam / (2 ^ 3 * (1 / 2 : ℝ)) = ε ∧
        4 * Z ^ 3 * lam / (2 ^ 3 * (3 / 2 : ℝ)) = ε) ∧
    ¬ (4 * Z ^ 3 * lam / (1 ^ 3 * (1 / 2 : ℝ)) = ε ∧
        4 * Z ^ 3 * lam / (2 ^ 3 * (3 / 2 : ℝ)) = ε) := by
  have hne : Z ^ 3 * lam ≠ 0 := mul_ne_zero (pow_ne_zero 3 hZ) hlam
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩; norm_num at h1 h2; exact hne (by linarith)
  · rintro ⟨h1, h2⟩; norm_num at h1 h2; exact hne (by linarith)
  · rintro ⟨h1, h2⟩; norm_num at h1 h2; exact hne (by linarith)

/-- Quantitative spectroscopic exclusion of `ℓ_E = ℓ_C` (`λ = α`) and `ℓ_E = r_cl` (`λ = α²`)
in `Be IV` (`Be³⁺`, `Z = 4`), together with the `< 1.83 × 10⁻²² eV` residual at `ℓ_E = ℓ_Q`. -/
theorem beryllium_ion_scale_exclusion_brackets :
    let dE1s_lC : ℝ := 8 * 64 * beRy9 * beAlpha
    let dE2s2p_lC : ℝ := (2 / 3 : ℝ) * 64 * beRy9 * beAlpha
    let dE1s_rcl : ℝ := 8 * 64 * beRy9 * beAlpha ^ 2
    let dE2s2p_rcl : ℝ := (2 / 3 : ℝ) * 64 * beRy9 * beAlpha ^ 2
    let lamb_Be3_eV : ℝ := 179.8e9 * beH / beE
    let fs2p_Be3_eV : ℝ := 16 * beAlpha ^ 2 * beRy9
    let lamQ_hi : ℝ := 2.61e-26
    50.83 < dE1s_lC ∧ dE1s_lC < 50.84 ∧
      4.235 < dE2s2p_lC ∧ dE2s2p_lC < 4.237 ∧
      7.43e-4 < lamb_Be3_eV ∧ lamb_Be3_eV < 7.44e-4 ∧
      5690 * lamb_Be3_eV < dE2s2p_lC ∧
      0.370 < dE1s_rcl ∧ dE1s_rcl < 0.372 ∧
      0.03090 < dE2s2p_rcl ∧ dE2s2p_rcl < 0.03092 ∧
      41 * lamb_Be3_eV < dE2s2p_rcl ∧
      2.66 * fs2p_Be3_eV < dE2s2p_rcl ∧
      8 * 64 * beRy9 * lamQ_hi < 1.83e-22 ∧
      (2 / 3 : ℝ) * 64 * beRy9 * lamQ_hi < 1.53e-23 := by
  dsimp only
  norm_num

/-! ### 2. Classical (`ℏ → 0`) regular tetrahedron & kinetic-to-groove exclusion -/

/-- Exact chord multiplier `c₁ = √(8/3) > 1` and far-field geometric repulsion coefficient
`C_far^tet = 3 √6 / 8 ∈ (0.9185, 0.9186)` for the four-electron regular tetrahedron
(`m₁ = 3`, `d₁ = √(8/3) R`). -/
theorem tetrahedron_far_coefficient :
    polyhedronCfar [(3, √(8 / 3 : ℝ))] = 3 * √6 / 8 ∧
      (1 : ℝ) < √(8 / 3 : ℝ) ∧
      (0.9185 : ℝ) < 3 * √6 / 8 ∧ 3 * √6 / 8 < 0.9186 := by
  have hsq6_lo : (2.4494 : ℝ) < √6 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hsq6_hi : √6 < (2.4495 : ℝ) := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, lt_sqrt_of_sq_lt (by norm_num) (by norm_num), by linarith, by linarith⟩
  unfold polyhedronCfar
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hpos : (0 : ℝ) < √(8 / 3 : ℝ) := by positivity
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  have hmul : √6 * √(8 / 3 : ℝ) = 4 := by
    rw [← Real.sqrt_mul (by norm_num), show (6 : ℝ) * (8 / 3) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  nlinarith

/-- Complete outer-well classification of the classical (`ℏ → 0`) four-electron regular
tetrahedron about a charge `+Z e` nucleus in DST's signed electromagnetic channel:
1. Whenever `Z > 3 √6 / 8` (in particular for neutral beryllium `Z = 4`), there exists a
   **unique** outer-well radial equilibrium `R_eq > r_0^null`, which is strictly restoring.
2. Whenever `Z ≤ 3 √6 / 8`, `F_out(R) > 0` throughout `(r_0^null, ∞)` (no outer-well binding). -/
theorem beryllium_tetrahedron_outer_well {Z ℓ : ℝ} (hℓ : 0 < ℓ) :
    (3 * √6 / 8 < Z →
      ∃! R, channelNullRadius ℓ 0 < R ∧
        polyhedronOutwardForce [(3, √(8 / 3 : ℝ))] Z ℓ R = 0) ∧
    (∀ R_eq, channelNullRadius ℓ 0 < R_eq →
      polyhedronOutwardForce [(3, √(8 / 3 : ℝ))] Z ℓ R_eq = 0 →
      (∀ R, channelNullRadius ℓ 0 < R → R < R_eq →
        0 < polyhedronOutwardForce [(3, √(8 / 3 : ℝ))] Z ℓ R) ∧
      (∀ R, R_eq < R → polyhedronOutwardForce [(3, √(8 / 3 : ℝ))] Z ℓ R < 0)) ∧
    (Z ≤ 3 * √6 / 8 → ∀ R, channelNullRadius ℓ 0 < R →
      0 < polyhedronOutwardForce [(3, √(8 / 3 : ℝ))] Z ℓ R) := by
  have hc_gt1 : (1 : ℝ) < √(8 / 3 : ℝ) := tetrahedron_far_coefficient.2.1
  have hcfar := tetrahedron_far_coefficient.1
  have hch : ∀ p ∈ ([(3, √(8 / 3 : ℝ))] : List (ℝ × ℝ)), 0 < p.1 ∧ 1 < p.2 := by
    intro p hp; simp only [List.mem_singleton] at hp; rw [hp]; exact ⟨by norm_num, hc_gt1⟩
  have hdich := polyhedron_outer_well_dichotomy (Z := Z) hℓ (List.cons_ne_nil _ _) hch
  rw [hcfar] at hdich
  have hκ_pos : ∀ R > channelNullRadius ℓ 0, 0 < releaseFactor (channelBeta ℓ R) / R ^ 2 := by
    intro R hR
    have hR_pos : 0 < R := lt_trans (channelNullRadius_pos hℓ 0) hR
    exact div_pos (releaseFactor_pos_outer (channelBeta_pos_of_pos hℓ hR_pos)
      (channelBeta_lt_pi_div_two hℓ hR)) (pow_pos hR_pos 2)
  have hforce_eq : ∀ R > channelNullRadius ℓ 0,
      polyhedronOutwardForce [(3, √(8 / 3 : ℝ))] Z ℓ R =
        (releaseFactor (channelBeta ℓ R) / R ^ 2) *
          ((3 * √6 / 8) * chordModulationRatio (√(8 / 3 : ℝ)) ℓ R - Z) := by
    intro R hR
    have hR_pos : 0 < R := lt_trans (channelNullRadius_pos hℓ 0) hR
    have hκ : 0 < releaseFactor (channelBeta ℓ R) :=
      releaseFactor_pos_outer (channelBeta_pos_of_pos hℓ hR_pos) (channelBeta_lt_pi_div_two hℓ hR)
    unfold polyhedronOutwardForce chordModulationRatio
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hcoeff : (3 : ℝ) / (2 * √(8 / 3 : ℝ)) = 3 * √6 / 8 := by
      have := hcfar
      unfold polyhedronCfar at this
      simpa using this
    rw [hcoeff]
    field_simp [hR_pos.ne', hκ.ne']
    ring
  have hanti := chordModulationRatio_strictAnti hc_gt1 hℓ
  have hposC : (0 : ℝ) < 3 * √6 / 8 := by positivity
  have hroot_eq : ∀ R > channelNullRadius ℓ 0,
      polyhedronOutwardForce [(3, √(8 / 3 : ℝ))] Z ℓ R = 0 →
        (3 * √6 / 8) * chordModulationRatio (√(8 / 3 : ℝ)) ℓ R = Z := by
    intro R hR hzero
    rw [hforce_eq R hR] at hzero
    linarith [(mul_eq_zero.mp hzero).resolve_left (hκ_pos R hR).ne']
  refine ⟨?_, ?_, hdich.2⟩
  · intro hZ
    obtain ⟨R0, hR0_gt, hR0_zero⟩ := hdich.1 hZ
    refine ⟨R0, ⟨hR0_gt, hR0_zero⟩, ?_⟩
    intro R1 ⟨hR1_gt, hR1_zero⟩
    have hrat : chordModulationRatio (√(8 / 3 : ℝ)) ℓ R1 =
        chordModulationRatio (√(8 / 3 : ℝ)) ℓ R0 := by
      have h0 := hroot_eq R0 hR0_gt hR0_zero
      have h1 := hroot_eq R1 hR1_gt hR1_zero
      nlinarith
    rcases lt_trichotomy R1 R0 with hlt | heq | hgt
    · exact absurd hrat (ne_of_gt (hanti hR1_gt hR0_gt hlt))
    · exact heq
    · exact absurd hrat (ne_of_lt (hanti hR0_gt hR1_gt hgt))
  · intro R_eq hReq_gt hReq_zero
    have hZeq := hroot_eq R_eq hReq_gt hReq_zero
    constructor
    · intro R hR_gt hR_lt
      rw [hforce_eq R hR_gt]
      have hgt := hanti hR_gt hReq_gt hR_lt
      exact mul_pos (hκ_pos R hR_gt) (by nlinarith)
    · intro R hR_gt_eq
      have hR_gt : channelNullRadius ℓ 0 < R := lt_trans hReq_gt hR_gt_eq
      rw [hforce_eq R hR_gt]
      have hlt := hanti hReq_gt hR_gt hR_gt_eq
      exact mul_neg_of_pos_of_neg (hκ_pos R hR_gt) (by nlinarith)

/-- Quadratic kinetic ratio at `Z = 4`, the asymptotic `ℓ_E ≫ ℓ_C`:
`ℏ² / (2 m_e ℓ_E²)` over `4 k e² / (4 ℓ_E)` equals `a₀ / (2 ℓ_E)`. -/
theorem beryllium_kinetic_to_groove_ratio {ℏ me ke2 lE a0 : ℝ}
    (hme : 0 < me) (hke : 0 < ke2) (hlE : 0 < lE)
    (ha0 : a0 = ℏ ^ 2 / (me * ke2)) :
    (ℏ ^ 2 / (2 * me * lE ^ 2)) / (4 * ke2 / (4 * lE)) = a0 / (2 * lE) := by
  have h := (helium_kinetic_to_groove_ratio hme hke hlE (by norm_num : (0 : ℝ) < 4) ha0).1
  linarith [show (2 * a0 / (4 * lE) : ℝ) = a0 / (2 * lE) by ring]

theorem beryllium_kinetic_exclusion_brackets :
    68.5 < 1 / (2 * beAlpha) ∧ 1 / (2 * beAlpha) < 68.6 ∧
      9389 < 1 / (2 * beAlpha ^ 2) ∧ 1 / (2 * beAlpha ^ 2) < 9390 ∧
      (1.91e25 : ℝ) < 1 / (2 * 2.61e-26) := by
  norm_num

/-! ### 3. Be IV (`Be³⁺`) reduced mass, Dirac fine structure, Lyman-α, and isotope shift -/

/-- Exact algebraic structure of DST's `O((Zα)²)` Dirac shifts for `Be IV` (`Z = 4`):
1. `1s₁/₂` shift equals `-64 α² Ry`.
2. `2s₁/₂` and `2p₁/₂` (`n = 2, κ = 1`) are strictly degenerate at `-20 α² Ry`.
3. `2p₃/₂ - 2p₁/₂` equals `16 α² Ry` identically (`256 ×` hydrogen's `α² Ry / 16`). -/
theorem beryllium_ion_dirac_identities (α Ry : ℝ) :
    diracFineShift 4 α Ry 1 1 = -64 * α ^ 2 * Ry ∧
      diracFineShift 4 α Ry 2 1 = -20 * α ^ 2 * Ry ∧
      diracFineShift 4 α Ry 2 2 = -4 * α ^ 2 * Ry ∧
      diracFineShift 4 α Ry 2 2 - diracFineShift 4 α Ry 2 1 = 16 * α ^ 2 * Ry ∧
      diracFineShift 4 α Ry 2 2 - diracFineShift 4 α Ry 2 1 =
        256 * (diracFineShift 1 α Ry 2 2 - diracFineShift 1 α Ry 2 1) := by
  unfold diracFineShift
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- CODATA 2018 spectroscopic brackets for `⁹Be³⁺` and `¹⁰Be³⁺`. -/
theorem beryllium_ion_dirac_and_isotope_brackets :
    let a_Be3p : ℝ := (beA0 * 1e12 / 4) * (1 + beMe / beM9)
    let E1s_nr9 : ℝ := 16 * beRy9
    let E1s_nr10 : ℝ := 16 * beRy10
    let dE_dirac1s : ℝ := 64 * beAlpha ^ 2 * beRy9
    let E1s_dirac9 : ℝ := E1s_nr9 + dE_dirac1s
    let fs2p_eV : ℝ := 16 * beAlpha ^ 2 * beRy9
    let lyA_eV : ℝ := 12 * beRy9
    let iso_eV : ℝ := E1s_nr10 - E1s_nr9
    13.230 < a_Be3p ∧ a_Be3p < 13.231 ∧
      217.677 < E1s_nr9 ∧ E1s_nr9 < 217.678 ∧
      0.04636 < dE_dirac1s ∧ dE_dirac1s < 0.04637 ∧
      217.724 < E1s_dirac9 ∧ E1s_dirac9 < 217.725 ∧
      0.0056 < E1s_dirac9 - 217.71858 ∧ E1s_dirac9 - 217.71858 < 0.0057 ∧
      0.01159 < fs2p_eV ∧ fs2p_eV < 0.01160 ∧
      2802 < fs2p_eV * beE / beH / 1e9 ∧ fs2p_eV * beE / beH / 1e9 < 2804 ∧
      93.49 < fs2p_eV * beE / (beH * beC * 100) ∧ fs2p_eV * beE / (beH * beC * 100) < 93.50 ∧
      7.594 < beHcNm / lyA_eV ∧ beHcNm / lyA_eV < 7.595 ∧
      0.001325 < iso_eV ∧ iso_eV < 0.001326 ∧
      320.4 < iso_eV * beE / beH / 1e9 ∧ iso_eV * beE / beH / 1e9 < 320.6 := by
  dsimp only
  norm_num

/-! ### 4. Exact five-body center-of-mass separation and six-pair mass polarization -/

/-- Exact five-body kinetic-energy decomposition on DST's flat Euclidean chart `ℝ³ × (ℝ³)⁴`.
Separating the center-of-mass momentum `P` of a nucleus of mass `M` and four electrons of mass `m`
decomposes the total kinetic energy identically into center-of-mass translation, reduced-mass
relative motion (`μ = m M / (m + M)`), and the six-pair specific mass-polarization operator
`(1/M) ∑_{1≤i<j≤4} p_i · p_j`. -/
theorem beryllium_five_body_cm_kinetic {M m : ℝ} (hM : 0 < M) (hm : 0 < m)
    (P p₁ p₂ p₃ p₄ : Fin 3 → ℝ) :
    let pR : Fin 3 → ℝ := fun i => (M / (M + 4 * m)) * P i - p₁ i - p₂ i - p₃ i - p₄ i
    let px₁ : Fin 3 → ℝ := fun i => (m / (M + 4 * m)) * P i + p₁ i
    let px₂ : Fin 3 → ℝ := fun i => (m / (M + 4 * m)) * P i + p₂ i
    let px₃ : Fin 3 → ℝ := fun i => (m / (M + 4 * m)) * P i + p₃ i
    let px₄ : Fin 3 → ℝ := fun i => (m / (M + 4 * m)) * P i + p₄ i
    let μ : ℝ := m * M / (m + M)
    (∑ i : Fin 3, pR i ^ 2) / (2 * M) +
        (∑ i : Fin 3, px₁ i ^ 2) / (2 * m) +
        (∑ i : Fin 3, px₂ i ^ 2) / (2 * m) +
        (∑ i : Fin 3, px₃ i ^ 2) / (2 * m) +
        (∑ i : Fin 3, px₄ i ^ 2) / (2 * m) =
      (∑ i : Fin 3, P i ^ 2) / (2 * (M + 4 * m)) +
        ((∑ i : Fin 3, p₁ i ^ 2) + (∑ i : Fin 3, p₂ i ^ 2) +
          (∑ i : Fin 3, p₃ i ^ 2) + (∑ i : Fin 3, p₄ i ^ 2)) / (2 * μ) +
        ((∑ i : Fin 3, p₁ i * p₂ i) + (∑ i : Fin 3, p₁ i * p₃ i) +
          (∑ i : Fin 3, p₁ i * p₄ i) + (∑ i : Fin 3, p₂ i * p₃ i) +
          (∑ i : Fin 3, p₂ i * p₄ i) + (∑ i : Fin 3, p₃ i * p₄ i)) / M := by
  dsimp only
  simp only [Fin.sum_univ_three]
  have hMm : m + M ≠ 0 := by positivity
  have hM4m : M + 4 * m ≠ 0 := by positivity
  field_simp [hM.ne', hm.ne', hMm, hM4m]
  ring

/-! ### 5. Doubly closed singlet spin algebra of neutral `Be` (`1s² 2s² ¹S₀`) -/

/-- Exact vanishing of the total four-electron spin operator along any axis `(a₁, a₂, a₃) ∈ ℝ³`
on the doubly closed singlet tensor `singlet ⊗ singlet` of neutral beryllium (`1s² 2s² ¹S₀`). -/
theorem beryllium_doubly_closed_singlet_total_spin (a₁ a₂ a₃ : ℝ) :
    let S := pauliDot a₁ a₂ a₃
    ∀ i j k l : Fin 2,
      (∑ p : Fin 2, S i p * singlet p j) * singlet k l +
        (∑ q : Fin 2, singlet i q * S j q) * singlet k l +
        singlet i j * (∑ r : Fin 2, S k r * singlet r l) +
        singlet i j * (∑ s : Fin 2, singlet k s * S l s) = 0 := by
  intro S i j k l
  have h12 : (S * singlet + singlet * Sᵀ) i j = 0 := by
    rw [helium_singlet_total_spin a₁ a₂ a₃]; rfl
  have h34 : (S * singlet + singlet * Sᵀ) k l = 0 := by
    rw [helium_singlet_total_spin a₁ a₂ a₃]; rfl
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply] at h12 h34
  calc
    (∑ p : Fin 2, S i p * singlet p j) * singlet k l +
        (∑ q : Fin 2, singlet i q * S j q) * singlet k l +
        singlet i j * (∑ r : Fin 2, S k r * singlet r l) +
        singlet i j * (∑ s : Fin 2, singlet k s * S l s)
      = ((∑ p : Fin 2, S i p * singlet p j) + (∑ q : Fin 2, singlet i q * S j q)) * singlet k l +
        singlet i j * ((∑ r : Fin 2, S k r * singlet r l) + (∑ s : Fin 2, singlet k s * S l s)) := by
          ring
    _ = 0 * singlet k l + singlet i j * 0 := by rw [h12, h34]
    _ = 0 := by ring

end DoubleSpacetimeTheory
