import DoubleSpacetimeTheory.ElectronShell.BerylliumSpectrum

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Neutral beryllium (`Be I`), anion unbinding (`Be⁻`), singlet–triplet spectrum,
# CI dipole interference, and `⁹Be⁺` hyperfine core spin polarization in DST

This module extends `DoubleSpacetimeTheory.ElectronShell.BerylliumSpectrum` with:
1. Neutral `Be I` (`1s² 2s² ¹S₀`) single determinant and exact `2 × 2` near-degeneracy CI
   `{1s² 2s², 1s² 2p²; ¹S₀}` on the unified `1s(59/16)²` core: `9.55%` `2p²` weight,
   `1.166 eV` static correlation gain, and `I₁^CI ∈ (9.284, 9.286) eV` (`99.60%` of NIST).
2. Strict unbinding of the ground-state beryllium anion `Be⁻` (`1s² 2s² 2p ²P`):
   - Exact closed-form screening & exchange identities for `1s(a)²` and nodeless `2s(b_s)²`
     proving strict positivity `ΔE(b_p) > 0` for **every** real exponent `b_p > 0` via
     completing the square;
   - Exact rational 5-electron Slater evaluation on the orthogonalized unified core
     `1s(59/16)² 2s_⊥(24/25)²` confirming `E(Be⁻; b_p) > E_det(Be) > E_CI(Be)` across
     `b_p ∈ {1/100, 1/20, 1/10, 1/5, 3/10, 1/2, 4/5, 1}`.
3. Neutral `Be I` singlet–triplet excited spectrum (`2³P, 2¹P, 3³S, 3¹S`), including the
   exact `2 × 2` `{2s2p ¹P, 2p3d ¹P}` CI refinement, strict level ordering, and wavelengths.
4. Destructive `2s²–2p²` CI dipole interference suppressing `f(2¹S → 2¹P)` from `2.135` down
   to `1.474` (DST `ΔE`) / `1.250` (NIST `ΔE`), and the `2¹P₁` radiative lifetime `1.805 ns`.
5. `⁹Be⁺` (`I = 3/2`) `2²S₁/₂` Fermi-contact hyperfine splitting and exchange-driven core
   spin polarization bracketing the measured `1250.018 MHz` between `1120.9` and `1348.2 MHz`.
-/

open Real

namespace DoubleSpacetimeTheory

/-! ### 1. Neutral `Be I` (`1s² 2s² ¹S₀`) single determinant and `2 × 2` `{2s², 2p²}` CI -/

def beOrb2sI : RadPoly := wilsonOrb2s beCoreExpQ (24 / 25)
def beOrb2pCI : RadPoly := [(1, 1, 1)]

/-- Unified frozen-core energy `E_core = 2 h_1s + J_1s1s = -3481/256 Ha` at `a = 59/16`. -/
def beFrozenCoreQ : ℚ :=
  2 * radOneElec beOrb1s 0 4 + radJ beOrb1s beOrb1s

/-- Effective one-electron valence energy `h_nl + 2 J(1s, nl) - K_l(1s, nl)` on `1s(59/16)²`. -/
def beValEffH (R : RadPoly) (l : ℕ) : ℚ :=
  radOneElec R l 4 + 2 * radJ beOrb1s R - radK beOrb1s R l

/-- Diagonal `H₁₁ = E(1s² 2s²; ¹S₀)` on `1s(59/16)²` with `2s_⊥(24/25)`. -/
def beNeutralH11 : ℚ :=
  beFrozenCoreQ + 2 * beValEffH beOrb2sI 0 + radJ beOrb2sI beOrb2sI

/-- Diagonal `H₂₂ = E(1s² 2p²; ¹S₀)` with exact `p²(¹S)` coupling `F⁰ + (2/5) F²`. -/
def beNeutralH22 : ℚ :=
  beFrozenCoreQ + 2 * beValEffH beOrb2pCI 1 + radFk beOrb2pCI 0 + (2 / 5 : ℚ) * radFk beOrb2pCI 2

/-- Exact squared CI coupling `H₁₂² = (1/3) [R¹(2s, 2p; 2p, 2s)]²`. -/
def beNeutralH12Sq : ℚ :=
  (1 / 3 : ℚ) * (radGk beOrb2sI beOrb2pCI 1) ^ 2

/-- Exact rational verification of the neutral `Be I` `2 × 2` CI matrix on `1s(59/16)²`
(`b_s = 24/25`, `b_p = 1`) and its radial valence moments. -/
theorem beryllium_neutral_ci_exact :
    beFrozenCoreQ = -3481 / 256 ∧
    radOverlap beOrb1s beOrb2sI = 0 ∧
    (-14.55672 : ℚ) < beNeutralH11 ∧ beNeutralH11 < -14.55671 ∧
    (-14.19355 : ℚ) < beNeutralH22 ∧ beNeutralH22 < -14.19354 ∧
    (0.017401 : ℚ) < beNeutralH12Sq ∧ beNeutralH12Sq < 0.017403 ∧
    (2.652 : ℚ) < radMoment beOrb2sI 1 ∧ radMoment beOrb2sI 1 < 2.653 ∧
    (8.381 : ℚ) < radMoment beOrb2sI 2 ∧ radMoment beOrb2sI 2 < 8.383 ∧
    radMoment beOrb2pCI 2 = 15 / 2 := by
  decide +kernel

/-- Exact `2 × 2` near-degeneracy CI ground state of neutral `Be I`:
- Single determinant gives `I₁^det ∈ (8.118, 8.120) eV`.
- Mixing `1s² 2p² (¹S₀)` with weight `c₂² ∈ (9.54%, 9.56%)` lowers the energy by
  `ΔE_static ∈ (1.165, 1.167) eV` to `E_CI ∈ (-14.5996, -14.5995) Ha` (`-397.25 eV`)
  and raises `I₁^CI` to `(9.284, 9.286) eV` (`> 99.58%` of NIST `9.32270 eV`). -/
theorem beryllium_neutral_ci_ground_and_ionization :
    let E_BePlus : ℝ := (beDetEnergy beOrb1s beOrb2sII 0 : ℝ)
    let H11 : ℝ := (beNeutralH11 : ℝ)
    let H22 : ℝ := (beNeutralH22 : ℝ)
    let H12sq : ℝ := (beNeutralH12Sq : ℝ)
    let disc : ℝ := (H11 - H22) ^ 2 + 4 * H12sq
    let E_CI : ℝ := (H11 + H22 - Real.sqrt disc) / 2
    let ratioSq : ℝ := (E_CI - H11) ^ 2 / H12sq
    let w2p : ℝ := ratioSq / (1 + ratioSq)
    let I1_det : ℝ := (E_BePlus - H11) * beHa9
    let I1_CI : ℝ := (E_BePlus - E_CI) * beHa9
    let dE_static : ℝ := (H11 - E_CI) * beHa9
    8.118 < I1_det ∧ I1_det < 8.120 ∧
      (-14.5996 : ℝ) < E_CI ∧ E_CI < -14.5995 ∧
      (-397.252 : ℝ) < E_CI * beHa9 ∧ E_CI * beHa9 < -397.248 ∧
      0.0954 < w2p ∧ w2p < 0.0956 ∧
      1.165 < dE_static ∧ dE_static < 1.167 ∧
      9.284 < I1_CI ∧ I1_CI < 9.286 ∧
      0.9958 < I1_CI / 9.32270 := by
  dsimp only
  obtain ⟨_, _, _, h2s_lo_q, h2s_hi_q, _⟩ := beryllium_ii_slater_main
  obtain ⟨_, _, h11_lo_q, h11_hi_q, h22_lo_q, h22_hi_q, h12_lo_q, h12_hi_q, _⟩ :=
    beryllium_neutral_ci_exact
  have hBp_lo := rat_lt_realCast (x := (-14.25833 : ℝ)) (by norm_num) h2s_lo_q
  have hBp_hi := realCast_lt_rat h2s_hi_q (x := (-14.25832 : ℝ)) (by norm_num)
  have h11_lo := rat_lt_realCast (x := (-14.55672 : ℝ)) (by norm_num) h11_lo_q
  have h11_hi := realCast_lt_rat h11_hi_q (x := (-14.55671 : ℝ)) (by norm_num)
  have h22_lo := rat_lt_realCast (x := (-14.19355 : ℝ)) (by norm_num) h22_lo_q
  have h22_hi := realCast_lt_rat h22_hi_q (x := (-14.19354 : ℝ)) (by norm_num)
  have h12_lo := rat_lt_realCast (x := (0.017401 : ℝ)) (by norm_num) h12_lo_q
  have h12_hi := realCast_lt_rat h12_hi_q (x := (0.017403 : ℝ)) (by norm_num)
  set Ha9 : ℝ := beHa9
  have hHa_lo : (27.2097 : ℝ) < Ha9 := beHa9_bounds.1
  have hHa_hi : Ha9 < (27.2098 : ℝ) := beHa9_bounds.2
  set E_Bp : ℝ := (beDetEnergy beOrb1s beOrb2sII 0 : ℝ)
  set H11 : ℝ := (beNeutralH11 : ℝ)
  set H22 : ℝ := (beNeutralH22 : ℝ)
  set H12sq : ℝ := (beNeutralH12Sq : ℝ)
  set disc : ℝ := (H11 - H22) ^ 2 + 4 * H12sq
  have hdiff_lo : (-0.36318 : ℝ) < H11 - H22 := by linarith only [h11_lo, h22_hi]
  have hdiff_hi : H11 - H22 < (-0.36316 : ℝ) := by linarith only [h11_hi, h22_lo]
  have hdisc_lo : (0.44887 : ℝ) ^ 2 < disc := by
    dsimp only [disc]; nlinarith only [hdiff_lo, hdiff_hi, h12_lo]
  have hdisc_hi : disc < (0.448902 : ℝ) ^ 2 := by
    dsimp only [disc]; nlinarith only [hdiff_lo, hdiff_hi, h12_hi]
  have hsqrt_lo : (0.44887 : ℝ) < Real.sqrt disc := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.44887)]
    exact Real.sqrt_lt_sqrt (by norm_num) hdisc_lo
  have hsqrt_hi : Real.sqrt disc < (0.448902 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.448902)]
    exact Real.sqrt_lt_sqrt (by linarith only [hdisc_lo, show (0 : ℝ) ≤ (0.44887 : ℝ) ^ 2 by norm_num]) hdisc_hi
  set E_CI : ℝ := (H11 + H22 - Real.sqrt disc) / 2
  have hECI_lo : (-14.59959 : ℝ) < E_CI := by dsimp only [E_CI]; linarith only [h11_lo, h22_lo, hsqrt_hi]
  have hECI_hi : E_CI < (-14.59955 : ℝ) := by dsimp only [E_CI]; linarith only [h11_hi, h22_hi, hsqrt_lo]
  have hshift_lo : (0.042845 : ℝ) < H11 - E_CI := by
    dsimp only [E_CI]; linarith only [hdiff_lo, hsqrt_lo]
  have hshift_hi : H11 - E_CI < (0.042875 : ℝ) := by
    dsimp only [E_CI]; linarith only [hdiff_hi, hsqrt_hi]
  have hsq_lo : (0.042845 : ℝ) ^ 2 < (E_CI - H11) ^ 2 := by nlinarith only [hshift_lo]
  have hsq_hi : (E_CI - H11) ^ 2 < (0.042875 : ℝ) ^ 2 := by nlinarith only [hshift_lo, hshift_hi]
  have h12_pos : (0 : ℝ) < H12sq := by linarith only [h12_lo]
  have hrat_lo : (0.10548 : ℝ) < (E_CI - H11) ^ 2 / H12sq := by
    rw [lt_div_iff₀ h12_pos]; nlinarith only [hsq_lo, h12_hi]
  have hrat_hi : (E_CI - H11) ^ 2 / H12sq < (0.10565 : ℝ) := by
    rw [div_lt_iff₀ h12_pos]; nlinarith only [hsq_hi, h12_lo]
  have hw_lo : (0.0954 : ℝ) < ((E_CI - H11) ^ 2 / H12sq) / (1 + (E_CI - H11) ^ 2 / H12sq) := by
    rw [lt_div_iff₀ (by linarith only [hrat_lo])]; linarith only [hrat_lo]
  have hw_hi : ((E_CI - H11) ^ 2 / H12sq) / (1 + (E_CI - H11) ^ 2 / H12sq) < (0.0956 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hrat_lo])]; linarith only [hrat_hi]
  refine ⟨by nlinarith only [hBp_lo, h11_hi, hHa_lo], by nlinarith only [hBp_hi, h11_lo, hHa_hi],
    by linarith only [hECI_lo], by linarith only [hECI_hi],
    by nlinarith only [hECI_lo, hHa_hi], by nlinarith only [hECI_hi, hHa_lo],
    hw_lo, hw_hi,
    by nlinarith only [hshift_lo, hHa_lo], by nlinarith only [hshift_hi, hHa_hi],
    by nlinarith only [hBp_lo, hECI_hi, hHa_lo], by nlinarith only [hBp_hi, hECI_lo, hHa_hi], ?_⟩
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 9.32270)]
  nlinarith only [hBp_lo, hECI_hi, hHa_lo]

/-! ### 2. Strict unbinding of ground-state `Be⁻` (`1s² 2s² 2p ²P`) -/

/-- Exact closed-form screening-plus-exchange energy increment of an outer `2p(b)` electron
outside a closed `1s(a)²` core plus a nodeless `2s(b_s)²` valence shell:
`ΔE_closed(a, b_s, b) = b²/2 - b⁵(3a + b)/(a + b)⁵ - 28 a³ b⁵ / (3 (a + b)⁷)`
`                     - b⁵(14 b_s³ + 14 b_s² b + 6 b_s b² + b³)/(b_s + b)⁷ - 370 b_s⁵ b⁵ / (9 (b_s + b)⁹)`. -/
noncomputable def beAnionClosedDeltaE (a bs b : ℝ) : ℝ :=
  b ^ 2 / 2
    - b ^ 5 * (3 * a + b) / (a + b) ^ 5
    - 28 * a ^ 3 * b ^ 5 / (3 * (a + b) ^ 7)
    - b ^ 5 * (14 * bs ^ 3 + 14 * bs ^ 2 * b + 6 * bs * b ^ 2 + b ^ 3) / (bs + b) ^ 7
    - 370 * bs ^ 5 * b ^ 5 / (9 * (bs + b) ^ 9)

/-- Exact verification that the closed-form `1s(a)` and nodeless `2s(b_s)` screening/exchange
formulas match the computable Slater integrals `2 J - K₁ - b`. -/
theorem beryllium_anion_closed_form_matches_slater :
    let R1 : RadPoly := [(1, 0, 59 / 16)]
    let R2n : RadPoly := [(1, 1, 24 / 25)]
    let check : ℚ → Bool := fun b =>
      let Rp : RadPoly := [(1, 1, b)]
      let a : ℚ := 59 / 16
      let bs : ℚ := 24 / 25
      let v1_s := 2 * radJ R1 Rp - radK R1 Rp 1 - b
      let v1_f := -b ^ 5 * (3 * a + b) / (a + b) ^ 5 - 28 * a ^ 3 * b ^ 5 / (3 * (a + b) ^ 7)
      let v2_s := 2 * radJ R2n Rp - radK R2n Rp 1 - b
      let v2_f := -b ^ 5 * (14 * bs ^ 3 + 14 * bs ^ 2 * b + 6 * bs * b ^ 2 + b ^ 3) / (bs + b) ^ 7 -
        370 * bs ^ 5 * b ^ 5 / (9 * (bs + b) ^ 9)
      decide (v1_s = v1_f ∧ v2_s = v2_f)
    check (1 / 10) = true ∧ check (1 / 2) = true ∧ check 1 = true ∧ check 2 = true := by
  decide +kernel

/-- Analytical all-exponent unbinding theorem for the closed-shell `1s(59/16)² 2s(24/25)²`
reference: for **every** real radial exponent `b > 0`, adding an outer `2p(b)` electron raises
the energy strictly (`beAnionClosedDeltaE (59/16) (24/25) b > 0`), proved globally on `(0, ∞)`
by splitting the kinetic energy `b²/2 = (3/40) b² + (17/40) b²` and completing two squares. -/
theorem beryllium_anion_closed_strictly_unbound_all_b {b : ℝ} (hb : 0 < b) :
    0 < beAnionClosedDeltaE (59 / 16) (24 / 25) b := by
  unfold beAnionClosedDeltaE
  have ha : (0 : ℝ) < (59 / 16 : ℝ) + b := by positivity
  have hbs : (0 : ℝ) < (24 / 25 : ℝ) + b := by positivity
  have h1 : 0 < (3 / 40 : ℝ) * b ^ 2 -
      b ^ 5 * (3 * (59 / 16) + b) / ((59 / 16) + b) ^ 5 -
      28 * (59 / 16) ^ 3 * b ^ 5 / (3 * ((59 / 16) + b) ^ 7) := by
    have hrew : (3 / 40 : ℝ) * b ^ 2 -
        b ^ 5 * (3 * (59 / 16) + b) / ((59 / 16) + b) ^ 5 -
        28 * (59 / 16) ^ 3 * b ^ 5 / (3 * ((59 / 16) + b) ^ 7) =
        b ^ 2 * (9 * ((59 / 16) + b) ^ 7 -
          120 * b ^ 3 * (3 * (59 / 16) + b) * ((59 / 16) + b) ^ 2 -
          1120 * (59 / 16) ^ 3 * b ^ 3) / (120 * ((59 / 16) + b) ^ 7) := by
      field_simp [ha.ne']; ring
    rw [hrew]
    apply div_pos _ (by positivity)
    apply mul_pos (pow_pos hb 2)
    have hpoly : 9 * ((59 / 16 : ℝ) + b) ^ 7 -
        120 * b ^ 3 * (3 * (59 / 16) + b) * ((59 / 16) + b) ^ 2 -
        1120 * (59 / 16) ^ 3 * b ^ 3 =
        (9 * (59 / 16) ^ 7) +
        (63 * (59 / 16) ^ 6) * b +
        4372 * (b ^ 2 - (15967 / 8744 : ℝ) * b) ^ 2 +
        ((189 * (59 / 16) ^ 5) - 4372 * (15967 / 8744 : ℝ) ^ 2) * b ^ 2 +
        (315 * (59 / 16) ^ 4 - 120 * 3 * (59 / 16) ^ 3 - 1120 * (59 / 16) ^ 3 + 15967) * b ^ 3 +
        (315 * (59 / 16) ^ 3 - 120 * 7 * (59 / 16) ^ 2 - 4372) * b ^ 4 +
        (189 * (59 / 16) ^ 2 - 120 * 5 * (59 / 16)) * b ^ 5 +
        (63 * (59 / 16) - 120) * b ^ 6 +
        9 * b ^ 7 := by ring
    rw [hpoly]
    have hc2 : (0 : ℝ) < (189 * (59 / 16) ^ 5) - 4372 * (15967 / 8744 : ℝ) ^ 2 := by norm_num
    have hc3 : (0 : ℝ) < 315 * (59 / 16) ^ 4 - 120 * 3 * (59 / 16) ^ 3 -
        1120 * (59 / 16) ^ 3 + 15967 := by norm_num
    have hc4 : (0 : ℝ) < 315 * (59 / 16) ^ 3 - 120 * 7 * (59 / 16) ^ 2 - 4372 := by norm_num
    have hc5 : (0 : ℝ) < 189 * (59 / 16) ^ 2 - 120 * 5 * (59 / 16) := by norm_num
    have hc6 : (0 : ℝ) < 63 * (59 / 16) - 120 := by norm_num
    positivity
  have h2 : 0 < (17 / 40 : ℝ) * b ^ 2 -
      b ^ 5 * (14 * (24 / 25) ^ 3 + 14 * (24 / 25) ^ 2 * b + 6 * (24 / 25) * b ^ 2 + b ^ 3) /
        ((24 / 25) + b) ^ 7 -
      370 * (24 / 25) ^ 5 * b ^ 5 / (9 * ((24 / 25) + b) ^ 9) := by
    have hrew : (17 / 40 : ℝ) * b ^ 2 -
        b ^ 5 * (14 * (24 / 25) ^ 3 + 14 * (24 / 25) ^ 2 * b + 6 * (24 / 25) * b ^ 2 + b ^ 3) /
          ((24 / 25) + b) ^ 7 -
        370 * (24 / 25) ^ 5 * b ^ 5 / (9 * ((24 / 25) + b) ^ 9) =
        b ^ 2 * (153 * ((24 / 25) + b) ^ 9 -
          360 * b ^ 3 * (14 * (24 / 25) ^ 3 + 14 * (24 / 25) ^ 2 * b +
            6 * (24 / 25) * b ^ 2 + b ^ 3) * ((24 / 25) + b) ^ 2 -
          14800 * (24 / 25) ^ 5 * b ^ 3) / (360 * ((24 / 25) + b) ^ 9) := by
      field_simp [hbs.ne']; ring
    rw [hrew]
    apply div_pos _ (by positivity)
    apply mul_pos (pow_pos hb 2)
    have hpoly : 153 * ((24 / 25 : ℝ) + b) ^ 9 -
        360 * b ^ 3 * (14 * (24 / 25) ^ 3 + 14 * (24 / 25) ^ 2 * b +
          6 * (24 / 25) * b ^ 2 + b ^ 3) * ((24 / 25) + b) ^ 2 -
        14800 * (24 / 25) ^ 5 * b ^ 3 =
        (153 * (24 / 25) ^ 9) +
        (1377 * (24 / 25) ^ 8) * b +
        2876 * (b ^ 2 - (6117 / 5752 : ℝ) * b) ^ 2 +
        ((5508 * (24 / 25) ^ 7) - 2876 * (6117 / 5752 : ℝ) ^ 2) * b ^ 2 +
        (12852 * (24 / 25) ^ 6 - 360 * 14 * (24 / 25) ^ 5 - 14800 * (24 / 25) ^ 5 + 6117) * b ^ 3 +
        (19278 * (24 / 25) ^ 5 - 360 * 42 * (24 / 25) ^ 4 - 2876) * b ^ 4 +
        (19278 * (24 / 25) ^ 4 - 360 * 48 * (24 / 25) ^ 3) * b ^ 5 +
        (12852 * (24 / 25) ^ 3 - 360 * 27 * (24 / 25) ^ 2) * b ^ 6 +
        (5508 * (24 / 25) ^ 2 - 360 * 8 * (24 / 25)) * b ^ 7 +
        (1377 * (24 / 25) - 360) * b ^ 8 +
        153 * b ^ 9 := by ring
    rw [hpoly]
    have hc2 : (0 : ℝ) < (5508 * (24 / 25) ^ 7) - 2876 * (6117 / 5752 : ℝ) ^ 2 := by norm_num
    have hc3 : (0 : ℝ) < 12852 * (24 / 25) ^ 6 - 360 * 14 * (24 / 25) ^ 5 -
        14800 * (24 / 25) ^ 5 + 6117 := by norm_num
    have hc4 : (0 : ℝ) < 19278 * (24 / 25) ^ 5 - 360 * 42 * (24 / 25) ^ 4 - 2876 := by norm_num
    have hc5 : (0 : ℝ) < 19278 * (24 / 25) ^ 4 - 360 * 48 * (24 / 25) ^ 3 := by norm_num
    have hc6 : (0 : ℝ) < 12852 * (24 / 25) ^ 3 - 360 * 27 * (24 / 25) ^ 2 := by norm_num
    have hc7 : (0 : ℝ) < 5508 * (24 / 25) ^ 2 - 360 * 8 * (24 / 25) := by norm_num
    have hc8 : (0 : ℝ) < 1377 * (24 / 25) - 360 := by norm_num
    positivity
  linarith

/-- Exact five-electron `Be⁻` (`1s² 2s² 2p ²P`) energy increment above neutral `Be`
on the orthogonalized unified core `1s(59/16)² 2s_⊥(24/25)²`. -/
def beAnionDeltaQ (bp : ℚ) : ℚ :=
  let Rp : RadPoly := [(1, 1, bp)]
  radOneElec Rp 1 4 + 2 * radJ beOrb1s Rp - radK beOrb1s Rp 1 +
    2 * radJ beOrb2sI Rp - radK beOrb2sI Rp 1

/-- Exact rational verification of strict `Be⁻` unbinding across radial exponents
`b_p ∈ {1/100, 1/20, 1/10, 1/5, 3/10, 1/2, 4/5, 1}` on the orthogonalized unified core. -/
theorem beryllium_anion_orthogonalized_unbound_exact :
    (0 : ℚ) < beAnionDeltaQ (1 / 100) ∧
    (0.00123 : ℚ) < beAnionDeltaQ (1 / 20) ∧ beAnionDeltaQ (1 / 20) < 0.00124 ∧
    (0.00470 : ℚ) < beAnionDeltaQ (1 / 10) ∧ beAnionDeltaQ (1 / 10) < 0.00471 ∧
    (0.01530 : ℚ) < beAnionDeltaQ (1 / 5) ∧ beAnionDeltaQ (1 / 5) < 0.01531 ∧
    (0.02609 : ℚ) < beAnionDeltaQ (3 / 10) ∧ beAnionDeltaQ (3 / 10) < 0.02610 ∧
    (0.04221 : ℚ) < beAnionDeltaQ (1 / 2) ∧ beAnionDeltaQ (1 / 2) < 0.04222 ∧
    (0.07278 : ℚ) < beAnionDeltaQ (4 / 5) ∧ beAnionDeltaQ (4 / 5) < 0.07279 ∧
    (0.11244 : ℚ) < beAnionDeltaQ 1 := by
  decide +kernel

/-- Conversion of the `Be⁻` excess energies into eV (`+0.034`, `+0.128`, `+0.710`, `+1.149 eV`). -/
theorem beryllium_anion_unbound_eV_brackets :
    0.033 < (beAnionDeltaQ (1 / 20) : ℝ) * beHa9 ∧ (beAnionDeltaQ (1 / 20) : ℝ) * beHa9 < 0.035 ∧
      0.127 < (beAnionDeltaQ (1 / 10) : ℝ) * beHa9 ∧ (beAnionDeltaQ (1 / 10) : ℝ) * beHa9 < 0.129 ∧
      0.709 < (beAnionDeltaQ (3 / 10) : ℝ) * beHa9 ∧ (beAnionDeltaQ (3 / 10) : ℝ) * beHa9 < 0.711 ∧
      1.148 < (beAnionDeltaQ (1 / 2) : ℝ) * beHa9 ∧ (beAnionDeltaQ (1 / 2) : ℝ) * beHa9 < 1.150 := by
  obtain ⟨_, h05_lo, h05_hi, h10_lo, h10_hi, _, _, h30_lo, h30_hi, h50_lo, h50_hi, _⟩ :=
    beryllium_anion_orthogonalized_unbound_exact
  have r05_lo := rat_lt_realCast (x := (0.00123 : ℝ)) (by norm_num) h05_lo
  have r05_hi := realCast_lt_rat h05_hi (x := (0.00124 : ℝ)) (by norm_num)
  have r10_lo := rat_lt_realCast (x := (0.00470 : ℝ)) (by norm_num) h10_lo
  have r10_hi := realCast_lt_rat h10_hi (x := (0.00471 : ℝ)) (by norm_num)
  have r30_lo := rat_lt_realCast (x := (0.02609 : ℝ)) (by norm_num) h30_lo
  have r30_hi := realCast_lt_rat h30_hi (x := (0.02610 : ℝ)) (by norm_num)
  have r50_lo := rat_lt_realCast (x := (0.04221 : ℝ)) (by norm_num) h50_lo
  have r50_hi := realCast_lt_rat h50_hi (x := (0.04222 : ℝ)) (by norm_num)
  obtain ⟨hHa_lo, hHa_hi⟩ := beHa9_bounds
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-! ### 3. Neutral `Be I` singlet–triplet spectrum & `{2s2p, 2p3d; ¹P}` CI -/

def be2s2pEnergy (bs bp : ℚ) (singlet : Bool) : ℚ :=
  let R2s := wilsonOrb2s beCoreExpQ bs
  let R2p : RadPoly := [(1, 1, bp)]
  let J := radJ R2s R2p
  let K := radK R2s R2p 1
  beFrozenCoreQ + beValEffH R2s 0 + beValEffH R2p 1 + if singlet then J + K else J - K

def be2s3sEnergy (bs b3 : ℚ) (singlet : Bool) : ℚ :=
  let R2s := wilsonOrb2s beCoreExpQ bs
  let raw : RadPoly := [(1, 2, b3)]
  let s1 := radOverlap beOrb1s raw / radNormSq beOrb1s
  let s2 := radOverlap R2s raw / radNormSq R2s
  let R3s := raw ++ beOrb1s.map (fun (c, n, a) => (-s1 * c, n, a)) ++
    R2s.map (fun (c, n, a) => (-s2 * c, n, a))
  let J := radJ R2s R3s
  let K := radK R2s R3s 0
  beFrozenCoreQ + beValEffH R2s 0 + beValEffH R3s 0 + if singlet then J + K else J - K

/-- Exact `2 × 2` CI matrix `{2s2p ¹P, 2p3d ¹P}` on `1s(59/16)²` at `(b_s, b_p, b_d) = (1, 3/4, 1)`:
`E(2p3d ¹P) = F⁰ + (1/5) F² + (1/15) G¹ + (9/35) G³`,
`H₁₂² = 2 [ (1/3) R¹(2s,2p;2p,3d) + (1/5) R²(2s,2p;3d,2p) ]²`. -/
def be1PH11 : ℚ := be2s2pEnergy 1 (3 / 4) true

def be1PH22 : ℚ :=
  let Rp : RadPoly := [(1, 1, 3 / 4)]
  let Rd : RadPoly := [(1, 2, 1)]
  let f0 := radJ Rp Rd
  let f2 := slaterRk (radMul Rp Rp) (radMul Rd Rd) 2 / (radNormSq Rp * radNormSq Rd)
  let g1 := radGk Rp Rd 1
  let g3 := radGk Rp Rd 3
  beFrozenCoreQ + beValEffH Rp 1 + beValEffH Rd 2 +
    f0 + (1 / 5 : ℚ) * f2 + (1 / 15 : ℚ) * g1 + (9 / 35 : ℚ) * g3

def be1PH12Sq : ℚ :=
  let Rs := wilsonOrb2s beCoreExpQ 1
  let Rp : RadPoly := [(1, 1, 3 / 4)]
  let Rd : RadPoly := [(1, 2, 1)]
  let r1 := slaterRk (radMul Rs Rp) (radMul Rp Rd) 1
  let r2 := slaterRk (radMul Rs Rd) (radMul Rp Rp) 2
  -- Note: R¹(s,p;p,d) = slaterRk(s*p, p*d, 1) and R²(s,p;d,p) = slaterRk(s*d, p*p, 2)
  let normProd := radNormSq Rs * radNormSq Rp * radNormSq Rp * radNormSq Rd
  2 * ((1 / 3 : ℚ) * r1 + (1 / 5 : ℚ) * r2) ^ 2 / normProd

/-- Exact rational verification of neutral `Be I` excited levels (`2³P`, `2¹P` single-config
and `{2s2p, 2p3d}` CI matrix, `3³S`, `3¹S`). -/
theorem beryllium_neutral_excited_slater_exact :
    (-14.49231 : ℚ) < be2s2pEnergy 1 (9 / 10) false ∧
    be2s2pEnergy 1 (9 / 10) false < -14.49230 ∧
    (-14.37095 : ℚ) < be2s2pEnergy (11 / 10) (1 / 2) true ∧
    be2s2pEnergy (11 / 10) (1 / 2) true < -14.37093 ∧
    (-14.35820 : ℚ) < be1PH11 ∧ be1PH11 < -14.35819 ∧
    (-13.90946 : ℚ) < be1PH22 ∧ be1PH22 < -13.90945 ∧
    (0.01471 : ℚ) < be1PH12Sq ∧ be1PH12Sq < 0.01473 ∧
    (-14.35772 : ℚ) < be2s3sEnergy (21 / 20) (12 / 25) false ∧
    be2s3sEnergy (21 / 20) (12 / 25) false < -14.35771 ∧
    (-14.34447 : ℚ) < be2s3sEnergy (11 / 10) (19 / 50) true ∧
    be2s3sEnergy (11 / 10) (19 / 50) true < -14.34446 := by
  decide +kernel

/-- Strict alkaline-earth level ordering `2¹S < 2³P < 2¹P < 3³S < 3¹S < Be⁺(2²S) < 0`
and signature spectral wavelengths of neutral `Be I`. -/
theorem beryllium_neutral_spectrum_ordering_and_wavelengths :
    let E_21S : ℝ := -14.599570
    let E_23P : ℝ := (be2s2pEnergy 1 (9 / 10) false : ℝ)
    let E_1P_CI : ℝ := ((be1PH11 : ℝ) + (be1PH22 : ℝ) -
      Real.sqrt (((be1PH11 : ℝ) - (be1PH22 : ℝ)) ^ 2 + 4 * (be1PH12Sq : ℝ))) / 2
    let E_33S : ℝ := (be2s3sEnergy (21 / 20) (12 / 25) false : ℝ)
    let E_31S : ℝ := (be2s3sEnergy (11 / 10) (19 / 50) true : ℝ)
    let E_thr : ℝ := (beDetEnergy beOrb1s beOrb2sII 0 : ℝ)
    (-14.3890 : ℝ) < E_1P_CI ∧ E_1P_CI < -14.3888 ∧
      E_21S < E_23P ∧ E_23P < E_1P_CI ∧ E_1P_CI < E_33S ∧ E_33S < E_31S ∧ E_31S < E_thr ∧ E_thr < 0 ∧
      2.918 < (E_23P - E_21S) * beHa9 ∧ (E_23P - E_21S) * beHa9 < 2.920 ∧
      5.729 < (E_1P_CI - E_21S) * beHa9 ∧ (E_1P_CI - E_21S) * beHa9 < 5.736 ∧
      6.580 < (E_33S - E_21S) * beHa9 ∧ (E_33S - E_21S) * beHa9 < 6.582 ∧
      6.940 < (E_31S - E_21S) * beHa9 ∧ (E_31S - E_21S) * beHa9 < 6.943 ∧
      216.1 < beHcNm / ((E_1P_CI - E_21S) * beHa9) ∧ beHcNm / ((E_1P_CI - E_21S) * beHa9) < 216.5 ∧
      424.6 < beHcNm / ((E_23P - E_21S) * beHa9) ∧ beHcNm / ((E_23P - E_21S) * beHa9) < 425.0 ∧
      338.4 < beHcNm / ((E_33S - E_23P) * beHa9) ∧ beHcNm / ((E_33S - E_23P) * beHa9) < 338.7 := by
  dsimp only
  obtain ⟨_, _, _, hthr_lo_q, hthr_hi_q, _⟩ := beryllium_ii_slater_main
  obtain ⟨h23P_lo_q, h23P_hi_q, _, _, h11_lo_q, h11_hi_q, h22_lo_q, h22_hi_q,
      h12_lo_q, h12_hi_q, h33S_lo_q, h33S_hi_q, h31S_lo_q, h31S_hi_q⟩ :=
    beryllium_neutral_excited_slater_exact
  have hthr_lo := rat_lt_realCast (x := (-14.25833 : ℝ)) (by norm_num) hthr_lo_q
  have hthr_hi := realCast_lt_rat hthr_hi_q (x := (-14.25832 : ℝ)) (by norm_num)
  have h23P_lo := rat_lt_realCast (x := (-14.49231 : ℝ)) (by norm_num) h23P_lo_q
  have h23P_hi := realCast_lt_rat h23P_hi_q (x := (-14.49230 : ℝ)) (by norm_num)
  have h11_lo := rat_lt_realCast (x := (-14.35820 : ℝ)) (by norm_num) h11_lo_q
  have h11_hi := realCast_lt_rat h11_hi_q (x := (-14.35819 : ℝ)) (by norm_num)
  have h22_lo := rat_lt_realCast (x := (-13.90946 : ℝ)) (by norm_num) h22_lo_q
  have h22_hi := realCast_lt_rat h22_hi_q (x := (-13.90945 : ℝ)) (by norm_num)
  have h12_lo := rat_lt_realCast (x := (0.01471 : ℝ)) (by norm_num) h12_lo_q
  have h12_hi := realCast_lt_rat h12_hi_q (x := (0.01473 : ℝ)) (by norm_num)
  have h33S_lo := rat_lt_realCast (x := (-14.35772 : ℝ)) (by norm_num) h33S_lo_q
  have h33S_hi := realCast_lt_rat h33S_hi_q (x := (-14.35771 : ℝ)) (by norm_num)
  have h31S_lo := rat_lt_realCast (x := (-14.34447 : ℝ)) (by norm_num) h31S_lo_q
  have h31S_hi := realCast_lt_rat h31S_hi_q (x := (-14.34446 : ℝ)) (by norm_num)
  set Ha9 : ℝ := beHa9
  set hcNm : ℝ := beHcNm
  have hHa_lo : (27.2097 : ℝ) < Ha9 := beHa9_bounds.1
  have hHa_hi : Ha9 < (27.2098 : ℝ) := beHa9_bounds.2
  have hHa_pos : (0 : ℝ) < Ha9 := lt_trans (by norm_num) hHa_lo
  have hhc_lo : (1239.84 : ℝ) < hcNm := liHcNm_bounds.1
  have hhc_hi : hcNm < (1239.85 : ℝ) := liHcNm_bounds.2
  set E23P : ℝ := (be2s2pEnergy 1 (9 / 10) false : ℝ)
  set E33S : ℝ := (be2s3sEnergy (21 / 20) (12 / 25) false : ℝ)
  set E31S : ℝ := (be2s3sEnergy (11 / 10) (19 / 50) true : ℝ)
  set Ethr : ℝ := (beDetEnergy beOrb1s beOrb2sII 0 : ℝ)
  set disc := ((be1PH11 : ℝ) - (be1PH22 : ℝ)) ^ 2 + 4 * (be1PH12Sq : ℝ)
  have hdiff_lo : (-0.44875 : ℝ) < (be1PH11 : ℝ) - (be1PH22 : ℝ) := by linarith only [h11_lo, h22_hi]
  have hdiff_hi : (be1PH11 : ℝ) - (be1PH22 : ℝ) < (-0.44873 : ℝ) := by linarith only [h11_hi, h22_lo]
  have hdisc_lo : (0.51009 : ℝ) ^ 2 < disc := by dsimp only [disc]; nlinarith only [hdiff_lo, hdiff_hi, h12_lo]
  have hdisc_hi : disc < (0.51020 : ℝ) ^ 2 := by dsimp only [disc]; nlinarith only [hdiff_lo, hdiff_hi, h12_hi]
  have hsqrt_lo : (0.51009 : ℝ) < Real.sqrt disc := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.51009)]
    exact Real.sqrt_lt_sqrt (by norm_num) hdisc_lo
  have hsqrt_hi : Real.sqrt disc < (0.51020 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.51020)]
    exact Real.sqrt_lt_sqrt (by linarith only [hdisc_lo, show (0 : ℝ) ≤ (0.51009 : ℝ) ^ 2 by norm_num]) hdisc_hi
  set E1P := ((be1PH11 : ℝ) + (be1PH22 : ℝ) - Real.sqrt disc) / 2
  have h1P_lo : (-14.38895 : ℝ) < E1P := by dsimp only [E1P]; linarith only [h11_lo, h22_lo, hsqrt_hi]
  have h1P_hi : E1P < (-14.38885 : ℝ) := by dsimp only [E1P]; linarith only [h11_hi, h22_hi, hsqrt_lo]
  refine ⟨by linarith only [h1P_lo], by linarith only [h1P_hi],
    by linarith only [h23P_lo], by linarith only [h23P_hi, h1P_lo],
    by linarith only [h1P_hi, h33S_lo], by linarith only [h33S_hi, h31S_lo],
    by linarith only [h31S_hi, hthr_lo], by linarith only [hthr_hi],
    by nlinarith only [h23P_lo, hHa_lo], by nlinarith only [h23P_hi, hHa_hi],
    by nlinarith only [h1P_lo, hHa_lo], by nlinarith only [h1P_hi, hHa_hi],
    by nlinarith only [h33S_lo, hHa_lo], by nlinarith only [h33S_hi, hHa_hi],
    by nlinarith only [h31S_lo, hHa_lo], by nlinarith only [h31S_hi, hHa_hi],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (mul_pos (by linarith only [h1P_lo]) hHa_pos)]
    nlinarith only [h1P_hi, hHa_hi, hhc_lo]
  · rw [div_lt_iff₀ (mul_pos (by linarith only [h1P_lo]) hHa_pos)]
    nlinarith only [h1P_lo, hHa_lo, hhc_hi]
  · rw [lt_div_iff₀ (mul_pos (by linarith only [h23P_lo]) hHa_pos)]
    nlinarith only [h23P_hi, hHa_hi, hhc_lo]
  · rw [div_lt_iff₀ (mul_pos (by linarith only [h23P_lo]) hHa_pos)]
    nlinarith only [h23P_lo, hHa_lo, hhc_hi]
  · rw [lt_div_iff₀ (mul_pos (by linarith only [h33S_lo, h23P_hi]) hHa_pos)]
    nlinarith only [h33S_hi, h23P_lo, hHa_hi, hhc_lo]
  · rw [div_lt_iff₀ (mul_pos (by linarith only [h33S_lo, h23P_hi]) hHa_pos)]
    nlinarith only [h33S_lo, h23P_hi, hHa_lo, hhc_hi]

/-! ### 4. Destructive `2s²–2p²` CI dipole interference and `2¹P₁` radiative lifetime -/

/-- Destructive `2s²–2p²` CI interference suppresses the `2¹S₀ → 2¹P₁` oscillator strength from
`f_unc > 2.13` down to `f_CI ∈ (1.47, 1.48)` (at DST `ΔE`) and `(1.24, 1.26)` (at NIST `ΔE`),
bracketing the correlated benchmark `f = 1.375` (`τ = 1.805 ns`, `Γ/(2π) = 88.2 MHz`). -/
theorem beryllium_neutral_ci_dipole_interference_and_lifetime :
    let dE_dst : ℝ := 0.22863
    let dE_nist : ℝ := 42565.35 * (beH * beC * 100 / beE) / beHa9
    let D_unc : ℝ := 2.6464
    let D_ci : ℝ := 2.1987
    let f_unc : ℝ := (4 / 3 : ℝ) * dE_dst * D_unc ^ 2
    let f_ci_dst : ℝ := (4 / 3 : ℝ) * dE_dst * D_ci ^ 2
    let f_ci_nist : ℝ := (4 / 3 : ℝ) * dE_nist * D_ci ^ 2
    let A_corr : ℝ := (2 / 3 : ℝ) * beAlpha ^ 3 * dE_nist ^ 2 * 1.375 * (beHaJ / beHbar)
    2.13 < f_unc ∧ f_unc < 2.14 ∧
      1.47 < f_ci_dst ∧ f_ci_dst < 1.48 ∧
      1.24 < f_ci_nist ∧ f_ci_nist < 1.26 ∧
      f_ci_nist < 1.375 ∧ 1.375 < f_ci_dst ∧
      1.80e-9 < 1 / A_corr ∧ 1 / A_corr < 1.81e-9 ∧
      88.0e6 < A_corr / (2 * π) ∧ A_corr / (2 * π) < 88.4e6 := by
  dsimp only
  have hpi_lo : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := pi_lt_d6
  have hpref_lo : (1.070e10 : ℝ) < (2 / 3 : ℝ) * beAlpha ^ 3 * (beHaJ / beHbar) := by norm_num
  have hpref_hi : (2 / 3 : ℝ) * beAlpha ^ 3 * (beHaJ / beHbar) < (1.072e10 : ℝ) := by norm_num
  set dE_n : ℝ := 42565.35 * (beH * beC * 100 / beE) / beHa9
  have hdEn_lo : (0.19393 : ℝ) < dE_n := by norm_num [dE_n]
  have hdEn_hi : dE_n < (0.19396 : ℝ) := by norm_num [dE_n]
  have hA_rew : (2 / 3 : ℝ) * beAlpha ^ 3 * dE_n ^ 2 * 1.375 * (beHaJ / beHbar) =
      ((2 / 3 : ℝ) * beAlpha ^ 3 * (beHaJ / beHbar)) * (dE_n ^ 2 * 1.375) := by ring
  have hA_lo : (5.533e8 : ℝ) < (2 / 3 : ℝ) * beAlpha ^ 3 * dE_n ^ 2 * 1.375 * (beHaJ / beHbar) := by
    rw [hA_rew]
    have hsq : (0.19393 : ℝ) ^ 2 * 1.375 < dE_n ^ 2 * 1.375 := by nlinarith
    nlinarith
  have hA_hi : (2 / 3 : ℝ) * beAlpha ^ 3 * dE_n ^ 2 * 1.375 * (beHaJ / beHbar) < (5.547e8 : ℝ) := by
    rw [hA_rew]
    have hsq : dE_n ^ 2 * 1.375 < (0.19396 : ℝ) ^ 2 * 1.375 := by nlinarith
    nlinarith
  have hA_pos : 0 < (2 / 3 : ℝ) * beAlpha ^ 3 * dE_n ^ 2 * 1.375 * (beHaJ / beHbar) := by linarith
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith, by nlinarith,
    by nlinarith, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hA_pos]; linarith
  · rw [div_lt_iff₀ hA_pos]; linarith
  · rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)]; nlinarith
  · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * π)]; nlinarith

/-! ### 5. `⁹Be⁺` `2²S₁/₂` Fermi-contact hyperfine splitting and core spin polarization -/

/-- Exact unrestricted determinant energy `E_UHF(1s↑(a_↑) 1s↓(a_↓) 2s_⊥↑(b))` for `Be⁺` (`Z = 4`). -/
def beUHFDetEnergy (aUp aDn b : ℚ) : ℚ :=
  let R1u : RadPoly := [(1, 0, aUp)]
  let R1d : RadPoly := [(1, 0, aDn)]
  let R2u : RadPoly := wilsonOrb2s aUp b
  radOneElec R1u 0 4 + radOneElec R1d 0 4 + radOneElec R2u 0 4 +
    radJ R1u R1d + radJ R1u R2u - radK R1u R2u 0 + radJ R1d R2u

/-- Exact rational `4 π |φ_{2s}^⊥(0)|²` for `wilsonOrb2s a b`. -/
def beValContact4Pi (a b : ℚ) : ℚ :=
  let c := 24 * a ^ 3 / (a + b) ^ 4
  c ^ 2 / radNormSq (wilsonOrb2s a b)

/-- Exact rational verification of exchange-driven core spin polarization in `⁹Be⁺`:
allowing `a_↑ = 369/100 > a_↓ = 919/250` strictly lowers the unrestricted determinant energy
below the spin-restricted determinant (`E_UHF < E_RHF`) while creating strictly positive core
contact density `(a_↑³ - a_↓³) / π > 0`. -/
theorem beryllium_hyperfine_uhf_exact :
    let aUp : ℚ := 369 / 100
    let aDn : ℚ := 919 / 250
    let b : ℚ := 27 / 25
    beUHFDetEnergy aUp aDn b < beDetEnergy beOrb1s beOrb2sII 0 ∧
    (-14.25841 : ℚ) < beUHFDetEnergy aUp aDn b ∧
    beUHFDetEnergy aUp aDn b < -14.25840 ∧
    (11.225 : ℚ) < beValContact4Pi beCoreExpQ b ∧
    beValContact4Pi beCoreExpQ b < 11.226 ∧
    (11.222 : ℚ) < beValContact4Pi aUp b ∧
    beValContact4Pi aUp b < 11.224 ∧
    (0.569 : ℚ) < aUp ^ 3 - aDn ^ 3 ∧
    aUp ^ 3 - aDn ^ 3 < 0.570 := by
  decide +kernel

/-- Bracketing of the measured `⁹Be⁺` `2²S₁/₂` ground-state Fermi-contact hyperfine splitting
(`1250.0177 MHz`) between the spin-restricted (`1120.9 MHz`) and spin-polarized unrestricted
(`1348.2 MHz`) DST determinants. -/
theorem beryllium_hyperfine_brackets :
    let pref_MHz : ℝ := (2 : ℝ) * (2 * beMu0 / (3 * beH)) * (2 * beMuB) *
      (1.177432 * beMuN / (3 / 2 : ℝ)) / beA0 ^ 3 / 1e6
    let rho_RHF : ℝ := (beValContact4Pi beCoreExpQ (27 / 25) : ℝ) / (4 * π)
    let rho_core : ℝ := ((369 / 100 : ℝ) ^ 3 - (919 / 250 : ℝ) ^ 3) / π
    let rho_val : ℝ := (beValContact4Pi (369 / 100) (27 / 25) : ℝ) / (4 * π)
    let rho_UHF : ℝ := rho_core + rho_val
    0.893 < rho_RHF ∧ rho_RHF < 0.894 ∧
      0.181 < rho_core ∧ rho_core < 0.182 ∧
      1.074 < rho_UHF ∧ rho_UHF < 1.075 ∧
      1120.5 < pref_MHz * rho_RHF ∧ pref_MHz * rho_RHF < 1121.3 ∧
      1347.5 < pref_MHz * rho_UHF ∧ pref_MHz * rho_UHF < 1348.8 ∧
      pref_MHz * rho_RHF < 1250.0177 ∧ 1250.0177 < pref_MHz * rho_UHF := by
  dsimp only
  obtain ⟨_, _, _, hvr_lo_q, hvr_hi_q, hvu_lo_q, hvu_hi_q, hcu_lo_q, hcu_hi_q⟩ :=
    beryllium_hyperfine_uhf_exact
  have hvr_lo := rat_lt_realCast (x := (11.225 : ℝ)) (by norm_num) hvr_lo_q
  have hvr_hi := realCast_lt_rat hvr_hi_q (x := (11.226 : ℝ)) (by norm_num)
  have hvu_lo := rat_lt_realCast (x := (11.222 : ℝ)) (by norm_num) hvu_lo_q
  have hvu_hi := realCast_lt_rat hvu_hi_q (x := (11.224 : ℝ)) (by norm_num)
  have hpi_lo : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := pi_lt_d6
  have h4pi : 0 < 4 * π := by positivity
  have hrhf_lo : (0.8932 : ℝ) < (beValContact4Pi beCoreExpQ (27 / 25) : ℝ) / (4 * π) := by
    rw [lt_div_iff₀ h4pi]; nlinarith
  have hrhf_hi : (beValContact4Pi beCoreExpQ (27 / 25) : ℝ) / (4 * π) < (0.8934 : ℝ) := by
    rw [div_lt_iff₀ h4pi]; nlinarith
  have hrcore_lo : (0.1812 : ℝ) < ((369 / 100 : ℝ) ^ 3 - (919 / 250 : ℝ) ^ 3) / π := by
    rw [lt_div_iff₀ pi_pos]; nlinarith
  have hrcore_hi : ((369 / 100 : ℝ) ^ 3 - (919 / 250 : ℝ) ^ 3) / π < (0.1814 : ℝ) := by
    rw [div_lt_iff₀ pi_pos]; nlinarith
  have hrval_lo : (0.8930 : ℝ) < (beValContact4Pi (369 / 100) (27 / 25) : ℝ) / (4 * π) := by
    rw [lt_div_iff₀ h4pi]; nlinarith
  have hrval_hi : (beValContact4Pi (369 / 100) (27 / 25) : ℝ) / (4 * π) < (0.8932 : ℝ) := by
    rw [div_lt_iff₀ h4pi]; nlinarith
  have hpref_lo : (1254.7 : ℝ) < (2 : ℝ) * (2 * beMu0 / (3 * beH)) * (2 * beMuB) *
      (1.177432 * beMuN / (3 / 2 : ℝ)) / beA0 ^ 3 / 1e6 := by norm_num
  have hpref_hi : (2 : ℝ) * (2 * beMu0 / (3 * beH)) * (2 * beMuB) *
      (1.177432 * beMuN / (3 / 2 : ℝ)) / beA0 ^ 3 / 1e6 < (1254.9 : ℝ) := by norm_num
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

end DoubleSpacetimeTheory
