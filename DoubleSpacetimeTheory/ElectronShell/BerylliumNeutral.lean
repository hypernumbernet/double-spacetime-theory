import DoubleSpacetimeTheory.ElectronShell.BerylliumSpectrum

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Neutral beryllium (`Be I`), all-exponent anion unbinding (`Be⁻`), singlet–triplet
# spectrum, CI dipole interference, and `⁹Be⁺` hyperfine core spin polarization in DST

This module extends `DoubleSpacetimeTheory.ElectronShell.BerylliumSpectrum` with:
1. Neutral `Be I` (`1s² 2s² ¹S₀`) single determinant and exact `2 × 2` near-degeneracy CI
   `{1s² 2s², 1s² 2p²; ¹S₀}` on the unified `1s(59/16)²` core: `9.55%` `2p²` weight,
   `1.166 eV` static correlation gain, and `I₁^CI ∈ (9.284, 9.286) eV` (`99.60%` of NIST).
2. Strict all-exponent unbinding of the ground-state beryllium anion `Be⁻` (`1s² 2s² 2p ²P`):
   - Exact closed-form screening & exchange identities for `1s(a)²` and nodeless `2s(b_s)²`
     proving `ΔE_closed(b_p) > 0` for **every** real exponent `b_p > 0` via completing squares;
   - Exact closed-form orthogonalized `1s(59/16)² 2s_⊥(24/25)²` screening/exchange identity
     matching `beAnionDeltaQ` and reducing over `(a + b)⁷ (b_s + b)⁹ (a + b_s + 2b)⁷` to
     `b² P₂₃(b)` with all 24 coefficients of `P₂₃` strictly positive, proving
     `ΔE_orth(b_p) > 0` globally for **every** real `b_p > 0`;
   - Exact rational 5-electron Slater evaluation across representative exponents `b_p` and
     conversion to eV (`+0.034`, `+0.128`, `+0.710`, `+1.149 eV`).
3. Neutral `Be I` singlet–triplet excited spectrum (`2³P, 2¹P, 3³S, 3¹S`), including the
   exact `2 × 2` `{2s2p ¹P, 2p3d ¹P}` CI refinement, strict level ordering, and wavelengths
   referenced directly to the certified `2 × 2` CI ground energy `beNeutralCI_E`.
4. Destructive `2s²–2p²` CI dipole interference computed directly from the certified radial
   overlap/dipole integrals and CI weights (`c₁, c₂`), suppressing `f(2¹S → 2¹P)` from `2.135`
   down to `1.474` (at `E(2s2p ¹P) - E_CI`) and `1.250` (at NIST `ΔE`), with `2¹P₁` radiative
   lifetime `1.805 ns`.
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

/-- Shared certified `2 × 2` CI ground energy and `2p²` weight of neutral `Be I`, reused across
spectrum, dipole interference, and diamagnetic susceptibility theorems. -/
noncomputable abbrev beNeutralCI_disc : ℝ :=
  ((beNeutralH11 : ℝ) - (beNeutralH22 : ℝ)) ^ 2 + 4 * (beNeutralH12Sq : ℝ)

noncomputable abbrev beNeutralCI_E : ℝ :=
  ((beNeutralH11 : ℝ) + (beNeutralH22 : ℝ) - Real.sqrt beNeutralCI_disc) / 2

noncomputable abbrev beNeutralCI_ratioSq : ℝ :=
  (beNeutralCI_E - (beNeutralH11 : ℝ)) ^ 2 / (beNeutralH12Sq : ℝ)

noncomputable abbrev beNeutralCI_w2p : ℝ :=
  beNeutralCI_ratioSq / (1 + beNeutralCI_ratioSq)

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

/-- Tight reusable brackets on `beNeutralCI_E`, `H₁₁ - E_CI`, and `beNeutralCI_w2p`. -/
lemma beNeutralCI_E_and_w2p_bounds :
    (-14.59959 : ℝ) < beNeutralCI_E ∧ beNeutralCI_E < -14.59956 ∧
      0.042845 < (beNeutralH11 : ℝ) - beNeutralCI_E ∧
      (beNeutralH11 : ℝ) - beNeutralCI_E < 0.042875 ∧
      0.0954 < beNeutralCI_w2p ∧ beNeutralCI_w2p < 0.0956 := by
  obtain ⟨_, _, h11_lo_q, h11_hi_q, h22_lo_q, h22_hi_q, h12_lo_q, h12_hi_q, _⟩ :=
    beryllium_neutral_ci_exact
  have h11_lo := rat_lt_realCast (x := (-14.55672 : ℝ)) (by norm_num) h11_lo_q
  have h11_hi := realCast_lt_rat h11_hi_q (x := (-14.55671 : ℝ)) (by norm_num)
  have h22_lo := rat_lt_realCast (x := (-14.19355 : ℝ)) (by norm_num) h22_lo_q
  have h22_hi := realCast_lt_rat h22_hi_q (x := (-14.19354 : ℝ)) (by norm_num)
  have h12_lo := rat_lt_realCast (x := (0.017401 : ℝ)) (by norm_num) h12_lo_q
  have h12_hi := realCast_lt_rat h12_hi_q (x := (0.017403 : ℝ)) (by norm_num)
  set H11 : ℝ := (beNeutralH11 : ℝ)
  set H22 : ℝ := (beNeutralH22 : ℝ)
  set H12sq : ℝ := (beNeutralH12Sq : ℝ)
  have hdiff_lo : (-0.36318 : ℝ) < H11 - H22 := by linarith only [h11_lo, h22_hi]
  have hdiff_hi : H11 - H22 < (-0.36316 : ℝ) := by linarith only [h11_hi, h22_lo]
  have hdisc_lo : (0.44887 : ℝ) ^ 2 < beNeutralCI_disc := by
    dsimp only [beNeutralCI_disc]; nlinarith only [hdiff_lo, hdiff_hi, h12_lo]
  have hdisc_hi : beNeutralCI_disc < (0.448902 : ℝ) ^ 2 := by
    dsimp only [beNeutralCI_disc]; nlinarith only [hdiff_lo, hdiff_hi, h12_hi]
  have hsqrt_lo : (0.44887 : ℝ) < Real.sqrt beNeutralCI_disc :=
    lt_sqrt_of_sq_lt (by norm_num) hdisc_lo
  have hsqrt_hi : Real.sqrt beNeutralCI_disc < (0.448902 : ℝ) :=
    sqrt_lt_of_lt_sq (by linarith only [hdisc_lo, show (0 : ℝ) ≤ (0.44887 : ℝ) ^ 2 by norm_num])
      (by norm_num) hdisc_hi
  have hECI_lo : (-14.59959 : ℝ) < beNeutralCI_E := by
    dsimp only [beNeutralCI_E]; linarith only [h11_lo, h22_lo, hsqrt_hi]
  have hECI_hi : beNeutralCI_E < (-14.59956 : ℝ) := by
    dsimp only [beNeutralCI_E]; linarith only [h11_hi, h22_hi, hsqrt_lo]
  have hshift_lo : (0.042845 : ℝ) < H11 - beNeutralCI_E := by
    dsimp only [beNeutralCI_E]; linarith only [hdiff_lo, hsqrt_lo]
  have hshift_hi : H11 - beNeutralCI_E < (0.042875 : ℝ) := by
    dsimp only [beNeutralCI_E]; linarith only [hdiff_hi, hsqrt_hi]
  have hsq_lo : (0.042845 : ℝ) ^ 2 < (beNeutralCI_E - H11) ^ 2 := by nlinarith only [hshift_lo]
  have hsq_hi : (beNeutralCI_E - H11) ^ 2 < (0.042875 : ℝ) ^ 2 := by
    nlinarith only [hshift_lo, hshift_hi]
  have h12_pos : (0 : ℝ) < H12sq := by linarith only [h12_lo]
  have hrat_lo : (0.10548 : ℝ) < beNeutralCI_ratioSq := by
    dsimp only [beNeutralCI_ratioSq]; rw [lt_div_iff₀ h12_pos]; nlinarith only [hsq_lo, h12_hi]
  have hrat_hi : beNeutralCI_ratioSq < (0.10565 : ℝ) := by
    dsimp only [beNeutralCI_ratioSq]; rw [div_lt_iff₀ h12_pos]; nlinarith only [hsq_hi, h12_lo]
  have hw_lo : (0.0954 : ℝ) < beNeutralCI_w2p := by
    dsimp only [beNeutralCI_w2p]; rw [lt_div_iff₀ (by linarith only [hrat_lo])]; linarith only [hrat_lo]
  have hw_hi : beNeutralCI_w2p < (0.0956 : ℝ) := by
    dsimp only [beNeutralCI_w2p]; rw [div_lt_iff₀ (by linarith only [hrat_lo])]; linarith only [hrat_hi]
  exact ⟨hECI_lo, hECI_hi, hshift_lo, hshift_hi, hw_lo, hw_hi⟩

/-- Exact `2 × 2` near-degeneracy CI ground state of neutral `Be I`:
- Single determinant gives `I₁^det ∈ (8.118, 8.120) eV`.
- Mixing `1s² 2p² (¹S₀)` with weight `c₂² ∈ (9.54%, 9.56%)` lowers the energy by
  `ΔE_static ∈ (1.165, 1.167) eV` to `E_CI ∈ (-14.5996, -14.5995) Ha` (`-397.25 eV`)
  and raises `I₁^CI` to `(9.284, 9.286) eV` (`> 99.58%` of NIST `9.32270 eV`). -/
theorem beryllium_neutral_ci_ground_and_ionization :
    let E_BePlus : ℝ := (beDetEnergy beOrb1s beOrb2sII 0 : ℝ)
    let H11 : ℝ := (beNeutralH11 : ℝ)
    let E_CI : ℝ := beNeutralCI_E
    let w2p : ℝ := beNeutralCI_w2p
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
  obtain ⟨hBp_lo, hBp_hi⟩ := beII_2s_bounds
  obtain ⟨_, _, h11_lo_q, h11_hi_q, _⟩ := beryllium_neutral_ci_exact
  have h11_lo := rat_lt_realCast (x := (-14.55672 : ℝ)) (by norm_num) h11_lo_q
  have h11_hi := realCast_lt_rat h11_hi_q (x := (-14.55671 : ℝ)) (by norm_num)
  obtain ⟨hECI_lo, hECI_hi, hshift_lo, hshift_hi, hw_lo, hw_hi⟩ := beNeutralCI_E_and_w2p_bounds
  obtain ⟨hHa_lo, hHa_hi⟩ := beHa9_bounds
  refine ⟨by nlinarith only [hBp_lo, h11_hi, hHa_lo], by nlinarith only [hBp_hi, h11_lo, hHa_hi],
    by linarith only [hECI_lo], by linarith only [hECI_hi],
    by nlinarith only [hECI_lo, hHa_hi], by nlinarith only [hECI_hi, hHa_lo],
    hw_lo, hw_hi,
    by nlinarith only [hshift_lo, hHa_lo], by nlinarith only [hshift_hi, hHa_hi],
    by nlinarith only [hBp_lo, hECI_hi, hHa_lo], by nlinarith only [hBp_hi, hECI_lo, hHa_hi], ?_⟩
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 9.32270)]
  nlinarith only [hBp_lo, hECI_hi, hHa_lo]

/-! ### 2. Strict all-exponent unbinding of ground-state `Be⁻` (`1s² 2s² 2p ²P`) -/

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

/-! #### Exact orthogonalized `1s(59/16)² 2s_⊥(24/25)²` all-exponent (`∀ b > 0`) proof (`P₂₃`) -/

/-- Minimal univariate rational polynomial arithmetic (coefficient list in ascending degree)
used to certify the degree-23 positive numerator `P₂₃(b_p)` of the orthogonalized `Be⁻`
energy increment over `(a + b_p)⁷ (b_s + b_p)⁹ (a + b_s + 2 b_p)⁷`. -/
def qpolyAdd : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: qpolyAdd p q

def qpolyScale (s : ℚ) (p : List ℚ) : List ℚ := p.map (fun c => s * c)

def qpolyMul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => qpolyAdd (qpolyScale a q) (0 :: qpolyMul p q)

def qpolyPow (p : List ℚ) : ℕ → List ℚ
  | 0 => [1]
  | n + 1 => qpolyMul p (qpolyPow p n)

noncomputable def qpolyEval : List ℚ → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => (a : ℝ) + x * qpolyEval p x

lemma qpolyEval_add (p q : List ℚ) (x : ℝ) :
    qpolyEval (qpolyAdd p q) x = qpolyEval p x + qpolyEval q x := by
  induction p generalizing q with
  | nil => simp [qpolyAdd, qpolyEval]
  | cons a p ih =>
    cases q with
    | nil => simp [qpolyAdd, qpolyEval]
    | cons b q =>
      simp only [qpolyAdd, qpolyEval, ih, Rat.cast_add]
      ring

lemma qpolyEval_scale (s : ℚ) (p : List ℚ) (x : ℝ) :
    qpolyEval (qpolyScale s p) x = (s : ℝ) * qpolyEval p x := by
  induction p with
  | nil => simp [qpolyScale, qpolyEval]
  | cons a p ih =>
    simp only [qpolyScale] at ih ⊢
    simp only [List.map_cons, qpolyEval, ih, Rat.cast_mul]
    ring

lemma qpolyEval_mul (p q : List ℚ) (x : ℝ) :
    qpolyEval (qpolyMul p q) x = qpolyEval p x * qpolyEval q x := by
  induction p with
  | nil => simp [qpolyMul, qpolyEval]
  | cons a p ih =>
    simp only [qpolyMul, qpolyEval_add, qpolyEval_scale, qpolyEval, ih, Rat.cast_zero, zero_add]
    ring

lemma qpolyEval_pow (p : List ℚ) (n : ℕ) (x : ℝ) :
    qpolyEval (qpolyPow p n) x = (qpolyEval p x) ^ n := by
  induction n with
  | zero => simp [qpolyPow, qpolyEval]
  | succ n ih =>
    simp only [qpolyPow, qpolyEval_mul, ih, pow_succ']

lemma qpolyEval_pos_of_all_pos {p : List ℚ} {x : ℝ} (hne : p ≠ [])
    (hall : p.all (fun c => decide (0 < c)) = true) (hx : 0 < x) :
    0 < qpolyEval p x := by
  induction p with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    have ha : (0 : ℝ) < (a : ℝ) := by exact_mod_cast hall.1
    cases rest with
    | nil => simp only [qpolyEval, mul_zero, add_zero]; exact ha
    | cons b rest' =>
      have hrest : 0 < qpolyEval (b :: rest') x := ih (List.cons_ne_nil _ _) hall.2
      simp only [qpolyEval]
      exact add_pos ha (mul_pos hx hrest)

/-- Exact rational weights of the orthogonalized `2s_⊥(24/25) = r e^{-(24/25)r} - c e^{-(59/16)r}`
shell relative to the unified `1s(59/16)` core. -/
def beAnionA : ℚ := 59 / 16
def beAnionBs : ℚ := 24 / 25
def beAnionS : ℚ := beAnionA + beAnionBs
def beAnionCorth : ℚ := 24 * beAnionA ^ 3 / beAnionS ^ 4
def beAnionN1 : ℚ := 1 / (4 * beAnionA ^ 3)
def beAnionN2Raw : ℚ := 3 / (4 * beAnionBs ^ 5)
def beAnionN2 : ℚ :=
  beAnionN2Raw - 12 * beAnionCorth / beAnionS ^ 4 + beAnionCorth ^ 2 * beAnionN1
def beAnionW1 : ℚ := 1 + beAnionCorth ^ 2 * beAnionN1 / beAnionN2
def beAnionW2 : ℚ := beAnionN2Raw / beAnionN2
def beAnionWc : ℚ := -2 * beAnionCorth / beAnionN2

/-- Exact closed-form orthogonalized five-electron `Be⁻` energy increment
`ΔE_orth(b) = E(1s² 2s_⊥² 2p; b) - E_det(Be)` on the unified core `1s(59/16)² 2s_⊥(24/25)²`,
after identical cancellation of the asymptotic `-2b` Coulomb attraction. -/
noncomputable def beAnionOrthDeltaE (b : ℝ) : ℝ :=
  let a : ℝ := (beAnionA : ℝ)
  let bs : ℝ := (beAnionBs : ℝ)
  let s : ℝ := (beAnionS : ℝ)
  let t1s : ℝ := -b ^ 5 * (3 * a + b) / (a + b) ^ 5 - 28 * a ^ 3 * b ^ 5 / (3 * (a + b) ^ 7)
  let t2n : ℝ :=
    -b ^ 5 * (14 * bs ^ 3 + 14 * bs ^ 2 * b + 6 * bs * b ^ 2 + b ^ 3) / (bs + b) ^ 7 -
      370 * bs ^ 5 * b ^ 5 / (9 * (bs + b) ^ 9)
  let jPen : ℝ :=
    -32 * b ^ 5 * (21 * s ^ 3 + 70 * s ^ 2 * b + 68 * s * b ^ 2 + 24 * b ^ 3) /
      (s ^ 4 * (s + 2 * b) ^ 7)
  let kCross : ℝ :=
    (4 / 9 : ℝ) * b ^ 5 / (s + 2 * b) ^ 7 *
      (48 * ((a + b) ^ 2 + 7 * (bs + b) * (a + b) + 21 * (bs + b) ^ 2) / (bs + b) ^ 3 +
        120 * ((bs + b) + 7 * (a + b)) / (a + b) ^ 2)
  b ^ 2 / 2 + (beAnionW1 : ℝ) * t1s + (beAnionW2 : ℝ) * t2n + (beAnionWc : ℝ) * (jPen - kCross)

/-- Rational version of `beAnionOrthDeltaE` for exact `decide +kernel` equivalence against the
computable Slater evaluator `beAnionDeltaQ`. -/
def beAnionOrthDeltaQ (b : ℚ) : ℚ :=
  let a := beAnionA
  let bs := beAnionBs
  let s := beAnionS
  let t1s := -b ^ 5 * (3 * a + b) / (a + b) ^ 5 - 28 * a ^ 3 * b ^ 5 / (3 * (a + b) ^ 7)
  let t2n :=
    -b ^ 5 * (14 * bs ^ 3 + 14 * bs ^ 2 * b + 6 * bs * b ^ 2 + b ^ 3) / (bs + b) ^ 7 -
      370 * bs ^ 5 * b ^ 5 / (9 * (bs + b) ^ 9)
  let jPen :=
    -32 * b ^ 5 * (21 * s ^ 3 + 70 * s ^ 2 * b + 68 * s * b ^ 2 + 24 * b ^ 3) /
      (s ^ 4 * (s + 2 * b) ^ 7)
  let kCross :=
    (4 / 9 : ℚ) * b ^ 5 / (s + 2 * b) ^ 7 *
      (48 * ((a + b) ^ 2 + 7 * (bs + b) * (a + b) + 21 * (bs + b) ^ 2) / (bs + b) ^ 3 +
        120 * ((bs + b) + 7 * (a + b)) / (a + b) ^ 2)
  b ^ 2 / 2 + beAnionW1 * t1s + beAnionW2 * t2n + beAnionWc * (jPen - kCross)

/-- Exact degree-23 numerator polynomial `P₂₃(b)` satisfying
`beAnionOrthDeltaE b = b² P₂₃(b) / ((a + b)⁷ (b_s + b)⁹ (a + b_s + 2b)⁷)`. -/
def beAnionP23 : List ℚ :=
  let a := beAnionA
  let bs := beAnionBs
  let s := beAnionS
  let pV : List ℚ := [a, 1]            -- a + b
  let pU : List ℚ := [bs, 1]           -- bs + b
  let pW : List ℚ := [s, 2]            -- s + 2b
  let pB3 : List ℚ := [0, 0, 0, 1]     -- b³
  let pKin := qpolyScale (1 / 2) (qpolyMul (qpolyMul (qpolyPow pV 7) (qpolyPow pU 9)) (qpolyPow pW 7))
  let p1sA := qpolyScale (-beAnionW1)
    (qpolyMul pB3 (qpolyMul [3 * a, 1] (qpolyMul (qpolyPow pV 2) (qpolyMul (qpolyPow pU 9) (qpolyPow pW 7)))))
  let p1sB := qpolyScale (-beAnionW1 * 28 * a ^ 3 / 3)
    (qpolyMul pB3 (qpolyMul (qpolyPow pU 9) (qpolyPow pW 7)))
  let p2nA := qpolyScale (-beAnionW2)
    (qpolyMul pB3 (qpolyMul [14 * bs ^ 3, 14 * bs ^ 2, 6 * bs, 1]
      (qpolyMul (qpolyPow pV 7) (qpolyMul (qpolyPow pU 2) (qpolyPow pW 7)))))
  let p2nB := qpolyScale (-beAnionW2 * 370 * bs ^ 5 / 9)
    (qpolyMul pB3 (qpolyMul (qpolyPow pV 7) (qpolyPow pW 7)))
  let pJc := qpolyScale (-beAnionWc * 32 / s ^ 4)
    (qpolyMul pB3 (qpolyMul [21 * s ^ 3, 70 * s ^ 2, 68 * s, 24]
      (qpolyMul (qpolyPow pV 7) (qpolyPow pU 9))))
  let pKc1 := qpolyScale (-beAnionWc * (4 / 9) * 48)
    (qpolyMul pB3 (qpolyMul
      (qpolyAdd (qpolyPow pV 2) (qpolyAdd (qpolyScale 7 (qpolyMul pU pV)) (qpolyScale 21 (qpolyPow pU 2))))
      (qpolyMul (qpolyPow pV 7) (qpolyPow pU 6))))
  let pKc2 := qpolyScale (-beAnionWc * (4 / 9) * 120)
    (qpolyMul pB3 (qpolyMul (qpolyAdd pU (qpolyScale 7 pV))
      (qpolyMul (qpolyPow pV 5) (qpolyPow pU 9))))
  qpolyAdd pKin (qpolyAdd p1sA (qpolyAdd p1sB (qpolyAdd p2nA (qpolyAdd p2nB
    (qpolyAdd pJc (qpolyAdd pKc1 pKc2))))))

/-- Exact five-electron `Be⁻` (`1s² 2s² 2p ²P`) energy increment above neutral `Be`
on the orthogonalized unified core `1s(59/16)² 2s_⊥(24/25)²`. -/
def beAnionDeltaQ (bp : ℚ) : ℚ :=
  let Rp : RadPoly := [(1, 1, bp)]
  radOneElec Rp 1 4 + 2 * radJ beOrb1s Rp - radK beOrb1s Rp 1 +
    2 * radJ beOrb2sI Rp - radK beOrb2sI Rp 1

/-- Exact rational certification that:
1. The closed-form orthogonalized formula `beAnionOrthDeltaQ` matches the Slater evaluator
   `beAnionDeltaQ` identically across test exponents;
2. The cleared numerator polynomial `beAnionP23` has exactly 24 coefficients (degree 23),
   every single coefficient is strictly positive, and its `b → 0⁺` limit equals `1/2`. -/
theorem beryllium_anion_orth_poly_exact :
    beAnionOrthDeltaQ (1 / 20) = beAnionDeltaQ (1 / 20) ∧
    beAnionOrthDeltaQ (1 / 10) = beAnionDeltaQ (1 / 10) ∧
    beAnionOrthDeltaQ (1 / 2) = beAnionDeltaQ (1 / 2) ∧
    beAnionOrthDeltaQ 1 = beAnionDeltaQ 1 ∧
    beAnionOrthDeltaQ 2 = beAnionDeltaQ 2 ∧
    beAnionP23.length = 24 ∧
    beAnionP23.all (fun c => decide (0 < c)) = true ∧
    beAnionP23.headD 0 = (1 / 2 : ℚ) * beAnionA ^ 7 * beAnionBs ^ 9 * beAnionS ^ 7 := by
  decide +kernel

/-- Global all-exponent (`∀ b > 0`) unbinding theorem for the orthogonalized five-electron
determinant `Be⁻` (`1s² 2s_⊥² 2p ²P`) on the unified neutral core `1s(59/16)² 2s_⊥(24/25)²`:
`beAnionOrthDeltaE b = b² P₂₃(b) / ((a + b)⁷ (b_s + b)⁹ (a + b_s + 2b)⁷) > 0` for **every**
real radial exponent `b > 0`. -/
theorem beryllium_anion_orthogonalized_strictly_unbound_all_b {b : ℝ} (hb : 0 < b) :
    0 < beAnionOrthDeltaE b := by
  have ha_pos : (0 : ℝ) < (beAnionA : ℝ) := by norm_num [beAnionA]
  have hbs_pos : (0 : ℝ) < (beAnionBs : ℝ) := by norm_num [beAnionBs]
  have hs_pos : (0 : ℝ) < (beAnionS : ℝ) := by norm_num [beAnionS, beAnionA, beAnionBs]
  have hv_pos : (0 : ℝ) < (beAnionA : ℝ) + b := add_pos ha_pos hb
  have hu_pos : (0 : ℝ) < (beAnionBs : ℝ) + b := add_pos hbs_pos hb
  have hw_pos : (0 : ℝ) < (beAnionS : ℝ) + 2 * b := by linarith
  have hden_pos :
      0 < ((beAnionA : ℝ) + b) ^ 7 * ((beAnionBs : ℝ) + b) ^ 9 * ((beAnionS : ℝ) + 2 * b) ^ 7 := by
    positivity
  have hfact :
      beAnionOrthDeltaE b =
        b ^ 2 * qpolyEval beAnionP23 b /
          (((beAnionA : ℝ) + b) ^ 7 * ((beAnionBs : ℝ) + b) ^ 9 * ((beAnionS : ℝ) + 2 * b) ^ 7) := by
    unfold beAnionOrthDeltaE beAnionP23
    dsimp only
    have hpV : qpolyEval [beAnionA, 1] b = (beAnionA : ℝ) + b := by
      simp only [qpolyEval, Rat.cast_one, mul_zero, add_zero, mul_one]
    have hpU : qpolyEval [beAnionBs, 1] b = (beAnionBs : ℝ) + b := by
      simp only [qpolyEval, Rat.cast_one, mul_zero, add_zero, mul_one]
    have hpW : qpolyEval [beAnionS, 2] b = (beAnionS : ℝ) + 2 * b := by
      simp only [qpolyEval, Rat.cast_ofNat, mul_zero, add_zero]; ring
    have hpB3 : qpolyEval [0, 0, 0, 1] b = b ^ 3 := by
      simp only [qpolyEval, Rat.cast_zero, Rat.cast_one]; ring
    simp only [qpolyEval_add, qpolyEval_scale, qpolyEval_mul, qpolyEval_pow,
      hpV, hpU, hpW, hpB3]
    simp only [qpolyEval, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div,
      Rat.cast_pow, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
    have hV_ne : (beAnionA : ℝ) + b ≠ 0 := hv_pos.ne'
    have hU_ne : (beAnionBs : ℝ) + b ≠ 0 := hu_pos.ne'
    have hW_ne : (beAnionS : ℝ) + 2 * b ≠ 0 := hw_pos.ne'
    have hs_ne : (beAnionS : ℝ) ≠ 0 := hs_pos.ne'
    generalize (beAnionA : ℝ) + b = V at hV_ne ⊢
    generalize (beAnionBs : ℝ) + b = U at hU_ne ⊢
    generalize (beAnionS : ℝ) + 2 * b = W at hW_ne ⊢
    generalize (beAnionA : ℝ) = a
    generalize (beAnionBs : ℝ) = bs
    generalize (beAnionS : ℝ) = s at hs_ne ⊢
    generalize (beAnionW1 : ℝ) = w1
    generalize (beAnionW2 : ℝ) = w2
    generalize (beAnionWc : ℝ) = wc
    field_simp [hV_ne, hU_ne, hW_ne, hs_ne]
    ring
  rw [hfact]
  have hne : beAnionP23 ≠ [] := by
    intro h; have hlen := beryllium_anion_orth_poly_exact.2.2.2.2.2.1; rw [h] at hlen; simp at hlen
  have hP23_pos : 0 < qpolyEval beAnionP23 b :=
    qpolyEval_pos_of_all_pos hne beryllium_anion_orth_poly_exact.2.2.2.2.2.2.1 hb
  exact div_pos (mul_pos (pow_pos hb 2) hP23_pos) hden_pos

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
`E_val(2p3d ¹P) = F⁰ + (1/5) F² + (1/15) G¹ + (9/35) G³`,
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
and signature spectral wavelengths of neutral `Be I`, referenced directly to the certified
`2 × 2` CI ground energy `beNeutralCI_E`. -/
theorem beryllium_neutral_spectrum_ordering_and_wavelengths :
    let E_21S : ℝ := beNeutralCI_E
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
      6.580 < (E_33S - E_21S) * beHa9 ∧ (E_33S - E_21S) * beHa9 < 6.583 ∧
      6.940 < (E_31S - E_21S) * beHa9 ∧ (E_31S - E_21S) * beHa9 < 6.943 ∧
      216.1 < beHcNm / ((E_1P_CI - E_21S) * beHa9) ∧ beHcNm / ((E_1P_CI - E_21S) * beHa9) < 216.5 ∧
      424.6 < beHcNm / ((E_23P - E_21S) * beHa9) ∧ beHcNm / ((E_23P - E_21S) * beHa9) < 425.0 ∧
      338.4 < beHcNm / ((E_33S - E_23P) * beHa9) ∧ beHcNm / ((E_33S - E_23P) * beHa9) < 338.7 := by
  dsimp only
  obtain ⟨hthr_lo, hthr_hi⟩ := beII_2s_bounds
  obtain ⟨h21S_lo, h21S_hi, _⟩ := beNeutralCI_E_and_w2p_bounds
  obtain ⟨h23P_lo_q, h23P_hi_q, _, _, h11_lo_q, h11_hi_q, h22_lo_q, h22_hi_q,
      h12_lo_q, h12_hi_q, h33S_lo_q, h33S_hi_q, h31S_lo_q, h31S_hi_q⟩ :=
    beryllium_neutral_excited_slater_exact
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
  obtain ⟨hHa_lo, hHa_hi⟩ := beHa9_bounds
  set disc := ((be1PH11 : ℝ) - (be1PH22 : ℝ)) ^ 2 + 4 * (be1PH12Sq : ℝ)
  have hdiff_lo : (-0.44875 : ℝ) < (be1PH11 : ℝ) - (be1PH22 : ℝ) := by linarith only [h11_lo, h22_hi]
  have hdiff_hi : (be1PH11 : ℝ) - (be1PH22 : ℝ) < (-0.44873 : ℝ) := by linarith only [h11_hi, h22_lo]
  have hdisc_lo : (0.51009 : ℝ) ^ 2 < disc := by dsimp only [disc]; nlinarith only [hdiff_lo, hdiff_hi, h12_lo]
  have hdisc_hi : disc < (0.51020 : ℝ) ^ 2 := by dsimp only [disc]; nlinarith only [hdiff_lo, hdiff_hi, h12_hi]
  have hsqrt_lo : (0.51009 : ℝ) < Real.sqrt disc := lt_sqrt_of_sq_lt (by norm_num) hdisc_lo
  have hsqrt_hi : Real.sqrt disc < (0.51020 : ℝ) :=
    sqrt_lt_of_lt_sq (by linarith only [hdisc_lo, show (0 : ℝ) ≤ (0.51009 : ℝ) ^ 2 by norm_num])
      (by norm_num) hdisc_hi
  set E1P := ((be1PH11 : ℝ) + (be1PH22 : ℝ) - Real.sqrt disc) / 2
  have h1P_lo : (-14.38895 : ℝ) < E1P := by dsimp only [E1P]; linarith only [h11_lo, h22_lo, hsqrt_hi]
  have h1P_hi : E1P < (-14.38885 : ℝ) := by dsimp only [E1P]; linarith only [h11_hi, h22_hi, hsqrt_lo]
  have hlam1 := beWavelength_bounds (dE := E1P - beNeutralCI_E) (dE_lo := 0.21060) (dE_hi := 0.21074)
    (lam_lo := 216.1) (lam_hi := 216.5) (by norm_num) (by linarith only [h1P_lo, h21S_hi])
    (by linarith only [h1P_hi, h21S_lo]) (by norm_num) (by norm_num) (by norm_num)
  have hlam2 := beWavelength_bounds
    (dE := (be2s2pEnergy 1 (9 / 10) false : ℝ) - beNeutralCI_E)
    (dE_lo := 0.10724) (dE_hi := 0.10729)
    (lam_lo := 424.6) (lam_hi := 425.0) (by norm_num) (by linarith only [h23P_lo, h21S_hi])
    (by linarith only [h23P_hi, h21S_lo]) (by norm_num) (by norm_num) (by norm_num)
  have hlam3 := beWavelength_bounds
    (dE := (be2s3sEnergy (21 / 20) (12 / 25) false : ℝ) - (be2s2pEnergy 1 (9 / 10) false : ℝ))
    (dE_lo := 0.13458) (dE_hi := 0.13460)
    (lam_lo := 338.4) (lam_hi := 338.7) (by norm_num) (by linarith only [h33S_lo, h23P_hi])
    (by linarith only [h33S_hi, h23P_lo]) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by linarith only [h1P_lo], by linarith only [h1P_hi],
    by linarith only [h21S_hi, h23P_lo], by linarith only [h23P_hi, h1P_lo],
    by linarith only [h1P_hi, h33S_lo], by linarith only [h33S_hi, h31S_lo],
    by linarith only [h31S_hi, hthr_lo], by linarith only [hthr_hi],
    by nlinarith only [h23P_lo, h21S_hi, hHa_lo], by nlinarith only [h23P_hi, h21S_lo, hHa_hi],
    by nlinarith only [h1P_lo, h21S_hi, hHa_lo], by nlinarith only [h1P_hi, h21S_lo, hHa_hi],
    by nlinarith only [h33S_lo, h21S_hi, hHa_lo], by nlinarith only [h33S_hi, h21S_lo, hHa_hi],
    by nlinarith only [h31S_lo, h21S_hi, hHa_lo], by nlinarith only [h31S_hi, h21S_lo, hHa_hi],
    hlam1.1, hlam1.2, hlam2.1, hlam2.2, hlam3.1, hlam3.2⟩

/-! ### 4. Destructive `2s²–2p²` CI dipole interference and `2¹P₁` radiative lifetime -/

/-- Single-configuration `2s2p ¹P` orbitals `(b_s' = 11/10, b_p' = 1/2)` and exact squared
radial transition amplitudes `⟨2s_CI|2s'⟩² ⟨2s_CI|r|2p'⟩²` and
`(1/3) ⟨2p_CI|2p'⟩² ⟨2p_CI|r|2s'⟩²`. -/
def beOrb2s1P : RadPoly := wilsonOrb2s beCoreExpQ (11 / 10)
def beOrb2p1P : RadPoly := [(1, 1, 1 / 2)]

def beDipTerm1SqQ : ℚ :=
  (radOverlap beOrb2sI beOrb2s1P ^ 2 / (radNormSq beOrb2sI * radNormSq beOrb2s1P)) *
    radDipoleSq beOrb2sI beOrb2p1P

def beDipTerm2SqQ : ℚ :=
  (1 / 3 : ℚ) *
    (radOverlap beOrb2pCI beOrb2p1P ^ 2 / (radNormSq beOrb2pCI * radNormSq beOrb2p1P)) *
    radDipoleSq beOrb2pCI beOrb2s1P

/-- Exact rational verification of the two `2¹S₀ → 2¹P₁` radial dipole channels directly from
the Slater orbitals (`D_unc² ≈ 7.0035 a₀²`, `((1/√3) ⟨2p|2p'⟩ ⟨2p|r|2s'⟩)² ≈ 1.0607 a₀²`). -/
theorem beryllium_neutral_dipole_channels_exact :
    (7.003 : ℚ) < beDipTerm1SqQ ∧ beDipTerm1SqQ < 7.004 ∧
    (1.060 : ℚ) < beDipTerm2SqQ ∧ beDipTerm2SqQ < 1.061 := by
  decide +kernel

/-- Shared certified `2¹S₀ → 2¹P₁` CI dipole amplitude and NIST-interval oscillator strength,
reused in `BerylliumResponse` for neutral `Be` static polarizability. -/
noncomputable abbrev beNeutralD_unc : ℝ := Real.sqrt (beDipTerm1SqQ : ℝ)

noncomputable abbrev beNeutralD_ci : ℝ :=
  Real.sqrt (1 - beNeutralCI_w2p) * Real.sqrt (beDipTerm1SqQ : ℝ) -
    Real.sqrt beNeutralCI_w2p * Real.sqrt (beDipTerm2SqQ : ℝ)

noncomputable abbrev beNeutral_dE_nist : ℝ := 42565.35 * beCmToEv / beHa9

noncomputable abbrev beNeutral_f_ci_nist : ℝ :=
  (4 / 3 : ℝ) * beNeutral_dE_nist * beNeutralD_ci ^ 2

lemma beNeutral_dipole_amplitude_bounds :
    (2.6463 : ℝ) < beNeutralD_unc ∧ beNeutralD_unc < 2.6466 ∧
      2.197 < beNeutralD_ci ∧ beNeutralD_ci < 2.200 := by
  obtain ⟨ht1_lo_q, ht1_hi_q, ht2_lo_q, ht2_hi_q⟩ := beryllium_neutral_dipole_channels_exact
  have ht1_lo := rat_lt_realCast (x := (7.003 : ℝ)) (by norm_num) ht1_lo_q
  have ht1_hi := realCast_lt_rat ht1_hi_q (x := (7.004 : ℝ)) (by norm_num)
  have ht2_lo := rat_lt_realCast (x := (1.060 : ℝ)) (by norm_num) ht2_lo_q
  have ht2_hi := realCast_lt_rat ht2_hi_q (x := (1.061 : ℝ)) (by norm_num)
  obtain ⟨_, _, _, _, hw_lo, hw_hi⟩ := beNeutralCI_E_and_w2p_bounds
  have hd1_lo : (2.6463 : ℝ) < Real.sqrt (beDipTerm1SqQ : ℝ) :=
    lt_sqrt_of_sq_lt (by norm_num) (by linarith only [ht1_lo, show (2.6463 : ℝ) ^ 2 < 7.003 by norm_num])
  have hd1_hi : Real.sqrt (beDipTerm1SqQ : ℝ) < (2.6466 : ℝ) :=
    sqrt_lt_of_lt_sq (by linarith only [ht1_lo]) (by norm_num)
      (by linarith only [ht1_hi, show (7.004 : ℝ) < 2.6466 ^ 2 by norm_num])
  have hd2_lo : (1.0295 : ℝ) < Real.sqrt (beDipTerm2SqQ : ℝ) :=
    lt_sqrt_of_sq_lt (by norm_num) (by linarith only [ht2_lo, show (1.0295 : ℝ) ^ 2 < 1.060 by norm_num])
  have hd2_hi : Real.sqrt (beDipTerm2SqQ : ℝ) < (1.0301 : ℝ) :=
    sqrt_lt_of_lt_sq (by linarith only [ht2_lo]) (by norm_num)
      (by linarith only [ht2_hi, show (1.061 : ℝ) < 1.0301 ^ 2 by norm_num])
  have hc1_lo : (0.9509 : ℝ) < Real.sqrt (1 - beNeutralCI_w2p) :=
    lt_sqrt_of_sq_lt (by norm_num) (by linarith only [hw_hi, show (0.9509 : ℝ) ^ 2 < 1 - 0.0956 by norm_num])
  have hc1_hi : Real.sqrt (1 - beNeutralCI_w2p) < (0.9512 : ℝ) :=
    sqrt_lt_of_lt_sq (by linarith only [hw_hi]) (by norm_num)
      (by linarith only [hw_lo, show (1 - 0.0954 : ℝ) < 0.9512 ^ 2 by norm_num])
  have hc2_lo : (0.3088 : ℝ) < Real.sqrt beNeutralCI_w2p :=
    lt_sqrt_of_sq_lt (by norm_num) (by linarith only [hw_lo, show (0.3088 : ℝ) ^ 2 < 0.0954 by norm_num])
  have hc2_hi : Real.sqrt beNeutralCI_w2p < (0.3092 : ℝ) :=
    sqrt_lt_of_lt_sq (by linarith only [hw_lo]) (by norm_num)
      (by linarith only [hw_hi, show (0.0956 : ℝ) < 0.3092 ^ 2 by norm_num])
  have hp1_lo : (0.9509 * 2.6463 : ℝ) < Real.sqrt (1 - beNeutralCI_w2p) * Real.sqrt (beDipTerm1SqQ : ℝ) :=
    mul_lt_mul'' hc1_lo hd1_lo (by norm_num) (by norm_num)
  have hp1_hi : Real.sqrt (1 - beNeutralCI_w2p) * Real.sqrt (beDipTerm1SqQ : ℝ) < (0.9512 * 2.6466 : ℝ) :=
    mul_lt_mul'' hc1_hi hd1_hi (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hp2_lo : (0.3088 * 1.0295 : ℝ) < Real.sqrt beNeutralCI_w2p * Real.sqrt (beDipTerm2SqQ : ℝ) :=
    mul_lt_mul'' hc2_lo hd2_lo (by norm_num) (by norm_num)
  have hp2_hi : Real.sqrt beNeutralCI_w2p * Real.sqrt (beDipTerm2SqQ : ℝ) < (0.3092 * 1.0301 : ℝ) :=
    mul_lt_mul'' hc2_hi hd2_hi (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact ⟨hd1_lo, hd1_hi, by dsimp only [beNeutralD_ci]; linarith only [hp1_lo, hp2_hi],
    by dsimp only [beNeutralD_ci]; linarith only [hp1_hi, hp2_lo]⟩

/-- Destructive `2s²–2p²` CI interference computed directly from the certified Slater dipole
channels and CI weights suppresses the `2¹S₀ → 2¹P₁` oscillator strength by `~31%`
(`(D_ci / D_unc)² ∈ (0.689, 0.692)`), lowering `f_unc ∈ (2.13, 2.14)` down to
`f_ci_dst ∈ (1.47, 1.48)` (at `E(2s2p ¹P) - E_CI`) and `f_ci_nist ∈ (1.24, 1.26)` (at NIST `ΔE`),
bracketing the correlated benchmark `f = 1.375` (`τ = 1.805 ns`, `Γ/(2π) = 88.2 MHz`). -/
theorem beryllium_neutral_ci_dipole_interference_and_lifetime :
    let dE_dst : ℝ := (be2s2pEnergy (11 / 10) (1 / 2) true : ℝ) - beNeutralCI_E
    let f_unc : ℝ := (4 / 3 : ℝ) * dE_dst * beNeutralD_unc ^ 2
    let f_ci_dst : ℝ := (4 / 3 : ℝ) * dE_dst * beNeutralD_ci ^ 2
    let A_corr : ℝ := beRadRatePref * beNeutral_dE_nist ^ 2 * 1.375
    0.689 < (beNeutralD_ci / beNeutralD_unc) ^ 2 ∧ (beNeutralD_ci / beNeutralD_unc) ^ 2 < 0.692 ∧
      2.13 < f_unc ∧ f_unc < 2.14 ∧
      1.47 < f_ci_dst ∧ f_ci_dst < 1.48 ∧
      1.24 < beNeutral_f_ci_nist ∧ beNeutral_f_ci_nist < 1.26 ∧
      beNeutral_f_ci_nist < 1.375 ∧ 1.375 < f_ci_dst ∧
      1.80e-9 < 1 / A_corr ∧ 1 / A_corr < 1.81e-9 ∧
      88.0e6 < A_corr / (2 * π) ∧ A_corr / (2 * π) < 88.4e6 := by
  dsimp only
  obtain ⟨_, _, h1P_lo_q, h1P_hi_q, _⟩ := beryllium_neutral_excited_slater_exact
  have h1P_lo := rat_lt_realCast (x := (-14.37095 : ℝ)) (by norm_num) h1P_lo_q
  have h1P_hi := realCast_lt_rat h1P_hi_q (x := (-14.37093 : ℝ)) (by norm_num)
  obtain ⟨hECI_lo, hECI_hi, _⟩ := beNeutralCI_E_and_w2p_bounds
  obtain ⟨hDunc_lo, hDunc_hi, hDci_lo, hDci_hi⟩ := beNeutral_dipole_amplitude_bounds
  obtain ⟨hpref_lo, hpref_hi⟩ := beRadRatePref_bounds
  have hdEd_lo : (0.22860 : ℝ) < (be2s2pEnergy (11 / 10) (1 / 2) true : ℝ) - beNeutralCI_E := by
    linarith only [h1P_lo, hECI_hi]
  have hdEd_hi : (be2s2pEnergy (11 / 10) (1 / 2) true : ℝ) - beNeutralCI_E < (0.22866 : ℝ) := by
    linarith only [h1P_hi, hECI_lo]
  have hdEn_lo : (0.19393 : ℝ) < beNeutral_dE_nist := by norm_num [beNeutral_dE_nist]
  have hdEn_hi : beNeutral_dE_nist < (0.19396 : ℝ) := by norm_num [beNeutral_dE_nist]
  have hDunc2_lo : (2.6463 : ℝ) ^ 2 < beNeutralD_unc ^ 2 := by nlinarith only [hDunc_lo]
  have hDunc2_hi : beNeutralD_unc ^ 2 < (2.6466 : ℝ) ^ 2 := by nlinarith only [hDunc_lo, hDunc_hi]
  have hDci2_lo : (2.197 : ℝ) ^ 2 < beNeutralD_ci ^ 2 := by nlinarith only [hDci_lo]
  have hDci2_hi : beNeutralD_ci ^ 2 < (2.200 : ℝ) ^ 2 := by nlinarith only [hDci_lo, hDci_hi]
  have hDunc_pos : (0 : ℝ) < beNeutralD_unc := by linarith only [hDunc_lo]
  have hrat_lo : (0.689 : ℝ) < (beNeutralD_ci / beNeutralD_unc) ^ 2 := by
    rw [div_pow, lt_div_iff₀ (pow_pos hDunc_pos 2)]; nlinarith only [hDci2_lo, hDunc2_hi]
  have hrat_hi : (beNeutralD_ci / beNeutralD_unc) ^ 2 < (0.692 : ℝ) := by
    rw [div_pow, div_lt_iff₀ (pow_pos hDunc_pos 2)]; nlinarith only [hDci2_hi, hDunc2_lo]
  have hf_unc_lo : (2.13 : ℝ) < (4 / 3 : ℝ) * ((be2s2pEnergy (11 / 10) (1 / 2) true : ℝ) - beNeutralCI_E) *
      beNeutralD_unc ^ 2 := by nlinarith only [hdEd_lo, hDunc2_lo]
  have hf_unc_hi : (4 / 3 : ℝ) * ((be2s2pEnergy (11 / 10) (1 / 2) true : ℝ) - beNeutralCI_E) *
      beNeutralD_unc ^ 2 < (2.14 : ℝ) := by nlinarith only [hdEd_lo, hdEd_hi, hDunc2_lo, hDunc2_hi]
  have hf_cid_lo : (1.47 : ℝ) < (4 / 3 : ℝ) * ((be2s2pEnergy (11 / 10) (1 / 2) true : ℝ) - beNeutralCI_E) *
      beNeutralD_ci ^ 2 := by nlinarith only [hdEd_lo, hDci2_lo]
  have hf_cid_hi : (4 / 3 : ℝ) * ((be2s2pEnergy (11 / 10) (1 / 2) true : ℝ) - beNeutralCI_E) *
      beNeutralD_ci ^ 2 < (1.48 : ℝ) := by nlinarith only [hdEd_lo, hdEd_hi, hDci2_lo, hDci2_hi]
  have hf_cin_lo : (1.24 : ℝ) < beNeutral_f_ci_nist := by
    dsimp only [beNeutral_f_ci_nist]; nlinarith only [hdEn_lo, hDci2_lo]
  have hf_cin_hi : beNeutral_f_ci_nist < (1.26 : ℝ) := by
    dsimp only [beNeutral_f_ci_nist]; nlinarith only [hdEn_lo, hdEn_hi, hDci2_lo, hDci2_hi]
  have hpi_lo : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := pi_lt_d6
  have hA_lo : (5.533e8 : ℝ) < beRadRatePref * beNeutral_dE_nist ^ 2 * 1.375 := by
    rw [mul_assoc]
    have hsq : (0.19393 : ℝ) ^ 2 * 1.375 < beNeutral_dE_nist ^ 2 * 1.375 := by nlinarith only [hdEn_lo]
    exact lt_trans (by norm_num) (mul_lt_mul'' hpref_lo hsq (by positivity) (by positivity))
  have hA_hi : beRadRatePref * beNeutral_dE_nist ^ 2 * 1.375 < (5.547e8 : ℝ) := by
    rw [mul_assoc]
    have hsq : beNeutral_dE_nist ^ 2 * 1.375 < (0.19396 : ℝ) ^ 2 * 1.375 := by
      nlinarith only [hdEn_lo, hdEn_hi]
    exact lt_trans (mul_lt_mul'' hpref_hi hsq (by positivity) (by positivity)) (by norm_num)
  have hA_pos : 0 < beRadRatePref * beNeutral_dE_nist ^ 2 * 1.375 := lt_trans (by norm_num) hA_lo
  refine ⟨hrat_lo, hrat_hi, hf_unc_lo, hf_unc_hi, hf_cid_lo, hf_cid_hi, hf_cin_lo, hf_cin_hi,
    by linarith only [hf_cin_hi], by linarith only [hf_cid_lo], ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hA_pos]; linarith only [hA_hi]
  · rw [div_lt_iff₀ hA_pos]; linarith only [hA_lo]
  · rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)]; nlinarith only [hA_lo, hpi_hi]
  · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * π)]; nlinarith only [hA_hi, hpi_lo]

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
  obtain ⟨_, _, _, hvr_lo_q, hvr_hi_q, hvu_lo_q, hvu_hi_q, _⟩ := beryllium_hyperfine_uhf_exact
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
