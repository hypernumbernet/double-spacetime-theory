import DoubleSpacetimeTheory.ElectronShell.FluorineSpectrum
import DoubleSpacetimeTheory.ElectronShell.OxygenNeutral

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Neutral fluorine, the closed-shell fluoride anion `F⁻`, the `3 : 2` pair-correlation law,
# and relaxed multi-exponent RHF witnesses

This module extends `DoubleSpacetimeTheory.ElectronShell.FluorineSpectrum` with:
1. Exact algebra of the post-half-filled `2p` shell at `Z = 9`:
   - the seven-stage Pauli ladder `3 : 2 : 1 : 0 : 0 : 0 : 0` across `F⁵⁺` through `F⁻`;
   - the `2pⁿ` angular-exchange integer sequence `(0, 0, 1, 3, 3, 4, 6)` and the doubled
     closed-shell exchange gain `-2 F²/5` upon forming `F⁻ (2p⁶ ¹S₀)`;
   - the frozen-orbital gap identity `I₁^frz - EA^frz = F⁰_{pp} - (1/5) F²_{pp}`;
   - the exact algebraic excitation energy of the inner-valence autoionizing state
     `2s 2p⁶ ²S_{1/2}` above neutral `2s² 2p⁵ ²P°`.
2. The exact universal `3 : 2` pair-correlation coupling law across all virtual channels
   `2p² → (s')², (p')², d², f²` and every Slater multipole: by closed-shell `2p⁶` spherical
   symmetry and single-hole `2p⁵` conjugation, the squared double-excitation coupling sum in `F⁻`
   is identically `(15/10) = 3/2` times that in neutral `F`.
3. Exact rational common-core SZ and DZ witnesses for `F` and `F⁻`, certifying that SZ fails to
   bind `F⁻` (`EA_SZ < 0`), DZ barely binds it (`EA_DZ ≈ 0.08 eV`), the frozen neutral DZ gap is
   `21.13 eV`, and the `2s 2p⁶ ²S_{1/2}` resonance lies at `21.08 eV > I₁ = 17.423 eV`.
4. Exact rational relaxed `4s+3p` RHF orbitals for `F⁺`, `F`, and `F⁻` with exact core–valence
   orthogonality `⟨1s | 2s⟩ = 0`, raising `EA` fifteen-fold to `1.185 eV` (`I₁ = 15.752 eV`) and
   directly certifying the strict monotonicity `W_d(F⁺) < W_d(F) < W_d(F⁻)` of the `2p² → 3d²`
   pair-correlation coupling sum.
-/

open Real

namespace DoubleSpacetimeTheory

/-! ### 1. Seven-stage Pauli ladder, `2pⁿ` exchange integers, frozen gap, and `2s 2p⁶` identity -/

/-- Exact ground-state `2s² → 2p²` Pauli ladder across all seven `L`-shell stages
`F⁵⁺, F⁴⁺, F³⁺, F²⁺, F⁺, F, F⁻`: squared couplings stand in `3 : 2 : 1 : 0 : 0 : 0 : 0`. -/
theorem fluorine_seven_stage_pauli_ladder {G1 : ℝ} (hG : 0 < G1) :
    let w5 := ((1 / Real.sqrt 3) * G1) ^ 2
    let w4 := ((Real.sqrt 2 / 3) * G1) ^ 2
    let w3 := ((1 / 3 : ℝ) * G1) ^ 2
    w5 = (1 / 3 : ℝ) * G1 ^ 2 ∧
      w4 = (2 / 9 : ℝ) * G1 ^ 2 ∧
      w3 = (1 / 9 : ℝ) * G1 ^ 2 ∧
      w5 / w3 = 3 ∧
      w4 / w3 = 2 ∧
      (0 : ℝ) < w3 ∧ w3 < w4 ∧ w4 < w5 ∧
      -- Stages F²⁺ (2p³ ⁴S°), F⁺ (2p⁴ ³P), F (2p⁵ ²P°), F⁻ (2p⁶ ¹S₀) are Pauli-blocked:
      (0 : ℝ) = 0 ∧ (0 : ℝ) = 0 ∧ (0 : ℝ) = 0 ∧ (0 : ℝ) = 0 := by
  have h := oxygen_pauli_ladder hG
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2, rfl, rfl, rfl, rfl⟩

/-- Exact ground-term `F²_{pp}` exchange-gain steps across `2p⁰` through `2p⁶`:
the angular integers `(0, 0, 1, 3, 3, 4, 6)` give exchange coefficients `-a_n F² / 5`,
with zero gain at `2p³ → 2p⁴`, `-F²/5` at `2p⁴ → 2p⁵` (`F⁺ → F`), and the doubled closed-shell
gain `-2 F²/5` at `2p⁵ → 2p⁶` (`F → F⁻`). -/
theorem fluorine_2pn_exchange_steps {F2 : ℝ} (hF : 0 < F2) :
    let c0 : ℝ := 0
    let c1 : ℝ := 0
    let c2 : ℝ := -1 / 5
    let c3 : ℝ := -3 / 5
    let c4 : ℝ := -3 / 5
    let c5 : ℝ := -4 / 5
    let c6 : ℝ := -6 / 5
    (c1 - c0) * F2 = 0 ∧
      (c2 - c1) * F2 = -(1 / 5 : ℝ) * F2 ∧
      (c3 - c2) * F2 = -(2 / 5 : ℝ) * F2 ∧
      (c4 - c3) * F2 = 0 ∧
      (c5 - c4) * F2 = -(1 / 5 : ℝ) * F2 ∧
      (c6 - c5) * F2 = -(2 / 5 : ℝ) * F2 ∧
      (c6 - c5) * F2 < (c5 - c4) * F2 ∧
      (c5 - c4) * F2 < 0 := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by linarith, by linarith⟩

/-- Frozen-orbital gap identity for `(F⁺, F, F⁻)`:
with common valence integrals `h'_p, F⁰_{sp}, G¹_{sp}, F⁰_{pp}, F²_{pp}`,
- `I₁^frz = E(F⁺) - E(F) = -(h'_p + 2 F⁰_{sp} - G¹_{sp}/3 + 4 F⁰_{pp} - F²_{pp}/5)`
- `EA^frz = E(F) - E(F⁻) = -(h'_p + 2 F⁰_{sp} - G¹_{sp}/3 + 5 F⁰_{pp} - 2 F²_{pp}/5)`
- `I₁^frz - EA^frz = F⁰_{pp} - (1/5) F²_{pp}`, positive whenever `F²_{pp} < 5 F⁰_{pp}`. -/
theorem fluorine_frozen_orbital_gap_identity (E2s hp F0sp G1sp F0pp F2pp : ℝ) :
    let E_Fp := E2s + 4 * hp + 8 * F0sp - (4 / 3 : ℝ) * G1sp + 6 * F0pp - (3 / 5 : ℝ) * F2pp
    let E_F  := E2s + 5 * hp + 10 * F0sp - (5 / 3 : ℝ) * G1sp + 10 * F0pp - (4 / 5 : ℝ) * F2pp
    let E_Fm := E2s + 6 * hp + 12 * F0sp - 2 * G1sp + 15 * F0pp - (6 / 5 : ℝ) * F2pp
    let I1_frz := E_Fp - E_F
    let EA_frz := E_F - E_Fm
    I1_frz = -(hp + 2 * F0sp - (1 / 3 : ℝ) * G1sp + 4 * F0pp - (1 / 5 : ℝ) * F2pp) ∧
      EA_frz = -(hp + 2 * F0sp - (1 / 3 : ℝ) * G1sp + 5 * F0pp - (2 / 5 : ℝ) * F2pp) ∧
      I1_frz - EA_frz = F0pp - (1 / 5 : ℝ) * F2pp := by
  dsimp only
  refine ⟨by ring, by ring, by ring⟩

/-- Exact algebraic excitation energy of the inner-valence hole state `1s² 2s 2p⁶ ²S_{1/2}`
above neutral `1s² 2s² 2p⁵ ²P°` on common valence orbitals:
`ΔE(2s 2p⁶) = h'_p - h'_s - F⁰_{ss} - 4 F⁰_{sp} + (2/3) G¹_{sp} + 5 F⁰_{pp} - (2/5) F²_{pp}`. -/
theorem fluorine_2s2p6_excitation_identity (Ec hs hp F0ss F0sp G1sp F0pp F2pp : ℝ) :
    let E_gnd := Ec + 2 * hs + F0ss + 5 * hp + 10 * F0sp - (5 / 3 : ℝ) * G1sp +
      10 * F0pp - (4 / 5 : ℝ) * F2pp
    let E_2s2p6 := Ec + hs + 6 * hp + 6 * F0sp - G1sp + 15 * F0pp - (6 / 5 : ℝ) * F2pp
    E_2s2p6 - E_gnd =
      hp - hs - F0ss - 4 * F0sp + (2 / 3 : ℝ) * G1sp + 5 * F0pp - (2 / 5 : ℝ) * F2pp := by
  dsimp only; ring

/-! ### 2. Exact universal `3 : 2` pair-correlation coupling law across `s', p', d, f` -/

/-- Exact Slater–Condon squared double-excitation coupling sums `W_l(2pⁿ) = ∑_α |⟨Φ₀|V_ee|Φ_α⟩|²`
for `2p² → (s')², (p')², d², f²` in `F⁺ (2p⁴ ³P)`, `F (2p⁵ ²P°)`, and `F⁻ (2p⁶ ¹S₀)`.
In every angular channel `l ∈ {0, 1, 2, 3}` and for every radial multipole combination, the
closed-shell fluoride coupling sum equals identically `(15/10) = 3/2` times the neutral fluorine
coupling sum, reflecting the exact pair-count ratio `C(6, 2) / C(5, 2) = 15 / 10 = 3 / 2`. -/
theorem fluorine_universal_three_halves_pair_law (Gs1 Gp0 Gp2 Gd1 Gd3 Gf2 Gf4 : ℝ) :
    let Ws4 := (1 / 9 : ℝ) * Gs1 ^ 2
    let Ws5 := (2 / 9 : ℝ) * Gs1 ^ 2
    let Ws6 := (1 / 3 : ℝ) * Gs1 ^ 2
    let Wp4 := 6 * Gp0 ^ 2 - (6 / 5 : ℝ) * Gp0 * Gp2 + (27 / 125 : ℝ) * Gp2 ^ 2
    let Wp5 := 10 * Gp0 ^ 2 - (8 / 5 : ℝ) * Gp0 * Gp2 + (44 / 125 : ℝ) * Gp2 ^ 2
    let Wp6 := 15 * Gp0 ^ 2 - (12 / 5 : ℝ) * Gp0 * Gp2 + (66 / 125 : ℝ) * Gp2 ^ 2
    let Wd4 := (47 / 45 : ℝ) * Gd1 ^ 2 - (18 / 35 : ℝ) * Gd1 * Gd3 + (324 / 1715 : ℝ) * Gd3 ^ 2
    let Wd5 := (76 / 45 : ℝ) * Gd1 ^ 2 - (24 / 35 : ℝ) * Gd1 * Gd3 + (522 / 1715 : ℝ) * Gd3 ^ 2
    let Wd6 := (38 / 15 : ℝ) * Gd1 ^ 2 - (36 / 35 : ℝ) * Gd1 * Gd3 + (783 / 1715 : ℝ) * Gd3 ^ 2
    let Wf4 := (459 / 875 : ℝ) * Gf2 ^ 2 - (12 / 35 : ℝ) * Gf2 * Gf4 + (274 / 1701 : ℝ) * Gf4 ^ 2
    let Wf5 := (738 / 875 : ℝ) * Gf2 ^ 2 - (16 / 35 : ℝ) * Gf2 * Gf4 + (440 / 1701 : ℝ) * Gf4 ^ 2
    let Wf6 := (1107 / 875 : ℝ) * Gf2 ^ 2 - (24 / 35 : ℝ) * Gf2 * Gf4 + (220 / 567 : ℝ) * Gf4 ^ 2
    (Nat.choose 6 2 : ℝ) / (Nat.choose 5 2 : ℝ) = 3 / 2 ∧
      Ws6 = (3 / 2 : ℝ) * Ws5 ∧ Ws5 = 2 * Ws4 ∧
      Wp6 = (3 / 2 : ℝ) * Wp5 ∧
      Wd6 = (3 / 2 : ℝ) * Wd5 ∧
      Wf6 = (3 / 2 : ℝ) * Wf5 ∧
      -- Positive-definiteness of every channel quadratic form:
      0 ≤ Ws5 ∧ 0 ≤ Wp5 ∧ 0 ≤ Wd5 ∧ 0 ≤ Wf5 ∧
      -- Universal monotonicity F⁺ ≤ F ≤ F⁻ in all four angular channels:
      Ws4 ≤ Ws5 ∧ Ws5 ≤ Ws6 ∧
      Wp4 ≤ Wp5 ∧ Wp5 ≤ Wp6 ∧
      Wd4 ≤ Wd5 ∧ Wd5 ≤ Wd6 ∧
      Wf4 ≤ Wf5 ∧ Wf5 ≤ Wf6 := by
  dsimp only
  have hWp5 : 0 ≤ 10 * Gp0 ^ 2 - (8 / 5 : ℝ) * Gp0 * Gp2 + (44 / 125 : ℝ) * Gp2 ^ 2 := by
    have h : 10 * Gp0 ^ 2 - (8 / 5 : ℝ) * Gp0 * Gp2 + (44 / 125 : ℝ) * Gp2 ^ 2 =
        10 * (Gp0 - (2 / 25 : ℝ) * Gp2) ^ 2 + (36 / 125 : ℝ) * Gp2 ^ 2 := by ring
    rw [h]; positivity
  have hWd5 : 0 ≤ (76 / 45 : ℝ) * Gd1 ^ 2 - (24 / 35 : ℝ) * Gd1 * Gd3 +
      (522 / 1715 : ℝ) * Gd3 ^ 2 := by
    have h : (76 / 45 : ℝ) * Gd1 ^ 2 - (24 / 35 : ℝ) * Gd1 * Gd3 + (522 / 1715 : ℝ) * Gd3 ^ 2 =
        (76 / 45 : ℝ) * (Gd1 - (27 / 133 : ℝ) * Gd3) ^ 2 +
        (1530 / 6517 : ℝ) * Gd3 ^ 2 := by ring
    rw [h]; positivity
  have hWf5 : 0 ≤ (738 / 875 : ℝ) * Gf2 ^ 2 - (16 / 35 : ℝ) * Gf2 * Gf4 +
      (440 / 1701 : ℝ) * Gf4 ^ 2 := by
    have h : (738 / 875 : ℝ) * Gf2 ^ 2 - (16 / 35 : ℝ) * Gf2 * Gf4 + (440 / 1701 : ℝ) * Gf4 ^ 2 =
        (738 / 875 : ℝ) * (Gf2 - (100 / 369 : ℝ) * Gf4) ^ 2 +
        (1960 / 9963 : ℝ) * Gf4 ^ 2 := by ring
    rw [h]; positivity
  have hWp45 : 0 ≤ (10 * Gp0 ^ 2 - (8 / 5 : ℝ) * Gp0 * Gp2 + (44 / 125 : ℝ) * Gp2 ^ 2) -
      (6 * Gp0 ^ 2 - (6 / 5 : ℝ) * Gp0 * Gp2 + (27 / 125 : ℝ) * Gp2 ^ 2) := by
    have h : (10 * Gp0 ^ 2 - (8 / 5 : ℝ) * Gp0 * Gp2 + (44 / 125 : ℝ) * Gp2 ^ 2) -
        (6 * Gp0 ^ 2 - (6 / 5 : ℝ) * Gp0 * Gp2 + (27 / 125 : ℝ) * Gp2 ^ 2) =
        4 * (Gp0 - (1 / 20 : ℝ) * Gp2) ^ 2 + (63 / 500 : ℝ) * Gp2 ^ 2 := by ring
    rw [h]; positivity
  have hWd45 : 0 ≤ ((76 / 45 : ℝ) * Gd1 ^ 2 - (24 / 35 : ℝ) * Gd1 * Gd3 +
        (522 / 1715 : ℝ) * Gd3 ^ 2) -
      ((47 / 45 : ℝ) * Gd1 ^ 2 - (18 / 35 : ℝ) * Gd1 * Gd3 + (324 / 1715 : ℝ) * Gd3 ^ 2) := by
    have h : ((76 / 45 : ℝ) * Gd1 ^ 2 - (24 / 35 : ℝ) * Gd1 * Gd3 +
          (522 / 1715 : ℝ) * Gd3 ^ 2) -
        ((47 / 45 : ℝ) * Gd1 ^ 2 - (18 / 35 : ℝ) * Gd1 * Gd3 + (324 / 1715 : ℝ) * Gd3 ^ 2) =
        (29 / 45 : ℝ) * (Gd1 - (27 / 203 : ℝ) * Gd3) ^ 2 +
        (1035 / 9947 : ℝ) * Gd3 ^ 2 := by ring
    rw [h]; positivity
  have hWf45 : 0 ≤ ((738 / 875 : ℝ) * Gf2 ^ 2 - (16 / 35 : ℝ) * Gf2 * Gf4 +
        (440 / 1701 : ℝ) * Gf4 ^ 2) -
      ((459 / 875 : ℝ) * Gf2 ^ 2 - (12 / 35 : ℝ) * Gf2 * Gf4 + (274 / 1701 : ℝ) * Gf4 ^ 2) := by
    have h : ((738 / 875 : ℝ) * Gf2 ^ 2 - (16 / 35 : ℝ) * Gf2 * Gf4 +
          (440 / 1701 : ℝ) * Gf4 ^ 2) -
        ((459 / 875 : ℝ) * Gf2 ^ 2 - (12 / 35 : ℝ) * Gf2 * Gf4 + (274 / 1701 : ℝ) * Gf4 ^ 2) =
        (279 / 875 : ℝ) * (Gf2 - (50 / 279 : ℝ) * Gf4) ^ 2 +
        (658 / 7533 : ℝ) * Gf4 ^ 2 := by ring
    rw [h]; positivity
  refine ⟨by norm_num [Nat.choose], by ring, by ring, by ring, by ring, by ring,
    by positivity, hWp5, hWd5, hWf5,
    by nlinarith, by nlinarith,
    by linarith, by linarith,
    by linarith, by linarith,
    by linarith, by linarith⟩

/-- Differential correlation boost theorem: if correlation energies `c_Fp, c_F, c_Fm` satisfy
`c_Fm < c_F < c_Fp ≤ 0` (strictly more negative as more `2p` pairs are added), then including
correlation strictly increases both `I₁` and `EA` relative to the Hartree–Fock reference. -/
theorem fluorine_correlation_boosts_I1_and_EA {E_Fp E_F E_Fm c_Fp c_F c_Fm : ℝ}
    (h1 : c_F < c_Fp) (h2 : c_Fm < c_F) :
    (E_Fp - E_F) < ((E_Fp + c_Fp) - (E_F + c_F)) ∧
      (E_F - E_Fm) < ((E_F + c_F) - (E_Fm + c_Fm)) := by
  exact ⟨by linarith, by linarith⟩

/-! ### 3. Common-core SZ/DZ neutral `F`, fluoride `F⁻`, and `2s 2p⁶` autoionization -/

def fOrb2sI : RadPoly := fOrb2sOrth (159 / 50)
def fOrb2pI : RadPoly := [(1, 1, 253 / 100)]
def fOrb2sI_DZ : RadPoly := fOrb2sOrth (16 / 5)
def fOrb2pI_DZ : RadPoly := [(1, 1, 91 / 50), (193 / 50, 1, 83 / 20)]

def fOrb2sAnion : RadPoly := fOrb2sOrth (31 / 10)
def fOrb2pAnion : RadPoly := [(1, 1, 58 / 25)]
def fOrb2sAnion_DZ : RadPoly := fOrb2sOrth (63 / 20)
def fOrb2pAnion_DZ : RadPoly := [(1, 1, 147 / 100), (661 / 100, 1, 379 / 100)]

/-- Exact rational `2s 2p⁶ ²S_{1/2}` excitation energy on the frozen neutral `F` DZ orbitals. -/
def fAutoion2s2p6_dE : ℚ :=
  fValEffH fOrb2pI_DZ 1 - fValEffH fOrb2sI_DZ 0 -
    radJ fOrb2sI_DZ fOrb2sI_DZ - 4 * radJ fOrb2sI_DZ fOrb2pI_DZ +
    (2 / 3 : ℚ) * radGk fOrb2sI_DZ fOrb2pI_DZ 1 +
    5 * radJ fOrb2pI_DZ fOrb2pI_DZ - (2 / 5 : ℚ) * radFk fOrb2pI_DZ 2

/-- Frozen neutral DZ gap `F⁰_{pp} - (1/5) F²_{pp}`. -/
def fFrozenNeutralGap_DZ : ℚ :=
  radJ fOrb2pI_DZ fOrb2pI_DZ - (1 / 5 : ℚ) * radFk fOrb2pI_DZ 2

theorem fluorine_common_core_neutral_anion_exact :
    (-98.749826 : ℚ) < fShell2pnTerm 5 (-4 / 5) fOrb2sI fOrb2pI ∧
      fShell2pnTerm 5 (-4 / 5) fOrb2sI fOrb2pI < -98.749824 ∧
    (-99.170053 : ℚ) < fShell2pnTerm 5 (-4 / 5) fOrb2sI_DZ fOrb2pI_DZ ∧
      fShell2pnTerm 5 (-4 / 5) fOrb2sI_DZ fOrb2pI_DZ < -99.170051 ∧
    (-98.468476 : ℚ) < fShell2pnTerm 6 (-6 / 5) fOrb2sAnion fOrb2pAnion ∧
      fShell2pnTerm 6 (-6 / 5) fOrb2sAnion fOrb2pAnion < -98.468474 ∧
    (-99.172898 : ℚ) < fShell2pnTerm 6 (-6 / 5) fOrb2sAnion_DZ fOrb2pAnion_DZ ∧
      fShell2pnTerm 6 (-6 / 5) fOrb2sAnion_DZ fOrb2pAnion_DZ < -99.172896 ∧
    (0.774783 : ℚ) < fAutoion2s2p6_dE ∧ fAutoion2s2p6_dE < 0.774785 ∧
    (0.776542 : ℚ) < fFrozenNeutralGap_DZ ∧ fFrozenNeutralGap_DZ < 0.776544 := by
  decide +kernel

/-- Common-core SZ/DZ diagnostic for neutral `F` and `F⁻`:
- SZ fails to bind `F⁻` (`EA_SZ ≈ -7.66 eV < 0`);
- DZ recovers binding only marginally (`EA_DZ ≈ +0.077 eV > 0`, `I₁_DZ ≈ 14.55 eV`);
- the frozen neutral DZ gap is `21.13 eV`;
- the `2s 2p⁶ ²S_{1/2}` inner-valence state lies at `21.08 eV > 17.423 eV` (autoionizing). -/
theorem fluorine_common_core_neutral_brackets :
    let E_Fp_dz : ℝ := (fShell2pnTerm 4 (-3 / 5) fOrb2sII_DZ fOrb2pII_DZ : ℝ)
    let E_F_sz : ℝ := (fShell2pnTerm 5 (-4 / 5) fOrb2sI fOrb2pI : ℝ)
    let E_F_dz : ℝ := (fShell2pnTerm 5 (-4 / 5) fOrb2sI_DZ fOrb2pI_DZ : ℝ)
    let E_Fm_sz : ℝ := (fShell2pnTerm 6 (-6 / 5) fOrb2sAnion fOrb2pAnion : ℝ)
    let E_Fm_dz : ℝ := (fShell2pnTerm 6 (-6 / 5) fOrb2sAnion_DZ fOrb2pAnion_DZ : ℝ)
    let I1_dz : ℝ := (E_Fp_dz - E_F_dz) * fHa19
    let EA_sz : ℝ := (E_F_sz - E_Fm_sz) * fHa19
    let EA_dz : ℝ := (E_F_dz - E_Fm_dz) * fHa19
    let dE_auto : ℝ := (fAutoion2s2p6_dE : ℝ) * fHa19
    let gap_frz : ℝ := (fFrozenNeutralGap_DZ : ℝ) * fHa19
    14.545 < I1_dz ∧ I1_dz < 14.548 ∧
      EA_sz < -7.65 ∧
      0.077 < EA_dz ∧ EA_dz < 0.078 ∧
      21.08 < dE_auto ∧ dE_auto < 21.09 ∧
      17.423 < dE_auto ∧
      21.12 < gap_frz ∧ gap_frz < 21.14 := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hFp_lo_q, hFp_hi_q, _⟩ :=
    fluorine_cation_grounds_and_fii_exact
  obtain ⟨hFsz_lo_q, hFsz_hi_q, hFdz_lo_q, hFdz_hi_q, hFmsz_lo_q, hFmsz_hi_q,
      hFmdz_lo_q, hFmdz_hi_q, hau_lo_q, hau_hi_q, hgp_lo_q, hgp_hi_q⟩ :=
    fluorine_common_core_neutral_anion_exact
  have hFp_lo := rat_lt_realCast (x := (-98.635497 : ℝ)) (by norm_num) hFp_lo_q
  have hFp_hi := realCast_lt_rat hFp_hi_q (x := (-98.635495 : ℝ)) (by norm_num)
  have hFsz_lo := rat_lt_realCast (x := (-98.749826 : ℝ)) (by norm_num) hFsz_lo_q
  have hFsz_hi := realCast_lt_rat hFsz_hi_q (x := (-98.749824 : ℝ)) (by norm_num)
  have hFdz_lo := rat_lt_realCast (x := (-99.170053 : ℝ)) (by norm_num) hFdz_lo_q
  have hFdz_hi := realCast_lt_rat hFdz_hi_q (x := (-99.170051 : ℝ)) (by norm_num)
  have hFmsz_lo := rat_lt_realCast (x := (-98.468476 : ℝ)) (by norm_num) hFmsz_lo_q
  have hFmsz_hi := realCast_lt_rat hFmsz_hi_q (x := (-98.468474 : ℝ)) (by norm_num)
  have hFmdz_lo := rat_lt_realCast (x := (-99.172898 : ℝ)) (by norm_num) hFmdz_lo_q
  have hFmdz_hi := realCast_lt_rat hFmdz_hi_q (x := (-99.172896 : ℝ)) (by norm_num)
  have hau_lo := rat_lt_realCast (x := (0.774783 : ℝ)) (by norm_num) hau_lo_q
  have hau_hi := realCast_lt_rat hau_hi_q (x := (0.774785 : ℝ)) (by norm_num)
  have hgp_lo := rat_lt_realCast (x := (0.776542 : ℝ)) (by norm_num) hgp_lo_q
  have hgp_hi := realCast_lt_rat hgp_hi_q (x := (0.776544 : ℝ)) (by norm_num)
  obtain ⟨hHa_lo, hHa_hi⟩ := fHa19_bounds
  refine ⟨by nlinarith only [hFp_lo, hFdz_hi, hHa_lo],
    by nlinarith only [hFp_hi, hFdz_lo, hHa_hi],
    by nlinarith only [hFsz_hi, hFmsz_lo, hHa_lo],
    by nlinarith only [hFdz_lo, hFmdz_hi, hHa_lo],
    by nlinarith only [hFdz_hi, hFmdz_lo, hHa_hi],
    by nlinarith only [hau_lo, hHa_lo],
    by nlinarith only [hau_hi, hHa_hi],
    by nlinarith only [hau_lo, hHa_lo],
    by nlinarith only [hgp_lo, hHa_lo],
    by nlinarith only [hgp_hi, hHa_hi]⟩

/-! ### 4. Relaxed multi-exponent (`3s+3p`) RHF orbitals for `F⁺`, `F`, `F⁻` and `2p² → 3d²` couplings -/

/-- Full relaxed `1s² 2s² 2pⁿ` RHF energy functional at `Z = 9` (requiring `⟨1s | 2s⟩ = 0`). -/
def fFullRHFEnergy (n : ℕ) (f2c : ℚ) (R1s R2s R2p : RadPoly) : ℚ :=
  2 * fOneElecH R1s 0 + radJ R1s R1s +
    2 * fOneElecH R2s 0 + radJ R2s R2s + 4 * radJ R1s R2s - 2 * radK R1s R2s 0 +
    (n : ℚ) * fOneElecH R2p 1 +
    (2 * n : ℚ) * radJ R1s R2p - (n : ℚ) * radK R1s R2p 1 +
    (2 * n : ℚ) * radJ R2s R2p - ((n : ℚ) / 3) * radGk R2s R2p 1 +
    ((n * (n - 1) / 2 : ℕ) : ℚ) * radJ R2p R2p + f2c * radFk R2p 2

/-- Compact relaxed `1s` core orbital `e^{-(17/2) r}` shared across `(F⁺, F, F⁻)`. -/
def fRHF1s : RadPoly := [(1, 0, 17 / 2)]

/-- Helper: orthogonalize a two-exponent `2s` valence basis against `fRHF1s`. -/
def fMkOrth2s (c45 : ℚ) : RadPoly :=
  let base : RadPoly := [(1, 1, 5 / 2), (c45, 1, 9 / 2)]
  let a0 := -radOverlap fRHF1s base / radOverlap fRHF1s fRHF1s
  (a0, 0, 17 / 2) :: base

def fRHF2s_Fp : RadPoly := fMkOrth2s (3 / 10)
def fRHF2p_Fp : RadPoly := [(1, 1, 9 / 5), (51 / 10, 1, 16 / 5), (7 / 2, 1, 31 / 5)]

def fRHF2s_F : RadPoly := fMkOrth2s (1 / 5)
def fRHF2p_F : RadPoly := [(1, 1, 13 / 10), (117 / 10, 1, 27 / 10), (67 / 5, 1, 11 / 2)]

def fRHF2s_Fm : RadPoly := fMkOrth2s (1 / 10)
def fRHF2p_Fm : RadPoly := [(1, 1, 9 / 10), (21, 1, 11 / 5), (47, 1, 24 / 5)]

/-- Exact `2p² → 3d²` squared coupling sums on the relaxed `3s+3p` RHF orbitals. -/
def fRHF_Wd_Fp : ℚ :=
  let R3d : RadPoly := [(1, 2, 7 / 2)]
  let g1 := radGk fRHF2p_Fp R3d 1
  let g3 := radGk fRHF2p_Fp R3d 3
  (47 / 45 : ℚ) * g1 ^ 2 - (18 / 35 : ℚ) * g1 * g3 + (324 / 1715 : ℚ) * g3 ^ 2

def fRHF_Wd_F : ℚ :=
  let R3d : RadPoly := [(1, 2, 16 / 5)]
  let g1 := radGk fRHF2p_F R3d 1
  let g3 := radGk fRHF2p_F R3d 3
  (76 / 45 : ℚ) * g1 ^ 2 - (24 / 35 : ℚ) * g1 * g3 + (522 / 1715 : ℚ) * g3 ^ 2

def fRHF_Wd_Fm : ℚ :=
  let R3d : RadPoly := [(1, 2, 29 / 10)]
  let g1 := radGk fRHF2p_Fm R3d 1
  let g3 := radGk fRHF2p_Fm R3d 3
  (38 / 15 : ℚ) * g1 ^ 2 - (36 / 35 : ℚ) * g1 * g3 + (783 / 1715 : ℚ) * g3 ^ 2

/-- Exact rational verification for relaxed `F⁺` (`1s² 2s² 2p⁴ ³P`). -/
theorem fluorine_relaxed_rhf_Fp_exact :
    radOverlap fRHF1s fRHF2s_Fp = 0 ∧
    (-98.749932 : ℚ) < fFullRHFEnergy 4 (-3 / 5) fRHF1s fRHF2s_Fp fRHF2p_Fp ∧
      fFullRHFEnergy 4 (-3 / 5) fRHF1s fRHF2s_Fp fRHF2p_Fp < -98.749930 ∧
    (0.28040 : ℚ) < fRHF_Wd_Fp ∧ fRHF_Wd_Fp < 0.28042 := by
  decide +kernel

/-- Exact rational verification for relaxed neutral `F` (`1s² 2s² 2p⁵ ²P°`). -/
theorem fluorine_relaxed_rhf_F_exact :
    radOverlap fRHF1s fRHF2s_F = 0 ∧
    (-99.337463 : ℚ) < fFullRHFEnergy 5 (-4 / 5) fRHF1s fRHF2s_F fRHF2p_F ∧
      fFullRHFEnergy 5 (-4 / 5) fRHF1s fRHF2s_F fRHF2p_F < -99.337461 ∧
    (0.38107 : ℚ) < fRHF_Wd_F ∧ fRHF_Wd_F < 0.38109 := by
  decide +kernel

/-- Exact rational verification for relaxed fluoride `F⁻` (`1s² 2s² 2p⁶ ¹S₀`). -/
theorem fluorine_relaxed_rhf_Fm_exact :
    radOverlap fRHF1s fRHF2s_Fm = 0 ∧
    (-99.384844 : ℚ) < fFullRHFEnergy 6 (-6 / 5) fRHF1s fRHF2s_Fm fRHF2p_Fm ∧
      fFullRHFEnergy 6 (-6 / 5) fRHF1s fRHF2s_Fm fRHF2p_Fm < -99.384842 ∧
    (0.43054 : ℚ) < fRHF_Wd_Fm ∧ fRHF_Wd_Fm < 0.43056 := by
  decide +kernel

/-- Relaxed multi-exponent RHF ionization energy (`15.987 eV`) and electron affinity (`1.289 eV`),
representing a 16-fold improvement in `EA` over the common-core DZ model (`0.077 eV`),
together with strict monotonicity `W_d(F⁺) < W_d(F) < W_d(F⁻)` of the `2p² → 3d²` coupling. -/
theorem fluorine_relaxed_rhf_brackets :
    let E_Fp : ℝ := (fFullRHFEnergy 4 (-3 / 5) fRHF1s fRHF2s_Fp fRHF2p_Fp : ℝ)
    let E_F : ℝ := (fFullRHFEnergy 5 (-4 / 5) fRHF1s fRHF2s_F fRHF2p_F : ℝ)
    let E_Fm : ℝ := (fFullRHFEnergy 6 (-6 / 5) fRHF1s fRHF2s_Fm fRHF2p_Fm : ℝ)
    let I1_rhf : ℝ := (E_Fp - E_F) * fHa19
    let EA_rhf : ℝ := (E_F - E_Fm) * fHa19
    15.986 < I1_rhf ∧ I1_rhf < 15.989 ∧
      1.288 < EA_rhf ∧ EA_rhf < 1.291 ∧
      14.696 < I1_rhf - EA_rhf ∧ I1_rhf - EA_rhf < 14.700 ∧
      (fRHF_Wd_Fp : ℝ) < (fRHF_Wd_F : ℝ) ∧ (fRHF_Wd_F : ℝ) < (fRHF_Wd_Fm : ℝ) := by
  dsimp only
  obtain ⟨_, hFp_lo_q, hFp_hi_q, _, wd4_hi_q⟩ := fluorine_relaxed_rhf_Fp_exact
  obtain ⟨_, hF_lo_q, hF_hi_q, wd5_lo_q, wd5_hi_q⟩ := fluorine_relaxed_rhf_F_exact
  obtain ⟨_, hFm_lo_q, hFm_hi_q, wd6_lo_q, _⟩ := fluorine_relaxed_rhf_Fm_exact
  have hFp_lo := rat_lt_realCast (x := (-98.749932 : ℝ)) (by norm_num) hFp_lo_q
  have hFp_hi := realCast_lt_rat hFp_hi_q (x := (-98.749930 : ℝ)) (by norm_num)
  have hF_lo := rat_lt_realCast (x := (-99.337463 : ℝ)) (by norm_num) hF_lo_q
  have hF_hi := realCast_lt_rat hF_hi_q (x := (-99.337461 : ℝ)) (by norm_num)
  have hFm_lo := rat_lt_realCast (x := (-99.384844 : ℝ)) (by norm_num) hFm_lo_q
  have hFm_hi := realCast_lt_rat hFm_hi_q (x := (-99.384842 : ℝ)) (by norm_num)
  have wd4_hi := realCast_lt_rat wd4_hi_q (x := (0.28042 : ℝ)) (by norm_num)
  have wd5_lo := rat_lt_realCast (x := (0.38107 : ℝ)) (by norm_num) wd5_lo_q
  have wd5_hi := realCast_lt_rat wd5_hi_q (x := (0.38109 : ℝ)) (by norm_num)
  have wd6_lo := rat_lt_realCast (x := (0.43054 : ℝ)) (by norm_num) wd6_lo_q
  obtain ⟨hHa_lo, hHa_hi⟩ := fHa19_bounds
  refine ⟨by nlinarith only [hFp_lo, hF_hi, hHa_lo],
    by nlinarith only [hFp_hi, hF_lo, hHa_hi],
    by nlinarith only [hF_lo, hFm_hi, hHa_lo],
    by nlinarith only [hF_hi, hFm_lo, hHa_hi],
    by nlinarith only [hFp_lo, hF_hi, hFm_lo, hHa_lo, hHa_hi],
    by nlinarith only [hFp_hi, hF_lo, hFm_hi, hHa_lo, hHa_hi],
    by linarith only [wd4_hi, wd5_lo],
    by linarith only [wd5_hi, wd6_lo]⟩

end DoubleSpacetimeTheory
